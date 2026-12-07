# Datetime

Dates, times and time zones, after Rust's [Jiff](https://docs.rs/jiff):
civil dates and times with no zone, spans of mixed calendar and clock
units, time zones from UTC to the IANA database, and an exact moment read
in a zone. It builds on the standard library's `Timestamp`, an exact
moment, and `Duration`, an exact length, which play Jiff's `Timestamp` and
`SignedDuration`. The IANA time zone database is bundled, every zone a
value a program names, such as `america_toronto`, holding the zones it
names and no others; zones can also be read from the system's files, with
the `Files` capability. Everything else is pure.

The snippet assumes `datetime` is declared in `package.uses`.

```ruby ignore
import datetime {TimeZone, Zoned, Span, america_toronto}
import std.host {Host}

main! : Host => []
main!(host) -> (
  now = host.wall_clock.now!()
  told = host.println!("${next_week(now, america_toronto)}")
  host.exit!(0)
)

# This time next week in `tz`, and how long that is: across a change of
# the clocks, a week is 167 or 169 hours.
next_week : (Timestamp, TimeZone) -> Result(Str, _)
next_week(now, tz) -> (
  here = Zoned.new(now, tz)?
  later = here.plus(Span.zero.weeks(1))?
  Ok("${later}, ${here.until(later)} from now")
)
```

Reading the clock is the only effect; `next_week` is pure, and is tested
with any zone handed in.

- [`examples/basic.fn`](examples/basic.fn) sets a meeting in New York,
  reads it in Paris, moves it, counts the time to it and writes it as
  text, with zones from POSIX TZ strings so it needs no files.
- [`examples/zones.fn`](examples/zones.fn) prints the time now in four
  bundled zones, and checks fixed moments in them.
- [`examples/now.fn`](examples/now.fn) prints the time now in the zones
  named on its command line, read from the system's database:
  `cd / && faun run .../now.fn -- America/Toronto Asia/Kolkata`.

## Civil dates and times

`Date`, `Time` and `DateTime` are what a calendar and a clock read, with no
zone, on the proleptic Gregorian calendar. Years run from -9999 to 9999,
Jiff's range; year 0 is 1 BCE.

| Make                                       | Answers               |
| ------------------------------------------ | --------------------- |
| `Date.new(2024, 2, 29)`                    | `Result(Date, _)`     |
| `Time.new(15, 22, 45, 0)`                  | nanoseconds last      |
| `DateTime.new(2024, 6, 19, 15, 22, 45, 0)` | both at once          |
| `date.at(15, 22, 45, 0)`                   | the date at a time    |
| `DateTime.of_parts(date, time)`            | never refused         |
| `Date.from_iso_week_date(week_date)`       | from an ISO week date |

A date answers `year()`, `month()`, `day()`, `weekday()` (a `Weekday`,
`Monday` to `Sunday`), `day_of_year()`, `days_in_month()`,
`days_in_year()`, `in_leap_year()`, `iso_week_date()`, `first_of_month()`,
`last_of_month()`, `first_of_year()`, `last_of_year()`, `tomorrow()`,
`yesterday()` and `nth_weekday_of_month(n, weekday)`, where a negative `n`
counts from the month's end. A time answers `hour()` to `second()`,
`millisecond()`, `microsecond()`, `nanosecond()` and
`subsec_nanosecond()`. A date and time answers both. All three compare
with `<` and `==`.

## Spans

A `Span` is a length in mixed units, as people count: years, months, weeks
and days, whose lengths the calendar decides, beside hours to nanoseconds.
It keeps each unit as given, so 36 hours stay 36 hours. Build one from
`Span.zero` with a setter for each unit, and read a unit with its getter:

```ruby ignore
span = Span.zero.years(1).months(2).hours(-3)   # -P1Y2MT3H: one sign throughout
span.get_months()                               # -2
```

A negative count makes the whole span negative, as in Jiff. A span
answers `signum()`, `negate()`, `abs()`, `times(n)`, `is_zero()`,
`largest_unit()`, and, where it has no calendar units, `to_duration()`;
`Span.of_duration(d)` makes seconds and nanoseconds of a `Duration`.

Adding a span, `plus` or `minus`, follows Jiff:

- On a `Date`, years and months move the month first, and a day the new
  month lacks becomes its last: 2024-01-31 plus a month is 2024-02-29.
  Then weeks and days. Hours and below count as whole 24-hour days, the
  rest left out.
- On a `DateTime`, the calendar units move the date the same way, and the
  clock units move the clock, carrying whole days into the date.
- On a `Time`, days are 24 hours and the result must stay in the day;
  `wrapping_plus` goes round the clock instead.
- On a `Zoned`, calendar units move the civil date, so a day across a
  change of the clocks keeps the time of day, and the hours and below are
  then added to the moment exactly.

`a.until(b)` is the span from `a` to `b`, and `a.since(b)` the span from
`b` to `a`, `until` negated. By default a date counts days, a date and
time days down, and a time or a `Zoned` hours down, as in Jiff.
`until_in(largest, other)` and `since_in(largest, other)` choose the
largest unit, one of `Year`, `Month`, `Week`, `Day`, `Hour`, `Minute`,
`Second`, `Millisecond`, `Microsecond`, `Nanosecond`. Months are counted as
Temporal counts them: the most whole months that do not pass the end, so
from the 31st of January a month is not reached on the 29th of February:

```ruby ignore
Date.new(2024, 1, 15)?.until_in(Year, Date.new(2025, 3, 20)?)   # P1Y2M5D
Date.new(2024, 1, 31)?.until_in(Month, Date.new(2024, 2, 29)?)  # P29D
```

`round(unit, increment)` rounds a `Time`, `DateTime` or `Zoned` to the
nearest increment of a unit, half way rounding up, as Jiff's default
`HalfExpand` does; the increment must divide the unit above, as 15
minutes divide an hour. `round_timestamp(timestamp, unit, increment)`
rounds a `Timestamp`. A `Zoned` rounded to a day uses the zone's day,
which may be 23 or 25 hours long.

## Time zones

A `TimeZone` is `TimeZone.utc`, `TimeZone.fixed(offset)`,
`TimeZone.posix("EST5EDT,M3.2.0,M11.1.0")`, or a zone of the IANA database
from the bytes of its TZif file, `TimeZone.of_tzif("America/Toronto",
bytes)`. TZif versions 1 to 4 are read (RFC 8536): the 64-bit data where
there is some, and the POSIX TZ footer that carries a zone past its last
transition. A zone answers `to_offset(timestamp)`,
`to_offset_info(timestamp)` (the offset, whether it is daylight saving
time, and the abbreviation), `next_transition(timestamp)`, `name()` and
`iana_name()`.

An `Offset` is seconds east of UTC, within 25:59:59 either way:
`Offset.from_hours(-5)`, `Offset.from_seconds(19800)`,
`Offset.from_str("+05:30")`.

### The bundled database

Every zone of the IANA database, release 2026f, is a value of the library:
`america_toronto`, `asia_kolkata`, `etc_gmt_plus_5` (the zone `Etc/GMT+5`),
598 in all, an alias such as `america_montreal` holding its zone's rules
under its own name. A program imports the zones it names, and holds those
alone: one naming two zones builds in under half a second and is some
125 KB. `bundled_zone("America/Toronto")` finds one by a name known only as
the program runs, an alias under its own name, and `bundled_zones` lists
every zone but the aliases, which `bundled_aliases` pairs with the zones
they name. Either holds every zone: for now such a program takes some two
seconds to build and is some 3.5 MB, since the compiler writes a table of
records as code that builds it, not yet as data laid out in the image.

A bundled zone is the zone `TimeZone.of_tzif` reads from its file, read
when the module was written and held as the values it reads to, so nothing
is read or parsed as a program runs. The module, `src/tzdb.fn`, is written
by [`tools/tzdb.fn`](tools/tzdb.fn) from the database Jiff bundles in its
`jiff-tzdb` crate, and the IANA release it was built from, whose links say
which names are aliases. It is written again for each release, never by
hand; the tool's comment says how.

### The system's database

Zones can be read from a `TimeZoneDatabase`, Jiff's name: a value a program
makes once, with `Files`, and hands to whatever needs zones, so pure code
never touches the filesystem.

```ruby ignore
db = TimeZoneDatabase.system!(host.files)?       # or from_dir!(files, "zoneinfo")
toronto = db.get!("America/Toronto")?
```

`system!` looks where Jiff looks, in order: `/usr/share/zoneinfo`,
`/usr/share/lib/zoneinfo`, `/usr/lib/zoneinfo` and `/etc/zoneinfo`,
keeping each that holds a `UTC` zone. `get!` reads a zone from the first
that has it, when it is asked for: making a database reads one small file,
and a program asking for two zones reads two, where loading all 600 up
front would read megabytes most programs never ask for. A name is refused
as `InvalidName` before any file is opened where it is empty, begins with
`/`, or has an empty, `.` or `..` part, or anything but letters, digits
and `_-+/`.

`Files` today opens nothing above where the program runs, and refuses a
name from the root and a link reaching out, as `Escapes`. So each system
directory is also tried beneath where the program runs, its leading `/`
left off: the database is found by a program run from `/` on a system
whose zone files are plain files, as Debian's are. On NixOS,
`/etc/zoneinfo` is a link into the Nix store, which `Files` refuses, so
there `from_dir!` must name a copy, or a directory the program runs above.
`TZDIR` is not read, since Faun has no environment variables yet.

### Gaps and folds

A civil time may be skipped where the clocks go forward, a gap, or come
twice where they go back, a fold. `datetime.to_zoned(tz)` settles both as
Jiff's `Compatible` does, RFC 5545's rule: in a gap, the time as though
the clocks had not yet changed, which is later on the new clock; in a
fold, the earlier. `to_zoned_with(tz, disambiguation)` takes `Compatible`,
`Earlier`, `Later` or `Reject`, which refuses either as `Ambiguous`, and
`to_ambiguous_offset(tz)` answers `Unambiguous(offset)`, `Gap(before,
after)` or `Fold(before, after)`.

## Zoned

A `Zoned` is a `Timestamp` and the `TimeZone` it is read in:
`Zoned.new(timestamp, tz)`, `datetime.to_zoned(tz)` or
`date.to_zoned(tz)`, its first moment. It answers `timestamp()`,
`time_zone()`, `offset()`, `datetime()`, `date()`, `time()` and the parts
of each, `with_time_zone(tz)` for the same moment elsewhere, and
`start_of_day()`. Two are equal and ordered by their moments, whatever
their zones.

## Text

Every type writes itself as Jiff does with `to_str`, and reads the same
forms with `from_str`:

| Type       | Writes                                       |
| ---------- | -------------------------------------------- |
| `Date`     | `2024-06-19`, `-000005-01-01`                |
| `Time`     | `15:22:45`, `15:22:45.123`                   |
| `DateTime` | `2024-06-19T15:22:45`                        |
| `Zoned`    | `2024-03-10T03:00:00-04:00[America/Toronto]` |
| `Span`     | `P1Y2M3DT4H5M6.5S`, `-P2W`, `PT0S`           |
| `Offset`   | `-05:00`, `+05:30`                           |

Reading takes ISO 8601's basic forms too, `20240619T152245`, a space for
the `T`, and decimals with a comma. A civil type reads past an offset and
a zone, but refuses `Z`, which says the text was a moment.
`parse_timestamp` reads an RFC 3339 moment, which needs an offset or `Z`.

A `Zoned` is read with `Zoned.from_str_in(text, zones)`, its bracketed
zone found by name among `zones`, or as `UTC` or an offset;
`Zoned.from_str(text)` knows only those two. Without an offset the civil
time is settled as `Compatible` settles it. With one, it must be one the
zone has at that civil time, so the later hour of a fold reads back as
itself, and anything else is refused as `OffsetConflict`, Jiff's default.

`to_rfc2822(zoned)` and `parse_rfc2822(text)` write and read email's
dates, `Thu, 04 Jul 2024 09:05:07 -0400`, and `to_rfc9110(timestamp)`
writes an HTTP `Date` header, `Sun, 06 Nov 1994 08:49:37 GMT`.

### Patterns

`format(pattern)` writes a value by strftime directives, and refuses one
it does not know, or one asking for what the value lacks, such as `%z` of
a `Date`. `format_timestamp(timestamp, pattern)` writes a moment in UTC.

| Directive      | Writes                                          |
| -------------- | ----------------------------------------------- |
| `%Y` `%y` `%C` | year, its last two digits, century              |
| `%m`           | month, 01 to 12                                 |
| `%d` `%e`      | day, zero- or space-padded                      |
| `%j`           | day of the year, 001 to 366                     |
| `%a` `%A`      | `Wed`, `Wednesday`                              |
| `%b` `%h` `%B` | `Jun`, `Jun`, `June`                            |
| `%u` `%w`      | weekday, 1 to 7 from Monday, 0 to 6 from Sunday |
| `%G` `%V`      | ISO week-numbering year and week                |
| `%F` `%D`      | `%Y-%m-%d`, `%m/%d/%y`                          |
| `%H` `%k`      | hour, 00 to 23, zero- or space-padded           |
| `%I` `%l`      | hour, 01 to 12, zero- or space-padded           |
| `%M` `%S`      | minute, second                                  |
| `%f`           | decimals of the second, `0` for none            |
| `%p` `%P`      | `AM`, `am`                                      |
| `%T` `%R`      | `%H:%M:%S`, `%H:%M`                             |
| `%z` `%:z`     | `-0400`, `-04:00`                               |
| `%Z`           | the zone's abbreviation, `EDT`                  |
| `%Q`           | the zone's name                                 |
| `%s`           | seconds after the Unix epoch                    |
| `%%` `%n` `%t` | `%`, a newline, a tab                           |

A flag after the `%` changes padding: `%-d` none, `%_H` spaces, `%0e`
zeros, and `%^a` writes a name in capitals.

## Where it differs from Jiff

- Faun has no panics, so every operation Jiff offers as `checked_add` or
  as a panicking `+` is `plus` answering a `Result`, and so is
  `Zoned.new`: the standard `Timestamp` holds any `Int`, so a moment may
  have no civil time in range. Jiff limits its `Timestamp` instead.
- Errors are tags named for their cause, `OutOfRange`, `Malformed`,
  `OffsetConflict`, rather than one error type with a message.
- A `Span`'s getters keep Jiff's `get_` names, against Faun's habit of
  bare nouns, since the setters have the units' names. Spans compare unit
  by unit, as Jiff's `fieldwise()` does; there is no `compare` with a
  relative date, no `total`, no `round` of a span, and no limits on each
  unit's count beyond what adding it to a date allows.
- Differences take only the largest unit, `until_in(Year, other)`; Jiff's
  smallest unit, rounding mode and increment on a difference are left out.
- `Date.plus` counts hours and below as whole days, truncating the rest.
- Strings of the forms above are read; Jiff's "friendly" span format
  (`1 day 2 hours`) and its `strptime` are not.
- A zone in a string is found among the zones handed to `from_str_in`,
  rather than in a global database, so parsing stays pure.
- An `Offset` alone writes its minutes always, `-05:00`, as RFC 3339
  does, whatever Jiff's `Display` of an offset shortens.
- `next_transition` is the first of Jiff's `following`; there is no
  iterator of transitions, and none before a moment.
- Telling gaps and folds apart assumes a zone's clocks change at most once
  in two days, as every zone in the database does.
