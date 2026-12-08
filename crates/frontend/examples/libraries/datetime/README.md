# Datetime

Dates, times and time zones, after Rust's [Jiff](https://docs.rs/jiff):
civil dates and times with no zone, spans of mixed calendar and clock
units, time zones from UTC to the IANA database, and an exact moment read
in a zone. It builds on the standard library's `Timestamp` and `Duration`,
which take the place of Jiff's `Timestamp` and `SignedDuration`. Reading
zones from the system's files needs the `Files` capability. Everything
else is pure, so code that takes a zone as a parameter is tested with any
zone.

The definitions and their `expect` examples are in [`src/`](src), one
module for each type. The programs in [`examples/`](examples) show a
meeting moved between zones, the bundled zones, and the system's database.

## Decisions

- **Jiff's model and names.** The types, the method names and the results
  are Jiff's wherever Faun allows it. [Where it differs from Jiff](#where-it-differs-from-jiff) lists the rest.
- **Jiff's range.** Dates are on the proleptic Gregorian calendar, with
  years from -9999 to 9999. Year 0 is 1 BCE.
- **A span keeps each unit as given.** 36 hours stay 36 hours. A span has
  one sign throughout, as in Jiff.
- **Adding a span to a `Zoned` moves the civil date by the calendar units,
  then the moment by the clock units.** A day across a change of the
  clocks keeps the time of day, and the hours are exact.
- **Months are counted as Temporal counts them.** A difference is the most
  whole months that do not pass the end. From the 31st of January, a month
  has not passed on the 29th of February.
- **Rounding is half up,** as Jiff's default `HalfExpand`. A `Zoned`
  rounded to a day uses the zone's day, which may be 23 or 25 hours long.
- **Gaps and folds resolve as Jiff's `Compatible`,** which is RFC 5545's
  rule. A time in a gap becomes the later time on the new clock. A time in
  a fold becomes the earlier of the two. A caller can choose another rule.
- **Two `Zoned` values compare by their moments,** whatever their zones.
- **A civil type rejects text ending in `Z`.** `Z` says the text was a
  moment, not a calendar reading. A civil type does read past an offset
  and a zone.
- **A `Zoned` read from text must agree with its zone.** An offset the
  zone does not have at that civil time is rejected, which is Jiff's
  default. The later hour of a fold reads back as itself.

## Time zones

### The bundled database

Every zone of the IANA database is a value of the library, such as
`america_toronto`. A program imports the zones it names, and its image
contains those alone. Nothing is read or parsed as a program runs.

A zone can also be found by a name known only at run time. A program that
does this contains every zone, so it is much larger and slower to build.
The compiler writes a table of records as code that builds it, not yet as
data in the image.

[`tools/tzdb.fn`](tools/tzdb.fn) writes `src/tzdb.fn` from the database
Jiff bundles in its `jiff-tzdb` crate and from the IANA release, whose
links say which names are aliases. The module is generated for each
release and never edited by hand. The tool's comment says how to run it.

### The system's database

A `TimeZoneDatabase` is a value a program builds once, with `Files`, and
passes to whatever needs zones. Pure code never touches the filesystem.

The database looks where Jiff looks, in order: `/usr/share/zoneinfo`,
`/usr/share/lib/zoneinfo`, `/usr/lib/zoneinfo` and `/etc/zoneinfo`. A zone
is read when it is requested. Loading all 600 zones first would read
megabytes that most programs never need. TZif versions 1 to 4 are read
(RFC 8536), with the POSIX TZ footer that carries a zone past its last
transition. A zone name is checked before any
file is opened: it has no empty, `.` or `..` part, does not begin with
`/`, and contains only letters, digits and `_-+/`.

`Files` opens nothing above the directory the program runs in, and rejects
an absolute name and a link that leads out. So each system directory is
also tried beneath the working directory, without its leading `/`. This
finds the database for a program run from `/` on a system whose zone files
are plain files, as Debian's are. On NixOS, `/etc/zoneinfo` is a link into
the Nix store, which `Files` rejects. There the program must name a copy,
or a directory it runs above. `TZDIR` is not read, since Faun has no
environment variables yet.

## Patterns

`format(pattern)` writes a value by strftime directives. It rejects a
directive it does not know, and one that needs a field the value lacks,
such as `%z` of a `Date`.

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
zeros. `%^a` writes a name in capitals.

## Where it differs from Jiff

- Faun has no panics, so every operation Jiff offers as `checked_add` or
  as a panicking `+` is `plus` returning a `Result`, and so is
  `Zoned.new`. The standard `Timestamp` stores any `Int`, so a moment may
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
- Text is ISO 8601, RFC 3339, RFC 2822 and RFC 9110. Jiff's "friendly"
  span format (`1 day 2 hours`) and its `strptime` are not read.
- A zone in a string is found among the zones passed to `from_str_in`,
  rather than in a global database, so parsing stays pure.
- An `Offset` alone writes its minutes always, `-05:00`, as RFC 3339
  does, whatever Jiff's `Display` of an offset shortens.
- `next_transition` is the first of Jiff's `following`; there is no
  iterator of transitions, and none before a moment.
- Telling gaps and folds apart assumes a zone's clocks change at most once
  in two days, as every zone in the database does.
