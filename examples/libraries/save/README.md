# save

Replaces the whole contents of a file, so that nothing ever sees half of them.

Opening a file with `Overwrite` empties it first, so a program that stops
partway, or a disk that fills, leaves a damaged file. `save!` writes a second
file beside the first, waits until storage has it, and then gives it the first
one's name in one step. Whatever fails, the name leads to the old contents or
the new ones.

- **The new file is a new file.** It has the permissions that any new file
  gets, and a link is replaced rather than followed.
- **A program stopped partway can leave the second file,** whose name is the
  first one's, 16 random hexadecimal digits and `.tmp`. Nothing reads it later.
- **After a loss of power the name can lead to the old contents,** even where
  `save!` returned `Ok`, since the system may not have stored the new name.

## Examples

- [`count.fn`](examples/count.fn): Keep a count in a file from run to run.

[API source](src/save.fn).
