# chess

Chess for Faun: positions read from and written as FEN, every legal move
of a position, moves read from and written as UCI, and perft, the count
that checks a move generator.

The export list of [`src/chess.fn`](src/chess.fn) is the whole public API.
Each definition in [`src/`](src) has its `expect` examples beneath it.

Not here yet: SAN, Chess960, the draw rules (repetition, fifty moves,
insufficient material) and Zobrist hashing.

## Decisions

The design follows two Rust crates, [shakmaty](https://docs.rs/shakmaty)
and [cozy-chess](https://docs.rs/cozy-chess), where Faun allows it, and
departs where Faun makes something simpler.

- **One position type.** shakmaty has a `Position` trait for its
  variants, and cozy-chess has one `Board`. Faun has no traits and this
  library has no variants, so `Position` is the one type.
- **Every `Position` is one a game could reach.** Reading a FEN rejects a
  malformed field, and also a side without exactly one king, a pawn on
  the first or last rank, a castling right whose king or rook has left
  its square, an en passant square no pawn just passed, and the side not
  to move in check. So no method needs an error of its own for a board
  without a king.
- **A move is two squares and a promotion,** as cozy-chess's `Move` is.
  shakmaty's also says which role moves, what it takes and what kind of
  move it is, which a move read from text cannot know until it meets a
  position. Here the position computes those when the move is played. So
  UCI is read without a position, and a move cannot disagree with itself.
- **Playing is checked.** As in shakmaty, `play` checks a move and
  returns a `Result`, and `play_unchecked` trusts the caller. Most moves
  come from outside, so the check belongs where they are played. A loop
  that generates moves and then plays each, as `perft` does, needs no
  second check. An illegal move played unchecked still returns a
  position, since nothing in Faun panics, but possibly one no game
  reaches.
- **A small surface.** What a GUI, an engine, a puzzle or PGN tool or a
  perft needs is public. A square gives its file and rank as numbers from
  zero, not as types of their own. Castling rights, the en passant square
  and the clocks are read through FEN.
- **A square is one of 64 cases,** `A1` to `H8`, as both crates have it,
  so none is off the board. Squares are numbered as both crates number
  them, `a1` 0 to `h8` 63.
- **No flags.** A side is a `Color`, never a `Bool`, and a piece is a
  color and a role, as shakmaty's is. A side flips with `!`.
- **Errors are tags.** FEN's errors are shakmaty's `ParseFenError` and
  `PositionError` in one row of tags, each named for its cause, so a
  caller's own errors join it through `?`.
- **A board of bitboards, with moves found plainly.** The board is a
  bitboard for each side and one for each role, as in both crates. Playing
  a move rewrites eight words, not a list of 64 squares. Knights' and
  kings' attacks are computed once for every square. A slider's run is
  walked square by square, where both crates look it up in magic tables.
  Magic tables would be the one part written for speed and not to be
  read. Each move is still played and the king checked, so pins,
  discovered checks and the en passant capture that uncovers its king are
  not cases of their own.
- **FEN's en passant square.** A pawn's double step always leaves its
  square, as FEN's own rule says, whether or not a pawn could take it
  there. shakmaty writes it only where a capture is legal. Moves are the
  same either way, and a FEN that is read is written back unchanged.
- **A castle is the king's move of two squares,** `e1g1`, as standard UCI
  writes it.

## Perft

Perft counts the paths of a given number of legal moves from a position.
Tables of it check a move generator, since every legal move must be found
once and nothing else. `divide` gives each first move with its share, so
two generators that disagree can be followed down to the move they first
differ on.

The library is checked against the
[Chess Programming Wiki's counts](https://www.chessprogramming.org/Perft_Results)
for all six of its positions. Its `expect` lines check the shallow counts
on the reference interpreter.
[`crates/cli/tests/programs/chess.rs`](../../../crates/cli/tests/programs/chess.rs) checks deeper
ones with the example built for the machine.

## Speed

The library is written as one would teach it, in the most natural Faun.
Where that runs slowly, the compiler has a bug to fix. The ratchet
measures it against a plain C mailbox generator that plays and tests each
move the same way, in
[`eval/workloads/perft`](../../../eval/workloads/perft).

## Example

[`examples/perft.fn`](examples/perft.fn) prints a perft divided by first
move, as engines' `go perft` does, for a depth and a FEN:

```sh
faun run examples/perft.fn 1 "4k3/8/8/8/8/8/8/4K2R w K - 0 1"
```

## License

[Zero-Clause BSD](../../../LICENSE), as Faun is.
