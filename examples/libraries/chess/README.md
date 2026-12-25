# chess

Chess for Faun: positions read from and written as FEN, every legal move
of a position, moves read from and written as UCI, and perft, the count
that checks a move generator.

The export list of [`src/chess.fn`](src/chess.fn) is the whole public API.
Each definition in [`src/`](src) has its `expect` examples beneath it.

The library does not have SAN, Chess960, the draw rules (repetition, fifty
moves, insufficient material) or Zobrist hashing yet.

## Decisions

The design follows two Rust crates, [shakmaty](https://docs.rs/shakmaty)
and [cozy-chess](https://docs.rs/cozy-chess), and differs where Faun allows
something simpler.

- `Position` is the only position type. shakmaty has a trait for its variants,
  and cozy-chess has one `Board`. Faun has no traits, and this library has no
  variants.
- Reading a FEN rejects malformed fields and some impossible positions: a side
  without exactly one king, a pawn on the first or last rank, a castling right
  whose king or rook has left its square, an en passant square that no pawn just
  passed, and a check on the side that is not to move. So a method does not need
  an error for a board without a king. Other positions that no game reaches,
  such as one with nine white pawns, are accepted.
- A move is two squares and a promotion, like cozy-chess's `Move`. shakmaty's
  move also has the role that moves, the piece it takes and the kind of move,
  which text alone does not give. Here the position computes those when the move
  is played, so UCI is read without a position.
- As in shakmaty, `play` checks a move and returns a `Result`, and
  `play_unchecked` trusts the caller. Most moves come from outside the program,
  so they are checked where they are played. A loop that generates moves and
  then plays each, as `perft` does, needs no second check. An illegal move that
  is played unchecked still returns a position, but possibly one that no game
  can reach.
- The public API has what a GUI, an engine, a puzzle or PGN tool or a perft
  needs. A square gives its file and rank as numbers from zero, which have no
  types of their own. Castling rights, the en passant square and the clocks are
  read through FEN.
- A square is one of 64 cases, `A1` to `H8`, as in both crates, so every square
  is on the board. They are numbered as in both crates, from 0 for `a1` to 63
  for `h8`.
- A side is a `Color`, which `!` flips. A piece is a color and a role, as in
  shakmaty.
- The errors of FEN are those of shakmaty's `ParseFenError` and `PositionError`,
  as one row of tags. Each is named for its cause, and `?` combines them with a
  caller's own errors.
- The board is a bitboard for each side and one for each role, as in both
  crates, so playing a move rewrites eight words and not a list of 64 squares.
  The attacks of knights and kings are computed once for every square. The
  attacks of a sliding piece are found by walking square by square, which is
  easier to read than the magic tables of both crates. Each move is played
  before the king is checked, so pins, discovered checks and an en passant
  capture that exposes the king need no cases of their own.
- A pawn's double step always sets the en passant square, as FEN's rule says,
  whether or not a pawn could capture there. shakmaty writes it only where a
  capture is legal. The legal moves are the same either way.
- A castle is the king's move of two squares, `e1g1`, as in standard UCI.

## Perft

Perft counts the paths of a given number of legal moves from a position. Known
counts test a move generator, since they are right only if it finds every legal
move once and no others. `divide` gives the count for each first move, so when
two generators disagree, you can follow the difference down to a single move.

The library is checked against the [Chess Programming Wiki's
counts](https://www.chessprogramming.org/Perft_Results) for all six of its
positions. Its `expect` lines check the shallow counts on the reference
interpreter.
[`src/cli/tests/programs/chess.rs`](../../../src/cli/tests/programs/chess.rs)
checks deeper ones with the example built for the machine.

## Speed

The library is written to be read, in the most natural Faun. Where that is
slow, we treat it as a bug in the compiler.

## Example

[`examples/perft.fn`](examples/perft.fn) prints the perft of each first
move, as the `go perft` command of engines does, for a depth and a FEN:

```sh
faun run examples/perft.fn 1 "4k3/8/8/8/8/8/8/4K2R w K - 0 1"
```

## License

[Zero-Clause BSD](../../../LICENSE), as Faun is.
