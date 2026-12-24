cd SCRATCH
P="blake3 interpreter richards havlak sat cd json deltablue sudoku save-load csv-stats conjugate-gradient graph concordance datalog respond bedcov merge-sort parser-combinators error-handling baskets group-by word-frequency game-of-life"
python3 m/census.py quick $P
python3 fb.py count m/faun-reads $P
