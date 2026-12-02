"""How many matches a pattern has in standard input, with Python's `re`."""

import re
import sys

print(len(re.findall(sys.argv[1].encode(), sys.stdin.buffer.read())))
