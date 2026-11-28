# Facts for a possible OEIS A390246 update

OEIS forbids AI-generated comment text (https://oeis.org/wiki/Use_of_AI_for_OEIS_Submissions).
Any submission must be written by Rotem in his own words, and he must understand and verify the
programs he links. This file lists only the facts.

| n | a(n) | how it was established |
|---|---|---|
| 10^5 | 226701 | exact matching: `hk710.c` |
| 10^6 | 2450305 | exact matching: `hk710.c` |
| 3*10^6 | 7570501 | exact matching: `hk710.c` |
| 10^7 | 26110551 | lower bound: `smoothchk.cpp`; upper bound: `decomp710.cpp` |
| 10^8 | 276630465 | lower bound: `smoothchk.cpp`; upper bound: `decomp710.cpp` |

* Lower bound: the 61-smooth i in (n/32, n] cannot be matched into a window one shorter.
* Upper bound: an explicit matching, split by the largest prime factor p > sqrt(n+k).
