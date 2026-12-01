# Every positive-index hyperfactorial plus 61 is composite

AI-assisted mathematical note, 1 December 2026. Lean 4.33.1 verified the theorem. Peer review is pending.

Write $H(n)=\prod_{k=1}^{n}k^k$. Cino Hilliard conjectured in 2003 that $H(n)+61$ is composite for every positive integer $n$. The conjecture appears in the comments to two OEIS entries. [A079321](https://oeis.org/A079321) · [A079322](https://oeis.org/A079322)

**Proof.** If $n\ge61$, then $61^{61}$ is a factor of $H(n)$. Thus $61$ divides $H(n)+61$ and $1<61<H(n)+61$.

For $1\le n\le60$ let $N=H(n)+61$. In the table, a number gives a proper divisor of $N$. An F records a failed base-two Fermat congruence, $2^{N-1}\not\equiv1\pmod N$. Each such $N$ is odd because $H(n)$ is even for $n\ge2$. Fermat’s little theorem therefore proves its compositeness. For example, $H(3)+61=169=13^2$. The largest Fermat check, at $n=58$, has an 8,811-bit modulus.

| First index | Ten successive certificates, starting at that index |
|---:|---|
| 1 | 2, 5, 13, 11, 11, 877, 23, 947, 97, 381209 |
| 11 | 184211, F, F, 8297, 31, 149, F, 217057, F, 6311 |
| 21 | 59, 50773, 79, 79, 599, 751, 101, 131, F, 151 |
| 31 | 6779, 7793, 402139, F, 467, 563, F, F, F, F |
| 41 | 103, 167, 59, F, 491357, 313, F, 821, 67, 12391 |
| 51 | F, F, F, 28183, 79, 59, 1163, F, 137, 79 |

The following Python 3 computation verifies all 60 certificates with exact integer arithmetic. A zero denotes F.

```python
certificates = [
    2,5,13,11,11,877,23,947,97,381209,
    184211,0,0,8297,31,149,0,217057,0,6311,
    59,50773,79,79,599,751,101,131,0,151,
    6779,7793,402139,0,467,563,0,0,0,0,
    103,167,59,0,491357,313,0,821,67,12391,
    0,0,0,28183,79,59,1163,0,137,79,
]
assert len(certificates) == 60
h = 1
for n, d in enumerate(certificates, start=1):
    h *= n**n
    N = h + 61
    if d:
        assert 1 < d < N and N % d == 0
    else:
        assert N % 2 == 1 and pow(2, N-1, N) != 1
```

The accompanying Lean file uses the recurrence $H(0)=1$, $H(n+1)=H(n)(n+1)^{n+1}$. It proves the correctness of modular exponentiation by the identity $2^{16q+r}=(2^q)^{16}2^r$ and checks the finite certificates by kernel reduction. [Lean source](HyperfactorialSixtyOne.lean)

The OEIS conjectures for the offsets $1$, $11$, and $61$ have different statements. A079322’s numerical comment through $n=3800$ concerns the entry’s offset $11$, as its program shows. The public reduction of A079321 treats the offset $1$. A search of these entries, related OEIS results, both public problem boards and relevant pull requests on 1 December 2026 located no earlier explicit proof for the offset $61$. [OEIS source record](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A079/A079322.seq) · [A079321 reduction](https://github.com/LeftToSolve2/open-math-agents/pull/107584)
