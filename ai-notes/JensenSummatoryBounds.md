# Two inequalities for Jensen’s extended divisor product sum

This AI-assisted manuscript is awaiting peer review. Lean 4.33.1 checked both complete inequalities using the three standard axioms. [Companion Lean proof](JensenSummatoryBounds.lean)

Let $\tau(n)$ count the positive divisors of the positive integer $n$. Jensen’s extended divisor product $\pi^*(n)$ includes both positive and negative divisors. Pairing each positive divisor with its negative gives

$$
\pi^*(n)=(-1)^{\tau(n)}\left(\prod_{d\mid n,\ d>0}d\right)^2
       =(-n)^{\tau(n)}.
$$

Jensen writes the summatory function with a capital Greek rho. We write $P(n)=\sum_{k=1}^{n}\pi^*(k)$ and $W(n)=|\pi^*(n)|=n^{\tau(n)}$. A term is negative precisely when $n$ is a square, since positive divisors pair as $d,n/d$ with a fixed point precisely at $\sqrt n$. [Jensen, §3, pp. 7–8](https://www.simonjensen.com/pdf/On_an_extended_divisor_product_summatory_function.pdf#page=7)

**Theorem.** Jensen’s Conjectures 2 and 3 hold. We have $P(n)>0$ for every $n\ge48$, and $P(n)>W(n)$ for every $n\ge49$. Both starting indices are sharp. Indeed, $P(47)=-84\,540\,299\,282\,034$ and $P(48)=P(47)+W(48)$.

## An earlier term large enough to cover a square

We prove that for each square $n\ge169$ there is an integer $m$ satisfying

$$
1\le m<n,\qquad n^2 W(n)\le W(m). \tag{1}
$$

The factor $n^2$ will let us bound the *sum* of the negative terms, even when several squares use the same witness.

### Divisor counts near a square

For every square $n\ge2^{16}$ we can find $m$ with

$$
n/2\le m<n,\qquad \tau(m)/\tau(n)\ge16/15. \tag{2}
$$

We use the following prime replacements, which also occur in the proof of Jensen’s Conjecture 1. The numerical ratios below give the strength needed here. [Conjecture 1 proof at commit b85d822](https://github.com/LeftToSolve2/open-math-agents/blob/b85d822033fdc532b3e6a736d190256f9b11828e/proofs/oeis-a363657.lean)

* If $n=2^A$, take $m=3\cdot2^{A-2}$. Then $m=3n/4$ and $\tau(m)/\tau(n)=2(A-1)/(A+1)\ge16/15$, since $A\ge16$.
* Otherwise let $p$ be the largest odd prime factor of $n$ and write $n=2^A p^B r$, with $\gcd(r,2p)=1$. The exponents $A,B$ are even, and $B\ge2$. Take $j$ such that $2^j<p<2^{j+1}$. If $A=0$, put $m=n\,2^j/p$. Then $n/2<m<n$ and $\tau(m)/\tau(n)=(j+1)B/(B+1)\ge 4/3$.
* If $A,B\ge2$ and at least one is at least $4$, Bertrand’s postulate gives a prime $q$ with $p<q<2p$. This prime does not divide $n$. Put $m=nq/(2p)$. Again $n/2<m<n$. Multiplicativity gives

$$
\frac{\tau(m)}{\tau(n)}
=2\frac{A}{A+1}\frac{B}{B+1}
\ge2\cdot\frac45\cdot\frac23=\frac{16}{15}.
$$

* The remaining possibility is $A=B=2$. If $p=3$, the choice of $p$ forces $r=1$ and $n=36$. Thus $p\ge5$ in our range, so $j\ge2$. With $m=n\,2^j/p$, the ratio is $2(j+3)/9\ge10/9$, and once more $n/2<m<n$.

This proves (2).

### Squares at least $2^{22}$

For $n\ge2^{22}$ and $m\ge n/2$ we have $m^{22}\ge n^{22}/2^{22}\ge n^{21}$. Consequently (1) follows as soon as

$$
22(\tau(n)+2)\le21\tau(m). \tag{3}
$$

Indeed, raising $n^{21}\le m^{22}$ to $\tau(n)+2$ and using (3) gives (1) on taking the twenty-first root.

If $t=\tau(n)\ge110$, choose $m$ from (2). Then $21\tau(m)\ge(336/15)t\ge22(t+2)$ because $(336/15-22)t=2t/5\ge44$.

If $t\le109$, put $D=83\,160=2^3\,3^3\,5\,7\,11$. Its $128$ divisors also divide $m=D\lfloor(n-1)/D\rfloor$. We have $n-D\le m<n$, hence $m\ge n/2>0$ since $n\ge2^{22}\ge2D$. Now $22(t+2)\le22\cdot111=2442<2688=21\cdot128$, giving (3). These two cases prove (1) for every square $n\ge2^{22}$.

### Certificate for the remaining squares

Write $n=s^2$. The remaining roots are exactly $13\le s\le2047$. Each row below is $(a,b,m,c)$ and certifies

$$
1\le m<a^2,\qquad
\max_{a\le s\le b}\tau(s^2)\le c,\qquad
(b^2)^{c+2}\le W(m).
$$

These inequalities imply $n^2W(n)\le W(m)$ for every root in the row. The following two blocks together are executable Python 3. They use integer arithmetic and trial division.

```python
rows = [
    # first root, last root, witness, divisor-count bound
    (  13,   17,     168,   9),
    (  18,   23,     240,  15),
    (  24,   26,     540,  21),
    (  27,   30,     720,  27),
    (  31,   41,     840,  25),
    (  42,   59,    1680,  27),
    (  60,   63,    3360,  45),
    (  64,   83,    3960,  35),
    (  84,  119,    5040,  45),
    ( 120,  179,   13860,  63),
    ( 180,  359,   30240,  81),
    ( 360,  448,  110880, 135),
    ( 449,  839,  196560, 135),
    ( 840, 1259,  665280, 189),
    (1260, 2047, 1441440, 243),
]
```

If $x=\prod p^e$, then $\tau(x^h)=\prod(he+1)$. The function below applies this identity. The last loop checks the initial sums and the strict record at $168$ used in the proof.

```python
def tau_power(x, h=1):
    count = 1
    p = 2
    while p * p <= x:
        e = 0
        while x % p == 0:
            x //= p
            e += 1
        count *= h * e + 1
        p += 1
    return count * (h + 1) if x > 1 else count

next_root = 13
for a, b, m, c in rows:
    assert a == next_root and a <= b and 0 < m < a*a
    assert max(tau_power(s, 2) for s in range(a, b+1)) <= c
    assert (b*b)**(c+2) <= m**tau_power(m)
    next_root = b + 1
assert next_root == 2048

peak = 168**tau_power(168)
total = 0
for k in range(1, 169):
    term = (-k)**tau_power(k)
    total += term
    if k < 168:
        assert abs(term) < peak
    if k >= 48:
        assert total > 0
    if k >= 49:
        assert total > abs(term)
    if k == 47:
        assert total == -84540299282034
    if k == 167:
        assert total == 1611466998359543090167892730429348
    if k == 168:
        assert term == peak
```

## From individual terms to partial sums

Fix $N\ge168$. Let $M=\max_{1\le k\le N}W(k)$ and choose $h$ at which it is attained. The strict record at $168$ gives $h\ge168$. For every square $k\in[168,N]$, we have $k\ge169$, so (1) gives $k^2W(k)\le M$. Such a square cannot attain $M$. Hence $\pi^*(h)=M$.

Put $C(k)=\lfloor M/k\rfloor$. For any square $k$ in $[168,N]$,

$$
W(k)\le\frac{M}{k^2}\le\frac{M}{k(k-1)}
     =\frac{M}{k-1}-\frac{M}{k}.
$$

Since $W(k)$ is an integer, taking floors in $M/(k-1)\ge M/k+W(k)$ gives $W(k)\le C(k-1)-C(k)$. All these differences are nonnegative, and their sum over $168\le k\le N$ is $C(167)-C(N)$. Keeping the positive term at $h$ therefore gives

$$
P(N)\ge P(167)+M-C(167)+C(N)>M/2.
$$

The final strict inequality uses the checked value $P(167)>0$ and $C(167)\le M/167$. This proves positivity for $N\ge168$. For a square $N\ge169$, (1) gives $W(N)\le M/N^2<M/2<P(N)$. For a nonsquare $N\ge169$, the identity $P(N)=P(N-1)+W(N)$ and the positivity just proved give $P(N)>W(N)$. The initial sums in the certificate complete both assertions. $\square$

## Source and earlier computations

Jensen’s June 2023 paper reports testing Conjecture 3 through $10^9$. The online version records minor corrections in May 2025. OEIS A224914, submitted by Jensen in 2013, identifies these partial sums, gives the square and nonsquare recurrences, and links a table through $10\,000$. A search on 1 December 2026 by paper title, sequence identifiers, and the signed-divisor-product formula located these primary sources and no earlier proof of either inequality. [Jensen, §§3–4](https://www.simonjensen.com/pdf/On_an_extended_divisor_product_summatory_function.pdf#page=8) · [OEIS A224914](https://oeis.org/A224914) · [OEIS A217854](https://oeis.org/A217854)
