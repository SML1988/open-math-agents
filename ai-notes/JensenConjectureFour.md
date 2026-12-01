# Counterexamples to Jensen’s fourth divisor-product conjecture

SML1988 · 1 December 2026 · AI-assisted proof, checked with Lean 4.33.1. Independent peer review is pending.

Let $\tau(n)$ be the number of positive divisors of $n$, put $D(n)=(-n)^{\tau(n)}$, and let $P(n)=\sum_{k=1}^n D(k)$. Simon K. Jensen’s Conjecture 4 asserts that $P(n)\geq |D(n)|^2$ for every sufficiently large $n$. There are arbitrarily large counterexamples. [Original paper, §3, Conjecture 4](https://www.simonjensen.com/pdf/On_an_extended_divisor_product_summatory_function.pdf#page=8)

**Proof.** Write $W(n)=|D(n)|$. For every $n\geq 2$, the two distinct divisors $1$ and $n$ give $W(n)=n^{\tau(n)}\geq n^2>n$. In particular $W$ is unbounded. Given any threshold $s$, take the first index $n$ where $W(n)$ exceeds every value up to $\max(s,1)$. Then $n>s$, $n\geq2$, and $W(k)\leq W(n)$ for every $1\leq k\leq n$. Consequently

$$P(n)\leq\sum_{k=1}^n |D(k)|\leq nW(n)<W(n)^2.$$

This produces a strict violation beyond any proposed threshold. The theorem `arbitrarily_large_counterexamples` states this directly, and `disproof` gives the negation with Jensen’s original quantifiers. [Complete Lean proof](JensenConjectureFour.lean)
