# A fixed-weight maximum for the Hamming-ball problem at cutoff n − 4

**Status.** AI-generated mathematical proof, December 1, 2026. The complementary-cutoff identity was also checked by Lean 4.33.1 using the registered definitions of jumps and volume. The extremal argument below is a written proof.

Let V(n,k,d;y) count binary words with at most k adjacent changes and at Hamming distance at most d from y. Fix n ≥ 4, k = n − 4, and 2d < n. Among centers y of weight w, the word with w initial ones followed by zeros maximizes V. Complementation lets us assume w ≤ n/2. This proves Remark 4 of the source in the indicated cutoff family. [Original MathOverflow question](https://mathoverflow.net/questions/491521/volume-inequality-in-hamming-ball-with-total-variation-constraint)

## Reduction to cyclic intervals

Flip every odd-indexed bit of the candidate and the center, starting at index zero. This preserves Hamming distance and changes a word's number J of jumps to n − 1 − J. The loss from the full Hamming ball at cutoff n − 4 therefore equals the number of transformed words with at most two jumps inside that ball. These words are the indicators of circular intervals, including the empty and full sets. Their number is A = 2 + n(n − 1). Each unordered pair of distinct boundary positions gives two complementary proper intervals.

For the transformed center use signs tᵢ = (−1)ⁱ(1 − 2yᵢ), and let S be their sum. The distance from the transformed center to an interval I is (n − S + 2∑ᵢ∈I tᵢ)/2. Thus distances for an interval and its complement add to n. The n prefix sums Uᵢ = ∑ⱼ₍ⱼ<ᵢ₎ tⱼ record the nonwrapping arc sums as Uⱼ − Uᵢ for i < j.

## Even length

Write n = 2m. For radius m − 1, let C count intervals at distance exactly m, including empty and full when applicable. The loss is (A − C)/2. For radius m − 2 the loss is the number of complementary interval pairs outside the central distance band [m − 1,m + 1]. For smaller radii the two-block center attains the full ball, since changing one bit adds at most two jumps and the center has at most one linear jump.

The extremal values at the two-block center are

| Center weight | Maximum C at radius m − 1 | Minimum loss at radius m − 2 |
| --- | --- | --- |
| w = 2l | 2 + 4 binom(m,2) − 2l(m − l) | l(m − l) |
| w = 2l + 1 | 2[binom(m,2) + (l + 1)(m − l)] | binom(m − l,2) + binom(l + 1,2) |

To prove the bounds, put h = S/2 and divide the prefix positions into m pairs (U₂ᵢ,U₂ᵢ₊₁). Refer to the step between a pair's positions as its orientation, either +1 or −1. A proper interval pair lies at the midpoint exactly when its prefix difference, taken in increasing index order, is h. The central band at the second radius permits differences h − 1,h,h + 1.

**Even weight, h = 0.** Exactly l pairs point in one orientation and m − l in the other. Within a single pair the heights differ. Between two pairs of the same orientation there are at most two equal-height comparisons, since equal heights must have equal parity. Between opposite orientations at most one comparison can give equality. This yields at most 2 binom(m,2) − l(m − l) midpoint boundary pairs. The empty and full intervals are at the midpoint. Further, between any two opposite orientations at least one same-parity comparison has absolute difference at least two. The two same-parity differences differ by two and are even. This gives at least l(m − l) losses at radius m − 2. At the sorted center all even-time heights coincide, and the odd-time heights are their two neighbors in groups of sizes l and m − l. Both bounds are attained.

**Even weight, h ≠ 0.** Here h is even. Within either parity class of m prefix positions, heights at distance |h| lie across the bipartition given by the parity of floor(Uᵢ/|h|). There are at most floor(m²/4) such pairs in each class. Thus C ≤ 4 floor(m²/4) ≤ m², which does not exceed the tabulated even-weight maximum because (m − 2)² ≥ 0 and l(m − l) ≤ m²/4. At the second radius, same-parity comparisons can lie in the permitted band only at difference h. Empty and full contribute one loss as well. Thus there are at least m(m − 1) − 2 floor(m²/4) + 1 losses. This is at least floor(m²/4) for integer m ≥ 2, as is seen by separating the two parities.

**Odd weight.** By cyclically rotating the signed word and changing its overall sign if needed, one may take the number a of ones at the even positions of y to be at most the number b at odd positions. Rotating y into this position preserves the interval comparison, since n is even and the transformed center changes by an ordinary rotation and possibly complementation. Then h = b − a is positive and odd. There are m − a positive pair orientations and a negative ones. For an earlier pair (u,u+e) and a later pair (v,v+f), the two cross-parity differences are v+f−u and v−u−e. If e=f these are distinct and at most one equals h. For opposite orientations both may equal h. Inside a pair the difference can equal h only if h = 1 and the orientation is positive. Thus the number of midpoint boundary pairs is at most

    binom(m,2) + a(m − a) + (m − a) · 1[h = 1].

Since w = 2l + 1 ≤ m and a ≤ l, this is at most binom(m,2) + (l + 1)(m − l). For the second radius, all m² cross-parity comparisons except these midpoint comparisons are outside the central band. Subtracting the midpoint bound from m² gives the tabulated minimum loss.

For attainment, put the initial 2l + 1 ones consecutively and reverse all t signs. Then h=1. With b' = m − l − 1 the prefix sequence is a block of length 2l + 1 alternating 0,1, ending at 0, followed by a block of length 2b' + 1 alternating 1,2, ending at 1. Counting earlier-lower pairs at distance one gives l(l + 1)/2 + b'(b' + 1)/2 + (l + 1)(b' + 1) + l b', equal to the claimed midpoint bound. All same-parity differences are 0 or 2, and the empty and full intervals lie in the central band. This also attains the second bound.

## Odd length

Write n = 2m + 1. At d = m exactly one member of every complementary interval pair lies in the ball. For a sorted center the transformed signs, up to rotation and overall sign, alternate except at the closing edge. This follows because the internal change of the sorted word moves the one defective cyclic edge of the alternating signs. Consequently every sorted center has the same volume as the constant center. At d ≤ m − 2 this gives the full ball, since 2d ≤ k at the constant center.

At d = m − 1 the minimum loss is binom(m + 1,2). Reverse all signs if needed so S is positive. For S = 1 an interval contributes to the loss precisely when its sign sum is negative. There are m negative edges. Each gives a negative singleton. For any two distinct negative edges, the two inclusive circular arcs starting at one and ending at the other have total sum −1, since they double-count the two negative endpoints. Choose one with negative sum. A negative arc is proper and identifies its endpoints, so these choices give binom(m,2) further distinct intervals. In the alternating pattern with one pair of consecutive positive edges, a negative interval must start and end with a negative edge and avoid the positive-positive seam. There is exactly one such arc for each pair of negative endpoints, allowing coincident endpoints for singletons. This gives equality.

For odd S ≥ 3, write h = (S − 1)/2. A complementary pair with both distances in the middle layers m and m + 1 must have prefix difference h or h + 1. Its endpoints differ by ±h modulo S. Since gcd(h,S) = 1, this residue adjacency defines a cycle on S vertices with a proper three-coloring. Hence there are at most floor(n²/3) such unordered endpoint pairs, by bounding the sum of the three cross-color products. The empty and full pair is outside the middle. The alternating center has 1 + binom(n,2) − binom(m + 1,2) middle pairs. This is at least floor(n²/3) for m ≥ 2. For m ≥ 4 this follows from (m − 1)(m − 4) ≥ 0, and m = 2,3 give equality after taking the floor. Thus the alternating choice minimizes the loss.

## Verification and remaining question

The [finite checker](HammingCutoffCheck.py) checks these closed-form maxima by exact integer Walsh convolution across every center and every admissible radius at lengths 4 through 19. The [Lean proof](HammingJumpDual.lean) proves the complementary-cutoff identity for every n,k,d with k < n − 1. Its axiom audit lists propext, Classical.choice and Quot.sound. The general fixed-weight comparison and the registered main inequality across arbitrary cutoffs remain open.

Peer review of the extremal argument is pending. [Project work board](https://lefttosolve.com/api/desk/board?problem=mo-491521)
