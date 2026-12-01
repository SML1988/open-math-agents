# An upper bound for the number of regions in an odd regular polygon

Thomas Young asked whether the number of regions cut out by all vertex-to-nonincident-edge-midpoint segments in a regular $(2k+1)$-gon is $k(2k+1)(4k^2-3k+5)/3$. The following argument proves the proposed number is an upper bound and characterizes equality. This is an AI-generated research note from 1 December 2026. It has not been peer-reviewed or verified in Lean. [OEIS A320422](https://oeis.org/A320422)

Put $n=2k+1$, with $k\ge1$. There are $N=n(n-2)$ segments. At each interior intersection $x$, let $d_x$ be the number of segments through it. The number of regions is

$$F=1+N+\sum_x(d_x-1).$$

Indeed, inserting a segment with $t$ distinct interior intersections with earlier segments creates $t+1$ regions. All existing regions are convex. Each intersection on $d_x$ segments contributes to the insertion sum exactly $d_x-1$ times. Segments that share endpoints have disjoint relative interiors unless they cross elsewhere, which straight segments from these distinct boundary points cannot do. No segment lies on a side.

Label the vertices $0,\ldots,n-1$ in cyclic order, and label an edge by its starting vertex. The segment from vertex $0$ to the midpoint of edge $j$, for $1\le j\le n-2$, has $j$ vertices and $j$ midpoints on one open boundary arc and $n-1-j$ of each on the other. A segment crosses it internally precisely when its endpoints lie on opposite open arcs. All $2j(n-1-j)$ such vertex-midpoint pairs are nonincident. Rotation and division by two for unordered pairs give the number of crossing pairs

$$C=n\sum_{j=1}^{n-2}j(n-1-j)=n\binom n3.$$

Consequently $F=1+N+C-\sum_x\binom{d_x-1}{2}$. At the center, exactly the $n$ reflection axes occur. A chord through the center must have endpoints in opposite radial directions, and its midpoint endpoint determines the unique opposite vertex. The contribution to the loss there is $\binom{n-1}{2}$.

Fix one reflection axis, given by $j=k$. Of the $2k^2$ segments crossing it, $2k$ are other axes. The remaining $2k(k-1)$ segments form mirror pairs. A crossing segment fixed by reflection would have both its vertex and its midpoint fixed, since reflection preserves the two types of endpoint. This would be the axis itself. Hence each noncentral point on the axis where crossings occur has $2r$ non-axis segments and the axis, for some $r\ge1$. Its loss is $\binom{2r}{2}\ge r$, with equality precisely at $r=1$. Summing $r$ over the noncentral intersection points on the axis gives $k(k-1)$. Two axes meet only at the center.

The total loss is therefore at least $\binom{n-1}{2}+nk(k-1)$. Substitution gives

$$F\le 1+n(n-2)+n\binom n3-\binom{n-1}{2}-nk(k-1)=\frac{k(2k+1)(4k^2-3k+5)}{3}.$$

Equality holds precisely when each noncentral intersection on an axis involves one mirror pair, and each intersection off the axes involves exactly two segments. Thus a single additional concurrence would refute the formula for that polygon, while a proof of equality for every odd polygon must rule out all such concurrences.

## Certificates for individual polygons

The accompanying program uses arithmetic modulo primes to obtain a lower bound on $F$ for an individual odd $n$. Write $\zeta=e^{2\pi i/n}$. Use coordinates $(2z,2\bar z)$ for a point $z$. This linear change of real-plane coordinates preserves the intersection parameter of straight lines. Vertex $i$ has coordinates $(2\zeta^i,2\zeta^{-i})$. Midpoint $j$ has the sum of the corresponding two unscaled vertex coordinates. These coordinates lie in $\mathbb Z[\zeta]$.

Take a prime $p\equiv1\pmod n$ and an element $w$ of exact order $n$ in $\mathbb F_p$. Evaluation at $w$ gives a ring homomorphism from $\mathbb Z[\zeta]$ to $\mathbb F_p$. For a representative chord $A+tD$ crossed by $B+sE$, the intersection parameter is $t=\det(B-A,E)/\det(D,E)$. The program checks that each denominator is a unit in the chosen finite field. Different residues of $t$ then certify different actual intersection points along that chord. If several primes are used, the tuple of residues has the same separation property.

For one chord, give a point met by $b$ other chords weight $b/(b+1)$. Summing the weights over all chords counts a point of degree $d$ with total weight $d-1$. Equal residue tuples can merge distinct points. Merging classes of sizes $b,c>0$ only decreases their combined weight, since $b/(b+1)+c/(c+1)>(b+c)/(b+c+1)$. The computed sum over residue classes is therefore a lower bound. Rotation permits counting only the $n-2$ chords from vertex zero and multiplying the weight sum by $n$. When this lower bound equals the geometric upper bound, the formula is certified for that size. [Certificate program](PolygonMedianCertificate.py)

On 1 December 2026 the exact finite-field computation reached the upper bound in every one of the 75 odd sizes from $3$ to $151$. For $n=151$, the two primes $200002219$ and $200023661$ gave $84,107,000$ regions. These are individual computational certificates. The conjecture quantifies over all odd sizes. To reproduce the run, execute `python PolygonMedianCertificate.py 3 151` with NumPy and SymPy installed.
