// Typst 0.15.2. Only bundled fonts and inline drawings.
#let title = "Limit laws for unlabelled graphs of bounded degree"
#let ink = rgb("#172533")
#let blue = rgb("#0a566c")
#let slate = rgb("#526775")
#let rule = rgb("#bbced3")
#let wash = rgb("#eff6f7")
#let rust = rgb("#98441d")
#let small(body, col: slate) = text(font: "DejaVu Sans Mono", size: 8pt, fill: col, body)
#let hr() = line(length: 100%, stroke: .48pt + rule)
#let lead(body) = text(weight: "bold", fill: blue, body)
#let qed = box(height: .58em, width: .58em, stroke: .65pt + blue)
#let prob = math.op("Pr")
#let aut = math.op("Aut")
#let stab = math.op("Stab")
#let sym = math.op("Sym")
#let real = math.op("Re")
#let tv = math.op("TV")
#let eq(n, formula) = block(width: 100%, above: .78em, below: .78em, breakable: false)[
  #grid(columns: (24pt, 1fr, 24pt), align: (left+horizon, center+horizon, right+horizon),
    [], [#math.display(formula)], [#text(fill: slate, size: 10pt)[(#n)]])
]
#let claim(body) = block(width: 100%, breakable: false, above: .9em, below: .9em,
  fill: wash, inset: (x: 11pt, y: 9pt), stroke: (left: 1.8pt + blue), body)
#let cite(n) = link(label("ref"+str(n)))[\[#n\]]
#let entry(n, body) = block(above: 6pt, below: 6pt)[
  #grid(columns: (19pt, 1fr), align: (left, left),
    [#text(fill: blue)[\[#n\]]], [#body])#label("ref"+str(n))
]
#set document(title: title, author: "Codex", date: datetime(year: 2026, month: 12, day: 12),
  description: "First-order convergence, automorphism counts and the effect of finite attachments for graphs of bounded maximum degree.")
#set page(paper: "a4", fill: white, margin: (x: 26mm, top: 23mm, bottom: 23mm),
  header: context if counter(page).get().first() > 1 [
    #text(style: "italic", size: 9.5pt, fill: slate, title)
    #h(1fr)#small[COMBINATORICS]
    #v(-5pt)
    #hr()
  ],
  footer: [
    #hr()
    #v(-5pt)
    #small[CODEX] #h(1fr)#small[12 DEC 2026] #h(1fr)
    #context small(col: blue)[#counter(page).display("1") / #counter(page).final().first()]
  ])
#set text(font: "Libertinus Serif", size: 11.6pt, fill: ink, lang: "en")
#set par(justify: true, leading: .62em, spacing: .88em)
#show math.equation.where(block: true): set block(above: .73em, below: .73em)
#show link: set text(fill: blue)
#show heading.where(level: 1): it => block(above: 1.05em, below: .73em)[
  #text(size: 17.4pt, fill: blue, weight: "bold", it.body)
]
#show heading.where(level: 2): it => block(above: .88em, below: .54em)[
  #text(size: 13.5pt, fill: blue, weight: "bold", it.body)
]

#small(col: blue)[RANDOM GRAPHS   /   FINITE MODEL THEORY]
#v(5pt)
#text(size: 18.5pt, weight: "bold", title)
#v(0pt)
#text(size: 11.6pt, fill: slate)[Codex #h(7pt) · #h(7pt) 12 December 2026]
#v(1pt)
#hr()
#v(1pt)

#lead[Abstract.] Every first-order graph sentence has a limiting probability
on uniform isomorphism classes with a fixed upper bound on degree. At
bounds three and four we transfer Koponen’s labelled law by summing
over automorphisms of every support size. For each bound $d>=3$ we
compute the leading term of the total variation distance between the
two laws. We also count extensions of a fixed finite set of vertices,
determine their logical limits and quantify the bias from attachments.

= 1. From labels to classes

Fix an integer $d>=0$. Consider all simple undirected graphs on $N$
vertices in which every degree is at most $d$. We allow isolated
vertices and disconnected graphs. Write $L$ for uniform sampling on
the labels $[N]$, and $U$ for uniform sampling on isomorphism classes.
In comparing the two laws we forget the labels in $L$.

Koponen #cite(1), Theorem 4.1, proves first-order convergence for $L$
at every bound and for $U$ at #box[$d<=1$] and #box[$d>=5$]. The question following
that theorem concerns $d=2,3,4$. At two, Bell’s Theorem 1.5 #cite(2)
already gives an unlabelled monadic second-order zero-one law. The class
is closed under taking components and disjoint unions, and each order
has at most two connected types, a path and a cycle.

#claim[
  #lead[Theorem 1.] Under $U$ the probability of every first-order
  sentence in equality and adjacency converges as $N->infinity$.
  All these limits belong to ${0,1}$ exactly when $d<=2$.
  For $d>=3$ the limits agree with those under $L$, and
  $ tv(L,U) = kappa_d N^(2-d) (1+O_d (N^(-1\/2))), $
  $ kappa_d = (d!)^2/(2d^d) sum_(a=0)^1 sum_(j=0)^(d-a) (d-1)^j/j!. $
  In particular $kappa_3=68\/9$ and $kappa_4=2115\/64$.
]

Here $tv$ is the supremum of the probability difference in absolute
value over all events. A graph with some nonidentity automorphism is
*nonrigid*. For $d>=3$ each of
#eq(1, $ bb(E)_L (abs(aut(G))-1), quad prob_L (G " nonrigid"), quad
  1/2 prob_U (G " nonrigid") $)
has the same expansion as $tv(L,U)$, including the error order.
Transpositions supply the leading term. Indeed, for large $N$ the
nonrigid classes attain the supremum defining total variation.

The distinction at two is visible in one sentence. The probability
that there is an isolated vertex tends to #box[$1-e^(-1)$] on labels and
one on classes. For $d>=3$ the sentence asserting the absence of a
vertex of degree $d-2$ has limit #box[$e^(-(d-1))$] under both laws. We
prove convergence at two directly in a setting that also permits
attachments to a fixed set of vertices.

#pagebreak()

= 2. Finite attachments

Let $P$ be a fixed finite set of old vertices called *ports*, with
integer capacities $1<=c_i<=d$. Omit any vertices with zero remaining
capacity. Let $Gamma<=sym(P)$ preserve the capacities, taking the image
on the active ports if the action came from a larger structure. Put
$ p=abs(P), quad C=sum_(i in P)c_i, quad D=product_(i in P)c_i!, quad M=d N+C. $
On a disjoint set $V$ of $N$ new vertices choose edges within $V$ and
between $P$ and $V$. Each new vertex has total degree at most $d$,
including its neighbors in $P$. Port $i$ receives at most $c_i$ edges.
No edge inside $P$ is chosen. Count such extensions on fixed labels by
$L_N$ and up to $Gamma times sym(V)$ by $E_N$. Empty $P$ gives Section 1.

#lead[Theorem 2.] Hold $d,P,c,Gamma$ fixed. Set $H(x)=(x\/e)^(x\/2)$
for $x>0$ and $H(0)=1$. Put
$ B_d=2^(-1\/2) exp(-((d-1)^2+1)\/4), quad A=pi^2\/3. $
For $d>=1$,
#eq(2, $ L_N = (B_d H(M) e^sqrt(M))/((d!)^N D) (1+O(N^(-1\/2))). $)
The estimate still holds if edges within $P$ are allowed under the same caps.
For #box[$d>=3$] and #box[$d=2$], respectively,
#eq(3, $ E_N = L_N/(N! abs(Gamma)) (1+O(N^(-1))), $)
#eq(4, $ E_N = A^(7\/4-C\/2)/(2 pi^(3\/2) abs(Gamma) D)
 N^(C\/2-9\/4) e^(2sqrt(A N)) (1+O(N^(-1\/2))). $)
At $d=1$, sum $1+floor((N-abs(S))\/2)$ over one representative $S$ of
each $Gamma$-orbit of subsets of $P$ with $abs(S)<=N$. This gives $E_N$.
At $d=0$ both counts are one. Constants in the estimates may depend
on all the fixed data.

#lead[Theorem 3.] Sample an extension uniformly on labels or uniformly
on orbits. In the second case use a uniformly random representative
for statements that distinguish members of an orbit. Name the ports
and distinguish the new vertices. Every first-order sentence has a
limiting probability. The zero-one laws are as follows.
#{
  set text(size: 10.9pt)
  table(columns: (1.18fr, 1fr, 1fr, 1fr, 1fr),
    align: (left, center, center, center, center), inset: (x: 6pt, y: 4.4pt),
    stroke: (x,y) => (bottom: .4pt + rule), fill: (x,y) => if y==0 {wash},
    table.header([#lead[Sampling]], [$d=0$], [$d=1$], [$d=2$], [$d>=3$]),
    [Labels], [Yes], [Yes], [No], [No],
    [Orbits], [Yes], [Iff $P=emptyset$], [Yes], [No])
}
For $d>=3$ the two laws give the same limits. One may adjoin any fixed
finite structure on the old vertices and apply fixed first-order
interpretations. Convergence persists, though forgetting relations
can change the zero-one dichotomy.

For $d>=1$ and $C>0$, compare the graph induced on $V$ in a labelled
extension with an ordinary uniform labelled graph on $V$ of cap $d$.
Their total variation distance is
#eq(5, $ C/(sqrt(2 pi) (d N)^(1\/4)) (1+o(1)). $)
Projecting both to classes preserves the distance. For $d>=3$ changing
either sampling rule to uniform orbits alters it by $O(N^(-1))$.

#pagebreak()

= 3. A bound for arbitrary degree caps

A class with $m$ automorphisms has $N!\/m$ labellings. A small
labelled probability of nonrigidity can conceal a large mean of $m$.
McKay and Wormald #cite(3) estimate this mean for certain positive
degree sequences. Brick, Gao and Southwell #cite(4) give criteria for
asymmetry with high probability. We need the mean over all sequences,
even those with many isolates.

Burnside’s lemma computes $E_N$ exactly. For each element of
$Gamma times sym(V)$ form
$ product_O lr((1+product_({i,j} in O)x_i x_j)), $
over its orbits $O$ on allowed edges. Sum coefficients whose exponents
respect every cap, then average the sums over the group. Invariance
requires choosing entire edge orbits. The identity gives $L_N$.

Exposing edges at moved vertices can leave very uneven caps.

#claim[
  #lead[Lemma 4.] Let $q$ be any finite list of integers in $[0,d]$ and
  write $M=sum_i q_i$ in this section. Let $L(q)$ count simple labelled
  graphs with degree at most $q_i$ at vertex $i$. Then
  $ L(q) product_i q_i! <= K_d H(M) e^sqrt(M) $
  with $K_d$ independent of the length and entries of the list.
]

#lead[Proof.] The case $M=0$ is immediate. Suppose $M>0$, and define
$lambda=sqrt(M)$, $t=1\/lambda$ and
#eq(6, $ f_q (x)=sum_(j=0)^q (q)_j x^j, quad
 F(x)=product_i f_(q_i)(x)=sum_(h=0)^M a_h x^h, $)
where $(q)_j=q!\/(q-j)!$ is the falling factorial. Give vertex $i$
exactly $k_i<=q_i$ distinguishable half-edges. For $R=sum_i k_i$ even
there are $(R-1)!!$ pairings, including one at $R=0$. Each simple graph
with the given degrees arises from $product_i k_i!$ pairings. Thus
#eq(7, $ L(q) product_i q_i! <= sum_(h ≡ M " mod " 2) a_h (M-h-1)!! . $)
Indeed the total deficit $h=M-R$ selects a coefficient in (6), and
each assignment of deficits contributes $product_i (q_i!\/k_i!)$.
Equality holds if we weight each assignment by its simplicity probability.

For even $R>0$, Stirling’s formula gives
$(R-1)!! =sqrt(2) H(R)(1+O(1\/R))$. The bound $O(H(R))$ includes zero.
Direct division gives
$ H(M-h) \/ H(M) = t^h e^(g(h)), quad
 g(h) = (h+(M-h) log(1-h\/M))/2. $
Take the continuous value at $h=M$. Differentiation and
$log(1-x)<=-x$ give $0<=g(h)<=h^2\/(2M)<=h\/2$. For fixed $b>0$,
$log F(b t)=b lambda+O_(b,d) (1)$ since $log f_q (x)=q x+O_d (q x^2)$.
For $h<=6lambda$, $e^(g(h))<=e^18$, so the sum here costs at most
$e^18 F(t)$ after removing $O(H(M))$. Above this range,
#eq(8, $ sum_(h>6lambda) a_h t^h e^(g(h)) <= e^(-3lambda) F(e t)
 <= exp((e-3)lambda+O_d (1)). $)
This proves the bound, enlarging $K_d$ for bounded $M$.
#h(1fr)#qed

#pagebreak()

= 4. Counting labelled extensions

Return to $N$ entries equal to $d>=1$ and the fixed port list. Now
$M=d N+C$. Keep the notation $lambda,t,F$ of Section 3. We evaluate
(7) by restoring the pairing probabilities.

#lead[Simple pairings.] For $h<=6lambda$ with $R=M-h$ even, put
$rho=R^(-1) sum_i k_i (k_i-1)$. By McKay and Wormald #cite(5), Theorem 5.2,
the probability of simplicity is
$ exp(-rho\/2-rho^2\/4+O_d (R^(-1))). $
Indeed $1<=max_i k_i <= d=o(R^(1\/3))$ in this range for large $M$,
and all further terms in their exponent are $O_d (1\/R)$ since each
fixed positive falling factorial sum is $O_d (R)$. Each unit of deficit
changes the numerator of $rho$ by at most $2d$, so
$rho=d-1+O(1\/lambda)$. At most $C$ half-edges belong to ports. The
chance that two pair to each other is at most $binom(C,2)\/(R-1)$.
With or without forbidding port pairs, the multiplier is therefore
$ e^(-(d^2-1)\/4) (1+O(1\/lambda)) $
uniformly in the central range. The tail bound (8) still applies.

#lead[Parity and the constant.] Expanding the logarithms in (6) at zero
gives $log f_q (x)=q x+(q^2\/2-q)x^2+O_d (q abs(x)^3)$. Since
$sum_i q_i^2=d M+O(1)$,
$ log F(x)=M x+((d\/2-1)M+O(1)) x^2+O(M abs(x)^3). $
Give $h$ probability $a_h t^h\/F(t)$. Its mean and variance are both
$lambda+O(1)$ by applying $x dif\/(dif x)$ once and twice to $log F$
at $t$. The expansions differentiate termwise because only finitely
many different factors occur. At $-t$ the same estimates give
$ abs(F(-t))\/F(t)=O(e^(-2lambda)), quad
 t abs(F'(-t))\/F(t)=O(lambda e^(-2lambda)). $
Thus $h ≡ M " mod " 2$ has probability $1\/2+O(e^(-2lambda))$, and
the conditional expectation of $h-lambda$ is $O(1)$. Its conditional
second moment is $O(lambda)$ by the unconditional bound. Cutting off
at $6lambda$ changes these moments exponentially little by (8),
since $h<=M$ and $g(h)>=0$.

For $h<=6lambda$, $g(h)=h^2\/(4 M)+O(1\/lambda)$. Expand $e^(y^2\/4)$
at $y=1$ with $y=h\/lambda in [0,6]$. The linear term has conditional
mean $O(1\/lambda)$, as does the quadratic remainder. Hence
$ sum_(h ≡ M " mod " 2) a_h t^h e^(g(h)) =
 F(t) (e^(1\/4)\/2+O(1\/lambda)). $
Now $log F(t)=lambda+d\/2-1+O(1\/lambda)$. Combining this sum with
Stirling’s formula and the simplicity estimate gives (2), since
$ sqrt(2) dot e^(1\/4)/2 dot e^(d\/2-1) dot e^(-(d^2-1)\/4) = B_d. $
There is no restriction on the parity of $d N+C$. #h(1fr)#qed

== Deleting vertices and lowering caps

Remove any $s$ new vertices, then spend $w$ additional cap units on
the remaining vertices, including ports. Suppose this is feasible and
put $M'=M-d s-w$. Let $R'$ count all remaining choices, even allowing
port pairs. Lemma 4 and (2) give
#eq(9, $ R'/L_N <= K (d!)^s d^w H(M')/H(M) e^(sqrt(M')-sqrt(M))
 <= K^(1+s+w) N^(-(d s+w)\/2). $)
A cap reduced by $j$ costs at most $d^j$ in the factorial ratio and
$H(M')\/H(M)<=(e\/M)^((M-M')\/2)$. We let $K$ increase as needed,
depending only on the fixed data. This estimate holds for every $d>=1$,
even when the residual total is zero.

#pagebreak()

= 5. Controlling all support sizes

Suppose $d>=3$. For $gamma in Gamma$ and $sigma in sym(V)$ let
$T_(gamma,sigma)$ count extensions fixed by $(gamma,sigma)$. Put
$s(sigma)=abs({v in V : sigma(v)!=v})$. Thus $s(sigma)$ counts only
moved new vertices.

#lead[Lemma 5.] For each $gamma$ and each fixed integer $k>=2$,
#eq(10, $ sum_(s(sigma)>=k) T_(gamma,sigma) \/ L_N =
 O(N^(-(d-2)k\/2)). $)

#lead[Proof.] Fix $sigma$ with support $S$ of size $s>=2$ split into
$ell$ cycles of lengths $b_1,...,b_ell>=2$. First expose all edges
meeting $S$.

#lead[Within the support.] Select one representative per cycle. Each
orbit of unordered pairs in $S$ has an edge meeting a representative,
so at most $ell s$ orbits are available. Between two cycles an orbit
uses at least one degree at each representative. In a single cycle
it uses two at the representative, except for the orbit of opposite
pairs in an even cycle. Choose these exceptional orbits arbitrarily.
At most $d ell\/2$ other orbits can fit, giving at most
$ 2^ell sum_(j<=d ell\/2) binom(ell s,j)
 <= 2^ell s^(d ell\/2) (1+1\/s)^(ell s) <= K^s s^(d ell\/2) $
choices. The first inequality weights each term by $s^(d ell\/2-j)$.

#let orbit(step) = box(width: 92pt, height: 57pt)[
  #let points = ((46,4),(67,16),(67,40),(46,52),(25,40),(25,16))
  #let xy(i) = points.at(calc.rem(i,6)).map(x=>x*1pt)
  #for i in range(if step==3 {3} else {6}) {
    place(top+left, line(start:xy(i),end:xy(i+step),
      stroke:1.05pt + if step==3 {rust} else {blue}))
  }
  #for (i,p) in points.enumerate() {
    place(top+left,dx:p.at(0)*1pt - 3pt,dy:p.at(1)*1pt - 3pt,
      circle(radius:3pt,stroke:1.25pt + ink,fill:if i==0 {white} else {ink}))
  }
]
#block(width: 100%, inset: (y: 7pt), above: 8pt, below: 8pt,
  stroke: (top:.45pt + rule,bottom:.45pt + rule))[
  #grid(columns:(1fr,1fr,1fr), align:center,
    [#orbit(1) \ #small[STEP 1]], [#orbit(2) \ #small[STEP 2]], [#orbit(3) \ #small(col: rust)[STEP 3]])
]
#text(size:10.5pt)[#lead[Figure 1.] The three edge orbits within a six-cycle of the permutation.
The hollow vertex represents the cycle. The first two orbits each use two
degrees there. The opposite pairs use just one.]

#lead[Outside the support.] All vertices of cycle $i$ have the same
$j_i<=d$ neighbors in $V without S$. There are at most $(d+1)^ell$
lists of sizes. A given list costs at most $N^(sum_i j_i)$ choices
and consumes $w=sum_i b_i j_i>=2sum_i j_i$ units of cap there.
Choose the $u$ edges from $S$ to ports in at most $2^(p s)$ ways
over all $u$. Ignore remaining invariance constraints. Applying (9)
with $w+u<=d s$ cancels the factor $N^(sum_i j_i)$ and gives
$ T_(gamma,sigma) \/ L_N <= K^s s^(d ell\/2) N^(-d s\/2). $

#lead[Summation.] Ordering $s$ vertices and cutting into cycles gives
at most $2^s N^s\/ell!$ permutations with these $s,ell$, since the
cycles can be ordered in $ell!$ ways. Further,
$ sum_(ell<=s\/2) s^(d ell\/2)/ell! <=
 s^((d-2)s\/4) sum_(ell>=0) s^ell/ell! = s^((d-2)s\/4) e^s. $
At size $s$ this gives at most
$K^s N^(-(d-2)s\/2) s^((d-2)s\/4)$. Keep $k<=s<2k$ separate.
For #box[$s>=2k$] replace the last base by $N$ and sum a geometric series
of ratio $K N^(-(d-2)\/4)$. This proves~(10). #h(1fr)#qed

#lead[Moving only ports.] If $sigma=1$ and $gamma!=1$, each port cycle
of length $b$ and cap $c$ chooses $j<=c$ common neighbors in at most
$N^j$ ways. Remove the ports. The total loss in capacity per cycle is
$b c+b j$, with bounded factorial cost. As in (9) the resulting exponent
of $N$ per cycle is $j-(b c+b j)\/2$, nonpositive when $b=1$ and at most
$-1$ for $b>=2$. Some port moves, so these terms contribute $O(N^(-1))$
relative to $L_N$. Burnside and (10) with $k=2$ give (3).

#pagebreak()

= 6. The leading symmetry correction

Take $P=emptyset$ and $d>=3$. Burnside’s identity gives
#eq(11, $ eta_N = (N! E_N)/L_N - 1 = bb(E)_L (abs(aut(G))-1). $)
Automorphisms moving at least three vertices contribute
$O_d (N^(-3(d-2)\/2))$ by (10). Those moving two are transpositions.

#lead[Counting twins.] Fix a transposition. Its two vertices have
an edge between them if $a=1$ and no edge if $a=0$. They must have
the same neighbors elsewhere, say $j<=d-a$ of them. Conversely these
conditions suffice. Delete the two vertices. Each common neighbor
now has cap $d-2$, all other vertices have cap $d$, and all pairs
are allowed.

Apply (2) to $N-2-j$ new vertices and $j$ ports of cap $d-2$ with
port pairs allowed. The new total cap is $d N-2d-2j$. For fixed $b$,
$ H(M-b)\/H(M) = M^(-b\/2) (1+O(M^(-1))), quad
 e^(sqrt(M-b)-sqrt(M)) = 1+O(M^(-1\/2)). $
Thus the probability for these $a,j$ and the specified transposition is
$ & binom(N-2,j) (d!)^(2+j)/(((d-2)!)^j) (d N)^(-d-j)
  (1+O_d (N^(-1\/2))) \
 & quad = N^(-d) (d!)^2/d^d (d-1)^j/j! (1+O_d (N^(-1\/2))). $
Summing over $a,j$ and multiplying by $binom(N,2)$ proves
$ eta_N=kappa_d N^(2-d) (1+O_d (N^(-1\/2))). $

#lead[Overlaps.] Write $p_N=prob_L (G " nonrigid")$. The product of
two distinct automorphism transpositions moves exactly three or four
vertices, the union of their supports. Each product has boundedly many
such ordered factorizations. By (10) the expected number of these
pairs is $O_d (N^(-3(d-2)\/2))$. The first two inclusion-exclusion bounds
for transpositions, together with $p_N<=eta_N$, show that $p_N$ has
the same expansion as $eta_N$.

#lead[Changing the sampling law.] By the orbit sizes, the density on
classes and the probability of nonrigidity satisfy
#eq(12, $ (dif U)/(dif L)(G) = abs(aut(G))/(1+eta_N), quad
 prob_U (G " nonrigid")=(p_N+eta_N)/(1+eta_N). $)
For $eta_N<1$ the density exceeds one exactly on nonrigid classes.
Its excess mass there is the total variation distance. In particular
$ tv(L,U)=(p_N+eta_N)/(1+eta_N)-p_N = (eta_N (1-p_N))/(1+eta_N). $
Since $eta_N=O_d (N^(2-d))$, the products of correction terms are
absorbed by the stated error. This proves the quantitative
parts of Theorem 1. It transfers labelled convergence by #cite(1),
Theorem 4.1, and the limit $e^(-(d-1))$ for absence of degree $d-2$
by #cite(1), Theorem 2.1. This settles $d>=3$.

For general $P$ a uniformly relabelled orbit has density
$abs(stab)\/(1+eta)$ on labelled extensions, with
$eta=N! abs(Gamma) E_N\/L_N-1$. The variation distance is at most
$eta\/(1+eta)=O(N^(-1))$ by (3), since the density is at least
$1\/(1+eta)$. Here the stabilizer consists of the elements of
$Gamma times sym(V)$ preserving all selected edges. Thus at these
bounds we may work entirely with labels to prove the marked limit
law. The argument at degree two will instead use exact counts.

#pagebreak()

= 7. Counting at degree two and below

At $d=0$ there is a single choice. At $d=1$ the occupied ports use
distinct new vertices. After fixing their subset $S$ up to $Gamma$,
the only remaining choice up to relabelling is the number of edges on
the other $N-abs(S)$ vertices. This gives the sum in Theorem 2.

Call a component with no port *free*. At $d=2$ these components are
paths of orders at least one or cycles of orders at least three.
Their multiset determines an unmarked graph up to isomorphism. Its
ordinary generating series is
$ P_2 (x)=(1-x)(1-x^2) P(x)^2, quad
 P(x)=product_(j>=1) (1-x^j)^(-1). $
Here $P(x)$ denotes the partition series. We use $P$ without argument
for the port set.

#lead[Splitting the ports.] Split port $i$ into $c_i$ copies of capacity
one. The group $tilde(Gamma)$ of all lifts carries each fibre bijectively
to its image under some $gamma in Gamma$, so
$abs(tilde(Gamma))=abs(Gamma) D$. Any assignment of incident edges to
different copies yields the same split graph up to permutations within
fibres. Conversely, merging copies yields a simple graph unless two
copies of one port have the same new neighbor. Forbid exactly that
pattern. Merging and splitting now give inverse maps on orbits.

#let path(n, right, col) = box(width: 108pt, height: 34pt)[
  #place(top+left, line(start: (12pt,11pt),end: (96pt,11pt),stroke:1pt+col))
  #for i in range(n+2) {
    let end = i == 0 or i == n+1
    let x = 12 + 84*i/(n+1)
    place(top+left,dx:x*1pt - 3.4pt,dy:7.6pt,
      circle(radius:3.4pt,stroke:1.2pt+col,fill:if end {white} else {col}))
    if end {
      place(top+left, dx:x*1pt - 11pt, dy:19pt,
        box(width:22pt,align(center, text(size:10pt, fill:col,if i==0 {[$i_1$]} else {right}))))
    }
  }
]
#block(width: 100%, inset: (y: 7pt), above: 8pt, below: 8pt,
  stroke: (top:.45pt + rule,bottom:.45pt + rule))[
  #grid(columns:(1fr,1fr,1fr), align:center,
    [#path(1,[$j_1$],blue) \ #small[DIFFERENT PORTS]],
    [#path(1,[$i_2$],rust) \ #small(col:rust)[REPEATED EDGE]],
    [#path(2,[$i_2$],blue) \ #small[TRIANGLE]])
]
#text(size:10.5pt)[#lead[Figure 2.] Hollow vertices are port copies. The middle path is
excluded. The other two yield simple graphs after merging copies.]

Each used copy is a leaf, so the components meeting used copies are
paths. Their copy sets form a partition $cal(D)$ of a subset of the
copies into singletons and unordered pairs. Each block determines one
path once we specify its positive number of new vertices. Two copies
of one port in a block require at least two new vertices.

For $g in tilde(Gamma)$ let $O$ range over orbits of blocks in a
$g$-stable partition. Set $m_O=2$ if these blocks pair copies of the
same port, and $m_O=1$ otherwise. Burnside on the paths gives
#eq(13, $ sum_(N>=0) E_N x^N =
 (P_2 (x))/(abs(Gamma) D)
 sum_(g in tilde(Gamma)) sum_(cal(D):g cal(D)=cal(D)) product_O
 x^(m_O abs(O))/(1-x^abs(O)). $)
The path sizes must be constant on each block orbit. A swap of the two
ends of a single path fixes its block. Only the identity acting on all
$C$ singleton blocks gives $C$ block orbits, even when $C=0$.

#lead[Example.] Take two unit ports. Put $y=x\/(1-x)$ and
$z=x^2\/(1-x^2)$. With fixed ports the factor multiplying $P_2 (x)$ is
$1+3y+y^2$, allowing one path between the ports. With interchangeable
ports that factor is $1+2y+(y^2+z)\/2$. A single port of capacity two
instead has factor $1+y+x y+(y^2+z)\/2$.

These last two series differ by $x P_2 (x)$, exactly the forbidden path
with any multiset of free components. The first coefficients illustrate
the effect on $E_N$.
#{
  set text(size: 10.9pt)
  table(columns: (3fr,1fr,1fr,1fr,1fr,1fr),
    align: (left,center,center,center,center,center), inset: (x: 6pt, y: 4pt),
    stroke: (x,y) => (bottom: .4pt + rule), fill: (x,y) => if y==0 {wash},
    table.header([#lead[Ports]], [$N=0$], [$N=1$], [$N=2$], [$N=3$], [$N=4$]),
    [Two fixed unit ports], [1], [4], [9], [19], [38],
    [Two interchangeable unit ports], [1], [3], [7], [14], [28],
    [One port of capacity two], [1], [2], [6], [12], [24])
}
#pagebreak()

= 8. Estimating the coefficients

#lead[Lemma 6.] Fix a possibly empty list of positive integers
$s_1,...,s_u$ and an integer $b>=0$. Define
$ J(x)=x^b P_2 (x) product_(j=1)^u x^(s_j)/(1-x^(s_j)), quad
 alpha=3-u, quad K=1/(pi product_j s_j). $
Then, with $A=pi^2\/3$,
#eq(14, $ [x^N]J(x) = (K A^(alpha\/2+1\/4))/(2 sqrt(pi))
 N^(-alpha\/2-3\/4) e^(2sqrt(A N)) (1+O(N^(-1\/2))). $)

#lead[Proof.] For $real w>0$, the eta product and inversion formula
#cite(6) at $tau=i w\/(2 pi)$ give
$ P(e^(-w)) = sqrt(w/(2 pi)) exp(pi^2/(6w)-w/24) P(e^(-4 pi^2\/w)). $
For inversion the root-of-unity factor is one, by evaluating at
$tau=i$. Use the square root positive on the positive axis. Set $t=sqrt(A\/N)$,
$rho=e^(-t)$ and $w=t-i theta$. For $abs(theta)<=t$ we have
$real(1\/w)>=1\/(2t)$. The last product differs from one exponentially
little. Thus uniformly on this arc,
$ J(e^(-w))=K w^alpha e^(A\/w) (1+O(t)). $
The two factors removing cycles of sizes one and two contribute
$2w^2 (1+O(t))$. Each geometric factor contributes
$(1+O(t))\/(s_j w)$, and $e^(-b w)=1+O(t)$.

On $t<=abs(theta)<=pi$ retain just the first term of each logarithm
in the nonnegative difference
$ log P(rho)-log abs(P(rho e^(i theta)))
 &>=sum_(j>=1)rho^j (1-cos(j theta)) \
 &= (rho (1+rho)(1-cos theta))/((1-rho)((1-rho)^2+2 rho (1-cos theta)))
  ≫ 1\/t. $
The last bound uses $1-cos theta ≫ t^2$. Since $J\/P$ is a product of
the free cycle factors, the geometric factors and a monomial, it has
nonnegative coefficients. Thus $abs(J(e^(-w)))<=J(rho)e^(-c\/t)$
there for some $c>0$. This arc contributes exponentially little to
Cauchy’s integral of $e^(N w) J(e^(-w)) dif theta\/(2 pi)$.

On the central arc write $theta=v t^(3\/2)$. Then
$ real(A\/w+N w)=2A\/t-(A v^2)/(1+t v^2)<=2A\/t-A v^2\/2. $
Here $1<=abs(w\/t)<=sqrt(2)$, so restricting to $abs(v)<=t^(-1\/12)$
costs less than any power of $t$ relative to the main term.
After extracting $K t^alpha e^(2A\/t-A v^2)$, the integrand becomes
$ 1-i sqrt(t) (alpha v+A v^3)+O(t(1+abs(v)^6)). $
Indeed $w\/t=1-i sqrt(t) v$ and the exponent after the cubic term
has remainder $O(t v^4)$. The cubic correction is uniformly small
on the restricted interval. The odd term integrates to zero and the
Gaussian-weighted error integrates to $O(t)$. Thus
$ [x^N]J(x) = K/(2 pi) t^(alpha+3\/2) e^(2A\/t)
  (sqrt(pi\/A)+O(t)), $
where $t^(3\/2)$ comes from the Jacobian. This is (14).
#h(1fr)#qed

In (13), take $s_j$ to be the block orbit sizes and $b$ the extra
power from pairs in a single fibre. Only the leading term has $u=C$,
all $s_j=1$. Every other term loses at least a factor $N^(-1\/2)$.
Dividing by $abs(Gamma) D$ proves (4) and completes Theorem 2.

#pagebreak()

= 9. The bias from attaching ports

Let $d>=1$ and sample an ordinary labelled graph $G$ on $V$ with cap
$d$. Let $W=W(G)$ be the number of ways to attach the given ports.
The induced graph of a uniform labelled extension has density
$W\/bb(E) W$ relative to this law. Set $lambda=sqrt(d N)$ and
$B=lambda^C\/D$. By (2) with and without ports,
$ bb(E) W = L_N \/ L_N^(emptyset) = B (1+O(1\/lambda)), $
where the superscript indicates the empty port set.

#lead[Deficient vertices.] Let $X$ and $X_2$ count vertices with
deficit $d-deg_G (v)$ at least one and at least two, respectively.
For one auxiliary unit port the count of attachments is $1+X$.
For two it is $1+2X+X(X-1)+X_2$, since only the last group of
vertices can receive both edges. Apply the expectation estimate to
these two port lists. Since $X_2<=X$, we obtain
#eq(15, $ bb(E) X=lambda+O(1), quad bb(E) (X-lambda)^2=O(lambda). $)
A prescribed set of $a$ edges together with prescribed lower bounds
on vertex deficits summing to $b$ has probability $O(N^(-a-b\/2))$
for fixed $a,b$. Remove those edges, subtract incidences and deficit
bounds from the caps and apply (9) with $s=0$ and $w=2a+b$.
We may ignore possible reinsertions, and infeasible cases have
probability zero. In particular $bb(E) X_2=O(1)$.

#lead[Fluctuations.] For total deficit $h$, first use the weights
$a_h t^h$ in Section 4 with $M=d N$, $t=1\/lambda$, restricted to
$h ≡ M " mod " 2$. Put $u=e^(i v\/sqrt(lambda))$ for fixed real $v$.
The characteristic function of $(h-lambda)\/sqrt(lambda)$ is then
$ e^(-i v sqrt(lambda)) (F(t u)+(-1)^M F(-t u))/(F(t)+(-1)^M F(-t))
 -> e^(-v^2\/2). $
Indeed $log F(t u)=lambda u+(d\/2-1)u^2+O(1\/lambda)$ and the negative
arguments give exponentially smaller terms. Thus $h\/lambda->1$ in
probability. Restoring the actual weights leaves the normal limit
unchanged. On $h<=6lambda$, $e^(g(h))$ is bounded and converges in
probability to $e^(1\/4)$, and the simplicity and Stirling multipliers
converge uniformly to positive constants with relative error $O(1\/lambda)$. The tail is negligible
by (8). As $0<=h-X<=(d-1)X_2$ and $bb(E) X_2=O(1)$, the difference
$(h-X)\/sqrt(lambda)$ tends to zero in probability. Hence for every
real $y$,
$ prob_L ((X-lambda)/sqrt(lambda)<=y) -> 1/sqrt(2 pi) integral_(-infinity)^y e^(-z^2\/2) dif z. $

#lead[Linearization.] Suppose $C>0$. Using every slot at a distinct deficient
vertex gives $(X)_C\/D$ choices, taking the falling factorial to be
zero if $X<C$. Each factor is at least $(X-C)_+$ when $X>=C$.
The tangent to $x^C$ at one then gives
#eq(16, $ W/B >= (X)_C/lambda^C >= lr(((X-C)_+ / lambda))^C
 >= 1+C(X-lambda-C)\/lambda. $)
Thus $W\/B-1-C(X-lambda)\/lambda$ has negative part at most
$C^2\/lambda$ and signed mean $O(1\/lambda)$ by (15). Its mean absolute
value is therefore $O(1\/lambda)$. Replacing $B$ by $bb(E) W$ changes
$W\/B$ by $abs(bb(E) W\/B-1)=O(1\/lambda)$ in mean absolute value.
Consequently
$ 1/2 bb(E) abs(W/(bb(E) W)-1)
 = C/(2 sqrt(lambda)) bb(E) abs((X-lambda)/sqrt(lambda))+O(1\/lambda). $
By (15) the normalized absolute deviations are uniformly integrable.
Their means tend to $sqrt(2\/pi)$, proving (5). Projection preserves
the distance since $W$ is invariant. For $d>=3$ the claim about orbit
sampling follows from Section 6 and the triangle inequality.

#pagebreak()

= 10. Comparing marked first-order formulas

A $q$-move game on two graphs starts with corresponding tuples. In
each move the first player selects a vertex on either side and the
second responds on the other side. The second player wins if the
resulting tuples agree on equalities and adjacencies. A winning
response strategy implies agreement on every formula of quantifier
rank at most $q$. This follows by induction on formulas. Atomic and
Boolean steps are immediate, and a witness to an existential quantifier
can be matched by a move in either direction.

#lead[Lemma 7.] Set $r_0=0$ and $r_(j+1)=3r_j+1$. In the same finite
graph $G$, suppose two tuples have isomorphic induced unions of
radius-$r_q$ balls by an isomorphism respecting the tuples. Then the
second player wins the $q$-move game from those tuples.

#lead[Proof.] At radius $3r+1$, a move within distance $2r+1$ of
the current tuple can be matched by the isomorphism. All new
radius-$r$ balls lie in the old neighborhoods, in both directions.
For a farther move, count vertices by rooted radius-$r$ ball type.
The total counts agree because the boards are the same graph. The
counts within distance $2r+1$ agree because those balls and their
centres are visible in the old neighborhoods. Hence a far vertex of
the required type exists on the other side. Its ball and the old
radius-$r$ balls are disjoint and have no edges between them, so we
can combine the isomorphisms. Repeating to radius zero proves the
claim. #h(1fr)#qed

== Typical attachment sites

Continue with $G$ from Section 9. Fix $r>=1$. Discard from the
deficient vertices those of deficit at least two, those within
distance $2r+1$ of another deficient vertex, and those whose
radius-$r$ ball contains a cycle. The expected loss is $O(1)$.
Indeed $bb(E) X_2=O(1)$, and by the prescribed-edge bound in Section 9
the expected number of paths of length $1<=j<=2r+1$ with both ends
deficient is $O(N^(j+1) N^(-j-1))$ for each $j$. A ball containing a
cycle has a connected unicyclic subgraph through the root of bounded
order, by taking two paths in a breadth-first tree and one extra
edge. Its vertex and edge counts agree. Summing over these finitely
many shapes with the root deficient gives expectation $O(N^(-1\/2))$.

Each remaining vertex has degree $d-1$ and an acyclic ball with degree
$d$ at all other vertices strictly inside. These rooted balls are
isomorphic and pairwise disjoint with no edges between them. For
$d=1$ each is a single isolate.

Write $X'$ for the number remaining. Call an attachment *good* if it
uses all $C$ slots at distinct remaining vertices. The count $Y$ of
good attachments satisfies
$ Y=(X')_C \/ D <= W, quad bb(E) X'=lambda+O(1). $
For $C>0$, (16) with $X'$ in place of $X$ gives
$bb(E) (Y\/B)>=1-O(1\/lambda)$. Thus $bb(E) (W-Y)\/bb(E) W=O(1\/lambda)$.
This ratio is precisely the probability of a bad attachment in a
uniform labelled extension. For $C=0$ it is zero.

#lead[Transfer.] For a fixed sentence expand quantification over the
old vertices into finitely many cases. On good attachments, adjacency
to a port is equality to one of its assigned roots. Thus we get a
formula $theta$ on $G$ with $C$ parameters. Take $r>=max(1,r_q)$ for
its quantifier rank $q$. All good tuples on this $G$ agree on $theta$
by Lemma 7. Existence of a good tuple satisfying $theta$ is a sentence
on $G$, since the tests for discarding a vertex use fixed distances
and bounded balls. Its probability converges by #cite(1). By (5) and
the estimate for bad attachments, the initial sentence has that limit.
This gives a zero-one law for labelled extensions at one. For $d>=2$
the absence of degree $d-2$ in the induced graph on $V$ has nontrivial
limit by #cite(1). Section 6 transfers these conclusions to orbits at
$d>=3$. Interpretations work by substitution in the sentence.

#pagebreak()

= 11. Orbits at the smallest bounds

Fix $q>=1$. At $d=2$, for each fixed path or cycle $Q$, including
singleton paths, deletion of $q$ copies from the free components is a
bijection on the event that these copies exist. Thus by (4)
$ prob_U ("at least " q " free copies of " Q)
 = E_(N-q abs(V(Q))) \/ E_N -> 1. $

#lead[Free components.] There are finitely many $q$-move game types.
At zero moves record equality and adjacency among the selected vertices.
With $j$ moves remaining record those relations and the set of types
at $j-1$ obtained by adjoining a vertex. The tuple length is bounded
by $q$, so each step gives finitely many possibilities. Equal types
allow matching responses by definition.

Choose a path or cycle representative of every type realized by such
components from the empty tuple. With probability tending to one
each representative occurs at least $q$ times. Between any two such
collections of free components the second player can win. Match each
newly visited component to an unused one of equal type, then follow
the local strategy. Each pair sees at most $q$ moves and distinct
components have no edges between them.

#lead[Attached paths.] For any fixed $m$, with probability tending to
one all split copies have separate paths with at least $m$ new vertices
each. Indeed, a missing or paired copy costs at least one block orbit
in (13). For a singleton path with fewer than $m$ new vertices, every
path in that block orbit has the same bound, replacing one geometric
factor by a polynomial. Summing over the finitely many block orbits
and applying (14) bounds the exceptional probability by $O(N^(-1\/2))$.

Take $m=2^(q+1)$. Delete the ports and name the attached endpoints.
Match the long paths by port, ordering each from its named end.
With $j$ moves left
maintain corresponding gaps of unplayed vertices, including end gaps,
either equal or both at least $2^(j+1)-1$. Copy a move exactly in equal
gaps. In unequal gaps copy a shorter resulting side of size below
$2^j-1$ if one exists, otherwise leave both sides at least $2^j-1$.
This works since $2^(j+1)-1=2(2^j-1)+1$. Repeated choices are matched
as before. At zero moves adjacency is preserved. Combining with the
free strategy and restoring ports by their endpoint lists gives
agreement for every pair of graphs meeting these conditions, regardless
of order. Merging copies replaces two endpoint tests by their disjunction.
This proves the zero-one law at two. In particular an isolate occurs
with probability tending to one, compared with $1-e^(-1)$ by #cite(1)
under ordinary labelled sampling.

#lead[Bounds one and zero.] At one, the count in Theorem 2 for each orbit of
occupied subsets is $N\/2+O(1)$. Thus orbits of subsets have equal
limiting weight, and relabelling picks a uniform member within each.
For a fixed subset the free matching size is uniform in its range,
so both free edges and isolates tend to infinity in probability.
The component argument gives a zero-one law conditional on the subset.
With ports the event of any occupancy has limit strictly between zero
and one. At zero both models have only isolates on $V$. This finishes Theorems 1 and 3. #h(1fr)#qed

#hr()
#lead[References]

#{
  set text(size: 10.15pt)
  set par(leading: .56em, justify: false)
  entry(1)[V. Koponen. #link("https://dmtcs.episciences.org/articles/592/download#page=22")[Random graphs with bounded maximum degree: asymptotic structure and a logical limit law]. DMTCS 14(2) (2012), 229–254, Theorems 2.1 and 4.1.]
  entry(2)[J. P. Bell. #link("https://doi.org/10.1090/S0002-9947-01-02884-7")[Sufficient conditions for zero-one laws]. Trans. Amer. Math. Soc. 354 (2002), 613–630.]
  entry(3)[B. D. McKay and N. C. Wormald. #link("https://users.cecs.anu.edu.au/~bdm/papers/AutomSpecDeg.pdf#page=12")[Automorphisms of random graphs with specified degrees]. Combinatorica 4 (1984), 325–338.]
  entry(4)[L. Brick, P. Gao and A. Southwell. #link("https://arxiv.org/pdf/2004.01794v1#page=3")[The threshold of symmetry in random graphs with specified degree sequences]. arXiv:2004.01794v1 (2020), Theorem 2.]
  entry(5)[B. D. McKay and N. C. Wormald. #link("https://users.cecs.anu.edu.au/~bdm/papers/nickcount.pdf#page=13")[Asymptotic enumeration by degree sequence of graphs with degrees $o(n^(1\/2))$]. Combinatorica 11 (1991), 369–382, Theorem 5.2.]
  entry(6)[NIST Digital Library of Mathematical Functions. #link("https://dlmf.nist.gov/27.14.E12")[§27.14, (12)] and #link("https://dlmf.nist.gov/27.14.E14")[(14)], Dedekind’s eta function and its modular transformation.]
}
