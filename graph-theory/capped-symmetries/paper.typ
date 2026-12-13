// Typst 0.15.2. Only bundled fonts and inline drawings.
#let title = "Rare symmetries of random regular graphs"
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
  description: "Conditional automorphism groups in regular graphs and graphs of bounded maximum degree. BCC17.13.")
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

#small(col: blue)[RANDOM GRAPHS   /   AUTOMORPHISM GROUPS]
#v(5pt)
#text(size: 21.4pt, weight: "bold", title)
#v(0pt)
#text(size: 11.6pt, fill: slate)[Codex #h(7pt) · #h(7pt) 12 December 2026]
#v(1pt)
#hr()
#v(1pt)

#lead[Abstract.] Given that a random regular graph admits a fixed finite group
of symmetries, how often is this the full automorphism group? We obtain a
computable rational limit by counting the small sets on which automorphisms
act. The argument gives relative estimates for both events and extends to
graphs of bounded maximum degree. We also prove conditional first-order
limit laws and determine minimum orders for two families of cyclic groups.

= 1. Cameron’s question

All graphs are finite, simple and undirected. Fix an integer $d >= 3$ and a finite group
$H$. Write $A=aut(G)$ and use $H <= A$ for the existence of an isomorphic
subgroup, with no embedding specified. Cameron’s Problem BCC17.13 (DM355)
#cite(1) asks whether the rational limit for unrestricted graphs extends
to random regular graphs. In Wormald’s model #cite(2), every $d$-regular
graph on $[N]$ has equal probability, with $d N$ even.

#claim[
  #lead[Theorem 1.] For each fixed $d$ and $H$, in this model
  $ lim_(N -> infinity) prob(A ≅ H ∣ H <= A) in bb(Q). $
  The same holds with a degree cap $d$ in place of regularity, and in
  either model with equal weight on isomorphism classes.
]

Under a cap all degrees are at most $d$, isolates are allowed and $N$
runs through all positive integers. We write $L$ for uniform sampling on
labels and $U$ for uniform sampling on classes. Both models allow
disconnected graphs. In a connected graph an element of prime order
#box[$ell>d$] fixing a vertex fixes all its neighbors and hence the whole graph.
Thus a subgroup $C_ell$ would require $ell$ to divide $N$.

For $cal(E)$ equal to either $A ≅ H$ or $H<=A$ we will prove
#eq(1, $ prob_b (cal(E)) = w_b (d N)^(-a\/2) (1+O(N^(-epsilon))), quad b in {L,U}, $)
where $a >= 0$ is an integer and $w_b$ a positive rational, all computable.
For regular graphs $a$ is even and $epsilon=1$. Under a cap $epsilon=1/2$.
The conditioning event is nonempty for
every sufficiently large eligible $N$.

McKay and Wormald #cite(3) bound the expected number of nonidentity
automorphisms in the regular case by $O(N^(2-d))$. Many events in (1)
are much rarer. Ahlman and Koponen #cite(4) obtain related group and
logical limit laws for unrestricted structures.

#lead[Cubic examples.] The table gives the limits in Theorem 1 and the
order of the exact-group probability, for primes $ell>=11$ in the last row.
#{
  set text(size: 10.9pt)
  table(columns: (1.3fr, 1.2fr, 1.2fr, 1.65fr),
    align: (left, center, center, center), inset: (x: 6pt, y: 4pt),
    stroke: (x,y) => (bottom: .4pt + rule), fill: (x,y) => if y==0 {wash},
    table.header([#lead[Group]], [#lead[Labels]], [#lead[Classes]], [#lead[Exact probability]]),
    [$C_2$], [$1$], [$1$], [$Theta(N^(-1))$],
    [$C_2 times C_2$], [$172 \/ 175$], [$86 \/ 95$], [$Theta(N^(-2))$],
    [$C_ell$], [$0$], [$0$], [$Theta(N^(-2ell))$])
}

#pagebreak()

= 2. The support of the full group

The *total support* $S$ is the set of vertices moved by at least one
element of $A$. No single element need move them all. Record the graph
$J=G[S]$, the set $P$ of neighbors of $S$ outside $S$, and for each
$i in P$ its exact neighborhood $R_i$ in $S$. Leave edges inside $P$
unspecified. This data, up to simultaneous relabelling of $S$ and $P$,
is a *type* $C$. Write $s=abs(S)$, $p=abs(P)$, $r_i=abs(R_i)$ and $w=sum_i r_i$.

Each $R_i$ is a union of nontrivial orbits. Thus $2 <= r_i <= d$. Require
$deg_J (v) + abs({i : v in R_i}) <= d$ at every $v in S$, with equality
in the regular case. Define the rank
#eq(2, $ a(C)=(d-2)s+sum_i (r_i-2) = d s + w - 2(s+p). $)
Since $2p <= d s$, only finitely many types have bounded rank. In the
regular case $d s=2e(J)+w$, so the rank is even.

#lead[The support test.] Let $B={i in P : r_i=d}$. On $S union B$ take
the graph given by $J$ and the edges to $B$. Let $K_C$ be its automorphism
group subject only to preserving each set $R_i$ for $i in P without B$
individually. In particular, we do not distinguish $B$ by color. Call
a type *admissible* if it meets the degree requirements above and the
total support of $K_C$ equals $S$.

Every element of $K_C$ extends by the identity to any completion, since
$B$ has no remaining degree capacity. Conversely, when $S$ is the actual
total support, every automorphism fixes the complement of $S$ pointwise
and restricts to $K_C$. This proves necessity of the test and $A ≅ K_C$.
We will show that almost every completion of an admissible type has
exactly this support.

#let contacts(n) = box(width: 99pt, height: 62pt)[
  #let src = if n==2 { (16,46) } else { (6,31,56) }
  #let dst = (6,31,56)
  #for y in src {
    for z in dst {
      place(top+left, line(start: (12pt, y*1pt), end: (87pt,z*1pt), stroke: .78pt + slate))
    }
  }
  #let vertex(x,y,fill,stroke) = place(top+left, dx:x*1pt - 3.9pt, dy:y*1pt - 3.9pt,
    circle(radius:3.9pt, stroke:1.2pt + stroke, fill:fill))
  #for y in src {vertex(12,y,blue,blue)}
  #for y in dst {vertex(87,y,white,if n==2 {blue} else {rust})}
]
#block(width: 100%, inset: (y: 8pt), above: 8pt, below: 8pt,
  stroke: (top:.45pt + rule,bottom:.45pt + rule))[
  #grid(columns: (1fr,1fr), align:center,
    [#contacts(2) \ #text(size:10pt)[*Two moved vertices.* Each contact has room.]],
    [#contacts(3) \ #text(size:10pt)[*Three proposed.* Every contact is saturated.]])
]
#text(size: 10.5pt)[#lead[Figure 1.] At $d=3$, solid vertices form the proposed $S$. On the left
each hollow vertex imposes one setwise constraint. On the right the whole
$K_(3,3)$ is forced. Its six vertices move, so the proposed support fails.]

#lead[Placement multiplicity.] Let $g_C$ count simultaneous permutations
of $S$ and $P$ preserving $J$ and all incidences $v in R_i$. These may
permute the exterior vertices. Put
#eq(3, $ W_C = (d!)^(s+p) / (d^(s+p) g_C product_(i in P) (d-r_i)!). $)
The empty type has rank zero, weight one and trivial group.

#lead[Enlargement costs rank.] In any placement prescribing all edges
incident to $S$, the actual support $T$ contains $S$ by the support test.
If $T != S$, some new point lies outside $B$. Otherwise all automorphisms
fix the complement of $S union B$, so are already in $K_C$. A contact
still outside $T$ retains all its old neighbors in $S$ and new contacts
have size at least two. The actual type $C'$ therefore satisfies
#eq(4, $ a(C')-a(C) >= (d-2)abs(T without S) - sum_(i in P inter T) (r_i-2) > 0. $)
Only vertices of $B$ can cost zero. The increase is at least two in the
regular model.

#pagebreak()

#set text(size: 11.35pt)
#set par(leading: .59em)
= 3. Counting labelled completions

For an integer list $0 <= q_i <= d$, set $M=sum_i q_i$, $Q=product_i q_i!$,
$Phi(M)=(M\/e)^(M\/2)$ and $Phi(0)=1$. Let $D(q)$ count labelled graphs
of degrees exactly $q_i$, and $L(q)$ those with degrees at most $q_i$.

#lead[Lemma 2.] Uniformly in the list, $Q D(q) <= K Phi(M)$ and
$Q L(q) <= K Phi(M) e^sqrt(M)$, with $K$ depending only on $d$.
Put $theta=(d^2-1)\/4$. As $M -> infinity$ with all but a bounded number
of entries equal to $d$, we have
#eq(5, $ Q D(q) = sqrt(2) e^(-theta) Phi(M) (1+O(M^(-1))) quad (M " even"), $)
#eq(6, $ Q L(q) = e^(-((d-1)^2+1)\/4) / sqrt(2) Phi(M) e^sqrt(M) (1+O(M^(-1\/2))). $)

#lead[Proof.] The pairing count for even total $R$ is $(R-1)!!$,
taken as one at zero. For $R>0$ it is $sqrt(2) Phi(R) (1+O(1\/R))$
by Stirling’s formula. Each simple graph of degrees $k_i$ occurs
$product_i k_i!$ times. For bounded degrees, McKay and Wormald
#cite(5), Theorem 5.2, give the simplicity probability as
$ exp(-rho\/2-rho^2\/4+O(1\/R)), quad rho=R^(-1) sum_i k_i (k_i-1), $
when $R=sum_i k_i -> infinity$. At $k=q$ with boundedly many exceptions
to degree $d$, #box[$rho=d-1+O(1\/M)$]. This proves the exact-degree
claims. An odd total admits no exact realization.

For the capped count group sequences by deficit $h=M-R$. With $(q)_j$
denoting the falling factorial, define
$ F(x)=product_i sum_(j=0)^(q_i) (q_i)_j x^j=sum_h a_h x^h, quad
lambda=sqrt(M), quad z=1\/lambda. $
Ignoring simplicity bounds $Q L(q)$ by $sum_(h ≡ M " mod " 2) a_h (M-h-1)!!$.
For $M>0$ we have
$ Phi(M-h) \/ Phi(M)=z^h e^(g(h)), quad
g(h)=(h+(M-h)log(1-h\/M))/2 <= h^2/(2M) <= h/2, $
with the continuous value at $h=M$. For fixed real $c$,
$log F(c z)=c lambda+O(1)$ by expansion of the factors. For $h<=6lambda$
we have $0<=g(h)<=18$, and
$ sum_(h>6lambda) a_h z^h e^(g(h)) <= e^(-3lambda) F(e z)
<= exp((e-3)lambda+O(1)). $
This gives the uniform upper bound, treating $M=0$ separately.

Now take boundedly many exceptions. For $h<=6lambda$, each lost unit
changes $sum_i k_i (k_i-1)$ by at most $2d$. Thus simplicity contributes
$e^(-theta)(1+O(1\/lambda))$ uniformly. Also
$ log F(x)=M x+((d\/2-1)M+O(1)) x^2+O(M abs(x)^3). $
Under probabilities $a_h z^h\/F(z)$, the mean and variance of $h$
are both $lambda+O(1)$ by applying $x dif\/(dif x)$ once and twice
to $log F$ at $z$. The expansion differentiates termwise since there
are finitely many factor polynomials. At $-z$ their product is smaller
by a factor $O(e^(-2lambda))$. Hence the required parity has probability
$1\/2+O(e^(-2lambda))$, and conditioning on it changes the first two
moments by exponentially small terms.

The tail above $6lambda$ also changes these moments negligibly since
$h<=M$. Below that cutoff, $g(h)=h^2\/(4M)+O(1\/lambda)$. Expand
$e^(y^2\/4)$ at $y=1$ for $y=h\/lambda in [0,6]$. The linear term has
conditional mean $O(1\/lambda)$ and the quadratic remainder the same
bound. The parity-restricted sum of $a_h z^h e^(g(h))$ is
$F(z)(e^(1\/4)\/2+O(1\/lambda))$. Since
$log F(z)=lambda+d\/2-1+O(1\/lambda)$, multiplying by
$sqrt(2) Phi(M)e^(-theta)$ gives (6). #h(1fr)#qed

#pagebreak()

= 4. Placements and large supports

Fix an admissible type $C$. Let $X_C$ count placements prescribing every
edge incident to $S$, allowing the true support to be larger. Take placements
modulo the $g_C$ symmetries of the data. For each proposed subset $S$,
the graph determines all the data, so the subset counts at most once.

#lead[Lemma 3.] In either labelled model,
#eq(7, $ bb(E)_L X_C = W_C (d N)^(-a(C)\/2) (1+O(N^(-epsilon))). $)
#lead[Proof.] Choose the positions in $(N)_(s+p)\/g_C$ ways. On deleting
$S$ we must realize a degree or cap list with $N-s-p$ entries $d$ and
entries $d-r_i$ at $i in P$. All pairs are allowed. The new total is
$M'=d N-d s-w$, even in the regular case. Compare (5) or (6) with the
all-$d$ list of length $N$. For $M=d N$ and fixed $b=d s+w$,
$ Phi(M-b) / Phi(M) = M^(-b\/2) (1+O(N^(-1))), quad
e^(sqrt(M-b)-sqrt(M))=1+O(N^(-1\/2)). $
Thus the main term is $N^(s+p)(d!)^(s+p) M^(-b\/2) \/ (g_C product_i (d-r_i)!)$,
as claimed. #h(1fr)#qed

#lead[Lemma 4.] Let $t$ be the size of the actual total support. For every
fixed $D>0$ and integer $k>=0$, some constant $t_0$ satisfies
#eq(8, $ bb(E)_L [abs(A) t^k bold(1)_(t>t_0)] = O(N^(-D)). $)
Also $bb(E)_L abs(A)=1+O(N^(2-d))$.

#lead[Proof.] Let $Z_u$ count automorphisms moving exactly $u$ vertices.
Constants $K$ below may increase and depend only on $d$. We show
#eq(9, $ bb(E)_L Z_u <= K^u N^(-(d-2)u\/2) u^((d-2)u\/4), quad 2 <= u <= N. $)
For a given moved set, prescribe all incident edges, with $v$ edges
to fixed vertices. The remaining total is $M'=M-d u-v$. The factorial
ratio costs at most $(d!)^u d^v$, and
$Phi(M')\/Phi(M)<=(e\/M)^((M-M')\/2)$. By Lemma 2 the probability is
at most $K^(1+u+v) N^(-(d u+v)\/2)$, or zero for infeasible choices.

Fix a permutation with $l$ nontrivial cycles. Each cycle chooses common
fixed neighbors. There are at most $(d+1)^l$ lists of sizes and then at
most $N^(v\/2)$ choices, since each choice uses at least two edges.
Among the moved vertices choose a representative of each cycle.
Every edge orbit meets one of them, giving at most $l u$ possibilities.
Apart from at most $l$ antipodal orbits in even cycles, each uses at
least two units of degree summed over these representatives. Thus
the number of invariant internal graphs is at most
$ 2^l sum_(j <= d l\/2) binom(l u, j) <= 2^l u^(d l\/2) (1+1\/u)^(l u). $
Ordering points and cutting into cycles gives at most $2^u N^u \/ l!$
permutations for each $l$, as the same cycles can occur in any of $l!$
orders. Now $v<=d u$ and
$sum_(l <= u\/2) u^(d l\/2) \/ l! <= u^((d-2)u\/4) e^u$, proving (9).

Keep $u=2,3$ separate and sum from four using $u<=N$. This gives the
mean of $abs(A)$. On any graph with $t>0$ a uniform group element moves
each point of the support with probability at least $1\/2$. Its mean
number of moved points is at least $t\/2$, so at least a third of the
elements move at least $t\/4$ points. Hence the left side of (8) is at
most $3 sum_(u>t_0\/4) (4u)^k bb(E)_L Z_u$. Use $u<=N$ in (9), absorb
the polynomial into $K^u$ and choose $t_0$ large enough. #h(1fr)#qed

#pagebreak()

= 5. From placements to probabilities

#lead[Proof of Theorem 1.] A fixed admissible $C$ counts exactly once
in $X_C$ when it is the actual type. Otherwise any placement counted
has enlarged support. For bounded $t$ there are finitely many possible
actual types $C'$. Each has probability at most $bb(E)_L X_(C')$ by
necessity of the support test. A graph contributes at most $binom(t,s)$
placements. By (4) and (7), these enlargements contribute at most
$O(N^(-a(C)\/2-epsilon))$. Take the cutoff in (8) with $k=s$ and
$D>a(C)\/2+1$ to control all larger $t$. Consequently
#eq(10, $ prob_L ("actual type " C) = W_C (d N)^(-a(C)\/2)(1+O(N^(-epsilon))). $)
In particular every admissible type occurs at all sufficiently large eligible
orders. For any invariant event $cal(F)$, orbit-stabilizer gives
#eq(11, $ prob_U (cal(F)) = (bb(E)_L [abs(A) bold(1)_(cal(F))]) / (bb(E)_L abs(A)). $)
Thus (10) holds on classes with weight $abs(K_C) W_C$, by Lemma 4.

Take any nonempty family of admissible types. Let $a$ be its minimum
rank. Larger ranks contribute within the error in (1) by (10)–(11) for
bounded support and (8) for the rest. Hence (1) holds with
#eq(12, $ w_L=sum_(a(C)=a) W_C, quad w_U=sum_(a(C)=a) abs(K_C) W_C, $)
summing only over the family. Apply this to $K_C ≅ H$ and $H <= K_C$.
Both families are nonempty by Akpanya, Goertzen and Weiß #cite(6),
Theorem 4.18, which realizes every finite group as the full group of
a simple $d$-regular graph. Enumerate types in order of rank and finish
the first level with a witness. All tests are finite.

For the conditional limit alone one can dispense with #cite(6).
The union of $abs(H)$ disjoint copies of $K_(d+1)$ admits $H$ acting
regularly on its components. Its rank bounds the search for the
denominator minimum. At that level divide the sum for the exact group,
possibly zero, by the subgroup sum. The error is $O(N^(-epsilon))$.
#h(1fr)#qed

== Two small groups in the regular model

For $H=C_2$ the minimum rank $2(d-2)$ is attained by two nonadjacent
vertices sharing $d$ exterior neighbors. Every minimizer has support two,
forcing the exact group $C_2$. For $V=C_2 times C_2$, at least four
points are needed. Two such pairs with disjoint contacts attain
$4(d-2)$. Equality requires $s=4$ and only size-two contacts. If the
group is transitive on $S$, there are no contacts, so $d=3$, $J=K_4$
and $K_C=S_4$. Otherwise the orbits are two pairs, and the group is
exactly $V$ since it contains both independent swaps. The conditional
limit for $V$ is therefore one at $d>=4$.

At $d=3$ write $e_i in {0,1}$ for the internal edge of pair $i$ and
$chi in {0,1}$ for the common indicator of the four cross edges.
The number of contacts on pair $i$ is $p_i=3-e_i-2chi$. Every choice
works except $p_1=p_2=0$, which gives $K_4$. Sum (3) over ordered
pairs of parameters, dividing by two for exchange, by four for internal
swaps and by $p_1!p_2!$ for permutations of identical contacts.
The cases $chi=0,1$ give total weight
$ W_V=2^4/(4 dot 2!) [(2^3/3! + 2^2/2!)^2+(2+1)^2-1]=344/9. $
The complete graph contributes $W_*=2^4\/24=2\/3$. Formula (12) gives
$ W_V / (W_V+W_*)=172/175, quad
(4W_V)/(4W_V+24W_*)=86/95. $

#pagebreak()

= 6. Conditional first-order limits

#claim[
  #lead[Theorem 5.] Condition on any fixed nonempty family of admissible
  types, in particular on either group event of Theorem 1. In both models
  and under both measures, every first-order sentence in equality and
  adjacency has a limiting probability. Some such probability lies
  strictly between zero and one.
]

By (10)–(12) it suffices to treat the finitely many minimizing types
separately. Within one type both measures agree on invariant events by
(11). We may sample uniform labelled completions of one fixed placement.
Indeed all placements are isomorphic, and (7) and (10) show that a fraction
$O(N^(-epsilon))$ of the completions have extra support.

Call $S union P$ the old set. Its complement consists of the new vertices.
Deleting $S$ gives the residual list $q$ in Lemma 3. Edges within $P$
occur with probability $O(N^(-1))$. For each such pair delete the edge
and lower the two entries by one. Lemma 2 bounds the resulting count
by $O(N^(-1))$ times the original count, since the total drops by two.
We may therefore exclude these edges.

== Regular completions

In the residual graph before this exclusion, prescribe any fixed number
$e$ of distinct edges with incidence counts $b_i<=q_i$. Their probability is
#eq(13, $ (d N)^(-e) product_i (q_i)_(b_i) (1+O(N^(-1))). $)
Delete the edges and apply (5) to the two lists. The total drops by $2e$.
Forbidding reinsertion costs relative $O(N^(-1))$ by the same one-edge
bound. All estimates are uniform for fixed $e$.

Counts of cycles entirely on new vertices, for any finite list of distinct
lengths $j>=3$, converge jointly to independent Poisson variables of means
$(d-1)^j\/(2j)$. In a mixed factorial moment with $k_j$ ordered cycles
of length $j$, set $e=sum_j j k_j$. Disjoint cycles use $e$ vertices,
giving $(N-s-p)_e\/product_j (2j)^(k_j)$ choices. Each occurs with
probability $(d N)^(-e)(d(d-1))^e(1+O(N^(-1)))$ by (13). Overlapping
distinct cycles have more edges than vertices in their union. Each fixed
shape contributes $O(N^(-1))$, proving convergence by factorial moments
since the limiting law has a moment generating function near zero.

Fix a radius $r$. With probability tending to one the induced radius-$r$
neighborhoods of the old set and of each new cycle of length at most
$2r+1$ are disjoint and pairwise nonadjacent. They consist of their
centers with regular tree branches filling spare degrees. Indeed a
collision in the residual graph near the old set gives a bounded path
between distinct contacts or a connected cyclic subgraph through a
specified contact. Either has more edges than freely chosen vertices.
The same excess holds for two distinct cycles at bounded distance.
There are only finitely many relevant shapes, so (13) excludes all
with probability tending to one. This also excludes short cycles
meeting both old and new vertices.

For a sentence of quantifier rank $q_0$ use $r_0=0$, $r_(j+1)=3r_j+1$,
$r=r_(q_0)$. Bound the cycle counts by a constant. In two sufficiently
large such graphs of this type with equal counts, match the old sets
and short cycles. With $j$ moves left keep a radius-$r_j$ isomorphism
around these centers and all previous moves. At radius $3u+1$ a point
within $2u+1$ of the centers is answered using the isomorphism, retaining
radius $u$. Farther away the radius-$u$ ball is a regular tree, as an
extra edge would close a cycle of length at most $2u+1$. A far response
exists since the centers have bounded size. The new balls are separated
from the old radius-$u$ balls. Radius zero gives agreement on atomic
formulas, hence the sentence by induction. The Poisson limits make the
discarded count tails arbitrarily small, proving convergence.

#pagebreak()

== Completions under a degree cap

Take $G_0$ uniform on labelled graphs of maximum degree at most $d$ on
the $n=N-s-p$ new vertices. Put $c_i=d-r_i$ for $i in P$ and $c=sum_i c_i$.
Let $F$ count the ways to attach the contacts $P$ to $G_0$ respecting
all caps. The law of the graph on the new vertices in a uniform completion
weights $G_0$ by $F$. Comparing (6) with and without the contacts and
excluding edges within $P$ gives
#eq(14, $ bb(E) F ∼ L_0, quad L_0=(d n)^(c\/2) / (product_i c_i!). $)

Let $X$ count vertices in $G_0$ with degree below $d$, called deficient,
and $X_2$ those with degree at most $d-2$. Apply (14) with one and then
two extra contacts of capacity one, starting from $G_0$. This gives
$ 1+bb(E) X ∼ sqrt(d n), quad
1+2bb(E) X+bb(E)[X(X-1)]+bb(E) X_2 ∼ d n. $
The last term allows both contacts at one vertex. Since $X_2<=X$, we
have $X\/sqrt(d n) -> 1$ in mean square.

For $e$ specified edges and prescribed lower bounds on the degree
deficits summing to $b$, the probability is $O(n^(-e-b\/2))$ for fixed
$e,b$. Delete the edges and lower each cap by its incidence count and
its specified deficit. The total drops by $2e+b$, so Lemma 2 applies.
In particular $bb(E) X_2=O(1)$. For fixed $r>=1$, the expected number
of paths of lengths $1$ through $2r+1$ with both ends deficient is $O(1)$
by summing this bound. The expected number of deficient roots whose
radius-$r$ ball contains a cycle is $O(n^(-1\/2))$. Each gives a bounded
connected shape with as many edges as vertices and one deficit.

Discard these roots, both ends of the short paths and the vertices counted
by $X_2$. The number $X'$ remaining satisfies $X'\/sqrt(d n) -> 1$ in
probability. Their radius-$r$ balls are disjoint nonadjacent trees,
with root degree $d-1$ and every other interior degree $d$. Let $Y$
count attachments filling all capacities at distinct roots with these
ball properties. Then
$ (X')_c \/ product_i c_i! <= Y <= (X)_c \/ product_i c_i!, quad Y <= F. $
Thus $Y\/L_0 -> 1$ in probability. Since $bb(E) F\/L_0 -> 1$, taking
expectations of $min(1,Y\/L_0)$ gives $bb(E) abs(Y\/L_0-1) -> 0$ and
$bb(E)(F-Y)\/L_0 -> 0$. Weighting by $F$ changes the law by vanishing
total variation, and almost all completions use these good attachments.

Expand quantifiers over the old vertices into finite cases. Adjacency
to a contact now means equality to one of its assigned roots. This gives
a formula on $G_0$ with the roots as parameters. For its quantifier rank
$q$ take $r>=max(1,r_q)$. All good tuples in a single $G_0$ agree on this
formula. In the preceding game, far responses of the same rooted ball type
exist because global counts are identical on the two copies of $G_0$, and
the current isomorphism matches all near counts. Existence of a good tuple
satisfying the formula is first-order by bounded degree and fixed radius.
Koponen #cite(7), Theorem 4.1, gives its limiting probability.

== Failure of the zero-one law

For a fixed minimizing type, the regular triangle count converges to a
Poisson variable of mean $(d-1)^3\/6$ plus the number of old triangles.
Under a cap, Koponen #cite(7), Theorem 2.1, gives a Poisson limit of mean
$d-1$ for the count of degree-$(d-2)$ vertices in $G_0$. Good attachments
raise only vertices of degree $d-1$ and fill every contact. Thus the
whole-graph limit adds just the number of degree-$(d-2)$ vertices in $S$.

Choose the least shift among minimizing types. The event that the
relevant count equals this integer is first-order expressible. Its limit
is the positive mass of the least shift times the probability of zero
in the Poisson law. This lies strictly between zero and one. #h(1fr)#qed

#pagebreak()

= 7. Minimum orders for cyclic groups

Under a degree cap the minimum rank for $H<=A$ is $(d-2)mu(H)$, where
$mu(H)$ is the least degree of a faithful permutation action, with
$mu(1)=0$. The action on $S$ is faithful, and $mu(H)$ isolated vertices
attain the bound. The exact group can require a higher rank.

Let $F_d (H)$ be the minimum order of a graph of maximum degree at most
$d$ with full group $H$. If $H!=1$ and no prime factor of $abs(H)$
is below $d$, then in the capped model
#eq(15, $ min_(K_C ≅ H) a(C) = (d-2) F_d (H). $)
Indeed every nontrivial orbit has size at least $d$. A fixed neighbor of
the support uses all $d$ edges to meet it. Thus $S union P$ is a union
of components and $a(C)=(d-2)(s+p)$. Restriction to the union preserves
the full group, since the remaining components are fixed pointwise and
all automorphisms of the union extend. This gives the lower bound, and
a minimum example gives the reverse. The same proof works for regular
graphs with the corresponding regular minimum.

#claim[
  #lead[Theorem 6.] Write $Q(m)$ for the maximal prime powers dividing
  $m>1$, one per prime factor. For odd $m$,
  $ F_3 (C_m)=sum_(q in Q(m)) f(q), quad
    f(q) = cases(13 &quad q=3, 5q &quad q=5 " or " 7, 4q &quad q>=9). $
  For $gcd(m,6)=1$ we have $F_4 (C_m)=3sum_(q in Q(m)) q$.
]
In both cases (15) gives the exponent in (1). For comparison, Frucht
#cite(8) constructs cubic examples on $6m$ vertices for $m>2$.

== Orbits in a connected graph

Suppose a connected graph has full group $C_t$, $t>1$, with the degree
bound and coprimality conditions of Theorem 6. A vertex stabilizer acts
faithfully on the neighbors. An element fixing the vertex and all
neighbors propagates through the distance layers, since at each step it
permutes at most $d-1$ forward neighbors and its order is coprime to
$(d-1)!$.

Thus for $d=4$ all orbits are *full*, of length $t$. For $d=3$ a nontrivial
stabilizer has order three and rotates three neighbors. Those neighbors
have trivial stabilizers by uniqueness of the subgroup of order three.
Each *short* orbit has size $t\/3$ and attaches to just one full orbit.
Every point of the latter has one neighbor in it by transitivity and edge
counting. Label full orbits by $bb(Z)_t$ so a generator adds one, and each
short orbit so its attachment map is reduction modulo $t\/3$.

Join distinct full orbits in a simple quotient when they have edges
between them. It is connected. Each oriented edge $i j$ has a shift set
$D_(i j)={y-x : (i,x) ∼ (j,y)}$. Its size is the degree cost at each end
and $D_(j i)=-D_(i j)$. Internal edges of a full orbit use a symmetric
set of nonzero shifts, costing at least two units when present.

#lead[Affine lifts.] Let $sigma$ permute the quotient preserving adjacency
and the number of attached short orbits. Consider $(i,x) mapsto
(sigma i, u x+lambda_i)$ for a unit $u$ modulo $t$. Match the short
orbits and reduce this map modulo $t\/3$ on them. The internal shift
sets must match after multiplication by $u$, and the remaining condition is
#eq(16, $ D_(sigma i,sigma j) = u D_(i j)+lambda_j-lambda_i. $)
A solution with $sigma != 1$ or $u != 1$ contradicts the full group,
whose elements all act by simultaneous translations.

#pagebreak()

== Lower bounds on the number of full orbits

Suppose every shift set between full orbits is a singleton or doubleton.
Let $h_(i j)$ be its mean modulo $t$, using that $t$ is odd. Each set
$D_(i j)-h_(i j)$ is symmetric. When these centered sets match under
multiplication by $u$, equation (16) has a solution precisely when
#eq(17, $ sum_(i j in Z) h_(sigma i,sigma j) = u sum_(i j in Z) h_(i j) $)
for every oriented cycle $Z$. Indeed choose offsets along a spanning
tree. Each remaining edge gives its fundamental cycle equation.

One full orbit admits inversion. With two, one or two shifts between
them allow inversion by (17). Three or more shifts leave no internal
edges and no short orbits. Swap the full orbits with $u=-1$ and zero
offsets in (16). This proves the lower bound of three orbits for $d=4$.

Take $d=3$ henceforth. With at least three full orbits no edge admits
three shifts since it would saturate both ends. A tree quotient allows
inversion by (17). With three full orbits only a triangle remains, with
no internal shifts. If all three edges are single, two vertices have
equal short-orbit counts, each zero or one. Swap these vertices. If an
edge is double, swap its saturated endpoints. Either swap preserves
the centered sets and reverses the cycle, so lifts with $u=-1$.

#lead[Four full orbits at small orders.] Let $t in {3,5,7}$ and assume
four full orbits with no short orbits. Besides trees and $K_4$ there
are three connected simple quotients.

- In a triangle with a pendant edge, swap the two non-hub triangle
  vertices. Only the edge between them can be double and only the leaf
  may have internal shifts.
- On a 4-cycle the double edges form a matching. Reflect fixing each
  double edge setwise, possible even for opposite double edges.
- In $K_4$ minus an edge, all edges are single. Swapping the two
  degree-three vertices reverses the two independent triangles.

Each choice preserves internal shifts and centered sets and reverses
fundamental cycles, so (17) holds with $u=-1$.

For $K_4$ all edges are single. Orient the four faces as the boundary
of a tetrahedron. Let $z_i in bb(F)_t$ be the sum of shifts on the face
opposite $i$. Each edge occurs once each way, so $sum_i z_i=0$. Three
faces through one vertex are fundamental cycles for a star. A permutation
$sigma$ transports the sum on face $i$ to $op("sgn")(sigma)z_(sigma i)$ by
boundary orientation. Thus $z_(sigma i)=c z_i$ for every $i$ gives a lift
with $u=c op("sgn")(sigma)$ for any nonzero $c$ satisfying this condition.

For equal values transpose their vertices and take $c=1$. Otherwise
$t=3$ is impossible. At $t=5$ the values are the four nonzero elements,
invariant under negation. At $t=7$ the complementary triple sums to
zero. If it contains zero, use negation. Otherwise scale one entry to
one. The two others are distinct, nonzero, different from one and sum
to six, hence are two and four. Multiplication by two preserves the
triple. Thus a nonidentity multiplier induces a nontrivial lift.

We need at least 13 vertices at $t=3$. At $t=5,7$ short orbits are
impossible, so at least $5t$ vertices are needed. Other odd $t>1$
require at least $4t$.

#lead[Small constructions.] Index modulo $t$. At $t=3$ use a 9-cycle in
order $A_i,B_i,C_i,A_(i+1),dots$. Give each $A_i$ a leaf and all three
$B_i$ one common new neighbor. The latter is the unique vertex at
distance three from the set of leaves. The roles force rotations by
multiples of three.

For $t=5,7$ take edges $A_i B_i,A_i D_i,D_i C_i,A_i E_i,B_i C_i,B_i C_(i+1)$.
Leaves $E$ identify $A$, and degree-two vertices $D$ identify $C$ as
their neighbors outside $A$. The first four matchings force a common
index permutation. The last two force it to preserve successor, so it is
a translation.

#pagebreak()

== Constructions and products

#lead[Cubic graphs for odd $t>=9$.] On points $bb(Z)_t$ take the $t$
triples $i+{0,1,3}$. For each triple add a triangle on three new
vertices and match its corners to those points. This connected cubic
graph has order $4t$. Compare Potočnik and Vidali #cite(9), Proposition 6,
on the incidence graph $Psi_t$ before the triangles are inserted.

The inserted triangles are the only triangles. Thus the full group
acts on points preserving the triples. The triples are distinct, and
such permutations extend uniquely since each corner is determined by
its triple and point.
Joining points in a common triple recovers cyclic distances one through
three. Along edges at those distances the closed neighborhoods have
intersection sizes $6,5,4$ for $t>=10$ and $6,5,5$ for $t=9$, by
intersecting cyclic intervals of length seven. Thus distance one is
intrinsic. A reflection reverses the gap sequence $(1,2,t-3)$, whose
entries are distinct. Only translations preserve the triples.

#lead[Cap four, $gcd(t,6)=1$.] Here $t>=5$. Take three orbits with edges
$ A_i C_i, quad A_i B_i, quad A_i B_(i+1), quad C_i B_i, quad C_i B_(i+2). $
The degree-four vertices are exactly $B$. Each edge of the matching on
the others determines its unique common neighbor $B_i$ and the pair
of other neighbors $lr({B_(i+1),B_(i+2)})$. This defines the directed
relation $i -> i+1,i+2$. Of these targets only $i+1$ points to the
other. Hence successor is intrinsic. The action on $B$ determines the
matching and its endpoints. All translations work, so the group is $C_t$.

#lead[Products.] An odd cyclic full group excludes isomorphic components,
since a swap is an involution. The component groups are cyclic of pairwise
coprime orders. Realizing two coprime orders $x,y>=3$ together costs
more than realizing them separately, since $4 x y>5(x+y)$ and
$3 x y>3(x+y)$. Thus the minimum is the sum of the connected minima
for the maximal prime powers. Take the corresponding disjoint union.
The group orders distinguish its components and their direct product
is $C_m$. This proves Theorem~6. #h(1fr)#qed

#lead[Prime order in cubic graphs.] For a prime $ell>=11$, the cubic
construction and (15) give exact-group rank $4ell$. An element of order
$ell$ moves whole components by Section 1, so its support has even
order divisible by $ell$. The subgroup rank is therefore at least
$2ell$, attained by two $ell$-cycles joined by a matching respecting
rotation. Thus $prob(A ≅ C_ell ∣ C_ell<=A)=Theta(N^(-ell))$ under both measures.

#hr()
#lead[References]

#{
  set text(size: 10.15pt)
  set par(leading: .56em, justify: false)
  entry(1)[P. J. Cameron. #link("https://webspace.maths.qmul.ac.uk/p.j.cameron/bcc/allprobs.pdf#page=44")[Regular graphs admitting a given group]. BCC17.13 (DM355), 1999, compilation p. 44.]
  entry(2)[N. C. Wormald. #link("https://users.monash.edu/~nwormald/papers/regsurvey.pdf#page=3")[Models of random regular graphs]. Surveys in Combinatorics, 1999, PDF p. 3.]
  entry(3)[B. D. McKay and N. C. Wormald. #link("https://users.cecs.anu.edu.au/~bdm/papers/AutomSpecDeg.pdf#page=12")[Automorphisms of random graphs with specified degrees]. Combinatorica 4 (1984), 325–338, Corollary 3.8.]
  entry(4)[O. Ahlman and V. Koponen. #link("https://arxiv.org/pdf/1305.3097v3#page=3")[Limit laws and automorphism groups of random nonrigid structures]. arXiv:1305.3097v3, Theorems 1.1–1.3 and Remarks 1.4–1.5.]
  entry(5)[B. D. McKay and N. C. Wormald. #link("https://users.cecs.anu.edu.au/~bdm/papers/nickcount.pdf#page=13")[Asymptotic enumeration by degree sequence of graphs with degrees $o(n^(1\/2))$]. Combinatorica 11 (1991), 369–382, Theorem 5.2.]
  entry(6)[R. Akpanya, T. Goertzen and M. Weiß. #link("https://arxiv.org/pdf/2606.29768v1#page=21")[Strong embeddings of regular graphs with prescribed automorphism groups]. arXiv:2606.29768v1, Theorem 4.18.]
  entry(7)[V. Koponen. #link("https://dmtcs.episciences.org/articles/592/download#page=4")[Random graphs with bounded maximum degree: asymptotic structure and a logical limit law]. DMTCS 14(2) (2012), 229–254, Theorems 2.1 and 4.1.]
  entry(8)[R. Frucht. #link("https://doi.org/10.4153/CJM-1949-033-6")[Graphs of degree three with a given abstract group]. Canadian J. Math. 1 (1949), Theorem 3.1.]
  entry(9)[P. Potočnik and J. Vidali. #link("https://arxiv.org/pdf/2005.01635v4#page=6")[Cubic vertex-transitive graphs of girth six]. arXiv:2005.01635v4, Proposition 6.]
}
