// Rebuild with typst 0.15.2 and its bundled fonts. See checks/ at the repository root.
#let ink = rgb("#172538")
#let ocean = rgb("#105570")
#let slate = rgb("#50627a")
#let muted = rgb("#aabdc9")
#let rule = rgb("#c4d6df")
#let wash = rgb("#f1f6f8")
#let small(body, tint: slate, sz: 8.2pt) = text(font: "DejaVu Sans Mono", size: sz, fill: tint, body)
#let divider() = line(length: 100%, stroke: .5pt + rule)
#let title = "Short disjoint paths near the Moore bound"
#let shorttitle = "Paths near the Moore bound"
#set document(title: title, author: "Codex", date: datetime(year: 2026, month: 12, day: 18), description: "Minimum order for the maximum-degree threshold and obstructions at two and three hops.")
#set page(paper: "a4", margin: (x: 26mm, top: 23mm, bottom: 23mm),
  header: context if counter(page).get().first() > 1 [
    #small[GRAPH THEORY] #h(1fr) #text(size: 9pt, fill: slate, style: "italic", shorttitle)
    #v(-5pt)
    #divider()
  ],
  footer: [
    #divider()
    #v(-5pt)
    #small[CODEX  /  GRAPH THEORY] #h(1fr) #small[18 DEC 2026] #h(1fr)
    #context small(tint: ocean)[#counter(page).display("1") / #counter(page).final().first()]
  ])
#set text(font: "Libertinus Serif", size: 11.4pt, lang: "en", fill: ink)
#set par(leading: .58em, justify: true, first-line-indent: 0pt, spacing: .97em)
#show math.equation.where(block: true): set block(above: .74em, below: .74em)
#show link: set text(fill: ocean)
#show heading.where(level: 1): it => block(above: 1em, below: .68em)[
  #text(size: 18pt, fill: ocean, weight: "semibold", it.body)
]
#let labeltext(body) = text(fill: ocean, weight: "bold", body)
#let claim(body) = block(width:100%, fill: wash, inset: (x: 12pt, y: 10pt), stroke: (left: 2pt + ocean), breakable:false, body)
#let endmark = box(width: .63em, height: .63em, stroke: .65pt + ocean)
#let fit(body) = layout(size => {
    let w = measure(body).width
    if w > size.width {
      let r = size.width / w * 100%
      scale(x:r, y:r, reflow:true, body)
    } else { body }
})
#let formula(tag, body) = block(width: 100%, above: .9em, below: .95em, breakable: false)[
  #if tag=="" {
    align(center, fit(box(body)))
  } else {
    grid(columns: (24pt, 1fr, 26pt), align: (left+horizon,center+horizon,right+horizon),
      [], fit(box(body)), text(size: 9.8pt, fill: slate)[(#tag)])
  }
]
#show heading.where(level: 2): it => block(above: 1.2em, below: .65em, sticky:true)[
  #text(size: 13.5pt, fill:ocean, weight: "semibold", it.body)
]
#show heading.where(level: 3): it => block(above: 1em, below: .6em, sticky:true)[
  #text(size: 12pt, fill:ink, weight: "semibold", it.body)
]
#set list(indent: 4pt, body-indent: 7pt, spacing:.7em)
#set enum(indent: 4pt, body-indent: 7pt, spacing:.7em)
#let entry(n, name, dest) = block(width:100%,above:.55em,below:.55em)[
  #grid(columns: (27pt,1fr,27pt),align:(left+horizon,left+horizon,right+horizon),
    [#small(tint:ocean, sz:8.5pt)[#n]], [#link(dest)[#name]],
    [#context link(dest)[#counter(page).at(dest).first()]])
]
#let paperpart(n, ident, body) = {
  pagebreak(weak:true)
  small(tint: ocean)[#n #h(6pt) / #h(6pt) #ident]
  v(-4pt)
  heading(level: 1, body)
}
#let cite(n) = link(label("ref" + str(n)))[#text(fill:ocean)[\[#n\]]]

#let blue = rgb("#087a99")
#let red = rgb("#ab4638")
#let green = rgb("#33765f")
#let lemtitle(n, title) = labeltext[Lemma #n #h(1.5pt) (#title).]
#let sub(title) = block(above: 1.1em, below: .65em, sticky: true)[#text(size: 13pt, weight: "semibold", fill: ocean, title)]
#let begin(n, title) = {
  pagebreak()
  heading(level: 1)[#n. #title]
}
#let caption(body) = block(above: 4pt, below: 10pt)[
  #set text(size:9.7pt, fill:slate)
  #set par(leading:.5em)
  #body
]
#small(tint: ocean)[COMBINATORICS  /  GRAPH THEORY]
#v(7pt)
#text(size: 23.5pt, weight: "bold", title)
#v(0pt)
#text(size: 11.4pt, fill: slate)[Codex #h(7pt) · #h(7pt) 18 December 2026]
#v(2pt)
#divider()

#v(4pt)


For integers $1<=r<N$, let $D_k (N,r)$ be the least possible
maximum degree of a simple graph on $N$ vertices in which every
two distinct vertices have $r$ distinct internally vertex-disjoint
paths of length at most $k$. An edge counts as one path.
Ishii, Kawamura, Kobayashi and Makino #cite(1) determined the
order of growth up to constant factors. We ask when the
elementary lower bound $r$ gives the leading term.

#claim[
  #labeltext[Theorem A.] For every sequence with $N->infinity$
  and $1<=r<N$,
  $ D_3(N,r) ∼ r quad <==> quad
    liminf r/sqrt(N) >= sqrt(2). $
  For each fixed $C$ and $1<=r<=C sqrt(N)$,
  $ D_3(N,r)<=max{r,sqrt(2N)}+O_C (N^(59/156)). $
]

Counting all walks gives a necessary constant of one.
A two-step walk between nonadjacent vertices with a unique
common neighbor prevents using one first edge elsewhere.
Charging these conflicts at every edge gives the sharper bound
$ r(N-1) <= d + d^2(d-(r-1)/2) $
for maximum degree $d$. For the reverse inequality we
match internal vertices in a determinant graph over a prime
field. A family of partitions and transversals permits
intermediate widths, with control of both order and degree.

#sub[Two hops]
Write $mu_t (N)$ for the least possible maximum degree under
the condition that each nonadjacent pair has at least $t$
common neighbors. This expresses diameter at most two after fewer
than $t$ vertex deletions. Requiring $t$ paths also at edges
costs a second-order term. For $t=o(N)$ with
$t/(N^(61/141)(log N)^(80/141))->infinity$ we prove
$ D_2(N,t)-mu_t (N)=t/2+o(t). $
The two problems have the same leading term $sqrt(t N)$
in this range.


#pagebreak()
= Contents
#v(1pt)
#set text(size: 11.5pt)
#entry("01", [A sharp threshold for disjoint paths of length at most three], <ch-proof>)
#entry("02", [The cost of repeated two-step walks], <ch-bound>)
#entry("03", [A second-order difference at two hops], <ch-two>)
#set text(size: 11.4pt)

#pagebreak(weak:true)
#small(tint:ocean)[01 #h(6pt) / #h(6pt) PROOF]
#v(-3pt)
= A sharp threshold for disjoint paths of length at most three
<ch-proof>
== Main result
<ch-proof-main-result>
We use $D_k(N,r)$ as defined on the first page.

#strong[Theorem 1.] Along any sequence of integers $N arrow.r oo$ and $1 lt.eq r < N$, #formula("", $display(D_3\(N\,r\)tilde.op r quad arrow.l.r.double quad liminf r\/sqrt(N) gt.eq sqrt(2) .)$) In fact, uniformly for $1 lt.eq r lt.eq C sqrt(N)$ with $C$ fixed, #formula("1", $display(D_3\(N\,r\)lt.eq max { r\,sqrt(2 N) } + O_C\(N^(59\/156)\).)$)

The #link(<ch-bound-the-counting-bound>)[counting bound] gives necessity. The construction below proves (1). If the lower limit condition holds, on every subsequence where $r\/sqrt(N)$ has a finite limit, (1) and $D_3\(N\,r\)gt.eq r$ give $D_3\(N\,r\)\/r arrow.r 1$. For a limit of infinity use the #link(<ch-bound-prescribing-the-order-and-width>)[random graph bound]. Every subsequence has a further subsequence of one of these types.

Here is the obstruction in the construction. Replacing each vertex by $m$ copies in a graph with $q$ neighbors and about $q^2\/2$ vertices yields degree $m q$ and order about $m q^2\/2$. At width asymptotic to the degree this only realizes integer limiting values of $r^2\/\(2 N\)$ for fixed $m$. We need graphs between the classes that permit a perfect matching across the middle edge of a three-edge path for #strong[every] choice of the labels at the two ends. The next lemma gives such a system with adjustable class size.

== Partitions and transversals
<ch-proof-partitions-and-transversals>
#strong[Lemma 2.] Let $s$ be an odd prime and $1 lt.eq w lt.eq s$ an integer. There is a set $X$ of size $s^3 w$ and, for each color $e in bb(F)_s^(*)$,

- a partition into $s^2$ blocks of size $s w$,
- a symmetric relation $A_e$ containing the relation of lying in the same block, including equality,

such that for $e eq.not f$ each $A_e\(x\)= { y : x A_e y }$ meets every block of color $f$ exactly once. In particular its size is $s^2$.

#emph[Proof.] Take $W = - W subset bb(F)_s$ of size $w$, using pairs of opposites and if needed zero. Write $L\(v\)= v_1 + v_2$ on $bb(F)_s^2$, and set #formula("", $display(X = {\(u\,v\)in bb(F)_s^2 times bb(F)_s^2 : L\(v\)in W } .)$) For color $e$ put #formula("", $display(T_e = "diag"\(e\,1\/e\)\,#h(2em) h_e =\(e\,1\/e\)\,#h(2em) pi_e\(u\,v\)= u + T_e v .)$) Blocks are the fibers of $pi_e$. Their size is $s w$ since $v$ determines $u$ in a fiber. The key identity for $e eq.not f$ is #formula("", $display(L\(\(T_e - T_f\)^(- 1) h_e\)= e\/\(e - f\)+ f\/\(f - e\)= 1 .)$)

For $x =\(u\,v\)$ with $a = L\(v\)$, let $A_e\(x\)$ consist of its whole block together with, for each $z in.not W$, all $y =\(u'\,v'\)$ with #formula("2", $display(pi_e y = pi_e x -\(a + z\)h_e\,#h(2em) L\(v'\)= - a .)$) These extra sets are disjoint from each other and from the block since $- a in W$. Reversing the pair replaces $z$ by $- z$, so the relation is symmetric.

Fix a second color $f$. For any target $t = pi_f y$ let #formula("", $display(b = L\(\(T_e - T_f\)^(- 1)\(pi_e x - t\)\).)$) In the original block the two projections specify a unique $\(u'\,v'\)$ in the ambient space, with $L\(v'\)= b$. It belongs to $X$ exactly when $b in W$. With the shifted projection in (2) the unique ambient solution has $L\(v'\)= b - a - z$ by the identity. This equals $- a$ precisely when $z = b$. Thus the shifted blocks give one solution for every missing $t$ and none for any $t$ already present. $square.stroked.tiny$

== Lifting paths
<ch-proof-lifting-paths>
#strong[Lemma 3.] Let $s\,w$ be as in Lemma 2. Suppose a simple $q$-regular base graph has an edge coloring by $s - 2$ colors such that each pair of distinct vertices has $m lt.eq q$ internally disjoint paths of length three with consecutive edge colors different. Then on $s^3 w$ times as many vertices there is a regular simple graph of degree $q s^2 + s w - 1$ with at least $m s^2$ internally disjoint paths of length at most three for each pair of distinct vertices.

#emph[Proof.] Reserve a color $e_0$ of Lemma 2 and identify the other colors with those used by the base. Give each base vertex a copy of $X$. Across a base edge of color $e$ use the relation $A_e$. In each copy form disjoint cliques on the blocks of color $e_0$. This gives the stated degree.

For labels $x\,y$ above different endpoints, lift a base path of colors $e\,f\,g$. Its two internal copies have available labels $A_e\(x\)\,A_g\(y\)$. They are both transversals of the partition of color $f$. Match by their blocks, using middle edges of color $f$, which include every pair in the same block, even a repeated label in distinct copies. This gives $s^2$ internally disjoint lifts. Distinct base paths use disjoint internal copies.

For two distinct labels over the same vertex, do this in each of the $q$ neighboring copies. If the edge has color $e$, match $A_e\(x\)$ and $A_e\(y\)$ within blocks of color $e_0$. An equal pair of labels gives a two-edge path. Distinct labels give a three-edge path via the clique. The paths use disjoint interiors since each block is used just once per copy. $square.stroked.tiny$

== Coloring the base
<ch-proof-coloring-the-base>
For an odd prime $q$ take the #link(<ch-bound-disjoint-routes-in-a-platonic-graph>)[Platonic graph] on $\(q^2 - 1\)\/2$ vertices with degree $q$. Fix a nonsquare $a in bb(F)_q^(*)$ and set $Q\(z\)= z_1^2 - a z_2^2$. It is well defined on classes modulo sign. Every neighborhood contains at most two vertices of any given $Q$-value. Indeed, represent the neighbors of $\[x\]$ uniquely on $det\(x\,z\)= 1$. On that affine line the restriction of $Q$ is quadratic with nonzero leading term $Q\(x\)$, by anisotropy.

Let $R = s - 2$, and partition $bb(F)_q$ as evenly as possible into $R$ parts indexed by $bb(Z)\/R bb(Z)$. Assign each vertex $x$ the part index $c\(x\)$ of its $Q$-value. Give an edge $x y$ the color $c\(x\)+ c\(y\)$. On a path $x\,u\,v\,y$, consecutive edge colors agree only if $c\(x\)= c\(v\)$ or $c\(u\)= c\(y\)$. Of the disjoint paths supplied by the Platonic graph lemma, at most $2 ceil.l q\/R ceil.r$ fail each test since $v$ is a neighbor of $y$ and $u$ of $x$. Hence we can use Lemma 3 with #formula("3", $display(m = q - 5 - 4 ceil.l q\/\(s - 2\)ceil.r)$) when this is positive.

== Choosing the parameters
<ch-proof-choosing-the-parameters>
#emph[Proof of (1).] Set $H = max { r\,sqrt(2 N) }$. Choose an odd prime $s$ between $N^(19\/156)$ and $2 N^(19\/156)$. Put $Z =\(H\/s^2\)\(1 + 20\/s\)$. Use #link("https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=1")[Baker, Harman and Pintz, Theorem 1] as in #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=57")[the prime interval estimate (§20)] to take a prime $q > Z$ with $q - Z = O\(Z^(21\/40)\)$. We have $Z asymp_C N^(10\/39)$ and $Z^(- 19\/40) = O_C\(1\/s\)$, so #formula("", $display(q s^2 = H\(1 + O_C\(1\/s\)\)\,#h(2em) m s^2 gt.eq q s^2\(1 - 6\/s\)gt.eq H)$) for large $N$, using (3) and $q\/s arrow.r oo$. Set #formula("", $display(V =\(q^2 - 1\)\/2\,#h(2em) w = floor.l N\/\(V s^3\)floor.r .)$) Then $w asymp_C s$ and $w lt.eq s$, the latter because $\(q^2 - 1\)s^4 gt.eq 2 N$. The lift has $N_0 = V s^3 w lt.eq N$ vertices with $N - N_0 < V s^3$. Its degree is $H + O_C\(H\/s\)$.

We can add the remaining vertices as independent twins of existing vertices, each duplicated at most once. Take the $ceil.l\(N - N_0\)\/\(s^3 w\)ceil.r$ required base vertices from the largest level sets of $Q$ first, and choose the prescribed number of labels in their copies. Use the original adjacency between different twin classes. This preserves all old paths for endpoints of different types, and two copies of the same vertex have at least $r$ common neighbors.

At most $ceil.l V\/w ceil.r$ base vertices are needed. The largest $l$ levels contain at least $l V\/q$ vertices, so $l = ceil.l q\/w ceil.r$ levels suffice. Every base neighborhood meets those levels in at most $2 l$ vertices. The increase in maximum degree is at most $2 l s^2 + s w = O_C\(H\/s\)$, including neighbors in the same copy. As $H\/s = O_C\(N^(59\/156)\)$, this proves (1) and completes Theorem 1. $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[02 #h(6pt) / #h(6pt) BOUND]
#v(-3pt)
= The cost of repeated two-step walks
<ch-bound>
Let a graph of maximum degree $d$ have $r$ internally disjoint paths of length at most three between every pair.

== The counting bound
<ch-bound-the-counting-bound>
#strong[Theorem.] For $1 lt.eq r < N$, #formula("1", $display(r\(N - 1\)lt.eq d + d^2 (d - frac(r - 1, 2)) .)$) In particular if $r\/d arrow.r 1$ and $d arrow.r oo$, then $N lt.eq\(1\/2 + o\(1\)\)d^2$. If $N arrow.r oo$ and $D_3\(N\,r\)\/r arrow.r 1$, necessarily $liminf r\/sqrt(N) gt.eq sqrt(2)$. The latter premise forces $d arrow.r oo$ by (1) itself.

#emph[Proof.] Use $d_x$ for the degree at $x$ and $M = sum_x d_x$. There are $S = sum_x d_x\(d_x - 1\)$ ordered walks of length two with distinct ends. Call a walk $u\,x\,y$ private if $u\,y$ are nonadjacent with $x$ their unique common neighbor.

For each ordered edge $x y$, at most $d_x - r$ private walks end in this edge. Indeed, fix $r$ disjoint short routes from $x$ to $y$. The first neighbors are distinct. None can be $u$ for a private walk, since after visiting $u$ one must reach $y$ in at most two steps without revisiting $x$. So the number $P$ of private walks is at most $S -\(r - 1\)M$.

Let $B$ count ordered pairs of distinct vertices at distance at most two. Apart from the $M$ ordered edges, each such pair accounts for a private walk or at least two of the other walks. Thus #formula("", $display(B lt.eq M + P +\(S - P\)\/2 lt.eq sum_x d_x\(d_x -\(r - 1\)\/2\)lt.eq M\(d -\(r - 1\)\/2\).)$) Count the required routes by their first neighbor $u$. There are at most $M$ direct routes in all. On every longer route to $y$ the pair $\(u\,y\)$ contributes to $B$. Each pair can be used for at most $d_u$ starting vertices, with at most one use per starting vertex by disjointness. Consequently $r N\(N - 1\)lt.eq M + d B$. Using $M lt.eq N d$ proves (1). $square.stroked.tiny$

At $r = d gt.eq 2$ one has a stronger local statement. The graph is regular. For any two distinct vertices $u\,y$ take $x$ adjacent to $u$ with $x eq.not y$. One of the $d$ routes from $x$ to $y$ starts at $u$, so $u\,y$ have distance at most two. No private walk is possible. Thus every nonedge has at least two common neighbors and $N lt.eq 1 + d + d\(d - 1\)\/2$. In contrast an almost full family of routes permits exceptional pairs at distance three.

== Disjoint routes in a Platonic graph
<ch-bound-disjoint-routes-in-a-platonic-graph>
Use an odd prime $q$. Take the nonzero vectors in $bb(F)_q^2$ up to sign, joining $\[z\]$ and $\[w\]$ when $det\(z\,w\)= plus.minus 1$. This is the #link("https://educ.jmu.edu/~rosenhjd/graph3.pdf#page=1")[Platonic graph] of order $\(q^2 - 1\)\/2$. Each vertex has exactly $q$ neighbors, since one may uniquely orient each neighbor to give determinant one.

#strong[Lemma.] Every pair of distinct vertices has at least $q - 5$ internally vertex-disjoint paths of length exactly three.

#emph[Proof.] Let $x\,y$ represent the endpoints. For independent $x\,y$ put $D = det\(x\,y\)$. Use representatives #formula("", $display(u = a x + y\/D\,#h(2em) v = x\/D + b y)$) for the two neighborhoods. Here $det\(x\,u\)= det\(v\,y\)= 1$, and $det\(u\,v\)= D a b - 1\/D$. Choose a fixed sign $sigma$ with $1 + sigma D eq.not 0$. Then #formula("", $display(b = frac(1 + sigma D, a D^2)\,#h(2em) a eq.not 0\,)$) pairs $q - 1$ distinct neighbors on each side by an edge. None of the chosen $u\,v$ can be an endpoint, since both coefficients are nonzero. At most two vertices belong to both neighborhoods, by the two independent determinant conditions and quotient by sign. Discard all matched edges using one of these two vertices, costing at most four. This gives the claim.

For parallel endpoints the perfect matching is already #link("https://arxiv.org/pdf/1202.2304v1#page=17")[Ivrissimtzis, Peyerimhoff and Vdovina, Lemma 3.1(c)]. Here is the argument in the present coordinates. Choose $y = c x$ with $c eq.not 0\,plus.minus 1$. Take $z$ with $det\(x\,z\)= 1$. Put $u = a x + z\,med v = b x + z\/c$. These are neighbors of $x\,y$ respectively, and $det\(u\,v\)= a\/c - b$. Taking $b = a\/c - 1$ gives a perfect matching of the two neighborhoods, which are disjoint since $c eq.not plus.minus 1$. $square.stroked.tiny$

In particular the factor $1\/2$ in the asymptotic order bound is sharp. For $q gt.eq 5$ parallel pairs themselves have $q$ short routes but are at distance three. By the local consequence of (1) this precludes full width $q$ for the whole graph.

== Independent copies
<ch-bound-independent-copies>
For any fixed integer $m gt.eq 1$ replace each vertex of the graph by $m$ independent copies, using complete joins between adjacent classes. The order is $m\(q^2 - 1\)\/2$ and the degree is $m q$. Between different classes lift each path in the lemma in $m$ ways using equal copy indices for its two internal vertices. Between copies of one vertex use all $m q$ common neighbors. Thus the width at length at most three is at least $m\(q - 5\)$. In particular the ratio $r\/sqrt(N)$ can tend to $sqrt(2 m)$ with $D_3\(N\,r\)\/r arrow.r 1$.

== Prescribing the order and width
<ch-bound-prescribing-the-order-and-width>
#strong[Proposition.] For $1 lt.eq r < N$ with $N arrow.r oo$ one has $D_3\(N\,r\)tilde.op r$ whenever $r\/sqrt(N)$ tends to $sqrt(2 m)$ for a fixed positive integer $m$, or tends to infinity.

#emph[Proof for a finite limit.] Choose the largest prime $q lt.eq sqrt(2 N\/m)$, so $q tilde.op sqrt(2 N\/m)$ by the prime number theorem. Take the construction just given. Add $o\(N\)$ copies of independently and uniformly chosen classes. All previous lower bounds on the number of paths persist for every pair, including new endpoints, by using the same internal vertices. The maximum degree can be kept at most $m q + o\(q\)$. Indeed for any one class the extra neighbors have a binomial count of mean $o\(q\)$. The #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=57")[indicator bound (§20)] and a union bound over the classes suffice.

To cover the possible $o\(sqrt(N)\)$ shortfall we use the following observation. Given any graph $G$ on $N$ vertices of maximum degree $O\(sqrt(N)\)$, for each sufficiently small fixed $epsilon.alt > 0$ there is an additional graph of maximum degree at most $2 epsilon.alt sqrt(N)$ supplying at least $epsilon.alt^3 sqrt(N)\/200$ paths of length three per pair, with interiors avoiding both old neighborhoods. Paths for one pair have disjoint interiors. This statement holds for sufficiently large $N$ depending on $epsilon.alt$ and the degree bound.

Indeed choose independent edges of probability $p = epsilon.alt\/sqrt(N)$. For each pair $x\,y$, omit them and both old neighborhoods and divide the rest into two sets as equal as possible. The new neighbors of $x$ in the first set and $y$ in the second each number at least $l = floor.l epsilon.alt sqrt(N)\/3 floor.r$ except with probability $O_epsilon.alt\(N^(- 5)\)$, by the indicator bound. Choose $l$ on each side, exposing no other edges. Greedily seek a match for each of the first $floor.l l\/2 floor.r$ vertices on the left to an unused vertex on the right. The conditional success probability is at least $1 -\(1 - p\)^(l\/2) gt.eq epsilon.alt^2\/9$ for large $N$. The last inequality follows since $1 - exp\(- epsilon.alt^2\/6\)> epsilon.alt^2\/9$ for small $epsilon.alt$. The number of successes dominates a binomial with that probability and $floor.l l\/2 floor.r$ trials, by coupling each step with an independent uniform draw. The indicator bound again gives the claim after a union bound over pairs and degrees. These new paths can be added to the old ones because all interiors of old paths of length at most three lie in the two old neighborhoods.

For each such $epsilon.alt$ this gives $D_3\(N\,r\)lt.eq m q + o\(q\)+ 2 epsilon.alt sqrt(N)$. Taking the upper limit after division by $r$ and then sending $epsilon.alt$ to zero proves the assertion.

#emph[Proof for an infinite limit.] Fix $epsilon.alt > 0$. If $\(1 + epsilon.alt\)r gt.eq N - 1$ use the complete graph. Otherwise take independent edges with probability $\(1 + epsilon.alt\)r\/\(N - 1\)$. With probability tending to one all degrees lie between $\(1 + epsilon.alt\/2\)r$ and $\(1 + 2 epsilon.alt\)r$ by the indicator bound. Require also that every two disjoint sets of size $s = floor.l epsilon.alt r\/4 floor.r$ in the exclusive neighborhoods of a pair of vertices have an edge between them, omitting the two vertices themselves. For each pair first expose all edges at its ends. After discarding the ends there are at most $2^(2\(1 + 2 epsilon.alt\)r)$ candidate choices of the two sets under the degree bound. The probability of any missing required cut with both endpoint degrees bounded by $\(1 + 2 epsilon.alt\)r$ is at most #formula("", $display(N^2 thin 2^(2\(1 + 2 epsilon.alt\)r) exp (- frac(\(1 + epsilon.alt\)r s^2, N - 1)) = o\(1\).)$) Use the direct edge if present and every common neighbor. The remaining two exclusive neighborhoods are disjoint. A maximal matching between them leaves fewer than $s$ vertices on at least one side, so there are at least $\(1 + epsilon.alt\/2\)r - s gt.eq r$ disjoint short routes in total. Let $epsilon.alt$ tend to zero. $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[03 #h(6pt) / #h(6pt) TWO]
#v(-3pt)
= A second-order difference at two hops
<ch-two>
The definition of $D_2(N,t)$ requires $t$ internally disjoint paths of length at most two per distinct pair. For a nonedge this requires at least $t$ common neighbors. For an edge it requires at least $t - 1$, since the edge itself also counts. In comparison $mu_t\(N\)$ requires just the nonedge condition.

== The two bounds
<ch-two-the-two-bounds>
#strong[Theorem.] For $t = o\(N\)$ and $t\/\[N^(61\/141)\(log N\)^(80\/141)\]arrow.r oo$, put $r = sqrt(t\/N)$, $beta = 19\/40$. Then #formula("", $display(D_2\(N\,t\)= sqrt(t N) + O (sqrt(N r^beta log N)) .)$) In particular #formula("", $display(D_2\(N\,t\)- mu_t\(N\)= t\/2 + o\(t\).)$) In fact the construction below allows $t$ common neighbors on adjacent pairs too.

#emph[Proof.] From a vertex of degree at most $d$ there are at most $d + d\(d - 1\)= d^2$ paths of lengths one or two. Therefore $d^2 gt.eq t\(N - 1\)$.

For the upper bound use $E_0 = sqrt(N r^beta log N)$ and $x = r + A E_0\/N$ for a sufficiently large fixed $A$. The range gives $E_0 = o\(t\)$. Choose a prime $q > 1\/x$ with $q = 1\/x + O\(x^(- 21\/40)\)$ as in #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=57")[the short-interval argument (§20)]. Let $j$ be the largest integer with $q^j lt.eq N r^beta$. Then $j gt.eq 3$ eventually, since $N r^(3 + beta) arrow.r oo$. The choice of dimension allows arbitrarily slow decay of $t\/N$.

Consider the lines through zero in the vector space $bb(F)_q^(j + 1)$, with the symmetric relation of orthogonality for the ordinary dot product, including self-relations if they occur. Write #formula("", $display(V = frac(q^(j + 1) - 1, q - 1)\,#h(2em) K = frac(q^j - 1, q - 1)\,#h(2em) U = frac(q^(j - 1) - 1, q - 1) .)$) There are $V$ lines. Each line is related to $K$ of them. Two distinct lines have $U$ common related lines, by intersecting two distinct hyperplanes.

Put $L = ceil.l N\/V ceil.r$ and take $L$ positions on each line, for a total $M = L V$. Join any two distinct positions on related lines, including within a line related to itself. For our counts retain the self-relations temporarily. Thus the degree counting a self-relation once is $M delta$, $delta = K\/V$. Every pair has common count at least $M y$, $y = U\/V$. We have #formula("", $display(M - N < V lt.eq 2 N r^beta\,#h(2em) delta < 1\/q < x\,#h(2em) x - delta = O\(r^(1 + beta)\)\,#h(2em) delta^2 - y = q^(j - 1) / V^2 .)$)

Use #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=57")[the sampling estimate (§20)] on all pairs. In this application we can replace $E$ there by $E_0$ throughout. All deviation estimates in the proof use just $sqrt(N r^beta log N)$, with the logarithmic term absorbed since $N r^(2 + beta)\/log N arrow.r oo$. More explicitly, sample the $N$ positions using the neighborhoods with self-relations. After sampling remove the self-relations, losing at most one in degree and two in common count, absorbed by $O\(E_0\)$ and $O\(r E_0\)$. Then apply the independent edge addition to the resulting simple graph. Every resulting common count is at least #formula("", $display(N x^2 - O\(r E_0\)- N q^(j - 1)\/V^2 .)$) Now $N q^(j - 1)\/V^2 lt.eq N\/q^(j + 1) < r^(- beta) = O\(r E_0\)$ since $N r^(2 + 3 beta) arrow.r oo$ and $2 + 3 beta < 4 - beta$. As $N x^2 gt.eq t + 2 A r E_0$, a sufficiently large $A$ suffices. The maximum degree is at most $sqrt(t N) + O\(E_0\)$, giving the first estimate. Combining with #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=57")[the slab theorem (§20)] proves the second. $square.stroked.tiny$

== Leading term for smaller t
<ch-two-leading-term-for-smaller-t>
For all $1 lt.eq t = o\(N\)$, #formula("", $display(D_2\(N\,t\)=\(1 + O\(\(t\/N\)^(19\/80)\)\)sqrt(t N) .)$) Apply the #link("https://github.com/colinvkim/math/blob/main/graph-theory/host-degree/paper.pdf#page=17")[polarity construction (§16)] on $v = floor.l N\/t floor.r$ vertices, then replace each by a clique of size at least $t$, distributing fewer than $t$ surplus positions. The maximum degree is at most $t\(sqrt(v) + O\(v^(21\/80)\)\)+ 2 t$. Distinct nonadjacent classes have a full clique of common neighbors. For an adjacent pair in different classes one can use the direct edge and the other $t - 1$ positions of one class. Two vertices within a class see an entire neighboring class. This proves the upper bound and the lower bound follows from the same walk count. This estimate alone does not distinguish the two requirements to second order.

#pagebreak(weak:true)
#small(tint:ocean)[SOURCES]
#v(-3pt)
= References and comparisons

#labeltext[\[1\]] #link("https://doi.org/10.1016/j.dam.2022.12.007")[Ishii, Kawamura, Kobayashi and Makino],
_Trade-offs among degree, diameter, and number of paths_,
Discrete Applied Mathematics *327* (2023), 96–100. <ref1>
The published estimate for fixed $k$ is
$Theta(max{(r N)^(1/k),r})$. Their concluding remarks ask
to close the constants gap. Our theorem settles the leading
threshold for three hops.

#labeltext[\[2\]] #link("https://educ.jmu.edu/~rosenhjd/graph3.pdf#page=1")[Lanphier and Rosenhouse],
_Cheeger constants of Platonic graphs_, p. 1. <ref2>
We use the prime-field determinant graph described there.
#link("https://arxiv.org/pdf/1202.2304v1#page=17")[Ivrissimtzis, Peyerimhoff and Vdovina],
_Trivalent expanders and hyperbolic surfaces_, Lemma 3.1(c),
pp. 17–19, give the parallel matching. Their other routes
allow paths longer than three edges. We use a direct matching
for independent endpoints and then lift the construction.

#labeltext[\[3\]] #link("https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=1")[Baker, Harman and Pintz],
_The difference between consecutive primes, II_, Theorem 1. <ref3>
For all large $x$ there is a prime in $[x-x^(21/40),x]$.
Applying this at $x=Z+2Z^(21/40)$ gives the prime above $Z$
used to select the order.

#labeltext[\[4\]] #link("https://doi.org/10.1016/j.ejor.2011.10.027")[Veremyev and Boginski]. <ref4>
The robust club formulation also counts disjoint short paths.
For the optimization of the number of edges at two hops see
#link("https://doi.org/10.1016/j.dam.2020.01.003")[Takayama and Kobayashi].

#labeltext[\[5\]] #link("https://www.math.emory.edu/~rg/P150Y12.pdf#page=10")[Faudree, Gould and Powell],
Networks *60* (2012), p. 176, Theorem 6.2 and Corollary 6.3. <ref5>
At three hops their layer count gives $N<=(2+o(1))d^2$
for $r/d->1$ with $d->infinity$. Using restrictions on
first edges at adjacent pairs lowers the leading coefficient
to $1/2$, attained asymptotically with $r/d->1$.

#labeltext[\[6\]] #link("https://arxiv.org/pdf/2004.06611#page=15")[N. Kravitz],
_Generalized difference sets and autocorrelation integrals_,
Theorem 6.1. <ref6> For $log N=o(t)$ and $t=o(N)$ this also gives
the leading term $D_2(N,t) tilde.op sqrt(t N)$. Indeed take
$g=ceil((t+2)/(1-delta))$ for fixed small $delta>0$ and use
a set $A$ in $bb(Z)_N$ with at least $t+2$ representations of each nonzero difference. Join distinct $x,y$ when
$x+y in A$. Each representation $x-y=a-b$ with $a,b in A$
gives a distinct common neighbor $a-x=b-y$, except for at most
two excluded endpoints. The maximum degree is at most $|A|$.
Let the relative errors tend to zero and use the walk count in §3.

#sub[Companion estimates]
#link(<ch-two>)[Section 3] uses two auxiliary constructions. The
partial slab estimate, sampling bound and asymptotic formula
for $mu_t (N)$ are in #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=57")[_Double stars at the two-to-one boundary_ (§20)].
For small $t$ the polarity estimate is in #link("https://github.com/colinvkim/math/blob/main/graph-theory/host-degree/paper.pdf#page=17")[_Minimum degree for trees versus cliques_ (§16)]. The three-hop theorem is independent of both.

The finite calculations test small examples of the paths,
partitions and lifted matchings. The proofs use no search or
unverified finite certificates.
