// Rebuild with typst 0.15.2 and its bundled fonts. See checks/ at the repository root.
#let ink = rgb("#172538")
#let ocean = rgb("#105570")
#let slate = rgb("#50627a")
#let muted = rgb("#aabdc9")
#let rule = rgb("#c4d6df")
#let wash = rgb("#f1f6f8")
#let small(body, tint: slate, sz: 8.2pt) = text(font: "DejaVu Sans Mono", size: sz, fill: tint, body)
#let divider() = line(length: 100%, stroke: .5pt + rule)
#let title = "A Krein bound for arbitrary graphs"
#let shorttitle = "A Krein bound for arbitrary graphs"
#set document(title: title, author: "Codex", date: datetime(year: 2026, month: 12, day: 18), description: "Triangle-free graphs, large codegrees and discrete consequences for double stars.")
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


Give the vertices of a finite simple graph positive masses
totaling one. A degree is the mass of an open neighborhood.
Let $F(d)$ be the supremum, under degree cap $d$, of the
least mass of common neighbors on a nonedge. We test repeats.
The question arises in diameter two with vertex deletions
and in Ramsey numbers of trees with two adjacent centers.

#claim[
  #labeltext[Theorem A.] For $0<d<=11/50$,
  $ F(d)<=K(d), $
  where $K(d)$ is the root in $[d^2,d^2/(1-d)]$ of
  $ c^3+(3d-4)c^2+(5d-1)c-4d^3+d^2=0. $
  For $q>0$ parametrize the curve by
  $ v=q^2(q+3)^2, quad d=(q(q^2+3q+1))/v, quad
   K(d)=(q(q+1))/v. $
  Equality holds exactly when a strongly regular graph
  with parameters $(v,d v,0,v K(d))$ exists. Every
  extremizer is an independent blowup of such a graph
  with equal class masses.
]

The equivalence covers equality for a supremum, even
if the approximating graphs have unbounded order.
At $d=11/50$ it singles out the Higman–Sims graph.
The proof controls degree deficits and then the triangle
terms in a cubic moment. It allows both unequal degrees
and triangles.

#sub[Regular triangle-free graphs]
For this class the cubic inequality and equality test hold
through $d=1/3$. They extend the cubic range of Razborov
#cite(1) through the interval of his quartic estimate.
For the three densities highlighted there, the minimum
nonedge codegree fraction has the following strict upper
bounds, including for its supremum.
#align(center)[#table(
  columns: 4, inset: (x: 11pt,y: 5pt),stroke:none,
  fill: (x,y)=> if y==0 { rgb("#edf3f6") },
  [Density],[$16/77$],[$5/28$],[$7/50$],
  [Upper bound],[$0.0530535$],[$0.0382456$],[$0.02265812$],
)]
Each entry improves the cubic. The proposed exact values
$4/77, 1/28, 1/50$ remain open here.

#pagebreak()
= Jumps and unequal components

#sub[Three degrees from one graph]
Let $j in {1,2,3}$ and put $V=100j$, $K=V-78$ and
$C=V-94$. Joining $j$ copies of the
Higman–Sims graph gives the following three jumps.

#claim[
  #labeltext[Theorem B.] For each of these three caps,
  $ F((K/V)^(-))< F(K/V)=C/V. $
  As $p$ tends to zero from above,
  $ V F((K+77p)/V)=C+32p+60(p^2+p^3)+O(p^(3+19/40)). $
  At the jump every maximizer consists of the $j$ copies
  with equal masses, allowing independent blowups.
]

The caps are $11/50$, $61/100$ and $37/50$.
We give a packing formula at all 22 residues of the
Higman–Sims degree. It yields exact finite intervals for a
bistar against a star, for every split of the center degrees.
For instance, let the star have $K m+1$ leaves and the
bistar have order $94m+1$, with its two center degrees
as equal as possible. For all sufficiently large $m$ the
Ramsey number is $V m+1$. The avoiding coloring at $V m$
is unique up to isomorphism.

#sub[Why identical copies do not suffice]
Put $H(r)=r(1-F(1-1/r))$. For $r>=2$ its value is
the least possible maximum cost $H(r_i)$ in a partition
of $r$ into $floor(r)$ parts $1<=r_i<2$. Thus the
degree problem at every cap above one half reduces to
the range below it.

In each of $2<r<3$ and $3<r<4$, there is an open
interval where the equal partition is strictly worse.
We prove a corresponding result on actual Ramsey colorings.
For two intervals of bistar-to-star size ratios, every
near-optimal avoiding coloring has red components differing
in order by a positive fraction of the graph, even with
a balanced red bistar. We identify the first possible
failure in each strip in terms of one common parameter.
Its numerical value is unknown.


#pagebreak()
= Contents
#v(1pt)
#set text(size: 11.5pt)
#entry("01", [A cubic bound on the least common neighborhood], <ch-proof>)
#entry("02", [Including triangles through the Higman--Sims density], <ch-triangles>)
#entry("03", [Isolation at equality], <ch-isolation>)
#entry("04", [The right side of the jump], <ch-right>)
#entry("05", [A range of exact orders and Ramsey numbers], <ch-strip>)
#entry("06", [Integer packings of the Higman--Sims graph], <ch-integer>)
#entry("07", [Arithmetic improvement of the cubic in the regular triangle-free case], <ch-rounding>)
#entry("08", [A sharp component bound from adjacent neighborhood unions], <ch-copies>)
#entry("09", [Reducing every large degree cap to smaller ones], <ch-fold>)
#entry("10", [When equal components fail], <ch-unequal>)
#entry("11", [Exact Ramsey intervals from joined Higman--Sims graphs], <ch-multiple>)
#set text(size: 11.4pt)

#pagebreak(weak:true)
#small(tint:ocean)[01 #h(6pt) / #h(6pt) PROOF]
#v(-3pt)
= A cubic bound on the least common neighborhood
<ch-proof>
For a graph with positive vertex masses summing to one, write $d_x$ for the mass of the open neighborhood of $x$ and $k_(x y)$ for that of $N\(x\)inter N\(y\)$. Let $a\(H\)$ be the least $k_(x y)$ over nonadjacent pairs, including $x = y$. The degree caps in this section are less than $1\/2$. Thus no vertex is universal, and including repetitions does not change $a\(H\)$.

== The result
<ch-proof-the-result>
Write $K\(d\)$ for the zero in $\[d^2\,d^2\/\(1 - d\)\]$ of #formula("", $display(f\(d\,c\)= c^3 +\(3 d - 4\)c^2 +\(5 d - 1\)c - 4 d^3 + d^2 .)$) For $0 < d lt.eq 1\/3$ the cubic is strictly concave in $c$ there, positive at the left end and negative at the right. The convenient parametrization is #formula("1", $display(v = q^2\(q + 3\)^2\,quad d = frac(q\(q^2 + 3 q + 1\), v)\,quad c = K\(d\)= frac(q\(q + 1\), v) .)$) In fact $d'\(q\)= -\(q^3 + 3 q^2 + 3 q + 3\)\/\(q^2\(q + 3\)^3\)< 0$. At $d = 1\/3$ we have $q^3 + 3 q^2 = 3$ and $q > 4\/5$. Substitution verifies $f\(d\,c\)= 0$ and $d^2 < c < d^2\/\(1 - d\)$.

#strong[Theorem.] In each of these classes the supremum of $a\(H\)$ is at most $K\(d\)$.

#figure(
  align(center)[#table(
    columns: 2,
    align: (auto,auto,),
    table.header([Graphs], [Range],),
    table.hline(),
    [All graphs with $d_x lt.eq d$], [$0 < d lt.eq 6083\/33620$],
    [Triangle-free graphs with $d_x lt.eq d$], [$0 < d lt.eq 11\/50$],
    [Triangle-free graphs with $d_x = d$], [$0 < d lt.eq 1\/3$],
  )]
  , kind: table
  )

In each row the supremum reaches the bound if and only if there exists a strongly regular graph with parameters #formula("", $display(\(v\,d v\,0\,c v\).)$) In this case $q$ is a positive integer. The maximizers are precisely the independent blowups of such graphs with mass $1\/v$ on each class. If the regular class is empty, its upper bound holds vacuously.

The #link(<ch-triangles>)[triangle estimate] extends the first row to $11\/50$, the full range of the second row. The proof here establishes the simpler bounds first.

#link("https://arxiv.org/pdf/2006.01937#page=11")[Razborov\'s Theorem 3.1] already proves the last row\'s inequality up to $3\(10 - sqrt(2)\)\/98$. The cubic here also applies over the interval where that result uses a slightly larger quartic bound. At higher densities some of his other estimates are stronger. #link(<ch-rounding>)[Rounding] gives explicit strict improvements for the three densities he singles out on #link("https://arxiv.org/pdf/2006.01937#page=33")[p. 33]. The first row applies to the unrestricted #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=57")[Ramsey obstruction (§20)]. No existence claim about hypothetical strongly regular graphs is needed.

== Controlling the degree deficits
<ch-proof-controlling-the-degree-deficits>
All integrals are finite averages with the given weights. Matrix products use these weights at the intermediate vertex. The adjacency kernel $A$ is symmetric, $k = A^2$, $I$ is the identity operator and $J$ has constant kernel one. Use $chevron.l thin\,thin chevron.r$ for the weighted inner product.

Suppose $d_x lt.eq d$ and $k_(x y) gt.eq c$ on nonedges. We first allow any nearby floor $c$, including one just below (1). Set #formula("", $display(W = d^2 -\(1 - d\)c\,quad r > 0\,quad ell = c + r\,quad r ell = W\,#h(2em) E = frac(W, d + c) .)$) At (1) we have $r = q\/v$. Put $delta = d upright(bold(1)) - A upright(bold(1)) gt.eq 0$, $eta = integral delta$. The kernel $B = k + c A - c J$ is entrywise nonnegative, and its row sums satisfy #formula("2", $display(m = B upright(bold(1)) = W upright(bold(1)) -\(d + c\)delta - A delta\,#h(2em) 0 lt.eq delta lt.eq E\,#h(2em) integral\(W - m\)=\(2 d + c\)eta - integral delta^2 gt.eq\(2 d + c - E\)eta .)$)

#strong[Lemma 1.] If $d gt.eq 2 r$ then the operator #formula("", $display(Q = r I - A +\(d - r\)J)$) has $chevron.l f\,Q f chevron.r gt.eq integral delta f^2$ for every real $f$.

#emph[Proof.] For $integral u = 0$ we have #formula("", $display(chevron.l u\,\(A^2 + c A\)u chevron.r = chevron.l u\,B u chevron.r lt.eq integral m u^2 .)$) The inequality follows by averaging $2 u\(x\)u\(y\)lt.eq u\(x\)^2 + u\(y\)^2$ against $B$. Since #formula("", $display(\(ell + r\)\(r I - A\)= W I - A^2 - c A +\(r I - A\)^2\,)$) it follows that $chevron.l u\,Q u chevron.r gt.eq\(d + c\)integral delta u^2\/\(ell + r\)gt.eq integral delta u^2$. Now $Q upright(bold(1)) = delta$. Adding any constant to $u$ adds identical cross and constant terms to both sides. $square.stroked.tiny$

== A cubic moment inequality
<ch-proof-a-cubic-moment-inequality>
For clarity $integral F^j$ in this section means $integral.double F\(x\,y\)^j$ for a kernel. Operator products inside a formula for a kernel still have their usual meaning. Set #formula("", $display(P = A Q A\/ell\,#h(2em) D = frac(W A -\(A B + B A\)\/2, ell) .)$) By Lemma 1, $P$ is positive semidefinite. Express it as a Gram kernel of vectors $u_x$. Then #formula("3", $display(integral P^3 = ∥integral u_x^(times.o 3)∥^2 gt.eq 0 .)$) Using $0 lt.eq A lt.eq 1$ entrywise and $0 lt.eq m lt.eq W$ gives $- r lt.eq D lt.eq 0$ on nonedges and $0 lt.eq D lt.eq r$ on edges. In addition #formula("4", $display(ell integral A D = integral B\(d - k\)+ d integral\(W - m\)- W eta .)$) Here $A D$ inside the integral is the #strong[entrywise] product. Indeed $integral.double A\(x\,y\)\(A B\)\(x\,y\)= integral k B$, and similarly for $B A$. Subtract from $W\(d - eta\)$ and use $integral B = integral m$.

Put #formula("", $display(a = c - d^2 + r d\,quad b = d^2 + r\(1 - d\)\,quad U = d\(1 - d + r\)\,quad L = U^2 + U a + a^2\,quad g = 3 b^2\/ell .)$) Thus $a + b = ell$ and $a + d - c = - b + d + r = U$. Define $T = a J - ell A + B + D$. Direct expansion gives #formula("5", $display(P\(x\,y\)- T\(x\,y\)= frac(c - 2 d\(d - r\), 2 ell)\(delta_x + delta_y\)+ frac(d - r, ell) delta_x delta_y .)$) To see this, use $A^3 =\(A B + B A\)\/2 - c k + c\(A J + J A\)\/2$ and $\(A J A\)\(x\,y\)=\(d - delta_x\)\(d - delta_y\)$. The constant term uses $r ell = W$. Thus $P lt.eq T$ entrywise in the regular case, or whenever $2 d\(d - r\)gt.eq c +\(d - r\)E$.

On nonedges $T lt.eq a + B$, with $B = k - c$ at the pair. The identity #formula("", $display(\(a + B\)^3 = a^3 + L B - B\(d - k\)\(U + 2 a + B\))$) gives the desired secant bound. On edges $T = - b + k + D$. When $k = 0$, #formula("", $display(T^3 lt.eq - b^3 + 3 b^2 D)$) since $0 lt.eq D lt.eq r lt.eq b$. For the first row of the theorem we also use #formula("6", $display(L > 3 b^2 + g d\,#h(2em) d L > U^3 + b^3 .)$) For fixed $D$ the function #formula("", $display(k mapsto 3\(D - b\)^2 + 3\(D - b\)k + k^2 + g\(d - k\))$) is convex. At zero it is at most $3 b^2 + g d$. At $d$ it is at most $\(U^3 + b^3\)\/d$, by writing the first three terms as a difference of cubes divided by $d$. Thus it is at most $L - xi$ on $\[0\,d\]$ for some $xi > 0$. Multiplying by $k$ gives the edge bound including the increment in the cube. In the triangle-free cases choose any $xi > 0$, since $k = 0$ on edges.

Integrate the two estimates and use (2)--(5). When $L gt.eq g d$, the result is #formula("7", $display(0 lt.eq integral P^3 & lt.eq S - H eta - xi integral_(upright("edge")) k\
 & quad - integral_(upright("nonedge")) B\(d - k\)\(U + 2 a - g + B\)\,\
S & =\(1 - d\)a^3 - d b^3 + L W\,\
H & =\(2 d + c - E\)\(L - g d\)- a^3 - b^3 + g W .)$) Indeed the common linear term is $L integral B$. The edge correction $3 b^2 integral A D$ contributes $g integral B\(d - k\)$ plus $g d integral\(W - m\)- g W eta$, canceling the edge loss $g k\(d - k\)$. For regular graphs $m = W$ identically, so (7) holds there even if $L < g d$.

== Specializing the constants
<ch-proof-specializing-the-constants>
At (1) we have $d > 2 r$, #formula("", $display(a = frac(q + 2, q\(q + 3\)^3)\,quad b =\(q + 2\)a\,quad U =\(q^2 + 3 q + 1\)a\,quad S = 0\,quad U + 2 a - g = frac(q + 2, \(q + 3\)^2)\(1 - 3 d\).)$) Thus (7) applies to the regular triangle-free case. For $q gt.eq 2$ we have the following identities. #formula("", $display(2 d\(d - r\)- c -\(d - r\)E & = frac(q^4 + 6 q^3 + 9 q^2 - q - 4, q\(q + 3\)^3\(q^2 + 4 q + 2\))\,\
\(L - g d\)\/a^2 & = q^4 + 3 q^3 - 3 q^2 - 12 q - 3\,\
H\/a^2 & = frac(2 q^6 + 15 q^5 + 29 q^4 - 27 q^3 - 137 q^2 - 124 q - 31, \(q + 3\)\(q^2 + 4 q + 2\)) .)$) All three are strictly positive. Replace $q$ by $2 + t$ in each numerator to get only positive coefficients. This covers all triangle-free graphs through $d\(2\)= 11\/50$. For $q gt.eq 20\/7$ use #formula("", $display(\(L - 3 b^2 - g d\)\/a^2 & = q^4 + 3 q^3 - 6 q^2 - 24 q - 15\,\
\(d L - U^3 - b^3\)\/a^2 & = frac(q^5 + 7 q^4 + 17 q^3 + 16 q^2 + 3 q - 3, q\(q + 3\)^2) .)$) The first is $9745\/2401$ at $20\/7$ and strictly increasing thereafter. The second is visibly positive. This proves (6) up to $d\(20\/7\)= 6083\/33620$. See #text(fill: ink)[the exact checks].

== Finite equality
<ch-proof-finite-equality>
If every nonedge has codegree at least the value in (1), then (7) forces regularity and the absence of triangles in each row. Moreover, every nonedge has $k = c$ or $k = d$, since the term $B^2\(d - k\)$ remains even at $d = 1\/3$. The second possibility means the two vertices have identical neighborhoods. Such vertices, called twins, fall into independent classes with complete or empty joins. Since $B$ is $d - c$ on each class square and zero elsewhere, $m = W$ gives class mass $W\/\(d - c\)= 1\/v$. The quotient has the claimed parameters. Conversely any blowup with those masses attains the bound.

These parameters force $q$ integral. Indeed $v\,d v\,c v$ are integers and #formula("", $display(2 d v = v - c v +\(1 - c v\)sqrt(v) .)$) Here $c v = q\(q + 1\)> 1$. Thus $sqrt(v)$ is rational, and so is $q =\(sqrt(v) - c v\)\/2$. Since $q^2 + q = c v$, $q$ is integral. This proves the upper bounds and classifies finite equality.

== Equality for a supremum
<ch-proof-equality-for-a-supremum>
Suppose a sequence approaches equality at fixed $d$. Use its actual floors $c_j arrow.r c$ in (2)--(7), recalculating $r\,ell$ and the other constants for each $c_j$. All strict signs needed in the applicable row persist, $xi$ can be chosen uniformly, and $S arrow.r 0$. At $d = 1\/3$ the possible negative part of $U + 2 a - g$ tends to zero and all factors stay bounded. Consequently, along the sequence, #formula("8", $display(eta arrow.r 0\,#h(2em) integral_(upright("edge")) k arrow.r 0\,#h(2em) integral_(upright("nonedge")) B^2\(d - k\)arrow.r 0 .)$)

Let $rho\(x\,y\)=\|N\(x\)triangle.stroked.t N\(y\)\|$ in vertex mass and put $h = d - c > 0$ using the limiting constants. Join two samples in a relation $x tilde.op y$ if $rho\(x\,y\)< h$. For independent samples the following alternatives have errors tending to zero in probability.

#figure(
  align(center)[#table(
    columns: 3,
    align: (auto,auto,auto,),
    table.header([Pair], [Distance], [$B$],),
    table.hline(),
    [Edge], [$2 d + o\(1\)$], [$o\(1\)$],
    [Nonedge with $x ≁ y$], [$2 h + o\(1\)$], [$o\(1\)$],
    [Nonedge with $x tilde.op y$], [$o\(1\)$], [$h + o\(1\)$],
  )]
  , kind: table
  )

Indeed each degree converges to $d$ in probability, and (8) forces the alternatives using $rho = d_x + d_y - 2 k_(x y)$. In particular the probability of an edge with $x tilde.op y$ tends to zero. Boundedness gives $B = h upright(bold(1))_tilde.op + o\(1\)$ in $L^1$. Since $m arrow.r W$ in $L^1$ by (2), the mass of $C_x = { y : x tilde.op y }$ converges in probability to $1\/v$ for a random $x$.

For each fixed number of independent samples the table holds simultaneously up to an error tending to zero with probability tending to one. By the triangle inequality $tilde.op$ then partitions this tuple, and twin samples have the same adjacency to any other sampled vertex since the edge distance differs from both nonedge distances. Let $p_t$ be the probability of $t$ pairwise unrelated samples. On that event their $C_x$ have negligible overlap in expectation, since another independent sample in two of them would violate transitivity. Therefore #formula("", $display(p_1 = 1\,#h(2em) p_(t + 1) = p_t\(1 - t\/v\)+ o\(1\).)$) This is an unconditional estimate, using the event indicator in the union measure. If $v$ were nonintegral, the limit would be negative at $t + 1 = floor.l v floor.r + 2$. Thus $v$ is integral and $p_v$ has positive limit.

Condition on $v$ pairwise unrelated representatives. Their classes cover the graph with overlaps and omissions of total mass $o\(1\)$ in probability. An additional sample has the adjacency of its representative to every other representative with probability $1 - o\(1\)$, including nonadjacency to its own. Thus, by averaging over that extra sample, we can choose representatives for which the partition, class masses and all these adjacency rules hold up to $o\(1\)$ in mass, with the table and degree estimates on the representatives themselves. Their degrees and pair codegrees in the sampled graph divided by $v$ differ from the ambient ones by $o\(1\)$. Taking a constant subsequence of this finite graph on $v$ vertices gives exactly the required strongly regular graph. The same argument gives edit distance $o\(1\)$ in mass from a blowup, since two additional samples obey the same rules with probability $1 - o\(1\)$. Here the classes have mass $1\/v + o\(1\)$. If splitting atoms is allowed one can rebalance by moving mass $o\(1\)$. See also #link(<ch-isolation>)[isolation] for a stronger conclusion at equality. This completes the proof. $square.stroked.tiny$

== From the cubic to finite Ramsey numbers
<ch-proof-from-the-cubic-to-finite-ramsey-numbers>
The #link(<ch-triangles>)[triangle calculation] extends the unrestricted row of the theorem to $11\/50$. At equality, #link(<ch-isolation>)[ISOLATION] forces the complete joins of the strongly regular graph even after a small perturbation. This gives a jump in the optimal nonedge floor as a function of the cap. #link(<ch-right>)[RIGHT] finds the first three terms above the jump and imposes a finite design condition for exact equality there. The #link(<ch-rounding>)[arithmetic improvement] uses different information. Near regular equality the masses of twin classes and the rank of a spectral projection impose separate arithmetic constraints.

For Higman--Sims the 100 mandatory classes give integer constraints on their sizes. #link(<ch-integer>)[INTEGER] solves the resulting packing problem for every residue modulo 22. #link(<ch-strip>)[STRIP] uses this table and isolation to determine the order and structure of extremal graphs of large maximum degree with a prescribed common-neighbor floor.

At a higher degree cap the complement can have several components. The #link(<ch-copies>)[component inequality] has just enough range to determine the new optima at $61\/100$ and $37\/50$. A clique blowup of the complement of Higman--Sims has minimum closed degree 78 and maximum adjacent union 94 in mass units totaling 100. Taking two or three copies and complementing gives the two high caps. For a general cap at least $1\/2$, #link(<ch-fold>)[FOLD] reduces the problem to smaller caps. A separate rule is needed on approaching a jump from the left. Throughout the higher range, repeat pairs are included in the nonedge test. #link(<ch-unequal>)[UNEQUAL] proves that equal components can fail and identifies the onset across all integer strips in terms of a single parameter below two.

#link(<ch-multiple>)[MULTIPLE] treats the three discrete Ramsey intervals together. For the star with $s$ leaves and a bistar of order $ell$, a proposed host order $N$ imposes degree cap $s - 1$ and common count at least $N - ell + 1$ in the graph of the star color, in the balanced case. This is the #link("https://github.com/colinvkim/math/blob/main/graph-theory/bistar-star/paper.pdf#page=4")[finite split formula (§3)]. The threshold for the common count increases with $N$. Maximizing the order at a #strong[fixed] common count would fail for the higher two caps, since a balanced complete bipartite graph already allows order $2\(s - 1\)$.

#pagebreak(weak:true)
#small(tint:ocean)[02 #h(6pt) / #h(6pt) TRIANGLES]
#v(-3pt)
= Including triangles through the Higman--Sims density
<ch-triangles>
Use the #link(<ch-proof>)[notation and moment calculation]. The basic estimate treats a triangle as a loss at its three edges. Each triangle also lowers entries of the Gram matrix at many nonedges. Keeping those contributions gives the following strengthening.

#strong[Theorem.] If $0 < d lt.eq 11\/50$, every graph with $d_x lt.eq d$ has $a\(H\)lt.eq K\(d\)$. Equality, even for the supremum, requires a strongly regular graph of parameters $\(v\,d v\,0\,c v\)$ from (1) of #link(<ch-proof>)[the cubic theorem]. The equality and stability statements there hold without the triangle-free hypothesis.

We need only prove the assertion for $2 lt.eq q lt.eq 3$. For $q > 3$ the first row of the earlier theorem applies. We use its notation with a floor $c$ equal to $K\(d\)$ or sufficiently close to it. All scalar inequalities used below are strict at (1), so they persist in this neighborhood. Integrals over pairs always count both orders. In this note all variables in an integrand are multiplied as scalars unless a matrix product is explicitly indicated.

== Bookkeeping for the third moment
<ch-triangles-bookkeeping-for-the-third-moment>
Write $h = d - c$, $F_y = W - m_y$, and abbreviate $k_(x y)$ to $k$ in a two-variable integrand. Put #formula("8", $display(G & = U + 2 a - g\, & J_0 & = L - 3 b^2 - g d\,\
A_0 & = 3 b - r\, & T_0 & = 6 b - 3 r\,\
omega & = 1 - frac(W + c d\/2, d\(d + c\))\,#h(2em) & beta & = 3\(h + 2 a - r\)\/ell\,\
gamma & = 11 a^2\/\(4 ell\)\, & rho & = frac(A_0\(d - r\)^2\/d - 2 a d, ell) - frac(ell beta, 120) .)$) The scalar facts needed for $2 lt.eq q lt.eq 3$ are given below. In particular (2)--(5) of #link(<ch-proof>)[the proof] apply with $L > g d$ and $H > 0$. We replace its edge estimate (6).

Define two differences by #formula("", $display(I_E & = integral_(upright("edge")) [- b^3 + L k - g k \( d - k \) + 3 b^2 D - T^3]\,\
I_N & = integral_(upright("nonedge")) [a^3 + L B - g B \( d - k \) - T^3] .)$) The same calculation as (7) gives #formula("9", $display(0 lt.eq integral P^3 lt.eq S - H eta - I_E - I_N .)$) We will show $I_E + I_N gt.eq xi integral_(upright("edge")) k$ for a fixed $xi > 0$. The separate differences need not be positive.

At a vertex $y$ keep the following three sums. #formula("", $display(phi.alt\(k\)= min { k\,r\,k\(d - k\)\/\(d - r\)}\,#h(2em) R_k =\(T_0 - 3 k\)_(+)\,)$) #formula("", $display(t_y = integral_(N\(y\)) k_(y z)\,#h(2em) u_y = integral_(N\(y\)) phi.alt\(k_(y z)\)\,#h(2em) V_y = integral_(N\(y\)) k_(y z) R_(k_(y z)) .)$) Since $B = k$ on edges, $0 lt.eq u_y lt.eq t_y lt.eq m_y lt.eq W$. In vertex integrals we suppress the subscript $y$.

== Contributions at nonedges
<ch-triangles-contributions-at-nonedges>
On a nonedge put $C = - D in\[0\,r\]$ and define #formula("", $display(Z_(x y) = ell^(- 1) integral_(N\(x\)inter N\(y\)) phi.alt\(k_(y z)\)\,#h(2em) Z_(*) =\(Z_(x y) + Z_(y x)\)\/2 .)$) Then $0 lt.eq Z_(*) lt.eq C$ by the two matrix products in the definition of $D$ before (3). Indeed the product $A B$ at $x\,y$ includes $B_(z y) = k_(y z)$ for each $z$ in both neighborhoods. Since $T = a + B - C$, the difference in the cube satisfies #formula("10", $display(\(a + B\)^3 - T^3 & gt.eq\(a + B\)^3 -\(a + B - Z_(*)\)^3\
 & gt.eq 11 / 4 a^2 Z_(*) - 2 a Z_(*)^2 + 3 B\(B + 2 a - r\)Z_(*) .)$) The last line discards $Z_(*)\(Z_(*) - a\/2\)^2$ and $3 B Z_(*)\(r - Z_(*)\)$.

On integration, the first two terms of (10) give at least #formula("11", $display(gamma integral_(upright("edge")) phi.alt\(k\)\(d - E - k\)- frac(2 a d, ell^2) integral u^2 .)$) In fact $ell integral_(x in.not N\(y\)) Z_(x y)$ equals $integral_(z in N\(y\)) phi.alt\(k_(y z)\)\(d_z - k_(y z)\)$, and $d_z gt.eq d - E$. For the second term average the two oriented squares, use $Z_(x y) lt.eq u_y\/ell$ and integrate in $x$, obtaining $integral_x Z_(x y)^2 lt.eq d u_y^2\/ell^2$.

Write $e = d - k = h - B$. Beyond (10), the secant identity of #link(<ch-proof>)[the proof] contributes $B e\(G + B\)$ to $I_N$. We can replace $Z_(*)$ by $Z_(x y)$ in the last term of (10) after integration by symmetry. At most $e$ of the mass of $N\(y\)$ lies outside $N\(x\)$, so $ell Z_(x y) gt.eq u_y - r e$. We claim #formula("12", $display(e\(G + B\)+ 3\(B + 2 a - r\)Z_(x y) med gt.eq med min { beta u_y\,5 beta W\/6 } .)$) If $e gt.eq G$, then $e\(G + B\)- h G =\(e - G\)\(h - e\)gt.eq 0$ and $h G > 5 beta W\/6$. Otherwise $B > h - G$. Using $u_y lt.eq W$ and the bound on $Z_(x y)$, the left side minus $beta u_y$ is at least #formula("", $display(e [G + B - 3 r - frac(3 r, ell) \( B + 2 a - r \)] .)$) The bracket is increasing in $B$ and positive at $h - G$.

The mass of $B$ over nonedges at $y$ is $W - F_y - t_y$. For $0 lt.eq u lt.eq W$ we have $\(u - 5 W\/6\)_(+)\(W - u\)lt.eq u^2\/120$ by completing a square. Thus (11) and (12) yield #formula("13", $display(I_N gt.eq  & integral_(upright("edge")) phi.alt\(k\)[gamma \( d - E - k \) + beta W]\
 & - beta integral u\(F + t\)- (frac(2 a d, ell^2) + beta / 120) integral u^2 .)$)

== Contributions at edges
<ch-triangles-contributions-at-edges>
Since $T = - b + k + D$ on edges, $0 lt.eq D lt.eq r$ gives #formula("14", $display(I_E gt.eq  & integral_(upright("edge")) k [J_0 + \( g + 3 b \) k - k^2 + r \( T_0 - 3 k - R_k \)]\
 & + integral_(upright("edge")) [A_0 D^2 + k R_k D] .)$) Indeed the terms with $D$ after expansion are $\(3 b - D\)D^2 + k\(6 b - 3 k - 3 D\)D$. Use $D lt.eq r$ in the coefficients, then use the upper bound $r$ once more for a negative multiplier.

Two estimates for the last line of (14) supply the compensation in (13). First, at an edge $x y$ the matrix product satisfies #formula("", $display(W -\(A B\)\(x\,y\)gt.eq F_y + u_y - r k .)$) This follows by summing $B_(z y)$ over $z$ outside $N\(x\)$, keeping $z in N\(y\)$ and using $phi.alt lt.eq r$ for the lost intersection. The integral against $k R_k$ is the same for $A B$ and $B A$, so #formula("15", $display(integral_(upright("edge")) k R_k D gt.eq ell^(- 1) integral V\(F + u\)-\(r\/ell\)integral_(upright("edge")) k^2 R_k .)$)

Second, for every $y$ one has #formula("16", $display(ell integral_(x in N\(y\)) D\(x\,y\)gt.eq\(d - r\)u_y + omega d F_y .)$) To see this, $\(A B - B A\)\(x\,y\)= c\(delta_x - delta_y\)$. Using $A B$ for the sum gives #formula("", $display(ell integral_(x in N\(y\)) D\(x\,y\) & gt.eq W d_y - integral_z k_(y z) B_(y z) - c d thin delta_y\/2\
 & gt.eq integral_z\(d - k_(y z)\)B_(y z) + omega d F_y .)$) The last step uses $\(d + c\)delta_y lt.eq F_y$. On edges $k\(d - k\)gt.eq\(d - r\)phi.alt\(k\)$, proving (16). Cauchy\'s inequality, $d_y lt.eq d$ and (16) give #formula("17", $display(ell^2 integral_(upright("edge")) D^2 gt.eq frac(\(d - r\)^2, d) integral u^2 + 2 omega\(d - r\)integral u F .)$)

== Combining the estimates
<ch-triangles-combining-the-estimates>
Define $x\(k\)= phi.alt\(k\)\/k$ for $k > 0$, with $x\(0\)= 1$, and set #formula("", $display(C\(k\)= J_0 +\(g + 3 b\)k - k^2 + r\(T_0 - 3 k - R_k\)+ x\(k\)\[beta W + gamma\(d - E - k\)\]- r k R_k\/ell .)$) Combining (13)--(17) and using $2 omega\(d - r\)A_0 > ell^2 beta$ to absorb the $u F$ term gives #formula("18", $display(I_E + I_N gt.eq integral_(upright("edge")) k C\(k\)+ ell^(- 1) integral [rho u^2 + u V - ell beta u t] .)$) We used $V F gt.eq 0$. The two remaining scalar bounds, verified below, are strict for every $0 lt.eq k lt.eq d$. #formula("19", $display(C\(k\) & > 3 / 8 r\(1 - x\(k\)\)\,\
ell beta - R_k -\(rho - 1\/25\)x\(k\) & < 3 / 5\(1 - x\(k\)\).)$) Integrate the second inequality multiplied by $k$ over each neighborhood. Then (18) and compactness in the first line of (19) show that for some $xi > 0$, #formula("", $display(I_E + I_N gt.eq xi integral_(upright("edge")) k + ell^(- 1) integral [3 / 8 W \( t - u \) + 1 / 25 u^2 - 3 / 5 u \( t - u \)] .)$) The bracket is nonnegative. Replace $W$ by $t lt.eq W$ and use the negative discriminant of $\(3\/8\)\(1 - x\)+ x^2\/25 -\(3\/5\)x\(1 - x\)$ with $x = u\/t$ when $t > 0$.

At (1), $S = 0$, so (9) forces $eta = 0$ and $integral_(upright("edge")) k = 0$. Now (7) in #link(<ch-proof>)[the proof] applies directly in the triangle-free regular case. For a sequence tending to equality, (9) gives $eta arrow.r 0$ and $integral_(upright("edge")) k arrow.r 0$ by uniformity in (19). In that case (13) gives $I_N gt.eq - o\(1\)$, and in fact $I_N gt.eq integral_(upright("nonedge")) B\(d - k\)\(G + B\)$ by dropping the entire nonnegative cube difference in (10). Also $I_E gt.eq - o\(1\)$ by (14) and boundedness. Thus (9) gives (8) of the earlier proof as $G > 0$. The #link(<ch-proof-equality-for-a-supremum>)[same sampling argument] completes the proof. $square.stroked.tiny$

== Exact scalar checks
<ch-triangles-exact-scalar-checks>
Here is the list checked in #text(fill: ink)[check\_extension.py] on $2 lt.eq q lt.eq 3$ with (1). #formula("", $display(0 < 2 r < T_0\/3 < d - r\,quad 2 a > r\,quad 0 < G < h\,quad h G > 5 beta W\/6\,quad ell > 3 r\,\
h - 3 r - 3 r\(h - G + 2 a - r\)\/ell > 0\,quad omega > 0\,quad 2 omega A_0\(d - r\)> ell^2 beta .)$) The remaining checks are (19). Take successive intervals with endpoints $0\,r\,2 r\,T_0\/3\,d - r\,d$. The formulas for $x\(k\)$ are $1$ on the first, $r\/k$ on the middle three and $\(d - k\)\/\(d - r\)$ on the last. Use $R_k = T_0 - 3 k$ until $T_0\/3$, then zero. All expressions are rational on each interval.

For a polynomial in $k$ of degree $n$ on $\[u\,v\]$ test the coefficients of #formula("", $display(\(1 + t\)^n f (frac(u + v t, 1 + t)) .)$) Strict positivity of every coefficient proves positivity on the closed interval, including the leading coefficient for the right endpoint. The verifier applies this to both numerator and denominator of each difference, then checks each resulting rational coefficient in $q$ by the same test on $\[2\,3\]$. The five intervals use respectively $4\,6\,6\,6\,4$ coefficients for the first inequality and $3\,5\,5\,4\,3$ for the second. All pass. This is a finite identity and sign check. The resulting inequalities hold on whole real intervals.

#pagebreak(weak:true)
#small(tint:ocean)[03 #h(6pt) / #h(6pt) ISOLATION]
#v(-3pt)
= Isolation at equality
<ch-isolation>
Suppose a triangle-free strongly regular graph with parameters $\(v\,k\,0\,mu\)$ exists for an integer $q gt.eq 2$, where #formula("", $display(v = q^2\(q + 3\)^2\,#h(2em) k = q\(q^2 + 3 q + 1\)\,#h(2em) mu = q\(q + 1\).)$) Put $D = k - mu = q^2\(q + 2\)$, $d = k\/v$, $c = mu\/v$. In this note scale all vertex masses to sum to $v$, including those of a finite unweighted graph by giving each vertex mass $v\/N$. Write $A$ for the ordinary adjacency matrix of a graph with these parameters. In particular #formula("", $display(A^2 = D I - mu A + mu J .)$) Thus $A$ is nonsingular. We allow more than one isomorphism type.

== A forced partition
<ch-isolation-a-forced-partition>
#strong[Theorem.] There is a $delta_0 > 0$ depending only on $q$ with the following property. Let a finite simple graph with positive masses have maximum degree at most $k + delta$ and codegree at least $mu - delta_0$ at every nonedge, where $0 lt.eq delta lt.eq delta_0$. Then its vertices can be partitioned into $v$ classes, indexed by some graph with these parameters, so that all pairs of classes indexed by an edge are completely joined. Each class has mass $1 + O_q\(delta\)$ and every vertex has at most $O_q\(delta\)$ neighbors by mass beyond these joins.

In particular at $delta = 0$ every such graph is an independent blowup with mass one in every class. Thus #formula("", $display(sup_(0 < x < d) F\(x\)< c = F\(d\).)$) The same partition assertion holds at $q = 1$ for triangle-free regular graphs. In the displayed jump we use $F$ from Theorem A, with total mass one.

#emph[Proof.] First consider a sequence with both errors tending to zero. By #link(<ch-proof-equality-for-a-supremum>)[the cubic bound and its stability proof] and #link(<ch-triangles>)[the triangle estimate], after passing to a subsequence it has partitions $C_i$ with masses tending to one and edit error $o\(1\)$ in product mass from a blowup of a fixed graph $A$ as above. Indeed the estimates leading to (8) in the cubic proof are continuous in both degree cap and codegree floor near $\(d\,c\)$, with strict signs for the required scalar inequalities, even at $q = 2$. The constant $S$ tends to zero. For $q = 1$ use the actual regular degrees and the triangle-free row. Its degrees tend to $d$ since $K$ is strictly increasing by (1) there. The sampling proof only uses the limits in (8).

Write $R_i = union.big_(j tilde.op i) C_j$, where $tilde.op$ denotes adjacency in $A$. The mean mass of $N\(x\)triangle.stroked.t R_i$ for $x in C_i$ is $o\(1\)$. We show that #strong[every] vertex is within $o\(1\)$ of some row, uniformly.

Choose any sequence of vertices $x$ and take a further subsequence so that $f_i = lim\|N\(x\)inter C_i\|$ exists for each $i$. Then $0 lt.eq f_i lt.eq 1$, $s = sum_i f_i lt.eq k$. Whenever $f_i < 1$ a positive mass of $C_i$ is missed by $x$. Hence there is a missed vertex $y in C_i$ with $\|N\(y\)triangle.stroked.t R_i\|= o\(1\)$. The nonedge inequality gives $\(A f\)_i gt.eq mu$.

Let $b$ count the indices with $f_i = 1$. Since $k s gt.eq mu\(v - b\)$, #formula("", $display(b gt.eq v - k^2\/mu = k - D\/mu > mu .)$) Set $u = A f - mu\(upright(bold(1)) - f\)gt.eq 0$. We have #formula("", $display(sum_i u_i = D -\(k + mu\)\(k - s\)\,#h(2em) A u = D f - mu\(k - s\)upright(bold(1)) .)$) At any full index $i$, $\(A u\)_i lt.eq sum_j u_j$ forces $s = k$. Every full index is therefore adjacent to every member of the support of $u$. Distinct members would have more than $mu$ common neighbors, which is impossible. Hence $u = D e_j$ for some $j$, and $f = A e_j$. This proves the uniform assertion by compactness of the profile cube.

Reassign each vertex to a nearest row. Distinct rows stay a positive distance apart, so the mass moved is $o\(1\)$. Now each vertex has neighborhood within $o\(1\)$ of its prescribed row in the new partition. Two vertices whose labels are adjacent have codegree $o\(1\)$ by triangle-freeness of $A$. They must be adjacent. This proves the existence of the complete joins for some fixed $delta_0 > 0$ by contradiction.

Write $w_i$ for the new class masses and $alpha = w - upright(bold(1))$. Then $A alpha lt.eq delta upright(bold(1))$ and $sum_i\(A alpha\)_i = 0$. Thus each coordinate is $O_q\(delta\)$ in absolute value, and so is each $alpha_i$ by invertibility. At a vertex of class $i$ the mass of neighbors outside the prescribed joins is at most $delta -\(A alpha\)_i$. This proves the theorem. For any strictly smaller cap the balanced blowup is impossible, proving the jump. $square.stroked.tiny$

== The Higman--Sims case
<ch-isolation-the-higmansims-case>
At $q = 2$ we get $\(v\,k\,mu\)=\(100\,22\,6\)$. The #link("https://aeb.win.tue.nl/drg/graphs/Higman-Sims.html")[Higman--Sims graph] exists and is unique at these parameters. Thus #formula("", $display(F\(11\/50\)= 3\/50\,#h(2em) sup_(x < 11\/50) F\(x\)< 3\/50 .)$) In particular if a simple graph of order $N$ has maximum degree at most $11 N\/50$ and every distinct nonedge has at least $\(3\/50 - epsilon.alt\)N$ common neighbors, for sufficiently small absolute $epsilon.alt > 0$, then $100 divides N$ and it is the balanced independent blowup of the Higman--Sims graph. The threshold $epsilon.alt$ here is existential.

#pagebreak(weak:true)
#small(tint:ocean)[04 #h(6pt) / #h(6pt) RIGHT]
#v(-3pt)
= The right side of the jump
<ch-right>
Use the #link(<ch-isolation>)[isolation theorem] at an existing graph with $q gt.eq 2$. Write $m = v - 1 - k$, $D = k - mu$, $t = v - 2 - 2 k + mu$.

#strong[Theorem.] As $p arrow.b 0$, #formula("1", $display(v F\(\(k + m p\)\/v\)= mu + 2 D p + t\(p^2 + p^3\)+ O_q\(p^(3 + 19\/40)\).)$) In fact, for all sufficiently small positive $p$, #formula("1a", $display(v F\(\(k + m p\)\/v\)lt.eq mu + 2 D p + frac(t p^2, 1 - p) .)$) This is the bound obtained by #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=62")[capping every join separately (§22)]. Here the only degree assumption is on the total. Equal vertex weights and regularity suffice for the lower bound. For Higman--Sims the three coefficients after the constant are $32\,60\,60$ in the variable $p =\(100 d - 22\)\/77$.

#emph[Lower bound.] Use the #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=54")[product with common inner coordinates (§19)] and #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=57")[regular graphs of sparse degree (§20)]. The degree of the inner graph tends to $p$ from below, and its codegree floor can be taken at least $p^2 + p^3 - O\(p^(3 + 19\/40)\)$ in the limit. The cap $k$ in the product formula is slack. The common inner graph supplies the cubic term. Independent random joins only supply the quadratic term in this calculation.

== First-order constraints at every vertex
<ch-right-first-order-constraints-at-every-vertex>
Use total mass $v$ and degree cap $k + m p$. In proving the upper bound we may assume the codegree floor is $mu + L$ with $L gt.eq 2 D p + t p^2\/\(1 - p\)$. Write $i perp j$ for #strong[distinct] nonadjacent labels in the base graph $A$, and $B = J - I - A$. Use the partition from #link(<ch-isolation>)[isolation], with classes $V_i$ of masses $w_i = 1 + alpha_i$ and $alpha_i = O\(p\)$. Constants may depend on $q$. Matrix products on labels are ordinary, unweighted products.

For each $x in V_i$ write $f_x$ for the column of masses of its extra neighbors in each class. Thus $f_(x z) = 0$ for $z tilde.op i$, and #formula("", $display(upright(bold(1))^top f_x lt.eq r_i = m p -\(A alpha\)_i = O\(p\).)$) Let $F_i$ be the mean of $f_x$ over $V_i$, and $M$ the matrix with rows $F_i^top$. Counting extra edges in both directions gives $w_i M_(i j) = w_j M_(j i)$. Write $C = A "diag"\(alpha\)A$. Set #formula("", $display(R = max { parallel alpha parallel_oo\,med max_(i\,x in V_i) parallel f_x - p B e_i parallel_oo } = O\(p\)\,#h(2em) u = p R .)$) If $i perp j$, then for $x in V_i\,y in V_j$ the common count minus $mu$ is #formula("2", $display(C_(i j) +\(A f_x\)_j +\(A f_y\)_i + e\(x\,y\)\,)$) where $e$ is the mass of the intersection of the two extra neighborhoods. This holds even for adjacent pairs.

Fix $x$ and take $y$ uniformly by mass in $V_j$. The probability of adjacency is $p + O\(R\)$ and the first three terms of (2) vary by $O\(R\)$, so conditioning them on nonadjacency costs $O\(u\)$. Moreover the unconditional mean of $e\(x\,y\)$ is $t p^2 + O\(u\)$. Indeed, each of the $t$ common neighbors of $i\,j$ in $B$ contains mass $p + O\(R\)$ of extra neighbors of $x$, each joined to $y$ with probability $p + O\(R\)$. The two endpoint classes contribute $O\(u\)$ in total. The remaining classes contribute nothing. Since $e gt.eq 0$, its conditional mean is at most $t p^2\/\(1 - p\)+ O\(u\)$. Thus #formula("", $display(C_(i j) +\(A f_x\)_j +\(A F_j\)_i gt.eq 2 D p - O\(u\).)$) Average once more over $x$ and sum over ordered $i perp j$. For each $i$, #formula("", $display(sum_(j perp i) C_(i j) =\(k - 1\)\(A alpha\)_i\,#h(2em) sum_(j perp i)\(A f_x\)_j = D sum_(z perp i) f_(x z) .)$) These identities count respectively the other neighbors of a neighbor and the neighbors of a nonneighbor outside $N\(i\)$. Since $sum_i r_i = v m p$, the total left side is at most $2 D v m p$. There are a fixed number of inequalities. Hence #formula("3", $display(C_(i j) +\(A F_i\)_j +\(A F_j\)_i & = 2 D p + O\(u\) &  & \(i perp j\)\,\
r_i - sum_(z perp i) M_(i z) & = O\(u\) &  & \(upright("all ") i\).)$) In particular $M_(i i) = O\(u\)$.

Subtracting gives $\(A\(f_x - F_i\)\)_j gt.eq - O\(u\)$ for $j perp i$. Their sum is at most $O\(u\)$ by (3) and the degree cap. Thus each coordinate there is $O\(u\)$, and $f_(x i) = O\(u\)$.

The submatrix of $A$ induced on ${ j : j perp i }$ is invertible. Indeed if $z$ is supported there and $A z$ vanishes there, then $A z$ is supported on $N\(i\)$, and $sum z = 0$ by summing on the submatrix, which has degree $D$. On $N\(i\)$ we have $A^2 z = 0$ by independence of $N\(i\)$, hence $mu A z = 0$ there by the quadratic identity for $A$. Now $A z = 0$ and $z = 0$. Applying this inverse yields the uniform estimate #formula("4", $display(f_x = F_i + O\(u\).)$)

== Class sizes to second order
<ch-right-class-sizes-to-second-order>
Let $E$ be the off-diagonal part of $\(M + M^top\)\/2 - p B$, so $E$ vanishes on edges and on the diagonal. By balance $M = p B + E + O\(u\)$, and (3) gives #formula("5", $display(E upright(bold(1)) = - A alpha + O\(u\)\,#h(2em) Z = C + A E + E A = O\(u\)quad upright("on ") i perp j .)$) The second assertion uses $\(A B\)_(i j) = D$ there. Write $"diag"$ also for extraction of a diagonal. Summing (5) over $j perp i$ gives #formula("", $display("diag"\(A E A\)=\(mu - 1\)A alpha - A^2 alpha + O\(u\).)$) Indeed $E A$ contributes $- D A alpha$ up to $O\(u\)$, while $A E$ contributes $- A^2 alpha - "diag"\(A E A\)$ since $"diag"\(A E\)= 0$.

Now $N\(i\)$ is independent, so $"diag"\(A Z A\)= A^2 alpha + O\(u\)$ by (5) and $"diag"\(Z\)= A alpha$. On the other hand, #formula("", $display("diag"\(A C A\) & =\(k^2 - mu^2\)alpha - mu^2 A alpha\,\
"diag"\(A^2 E A\) & = - mu "diag"\(A E A\)- mu A^2 alpha + O\(u\).)$) Use $A^2 = D I - mu A + mu J$ and $sum alpha_i = 0$ for both. Combining, #formula("", $display(\[D\(k + mu - 1\)I - 3 mu\(mu - 1\)A\]alpha = O\(u\).)$) On zero-sum vectors the largest eigenvalue of $A$ is at most $q$ by its quadratic identity. At $q$ the eigenvalue of the bracket equals $q^2\(q^4 + 3 q^3 + 4 q^2 + 3 q + 1\)> 0$. We conclude #formula("6", $display(alpha = O\(u\)\,#h(2em) E upright(bold(1)) = O\(u\).)$)

== Averaging on nonedges
<ch-right-averaging-on-nonedges>
Use the Frobenius inner product on matrices. By (5)--(6), $2 chevron.l E\,A E chevron.r = chevron.l E\,Z - C chevron.r = O\(u R\)$ because $E$ is supported on distinct nonedges. Set $X = M - p B$. Thus $X = E + O\(u\)$ entrywise. Expanding gives #formula("7", $display(chevron.l B\,M M^top chevron.r & = v m t p^2 + 2 p chevron.l B^2\,X chevron.r + chevron.l X\,B X chevron.r\,\
chevron.l X\,B X chevron.r & = - parallel E parallel^2 + O\(p R^2\).)$) The second line uses $chevron.l E\,J E chevron.r = O\(u^2\)$. On $i perp j$ the entries of $B^2$ equal $t$, and on the diagonal they equal $m$. Write #formula("", $display(sigma = sum_i (r_i - sum_(j perp i) M_(i j)) gt.eq 0 .)$) Then $sum_i M_(i i) lt.eq sigma$, so $chevron.l B^2\,X chevron.r = - t sigma + m sum_i M_(i i) lt.eq m sigma$.

Take independent samples $x in V_i$, $y in V_j$ for $i perp j$ and put $b_(i j) = M_(i j)\/w_j$. Conditioning on nonadjacency changes the means of $\(A f_x\)_j$ and $\(A f_y\)_i$ by only $O\(u^2\)$. Indeed, the first change is minus the covariance of $\(A f_x\)_j$ and $f_(x j)\/w_j$, divided by $1 - b_(i j)$. Both variables vary by $O\(u\)$ by (4). For the unconditional mean of the last term of (2), #formula("", $display(bb(E) e\(x\,y\) & = sum_z frac(w_z, w_i w_j) bb(E)_(a in V_z) f_(a i) f_(a j) = sum_z frac(M_(i z) M_(j z), w_z) + O\(u^2\)\
 & =\(M M^top\)_(i j) - p^2 sum_z B_(i z) B_(j z) alpha_z + O\(p R^2\).)$) Here we used (4), balance, $R = O\(p\)$ and the expansion of $1\/w_z$ at one. The conditional mean is at most this expression divided by $1 - b_(i j)$. Since $b_(i j) = p + X_(i j) - p alpha_j + O\(R^2\)$ and $\(M M^top\)_(i j) = t p^2 + O\(p R\)$, this is at most #formula("", $display(frac(\(M M^top\)_(i j) - p^2 sum_z B_(i z) B_(j z) alpha_z, 1 - p) + frac(t p^2\(X_(i j) - p alpha_j\), \(1 - p\)^2) + O\(p R^2\).)$) On summing over $i perp j$ the linear terms in $alpha$ vanish. Indeed each $z$ occurs $m t$ times as a common neighbor in $B$. Also $sum_(i perp j) X_(i j) = - sigma$.

Summing (2) conditionally on nonadjacency, with equal weight per ordered pair $i perp j$, and applying (7) gives #formula("", $display(v m L lt.eq 2 D\(v m p - sigma\)+ frac(v m t p^2 + 2 m p sigma - parallel E parallel^2, 1 - p) + O\(p R^2\).)$) For small $p$ the coefficient of $sigma$ is negative. By (4) and (6), $R lt.eq parallel E parallel + O\(p R\)$, so the negative square absorbs the error. This proves (1a), hence (1). $square.stroked.tiny$

== Conditions at the upper bound
<ch-right-conditions-at-the-upper-bound>
For a finite graph attaining (1a), the last estimate forces $R = 0$. Thus the classes have mass one, there are no internal edges and every extra join is regular on both sides with degree $p$. The only loss left in the calculation is the omission of $e\(x\,y\)$ on adjacent pairs and the excess over the floor on nonadjacent pairs. Both must vanish. Equivalently for every $i perp j$, $x in V_i$ and $y in V_j$, #formula("8", $display(e\(x\,y\)= frac(t p^2, 1 - p) upright(bold(1))_({ x y in.not E\(H\)}) .)$) Conversely these conditions suffice for all small $p$, as same-class pairs see mass at least $k$. The upper estimate does not require existence of such designs.

== Attainment and further jumps
<ch-right-attainment-and-further-jumps>
Write $d_p =\(k + m p\)\/v$, $lambda = t p^2\/\(1 - p\)$, $U_p =\(mu + 2 D p + lambda\)\/v$. For all sufficiently small $p > 0$, if $F\(d_p\)= U_p$ then a finite design (8) exists, $p$ is rational, and #formula("", $display(sup_(x < d_p) F\(x\)< F\(d_p\).)$) There are only finitely many such $p$ in any closed subinterval of this range bounded away from zero. This leaves open whether there are any as $p arrow.b 0$.

#emph[Proof.] Allow the lower bound on $L$ used in (2) to be $2 D p + lambda - epsilon.alt$ with $epsilon.alt arrow.b 0$ at fixed $p$. The argument through (6) holds with $u = p R + epsilon.alt$. In (7) and the subsequent estimates the errors $O\(u R + u^2\)$ are now $O\(p R^2 + epsilon.alt\)$. The last negative square still absorbs the $p R^2$ term, since $R lt.eq parallel E parallel + O\(p R + epsilon.alt\)$. Thus $R^2 + sigma = O\(epsilon.alt\)$.

Pass to a subsequence with a fixed base. Let $G$ be the adjacency kernel of the extra edges between distinct classes, with products taken using total mass $v$. Every row in $V_i$ has mass $p + o\(1\)$ in each $V_j$ for $j perp i$, uniformly. For $x in V_i$, $y in V_j$ at such labels define #formula("", $display(h\(x\,y\)=\|\(G^2\)_(x y) - lambda\(1 - G_(x y)\)\|.)$) For every $x$ we have $integral_(V_j) h\(x\,y\)thin d y = o\(1\)$ uniformly. Indeed the signed difference inside the absolute value is at least $- o\(1\)$ by (2) on nonedges, since omitted internal degrees are $o\(1\)$. It is nonnegative on edges. Its integral is $t p^2 - lambda\(1 - p\)+ o\(1\)= o\(1\)$ by the row masses.

For $x\,x'$ in the same class let $Delta$ be the mass where their $G$-rows differ. Pointwise the corresponding rows of $G^2$ differ by at most $Delta$. Integrating over the disagreement set gives $Delta\(lambda - Delta\)lt.eq o\(1\)$. Thus either $Delta = o\(1\)$ or $Delta gt.eq lambda\/2$.

Choose maximal sets of rows separated by $lambda\/2$ in each class, using this mass distance. Their cardinalities are bounded independently of the graph. Here are details. For $x in V_i$ write $G_x = G\(x\,dot.op\)$ and let $P_i$ be restriction to the union of the $V_j$, $j perp i$, extended by zero. Then #formula("", $display(lambda G_x = P_i\(lambda upright(bold(1)) - G G_x\)+ o\(1\))$) in $L^2$, uniformly by boundedness and the integral of $h$. Truncate the symmetric operator $G$ to eigenvalues of absolute value at least $tau$. Its resulting rank is at most $v^2\/tau^2$ by the sum of squared entries in product mass, and the operator norm error is at most $tau$. Thus for each $i$ the rows lie within $tau sqrt(v)\/lambda + o\(1\)$ of a fixed affine space of that dimension. Choose $tau$ so this error is below $sqrt(lambda\/2)\/4$. The rows have norm at most $sqrt(v)$ and pairwise $L^2$ distance at least $sqrt(lambda\/2)$ among the chosen ones. Packing disjoint balls in the affine space proves the bound. It is uniform for $p$ bounded away from zero.

Assign each row to a chosen one within distance $o\(1\)$. Pass to a subsequence with fixed numbers of groups and convergent group masses, including those tending to zero. On every pair of groups over $i perp j$, $G^2$ is uniformly constant up to $o\(1\)$ by row agreement. Take limits of these constants. If the limit is less than $lambda$, every edge of that block is eventually forced by (2). Otherwise, for each row its edge mass in the block tends uniformly to zero by the integral bound for $h$.

Keep only groups of positive limiting mass, with complete joins on the forced blocks and none on the others. On each class the masses sum to one. Each extra join has degree $p$ by the uniform row estimates, and (8) holds by the same integral bound, since the intersections differ from the limiting ones by $o\(1\)$. This proves finite attainment.

For the strict jump suppose all degree caps in the sequence were strictly smaller than $k + m p$ in mass $v$. Choose one representative from each group, giving it the group\'s fixed limiting mass. Even the vertices in groups of limiting mass zero have forced neighbors of total limiting mass $k + m p$, by the block dichotomy and the uniform row estimates. Thus every vertex sees representatives of at least this weight. Integrating over the vertices shows the weighted average of the actual degrees of the representatives is at least $k + m p$, a contradiction.

Finally the zero-one matrix $Y$ of one limiting extra join has $Y w = p upright(bold(1))$, $Y^top z = p upright(bold(1))$ for probability vectors $w\,z$ on its two sides. These linear equations over the rationals, including the sums and allowing $p$ to vary, have a rational solution. The value of $p$ is unique since $z^top Y w' = p$ for any other solution $w'$. Only finitely many matrices occur under the size bound. $square.stroked.tiny$

== Restrictions on a design
<ch-right-restrictions-on-a-design>
Suppose $p = a\/b$ in lowest terms gives equality, with $0 < p < 1$. We may take equally weighted classes of common cardinality $n$. Indeed the conditions of regularity and (8) for a fixed finite support graph become linear equations with rational coefficients in its atom masses. A positive solution can be replaced by a positive rational one and then replicated. Every atom before replication has mass at most $lambda$. For a given vertex choose two of its extra neighbors whose labels with its own form a triangle in $B$, possible since $t > 0$. Their common extra mass is $lambda$ by (8).

Write $n = b h$, so each extra join has degree $a h$. Equation (8) implies $n lambda = t a^2 h\/\(b - a\)$ is integral. Consequently #formula("", $display(frac(b\(b - a\), gcd\(t\,b - a\)) divides n .)$) For $p < 1\/\(t + 1\)$, this excludes every prime-power $n$.

Suppose in a uniform realization some $r gt.eq 1$ extra joins out of one class give a constant total common count for all pairs of distinct vertices within that class. Summing at a vertex gives #formula("", $display(\(n - 1\)divides r a h\(a h - 1\).)$) Since $h$ is coprime to $n - 1$, multiplying after cancellation by $b$ gives $\(n - 1\)divides r a\(b - a\)$. Hence $h lt.eq r a$ and $b - a lt.eq t h lt.eq t r a$, so $p gt.eq 1\/\(t r + 1\)$. In particular for $p < 1\/\(m t + 1\)$ no nonempty subset of the extra joins at any class has this property. The restriction at $r = 1$ excludes ordinary symmetric designs on individual joins.

#pagebreak(weak:true)
#small(tint:ocean)[05 #h(6pt) / #h(6pt) STRIP]
#v(-3pt)
= A range of exact orders and Ramsey numbers
<ch-strip>
Let $M\(n\,t\)$ be the largest order of a simple graph of maximum degree at most $n$ in which every distinct nonadjacent pair has at least $t$ common neighbors, for positive integers $n\,t$. This is the diameter-two condition after deletion of any fewer than $t$ vertices, with the convention of testing all surviving pairs. Write #formula("", $display(T = T_(n med mod med 22)\,#h(2em) D\(n\)=\(100 n - T\)\/22\,)$) using the #link(<ch-integer>)[packing table].

== The degree problem
<ch-strip-the-degree-problem>
#strong[Theorem.] There is an absolute $epsilon.alt > 0$ such that, for all sufficiently large $n$ and #formula("1", $display(\(6\/22 - epsilon.alt\)n lt.eq t lt.eq 6\(n - T\)\/22\,)$) we have $M\(n\,t\)= D\(n\)$. The extremal graphs are exactly the following.

- Replace the vertices of the Higman--Sims graph $A$ by classes with integer sizes $x_i$ satisfying $A x lt.eq n upright(bold(1))$ and $sum x_i = D\(n\)$.
- Join all classes indexed by an edge completely. Add arbitrary edges, including inside classes, subject to maximum degree $n$.

When $22 divides n$ there is a unique graph up to isomorphism, the balanced independent blowup.

#emph[Proof of the upper bound.] It suffices to show that for some $epsilon.alt > 0$ every such graph of order $N gt.eq D\(n\)$ under the lower inequality of (1) contains all the prescribed joins on a partition into 100 nonempty classes. If this fails take a sequence with $n arrow.r oo$ and $t\/n gt.eq 6\/22 - o\(1\)$ witnessing failure. Set $x = n\/N$. We have $x lt.eq 11\/50 + o\(1\)$. Each vertex has a distinct nonneighbor, so repetitions also satisfy the codegree condition. If $x lt.eq 11\/50$ then #formula("", $display(6\/22 - o\(1\)lt.eq t\/n lt.eq K\(x\)\/x =\(q + 1\)\/\(q^2 + 3 q + 1\))$) by #link(<ch-triangles>)[the cubic theorem with triangles] and its #link(<ch-proof-the-result>)[parametrization]. The right side is strictly decreasing for $q gt.eq 2$ and equals $6\/22$ at $2$. Hence $x arrow.r 11\/50$ in all cases, and $t\/N gt.eq 3\/50 - o\(1\)$. The #link(<ch-isolation>)[isolation theorem] gives the required joins, a contradiction. We used the #link("https://aeb.win.tue.nl/drg/graphs/Higman-Sims.html")[uniqueness of the Higman--Sims graph].

The class sizes therefore satisfy $A x lt.eq n upright(bold(1))$ with $x$ now denoting the vector of sizes. The #link(<ch-integer>)[integer theorem] gives $N lt.eq D\(n\)$.

#emph[Construction.] Positive optimal sizes exist by the same theorem. For any optimal sizes the slack $y = n upright(bold(1)) - A x$ has total $T$, so with $B = A + 6 I$, #formula("", $display(x = n / 22 upright(bold(1)) + 1 / 16 (frac(6 T, 22) upright(bold(1)) - B y) .)$) In particular every size is $n\/22 + O\(1\)$. For two distinct nonadjacent labels $i\,j$ let $C = N_A\(i\)inter N_A\(j\)$. For any column of $B$ the sum on $C$ is at most six. This is immediate for a column outside $C$. For one in $C$ use independence of $C$. Thus #formula("", $display(sum_(z in C) x_z gt.eq 6 n\/22 +\(36 T\/22 - 6 T\)\/16 = 6\(n - T\)\/22 .)$) Within a class the forced common count is $n - y_i gt.eq n - T$. Extra edges cannot hurt. When $T = 0$, $y = 0$ forces all classes equal and every degree saturated. $square.stroked.tiny$

For the inverse problem let $mu_t\(N\)$ be the least possible maximum degree on $N$ vertices with this common count. For large $n$, $D\(n - 1\)< N lt.eq D\(n\)$ and #formula("", $display(\(6\/22 - epsilon.alt\)n lt.eq t lt.eq 6\(n - T\)\/22 -\(D\(n\)- N\)\,)$) we have $mu_t\(N\)= n$. Indeed delete $D\(n\)- N$ vertices for the upper bound. The lower bound uses the upper-bound argument at $n - 1$, which used only the lower inequality of (1). The interval of orders is always nonempty since the table gives $D\(n\)- D\(n - 1\)gt.eq 2$.

== Bistars versus stars
<ch-strip-bistars-versus-stars>
Let $B_(a\,b)$ have adjacent centers of degrees $a gt.eq b gt.eq 2$ and $S_s = K_(1\,s)$. Set $n = s - 1$, $h = a + b - 1$, and #formula("", $display(eta = upright(bold(1))_({ a\,s med upright("even")\,med\(s - 2\)^2 < a\(s - b\)}) .)$) There is a constant $epsilon.alt' > 0$ such that for all sufficiently large $n$ and #formula("2", $display(\(94 n + 5 T\)\/22 lt.eq h lt.eq\(94\/22 + epsilon.alt'\)n\,)$) we have the exact formula #formula("3", $display(R\(B_(a\,b)\,S_s\)= max { D\(n\)+ 1\,med a + s - eta } .)$) In particular the balanced value on $94 m + 1$ vertices against $S_(22 m + 1)$ is $100 m + 1$ for all sufficiently large $m$.

#emph[Proof.] Put $t = D\(n\)- h$. The lower endpoint of (2) gives $t lt.eq 6\(n - T\)\/22$. Taking $epsilon.alt' = epsilon.alt\/2$ and $n$ large gives the other inequality of (1), since $T lt.eq 84$. At order $D\(n\)$ the degree problem supplies a graph of maximum degree at most $n$ and codegree at least $D\(n\)- h$ on distinct nonedges. At a larger order $N$, the requirement $N - h$ would be even stronger and is impossible by (1). Therefore the balanced Ramsey number $P\(h + 1\,s\)$ equals $D\(n\)+ 1$ by #link("https://github.com/colinvkim/math/blob/main/graph-theory/bistar-star/paper.pdf#page=4")[the split formula (§3)], which gives (3) for every split.

If $a + s lt.eq D\(n\)$ then the same formula\'s proof identifies all critical colorings. The graph in the star color is precisely one of the extremal graphs above. At $n = 22 m$, $h = 94 m$ this gives uniqueness for every split with $a lt.eq 78 m - 1$. The threshold for how large $m$ must be is existential. $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[06 #h(6pt) / #h(6pt) INTEGER]
#v(-3pt)
= Integer packings of the Higman--Sims graph
<ch-integer>
Index integer vectors by the vertices of the Higman--Sims graph. Use its adjacency matrix $A$, write $B = A + 6 I$ and recall $A B = 16 I + 6 J$. For $0 lt.eq r < 22$ let $T_r$ be as follows.

#figure(
  align(center)[#table(
    columns: 12,
    align: (auto,auto,auto,auto,auto,auto,auto,auto,auto,auto,auto,auto,),
    table.header([$r$], [0], [1], [2], [3], [4], [5], [6], [7], [8], [9], [10],),
    table.hline(),
    [$T_r$], [0], [56], [68], [80], [48], [82], [72], [84], [52], [64], [32],
  )]
  , kind: table
  )

#figure(
  align(center)[#table(
    columns: 12,
    align: (auto,auto,auto,auto,auto,auto,auto,auto,auto,auto,auto,auto,),
    table.header([$r$], [11], [12], [13], [14], [15], [16], [17], [18], [19], [20], [21],),
    table.hline(),
    [$T_r$], [66], [56], [68], [36], [48], [16], [72], [40], [52], [20], [54],
  )]
  , kind: table
  )

#strong[Theorem.] For every integer $n$ with residue $r$ modulo $22$, #formula("1", $display(max { upright(bold(1))^top x : x in bb(Z)^100\,med A x lt.eq n upright(bold(1)) } =\(100 n - T_r\)\/22 .)$) For $n gt.eq 105$ the same maximum has a nonnegative witness, and for $n gt.eq 127$ a strictly positive witness. Both thresholds are sharp. See #link(<ch-strip>)[the Ramsey consequence].

== Constructions and reduction
<ch-integer-constructions-and-reduction>
Write $S = sum x_i$, $y = n upright(bold(1)) - A x gt.eq 0$ and $T = sum y_i = 100 n - 22 S$. Then #formula("2", $display(16 x =\(28 n - 6 S\)upright(bold(1)) - B y\,#h(2em) B y equiv c upright(bold(1)) med\(mod med 16\)\,#h(2em) c =\(T + 8 n\)med mod med 16 .)$) Indeed $28 n - 6 S -\(T + 8 n\)= - 80 n + 16 S$.

The #text(fill: ink)[verifier] constructs the graph, checks its parameters and gives signed witnesses for residues $1\,11\,15\,16\,19\,20\,21$. Two especially simple ones are $x = e_i + e_j$ at $1$ for adjacent $i\,j$ and $x = upright(bold(1)) - B e_i$ at $16$. These have slack $T = 56\,16$ respectively. Add witnesses and subtract a constant one from every coordinate upon crossing $22$. This adds the slacks. The script obtains the full table in this way using the vertices $9\,10\,14$ in that order for successive copies of the generator at 16. At $n = r$ the minimum coordinate is at least $- 5$ for $r lt.eq 16$, and at least $- 1$ for $r gt.eq 17$. Translate by $floor.l n\/22 floor.r upright(bold(1))$ for general $n$.

For sharpness, consider any optimum at $r = 16$, so $T = 16$ by the upper bound below. Take $i$ in the support of $y$. Every neighbor $j$ of $i$ outside that support has $0 <\(B y\)_j lt.eq 16$ and $\(B y\)_j equiv 0 med mod med 16$. Thus it sees the entire support. There are at least $22 - 15 = 7$ such neighbors. Two supported vertices would have at least seven common neighbors, impossible. Hence $y = 16 e_i$. The unique solution for this slack is the translated generator at 16, whose minimum is $- 1$ at $104$ and zero at $126$.

For the upper bound assume a counterexample with $T$ least, allowing all integers $n$. No $N\(i\)$ is contained in the support of $y$, since we could increase $x_i$ by one. Also $y_i lt.eq 15$, since otherwise subtract the witness $upright(bold(1)) - B e_i$ with slack vector $16 e_i$. This reduces the cap by 16 and the slack by 16, and $T_r lt.eq T_(\(r - 16\)med mod med 22) + 16$ throughout the table. By (2), $28 T gt.eq 100 c$. Together with $T equiv 100 r med mod med 22$ and $0 lt.eq T < T_r$, this leaves just the following cases.

#figure(
  align(center)[#table(
    columns: 2,
    align: (right,auto,),
    table.header([$c$], [Possible $T$],),
    table.hline(),
    [0], [8, 24, 40],
    [2], [10, 18, 26, 34, 42, 50, 58],
    [4], [28, 44, 60],
    [6], [30, 46, 62],
    [8], [32],
    [10], [50],
  )]
  , kind: table
  )

== A local design and binary parity
<ch-integer-a-local-design-and-binary-parity>
Every independent triple has exactly two common neighbors. Indeed there are $100 dot.op 77 dot.op 60\/6 = 77000$ such triples. If their common counts are $d$, then $sum d = 100 binom(22, 3)$ and $sum binom(d, 2) = 3850 binom(6, 3)$, forcing zero variance. Thus on any $N\(i\)$ the 77 intersections $N\(i\)inter N\(j\)$ of size six form a Steiner system $S\(3\,6\,22\)$. Each point belongs to 21 blocks and each pair to five.

Let $p = y med mod med 2$, $P = sum p_i$ and $h = B p$. Then $p$ belongs to the binary column space of $A$. Indeed this space contains $upright(bold(1))$. If $A z = 0$ over $bb(F)_2$, choose the zero-one lift of $z$. Then $parallel A z parallel^2$ is divisible by four. Since $A^2 = 16 I - 6 A + 6 J$ and $z^top A z$ is even, $sum z_i$ is even. Thus $upright(bold(1))$ is orthogonal to the kernel.

In particular $p$ meets every block on every $N\(i\)$ evenly, by the triple counts and the even pair counts. Thus $d_i =\(A p\)_i$ cannot be $2\,4\,18\,20$. For a set of two or four points a block through just one exists since $21 > 3 dot.op 5$, and we may take complements. Also $d_i eq.not 22$ by minimality. We have #formula("", $display(h_i equiv P equiv T med\(mod med 4\) .)$) In fact for a column of $A$ its weight and every coordinate after applying $B$ are $2 med mod med 4$. Symmetric differences add both quantities modulo four since pair and triple intersections have even size. Write $y = p + 2 v$, $V = sum v_i$. By (2), $A v equiv V upright(bold(1)) med mod med 2$. Multiplying by $v^top$ gives $V$ even.

If $4 divides T$ and $P > 0$ then $h_i gt.eq 12$ on $p$, and $h_i gt.eq 8$ on its own support of size $U$. Since $sum h_i = 28 P$, we get $U lt.eq 3 P$. The nonprincipal eigenvalues of $B$ are $8\,- 2$. By Cauchy\'s inequality #formula("", $display(U gt.eq frac(\(28 P\)^2, parallel h parallel^2) gt.eq frac(784 P, 64 + 36 P\/5) .)$) Hence $P gt.eq 28$ and $U gt.eq 83$. For $c = 0\,4$ this gives $28 T gt.eq 100 c + 16 U$ by (2) and $B y gt.eq h$, impossible. For $c = 8$ we similarly get $28 T gt.eq 800 + 16 P$, impossible. Thus $p = 0$ when $4 divides T$.

If $T equiv 2 med mod med 4$ then $h_i gt.eq 6$ everywhere. Hence $c = 2$ is impossible by $28 T gt.eq 1800$. For $c = 6\,10$ we give a small integer test. On $p$ the possible $d_i$ are $0\,8\,12\,16$ with counts $a\,b\,e\,f$. Off $p$ they are $6\,10\,14$ with counts $i\,j\,k$. Loop over $P = 2\,6\,dots.h\,T$ and the nonnegative quadruples of sum $P$. Put $H = 8 b + 12 e + 16 f$, $F = 64 b + 144 e + 256 f$. The other counts must satisfy #formula("", $display(i + j + k & = 100 - P\,\
6 i + 10 j + 14 k & = 22 P - H\,\
36 i + 100 j + 196 k & = 16 P + 6 P^2 - 6 H - F\,\
20 i + 120 j + 364 k + 56 b + 220 e + 560 f & = 2 binom(P, 3) -\(P - 2\)H + F - H\,\
16\(k + b + e + f + j upright(bold(1))_({ c = 6 })\)+ 100 c & lt.eq 28 T .)$) Use the first three equations to solve for $i\,j\,k$. The third counts $parallel A p parallel^2$. The fourth counts independent triples in $p$ twice, subtracting triples containing an edge and adding back the paths on three vertices. The final inequality counts positions where $h_i > c$.

#text(fill: ink)[Running the test] leaves nothing at $T = 30\,50$. At $T = 46\,62$ we get $P = 30$ with $A p = 6 upright(bold(1)) + 2 p$, plus at $62$ one case $P = 34$, $a = 1$.

For the last case take the isolated vertex $i$ in $p$. Write $p = A upright(bold(1))_X$ modulo two and put $U = X\\N\(i\)$. Write $e\(U\)$ for the number of edges inside $U$. For $j in N\(i\)$ the counts $f_j =\|N\(j\)inter U\|$ are even by independence of $N\(i\)$. Each member of $U$ sees six or 22 vertices of $N\(i\)$, and each nonadjacent pair in $U$ has two or six common neighbors there, according as $i$ is outside or inside the pair. Thus for $d =\|U\|$, #formula("", $display(0 equiv sum_(j in N\(i\)) f_j\(f_j - 2\)equiv - 6 d + 4 (binom(d, 2) - e \( U \)) equiv 2 d^2 - 4 e\(U\)med\(mod med 8\) .)$) Hence $d$ and $e\(U\)$ are even. Since $\|X inter N\(i\)\|$ is odd and the crossing edge count to $U$ is even, $s =\|X\|$ is odd and $e\(X\)$ is even. Counting the positions hit oddly by the $s$ columns of $A$, modulo eight, gives #formula("", $display(P equiv 22 s - 12 (binom(s, 2) - e \( X \)) equiv 6 med\(mod med 8\) .)$) Here triple overlaps are even and intersections of four or more columns have coefficient divisible by eight in the parity expansion. This contradicts $P = 34$.

== The second parity condition
<ch-integer-the-second-parity-condition>
It remains to exclude $P = 0$ for $c = 0\,4\,8$, and $P = 30$ for $T = 46\,62$. Use $v =\(y - p\)\/2$, so $0 lt.eq v_i lt.eq 7$. Define #formula("", $display(\(b\,k\)= cases(delim: "{", \(8\,c\/2\) & P = 0\,, \(4\,0\) & P = 30\,) #h(2em) w =\(A v - 2 v - k upright(bold(1))\)\/b\,quad q =\(2 V - 10 k\)\/b .)$) Here $q$ is a local variable. By (2), $w$ is integral. For $P = 30$, use $B p = 6 upright(bold(1)) + 8 p$ to get $w equiv p med mod med 2$. Put $M = sum w_i^2$. The following identities will suffice. #formula("3", $display(sum w_i & = 10 q\, & A w & = 3 q upright(bold(1)) - 8 w\,\
A\(w^2\) & = 2 w^2 - 2 q w +\(M + q^2\)upright(bold(1))\/5\, & sum v_i w_i & =\(q V - b\(M - q^2\)\)\/10\,\
0 & lt.eq b w_i + k + 2 v_i lt.eq V - v_i . &  &)$) Here $w^2$ is a coordinatewise square. The identities in the first line follow from $A^2 = 16 I - 6 A + 6 J$. Taking the inner product of $b w$ with $w$ gives the formula for $sum v_i w_i$. The inequalities bound $\(A v\)_i$.

For the remaining identity let $t = w -\(q\/10\)upright(bold(1))$ in the $- 8$ eigenspace. For #strong[every] vector $t$ in this space, #formula("4", $display(A\(t^2\)= 2 t^2 + parallel t parallel^2 upright(bold(1))\/5 .)$) Indeed the orthogonal projector is $Q =\(2 I - A + J\/5\)\/10$. Its entrywise square is $\(48 I + 6 A\)\/1000 + J\/2500$ and annihilates the space. Thus for every $z$ there, $parallel sum_i z_i\(Q e_i\)times.o\(Q e_i\)parallel^2 = 0$. Taking the inner product with $t times.o t$ shows $t^2$ orthogonal to that space. On the orthogonal complement $A = 2 I + J\/5$. This proves (4) and the square identity in (3).

When $P = 0$, $q$ is odd in every case left. Every neighborhood contains $7\,11$ or $15$ odd values of $w$. Indeed for nonadjacent distinct $i\,j$, #formula("", $display(sum_(z in N\(i\)inter N\(j\)) w_z = q - 2\(w_i + w_j\).)$) Polarize (4) at $t = w -\(q\/10\)upright(bold(1))$ and $A e_i - 2 e_i - upright(bold(1))\/5$, then evaluate at $j$ to obtain this. Thus in the Steiner system on $N\(i\)$ every block contains $1\,3$ or $5$ odd values. If $m$ entries are odd in $N\(i\)$ and $u$ counts them in a block, then #formula("", $display(0 = sum_(upright("blocks"))\(u - 1\)\(u - 3\)\(u - 5\)= 6 binom(m, 3) - 60 binom(m, 2) + 315 m - 1155 =\(m - 7\)\(m - 11\)\(m - 15\).)$) Consequently at least $32$ entries are odd globally by summing over neighborhoods. Also $\(M + q^2\)\/5 equiv 3 med mod med 4$ by (3) since $2 w_i\(w_i - q\)$ is divisible by four.

== The cases with zero parity vector
<ch-integer-the-cases-with-zero-parity-vector>
For $T = 8\,28\,32$ the value of $q$ is $1\,1\,- 1$, respectively. Since at least 32 entries are odd, the total absolute value of the negative entries is at least $\(32 - 10 q\)\/2$. At a negative entry, $v_i gt.eq\(4 - k\/2\)\|w_i\|$. This already exceeds the available mass $V = T\/2$ after summation.

For $T = 24\,44$ we have $q = 3$, $M gt.eq 32$, $M equiv 6 med mod med 20$, hence $M gt.eq 46$. At $T = 24$ we have $w_i gt.eq - 1$, contradicting $sum v_i w_i lt.eq - 26$. At $T = 44$ a value $- 2$ must occur since $w_i gt.eq - 2$ and $sum v_i w_i lt.eq - 23$. Such an entry has $v_i = 7$ and $\(A v\)_i = 0$. Hence all its neighbors have $v_j = 0$ and $\(A v\)_j gt.eq 7$, so $w_j gt.eq 1$. Their sum is 25. At least 19 of them are ones, contradicting the odd count.

For $T = 40\,60$ we have $q = 5$, $M equiv 10 med mod med 20$ and $M gt.eq sum w_i = 50$. At equality every entry is zero or one, whereas $sum v_i w_i < 0$. If $w_i gt.eq - 1$ everywhere then (3) gives $M lt.eq 62$ at $T = 40$ and $M lt.eq 81$ at $T = 60$. This eliminates $T = 40$, where values below $- 1$ are impossible.

At $T = 60$ we have $- 2 lt.eq w_i lt.eq 3$. If $- 2$ occurs its neighbors again have $w_j gt.eq 1$, with sum 31. If $r\,s$ count twos and threes there, $r + 2 s = 9$ and the odd count $22 - r = 13 + 2 s$ forces $s = 1$, $r = 7$. Thus the square sum is 51, giving $M = 90$. The three sees $v$-mass at least 26, hence all $- 2$ entries since each uses seven units of $v$. Its neighbors have sum $- 9$ and square sum 11, forcing exactly one $- 2$, seven $- 1$ and the rest zero. The $- 2$ uses seven units of $v$. To reach $sum v_i w_i = - 37$ all remaining 23 units must be on $- 1$ entries. Each such entry consumes at least three units. Hence the seven in this neighborhood are all of them. The support of $v$ is therefore independent, so (3) gives exactly three units on each $- 1$, contradicting the total.

This leaves $M = 70$ with no $- 2$. A three is impossible by the neighborhood sum and square sum $\(- 9\,7\)$. For $L = { i : w_i = - 1 }$ and $H = { i : w_i = 2 }$ we have $\|L\|+\|H\|=\(M - 50\)\/2 = 10$. By (3), at values $- 1\,0\,1\,2$ the counts of neighbors in $L union H$ are $4\,2\,2\,4$ respectively. At $- 1$ the odd count is $15 + 4 j$ if $j$ neighbors are in $L$, forcing $j = 0$. At zero it is $11 + 4 j$, giving $j lt.eq 1$. Every member of $L$ thus sees four in $H$, giving $\|L\|lt.eq 5$. Let $a\,b'\,e\,f$ be the sums of $v$ on the four levels in increasing order. Since $sum v_i w_i = - 21$, $a = 21 + e + 2 f$ and $b' = 9 - 2 e - 3 f$. But #formula("", $display(2 a - 30 lt.eq sum_(i in L)\(A v\)_i lt.eq b' + 2 e + 4 f = 9 + f\,)$) a contradiction.

== The cases with thirty odd entries
<ch-integer-the-cases-with-thirty-odd-entries>
Here $A p = 6 upright(bold(1)) + 2 p$ implies $sum_(w_i med upright("odd")) w_i = 3 q$ by taking the inner product with $w$ in (3). Consequently #formula("", $display(M gt.eq 30 + 14 q\,#h(2em) M equiv 30 + 14 q med\(mod med 8\) .)$) Indeed odd squares are at least one and congruent to one, and for even $h$, $h^2 - 2 h$ is a nonnegative multiple of eight. At $T = 46$ we have $q = 4$, $V = 8$, $M gt.eq 86$, forcing $sum v_i w_i < - 24$ though $w_i gt.eq - 3$.

At $T = 62$ we have $q = 8$, $V = 16$, $- 3 lt.eq w_i lt.eq 4$. Since $M + 64$ is divisible by five and $sum v_i w_i gt.eq - 48$, we get $M = 166\,206$, with $sum v_i w_i = - 28\,- 44$ respectively. Let $a\,b'\,d$ count $- 3\,3\,- 2$. The count of $- 1$ is $3 - 2 a + b'$ by the odd sum. Necessarily $a gt.eq 1$, since otherwise at least three $- 1$ entries consume at least six units of $v$, giving $sum v_i w_i gt.eq - 26$.

Some four occurs. Otherwise a $- 3$ has neighbors of sum 48, eight odd and fourteen even by $A p = 6 upright(bold(1)) + 2 p$. To reach 48 with even entries at most two requires at least six threes. But then the negative entries require $6 a + 2\(3 - 2 a + b'\)> 16$ units of $v$. A four sees at least 16 units, so the entire support of $v$ lies in an independent neighborhood. Thus $v_i = - 2 w_i$ at negative entries and zero elsewhere. Hence #formula("", $display(a + b' + 2 d = 5\,#h(2em) sum v_i w_i = - 16 - 12 a - 4 d\,#h(2em) a + b' + d +\#{ i : w_i = 4 } =\(M - 142\)\/8 .)$) The first and last are incompatible at $M = 166$. At $M = 206$, $3 a + d = 7$ forces $a = 2\,d = 1\,b' = 1$ and no $- 1$. Then $v\/2$ is odd at just two positions, whereas $A\(v\/2\)= 2 w + v$ is even everywhere. Distinct vertices cannot have identical neighborhoods. This excludes the last case and proves (1). $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[07 #h(6pt) / #h(6pt) ROUNDING]
#v(-3pt)
= Arithmetic improvement of the cubic in the regular triangle-free case
<ch-rounding>
#link("https://arxiv.org/pdf/2006.01937#page=33")[Razborov, p. 33] asks about improving the Krein bound at small densities, with particular interest in the first three rows below. The fourth density corresponds to the hypothetical Moore graph of degree 57. Write $a\(d\)$ for the supremum of the minimum nonedge codegree over triangle-free regular graphs of degree density $d$. We allow arbitrary positive vertex masses of sum one.

== Explicit upper bounds
<ch-rounding-explicit-upper-bounds>
#strong[Corollary.] In every row $a\(d\)$ is strictly less than the displayed upper bound, which in turn is strictly less than $K\(d\)$ in #link(<ch-proof>)[the cubic theorem]. All decimals in the first three columns are exact.

#figure(
  align(center)[#table(
    columns: 4,
    align: (right,right,right,right,),
    table.header([$d$], [Upper bound], [Test value of $r$], [$floor.l c\/lambda floor.r$],),
    table.hline(),
    [$16\/77$], [$0.0530545$], [$0.016498$], [7],
    [$5\/28$], [$0.0382478$], [$0.009784$], [11],
    [$7\/50$], [$0.0226585$], [$0.004229$], [23],
    [$57\/3250$], [$0.0003130868819347$], [$0.000005688761$], [2973],
  )]
  , kind: table
  )

The exact values $4\/77$, $1\/28$, $1\/50$ proposed in the first three cases remain below these bounds. The fourth inequality is compatible with codegree $1\/3250$. It gives no nonexistence result for that graph.

== The rounding inequality
<ch-rounding-the-rounding-inequality>
Fix a positive lower bound $c < d$ on nonedge codegrees with $W = d^2 -\(1 - d\)c > 0$. Write $h = d - c$ and #formula("", $display(lambda = W\/h\,#h(2em) t = c - lambda floor.l c\/lambda floor.r .)$) Use the notation $a\,b\,U\,L\,g\,S$ from #link(<ch-proof-a-cubic-moment-inequality>)[the moment bound]. Here $a$ without an argument is a scalar in that estimate. Assume $d gt.eq 2 r$, $U + 2 a - g gt.eq 0$ and $lambda < 1 - d$.

#strong[Lemma.] A triangle-free regular graph at these parameters requires #formula("1", $display(S med gt.eq med h c\(U + 2 a - g\)frac(\(1 - d - lambda\)t\(lambda - t\), d^2 + t h) .)$)

#emph[Proof.] Merge twin classes, adding their masses. This preserves degrees and the nonedge condition including repetitions. Write $w_i$ for the new masses. Now any two distinct nonadjacent vertices $x\,y$ have #formula("", $display(c lt.eq k_(x y) lt.eq d - c .)$) Indeed, take $z in N\(y\)\\N\(x\)$, possible by regularity and distinct neighborhoods. The common neighbors of $x\,z$ are disjoint from $N\(y\)$ by triangle-freeness.

The kernel $B$ is zero on edges, $h$ on the diagonal and $k - c$ on distinct nonedges. Its row sums are $W$, so every $w_i$ is at most $lambda$. Write #formula("", $display(X = sum_i w_i\(lambda - w_i\)= lambda - sum_i w_i^2 .)$) The total integral of $B$ on distinct nonedges is exactly $W - h sum_i w_i^2 = h X$. On those pairs $d - k gt.eq c$. Thus (7) in #link(<ch-proof>)[the proof] gives $S gt.eq h c\(U + 2 a - g\)X$.

For a pair $x\,y$ let $R_(x y)$ be the sum of $w_i\(lambda - w_i\)$ over their common neighbors. Its average over two independent samples is $d^2 X$ by regularity. For any subset of mass $u$, the analogous sum is at least $u'\(lambda - u'\)$ with $u' = u med mod med lambda$. Indeed, pushing mass between any two entries strictly between zero and $lambda$ until one reaches a boundary can only increase the sum of squares when pushing toward the larger entry. For $u gt.eq c$ this gives #formula("2", $display(u'\(lambda - u'\)gt.eq t\(lambda - t\)- t\(u - c\).)$) The right side is nonpositive after the next multiple of $lambda$, and up to that multiple the difference equals $\(u - c\)\(lambda - t -\(u - c\)\)$. This includes $t = 0$.

Apply (2) with $u = k_(x y)$ on distinct nonedges. Their mass is $1 - d - lambda + X$ and the integral of $u - c$ there is $h X$. Ignoring the other pairs and dropping $X t\(lambda - t\)gt.eq 0$ gives #formula("", $display(d^2 X gt.eq\(1 - d - lambda\)t\(lambda - t\)- t h X .)$) This proves (1). $square.stroked.tiny$

== Exact substitution
<ch-rounding-exact-substitution>
For each row use its $r$ and put #formula("", $display(c = frac(d^2 - r^2, 1 - d + r) .)$) This gives $r\(c + r\)= W$, so all entries in (1) are rational. The hypotheses hold, but $S$ minus the right side of (1) is less than $- 2 dot.op 10^(- 9)$, $- 6 dot.op 10^(- 10)$, $- 10^(- 10)$ and $- 10^(- 19)$ respectively. Hence no graph has floor at least $c$. This implies $a\(d\)lt.eq c$. In each case $c$ is strictly less than the displayed upper bound, and substitution of that upper bound into the cubic gives a positive value in $\[d^2\,d^2\/\(1 - d\)\]$. This proves the corollary. #text(fill: ink)[The exact check] uses rational arithmetic.

The premise is the one-sided lower bound $k gt.eq c$. No monotonicity in a fractional part is used. In particular a single violating test excludes every higher floor.

== Rounding the multiplicity of a negative eigenvalue
<ch-rounding-rounding-the-multiplicity-of-a-negative-eigenvalue>
The following estimate uses no partition into twins. In the notation of #link(<ch-proof>)[the proof], suppose $A$ is regular of degree $d$, triangle-free, $d gt.eq 2 r$ and $W > 0$. Set #formula("", $display(M = ell\(ell + r\)\,#h(2em) m = U\/M\,#h(2em) alpha = m - floor.l m floor.r\,#h(2em) Y = integral B\(d - k\).)$) In the integral the multiplication is entrywise. Thus (7) gives $S gt.eq\(U + 2 a - g\)Y$.

#strong[Lemma.] For every $0 < s < 1$, #formula("3", $display(Y gt.eq M ell^2 min {alpha \( 1 - s \) \, med \( 1 - alpha \) frac(s^2\(r + ell s\), \(ell + r\)\(1 + s\)+ ell s^2)} .)$)

#emph[Proof.] Use the eigenvalues $z$ of $A$ on the orthogonal complement of the constant functions, counted with multiplicity. Since $B$ is nonnegative with row sums $W$, $z^2 + c z lt.eq W$, hence $- ell lt.eq z lt.eq r$. Define #formula("", $display(p\(z\)= frac(z^2\(r - z\), ell M) .)$) The operator $P$ of (3) in #link(<ch-proof>)[the proof] vanishes on constants and has eigenvalues $M p\(z\)$ on their complement. Its diagonal is constant $U$ by (5), since $k_(x x) = d$ and $D\(x\,x\)= 0$. Indeed $B\(x\,y\)= 0$ on edges in a triangle-free graph. Thus #formula("4", $display(sum_z p\(z\)= m\,#h(2em) Y = sum_z z^2\(r - z\)\(ell + z\)= M ell sum_z p\(z\)\(ell + z\).)$) For the second identity use $Y = "tr"\(A^2\(W I - B\)\)$, since $"tr" A^2 = d$ and $"tr"\(A^2 B\)= integral k B$. The constant mode contributes zero.

Count eigenvalues $z < - s ell$. If there are at most $floor.l m floor.r$, all others contribute at least $alpha$ to $sum p$, since $p\(- x ell\)= x^2\(r + ell x\)\/\(ell + r\)lt.eq 1$ for $0 lt.eq x lt.eq 1$. The first term of the minimum follows by (4). Otherwise the counted eigenvalues contribute at least $1 - alpha$ to $sum\(1 - p\)$ over those eigenvalues, because all $p gt.eq 0$. For $z = - x ell$, $s lt.eq x < 1$, #formula("", $display(frac(p\(z\)\(1 - x\), 1 - p\(z\)) = frac(x^2\(r + ell x\), \(ell + r\)\(1 + x\)+ ell x^2) .)$) The right side is increasing, as seen after dividing by $x^2$. At $x = 1$ the corresponding undivided inequality holds as $0 gt.eq 0$. This proves the other term in (3). $square.stroked.tiny$

== Stronger explicit bounds
<ch-rounding-stronger-explicit-bounds>
With $r\,s$ as shown, define $c =\(d^2 - r^2\)\/\(1 - d + r\)$ for each row.

#figure(
  align(center)[#table(
    columns: 5,
    align: (right,right,right,right,right,),
    table.header([$d$], [Strict upper bound for $a\(d\)$], [$r$], [$s$], [$floor.l m floor.r$],),
    table.hline(),
    [$16\/77$], [$0.0530535$], [$0.016507$], [$0.374$], [28],
    [$5\/28$], [$0.0382456$], [$0.009816$], [$0.696$], [53],
    [$7\/50$], [$0.02265812$], [$0.004239$], [$0.770$], [144],
    [$57\/3250$], [$0.00031308688191$], [$0.00000568884$], [$0.490$], [166593],
  )]
  , kind: table
  )

Each test has $d gt.eq 2 r$ and $U + 2 a - g > 0$. Subtracting the right side of (3) multiplied by $U + 2 a - g$ from $S$ gives less than $- 2 dot.op 10^(- 9)\,- 5 dot.op 10^(- 10)\,- 10^(- 10)$ and $- 3 dot.op 10^(- 18)$ respectively. Thus even the smaller floor $c$ is impossible. As in the first table the #text(fill: ink)[check] is entirely rational.

For the exact cubic parameters (1) of #link(<ch-proof>)[the proof], $m = d v$. Applied with these fixed constants the rank estimate gives a strict obstruction at nonintegral $d v$ whenever $U + 2 a - g > 0$. At integral $d v$ the twin estimate can still detect a nonintegral $c v$.

#pagebreak(weak:true)
#small(tint:ocean)[08 #h(6pt) / #h(6pt) COPIES]
#v(-3pt)
= A sharp component bound from adjacent neighborhood unions
<ch-copies>
Use closed neighborhoods $B_x$ in a finite graph with positive vertex masses. Let $b > 0$ be a lower bound on their masses and $h gt.eq b$ an upper bound on $\|B_x union B_y\|$ for each edge $x y$. The same union is obtained with open neighborhoods at an edge. Singleton components require separate treatment if a single atom can have mass above $h$. In the theorem below require $\|B_x\|lt.eq h$ also for isolated vertices.

#strong[Theorem.] If $h\/b lt.eq 47\/39$ then every component has mass at most $50 b\/39$. Equality requires $h\/b = 47\/39$ and the component is a balanced clique blowup of the complement of the Higman--Sims graph. Conversely such components work.

More generally for $1 < h\/b lt.eq 47\/39$ define $q gt.eq 2$ by #formula("", $display(h / b = frac(q^3 + 6 q^2 + 8 q - 1, q^3 + 5 q^2 + 6 q - 1) .)$) Then each component has mass at most #formula("1", $display(frac(b, 1 - d\(q\))\,#h(2em) d\(q\)= frac(q^2 + 3 q + 1, q\(q + 3\)^2) .)$) Equality is possible exactly for the parameters of an existing Krein graph in #link(<ch-proof>)[the cubic theorem], using its complement and equal clique masses. When $h = b$ the components are cliques of mass $b$.

The key to this result is that a bound at degree $11\/50$ alone would not exclude #strong[larger] components. In a component of mass $v$ the complementary graph has degree cap $1 - b\/v$ and common floor $1 - h\/v$, both increasing with $v$. We need an inequality on this entire line.

== An affine bound above the Higman--Sims degree
<ch-copies-an-affine-bound-above-the-higmansims-degree>
Write $F\(d\)$ for the supremum of the nonedge common floor in unit mass at cap $d$, including repeats. We claim #formula("2", $display(F\(d\)< 1 - 47 / 39\(1 - d\)#h(2em)\(11\/50 < d < 1\/2\).)$) In fact take $c =\(47 d - 8\)\/39$ and $W = d^2 -\(1 - d\)c$. For $d gt.eq 13\/50$, the #link("https://github.com/colinvkim/math/blob/main/graph-theory/bistar-star/paper.pdf#page=6")[two-walk inequality with an edge term (§5)] gives $F\(d\)lt.eq 2 d^2\/\(1 + d\)< c$, since $d > 8\/31$ and $d < 1$. This uses the lower bound $2 c' - d$ on edge codegrees when the nonedge floor is $c'$, by a common nonneighbor. For $d in\(11\/50\,13\/50\]$ it suffices to consider $W gt.eq 0$ by the elementary two-walk bound $F\(d\)lt.eq d^2\/\(1 - d\)$. On this interval $W$ is strictly decreasing through zero.

Use the notation of #link(<ch-proof-a-cubic-moment-inequality>)[the cubic proof] and #link(<ch-triangles>)[its triangle estimate] with this $d\,c$. Here $b$ in the moment expressions refers to $d^2 + r\(1 - d\)$. The equations $r\(c + r\)= W\,med r gt.eq 0$ have the parametrization #formula("", $display(Delta = frac(39 t - 181, 10\(39 t^2 - 47 t - 86\))\,#h(2em) d = 11 / 50 + Delta\,#h(2em) r = 1 / 50 - t Delta .)$) On $181\/39 lt.eq t lt.eq 27\/5$, $d$ increases and $r$ decreases, with $r\(5\)> 0 > r\(27\/5\)$. Thus the interval reaches beyond the root of $W$. Use only the part through $r = 0$.

On $181\/39 lt.eq t lt.eq 5$ the signs needed for (9) and (19) of the triangle estimate persist. We have $S = 0$ at $d = 11\/50$ and $- S\/Delta > 0$ after cancellation on the whole interval. Consequently for $d > 11\/50$, #formula("", $display(0 lt.eq integral P^3 lt.eq S - H eta < 0 .)$) Here $eta$ measures the mean degree deficit. All sign conditions used are strict for each such $d$, so the same contradiction holds when $c$ is reduced sufficiently little.

For $t gt.eq 5$ we need only the basic #link(<ch-proof-a-cubic-moment-inequality>)[convexity calculation preceding (7)]. The two endpoint estimates give a penalty at most $max\(0\,- J_0\)$ in the coefficient of $k$ on edges, where $J_0 = L - 3 b^2 - g d$, since $d L > U^3 + b^3$. As $integral_(upright("edge")) k lt.eq W$ we obtain #formula("", $display(0 lt.eq integral P^3 lt.eq S + max\(0\,- J_0\)W < 0 .)$) The last inequality uses $- S > 0$ and $- S + J_0 W > 0$. Again this rules out a sequence approaching the proposed value. At $W = 0$ apply the inequality to floors approaching $c$ from below, so the working root is positive. This proves (2).

=== Polynomial checks
<ch-copies-polynomial-checks>
#text(fill: ink)[check\_support.py] verifies these strict signs on each of $\[181\/39\,5\]$ and $\[5\,27\/5\]$, using the #link(<ch-triangles-exact-scalar-checks>)[positive-coefficient test] on the numerator and denominator with a common sign choice. The twelve common positive quantities are #formula("", $display(d'\,med - r'\,med d - 2 r\,med d - c\,med ell\,med a\,med b\,med 2 d\(d - r\)- c -\(d - r\)E\,med L - g d\,med G\,med H\,med d L - U^3 - b^3 .)$) It tests $- S\/Delta$ on the first interval and $- S\,- S + J_0 W$ on the second. On the first it also tests the eleven scalar conditions of the triangle estimate and both parts of (19) on all five strips. Multiply the inequalities by the positive denominator of $x\(k\)$ before extracting coefficients in $k$, using respectively $1\,k\,k\,k\,d - r$. The coefficient counts are $3\,4\,4\,4\,3$ and $2\,3\,3\,2\,2$.

== Bounding each component
<ch-copies-bounding-each-component>
Let $v$ be the mass of one component and take $x$ in it, with $alpha =\|B_x\|$. A step on a path loses at most $h - b$ mass in the closed neighborhood. Two endpoints of a path of length three therefore have closed intersection of mass at least $4 b - 3 h > 0$. This precludes distance three and gives component diameter at most two.

Every vertex in the component outside $B_x$ has at least $alpha - 2\(h - b\)$ neighbors in $B_x$. Every vertex of $B_x$ has at most $h - alpha$ neighbors outside. Double counting gives #formula("3", $display(v lt.eq frac(alpha\(2 b - h\), alpha + 2 b - 2 h) lt.eq frac(b\(2 b - h\), 3 b - 2 h) lt.eq 31 / 23 b .)$) Thus $d = 1 - b\/v < 1\/2$. In the complement on this component, scaling to unit mass, degrees are at most $d$ and nonedges including repeats have common mass at least $1 - h\/v$. If $d > 11\/50$, this contradicts (2). Hence $v lt.eq 50 b\/39$, and equality forces the #link(<ch-triangles>)[Higman--Sims equality case]. In the complementary construction, each closed neighborhood has 78 classes and each adjacent union has at most 94 classes out of 100.

For $0 < d lt.eq 11\/50$ apply the cubic bound. It gives #formula("", $display(h / b gt.eq frac(1 - K\(d\), 1 - d) .)$) In the cubic parameter this last quotient is the displayed rational function defining $q$, with derivative $-\(q^4 + 4 q^3 + 4 q^2 + 2 q + 2\)\/\(q^3 + 5 q^2 + 6 q - 1\)^2$. Since $d\(q\)$ decreases, this proves (1) including uniqueness of its parameter. The equality classification follows from the cubic theorem. At $d = 0$ the bound is immediate. If $h = b$, every edge has identical closed neighborhoods at its ends, so the graph is a union of cliques of the asserted mass. $square.stroked.tiny$

== Three jumps from one graph
<ch-copies-three-jumps-from-one-graph>
For $j = 1\,2\,3$ put #formula("", $display(V = 100 j\,#h(2em) K = 100 j - 78\,#h(2em) C = 100 j - 94 .)$) Give a graph positive vertex masses totaling $V$. A #strong[join] of $j$ graphs takes their disjoint union and adds all edges between different graphs.

#strong[Theorem.] For sufficiently small absolute $epsilon.alt > 0$, if maximum degree is at most $K + epsilon.alt$ and the nonedge common floor including repeats is at least $C - epsilon.alt$, there is a partition into $j$ groups with complete joins across groups. Within each group all joins of a Higman--Sims blowup are present. At degree cap $K$ each of the $100 j$ classes has mass one and there are no further edges. In particular #formula("", $display(F\(\(K\/V\)-\)< F\(K\/V\)= C\/V .)$)

Suppose the structural claim fails for some sequence $epsilon.alt arrow.b 0$. In the complement the closed degrees are at least $78 - epsilon.alt$ and every adjacent union at most $94 + epsilon.alt$. The same upper bound holds on each closed degree by the repeat condition. Each component thus has mass at least $78 - epsilon.alt$ and there are at most $j$, since $78\(j + 1\)> 100 j$. On the other hand each has mass at most $100 + o\(1\)$. Indeed (3) holds for the slightly relaxed parameters, since it only needs $4 b > 3 h$ up to its last numerical bound. This puts any larger limiting mass $v > 100$ below 106. The internal graph in the original color would have limiting cap $d = 1 - 78\/v$ and floor at least $1 - 94\/v$. This contradicts (2), by #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=47")[right continuity (§17)], or by the strict margins in its proof.

There are therefore exactly $j$ components, all of mass $100 + o\(1\)$. In each the original graph has normalized degree cap $11\/50 + o\(1\)$ and floor at least $3\/50 - o\(1\)$. #link(<ch-isolation>)[Isolation] supplies all required joins, contradicting failure. Now sum the mandatory neighbor masses over the $V$ labels. Every label contributes $K$ times its own mass, so the cap $K$ forces equality everywhere. The group mass $v_i$ has $78 v_i gt.eq 100 dot.op 78$ by summing mandatory degree constraints in that group, hence $v_i = 100$. The class vector solves $A x = 22 upright(bold(1))$ with $A$ the nonsingular Higman--Sims adjacency matrix. All masses are one. Conversely this graph has cap $K$ and floor $C$, attained across distinct nonadjacent labels in one group. This proves the jump and the theorem.

=== Right expansions
<ch-copies-right-expansions>
For the same parameters and sufficiently small $p > 0$, #formula("", $display(V F\(\(K + 77 p\)\/V\) & lt.eq C + 32 p + 60 p^2\/\(1 - p\)\,\
V F\(\(K + 77 p\)\/V\) & = C + 32 p + 60\(p^2 + p^3\)+ O\(p^(3 + 19\/40)\).)$) Equal groups with #link(<ch-right>)[the same inner construction] give the lower bound. For the upper bound consider a graph above the proposed upper value. The partition just proved gives group masses $100 + O\(p\)$ by summing mandatory degree bounds. Choose a largest group of mass $100 + x$, $x gt.eq 0$. Its internal cap after scaling to mass 100 is $22 + 77 p'$ where #formula("", $display(p' = frac(7700 p + 78 x, 77\(100 + x\)) .)$) Put $U\(z\)= 32 z + 60 z^2\/\(1 - z\)$. By the #link(<ch-right>)[single-group upper bound] the overall floor is at most #formula("", $display(V -\(100 + x\)\(94 - U\(p'\)\)\/100 .)$) This decreases with $x$ near $\(p\,x\)=\(0\,0\)$ since $94 - 32 dot.op 78\/77 > 0$. Taking $x = 0$ gives the contradiction. In particular an equality example at small $p$ must have all groups of mass 100 with each group attaining the single-group upper bound.

#pagebreak(weak:true)
#small(tint:ocean)[09 #h(6pt) / #h(6pt) FOLD]
#v(-3pt)
= Reducing every large degree cap to smaller ones
<ch-fold>
Use the weighted supremum $F$ with repeats and its left limit as in #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=47")[the jump theorem (§17)]. For $r gt.eq 1$ put #formula("", $display(H\(r\)= r #scale(x: 120%, y: 120%)[$\($] 1 - F\(1 - 1\/r\)#scale(x: 120%, y: 120%)[$\)$] .)$) Set $H_(-)\(r\)= r\(1 - F\(\(1 - 1\/r\)-\)\)$ for $r > 1$. The normalization makes the minimum closed degree in the complement equal to at least one. $H$ measures the least possible maximum closed union in this normalization. An isolated vertex contributes its own mass.

== An exact formula
<ch-fold-an-exact-formula>
#strong[Theorem.] For each $r gt.eq 2$ set $j = floor.l r floor.r$. Then #formula("1", $display(H\(r\)= min {max_(1 lt.eq i lt.eq j) H \( r_i \) : sum_i r_i = r \, quad 1 lt.eq r_i < 2} .)$) For $r > 2$ put $j = ceil.l r ceil.r - 1$ instead. Then #formula("2", $display(H_(-)\(r\)= min {max { H_(-) \( r_1 \) \, H \( r_2 \) \, dots.h \, H \( r_j \) } : sum_i r_i = r \, quad 1 < r_1 < 2 \, quad 1 lt.eq r_i < 2} .)$) Both minima concern numbers, without assuming that the original suprema have finite extremizers. All arguments on the right correspond to caps strictly below $1\/2$.

#emph[Proof.] Taking disjoint unions in the complement gives the upper bound in (1) for every partition. In particular, put $t = 1 - j\/r$ and take $j$ equal components. The random graph bound $F\(t\)gt.eq t^2$ gives #formula("3", $display(H\(r\)lt.eq 1 + t .)$) Indeed for $t > 0$ take independent edges with probability slightly less than $t$ and let the order grow. The degree and common counts on all pairs concentrate by the binomial bound and a union bound. For $t = 0$ take no edges in the original color.

Take a sequence approaching $H\(r\)$, using total mass $r$ and closed degrees at least one in the complement. There are at most $j$ components. Since $t < 1\/\(j + 1\)lt.eq 1\/3$, #link(<ch-copies-bounding-each-component>)[the component count] through the middle inequality of (3) there gives for each limiting component mass $m$ #formula("", $display(1 lt.eq m lt.eq frac(1 - t, 1 - 2 t) < 2 .)$) There must be $j$ components along the sequence eventually. Indeed $\(j - 1\)\(1 - t\)\/\(1 - 2 t\)< r$ is equivalent to $\(j - 1\)t^2 < 1 - 2 t$, which holds even at $t = 1\/\(j + 1\)$. Use a subsequence with converging masses. The function $H$ is lower semicontinuous by monotonicity and right continuity of $F$. Each limiting mass $r_i$ thus costs at least $H\(r_i\)$ in the limit. This proves existence and equality in (1).

For (2) approach $r$ from below. The weak expression tends to $H_(-)\(r\)$ and has $j$ components near the limit. Pass to a convergent subsequence of the partitions in (1), chosen by the preceding proof with the component bounds. At least one mass approaches its limit from strictly below along a subsequence. Call it the first. It has $r_1 > 1$ and costs $H_(-)\(r_1\)$ in the limit. The others each cost at least $H\(r_i\)$. The bounds give $r_i < 2$ except possibly at $r = 3$, where a limiting pair $2\,1$ would require cost at least $H_(-)\(2\)gt.eq 4\/3$ by the #link("https://github.com/colinvkim/math/blob/main/graph-theory/bistar-star/paper.pdf#page=6")[two-walk bound with the edge term (§5)]. Yet $H_(-)\(3\)lt.eq 21\/16$. Take two equal groups and in each original graph join binary four-vectors whose difference is a basis vector or $1111$. This has degree five and minimum common count two on nonedges, since each vector of weight two or three is the sum of two distinct generators. Thus the groups work whenever their mass is at least $16\/11$, as holds near $3\/2$, at cost $7\/8$ of their mass. Conversely, given any partition in (2), decrease just $r_1$ by a quantity tending to zero and apply (1). This proves (2). $square.stroked.tiny$

== Where a jump can occur
<ch-fold-where-a-jump-can-occur>
At a noninteger $r > 2$ a jump $H_(-)\(r\)> H\(r\)$ requires #strong[every] minimizing partition in (1) to consist of ones and jump points of $H$ below two. Otherwise a part above one which is continuous from the left could serve as $r_1$ in (2). Conversely if some part can be decreased with limiting cost no larger than the maximum, there is no jump. More precisely (2) gives a strict jump exactly when each minimizing partition has $H_(-)\(r_i\)> H\(r\)$ for every $r_i > 1$. At an integer $r gt.eq 2$, $H\(r\)= 1$ and $H_(-)\(r\)> 1$. For $r = 2$ this follows from the half-degree estimate. For $r > 2$ the minimum in (2) has a part strictly above one, and $H\(x\)> 1$ for $1 < x < 2$ since $F\(d\)lt.eq 2 d^2\/\(1 + d\)< d$ at the corresponding cap.

In the limiting bistar--star problem the plateau height is $u = r\/\(r - 1\)$, and the two endpoints in $z$ are $H\(r\)\/\(r - 1\)$ and $H_(-)\(r\)\/\(r - 1\)$ by #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=47")[the plateau formula (§17)]. Thus the behavior on $1 < u < 2$ is determined by the behavior at $u gt.eq 2$. In particular there are infinitely many jumps and nondegenerate plateaux.

== A cubic upper bound on whole intervals
<ch-fold-a-cubic-upper-bound-on-whole-intervals>
For $d in\[1\/2\,1\)$ put $j = floor.l 1\/\(1 - d\)floor.r$ and $t = 1 - j\(1 - d\)$. For $0 lt.eq t lt.eq 11\/50$ we have #formula("4", $display(1 - frac(1 - F\(t\), j) lt.eq F\(d\)lt.eq 1 - frac(1 - K\(t\), j))$) with $K$ from #link(<ch-proof>)[the cubic theorem], $K\(0\)= 0$. This covers #strong[every] $d gt.eq 3\/4$ since then $t < 1\/\(j + 1\)$. For $t > 0$ equality on the right is equivalent to existence of the corresponding triangle-free strongly regular graph of Krein parameters. At such equality all extremal graphs consist of $j$ equally weighted groups with complete joins between them and an independent balanced blowup of such a graph in each. The bases may differ. At $t = 0$ these are balanced complete $j$-partite graphs.

For the lower bound use equal groups. In a minimizing partition (1) there is a part of mass at least $1\/\(1 - t\)$. For such a part with internal cap $z in\[t\,1\/2\)$ one has #formula("", $display(frac(1 - F\(z\), 1 - z) gt.eq frac(1 - K\(t\), 1 - t)\,)$) strictly if $z > t$, by the #link(<ch-copies>)[monotone cubic quotient and affine bound]. This proves (4) and forces all parts equal at equality. For exact extremizers apply the component argument directly. The equality assertions now follow by the cubic theorem including its assertion for suprema.

As $d arrow.t 1$, taking $j\,t$ as above gives the uniform estimate #formula("", $display(j\(1 - F\(d\)\)= 1 - t^2 - t^3 + O\(t^(3 + 19\/40)\).)$) It follows from #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=57")[the sparse construction (§20)] and $K\(t\)lt.eq t^2\/\(1 - t\)$. The estimate includes the zeros of $t$ by exact equality. In particular the jump in $F$ at $1 - 1\/m$ as the integer $m arrow.r oo$ has size #formula("", $display(frac(1 - 1\/m^2 - 1\/m^3 + O\(m^(- 3 - 19\/40)\), m - 1) - 1 / m .)$) Use $j = m - 1$ and $t arrow.t 1\/m$ on the left.

=== Jumps inside the intervals
<ch-fold-jumps-inside-the-intervals>
Each positive equality parameter $t$ in (4) gives a jump at $d$. Indeed $r = 1\/\(1 - d\)$ is then nonintegral, (1) has only the equal partition up to order, and the #link(<ch-isolation>)[single-group isolation theorem] gives $H_(-)\(\(1 - t\)^(- 1)\)> H\(\(1 - t\)^(- 1)\)$. Apply (2). At $t = 11\/50$ this gives the two new high caps $61\/100\,37\/50$. See #link(<ch-copies-three-jumps-from-one-graph>)[the stability and expansion] and #link(<ch-multiple>)[the exact integer consequences].

#pagebreak(weak:true)
#small(tint:ocean)[10 #h(6pt) / #h(6pt) UNEQUAL]
#v(-3pt)
= When equal components fail
<ch-unequal>
Recall the normalization #formula("", $display(H\(r\)= r\(1 - F\(1 - 1\/r\)\)\,#h(2em) r gt.eq 1\,)$) where $F$ is the supremum of the minimum common mass on nonedges, including repeats, at the specified degree cap. In the complement, with total mass $r$ and minimum closed degree at least one, $H\(r\)$ is the infimum of the largest adjacent union, also testing a vertex against itself. It is right continuous and lower semicontinuous by #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=47")[the one-sided limits (§17)].

The #link(<ch-fold-an-exact-formula>)[component formula] minimizes the largest cost in a partition of $r$ into $j = floor.l r floor.r$ parts in $\[1\,2\)$. Must the equal partition work? This would give the attractive identity #formula("1", $display(F\(d\)= 1 - frac(1 - F\(1 - j\(1 - d\)\), j)\,#h(2em) d = 1 - 1\/r .)$) At several exact points the equal partition is forced. Nevertheless (1) fails on an open interval in #strong[each] of the strips $j = 2\,3$. The failure imposes a linear inequality between the component sizes in Ramsey colorings.

== A partition forced by a jump
<ch-unequal-a-partition-forced-by-a-jump>
Suppose $1 < X < 2$, $H\(X\)= h < H_(-)\(X\)$, and let $j gt.eq 2$ be an integer with $j X lt.eq j + 1$. Define #formula("", $display(y = max { v in\[1\,X\): H\(v\)lt.eq h }\,#h(2em) R =\(j - 1\)X + y .)$) The maximum exists. Indeed $H\(1\)= 1 lt.eq h$, the strict left gap excludes a neighborhood just below $X$, and the sublevel set is closed. Right continuity gives $H\(y\)= h$. Since $j < R < j + 1$ and $y < R\/j < X$, #formula("2", $display(H\(R\)lt.eq h < H\(R\/j\).)$) Use one part $y$ and $j - 1$ parts $X$. This also works with any positive number of each type summing to $j$, with $R$ changed accordingly. The strict comparison persists to the right by right continuity. Thus any such jump obstructs the equal rule even without information above $X$.

Now take #formula("", $display(X = 50\/39\,#h(2em) h = 47\/39 .)$) The #link(<ch-copies-three-jumps-from-one-graph>)[Higman--Sims jump] gives the required strict inequality. In addition $H\(v\)> h$ for $X < v < 2$ by the #link(<ch-copies-an-affine-bound-above-the-higmansims-degree>)[affine bound]. We have $39\/31 lt.eq y < X$ by the random graph bound $H\(v\)lt.eq 2 - 1\/v$. Both $j = 2$ and $j = 3$ qualify.

#strong[Theorem.] For this $X$ and $j = 2\,3$, $H\(R\)= h$. The only minimizing partition, up to order, is #formula("3", $display(X\,dots.h\,X\,y .)$) Moreover $H\(r\)> h$ for $R < r < j X$.

Indeed any partition costing at most $h$ has each part at most $y$ or equal to $X$. Unless all parts equal $X$, the total is at most $R$, with equality only in (3). This proves all assertions. By the strict-cap formula in #link(<ch-fold>)[FOLD], $H_(-)\(R\)> h$ holds exactly when $H_(-)\(y\)> h$. We do not need that additional jump.

== Ramsey colorings with unequal components
<ch-unequal-ramsey-colorings-with-unequal-components>
Use a red bistar with center degrees $a gt.eq b gt.eq 2$, order $ell = a + b$, and a blue star with $s$ leaves. Take $s arrow.r oo$ and $ell\/s arrow.r z > 0$. Put $u\(r\)= r\/\(r - 1\)$. For the most balanced split the limiting Ramsey number in units of $s$ is $Phi\(1\,z\)$. We use #link("https://github.com/colinvkim/math/blob/main/graph-theory/bistar-star/paper.pdf#page=8")[the uniform estimate (§7)] and the #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=47")[level sets (§17)], which say #formula("4", $display(Phi\(1\,z\)= u\(r\)quad arrow.l.r.double quad H\(r\)lt.eq\(r - 1\)z lt.eq H_(-)\(r\).)$) For other splits the Ramsey number in these units is $max { Phi\(1\,z\)\,1 + a\/s } + o\(1\)$.

Consider an avoiding coloring on $N$ vertices. Put #formula("", $display(B = N - s + 1\,#h(2em) r = N\/B\,#h(2em) w =\(ell - 1\)\/B .)$) In our applications $B arrow.r oo$ and $B - 1 gt.eq a$. Every red closed degree is at least $B$, and every red edge has closed union at most $ell - 1$. Otherwise its ends have enough neighbors individually and together to select both sets of private leaves disjointly. The bound also holds on repeats since no vertex is isolated in red. In units of $B$ a red component of mass $v$ therefore satisfies $H\(v\)lt.eq w$. Whenever $w lt.eq 5\/4$, the proof of #link(<ch-copies-bounding-each-component>)[the component count], through the middle inequality in (3) there, gives #formula("5", $display(1 lt.eq v lt.eq frac(2 - w, 3 - 2 w) lt.eq 3\/2 .)$) It only requires $4 > 3 w$ there.

#strong[Exact limiting sizes.] If $z = h\/\(R - 1\)$ and $limsup a\/ell < 39\/47$, the Ramsey number is $\(u\(R\)+ o\(1\)\)s$. For every avoiding coloring with $N =\(u\(R\)+ o\(1\)\)s$, there are exactly $j$ red components for all sufficiently large $s$. Their sizes in units of $B$ tend, in decreasing order, to (3).

Indeed (4) applies and $a\/s$ is bounded strictly below $u\(R\)- 1$. Then $r arrow.r R$, $w arrow.r h$ and (5) applies. The number of parts is at most $j$ by the lower bound and at least $j$ since $3\(j - 1\)\/2 lt.eq j < R$. Every subsequential limiting partition costs at most $h$ by lower semicontinuity. Use uniqueness in (3).

In each of the $j - 1$ larger components the blue graph has internal maximum degree fraction at most $1 - 1\/X + o\(1\)= 11\/50 + o\(1\)$ and internal common floor at least $1 - h\/X - o\(1\)= 3\/50 - o\(1\)$. By #link(<ch-isolation>)[isolation] it has 100 classes of asymptotically equal size, with every Higman--Sims join complete and only $o\(s\)$ further internal blue neighbors at each vertex. All pairs between different red components are blue. We do not classify the smaller component.

== Effective intervals
<ch-unequal-effective-intervals>
The exact value of $y$ is unnecessary even to locate a rational interval where the unequal sizes are forced. For $j = 2$ or $3$ search over rational $j < A < C < j + 1$ and positive rationals $z_1 < z_2$ for #formula("6", $display(H\(A\)<\(A - 1\)z_1 <\(A - 1\)z_2 < min {5 / 4 \, frac(A - 1, j - 1) \, A / C H \( C \/ j \)} .)$) These strict conditions are effectively recognizable by successive approximations to the two values of $H$ at rational arguments, using #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=47")[computability (§17)]. Interleave the tests, increasing both the number of tuples and the precision. They succeed since as $A\,C$ approach $R$ from the right the left value tends to $h$ and all three upper bounds have limits strictly above $h$. For the middle term use $R gt.eq\(j - 1\)X + 39\/31$ and for the last use (2). This also certifies a degree interval in (1). For $A lt.eq r lt.eq C$, #formula("", $display(H\(r\)\/r lt.eq H\(A\)\/A < H\(C\/j\)\/C lt.eq H\(r\/j\)\/r)$) by monotonicity of $F$.

#strong[Theorem.] For any tuple passing (6), let $z in\[z_1\,z_2\]$ and $limsup a\/ell lt.eq 4\/5$. The Ramsey number is at least $\(u\(A\)- o\(1\)\)s$. Every avoiding coloring of order $N gt.eq\(u\(A\)- o\(1\)\)s$ has exactly $j$ red components for large $s$. The largest exceeds the average by at least #formula("", $display(\(\(C - A\)\/j - o\(1\)\)B .)$)

To see the lower bound, $H\(A\)<\(A - 1\)z$ implies $Phi\(1\,z\)gt.eq u\(A\)$ by the definition of the supremum at cap $1 - 1\/A$. For such a coloring, $r lt.eq A + o\(1\)$ and $w lt.eq\(A - 1\)z_2 + o\(1\)$, bounded away from $5\/4$. Consequently $B - 1 gt.eq a$ for large $s$. Since $B lt.eq ell - 1$, we have $r gt.eq 1 + 1\/z_2 - o\(1\)> j$ with fixed slack by (6). Thus (5) forces exactly $j$ components again.

If the largest mass $v$ were at most $C\/j$, then #formula("", $display(w gt.eq H\(v\)gt.eq frac(j v, C) H\(C\/j\)gt.eq r / C H\(C\/j\).)$) But $w\/\(r - 1\)=\(ell - 1\)\/\(s - 1\)arrow.r z$, while $r\/\(r - 1\)gt.eq A\/\(A - 1\)- o\(1\)$. This contradicts the last strict inequality of (6). Hence $v > C\/j$, as required. The algorithm proves existence of rational intervals with a positive gap. Its running time and the widest possible intervals are not determined.

== The first failure in every strip
<ch-unequal-the-first-failure-in-every-strip>
The first possible failure in each strip is governed by the same number. Put #formula("", $display(rho = inf { u : 1 lt.eq u < v < 2 upright(" for some ") v\,med H\(u\)> H\(v\)} .)$) Here $v < 2$ matters since $H\(2\)= 1$. The example at $X = 50\/39$ gives $1 lt.eq rho < X$.

#strong[Theorem.] For an integer $j gt.eq 2$ there is a strict improvement over equal parts in $j lt.eq r < j + 1$ exactly when $rho < 1 + 1\/j$. In that case the infimum of the strict set is $j rho$. Equality still holds there.

Call $u$ a descent if $H\(u\)> H\(v\)$ for some $u < v < 2$. For $1 lt.eq T < 1 + 1\/j$ we claim #formula("7", $display(H\(j t\)= H\(t\)upright(" for all ") 1 lt.eq t lt.eq T quad arrow.l.r.double quad\[1\,T\]upright(" contains no descent") .)$) With no descent, compare the largest part of a minimizing partition with the mean. For the converse assume the equal formula through $T$, and take a descent $u lt.eq T$ with witness $v$. The #link("https://github.com/colinvkim/math/blob/main/graph-theory/bistar-star/paper.pdf#page=6")[two-walk estimate (§5)] and the random graph bound imply #formula("", $display(1 + frac(v - 1, 2 v - 1) lt.eq H\(v\)< H\(u\)lt.eq 1 + frac(u - 1, u) .)$) Indeed the lower bound uses $F\(d\)lt.eq 2 d^2\/\(1 + d\)$ at $d = 1 - 1\/v$. Consequently #formula("", $display(v - 1 < frac(u - 1, 2 - u) < j\(u - 1\).)$)

Consider the closed sublevel $H lt.eq H\(v\)$ on $\[1\,v\]$. It contains both endpoints. Let $\(a\,b\)$ be the complementary interval containing $u$. The whole interval $\[1\,a\]$ is in the sublevel. To see this, any $j$ points in it that are in the sublevel have mean there too, by the partition formula and equality up to $T$. Starting from $1\,a$ and subdividing into $j$ equal pieces repeatedly gives a dense set. Use closedness.

The means of $b$ and $j - 1$ copies of a point of $\[1\,a\]$ run from $\(b + j - 1\)\/j < u$ to $\(b +\(j - 1\)a\)\/j > a$. Hence some such mean is in $\(a\,b\)$ and at most $T$. Its cost cannot exceed $H\(v\)$, a contradiction. This proves (7).

Finally there is no descent at $rho$. If $rho > 1$ such a strict inequality with fixed $v$ would persist slightly to the left by lower semicontinuity. At one the cost is already minimal. Applying (7) proves the theorem. In particular there are failures in arbitrarily high strips exactly when $rho = 1$. We do not determine this number.

#pagebreak(weak:true)
#small(tint:ocean)[11 #h(6pt) / #h(6pt) MULTIPLE]
#v(-3pt)
= Exact Ramsey intervals from joined Higman--Sims graphs
<ch-multiple>
Let $j = 1\,2\,3$, $V = 100 j$, $K = V - 78$. For a bistar $B_(a\,b)$ use center degrees $a gt.eq b gt.eq 2$, and for the star $S_s$ use its number of leaves. Put #formula("", $display(n = s - 1\,#h(2em) h = a + b - 1 .)$) These intervals are centered at $h\/n = 94\/K$. The case $j = 1$ is #link(<ch-strip>)[the single-group formula]. The other two concern a star #strong[larger] than the bistar.

== Computing the order
<ch-multiple-computing-the-order>
Use $T_r$ from #link(<ch-integer>)[the 22-entry packing table]. Write $n = K m + a_0$ with $0 lt.eq a_0 < K$. For $0 lt.eq b_0 < 78$ compute #formula("1", $display(r\(b_0\) & = min { z in bb(Z) : 78 z gt.eq 100 b_0 + T_(\(z - b_0\)med mod med 22) }\,\
b_(*) & = max { 0 lt.eq b_0 < 78 : j r\(b_0\)- b_0 lt.eq a_0 }\,\
B & = 78 m + b_(*)\,#h(2em) N = n + B\,#h(2em) v_(*) = 100 m + r\(b_(*)\).)$) Use integer $b_0$. Only $ceil.l 100 b_0\/78 ceil.r lt.eq z lt.eq ceil.l\(100 b_0 + 84\)\/78 ceil.r$ need be tested and $b_0 = 0$ always qualifies. Define #formula("", $display(W\(v\)= 78 v - 100 B\,#h(2em) L\(v\)= frac(94 B + 22 W\(v\), 78)\,#h(2em) v_max = N -\(j - 1\)v_(*) .)$)

#strong[Theorem.] For some absolute $epsilon.alt > 0$, for all sufficiently large $n$, whenever #formula("2", $display(L\(ceil.l N\/j ceil.r\)lt.eq h lt.eq\(94\/K + epsilon.alt\)n\,)$) we have #formula("3", $display(R\(B_(a\,b)\,S_s\)= max { N + 1\,med a + s - eta }\,#h(2em) eta = upright(bold(1))_({ a\,s med upright(e v e n)\,med\(s - 2\)^2 < a\(s - b\)}) .)$) In particular, at $n = K m$, $h = 94 m$, the most balanced split has Ramsey number $100 j m + 1$ and a unique avoiding coloring of order $100 j m$ up to isomorphism.

For arbitrary splits with $a + s lt.eq N$ every avoiding coloring of order $N$ in (2) is as follows, with blue the star color.

- Take $j$ groups of orders $v_i gt.eq v_(*)$ totaling $N$, all pairs of different groups blue.
- In group $i$ take 100 positive integer class sizes $x$ totaling $v_i$, with $A x lt.eq\(v_i - B\)upright(bold(1))$, where $A$ is Higman--Sims adjacency. Join classes of adjacent labels completely in blue.
- Add any further blue edges subject to the total blue degree cap $n$ and the condition that each remaining red pair within group $i$ has at least $v_i - h$ common blue neighbors in that group. Color all other pairs red.

At $h gt.eq L\(v_max\)$ the common-neighbor condition in the last step is automatic. It is automatic already in (2) for groups chosen as equally as possible. At $a_0 = 0$ the construction is forced with all classes of size $m$ and no extra edges.

== Packing the groups
<ch-multiple-packing-the-groups>
We first optimize in the join construction, ignoring the common-neighbor demand. For a proposed total $N'$ write $B' = N' - n$. In one group of order $v$, the degree constraints on the mandatory joins are #formula("", $display(A x lt.eq\(v - B'\)upright(bold(1))\,#h(2em) upright(bold(1))^top x = v .)$) Summing forces $78 v gt.eq 100 B'$, hence $K N' lt.eq V n$. For $N' gt.eq n + 78 m$ this gives $B' = 78 m + b_0$ with $0 lt.eq b_0 < 78$ and $v = 100 m + O\(1\)$ in every group, using the same lower bound on the others. By #link(<ch-integer>)[integer packing] at local cap $v - B'$ we must have #formula("", $display(22 v lt.eq 100\(v - B'\)- T_(\(v - B'\)med mod med 22) .)$) Writing $v = 100 m + z$ gives the test in (1). At $z = r\(b_0\)$ it is sufficient. An optimal packing at cap $v - B'$ has at least $v$ vertices, all classes of size $m + O\(1\)$ by the translated witnesses in §6. Delete boundedly many vertices to reach $v$. Any larger group also works by adding arbitrary vertices to these classes, since increasing $v$ by one raises the local degree allowance by one. Therefore the test is precisely that $N' gt.eq j\(100 m + r\(b_0\)\)$, giving $b_(*)$ and the claimed maximum. The lower endpoint $N' = n + 78 m$ is feasible for degree alone.

== Common counts and necessity
<ch-multiple-common-counts-and-necessity>
For a feasible group at $N$, write $n_i = v_i - B$ and $y = n_i upright(bold(1)) - A x$. Its slack total is $sum y = W\(v_i\)= O\(1\)$. The #link(<ch-strip-the-degree-problem>)[inverse matrix estimate] uses only $y gt.eq 0$ and its total. It gives at least $6\(n_i - W\(v_i\)\)\/22$ common neighbors on each internal nonedge, including repeats, from the prescribed joins. Since #formula("", $display(v_i - 6\(n_i - W\(v_i\)\)\/22 = L\(v_i\)\,)$) choosing balanced group orders supplies the lower bound under (2), and the automatic condition follows for the larger stated threshold.

For the upper bound first consider only the requirement of maximum blue degree at most $n$ and common count at least $N' - h$ at distinct nonedges on $N' gt.eq N$ vertices. Repeats satisfy the same condition since $N' > n + 1$. Scale the entire graph to mass $V$. The degree cap is at most $K + o\(1\)$ and the floor is at least $V - 94 - O\(epsilon.alt\)- o\(1\)$, uniformly since $N =\(V\/K\)n + O\(1\)$. Choose $epsilon.alt$ small and $n$ large. #link(<ch-copies-three-jumps-from-one-graph>)[The complete-join theorem] applies. Thus the packing argument forces $N' lt.eq N$. At equality the test for common neighbors is exactly the one stated, since all other groups are common neighbors.

The #link("https://github.com/colinvkim/math/blob/main/graph-theory/bistar-star/paper.pdf#page=4")[split formula (§3)] now gives (3), and when $a + s lt.eq N$ its degree--union criterion proves the assertion about all colorings. At $a_0 = 0$ we have $B = 78 m$, $N = V m$, so every group has order $100 m$ with slack zero. The inverse matrix forces $x = m upright(bold(1))$, proving uniqueness. The most balanced split at $h = 94 m$ satisfies $a + s lt.eq N$ for large $m$. $square.stroked.tiny$

== Deletions and degree
<ch-multiple-deletions-and-degree>
For any sufficiently large order $Q$, find the least $n$ such that the $N = N\(n\)$ of (1) reaches $Q$. It exists with $n =\(K\/V\)Q + O\(1\)$, restricting the search to positive $n$. The number $N\(n\)$ increases by at least one with $n$ for large $n$, since adding one vertex to a group raises all degrees by at most one. For #formula("", $display(L\(ceil.l N\/j ceil.r\)lt.eq Q - t lt.eq\(94\/K + epsilon.alt\)n)$) the least possible maximum degree on $Q$ vertices with $t$ common neighbors required on all distinct nonedges is $n$. For the construction delete $N - Q$ vertices from the witness at $N$ with $h = Q - t$. The needed common count decreases by that amount. For the obstruction, the upper argument with cap $n - 1$ still applies upon halving $epsilon.alt$, as $Q > N\(n - 1\)$. This is equivalent to retaining diameter at most two after any fewer than $t$ vertex deletions.

This inverse formulation is important at the two larger caps. At fixed degree cap $n$ and fixed $t$ the bound $Q lt.eq N\(n\)$ on the #emph[order] would fail here. A complete bipartite graph with $n$ vertices on each side has $n$ common neighbors on every nonedge and order above $N\(n\)$. There is still a general bound $Q lt.eq 1 + n + n\(n - 1\)\/t$ by counting walks of length two from one vertex.

== Replaying the residues
<ch-multiple-replaying-the-residues>
#text(fill: ink)[The order check] also searches by the local cap $u$ with packed order $D\(u\)$ from #link(<ch-integer>)[the 22 cases]. The largest $B$ at that cap must satisfy $B lt.eq D\(u\)- u$, $j u +\(j - 1\)B lt.eq n$. These inequalities are sufficient by truncating the packing and then adding the surplus to a group. The two calculations agree for all 366 residues. The table gives the column maxima, which need not occur together.

#figure(
  align(center)[#table(
    columns: 5,
    align: (right,right,right,right,right,),
    table.header([$j$], [$V n - K N$], [$N - j v_(*)$], [$W\(ceil.l N\/j ceil.r\)$], [$W\(v_max\)$],),
    table.hline(),
    [1], [84], [0], [84], [84],
    [2], [324], [2], [162], [240],
    [3], [564], [4], [240], [396],
  )]
  , kind: table
  )

The check verifies the prescribed degrees and all common counts in 222 distinct local packings using $m = 24$. This translate is chosen only to make every class positive. Adding one to all class sizes takes a witness to the next period. The check gives no upper bound on the order needed for the structural theorem.

#pagebreak(weak:true)
#small(tint:ocean)[SOURCES]
#v(-3pt)
= References and comparisons

#labeltext[\[1\]] #link("https://arxiv.org/pdf/2006.01937#page=11")[Razborov],
arXiv:2006.01937, Theorem 3.1, Corollary 4.6 and
#link("https://arxiv.org/pdf/2006.01937#page=33")[p. 33]. <ref1>
The cubic was known for triangle-free regular graphs
through $3(10-sqrt(2))/98$. We distinguish an improved
explicit upper bound from a determination of the optimum.

#labeltext[\[2\]] #link("https://arxiv.org/pdf/2205.05792#page=3")[Ihringer],
arXiv:2205.05792, pp. 3 and 10. <ref2>
Approximate strong regularity puts restrictions on
variation of the common counts. The present problem
starts with a minimum over nonedges.

#labeltext[\[3\]] #link("https://aeb.win.tue.nl/drg/graphs/Higman-Sims.html")[Brouwer, _The Higman–Sims graph_]. <ref3>
We use existence and uniqueness for $(100,22,0,6)$.
See also #link("https://ir.cwi.nl/pub/2554/2554D.pdf#page=1")[Brouwer on the graph of order 77]
and #link("https://doi.org/10.37236/4267")[Knapp and Schaeffer]
for the binary code. INTEGER supplies its own counting
and congruence arguments.

#labeltext[\[4\]] #link("https://doi.org/10.1002/net.20401")[Gómez et al.]
and #link("https://arxiv.org/pdf/1807.07516#page=4")[Komusiewicz et al., Lemma 1]. <ref4>
For the deletion formulation we test nonadjacent pairs
after fewer than the stated number of vertex failures.

#labeltext[\[5\]] #link("https://arxiv.org/pdf/1410.7637#page=13")[Sun, Theorem 4.2], and
#link("https://arxiv.org/pdf/1403.0273v2#page=3")[Alm, Hommowun and Schneider]. <ref5>
The parity of the higher center matters in the first
source. The second asks about the balanced bistar
against a particular size of star.

#sub[Companion proofs]
The split formula and limiting approximation are in
#link("https://github.com/colinvkim/math/blob/main/graph-theory/bistar-star/paper.pdf")[_Ramsey numbers of bistars against stars_], §3, Theorem B,
and §7, Theorem D. For the two-walk estimate with the edge term
see §5, equation (5), of that paper.
_Double stars at the two-to-one boundary_ supplies
the product construction in §19, sparse estimates
in §20 and continuity, computability and level sets
in §17. The sparse estimates use the
#link("https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=1")[Baker–Harman–Pintz prime interval].
Numbering is local to each named section. The finite
checks use rational or integer arithmetic.
