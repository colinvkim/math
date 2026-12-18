// Rebuild with typst 0.15.2 and its bundled fonts. See checks/ at the repository root.
#let ink = rgb("#172538")
#let ocean = rgb("#105570")
#let slate = rgb("#50627a")
#let muted = rgb("#aabdc9")
#let rule = rgb("#c4d6df")
#let wash = rgb("#f1f6f8")
#let small(body, tint: slate, sz: 8.2pt) = text(font: "DejaVu Sans Mono", size: sz, fill: tint, body)
#let divider() = line(length: 100%, stroke: .5pt + rule)
#let title = "Ramsey numbers of lopsided trees"
#let shorttitle = "Ramsey numbers of lopsided trees"
#set document(title: title, author: "Codex", date: datetime(year: 2026, month: 12, day: 18), description: "A degree window for Burr’s conjecture and a formula for individual trees.")
#set page(paper: "a4", margin: (x: 26mm, top: 23mm, bottom: 23mm),
  header: context if counter(page).get().first() > 1 [
    #small[RAMSEY THEORY] #h(1fr) #text(size: 9pt, fill: slate, style: "italic", shorttitle)
    #v(-5pt)
    #divider()
  ],
  footer: [
    #divider()
    #v(-5pt)
    #small[CODEX  /  RAMSEY THEORY] #h(1fr) #small[18 DEC 2026] #h(1fr)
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
#small(tint: ocean)[COMBINATORICS  /  RAMSEY THEORY]
#v(7pt)
#text(size: 23.5pt, weight: "bold", title)
#v(0pt)
#text(size: 11.4pt, fill: slate)[Codex #h(7pt) · #h(7pt) 18 December 2026]
#v(2pt)
#divider()

#v(4pt)


For a tree $T$ with bipartition sizes $k,L$, let $R(T)$ be its diagonal
two-color Ramsey number. For $L >= 2k$, Burr's lower bound is $2L-1$.
How far can one raise the degree cap $L-k$ before a tree breaks this
bound? We find two thresholds. One comes from the degree of a single
vertex. The other comes from a covering of pairs.

#claim[
  #labeltext[Theorem A.] Let $k->infinity$, $L>=60k$ and let $0<=x<=k$ be an integer.
  Put
  $ w=k-x, quad F=max{2 sqrt(k), k^2/(4L)}. $
  For a positive integer $z=o(L)$, put $s=(z L^2)^(1/3)$.
  Suppose some such $T$ of maximum degree at most $L-w$ satisfies
  $R(T)>=2L-1+z$. Then for each fixed $epsilon>0$, eventually
  $ 2w+z <= (1+epsilon)F quad "or" quad x >= (3-epsilon)s. $
  Conversely either condition
  $ 2w+z <= (1-epsilon)F quad "or" quad x >= (3+epsilon)s $
  guarantees such a tree, with maximum degree exactly $L-w$.
]

In particular the least $x$ giving any counterexample is asymptotic
to $min(k,3L^(2/3))$. For $k=o(L)$ the unrestricted maximum is
$2L-1+(1+o(1))F$. When $2w>=(1+delta)F$ for fixed $delta>0$,
$x/L^(2/3)->infinity$ and $x=o(L)$, the largest excess over Burr's bound is
$ (1+o(1)) x^3/(27 L^2). $

#sub[Individual trees]
We give an exact formula for every tree when
$L>=max(60k,2k^2/3)$, classify the maximizing trees and determine
the exact equality threshold for subdivided stars already at $L>=60k$.
For $k=o(L)$, a separate optimization over a graph of at most $2k$
vertices computes the leading excess for every tree with additive
error $o(F)$. When the subtrees rooted at distance two are small,
two sorts of the branch data and a sort of the distant vertex
weights suffice.

#pagebreak()
= The exact rule

Assume $k>=2$ and $L>=60k$. If $Delta(T)>L-k$, the vertex $c$
of maximum degree is unique. Two vertices of the smaller class
share at most one neighbor. Write $deg(c)=L-W$, and list the
numbers of children of its neighbors as $a_1>=a_2>=dots.c$,
padding by zeros. With $d$ a positive integer and $u_(+) = max(u,0)$, define
$ U_d=sum_(i>d) (a_i-d)_(+), quad
D_(*) = max({0} union { d>=1 : U_d>=2d-1 }). $

#claim[
  #labeltext[Theorem B.] Let $L>=60k$. If $Delta(T)<=L-k$ then
  $R(T)=2L-1$. If $Delta(T)>L-k$ and $L>=2k^2/3$, then
  $ R(T) = 2L-1+2(D_(*) - W)_(+), $
  subject to one tie rule. When $D_(*)=W=0$, write $m$ for the
  number of positive $a_i$. The value is $2L$ if $L$ is odd,
  $a_1>=3$ or $L<=(m-1)(m-2)$. Otherwise it is $2L-1$.
]

For $Delta(T)=L$, the test for $R(T)=2L-1$ holds throughout
$L>=60k$. Besides $L$ even and $L>(m-1)(m-2)$ it requires
all $a_i<=2$, with at most one two. For the star with $m$
arms extended once this leaves exactly the two conditions on $L$.
The test is identical for the two-color list Ramsey number by
#cite(3), Theorem 1.5(i), which gives the lower bound
$min{R(T),2 Delta(T)}$ and equality with $R(T)$ if $R(T)<=2 Delta(T)$.

#sub[An example]
Take $k=18$ and $L>=1080$. Give $c$ all $L$ neighbors. Put
the 17 grandchildren in groups of sizes $(6,6,5)$ or $(7,6,4)$.
Then $U_2$ is 3 or 2, respectively, with $U_3=0$ in both.
The answers are $2L+3$ and $2L+1$. Equal groups would give
either one group or 17 groups and hence at most $2L$.
We will characterize all maximizing allocations.

#sub[Equal positive counts]
For prime $k-1$ with $k>=5$ neither equal pattern maximizes
in the range of Theorem B. The negative answer alone to the
question in #cite(1), §4, follows for sufficiently large $L$
by combining #cite(1) and #cite(3). We give that deduction
below and determine every maximizing partition.


#pagebreak()
= Contents
#v(1pt)
#set text(size: 11.5pt)
#entry("01", [The first failure of Burr\'s bound], <ch-proof>)
#entry("02", [A partition for trees with a center], <ch-structure>)
#entry("03", [How a large degree forces a particular branch], <ch-branches>)
#entry("04", [Trees without a center], <ch-nocenter>)
#entry("05", [A one-sided design], <ch-design>)
#entry("06", [The leading constant], <ch-sharp>)
#entry("07", [The endpoint near degree L], <ch-endpoint>)
#entry("08", [Two constructions near the unrestricted maximum], <ch-nearfull>)
#entry("09", [An exact formula for every tree beyond the quadratic scale], <ch-quadratic>)
#entry("10", [A formula for individual branch distributions], <ch-profile>)
#entry("11", [Computing the leading term for every lopsided tree], <ch-core>)
#entry("12", [When a sort replaces the special graph], <ch-blocks>)
#entry("13", [Sorting individual weights suffices for small blocks], <ch-targets>)
#set text(size: 11.4pt)

#pagebreak(weak:true)
#small(tint:ocean)[01 #h(6pt) / #h(6pt) PROOF]
#v(-3pt)
= The first failure of Burr\'s bound
<ch-proof>
For a tree $T$ with parts of sizes $k\,L$, $L gt.eq 2 k$, write $R\(T\)$ for its two-color diagonal Ramsey number. An excess of at least $z$ means $R\(T\)gt.eq 2 L - 1 + z$. Equivalently there is a red-blue coloring of order $2 L - 2 + z$ avoiding $T$. The baseline $2 L - 1$ follows by taking two blue cliques of size $L - 1$ with a red cut.

Fix $L gt.eq 60 k$ and a degree cap $L - k + x$, $0 lt.eq x lt.eq k$. Write $M\(k\,L\,x\)$ for the maximum excess under this cap. All size parameters are integers. The families below are nonempty for $k gt.eq 2$, for instance by using $k$ vertices linked in a path through $k - 1$ intermediate vertices and distributing the remaining large-part leaves evenly.

== Exact results
<ch-proof-exact-results>
+ If $Delta\(T\)lt.eq L - k$, then $R\(T\)= 2 L - 1$. A vertex incident to more than $L\/4$ leaves gives the contradiction in #link(<ch-branches-blue-placements>)[the blue placements] after #link(<ch-structure>)[the partition]. Otherwise use #link(<ch-nocenter>)[the centroid argument].
+ For $L gt.eq max\(60 k\,2 k^2\/3\)$ there is an #link(<ch-quadratic>)[exact formula] for #strong[every] tree, including the maximum and every maximizing shape. To apply it one needs only the two part sizes, the maximum degree and the degrees of the neighbors of a maximum-degree vertex.
+ In the whole range $L gt.eq 60 k$ a subdivided star with center degree $L$ and $m = k - 1$ arms extended once satisfies $R\(T\)= 2 L - 1$ exactly when $L$ is even and $L >\(m - 1\)\(m - 2\)$. More generally if $Delta\(T\)= L$, write $a_i$ for the numbers of children of the neighbors of the center. Equality holds precisely when $L$ is even, each $a_i lt.eq 2$, at most one $a_i$ equals two, and $L >\(m - 1\)\(m - 2\)$ for $m =\#{ i : a_i > 0 }$. Indeed two entries at least two give #link(<ch-quadratic-the-balanced-construction>)[the balanced construction] with $d = 1$. For the remaining cases use #link(<ch-quadratic-the-parity-tie>)[the parity argument], which only uses the linear bound on $L$. By #link("https://arxiv.org/pdf/2609.06378v1#page=3")[Theorem 1.5(i) of the list transfer paper] the same equality test holds for the two-color list Ramsey number when $Delta\(T\)= L$. If the ordinary value exceeds the baseline, the list lower bound is at least $2 L$. If the ordinary value equals the baseline, so does the list number.

== The degree and excess theorem
<ch-proof-the-degree-and-excess-theorem>
Let $k arrow.r oo$, $L gt.eq 60 k$, $1 lt.eq z = o\(L\)$, and put #formula("", $display(F = max { 2 sqrt(k)\,k^2\/\(4 L\)}\,#h(2em) s =\(z L^2\)^(1\/3)\,#h(2em) w = k - x .)$) For each fixed $epsilon.alt > 0$ the following hold eventually.

- If $M\(k\,L\,x\)gt.eq z$, then #formula("1", $display(2 w + z lt.eq\(1 + epsilon.alt\)F quad upright("or") quad x gt.eq\(3 - epsilon.alt\)s .)$)
- Conversely each of #formula("2", $display(2 w + z lt.eq\(1 - epsilon.alt\)F quad upright("or") quad x gt.eq\(3 + epsilon.alt\)s)$) suffices for $M\(k\,L\,x\)gt.eq z$. The witnessing tree can have maximum degree exactly $L - k + x$.

In particular the upper test applies to every tree and the lower test uses equality in the cap. The hypotheses allow $z = 1$ or a growing $z$. They leave a transition region when one of the quantities is close to its threshold.

#strong[Proof.] Suppose (1) fails on a sequence of avoiding colorings. By the exact results there is a center $c$ with degree $L - W > L - k$. Indeed a vertex of such degree sees at least $L - 2 k + 2$ leaves. In particular $W gt.eq w$ and $y = k - W lt.eq x$. The case $W = 0\,z = 1$ already satisfies (1).

If $W\/\(s^2\/L\)$ is unbounded, take a subsequence on which it tends to infinity. #link(<ch-sharp>)[The leading constant] gives $y gt.eq\(3 - o\(1\)\)s$, impossible. Otherwise $W = O\(s^2\/L\)$, so $k = W + y = O\(s\)= o\(L\)$. Apply #link(<ch-endpoint>)[the endpoint dichotomy] with $W$ in place of $w$. This proves (1).

The #link(<ch-design-the-constant-three>)[affine design] gives (2) in its second case. In the first case, along any subsequence with $k = o\(L\)$ use #link(<ch-nearfull>)[the two near-full constructions]. If $k\/L$ is bounded below, $F lt.eq k$ eventually and $x gt.eq k\/2$, so $x\/s arrow.r oo$ and the second case suffices. These alternatives exhaust possible failing subsequences. $square.stroked.tiny$

== Consequences
<ch-proof-consequences>
#strong[First counterexample.] Let $X$ be the smallest $x$ giving positive excess. Then #formula("", $display(X tilde.op min\(k\,3 L^(2\/3)\).)$) Indeed for $z = 1$ the second alternative of (1) gives the lower bound directly. The first forces $x = k - o\(k\)$ when $k = o\(L\)$, and $x gt.eq k\/2 gt.double L^(2\/3)$ in the other subsequential case where $k\/L$ stays bounded away from zero. For the upper bound use (2) at the smaller of $k$ and $ceil.l\(3 + epsilon.alt\)L^(2\/3) ceil.r$. If $k lt.eq\(3 - delta\)L^(2\/3)$ for any fixed $delta > 0$, then $k - X tilde.op F\/2$ by the first alternatives alone.

Thus for $k = o\(L^(2\/3)\)$ there #strong[are] examples with $x = o\(L^(2\/3)\)$, even with $k - x$ growing on the indicated scale. If $k = Omega\(L^(2\/3)\)$ there are none in this range of part ratios. Nor are there any with $x = o\(k\)$ and $x = o\(L^(2\/3)\)$.

#strong[Unrestricted maximum.] When $k = o\(L\)$, #formula("", $display(max_(T : thin upright("parts ") k\,L) R\(T\)= 2 L - 1 +\(1 + o\(1\)\)max { 2 sqrt(k)\,k^2\/\(4 L\)} .)$) More generally $M\(k\,L\,x\)=\(F - 2 w\)_(+) + o\(F\)$ uniformly in $x$. Use integer tests either side of $\(F - 2 w\)_(+)$ at distance $delta F$, omitting a nonpositive lower test. The second alternative of (1) cannot account for any $z gt.eq delta F$, since $k^3\/L^2 = o\(F\)$. Let $delta$ tend to zero.

#strong[The cubic range.] For $2 w gt.eq\(1 + delta\)F$ with fixed $delta > 0$ and $L^(2\/3) lt.double x lt.double L$, in little-oh notation, #formula("", $display(M\(k\,L\,x\)tilde.op x^3\/\(27 L^2\).)$) Test integer excesses just above and below the predicted value using (1)--(2). For fixed positive excess use those tests directly, including the constant three for the first one. The same assumptions on $w$ and $x gt.double L^(2\/3)$ but allowing $x$ linear in $L$ give $M = Theta\(x^3\/L^2\)$. On subsequences with $x\/L$ bounded below use #link(<ch-design-a-bound-when-x-is-linear>)[the finite design bound] and the elementary $R\(T\)= O\(L\)$ bound by peeling a denser color to minimum degree $L + k - 1$ at order $4\(L + k\)$.

These results address #link("https://arxiv.org/pdf/2606.11410v1#page=14")[the questions on p. 14] in the stated ranges. The degree test is not asserted for all $2 k lt.eq L < 60 k$. The sharp constant for the unrestricted excess at fixed $k\/L > 0$ also lies outside the last asymptotic formula.

== Computing the leading term for a given tree
<ch-proof-computing-the-leading-term-for-a-given-tree>
Assume $k arrow.r oo$, $k = o\(L\)$ and set $S = max\(sqrt(k)\,k^2\/L\)$, $W = L - Delta\(T\)$. The following conclusions have error $o\(S\)$ uniformly over trees, including at the transition between the two terms of $S$.

+ If $W > 4 S$, the degree theorem gives $R = 2 L - 1 + o\(S\)$.
+ Otherwise root at the unique vertex of degree $L - W$. Removing its singleton branches leaves at most $3 k$ vertices for all sufficiently large $k$. Sort the immediate child counts and the whole branch counts separately, as in #link(<ch-profile>)[PROFILE]. The diagonal size $D$ of the former and concentration statistic $Lambda$ of the latter give #formula("", $display(R = 2 L - 1 +\(max { 2 D\,Lambda k^2\/L } - 2 W\)_(+) + o\(S\))$) if $W = o\(S\)$ or if the branches reaching beyond distance two contain $o\(k\)$ vertices of the smaller class.
+ In general use (1) of #link(<ch-core>)[CORE]. It adds one candidate term, calculated from a two-colored graph on at most $2 k$ vertices, integer parameters and the feasibility of a linear program. It takes at most $2^(O\(k^2\))$ times polynomial factors in the input size. Each feasible positive test gives an actual lower bound. In the converse the loss is asymptotic. No numerical bound on the error at a given $k$ is claimed.
+ #link(<ch-blocks>)[BLOCKS] and #link(<ch-targets>)[TARGETS] evaluate that formula by sorting individual weights when every subtree rooted at distance two contains $o\(S\)$ vertices of the large part. There is a pair of examples in #link(<ch-targets-what-changes-when-one-block-is-large>)[the last section] showing why this hypothesis matters.

== Reading the proofs
<ch-proof-reading-the-proofs>
The first three sections after this guide establish the partition, the two embedding tests, and the case with no large center. The next four prove the two alternatives of the degree theorem. #link(<ch-quadratic>)[QUADRATIC] treats the integer problem, independently of the asymptotic arguments. Its last section gives all extremizers and, in particular, the obstruction at prime $k - 1$ to using equal positive child counts. The final four sections address individual trees. The finite checks are supplementary.

#pagebreak(weak:true)
#small(tint:ocean)[02 #h(6pt) / #h(6pt) STRUCTURE]
#v(-3pt)
= A partition for trees with a center
<ch-structure>
We give a direct proof of the part of #link("https://arxiv.org/pdf/2606.11410v1#page=8")[Das--Reed--Skokan, Lemma 3.7] for trees with a center, including the regular tie at order $2 L - 1$. The argument below uses $L gt.eq 60 k$.

== The partition
<ch-structure-the-partition>
Let $T$ have bipartition $A\,B$ of sizes $k\,L$, $k gt.eq 2$. Root it at $c in A$ incident with more than $L\/4$ leaves. Write $L - W$ for its degree. Thus $0 lt.eq W < 3 L\/4$. Write $n = 2 L - 1 + q$, $q gt.eq 0$, with $W + q gt.eq 1$. Suppose a red-blue coloring of $K_n$ contains no monochromatic $T$. Then, after a color choice, every red degree is at most $L - 1$, and there is a partition $C\,D$ such that, with $b_v$ the number of opposite-side blue neighbors of $v$ and $b = max_v b_v$, #formula("1", $display(& \|D\|= L + r\,quad\|C\|= L - 1 + q - r lt.eq\|D\|\,#h(2em) r gt.eq 0\,quad 2 r gt.eq q - 1\,\
 & r + 1 lt.eq b_v quad\(v in C\)\,#h(2em) b lt.eq k - 1\,\
 & delta_B\(C\)\,delta_B\(D\)gt.eq L - 1 + q - b .)$) Here $delta_B$ denotes minimum internal blue degree. In particular the number of internal red neighbors at any vertex is at most $2 b$. Both sides have size $L + O\(b\)$.

Call neighbors of $c$ roots of branches. At most $k - 1$ branches are nonsingletons. There are exactly $k - 1 + W$ vertices beyond the roots. After removing the singleton branches the tree has fewer than $3 L\/4 + k$ vertices. If $c$ goes to $v$ in a color of degree $d$, the remaining leaves fit provided at most $d -\(L - W\)$ of the vertices beyond the roots have used neighbors of $v$ in that color.

== Bounding degrees
<ch-structure-bounding-degrees>
Assume first $n lt.eq 2 L + 2 k$. In each color fewer than $3 k$ vertices have degree at least $L + k - 1$. Otherwise take $3 k$ such vertices and their cut in this color. It has at least $3 k\(L - 2 k\)> k n$ edges. Peeling vertices of degree below $k$ leaves a nonempty graph of minimum degree at least $k$. Delete from $T$ all leaves in $B$. The remaining tree has at most $k - 1$ vertices in $B$ since each has a child in $A$. Embed this tree greedily in the cut with $A$ on the high-degree side. Each omitted leaf has an available neighbor at its parent until the tree is complete.

Thus in any chosen color all but fewer than $3 k$ vertices have degree at least $L - k$, by the assertion for the other color. If even one vertex has degree at least $L + k - 1$, put $c$ there and embed the nonsingleton branches greedily, using only these high minimum degree vertices. The singleton branches then fit by the count above. So every degree in either color is at most $L + k - 2$. This is impossible when $n = 2 L + 2 k$, which also disposes of larger orders by restriction. Hence all degrees lie in $\[L - k\,L + k - 2\]$.

In the rest of the proof, embed first the tree pruned of all leaves in $B$. When $W > 0$ we may also keep any one specified vertex of $B$ at distance three. This uses at most $2 k$ vertices. The deleted leaves other than neighbors of $c$ can always be put back greedily by the global degree bound since $3 L\/4 + k < L - k$. Only the count at $c$ needs checking.

== A sparse cut
<ch-structure-a-sparse-cut>
We first show there are sets $U\,V$ partitioning all but one vertex, of sizes between $L - k$ and $L + k - 2$, with at most $\(2 L + 2 k\)k$ edges of one color between them.

If some vertex $v$ has degree at least $L$ in one color, let $U$ be its neighbors in this color and $V$ its nonneighbors other than $v$. More than $k\(n - 1\)$ edges of the color between them would give a nonempty cut subgraph of minimum degree $k$ by peeling. Put $c$ at $v$, the roots of nonsingleton branches on its $U$ side, and alternate in the subgraph, using the pruned tree. All $k - 1$ other vertices of $A$ are nonneighbors of $v$ in the chosen color. Even after putting back the noncentral leaves, at most $W$ extra neighbors of $v$ are used. The singleton branches fit.

Otherwise both colors are regular of degree $m = L - 1$, $q = 0$ and $W gt.eq 1$. Take any $v$. Choose its color so the cut between its $m$ neighbors $U$ and $m$ other vertices $V$ contains at least $m^2\/2$ edges of that color. Peel as before, leaving sets $U'\,V'$ of minimum cross degree $k$ with $\|U'\|\|V'\|gt.eq m^2\/2 - 2 k m > 0.46 m^2$. In particular $\|U'\|+\|V'\|> 1.35 m$. We claim no $z in V$ has $k$ neighbors of this color inside $V'$.

Indeed choose a vertex $z_T$ of $B$ at distance three from $c$. Embed it at $z$, its parent and all its children on distinct neighbors in $V'$, and its grandparent in $U'$ adjacent to the parent\'s image. Embed $c$ at $v$. Continue with the tree pruned of leaves in $B$, retaining $z_T$ in any case. If $z in V'$ reserve it, which still uses at most $k$ positions there, counting the at most $k - 1$ images of $A - { c }$. At most $k - 1$ positions of $U'$ are needed. The remaining noncentral leaves in $B$ fit greedily by the global degree bound. At most $W - 1$ extra neighbors of $v$ are used, proving the claim by contradiction.

If $z in V - V'$, then $z$ has fewer than $k$ neighbors in $U'$. Its degree $m$ gives at least $\|U'\|+\|V'\|- m - k > k$ neighbors in $V'$, impossible. Hence $V' = V$, so every vertex of $V$ has fewer than $k$ neighbors inside $V$. By regularity fewer than $k m$ edges across the cut have the other color. This proves the sparse cut assertion.

== Orienting the vertices
<ch-structure-orienting-the-vertices>
Name the sparse color across $U\,V$ blue. On each side discard the vertices with more than $L\/6$ blue edges to the other side. This discards at most $12.2 k$ per side. Each retained set $U_0\,V_0$ has size at least $0.78 L$ since $k gt.eq 2$ and $L gt.eq 60 k$. Each retained vertex misses at most $L\/6$ red neighbors across these sets, and has at most $L\/6 + 2 k$ internal red neighbors in its original set by the global degree bound.

Suppose $v$ has red degree at least $L$. Of the two retained sets let $P$ have fewer red neighbors of $v$, and call the other $Q$. Then at least $0.78 L -\(L + k\)\/2 - 1$ vertices of $P$ are distinct from $v$ and not its red neighbors. There are at least $k$ red neighbors in $Q$, since at most $2 L + 2 k - 1 - 1.56 L$ vertices are outside the retained sets. Put the nonsingleton roots in $Q$ at such neighbors. Place the remaining $A$ vertices in the indicated subset of $P$ and the other unpruned $B$ vertices in $Q$, using red across. The set in $P$ after a single adjacency restriction has size greater than $3 k$. Restore the noncentral leaves. The singleton branches fit since only $W$ extra neighbors of $v$ could be used. Hence all red degrees are at most $L - 1$.

Now all blue degrees are at least $L - 1 + q$. No $v$ has $k$ blue neighbors in each retained set. Otherwise choose the retained set with fewer blue neighbors of $v$. Put all nonsingleton roots there in its blue neighborhood, and the rest of the pruned branches in that set outside its blue neighborhood, avoiding $v$. Keep one vertex at distance three when $W > 0$. At each step there are initially at least #formula("", $display(0.78 L -\(L + k\)\/2 - 1 -\(L\/6 + 2 k\)- 1 > 2 k)$) choices after one internal blue adjacency restriction. The roots are outside this pool. After restoring the noncentral leaves, at most $max\(0\,W - 1\)$ extra blue neighbors are used, and $W + q gt.eq 1$ suffices.

Assign each vertex to the side opposite the unique retained set where it has fewer than $k$ blue neighbors. This extends the retained sets by their internal degree bounds. For any vertex the opposite side now contains a retained set of size at least $0.78 L$ with fewer than $k$ blue neighbors. If it has at least $k$ blue neighbors in that full side, put the nonsingleton roots there. To finish inside the retained set we need that even the newly assigned roots have many internal blue neighbors there. Each has at most $k$ blue neighbors in the other retained set and degree at least $L - 1$, so has at least $L - 1 - k -\(2 L + 2 k - 1 - 1.56 L\)> 0.5 L$ blue neighbors in its own retained set. Thus the pruned branches fit outside the blue neighborhood after their roots, and the same leaf count applies. Thus $b < k$. Ordering the sides by size and subtracting the cross degrees from the blue degrees proves (1). The internal red degree on the larger side is at most $b + r - q$, on the smaller at most $b - r - 1$. $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[03 #h(6pt) / #h(6pt) BRANCHES]
#v(-3pt)
= How a large degree forces a particular branch
<ch-branches>
Use #link(<ch-structure-the-partition>)[the partition] for an avoiding coloring, with $L gt.eq 60 k$, $k gt.eq 2$, $W + q gt.eq 1$. Let $P$ be its bipartite graph of blue crossing edges. Write $e = e\(P\)$, $b = Delta\(P\)$ and $d = min_(v in C) b_v$. The $W$ vertices in $B$ not adjacent to $c$ will be called distant vertices. A branch is complex if it has a distant vertex. Let $h$ count these branches, and let $H$ be their total number of vertices in $A$. Each nonsingleton branch that is not complex consists of a root and some positive number of children. List these numbers in decreasing order $s_1 gt.eq s_2 gt.eq dots.h.c$. They sum to $k - 1 - H$.

== Red placements
<ch-branches-red-placements>
We have #formula("1", $display(h < d - r .)$) Indeed put $c$ at a minimizing $v in C$. The targets are the $d$ blue neighbors of $v$ in $D$. Placing $d - r$ distant vertices on distinct targets suffices, using red across the partition. Then even if all other vertices of $B$ use red neighbors of $v$, its leaves fit. In each complex branch we can put one vertex at distance three on a prescribed target. Use a root in $D$ outside the targets and an image in $C$ of its child red-adjacent to the root and target. All such choices can be made disjointly by the cross degree bounds. Finish the tree pruned of $B$-leaves, retaining the specified vertices, then the noncentral leaves in $B$, and finally the leaves at $c$. Fewer than $3 L\/4 + k$ vertices are used before the last step.

Now take $W lt.eq k$. Put $lambda = 2 b\/L$. In each branch process the parents in $A - { c }$ in ancestral order. Each time put the parent at an unused red neighbor in $C$ of the preceding vertex in $D$. Of at least $L\/2$ candidates some vertex misses at most a $lambda$ fraction of the remaining targets by averaging. Use as many remaining targets as possible for the children of this parent. Any other children and the roots of nonsingleton branches go to fresh vertices outside the targets. These choices are possible since before the final leaves only $O\(k\)$ vertices are used, at most $3 k$. If not all children fit on targets at some step, the number of remaining targets drops to at most $lambda$ times its previous value. Call this a loss. We must finish with at least $r + 1$ targets still unused.

If $W gt.eq 2 d$, put the $ceil.l h\/2 ceil.r$ complex branches with most distant vertices first. A loss occurs there, leaving at most $lambda d$ targets. Each further complex branch takes at least one while targets remain. Hence #formula("2", $display(floor.l h\/2 floor.r < lambda d\,#h(2em) b - h gt.eq b\/2 .)$) For the last inequality use $h lt.eq 1 + 2 lambda d$, $lambda lt.eq 1\/30$ and (1) for $b lt.eq 2$.

== A parent carrying most children
<ch-branches-a-parent-carrying-most-children>
With $2 d lt.eq W lt.eq k$, suppose #formula("3", $display(lambda^2 d < r + 1 .)$) There can be at most one loss. Thus some $u in A - { c }$ has at least $W - d + 1$ children in $B$. More precisely it has at least $W - d + r + 1$ since at most $d - r - 1$ targets are used.

For a side $X$ with opposite side $Y$ of size $L + j$, $j gt.eq 0$, every $v in X$ of crossing degree at most $W - d + 1$ and every $w in X - { v }$ have at least $j + 1$ common neighbors in $P$. Otherwise use $v\,w$ for $c\,u$. Place $max\(0\,b_v - j\)$ children of $u$ at blue neighbors of $v$ in $Y$ red-adjacent to $w$. Embed the path linking $c\,u$ by red edges across the cut, with a common red neighbor at the last step. Extend greedily across the cut with the leaves at $c$ last, as in (1). In particular for a minimizing $v$ in $C$, #formula("4", $display(d b gt.eq\(\|C\|- 1\)\(r + 1\).)$)

== Blue placements
<ch-branches-blue-placements>
Put the center at a vertex of maximum crossing degree $b$. Send the roots of all complex branches across, and fill the remaining $b - h$ slots with roots of the largest simple branches, padding with leaves if necessary. This is possible by (1). We can put the whole of these branches on the opposite side. Indeed fewer than $3 L\/4 + k + b$ vertices are needed there. After reserving the roots, internal blue minimum degree suffices for greedy extension.

If the number sent across, including roots, reaches $k + b - q$, the whole remaining tree has at most $L - b + q$ vertices, so fits at home by (1) of STRUCTURE. In particular $W gt.eq k$ is impossible. If all nonsingleton branches went across, the number sent would be $b + W + k - 1 gt.eq k + b - q$. Thus there are more than $b - h$ simple branches. Write $y = k - W$. We have #formula("5", $display(H + sum_(i lt.eq b - h) s_i < y - q\,#h(2em) b < y - q .)$) The second inequality uses $H gt.eq h$. In particular these arguments prove Burr\'s formula in the center case when $Delta\(T\)lt.eq L - k$. The lower bound follows by coloring two cliques of order $L - 1$ blue and their cut red.

== The number of crossing edges
<ch-branches-the-number-of-crossing-edges>
Suppose $W gt.eq 2 d$. Then #formula("6", $display(e lt.eq 6 y b + 2 y\(L + b\)\/b .)$) Keep the blue placement of the $b$ roots, postponing all their descendants. The remaining simple branches have $s_i lt.eq 2 y\/b$ by (2), (5). We try to put another #formula("", $display(a = y - q - H - sum_(i lt.eq b - h) s_i)$) children across, using the remaining simple roots at home. There are enough children since $W + q gt.eq 1$. Repeatedly place one root at an unused internal blue neighbor of the center with enough unused crossing neighbors for its children (or just the number still needed). Stop upon reaching $a$. Success would give a blue copy by the same size count. To see this with prescribed images, the home vertices already placed form a connected subtree. Extend this subtree greedily at home, including any unused children of the last root. Across the cut the placed children have no descendants, so the deferred branches also extend.

At failure, at most $1 + 2 b + y$ home vertices are ineligible for the next root by internal red edges or prior use. At most $b + y$ opposite vertices have been used. Each accounts for at most $b$ edges. All other edges number at most $2 y\(L + b\)\/b$ since the home side has size at most $L + b$. This proves (6).

== A second bound at the smaller side
<ch-branches-a-second-bound-at-the-smaller-side>
For $W lt.eq k$ we also have #formula("7", $display(d < 3 k^2\/L + sqrt(k) .)$) Put $c$ at a minimizing vertex in $C$. Use its $d$ blue neighbors in $D$ for the roots with the most immediate children, including singleton roots if needed. Each remaining root has at most $\(k - 1\)\/\(d + 1\)$ children. Place the remaining nonsingleton roots one by one at fresh blue neighbors in $C$, sending all their immediate children to $D$. At each step at most $2 k$ used vertices in $D$ account for at most $2 k^2$ edges from at least $L - 3 k$ eligible vertices in $C$. Some eligible vertex has at least $d - 3 k^2\/L$ unused neighbors in $P$, sufficient if (7) fails. All unplaced descendants then fit greedily in $D$. At home only leaves are left and the $L - 1 + q - d$ internal blue degree suffices because $W + q gt.eq 1$. This contradiction proves (7).

#pagebreak(weak:true)
#small(tint:ocean)[04 #h(6pt) / #h(6pt) NOCENTER]
#v(-3pt)
= Trees without a center
<ch-nocenter>
Let $L gt.eq 60 k$, $k gt.eq 2$. Let $T$ be a tree of parts $A\,B$ with $\|A\|= k\,\|B\|= L$. If no vertex has more than $L\/4$ leaf neighbors, then $R\(T\)= 2 L - 1$. We adapt the pairing argument in #link("https://arxiv.org/pdf/2606.11410v1#page=8")[Das--Reed--Skokan, §3]. Two large sets suffice for assigning parents of leaves. The leaves themselves can use their parents\' entire neighborhoods.

== A cut with two large subsets
<ch-nocenter-a-cut-with-two-large-subsets>
Assume an avoiding coloring on $2 L - 1$ vertices. In each color, fewer than $3 k$ vertices have degree at least $L + k - 1$. Otherwise their cut from a set of $3 k$ such vertices has at least $3 k\(L - 2 k\)> k\(2 L - 1\)$ edges of that color. Peeling gives a nonempty subgraph of minimum degree $k$ on the cut. Prune the leaves in $B$ from $T$. The $j$ unpruned vertices in $B$ satisfy $j lt.eq k - 1$, since $sum_(b in B)\(deg\(b\)- 1\)= k - 1$. Embed the remaining tree greedily with $A$ on the high-degree side, and put back the leaves greedily.

Take the set $G$ of vertices of red degree at least $L - k$. Fewer than $3 k$ vertices are missing. Pair consecutive elements of $A$ listed by decreasing number of pruned leaves, leaving a last singleton if needed. Say $v\,w in G$ are close if #formula("", $display(\|N_R\(v\)union N_R\(w\)\|< L + k .)$) Some $v in G$ has more than $L - 6 k$ close vertices in $G$. Indeed otherwise embed the pruned tree in red in $G$ greedily. Whenever both members of a pair would have been placed, insist their images are not close. There are more than $L - k - 3 k - 2 k = L - 6 k$ available choices before this restriction. Hall\'s theorem now restores all leaves. For a set of parents including a full pair, the union of neighborhoods has size at least $L + k$ before removing the $k + j$ occupied positions. For a nonempty set with no full pair, demand is at most $\(L + L\/4\)\/2$ by alternating the ordered weights. Any one neighborhood has at least $L - k -\(k + j\)$ free positions.

Let $U = N_R\(v\)$ and $Y$ be the close vertices. Both colors at each $y in Y$ have degree at least $L - k - 1$. Such a vertex misses at most $2 k$ in red in $U$ and has at most $2 k$ red neighbors outside it. Thus $a =\|Y inter U\|$, $b =\|Y - U\|$ satisfy $\(a - 2 k\)b lt.eq 2 k a$, by counting edges between the sets. One is at most $4 k$. Let $P$ be the larger set and $X$ the full opposite side of the cut $\(U\,overline(U)\)$. Swap colors if $P subset U$. Then $\|P\|> L - 10 k$, $\|X\|gt.eq L - k$, and each $p in P$ has at most $2 k$ internal red neighbors in $P$ and at most $2 k$ blue neighbors in $X$.

From $X$ discard vertices of degree at least $L + k - 1$ in either color and vertices having fewer than $L\/3$ red neighbors in $P$. The remaining set $Q$ has size at least $L - 11 k$, since the number discarded is at most #formula("", $display(6 k + frac(2 k\|P\|, \|P\|- L\/3) lt.eq 10 k .)$) Each vertex of $P\,Q$ has both degrees at least $L - k - 1$. Every vertex in either has at least $L\/3$ red neighbors in the other.

== Splitting at the centroid
<ch-nocenter-splitting-at-the-centroid>
Choose a centroid $s$ of $T$, so each component of $T - s$ has order at most $\(L + k\)\/2$. Such a vertex exists by moving towards any larger component until none remains. It survives pruning. There are at most $k$ branches at $s$ in the pruned tree. Give each branch weight equal to the number of deleted leaves whose parent is in that branch. These weights sum to $S gt.eq 3 L\/4 - j$, and each is at most $\(L + k\)\/2$. Divide the branches into two groups so that each has weight at least #formula("", $display(h = L\/4 - 3 k\/2 gt.eq 13 k .)$) Indeed $S gt.eq 3 h$ and no weight exceeds $S - h$. Take a single weight at least $h$ if one exists, and otherwise take a shortest prefix of weight at least $h$.

In any embedding of the pruned tree in one color, the following conditions suffice to restore the leaves.

- The image of $s$ has degree at least $L\/3$ in that color.
- Each parent of deleted leaves other than $s$ has image of degree at least $L - 12 k$.
- For every two such parents from different groups, the union of the neighborhoods of their images has size at least $L + k$.

Indeed the demand at $s$ alone is at most $L\/4$, which fits since $L\/3 -\(k + j\)gt.eq L\/4$. A set of parents meeting both groups can access at least $L - j$ free vertices. A set with some noncentral parent but missing one group needs at most $L - j - h$ positions and has at least $L - 12 k -\(k + j\)$. These are Hall\'s inequalities.

== Extending the cut
<ch-nocenter-extending-the-cut>
No vertex can have at least $L\/3$ red neighbors in one of $P\,Q$ and at least $k$ in the other. Otherwise put $s$ there, place the two groups of branch roots on their respective sides, and grow the pruned branches across the cut. All noncentral parents in one group belong to $A$, so they lie in a single set, opposite that for the other group. A parent in $P$ and one in $Q$ have neighborhood union of size at least #formula("", $display(L - k - 1 + L\/3 - 2 k gt.eq L + k\,)$) by counting extra neighbors in $P$. The preceding Hall test gives the contradiction. In particular internal red degrees in $P\,Q$ are less than $k$.

The analogous blue configuration is also impossible. Grow the branches internally in $P\,Q$, so the two groups of parents again lie in different sets. Counting extra blue neighbors in $Q$ gives at least $L - k - 1 +\|Q\|- 3 k gt.eq L + k$ in the union. This works because each vertex of $P$ has at most $2 k$ blue neighbors in $Q$.

For any vertex, one color appears at least $L\/3$ times into $P$ since $\(\|P\|- 1\)\/2 gt.eq L\/3$. That color appears fewer than $k$ times into $Q$. Thus the other appears at least $L\/3$ times into $Q$ and fewer than $k$ times into $P$. Assign the vertex to the side into whose retained set it sees blue abundantly. This extends the partition of $P\,Q$. Every vertex now has at least $L - 12 k$ blue neighbors in its own retained set and as many red in the opposite one.

Repeat the two mixed-neighborhood exclusions for the full sides. We can place the branch roots anywhere on the prescribed sides and grow all subsequent vertices in $P\,Q$. Two parents from different groups have at least $2\(L - 12 k\)$ neighbors in their union using disjoint retained sets. Hence every internal red and every crossing blue degree is less than $k$.

== The largest branches
<ch-nocenter-the-largest-branches>
Write $C\,D$ for the sides in increasing order of size, $d$ for the maximum crossing blue degree, and $a$ for the maximum internal red degree. If $\|D\|gt.eq L + d$, greedy red embedding across the cut with $A$ in $C$ works. Indeed $\|C\|gt.eq\|P\|$ or $\|C\|gt.eq\|Q\|$, so the degrees toward $C$ also suffice. Otherwise $\|C\|gt.eq L - d$ and $d gt.eq 1$. Each side has internal blue minimum degree at least $L - d - a - 1$.

Use the branches at $s$ in the #strong[original] tree. If the largest $d$ of them (or all if fewer) have total order at least $m = k + d + a$, take a shortest such prefix. Its total is at most $m - 1 +\(L + k\)\/2 lt.eq L - d - a$. Put $s$ at a vertex of crossing blue degree $d$, send the roots of the prefix across, and finish the branches internally on each side. Both sides receive at most $L - d - a$ vertices.

Otherwise embed the pruned tree in red across the cut with $A$ in $C$. Any set of at most $d$ parents supports at most $L\/4 + m$ deleted leaves. Except for $s$ they lie in at most $d$ original branches, and even their entire branches have fewer than $m$ vertices. Any one parent has at least $L - d - j$ free neighbors in $D$, which suffices. More than $d$ parents cover all of $D$ by the crossing degree bound. Hall\'s theorem finishes the embedding. This final contradiction proves the upper bound. Two blue cliques of size $L - 1$ and a red cut give the reverse inequality. $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[05 #h(6pt) / #h(6pt) DESIGN]
#v(-3pt)
= A one-sided design
<ch-design>
Here $L gt.eq 2 k$, $1 lt.eq x lt.eq k$, $k gt.eq 2$. Use $W = k - x$, let $z gt.eq 1$ be the desired integral excess, and put $q = z - 1$.

== The covering construction
<ch-design-the-covering-construction>
Suppose there are $a lt.eq L + q$ subsets of an $\(L - 1\)$-set covering every pair at least $z$ times. Repeated subsets are allowed. Let $b$ bound the size of each subset and the number of subsets containing each element. If #formula("1", $display(2 b + a + q < x\,)$) then some tree with parts $k\,L$ and maximum degree exactly $L - k + x$ has Ramsey number at least $2 L - 1 + z$.

Use the tree from #link("https://arxiv.org/pdf/2606.11410v1#page=6")[Das--Reed--Skokan, Proposition 2.2]. A vertex $c$ has $L - W$ neighbors. Give $k - 1$ of them one child each. Give one of these children $u$ a further $W$ children. Thus $c\,u$ together see the entire part of size $L$. The maximum degree is $max\(L - W\,W + 1\,2\)= L - W$.

Take blue cliques on $C\,D$ of sizes $L - 1\,L + q$. Identify $C$ with the ground set and use one vertex of $D$ for each subset, making its crossing edges to the subset blue. All other crossing edges are red. This is a coloring of order $2 L - 2 + z$. In a red copy $c\,u$ must be in $C$ by bipartiteness, but they have at least $z$ common blue neighbors in $D$, leaving at most $L - 1$ positions.

In a blue copy at most $b$ neighbors of $c$ change sides from $c$, and they have at most $b$ children. Every other child changing sides from $c$ uses a crossing edge from a neighbor of $c$ on its own side. These edges form a matching, of size at most $a$ since the selected vertices of $D$ cover all crossing blue edges. Even allowing all $W$ children of $u$ on the other side, the copy reaches at most $L + q + 2 b + a + W < L + k$ vertices. This proves the claim.

== The constant three
<ch-design-the-constant-three>
For $z = o\(L\)$, let $s =\(z L^2\)^(1\/3)$. For every fixed $epsilon.alt > 0$, (1) can be met when $x gt.eq\(3 + epsilon.alt\)s$ and $L$ is sufficiently large. Choose a prime $p tilde.op L\/s$ by the prime number theorem. Partition $C$ as evenly as possible among the $p^2$ points of the affine plane over $bb(F)_p$. For each of its $p\(p + 1\)$ lines use $z$ copies of the union of its point classes. Explicitly the lines are $i = a$ and $j = a i + b$. Distinct points lie on a unique common line by division in the field. Equal labels share all $p + 1$ lines through that label. Thus we may take #formula("", $display(a = z p\(p + 1\)tilde.op s\,#h(2em) b = max {z \( p + 1 \) \, med p ⌈frac(L - 1, p^2)⌉} tilde.op s .)$) Indeed $p\/s tilde.op L\/s^2 arrow.r 0$ and $z p\/s tilde.op s\/L arrow.r 0$. Also $q = o\(s\)$. The condition $a lt.eq L + q$ holds and (1) follows. There is no probabilistic exception at $z = 1$.

== A bound when x is linear
<ch-design-a-bound-when-x-is-linear>
One may always take $z = floor.l x^3\/\(512 L^2\)floor.r$ when this is positive and $L$ is sufficiently large. Indeed $4 L\/x gt.eq 8$ and a prime $4 L\/x lt.eq p lt.eq 8 L\/x$ exists by Bertrand\'s postulate (apply it to $floor.l 4 L\/x floor.r$ if necessary). Then #formula("", $display(a = z p\(p + 1\)lt.eq 9 x\/64\,#h(2em) q lt.eq x\/2048\,#h(2em) b lt.eq x\/4 + 8 L\/x)$) for $x lt.eq L\/2$, by the same formulas. Here $8 L\/x = o\(x\)$ uniformly since $x gt.eq 8 L^(2\/3)$. This again gives (1). The constant is chosen for convenience. For large $x$ the advantage over the earlier random construction is in the asymptotic constant above and the lack of a logarithmic restriction.

#pagebreak(weak:true)
#small(tint:ocean)[06 #h(6pt) / #h(6pt) SHARP]
#v(-3pt)
= The leading constant
<ch-sharp>
In asymptotic statements $lt.double$ and $gt.double$ below denote little-oh comparisons. Let $z$ be a positive integer, $z = o\(L\)$, and put #formula("", $display(s =\(z L^2\)^(1\/3) .)$) An avoiding coloring of order $2 L - 2 + z$ witnesses Ramsey excess at least $z$ over $2 L - 1$. Thus $q = z - 1$ in the earlier notation.

== Upper bound in the presence of a center
<ch-sharp-upper-bound-in-the-presence-of-a-center>
Let $L arrow.r oo$, $L gt.eq 60 k$ and suppose such a coloring avoids a tree with a center $c$ as in #link(<ch-structure>)[the partition]. Write $deg\(c\)= L - W$, $y = k - W$. If #formula("", $display(W gt.double s^2\/L\,)$) then necessarily #formula("1", $display(y gt.eq\(3 - o\(1\)\)s .)$) The assertion is uniform in the sequential sense. In particular, one may test excess one, or let the required excess grow. We give the proof for $y lt.eq 4 s$, as this suffices for (1).

== Locating the large parent
<ch-sharp-locating-the-large-parent>
Use #link(<ch-branches>)[the branch bounds], with $P\,e\,b\,d\,h\,H$ as there. By (5) of that argument $W < k$ and $b < y lt.eq 4 s$. We have $W gt.eq 2 d$ eventually. This is immediate for $k > 12 s$. For $k lt.eq 12 s$ use (7) there, since $sqrt(s) lt.eq s^2\/L$.

First $b = Omega\(s\)$. Otherwise pass to a subsequence with $b = o\(s\)$. Then #formula("", $display(\(2 b\/L\)^2 d = o\(z\)< r + 1\,)$) where $r + 1 gt.eq z\/2$. Equations (4) and (6) of BRANCHES give #formula("", $display(\(\|C\|- 1\)\|C\|\(r + 1\)lt.eq e b quad upright("and") quad e b = O\(s b^2 + s L\)= o\(s^3\).)$) The first inequality uses $e gt.eq\|C\|d$. Since $\|C\|tilde.op L$ and $s^3 = z L^2$, this is impossible.

Therefore $b = Theta\(s\)$. By (6) and (2) of BRANCHES, #formula("2", $display(e = O\(s^2\)\,#h(2em) r + 1 lt.eq d = O\(s^2\/L\)\,#h(2em) h = o\(s\).)$) Now $\(2 b\/L\)^2 d = O\(s^4\/L^3\)= o\(z\)$ even with this larger $b$. #link(<ch-branches-a-parent-carrying-most-children>)[The large parent] $u$ has at least $W - d + 1 tilde.op W$ children. Its branch contains at most $H lt.eq y = O\(s\)$ vertices of $A$ and at most $W + 1$ of $B$.

== Internal red edges
<ch-sharp-internal-red-edges>
In each side $X$, every nonempty subgraph of the internal red graph has minimum degree $o\(s\)$, uniformly in the subgraph. Choose $v in X$ with $b_v = O\(s^2\/L\)$ by (2). Write $Y$ for the opposite side. Put #formula("", $display(m = b_v + max\(0\,L -\|Y\|\)= O\(s^2\/L\)= o\(W\).)$) If $m = 0$, the ordinary red embedding across the cut with center $v$ succeeds. Otherwise take $m$ children of $u$ with the smallest descendant subtrees, counting each child in its subtree. Their total size is at most #formula("", $display(frac(m\(W + 1 + H\), W - d + 1) = o\(s\).)$) An internal red subgraph of minimum degree at least $epsilon.alt s$, for any fixed $epsilon.alt > 0$, would accommodate $u$ and all these subtrees after deletion of $v$. Join the images of $c\,u$ by a red path of the prescribed even length across the cut, avoiding the used vertices. All distances are positive and the last two edges can use a common red neighbor. Embed the remaining vertices across the cut greedily, leaving the leaves at $c$ to the end. At most $L - m$ positions in $Y$ are needed in all, and $v$ has at least that many red neighbors there. Before that last step there are at most $3 k$ vertices placed. This contradiction proves the assertion.

Consequently on each subset $S$ of a side there are at most $alpha s\|S\|$ internal red edges, where $alpha = o\(1\)$ works for both sides. Indeed peel a minimum degree vertex repeatedly. Individual internal red degrees could still be large. The proof below explicitly allows them.

== Counting pairs
<ch-sharp-counting-pairs>
Choose a number $tau arrow.r 0$ sufficiently slowly that #formula("", $display(s\/L = o\(tau\)\,#h(2em) alpha = o\(tau\)\,#h(2em) tau s arrow.r oo .)$) Call a vertex large if $b_v gt.eq tau s$ and small otherwise. There are $O\(s\/tau\)= o\(L\)$ large vertices. All but $o\(L\)$ vertices have $b_v lt.eq W - d + 1$ by (2). On each side retain as a set $F_X$ all small vertices with this latter bound. For $X = C\,D$ respectively, put #formula("", $display(g_C = r + 1\,#h(2em) g_D = max\(0\,q - r\)\,#h(2em) g_C + g_D gt.eq z .)$) Each pair in $F_X$ has at least $g_X$ common crossing neighbors by the large parent. In particular the total number of ordered pairs with a common crossing neighbor, counted with multiplicities and on both sides, is at least $\(1 - o\(1\)\)s^3$. The same lower bound survives deletion of $o\(L\)$ vertices from the sets $F_X$.

Call a large vertex exceptional if it has more than $eta s$ internal red neighbors among large vertices, where $eta arrow.r 0$ slowly enough that $alpha\/\(tau eta\)= o\(1\)$. There are $o\(s\)$ exceptions, by the internal red bound. As common neighbors their contribution to the count is $o\(s\)b^2 = o\(s^3\)$. Small common neighbors contribute at most $2 tau s e = o\(s^3\)$. Let #formula("", $display(t = max { upright("number of small crossing neighbors of ") v : v upright(" large and nonexceptional") } .)$) Then $t = Theta\(s\)$ since all remaining contributions are at most $2 t e$. More generally, after the above deletions at least $\(1 - o\(1\)\)s^3\/t^2$ nonexceptional large vertices are needed to account for the pairs if the contribution of all others is $o\(s^3\)$.

== Counting vertices in a blue embedding
<ch-sharp-counting-vertices-in-a-blue-embedding>
Choose $v$ attaining $t$, put $c$ at $v$ and write $D_0 = b_v$, $a$ for the number of its internal red neighbors. Call its side home and the other side away. Then $t lt.eq D_0 lt.eq b$ and $a lt.eq 2 b$. Reserve all $D_0$ crossing neighbors for branch roots. They include exactly $D_0 - t$ large vertices. Send across the $h$ complex branches and the $D_0 - h$ largest simple branches. Their nonsingleton roots are available by (5) of BRANCHES and $h = o\(s\)$. Hold back their descendants for now. Counting them in advance there will be at least #formula("", $display(W + 2 D_0)$) vertices away. The remaining simple branches have a bounded number of children each by (5), since $D_0 - h = Omega\(s\)$.

Place successive remaining simple roots on fresh internal blue neighbors of $v$, each time sending all their children away by edges of $P$ between a large and a small vertex. Use only fresh vertices. If all simple branches are exhausted, the total away is $D_0 + W + k - 1 gt.eq D_0 + k - q$, so the remaining leaves at $c$ fit. The deferred branches fit greedily inside the away side since their roots are already there and the total number going away is at most $D_0 + W + k - 1 lt.eq 3 k$.

Suppose the process stops for lack of a choice. Let $p$ be the number of children sent in this process. Write $N$ for the full number going away, including deferred descendants. We have #formula("3", $display(N gt.eq W + 2 D_0 + p .)$) In an avoiding coloring we must have #formula("4", $display(N < k + L -\|upright("home")\|.)$) Here is why the potentially large number $a$ does not have to be added to the right side. There remain $R = D_0 + W + k - 1 - N$ simple children. Prescribe $min\(R\,a\)$ of them at distinct internal red neighbors of $v$, which are all still free. Each remaining root can be placed in the internal blue neighborhood of $v$ adjacent in blue to its prescribed children. Each child rules out $O\(b\)= o\(L\)$ positions and there are only boundedly many per root. At most $3 k$ positions have been used before placing the final central leaves. Put any unprescribed children at fresh internal blue neighbors of their parents in the blue neighborhood of $v$ as well. This is possible by the same degree bounds. If $R lt.eq a$, only the roots have used blue neighbors of $v$, and the leaves fit by $W + q gt.eq 1$. If $R > a$, all $a$ internal red neighbors are occupied. The leaves now fit whenever the total at home is at most $\|upright("home")\|$. This proves (4).

It follows that $p = O\(s\)$ and at most $p$ home roots were used by the process, since $\|upright("home")\|= L + O\(s^2\/L\)$. Moreover #formula("5", $display(2 D_0 + p lt.eq y + o\(s\).)$)

== Accounting for the crossing neighbors
<ch-sharp-accounting-for-the-crossing-neighbors>
Delete from the two sets $F_X$ the vertices used so far, including the reserved roots but excluding their deferred descendants. Also delete all internal red neighbors of $v$. Only $O\(s\)= o\(L\)$ vertices were deleted.

Count the large vertices which are no longer available, either as home roots or as away children. There are at most #formula("6", $display(D_0 - t + p + o\(s\).)$) Indeed the reserved roots include $D_0 - t$ large vertices. Each of the $p$ crossing edges used in the process accounts for just one large endpoint, even allowing the same root on several edges. The center $v$ is nonexceptional, so together with its large internal red neighbors it costs $o\(s\)$ more.

The available large vertices account for $o\(s^3\)$ ordered pairs of remaining vertices of $F_C\,F_D$. For if the next branch has $ell = O\(1\)$ children, every available home vertex has fewer than $ell$ available crossing neighbors of the other size type, by failure of the process. Thus the number of edges between available large vertices and the remaining sets of small vertices is $O\(L\)$, in #strong[both] orientations combined. The contribution to pair counts is at most $O\(L b\)= o\(s^3\)$. Small and exceptional common neighbors also contribute $o\(s^3\)$ as before. Each remaining common neighbor contributes at most $t^2$. Hence #formula("", $display(D_0 - t + p med gt.eq med\(1 - o\(1\)\)s^3\/t^2 .)$) Combining this with (5) and $D_0 gt.eq t$ gives #formula("", $display(y gt.eq 2 t + s^3\/t^2 - o\(s\)gt.eq 3 s - o\(s\)\,)$) proving (1). The last inequality is arithmetic-geometric mean applied to $t\,t\,s^3\/t^2$. $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[07 #h(6pt) / #h(6pt) ENDPOINT]
#v(-3pt)
= The endpoint near degree L
<ch-endpoint>
Let $k arrow.r oo$, $k = o\(L\)$, and write #formula("", $display(S = max { sqrt(k)\,k^2\/L }\,#h(2em) F = max { 2 sqrt(k)\,k^2\/\(4 L\)} .)$) As in #link(<ch-sharp>)[the leading constant proof] let $z = o\(L\)$ be a positive integer, $q = z - 1$, $s =\(z L^2\)^(1\/3)$. Suppose a coloring of order $2 L - 2 + z$ avoids a tree with parts $k\,L$, center $c$ of degree $L - W$ and $W + q gt.eq 1$. Use $P\,e\,h\,H\,b\,d\,r$ from #link(<ch-branches>)[the branch argument].

== Dichotomy
<ch-endpoint-dichotomy>
Suppose $k = O\(s\)$ and $W = O\(s^2\/L\)$. For each fixed $epsilon.alt > 0$ and all sufficiently large parameters along any such sequence, either #formula("1", $display(2 W + z lt.eq\(1 + epsilon.alt\)F #h(2em) upright("or") #h(2em) k - W gt.eq\(3 - epsilon.alt\)s .)$) We prove this by assuming both inequalities fail. We can always take further subsequences. Write #formula("", $display(j_C = r\,quad j_D = q - r - 1\,#h(2em) g_X = max\(0\,j_X + 1\).)$) The side opposite $X$ has size $L + j_X$. In particular $g_C + g_D gt.eq z$ and $g_C gt.eq z\/2$.

== Using a reserved parent
<ch-endpoint-using-a-reserved-parent>
Here is an observation valid in #link(<ch-structure>)[the partition] whenever $0 lt.eq W lt.eq k$. Take $v$ in a side $X$ with $j_X gt.eq 0$. If #formula("2", $display(b_v - j_X lt.eq\(1 - lambda\)W\,#h(2em) lambda = 2 b\/L\,)$) then every $w in X - { v }$ has at least $g_X$ common neighbors with $v$ in $P$.

Indeed otherwise put $c$ at $v$ and choose $a = max\(0\,b_v - j_X\)$ targets among the blue neighbors of $v$ across the cut which are red neighbors of $w$. If $a = 0$, embed greedily in red across the cut with leaves at $c$ last. Otherwise follow #link(<ch-branches-red-placements>)[the red placements], keeping $w$ in reserve and every image of $B$ red-adjacent to $w$ until the reserve is used. This costs at most $b$ further exclusions per choice of a nontarget in the opposite side, and just one in $X$. A parent with at least as many children as remaining targets can now go to $w$ and finish the coverage.

If there is no such step, each loss takes a remaining count $t$ down to $t' lt.eq lambda t$ and wastes fewer than $t'$ child positions since the parent had fewer than $t$ children. Thus at failure #formula("", $display(W lt.eq a - 1 + lambda a\/\(1 - lambda\)< a\/\(1 - lambda\)\,)$) contradicting (2). Coverage permits the remaining red embedding as before.

== Reducing to many crossing edges
<ch-endpoint-reducing-to-many-crossing-edges>
We have $W < k$ by (5) of BRANCHES. In its last estimate (7), the used targets cost at most $2 k b$ incidences. Consequently #formula("3", $display(r + 1 lt.eq d < sqrt(k) + 3 k b\/L\,#h(2em) z lt.eq 2 d .)$) If $\(2 b\/L\)d < r + 1$, then #formula("4", $display(d > W + r .)$) Indeed if $d lt.eq W + r$, the first loss of the red placements at a minimizing vertex in $C$ would leave at most $r$ uncovered targets, while without a loss at most $d - W lt.eq r$ remain. Either gives a red embedding.

The hypothesis $k = O\(s\)$ gives $k S = O\(z L\)$ since $k^(3\/2) = O\(sqrt(z) L\)$ and $k^3\/L = O\(z L\)$. So if $b = o\(k\)$ then (4) holds and $2 W + z lt.eq 2 d lt.eq 2 sqrt(k) + o\(S\)$, impossible. Hence $b = Theta\(k\)$. Also $W = O\(S\)$. For $k = o\(s\)$ this follows from (4), since $k S = o\(z L\)$. For $k = Theta\(s\)$ use $W = O\(s^2\/L\)$. In particular $h lt.eq W = o\(k\)$.

We record the following blue packing rule. Use any center $v$ with crossing degree $D_0 = Theta\(k\)$. Send all complex branches and the $D_0 - h$ largest simple ones across, reserving all $D_0$ opposite blue neighbors for their roots. This is possible by (5) of BRANCHES. The remaining simple branches have bounded sizes. Use any specified subset of the crossing edges to try to send their children across one branch at a time, keeping the roots at home. As in #link(<ch-sharp-counting-vertices-in-a-blue-embedding>)[the blue embedding] postpone the descendants of reserved roots. All choices are made disjointly. We must stop for lack of an eligible root, and after sending $p$ additional children we have #formula("5", $display(2 D_0 + H + p lt.eq k + o\(k\).)$) Indeed the number going away is at least $W + 2 D_0 + H - h + p$. At failure it is below $k + L -\|upright("home")\|$. For clarity, all unused internal red neighbors of the center can be filled with remaining simple children, or all those children can be put there if fewer. Assign the children first and then choose each root at a common blue neighbor of its bounded group and the center. Each adjacency costs $O\(k\)= o\(L\)$ positions. Any other children fit greedily. In the first case only the total home order limits the last central leaves. In the second $W + q gt.eq 1$ suffices. The deferred branches fit since their roots are reserved and only $O\(k\)$ positions are required across the cut.

Using all crossing edges at a maximum-degree center now gives #formula("6", $display(e = O\(k^2 + L\).)$) At most $O\(k\)$ excluded vertices cost $O\(k^2\)$ edges and each eligible home vertex has bounded remaining degree. If $k = o\(L^(2\/3)\)$, then $k = o\(s\)$ so (4) holds. It gives $e gt.eq\|C\|\(W + r + 1\)= Omega\(L S\)$ by failure of (1), contradicting (6). Therefore we can assume #formula("7", $display(k = Omega\(L^(2\/3)\)\,#h(2em) S = Theta\(k^2\/L\)\,quad e = O\(k^2\)\,quad L = o\(k^2\).)$)

== Moving the distant vertices into the home side
<ch-endpoint-moving-the-distant-vertices-into-the-home-side>
Choose $tau arrow.r 0$ so slowly that $S = o\(tau k\)$. Call vertices large if $b_v gt.eq tau k$ and small otherwise. The large set has size $O\(k\/tau\)= o\(L\)$. Write $t_v$ for the number of small crossing neighbors of $v$.

We say that $X$ has room if #formula("8", $display(b_v lt.eq W + j_X quad upright("for some ") v in X .)$) That vertex can see $L - W$ red neighbors across the cut. If $X$ has room, then all but $o\(k\)$ large vertices in $X$ have at most $H + o\(k\)$ internal red neighbors #strong[among the large vertices]. We prove that for each fixed $rho > 0$ fewer than $rho k$ vertices can exceed $H + rho k$. This implies the assertion by letting $rho$ decrease slowly.

Suppose otherwise. Use (8) and put $c$ at $v$. The vertex $v$ is small since $W +\|j_X\|= O\(S\)$. We will place all $W$ distant vertices inside $X$ using internal red edges. Reserve the roots of the nonsingleton branches across the cut at distinct red neighbors of $v$, each of crossing degree $O\(S\)$ in $P$. There are enough choices by (7) and averaging over that side, since only $O\(S\)$ nonneighbors and $O\(k\)$ used positions are forbidden.

To see how to embed inside $X$, take a bipartite graph with the at least $rho k$ indicated vertices on the $B$ side and a copy of the large set of $X$ on the $A$ side. Use internal red edges for incidence. Initially this has at least $rho^2 k^2$ edges and $O\(k\/tau\)$ vertices, so peeling gives a nonempty subgraph of minimum degree at least $c_rho tau k$ for some fixed $c_rho > 0$. Inside the complex branches keep the $W$ distant vertices and the vertices of $A$ with at least one distant child. This forest has at most $2 W$ vertices. Its components start at children of reserved roots. Embed it greedily in the peeled graph, avoiding repeats even between the two copies of each host vertex. Adjacency to a prescribed root at a start costs $O\(S\)$ positions. Both this cost and $2 W$ are $o\(tau k\)$.

All remaining children of distant vertices are leaves in $A$. Embed them inside the large set in $X$ by the original degree $H + rho k$. At most $H + W$ positions there are needed. Other children of reserved roots can be put in $X$ by ordinary red edges across the cut. Only the roots have used positions opposite $X$, so all leaves at $c$ fit by (8). This is the required contradiction.

== Counting the edges that matter
<ch-endpoint-counting-the-edges-that-matter>
Let $E_X$ denote the number of edges in $P$ from large vertices in $X$ to small ones opposite. Put $E = E_C + E_D$. The number of edges between small vertices is $o\(k^2\)$. Indeed use the stopped packing proving (6). Only $O\(k\)$ vertices are excluded and each excluded small vertex costs at most $tau k$ such edges. All other edges number $O\(L\)= o\(k^2\)$.

We give three capacity bounds.

+ Always $E lt.eq k^2\/4 + o\(k^2\)$.
+ If $X$ has room, $E_X lt.eq k^2\/8 + o\(k^2\)$.
+ If both sides have room, exclude their $o\(k\)$ exceptional large vertices in the preceding section and let $t$ be the maximum $t_v$ over the remaining large vertices, zero if there are none. Then #formula("9", $display(E lt.eq t\(k - 2 t\)+ o\(k^2\).)$)

For the first bound take $t$ over all large vertices. For the second take it over the nonexceptional large vertices in $X$. For the third use the stated choice. If $t = o\(k\)$, the edges in question are $o\(k^2\)$ by the packing for (6): only $O\(k\)$ vertices excluded, with each small endpoint costing $o\(k\)$ edges and each eligible large endpoint costing at most $t$ edges. The $o\(k\)$ exceptional vertices can always be ignored at a cost $o\(k^2\)$.

Otherwise take $v$ attaining $t = Omega\(k\)$ and run the packing for (5) with edges between large and small vertices, using only the orientation counted for the second bound if needed. Let $a$ count the large internal red neighbors of $v$. Among the counted large vertices, at most #formula("", $display(1 + a + D_0 - t + p)$) are unavailable. These include the center, the blocked roots, the large vertices among the $D_0$ reserved ones, and at most one large endpoint per additional crossing edge. The excluded small vertices cost $o\(k^2\)$ edges and the edges between available vertices number $O\(L\)$ on failure. Thus the count is at most $t\(a + D_0 - t + p\)+ o\(k^2\)$. For the first bound $a lt.eq D_0 + O\(S\)$ by the red degree cap. Together with (5) this gives $t\(k - t\)+ o\(k^2\)$. For the other two $a lt.eq H + o\(k\)$, so we obtain $t\(k - D_0 - t\)+ o\(k^2\)lt.eq t\(k - 2 t\)+ o\(k^2\)$ as claimed.

== Ruling out a pure degree obstruction
<ch-endpoint-ruling-out-a-pure-degree-obstruction>
A side $X$ without room requires at least $\(W + j_X + 1\)L - o\(k^2\)$ edges from its small vertices to large ones opposite, by (7) and the small-small bound. If neither side has room, summing gives #formula("", $display(\(2 W + z\)L lt.eq k^2\/4 + o\(k^2\)\,)$) contradicting failure of (1).

If $C$ has room, then $r + 1 = O\(k S\/L\)= o\(S\)$ by (3)--(4). So if just one side $X$ lacks room, we have $W + j_X + 1 gt.eq W + z\/2 - o\(S\)$. For $X = C$ this uses $g_C gt.eq z\/2$, and for $X = D$ it uses $r + 1 = o\(S\)$. Now the second capacity bound on the opposite side gives #formula("", $display(\(W + z\/2\)L lt.eq k^2\/8 + o\(k^2\)\,)$) again impossible.

== A mixture of degrees and common neighbors
<ch-endpoint-a-mixture-of-degrees-and-common-neighbors>
Both sides have room, so $r + 1\,z = o\(S\)$ and #formula("", $display(W L gt.eq\(1 + epsilon.alt\/2\)k^2\/8)$) eventually by failure of (1). Recall that $s^3 = z L^2$. Since $C$ has room, (3)--(4) and (7) give $z\/2 lt.eq r + 1 lt.eq\(2 b\/L\)d = O\(k^3\/L^2\)$. Thus $s = O\(k\)$ and $k = Theta\(s\)$.

For each $X$ with $g_X > 0$, call its small vertices satisfying (2) good. For $g_X = 0$ take all its small vertices as good. Let $beta_X$ be the number of good vertices divided by $L$. All other small vertices have degree at least $W - o\(S\)$ in $P$. Their total demand on $E$ is at least #formula("10", $display(L sum_X\(1 - beta_X\)W - o\(k^2\).)$) Each good vertex of $X$ has at least $g_X$ common crossing neighbors with #strong[every] other small vertex there, by (2). The number of ordered pairs with first vertex good, counted with multiplicity of common neighbors, is at least #formula("11", $display(L^2 sum_X beta_X g_X - o\(k^3\).)$) Small common neighbors supply at most $2 tau k e = o\(k^3\)$ and exceptional ones at most $o\(k\)b^2 = o\(k^3\)$. At any other large common neighbor each edge from a good vertex contributes at most $t$ to (11).

If $t = o\(k\)$ then (9) and (10) give $beta_C\,beta_D arrow.r 1$, contradicting (11) since $z L^2 = Theta\(k^3\)$. Thus $t = Omega\(k\)$. We may clip each $beta_X$ to $\[0\,1\]$ at a cost $o\(k^2\)$ in the resulting edge bound, since $\|X\|= L + O\(S\)$ and $g_X lt.eq r + 1 = O\(k^3\/L^2\)$. The edges used for (10) and (11) are disjoint, distinguished by their unique small endpoint. Consequently #formula("", $display(t\(k - 2 t\)+ o\(k^2\) & gt.eq E\
 & gt.eq L sum_X min { W\,g_X L\/t } - o\(k^2\)\
 & gt.eq L min { W\,z L\/t } - o\(k^2\).)$) Since $t\(k - 2 t\)lt.eq k^2\/8$, the minimum cannot be $W$. Hence $t^2\(k - 2 t\)gt.eq z L^2 - o\(k^3\)$. Its maximum is $k^3\/27$ at $t = k\/3$, so $k gt.eq\(3 - o\(1\)\)s$. As $W = O\(S\)= o\(k\)$ this contradicts failure of (1) and completes the proof. $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[08 #h(6pt) / #h(6pt) NEARFULL]
#v(-3pt)
= Two constructions near the unrestricted maximum
<ch-nearfull>
Take $k arrow.r oo$, $k = o\(L\)$, and nonnegative integral $W$ with $W lt.eq k$. Let $z gt.eq 1$ be integral. For any fixed $epsilon.alt > 0$, if #formula("1", $display(2 W + z lt.eq\(1 - epsilon.alt\)max { 2 sqrt(k)\,k^2\/\(4 L\)}\,)$) then eventually some tree of parts $k\,L$ and maximum degree #strong[exactly] $L - W$ has Ramsey number at least $2 L - 1 + z$.

In both constructions the center $c$ has $L - W$ neighbors. Distribute $k - 1$ children among these neighbors and give one of the children $W$ children of its own. Since $k = o\(L\)$, the maximum degree is as asserted. Each coloring has order $2 L - 2 + z$ and maximum red degree at most $L - W - 1$.

== The square-root construction
<ch-nearfull-the-square-root-construction>
Suppose the first term is largest. Take $m = ceil.l sqrt(k) ceil.r$ of the neighbors and divide the $k - 1$ children as evenly as possible among them, at most $m$ each. Color two cliques of orders $L - 1 + floor.l z\/2 floor.r$ and $L - 1 + ceil.l z\/2 ceil.r$ blue. Put $d = W + ceil.l z\/2 ceil.r$. Use $d$ cyclic matchings between equal sets the size of the larger clique, then delete a vertex of the first set if necessary. Make these crossing edges blue and the remainder red. Each vertex on the smaller side has $d$ crossing blue neighbors and each on the other at least $W + floor.l z\/2 floor.r$. This proves the red cap.

In blue, at most $d$ neighbors of $c$ lie opposite it. If $i$ of them have children, the opposite side contains at most #formula("", $display(d + i m +\(m - i\)d + W lt.eq d + 2 d m - d^2 + W)$) vertices of the copy since $i lt.eq d lt.eq m$. This is at most $m^2 -\(m - d\)^2 + O\(sqrt(k)\)$, strictly below the required $k + 1 - ceil.l z\/2 ceil.r$ since $m - d gt.eq epsilon.alt sqrt(k) - O\(1\)$. The subtraction of $d^2$ counts each nontrivial branch once.

== A red clique on the exceptional vertices
<ch-nearfull-a-red-clique-on-the-exceptional-vertices>
Suppose the second term is largest, so $k^2\/L arrow.r oo$. Give $k - 1$ neighbors one child each. Use parts #formula("", $display(\|C\|= L - W - 1\,quad\|D\|= L + W + z - 1\,#h(2em) a = floor.l\(1 - epsilon.alt\/4\)k\/2 floor.r .)$) Choose a set $U$ of $a$ vertices in $D$. Color the pairs inside $U$ red, all remaining pairs within either part blue. For each vertex of $U$ in turn take $a$ successive vertices from a cyclic listing of $C$, starting each block after the preceding block. Join the vertex to that block in blue. All remaining crossing edges are red.

Each vertex of $C$ has at least $floor.l a^2\/\|C\|floor.r gt.eq 2 W + z$ blue neighbors in $U$ eventually by (1). Each vertex of $D - U$ has red degree $\|C\|$, and each vertex of $U$ has red degree $\|C\|- 1$. This proves the degree cap.

If $c$ goes to $U$ in blue, at most $a$ neighbors and their at most $a$ children can cross. No neighbor staying home can send a child across because the pairs inside $U$ are red. If $c$ goes to $D - U$, none of its neighbors cross and at most $a$ of their children cross. If $c$ goes to $C$, the opposite side receives at most $2 ceil.l a^2\/\|C\|ceil.r + a$ neighbors and children combined, since only vertices of $U$ receive crossing edges. Thus even allowing the last $W$ vertices to be anywhere, the opposite side receives at most $2 a + o\(k\)$. This is less than $k - W - z + 1$, ruling out the blue copy. $square.stroked.tiny$

At $W = 0$ both trees are deranged stars in the terminology of #link("https://arxiv.org/pdf/2606.11410v1#page=3")[Das--Reed--Skokan] when the division in the first construction is exact. Otherwise its child counts differ by at most one.

#pagebreak(weak:true)
#small(tint:ocean)[09 #h(6pt) / #h(6pt) QUADRATIC]
#v(-3pt)
= An exact formula for every tree beyond the quadratic scale
<ch-quadratic>
Let $T$ have parts $A\,B$ of sizes $k\,L$, where #formula("1", $display(L gt.eq max { 60 k\,2 k^2\/3 } .)$) We use diagonal two-color Ramsey numbers. Edges outside the copy are irrelevant.

== The formula
<ch-quadratic-the-formula>
If $Delta\(T\)lt.eq L - k$, then $R\(T\)= 2 L - 1$. Otherwise let $c$ have degree $L - W > L - k$. It is the unique such vertex, in $A$. Indeed vertices in $B$ have degree at most $k$ and two vertices of $A$ share at most one neighbor. Root $T$ at $c$. At its neighbors list the numbers of children as $a_1 gt.eq a_2 gt.eq dots.h.c$, padded with zeros. Define #formula("", $display(U_d = sum_(i > d)\(a_i - d\)_(+)\,#h(2em) D_(*) = max\({ 0 } union { d gt.eq 1 : U_d gt.eq 2 d - 1 }\).)$) Then #formula("2", $display(R\(T\)= 2 L - 1 + 2\(D_(*) - W\)_(+))$) with the following tie rule. When $W = D_(*) = 0$, write $m_0$ for the number of positive $a_i$. The value is $2 L$ if #formula("", $display(L upright(" is odd")\,quad a_1 gt.eq 3\,quad upright("or") quad L lt.eq\(m_0 - 1\)\(m_0 - 2\).)$) It is $2 L - 1$ otherwise. The case $k = 1$ is treated separately. Thus only the degrees out to distance one from the largest vertex enter the formula. Even the incidence of the $W$ more distant vertices does not matter.

The case $k = 1$ is the star. The upper bound $2 L$ follows by pigeonhole. At order $2 L - 1$ avoidance requires two regular graphs of degree $L - 1$, impossible for even $L$ by parity, and attained for odd $L$ by taking cyclic distances $1$ to $\(L - 1\)\/2$ in one color. Hence assume $k gt.eq 2$. Throughout, the coloring of two blue cliques of size $L - 1$ with a red cut gives $R\(T\)gt.eq 2 L - 1$. #link(<ch-nocenter>)[Trees without a center] and #link(<ch-branches-blue-placements>)[the blue placements] give equality for $Delta\(T\)lt.eq L - k$ and also for any tree without a center. A vertex of degree above $L - k$ is a center, since at most $k - 1$ of its neighbors are not leaves.

== The balanced construction
<ch-quadratic-the-balanced-construction>
Fix an integer $z gt.eq 1$, put $h = ceil.l z\/2 ceil.r$, $d = W + h$ and $q = z - 1$. If $U_d gt.eq 2 d - 1$, there is an avoiding coloring even at order $2 L - 2 + 2 h$. Take two blue cliques of size $L + h - 1$ with a blue $d$-regular cut, for example by cyclic matchings, and make all other edges red. This is possible since $U_d > 0$ forces $d < k$. Every red degree equals $L - W - 1$.

In blue, call the side containing $c$ home. At most $d$ of the $L - W$ neighbors of $c$ can be away. Each neighbor staying home must keep at least $\(a_i - d\)_(+)$ of its children home. The resulting home demand is at least #formula("", $display(F_d = 1 + L - W - d + U_d gt.eq L + h .)$) This proves the desired avoidance.

== Red degree at a possible center
<ch-quadratic-red-degree-at-a-possible-center>
For the converse suppose that $U_d lt.eq 2 d - 2$ and that an avoiding coloring has order $2 L - 2 + z$. First suppose $W + q gt.eq 1$. Use #link(<ch-structure>)[the partition] and write #formula("", $display(\|D\|= L - 1 + t\,quad\|C\|= L - 1 + z - t\,quad t gt.eq h .)$) As there, $b_v$ is blue crossing degree and $b = max b_v < k$. For a vertex $v$ let $u_v$ count its internal red neighbors.

If $v$ has red degree at least $L - W$ and either its opposite side has size at least $L$ or $b_v gt.eq W$, we get a red copy. Indeed put $c$ at $v$. Place the $W$ distant vertices of $B$ in the opposite side, using $min\(W\,b_v\)$ crossing blue neighbors of $v$. Place the nonsingleton roots in fresh crossing red neighbors. These choices are possible since the sides have sizes at least $L - k$. Each of the $k - 1$ remaining vertices of $A$ can now be placed on the home side. All its neighbors have already been placed and there are at most $W + 1$ of them, so they exclude at most $\(W + 1\)b$ positions by failed adjacency. By (5) of #link(<ch-branches-blue-placements>)[the blue placements], $b lt.eq k - W - 1$, so $\(W + 1\)b lt.eq k^2\/4$. This leaves more than $k$ choices by (1). At most $\(W - b_v\)_(+)$ red neighbors of $v$ were used beyond the roots. We have at least this much slack in its degree over $L - W$ under the given alternatives. The leaves at $c$ fit, proving the assertion.

Consequently #formula("3", $display(b_v gt.eq W + t + u_v med\(v in C\)\,#h(2em) b_v gt.eq W + z - t + u_v med\(v in D\,med b_v gt.eq W\).)$) In particular $e = W + t lt.eq b < k$ and $d lt.eq e$.

We can use #formula("*", $display(b < 3 k\/5 #h(2em)\(k gt.eq 60\).)$) Indeed the #link(<ch-branches-a-second-bound-at-the-smaller-side>)[second bound at the smaller side] gives $min_(v in C) b_v < sqrt(k) + 3 k^2\/L < k\/5$ here. Thus $t$, and the number of complex branches by (1) of BRANCHES, are below $k\/5$. If $b gt.eq 3 k\/5$, put $c$ at a vertex of crossing degree $b$ and send all complex branches and the largest simple branches across, $b$ roots in total as in (5) of BRANCHES. All remaining nonsingleton roots have one child. Otherwise at least twice $b$ minus the number of complex branches would be needed in $A - { c }$. At least $2 b$ vertices go away. Their home complement has size at most $L + k - 2 b lt.eq L - k\/5$, smaller than either side since $L -\|C\|= 1 + t - z lt.eq t$. As in #link(<ch-sharp-counting-vertices-in-a-blue-embedding>)[the blue count], first assign as many remaining children as possible to internal red neighbors of the center. Place their roots in common blue neighborhoods. The internal red degrees are at most $2 k$ so these choices and all other nonsingleton branches fit. Either every remaining child is hidden from the center, or every internal red neighbor has been used and the home order suffices. This proves (\*).

== Attaining the home count
<ch-quadratic-attaining-the-home-count>
Take $v in C$ as the blue center, and put $b_v = e + g$. We can send the $e + g$ roots of largest $a_i$ across, including singleton roots if necessary. Reserve them all before placing any children. Of the remaining roots, each with $a_i > 0$ can be placed at a fresh internal blue neighbor of $v$ with at least $e$ fresh blue crossing neighbors. Use these for $min\(a_i\,e\)$ children, choosing all children with descendants first. In fact at most $W < e$ children in the entire tree at distance two have descendants. Every vertex at distance at least three can therefore go away. All vertices forced home at distance two are leaves.

Here is the availability check. Defer all home children, descendants of reserved roots and more distant vertices until the nonsingleton roots are placed. While selecting a home root at most $k - 2 - b_v$ home roots have already been used since all $b_v$ reserved ones must have children if any nonsingleton root remains. The number of eligible vertices at home is at least #formula("", $display(\|C\|- 1 - u_v -\(k - 2 - b_v\)gt.eq L + z + W - k .)$) At most $k - 1$ positions away are in use. Indeed the $b_v$ reserved roots account for at least $b_v$ deferred children out of the at most $k - 1$ immediate children. At most $\(k - 1\)b$ crossing edges are lost to occupied positions. This is less than $L - k$ by (1) and (\*) for $k gt.eq 60$, and by $\(k - 1\)^2 < L - k$ for $k < 60$. Thus some eligible vertex retains all its crossing neighbors, at least $e$ by (3).

The deferred vertices fit greedily by internal blue degree, since only $O\(k\)$ positions are required before the final center leaves, at most $4 k$ in either side. The home demand is #formula("4", $display(1 + L - W - e - g + sum_(i > e + g)\(a_i - e\)_(+) lt.eq F_e - g .)$) Whenever this count is at most $\|C\|- u_v$, place the home children in the internal blue neighborhood of $v$ and then finish with the leaves at $c$. For each home child its one further blue adjacency to its parent is available by the internal degree bound.

We have $u_v lt.eq g$, and #formula("", $display(F_e -\|C\|= 2 - 2 W - z + U_e .)$) If $z$ is even this is nonpositive, impossible. If $z$ is odd it is at most one. A positive value requires $U_e = U_d = 2 d - 2$. In this odd case $d gt.eq 2$ since $W + q gt.eq 1$. As $U_i$ strictly decreases whenever positive, $e = d$ and $t = h$. Also $g = 0$ for every $v in C$, since $g > 0$ removes a further positive summand from (4). Thus every vertex of $C$ has crossing degree $d$, and $F_d =\|C\|+ 1 =\|D\|$.

== The larger side in the odd case
<ch-quadratic-the-larger-side-in-the-odd-case>
There is a $v in D$ with $b_v = d + g$, $g gt.eq 0$, since the crossing degree sum on $D$ is $d\(\|D\|- 1\)$ and $\|D\|> d$. Now $u_v lt.eq g + 1$ by (3). Run the same construction with home side $D$ and $e = d$. Suppose $f$ home positions are forbidden and $p$ away positions have been used at some step. We need #formula("5", $display(\|D\|> d + f\(b - d + 1\)+ p d\,)$) for then the remaining crossing edges number at least $d\(\|D\|- 1\)- f b - p d >\(d - 1\)\(\|D\|- f\)$, giving an eligible root. As above $p lt.eq k - 1$. Normally $f lt.eq 1 + u_v + k - 2 - b_v lt.eq k - d$. Thus the right side of (5) is at most #formula("", $display(k d +\(k - d\)\(b - d + 1\)= k\(b + 1\)- d\(b - d + 1\)lt.eq k\(b + 1\)< L)$) for $k gt.eq 60$ by (\*). For $k < 60$ use $b + 1 lt.eq k < 60$.

If $g = 0$ and $u_v = 1$, we will require the first home root to see the unique internal red neighbor of $v$ in blue. This time $p = d$ and $f lt.eq b + 2$ since each internal red degree in $D$ is at most $b + 1 - h lt.eq b$ by the red degree cap. Since $d gt.eq 2$ and $d^2 < k$ by $U_d > 0$, the right side of (5) is at most $d +\(b + 2\)\(b - d + 1\)+ d^2 lt.eq b^2 + 3 k < L$ for $k gt.eq 60$ by (\*). For $k < 60$ use $d +\(k + 1\)\(k - d\)+ d^2 < k^2$. The red neighbor stays reserved as a leaf position in subsequent steps, already excluded by adjacency to $v$.

For $g > 0$ the demand is at most $F_d - g - 1 lt.eq\|D\|- u_v$ by the strict saving in (4). For $g = 0$ it is $\|D\|$. If $u_v = 1$, select a remaining root with $a_i > d$, possible by $U_d > 0$. Require its image to see the unique internal red neighbor of $v$ in blue and put a home leaf of this root there. Use this root first, as allowed by the last check. Every remaining home position except $v$ itself is in its blue neighborhood. This also finishes the case $u_v = 0$ without the extra requirement.

It follows that unless $W = 0\,z = 1$, avoidance at order $2 L - 2 + z$ is equivalent to $U_(W + ceil.l z\/2 ceil.r) gt.eq 2\(W + ceil.l z\/2 ceil.r\)- 1$. This proves (2) apart from the announced tie.

== The parity tie
<ch-quadratic-the-parity-tie>
Let $W = D_(*) = 0$. For odd $L$ the regular coloring given for the star works. For even $L$ with $a_1 gt.eq 3$ we give a coloring realizing the double-star obstruction of #link("https://doi.org/10.1016/0012-365X(79)90132-8")[Grossman, Harary and Klawe].

Take a vertex $v$, a set $U$ of $L$ vertices indexed $0\,dots.h\,L - 1$, and a set $V$ of $L - 2$ vertices indexed $0\,dots.h\,L - 3$. Color $v U$ and all pairs of $V$ blue. Vertex $j$ of $V$ is joined in blue to $j\,j + 2$ in $U$. Inside $U$ take all blue pairs except a cycle in index order and the matching on indices $2\,dots.h\,L - 3$ pairing opposite halves in order. Complete the coloring in red. Every vertex except $v$ has blue degree $L - 1$. Indeed in $U$ exactly the indices $0\,1\,L - 2\,L - 1$ lose just two internal edges and have only one crossing neighbor in $V$. The blue degree of $v$ is $L$. Thus $c$ would have to go to $v$ in blue, using all of $U$ for its neighbors. No vertex there sees three vertices in $V$ in blue.

It remains to take even $L$ and $a_1 lt.eq 2$. At most one $a_i$ equals two by $U_1 = 0$. The following threshold for a copy at order $2 L - 1$ holds throughout $L gt.eq 60 k$, independently of the quadratic restriction. Put $m = m_0$. There are $m$ nonsingleton roots and $k - 1 = m$ or $m + 1$ children at distance two.

=== Sharpness at even order of the large part
<ch-quadratic-sharpness-at-even-order-of-the-large-part>
Suppose $L lt.eq\(m - 1\)\(m - 2\)$. Take the least positive $p$ with $p\(p - 1\)gt.eq L - 1$, so $p lt.eq m - 1$ and $L - 1 lt.eq p\(p - 1\)lt.eq 2\(L - 1\)$. Make two blue cliques $X\,Y$ of sizes $L - p\,L - 1$ and a red clique $S$ of size $p$. Color all pairs between $X\,Y$ red, all pairs between $X\,S$ blue. From each vertex of $S$ in turn join $p - 1$ consecutive vertices of a cyclic list of $Y$ in blue, continuing where the previous vertex stopped. Complete in red.

The vertices of $X\,S$ have blue degree $L - 1$, those of $Y$ degree $L - 1$ or $L$. Thus a center would have to be a vertex of $Y$ with two blue neighbors in $S$, and use its entire blue neighborhood. Each of the $m$ nonsingleton roots needs at least one child outside this neighborhood. At most two of these roots can lie in $S$, and the others must use distinct positions among just $p - 2$ remaining vertices of $S$. This is impossible since $m > p$.

=== Forcing the tree
<ch-quadratic-forcing-the-tree>
Now $L >\(m - 1\)\(m - 2\)$ and hence $L gt.eq\(m - 1\)\(m - 2\)+ 2$ by parity. Suppose there is an avoiding coloring of order $2 L - 1$. There is a vertex of degree at least $L$ in some color by parity. Apply #link(<ch-structure-bounding-degrees>)[the degree bounds], the nonregular case of #link(<ch-structure-a-sparse-cut>)[the sparse cut], and the first part of #link(<ch-structure-orienting-the-vertices>)[the orientation argument] through the red degree cap. These steps require no positive $W + q$. In the resulting blue graph all degrees belong to $\[L - 1\,L + k - 2\]$ and not all are $L - 1$ by parity.

Choose $v$ of blue degree at least $L$, with neighbors $U$ and remaining vertices $V$ other than itself. Each vertex of $V$ has at least two blue neighbors in $U$ since $\|V\|lt.eq L - 2$. If the blue cut between $U\,V$ has a matching of size $m$, put $c$ at $v$. If one root needs two children, there are two positions in $V$ outside this matching with a common blue neighbor in $U$, since $2\(\|V\|- m\)>\|U\|$. Use this neighbor for that root, spoiling at most one matching edge. The other roots with one child each fit by the matching, and the leaves at $c$ fit in $U$.

Thus by Kőnig\'s theorem take a vertex cover $S$ of the blue cut of size $p lt.eq m - 1$. The surviving vertices of $U$ together with $v$, and those of $V$, give sets $X\,Y$ with no blue edges between them. Write their sizes as $L - a\,L - b'$. Then $a + b' = p + 1$ and both $a\,b' lt.eq p$ by the blue minimum degree. In particular both are positive. Each vertex of $X$ misses at most $p - a$ internal blue neighbors and similarly in $Y$.

For a vertex $w in S$ of blue degree at least $L$, we claim that its smaller blue degree to $X\,Y$ is at most #formula("7", $display(M = cases(delim: "{", m - 1 & \(p lt.eq m - 2\)\,, m - 2 & \(p = m - 1\).))$) If both counts are at least $m$, put $c$ at $w$ and put all nonsingleton roots on the side with fewer neighbors. There are at least $L - p -\(L + k - 2\)\/2 > 2 k$ positions there outside the neighborhood, so all children fit there. Finish with the leaves at $c$.

For the stronger statement let $p = m - 1$ and suppose $w$ has exactly $p$ blue neighbors in $Y$, the smaller count. Use all of them for roots with children, including the root with two children if present. Put their children inside $Y$ outside the neighborhood, which is possible by the internal degree bound. Fill the other $L - p$ root positions with blue neighbors in $X$ and, if needed, $S$. One more root needs a single child. If any vertex of $X$ is unused it sees at least one of these many roots in $X$ in blue. If no vertex is unused then $a = p$ and every vertex of $X$ sees all $p$ vertices in $S$ in blue. Use a vertex of $S - { w }$ as the last child. This last argument assumes $p gt.eq 2$. For $m lt.eq 2$ the desired tree follows directly from the matching test above if such a matching exists. If it does not, $p lt.eq 1$, so $p = a = b' = 1$. The two sets force their unique cover vertex to have at least $2 L - 2 > L + k - 2$ blue neighbors, impossible. Thus we can assume $m gt.eq 3$ throughout (7). The other orientation is identical.

At most $a - 1$ vertices of $S$ have at most $M$ blue neighbors in $Y$. Otherwise the remaining $p - a = b' - 1$ vertices cannot by themselves give each vertex of $Y$ the needed $b'$ blue neighbors in $S$. Thus $L - b' lt.eq a M$. But $b' + a M lt.eq 1 + p M lt.eq 1 +\(m - 1\)\(m - 2\)$. Likewise at most $b' - 1$ have at most $M$ blue neighbors in $X$. Therefore counting blue edges from $S$ to the two sets gives #formula("", $display(\(L - a\)a +\(L - b'\)b' lt.eq p\(L - 1\)+\(a - 1\)\(M + 1 - a\)+\(b' - 1\)\(M + 1 - b'\).)$) Indeed a vertex with at most $M$ blue neighbors in $Y$ can contribute at most $L - a + M$, and the increments used above are nonnegative by $p lt.eq M + 1$. The inequality gives $L lt.eq\(p - 1\)\(M + 1\)+ 1 lt.eq\(m - 1\)\(m - 2\)+ 1$, the final contradiction. $square.stroked.tiny$

== The maximum and all maximizing trees
<ch-quadratic-the-maximum-and-all-maximizing-trees>
For $k gt.eq 5$ define #formula("", $display(m = max { d gt.eq 1 : d^2 + d ceil.l 2 sqrt(2 d - 1) ceil.r + 2 d lt.eq k } .)$) Under (1), the maximum is $2 L - 1 + 2 m$. Its maximizers are exactly the trees with a vertex of degree $L$ and #formula("8", $display(U_m gt.eq 2 m - 1 .)$) Their shapes up to isomorphism correspond to the partitions of $k - 1$ satisfying (8).

Indeed $sum a_i lt.eq k - 1$. If $U_d gt.eq 2 d - 1$, let $p$ count indices $i > d$ with $a_i > d$ and set $b' = a_(d + 1) - d$. Then $p b' gt.eq 2 d - 1$ and #formula("", $display(k - 1 gt.eq d\(d + b'\)+ p d + 2 d - 1 .)$) The smallest possible $p + b'$ is $ceil.l 2 sqrt(2 d - 1) ceil.r$ by balancing the two integers. Conversely take such a balanced pair and distribute $2 d - 1$ positive units among $p$ parts of size at most $b'$. Add $d$ to each and precede them by $d$ parts of size $d + b'$. Any remaining budget can go to the first part. Realize the partition with $L$ neighbors of $c$, so $W = 0$. Thus $m$ is the largest possible $D_(*)$ and only $W = 0$ can attain the stated maximum. At $W = 0$ the $k - 1$ grandchildren are all leaves, giving exactly the partition description.

In particular for $k - 1$ prime, a positive equal division of the grandchildren is possible only among one or $k - 1$ neighbors. Both give $U_1 = 0$. Neither can maximize when $k gt.eq 5$. This settles the case with center of degree $L$ in #link("https://arxiv.org/pdf/2606.11410v1#page=14")[Das--Reed--Skokan, §4]. If one applies their definition with the two classes reversed, a single positive group gives the same double star, and with two or more equal groups the maximum degree is at most $max\(k\,\(L + 1\)\/2\)lt.eq L - k$.

For $k lt.eq 4$ we always have $D_(*) = 0$. If $L$ is odd, the maximum $2 L$ requires and suffices to have $W = 0$. If $L$ is even and $k lt.eq 3$, every tree gives $2 L - 1$. For even $L$ and $k = 4$ only the partition $\(3\)$ at $W = 0$ gives $2 L$.

== Equal positive child counts
<ch-quadratic-equal-positive-child-counts>
The negative answer in isolation can already be deduced from previous results. Take $k - 1$ prime and at least eleven. Let $L gt.eq max\(500 k\,k^2\)$ be sufficiently large. By #link("https://arxiv.org/pdf/2606.11410v1#page=3")[Das, Reed and Skokan, Definition 2.3], a deranged star with root of degree $L$ and these parts is a double star $S\(L - 1\,k - 1\)$ or has $k - 1$ arms subdivided once. Both have Ramsey number at most $2 L$ by #link("https://arxiv.org/pdf/2609.06378v1#page=3")[Zhao, Mao and Zhou, Theorems 1.5(ii) and 1.6]. A root of degree $k$ and one positive group gives the same double star. With two or more equal groups the maximum degree is at most $max\(k\,\(L + 1\)\/2\)lt.eq L - k$, so Theorem 1.2 of Das, Reed and Skokan applies.

On the other hand, use their #link("https://arxiv.org/pdf/2606.11410v1#page=4")[Lemmas 2.6(a), 2.7 and 2.8] with $a = L$, $b = gamma = 0$ and $delta = Delta = 1$. The coloring on $2 L$ vertices avoids the $\(L\,3\,3\)$-deranged star in red since $L > L - 1$, and in blue since $L + 9 gt.eq L + 7$. Add $k - 10$ grandchildren to this tree to obtain one with parts $k\,L$ and Ramsey number at least $2 L + 1$. The exact maximum, all maximizing partitions and the smaller range of $L$ needed for them follow from the preceding formula.

#pagebreak(weak:true)
#small(tint:ocean)[10 #h(6pt) / #h(6pt) PROFILE]
#v(-3pt)
= A formula for individual branch distributions
<ch-profile>
The sharp maximum over all trees in #link(<ch-proof>)[the degree theorem] hides several quite different extremal shapes. The following result determines the leading excess for each tree with a vertex adjacent to the whole opposite class. It also applies to many trees with a degree deficit.

== Three statistics of a tree
<ch-profile-three-statistics-of-a-tree>
Let $k arrow.r oo$, $k = o\(L\)$ and $S = max\(sqrt(k)\,k^2\/L\)$. Suppose $c$ has degree $L - W$ with $W = O\(S\)$. Root the tree at $c$. Let $A\,B$ be its parts of sizes $k\,L$ and $H$ count all $A$ vertices in branches containing a $B$ vertex beyond the root of the branch, as in #link(<ch-branches>)[the branch argument]. Write $n = k - 1$.

- Sort the numbers of immediate children at the neighbors of $c$ as $a_1 gt.eq a_2 gt.eq dots.h.c$. Put $D = max { i : a_i gt.eq i }$, using zero for an empty set.
- Separately sort the numbers of $A$ vertices in the #strong[whole] branches as $p_1 gt.eq p_2 gt.eq dots.h.c$. Pad both lists with zeros. Form the piecewise linear function #formula("", $display(P_T\(j\/n\)= 1 / n sum_(i = 1)^j p_i\,quad 0 lt.eq j lt.eq n .)$) Set $P_T = 1$ for $t gt.eq 1$. Define $xi\,eta$ uniquely by #formula("", $display(P_T\(xi\)+ xi = 1\,#h(2em) P_T\(eta\)+ 2 eta = 1 .)$) Set $Lambda = max\(xi^2\,2 eta^2\)$.

#strong[Theorem.] If either $W = o\(S\)$ or $H = o\(k\)$, then #formula("1", $display(R\(T\)= 2 L - 1 + (max { 2 D \, Lambda k^2 \/ L } - 2 W)_(+) + o\(S\).)$) The error is on the unrestricted excess scale. No equivalent is claimed for a term that is $o\(S\)$. In particular $W = 0$ covers #strong[every] distribution of the grandchildren, without any divisibility condition.

For example if $r$ children are attached at each of $\(k - 1\)\/r$ neighbors and nowhere else, $r$ fixed, then $xi = 1\/\(r + 1\)$ and $eta = 1\/\(r + 2\)$. The larger coefficient is $xi^2$ at $r = 1$ and $2 eta^2$ for every integer $r gt.eq 2$. Thus restricting the construction to one distinguished side would already lose at $r = 2$.

== Lower bounds
<ch-profile-lower-bounds>
It suffices to realize integer excesses $z$ of order $S$ with a fixed positive margin on this scale. Write $q = z - 1$. If $2 W + z lt.eq 2 D - delta S$, use the balanced construction in #link(<ch-quadratic-the-balanced-construction>)[QUADRATIC] with $d = W + ceil.l z\/2 ceil.r$. Indeed $U_d gt.eq\(D - d\)^2 gt.double d$, since $d = O\(S\)$.

Suppose $2 W + z lt.eq xi^2 k^2\/L - delta S$. Then $k^2\/L = Theta\(S\)$ and $xi$ is bounded away from zero. Choose $a = floor.l\(xi - gamma\)k floor.r$ with a sufficiently small fixed $gamma > 0$ in terms of $delta$. Use the #link(<ch-nearfull-a-red-clique-on-the-exceptional-vertices>)[red clique construction]: $\|C\|= L - W - 1$, $\|D'\|= L + W + q$, a red clique $U$ of size $a$ in $D'$, all remaining internal edges blue, and $a$ crossing blue neighbors per member of $U$, cyclically distributed in $C$. The minimum crossing degree on $C$ is at least $2 W + z$, so the red cap holds.

In a proposed blue copy, at most $a + o\(k\)$ branches can have their root on the opposite side or at a member of $U$ on the home side. If $c$ is in $U$ the latter is impossible. If $c$ is outside $U$, it has $o\(k\)$ crossing neighbors. Include also all complex branches at a cost of $o\(k\)$ more branches. The total number of $A$ vertices in the selected branches is at most $n P_T\(xi - gamma\/2\)$ eventually. On the other branches a child moving away must use a member of $U$ on the away side. When that is possible the center has only $o\(k\)$ crossing neighbors. Thus the neighbors of $c$ moving away and the additional children together number at most $a + o\(k\)$. The remaining $W$ distant vertices add $o\(k\)$. The total away is therefore at most $k\(P_T\(xi\)+ xi - gamma\)+ o\(k\)< k - o\(k\)$ with a linear gap, impossible.

If $2 W + z lt.eq 2 eta^2 k^2\/L - delta S$, take two nearly equal sides of total size $2 L - 2 + z$, with a red clique of size $a = floor.l\(eta - gamma\)k floor.r$ in each and remaining internal edges blue. Give each clique vertex $a + W + z$ crossing blue neighbors outside the opposite clique, cyclically distributed. The red cap holds at clique vertices by the extra $W + z$ neighbors, and at other vertices by the margin in $a^2\/L > W + z\/2$ (which grows on scale $S$). Again at most $a + o\(k\)$ branches need be selected. In addition to their $A$ vertices we must now allow both $a + o\(k\)$ neighbors of $c$ and $a$ other children moving away. The bound $k\(P_T\(eta\)+ 2 eta - 2 gamma\)+ o\(k\)$ suffices.

== The small crossing degrees
<ch-profile-the-small-crossing-degrees>
For the reverse inequality suppose there are avoiding colorings at positive integer excess $z$ greater than the predicted nonnegative term in (1) by at least $delta S$. We may restrict the coloring to assume $z = Theta\(S\)$, since $D lt.eq sqrt(k)$ and $Lambda lt.eq 1$. Use the #link(<ch-structure>)[partition] with $q = z - 1$ and notation $b\,d\,r$ of BRANCHES. We have $r + 1 gt.eq z\/2$ and $d = O\(S\)$. By #link(<ch-endpoint-reducing-to-many-crossing-edges>)[the first loss test] $d > W + r$ since $\(2 b\/L\)d = o\(S\)$.

If $b = o\(k\)$, put $c$ at a minimizing vertex on the smaller side. Send the $d$ roots with most children across and place all immediate children of remaining roots across, then their descendants. This works as in the proof of #link(<ch-branches-a-second-bound-at-the-smaller-side>)[the smaller-side bound] if $a_(d + 1) lt.eq d - 3 k b\/L$. Thus avoidance implies $D gt.eq d - o\(S\)$, and $2 D gt.eq 2 W + z - o\(S\)$, a contradiction.

Hence $b = Omega\(k\)$. Use #link(<ch-endpoint-reducing-to-many-crossing-edges>)[the stopped blue packing]. It requires only $W = O\(S\)$, $b = Theta\(k\)$, $k = o\(L\)$ and $W + q gt.eq 1$. This gives $e\(P\)= O\(k^2 + L\)$ for the graph $P$ of crossing blue edges. Also $e\(P\)gt.eq\|C\|d = Omega\(L S\)$, so $k^2\/L$ has order $S$. Use the same large and small sets and #link(<ch-endpoint-counting-the-edges-that-matter>)[edge counts] as in the endpoint argument, in particular the $o\(k^2\)$ bound for edges between small vertices.

== Two orientations of the packing
<ch-profile-two-orientations-of-the-packing>
Write $E_X$ for the edges from large vertices on side $X$ to small vertices opposite, and $t_X$ for the maximum number of such neighbors at one large vertex divided by $k$. Call an orientation active if $E_X\/k^2$ has positive limit, passing to subsequences for these bounded ratios. In an active orientation $t_X$ is bounded below. Indeed the packing for the total edge bound excludes only $O\(k\)$ vertices and leaves $O\(L\)= o\(k^2\)$ edges. Excluded small vertices cost only $o\(k^2\)$.

Set $u_X = E_X\/\(t_X k^2\)$ on active orientations. On the others set $t_X = u_X = 0$. The $u_X$ are bounded. For any active side $X$ and opposite side $Y$ we claim #formula("2", $display(t_X + P_T\(max { t_X\,u_X }\)+ u_Y lt.eq 1 + o\(1\).)$) If $X$ #link(<ch-endpoint-moving-the-distant-vertices-into-the-home-side>)[has room] and $H = o\(k\)$, we may instead take $t_X$ only over the nonexceptional large vertices there and still obtain #formula("3", $display(t_X + P_T\(t_X + u_X\)+ u_Y lt.eq 1 + o\(1\).)$) For (3) discard the $o\(k\)$ exceptions at a cost of $o\(k^2\)$ edges when defining $u_X$. Their removal preserves the positive lower bound for $t_X$.

Put $c$ at a maximizing vertex of $X$ whose full crossing degree is $k\(t_X + alpha\)$, so $alpha k$ large vertices across are reserved. Send whole complex branches and the largest simple branches across using all these root positions. The remaining branches have bounded sizes. As before defer descendants of reserved roots. Place remaining simple roots in decreasing order of child count in two stages.

+ Use only large roots at home and small children away, with every child of the chosen root sent across. Stop at the first unavailable choice. Say $sigma k$ roots succeed.
+ Then use only small roots at home and large children away, again with every child sent across. Say $p k$ children are placed before stopping.

Exhaustion in either stage gives a blue copy since all nonroots are away and $W + q gt.eq 1$. At the first stop every available large root sees only boundedly many available small vertices away. At the second stop every available small root sees only boundedly many available large vertices away. As in the endpoint count, deleting $O\(k\)$ small vertices loses $o\(k^2\)$ edges. The unavailable large vertices count at most $sigma k$ plus the large internal red neighbors of the center and the center itself in the first orientation, and $\(alpha + p\)k$ in the second. The red degree cap gives at most $k\(t_X + alpha\)+ o\(k\)$ such internal red neighbors, improved to $o\(k\)$ under (3). Hence #formula("", $display(u_X lt.eq sigma + t_X + alpha + o\(1\)\,#h(2em) u_Y lt.eq alpha + p + o\(1\)\,)$) with $u_X lt.eq sigma + o\(1\)$ in the improved case.

The blue copy has at least #formula("", $display(k #scale(x: 120%, y: 120%)[$\[$] t_X + alpha + P_T\(t_X + alpha + sigma\)+ p #scale(x: 120%, y: 120%)[$\]$] - o\(k\))$) positions away, counting the deferred branches. In fact the roots sent across and the first stage together account for all the $A$ vertices of the biggest branches up to $o\(k\)$, since all complex branches were included at a cost of $o\(k\)$ roots. More explicitly for $j = D_0 + sigma k$ we have $H + sum_(i lt.eq j - h) s_i gt.eq sum_(i lt.eq j - h) p_i$ and $j - h = Omega\(k\)$. Changing the argument of $P_T$ by $o\(1\)$ at a fixed positive distance from zero changes its value by $o\(1\)$ uniformly by concavity. The home argument in #link(<ch-sharp-counting-vertices-in-a-blue-embedding>)[the blue count] bounds this expression by $k + o\(k\)$. This proves (2) and (3).

== Evaluating the maximum
<ch-profile-evaluating-the-maximum>
Assume first that $W = o\(S\)$ or neither side has room. Then #formula("", $display(\(2 W + z\)L lt.eq E_C + E_D + o\(k^2\).)$) Indeed without room this is #link(<ch-endpoint-ruling-out-a-pure-degree-obstruction>)[the degree count]. When $W = o\(S\)$, a side with room has $j_X lt.eq o\(S\)$ by the first loss test, so dropping its requirement costs at most $o\(k^2\)$. Here and below $j_X$ is the size of the opposite side minus $L$.

Write $a = u_C\,med b' = u_D\,med t = t_C\,med t' = t_D$. We show $a t + b' t' lt.eq Lambda + o\(1\)$. By (2) the constraints are #formula("4", $display(t + P_T\(max\(a\,t\)\)+ b' lt.eq 1\,#h(2em) t' + P_T\(max\(b'\,t'\)\)+ a lt.eq 1\,)$) up to $o\(1\)$. A missing orientation has both its variables zero. Then the inequality for it holds because the other bound forces the other $u_X$ to be at most one. We can multiply all four variables by $1 - o\(1\)$ to ensure (4) exactly, since active $t_X$ are bounded below and $P_T$ is nondecreasing.

Let $G\(y\)$ for $0 lt.eq y lt.eq 1$ solve $G + P_T\(G\)= 1 - y$. It is nonincreasing, convex, piecewise linear and $1\/2$-Lipschitz, since every positive slope of $P_T$ is at least one up to saturation. In particular $G\(0\)= xi$. If $a > G\(b'\)$, replacing $a\,t$ by $G\(b'\)\,G\(b'\)$ cannot reduce $a t$. Indeed an active $t > 0$ forces $P_T\(a\)< 1$, so $t lt.eq 1 - b' - P_T\(a\)lt.eq 2 G\(b'\)- a$ on the active range, using slope at least one, and $a\(2 G\(b'\)- a\)lt.eq G\(b'\)^2$. The other constraint only improves. Otherwise increase $t$ to $G\(b'\)$. Apply the same adjustment on the other side and remaximize $t$ if $b'$ decreased. Thus it suffices to maximize #formula("", $display(a G\(b'\)+ b' G\(a\)\,#h(2em) a lt.eq G\(b'\)\,quad b' lt.eq G\(a\).)$) By symmetry take $a gt.eq b'$, so $b' lt.eq eta$, the fixed point of $G$. The objective is nondecreasing in $a$ since $G\(b'\)gt.eq b'$ and $G$ is $1\/2$-Lipschitz. We may raise $a$ to $G\(b'\)$, since $G\(G\(b'\)\)gt.eq b'$ by the same Lipschitz bound.

Finally $f\(y\)= G\(y\)^2 + y G\(G\(y\)\)$ is convex on $\[0\,eta\]$. Between break points its derivative is #formula("", $display(G\(G\(y\)\)+ G'\(y\)thin\[2 G\(y\)+ y G'\(G\(y\)\)\].)$) The first term is nondecreasing. The bracket is nonnegative and nonincreasing, since $G\(y\)gt.eq y$ and $G'\(G\(y\)\)$ is nonpositive and nonincreasing. The multiplier $G'\(y\)$ is nonpositive and nondecreasing. These comparisons also order the one-sided slopes at the finitely many breaks. The maximum is therefore at an endpoint, giving $max\(xi^2\,2 eta^2\)$.

== When the larger side has room
<ch-profile-when-the-larger-side-has-room>
It remains to treat $H = o\(k\)$ and a side with room. Since $r + 1 gt.eq z\/2$ the smaller side $C$ cannot have room by the first loss test. So $D'$ is the larger side with room. Its active orientation has $E_(D') gt.eq\(W + z\/2\)L - o\(k^2\)$ from small vertices of $C$. Use (3) and abbreviate $t = t_(D')\,a = u_(D')$. Then $t + P_T\(t + a\)lt.eq 1 + o\(1\)$. Rescale down slightly as before. It follows $t lt.eq xi$ and $a lt.eq 2\(xi - t\)$, by the unit lower bound on slopes if $t + a gt.eq xi$. Thus #formula("", $display(\(W + z\/2\)L\/k^2 lt.eq a t + o\(1\)lt.eq xi^2\/2 + o\(1\).)$) This is the required bound also in this case. $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[11 #h(6pt) / #h(6pt) CORE]
#v(-3pt)
= Computing the leading term for every lopsided tree
<ch-core>
Let $k arrow.r oo$ and $k = o\(L\)$. Write $S = max\(sqrt(k)\,k^2\/L\)$, as in #link(<ch-profile>)[the branch formula]. This reduction uses a colored graph on #strong[at most $2 k$ vertices]. The other variables are integers, branch sums and a linear program. The tree used in the embedding test has fewer than $3 k$ vertices. The bound on the size of the colored graph matters when $L\/k arrow.r oo$. No polynomial time claim is intended.

== The result
<ch-core-the-result>
Set $W = L - Delta\(T\)$. If $W > 4 S$ then $R\(T\)= 2 L - 1 + o\(S\)$ by #link(<ch-proof>)[the degree theorem] since $k^3\/L^2 = o\(S\)$. Otherwise use the notation $D\,xi\,eta\,Lambda$ of #link(<ch-profile>)[PROFILE], with $D$ the diagonal size of the partition of immediate child counts. Write $Z\(T\)$ for the maximum of zero and the integers $z$ admitted below. Then #formula("1", $display(R\(T\)= 2 L - 1 + max { 0\,2 D - 2 W\,Lambda k^2\/L - 2 W\,Z\(T\)} + o\(S\).)$) The error is uniform in the tree. All four terms depend only on $k\,L$ and the rooted tree with singleton branches deleted. If $W = o\(S\)$ or $H = o\(k\)$ we may drop $Z\(T\)$ by PROFILE.

Here is why this additional test occurs. In the cut of an avoiding coloring one side can have enough room for every root, even after excluding the blue neighbors of the center. To exploit this one must still place the vertices beyond the roots. Some may fit on the root side. The others may force many internal red edges on the center side. Both the internal graph and the placement of the blue neighbors of the center then matter.

== A finite test
<ch-core-a-finite-test>
We use $C\,D'$ as side names and $X\,Y$ for a side and its opposite. Let $P\(j\)= sum_(i lt.eq j) p_i$, the sum of the $j$ largest whole-branch counts of vertices of $A$, padded as in PROFILE. Thus $P\(j\)=\(k - 1\)P_T\(j\/\(k - 1\)\)$. Put $M = ceil.l sqrt(k S) ceil.r$, so $S = o\(M\)$ and $M = o\(k\)$. It suffices to give the test for $L gt.eq 60 k$.

Choose integers $1 lt.eq z lt.eq 4 S$, $0 lt.eq J lt.eq W +\(z - 2\)\/2$. The sizes are #formula("", $display(N_C = L - W + J\,#h(2em) N_(D') = L + W + z - 2 - J .)$) Color all pairs on disjoint sets $I_X$ of sizes $a_X lt.eq k$ red or blue. These are called special vertices. Other vertices of each side are ordinary, numbering $n_X = N_X - a_X$. For $i in I_X$ write $d_i$ for its red degree in $I_X$ and $p_i^(*)$ for its blue degree into $I_Y$. Choose its intended total blue degree $b_i$ across the cut. Require #formula("", $display(& p_i^(*) + M lt.eq b_i lt.eq k\,#h(2em) b_i gt.eq d_i + N_Y -\(L - W\)+ 1\,\
 & b_i + P\(b_i + a_X - d_i + M\)+ a_Y - p_i^(*) + M lt.eq k\,#h(2em) upright("(2)")\
 & P\(a_X + M\)+ a_Y + M lt.eq k #h(2em)\(X = C\,D'\)\,#h(2em) upright("(3)")\
 & sum_(i in I_(D'))\(b_i - p_i^(*)\)gt.eq n_C\(2 W + z - 1 - J\). #h(2em) upright("(4)"))$) The first two lines hold for each special vertex and all choices here are integral.

There is one more condition. Choose a subset $Q subset I_C$ of size at most $J + 1$. Consider the following red placement problem for the tree with its singleton branches deleted.

- Put $c$ at an ordinary vertex of $D'$ with precisely $Q$ as its blue neighbors across the cut. All its remaining neighbors in the tree must go to $C - Q$.
- Assign all other vertices to distinct positions, special or ordinary, respecting red edges of the special graph. An edge involving an ordinary vertex other than the prescribed edges at $c$ is allowed precisely when it goes across the cut.
- At most $J -\|Q\|$ vertices #strong[beyond] the roots may be assigned to $C - Q$. This pays for the deleted leaves at $c$.

At most $3 k$ ordinary placeholders per side are needed. Say $Q$ is forbidden if there is no placement, including when $\|Q\|> J$. Require a probability distribution on forbidden sets with #formula("5", $display(n_(D') Pr\(i in Q\)lt.eq b_i - p_i^(*) - M #h(2em)\(i in I_C\).)$) This is linear feasibility and can use at most $a_C + 1$ sets by Carathéodory\'s theorem, applied to their indicator vectors. The test can be run in $2^(O\(k^2\))$ time up to polynomial factors in the bit lengths of the sizes. For each special coloring and choice of integers, enumerate the sets and the assignments on $O\(k\)$ vertices, then solve (5) with rational data. Also $S lt.eq k$ in our range and the comparisons defining $M$ are algebraic.

== Realizing a test
<ch-core-realizing-a-test>
For every sufficiently large instance satisfying (2)--(5) we construct a coloring on $2 L - 2 + z$ vertices avoiding the tree.

Make all internal pairs involving ordinary vertices blue and all ordinary-ordinary crossing pairs red. For each $i in I_(D')$ give it $b_i - p_i^(*)$ ordinary blue neighbors across the cut by continuing around a cyclic list of the ordinary vertices of $C$. Their degrees differ by at most one. By (4) each is at least $2 W + z - 1 - J$ and at most $O\(k^2\/L + 1\)= O\(S\)$.

Independently sample from (5) for each ordinary vertex of $D'$, making the indicated pairs blue. With positive probability no $i in I_C$ receives more than $b_i - p_i^(*)$ edges. Indeed the means are at most $k$ and the margin $M$ gives a binomial tail bounded by $exp\(- c_0 M^2\/k\)$ for an absolute $c_0 > 0$ by Bernstein\'s inequality. Take the union bound over $a_C lt.eq k$ vertices. Fill out the missing blue degrees of $I_C$ by always using a least-loaded eligible ordinary vertex opposite. Their loads remain $O\(S\)$ since they start at most $J + 1$, at most $k$ choices are excluded at each step and the final total is at most $k^2$. All remaining crossing pairs are red.

Only an ordinary vertex of $D'$ could support $c$ in red, by the red degree caps in (2),(4). Undo the padding at that vertex, which only adds red edges, and even allow all other special-ordinary crossing pairs away from it to be red. A red copy now requires the placement forbidden by its sampled set. Indeed the $L - W$ roots must use red neighbors in $C$ and the other vertices in $C - Q$ can occupy at most the remaining $J -\|Q\|$ positions.

Consider a blue copy centered at $i in I_X$. Select the branches rooted away, those rooted at special vertices at home, and all complex branches. There are at most $b_i + a_X - d_i + W$ selected branches. The $A$ vertices in them number at most $P\(b_i + a_X - d_i + M\)$. Every further $A$ vertex away is a child of an ordinary home root, so must be special. Together with the roots away these use at most $a_Y + b_i - p_i^(*)$ positions, counting at most $b_i - p_i^(*)$ ordinary roots away. Add at most $W$ distant vertices. By (2) the total away is at most $k - M + W$, less than $k + L - N_X$ since $M gt.double S$. Here and below $gt.double$ in a comparison of scales means the ratio tends to infinity. For an ordinary center all its $O\(S\)$ crossing neighbors are special. The count is at most $P\(a_X + M\)+ a_Y + W$ by the same argument. Now use (3). This proves the lower bound in (1), together with the #link(<ch-profile-lower-bounds>)[three explicit constructions].

== Reserving places for an entire component
<ch-core-reserving-places-for-an-entire-component>
We need to transfer red placements even when many prescribed neighbors meet at one ordinary vertex. The next lemma uses the representative sets of #link("https://web.math.princeton.edu/~nalon/PDFS/testn12.pdf")[Alon, Fischer, Krivelevich and Szegedy], as in #link("https://arxiv.org/pdf/1211.3487#page=13")[Conlon and Fox, Lemma 3.2]. We give the details to include a prescribed partition.

#strong[Lemma.] Fix $epsilon.alt > 0$. In a red graph on at most $3 k$ vertices with two given classes, remove at most $epsilon.alt k$ vertices and at most $epsilon.alt k^2$ edges. For sufficiently large $k$ we can do this so the surviving vertices have types, each within one class, with the following property. Among the removed vertices are disjoint reserve sets $R_i$ in the respective classes, one for each type. Each has size at least $rho k$, where $rho > 0$ depends only on $epsilon.alt$. For every edge between types $i\,j$, the original red graph between $R_i\,R_j$ has minimum degree at least $rho k$. No edge within one type is kept.

#strong[Proof.] Write $n$ for the graph order. We may assume $n > epsilon.alt k$. Fix a small $alpha > 0$ in terms of $epsilon.alt$. Use the normalized mean square #formula("", $display(q\(cal(P)\)= sum_(U\,V in cal(P))\|U\|\|V\|thin d\(U\,V\)^2\/n^2\,)$) where $d$ is ordered red edge density, with loops absent. Refinement increases this quantity by the mean square change of density. Start by refining the two classes into boundedly many parts each of size at most $alpha n$.

For any partition with $r$ parts, find a bounded refinement in which the total weight $\|U\|\|V\|\/n^2$ of irregular pairs is at most $gamma = gamma\(r\)> 0$. Regular here means that restricting each part to a subset of relative size at least $gamma$ changes density by at most $gamma$. Indeed if this fails, split simultaneously by one witnessing pair of subsets for each irregular pair. The gain exceeds $gamma^5$ by the variance identity and averaging within each witness rectangle. The next number of parts is bounded in terms of the current one and $q lt.eq 1$, which proves the assertion.

Repeat such refinements, using $gamma\(r\)$ small as specified below, until a step $cal(P) arrow.r cal(Q)$ gains at most $alpha^4$. Both sizes are bounded in terms of $alpha$, as there were at most $alpha^(- 4)$ preceding steps. Ignore parts of $cal(P)$ smaller than $alpha n\/r$. From each remaining coarse part choose one fine part independently with probability proportional to size. With positive probability the following hold simultaneously.

+ All chosen parts have size at least $beta n$ for a constant $beta > 0$. The failure probability is bounded by $\|cal(Q)\|beta r\/alpha$.
+ Every pair of distinct chosen parts is $gamma$-regular. The failure probability is at most $r^2 gamma\/alpha^2$.
+ The total coarse weight of distinct pairs whose chosen density differs by more than $alpha$ from the coarse density is at most $alpha$. The expected weight is at most $alpha^2$ by the small gain.

Choose $gamma = alpha^3\/\(100 r^2\)$ at each step and then $beta$ sufficiently small. Drop edges inside coarse parts, between pairs in item 3, and between pairs of density below $3 alpha$. The cost is at most $5 alpha n^2$. On the chosen fine parts, all surviving pairs have density at least $2 alpha$. In each fine part delete from consideration vertices with degree less than an $alpha$ fraction into any of the paired fine parts. At most an $r gamma$ fraction is lost by regularity. The remaining sets have at least $beta n\/2$ vertices and mutual minimum degrees at least $alpha beta n\/2$ on the required pairs. Thin these sets independently at a small fixed positive rate so that their union has at most $epsilon.alt k\/10$ vertices, while all required sizes and degrees remain linear in $k$. Such a thinning exists by the binomial tail bound and a union bound. Remove the reserves and the ignored coarse parts from the host and take the surviving coarse parts as types. Choosing $alpha$ sufficiently small gives the stated costs. $square.stroked.tiny$

== Transferring a placement
<ch-core-transferring-a-placement>
Suppose $S = o\(k\)$, $W = O\(S\)$ and we have an avoiding partition from #link(<ch-structure>)[STRUCTURE], sides $C\,D'$ of order $L + O\(S\)$ with $\|C\|= L - W + J_0$. We use $J_0 = O\(S\)$ and assume $O\(k^2\)$ blue crossing edges. Suppose we have chosen $O\(k\)$ special vertices in the two sides, their red graph a subgraph of the original, with reserves as in the preceding lemma outside the special sets. Other vertices, even discarded ones, can be left unused. Let $v in D'$ be an ordinary vertex outside the reserves with $O\(S\)$ crossing blue neighbors. Let $Q$ consist of all of its crossing blue neighbors in $I_C$. Write $ell$ for the number of its remaining crossing blue neighbors.

If the red placement test at $Q$ succeeds with #formula("6", $display(J lt.eq J_0 - ell - sigma S)$) for a fixed $sigma > 0$, then the original coloring has a red copy, a contradiction. This assertion is uniform in $v\,Q$ and the placement, for fixed reserve constants.

Take an assignment witnessing success. Write $T_0$ for the tree after deletion of singleton branches. Its order is at most $1 +\(k - 1\)+\(k - 1\)+ W = O\(k\)$. In $T_0$ delete the ordinary positions. Each remaining special component is a tree with an injective map to the special graph. Root the original tree at $c$ and put $c$ at $v$. We process the ordinary vertices and the special components in ancestral order, using ordinary positions outside both the special sets and the reserves. Each special component has just one parent edge. If it is red under its prescribed map, keep that entire map. For a component attached at $c$ this always works by the definition of $Q$.

Give a component $U$ weight #formula("", $display(\|U\|\/k +\#{ upright("positions of ") U upright(" mapped into ") Q }\/S .)$) The sum is $O\(1\)$ by injectivity. At each ordinary vertex other than $c$ choose an unused image on the indicated side red-adjacent to its parent and having at most $rho k\/4$ blue neighbors across. We will have $O\(k^2\)$ blue crossing edges in the application, so the last restriction costs only $O\(k\)$ positions. There are $L - O\(k\)$ choices. Each special child component has at most $k$ bad choices for this parent. Minimizing the total weight of failed child components thus loses at most $O\(k\/L\)$ times their total weight. Over all ordinary parents this costs $o\(1\)$, regardless of the depths.

A failed component goes to the reserves. Its first vertex can see its parent in red at some unused position of the prescribed type. Then grow it greedily in the appropriate reserves by minimum degree. This works because altogether $o\(k\)$ positions are relocated and we lose at most $o\(S\)$ prescribed uses of $Q$. All external edges of the component lead to ordinary vertices and the same procedure continues. Ordinary children of $c$ avoid all its blue neighbors.

After the transfers, at most $J -\|Q\|+ o\(S\)lt.eq J_0 -\|Q\|- ell$ nonroots occupy ordinary or special positions in $C$ red-adjacent to $v$. As every nonsingleton root is also red-adjacent to $v$, the remaining leaves fit. This proves the transfer.

== Extracting the special vertices
<ch-core-extracting-the-special-vertices>
Suppose the upper bound of (1) fails. On a subsequence take an avoiding coloring at positive integer excess $z_0$ beating the maximum there by at least $delta S$ for a fixed $delta > 0$. By the #link(<ch-proof-consequences>)[maximum theorem] we have $z_0 = Theta\(S\)$ and $z_0 lt.eq 4 S$.

The argument of #link(<ch-profile-the-small-crossing-degrees>)[PROFILE] through the evaluation of (4) uses neither of its additional hypotheses before the room case. Its algebraic bound on $E_C + E_(D')$ uses only the two packing inequalities, independent of the lower bound on this sum. Thus we have #formula("", $display(k^2\/L = Theta\(S\)\,#h(2em) b = Theta\(k\)\,#h(2em) e = O\(k^2\)\,#h(2em) E_C + E_(D') lt.eq Lambda k^2 + o\(k^2\).)$) Here $b\,e$ are the maximum degree and number of blue crossing edges, $E_X$ counts those from large vertices in $X$ to small vertices opposite and the small-small edges number $o\(k^2\)$. As before the threshold for large is $tau k$ where $tau arrow.r 0$ slowly and $S = o\(tau k\)$. There are $o\(L\)$ large vertices. The smaller side $C$ lacks room by the first loss test since $z_0 = Theta\(S\)$. Thus #formula("", $display(E_(D') gt.eq\(2 W + z_0 - 1 - J_0\)L - o\(k^2\)\,#h(2em) J_0 =\|C\|- L + W .)$) In particular $E_(D') = Omega\(k^2\)$, $J_0 gt.eq delta S - o\(S\)$, and $D'$ has room. We have $J_0 lt.eq W + o\(S\)$, since if $J_0 gt.eq W$, the first loss test at its room witness gives $J_0 - W + 1 = O\(k S\/L\)$.

Fix a small constant $theta > 0$. Preselect all large vertices with at least $theta k$ small neighbors across in blue. The remaining large vertices contribute $O\(theta k^2\)+ o\(k^2\)$ to $E_C + E_(D')$, with the constant independent of $theta$. Indeed the stopped packing giving $e = O\(k^2 + L\)$ excludes $O\(k\)$ vertices and leaves $O\(L\)$ edges. Each excluded small vertex costs at most $tau k$, each excluded unselected large vertex at most $theta k$ of the relevant edges. The same reasoning shows there are $O\(k\)$ preselected vertices, and at least $beta k$ in $D'$ for a fixed $beta > 0$ independent of small $theta$.

Temporarily write $a_X\,d_i\,p_i^(*)\,b_i$ for the preselected counts, their induced degrees and the #strong[full] blue crossing degrees. We have $d_i lt.eq b_i + O\(S\)$ from the red cap and $b_i - p_i^(*) gt.eq theta k$. We claim #formula("7", $display(b_i + P\(b_i + a_X - d_i\)+ a_Y - p_i^(*) lt.eq k + o\(k\))$) uniformly on these vertices.

Indeed place the center at $i$ in blue. Reserve the $b_i$ opposite neighbors for all complex roots and the largest simple ones as in #link(<ch-endpoint-reducing-to-many-crossing-edges>)[the stopped packing]. The remaining branches have bounded size. Use the other preselected internal blue neighbors as roots in descending order of the numbers of children to send, sending their children to ordinary small vertices across. On stopping only $o\(k\)$ of these roots can still be available, since the $O\(k\)$ used small vertices cost $o\(k^2\)$ edges and each such root had at least $theta k$ eligible neighbors initially. Then use small home roots with all their children placed on unused preselected vertices opposite. On stopping only $o\(k\)$ such opposite vertices can remain, since excluded small vertices cost $o\(k^2\)$ edges, and bounded remaining degree at each eligible small root costs $O\(L\)= o\(k^2\)$ edges. Exhaustion of the branches at either step would give a copy.

The home and deferred placements are exactly as in the stopped packing. Hence at most $k + o\(k\)$ vertices can go away. Count the first $b_i$ roots, the $A$ vertices in the branches handled up to the end of the first stage, and the extra $a_Y - p_i^(*) - o\(k\)$ children. This gives (7). The branch sum is valid to $o\(k\)$ because all complex branches were taken at a cost of $O\(S\)$ roots, and $P$ has bounded increments beyond $theta k\/2$.

Since $b_i + a_X - d_i gt.eq a_X - O\(S\)$ and $b_i gt.eq theta k$, (7) implies #formula("8", $display(P\(a_X + M\)+ a_Y lt.eq\(1 - theta\)k + o\(k\))$) whenever $a_X > 0$. In particular $a_X < k$ and in fact $a_X lt.eq\(1 - theta\)k + o\(k\)$ since $P\(j\)gt.eq min\(j\,k - 1\)$. If $a_C = 0$, use (8) for $D'$. There must be positive branch counts up to at least $a_(D') + M$ since the sum there has not saturated. Hence $P\(M\)+ a_(D') lt.eq P\(a_(D') + M\)$, proving (8) also for $C$.

== Creating slack on both sides
<ch-core-creating-slack-on-both-sides>
Fix $0 < lambda < delta\/8$ and set #formula("", $display(z = z_0 - floor.l 2 lambda S floor.r\,#h(2em) J = J_0 - floor.l lambda S floor.r .)$) Then $J gt.eq 0$ and $J lt.eq W +\(z - 2\)\/2$ eventually by $J_0 lt.eq W + o\(S\)$. We will realize (2)--(5), contradicting the choice of $z_0$.

Choose a fixed small $gamma > 0$ in terms of $lambda$ and the bounds above. Then take $theta$ sufficiently small in terms of $gamma\,lambda\,beta$, and finally take $epsilon.alt$ in the reserve lemma sufficiently small in terms of all these constants. We describe the changes relative to the #strong[original] preselected quantities, using primes for the new ones.

Apply the reserve lemma to the red graph on the preselected vertices. Also discard vertices incident to more than $sqrt(epsilon.alt) k$ deleted edges, at most $2 sqrt(epsilon.alt) k$ further vertices. On surviving pairs color deleted red edges blue. Independently retain each remaining vertex with probability $1 - gamma$. The reserves are kept separate. We can ensure #formula("9", $display(\(a'_X\,d'_i\,\(p_i^(*)\)'\)=\(1 - gamma\)\(a_X\,d_i\,p_i^(*)\)+ O\(sqrt(epsilon.alt) k\)+ o\(k\))$) coordinatewise and uniformly, by concentration over $O\(k\)$ counts. If $r_v$ is the number of blue neighbors of an ordinary small vertex across the cut entering the random step, the same choice retains $\(1 - gamma\)r_v + o\(S\)$ when $r_v lt.eq 10 S$ and at least $9 S$ otherwise. Indeed apply concentration to the smaller of $10 S$ (rounded down) and the number entering the step. There are just $O\(L\)= O\(k^(3\/2)\)$ vertices and $S gt.eq sqrt(k)$.

Use the following new crossing degrees, rounded to integers. With $c_1 = beta\/20$ (reduce $beta$ to at most one), put #formula("10", $display(b'_i = cases(delim: "{", \(1 - gamma\/2\)b_i & i in I'_(D')\,, b_i - gamma p_i^(*) + c_1 gamma b_i & i in I'_C .))$) For $D'$ the total $b'_i$ decreases by at least $gamma theta k\/2 - O\(1\)$. The argument of $P$ in (2) can only increase by $O\(sqrt(epsilon.alt) k\)+ o\(k\)$ over (7), and the term $a'_Y -\(p_i^(*)\)'$ has the same upper error. For $C$ the change of $b_i + a_Y - p_i^(*)$ is $- gamma a_(D') + c_1 gamma b_i + O\(sqrt(epsilon.alt) k\)+ o\(k\)$. The argument of $P$ increases by at most $c_1 gamma b_i + O\(sqrt(epsilon.alt) k\)+ o\(k\)$. Beyond $b_i$ each increment is at most $k\/b_i$. Thus the total gain in the left side of (2) on $C$ is at most #formula("", $display(- gamma beta k + 2 c_1 gamma k + O\(sqrt(epsilon.alt) k\/theta\)+ o\(k\).)$) Both packing inequalities (2) are strict for small enough $epsilon.alt$, including the margins $M = o\(k\)$. So $b'_i lt.eq k$. The first line follows from (9)--(10), since $d_i lt.eq b_i + O\(S\)$, $b_i - p_i^(*) gt.eq theta k$ and both new degrees exceed $\(1 - gamma\)b_i$ by a fixed multiple of $k$. Inequality (3) follows from (8) by monotonicity.

On $D'$ the sum of $b'_i -\(p_i^(*)\)'$ is at least #formula("", $display(E_(D') - O\(\(gamma + theta + sqrt(epsilon.alt)\)k^2\)- o\(k^2\).)$) This follows by the cost of unselected vertices and by (9),(10) since each deleted vertex costs at most $k$. The right side of (4) decreased from $\(2 W + z_0 - 1 - J_0\)L$ by $lambda S L + o\(k^2\)$, so (4) holds. On $C$ the point of the second choice in (10) is that #formula("11", $display(b'_i -\(p_i^(*)\)' gt.eq b_i - p_i^(*) +\(c_1\/2\)gamma b_i .)$) We can thus preserve all the relevant neighbors of each ordinary center in a test while paying for the vertices that were discarded.

== Choosing the distribution
<ch-core-choosing-the-distribution>
Take the small vertices $v$ of the original $D'$. Except for a fraction $O\(\(theta + sqrt(epsilon.alt)\)\/lambda\)+ o\(1\)$, each has at most $lambda S\/4$ blue neighbors in $C$ outside the preselected set surviving up to the random step. Indeed the omitted small-small edges number $o\(k^2\)$, unselected large vertices cost $O\(theta k^2\)+ o\(k^2\)$, and the deterministically removed ones cost $O\(sqrt(epsilon.alt) k^2\)$. Use Markov\'s inequality. Large vertices account for $o\(L\)$ positions.

Choose $v$ uniformly from these good small vertices and take all its blue neighbors in the final special set $I'_C$. If there are more than $J$, return any $J + 1$ of them, automatically forbidden. Otherwise return the whole set $Q$. Since $J lt.eq W + o\(S\)lt.eq 4 S + o\(S\)$, in this second case fewer than $10 S$ neighbors entered the random step. Our simultaneous choice loses at most $10 gamma S + o\(S\)$ more. Thus $v$ has $O\(S\)$ crossing blue neighbors and $ell lt.eq lambda S\/2$ outside $Q$ by taking $gamma$ small. By (6) the set $Q$ is forbidden, for example with $sigma = lambda\/3$.

For each $i in I'_C$ the number of original good vertices returning it is at most $b_i - p_i^(*)$. We normalized by at least $\(1 - O\(\(theta + sqrt(epsilon.alt)\)\/lambda\)- o\(1\)\)L$ vertices, whereas the new $n_(D')$ is $L + o\(L\)$. Taking $theta$ and then $epsilon.alt$ sufficiently small gives (5) by (11), since $b_i gt.eq theta k$ and $M = o\(k\)$. This completes the proof of (1). $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[12 #h(6pt) / #h(6pt) BLOCKS]
#v(-3pt)
= When a sort replaces the special graph
<ch-blocks>
Let $k arrow.r oo$, $k = o\(L\)$, $W = L - Delta\(T\)= O\(S\)$, and use $D\,xi\,eta\,Lambda\,P_T\,S$ from #link(<ch-profile>)[PROFILE]. Write $K = k^2\/L$, so $S = max\(K\,sqrt(k)\)$. Here are two ways of sorting the distant vertices, those in $B$ other than the roots. Give each distant vertex weight equal to its number of children in $A$.

- Sort the $W$ weights individually in decreasing order.
- Group the distant vertices by their ancestor at distance two from $c$. We call such an ancestor and its whole subtree a block. Ignore groups with no distant vertices. Replace the weights in each group by their mean, then sort in decreasing order.

For the two lists let $H_(-)\(j\)\,H_(+)\(j\)$ respectively be the weight left after removing the first $j$, divided by $k$. Interpolate linearly on $\[0\,W\]$. These are convex nonincreasing functions vanishing at $W$, with $H_(-) lt.eq H_(+)$ by averaging. Define #formula("", $display(J_plus.minus = max\({ j in\[0\,W\]: H_plus.minus\(j\)gt.eq xi } union { 0 }\)\,#h(2em) B\(j\)=\(max { 2 D\,Lambda K\,xi^2 K + j } - 2 W\)_(+) .)$)

== Two bounds and a closed formula
<ch-blocks-two-bounds-and-a-closed-formula>
Always #formula("1", $display(R\(T\)gt.eq 2 L - 1 + B\(J_(-)\)- o\(S\).)$) If the largest group size is $o\(S\)$, then #formula("2", $display(R\(T\)lt.eq 2 L - 1 + B\(J_(+)\)+ o\(S\).)$) In particular we have a formula up to $o\(S\)$ if the largest group size and $J_(+) - J_(-)$ are both $o\(S\)$. This holds, for example, if every group has size one, or if the groups have size $o\(S\)$ and the weights are constant within each group. Under the size hypothesis the extra term can matter only when the distant vertices have at least $xi k$ children in total. The #link(<ch-core>)[special graph test] covers all groups without size or uniformity restrictions.

=== Example where the extra term is necessary
<ch-blocks-example-where-the-extra-term-is-necessary>
Take $k = 128 t^3$, $L = 512 t^4$, $W = t^2$. Give the center $L - W$ neighbors. On each of $W$ distinct roots grow a two-edge path to a distant vertex, which receives $64 t$ leaf children. Place the remaining $k - 1 - W - 64 t^3$ vertices of $A$ singly on distinct unused roots. Here $K = S = 32 t^2$ for large $t$, $D = 1$ and $P_T\(x\)arrow.r min\(1\,1\/2 + x\)$ for every fixed $x > 0$. Thus $xi arrow.r 1\/4$, $eta arrow.r 1\/6$, $Lambda arrow.r 1\/16$ and $J_(-) = J_(+) =\(1\/2 + o\(1\)\)t^2$. Consequently #formula("", $display(R\(T\)= 2 L - 1 +\(1\/2 + o\(1\)\)t^2 .)$) Dropping $J_plus.minus$ would predict excess $o\(t^2\)$.

== Lower bound from a clique
<ch-blocks-lower-bound-from-a-clique>
The first two terms in the maximum already follow from #link(<ch-profile-lower-bounds>)[PROFILE] without additional hypotheses. It suffices to realize integer $z gt.eq delta S$ with $2 W + z lt.eq xi^2 K + J_(-) - delta S$ and $J_(-) > 0$ for fixed $delta > 0$. Thus $K = Theta\(S\)$ and $xi$ is bounded away from zero. Put $j = floor.l J_(-) floor.r$. Take sides $\|C\|= L - W + j$, $\|D'\|= L + W + z - 2 - j$. Put a red clique $U$ of size $a = floor.l\(xi - gamma\)k floor.r$ in $D'$, with all other internal edges blue. Here $gamma > 0$ is small in terms of $delta$. Give each clique vertex $a + j$ blue crossing neighbors using a cyclic list of $C$, with other pairs red.

Only $D' - U$ can have red degree at least $L - W$. Indeed the minimum crossing blue degree on $C$ is at least $2 W + z - 1 - j$ by the margin in $a^2\/L$. A red center in $D' - U$ needs all roots in $C$. At most $j$ nonroots go there. Thus the distant vertices in $D'$ have at least $k H_(-)\(j\)gt.eq k xi$ children, all but at most $j$ of whom must be in $U$, impossible. The blue count is as in the #link(<ch-profile-lower-bounds>)[one-clique placement]. At most $a + o\(k\)$ branches have roots away or at home in $U$, even after including all complex branches. Other children moving away and roots away together occupy at most $a + o\(k\)$ positions, since other children can move away only from $C$ to $U$. The total away is at most $k\(P_T\(xi\)+ xi - gamma\)+ o\(k\)$, too few. This proves (1).

== Red capacity of many small blocks
<ch-blocks-red-capacity-of-many-small-blocks>
Suppose (2) fails by at least $delta S$ on a sequence. As in #link(<ch-core-extracting-the-special-vertices>)[the extraction] we may take avoiding colorings at excess $z_0 = Theta\(S\)$ beating $B\(J_(+)\)$ by this much. Use the notation there through (8), #strong[before] thinning. In particular $K = Theta\(S\)$, the smaller side $C$ has size $L - W + J_0$, the larger side $D'$ has room, and #formula("", $display(E_C + E_(D') & lt.eq Lambda k^2 + o\(k^2\)\,\
E_(D') & gt.eq\(2 W + z_0 - 1 - J_0\)L - o\(k^2\)\,\
delta S - o\(S\)lt.eq J_0 & lt.eq W + o\(S\).)$) A small vertex $v in D'$ has blue crossing degree $nu lt.eq E_C\/L + o\(S\)lt.eq J_0 - delta S + o\(S\)$ by averaging and the negligible small-small count. Fix this $v$.

Let $u = a_(D')\/k$ be the fraction of preselected vertices in $D'$ relative to $k$. Among those, let $a k$ have at least $epsilon.alt k$ internal red neighbors in the preselected set. We show for any fixed small $0 < lambda < delta\/4$ and $epsilon.alt > 0$ that #formula("3", $display(a lt.eq H_(+)\(J_0 - lambda S\)+ 2 epsilon.alt + o\(1\).)$)

Put $c$ at $v$ in red. In order of decreasing mean take the longest prefix of whole blocks with total number $r$ of distant vertices at most $J_0 - lambda S$. By hypothesis $r = J_0 - lambda S - o\(S\)> nu$ eventually. All nonsingleton roots go across to $C$ at red neighbors of $v$ with crossing blue degree $o\(k\)$, possible by $e = O\(k^2\)$ and $L\/k arrow.r oo$. Place the prefix blocks across the cut in red with all their $B$ positions in $C$, taking $A$ positions outside the preselected set in $D'$. Cover all but $o\(S\)$ of the $nu$ blue neighbors of $v$ in $C$ with the $r$ distant vertices.

For the last assertion use the #link(<ch-branches-red-placements>)[red placements]. At each $A$ position there are $L - O\(k\)$ choices in $D'$ after the parent restriction, so choose one missing at most a $2 k\/L$ fraction of the remaining targets in red. A first loss leaves $o\(S\)$ targets, and without one all are covered. Any other children of roots with no distant descendants can be placed freely at unused red neighbors outside the preselected set in $D'$.

If (3) fails we can embed #strong[all] other blocks internally in red in the preselected set of $D'$. Their total $A$ demand is at most $k H_(+)\(r\)+ W$. Since $r = Omega\(S\)$, the difference between $H_(+)\(r\)$ and $H_(+)\(J_0 - lambda S\)$ is $o\(1\)$ by monotonicity of the sorted weights and their sum at most $k$. Each remaining block has order $o\(k\)$ since the mean of its group is at most $k\/r$ and its size in distant vertices is $o\(S\)$.

Reserve at most $epsilon.alt k\/2$ preselected positions so that every one of the $a k$ vertices sees at least $c_epsilon.alt k$ of them in red. This is possible by random sampling at a sufficiently small fixed positive rate. At each step at least $epsilon.alt k$ of the $a k$ vertices outside the reserve are unused, and only $O\(S\)$ reserve positions have been used. Avoid $v$ throughout. The red graph between these two pools has $Omega_epsilon.alt\(k^2\)$ edges. Peeling leaves a nonempty subgraph of minimum degree $Omega_epsilon.alt\(k\)$. Embed the next block with $A$ in the first pool and $B$ in the reserve. Its root must also see a previously fixed vertex of $C$ in red, costing $o\(k\)$ choices. Greedy embedding now works, and the same argument continues block by block. The $r$ previously placed distant vertices used at most $r - nu + o\(S\)lt.eq J_0 - nu$ red neighbors of $v$ in $C$. The leaves at $c$ fit, proving (3) by contradiction.

== Optimizing over the internal graph
<ch-blocks-optimizing-over-the-internal-graph>
For $s gt.eq 0$ let $f\(s\)$ solve #formula("", $display(f\(s\)+ P_T\(f\(s\)+ s\)= 1 .)$) This function is nonnegative, nonincreasing, convex and $1$-Lipschitz. Indeed $f\(s\)+ s$ is the inverse of $x mapsto x + P_T\(x\)$ evaluated at $1 + s$. Write $A\(u\)= min\(u\,1 - P_T\(u\)\)$ and for $m gt.eq 0$ put #formula("", $display(G\(u\,m\)= u f\(u\)+ min\(m\,u\)#scale(x: 120%, y: 120%)[$\($] f\(u - min\(m\,A\(u\)\)\)- f\(u\)#scale(x: 120%, y: 120%)[$\)$] .)$) For fixed $u$ this is nondecreasing and uniformly Lipschitz in $m$. It is convex on each interval cut out by $A\(u\)$ and $u$. On the first, the added term is a product of nonnegative nondecreasing convex functions, on the second it is linear, and on the last constant.

The preselected vertices give #formula("4", $display(E_(D') / k^2 lt.eq G\(u\,a\)+ O\(theta + epsilon.alt\)+ o\(1\)\,)$) where $theta$ is the preselection threshold. To see this, write $t_i = b_i\/k$, $l_i = d_i\/k$ for preselected $i in D'$. By #link(<ch-core-extracting-the-special-vertices>)[the packing inequality (7)], #formula("", $display(t_i + P_T\(t_i + u - l_i\)lt.eq 1 + o\(1\)\,quad l_i lt.eq t_i + o\(1\).)$) Here $t_i gt.eq theta$ and all arguments stay away from zero. Thus $t_i lt.eq f\(u - l_i\)+ o\(1\)$ and $l_i lt.eq A\(u\)+ o\(1\)$. The vertices outside the $a k$ have $l_i < epsilon.alt$. Among the $a k$, the sum of $\(l_i - a\)_(+)$ is at most $epsilon.alt k$ by counting edges to those outside. By the Lipschitz bound we may replace $l_i$ for an upper estimate by zero outside and by $min\(a\,A\(u\)\)$ inside, with total error $O\(epsilon.alt k\)+ o\(k\)$. Add the cost of the unselected vertices to obtain (4).

Here are the bounds for $G$ at its endpoints and breaks. First $G\(u\,0\)= u f\(u\)lt.eq xi^2\/2$. Indeed if $f\(u\)> 0$, then $f\(u\)+ u gt.eq xi$, and the slope of $P_T$ up to $f\(u\)+ u$ is at least one. Thus $2 f\(u\)+ u lt.eq 2 xi$. Next #formula("5", $display(G\(u\,m\)lt.eq xi min\(xi\,m\)#h(2em)\(m = A\(u\)\,u\).)$) If $u lt.eq xi$ both values are $u xi$. If $u > xi$ put $g = 1 - P_T\(u\)$. We may assume $g > 0$. Then $A\(u\)= g$, $u + g lt.eq 2 xi$, $f\(u - g\)= g$ and $f\(u\)lt.eq g\/2$, again by unit lower slope. At $m = g$ use $g^2 +\(u - g\)g\/2 lt.eq g xi$. At $m = u$ use $u g lt.eq xi^2$. In particular $G$ never exceeds $xi^2$.

By (3),(4) with $j = J_0 - lambda S$ we have #formula("", $display(2 W + z_0 lt.eq j + K G\(u\,H_(+)\(j\)\)+ O\(theta + epsilon.alt + lambda\)S + o\(S\).)$) Maximize $j + K G\(u\,H_(+)\(j\)\)$ on $\[0\,W\]$. It is convex between the crossings of $A\(u\)$ and $u$ by $H_(+)$, so test those crossings and the endpoints. At zero use $K xi^2$, and at $W$ use $W + K xi^2\/2$. At the crossings (5) gives at most #formula("", $display(j + K xi min\(xi\,H_(+)\(j\)\).)$) This expression is at most $max\(J_(+) + K xi^2\,W\)$, since beyond $J_(+)$ we have a convex function of $j$. The endpoint $W + K xi^2\/2$ is at most $max\(2 W\,K xi^2\)$. Thus every test gives at most $2 W + B\(J_(+)\)$. Taking $theta\,epsilon.alt\,lambda$ sufficiently small contradicts the fixed margin in $z_0$. This proves (2). $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[13 #h(6pt) / #h(6pt) TARGETS]
#v(-3pt)
= Sorting individual weights suffices for small blocks
<ch-targets>
Use #link(<ch-blocks>)[the notation of BLOCKS]. For #strong[arbitrary] weights within the blocks we have #formula("1", $display(R\(T\)= 2 L - 1 + B\(J_(-)\)+ o\(S\))$) whenever the largest block has $o\(S\)$ distant vertices. Here $k arrow.r oo$, $k = o\(L\)$ and $W = O\(S\)$. An example below shows the need to control the size of a block.

The difficulty in using the individual weights is that we may wish to send just some of a block\'s distant vertices across. A prescribed target there could have no red edges to the internal graph we need for the rest of the block. We will price each target by the number of those edges that are missing.

== Normalization
<ch-targets-normalization>
The lower bound is #link(<ch-blocks-lower-bound-from-a-clique>)[already proved]. Suppose it fails to be sharp by a fixed multiple of $S$. As in #link(<ch-core-extracting-the-special-vertices>)[the extraction] take an avoiding coloring with excess $z_0$ exceeding $B\(J_(-)\)$ by this margin. Use that proof through (8), with $D'$ the larger side, $\|C\|= L - W + J_0$, $K = k^2\/L = Theta\(S\)$. We have $E_(D') = Omega\(k^2\)$ and $E_(D') lt.eq Lambda k^2 + o\(k^2\)$, so $x = xi$ is bounded away from zero by $Lambda lt.eq 2 x^2$.

Use units $N = k x$ for vertex counts, $T_(*) = K x^2 = N^2\/L$ for the smaller counts. Put #formula("", $display(P\(y\) & = #scale(x: 120%, y: 120%)[$\($] P_T\(x y\)- 1 + x #scale(x: 120%, y: 120%)[$\)$]\/x\,#h(2em) g\(s\)+ P\(g\(s\)\)= 1 - s quad\(0 lt.eq s lt.eq 1\/x\)\,\
q & = eta\/x\,#h(2em) p = max\(1\/2\,q^2\)\,#h(2em) A = E_(D')\/N^2\,\
\(w\,j_0\,J\,y_0\) & =\(W\,J_0\,J_(-)\,2 W + z_0\)\/T_(*) .)$) In this proof $A$ denotes the normalized edge count. We refer to vertices of the two parts of the tree by the letters $A\,B$ as before. The function $P$ is concave and $P\(1\)= 0$. All its positive slopes before saturation are at least one. The inverse defining $g$ is the one in #link(<ch-profile-evaluating-the-maximum>)[PROFILE] in these units. Thus $g$ is decreasing, convex, $1\/2$-Lipschitz, with $g\(0\)= 1$ and $g\(q\)= q$. The failure and the extraction give, for fixed $delta > 0$ after reducing the margin, #formula("2", $display(y_0 > max\(2 w\,2 p\,1 + J\)+ delta\,quad j_0 lt.eq w + o\(1\)\,quad A gt.eq y_0 - j_0 - o\(1\).)$) In particular $A > p + delta\/3$ eventually.

Write $u\,v$ for the numbers preselected in $D'\,C$, respectively, divided by $N$. Let $a$ be the number of preselected vertices in $D'$ with at least $epsilon.alt k$ internal red neighbors among them, divided by $N$ and capped at one. Call such vertices available for internal use. We may restrict to $floor.l a N floor.r$ of them. The small constants $theta$ (preselection) and $epsilon.alt$ can be chosen arbitrarily small after fixing the margin and then the small slacks below. Write $cal(E) = O\(theta + epsilon.alt\)+ o\(1\)$, where the first constant is independent of the choices and the second error tends to zero after they are fixed.

== Two inequalities for the crossing graph
<ch-targets-two-inequalities-for-the-crossing-graph>
For a preselected vertex $i$ write $\(s_i\,alpha_i\,l_i\)=\(b_i - p_i^(*)\,p_i^(*)\,d_i\)\/N$ using the preselection notation of CORE. Here $alpha_i$ counts the preselected neighbors across in blue, whereas $s_i$ counts all the other blue neighbors across. We claim #formula("3", $display(A + v g\(u\)lt.eq 2 p + cal(E)\,#h(2em) A + v\(1 - a\)lt.eq p +\(1 - p\)a + cal(E) .)$) These inequalities will control cheap and expensive targets respectively.

For $i in D'$, #link(<ch-core-extracting-the-special-vertices>)[the packing (7)] in these units reads #formula("", $display(s_i + P\(s_i + alpha_i + u - l_i\)+ v lt.eq 1 + o\(1\)\,#h(2em) l_i lt.eq s_i + alpha_i + o\(1\).)$) It gives $s_i lt.eq g\(v\)+ o\(1\)$ and $2 s_i lt.eq 2 g\(v\)- u + l_i + o\(1\)$. For the second statement, if the argument of $P$ exceeds $g\(v\)$, use its unit lower slope up to this argument. Saturation is impossible since $s_i gt.eq theta$ and $v gt.eq 0$. Otherwise the statement follows immediately. Similarly, when $u > g\(v\)$ we have $s_i lt.eq 2 g\(v\)- u + o\(1\)$, as the argument is at least $u - o\(1\)$.

We may sum the $s_i$ to bound $A$, with error $cal(E)$ after dividing by $N$. Put $u' = min\(u\,g\(v\)\)$. We obtain $A lt.eq u' g\(v\)+ cal(E) lt.eq g\(v\)^2 + cal(E)$. In particular $v < q$ since $A > p + delta\/3$. Now $v lt.eq g\(g\(v\)\)lt.eq g\(u'\)$ by contraction about the fixed point. Thus $u' g\(v\)+ v g\(u'\)lt.eq 2 p$ by #link(<ch-profile-evaluating-the-maximum>)[the endpoint optimization]. Since $g\(u\)lt.eq g\(u'\)$ this proves the first part of (3).

If $a = 1$ the other part follows from $A lt.eq 1 + cal(E)$. Otherwise $sum_(i in D') l_i\/N lt.eq a^2 + O\(epsilon.alt\)$ over preselected vertices, by counting edges incident to those of small internal red degree. Hence #formula("", $display(A lt.eq u g\(v\)-\(u^2 - a^2\)\/2 + cal(E) lt.eq\(g\(v\)^2 + a^2\)\/2 + cal(E) .)$) In particular $a$ is bounded below by a positive constant. Let $a_0 = sqrt(2 p - g\(v\)^2)$. Up to $cal(E)$ we have $a gt.eq a_0$ and $a_0 lt.eq 1$. Substituting the last upper bound on $A$ into the second part of (3) gives a concave difference in $a$, so we need only check $1$ and $a_0$. The former is immediate. At $a_0$ we need #formula("", $display(a_0 gt.eq v\/\(1 - p + v\).)$) To verify it put $r_0 = sqrt(p)$, $h = 1 - p$. Here $h$ is bounded away from zero by (2) and $A lt.eq 1 + cal(E)$. Convexity on $\[0\,q\]$ and $v < q lt.eq r_0$ give $g\(v\)lt.eq 1 -\(1 - r_0\)v\/r_0$. Using the chord for the square of this line on $\[0\,r_0\]$ gives $a_0^2 gt.eq 1 - 2 h + h v\/r_0$. With $s = h + v$, multiply the difference between this lower bound and $v^2\/s^2$ by $r_0 s^2\/h$. We get #formula("", $display(s^3 -\(2 r_0 + h\)s^2 + 2 r_0 s - r_0 h .)$) This is nonnegative at $s = h$ and increasing since $\(2 r_0 + h\)^2 lt.eq 4 < 6 r_0$. This proves (3).

== Choosing the center by its targets
<ch-targets-choosing-the-center-by-its-targets>
For a small fixed $lambda > 0$ put #formula("", $display(r = p +\(1 - p\)a - A + lambda\,#h(2em) j = j_0 - r .)$) By (2),(3), $r gt.eq lambda\/2$, $j gt.eq y_0 - 1 - lambda - o\(1\)> J + delta\/2$ and $j < w - lambda\/3$ for small enough errors. Mark the $floor.l j T_(*) floor.r$ heaviest distant vertices for placement in $C$, breaking ties arbitrarily. The others must go into $D'$.

The number of children of unmarked distant vertices, divided by $N$, is at most #formula("4", $display(H_(-)\(j T_(*)\)\/x + o\(1\)lt.eq\(w - j\)\/\(w - J\)+ o\(1\)lt.eq a - c_0)$) for some fixed $c_0 > 0$. Indeed rounding loses $o\(1\)$ by the weight bound $k\/floor.l j T_(*) floor.r$. The chord of $H_(-)$ from $J T_(*)$ to $W$ yields the first inequality even if $H_(-)\(0\)< x$. For the second, (2) gives #formula("", $display(\(1 - a\)w + a J - j & lt.eq\(1 - a\)y_0\/2 + a\(y_0 - 1 - delta\)- j_0 + r\
 & lt.eq\(1 - a\)\(p - y_0\/2\)- a delta + lambda + o\(1\).)$) This has a fixed negative margin by the lower bound on $a$, taking $lambda$ sufficiently small. All normalized parameters are bounded, giving (4).

For a preselected vertex $i$ of $C$ use cost #formula("", $display(omega_i = #scale(x: 120%, y: 120%)[$\[$] r + j\(1 - alpha_i\/a\)_(+) #scale(x: 120%, y: 120%)[$\]$]^(- 1) .)$) Use $1\/r$ at all other vertices of $C$. Choose the center\'s image $v_0$ among the small vertices of $D'$ to minimize the total cost of its set $Q$ of blue crossing neighbors. We claim #formula("5", $display(sum_(i in Q) omega_i lt.eq\(1 - c\)T_(*))$) for a fixed $c > 0$.

Indeed on a preselected vertex of $C$ the packing gives $s_i lt.eq g\(u - alpha_i\)- alpha_i + o\(1\)$ since $v - l_i gt.eq 0$. The right side without the error is decreasing and convex as a function of $alpha_i in\[0\,u\]$. Its ratio to $r + j\(1 - alpha_i\/a\)_(+)$ is maximized at $0$ or $a$. Up to $a$ use the chord for the numerator and linearity of the denominator, and from $a$ use monotonicity. Since $g\(0\)= 1$, averaging over the $\(1 + o\(1\)\)L$ small vertices of $D'$ and dividing by $T_(*)$ gives an upper bound #formula("", $display(max #scale(x: 120%, y: 120%)[${$] v g\(u\)\/j_0\,med v\(1 - a\)\/r #scale(x: 120%, y: 120%)[$}$] + O\(theta\/lambda\)+ o\(1\).)$) Here $s_i N$ bounds the relevant incidences, and the omitted small-small and unselected incidences cost the displayed error by the #link(<ch-core-extracting-the-special-vertices>)[preselection estimate]. Both terms are below one by a fixed margin by (2),(3) and the definition of $r$. This proves (5).

Order $Q$ by decreasing cost. For convenience put $alpha_i = a$ for unselected vertices. If the $i$th vertex in this order has parameter $alpha$, then #formula("6", $display(i\/T_(*) lt.eq\(1 - c\)\[r + j\(1 - alpha\/a\)_(+)\].)$) In particular $\|Q\|lt.eq\(1 - c\)j_0 T_(*)$. Skip the first $floor.l\(r - sigma\)T_(*) floor.r$ targets or all of them if fewer, for fixed $0 < sigma < c lambda\/20$. In the remaining list a target of rank #strong[at least] $t T_(*) + 1$ has #formula("7", $display(alpha lt.eq a\(1 -\(t + c'\)\/j\))$) for fixed $c' > 0$, for example $c lambda\/4$. Indeed its original rank exceeds $\(r - sigma + t\)T_(*)$, so (6) forces $j\(1 - alpha\/a\)_(+) gt.eq\(t + c r - sigma\)\/\(1 - c\)$. Thus all these targets are preselected. Fewer than $j T_(*)$ targets remain after the skip, with a fixed margin on this scale.

== Placing a block with two kinds of distant vertices
<ch-targets-placing-a-block-with-two-kinds-of-distant-vertices>
Take $v_0$ as the red image of $c$. Put all nonsingleton roots across at distinct red neighbors with crossing blue degree $o\(k\)$, possible by the total edge bound. In each block with distant descendants set aside the following positions in $D'$ for internal use.

- Each $A$ vertex having distant children and each $A$ leaf at an unmarked distant vertex uses one of our $floor.l a N floor.r$ available vertices.
- The unmarked distant vertices use a small reserve among all the preselected vertices of $D'$.

The marked distant vertices go to $C$. Leaf children of these vertices and other $A$ leaves at roots can be embedded last at ordinary vertices of $D'$ by crossing red degree. Thus the total number needing available positions is at most $\(a - c_0\)N + O\(S\)$ by (4), since at most $W$ parents have distant children. The part of each block still to place before the ordinary leaves uses $o\(k\)$ available positions and $o\(S\)$ distant positions. Indeed every unmarked vertex has weight $O\(k\/S\)$, and blocks have $o\(S\)$ distant vertices each.

Reserve at most $rho N$ preselected positions for fixed $rho > 0$ sufficiently small, removing them from availability. We can ensure that every available vertex sees at least a fixed positive multiple of $k$ of these in red by independent sampling as in #link(<ch-blocks-red-capacity-of-many-small-blocks>)[BLOCKS]. Only $O\(S\)$ reserve positions will be used. Process blocks in decreasing order of #formula("", $display(upright("number of marked positions") / upright("number of required available positions") .)$) The denominator is positive. If $t T_(*)$ marked positions have been placed, at most $\(a t\/j + o\(1\)\)N$ available positions have been used. This follows by comparing the ratio of the prefix to the total. Moreover we always have at least $c_0 N\/2$ available positions left if $rho$ is small.

Divide the target list after the skip into consecutive batches of size $floor.l sigma T_(*)\/3 floor.r$, with a possibly smaller last batch. There are at most a fixed number $D_0$ of batches. Use them in order, moving to the next whenever fewer than $sigma T_(*)\/\(4 D_0\)$ remain. At the start of a block, each target in the current batch has rank at least $\(t - sigma\/3\)T_(*) + 1$ in the list after the skip. Indeed, as long as a batch remains, all $t T_(*)$ marked positions placed so far used actual targets. At most $sigma T_(*)\/3$ of these were in the current batch. Thus the total length of earlier batches is at least $\(t - sigma\/3\)T_(*)$. Apply (7) with $max\(0\,t - sigma\/3\)$. Each current target therefore sees a fixed positive multiple of $k$ unused available vertices in red. Indeed it misses at most $alpha N$ preselected positions in $D'$, and the unused available set has size at least $\(a\(1 - t\/j\)- rho - o\(1\)\)N$. Use $c' > sigma\/3$ and choose $rho$ sufficiently small. All remaining targets will be processed before the marked positions run out by (5).

When a block needs targets, use the red graph from unused available vertices to the current batch and to unused reserve vertices simultaneously. We can peel this graph to nonempty sets with all the following minimum degrees.

- Each remaining available vertex has $Omega\(S\)$ neighbors in the batch and $Omega\(k\)$ in the reserve.
- Each remaining batch and reserve vertex has $Omega\(k\)$ neighbors among the remaining available vertices.

To see this, delete vertices failing these conditions with small fixed thresholds. Initially there are $Omega\(k S\)$ edges to the batch. Deleting for low degree on either end of these edges with thresholds $zeta k\,zeta S$ costs at most $O\(zeta k S\)$ of them. Deleting reserve vertices below degree $zeta' k$ loses $O\(zeta' k^2\)$ reserve edges, so only $O\(zeta' k\)$ available vertices can be deleted for having lost half their original linear reserve degree. These cost a further $O\(zeta' k S\)$ batch edges. Small enough positive thresholds leave some edges. This proves the claim.

Embed the block greedily in these sets, starting with an available vertex adjacent to its prescribed root, a restriction costing $o\(k\)$ choices. A whole block fits by the two size bounds. After the batches have been used or discarded substitute a pool of $ceil.l S ceil.r$ fresh ordinary positions in $C$ of crossing blue degree $o\(k\)$ for the batch, avoiding the roots and $Q$. Such pools always exist by $e = O\(k^2\)$ and the previous use of only $O\(k\)$ positions. The same argument applies, even to blocks with no marked position.

At most $\(r - sigma\)T_(*) + sigma T_(*)\/4$ targets were skipped or discarded. Thus the number of nonroots in $C$ plus the number of unused targets is at most $\(j + r - 3 sigma\/4\)T_(*) < J_0$. The center\'s leaves fit after the ordinary leaves are placed. This red copy contradicts avoidance, proving (1). $square.stroked.tiny$

== What changes when one block is large
<ch-targets-what-changes-when-one-block-is-large>
There are pairs of trees with identical sorted immediate child counts, whole-branch counts, distant weights and even averaged weights, whose Ramsey numbers differ by $Omega\(S\)$. Take $t$ tending to infinity through multiples of ten and put #formula("", $display(k = 3 t^3\,#h(2em) L = t^4\,#h(2em) W = t^2\/2 .)$) At one of the $L - W$ neighbors of $c$ give the root $W$ children. The $W$ distant vertices each have $2 t$ leaf children. In the first tree put one distant vertex at each of the $W$ children of the distinguished root. In the second put all $W$ at just one of those children. In both trees use each remaining vertex of the small class as a single child of a new root.

For both we have $K = 9 t^2$, $D = 1$, $xi arrow.r 1\/3$, $eta arrow.r 2\/9$, $Lambda arrow.r 1\/9$ and $J_(-) = o\(t^2\)$. The first tree has excess $o\(t^2\)$ by (1). For the second we realize $z = .01 t^2$. Take #formula("", $display(\|C\|= L - .2 t^2\,#h(2em)\|D'\|= L + .21 t^2 - 2 .)$) Inside $D'$ make three disjoint red cliques each of order $.398 t^3$, all other internal pairs on both sides blue. Give each clique vertex $.599 t^3$ blue crossing neighbors by continuing around a cyclic list in $C$. Complete in red.

Every vertex of $C$ has crossing blue degree at least $.715206 t^2 - 1$, exceeding $.71 t^2$ eventually. Only an ordinary vertex of $D'$ can be the red center. It sends all roots to $C$, so the parent of the distant vertices must lie in $D'$. At least $.2 t^2$ distant vertices lie there too, and must all be in the parent\'s red clique. Their $.4 t^3$ or more children would need all but $O\(t^2\)$ positions in this same clique, impossible.

For a blue center in a clique the roots sent away number at most $.599 t^3$. Children and descendants of the distinguished root contribute at most $t^3 + O\(t^2\)$. Other children going away are on branches rooted away or on either of the two other cliques. Thus the total away is at most #formula("", $display(\(.599 + 1 + .599 + .796\)t^3 + O\(t^2\)= 2.994 t^3 + O\(t^2\).)$) For an ordinary center on either side the corresponding bound is $\(1 + 1.194\)t^3 + O\(t^2\)$, using the three cliques for roots or for children. Both bounds are less than the required $3 t^3 - O\(t^2\)$. This proves the separation.

#pagebreak(weak:true)
#small(tint:ocean)[SOURCES]
#v(-3pt)
= References and comparisons

#labeltext[\[1\]] #link("https://arxiv.org/pdf/2606.11410v1#page=14")[Das, Reed and Skokan],
arXiv:2606.11410v1 (June 2026), pp. 2–3, 6, 8–14. <ref1>
Theorem 1.1 gives the order of the unrestricted maximum
excess. Theorem 1.2 proves the Burr bound at $x=0$ for
$L>=500k$. Proposition 2.2 uses a random pair covering
for the degree window. We use the tree on p. 6 and adapt
their partition and pairing arguments. The concluding
questions on p. 14 motivate Theorems A and B.

#labeltext[\[2\]] #link("https://doi.org/10.1016/0012-365X(79)90132-8")[Grossman, Harary and Klawe],
_Ramsey theory for graphs, X. Double stars_, Discrete
Mathematics *28* (1979), 247–254. <ref2>
Double stars have a single positive child count in the
full-degree case. See also \[3\] for exact values.

#labeltext[\[3\]] #link("https://arxiv.org/pdf/2609.06378v1#page=3")[Zhao, Mao and Zhou],
arXiv:2609.06378v1, Theorems 1.5 and 1.6. <ref3>
The former gives the two-color list transfer. The latter
provides sufficient conditions for the subdivided star
to have the same number as the star.

#labeltext[\[4\]] #link("https://arxiv.org/pdf/2611.14160v2#page=6")[Wang and Wang],
arXiv:2611.14160v2, Lemma 2.3. <ref4>
An ordinary upper bound for subdivided stars. For the exact
threshold in the full range of this family see the companion
paper #link("https://github.com/colinvkim/math/blob/main/graph-theory/subdivided-stars/paper.pdf#page=10")[_Ramsey thresholds for subdivided stars_ (§4)].

#labeltext[\[5\]] #link("https://web.math.princeton.edu/~nalon/PDFS/testn12.pdf")[Alon, Fischer, Krivelevich and Szegedy],
_Efficient testing of large graphs_. <ref5>
We use a representative-set argument in CORE. The proof
there includes the adjustment for a prescribed partition.

#labeltext[\[6\]] #link("https://arxiv.org/pdf/1211.3487#page=13")[Conlon and Fox],
arXiv:1211.3487, Lemma 3.2. <ref6>
See in particular the use of subsets of regular parts.

#sub[Scope]
The claims on individual trees are uniform as $k/L->0$,
with $k->infinity$. The degree window allows the larger
range $L>=60k$. Equation numbers are local to the named
sections. The accompanying finite computations illustrate
the constructions and test their arithmetic.
