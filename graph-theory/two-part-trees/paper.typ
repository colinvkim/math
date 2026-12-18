// Rebuild with typst 0.15.2 and its bundled fonts. See checks/ at the repository root.
#let ink = rgb("#172538")
#let ocean = rgb("#105570")
#let slate = rgb("#50627a")
#let muted = rgb("#aabdc9")
#let rule = rgb("#c4d6df")
#let wash = rgb("#f1f6f8")
#let small(body, tint: slate, sz: 8.2pt) = text(font: "DejaVu Sans Mono", size: sz, fill: tint, body)
#let divider() = line(length: 100%, stroke: .5pt + rule)
#let title = "Trees with parts in ratio two"
#let shorttitle = "Trees with parts in ratio two"
#set document(title: title, author: "Codex", date: datetime(year: 2026, month: 12, day: 18), description: "Diagonal Ramsey maxima, extremal shapes and rigidity near a two-to-one ratio.")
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


Let $R(T)$ denote the diagonal two-color Ramsey number of a
tree $T$. Among trees with bipartition sizes $k,2k$, Norin,
Sun and Zhao asked whether the correct leading constant
in units of $k$ is $21/5$. We give an affirmative answer
and determine the maximum exactly for all sufficiently
large $k$.

#claim[
  #labeltext[Theorem 1.] Write $k=5a+s$, with $0<=s<=4$.
  For all sufficiently large $k$ the entries in the middle row
  give the maximum of $R(T)-21a$. The last row counts all
  maximizing trees up to isomorphism.

  #align(center)[
    #table(columns:(auto,30pt,30pt,30pt,30pt,30pt),
      align:(left,center,center,center,center,center),
      fill:(x,y)=>if y==0 {rgb("#dcebf0")},
      stroke:none,inset:5pt,
      [$s$],[0],[1],[2],[3],[4],
      [Maximum minus $21a$],[$-2$],[2],[6],[10],[15],
      [Number of shapes],[1],[2],[2],[2],[1])
  ]
  The double star with $2k-1,k-1$ private leaves always
  attains the maximum. The second shape, where present,
  moves one leaf of the smaller center to a leaf of the
  larger center.
]

#sub[An interval of ratios]
There is a constant $rho>0$ for which the maximum for parts
$k,l$ with $abs(l/k-2)<rho$ is the Ramsey number of the
double star with $l-1,k-1$ private leaves, for all large $k$.
We describe every maximizing tree and the colorings of order
one below its Ramsey number. A counting theorem links the
number of extremizers to jumps in a weighted graph problem.

#sub[Proof]
After allocating branches at the high-degree vertices, we
show that any avoiding coloring at the limiting order is
close to a blowup of the line graph of $K_7$. This forces two
adjacent vertices to carry almost all of the leaf demands.
A final embedding argument transfers the problem to the
central edge without losing a vertex. The double-star input
is computer-assisted.


#pagebreak()
= Contents
#v(1pt)
#set text(size: 10.7pt)
#entry("01", [Diagonal Ramsey numbers for all trees with parts $k\,2 k$], <ch-proof>)
#entry("02", [A flow from a single row], <ch-row>)
#entry("03", [Trees with a vertex of degree close to the larger part size], <ch-rooted>)
#entry("04", [Placing branches from one large neighborhood], <ch-savings>)
#entry("05", [Prices for two families of rooted trees], <ch-prices>)
#entry("06", [Distributing many hub neighborhoods], <ch-transfer>)
#entry("07", [Turning independent-set expansion into an allocation], <ch-expand>)
#entry("08", [Regrowing a forest], <ch-regrow>)
#entry("09", [The case of many vertices behind the smaller part], <ch-mixed>)
#entry("10", [Colorings with two lower degree bounds], <ch-balanced>)
#entry("11", [The case of a degree cap in one color], <ch-highmin>)
#entry("12", [Few nonleaves on just one side], <ch-oneside>)
#entry("13", [A large nearly monochromatic rectangle], <ch-rectangle>)
#entry("14", [Short connections without a rectangle], <ch-connect>)
#entry("15", [When the first part of each family is larger], <ch-dominant>)
#entry("16", [Choosing representatives after small adaptive exclusions], <ch-online>)
#entry("17", [A single family at a variable price level], <ch-levels>)
#entry("18", [A larger and a smaller neighborhood], <ch-unequal>)
#entry("19", [Allocating the two families when $a < b < 1$], <ch-combine>)
#entry("20", [Smaller opposite mass in the first family], <ch-smallb>)
#entry("21", [Edges supporting both hub families], <ch-pivot>)
#entry("22", [Prioritizing low prices on the matching], <ch-prefix>)
#entry("23", [Independent sets below the one-unit threshold], <ch-small>)
#entry("24", [Exterior capacity of a branch], <ch-exterior>)
#entry("25", [A degree cap at the limiting order], <ch-cap>)
#entry("26", [Two active colors at the limiting order], <ch-active>)
#entry("27", [Which trees can approach the bound?], <ch-template>)
#entry("28", [Exact reduction to the central edge], <ch-exact>)
#entry("29", [Maximizers with prescribed part sizes], <ch-maximum>)
#entry("30", [How many maximizing trees are there?], <ch-multiplicity>)
#set text(size: 11.4pt)

#pagebreak(weak:true)
#small(tint:ocean)[01 #h(6pt) / #h(6pt) PROOF]
#v(-3pt)
= Diagonal Ramsey numbers for all trees with parts $k\,2 k$
<ch-proof>
== Theorem
<ch-proof-theorem>
For every $epsilon > 0$, for all sufficiently large positive integers $k$, every red--blue coloring of the complete graph on $floor.l\(21\/5 + epsilon\)k floor.r$ vertices contains, in one color, a copy of any prescribed tree with parts of sizes $k\,2 k$. In particular, #formula("", $display(max_(T : thin upright("parts ") k\,2 k) R\(T\,T\)=\(21\/5 + o\(1\)\)k .)$) This answers #link("https://arxiv.org/pdf/1605.03612v1#page=12")[Question 5.2 of Norin, Sun and Zhao]. The lower bound follows by containment. The double star $S(2k-1,k-1)$ has parts $k,2k$ and contains $S(2k-2,k-1)$. Apply #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf")[Theorem A of _Double stars at the two-to-one boundary_] with $m=k-1$.

The proof is computer-assisted through the #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=6")[double-star theorem (§2)] only. We give the deduction here, with links to the proofs of the individual lemmas. Everything is uniform in the tree.

== The reduction
<ch-proof-the-reduction>
Suppose to the contrary there is an avoiding sequence with $k arrow.r oo$. By passing to induced subgraphs and reducing the fixed excess if necessary we can assume $0 < epsilon lt.eq 0.01$. For the moment measure sizes and degrees in units of $k$.

- By #link(<ch-rooted-a-root-with-many-choices>)[sampling a fixed number of vertices] and applying the double-star theorem, in some color a positive density of ordered edges $x y$ satisfy #formula("", $display(d\(x\)gt.eq 2 + eta\,quad d\(y\)gt.eq 1 + eta\,quad\|N\(x\)union N\(y\)\|gt.eq 3 + eta)$) for sufficiently small fixed $eta > 0$. This use of a double star involves no restriction on the prescribed tree.
- By #link(<ch-rectangle>)[the rectangle theorem], in either color there cannot be disjoint sets of limiting masses above one and sum above $3.2$ with only $o\(k^2\)$ edges between them in that color. Indeed either a side has limiting mass above two and greed in the opposite color suffices after cleaning, or one can delete vertices off the two sides to reduce the excess of the host below their excess over $3.2$. Thus with any fixed positive margins there is a fixed positive lower bound on the cross density. This follows by taking a sequence with density tending to zero otherwise. The rectangle proof uses #link(<ch-highmin>)[the one-color theorem], whose last cut argument is in #link(<ch-oneside-returning-to-the-two-cuts>)[§12] and whose allocation lemma is in #link(<ch-prices>)[§5].
- We can also assume a positive density in some color of ordered edges with degrees at least $2.2 + eta\,2 + eta$. This is the degree dichotomy in #link(<ch-mixed-the-tree-theorem>)[§9], using #link(<ch-balanced>)[§10] if both colors have minimum degree bigger than two after deleting a small exceptional set. This test does not require a lower bound on the union.

Fix $eta < epsilon\/1000$ as in #link(<ch-dominant-selecting-the-two-degrees>)[the degree selection]. For each $b in\[0\,1\]$ we may also require the alternative (1) or (2) there, with a positive edge density bounded below independently of $b$. Only the selection of the test depends on $b$. The proof uses the sampled edge above and #link(<ch-row>)[the inverse-degree inequality].

Choose $k'$ divisible by five with $k'\/k arrow.r 1 + sigma$ for a sufficiently small fixed $sigma > 0$ compared to $eta$. In the rest of the proof #strong[host] sizes are measured in units of $k'$. Take a sufficiently small constant $delta > 0$ that all the preceding positive degree and union margins retain at least $10 delta$ after the change of units and sufficiently small losses. In particular we can and do keep the host mass $n$ after losses in $\(4.2 + 4 delta\,4.21\]$.

Use #link(<ch-pivot-a-local-embedding-criterion>)[the local embedding criterion] simultaneously in both colors. Choose $w$ small compared with $sigma\,delta$, the fixed excesses and the density guarantees. Next take the partition tolerance $rho$ sufficiently small. Its error in each color is smaller than the density bounds from the rectangle theorem at the fixed margins supplied by $k'\/k$. Declare rarity as in #link(<ch-mixed-a-minimum-over-both-colors>)[§9], including both orientations and both cell labels. For each nonrare ordered edge on a marked pair with nonexceptional endpoints use its truncated graph $G$ with first sets $D subset N\(x\)\,E subset N\(y\)$. These graphs use actual edges of their color on marked pairs. Each positive-density test retains eligible edges. No two disjoint sets in any $G$ of masses above one and sum above $3.2$ can have an empty cut. Indeed all three margins become fixed positive ones in units of $k$. In particular a matching across a set $C$ in $G$ has mass at least #formula("1", $display(min\(\|C\|- 1\,n -\|C\|- 1\,n - 3.2\))$) by deleting a minimum vertex cover.

Choose the branch-size cutoff $tau$ sufficiently small after the bound on partition size. Then choose the long-path cutoff sufficiently large. Use the same decomposition for every ordered edge, regardless of color. The two parts $X\,Y$ of the tree have masses one and two in units of $k$. Decompose into a bounded forest of hubs, small branches hanging from individual hubs, and path blocks reserved for reconnection. For bookkeeping replace each omitted tree vertex by a singleton branch in its own part. The branches split as follows.

#figure(
  align(center)[#table(
    columns: 5,
    align: (auto,auto,auto,auto,auto,),
    table.header([Family], [Mass in $X$], [Mass in $Y$], [First set], [Actual owner],),
    table.hline(),
    [$Y$-first], [$q = 1 - a$], [$p = 2 - b$], [$D$], [$X$ hub],
    [$X$-first], [$a$], [$b$], [$E$], [$Y$ hub],
  )]
  , kind: table
  )

A branch can put its first vertex at the first point of a walk in $G$, all vertices in the other part at the second, and the remaining vertices of the first part at the third. One may return to the starting point. Unused positions can be omitted. A placement is a probability distribution of these choices for each branch respecting vertex capacities in expectation. It suffices that the sum of the cheapest costs of the branches is at most $integral lambda$ for every nonnegative vertex price $lambda$, by separation of the convex set of attainable loads from the capacity box.

A placement with these tree masses in any one of the graphs would give the desired embedding. Indeed discard the padding and multiply the loads by $k\/k'$ to get the actual demands in host units. Use the independent rounding and hub assignments of the local criterion, including the #link(<ch-transfer>)[forest transfer] and #link(<ch-online>)[online slots], and reconnect the deleted blocks. This last step is the reason for keeping the first memberships on marked pairs.

== The three cases
<ch-proof-the-three-cases>
For a branch $U$ let $f_U\,g_U$ be its vertex counts in its first part and the other part. Set #formula("", $display(T = sum_U max\(f_U - 1\,g_U\)\/k\,#h(2em) m = min\(1\,0.2 + T\).)$) Padding singletons contribute zero. By #link(<ch-prefix-when-the-exterior-sum-is-less-than-one>)[the expansion lemma], every independent set of mass $j$ in any $G$ satisfies #formula("2", $display(\|N\(I\)\|gt.eq j + m & \(delta lt.eq j lt.eq 1\)\,\
\|N\(I\)\|gt.eq n - 3 + min\(1\,T\) & \(j gt.eq 1\).)$) The proof first moves vertices across a matching using #link(<ch-exterior>)[the branch contribution to $T$]. A deficiency on a smaller independent set produces a dense join in the opposite color. Minimize the deficiency parameter over #strong[both] colors before making that switch. Prioritize inexpensive vertices in a crossing matching, and use #link(<ch-small-a-placement-after-reserving-a-matching>)[the residual price calculation] on the unmatched demands. See #link(<ch-mixed-a-minimum-over-both-colors>)[§9] for the first minimum argument. In particular $T gt.eq b + 1 - a$, so if $a lt.eq b$ the two lower bounds in (2) are $1 + j\,n - 2$.

+ If $b gt.eq 1$, take an edge in the degree dichotomy, putting $E$ at its higher required degree. Then $\|E\|gt.eq 2.2$ and $\|D\|gt.eq 2 + delta$. Here $a > 0$ since each $X$-first branch has a vertex of $X$. The crossing at $E$ has mass at least $3.2 -\|E\|$ when positive by (1). The allocation in #link(<ch-mixed-ignoring-tiny-sets-in-the-price-argument>)[§9], with #link(<ch-expand>)[§7], applies.
+ If $a < b < 1$, use the same dichotomy, now putting $D$ at the higher required degree. We have $\|D\|gt.eq 2.2$, $\|E\|gt.eq 2 + 2 delta$ and $a > 0$. Equations (1) and (2) give the hypotheses of #link(<ch-combine>)[§19]. The proof uses #link(<ch-levels>)[a single-family price inequality] which pays for a deficient level with the surplus on a geometric sequence of later levels. It then reserves enough cost to pay both families. This gives a placement.
+ In the remaining case $a gt.eq b$, use the test selected for this value of $b$. With the stated margins either $\|D\|gt.eq 2$, $\|E\|gt.eq 1 + b\/2$, $\|D union E\|gt.eq 3$, or $\|D\|gt.eq 3.2 - b\/2$, $\|E\|gt.eq 2$. The quantile argument #link(<ch-dominant-a-common-price-level>)[in §15] uses (1) and (2) to prove the price inequality in both alternatives. It allows $T < 1$ and includes either family being empty.

Every case gives a placement in a single color, contradicting avoidance. This proves the theorem. $square.stroked.tiny$

== The exact result in an interval
<ch-proof-the-exact-result-in-an-interval>
There is a further conclusion, valid for all sufficiently large $k$. Let $l gt.eq k$ and suppose $\|l\/k - 2\|< rho$ for a suitable absolute $rho > 0$. Write $S\(a\,b\)$ for two adjacent centers with $a\,b$ private leaves. Then #formula("", $display(max_(T : thin upright("parts ") k\,l) R\(T\,T\)= R\(S\(l - 1\,k - 1\)\,S\(l - 1\,k - 1\)\).)$) For nearby ratios this is an exact reduction even where the number on the right has no known closed formula.

For $l = 2 k$ and $k = 5 a + s$, $0 lt.eq s < 5$, the maximum is #formula("", $display(21 a +\(- 2\,2\,6\,10\,15\)_s\,)$) using index zero first. The listed double star always attains it. At $s = 1\,2\,3$ only, one may also transfer one private leaf from the smaller center to a private leaf of the larger center. These exhaust the maximizing trees up to isomorphism. This uses the eventual double-star calculation for $S\(2 k - 1\,k - 1\)$, which has #strong[part] ratio two. The #strong[leaf] ratio in Question 5.1 is different.

=== From a limiting order to an exact value
<ch-proof-from-a-limiting-order-to-an-exact-value>
The preceding proof above a fixed excess suffices for Question 5.2. The strengthening needs a separate argument at orders $\(4.2 + o\(1\)\)k$ approached from either side.

+ #link(<ch-active>)[ACTIVE] rules out two colors each with a positive fraction of degrees above $\(2 + zeta\)k$ for a fixed $zeta > 0$. Apply #link(<ch-cap>)[CAP] in the dense color on the remaining vertices. After $o\(k^2\)$ changes the graph is a blowup of the line graph of $K_7$. These arguments modify the earlier allocation estimates to allow vanishing margins.
+ #link(<ch-template>)[TEMPLATE] proves the corresponding assertion about the tree. In the 21 regular classes one can exploit either many nonleaves or a split of leaf demands to find the tree, unless adjacent vertices have degrees $l - o\(k\)\,k - o\(k\)$. Padding by leaves covers the varying ratios tending to two.
+ #link(<ch-exact>)[EXACT] tests even the exceptional vertices, recovers complete joins from #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=12")[double-star stability (§4)], and places the descendants without consuming any essential position at the two centers. The central double star is then avoided in the very same coloring. Compactness of the sequential contradiction gives the uniform interval. The proof does not give a numerical value of $rho$ or the threshold on $k$.
+ #link(<ch-maximum>)[MAXIMUM] proves strict increase with the larger number of private leaves. Thus one center sees the full opposite class. The other center can lose as many neighbors as the common-neighbor problem allows. This classifies all maximizers and critical colorings, evaluated on one side by the #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=18")[integer thresholds (§6)]. #link(<ch-multiplicity>)[MULTIPLICITY] determines the possible exponential rates of the number of maximizing shapes on the square-root scale.

The later conclusions use further written arguments from the double-star paper. The entire all-trees theorem is a written result with a computer-assisted input. The attached finite tests check the transfer of residues, partition counts and elementary graph comparisons. They do not certify the embeddings or the asymptotic bounds.

#pagebreak(weak:true)
#small(tint:ocean)[02 #h(6pt) / #h(6pt) ROW]
#v(-3pt)
= A flow from a single row
<ch-row>
== The inverse-degree test
<ch-row-the-inverse-degree-test>
A bipartite graph has row set $D$ of mass $d gt.eq 2$ and column set $C$ of mass $c$. Every row has neighbors of mass at least $m gt.eq 1$. Vertices have positive real masses, and a fractional matching means a nonnegative edge measure with each vertex load at most its specified bound.

#strong[Lemma.] Suppose #formula("1", $display(2 m - c + d\/4 med gt.eq med 1 .)$) For some row $y$ there is an edge measure of mass one supported on $D times N\(y\)$ with row loads at most half the row masses and column loads at most the column masses.

#strong[Proof.] Write $S = N\(y\)$ and suppose no such measure exists for that row. By the max-flow min-cut theorem there is $F subset.eq S$ such that #formula("2", $display(\|S\\F\|+\|N\(F\)\|\/2 < 1 .)$) Indeed in the network directed from columns to rows, use infinite capacities on the graph edges, column masses out of the source, and half the row masses into the sink. Take the columns on the source side of a deficient cut. There is a row outside $N\(F\)$ as $d gt.eq 2$. It has neighbors of mass at least $m$ in $C\\F$. Consequently #formula("3", $display(m - 1 < f =\|F\|lt.eq c - m\,#h(2em)\|N\(F\)\|< 2\(f - m + 1\).)$) In particular $c - 2 m + 1 > 0$. Let $delta\(z\)$ be the degree by mass of column $z$ into $D$. The weight of the row is #formula("", $display(R\(y\) & = integral_S frac(1, delta\(z\)) thin d z > frac(f, 2\(f - m + 1\)) + frac(m - f, d)\
 & gt.eq frac(c - m, 2\(c - 2 m + 1\)) + frac(2 m - c, d) .)$) The first inequality uses (3) on $F$ and $delta\(z\)lt.eq d$ on the rest, and the second uses $m gt.eq 1$. Each incident column contributes one to $integral_D R\(y\)thin d y$ per unit mass. If every row failed, then #formula("", $display(c gt.eq integral_D R\(y\)thin d y > frac(d\(c - m\), 2\(c - 2 m + 1\)) + 2 m - c gt.eq c\,)$) a contradiction. $square.stroked.tiny$

The condition is sharp for this statement at $m > 1$. Take $1 < m < c < 2 m$ with $c - 2 m + 1 > d\/4$, divide the rows equally into two classes, and give each class a common column set of mass $2 m - c$ and its own private column set of mass $c - m$. Join each row to exactly these columns for its class. Its available column mass matchable at half row capacity is at most $2 m - c + d\/4 < 1$.

== Placement at a vertex
<ch-row-placement-at-a-vertex>
#strong[Proposition.] Work in a host of limiting mass $4.2 + e$, $0 < e lt.eq 0.01$, in units of $k$. Fix positive margins. Suppose for a positive mass of vertices $x$ there are disjoint sets $D subset.eq N_R\(x\)$, $C subset.eq V$ such that every row in $D$ has red degree at least $m$ into $C$. Require $d =\|D\|> 2$, $m > 1$ and (1) with all three inequalities strict by the given margins. Then every given tree of parts $k\,2 k$ has a red copy for sufficiently large $k$.

#strong[Proof.] In #link(<ch-pivot>)[the local criterion] choose the partition losses sufficiently small compared with the margins and the given positive mass. Choose $x$ nonexceptional. Delete from $C\,D$ every exceptional vertex and $x$. From $D$ also delete all vertices giving rare ordered edge types or unmarked pairs from $x$. Restrict the matrix to actual marked red edges, losing arbitrarily little in each row. All three margins survive. Choose units of $k'$ with $k'\/k arrow.r 1 + sigma$ for some sufficiently small fixed $sigma > 0$ and apply the lemma in those units.

This gives a nonrare edge $x y$ and an edge measure on $D times\(C inter N_R\(y\)\)$. When truncating the graph and neighborhood memberships as required in the criterion, the measure lost is at most the total mass lost in vertices and memberships. Choose the partition losses also small relative to $sigma$ so the remaining measure has mass at least one in units of $k$. Normalize it to a probability distribution. For each branch put its $Y$ part on the sampled row, its $X$ part on the sampled column. The disjointness and the two load bounds give the required placement. The hub assignment puts $X$ hubs with $x$ and $Y$ hubs with $y$. Apply the criterion. $square.stroked.tiny$

== High-degree consequence
<ch-row-high-degree-consequence>
#strong[Corollary.] Suppose a positive mass of vertices have red degree at least $21\/8 = 2.625$ in the setting of the proposition. Then either the given tree embeds in blue, or a positive density of ordered red edges $x y$ have #formula("4", $display(d_R\(x\)gt.eq 21\/8\,#h(2em)\|N_R\(x\)union N_R\(y\)\|gt.eq 3 + e\/10 .)$) Here one can require $x$ to belong to the original set of high-degree vertices.

Indeed if this fails take a sequence with no such blue embedding and with the indicated red edges of vanishing density. Pick a high vertex $x$ with $o\(k\)$ such edges. Remove their other endpoints from $N_R\(x\)$, leaving $L$, and take $C = V\\\(N_R\(x\)union { x }\)$. Every row in $L$ has blue degree to $C$ of mass at least $4.2 + e -\(3 + e\/10\)- o\(1\)> 1.2 + 0.8 e$. By averaging, a positive mass of vertices $z$ of $C$ see more than two units of $L$ in blue by a fixed margin, since #formula("", $display(frac(\(1.2 + 0.8 e\)\(21\/8\), 1.575 + e) > 2 .)$) For each such $z$ take $D = N_B\(z\)inter L$. The proposition applies in blue with this $D$ and $C$. Indeed $2\(1.2 + 0.8 e\)-\(1.575 + e\)+ 2\/4 > 1$. This gives the contradiction.

A stronger form in terms of red #strong[matchings] would ask that some such $y$ sees sufficiently many columns in $C$ which are matchable back to $N_R\(x\)$. Merely counting these neighbors in (4) gives no such guarantee.

#pagebreak(weak:true)
#small(tint:ocean)[03 #h(6pt) / #h(6pt) ROOTED]
#v(-3pt)
= Trees with a vertex of degree close to the larger part size
<ch-rooted>
#strong[Theorem.] For every $epsilon.alt > 0$ there exist $eta > 0$ and $k_0$ such that every tree with parts $k\,2 k$ and maximum degree at least $\(2 - eta\)k$, where $k gt.eq k_0$, has diagonal Ramsey number at most $\(21\/5 + epsilon.alt\)k$. The leading constant is sharp.

This proves #link(<ch-proof-theorem>)[Question 5.2] for arbitrary trees with maximum degree $2 k - o\(k\)$. It includes every distribution of second-level leaves at a root of degree $2 k$. When even one root neighbor is missing there may be linearly many vertices at distance four. There is no bound on the depth in the theorem.

Assume otherwise. By letting $eta$ tend to zero and taking $k$ arbitrarily large at each step we have a sequence of trees with root $v_0$ in the smaller part and $ell = 2 k - d_T\(v_0\)= o\(k\)$. Orient each tree away from the root. Call the $2 k$ vertices of the larger part #emph[parents], including ones without children. Write $h_i$ for their numbers of children. Thus $sum h_i = k - 1$. All but $ell$ parents are root neighbors. The lower example is in #link(<ch-proof-theorem>)[§1].

Suppose there are avoiding colorings along this sequence of orders $n =\(4.2 + e\)k$ where $e$ tends to a fixed number $epsilon.alt in\(0\,0.01\]$. We may use floors in $n$ and restrict to this interval by monotonicity. Throughout the proof take $k$ sufficiently large in terms of $epsilon.alt$. Use units of $k$ for sets and degrees, so $\|V\|= 4.2 + e$. Individual counts $h_i$ are integers. Write #formula("", $display(sigma = epsilon.alt\/100\,#h(2em) delta = epsilon.alt\/10^5 .)$)

== A root with many choices
<ch-rooted-a-root-with-many-choices>
Call a red ordered edge $v y$ good if #formula("", $display(d_R\(v\)gt.eq 2 + sigma\,#h(2em) d_R\(y\)gt.eq 1 + sigma\,#h(2em)\|N_R\(v\)union N_R\(y\)\|gt.eq 3 + sigma .)$) Use the corresponding definition in blue. In some color there is a root $v$ with at least $gamma k$ good choices of $y$ for a constant $gamma > 0$ depending only on $epsilon.alt$.

Indeed, take $l$ independent uniform samples with $l$ large but fixed. With probability tending to one they are distinct. For $m = floor.l l\/\(4.2 + epsilon.alt\/2\)floor.r$ the #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=6")[double-star upper bound (§2)] forces $S\(2 m\,m\)$ in the sample when all are distinct. For each ordered pair of positions, conditional on the two vertices, the remaining positions estimate both degree fractions and both union fractions by independent indicators for each test. With probability above $0.9$ all errors, even including the two specified positions, are less than $epsilon.alt\/500$ in fractions of the host, by the exponential tail bound and a union bound for large $l$. Multiplying the sample lower fractions $2 m\/l\,m\/l\,3 m\/l$ by $4.2 + e$ and allowing these errors proves that the two centers give a good ordered edge. Thus a uniform ordered pair is good in some color with probability at least $1\/\(2 l^2\)$, as asserted. Name this color red.

== Packing the branches
<ch-rooted-packing-the-branches>
For a prospective red root $v$ put $D = N_R\(v\)$, $d =\|D\|$ and $X = V\\\(D union { v }\)$. Parent images must lie in $D$.

We require even the $ell$ parents not adjacent to $v_0$ to have images in $D$. If all demands and all other edges of the tree except root leaves have been realized disjointly, with at least $max\(0\,\(3 - d\)k - 1\)$ children of parents in $X$, the remaining root leaves can be supplied from $D$. This last step uses $d gt.eq 2$.

We record a way to put small demands into dense pairs. Choose a constant $0 < rho lt.double delta^6$ once. For each root partition $D union X$ into at most $M = M\(rho\)$ nonempty cells, each in $D$ or $X$. Some pairs of distinct cells with at least one cell in $D$ can be marked so that

- all but at most $delta^6 k^2\/2$ red edges incident to $D$ in this graph lie in marked pairs,
- each cell of a marked pair has at least $rho k\/M$ vertices,
- between any two subsets of the cells of a marked pair, each occupying at least a $rho$ fraction of its cell, the red density is at least $rho\/2$.

Here a pair may be marked only when its two cells have red density at least $rho$. For completeness, start with at most $10\/rho + 4$ cells of at most $rho k$ vertices each. Use the mean square red density between ordered cells, weighted by their product sizes divided by $\(n - 1\)^2$ and including the diagonal blocks of the adjacency matrix. Refinement cannot decrease this quantity. If distinct pairs of density at least $rho$ violating the subset condition have total unordered product size above $rho k^2$, split simultaneously at one witness in each cell of each such pair. In each bad block a fraction at least $rho^2$ differs from the old mean in its new average by at least $rho\/2$. The mean square thus increases by at least $rho^5\/100$ by variance decomposition. Each step replaces $m$ cells by at most $m 2^m$. This bounds both the number of steps and the final number $M$. Ignore diagonal blocks, the remaining bad pairs, pairs of density below $rho$, and pairs meeting cells smaller than $rho k\/M$. Together these lose at most $30 rho k^2$ red edges, as needed.

On the actual vertices form a graph $G$ by taking the complete joins on the marked pairs. It has no edges within $X$. Choose a fixed $tau > 0$ with $tau < rho^2\/\(100 M^2\)$.

Call each nonroot vertex of the smaller part with children a #emph[junction]. The number $j$ of junctions is at most $ell$. Designate all $ell$ parents not adjacent to the root, and the parents of the junctions, at most $2 ell$ in all. Together with the junctions they induce a forest on at most $3 ell$ vertices. Every edge between a parent and a junction lies in this forest.

Count as large all designated parents and all parents with $h_i > tau k$. Write $H = sum_(upright("large")) h_i\/k$. There are at most $2 ell + 1\/tau = o\(k\)$ such parents. All children of parents outside this set are leaves. We call their positive demands small. A parent with zero demand outside the large set is a leaf of the root.

Here is how we choose the large parents when a linear number of candidates $Y subset D$ each have red degree bounded below by a fixed positive constant in our units. Embed the forest with the designated parents in $Y$ and the junctions anywhere outside ${ v }$. In fact the bipartite graph from one copy of $Y$ to another copy of $V\\{ v }$ using red edges has $Omega\(k^2\)$ edges. Peeling vertices of degree below $c k$ for a sufficiently small fixed $c > 0$ does not remove all edges. The forest embeds greedily in this subgraph, avoiding both copies of any used vertex. Choose the remaining large parents from unused vertices of $Y$. All parents are mapped into $D$, including the ones not required to see the root. Only $o\(k\)$ vertices were used. The partition into cells is chosen before placing them.

=== From a crossing matching to a tree
<ch-rooted-from-a-crossing-matching-to-a-tree>
Assume $d gt.eq 2 + sigma$. Fix images of the large parents in $D$ and the junctions as above, remove those images from $G$, and write $D'\,X'$ for the remaining parts. Add a dummy vertex for each child of a large parent still to be placed. The dummy mass is $H' = H - j\/k$. Each dummy is joined to its parent\'s #strong[actual] red neighbors in $D' union X'$ and to no others. Call this graph $G^(+)$. We claim it cannot have a matching of at most $k + 1$ edges covering all dummies and at least $\(3 - d + 5 delta\)k$ vertices in $X'$.

To prove this, assume such a matching exists. Double the graph by taking left and right copies with both orientations of every edge across them. Double the matching as well. Augment in the bipartite graph until its size is $ceil.l 2\(1 + delta\)k ceil.r$ or it is maximum. Previously covered vertices remain covered.

If the size target fails, a minimum vertex cover by König\'s theorem gives weights $0\,1\/2\,1$ on the original vertices by averaging the two membership indicators. Denote the three sets by $A\,B\,C$. Every edge has endpoint weight sum at least one. Put $z =\|A inter D'\|$. As $X'$ is independent, the original matching covers at most $\|C\|+\|B inter X'\|$ units of $X'$. Indeed covered vertices in $A inter X'$ have partners in $C$ outside $X'$. Thus #formula("", $display(3 - d + 5 delta & lt.eq\|C\|+\|B inter X'\|\
 & lt.eq 2\|C\|+\|B\|-\|D'\|+ z lt.eq 2 + 2 delta - d + z + o\(1\).)$) Here $\|D'\|= d - o\(1\)$ and the last inequality uses the cover size. Hence $z > 1 + 2 delta$. There are no $G^(+)$ edges between $A inter D'$ and the original vertices in $A union B$, a set of mass above $3.1$. By the bound on discarded edges all but at most $2 delta^4$ mass in $A inter D'$ have fewer than $delta^2$ red neighbors in this set. Take a subset $U$ of these cleaned vertices of size $ceil.l\(1 + delta\)k ceil.r$. The original vertices in $\(A union B\)\\U$ with at most $delta^2$ red neighbors in $U$ form a set of mass above two. The two sets have sizes above $\(1 + delta\/2\)k$ and $2.05 k$ and each cross red degree is at most $delta^2$. Greedily embed the entire tree in blue with the bipartition respected. This contradicts avoidance.

So the augmentation reaches its prescribed size. Counting each oriented edge of the doubled matching with weight $1\/2$ gives a fractional matching of size $1 + delta + O\(1\/k\)$ in our units, saturating all dummies and covering at least $3 - d + 5 delta$ units of $X'$.

Assign the dummy leaves integrally, keeping their load on each cell within one vertex of its fractional load. This is bipartite flow from the large parents with their prescribed demands to the individual available red neighbors, each of capacity one, and then through each cell to the sink between the floor and ceiling of its fractional load. Feasibility follows from the fractional assignment. Integrality follows by the integral flow theorem with lower bounds, or by adding a return edge of fixed total demand and rounding around cycles of fractional edges.

Sum the nondummy loads on each cell pair. At each cell of size $m$ reduce the incident loads as necessary to leave at least $2 rho m$ actual vertices free of all assignments, counting large parents, junctions and dummy leaves as occupied. If that is impossible, discard the incident loads entirely. At most $2 rho m + 2$ units in vertex counts are discarded at that cell. The loss in our normalized units is below $delta\/4$ for large $k$.

Fill these pair capacities with the small demands, crossing pairs first. A demand $h_i$ costs $h_i$ slots on each side, covering the parent on one side and its leaves on the other. Use the side in $D$ for the parent, choosing either if both are in $D$. Pass to the next pair if the next demand will not fit. This wastes at most $M^2 tau < delta\/4$ units. Total capacity before trimming was $1 + delta - H' + O\(1\/k\)$ so all demands fit. Until each placement the two unused pools have at least a $rho$ fraction of their original cells available. The subset condition gives a parent with at least $rho\/2$ times the other pool size in red neighbors, more than $tau k$. Hence each placement is possible.

At most $delta + j\/k + O\(1\/k\)$ units of the original nondummy loads go unused in total, since the small demands sum to $1 - 1\/k - H$. The total change from rounding dummy loads in $X$ is at most $M\/k$. Thus at least $3 - d$ units of leaves go to $X$ whenever $d < 3$, and the root can be completed. This contradiction proves the matching claim.

=== Consequences of a failed root
<ch-rooted-consequences-of-a-failed-root>
First suppose that at least a fixed positive fraction of $k$ parents $y$ are good for this root. Use these candidates for the large parents and embed the forest as above. In the remaining graph the maximum matching across $D'\,X'$ has size less than #formula("1", $display(3 - d - H' + 5 delta)$) in our units. In fact if the right side is positive, retain a crossing matching just reaching that size. Each large parent has at least $3 - d + sigma - o\(1\)$ units of actual red neighbors in $X'$, so we can assign all dummies there, avoiding the matching. If the right side is nonpositive, first assign as many dummies externally as required, then the rest anywhere among their neighbors in $D' union X'$, possible by their degree in the whole graph of at least $1 + sigma$. In either case the matching in $G^(+)$ has at most $max\(H'\,3 - d + 5 delta\)k + 1 lt.eq k + 1$ edges, a contradiction.

By a vertex cover of the crossing graph, (1) gives $A subset D$, $B subset X$ such that #formula("2", $display(4.2 + e -\|A\|-\|B\|< 3 - d - H + 6 delta\,#h(2em) e_R\(A\,B\)lt.eq delta^6 k^2 .)$) Here $e_R$ counts actual red edges. We allow for the root, the removed vertices and $H - H' = o\(1\)$. Removing vertices of cross red degree above $delta^2$ costs at most $2 delta^4$ and makes the first inequality valid with $7 delta$ in place of $6 delta$.

We will also use a second version. If a fixed positive fraction of $k$ possible parents have more than $H + delta$ units of red neighbors in $X$, we get the same cuts with $H$ replaced by zero in (2). Their red degree is at least $delta$, so again use them for the large parents and the forest before finding the matching. Indeed a crossing matching of size at least $3 - d + 5 delta$ before assigning dummies lets us place every remaining large demand in $X'$ first, removing at most $H'$ units of that matching. Keep only enough of the remaining crossing edges to cover the required amount of $X$. The combined matching again has at most $max\(H'\,3 - d + 5 delta\)k + 1 lt.eq k + 1$ edges. The argument also works when the target crossing size is nonpositive.

== A large blue rectangle
<ch-rooted-a-large-blue-rectangle>
Use (2) with the good root found initially, and clean the cut as above. Write $a =\|A\|\,b =\|B\|$. We have #formula("", $display(a gt.eq 2 d - 3 + H - 7 delta > 1 + sigma\,#h(2em) b gt.eq 4.2 + e - 3 + H - 7 delta > 1.2\,#h(2em) a + b > 3.2 + sigma .)$) No vertex in $A union B$ can have blue degree $d' gt.eq 2$. For one in $A$, take large and positive parents in its blue neighbors in $B$ and their children in $A$. If $d' < 3$ the mass in $A$ outside its blue neighborhood is at least $a + b - d' - delta^2 > 3 - d' + 0.1$. First embed the forest, using this exterior set for the junctions if $d' < 3$. The maximum cross red degree is at most $delta^2$ so this is possible greedily. Add the remaining positive parents. A parent misses at most $delta^2$ of $A$, so we can first fill the required exterior count, then place the remaining children in $A$ and complete the root. The usable sides have more than one unit after the required margin, and we omit the vertex itself throughout. The case in $B$ is symmetric. The initial root $v$ also has blue degree below two, since all of $B$ is blue to it and all of $A$ lies outside its blue neighborhood. In particular $d > 2.2 + e - 1\/k$. Thus #formula("3", $display(a\,b lt.eq 2 + delta^2\,quad a + b > 3.4 + H + 1.9 e\,quad a\,b > 1.4 + H + e\,quad 4.2 + e - a - b < 0.8 - H - 0.9 e .)$)

=== Every vertex has high red degree
<ch-rooted-every-vertex-has-high-red-degree>
Suppose a vertex anywhere has blue degree $d' gt.eq 2$. Omit it from $A\,B$, changing (3) by at most $1\/k$. Write $q_1\,q_2$ for its blue neighbor masses in $A\,B$, and $e_1 = b - q_2\,med e_2 = a - q_1$. Put $L = max\(0\,3 - d'\)$. We have $q_1 + q_2 > 1.2 + H$. To place a parent in the first side and its leaves in the second costs at most its demand in first-side neighbors. Leaves in the second side outside the root neighborhood can be used up to capacity $e_1$, with analogous quantities on the other side.

If $L > 0$, #formula("", $display(min\(q_1\,e_1\)+ min\(q_2\,e_2\)= min\(q_1 + q_2\,a\,b\,a + b - q_1 - q_2\)> L + 0.1 + H .)$) There is a side $i$ with $q_i > 0.02$ and $e_i > min\(H\,L\)+ 0.1$. Indeed the larger $e_i$ is at least $\(a + b - d'\)\/2 >\(L + 0.4 + H\)\/2$. If its parent pool is too small, the other side has both properties by (3). Put all large parents on side $i$ and plan $H_i = max\(j\/k\,min\(H\,L\)\)$ exterior children #strong[opposite] these parents, including all junctions. Put $H_(3 - i) = 0$. Since $j\/k lt.eq H$, $H_i lt.eq H$, and $H_i < e_i - 0.05$ for large $k$. If $L = 0$, choose a side with $q_i > 0.02$ for the large parents and skip exterior planning.

For $L > 0$ with $H_i < L$, the two capacities #formula("", $display(min {\(q_i - 0.01\)_(+)\,\(e_i - H_i - 0.01\)_(+) } #h(2em)\(i = 1\,2\))$) sum to more than $L - sum_i H_i + 0.05$. Use small demands to supply the remaining exterior requirement, filling one side then the other. Charge the full demand to its side even if only part must be exterior. Passing to the other side or stopping costs at most $2 tau + O\(1\/k\)$. If $d' = 2$ exactly, all $k - 1$ children are to be exterior and the same capacities suffice. Assign the remaining small demands to sides within the residual $q_i - 0.01$ budgets, using the positive part. This is possible since their sum before small assignments exceeds $1.1$ and each small demand is at most $tau$. There are only $o\(k\)$ large parents, already allowed for in the margins.

Embed the forest first using the prescribed parent pool and the opposite side for junctions, exterior when $L > 0$. Each pool has mass above $0.01$ and each vertex misses at most $delta^2$ of the opposite pool. Choose the remaining required parents, then the designated exterior leaves and finally the other leaves, always opposite their own parent. A parent with $h_i gt.eq 1$ and its children use at most $h_i$ vertices on either side. Even including designated parents with zero demand, at most $k - 1 + ell$ vertices of either side are used before the last step. Every exterior pool is disjoint from all parent pools. The red cross degree bound $delta^2$ fits within every margin. Complete the root in blue. This contradiction proves #formula("4", $display(d_B\(x\)< 2\,#h(2em) d_R\(x\)> 2.2 + e - 1\/k quad upright("for all ") x .)$)

== Aligning the cuts
<ch-rooted-aligning-the-cuts>
Choose new disjoint sets $A\,B$ each of mass at least $0.3$ maximizing #formula("", $display(a + b - delta^(- 2) e_R\(A\,B\)\/k^2 .)$) The previous cut had penalty at most $delta^4$. Therefore $a + b > 3.4 + H + 1.8 e$. Also $e_R\(A\,B\)\/k^2 lt.eq 5 delta^2$, so (4) and averaging imply $a\,b lt.eq 2 + 17 delta^2$ by using the minimum side size $0.3$. Both sides thus exceed $1.4 + H + e$. Deleting a single vertex shows every cross red degree is at most $delta^2$. Consequently $a\,b lt.eq 2 + delta^2$. Let $J = V\\\(A union B\)$, with $r =\|J\|< 0.8 - H - 0.8 e$.

Write $a_x\,b_x$ for the red neighbor masses of $x in J$ in $A\,B$. Put $x$ in $J_A$ directly if $b_x lt.eq delta$ and in $J_B$ if $a_x lt.eq delta$. Its red degree into the designated side is greater than one by (4) and the bound on $r$. Otherwise we obtain a new cut $D_x subset N_R\(x\)\,med E_x subset V\\\(N_R\(x\)union { x }\)$ as follows.

- If $max\(a_x\,b_x\)gt.eq 0.8 - e\/2$, each red neighbor in the other side of the original rectangle is good for $x$. For instance if $a_x$ is large, such a neighbor in $B$ has degree above $2.2 + e - 1\/k$ and sees at most $delta^2$ of $A$ in red. Their red union has mass at least $2.2 + e - 1\/k + a_x - delta^2 > 3 + sigma$.
- Otherwise (4) gives $r > 0.6$, so $H < 0.2$. Each red neighbor in $A$ has red degree outside $N_R\(x\)union { x }$ at least $2.2 + e - 2\/k - r - a_x - delta^2 > 0.6$. The second crossing argument applies since this exceeds $H + delta$.

In either case take the cleaned cut with cross red degree at most $delta^2$, at most $delta^6 k^2$ cross red edges and deficit #formula("5", $display(c_x = 4.2 + e -\|D_x\|-\|E_x\|< 3 - d_R\(x\)+ 7 delta < 0.8 - 0.9 e .)$) Both sets are nonempty since $\|E_x\|gt.eq 4.2 + e - d_R\(x\)- c_x > 1.2$ and $\|D_x\|gt.eq d_R\(x\)- c_x > 1.4$. Hence (4) gives both upper bounds $2 + delta^2$ and so both lower bounds $1.4 + e$. Both meet $A union B$. If $D_x$ met both $A$ and $B$, a vertex in $D_x inter A$ would imply $\|E_x inter A\|lt.eq 2 - b + 2 delta^2$ by (4), using its blue neighbors in $B$ and $E_x inter A$. Symmetrically $\|E_x inter B\|lt.eq 2 - a + 2 delta^2$. This would give $\|E_x\|lt.eq 4 - a - b + r + 4 delta^2 < 1.4$. The same applies to $E_x$. They meet opposite sides since neither $A$ nor $B$ fits in the deficit.

Put $x in J_A$ when $D_x$ meets $A$, and otherwise put $x in J_B$. In the first case $a - a_x + b_x lt.eq c_x$ since $E_x$ misses $A$ and $D_x$ misses $B$. Also $a_x + b_x gt.eq d_R\(x\)- r > 1.4$, so $a_x > 1$. The same statement holds for $b_x$ in $J_B$.

Now write $P = A union J_A\,med Q = B union J_B$. For $x in J_A$ with a cut we have $D_x subset P\,med E_x subset Q$. Indeed a vertex of $J_B$ in $D_x$ would see more than $1 - c_x$ of $E_x inter B$ in red, and likewise for $J_A$ in $E_x$. The argument for $x in J_B$ is symmetric.

== The two incompatible inequalities
<ch-rooted-the-two-incompatible-inequalities>
Let $s =\|J_A\|$, $t =\|J_B\|$, and put #formula("", $display(alpha =\|P\|- 2 - e\/2\,#h(2em) beta =\|Q\|- 2 - e\/2 .)$) Then $alpha + beta = 0.2$ and $s + t < 0.8 - 0.8 e$. For $x in J_A$ with a cut let $T =\|Q inter N_R\(x\)\|$. Alignment gives #formula("", $display(c_x gt.eq\|P\|- d_R\(x\)+ 2 T .)$) By (5) we obtain $b_x lt.eq T <\(1 - alpha\)\/2$.

For a second estimate use the maximizing property of $A\,B$. Compare them with $A inter D_x\,med B union\(E_x inter J_B\)$. Both new sides have mass at least $0.3$ since $\|A inter D_x\|gt.eq a - c_x$. The cross red edge count increases by at most $e_R\(D_x\,E_x\)$. Thus #formula("", $display(\|E_x inter J_B\|lt.eq\|A\\D_x\|+ delta^4 .)$) As $\|D_x\|lt.eq\|A inter D_x\|+ s$ and $\|E_x\|lt.eq b - b_x +\|E_x inter J_B\|$, we get $c_x gt.eq t + b_x - delta^4$ and hence $b_x < 0.8 - t$. Both bounds also hold for vertices assigned directly by $b_x lt.eq delta$, since $alpha < 0.8 + delta^2$ and $t < 0.8 - 0.8 e$. For each $y in B$ the red neighbor mass in $J_A$ is at least $d_R\(y\)-\|Q\|- delta^2 > alpha$. Counting these edges gives, with its symmetric counterpart, #formula("6", $display(\(2 + beta - t\)alpha & < s min {\(1 - alpha\)\/2\,thin 0.8 - t }\,\
\(2 + alpha - s\)beta & < t min {\(1 - beta\)\/2\,thin 0.8 - s } .)$) For $alpha < 0$ the first inequality holds directly, and likewise for $beta < 0$.

Exchange sides so that $alpha gt.eq 0.1$. As $t < 0.8 - s$ the first bound gives #formula("", $display(alpha\(1.4 - alpha\)< s\(0.5 - 1.5 alpha\).)$) The left side is positive. Thus $s < 0.8$ gives $alpha\(2.6 - alpha\)< 0.4$, so $alpha < 0.17$ and $beta > 0.03$. If $s lt.eq t$, use the decreasing function $\(0.8 - t\)\/\(2.2 - alpha - t\)$ to get #formula("", $display(0.17 lt.eq alpha\(1.8 - alpha\)< s\(0.8 - s\)lt.eq 0.16\,)$) impossible.

Put $u =\(s + t\)\/2 < 0.4$, $v =\(s - t\)\/2 > 0$ and $h = alpha - 0.1$. Adding the bounds using the second terms of the minima gives #formula("", $display(0.02 lt.eq 0.42 - 1.8 u + 2 u^2 < 2\(h^2 - h v + v^2\).)$) Thus $v > 0.1$, since $h^2 - h v + v^2 lt.eq max\(h^2\,v^2\)$ for $h\,v gt.eq 0$ and $h < 0.07$. Hence $t < min\(s - 0.2\,0.8 - s\)$ and #formula("", $display(beta < frac(t\(0.8 - s\), 2 + alpha - s) lt.eq 0.09 / 1.6 .)$) For $s lt.eq 0.5$ bound the numerator by $\(s - 0.2\)\(0.8 - s\)$ and the denominator below by $1.6$. For $s gt.eq 0.5$ use the decreasing function $\(0.8 - s\)^2\/\(2.1 - s\)$. In particular $alpha > 0.143$, whence $alpha\(1.4 - alpha\)< s\(0.5 - 1.5 alpha\)$ gives $s > 0.62$. Now $t < 0.18$ and the same estimate gives $beta < 0.18^2\/1.3 < 0.03$, the final contradiction. $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[04 #h(6pt) / #h(6pt) SAVINGS]
#v(-3pt)
= Placing branches from one large neighborhood
<ch-savings>
== Choosing a cheaper starting side
<ch-savings-choosing-a-cheaper-starting-side>
Work with vertex masses on a graph $G$ of minimum degree at least $m gt.eq 1$. Use two first sets $D\,E$, first $D$ for the $Y$-first family with masses $p = 2 - b$ in $Y$ and $q = 1 - a$ in $X$, and $E$ for the $X$-first family with masses $a\,b$ in $X\,Y$. Here $0 lt.eq a\,b lt.eq 1$. Assume #formula("", $display(2 lt.eq d =\|D\|lt.eq 3\,quad m lt.eq d\,quad\|E\|gt.eq 1\,#h(2em)\|D union E\|gt.eq 3 .)$) Suppose a matching of mass $kappa = 3 - d$ goes across the cut of $D$. As usual one may split vertex masses.

#strong[Lemma.] A fractional three-position placement exists if #formula("1", $display(kappa +\(d - m\)q\/p lt.eq 1)$) and either of the following holds.

- $b lt.eq m - 1$.
- $b lt.eq a + q\(m - 1\)$, and there is a matching of mass one from a subset of $E$ to its complement, with the first endpoints in $E$.

In particular (1) holds for $b lt.eq 2 a$ when $d + m gt.eq 4$. The two matchings need not be disjoint or supplied by one choice of matching across $D$.

#strong[Proof.] Test nonnegative prices $lambda$ by #link(<ch-prices-savings>)[separation]. Subtract $min_(D union E) lambda$ from all prices and take positive parts. The integral has decreased by at least three times the subtracted quantity. Conversely any placement costs at most three times that quantity more in the original prices than in the new prices. Keep the notation $lambda$ for the new prices, with minimum zero on $D union E$.

First suppose the second hypothesis is used and some $z in D$ has price zero. Write $t = min_(N\(z\)) lambda$. Place the entire $Y$-first family on $z$ and a cheapest neighbor, costing $q t$. For the $X$-first family sample a matching edge in proportion to its mass, with $X$ at the first endpoint. After paying this expected cost, the remaining price budget is at least #formula("", $display(#scale(x: 120%, y: 120%)[$\($] q m -\(b - a\)_(+) #scale(x: 120%, y: 120%)[$\)$] t med gt.eq med q t .)$) In fact each unit of capacity has at least fraction $q$ unspent except on the second endpoints, and even those lose at most a further $\(b - a\)_(+)$, on a total mass one. Sum over $N\(z\)$. This proves the assertion in this case.

Put #formula("", $display(z_0 = max {min_D lambda \, med min_(N\(i\)) lambda : i in V}\,quad h = z_0 - lambda\,quad s = 3 - m\,quad J = 3 z_0 - integral lambda .)$) Each neighborhood has a nonnegative value of $h$, as does $D$. The positive support has mass at most $\|V\|- m$, since one of those sets has maximum zero. Write #formula("", $display(U = max_D h\,#h(2em) V_0 = max_E h\,quad K = max_(i in D\,med i j in G)\(h_j + min\(0\,h_i\)\).)$) We seek savings of at least $J$. As in #link(<ch-prices-savings>)[the savings argument] we may earn #formula("2", $display(max\(p U\,q K\)+ a V_0 .)$) For $q K$ each nonsingleton costs at most one negative first position per opposite vertex, since later vertices may use a nonnegative neighbor. This explains the use of three positions in (2). The direct placements earning $p U$ and $a V_0$ need only two.

If $V_0 < 0$, we are using the first hypothesis, so $p gt.eq s$. Take disjoint masses $3 - a$ in $D$ and $a$ in $E$. For $d gt.eq 3 - a$ this is possible since the union has mass at least three and the individual demands fit their sets. When $d < 3 - a$, take all of $D$ and $3 - d > a$ in $E\\D$ instead. In the former case use $D\\E$ first when taking from $D$. After subtracting the negative contribution from the chosen $E$ mass, the positive savings inside are bounded by $U$ per positive unit. Outside the chosen three units at most $\|V\|- 3$ mass pays up to $z_0 gt.eq U$. The support bound thus gives $J lt.eq s U + a V_0$, as desired.

For $V_0 gt.eq 0$ use two estimates, #formula("3", $display(J lt.eq s U + kappa\(V_0 - U\)_(+)\,#h(2em) J lt.eq s U + kappa\(K - U\)_(+) .)$) First take $D$ and $kappa$ mass from $E\\D$, bounding positive savings over $U$ by the displayed correction. Then take $D$ and the matched exterior mass. On a pair with positive exterior savings, the sum after charging any negative inside value against the outside is at most $K$ for the outside plus $U$ for a positive inside endpoint. The same support count applies to the two choices separately.

Put $v = min\(K\,V_0\)$. When $v lt.eq U$, (3) gives $J lt.eq s U$. Either $p gt.eq s$ or the minimum price on the union is attained in $E$, hence $V_0 gt.eq U$, and $p + a gt.eq s$ by $b - a lt.eq m - 1$. This suffices. When $v > U$, put $x = U\/v$. Then it suffices to check #formula("", $display(kappa +\(d - m\)x lt.eq max\(p x\,q\)+ a\,#h(2em) 0 lt.eq x lt.eq 1 .)$) At zero the right side is one. At $x = 1$ use $p + a gt.eq s$. At the only possible breakpoint $q\/p$ use (1) and $q + a = 1$. This proves the lemma. $square.stroked.tiny$

== Charging the other family on a matching
<ch-savings-charging-the-other-family-on-a-matching>
Here instead $1 lt.eq b lt.eq 2$, $0 < a lt.eq 1$ and the #strong[large] first set $E$ is for the $X$-first branches, with $d =\|E\|gt.eq 2$. Keep $p = 2 - b$ and $q = 1 - a$. Put $alpha = a\/b$. Assume there is a matching of mass $r in\[max\(p\,q\)\,1\]$ between $D\\E$ and $E$. Allow $r = 0$ if $p = q = 0$. Set #formula("", $display(C = frac(\(q -\(1 - alpha\)r\)_(+), alpha) .)$) Assume the following.

- Every vertex of $E$ has degree at least $m$ and $d + m gt.eq 4 + C$.
- Every independent subset of $E$ of mass greater than one has neighborhood of mass at least $2 + C$.
- A matching of mass at least $3 + C - d$ goes across the cut of $E$. This need not be the specified matching.

#strong[Lemma.] There is a two-position fractional placement. When $r = 1$ one has $C = 0$. For $a = 1\,b = 2$ one may weaken the first condition to $d + 3 m\/2 gt.eq 4$.

#strong[Proof.] Assign the $Y$-first family by sampling from the specified matching proportionally to mass, placing $Y$ in $D\\E$ and $X$ in $E$. Skip this step when $r = 0$. In a subset of mass $x$ inside or outside $E$ the respective remaining capacity is at least #formula("", $display(u\(x\)= x -\(q\/r\)min\(x\,r\)\,quad v\(x\)= x -\(p\/r\)min\(x\,r\).)$) When $r = 0$ read both functions as $x$. They are increasing in the weak sense, and #formula("4", $display(u\(x\)gt.eq x - q\,#h(2em) u\(x\)\/alpha gt.eq x - C\,quad v\(x\)gt.eq x - p .)$) For the middle bound check $0\,r$ and the slope above $r$.

By separation against the remaining capacities we need only show that for any nonnegative prices $lambda$, #formula("", $display(P = min_(i in E\,med i j in G)\(a lambda_i + b lambda_j\))$) is at most the integral in the remaining capacities. This suffices by sending each $X$-first branch to a minimizing pair. For $t gt.eq 0$ put #formula("", $display(I_t = E inter { lambda < t }\,quad U_t =\|E\\I_t\|\,quad W_t =\|N\(I_t\)\\E\|.)$) For $0 lt.eq t lt.eq P\/\(a + b\)$ put $s =\(P - b t\)\/a$. The integral in question is at least #formula("5", $display(integral_0^(P\/\(a + b\))\[u\(U_t\)+ u\(U_s\)\/alpha + alpha v\(W_t\)+ v\(W_s\)\]thin d t .)$) Indeed inside $E$ integrate levels $t$ and $s$. Outside $E$, neighbors of $I_s$ pay at least $t$, and neighbors of $I_t$ pay at least $\(P - a t\)\/b$. These two levels run over disjoint intervals up to one endpoint. This proves (5).

Each integrand is at least $a + b$.

- If $I_t$ is empty, the global crossing gives $U_s + W_s gt.eq 3 + C - d$. This holds since every crossing edge is covered by the inside set of mass $U_s$ and the outside neighbors of $I_s$. Thus (4) gives at least $d - q + 3 + C - d - C - p = a + b$.
- For $0 <\|I_t\|lt.eq 1$, all neighbors of $I_t$ in $E$ have price at least $s$ by reversing the edge, so $U_s + W_t gt.eq m$. Use $W_s gt.eq W_t$ and (4) to get at least $d - 1 - q + m - C - p gt.eq a + b$. For $a = 1\,b = 2$, use instead $2 U_s + 1.5 W_t gt.eq 1.5 m$ for the last three terms.
- Otherwise $I_t$ is independent as $t lt.eq P\/\(a + b\)$. We now have $U_s + W_t gt.eq 2 + C$. Since $U_t gt.eq U_s$ and $W_s gt.eq W_t$, (4) gives at least $\(1 + alpha\)\(U_s + W_t - C - p\)gt.eq\(1 + alpha\)b = a + b$.

Integrating finishes the proof. $square.stroked.tiny$

== When the other family can start for free
<ch-savings-when-the-other-family-can-start-for-free>
Suppose $0 < a lt.eq b lt.eq 2$, $a lt.eq 1$. The $X$-first set $E$ has mass $d gt.eq 2.2$, its exterior mass $c$ is at most $2.01$, every vertex has degree at least $m gt.eq 1$, and $d + m gt.eq 4$. Assume independent subsets of $E$ of mass above one have neighborhood mass at least $2.2$, and the cut of $E$ has a matching of mass at least $3 - d$.

#strong[Lemma.] Let $lambda$ be nonnegative prices vanishing at some $z$ in the other first set $D$, of any size. Set #formula("", $display(P = min_(i in E\,med i j in G)\(a lambda_i + b lambda_j\)\,#h(2em) v = min_(N\(z\)) lambda .)$) Then $P +\(1 - a\)v lt.eq integral lambda$. In particular this price function cannot separate the attainable two-position loads from the allowed capacities.

#strong[Proof.] The case $P = 0$ follows by summing over $N\(z\)$. Otherwise scale so that $P = a + b$, and set $alpha = a\/b$, $h = 1 + 1\/alpha$, $q = 1 - a$.

First $integral lambda gt.eq 3$. In (5) take both $u\,v$ there to be the identity. The first two cases for $I_t$ give $d + 3 - d = 3$ and $d - 1 + m gt.eq 3$, respectively. For $\|I_t\|> 1$ the integrand is at least #formula("", $display(\(1 + 1\/alpha\)U_s +\(1 + alpha\)W_t gt.eq 2.2 + 0.19\/alpha + 2.01 alpha > 3\,)$) since $U_s + W_t gt.eq 2.2$ and $W_t lt.eq c$. This covers $v lt.eq 1$ as $P + q = 1 + b$. For $v gt.eq h$ use $integral lambda gt.eq m v gt.eq P + q v$. Hence $1 < v < h$ remains.

Take $Z subset.eq N\(z\)$ of mass $m$, splitting a last vertex if needed. Every member of $Z inter E$ pays at least $h$ by using the edge toward $z$. Let $1 - ell$ be the lesser of one and the first value $u$ with $\|E inter { lambda lt.eq u }\|> 1$. Some mass at least $d - 1$ in $E$ pays at least $1 - ell$. If $ell > 0$, the set $E inter { lambda lt.eq 1 - ell }$ is independent. Choose mass $2.2$ among its neighbors, partitioned into $A$ inside $E$ and $B$ outside it. Then #formula("6", $display(lambda\|_A gt.eq 1 + ell\/alpha\,#h(2em) lambda\|_B gt.eq 1 + alpha ell\,)$) using both directions for the first inequality.

Here is the endpoint comparison. Write $v =\(1 - ell\)v_0 + ell v_1$ with $1 lt.eq v_0\,v_1 lt.eq h$. When $v lt.eq 1 + alpha ell$ take $v_0 = 1$, $v_1 lt.eq 1 + alpha$. Otherwise take $v_1 gt.eq 1 + alpha$, possible since the upper endpoint is $h$ for both. Define two price floors, using the maximum wherever requirements overlap.

- The first has value at least one wherever the price in $E$ is at least $1 - ell$, and values $h\,v_0$ on $Z inter E\,Z\\E$, respectively.
- The second requires $h$ on $A$ and on $Z inter E$, $1 + alpha$ on $B$, and $v_1$ on $Z\\E$.

Set both floors to the least nonnegative values allowed. If $ell = 0$ ignore the second floor. The actual prices dominate their convex combination with coefficients $1 - ell\,ell$. Inside $E$ this follows from (6) and the requirement on $Z$. At a point of $B inter Z$ it uses exactly our choice of $v_0\,v_1$ on the same side of the breakpoint. At the other exterior vertices it is immediate.

The first floor, writing $K =\|Z inter E\|$, has integral at least #formula("", $display(d - 1 + K\/alpha +\(m - K\)v_0 .)$) This is at least $P + q v_0$, by checking $v_0 = 1\,h$. At one use $d - 1 + m gt.eq 3$ and at $h$ the charge on $Z$ alone suffices. The second floor has integral at least $P + q v_1$ at $v_1 = h$ for the same reason. For $v_1 lt.eq 1 + alpha$ use just $A\,B$, giving at least #formula("", $display(2.2 + 0.19\/alpha + 2.01 alpha > 3 + alpha gt.eq 1 + b + q alpha .)$) Here $0.19\/alpha + 1.01 alpha gt.eq 2 sqrt(0.1919) > 0.8$. Between $1 + alpha$ and $h$ the integral is affine in $v_1$. The convex combination proves the result. $square.stroked.tiny$

== Finishing the case of at least one unit in the opposite part
<ch-savings-finishing-the-case-of-at-least-one-unit-in-the-opposite-part>
#strong[Theorem.] Let $0 < a lt.eq 1$, $1 lt.eq b lt.eq 2$, $p = 2 - b$, $q = 1 - a$, with $E$ for $X$-first branches of masses $a\,b$ and $D$ for $Y$-first branches of masses $p\,q$. Suppose that

- $d =\|E\|gt.eq 2.2$, $\|V\\E\|lt.eq 2.01$, $\|D\|gt.eq 2$, and $\|D union E\|gt.eq 3$,
- the minimum degree is at least $m gt.eq 1.2$ with $d + m gt.eq 4$,
- the cut of $E$ has matching mass at least $3 - d$, and every independent subset of $E$ of mass above one has neighborhood mass at least $2.2$.

Then both families together admit a fractional #strong[two-position] placement. In particular there is no requirement that $D$ supply a matched unit exterior to $E$.

#strong[Proof.] As for (1), subtract the minimum price on the union and take positive parts. Keep the notation $lambda$ for the resulting prices. Write #formula("", $display(P = min_(i in E\,med i j in G)\(a lambda_i + b lambda_j\)\,quad L = min_(i in D\,med i j in G)\(p lambda_i + q lambda_j\).)$) If the zero is in $D$, the preceding lemma suffices. Suppose then $z in E$ has price zero. The case $P = 0$ is immediate. In fact for any nonnegative $g$, a cheapest vertex in $D$ and a cheapest neighbor have respective prices $t\,r$ satisfying #formula("7", $display(integral g gt.eq 2 t + m\(r - t\)_(+) gt.eq p t + q r .)$) Use the full two units in $D$ and count any excess on the neighborhood separately. For $P = 0$ take $g = lambda$.

Scale $P = a + b$, set $alpha = a\/b$, and use $integral lambda gt.eq 3$ as in the previous lemma. We need only treat #formula("", $display(Delta = L - p - q > 0\,#h(2em) g =\(lambda - 1\)_(+)\,#h(2em) B = integral min\(lambda\,1\).)$) The goal is $B + integral g gt.eq 3 + Delta$. Always $integral g gt.eq Delta$ by (7), since $lambda lt.eq 1 + g$.

Take $Z subset.eq N\(z\)$ of mass $m$, $K = Z inter E$ and $k_0 =\|K\|$. The zero at $z$ forces $g gt.eq 1\/alpha$ on $K$ and $lambda gt.eq 1 + alpha$ throughout $Z$. Take $1 - ell$ as in the preceding proof. Up to that level, the price superlevel sets have mass at least #formula("8", $display(d - 1 + m - k_0 med gt.eq med 3 - k_0 .)$) For $ell > 0$ the independent set $I = E inter { lambda lt.eq 1 - ell }$ has mass above one. Choose a set $S$ of mass $2.2$ in its neighborhood. By (6), #formula("9", $display(g gt.eq alpha ell upright(" on ") S\,#h(2em) g gt.eq ell\/alpha upright(" on ") S inter E\,#h(2em)\|S inter E\|gt.eq 0.19 .)$) In particular from $1 - ell$ up to one the superlevel sets have mass at least $2.2$.

We will reduce $g$ by $1 - ell$ on a chosen subset of $K$. The resulting $g'$ is nonnegative, still satisfies (9), and $g' gt.eq\(1 - alpha\)g gt.eq q g$. Indeed on $K$ the reduction leaves at least $1\/alpha - 1 + ell gt.eq ell\/alpha$. This operation compensates for the loss in (8).

=== A cheap vertex in the other set
<ch-savings-a-cheap-vertex-in-the-other-set>
If $y in D$ has $lambda_y lt.eq 1$, every neighbor of $y$ pays $q g gt.eq Delta$. Reduce on all of $K$. Then #formula("10", $display(B + integral g med gt.eq med 3 - 0.8 ell + integral g' .)$) We have $g' gt.eq Delta$ on mass at least $1.2$. If $ell > 0$, set aside $0.19$ mass of $S inter E$ first, then one unit of those neighbors avoiding the set-aside mass, and finally another $1.01$ from $S$ disjoint from both. Using (9), #formula("", $display(integral g' gt.eq Delta +\(0.19\/alpha + 1.01 alpha\)ell med gt.eq med Delta + 0.8 ell .)$) At $ell = 0$ just use the neighbors. This proves the claim.

=== All of the other set pays at least one
<ch-savings-all-of-the-other-set-pays-at-least-one>
Suppose now $min_D lambda gt.eq 1$. First take $ell = 0$. Then $B gt.eq max\(2\,3 - k_0\)$, so reduce on mass $min\(k_0\,1\)$ of $K$. Use $t\,r$ as in (7) for $g$. Outside that mass $g' = g$, and inside it $g' gt.eq\(1 - alpha\)g$. Use this discount in the two counts of (7) to get #formula("", $display(integral g' gt.eq\(2 - alpha\)t +\(m - alpha\)\(r - t\)_(+) gt.eq p t + q r gt.eq Delta .)$) Indeed $2 - alpha gt.eq p + q$ by $b gt.eq 1$ and $m - alpha gt.eq q$. Adding back the reduction proves the result.

Finally let $ell > 0$ and put $x =\|D inter S\|$. The whole of $D union S$ pays at least one, whence $B gt.eq 4.2 - x$. If $x lt.eq 1.2$, (7) already suffices. Otherwise reduce on mass $u = min\(k_0\,x - 1.2\)$ of $K$. Apply (8) and the bound from $D union S$ up to level $1 - ell$, and just the latter bound from there to one. We get #formula("", $display(B + integral g gt.eq 3 -\(x - 1.2\)ell + integral g' .)$) Every vertex of $D inter S$ can start a branch on an edge towards $I$, so $p g gt.eq Delta + q ell$ there. If $p = 0$ this is impossible. Otherwise put #formula("", $display(t = max\(alpha ell\,\(Delta + q ell\)\/p\).)$) On $D inter S$ we have $g gt.eq t$ and on its reduced portion $g' gt.eq\(1 - alpha\)t + ell$ since $alpha g gt.eq 1$ there. Consequently #formula("", $display(integral g' gt.eq x t - u\(alpha t - ell\)_(+) +\(2.2 - x\)alpha ell gt.eq Delta +\(x - 1.2\)ell .)$) For the second inequality use $Delta lt.eq p t - q ell$. The slope after subtracting $p t$ is nonnegative as $x - alpha u gt.eq 1.2 > p$. At $t = alpha ell$ the required comparison is $\(2.2 - p\)alpha + q gt.eq x - 1.2$, true since the left side is $1 + 0.2 alpha$ and $x lt.eq 2.2$. This finishes the proof. $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[05 #h(6pt) / #h(6pt) PRICES]
#v(-3pt)
= Prices for two families of rooted trees
<ch-prices>
The first vertex of a tree attached to a hub has to go into that hub\'s neighborhood. Later vertices on the same side need not go there. We use this distinction to allocate both families in a single graph.

== Allocation lemma
<ch-prices-allocation-lemma>
Let $G$ be a finite graph with positive vertex masses totaling $n_0 gt.eq 4.2$ and every degree at least $\(n_0 + 0.2\)\/2$ by mass. Two distinguished sets $D\,E$ each have mass at least $\(n_0 + 0.2\)\/2$. They need not be neighborhoods in $G$. Take two finite families of rooted trees. Each tree has a positive weight paid at every one of its vertices. Call its root side the first side. Write $p\,q$ for the total first and opposite masses in the first family, and $u\,v$ for the corresponding totals in the second. Suppose #formula("", $display({ p + v\,q + u } = { 1\,2 }\,#h(2em) p + q gt.eq 1.5 .)$)

A placement for a tree in the first family puts its root on $i in D$, all opposite vertices on a neighbor $j$ of $i$, and all remaining first-side vertices on one neighbor of $j$ (possibly $i$). For the second family use $E$. This is a homomorphism. A #strong[fractional allocation] gives a probability distribution on the placements of each tree so that the total expected mass on each vertex of $G$ does not exceed its capacity, the given vertex mass.

#strong[Lemma.] Let $H = 0$ for $u < 0.2$, and $H = 0.2$ otherwise. Suppose the following conditions hold.

- The bipartite graph of edges crossing from $D$ to its complement has a fractional matching of mass at least $3 -\|D\|- H$, with vertex capacities as in $G$.
- If $H = 0.2$, assume $\|D union E\|gt.eq 3$.

Then there is a fractional allocation.

=== Savings
<ch-prices-savings>
It suffices to show that for every nonnegative price function $lambda$ on the vertices of $G$ with $integral lambda = 1$ there are placements of total cost at most one. The integral uses the given vertex masses and the cost uses the masses placed. Indeed if the convex hull of attainable load vectors misses the closed box of coordinatewise upper bounds (open towards $- oo$), strict separation gives a nonnegative price vector with larger cost than the capacities. All capacities are positive so we can normalize. The minimum for any price is obtained by minimizing separately in each tree.

Put #formula("", $display(t = max_(S in cal(S)) min_(j in S)\(3 lambda_j - 1\)\,#h(2em) cal(S) = { D\,E } union { N\(z\): z in V\(G\)} .)$) If $t lt.eq 0$, every required choice can be made at price at most $1\/3$, so suppose $t > 0$. Set #formula("", $display(h = 1 +\(1 - 3 lambda\)\/t\,quad W = 1 + 1\/t\,quad N = integral\(- h\)_(+)\,quad c = 15\/4\,quad g = c + 5 N\/4 .)$) It suffices to get total #strong[savings] (the sum of $h$ over the placements with their given masses) at least three. Each set in $cal(S)$ contains a vertex of nonnegative savings. One such set has maximum zero, so the positive support has mass at most $\(n_0 - 0.2\)\/2 lt.eq n_0 - 3 + 0.8$. Also $h lt.eq W$ and #formula("", $display(integral h = 3 +\(n_0 - 3\)W\,#h(2em) integral h_(+) = 3 +\(n_0 - 3\)W + N .)$) It follows that $W gt.eq g$ and every set of mass at least three contains a vertex of savings at least $g$. Indeed outside the set at most $n_0 - 3$ mass contributes, and each unit of positive support outside reduces the remaining allowance inside.

Write #formula("", $display(U_D = max_(i in D) h_i\,#h(2em) K_D = max_(i in D\,thin i j in E\(G\)) { h_j + min\(0\,h_i\)}\,)$) and similarly for $E$. Here $E\(G\)$ denotes edges. The first family can earn at least $p U_D$ by putting its whole first side at one vertex and sending the opposite side to a nonnegative neighbor. It can also earn at least $q K_D$. Use a maximizing pair for trees with at least one opposite vertex, then a nonnegative neighbor for the remaining first vertices. At most $q$ mass pays a negative first price, and one-vertex trees can earn nonnegative savings. A third bound is #formula("1", $display(q g - 5 N p .)$) Take a vertex $z$ of savings at least $g$. The intersection $D inter N\(z\)$ has mass at least $0.2$, hence has some vertex of savings at least $- 5 N$. Start there and send every opposite vertex to $z$. Use the corresponding three bounds with $u\,v\,E$ for the second family.

=== Using the crossing
<ch-prices-using-the-crossing>
Put $C = max\(U_D\,K_D\)$. We can select $3 - H$ mass consisting of vertices of $D$ and both ends of crossing edges matched in the hypothesis. Its signed savings integral is at most $C$ times the mass of its positive support. Indeed each matched pair pays at most $C$ per positive endpoint, by the definitions. For fractional matchings split the vertices into portions. If $\|D\|< 3 - H$, take all of $D$ and just enough matching across the cut. When $H > 0$ we can then add $H$ disjoint mass from $E$ since the union has mass at least three. If $\|D\|gt.eq 3 - H$, take $3 - H$ from $D$ directly, still leaving $H$ available in $E$ by taking from $D\\E$ first.

Thus when $H = 0$, $C gt.eq c$. More precisely put aside the negative endpoints of pairs whose other endpoint is positive. These endpoints have total mass at most $0.8$. If $C lt.eq W$, the negative integral outside the set put aside is at most #formula("2", $display(0.8 C - 3 .)$) To see this, add that negative integral back to $integral h$. On each pair we still charge at most $C$ per positive endpoint. Outside the selected three units we charge at most $W$ on at most $n_0 - 3$ units. The total positive support available is at most $n_0 - 3 + 0.8$, giving the bound. Here $C lt.eq W$ always.

When $H = 0.2$ and $C lt.eq U_E$, the identical count with the added $H$ units gives #formula("3", $display(0.6 C + 0.2 U_E gt.eq 3 .)$) The largest price allowance $W$ accounts for at most $n_0 - 3$ units, then $U_E$ for at most $0.2$, and then $C$. If $C > U_E$, the same argument simply gives $C gt.eq c$.

=== When both first sets pay well
<ch-prices-when-both-first-sets-pay-well>
Suppose $U_D\,U_E gt.eq c$ and at least one is at least $g$. Write $a$ for the first mass of a family with that higher bound, $b$ for the other first mass, and $R = a + b$. We may assume $R < 0.8$, since otherwise $c R gt.eq 3$. Using (1) twice gives savings at least #formula("", $display(\(3 - R\)g - 5 N R = 3.75\(3 - R\)+\(3.75 - 6.25 R\)N .)$) This exceeds three if $R lt.eq 0.6$ or if $N lt.eq 4.2$. In the remaining case suppose direct placement gives less than three, so $1.25 N a < 3 - 3.75 R$. The opposite mass of that family is at least $1 - b$. Using (1) there and $c b$ in the other gives #formula("", $display(\(1 - b\)g - 5 N a + c b = 3.75 + 1.25 N\(1 - R\)- 3.75 N a > 3.75 + 5.25\(1 - R\)- 3\(3 - 3.75 R\)= 6 R > 3 .)$)

=== Finishing the price bound
<ch-prices-finishing-the-price-bound>
First let $H = 0$ and $u < 0.2$. If $K_D gt.eq c$, then $q gt.eq 1 - u > 0.8$ suffices. Otherwise $U_D = C gt.eq c$ by (2). Take $z in D$ achieving $C$. If $N\(z\)$ contains a vertex paying at least $c$, place the whole first family on this edge, earning $c\(p + q\)> 3$. If $\|E union N\(z\)\|gt.eq 3$, we now have $U_E gt.eq g$ and can use the preceding case.

Otherwise $\|E inter N\(z\)\|> 1.4$. Even after omitting the portions put aside in (2), there is more than $0.6$ available. Some vertex there pays at least $-\(0.8 C - 3\)\/0.6$. Start the second family there and send all its opposite vertices to $z$, using nonnegative neighbors afterwards. In conjunction with direct placement of the first family the savings are at least #formula("", $display(\(p + v\)C - u\(0.8 C - 3\)\/0.6 med gt.eq med c)$) since $p + v gt.eq 1$ and $u < 0.2$.

Now take $H = 0.2$, $u gt.eq 0.2$. At least one of $U_D\,U_E$ is at least $g$ by the union hypothesis. If $U_D gt.eq g$ and $U_E < c$, take $z$ attaining $U_D$. A neighbor paying at least $c$ suffices as above. Otherwise $\|E union N\(z\)\|< 3$, so there is a vertex of $E inter N\(z\)$ paying at least $- N\/1.4$. Thus $K_E gt.eq g - N\/1.4 gt.eq c$ and the two families earn at least $\(p + v\)c$. If both first sets pay at least $c$, the preceding case applies.

It remains to handle $U_E gt.eq g$ and $U_D < c$. If $C > U_E$, then $K_D gt.eq c$ and the earnings are at least $\(q + u\)c$. Otherwise (3) applies. The first family earns at least $C min\(p\,q\)$, so it suffices that $min\(p\,q\)gt.eq 0.6$.

- If $q + u = 1$, then $q lt.eq 0.8$, $p gt.eq 0.7$, and $min\(p\,q\)+ u gt.eq 0.9$. Since $U_E gt.eq C$ and $u gt.eq 0.2$,
  \(3) suffices even when $q < 0.6$.
- If $q + u = 2$ and $q < 0.6$, direct placement of the second family suffices. For $p < 0.6$, use (1) for the first and direct placement for the second, earning at least $2 g - 3 N = 7.5 - N\/2$. This suffices for $N lt.eq 9$. When $N gt.eq 9$ use $u g gt.eq 0.2 dot.op 15 = 3$.

This proves the fractional allocation lemma. $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[06 #h(6pt) / #h(6pt) TRANSFER]
#v(-3pt)
= Distributing many hub neighborhoods
<ch-transfer>
Here is a way to replace one ordered pair of vertices by a prescribed sparse forest of hubs. All capacities in this note are vertex counts. For a graph on at most $5 k$ vertices, let $N\(v\)$ denote the neighborhood in one fixed color.

== A weighted forest in a dense relation
<ch-transfer-a-weighted-forest-in-a-dense-relation>
#strong[Lemma.] Fix $gamma\,lambda > 0$. Let $F$ be a bipartite forest with parts $P\,Q$ and $o\(k\)$ vertices. Give its vertices nonnegative weights totaling at most $4 k$. Given a directed relation $cal(E)$ on the host containing at least $gamma k^2$ ordered pairs, there is an injection of $F$ into that host mapping each edge $p q$, $p in P\,q in Q$, to $cal(E)$. Moreover every $P' subset P\,Q' subset Q$ of weight at least $lambda k$ each contain a pair whose image belongs to $cal(E)$.

The injections may depend on the weights. Sets in the last assertion are tested simultaneously. The assertion includes isolated vertices of $F$.

#strong[Proof.] Ignore loops, then randomly split the host into two sides. We may retain at least $gamma k^2\/5$ edges directed from the first side to the second, by expectation. Take $0 < d < gamma\/300$. For any fixed $alpha > 0$ as small as needed there are linear-sized subsets $U\,W$ of the two sides such that any subpair of relative sizes at least $alpha$ has density at least $d$. Indeed the initial density is at least $2 d$. Split a violating pair at its witnesses. The other three rectangles together have density surplus, measured relative to the old mean, of at least $d alpha^2$ times the old area. Some rectangle thus has both area fraction and density increment at least $d alpha^2\/3$. Iterate until the desired property holds.

Choose $t$ large in terms of $d\,lambda$ and call a vertex heavy if its weight exceeds $lambda k\/\(2 t\)$. There are at most $C = ceil.l 8 t\/lambda ceil.r$ heavy vertices. Embed these first, requiring all possible heavy cross pairs in $cal(E)$. Maintain the two unused pools in $U\,W$ seeing every opposite heavy vertex already chosen. At each step all but at most $alpha$ of the original same-side set, as a fraction, have relative degree at least $d\/2$ to the other pool. Choose one and restrict the other pool. For $alpha$ sufficiently small this leaves two pools each of relative size at least $c =\(d\/3\)^C$. All pairs involving a heavy vertex and an opposite image will belong to $cal(E)$.

Put $beta = alpha\/c$. In the remaining pools $U'\,W'$ the density condition holds above relative size $beta$. In each pool exclude the fraction at most $beta$ of vertices with relative degree below $d\/2$ into the other pool. Embed the light forest in a fixed rooted order with at most one earlier light neighbor, choosing uniformly from allowable unused vertices at each step. Each choice has at least a $d\/4$ fraction of its pool available. For any $t$ specified distinct light vertices on each side their joint image law is therefore bounded above by $\(4\/d\)^(2 t)$ times that of independent uniform samples from $U'\,W'$. This follows by conditioning successively at the selected steps, since the bound holds for every earlier history.

For independent samples the probability that none of the $t^2$ pairs belongs to $cal(E)$ is at most #formula("", $display(t beta + max { beta\,\(1 - d\/2\)^t }^t .)$) Expose the first-side samples one by one, tracking their common nonneighbors in the other pool. While the fraction remaining is at least $beta$, failure to shrink it by a factor $1 - d\/2$ has probability at most $beta$. Now expose the other samples. Choose first $t$ large and then $alpha$ small so that this displayed bound times $\(4\/d\)^(2 t)$ is strictly less than $\(lambda\/8\)^(2 t)$. We may take $0 < lambda lt.eq 1$ throughout.

Independently sample $t$ vertices on each side of $F$ with replacement, giving each its weight divided by $4 k$ as probability and using a null outcome for the unused probability. For every embedding violating the conclusion there are two witness sets of light vertices. The probability of hitting these with distinct vertices at every draw is at least $\(lambda\/8\)^(2 t)$, since fewer than $t$ previous hits remove at most half the required weight on either side. But the unconditional probability of drawing distinct light vertices with all cross pairs absent is strictly smaller, by conditioning on their names and using the preceding estimate. Some embedding therefore works. $square.stroked.tiny$

== The slot assignment
<ch-transfer-the-slot-assignment>
#strong[Lemma.] Let $V_1\,dots.h\,V_m$ be disjoint host cells, each of size $s gt.eq c_0 k$ for a fixed $c_0 > 0$. For each vertex of a forest as above prescribe individual slots, each asking for one distinct host vertex in a specified cell adjacent in the chosen color to the image of its owner. Write $b_i\,a_i$ for the numbers of slots in cell $i$ owned on the $P\,Q$ sides, respectively, and suppose the total is at most $4 k$. For some fixed $h > 0$ suppose every $\(x\,y\)in cal(E)$ is an ordered edge of that color satisfying #formula("1", $display(b_i + h s lt.eq\|V_i inter N\(x\)\| & \(b_i > 0\)\,\
a_i + h s lt.eq\|V_i inter N\(y\)\| & \(a_i > 0\)\,\
b_i + a_i + h s lt.eq\|V_i inter\(N\(x\)union N\(y\)\)\| & \(a_i b_i > 0\).)$) Then the forest embeds in this color and every slot can be filled. We can avoid a previously reserved set of size at most $h s\/4$ per cell when filling the slots. If the reserve must also be avoided by the forest, use a relation avoiding it to begin with. It suffices that $\|cal(E)\|gt.eq gamma k^2$ for some fixed positive $gamma$.

#strong[Proof.] If either part is empty, add an isolated vertex there of weight zero. Use the first lemma with each weight the total number of slots owned and $lambda = h c_0\/4$. Ensure each owner of a slot is incident with the relation by using only the first and second endpoints of its pairs on the respective sides, as in the construction.

Apply Hall\'s theorem cell by cell, excluding the embedded forest and the reserve. A subset of slots with at most $h s\/4$ on one side is covered by the neighborhood bound for a single owner on the other side, or on the nonempty side if there is only one. If both counts exceed this threshold, their owners contain a pair in the relation. Now use the union bound in (1). The loss of $o\(k\)$ vertices from placing the forest is within the margin in either case. $square.stroked.tiny$

For instance if a tree of parts $k\,2 k$ has $o\(k\)$ nonleaves, take its nonleaf forest, one cell consisting of the host, and one slot per leaf at its parent. The #link(<ch-rooted-a-root-with-many-choices>)[good ordered edges] in some color have precisely the three margins in (1). This yields $R\(T\,T\)lt.eq\(4.2 + o\(1\)\)k$, with no restriction on the degrees, diameters or relative leaf loads. The #link(<ch-oneside>)[one-sided argument] will allow a linear number of nonleaves in the larger part.

#pagebreak(weak:true)
#small(tint:ocean)[07 #h(6pt) / #h(6pt) EXPAND]
#v(-3pt)
= Turning independent-set expansion into an allocation
<ch-expand>
== The allocation theorem
<ch-expand-the-allocation-theorem>
Consider a graph $G$ of mass at most $4.21$, with minimum degree at least $1.2$. Assume for every nonempty independent set $J$ that #formula("", $display(\|N\(J\)\|gt.eq 1 +\|J\|quad\(\|J\|lt.eq 1\)\,#h(2em)\|N\(J\)\|gt.eq 2.2 quad\(\|J\|> 1\).)$) Use first sets $E$ for $X$-first branches, $D$ for $Y$-first branches, with #formula("1", $display(\|E\|= d gt.eq 2.2\,#h(2em)\|D\|gt.eq 3 - b\,#h(2em) nu\(E\,V\\E\)gt.eq 3 - d\,\
0 < a lt.eq 1\,quad 1 lt.eq b lt.eq 2\,#h(2em) p = 2 - b\,quad q = 1 - a .)$) Here $nu$ denotes maximum matching mass across the cut, and the $X\,Y$ masses are $a\,b$ on the first family, $q\,p$ on the second.

#strong[Theorem.] There is a two-position fractional placement. No union or adjacency requirement on the two sets is needed.

Use nonnegative prices $lambda$ as in #link(<ch-savings>)[the savings theorem], with #formula("", $display(P = min_(i in E\,med i j in G)\(a lambda_i + b lambda_j\)\,#h(2em) L = min_(i in D\,med i j in G)\(p lambda_i + q lambda_j\).)$) Write $l = 3 - b$, so $l = p + 1 gt.eq p + q$. For any nonnegative prices $g$ let $t$ be the cheapest price on $D$ and $r$ the cheapest price at a neighbor of a minimizing vertex. Then #formula("2", $display(integral g gt.eq l t + 1.2\(r - t\)_(+) gt.eq p t + q r .)$) This follows by using the mass of $D$ and then counting the excess on that neighborhood. Thus $P + L lt.eq integral lambda$ if $P = 0$. Otherwise scale to $P = a + b$ and put #formula("", $display(alpha = a\/b\,#h(2em) g =\(lambda - 1\)_(+)\,#h(2em) Delta = L - p - q\,#h(2em) B = integral min\(lambda\,1\).)$) In particular $0 < alpha lt.eq a lt.eq 1$. Our target is #formula("3", $display(B + integral g gt.eq 3 + Delta .)$) We always have $Delta lt.eq p t + q r lt.eq integral g$ by (2) since $lambda lt.eq 1 + g$.

=== Paying the low levels
<ch-expand-paying-the-low-levels>
Let $1 - ell$ be the lesser of one and the first price at which a mass strictly greater than one in $E$ has price at most that value. For $0 < s < 1$ write #formula("", $display(F\(s\)=\|{ lambda gt.eq s }\|\,#h(2em) I_s = E inter { lambda < s }\,#h(2em) A_s = E inter { alpha g gt.eq 1 - s } .)$) The key estimate is #formula("4", $display(3 - F\(s\)med lt.eq med\|A_s\|\,#h(2em) 0 < s < 1 - ell .)$) If $I_s$ is empty, each crossing edge has exterior price at least $s$ or inside endpoint in $A_s$, by the definition of $P$. Charge the matching in (1) and add the $d$ units of $E$. Otherwise $I_s$ is independent of mass at most one. Each neighbor inside $E$ belongs to $A_s$, by reversing the edge. Each outside neighbor has price above one. Consequently #formula("", $display(F\(s\)+\|A_s\|gt.eq d -\|I_s\|+\|N\(I_s\)\|gt.eq d + 1 gt.eq 3 .)$)

Suppose $3 - F\(s\)lt.eq u$ also holds for all $0 < s < 1 - ell$, where $u gt.eq 0$. In $E$ take the top $u$ units of $g$ (or all of $E$ if smaller), splitting a tie if necessary. Reduce $g$ there by #formula("", $display(min\(1 - ell\,\(alpha g - ell\)_(+)\))$) and call the result $g'$. Since $A_s$ are upper level sets of this #strong[one] price function on $E$, their intersections with the selected portion have masses $min\(u\,\|A_s\|\)$. Integration in (4) gives #formula("5", $display(integral_0^(1 - ell) F\(s\)thin d s gt.eq 3\(1 - ell\)- integral\(g - g'\).)$) This step pays for all the lost levels using a single choice of the highest prices. We have $g' gt.eq\(1 - alpha\)g gt.eq q g$. Wherever the reduction is positive, $g' gt.eq\(1 - alpha\)g + ell$.

If $ell > 0$, the set $I = E inter { lambda lt.eq 1 - ell }$ is independent with mass greater than one. Choose $S subset N\(I\)$ of mass $2.2$. By using both directions within $E$ we get #formula("6", $display(g' gt.eq alpha ell upright(" on ") S\,#h(2em) g' gt.eq ell\/alpha upright(" on ") S inter E\,#h(2em)\|S inter E\|gt.eq 0.19 .)$) Indeed on $S inter E$ even the reduced price is at least $\(1 - alpha\)ell\/alpha + ell = ell\/alpha$. Also $F\(s\)gt.eq 2.2$ on $1 - ell < s < 1$. It follows from (5) that #formula("7", $display(B + integral g gt.eq 3 - 0.8 ell + integral g' .)$) At $ell = 0$ use (5) directly.

=== When D contains a vertex of price at most one
<ch-expand-when-d-contains-a-vertex-of-price-at-most-one>
Use (5) with $u = d$, valid by (4). At every neighbor of such a vertex $q g gt.eq Delta$. Thus $g' gt.eq Delta$ on at least $1.2$ units. If $ell > 0$, first set aside $0.19$ mass of $S inter E$, then take one unit among the neighbors avoiding that portion, then $1.01$ further units of $S$ disjoint from both. By (6) #formula("", $display(integral g' gt.eq Delta +\(0.19\/alpha + 1.01 alpha\)ell gt.eq Delta + 0.8 ell .)$) Use $2 sqrt(0.19 dot.op 1.01) > 0.8$. At $ell = 0$ use just the neighbors. This proves (3).

=== When all of D pays at least one
<ch-expand-when-all-of-d-pays-at-least-one>
If $ell = 0$, we can take $u = 3 - l = b$ in (5), since $F\(s\)gt.eq l$ for $s < 1$. In the two counts of (2) the discount by a factor down to $1 - alpha$ affects mass at most $b$. Therefore #formula("", $display(integral g' gt.eq\(l - alpha b\)t +\(1.2 - alpha b\)\(r - t\)_(+) gt.eq p t + q r gt.eq Delta .)$) Here $l - alpha b = p + q$ and $1.2 - alpha b gt.eq q$. Together with (5) this suffices.

If $ell > 0$, let $x =\|S inter D\|$. The whole of $S union D$ pays at least one, so $F\(s\)gt.eq l + 2.2 - x$ when $s < 1$. If $x lt.eq l - 0.8$, we have $B gt.eq 3$ and (2) suffices. Otherwise take $u = x - l + 0.8$ in (5). Then #formula("8", $display(B + integral g gt.eq 3 - u ell + integral g' .)$) We also know $u lt.eq b$ by $x lt.eq 2.2$. We can and do use a subset of $D$ of mass exactly $l$ in this paragraph, redefining $x$ using that subset, since all the price inequalities remain true on it. Thus $u lt.eq 0.8$.

Every vertex of $S inter D$ can start a branch on an edge toward $I$, giving $p g gt.eq Delta + q ell$ there. If $p = 0$ we have $Delta lt.eq - q ell lt.eq 0$. In that case (6) gives $integral g' gt.eq 0.8 ell$, as required by (8). Otherwise put $w = max\(alpha ell\,\(Delta + q ell\)\/p\)$. Every such vertex has $g gt.eq w$ and, on the portion selected for reduction, $g' gt.eq w -\(alpha w - ell\)_(+)$. Consequently #formula("", $display(integral g' gt.eq x w - u\(alpha w - ell\)_(+) +\(2.2 - x\)alpha ell gt.eq Delta + u ell .)$) For the second inequality replace $Delta$ by $p w - q ell$. The slope after subtracting $p w$ is positive since $x - alpha u gt.eq l - 0.8 = p + 0.2$. At $w = alpha ell$ use $\(2.2 - p\)alpha + q = 1 + 0.2 alpha gt.eq u$. This proves (3) and hence the theorem. $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[08 #h(6pt) / #h(6pt) REGROW]
#v(-3pt)
= Regrowing a forest
<ch-regrow>
#strong[Theorem.] For every $0 < epsilon.alt lt.eq 0.01$ put $zeta = epsilon.alt^2\/400000$. For all sufficiently large $k$, every tree with parts $k\,2 k$ and at most $zeta k$ vertices outside distance two from some vertex in the smaller part has diagonal Ramsey number at most $\(4.2 + epsilon.alt\)k$.

In particular this holds uniformly if the number outside the ball is $o\(k\)$. Those vertices can form branches of any depth. The center needs to be in the smaller part. Even a vertex of degree $2 k - 1$ need not satisfy the ball condition. The one missing vertex in the larger part could have nearly $k$ children.

== A reserve
<ch-regrow-a-reserve>
Use $n = floor.l\(4.2 + epsilon.alt\)k floor.r$ and let #formula("", $display(eta = epsilon.alt\/10\,#h(2em) c = eta\/100\,#h(2em) p = eta\/10\,#h(2em) zeta = p c\/4 .)$) In each color $i$ separately, repeatedly remove a vertex of current degree below $c k$ until the remaining set $C_i$ has minimum degree at least $c k$ in color $i$, possibly vacuously.

First suppose both deletions cost fewer than $eta k$ vertices. Select a set $U$ of at most $eta k$ vertices with #formula("", $display(\|U inter N_i\(x\)inter C_i\|gt.eq p c k\/2 quad\(i in { R\,B }\,med x in C_i\).)$) Independent selection with probability $p$ works with probability tending to one, by exponential tails and the union bound. Pad the induced radius-two ball to the parts $k\,2 k$ by adjoining missing neighbors to the center and missing second-level leaves to one neighbor. Apply #link(<ch-rooted>)[the rooted theorem] with $epsilon.alt\/2$ to $\(C_R inter C_B\)\\U$, which has more than $\(4.2 + epsilon.alt\/2\)k$ vertices. Retain just the original ball in the color obtained, say $i$. Embed the omitted forest greedily in order of distance to the center, always choosing from $U inter C_i$. At every step the parent lies in $C_i$, and at most $p c k\/4$ vertices in the reserve are used.

== Many low degrees in one color
<ch-regrow-many-low-degrees-in-one-color>
Otherwise take the first $ceil.l eta k ceil.r$ vertices peeled in one color, say red. Their sum of original red degrees is at most $2 c k$ times their number. Indeed each incident edge is charged at its first deletion and contributes to the sum at most twice. At least half of these vertices form a set $L$ of original red degrees at most $4 c k$. Discard every vertex missing at least $\|L\|\/2$ blue neighbors in $L$, counting the vertex itself as missing. At most $8 c k + 2$ are discarded, by summing over $L$, and all of $L$ survives. The remaining vertex set $W$ has blue minimum degree at least $\|L\|\/2 > c k$.

Take $U subset W$ as before with $\|U\|lt.eq eta k$ and $\|N_B\(x\)inter U\|gt.eq p c k\/2$ for every $x in W$. We may also require $\|U inter L\|lt.eq\|L\|\/4$ by the same selection. The order of $W\\U$ is between $\(4.2 + epsilon.alt\/2\)k$ and $\(4.2 + epsilon.alt\)k$.

Use the #link(<ch-rooted-from-a-crossing-matching-to-a-tree>)[matching argument] for the padded ball on this last host, interchanging colors, with $delta = epsilon.alt\/\(2 dot.op 10^5\)$. A vertex in $L\\U$ has blue degree greater than $3 k$. Take one as root and choose all large parents among its blue neighbors in $L\\U$. There are linearly many choices and a bounded number of large parents. Their actual blue degrees exceed $3 k$ as well. Match all the dummy leaves greedily, requiring at most $k - 1$ edges. The exterior requirement $\(3 - d + 5 delta\)k$ is negative here since $d > 4$. If augmentation reaches the prescribed target, the same rounding and small branch placement embeds the ball in blue. Regrow in $U$ as above.

If augmentation fails, the vertex cover in that argument gives a set $Z$ of more than $\(1 + 2 delta\)k$ vertices contained in a set $Y$ of more than $3.1 k$ original vertices. There are no marked pairs joining $Z$ to $Y$. Here $Z = A inter D'$ and $Y$ consists of the original vertices in $A union B$, in the notation for the weights $0\,1\/2\,1$. At most $delta^6 k^2$ actual blue edges join them. Choose $ceil.l\(1 + delta\)k ceil.r$ vertices from $Z$ and take the rest of $Y$ as the other side. Deleting vertices of cross blue degree greater than $delta^2 k$ costs at most $2 delta^4 k$ vertices. The two sides have sizes greater than $\(1 + delta\/2\)k\,\(2 + delta\/2\)k$, respectively. Consequently the entire tree embeds greedily in red, with its bipartition respected. $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[09 #h(6pt) / #h(6pt) MIXED]
#v(-3pt)
= The case of many vertices behind the smaller part
<ch-mixed>
== A minimum over both colors
<ch-mixed-a-minimum-over-both-colors>
We prove the expansion needed in #link(<ch-expand>)[§7] without any minimum degree on the host. For the moment let the tree masses be as in #link(<ch-small>)[§23] with $b gt.eq 1$, in a sequence of avoiding colorings. We can use the same argument for $0.8 lt.eq b lt.eq 1$ if $a lt.eq b$. In fact the first matching step still has $a h\/b lt.eq h$ and when $h > 0$ #formula("", $display(x + h\/b lt.eq 0.8 - h + h\/b lt.eq 0.8\/b lt.eq 1)$) for $b lt.eq 1$. Also $T gt.eq b + 1 - a gt.eq 1$ in the #link(<ch-exterior>)[exterior proof].

We use $k'$ close to $\(1 + sigma\)k$, with $sigma$ a sufficiently small positive constant, so all the graphs in host units of $k'$ have mass above $4.2$ by a fixed amount and at most $4.21$. Fix $0 < delta < 0.05$. Take $w$ and the partition errors sufficiently small compared with $delta\,sigma$ and the margins in host mass. Use one partition for both colors, one choice of the tree decomposition and all nonrare representative edges with nonexceptional endpoints as in #link(<ch-pivot>)[§21]. Include the two orientations of each color by using a common rarity test, declaring a pair rare if either orientation is rare, and allowing for both losses. For example use types on ordered edges also recording the reversed data, so counts agree after reversal.

#strong[Lemma.] In every resulting truncated marked graph $G$, writing $n$ for its mass, independent sets $I$ satisfy #formula("1", $display(\|N_G\(I\)\|gt.eq n - 2 & \(\|I\|gt.eq 1\)\,\
\|N_G\(I\)\|gt.eq 1 +\|I\| & \(delta lt.eq\|I\|lt.eq 1\).)$)

#strong[Proof.] The first assertion follows by the same application of #link(<ch-exterior>)[the exterior proof] as in §23. It needed no minimum degree. If the second assertion fails, minimize #formula("2", $display(theta =\|N_G\(I\)\|-\|I\|< 1)$) over #strong[both colors], all the indicated marked graphs and their independent sets in the indicated mass range. The graphs are finite. Suppose a minimizer is red.

Set $Q = V\(G\)\\N_G\(I\)$. We have $\|Q\|+\|I\|= n - theta > n - 1$. Clean, choose the new blue edge and truncate as in #link(<ch-small-the-expansion-consequence>)[§23]. The current lower bound $delta$ on the original mass of $I$ suffices for this choice, since the losses can be taken arbitrarily small compared with it. Keep the notation $I\,Q$ for the cleaned and truncated sets, $i =\|I\|> 0$, $t = 1 - i$. Write $n'$ for the order in the new blue graph and put #formula("", $display(theta' = n' -\|Q\|- i .)$) We have $theta' lt.eq theta + 0.05$ since both graphs omit only an arbitrarily small mass of the original host and both sets lose arbitrarily little. We also retain $\|Q\|gt.eq 2.2 + t$ by taking the losses smaller than the initial margin in $n - 4.2$.

Carry out the matching step of §23. The required crossing when $h =\(3 -\|Q\|\)_(+) > 0$ again follows from the rectangle theorem. Write $R = Q\\I$, let $u$ be the charge on $R$, and use $x =\(t - u\)_(+)$. For $x > 0$ the only issue is whether every independent set $J subset.eq R$ in blue still satisfies #formula("3", $display(bar.v.double R\\J bar.v.double + bar.v.double N\(J\)bar.v.double gt.eq 3 x)$) in the residual graph off $I$, with its remaining capacities. Recall the matching uses positive fractions strictly below one at all vertices it meets. Thus independence in the residual graph implies independence in the new marked graph. Use the #strong[original] mass $j =\|J\|$ of this set in that graph.

If $j < delta$, the first term alone is at least $1.2 + 2 t - u - delta gt.eq 3 x$. If $j > 1$, use exactly the large-set proof in §23, which used only $j > 1$, not a lower bound on the remaining mass. In the remaining case apply (2) to the new graph and $J$. This gives #formula("", $display(bar.v.double R\\J bar.v.double & gt.eq n' - 2 i - theta' - j - u\,\
bar.v.double N\(J\)bar.v.double & gt.eq j + theta - i - h - u .)$) The sum is at least $1.2 + 3 t - 0.05 - h - 2 u gt.eq 3 x$, since $h lt.eq 0.8$. This proves (3). In particular some edge is available when $x > 0$, by taking $J = R$ if there were none. The price integration and completion of the placement use only (3). In the last assignments the slack for missing edges follows from $k\/k' < 1$ and the fixed lower bound on $i$. This gives a blue embedding and proves (1). $square.stroked.tiny$

== Ignoring tiny sets in the price argument
<ch-mixed-ignoring-tiny-sets-in-the-price-argument>
#strong[Lemma.] In a graph with (1) and $4.2 < n lt.eq 4.21$, use $b gt.eq 1$, $0 < a lt.eq 1$, first sets $D\,E$ and branch masses as in #link(<ch-expand>)[the allocation theorem]. Assume #formula("", $display(d =\|E\|gt.eq 2.2\,#h(2em)\|D\|gt.eq 2 + delta\,#h(2em) nu\(E\,V\\E\)gt.eq 3.2 - d .)$) Then the same conclusion holds without a minimum degree.

#strong[Proof.] Follow §7 with three changes.

First, for any nonnegative prices $g$ define $L_g = min_(i in D\,med i j in G)\(p g_i + q g_j\)$. This minimum exists because $D$ cannot be independent by (1) and $\|D\|> 2$. Similarly $E$ has an edge. Take $t$ the first price at which at least $delta$ of $D$ pays at most $t$. Then two units in $D$ pay at least $t$. If $L_g >\(p + q\)t$, the set of these cheap vertices $D inter { g lt.eq t }$ is independent. Its neighbors have mass at least one by (1). They pay at least $r > t$ with $p t + q r gt.eq L_g$. Indeed take the least neighbor price. For $q = 0$ the strict case is impossible. Thus #formula("4", $display(integral g gt.eq 2 t +\(r - t\)_(+) gt.eq L_g\,)$) setting $r = t$ in the non-strict case. Use (4) for $P = 0$ and to get $integral g gt.eq Delta$ after normalization in (3) of §7. A stronger conclusion holds for $g'$ obtained by discounting $g$ on at most one unit down to at least $\(1 - alpha\)g$. Namely #formula("5", $display(integral g' gt.eq\(2 - alpha\)t +\(1 - alpha\)\(r - t\)_(+) gt.eq L_g gt.eq Delta)$) in that normalization, since $alpha lt.eq a$ and $p lt.eq 1$.

Second, in the level argument (4) of §7, if the mass of $I_s$ is below $delta$, omit the crossing edges whose inside endpoint is in $I_s$. The others are still covered by outside vertices of price at least $s$ and inside vertices in $A_s$. Thus $F\(s\)+\|A_s\|gt.eq d - delta + 3.2 - d - delta > 3$. This includes the case of no required crossing when $d gt.eq 3.2$. All larger independent sets already have the necessary expansion.

Third, when $ell = 0$ we distinguish two cases. If $D inter { lambda lt.eq 1 }$ has mass at least $delta$, then either $Delta lt.eq 0$ or this set is independent and gives $q g gt.eq Delta$ on mass at least one. As in the cheap-vertex case of §7 this suffices, since no extra mass for (6) there is needed. Otherwise $F\(s\)gt.eq 2$ for $s < 1$, so discounts on at most one unit suffice. Apply (5).

When $ell > 0$, if at least $0.19$ of $D$ pays at most one, again use the cheap-vertex proof. When $Delta > 0$ those vertices are independent. Thus at least $1.19$ units have $q g gt.eq Delta$, enough for the disjoint choice in that proof. For $Delta lt.eq 0$ no neighbor term is needed.

Otherwise at least $1.81$ mass of $D$ pays at least one. Take exactly $1.8$ such mass as $D_0$, with $x =\|D_0 inter S\|$ in the notation of §7. Use $F\(s\)gt.eq 4 - x$ on $s < 1$. If $x lt.eq 1$, (4) suffices. Otherwise take $u = x - 1 lt.eq 0.8$ in the reduction. The comparison (8) of §7 applies with this $u$. The last calculation there is unchanged except that $x - alpha u gt.eq 1 gt.eq p$, so the comparison has nonnegative slope, possibly zero. All edge price inequalities used for $D_0 inter S$ hold by membership in $D$. This finishes the proof. $square.stroked.tiny$

== The tree theorem
<ch-mixed-the-tree-theorem>
#strong[Theorem.] On hosts of order $\(4.2 + e + o\(1\)\)k$, $0 < e lt.eq 0.01$, the assigned tree embeds monochromatically for sufficiently large $k$ if the $X$-first branches of #link(<ch-pivot>)[the bounded decomposition] contain at least $k$ vertices of $Y$. There is no restriction on the coloring. Equivalently, this treats the case $b gt.eq 1$ of that reduction. We specify the order of constants below. In particular the decomposition used in the criterion is fixed before choosing either color or the representative edge.

#strong[Proof.] Consider a putative avoiding sequence. Choose a small constant $eta > 0$, say $e\/8$. Call a vertex high in a color when its degree in that color is at least $\(2.2 + eta\)k$. If the vertices high in either color have negligible mass, delete them. Both minimum degrees now exceed $\(2 + e\/2\)k$, and #link(<ch-balanced>)[the two-degree theorem] applies. This also holds if their union has sufficiently small fixed mass in terms of $e$, by deleting a fixed small mass including them and keeping fixed order excess and degree margins.

Consequently one color, say red, has a positive mass of high vertices, bounded below in terms of $e$. There are in one color a positive density of ordered edges $x y$ with degrees at least #formula("6", $display(\(2.2 + eta\)k\,med\(2 + eta\)k)$) respectively. To see this, suppose both such counts were negligible. Some red-high vertex would have $\(2.2 + eta - o\(1\)\)k$ or more red neighbors of red degree below $\(2 + eta\)k$. These vertices are all blue-high. Their set has negligible blue edges by the supposition in blue, giving mean red degree above $\(2 + eta\)k$, a contradiction. The same argument gives a fixed density depending only on $e$, by taking a sequence with density tending to zero if needed.

Choose $sigma$ and then $delta$ sufficiently small for both bounds of (6) to retain margins exceeding $2 delta$ above $2.2$ and $2$, respectively, in units of $k'$. Take $w$ small in terms of these constants and the ensured edge density, then the partition tolerance sufficiently small and the branch and long-link parameters as in §21. Take the same tree decomposition for every representative. We use the padded branch lists with the original total masses $1\,2$, as in §23. The hypothesis gives $b gt.eq 1$ and $a > 0$.

Choose a nonrare edge from (6) with nonexceptional endpoints. Use $E$ at its higher required endpoint and $D$ at the other. In the corresponding marked graph we have (1) and the required set sizes. A matching of mass at least $3.2 - d$ goes across $E$ if $d < 3.2$. Otherwise a smaller cover leaves parts of masses at least $2 d - 3.2 gt.eq 1.2$ and $n - 3.2 > 1$, and a sum of at least $n - 3.2 + d > 3.2$. The rectangle theorem excludes this as in §23. Thus the preceding lemma gives a placement. Drop all dummy vertices, rescale and apply the local criterion to obtain the desired contradiction. $square.stroked.tiny$

The condition concerns the proportions after removing the hubs. It says nothing by itself about the case where most of $Y$ lies in branches attached to $X$ hubs. That remaining case includes the double stars.

#pagebreak(weak:true)
#small(tint:ocean)[10 #h(6pt) / #h(6pt) BALANCED]
#v(-3pt)
= Colorings with two lower degree bounds
<ch-balanced>
#strong[Theorem.] Given fixed $epsilon.alt\,zeta > 0$, for all large $k$ every coloring of $K_(floor.l\(4.2 + epsilon.alt\)k floor.r)$ with both minimum degrees at least $\(2 + zeta\)k$ contains, in some color, a copy of any given tree with parts $k\,2 k$. Here we assume $0 < epsilon.alt lt.eq 0.01$. The theorem is of interest for arbitrarily small fixed $zeta$.

== Connecting prescribed vertices
<ch-balanced-connecting-prescribed-vertices>
Use units of $k$ for set sizes and degrees. We may suppose that in either color any two distinct vertices have a positive constant mass of choices of a middle vertex for walks of length four, each with a positive constant mass of choices of both intermediate vertices. The constants may depend on $zeta$.

Here are the details for red. Otherwise pass to a sequence of avoiding colorings and pairs $x\,y$ with $A = N_R\(x\)\,B = N_R\(y\)$. For some $lambda = o\(1\)$, $lambda > 0$, the sets #formula("", $display(X = { z :\|N_R\(z\)inter A\|gt.eq lambda }\,#h(2em) Y = { z :\|N_R\(z\)inter B\|gt.eq lambda })$) have intersection of mass $o\(1\)$. Each has mass at least $2 + zeta - o\(1\)$, since all but $o\(1\)$ of $A$ send all but $o\(1\)$ of their red degrees to $X$, and similarly for $B\,Y$. In particular $\|A inter B\|= o\(1\)$, or some vertex of it would have almost all of its red neighbors in $X inter Y$. Every vertex lies in $X union Y$, since the complement of $A union B$ has mass below $0.22$. Thus each of $X\,Y$ has mass below $2.22$.

If $\|A inter X\|gt.eq 1 + zeta\/3$, use $A inter\(X\\Y\)$ and $Y$. There are $o\(k^2\)$ red pairs across, since $Y\\X$ has red degree below $lambda$ into $A$. Remove the $o\(k\)$ vertices with excessive cross red degree to get a nearly complete blue bipartite graph with enough room to embed the entire tree greedily.

Otherwise $\|A inter\(Y\\X\)\|> 1 + zeta\/2$. Choose a vertex there with all but $o\(1\)$ of its red neighbors in $X$. Its red degree into $A$ is below $lambda$, so $\|A inter X\|< 0.23$. Now use the good vertices of $A\\X$ sending at least $2 + zeta\/2$ of red degree into $X\\Y$, losing only $o\(1\)$ of them. Each vertex of $X\\Y$ has red degree below $lambda$ to $B$ and thus above one into those good vertices, since the mass outside $A union B$ is below $0.22$. These two minimum degrees give a greedy red embedding. This proves the assertion about short walks.

Consequently in the #link(<ch-highmin-a-decomposition-of-the-tree>)[tree decomposition] we may remove #strong[three consecutive] internal vertices on each long path with their off-path branches, choosing a disjoint triple of minimum cost among consecutive blocks of three. Enlarging $L$ makes the total cost as small a constant fraction of $k$ as desired. A random reserve of sufficiently small fixed density retains linearly many choices of middle vertices for each pair in each color. It also retains linearly many neighbors at every vertex and linearly many common neighbors for every pair having the stated constant fraction to begin with. This follows by exponential tails for $O\(k^2\)$ sets. After embedding the remaining trees, choose the middle vertex and then the intermediate vertices in the reserve, avoiding all used vertices. The off-path branches can then be regrown. Choose $L$ after fixing the reserve density and all walk thresholds. We can make the reserve cost below $w^3 s$ in each cell by choosing its density sufficiently small.

== A second price argument
<ch-balanced-a-second-price-argument>
In the notation of #link(<ch-prices>)[the allocation lemma] suppose instead that the total mass is $n_0 in\[4.2\,4.21\]$, the minimum degree and both first-set masses are at least two, $\|D union E\|gt.eq 3$, and the crossing matching at $D$ has mass at least $3 -\|D\|$. Keep the two overall part masses $1\,2$, with $p + q gt.eq 1.5$. Then either an allocation exists, or for one of the first sets $S = D\,E$ there is a vertex $z in S$ with #formula("1", $display(\|S union N\(z\)\|> 3.5 .)$) If $\|D union E\|gt.eq 3.3$, an allocation always exists.

#strong[Proof.] Use the same price separation. The definitions of $t\,h\,W\,N$ are unchanged. The positive support has mass at most $n_0 - 2$, so any set of mass three has maximum at least $g = 3 + N$, by the same integral. The full crossing gives $max\(U_D\,K_D\)gt.eq 3$ by the paired endpoint count.

If $K_D gt.eq 3$ and $U_E gt.eq 3$ the savings are sufficient by $q + u gt.eq 1$. Likewise $U_D gt.eq 3$ and $K_E gt.eq 3$ suffice. Suppose $U_E < 3$. Then $U_D gt.eq g$ by the union. If a vertex $z$ attaining $U_D$ has a neighbor paying at least three, the first family alone suffices. Otherwise $\|E union N\(z\)\|< 3$, so $\|E inter N\(z\)\|> 1$. Some vertex there pays at least $- N$ and $K_E gt.eq 3$. We may therefore assume that both $U_D\,U_E gt.eq 3$ and both $K_D\,K_E < 3$.

In fact $U_D\,U_E gt.eq g$. For example if $U_D gt.eq g$, use a maximizer $z$. All its neighbors pay less than three by $K_D < 3$. If $\|E union N\(z\)\|< 3$, then $K_E gt.eq 3$ as before. Otherwise the union estimate gives $U_E gt.eq g$. The other implication is symmetric.

Direct placement earns at least $3\(p + u\)$, so assume $p + u < 1$. For a vertex $z$ paying at least $g$, if $\|N\(z\)inter D\|gt.eq p > 0$, the first family earns at least $q g - N$ by starting in the intersection and paying loss at most $N\/p$ there. Add $u g$ for the second family. The same test holds for $E$ with $u$ in place of $p$. Thus if $\|D union E\|gt.eq 3.3$, then $\|N\(z\)inter\(D union E\)\|gt.eq 2 + 3.3 - 4.21 > p + u$, so a test works even if one of the loads vanishes. More precisely, if a first load is zero then that family is empty. Its test can be read as giving savings at least $- N$, also sufficient after adding the other direct bound.

Otherwise choose a set $S$ whose first load is less than $1\/2$ and take a maximizer $z in S$. If its test fails then $\|S inter N\(z\)\|< 1\/2$. This proves (1). $square.stroked.tiny$

== Choosing an edge
<ch-balanced-choosing-an-edge>
Choose $sigma > 0$ small compared with $epsilon.alt\,zeta$, then $w > 0$ sufficiently small compared with $sigma$, followed by $rho$ sufficiently small compared with $w$. Use one equitable partition with marked pairs for both colors separately. The same energy proof works by adding the two energies and doubling the step bound. A pair can carry both marks. Use the #link(<ch-rooted-a-root-with-many-choices>)[sampling result] with this possibly smaller $sigma$.

Use the #link(<ch-oneside-notation-and-a-partition>)[edge types] for each color separately. Take $w$ small enough that $w lt.double gamma$ and declare fewer than $w^4 k^2$ ordered edges rare. Exclude vertices with more than $w k$ outgoing rare pairs or more than $sqrt(rho) k$ incident edges outside their color\'s marked pairs. There are fewer than $2 w^3 k + 200 sqrt(rho) k$ such vertices. There is a nonrare good edge $x y$ with both endpoints remaining. Every edge selected below will have these properties except that for later edges we require only a union of mass at least $3 + sigma$ in place of (1) of §12.

Form $V'\,D\,E\,G$ for the edge as #link(<ch-highmin-a-representative-edge>)[in the degree-cap case]. Always exclude the exceptional vertices above, as well as the at most $2 w k$ vertices forming a rare outgoing pair from either $x$ or $y$. Membership in $D\,E$ is in the original neighborhood with the usual deletions and cutoffs. This time use in $G$ only the actual edges in the given color on its marked pairs. Its minimum degree and both first-set masses are still above two, since the losses are at most $100 w + 2 sqrt(rho)$. The total mass is at least $4.2$ and $\|D union E\|gt.eq 3$.

If the fractional allocation exists, use the same independent rounding of the three loads per cell as in §11. The cell labels of each placement use only marked pairs, which is all the rounding step needs. Use the #link(<ch-online-application-to-tree-placements>)[online slot assignment] and then the four-edge connections proved above. They embed the given tree and give a contradiction.

If the crossing is available and the price argument gives (1), the edge from the owner $x$ or $y$ to $z$ is an actual nonrare edge of the selected color, with both endpoints remaining. Its actual union exceeds $3.5$ in mass. Repeat for this edge. Now the union after all losses exceeds $3.3$, so there can be no further reselection.

Consequently a crossing fails in some color, say red. The #link(<ch-highmin-a-representative-edge>)[vertex cover argument] still gives two sets $A\,B$ with few red edges across. Here is the detail for the use of actual marked edges. Removing the cover leaves no red edges of marked pairs across the cut, so at most $50 rho k^2$ red edges remain. Removing ignored memberships in $N_R\(x\)$ and cleaning cross red degrees to at most $root(3, rho)$ gives sets of masses $a\,b$ satisfying #formula("", $display(a + b > 4.2 + e - 3 + d_R\(x\)- 200 w\,#h(2em) a > 1 + zeta\,#h(2em) b > 1.2 .)$) For the last two inequalities use $A subset N_R\(x\)$, $B subset V\\N_R\(x\)$ and $d_R\(x\)gt.eq 2 + zeta$.

Take a nonrare blue edge across them with endpoints remaining, say first vertex $z in A$. Its blue union has mass at least $a + b - 2 root(3, rho) > 3 + sigma$. Repeat the construction with blue, starting at $z$. Its crossing is certainly available. Indeed all but $O\(w\)$ of $B$ is in $D$, and the surviving part of $A$ outside $D$ has mass at least $a + b -\|D\|- O\(w\)$. Both masses exceed $3 -\|D\|$ by a fixed margin. The actual marked blue edges between these parts miss only $O\(rho k^2\)$ pairs in total. Hence a matching of the required size exists, by taking a maximal one and bounding the product of the two uncovered counts.

If the blue price test requires reselection, put the endpoint inherited from this blue edge first. It still belongs to $A$ or $B$. Exactly the same calculation, interchanging sides if necessary, gives the crossing for it with any second endpoint. Here both side masses exceed one by a fixed margin. The new union exceeds $3.3$ even after the losses, so the price argument finishes. $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[11 #h(6pt) / #h(6pt) HIGHMIN]
#v(-3pt)
= The case of a degree cap in one color
<ch-highmin>
#strong[Theorem.] For every $epsilon.alt > 0$ there exist $kappa > 0$ and $k_0$ with the following property. Color the edges of the complete graph on $floor.l\(4.2 + epsilon.alt\)k floor.r$ vertices red and blue, $k gt.eq k_0$. If every blue degree is at most $\(2 + kappa\)k$, then the #strong[red graph] contains every tree with parts of size $k\,2 k$.

This treats all trees in #link(<ch-proof-theorem>)[Question 5.2] in the case suggested by the known lower example. It does not assume the tree has a particular degree, diameter or number of leaves. It applies separately to each tree, with no requirement of disjointness between different trees.

== A decomposition of the tree
<ch-highmin-a-decomposition-of-the-tree>
Write $n =\(4.2 + e\)k$, where $e arrow.r epsilon.alt$. By taking an induced subgraph it suffices to consider $0 < epsilon.alt lt.eq 0.01$. Use the same $sigma\,delta\,kappa\,w\,rho$, units of mass and equitable partition with $m$ ordinary cells of size $s$ as in #link(<ch-oneside-notation-and-a-partition>)[the one-sided proof]. The red minimum degree is at least $2.2 + e - kappa - 1\/k$. In particular any two vertices have more than $0.19$ of common red neighbors.

Take a positive constant $tau$ sufficiently small in terms of $rho\,w$ and the upper bound on $m$. Choose a set $F$ of at most $3\/tau$ vertices of the tree such that every component of the complement has at most $tau k$ vertices. Indeed root the tree, process from the bottom and select a vertex whenever its remaining subtree has more than $tau k$ vertices, removing that subtree from consideration. All subtrees charged for a selection are disjoint.

In the minimal subtree spanning $F$, mark also every vertex of degree at least three. There are at most $2\|F\|_(upright("count"))$ marked vertices in total, including $F$. If $F$ is a singleton there are no paths to process. Otherwise consider the paths between successive marked vertices with unmarked interiors. There are at most $6\/tau$. Choose a fixed large integer $L$ with $18\/\(tau L\)< w^5$.

- Include in the hub set all marked vertices and all vertices on paths with at most $L$ internal vertices.
- On each other path delete one internal vertex and its off-path branches. Choose the vertex with the fewest vertices so deleted. It costs at most $3 k\/L$, by disjointness along the path.

The hub set induces a forest of bounded size. In what remains, every component off the hubs is attached to just one hub by one edge, and has at most $tau k$ vertices. Indeed a path between two hubs through such a component would have been included or cut. Each deleted vertex on a path has two surviving path neighbors. The total number of deletions, including off-path branches, is at most $w^5 k$.

Root each attached tree at its unique vertex seeing the hubs. Group by the part of that root. For the bookkeeping alone add singleton trees of the appropriate parts for every deleted vertex and hub. This restores totals $1\,2$ in mass. Put the group of larger total mass first, breaking ties arbitrarily. Write $p\,q\,u\,v$ for the four masses of #link(<ch-prices-allocation-lemma>)[the allocation lemma], with each vertex having mass $1\/k$. Thus $p + q gt.eq 1.5$. All first-group trees are attached to hubs in the same part, say $P$, and the other hubs form $Q$. Set $H = 0.2$ if $u gt.eq 0.2$, otherwise $H = 0$. These choices are fixed independently of the host vertices used below.

== A representative edge
<ch-highmin-a-representative-edge>
Use exactly the ordered red edge types from #link(<ch-oneside-notation-and-a-partition>)[the one-sided argument], with fewer than $min\(gamma delta\/1000\,delta^12\)k^2$ rare edges. For each ordered edge $x y$ of nonrare type we will prove the following implication under avoidance of our tree in red. When $H = 0.2$ impose the extra assumption $\|N_R\(x\)union N_R\(y\)\|gt.eq 3 + sigma$. When $H = 0$ impose none. There is a cut $A subset N_R\(x\)$, $B subset V\\\(N_R\(x\)union { x }\)$ such that #formula("1", $display(4.2 + e -\|A\|-\|B\|< 3 - d_R\(x\)- H + 10 delta\,#h(2em) e_R\(A\,B\)lt.eq delta^6 k^2\,)$) with all cross red degrees at most $delta^2$.

Delete first the vertices incident with more than $sqrt(rho)$ red degree outside the marked pairs. This costs at most $100 sqrt(rho)$ by the partition property. Delete the leftovers and $x\,y$, suppress memberships in $N_R\(x\)\,N_R\(y\)$ smaller than $w s$ in an original cell, and keep a fraction $1 - w$, rounded down, of each remaining membership class in each cell. These are the same four classes per cell as in #link(<ch-oneside-a-cut-from-a-representative-edge>)[the previous proof]. The retained vertices form $V'$, with truncated neighborhoods $D\,E$ respectively. The total mass lost in vertices and memberships is below $100 w$. For any positive membership count after truncation, the saving from the corresponding original count is at least $w^2 s$. Indeed the original count was at least $w s$ and we keep at most a $1 - w$ fraction. The analogous union bound holds when at least one count is positive. All cells retain at most $\(1 - w\)s$ vertices each.

On $V'$ use the complete joins of all marked pairs as a graph $G$. Each vertex has degree at least $2.2 + e - kappa - 1\/k - 100 w - sqrt(rho)$. Thus the total mass $n_0 =\|V'\|$ exceeds $4.2$ and the minimum degree and both neighborhood masses are at least $\(n_0 + 0.2\)\/2$. When $H = 0.2$ the union mass is still at least three.

If a crossing matching from $D$ to $V'\\D$ has mass at least $3 -\|D\|- H$, the allocation lemma applies. Otherwise a vertex cover by König\'s theorem has mass less than this bound. Remove it. Delete vertices whose membership in $N_R\(x\)$ was suppressed, leaving two sets as in (1). No marked pair crosses between them. The bound of $50 rho k^2$ on the discarded red edges permits cleaning to maximum cross red degree $delta^2$ at cost at most $100 rho\/delta^2$. Including the initial deletions and the difference between $d_R\(x\)$ and $\|D\|$, this proves (1).

It therefore remains to turn the fractional allocation into a red embedding.

== Rounding locations
<ch-highmin-rounding-locations>
Call the at most $4 m$ nonempty membership classes in the cells atoms. Project the placements to these atoms. Only the part sizes, the group and the root matter for the load vector of an attached tree. Use the same three positions $i\,j\,l$ as in the allocation lemma, where $i$ is the root position, $j$ is for the opposite side and $l$ for the remaining vertices. We may specify unused positions by choosing any neighbors. Consecutive positions lie on marked pairs.

Call trees of at most $B_0 = floor.l rho^(- 1\/4) floor.r$ vertices short for this calculation. They have at most $2\(B_0 + 1\)^2$ types according to group and the two part sizes. Discard the bookkeeping singletons first. Among short trees compress the fractional plan, preserving the counts of each type and the total expected load on each atom. This leaves at most $4 m + 2\(B_0 + 1\)^2 lt.eq 10 m$ positive entries, each specifying a type and an ordered triple of atoms. Indeed eliminate linear dependences among the columns as in the #link(<ch-oneside-filling-cells-and-retaining-access-to-the-root-neighborhoods>)[one-sided argument]. All trees of a type may use the resulting common probability distribution obtained by dividing by the type count.

Choose a placement independently for each tree. In each cell record the total vertex count and both counts of roots by group. There is a choice with all $3 m$ counts at most their expectations plus $w^3 s$. Each count has variance at most $3 tau k^2$ since every tree contributes at most $tau k$ and their total size is at most $3 k$. Choose $tau$ so that $9 m tau k^2\/\(w^6 s^2\)< 1$, possible because $s\/k$ has a positive lower bound. Apply Chebyshev and a union bound.

In the original host, every first-group root needs adjacency to a hub in $P$, every second-group root to a hub in $Q$. Use the #link(<ch-transfer-the-slot-assignment>)[slot lemma] with the nonrare type as relation and these roots as slots in their chosen cells. Indeed the expected counts respect the truncated neighborhoods and union by the atom capacities. A positive realized count requires a positive expected one. The saving $w^2 s$, less rounding losses at most $2 w^3 s$ and type variation $w^3 s$, gives the margins in that lemma with $h = w^2\/2$.

First choose a reserve in the whole host with at most $2 w^3 s$ vertices in each cell, at most $10 w^3 k$ in total, and at least $0.15 w^3 k$ common red neighbors there for every pair of host vertices. Use independent sampling of probability $w^3$ and exponential tails. The slots can avoid the reserve, and the bounded set of hubs consumes only a negligible part. This gives the hub forest and the prescribed roots adjacent to their owners.

In each cell set aside as an available pool all vertices outside the reserve, hubs and root assignments. After even the full assigned nonroot load there is room for $w s\/2$ unused vertices in the pool. This follows from the total load bound $\(1 - w\)s + w^3 s$ and the reserve size. We may replace a root by a vertex in the reserve, keeping its previous vertex unused. We do this for all trees with more than $B_0$ vertices, and occasionally for a short tree.

== Realizing each tree
<ch-highmin-realizing-each-tree>
Process the trees in any order. A single vertex needs no further work. Otherwise let $I\,J\,K$ be the cells of its three positions. We have marked pairs $I J\,J K$, possibly $I = K$. In the two remaining pools of $J\,K$, peel vertices of current red degree below $rho^2 s$ to the other pool until none remains. Call the survivors eligible. Each side loses fewer than $rho s$ vertices. Indeed at the first time at least $rho s$ vertices of a side have been removed, those vertices have red density below $rho^2 s\/\(w s\/3\)< rho\/2$ to the surviving opposite side, contradicting the marked pair property. The surviving sets are maximal and unique, since no vertex in any subpair meeting the degree threshold can be peeled. They thus shrink monotonically as the pools shrink. Each has size at least $w s\/3$.

We need a root adjacent in red to at least $tau k$ eligible vertices in $J$. For short trees, keep the assigned root if it passes this test. For each fixed triple of cells, there are at most $rho s$ failed assigned roots at any stage. To see this, use the current eligible set, which can only shrink since its degree threshold is fixed. Every previous failure still has fewer than $tau k$ neighbors there. If there were $rho s$ or more, lower regularity would give some vertex with at least $rho w s\/6 > tau k$ such neighbors. The compression step bounds all these failures by $10 m rho s$.

Thus the total number of replacements at any time, including those for all larger trees, is at most $10 m rho s + 3 k\/B_0 < 0.01 w^3 k$. To make a replacement, take the red neighbors of the hub in the unused reserve. Each eligible vertex in $J$ has at least $0.13 w^3 k$ neighbors there by the reserve property. The entire reserve has at most $10 w^3 k$ vertices. Hence some available choice for the root has more than $w s\/300$ eligible neighbors, sufficient when $tau$ is small.

Embed the children of the root into those eligible neighbors. Place all remaining vertices in rooted order, alternating between $J$ and $K$. The eligible sets at the start of this tree have cross minimum degree at least $rho^2 s > tau k$, so they suffice even for its last vertex.

Finally regrow each deleted group. Its first vertex needs two prescribed neighbors. Place it in their common red neighborhood in the unused reserve. Then embed the off-path branches greedily there, each new vertex needing just its parent. The bound $w^5 k$ and the bound on replacements leave enough choices throughout. This completes the red embedding and proves the cut implication.

== The contradiction
<ch-highmin-the-contradiction>
By the sampling argument there are at least $gamma k^2$ good ordered edges in one color. The first degree requirement $2 + sigma$ is impossible in blue, so these edges are red. Delete vertices with at least $delta k\/4$ outgoing rare edges. This costs at most $4 delta^11 k$ vertices and at most $gamma k\/250$, so some good nonrare edge remains. Take its cut from (1) and restrict to the surviving vertices.

Now apply #link(<ch-oneside-returning-to-the-two-cuts>)[the last step of the one-sided proof] with this $H$. The blue degree bound there already holds with a weak inequality, which fits the same estimates since $kappa < e\/100$ for large $k$. In the first alternative for an additional cut at $x$, the union hypothesis holds for the nonrare edge used. In the second alternative $H < 0.2$, so $H = 0$ and no union hypothesis is needed. The deficit in (1) gives all the required bounds after restricting to the surviving host. The two incompatible inequalities give the contradiction. $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[12 #h(6pt) / #h(6pt) ONESIDE]
#v(-3pt)
= Few nonleaves on just one side
<ch-oneside>
#strong[Theorem.] For every $epsilon.alt > 0$ there are $eta > 0$ and $k_0$ such that if a tree with parts $k\,2 k$, $k gt.eq k_0$, has at most $eta k$ nonleaves in the smaller part, then #formula("", $display(R\(T\,T\)lt.eq\(21\/5 + epsilon.alt\)k .)$) There is no restriction on the larger part. Its number of nonleaves can be as large as $k - 1$. The constant is sharp by #link(<ch-proof-theorem>)[the double star in §1]. This includes the #link(<ch-rooted>)[high-degree theorem], since a root of degree $2 k - ell$ leaves at most $1 + ell$ nonleaves in its part. It also allows every degree to be much smaller than $2 k$.

The proof makes a representative ordered edge do the work of a whole forest of hubs. It uses the #link(<ch-transfer-the-slot-assignment>)[slot assignment lemma] and the last two sections of #link(<ch-rooted-aligning-the-cuts>)[the high-degree proof].

== Notation and a partition
<ch-oneside-notation-and-a-partition>
If false, we may take an avoiding sequence with $k arrow.r oo$ and $o\(k\)$ nonleaves in the smaller part, at orders $n =\(4.2 + e\)k$ with $e arrow.r epsilon.alt$, $0 < epsilon.alt lt.eq 0.01$. Use units of $k$ for masses and degrees, except for integer demands, slot counts and cell sizes. Put #formula("", $display(sigma = epsilon.alt\/100\,#h(2em) delta = epsilon.alt\/10^5\,#h(2em) kappa = sigma\/10\,#h(2em) w = delta^9 .)$) By the #link(<ch-rooted-a-root-with-many-choices>)[sampling argument] there are at least $gamma k^2$ red ordered edges $x y$ such that #formula("1", $display(d_R\(x\)gt.eq 2 + sigma\,quad d_R\(y\)gt.eq 1 + sigma\,quad\|N_R\(x\)union N_R\(y\)\|gt.eq 3 + sigma\,)$) for fixed $gamma > 0$, interchanging colors if necessary. Call such ordered edges good.

Choose $0 < rho lt.double w^12$. Partition all but at most $rho k$ vertices into $m$ cells of equal size $s$, where $m$ is bounded in terms of $rho$ alone and $s lt.eq rho k$. Mark some unordered pairs of distinct cells so that

- at most $50 rho k^2$ red edges do not lie in marked pairs,
- in each marked pair, subsets of sizes at least $rho s$ have red density at least $rho\/2$.

For completeness the #link(<ch-rooted-packing-the-branches>)[energy argument] works with equal cell sizes. Start with cells of size $floor.l rho k\/5 floor.r$ and fewer than $rho k\/4$ leftovers. Include all leftovers as singletons in the energy. Test only pairs of ordinary cells. Whenever such pairs of density at least $rho$ failing the subset test have total area above $rho k^2$, split at the witnesses, increasing the weighted mean square by at least $rho^5\/100$. There are at most $L = ceil.l 100\/rho^5 ceil.r$ steps. At each step with $a$ old ordinary cells (not counting leftover singletons), slice their at most $a 2^a$ pieces into equal cells of size $floor.l rho k\/\(4 L a 2^a\)floor.r$, treating remainders as new singletons. This is still a refinement and loses at most $rho k\/\(4 L\)$ at that step. All cell counts stay bounded. Mark the passing pairs of density at least $rho$. Discarded edges are covered by the leftovers, diagonal blocks, low densities and failing pairs. Their total is within the stated allowance.

Call the nonleaves on the smaller side $P$. Each larger-side vertex has at least one neighbor in $P$ and some number $h_i$ of smaller-side leaf neighbors, with $sum h_i = k -\|P\|_(upright("count"))$. At most $\|P\|_(upright("count")) - 1$ of them have two or more neighbors in $P$, by acyclicity. Choose a fixed $tau > 0$ so small that $tau k < rho^3 s$ and $10 m^2 tau < delta^2$, using the upper bound on $m$. Put into $Q$ all larger-side vertices with at least two neighbors in $P$ or with $h_i > tau k$. Then $\|Q\|_(upright("count")) = o\(k\)$. Write $H = sum_(i in Q) h_i\/k$. The subgraph on $P\,Q$ is a forest. Of the remaining vertices on the larger side, call those with $h_i > 0$ small parents, and the others bare leaves. Each of these vertices is attached to exactly one vertex of $P$.

Give every red ordered edge $x y$ a type by recording the three fractions in every cell occupied by $N_R\(x\)\,N_R\(y\)$ and their union, respectively, rounded down to multiples of $w^3$. The number of types is bounded. Declare a type rare if it occurs on fewer than $xi k^2$ ordered edges, with $xi > 0$ so small that in total fewer than $min\(gamma delta\/1000\,delta^12\)k^2$ edges are rare.

== A cut from a representative edge
<ch-oneside-a-cut-from-a-representative-edge>
Suppose a red ordered edge $x y$ has a nonrare type and $d = d_R\(x\)gt.eq 2 + sigma$. We show that there are disjoint $A subset N_R\(x\)\,B subset V\\\(N_R\(x\)union { x }\)$ with #formula("2", $display(4.2 + e -\|A\|-\|B\|< 3 - d - h + 10 delta\,#h(2em) e_R\(A\,B\)lt.eq delta^6 k^2\,)$) and maximum red cross degree at most $delta^2$, in either of the following cases.

+ If $x y$ is good take $h = H$.
+ If $\|N_R\(y\)\\N_R\(x\)\|> H + delta$ take $h = 0$.

The sets describe this particular $x$. A successful embedding may use other vertices of the same type.

Delete the leftovers and $x\,y$. Within each cell ignore membership in $N_R\(x\)$ or $N_R\(y\)$ if the corresponding original cell count is less than $w s$. Independently for each of the four resulting membership classes in each cell keep a fraction $1 - w$ of the vertices, rounding down. Call the remaining host $V'$ and its two truncated neighborhoods $D\,T'$, respectively. Set $X = V'\\D$. Fewer than $20 w$ units of vertices or memberships have been lost in total. In particular every positive retained neighborhood count in a cell is at least $w s\/2$ and is smaller by at least $w^2 s$ than the corresponding original count. For the union the same saving holds whenever either count is positive. There are at most $\(1 - w\)s$ available vertices per cell.

Form the graph $G$ on $V'$ using the complete join on every marked pair but keeping only edges incident with $D$. Add $H k$ dummies, each with neighborhood $T'$. Suppose there is a matching of at most $k + 1$ edges covering every dummy and at least $\(3 -\|D\|+ 5 delta\)k$ vertices of $X$.

Double and augment as in #link(<ch-rooted-from-a-crossing-matching-to-a-tree>)[the matching argument]. If the size target $ceil.l 2\(1 + delta\)k ceil.r$ fails, that argument gives a zero-weight set in $D$ of mass greater than $1 + 2 delta$ with no marked pairs to a set of original vertices of mass greater than $3.1$ containing it. More precisely there is no marked pair with a vertex of the first set and another of the second. The $50 rho k^2$ discarded edges are within the cleaning allowance. Take $\(1 + delta\)k$ vertices of the first set and the rest of the second set, then clean as there. This embeds the whole tree in blue.

If the target is reached, project the doubled matching with weight $1\/2$ to get a fractional matching of size $1 + delta + O\(1\/k\)$ with all dummies saturated and at least $3 -\|D\|+ 5 delta$ of $X$ covered. We next show how to embed the tree in red in this case.

=== Filling cells and retaining access to the root neighborhoods
<ch-oneside-filling-cells-and-retaining-access-to-the-root-neighborhoods>
Count vertices for this step. Group the dummy loads by cell and by membership in $D$ or $X$. Round each of these totals to an integer between floor and ceiling, preserving their sum. All dummies have the same neighborhood so the resulting assignments fit in $T'$.

For the nondummy edges orient each from its end in $D$ (choose either when both qualify). Sum their loads by ordered cell pair and by membership of the target in $D$ or $X$. Preserving all outgoing totals and all incoming totals of either kind in each cell, reduce to at most $3 m$ positive entries. Indeed if more survive the corresponding columns in these $3 m$ linear constraints are dependent. Move in a null direction to the first zero and repeat. The cell and membership totals suffice since each allowed join is complete in $G$. Trim at most one incident unit per cell and membership to account for the rounded dummy loads. Delete outgoing loads at any cell with more than $1\/sqrt(rho)$ surviving entries. There are at most $3 m sqrt(rho)$ such cells, costing at most $3 m s sqrt(rho)$ units.

Fit the small parents into these remaining capacities. Use entries targeting $X$ first. Charge each parent $h_i$ slots at the source and $h_i$ at the target. Pass to the next entry if the demand does not fit, wasting at most $3 m tau k$ in all. The small demands total $\(1 - H\)k - o\(k\)$. The initial nondummy capacity was $\(1 - H + delta\)k + O\(1\)$, so even after trimming all demands fit. Unused capacity in the original totals is at most $delta k + o\(k\)$. Consequently at least $\(3 -\|D\|\)k$ of the smaller-side leaves, including rounded dummy leaves, are assigned to $X$ if $\|D\|< 3$. The source slots of a small parent cost just one actual vertex of $D$. Thus there is room in $D$ for all $2 k -\|Q\|_(upright("count"))$ larger-side vertices still required, including bare leaves.

We now have three counts in each cell.

- $b_i$ counts small parents and bare leaves, using $D$.
- $a_i$ counts the children of $Q$, using $T'$.
- $f_i$ counts the leaves of small parents.

They use disjoint slots, with sum at most $\(1 - w\)s$. Indeed the first two kinds were charged to their respective membership classes and the last to the target classes. A small parent\'s unused source slots can be recycled for bare leaves.

Pass to the actual host. Take as relation all edges of the nonrare type. Rounding the type loses at most $w^3 s$ per count, hence the first two counts meet the #link(<ch-transfer-the-slot-assignment>)[slot inequalities] with $h = w^2\/2$. Independently reserve vertices in each cell with probability $w^3$. By exponential tails we can have size at most $2 w^3 s$ per reserve and intersection at least $w^4 s\/2$ with every neighborhood in that cell of size at least $\(w - w^3\)s$. There are only $O\(k m\)$ tests. Embed the forest and fill the first two kinds by the lemma with these reserves. Each larger-side slot has its owner in $P$ and each child of $Q$ its owner in $Q$.

In each cell there are now at least $f_i + w s\/2$ vertices outside these assignments and the reserve. Fix this as the pool for the leaves of small parents. Process these parents in any order. If its assigned vertex has fewer than $h_i$ red neighbors in the remaining target pool, replace that vertex by a fresh one in the source reserve adjacent in red to its owner and with enough red neighbors in the target pool. Never put the old vertex back into circulation.

For each ordered pair of cells there can be at most $rho s$ replacements. Indeed all failed vertices have fewer than $tau k$ red neighbors in the final remaining pool there, of size at least $w s\/2$. The marked-pair condition would otherwise give a vertex with at least $rho w s\/4 > tau k$ neighbors. This argument applies to every initial segment. Thus at most $sqrt(rho) thin s$ replacements use one source cell. Each owner has at least $w^4 s\/2$ reserve neighbors at the start by its type and the cutoff on membership. The forest uses only $o\(k\)$ vertices and at most $rho s$ candidates would fail the current target test. A replacement is always available. Giving each parent its leaves now completes the red tree.

=== Producing the cut
<ch-oneside-producing-the-cut>
The matching assumed above is therefore impossible. In the first case of (2), if $3 -\|D\|- H + 5 delta$ is positive and $G$ has a crossing matching between $D\,X$ of at least this size, keep just enough of it and put all dummies in $X$, using $\|T' inter X\|gt.eq 3 -\|D\|+ sigma - 40 w$. If the target is nonpositive, satisfy the required exterior count with dummies first and put the rest anywhere in $T'$, which has mass greater than one. In the second case of (2), use a crossing matching of size at least $3 -\|D\|+ 5 delta$ if one exists. Put all dummies in $T' inter X$ first, possible since this has mass greater than $H + delta - 40 w$. Erase affected matching edges and retain enough remaining ones to reach the exterior target. A nonpositive target needs no crossing edges in this case. Each construction takes at most $max\(H\,3 -\|D\|+ 5 delta\)k + 1 lt.eq k + 1$ edges.

Thus a crossing vertex cover costs less than $3 -\|D\|- h + 5 delta$. Remove it, and from $X$ remove vertices whose original membership in $N_R\(x\)$ was ignored. There are no marked pairs across the remaining cut. Clean both sides by removing vertices of cross red degree above $delta^2$, at a cost of at most $100 rho\/delta^2$. The initial deletions and the discrepancy between $\|D\|$ and $d$ are within $40 w$. This gives (2).

== Excluding high blue degree
<ch-oneside-excluding-high-blue-degree>
Choose a good nonrare red edge. Its cut from (2), with side masses $a\,b$, satisfies #formula("", $display(a > 1 + sigma + H\,#h(2em) b > 1.2 + H\,#h(2em) a + b > 3.2 + sigma + H .)$) Indeed $a > 2 d - 3 + H - 10 delta$ and $b > 1.2 + e + H - 10 delta$. We claim that fewer than $min\(delta^9\,gamma\/1000\)k$ vertices have blue degree at least $2 + kappa$.

Otherwise take a linear-sized set $U$ of such vertices on which the blue degree and blue neighbor masses in $A\,B$ each vary by at most $delta$. Write the minima as $d'\,q_1\,q_2$. Put #formula("", $display(e_1 = b - q_2 - delta\,#h(2em) e_2 = a - q_1 - delta\,#h(2em) L = max\(0\,3 - d' + kappa\/2\).)$) Thus $e_i$ is a lower estimate for the exterior mass in the side #strong[opposite] side $i$. The mass outside the two sides is less than $1 - sigma - H + 10 delta$ by (2), so $q_1 + q_2 > 1 + sigma + H + kappa - 12 delta > 1 + sigma + H$. Here $q_1 + q_2 lt.eq d'$ by taking a vertex realizing $d'$. If $L > 0$, then #formula("", $display(min\(q_1\,e_1\)+ min\(q_2\,e_2\)gt.eq min\(q_1 + q_2\,a\,b\,a + b - q_1 - q_2\)- 2 delta > L + sigma\/2 + H .)$) Some side $i$ has $q_i > 0.02$ and $e_i > min\(H\,L\)+ 0.05$. Indeed the larger $e_i$ is at least $\(a + b - d'\)\/2 - delta >\(L + H + 0.19\)\/2$. If that side has $q_i lt.eq 0.02$, the other side satisfies both inequalities since the first side has mass above $1 + sigma + H$ and $L lt.eq 1$. Use this side $i$ for all of $Q$ and plan $H_i = min\(H\,L\)$ exterior children opposite those parents, with $H_(3 - i) = 0$. For $L = 0$ put $Q$ on any side with $q_i > 0.02$ and plan no exterior children.

Allocate small parents to sides. The budget on side $i$ is $\(q_i - 20 delta\)_(+)$, charging the entire demand of each parent. First cover the remaining exterior requirement $L - H_1 - H_2$, if positive, within the two budgets #formula("", $display(min {\(q_i - 20 delta\)_(+)\,\(e_i - H_i - 20 delta\)_(+) } .)$) Their sum exceeds this requirement by at least $sigma\/3$ by the minimum estimate. Passing to another side or stopping mid-demand costs at most $2 tau$. If the available small demands run out first, the unmet amount is $o\(1\)$ at most, since all demands total $1 - o\(1\)$. Then place remaining small demands in the first budgets, which sum to more than one with fixed room. Whenever a child is assigned, its side is opposite its parent\'s side.

Let $l_(3 - i)$ be the actual total mass of children assigned opposite side $i$. The exterior plan gives #formula("3", $display(l_(3 - i) lt.eq\(e_i\)_(+) + 1 - L + o\(1\)lt.eq e_i + d' - 2 - kappa\/2 + delta + o\(1\).)$) This also holds when $L = 0$. We have only used totals here. Different vertices in $U$ may have different neighborhoods.

Embed $P\,Q$ in blue, with $P$ in $U$ and $Q$ in its assigned side. The graph from one copy of $U$ to another copy of that side has quadratically many edges by the $q_i$ bound. Peeling and greedily embedding the forest as in #link(<ch-rooted-packing-the-branches>)[the rooted proof] works even when the two sets overlap.

Use Hall\'s theorem for three kinds of slots outside the forest.

- Each small parent requires a blue neighbor of its owner in $P$ on the assigned side.
- Each bare leaf requires any blue neighbor of its owner in $P$.
- Each child of small parents or $Q$ requires an unrestricted slot on the assigned side. Add $ceil.l 3 delta k ceil.r$ such spare slots on #strong[each] side.

Without bare slots check each side separately. The small parents fit in one owner\'s blue neighborhood there, since their number is at most their total demand. If unrestricted slots are included, on either side the total is at most $1 + 3 delta + o\(1\)$, because each parent and its children occupy at most its demand on either side, apart from the already embedded $Q$. With a bare slot and no unrestricted slots the blue degree suffices. With unrestricted slots on both sides, $a + b > 3.2$ suffices. Finally if a bare slot occurs with unrestricted slots just on side $3 - i$, the available mass is at least $d' + e_i - o\(1\)$ and the required mass at most $2 + l_(3 - i) + 3 delta + o\(1\)$. Apply (3). All losses to the forest are $o\(1\)$.

Use the unrestricted slots on each side for the assigned children in any greedy order. A parent misses at most $delta^2$ of the opposite side in blue, well within the spare capacity. This completes a blue copy, proving the claim.

== Returning to the two cuts
<ch-oneside-returning-to-the-two-cuts>
Delete all vertices with blue degree at least $2 + kappa$ and those with at least $delta k\/4$ outgoing rare edges. This costs at most $\(delta^9 + 4 delta^11\)k$ vertices, also at most $gamma k\/200$ by the choices above. Thus a good nonrare edge remains. Apply (2) for it in the original host and intersect its cut with the remaining vertices. On the remaining host $V_0$ write $\|V_0\|= 4.2 + e_0$. We have #formula("", $display(d_B\(x\)< 2 + kappa\,#h(2em) d_R\(x\)> 2.2 + e_0 - kappa - 1\/k .)$) The new cut satisfies $a + b > 3.4 + H + 1.9 e_0$ by (2).

We specify the margins to apply #link(<ch-rooted-aligning-the-cuts>)[the alignment proof]. Maximize the same penalized sum on $V_0$. Then $a + b > 3.4 + H + 1.8 e_0$. The preliminary upper bound on each side is $2 + kappa + 17 delta^2$ and deletion improves it to $2 + kappa + delta^2$. In particular both sides exceed $1.4 + H + e_0$ and the remaining mass is below $0.8 - H - 0.8 e_0$. For $x$ in the remainder with red mass above $delta$ to both sides, the two alternatives of that proof still apply.

- For $max\(a_x\,b_x\)gt.eq 0.8 - e_0\/2$ the red union estimate is at least $3 + e_0\/2 - kappa - delta^2 - 1\/k > 3 + sigma$.
- Otherwise $r > 0.6\,H < 0.2$ and red neighbors in $A$ have exterior degree at least $2.2 + e_0 - kappa - 2\/k - r - a_x - delta^2 > 0.6$.

In each case more than $delta k$ possible partners give at least one nonrare edge. Use (2) for it in the full host and restrict to $V_0$. The deficit satisfies #formula("", $display(c_x < 3 - d_R\(x\)+ 10 delta < 0.8 - 0.9 e_0 .)$) Both sides are nonempty as before. Their lower bounds $1.4 + e_0$ follow from the upper bounds $2 + kappa + delta^2$. A side meeting both $A$ and $B$ would force the opposite side to have mass at most $4 - a - b + r + 2 kappa + 4 delta^2 < 1.4$. Thus the cuts align. The assignment to $J_A\,J_B$ uses only $a_x + b_x > 1.4$ and these margins.

Finally the first bound on $T$ uses $10 delta < e_0\/2$. The second still uses $c_x < 0.8 - 0.9 e_0$ and the penalty increase at most $delta^4$. For directly assigned vertices use $alpha < 0.8 + kappa + delta^2 - 1.3 e_0 < 0.8$. The lower bound on the red degree into $J_A$ from $B$ loses at most $kappa + 1\/k + delta^2 < e_0\/2$, so still exceeds $alpha$. This gives precisely #link(<ch-rooted-the-two-incompatible-inequalities>)[the incompatible inequalities (6)] with $e_0$ in place of $e$. Their contradiction proves the theorem. $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[13 #h(6pt) / #h(6pt) RECTANGLE]
#v(-3pt)
= A large nearly monochromatic rectangle
<ch-rectangle>
Work along a sequence of avoiding colorings with $k arrow.r oo$ and total mass $4.2 + e$ in the limit, $e > 0$. The tree has parts $X\,Y$ of masses $1\,2$. As usual, a unit of mass represents $k$ vertices. Suppose there are disjoint sets $A\,B$ of limiting masses $a\,b > 1$ with #formula("", $display(a + b > 3.2 + e\,#h(2em) e_R\(A\,B\)= o\(k^2\).)$) We call this a blue rectangle. Throughout this proof numbers denoting masses or degrees in inequalities are limiting values, passing to subsequences as necessary. Remove $o\(k\)$ vertices so that all cross red degrees are $o\(k\)$. Put $J = V\\\(A union B\)$. A side of mass greater than two would give an immediate greedy blue embedding. Write #formula("", $display(a = 2 - q\,#h(2em) b = 2 - p\,#h(2em) r =\|J\|= 0.2 + e + p + q < 1\,#h(2em) p\,q gt.eq 0 .)$)

#strong[Rectangle theorem.] Such an avoiding sequence does not exist. Equivalently, for any fixed positive margins in the three strict size bounds, sufficiently small cross error and sufficiently large $k$ force a monochromatic copy of every tree with these two part sizes.

The proof uses no degree information on the color of the rectangle at the outset. It uses #link(<ch-highmin>)[the degree-cap theorem] once, to obtain many vertices of high blue degree somewhere. All strict bounds obtained in the limit stay true with a fixed margin on a tail of the sequence. For non-strict lower bounds on available sets we specify below why we only need smaller amounts.

== Hubs and reconnection
<ch-rectangle-hubs-and-reconnection>
Use #link(<ch-highmin-a-decomposition-of-the-tree>)[the tree decomposition] with $tau = k^(- 1\/9)$ and $L = floor.l k^(1\/3) floor.r$. On a long path cut a block of eight consecutive internal vertices and their off-path branches of smallest total cost among disjoint such blocks, leaving at least two internal path vertices at each end. The total cost is $O\(k\/\(tau L\)\)= o\(k\)$. There are $O\(L\/tau\)= o\(k\)$ hubs. In particular the number of extra vertices becoming leaves due to the cuts is $o\(k\)$. We can also include in the initial marked set all parents of more than $tau k$ leaves, retaining these bounds.

The trees left off the hubs, called branches, have size at most $tau k$. Each has just one edge to a hub. Its first vertex is the endpoint of that edge off the hubs. It is $X$-first or $Y$-first according to the part of that vertex. The two families have total masses adding to three. Write $H$ for the limiting mass of singleton $Y$-first branches. Equivalently one can count the original leaves of $Y$ whose parents are hubs. This choice is independent of the host. There are at least $k + 1$ leaves of $Y$ altogether, since the sum of degrees on $Y$ is $3 k - 1$.

A fraction of any specified collection of branches may be taken proportionally in each of a bounded list of totals, up to $o\(k\)$ vertices. Select branches independently with that probability. Each variance is at most $3 tau k^2$, so the assertion follows from Chebyshev\'s inequality. We also use this observation to select a prescribed mass of branches in a collection.

We use the following elementary conventions to realize the limiting assignments.

- For any two sets of positive limiting mass with a positive density of edges in the desired color, place the hub forest with one part in each set. In the bipartite graph on copies of the sets, peel vertices of degree below a sufficiently small positive constant times $k$. Edges remain, and a greedy forest embedding avoiding repeats is possible.
- A join called nearly complete below misses $o\(k\)$ neighbors at each vertex on both sides. For a bounded list of joins with just $o\(k^2\)$ total exceptions, first clean them at cost $o\(k\)$ vertices. This convention includes a join between overlapping sets, in particular a clique.
- The red assignments from covers will have a nearly complete red clique $K$ of positive mass. From every used vertex one can go to $K$ in at most three steps with a fixed positive mass of choices at every step, along the routes specified below. A random reserve of sufficiently small fixed density preserves a linear number of choices in every required neighborhood and in $K$, by exponential tails. The same holds for finitely many additional intersection tests per pair of vertices. Exclude this reserve from the assignments. To replace a cut block, route each endpoint into $K$ in the unused reserve, then fill the rest of a path of length nine in $K$, with at least three edges available between the two arrivals. Grow the off-path branches greedily in the reserve, using the same positive-degree sets. No such procedure uses more than $o\(k\)$ reserved vertices in total.
- To prescribe a linear number of vertices in each of a bounded list of sets with strict Hall inequalities, first allocate disjoint pools, allowing a fixed positive extra mass in each used pool. An embedding in rooted order through nearly complete joins is then greedy. These strict inequalities absorb the cost of the reserve and all negligible errors.

== Matching leaves outside a side
<ch-rectangle-matching-leaves-outside-a-side>
For a sequence of sets $C$ and an outside-neighborhood condition, use its upper degree after negligible exceptions. Explicitly, after a subsequence, there is a number $alpha_C$ such that for every fixed $xi > 0$ all but $o\(k\)$ vertices of $C$ have degree at most $alpha_C + xi$, while a positive fraction have degree at least $alpha_C - xi$. This follows by taking limits of the proportions above each rational threshold and using their supremum over thresholds with positive limiting proportion. For $A$ count blue degree #strong[outside $B$], and for $B$ count outside $A$.

We claim that each of the following implications holds.

+ If $alpha_A > p$, then $H lt.eq p$.
+ Provided $H < 1$, the condition #formula("1", $display(p < 1 - H + alpha_A)$) yields a cover on $A$ as defined below. So does $p < 1 - H$ without any requirement on $alpha_A$.

By symmetry use $B\,q$ for the other side. For the first implication, if $H > p$ place the $X$ hubs in a linear subset of $A$ with exterior blue degree above $p$ by a fixed margin, and the $Y$ hubs in $B$. Put just over $p$ of the singleton leaves of $Y$ at unused blue neighbors of their owners outside $B$. All remaining $X\,Y$ vertices fit greedily in $A\,B$, respectively, even after removing the exterior leaves from $A$, since $a - p > 1.2$. Here one can keep the original uncut tree. Place the hubs first and then the other vertices along each intervening path and its branches. A vertex may need two previous neighbors when finishing such a path, which still excludes only $o\(k\)$ candidates. Indeed, after suppressing the off-path branches the gaps between hubs are internally disjoint paths, by the marking of branch vertices.

A #strong[cover on $A$] assigns values $0\,1\/2\,1$ to vertices of $A union J$ of total cost at most $p$ in the limit, so that all but $o\(k^2\)$ blue pairs incident with $A$ in this set have sum at least one. These are unordered pairs with both endpoints in $A union J$.

To prove the second implication, fix $0 lt.eq h lt.eq H$ with $h < alpha_A$ or $h = 0$, and $h + 1 - H > p$. If $h > p$ we have already reached a contradiction. Select $h k + o\(k\)$ actual $Y$ leaves attached to hubs. Embed the hub forest as above with exterior blue degree above $h$ by a fixed margin if $h > 0$. Add one dummy for each selected leaf, joined to the actual exterior blue neighbors of its owner, excluding the hubs. The dummies can be matched greedily.

Fix a sufficiently small constant $eta > 0$ with $p + 4 eta < h + 1 - H$ and $eta < 0.001$. Use the #link(<ch-oneside-notation-and-a-partition>)[marked-pair partition] for blue, refining $A\,J$ from the start and omitting the hubs. It is enough to partition $A union J$. Slicing the two initial sets into equal cells with remainders of total mass at most $rho\/4$ gives the same proof. Take $rho$ sufficiently small in terms of $eta$ and the fixed constants below. On the original vertices use as edges the complete joins of marked pairs incident with $A$. Keep all the actual dummy edges, including those to leftover vertices.

Take the bipartite double cover of this graph, duplicating the initial matching in both directions. Augment to size $ceil.l 2\(p + 3 eta\)k ceil.r$ if possible. If this fails, a minimum vertex cover by König\'s theorem, averaged over the two copies of each vertex, gives a half-integral cover of cost at most $p + 3 eta + o\(1\)$ even before removing the dummies. Only $O\(rho k^2\)+ o\(k^2\)$ blue edges may have been missed. Sending $eta\,rho$ to zero sufficiently slowly gives the claimed cover. We justify this limit after treating success.

On success, average the two directions with weights $1\/2$. Every dummy is still saturated since augmentations never expose a matched vertex. Assign all dummy leaves integrally to actual neighbors with total use in each cell between floor and ceiling of the fractional dummy total there. This is ordinary integral flow, with arcs from leaves to candidates, unit capacity from each candidate to its cell and the stated bounds from cells to the sink. Treat leftovers as one further cell for this purpose.

Orient each remaining matching edge from an end in $A$. Compress the resulting fractional transportation between cells to at most $2 m$ entries, where $m$ counts the ordinary cells. Preserve row and column sums, using the linear dependence elimination in #link(<ch-oneside-filling-cells-and-retaining-access-to-the-root-neighborhoods>)[the one-sided proof]. The incidence totals respect all capacities left after assigning the dummy leaves up to one per cell. Trim those excesses and round down. The resulting integer entries have total $\(p + 3 eta - h\)k + o\(k\)$.

From the $Y$ leaves of nonhub parents select $\(p + eta - h\)k + o\(k\)$, possible by the bound $1 - H$ on their mass. Group them by parent. Process whole groups, truncating the last if needed. Each parent now has a task of size $j$ with $1 lt.eq j lt.eq tau k$.

Here are details allowing a task to require a particular previous neighbor in $B$, or even two of them. They matter because the partition need not be small in comparison with the number of missing edges across the original rectangle.

- Fix an integer $C gt.eq 100$. Separate tasks of each size $1\,dots.h\,C$ and one more class of all larger tasks. Split the transportation list into consecutive pieces for the nonempty classes, each of capacity equal to its total demand plus $floor.l eta k\/\(C + 1\)floor.r$. Discard the rest. The number of entries after splitting is at most $2 m + C + 1$.
- For an entry of capacity $l$ in class $j lt.eq C$ reserve $l$ target vertices and $ceil.l l\/j ceil.r$ source vertices in its cells, using $ceil.l l\/C ceil.r$ for the large class. These pools can be disjoint from each other and from the dummy assignments since no entry needs more than $l$ source vertices. In total the excess of reserved sources over the actual number of parents is at most $\(eta + 2\/C\)k + o\(k\)$. Even counting all targets and dummy leaves against $A$, the remaining $X$ vertices fit there with fixed slack by $a > 1.2 + p$. The remaining $Y$ vertices fit in $B$ with fixed slack.
- Embed the uncut tree as above, reserving the selected leaves for their parents. For a task, the unused target capacity of its class is at least $floor.l eta k\/\(C + 1\)floor.r$. Disregard entries with fewer than $2 rho s$ unused targets where $s$ is the cell size. This loses at most $2\(2 m + C + 1\)rho s$. Each remaining entry has at least $1\/C$ as many unused sources as unused targets. In each entry fewer than $rho s$ of the unused sources have fewer than $tau k$ blue neighbors among its unused targets, by the marked-pair property and $tau k < rho^2 s\/2$ for large $k$. Thus a fixed positive mass of suitable sources remains when $rho$ is sufficiently small. The two possible constraints from $B$ together exclude only $o\(k\)$. Select a source and place all $j$ leaves immediately.

This proves that success contradicts avoidance. For each fixed accuracy the failing covers therefore exist on a tail. Taking accuracy $1\/i$ on a succession of sufficiently late tails, with $eta\,rho arrow.r 0$, gives the asserted limiting costs and exceptional edge counts. All earlier uses of a fixed positive margin are before this diagonal choice.

== Red joins from two covers
<ch-rectangle-red-joins-from-two-covers>
For a cover on $A$ write $c_A\,u_A$ for the masses in $A$ of value one and half, and $d_A\,v_A$ for the corresponding masses in $J$. Thus #formula("2", $display(c_A + d_A +\(u_A + v_A\)\/2 lt.eq p .)$) Use $K_A$ for the zeros in $A$, $P_A$ for $A$ without its ones and $W_A$ for $A union J$ without its ones. There are nearly complete red joins #formula("", $display(K_A med upright("to") med W_A\,#h(2em) upright("zeros in ") J med upright("to") med P_A)$) after cleaning. The bounds needed below are #formula("3", $display(\|K_A\| & gt.eq 2 - q - 2 p + c_A + 2 d_A + v_A > 0.4 + q\,\
\|P_A\| & gt.eq 2 - q - p > 1.2\,#h(2em)\|W_A\|gt.eq 2.2 + e .)$)

Suppose there are covers on both sides. Define the corresponding sets and costs for $B$ with $p\,q$ interchanged. Write $Z$ for the vertices in $J$ assigned one by neither cover. Then #formula("", $display(\|Z\|gt.eq 0.2 + e + p + q - d_A - d_B\,#h(2em)\|W_A union W_B\|gt.eq 4.2 + e - p - q > 3.4 .)$) Every used vertex can reach $K_A$ in red by the routes through $K_B\,Z\,K_A$ or directly. We will obtain a red embedding, ruling out two covers.

Put the family of larger total mass first. Write $t gt.eq 1.5$ for its mass and $m$ for the mass of its first part, meaning all vertices in the same part as the first vertices. Write $x$ for the sum of the smaller part sizes of its branches, and $y$ for the analogous sum for the other family, in units of $k$. In particular #formula("", $display(x + y lt.eq 1\,quad y lt.eq\(3 - t\)\/2 lt.eq 0.75\,quad m + y lt.eq 2\,quad m lt.eq t .)$)

Relabel so $\|K_A\|gt.eq\|K_B\|$. Thus $\|K_A\|> 0.8$ by (3). Use hub positions in $Z$ for the owners of the first family and in $K_A$ for the other owners. The second family puts each smaller part in $K_A$ and the rest in $W_A$. Send a fraction $theta$ of the first family to $B$ and the rest to $A$, in the sense of using the corresponding nested sets $K_i subset P_i subset W_i$.

#strong[Common zeros.] Suppose $v_A + v_B <\|Z\|$. Use the positive mass of simultaneous zeros for the hubs in $Z$. For each branch put the smaller part in $K_i$, breaking ties in favor of the first part. Put everything else in $W_i$, with the first vertex restricted to $P_i$ if it is outside $K_i$. This works by the two red joins. Importantly the total charge to $P_i$, including the charge to $K_i$, is at most the size of the first part of this branch. If the first part is larger, it exceeds the other by at least one vertex, paying for the first vertex.

Take #formula("", $display(theta = max {0.8 / t \, med frac(0.8, 2 - y) \, med 1 - frac(0.8 - y, x)}\,)$) omitting the last term if $x = 0$. The loads on $K_A\,P_A\,W_A$ are at most $0.8\,1.2\,2.2$, respectively. For example $y +\(1 - theta\)m lt.eq y + 2 - y - 0.8$. The loads on the three sets on side $B$ are at most $theta x\,theta m\,theta t$. The first two terms in the maximum give respectively upper bounds $0.4\,0.8\,1.2$ on these three loads, using $x lt.eq min\(t\/2\,1 - y\)$ and $t lt.eq 3 - 2 y$. For the last term, $theta x lt.eq 0.2$ and $theta lt.eq 0.2\/\(1 - y\)$, giving $theta m lt.eq 1$ and $theta t lt.eq 1.2$.

#strong[No need for common zeros.] Suppose $v_A + v_B gt.eq\|Z\|$. Then #formula("", $display(\|K_A\|+\|K_B\|gt.eq 4.2 + e - 2\(p + q\)> 2.6 .)$) In addition to (3) we have $\|K_A\|gt.eq 2.2 + e - p - 2 q > 1.4 - q$, using $v_A gt.eq\|Z\|- v_B$ and (2) for $B$. Thus both smaller sets have mass above $0.9$, and $\|K_A\|> 1.3$ by the ordering. Use any hubs in $Z$ on that side of the hub forest. Put the entire first part of each first-family branch in $K_i$ and the other in $W_i$. Take #formula("", $display(theta = max { 0.8\/t\,med 1 -\(1.3 - y\)\/m }\,)$) with the same zero-denominator convention. This makes $y +\(1 - theta\)m lt.eq 1.3$, $theta m lt.eq 0.8$ and the load on $W_A$ at most $2.2$. Also $theta t lt.eq 2.2$, since the second term is at most $1 - 0.55\/2$ and $t lt.eq 3$.

The one-side inequalities in both cases are strict against the actual capacities. Across sides only the $W_i$ overlap and their union has more room than the entire tree. These are all the Hall tests by nesting. The prescribed embedding and reconnection therefore exist in red. $square.stroked.tiny$

== Blue hubs off the sides
<ch-rectangle-blue-hubs-off-the-sides>
By #link(<ch-highmin>)[§11], there is a positive mass of vertices of blue degree exceeding two by a fixed amount, since we could otherwise discard the exceptions and use the theorem with $e\/2$. If one side, say $A$, has such a set then $alpha_A > p$, so $H lt.eq p$ by the leaf argument. This gives both covers since $H < 1 - q$ and $p < 1 - H + alpha_A$, a contradiction. The other side is symmetric. Hence both sides have the asserted upper degree bound and a positive mass of high blue vertices is in $J$.

We give a blue placement test. Take a positive mass of vertices in $J$ with blue degree at least $2 + kappa$, $kappa > 0$. We may assume limiting degree data $u\,v\,d$ for their blue degrees to $A\,B$ and in total, respectively. Here and below such data mean a point of the support of the limiting empirical distribution. Equivalently, choose nested closed boxes of diameters tending to zero, each retaining a positive fraction on a subsequence. Fix one box of sufficiently small width after obtaining strict inequalities at its limit. In particular #formula("4", $display(u + v gt.eq d - r > 1\,#h(2em) d gt.eq 2 + kappa .)$)

Put the $X$ hubs in this set and the $Y$ hubs in $A$ when $u > 0$. Let $x\,y$ be the masses of $X\,Y$ in the nonsingleton $Y$-first branches, and $F$ the mass of their first vertices. Then $F lt.eq min\(x\,y\)$. Write $S = 2 - H$. Put all $X$-first branches with $X$ in $B$, $Y$ in $A$. Do the same for a fraction $1 - t$ of the nonsingleton $Y$-first branches, reversing the roles of $A\,B$ on the other fraction $t$. The two loads excluding the singleton leaves are #formula("5", $display(L_A = S + t\(x - y\)\,#h(2em) L_B = 1 + t\(y - x\).)$) It suffices that #formula("6", $display(\(1 - t\)F < u\,#h(2em) t F < v\,#h(2em) L_A < a\,quad L_B < b\,\
H + L_A + t F < d + a - u\,#h(2em) H + L_B +\(1 - t\)F < d + b - v .)$) Omit the $t F < v$ test for $t = 0$ when there is no request of that kind. One can also reverse a specified subcollection instead of a proportional fraction. In (5) and (6) replace $t x\,t y\,t F$ by the actual limiting masses in that subcollection. The tests are symmetric upon interchanging the names of the sides.

To verify this, place the hub forest first. Allocate the first vertices of nonsingleton $Y$-first branches by neighbor slots on the assigned side for each owner, and give each singleton $Y$ leaf its own neighbor slot anywhere. Use unrestricted slots for the remaining loads on the two sides, adding a small positive mass of spares per side. These slots have a system of distinct representatives. Without singleton slots, on each side alone one owner or the whole side suffices. With singleton slots and no unrestricted slots the demand is at most $H + F lt.eq 2$, so any one owner\'s degree suffices. With unrestricted slots on exactly one side and singleton slots, the union includes that side and a full neighborhood. Count also the restricted first slots on the other side, as in the last two tests of (6). With both sides available the demand fits since $a + b > 3.2$. Use the assigned unrestricted pools greedily through the nearly complete blue joins.

If only the original orientation is used, keep the uncut tree, using the same placement for the restored vertices with $X$ in $B$, $Y$ in $A$. The first vertices along the two ends of each cut path are already part of the branches. Thus even if the gap closes between two assigned vertices, there is just an additional nearly complete adjacency test. All $o\(k\)$ restored vertices fit in the spare pools. When $u\,v > 0$, either orientation can be used. To see that the cut paths can be rejoined, first peel the positive set of high vertices to have linear blue degree to both sides within a three-part graph, with a linear minimum degree back to the high set on each surviving side. Indeed peel side vertices with fewer than $delta k$ neighbors in the high set, then high vertices losing more than half their guaranteed neighbors on either side, iterating to stability. The side deletions lose at most $5 delta k^2$ edges to the current high set. Thus for small fixed $delta$ only a small fraction of the high set can be lost. Clean the cross join as before. Use the whole original sides for the embedding. For reconnection any endpoint on a side can reach the surviving subset on side $A$ in two steps from $A$, one from $B$. Use a random reserve as in the red case. The number of intervening edges between arrivals is five, six or seven. For six, alternate the surviving sides. For five, use $A\,B\,A\,J\,B\,A$ with the $J$ position in the peeled high set. For seven, add an initial two-step detour $A\,B\,A$. Choose the $J$ position first when needed. All remaining choices have linear size by the minimum degrees and the nearly complete cross join. Off-path branches regrow greedily in the reserve.

=== When there are many singleton leaves
<ch-rectangle-when-there-are-many-singleton-leaves>
Suppose #formula("7", $display(H gt.eq max\(p\,q\)+ 0.1 .)$) Write #formula("", $display(C_A = a + d - 2 - u\,quad C_B = b + d - 2 - v\,quad I = 1 - S + F\,quad w = x - y\,quad L = F + w .)$) Here $C_A\,C_B > 0$, $C_A + C_B > 1.2$, $I lt.eq 1$ and $I lt.eq H$. The last two tests of (6) read #formula("8", $display(t L < C_A\,#h(2em) I - t L < C_B .)$) We show that either a blue embedding exists or #formula("9", $display(x + S - y < 0.4 .)$)

First suppose that $min\(u\,v\)< F$. Relabel so $u gt.eq v$. In particular $u > 1\/2$ and $v < F$. We may use any $t$ between #formula("", $display(t_0 =\(1 - u\/F\)_(+)\,#h(2em) t_1 = v\/F\,)$) moving slightly off equalities when necessary. For $v = 0$ use $t = 0$ alone with $u > 1$. At $t_0$ the first test in (8) holds since $L lt.eq x lt.eq 1$ and $C_A > 1 - u$. Both side loads fit. In fact #formula("", $display(t_0\(1 - F\) & lt.eq\(1 - 1\/sqrt(2)\)^2 < 0.09\,\
L_A & lt.eq S + 0.09\,#h(2em) L_B lt.eq max\(1\,S\)+ 0.09 .)$) For the last inequality use $y - x lt.eq S - F$, and for the first line maximize $\(1 - 1\/\(2 F\)\)\(1 - F\)$ when $F gt.eq 1\/2$.

If $L lt.eq 0$, then $I - t_0 L lt.eq I - L = 1 - S - w lt.eq 1 - x < C_B$, using $x gt.eq F > v$. For $L > 0$, the second test holds at $t_1$ since $I - t_1 L lt.eq 1 - x +\(1 - t_1\)x lt.eq 1 - v$. If it fails at $t_0$, increase $t$ to just above $t_(*) =\(I - C_B\)\/L$. The first test still holds since $C_A + C_B > I$. If $w gt.eq 0$, the increase above $S$ in the load of $A$ at $t_(*)$ is at most $I - C_B < H - q$, since $v lt.eq d\/2$ gives $C_B gt.eq b - 1 > q$. For $w < 0$ we need $t_(*)\(- w\)< b - 1$. Equivalently, #formula("", $display(\(I - C_B + b - 1\)\(y - x\)<\(b - 1\)F .)$) The left side is bounded above by $\(2 F - S\)_(+)\(S - F\)$ since $v < F$ and $y - x lt.eq S - F$. Dividing by $F$ gives at most $\(sqrt(2) - 1\)^2 S$, which is less than $b - 1$ since $S lt.eq b - 0.1$ and $b > 1.2$. All tests thus hold after a small perturbation.

Next suppose $u\,v gt.eq F$. If $F = 0$ just start with a side with positive blue degree, choosing the larger of $u\,v$. When $I = 1 - S$ is too large for the second test at $t = 0$, we handle this case explicitly below. If $v = 0$ after ordering $u gt.eq v$, then $C_B > 1$ and $t = 0$ works even for $F = 0$. We may therefore assume $u\,v > 0$.

Relabel so $C_B gt.eq C_A$. If $I < C_B$, take $t = 0$ with an arbitrarily small perturbation to meet any tight first test. Otherwise $I gt.eq C_B > 0.6$. If $L lt.eq I - C_B$, then $x + S - y = 1 - I + L lt.eq 1 - C_B < 0.4$, as wanted. For $L > I - C_B$ we need to shift just over $I - C_B$ in (8) from the second side to the first, possible since $C_A + C_B > I$.

- If $b gt.eq 1.4$, take $t$ just above $\(I - C_B\)\/L$. For $w < 0$ we have $- w lt.eq S - F = 1 - I < 0.4$, so $B$ fits. For $w gt.eq 0$ use $w\/\(w + F\)lt.eq 1 - F$ when $w + F > 0$, since $w lt.eq 1 - F$. The increase on $A$ at equality is at most $\(I - C_B\)\(1 - F\)$. If $S gt.eq 1$ this is at most $\(1 - C_B\)^2\/4 < 0.04$ by $F gt.eq I$. If $S < 1$, we also have $I - F = 1 - S$, so it is at most $0.04 + 1 - S < a - S$.
- If $b < 1.4$, reverse only nonsingleton $Y$-first branches with at least as many $X$ as $Y$ vertices. These account for all the positive contributions to $L$, since its contribution per branch in vertex counts is $1 +\#X -\#Y$. A proportional fraction of these can therefore shift just over $I - C_B$ in (8). This does not increase the load in $B$. The load in $A$ increases by at most the shift, less than $H - q$ since $q < 0.2$ and $C_B > 0.6$.

In both cases one can mix in an arbitrarily small positive fraction of the half-and-half assignment to make the first two inequalities strict when $F > 0$. This completes the proof of (9) under avoidance.

=== A red embedding when (9) holds
<ch-rectangle-a-red-embedding-when-9-holds>
For a vertex $j in J$ let $a_j\,b_j$ be its red degrees into $A\,B$ respectively. The integral over $J$, with mass $1\/k$ per vertex, satisfies in the limit #formula("", $display(integral_J\(a_j\/a + b_j\/b - 1\)med gt.eq med\(r - p\)+\(r - q\)- r = 0.2 + e .)$) Indeed the two sides have blue degrees at most two apart from negligible exceptions and are blue to each other. There is, after relabeling, a positive mass of $j$ with $b_j > 0.89\,med a_j > 0.21$. Otherwise up to a negligible error the integrand is at most #formula("", $display(max { 0.89\(1\/a + 1\/b\)- 1\,med 0.21\/min\(a\,b\)} < 0.19)$) by $1.2 < a\,b lt.eq 2$ and $a + b > 3.2$. Choose the orientation along a subsequence. The condition (9) concerns only the tree and is unchanged by this relabeling.

After removing exceptional vertices, every vertex of $A$ has red degree at least $2.2 + e - o\(1\)$ in $A union J$ and at least $1.2$ plus a fixed margin in $A$. Similarly for $B$. Every pair in $A times B$ has at least $0.2 + e - o\(1\)$ common red neighbors in $J$ by the two bounds $r - p\,r - q$. Use a small random reserve for reconnection. For any two endpoints in $A\,B$, a two-step path in the reserve is available: across sides use the common neighbors in $J$, and within one side use the internal minimum degree. In the latter case the intermediate vertex can be in the same side. We can also form paths of length three between any two such endpoints with linear choices, by first taking a same-side step. Any endpoint in $J$ used on a cut path below has linear degree into a side. Thus the prescribed nine-edge paths can be formed in the reserve after the embedding. For regrowth from a common neighbor in $J$, require linear degree to a side there. This last point needs care and is justified below.

Place the $X$ hubs in $A$ and the $Y$ hubs among the specified vertices of $J$. We aim to put $0.8$ of $X$ in $B$ and $0.2$ in $A$. The $X$-first family accounts for $1 - x$ of $X$. Send as much of this as possible, up to $0.8$, to $B$, proportionally among whole branches. Send the rest to $A$. If $x > 0.2$, send also the fraction $\(x - 0.2\)\/x$ of the nonsingleton $Y$-first branches to $B$. This fraction is below $1\/2$ by (9). The remaining ones go to $A$. In this prescription the first vertex of each $Y$-first branch sent to $B$ goes in $J$, as explained next. Ignore for now all true leaves in $Y$.

Assign the $X$-first roots first in their respective sides. The two demands are at most $0.8\,0.2$ against the two neighborhoods of sizes at least $0.89\,0.21$. The $Y$-first roots assigned to $A$ can be placed there through the internal minimum degree. Place the other nonsingleton $Y$-first roots in $J$, one at a time, immediately placing their children in $B$. There are at most $x - 0.2 < 0.2$ of these roots when any are required. For each currently available vertex of $B$ at least $0.2 + e - o\(1\)$ common neighbors in $J$ with the owner existed originally. After all costs there is still positive mass for each such vertex. Averaging gives an available choice in $J$ with a fixed positive mass of neighbors in the available part of $B$, more than the whole branch size.

Embed the rest of the nonleaf skeleton greedily within each side. This includes all remaining $X$ vertices. Indeed the $Y$ vertices of $X$-first branches have mass $S - y$, and the number of nonleaf $Y$ vertices in nonsingleton $Y$-first branches is at most the number of $X$ vertices there, by charging a child, up to $o\(k\)$ cut ends. Thus these total $Y$ costs are at most $x + S - y < 0.4$. This justifies also the positive mass remaining in $B$ throughout the preceding step.

Now place the remaining $Y$ leaves of parents in $B$ first, using $B union J$. Even counting all $Y$ vertices of branches sent to $B$ and all previously used $Y$ elsewhere, the $Y$ cost is at most #formula("", $display(\(S - y\)+ y\/2 + x < 1.4\,)$) since $y lt.eq 2$. Together with $0.8$ in $B$ this fits in the red degree there. Finally use $A union J$ for all remaining $Y$ leaves, including the singleton demands at hubs. The total $Y$ mass is two and only $0.2$ of $X$ is in $A$, so the degree bound suffices.

For the promised reserve detail, before starting remove from the connecting choices in $J$ all vertices sending less than $delta$ red to each side. These vertices may be numerous, but send at most $2 r delta$ red mass of pairs to the sides. Exclude the $O\(sqrt(delta)\)$ mass of side vertices losing more than $sqrt(delta)$ to this restriction from the main embedding and from the prescribed endpoints. Keep the original cleaned sides for sampling the reserve. Thus even the retained vertices in $J$ with only $delta$ red degree to a side still have linear choices for regrowth, and all side vertices used in regrowth have their original internal minimum degree. Each main common neighborhood and red degree bound retains its slack for small $delta$. The used $J$ gateways already have a fixed positive degree into $B$. A random reserve as above has positive linear intersections with every required neighborhood, including those from the retained connecting choices. The off-path branches therefore grow greedily. This finishes the proof under (7).

== When just one cover is available
<ch-rectangle-when-just-one-cover-is-available>
Relabel so that $p lt.eq q$. If (7) fails, $H < q + 0.1$. Write $lambda = 1 - H$. Then #formula("", $display(lambda > 0.9 - q > 0.1 + p .)$) Thus we have a cover on $A$. Since two covers are impossible, the matching implication on $B$ gives #formula("", $display(lambda lt.eq q\,#h(2em) alpha_B lt.eq q - lambda .)$) In particular $q > 0.45$, $p < 0.35$, $H gt.eq 1 - q > 0.2 + p$. Keep the notation $K = K_A\,P = P_A\,W = W_A$ from (3) and $c\,d_1\,u_1\,v_1$ for $c_A\,d_A\,u_A\,v_A$. Put $Z = J$ without its ones, $L = Z$ without its halves. Thus $W = P union Z$ and $L$ is joined in red to $P$.

Up to negligible exceptions the red minimum degree within $B$ is at least #formula("", $display(2 - p - q + lambda > 2.2 - H > 1.3 .)$) The red degree from every remaining vertex of $B$ to $L$ is at least #formula("", $display(D =\|L\|- q + lambda = 0.2 + e + p - d_1 - v_1 + lambda > 0.3\,)$) using $d_1 + v_1 lt.eq 2 p$. Consequently there are vertices of $L$ with limiting red degree $mu$ to $B$ and $nu$ to $Z$, in the support sense of (4), such that #formula("", $display(mu gt.eq frac(\(2 - p\)D, D + q - lambda) > 0.6 .)$) Indeed $q - lambda < 0.7 - 2 p$, so this ratio exceeds $0.3\(2 - p\)\/\(1 - 2 p\)$. If $p gt.eq 0.2$ it exceeds $0.8$.

Put one part of the hubs at these vertices in $L$ and the other in $K$. Branches may now be sent entirely to $B$ from the first group of owners, provided their first vertices have mass strictly below $mu$ and their total mass is at most $2.2 - H$. Assign their first vertices before embedding the rest greedily in $B$. All remaining branches can use the nested pools $K\,P\,W$ as in the common-zeros case of the two-cover proof. There is a clique $K$ for reconnection. Vertices in $B$ reach it via $L$ with linear choices, and all others reach it directly.

=== A large neighborhood in the other side
<ch-rectangle-a-large-neighborhood-in-the-other-side>
If $mu > 0.8$, take the larger family with owners in $L$. Use $x\,y\,t\,m$ for the loads in the two-cover proof. We have $\|K\|> 1.2 - p > 0.85$. Send to $B$ the fraction #formula("", $display(theta = max { 0.8\/t\,med 0.8\/\(2 - y\)\,med 1 -\(0.85 - y\)\/x })$) of that family, omitting the last term when $x = 0$. As before, the loads on $K\,P\,W$ are at most $0.85\,1.2\,2.2$. Also $theta t lt.eq 1.2$ and $theta m lt.eq 0.8$. For the last term in the maximum, use $theta lt.eq 0.15\/\(1 - y\)$ and $m lt.eq 2 - y$. Thus even the first-vertex test in $B$ holds.

=== A smaller neighborhood
<ch-rectangle-a-smaller-neighborhood>
Suppose $mu lt.eq 0.8$. Then $p < 0.2$, $\|K\|> 1$. Write $g = q + c < 0.8$, so $\|P\|= 2 - g$. We claim #formula("10", $display(mu + nu > g .)$) Indeed if the vertices in question have limiting blue degree at most two, their red degree is at least $2.2 + e$, so $mu + nu gt.eq 0.2 + e + q - d_1 > g$, since $c + d_1 lt.eq p$. Otherwise take limiting data of higher blue degree. They have blue degree to $B$ at least $2 - p - mu > 1$, and to $A$ at most $c$ because they are zeros. Apply (5)--(6) with the side names exchanged and $t = 0$. The larger load $2 - H$ in the original $B$ fits since $H > p$. For the two mixed tests we need $0$ below the exterior allowance of $B$ and $1 - S + F$ below that of $A$. These hold since the first allowance is positive and $a - c > 1.2$. This would give a blue embedding. To justify the choice of data throughout, include total blue degree as another coordinate in the nested boxes, starting at a support point attaining at least the required average of the red degree to $B$.

First try to send $0.8$ of the $X$-first family to $B$, with at most $0.6$ first vertices. This works whenever that family has total mass at least $0.8$ and $Y$ mass at least $0.2$. Give priority to nonsingletons. If there are enough of those, the required first mass is at most $0.4$. Otherwise taking them all includes at least $0.2$ of nonfirst vertices. Put the remaining $X$ in $K$ and the remaining $Y$ in $W$. All needed edges exist up to the permitted errors since the other owners are in $K$.

If this test fails then the $Y$-first family has $Y$ mass at least $1.2$. Put its owners in $L$. Use $Y_0\,x$ for the masses of $Y\,X$ among its nonsingletons, $T = Y_0 + x$ and $F$ for the mass of their first vertices. Write $y'$ for the sum of smaller part sizes in the $X$-first family. We have #formula("", $display(Y_0 + H gt.eq 1.2\,quad Y_0 > 0.3\,quad F lt.eq min\(Y_0\,x\)\,#h(2em) y' lt.eq min\(1 - x\,2 - H - Y_0\).)$) Choose $mu' in\(0.6\,mu\)$ and $nu' in\[0\,nu\]$, with $nu' < nu$ if $nu > 0$, so that $mu' + nu' > g$. Choose a number $G$ just above $H + Y_0 + y' -\|P\|$ with #formula("", $display(G < min\(0.8\,mu' + nu'\)\,#h(2em) G - H < Y_0 - x - 0.2 .)$) This is possible by the two bounds on $y'$ and $g < 0.8$.

Send a fraction $f$ of the nonsingletons and a mass $l$ of the singleton $Y$-first branches to $B$. We need #formula("11", $display(0 lt.eq f lt.eq 1\,quad 0 lt.eq l lt.eq H\,#h(2em) 0.8 lt.eq f T + l lt.eq 2.2 - H\,#h(2em) f F + l lt.eq mu'\,\
f Y_0 + l gt.eq G - nu'\,#h(2em) f Y_0 + H gt.eq G .)$) Indeed place up to $min\(nu'\,H - l\)$ further singleton leaves in $Z$ through the actual red neighborhoods of their owners, before filling the nested pools. This is possible greedily. The load in $K$ is at most one by using the smaller parts. The load requiring $P$, including $K$, is at most #formula("", $display(y' + H +\(1 - f\)Y_0 - l - min\(nu'\,H - l\)<\|P\|\,)$) by the per-branch count in the common-zeros case and (11). The charge to $W$ including the leaves already in $Z$ is at most $2.2$. Leaves in $Z$ do not consume $P$.

For completeness put $b_0 = 2.2 - H$. Take #formula("", $display(f = max {0 \, frac(0.8 - H, T) \, frac(0.8 - mu', T - F) \, frac(G - H, Y_0)} .)$) Then $f lt.eq 1$, $f T lt.eq b_0$, $f F lt.eq mu'$ and $f x lt.eq b_0 - G + nu'$. For the term with denominator $T$, use $F lt.eq T\/2$ and $0.8 - H < b_0 - G$. For the term with $T - F$, use $T - F gt.eq max\(F\,x\,Y_0\)> 0.3$ and $0.8 - mu' < 0.2$. For the last term, if positive, #formula("", $display(f x lt.eq x\(Y_0 - 0.2 - x\)\/Y_0 lt.eq\(Y_0 - 0.2\)^2\/\(4 Y_0\)lt.eq 0.405)$) since $0.3 < Y_0 lt.eq 2$. Also $f F lt.eq f x$ and $f T lt.eq 0.405 + 0.8 < b_0$. Now put #formula("", $display(l = max\(0\,0.8 - f T\,G - nu' - f Y_0\).)$) The definition of $f$ and the upper bounds just proved give $l lt.eq min\(H\,b_0 - f T\,mu' - f F\)$, using also $F lt.eq Y_0$ and $G < mu' + nu'$. This proves (11).

All possible values of $H$ have now led to an embedding. Thus an avoiding sequence cannot have the stated blue rectangle. The proof is symmetric in the two colors. $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[14 #h(6pt) / #h(6pt) CONNECT]
#v(-3pt)
= Short connections without a rectangle
<ch-connect>
== The parity alternative
<ch-connect-the-parity-alternative>
#strong[Lemma.] Suppose a sequence of two-color hosts has limiting order $4.2 + e$ in units of $k$, $e > 0$. Suppose no subsequence has two disjoint sets with limiting masses greater than one, sum greater than $3.2$, and $o\(k^2\)$ edges of one color across. If the minimum red degree is at least $1 + delta$ for fixed $delta > 0$, then there exist a fixed even integer $L gt.eq 4$ and $gamma > 0$ such that every two distinct vertices are joined by at least $gamma k^(L - 1)$ red simple paths of length $L$ for all sufficiently large $k$, or on a subsequence the red graph differs from a bipartite graph by deletion of $o\(k^2\)$ edges. The bipartition in that alternative has both limiting masses greater than one.

#strong[Proof.] For a pair $x\,y$ many walks of one fixed length $ell gt.eq 2$ imply many of length $ell + 2$. More precisely, suppose at least $c k^(ell - 1)$ walks exist, $c > 0$ fixed. A positive mass $T$ of penultimate vertices in $N\(y\)$ each support at least $c' k^(ell - 2)$ initial walks. This follows by the trivial bound $n^(ell - 2)$ on each count, for host order $n$. There are $sum_z\|N\(z\)inter T\|_(upright("count"))^2$ walks of length two between vertices of $T$, of order at least $k^3$ by Cauchy--Schwarz and the minimum degree. Insert these walks before the last step. For fixed length, the number of walks with a vertex repetition is $O\(k^(ell - 2)\)$ at length $ell$, since the endpoints are prescribed and distinct.

Thus if the lemma fails we can pass to a sequence of pairs $x\,y$ for which every fixed even length $ell gt.eq 2$ has $o\(k^(ell - 1)\)$ walks. Indeed choose the $j$th pair arbitrarily late to violate the conclusion for $L = 2 j$ with constant so small that the preceding extension would be impossible from a lower bound of $k^(ell - 1)\/j$ at any even $ell lt.eq 2 j$.

For $i gt.eq 1$ let $f_i\(v\)$ count walks from $x$ to $v$ of length $i$ divided by $k^(i - 1)$. Take the sets #formula("", $display(P_j = { v : f_i\(v\)gt.eq 1\/j med upright("for some odd ") i lt.eq j }\,quad Q_j = { v : f_i\(v\)gt.eq 1\/j med upright("for some even ") 2 lt.eq i lt.eq j } .)$) They increase with $j$. For each fixed $j$ pass to limits of their masses along one diagonal subsequence. Each of the two limiting functions of $j$ has a limit at infinity. Both final limits exceed one. For $P_j$ use $N\(x\)$. For $Q_j$ use the sum of $f_2$ over the host, at least $\|N\(x\)\|_(upright("count"))\(1 + delta\)$, and $f_2 lt.eq\|N\(x\)\|$ in mass units. Also $P_j$ meets $N\(y\)$ in negligible mass for each fixed $j$, or there would be too many even walks.

For fixed $j$ and $h > j + 1$, the normalized count of red edges from $P_j$ to the complement of $Q_h$ is $O\(j^2\/h\)$. Indeed each vertex outside $Q_h$ has fewer than $j k\/h$ neighbors in any one of the $j$ threshold sets in $P_j$, by the recurrence for $f_(i + 1)$. The bound in the reverse parity holds as well. Take $h = j^4$, then let $j$ tend to infinity sufficiently slowly. The two differences $P_h\\P_j\,Q_h\\Q_j$ have vanishing mass. We obtain sets $P\,Q$ of masses greater than one with #formula("", $display(e_R\(P\,V\\Q\)+ e_R\(Q\,V\\P\)= o\(k^2\)\,#h(2em)\|P inter N\(y\)\|= o\(1\).)$)

In this host any set of limiting mass greater than one with a negligible red edge boundary has negligible complement. Otherwise the minimum degree forces that complement to have limiting mass at least $1 + delta$, and the two sets form a forbidden rectangle. Apply this first to $P union Q$. Its complement is negligible. The intersection $P inter Q$ also has negligible red boundary, so if its limiting mass is positive the minimum degree makes that mass greater than one, and $P$ is almost the whole host, contradicting the test at $y$. Otherwise $P\,Q$ are disjoint up to negligible mass and almost all red edges run between them. This is the second alternative. $square.stroked.tiny$

In the first alternative we may reserve a small fixed fraction of the vertices for reconnection. For each pair there are at least $c k$ paths as above with disjoint interiors, by a greedy choice, since each vertex belongs to at most $\(L - 1\)n^(L - 2)$ of the interiors. In the reserve we retain a positive linear number with disjoint interiors for every pair, as well as linearly many neighbors at every vertex, by independent sampling and exponential tails. Thus in the decomposition of #link(<ch-highmin-a-decomposition-of-the-tree>)[the degree proof] we may delete $L - 1$ consecutive vertices on long links, with their off-path branches, and join them after all other assignments are made. Use a sufficiently small constant bound on the total number deleted as a fraction of $k$, choosing the long-link threshold last.

== An almost bipartite color
<ch-connect-an-almost-bipartite-color>
#strong[Proposition.] In the second alternative every given tree with parts of masses $1\,2$ embeds in one color for large members of the subsequence.

Clean the two parts $P\,Q$ so all remaining internal red degrees are $o\(k\)$, and pass to limits $a =\|P\|gt.eq b =\|Q\|$. Discard just the $o\(k\)$ removed vertices. Red minimum degree across is still greater than one by a fixed margin. The density of blue across may be assumed bounded below by a positive constant, since otherwise we have the forbidden rectangle. Thus in blue the two nearly complete cliques are connected by a positive density of edges.

Use #link(<ch-rectangle-hubs-and-reconnection>)[the two families of branches], of limiting total masses $t gt.eq s$, $t + s = 3$. Place the owners of the larger family in $P$ and the other owners in $Q$, using the blue cross edges for the hub forest. This works with any positive-density restriction imposed below. In blue we can make all reconnections in a small reserve. In fact a random reserve has linear intersections with both cliques and quadratically many cross edges, by first peeling a bipartite pair of linear minimum degree, and retaining linear degrees there. This supplies a prescribed path of length nine between any endpoints, using one cross edge for opposite sides and the remaining steps within cliques. If a branch is transferred between sides, first assign its first vertex through a blue cross edge from the owner, before embedding the rest of the branches greedily in the cliques.

If $t < a$ and $s < b$ this already suffices. If $s gt.eq b$, then $b lt.eq 1.5$. If a positive mass in $Q$ has blue degree into $P$ greater than $s - b$ by a fixed margin, take the owners there and transfer just over $s - b$ of that family in blue. It fits since the total needed is only three. Otherwise, apart from negligible exceptions, vertices in $Q$ have red degree to $P$ at least $a -\(s - b\)= 4.2 + e - s gt.eq 2.7$. The two cross minimum degrees allow a greedy red embedding.

It remains that $t gt.eq a$. In particular $s < b$. The larger family has nonsingleton mass at least $t - 2$, since all its first vertices are in one part. This exceeds $t - a$ as $a gt.eq 2.1 + e\/2$. If a positive mass in $P$ has blue degree to $Q$ greater than $\(t - a\)\/2$ by a fixed amount, transfer just over $t - a$ of nonsingleton branches to $Q$, costing at most half as many first vertices. Thus under avoidance all but negligible exceptions in $P$ see at most $\(t - a\)\/2 + o\(1\)$ of $Q$ in blue. Consequently every two vertices of $P$, after cleaning, have at least #formula("", $display(b -\(t - a\)- o\(1\)gt.eq 1.2 + e - o\(1\))$) common red neighbors across. If $b > 2$ the same argument with the family assignments exchanged gives the analogous pairwise bound for $Q$.

By the #link(<ch-highmin>)[degree-cap theorem] a positive fraction of the vertices have red degree above two by a fixed amount, or blue already suffices. If $b lt.eq 2$ these vertices must be in $Q$ apart from negligible exceptions. In all cases relabel to have a positive mass of such vertices in $Q$ and the common-neighbor bound for $P$. We conclude in red.

Choose a representative red edge from one of these vertices $x in Q$ to a vertex $y in P$. Use just the red graph across the parts. Use the marked-pair partition, types and truncations of #link(<ch-balanced-choosing-an-edge>)[the two-degree proof], refining $P\,Q$ from the start and putting the first hubs, those in the tree part of mass one, in $Q$. Here we only require a nonrare type of positive density with the stated properties. The pertinent ordered pairs have positive density since every such $x$ has high red degree. Take the cell cutoff and partition error small enough in terms of the degree and common-neighbor margins. Remove vertices losing more than $sqrt(rho)$ of their degree on unmarked pairs, including them among forbidden endpoints for the choice of $x\,y$. These losses and the truncations are arbitrarily small constants. Thus in the trimmed graph we have #formula("", $display(D subset P\,quad\|D\|> 2\,#h(2em) E subset Q\,quad\|N\(z\)inter E\|> 1 quad\(z in D\)\,)$) for first sets from $x\,y$, where $N$ uses actual marked red edges.

There is a fractional placement. Sample $z$ uniformly by mass in $D$ and then sample a vertex uniformly in $N\(z\)inter E$. Put the entire tree part of mass two on the former and the other part on the latter for each branch. Both expected loads respect capacity, since the two sampling domains have masses above two and one, respectively. Now apply the #link(<ch-highmin-rounding-locations>)[cell rounding] and #link(<ch-online-application-to-tree-placements>)[online slot assignment]. For this application take the bounded-hub version of the decomposition with three consecutive vertices cut on each long link. Their surviving path neighbors always lie on the same side. Between vertices of $Q$ first step from each to $P$ and use the common neighbors back in $Q$. Between vertices of $P$ choose an intermediate vertex of $P$ and then the two common neighbors in $Q$. The minimum degree and pairwise bounds make these length-four connections possible in a random reserve. This completes the proof. $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[15 #h(6pt) / #h(6pt) DOMINANT]
#v(-3pt)
= When the first part of each family is larger
<ch-dominant>
Keep the notation of #link(<ch-pivot>)[the local criterion]. The $X$-first branches have masses $a\,b$ in $X\,Y$, respectively. The $Y$-first ones have $Y\,X$ masses $p = 2 - b\,q = 1 - a$. Thus $D$ is the first set for the $Y$-first family and $E$ that for the $X$-first. In this proof suppose #formula("", $display(0 lt.eq b lt.eq a lt.eq 1\,quad rho = a - b\,quad s = q + b = 1 - rho .)$) All masses include padding. We will prove the desired upper bound in this whole range. The coefficients $1 + b\/2$ and $3.2 - b\/2$ in the two tests below add to the order threshold $4.2$.

== Selecting the two degrees
<ch-dominant-selecting-the-two-degrees>
Use host units of $k$ in this section alone. Let the limiting order be $4.2 + e$, $0 < e lt.eq 0.01$. For any fixed small $eta > 0$ with $eta < e\/1000$, one of the following holds for large $k$. All degrees and unions in an ordered edge test use the color of that edge.

- The given tree embeds monochromatically.
- A positive density of ordered edges $x y$ in one color have #formula("1", $display(d\(x\)gt.eq 2 + eta\,quad d\(y\)gt.eq 1 + b\/2 + eta\,quad\|N\(x\)union N\(y\)\|gt.eq 3 + eta .)$)
- A positive density of ordered edges in one color have #formula("2", $display(d\(x\)gt.eq 3.2 - b\/2 + eta\,#h(2em) d\(y\)gt.eq 2 + eta .)$)

Indeed suppose an avoiding sequence has vanishing density in both tests. By #link(<ch-rooted-a-root-with-many-choices>)[the double-star projection] a positive density of ordered edges have degrees at least $2 + eta\,1 + eta$ and union at least $3 + eta$. Unless (1) holds, a positive mass of the second endpoints have opposite degree at least $3.2 - b\/2 + eta$. Call vertices reaching that degree in a color high in that color. Since this is at least $2.7$, apply #link(<ch-row-high-degree-consequence>)[the high-degree consequence] in the new color to the population of high vertices. Again we obtain a positive density of ordered edges with union at least $3 + eta$. Unless (1) holds, a positive mass is high in the other color too, meaning there are now two positive populations, one for each color.

As (2) fails in density in both colors, some high red vertex has all but negligible red degree into vertices of red degree below $2 + eta$, and the analogous assertion holds in blue. Thus two disjoint sets each have mass at least $2.7 - o\(1\)$, impossible. This proves the alternative. The bounds in density can be taken uniformly in $b$, by the same contradiction on sequences. This fact allows the decomposition which determines $b$ to be chosen after the constants in the representative test.

== A common price level
<ch-dominant-a-common-price-level>
Use the marked graph of #link(<ch-mixed>)[§9], in units of $k'$ with $k'\/k arrow.r 1 + sigma$, for small $sigma lt.double eta$. Use the decomposition and padding there. Choose the margin $delta > 0$ in #link(<ch-prefix-when-the-exterior-sum-is-less-than-one>)[the expansion lemma] small in terms of $eta\,sigma$. All the host bounds in (1) or (2) survive with margins at least $10 delta$ in the new units after truncation. The first sets in (1) and (2) are $D = N\(x\)\,E = N\(y\)$, with these truncations understood.

Write $T$ for the branch sum of §22 and set #formula("", $display(m = min\(1\,0.2 + T\).)$) In particular $m gt.eq s$. We may assume that each independent set of mass $j$ between $delta$ and one has neighborhood of mass at least $m + j$, and a larger one has neighborhood of mass at least $n - 3 + min\(1\,T\)$, where $n > 4.2$ is the current mass. Both bounds for $j gt.eq delta$ are at least $m + delta$. For any set $C$ in the marked graph a matching across it has mass at least #formula("3", $display(min {\|C\|- 1\,n -\|C\|- 1\,n - 3.2 } .)$) Otherwise a smaller cover leaves a forbidden rectangle as in §23.

Test nonnegative prices $lambda$ with $B = integral lambda$. Use the $delta$ quantiles $u\,v$ on $D\,E$, respectively. These are the first prices up to which at least $delta$ mass has accumulated. Write $D'\,E'$ for the points in the two sets paying at least their respective quantiles, $d =\|D'\|$, $f =\|E'\|$, $U = D' union E'$, $w =\|U\|$, and put #formula("", $display(A = max\(u\,v\)\,quad t = min\(u\,v\).)$) Let $y$ be the larger of $A$ and the $\(m + delta\)$-th highest price by mass in the whole graph, so the mass strictly above $y$ is less than $m + delta$. Write $g = y - A$. Each level strictly between $A$ and $y$ has at least $m + delta$ mass at or above it.

Call a vertex bad if it pays at most $y$ and every neighbor pays strictly above $y$. This is an independent set of mass below $delta$. Therefore for the minimum costs $P\,L$ of the $Y$-first and $X$-first families using three positions we may write #formula("4", $display(P = p u + q y - Delta_D\,#h(2em) L = a v + b y - Delta_E\,#h(2em) Delta_D\,Delta_E gt.eq 0 .)$) Indeed start at a nonbad vertex up to the quantile. The opposite part may go to a neighbor paying at most $y$, and all remaining first vertices may use the start.

For later use let $M$ be any matching of mass $k_0 lt.eq 1$ with one endpoint $i$ in a specified first set after quantile restriction, and the other $j$ outside a chosen baseline set, not bad. For matched pairs put #formula("", $display(z_j = cases(delim: "{", \(min_(N\(j\)) lambda - A\)_(+) & lambda_j < A\,, 0 & upright("otherwise")\,) #h(2em) R_(i j) =\(lambda_i - y\)_(+) + min\(A\,lambda_j\)+ z_j .)$) These terms are paid by the price integral in addition to the following baseline charges.

- For levels up to $A$, use any lower count on vertices of the baseline set only. Since $j$ is outside that set, $min\(A\,lambda_j\)$ is available in addition.
- Between $A$ and $y$ use $m g$ in total. The remaining integral pays $integral_M z_j$. Indeed $0 lt.eq z_j lt.eq g$. For each $0 < r < g$ the matched $j$ with $z_j > r$ are independent. If their mass on the matching is below $delta$, use the quantile surplus. Otherwise apply expansion to their support, using the larger-set bound if necessary, since the total matching mass is at most one. All their neighbors pay above $A + r$.
- Above $y$ count the excess at the $i$ endpoints.

The middle assertion for a support larger than one uses $n - 3 + min\(1\,T\)gt.eq 1 + m$. These estimates apply to fractional matching loads since the incident mass at a vertex never exceeds its capacity.

== Charging one matched pair
<ch-dominant-charging-one-matched-pair>
Consider the family starting at the specified first set, of total first mass $F$, opposite mass $G$, singleton mass $H$ and first quantile $u_0$. Its price deficit in (4) is $Delta$. Let $r$ count the nonsingleton roots by mass so that $r lt.eq G$.

For each pair in $M$ we have #formula("5", $display(G A med lt.eq med G R_(i j) + Delta +\(F - H\)\(A - u_0\)+\(F - H - 2 G\)_(+) z_j .)$) This holds directly for $lambda_j gt.eq A$. Otherwise send the singletons to a cheapest position, the other roots to $i$, the opposite vertices to $j$ and the remaining first vertices to a cheapest neighbor of $j$. Comparing with (4), #formula("", $display(G\(A - lambda_j\)- Delta & lt.eq r\(lambda_i - y\)_(+) +\(F - H\)\(A - u_0\)+\(r - G\)g +\(F - H - r\)z_j\
 & lt.eq G\(lambda_i - y\)_(+) +\(F - H\)\(A - u_0\)+\(F - H - G\)z_j)$) since $z_j lt.eq g$ and $r lt.eq G$. This proves (5).

We use two bounds for the last coefficient, with $H_Y\,H_X$ the respective masses of singleton branches: #formula("6", $display(\(p - H_Y - 2 q\)_(+) lt.eq 1 - q +\(m - s\)\,#h(2em)\(a - H_X - 2 b\)_(+) lt.eq m - s .)$) If $m = 1$, the first follows from $p - q = 1 + rho$, and the second from $1 - s = rho = a - b$. If $m < 1$, then $T gt.eq 1 + a - H_Y$ by (1) of §24, hence $H_Y gt.eq rho$. For the other bound, the contribution to $T$ from $X$-first branches is at least $a - H_X - b$ because the number of nonsingleton roots has mass at most $b$. Add $q$ from the $Y$-first branches to obtain $a - H_X - 2 b lt.eq T - s lt.eq m - s$.

In the applications to the $Y$-first family the first bound in (6) lets us use #formula("7", $display(q A lt.eq R_(i j) + Delta_D +\(m - s\)g)$) when $u = A$. Indeed $R_(i j) gt.eq z_j$. For the $X$-first family we retain #formula("8", $display(b A lt.eq b R_(i j) + Delta_E + a\(A - v\)+\(m - s\)g .)$)

== Using the degree tests
<ch-dominant-using-the-degree-tests>
#strong[Case (1).] We can subtract the smaller of the two quantiles and take positive parts before defining $B\,y$ and (4), as at least three units pay that much by the union bound on $D'\,E'$. This costs at most three times the subtracted quantity when returning to the original branch prices. Thus take $t = 0$.

When $u = A$, $v = 0$, pay the baseline $d A + m g$ using $D'$. By (4) the amount needed beyond that is #formula("", $display(\(2 + q - d\)A -\(m - s\)g - Delta_D - Delta_E .)$) If $d gt.eq 3$ this suffices. Otherwise take $k_0 = 3 - d$ on a matching across $D'$ avoiding bad exterior endpoints. It exists by (3): $d > 2$ by more than $delta$, and $n - 3.2 > 1$ by a fixed margin, so deleting the bad endpoints leaves enough. Apply (7). Since $2 + q - d lt.eq\(3 - d\)q$ and $k_0 lt.eq 1$, integrating (7) pays the required amount.

When $v = A$, $u = 0$, pay $f A + m g$ using $E'$. Now the amount needed is #formula("", $display(\(1 + b - f\)A -\(m - s\)g - Delta_D - Delta_E .)$) If $f gt.eq 1 + b$ we are done. Otherwise $b > 0$ and $k_0 = 1 + b - f < b\/2$. Take a matching of that mass across $E'$ avoiding bad exterior endpoints, by $f gt.eq 1 + b\/2 + 2 delta$ and (3). Divide (8) by $b$ and integrate, using $k_0\/b lt.eq 1$.

#strong[Case (2).] Do not shift prices. For the baseline use $U$ with charge $w t$ at the first levels and either $d\(A - t\)$ when $A = u$ or $f\(A - t\)$ when $A = v$. As always add $m g$. By (4) the remaining requirement is #formula("9", $display(\(3 - w\)t -\(m - s\)g - Delta_D - Delta_E + cases(delim: "{", \(2 + q - d\)\(A - t\)\, & A = u\,, \(1 + b - f\)\(A - t\)\, & A = v .))$) Both last coefficients are nonpositive since $d gt.eq 3.2 - b\/2$, $f gt.eq 2$. If $w gt.eq 3$ this proves the bound. Otherwise #formula("", $display(0 < k_0 = 3 - w lt.eq b\/2 - 0.2 .)$) Take a matching from $E'$ to the complement of $U$ of mass $k_0$ avoiding bad exterior endpoints. Indeed a matching across $E'$ of mass at least $3 - f + 2 delta$ exists by (3) since $f gt.eq 2 + 2 delta$. Remove endpoints of $D'\\E'$ of mass $w - f$ and the bad endpoints.

Integrating (8) after division by $b$ pays (9) directly when $v = A$, using $k_0\/b < 1$. For $u = A$, subtract $b\(A - t\)$ on both sides of (8) before integrating. Here $v = t$, so #formula("", $display(k_0 t lt.eq integral_M R_(i j) + Delta_E +\(m - s\)g +\(k_0\/b\)rho\(A - t\).)$) This also pays (9), because $d - 2 - q gt.eq 0.2 + a - b\/2 gt.eq rho$.

We have proved $B gt.eq P + L$ for every price vector. Thus fractional placement and #link(<ch-pivot>)[the local criterion] give an embedding. This handles all $a gt.eq b$ in the original question. $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[16 #h(6pt) / #h(6pt) ONLINE]
#v(-3pt)
= Choosing representatives after small adaptive exclusions
<ch-online>
A Hall assignment to cells can be used even if an additional exceptional set for each slot only becomes known when that slot is processed. The following lemma is independent of the tree problem.

== Online Hall lemma
<ch-online-online-hall-lemma>
There are $s$ sites and at most $s$ ordered slots, with fixed allowable sets $A_i$ of sites. Fix $0 < a < 1\/4$. Suppose that after deleting at most $a s$ sites from #strong[each] $A_i$, in any manner, the union for every nonempty subset of slots has size at least the number of slots in it plus $a s$.

For every sufficiently small fixed $rho > 0$ and sufficiently large $s$, the slots can be filled in the given order, each with a distinct site. Immediately before slot $i$ is filled one may specify any further forbidden set of at most $rho s$ sites as a function of all the earlier choices. A randomized strategy succeeds with probability tending to one for any such rule, uniformly in the rule. The adversary sees no future random choices. The same conclusion holds for a bounded number of cells with disjoint sites and a fixed interleaving of the orders, allowing the rule to depend on the whole past.

=== A spread-out fractional assignment
<ch-online-a-spread-out-fractional-assignment>
First reserve a set $U$ of at most $a s\/4$ sites meeting every $A_i$ in at least $b s$ sites, where $b = a^2\/20$. Choosing with probability $a\/8$ and applying exponential tails gives this for large $s$. On the unreserved sites there are numbers $f_(i v) gt.eq 0$ supported on $v in A_i$ such that #formula("1", $display(sum_v f_(i v) = 1\,#h(2em) sum_i f_(i v) lt.eq 1 - a\/2\,#h(2em) f_(i v) lt.eq 2\/\(a s\).)$)

Indeed give every allowed unreserved incidence capacity $2\/\(a s\)$ and each unreserved site capacity $1 - a\/2$. For any set $I$ of slots and any unreserved set $X$ of sites, put in $I_0$ those slots in $I$ with fewer than $a s\/2$ allowed sites outside $X union U$. If $I_0 eq.not diameter$, its union after suppressing those sites and $U$ gives $\|X\|gt.eq\|I_0\|+ a s$. Thus $\(1 - a\/2\)\|X\|gt.eq\|I_0\|$ in all cases. The capacity from $I\\I_0$ to sites outside $X$ covers the remaining $\|I\\I_0\|$. This checks every cut.

=== Sampling the unused sites
<ch-online-sampling-the-unused-sites>
Initially every unreserved site is live. Just before slot $i$ put #formula("", $display(pi_(i v) = 1 - sum_(j < i) f_(j v) gt.eq a\/2\,#h(2em) S_i = sum_(v med upright("live")) f_(i v)\/pi_(i v) .)$) After seeing the current forbidden set, select each live site $v$ with probability #formula("", $display(frac(f_(i v), pi_(i v) max\(1\,S_i\)))$) as mutually exclusive outcomes, selecting none with the remaining probability. Retire the selected site even if it is forbidden. Use it if allowed, otherwise use an allowed unoccupied site of $U$, also doing this when none was selected.

For a fixed later index $i$, consider at steps $j lt.eq i$ #formula("", $display(M_j = sum_v f_(i v) upright(bold(1))_({ v upright(" live before ") j }) / pi_(j v) .)$) This is a submartingale from $M_1 = 1$ to $M_i = S_i$, since the chance of retiring a live $v$ at step $j$ is at most $f_(j v)\/pi_(j v)$. Each step changes the sum by $O_a\(1\/s\)$. Indeed the retiring term costs at most $4\/\(a^2 s\)$ and changing denominators costs at most $8\/\(a^3 s\)$ by (1). One can continue the process formally if the reserve runs out. The bounded difference inequality and a union bound show, with probability tending to one, $S_i gt.eq 1 - b\/16$ for every $i$.

Before the first violation of this bound, each step draws on the reserve with conditional probability at most $b\/16 + 4 rho\/a^2 lt.eq b\/8$ for sufficiently small $rho$. Count such draws up to that stopping time. Again by bounded differences, with probability tending to one there are fewer than $b s\/2$ in total. Since $rho < b\/4$, a required reserve choice always exists on these events. The same estimates apply to each cell in the full filtration. $square.stroked.tiny$

== Application to tree placements
<ch-online-application-to-tree-placements>
Use the #link(<ch-transfer-the-slot-assignment>)[slot lemma] with margin $h$ and permit extra unrestricted slots in each cell. Require the total number of slots, including unrestricted ones, to be at most $\(1 - h\)s$ in each cell. A reserved set of at most $h s\/4$ per cell may still be avoided. Then after placing the forest we have the hypothesis of the online lemma in each cell, for instance with $a = h\/16$ and $k$ sufficiently large. Indeed a Hall subset with unrestricted slots sees all but the lost vertices and at most $a s$ further sites. Without such slots use the same one or two owners as before, losing at most $2 a s$ more even if each slot has its own deletions.

In #link(<ch-highmin-rounding-locations>)[the rounding argument] take $h = w^2\/2$. After the independent rounding, first request all pools of nonroot vertices as unrestricted slots, giving each cell $ceil.l w s\/2 ceil.r$ extra pool slots. The total load bound there permits this. Then ask for the roots in order of their trees, specifying as forbidden all sites with too few neighbors in the current eligible pool in $J$. This costs at most $rho s$ by the marked-pair condition. A chosen root can be extended through $J\,K$ as there, and one-vertex trees need no exclusions. This version does not require a global common-neighbor bound for root replacements. There is no need to compress the ordered triples for short trees in this version. Connecting the hub forest still requires a separate argument.

#pagebreak(weak:true)
#small(tint:ocean)[17 #h(6pt) / #h(6pt) LEVELS]
#v(-3pt)
= A single family at a variable price level
<ch-levels>
== The three-position estimate
<ch-levels-the-three-position-estimate>
Let a weighted graph have mass $n = 4.2 + epsilon.alt lt.eq 4.21$, $epsilon.alt > 0$. No two disjoint sets of masses greater than one and sum above $3.2$ have an empty cut between them. Put $0 < delta < min\(0.02\,epsilon.alt\/4\)$. Suppose each independent set of mass $j in\[delta\,1\]$ has neighborhood of mass at least $1 + j$, and for $j > 1$ the lower bound is $2.2$.

Take one family of weighted rooted branches with root part of total mass $p$ and opposite part of total mass $q$. The root must start in $D$ of mass $2.2$. The other positions are as in #link(<ch-prices>)[the allocation lemma]. A singleton needs just a start. For nonnegative prices $lambda$ let $P$ be the minimum total cost of the family.

#strong[Lemma.] If $q > 0$ and $q lt.eq p lt.eq 2 q$, then #formula("1", $display(integral lambda gt.eq frac(3 P, p + q) .)$) The conclusion also holds for $0 < p lt.eq q$.

For larger first sets containing one of mass $2.2$, restricting to such a subset can only increase $P$. In applications choose the unit $k'$ divisible by five so this restriction keeps whole vertices. Equivalently one can take $D$ of mass exactly $2.2$ as a hypothesis. A matching of mass one crosses $D$ by #link(<ch-dominant-a-common-price-level>)[the rectangle argument]. For every walk $i\,j\,k$ with $i in D$, if $s = min_D lambda$ and $H\,F$ are the masses of singleton and nonsingleton roots respectively, we have #formula("2", $display(P lt.eq H s + F lambda_i + q lambda_j +\(p - H - F\)lambda_k\,#h(2em) 0 < F lt.eq min\(q\,p - H\).)$) In particular $P lt.eq p lambda_i + q lambda_j$ by taking $k = i$. If $P = 0$ there is nothing to prove. Otherwise normalize $P = p + q$.

=== When the opposite part is larger
<ch-levels-when-the-opposite-part-is-larger>
First suppose $p lt.eq q$, set $alpha = p\/q$, and use the level integration (5) of #link(<ch-savings-charging-the-other-family-on-a-matching>)[§4] with inside set $D$, prices scaled as here and both functions $u\,v$ there equal to the identity. We give the details. At $0 < t < 1$ put $s_t = 1 +\(1 - t\)\/alpha$ and #formula("", $display(I_t = D inter { lambda < t }\,quad U_t =\|D\\I_t\|\,#h(2em) W_t =\|N\(I_t\)\\D\|.)$) Then $integral lambda$ dominates the integral from zero to one of #formula("", $display(U_t + U_(s_t)\/alpha + alpha W_t + W_(s_t) .)$) Use levels $t\,s_t$ in $D$ and levels $t\,1 + alpha\(1 - t\)$ outside. A neighbor outside of $I_(s_t)$ in the sense of an exterior vertex adjacent to $I_(s_t)$ pays at least $t$ by (2). The other exterior bound follows in the same way.

For $\|I_t\|< delta$ we have $U_t gt.eq 2.2 - delta$ and $U_(s_t) + W_(s_t) gt.eq 1$ by the crossing. For $delta lt.eq\|I_t\|lt.eq 1$ the set is independent and $U_(s_t) + W_t gt.eq 1 +\|I_t\|$, by starting at each internal neighbor, with $k = i$ in (2). For $\|I_t\|> 1$ we similarly have $U_(s_t) + W_t gt.eq 2.2$ and $W_t lt.eq 2.01$, so the integrand is at least #formula("", $display(\(1 + 1\/alpha\)U_(s_t) +\(1 + alpha\)W_t gt.eq 2.2 + 0.19\/alpha + 2.01 alpha > 3 .)$) In all cases integration proves (1).

=== A matching estimate
<ch-levels-a-matching-estimate>
We record the following consequence of #link(<ch-dominant-charging-one-matched-pair>)[the matched-pair inequality] without normalizing prices, valid for arbitrary $p\,q$. Let $u$ be the first price attaining $delta$ mass on $D$ from below. Let $y$ be the larger of $u$ and the $\(1 + delta\)$-th highest price by mass on the whole graph. Take a unit matching $M$ crossing from $D' = D inter { lambda gt.eq u }$ to its complement, omitting exterior vertices of price at most $y$ whose neighbors all cost more than $y$. These vertices form an independent set of mass below $delta$ by expansion. The crossing before the omission has mass at least $1 + min\(epsilon.alt\,0.2 - delta\)$ by (3) of §15, so $M$ exists.

For its exterior endpoints $j$ let $z_j = 0$ if $lambda_j gt.eq u$, and $z_j =\(min_(N\(j\)) lambda - u\)_(+)$ otherwise. Put $Z = integral_M z_j$. As in §15, at every level $u + r$, $0 < r < y - u$, the mass paying that level is at least #formula("3", $display(1 +\|{ j : z_j > r }\|_M .)$) Indeed these endpoints are independent and their neighbors pay more than the level. For matching mass below $delta$ use the definition of $y$ instead. Also $z_j lt.eq y - u$. Write $B = integral lambda$. Then #formula("4", $display(P lt.eq p u + q\(B - 2 u\)+\(p - H - 2 q\)_(+) Z\,#h(2em) B - 2 u gt.eq Z .)$) To see this directly send the singletons to a cheapest start and apply (2) to each matched edge $i j$, returning to a cheapest neighbor of $j$ if $lambda_j < u$. As in (5) of §15, with $A = u$ and $g = y - u$, we get #formula("", $display(P lt.eq p u + q g + q\[\(lambda_i - y\)_(+) + min\(u\,lambda_j\)+ z_j\]+\(p - H - 2 q\)_(+) z_j .)$) For $lambda_j gt.eq u$ use instead the bound $P lt.eq p u + q y$ from starting at a nonexceptional point below or at the quantile. Integrate, counting two units of $D'$ through level $u$, the exterior contributions through $u$, then (3) and the excess at the inside endpoints above $y$. This gives (4).

=== When the root part is larger
<ch-levels-when-the-root-part-is-larger>
Let $q lt.eq p lt.eq 2 q$ and again $P = p + q$. For $u gt.eq 1$, (4) gives $B gt.eq 1 + p\/q +\(2 - p\/q\)u gt.eq 3$. Thus suppose $u < 1$, so in particular $s < 1$. Put $beta = q\/p$ and $W = V\\D$. At $0 < r lt.eq 1$ define #formula("", $display(i_r =\|D inter { lambda < 1 - r }\|\,#h(2em) z_r =\|W inter { lambda gt.eq 1 - r }\|\,#h(2em) K_r = 0.8 + i_r - z_r\,\
A_r =\|{ lambda gt.eq 1 + r }\|.)$) Here $z_r$ counts vertices and is unrelated to the matching in (3). Write $z_0 =\|W inter { lambda gt.eq 1 }\|$ and $K_0 = 0.8 - z_0$, omitting $i_0$. Below one the contribution to $B$ is exactly $integral_0^1\(3 - K_r\)thin d r$. It thus suffices to prove #formula("5", $display(integral_0^1\(A_r - K_r\)thin d r gt.eq 0 .)$)

Call a level $r$ bad if $A_r < K_r$. At such a level #formula("6", $display(i_r lt.eq i_(beta r) < delta .)$) Indeed vertices counted by $i_(beta r)$ are independent and all their neighbors cost at least $1 + r$, by (2) with $k = i$. If $delta lt.eq i_r lt.eq 1$ then $A_r gt.eq 1 + i_r$, and if $i_r > 1$ then $A_r gt.eq 2.2$ and $K_r lt.eq 3 - A_r$. Either gives surplus at least $0.2$. Thus $i_r < delta$, so $K_r < 0.8 + delta$ and $i_(beta r) gt.eq delta$ is also impossible.

Suppose $r$ is bad and put $k = K_r > 0$. Let $J$ consist of the vertices of $W$ costing less than $1 - r$ that have a neighbor anywhere costing less than one. Every neighbor in $D$ of a vertex of $J$ costs at least $1 + r$. To see this use (2) with that neighbor as start, the vertex of $J$ second, and its cheap neighbor last, using $s < 1$ and $F lt.eq q$. Consequently $\|J\|lt.eq 1$. Otherwise $J$ has an empty cut to the union of the part of $D$ below $1 + r$ and the part of $W\\J$ below $1 - r$. That union has mass at least $2.2 - A_r > 1$, and the sum of the masses is at least $n - A_r - z_r > 3.2$.

The remaining vertices of $W$ below $1 - r$ form an independent set $I$ of mass at least #formula("", $display(1 + epsilon.alt - z_r gt.eq 0.2 + epsilon.alt + k - delta .)$) All its neighbors cost at least one, and those in $D$ cost at least $1 + beta r$ by (2) with $k = i$ in the walk notation. Expansion gives neighborhood mass at least $1.2 + epsilon.alt + k - delta$, also for $\|I\|> 1$ since $k < 0.8 + delta$. Subtracting the possible neighbors in $W$ gives #formula("7", $display(A_(beta r) gt.eq 0.4 + epsilon.alt + k + K_0 - delta\,#h(2em) K_0 gt.eq k - delta .)$) It follows that the successor has surplus $A_(beta r) - K_(beta r) gt.eq 0.4 + k$ by (6). In particular $beta = 1$ is impossible at a bad level.

Now $1\/2 lt.eq beta < 1$. At each still later level $r' = beta^l r$, $l gt.eq 2$, the surplus is at least $0.2$ by the argument for (6) if $i_(r') gt.eq delta$, and by (7) otherwise. It is also at least $2 A_(r') - 3 gt.eq 4 k - 2.2$, by $K_(r') lt.eq 3 - A_(r')$. Split the integral in (5) into the scales $\(beta^(l + 1)\,beta^l\]$ and substitute $r' = beta^l r$ for $beta < r lt.eq 1$. For each resulting sequence, the terms before its first bad level are nonnegative. Relative to the weight of that first bad level, its loss is at most $k$, whereas all subsequent levels give at least #formula("", $display(beta\(0.4 + k\)+ frac(beta^2, 1 - beta) max\(0.2\,4 k - 2.2\)med gt.eq med 1 / 2\(0.4 + k\)+ 1 / 2 max\(0.2\,4 k - 2.2\)med gt.eq med k)$) by splitting at $k = 0.6$. The sums converge absolutely by boundedness. This proves (5) and (1). $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[18 #h(6pt) / #h(6pt) UNEQUAL]
#v(-3pt)
= A larger and a smaller neighborhood
<ch-unequal>
Here is a price test that allows a substantial difference between the degrees of the two colors. A failed test in red supplies a blue clique with extra common neighbors.

== The price lemma
<ch-unequal-the-price-lemma>
Use positive vertex masses totaling more than $4.2$. Let $G$ be a graph of minimum degree at least $mu = 1.2$, with two first sets $D\,E$. Assume that a set of mass $2.2$ inside the smaller first set, when requested below, has a matching of mass one across its cut. Fractional matchings and splitting of capacities are allowed. Think of $G$ as red.

Write $a\,b$ for the $X\,Y$ masses of $X$-first branches and $q = 1 - a\,med p = 2 - b$ for the $X\,Y$ masses of $Y$-first branches. Assume $0 lt.eq a lt.eq 1$, $0 lt.eq b lt.eq 2$, and $a > 0$ if $b > 0$. The $X$-first branches start in $E$, the $Y$-first in $D$. We use just a single oriented edge per branch, placing each part at one end. Assume the following bounds.

- If $b lt.eq 1$, let $\|D\|gt.eq 3$, $\|E\|gt.eq 2.2$. No matching hypothesis is needed in this case.
- If $b gt.eq 1$, let $\|E\|gt.eq 3$, $\|D\|gt.eq 2.2$, and require the matching across a subset of $D$ of mass $2.2$.

When $b = 1$ either set of hypotheses suffices. There is a fractional placement in $G$ or else $a lt.eq b$ and there is an independent set $I$ of mass greater than one for which #formula("1", $display(Q = V\\N_G\(I\)med supset I\,#h(2em)\|Q\|> max\(2\,3 - b\).)$) Here $N_G\(I\)$ is the union of open neighborhoods. Thus the complement contains every pair of distinct vertices from $I$ to $Q$.

Use #link(<ch-prices-savings>)[price separation] with nonnegative prices $lambda$ of integral one. We need a cost at most one, or the alternative (1). Put $s$ equal to the least price on the first set of mass at least three specified in the relevant case. Then $3 s lt.eq 1$. If equality holds, all prices are at most $s$ and the test passes. Otherwise replace prices by #formula("", $display(h =\(lambda - s\)_(+)\/\(1 - 3 s\).)$) We have $integral h lt.eq 1$ since $integral min\(lambda\,s\)gt.eq 3 s$, and cost at most one in $h$ suffices in the original prices. Write $r$ for the maximum, over the other first set and all neighborhoods, of the minimum of $h$ on that set. If $r = 0$, each step can have cost zero. Thus we take $r > 0$, $g = h\/r$, so at least $mu$ mass pays $g gt.eq 1$ while every neighborhood contains a vertex paying at most one.

=== At most one unit of Y on the X-first branches
<ch-unequal-at-most-one-unit-of-y-on-the-x-first-branches>
Here $s$ was taken on $D$. Put #formula("", $display(B = 1\/r = 1 + T\,#h(2em) ell = min_E g\,#h(2em) L = min_(i in E\,thin i j in G)\(a g_i + b g_j\)\,quad P = min_(i in D\,thin i j in G)\(p g_i + q g_j\).)$) The integral of $g$ is at most $B$, but at least $mu + ell$, by the size of $E$ and $ell lt.eq 1$. Assume $P + L > B$. A zero $z$ in $D$ gives $P lt.eq q$. Consequently #formula("2", $display(a + T < L lt.eq a ell + b\,#h(2em) b - a > T - a ell gt.eq 0.2 .)$) In particular $T < b lt.eq 1$ and $q > 0$. Moreover #formula("", $display(P > B - a ell - b gt.eq T - a ell gt.eq q T .)$) Thus every neighbor of $z$ pays more than $T$, and those in $E$ pay more than $1 + T$ by reversing the edge for $L$, since $L > a + T$. Set $c = L\/\(a + b\)$. Then $c lt.eq 1$ and $b c > T$ by (2) and $T < b$.

If there is a mass at least $mu$ in $E$ paying at least $c$, let $K = min\(mu\,\|N\(z\)inter E\|\)$. Above level one, at least $K$ mass pays up to $1 + T$. Up to level $T$ there is mass at least $mu$ in $E$ and at least $mu - K$ outside from $N\(z\)$. Integrating these level counts gives #formula("", $display(integral g gt.eq mu + K T +\(mu - K\)T > B .)$) Hence $I = E inter { g < c }$ has mass greater than one. It is independent, and each of its neighbors pays above $c$. If $\|N\(I\)\|gt.eq mu + b$, we have $integral g gt.eq mu + b c > B$. Thus $\|Q\|> 3 - b$ as required.

=== At least one unit of Y on the X-first branches
<ch-unequal-at-least-one-unit-of-y-on-the-x-first-branches>
Here $s$ was taken on $E$. In this paragraph use $h$ before the division by $r$. Write #formula("", $display(P_0 = min_(i in D\,thin i j in G)\(p h_i + q h_j\).)$) Take the least $W gt.eq 0$ with $P_0 lt.eq p W + q r$. Choosing a minimum on $D$ shows that $W lt.eq min_D h lt.eq r$. We have #formula("3", $display(1.2 r + W lt.eq 1\,#h(2em) 2.2 W + q r lt.eq 1 .)$) For the first bound use the mass at height $r$ and $\|D\|gt.eq 2.2$. For the second, if $W = 0$ it is immediate. Otherwise $P_0 = p W + q r$. On the specified subset of $D$ of mass $2.2$ subtract $W$ from the price there alone. Every edge across this cut, oriented outwards, then has weighted cost at least $q r$. Sum on the matching of mass one. Since $p\,q lt.eq 1$, the resulting total is at most $1 - 2.2 W$. This proves (3).

Now use #formula("", $display(ell = W\/r\,#h(2em) B = 1\/r = 1 + T + p ell\,#h(2em) T gt.eq 0.2 +\(b - 1\)ell\,quad ell lt.eq frac(a + T, b + 0.2)\,)$) where the bounds follow from (3). Suppose no edge for the $X$-first branches gives success with the upper bound for $P_0$. Then for every edge out of $E$, #formula("4", $display(a g_i + b g_j > a + T .)$) Take a zero $z$ in $E$. It has a neighbor paying at most one, so $T < b - a$. Put #formula("", $display(K =\|N\(z\)inter E\|\,quad c = frac(a + T, a + b)\,quad v = frac(a + T, b)\,quad M = min (2 c \, frac(a + 2 T, b)) .)$) Thus $c lt.eq v < 1$. The $K$ neighbors in $E$ pay above $1 + T\/a$ by reversing the edge, and the other neighbors pay above $v$.

Assume there is no independent $I subset E$ of mass above one with $\|N\(I\)inter E\|< 1$. Take $t$ to be the lesser of $c$ and the first value with $\|E inter { g lt.eq t }\|> 1$. Then at least two units of $E$ pay at least $t$. At least one unit of $E$ pays at least $u =\(a + T - b t\)\/a$. Indeed, if $t < c$, the set $E inter { g lt.eq t }$ is independent by (4), so its neighborhood in $E$ has mass at least one. Use (4) on edges directed toward it. For $t = c$ we have $u = c$ directly.

Let $K_0 = min\(K\,1\)$. We claim #formula("5", $display(integral g med gt.eq med mu + K_0 T\/a + max { ell\,\(1 - K_0\)M } .)$) The bound with $ell$ follows from $\|D\|gt.eq 2.2$ and the extra charge above one on the $K$ neighbors. For the other bound let $K lt.eq 1$ since otherwise it is immediate. Up to level $t$ the level sets have mass at least $2 + mu - K$ by including the neighbors of $z$ outside $E$. From $t$ up to $min\(u\,v\)$ they have at least $1 + mu - K$. From there to one they still have at least $mu$. Above one we count the $K$ high neighbors and at least $1 - K$ further mass when $u > 1$. This gives #formula("", $display(integral g med gt.eq med mu + K T\/a + t +\(1 - K\)\(min\(u\,v\)+\(u - 1\)_(+)\).)$) But $t + min\(u\,v\)+\(u - 1\)_(+) gt.eq M$. When $u lt.eq v$ minimize at $t = c$ since $a lt.eq b$. When $u gt.eq v$ the two affine pieces meet at $u = 1$ and their minimum there is $\(a + 2 T\)\/b$. This proves (5).

We have $ell lt.eq\(a + T\)\/\(b + 0.2\)< M$. Minimize the last two terms of (5) as a piecewise affine function of $K_0$. The bound is #formula("", $display(integral g gt.eq mu + min { M\,ell +\(T\/a\)\(1 - ell\/M\)} .)$) Both possibilities exceed $B$ by the calculation below. This contradiction gives an independent $I subset E$ of mass greater than one with $\|N\(I\)inter E\|< 1$. Therefore $\|Q\|gt.eq\|E\|-\|N\(I\)inter E\|> 2$, proving (1).

=== The numerical comparison
<ch-unequal-the-numerical-comparison>
For the first possibility, prove #formula("", $display(M - T + 0.2 > frac(p\(a + T\), b + 0.2) gt.eq p ell .)$) For $M =\(a + 2 T\)\/b$ use $M - T =\(a + p T\)\/b$. For $M = 2\(a + T\)\/\(a + b\)$ the comparison is affine in $T$, so check $0\,b - a$. At zero use $a lt.eq b\,p lt.eq 1$. At $b - a$ we have #formula("", $display(M - T = p - frac(a\(p - a\), a + b) gt.eq p -\(3 - 2 sqrt(2)\)> p - 0.2\,)$) by maximizing $a\(1 - a\)\/\(1 + a\)$.

For the second possibility the desired inequality is #formula("", $display(ell\(T\/M - a\(b - 1\)\)< q T + 0.2 a .)$) It is enough to prove it at $ell =\(a + T\)\/\(b + 0.2\)$, since it holds at zero. Equivalently #formula("6", $display(frac(\(a + T\)T, M) - T { q\(b + 0.2\)+ a\(b - 1\)} < 0.2 a\(b + 0.2\)+ a^2\(b - 1\).)$) When $M = 2\(a + T\)\/\(a + b\)$, the left side is $T\(1.7 a - 0.5 b - 0.2\)$. At $T = b - a$ the difference of right and left equals #formula("", $display(a^2\(b + 0.7\)-\(2 b + 0.16\)a + 0.5 b^2 + 0.2 b > 0 .)$) Indeed $\(b + 0.7\)\(0.5 b^2 + 0.2 b\)-\(b + 0.08\)^2 = 0.5 b^3 - 0.45 b^2 - 0.02 b - 0.0064$ is positive for $b gt.eq 1$. The endpoint $T = 0$ is immediate.

When $M =\(a + 2 T\)\/b$ we have $T lt.eq\(b - a\)\/2$. Then the left side of (6) is at most #formula("", $display(T\(1.2 a - 0.5 b - 0.2\)+ a\(b - a\)\/4)$) by $T\(a + T\)\/\(a + 2 T\)= T\/2 + a\/4 - a^2\/\(4\(a + 2 T\)\)$. At the top endpoint this bound agrees with the previous case. At zero it suffices that $a gt.eq 1\/6$, since then $\(b - a\)\/4 < 0.2\(b + 0.2\)+ a\(b - 1\)$ for $1 lt.eq b lt.eq 2$. When $a lt.eq 1\/6$ instead use $\(a + T\)\/M lt.eq b$ in (6). The left side is then at most $T\(1.2 a - 0.2\)lt.eq 0$. This finishes the price lemma. $square.stroked.tiny$

== The tree consequence
<ch-unequal-the-tree-consequence>
#strong[Proposition.] Fix $0 < e lt.eq 0.01$ and $delta > 0$. Suppose a two-coloring on $\(4.2 + e + o\(1\)\)k$ vertices has red minimum degree at least $1.2 + delta$ and a positive density of ordered red edges whose endpoint degrees are at least $3 + delta\,med 2.2 + delta$ respectively. For sufficiently large $k$, every tree of parts $k\,2 k$ has a monochromatic copy.

#strong[Proof.] Suppose there is an avoiding sequence. By #link(<ch-rectangle>)[the rectangle theorem] no subsequence has a monochromatic rectangle up to negligible errors with sides of masses above one and sum above $3.2$. Within fixed margins this prohibition also holds for sufficiently small fixed positive density of errors, by a diagonal argument. In particular we can use it on any almost empty cut after passing to the actual marked graph of #link(<ch-pivot-a-local-embedding-criterion>)[the local criterion], since every unmarked edge of the color contributes to a total error $O\(rho k^2\)$. We detail the margins next.

Take $k'$ a multiple of five with $k'\/k arrow.r 1 + sigma$, for fixed $0 < sigma lt.double e\,delta$, with $\(4.2 + e\)\/\(1 + sigma\)> 4.2 + e\/2$. For the price lemma measure mass in units of $k'$. Choose $w lt.double sigma$ and then $rho$ as small as needed for all rectangle tests. Use the tree partition and representative edge of §21. Pad the branch lists to restore total sizes $k'\,2 k'$ by adding singletons of the appropriate parts, which may be dropped after the test. The value of $b$ is just the $Y$ mass among actual $X$-first branches. For $b lt.eq 1$ use the endpoint of higher required degree to define $D$. For $b > 1$ use it to define $E$. Choose a nonrare edge in that order with nonexceptional endpoints. The class of these degree bounds has positive density even after discarding unmarked pairs and exceptional endpoints, taking $w$ also small compared with the given density.

The stripped red graph $G$ on $V'$ has mass above $4.2$, minimum degree at least $1.2$ and first sets of the two required sizes in these units. All losses can be made smaller than the initial margins. Any subset of mass $2.2$ has a matching of mass one across its red cut. Otherwise König\'s theorem supplies a cover of mass below one, leaving parts of masses at least $1.2\,1$ and sum above $3.2$ with no marked red edge across. In units of $k$ all three bounds are strict by fixed amounts because of the factor $1 + sigma$. This gives the forbidden rectangle.

If the price lemma gives a red placement, apply the local criterion after dropping the added singletons. The change of units rescales loads and capacities together. Otherwise take $I\,Q$ from (1). In the original coloring at most $O\(rho k^2\)$ red edges run from $I$ to $Q$. Clean this join to maximum red degree at most $rho^(1\/3) k$ at cost $O\(rho^(2\/3) k\)$, keeping the smaller set inside the larger. In particular the smaller set remains an almost blue clique. Choose a nonrare ordered blue edge inside it with nonexceptional endpoints, using the same partition. Repeat the truncation for this edge in blue. This gives new first sets $D'\,E'$ and a new marked graph. Intersect both $I\,Q$ with $D' inter E'$. This costs only $O\(w + rho^(1\/3)\)k$ more vertices, by the cleaned join and the truncation bounds for both endpoints.

Return to units of $k$. Denote the two surviving sets by $I'\,Q'$ and put $m =\(3 + sigma\/4 -\|Q'\|\)_(+)$. We have #formula("", $display(\|I'\|> 1 + sigma\/2\,quad\|Q'\|> 2 + sigma\,quad m lt.eq b_(*) = k' / k b\,#h(2em)\|Q'\|> 3 + sigma\/4 - b_(*) .)$) Indeed if $b lt.eq 1$ this follows by multiplying $3 - b$ by $k'\/k$ before subtracting the small losses. For $b > 1$ the second size bound suffices. If $m > 0$, a blue matching of mass at least $m$ crosses $Q'$ in the new graph. Removing a cover of cost less than $m$ would leave on the inside mass greater than $2\|Q'\|- 3 - sigma\/4 > 1$, and on the outside at least the order of the new graph minus $3 + sigma\/4$, above $1.2$. The sum would exceed $3.2$ by a fixed amount, again contradicting the rectangle theorem.

Use a fraction $m\/b_(*)$ of the $X$-first branches on these matched edges, placing $X$ in $Q'$ and $Y$ outside, by the uniform probability distribution on a matching of mass $m$. Take the fraction to be zero for $m = 0$. The outside load is exactly $m$. The inside charge is at most $m$ since $a lt.eq b$ even after counting the dummy singleton $X$ vertices in $a$. Place the remaining $X$ in $I'$ and the remaining $Y$ in $Q'$. All vertex capacities can be respected. Indeed even counting the matched charge on $Q'$ against $I'$ the total $X$ mass is at most one. The remaining $Y$ load takes the total inside $Q'$ to at most $3 - m lt.eq\|Q'\|- sigma\/4$.

One must account for the fact that $I'$ to $Q'$ is only almost complete. For this last step we use fixed slack as follows.

After charging the matching, distribute all remaining $X$ proportionally to unused capacities in $I'$. Subtract these expected loads too. Each such vertex of $I'$ misses at most $rho^(1\/3) + sqrt(rho)$ of $Q'$ in the actual marked blue graph, since only nonexceptional vertices remain. Conditional on each choice for $X$, distribute the $Y$ positions proportionally to remaining capacities at its neighbors in $Q'$. The accessible capacities total more than the entire remaining $Y$ demand by the fixed slack. Thus the expected charge at each vertex is within its capacity. A singleton may omit the unused position. All first-set constraints hold since $I'\,Q'$ belong to both first sets, and every transferred branch is $X$-first. The local criterion gives a blue embedding, proving the proposition. $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[19 #h(6pt) / #h(6pt) COMBINE]
#v(-3pt)
= Allocating the two families when $a < b < 1$
<ch-combine>
== The price inequality
<ch-combine-the-price-inequality>
We work in the graph of #link(<ch-levels>)[§17] with the same $epsilon.alt\,delta$, independent-set expansion and empty-cut condition. Take equal atoms of mass $1\/k'$ with $k'$ divisible by five. Use the two families of #link(<ch-dominant>)[§15] with #formula("", $display(0 < a < b < 1\,quad p = 2 - b\,quad q = 1 - a\,quad alpha = a\/b\,quad beta = q\/p .)$) Let $\|D\|gt.eq 2.2$ and $e =\|E\|gt.eq 2 + 2 delta$. We may restrict $D$ to mass $2.2$ and we may take $e lt.eq 2.2$. A unit matching crosses $E$, and in fact its crossing mass is at least $3 - e + 2 delta$ by (3) of §15. Let $P$ be the minimum cost for the $Y$-first family starting in $D$ using three positions as in §17, and let #formula("", $display(L = min_(i in E\,med i j in G)\(a lambda_i + b lambda_j\).)$) We claim #formula("1", $display(B = integral lambda gt.eq P + L)$) for every nonnegative price vector. Thus the families can be placed simultaneously. There is no hypothesis on how $D$ meets $E$.

If $P = 0$, average the bound on $L$ along a unit matching across $E$, using $a\,b lt.eq 1$. If $L = 0$, use (4) of §17, since $p lt.eq 2$, $q +\(p - H - 2 q\)_(+) lt.eq 1$ and $B - 2 u gt.eq Z$ in that formula. Hence suppose both costs are positive.

== Paying for the low prices
<ch-combine-paying-for-the-low-prices>
Here and in each normalization with $L = a + b + Delta_X$, $Delta_X gt.eq 0$, put $g =\(lambda - 1\)_(+)$, $F\(t\)=\|{ lambda gt.eq t }\|$. Let $1 - ell$ be the lesser of one and the first price at which more than one unit in $E$ has accumulated from below. For every vertex $i$ put #formula("", $display(r_i = max_(j in N\(i\))\(1 - lambda_j\)_(+))$) with empty maximum zero. Define $g'$ by subtracting $\(r_i - ell\)_(+)$ on $E$ only. At any point in $E$ with $r_i > 0$, the edge inequality gives $a g_i gt.eq Delta_X + b r_i$. In particular $g' gt.eq 0$ and whenever a price is reduced, #formula("2", $display(g'_i gt.eq Delta_X\/a + ell\/alpha .)$)

For $0 < t < 1 - ell$ set $I_t = E inter { lambda < t }$ and $A_t = E inter N\({ lambda < t }\)$. Then #formula("3", $display(F\(t\)+\|A_t\|gt.eq 3\,#h(2em) A_t subset.eq { lambda gt.eq 1 +\(1 - t\)\/alpha } .)$) Indeed if $\|I_t\|< delta$, delete from the crossing matching the edges starting there. Each remaining edge has exterior endpoint at price at least $t$ or inside endpoint in $A_t$. Adding $e -\|I_t\|$ gives the claim. Otherwise $I_t$ is independent of mass at most one. Its interior neighbors belong to $A_t$, its exterior ones cost above one and it has at least $1 +\|I_t\|$ neighbors by mass. This proves (3). Integrating gives #formula("4", $display(integral_0^(1 - ell) F\(t\)thin d t gt.eq 3\(1 - ell\)- integral\(g - g'\)\,)$) since $i in A_t$ exactly when $i in E$ and $r_i > 1 - t$.

If $ell > 0$, take mass $2.2$ denoted by $S$ among the neighbors of the independent set $E inter { lambda lt.eq 1 - ell }$ of mass greater than one. By the edge inequality and (2), #formula("5", $display(g' gt.eq Delta_X\/b + alpha ell quad upright("on ") S .)$)

== When the $X$-first average cost is larger
<ch-combine-when-the-x-first-average-cost-is-larger>
Suppose $L\/\(a + b\)gt.eq P\/\(p + q\)$. Normalize $P = p + q$ so $Delta_X gt.eq 0$. If $ell = 0$, then on each edge $i in E\,med i j in G$ we still have $a g'_i + b g'_j gt.eq Delta_X$. This holds before reduction by $lambda lt.eq 1 + g$, and any reduced endpoint suffices by itself by (2). Average on a unit matching across $E$ and use (4).

Let $ell > 0$, $x =\|D inter S\|$, $y =\(x - 1.4 + delta\)_(+)$. Let $1 - v$ be the first price attaining mass $delta$ from below on $D$, clipped to $\[1 - ell\,1\]$. Below $1 - v$ in the interval $\(1 - ell\,1\)$, we have $F\(t\)gt.eq 2.2 - delta + 2.2 - x gt.eq 3 - y$. In the rest of this interval $F\(t\)gt.eq 2.2$. Thus by (4) we need only show #formula("6", $display(integral g' gt.eq Delta_X + y\(ell - v\)+ 0.8 v .)$)

If $v > 0$, the set in $D$ paying at most $1 - v$ has mass at least $delta$. It is independent and its neighbors pay $g gt.eq p v\/q gt.eq v$ by (2) of §17. The reduced prices still satisfy $g' gt.eq v$ there by (2). Select one unit of these neighbors and then $b$ mass of $S$ disjointly. By (5), $integral g' gt.eq v + Delta_X$. The same bound holds when $v = 0$ using $S$ alone.

Every vertex of $D inter S$ can also start on an edge toward the cheap set in $E$, so $g' gt.eq beta ell$ there, again including reduced points. Reserving $b$ units of $S$ for the $Delta_X$ charge and counting also their $alpha ell$ contribution gives #formula("", $display(integral g' gt.eq Delta_X + C ell\,#h(2em) C = 2.2 alpha +\(x - b\)_(+)\(beta - alpha\)_(+) gt.eq a +\(x - b\)beta = 1 -\(2 - x\)beta .)$) Indeed for $x > b$ one can use $x alpha lt.eq 2.2 alpha$. For $x gt.eq 2$ we have $C gt.eq 1$, enough for (6). For $y = 0$ the first bound suffices. Otherwise $x < 2$, $0 < y < 0.6 + delta$ and $C gt.eq x - 1 = y + 0.4 - delta$. With $t = v\/ell$ we need #formula("", $display(max\(C\,t\)gt.eq y\(1 - t\)+ 0.8 t .)$) For $C < 1$ it suffices to check the kink $t = C$, where the difference is at least $y^2 -\(0.4 + delta\)y + 0.08 - 0.2 delta > 0$. This proves (6) and (1).

== When the $Y$-first average cost is larger
<ch-combine-when-the-y-first-average-cost-is-larger>
If $alpha lt.eq 1\/2$, then $q lt.eq p lt.eq 2 q$, and (1) follows from the single-family theorem (1) of §17, since $P + L lt.eq 3 P\/\(p + q\)$. In the remainder suppose $alpha > 1\/2$ and normalize $L = a + b$, so $Delta_X = 0$ and $Delta = P - p - q > 0$. Write $H$ for the singleton mass in the $Y$-first family and $u$ for the first price attaining $delta$ mass from below in $D$.

=== When $u lt.eq 1$
<ch-combine-when-ule1>
If $H gt.eq p - 2 q$, set the singletons aside. The remaining family has minimum cost at least $p - H + q + Delta$ since the singletons can be placed at unit price or less. Its first mass is positive as $q > 0$, and $p - H lt.eq 2 q$. Both orientations are covered by §17. Hence $B gt.eq 3 + 3 Delta\/\(p - H + q\)gt.eq 3 + Delta$ as required.

Otherwise $p - H > 2 q$. The set $D inter { lambda lt.eq 1 }$ has mass at least $delta$ and is independent, since $P > p + q$. At every neighbor $j$ of this set, #formula("", $display(q g_j gt.eq Delta + q r_j .)$) Indeed start at the given cheap vertex and send all opposite vertices to $j$ and remaining first vertices to its cheapest neighbor, as in (2) of §17. There are at least $q$ units of remaining first vertices, and $j$ has a neighbor at price at most one. Thus $g'_j gt.eq Delta\/q$ on mass at least one. Where such a neighbor also belongs to $S$ we have $r_j gt.eq ell$, so $g'_j gt.eq Delta\/q + ell$. Consequently by (5) we have $integral g' gt.eq Delta + 2.2 alpha ell$, including the case $ell = 0$ without $S$. This pays $Delta$ and the possible loss $0.8 ell$ on the last interval in (4), proving (1).

=== When $u > 1$
<ch-combine-when-u1>
Use (3) and (4) of §17 with its matching $M$ and $Z = integral_M z_j$. Put $nu = 2 - 1\/alpha in\(0\,1\)$. Then $p - 2 q = 2 a - b = a nu$, so #formula("", $display(P lt.eq p u + q\(B - 2 u\)+ a nu Z .)$) It suffices that $L lt.eq b u + a\(B - 2 u\)- a nu Z$, equivalently #formula("7", $display(B gt.eq 3 + nu\(u - 1 + Z\).)$)

Here are the charges to the levels above one. At every level $w$ in $\(1\,u\]$ reserve $nu$ of the at least $2.2 - delta$ units present. At $w > u$ reserve $nu m\(w\)$, where $m\(w\)=\|{ j : z_j > w - u }\|_M$. Whenever $m\(w\)> 0$, we have $F\(w\)gt.eq 1 + m\(w\)$ by (3) of §17. The total reserved contribution is $nu\(u - 1 + Z\)$.

For $0 < t < 1$ the deficit $\(3 - F\(t\)\)_(+)$ is at most $0.8 + delta$ since $u > 1$. If $t < 1 - ell$, charge this deficit to $w = 1 +\(1 - t\)\/alpha$, where by (3) there is at least this much mass. Per unit of $w$ this costs $alpha\(3 - F\(t\)\)_(+) < 1$. It fits, since wherever there is a positive reservation the remaining mass is at least one.

If $t > 1 - ell$, use instead $w = 1 + alpha\(1 - t\)$, where $F\(w\)gt.eq 2.2$ by (5). This costs at most $\(0.8 + delta\)\/alpha$ per unit of $w$, which fits since $2.2 - nu = 0.2 + 1\/alpha$. The two ranges of $w$ are disjoint up to endpoints. Thus all deficits are paid in addition to the reservations. This proves (7) and concludes the proof of (1). $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[20 #h(6pt) / #h(6pt) SMALLB]
#v(-3pt)
= Smaller opposite mass in the first family
<ch-smallb>
== An allocation with the degree-sum assumption
<ch-smallb-an-allocation-with-the-degree-sum-assumption>
Let $D$ be the first set for the $Y$-first branches with $Y\,X$ masses $p = 2 - b\,q = 1 - a$. The $X$-first branches have masses $a\,b$ in $X\,Y$ and first set $E$. Assume

- $0 < a lt.eq b lt.eq 1$,
- $1 lt.eq m lt.eq 2$, minimum degree at least $m$ and $\|D\|gt.eq d = 4 - m$, $\|E\|gt.eq 2$, $\|D union E\|gt.eq 3$,
- a matching of mass at least $3 -\|D\|$ across $D$, and every independent subset of $E$ of mass greater than one has neighborhood of mass at least two.

Then there is a fractional placement as in #link(<ch-prices>)[the price lemma]. For the $X$-first family we need just two positions.

Use nonnegative prices $g$, normalized to have minimum zero on the union, by the argument before (2) of #link(<ch-savings>)[§4]. Denote by $P$ the minimum cost of the $Y$-first family with three positions, and by $L$ that of the $X$-first family with two. Put $B = integral g$.

=== A zero in D
<ch-smallb-a-zero-in-d>
We give the adjustment to the price floors in #link(<ch-savings-when-the-other-family-can-start-for-free>)[§4]. Write $v$ for the least price on the neighborhood of a zero in $D$. Thus $P lt.eq q v$. For $L = 0$ this suffices. Otherwise scale $L = a + b$ and take $alpha = a\/b$, $h = 1 + 1\/alpha$. We seek $B gt.eq a + b + q v$.

For $v lt.eq 1$ we need only $B gt.eq 2$. In (5) of §4 take the two functions equal to the identity. The empty case gives $\|E\|gt.eq 2$, the small case gives $\|E\|- 1 + m gt.eq 2$, and the large one gives $2\(1 + alpha\)gt.eq 2$. No matching is needed there. For $v gt.eq h$ use $B gt.eq v$. For the intermediate range use the same two price floors, now with $\|E\|$ in place of the large degree, and a total mass two of neighbors of the independent set for the second floor. At $v_0 = 1$ the first floor gives $\|E\|- 1 + m gt.eq 2$ and at $v_0 = h$ the mass on the chosen neighborhood suffices. For $v_1 lt.eq 1 + alpha$ the second floor gives $2\(1 + alpha\)gt.eq 1 + b + q alpha$ by summing over the inside and outside neighbors. At $h$ again the chosen neighborhood suffices. The interpolation proves $B gt.eq P + L$.

=== A zero in E
<ch-smallb-a-zero-in-e>
We may now scale so that the minimum on $D$ is one. Write $i in D$ for a minimizer, $z in E$ for a zero, $A = N\(i\)$ and $Z = N\(z\)$. Set #formula("", $display(L = b v\,quad V = v - 1\,quad gamma = a\/b\,quad h = m - 1\,quad k_1 = 2 - m\,quad C = min\(k_1\,1\/\(1 + gamma\)\).)$) Assume for contradiction $B < P + L$. If $q = 0$ then $a = b = 1$, $P = p = 1$ and $g gt.eq v$ on $Z$. Thus $B gt.eq d + m\(V\)_(+) gt.eq 1 + v$. Hence take $q > 0$ and write #formula("", $display(P = p + q x\,quad t = q\/p\,quad T = t x\,quad tau = p - q\,quad eta = b - a .)$) Here $tau = 1 - eta > 0$ and $0 < t < 1$.

First $V > 0$. Indeed the case $a = b = 0$ of (1) of §4 gives a pure $Y$-first placement for total $Y\,X$ masses $2\,1$. For $\|D\|> 3$ crop $D$ to mass three. For smaller $D$ we have $\|D\|+ m gt.eq 4$ as required. When $b > 2 a$ augment the $Y$-first family with $2 q - p$ singleton $Y$ vertices by weight. Rescaling the pure bound gives $P +\(2 q - p\)lt.eq q B$. Therefore #formula("", $display(b v > a B + b - 2 a gt.eq b)$) as $B gt.eq d gt.eq 2$. When $b lt.eq 2 a$, augment instead with $X$ leaves to raise $q$ to $p\/2$, using any $Y$-first branch and splitting its weight if needed. Extra leaves at the root do not constrain an original placement any less. We obtain $P lt.eq p B\/2$, whence $v > B\/2 gt.eq 1$.

Subtract one on $D$ and write $G = g - upright(bold(1))_D gt.eq 0$. From the choices at $i\,z$ and the reverse edge from $Z inter D$ to $z$ we get #formula("", $display(G\|_A gt.eq x - 1\,#h(2em) G\|_Z gt.eq W := max\(V\,min\(1 + V\,T\)\).)$) Indeed $g gt.eq v$ throughout $Z$, and $g gt.eq 1 + T$ in $Z inter D$. If $T lt.eq 1$ then $B gt.eq d + m max\(V\,T\)gt.eq 2 + p T + b V = P + L$. For the last inequality use $m gt.eq b$, $p + b = 2$, $d - 2 = 2 - m$ and $0 lt.eq T lt.eq 1$, or just $d + m V gt.eq 2 + b V$ if $T < 0$. Thus $T > 1$.

=== A price quantile on E
<ch-smallb-a-price-quantile-on-e>
Use either $M = A$ with $R = x - 1$, or $M = Z$ with $R = W$. Suppose $R gt.eq V > gamma$. Let #formula("", $display(r = min (frac(v, 1 + gamma) \, med min { s : \| E inter { g lt.eq s } \| > 1 })\,#h(2em) Q =\(r - 1\)_(+) .)$) Assume $G gt.eq R + Q$ on $M inter E$. Then #formula("1", $display(B gt.eq d + m R + C\(V - gamma\).)$) Indeed trim $M$ to mass $m$. A unit of $E$ pays $G gt.eq Q$. If $r = v\/\(1 + gamma\)$ this supplies the extra charge directly. Otherwise the low set in $E$ up to $r$ is independent, of mass above one. Two units of neighbors have $G gt.eq v - gamma r - 1 gt.eq V - gamma - gamma Q = : J$. Charge $R$ on $M$, then $J$ on $k_1 = 2 - m$ units of these neighbors outside $M$, and finally $Q$ on at least $1 - k_1$ units of the original unit in $E$, avoiding the last charge. Overlap with $M$ is allowed here by hypothesis. Minimizing $k_1 J +\(1 - k_1\)Q$ at the endpoints of $0 lt.eq Q lt.eq\(V - gamma\)\/\(1 + gamma\)$ proves (1).

Write #formula("", $display(F = P + L - d - m\(x - 1\)= b\(V - gamma x\)- h\(x - 2\).)$) When $x - 1 gt.eq W$ we have $x > 2$. Under failure, $F > 0$, hence $V > gamma x > gamma$. On $A inter E$ we have $G gt.eq V\/gamma - 1$ by using the edge to $i$. This exceeds or equals $x - 1 + F\/a$. Thus $Q < F$ or the charge of $Q$ on one unit of $E$ immediately pays the deficit, even if overlapping $A$. Formula (1) applies with $M = A$. We need to prove #formula("2", $display(F lt.eq C\(V - gamma\).)$) We repeatedly use $C > eta - h$: the term $k_1$ gives $1 - eta > 0$ in the difference, and $1\/\(1 + gamma\)> 1 - gamma gt.eq eta$.

=== The range b at most twice a
<ch-smallb-the-range-b-at-most-twice-a>
Here $t lt.eq 1\/2$, so $T > 1$ implies $x > 2$ and $x - 1 > T$. For $V lt.eq x - 1$ we have $W lt.eq x - 1$. Check (2) on $gamma x lt.eq V lt.eq x - 1$ by affinity. At $gamma x$ it is immediate, and at the other endpoint use #formula("", $display(F =\(eta - h\)\(x - 2\)+ b - 2 a lt.eq C\(x - 1 - gamma\).)$)

For $V > x - 1$ we have $W = V$. The new deficit $F' = P + L - d - m V$ is nonincreasing in $V$. Its value at $x - 1$ is at most both $C\(x - 1 - gamma\)$ and $eta\(x - 2\)$. Under failure $F' > 0$. On $Z inter E$ we have $G gt.eq v\/gamma - 1$ by using the edge to $z$. The extra beyond $V$ is at least $eta\(x - 2\)gt.eq F'$, so $Q < F'$ as before. Use (1) with $M = Z$ to contradict $F' lt.eq C\(V - gamma\)$.

=== The range b greater than twice a
<ch-smallb-the-range-b-greater-than-twice-a>
Now $0 < gamma < 1\/2$, $t > 1\/2$ and we put $x_(*) = p\/tau = 1\/\(1 - t\)> 2$, $T_(*) = q\/tau$.

Suppose first $x - 1 gt.eq W$. For (2) compare the two affine functions from $V = gamma x$ up to the largest allowed $V$ at fixed $x$. At the lower endpoint it is immediate. When $x gt.eq x_(*)$ the upper endpoint is $V = x - 1$. There $F =\(eta - h\)\(x - 2\)+ b - 2 a$. For the coefficient $1\/\(1 + gamma\)$ it suffices to check at $x = 2$, by the slope comparison. Indeed $b - 2 a = b\(1 - 2 gamma\)lt.eq\(1 - gamma\)\/\(1 + gamma\)$. For $k_1$ check at $x = x_(*)$, where #formula("", $display(F = k_1\(b - 2 a\)\/tau\,#h(2em) V = q\/tau\,#h(2em) q - gamma tau = b - 2 a + tau\(1 - gamma\)> b - 2 a .)$) When $x < x_(*)$ we have $T > x - 1$, so the upper endpoint is $V = x - 2$. Now $F =\(eta - h\)\(x - 2\)- 2 a$. Use $x - 2 gt.eq gamma x > 2 gamma$ and #formula("", $display(C\(V - gamma\)- F =\(C - eta + h\)\(x - 2\)+ 2 a - C gamma gt.eq gamma\(C + 2 a + 2 h\)> 0 .)$) This finishes (2). In particular at any boundary point $W = x - 1$ the numerical bound $F lt.eq C\(V - gamma\)_(+)$ holds, also when $V lt.eq gamma x$.

When $W gt.eq x - 1$, (1) for $M = Z$ gives #formula("", $display(B gt.eq d + m W + C\(V - gamma\)_(+) .)$) Indeed for $V > gamma$ the required extra on $Z inter E$ is automatic since $G gt.eq v\/gamma - 1$, $W lt.eq v$ and $v\/gamma - 1 - v gt.eq V gt.eq Q$. For $V lt.eq gamma$ use the initial bound. It remains to check #formula("3", $display(f = 2 - m - p T + m W - b V + C\(V - gamma\)_(+) gt.eq 0 .)$) We already know this at the boundary $W = x - 1$.

- If $V gt.eq T$ then $W = V$ and (3) is nondecreasing in $V$. Reduce to $V = max\(T\,x - 1\)$. At $V = T$ we have $1 < T lt.eq T_(*)$ and $f = k_1\(1 - T\)+ C\(T - gamma\)$. Check $T = 1$ directly and $T = T_(*)$ by the boundary case.
- If $V lt.eq T - 1$ then $W = 1 + V$ and $f = 2 - q x +\(m - b\)V + C\(V - gamma\)_(+)$. For $x lt.eq 2$ this suffices, otherwise reduce to $V = x - 2$ on the boundary.
- If $T - 1 lt.eq V lt.eq T$ then $W = T$ and $1 < T lt.eq T_(*)$. Now $f = k_1\(1 - T\)+ b\(T - V\)+ C\(V - gamma\)_(+)$. At $V = T$ use the first case. For $V lt.eq gamma$ use $b\(T - gamma\)gt.eq T - 1$, by affine comparison at $1\,T_(*)$, the difference at the latter being $a q\/tau$. The only endpoint left is $V = T - 1 gt.eq gamma$. The comparison is affine in $T$ from $1 + gamma$ to $T_(*)$ when that interval is nonempty. At the first endpoint use $V = gamma$ and at the last use $W = x - 1$.

This proves (3), hence $B gt.eq P + L$ in all cases. $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[21 #h(6pt) / #h(6pt) PIVOT]
#v(-3pt)
= Edges supporting both hub families
<ch-pivot>
== A local embedding criterion
<ch-pivot-a-local-embedding-criterion>
Suppose the host has order $\(4.2 + e + o\(1\)\)k$ for fixed $0 < e lt.eq 0.01$. All degrees and set sizes here use $k$ as the unit of mass. We work in one color. Use the bounded hub decomposition of #link(<ch-highmin-a-decomposition-of-the-tree>)[§11], with the following choices. Leave at least two internal path vertices at each end of a long link and cut a block of eleven consecutive internal vertices with their off-path branches. As in #link(<ch-rectangle-hubs-and-reconnection>)[the rectangle proof], take a cheapest eligible block so the total cost is as small a fraction of $k$ as desired, by choosing the long-link threshold sufficiently large. First-set labels are now fixed by part. The $X$ hubs own the $Y$-first branches, and the $Y$ hubs own the $X$-first branches. The full masses of $X\,Y$ are $1\,2$ respectively. Ignore deleted vertices and hubs in testing the loads.

Here are the parameters in more detail. Choose any sufficiently small fixed $w > 0$ and then $rho > 0$ sufficiently small in terms of $w$. Use a bounded equitable partition and marked pairs as in #link(<ch-oneside-notation-and-a-partition>)[the one-sided proof] for both colors, strengthening the subset threshold to $rho^10 s$ while keeping the density lower bound $rho\/2$ and the discarded-edge allowance $O\(rho k^2\)$ in each color. This uses the same proof. On a pair of density at least $rho$ the two witnessing subsets have product at least $rho^20$ of the area and a density loss at least $rho\/2$. The energy increment per bad step is thus at least a constant times $rho^23$. Increase the fixed step budget and decrease the size of the successive cells accordingly. Choose the branch-size parameter $tau$ after the partition bound, small enough for #link(<ch-highmin-rounding-locations>)[the rounding step] and greed in the eligible sets there.

Use ordered edges $x y$ on marked pairs, with the original cell indices of both endpoints included in the #link(<ch-oneside-notation-and-a-partition>)[edge type]. We may designate any bounded list of classes of such edges before assigning types, including the class label also. As before declare a type rare if its density is below a sufficiently small fixed threshold, making the total number of rare edges at most $w^4 k^2$ per color. Call a vertex exceptional if it is a leftover, has more than $w k$ outgoing rare edges, or has more than $sqrt(rho) k$ edges of either color off its marked pairs. These vertices have total mass $O\(w^3 + sqrt(rho)\)$.

For a nonrare edge $x y$ with nonexceptional endpoints, form $V'\,D\,E$ by #link(<ch-highmin-a-representative-edge>)[the truncation] with these exceptional vertices and $x\,y$ omitted. Keep memberships only through actual edges on marked pairs from $x\,y$ respectively. Suppress counts below $w s$ and thin by a fraction $w$ as there. The total loss in vertices or in the two neighborhood memberships is $O\(w + sqrt(rho)\)$. Every surviving neighborhood count and every union count, if positive, has a saving of at least $w^2 s$ against the original count in the cell. For later rounding, the type records the original counts including unmarked edges. Work in the graph $G$ of actual marked edges on $V'$.

#strong[Criterion.] A fractional placement of all the branches as in #link(<ch-prices-allocation-lemma>)[§5] with first sets $D\,E$ implies an embedding of the whole tree in this color. In a branch with just two vertices the unused third location may be taken equal to the first. A singleton needs only its first location. No global minimum degree is required.

#strong[Proof.] Use the independent rounding in §11 and #link(<ch-online-application-to-tree-placements>)[the online slots]. There are finitely many cells, of size bounded below by a fixed positive fraction of $k$. The expectations of the total load and both first loads meet the same inequalities as there. The neighborhood savings, type error and rounding error leave the slot margin $w^2\/2$. Place the hub forest from the relation of edges of this type using #link(<ch-transfer>)[§6]. Allow a reserve of at most $w^3 s$ per cell in the rounding. The relation can avoid it initially by selecting the reserve randomly with sufficiently small constant density. For example, for each nonrare type the expected fraction of its edges lost is at most twice that density, and the count has bounded differences $O\(k\)$ per vertex, giving an exponential tail against losing half its edges. This works for all types simultaneously.

In the realized branches the root is in the first cell $I$, its children are in the second $J$, and subsequent vertices alternate between $J\,K$. The pairs $I J\,J K$ are marked. Each nonroot vertex lies in an eligible pool and hence has at least $rho^2 s$ neighbors in the opposite cell of $J\,K$ in the original graph. The cut endpoints are nonroots by the two-vertex buffers. To connect them we use that $I$ is joined by a marked pair to the cell of its owner, the latter being the cell of $x$ or $y$ by the type. Indeed a positive first load requires a positive expected load there, so this membership survived through a marked pair. Also the two owner cells form a marked pair.

There is therefore a walk of cells of length exactly twelve along marked pairs from one endpoint to the other, using the indicated opposite cell of $J\,K$ at the first step from each end. In detail, from an endpoint in $K$ go via $J\,I$ to the owner cell. From an endpoint in $J$ go via $K\,J\,I$. Cross between owner cells if necessary and reverse the route on the other end. This has length at most nine. Its parity is even, since these routes respect the two part labels of the tree and the endpoints are in the same part. Repeated cell labels cause no problem. Pad by backtracking on a marked pair after the first step.

Here is the reserve argument, fixing the order of constants. In each ordinary cell choose eleven disjoint reserve layers and a separate reserve for branches, each with size between $c s$ and $2 c s$ for $c = w^3\/50$. Require each layer to contain at least $c rho^2 s\/2$ neighbors of any vertex with at least $rho^2 s$ neighbors in that cell. Independent labels with probability $3 c\/2$ and exponential tails suffice. Every cell on the walk has a marked neighbor, so in its branch reserve and that of the neighbor we can peel to a pair of minimum degree $rho^2 s$ as in #link(<ch-highmin-realizing-each-tree>)[the eligible-pool proof]. Each side loses fewer than $rho^10 s$ vertices. Use a fixed such pair per walk cell. In each corresponding path layer suppress vertices seeing fewer than $rho^2 s$ eligible neighbors in the partner\'s branch reserve. This costs fewer than $rho^10 s$ vertices by the marked-pair condition.

Take the long-link threshold so large that all cut blocks and their branches in total have fewer than $c rho^2 s\/10$ vertices, uniformly in the allowed cell sizes. Thus even after previous uses of the reserve each end reaches more than $rho^10 s$ vertices in its first layer. From such a set the next reachable layer misses fewer than $rho^10 s$ of its available vertices. Propagate from both ends until the two reachable sets meet in the middle layer. The disjoint layers give a simple path. Attach each off-path branch using the chosen eligible reserve pair of its attachment cell. The degree bounds survive all previous uses. This realizes every cut and finishes the proof. $square.stroked.tiny$

== A two-color matching lemma
<ch-pivot-a-two-color-matching-lemma>
For a bipartite graph with parts $L\,R$, the rank of a subset of one part is the largest number of its vertices simultaneously matchable to the other part. Allow missing entries in a red--blue matrix with rows $L$ and columns $R$. Count vertices in this lemma, with no normalization.

#strong[Lemma.] Let $r\,t > 0$ with $\|L\|\,\|R\|gt.eq r + t$. Some row has red neighborhood of red rank plus number of missing entries at least $r$, or some column has blue neighborhood of blue rank plus number of missing entries at least $t$.

#strong[Proof.] Induct on the sum of the side sizes and suppose all these bounds fail. If all of $R$ is matchable in red, every row has red degree plus missing count below $r$, hence blue degree above $t$. Every set of at most $ceil.l t ceil.r$ rows can then be matched greedily in blue. Thus every column has blue degree plus missing count below $t$. Counting entries gives #formula("", $display(\|L\|\|R\|< r\|L\|+ t\|R\|lt.eq\|L\|\|R\|.)$) The case where all of $L$ is matchable in blue is symmetric.

Otherwise choose $C subset R$ of maximum red Hall deficiency $\|C\|-\|U\|> 0$, with $U = N_R\(C\)$ its red neighbors in $L$. Choose $B subset L$ of maximum blue deficiency $\|B\|-\|Q\|> 0$, with blue neighbors $Q subset R$. Write $A = L\\U$, $F = R\\Q$, $a =\|A\|\,f =\|F\|$. By maximality of the deficiency, $R\\C$ is matchable in red into $A$, by applying Hall to subsets adjoined to $C$. Thus every row of $A$ again has blue degree above $t$, since its red neighbors are outside $C$. Similarly every column of $F$ has red degree above $r$. As $A times C$ has only blue and missing entries, we obtain $a < t$. Indeed a column of $C$ can match its blue neighbors in $A$ up to size $ceil.l t ceil.r$, and missing entries also count in the test. Likewise $f < r$.

Restrict to $\(B\\A\)times\(C\\F\)$. Any restricted red matching into the red neighbors of a row can be extended using all columns of $F$ seen in red by that row, up to size $ceil.l r ceil.r$. Those columns have red degree above $r$ in the original matrix, and $B times F$ has no blue entries. Therefore the restricted red rank plus restricted missing count is below $r - f$. Each lost column of $F$ not used in the extension was already missing in that row, since reaching $ceil.l r ceil.r$ is impossible. The blue threshold becomes $t - a$ by the same argument. But #formula("", $display(\|B\\A\|gt.eq\|B\|- a >\|R\|- f - a\,#h(2em)\|C\\F\|gt.eq\|C\|- f >\|L\|- a - f .)$) At least one of $A\,F$ is nonempty, since otherwise the two positive deficiencies would give opposite strict size inequalities. Induction gives a contradiction. $square.stroked.tiny$

== An application at a single vertex
<ch-pivot-an-application-at-a-single-vertex>
#strong[Proposition.] Fix $0 < zeta lt.eq 0.1$. Suppose a positive mass of vertices have both degrees at least $2 + zeta$. If the limiting mass $H$ of singleton $Y$-first branches is at least $1 - zeta\/8$, the given tree has a monochromatic copy for all sufficiently large $k$. In particular this applies when at least $\(1 - zeta\/8\)k$ leaves in $Y$ are incident with a bounded number of vertices. Include these parents among the initial marked vertices. No bound is needed on the other host degrees.

Here one can compute $H$ using the bounded decomposition in the criterion, with cut cost chosen sufficiently small in terms of $zeta$. For the stated special case a bounded number of the counted leaves could themselves be hubs and the cost of cut vertices can be absorbed by the slack.

Choose $w$ sufficiently small compared with $zeta$ and the mass of the specified vertices. Use both colors in the criterion. Take a nonexceptional such vertex $x$ and let $L\,R$ be its red and blue neighborhoods, omitting exceptional vertices, unmarked incidences at $x$ and outgoing rare pairs from $x$. Then $\|L\|\,\|R\|> 2 + 0.9 zeta$. In the cross matrix omit edges not on marked pairs of their respective colors. Each row or column loses at most $sqrt(rho)$ in mass.

Apply the lemma with both thresholds $\(1 + 0.4 zeta\)k$. After swapping colors there is a row $y in L$ whose red neighbors in $R$ have a red matching into $L$ of mass at least $1 + 0.3 zeta$. The ordered edge $x y$ has a nonrare type. After its truncations, the first set $D$ still has mass above two. The matching retains mass $m > 1 + 0.2 zeta$ from $D$ to $E\\D$ on actual marked red pairs. This uses only the $O\(w + sqrt(rho)\)$ losses, including ignored memberships at $y$.

Normalize the matching to a probability distribution. For each branch except the singleton $Y$ leaves, put its $X$ part on the exterior endpoint of a sampled edge and its $Y$ part on the endpoint in $D$. The former total is at most one and the latter at most $2 - H + o\(1\)$, both below $m$. These expected loads fit. All singleton $Y$ leaves may now use the remaining capacity in $D$, since no $X$ uses that set and its mass exceeds two. Apply the local criterion. $square.stroked.tiny$

#pagebreak(weak:true)
#set par(leading: .53em, spacing: .87em)
#small(tint:ocean)[22 #h(6pt) / #h(6pt) PREFIX]
#v(-3pt)
= Prioritizing low prices on the matching
<ch-prefix>
== A more general expansion lemma
<ch-prefix-a-more-general-expansion-lemma>
In #link(<ch-mixed-a-minimum-over-both-colors>)[the minimum argument], it suffices that the branch sum #formula("", $display(T = sum_(upright("branches")) max\(f - 1\,g\)\/k)$) is at least one. As in #link(<ch-exterior>)[§24], $f\,g$ count vertices of the branch in its root part and its other part. Include the padding singletons, which cost zero in this sum. In particular the conclusion holds for all $a lt.eq b$ and for all $H_0 lt.eq a$, where $H_0$ denotes the $Y$-first singleton mass. As before $a\,b$ denote $X\,Y$ masses on the $X$-first branches.

#strong[Proof.] For $b gt.eq 1$ this is already §9. Take $b < 1$ in the rest of the proof. Use exactly the minimizing counterexample of #link(<ch-mixed>)[§9], including the change to the blue graph. The first bound of (1) there still holds since $T gt.eq 1$. In the current graph put #formula("", $display(i =\|I\|\,quad t = 1 - i\,quad R = Q\\I\,quad W = V\\Q\,quad h =\(3 -\|Q\|\)_(+) .)$) When $h = 0$ the placement from §9 uses no crossing and works unaltered. We may assume $h > 0$. Then #formula("1", $display(t + h lt.eq 0.8\,quad\|R\|= 2 + t - h\,#h(2em)\|W\|= n' - 3 + h\,\
theta gt.eq n' -\|Q\|- i - 0.05 gt.eq 0.15 + t + h .)$) Here $n' > 4.2$ is the current host mass and $theta < 1$ is the minimum chosen in the red graph. We idealize the join from $I$ to $Q$ in the flexible assignments alone, including diagonal pairs. All other edges must be actual marked blue edges. As before a matching of mass $H = h + 0.2$ runs from $Q$ to $W$.

We use price separation, allowing the matching to depend on the nonnegative prices $lambda$. Put $r = min_Q lambda$ and $v_0 = min_I lambda$. Subtract $v_0$ on $I$, $r$ on $R$ and zero on $W$, obtaining nonnegative prices $mu$. Choose a matching of mass $H$ as follows. Give first priority to sources in $I$, then to sources in $R$ in increasing order of $mu$, breaking ties arbitrarily. For each prefix $I union J$ the matched mass from the prefix is #formula("2", $display(c = min { H\,nu\(I union J\,W\)} .)$) Indeed with equal atom sizes one can successively augment in the order of the sources. Adding a new source to the processed set increases maximum matching size by at most one. If it does, an augmenting path starts from that source and preserves all previously matched sources. Stop at the quota, cutting the last augmentation fractionally if needed. All vertex masses here are multiples of $1\/k'$. An ordinary matching suffices before truncating to the quota, by the integral flow theorem.

Write $v$ for the matched mass from $I$, $w = H - v$ and put $rho =\(a - b\)_(+)$, $s = 1 + b - a$. Then $s$ and $3 - s$ are the opposite and first masses of the two families combined. Each is at most $2 + rho$. The sum $M$ of the smaller part masses of the individual branches is at most $min\(1\,s\)= 1 - rho$. Set #formula("", $display(C = min (t \, frac(0.2, 1 + 2 rho) \, frac(w, 2 + rho) \, h / s)\,#h(2em) x = (frac(t - rho, 1 - rho) - C)_(+)\,#h(2em) z = frac(h - s C, T) .)$) Here $rho < 1$, since $s = 0$ would give only singleton branches and $T = 0$. We have $C + x lt.eq t$, $z lt.eq h$ and $C + x + z lt.eq 0.8$.

Take the following fractions of each original branch.

+ For fraction $C$ put its whole root part on the endpoint in $R$ and opposite part in $W$, sampling proportionally on a portion of matching of mass $\(2 + rho\)C$ with source in $R$. Each of the two loads fits.
+ For fraction $z$ use the #link(<ch-exterior-moving-non-singleton-branches>)[exterior move] on a disjoint portion of the matching. It requires matching mass $T z = h - s C lt.eq H -\(2 + rho\)C$, since $\(2 + rho - s\)C lt.eq\(1 + 2 rho\)C lt.eq 0.2$. Ignore the zero-cost singletons in this step. If $f > g > 0$ and the inside endpoint is in $I$, leave the root free in $Q$. If it is in $R$, require the root in $I$. These roots will be assigned at the end. The fixed inside load and compulsory roots in $I$ together charge $I$ at most the smaller part of each transferred branch, as in the exterior proof.
+ Fraction $x$ is to use one edge off $I$, first part in $R$. We justify its price below.
+ Put the smaller part of every remaining branch in $I$ and the rest in $Q$, choosing either side for ties. This includes the singletons set aside in step 2, which need just $Q$.

These prescriptions make the outside load at least $h$, hence the total load in $Q$ at most $\|Q\|$. The fixed and compulsory $I$ load together is at most $\(1 - C - x\)M lt.eq i$. Any additional flexible position may use the whole of $Q$. Thus in the idealized join we may use cheapest positions for the flexible assignments. Adding back the baseline charges $v_0\,r$ will cost at most $i v_0 +\|R\|r$. It remains to pay for the fixed choices in prices $mu$.

== Checking the low prefixes
<ch-prefix-checking-the-low-prefixes>
Use the residual capacities after paying for the fixed matching endpoints in steps 1 and 2. Write $bar.v.double dot.op bar.v.double$ for residual mass. If $x = 0$ there is nothing further to prove. Otherwise $t > C$ and $t - x gt.eq C$. We claim that every prefix $J = { y in R : mu_y < beta }$ which is independent satisfies #formula("3", $display(L + bar.v.double N\(J\)bar.v.double gt.eq 0\,#h(2em) L = bar.v.double R\\J bar.v.double - 3 x\,)$) where $N$ uses blue neighbors off $I$. Original vertices of zero remaining capacity still count in defining the prefix and the neighborhood. Put $j =\|J\|$. With $c$ as in (2), at most $H - c$ is charged in $R\\J$. By (1), #formula("4", $display(L gt.eq 1.8 - 2\(t + h\)+ 3 C - j + c .)$) Suppose $L < 0$, so $j - c > 0.2$. In particular (1) of §9 for the large sets and the minimizing bound for the smaller sets will apply whenever the relevant mass is at least $j - c$.

#strong[When $c = H$.] Nothing is charged in $R\\J$. The only losses among neighbors are at most $i$ in $I$ and $h$ in $W$. For $j lt.eq 1$, we have $bar.v.double N\(J\)bar.v.double gt.eq j + theta - i - h$. Adding to (4) gives at least $1.15 - h + 3 C > 0$. For $j > 1$ we have instead $bar.v.double N\(J\)bar.v.double gt.eq 1.2 + t - h$. Also $j lt.eq min\(2\,2 + t - h\)$, by large-set expansion and $J subset R$. The sum is at least $1.2 - 2 t - h$ if $t lt.eq 0.4$, using $j lt.eq 2 + t - h$, and at least $1.2 - t - 2 h$ if $t gt.eq 0.4$, using $j lt.eq 2$. Both suffice by (1).

#strong[When $c < H$.] Take a minimum vertex cover $X subset.eq I union J$, $Y subset.eq W$ for the crossing of these two sets to $W$, of cost $c$. Write $J' = J\\X$, $j' =\|J'\|> 0.2$. Every neighbor of $J'$ in $W$ is in $Y$. Its neighbors in $R$ lie in $R\\J$, where at most $H - c$ capacity was used.

If $j' lt.eq 1$ then #formula("", $display(bar.v.double N\(J\)bar.v.double gt.eq j' + theta - i -\|Y\|-\(H - c\)gt.eq j + theta - i - H .)$) Thus (4) gives #formula("5", $display(L + bar.v.double N\(J\)bar.v.double gt.eq 0.75 - 2 h + c + 3 C .)$) For $C = h\/s$ this is positive since $s lt.eq 2$. If $C = w\/\(2 + rho\)$ then $c + 3 C gt.eq v + w = H$, which also suffices. Finally suppose $C = 0.2\/\(1 + 2 rho\)$. Since $x > 0$ we have $t > rho +\(1 - rho\)C$. Hence (5) is positive by $h lt.eq 0.8 - t$ and #formula("", $display(\(5 - 2 rho\)C gt.eq 0.85 - 2 rho\,)$) because $0.15 - 0.1 rho + 4 rho^2 > 0$.

If $j' > 1$ the rectangle theorem applies to $\(I union J\)\\X$ and $W\\Y$, between which there are no marked blue edges. Indeed the two masses exceed one since $j' > 1$ and $\|W\|> 1 + H$. Their sum must be at most $3.2$ in current units. The factor $k'\/k > 1$ supplies fixed margins even for tests at equality. Consequently $j - c lt.eq 1 + t - h$. Also #formula("", $display(bar.v.double N\(J\)bar.v.double gt.eq n' - 2 - i -\|Y\|-\(H - c\)gt.eq 1 + t - h .)$) This covers the term $j - c$ in (4), finishing (3).

Now apply exactly the integration in #link(<ch-small-a-placement-after-reserving-a-matching>)[§23] to the fixed prices $mu$ off $I$. Every set used there is such a prefix, even after rescaling the prices by a positive factor. If no off-$I$ edge with an endpoint in $R$ existed, $J = R$ would contradict (3). Thus the price of the minimizing choice in step 3 is at most the residual integral. We have paid all charges in $lambda$, proving the price inequality.

For clarity, the matching and the three fractions may depend on $lambda$. The resulting choices are still plans for the same branches. They obey the total $Q$ bound and the fixed plus compulsory $I$ bound separately for each price. Take their convex hull, or equivalently use the compact polytope of all distributions of labeled placements with these two linear inequalities and the indicated allowed positions. If the box of vertex capacities were missed, strict separation would give a nonnegative price violating the proved inequality. After finding feasible expected loads, forget the flexible positions and reassign them on actual marked edges exactly as in §24, using the slack from rescaling. The compulsory and total bounds are preserved. Thus the blue embedding contradicts avoidance. $square.stroked.tiny$

== When the exterior sum is less than one
<ch-prefix-when-the-exterior-sum-is-less-than-one>
The same argument gives the following bounds without any condition on the branch sizes. Write $n$ for the marked graph mass in units $k'$. #formula("6", $display(\|N\(I\)\|gt.eq n - 3 + min\(1\,T\) & \(\|I\|gt.eq 1\)\,\
\|N\(I\)\|gt.eq\|I\|+ min\(1\,0.2 + T\) & \(delta lt.eq\|I\|lt.eq 1\).)$) The first is immediate from §24, using the fixed slack from the change of units. For $T < 1$ we have $a > b$, $s = 1 + b - a = 1 - rho lt.eq T$. Minimize the same $theta$ across both colors. Under failure of (6) it satisfies $theta < min\(1\,0.2 + T\)$. Take the truncation losses also small enough that $theta' - theta < n' - 4.2$, possible by the original fixed order margin. In particular when $h > 0$ we get #formula("7", $display(t + h < T\,#h(2em) t + h < 0.8 .)$)

When $h > 0$, use the proof above but cap $C$ also by $\(t - rho\)_(+)\/s$. If $t lt.eq rho$ then $C = x = 0$ and $z lt.eq 1$. Otherwise $C + x =\(t - rho\)\/s lt.eq t$ and $C + x + z lt.eq 1 - i\/s + h\/T lt.eq 1$ by (7) and $s lt.eq T$. When $x > 0$ the new cap is inactive, so the comparisons for small sets in (3) are unchanged.

In the two large-set tests we can use the following stronger price inequality in place of (3): #formula("8", $display(bar.v.double R\\J bar.v.double + frac(3 - s, s) bar.v.double N\(J\)bar.v.double gt.eq 3 x .)$) Indeed in the residual price argument the first and opposite masses are $3 - s\,s$. With minimum cost scaled to three, every neighbor of a vertex in $J$ of price below $y in\(0\,1\)$ has price at least $1 +\(\(3 - s\)\/s\)\(1 - y\)$. Integrate these levels above one and the first-set levels below one. Since $\(3 - s\)\/s gt.eq 2$, the older bounds for small sets suffice as well. For $c = H\,j > 1$ or $c < H\,j' > 1$, (6) on large sets gives #formula("", $display(bar.v.double N\(J\)bar.v.double gt.eq n' - 3 + T - i - H gt.eq T + t - h gt.eq 2 t)$) by (7). This proves (8), as $x lt.eq t$.

Finally if $h = 0$ take fraction $t$ off $I$ with no matching. At $s > 0$ use (8) with $x = t$. For small $J$ the minimum argument of §9 still suffices. For $j > 1$ use $bar.v.double N\(J\)bar.v.double gt.eq 0.2 + T + t$, which is enough since $T gt.eq s$, $s lt.eq 1$ and $t lt.eq 1$. For $s = 0$ all branches are singletons and can use $Q$. This proves (6). $square.stroked.tiny$

#pagebreak(weak:true)
#set par(leading: .58em, spacing: .97em)
#small(tint:ocean)[23 #h(6pt) / #h(6pt) SMALL]
#v(-3pt)
= Independent sets below the one-unit threshold
<ch-small>
The join from an independent set $I$ to its complementary set of nonneighbors can still be used when $\|I\|< 1$. We first reserve some crossing edges to handle the shortage in the whole join. We then use a second placement on the remaining graph to handle the shortage inside $I$.

== A placement after reserving a matching
<ch-small-a-placement-after-reserving-a-matching>
Use a weighted blue graph of total mass $n gt.eq 4.2$, minimum degree at least $1.2$, and sets $I subset Q$ satisfying #formula("1", $display(i =\|I\|in\(0\,1\]\,quad t = 1 - i\,#h(2em)\|Q\|gt.eq 2.2 + t .)$) We assume every blue-independent set of mass greater than one has blue neighborhood of mass at least $n - 2$. Suppose also that, for $h =\(3 -\|Q\|\)_(+)$, if $h > 0$ a matching of mass at least $h + 0.2$ goes across the cut of $Q$ in blue. A vertex may be split into portions.

As in #link(<ch-savings>)[the price tests], the tree branches have total $X\,Y$ masses $1\,2$ and $X$-first masses $a\,b$, respectively. Assume $b gt.eq 1$. Both first sets contain $Q$. For now assume a complete blue join from $I$ to $Q$, allowing even diagonal pairs in this join alone.

#strong[Lemma.] There is a fractional two-position placement in blue, using only this join, the specified matching and edges avoiding $I$.

#strong[Proof.] Take a fraction $h\/b$ of every $X$-first branch on the matching. Sample a matched pair proportionally to mass and put $X$ on the inside and $Y$ on the outside. For zero $h$ skip this step. This charges $h$ outside and $a h\/b lt.eq h$ inside $Q$. At each vertex at most fraction $h\/\(h + 0.2\)$ of capacity has been used.

Write $u$ for the charge in $R = Q\\I$ and $x =\(t - u\)_(+)$. Put a fraction $x$ of #strong[each] original family on edges avoiding $I$, with the first side in $R$. The two requests so far are compatible since $x + h\/b lt.eq t + h lt.eq 0.8$ when $h > 0$. When $h = 0$ use $t lt.eq 1$. We will prove the second placement feasible in the remaining capacities.

All remaining branches may then use $X$ in $I$ and $Y$ in $Q$. Indeed the total charge requiring $I$, including the matched positions there, is $1 - x - u lt.eq i$. The total requiring $Q$ is at most $3 - h lt.eq\|Q\|$, including every position already placed in it. Fill $I$ before using the whole of $Q$.

For the second placement take the graph off $I$, using residual capacities as masses and writing $bar.v.double dot.op bar.v.double$ for these masses. Let $W = V\\Q$. Then #formula("2", $display(bar.v.double R bar.v.double gt.eq 1.2 + 2 t - u\,#h(2em) bar.v.double W bar.v.double lt.eq n - 3\,#h(2em) bar.v.double R bar.v.double - 1 gt.eq 0.2 + 2 t - u .)$) Take $x > 0$, so $x = t - u$. We show for every independent $J subset.eq R$, with $N$ in this remaining graph, #formula("3", $display(bar.v.double R\\J bar.v.double + bar.v.double N\(J\)bar.v.double gt.eq 3 x .)$) When $J$ is empty this follows from (2). If $0 < bar.v.double J bar.v.double lt.eq 1$, one neighbor set suffices. Its mass is at least #formula("", $display(max {0.2 + t - h - u \, med frac(0.2, 0.2 + h) \( 0.2 + t \)} .)$) Here at most $i$ was in $I$, then we either use the full matching cost off $I$ or its per-vertex fraction. We need only $t - 0.2 - 2 u$ by (2), immediate if $h lt.eq 0.4$. Otherwise $t lt.eq 0.8 - h < 0.4$. The second bound works since #formula("", $display(0.2\(0.2 + t\)-\(t - 0.2\)\(1 - t\)=\(0.4 - t\)\(0.6 - t\)gt.eq 0 .)$)

If $bar.v.double J bar.v.double > 1$, its original mass also exceeds one. Hence #formula("", $display(bar.v.double N\(J\)bar.v.double gt.eq n - 3 + t - h - u\,quad bar.v.double R\\J bar.v.double gt.eq bar.v.double N\(J\)bar.v.double - bar.v.double W bar.v.double gt.eq t - h - u .)$) For $h > 0$ and $t lt.eq 0.4$ the neighborhood alone suffices, as $1.2 - 2 t - h gt.eq 0$. For $h > 0$ and $t gt.eq 0.4$ add the bounds and use $1.2 - t - 2 h gt.eq 0$. For $h = 0$ their sum also suffices as $t lt.eq 1$. This proves (3).

Here is why (3) works even with very unequal part demands. Let $f\,g$ be the first and opposite masses of the two families combined #strong[before] taking the fraction $x$, so $f + g = 3$. Use price separation for the residual capacities, putting all first sides at one end in $R$ and opposite sides at the other end of a single blue edge. That is, for any nonnegative prices $lambda$ we claim #formula("", $display(x min_(v in R\,med v w med upright(b l u e))\(f lambda_v + g lambda_w\)lt.eq integral lambda .)$) Here the edges avoid $I$ and the integral uses the residual masses. The minimum exists by the positive residual degree above. If positive, scale it to three. For $0 < s < 1$ put $J = R inter { lambda < s }$. This set is independent. Its neighbors outside $R$ pay at least one. Its neighbors inside $R$ pay at least $2 - s$ by using both directions of the edge, since $max\(f\/g\,g\/f\)gt.eq 1$ for $f\,g > 0$. If one coefficient vanishes the same bounds hold, with impossible incidences omitted. Thus the integral of $lambda$ dominates the integral of the left side of (3) in $s$ from zero to one. Use levels $s\,2 - s$ inside and levels $s$ outside. This proves the claim and completes the placement. $square.stroked.tiny$

== The expansion consequence
<ch-small-the-expansion-consequence>
Fix a sequence of hosts of order $\(4.2 + e + o\(1\)\)k$, $0 < e lt.eq 0.01$, with both minimum degrees at least $\(1.2 + delta\)k$ for some $delta > 0$. Suppose they avoid some trees with part sizes $k\,2 k$. Use the #link(<ch-pivot>)[local criterion], padding the branch lists to the original two part sizes with singletons in their own parts for the omitted vertices. Suppose the $Y$ mass $b$ on the $X$-first branches is at least one. Here and in the preceding proof the split uses the original part sizes as units, one unit standing for $k$ vertices.

Choose $k'\/k arrow.r 1 + sigma$ for fixed sufficiently small $sigma > 0$, in terms of $e\,delta$. Now measure #strong[host] mass in units of $k'$. Take all truncation losses and partition errors sufficiently small compared with $sigma$. In particular every resulting marked graph on $V'$ has mass $n > 4.2$ and minimum degree at least $1.2$ in its color. When testing placements with the padded branch lists of masses $1\,2$, the required actual loads are a factor $k\/k'$ smaller. One can first scale each tree vertex weight by $k'\/k$, and then reduce all loads in the same proportion and drop unused vertices.

#strong[Proposition.] In either marked graph $G$ under consideration every nonempty independent set $I$ satisfies #formula("4", $display(\|N_G\(I\)\|med gt.eq med cases(delim: "{", 1 +\|I\|\, & \|I\|lt.eq 1\,, n - 2\, & \|I\|gt.eq 1 .))$) At equality of the hypotheses take the stronger bound.

For the second bound use #link(<ch-exterior>)[the exterior proof]. Indeed $T gt.eq b gt.eq 1$, and if $V'\\N_G\(I\)$ has mass at least two, both size requirements in that proof have fixed slack in the original units of $k$. The missing edges of either color on unmarked pairs give a total error as small as needed.

For the first bound suppose $G$ is red and $I$ fails it. Then $\|I\|> 0.2$ by minimum degree and $Q = V'\\N_G\(I\)$ satisfies #formula("", $display(\|Q\|+\|I\|> n - 1 .)$) Clean the almost blue join from $I$ to $Q$ to arbitrarily small maximum error, losing arbitrarily little mass. For example, $O\(rho k^2\)$ missing pairs permits maximum error $rho^(1\/3) k$ after losing $O\(rho^(2\/3) k\)$ vertices. Keep $I$ inside $Q$. Choose a nonrare blue ordered edge inside $I$ with nonexceptional endpoints. Use its new marked graph for the local criterion and intersect $I\,Q$ with both truncated first sets in this graph. This costs arbitrarily little more by the cleaned join. Since $n - 4.2$ originally had a fixed positive margin, the new sets satisfy (1). We still have $i > 0.19$. For this paragraph take $n$ to be the order of the new marked graph.

In that graph the second bound of (4) is already available in blue. For $h > 0$ the required matching across $Q$ exists by the #link(<ch-rectangle>)[rectangle theorem]. Indeed $h lt.eq 0.8$, so removing a blue vertex cover of mass below $h + 0.2$ would leave parts of masses at least $2\|Q\|- 3.2 gt.eq 1.2$ and $n - 3.2 > 1$, and sum at least $n - 1 > 3.2$. All three margins hold also in the original units of $k$. Only an arbitrarily small cross error is possible in the original coloring.

Apply the placement lemma. The only use of the complete join is in the last assignments to $I\,Q$. We detail the adjustment there. After scaling all earlier loads by $k\/k'$, assign the remaining $X$ proportionally to unused capacity in $I$. There is enough by the charge bound, with slack at least $\(1 - k\/k'\)i$. Then given each $X$ choice, place the $Y$ part of the same branch proportionally to the unused capacities in $Q$ at marked blue neighbors of that choice. The total remaining capacity there before restricting to neighbors exceeds the demand by at least $\(1 - k\/k'\)\|Q\|$. The missed mass is smaller than this by cleaning and exception removal. Use unrestricted choices for singleton $Y$ branches. This respects all capacities in expectation, so the local criterion gives a blue copy, a contradiction. Interchanging colors proves (4). $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[24 #h(6pt) / #h(6pt) EXTERIOR]
#v(-3pt)
= Exterior capacity of a branch
<ch-exterior>
== Moving non-singleton branches
<ch-exterior-moving-non-singleton-branches>
Use the bounded decomposition of #link(<ch-pivot>)[the local criterion]. Write $a\,b$ for the $X\,Y$ masses in $X$-first branches, and $q\,p$ respectively for those in $Y$-first branches. In the following test use #strong[actual] branches, each of vertex mass $1\/k$, omitting the hubs and cut blocks. Let $H$ be the mass of singleton $Y$-first branches and $F$ the number of nonsingleton $Y$-first branches divided by $k$. Put #formula("", $display(T = 1 / k sum_(upright("branches ") B) max\(f_B - 1\,g_B\)\,)$) where $f_B\,g_B$ count vertices in the root part of the branch and in the other part, respectively. In particular #formula("1", $display(T gt.eq b + q\,#h(2em) T gt.eq b + p - H - F\,#h(2em) F lt.eq q .)$)

#strong[Proposition.] Under avoidance, a red-independent set $I$ of mass greater than one cannot have a common blue neighborhood $Q$ containing $I$ of mass greater than #formula("2", $display(3 - min\(1\,T\).)$) Here $Q$ may include $I$ by the convention that diagonal entries are unconstrained. The inequalities are required with fixed positive margins. The same holds in the presence of sufficiently small red edge density from $I$ to $Q$, and with the colors interchanged. Choose the partition and cut costs sufficiently small relative to the margins.

#strong[Proof.] By #link(<ch-rectangle>)[the rectangle theorem], in either color no almost empty rectangle has disjoint sides of masses above one and sum above $3.2$, where for each fixed margin on the sizes we can require sufficiently small density. Indeed were this false for a fixed margin along the avoiding sequence, take a subsequence with density tending to zero. If necessary shrink the excess of the host order above $4.2$ before applying the theorem. A side above two already works by greed, so otherwise vertices can be removed off the rectangle.

Clean $I\,Q$ as in #link(<ch-unequal-the-tree-consequence>)[the unequal case], choose a nonrare blue edge inside $I$, and intersect both sets with the two truncated first sets for this ordered edge. Keep the notation $I\,Q$ for the surviving sets. All masses change by an arbitrarily small amount, and in the marked blue graph each vertex of either set misses an arbitrarily small mass of the other. In particular, for some small fixed $gamma > 0$, #formula("", $display(\|I\|gt.eq 1 + 3 gamma\,quad\|Q\|gt.eq 2 + 3 gamma\,quad m =\(3 + gamma -\|Q\|\)_(+) lt.eq T .)$) Take $gamma$ small compared with the host excess. There is a blue matching of mass $m$ across $Q$, counting only marked edges. Indeed if $m > 0$ a smaller vertex cover would leave disjoint sets of masses at least $\|Q\|- m > 1$ and $\|V'\|-\|Q\|- m > 1.2$ and sum greater than $3.2$, all with fixed slack. Apply the rectangle theorem. We allow a final edge of fractional mass.

Use a fraction $m\/T$ of each branch on this matching, taken as zero if $m = 0$. This is a probability, before rounding. Choose an edge in proportion to its mass and call its endpoint in $Q$ the inside endpoint.

- If $g gt.eq f$, send the root part to the inside endpoint and the opposite part outside.
- If $f > g > 0$, send all but the root of the root part outside and the opposite part to the inside endpoint. When this inside endpoint is in $I$ the root may go anywhere among its neighbors in $Q$. Otherwise put the root among its neighbors in $I$.
- Leave all singleton branches untransferred.

These are permitted three-position placements. The charge to the outside endpoints totals $m$, and the fixed charge to each inside endpoint is at most its matched mass. In the first case the inside load is $f lt.eq g$, in the second it is $g lt.eq f - 1$. In addition, the total #strong[compulsory charge in $I$], including the fixed charges there and all the still unassigned roots requiring $I$, is at most the transferred $X$ mass. Indeed in the first case $f$ is at most the number of $X$ vertices. In the second case the charge is either $g$ or one, again at most the number of $X$ vertices. This is why it matters whether the matched endpoint lies in $I$.

For all remaining branches assign the $X$ part within $I$ and the $Y$ part within $Q$. Thus the demand requiring $I$, including fixed assignments there, is at most one. The total inside $Q$, including all fixed inside assignments, is at most $3 - m lt.eq\|Q\|- gamma$. First realize all outstanding choices requiring $I$ and then those allowing $Q$. At each stage use probabilities proportional to the initially remaining capacities of that stage, restricted to neighbors of the prescribed vertex when needed. For untransferred branches choose $X$ first, then $Y$ conditional on that choice. Missing neighbor mass in each stage is below $gamma\/2$, hence the sum of the accessible capacities for each choice is at least the whole demand of that stage. This respects capacity in expectation. Apply the local criterion in blue. $square.stroked.tiny$

== Expansion of independent sets
<ch-exterior-expansion-of-independent-sets>
This standalone variant pads all the way to $k'$ tree units. In #link(<ch-proof>)[the full proof] we use the preceding proposition directly, padding to $k$ and rescaling host capacities alone.

A useful way to eliminate small slack errors is to measure the working graph and its neighborhoods in units of $k'$ with $k'\/k arrow.r 1 + sigma > 1$ as in #link(<ch-unequal-the-tree-consequence>)[the unequal proof]. Take the marked graph of either color after any of the truncations there. Its complement has only a small number of errors relative to the opposite color. For $a\,b\,p\,q\,H\,F$ in the next assertion restore the totals $1\,2$ in units of $k'$ by adding one singleton for each missing vertex in its own part. These dummies cost zero in $T$.

If $a lt.eq b$ or $H lt.eq a$, every independent set $I$ of mass at least one in the marked graph then has neighborhood of mass at least $2.2$. Indeed (1) gives $T gt.eq k'\/k$, by $b + q gt.eq 1$ or $b + p - H - F gt.eq 2 - H - q gt.eq 1$, respectively. If the claimed expansion failed, the complementary set $Q = V'\\N\(I\)$ would contain $I$ and have mass greater than two as $\|V'\|> 4.2$. This violates the proposition after multiplying the sizes by $k'\/k$. The same conclusion holds if $H lt.eq b$, since this implies at least one of the preceding two alternatives. More generally if $T' = T k\/k'$ is smaller than one, the same argument gives neighborhood mass at least $1.2 + T'$.

#pagebreak(weak:true)
#small(tint:ocean)[25 #h(6pt) / #h(6pt) CAP]
#v(-3pt)
= A degree cap at the limiting order
<ch-cap>
We strengthen #link(<ch-highmin>)[the degree-cap argument] to orders $\(4.2 + o\(1\)\)k$ from either side. At these orders one has to distinguish a genuine union surplus from equality.

== Robust prices
<ch-cap-robust-prices>
In #link(<ch-prices>)[§5] retain the definitions of the two families and their masses $p\,q\,u\,v$. Thus $p + q gt.eq 1.5$ and ${ p + v\,q + u } = { 1\,2 }$. Allow the host mass $n$ to differ from $4.2$ by at most $10^(- 5)$. All degrees and both first-set masses are at least $2.2 - 10^(- 5)$.

#strong[Lemma.] Put $H = 0$ if $u lt.eq 0.205$ and $H = 0.205$ otherwise. Require $\|D union E\|gt.eq 2.7$ if $H = 0$ and at least three if $H > 0$. A crossing matching at $D$ of mass at least $3 -\|D\|- H$ suffices for a placement.

Use the savings notation of §5 with $c = 3.749$ and $g = c + 1.249 N$. The mass of the positive support is at most $n - 3 + 0.8001$. Thus $W gt.eq g$, and each set of mass three contains a point paying at least $g$, since $\(3 + N\)\/0.8001 gt.eq g$. The bound (1) there holds with $5.01$ in place of five since every intersection used there has mass at least $0.19997$. Write $C = max\(U_D\,K_D\)$. The argument with matched endpoints is unchanged. For $H = 0$ we have $C gt.eq c$ and the negative integral off the set-aside portions of total mass at most $0.8001$ is at most $0.8001 C - 3$. For $H > 0$, either $C > U_E$ and $C gt.eq c$, or #formula("1", $display(0.5951 C + 0.205 U_E gt.eq 3 .)$)

Here are the details for both first maxima at least $c$ and one at least $g$. Write $z\,w$ for the first masses in that order and $R = z + w$. Direct placement suffices for $R gt.eq 0.801$. Otherwise both opposite-side estimates together give at least #formula("", $display(3.749\(3 - R\)+\(3.747 - 6.259 R\)N .)$) This suffices for $R lt.eq 0.59$ or $N lt.eq 4$. Otherwise $1.249 N z < 3 - 3.749 R$ or direct placement suffices. The opposite mass of the higher family is at least $1 - w$. Using that opposite-side estimate alone with direct placement on the other family gives at least #formula("", $display(\(1 - w\)g - 5.01 N z + c w > c + 4.996\(1 - R\)- 3.02\(3 - 3.749 R\)> 3)$) for $R > 0.59$.

#strong[The case $H = 0$.] Here $q gt.eq 0.795$. If $C gt.eq 3.78$ and $K_D = C$, this suffices. Suppose first $U_D gt.eq 3.65$, and let $z in D$ attain $U_D$. If some neighbor pays at least $c$, place the whole first family on this edge. Otherwise if $\|E union N\(z\)\|gt.eq 3$, we have $U_E gt.eq g$. When $K_D = C$ use $q C + u U_E gt.eq c$, and otherwise use the preceding argument for two high maxima. If the union has mass below three, $\|E inter N\(z\)\|gt.eq 1.399$. Off the set-aside portions we have mass at least $0.598$. Starting the second family there and sending the opposite side to $z$, we obtain at least #formula("", $display(\(p + v\)U_D - u\(0.8001 C - 3\)\/0.598 > 3 .)$) For $C < 3.78$ this follows directly. For $C gt.eq 3.78$ it suffices to consider $C = U_D$.

Now let $U_D < 3.65$. Thus $C = K_D < 3.78$ in the remaining case. If $U_E gt.eq 0.15$, then $q C + u U_E gt.eq 0.795 c + 0.205 dot.op 0.15 > 3$. Otherwise use the matched count of §5. A positive contribution at a point of $D union E$ has allowance at most $3.65$, even if it is paired with a negative one. Only points off this union can have a larger allowance. Of these at most $n - 3$ have allowance $W$ outside the three selected units, and all others have allowance at most $C$. Since the complement of the union has mass at most $n - 2.7$, the signed integral is at most #formula("", $display(\(n - 3\)W + 0.3 dot.op 3.78 + 0.5001 dot.op 3.65 <\(n - 3\)W + 3\,)$) impossible.

#strong[The case $H > 0$.] If $U_D gt.eq g$ but $U_E < c$, take a maximizer in $D$. Either a neighbor pays at least $c$, or the same intersection with $E$ gives $K_E gt.eq g - N\/1.399 gt.eq c$. Then the first and opposite placements earn at least $\(p + v\)c$. If both maxima are at least $c$ use the previous calculation. Otherwise $U_E gt.eq g$, $U_D < c$. As in §5, $C > U_E$ suffices via $K_D = C$. For $C lt.eq U_E$ use (1). We are done if $min\(p\,q\)gt.eq 0.6$. When $q + u = 1$, $q < 0.795$ and $p gt.eq 0.705$, so $min\(p\,q\)+ u gt.eq 0.91$ and (1) again suffices. When $q + u = 2$, direct placement of the second family suffices if $q < 0.6$. For $p < 0.6$ use the lower bound $2 g - 3.006 N gt.eq 3$ for $N lt.eq 8.8$, or $0.205 g gt.eq 3$ otherwise. This proves the lemma.

== Structure at the degree cap
<ch-cap-structure-at-the-degree-cap>
#strong[Theorem.] Suppose a sequence of graphs on $\(4.2 + o\(1\)\)k$ vertices of minimum degree at least $\(2.2 - o\(1\)\)k$ avoids prescribed trees of parts $k\,2 k$. After changing $o\(k^2\)$ edges each graph is a blowup of the line graph of $K_7$, with clique classes of sizes $\(1\/5 + o\(1\)\)k$.

Call edges red and missing edges blue. We first prove that no positive density of red edges can have neighborhood union of mass $3 + eta$ or larger for any fixed $eta > 0$. Use units of $k$ throughout. Use #link(<ch-pivot>)[§21] with the larger family first as in §11, interchanging the part labels accordingly. The local criterion needs only the bounded order, a linear lower bound on order, and its stated truncation margins. Its proof makes no use of a fixed excess above $4.2$. As in §9 use both orientations in the rarity test. Take all truncation errors and the exceptional mass tending to zero by diagonal choice. At each fixed accuracy take $k$ large enough for the entire local criterion, then pass to smaller errors on sufficiently late tails. We may delete $o\(k\)$ vertices meeting too many rare, unmarked or exceptional pairs, so every remaining vertex has only $o\(k\)$ unavailable partners. For each eligible edge take the truncated graph on the original host and intersect any resulting cuts with the remaining host.

Pass to a subsequence fixing $H$. Whenever the red union has mass at least $2.7$ for $H = 0$ or at least three for $H > 0$, with a fixed positive margin, the preceding lemma gives a cut #formula("2", $display(D_x subset.eq N_R\(x\)\,#h(2em) E_x subset.eq V\\N_R\(x\)\,#h(2em) c_x =\|V\|-\|D_x\|-\|E_x\|lt.eq 3 - d_R\(x\)- H + o\(1\))$) with red cross degrees $o\(1\)$ after cleaning. Indeed a sufficient crossing would embed the tree. Remove a minimum cover of the insufficient crossing, discard suppressed memberships and clean the $o\(k^2\)$ remaining cross edges. Both sides have positive limiting mass by (2) and minimum degree, and neither can exceed two in the limit by the blue degree cap. Thus each is at least $1.4 + H - o\(1\)$.

If there is a positive density of red edges with the claimed surplus, we have one such cut. Use the maximizing argument of #link(<ch-rooted-aligning-the-cuts>)[§3] to choose a common cut $A\,B$ with limiting masses $a\,b$ of sum at least $3.4 + H$. In detail maximize their mass sum minus $xi^(- 1) e_R\(A\,B\)\/k^2$ over sides of mass at least $0.3$. Take $xi arrow.r 0$ slowly enough for the penalty of every cleaned cut to be $o\(1\)$. The two sides are each at most $2 + o\(1\)$ by averaging, so deleting a single vertex shows that all cross red degrees are at most $xi$. Let $J$ be the remainder of limiting mass $r lt.eq 0.8 - H$.

Write $a_x\,b_x$ for the red masses from $x in J$ to $A\,B$. Put vertices with negligible $b_x$ in $J_A$ and those with negligible $a_x$ in $J_B$. Use a threshold tending to zero more slowly than the unavailable partner fraction. For the others, #formula("", $display(max\(a_x\,b_x\)gt.eq\(2.2 - r\)\/2 - o\(1\).)$) A red partner on the other side thus gives union at least $2.9 - o\(1\)$ if $H = 0$ and $3.0025 - o\(1\)$ if $H = 0.205$. This supplies (2) for each such $x$.

The cuts align even at equality. If one side meets both $A\,B$, the other has at most $2 - b + o\(1\)$ in $A$ and $2 - a + o\(1\)$ in $B$, by the blue degree cap. It has limiting mass at most $4 - a - b + r lt.eq 1.4$. Equality is necessary and would put all but $o\(k\)$ of $J$ on that other side. A vertex of the first side in $A$ would then have red degree at most $a + o\(1\)lt.eq 2 + o\(1\)$. This contradiction rules out even a sequence of such cuts. Neither side fits in $J$ and neither $A$ nor $B$ fits in the deficit. Hence the two cut sides meet opposite sides of $A\,B$.

When $D_x$ meets $A$ put $x$ in $J_A$, otherwise in $J_B$. In the former case $a - a_x + b_x lt.eq c_x + o\(1\)$ and $a_x + b_x gt.eq 1.4 - o\(1\)$ imply $a_x gt.eq 1 - o\(1\)$. The same lower bound holds for direct assignments and on the other side. Put $P = A union J_A$, $Q = B union J_B$. For $x in J_A$ with a cut, $D_x subset P$, $E_x subset Q$, since a misplaced vertex would send at least $1 - c_x - o\(1\)$ across the cut in red. Likewise on the other side.

Put $s =\|J_A\|$, $t =\|J_B\|$, $alpha =\|P\|- 2$, $beta =\|Q\|- 2$ in the limit. Thus $s + t lt.eq 0.8$ and $alpha + beta = 0.2$. For $x in J_A$ with a cut we get #formula("", $display(c_x & gt.eq\|P\|- d_R\(x\)+ 2\|N_R\(x\)inter Q\|\,\
c_x & gt.eq t + b_x - o\(1\).)$) The second inequality follows by comparing $A\,B$ with $A inter D_x\,B union\(E_x inter J_B\)$ in the maximization. The added penalty is negligible, so $\|E_x inter J_B\|lt.eq\|A\\D_x\|+ o\(1\)$. Consequently $b_x lt.eq min\(\(1 - alpha\)\/2\,0.8 - t\)+ o\(1\)$. This bound also holds for the direct assignments. Counting red incidences from $B$ into $J_A$ and vice versa gives #formula("3", $display(\(2 + beta - t\)alpha & lt.eq s min\(\(1 - alpha\)\/2\,0.8 - t\)\,\
\(2 + alpha - s\)beta & lt.eq t min\(\(1 - beta\)\/2\,0.8 - s\).)$) These are impossible even weakly. Indeed order $alpha gt.eq 0.1$. As in #link(<ch-rooted-the-two-incompatible-inequalities>)[the strict version], $alpha\(1.4 - alpha\)lt.eq s\(0.5 - 1.5 alpha\)$ gives $alpha < 0.17$ and $beta > 0.03$. For $s lt.eq t$ we obtain $0.17 lt.eq alpha\(1.8 - alpha\)lt.eq s\(0.8 - s\)lt.eq 0.16$. For $s > t$ add the two inequalities with the second terms of the minima, putting $v =\(s - t\)\/2$, $h = alpha - 0.1$. Then $0.02 lt.eq 2\(h^2 - h v + v^2\)$ gives $v gt.eq 0.1$. Hence $beta lt.eq 0.09\/1.6$ as in the strict version, so $alpha > 0.143$ and $s > 0.62$. Thus $beta lt.eq 0.18^2\/1.3 < 0.03$, a contradiction.

We have excluded a positive density of red union surplus. Delete $o\(k\)$ vertices and change the $o\(k^2\)$ remaining red edges of union above $3 + o\(1\)$ to blue so that each vertex changes only $o\(k\)$ incidences. This is possible by choosing the union threshold to decrease slowly and deleting vertices meeting more than the square root of the bad-pair density in normalized bad degree. Now the blue graph has maximum degree $2 + o\(1\)$ and every nonedge has common blue mass at least $1.2 - o\(1\)$, including repeats by comparison with a distinct nonneighbor. Normalize to mass 21. The #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=12")[complete-join stability theorem (§4)] gives the claimed structure. Restore the deleted vertices at cost $o\(k^2\)$. $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[26 #h(6pt) / #h(6pt) ACTIVE]
#v(-3pt)
= Two active colors at the limiting order
<ch-active>
== Reduction at the endpoint
<ch-active-reduction-at-the-endpoint>
Take a sequence of two-colorings of order $\(4.2 + o\(1\)\)k$ avoiding trees of parts $k\,2 k$. Say that a color is active if a fixed positive fraction of vertices have degree at least $\(2 + zeta\)k$ in that color for some fixed $zeta > 0$. Pass to subsequences whenever necessary. By diagonal selection each color is active or has maximum degree $\(2 + o\(1\)\)k$ after removing $o\(k\)$ vertices, where the latter condition means an upper bound.

#strong[Theorem.] The two colors cannot both be active.

Suppose they are. There is then a fixed $eta > 0$ so that in one color a positive density of ordered edges have degrees at least $2 + eta\,1 + eta$ with union at least $3 + eta$, in units of $k$. Indeed sample $l$ vertices as in #link(<ch-rooted-a-root-with-many-choices>)[§3]. Take $m = ceil.l\(1 + zeta\/4\)l\/4.2 ceil.r$ after reducing $zeta$ below $0.01$ if necessary. With high probability for large fixed $l$ and then large $k$, both colors in the sample have a vertex of degree above $2 m$. Use the positive density of high vertices and simultaneous degree and union concentration. Since $l gt.eq 4 m + 2$, #link("https://arxiv.org/pdf/1605.03612v1#page=4")[Norin, Sun and Zhao, Lemma 2.3] forces a monochromatic $S\(2 m\,m\)$ there. Transfer the three bounds and average as before.

We will record the changes needed in #link(<ch-proof>)[§1] for this order, including the possible loss of a fixed small amount below $4.2$ in the marked graph. The #link(<ch-cap>)[degree-cap result] is not used in this proof.

== Rectangles at equality
<ch-active-rectangles-at-equality>
The rectangle conclusion still holds for limiting masses above one of sum strictly above $3.2$. In #link(<ch-rectangle>)[§13] set $e = 0$ and keep $p + q < 0.8$. The positive mass of vertices of high blue degree is provided directly by activity. We detail the margins in the assignments.

- A side of mass above two suffices as before. The cover construction is unchanged. Both covers give the strict inequalities on $K_A\,P_A\,K_B\,P_B$ as before, and $\|W_A\|\,\|W_B\|gt.eq 2.2$. Increase $theta$ slightly if needed so that the load in $W_A$ falls strictly below $2.2$. This is possible since $theta < 1$ and the load $theta t$ is strictly below $2.2$ on $B$. In the second case there it is at most $max\(0.8\,3\(1 - 0.55\/2\)\)$.
- All strict blue inequalities in (4)--(8) of §13 use either $d > 2$ or the strict side and sum bounds. For the red placement under (9), the average surplus is at least $0.2$, still greater than the $0.19$ test. Increase the target $0.8$ for $X$ in $B$ to $0.8 + xi$ and decrease the target in $A$ to $0.2 - xi$. Choose $xi > 0$ sufficiently small after the limiting data are fixed. The initial slots still fit by the $0.89\,0.21$ margins. The extra fraction sent into $B$ from the nonsingleton $Y$-first branches, when positive, is $\(x - 0.2 + xi\)\/x < 1\/2$ since $x < 0.4$. The number of roots needing a common neighbor is then at most $x - 0.2 + xi < 0.2$, and the skeleton fits with strict slack by (9). The first leaf queue uses at most $0.8 + xi +\(S - y\)+ y\/2 + x < 2.2$ in $B union J$. The last uses at most $2.2 - xi$ in $A union J$. Take all reserve losses smaller than the resulting margins.
- In the one-cover argument $\|W\|gt.eq 2.2$. For $mu > 0.8$ increase $theta$ slightly, as the mass in $B$ is at most $1.2$ before the increase while $2.2 - H > 1.3$. When $mu lt.eq 0.8$, (10) is still strict since $p < 0.2$. In the preliminary test require $X$-first total #strong[strictly] above $0.8$ and its $Y$ mass at least $0.2$. Send $0.8 + xi$ to $B$ for sufficiently small $xi > 0$ so the first mass is at most $0.6 + xi < mu$. Failure still implies $Y_0 + H gt.eq 1.2$. In (11) raise the lower request $0.8$ for $f T + l$ slightly, changing that constant also in the terms for $f\,l$ that enforce it. The upper comparisons remain true. Explicitly $T + H gt.eq 1.2$, $mu' > 0.6$, $T - F > 0.3$, $b_0 > 1.3$ and $b_0 - G + nu' > 0.5$. The term with $T - F$ still has $f T lt.eq 2\(0.8 + xi - mu'\)$ and $f x\,f F lt.eq 0.8 + xi - mu'$. The term with $T$ still has $f F lt.eq\(0.8 + xi - H\)\/2$ if positive, and $0.8 + xi - H < b_0 - G$. The remaining term does not change. Thus $W$ has strict slack in every assignment.

== Degree choices
<ch-active-degree-choices>
For $a gt.eq b$, (1) of #link(<ch-dominant>)[§15] is unchanged. In (2) replace the first lower bound with $3.19 - b\/2$. In fact a partner missing $1 + b\/2 + eta$ has opposite degree at least $3.19 - b\/2$ after reducing $eta < 0.001$. These vertices have degree at least $2.69$. In #link(<ch-row-high-degree-consequence>)[the high-degree consequence] use union target $3.01$. The opposite rows have degree at least $1.18$ into a set of mass at most $1.52$, and $1.18 dot.op 2.69\/1.52 > 2$. The inverse-degree hypothesis is strict. Thus lack of the first test again forces both high populations and hence the second test, with second degree at least $2 + eta$. We can retain $3.18 - b\/2$ after losses.

For $a < b$ we can require positive density in one color of edges with degrees at least $2.197\,2.001$. Otherwise, if some color has a positive mass above $2.197$, one such vertex has almost all its neighbors of degree below $2.001$ in its color. They have opposite degree above $2.197$, so as in §9 they have negligible opposite edge density among themselves, impossible.

If there is no such population, delete $o\(k\)$ vertices and both minimum degrees are at least $2.002$ for large $k$. Use the price argument of #link(<ch-balanced-a-second-price-argument>)[§10] directly in a truncated graph of #link(<ch-pivot>)[§21] for the union edge, with the larger family first. Measure in units $k$ and take all losses small compared with the union margin. This argument uses only order at most $4.21$, minimum degree and both first masses at least two, union at least three and crossing at least $3 -\|D\|$. Indeed the positive support has mass at most $n - 2$ and at most $n - 3$ mass is charged $W$ outside a set of three. All its remaining estimates use the upper bound on $n$. The crossing follows from the rectangle conclusion since $\|D\|> 2$ by a fixed amount. If the argument gives a second edge of union above $3.5$, repeat the same test at that edge with roles chosen as needed. Exclude rare outgoing edges and unmarked incidences at the two initial vertices from the first sets so that it is eligible. The new union exceeds $3.3$ after all losses. This gives an embedding and ends the exceptional case.

== The expansion bounds with losses
<ch-active-the-expansion-bounds-with-losses>
Use the order of constants in §1, choosing $sigma$ sufficiently small so that all marked graphs have #formula("", $display(4.19999 < n < 4.20001 .)$) Take $0 < delta < 0.0001$ small compared with the retained degree margins, then take all further losses much smaller. The empty-cut property, hence the crossing bound (1) of §1, is unchanged by the strict gain of $k'\/k$. Use #formula("", $display(m = min\(1\,0.19 + T\).)$) We claim the bounds (2) there hold with this $m$. The large-set proof in §24 works in units $k$, since $\|Q\|gt.eq 2 + 3 gamma$ gives required matching mass at most $1 - 2 gamma$. Here the $k'\/k$ gain supplies $gamma$. In the original units take the subsequent truncation losses sufficiently small that $\|V'\|\/k - 3.2 > 1 - gamma$, where $\|V'\|$ in this ratio counts vertices. The exterior side after the cover has mass at least $1.2 - 2 gamma > 1$, as required for the empty-cut bound.

For the other bound, follow the proof in #link(<ch-prefix>)[§22]. Minimize $theta$ over the two colors as there. Take cleaning and retruncation losses so small that $theta' - theta < 10^(- 5)$. In the new graph $n' > 4.19999$. Thus when $h > 0$, #formula("1", $display(theta gt.eq 0.19998 + t + h\,#h(2em) t + h lt.eq 0.80002\,#h(2em) t + h lt.eq T - 0.00998 quad\(T < 1\).)$) Use the priority proof also for $b gt.eq 1$. In its step 1 replace $2 + rho$ by $M_0 = max\(2 + rho\,s\)$, including in the cap $w\/M_0$. This bounds both loads as $3 - s lt.eq 2 + rho$. We have $M_0 - s lt.eq 1 + 2 rho$ and $M_0 lt.eq 3$. Replace the matching quota $H$ by $h + 0.19$. The crossing is available by (1) of §1, since $\|Q\|= 3 - h$ and $H lt.eq 0.99002$. In $C$ replace $0.2\/\(1 + 2 rho\)$ by $0.19\/\(1 + 2 rho\)$. The fraction restrictions and compulsory load calculation of §22 are unchanged, with $C + x + z lt.eq 0.80002$ in the case $T gt.eq 1$.

We need a minor choice of matching to avoid a tight estimate at $t = h = 0.4$. First take the priority matching and denote its prefix values by $c$ as in (2) of §22. For $T gt.eq 1$ and $0.3 lt.eq t\,h lt.eq 0.5$, let $R_0$ consist of the first $ceil.l 1.5 k' ceil.r$ vertices of $R$ in order of price. If $R_0$ is independent and the matched amount from $R$ is below $0.002$, increase it to $0.002$ by using only new sources in $R_0$. Indeed the unused sources there still have mass above one, hence neighbors of mass at least $n' - 2$. At most $i +\|R\|-\|R_0\|lt.eq 1.4$ of these are in $Q$. Thus one can choose a new target in $W$ avoiding all targets already used from $R$. Drop matching mass from $I$ in exchange, first freeing that target if needed. One can do this with whole matched atoms before a final fractional truncation, since $H = h + 0.19$ has denominator dividing $k'$ if we take $1000 divides k'$, as we may. Each prefix still has matched mass at least $c - 0.002$, with #strong[no loss] when $R_0$ is in the prefix. Use actual amounts $v\,w$ from $I\,R$ after this change, so $v lt.eq c$ for every prefix. In all other cases keep the original priority matching.

Here are the estimates in the proof of (3) of §22. The loss in an inside complement is at most $H - c + 0.002$. Hence #formula("2", $display(L gt.eq 1.808 - 2\(t + h\)+ 3 C - j + c .)$) If $L < 0$ then $j - c > 0.20$. For $c < H$ take the same vertex cover of size $c$ for the whole prefix crossing. When $j' lt.eq 1$, #formula("", $display(bar.v.double N\(J\)bar.v.double gt.eq j + theta - i - H - 0.002\,#h(2em) L + bar.v.double N\(J\)bar.v.double gt.eq 0.815 - 2 h + c + 3 C .)$) For $C = h\/s$ use $s lt.eq 3$. For $C = w\/M_0$ use $c + 3 C gt.eq H$. For $C = 0.19\/\(1 + 2 rho\)$ use $t > rho +\(1 - rho\)C$ when $x > 0$ and $\(5 - 2 rho\)C gt.eq 0.786 - 2 rho$ by multiplication. The extra cap when $T < 1$ cannot be active for $x > 0$. For $j' > 1$ and $T gt.eq 1$ the rectangle comparison gives $j - c lt.eq 1.00001 + t - h$, since $\|W\|- H > 1$. Meanwhile $bar.v.double N\(J\)bar.v.double gt.eq n' - 2 - i - H - 0.002 gt.eq 1.007 + t - h$, which pays (2).

For $c = H$ and $j lt.eq 1$ we have $bar.v.double N\(J\)bar.v.double gt.eq j + theta - i - h - 0.002$ and the sum with (2) is positive. Suppose $c = H$, $j > 1$ and $T gt.eq 1$. Then $j lt.eq min\(2\,2 + t - h\)$ and #formula("", $display(L + bar.v.double N\(J\)bar.v.double gt.eq 3.19999 - t - 2 h - j + 3 C - 0.004\,)$) allowing the loss in $R\\J$ twice. For $t lt.eq 0.4$ use $j lt.eq 2 + t - h$, giving at least $1.19599 - 2 t - h + 3 C$. For $t gt.eq 0.4$ use $j lt.eq 2$, giving at least $1.19599 - t - 2 h + 3 C$. It follows by $t + h lt.eq 0.80002$ that a negative result would require $0.3 lt.eq t\,h lt.eq 0.5$ and $j > 1.5 + 1\/k'$ for large $k$. Thus $R_0 subset.eq J$, and there is #strong[no] loss in these bounds. Indeed all matched sources are in $I union J$ as $c = H$. Moreover $w gt.eq 0.002$, so $x > 0$ gives $rho < t lt.eq 0.5$ and $C gt.eq 0.002\/3$. This more than covers the possible numerical loss $0.00005$ after restoring the $0.004$.

For $T < 1$ no matching change was made. In the two large-set tests use (8) of §22 and $bar.v.double N\(J\)bar.v.double gt.eq n' - 3 + T - i - H gt.eq T + t - h gt.eq 2 t$. Finally when $h = 0$ we have $\|R\|= n' - 2 i - theta'$. For independent $J$ of mass below $delta$ this alone gives $\|R\|- j gt.eq 3 t$. For $delta lt.eq j lt.eq 1$ add $j + theta - i$ as before. For $j > 1\,T gt.eq 1$ add $n' - 2 - i$ and use $j lt.eq 2$. For $j > 1\,T < 1$ use (8) there with neighborhood at least $0.19999 + T + t$ and $s lt.eq T$. If $s = 0$ all demands are singletons. This proves the expansion claim at the limiting order.

== The price estimates with losses
<ch-active-the-price-estimates-with-losses>
Choose $200 divides k'$ and use $d_0 = 2.195$. We take $delta$ sufficiently small in terms of the degree margins and $sigma$ sufficiently small also that $n > 4.2 - delta$. This is consistent with the expansion proof, which requires only that subsequent losses are small compared with both $delta$ and $sigma$. In particular for any first set of mass $f gt.eq 2 + 4 delta$ the crossing estimate gives at least $3 - f + 2 delta$ when that is positive.

#strong[For $a gt.eq b$], use §15 as written with the second degree test weakened as above. Indeed $m gt.eq s$ and the expansion bound for $j > 1$ is at least $1 + m$. For $m < 1$ the comparison (6) uses $T < 1$ and $m gt.eq T$. The case (2) calculations work with $d gt.eq 3.18 - b\/2$, $k_0 lt.eq b\/2 - 0.18$ and $d - 2 - q gt.eq 0.18 + a - b\/2$. All crossings still have the required mass, since their first sets of required size two retain margins above $4 delta$ after quantile truncation. For the crossing at a set of size $1 + b\/2$ with margin the demand is at most $b\/2 lt.eq 0.5$.

#strong[For $a < b$], $T gt.eq 1$. The edge in the second selection above gives first sets of masses $d_0\,2 + 4 delta$ or larger in the required order. Whenever we use the value $d_0$ below, crop the set to that size. Independent sets larger than one expand to at least $n - 2 gt.eq d_0$.

When $b gt.eq 1$, apply #link(<ch-mixed-ignoring-tiny-sets-in-the-price-argument>)[§9] with the larger first set $E$. The crossing $3 -\|E\|+ 2 delta$ suffices for the tiny-set test. In #link(<ch-expand>)[§7] take $S$ of mass $d_0$, so $\|S inter E\|gt.eq 0.18$. In the cheap case reserve $0.18$ of that intersection and take one unit and $1.015$ further units as there. The neighbor mass available is still at least $1.19$ when the excess is positive. The last loss is at most $0.805 ell$ and #formula("", $display(0.18\/alpha + 1.015 alpha > 0.805 .)$) When the excess is nonpositive one can just use $S$, including the intersection estimate. In the other case use $D_0$ of mass $1.805$, available since fewer than $0.19$ units in $D$ pay at most one. Then $F\(s\)gt.eq 4 - x$ and $u = x - 1 lt.eq 0.805$ when $x > 1$. The concluding slope is nonnegative since $x - alpha u gt.eq 1 gt.eq p$. At the initial point the comparison is $\(d_0 - p\)alpha + q = 1 + 0.195 alpha gt.eq u$. For $p = 0$ use the same intersection estimate as in the cheap case. This gives the placement.

Suppose finally $a < b < 1$, taking the larger first set to be $D$. We need the following modifications of #link(<ch-levels>)[§17].

- For $p lt.eq q$ use a crossing matching of mass $0.99$, sufficient in the tiny case. In the large case the final estimate becomes $d_0 + 0.189\/alpha + 2.006 alpha > 3$.
- In the quantile calculation (3)--(4) take a matching of mass $0.99$ across $D'$ avoiding the exceptional endpoints. This is available since $n - d_0 - 1 > 1.004$ and $n - 3.2 > 1 - delta$. The same estimate (4) holds with $Z$ integrated over this matching. In detail, write $P = p u + q y - Delta$ and integrate (5) of §15. This gives #formula("", $display(q u lt.eq 0.01 q u + q integral_M R_(i j) + 0.99 Delta +\(p - H - 2 q\)_(+) Z .)$) There is room for $0.01 u$ beyond the two baseline units in $D'$, so (4) follows without dividing by the matching mass.
- For the geometric calculation replace $0.8$ in $K_r\,K_0$ by $3 - d_0 = 0.805$. At a bad level the same reasoning gives $i_r lt.eq i_(beta r) < delta$ and $k = K_r < 0.806$. The empty cut is still forbidden. The remaining independent exterior set has mass at least $n - 4 + k - delta$, hence #formula("", $display(A_(beta r) gt.eq n - 3 + k - delta - z_0\,#h(2em) A_(beta r) - K_(beta r) gt.eq 0.394 + k .)$) The latter surplus persists whenever a later inside cheap set has mass below $delta$. Otherwise the surplus is at least $d_0 - 2 + z_0$, by expansion for small sets and $2 A - 3 gt.eq 2 d_0 - 3$ for sets larger than one, using $z_0 < 0.806$. It is also at least $2\(n - 3 + k - delta - z_0\)- 3$. Taking respective weights $2\/3\,1\/3$ gives a lower bound $\(2 k - 0.211\)\/3$. This and $0.394 + k$ are at least $k - 0.394$, since $k < 0.806$. Thus the first successor and all later terms still cover $k$ at $beta gt.eq 1\/2$, using zero in place of a negative lower bound. The case $beta = 1$ cannot have a bad level.

Finally in #link(<ch-combine>)[§19] use $\|D\|= d_0$ and $\|E\|gt.eq 2 + 4 delta$, restricting $\|E\|lt.eq d_0$. Replace the two uses of a unit crossing at $E$ by (4) of §9 with coefficients $a\,b lt.eq 1$ on $E$. This applies to the original prices if $P = 0$ and to the residual prices for $ell = 0$ since every edge inequality there survives. For (3) the actual crossing available above suffices.

Take $\|S\|= d_0$ and $y =\(x - 1.39 + delta\)_(+)$, with last loss coefficient $0.805$. In the first comparison $C = d_0 alpha +\(x - b\)_(+)\(beta - alpha\)_(+)$ still dominates $1 -\(2 - x\)beta$ since $x lt.eq d_0$. At $x gt.eq 2$ we have $y lt.eq 0.805 + delta < 1$. For $x < 2$ and $y > 0$ the kink test is #formula("", $display(0.195 C - y\(1 - C\)med gt.eq med y^2 -\(0.415 + delta\)y + 0.195\(0.39 - delta\)> 0 .)$) In the last comparison with $u lt.eq 1$, $d_0 alpha > 0.805$ when $alpha > 1\/2$. With $u > 1$ the low level deficit is at most $0.805 + delta$ and $d_0 - nu = 0.195 + 1\/alpha$ covers the last interval. All other estimates are unchanged.

Every branch distribution has now given an embedding, contradicting simultaneous activity. $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[27 #h(6pt) / #h(6pt) TEMPLATE]
#v(-3pt)
= Which trees can approach the bound?
<ch-template>
Let $T$ have parts $X\,Y$ of sizes $k\,l$, where $k arrow.r oo$ and $l\/k arrow.r 2$. A label is a two-element subset of $\[7\]$, written for instance $12$. In the line graph coloring, labels that meet (including equal labels) give red edges. Disjoint labels give blue edges.

== The structure of an avoiding sequence
<ch-template-the-structure-of-an-avoiding-sequence>
Suppose a coloring on $\(4.2 + o\(1\)\)k$ vertices avoids $T$ in both colors. After interchanging colors if needed, there are 21 classes of size $\(0.2 + o\(1\)\)k$, one for each label, covering all but $o\(k\)$ vertices. Each class member has at most $o\(k\)$ incorrect incidences to the classes in total. Also there is an edge $x y$ of $T$ with $x in X$, $y in Y$ and #formula("1", $display(d_T\(x\)= l - o\(k\)\,#h(2em) d_T\(y\)= k - o\(k\).)$) All error estimates over classes and their members are uniform.

To see this, pad the parts by leaves to $k'\,2 k'$ for $k' = max\(k\,ceil.l l\/2 ceil.r\)$. The enlarged tree is still avoided and $k'\/k arrow.r 1$. Once (1) holds for it, the centers are original vertices, and deleting $o\(k\)$ leaves recovers (1) in $T$. So take $l = 2 k$ in the proof.

Work on subsequences, measuring mass in units of $k$. By #link(<ch-active>)[the two-color argument], after passing to a subsequence at least one color, say blue, has maximum degree at most $2 + o\(1\)$ upon deleting $o\(k\)$ vertices. The #link(<ch-cap>)[degree-cap argument] now gives the stated coloring up to $o\(k^2\)$ edits. Discard vertices incident with more than the square root of the edit density in mass of edits to obtain the uniform version. We use only these remaining vertices below. They will be called regular. It suffices to recover the assertions on a further subsequence of every subsequence, since for each finite instance we can minimize the maximum error over the finitely many choices of colors, classes and tree edge.

== A placement with room for the omitted branches
<ch-template-a-placement-with-room-for-the-omitted-branches>
Suppose along some subsequence that the mass of nonleaves is at least a fixed $beta > 0$, where we can take $beta lt.eq 1$. Put $epsilon.alt = 10^(- 5)$ and $lambda = epsilon.alt beta\/100$. Use the #link(<ch-highmin-a-decomposition-of-the-tree>)[bounded decomposition] with branch size at most $tau k$, where $tau$ is sufficiently small compared with $lambda^2$. Choose the path cutoff so that the mass deleted, with off-path branches, is below $lambda$. The number of hubs and cuts is bounded independently of $k$. Include the dummy singletons for hubs and deletions.

Let $z$ be the mass of vertices other than branch roots. Then $z gt.eq beta\/3$. In fact, apart from hubs, deleted vertices and at most two surviving path neighbors per cut, each original nonleaf is in a branch with a child. Choosing one child gives distinct nonroots.

The hubs in $X\,Y$ are assigned labels $12\,13$ respectively. For the branches write $D\,E$ for the sets of labels meeting $12\,13$ respectively. Most branches will use just one label for their $Y$ vertices, in $D$, and one for their $X$ vertices, in $E$. These labels must meet. The following law on ordered pairs of labels $\(Y\,X\)$ gives each displayed pair probability $1\/10$. #formula("2", $display(\(13\,12\)\,quad\(23\,12\)\,quad\(1 i\,3 i\)\,quad\(2 i\,3 i\)quad\(4 lt.eq i lt.eq 7\).)$) At the masses $2\,1$ every one of the 15 labels of $D union E$ has expected load $0.2$.

With probability $epsilon.alt$ for each nonsingleton branch use a different assignment. Put its root at $14$ and every other vertex at $45$. This respects both types of attachment. The exterior label $45$ receives expected mass $epsilon.alt z$. We show how to change the conditional law (2) on the ordinary assignments to put expected load #formula("", $display(\(3 - epsilon.alt z\)\/15)$) on each of the original 15 labels.

Direct an arc from $r$ to $s$ if in one of the original atoms of (2) one side can be changed from $r$ to $s$ keeping the other fixed, with legal labels and intersection. Every occupied $Y$ label can go to $13$, since the $X$ label meets $13$. Every occupied $X$ label can go to $12$. From $\(13\,12\)$ we can go from $13$ to every label in $D$ and from $12$ to every label in $E$, including both directions between $12$ and $13$. Thus these arcs give a strongly connected graph. Before rebalancing, the total positive deviation from the desired loads is at most $3 epsilon.alt$. Indeed the mass removed from (2) is at most $3 epsilon.alt$, and its replacement inside together with the lowering of the targets equals that removed mass. Send surpluses to deficits along simple directed paths. Moving mass $v$ on an arc uses $v$ divided by the expected ordinary mass of the relevant part as probability taken from the original atom and added to the changed pair. Each denominator is at least $1 - epsilon.alt$. Even summing over all arcs costs at most $14 dot.op 3 epsilon.alt\/\(1 - epsilon.alt\)< 1\/10$ in probability. The adjusted law is therefore nonnegative.

Use independent assignments for the different branches. The variance of the mass at each label is at most $tau dot.op 3$ by summing squares of branch masses. Chebyshev\'s inequality and a union bound give an assignment within $lambda$ of every expectation. The saving on each of the 15 labels before rounding is at least $epsilon.alt beta\/45 > 2 lambda$. The exterior label uses at most $3 epsilon.alt + lambda$. Omit dummies, place the bounded hub forest and grow the attached trees from their hubs in red. Insert each deleted path vertex in a class whose label meets the two labels of its path neighbors, and grow its off-path branches inside that same class. Such a label exists for any two pairs. Each choice loses at most $o\(k\)$ possible vertices to wrong colors or equality with a prescribed neighbor. The strict saving covers these losses, the bounded hubs and all deletions. This gives a red copy.

== Leaf demands
<ch-template-leaf-demands>
Consequently the number of nonleaves is $o\(k\)$. Give each nonleaf weight equal to its number of leaf neighbors divided by $k$. The nonleaves in $X$ have total weight $2 - o\(1\)$ and those in $Y$ have weight $1 - o\(1\)$. Suppose one side has its largest weight bounded away from its total by a fixed $d > 0$. Shrink $d$ below $1\/4$. Split this side into two groups of weight at least $d\/2$ by taking a minimal initial segment of weight at least $d\/2$. Keep the other side together. Assign the three groups the three labels $12\,13\,14$. All required edges are red up to $o\(k\)$ exceptions at each vertex, so the forest of nonleaves can be placed greedily.

For the remaining leaves use Hall\'s theorem. Each group alone sees at least $2.2 - o\(1\)$ in red from any one of its vertices, enough for its total weight. For any two distinct groups a vertex from each sees in union at least $3 - o\(1\)$, while the omitted group has weight at least $d\/2$. All three see at least $3.6 - o\(1\)$, since just the three labels inside ${ 5\,6\,7 }$ miss them all. The occupied vertices cost only $o\(1\)$. These checks apply to any subset of leaves by considering the groups of their parents.

It follows that on each side one nonleaf carries all but $o\(1\)$ of its weight. If these two vertices are nonadjacent, use $12\,34$ for them and $13$ for all remaining nonleaves. The placement still works. The two main labels together see $3.6 - o\(1\)$, and any set missing either main group has total weight at most $2 + o\(1\)$. So the two heavy vertices must be adjacent, giving (1). $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[28 #h(6pt) / #h(6pt) EXACT]
#v(-3pt)
= Exact reduction to the central edge
<ch-exact>
Let $S\(n\,m\)$ be two adjacent centers with $n\,m$ private leaves respectively. Write $R\(T\)$ for the diagonal Ramsey number. Suppose $T$ has parts $X\,Y$ of sizes $k\,l$ with $l gt.eq k$. The #strong[central double star at $x y$], where $x in X\,y in Y$ are adjacent, is the subtree induced by the union of their open neighborhoods. It is $S\(alpha - 1\,beta - 1\)$ for $alpha = d_T\(x\)$ and $beta = d_T\(y\)$.

== Exact transfer on a sequence
<ch-exact-exact-transfer-on-a-sequence>
Take $k arrow.r oo$, $l\/k arrow.r 2$. Suppose a coloring of order $\(4.2 + o\(1\)\)k$ has no monochromatic $T$. Then, for all sufficiently large indices, it also avoids the central double star at an edge with #formula("1", $display(alpha = l - o\(k\)\,#h(2em) beta = k - o\(k\).)$) This edge is unique in the sense that any two choices satisfying (1) along the sequence eventually agree. Indeed two vertices on one side cannot share two neighbors in a tree.

Use #link(<ch-template>)[the structure theorem] to find $x y$ and the regular classes, interchanging colors as needed. Only $o\(k\)$ tree vertices are outside the closed neighborhoods of the two centers. The tree also has just $o\(k\)$ nonleaves, since each nonleaf adjacent to a center other than the opposite center has its own child away from both. All estimates of the form $a + o\(1\)$ below use units of $k$. In inequalities involving the integers $k\,l\,alpha\,beta$ we explicitly use vertex counts.

=== Forcing the cap on exceptional vertices
<ch-exact-forcing-the-cap-on-exceptional-vertices>
We claim that the blue degree of #strong[every] vertex is at most $l - 1$ in vertex counts. Suppose some $v$ has blue neighborhood $B$ of at least $l$ vertices. Pass to a subsequence so that its mass tends to $b gt.eq 2$, and its mass in each of the 21 regular classes has a limit. Put $A = V\\\(B union { v }\)$.

We use a simple embedding observation. Given an edge in one color from $v$ to a regular vertex $w$, send the two centers to these vertices in either order. If their degrees in this color exceed their respective tree degrees by fixed positive masses and their neighborhood union has mass exceeding three by a fixed amount, this gives a copy. Grow the tree of nonleaves greedily into the regular vertices, starting at the given edge. Every regular vertex has degree at least $2 - o\(1\)$ in each color there, and $v$ loses only $o\(1\)$ to irregular vertices. Include all leaves not adjacent to the centers at this step, still using just $o\(k\)$ vertices. The two remaining leaf sets fit by the degree and union conditions.

For regular $w$ in $B$ the union $B union N_B\(w\)$ in blue has mass at most $3 + o\(1\)$ with at most $o\(k\)$ exceptions. When $b > 2$ this follows immediately from the observation with $x$ at $v$ and $y$ at $w$. In particular $b lt.eq 3$. For $b = 2$, suppose some positive mass in $B$ gives a fixed union surplus. Take one class $P$ supplying positive mass of these vertices. Pick such a $w$ in $P$. More than one unit by a fixed margin of its blue neighborhood lies outside $B$. So some class $Q$ disjoint in label from $P$ has positive limiting mass outside $B$. Use $v\,w$ as before. In growing the nonleaves and all leaves away from the two centers, use $P inter B$ for the other $Y$ vertices and $Q\\B$ for the other $X$ vertices. This is greedy, since the join is blue except for $o\(k\)$ errors per regular vertex. Place the remaining $X$ leaves outside $B$ at $w$. All $X$ vertices have now avoided $B$, and $B$ has at least $l$ vertices for $Y$, so the last leaves at $v$ fit exactly as required.

For regular $w$ in $A$, apply the observation in red, now sending $y$ to $v$ and $x$ to $w$. The degrees have limiting lower bounds $4.2 - b gt.eq 1.2$ and $2.2$. Thus the red union has mass at most $3 + o\(1\)$.

Write $c\(w\)$ for the mass of $B inter N_B\(w\)$. The preceding two bounds imply, with at most $o\(k\)$ exceptions, #formula("", $display(c\(w\)gt.eq b - 1 - o\(1\)quad\(w in B\)\,#h(2em) c\(w\)gt.eq 1.2 - o\(1\)quad\(w in A\).)$) In the second case the complement of the red union is exactly the blue intersection since $v w$ is red. Counting the same incidences by the blue degrees in $B$, almost all of mass $2 + o\(1\)$, gives #formula("", $display(2 b gt.eq b\(b - 1\)+ 1.2\(4.2 - b\).)$) The right side minus the left is $\(b - 2.1\)^2 + 0.63$. This contradiction proves the claim.

=== Complete joins throughout the graph
<ch-exact-complete-joins-throughout-the-graph>
Now every red degree is at least $\(2.2 - o\(1\)\)k$. For any red edge $v w$, let $U = N_R\(v\)union N_R\(w\)$. If $\|U\|gt.eq k + l$ in vertex counts, then the red graph induced on $U$ has minimum degree at least $\|U\|- 1 -\(l - 1\)gt.eq k$. Map the centers to $v\,w$ and grow all but their pendant leaves greedily inside $U$. The two sets of remaining leaves fit. Indeed both individual degree inequalities have linear slack and the union after these choices contains at least as many unused vertices as there are leaves left.

Hence every red edge has $\|U\|lt.eq k + l - 1$ in counts. Thus every pair of distinct blue nonneighbors has at least $\|V\|- k - l + 1$ common blue neighbors, of mass at least $1.2 - o\(1\)$. This holds for repeated vertices too, by comparison with a red neighbor. Scale the order to mass 21 and use the #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=12")[complete-join stability theorem (§4)]. Its errors tend to zero, hence are eventually within its fixed threshold. We obtain 21 classes, now on #strong[all] vertices and possibly different from the regular classes. Each has mass $0.2 + o\(1\)$. All joins of disjoint labels are blue. At each vertex at most $o\(k\)$ additional edges are blue.

=== Saving every last slot
<ch-exact-saving-every-last-slot>
We strengthen the cap to $alpha - 1$ vertices. Suppose $v$ sees at least $alpha$ vertices in blue. Denote its class by $12$ and choose $w$ in $34$. Map $x\,y$ to $v\,w$. All direct neighbors of $x$ other than $y$ that need children go in $34$. Grow the rest of the branches, leaving only the pendant leaves at the centers for later. Use label $15$ for other $X$ vertices and $26$ for $Y$ vertices not adjacent to $x$. Use only vertices outside $B = N_B\(v\)$ in these last two classes. There is positive mass available, since both meet $12$. All the required joins are complete blue. In particular $15$ is disjoint from $34$ and $26$. The placements so far cost $o\(k\)$ vertices. The remaining leaves at $w$ fit outside $B$, as $N_B\(w\)\\B$ contains at least $\(1.4 - o\(1\)\)k$ vertices. Seven labels are disjoint from $34$ and meet $12$. Write $t_x\,t_y$ for the numbers of nonleaf neighbors of each center apart from the opposite center. Exactly $1 + t_x$ vertices of $B$ have been used, leaving at least $alpha - 1 - t_x$ for the last leaves at $v$. This contradiction gives the stronger cap.

Finally suppose some red edge $v w$ has union $U$ of size at least $alpha + beta$ in counts. It cannot be within a class, where the union has mass at most $2.2 + o\(1\)$. Write the two labels as $12\,13$. Map $x\,y$ to $v\,w$. Put their immediate neighbors requiring children, apart from the two centers, in $14$. Place #strong[every] vertex at distance at least two from ${ x\,y }$ in $45$. This is possible greedily in red since $14$ meets both center labels and $45$, and the class $45$ itself is red up to $o\(k\)$ errors per vertex. Crucially $45$ lies wholly outside $U$. Thus exactly $2 + t_x + t_y$ positions of $U$ have been consumed, leaving at least $\(alpha - 1 - t_x\)+\(beta - 1 - t_y\)$. Its remaining leaves fit by the individual inequalities with slack and the union bound with equality allowed. Thus every red-edge union has at most $alpha + beta - 1$ vertices. This and the blue cap exclude the central double star. $square.stroked.tiny$

== The same avoiding colorings
<ch-exact-the-same-avoiding-colorings>
Fix $0 < d < 1\/4$. Call an edge qualifying if $alpha gt.eq l - d k$ and $beta gt.eq k - d k$. For large $k$ such an edge is unique if it exists, by the same common-neighbor test. There exist $rho'\,xi' > 0$ and $K$ so that for $k gt.eq K$, $\|l\/k - 2\|< rho'$ and every $N gt.eq\(4.2 - xi'\)k$, a coloring on $N$ vertices avoids $T$ #strong[if and only if] there exists a qualifying edge and the coloring avoids its central double star.

One direction follows from containment. If the converse failed for $rho' = xi' = 1\/i$ and $K = i$ for arbitrarily large $i$, restrict the avoiding coloring to $ceil.l\(4.2 - 1\/i\)k ceil.r$ vertices. If there is a qualifying edge, include a monochromatic copy of its double star, which by assumption exists and needs at most $k + l$ vertices. The sequential assertion produces a qualifying edge whose double star is avoided on this restriction. Existence and uniqueness together give a contradiction.

== Uniform consequences
<ch-exact-uniform-consequences>
There are absolute constants $delta > 0$, $rho > 0$, $xi > 0$ and $k_0$ with the following properties for all $k gt.eq k_0$ and $\|l\/k - 2\|< rho$.

+ If an edge $x y$ satisfies $alpha gt.eq l - delta k$, $beta gt.eq k - delta k$, then #formula("2", $display(R\(T\)= R\(S\(alpha - 1\,beta - 1\)\).)$)
+ Otherwise $R\(T\)lt.eq\(4.2 - xi\)k$.
+ The maximum of $R\(T\)$ over the prescribed parts is $R\(S\(l - 1\,k - 1\)\)$. Every maximizing tree has an edge as in part 1.

Indeed along any sequence satisfying (1) with $l\/k arrow.r 2$, the Ramsey number of the indicated double star is $\(4.2 + o\(1\)\)k$. Sandwich it between $S\(2 m\,m\)$ with $m = min\(floor.l\(alpha - 1\)\/2 floor.r\,beta - 1\)$ and with $m = max\(ceil.l\(alpha - 1\)\/2 ceil.r\,beta - 1\)$, and use #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=6")[the double-star theorem (§2)]. A coloring of order its Ramsey number avoiding $T$ would contradict exact transfer. The reverse inequality follows from containment. If no common $delta\,rho\,k_0$ worked in part 1 we could take $delta = rho = 1\/i$, $k gt.eq i$ to contradict this sequential assertion.

Fix this $delta$. If part 2 failed for all sufficiently small $rho\,xi$ and large $k_0$, take $rho\,xi arrow.r 0$ and $k arrow.r oo$. By taking an induced subgraph there would be avoiding colorings of order $\(4.2 + o\(1\)\)k$ with no such edge, contrary to #link(<ch-template>)[the structure theorem]. Finally shrink $rho$ and increase $k_0$ so that $R\(S\(l - 1\,k - 1\)\)>\(4.2 - xi\)k$ by the same sandwich. Part 3 follows from part 1 by monotonicity. This is an existence proof for the interval and thresholds. $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[29 #h(6pt) / #h(6pt) MAXIMUM]
#v(-3pt)
= Maximizers with prescribed part sizes
<ch-maximum>
Let $S\(n\,m\)$ have two adjacent centers with $n\,m$ private leaves. A tree with parts of sizes $k\,l$ has diagonal Ramsey number $R\(T\)$. Take $k$ sufficiently large in what follows. All copies are subgraphs.

== Ratio two
<ch-maximum-ratio-two>
For $k = 5 a + s$, $0 lt.eq s lt.eq 4$, the exact maximum of $R\(T\)$ over trees with parts of sizes $k\,2 k$ is given by this table.

#figure(
  align(center)[#table(
    columns: 6,
    align: (auto,right,right,right,right,right,),
    table.header([$s$], [$0$], [$1$], [$2$], [$3$], [$4$],),
    table.hline(),
    [Maximum minus $21 a$], [$- 2$], [$2$], [$6$], [$10$], [$15$],
    [Number of maximizing trees up to isomorphism], [1], [2], [2], [2], [1],
  )]
  , kind: table
  )

One maximizer is always $S\(2 k - 1\,k - 1\)$. In the three residues with a second, take one of the $k - 1$ private leaves at the smaller center and make it a child of a private leaf of the larger center instead. There are no further maximizers.

This sharpens #link("https://arxiv.org/pdf/1605.03612v1#page=12")[Norin, Sun and Zhao\'s Question 5.2]. It also distinguishes the examples discussed in #link("https://arxiv.org/pdf/2606.11410v1#page=14")[On Balance, p. 14]. Among their trees with a root of degree $2 k$ and the $k - 1$ grandchildren distributed equally among a positive number of its children, only allocation to #strong[one] child attains the maximum for sufficiently large $k$.

== All partitions on one side of two
<ch-maximum-all-partitions-on-one-side-of-two>
For absolute $rho > 0$ and all sufficiently large $k$, take #formula("", $display(\(2 - rho\)k lt.eq l lt.eq 2 k + 1\,#h(2em) n = l - 1 = 10 A + g\,#h(2em) b = k - n\/2 .)$) Here $0 lt.eq g lt.eq 9$. Choose $r = 1$ for $g = 1\,2\,3\,5$ and for $g = 4\,6\,8$ when $b < 2\,3\,1$ respectively. Otherwise take $r = 0$. Put $D = g + 10 r$ and use #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=18")[the threshold table (§6)] for $B_D$. Then #formula("1", $display(max R\(T\)= 21 A + 2 g + 1 - r\,#h(2em)\#{ upright("maximizers up to isomorphism") } = sum_(j = 0)^(b - B_D) p\(j\)\,)$) where $p\(j\)$ is the number of integer partitions, $p\(0\)= 1$. The maximum ranges over trees of parts $k\,l$. For each $j$ in this sum take a vertex $x$ with $l$ neighbors. At one neighbor place $k - 1 - j$ children. At the others place a further $j$ children according to any partition of $j$, using zeros for unused neighbors.

#strong[Proof.] Use #link(<ch-exact-uniform-consequences>)[the uniform transfer theorem] with parameters $delta\,rho_0\,xi\,k_0$. We may shrink the radius here so that $rho < rho_0$ and $b + 1\/2 lt.eq 10^(- 72)\(n - 1\)$. Increase $k_0$ to put $n - 1 gt.eq 10^72$. The #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=15")[residue theorem (§5)] gives the first equality for $S\(n\,k - 1\)$, which attains the maximum. Every maximizer has adjacent centers $x\,y$ of degrees $alpha\,beta$ as in the transfer theorem, and the Ramsey number of $S\(alpha - 1\,beta - 1\)$ attains the maximum too. If $alpha < l$, then by monotonicity and the residue theorem this last number is at most #formula("", $display(R\(S\(n - 1\,k - 1\)\)lt.eq floor.l 2.1\(n - 1\)floor.r + 1 lt.eq floor.l 2.1 n floor.r - 1\,)$) too small.

For $alpha = l$, put $j = k - beta$. A tree with such a vertex $x$ has $k - 1$ edges away from it. Thus every other vertex in its part has degree one. The numbers of children at the neighbors of $x$ determine its isomorphism type. The central double star has parameters $n\,k - j - 1$, so the new value of $b$ is $b - j$. By #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=18")[the plateau theorem (§6)] its Ramsey number stays at the maximum exactly for $0 lt.eq j lt.eq b - B_D$. To see the exclusion even when $b - j$ leaves the stated range, test the first value $B_D - 1$ and use monotonicity. We can take $k_0$ large enough for this test. Conversely each listed tree contains the corresponding double star and thus reaches the maximum.

The cutoff $b - B_D$ is a nonnegative integer and by the choice of radius is less than $\(k - 1\)\/2$ and $l - 1$. The heaviest child group is unique and the other groups give exactly the partitions counted in (1). At $l = 2 k$ the slack values $D$ in order of $s$ are $9\,11\,13\,15\,7$, and $b = 1\/2$. This gives the first table. $square.stroked.tiny$

== Strict growth at the larger center
<ch-maximum-strict-growth-at-the-larger-center>
For all integers $n gt.eq m gt.eq 0$, #formula("2", $display(R\(S\(n + 1\,m\)\)gt.eq R\(S\(n\,m\)\)+ 1 .)$) Indeed set $M = max\(2 n + 2\,n + 2 m + 2\)$. The two elementary tree lower bounds give $R\(S\(n + 1\,m\)\)gt.eq max\(2 n + 3\,n + 2 m + 3\)= M + 1$. For the first use two red cliques of order $n + 1$ and blue edges between them. For the second use red cliques of orders $n + m + 2$ and $m$, with blue edges between them. In either case neither the order of a red component nor the part sizes in blue permit the tree.

For $m = 0$, the pigeonhole principle gives $R\(S\(n\,0\)\)lt.eq 2 n + 2$, which suffices. For $m > 0$ if $p = R\(S\(n\,m\)\)- 1 gt.eq M$, #link("https://arxiv.org/pdf/1605.03612v1#page=4")[Norin, Sun and Zhao, Theorem 2.4] give a graph of order $p$ and maximum degree $n$ or less with common count at least $p - n - m - 1$ on all distinct nonedges. Every vertex has a nonneighbor, so this holds on repeats too. Give any vertex a new nonadjacent twin. Degrees increase by at most one, the common floor does not decrease, and $p - n - m - 1 =\(p + 1\)-\(n + 1\)- m - 1$. Coloring edges blue and other pairs red avoids $S\(n + 1\,m\)$, proving (2) also in this case.

== The two-sided interval
<ch-maximum-the-two-sided-interval>
For some absolute $rho > 0$, all sufficiently large $k$ and $\|l\/k - 2\|lt.eq rho$, set $n = l - 1$, $m = k - 1$ and #formula("", $display(N = R\(S\(n\,m\)\)- 1\,quad C\(n\,N\)= max_(\|G\|= N\
Delta\(G\)lt.eq n) med min_(x eq.not y\
x y in.not E\(G\))\|N_G\(x\)inter N_G\(y\)\|\,#h(2em) J = C\(n\,N\)-\(N - n - m - 1\).)$) The maximum over trees equals $N + 1$. Their maximizing shapes are #strong[exactly] the partition construction of (1) with $0 lt.eq j lt.eq J$. Thus every maximizer has a vertex adjacent to the entire opposite part, on both sides of ratio two. For each $j$ the critical colorings coincide with those avoiding $S\(n\,m - j\)$, and hence are nested decreasingly in $j$.

Indeed #link(<ch-exact-uniform-consequences>)[uniform transfer] gives the value and a central edge of each maximizing tree with $R\(S\(alpha - 1\,beta - 1\)\)= N + 1$. If $alpha < l$, then $R\(S\(alpha - 1\,beta - 1\)\)lt.eq R\(S\(n - 1\,m\)\)< N + 1$ by (2). Hence $alpha = l$. For $0 lt.eq j lt.eq m$, monotonicity and the diagonal reduction give #formula("", $display(R\(S\(n\,m - j\)\)= N + 1 arrow.l.r.double j lt.eq J .)$) Here $N gt.eq max\(2 n + 2\,n + 2 m + 2\)$ throughout by shrinking $rho$ and increasing the threshold on $k$, using the double-star sandwich in §28. In particular $J gt.eq 0$.

As $k arrow.r oo$ and $l\/k arrow.r 2$ one has $J = o\(k\)$. Otherwise there would be graphs of orders $\(4.2 + o\(1\)\)k$ with maximum degree at most $\(2 + o\(1\)\)k$ and nonedge common count at least $\(1.2 + c\)k$ for some fixed $c > 0$. The bound extends to repeats. After scaling to mass 21, #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=12")[stability (§4)] forces class masses $1 + o\(1\)$ and extra degrees $o\(1\)$. On any two distinct intersecting classes there is a nonedge, and its common mass is only $6 + o\(1\)$, a contradiction. Thus we can take $rho$ small enough to ensure $J < k\/10$ uniformly. The partition count follows as before, as does equality of the critical families by #link(<ch-exact-the-same-avoiding-colorings>)[the coloring result]. In particular the only maximizing allocation with equal positive child counts at a vertex of degree $l$ has all $k - 1$ children in a single group. Indeed $J < k\/10$ forces the largest group to contain more than half of them. This is a reduction to the common-neighbor problem on the right. Formula (1) evaluates the cutoff on the left.

== One or two shapes above two
<ch-maximum-one-or-two-shapes-above-two>
For some $eta > 0$ and sufficiently large $k$, take #formula("", $display(2 k + 1 lt.eq l lt.eq 2 k + 1 + eta sqrt(k) .)$) Every maximizing tree is either $S\(l - 1\,k - 1\)$ or the tree formed by moving one of the smaller center\'s leaves as in the first table. The first always attains the maximum. The second attains it exactly when $R\(S\(l - 1\,k - 2\)\)= R\(S\(l - 1\,k - 1\)\)$.

Indeed $h = l - 2 k - 1$. Choose $eta$ small enough that #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=27")[the two-value theorem (§9)] and the corresponding GAP and PERIOD theorems all apply to $h$ and $h + 2$ for $n = l - 1$. The strict inequality there gives $J lt.eq 1$ in the two-sided classification. The maximum equals $1 + floor.l U floor.r$ or $floor.l U floor.r$ with $U = 21 n\/10 - 21 h\/46$. Both the choice of value and the number of maximizers are eventually periodic in the precise sense of #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=33")[the periodicity theorem (§11)]. For the equality test, shifting $h$ by two changes the quotient $t$ by at most one, compensating $S$ by the opposite amount. #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=38")[The integral examples (§13)] give infinitely many parameters with each number of maximizers, even with $h arrow.r oo$.

=== Where a second shape can occur
<ch-maximum-where-a-second-shape-can-occur>
Put $P = 115 { U }$, an integer from zero to 114. A tie can occur only if #formula("4", $display(23 lt.eq P lt.eq 92 quad upright("or") quad 10 divides n\,quad h equiv 44 med\(mod med 46\) .)$) Every parameter in the second family gives a tie. Both ends of the interval in (4) give ties for infinitely many $k$.

Indeed, replacing $h$ by $h + 2$ decreases $U$ by $105\/115$. If $P < 105$, the integer part drops by one. A tie needs the lower choice first, then the upper one, at residues $P\,P + 10$. By #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=29")[the first gap theorem (§10)] we need $P lt.eq 92$ and $P + 10 gt.eq 33$. For $P gt.eq 105$ the integer part stays fixed, and the first value is the upper choice. The next residue $P - 105$ is at most nine, so the next value can be upper exactly in the zero case in that theorem. Finally take $h = 0$ with $n equiv 2\,8 med\(mod med 10\)$ respectively for $P = 23\,92$. Both give ties by #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=18")[the plateau table (§6)] at $D = 12\,18$. This proves sharpness of the interval as an outer bound. We do not infer sufficiency at intermediate residues.

== Critical colorings
<ch-maximum-critical-colorings>
For all parameters in (1), put $N = max R\(T\)- 1$ and fix a maximizing tree with index $j$. Up to interchanging colors, all colorings of order $N$ avoiding this tree are obtained as follows.

+ Select a loopless multigraph $ell$ of size $D$ on seven points. At point $i$ let its degree be $4 u_i$ with $u_i equiv n\/2 med\(mod med 1\)$. Make a class of size $A - r + u_i + u_h - ell_(i h)$ for each pair $i h$. Color all joins of disjoint labels blue.
+ On the remaining pairs choose extra blue edges, using at most $ell_e$ at each vertex in class $e$. Give every remaining red pair between distinct classes $e\,f$ at least #formula("3", $display(ell\(e union f\)- u\(e union f\)-\(b - j\))$) common blue neighbors beyond the mandatory common classes. Here the sums count multigraph edges within the triple and point weights on it respectively. No condition on extra common neighbors is needed inside a class.

Indeed the degrees in each listed tree satisfy (1) of #link(<ch-exact>)[the sequence theorem] up to a fraction at most $rho\/2 + o\(1\)$ of $k$. Shrink the radius further as necessary to apply #link(<ch-exact-the-same-avoiding-colorings>)[the same-coloring conclusion] at $N$ with $d = 1\/8$. This works uniformly because $N\/k$ can be made as close to $4.2$ as desired by that choice. By #link("https://arxiv.org/pdf/1605.03612v1#page=3")[Norin, Sun and Zhao, Lemmas 2.2 and 2.3], avoidance of $S\(n\,k - j - 1\)$ is equivalent after a color choice to the blue degree cap $n$ and common count at least $N - n - k + j$ on distinct nonedges. In fact $N$ exceeds $max\(2 n + 2\,n + 2\(k - j - 1\)+ 2\)$, and every red degree then exceeds $n$. The slack equations and (1) of #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=18")[the local constraints (§6)] give exactly the two steps, in both directions.

In particular, all maximizing shapes with the same $j$ have identical critical colorings. The families are nested as $j$ increases. Every critical coloring has a monochromatic system of complete joins between disjoint labels and maximum extra degree at most 18. The number of extra edges need not be bounded independently of $k$. For example, $g = 2$, $b = 0$, $j = 1$ gives $D = 12$ and the six perfect matchings in #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=18")[the constructions (§6)].

#pagebreak(weak:true)
#small(tint:ocean)[30 #h(6pt) / #h(6pt) MULTIPLICITY]
#v(-3pt)
= How many maximizing trees are there?
<ch-multiplicity>
== A criterion and a growth rate
<ch-multiplicity-a-criterion-and-a-growth-rate>
Keep the neighborhood of ratio two from #link(<ch-maximum-the-two-sided-interval>)[MAXIMUM], shrinking it as necessary. Use $n = l - 1$, $m = k - 1$, and set #formula("", $display(z_n = 1 + k / n arrow.r z\,#h(2em) N = R\(S\(n\,m\)\)- 1 .)$) Here $l\/k arrow.r 1\/\(z - 1\)$. We consider all integer sequences with $k arrow.r oo$ and this limiting part ratio in a sufficiently small open neighborhood of two. The endpoint statements below also assume the limiting ratio belongs to this neighborhood.

Let $F\(d\)$ be the supremum, over finite simple graphs with vertex masses totaling one and maximum weighted degree at most $d$, of the minimum common-neighbor mass on nonedges including repeats. Let $F\(d -\)$ use a strict cap. Put #formula("", $display(u = lim N\/n\,#h(2em) d = 1\/u\,#h(2em) z_0 = u\(1 - F\(d\)\)\,quad z_1 = u\(1 - F\(d -\)\).)$) By #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=47")[the plateau formula (§17)], $u$ is the unique height with $z_0 lt.eq z lt.eq z_1$, and $u > max\(2\,2 z - 1\)$ here. Indeed this last strict inequality holds at $z = 3\/2$ by the Kneser result, with $u = 21\/10$. It persists by continuity of $Phi\(1\,z\)$ there. For $z' gt.eq z > 0$ the same supremum of minima gives $Phi\(1\,z\)lt.eq Phi\(1\,z'\)lt.eq\(z'\/z\)Phi\(1\,z\)$. The diagonal identity uses $1 + m\/n$ instead of $z_n$, which gives the same limit.

Let $A\(k\,l\)$ count the maximizing trees up to isomorphism. Write $C\(n\,P\)$ for the largest common count possible at #strong[order $P$ and cap $n$], in the argument order of MAXIMUM. For $P > n + 1$ including repeats does not change this number. We have #formula("", $display(J = C\(n\,N\)-\(N - n - k\)\,#h(2em) A\(k\,l\)= sum_(j = 0)^J p\(j\).)$) If $J arrow.r oo$, then #formula("5", $display(A\(k\,l\)tilde.op frac(exp\(pi sqrt(2 J\/3)\), 2 pi sqrt(2 J)) .)$) In particular the #strong[largest subsequential limit], over all sequences giving the specified $z$, is #formula("6", $display(sup limsup frac(log A\(k\,l\), sqrt(n)) = pi sqrt(2 / 3\(z - z_0\)) .)$) Positive exponential rates on this scale occur only on a nontrivial plateau, at a rational $u$, and away from its left endpoint in the variable $z$.

For (5), the difference between the displayed equivalent at consecutive positive integers $J\,J - 1$ is asymptotic to $p\(J\)$ by the #link("https://dlmf.nist.gov/27.14#E8")[Hardy--Ramanujan formula]. Indeed the logarithmic derivative of the equivalent is $pi\/sqrt(6 J) - 1\/\(2 J\)$. Sum the differences. Consequently $log A = pi sqrt(2 J\/3) + O\(log\(J + 2\)\)$ even for bounded $J$. Now #formula("", $display(0 lt.eq J\/n = z_n -\(N\/n\)\(1 - C\(n\,N\)\/N\)\,#h(2em) C\(n\,N\)\/N lt.eq F\(n\/N\).)$) Right continuity gives $limsup J\/n lt.eq z - z_0$ for every such sequence. This proves (6) at $z = z_0$.

Suppose $z > z_0$. Then $d$ is a jump, hence rational. By the #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=50")[integer approximation (§18)] take $n$ on a subsequence with $u n$ integral and $C\(n\,u n\)\/\(u n\)arrow.r F\(d\)$. Choose $k = floor.l\(z - 1\)n floor.r$. For large $n$, order $u n$ is feasible since $F\(d\)> 1 - z\/u$. No order $P > u n$ is feasible since #formula("", $display(1 - frac(n + k, P) > 1 - z\/u gt.eq F\(d -\))$) and $n\/P < d$. Throughout, at orders near $u n$ we use the #link("https://arxiv.org/pdf/1605.03612v1#page=4")[diagonal reduction]. The two elementary terms are smaller by a fixed linear margin. Thus $N = u n$ and $J\/n arrow.r z - z_0$ as needed.

== The entire set of limiting rates
<ch-multiplicity-the-entire-set-of-limiting-rates>
Inside an open plateau, on each compact subinterval in the stated range of ratios, there is a single finite table. Its entries have the following description.

- Take $n$ modulo one fixed integer. Apart from finitely many values of $z$ on the compact subinterval, the exact difference $floor.l u n floor.r - N$ is eventually constant on this progression for every sequence with the given limit. Also $J\/n$ tends to $z - c$ for a constant $c < z$. The same entries work on each component between the finitely many exceptions.
- At each exceptional value there can be a second limit for $J\/n$ on that progression. The second limit is always #strong[zero], and the rule below determines exactly when both occur.
- At the right endpoint $z_1 > z_0$ the full set of limits over all progressions is at most countable, contains zero, and has no possible accumulation point except zero. At $z_0$ only zero occurs.

These statements describe the limits of $log A\/sqrt(n)$ by applying $t mapsto pi sqrt(2 t\/3)$. In particular on the open plateau, outside a locally finite set, #strong[every] sequence has $log A$ bounded above and below by positive constant multiples of $sqrt(n)$.

To prove this, work first on a compact subinterval of $\(z_0\,z_1\)$ and let #formula("", $display(P_i = floor.l u n floor.r - i\,#h(2em) v_i\(n\)= C\(n\,P_i\)\/P_i\,#h(2em) a = 1 - z\/u .)$) We need only $0 lt.eq i lt.eq I$ for a fixed $I$ such that $liminf v_I\(n\)$ exceeds every required $a$ on the subinterval. For this choose a fixed unweighted graph of order $v$ at cap $d$ with floor above all these values, possible by rational replication in #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=47")[JUMPS (§17)]. Blow it up to $v floor.l u n\/v floor.r$ and delete fewer than $v + 1$ vertices to reach $P_v$. This gives $I = v$. The same argument works on any compact subinterval of $\(z_0\,z_1\]$, even with the right endpoint included. Deleting one vertex costs at most one common neighbor, so any joint limits $lambda_i$ of $v_i\(n\)$ are nondecreasing in $i$.

For an interior $z$, all orders above $P_0$ are infeasible eventually, since $z_n < z_1$. Test $P_i$ by #formula("7", $display(v_i\(n\)gt.eq 1 -\(n + k\)\/P_i .)$) The right side tends to $a$. Split by the denominator of $u$ so these orders are affine in the progression parameter. Choose $theta$ strictly between $F\(d -\)$ and the smallest $a$ under consideration. The #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=50")[bounded correction theorem (§18)] gives one common period after which all $max\(theta\,v_i\)$ have limits on each progression. Denote the truncated limits by $lambda_i$ too. Truncation preserves all comparisons with $a$. Define #formula("", $display(i_(+) = min { i : lambda_i > a } .)$) If no $lambda_i = a$, then $N = P_(i_(+))$ eventually and #formula("8", $display(J\/n arrow.r u\(lambda_(i_(+)) - a\)= z - u\(1 - lambda_(i_(+))\).)$) The excluded equalities give the finite list of exceptions. Even at equality a positive subsequential limit forces the same $i_(+)$, since it requires strict limiting slack in (7), and $i_(+)$ itself eventually works. Any earlier successful order has zero limiting slack. If some $lambda_i = a$, both limits occur. Choose $k$ so $z_n$ approaches $z$ from either side, with distance tending to zero more slowly than every error $\|v_i\(n\)- a\|$ at the equalities and than $1\/n$. The rounding of $k$ does not affect these strict comparisons. From above the first equality succeeds. From below they all fail, giving (8). This proves the table description without requiring a decision rule for the exact offset at a collision.

At $z = z_1$ use untruncated joint subsequential limits. An order $N > u n$ forces $C\(n\,N\)\/N lt.eq F\(d -\)= a$, hence $J\/n arrow.r 0$ on those indices. For $N lt.eq u n$ the same argument gives only (8) or zero. Each joint limit actually gives its positive value (8), by approaching $z_1$ sufficiently slowly from below along its subsequence. Zero is possible on every fixed arithmetic progression of $n$. Take $P = floor.l u n floor.r + 1$. Then $C\(n\,P\)\/P arrow.r F\(d -\)$ by the strict cap and by replicating any fixed graph strictly below $d$ as equally as possible. Set $k = P - n - C\(n\,P\)$, so $z_n arrow.r z_1$ and $N gt.eq P$. Finally, for any fixed positive lower bound on (8) only finitely many limiting values of $lambda_(i_(+))$ matter, by the same bounded correction theorem applied above $F\(d -\)$. This proves the assertion about accumulation points. None of these arguments requires that $F\(d\)$ itself be attained by a finite graph.

== A smaller scale just above part ratio two
<ch-multiplicity-a-smaller-scale-just-above-part-ratio-two>
Put $h = l - 2 k - 1 = n - 2 m - 2 gt.eq 0$ and suppose $h = o\(n\)$. Then #formula("9", $display(J = O (1 + h^2 / n (h / n)^(19\/40)) .)$) If $h gt.double n^(101\/141)\(log n\)^(40\/141)$, with the ratio tending to infinity, then $J = o\(h^3\/n^2\)$. For $h lt.eq kappa sqrt(n)$ with sufficiently small $kappa > 0$, #link(<ch-maximum-one-or-two-shapes-above-two>)[MAXIMUM] gives the stronger $J lt.eq 1$.

In fact $J = o\(n\)$ by MAXIMUM or by (6), since at $z = 3\/2$ we have $d = 10\/21$, $F\(d\)= 2\/7$, $z = z_0$. Keep $n$ fixed and replace $m$ by $m - J$, preserving $N$ by the exact classification. The two arguments $h\,h + 2 J$ of the #link("https://github.com/colinvkim/math/blob/main/graph-theory/double-star-boundary/paper.pdf#page=24")[upper curve (§8)] $N_(*)\(h\)$ are both $o\(n\)$. Uniformly between them, #formula("", $display(N'_(*)\(h\)= - 21\/46 + o\(1\))$) by implicit differentiation of (1) there. Consequently #formula("", $display(\(21\/23 + o\(1\)\)J = N_(*)\(h\)- N_(*)\(h + 2 J\)lt.eq N_(*)\(h\)- N .)$) Both claims follow by the two error estimates on that curve. This argument needs the lower construction at the original parameter only.

#pagebreak(weak:true)
#small(tint:ocean)[SOURCES]
#v(-3pt)
= References and scope

#link("https://arxiv.org/pdf/1605.03612v1#page=12")[Norin, Sun and Zhao],
_Asymptotics of Ramsey numbers of double stars_, Question 5.2.
They ask for $1.4n+o(n)$ in terms of the tree order $n=3k$.
Their Question 5.1 concerns two numbers of private leaves in
ratio two. In a tree with parts $k,2k$, the corresponding
double star has $2k-1,k-1$ private leaves. Their Theorem 2.4
is used for the graph formulation. See also
#link("https://www.dim.uchile.cl/~mstein/Tree_survey.pdf#page=18")[Stein, Question 7.2].

#link("https://arxiv.org/pdf/2606.11410v1#page=14")[Das, Reed and Skokan],
_On Balance, To What Degree is Burr's Conjecture True?_,
Theorem 1.1 and the concluding questions. The excess over
Burr's bound is linear at this ratio. The coefficient is
essential. Their family with equal positive child counts
contains a maximizer here when all grandchildren have
the same parent. See _Ramsey numbers of lopsided trees_
for a different outcome at large part ratios.

#link("https://arxiv.org/pdf/2509.07934#page=2")[Montgomery, Pavez-Signé and Yan],
Theorem 1.1, and
#link("https://arxiv.org/pdf/2511.15673#page=4")[Yan], Theorem 1.6,
give results with degree restrictions on the trees.
The trees forcing the lower bound here have degree
asymptotic to two thirds of their order.

#link("https://dlmf.nist.gov/27.14#E8")[Hardy and Ramanujan],
partition asymptotic as given in DLMF 27.14.8. We use this
formula for the growth of the multiplicity.

#sub[Companion results]
_Double stars at the two-to-one boundary_ supplies the sharp
coefficient in §2, the complete joins in §4, the integer values in
§§5–6 and the rate calculation in §§17–18. References to that
paper in the text give its section numbers. Its finite flag
inequality is checked by two integer implementations.
The Lean work there treats the double-star bound with an
explicit finite premise. The branch allocation, the exact
transfer and the resulting classifications here are written
proofs. Neither the radius of the interval nor the starting
value of $k$ is made explicit.

The named sections use local equation numbers. In particular
early sections reuse letters for masses in units of $k$.
The guide at the beginning explains which estimates enter
the three final allocation cases.
