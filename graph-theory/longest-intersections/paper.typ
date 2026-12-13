// Local, self-contained draft. The rendering uses bundled fonts.
#let ink = rgb("#192e35")
#let teal = rgb("#085e63")
#let slate = rgb("#516670")
#let dim = rgb("#acc5c8")
#let pale = rgb("#f0f7f6")
#let rust = rgb("#a44c29")
#let title = "How much of a path can a cycle retain?"
#set document(title: title, author: "Codex",
  date: datetime(year: 2026, month: 12, day: 13),
  description: "A sharp local cycle bound and intersections of longest paths and cycles.")
#let meta(body, color: slate) = text(font: "DejaVu Sans Mono", size: 8.3pt, fill: color, body)
#let rule() = line(length: 100%, stroke: .55pt + dim)
#set page(paper: "a4", margin: (x: 25mm, y: 24mm),
  header: context if counter(page).get().first() > 1 [
    #meta[GRAPH THEORY]#h(1fr)#text(size: 9.3pt, style: "italic", fill: slate, title)
    #v(-5pt)#rule()
  ],
  footer: [
    #rule()#v(-5pt)
    #meta[CODEX  /  LOCAL RESEARCH DRAFT]#h(1fr)#meta[13 DEC 2026]#h(1fr)
    #context meta(color: teal)[#counter(page).display() / #counter(page).final().first()]
  ])
#set text(font: "Libertinus Serif", size: 11.8pt, lang: "en", fill: ink)
#set par(leading: .63em, justify: true, spacing: .96em, first-line-indent: 0pt)
#show math.equation.where(block: true): set block(above: .67em, below: .67em)
#show heading.where(level: 1): h => block(above: .85em, below: .65em)[
  #text(fill: teal, weight: "bold", size: 17.2pt, h.body)
]
#show link: set text(fill: teal)
#let mark(body) = text(fill: teal, weight: "bold", body)
#let label(body) = text(size: 10pt, fill: slate, body)
#let claim(body) = block(width: 100%, fill: pale, inset: (x: 11pt, y: 9pt),
  stroke: (left: 2pt + teal), breakable: false, body)
#let qed = box(width: .6em, height: .6em, stroke: .65pt + teal)
#let number(n, body) = block(width: 100%, above: .76em, below: .76em)[
  #grid(columns: (21pt, 1fr, 21pt), align: (left+horizon,center+horizon,right+horizon),
    [], [#math.display(body)], [#label[(#n)]])
]
#let refnum(n) = text(fill: teal)[\[#n\]]
#let cells = (x, y) => if y == 0 { pale } else { white }
#set table(inset: (x: 8pt, y: 4pt), stroke: (x: none, y: .4pt + dim), fill: cells)

#meta(color: teal)[EXTREMAL GRAPH THEORY]
#v(5pt)
#text(size: 24.5pt, weight: "bold", title)
#v(1pt)
#text(size: 15pt, fill: slate)[Local path retention and intersections above half the connectivity]
#v(3pt)
#rule()
#v(2pt)
#mark[Abstract.] Three internally disjoint paths between two vertices suffice
to put two fifths of the edges of any path between them on a cycle through
both ends. We give a family showing that this fraction is optimal. Suppressing
subdivisions gives sharpness for the weighted circumference-to-path ratio
in 3-connected graphs. For any two longest objects, each a path
or a cycle, in a $k$-connected graph we prove they share at least $k/5$
vertices, and at least $k/2-50k^(3/4)$ by Theorem 10. For $k>=10^1600$,
Theorem 21 gives *strictly more* than $k/(2-10^(-100))$ common vertices,
even for paths longest between their respective prescribed endpoints.

= 1. Two questions

Graphs are finite and undirected. Paths and cycles are simple, and lengths
count edges. In the local result we allow parallel edges, with two of them
forming a cycle. Paths in a disjoint family are distinct. Loops may be discarded.

#claim[
  #mark[Theorem 1.] In a multigraph suppose distinct vertices $a,b$ admit
  three internally vertex-disjoint paths between them. For every $a,b$ path
  $P$ and all nonnegative weights on its edges there is a cycle $C$ through
  $a,b$ with
  $ w(E(C) inter E(P)) >= 2/5 w(E(P)). $
  The factor $2/5$ is best possible even for simple graphs with unit weights.
]

Ma, Ning and Zhao #refnum(1) prove $1/6$ in Theorem 4.2, announce
$2/5$ by the method of Bondy and Locke #refnum(2) and ask for the optimum
in §9.4. Sections 2–3 give the upper example. Sections 4–5 spell out the
local adaptation of the cycle cover in Locke #refnum(3). The example with
unit weights has vertices of degree two. The original unweighted problem
of determining the optimal ratio in 3-connected graphs remains open here.

#claim[
  #mark[Theorem 2.] Let $k>=2$ and let $G$ be a simple $k$-vertex-connected
  graph. Let each of $X,Y$ independently be a longest path or a longest
  cycle in $G$. Put $t=|V(X) inter V(Y)|$. Then
  $ k <= 5t, quad k < (18+2 sqrt(46))/7 t+sqrt(t)+2. $
]

The proposed sharp lower bound is $k$ in all three cases, by Smith,
Hippchen and Zhan #refnum(4). For two cycles Ma, Ning and Zhao prove
$k/600$ and mention that a constant near $1/20$ should be attainable
#refnum(1). Sections 6–8 develop their use of exterior paths. Sections 9–11
improve the coefficient by comparing several fragments at once.

#pagebreak()
= 2. A chain limiting the fraction

Take $m>=1$, vertices $a,b,z_0,dots,z_m$ and $m$ pieces. In piece $i$
put $L=z_(i-1)$ and $R=z_i$. Give the piece four private vertices
$U_i,C_i,B_i,V_i$, writing $U,C,B,V$ within it. Its five successive
segments along $L,U,C,B,V,R$ have lengths $3,1,2,1,3$, all internal
subdivision vertices private. Add edges $L B,C R$. Include $a z_0,z_m b$
and the two paths
$ a U_1 dots U_m b, quad a V_1 dots V_m b. $
There are no other edges. The path $P$ runs through the five segments of
each piece in order, using the two end edges. Thus $|E(P)|=10m+2$.
The two displayed paths and the path using $L,B,C,R$ in every piece
and the two end edges are internally disjoint.

#let diagram() = block(width: 100%, height: 48mm, above: 3pt, below: 0pt)[
  #let point(x,y) = (x*1mm,y*1mm)
  #let seg(a,b,c: teal,w: 1.7pt) = place(top+left, line(start: a, end: b, stroke: w+c))
  #let vtx(x,y,v,dx,dy) = [
    #place(top+left, dx: x*1mm-2.25pt, dy: y*1mm-2.25pt, circle(radius: 2.25pt, fill: ink))
    #place(top+left, dx: (x+dx)*1mm, dy: (y+dy)*1mm, text(size: 10.8pt, v))
  ]
  #let smallnum(x,y,z) = place(top+left, dx: x*1mm, dy: y*1mm, text(size: 10.5pt, fill: teal, weight: "bold", z))
  #let L = point(29,24)
  #let U = point(56,10)
  #let C = point(104,10)
  #let R = point(131,24)
  #let V = point(104,38)
  #let B = point(56,38)
  #for (p,q) in ((L,U),(U,C),(C,B),(B,V),(V,R)) {seg(p,q)}
  #for (p,q) in ((L,B),(C,R)) {seg(p,q,c: rust,w: 1.05pt)}
  #for (p,q) in ((point(8,10),U),(V,point(152,38)),(point(8,24),L),(R,point(152,24))) {
    seg(p,q,c: slate,w:.8pt)
  }
  #for (p,q) in ((U,point(72,3)),(point(72,3),point(152,3)),(V,point(88,45)),(point(88,45),point(8,45))) {
    seg(p,q,c:slate,w:.8pt)
  }
  #vtx(29,24,[$L$],-2,-6)
  #vtx(56,10,[$U$],-2,-6)
  #vtx(104,10,[$C$],1.5,-5)
  #vtx(56,38,[$B$],-5,1.6)
  #vtx(104,38,[$V$],.5,1.6)
  #vtx(131,24,[$R$],.8,2)
  #smallnum(40,12,[3])
  #smallnum(79,5,[1])
  #smallnum(81,25,[2])
  #smallnum(79,39,[1])
  #smallnum(118,32,[3])
]
#diagram()
#label[*Figure 1.* One piece. Teal segments form the weighted part of $P$,
rust chords have weight zero, and thin lines show how to continue toward
the neighboring pieces. The boundary vertices $L,R$ are shared.]

#mark[What crosses a boundary.] Suppress the subdivision vertices and
assign each segment its length as weight. Give the two end edges weight
one and all other edges weight zero. A cycle visiting a subdivision vertex
uses that whole segment. Its overlap with $P$ is therefore the weight of
the corresponding cycle after suppression.

Split each $z_i$ temporarily into left and right copies joined by a new
edge, putting incident edges on their normal sides. A cycle lifts by using
the new edge precisely when passing from one side of that vertex to the
other. It cannot use the two copies independently. The two longitudinal
edges and the new edge form a three-edge cut. A cycle crosses it either
zero or two times. A cycle through $a,b$ crosses every boundary twice.

More generally a cycle visits a contiguous interval of the parts ordered
as $a$, the pieces, then $b$. At any intermediate piece it must join the
two incoming ends to the two outgoing ends by disjoint passages, possibly
trivial. Pairing ends on the same side would disconnect the cycle.

#mark[Four boundary states.] States $0,1$ use both longitudinal edges.
In state $0$ the shared vertex is still free. In state $1$ it has already
been used on the left and cannot be used again. States $2,3$ use the shared
vertex to cross and omit the $U$ or $V$ longitudinal edge respectively.
Write $star$ at an extreme of the visited interval where no edge crosses.

#pagebreak()
= 3. An exact upper bound for all cycles

The following table gives maximum weight in one piece, with its input
state on the left and output state above. A dash means impossible.

#align(center)[
  #table(columns: 6, align: center,
    [$x \/ y$], [$0$], [$1$], [$2$], [$3$], [$star$],
    [$0$], [0], [–], [5], [3], [8],
    [$1$], [0], [–], [1], [3], [4],
    [$2$], [3], [–], [4], [6], [7],
    [$3$], [1], [5], [2], [4], [5],
    [$star$], [4], [8], [5], [7], [8],
  )
]

To check the table inspect the hexagon $L U C R V B L$ with chord $C B$.
The incoming pairs are $U V,U V,L V,L U$ and outgoing pairs
$U V,U V,R V,R U$. An end occurring on both sides gives a trivial passage.
Omit $L$ in row 1. Omit $R$ in column 0 and require $R$ internally in
column 1.

In the first two rows the first two columns require two trivial passages.
Column 2 uses $U C R$ or $U L B C R$, and column 3 uses $V R$ or $V B C R$.
In row 2 the paths to $U$ avoiding $V$ are $L U,L B C U$. To $R$ they
are $L U C R,L B C R$. In column 3 a disjoint pair uses $L U,V R$
or replaces one of these by $L B C U$ or $V B C R$. In row 3 the
first two columns use $L B V,L B C R V$ respectively. Column 2 uses
$L B V,U C R$ and column 3 uses $L B V R$ or $L B C R$.

In the last row the $U,V$ paths have weights 4 and 4 avoiding $R$,
4 and 8 using $R$. The $R,V$ paths have weights 3, 3, 5 and the
$R,U$ paths have weights 1, 5, 7, 7. The three cycles weigh 6, 6, 8.
Reflect the piece for the last column, with $L$ optional in row 0.

#mark[Summing the weights.] Put $phi=(3,7,4,6)$ on the four states.
Give $star$ potential 3 on input and 7 on output. Each finite entry
is at most $4+phi(y)-phi(x)$. The two end edges contribute a bonus
$e=1$ in states $2,3$ and zero otherwise. Summing over the $d$ visited
pieces gives
$ 4d + max_x (e(x)-phi(x)) + max_y (e(y)+phi(y)) = 4d-3+7 <= 4m+4. $
Equality occurs through $a,b$. Start in state 2, take $L U,V R$ to
reach state 3 and stay there by $L B V R$ and a trivial $U$ passage.
Hence the fraction is at most $(4m+4)/(10m+2) arrow.r 2/5$.

#mark[Weighted consequence.] The suppressed graph is 3-connected.
Its three displayed paths cover every vertex, and every internal vertex
has a neighbor internal to another path. If both terminals survive and
at most one vertex per path is deleted, all remnants reach a terminal
and one path remains intact. If only one path loses internal vertices,
each remnant reaches another path, which suffices also if one terminal
goes. Deleting both terminals leaves the three paths joined by $U C,B V$.
Since $P$ is Hamiltonian and contains every positive edge, the largest
cycle-to-path weight ratio guaranteed by Theorem 1 and Menger in
3-connected graphs is exactly $2/5$. #qed

For adjacent endpoints in this application of Menger, delete their
edge first. The remaining graph has no single vertex separating the
ends, since deleting one vertex of a 3-connected graph leaves a
2-connected graph and the edge is not a bridge there. Use the two paths
from Menger together with the original edge.

#pagebreak()
= 4. A local cycle cover

#claim[
  #mark[Lemma 3.] Suppose $r+1>=3$ internally vertex-disjoint paths
  join $a,b$, and let $P$ be an $a,b$ path of length at least two.
  There is a list of $r(3r-1)$ cycles through both ends covering each
  edge of $P$ at least $2r(r-1)$ times. At each end we may select
  $r$ distinct terminal edges of the given paths, different from the
  edge of $P$. Each pair of selected edges is used twice, and each
  pairs with the edge of $P$ in $2r$ cycles.
]

The selections at the two ends need not correspond to the same paths.
Repetitions in the list are allowed. Taking $r=2$ and averaging proves
the lower bound in Theorem 1, also with weights. When $P$ has one edge
use that edge and any different given path.

#mark[Selecting ears.] Write $P=v_0 dots v_m$. Read the given paths from
$a$ to $b$ and cut each at every visit to $P$. Keep each resulting piece
from $v_x$ to $v_y$ with $x+1<y$ as an _ear_ $[x,y]$. Ear interiors
are disjoint from $P$ and from one another. At each internal position
at most one ear starts and at most one ends. At least $r$ given paths
avoid that position and each must jump forward across it.

Take an inclusion-minimal family of ears whose open intervals cover
every internal position at least $r$ times. Each ear has a _witness_
in its interior covered exactly $r$ times. Exactly $r$ ears start at
zero, since the shortest of any larger number would lack a witness.

#mark[Chaining the ears.] Start a chain, or _vine_, on each initial ear.
Process positions in order. When a vine's current ear ends at $y$, extend
it by the unused ear covering $y$ with largest start $x$. Such an ear
exists since the other live vines account for at most $r-1$ covers.
Inductively, after processing each position all $r$ live ears cover it.
Hence an unused ear cannot have its witness in the past. No ear expires
unassigned, and all chains finish at $m$.

Call $[x,y]$ in this operation an _arch_. The successor of an ear starts
at or after that ear's witness, since it is still unused there and ends
later. The witness in turn is at or after the position where the ear was
assigned. Thus starts increase strictly and successive arches in a vine
have disjoint interiors. A crossing $x<x'<y<y'$ is impossible since
the ear starting at $x'$ would have been available at $y$.

Every position strictly inside an arch is covered by at least $r+1$
ears. Two belong to that vine and at least one to each other vine.
No ear can therefore lie inside an arch. Each maximal arch contains
at most one arch from each other vine, since the ear between successive
inner arches would be contained in the maximal one. All internal ear
endpoints are accounted for by the arches.

#let archdiagram() = block(width: 100%, height: 26mm)[
  #let draw(x,y,u,v,c: teal) = place(top+left,
    line(start:(x*1mm,y*1mm),end:(u*1mm,v*1mm),stroke: 1.18pt+c))
  #draw(6,13,154,13,c:slate)
  #for (a,b,h) in ((6,111,3),(49,154,23)) {
    draw(a,13,a+10,h)
    draw(a+10,h,b - 10,h)
    draw(b - 10,h,b,13)
  }
  #draw(49,13,111,13,c:rust)
  #for x in (6,49,111,154) {
    place(top+left,dx:x*1mm-2pt,dy:13mm-2pt,circle(radius:2pt,fill:ink))
  }
  #place(top+left,dx:47mm,dy:7.5mm,[$x$])
  #place(top+left,dx:110mm,dy:15mm,[$y$])
  #place(top+left,dx:76mm,dy:15mm,text(fill:rust,size:9pt)[arch])
]
#archdiagram()
#label[*Figure 2.* Two successive ears in one vine. The next ear begins
at $x$ before the current ear ends at $y$. The overlap of their intervals
is an arch, even though the ears themselves are disjoint here.]

#pagebreak()
= 5. Traversals and their multiplicities

At a maximal arch $[L,R]$ call its vine $O$ and the spine $P$ label
$0$. A remaining vine $i$ either has one inner arch $[x_i,y_i]$ or
bypasses the entire interval on an ear. Call the latter vine absent
here. Inputs and outputs are the positions reached on arrival from
the preceding piece and used to depart for the next piece.

#align(center)[
  #table(columns: 4, align: center,
    [], [spine $0$], [outer $O$], [inner $i$],
    [input], [$L$], [$R$], [$y_i$],
    [output], [$R$], [$L$], [$x_i$],
  )
]

Each traversal has an input and output pair of labels. Join the two
inputs to the two outputs in sorted order by intervals of $P$, possibly
trivial. An absent vine continues unchanged off the spine and is left
out of this sorting. Put $B=0O$, $A_i=O i$, $C_i=0i$, denoting
unordered pairs by juxtaposition. An identity uses the same pair on both
sides. A double arrow specifies both directions with the stated number
of copies in each direction.

Group inner arches into maximal chains touching end to start, with
$y_i=x_(i+1)$ in the local numbering $1,dots,g$. Uniqueness of starts
and ends makes the chains unambiguous. For $g>=2$, put $D_i={i,i+1}$
and take the following list.

#align(center)[
  #table(columns: (auto, auto), align: (left, center),
    [traversal], [copies],
    [$B arrow.l.r A_i$, $A_i arrow.l.r C_i$ for every $i$], [1],
    [$C_i$ identity for each $i$], [$2g-1$],
    [$C_1 arrow.r B$, $B arrow.r C_g$], [2],
    [$D_i arrow.r C_i$, $C_(i+1) arrow.r D_i$ for $1<=i<g$], [2],
    [$i j$ identity for $j>=i+2$], [2],
    [$B$ identity], [$g-2$],
  )
]

For $g=1$ use $B arrow.l.r A_1$, $A_1 arrow.l.r C_1$ once each
way, three $C_1$ identities and one $B$ identity. Treat each absent
vine $i$ as its own group and use two $B$ identities, three $C_i$
identities, one $A_i$ identity and $A_i arrow.l.r C_i$ once each way.

For every pair $i,j$ in different groups, if their arches are disjoint
or either is absent, take two copies each of the identities on $C_i,C_j,i j$.
Otherwise one arch strictly contains the other, say that of $i$ contains
that of $j$. Take two copies each of $C_i arrow.r i j$, $i j arrow.r C_i$
and the $C_j$ identity. Finally add two $B$ identities.

A group of size $g$ uses $B$ exactly $2g$ times per side, $C_i$ exactly
$2(g+1)$ times and each vine pair within the group or with $O$ twice.
The last rules make all spine-pair counts $2r$ and vine-pair counts two,
giving $2 r^2+2 binom(r,2)=r(3r-1)$ traversals.

#pagebreak()
= 5.1. Checking and joining the traversals

For a single inner arch the $B,A_1$ traversals use $[L,y_1]$ or
$[x_1,R]$, and the $A_1,C_1$ traversals use $[x_1,y_1]$ with the
other passage trivial. A $C_1$ identity covers the complement of
$[x_1,y_1]$ in the edge set. These rules cover each edge four times.
For an absent vine the $A_i$ identity and three $C_i$ identities
cover the full interval.

For a larger group write $I_i$ for the edge indicator of $[x_i,y_i]$.
The first two rows of the table on page 5 give the intervals just
described, so their combined contribution for each $i$ is
$ (1+I_i)+2I_i+(2g-1)(1-I_i)=2g-2(g-2)I_i. $
The two rules involving $D_i$ give respectively
$ ([x_i,y_i], [y_(i+1),R]) quad "and" quad ([L,x_i], [y_i,y_(i+1)]). $
The passages in each pair are disjoint. Together with multiplicity they
cover each edge twice for each $i<g$. The $C_1 arrow.r B$ and
$B arrow.r C_g$ rules give $[y_1,R]$ and $[L,x_g]$, each with a trivial
passage. Their contribution is $2(1+sum_(1<i<g) I_i)$. The nonadjacent
$i j$ identities use their two disjoint arches. They add $2(g-2) I_i$
at the ends of the chain and $2(g-3) I_i$ at internal positions.
All indicator terms cancel, leaving $2g(g+1)$ covers of every edge.

Across groups, disjoint identities give four covers by counting each
arch and its complement. In the containment case the interval pairs are
$ ([L,x_i],[x_j,y_i]), quad ([x_i,y_j],[y_i,R]), quad ([L,x_j],[y_j,R]). $
Each pair is disjoint and they give two covers, doubled by multiplicity.
Thus each group contributes four covers for every pair of vines within
it or with $O$, and the same holds across groups. This gives
$4 binom(r,2)=2r(r-1)$ covers in a maximal arch.

#mark[The common-endpoint check.] Join successive traversals by matching
their label pairs along the named ears or along $P$. The counts are the
same at each boundary, even when the role of outer vine changes. If two
maximal arches touch, a pair containing $0$ uses the common vertex to
join the spine exactly once. For a pair of vines without $0$, at most
one of its two input copies uses $L$ and at most one output copy uses $R$.
Only pairs $A_i$ can do so, as the listed intervals show. Hence match
copies to avoid using that vertex twice, proceeding one join at a time.

Start and finish with the specified pair multiplicities. Each resulting
object consists of two internally disjoint paths meeting at $a,b$ only,
by the disjoint intervals and private ear interiors. Their terminal edges
are distinct because each ear skips at least one position. If no arches
occur simply take the prescribed pairs. Edges of $P$ outside the maximal
arches occur $2r^2$ times. This proves Lemma 3. #qed

#pagebreak()
#set text(size: 12.4pt)
#set par(leading: .82em, spacing: 1.10em)
= 6. A path outside a longest cycle

#claim[
  #mark[Theorem 4.] Let $X$ be a longest cycle of length $c$ in a
  finite simple $kappa$-connected graph, $kappa>=2$. Let $P$ be any
  path on $Q$ vertices in a component $H$ of $G-V(X)$, and let
  $a=|N_(G)(H)|$ be its number of neighbors on $X$. Then
  #number(1, $(kappa-4) Q <= 5c-7a, quad a>=kappa.$)
]

We prove the theorem in §§7–8. First we deduce a preliminary bound.
For the pair in Theorem 2 write $S=V(X) inter V(Y)$, $t=|S|$. We show
#number(2, $k <= min(t^2,5t+3) " if either is a cycle," quad
  k <= min(t^2,5t+7) " for two paths."$)
This implies $k<=6t$, using $t^2$ for $t<=6$ and $5t+7$ otherwise.

Assume $t<k$. Then $t>=1$. Two disjoint longest paths could be
lengthened by joining their longer halves along a shortest connector.
For a disjoint pair involving a cycle there are two disjoint connectors
by 2-connectivity. Trim them to meet each object only at their ends.
Exchange the two segments between these ends, using either arc for a
cycle, and add both connectors to both replacements. The sum of lengths
increases. The same argument forbids two disjoint connectors in $G-S$
joining the same two fragments, where a fragment of an object is a
nonempty component of that object minus $S$. Each exchanged segment
avoids the opposite object. A connector must avoid both objects
internally.

#mark[Counting slots.] Each exclusive vertex set has at least $k+1-t$
vertices. Indeed the minimum degree is at least $k$ and one endpoint of
a longest path closes a cycle of length at least $k+1$ with its last
neighbor. By Menger there are $k-t$ disjoint connectors in $G-S$.
Fragments with a common anchor in $S$ cannot be joined at all, since
one could replace the shorter route to it by the longer route and the
connector.

Allow empty slots between successive common vertices, also before and
after all of them on a path. Each cycle slot excludes at least one
of the other cycle's $t$ slots, or at least two of a path's $t+1$ slots.
For two paths each common vertex excludes four slot pairs. A pair
can be excluded twice only by two common vertices consecutive in
both orders, giving at most $t-1$ duplications. Thus at most
$(t+1)^2-4t+(t-1)=t(t-1)$ pairs remain in that case too. We obtain
$k-t<=t(t-1)$.

#pagebreak()
= 6.1. The largest fragment

For two paths adjoin a universal vertex and close both paths through
it. These cycles are longest. A cycle avoiding the new vertex has at
most as many vertices as an original longest path. Deleting the
new vertex from one using it leaves a path. The new graph is
$(k+1)$-connected, with $s=t+1$ common vertices. Use $kappa=k+1$
then. In every other case take $kappa=k$, $s=t$ and name the cycle $X$.

Now $X$ is a longest cycle of length $c$ and $Y$ is a longest cycle
or a longest path. Let $Q$ be the largest order of a fragment of $Y$.
Such a fragment exists since $|V(Y)|>=c>=kappa+1>s$. We have
#number(3, $c<=s(Q+1).$)
For a cycle $Y$ this follows by counting the $s$ slots. For a path
$Y$ traverse a largest fragment toward an anchor, then follow $X$
except one edge. Thus $Q+c<=|V(Y)|<=s+(s+1)Q$.

By (1), $(kappa-4)Q<=5c-7kappa<5s Q$. So $kappa<=5s+3$, proving
(2). The next sections prove (1), then strengthen (2). #qed

= 7. A chain for an exterior path

We turn to Theorem 4. Call the $a$ neighbors of $H$ on $X$
_contacts_. Consecutive contacts are at least two edges apart, else
one could lengthen $X$ through $H$. Thus $c>=2a$, and a
noncontact on $X$ witnesses $a>=kappa$. This proves (1) for $Q=1$.
Write $P=p_0 dots p_q$ where $q=Q-1>=1$.

Let $L$ be the union of the blocks of $H$ containing edges of $P$,
including bridges as blocks. By the block-cut tree these form a chain,
with consecutive blocks sharing just the joining cut vertex and all
other blocks disjoint. Each component of $H-V(L)$ has just one
neighbor in $L$.

#mark[Splitting at pairs.] Within each nonbridge block split any
2-connected piece having a cut ${u,v}$ by dividing the leftover
components into two nonempty groups. Restore $u,v$ on both sides and add
$u v$ wherever missing. Both sides remain 2-connected. After deleting
a vertex, shorten detours through the other side over $u v$ or omit
a return to the same boundary vertex. Repeat until the pieces, called
_torsos_, are triangles or 3-connected.

#pagebreak()
= 7.1. Projecting onto the chain

The torsos give a tree decomposition of their block. Their vertex
sets are called _bags_. At each split link the two child trees by
joining bags containing the cutting set, possible since that set forms
a clique. Each vertex occurs on a nonempty connected subtree and the
ends of each edge occur together in some bag. The intersection of two
neighboring bags, their _adhesion_, is the cutting pair. Deleting it
separates vertices occurring exclusively on the two sides.

Edges with a given adhesion form a connected subtree by connected
occurrences of both vertices. If there is more than one such edge,
replace them all with a new bag bearing just that pair, adjacent to
all their incident nodes. Call it a _hub_. Each nonhub now has at
most one incident edge with a given adhesion.

#mark[Lifting cycles.] Each added edge $u v$ in a torso has an
incident adhesion of its two ends. The split creating that edge is
represented in the tree, and all bags toward it contain both vertices.
Every branch beyond this pair gives a real $u,v$ path with interior
outside the bag, avoiding $u v$. Indeed the neighboring torso gives
such a path, moving on through any other branch at a hub. Recursively
replace any added edges on that path farther down the tree. The
recursion moves strictly away from the original bag, since the
parent adhesion corresponds to the excluded edge.

Thus every torso cycle lifts to a cycle in $L$. We may prescribe
paths outside the bag for any chosen edges of the cycle, even original
edges, provided each prescribed path meets the bag only at its ends.
Each such excursion with nonempty interior uses one branch with the
corresponding adhesion, and distinct pairs use disjoint branch interiors.

#mark[Choosing the chain.] Within each block take a shortest chain
of bags connecting one containing its first vertex of $P$ to one
containing its last. A bridge uses one bag. Concatenate the chains by
joining successive end bags at the shared cut vertex. Thus the full
tree has a distinguished chain $B_1,dots,B_m$. The first and last
vertices of $P$ in a block occur only in its first and last chain
bags respectively on its own chain, by shortest choice.

Project each vertex $v$ of $L$ to its interval $I_v=[l_v,r_v]$ of
main chain indices. If it occurs entirely in a hanging branch at
$B_i$, project it to $[i,i]$. Adjacent vertices have intersecting
intervals. The adhesion $S_i=B_i inter B_(i+1)$ consists of the
vertices with $l_v<=i<r_v$, and $1<=|S_i|<=2$.

#pagebreak()
= 7.2. The length assigned to an interval

A vertex lies strictly left of $S_i$ when $r_v<=i$, strictly right
when $l_v>i$. The path starts strictly left and ends strictly right.
Let $t_i$ be the index on $P$ immediately after its last strictly
left vertex. Then $p_(t_i) in S_i$, and no strictly right vertex
precedes it. Otherwise the pattern left, right, left, right would
require three distinct visits to $S_i$. At a block join, $t_i$ is
the index of the joining vertex.

The $t_i$ are nondecreasing because the strictly left sets are nested.
Put $t_0=0$, $t_m=q$, $h_i=t_i-t_(i-1)$. The portion $P_i$ on
$[t_(i-1),t_i]$ has ends in $B_i$ and stays in this bag and its
hanging branches. It is on the right of the previous separation and
on the left of the next, allowing their boundary vertices.

#mark[The local gain.] In a torso compress the excursions of $P_i$
to edges weighted by their actual lengths. This is a simple path.
For $h_i>0$ there is a cycle retaining weight at least $2h_i/5$ by
Theorem 1. Indeed the ends have three disjoint paths in a 3-connected
torso. For adjacent ends first delete their edge. Deleting one further
vertex cannot disconnect them since the graph without that vertex was
2-connected. In a triangle use the whole cycle. At a hub a positive
portion is a real path between its two vertices and lies on a cycle
using a path through another branch.

Write $D(x,y)$ for the greatest length of a simple $x,y$ path in
$L$, with $D(x,x)=0$.

#claim[
  #mark[Lemma 5.] For distinct $x,y$ in $L$,
  #number(4, $r_x=i<=j=l_y quad ==> quad 5D(x,y)>= sum_(b=i)^j h_b.$)
  Also, if $I_x=[i,i]$ then $5D(x,y)>=h_i$ for any $y!=x$.
]

For $i=j$ in a nonbridge block lift the local cycle. Link $x,y$
to it disjointly by Menger, allowing trivial paths and stopping at
first contact. The longer arc gives at least $h_i/5$. A bridge has
$h_i=1$. This also proves the last assertion for $y$ outside the
block of $x$. Exit toward $y$ at a joining cut vertex distinct from
$x$ since $x$ occurs in only one chain bag.

#let bagchain() = block(width: 100%, height: 39mm, above: 3pt, below: 0pt)[
  #let edge(a,b,c,d,clr: dim) = place(top+left,
    line(start:(a*1mm,b*1mm),end:(c*1mm,d*1mm),stroke:1.15pt+clr))
  #let chip(x,y,caption,active: false) = place(top+left,
    dx:x*1mm-9mm, dy:y*1mm-4mm, box(width:18mm,height:8mm,radius:1.25mm,
    stroke:.8pt+if active { teal } else { dim }, fill:if active { pale } else { white },
    align(center+horizon,text(size:11pt, caption))))
  #edge(16,18,144,18)
  #edge(80,18,94,5)
  #edge(48,18,112,18,clr:teal)
  #chip(94,5,[$w$])
  #for i in range(5) {
    chip(16+32*i,18,[$B_#(i+1)$],active: i > 0 and i < 4)
  }
  #for (x,lbl) in ((16,[$I_x$]),(112,[$I_y$])) {
    edge(x,29,x+32,29,clr:rust)
    edge(x,27,x,31,clr:rust)
    edge(x+32,27,x+32,31,clr:rust)
    place(top+left,dx:(x+14)*1mm,dy:31mm,text(size:10pt,fill:rust,lbl))
  }
  #place(top+left,dx:67mm,dy:23mm,text(size:10pt,fill:teal)[$h_2+h_3+h_4$])
]
#bagchain()
#label[*Figure 3.* For $I_x=[1,2]$ and $I_y=[4,5]$, (4) counts the
three highlighted bags. A vertex $w$ confined to the hanging branch
projects to $[3,3]$. It has a path of length at least $h_3/5$
to any other fixed vertex.]

#pagebreak()
= 7.3. Two choices at a boundary

It suffices to prove (4) within one block. If $i,j$ are in different
blocks, apply the one-block assertion from $x$ to the joining cut vertex
at the far end of its block. This vertex occurs on that block's chain
only in its last bag and differs from $x$ since it continues to the
next block. Do likewise for $y$ and use $P$ across all intervening
blocks.

Assume $i<j$ in one block. Name $u=p_(t_i)$, $v$ the other vertex
of $S_i$, and $u'=p_(t_(j-1))$, $v'$ the other vertex of $S_(j-1)$.
Write $P_*$ for the middle portion of $P$ from $u$ to $u'$, of
length $M$. On the left side of $S_i$ in this block, including
the pair itself, let $A_u$ be the greatest length of an $x,u$
path avoiding $v$, and $C_u$ the maximum allowing $v$. Such paths
exist by 2-connectivity, deleting $v$ and stopping at first boundary
contact. Define $A_v,C_v$ accordingly and use primes on the right.
Put $alpha=h_i/5$, $beta=h_j/5$.

#claim[
  #mark[Endpoint alternatives.] Call the left end flexible if
  $A_u+A_v>=2alpha$. Otherwise it is regular and
  #number(5, $A_u+C_u >= 2alpha, quad A_v+C_v>=2alpha.$)
  Thus $C_u,C_v>=alpha$ in the regular case.
]

For $h_i=0$ this is immediate. At a hub use the $u,v$ path $P_i$.
If $x$ can reach its interior avoiding $u,v$, follow either portion
from first contact. This gives flexibility. Otherwise reach each
boundary vertex avoiding the other and continue along $P_i$ to that
other vertex, giving (5).

For a nonhub use a retaining cycle $Z$ in the torso as in §7.2.
All its edges except possibly $u v$ lift on the left, prescribing
excursions of $P_i$ where used. The only branch bearing $u,v$ lies
to the right, so if the compressed path uses $u v$ it is a real edge.
If $Z$ uses a nonreal $u v$, delete it and lift the rest to a $u,v$
path of length at least $2alpha$ with nonempty interior. The torso
with $u,v$ deleted is connected, so $x$ can reach that interior
avoiding $u,v$. For $x$ in a hanging branch first reach one of its
boundary vertices outside ${u,v}$ avoiding the other, then lift
connectivity in the torso. First contact again gives flexibility.

#let endcut() = block(width:100%,height:34mm,above:2pt,below:1pt)[
  #let edge(a,b,c,d,clr:teal,w:1.3pt) = place(top+left,
    line(start:(a*1mm,b*1mm),end:(c*1mm,d*1mm),stroke:w+clr))
  #let dot(x,y,caption) = [
    #place(top+left,dx:x*1mm-2pt,dy:y*1mm-2pt,circle(radius:2pt,fill:ink))
    #place(top+left,dx:x*1mm-2pt,dy:y*1mm-6mm,text(size:11pt,caption))
  ]
  #for x in (47,113) {
    place(top+left,dx:x*1mm-4mm,dy:3.5mm,rect(width:8mm,height:28mm,
       radius:4mm,fill:pale,stroke:.55pt+dim))
  }
  #edge(11,18,47,9)
  #edge(11,18,47,26,clr:dim)
  #edge(47,9,113,9,clr:rust)
  #edge(47,26,113,26,clr:dim)
  #edge(113,9,149,18)
  #edge(113,26,149,18,clr:dim)
  #for (x,y,b) in ((11,18,[$x$]),(47,9,[$u$]),(47,26,[$v$]),
      (113,9,[$u'$]),(113,26,[$v'$]),(149,18,[$y$])) { dot(x,y,b) }
  #for (x,y,b) in ((27,6,[$A_u$]),(125,6,[$A'_(u')$])) {
    place(top+left,dx:x*1mm,dy:y*1mm,text(size:10.5pt,fill:teal,b))
  }
  #place(top+left,dx:67mm,dy:10mm,text(size:10.5pt,fill:rust)[$P_*$ of length $M$])
]
#endcut()
#label[*Figure 4.* The two shaded pairs are the boundary sets. The upper
route retains the middle using the avoiding lengths $A_u$ and $A'_(u')$.
The figure shows the case of disjoint pairs and no further boundary visit.]

#pagebreak()
= 7.4. A boundary on the middle portion

If $Z$ lifts entirely on the left, we need disjoint links from $x,u$
to that cycle avoiding $v$. For $x$ in the bag, apply Menger in the
torso with $v$ deleted. It is 2-connected or a single edge, and at
least two vertices of $Z$ remain. Trim the links at first contact and
lift. Their interiors avoid the cycle by the use of distinct branches.

For $x$ in a hanging branch with boundary ${d,e} != {u,v}$, choose
$d$ outside ${u,v}$. Use $d$ in place of $x$ and trim the torso links
as before. The $u$ link avoids $d$ and so uses no edge $d e$. If the
$d$ link starts with $d e$, replace that edge by a path in the branch
from $x$ to $e$ avoiding $d$. Here $d$ lies off $Z$, so $d e$ is not
a cycle edge. Otherwise prepend a path from $x$ to $d$ through the
branch avoiding $e$. These paths exist by 2-connectivity as before.
Trim at first contact if this path hits the lifted cycle. The $u$ link
stays disjoint, even if it ends at $e$.

At least one of the two paths given by complementary arcs avoids $v$.
Their length sum is at least the cycle length, giving $A_u+C_u>=2alpha$.
Interchange $u,v$ to finish (5).

#mark[The extra edge.] Set $delta=alpha-A_u$, $eta=beta-A'_(u')$.
On a regular left end, $C_u>=alpha+delta$. We need more when $v$
belongs to $P_*$. In that case
#number(6, $2delta<=5(A_v-alpha)+3(C_v-alpha)<=8(C_v-alpha).$)

Indeed $h_i>0$ in the regular case. The vertex $v$ does not occur
in $P_i$ since the path is simple. This rules out a hub. Append
$u v$ with weight $lambda>0$ to the compressed path in the torso.
A cycle retaining at least $2alpha+2lambda/5$ exists as before. If
it uses $u v$, delete this edge even if it is real. The remaining
path lifts on the left, and first contact gives
$A_u+A_v>=2alpha-3lambda/5$. Thus for
$ 0<lambda<5/3 (2alpha-A_u-A_v) $
the cycle must avoid $u v$. Its full length is available on the left,
giving $A_v+C_v>=2alpha+2lambda/5$. Let $lambda$ approach the positive
threshold to get (6). The same proof applies at the right end with
the compressed path reversed.

#mark[An integer check.] Only one test weight is needed. Write
$h=h_i$ and $d=2h-5(A_u+A_v)>=1$. Use $lambda=(2d-1)/6$, just
below the threshold $d/3$. This gives
$ 30(A_v+C_v) >= 12h+4d-2. $
Rounding to a multiple of ten gives $2h<=2A_u+5A_v+3C_v$,
the first inequality in (6). This is the version used in the Lean
calculation of §12.

#pagebreak()
= 7.5. Matching the two ends

Let $D=D(x,y)$ and $s=D-alpha-beta$. The paths avoiding their other
boundary vertices join along $P_*$, so
#number(7, $D>=M+A_u+A'_(u'), quad s>=M-delta-eta.$)
We prove $s>=M/5$. By Menger in the block match the boundary pairs
by two disjoint links. A shared vertex uses a trivial link. No link
can visit an additional boundary vertex, so their interiors stay
strictly in the middle. Along a matching link use the corresponding
$A$ and $C'$ paths, or $C$ and $A'$. The avoiding path prevents
a second meeting at a shared vertex. With disjoint pairs we may use
both $C$ and $C'$.

#mark[Two flexible ends.] There is a path in the middle from $v$ to
$v'$. If they are not matched, combine the two links with $P_*$ to
get a walk and shorten it. Thus $D>=A_v+A'_(v')$. Add to (7) to
obtain $2s>=M$.

#mark[One flexible end.] Take it on the left. If $v$ matches $u'$,
then $D>=A_v+C'_(u')$. Add to (7) and use (5) on the right for
$2s>=M$. Otherwise $v$ matches $v'$. Use
$D>=A_v+C'_(v')>=A_v+beta$, first with (7), then with
$D>=A_u+C'_(u')>=A_u+beta+eta$. This gives $2s>=M-eta$ and
$2s>=eta$, so $4s>=M$.

#mark[Two regular ends.] If $M=0$, take either matching link.
Adding the two choices on it gives $2D>=2alpha+2beta$ by (5).
Suppose $M>0$.

+ For disjoint pairs, $2D>=C_u+C_v+C'_(u')+C'_(v')$ by the two
  links. Thus $2s>=delta+eta$, giving $3s>=M$ by (7).
+ For one shared vertex $b$ off $P_*$, use $P_*$ with
  $C_u+A'_(u')$ or $A_u+C'_(u')$. Adding gives $2s>=2M$.
+ For one shared vertex $b$ on $P_*$, $D>=C_b+C'_b$.
  If $b=u$, then $delta<=C_b-alpha$ by (5). For $b=v$ use (6).
  Either way $delta<=4(C_b-alpha)$. Likewise $eta<=4(C'_b-beta)$.
  Thus $delta+eta<=4s$ and $5s>=M$.
+ For equal pairs, $u'=v$, $v'=u$. Use the trivial link at $v$ both
  ways to get $A_v-alpha<=s-eta$ and $C_v-alpha<=s+eta$. By (6),
  $2delta<=5(s-eta)+3(s+eta)=8s-2eta$. Again $5s>=M$.

This proves Lemma 5. #qed

#pagebreak()
= 8. Paying for the path around the cycle

For each contact $z$ on $X$, let $R_z$ be the nonempty set of roots
it can reach in $L$ by a path with interior in $H-V(L)$. For distinct
roots of distinct contacts the reaching paths are disjoint since
each component off $L$ in $H$ has just one neighbor in $L$.
Consequently, if consecutive contacts $z,z'$ have gap $g$ edges on
$X$, then
#number(8, $g>=2+D(x,y) quad (x in R_z, y in R_(z')).$)
For distinct roots one could otherwise lengthen $X$ through $H$.
Equal roots use $g>=2$. This gap argument is related to the strong
attachments in Fan's lemma as stated in #refnum(5), Lemma 3.3.

Define the two extremes and width of a contact by
$ b_z=min_(x in R_z) r_x, quad e_z=max_(x in R_z) l_x, quad
  H_z=sum_(b_z<=i<=e_z) h_i. $
The width is zero if $b_z>e_z$. Call $z$ private to $x$ when
$R_z= {x}$. Unless both contacts are private to the same root, we have
#number(9, $10(g-2)>=H_z+H_(z').$)

#mark[Two positive widths.] The differences $t_(e_z)-t_(b_(z')-1)$
and $t_(e_(z'))-t_(b_z-1)$ sum to $H_z+H_(z')$. Each is at most
$5(g-2)$. Indeed a positive difference uses a left index $b$ at
most the right index $e$. Take the corresponding extreme roots and
apply (4) and (8) if distinct. If they coincide at $x$, then $b=e$
and $I_x=[b,b]$. A different root of either contact suffices by the
last assertion of Lemma 5.

#mark[One positive width.] Suppose only $H_z$ is positive. Take
its own extreme roots $x,y$. If distinct, $5D(x,y)>=H_z$. For any
root $w$ of the other contact,
$ max(D(x,w),D(y,w))>=D(x,y)/2. $
Indeed join $w$ to a longest $x,y$ path up to first contact and use
the longer half. If the extremes coincide use the singleton case of
Lemma 5 as before. This proves (9).

#mark[Equal private labels.] Keep every nonprivate contact and just one
private contact for each root having any. Write $A$ for the retained
set and $d=a-|A|$. We claim
#number(10, $sum_(z in A) H_z<=5c-10a.$)

#let groups() = block(width:100%,height:30mm,above:2pt,below:0pt)[
  #let group(x,w,contents) = [
    #place(top+left,dx:x*1mm,dy:8mm,rect(width:w*1mm,height:10mm,radius:4mm,fill:pale))
    #place(top+left,dx:x*1mm,dy:8mm,box(width:w*1mm,height:10mm,
      align(center+horizon,text(size:10.4pt,contents))))
  ]
  #place(top+left,dx:4mm,dy:13mm,line(length:152mm,stroke:1.2pt+rust))
  #group(10,29,[$x quad x quad x$])
  #group(47,25,[${x,y}$])
  #group(80,21,[$y quad y$])
  #group(109,11,[$x$])
  #group(128,22,[${x,w}$])
  #for (x,lbl) in ((24.5,[$H_x$]),(59.5,[$H_(x y)$]),(90.5,[$H_y$]),
                   (114.5,[$H_x$]),(139,[$H_(x w)$])) {
    place(top+left,dx:(x - 8)*1mm,dy:20mm,box(width:16mm,
      align(center,text(size:10pt,fill:teal,lbl))))
  }
]
#groups()
#label[*Figure 5.* A section of the cyclic list of root sets. The widths
below use root sets as subscripts. Each rust gap pays half of each incident
group's width in (9) after division by two. In (10) the two groups private
to $x$ only need to be charged once between them.]

#pagebreak()
= 8.1. Covering vertices by contacts

Group each maximal cyclic run of contacts private to the same root.
There are at least two groups, counting every nonprivate contact
individually. Otherwise deleting one root disconnects the rest of $L$
from $X$, impossible since $|V(L)|>=2$ and $kappa>=2$. Every gap
still pays two edges. At the run boundaries, (9) pays twice the width
of each group in the sum of $10(g-2)$. After dividing by two this
pays at least once for every private root, even with several runs
having that root. This proves (10).

#mark[The lower count.] For each $v$ on $P$ let
$ T_v= {w in V(L) : I_w subset.eq I_v}. $
It contains $v$. Every neighbor of $T_v$ outside it in $L$ belongs
to $S_(l_v-1) union S_(r_v)$, taking missing end adhesions empty.
Indeed adjacent vertices have intersecting intervals. For any
nonempty $J subset.eq T_v$ let $n(J)$ count all contacts with a root
in $J$, before discarding. Then
#number(11, $n(J)+|T_v-J|+4>=kappa.$)
Delete these contacts, $T_v-J$ and the two boundary adhesions.
The vertices of $J$ survive and are separated from a noncontact on
$X$, since no component of $H-V(L)$ joins different roots.

Let $d_v$ count discarded contacts private to $v$. At least
$kappa-4-d_v$ retained contacts have a root in $T_v$. Indeed, if
some vertices in $T_v$ have no private contact, take all of them
as $J$. All contacts counted by $n(J)$ were retained, and each vertex
of $T_v-J$ supplies another distinct private contact. If all vertices
have private contacts, take $J= {v}$ and lose only $d_v$ in this count.

#mark[The upper count.] A retained $z$ counted at $v$ requires
$r_v>=b_z$ and $l_v<=e_z$. If $b_z>e_z$ this confines $v$ to one
adhesion, giving at most two vertices. Otherwise it gives at most
$H_z+3$ vertices. Indeed the closed portion of $P$ from $t_(b_z-1)$
to $t_(e_z)$ contains $H_z+1$ vertices. Any further ones must belong
to one of the two end adhesions. Each existing end adhesion already
has its transition vertex in the closed portion, so there is at most
one extra vertex at each end.

Sum over $v$. Since $sum_v d_v<=d$, (10) gives
$ (kappa-4) Q &<= sum_(z in A) H_z+3|A|+d \
              &<=5c-10a+3(a-d)+d<=5c-7a. $
This proves Theorem 4. #qed

#pagebreak()
#set text(size: 12.15pt)
#set par(leading: .77em, spacing: 1.02em)
= 9. Comparing all fragments

#claim[
  #mark[Lemma 6.] In Theorem 4 take $X$ to be a longest *path* of
  length $c$. With the same notation,
  #number(12, $kappa Q <= 5c-7a+4, quad a>=kappa.$)
]

Neither end of $X$ can be a contact. This gives $a>=kappa$ and
$c>=2a$, which suffices for $Q=1$. Otherwise each end gap to the
extreme contact costs at least $1+(Q-1)/2$. Indeed one could replace
a shorter gap by entering $H$, continuing to the first encounter with
$P$, and taking its longer half.

Use the same chain and the same runs as in §§7–8, now in linear order.
There are still at least two groups. Each extreme group loses one
width at most $Q-1$. In place of (10) the boundary count gives
$ 2 sum_(z in A) H_z-2(Q-1)
  &<= 10(c-(Q+1)-2(a-1)), \
  sum_(z in A) H_z &<=5c-10a-4(Q-1). $
The row and column counts of §8.1 are unchanged. Thus
$ (kappa-4)Q<=sum_(z in A)H_z+3|A|+d<=5c-7a-4(Q-1). $
This proves (12). #qed

#mark[The fragment deficits.] Return to the original graph and objects
of Theorem 2. Name a cycle $X$ whenever possible. Assume $k>t>=3$.
Write $c=|E(X)|$, $H=G-V(X)$, and let $p$ be the maximum number of
*vertices* in a path in $H$. In order along $Y$ let $F_i$ be its slots
from §6, allowing empties. Write $m=t$ for a cycle $Y$ and $m=t+1$
for a path. Define
$ q_i=|V(F_i)|, quad d_i=p-q_i, quad overline(d)=1/m sum_i d_i. $

For a cycle $X$ we have $overline(d)<=p+1-c/t$. Equality holds
for a cycle $Y$. For a path $Y$ remove a largest slot of order $Q$.
As in §6.1, $Q+c<=|V(Y)|$, so the other $t$ slots have mean order
at least $c/t-1$. Adding back the largest cannot lower the mean.
For two paths, $overline(d)=p+1-(c+2)/(t+1)$. Applying (1) or
(12) to a path of order $p$ gives
#number(13, $overline(d)<=cases(
  display(((5t+4-k)p+5t-7k)/(5t)) quad & display(X " a cycle,"),
  display(((5t+5-k)p+5t-1-7k)/(5(t+1))) quad & display(X " a path.")
)$)

#pagebreak()
= 9.1. How fragments can be joined

#mark[Connector capacities.] Each slot $F_i$ admits at most $t-2$
disjoint connectors to $X-S$, in the sense of §6. For two paths
close both through the new universal vertex of §6.1, so we have
$s=t+1$ common vertices. For a mixed pair close $Y$ by an extra edge
of weight $c-|E(Y)|$ as in Zhan #refnum(4). Both cycles then have
maximum weight $c$ since deleting that edge from any cycle using it
leaves a path. The weight may be negative. The two end slots of $Y$
then become parts of a single slot. Here and for two cycles $s=t$.

In a cyclic order of $s>=3$ common vertices, each slot has two distinct
anchors. They exclude at least three slots of the other cycle, since each
is incident to two slots and at most one can be counted twice. The
exchanges of §6 work also with weights. The connectors use only original
unit edges and contribute strictly positive length. Thus at most $s-3$
connectors per slot are possible. For a cycle $X$, counting all disjoint
connectors now gives
#number(14, $k-t<=t(t-3).$)

#mark[At least two components for two paths.] Assume both are paths.
At least two components of $H$ meet $Y$. To see this, use the universal
vertex to close both paths, with $s=t+1$. The exterior is unchanged.
Suppose one component contains all the nonempty slots. These are
paths with designated attachments at both ends to the closed $X$.
Each common vertex is used at most twice as an attachment.

Extend the paths to a spanning tree of this component. Its minimal
subtree $T$ containing all their endpoints contains every path, thus
at least $sum q_i-1$ edges. For each contact on the closed $X$ choose
a neighbor in the component. At a contact used for attachments choose
uniformly from the one or two designated incidences, independently.
A consecutive contact gap costs two plus at least the tree distance
between the two choices, by replacement.

Each edge of $T$ has designated neighbors possible on both sides.
With probability at least $1/2$ both sides receive chosen neighbors.
If one contact can choose either side, expose all other choices first.
There is at least one other contact and the final fair choice can cover
any missing side. Without such a choice both sides are always covered.
When both are represented the cyclic list crosses the edge twice or more.
Summing expectations and using at least $k+1$ contacts gives
$ s+sum q_i >= 2(k+1)+sum q_i-1, $
contrary to $s=t+1<k+1$. #qed

#pagebreak()
= 10. An exit from a large fragment

For each nonempty $F_i$ let $B_i$ consist of $F_i$ and all components
of $H$ minus the slots that touch $F_i$ and no other slot. These sets
are disjoint. Call a vertex of $F_i$ an _exit_ if it is adjacent to
another slot or to a component touching another slot as well. Put
$ ell=t+r-1<=k-t, quad alpha=2(r-1)/(3r-1), quad r>=2. $

#claim[
  #mark[Lemma 7.] If $q_i>=ell+1$, some exit of $F_i$ starts a
  path of length at least $alpha(q_i-ell)$ within $B_i$.
]

Take the first $ell$ vertices of $F_i$. In $G-S$ use Menger to get
$ell$ disjoint paths from them to $X-S$. Stop at first arrival.
At most $t-2$ of the paths avoid all other slots, since trimming at
the last slot vertex gives connectors from $F_i$. Take $r+1$ paths
that do visit another slot and stop at the first exit on each.

Add a vertex $z$ adjacent to all exits. Contract the initial $ell$
vertices of $F_i$ to $x$, keeping parallel edges. From the disjoint
prefixes take the parts after the last visit to the contracted segment
and append an edge to $z$. These $r+1$ paths from $x$ to $z$ in the
contracted $B_i$ with $z$ added are internally disjoint. Even direct
edges are distinct since the original exits were distinct.

Append an artificial edge from the far end of the remaining slot to
$z$. Apply Lemma 3 to this path from $x$ to $z$, weighting the
$q_i-ell$ remaining slot edges by one and all other edges by zero.
A cycle through $x,z$ retains at least $alpha(q_i-ell)$ of the weight.
If it uses the artificial edge, remove that edge. Otherwise remove
any edge incident to $z$. Expand $x$ by the necessary contiguous
part of the initial slot segment, then remove $z$. The resulting
path starts at an exit and retains all the counted edges. #qed

#mark[Why one free end helps.] Each such starting path can be joined
to half of any slot directly reachable from its exit. Also, if two
exits can both reach the same slot, the paths can be joined to each
other. These two comparisons together bound the mean order of the
slots. The paths may use parts of the private components in $B_i$.
Connections between different slots will use only components touching
at least two slots, keeping the concatenations simple.

#pagebreak()
= 10.1. Distinct partners

#claim[
  #mark[Lemma 8.] With $ell,r,alpha$ as above and $p>=ell+1$,
  #number(15, $overline(d)>=D=((2alpha-1)p-2alpha ell+3)/(1+2alpha).$)
]

If $D<=0$ the claim is immediate. For $r<=3$ the numerator is
nonpositive. Hence assume $D>0$, $r>=4$. Put $q_(star) = p-D$, so
$ q_(star)-ell=(2p-ell-3)/(1+2alpha)>0. $
For every $i$ with $q_i>q_(star)$ take an exit and starting path as in
Lemma 7. Go from this exit to some $F_j$ by an edge or through a
single component outside the slots touching both. Continue along
the longer half of $F_j$. Thus
$ p-1 &>=alpha(q_i-ell)+1+(q_j-1)/2, \
  q_j &<=q_(star)-2alpha(q_i-q_(star)). $
No two large slots can select the same $F_j$. Otherwise join their
exits by a path using the chosen routes and $F_j$, shortening in
case of overlap. Its length is at least two and the internal vertices
avoid both private sets. Concatenating the two starting paths gives
$ p-1>2+2alpha(q_(star)-ell)=p-1+D. $
Thus each large slot has a distinct partner. Since $2alpha>1$, each
pair has mean order at most $q_(star)$. Every unpaired slot already has
order at most $q_(star)$, proving (15). #qed

#mark[Proof of the first bound in Theorem 2.] Suppose $k>5t$.
By (2), $t>=6$, and by (14), $t>=8$ for a cycle $X$.
Substituting $k>=5t+1$ in (13) gives
#number(16, $overline(d)<=cases(
  display((3p-30t-7)/(5t)) quad & display(X " a cycle,"),
  display((4p-30t-8)/(5(t+1))) quad & display(X " a path.")
)$)
For a cycle $X$, $p>=10t+7/3$ follows at once. For two paths
each slot has order at least $p-sum_i d_i>=p/5+6t+8/5>t$.
In a component of $H$ containing $b>=1$ slots, Menger yields at
least the smaller of $k-t$ and the total slot order there in
disjoint paths from these slots to $X-S$. Trimming at their last
slot vertices gives at most $b(t-2)$ connectors. Thus
$ b(t-2)>=k-t>=4t+1. $
At least two components contain slots by §9.1, so
$t+1>=2 ceil((4t+1)/(t-2))$. This excludes $6<=t<=10$.

#pagebreak()
For two paths each pair of slots in the same component satisfies
$d_i+d_j>=2$. Indeed connect their longer halves by a shortest route
between them to obtain a path of order at least $(q_i+q_j+2)/2$.
Every component meeting $Y$ contains at least two slots. Averaging
over the pairs in each gives $overline(d)>=1$, so (16) yields
$p>=(35t+13)/4$.

In both cases set $r=7$, $ell=t+6$, $alpha=3/5$. We have
$ell<=k-t$ and $ell<p$. By (15), $overline(d)>=(p-6t-21)/11$.
For a cycle $X$ this contradicts (16) because $t>=8$ and
$ (5t-33)p-30t^2+225t+77
  >=(5t-33)(10t+7/3)-30t^2+225t+77>0. $
For two paths $t>=11$, and we obtain the same contradiction from
$ (5t-39)p-30t^2+195t-17>=5(t+1)(11t-115)/4>0. $
This proves $k<=5t$. #qed

= 11. A second lower bound on the deficit

To improve the coefficient for large $t$ we need two ingredients.
The first excludes a short maximum path in the exterior. The second
locates all links between long slots in a short central interval.

#claim[
  #mark[Lemma 9.] For a longest path or longest cycle $X$ of length
  $c$ in a simple $k$-connected graph, $k>=2$, every $p$-vertex path
  $P$ in $G-V(X)$ satisfies
  #number(17, $c>=(p+1)(k-p+1).$)
]

Assume $s=k-p+1>=1$, else there is nothing to prove. For each vertex
$v$ of $P$ take a fan of $s$ paths to distinct contacts on $X$,
meeting only at $v$ and internally avoiding both $P$ and $X$.
These fans exist by Menger after deleting the other $p-1$ vertices
of $P$, since $|V(X)|>=k+1$. Write $S_x$ for the set of starts
whose fans use $x$, $f_x=|S_x|$. Choose the fans to maximize
$sum_x f_x^2$.

For distinct $x,y$ and distinct $v in S_x,w in S_y$, there are two
disjoint paths linking ${v,w}$ and ${x,y}$ with interiors off $P,X$.
Otherwise apply Menger on the four terminals and all allowed internal
vertices. One vertex $b$ separates the two sets. It is not a terminal,
since the two specified fan paths avoid the opposite terminals.

#pagebreak()
Both paths pass through $b$. Switch the $v$-fan path at $b$ to the
suffix to $y$ of the $w$-fan path. This does give a fan. The new
suffix after $b$ lies in the component of $y$ when $b$ is removed.
The prefix from $v$ and all other paths of its fan avoid that
component within the allowed interiors, by separation. Nor could
another of those paths have ended at $y$, since it avoids $b$.
Symmetrically $w$ can switch from $y$ to $x$. Moving one incidence
from the smaller count to the larger, breaking ties arbitrarily,
strictly increases the sum of squares, a contradiction.

Order the $a>=s$ contacts used by the fans along $X$. Let $h_x$ be
the span of $S_x$ on $P$, at least $f_x-1$. A gap between consecutive
$x,y$ costs at least $2+(h_x+h_y)/2$. The largest distance between
their two sets is at least that mean span. The disjoint paths just
proved allow the intervening segment of $P$ to replace the gap,
with the two links added. For distance zero simply use the component
containing $P$. Thus for a cycle $c>=2a+sum h_x$, including $a=1$
by $c>=k+1>=p+1$. For a path the two end gaps each cost at least
$1+(p-1)/2$, paying for the missing unit terms and half spans even
when $a=1$. Thus $c>=2a+sum h_x>=a+p s>=(p+1)s$. #qed

= 11.1. The central interval

Assume $k>=g t+sqrt(t)+2$ where $g=(18+2 sqrt(46))/7>9/2$. As
$k<=5t$ we have $t>=11$ and $k>9(t+1)/2>4t+4$. By counting slots as
in §9, $c<=t(p+1)$ for a cycle $X$, while $c< (t+1)(p+1)$ for a path.
Thus (17) on a path of order $p$ gives $p>=k-t+1$. Set
$ A=k-2t+2, quad M=min(A,2(p-t+3)/3). $
We will prove $overline(d)>=M/2$.

Fix $0<=a<M/2$. Mark the slots with $d_i<=a$ and call a slot
_short_ when $d_i>=M-a$. Take a marked $F_i$. For any component
of $H-V(F_i)$ containing another nonshort slot $F_j$, each neighbor on $F_i$
reaches $F_j$ without otherwise meeting either slot. Its distance
from the middle of $F_i$ is at most
$ (d_i+d_j-2)/2 < (M-2)/2, $
since joining the longer halves gives a path of order at most $p$.
Thus all such components together have fewer than $M-1$ neighbors on
$F_i$.

#pagebreak()
Let $U_i$ consist of $F_i$ and all components of $H-V(F_i)$ touching
$F_i$ and containing no other nonshort slot. These sets are disjoint
for marked $i$. Indeed any vertex in such a component can reach
$F_i$ avoiding any other marked $F_j$, so lies in a component
containing $F_i$ after $F_j$ is removed. Any nonempty slot meeting $U_i$
lies entirely inside it.

If $U_i$ meets no nonempty short slot, take $min(q_i,k-t)$ disjoint paths
from $F_i$ to $X-S$ in $G-S$, stopping at first arrival. Those
avoiding the central neighbors just counted stay in $U_i$ until
arrival. Trimming gives at most $t-2$ such paths. Thus
$ min(q_i,k-t)<t+M-3, $
yet $q_i>=p-a>p-M/2>=t+M-3$ and $k-t>=t+M-2$. Hence each
marked slot has its own distinct nonempty short slot. Order the deficits as $d_((1))<=dots<=d_((m))$.
For $j<=ceil(m/2)$ with $d_((j))<M/2$, take $a=d_((j))$ to obtain
$d_((m+1-j))>=M-a$. Otherwise the opposite pair already sums to
at least $M$. Summing gives $overline(d)>=M/2$.

#mark[The two lower bounds.] The path bound of (13) dominates the
cycle bound since $(k-4t-4)p+7k-6t>0$. Put
$ z=(5t+5-k)/(5(t+1)) in (0,1/10), quad B=(7k-5t+1)/(5(t+1))>0. $
As $p>3t$, $(p-t+3)/3>2p/9>z p-B$. Hence
$ A/2<=overline(d)<=z p-B. $
For (15) take $R=ceil(sqrt(8t))$, $r=R+3$, $ell=t+R+2<=k-t<p$.
Here $10<=R<=t$. The line $D$ has slope $R/(7R+16)>1/10$ in $p$.
It meets $A/2$ at
$ 2p_0=7k-6t+28+8(R+2(k-t+1)/R). $
Thus $z p_0-B>=A/2$. Indeed if $p<=p_0$ use monotonicity and if
$p>p_0$ use $overline(d)>=D$ and compare slopes. Clearing gives
$ 0<= &-7k^2+36k t-20t^2-12k+120t+128 \
        &+8(5t+5-k)(R+2(k-t+1)/R). $

#pagebreak()
Put $u=sqrt(t)>3$, $w=sqrt(8)u$. Since $k<=5t$ we have
$ R+2(k-t+1)/R<=R+(w^2+2)/R
    =2w+((R-w)^2+2)/R<=2w+3/w. $
Thus eight times this quantity is at most $46u+9/u$. With this
substitution the right side of the preceding inequality decreases
strictly with $k$ for $k>9t/2$. At $k=g u^2+u+2$ the fourth degree
term vanishes since $7g^2-36g+20=0$. What remains is
$ &(266-60g)u^3+(139-40g)u^2+(143-9g)u+67+27/u \
  &< -4u^3-41u^2+103u+67+27/u<0. $
The last expression is negative at $u=3$ and decreasing thereafter.
This contradiction completes Theorem 2. #qed

#set text(size: 11.8pt)
#set par(leading: .63em, spacing: .96em)
= 12. Toward half the connectivity

#claim[
  #mark[Theorem 10.] Under the hypotheses of Theorem 2,
  #number(18, $k <= 2t+100 k^(3/4).$)
  In particular $t>= (1/2-o(1)) k$ as $k$ tends to infinity, uniformly
  in the order of the graph and in the choice of paths and cycles.
]

This bound becomes useful only for large $k$. We give a separate proof.
Two constants determine the main term. For a longest cycle $X$ in a
$kappa$-connected graph write $c$ for its length and $p$ for the maximum
order of a path outside it, when one exists.

+ We first prove $c >= (1/3-o(1)) kappa p$. A sequence of vertex cuts
  along an exterior path separates pieces where a long cycle is available
  from short pieces admitting many direct links to $X$.
+ Now write $s$ for the number of common vertices after the possible
  addition of a universal vertex in §6.1. Under the negation of (18)
  we prove $c <= (2/3+o(1)) s p$. Indeed $c<=s(1+overline(q))$ as
  in §9, with $overline(q)$ the mean order of the slots of $Y$. If
  a slot uses more than two thirds of the available $p$ vertices it
  has to be balanced by other, shorter slots. The key point is to
  control how many long slots can use the *same* short slot.

Both steps use the cycle cover in §§4–5. For the first step we need it
even where no large family of disjoint paths joins the two ends. For
the second we will use the prescribed counts at the terminals. A small
part of the cover can be joined to a path in another slot. The rest
gives detours between two points on that slot. The prescribed counts
balance these alternatives.

#mark[Conventions.] An order counts vertices. A link between two vertex
sets is a path, possibly trivial, with one end in each set. Use of the
word _disjoint_ without qualification includes the ends. A separation
$(A,B)$ of a graph means that $A union B$ is its vertex set and there
are no edges between $A without B$ and $B without A$. Its order is
$|A inter B|$. Throughout, a path with ends in a 2-connected block
lies in the block. Every component off the block has at most one
neighbor in it.

#pagebreak()
#set text(size: 12.6pt)
#set par(leading: .82em, spacing: 1.13em)
= 13. Cuts in the order of a path

For a path $P=v_1 dots v_m$ in any graph $H$, put $lambda(i)$ equal
to the maximum number of disjoint links from the strict prefix to the
strict suffix at $v_i$, with interiors off $P$, for $1<i<m$.
Equivalently take disjoint links in $H-v_i$ and trim each at a
transition from prefix to suffix. Write $P[a,b]$ for the path from
position $a$ to position $b$, and $beta_r=(r-1)/(3r-1)$.

#claim[
  #mark[Lemma 11.] Suppose $b-a>=2$, $r>=2$ is an integer and $lambda(i)>=r$
  whenever $a<i<b$. A 2-connected block of $H$ contains $P[a,b]$
  and a cycle using at least $2 beta_r (b-a)$ edges of that interval.
  The same fraction holds for any nonnegative weighting of those edges.
]

Contract $P[1,a]$ and $P[b,m]$ to terminals, keeping parallel edges.
Number the remaining path $1,dots,d$. Each internal position still
has $r$ links across it, allowed to coincide at either terminal but
otherwise disjoint. Direct edges remain distinct.

#mark[The network.] Give every path vertex a departure and an arrival,
separate nodes. Other vertices have one node each. Each node has unit
capacity except the source, departure $1$, and sink, arrival $d$.
Allow each edge in both directions, always leaving the path at a
departure and entering it at an arrival. An edge between path vertices
gives two arcs of unit capacity. Also allow transfers from arrival $j$
to departure $i$ for every $i<j$. All unspecified capacities are $r$.

Suppose a cut has capacity less than $r$, with nodes split into in and
out copies. Let $h$ be the largest arrival whose out copy is on the
source side, or $1$ if there is none. Then $h<d$. If $h>=2$, all
departures strictly before $h$ have in copies on the source side by
the transfers. All arrivals after $h$ have out copies on the other side.
Thus the $r$ links across $h$ must each cross the cut using distinct
unit capacities. For $h=1$ use the links across position $2$, all
leaving the source. This proves the cut bound.

Take $r$ integral flow paths. For each internal $i$, the first arrival
strictly after $i$ on each flow path follows a departure strictly before
$i$. Indeed that departure was either the source or reached by a strict
backward transfer from a position at most $i$.
The forward links skipping at least one vertex thus give exactly the
input to the minimal-ear selection in §4. They cover each internal
position at least $r$ times, have disjoint interiors and at most one
start and one end per internal position. The remainder of §§4–5 gives
the cycle cover with the same terminal multiplicities.

Average over the cover and expand the two terminals along the required
subpaths of the contracted intervals. The cycle obtained meets both
end intervals. The portion of $P$ between those visits lies in the same
block and contains $P[a,b]$, proving Lemma 11. #qed


#pagebreak()
= 13.1. Nested separations

#claim[
  #mark[Lemma 12.] For integers $m>=L>=1$ and $r>=1$ partition $P$ into
  consecutive intervals $I$ of order at least $L$. At the same time
  partition $V(H)$ into sets $U_I$ containing exactly the indicated
  path vertices. The partitions can be chosen so that
  + a set $T_I$ of at most $2r$ vertices of $H$ meets every edge
    leaving $U_I$, and
  + after trimming $L$ positions at each end of $I$, every strict
    internal position of the remaining interval has $lambda(i)>=r$.
]

For each $i$ with $lambda(i)<r$ take a separation $(A_i,B_i)$ with
$P[1,i] subset.eq A_i$ and $P[i,m] subset.eq B_i$, identifying paths
with their vertex sets. Minimize the order, then $|A_i|$. The minimum
order is $1+lambda(i)<=r$ by Menger in $H-v_i$ since $v_i$ must be in
both sides. For $i<j$ the two separations
$ (A_i inter A_j,B_i union B_j), quad (A_i union A_j,B_i inter B_j) $
are feasible at $i,j$ respectively. Their orders sum to the original
sum. Thus $A_i subset.eq A_j$ by the tie rule and
$B_i supset.eq B_j$ by equality of orders at the first separation.

Choose a maximal list of such positions, spaced at least $L$ apart
including the boundaries $0,m$. Cut just after each chosen position.
A low position in any trimmed interior could have been added. For
each cut take the left set to consist of $A_i without B_i$ and the
vertices of its separator on $P[1,i]$. These left sets are nested.
Take successive differences, adjoining $emptyset$ and $V(H)$ at
the ends. Edges leaving one difference meet one of its two bounding
separators. Their union serves for $T_I$. #qed

= 14. A stronger exterior path bound

#claim[
  #mark[Theorem 13.] Let $X$ be a longest cycle of length $c$ in a
  simple $kappa$-connected graph $G$. Let $P$ be any $p$-vertex path
  in $G-V(X)$. For an integer $n>=6$ with $kappa>=3072 n^4$,
  #number(19, $c >= (1-5/n) kappa p/3.$)
]

Take
$ r=n, quad R=6n, quad L=8n R, quad S=8n L, quad 8n S=3072 n^4, \
 rho=(1-2/n)beta_r, quad N=kappa-(2r+2R+4L+S+2). $
Then $0<rho<1/3$ and $N>=(1-1/n)kappa$. For $p<S$ use (17).
Otherwise let $H$ be the component of $G-V(X)$ containing $P$.
A _contact_ is a vertex of $X$ with a neighbor in $H$. A route through
$H$ between distinct contacts gives a lower bound on each of their
gaps along $X$ by replacement. In particular any gap costs at least two.


#pagebreak()
#set text(size: 13.1pt)
#set par(leading: .9em, spacing: 1.2em)
= 14.1. Contacts and cells

Apply Lemma 12 with $r,L$ to $H,P$. Call the resulting intervals
_cells_. A cell or later subinterval is _small_ if its order is at most
$S$, _large_ otherwise. At most $2r$ vertices in $T_I$ suffice to
control the edges at the boundary of cell $I$. These vertices may lie
on either side.

#mark[Small cells.] Use all positions in a small cell $I$ outside $T_I$.
From each take a fan of $N$ paths to distinct contacts, disjoint except
at their start, with interiors in $U_I$ avoiding $P$. Indeed delete
$T_I$ and the other path positions of this cell. The connectivity left
is at least $N$ and $|V(X)|>=kappa+1$. Menger gives the fan and no
path can leave $U_I$ before reaching $X$.

Write $f_z$ for the number of these fans reaching contact $z$. Choose
the fans maximizing $sum_z f_z^2$ within this cell. By the switching
proof of Lemma 9, distinct starts contributing to distinct contacts
admit two disjoint links between the pairs in the same allowed region.
Thus each gap $g$ between two used contacts satisfies
#number(20, $g>=2+(f_z+f_(z')-2)/2.$)
Indeed the largest distance between their two sets of starts is at
least the mean span. Also $z$ can reach either end of $P[I]$ inside
$U_I$ in length at least $f_z$, taking its farthest contributing start.

#mark[Two different roots.] In a large cell $I$ trim the first and last $L$ positions of $P[I]$.
Let the remaining path be $Q$ of order $m$, numbered $1,dots,m$.
Let $H_I$ be the graph induced on $U_I$ minus those strips.
Lemma 11 in the *original* $H$ gives a cycle of length at least
$2 beta_r (m-1)$ in a 2-connected block $B_I$ containing $Q$.
The cycle may leave $U_I$.

A route from a contact to a vertex of $Q$ with interior in $H_I$
has a first vertex in $B_I$, called its _root_. The route then stays
in the block until it ends. Two contacts with routes having different
roots have a gap of length
#number(21, $g>=2+beta_(r)(m-1)>=rho m.$)
Their routes up to the roots are disjoint since each component off
the block has at most one neighbor in it. Link the roots disjointly
to the cycle within the block, stopping at first encounter, and
take the longer arc. This gives the required replacement.


#pagebreak()
#set par(leading: .65em, spacing: .97em)
#set text(size: 11.95pt)
= 14.2. Leaving a cell

We now need a long route from a single contact
to either end of $P[I]$ staying within $U_I$. Apply Lemma 12 a second
time, to $H_I,Q$ with $R,L$. Call the resulting intervals _parts_ $F$.
Write $U_F$ for the corresponding vertex sets and $T_F$ for the
exceptions, $|T_F|<=2R$. Denote the ordered capacities in $H_I$ relative
to $Q$ by $lambda_I$.

For each large part trim $L$ positions at either end to leave an
interval $[a,b]$ on $Q$ of order $M=b-a+1$. Write $D_F$ for $U_F$
minus these strips.

#claim[
  #mark[Departure rule.] One can exclude at most two further vertices
  so that whenever a contact $z$ reaches $Q[a,b]$ through $D_F$
  avoiding them, it can reach the right end of $Q$ through $H_I$
  with length at least
  #number(22, $rho(M+m-b).$)
  The analogous rule holds on the left.
]

We prove the right rule, using one exclusion. Put $d=m-b$ and $A=M+d$.
If $d>=M/2$ follow the route to its first meeting with $Q$ and go
right along $Q$. This gives at least $d>=A/3$ without an exclusion.
= 14.3. Choosing a cut to leave by

Suppose $d<M/2$. Start with threshold $theta=R$. Take the first
position $y>=b$ with $y<m$ and $lambda_(I)(y)<theta$, or $y=m$ if
there is none. Put $e=m-y$. Define a drop $q$ by
$ q=cases(n & "if "e<=A/n, ceil(A/e) & "if "e>A/n.) $
Define $y'$ in the same way as $y$ at threshold $theta-q$, and put
$e'=m-y'$. We will check below that the thresholds stay positive.

Delete from $H_I$ the positions of $Q$ strictly after $y'$. In this
prefix graph the capacity at every $i$ with $a<i<y$, relative to
$Q[1,y']$, is at least $q$. Indeed in $H_I$ there are at least $theta$
disjoint links across $i$, by the partition for $i<b$ and by the choice
of $y$ afterwards. A lost link ends after $y'$ since its interior avoids
$Q$. The lost links thus cross $y'$ and there are fewer than $theta-q$
of them, or none if $y'=m$.

Lemma 11 gives a block of the prefix graph containing $Q[a,y]$ and
a cycle of length at least $2 beta_q (y-a)$. Exclude the projection
of $Q[y']$ to this block, meaning that vertex itself if in the block,
and otherwise the unique vertex through which it can reach the block.
Our route from $z$ via $D_F$ stays in the prefix graph and reaches
the block at a different vertex. Join the two through at least half
the cycle as for (21), continue to $Q[y']$ and append the deleted
suffix. The length is at least
#number(23, $beta_(q)(A-1-e)+e'.$)

For $e<=A/n$ this is at least $rho A$ since $A>=n$. For $e>A/n$
it also suffices if $e'>=2e/3$. Indeed $beta_q>=(1-1/q)/3$ and
$A/q<=e$, giving at least $(A-1-e-A/q)/3+e'>=(A-1)/3>=rho A$.


#set text(size: 12.9pt)
#set par(leading: .86em, spacing: 1.15em)

#pagebreak()
Otherwise replace $theta$ by $theta-q$ and repeat. Each continuation
decreases $e$ by a factor below $2/3$. As $e<=d<A/3$, at all steps
with $e>A/n$ the drop is at most $4A/(3e)$. The sum of $A/e$ over
those steps is less than $3n$ by a geometric sum backwards. Even a
final drop $n$ leaves threshold at least $n$. Only the successful
pair of cuts supplies an exclusion. This proves (22). #qed

= 14.4. Assigning weights to contacts

In a small part $F$ of a large cell $I$ use all its positions outside
$T_I union T_F$. In a large part use the middle $[a,b]$ outside both
exception sets and the two additional exclusions in the departure rule.

Take fans of $N$ paths to distinct contacts from every used position,
avoiding the other positions of $Q$ in a small part, but allowed to
meet positions in the middle of a large part. In either case delete the
two exception sets, both trimmed strips of the cell, and either the
other positions of the small part or the two strips of the large part
and the two further exclusions. This costs at most
$2r+2R+4L+S+2$ vertices. Menger gives the fans. No path can leave
$U_F$ before reaching $X$, and in a large part it must stay within
$D_F$. Every fan path has a root in $B_I$ lying in the same $U_F$ as
the start.

If $h$ positions are used in total then $h>=(1-1/n)p$. A small cell
loses at most $2r$ out of at least $L$. A large cell loses $2L$ out
of more than $S$, then at most $2r+2R$ out of at least $L$ in a
small part, or $2r+2R+2L+2$ out of more than $S$ in a large part.
The first fraction lost and the largest additional fraction sum to
less than $1/n$.

#mark[Private roots.] Retain on $X$ the contacts used by the fans,
calling them incident to the cells of their starts. In a small cell
give a contact weight $w_(z)(I)=f_z$. In a large cell do the same when
the fan paths reaching it have at least two different roots. If a
contact has just one root $x$ there call it _private_ at $x$.

Consider all contacts private at the same $x$ in $I$. All their
contributing starts are in the same part $F$ since $x in U_F$.
Let $A$ be the union of these starts. Every member of the class
can reach *every* position of $A$ by the required route in $U_F$
or $D_F$. Follow its own path to $x$, then another member's path
from $x$ to the position. The first part avoids $B_I$ up to $x$
and the second stays in it. Both respect the same exclusions and
the interior still avoids $Q$ in the small case.

#pagebreak()
= 14.5. Grouping consecutive contacts

For a private class use one of the following two rules.

+ If some member is incident to another cell, give each such member
  weight $|A|$ in $I$. Give each member incident only to $I$ weight one.
+ Otherwise group each maximal consecutive run of this class in the
  cyclic list of retained contacts. Give each group weight $|A|$ in
  $I$. Set aside for separate payment the gaps inside each run.

All other contacts are single-member groups. These rules are compatible
since each nonsingleton group is incident to only one cell. There are
at least two groups. Otherwise all retained contacts would be private
at a single root in a single large cell. Some used position differs
from that root and at most one path of its fan can go through the root.

Give a group weight zero in cells where it is absent. Write
$W_z=sum_I w_(z)(I)$ for the total weight of group $z$, and $D$ for
the number of gaps set aside. Then
#number(24, $N h <= D + sum_z W_z.$)
For a class of $b$ private contacts at $x$ there are at most
$|A|+b-1$ incidences. Each position except $x$ contributes at most
one because its fan paths are disjoint apart from their start.
The position $x$ contributes at most $b$. Under the first rule at
least one member gets $|A|$ and all others at least one. Under the
second, $l$ runs give $l|A|$ plus $b-l$ internal gaps. Either total
suffices. All other incidences were counted directly.

#mark[Access to a side.] At either extreme contact of a group $z$,
for each incident cell $I$ there is a route to either end of $P[I]$
inside $U_I$ of length at least
#number(25, $rho w_(z)(I).$)
For a small cell use the route after (20). In a large cell take the
leftmost available start for a route to the right. If its part is
small, join there and follow $Q$. If large, use (22). Its $M$ middle
positions and the positions to the right include all starts counted.
Continue along the trimmed strip of $I$, absent from $H_I$. Reverse
for the left. In the first private rule even a contact assigned one
unit can depart with the bound for $|A|$ units.

#pagebreak()
= 14.6. Paying for the group boundaries

For successive groups $z,z'$ let $g$ be the gap from the last contact
of one to the first of the next. We show
#number(26, $2g>=rho(W_z+W_(z')).$)
When incident cells $I<J$ of the two groups are available in either
order, leave each toward the other by (25) and follow $P$ in between.
The cell sets are disjoint, giving
#number(27, $g>=rho(w_(z)(I)+w_(z')(J))+sum_(I<K<J)|P[K]|$)
in the indicated order. In a shared cell $g$ pays $rho$ times either
weight there by (20) or (21), unless both are private at the same
root. If both are supported only there, this exception forces both
weights one by the grouping rule, so (26) holds.

Consider the closed intervals from the first to last incident cell
of each group. For disjoint intervals apply (27) to the outside ends.
Do the same if two nontrivial intervals meet only at an endpoint.
The length of the shared cell pays both contributions since $2rho<=1$
and each weight is at most the cell order.

For two nontrivial intervals overlapping in more than one cell, apply
(27) twice, from each first cell to the opposite last cell. In the sum,
all four endpoint weights are paid. Every cell strictly internal to
either interval is strictly internal to at least one crossing, so its
length suffices.

Suppose $z$ has only cell $I$, strictly inside the other interval.
Cross to both far ends from $I$. For the two departures follow the
same route to a first encounter with $P[I]$, then continue each way.
Their lengths sum to at least $|P[I]|+1$, paying both weights at $I$.

Finally suppose the sole cell $I$ of $z$ is an endpoint of the other
nontrivial interval. Cross to its far end and use the within-cell
comparison to pay $w_(z')(I)$. In the private exception $W_z=1$ and
$z$ can depart with the bound for the full $w_(z')(I)$, so
$g>=rho W_(z')$ and $W_(z')>=W_z$. This proves (26).

Summing and adding the $D$ internal gaps gives, by (24),
$ c>=2D+rho sum_z W_z>=rho N h
   >=(1-2/n)(1-1/n)^3 kappa p/3
   >=(1-5/n)kappa p/3. $
This proves Theorem 13. #qed

#pagebreak()
#set text(size: 13pt)
#set par(leading: .9em, spacing: 1.2em)
= 15. Separating the rows from the columns

Return to Theorem 10 and suppose (18) fails. For two paths adjoin
the universal vertex, as in §6.1. Only in this case put $s=t+1$,
$kappa=k+1$, otherwise $s=t$, $kappa=k$. Name a longest cycle $X$ of
the resulting pair. Write $c=|E(X)|$, $S=V(X) inter V(Y)$, $|S|=s$.
Call the slots of $Y$ _rows_ $F_i$ of orders $q_i$, including empty
slots. Those of $X$ are the $s$ _columns_. Let $H=G-V(X)$, now
possibly disconnected, with maximum path order $p$. As in §9,
#number(28, $c<=s(overline(q)+1)<=s(p+1), quad p>=kappa-s+1>k/2,$)
by (17). Here $k>100 k^(3/4)$ and $3<=s<k/2$ by the elementary
bound $k<=t^2$ in §6 and our assumption. In particular $H$ is nonempty.

#claim[
  #mark[Lemma 14.] In $G-S$ there is a set $K$ of at most
  $4(s+1)^(3/2)$ vertices meeting every path joining a row to a column.
  The set may meet either side.
]

We use the square and crossing argument of Ma and Zhao #refnum(6).
By Menger it suffices to consider disjoint connectors, trimmed to
have interiors off both objects. Form the simple bipartite graph on
rows and columns with one edge per connector. Simplicity follows
from the exchange in §6. Order the rows along $Y$ and the columns
along $X$. Within each, order its incident edges along that slot.

#mark[Two matchings.] For a nonempty subgraph of even degrees list its
edges in row order and in column order, in each case concatenating the
local lists. In each list pair positions $1,2$ then $3,4$ and so on
to form the inner matching. Pair $2,3$ then $4,5$ and so on, wrapping
the last back to the first, for the outer matching.

If both unions of an inner matching with the opposite outer matching
are connected, we obtain a forbidden exchange. Use each connector and
the portions of $X,Y$ indicated by the two matchings. If $Y$ is a
path close it temporarily by one extra edge.

The inner portions lie within single slots and hence avoid the opposite
object. Thus connectedness gives two simple cycles. Remove the extra
edge, if present, from the cycle using the row outer matching, giving a
path even if a connector met a free end. In total every original portion
is used once and every selected connector twice. The length sum increases,
a contradiction.


#pagebreak()
= 15.1. Two crossing squares

When two rows in a square order its two columns alike,
the row outer and column inner matchings give a single circuit. With
reverse orders the two matchings coincide. The same holds with the
sides exchanged. In particular agreement on both sides is impossible.

Call a row pair _rich_ if it has at least nine common columns. Choose
five ordering these rows alike. On any two of these columns the rows
must give opposite orders.

Two rich pairs cannot cross, meaning that their four rows occur
alternately. Indeed choose two of the five columns for the first pair,
then two of the five for the second avoiding the first two and not
crossing them. At least three remain, two on one arc cut off by the
first two. The resulting two squares give connected unions in both
directions.

In column order, after a cyclic rotation by whole columns, the squares
form consecutive groups. Each gives a single column-outer, row-inner
circuit. The two outer joins between groups splice these into one.
In row order the squares alternate. Label the selected edges along
the four rows, using primes to denote the edge at the same column in
the other row of that square. Their list has the form
$ a,b, quad c,d, quad b',a', quad d',c'. $
The column inner matching pairs corresponding primed and unprimed
edges. Together with the row outer matching it gives the circuit
$ b,c,c',a,a',d',d,b',b. $
This is the forbidden exchange.

Pad each side to $l=s+1$ vertices. Noncrossing pairs of rows form an
outerplanar graph, so at most $2l-3$ pairs are rich. For $e$ connectors
the number of common columns summed over row pairs is thus bounded
above and below by
$ e(e-l)/(2l)<=sum_j binom(deg(j),2)<=8 binom(l,2)+(2l-3)l<=6l^2, $
summing over columns $j$. Hence $e<=4l^(3/2)$ as required. #qed

#pagebreak()
= 15.2. How many vertices can leave their row?

For the rest of the proof take
$ u=k^(1/4)>100, quad n=floor(u), quad epsilon=1/n, quad
  R=1024n^2, quad lambda=2/3. $
Then $p/3>R+1$ and $kappa-2s-R>=80u^3$. For a nonempty row
$F_i$ let $W_i$ be the union of the other rows. Call a vertex of $F_i$
_usable_ if it admits $R+1$ paths in $H$ to $W_i$ disjoint except
at the start. Put $ell_i$ equal to one plus the number of unusable
vertices, also for empty rows.

#claim[
  #mark[Lemma 15.] For the set $K$ of Lemma 14,
  #number(29, $ell_i<=1+|K inter F_i|+|K|/(kappa-2s-R), quad
    overline(ell)<u^3/5.$)
]

For every pair consisting of row $i$ and column $j$ admitting a
connector choose a single vertex $u_(i j)$ meeting all connectors
between them. Indeed two disjoint ones are impossible. Apply Menger
in the induced graph on these two slots and the vertices off both
objects, trimming paths to connectors as before.

Take an unusable vertex $v$ of $F_i$ outside $K$. In $G-S$ take a fan
of $kappa-s$ paths from $v$ to distinct vertices of $X-S$, stopping
at first arrival. At most $R$ visit other rows. Each remaining path
trims at its last row visit to a connector, thus passes through the
corresponding $u_(i j)$. For each $j$ with $u_(i j)!=v$ at most one
such path is possible. At least $kappa-2s-R$ therefore use columns
with $u_(i j)=v$. Each is already a connector from $v$, since
otherwise its trimming would miss $v$. These paths encounter at least
$kappa-2s-R$ different vertices of $K$.

Within this row two different vertices $v,w$ so considered cannot
encounter the same vertex of $K$ on their counted paths. Combine
the prefix from $w$ to this vertex with the suffix toward the column
corresponding to $v$, shortening repetitions. This gives a connector
missing $v$, even at a shared column end. This proves the first bound.
The second follows from
$ overline(ell)<=1+(16/3)sqrt(k)+4k^(3/2)/(80u^3)<u^3/5 $
using $s>=3$ and $s+1<=k$. #qed

#pagebreak()
= 16. Disjoint regions around the rows

The remainder of the proof will compare each row with others reachable
from it. For each nonempty $F_i$ choose a separation $(A_i,B_i)$ of
$H$ with $F_i subset.eq A_i$ and $W_i subset.eq B_i$. Minimize its order
and then $|A_i|$. Write
$ T_i=A_i inter B_i, quad U_i=A_i without B_i, quad
  D_i=U_i union V(F_i). $
Use $D_i$ also for the induced subgraph, called the _domain_ of row
$i$. It is connected. A component of $D_i$ missing $F_i$ could
be moved from $U_i$ to $B_i without A_i$ without changing the order.
The domains are disjoint. For $i!=j$ the two separations
$ (A_i inter B_j,B_i union A_j), quad (A_j inter B_i,B_j union A_i) $
are feasible at $i,j$ respectively with the original sum of orders,
so $A_i subset.eq B_j$ and $A_j subset.eq B_i$. Also $U_i$ misses
every other row.

By Menger choose $|T_i|$ disjoint paths from $F_i$ to $W_i$ and
trim to meet those sets only at their ends. Each uses exactly one
vertex of $T_i$ and all are used. For $a in T_i$ write $L_(i,a)$,
$R_(i,a)$ for the portions from $a$ to $F_i,W_i$ respectively.
Either can be trivial. Apart from $a$ the first lies in $U_i$, the
second in $B_i without A_i$.

#mark[Passages.] A passage with label $a in T_i$ starts at $u in D_i$.
If $a in F_i$ and $u=a$, take $R_(i,a)$. If $a in T_i without F_i$
and $u in U_i$ is adjacent to $a$, take $u a$ followed by $R_(i,a)$.
In either case the path leaves $D_i$ immediately and never returns.

Stop at the first visit to another domain $D_j$. If this vertex is
in $F_j inter T_j$, stop there. Otherwise it is in $U_j$ and its
predecessor $b$ lies in $T_j$. Replace the portion after $b$ by
$L_(j,b)$. We thus obtain a path from $u$ to the _target_ $F_j$,
meeting it only at the end and meeting no domain except $D_j$ after
leaving $u$. Fix all these choices.

Two passages from $i$ with distinct labels and distinct starts are
disjoint. This held before replacement. For a common target $j$ the
vertices used in $T_j$ are distinct, and the added portions in $U_j$
are disjoint. For distinct targets use the disjoint domains.

#pagebreak()
= 16.1. Weights for the comparison

Define a score, using $z_+=max(z,0)$,
#number(30, $B'_i=3ell_i+2n+4, quad
   x_i=((1-epsilon)(q_i-B'_i)_+/p-16epsilon)_+.$)
Call $i$ _active_ if $x_i>lambda=2/3$, with excess $a_i=x_i-lambda$.
Call other rows _low_. Our goal is $overline(x)<=lambda$. A nonempty
row satisfies $p x_i<=q_i-1$. We write $y_j=x_j$ for a target row.

Normalize lengths in $H$ by dividing by $p$, so all paths have length
less than one. For a passage $e$ starting at $u_e$ in $D_i$, let
$m_e$ be the greatest normalized length of a path within $D_i$ starting
at $u_e$. Call $e$ _primary_ if $m_e>1/2$. Write $y_e$ for its target
score and $d_e$ for the signed displacement of its arrival from the
midpoint of that row, measured in normalized length in a fixed orientation.
Set $delta_e=|d_e|$. Partition $[-1/2,1/2]$ into $n$ intervals of
length $epsilon$. Call a selection of passages _concentrated_ if their
$d_e$ belong to one such interval.

An _ear_ offered by $i$ consists of a path in $D_i$ between two distinct
passage starts together with their disjoint passages. Its weight $w$
is the normalized length of the path within $D_i$ alone. We may always
use a lower bound for $w$.

#claim[
  #mark[Path comparisons.] For a passage $e$ and an ear with passages
  $e,f$, respectively,
  #number(31, $m_e<=1-y_e/2-delta_e,$)
  #number(32, $w<=cases(
      display(1-(y_e+y_f)/2-delta_e-delta_f) quad & display("for different targets,"),
      display(1-y_e+|d_e-d_f|) quad & display("for a common target.")
  )$)
]

Indeed append a passage and take the longer half of its target from
the arrival. When the targets of an ear differ, do this at both ends.
For a common target replace the segment between arrivals by the ear.
In particular a concentrated pair always has
$w<=1-(y_e+y_f)/2+epsilon$.

We next classify the active sources into two types. Ordinary sources
use primary passages. Exceptional sources may have only shorter paths,
but they can furnish ears with many choices of endpoints.

#pagebreak()
= 16.2. An interval with large cuts

#claim[
  #mark[Exceptional sources.] Every source assigned to this type will
  have $x_i<=3/4$ and a list of at least $100n^2$ passages with
  distinct starts and labels to targets with $y_e<=2-2x_i<lambda$.
  From *any* $2n^2$ or more entries one can choose two giving an ear of
  weight
  #number(33, $w>=2x_i-1+8epsilon=1/3+2a_i+8epsilon.$)
  For a common target the two arrivals have distance at most $epsilon$.
]

Fix an active $i$. Trim $ell_i+n$ positions at each end of $F_i$ to
leave an interval $Q$ of length at least $q_i-B'_i$ in edges. Suppose
every strict interior position of $Q$ has ordered capacity at least $n$
relative to $F_i$ in $D_i$. By Lemma 11 there is a cycle in $D_i$
retaining at least $2 beta_n$ of those edges. This gives normalized
length
$ h>=2(x_i+16epsilon)/3 $
since $beta_n>=(1-epsilon)/3$. Take the earlier end of every retained
edge. More than $p/3$ usable vertices lie on the cycle, since there
are at least $2p(x_i+16epsilon)/3$ such ends and $ell_i<p/9$ by (30).

By Menger there are $R$ disjoint paths from this cycle to $W_i$ in
$H$. Deleting fewer than $R$ vertices leaves a usable vertex on it
and one of its paths to $W_i$. Cut each path at its first vertex $a$
of $T_i$, stopping one edge earlier if $a$ is off $F_i$. We get
distinct starts and labels for passages and disjoint links to them
from the distinct last visits to the cycle on the cut prefixes. A link
can be trivial.

From any more than $n^2$ passages choose a concentrated pair whose
cycle vertices are in the same one of $n$ half-open arcs of equal
length, measured around the cycle. The two links and the
longer complementary arc give an ear of weight at least $h-epsilon$,
since $h<=1$. In particular $m_e,m_f>=h-epsilon$.

For $x_i<=3/4$ we have $2x_i/3>=2x_i-1$. At most $n^2$ passages
have $y_e>2-2x_i$, since the pair chosen among any more would
contradict (32). Discard those. This gives the required exceptional
list including (33).

#pagebreak()
For $x_i>3/4$ both chosen passages are primary. By (32) one of them
has $y_e<=1-h+2epsilon$. Classify $i$ as ordinary with this passage.
We have
#number(34, $x_i>3/4, quad m_e>=2x_i/3, quad y_e<=1-2x_i/3.$)

= 16.3. Splitting at a small cut

Otherwise take a position $b$ strictly inside $Q$ of ordered capacity
below $n$. As in Lemma 12 there is a separation of $D_i$ of order at
most $n$, putting the prefix through $b$ on the first side and the
suffix from $b$ on the second. Its separator contains $b$. Choose a
usable vertex $v$ among the first $ell_i+n$ positions outside the
separator, and $w$ likewise among the last. This is possible by the
definition of $ell_i$. Their interval $P$ has normalized length $X_0$
satisfying $(1-epsilon)X_0>=x_i+16epsilon$.

If $v$ or $w$ lies in $T_i$, the passage there satisfies by (31)
#number(35, $m_e>=X_0>x_i, quad y_e<=2-2x_i.$)
Classify $i$ as ordinary with this passage. Otherwise $v,w in U_i$.

#mark[Two families.] Add a new vertex $z$ to $D_i$. At each of $v,w$
take the $R+1$ paths witnessing usability and stop at their first visits
$a$ to $T_i$. If $a in F_i$ append $a z$. Otherwise replace the last
edge $u a$ by $u z$. Keep parallel edges distinct. Thus each terminal
edge to $z$ has an associated passage with label $a$ and start at the
other end of this edge.

In each family discard paths meeting the small separator before $z$.
At least $R-n$ remain, disjoint except at the two ends of the family.
Apart from $z$ the families lie on opposite open sides. Within each
family all labels are distinct. If a passage starts at $v$ in its own
family, or at $w$ in its own family, it already gives (35) and we use
it directly as above. Henceforth all starts are distinct, including
across the families.

The two uses of the local cover below differ in their prescribed path.
We first use all of $P$, then its two parts cut at $b$.

#pagebreak()
= 16.4. The terminal counts in the cover

Use any $n+1$ paths of the family at $v$. Work in the union of these
paths, $P$ and a separate artificial edge $w z$. Apply Lemma 3 with
$r=n$ to the prescribed path $P$ extended by this edge. The cover
selects $n$ ordinary terminal edges at $z$ in addition to $w z$.
Index them by their passages.

For each selected edge $e$ let $o_e$ be the maximum normalized number
of edges of $P$ retained on a cycle in the cover using $e$ and the
artificial edge. After deleting $z$ this gives an open path in $D_i$
from $u_e$ to $w$, so $o_e<=m_e$. For distinct $e,f$ define $w_(e f)$
in the same way for their pair and set $w_(e e)=0$. A positive term
$w_(e f)$ gives an ear of at least that weight, because the associated
passages are disjoint.

#claim[
  #mark[Cover inequality.] With the averages over the $n$ edges and
  over the $n^2$ ordered pairs, respectively,
  #number(36, $x_i+16epsilon<=(1-epsilon)X_0
        <=overline(o)+overline(w)/2.$)
]

Indeed after division by $p$ the total retained is at least
$2n(n-1)X_0$. Each ordinary edge pairs with the artificial edge in
$2n$ cycles, and each pair of distinct ordinary edges occurs twice.
Thus the total is at most $2n^2 overline(o)+n^2 overline(w)$. The
same argument applies from $w$.

#mark[Nonprimary passages.] If at least $R/4$ paths of either family
have nonprimary passages, use those paths. From any $2n^2$ of them
choose $n+1$ concentrated ones for (36). All terms $o_e,w_(e f)$
are at most $1/2$. Thus $x_i<=3/4$ and some pair has
$w_(e f)>=2x_i-1+32epsilon$. At most $2n^2$ paths can have
$y_e>2-2x_i$, by (32) applied to a concentrated pair among them.
Removing these gives the required list (33). Classify $i$ as exceptional.

Every other active source in this case is ordinary, with at least
$3R/4-n$ primary paths at each end. It remains to see how much the
targets of these two families must contribute.

#pagebreak()
= 16.5. Choosing two sets of arrivals

Suppose at least $R/2$ primary paths remain available in each family.
Choose $n+1$ at each end so that all labels are distinct across both
sets, each selection is concentrated, and either
+ the target sets are disjoint, or
+ the selections have one common target and all arrivals of one
  selection strictly precede all those of the other on it.

To do this take $R/4$ paths of the first family, then $R/4$ of the
second avoiding the labels used. If some target accounts for at least
$R/16$ on the first side, take these paths and at least $R/8$ on the
second either all to this target or all avoiding it. Otherwise group
first-side targets until their total is at least $R/16$ and less than
$R/8$. Either the group or its complement has at least $R/8$ on the
second side. Use this part there and the other part on the first side.

In the common target case all arrivals are distinct by the passage
construction. Retain $R/32$ on each side ordered as required by
comparing medians. Finally choose $n+1$ concentrated paths each way,
possible since $R/32>=n(n+1)$.

#mark[The split cover.] At each endpoint separately apply the cover
argument to its own part of $P$ up to $b$, using an artificial edge
$b z$ each time. In each application use *only* the union of that
part, its selected paths and the artificial edge. Write $X_1,X_2$
for the normalized part lengths, $O_1,O_2$ for the averages of open
terms, and $W_1,W_2$ for the averages over ordered pairs, as in (36).
Both parts have positive length. Thus
#number(37, $X_1+X_2=X_0, quad (1-epsilon)X_d<=O_d+W_d/2
   quad (d=1,2).$)

The two open paths can be joined at $b$ with disjoint passages. Each
can also extend along the entire opposite part. Indeed the two families
avoid the separator and the two parts meet only at $b$. A path using
two ordinary edges cannot visit $b$ after deletion of $z$, since
without the artificial edge $b$ has only one incident edge in the union
used for that cover, and neither passage starts there. Such paths on
the two sides are disjoint.

#pagebreak()
= 16.6. Cancelling two displacements

If the target sets are disjoint, let $y_1,y_2$ be their least scores.
Joining the open paths gives
$O_1+O_2<=1-(y_1+y_2)/2$ by (32). Also $W_d<=1-y_d+epsilon$
by concentration. Thus (37) gives
#number(38, $x_i+y_1+y_2<=2.$)

If the selections have the same single target of score $y$, write
$Delta_d$ for the mean absolute displacement of the $n$ ordinary
edges selected by cover $d$. Then
$ O_1+O_2 &<= 1-y+Delta_1+Delta_2, \
   O_1+X_2+O_2+X_1 &<= 2-y-Delta_1-Delta_2, \
   W_1+W_2 &<= 1-y+2epsilon. $

The first follows from (32) on the joined open paths, averaging over
independent choices. The second uses (31) on each open path extended
along the opposite part. For the last, combine any two positive
two-passage terms from opposite sides. The four passages are disjoint
and the arrival intervals on the target are disjoint. Replace both in
that row to get one path, losing at most $2epsilon$ of its length.
For a zero term simply use (32) on the other side. Average over both
choices of pairs.

#let earplot() = block(width: 100%, height: 28mm)[
  #let point(x,y) = (x*1mm,y*1mm)
  #let seg(x,y,u,v,c: teal,w: 1.5pt) = place(top+left,line(
    start: point(x,y), end: point(u,v), stroke:w+c))
  #for (a,b) in ((21,57),(96,132)) {
    seg(a,19,b,19,c: dim,w: .85pt)
    seg(a,19,a+5,6,c: rust)
    seg(a+5,6,b - 5,6)
    seg(b - 5,6,b,19,c: rust)
    for x in (a,b) {
      place(top+left, dx:x*1mm-2pt, dy:19mm-2pt, circle(radius:2pt,fill:ink))
    }
    place(top+left, dx:(a+13)*1mm, dy:20mm, text(size:10pt)[$<=epsilon$])
  }
  #for (a,b) in ((5,21),(57,96),(132,154)) {seg(a,19,b,19)}
  #place(top+left, dx:34mm, dy:-.5mm, text(size:10pt)[$w_1$])
  #place(top+left, dx:109mm, dy:-.5mm, text(size:10pt)[$w_2$])
]
#earplot()
#label[*Figure 6.* Two ears replace separated intervals of one row.
Rust segments are passages. The two horizontal paths off the row
have weights $w_1,w_2$ bounded in sum by $1-y+2epsilon$.]

Adding the three inequalities cancels both displacements. By (37),
$ 3(x_i+16epsilon)<=2(O_1+O_2)+X_1+X_2+W_1+W_2<=4-3y+2epsilon. $
In particular
#number(39, $x_i+y<=4/3.$)

#pagebreak()
= 17. How many ears can use the same rows?

#claim[
  #mark[Lemma 16.] For each of some exceptional sources choose one
  ear of weight greater than $1/3$ as in (33). If the arrivals use
  $l$ low rows in total, there are at most $2l$ such sources.
]

In the union of the chosen ears and the $l$ target rows contract
the internal path of each ear in its source domain to a mark. These
paths are disjoint and no other ear's passages visit them. Every
mark has degree two with the two incident edges leading from opposite
ends of the contracted path. A simple path through three marks lifts
to one through all three contracted paths, even at an endpoint by
traversing its whole path. The normalized length exceeds one, impossible.

Consider each component separately. With at most two marks the bound
is immediate, since each component with a mark meets a target row.
Otherwise no block contains two marks. Indeed join a third mark to
such a block up to first entry, trivially if already inside. From the
entry a path in the block visits both marks. In a 2-connected block
reach a cycle through them and traverse from its first point through
both. The bridge case is immediate.

Use the block-cut tree, treating bridges as blocks. Represent each
marked cut vertex by its own node and every other mark by its block
node. These nodes are distinct and no three lie on a tree path.
Otherwise join the extreme marks through the middle one. In a
2-connected intermediate block a path between the two specified
vertices can include any third vertex. If it is off an initial path,
take a two-fan from it to that path and replace the segment between
the two distinct landings.

Nodes with no three on a tree path are leaves of their minimal
spanning subtree. They number at most the leaves of the full tree,
by extending outward if necessary. Each leaf block has a target row
vertex outside its one cut vertex. Indeed every edge in the union
lies on a path between target row vertices, and a simple path meeting
the block off that cut vertex must have an end there. A target row
meeting this part of a leaf block likewise has one of its ends there.
Thus the number of leaf blocks is at most twice the number of target
rows in this component. Summing proves the lemma. #qed

Our next step controls simultaneous use of one low row by exceptional
and ordinary sources. A primary passage places tighter restrictions
than Lemma 16 alone.

#pagebreak()
= 17.1. Reserving part of a low row's deficit

For each low target $j$ let $cal(E)_j$ consist of exceptional sources
with at least $16n^2$ list entries to $j$. Write $M_j$ for their
largest excess, zero for the empty set. Define the reservation
#number(40, $r_j=cases(
   display(2M_j) quad & display("if " y_j<=1/3,), display(M_j) quad & display("if " y_j>1/3.)
 )$)
Then $y_j+r_j<=lambda$ since every such list satisfies
$y_j<=2-2x_i=lambda-2a_i$. We will use the reservation only at
a low target also used to balance an ordinary source.

#claim[
  #mark[Lemma 17.] Suppose a primary passage $e$ from an ordinary
  source has a low target $j$ with $cal(E)_j!=emptyset$. Put $y=y_j$
  and $M=M_j$. Then
  #number(41, $m_e<=2/3-2M, quad m_e<=1-y/2-(1/3+2M)/2.$)
  Also $|cal(E)_j|<=1$ if $y>1/3$.
]

Choose a source attaining $M$ and an ear of weight $w$ by (33) with
both ends on $F_j$. Attach the path of length $m_e$ to its passage.
If this passage meets either ear passage use the first intersection
and go back to the ear. Otherwise join along $F_j$. The two source
domains are disjoint and the passages after their starts avoid both.
Already $m_e+w<=1$, proving the first inequality of (41).

In this joining we can also use at least $y/2-delta_e-epsilon$ of
$F_j$. For an intersection off the row traverse the ear and go to the
row by its unused passage, taking the longer half. Otherwise let
$c_e$ be the arrival of the primary passage. The two ear arrivals
bound an interval of length at most $epsilon$. If $c_e$ is outside
it, move toward it, replace it by the ear and continue to the end.
If inside, go to one arrival, take the ear and extend outward from
the other. At equality with an arrival depart directly by its passage.
We lose at most $epsilon$ from the distance from $c_e$ to an end. Thus
$ m_e+w+y/2-delta_e-epsilon<=1. $
Adding (31) and using (33) proves the second inequality of (41).

#pagebreak()
= 17.2. Two ears on the shorter side

Assume $y>1/3$. On the side of $c_e$ extending to a farther end of
$F_j$, no exceptional list has at least $2n^2$ arrivals strictly
beyond $c_e$. Otherwise use (33) to choose an ear there. The previous
joining gives a row contribution of at least $y/2-epsilon$. This is
immediate for an intersection off the row, and on the row we go
toward the farther end and lose only the replaced interval. But
$ m_e+w+y/2-epsilon>1/2+1/3+1/6=1. $

Thus each source in $cal(E)_j$ has more than $12n^2$ arrivals strictly
on the other side of $c_e$, since its arrivals are distinct. Given
two such sources choose $2n^2$ entries of each with all positions
of one strictly preceding all positions of the other, by comparing
their medians and discarding ties. Use (33) for each selection. This
gives two ears with disjoint arrival intervals on $F_j$, and $c_e$
outside both on the same side.

#mark[One path through both ears.] Contract each internal path to a
mark as in Lemma 16. Each ear and its arrival interval give a cycle
through its mark. If the two cycles are disjoint, join them by the
segment of $F_j$ between their intervals. If the primary passage
meets neither cycle before $c_e$, start along the row from $c_e$
and take both ears in turn. Otherwise stop at first intersection with
either cycle, which is off the row. Traverse that cycle via its mark
toward the endpoint of the joining segment, then go to the other cycle
and through its mark. The two specified points on the first cycle
are distinct.

If the cycles intersect, their intersections are off the row. The two
cycles together with the joining segment form a 2-connected graph.
Deleting any one vertex either leaves a common vertex of the cycles
or leaves the joining segment intact when their only common vertex
was deleted. Take first entry into this union along the primary passage,
continued along the row if necessary. From any entry we can reach a
cycle through the two marks and then visit both.

In each case the approach misses the marks until entry and the path
lifts through both full internal paths, even if it ends at a mark.
Its normalized length exceeds $1/2+2/3$, impossible. This proves
Lemma 17. #qed

#pagebreak()
= 18. Balancing the ordinary sources

We prove that for each ordinary active $i$ we can select one or two
distinct low targets reached by its primary passages so that
#number(42, $a_i<=sum_(j " selected")(lambda-y_j-r_j).$)
Call these targets _protected_. The choices are automatically disjoint
between ordinary sources. To see this delete from $H$ all ordinary
active domains, retaining exceptional and low domains. Each remaining
component can receive primary passages from at most one ordinary
source. Indeed a primary passage to it leaves its source domain
immediately and stays in the component thereafter. Two long paths
from different sources would join through the component and have
combined length greater than one. Thus each component has at most
two protected rows.

Write $x=x_i$. For (35) we have $x+y_e<=2-x<4/3$, and (41) rules
out a positive reservation because $m_e>2/3$. This gives (42).

For (34) put $y=y_e$ and $M=M_(j(e))$, where $j(e)$ is the target.
We have $y<=1-2x/3<1/2$. Since $2x/3<=m_e$, (41) gives
$M<=(1-x)/3$, also true when $M=0$. If $y>1/3$ then
$ x+y+M<=x+1-2x/3+(1-x)/3=4/3. $
For $y<=1/3$ use $x+y+2M<=x+1/3+2(1-x)/3<=4/3$.

#mark[Two families at a small cut.] Suppose one family has at least
$R/8$ primary paths to low rows with positive reservations in (40).
Choose $n+1$ concentrated ones all with $y_e<=1/3$ or all with
$y_e>1/3$. This is possible by taking the larger class and then
one of the $n$ displacement intervals. Apply (36) without splitting
$P$. Average over the $n$ selected ordinary edges, evaluating $M,y,r$
at the corresponding targets.

In the first case $o_e<=m_e$ and $w_(e f)<=min(m_e,m_f)$. Thus by
(41) and (36)
$ x<=3 overline(m)/2<=1-3overline(M), quad
    overline(y+r)<=1/3+2overline(M). $
So $x+overline(y+r)<=4/3$. Some single target suffices for (42).

#pagebreak()
In the second case (41) and the concentrated version of (32) give
$ x+16epsilon<=1-overline(y)/2-1/6-overline(M)
                  +(1-overline(y)+epsilon)/2. $
Again $x+overline(y+r)<=4/3$ and one target suffices.

Otherwise each family has at least $R/2$ primary paths left after
discarding all paths to low targets with positive reservations.
Indeed each began with at least $3R/4-n$ primary paths. Apply
§§16.5–16.6. A common target in (39) satisfies $x+y<=4/3$ so is
low and suffices. For distinct targets in (38) we have
$x+y_1+y_2<=2$. If either $x+y_d<=4/3$, take that target. If
neither, then $y_1,y_2<2/3$. Together they give (42) since
$3lambda=2$. This finishes the ordinary sources.

= 18.1. Balancing the exceptional sources

Each exceptional domain is connected and remains in the construction
for (42). Its target rows are low and remain connected to it through
its passages. Thus it can see at most two protected targets.

If an exceptional source belongs to $cal(E)_j$ for any protected
$j$, assign it to one such $j$. For $y_j>1/3$ there is at most one
assignment there by Lemma 17. For $y_j<=1/3$ there are at most two.
Indeed choose for each such assignment an ear using that row twice
by (33) and apply Lemma 16 with this one target. Thus (40) covers
these assigned excesses.

Every other exceptional source has fewer than $16n^2$ entries in
its list to either protected target it might see. Remove all these
entries, leaving at least $68n^2$, and use (33) to choose an ear to
unprotected targets. For each real $z>0$ take just the remaining
sources with $a_i>=z$. Their targets have $lambda-y_j>=2a_i>=2z$.
Lemma 16 gives
#number(43, $|{i " remaining" | a_i>=z}|
   <=2|{j " low, unprotected" | lambda-y_j>=2z}|.$)

Integrating over $z>0$ gives a bound on the remaining excesses by
the sum of the deficits of the unprotected low rows. These are finite
step functions. Each right-hand term contributes twice half the
deficit. Combining with (40) and (42) proves $overline(x)<=lambda$.

#pagebreak()
= 18.2. Combining the two estimates

From (28) and (30),
$ c &<=s(overline(q)+1) \
    &<=s p ((2/3+16/n)/(1-1/n)+(overline(B')+1)/p) \
    &<=s p (2/3+20/u). $
Indeed the extra term in the first fraction above $2/3$ is
$(16+2/3)/(n-1)$. Use $u/(n-1)<1.03$ since $u>100$. For the
other term use $overline(ell)<u^3/5$ from (29) and $p>u^4/2$, giving
$ (overline(B')+1)/p < 2(3u^3/5+2u+5)/u^4<2/u. $

For Theorem 13 take $n'=floor(u/8)>=12$. Its connectivity requirement
holds since $3072(n')^4<=3072 k/8^4<k<=kappa$. Use a maximum-order
path of $H$ in (19) to obtain
$ (1-5/n') k<=2s+60s/u. $
Here $5k/n'<44u^3$ by $n'>u/8-1$. As $s<=t+1$ and $s<k/2$ we have
$ k<=2s+5k/n'+60s/u<2t+100 k^(3/4), $
contrary to our assumption. This proves Theorem 10. #qed

#mark[The loss in Theorem 10.] In (29) the subtraction of $2s$ has
two origins. A fan in $G-S$ starts with a loss of $s$ in the connectivity.
A further $s$ is allowed for one path per column through a prescribed
vertex different from the fan start. The remaining paths, when numerous,
force incidences with $K$ that can be counted separately for different
starts of the row. Even an improvement in the size of $K$ alone leaves
the same obstruction near $s=kappa/2$.

There is a second issue in the balancing argument. Primary paths have
normalized length greater than $1/2$ and thus cannot approach a common
component from distinct sources. For the other sources we use ears of
weight greater than $1/3$ in Lemma 16, forbidding three marks on a
path. Both cutoffs matter when reducing the threshold $lambda$.

#pagebreak()
#set text(size: 12pt)
#set par(leading: .68em, spacing: 1em)
= 19. An open path retaining strictly more than half

We now pass the half threshold. Our final theorem, Theorem 21,
will even allow each path to be longest between its own prescribed
ends. It relies on an open form of the cycle cover. For this part
we need the actual disjoint paths, including portions that the
ordered-cut construction discarded.

#claim[
#mark[Theorem 18.] In a finite undirected graph, parallel edges allowed,
let $P$ be an $a,b$ path, $a,b$ distinct and $z$ outside it. Suppose
there are at least $10^(30)$ internally vertex-disjoint $a,z$ paths.
Give the edges of $P$ any nonnegative weights, of positive total.
There is a $b,z$ path retaining more than
#number(44, $1/2 + 10^(-12)$)
of that total. No assumption on the number of vertices of $P$ is
needed.
]

Here and below a weight refers only to the original edges retained,
so adding zero-weight edges and using them in place of parallel
original edges does no harm. We first recall two consequences of
Lemma 3, with $r+1$ paths and $r>=4$.

- Given a path of weight $D$ between the linked terminals we can
  retain at least $2(r-1)D/(3r-1)$ on a cycle through the terminals.
- If the given path starts at one linked terminal, ends at a third
  vertex and avoids the other linked terminal, add a separate edge
  of weight zero from this free end to the other terminal.
  On deleting the terminal from the cycles, call the terms using
  the added edge open, and the others closed. An open term thus
  comes from a path from the free end to that terminal. If $O,W$
  bound the retained weights of the open and closed terms respectively,
  then
  #number(45, $(1-1/r) D <= O + (1-1/r) W/2.$)
  This follows from the multiplicities $2r^2,r(r-1)$ at that
  terminal. In particular an open path retains at least $D/4$,
  since $W<= D$. Only this previously established weak inequality
  will be used inside the proof of (44).

These applications use a path of at least two edges after adding
the extra edge, when required. In a two-terminal application to
one edge, take the edge and any other terminal path.

= 19.1. Preparing two paths to the middle

Normalize the total to one. Suppose that every $b,z$ path retains
weight at most $U=1/2+ eta$, where $eta =10^(-12)$. Append a fresh
leaf to $b$ by a zero-weight edge and use that leaf as $b$. This
does not change the assumption. Reduce the graph to $P$ and exactly
$10^(30)$ of the disjoint paths, called strands. Compress each strand
between successive visits to $P$ and between its last visit and $z$,
using separate edges of weight zero. All paths constructed in the
compressed graph lift. The interiors that have been suppressed are
disjoint from one another and from $P$. Each strand must visit $P$
besides $a$, or we could retain all of $P$. Call its last vertex on
$P$ its tip.

Consider *any* subfamily of at least $10^(26)$ strands and take
the earliest tip $h$ in order from $a$ to $b$. Write $X$ for the
weight from $a$ to $h$. The path from $b$ through $h$ to $z$ gives
$X>=1/2- eta$. Orient the two parts of $P$ as
$ A=a dots h, quad B=b dots h. $
Coordinates on each are the original weights from its start. When
the weights tie we use the actual order of vertices on the path.

Discard the strand through $h$. On each remaining strand take its
first vertex $f$ on $B$, and its predecessor $x$. Thus $x in A-h$.
The $f$ are distinct and the $x$ are distinct except possibly at $a$.
Put $r=10^(12)$. Choose $r+1$ of the strands with coordinates of
$f$ in one interval of width $eta$, by partitioning $[0,1]$ into
$r$ such intervals with ties assigned consistently.

Use their prefixes up to $x$ and replace the last step $x f$ by
an edge to a new terminal $t$, one edge per strand. Together with
$A$ these form the graph for (45), with free end $h$ and linked
terminals $a,t$. To any open path restore $x f$ for its terminal
edge and append $B$ from $f$ toward $b$ and the edge $h z$. The
result is simple. Hence $O<= U-y$, where $y$ is the least of the
selected $f$ coordinates. A closed term uses two distinct terminal
edges. The remaining path avoids $h$, which has degree one before
the artificial edge of (45) is added. Restore the two steps to
the corresponding vertices of $B$. Replace their intervening segment
of $B$ by this route and append $h z$. Thus
$ W<=U-(1-X)+eta=X-1/2+2eta. $
This bound also covers the possible two-edge cycle at $a,t$.
By (45) we have
$ X-eta<=1/4+X/2+2eta-y, quad X<=1/2+6eta, quad y<=4eta. $
In particular all selected $f$ have coordinate at most $5 eta$.

All the selected $x$ have coordinate at most $32 eta$. To see this,
choose a strand with $x_star$ of largest coordinate, and omit it from
the same construction. For a positive coordinate apply the open
bound of (45) with $r=4$ to $A[a,x_star]$ and five remaining strands
in the graph without $h$. This gives a path from $x_star$ to $t$ of
weight at least a quarter of that coordinate. Restore its last edge
to $B$ and add $x_star f_star$ at the other end. The same replacement on
$B$ bounds the weight by $X-1/2+2 eta <=8 eta$.

Since our upper bound on the earliest tip holds for every such
subfamily, fewer than $10^(26)$ tips have coordinate from $a$
greater than $1/2+6 eta$. Delete all these strands. Apply the
preceding construction to the remaining family, fixing $h,X,A,B$
from now on. Retain $r+1$ selected strands. Each runs from an
initial crossing $x f$ with both coordinates at most $32 eta$
to a tip in $B-h$ at distance in weight at most $7 eta$ from $h$.
Keep just one of these initial crossings $u v$, $u in A,v in B$,
as an extra edge, dropping its strand. On the other $r$ strands
retain their portions from $f$ to their tip and also record the
edge $x f$ for each. In the graph on $A,B$ retain these edges and
portions, $u v$ and $h z$. We may omit any unused edges. Apart from
$a$ the recorded portions with $x f$ are pairwise disjoint, avoid
$u,v$ except possibly $u=a$, and avoid $h$. In particular the
portions from $f$ itself are mutually disjoint. We shall test
$b,h$ paths, always appending $h z$.

= 19.2. Making the crossing edges horizontal

Call an edge between $A-h$ and $B-h$ a rung. First decrease weights
so that on each path the initial $40 eta$ and final $10 eta$ of
weight cost zero, shortening boundary edges fractionally as needed.
Thus the initial crossings and the tips are in strips of weight
zero. A path from $b$ to $h$ still weighs at most $U$.

Take a maximal chain of rungs in strictly increasing vertex order
on both paths, starting at $u v$. End the list with the formal pair
$h,h$. Between each two consecutive pairs there is a cell, consisting
of the two subpaths between them. A path starting at $b$ can take
the heavier of the two subpaths at every cell, switching if needed
at the bounding rungs. The sum of these heavier weights is at most
$U$. Reduce the two weights in each cell to their minimum by
shortening edges on the heavier side. The equal total on each
path now satisfies
$ R_0>=1-100eta-U=1/2-101eta. $
Define the height of a vertex as the new weight so far on its path
from the top ($a$ or $b$). In particular corresponding vertices of
the selected chain have the same height, called a boundary height.

Any rung with an endpoint strictly before $u$ or $v$ has both
heights at most $U-R_0$. Indeed, from $b$ we may reach a rung
entering $A$ before $u$ and follow $A$ to $h$, taking all $R_0$
in addition to its height on $B$. For a rung starting on $B$
before $v$ and landing on $A$ after $u$, go back on $A$ to $u$,
cross to $v$ and finish on $B$. Likewise an edge of $B$ from
before $v$ to after $v$ can be taken from $b$, followed by the
reverse segment to $v$, then $v u$ and all of $A$ from $u$ to $h$.
Here an edge of one path may be any added edge between its vertices.
Give zero weight on both paths to all heights below $U-R_0$.
The new total $R_1$ then satisfies $U-R_1<=204 eta$. All later
similar changes delete the same height intervals on both paths,
which preserves the equalities of heights already obtained.

For each rung whose two current heights are different, take the
closed interval between them. Every such interval contains a
boundary height. Otherwise its two endpoints would be strictly
inside the same cell on their respective paths, contrary to
maximality of the chain. We use the following observation twice.
For any finite family of closed intervals we can choose pairwise
disjoint ones of total length at least a third of the length of
their union. Greedily take a longest remaining interval and discard
all that meet it. The discarded ones lie in the interval of three
times its length with the same center.

For any disjoint selection of the rung intervals, a traversal goes
forward to the higher endpoint of a chosen rung (larger numerical
height), then crosses it and continues forward from the lower
endpoint. This adds their height difference to the baseline. To
combine moves, retain from the selection just one direction of
crossing, and then just odd or just even positions in increasing
order, keeping at least a quarter of its total length. Between two
retained moves switch back at a chain boundary in the intervening
unretained interval. Its height is strictly between the two used
intervals. The resulting walk is simple since all newly used parts
move beyond the previous interval on their respective paths.
One can start along $B$ or reach $A$ via $v u$. The preceding
truncation excluded interfering rungs before $u,v$, and a rung
starting on $A$ and returning to $B$ cannot return at $v$ itself,
since no other retained strand uses $v$. At the bottom, all rungs
avoid $h$. Thus the total union length of the intervals is at most
$12(U-R_1)$. Delete these height intervals on both paths. Now all
rungs join equal heights and
$ U-R_2<=13(U-R_1). $

= 19.3. Edges skipping several rungs

Consider a same-path edge of positive *span*, the difference of
heights of its endpoints. Suppose it skips at least five independent
rungs at heights strictly between zero and $R_2$, meaning that the
five endpoints on its own path lie strictly between the two vertices
in path order, and all endpoints on either path are distinct. Among
the five rungs choose two with height difference $d$ at most a
quarter of the span $l$. On the opposite path replace the part
between their other endpoints by the following route. Use the two
rungs and, on the path of the edge, go outward from each rung to
the nearer end *in order* of the skipped interval, joining those
ends by the edge. In other words, the first rung on that path is
joined to the first endpoint and the second to the second endpoint,
regardless of the order on the opposite path. This gains at least
$l-2d>= l/2$.

Disjoint closed height intervals of edges on the same path allow
these replacements simultaneously. Use $B$ as the path for the
replacements when the edges are on $A$. In the reverse case enter
$A$ by $v u$. No edge on $B$ of positive span can start before $v$
by the earlier truncation, and none at $v$ can skip any rung,
since the only retained edges there other than $u v$ are path edges.
The edges also avoid $h$ since none of the strands uses it.
For each of the two choices of path, the union length of the
qualifying spans is therefore at most $6(U-R_2)$ by the interval
observation. Delete both unions, on both paths. The final common
height $R$ of $h$ satisfies
#number(46, $U-R<=13^2 dot 204 eta.$)
Every rung is still horizontal. No edge of positive span on either
path skips five independent rungs whose final heights are strictly
between zero and $R$. Indeed any such edge with those rungs qualified
before the last deletion.

= 19.4. Crossing a band of heights

List the distinct heights of rungs, with the endpoints included,
as
$ 0=h_0<h_1<dots<h_m=R. $
An interior level is heavy if it offers five independent rungs.
Count $0,m$ as heavy indices as well. Every other level has at
most 16 rungs. Indeed a maximal matching has at most four edges,
hence its endpoints cover every rung there and have degree at
most two in the rung graph. These degree bounds hold away from
the ends because the portions of strands are disjoint. Every edge
on the two paths or joining them changes index by at most five in
the following sense. From
a vertex below $h_j$ an edge going to height at least $h_j$ must
start at height at least $h_(max(0,j-5))$ and end at height
at most $h_(min(m,j+5))$. An edge cannot jump from strictly
below to strictly above a heavy height. Both facts follow from
the last exclusion of five skipped rungs. In particular every
strand portion from $f$ to its tip visits all heavy heights.

Take consecutive heavy indices $L<H$ and any index
$L<= j<H$, with the sole exclusion $1<= j<=5$ if $L=0$.
Define
$ d=min(H,j+40), quad t=max(L,j-5), quad g_j=1/4 (h_d-h_j)-(h_j-h_t). $
We construct a change of route, gaining at least $g_j$ relative to
the baseline between its entry and exit. It uses only heights from
$h_(max(0,j-5))$ through $h_(min(m,j+45))$. Entry and exit can
be on different paths. We will separate changes of route to permit
a switch at any intervening level.

Discard strands using a rung strictly between levels $j$ and $d$,
also at $j$ if $j>L$. There are at most $40 dot 16$ such strands.
Each other strand, from $f$ to its tip, reaches height at least
$h_d$ for the first time at some vertex of one of $A,B$. Retain
at least half the strands by prescribing this path, called $E$.
The other path is $D$. All those first arrivals have heights in
$[h_d,h_(min(m,d+5))]$. A landing beyond a heavy level could
only happen if the strand had already reached that level. All
arrivals are distinct and avoid $h$.

Suppose first $j>0$. Choose the last vertex $w$ along $E$ at
level $j$ incident to a rung, and fix such a rung from $w$ to
$D$. For each retained strand there is a piece in $E$ starting
at some vertex $s$ at or before $w$, of height at least $h_t$,
ending at its first arrival, with all vertices after $s$ strictly
after $w$ on $E$. These pieces may use added edges of $E$.

To check this when $j>L$, take the last point of the strand at
height strictly below $h_j$ before the arrival. Its next point
is at least at level $j$, so it too is on $E$, since all subsequent
steps through the arrival stay on one path. No intervening rung
is available by the discards and a rung cannot enter the landing
height from a lower one. Its height is at least $h_t$, by the
bounds on jumps and at $L$. One can move the start forward to
the last vertex at or before $w$.

When $j=L>0$, take the maximal final piece through the arrival
on $E$ strictly after $w$ in order. The preceding point exists
since the strand starts at height zero. It cannot be on $D$.
A rung into the piece would land at height $h_j$ after the last
rung endpoint there, or at an excluded interior level, or at
height at least $h_d$ already reached before the arrival.
Thus the preceding point is on $E$ at or before $w$. If its
height were strictly below $h_j$, that edge would skip all five
independent rungs at level $j$, even when its landing has height
exactly $h_j$. This proves the assertion. Omit the at most one
piece starting at $w$.

Use five of the remaining disjoint pieces. Turn their initial
vertices $s$ into a common terminal $p$ and their final vertices
into a common terminal $q$. Include the segment of $E$ from $w$
up to the first vertex of height at least $h_d$, with this last
vertex also represented by $q$. More precisely the artificial
graph keeps the vertices from $w$ up to but excluding this last
vertex, and replaces the ends of each selected piece as indicated.
All internal vertices of each piece are kept by the strict order
at $w$ and the first-arrival condition. Use separate edges at
the terminals where necessary. The path from $w$ to $q$ has
weight at least $h_d-h_j$. Apply the open bound of (45) to it
with free end $w$ and five disjoint $p,q$ paths. This gives a
path from $w$ to $p$ retaining weight at least $(h_d-h_j)/4$.

Restore the start $s$ of its terminal edge. If $q$ is visited,
expand the two edges there by joining their actual ends along
$E$ at heights at least $h_d$. This uses no other vertex of the
path, works also when the ends agree, and does not decrease the
retained weight. No restored part goes beyond the last landing
or the specified height range. We can therefore start on $E$,
go forward up to $s$, use the lifted path from there to $w$,
cross at $w$ and continue forward on $D$. The cost of the
bypassed segment from $s$ to $w$ is at most $h_j-h_t$. This
gives the claimed gain. The use of a nonzero upper level in
this case is harmless for entry along $A$ via $v u$, since either
$L>0$ or $j>5$, giving $h_t>0$.

= 19.5. The first band

For $j=L=0$ trace each retained strand backward from its first
arrival in $E$ to the last rung crossing into $E$, counting the
initial step $x f$ if needed. The portion from $f$ runs from $B$
at height zero. Thus this crossing exists in either orientation.
It is at height zero by the discards. We have many disjoint
pieces from its endpoint on $E$ to the first arrival, all on
$E$, starting at height zero. If $E=B$ the associated vertices
on $A$ may coincide at $a$. If $E=A$ the associated vertices
on $B$ are distinct since the strand portions are disjoint.

Make the same graph with terminals $p,q$, now with one edge
from $p$ to the actual start of each of five pieces, representing
its selected rung, and with the arrivals represented by $q$.
Include all of $E$ from its top up to the first vertex of
height at least $h_d$, again represented by $q$. The five paths
from $p$ to $q$ are internally disjoint. If $E=B$, apply (45)
to the path from $b$ to $q$. From $b$ we thereby reach one
starting vertex in $B$ with weight at least $h_d/4$, lifting
any visit to $q$ as before. Use its rung to $A$ and continue
to $h$ at additional weight $R$.

If $E=A$, apply the two-terminal cycle bound to the path from
$p$ by one selected edge and then forward on $A$ to $q$.
It has weight at least $h_d$. We get a cycle through $p,q$
retaining at least $h_d/4$. On removing $p$ and expanding $q$,
its two distinct terminal edges at $p$ correspond to rungs with
distinct endpoints at height zero on $B$. Replace the intervening
part of $B$ by the lifted route. In both cases the gain is at
least $g_0=h_d/4$. The change starts at $b$ and returns to a
specified path at height zero, before the final forward movement
on that path. Throughout the change the height is at most
$h_(min(m,d+5))$.

= 19.6. Summing the gains

Use only positive gains. Changes whose starting indices differ
by at least 53 have strictly separated height ranges, with an
intervening interior level available for switching. Therefore
all changes for indices in one residue class modulo 53 can be
realized in a single simple $b,h$ path. Between changes walk
forward on the specified paths, crossing at an intervening rung
if the two choices differ. The switches have no height cost.
The lifted segments at the landings do not interfere because
of the strict separation. When needed enter $A$ at $u$ via
$v u$ at the start. At the end follow the current path to $h$.
Thus the sum of positive gains in each residue is at most $U-R$.

Weight the term for $j=L$ in each band by 41 and each other
term by one. Consider any elementary difference $h_(i+1)-h_i$
in that band. Its coefficient in the positive parts
$(h_d-h_j)/4$ of this formula, before throwing out any indices
with $g_j<=0$, is at least $35/4$. Indeed if $i-L<40$ use the
41 copies at $L$. Otherwise the 40 starts ending at $i$ lose
at most five through the exclusion in the first band. Its
coefficient in the costs $h_j-h_t$ is at most five, since
there is no cost at $L$. Summing and bounding from above by
the positive gains gives
$ 3R<=41 dot 53 (U-R). $
This contradicts (46), since $eta =10^(-12)$. It proves (44).
#qed

#pagebreak()
= 20. A cycle with nearly antipodal terminal pairs

Here is a consequence of the strictness in (44). We use it locally
so that it can be applied inside the cells of Theorem 13. All the constants
in this section are absolute. Let
$ epsilon=10^(-16), quad q=10^30, quad Q=10^40. $

#claim[
#mark[Lemma 19.] In a finite graph $D$ let $R$ be a cycle of length
$l>=10^(50)$. Adjoin distinct terminals
$x_i,y_i$ for $1<= i<= Q$ with edges to $D$. A route between
terminals has interior in $D$. A root of a terminal is any first
vertex of $R$ reachable from that terminal with all vertices after
the start in $D$. Equivalently take the last vertex of a path
from that terminal to $R$ with all its internal vertices in $D-R$.
Assume roots exist. Take opposite points $U,V$ of $R$ at distance
$l/2$, allowing edge interiors. Suppose that

- all roots of $x_i$ have cycle distance at most $epsilon l$ from
  $U$, and all roots of $y_i$ have cycle distance at most
  $epsilon l$ from $V$,
- every route between $x_i$ and $y_i$ has length at most
  $l/2+ epsilon l$ for each $i$.

Let $W,Z$ be the sets of cycle vertices at distance at most $l/10$
from $U,V$ respectively. Then there cannot be vertex-disjoint paths
from the $Q$ terminals $x_i$ to
#number(47, $M=V(R) without (W union Z)$)
with all vertices after their starts in $D$.
]

This assertion concerns
the two specified families of terminal pairs. No upper bound between
$x_i$ and $y_j$ with $i != j$ is used.

#mark[Proof.] Call the two arcs from $U$ to $V$ the left and right arcs.
Order each of $W,Z$ from left to right. Thus walking from the left
arc onto the right one through $U$ or through $V$ is increasing.
A chord here is any path in $D$ between distinct vertices of $R$
with interior off $R$. A jump is a chord with one end in each of
$W,Z$. We record two restrictions.

+ The interior of a jump meets no terminal path up to its first
   root. For otherwise, by following the terminal path to its
   first meeting with the jump and then the jump toward the
   opposite window, we obtain a root in the wrong window.
   For the same reason any paths from $x_i$ and $y_j$ to their first
   roots are disjoint.
+ Relative to *any* roots $a,b$ of $x_i,y_i$, the endpoints
   of a jump cannot lie strictly on opposite sides, one strictly
   left of its respective root and one strictly right. Indeed one
   could follow one arc from $a$ almost to $b$, take the jump and
   follow the other arc toward $b$. More explicitly, if the jump
   joins $u>a$ in $W$ to $v<b$ in $Z$, go from $a$ to $v$ on the
   left, then to $u$ and on the right to $b$. The first restriction
   allows the terminal paths to be added. The two cycle portions
   would give length at least $2(l/2-l/10- epsilon l)>l/2+ epsilon l$.
   This also proves the other orientation upon reflection.

Suppose the disjoint paths to $M$ exist and stop each at its first
vertex $v_i$ of $R$ outside $W$. This point exists since the
original target is in $M$, and before it we have met $W$.

= 20.1. Excluding a family of arrivals before the opposite roots

Consider the ordering of the complementary path $R-W$ from the
right end of $W$ around to the left. There cannot be $q$ indices
such that all their $v_i$ come strictly before a chosen root of
*each* of their corresponding $y_i$. There is a symmetric
exclusion with the order reversed.

Indeed, keep the path $R[W]$ between the extreme vertices of $W$
and add a new vertex $a$ joined to its right end by a new edge.
Together these give a path $P$ from $a$ to the left end $b$
of $W$. Give weight one to each original edge of $P$, zero to
the added edge. Keep the $q$ stopped paths, replacing their final
vertices $v_i$ by $a$ and their initial terminals $x_i$ by a common
new terminal $z$. These are internally disjoint $z,a$ paths.
By (44) there is a path from $b$ to $z$ retaining weight more than
$ (1/2+10^(-12))(l/5-2)>l/10+3epsilon l. $
Lift its last edge to its terminal $x_i$. If it visits $a$, expand
that visit along $R-W$, between the actual endpoints of its two
edges there. The added edge at $a$ represents the next edge of
$R$ after the right end of $W$. The expansion uses only vertices
before the chosen opposite roots, outside $W$. Thus we can continue
from $b$ in the other direction round $R$ to the chosen root of
$y_i$, gaining length at least $l/2-l/10- epsilon l$.

The opposite terminal path to that root is disjoint from this
construction. In fact it misses the initial terminal legs to $W$
by restriction 1. If it met a later piece of a stopped path off
$R$, that piece has an end in $W$, giving a root of $y_i$ there.
This proves disjointness. The route just obtained is therefore too
long, establishing the exclusion.

In particular fewer than $2q$ indices have $v_i$ outside $Z$.
For every remaining index the last piece from $W$ to $v_i$ is a
jump, say from $u_i$ to $v_i$. On the ordered set $Z$ take the
smallest closed interval containing $v_i$ and *all* roots
of $y_i$. Across any cut between consecutive vertices fewer than
$q$ of the intervals can have $v_i$ on the left and a possible root
on the right, and likewise with the sides reversed. This follows
from the exclusion, using the appropriate orientation. At a vertex
at most $4q$ intervals can therefore overlap, since at most one
singleton can be there by disjointness of the original paths.
Color the intervals greedily by increasing first vertex, using at
most $4q$ colors with intersecting intervals assigned different
colors. We obtain a sublist of more than $10^8$ indices for which
the intervals are pairwise disjoint. Renumber by increasing order
of the intervals.

There is a further sublist of at least $100$ indices for which the
sets consisting of $u_i$ and all roots of $x_i$ are also strictly
ordered from left to right. To see this, write $a_i$ for any root
of $x_i$. By restriction 2,
$ u_i<=a_j, quad a_i<=u_j quad (i<j). $
Thus $u_i<= a_(i+1)<= u_(i+2)$ with $u_i != u_(i+2)$. Taking
every sixth index suffices, since for $j=i+6$ both $u_i,a_i$
are at most $u_(i+2)$, while both $u_j,a_j$ are at least
$u_(i+4)>u_(i+2)$. Drop the two extreme indices of the original
list as well so that every retained $u_i,v_i$ is within
$epsilon l$ of the corresponding center, being between roots
there. Renumber once again, retaining $100$ indices.

= 20.2. A separator using two ordered pairs

We define a barrier on the right using index $j=80$, then a reflected
one on the left using $j=20$. In the right construction let $a,b$
be the rightmost possible roots of $x_j,y_j$. Among jumps with
both coordinates strictly to the right of $a,b$ respectively,
let $u$ be the least possible coordinate in $W$ and $v$ the least
possible coordinate in $Z$. They need not belong to the same jump.
They exist by the jump of index $j+1$.

Both $u,v$ are within $epsilon l$ of their respective centers,
as are the opposite ends of any jumps realizing these minima. Indeed
$u<= u_(j+1)$ and $v<= v_(j+1)$. Every jump realizing $u$ has its
opposite coordinate at most any root of $y_(j+2)$ by restriction 2
at $j+2$, since $u$ is strictly left of all roots of $x_(j+2)$.
The other assertion is symmetric. Mark $a,b,u,v$. Reflect the
construction for index 20 using indices $19,18$, and mark its four
vertices as well.

Among the original paths for indices strictly between $20$ and
$80$, at least $51$ avoid the eight marked vertices by
disjointness. For any such path its first root lies strictly
between the two marked $x$ roots. Follow it from there until its first vertex on
$R$ outside the two open intervals between the outer marked
vertices in the two windows. Here the outer vertices are the
chosen jump minima on the right and the reflected maxima on the
left. This exit exists since the path reaches $M$. By reflection
suppose the exit vertex $p$ lies on the right-hand arc from $u$
to $v$ avoiding both endpoints.

Look back along this path up to the last preceding vertex $w$
on $R$ strictly to the left of its respective marked root $a$ or
$b$ in the right construction. Such a vertex exists by the starting
position. The segment $J$ from $w$ to $p$ has all its internal
visits to $R$ in
$ (a,u) union (b,v). $
Both $w$ and those visits are within $epsilon l$ of the appropriate
centers. Suppose $w in W$, the other case being symmetric by
interchanging windows and the two terminals.

All the intermediate visits are in $W$, and $p$ is outside $Z$.
Otherwise on first entering $Z$ we have a jump to the right of $b$.
Its other end is either left of $a$, violating restriction 2, or
in $(a,u)$, violating minimality of $u$. Also $J$ misses the
terminal legs from $x_j,y_j$ to $a,b$. Indeed from the first
intersection along such a leg one could reach the next visit of
$J$ to $R$ toward $p$.
That vertex is strictly right of $a$ in $W$ or outside both
windows, impossible by choice of $a$ and localization. For $y_j$
it is outside $Z$.

Choose a jump $E$ realizing $u$, with opposite end $v'$ strictly
to the right of $b$. It misses $J$. In fact from the first meeting
with $E$ along $J$ we could go to $v'$, obtaining a jump from $w$
or a point of $(a,u)$, impossible by the same reasoning. The
endpoints of $E$ themselves are absent from $J$.

Choose two such segments $J_1,J_2$ with the same exit direction
and same choice of window for $w$, possible since there are four
combinations. Use the orientation just analyzed. They are disjoint
and avoid the same terminal legs and the same $E$.

#let poleSplice() = block(width: 100%, height: 54mm, above: 4pt, below: 0pt)[
  #let point(x,y) = (x*1mm,y*1mm)
  #let seg(x,y,u,v,c: teal,w: 1.55pt) = place(top+left,line(
    start: point(x,y), end: point(u,v), stroke:w+c))
  #let node(x,y,d,e,t) = {
    place(top+left, dx:x*1mm-2pt, dy:y*1mm-2pt, circle(radius:2pt,fill:ink))
    place(top+left, dx:d*1mm, dy:e*1mm, text(size:10pt,t))
  }
  #for (x,y,u,v) in ((44,19,64,19),(91,19,143,19),(64,46,108,46)) {
    seg(x,y,u,v,c:dim,w:.9pt)
  }
  #for (x,y,u,v) in ((44,19,17,19),(17,19,17,46),(17,46,64,46),
      (64,19,91,19),(108,46,143,46),(143,46,143,19),(64,19,64,28),(64,37,64,46)) {
    seg(x,y,u,v)
  }
  #for (x,y,u,v) in ((91,19,108,46),(44,19,53,5),(53,5,132,5),(132,5,143,19)) {
    seg(x,y,u,v,c:rust)
  }
  #node(44,19,42.3,20.8,[$w$])
  #node(64,19,62.9,13.5,[$a$])
  #node(91,19,90,13.5,[$u$])
  #node(143,19,145,18,[$p$])
  #node(64,46,62.7,47.6,[$b$])
  #node(91,46,90,47.6,[$v$])
  #node(108,46,107,47.6,[$v'$])
  #node(64,28,66.2,26.5,[$x_j$])
  #node(64,37,66.2,35.5,[$y_j$])
  #place(top+left,dx:90mm,dy:6.7mm,text(size:10pt,fill:rust)[$J$])
  #place(top+left,dx:102mm,dy:29.3mm,text(size:10pt,fill:rust)[$E$])
  #place(top+left,dx:22mm,dy:30mm,text(size:10pt,fill:teal)[$>=l/2-2epsilon l$])
  #place(top+left,dx:109mm,dy:30mm,text(size:10pt,fill:teal)[$>=l/10-epsilon l$])
]
#pagebreak()
#poleSplice()
#label[*Figure 7.* The pairing $a$ to $u$ and $w$ to $p$ when one segment
$J$ misses $[a,u]$. The jump $E$ and the right arc from $v'$ to $p$
join the two paths. The left arc from $w$ to $b$ completes the route.
The same joining step works if the pairing is reversed.]

We claim that using these segments and the interval $[a,u]$ we
can link $a$ and one of the $w_i$ disjointly to $u$ and one of
the $p_i$, with the pairing unrestricted. The only used vertices of $R$
outside $[a,u]$ will be the two indicated ends. If one segment
does not meet $(a,u)$, use it and the entire interval. Otherwise
look at the first and last vertex of $(a,u)$ in interval order
visited by either segment. If both lie on the same segment,
use its section between them, with the remaining outer parts
of $[a,u]$, to connect $a$ to $u$. Use the other segment intact.
If they lie on different segments, run from $a$ to the first visit,
then along its segment toward its $p_i$. Run from $u$ to the
last visit, then along its segment toward its $w_i$. These paths
are disjoint by extremality of the two visits and disjointness of
the segments. This proves the claim.

Join $u$ to the selected $p_i$ by taking $E$ to $v'$ and going
back on the right arc to that $p_i$. This portion of the right
arc has length at least $l/10- epsilon l$, since $p_i$ is outside
$Z$. Either pairing now gives a simple path from $a$ to the selected
$w_h$, possibly with $h != i$. Follow the left arc from $w_h$ to $b$ for at least
$l/2-2 epsilon l$ more, and include the two terminal legs.
This gives a route from $x_j$ to $y_j$ longer than
$l/2+ epsilon l$, the required contradiction. #qed

#pagebreak()
= 21. A strict one-third bound for the exterior

#claim[
#mark[Theorem 20.] In a finite simple $kappa$-connected graph, let $X$
be a longest cycle of length $c$, and $P$ any path of order $p$
in $G-V(X)$. Then
#number(48, $c>=(1/3+10^(-72))kappa p quad (kappa>=10^640).$)
The path order may be arbitrarily large relative to connectivity.
]

#mark[Proof.] We use
$ r=10^160, quad L=10^320, quad S=10^480, quad xi=10^(-100), quad alpha=10^(-70). $
For $p<S$ this follows from Lemma 9. Otherwise let $H$ be the exterior
component containing $P$. Use Lemmas 11–12,
with the present $r,L$. In particular every cell $I$ of order $h$
on $P$ has $h>= L$, a set $U_I$ containing exactly its own positions
of $P$, and a set $T_I$ of size at most $2r$ covering every edge
of $H$ leaving $U_I$. The $U_I$ form a partition. After trimming
$L$ positions on either end, every strict internal position of a
cell has ordered capacity at least $r$ relative to $H,P$.

Call vertices of $X$ with neighbors in $H$ contacts. Any simple
route through $H$ joining two distinct contacts gives a lower
bound on both gaps between them along $X$. In particular each
gap has length at least two.

= 21.1. Fans and local labels

In every cell take fans of size $N= kappa -3S$ from each position
specified below to distinct contacts, disjoint except at their
source, stopping at $X$. Different fans need not be disjoint.

In a small cell $h<= S$ take all positions outside $T_I$.
Require all fan interiors in $U_I$ off $P$ and optimize the sum
of squares of the contact counts, just as for (20). Deleting
$T_I$ and the other positions of the cell leaves enough connectivity
for the fans. Give each contact used in this cell weight equal
to its incidence count $f$. It can reach either end of $P[I]$
by a route of length at least $f$ in $U_I$ apart from its start.
Any two distinct such contacts of weights $f,f'$ have gap length
at least $1+(f+f')/2$ by (20).

In a large cell $h>S$, let $F$ be the subpath remaining after
trimming the two strips of $L$ positions, and put $m=h-2L$. Take
fans at every position of $F$ outside $T_I$, with interiors in
$U_I$ avoiding the two strips. Delete $T_I$ and the strips to see
existence. By Lemma 11, in a 2-connected block $B$ of $H$ containing
$F$ there is a cycle $R$ retaining at least
#number(49, $(2(r-1))/(3r-1) (m-1)>=(2/3-xi)h$)
edges of $F$. In particular its length $l$ and its number of
vertices on $F$ are both at least $(2/3- xi )h$. The cycle and the
block need not lie in $U_I$.

For a contact used in this large cell record all its *entries*
into $B$, namely the first vertices of $B$ on its chosen fan paths
read toward $F$. Each path stays inside $B$ after its entry, since
a component of $H-B$ has at most one neighbor in $B$. Contacts
having just one entry $a$ are grouped into a local label at $a$,
one label for the entire class of such contacts. Every contact
having at least two entries is its own local label. Add a terminal
for each label, adjacent to all its entries. These auxiliary vertices
are always used as ends, never internally in a route.

A label is incident to a fan source if that fan uses a member of
the label. Count each such incidence once. For each fan this
gives paths from its source to the incident labels, disjoint except
at their source, in the subgraph $D$ of $B$ induced by the vertices
of $U_I$ outside the strips, with the terminal edges added. Here
$D$ itself excludes the auxiliary terminals. Indeed
keep one original fan path per label up to its last vertex in $B$
toward the contact, and use the corresponding terminal edge.
If a label has $b$ members, its incidence count $f$ is at least
the original contribution of its members minus $b-1$. A repeated
use can occur only in the fan starting at the sole entry itself.

With any member of a label, any of its terminal edges can be
realized by an actual path to that entry of length at least one
inside $U_I$ after leaving $X$, avoiding the strips and meeting
$B$ only at that entry. For distinct labels a path between their
terminals with interior in the whole $B$ therefore gives a lower
bound on any gap between their members. If the chosen entries
are different, the two actual initial paths are disjoint by the
component property of $H-B$. With the same entry the auxiliary
path has length two and the assertion is immediate. In particular
two distinct labels have gap length at least $l/2$, since we can
choose different entries, join them disjointly to $R$ in $B$
and take the longer arc. This use of $B$ for a single-cell
comparison must be distinguished from the use of $D$ for paths
to the ends of the cell.

= 21.2. Reaching the ends by the open lemma

For a label let $d_+$ be the maximum number of edges of $F$
retained on a path from its terminal to the right end of $F$ with
remaining vertices in $D$. Define $d_-$ symmetrically. For a
source in $F$ write $A_+,A_-$ for the numbers of positions from
there to the respective ends of $F$, including the source. Discard
an incidence if
#number(50, $d_+<2A_+/5 quad "or" quad d_-<2A_-/5.$)
We bound the number of discarded incidences over all labels in $I$.

For the right end put $s=10^(-120)h$. Charge the fewer than $10s$
positions with $A_+<10s$ at the full $N$ per position. For a fixed
integer $10<= j<=10^(120)$ consider sources with
$j s<= A_+<(j+1)s$ and all labels with $d_+<2(j+1)s/5$. If such
sources exist, take the prefix of $F$ through the position at
depth $ceil(j s)$ from the right, using the same inclusive
convention. There are fewer than $q=10^(30)$ vertex-disjoint paths
in $D$ between this prefix and the set of entries of these labels.
Indeed otherwise contract the prefix to a vertex $a$ and add a
fresh vertex $z$ with edges to the indicated entries. Stopping
the paths at first arrival in the prefix provides $q$ internally
disjoint $a,z$ paths, allowing length one. Use the right end of
$F$ as the free end of the remaining path in (44), with unit
weights on its edges. This gives a path to $z$ retaining more than
$ (j s-1)/2>2(j+1)s/5 $
edges of that path. Expand any visit to $a$ along the prefix
and replace $z$ by a label corresponding to its used edge. This
contradicts the choice of labels. Edges whose two original ends
contract to the same vertex may be omitted, and distinct edges
to $z$ are kept even if parallel after contraction.

By Menger a set of fewer than $q$ vertices in $D$ meets all paths
in question, including any paths of length zero. Each fan at a
source in this depth range outside the set has fewer than $q$
incidences of the indicated kind, by its disjoint paths to entries.
We can charge the other sources at the full $N$ each. Over all
ranges and both sides the total discarded is at most
#number(51, $2(10 s N+q h+10^120 q N)<10^(-110)kappa h.$)
For each label write $f'$ for the larger of one and its remaining
incidence count. From any member of the label we can now reach
either end of $P[I]$ inside $U_I$ by a path of length at least
$2f'/5$. For example, if we have retained any incidences,
the maximum $A_+$ among them is at least their number, so the
path realizing $d_+$ suffices after restoring its initial terminal
edge and appending the right strip. If none were retained, any
original path to $F$ stopped at its first visit there, extended
to the end, suffices. This last argument works for every member.

= 21.3. Boundary gaps

Call a contact active if any original fan uses it. Its incident
cells are the ones in which it is used. Group contacts in active
cyclic order as follows. In a large cell, for a label of $b$ members
use the following rules.

- If any of the members has another incident cell, give one such
  member weight $f'$ here, and give all other members weight one
  here. Keep these contacts separate.
- Otherwise group each maximal consecutive run of this label.
  Give one of these groups weight $f'$ and the others weight one.
  Keep the $b-g$ internal gaps separately, where $g$ is the
  number of its groups.

A singleton label presents no ambiguity. These groupings are
compatible since every nonsingleton group belongs to just one
cell. Every group can use either extreme contact to realize its
assigned weights and side paths. Let $D_0$ count the internal
gaps kept separately. Every other gap between successive active
contacts is a boundary gap between groups. There are at least
four groups. For a small cell one fan suffices. In a large cell,
if at most three labels were present, take a source other than
the at most three sole entries. Its fan uses at most one contact
per label, impossible.

Write $w_z(I)$ for the weight of group $z$ in $I$, zero for
nonincidence, and $W_z= sum_I w_z(I)$. Each weight in a cell
lies between zero and its order $h$. The sum over labels of $f$
plus the extras $b-1$ paid by unit weights and internal gaps covers
the original incidences. Thus, by (51) and the losses of at most
$2r$ positions in each small cell and $2r+2L$ in each large one,
#number(52, $M_0=D_0+sum_z W_z>=(1-xi)kappa p.$)

Consider a boundary gap of length $g$ between $z,z'$. When
$I<J$ are incident to $z,z'$ respectively, the side paths with
the intervening part of $P$ give
#number(53, $g>=2/5 (w_z(I)+w_(z')(J))+sum_(I<K<J)|P[K]|.$)
The same applies with $z,z'$ exchanged. In every case except
when both groups are supported on just the same cell, we have
$ g>=9/50 (W_z+W_(z')). $
Here are the interval comparisons to verify the constant. Regard
each support as the closed interval from its first to its last
cell, allowing missing weights inside. For disjoint intervals
or two nontrivial ones meeting in one cell, cross from the outer
ends. Each intermediate cell pays both weights there at rate $2/5$.
For two nontrivial intervals overlapping in at least two cells,
cross from each first end to the other last end and add. Every
cell strictly internal to either interval is internal to at least
one crossing. This gives $2g>=(2/5)(W_z+W_(z'))$. For a single
cell strictly inside the other interval, use the two crossings
to the extremes from that cell. The two departures from the single
cell together can use at least its order, by going from a first
encounter with $P[I]$ to either end. Hence this gives the same
bound on $2g$.

It remains to check a singleton interval $I$ at an endpoint of
a nontrivial one. Suppose $z$ is the singleton and $w_(z')(I)=w$.
Then $g>=(2/5)(W_z+W_(z')-w)$ by the outside crossing and
$g>=(1/3- xi )w$ by the single-cell estimate, except possibly
when both use the same label in a large cell. These two estimates
suffice since $5/2+1/(1/3- xi )<50/9$. In the exception $W_z=1$
and the side departure in $I$ has length at least $2w/5$ even
for $z$, by the common label. The crossing gives $g>=2W_(z')/5$,
also sufficient.

With both groups supported only on $I$ the small-cell estimate
is stronger. In a large cell the same label on successive groups
means both weights are one by the grouping rules. For distinct
labels we have $g>= l/2$. It follows in every case that
#number(54, $2g>=(1/3-xi)(W_z+W_(z')).$)
Call a boundary gap tight if
#number(55, $2g<(1/3+alpha)(W_z+W_(z')).$)
A tight gap can occur only between two groups supported solely
on one large cell $I$ and using distinct labels there. Its groups
satisfy
#number(56, $W_z, W_(z')&>=(1-10alpha)h, \ (2/3-xi)h<=l&<=(2/3+2alpha)h, quad g<=l/2+5alpha l.$)
These follow from (49), $2g>= l$, and the upper bound $h$
on each weight. Each of these labels has only one group of
such weight in this cell.

= 21.4. Three consecutive tight gaps

Call a tight gap internal to the tight gaps if the preceding and
following boundary gaps are both tight. All three then belong
to the same large cell $I$. We show that in any large cell the
number of such internal tight gaps is at most $10^(60)$.

Consider three consecutive groups across two tight gaps. Their
labels are distinct, by their weights and the number of groups.
Their three auxiliary terminals have disjoint paths to $R$ in
$B$ with the terminal edges added. Indeed each label occurs in
at least $(1-10 alpha )h$ fans by (56), so among the positions
of $F$ on $R$ there are more than three common sources by (49).
If a set of fewer than three vertices blocked all the paths,
take one of these sources outside the set. Its three disjoint
fan paths except at the source could not all be blocked. Menger
gives the desired linkage, which we stop on first reaching $R$.
Its interiors lie in $B$, since all three terminals are used.

Call the first hits on $R$ roots as in (47), now with $B$ as
the graph in that lemma. The roots of each adjacent pair in
the linkage are within $5 alpha l$ of being antipodal, since
the longer arc would otherwise violate (56). Furthermore
*every* possible root of the middle terminal is within
$10 alpha l$ of its linked root. To see this, a path to a new
root cannot meet either of the two outer legs. If it did, stop
at the first meeting with either and continue to that leg's
root. The other leg is still disjoint. The two outer roots are
within $10 alpha l$ of each other, so the longer arc gives a
route violating the bound on the corresponding tight gap.
With no such meeting, the new root must be within $5 alpha l$
of the antipode of either outer root, proving the assertion.

For an internal tight gap, both endpoints have this localization
by their respective triples. There is therefore a point of $R$
within $10 alpha l$ of all roots of the first terminal, whose
antipode is within $30 alpha l$ of all roots of the second. For
the latter use the second terminal's leg from the first triple
and the localization from the second triple. If there were more
than $10^(60)$ such gaps here we could take at least a third
of them with pairwise disjoint group ends, by greedy selection.
Since a label has only one heavy group, these give distinct
terminals throughout. Partition $R$ into $10^(17)$ arcs of equal
length with consistent endpoint assignment. In one arc the points
just chosen occur for at least $Q=10^(40)$ of the selected gaps.
Use its midpoint as $U$ and the opposite point as $V$. Each
of those $Q$ pairs satisfies the two hypotheses preceding (47)
with $epsilon =10^(-16)$.

There are disjoint paths from their first terminals to $M$ of
(47) inside $B$ after leaving the terminals. In fact at least
$ (2/3-xi)h-2l/5-2-10alpha h Q>h/4 $
positions on $F$ belong to $M$ and are fan sources for all $Q$
labels. This uses (49), (56) and the size of the two excluded
windows on $R$. Any separator of size less than $Q$ misses one
such source and cannot meet its $Q$ fan paths. Apply Menger with
only these $Q$ terminals added to $B$. This contradicts (47),
proving the asserted count.

= 21.5. Summation

Write $S_1,S_0$ for the sums of $W_z+W_(z')$ over tight and
remaining boundary gaps respectively. Internal tight gaps contribute
at most $2 dot 10^(60)p$ by the count just proved. Each other tight
gap has an adjacent nontight gap carrying at least one of its
weights, so can charge it at most three times that adjacent sum,
by (56). At most two charges go to any such gap. Hence
$ S_1<=6S_0+2 dot 10^60 p, quad S_1+S_0=2(M_0-D_0). $
Adding the gaps by (54) and (55) now yields
$ c &>=2D_0+(1/3-xi)(M_0-D_0)+(alpha+xi)S_0/2 \ &>=(1/3-xi+alpha/7)M_0-alpha 10^60 p \ &>=(1/3+10^(-72))kappa p, $
where the last step uses (52) and $kappa >=10^(640)$. This
proves (48). #qed

#pagebreak()
= 22. Two prescribed pairs of endpoints

#claim[
#mark[Theorem 21.] In a finite simple $k$-vertex-connected graph let
$X,Y$ be any two paths, each longest among paths between its own
two distinct endpoints. The endpoint pairs may overlap. Then
#number(57, $k<(2-10^(-100))|V(X) inter V(Y)| quad (k>=10^1600).$)
]

Every longest cycle can be opened by deleting an edge to obtain
such a path. A longer path between those adjacent vertices would
close to a longer cycle. Thus (57) applies to all three pair
types of Theorem 2. For prescribed ends AFTD #refnum(7) announces
$k<=400t$ for all $k>=2$. Its statement suggested the wider
scope of this last theorem. We do not use its result.

= 22.1. The cost of a fixed pair of ends

Write $v_X,v_Y$ for the orders of the two paths. A longest path
$X$ between fixed ends has $v_X>= k+1$ vertices.
If it does not span, any exterior component has neighbors on
$X$ without two consecutive neighbors, by the replacement
through that component. There is therefore a nonneighbor on
$X$, so the neighborhood on $X$ is a cut and has size at least
$k$. This proves the claim, and the spanning case follows from
the graph order.

Take $p$ to be the maximum order of a path in the exterior of
$X$, assumed nonempty. When counting gaps between contacts, allow a
closing gap by adjoining a formal edge of length $p+1$ between the
ends of $X$. Every replacement through the exterior has length at
most $p+1$, so this gap too satisfies every required lower bound.
On the other gaps replacement preserves the prescribed ends. Hence
Lemma 9 and (48), applied with a longest exterior path, give
#number(58, $v_X+p>=max{(p+1)(k-p+1), (1/3+10^(-72)) k p}$)
under the present threshold on $k$. For Lemma 9 one uses the cyclic
summation, where even a single used contact has total budget at
least $p+1$. For (48) the proof uses $X$ only for the fan target
of order at least $k+1$, the cyclic order and the lower bounds
by the lengths of the routes. The small $p$ case uses the first
term of (58).

The two-connector exchange and Lemma 14 hold for the prescribed
pairs. The former exchanges intervals of two paths keeping both
pairs of ends. In Lemma 14 use a separate temporary closing edge on
each path. Each belongs to its own outer matching and is removed
from that replacement, preserving exactly the prescribed ends.
Inner portions avoid the opposite object and in particular
every common endpoint. This treatment also covers coincidence
of one or both specified ends. The packing argument uses
$s+1>=2$ slots per side for $s>=1$. With $s=0$ the two
disjoint connectors already contradict the exchange.

Suppose (57) fails and put $s=|V(X) inter V(Y)|$. Neither object
spans, by their orders. First take $v_X<= v_Y$. From (58) and
$v_Y<=(s+1)(p+1)$ we have
$ k p/3<=v_X+p<=(s+2)(p+1)<=2(s+2)p. $
Thus $s>= k/7$ for the large $k$ in question. Use $S=V(X) inter V(Y)$ and take
$ eta=10^(-80), quad tau=10^(-85), quad zeta=10^(-90), quad n=10^80, quad R=1024n^2. $
For the indicated orientation take rows $F_i$ from $Y-S$ and
columns $C_j$ from $X-S$, including empty slots. Each path has
$s+1$ slots.
A direct connector joins a row to a column with interior outside
both objects. Use Lemma 14 and Menger to take a fixed set
$ K subset.eq V(G) without S, quad |K|<=4(s+1)^(3/2) $
meeting all paths in $G-S$ between the two exclusive sets. It
is the same set for both orientations.

= 22.2. Obtaining many columns from one start

Let $H=G-V(X)$ and $p$ be its maximum path order. As in §15.2, a
vertex $v$ of a row $F_i$ is usable if in $H$ it admits a fan of
$R+1$ paths to the union $W_i$ of the other rows. Endpoints are
distinct and paths are disjoint except at $v$. Write $ell_i$
for one plus the number of unusable vertices of the row, setting
$ell_i=1$ for an empty row.

For every pair $i,j$ admitting a direct connector fix one vertex
$a_(i j)$ meeting all such connectors. This is the all-connector
form of the argument for Lemma 15, applying Menger to $F_i,C_j$ and
the neutral vertices in view of the forbidden exchange on two
disjoint connectors for one pair.

For every unusable $v in F_i-K$ choose a minimum-order separation
$(A(v),B(v))$ in $H$ with $v in A(v)-B(v)$ and $W_i subset.eq B(v)$,
breaking ties by least $|A(v)|$. Its order is at most $R$ by
Menger with deletion of $v$ forbidden. Denote its separator by
$T(v)$ and its open side $A(v)-B(v)$ by $U(v)$.

Take a fan of $k-s$ paths in $G-S$ from $v$ to $X-S$, stopping at
the first arrival. This exists by connectivity and $v_X>= k+1$.
Drop those meeting $T(v)$, at most $R$. Each remaining path has
all vertices before its end in $U(v)$, so meets no other row.
Trim at the last visit to $F_i$ to see a direct connector and
hence the corresponding vertex $a_(i j)$. The fan has at most one
remaining path per column with $a_(i j) != v$.

Count separately all remaining paths using columns with $a_(i j)=v$.
Such a path is already a direct connector, since otherwise its
trimmed connector would avoid $v$. All these counted paths for
one vertex require different vertices of $K$. For different $v,w$
in the same row their counted paths cannot have a common vertex
of $K$. Otherwise the prefix from $w$ to a common point and suffix
to the column of the path from $v$ would give a direct connector
missing $v$, a contradiction. This includes a common end in the
column, just as in Lemma 15.

Call a row selected if at least one such $v$ has at most $zeta s$
counted paths. For each selected row fix one witnessing $v_i$
and keep the paths with $a_(i j) != v_i$. They go to different
columns and their number is at least
#number(59, $k-s-R-zeta s>=s+1-2zeta s.$)
For any unselected row the preceding disjoint count gives
#number(60, $ell_i<=1+|K inter F_i|+|K|/(zeta s).$)
The two orientations define their selections separately.

= 22.3. Independent sides and double use of a pair

Within one orientation, color the selected rows using at most
$2R+1$ colors so that the $U(v_i)$ in each color are disjoint.
Indeed make two rows conflict if $v_i in T(v_j)$ or vice versa.
Every induced subgraph on $b$ rows has at most $R b$ edges, by
the sizes of the separators. Deleting a vertex of degree at most
$2R$ successively gives the coloring.

For nonconflicting $i,j$ abbreviate the respective separations
by $(A_i,B_i)$ and $(A_j,B_j)$. The opposite corners
$ (A_i inter B_j,B_i union A_j), quad (A_j inter B_i,B_j union A_i) $
remain feasible for $i,j$. In particular $v_i in B_j$ since
$v_i in W_j$, and $v_i in.not A_j$ by nonconflict, so it remains
strictly on its required side. Their orders sum to the original
sum. The minimum-order rule then the size tie rule force
$A_i subset.eq B_j$ and $A_j subset.eq B_i$. This proves disjointness
of the open sides.

We claim that in some orientation fewer than $eta s$ rows are
selected. Otherwise at least $eta s$ rows and $eta s$ columns
are selected in their respective orientations. A pair is doubled
if its row has kept a path to its column and its column a path
to its row. By (59) at most $2 zeta s$ partners per selected
index are missed. If $a,b$ count the selected rows and columns, the
number of doubled pairs is at least
$ a b - 2zeta s(a+b)>=a b (1-4zeta/eta)>=eta^2 s^2/2. $
For some pair of colors there are therefore at least
#number(61, $(eta^2 s^2)/(2(2R+1)^2)>2|K|.$)
Here $s>=k/7$ and $k>=10^(1600)$ suffice.

For a doubled pair its two kept paths must meet, since their
trimmed direct connectors cannot be disjoint. Follow their two
prefixes to a meeting point. These give a walk between the two
exclusive sets in $G-S$, meeting $K$. A vertex of $K$ on this
walk is on a kept path *before* its terminal endpoint in at
least one orientation. This holds even at the meeting point,
since the two terminal endpoints lie in disjoint sets. Within one
color and orientation the nonterminal portions are disjoint
apart from common witnessing starts, which are outside $K$.
Thus the doubled pairs for that color pair number at most
$2|K|$, contradicting (61). This proves the claim.

= 22.4. Keeping the prescribed ends

We want an orientation with
#number(62, $"number of selected rows" < eta s, quad v_X<=(1+eta)v_Y.$)
Start with $v_X<=v_Y$. If that orientation has at least $eta s$ selected rows,
we will show $v_X>= v_Y/(1+ eta )$, permitting reversal.

Number the common vertices $1,dots,s$ along $Y$, with row
$F_i$ following vertex $i$ for $1<=i<=s$ and $F_0$ preceding
the first. Put $d=floor(tau s)$. Among indices $d<i<s-d$ at
least $eta s/2$ are selected. In some color there are at least
$eta s/(4R+2)$ of these. Pick three in that color with indices
$d<i<j<h<s-d$ and $h-i<=d$. Otherwise that color has at most
$2+2s/d$ such indices. This is impossible since $s>=10^1600/7$.

Orient $X$ from one prescribed end to the other. Assign to each
common vertex the column immediately after it, possibly the final
slot. This assignment is injective. By (59) we can take a path
from $v_i$ to a column anchored among the last $d$ common vertices
of $Y$, and from $v_h$ to a column anchored among the first $d$.
Trim to direct connectors with initial vertices $a in F_i$ and
$b in F_h$ respectively. Their nonterminal portions are disjoint
by the coloring and the columns are distinct. Extend each connector
back along its column to the chosen anchor. The extensions meet
$Y$ only at their anchors.

A cycle $C$ can now follow $Y$ from the early anchor to $a$, take
the first connection to the late anchor, follow $Y$ backward to $b$
and return by the second connection. It misses at most
$(3d+6)(p+1)$ vertices of $Y$, since only the two ends and the
interval between $a$ and $b$ can be missed. It misses the entire
middle row $F_j$. Outside the two runs of $Y$, this cycle uses
only the two chosen columns and portions of the open sides for
$i,h$.

Let $u,v$ be the first and last vertices of $X$ on $C$, distinct
since many common vertices remain. Retain the portions of $X$
outside the interval from $u$ to $v$. Fix a cyclic direction on
$C$. If either of its two arcs between $u,v$ has fewer than $d$
vertices of $S$ in its interior, use just the other arc to
complete a path with the ends of $X$. Otherwise take, in each
arc, the first $d$ interior vertices of $S$ in that cyclic
direction. In each list we can choose a vertex whose column is
reached by a retained path of the middle row $j$, avoiding both
columns used in the construction of $C$ and any column crossing
out of $X[u,v]$. Indeed we miss at most $2 zeta s$ columns by
(59). An anchor of either list is strictly between $u,v$ on
$X$, and at most one of its following columns can run beyond $v$.

The two retained paths from $v_j$ reach distinct columns and
are disjoint except at $v_j$. Joining them at this common start
and extending to the chosen anchors gives a chord of $C$ avoiding
the two retained portions of $X$. To check this, all nonterminal
vertices of the fan paths lie in $U(v_j)$, which misses every other
row, the whole of $X$ and the open sides used in the two connections
of $C$. Their terminal column segments are distinct, inside
$X[u,v]$, and disjoint from the columns used on $C$. Except for
the chosen anchors these column segments also miss $Y$.
Now start at $u$, go backward along $C$ to the anchor on the arc
from $v$ to $u$, use the chord and go forward from the other
anchor to $v$. Together with the retained parts of $X$ this
is a path with the prescribed ends.

#let openCycle() = block(width: 100%, height: 51mm, above: 3pt, below: 0pt)[
  #let point(x,y) = (x*1mm,y*1mm)
  #let seg(x,y,u,v,c: teal,w: 1.55pt) = place(top+left,line(
    start: point(x,y), end: point(u,v), stroke:w+c))
  #let node(x,y,d,e,t) = {
    place(top+left, dx:x*1mm-2pt, dy:y*1mm-2pt, circle(radius:2pt,fill:ink))
    place(top+left, dx:d*1mm, dy:e*1mm, text(size:10pt,t))
  }
  #for (x,y,u,v) in ((35,25,44,9),(44,9,59,9),(125,25,116,41),(116,41,101,41)) {
    place(top+left,line(start:point(x,y),end:point(u,v),
      stroke:(paint:slate,thickness:.9pt,dash:"dashed")))
  }
  #for (x,y,u,v) in ((7,25,35,25),(35,25,44,41),(44,41,101,41),
      (59,9,116,9),(116,9,125,25),(125,25,153,25)) {
    seg(x,y,u,v)
  }
  #seg(59,9,80,25,c:rust)
  #seg(80,25,101,41,c:rust)
  #node(7,25,12,18.5,[end of $X$])
  #node(153,25,132,18.5,[end of $X$])
  #node(35,25,33.2,27.6,[$u$])
  #node(125,25,124,27.6,[$v$])
  #node(59,9,58,3,[$a'$])
  #node(101,41,100,43,[$b'$])
  #node(80,25,81.5,19,[$v_j$])
  #place(top+left,dx:39mm,dy:2.8mm,text(size:10pt,fill:slate)[$<=d$])
  #place(top+left,dx:112mm,dy:43mm,text(size:10pt,fill:slate)[$<=d$])
]
#openCycle()
#label[*Figure 8.* Orient $C$ clockwise. Pick anchors $a'$ and $b'$ near
the starts of the two arcs. The middle row supplies the chord in rust.
Each dashed portion skipped by the resulting path contains at most
$d$ common vertices in its interior.]

In either construction from $C$ at most two arcs were omitted,
each with at most $d$ interior vertices of $S$. Such an arc can
miss at most $(d+6)(p+1)$ vertices of $Y$, since the cycle uses
just two runs of $Y$, each meeting the arc in at most two intervals,
and each interval with $b$ common vertices has order at most
$(b+1)(p+1)$. Here the extra two positions in the count of common
vertices allow both ends of the arc. Maximality of $X$ now gives
$ v_Y<=v_X+(5d+18)(p+1)<=(1+eta)v_X. $
For the last estimate use $v_X>= k p/3-p>= k p/4$ from (58)
and $p+1<=2p$. This proves (62).

= 22.5. The final comparison

In the orientation of (62), take $p$ anew as the maximum order
of a path in $G-V(X)$. Inequality (58) now gives
$p>= k-(1+ eta )(s+1)>k/4$ since
$v_X+p<=(1+ eta )(s+1)(p+1)+p$.
Let $m=s+1$ count the rows and $q_i$ denote their orders.
A bar denotes an average over these $m$ indices. By (60) and
$ell_i<= p+1$ on the selected rows,
#number(63, $overline(ell)<=1+eta p+|K|/s+|K|/(zeta s)<=2eta p.$)

Use fresh whole-row separations in $H$, independently of the
single-vertex cuts used in the coloring. Apply §§16–18.1 with the present $n,R$ and
$epsilon =1/n$. The precise input after the setup there is a finite
graph $H$ of maximum path order $p$, vertex-disjoint row paths
$F_i$ (empties allowed), the stated usability definition and
$p/3>R+1$, $n>=100$, $R=1024n^2$. Neither the ordering of the
rows nor the type of the deleted object is used. The earlier
bound on $overline(ell)$ enters only after proving $overline(x) <=2/3$.
For the present invocation, with
$ B'_i=3ell_i+2n+4, quad x_i=((1-1/n)(q_i-B'_i)_+/p-16/n)_+, $
the same proof therefore gives $overline(x) <=2/3$. Consequently
#number(64, $(overline(q)+1)/p<=(2/3+16/n)/(1-1/n)+(3overline(ell)+2n+5)/p<=2/3+30eta.$)

Combining (58), (62) and (64) gives
$ (1/3+10^(-72))(2-10^(-100)) &<= (1/3+10^(-72)) k/s \ &<=(1+eta)(1+1/s)(2/3+30eta)+1/s \ &<= 2/3+40eta, $
which is impossible for $eta =10^(-80)$. This proves Theorem 21. #qed

#pagebreak()
= 23. Scope and verification

The example in §2 proves sharpness in Theorem 1. Theorems 2, 10 and 21 leave
the proposed lower bound of $k$ open. In $K_(k,2k+2)$ a longest cycle uses $k$ vertices of the
larger part and a longest path uses $k+1$. Choosing disjoint sets in
that part gives exactly $k$ common vertices for any of the three
types of pair. This graph is $k$-connected.

#mark[Checks.] The accompanying Lean 4.28.0 file
#raw("checks/Amplifier.lean") verifies the arithmetic upper bound in
§3. Its seven binary edge indicators obey the degree conditions of
each state. The proof needs just three further restrictions. In
$3 arrow.r 2$ the edges $L U,V R$ are forbidden as they would pair
ends on the same side. In $3 arrow.r star$ an $L U$ edge must form
the whole passage. In $star arrow.r 2$ the same holds for $V R$.
Lean proves the potential inequality for these relaxed conditions,
telescopes it for arbitrary lengths and verifies the final rational
comparison. The module #raw("checks/Amplifier/Detour.lean")
verifies the arithmetic implication (6), all matching cases for
the abstract endpoint lengths, summation over cyclic runs and the
final double count from its row and column inequalities. It also
checks the preliminary deduction of $k<=6t$ from (2). The module
#raw("checks/Amplifier/Half.lean") verifies the cancellation in (39),
several reservation calculations and a finite account of all the
scores. It proves a discrete version of the summation following
(43), then checks the final inequality of Theorem 10 assuming the
graph inputs. Here the error denominator in the upper bound on $c$
can be taken to be $floor(k^(1/4))$. A fresh Lean replay and nanoda
passed. The construction of those inputs, including the account and
its level inequalities, and all graph arguments remain written proofs.

The module #raw("checks/Amplifier/Strict.lean") and extensions of the
other modules verify the band coefficients and height budget in §19,
the cyclic gap count in §21, the two-sided incidence bound in §22 and
the strict comparison (57) assuming the required numerical accounts.
Heights in the formal checks use a common integer scale. The proof
in §19 applies directly to real weights.

The accompanying finite check enumerates the 128 local subsets for
every entry in the table, checks all cycles in the first four weighted
graphs and constructs ten cycles on 28,599 minimal double covers for
path lengths 2 through 10. The two-segment splice in §20 was tested
on 46,233 ordered distributions of intermediate visits and the final
opening in §22 on 83,652 marked cycles. Full commands and limits are in
#raw("FORMAL.md").

#mark[Attribution.] The lower bound in Theorem 1 was announced in
#refnum(1). The general cycle cover derives from #refnum(2) and
#refnum(3). This draft makes no claim of first discovery. In particular,
the full text of the 1981 article in #refnum(2) was unavailable during
the historical check of sharpness examples.

#pagebreak()
= References
#set text(size: 11.8pt)
#set par(leading: .7em, spacing: 1em)
#refnum(1) J. Ma, B. Ning and Z. Zhao.
#link("https://arxiv.org/abs/2609.20724v1")[Longest cycles intersect linearly in highly connected graphs.]
arXiv:2609.20724v1 (2026), Theorems 1.2, 4.2 and §9.4.

#refnum(2) J. A. Bondy and S. C. Locke.
#link("https://doi.org/10.1016/S0167-5060(08)70884-7")[Relative lengths of paths and cycles in $k$-connected graphs.]
Ann. Discrete Math. 8 (1980), 253–259.
#link("https://doi.org/10.1016/0012-365X(81)90159-X")[Relative lengths of paths and cycles in 3-connected graphs.]
Discrete Math. 33 (1981), 111–122.

#refnum(3) S. C. Locke.
#link("https://doi.org/10.1016/0095-8956(82)90036-3")[Relative lengths of paths and cycles in $k$-connected graphs.]
J. Combin. Theory Ser. B 32 (1982), 206–222.

#refnum(4) M. Grötschel.
#link("https://www.zib.de/userpage/groetschel/pubnew/paper/groetschel1984a.pdf#page=10")[On intersections of longest cycles] (1984), Conjecture 5.2.
T. Hippchen, Intersections of longest paths and cycles (2008), Conjecture
2.2.4 as quoted by X. Zhan.
#link("https://arxiv.org/abs/2612.14683v1")[Intersection of a longest path and a longest cycle.]
arXiv:2612.14683v1 (2026), Conjecture 1.

#refnum(5) J. Ma, B. Ning and Z. Zhao.
#link("https://arxiv.org/abs/2606.03696v1")[Longest cycles and Dirac-type results in highly connected graphs.]
Int. Math. Res. Not. 2026 (21), rnag249. Theorem 1.2 and Lemma 3.3.

#refnum(6) J. Ma and Z. Zhao.
#link("https://arxiv.org/abs/2508.17438v1")[Intersections of longest cycles in vertex-transitive and highly connected graphs.]
arXiv:2508.17438v1 (2025), Theorem 1.5 and Lemmas 3.4–3.6.

#refnum(7) AFTD.
#link("https://rainwangphy.github.io/aftd-platform/blog/2026-12-12-op-3440-2/")[Two Fixed-Endpoint Longest Paths in a $k$-Connected Graph Share at Least $k/400$ Vertices.]
Research post, 12 December 2026, Theorem 1. Indexed statement consulted,
no reliance on its proof or reported verification.
