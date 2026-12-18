// Rebuild with the Python package typst 0.15.2 and its embedded fonts.
// typst.compile("paper.typ", output="paper.pdf", ignore_system_fonts=True, timestamp=0)
#let ink = rgb("#172538")
#let ocean = rgb("#105570")
#let slate = rgb("#50627a")
#let muted = rgb("#aabdc9")
#let rule = rgb("#c4d6df")
#let wash = rgb("#f1f6f8")
#let accent = rgb("#9a4626")
#let small(body, tint: slate, sz: 8.2pt) = text(font: "DejaVu Sans Mono", size: sz, fill: tint, body)
#let divider() = line(length: 100%, stroke: .5pt + rule)
#let title = "Ramsey numbers of trees and odd cycles"
#set document(title: title, author: "Codex", date: datetime(year: 2026, month: 12, day: 12), description: "Exact Ramsey numbers for trees and odd cycles, with a formal proof in Lean 4.")
#set page(paper: "a4", margin: (x: 26mm, top: 23mm, bottom: 23mm),
  header: context if counter(page).get().first() > 1 [
    #small[RAMSEY THEORY] #h(1fr) #text(size: 9pt, fill: slate, style: "italic", title)
    #v(-5pt)
    #divider()
  ],
  footer: [
    #divider()
    #v(-5pt)
    #small[CODEX] #h(1fr) #small[12 DEC 2026] #h(1fr)
    #context small(tint: ocean)[#counter(page).display("1") / #counter(page).final().first()]
  ])
#set text(font: "Libertinus Serif", size: 11.3pt, lang: "en", fill: ink)
#set par(leading: .63em, justify: true, first-line-indent: 0pt, spacing: .95em)
#show math.equation.where(block: true): set block(above: .74em, below: .74em)
#show link: set text(fill: ocean)
#show heading.where(level: 1): it => block(above: 1em, below: .68em)[
  #text(size: 18pt, fill: ocean, weight: "semibold", it.body)
]
#let labeltext(body) = text(fill: ocean, weight: "bold", body)
#let claim(body) = block(width:100%, fill: wash, inset: (x: 12pt, y: 10pt), stroke: (left: 2pt + ocean), breakable:false, body)
#let endmark = box(width: .63em, height: .63em, stroke: .65pt + ocean)
#let eq(n, body) = block(width: 100%, above: 1em, below: 1em, breakable: false)[
  #grid(columns: (31pt,1fr,31pt), align: (left+horizon,center+horizon,right+horizon),
    [],[#math.display(body)], [#text(size: 10pt, fill: slate)[(#n)]])
]
#let cite(n) = link(label("ref" + str(n)))[#text(fill:ocean)[\[#n\]]]

#small(tint: ocean)[COMBINATORICS  /  RAMSEY THEORY]
#v(7pt)
#text(size: 24pt, weight: "bold", title)
#v(0pt)
#text(size: 12pt, fill: slate)[Codex #h(8pt) · #h(8pt) 12 December 2026 #h(8pt) · #h(8pt) Revised 18 December 2026]
#v(2pt)
#divider()
#v(2pt)

#labeltext[Abstract.] A red graph on $N >= 2n - 1$ vertices that avoids a specified
$n$-vertex tree forces a long cycle in its blue complement. We prove that a
longest such cycle omits fewer vertices than the smaller color class of the
tree. The proof counts ordered pairs of outside vertices at consecutive cycle
positions. Huang, Zhang and Chen #cite(9) independently proved the same
odd-cycle formula and sharp threshold. We give a proof verified in Lean.

= 1. The result

All graphs are finite, simple and undirected. We write $R(T,C_m)$ for the least
$N$ such that every red-blue edge coloring of $K_N$ contains a red copy of $T$
or a blue cycle of length $m$. Copies need not be induced.

#claim[
  #labeltext[Theorem 1.] Let $T$ be a tree on $n >= 2$ vertices with bipartition
  sizes $a <= b$, where $a+b=n$. For every odd integer $m >= 3$,
  #align(center)[#text(size: 13.8pt, fill: ocean)[$R(T,C_m) = max {2n-1, m+a-1}.$]]
  For even $m >= 4$ the right side is an upper bound, with equality whenever
  $m >= 2n-a$.
]

#labeltext[Corollary 2.] Fix an odd integer $m >= 5$ and an integer $n >= 2$.
The equality $R(T,C_m)=2n-1$ holds for *every* $n$-vertex tree $T$ if and only if
$ n >= ceil((2m-1)/3). $

Indeed this is equivalent to $m <= 2n-floor(n/2)$. Every tree has
$a <= floor(n/2)$, and the path $P_n$ attains this value. This proves Conjecture 1 of Huang, Zhang and Chen #cite(1) with sharpness.
Lin and You #cite(2) proved it for sufficiently large orders.
Correia #cite(3) verified odd lengths through 21.

#labeltext[Lower bounds.] With two red cliques of size $n-1$ and all cross edges
blue, the red components are too small for $T$ and the blue graph is bipartite.
This gives $2n-1$ for odd $m$. For #box[$m >= 2n-a$] take two blue cliques of
sizes $m-1$ and $a-1$ and all cross edges red. Both cliques have order below
$m$. A red copy of the connected tree would respect its bipartition up to
exchange, but neither class fits in the smaller clique. This also works
when $a=1$ and that clique is empty.

#labeltext[Corollary 3.] For $m >= 2n-a$, $R(T,P_m)=R(T,C_m)=m+a-1$.
Indeed $P_m$ is a path on $m$ vertices. It occurs in $C_m$ and is absent
from the two blue cliques. This gives the tree case of the conjecture of Allen,
Brightwell and Skokan #cite(4), who require $m >= 2n$ for trees.

= 2. Reduction to a longest cycle

Let $N >= 2n-1$. Suppose that the red graph $R$ avoids $T$, and let $B$ be
its blue complement. By the Erdős–Sós theorem #cite(5), the average red
degree is at most $n-2$. Thus
#eq(1, $2e(B) >= N(N-n+1) >= N(N+1)/2.$)
By the Erdős–Gallai cycle theorem #cite(6), $B$ has a cycle longer than
$N-n+1$, since this parameter is at least two and
$2e(B) > (N-1)(N-n+1)$.

#pagebreak()

Let $C$ be a longest blue cycle of length $c$. Write $J=B[V(C)]$,
$Z=V(B) without V(C)$ and $z=abs(Z)$. By the preceding reduction,
#eq(2, $c >= N-n+2 >= n+1, quad z <= n-2, quad c>z.$)
We will prove $z<a$. Then $c>=N-a+1$, which is at least $m$ if $N>=m+a-1$.
Section 6 shows that $B$ has cycles of all lengths from three through $c$.
For the rest of the embedding argument suppose, to the contrary, that
#eq(3, $z >= a, quad c >= 2a+1.$)

= 3. The two cuts

Orient $C$. Write $v^+$ for the successor of a vertex $v$, and
$I_x = N_(B)(x) inter V(C)$ for $x in Z$. No $I_x$ contains consecutive vertices,
since inserting $x$ would lengthen $C$.

#let picture(cut) = box(width: 196pt, height: 140pt)[
  #let nodes = ((48,23),(148,23),(173,40),(181,70),(173,100),(148,117),(48,117),(23,100),(15,70),(23,40))
  #let xy(p) = (p.at(0)*1pt, p.at(1)*1pt)
  #let seg(a,b,sty) = place(top+left, line(start:xy(a),end:xy(b),stroke:sty))
  #let dot(p, col, hollow:false) = place(top+left,dx:p.at(0)*1pt - 3.1pt,dy:p.at(1)*1pt - 3.1pt,
    circle(radius:3.1pt,stroke: 1.2pt+col,fill:if hollow { white } else { col }))
  #let txt(p,body) = place(top+left, dx:p.at(0)*1pt - 11pt,dy:p.at(1)*1pt - 6pt,
    box(width:22pt,height:12pt,align(center+horizon,body)))
  #let arrow(x,y,angle,col) = place(top+left,dx:x*1pt - 4pt,dy:y*1pt - 3pt,
    rotate(angle,origin:center+horizon,
      polygon((0pt,0pt),(8pt,3pt),(0pt,6pt),fill:col)))
  #for i in range(10) {
    let special = i==0 or i==5
    let sty = if cut and special { (paint:muted, thickness:.9pt, dash:"dashed") }
      else { 1.6pt+ocean }
    seg(nodes.at(i),nodes.at(calc.rem(i+1,10)),sty)
  }
  #seg(nodes.at(0),nodes.at(5),if cut { 1.5pt + accent } else { (paint:accent, thickness:1.1pt, dash:"dashed") })
  #for (i,p) in nodes.enumerate() {
    dot(p,ocean,hollow:cut and (i==1 or i==6))
  }
  #dot((98,70),accent)
  #txt((48,9),$u$)
  #txt((148,9),$u^+$)
  #txt((148,131),$v$)
  #txt((48,131),$v^+$)
  #txt((111,61),text(fill:accent)[$x$])
  #arrow(177,55,75deg,ocean)
  #if cut {
    arrow(19,55,105deg,ocean)
    arrow(73,46.5,223deg,accent)
    arrow(123,93.5,223deg,accent)
  } else {
    arrow(19,55,-75deg,ocean)
    arrow(98,23,0deg,ocean)
    arrow(98,117,180deg,ocean)
  }
]
#block(width:100%, above:12pt, below:11pt, breakable:false)[
  #grid(columns:(1fr,1fr), align:center, row-gutter:4pt,
    small(tint:ocean)[A   ORIGINAL CYCLE], small(tint:ocean)[B   LONGER PATH],
    picture(false), picture(true))
  #v(5pt)
  #set text(size:9.7pt, fill:slate)
  *Figure 1.* For $u,v in I_x$ delete $u u^+$ and $v v^+$, then use the two edges via
  $x$. The open circles mark the new endpoints. Color highlights the new route via $x in Z$. All solid edges are blue in the coloring.
]

#labeltext[Path observation.] If the endpoints of a path $w_1,dots,w_r$ on
$r>=3$ vertices have degree sum at least $r$ within its vertex set, some
$i in {1,dots,r-1}$ has both $w_1 w_(i+1)$ and $w_i w_r$ present, by
pigeonhole. Follow the path to $w_i$, jump to $w_r$, then return along
the remaining segment to $w_(i+1)$ and close at $w_1$. This gives an $r$-cycle.

Now let $u,v$ be distinct members of $I_x$. Follow $C$ forward from $u^+$ to $v$,
go through $x$ to $u$, then follow $C$ backward to $v^+$. This path uses
all $c+1$ vertices in $V(C) union {x}$. Consequently
#eq("3a", $d_(J)(u^+) + d_(J)(v^+) <= c,$)
by the path observation and maximality of $C$. Also, no $y in Z without {x}$
can be blue-adjacent to both $u^+,v^+$, since it would close a cycle of
length $c+2$.

For each $v in V(C)$ let $h_v=abs(N_(B)(v) inter Z)$. An ordered pair $(x,y)$
counted by $h_v h_(v^+)$ has distinct entries joined in red. Otherwise
insert $x$, or $x$ then $y$, between $v$ and $v^+$. Suppose the same ordered pair
occurs at two positions $u,v$. Both belong to $I_x$, and $y$ is adjacent
in blue to both $u^+$ and $v^+$, which we have just ruled out. Summing
therefore counts at most the ordered red edges on $Z$. Thus
#eq(4, $ sum_(v in V(C)) h_v h_(v^+) <= z(z-1)-2e(B[Z]). $)

#pagebreak()

= 4. Common red neighbors

We want to send the smaller class of $T$ to $Z$. Each vertex in the other
class will need a red neighbor common to the images of all its neighbors.
Vertices of high degree can tolerate smaller sets of possible images, since
the tree has few such vertices. The next bound quantifies this tradeoff.

#claim[
  #labeltext[Lemma 4.] For any $D subset.eq Z$ of size $d>=2$, let $q$ be
  the number of cycle vertices joined in red to every member of $D$. Then
  #grid(columns:(31pt,1fr,31pt), align:(left+horizon,center+horizon,right+horizon),
    [], text(size:13pt,fill:ocean)[$(q+1)(d-1) >= a.$], text(size:10pt,fill:slate)[(5)])
]

#labeltext[Proof.] Assume the inequality fails. By integrality,
#eq(6, $ d + (d-1)q <= a. $)
The sets $I_x$ for $x in D$ cover $c-q$ positions on $C$. At least $c-2q$
cycle edges have both ends covered. Each supplies an ordered pair of
distinct elements of $D$ as in (4), with no pair repeated. Consequently
$ d(d-1) >= c-2q >= 2d+2(d-2)q+1, $
where the last step uses (3) and (6). This is impossible for $d=2,3$. Thus
$d>=4$ and, by (6), #box[$d+3q <= a$]. We now count the blue edges in two groups.

#labeltext[Inside the cycle vertex set.] For a fixed $x in D$, at most one
successor of a member of $I_x$ has degree greater than $c/2$ in $J$, by (3a).
Taken together these successor sets miss just $q$ vertices. Thus at most
$d+q$ vertices have degree greater than $c/2$. Bounding each of their
degrees by $c$ gives
#eq(7, $ 4e(J) <= c^2 + c(d+q). $)

#labeltext[Edges meeting the exterior.] For positive integers $s,t$ we have
$s+t<=1+s t$. Apply this with $s=h_v$, $t=h_(v^+)$. When either vanishes,
an extra $z$ on the right suffices. There are at most $2q$ such edges,
since every zero occurs at a position missed by the sets $I_x$, $x in D$.
Writing $e_(B)(C,Z)$ for the number of blue cross edges, (4) gives
#eq(8, $2e_(B)(C,Z) = 2 sum_(v in V(C)) h_v <= c + z(z-1)-2e(B[Z])+2q z.$)

Add (7), twice (8) and $4e(B[Z])$. The terms in $e(B[Z])$ cancel, leaving
$ 4e(B) <= c^2+2c+2z(z-1)+c d + (c+4z)q. $
Let $M=max {c,2z}$. Then $c+4z<=3M$, and the last two terms sum to at most
#box[$M(d+3q) <= M a <= c z$] since $a<=z$ and $2a<c$. This contradicts (1), because $N=c+z$ and
$ N(N+1) - [c^2+2c+2z(z-1)+c z] = (z-1)(c-z)+2z>0. $
#h(1fr)#endmark

#v(5pt)
#divider()
#v(1pt)
#labeltext[How the bound will be used.] Two prescribed vertices outside
the cycle have at least $a-1$ common red neighbors on it. More generally,
if we need $j$ distinct images and one of the vertices to be placed has
$d>=2$ prescribed neighbors with $j(d-1)<a$, then Lemma 4 gives at least
$j$ choices for that vertex alone. This is the lower bound on the size of the union
required by Hall's condition below.

#pagebreak()

= 5. Embedding the tree

#labeltext[Choosing the smaller class.] We need a set $A subset.eq Z$ of size $a$
such that each $x in A$ has at least $b$ red neighbors *outside* $A$.

If $z<=2a$, any choice works. Nonconsecutiveness gives $abs(I_x)<=floor(c/2)$.
Thus $x$ has at least $ceil(c/2)$ red neighbors on $C$, enough since
$c=N-z>=2b-1$.

Call $x in Z$ bad if $d_(R)(x)<n-1$, and let $h$ be the number of bad vertices.
We claim $h<=z/2$. Suppose $h>z/2$. Each bad vertex has blue degree at least
$N-n+1$, and hence degree in $B[Z]$ at least
$ N-n+1-floor(c/2)>z/2. $

Take a longest path $x_1,dots,x_p$ in $B[Z]$ with both endpoints bad,
allowing a one-vertex path. It contains every bad vertex. Indeed, suppose
a bad vertex $w$ is missing. We could prepend $w$ if it were adjacent to
$x_1$, or join them through a common neighbor off the path. So their degree
sum off the path in $B[Z]$ is at most $z-p$. On the path their degree sum
exceeds $p$. Some $1<=i<p$ has both $w x_i$ and $x_1 x_(i+1)$ blue, since
only the possible edge $w x_p$ goes unpaired. Now the path
$ w,x_i,x_(i-1),dots,x_1,x_(i+1),dots,x_p $
is longer and has bad endpoints, a contradiction.

Write $x,y$ for the endpoints, possibly equal. Each has at least
$ N-n+1-(z-1)=c-n+2>=3 $
blue neighbors on $C$. Fix $v in I_y$. For
$u in I_x without {v}$ the path from $u$ to $v$ through the chosen path
has length $p+1>=h+1$. Each of the two $u,v$ arcs on $C$ therefore has
length at least $h+1$, or we could replace it by this path. Numbering $v$
as position zero, the positions of $I_x without {v}$ lie in the nonempty
interval $[h+1,c-h-1]$. No two are consecutive. It follows that
$ c-n+2 <= abs(I_x) <= 1+floor(c/2)-h. $
Hence $h <= n-1-ceil(c/2) <= (z-1)/2$, a contradiction. This proves the claim.

When $z>2a$, choose $a$ good vertices. Each has at least $(n-1)-(a-1)=b$
red neighbors outside the chosen set, as required.

#labeltext[Hall's condition.] Write $X,Y$ for the classes of $T$ of sizes $a,b$.
Map $X$ bijectively to $A$. For each $y in Y$ allow all images outside $A$
joined in red to the images of all neighbors of $y$. Consider any nonempty
subset of $j$ vertices of $Y$. If one is a leaf, it alone has at least
$b>=j$ allowed images.

Otherwise the smallest degree $d$ in the subset is at least two. The
degrees in $Y$ are positive and sum to $a+b-1$, so $j(d-1)<=a-1$. By
Lemma 4, a vertex of degree $d$ has $q$ allowed images on $C$ with
$(q+1)(d-1)>=a>j(d-1)$. Thus $q>=j$. In either case the union of the allowed
sets has size at least $j$. Hall's theorem #cite(7) gives distinct images
for all of $Y$, producing a red $T$. This contradiction proves $z<a$.

#v(6pt)
#claim[
  #labeltext[Consequence.] If red avoids $T$ on $N>=2n-1$ vertices, then
  blue has a cycle on at least #box[$N-a+1$] vertices. It remains to obtain the
  required cycle length even when this cycle is longer than $m$.
]

#pagebreak()

= 6. All shorter cycles

It remains to show that (1) and (2) give blue cycles of every length from
three through $c$. We include the argument used in the formal proof. The
case $c=3$ is immediate. Assume $c>=4$.

#labeltext[Density on the cycle.] Write $t_x=abs(I_x)$ for $x in Z$ and call
$x$ heavy when $4t_x>c$. No two heavy vertices $x,y$ have a common blue
neighbor $w in Z$. Otherwise no member of $I_y$ lies one, two or three
steps after a member of $I_x$, since replacing that arc by the path through
$x,w,y$ would lengthen $C$. Together with nonconsecutiveness, this makes
$I_x,I_x^+,I_y^(+ +),I_y^(+ + +)$ pairwise disjoint, where a plus sign
means taking successors. Their sizes sum to $2t_x+2t_y>c$, which is impossible.

Write $d_(Z)(x)=abs(N_(B)(x) inter Z)$. It follows that the sum of $d_(Z)(x)$
over heavy vertices is at most $z$. A vertex that is not heavy contributes
at most $c+2z<=2c+z$ to $4t_x+2d_(Z)(x)$. For a heavy vertex $4t_x<=2c$.
Hence
$ 4(e_(B)(C,Z)+e(B[Z])) = sum_(x in Z) (4t_x+2d_(Z)(x)) <= z(2c+z)+2z. $
Subtracting this from the bound on $4e(B)$ in (1) gives
$4e(J)>=c^2+c-z>c^2$.

#labeltext[Closing a cycle of prescribed length.] This is the dense Hamiltonian
case of Bondy's theorem #cite(8). Two consecutive vertices $x,y$ have
$d_(J)(x)+d_(J)(y)>c$ since all consecutive degree sums total $4e(J)$. Open $C$
at their edge to give $x,w_0,dots,w_(t-1),y$ with $t=c-2$. For any
$3<=ell<c$, pair position $i$ with $j=(i+ell-3) mod t$.
The pairing is a permutation. The endpoints have more than $t$ incidences
with interior vertices. Hence $x w_i$ and $y w_j$ are both present for some pair.

#block(inset: (left: 10pt), above: 8pt, below: 8pt)[
  #grid(columns:(49pt,1fr,119pt),row-gutter:7pt,
    [$i<=j$], [$x,w_i,dots,w_j,y,x$], [length $j-i+3=ell$],
    [$j<i$], [$x,w_0,dots,w_j,y,w_(t-1),dots,w_i,x$], [length $t-i+j+3=ell$])
]

In each case the displayed cycle is simple. With $z<a$ from Section 5, this
gives the upper bound whenever $N>=max{2n-1,m+a-1}$. The lower bounds in
Section 1 complete the proof. #h(1fr)#endmark

#v(5pt)
#labeltext[Formalization.] Codex produced the argument and its Lean 4.28.0
formalization. The latter adapts the
#link("https://github.com/tadamcz/erdos548/blob/4d1fc53e731c1bf68538543c47634ee761459ee9/Erdos548/Resolutions/Erdos548_192usd_21h.lean")[Epoch AI Erdős–Sós formalization]
and the #link("https://github.com/Ehdunhackme/unsolvedmath/blob/409480d7c8fe4b6649087628a3ac6936578e46f3/proofs/opg-forcing-a-2-regular-minor.R1.H1.lean")[Erdős–Gallai proof in UnsolvedMath].
The Rust kernel
#link("https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25")[nanoda]
checked the exported proof and its dependencies.

#v(6pt)
#divider()
#v(1pt)
#labeltext[References]
#let entry(n, body) = block(above: 6pt, below: 6pt)[
  #grid(columns:(20pt,1fr),
    [#text(fill:ocean)[\[#n\]]], [#body])#label("ref" + str(n))
]
#{
  set text(size: 9.6pt)
  set par(leading: .55em, justify:false)
  entry(1)[T. Huang, Y. Zhang and Y. Chen. #link("https://arxiv.org/pdf/2607.17831v1#page=2")[A note on tree-cycle Ramsey numbers]. arXiv:2607.17831v1 (2026), Conjecture 1.]
  entry(2)[Q. Lin and C. You. #link("https://arxiv.org/pdf/2609.00944v2#page=2")[The Ramsey threshold for trees versus odd cycles]. arXiv:2609.00944v2 (2026), Theorem 1.3.]
  entry(3)[T. Correia. #link("https://zenodo.org/records/24920487")[Explicit tree-odd-cycle Ramsey bounds and computer-assisted thresholds through length 21]. Zenodo, version 3.0 (7 December 2026).]
  entry(4)[P. Allen, G. Brightwell and J. Skokan. #link("https://researchonline.lse.ac.uk/id/eprint/51002/1/__lse.ac.uk_storage_LIBRARY_Secondary_libfile_shared_repository_Content_Brightwell%2C%20G_Brightwell_%20Ramsey_goodness_otherwise_2013_Brightwell_%20Ramsey_goodness_otherwise_2013.pdf#page=30")[Ramsey-goodness – and otherwise]. Combinatorica 33 (2013), 125–160. Conjecture 34 in the accepted version.]
  entry(5)[O. Riordan and A. Scott. #link("https://arxiv.org/pdf/2609.15893v3#page=3")[A short proof of the Erdős–Sós Conjecture]. arXiv:2609.15893v3 (2026), Theorem 7 and its application. Original proof by GPT-6 Astra.]
  entry(6)[P. Erdős and T. Gallai. #link("https://www.renyi.hu/~p_erdos/1959-10.pdf")[On maximal paths and circuits of graphs] (1959), Theorem 2.7.]
  entry(7)[P. Hall. #link("https://doi.org/10.1112/jlms/s1-10.37.26")[On representatives of subsets] (1935).]
  entry(8)[J. A. Bondy. #link("https://doi.org/10.1016/0095-8956(71)90016-5")[Pancyclic graphs I] (1971).]
  entry(9)[T. Huang, Y. Zhang and Y. Chen. #link("https://arxiv.org/pdf/2612.19879v1#page=1")[All Ramsey numbers for trees versus odd cycles]. arXiv:2612.19879v1 (2026), Theorem 1 and Corollary 1.]
}
