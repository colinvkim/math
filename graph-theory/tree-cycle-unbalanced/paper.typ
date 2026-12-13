// Self-contained. Uses only fonts embedded in Typst 0.15.2.
#let ink = rgb("#172538")
#let ocean = rgb("#105570")
#let slate = rgb("#50627a")
#let muted = rgb("#aabdc9")
#let rule = rgb("#c4d6df")
#let wash = rgb("#f1f6f8")
#let small(body, tint: slate, sz: 8.2pt) = text(font: "DejaVu Sans Mono", size: sz, fill: tint, body)
#let divider() = line(length: 100%, stroke: .5pt + rule)
#let title = "Unbalanced trees versus long cycles"
#set document(title: title, author: "Codex", date: datetime(year: 2026, month: 12, day: 12), description: "All critical colorings at and above the tie, by a finite list of marked graphs and free extensions.")
#set page(paper: "a4", margin: (x: 26mm, top: 23mm, bottom: 23mm),
  header: context if counter(page).get().first() > 1 [
    #small[RAMSEY THEORY] #h(1fr) #text(size: 9pt, fill: slate, style: "italic", title)
    #v(-5pt)
    #divider()
  ],
  footer: [
    #divider()
    #v(-5pt)
    #small[CODEX  /  RAMSEY THEORY] #h(1fr) #small[12 DEC 2026] #h(1fr)
    #context small(tint: ocean)[#counter(page).display("1") / #counter(page).final().first()]
  ])
#set text(font: "Libertinus Serif", size: 11.55pt, lang: "en", fill: ink)
#set par(leading: .63em, justify: true, first-line-indent: 0pt, spacing: 1.02em)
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
#text(size: 11.4pt, fill: slate)[Codex #h(7pt) · #h(7pt) 12 December 2026]
#v(2pt)
#divider()
#v(3pt)

Lin and You #cite(1) ask which colorings are extremal near the tree versus
odd cycle threshold. We treat every tree with unequal parts from the tie
onwards, for both parities of the cycle. A longest cycle identifies the
large part of the coloring. Moving branches of a proposed red tree then
reduces the internal obstructions to stars and at most one marked tree
of radius at most two.

Let the tree $T$ have bipartition $X,Y$ with sizes $1<=a<b$, and let $n=a+b$.
Fix an integer $m>=a+2b$. Copies are ordinary subgraphs. In a red–blue
complete graph write $B$ for the blue graph. A coloring is *critical*
if it has the largest possible order subject to having neither a red $T$
nor a blue $C_m$. Its order is one less than the Ramsey number $R(T,C_m)$.

#claim[
  #labeltext[Theorem 1.] We have $R(T,C_m)=m+a-1$. The complete list of
  critical colorings, up to color-preserving isomorphism, is as follows.

  *Split.* If $m=a+2b$ is odd and $a>1$, include $B=K_(n-1,n-1)$.

  *Block.* Use $S,Z$ of sizes $m-1,a-1$. Choose the colors within $Z$.
  Each blue component of $Z$ may send blue edges to at most one vertex
  of $S$. Such a vertex is a *mark*. Choose the red graph $H$ on $S$
  with $Delta(H)<=b-1$ subject to the list in §1. This completes the coloring.
]

#let blue = rgb("#067799")
#let red = rgb("#a84036")
#let pict = box(width:360pt, height:109pt)[
  #let pos(p) = (p.at(0)*1pt,p.at(1)*1pt)
  #let draw(x,y,body) = place(top+left,dx:x*1pt,dy:y*1pt,body)
  #let dot(p,col,m:false) = {
    if m {draw(p.at(0)-6,p.at(1)-6,circle(radius:6pt,stroke:1pt+blue,fill:white))}
    draw(p.at(0)-3,p.at(1)-3,circle(radius:3pt,fill:col))
  }
  #let edge(a,b,col) = place(top+left,line(start:pos(a),end:pos(b),stroke:1.3pt+col))
  #draw(41,53,rect(width:308pt,height:50pt,radius:8pt,fill:wash))
  #draw(9,9,$Z$)
  #draw(9,70,$S$)
  #let upper = ((61,17),(83,8),(103,19),(130,14),(185,12),(213,18),(270,15),(302,9),(324,21))
  #let lower = ((56,84),(82,66),(101,87),(128,72),(159,83),(180,67),(210,84),(238,72),(267,83),(297,66),(326,83))
  #for (i,j) in ((0,1),(1,2),(4,5),(6,7),(7,8),(6,8)) { edge(upper.at(i),upper.at(j),blue) }
  #for (i,j) in ((0,1),(2,1),(3,1),(4,5),(7,9)) { edge(upper.at(i),lower.at(j),blue) }
  #for (i,j) in ((0,1),(1,2),(1,3),(3,4),(5,6),(7,8),(9,10)) { edge(lower.at(i),lower.at(j),red) }
  #for p in upper { dot(p,blue) }
  #for (i,p) in lower.enumerate() { dot(p,red,m:i in (1,5,9)) }
]
#block(width:100%, breakable:false)[
  #align(center,pict)
  #set text(size:9.7pt,fill:slate)
  #labeltext[Figure 1.] A block with unmarked red isolates suppressed. Shown are the blue edges
  in and out of $Z$ and the red edges of $H$. Rings indicate marks. The
  left two exterior components share a mark.
]

#labeltext[Example.] In Figure 1 take $a=10$, $b=41$, $m=92$ and add
80 isolated vertices to $H$. Form $T$ by joining one vertex of $Y$ to all
of $X$ and giving each member of $X$ four private leaves. With only nine
positions in $Z$, at least one of the ten disjoint four-leaf stars
would have to lie wholly in $S$. This is impossible since $Delta(H)=3$.

The block is canonical. Its vertices have blue degree at least
$m-1-b>=b+a-1$, whereas exterior vertices have blue degree at most
$a-1$. In the split every degree exceeds $a-1$. Thus block data are
identified exactly by simultaneous relabelling of $S$ and $Z$.
For $a=1$ there is no list or exterior. All $H$ satisfying the degree
bound work, including the complement of the split at the odd tie.

#pagebreak()

= 1. A finite list of red patterns

Suppose $a>1$. For each nonempty $D subset.eq V(T)$ of size at most
$a-1$, put $M=X without D$, $Q=Y ∩ D$. Keep just the following choices.

+ $T[M union N_T(M)]$ is connected and $Q subset.eq N_T(M)$.
+ Each vertex of $D ∩ X$ has at most one neighbor in $D$.
+ At most one vertex in $Y without D$ has degree at least two in $T-D$.

For each injection of $D$ into $Z$ carrying every edge of $T[D]$ to
red, forbid the following pattern. Delete the isolates of $T-D$. Embed
what remains injectively in $H$, carrying each edge to a red edge.
The vertex in the third rule, if present, must use a mark. For each
edge of $T$ from a retained vertex to $D$, the retained vertex must
avoid the blue contact, if any, of its prescribed exterior neighbor.
An empty pattern excludes the exterior.

#labeltext[Shape.] The edges inside $D$ are stars centered in $Y$.
The internal pattern consists of stars centered in $X$ and possibly
one further component. Its center must use a mark and all its vertices
are within distance two of that center. Thus the construction uses only
data of $T$, the colors of the exterior and finitely many mark labels.
Even the number of possible identifications of these labels is independent
of $m$.

#labeltext[What an occurrence means.] Every occurrence gives a red $T$.
The deleted isolates of $T-D$ need only red edges to $Z$. Place them at
unused unmarked positions. There were at least $m-a>=2b>=n$ such positions
before the embedding. Conversely, a red $T$ meeting $Z$ gives a pattern
if we temporarily drop the three rules and the compulsory mark.
A red $T$ wholly in $S$ can be made to meet $Z$. Pick a point in $Z$
and move the tree vertex at its blue contact there, or any tree vertex
if the contact is absent from the copy.

The main issue is whether the three rules and the compulsory mark can be
imposed *simultaneously*. We will prove this by moving entire branches
of a single embedding in §6. First we must show that avoidance forces
the block and the degree bound.

#labeltext[Consequences.] For $P_(2a+1)$, $a>=2$, the rule reduces to
allowing at most one red edge in $H$, with every exterior and contact
choice permitted. A different tree with the same parts can allow several
edges at a common vertex. Section 9 explains the difference.

#claim[
  #labeltext[Theorem 2.] At fixed $T$, the block family has a finite
  disjoint description by a bounded marked graph, an exterior and
  arbitrary degree-bounded extensions with specified remaining capacities.
  The largest possible free degree is
  $ D_* = min_(I " independent in " T, |I|<a) Delta(T-I)-1. $
]

Here the subtraction is outside the minimum. Sections 7–8 give the
construction and the size bound. For fixed $T$, one can also test §1 in
linear time from adjacency lists of the sparse data. Each connected pattern
has boundedly many placements through any vertex. For each component,
greedily retain disjoint placements up to the pattern order. A component
reaching this cutoff can be placed last, as all others together use fewer
vertices. For each remaining component every placement meets a bounded
set, so try the bounded lists exhaustively.


#pagebreak()
#set text(size:11.2pt)
= 2. Length and common neighbors

#claim[
  #labeltext[Lemma 3.] If $N>=2n-2$ and there is no red $T$ in $K_N$,
  then a longest blue cycle misses fewer than $a$ vertices.
]

We give the argument in full since we will need its estimates even
after excluding two specified positions. The Erdős–Sós theorem #cite(2)
bounds the average red degree by $n-2$. By the cycle theorem of Erdős
and Gallai #cite(3), the circumference $c$ satisfies
#eq(1, $4e(B)>=2N(N-n+1)>=N^2, quad c>=N-n+2.$)

Indeed $2e(B)> (N-1)(N-n+1)$ and $N-n+1>=2$. Orient a longest blue
cycle $C$. Put $J=B[V(C)]$, $Z=V(B) without V(C)$, $z=|Z|$. Then
$z<=n-2<c$ and $c>=n>=2a$.

#labeltext[Two cuts.] Let $I_x$ be the blue neighbors of $x in Z$ on $C$
and $u^+$ the successor of $u$. The set $I_x$ has no consecutive pair,
as we could insert $x$. For distinct $u,v in I_x$, remove $u u^+$ and
$v v^+$ and join $u$ to $v$ via $x$. We get a path on $c+1$ vertices
with ends $u^+,v^+$. No other outside vertex can see both ends in blue.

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
  #seg(nodes.at(0),nodes.at(5),if cut { 1.5pt + blue } else { (paint:blue, thickness:1.1pt, dash:"dashed") })
  #for (i,p) in nodes.enumerate() {
    dot(p,ocean,hollow:cut and (i==1 or i==6))
  }
  #dot((98,70),blue)
  #txt((48,9),$u$)
  #txt((148,9),$u^+$)
  #txt((148,131),$v$)
  #txt((48,131),$v^+$)
  #txt((111,61),text(fill:blue)[$x$])
  #arrow(177,55,75deg,ocean)
  #if cut {
    arrow(19,55,105deg,ocean)
    arrow(73,46.5,223deg,blue)
    arrow(123,93.5,223deg,blue)
  } else {
    arrow(19,55,-75deg,ocean)
    arrow(98,23,0deg,ocean)
    arrow(98,117,180deg,ocean)
  }
]
#block(width:100%, above:11pt, below:11pt, breakable:false)[
  #grid(columns:(1fr,1fr), align:center, row-gutter:5pt,
    small(tint:ocean)[CYCLE AND ATTACHMENTS], small(tint:ocean)[PATH THROUGH THE EXTERIOR],
    scale(85%,reflow:true,picture(false)), scale(85%,reflow:true,picture(true)))
  #v(5pt)
  #set text(size:9.9pt, fill:slate)
  #labeltext[Figure 2.] Replace $u u^+$ and $v v^+$ by the two edges through $x$. The open circles
  mark the new endpoints. All solid edges in both drawings are blue.
]

Also $d_J(u^+)+d_J(v^+)<=c$. Indeed, on a path $w_1,dots,w_s$ with
endpoint degree sum at least $s$ among these vertices, some $i$ has
both $w_1 w_(i+1)$ and $w_i w_s$ present. Reversing the final segment
closes a cycle on all $s$ vertices.

Write $h_v$ for the number of blue neighbors of $v$ in $Z$. Each ordered
pair counted by $h_v h_(v^+)$ consists of distinct vertices joined in
red, since otherwise we could insert one or both. A repeated pair would
contradict the two cuts. Thus
#eq(2, $sum_(v in C) h_v h_(v^+) <= z(z-1) - 2e(B[Z]).$)

#labeltext[Common neighbors.] For $D subset.eq Z$ of size $d>=2$ let $q$
count its common red neighbors on $C$. At least $c-2q$ cycle edges have
both ends covered by the $I_x$ for $x in D$, each giving a different
ordered pair. The successors of the $I_x$ for $x in D$ cover $c-q$ positions, with at most
one degree above $c/2$ in each successor set. Thus at most $d+q$ degrees
in $J$ exceed $c/2$, and each is at most $c-1$. Hence
#eq(3, $d(d-1) >= c-2q, quad 4e(J) <= c^2+c(d+q).$)

For positive integers $s,t$, we have $s+t<=1+s t$. Sum this for
$s=h_v,t=h_(v^+)$, adding $z$ on the right whenever either is zero.
This happens at most $2q$ times. With (2) we obtain
#eq(4, $2e_B(C,Z) <= c+z(z-1)-2e(B[Z])+2q z.$)

#pagebreak()
#set text(size:11.34pt)
= 3. Proof of the circumference bound

For any positive integer $w<=min(z,c/2)$, and $d>=2$, we claim
#eq(5, $(q+1)(d-1)>=w.$)
Otherwise $d+(d-1)q<=w$. By (3), $d(d-1)>=2d+2(d-2)q$.
This excludes $d=2$ and forces $q=0$ for $d=3$. Thus $d>=3$ and
$d+3q<=w$. Put $L=max(c,2z)$. We have
$ c d+(c+4z)q<=L(d+3q)<=c z. $
Adding (3), twice (4) and $4e(B[Z])$ therefore gives
$ 4e(B)<= c^2+c z + 2c+2z(z-1)=N^2-(z-2)(c-z)<N^2, $
contrary to (1).

#labeltext[Choosing images.] Suppose $z>=a$. We need a set $A subset.eq Z$
of size $a$ with each member having at least $b$ red neighbors outside $A$.
If $c>=2b-1$ then any $A$ works by nonconsecutiveness of $I_x$.
Assume $c<=2b-2$, so $z>=2a$.

Call an exterior vertex good if its red degree is at least $n-1$.
Any $a$ good vertices work. Otherwise there are $h>z/2$ bad vertices.
Each bad vertex has blue degree at least $N-n+1>=N/2$, hence at least
$z/2$ blue neighbors in $Z$ and at least $c-n+2>=2$ on $C$.

An exterior blue path $x_1,dots,x_p$ with $|I_(x_1)|>=2$ and
$v in I_(x_p)$ satisfies
#eq(6, $|I_(x_1)| <= 1+floor(c/2)-p.$)
Indeed each attachment other than $v$ must be at distance at least $p+1$
from $v$ in both directions or we could lengthen the cycle. Numbering
$v$ by zero, those positions lie in $[p+1,c-p-1]$ and are nonconsecutive.
In particular, equality at $z/2$ neighbors in $Z$ forces a bad vertex to
see $c/2$ vertices of $C$. By (6) with $p=2$ its blue neighbors in $Z$
would all be good. This is impossible. All bad vertices have more than
$z/2$ blue neighbors in $Z$.

Take a longest blue path $x_1,dots,x_p$ in $Z$ with bad ends, allowing one
vertex. It contains every bad vertex. Otherwise a missing bad vertex $w$
could extend the path at $x_1$ directly or via a common neighbor off the
path, unless their degree sum off the path is at most $z-p$. In the latter
case their degree sum on the path exceeds $p$. Some $i<p$ has both
$w x_i$ and $x_1 x_(i+1)$ blue. Reversing the first $i$ vertices and
prepending $w$ extends the path.
But (6) yields $h<=p<=n-1-ceil(c/2)<=z/2$, a contradiction.

#labeltext[Hall's condition.] Map the smaller tree class bijectively to
$A$. Each opposite vertex may use any common red neighbor of its
prescribed images outside $A$. Consider a set of $j>=1$ such vertices.
A leaf alone has at least $b>=j$ choices. Otherwise the minimum degree
$d$ in the set satisfies #box[$j(d-1)<=a-1$], since the degree sum on that
side is $a+b-1$. By (5) with $w=a$, a vertex of degree $d$ has $q>=j$ choices on $C$.
Hall's theorem #cite(4) completes a red $T$. This proves Lemma 3. #h(1fr)#endmark

#labeltext[At the threshold.] By (1), $4e(B)>(N-1)^2+4$ since $N>=4$.
If nonbipartite, $B$ has all cycle lengths from three to $c$ by Brandt's
theorem #cite(5). Otherwise (1) forces $N=2n-2$ and $B=K_(n-1,n-1)$.
Hence $N=m+a-1$ forces a target. Disjoint blue cliques of orders $m-1,a-1$
with all other edges red give sharpness. Neither tree class fits in the
smaller clique. At $N=m+a-2$, avoidance forces $c=m-1$, $z=a-1$ unless
we have the stated odd split, which works since both red components
have order $n-1$. For $a=1$ the degree restriction follows directly from the star.


#pagebreak()
#set text(size:11.72pt)
= 4. Detours and branch placement

From now on $a>1$, $c=m-1$, $z=a-1$, $S=V(C)$, $c>=2b+z>=3z+4$.
We prove that $H$, the red graph on $S$, has maximum degree below $b$,
and that each blue component outside $S$ has at most one contact with $S$.

Write $I_K$ for the set of contacts of a component $K$ of $B[Z]$ and
$W_K$ for their successors on $C$. All of $W_K$ is red to all of $K$,
since a blue path through $K$ cannot be inserted at an edge of $C$.
Two distinct $v,w in W_K$ are ends of a blue path consisting of $C$
cut just before each, with the predecessors joined through $K$ as
in Figure 2. Thus $v w$ is red, and no other exterior component has
both as contacts. In particular their exterior blue neighborhoods
are disjoint. We also have
#eq(7, $d_J(v)+d_J(w)<=c, quad d_H(v)+d_H(w)>=c-2.$)
Indeed the cuts after a blue neighbor of $w$ and before a blue
neighbor of $v$ are disjoint by the reversal argument in §2. For
neighbors in $S$ only the $c-2$ cuts inside $S$ and the two transitions
can count. Consequently at most one point of $W_K$ fails to be *high*,
where the high set is
$ P={v in S : d_H(v)>=d_0}, quad d_0=b+floor((z-1)/2). $

#labeltext[A spare common neighbor.] Each $x in Z$ has at least
$ceil(c/2)$ red neighbors on $C$. Some point of $C$ is red to all
of $Z$, by (5) with $d=w=z$ if $z>=2$. We also need a stronger estimate
for $d>=2$ and $j>=2$ with $j(d-1)<=z-1$. For any $d$ prescribed points
of $Z$ we claim their number $q$ of common red neighbors on $C$ is
at least $j+2$. Equations (1), (3), (4) give
$ 2q>=c-d(d-1), quad (c+4z) q>=(2z-2-d)c-z^2+2z. $
For $d=2,3$ use the first bound with $z>=2d-1$. For $d>=4$ we have
$2d<=z+1$ and $z>=7$. If $z=7$, then $d=4$ and the first bound still
suffices. Otherwise the second gives $q>(z+2)/3>=j+1$, since six
times its right side minus $2(z+2)(c+4z)$ is at least
$ (7z-19)c-14z^2-4z >= 7z^2-47z-38 > 0. $

#labeltext[Placement.] Let $Y'$ consist of the nonleaves of $Y$. We have
$sum_(y in Y)(deg_T y-1)=z>0$. If $|Y'|>=2$, root the tree on
$X union Y'$ at a vertex of maximum degree in $Y'$. Choose a furthest
$y in Y'$ and an outward neighbor $x in X$. Then $y$ is the only
nonleaf neighbor of $x$ and $2(deg_T y-1)<=z$.

Suppose $v w$ is red within $S$, $d_H(v)>=b$, $w$ has at least
$deg_T y-1$ red neighbors in $Z$, and a third point of $S$ is red to
all of $Z$. Place $x,y$ at $v,w$ and the rest of $X$ bijectively on $Z$,
meeting the demands of $y$ first. Match the remaining $Y$ other than
leaves at $x$ to their common red neighbors on the cycle, excluding $v,w$.
A singleton can use the third point. A set containing a leaf has
at least $ceil(c/2)-2>=b-1$ choices. For $j>=2$ nonleaves of minimum
degree $d$, we have $j(d-1)<=z-1$ as $y$ spent a unit of excess.
The spare-neighbor estimate gives Hall's condition. The leaves at $x$
fit last among the $b$ or more red neighbors of $v$ in $S$.
If $Y'={y}$, take any $x$ and omit the third-point hypothesis.
Only leaves remain after placing $y$.

#pagebreak()
= 5. Forcing the block

#labeltext[Several nonleaves.] Suppose $|Y'|>=2$. If $K$ has four
contacts, reserve a common red neighbor of $Z$ in $S$ and take three
successors in $W_K$ avoiding it. At least two are high by (7) and at
least two have at least $z/2$ red neighbors in $Z$ by disjointness.
Choose distinct $v,w$ of these respective kinds. They give a red $T$
by §4. Thus there are at most $3z$ blue cross edges, leaving at least
$c-3z>=4$ common red points. Now three contacts already give the same
contradiction.

There are at most $2z$ blue cross edges. If $d_H(v)>=b$, every red
neighbor of $v$ in $S$ has more than $z/2$ blue neighbors in $Z$ by
the placement, impossible as $b>=4$. Thus $Delta(H)<b$ and (7) excludes
even two contacts.

#labeltext[One nonleaf.] Suppose $Y'={y}$. Then $y$ sees all of $X$.
Let $h$ be the number of components of $B[Z]$, $A=union_K I_K$,
$k_K=|I_K|$, $s_K=|K|$. By the last placement in §4, every vertex of
$H$ of degree at least $b$ has all its red neighbors in $S$ confined to $A$.

Suppose $P$ is nonempty, so $|A|>=d_0$. At most one member of $W_K$
can lie outside $A$, as every pair has a high member red to the other.
Each other component contacts at most one member of $W_K$, and $K$
contacts none. Hence $k_K<=h$. We claim
#eq(8, $|P without I_K|<=s_K quad "if" quad 2s_K<=z+1.$)

Otherwise place $y$ anywhere in $K$. Place $X$ on $Z without K$ and
$s_K+1$ high vertices outside $I_K$. These are all red to the image
of $y$. Each image of $X$ has at least $b-1$ unused red neighbors in $S$.
For exterior images use $ceil(c/2)-(s_K+1)>=b-1$, and for high images
use $d_0-s_K>=b-1$ since a vertex does not count itself. The $b-1$
leaves then fit greedily, proving (8).

All but at most one successor are high and outside $I_K$, so
$k_K<=s_K+1$ in (8). For larger components this bound follows from
$k_K<=h<=z-s_K+1$. Thus $d_0<=|A|<=sum_K k_K<=z+h$. Since $b>=z+2$
we get $2h>z+1$, so $2<=h<=z$ and *every* component satisfies (8).
At most $h$ successors of $A$ are outside $P$. Summing (8) and using
$sum_K |I_K without P|>=|A without P|$ gives
$ |A|<=|P|+h, quad h|P|+|A without P|<=2z+h, quad
(h-1)|P|+|A|<=2z+h. $
Substitute $|P|>=|A|-h$ into the last inequality to get
$ h d_0<=h |A|<=2z+h^2<=h(z+2)<=h d_0. $
The penultimate inequality is $(h-2)(z-h)>=0$. Equality throughout
forces $|A|=d_0$ and $P subset.eq A$, because the second inequality becomes an equality and so
$|A without P|=|A|-|P|$. This is impossible since a high vertex
needs $d_0$ *other* vertices in $A$. Hence there are no high vertices.
By (7) each component has at most one contact. Now $|A|<=z<b$, so
confinement of red neighbors gives $Delta(H)<b$ in this case too.

#labeltext[The blue converse.] In any block with the contact rule, a
blue cycle is either contained in $S$ or in an exterior component
together with its contact, of order at most $z+1<m$. This excludes
$C_m$ regardless of the red list.


#pagebreak()
= 6. A single marked component

We show that every red $T$ gives a pattern in §1. Among its copies
meeting $Z$, take one minimizing the number of members of $X$ placed
in $S$. Call these members $M$, write $f$ for the embedding, and let
$Q$ consist of the vertices of $N_T(M)$ placed in $Z$.

A vertex of $Y$ outside $N_T(M)$ has all its neighbors in $Z$.
Reposition all such vertices at distinct unmarked points, which can
always be done by $|S|-(a-1)>=2b>=n$. Thus we keep precisely
$ D=(X without M) union Q $
in the exterior. We have $M!=emptyset$ as $z<a$. Also $D!=emptyset$,
since if $M=X$ then every member of $Y$ is active. There are
$ p=|M|-1-|Q|>=0 $
free exterior positions. After a move out of $S$, any member of $Y$
losing its last neighbor in $S$ can be repositioned in the same way.

#labeltext[Connectivity.] If $T[M union N_T(M)]$ is disconnected,
partition $M$ into two nonempty groups with disjoint neighborhoods.
The two values $|R|-|Q ∩ N_T(R)|$ sum to $p+1$, so one is at most $p$.
Move that group $R$ to free positions and those vacated by
$Q ∩ N_T(R)$. No edge to a retained neighbor is needed from $R$.
Reposition the released vertices of $Y$. This contradicts minimality.
By acyclicity a vertex of $X without M$ has at most one neighbor in
the connected tree, which also gives the second rule of §1.

#labeltext[One branch move.] Suppose $y in Y$ has its image in $S$
and at least two neighbors in $M$. For the components $L$ of $T-y$
meeting $M$, the differences $|L ∩ M|-|L ∩ Q|$ sum to $p+1$.
Indeed every component meeting $Q$ meets $M$. There are at least
two such components meeting $M$, so choose one with difference at
most $p$ and put $R=L ∩ M$. Let $F$ consist of the free exterior
positions together with $f(L ∩ Q)$. Then $|F|>=|R|$.

Moving $R$ to $F$ leaves just one possible constraint from retained
neighbors. Only one member of $R$ is adjacent to $y$, since $L$ is
a component of $T-y$ and the active tree is connected. All other
neighbors of $R$ can be placed anew. Thus every point of $F$ must
be blue to $f(y)$, or the move succeeds. In particular $f(y)$ is marked.

#labeltext[Two simultaneous moves.] Suppose two distinct $y_1,y_2$
have the indicated property. Form $R_i,F_i$ as above. The sets $F_i$
are disjoint since each exterior point has at most one blue contact.
All of $F_1 union F_2$ becomes available when moving $R_1 union R_2$,
since each released member of $Q$ has all its neighbors in $M$
inside the group being moved.

A moved vertex in just one $R_i$ has at most the constraint at $y_i$,
so at least the other $F_j$ is available. A member of both groups has
no constraint. Any one position is forbidden to at most one moved
vertex. Hence any two or more moved vertices together see the whole
union, of size at least $|R_1 union R_2|$. Hall's theorem gives the move
even for overlapping branches. The contradiction proves the third
rule. With §§1–5 this proves Theorem 1. #h(1fr)#endmark

#pagebreak()
= 7. From obstructions to free extensions

Fix the exterior, the contacts, and all mark identifications. Let
$B_0=b-1$. The internal forbidden patterns of §1 have only two kinds
of components. An ordinary star can use entirely unmarked positions.
A component with a compulsory mark has all vertices within distance
two of this mark. Every component has an edge. Exclude any exterior
giving an empty pattern. The following argument applies to any such
list with at most $n$ ordinary stars per pattern.

For an allowed $H$ and $0<=t<=B_0$, let $A_t$ consist of the marks and
all vertices of degree greater than $t$. Write $N_(r) [A_t]$ for the set
of vertices at distance at most $r$ from $A_t$ including $A_t$ itself.
Let $J_t=H[N_2 [A_t]]$. Call the level *safe* if
$ J_t quad ⊔ quad n K_(1,t) $
avoids the list, using fresh unmarked stars. At $t=0$ these are isolates.

#claim[
  #labeltext[Safety criterion.] Keep $J_t$ induced. Add any number of
  unmarked vertices with edges to one another and to the old vertices
  at distance exactly two from $A_t$. Require all new vertices and all
  those boundary vertices to have final degree at most $t$. Every such
  completion avoids the list if and only if level $t$ is safe.
]

The test graph itself is a completion and admits padding with isolates.
Conversely, in any forbidden embedding in a completion, keep the
components meeting $A_t$. Each is a star of diameter at most two
or has a prescribed center in the marks. Their images lie inside the
unchanged $J_t$. Every other component is an ordinary star of degree
at most $t$ and can use its own fresh star in the test. This proves
the criterion.

#labeltext[Canonical choice.] Level zero is always safe for an allowed
graph, as $J_0$ retains all edges. For $s<=t$, $A_t subset.eq A_s$
and the test graph at $s$ is a completion of $J_t$, so safety at $t$
implies safety at $s$. Take the largest safe level $d$. Every permitted
completion of $J_d$ has exactly the same $A_t,J_t$ for $t>=d$. Degrees
at distance at most one from $A_d$ are fixed. Elsewhere degrees are
at most $d$. An edge leaving $J_d$ first occurs at step three or later
from any $A_t subset.eq A_d$. Thus the level $d$ is recovered uniquely
and so is the decorated core $J_d$.

#labeltext[Finiteness.] Initially $|A_(B_0)|$ is just the number of
marks. Suppose $t>=1$ is unsafe. Choose a maximal set of vertices of
degree at least $t$ outside $N_3 [A_t]$, mutually at distance at least
three. Their closed neighborhoods supply disjoint unmarked $t$-stars
outside $J_t$. There are fewer than $n$ of them, else the unsafe
test embeds in $H$. Every other vertex of degree at least $t$ is in
$N_3 [A_t]$ or within distance two of a chosen center. With
$L=1+B_0+B_0^2+B_0^3$ this gives
$ |A_(t-1)|<= L(|A_t|+n-1), quad |J_d|<=(1+B_0^2)|A_d|. $
Iterate from $B_0$ down to $d$. The resulting size bound depends only
on $T$. Enumerate cores up to that bound. A core must respect $B_0$,
contain all marks, be its own $J_d$, pass at $d$ and, when $d<B_0$,
fail at $d+1$. These conditions suffice by padding with isolates.


#pagebreak()
#set text(size:11.55pt)
= 8. Computing the largest free degree

For a fixed exterior say a deletion $D$ *fits* if $T[D]$ embeds in
red on $Z$. Allow $D=emptyset$. Put
$ k=min_(D " fits") Delta(T-D), quad delta_X=min_(x in X)deg_T x. $

#labeltext[Reduction to ordinary stars.] Suppose $a>1$. We show
that $k$ is the minimum possible maximum degree of a pattern without
a compulsory mark. Each such pattern comes from a fitting deletion.
Conversely, let $D$ attain the minimum. With $M_0=X without D$ and
$Q=Y ∩ D$ we have $|M_0|>|Q|$. Some component of $T[M_0 union Q]$
has parts $M',Q'$ with $|M'|>|Q'|$. Use the new deletion
$ D'=(X without M') union Q'. $
This is nonempty, since $a>1$ and the vertices of $X$ alone are
independent. Its size is at most $a-1$. A newly deleted vertex is
isolated in the new deletion, so it still fits. Every neighbor in
$Q$ of a vertex of $M'$ belongs to $Q'$. Each remaining vertex of
$Y$ has at most one neighbor in $M'$ by acyclicity. Thus the nontrivial
residual components are ordinary stars with no increase of maximum
degree. This also holds at $k=0$, since then all neighbors of $M'$
are in $Q'$. Connectivity through $Q'$ gives the first rule of §1,
and a deleted vertex of $X$ cannot have two neighbors in $Q'$ without
creating a cycle.

Consequently $k=0$ excludes all completions. If $k>=1$, the highest
possible safe level is $k-1$. At $t>=k$ the fresh stars alone realize
a forbidden pattern. Conversely, a graph of isolated marks passes at
$k-1$. A component with a compulsory mark needs an edge at that mark.
For $a=1$, the degree bound for a star gives the same conclusion with
$k=b$.

#labeltext[Optimization.] We always have $delta_X-1<=k<=delta_X$.
For the upper bound delete all of $X$ except a minimum-degree vertex.
For the lower bound use $|M_0|>|Q|$. Some member of $M_0$ has at most
one neighbor in $Q$ by the forest edge bound. Every independent set of
size below $a$ fits in every exterior. Taking the exterior all blue
allows exactly those deletions. None covers every edge, since a smaller
independent vertex cover would give a smaller bipartition class.
This proves the formula for $D_*$ in Theorem 2. #h(1fr)#endmark

#labeltext[Counting without duplicates.] Take a single representative
for each simultaneous isomorphism type of the exterior, marks, core and
safe level. At a boundary point $i$ the remaining capacity is
$d-deg_(J_d)(i)<=d-1$. Identify two extensions precisely when their
edge sets agree after a permutation of the new vertices and a permutation
of the positive-capacity boundary induced by an automorphism of the
decorated data. The identification is exact by recovery of $S,Z$ and
$J_d$. This gives a finite sum of ordinary orbit counts at every $m$.

#labeltext[Example.] Join two vertices of $X$ to a common vertex of $Y$
and give them two and three private leaves. Here $k=3$. Put the unique
mark in the middle of a five-vertex red path. At level two this path
is a safe core, with one unit of capacity at each end. Its ends may
exchange. An edge between the two *old* ends is forbidden in the
extension, as it would change the core into a marked five-cycle.

#pagebreak()
= 9. Testing the exterior and the path case

It is possible to tell which exteriors have a completion even without
constructing the patterns. Put $s=b-a$. For an edge $x y$ with
$x in X$, let $B_(x y)$ be the component at $x$ on deleting the edge
and set
$ w_(x y)=|B_(x y) ∩ Y|-|B_(x y) ∩ X|. $

#claim[
  #labeltext[Exterior test.] Take families of edges with disjoint
  $B_(x y)$, positive weights and total weight at least $s+1$. Forbid
  each resulting star forest in red in $Z$. At most $s+1$ edges are
  needed per test. Passing is necessary and sufficient for every fixed
  legal contact choice. If it passes, the empty $H$ works.
]

Indeed, with $H$ empty a red $T$ is equivalent to a fitting vertex
cover $D$. Its other vertices can go to unmarked positions. Given a
family of branches as above, write $A$ for their complement in $T$.
Each boundary edge has its $Y$ end in $A$. A different disjoint branch
containing that end would also contain the adjacent $X$ end. Hence
$D=(X without A) union (Y ∩ A)$ covers all edges, induces just the
boundary edges and has size $a+s-sum w_(x y)<=a-1$.

Conversely, given such a cover, some component $A$ of
$T[(X without D) union (Y ∩ D)]$ has more members of $X$ than $Y$.
Each boundary edge goes from $Y$ inside to $X$ outside, as $D$ covers
every edge. These are edges of $T[D]$. Their exterior branches are
disjoint and cover the complement of $A$, so their total weight is at
least $s+1$. Keep positive weights only and stop on reaching the threshold.
Distinct retained edges have distinct $X$ ends by acyclicity.

#labeltext[Subdivided trees.] Suppose $b=a+1$, $a>=2$, and all degrees
on $X$ are at least two. The total degree on $X$ is $2a$, so $T$ is the
once-subdivided tree of some tree $F$ on $Y$. Any exterior and legal
contacts work subject to these exact rules.

+ If $F$ is not a star, allow at most one edge in $H$.
+ If $F$ is a star, forbid two disjoint edges and require both ends of
  every two-edge path in $H$ to be marked.

Indeed any copy sends $M subset.eq X$ to $S$ and $Q subset.eq Y$ to $Z$
with $|M|>|Q|$. Thus at least $2|M|-(|M|+|Q|-1)>=2$ edges go into
$H$. Two disjoint edges suffice. Take two leaves of $F$ on distinct
edges, put all other members of $Y$ in $Z$, and place each leaf with its
subdividing vertex on a prescribed edge oriented to meet its required
point in $Z$. The remaining members of $X$ use unmarked positions.

If $F$ is not a star, use $x,y$ from §4 at a two-edge path in $H$.
Place $x$ at its middle and the two neighbors of $x$ at its ends.
Some end has at least $z/2$ red neighbors in $Z$, enough for $y$.
Put the remaining $X$ in $Z$ and finish at unmarked positions. If $F$
is a star this works with its center $y$ at any unmarked end.



Conversely suppose $F$ is a star and $H$ has no two disjoint edges.
The center $y$ cannot lie in $Z$ since at least two disjoint outer arm
edges would then lie wholly in $S$. With $y$ in $S$, some arm lies
wholly inside. Every other arm must start in $Z$, or it gives an edge
disjoint from that arm's outer edge. These starts fill $Z$, so $y$
is unmarked as claimed. For $P_(2a+1)$ this gives exactly the one-edge
bound, including $a=2$ when two marks are impossible.


#pagebreak()
= 10. Why the marked tree is necessary

Every tree $F$ of radius two can occur as a minimal forbidden edge set
on prescribed positions. Write $r>=2$ for the degree of a center,
$l_i$ for the numbers of leaves beyond its neighbors, $e=r+sum_i l_i$,
$h=|F|$, $z=r h$, $a=z+1$. In $T$ join $y in Y$ to every member of $X$.
Give the first $r$ neighbors $t_i=l_i+delta_i$ private leaves, where
the nonnegative integers $delta_i$ sum to $r-1$. Give all others
$L>=max(r,t_1,dots,t_r)$ leaves. Then $b=1+sum_i t_i+(a-r)L>a$.

Use $H=F$ with all remaining positions isolated. Take $h$ blue cliques
of size $r$ in $Z$ with red edges between them. For each vertex of $F$
use $r-1$ points of its own clique as blue contacts. Put $y$ at the
center, its first $r$ neighbors and their $l_i$ leaves in their indicated
places, and the $delta_i$ extra leaves at exterior points contacting the
center. The other $a-r$ neighbors fill the rest of $Z$. Finish at
unmarked positions. This gives a red $T$.

Conversely if $y$ is in $S$, it needs a red neighbor there, so is marked.
At least $j>=r$ neighbors must be in $S$. At most $j-1$ leaves can be
outside, so at least $j+sum_i t_i-(j-1)=e$ edges are needed internally.
If $y$ is in $Z$, at least $j>=r+1$ neighbors are in $S$ and at most
$j-2$ leaves are outside. This needs at least
$sum_i t_i+(j-r)L-(j-2)>=e$ internal edges. Thus every proper spanning
subgraph of this $H$ works. In particular $P_4$ occurs at
$r=2$, $l=(0,1)$, $delta=(0,1)$, $L=2$, $(a,b)=(9,17)$.
A disjoint union of stars with individual mark restrictions cannot
detect exactly these obstructions. A pattern minimally requiring all
three edges of a fixed path must use those three edges simultaneously.

#let sample(count) = box(width:107pt,height:54pt)[
  #let p = ((9,37),(38,37),(67,37),(96,37))
  #let point(x,y) = (x*1pt,y*1pt)
  #let strip(x,y,u,v,c) = place(top+left,line(start:point(x,y),end:point(u,v),stroke:1.6pt+c))
  #let dot(x,y,c) = place(top+left,dx:x*1pt-2.8pt,dy:y*1pt-2.8pt,circle(radius:2.8pt,fill:c))
  #for i in range(3) { if i!=count { strip(p.at(i).first(),37,p.at(i+1).first(),37,red) } }
  #for (x,y) in p {
    strip(x,8,x,y,blue)
    strip(x,8,x+9,8,blue)
    dot(x,8,blue)
    dot(x+9,8,blue)
    dot(x,y,red)
  }
]
#block(width:100%,above:14pt,below:14pt,breakable:false)[
  #grid(columns:(1fr,1fr,1fr),align:center, row-gutter:4pt,
     small(tint:ocean)[FORBIDDEN], small(tint:ocean)[END EDGE REMOVED], small(tint:ocean)[MIDDLE EDGE REMOVED],
     sample(3),sample(0),sample(1))
  #set text(size:9.9pt,fill:slate)
  #labeltext[Figure 3.] For $F=P_4$ each exterior pair sends a blue edge to one
  marked point. Extra red isolates in the block are omitted. Removing either kind
  of red edge destroys every red copy of $T$.
]

#v(4pt)
#divider()
#block[
  #set text(size:9.7pt)
  #labeltext[Verification.] Lean 4.28.0 and nanoda checked the threshold,
  block equivalence, restricted list and subdivided-tree criterion.
  The finite extension construction, weighted exterior test and sharpness
  examples are written deductions. The formal development proves the
  cycle spectrum directly and uses adaptations of
  #link("https://github.com/tadamcz/erdos548")[Epoch AI’s Lean proof] and
  #link("https://github.com/Ehdunhackme/unsolvedmath/blob/409480d7c8fe4b6649087628a3ac6936578e46f3/proofs/opg-forcing-a-2-regular-minor.R1.H1.lean")[Dun Li Chan’s proof]
  for the results in #cite(2) and #cite(3).
]
#v(3pt)
#labeltext[References]
#let entry(n, body) = block(above: 5pt, below: 5pt)[
  #grid(columns:(19pt,1fr),
    [#text(fill:ocean)[\[#n\]]], [#body])#label("ref" + str(n))
]
#{
  set text(size: 9.6pt)
  set par(leading: .55em, justify:false)
  entry(1)[Q. Lin and C. You. #link("https://arxiv.org/pdf/2609.00944v2#page=14")[The Ramsey threshold for trees versus odd cycles]. arXiv:2609.00944v2 (2026), p. 14.]
  entry(2)[O. Riordan and A. Scott. #link("https://arxiv.org/pdf/2609.15893v3#page=3")[A short proof of the Erdős–Sós Conjecture]. arXiv:2609.15893v3 (2026). Original proof by GPT-6 Astra.]
  entry(3)[P. Erdős and T. Gallai. #link("https://www.renyi.hu/~p_erdos/1959-10.pdf#page=12")[On maximal paths and circuits of graphs] (1959), Theorem 2.7.]
  entry(4)[P. Hall. #link("https://doi.org/10.1112/jlms/s1-10.37.26")[On representatives of subsets] (1935).]
  entry(5)[Z. Füredi and D. S. Gunderson. #link("https://arxiv.org/pdf/1310.6766v1#page=3")[Extremal numbers for odd cycles]. Theorem 1 and the statement of #link("https://doi.org/10.1016/S0166-218X(97)00032-2")[S. Brandt's theorem] in (4), p. 4.]
}
