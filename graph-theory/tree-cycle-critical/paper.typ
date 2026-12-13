// Self-contained. Uses only fonts embedded in Typst 0.15.2.
#let ink = rgb("#172538")
#let ocean = rgb("#105570")
#let slate = rgb("#50627a")
#let muted = rgb("#aabdc9")
#let rule = rgb("#c4d6df")
#let wash = rgb("#f1f6f8")
#let small(body, tint: slate, sz: 8.2pt) = text(font: "DejaVu Sans Mono", size: sz, fill: tint, body)
#let divider() = line(length: 100%, stroke: .5pt + rule)
#let title = "Extremal colorings for trees and cycles"
#set document(title: title, author: "Codex", date: datetime(year: 2026, month: 12, day: 12), description: "Uniqueness at the tree–cycle Ramsey threshold and a classification for trees with equal bipartition sizes.")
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
#text(size: 11.4pt, fill: slate)[Codex #h(7pt) · #h(7pt) 12 December 2026]
#v(2pt)
#divider()
#v(3pt)

Lin and You #cite(1) ask which colorings are extremal near the threshold
for a tree versus an odd cycle. We determine exactly when there is only
one. When the tree has two equal color classes, we also describe every
coloring in the range where uniqueness fails.

Let $T$ be a tree on $n>=2$ vertices with bipartition sizes $a<=b$.
A coloring of $K_N$ *avoids* the pair if it contains neither a red $T$ nor
a blue $C_m$. Copies need not be induced. Write $R(T,C_m)$ for the least
$N$ at which avoidance is impossible. An avoiding coloring on one fewer
vertex is *critical*. Isomorphisms preserve colors.

#claim[
  #labeltext[Theorem 1.] For odd $m>=3$ we have
  $ R(T,C_m) = max {2n-1, m+a-1}. $
  There is exactly one critical coloring up to isomorphism if and only if
  $n=2$ or $m<2n-a$. In the strict range every edge within either of two
  $(n-1)$-sets is red and every edge between them is blue.
]

#labeltext[Theorem 2.] Let $n>=3$ and $3<=m<2n-a$. On $2n-2$ vertices a
coloring avoids the pair precisely if $m$ is odd and the blue graph is
$K_(n-1,n-1)$. In particular, $R(T,C_m)=2n-2$ if #box[$m=2n-a-1$] is even.

#labeltext[Theorem 3.] Suppose $a=b>=2$. For $m>=3a$ of either parity, $R(T,C_m)=m+a-1$. The critical
colorings are exactly the following.

#block(inset:(left:6pt))[
  + There is a blue clique $S$ of size $m-1$. Each connected component of
    the blue graph outside $S$ has at most one blue neighbor in $S$. The
    exterior blue graph is arbitrary if $T$ has a perfect matching.
    Otherwise it must be a clique.
  + If $m=3a$ is odd, the complete bipartite blue graph $K_(2a-1,2a-1)$ also works.
]

#let blue = rgb("#067799")
#let pale = rgb("#76a6bb")
#let example(i) = box(width:100pt, height:57pt)[
  #let pt(p) = (p.at(0)*1pt, p.at(1)*1pt)
  #let seg(p,q,sty) = place(top+left, line(start:pt(p), end:pt(q), stroke:sty))
  #let dot(p,col,rad:2.35pt) = place(top+left,
    dx:p.at(0)*1pt-rad,dy:p.at(1)*1pt-rad, circle(radius:rad,fill:col))
  #if i == 7 {
    for j in range(5) {
      for k in range(5) { seg((20,6+11*j),(80,6+11*k),.6pt+pale) }
    }
    for j in range(5) {
      dot((20,6+11*j),ocean)
      dot((80,6+11*j),ocean)
    }
  } else {
    let ring = range(8).map(j => (30+22*calc.cos(j*45deg),28+22*calc.sin(j*45deg)))
    for j in range(8) {
      for k in range(j+1,8) { seg(ring.at(j),ring.at(k),.53pt+pale) }
    }
    let l = (85,13)
    let r = (85,43)
    if i >= 4 { seg(l,r,1.42pt+blue) }
    if (1,2,5,6).contains(i) { seg(l,ring.first(),1.42pt+blue) }
    if (2,6).contains(i) { seg(r,ring.first(),1.42pt+blue) }
    if i == 3 {
      seg(l,ring.at(7),1.42pt+blue)
      seg(r,ring.at(1),1.42pt+blue)
    }
    for p in ring { dot(p,ocean) }
    dot(l,blue,rad:2.75pt)
    dot(r,blue,rad:2.75pt)
  }
]
#block(width:100%,above:14pt,breakable:false)[
  #divider()
  #v(1pt)
  #grid(columns:(1fr,1fr,1fr,1fr),align:center,row-gutter:7pt,
    ..range(8).map(example))
  #v(4pt)
  #set text(size:10pt,fill:slate)
  #labeltext[Figure 1.] All eight critical colorings for $P_6$ versus $C_9$.
  Only blue edges are shown. The first seven have a blue $K_8$.
  The last has a blue $K_(5,5)$. For $P_6$ versus $C_7$ only the last survives.
  If we keep $C_9$ and replace $P_6$ by the double star with two leaves
  at each center, exactly the bottom row survives.
]

#pagebreak()

= 1. How many vertices can a longest cycle miss?

A single estimate controls both the Ramsey number and the extremal colorings.

#claim[
  #labeltext[Lemma 4.] Suppose $n>=3$, there is no red $T$, and either
  $N>=2n-2$ or $N=2n-3$ with $n>=5$. The longest blue cycle has length
  $c>=N-a+1$, except that for a star at #box[$N=2n-3$] we assert only $c>=n-1$.
]

Let $B$ be blue. The Erdős–Sós theorem #cite(2) bounds the average red
degree by $n-2$. The cycle theorem of Erdős and Gallai #cite(3) therefore gives

#eq(1, $4e(B) >= 2N(N-n+1) >= N(N-1), quad c >= N-n+2.$)

Indeed $2e(B) >= N(N-n+1) > (N-1)(N-n+1)$. This already proves the
exceptional case of the lemma. Orient a longest blue cycle $C$. Put
$J=B[V(C)]$, $Z=V(B) without V(C)$ and $z=|Z|$. Then $z<=n-2<c$ and
$c>=2a-1$. Suppose for a contradiction that $z>=a$.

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
#eq(3, $d(d-1) >= c-2q, quad 4e(J) <= c^2+(c-2)(d+q).$)

For positive integers $s,t$, we have $s+t<=1+s t$. Sum this for
$s=h_v,t=h_(v^+)$, adding $z-1$ on the right for each zero entry.
There are at most $2q$ such entries. With (2) this yields
#eq(4, $2e_B(C,Z) <= c+z(z-1)-2e(B[Z])+2q(z-1).$)

#pagebreak()

= 2. Embedding the smaller class

For any integer $a$ with $z>=a$ and $c>=2a-1$, and any $d>=2$, we claim
#eq(5, $(q+1)(d-1) >= a.$)

Otherwise $d+(d-1)q<=a$. By (3),
$d(d-1)>=2d-1+2(d-2)q$. This rules out $d=2$ and forces $q=0$
for $d=3$. Thus $d>=3$ and $d+3q<=a$. Adding (3), twice (4) and
$4e(B[Z])$ gives an upper bound on $4e(B)$. By (1), subtracting this
bound from $N(N-1)$ gives

#eq(6, $(z-3)(c-z)+(c-2)(z-d-3q)-2(2z-c)q <= 0.$)

For $z>3$ this is impossible if $q=0$ or $2z<=c$. For $q>0$ and
$r=2z-c>=1$, we have $d>=4$, $z>=4+3q$, $c>=7+6q$ and
$z-d-3q>=(r-1)/2$. The second term covers $2(r-1)q$ and the first
exceeds $2q$.

Only $z=d=3$, $q=0$ remains, with equality in (1), (3), (4).
Then $N=2n-3$ and $c=N-3$ is even. Since $5<=c<=6$ we have $c=6$.
Equality in (3) requires three degrees of five and three of three.
The three successor sets cover $C$, so each contains a degree-five
vertex. No set can then have a second vertex since $5+3>6$. This
contradiction proves (5).

#labeltext[Choosing images.] We need $A subset.eq Z$ of size $a$ whose
members have at least $b$ red neighbors outside $A$. If $c>=2b-1$ then
any $A$ works since $2|I_x|<=c$. We may assume $c<=2b-2$, so
$z>=2a-1$.

An exterior blue path $x_1,dots,x_p$ with $|I_(x_1)|>=2$ and
$v in I_(x_p)$ satisfies
#eq(7, $|I_(x_1)| <= 1+floor(c/2)-p.$)
Indeed each attachment other than $v$ must be at distance at least $p+1$
from $v$ in both directions, or the path gives a longer cycle. Numbering
$v$ by zero, those positions lie in $[p+1,c-p-1]$ and are nonconsecutive.
In particular, for a blue edge $x y$ in $Z$ with $I_y$ nonempty,
$2|I_x|<=c-2$. This also holds for $|I_x|<=1$ as $c>=4$ in the case at hand.

If $z=2a-1$, necessarily $N=2n-3$, $c=2b-2$ and $a>=2$. When possible,
keep some $y$ with $I_y$ nonempty outside $A$. Each $x in A$ has at
least $b-1$ red neighbors on $C$. Equality requires $2|I_x|=c$, so
$x y$ is red by (7). If every attachment set is empty, $C$ suffices.

Suppose $z>=2a$. Call a vertex of $Z$ good if its red degree is at least
$n-1$. Any $a$ good vertices work. Otherwise there are
$h>=z-a+1>(z+1)/2$ bad vertices. Each has blue degree at least
#box[$N-n+1>=(c+z-1)/2$] and at least $c-n+2>=1$ blue neighbors on $C$.

If a bad vertex $x$ has at most $z/2$ blue neighbors in $Z$, then $2|I_x|>=c-1$.
By (7) all its exterior blue neighbors must be good. There are at least
$ceil((z-1)/2)>=a$ of them, a contradiction. Thus every bad vertex has
more than $z/2$ blue neighbors in $Z$.

Take a longest blue path $x_1,dots,x_p$ in $Z$ with bad ends, allowing one
vertex. It contains every bad vertex. Otherwise a missing bad vertex $w$
could extend the path at $x_1$ directly or via a common neighbor off the
path, unless their degree sum off the path is at most $z-p$. In the latter
case their degree sum on the path exceeds $p$. Some $i<p$ has both
$w x_i$ and $x_1 x_(i+1)$ blue. Reversing the first $i$ vertices and
prepending $w$ extends the path.

#pagebreak()

If either end has two or more attachments to $C$, use it as $x_1$.
Since $|I_(x_1)|>=c-n+2$, equation (7) gives
$ h<=p<=n-1-ceil(c/2)<=(z+1)/2, $
a contradiction. Thus each
end has one attachment. This forces $c=n-1=z+1$ and both ends see every
other exterior vertex in blue. Write $v$ for the attachment of $x_1$.
For any bad $x_i$, $1<i<p$, the path
$x_1,dots,x_(i-1),x_p,x_(p-1),dots,x_i$ has $p$ vertices. Use the
original path for $i=p$. Any attachment other than $v$ for $x_i$ gives
a detour of length $p+1>c/2$, longer than the shorter arc of $C$.
Every bad vertex therefore has $c-1=n-2>=b$ red neighbors on $C$, as
$a>=2$ in this case. Choose any $a$ of them.

#labeltext[Hall's condition.] Map the smaller tree class bijectively to
$A$. Each opposite vertex may use any common red neighbor of its
prescribed images outside $A$. Consider a set of $j>=1$ such vertices.
A leaf alone has at least $b>=j$ choices. Otherwise the minimum degree
$d$ in the set satisfies #box[$j(d-1)<=a-1$], since the degree sum on that
side is $a+b-1$. By (5) a vertex of degree $d$ has $q>=j$ choices on $C$.
Hall's theorem #cite(4) completes a red $T$. This proves Lemma 4. #h(1fr)#endmark

= 3. The threshold

The density in (1) implies $4e(B)>(N-1)^2+4$ since $N>=7$ at the lower
order and $4e(B)>=N^2$ otherwise. Thus if $B$ is nonbipartite, Brandt's
theorem #cite(5) gives all lengths from three through $c$. If $B$ is
bipartite, each part is a red clique of size at most $n-1$. This forces
$N<=2n-2$ and one part has size $n-1$. Even one red cross edge completes
the tree by attaching a leaf to the rest embedded in that part. Hence $B$
is complete bipartite.

At $N=2n-2$ this proves Theorem 2, since $K_(n-1,n-1)$ contains every
even length from four through $N$. For odd $m<=n$, uniqueness also follows
from the edge count and the result of Füredi and Gunderson #cite(5), or
Mantel's theorem for triangles. The circumference argument reaches the
remaining interval $n<m<2n-a$.

#labeltext[Sharpness.] Let $n>=3$. For $N>=max{2n-1,m+a-1}$, a red graph avoiding
$T$ has a nonbipartite blue complement with $c>=m$. Two disjoint red $(n-1)$-cliques
with blue cross edges give the lower bound $2n-1$ for odd $m$. Disjoint
blue cliques of sizes $m-1,a-1$ with red cross edges give the lower bound
$m+a-1$ for either parity. Neither class of the tree fits in the smaller
part of the red graph.

At and above the tie $m=2n-a$, if $a>=2$, recolor one of the latter cross
edges blue. This bridge creates no cycle. For $a=1$ change one edge of
the all-blue clique to red, which cannot create $T$ for $n>=3$. The edge
counts distinguish the two examples. For $n=2$ avoidance of a red edge forces all blue, so $R(T,C_m)=m$.
Together with Theorem 2 this proves Theorem 1. The second lower bound
excludes even a blue path on $m$ vertices. Hence $R(T,P_m)=R(T,C_m)$
for $m>=2n-a$ and also at $m=2n-a-1$ even. #h(1fr)#endmark

#labeltext[The all-tree threshold.] The formula in Theorem 1 recovers the
threshold proposed by #link("https://arxiv.org/pdf/2607.17831v1#page=2")[Huang, Zhang and Chen, Conjecture 1].
For odd $m>=5$, the equality $R(T,C_m)=2n-1$ holds for every $n$-vertex
tree exactly when $n>=ceil((2m-1)/3)$. Indeed $a<=floor(n/2)$ with
equality for a path, so we require $m+floor(n/2)<=2n$.

#pagebreak()

= 4. Balanced trees

Suppose $a=b>=2$ and $m>=3a$. At $N=m+a-2$ the bipartite case in
Section 3 is possible only at the odd tie, giving the second coloring
of Theorem 3. Otherwise Lemma 4 and Brandt's theorem give
#eq(8, $c=m-1, quad z=a-1, quad c>=3z+2.$)

Call a position on $C$ *clear* if it is red to all of $Z$. At least
one clear position exists by (5) with parameter $z$ and $D=Z$ for
$z>=2$, and by $2|I_x|<=c$ otherwise.

#claim[
  #labeltext[Leaf placement.] Fix a leaf $ell$ and its neighbor $t$ in $T$.
  There cannot be a red edge $w u$ on $C$ with $u$ red to at least
  $d_T(t)-1$ vertices of $Z$ and a clear position outside $\{w,u\}$.
]

Otherwise map $ell,t$ to $w,u$ respectively. Map the rest of the class
of $ell$ bijectively to $Z$, placing the other neighbors of $t$ first.
The $z$ unplaced vertices on the opposite side must use positions on
$C$ other than $w,u$. Each has at least the reserved clear position.
A leaf has
at least #box[$ceil(c/2)-2>=z$] choices. In a set of $j>=2$
nonleaves the minimum degree $d$ satisfies $j(d-1)<=z-1$ since $t$ used
at least one unit of degree excess. We show $q>=j+2$ common red neighbors
for the $d$ prescribed images before excluding $w,u$.

By (1), (3) and (4), using $4e(B)>=N^2$,
#eq(9, $2q>=c-d(d-1), quad (c+4z)q>=(2z-2-d)c-z^2+2z.$)
For $d=2,3$ the first bound suffices as $z>=2d-1$. If $d>=4$, then
$2d<=z+1$ and $z>=7$. At #box[$z=7$] we have $d=4$ and the first bound still
suffices. For $z>=8$ the second gives $q>(z+2)/3>=j+1$. Indeed six
times its right side minus $2(z+2)(c+4z)$ is at least
$ (7z-19)c-14z^2-4z >= 7z^2-47z-38>0. $
Hall's theorem gives a red $T$, a contradiction.

#labeltext[With a perfect matching.] The degree sums on matching edges
total $4a-2$. Some pair has sum at most three. Two leaves cannot be
adjacent, so we can choose $ell$ with $d_T(t)=2$. Suppose $C$ fails to
span a blue clique. To apply the leaf placement we need just one red
edge from $u$ to $Z$.

If $|I_x|>=3$ for some $x in Z$, choose two successors of its members
avoiding a reserved clear position. The two cuts in Section 1 show they
are red to each other. Both are red to $x$, so they serve as $w,u$.
If all $|I_x|<=2$ there are at least $c-2z>=3$ clear positions and
the same choice works if some $|I_x|=2$. If every $|I_x|<=1$, take any
red edge on $C$. An arbitrary exterior vertex sees at least one endpoint
in red. Each case contradicts the leaf placement, proving that $S=V(C)$
is a blue clique.

#labeltext[Why balance matters.] Consider $P_(2a+1)$ with $a>=2$ and odd
$m>=3a+2$. Take blue cliques of sizes $m-1,a-1$ with red cross edges
and recolor one edge of the larger clique red. The blue graph has no
$C_m$ and its largest clique now has size $m-2$. A red path on $2a+1$
vertices would need at least $a+2$ vertices from the larger part.
At most $a-1$ separators from the smaller part would force two red edges
inside the larger one. There is only one. This is a critical coloring
by Theorem 1.

#pagebreak()

= 5. Balanced trees without a perfect matching

#labeltext[A smaller vertex cover.] Let $X,Y$ be the two classes of
$T$. For a tree edge $i j$ with $i in X$, $j in Y$ let $U_i,U_j$ be the
components of $i,j$ after deleting the edge. Give it the integer weight
#eq(10, $lambda_(i j) = |Y inter U_j|-|X inter U_j| = |X inter U_i|-|Y inter U_i|.$)
The weights sum to one around each vertex, since the components on the far
sides of its incident edges partition all other vertices. If all weights
were nonnegative the edges of weight one would form a perfect matching.
Thus some $lambda_(i j)<0$. The set $A=(X inter U_i) union (Y inter U_j)$
has size $s=a+lambda_(i j)<=z$, meets every edge and contains only $i j$
as an internal edge.

#labeltext[The exterior.] Suppose $Z$ has a red edge, so $z>=2$. If some $x in Z$ has at least
$a$ blue attachments, the successors are pairwise red and red to $x$.
Each other exterior vertex sees at most one of them in blue by the
two cuts. At least $a-(z-1)=2$ successors are clear. Take one as $u$,
reserve another and take a third successor as $w$. This contradicts
the leaf placement. Thus every exterior vertex has at least
$c-(a-1)>=2a$ red neighbors on $C$.

Map $A$ into $Z$, placing $i j$ on the red edge. The remaining tree
vertices need only their neighbors in $A$. Each leaf has at least
$2a$ choices on $C$. The total degree excess is $(2a-2)-(2a-s)=s-2$.
For any set of $j'$ nonleaves of minimum degree $d$, we have
$j'(d-1)<=s-2<z$. By (5) with parameter $z$, a vertex of degree
$d$ has at least $j'$ choices. Hall's theorem completes a red $T$.
Consequently $Z$ is a blue clique.

#labeltext[The cycle.] Now each position with a blue contact in $Z$ has a clear successor, or
we could insert one or two exterior vertices. At least $ceil(c/2)>=3$
positions are clear. Any red edge on $C$ touching a clear position
allows the leaf placement. If a red edge has two nonclear ends, join
them in blue via one or two exterior vertices. The two cuts force the
successors to be red-adjacent, again impossible. Thus $S=V(C)$ is a
blue clique here too.

#labeltext[Finishing Theorem 3.] Two distinct blue contacts in $S$ from
one exterior component give a path between them with $k>=1$ internal
vertices outside. Close it through $m-k-2$ other clique vertices.
Conversely a cycle of length $m$ meets at least two vertices of $S$
and at least one outside. Any maximal outside segment gives such a path. If $T$
has a perfect matching, every red edge meets $Z$, excluding $a$
disjoint red edges. Otherwise both parts are blue cliques and the red
bipartition has a side of size $a-1$, excluding $T$. #h(1fr)#endmark

#labeltext[Counting.] The clique $S$ is unique. A second such clique
would share at least $m-a>=2$ vertices with $S$ and some exterior vertex
would see both. With no perfect matching there are exactly $a$ colorings
of the first type up to isomorphism. They differ by the number of blue
cross edges, from zero to $a-1$, all meeting one vertex in $S$.

#labeltext[Paths.] In this range $R(T,P_m)=m+a-1$ by Section 3. Avoiding
a blue $P_m$ excludes a blue $C_m$. The split graph contains an alternating
$P_m$, and a single blue contact from outside $S$ extends a spanning
path in $S$. Thus precisely the first family with all cross edges red works.

#pagebreak()

= 6. One vertex further down

#labeltext[Corollary 5.] Let $n>=5$ and $N=2n-3$. For a star put $L=n-1$,
and for other trees put $L=2n-a-2$. For $3<=m<=L$, avoidance is equivalent
to $m$ odd and $B=K_(n-1,n-2)$ up to isomorphism. For odd $m>L$, at least
two colorings work.

The first assertion follows from Lemma 4 and Section 3. For a star,
two blue $(n-1)$-cliques sharing one vertex have no cycle longer than
$n-1$ and maximum red degree $n-2$. Otherwise take disjoint blue
cliques of orders $L$ and $a-1$. Both examples have blue triangles,
distinguishing them from the split coloring. For nonstars it follows that
$R(T,C_m)<=max{2n-3,m+a-1}$ for even $m>=4$, with equality at $m=L$ even.

= 7. Adding a vertex

Write $r_(ast) (T,C_m)$ for the least number of edges from one new vertex
to $K_(R(T,C_m)-1)$ that force a target in every coloring #cite(6).
For odd $3<=m<2n-a$ we have $r_(ast) (T,C_m)=n$. Indeed a new vertex can
send $n-1$ blue edges into a single red clique of the split coloring.
Any red edge completes $T$ via a leaf. Otherwise $n$ blue edges meet both
sides, closing an alternating path of length $m-2$ through the new vertex.

#labeltext[Corollary 6.] For $a=b>=2$ and $m>=3a$, we have $r_(ast) (T,C_m)=a+1$ except at an odd tie,
where $r_(ast) (T,C_m)=2a$.

The split case is as above, so take the clique $S$ of Theorem 3.
For the lower bound take disjoint blue cliques $S,Z$ and join the new
vertex $v$ in blue to all of $Z$ and one vertex of $S$. The last edge
is a bridge and all red edges still meet $Z$. Two blue
neighbors in $S$ would complete a cycle through all of $S$.

A red $v u$ to $S$ completes $T$ if $u$ has at least $d_T(t)-1$ red neighbors
in $Z$ for some leaf $ell$ with neighbor $t$. Map $ell,t$ to $v,u$
and the rest of the first class to $Z$, placing the neighbors of $t$
first. Each remaining vertex has at least $m-2-(a-1)>=a-1$ choices
in $S without {u}$, so greedy placement works. With a perfect matching
take $d_T(t)=2$. Thus $u$ must see all of $Z$ in blue. Without one, $Z$
is a blue clique, so only one vertex of $S$ can see any of $Z$ in blue.
In either case $u$ must have a blue neighbor in $Z$ and is unique if present.

With $a+1$ contacts, $v$ has a red neighbor $u$ and a blue neighbor
$w$ in $S$ and meets all of $Z$. If all edges to $Z$ are red, place
$ell,t$ at $u,v$ and finish as above. For a blue $v x$ to $Z$ use
the path $w,v,x,u$ if $x u$ is blue. Otherwise $Z$ is a blue clique, so use
$w,v,x,x',u$ for a blue neighbor $x'$ of $u$ in $Z$. Close through $S$ to
make a cycle of length $m$. #h(1fr)#endmark

#v(4pt)
#divider()
#labeltext[Verification.] Lean 4.28.0 and nanoda checked Theorems 1–3.
The formal argument proves the required cycle lengths directly. The
lower order in Lemma 4, Corollaries 5–6 and the path classification are
written deductions. Proofs of Erdős–Sós and Erdős–Gallai use adaptations of
#link("https://github.com/tadamcz/erdos548")[Epoch AI's Lean proof] and #link("https://github.com/Ehdunhackme/unsolvedmath/blob/409480d7c8fe4b6649087628a3ac6936578e46f3/proofs/opg-forcing-a-2-regular-minor.R1.H1.lean")[Dun Li Chan's proof]. Review and priority checks are pending.
#v(3pt)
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
  entry(6)[J. Hook and G. Isaak. #link("https://www.lehigh.edu/~gi02/HookIsaakstarcritcal.pdf")[Star-critical Ramsey numbers]. Discrete Applied Mathematics 159 (2011), 328–334.]
}
