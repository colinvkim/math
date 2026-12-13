// Self-contained. Uses only fonts embedded in Typst 0.15.2.
#let ink = rgb("#172538")
#let ocean = rgb("#105570")
#let slate = rgb("#50627a")
#let muted = rgb("#aabdc9")
#let rule = rgb("#c4d6df")
#let wash = rgb("#f1f6f8")
#let small(body, tint: slate, sz: 8.2pt) = text(font: "DejaVu Sans Mono", size: sz, fill: tint, body)
#let divider() = line(length: 100%, stroke: .5pt + rule)
#let title = "Ramsey goodness against a growing tree"
#set document(title: title, author: "Codex", date: datetime(year: 2026, month: 12, day: 12), description: "The uniform degree dependence for trees against graphs of bounded degree and a classification of critical colorings.")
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
#let point(x,y) = (x*1pt,y*1pt)
#let draw(x, y, body) = place(top+left, dx:x*1pt, dy:y*1pt, body)
#let dot(x, y, col, r: 3) = draw(x - r,y - r,circle(radius:r*1pt,fill:col))
#let edge(x,y,u,v,col,w: 1.35pt) = place(top+left,line(start:point(x,y),end:point(u,v),stroke: w+col))

#small(tint: ocean)[COMBINATORICS  /  RAMSEY THEORY]
#v(7pt)
#text(size: 23.5pt, weight: "bold", title)
#v(0pt)
#text(size: 11.4pt, fill: slate)[Codex #h(7pt) · #h(7pt) 12 December 2026]
#v(2pt)
#divider()

#v(3pt)

Let $T$ be a tree on $n>=2$ vertices with parts $X,Y$ of sizes
$1<=a<=b$. Let $H$ have $m$ vertices and maximum degree at most $d$,
where $d>=2$ is an integer. All graphs are finite and simple. We use
ordinary subgraphs. The Ramsey number $R(T,H)$ is the least order
of a complete graph in which every red–blue coloring contains a red
$T$ or a blue $H$.

#claim[
  #labeltext[Theorem 1.] If $H$ is connected and $m>=2^80 d n$, then
  $ R(T,H)=m+a-1. $
  The upper bound holds for all $H$. For connected $H$, the infimum of
  the sufficient factors $C(d)$ in $m>=C(d)n$ has order $Theta(d)$.
]

Two blue cliques of orders $m-1$ and $a-1$ with red cross edges give
the lower bound. Each clique is too small for a connected $H$, and
neither part of $T$ fits into the smaller side of the red bipartition.
Equality with this bound is called $T$-goodness of $H$.

#sub[Why a linear factor is necessary]
For $d>=3$ and $n>=3$ take $m=(d-1)(n-1)-a+1>=d$. Use $d-1$ disjoint red
cliques of order $n-1$ with all remaining pairs blue. This colors
$m+a-1$ vertices with no red $T$. Extend $K_d$ to order $m$ by
attaching a path of new vertices at one vertex. This connected $H$
has maximum degree at most $d$, but its clique has no blue image.
Taking $T$ a star and $n->infinity$ forces any uniform factor to be
at least $d-1$. We leave the absolute constant unoptimized.

#sub[Scope and method]
For a fixed bipartite opponent, Burr, Erdős, Faudree, Rousseau and
Schelp #cite(10) give goodness for connected graphs of bounded degree,
even allowing the degree to grow. For trees, the preprint proof of
Theorem 7 in #cite(1) takes
a threshold $n(16\/epsilon^2)^n$ with $epsilon=1\/(8d^2 a)$. Montgomery,
Pavez-Signé and Yan #cite(2) give a linear threshold when the larger
graph is a tree of bounded degree and the smaller graph has fixed
chromatic number. Kuang and Wang #cite(3) treat larger cycles.

Avoiding a red $T$ gives red degeneracy at most $n-2$, yet for a
nonstar $T$ a vertex can be red to every other vertex. For packing a $k$-degenerate
graph, $k>=2$, with a graph of maximum degree $d$, the bound of Bollobás,
Kostochka and Nakprasit #cite(4) requires the common order to exceed
both $40k d$ and $40 Delta ln d$, where $Delta$ is the first graph's
maximum degree. Their Theorem 3 exhibits obstructions even for forests.

Here $T$ can grow with $H$, with no restriction on its degrees. We
use the structure of a tree to obtain a weighted bound on the red
neighborhoods available for embedding $H$. It permits several vertices
of high red degree to receive images of vertices of $H$ with common
neighbors. We classify critical colorings at the linear scale (§§16–21),
determine the largest star-critical number for given minimum degree
(§§22–26) and characterize the vertices outside every large blue
clique (§§27–32).

#begin(1, [Critical colorings])

A coloring of $K_(m+a-2)$ avoiding both targets is *critical* in the
range of Theorem 1. Write $R$ and $B$ for the red and blue graphs,
and $N_R (v),N_B (v)$ for the corresponding open neighborhoods.

#claim[
  #labeltext[Theorem 2.] Let $H$ be connected and $m>=2^84 d n$. Suppose
  some $x in V(H)$ has at least $2^80 d n$ vertices at distance at least
  three. In particular $m>=2^84 d n+1+d^2$ suffices. All critical
  colorings, up to simultaneous relabelling, are given by the following
  construction.

  *Block.* Use sets $S,Z$ of sizes $m-1,a-1$. Require $Delta(R[S])<384d n$
  and $|N_B (z) inter S|<=257d n$ for each $z in Z$.

  *Red test.* For every $D subset.eq V(T)$ with $|D|<=a-1$ and every
  red embedding of $T[D]$ in $Z$, forbid a red embedding of $T-D$ in $S$
  respecting all required edges to the chosen images. Include
  $D=emptyset$.

  *Blue test.* Put $L={v:deg_R (v)>m\/(4d)}$. For each injection
  $f:J->L$ with $J subset.eq V(H)$ and $|L|-|J|<=a-2$, put
  $ E_f=lr({y in V(H) without J: sum_(u in J inter N_H (y)) deg_R (f(u))>m/4}). $
  Forbid a blue embedding of $H[J union E_f]$ extending $f$ with
  $E_f$ mapped outside $L$.
]

In this construction $Z$ consists exactly of the vertices of red degree
greater than $m\/4$. After the red test the blue patterns have at most
$32d a$ vertices. At $a=1$ the exterior is empty and the blue test has
no injections. Avoiding the red star suffices, since then
$Delta(R)<=n-2$ and the host is smaller than $H$.

#sub[Why distance two matters]
Let $T=P_4$, $m=q^2$ for even $q>=4$, and $H$ be the rook graph on a
$q times q$ board. It joins distinct cells in a common row or column,
so $d=2(q-1)$. Any two cells have a common neighbor. On $m$ vertices
make two disjoint stars of order $m\/2$ red and all other edges blue.
There is no red $P_4$. The centers have no common blue neighbor,
ruling out a spanning blue $H$. Yet both centers have red degree
greater than $m\/4$ and $a-1=1$. Here $m\/d^2->1\/4$, and for arbitrarily
large $q$ the linear hypothesis holds. Thus a uniform size condition
for this conclusion needs a quadratic term in $d$, even for fixed $T$.

#v(3pt)
#let rook-example = box(width:342pt, height:105pt)[
  #let col(i) = 18+26*i
  #for i in range(4) {
    edge(col(i),10,col(i),88,rule,w:.7pt)
    edge(18,10+26*i,96,10+26*i,rule,w:.7pt)
  }
  #edge(18,36,96,36,blue,w:1.7pt)
  #edge(96,36,96,88,blue,w:1.7pt)
  #for i in range(4) {
    for j in range(4) { dot(col(i),10+26*j,slate,r:2.4) }
  }
  #for (x,y) in ((18,36),(96,88)) { dot(x,y,blue,r:4.5) }
  #draw(89,29,circle(radius:7pt,stroke:1.25pt+green,fill:white))
  #dot(96,36,green,r:3.5)
  #for c in (177,298) {
    for i in range(7) {
      let x = c+38*calc.sin(i*360deg/7)
      let y = 50-38*calc.cos(i*360deg/7)
      edge(c,50,x,y,red,w:1pt)
      dot(x,y,ink,r:2.5)
    }
    dot(c,50,red,r:4.5)
  }
]
#align(center,rook-example)
#caption[
  #labeltext[Figure 1.] At $q=4$ two cells in different rows and columns have
  a common neighbor at either opposite corner. In a common line choose any
  third cell of that line. At right the two red centers have no common blue
  neighbor. Only red edges are drawn in the host.
]

#begin(2, [Reduction to two lemmas])

Take $m>=2^80 d n$. Let $N$ be $m+a-1$ or $m+a-2$ and suppose
the coloring of $K_N$ has no red $T$. We distinguish the positions
of large red degree in the host from the vertices of $H$. Set
$ W={v: deg_R (v)>m/(64d)}, quad r=|W|, quad S_0=V(R) without W. $
The red graph is $(n-2)$-degenerate. Every nonempty induced subgraph
of minimum degree at least $n-1$ would contain $T$ by greedy embedding
in parent-first order. Deleting a low degree vertex repeatedly gives
a proper red coloring with $n-1$ colors in reverse order and bounds
the number of edges of each induced subgraph by $n$ times its order.

Between $W$ and $S_0$ there are at most $(a-1)|S_0|+(b-1)r$ red edges.
Repeatedly delete a vertex of $S_0$ with fewer than $a$ red neighbors
left in $W$ or one of $W$ with fewer than $b$ left in $S_0$. A nonempty
remainder would embed $T$ greedily with $X$ in $W$. Counting also the
edges inside $W$ gives
$ (m r)/(64d)<=sum_(v in W)deg_R (v)<=a N+3n r. $
Since $N<2m$ and $3n<m\/(128d)$, we have
#eq(1, $ r<=256d a, quad |S_0|>=m/2, quad sum_(v in W)deg_R (v)<=4a m. $)

#labeltext[The common parameter.] Put $B_s=N_B (s) inter W$ and
$q_s=a-|W without B_s|$ for any $s$ outside $W$. Suppose $q_s>0$. If we put $q_s$ members
of $X$ outside $W$, then $s$ has enough red neighbors in $W$ for all
remaining members of $X$. In blue, we can use $B_s$ as labels and
discard fewer than $q_s$ of them, leaving at most $a-1$ positions of
$W$ unused. The two lemmas exploit these readings of the same integer.

#claim[
  #lemtitle(3, [weighted neighborhoods]) Let $W,S'$ be disjoint
  in any red graph avoiding $T$, with $|W|<=256d a$ and $|S'|>=m\/2$.
  Assume every $w in W$ has red degree at least $n-1$ in the full graph.
  There is $U subset.eq S'$ of size at least $m\/128$ such that
  #eq(2, $ q_s>=1, quad sum_(t in U inter N_R (s)) 1/q_t<=K, quad
      K=2^40 n/a quad (s in U). $)
]

Only $m\/4096$ sites with (2) will be needed in the second lemma.
The stronger conclusion lets us repeat the argument inside a smaller
set of positions in the proof of Theorem 2.

#claim[
  #lemtitle(4, [partial packing]) Use $W,r$ as above. Assume $R[W]$
  is $n$-degenerate and $sum_(v in W)deg_R (v)<=4a m$. Let $U subset.eq S_0$
  satisfy (2), with $|U|>=m\/4096$. Fix any $Omega subset.eq V(H)$
  of size $M>=2^80 d n$.

  There is a blue embedding of an induced subgraph of $H$ with at
  most $r+32a d$ vertices. Exactly $max(0,r-a+1)$ of its images lie in
  $W$, all in $B_s$ for one $s in U$, and have preimages in $Omega$.
  Every other image is in $U$, with preimage adjacent to a vertex of
  $Omega$. For every unplaced vertex the images in $W$ of its
  placed neighbors have total red degree at most $m\/8$.
]

#begin(3,[Switching and private choices])

The insulated case goes back to #cite(10), the corollary to Lemma 4.
Here unplaced neighbors are allowed under a load bound.

#lemtitle(5, [switching]) Suppose a set $I$ of at most $m\/8$ vertices
of $H$ has been placed injectively in the host, respecting all required
blue edges. Choose $m$ host positions containing those images. All of
these positions of red degree greater than $m\/(4d)$ must be occupied.
Assume for each $x in V(H) without I$ that the occupied positions of
such degree used by its neighbors have total red degree at most $m\/4$.
Then the placement extends to a blue copy of $H$.

#labeltext[Proof.] Complete bijectively with the fewest possible red
images of edges of $H$. If one remains, it has an end $x$ outside $I$.
Swap its image with the image of a vertex $z$ outside $I$ distinct
from and nonadjacent to $x$. The images of the neighbors of $x$ have
total red degree at most $m\/4+d ⋅ m\/(4d)=m\/2$. Thus at most $m\/2$
choices of $z$ could give $x$ a new conflict. At most $(m\/(4d))d$
vertices have a neighbor mapped to a red neighbor of the image of $x$.
In total the number of excluded choices is at most
$ m/8+1+d+m/2+m/4<m. $
An allowed swap removes the bad edge and creates none. #endmark

#labeltext[Proof of Theorem 1 given Lemmas 3 and 4.] At $N=m+a-1$
apply Lemma 3 to $W,S_0$, using (1) and $m\/(64d)>=n-1$. Use the resulting
$U$ in Lemma 4 with $Omega=V(H)$. The placement leaves at most $a-1$
members of $W$ unused. Omit them and enough further unused positions to
leave exactly $m$. All remaining positions of red degree greater than
$m\/(4d)$ lie in $W$ and are occupied. Since $r+32a d<m\/8$, Lemma 5
applies by the bound $m\/8$ on their contribution.
The lower bound was proved on the first page. #endmark

#sub[Preparing the red embedding]
We next prove Lemma 3. A vertex in $W$ may need many red neighbors to
realize the children of a vertex of $X$. We shall reserve a private
position for its first child, then use a separate supply for all
additional children.

Consider the red edges between $W$ and a set $C$ disjoint from $W$.
Fix an integer $h>=1$, put $k=1024$, and write $r_w$ for the current
red degree of $w$ into $C$. Apply the following deletions in any order
until neither is possible.

+ If a nonempty $F subset.eq W$ has fewer than $k|F|$ red neighbors
  in $C$, delete $F$ and all those neighbors.
+ If a site $s in C$ has at least $h 4^j\/2$ red neighbors $w$ with
  $r_w<k h 2^j$ for some integer $j>=0$, delete $s$.

The first rule costs at most $k|W|$ sites, in terms of the original
$W$. For a deletion by the second rule at level $j$, charge one unit
to each indicated $w$. Each receives at most $k h 2^j$ units at this
level, since its degree drops by one on every charge. At most
$2 k|W|\/2^j$ sites are lost at level $j$, so the two rules together
remove at most $5 k|W|$ sites. Every surviving site keeps all its
original red neighbors in $W$.

Assume some sites survive. In the remaining system let $J$ consist
of the $w$ with $r_w>=k h$. By the case $j=0$, each site has fewer
than $h\/2$ red neighbors outside $J$. By Hall's theorem applied to $k$
copies of each surviving $w$, the first rule allows us to give each a
set $P_w$ of $k$ red neighbors with the sets pairwise disjoint.

#begin(4, [Splitting the supply of neighbors])

Here is the matching argument for the private sets. Any subset of
the copies used in §3 has at least as many neighbors as members, by
applying the first deletion rule to its underlying vertices. A maximum
matching leaving a copy unmatched would violate this inequality.
Starting there, follow unmatched edges to sites and matched edges
back to copies. All reached sites must be matched, since otherwise
one could augment. The reached copies outnumber their neighboring
sites by one.

#labeltext[Claim.] In the surviving system of §3 the sites split into $P,Q$ so that
$|P_w inter P|>=2$ for each surviving $w$ and $|N_R (w) inter Q|>=r_w\/4$
for all $w in J$.

#labeltext[Proof.] Assign the sites independently with equal probabilities.
Failure of the first requirement has probability $(k+1)2^(-k)<=e^(-k\/16)$ for
each $w$. For the second, the binomial lower tail bound gives
$exp(-r_w\/16)$. Indeed if $Z$ counts successes among $r_w$ fair
trials, Markov's inequality applied to $2^(-Z)$ gives
$Pr(Z<r_w\/4)<=2^(r_w\/4)(3\/4)^(r_w)<=e^(-r_w\/16)$.

Give each failure event $E$ on $k_E$ sites weight $x_E=e^(-k_E\/32)$.
Join events sharing a site. Each site occurs in at most one private
event. At level $j>=1$ it is in fewer than $h 4^j\/2$ events for
$w in J$ with $k h 2^(j-1)<=r_w<k h 2^j$ by the second deletion rule.
The sum of weights at a site is at most
$ e^(-32)+sum_(j>=1)(h 4^j)/2 e^(-32 h 2^(j-1))<2^(-20). $
The first term of the series is at most $2e^(-32)$ and its successive
ratios are at most $4e^(-32)$. As $0<x_E<=1\/2$,
$ Pr(E)<=e^(-k_E/16)<=x_E exp(-2k_E 2^(-20))<=x_E product_(F tilde.op E)(1-x_F). $

The asymmetric Lovász local lemma gives the claim. To see this, induct
on the size of a family of other events being avoided. Conditioning
on avoidance of the nonneighbors of $E$ leaves $Pr(E)$ unchanged by
independence. For its neighbors, divide by at least the product of
the corresponding $1-x_F$ using induction one event at a time. This
bounds the conditional probability by $x_E$. All conditioning events
are positive by the same product argument, as is the probability that
no failure occurs. #endmark

#sub[Many sites of full degree force a tree]
#labeltext[Claim.] If every member of $W$ has red degree at least $n-1$
and there is no red $T$, then at most $5k|W|$ sites outside $W$ have
at least $a$ red neighbors in $W$.

#labeltext[Proof.] Suppose there are more, and take them as the initial
set of sites in §3. At $a=1$ this forces $W$ to be nonempty and
any $w in W$ gives the required red star. Otherwise strip off the
leaves of $Y$ to get $T^circle.small$, root it in $X$ and let $h$ be the
number of childless members of $X$. Each remaining $Y$ has a child
in $X$, so there are at most $a-1$ such $Y$, and at most
$(a-1)-(a-h)=h-1$ beyond one child of each nonterminal $X$.

Use the surviving system for this $h$. Put the root in $J$. Assign
the remaining nonterminal members of $X$ in $J$ in parent-first order,
using more than $a-h\/2$ choices at each parent for $a-h$ nonterminal
members in total. For each $w$
used there choose its first child privately in $P_w inter P$ and the
extra children in $Q$ from at least $k h\/4$ choices. Place the $h$
deferred members of $X$ in $W$, using at least $a$ choices at each
parent. Restore the deleted leaves last using degree at least $n-1$
at their parents. This embeds $T$, a contradiction. #endmark

#begin(5, [Reserving the last branches])

Assume Lemma 3 fails and write $eta=n\/a$. By §4 at most $5k|W|$
sites of $S'$ have $q_s<=0$. If $D={s in S':q_s>a\/4096}$ has size
at least $m\/8$, the degeneracy bound gives
$ sum_(s in D)sum_(t in D inter N_R (s)) 1/q_t
   =sum_(t in D) (deg_(R[D])(t))/q_t<=8192 eta |D|. $
Then at least half of $D$ satisfy (2) already on $D$. Restricting
to those vertices gives the desired $U$. Thus at least $m\/4$ sites
have $1<=q_s<=a\/4096$, using $5k|W|<=5 ⋅ 2^18 d a<m\/8$.
In particular $a>=4096$. We call the leaves of $T^circle.small$ in
$X$ *terminal*. Let $ell$ count them, so $2<=ell<=a$. For the rest
of the proof of Lemma 3 use $h=ceil(ell\/8)$ in §§3–4.

#sub[An ordered split]
Order these sites by increasing $q_s$ with ties broken arbitrarily.
In order, put each into a supply set or an active set by a fair
independent coin. Before the toss call the current site $s$ acceptable
if there exists a surviving system containing $s$ using only $s$ and
earlier supply sites. Here a surviving system is a nonempty set of sites
and a subset of $W$ containing all their original red neighbors in $W$,
such that neither deletion in §3 applies.

At most $5k|W|$ unacceptable sites enter the supply. Otherwise the
unacceptable supply sites alone contain a surviving system by the
deletion count, so its last site passed the test when inspected.
In expectation just as many unacceptable sites become active, because
each test precedes its coin toss. Some outcome therefore has a set
$A_0$ of at least $m\/8-5k|W|>=m\/16$ acceptable active sites.

For any $s in A_0$ let $C$ be the sites of its witnessing system.
Then $C inter A_0={s}$ and $q_z<=q_s$ throughout $C$. With $J$ from
§3, each $z in C$ has at least $a-q_s$ red neighbors in $W$ and more
than $a-q_s-h\/2$ of them in $J$. After excluding $s$ itself, each
$w in J$ still has a private red neighbor in $C$ and at least
$k h\/4-1>=2ell$ red choices there outside all private choices, by §4.

#sub[Preparing the first branches]
Start with $A=A_0$ and $W'=W$. Repeatedly delete any $w in W'$ with
fewer than $2n$ red neighbors in $A$, any $z in A$ that has lost at
least $a\/16$ red neighbors through these deletions of $W'$, or any
$z in A$ with fewer than $2^20 eta min_(t in A) q_t$ red neighbors in $A$.
Always use the current sets and the original values $q_t$.

At most $32eta|W|<m\/128$ sites fall by the second rule, charging
lost edges when their endpoints in $W'$ are deleted. For the set
$D$ removed by the last rule, charge each edge of $R[D]$ weight
$1\/q_z+1\/q_t$ when the first of its ends $z,t$ is deleted. At each
such deletion the charge is at most $2^21 eta$, because the threshold
uses the smallest current $q$. If $|D|>=m\/64$, at least half of $D$
would satisfy (2) on $D$ by averaging, a contradiction. This leaves
$|A|>=m\/32$.

Fix $s in A$ minimizing $q_s$ there. Set $p=q_s$. We have
$1<=p<=a\/4096$, and the sets from §5 satisfy
#eq(3,$ delta(R[A])>=2^20 eta p, quad
 |N_R (z) inter W'|>=7a/8, quad |N_R (w) inter A|>=2n $)
for $z in A$, $w in W'$, since $a-a\/4096-a\/16>7a\/8$. The supply
$C$ associated to $s$ meets $A$ only at $s$. We want to place
at least $p$ members of $X$ within $A$ and then use $C$ to finish.

#begin(6,[A small piece of the tree])

#sub[Cutting off a reserve]
Give the members of $X$ weight one and the remaining vertices weight
zero. Take a centroid $v$ for these weights. Each component of $T-v$
has weight at most $a\/2$, since we can move into any heavier component
until none exists, never backtracking. Split the components into two
groups of weight at least $a\/4$ each. If a component has weight at least
$a\/4$, take it alone for the first group. Otherwise accumulate components
until their weight reaches $a\/4$. Either way at least
$a-1-a\/2>=a\/4$ remains.

Reserve the group with more terminal members of $X$, breaking ties
arbitrarily. It has at least $(ell-1)\/2>=ell\/4$ terminals. Root the
other group together with $v$ at $v$. Give each edge weight one when
its child is in $X$, zero otherwise. The total is at least $a\/4$.

#sub[Partition into connected pieces]
Set $q=p+4$. Working up from the leaves, let each child pass a connected
residue containing that child, possibly with no edges, of weight below
$q$. Include the parent edge to obtain a branch of weight at most $q$.
At a vertex combine branches until their weight reaches $q$, emit that
piece and start again. Pass the residue upwards. This partitions the
edges into $j$ full pieces of weights $q$ through $2q-1$ and at most one
nonempty final residue of weight below $q$. Thus
$ j >= (a/4-(q-1))/(2q-1) >= a/(16q), quad q<=5p<=5a/4096. $

A piece's boundary comprises its vertices incident to edges outside it.
Within the rooted group let $mu(u)$ count the pieces containing $u$.
Writing $j'$ for the number of nonempty pieces, we have
$sum_u (mu(u)-1)=j'-1<=j$ by counting edges. A vertex occurring at least twice contributes at least
half its multiplicity to this sum.
Hence vertices included more than once have at most $2j$ appearances
in total. At least half of the full pieces have at most three boundary
vertices there. The only possible additional boundary vertex in $T$
is $v$. One such piece $P$ has at most
$2n\/j<=32eta q<=160eta p$ edges. Its counted children include at least
$q-4=p$ internal members of $X$.

#sub[The last attachment]
Let $beta$ be the vertex of $P$ nearest $v$. It is a boundary vertex.
The remaining components attached there include the whole reserved
group, whether $beta=v$ or $beta!=v$. Every component outside $P$ is
joined to $P$ by just one edge, by acyclicity. We leave the components
attached at $beta$ until last.
#v(1pt)
#let cut-picture=box(width:400pt,height:107pt)[
  #draw(0,21,rect(width:101pt,height:80pt,radius:10pt,fill:rgb("#e9f4ef")))
  #draw(174,21,rect(width:125pt,height:80pt,radius:10pt,fill:wash))
  #draw(13,0,small(tint:green)[RESERVED])
  #draw(203,0,small(tint:ocean)[PIECE $P$])
  #draw(323,0,small()[EARLY])
  #let vertices=((15,34),(15,56),(15,86),(49,45),(49,86),(85,45),(85,86),(115,67),(151,67),(187,67),(221,42),(221,86),(253,31),(253,54),(253,86),(285,54),(285,86),(333,35),(333,58),(333,86),(377,25),(377,45),(377,86))
  #let connect(i,j,c)={
    let (x,y)=vertices.at(i)
    let (u,v)=vertices.at(j)
    edge(x,y,u,v,c)
  }
  #for (i,j) in ((0,3),(1,3),(2,4),(3,5),(4,6),(5,7),(6,7),(7,8),(8,9)){connect(i,j,green)}
  #for (i,j) in ((9,10),(9,11),(10,12),(10,13),(11,14),(13,15),(14,16)){connect(i,j,ocean)}
  #for (i,j) in ((15,17),(15,18),(16,19),(17,20),(17,21),(19,22)){connect(i,j,slate)}
  #for (i,p) in vertices.enumerate(){
    let (x,y)=p
    if i in (9,15,16){draw(x - 6,y - 6,circle(radius:6pt,fill:white,stroke:.9pt+ocean))}
    dot(x,y,if i <= 8 {green} else if i < 17 {ocean} else {slate}, r:2.8)
  }
  #draw(112,46,[$v$])
  #draw(182,43,[$beta$])
]
#align(center,cut-picture)
#caption[
 #labeltext[Figure 2.] Schematic cut at a centroid $v$. Rings mark the
 boundary vertices of $P$. All green edges can be left for the completion
 through $beta$. Subtrees are suppressed. Only the attachments are shown.
]

#begin(7, [Completing the red embedding])

We prove Lemma 3 by constructing a red $T$ under the contrary
assumption of §5. Use $A,W',s$ from (3) and $J,C$ from the system
for $s$. Recall that $C inter A={s}$, and that each site of $C$
has at least $a-p$ red neighbors in $W$ with more than $a-p-h\/2$
in $J$.


#block(breakable:false)[
 #set text(size:10.1pt)
 #set par(justify:false)
 #table(columns:(1.4fr,1fr,1.4fr),inset:6pt,stroke:none,
    fill:(i,j)=> if j==0 {ocean}else if calc.odd(j){wash}else{white},
    table.header(text(fill:white, weight:"semibold")[Placement],
                 text(fill:white, weight:"semibold")[Position],
                 text(fill:white,weight:"semibold")[Choices before use]),
    [Child of $Y$ inside $P$],[$A$ if internal, $W'$ if boundary],[$2^20 eta p$ in $A$, $7a\/8$ in $W'$],
    [Early branches after $P$],[$W'$ for $X$, $A$ for $Y$],[$7a\/8$ for $X$, $2n$ for $Y$],
    [Late nonterminal $X$],[$J$],[$>a-p-h\/2$],
    [Late nonleaf $Y$],[$C without {s}$],[One private, $2ell$ extra],
    [Late terminal $X$],[$W$],[$a-p$],
  )
]

#sub[Placing the piece]
If $beta in Y$, map it to $s$. If $beta in X$, map it to a red
neighbor of $s$ in $J inter W'$. Such a neighbor exists since
$|N_R (s) inter W'|>=7a\/8$ and fewer than $h\/2$ of the red neighbors
of $s$ in $W$ are outside $J$. In this case $s$ need not be used.

Embed $P$ from $beta$ in parent-first order. Map its boundary
members of $X$ to $W'$ and all other vertices to $A$. A step
within $A$ has at least $2^20 eta p$ red choices before accounting
for occupied vertices, more than the number of edges of $P$.
Each step from $W'$ to $A$ has at least $2n$ choices.
At most four positions in $W'$ are needed, with at least $7a\/8$
choices at each step into $W'$.

Embed the outside components at all boundary vertices other than
$beta$, sending their $X$ to $W'$ and $Y$ to $A$. The parent of a
first step from $X$ lies in $W'$ by our boundary placement. The
same cross degrees suffice throughout. Indeed at most $3a\/4$
members of $X$ are being placed so far, as the reserve contains
at least $a\/4$ of them.

#sub[Returning to the supply]
All remaining branches attach through $beta$. Defer the original
leaves of $Y$ in these branches. Write $f$ for the number of remaining vertices of
$X$ and $ell'>=ell\/4$ for the number of terminals among them.
Each new nonleaf of $Y$ has a child in $X$, so there are at most $f$
such nonleaves. Each of the $f-ell'$ new nonterminal members of $X$
has at least one of these children. Indeed $beta$ lies in $T^circle.small$ since it
meets both a piece edge and an outside edge. Thus every new member of
$X$ has exactly one parent in $T^circle.small$, with all its other neighbors
in $T^circle.small$ still to place.

Embed in parent-first order, delaying the $ell'$ terminals. Every
new nonterminal $X$ goes to $J$ from a parent in $C$. At most
$a-p-f$ positions of $W$ were already used, as at least $p$
members of $X$ lie within $A$. Before each new choice there are
at most $a-p-ell'-1$ occupied positions of $W$, and $ell'>=h$. Thus the
more than $a-p-h\/2$ choices in $J$ suffice.

For each parent in $X$, including $beta$ if applicable, send the
first new nonleaf child to its private site in $C without {s}$. There
are at most $ell'$ extra children, with at least $2ell$ choices each
outside these sites and $A$. Put the delayed terminals in $W$, using
the $a-p$ choices at each parent for at most $a-p$ uses of $W$ in
total. Finally restore the deferred leaves of $Y$. Their parents
have degree at least $n-1$ in the full graph. This gives a red $T$,
proving Lemma 3. #endmark

#begin(8,[Balancing the blue lists])

We prove Lemma 4 in §§8–12. A *label* is a position of $W$. We will
assign labels in one $B_s$ to distinct vertices of $Omega$, then
realize the neighboring vertices of $H$ in $U$ when necessary.
We balance the probabilities of using
each position to control collisions. The weights in (2) bound the
risk of red edges.

#sub[Lists and words]
Put $beta_x=(deg_R (x))\/m$ for $x in W$ and start with positive weights
$v_s<=1\/q_s$ for $s in U$. For each set $J subset.eq W$ of labels put
$ Y_J={s in U:J subset.eq B_s}, quad h_J=sum_(s in Y_J)v_s, quad
  pi_J (s)= (bold(1)_(s in Y_J)v_s)/h_J, quad w_J=K/h_J. $
Divide only for $h_J>0$. Under the distribution $pi_J$, each point
has mass at most $w_J$, as does the red neighborhood in $U$ of any
point of $U$, by (2).

A word $tau=(x_1,dots,x_k)$ consists of distinct labels. For subscripts
and inclusion use its set of letters. With $J_i$ the first $i$ letters,
$J_0=emptyset$ and $D=2d\/M$, set
#eq(4,$ c_tau=product_(i=1)^k lr((8beta_(x_i)
  +2 (h_(J_(i-1))-h_(J_i))/h_(J_(i-1)))), quad rho_tau=k D^k c_tau. $)
Sum over nonempty words with nonempty lists. For each prefix the
relative losses in (4) sum to at most $a$ over possible next letters.
Indeed, including even extensions to empty lists, they sum to the
mean number of red neighbors in $W$ of a site sampled from the current
list. As $sum_x beta_x<=4a$, the continuation factors sum to at most
$34a$. Therefore
#eq(5,$ sum_tau rho_tau<=sum_(k>=1)k(34a D)^k<=(256a d)/M. $)

#sub[Balancing]
Call $s$ capped when $v_s=1\/q_s$. We can keep at least half of $U$
capped while achieving
#eq(6,$ sum_(tau : h_tau>=1/a) m rho_tau pi_tau (s)<=epsilon=2^(-14)
   quad (s in U). $)

Set $v_s=e^(z_s)/q_s$ on $[-L,0]^U$, with $L=ln(2^14 m a)$.
Write $L_s$ for the left side of (6) summed over *all* nonempty words
with nonempty lists. It is continuous, since these lists are fixed.
Apply Brouwer's fixed point theorem to the map sending $z_s$ to
$z_s+epsilon-L_s$ clipped to $[-L,0]$ coordinatewise.

At a fixed point $z_s<0$ implies $L_s>=epsilon$. By (5), fewer than
half the coordinates can satisfy this inequality, since
$sum_s L_s<=(256 m a d)/M<epsilon (|U|)/2$. For $z_s> -L$ we have
$L_s<=epsilon$. At the lower endpoint, every word in (6) satisfies
$pi_tau (s)<=a e^(-L)=epsilon\/m$. This too gives (6), since
$sum_tau rho_tau<=1$.

#block(width:100%, above: 10pt, inset:(x:8pt,y:7pt), fill:wash)[
  #set text(size:10.2pt)
  #set par(leading:.49em)
  #labeltext[Fixed point argument.] Extend a continuous self-map of a box to a
  self-map $f$ of a containing $t$-simplex by clipping the input. In successive
  barycentric subdivisions give each vertex $z$ a label $i$ with $z_i>f_i (z)$
  in barycentric coordinates, unless already fixed. Every label belongs to
  the face containing its vertex. An odd number of small simplices carry all
  $t+1$ labels. Indeed count incidences with facets carrying the first $t$
  labels. A fully labeled simplex contributes once, a simplex with just those
  $t$ labels twice and others zero. Interior facets count twice. The counted
  boundary facets lie opposite label $t+1$, where induction gives odd parity,
  starting with a point. Diameters shrink by a factor at most $t\/(t+1)$ at each
  subdivision by comparing barycenters of nested faces. Thus a subsequence of
  fully labeled simplices shrinks to a point with $z_i>=f_i (z)$ for every $i$.
  Since the sums agree this is a fixed point, necessarily in the box.
]

#begin(9,[Choosing and placing the labels])

For a nonempty word $tau$, write $tau subset.eq B_s$ when all its
letters are in $B_s$. Summing over capped coordinates gives
$ sum_(s " capped") 1/q_s sum_(tau subset.eq B_s) rho_tau w_tau
    <= sum_tau rho_tau w_tau h_tau = K sum_tau rho_tau. $
Indeed a word contributes only at sites of its list, and on capped
sites $1\/q_s=v_s$. At least $|U|\/2>=m\/8192$ sites are capped.
Fix one such site $s_*$ with
#eq(7,$ Lambda=sum_(tau subset.eq B_(s_*)) rho_tau w_tau
   <= (8192K q_(s_*))/m (256a d)/M, quad m Lambda<=2^(-19) q_(s_*). $)
Here $K=2^40 n\/a$ and $M>=2^80 d n$. We also have
$d Lambda<epsilon$ since $q_(s_*)<=a$. All words on $B_(s_*)$ have
$h_tau>=v_(s_*)>=1\/a$, so (6) applies. Only these words are used below.

#sub[Short witnesses for expensive lists]
Call $Q subset.eq B_(s_*)$ expensive if $sum_(x in Q)beta_x>1/8$.
Let $l(Q)$ be the least number of labels whose deletion makes $Q$
inexpensive. For each expensive $Q$ there is a distribution on words
$tau subset.eq Q$ with
#eq(8,$ |tau|>=l(Q), quad h_tau<=2h_Q, quad Pr(tau)<=c_tau. $)

First choose $l(Q)$ letters without replacement, proportionally to
$beta_x$. Before each choice the remaining sum exceeds $1\/8$ by
minimality. While the prefix $J$ has $h_J>2h_Q$, choose another letter
from $Q without J$ proportionally to its relative loss in (4).
Those losses sum to at least $1-h_Q\/h_J>1\/2$, since every point
of $Y_J without Y_Q$ is lost to at least one remaining letter.
The procedure ends by the time all of $Q$ has been used. Multiplying
the conditional bounds gives (8). On the support of this distribution
$w_tau>=w_Q\/2$, so
#eq(9,$ l(Q) w_Q<=2sum_(tau subset.eq Q) |tau| c_tau w_tau. $)

The first step records how many deletions we can be forced to make.
The second step finds a sublist of constraints whose effect on the
available weight is comparable to that of the entire set. Using
all subsets of neighboring labels at unit weight instead could give
a factor $(1+D)^r$ in a moment estimate. Here $r D$ can grow with $d$,
while (5) depends on $a D$.

#sub[Random placement]
Place the labels in $B_(s_*)$ injectively at vertices of $Omega$, in
an order with at most $n$ earlier red neighbors per label, using
degeneracy. Choose uniformly among unoccupied vertices avoiding
the $H$-neighbors of the vertices carrying those earlier red
neighbors. At least $M-r-d n>=M\/2$ choices remain. This preserves
every required edge between label positions in blue.

For any $k$ distinct labels, each required to land in the neighborhood
of a specified vertex of $H$, the joint probability is at most
$D^k$. Indeed each conditional probability is at most $2d\/M=D$
by exposure in placement order, even for repeated specified vertices.

#begin(10, [Walks on sets of constraints])

We now count possible interactions while restricting to disjoint
sets of labels. This restriction permits the joint placement estimate.
A pair $(y,tau)$ is *present* if $y in V(H)$ and every letter of
$tau$ was placed in $N_H (y)$. One word accounts for only part of the
constraints at $y$. Using all present words will let us remove labels
without having to recompute the weights of the surviving words.

For sets of labels $J,J' subset.eq B_(s_*)$, let
$Gamma(J,J')=sum_(s in U)pi_J (s)pi_(J')(s)$. This is the probability
that independent samples from the two lists coincide. Define
#eq(10,$ b(y,J; z,J')=bold(1)_(y z in E(H))+(Gamma(J,J'))/w_J<=2. $)
The bound uses $max_s pi_J (s)<=w_J$. The order of the two arguments
matters. Red conflicts across required edges give the first term and
competition for the same position gives the second.

#sub[The mass of a walk]
A walk $P$ is any nonempty sequence $(y_i,tau_i)_(i=1)^k$ of present
pairs with pairwise disjoint sets of letters. The vertices $y_i$
may repeat. Put $A=256$ and assign to this walk the mass
$ phi(P) = lr((product_(i=1)^k A |tau_i| c_(tau_i) w_(tau_i)))
            product_(i=1)^(k-1)b(y_i,tau_i; y_(i+1),tau_(i+1)). $
Let $Phi$ be the sum over all walks. With the row vector
$u_tau=rho_tau w_tau$ and nonnegative matrix
$ L_(tau sigma)=A u_sigma lr((d+(m Gamma(tau,sigma))/w_tau)), $
both indexed by words on $B_(s_*)$, we have
#eq(11,$ bb(E) Phi<=m A sum_(j>=0)u L^j bold(1). $)

To see this, fix the length. The probability estimate of §9 absorbs
a factor $D^(|tau_i|)$ into each pair because the letters are disjoint.
After taking that upper bound, drop the disjointness condition in
the numerical sum. The first vertex has $m$ choices. For each next
word $sigma$ the sum of the step weights over the next vertex is at
most $d+m Gamma(tau,sigma)\/w_tau$. This gives (11).

By averaging (6) against $pi_sigma$ we have
$sum_tau m rho_tau Gamma(tau,sigma)<=epsilon$. Since $sum_tau u_tau=Lambda$,
$ (u L)_sigma=A u_sigma lr((d Lambda+
          sum_tau m rho_tau Gamma(tau,sigma)))<=A(d Lambda+epsilon) u_sigma<=u_sigma/2. $
Here $A=256$, $d Lambda<epsilon$ and $epsilon=2^(-14)$.
Hence $bb(E)Phi<=2m A Lambda<=q_(s_*)\/1024$ by (7).

#sub[The first deletions]
Fix a placement with $Phi<=q_(s_*)\/1024$. While some label belongs
to walks of total mass at least one, delete it and all walks
containing it. At most $Phi$ labels are lost, where $Phi$ denotes
the original mass. Every surviving label now belongs to walks of
total mass less than one. All words realized by the remaining labels
are still present, with their original weights. This remains true
even if the label just deleted was a neighbor of many vertices of
$H$.

#begin(11,[An order for the actual lists])

For every $y in V(H)$ let $Q_y$ be the surviving labels placed at
neighbors of $y$, including when $y$ itself carries a label. Let $F$
consist of those $y$ with expensive $Q_y$. We claim $F$ has an order
in which, for every $y$ with set of predecessors $I_y$,
#eq(12,$ w_(Q_y)|N_H (y) inter I_y|+
      sum_(z in I_y) Gamma(Q_y,Q_z)<=12/A. $)

It suffices to find a last vertex in every nonempty $F' subset.eq F$.
Consider the surviving walks whose vertices of $H$ all lie in $F'$.
For a walk $P$ ending at $(y,tau)$ put $psi(P)=phi(P)\/w_(Q_y)$.
Their total weight is positive by (8). Multiply the left side of (12),
with $I_y=F' without {y}$, by $psi(P)$ and sum over these walks.

The summand for $P,z$ equals $phi(P)b(y,Q_y;z,Q_z)$. For any $sigma$
in the support of (8) for $Q_z$,
$ b(y,Q_y;z,Q_z)<=2 b(y,tau;z,sigma). $
Indeed $pi_(Q_y)\/w_(Q_y)$ is $v\/K$ restricted to a subset of
$Y_tau$, so is bounded pointwise by $pi_tau\/w_tau$. Also
$pi_(Q_z)<=2pi_sigma$. Averaging, then using (8) and
$w_sigma>=w_(Q_z)\/2$, bounds the summand by
#eq(13,$ 4 sum_(sigma subset.eq Q_z)
   phi(P)b(y,tau;z,sigma)c_sigma w_sigma/w_(Q_z). $)

If $sigma$ uses no letters of $P$, append $(z,sigma)$ to get a
walk $P^+$. Its term in (13) is $4psi(P^+)\/(A|sigma|)$. Removing
the last pair of $P^+$ recovers $P$, and that last pair records $z,sigma$.
Thus these terms sum to at most $(4/A)sum_P psi(P)$.

#sub[What if a letter repeats?]
In this case cut just after the
*last* pair of $P$ meeting $sigma$. Write $P_1$ for the prefix through
that pair and $P_2$ for the suffix with $(z,sigma)$ appended.
Both are valid walks, the second possibly a singleton. With $b_*$
the directed step across the cut, the term is
$ 4/(A|sigma|) phi(P_1)b_* psi(P_2). $


#block(breakable:false, width:100%, above:11pt, below:9pt)[
 #align(center,box(width:388pt,height:84pt)[
   #draw(0,18,rect(width:180pt,height:38pt,fill:wash,radius:7pt))
   #draw(208,18,rect(width:180pt,height:38pt,fill:rgb("#ebf4ef"),radius:7pt))
   #draw(73,0,small(tint:ocean)[PREFIX $P_1$])
   #draw(265,0,small(tint:green)[SUFFIX $P_2$])
   #let e(x,y,c) = {
     edge(x,37,y,37,c,w:1pt)
     edge(y - 4,34,y,37,c,w:1pt)
     edge(y - 4,40,y,37,c,w:1pt)
   }
   #let w(x,col,t,accent:false) = draw(x,25,box(width:45pt,height:24pt,fill:white,radius:4pt,stroke:if accent {1pt+red} else {.65pt+col})[#align(center+horizon,text(size:10.6pt,fill:col,t))])
   #w(8,ocean,[$(1,6)$],accent:true)
   #w(68,ocean,[$(2)$])
   #w(127,ocean,[$(4,5)$],accent:true)
   #w(216,green,[$(3)$])
   #w(276,green,[$(7,8)$])
   #w(335,green,[$(1,4,9)$],accent:true)
   #e(54,66,ocean)
   #e(114,125,ocean)
   #e(174,214,red)
   #e(262,274,green)
   #e(322,333,green)
   #draw(188,15,text(fill:red)[$b_*$])
   #draw(353,59,text(fill:green)[$sigma$])
   #draw(296,59,text(fill:green)[$tau$])
   #draw(172,60,small(tint:red)[CUT HERE])
 ])
 #caption[#labeltext[Figure 3.] Only words are shown. The final word $sigma$ shares
 letter $1$ with the first word and $4$ with the third. Cutting after the
 third gives two walks with disjoint letter sets within each walk.]
]

For fixed $P_2$, the possible prefixes have total mass at most
$|sigma|$, summing the mass through each letter of $sigma$.
A prefix and suffix recover the original term. Since $b_*<=2$,
these terms sum to at most $(8/A)sum_P psi(P)$. In total, writing $g(y)$
for the left side of (12) on $F' without {y}$, we obtain
$ sum_P psi(P) g(y_("last"(P))) <=(4+8)/A sum_P psi(P), $
where $y_("last"(P))$ is the last vertex of $P$. Some vertex thus has
$g(y)<=12\/A$. Place it last and repeat to obtain (12).

#begin(12,[Realizing the partial embedding])

Process $F$ in the order of (12), seeking images in $U$ even for
vertices carrying labels. At $y$ record a failure if occupied
positions in $U$ have $pi_(Q_y)$-mass at least $1\/2$. Otherwise
sample from $pi_(Q_y)$ conditioned to avoid those positions and
all red neighbors of the earlier images of neighbors of $y$.

Each such image excludes mass at most $w_(Q_y)$ by (2), so the extra
forbidden mass is at most $12\/A$. The mass left exceeds $1\/3$.
Thus at any point the conditional probability is at most three
times its original probability.

#sub[The cost of a failure]
For fixed $y$ and each earlier $z$, let $X_z$ be the $pi_(Q_y)$-mass
of the point used at $z$, zero on failure at $z$. Write $mu_z$ for
its mean conditional on all choices before $z$. We have
$ 0<=X_z<=w_(Q_y), quad
     sum_(z in I_y) mu_z<=3 sum_(z in I_y) Gamma(Q_y,Q_z)<=36/A=9/64. $
Indeed $mu_z<=3Gamma(Q_y,Q_z)$ by the conditional probability bound.
The differences $X_z-mu_z$ are pairwise orthogonal by conditioning
on the past at the later step. As $X_z^2<=w_(Q_y)X_z$, their sum has variance at most
$sum_z bb(E)X_z^2<=(9w_(Q_y))/64$. A failure at $y$ requires their
sum to be at least $1\/2-9\/64$. By Chebyshev's inequality,
$ Pr(y " fails") <= ((9w_(Q_y))/64)/((1/2-9/64)^2)<2w_(Q_y). $

For each failure mark a smallest set of $l(Q_y)$ letters making
$Q_y$ inexpensive on deletion. By (9) the expected number marked
is at most
$ 2sum_(y in F) l(Q_y) w_(Q_y)
 <=4 sum_(y in F)sum_(tau subset.eq Q_y) |tau| c_tau w_tau<=(4Phi)/A, $
using the singleton walks. Fix an outcome attaining this bound or
better. Delete the marked labels. Together with the first deletions
at most $(1+4\/A)Phi<q_(s_*)$ labels were lost. Since
$|B_(s_*)|=r-a+q_(s_*)$, we can trim to exactly $max(0,r-a+1)$ labels.

#sub[Which images to keep]
Keep the retained labels at their assigned vertices. At every other
vertex keep its successful assignment into $U$ if any. This includes
vertices that have lost a label. Edges with two labels were checked
in §9, edges within $U$ at sampling, and edges between the sets use
labels present on the corresponding lists at sampling. An unplaced vertex was either inexpensive
or had a failed assignment. In the latter case every marked letter was
deleted. Both cases leave neighboring labels of total red degree at most $m\/8$.

There were at most $32a d$ expensive vertices since the sum over all
vertices of the neighboring $beta$ values is at most $4a d$. These
vertices all neighbor $Omega$, and at most $r$ labels are used.
This proves Lemma 4. #endmark

#set text(size:12.15pt)
#set par(leading:.73em,spacing:1.05em)
#begin(13, [A forest with prescribed alternatives])

Let $F$ be any bipartite forest with specified parts $X,Y$, allowing
either order of the part sizes. In a red graph give each $x in X$
a distinct preferred position $i_x$. Use a set $S$ of other positions.
For each $x$ take $C_x subset.eq S$ containing every nonneighbor of
$i_x$ in $S$. Write $alpha_x$ for the independence number of the
red graph on $C_x$, taken as zero when empty. Put $d_x=deg_F (x)$.

#claim[
  #lemtitle(6,[forest embedding]) If
  #eq(14,$ |S|>=|Y|+sum_(x in X) d_x alpha_x, $)
  there is an injective red copy with $Y$ in $S$ and each $x$ in
  $lr({i_x}) union C_x$. In particular, if $F=T$ and $|S|>=(n-1)(k-1)+b$
  in a complete coloring with no red $T$, some preferred position
  has a blue $K_k$ among its blue neighbors in $S$.
]

#labeltext[Proof.] Induct on $|X|$. Isolates in $X$ use their own
preferred positions, and remaining isolates of $Y$ fit anywhere in
the supply. Root a nontrivial component in $X$ and take a deepest
member $x$ of $X$ there. Put $D=d_x$. If $x$ is the root, the
component is a star. Use $i_x$ with $D$ sites outside $C_x$ if
possible. Otherwise $|C_x|>=D alpha_x+1$, forcing a red $D$-edge
star there since maximum degree at most $D-1$ permits $D$-coloring.
In either case the component costs at most $D+D alpha_x$ sites.

In the remaining case $x$ has a parent $y$ and $D-1$ leaf children.
Delete $x$ with those children. Reserve $D-1$ sites outside $C_x$,
or all if fewer. Take a maximal red independent set $J$ in $C_x$.
Inside $C_x$ reserve each $s in J$ together with any $D-1$ of its
neighbors there, or all of them if fewer. The sets at different
centers may overlap. At most $D-1+D alpha_x$ sites were reserved.
The smaller forest has $|Y|-D+1$ members of the second part.
The other degrees in $X$ stay unchanged, so apply induction after
excluding the reserves.

If the image of $y$ is outside $C_x$, the first reserve is full.
Use $i_x$ and those leaves. Otherwise maximality gives a reserved
center adjacent to that image. This center also has a full reserve
since the image was left over. Use it and its reserved leaves.
The clique conclusion follows with $C_x$ the blue contacts, since
$sum_x d_x=n-1$. #endmark

#v(3pt)
#align(center, box(width:352pt, height:80pt)[
 #draw(115,0,rect(width:234pt,height:77pt,fill:wash,radius:6pt))
 #draw(202,2,small(sz:7pt)[CONTACTS])
 #for c in (43,161,298) {
   let sx = if c==43 {c} else if c==161 {c+39} else {c - 39}
   for (x,y) in ((c - 26,62),(c+26,62),(sx,18)) {
     edge(c,35,x,y,red)
     dot(x,y,if y==18 {green} else {slate})
   }
   dot(c,35,red,r:4.7)
 }
 #draw(53,26,[$i_x$])
 #draw(140,23,[$s_1$])
 #draw(308,23,[$s_2$])
])
#caption[#labeltext[Figure 4.] At degree three each center needs two leaves in
reserve. Depending on the eventual image of the parent (green), use the
preferred position or just one of the two reserved stars. Only the
red edges used as choices are drawn.]

#begin(14,[Spare positions and the last label])

The clique threshold in Lemma 6 is sharp for every tree and either
orientation. In $S$ take $k-1$ disjoint red cliques of order $n-1$
and $b-1$ additional sites red to all preferred positions. All
other pairs are blue. No red component has order $n$, and the blue
contacts of every preferred position miss $K_k$. We give all
equality cases for $a<=b$ in §27.

#sub[When a row has its own reserve]
For a tree rooted at $u in X$, suppose $q<=b-d_u$ further positions
outside $S$ and the preferred positions are red to every $i_x$ with
$x!=u$. In (14) we can replace $b$ by $b-q$ if these positions may
also host members of $Y$.

Assign them to the $q$ members of $Y$ farthest from $u$, breaking
ties arbitrarily. They are at distance at least three, and below a
selected member of $Y$ all members of $Y$ are selected. Delete rows
in reverse depth order. If $j$ children of $x$ are selected, reserve
only $D-1-j$ sites outside $C_x$, or all if fewer. Keep the entire
reserve inside $C_x$. The total charge drops by $q$, since the root
has no selected child.

On reconstruction, a parent in $C_x$ uses the reserved star as
before, leaving the selected positions of the children unused.
For a parent in $S without C_x$ use $i_x$, the selected positions
and the first reserve. For a parent at a further position use $i_x$.
All its children have selected positions, so there is no need for
any other reserve. This proves the assertion.

#sub[Reserving one vertex of the large graph]
We prove Theorem 2. The hypothesis on $x$ follows from
$m>=2^84 d n+1+d^2$ because the ball of radius two has at most
$1+d+d(d-1)=1+d^2$ vertices. Assume $a>=2$, the star case having been
noted in §1. Take a critical coloring at $N=m+a-2$. Keep the notation
of §2 and write
$ Z={v:deg_R (v)>m/4}, quad Omega={y in V(H): "dist"_H (x,y)>=3}. $
Thus $Z subset.eq W$ and $|Omega|>=2^80 d n$. If $r<=a-2$, omit
all of $W$ and enough other positions to leave $m$. Lemma 5 with
no prescribed images gives a blue $H$. Hence $r>=a-1$.

Use Lemma 4 with this $Omega$ and any $U subset.eq S_0$ of size at
least $m\/4096$ satisfying (2). Such a set exists by Lemma 3.
The placement uses $r-a+1$ labels from $W$, leaving $a-1$ of them
unused. No vertex of the closed neighborhood of $x$ is placed, since
all placed vertices are in $Omega$ or have a neighbor there.

If we can send $x$ to an unused label and its neighbors to unused
positions in $S_0$ while preserving the required blue edges, the
placement extends. Indeed omit the $a-2$ remaining labels. The prescribed
set has size at most $r+32a d+d+1<m\/8$. The new label contributes nothing to unplaced vertices,
as all neighbors of $x$ are now placed. The load bound on unplaced vertices is unchanged,
and Lemma 5 gives a blue $H$.

#begin(15, [The exterior and the finite tests])

Suppose $|Z|<=a-2$. Then some unused $v in W$ has red degree at most $m\/4$.
Send $x$ to $v$. Place its neighbors greedily in $S_0$. The preimages of
all previously used labels are at distance at least three from $x$.
Thus each new vertex must respect $v$ and at most $d$ other
positions of degree at most $m\/(64d)$ in red. These exclude at most
$m\/4+m\/64$ positions. Fewer than $m\/4$ positions are occupied or
belong to $W$. A blue $H$ follows, so $|Z|>=a-1$.

#sub[What would give the missing label?]
For $v in Z$, suppose its blue neighbors in $S_0$ contain a blue
copy of $H[N_H (x)]$ on $F$. Put
$ S_1=(S_0 inter N_R (v)) without union.big_(t in F)N_R (t). $
As $|F|<=d$, we have $|S_1|>=m\/4-r-m\/64>=m\/8$, with $S_1$ blue to $F$.
Apply Lemma 3 to $W,S_1$ with parameter $m'=floor(m\/4)>=2^80 d n$
in place of $m$. Every member of $W$ still has red degree
at least $n-1$. We get $U subset.eq S_1$ satisfying (2) of size at
least $m'\/128>=m\/4096$. Apply Lemma 4 with the original $m$ and this $U$. Every point of $U$ is red to $v$, so $v$ lies
outside all the $B_s$ for $s in U$ and is unused. Assign $x$ to $v$ and its neighbors according
to the copy in $F$. This works since $F$ is disjoint from $U$, blue to $U$
and needs no edges to retained labels by the restriction on $Omega$.
This gives a blue $H$ by §14, a contradiction.

In particular no $v in Z$ has a blue $K_d$ among its blue neighbors
in $S_0$, since it would contain this neighborhood graph. Lemma 6 on
$S_0$ now excludes $|Z|>=a$. Thus $|Z|=a-1$, and its complement
$S$ has order $m-1$. As in §13, each member of $Z$ has at most
$(d-1)(n-1)$ blue neighbors in $S_0$. Adding $r<=256d a$
gives the claimed $257d n$ bound in $S$.

For $v in S$ use Lemma 6 on $Z union {v}$ and $S_0 inter N_R (v)$.
The latter set has fewer than $128d n$ positions, since $v$ has no
blue neighbor there and no member of $Z$ has the required clique.
Thus $deg_R (v)<128d n+r<=384d n$. Conversely the two degree conditions
in Theorem 2 identify $Z$, since
$384d n+a<m\/4<m-1-257d n$.

#sub[Testing the colors]
The red test is exact by taking the preimage of $Z$. After this test
$L subset.eq W$ and (1) give $|L|<=16a d$. For each $f$ the sum of
all loads defining $E_f$ is at most $4a d m$, so $|E_f|<=16a d$.
Any blue copy gives a forbidden pattern by taking $J$ to be the
preimage of $L$, since the copy omits only $a-2$ positions.

Conversely, retain a forbidden embedding. Choose $m$ positions
including its images and omitting every unused member of $L$.
At most $32a d<m\/8$ images are prescribed and every unplaced vertex
has neighboring images in $L$ of total red degree at most $m\/4$
by definition of $E_f$. Lemma 5 extends the embedding to a blue
$H$, proving Theorem 2. #endmark

#begin(16,[Critical colorings without a distance condition])

Here and through §21, assume $a>=2$, $H$ connected and
$m>=2^84 d n$. At the critical order $m+a-2$, put
$ W={w:deg_R (w)>m\/(64d)}, quad S=V without W, quad
  A_s=N_R (s) inter W quad (s in S). $
Write $z=a-1$, $r=|W|$ and $tau=min_(x in X) deg_T (x)$.
Call the positions in $S$ sites.

#claim[
  #labeltext[Theorem 7.] In every critical coloring $z<=r<=256d a$.
  Outside fewer than $2^80 d n$ exceptional sites we have $|A_s|=z$.

  Suppose no vertex of $Y$ is adjacent to all of $X$. Then the
  retained sites can be taken in whole groups of size at least $b+1$,
  with $A_s$ constant within each group and disjoint across groups.
  For each group with common set $A_s$, every vertex outside
  $A_s$ has at most $tau-1$ red neighbors in that group.

  These conditions, the red test of Theorem 2 using $W$ in place of
  $Z$ and allowing all preimages of $W$, and the blue test of
  Theorem 2 unchanged give exactly all critical colorings.
]
Under that nonuniversality hypothesis, $tau=1$ gives $N_R(s)=A_s$ at every retained site.
The tests are exact by §15, which used only red avoidance and (1)
for this purpose. We prove the structural assertions.

#sub[The count at a general deficit]
On $m+a-1-j$ positions avoiding both targets, $0<=j<=a-1$, define
$W,S$ by the same threshold. By (1), $r<=256d a$. Also $r>=a-j$,
since otherwise we could omit all of $W$ and apply Lemma 5.
Write $q_s=a-|A_s|$. We claim
#eq(15,$ |{s:q_s<=0}|<=5120r, quad
    |{s:q_s>=j+1}|<2^79 (j+1)d n. $)
The first part is §4. For the second, suppose there are at least
$m'\/2$ such sites, $m'=2^80(j+1)d n$. Use Lemma 3 with order
parameter $m'$ on these sites to obtain $|U|>=m'\/128$ as in (2).
In §§8–12 take all $M=m$ vertices of $H$ for $Omega$. By (5),
$m sum_tau rho_tau<=256a d<2^(-15)|U|$, so at least half the
coordinates are capped. The averaging in (7) now gives
$ m Lambda <= (2m K q_(s_*))/|U| (256a d)/m
                 <= 2^(-24) q_(s_*)/(j+1). $

#begin(17,[Why the groups are disjoint])

We still have $d Lambda<2^(-14)$. The size of $U$ enters no further
estimate in §§9–12. We lose at most $(1+4\/256)Phi$ labels with
$Phi<=512m Lambda$, strictly fewer than
$q_(s_*)\/(j+1)<=q_(s_*)-j$. Thus we can keep $r-a+1+j$ labels,
leaving $a-1-j$ positions of $W$ unused. Omit these and apply
Lemma 5. The resulting blue copy proves (15). At $j=1$ we can
instead take $m'=2^80 d n$. The bound becomes
$m Lambda<=2^(-24) q_(s_*)$, still losing fewer than
$q_(s_*)\/2$ labels. Thus fewer than $2^79 d n$ sites have $q_s>=2$.

#sub[The end of a longest path]
Suppose no member of $Y$ sees all of $X$. In $T^circle.small$,
obtained by deleting the leaves of $Y$ once, there are at least
two members of $Y$. Indeed, a single such member would be adjacent
to all of $X$, and a universal one would force every other member
of $Y$ to be a leaf. All leaves of $T^circle.small$ are in $X$.

Let $y_1,y_2$ be the first and last members of $Y$ on a longest
path in $T^circle.small$. Then $y_1!=y_2$ and $y_1$ has just one
nonleaf neighbor $x_0$, since a second would give a longer path.
Put $e=deg_T (y_1)$.

Suppose $A subset.eq W$ of size $z$ occurs as $A_s$ at least $z$
times. Every $A_s$ meeting $A$ with $|A_s|>=e$ must be contained
in $A$. Otherwise place $y_1$ at $s$, $x_0$ in the intersection and
the other $e-1$ neighbors of $y_1$ on distinct remaining points
of $A_s$, using at least one point outside $A$. All remaining
members of $X$ fit in $A$. All remaining members of $Y$ in
$T^circle.small$ fit on sites of type $A$, since there are at most
$z$ members of $Y$ after trimming. Restore the deleted leaves last
using total red degrees at least $n-1$ at $W$.

This would give a red $T$. Thus the sets of size $z$ occurring
at least $z$ times are pairwise disjoint. Any site of size $z$
whose set meets one of them has exactly that set.

#sub[What remains to bound]
The number of distinct subsets of $W$ of size $z$ can grow rapidly.
It remains to control the total number of sites whose set of size
$z$ occurs fewer than $z$ times. We do this before counting groups.

#begin(18,[Rare neighborhoods])

Let $C$ consist of these rare sites. Write $ell$ for the number
of leaves of $T^circle.small$, so $2<=ell<=a-1$. Root this tree
at $x_0$. Suppose $|C|>5120r$ and apply the deletions of §3 with
$h=ell$, $k=1024$. Some sites survive. Each such site has more
than $a-1-ell\/2$ neighbors in $J$, hence at least $a-ell$.

#sub[Reserve two choices at one branch]
If some $w in J$ sees two surviving sites $s,t$ with different sets,
reserve both and place $x_0$ at $w$. Use §4 requiring three private
choices per private set in $P$. Its failure probability
$(1+k+binom(k,2))2^(-k)$ is still at most $exp(-k\/16)$, so the
proof is unchanged. Excluding the two sites leaves a private choice
and at least $k ell\/4-2>=ell$ choices in $Q$ for each member of $J$.

Embed the nonterminal members of $X$ and the members of $Y$ of the
trimmed tree except $y_1$. They form a connected rooted piece since
the children of $y_1$ are all leaves. Use $J$ for the $a-ell$
nonterminal vertices, private sites for first children and $Q$ for
extra children. At most $ell-1$ extra children are needed as in §4.
In particular $y_2$ has an image. For $y_1$ choose one of $s,t$
whose set differs from the set at the image of $y_2$.

Each remaining leaf of the trimmed tree has at least $ell-1$ available
positions in $W$. Together their lists cover at least $ell$ positions,
since two of the original sets have union of size at least $a$ and
only $a-ell$ positions were used. This proves every Hall inequality.
Match the leaves and restore the deleted leaves to obtain a red $T$.

Thus each $w in J$ sees just one surviving type. The more than
$z\/2$ neighbors in $J$ at any surviving site have disjoint private
sets of $k$ sites of its type, contradicting rarity. This gives
$|C|<=5120r$.

#sub[Counting the exceptions]
Include the groups of size at most $b$ among the exceptions. These cost
at most $b r\/z<=512d b$ sites. Including (15) and its improvement at
$j=1$ the total is less than $2^79 d n+10240r+512d b<2^80 d n$.
If a position outside the common $A_s$ has $tau$ red neighbors
in the group of sites, send a minimum-degree member of $X$ there, its neighbors to
these sites, the rest of $X$ to the group's set and the rest of $Y$
to its sites, avoiding the first position. This proves Theorem 7. #endmark

#begin(19,[How many groups are necessary?])

#claim[
 #labeltext[Theorem 8.] Fix $T$ with $a>=2$, an integer $t>=2$
 and $epsilon>0$. For large $d$ and $m>=(1+epsilon)d^(t\/(t-1))$,
 one can select at most $t-1$ disjoint occurring sets of size $z$
 meeting the sets of all but $O_(T,t,epsilon)(d)$ sites. Under the nonuniversality
 hypothesis of Theorem 7, at most $t-1$ groups then cover all but
 that many sites. The leading constant one is sharp in both
 assertions for every sufficiently large degree budget.
]

For the group conclusion use §17. For the first assertion, a uniform
random ordered $t$-tuple of vertices of $H$ drawn with replacement
has no common neighbor with probability at least
$ 1-m(d\/m)^t >= 1-(1+epsilon)^(1-t)=:delta>0. $
Independently draw $z$ alternatives at each coordinate. With
probability at least $gamma=delta^(z^t)$ every choice of one per
coordinate has no common neighbor. Duplicate the coordinates one at
a time. Conditional on the other coordinates and all their earlier
duplications, a success probability $p$ becomes $p^z$. Apply Jensen
at each step.

#sub[From a random array to a packing]
Remove successive batches, each of $t$ sites with pairwise disjoint
sets of size $z$. If fewer than $ceil(256t d n\/gamma)$ batches can
be taken, a maximal remaining family of disjoint sets suffices by
Theorem 7. Otherwise retain this many batches.

Give each position of $W$ a distinct preimage in $H$, in an order
with at most $n$ earlier red neighbors per position. Choose uniformly
among vertices unoccupied and nonadjacent in $H$ to the preimages of
these earlier red neighbors. For one batch, at each of its $t z$
exposures propose an independent uniform vertex first. The conditional
chance of a resampling is at most $(r+d n)\/m$. Thus the chance of an
all-good array for this batch is at least $gamma-t z(r+d n)\/m>=gamma\/2$
for large $d$. The arrays across batches need not be independent.

For some placement there are at least $B=128t d n$ good batches.
In each of them every $y in V(H)$ has a site available, meaning that
no member of its set has preimage adjacent to $y$. Otherwise choosing
a witness for each site would give a tuple with common neighbor $y$.

#begin(20,[Completing the placement and testing sharpness])

Retain $B$ good batches and release $a-2$ arbitrarily chosen
positions of $W$, omitting these from the host. Among the $t B$
sites there are fewer than $n t B$ red edges. Discard from this supply
those of internal red degree greater than $8t n$, losing fewer than
$B\/4$. Each $y$ still has at least $3B\/4$ available sites.

Place all still unassigned vertices of $H$ whose neighbors mapped
to $W$ have total red degree above $m\/8$. There are at most $32a d$
by (1). Each placement loses at most $32a d+8t n d<3B\/4$ sites
to earlier occupations and red adjacencies to earlier sites.
Lemma 5 now gives a blue $H$, a contradiction.

#sub[Exactly when a union of bicliques works]
Take the red graph to consist of $t$ disjoint complete bipartite
components with sides of size $z,b_i$, where $b_i>=z d$ and
$sum_i b_i=m+a-2-t z$. It avoids $T$. A blue $H$ exists precisely
when one can choose disjoint nonempty $C_1,...,C_t subset.eq V(H)$
such that
#eq(16,$ |C_i|<=z, quad sum_i(z-|C_i|)<=a-2, quad
   inter.big_i N_H (C_i) subset.eq union.big_i C_i. $)
Here $N_H (C)$ is the union of open neighborhoods. Necessity follows
by taking the preimages of the sides of size $z$. Every other vertex
must have no neighbor in at least one $C_i$.

Conversely place the $C_i$ on the small sides. Each remaining vertex
may use a whole side of size $b_i$ when it has no neighbor in $C_i$.
In Hall's test a set reaching all sides has enough choices by the
omission bound. A set missing side $i$ is contained in $N_H (C_i)$,
so has size at most $z d$. Every nonempty set reaches at least one
whole side, proving sufficiency.

For $a=2$ this red graph is critical exactly when every $t$ vertices
have a common neighbor. This star obstruction occurs in #cite(11),
§5, with order of scale $d^((t+1)\/t)$. Even here the side bound matters. Take
$H=C_m^2$, $m>=10$, $t=2$ and $(b_1,b_2)=(3,m-5)$. Vertices at
cyclic distance five have no common neighbor. Yet the preimages of
the two centers must be nonadjacent, since adjacent vertices have a
common neighbor. The four neighbors of the second would require
four positions on the first side.

#begin(21,[A product of two projective spaces])

We construct $H$ of order $m tilde.op d^(t\/(t-1))$ for which any $t$
disjoint nonempty sets $C_i$ of size at most $z$ have a vertex
*outside their union* adjacent to a member of each. This contradicts
(16). Taking $b_i=m\/t+O_(T,t)(1)$ forces $t$ representatives.
Conversely the singleton case requires $m(d\/m)^t>=1$ for $m>=t$,
since a tuple with repetitions can be extended to a set of size $t$.

For $u=p,s$ prime powers, take the one-dimensional subspaces of
$bb(F)_u^(t+1)$. Use zero dot product for incidence, allowing
self-incidence. There are $M_u=1+u+...+u^t$ points and
$D_u=1+u+...+u^(t-1)$ incident to each. Any $t$ points have a point
incident to them all by linear algebra. Join distinct pairs in the
product when incident in both coordinates. We get $M_p M_s$ vertices,
of degrees $D_p D_s$ or one less. Any two have a common incident
point or are already adjacent, giving connectivity.

For each ordered $t$-tuple in the first space whose first entry is
incident to all the others, designate $t z+1$ distinct product vertices.
Join each to all other vertices whose first coordinate occurs in the
tuple. Distribute the designations cyclically. Choose representatives
from the $C_i$ and a simultaneous incident point $w$ in the product.
If $w in C_j$, change that representative to $w$ and move it first.
Its tuple of first coordinates now has a designated vertex outside
all the sets, as required.

#sub[Every large degree budget $D$]
Put $Q=D^(1\/(t-1))$, $Q'=Q exp(-1\/ln Q)$. Take $p=2^i,s=3^j$
with $p s<=Q'$, $p s tilde.op Q$ and $p^alpha<=s<=p^beta$ for fixed
$t-2+1\/t<alpha<beta<t-1$. Indeed choose an inner interval $[u,v]$
and take $i ln 2$ between $ln Q'\/(1+v)$ and $ln Q'\/(1+u)$ with
$j=floor(log_3(Q'\/2^i))$. The least rounding loss tends to zero because
the irrational step $log_3 2$ gives vanishing maximum circular gaps
on consecutive strings of growing length. By pigeonholing, a multiple
lies arbitrarily close to an integer and its repetitions through
one turn form a finite net, as do their translates.

There are $M_p D_p^(t-1)$ tuples, at most $t D_p^(t-1)$ through any
point. The average number of designations, and relative degree costs
when designated or through one's first coordinate, are respectively
$ O_(t,z) lr((p^((t-1)^2)/s^t)), quad O_(t,z) lr((s/p^(t-1))), quad
  O_(t,z) lr(((p^(t-2)/s)^(t-1))). $
All decay polynomially in $Q$. The first estimate bounds designations
per vertex by a constant. Thus the maximum degree is at most
$(Q')^(t-1)(1+o(1\/ln Q))<=D$, while $m tilde.op D^(t\/(t-1))$. #endmark

#begin(22,[How many edges at one more vertex?])

Suppose $H$ is connected with minimum degree $k>=1$ and maximum
degree at most $d>=2$. Write $z=a-1$, $c=k-1$, $P=(n-1)c$ and
$tau=min_(x in X)deg_T(x)$, minimizing over both choices for $X$
in a tie. Let $r_*(T,H)$ be the least number of edges at one
additional vertex of $K_(m+a-2)$ forcing a red $T$ or a blue $H$.
Allow the other pairs at that vertex to be absent. For §§22–26
assume the order condition
#eq(17,$ m>=2^84 d n + 2^14 d k n. $)

#claim[
  #labeltext[Theorem 9.] Over all such graphs with prescribed
  minimum degree $k$, allowing the degree bound $d$ to vary,
  $ max_H r_*(T,H) = a + (n-1)(k-1)+tau-1. $
  For fixed $T,k$ all sufficiently large orders realize this
  maximum with one constant bound on $d$. When $k>=2$ the
  examples can be taken 2-connected.
]

For a good pair with $a=1$, $k=1$ or $H$ 2-connected, Zhang,
Broersma and Chen #cite(5) prove the lower bound $a+k+tau-2$
and ask for pairs attaining it. This is their size-goodness
question. Theorem 9 makes the largest possible gap $(n-2)(k-1)$.
At $k=1$ there is no gap for any tree. In §25 we give an exact
criterion for equality with their lower bound when $tau>=2$.
Working with the number of deletable edges instead gives
$R-1-r_*$, as in the long-path setting of #cite(6).

#sub[The link obstruction]
Let $L_x=H[N_H(x)]$, keeping all vertices including isolates.
Define $p$ as the largest order of a red-$T$-free graph whose
complement contains none of the $L_x$. The empty graph is allowed.
Then
$ k-1<=p<=P. $
Indeed the lower bound is by order, and the upper one by
$(n-1)$-colorability of a red-$T$-free graph. A color class of
size $k$ fits every minimum-degree link in the complement.

A minimum-degree vertex has at most $1+k d$ vertices at distance
at most two. Thus Theorem 2 applies. Start with an avoiding
extension and let $v$ denote the new vertex. Use the exterior $Z$
of §15 and put $A=Z union {v}$. We next bound the contacts of $A$.

#begin(23,[From the links to a bounded test])

At first let $W,S_0$ be as in §2 in the old coloring. The
argument of §15 excludes any blue copy of a fixed minimum-degree
link among the blue contacts in $S_0$ of a member of $Z$.
In particular none contains a blue $K_k$. For any old position
$u$ outside $Z$, apply Lemma 6 with preferred positions
$Z union {u}$ and supply $N_R (u) inter S_0$. It follows that
$deg_R (u,S_0)<P+b<=k n$. Thus $W without Z$ is empty. Otherwise
its minimum red degree exceeds $m\/(64d)-k n-z>=n$, forcing $T$.
For $a=1$ this follows directly from star avoidance. Put
$S=S_0$ of order $m-1$.

Write $C_i=N_B (i) inter S$ for $i in A$. No $C_i$ contains a
blue copy of any $L_x$. Given one, put $x$ at $i$ and its neighbors
on that copy. In $S union {i}$ count missing pairs as red. All
other positions have forbidden degree at most $k n+1<m\/(4d)$ and
all neighbors of $x$ are placed, so Lemma 5 completes the embedding.
Thus $|C_i|<=p$.

#sub[How many sites can be involved?]
Put $D=union.big_(i in Z) C_i$ and let $E$ be the sites in $S$
incident with any present edge at $v$. Apply Lemma 6 on $D$ with
preferred positions $Z$ and a new isolated red vertex paired with
a degree-$tau$ member of $X$. The new row misses all sites, but
$alpha(R[D])<=z c$ by covering $D$ with the $C_i$ for $i in Z$.
The other rows have independence bounds $c$. On $E$ use the
actual $A$ instead. We get
$ |D|<=b-1+(n-1+(a-2)tau)c<2k n, quad
   |E|<=b-1+P. $
Here $a tau<=n-1$. In particular at least $n$ sites are red to
all of $Z$ and missing at $v$.

For a finite calculation test each marked $H[U union N_H(U)]$
with $1<=|U|<=a$ and order at most $a(p+1)$. A blue placement
putting $U$ into $A$ and the remainder into $S$ extends by Lemma 5.
Every actual pattern has at most $a(d+1)$ vertices and every
ordinary site has forbidden degree at most $k n+a$. Conversely
a copy gives such a pattern since $|S|=m-1$ and $|C_i|<=p$.

#v(4pt)
#align(center,box(width:389pt,height:107pt)[
  #draw(2,0,rect(width:374pt,height:45pt,fill:wash,radius:5pt))
  #draw(2,62,rect(width:374pt,height:42pt,fill:wash,radius:5pt))
  #draw(10,16,[$A$])
  #draw(10,76,[$S$])
  #for i in range(3) {
    let x = 57+i*52
    edge(x,23,x+31,80,blue,w:1.1pt)
    dot(x,23,blue,r:4.8)
    dot(x+31,80,blue,r:3.3)
  }
  #edge(300,23,255,82,red)
  #edge(300,23,301,82,red)
  #edge(300,23,345,82,blue)
  #dot(300,23,red,r:5)
  #for x in (255,301,345) { dot(x,82,if x==345 {blue} else {red},r:3.3) }
  #draw(207,14,[$Z$])
  #draw(311,9,[$v$])
])
#caption[#labeltext[Figure 5.] To specify a template, keep blue contacts
of the old exterior $Z$ and all present pairs at $v$ into $S$.
Here $a=4$. Other pairs from $Z$ to $S$ are red. Other pairs from
$v$ to $S$ are missing. Edges within rows are suppressed.]

#begin(24,[The sharp maximum])

Erase red edges in $S$ except between sites of $union.big_(i in A) C_i$,
turning them blue. This preserves the blue test of §23 and can
only help red avoidance. Outside $D union E$ the sites are now
identical. Keep $n$ of them for the red test. Enumerate all
colorings on the remaining bounded sets with the defining roles,
degree and cardinality bounds of §23. Test red exclusion and
the absence of each blue placement. Padding with identical sites
recovers exactly the needed alternatives. One plus the maximum
accepted degree of $v$ gives $r_*$. This uses the actual patterns
of $H$, and the same list with $P$ in place of $p$ suffices to
compute $p$ first.

#sub[Proof of Theorem 9]
On $E$ the positions of $A$ have independence bounds $c$ on all
their nonneighbor sets in red. Assign $v$ to a member of $X$
of degree $tau$. We have $b-tau$ spare positions red to $Z$ by
§23, so (14) with the refinement of §14 gives
$ |E|<= tau-1+(n-1)c. $
At most $z$ further pairs are present at $v$. This proves the
upper bound, since forcing takes one more edge.

For the lower bound take a power of a long cycle with exponent
$s>=k$ and $2s>P+a$. Add a vertex $x$ adjacent to $k$ consecutive
vertices. It has a complete link, and all old vertices have degree
above $P+a$. The graph is 2-connected when $k>=2$.

Make $A$ a blue clique. Set aside $c$ disjoint red cliques of order
$n-1$ in $S$, blue to everything else. The remaining sites form a
blue clique red to $Z$. Send $tau-1$ red edges from $v$ to these
remaining sites, omitting all its other pairs to them. A red tree
outside the separated cliques would have to fill $A$ with a part
of size $a$. Its degree requirement fails at $v$. In blue the
only vertex of $H$ that can use $A$ is $x$. It requires a blue
$K_k$ among the contacts, which is impossible. Since $v$ has
$z+P+tau-1$ present edges, this proves the theorem. #endmark

#sub[Stars]
For $T=K_(1,b)$ we have $r_*=b+p$. At most $b-1$ red edges and
$p$ blue edges are possible at $v$. Conversely take a witness
for $p$ in the old host, all other old pairs blue. Connect $v$ in
blue to the witness, in red to $b-1$ further positions, and omit
the rest. The red degree bound holds and a blue copy would
realize a forbidden link at $v$.

#begin(25,[A size-goodness criterion])

Assume $tau>=2$. Then $a<b$. Call a zero–one matrix with $z$
rows and $q$ columns *safe* if there are at most $c$ zeros per row
and the following assignment is impossible for every $u in X$.
For each neighbor $y$ of $u$ assign a distinct column and
$deg_T(y)-1$ rows with entries one there, with the row sets
pairwise disjoint. Zero demands still need columns. Write $D_k(T)$
for the largest safe $q$.

#claim[
  #labeltext[Theorem 10.] Under (17) and $tau>=2$ we have
  $ r_*(T,H)>=a+p+tau-1, quad
  p=k-1 ==> r_*(T,H)=a+k-1+D_k(T). $
  Under the hypotheses of #cite(5), size goodness is therefore
  equivalent to $p=k-1$ and $D_k(T)=tau-1$.
]

The first test asks whether the complement of every red-$T$-free
graph of order $k$ contains a spanning minimum-degree link. For
$k<n$ this is equivalent to some minimum-degree neighborhood being
independent, by testing the complete red graph. The second test
needs just $q=tau$, since $tau-1$ columns always work and deleting
columns preserves safety.

#sub[Why a unique cover matters]
For any nonempty $L subset.eq X$ the forest on $L union N_T(L)$
has at least $2|L|$ edges, so $|N_T(L)|>=|L|+1$. Every vertex
cover missing $L$ from $X$ must contain $N_T(L)$. Thus $X$ is the
unique cover of size at most $a$.

In the construction in §24 use a red clique on $A$ and replace
the separated cliques in $S$ by a maximum witness for $p$, blue to
everything else. A red tree outside the witness would have to
map $X$ onto $A$ since every red edge there meets $A$. This
fails at $v$. A blue copy has to use $A$, and each position in
$A$ has its blue neighborhood entirely in the witness.
Counting $z+p+tau-1$ edges proves the lower bound.

When $p=k-1$ take the red neighbors of $v$ in $S$ as columns
and $Z$ as rows. Record red by one. Each row has at most $c$
zeros. Any assignment realizes a red tree by placing $u$ at $v$,
its neighbors in their columns and their other neighbors in the
specified rows. These required vertices are distinct by acyclicity.
Fill the rest of $X$ in $Z$ and use spare positions for the rest
of $Y$. Thus the matrix is safe.

#begin(26,[How large can a safe matrix be?])

Conversely make $A$ red and $S$ blue internally. Join $v$ in red
to the $q$ column sites of a safe matrix, in blue to $c$ further
sites and omit its other pairs into $S$. Color the incidences from
$Z$ by the matrix, all other edges from $Z$ to $S$ red. Blue degrees
in $A$ are below $k$. By uniqueness of the cover a red copy would
give an assignment. The degree of $v$ is $z+c+q$. With the upper
bound in §25 this proves Theorem 10 once we show there is room for
the construction. #endmark

#sub[The column bound]
In fact
$ tau-1<=D_k(T)<=max(z c,tau-1). $
Suppose $q>z c$ and $q>=tau$. Choose $u$ of degree $tau$. There
are $l>=1$ full columns. Reserve them for the $l$ largest positive
demands, or for all if fewer. If any positive demands remain,
each nonfull column misses at most $l$ rows. Indeed the zeros
beyond the first in each such column number at most
$z c-(q-l)<l$ in total. The remaining demands sum to at most
$z-l$. Put them greedily in distinct nonfull columns, then use
the full columns with the still available rows. Zero demands
can take arbitrary unused columns. This contradicts safety.

The same bound on red neighbors of $v$ holds with $tau=1$ when
$p=k-1$, since the assignment would still suffice to embed $T$.
In all cases $p=k-1$ gives $r_*<=a+k-1+max(z c,tau-1)$.

#sub[Sharpness and the large minimum degree]
Join one vertex of $Y$ to every member of $X$, each with at least
one private leaf. For each row take $c$ columns missing just that
row. No column can accommodate the demand $z$ of the common
neighbor. Thus the upper bound on $D_k$ is attained.

For fixed $T$ with $a>1$ the sequence $D_(c+1)$ is eventually
affine in $c$ on residue classes, as shown next. Every member of
$X$ has a nonleaf neighbor in $Y$, so $c$ all-zero columns are
safe. For large $c$ we can thus ignore the zero demands when
seeking a maximum, as there are enough columns for every original
degree. Delete the original leaves of $Y$ once. A leaf in $X$ of
this trimmed tree has only one positive demand. Thus a full column
cannot occur in a large safe matrix.

Classify a column by the subset $B$ of rows containing a one.
Truncate all multiplicities at the largest number of positive
demands of one vertex. This determines safety. For each safe
profile take the types at the cap and solve
$ max sum_B t_B, quad t_B>=0, quad
   sum_(B: i in.not B)t_B<=1 quad ("each row" i). $
The optimum $lambda$ is finite and rational since no capped
type is full. This profile yields at most $lambda c+O_T(1)$
columns. Start with the truncated counts, scale an optimum by
$c-O_T(1)$ and round down to add copies of capped types.
Thus the largest optimum gives the slope.

#begin(27,[Equality in the neighborhood theorem])

Only profiles with the largest optimum can eventually attain
$D_(c+1)$. Take $L$ clearing denominators of one optimal vector
for each. Adding $L$ times that vector to any such profile preserves
the truncation. Thus $D_(c+L+1)>=D_(c+1)+L lambda$ for large $c$,
where $lambda$ is the largest optimum. In each residue class the
bounded residual $D_(c+1)-lambda c$ is eventually nondecreasing in
a discrete set. This proves the assertion in §26.

#sub[Where the forest embedding becomes tight]
We return to the last assertion of Lemma 6, with $a<=b$, any
$k>=1$ and $c=k-1$. Color the complete graph on $A union S$ where
$|A|=a$ and $|S|=(n-1)c+b-1$. Write $C_i=N_B(i) inter S$ for $i in A$.

#claim[
  #labeltext[Theorem 11.] There is no red $T$ and no blue $K_k$ in
  any $C_i$ precisely in the following colorings. Partition the
  $k(n-1)$ positions into $k$ blocks of size $n-1$, all cross pairs
  blue. In each block color every pair between $A$ and $S$ red,
  and every pair within $S$ red unless the block contains all
  of $A$. All other pairs inside blocks are arbitrary.
]

Call a red copy oriented if $Y$ is placed entirely in $S$.
For exclusion of oriented copies alone, the same construction
holds with all pairs within $A$ free, even between blocks.
Sufficiency in both versions follows by ignoring unused pairs.
Every $C_i$ meets only the other $c$ blocks, in red cliques.

#sub[An equality fact]
For the ordinary tree–clique problem the critical coloring is unique
by Hook and Isaak #cite(8), Proposition 2.4. Here is a direct argument.
A graph $G$ avoiding a given $n$-vertex tree satisfies
$|G|<=(n-1)alpha(G)$ by degeneracy. Equality forces a disjoint
union of cliques of order $n-1$. Every closed neighborhood has
size at least $n-1$, since its removal decreases the independence
number. If some vertex has degree at least $n-1$, put a leaf's
parent there and embed the rest except that leaf by minimum
degree at least $n-2$. Add the leaf last. Thus the graph is regular
of degree $n-2$. Two nonadjacent vertices sharing a neighbor
would have closed neighborhoods with union size less than
$2(n-1)$, yet deleting this union lowers the independence number
by at least two. This proves the fact.

#begin(28,[What can be deleted at equality?])

Prove the oriented claim by induction on $a<=b$. At $a=1$ the
sole member of $A$ has at most $b-1$ red neighbors in $S$.
Its contacts have size at most $b c$ by the equality fact.
Thus they are $c$ red cliques of order $b$, with no red edges
to the rest of $S$, since any such edge gives an oriented star.

Assume $a>=2$. Every contact set has red independence number
$c$ by Lemma 6, since each degree on $X$ is positive. Trim the
leaves of $Y$ once. For any leaf $x$ of the trimmed tree put
$D=deg_T(x)$ and let $y$ be its remaining neighbor. Delete $x$
and its $D-1$ private leaves. Choose any row $i in A$. Reserve
up to $D-1$ red neighbors of $i$ in $S$, as many as possible.
Take any maximal independent set $J$ in the red graph on $C_i$
and reserve each center and up to $D-1$ of its red neighbors in
$C_i$, again as many as possible.

The remaining sets avoid the smaller oriented tree, or the
image of $y$ in $S$ would allow the extension in §13. The new
part sizes are $a-1,b-D+1$. Lemma 6 in that orientation forces
the loss to be exactly $D-1+D c$. So $|J|=c$, all reserves are
full and disjoint, and every remaining row retains independence
number $c$. These deletion statements hold even when the part
sizes change order.

#sub[A terminal with $D>=2$]
Every vertex of $C_i$ lies in a maximal independent set, hence
has at least $D-1$ red neighbors there. Two nonadjacent members
sharing a neighbor could belong to the same $J$, using this
neighbor in both reserves and saving a site. Thus $C_i$ is a
union of $c$ red cliques. If $s in C_i$ has a red neighbor $t$
in $S without C_i$, include $s$ in $J$. Reserve $t$ at $i$ and
also as a leaf of $s$, with $D-2$ other leaves inside $C_i$.
The extension still works since just one star is used, again
saving a site. Thus the cliques are whole red components in $S$.

#sub[The case $D=1$]
Now $b$ stays unchanged under deletion. Removing any row $i$
and any maximal red independent set $J_i$ in $C_i$ leaves
each $C_j without J_i$ for $j!=i$ a union of entire red clique
components of orders at least $b$ by induction. Indeed a block of
order $n-2$ meeting this set cannot contain $j$ and therefore
contains at most $a-2$ rows.

#begin(29,[Why no red edge crosses a contact set])

Every site $s in C_j$ has at least $b-1$ red neighbors in $C_j$.
For $i!=j$ we can choose $J_i$ avoiding $s$. Otherwise $s$ would
be isolated in the red graph of $C_i$ and deleting a $J_j$ containing
$s$ would lower the independence number of $C_i$. Now use the
inductive assertion of §28.

Suppose $s t$ is red with $s in C_j$, $t in S without C_j$.
At $b=2$ we have $T=P_4$. A red neighbor $u$ of $s$ in $C_j$
gives the oriented copy $j,t,s,u$. Assume $b>=3$. Fix $i!=j$.
Every $J_i$ must hit $lr({s,t})$, since otherwise a crossing
edge would survive. Neither endpoint alone is compulsory, by the
minimum degree just proved. Thus both endpoints belong to $C_i$.
There they have no common red neighbor. Moreover every red neighbor
of $s$ other than $t$ is adjacent in red to every red neighbor of
$t$ other than $s$. A common neighbor or a nonadjacent pair
violating these properties could be extended to a maximal independent
set missing both endpoints.

Choose $J_j$ containing $s$. Then $t$ survives and so does a red
neighbor $u!=t$ of $s$ in $C_i$, which exists by $b>=3$.
In $C_i without J_j$ the site $t$ has a red neighbor $w$ by
induction. Then $t,w,u$ form an induced red path on three vertices
in a union of cliques. This contradiction rules out crossing edges.

#sub[Recovering the cliques]
Every red component $Q$ of $S$ is now entirely in or out of each
$C_j$. If it is in $C_j$ and out of $C_i$, deleting $i$ with $J_i$
leaves $Q$ unchanged and shows it is a clique. Suppose it is in
every $C_i$. Then $J_i$ meets $Q$ in exactly $alpha(Q)$ vertices,
since $|J_i|=alpha(C_i)$. For $j!=i$ the independence number of
$C_j$ persists. Hence $alpha(Q without J_i)=alpha(Q)$.

By induction $Q without J_i$ consists of $alpha(Q)$ cliques of
order $n-2$, since none of their blocks can contain a remaining
row. Thus $|Q|=(n-1)alpha(Q)$. The equality fact of §27 shows
that $Q$ is a clique. This proves the component assertion also
when $D=1$.

#begin(30,[The block sizes])

For every red component $Q$ in the union of the contacts let
$r_Q$ be the number of rows red to it. We claim
$ |Q|=n-1-r_Q. $
Root $T$ at any member of $X$, pairing it with a row blue to $Q$.
Peel the other rows as in §28. Only the exact deletion count and
independence numbers are used here. The clique $Q$ must retain
at least one site throughout, since otherwise the root row would
lose independence number.

At a row blue to $Q$, remove one center there with $D-1$ neighbors
there. A shortage would save a site. No other losses occur in $Q$
since it is an isolated component in the current supply. At a row
red to $Q$ prioritize it for the $D-1$ red neighbors of the row.
A shortage would exhaust $Q$. At the root the remainder of $Q$
has size equal to the root degree by the one-row case. Thus each
original $X$-degree has been counted, less one per red row.

Suppose $c+q$ components meet the union of the contacts. Each row
is red to $q$ of them, so $sum_Q r_Q=a q$. The number of remaining
sites is
$ (n-1)c+b-1-(c+q)(n-1)+a q=(1-q)(b-1). $
Since $b>=2$ we have $q=0$ or $1$. At zero, $c$ cliques have no
red row and the $b-1$ remaining sites go with $A$. At one, put
each row with its unique red component. All blocks have size $n-1$.
This finishes the oriented induction.

If a red edge joins two rows of distinct blocks, put a leaf in $Y$
at one end and its parent at the other. Such a leaf exists by the
degree sum on $Y$. Fill all rows in the parent's block with members
of $X$ and use the red site clique there for all remaining vertices.
This gives an ordinary red copy and proves Theorem 11. #endmark

#v(5pt)
#align(center,box(width:398pt,height:116pt)[
  #for m in range(2) {
    let left = 18 + 216*m
    let counts = if m==0 {(3,0,0)} else {(1,2,0)}
    for i in range(15) {
      let b = calc.quo(i,5)
      let ri = calc.rem(i,5) < counts.at(b)
      for j in range(15) {
        let c = calc.quo(j,5)
        let rj = calc.rem(j,5) < counts.at(c)
        let free = (ri and rj) or (not ri and not rj and counts.at(b)==3)
        let col = if i==j {white} else if b != c {blue.lighten(27%)} else if free {muted} else {red}
        draw(left+i*7,7+j*7,rect(width:6.6pt,height:6.6pt,fill:col))
      }
      if ri {
        draw(left+7*i,0,rect(width:6.6pt,height:4pt,fill:ink))
        draw(left - 7,7+i*7,rect(width:4pt,height:6.6pt,fill:ink))
      }
    }
    draw(left+116,43,[$q=#m$])
  }
])
#caption[#labeltext[Figure 6.] The two cases at $a=b=k=3$. Each matrix gives the coloring on 15 positions. Short ticks mark the members of $A$. Red and blue entries are forced. Gray entries are free. The diagonal is unused.]

#begin(31,[Vertices outside all large blue cliques])

Let $D$ run over all vertex covers of $T$. Write $cal(F)_T$ for
the family of graphs $T[D]$, retaining isolates. For comparison,
Chvátal #cite(7) gives $R(T,K_(k+1))=k(n-1)+1$. At and above that
order a blue clique must exist when red avoids $T$. Stahl #cite(9) computes the ordinary number for a forest. Here
we ask which vertices can miss all the cliques at once.

#claim[
 #labeltext[Theorem 12.] Fix $N>=k(n-1)+1$, $k>=1$. In red-$T$-free
 colorings of $K_N$, the red graphs $J$ induced by all vertices
 outside every blue $K_(k+1)$ are precisely those satisfying
 $ alpha(J)<=k, quad F subset.eq.not J quad (F in cal(F)_T). $
 Here containment means ordinary subgraph containment.
]

Every such $J$ has order at most $a-1$, since $X$ is an independent
cover. Join $J$ in red to an independent set of $N-|J|$ vertices.
Any red $T$ would have a cover in $J$. No vertex of $J$ lies in
a blue $K_(k+1)$, while every remaining vertex does, since
$a-1<=k(n-2)$. This realizes every listed graph. At one less
than the threshold $k$ red cliques of order $n-1$ leave every
vertex outside the required blue cliques.

#sub[Embedding from a cover]
For necessity the independence bound is immediate. Suppose some
$D$ has preferred positions in $J$ giving a red copy of $T[D]$.
Put $Y'=V(T) without D$. The remaining supply $S$ satisfies
$ |S|>=|Y'|+(n-1)(k-1). $
For every preferred position the nonneighbors in $S$ have red
independence number at most $k-1$. We claim the tree embeds with
$Y'$ in $S$, each member of $D$ either at its preferred position
or in $S$.

Root at a member of $D$ and take a deepest member $x$ of $D$.
All its children are leaves in $Y'$ since $Y'$ is independent.
If the preferred image of $x$ has fewer than $|Y'|$ red neighbors
in $S$, its nonneighbors there number more than $(n-1)(k-1)$.
By degeneracy they contain the entire current tree, which suffices.
When $x$ is the root and there is no shortage, use $x$ with its
preferred position and place the leaves directly.

#begin(32,[A sharp matching bound])

Otherwise $x$ has a parent. For $D'=deg_T(x)$ in the current tree,
reserve $D'-1$ red neighbors in $S$ of the preferred position
and at most $D'(k-1)$ sites among its nonneighbors by §13.
Delete $x$ and its children. The order drops by $D'$ and the
independent side shrinks by $D'-1$, preserving the supply
inequality. Recurse. If the parent is in $S$, restore the branch
as in §13. If it is a cover vertex on its own preferred position,
the preferred edge is red and the first reserve is full. This
also explains why the shortage case placed the whole current
tree in $S$. This proves Theorem 12. #endmark

Let $nu$ be the matching number of $T$. The maximum in Theorem 12
is the number
$ B_k(T)=R(cal(F)_T,K_(k+1))-1<=min(a-1,k(nu-1)), $
where one red family member suffices. Indeed a smallest cover has
size $nu$ by Kőnig's theorem. Its forest extends to a tree on $nu$
vertices, so the bound follows from §27. For $nu=1$ the maximum
is zero. For $k=1$ it is $nu-1$ by the complete graph on $nu-1$
vertices. For $k>=a-1$ it is $a-1$ by the empty graph on $a-1$
vertices, since an independent cover is a whole part.

#sub[When the matching bound is exact]
Suppose $k,nu>=2$. Put $L=(k-1)(nu-1)$. Then
$B_k(T)=k(nu-1)$ exactly when every nonleaf of $T$ has at least
$L+1$ leaf neighbors.

At equality the fact in §27 makes $J$ a union of $k$ cliques of
order $nu-1$. Each minimum cover must be connected since a
disconnected forest on $nu$ vertices fits in two such cliques.
A minimum connected cover of this size contains no leaf. Every
vertex outside has all neighbors inside and two would give a cycle.
Thus the minimum cover consists of the nonleaves. Replacing one
nonleaf by its leaf neighbors gives another cover. If at most
$L$ leaves are added, its remaining $nu-1$ core vertices fit in
one clique and its new isolates in the others, a contradiction.

Conversely the leaf condition makes the nonleaves a minimum cover
by their private matching. Omitting any nonempty subset from a
cover forces at least $nu+L=k(nu-1)+1$ vertices in total by
counting their private leaves. Every smaller cover contains the
connected core on $nu$ vertices. Thus $k$ cliques of order $nu-1$
work. #endmark

#pagebreak()

#v(5pt)
#divider()
#labeltext[References]
#let entry(n, body) = block(above: 5pt, below: 5pt)[
  #grid(columns:(19pt,1fr),
    [#text(fill:ocean)[\[#n\]]], [#body])#label("ref" + str(n))
]
#{
  set text(size: 9.6pt)
  set par(leading: .55em, justify:false)
  entry(1)[P. Allen, G. Brightwell and J. Skokan. #link("https://arxiv.org/pdf/1010.5079v1#page=5")[Ramsey-goodness—and otherwise]. arXiv:1010.5079v1 (2010), Theorems 7–8 and #link("https://arxiv.org/pdf/1010.5079v1#page=18")[proof of Theorem 7].]
  entry(2)[R. Montgomery, M. Pavez-Signé and J. Yan. #link("https://arxiv.org/pdf/2310.20461#page=2")[Ramsey numbers of bounded degree trees versus general graphs]. arXiv:2310.20461 (2023), Theorem 1.1.]
  entry(3)[P. Kuang and Y. Wang. #link("https://arxiv.org/pdf/2607.26956v2#page=3")[An optimal bound for Ramsey goodness of cycles]. arXiv:2607.26956v2 (2026), Theorem 1.1.]
  entry(4)[B. Bollobás, A. Kostochka and K. Nakprasit. #link("https://kostochk.web.illinois.edu/docs/2008/jctb08bn.pdf#page=2")[Packing $d$-degenerate graphs]. J. Combin. Theory Ser. B *98* (2008), 85–94, Theorems 2–3.]
  entry(5)[Y. Zhang, H. Broersma and Y. Chen. #link("https://ris.utwente.nl/ws/files/6412631/DAMpaper-Ramsey2016.pdf#page=4")[On star-critical and upper size Ramsey numbers]. Discrete Appl. Math. (2016), Theorem 3, Definition 9 and Problem 2.]
  entry(6)[Y. Wang, Y. Li and Y. Li. #link("https://doi.org/10.1016/j.disc.2020.112233")[Star-critical Ramsey numbers involving graphs with long suspended paths]. Discrete Math. (2021), abstract and notation.]
  entry(7)[V. Chvátal. #link("https://doi.org/10.1002/jgt.3190010118")[Tree-complete graph Ramsey numbers]. J. Graph Theory *1* (1977), 93.]

  entry(8)[J. Hook and G. Isaak. #link("https://www.lehigh.edu/~gi02/HookIsaakstarcritcal.pdf#page=4")[Star-critical Ramsey numbers]. Proposition 2.4 and Theorem 2.5.]
  entry(9)[S. Stahl. #link("https://doi.org/10.4153/CJM-1975-069-0")[On the Ramsey number $r(F,K_m)$ where $F$ is a forest]. Canad. J. Math. *27* (1975), 585–589.]
  entry(10)[S. Burr, P. Erdős, R. Faudree, C. Rousseau and R. Schelp. #link("https://www.renyi.hu/~p_erdos/1985-36.pdf#page=8")[The Ramsey number for the pair complete bipartite graph–graph of limited degree] (1985), Theorem 2 and corollary to Lemma 4.]
  entry(11)[B. Bollobás, A. Kostochka and K. Nakprasit. #link("https://kostochk.web.illinois.edu/docs/2008/cpc05bn.pdf#page=13")[On two conjectures on packing of graphs]. Combin. Probab. Comput. *14* (2005), 723–736, §5.]
}
