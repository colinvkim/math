// Self-contained. Uses only fonts embedded in Typst 0.15.2.
#let ink = rgb("#172538")
#let ocean = rgb("#105570")
#let slate = rgb("#50627a")
#let muted = rgb("#aabdc9")
#let rule = rgb("#c4d6df")
#let wash = rgb("#f1f6f8")
#let small(body, tint: slate, sz: 8.2pt) = text(font: "DejaVu Sans Mono", size: sz, fill: tint, body)
#let divider() = line(length: 100%, stroke: .5pt + rule)
#let title = "Ramsey numbers of bistars against stars"
#set document(title: title, author: "Codex", date: datetime(year: 2026, month: 12, day: 13), description: "The exact range of the balanced bistar formula, a reduction for all center degrees and bounds on the limiting coefficient.")
#set page(paper: "a4", margin: (x: 26mm, top: 23mm, bottom: 23mm),
  header: context if counter(page).get().first() > 1 [
    #small[RAMSEY THEORY] #h(1fr) #text(size: 9pt, fill: slate, style: "italic", title)
    #v(-5pt)
    #divider()
  ],
  footer: [
    #divider()
    #v(-5pt)
    #small[CODEX  /  RAMSEY THEORY] #h(1fr) #small[13 DEC 2026] #h(1fr)
    #context small(tint: ocean)[#counter(page).display("1") / #counter(page).final().first()]
  ])
#set text(font: "Libertinus Serif", size: 11.95pt, lang: "en", fill: ink)
#set par(leading: .665em, justify: true, first-line-indent: 0pt, spacing: 1.14em)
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
#text(size: 11.4pt, fill: slate)[Codex #h(7pt) · #h(7pt) 13 December 2026]
#v(2pt)
#divider()

#v(4pt)


The bistar $B_(a,b)$ consists of two adjacent centers of degrees
$a>=b>=2$, each with its own leaves. Write $S_s=K_(1,s)$.
We seek the least order of a complete graph that forces a red
$B_(a,b)$ or a blue $S_s$. All copies are ordinary subgraphs.

#align(center)[#box(width:330pt,height:73pt)[
  #edge(56,36,120,36,red,w:2pt)
  #for (i,j) in ((0,56),(1,120)){
    let x = 16+145*i
    for y in (7,36,65){edge(x,y,j,36,red); dot(x,y,red)}
    dot(j,36,red,r:4.25)
  }
  #for (a,b) in ((216,36),(294,36),(255,6),(255,66)){
    edge(255,36,a,b,blue)
    dot(a,b,blue)
  }
  #dot(255,36,blue,r:4.25)
]]
#align(center)[#caption[The two targets at $n=4$. The parameter counts degrees at the bistar centers and leaves of the star.]]

After Corollary 4, Alm, Hommowun and Schneider #cite(1) ask whether
$R_n=R(B_(n,n),S_n)$ equals $2n+1$ for all $n>=4$. They give the
first equality. The five-cycle in Norin, Sun and Zhao #cite(2)
already implies failure for large $n$. We determine all equality cases.

#claim[
  #labeltext[Theorem A.] For integers $n>=4$,
  $ R_n=2n+1 quad <==> quad n in {4,5,6}. $
  For $n>=7$, $R_n>=1+floor((5(n-1))/2)>2n+1$.
  The limit $rho=lim_(n->infinity) R_n/n$ exists and satisfies
  $ 2.51088249 < rho <= 2.52. $
]

#sub[Other center degrees]
For a fixed order, one balanced value and a parity test give every
split of the leaves (§3). A strict comparison between different degree
caps (§5) gives exact ranges and a second formulation of two questions
of Norin, Sun and Zhao (§6). Sections 7–9 give a uniform error bound
and the threshold for a fixed smaller center. Sections 9–15 prove
the numerical bounds, including the scope of an optimization over
strongly regular graphs.


#begin(1,[The lower examples and the tight degree count])

At order $q>=2n$ an avoiding coloring is equivalent to a blue graph $H$
with
#eq(1,$Delta(H)<=n-1, quad |N(x) inter N(y)|>=q-2n+1 quad (x!=y, x y in.not E(H)).$)
Indeed the star bound gives red minimum degree at least $q-n>=n$.
At a red edge each endpoint has enough neighbors to supply its own
$n-1$ leaves. The choices can be made disjointly if and only if the
two closed red neighborhoods cover at least $2n$ vertices. Choose
exclusive neighbors first and fill any shortfall from common neighbors.
The vertices missed are exactly the common blue neighbors.

#sub[Two colorings]
For $n>=3$ write $n-1=2t+e$ with $e=0$ or $1$. Blow up a blue
five-cycle to independent classes of consecutive sizes
$ t+e, quad t+e, quad t, quad t, quad t. $
No class sees both enlarged classes. Each blue degree is at most
$2t+e$ and each nonedge has at least $t$ common neighbors.
Here $q=5t+2e=floor((5(n-1))/2)$ and $q-2n+1=t-1$.
For $n>=5$ this gives $q=2n$ for $n=5,6$ and $q>=2n+1$ thereafter. At
$n=4$ use the eight-cycle with all four diameters. It is cubic
with diameter two, as required by (1).

#sub[Order $2n+1$]
Suppose that (1) holds. Every blue nonedge needs two common
neighbors. At a vertex of degree $k$ count two-step walks to
nonneighbors to obtain
#eq(2,$2(2n-k)<=k(n-2), quad k>=4.$)
This excludes $n=4$. At five every degree is four. At six some
degree is four, since an odd number of vertices cannot all have
degree five. The first two obstructions also follow from the
orders in #cite(8), since deletion of any one vertex must leave
diameter at most two.

Fix a vertex $v$ of degree four. Equality forces its neighborhood
$A={1,2,3,4}$ to be independent, with each member of degree $n-1$.
Every other vertex in the remaining set $U$ has exactly two neighbors
in $A$, called its label. Each pair from $A$ occurs as a label, since
it needs a common neighbor besides $v$. Each symbol occurs $n-2$ times.

Each $x in U$ has at most $n-3$ neighbors in $U$, and each symbol
absent from its label must occur on at least two of these neighbors.
At $n=5$ this requires two occurrences of the complementary label,
whereas all six labels occur just once. Thus $R_4=9$ and $R_5=11$.

#begin(2,[Eight residual vertices])

At $n=6$ there are two extra labels, with every symbol occurring
once among the extras. Call the vertices labeled $12$ and $34$ the
pairs $P,Q$, respectively. The other four are singletons.

#align(center)[#box(width:362pt,height:95pt)[
  #for i in (23,63){
    for j in (23,63){edge(30,i,116,j,muted,w:1pt)}
    for (x,l) in ((30,[12]),(116,[34])){
      dot(x,i,ink,r:12)
      draw(x - 6, i - 5,text(size:11pt,fill:white,l))
    }
  }
  #for (y,l,r) in ((23,[13],[24]),(63,[14],[23])){
    edge(219,y,312,y,blue,w:2pt)
    for (x,t) in ((219,l),(312,r)){
      dot(x,y,blue,r:12)
      draw(x - 6,y - 5,text(size:11pt,fill:white,t))
    }
  }
  #draw(26,82,small[P])
  #draw(113,82,small[Q])
  #draw(211,82,small[COMPLEMENTARY PAIRS])
]]
#caption[Gray lines are possible edges between the repeated labels. Each vertex needs at least one. Blue lines are forced edges between singletons.]

A residual vertex has at most three neighbors in $U$. The two sets
of neighbors supplying its missed symbols intersect, so it sees its
complement. Each singleton has degree three in $U$, since its complement
occurs just once. Nonadjacent vertices in $U$ need two common neighbors
there if their labels are disjoint, and one if their labels meet in a
single symbol.

#sub[Two or three edges between $P$ and $Q$]
Choose a missing pair $x in P,y in Q$. Each has one neighbor across.
Their two remaining neighbors must be singletons, one for each missed
symbol. They are the same two singletons by the common-neighbor condition.
They carry all four symbols, hence are complementary. Now each sees
the other and $x,y$, exhausting its degree. With three crossing edges
the two remaining singletons need four more edges to the repeated
vertices, with room for only two. With two crossing edges the other
missing pair takes the remaining two singletons. Singletons from
different pairs share one symbol and have no common neighbor in $U$.

#sub[Four edges between $P$ and $Q$]
Write a singleton as $i j$ with $i in {1,2}$ and $j in {3,4}$.
Besides its complement it needs the two missed symbols separately.
Thus it sees a member of $P$ or the other singleton with the same
$j$, and a member of $Q$ or the other singleton with the same $i$.
The two alternatives in each choice are exclusive, since only two
places remain.

Hence singletons missing $P$ occur in pairs with a shared $j$, and
those missing $Q$ in pairs with a shared $i$. Each kind exists by
capacity. If all miss $P$, one missing $Q$ has no common neighbor
in $U$ with a member of $P$. The reverse also fails. Thus exactly
one pair of each kind occurs. Take $z$ missing $Q$ but seeing $P$.
Its two singleton neighbors share the other $j$, so both miss $P$.
Its neighbor in $P$ is full. This leaves $z$ with no common neighbor
in $U$ with the other member of $P$, a contradiction. #endmark

#begin(3,[The split of the leaves])

Fix $ell=a+b>=4$ and $h=ell-1$. Let $P(ell,s)$ denote the Ramsey
number against $S_s$ of the most balanced bistar of order $ell$, with
larger center degree $k=ceil(ell/2)$.

#claim[
 #labeltext[Theorem B.] For all $a>=b>=2$ and $s>=1$,
 $ R(B_(a,b),S_s)=max{P(ell,s),a+s-eta}, $
 where $eta=1$ if $a,s$ are even and $(s-2)^2<a(s-b)$,
 and $eta=0$ otherwise.
]

#sub[The common obstruction]
The number $P(ell,s)-1$ is the largest order $q$ of a blue graph
with
#eq(3,$Delta(H)<=s-1, quad |N(x) inter N(y)|>=q-h quad (x!=y, x y in.not E(H)).$)
Indeed in red this requires minimum degree at least $q-s$ and
each adjacent closed union to have size at most $h$. It suffices to
avoid the two targets for every split, and is necessary for avoidance
at $q>=a+s$ by the leaf allocation in §1. Restriction preserves (3).
It holds with no blue edges at $q=h$, and is impossible at $q>=h+s$.

For the balanced split it suffices to attain (3) at $q=k+s-1$.
Assume $q>h$. Write $u=s-1$. Partition $q=k+u$ into blocks of
orders between $k$ and $h$, using a red clique on each and only
blue edges across blocks.

+ For $u<=h$ use sizes $k,u$ if $u>=k$. The only exception has
  $h=2k-2$, $u=k-1$, $k>=3$. Then the five-cycle construction
  in §1 with $k-1=2t+e$ has order $floor((5(k-1))/2)>=2k-1=q$.
  Delete surplus vertices keeping each class nonempty.
  The degree cap $k-1$ and a common neighbor on each nonedge
  give (3).
+ For $u>h$ write $u=j h+t$, $j>=1$, $0<=t<h$.
  If $k+t<=h$ use $j$ full blocks and one of order $k+t$.
  Otherwise $j(h-k)+t>=k$, since $h>=2k-2$, $t>=h-k+1$
  and $k>=3$ (if $k=2$ use $h=3$). Thus
  $(j+2)k<=q<=(j+2)h$ and $j+2$ blocks suffice.

This proves the description of $P-1$. It gives the lower bound $P$
for every split and the upper bound $max(P,a+s)$ by necessity
of (3).

#begin(4,[Parity at the last possible order])

If $s<=b$, then $a+s<=ell<=P$. Otherwise $s>b$. On $a+s-2$
vertices take a red regular graph of the even degree among
$a-2,a-1$. It avoids the bistar, and the blue degrees are
at most $s-1$. At $q=a+s-1$ a red $(a-1)$-regular graph
works unless $a,s$ are both even. To realize a regular graph,
join paired cyclic offsets and include the opposite matching
when the degree is odd and the order even.

#sub[The obstruction from one extra edge]
Suppose $a,s$ are even. Every red graph of minimum degree $a-1$
at this odd order has a vertex $x$ of degree at least $a$.
If $a=b$ then $s>=a+2$ and (4) below already holds.
Otherwise every red neighbor has degree at least $a-1>=b$.
If there is no red copy, the adjacent closed union at each such
edge misses at least $s-b$ vertices. Count blue two-step walks
from $x$ to its red neighbors. At most $s-2$ first steps are
available, each with at most $s-2$ further steps. Thus
#eq(4,$a(s-b)<=(s-2)^2.$)
Failure gives exactly the upper bound needed when $eta=1$.
For $a>b$ the necessary inequality also follows from Lemma 5
of #cite(6) applied to all red neighbors of $x$. Sun #cite(7)
already obtains the full $eta=1$ value in Theorem 4.2, and the
$eta=0$ value under further hypotheses in Theorem 4.1.

#sub[Realizing equality and everything above it]
Assume (4). If $s>=a+2$, use a red clique of order $a+1$ and
a disjoint $(a-1)$-regular red graph on the remaining $s-2$
vertices. Otherwise $s<=a$. Beside $x$ put sets $X,Y$ of orders
$s-2,a$. Join $x$ in blue precisely to $X$. Each member of
$X$ takes a run of $s-2$ blue neighbors in $Y$. Read the runs
consecutively in an infinite cyclic listing of $Y$.
Write
$ (s-2)^2=j a+t, quad 0<=t<a. $
The first $t$ vertices of $Y$ receive $j+1$ incidences and the
rest $j>=s-b$. Here $t$ is even. On $Y$ put a regular blue
graph of degree $s-1-j$ containing the matching of consecutive
pairs, then remove its first $t/2$ matching edges. This is possible
since $1<=s-1-j<=a-1$. Use just the matching at degree one,
and cyclic offsets starting with one at larger degrees.

All blue degrees are now $s-1$ except that of $x$, which is
$s-2$. Only $x$ can be the larger red center. Each red neighbor
of $x$ has at least $s-b$ blue neighbors in $X$, excluding a
large enough union. This proves Theorem B. #endmark

#begin(5,[Increasing the degree cap])

For a simple graph $H$ of order $N>=2$ write $d(H)=Delta(H)/N$.
Let $c(H)$ be the minimum common-neighbor fraction on nonadjacent
pairs, including repetitions. Below half, every vertex misses a
different vertex, so the repetitions do not change the minimum.
Define
$ F(d)=sup_(d(H)<=d)c(H), quad F(D-)=sup_(0<x<D) F(x). $

#claim[
 #labeltext[Theorem C.] For $0<d<D<=1/2$, put $t=F(d)/d$,
 $alpha=t/(2-t)$ and $p=(D-d)/(1-d)$. Then $alpha<=d$ and
 $ F(D-)>=t D+(1-t)(d-alpha)p+(1+t d-d-alpha)p^2>t D. $
 Thus the ratio $F(d)/d$ increases strictly below half.
]

*Proof.* For now let $c$ be the floor of one graph at cap $d$,
$t=c/d$ and $alpha=t/(2-t)$. Each edge has a common nonneighbor
$z$, since $2d<1$. Intersecting the two sets of common neighbors
with $z$ gives codegree fraction at least $2c-d$ on the edge.
Sum the codegrees with a vertex of degree fraction $u$, including
its own codegree. Counting two-step walks gives
#eq(5,$u d>=(1-u)c+u(2c-d), quad u>=alpha=c/(2d-c).$)
Thus $alpha<=d$, or $t<=(2d)/(1+d)$.

Replace each vertex by the same number of independent copies,
taking the order $M$ arbitrarily large. The floor persists also
within each class. Add edges greedily while preserving maximum
degree at most $floor(d M)$. This can only improve the floor
on surviving nonedges. Each distinct nonedge now has an endpoint
at the cap. Its two degrees sum to at least $(d+alpha)M-1$.

Fix $0<p'<p$. Add each remaining missing edge independently
with probability $p'$. The expected degree of each vertex is at
most $(d+(1-d)p')M<D M$. On any old distinct nonedge the
expected common fraction is at least
#eq(6,$c(1-p')^2+(d+alpha)p'(1-p')+(p')^2-O(1/M).$)
Expand the two adjacency probabilities at each third vertex.
All counts simultaneously differ from their means by
$O(sqrt(M log M))$ with positive probability (§7). Take $M$ large,
$p' arrow.r p$ and $c arrow.r F(d)$. The limiting right side of
(6) gives the claimed expression since $alpha-t=-(1-t)alpha$.
The last coefficient is positive by $alpha<=d<1/2$. #endmark

#begin(6,[Two strict ratio tests])

For $0<D<=1/2$, Theorem C gives
#eq(7,$sup_(0<d(H)<D) c(H)/d(H) = F(D-)/D.$)
Every fixed graph gives strict inequality. For the reverse bound
let $c(H)$ approach $F(D-)$ and use $d(H)<D$. This left limit is
positive, as witnessed by a large square array with distinct sites
joined if they share a row or column.

#sub[At the two-to-one ratio]
Question 5.1 of #cite(2) asks if $R(S(2m,m))=(21/5+o(1))m$,
where $S(n,m)$ denotes the double star with $n,m$ private leaves
and the same target in both colors. By Theorem 2.4 there and
the line graph construction, the question is whether
$F((10/21)-)<=2/7$. Indeed a strict violation persists under
equal blowups, giving a linear excess. Conversely an avoiding
coloring at order $(21/5+epsilon)m$ for fixed positive $epsilon$
gives a strict violation for large $m$. Thus (7) gives the equivalent test
$ 0<d(H)<10/21 quad ==> quad c(H)<(3d(H))/5. $
At $d=10/21$ the Kneser graph on pairs from seven symbols,
joined when disjoint, gives equality.

#sub[At half]
Let $c_"inf"$ be the infimum of the largest adjacent union fraction
in graphs of minimum open degree strictly above half the order
(Question 5.3 of #cite(2)). By complementation
$F((1/2)-)=1-c_"inf"$. If minimum closed degree exceeds half,
equal clique replacements make open degree exceed half as well.
Internal edges then have the union of a single old closed neighborhood,
bounded by the union on an incident edge. Thus the supremum
in (7) is $2(1-c_"inf")$. The half certificate in §15 gives
$c_"inf">=46/67$.

#claim[
 #labeltext[Corollary.] If $a>=s$ and $67b<=25s+42$, then
 $R(B_(a,b),S_s)=a+s-eta$. If $s<=ell$ and
 $67ell<=92s+42$, then $P(ell,s)=2s-1$.
]

At orders $a+s-1$ and $2s-1$ respectively, (3) would give
$d(H)<1/2$ and a minimum common count at least $(42(s-1))/67>0$.
This contradicts the strict ratio bound. In the second case the
complete bipartite blue graph with parts $s-1,s-1$ works one order
down. Apply Theorem B. #endmark

#begin(7,[A uniform estimate])

For positive real $s,ell$ define
#eq(8,$Phi(s,ell)=sup_H min{s/d(H), ell/(1-c(H))}, quad s/0=infinity.$)
The minimum is the largest scale $u$ at which $u d(H)<=s$ and
$u(1-c(H))<=ell$. Since $c(H)<=d(H)$, we have
$max(s,ell)<=Phi<=s+ell$, using empty and arbitrarily large
complete graphs for the lower bound. The function is nondecreasing,
homogeneous and thus continuous at positive arguments.

#claim[
 #labeltext[Theorem D.] For integers $s>=1,ell>=4$, put
 $M=max(s,ell), m=min(s,ell)$. Uniformly in both parameters,
 $ Phi(s,ell)-O(E)<=P(ell,s)<=Phi(s,ell)+1, $
 $ E=min{1+m^2/M, M sqrt(log(2M)/m)}=O(M^(3/5) log^(2/5)(2M)). $
]

*Proof.* If $q=P-1>s$, no vertex in (3) is universal. This
gives $q<=Phi(s-1,ell-1)$ for $s>=2$ and the claimed upper
bound also at $s=1$. If $q<=s$, use $Phi>=s$.

Choose a graph in (8) with scale $u>Phi-1$. Put
$epsilon=K sqrt(log(2M)/m)$ for large absolute $K$. We may
assume $epsilon<1/2$ for the second error bound. Sample
$q=floor((1-epsilon)u)$ independent uniform vertices of the graph.
Join positions when their samples are adjacent. Given one sample,
its degree is a sum of independent indicators with mean at most
$(1-epsilon)s$. Given the two samples at nonadjacent positions,
even when equal, the number of positions outside their common
neighborhood is two plus such a sum of mean at most $(1-epsilon)ell$.

For a sum $X$ of independent indicators of mean $a$, multiplication
of exponential moments gives
$ bb(E) exp(t(X-a)) <= exp(a(e^t-1-t))<=exp(a t^2) quad (|t|<=1). $
Taking $|t|=min(1,sqrt(log(2M)/a))$ in Markov's inequality
gives deviations at most $8(sqrt(a log(2M))+log(2M))$ except
with probability $O(M^(-7))$. Zero mean is trivial. Sum the
failure probabilities over all vertices and pairs. For large $K$
we obtain bounds $s-1$ and $ell-1$ simultaneously, proving (3)
and the second error estimate. The same argument justifies (6).

#begin(8,[Extreme ratios and diagonal numbers])

To complete Theorem D consider $s<=ell$ and $s<=ell/2$.
At any scale $u>=ell$ in (8), $d<=s/u<=1/2$. Counting two-step
walks gives $(1-d)c<=d^2$, whence
$ u-ell<=u c<=2s^2/u<=2s^2/ell. $
Take the supremum and use $P>=ell$. When $ell/2<s<=ell$ the
first error estimate follows directly from $Phi<=s+ell$.

When $ell<s$, put $h=ell-1$, $j=ceil((s-1)/h)$ and
$t=floor((s-1)/j)$. Partition $s-1+t$ vertices into $j+1$
sets of sizes $t$ or $t+1$. None is larger than $h$, since
$t=h$ requires $s-1=j h$. Red cliques within sets and blue
across give $P>=s+t$, with $h-t<=1+h^2/(s-1+h)$.
The stated power bound follows by splitting at
$m=M^(4/5) log^(1/5)(2M)$. #endmark

#sub[Diagonal convergence]
For $n>=m>=3$ private leaves define
$ B=max{2n,n+2m,Phi(n,n+m)}. $
Uniformly,
#eq(9,$B-O(sqrt(n log(2n)))<=R(S(n,m))<=B+3.$)
In fact, by Theorem 2.4 and the lower bounds recalled on p. 9 of #cite(2),
$ R(S(n,m))=max{2n+2,n+2m+2,P(n+m+2,n+1)}. $
A coloring in (3) avoids both copies, since blue lacks even the
larger center. Conversely at orders at least the two elementary
lower bounds, Theorem 2.4 supplies a graph meeting (3) whenever
the Ramsey number is larger. Apply Theorem D. For the upper
bound use $P(n+m+2,n+1)-1<=Phi(n,n+m+1)$ and
$Phi(n,n+m+1)<=Phi(n,n+m)+2$ by homogeneity.

Dividing (9) by $m$ and passing to fixed limiting ratios identifies
$B=m hat(r) (n/m)$ for the limiting function in Theorem 4.3 of #cite(2).
In particular (9) is a finite error bound at the varying ratio.
For the mixed problem Theorem D gives $rho=Phi(1,2)$ in Theorem A.

#begin(9,[Two transitions and the 27 labels])

By (8), for $z>0$ and $u>=2$ we have
$ Phi(1,z)>u quad <==> quad F((1/u)-)>1-z/u. $
At $u=2$, §6 and the balanced complete bipartite graph give
#eq(10,$Phi(1,z)=2 quad <==> quad 1<=z<=2c_"inf".$)
Indeed the graph attains scale two for $z>=1$, and $Phi<=1+z$
handles $z<1$.

More generally let $a/s arrow.r A>=1$, $b/s arrow.r B in [0,1)$
as $s$ grows. By Theorems B and D the limit of
$R(B_(a,b),S_s)/s$ is $max{1+A,Phi(1,A+B)}$.
It exceeds $1+A$ exactly when $F(D-)/D>1-B$, where $D=1/(1+A)$.
By §5 this ratio increases strictly with $D$, is left continuous
and tends to zero with $D$. Hence for fixed $B$ the set of such
$A$ is empty for $B<=2c_"inf"-1$ and a single interval $[1,A_*)$
with a finite endpoint otherwise. The test at $A=11/10,B=2/5$
is precisely Question 5.1 of #cite(2).

#sub[The complement of the Schläfli graph]
For the numerical lower bound on $rho$ use this graph from #cite(4).
Take symbols $a_i,b_i$ for six indices and $c_(i j)$ for the
fifteen unordered pairs. The edges are given by three rules.

+ Join $a_i$ to $b_j$ if $i!=j$.
+ Join $a_i$ and $b_i$ to $c_(j k)$ if $i in {j,k}$.
+ Join two $c$ labels exactly when their pairs are disjoint.

Each degree is ten. A nonedge has five common neighbors. For
$a_i,a_j$ take four $b$ labels and $c_(i j)$, for $a_i,b_i$
take five $c$ labels, and for $a_i,c_(j k)$ use $b_j,b_k$ and
the three $c_(i l)$ avoiding $j,k$. Two $c$ labels sharing $i$
use $a_i,b_i$ and three pairs on the remaining indices. Interchange
$a,b$ for symmetry. An edge has just one common neighbor, respectively
$c_(i j)$, $b_j$ for $a_i,c_(i j)$ or the pair of unused indices.

For a finite example use 42 copies of each label, with complete
joins on edges. Put any 2-regular bipartite graph on each remaining
pair of distinct labels. Degrees are 452 and common counts on
nonedges at least 230, giving $R_453>=1135$.

#begin(10,[A deterministic common-neighbor construction])

#lemtitle(1,[Prescribed degrees])
Give each of $v$ classes $t>=2$ vertices and no internal edges.
Prescribe symmetric integers $0<=a_(i j)<=t$ with $a_(i i)=0$.
One can give every vertex in class $i$ exactly $a_(i j)$ neighbors
in class $j$ and ensure
#eq(11,$|N(x) inter N(y) inter V_k|=(a_(i k)a_(j k))/t+O_(v)(log^2(2t))$)
whenever $x in V_i,y in V_j$ and $i!=j$.

*Proof.* For each other class $j$ choose a permutation
$pi_(i j):V_i arrow.r ZZ slash t ZZ$. Join $x in V_i,y in V_j$ when
the sum $pi_(i j)(x)+pi_(j i)(y)$ modulo $t$ belongs to $[0,a_(i j))$.
Degrees are exact. For $k$ distinct from $i,j$ we have to count
the intersection of two cyclic intervals in different orders
of $V_k$. For $k=i,j$ both sides before the error are zero.

Use the digits of a Faure sequence #cite(3). Fix a prime $b>=v$
and $L=ceil(log_b t)$. For $0<=z<t$ take the base-$b$ digits of
$z$ in increasing significance as polynomial coefficients of
$f_z$ over $FF_b$. Use distinct field elements $alpha$ for the
other classes. Expand $f_z$ in powers of $X-alpha$ and read the
coefficients, starting at the constant term, as $L$ fractional
digits. This coordinate has no ties by invertibility. The rank
starting at zero gives the permutation.

Fixing $l,m$ initial digits at distinct $alpha,beta$ specifies one
residue modulo $(X-alpha)^l (X-beta)^m$ by the Chinese remainder
theorem. If $l+m<=L$, each aligned block of $b^(l+m)$ integers
contributes once, since the low coefficients vary freely. The
last partial block contributes at most once. For $l+m>L$ the
whole range contributes at most once. In either case the error
from $t b^(-l-m)$ is at most one. Use $m=0$ for a single coordinate.

A prefix of ranks comes from an interval $[0,c)$ on the grid
of mesh $b^(-L)$. It splits into at most $1+(b-1)L$ digit
intervals by the expansion of $c$. A cyclic interval is a signed
sum of at most three prefixes. Its length in the coordinate differs
from its rank fraction by $O_(b)(L/t)$. Taking products costs
$O_(b)(L^2)$ points, proving (11). #endmark

#begin(11,[Regular bases and their optimum])

For a $k$-regular graph on $v$ labels with at least $mu$ common
neighbors on distinct nonedges, use complete joins on edges and
give each other pair of classes degree $floor(p t)$. For nonadjacent
labels with $m$ common neighbors, $2(k-m)$ labels see just one and
$v-2-2k+m$ see neither, excluding the labels themselves. By (11)
the degree is $D t-O_(v)(1)$ and common counts on nonedges are at least
$min(k,M)t-O_(v)(log^2(2t))$, with
#eq(12,$D=k+(v-1-k)p, quad M=mu+2(k-mu)p+(v-2-2k+mu)p^2.$)
Indeed the coefficient of $m$ is $(1-p)^2>=0$. Pairs within
one class see all $k$ neighboring classes. This is a deterministic
version of Lemma 3.1 in #cite(2) in the other color.

#sub[The three-density problem]
For a strongly regular graph with parameters $(v,k,lambda,mu)$,
common counts are $lambda$ on edges and $mu$ on distinct nonedges.
Give the edge, distinct nonedge and diagonal relations three constant
entries of a symmetric matrix $P$ in $[0,1]$. Its degree is the row
sum divided by $v$. Minimize the normalized row inner product
$(P^2)_(i j)/v$ over $P_(i j)<1$ to obtain the common floor for
independent joins, including pairs within one label.

#claim[
 #labeltext[Theorem E.] For $10/27<=d<1/2$ the largest such floor
 at degree at most $d$ is
 $ cases(
 C_(S)(d) & quad 10/27<=d<=d_0,
 d-1/5 & quad d_0<=d<10/21,
 C_(K)(d) & quad 10/21<=d<1/2,
 ) quad d_0=(74-8sqrt(5))/135. $
 Here $C(d)=M/v$ in (12) with $D=v d$. The bases are $S=(27,10,1,5)$
 from §9, the five-cycle, and $K=(21,10,3,6)$ from §6.
]

For attainment use entries $1,p,0$. The same-class floor exceeds
$M/v$ by $((k-mu)(1-p)^2+p^2)/v$. Each row is realized in the
limit by (12), since $M<=k$ on the corresponding interval.
For the 27 labels, $2D+M=27$ gives $10p^2+42p-2=0$.
Thus the best coefficient for $R_n$ in this model is
$27/(10+16p)=2.51082050 dots$ at $p=(sqrt(461)-21)/10$.
It is the first crossing of the floor with $1-2d$.

#begin(12,[Bounding the competing bases])

If both off-diagonal densities are below one, the common floor is
at most $d^2$. Average all row inner products and use Cauchy's
inequality on the diagonal. This also handles uniform off-diagonal
entries. Otherwise take the complement of the base if needed, so
edges have value one. Then $1<=k<v/2$ and $mu<k$, since equality
would give identical open neighborhoods on nonedges, hence a
regular complete multipartite graph of degree at least $v/2$.

Let the other entries be $p$ on distinct nonedges and $q$ on the
diagonal. Here $k+(v-1-k)p+q<=v d$ implies $p<1/2$. At fixed degree,
varying $q$ gives for the distinct nonedge product $T=M+2p q$
$ (v-1-k)/2 (d T)/(d q)=(k+1-mu)p-(k-mu)-q<=0 . $
So take $q=0$, then increase $p$ until $D=v d$.

Each piece of Theorem E is at least $d^2+1/25$. The five-cycle
gives $d-1/5$ from $2/5$ onward. On $S$ the derivative of $C_S$
is below $2d$ up to $2/5$, where the gap exceeds $1/25$.
For $p=(27d-10)/16$ the difference $27(C_S-d+1/5)=10p^2-6p+2/5$
first vanishes at $d_0$. The $K$ advantage over the five-cycle
decreases to a positive value at $1/2$.

Put $W=mu v-k^2$. Then
$ v^2(C(d)-d^2)=W(1-p)^2+2k p(1-p)-p^2 <= max(W,k). $
For $mu=0$ the right-hand expression before the inequality is the
negative of a square. A competitor therefore needs
$mu>0$ and $25max(W,k)>=v^2$.

Writing $b=mu-lambda$, the nonprincipal eigenvalues $r,-s$
satisfy $x^2+b x-(k-mu)=0$ by squaring the adjacency matrix.
If $g$ is the multiplicity of $-s$, then
#eq(13,$2g=v-1-((v-1)b-2k)/sqrt(b^2+4(k-mu)).$)
For $v>=13$ we need $W>=v^2/25$, so
$s>b=W/k+1-mu/k>2v/25$. Since $g s^2<=v k-k^2<=v^2/4$,
$g<=39$. Seidel’s absolute bound #cite(5), $v<=(g(g+3))/2$,
now gives $v<=819$.

#begin(13,[A correlated construction])

To finish Theorem E, enumerate $5<=v<=819$ and $2<=k<v/2$.
Every candidate has $k(k-1-lambda)=(v-1-k)mu$ by counting
edges leaving a neighborhood. Test positive multiples of
$k/gcd(k,v-1)$ below $k$ for $mu$. Require $lambda>=0$, the
bound involving $W$, integral $1<=g<v-1$ in (13) and the absolute
bound. These necessary conditions leave
#align(center)[#table(columns:8,align:center,inset:(x:8pt,y:2pt),stroke:none,
  table.header(..($v$,$k$,$lambda$,$mu$,$v$,$k$,$lambda$,$mu$).map(x=>text(fill:ocean,x))),
  table.hline(stroke:.5pt+rule),
  [5],[2],[0],[1],[105],[52],[21],[30],
  [9],[4],[1],[2],[154],[72],[26],[40],
  [15],[6],[1],[3],[243],[110],[37],[60],
  [21],[10],[3],[6],[253],[112],[36],[60],
  [27],[10],[1],[5],[],[],[],[]
)]
On $[10/27,2/5]$, $[2/5,10/21]$ and $[10/21,1/2]$ compare each
row where available to $S$, the cycle and $K$ respectively,
except for $S$ in the middle interval, treated in §12. Use one-sided
endpoints at switches, omitting empty intervals before closure.
Testing endpoints and any interior quadratic minimum gives the
claimed bounds. The integer and rational check is listed on the
last page. #endmark

#sub[Reusing the same graph]
Between distinct nonadjacent labels of $S$ use adjacency of one
regular graph $J$ of degree fraction $x$ and floor $y$. At a
crossing nonedge, the two inner coordinates are nonadjacent,
possibly equal. Thus the ten classes adjacent to neither label
give $10y$ in place of $10x^2$. In units of class size the
degree and guaranteed floor are
$ D=10+16x, quad M=min{10,5+10x+10y}. $

Use the elliptic affine polar graph #cite(4) with $q=23$,
$V=q^4,K=(q-1)(q^2+1),U=q(q-1)$. Its vertices are vectors of
length four over $FF_q$, adjacent when their nonzero difference
is a zero of $Q(z)=z_1 z_2+z_3^2-a z_4^2$ for a nonsquare $a$.
There are $q^2+1$ isotropic directions, represented by
$(1,-s^2+a t^2,s,t)$ and $(0,1,0,0)$, giving degree $K$.

#begin(14,[The limiting lower bound])

Fix $Q(z)!=0$. On an isotropic direction $u$ the common neighbors
of $0,z$ are the $alpha u$ satisfying
$ alpha (Q(z+u)-Q(z)-Q(u))=Q(z). $
There is one unless the coefficient vanishes. If $z_1=0$, it
vanishes for an affine line of $q$ pairs $(s,t)$ and for the last
direction. If $z_1!=0$ the last direction contributes a neighbor,
and the exceptional pairs satisfy
$ (z_1 s-z_3)^2-a(z_1 t-z_4)^2=Q(z). $
There are $q+1$ by the norm map from $FF_(q^2)$, since the
multiplicative group is cyclic. Thus the common count is $U$.

Use (12) on this graph, with
$ p=(V x-K)/(V-1-K), quad
y(x)=(U+2(K-U)p+(V-2-2K+U)p^2)/V. $
Choose $x=x_1$ to balance $2D+M=27$ in §13. The expression
$ 42x+10y(x)-2 $
is increasing and changes sign in the interval
$ [47 thin 074 thin 460,47 thin 074 thin 461] · 10^(-9). $
Here $K=11 thin 660$, $K/V<x$, $x^2<y(x)<K/V$ and $M<10$.
Check the endpoints by substitution, bounding $y$ below at
the left and $x^2$ above at the right.

#sub[Passing from the density to every large order]
Take classes of size $l$ on the polar graph, so $J$ has order
$t=V l$, degree $x_1 t-O(1)$ at most $x_1 t$ and floor at least
$y(x_1)-O((log^2(2t))/t)$. The product on $27t$ vertices then
has degree at most $D t$ and common counts at least
$M t-O(log^2(2t))$ on nonedges. This uses the lower degree
estimate in the ten classes adjacent to one of two distinct
nonadjacent labels.

Take the largest multiple $t$ of $V$ below
$(n-C log^2(2n))/D$ for a sufficiently large fixed $C$.
The degree is at most $n-1$. Since $27-M=2D$, the common
counts are at least $27t-2n+1$. By (3),
$ R_n>=rho_1 n-O(log^2(2n)), quad rho_1=27/(10+16x_1). $
In particular $2.51088249<rho_1<2.51088250$. This improves
on the entire independent model in Theorem E. #endmark

#begin(15,[Two seven-vertex certificates])

For a graph of order at least two give the vertices positive
masses totaling $T$. The following pairs of degree cap $D$ and
nonedge codegree floor $C$ are impossible. The second cap is
strict. The last column gives a maximum defined below.
#align(center)[#table(columns:5,align:(left,right,right,right,right),inset:(x:8pt,y:3.3pt),stroke:none,
  table.header(..([File],$T$,$D$,$C$,[Maximum]).map(x=>text(fill:ocean,x))),
  table.hline(stroke:.5pt+rule),
  [`star.json`],[63],[$<=25$],[13],[$-2 thin 991 thin 232 thin 115 thin 088$],
  [`half.json`],[2814],[$<1407$],[882],[$-133 thin 332 thin 643 thin 731 thin 216$]
)]
Each vertex misses a distinct vertex since a universal vertex
would weigh more than half, impossible for its neighbors. Thus
each degree is at least $C$, giving the same floor for repetitions.
Each edge has a common nonneighbor, so the common mass on edges
is at least $2C-D$ as in §5.

Sample seven vertices independently with probabilities proportional
to mass. Join two positions exactly when the samples are adjacent.
For this graph $J$ let $f(J)$ be the sum of the 1,779 scores below.

Each row specifies a graph on the first $t$ positions, $1<=t<=6$.
It scores zero unless the graph there agrees. Put $u=floor((7-t)/2)$.
After the roots take two successive lists of $u$ positions. Record
the graphs on the roots and each list, keeping root order and
ignoring list order. For their indices $i,j$ take entry $i j$
of $B^top B$ for the given integer matrix $B$. At $u=0$ use
the given nonnegative integer. For odd $t$ multiply by $T/21$.
For even $t$ let $b_i$ denote adjacency of the last position
to root $i$. Use the marked roots to choose the factor
$ cases(
 D-T b_i & quad "one root",
 T b_i b_j-C & quad "two nonadjacent roots",
 T b_i b_j-(2C-D) & quad "two adjacent roots".
 ) $
Given the root samples the indices are independent with common
law $pi$, so the matrix entry has mean $norm(B pi)^2$.
The factor is independent of these indices with nonnegative
conditional mean. Hence $bb(E) f>=0$.

The table gives the maxima of $sum_(sigma in frak(S)_7) f(sigma J)$
over all $2^21$ graphs. Both are negative, contradicting permutation
invariance. The second proves the bound used in §6. For the first
apply (3) with $q=ceil((63(2n-1))/50)$ and equal masses. We have
$n-1<(25q)/63$ and $q-2n+1>=(13q)/63$, so $R_n<=q$.
This completes Theorem A. #endmark

#pagebreak()
= Proofs and reproducibility

The accompanying files separate the classification from the
asymptotic estimates. The statements in §1–2, through the exact
validity range, have Lean proofs. The verification begins with
ordinary graph containment and the least forcing order. See
`checks/BistarStar.lean` for the signatures and `FORMAL.md` for
the scope of the declaration audit and independent kernel replay.

For the eight residual vertices, Lean proves that every possible
labeled graph would give an assignment accepted by a finite
consistency test. It evaluates that test by kernel reduction.
The case analysis in §2 gives a separate proof. The Python test
also reconstructs the full graphs and tries actual red leaf sets.

#sub[Computations]
The following files are relative to this paper. The finite verifiers
use Python 3 and unbounded integers. The check through order eight
uses the NetworkX graph atlas.

#{
  set text(size: 10.4pt)
  table(columns:(1.16fr,1.8fr), stroke:none, fill:(x,y)=>if calc.even(y){wash},
    [`checks/check_small.py`],[Four labels and all completions],
    [`checks/check_splits.py`],[All splits through order eight],
    [`checks/check_design.py`],[The $n=453$ graph and small designs],
    [`checks/check_envelope.py`],[Parameter bounds and exact quadratics],
    [`checks/check_star.py`],[The seven-vertex proof with `star.json`])
}

The remaining checks are in `../double-star-boundary/checks/`.
Use `check_polar.py` for §14 and `check_flags.py` with `half.json`
for §15. For $i<j$ the edge bit is $binom(j,2)+i$ from zero.
Order indices by least nonroot mask under list permutations.
Both verifiers cover all 1,044 isomorphism classes.

= References
#let entry(n, body) = block(above: 4.5pt, below: 4.5pt)[
  #grid(columns:(21pt,1fr),
    [#text(fill:ocean)[\[#n\]]], [#body])#label("ref" + str(n))
]
#{
  set text(size: 11.0pt)
  set par(leading: .6em, justify:false)

  entry(1)[J. F. Alm, N. Hommowun and A. Schneider.
    #link("https://arxiv.org/pdf/1403.0273#page=3")[Mixed, multi-color, and bipartite Ramsey numbers involving trees of small diameter]. Version 2, Corollary 4 and the conjecture following it.]
  entry(2)[S. Norin, Y. R. Sun and Y. Zhao.
    #link("https://arxiv.org/pdf/1605.03612v1#page=4")[Asymptotics of Ramsey numbers of double stars]. Theorems 2.4 and 4.3, §3 and Questions 5.1–5.3.]
  entry(3)[C. Lemieux. #link("https://www.math.uwaterloo.ca/~clemieux/papers/GF3tractMay2014JCOM.pdf#page=4")[Tractability using periodized generalized Faure sequences]. Section 2.]
  entry(4)[A. E. Brouwer. #link("https://aeb.win.tue.nl/graphs/srg/srgtab1-50.html")[Strongly regular graphs], order 27, and #link("https://aeb.win.tue.nl/drg/graphs/VO.html")[Affine polar graphs].]
  entry(5)[A. E. Brouwer and W. H. Haemers. #link("https://aeb.win.tue.nl/2WF02/spectra.pdf#page=128")[Spectra of Graphs]. Seidel’s absolute bound.]
  entry(6)[F. Flores Dubó and M. Stein. #link("https://arxiv.org/pdf/2401.01274v2#page=4")[On the Ramsey number of the double star]. Lemma 5.]
  entry(7)[Z.-H. Sun. #link("https://arxiv.org/pdf/1410.7637#page=11")[Ramsey numbers for trees II]. Theorems 4.1–4.2.]
  entry(8)[J. Gómez, J. Fàbrega and J. L. A. Yebra. #link("https://doi.org/10.1002/net.20401")[On large $(Delta,D,D,1)$-graphs]. Table 1.]
}
