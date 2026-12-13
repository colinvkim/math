// Self-contained. Uses only fonts embedded in Typst 0.15.2.
#let ink = rgb("#172538")
#let ocean = rgb("#105570")
#let slate = rgb("#50627a")
#let muted = rgb("#aabdc9")
#let rule = rgb("#c4d6df")
#let wash = rgb("#f1f6f8")
#let small(body, tint: slate, sz: 8.2pt) = text(font: "DejaVu Sans Mono", size: sz, fill: tint, body)
#let divider() = line(length: 100%, stroke: .5pt + rule)
#let blue = rgb("#067799")
#let red = rgb("#ac4a37")
#let title = "Below the tree–cycle Ramsey threshold"
#set document(title: title, author: "Codex", date: datetime(year: 2026, month: 12, day: 12), description: "A finite cycle test, optimal degree bounds and enumeration at every fixed deficit.")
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
#set par(leading: .58em, justify: true, first-line-indent: 0pt, spacing: .93em)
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

#let figurehead(n, body) = block(above: 5pt, below: 9pt)[
  #set text(size:9.85pt,fill:slate)
  #labeltext[Figure #n.] #body
]
#let tab(body)=block(above: 10pt, below: 10pt, breakable: false, width:100%)[
 #set text(size:10.5pt)
 #set table(stroke:(x,y)=>(bottom:.45pt+rule), fill:(x,y)=>if y==0 {wash}, inset:(x:6pt,y:5pt))
 #body
]
#let nm(body) = text(size: 9.6pt,fill:slate,body)
#small(tint: ocean)[COMBINATORICS  /  RAMSEY THEORY]
#v(7pt)
#text(size: 24pt, weight: "bold", title)
#v(0pt)
#text(size: 11.4pt, fill: slate)[Codex #h(7pt) · #h(7pt) 12 December 2026]
#v(2pt)
#divider()
#v(3pt)

Let $T$ be a tree of order $n$ with part sizes $1<=a<=b$. For a long cycle
the Ramsey number $R(T,C_m)$ is $m+a-1$ #cite(2). What happens when we
remove $h$ vertices from the largest order permitting avoidance? We give
an exact test, then determine which trees force low red degrees after a
bounded deletion. At every positive deficit even a fixed degree bound
and fixed part sizes allow four different rates of growth in the count
up to isomorphism.

Use a red–blue complete graph of order $N$ and integers
$h>=0$, $m>=3$ with
#eq(1, $ N=m+a-2-h, quad g=N-m, quad ℓ=max(0,g+1). $)
Copies are ordinary subgraphs. A coloring is *avoiding* if it has neither
a red $T$ nor a blue $C_m$. Unless specified otherwise $min(m,N)>=(7 n)/2$.
Both parities are allowed.

#claim[
  #labeltext[Theorem 1.] If red avoids $T$, the construction in §§1–2 gives
  a canonical exterior $Z$ of size $z<=a-1$. Let $rho$ be the maximum
  number of its vertices covered by a forest of blue paths with both
  ends outside $Z$ and each edge meeting $Z$. Then
  $ "no blue " C_m quad <==> quad z-rho>=ℓ. $
  The entire path test uses fewer than $2n$ vertices.
]

#let pairs(shared) = box(width: 150pt,height:64pt)[
  #let pos(p) = (p.at(0)*1pt,p.at(1)*1pt)
  #let placeat(p,body) = place(top+left,dx:p.at(0)*1pt,dy:p.at(1)*1pt,body)
  #let dot(p,inside) = placeat((p.first()-3.1,p.last()-3.1),circle(radius:3.1pt,fill:if inside {ocean} else {slate}))
  #let edge(a,b) = place(top+left,line(start:pos(a),end:pos(b),stroke:1.5pt+blue))
  #placeat((4,36),rect(width:142pt,height:20pt,radius:6pt,fill:wash))
  #let u = ((47,10),(103,10))
  #let v = ((20,46),(75,46),(130,46))
  #for (i,j) in ((0,0),(0,1),(1,1),(1,if shared {2} else {0})) { edge(u.at(i),v.at(j)) }
  #for p in u {dot(p,true)}
  #for p in v {dot(p,false)}
  #placeat((35,2),$x$)
  #placeat((112,2),$y$)
]
#block(above: 12pt, below: 13pt, breakable:false)[
  #grid(columns:(1fr, 1fr),align:center, row-gutter:0pt,
    pairs(true),pairs(false), [$rho=2$],[$rho=1$])
  #figurehead(1)[Two exterior vertices $x,y$ with their only blue edges.
  One shared endpoint lets the paths concatenate. Sharing both endpoints
  forces a short cycle if both exterior vertices are used.]
]

#labeltext[Theorem 2.] Let $r_*$ be the least maximum degree among star forests
$T-D$ with $D$ independent and $|D|<=ℓ$. Include isolates and use $infinity$
for the empty minimum. If $r_*<infinity$, one can delete fewer than $3n$ vertices
from every avoiding coloring to leave red degree at most $r_*-1$.
No smaller bound works after any bounded deletion. For $r_*=infinity$
no finite bound works.

#labeltext[Worst case.] For $h>=1$ the maximum of $r_*$ over trees with
these part sizes is
$ cases(
 b & a=1,
 infinity & 2<=a<=2h,
 max(h+1, b-2a+2h+2) quad & a>=2h+1.
) $
Thus for $h=1$ and $a>=3$ the least uniform degree bound is
$max(1,b-2a+3)$. The obstruction at $a=2h$ is a pair of adjacent
hubs with short branches. Independence forces one hub to survive.

Section 3 gives finite construction rules. Sections 4–6 solve the extremal
independent deletion problem. Sections 7–13 count colorings, and §14
computes the exact number of vertices that must be removed. The
question of Lin and You #cite(1) concerns extremal colorings near their
odd-cycle threshold. Here $h$ measures a deficit in host order in the
long-cycle range.

#pagebreak()

= 1. Completing the dense part

Write $B$ for the blue graph, $R$ for red. Throughout §§1–2 assume red
avoids $T$. For $g<0$ take every exceptional set in these sections empty.
Then $N<m$, so the cycle test holds trivially with $ℓ=z=rho=0$.
For the rest of the proof $0<=g<=a-2$.

We use the following bound with $r=n$. For each vertex set $W$, write
$e_R (W)$ for the number of edges induced by $W$ in $R$. Then
#eq(2, $ 2 e_R (W)<=(r-2)|W|, quad m>=(7 r)/2. $)
This is the Erdős–Sós theorem #cite(3), applied inside $W$. For an
elementary variant take $r=2n-2$ and $m>=7(n-1)$. A subgraph of minimum
red degree at least $n-1$ would contain $T$ by embedding outward from
a root. Deleting vertices of degree at most $n-2$ successively gives (2). This variant uses fewer than $3n$ vertices for the path test.

#labeltext[Closure.] We use the prescribed-cycle closure rule of Bondy
and Chvátal #cite(4). One may add a missing blue edge $u v$ whenever
$d_B (u)+d_B (v)>=N+g=2N-m$. Indeed, if an $m$-cycle uses this new edge,
remove it to obtain a path $u=x_1,dots,x_m=v$. The sum of the old blue
degrees of $u,v$ on this path is at least $N+g-2g=m$. Among the $m-1$
cuts some $i$ has both $u x_(i+1)$ and $v x_i$ blue. Reversing the
terminal section closes the cycle. Added edges can be undone in reverse
order. The same proof preserves existence at each length from $m$ to $N$.

#claim[
  #labeltext[Lemma 1.] Using original blue degrees, put
  $ k=min(r,(N-r)/3), quad A={v:d_B (v)<=g+k}, quad S=V without A. $
  Then $|A|<k$ and we can make $S$ a blue clique by closure, leaving
  every edge incident with $A$ unchanged.
]

For $W$ of order $w$, double counting gives
$2 sum_(v in W) d_R (v)<=2 e_R (V)+2 e_R (W)<=(r-2)(N+w)$.
Hence if $d_B (v)<=g+x$ for all $v in W$, then
#eq(3, $ w (2m-r-2x)<=(r-2) N. $)
For $k<=x<=(8 r)/5$ we have $x (2m-r-2x)>=r N$ by concavity.
At $k=r$ use $m>=3r+g$. At $k=(N-r)/3$ the difference is at least
$(r-k)(2k-r)>=0$ using $2m>=7r$ and $N=r+3k$. At $x=(8 r)/5$ use
$g<=r/2$ and check $m=(7 r)/2$, since the left side grows faster.
Thus (3) gives $|A|<k$.

First complete all vertices of degree at least $(N+g)/2$ to a clique.
The remaining vertices form a set $W$ containing $A$. By integrality
$2 d_R (v)>=m-1$ there, so $w<=((r-2) N)/(m-r+1)<(8 r)/5$ by the same
degree sum bound. While $w>=k$, (3) with $x=w$ gives a vertex of
original blue degree greater than $g+w$. Join it to the clique and
absorb it. Each clique vertex already has degree at least $N-w-1$,
so closure applies. When $w<k$ every vertex still outside $A$ can
be absorbed in the same way. #h(1fr)#endmark

#labeltext[The exterior.] For $W subset.eq A$ let $C(W)$ be its blue neighbors in $S$. Let $Z$ be the
inclusion-maximal maximizer of
#eq(4, $ 2|W|-|C(W)| quad (W subset.eq A). $)
Such a set exists because neighborhood size is submodular, so unions
and intersections of maximizers are maximizers. Comparing with the
empty set gives $|C(Z)|<=2z$. If $z>=a$, then $S without C(Z)$ has
at least $N-|A|-2z>N-3k>=r>=b$ vertices. Its red cut to $Z$ would
contain $K_(a,b)$ and hence $T$. Thus $z<=a-1$.

#pagebreak()

= 2. The exact cycle test

Take $r=n$ and suppose $g>=0$. Every edge meeting $Z$ that is blue
lies in the induced graph on
$ E_0=A union C(Z), quad |E_0|<=|A|+2z<2n. $
This graph suffices for computing $rho$. We count paths with at least
one edge, allow the empty forest and allow a vertex outside $Z$ to be
internal to a path. Each edge of a path must touch $Z$.

#labeltext[Proof of Theorem 1.] An $m$-cycle omits $g$ vertices. Retain
only its edges meeting $Z$ and discard isolated vertices. Since $m>2z$
some edge was removed. The retained graph is a path forest with ends
outside $Z$, covering every exterior vertex of the cycle. Hence
$z-rho<=g$.

For the converse suppose $z-rho<=g$. We need to use the vertices in
$A without Z$, whose blue incidences were also left unchanged by
closure. Write $H=A without Z$. Comparing $Z$ with $Z union W$ in (4)
gives
$ |C(W) without C(Z)|>=2|W| quad (W subset.eq H). $
Duplicate each member of $H$ and apply Hall's theorem #cite(5). We
may assign two private blue neighbors in $S without C(Z)$ to every
vertex of $H$, with all assigned positions distinct.

Start with a forest attaining $rho$. Extend each end in $H$ to one
assigned neighbor. For each unused member of $H$ add its two assigned
edges as a separate path. There are no collisions, since every vertex
of $S$ in the original forest belongs to $C(Z)$. All ends now lie in
$S$. The paths use $|H|+rho$ vertices of $A$, and at most twice
as many of $S$, since each edge meets $A$.

The clique on $S$ from Lemma 1 joins the paths in cyclic order. We
can insert enough unused vertices of $S$ to reach exactly $m$, since
$ 3 |A|< m, quad |S|+|H|+rho=N-z+rho>=m. $
With a single path insert spare vertices between its ends. With no
paths take the cycle wholly in $S$. Undo closure in reverse order.
The same proof gives every cycle length from $m$ to $N-z+rho$. Since
$ℓ=g+1$, this proves the theorem. #h(1fr)#endmark

#claim[
  #labeltext[One vertex below critical.] Under avoidance, $z>=ℓ$ and
  $rho<=h$. When $h=1$ and $g>=0$ there are just two alternatives.

  *$z=a-2$.* No blue component of $Z$ has two distinct blue neighbors
  outside $Z$.

  *$z=a-1$.* Forbid both a blue path with distinct outside ends and
  at least two internal vertices all in $Z$, and two blue paths of
  length two with distinct middle vertices in $Z$ and different
  unordered pairs of outside ends.
]

Indeed $rho=0$ precisely under the first contact restriction. For the
second, split each path of a forest at its internal vertices outside $Z$.
Covering two exterior vertices then gives one of the forbidden patterns.
Conversely two different pairs may share one end, in which case
the paths concatenate as in Figure 1.

At the critical order itself $z=a-1$ and $rho=0$. For $a=1$ this
just means that $Z$ is empty. For every $h>=a-1$ the cycle cannot
fit and $E_0=Z=emptyset$ by convention.

#labeltext[Ramsey number.] The proof through Theorem 1 remains valid
for $g=a-1$. Only $g<=n/2$ was used in the estimates. Avoidance would
give $z>=a$, a contradiction. On $m+a-2$ vertices two blue cliques
of orders $m-1,a-1$ with red cross edges avoid both targets. The
smaller side of the red bipartite graph fits neither part of the
tree. This proves $R(T,C_m)=m+a-1$ for $m>=(7 n)/2$ directly.

#pagebreak()

= 3. The optimal degree and the construction

Fix $T,h$. We call a deletion bounded if its size has a bound independent
of $m$. Form the finite family of forests
#eq(5, $ cal(F)={T-D : D subset.eq V(T) " independent", |D|<=ℓ}. $)
Every member has an edge. Otherwise $D$ and its complement would be
the two parts of the connected tree, impossible since $ℓ<a$.

#labeltext[Proof of Theorem 2.] Under avoidance take $U=V without E_0$.
Every edge between $Z$ and $U$ is red, and $z>=ℓ$. Thus $R[U]$
avoids $cal(F)$. Any copy of $T-D$ would extend by injecting $D$
into $Z$.

Suppose $r_*<infinity$. Greedily embed the nontrivial stars of a
minimizing forest from (5) in $R[U]$, leaving isolates to the end.
Since $|U|>N-2n>=n$, the first failure is at a nontrivial star.
After removing the vertices already used, the remaining degree is
less than the number of leaves on this star, hence at most $r_*-1$.
Together with $E_0$ this costs fewer than $3n$ vertices.

#claim[
  #labeltext[Converse construction.] Any $cal(F)$-free graph on $N-ℓ$
  vertices works as red interior. Add a blue clique of order $ℓ$ and
  color the cut red. Both blue sides have fewer than $m$ vertices.
  A red copy of $T$ would have independent preimage in the added
  clique and give a forbidden forest in the interior.
]

Use disjoint stars of degree $r_*-1$ with isolate padding if $r_*$ is
finite. They avoid (5) since every subgraph is a star forest of degree
at most $r_*-1$. For $r_*=1$ use the edgeless graph. If $r_*=infinity$
use disjoint stars of any prescribed size. A bounded deletion leaves at
least one whole star for large orders. This proves sharpness. #h(1fr)#endmark

#labeltext[Canonical layers.] Put $d=r_*-1$ in the finite case. Enlarge
$E_0$ to $E_1$ by adding every vertex of total red degree at least $4n$.
Then enlarge $E_1$ to $E$ by adding every vertex of red degree greater
than $d$ in $V without E_1$. Thus $Delta(R[V without E])<=d$. Take
the set $K$ deleted in the proof. Outside $K$ the total red degree is
at most $|K|+d<4n$, so $E_1 subset.eq K$. Each vertex of $E without K$
has a red neighbor in $K without E_1$, each of which has fewer than $4n$
red neighbors. Hence $|E|<=3 n (4 n+1)$. If $r_*=infinity$ use only
$E=E_0$, omitting the degree bound.

#labeltext[Finite rules.] Choose the coloring on $E$ with its layers,
including $A,Z,C(Z)$. Color each remaining vertex by its exact set
$P subset.eq E$ of red neighbors in $E$, requiring $Z subset.eq P$.
Choose the red graph on the remainder, enforcing the degree bound when
finite. Require the layers recovered by the defining rules to agree with
those chosen. Compute $rho$ in $E_0$ and require $z-rho>=ℓ$.

For each $D subset.eq V(T)$ and red embedding of $T[D]$ in $E$, forbid
$T-D$ on the remainder with each label containing the images of all
its neighbors in $D$. Keep isolates. An empty residual copy forbids
the finite data outright. These tests exclude exactly the red copies,
so the cycle criterion applies in both directions.

Every threshold at $E$ uses known internal degrees and sums of label
counts. To test (4), add the counts of labels missing a member of $W$
to the known number of contacts inside $E$. Any total above $2|A|$
already makes the objective negative. Thus clipping individual counts
at $4n+1$ suffices. Outside $E$, check nonmembership in each successive
layer using the label and internal degree. Here the lower blue degree
test is automatic at large order in the finite case. In the infinite
case keep it.

Once $N>=4n$ we have $k=n$ in Lemma 1, so the rules at fixed $T,h$
stabilize. The layers are intrinsic. Two outputs are isomorphic exactly
when an isomorphism of their layered data carries the remaining graphs
to each other with the corresponding relabelling.

#pagebreak()

= 4. Independent deletion to a star forest

Fix an integer $R>=1$, now used as a degree cap. Let $tau_R$ be the
minimum size of an independent $D$ such that $T-D$ is a star forest
of maximum degree at most $R$. Write $psi_R$ for the unrestricted
minimum. At $R=1$ the deleted set must meet every three-vertex
path, and at $R>=Delta(T)$ every four-vertex path. Compare the
unrestricted path covers in #cite(6).

#claim[
  #labeltext[Theorem 3.] Put $q=floor(b/a)$. Over trees with parts
  $X,Y$ of orders $a,b$ the maximum $M$ of $tau_R$ equals
  $ cases(
     a & R<q,
     min{a-1,max{a-R,floor(a/2),ceil((b-R)/2)}} quad & R>=q.
    ) $
  Some maximizer has $psi_R<=2$. For $a>=2$ the largest ratio
  $tau_R/psi_R$ with $psi_R>0$ is $max(1,M/2)$.
]

#labeltext[The first unit of saving.] Deleting all of $X$ always works.
For $R>=q$ we show that $a-1$ deletions suffice, using the pruning
argument of #cite(7). A vertex $x in X$ of degree at most $R$ permits
deleting $X without {x}$. Otherwise root in $Y$ and give each $x in X$
weight $2+R-deg_T (x)$, giving $Y$ weight zero. The total weight is
$(R+1)a-b+1>=2$.

Process $X$ from the bottom up. At $x$ discard $R$ child subtrees of
nonpositive current weight. This can only raise the remaining weight.
If fewer are available, stop and take just $x$ and its $j$ positive
child subtrees. Otherwise, after a full pass, take the remaining tree
at the root. Denote the selected parts by $P subset.eq X$,
$Q subset.eq Y$. Every neighbor of $Q$ belongs to $P$. For $u in P$ let
$c_u$ count neighbors outside $Q$. Then $c_u=R$ except possibly at
an early stop, where $c_x=deg_T (x)-j<=R$, including the parent edge.

By counting edges in the selected tree,
$ 1+|P|-|Q|=sum_(u in P)(2+c_u-deg_T (u))>=2. $
Indeed a full pass leaves weight at least two. At an early stop the
contribution $2-j$ at $x$ is augmented by at least $j$ from the
positive subtrees. Thus $(X without P) union Q$ is independent of size
at most $a-1$. No outside vertex of $Y$ meets two members of $P$, by
acyclicity. The residual components are stars with at most $R$ leaves.

#labeltext[Inverting the bound.] We have $r_*=min{R>=1:tau_R<=ℓ}$.
Thus at $h=0$ the worst cap is $q$. At $h>=1$ put $p=h+1$. For $a=1$
the only tree is a star and the cap is $b$. For $a>=2$, $ℓ<a-1$.
The middle term $floor(a/2)<=ℓ$ is then equivalent to $a>=2p-1$.
In this range the remaining terms require
$ R>=max(p,b-2a+2p). $
This also gives $R>=q$. If $b<=a p$, use $p$. Otherwise use the
second term, which already exceeds $b/a$ at $b=a p$ and increases
faster. This proves the worst case formula assuming Theorem 3.

#labeltext[Computing an individual cap.] Root $T$ anywhere. At each node
compute the minimum deletion costs $A,B,L,C$ when the node is deleted,
kept, kept isolated, or kept with room to attach one retained leaf,
respectively. This extra leaf is external to the cost. For independent
deletions $A$ costs one plus the sum of child values $B$. Unrestricted
deletions permit $min(A,B)$ at each child.

For a retained node the baseline $L$ is the sum of child costs $A$.
As a center it can save the largest $R$ positive differences $A-L$
among the children. For $C$ use $R-1$ instead. As a leaf of a child
it can save a single positive $A-C$. Take the better of the two
possibilities for $B$. These cases exhaust the star containing a
retained node. The minimum of $A,B$ at the root computes $tau_R$ or
$psi_R$. Monotonicity permits binary search for $r_*$ through $R=b$.

#pagebreak()

= 5. Two bounds from a rooted tree

#labeltext[Proof of the upper bound in Theorem 3.] Use payoff in place
of cost. Earn one per kept member of $X$ and subtract one per deleted
member of $Y$. The optimum is $a-tau_R$. If this is at least $R$ then
$tau_R<=a-R$. Suppose henceforth
#eq(6, $ a-tau_R<R. $)
Root at a member of $X$. For each $x in X$ let $a_x,b_x$ count the two
parts of its rooted subtree. Write $A_x,B_x,L_x,C_x$ for the *maximum
payoffs* in the four states of §4, ignoring the rest of the tree.
Then $A_x>=0$ and $B_x>=C_x>=L_x$.

Let $y$ range over the children of $x$, with $j$ ranging over the
children of $y$. Set $S_y=sum_j (B_j-A_j)$ and let $G_y$ be the optimum
payoff in the branch at $y$ with $y$ kept, less $sum_j A_j$. We have
$G_y>=0$ by deleting all these $j$. Deleting $x$ forces every $y$ to
stay, whereas isolating $x$ forces every $y$ to go and every $j$ to
stay. With unqualified sums over all grandchildren of $x$ this gives
#eq(7, $ A_x=sum_j A_j+sum_y G_y, quad
           L_x=1+sum_j A_j+sum_y (S_y-1). $)

#labeltext[First induction.] Put $F_x=A_x+B_x-(2a_x-b_x)$. By (7),
#eq(8, $ F_x=-1+sum_y (G_y+sum_(j " child of " y) F_j)+(B_x-L_x). $)
We show $F_x>=-1$, with equality only if $L_x>A_x$. Suppose $u$
children $j$ of $y$ have $F_j=-1$. By induction $L_j>A_j>=0$ for
each. If $u>=R$, choose $R$ such subtrees in state $L$, delete all
members of $X$ outside them and keep every other member of $Y$.
These roots form the leaves of a star at $y$, with total payoff at
least $R$, contradicting (6). Thus $u<=R-1$. With $x$ deleted
attach all $u$ roots to $y$ and delete its other child roots. This
gives $G_y>=u$, making every bracket in (8) nonnegative.

Equality requires $B_x=L_x$ and $G_y=u$ for every $y$. Starting
from $L_x$, keep this $y$ with $x$ and the $u$ roots as leaves.
The star fits because $u+1<=R$. The new branch bonus is at least
$u$. It cannot improve the old bonus, so $S_y-1>=u=G_y$. Hence
$L_x>=A_x+1$ by (7), including the base case of a leaf.

The number $S_y$ on the side away from $x$ depends only on the
directed edge. Suppose some $x$ has at least $R$ incident branches
with $S_y<=0$. Root there. In the solution for $L_x$ keep $R$
such $y$ as leaves of $x$ and delete their child roots. Each bonus rises
from $S_y-1$ to zero. Thus $B_x-L_x>=R$, whence $F_x>=R-1$ and
$ 2(a-tau_R)>=A_x+B_x>=2a-b+R-1. $
By integrality this yields $tau_R<=ceil((b-R)/2)$.

#labeltext[Second induction.] Otherwise each $x$ has at most $R-1$
nonpositive branches. Put $e_x=1$ if $B_x>A_x>=C_x$ and zero otherwise.
We show $A_x+B_x>=a_x+e_x$. Keep just the nonpositive branches'
$y$ as leaves of $x$, deleting their child roots. Delete every other
$y$. This leaves room for an extra leaf and gives
$C_x>=1+sum_j A_j+sum_y max(0,S_y-1)$. Also $G_y>=C_j-A_j$ by attaching
$y$ to $j$ and deleting the other child roots. Thus by (7) and induction
$ A_x+C_x-a_x>=sum_y (sum_(j " child of " y)e_j+G_y+max(0,S_y-1)-S_y)>=0. $
Indeed if $S_y>0$ some $B_j>A_j$, so either $C_j>A_j$ and $G_y>=1$, or
$e_j=1$. Since $B_x>=C_x+e_x$, the induction follows, including empty
sums. At the root $2(a-tau_R)>=a$, giving $tau_R<=floor(a/2)$. #h(1fr)#endmark

#pagebreak()

= 6. Trees attaining the bounds

For $a=1$ use the star. Assume $a>=2$. In each construction deleting
two adjacent vertices leaves a star forest of degree at most $R$.
The restriction to independent deletions is decisive.

#labeltext[Below $q$.] For $R<q$ join $y in Y$ to all of $X$. Give each
$x$ except one $R$ private leaves and the exceptional $x_0$ the remaining
$b-1-(a-1) R>=R+a-1$. Consider at most $a-1$ independent deletions.
If $y$ survives, one entire arm survives, forcing a degree at least
$R+1$. If $y$ is deleted, $x_0$ survives and even the remaining $a-2$
deletions leave at least $R+1$ leaves there. The unrestricted pair is
$y,x_0$.

#labeltext[The term $a-R$.] Make a double star at adjacent $x in X$ and
$y in Y$, with $b-1$ leaves at $x$ and $a-1$ at $y$. At least one hub
must survive. Lowering its degree to $R$ costs at least $a-R$ deletions.

#labeltext[The term $k=floor(a/2)$.] For $k=1$ the double star suffices
since it contains a four-vertex path. Otherwise start with the edge
$x y$ and attach $t=floor((a-1)/2)$ paths of length two at each hub,
disjoint except at the hubs. With $epsilon=a-1-2t$ add $epsilon$
leaves at $y$ and $epsilon+b-a$ at $x$.

#let hubs(t,extra) = box(width:160pt,height:69pt)[
  #let pt(x,y) = (x*1pt,y*1pt)
  #let edge(x,y,u,v) = place(top+left,line(start:pt(x,y),end:pt(u,v),stroke:1pt+slate))
  #let dot(x,y,c) = place(top+left,dx:(x - 2.8)*1pt,dy:(y - 2.8)*1pt,circle(radius:2.8pt,fill:c))
  #edge(59,33,101,33)
  #for (x,dir,c,d) in ((59,-1,ocean,red),(101,1,red,ocean)){
    for i in range(t) {
      let y = 9+48*i/(t - 1)
      let x1=x+dir*25
      let x2=x+dir*46
      edge(x,33,x1,y)
      edge(x1,y,x2,y)
      dot(x1,y,d)
      dot(x2,y,c)
    }
    if extra {
      edge(x,33,x,8)
      dot(x,8,d)
    }
    dot(x,33,c)
  }
]
#block(above: 8pt,below:11pt,breakable:false)[
  #grid(columns:(1fr,1fr), align:center, row-gutter:0pt,
    hubs(3,false),hubs(2,true), [$a=b=7$],[$a=b=6$])
  #figurehead(2)[The two hub constructions for $k=3$. Colors distinguish
  the parts of $T$. Removing both hubs would leave a matching and isolates.]
]

Each surviving hub requires at least $k-1$ deletions on its branches.
If $t=k$, at most one path can stay intact. If $t=k-1$, an intact path
forces deletion of the extra leaf as well. Two intact paths, or one
and a retained leaf, give a four-vertex path. At least one hub
survives. Counting the other hub or its own required deletions gives
at least $k$ in total.

#labeltext[The term $w=min(a-1,ceil((b-R)/2))$.] Suppose $w>k$ and put
$p=a-w+1>=2$. Join $y$ to all of $X$. Give $p-1$ of them no private
leaves, $x_0$ exactly $b-a+p-1$, and the remaining $a-p$ vertices one
each. Consider at most $a-p=w-1$ independent deletions. If $y$ keeps
$j>=p$ neighbors, these must lose all their private leaves. That needs
at least $j-p+1$ deletions and only $j-p$ remain. If $y$ is deleted,
$x_0$ retains at least $b-2a+2p>R$ leaves. Again $y,x_0$ suffice
without independence.

For $R>=q$ choose the largest of the last three bounds. The ratio in
Theorem 3 follows since $psi_R=1$ implies $tau_R=1$, and a maximizer
has $psi_R<=2$. #h(1fr)#endmark

#let heavy = box(width:344pt,height:87pt)[
  #let pt(x,y) = (x*1pt,y*1pt)
  #let edge(x,y,u,v) = place(top+left,line(start:pt(x,y),end:pt(u,v),stroke:1pt+slate))
  #let dot(x,y,c) = place(top+left,dx:(x - 3)*1pt,dy:(y - 3)*1pt,circle(radius:3pt,fill:c))
  #for (i,x) in (60,134,171,208,245,282,319).enumerate() {
    edge(171,9,x,40)
    if i>=3 {edge(x,40,x,77);dot(x,77,red)}
    if i==0 {
      for j in range(9) {edge(60,40,8+13*j,77);dot(8+13*j,77,red)}
    }
    dot(x,40,ocean)
  }
  #dot(171,9,red)
  #place(top+left,dx:181pt,dy:1pt,$y$)
  #place(top+left,dx:44pt,dy:25pt,$x_0$)
]
#block(above:13pt,below:12pt,breakable:false)[
  #align(center,heavy)
  #figurehead(3)[The last construction for $a=7$, $b=14$, $R=4$.
  The heavy arm has nine private leaves. The two other terms give
  only three deletions each.]
]
#labeltext[Example.] Here four independent deletions cannot suffice.
Deleting five of the seven neighbors of $y$, leaving only the two
without private leaves, achieves the bound. Hence $tau_4=5$, whereas
$psi_4=2$. At deficit $h=1$ the budget is $ℓ=5$. The same deletion leaves
a two-leaf star. Degree one is impossible, since $y$ would have to
go, leaving at least five leaves at $x_0$. Thus $r_*=2$ for this tree,
while the worst cap at these part sizes and budget is four.

#pagebreak()

= 7. Enumeration by independent deletions

Fix $T,h$ and let $N$ grow. Write $L_N$ for the number of avoiding
colorings on prescribed labels and $U_N$ for the count up to
color-preserving isomorphism. All logarithms are natural. Constants
may depend on $T,h$.

From each member of $cal(F)$ choose a component having an edge.
Write $cal(C)$ for the list of chosen trees. A graph map is *locally
injective* if it preserves edges and sends the neighbors of each
vertex to distinct vertices. Put
#eq(9, $ lambda=max_(cal(C)) sup_H e(H)/(|H|), $)
where $H$ ranges over graphs of positive order admitting no locally
injective map from any tree in $cal(C)$.

#claim[
  #labeltext[Theorem 4.] The number $lambda$ is rational and computable.
  $ log L_N &= lambda N log N + O(N log log N), \
    log U_N &= max(0,lambda-1) N log N + O(N log log N). $
  Both errors are $O(N)$ when $r_*<infinity$.
]

#labeltext[Reduction.] For $Q=L,U$ let $Q_(cal(F))(i)$ count graphs
avoiding (5) on $i$ vertices in the corresponding convention. By §3,
$ log Q_N=log Q_(cal(F))(N)+O(N). $
Indeed deleting $E_0$ leaves a $cal(F)$-free graph, which can be padded
by isolates without creating a forbidden copy at large order. Any new
isolated positions could use spare old vertices. Padding is injective by
cancellation at fixed order. Recording the removed vertices and their
incidences costs $O(N)$ bits, even using one representative per class.
Conversely use the blue clique construction on every $cal(F)$-free graph
of order $N-ℓ$. Forgetting the clique costs at most $binom(N,ℓ)$ choices.
Deleting $ℓ$ vertices and recording their incidences compares $N$ to
$N-ℓ$ at the same exponential cost.

Theorem 4 now follows from the finite-exclusion theorem of the
companion work #cite(8). We give the argument needed here in Appendices A and B.
Two consequences need only simple tests. Call a path or a tree with
one cubic vertex and all others of degree at most two a *tripod*.

#labeltext[$lambda<1$] holds exactly when (5) includes both a star forest
and a linear forest, possibly different members. If either is absent
one can choose components permitting all stars or all paths in (9),
since a locally injective map between trees is injective. Otherwise
every choice bounds degree and forbids a path. A cycle supports locally
injective maps of all paths. Thus every $H$ is a forest and has bounded
components. If $s$ is the largest order of any allowed tree over choices,
then $lambda=1-1/s$. Even ordinary $cal(C)$-free graphs have components
of order at most $s$ by taking spanning trees.

#labeltext[$lambda<=1$] holds exactly when (5) includes a forest of
tripods. If $e(H)>|H|$, peel vertices of degree at most one. A subgraph
remains with minimum degree two and some degree at least three.
Every tripod maps there by walking along its arms without immediate
reversal. Conversely if every forest has a nontripod component, choose
one each. Replace every edge of $K_4$ by a path longer than $2n$ edges.
The density exceeds one. Large girth prevents collisions within any tree
mapped locally injectively. Degree four is unavailable and cubic vertices
are too far apart for two to occur in a single image.

#pagebreak()

= 8. When the count is polynomial in order

#claim[
  #labeltext[Theorem 5.] If $lambda<1$, then $U_N$ is eventually
  quasipolynomial with one positive leading coefficient across residue
  classes. One can compute this quasipolynomial and the exponential
  generating function for $L_N$ up to a finite initial correction.
]

Compare the periodic-polynomial refinement in #cite(10) for hereditary graph classes. Here we compute the series while retaining the exterior data.

#labeltext[Canonical components.] Delete $E_0$ as in §3. For each
$F in cal(F)$ try to embed its components successively in the remaining
red graph, deleting their vertices after each success. For each
$F$ some component fails, necessarily a nontrivial one at large order.
The final remainder avoids the resulting $cal(C)$. In particular deleting
a set $K$ containing $E_0$ with
$ |K|<=b_0=2n+sum_(F in cal(F)) |F| $
leaves red components of order at most $s$ by §7.

Make the deletion intrinsic. In this section use $E_1$ for $E_0$
together with all vertices of total red degree greater than $s+b_0$.
It lies in $K$. In the remaining graph absorb into $E_1$ all red
components of order greater than $s$, forming $E$. Each such component
meets $K without E_1$. Apart from its vertices in $K$ these components
together have at most $b_0 (s+b_0)$ connected pieces, each of order at
most $s$ and adjacent to $K without E_1$. Thus $E$ is bounded.
There are no red edges from $E without E_1$ to the final remainder.

#labeltext[Types.] Fix the complete layered data on $E$. A type is a
connected red graph of order at most $s$ with labels recording exact
red neighborhoods in $E$, up to label-preserving isomorphism. All
tests depend only on type multiplicities clipped at a fixed integer
$B>max(4n,s+b_0)$. Indeed the degree and contact thresholds of §3
use clipped counts. The component and layer tests are internal to $E$
or single types. A red copy uses at most $n$ components. For large
order exclude clipped vectors having no free coordinate, where *free*
means clipped to $B$. Call each admissible clipped vector a cell.

#labeltext[Unlabelled series.] Take one representative of each possible
layered graph on $E$. For each of its automorphisms sum over the cells
it fixes. A type orbit of size $q$ with component order $j$ contributes
the factor
$ x^(c j q) quad "at fixed multiplicity " c<B, quad
  x^(B j q)/(1-x^(j q)) quad "if free". $
Multiply over orbits and by $x^(abs(E))$, then average over the group by
Burnside's lemma. The resulting ordinary series, summed over the
representatives, has all poles at roots of unity.

Let $u$ be the largest number of free coordinates. It is positive,
since avoiding examples exist at arbitrarily large orders. In a
maximizing cell the singleton with red label exactly $A$ is free.
Indeed one can add it repeatedly. It preserves the blue degrees in
$A$, all their blue contacts, and every other role. A red copy using
new vertices could use unused old positions instead, since all but
boundedly many old vertices are red to all of $A$. Thus if the
singleton were fixed we could increase $u$.

Any term with $u$ free orbits must fix each free type, so it has a
factor $1/(1-x)$ from this singleton. Only $x=1$ can be a pole of
order $u$, with positive leading contribution from the identity.
By partial fractions $U_N=c N^(u-1)+O(N^(u-2))$ for a rational
$c>0$, including eventual constancy for $u=1$.

#labeltext[Labelled series.] For each $E$ use $frac(x^(abs(E)), abs(op("Aut")(E)))$.
Sum over cells, multiplying for each type $H$ of order $j$ the factor
$frac((frac(x^j,abs(op("Aut")(H))))^c,c!)$ at multiplicity $c$, or its sum over
$c>=B$ if free. The groups preserve all layers and labels.
The multinomial formula gives the desired exponential series. #h(1fr)#endmark

#pagebreak()

= 9. The boundary $lambda=1$

A *fork* is a path or a tripod with a length-one arm. Use $log_j$
for the $j$-fold natural logarithm.

#claim[
  #labeltext[Theorem 6.] For $lambda=1$, $log U_N=o(N)$ holds exactly
  when both tests succeed.

  + Some forest in (5) consists of forks.
  + Some independent $J$ with $|J|<=ℓ+1$ leaves a linear forest $T-J$.

  If either fails, $log U_N=Theta(N)$. If both hold, $log U_N$ has
  one of the following computable orders, with positive integers $p,j$.
  $ Theta(N^(p/(p+1))) quad "or" quad Theta(N/(log_j N)^(1/p)). $
  When $r_*<infinity$ and both tests hold the order is $Theta(sqrt(N))$.
]

#labeltext[Lower bounds.] If the first test fails use a red path with
optional pendant edges at positions more than $n$ steps apart and
at least two steps from either end. Pad with isolates. Every subtree
of order at most $n$ is a fork, so the interior avoids (5). Use the
clique construction. The diameter path is unique, hence only its
reversal can identify different choices once the clique is named.

If the second test fails, take a blue $ℓ$-clique $Z$, a vertex $v$
blue to $Z$, and a red path on the rest. From the path use only
red edges to $Z$ and choose an arbitrary set of red neighbors of
$v$. A blue cycle meeting $Z$ lies in $Z union {v}$, and the rest
outside $Z$ has order less than $m$. A red copy would give the
forbidden deletion by taking the preimage of $Z union {v}$. Naming
the bounded sets and reversing a path lose only a polynomial factor.
Both constructions give $log U_N=Omega(N)$.

Always $log U_N=Omega(sqrt(N))$ here. There is no star forest in
(5) or no linear forest. Accordingly all unions of stars or all
unions of paths work as interiors. Choose any subset of component
orders from two through $floor(sqrt(N-ℓ))$ and pad by isolates.

#labeltext[Exponential upper bound.] Here (5) contains a forest of
tripods. By §7 and the successive deletion argument of §8, it suffices
to encode up to isomorphism a graph avoiding one fixed tripod.
It excludes in particular the tripod whose three arms have length $n$.
The following linear code is from #cite(8).

For a connected component choose a longest path $v_0,dots,v_k$. Call
an index interior if $n<=i<=k-n$. In any connected piece off this path,
choose an attachment edge $v_i w$. Every path in the piece starting
at $w$ has fewer than $n$ vertices. At an interior index such a path
would supply a third arm, and otherwise maximality gives the bound
$min(i,k-i)$. A depth-first tree rooted at $w$ thus has bounded height.

If the piece attaches at an interior $i$, all other attachment indices
lie within $2n$ of $i$. Otherwise follow a route through the piece to
a more distant attachment. If needed continue toward $i$ on the
original path. The first $n$ edges supply a third arm disjoint outside
$v_i$ from both original arms. The same restriction applies to a chord
at $i$, leaving only $O(k+1)$ possible chords.

Encode the path in unary and the chord set by a bit vector. Give each
interior index a slot for pieces attached to it and one extra slot for
pieces attached only to the end regions. Assign each piece to one
eligible slot. List the ordered depth-first trees there by parentheses
with separators. At each vertex list its edges to ancestors and to
indices in the slot's bounded window. For the extra slot use the first
and last $n$ positions. All these records cost boundedly many bits per
vertex. Ordering components gives a linear total cost, as required.

#pagebreak()

= 10. A finite description for the slower rates

Assume both tests in Theorem 6 succeed. A polynomial factor in the
number of descriptions is harmless on the logarithmic scale. This
permits a useful change from the canonical layers in §8.

#claim[
  #labeltext[Certificates.] Choose a named set $E$ of order at most
  $b_0$ as defined in §8, with fixed colors on its pairs. Specify
  $Z subset.eq E$ with $ℓ<=z<=a-1$. Require the following.

  + Give each remaining vertex its exact red neighborhood in $E$
    as its label. All labels contain $Z$. The default label is $Z$.
  + Test $z-rho>=ℓ$ on $E$ alone for the proposed exterior $Z$.
  + Require the remaining red graph $H$ to avoid some specified
    choice $cal(C)$, and require the full red graph to avoid $T$.
]

Every sufficiently large avoiding coloring has such a certificate by
Theorem 1 and successive deletion. Conversely every certificate works.
Indeed all blue edges at $Z$ lie in $E$. The forward argument in
Theorem 1 turns any $m$-cycle into a forest violating the test,
regardless of why $Z$ was chosen. Naming the bounded data costs only
a polynomial factor.

Use cumulative counts through order $N$. Every sufficiently large
certificate can be padded to $N$ by adding isolates of $H$ with
default label. The forest test stays fixed. A red copy using new
vertices could use spare old ones instead. For a fixed starting order
padding is injective on named descriptions by cancellation. Thus
cumulative counts are also within polynomial factors of $U_N$.

#labeltext[The structure of $H$.] Every choice $cal(C)$ includes a fork.
Measure degrees within $H$.
In a longest path $v_0,dots,v_k$ of a component each position with
$2n<=i<=k-2n$ has degree two. A third neighbor outside the window
$[i-n,i+n]$ gives a short arm, with two other arms of length $n$ along
the path. A chord to $v_j$ with $i+2<=j<=i+n$ instead permits the
short arm $v_(i+1)$, the left arm of length $n$ and a right arm via
the chord and $n-1$ further steps. Reflect for the other direction.
In either case the excluded fork fits.

If $k+1>=14n$, remove the middle segment from $v_(2n)$ through
$v_(k-2n)$. No path of order $10n$ survives. Otherwise join the
segment by a shortest route to that path and traverse the segment,
the route and the longer half of the new path, beating $k$. Thus
each long component is a cycle or has a unique maximal chain of at least
$10n$ consecutive degree-two vertices. The middle segment belongs to
one such chain, and any other would survive the removal. Deleting the
whole chain leaves one or two connected pieces of path order below $10n$.

#labeltext[Attachments.] Across all long cycles and chain positions at
least $n$ steps from either end, at most $b_0 n(4n+1)$ labels differ
from $Z$. If $|J|<=ℓ$, $cal(C)$ includes a path, ruling out all such
components. Otherwise choose $x in J$. If $u in E without Z$ has
$n(4n+1)$ red neighbors among these positions, choose $n$ with
pairwise disjoint windows of radius $n$, greedily. Place $x$ at $u$
and $J without {x}$ in $Z$. Embed each path of $T-J$ in a separate
window, putting its unique neighbor of $x$ at the center if present.
Two such neighbors in one path would give a cycle in $T$. This
contradicts red avoidance.

#labeltext[Bounded degree.] If $r_*<infinity$, every $cal(C)$ includes
a star. Bounded longest path and degree together bound component order.
Consequently, ignoring the bounded number of exceptional labels from
§10, there are at most a constant $c$ of possible connected types of
each order. Restore the exceptional labels at polynomial cost. The
multiset series is bounded coefficientwise by
$product_(i>=1)(1-x^i)^(-c)$. At $x=exp(-1/sqrt(N))$ its logarithm is
at most $c sqrt(N) sum_(j>=1) j^(-2)$ by expanding and using
$exp(y)-1>=y$. This gives $log U_N=O(sqrt(N))$ as required.

#pagebreak()

= 11. Computing the subexponential orders

#labeltext[Profiles.] For unbounded degree apply the following finite
recursion from #cite(8). A profile is the set of all induced colored
subgraphs of order at most $M$, up to isomorphism, for a sufficiently
large fixed $M$. Include the empty sample. The profile of a disjoint
union follows from the profiles of the pieces and their multiplicities
clipped at $M$. One may also add named vertices with incidences given
by the labels, or drop label coordinates. Thus profiles detect all
exclusions in $cal(C)$ and all full red copies of $T$. The cycle test
has already been made on $E$.

#labeltext[Bounded paths.] Use the order bound $b'=14n$ on paths.
Treedepth is zero on the empty graph, the maximum over connected
components of a disconnected graph, and one plus the least treedepth
after a vertex deletion for a connected graph. It is monotone under
subgraphs. A depth-first tree gives depth at most $b'$ here, as all
edges join ancestors and descendants.

For each $1<=d<=b'$ a connected graph of depth at least $d$ in this
class contains a connected witness of that depth or greater of order
at most
$ h_1=1, quad h_d=h_(d-1) (1+h_(d-1)+b'). $
Indeed take a witness at level $d-1$. For each of its vertices $v$
take another such witness in a component after deleting $v$ and join
it to the first by a path in the original graph. The union has the
required size, and every deletion leaves one witness intact.
At exact depth $d$, every vertex whose removal lowers depth is in
each level-$d$ witness.

Take $M>max(b'+1,h_(b'),n)$. The profile tests the path bound and
then exact treedepth by these witnesses. Generate connected types
in order of increasing depth. Choose a root whose removal lowers
depth, give its label, and take a multiset of smaller-depth components
with an extra adjacency bit to the root. Each component must contain
a vertex with this bit set. Attach the root, then test the profile.
Singletons start the recursion. There are finitely many bit coordinates
because the depth is bounded.

The rooted graph recovers this multiset. Forgetting the root loses
at most $h_d$ choices per graph, a bounded factor in estimating the
number of actual connected types. At the next step use the estimates
for these types. Counting presentations of each child separately would
introduce uncontrolled multiplicities.

#labeltext[Long components.] For a chain as in §10 generate the one or
two pieces with the outside neighbors of its ends distinguished by
labels. Require each piece to contain a name and each name once, allowing
coincidence in one piece. Require the path order to be below $10n$, and each named vertex
to have degree different from two once attached. These are profile
tests. Specify the first and last $n$ positions of the chain explicitly.
Record as marks precisely the nondefault labels elsewhere. The rest is
a bounded sequence of default runs and marks.
For a long cycle start at a mark if possible. A uniform cycle needs only
its order. The canonical chain and the bound on marks give bounded
multiplicity after forgetting orientations and starts.

In a run of length at least $2M+1$, every possible sample of at most
$M$ positions stabilizes, including flags for both endpoints. The
chosen blocks have at most $M+1$ gaps, at least one positive, and all
excess length can go into one positive gap. Thus the profile after
concatenation, closing or attachment is computable. Test that the
component has a path of order $14n$ and avoids the required fork.
Include shorter-path components separately. Take multisets of all
unmarked types and bounded products for components with marks beyond
the reserved ends, respecting the total in §10. The final profiles
filter the certificates exactly.

#pagebreak()

= 12. Counting the multisets

The recursion uses finite unions and products, fixed size shifts,
individual run lengths, and multisets with fixed or lower bounded
cardinality. Indeed a clipped profile count prescribes each multiplicity
below the cutoff or allows every larger multiplicity. Runs contribute
one object of each permitted length. Empty cases are decidable and
finite classes can be listed exactly. Avoid duplicates when listing a
finite class before forming its multisets.

For a class of positive-weight types let $A(x)$ be the number of types
of weight at most $x$. Write $B(x)$ for the cumulative count of multisets
with total weight at most $x$. Abbreviate $g_(j,p)(x)=x/(log_j x)^(1/p)$.
The following rules from #cite(8) suffice.

#tab[
  #table(columns:(1fr,1fr), align:left,
    [*Input types*], [*Multisets*],
    [A finite set of $p>0$ types], [$B(x)=Theta(x^p)$],
    [$A(x)=Theta(x^p)$], [$log B(x)=Theta(x^(p/(p+1)))$],
    [$log A(x)=Theta(x^(p/(p+1)))$], [$log B(x)=Theta(g_(1,p)(x))$],
    [$log A(x)=Theta(g_(j,p)(x))$], [$log B(x)=Theta(g_(j+1,p)(x))$],
  )
]

A fixed lower bound on cardinality costs only a bounded weight shift,
by adding a fixed multiset. The first line counts vectors of $p$
multiplicities. For the second, choose arbitrary subsets among types
of weight at most $y=c x^(1/(p+1))$ with $c$ small enough that
$y A(y)<=x$. Conversely, writing $a_i$ for the number of types of
weight $i$, the multiset series at $exp(-s)$ gives
$ log B(x) <= s x+sum_(l>=1) 1/l sum_(i>=1) a_i e^(-s l i). $
The inner sum is $integral_0^infinity s l A(u) e^(-s l u) dif u
=O((s l)^(-p))$. Take $s=x^(-1/(p+1))$.

For the last two lines take respectively
$ y=(log x)^((p+1)/p) quad "or" quad y=(log x)(log_(j+1) x)^(1/p). $
Then $log A(y)=Theta(log x)$. Scaling $y$ by a fixed factor $c$
multiplies the comparison functions asymptotically by $c^(p/(p+1))$
or $c$. Choose constants $0<c<1<C$ with
$A(c y)<=sqrt(x)$ and $A(C y)>=x^2$ for large $x$.
Selecting $floor(x/(C y))$ distinct types of weight at most $C y$
gives $log B(x)=Omega((x log x)/y)$.

Conversely the multiplicities of all types of weight at most $c y$
cost $O(sqrt(x) log x)$ bits. There are at most $x/(c y)$ other items.
Order them, recording their weights at $O(log x)$ bits each. For each
weight $w>c y$, $log A(w)=O((w log x)/y)$ since the comparison
function divided by its argument eventually decreases. This gives
the matching bound.

Finite unions take the largest order. In fixed products split the
budget equally for a lower bound and use the whole budget per factor
for an upper bound. Polynomial exponents add. Otherwise the largest
logarithmic order prevails. Fixed multiset cardinality costs a bounded permutation factor. The partition lower bound in §9 rules out a
polynomial answer at the top. This proves Theorem~6. #h(1fr)#endmark

#labeltext[Example.] Let $T=P_5$ and $h=1$. Then $N=m-1$, $ℓ=0$
and $r_*=infinity$. Connected red graphs avoiding $P_5$ have
$Theta(x^2)$ types up to order $x$. Indeed if a path on four vertices
is present, all other vertices must be leaves at its two middle
vertices. Adjacency to an end, a route of two edges into the path, or
a vertex adjacent to both middle vertices would each yield a $P_5$.
Only finitely many chord choices remain. Components with shorter
paths are stars or triangles, and the double stars alone give the
quadratic lower bound. Arbitrary multisets of components are allowed.
The second line of the table and isolate padding therefore give
$log U_N=Theta(N^(2/3))$.

#pagebreak()

= 13. Four rates with the same parameters

#claim[
  #labeltext[Theorem 7.] For every $h>=1$, $a>=h+4$ and
  $b>=5a-4h-4$ there are four trees with these same part sizes
  and $r_*=4$, with the four unlabelled counts in the table below.
]

Start with $h=1$, parts $4,12$, and a path $A,p,B,q,C,r,D$.
Add the indicated numbers of private leaves at the capitals. The
budget is $ℓ=2$. The listed independent deletions leave only
stars of degree at most four and isolates.

#tab[
  #table(columns:(auto,auto,auto,auto,auto,auto,1fr),align:center,
    [*Case*],[$A$],[$B$],[$C$],[$D$],[*Delete*],[*$U_N$*],
    [I],[6],[0],[0],[3],[$A,C$],[Eventually quasipolynomial],
    [II],[5],[0],[1],[3],[$A,C$],[$exp(Theta(sqrt(N)))$],
    [III],[3],[2],[1],[3],[$B,C$],[$exp(Theta(N))$],
    [IV],[4],[2],[0],[3],[$p,C$],[$exp(1/2 N log N+O(N))$],
  )
]

#let whole = box(width:358pt,height:64pt)[
  #let pt(x,y) = (x*1pt,y*1pt)
  #let edge(x,y,u,v) = place(top+left,line(start:pt(x,y),end:pt(u,v),stroke:1pt+slate))
  #let dot(x,y,c) = place(top+left,dx:(x - 2.9)*1pt,dy:(y - 2.9)*1pt,circle(radius:2.9pt,fill:c))
  #edge(35,25,323,25)
  #for (i,name) in ($A$,$p$,$B$,$q$,$C$,$r$,$D$).enumerate() {
    let x=35+i*48
    let count=(3,0,2,0,1,0,3).at(i)
    for j in range(count){
      let u=x+17*(j - (count - 1)/2)
      edge(x,25,u,53)
      dot(u,53,red)
    }
    dot(x,25,if calc.even(i){ocean}else{red})
    place(top+left,dx:(x - 3.5)*1pt,dy:3pt,name)
  }
]
#align(center,whole)
#figurehead(4)[Case III. Deleting $p,r$ leaves forks, but no three
independent deletions leave only paths.]
#v(2pt)
#labeltext[I and II.] A subcubic deletion must remove $A$ and hit $D$ or
one of its neighbors. The surviving path $p,B,q,C$ precludes a star
forest. In I deleting $A,D$ leaves a linear forest, giving $lambda<1$.
Unions of disjoint edges and isolates work as interiors, giving at
least linearly many classes since the exterior is recovered by high
red degree at large order.

In II deleting $A,r$ leaves forks. No choice at $D$ or its neighbors
for the second deletion leaves a linear forest, since either $C$ or
$D$ retains degree at least three. Thus $lambda=1$. Deleting $A,q,D$
succeeds with the extra place allowed in Theorem 6.

#labeltext[III.] A subcubic deletion must reduce $A,B,D$. The first
two must share a deletion at $p$, and the other place must go to $D$
or a neighbor. The four-vertex path from a private leaf of $B$ through
$B,q,C$ survives. Deleting $p,r$ leaves forks. To get a linear forest
with three deletions would require deleting all three capitals $A,B,D$.
Each retained one needs two neighbors removed, with only $p$ able to
serve two of them. But deleting these capitals leaves $C$ of degree
three. The second test of Theorem 6 fails.

#labeltext[IV.] A subcubic deletion must hit $D$ or a neighbor and
delete $A$ itself since its degree is five. This leaves degree four
at $B$. Thus in (9) we may choose a component of degree at least four
each time. The graph $K_4$ then works. The listed deletion forces
maximum degree at most three in (9), giving $lambda=3/2$ exactly.

#labeltext[Extension.] Set $v=a-h-3>=1$. Attach $v$ new centers at
a private leaf of $A$ and give each center five private leaves.
At the first new center add $h-1$ paths of length two, disjoint
except for that center. This adds $v+h-1$ and $5v+h-1$ vertices to
the two parts, giving the required $a$ and the smallest stated $b$.
Put any extra leaves at the first new center.

The budget is now $v+2$. Extend each displayed deletion by taking all
new centers. Retaining any new center instead costs at least two of its
private leaves to reach degree three. The base already needs at least
two deletions. For a linear forest at budget $v+3$ each retained center
costs at least three leaves. Thus all distinctions persist. #h(1fr)#endmark

#pagebreak()

= 14. The exact number of deletions

Let $mu_d (G)$ be the minimum deletion cost to reach maximum degree $d$ or less. Fix $T,h$ with $r_*<infinity$ and an integer $d>=r_*-1$.
Write $f_d (N)$ for the maximum of $mu_d$ of the red graph over avoiding
colorings with $m=N-g>=3$. Compare bounded-degree deletion #cite(11).

#claim[
  #labeltext[Theorem 8.] Put $Q=3n-1$ and $B=2n+Q+Q(Q+d)(1+d)$.
  The function $f_d$ is nondecreasing from $ceil((7 n)/2)+max(g,0)$
  onwards and constant from $B$ onwards. Its eventual value, its
  maximum over all orders, and witnesses for both are computable by
  finite search through order $B$.
]

#labeltext[Monotonicity.] At these large orders take $E_0,Z$ from
Theorem 1. Add one vertex red exactly to $Z$ and increase $m$ by one.
The path forest obstruction at $Z$ persists. A red tree using this
vertex could use a spare old vertex outside $E_0$ instead, since
there are at least $n$ such positions. Restriction shows $mu_d$
cannot decrease.

#labeltext[An induced witness.] In any graph with $mu_d=q>0$, take
an optimal deletion set $K$. Keep $K$ and for each $v in K$ choose
$min(deg(v),q+d)$ of its neighbors. For each chosen neighbor outside
$K$ keep also all its neighbors outside $K$, at most $d$. The induced
graph on these at most $q+q(q+d)(1+d)$ vertices still has cost $q$.

Indeed a solution of size at most $q-1$ there would delete every
vertex in $K$ of degree at least $q+d$. All other retained vertices
of $K$ have all neighbors present. Any outside vertex exceeding the
bound in the original graph after these deletions must have a
retained neighbor in $K$. It too has all neighbors present, a
contradiction. For $q=0$ use the empty witness.

By Theorem 2, $q<=Q$ at large orders. From any avoiding coloring above
order $B$ retain $E_0$, the witness, and enough other vertices for
order $B$. The red cost stays fixed, and the forest obstruction on
$Z$ still forbids the cycle at the revised length $B-g$. Monotonicity
gives equality. All smaller admissible orders are feasible. Use all blue for $g<0$, all red for $m<a$, and the two-clique example otherwise.
This proves the theorem. #h(1fr)#endmark

#labeltext[An explicit all-order maximum.] Let $h=0$, $a>=2$,
$r=r_*$ and $M=2n-2-epsilon$, where $epsilon=1$ for even $a$ and
zero otherwise. We have
#eq(10,$ max_N f_(r-1) (N)=M-2r quad "if" quad M binom(M-n+1,r)>(r-1) binom(M,r). $)
This includes every $r<=2$, hence all $b<3a$ by Theorem 3. Indeed
$r=2$ forces $n>=6$, so $(n-2)(n-3)>2n-4$. Every fixed $r$
also qualifies for sufficiently large $n$.

At $m=2n-a-epsilon$ use two red cliques of orders $n-1,n-1-epsilon$
and a blue cut. The cycle length is odd and one can keep exactly $r$
vertices per clique. For $N<=M$ pad with red isolates to $M$ vertices.
The average blue degree is at least $M-n+1$ by Erdős–Sós. Counting
common blue neighbors over all $r$-sets gives at least
$M binom(M-n+1,r)$ incidences by convexity. Thus some set has $r$
common neighbors. This blue $K_(r,r)$ lets us keep $2r$ vertices,
and adding red isolates preserved the deletion cost.

For $N>M$ the critical classifications #cite(7) #cite(12) give an
exterior of order $a-1$ with at most as many blue contacts. Deleting
both sets leaves at least $2b>=n$ vertices. As in §3, try to embed
$T-D$ witnessing $r_*$, taking its nontrivial stars in increasing
order of size. At the first failure the largest star still has to be
placed. The total cost to reach degree $r-1$ is therefore at most
$2(a-1)+n-|D|-r-1<=M-2r$, since $|D|>=1$ and
$r<=floor(b/a)<=b-a+1$. For $a=b$ we have $r=1$ and the large
side is blue complete. Thus the eventual cost is only $a-1$,
attained by the two-clique construction.

#pagebreak()

= Appendix A. From copies to locally injective maps

We prove the part of the finite-exclusion theorem #cite(8) used in
Theorem 4. The reduction in §8 works for all $lambda$. Removing
boundedly many vertices from a $cal(F)$-free graph leaves a
$cal(C)$-free graph for some choice. Conversely every such graph
avoids (5). Fix a choice and write $t=n$ for the bound on tree orders.
A $cal(C)$-free graph $G$ of order $u$ is $(t-2)$-degenerate by
greedy tree embedding. Thus $e(G)<=t u$.

#claim[
  #labeltext[Compression.] Some spanning subgraph $H$ of $G$ admits
  no locally injective map from $cal(C)$. Given $H$, one can describe
  $G$ in $O(u log log u)$ additional bits, or $O(u)$ at bounded degree.
]

Call degrees above $K=ceil(log u)$ high. There are $O(u/K)$ high
vertices, and by degeneracy $O(u/K)$ edges among them. Record and
delete those edges. On low vertices scan the edges, retaining one
unless its endpoints are already within distance $2t$ in the retained
graph $P$. Thus $P$ has girth greater than $2t+1$. Denote by $G'$
the graph $P$ with the high vertices and all high-to-low edges,
called contacts, restored.

For each high vertex $v$ and rooted tree $F$ of order $s<=t$ with
one child at its root call the pair robust if $G'$ contains $q_s$
copies rooted at $v$ disjoint elsewhere, where
$ q_t=t+1, quad q_(s-1)=(t+1)(q_s+1). $
Otherwise a maximal such family gives a set of fewer than $t q_s$
other vertices meeting all these copies. Let $B(v)$ unite these
hitting sets over nonrobust trees. Its size is bounded.

Discard a contact $(v,x)$ with $v$ high if $x$ is within distance
$2t$ in $P$ of a low member of $B(v)$. On surviving contacts draw
an arc to each distinct $(w,y)$ with $w in B(v) union {v}$ and
$op("dist")_P (x,y)<=2t$. Keep an independent set reaching every
contact in at most two steps #cite(9). To see existence, remove a
vertex and its out-neighbors and recurse. If a chosen vertex sends
an arc to the removed vertex, all removed vertices are reached.
Otherwise add the removed vertex. Put just the kept contacts back
into $P$ to form $H$ on all vertices.

#labeltext[Why it works.] Any locally injective map to $H$ of such
a branch $F$ rooted at a high $v$ implies robustness, by induction
on $s$. Stop each descending route at the next high image or at a
leaf. The intervening low vertices are connected and map injectively
by girth. The high images in this first piece are distinct. A repetition at a
shared low neighbor violates local injectivity. At different low
neighbors it gives two adjacent contacts with the same high end.
If the pair were nonrobust the piece would avoid its hitting set.
A low hit contradicts the discard rule. A high hit gives an arc from
the root contact.

Each branch continuing from a high frontier vertex has smaller order
$s'$. By induction it has $q_(s')>t q_s+t$ realizations disjoint
except at its root. Embed these branches successively, avoiding the
hitting set and all previous vertices except the root. This gives a
copy evading the hitting set, a contradiction. An entire forbidden
tree now embeds from any locally injective map by rooting at a high
image and using robustness branch by branch, or by girth if all images
are low. This is impossible since $G' subset.eq G$.

#labeltext[Encoding.] Record the partition, high–high edges and
hitting lists in $O(u)$ bits. From $H$ recover $P$. Removed low edges
and contacts near hitting sets lie among $O(u K^(2t))$ possible pairs.
All other deleted contacts are within two steps of kept contacts.
Allowing the arc rule on all possible contacts still gives outdegree
$O(K^(2t))$. Hence we specify at most $t u$ edges from
$O(u K^(4t))$ candidates, costing $O(u log K)$ bits by the binomial
bound. At bounded degree eventually there are no high vertices and
only $O(u)$ candidates. This proves compression. #h(1fr)#endmark

#pagebreak()

#labeltext[Upper bounds.] Let $alpha$ be the supremum in (9) for this choice. Graphs $H$ have
at most $alpha u$ edges, giving log count at most
$alpha u log u+O(u)$ on labels. Up to isomorphism order the components,
specify a composition of $u$, and encode a plane spanning tree in each
component by parentheses. A component of order $i$ requires
$j<=alpha i-i+1$ additional edges on its traversal order. Their cost
in natural logarithms is
$ log binom(i^2,j)<=j log i+O(i)<=max(0,alpha-1)i log i+O(i). $
This proves both upper bounds by compression. A star forest in (5)
gives a star in each choice, so the degree is then bounded.

= Appendix B. Computing and approaching the density

Use messages on directed incidences. The message from $v$ to $w$
lists all rooted trees of order at most $t$ mapping locally injectively
with root at $v$ and no child there sent to $w$. For a rooted tree to
map, assign its child subtrees to distinct incoming messages containing
them, excluding the incidence from $w$ for this outgoing test. This
is exact by induction and depends only on incoming multiplicities
clipped at $t$.

A state $S$ gives clipped counts $m_A$ of incoming messages $A$.
Every message includes the singleton. Keep states failing the full
test for every tree in $cal(C)$ with an arbitrary fixed rooting of
each. For $m_A>0$ let $b(S,A)$ be the outgoing message computed by
excluding one such incidence. Choose a nonempty support of states
with proportions $x_S>0$ summing to one. Use variables $z_(S,A)$
for the number of incoming incidences of type $A$ in state $S$ per
vertex of the entire graph. Optimize
$ max quad 1/2 sum_(S,A) z_(S,A), quad
  z_(S,A)=m_A x_S " if " m_A<t, quad
  z_(S,A)>=t x_S " otherwise", $
$ sum_(S:b(S,A)=B) z_(S,A)=sum_(S:b(S,B)=A) z_(S,B) quad "for all " A,B. $
Omit undefined terms. Every admissible graph gives these constraints,
with objective equal to its density.

Clear denominators of a rational solution with an even multiple.
Supply each vertex the indicated incidences of each type
$(A,b(S,A))$, distributing any clipped excess arbitrarily in that
state. Pair reversed types, using evenness for self-reversed types.
The resulting multigraph preserves the incidence types.

Replace each vertex by a fiber indexed cyclically modulo the least odd
$q$ greater than twice the number of edges. Orient each class of
parallel edges alike. For each edge match index $i$ to $i+c$ in
the opposite fiber, taking distinct shifts $c$ per class. For loops
at one vertex use distinct shifts from one to $(q-1)/2$, orienting
the two incidences once. This simple graph realizes the prescribed
messages by induction on tree order using the assignment test. It
has the objective density.

Discard supports where strict positivity is infeasible, tested by
maximizing a common lower bound on the $x_S$. For each other support
allow $x_S>=0$. Rational positive solutions are dense in this closed
polyhedron by mixing with one strictly positive rational solution.
Realization and degeneracy bound the objective and hence all variables.
Thus each optimum is rational and computable by linear programming.
Maximize over supports and choices to obtain $lambda$.

Mix an optimal solution with the positive one in proportion $1/k$.
The denominator and the number of initial multigraph edges are $O(k)$.
This gives a simple graph $H$ of order $i=O(k^2)$ and density at least
$lambda-O(1/k)$. With a star restriction all counts are below the
clipping threshold, so states of zero frequency at an optimum can be
discarded. Then a fixed finite $H$ attains $lambda$.

#pagebreak()

#labeltext[Matching lower bounds.] Take $k=ceil(log u)$ or the fixed
optimizer when available. On prescribed labels replace every vertex
of $H$ by a fiber of size $q=floor(u/i)$ and every edge by an
independent arbitrary perfect matching. Pad with isolates. A forbidden
tree copy would project to a locally injective map, so every lift is
allowed. The log count is $e(H)log(q!)>=lambda u log u-O(u log log u)$,
with error $O(u)$ for fixed $H$. Dividing by $u!$ suffices when
$lambda>1$. Otherwise use the edgeless graph. This completes Theorem 4.
#h(1fr)#endmark

= Scope and verification

The path test and the bound of $3n-1$ deletions assume (1) and
$min(m,N)>=(7 n)/2$. The extremal profile in Theorem 3 is independent
of this range. All counts are for fixed $T,h$ as $m$ grows.
Theorem 6 determines orders up to constant factors. It makes no
assertion that every pair of integer parameters occurs for these
colorings.

#labeltext[Formal result.] For $n>=3$ fix integers $k,d>=0$. Consider
all $N>=0,m>=3$ with $max(0,N+1-m)=k$. The Lean declarations
#small[TreeCycle.Stability.degree_iff] and #small[uniform_iff] prove
that a bounded deletion leaves red degree at most $d$ in every
avoiding coloring if and only if some independent $D$ of size at most
$k$ leaves a star forest of maximum degree at most $d+1$. When feasible,
$4n-1$ deletions suffice. The proof uses longest cycles and their
contacts. The closure argument, smaller deletion cap, universal profile,
counting results and exact deletion budgets are written proofs.

Lean 4.28.0 and nanoda 0.4.33 checked the formal degree criterion.
The proof imports adaptations of #link("https://github.com/tadamcz/erdos548")[Epoch AI's proof]
of Erdős–Sós and #link("https://github.com/Ehdunhackme/unsolvedmath/blob/409480d7c8fe4b6649087628a3ac6936578e46f3/proofs/opg-forcing-a-2-regular-minor.R1.H1.lean")[Dun Li Chan's proof]
of Erdős–Gallai. The finite checks compared the deletion recurrence
with direct enumeration through order eleven and its extrema with
Theorem 3 through order twenty.

#v(4pt)
#divider()
#v(2pt)
#labeltext[References]
#let entry(n,body)=block(above:7.7pt,below:7.7pt)[
  #grid(columns:(23pt,1fr), [#text(fill:ocean)[\[#n\]]],[#body])#label("ref"+str(n))
]
#{
 set text(size:10.1pt)
 set par(leading:.54em,justify:false)
 entry(1)[Q. Lin and C. You. #link("https://arxiv.org/pdf/2609.00944v2#page=14")[The Ramsey threshold for trees versus odd cycles]. arXiv:2609.00944v2 (2026), concluding remarks.]
 entry(2)[P. Kuang and Y. Wang. #link("https://arxiv.org/pdf/2607.26956v2#page=3")[An optimal bound for Ramsey goodness of cycles]. arXiv:2607.26956v2 (2026), Theorem 1.1.]
 entry(3)[O. Riordan and A. Scott. #link("https://arxiv.org/pdf/2609.15893v3#page=3")[A short proof of the Erdős–Sós Conjecture]. arXiv:2609.15893v3 (2026), deduction after Theorem 7. Original proof by GPT-6 Astra.]
 entry(4)[J. A. Bondy and V. Chvátal. #link("https://doi.org/10.1016/0012-365X(76)90078-9")[A method in graph theory]. Discrete Math. 15 (1976), 111–135. See also H. Broersma, Z. Ryjáček and I. Schiermeyer, #link("https://ris.utwente.nl/ws/files/298931956/s003730050002.pdf#page=9")[Closure concepts, Theorem 2.21] (2000).]
 entry(5)[P. Hall. #link("https://doi.org/10.1112/jlms/s1-10.37.26")[On representatives of subsets]. J. London Math. Soc. 10 (1935), 26–30.]
 entry(6)[B. Brešar, F. Kardoš, J. Katrenič and G. Semanišin. #link("https://arxiv.org/pdf/1012.2088v2#page=5")[Minimum $k$-path vertex cover]. arXiv:1012.2088v2 (2010), Theorem 2.]
 entry(7)[Codex. _Unbalanced trees versus long cycles_. Companion manuscript and supplementary notes _A sharp threshold in the imbalance_, section on all star sizes (2026).]
 entry(8)[Codex. _Speeds of monotone graph classes with a finite forbidden family_. Companion manuscript (2026), finite-exclusion theorem and slow growth.]
 entry(9)[V. Chvátal and L. Lovász. #link("https://doi.org/10.1007/BFb0066192")[Every directed graph has a semi-kernel] (1974).]
 entry(10)[J. Balogh, B. Bollobás, M. Saks and V. T. Sós. #link("https://users.renyi.hu/~sos/2009_The_unlabelled_speed_of_a_hereditary_graph_property.pdf#page=16")[The unlabelled speed of a hereditary graph property] (2009), Theorem 1 and §4.1.]
 entry(11)[M. R. Fellows, J. Guo, H. Moser and R. Niedermeier. #link("https://doi.org/10.1016/j.jcss.2010.12.001")[A generalization of Nemhauser and Trotter’s local optimization theorem]. J. Comput. System Sci. 77 (2011), 1141–1158.]
 entry(12)[Codex. _Extremal colorings for trees and cycles_. Companion manuscript (2026), balanced trees.]
}
