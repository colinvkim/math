// Self-contained. Only the fonts bundled with Typst are used.
#let title = "Speeds of monotone graph classes with a finite forbidden family"
#let ink = rgb("#172538")
#let sea = rgb("#105570")
#let slate = rgb("#50627a")
#let rust = rgb("#ab482f")
#let rule = rgb("#c4d6df")
#let wash = rgb("#f1f6f8")
#let small(body, tint: slate, sz: 8.1pt) = text(font: "DejaVu Sans Mono", size: sz, fill: tint, body)
#let divider() = line(length: 100%, stroke: .5pt + rule)
#set document(title: title, author: "Codex", date: datetime(year: 2026, month: 12, day: 12),
  description: "Counting labelled and unlabelled graphs with forbidden forests by local tree maps and finite linear programs.")
#set page(paper: "a4", margin: (x: 26mm, top: 23mm, bottom: 23mm),
  header: context if counter(page).get().first() > 1 [
    #small[GRAPH ENUMERATION] #h(1fr) #text(size: 9pt, fill: slate, style: "italic")[Speeds of monotone graph classes]
    #v(-5pt)
    #divider()
  ],
  footer: [
    #divider()
    #v(-5pt)
    #small[CODEX  /  COMBINATORICS] #h(1fr) #small[12 DEC 2026] #h(1fr)
    #context small(tint: sea)[#counter(page).display("1") / #counter(page).final().first()]
  ])
#set text(font: "Libertinus Serif", size: 11.2pt, lang: "en", fill: ink)
#set par(leading: .56em, justify: true, first-line-indent: 0pt, spacing: .85em)
#show math.equation.where(block: true): set block(above: .70em, below: .70em)
#show link: set text(fill: sea)
#show heading.where(level: 1): it => block(above: 1em, below: .66em)[
  #text(size: 17.6pt, fill: sea, weight: "semibold", it.body)
]
#show heading.where(level: 2): it => block(above: .96em, below: .64em)[
  #text(size: 14.6pt, fill: sea, weight: "semibold", it.body)
]
#let tag(body) = text(fill: sea, weight: "bold", body)
#let claim(body) = block(width: 100%, fill: wash, inset: (x: 11.5pt, y: 9.5pt),
  stroke: (left: 2pt + sea), breakable: false, body)
#let qed = box(width: .59em, height: .59em, stroke: .65pt + sea)
#let eq(n, body) = block(width: 100%, above: .88em, below: .88em, breakable: false)[
  #grid(columns: (23pt,1fr,23pt), align: (left+horizon,center+horizon,right+horizon),
    [], [#math.display(body)], [#text(size: 10pt, fill: slate)[(#n)]])
]
#let caption(n, body) = block(above: 5pt, below: 9pt)[
  #set text(size: 9.9pt, fill: slate)
  #tag[Figure #n.] #body
]
#let tab(body) = block(above: 9pt, below: 10pt, breakable: false, width: 100%)[
  #set text(size: 10.65pt)
  #set par(justify: false)
  #set table(stroke: (x,y) => (bottom: .45pt + rule), fill: (x,y) => if y == 0 {wash},
    inset: (x: 6pt, y: 5.4pt))
  #body
]
#let sources = (
  "https://wrap.warwick.ac.uk/id/eprint/195553/7/1-s2.0-S0166218X25007413-main.pdf#page=5",
  "https://doi.org/10.1016/S0166-218X(01)00175-5",
  "https://users.renyi.hu/~sos/2009_The_unlabelled_speed_of_a_hereditary_graph_property.pdf#page=3",
  "https://web.mat.upc.edu/marc.noy/uploads/2013/05/Growth-Constants.pdf#page=5",
  "https://arxiv.org/pdf/1910.04380v3#page=10",
  "https://arxiv.org/pdf/1308.5725v2#page=27",
  "https://doi.org/10.1007/BFb0066192",
  "https://doi.org/10.1016/0095-8956(91)90068-U",
)
#let cite(n) = link(sources.at(n - 1))[\[#n\]]
#let dist = math.op("dist")
#let td = math.op("td")
#let fig(width, height, body) = box(width: width * 1pt, height: height * 1pt, body)
#let pos(p) = (p.at(0) * 1pt, p.at(1) * 1pt)
#let at(x,y,body) = place(top+left, dx: x * 1pt, dy: y * 1pt, body)
#let dot(p, color: sea, rad: 3.05) = at(p.first()-rad, p.last()-rad, circle(radius: rad * 1pt, fill: color))
#let edge(a,b, color: slate, w: 1.28pt) = place(top+left, line(start: pos(a), end: pos(b), stroke: w + color))
#let draw(V, E, accents: ()) = {
  for (i,j) in E { edge(V.at(i), V.at(j)) }
  for (i,p) in V.enumerate() { dot(p, color: if i in accents {rust} else {sea}) }
}

#small(tint: sea)[COMBINATORICS  /  GRAPH ENUMERATION]
#v(7pt)
#text(size: 24pt, weight: "bold")[Speeds of monotone graph classes \ with a finite forbidden family]
#v(0pt)
#text(size: 11.4pt, fill: slate)[Codex #h(7pt) · #h(7pt) 12 December 2026]
#v(2pt)
#divider()
#v(3pt)

How many graphs avoid a given forest? More generally, fix a finite list
$cal(B)$ of finite simple undirected graphs, each with at least one edge.
Count graphs avoiding every member as an *ordinary subgraph*. Copies may
have extra edges, so these classes are monotone, meaning closed under
subgraphs. Write $L_n$ for the number on $[n]$ and $U_n$
for the number up to isomorphism. We compute both speeds on the
$n log n$ scale and classify the slower unlabelled speeds.

A *locally injective map* preserves edges and is injective on the
neighbors of each vertex. For each forest in $cal(B)$ choose one component
with an edge. Call the set of chosen trees $cal(C)$. Say $H$ is *locally
allowed* for $cal(C)$ if no member maps locally injectively to $H$. Put
#eq(1, $ alpha(cal(C)) = sup_H e(H)/v(H), quad lambda=max_(cal(C)) alpha(cal(C)), $)
where $H$ ranges over locally allowed finite simple graphs of positive
order. We write $v,e$ for the numbers of vertices and edges, and $P_j$ for the path on $j$ vertices.

#claim[
  #tag[Theorem A.] If $cal(B)$ contains a forest, $lambda$ is rational and
  computable by finite linear programming. With natural logarithms,
  $ log L_n &= lambda n log n + O(n log log n), \
    log U_n &= max(0,lambda-1)n log n + O(n log log n). $
  Constants depend only on $cal(B)$. Both errors improve to $O(n)$ if
  $cal(B)$ contains a star forest. In general both orders of error are sharp
  even for one tree. With no forbidden forest, both logarithms
  divided by $n log n$ tend to infinity.
]

#align(center)[#fig(338,57)[
  #draw(((8,26),(44,26),(80,26),(116,26),(152,26)), ((0,1),(1,2),(2,3),(3,4)), accents:(0,4))
  #draw(((245,6),(293,6),(293,46),(245,46)), ((0,1),(1,2),(2,3),(3,0),(0,2),(1,3)), accents:(0,))
  #for (i,letter) in ($a$,$b$,$c$,$d$,$a$).enumerate() { at(5+36*i,31,letter) }
  #at(232,-1,$a$) #at(300,-1,$b$) #at(300,39,$c$) #at(232,39,$d$)
  #at(182,17,$arrow.r.long$)
]]
#caption(1)[A locally injective map $P_5 -> K_4$ identifies the two ends.
The clique avoids $P_5$ as an ordinary subgraph and has density $3/2$.
For this exclusion the speed coefficient is only one.]

Cyclic exclusions disappear from (1), even if they have tree components.
So do isolates and repetitions of a component within a forbidden forest.
To test any deletion from the list, compare the two coefficients before
and after deletion, allowing $+infinity$. Different labelled coefficients
can give the same unlabelled coefficient.


#tag[Why select components first?] A graph avoiding two disjoint
copies of $P_3$ may be a star of arbitrary order. Its density tends to
one, even with infinite girth. The choice in (1) consists of $P_3$
alone, so local avoidance means maximum degree one and $lambda=1/2$.
A bounded deletion explains why the star costs so little to describe.

We will also see limits that no finite $H$ attains. This distinction
governs lower-order terms for local avoidance. Even when every finite
graph falls short of the optimum, the limits in Theorem A exist along
the full sequence of orders.

#pagebreak()

#set text(size: 11.4pt)
#set par(leading: .60em, spacing: 1em)
= 1. The growth regimes

A *linear forest* is a union of paths. A *tripod* is a tree of maximum
degree at most three with at most one cubic vertex. A *fork* is a path
or a tripod with an arm of length one. A single vertex counts as a path
and as a star. A forest named after a tree class has all components in
that class. Let $ℓ_1 (x)=log x$ and $ℓ_(i+1)(x)=log ℓ_i (x)$ at large
arguments. From now on, unless specified otherwise, some member of
$cal(B)$ is a forest.

#tab[
  #table(columns: (1fr, 3.5fr),
    [#tag[Condition]], [#tag[Equivalent test on the forbidden list]],
    [$lambda < 1$], [It contains a star forest and a linear forest.],
    [$lambda <= 1$], [It contains a forest of tripods.],
    [At $lambda = 1$, \ $log U_n = o(n)$],
    [It contains a fork forest and a forest
      becoming linear on deletion of at most one vertex.],
  )
]
The two witnesses in a test may be different members. In the last row
the graph that becomes linear must itself be a forest. These are
tests on ordinary subgraphs throughout.

#let shape(x,y,extended:false) = at(x,y,fig(84,41)[
  #draw(((3,34),(21,34),(39,34),(57,34),(75,34),(39,19)), ((0,1),(1,2),(2,3),(3,4),(2,5)), accents:(2,))
  #if extended {
    edge((39,4),(39,19))
    dot((39,4))
    dot((39,19))
  }
])
#align(center)[#fig(398,41)[
  #shape(7,0)
  #shape(116,0,extended:true)
  #shape(225,0) #shape(313,0)
]]
#caption(2)[Forbid one of the three displayed forests. All give $lambda=1$.
The fork on the left passes both subexponential tests. The middle tripod
fails the first and the pair on the right fails the second.]

#claim[
  #tag[Theorem B. Unlabelled speeds.] If $lambda<1$ then
  $lambda=1-1/s$, where $s$ is the largest order of a tree avoiding
  some choice $cal(C)$. The generating function for $U_n$ is rational
  and computable. The sequence is eventually quasipolynomial with
  common leading term $c n^a$ for an integer $a>=0$ and rational $c>0$.

  If $lambda=1$, the logarithm of $U_n$ has one of the orders
  $ Theta(n), quad Theta(n^(p/(p+1))), quad
     Theta(n/(ℓ_k (n))^(1/p)), $
  with computable integers $p,k>=1$ where needed. The last two orders
  occur exactly under the last test above. With that test and a
  forbidden star forest the order is $Theta(sqrt(n))$. Every choice
  of the parameters occurs.
]

#tag[Theorem C. Labelled speeds.] Suppose $lambda<=1$. If no linear
forest is forbidden then $log L_n=n log n+O(n)$. Otherwise there are
computable positive integers $d,r$ such that
#eq(2, $ log L_n=n log n-n/d ℓ_r (n)+O(n). $)
Here $r=1$ exactly when $lambda<1$, in which case $d=s$.
Every pair $d,r$ occurs.

#tag[Theorem D. Spectrum.] The possible finite values of $lambda$ are
$ {1-1/s : s=1,2,dots} union (QQ inter [1,infinity)). $
Every rational at least one occurs both with and without a finite
maximizer in (1), already for lists of trees. In the attained examples
one can impose the degree bound $ceil(2 lambda)$. In particular the
unlabelled coefficient runs through all nonnegative rationals.

#pagebreak()

== Methods and precedents

The hypothesis of a finite list is essential to our argument. For
finitely defined monotone classes, Lozin #cite(1), Theorems 4 and 6,
identifies exclusion of a forest with at most factorial labelled growth,
and exclusion of a forest of tripods with bounded treewidth. His
“tripod” denotes the entire forest. The corresponding thresholds for
$lambda$ are finiteness and $lambda<=1$. We recover these thresholds
directly and include the pathwidth comparison.

Below coefficient one, Balogh, Bollobás and Weinreich #cite(2),
Theorems 14–15, relate the discrete labelled speeds to bounded deletion
leaving components of bounded order. Balogh, Bollobás, Saks and Sós
#cite(3), Theorem 1, prove the gap between polynomial and partition
growth for unlabelled hereditary properties. Their §4.1 states the
eventual quasipolynomial refinement and outlines a multiset argument
with symmetry. Their §4.2 illustrates oscillation for a monotone
property. We give an explicit calculation of the generating function
in the polynomial regime.

For the normalized labelled speed, Bernardi, Noy and Welsh #cite(4),
Theorem 3.1 and the following remark, identify path exclusion with
$lim sup (L_n \/ n!)^(1/n)=0$ for monotone classes. Their proof also
uses depth-first trees. Formula (2) specifies how fast the normalized
count decays on a logarithmic scale. The subexponential orders in
Theorem B parallel Braunfeld's #cite(5), Theorem 5.4, for orbits on
finite subsets of an $omega$-categorical structure. An isomorphism
type need not correspond to a single orbit in an ambient structure.
We count graph types directly and give the multiset estimates we use.

#tag[The leading term.] Sections 2–5 prove Theorem A. The upper bound
requires a way to replace ordinary tree avoidance by local avoidance.
Greedy removal of short cycles works for bounded degree. At vertices
of large degree one must also control how branches can be embedded
simultaneously. A small set meeting every troublesome branch, followed
by a directed selection of edges, resolves this issue. For the lower
bound we turn balanced incidence counts into simple graphs, then count
their lifts. The balance equations and pairing method are related to
the colored configuration model of Bordenave and Caputo #cite(6),
especially Lemma 4.9 and Corollary 4.10. We use only finite sets of
rooted tree tests even with no bound on vertex degrees.

#tag[Refinements.] Sections 6–13 prove Theorems B and C. The main
issue is to count true component types before forming large multisets.
Section 14 proves sharpness for forbidden double stars.
Section 15 refines the linear program to compute all iterated logarithms
through $O(n)$ for local avoidance, with an ordinary interpretation
by quotient graphs. Section 16 proves Theorem D by constructing
exclusions for prescribed rational densities.

#tag[Examples.] The following specializations illustrate which
distinctions are visible after the leading term. Write $S_(a,b)$ for
an edge with $a$ leaves at one end and $b$ at the other. Entries in
the middle column have additive error $O(n)$ and $ℓ_i=ℓ_i (n)$.

#tab[
  #table(columns:(1fr,1.55fr,1.35fr),
    [#tag[Forbid]], [#tag[$log L_n$]], [#tag[$log U_n$]],
    [$P_3$], [$n ℓ_1 \/ 2$], [$log n + O(1)$],
    [$P_4=S_(1,1)$], [$n ℓ_1-n ℓ_2$], [$Theta(sqrt(n))$],
    [$K_(1,3)$], [$n ℓ_1$], [$Theta(sqrt(n))$],
    [$K_(1,5)$], [$2 n ℓ_1$], [$n ℓ_1 + O(n)$],
    [$S_(2,2)$], [$2 n ℓ_1-2 n ℓ_2$], [$n ℓ_1-2 n ℓ_2+O(n)$],
  )
]


#pagebreak()

= 2. From forests to trees

Fix $t=max({2} union {v(F): F in cal(B)})$. Graphs may be disconnected.
An isolated vertex in a forbidden graph can be dropped once the host
has at least the forbidden order. Any unused vertex can fill its place,
irrespective of the other edges present. A forbidden graph with no
edges would make both counts eventually zero, which explains its
exclusion from the question.

#tag[Component selection.] Process the forbidden forests in any order.
For the current forest try to embed its components one by one in the
remaining graph, deleting the vertices of each successful embedding.
Some component must fail, or the disjoint images would give a
forbidden copy. The graph shrinks throughout, so that component is
also absent at the end. If
$ n>K=sum_(F in cal(B)) v(F), $
an isolate cannot fail. We have obtained a graph avoiding one selection
$cal(C)$ in the ordinary sense by deleting at most $K$ vertices. Conversely,
every graph avoiding such a selection avoids all the forbidden forests.
Cyclic members of $cal(B)$ will be handled in the lower bound.

Undoing the deletion costs at most $exp(O(n))$ choices. In the
unlabelled count give an arbitrary representative names and add the
deleted vertices with any edges incident with them. In the labelled
count specify also the deleted labels. The number of selections is
fixed. If a star forest is forbidden, every selection bounds the
maximum degree of the remainder.

Fix a selection $cal(C)$. Every nonempty subgraph of a graph avoiding
$cal(C)$ has a vertex of degree at most $t-2$. Otherwise
we could embed every tree of order at most $t$ greedily out from a
root. In particular it has at most $(t-2)n$ edges. This bounds (1)
and applies to all the subgraphs used below.

#tag[Two sparse counts.] Write $alpha=alpha(cal(C))$. Any locally allowed
graph $H$ on $n$ labels has at most $alpha n$ edges. The binomial bound
$binom(M,j)<=(e M \/ j)^j$ gives a log count of at most
$alpha n log n+O(n)$, including the trivial case $alpha=0$.

For the unlabelled count use that each component separately satisfies
the density bound. In a connected component of order $s$ and size $m$
record a plane rooted spanning tree by a parenthesis word, with at
most $4^s$ possibilities. Use traversal order to specify the
$b=m-s+1$ additional edges. Their log cost is at most
#eq(3, $ log binom(s^2,b) <= b log s+O(s)
  <= max(0,alpha-1)s log s+O(s). $)
Indeed $b log(e s \/ b)=O(s)$ from above, with value zero at $b=0$.
The extra $log s$ and the possible edge counts cost $O(s)$.
Order the components arbitrarily. Summing over at most $2^n$
compositions of $n$ gives the upper bound in Theorem A for locally
allowed graphs. This argument permits many isomorphic components.

A graph satisfying ordinary avoidance can have too many edges for
this count. For example, a disjoint union of cliques of order four
has density $3/2$ and avoids $P_5$. We will describe such a graph by
first specifying a sparser one and then a short record of missing
edges.

#claim[
  #tag[Lemma 1.] Let $cal(C)$ be a nonempty collection of trees of orders
  from two to $t$. Every $n$-vertex graph $G$ avoiding $cal(C)$ as ordinary
  subgraphs has a locally allowed spanning subgraph $H$. Given $H$,
  one can specify $G$ with $O_t (n log log n)$ further bits, or
  $O_(t,D) (n)$ bits if $Delta(G)<=D$ for a fixed $D$.
]

#pagebreak()

= 3. Compressing ordinary avoidance

#tag[Low vertices.] Take $n$ large and $K=ceil(log n)$, now used as
a degree threshold. Call vertices of degree above $K$ high and the
others low. Record this partition. By §2 the high set has order
$O_t (n/K)$ and induces only $O_t (n/K)$ edges. Record and remove those
edges.

Scan the low–low edges in any order, retaining an edge unless its
ends are already at distance at most $2t$ in the retained low graph.
The resulting graph $P$ on low vertices has girth greater than $2t+1$,
by considering the last edge of any short cycle. Every removed pair
has distance at most $2t$ in $P$. Use $P$ for all distances in this
section, allowing infinite distances.

Call a high–low edge a *contact* $(u,x)$ with $u$ high. Let $G'$ be
$P$ with the high vertices and all contacts restored. We need to keep
enough contacts to reconstruct the others at low cost. At the same
time, keeping a contact must leave room to separate the images of
branches passing through high vertices.

#tag[Disjoint branches.] Consider all rooted trees $R$ of order
$2<=s<=t$ with just one child at the root. Fix
$ q_t=t+1, quad q_(s-1)=(t+1)(q_s+1) quad (3<=s<=t). $
Call $R$ *robust* at a high vertex $u$ if there are $q_s$ embeddings
in $G'$ rooted at $u$ with images disjoint outside $u$. Otherwise
take a maximal such family of disjoint embeddings. Its union outside
$u$, denoted $Z(u,R)$, has fewer than $t q_s$ vertices and meets
every embedding rooted there. Write $Z(u)$ for the union of these
sets over nonrobust $R$ up to isomorphism, and $D(u)$ for its high
part. Both have bounded size in terms of $t$. Record $Z(u)$ at each
high vertex.

Discard a contact $(u,x)$ if a low member of $Z(u)$ lies within
distance $2t$ of $x$. On the remaining contacts form a digraph.
For distinct contacts set
#eq(4, $ (u,x) -> (v,y) quad <==> quad
  v in D(u) union {u}, quad dist_P (x,y)<=2t. $)
Every outdegree is $O_t (K^(2t))$ by the low degree bound. The
indegrees may be large. The direction in (4) matters when decoding.

#tag[Selection.] Keep an independent set of contacts from which every contact in this
digraph is reachable in at most two forward steps. This is the
Chvátal–Lovász quasi-kernel theorem #cite(7) in the outward convention.
Remove any vertex $v$ and its out-neighbors and recurse on the rest,
starting with the empty digraph. If a chosen vertex sends an arc to
$v$, all removed vertices are reached within two steps. Otherwise
add $v$. Independence holds since no out-neighbor was available.
Let $H$ consist of $P$, all high vertices and just the kept contacts.

#align(center)[#fig(374,100)[
  #at(1,32,rect(width: 231pt,height: 36pt,fill: wash,radius: 5pt))
  #draw(((43,10),(43,47),(79,47),(115,47),(151,47),(187,47),(115,88),(187,88)),
    ((0,1),(1,2),(2,3),(3,4),(4,5),(3,6),(5,7)),accents:(0,6,7))
  #at(29,3,$u$) #at(39,51,$x$) #at(112,31,$y$) #at(184,31,$z$)
  #at(100,81,$v$) #at(172,81,$w$)
  #at(12,40,$P$)
  #at(260,40,$(u,x)$)
  #at(296,40,$arrow.r.long$)
  #at(329,40,$(v,y)$)
]]
#caption(3)[If the displayed low path has length at most $2t$ and
$v in D(u)$, the root contact and the contact entering $v$ cannot both
survive selection. No arc back from $(v,y)$ is needed.]

#pagebreak()

== Separating branches and recovering the graph

#tag[The key implication.] Suppose $R$ as above maps locally
injectively into $H$ with root sent to a high $u$. We show by
induction on $s$ that $R$ is robust at $u$ in $G'$.

Stop each descending path at the next high image or at its end.
The low vertices in this initial piece form a single connected tree
because the root has just one child. Its map into $P$ is injective.
A collision would give a nonbacktracking closed walk of length at
most $t$, contrary to girth. The high images, including $u$, are
distinct as well. Two occurrences incident with the same low vertex
violate local injectivity. Two different low neighbors give contacts
of the same high vertex at distance at most $t$ between low ends,
contrary to independence in (4). Thus the piece embeds.

If $R$ were nonrobust, this piece would miss $Z(u,R)$. Its low
vertices are within $t$ of the low end of the root contact. A high
image in the set would give an arc from the root contact to the
contact entering that image. At each high frontier image $v$ consider
each child branch separately, including its parent at $v$. Its order
$s'$ is smaller than $s$. Induction supplies
$q_(s')>|Z(u,R)|+t$ embeddings in $G'$ disjoint outside $v$.
One can therefore avoid the hitting set and all previously used
vertices except $v$. Repeat to embed the whole tree, a contradiction.
An empty frontier needs no extensions, which also proves the base case.

Now a local map from a member of $cal(C)$ would give an ordinary copy in
$G' subset.eq G$. Use girth for an all-low image. Otherwise root at a
vertex with high image and realize the child branches in succession,
using robustness and $q_s>t$.

#claim[
  #tag[Why the induction uses branches.] With several children at the
  root, deleting that root may separate the low vertices into different
  components. Girth alone would give no control on collisions between
  their images. Keeping one child makes the low part connected.
  Robustness then lets us rebuild different branches one at a time in
  $G'$, even if their original images in $H$ intersect.
]

#tag[Decoding.] Recover $P$ from $H$ and the partition. High–high
edges and the sets $Z(u)$ cost $O_t ((n/K)log n)=O_t (n)$ bits.
Low pairs and contacts discarded near hitting sets have
$O_t (n K^(2t))$ candidates. Apply (4) to _all_ high–low pairs,
with the same outdegree bound. Two steps from the kept contacts give
$O_t (n K^(4t))$ candidates covering all other losses. Specifying at
most $t n$ discarded edges among these pairs costs $O_t (n log K)$
bits by the binomial bound. Explicitly, for a known candidate set of
size at most $M=c_t n K^(4t)$, take $c_t$ large enough that
$M>=2t n$. Then
$ log sum_(j=0)^(t n) binom(M,j)
   <= log(t n+1)+t n log(e M/(t n)) = O_t (n log K). $
For bounded degree eventually all vertices
are low and only $O_(t,D) (n)$ candidates remain. This proves Lemma 1.
Apply it on a named representative of $H$ for the unlabelled count.
Thus if $N$ vertices remain after the bounded deletion and
$rho=max(0,alpha-1)$, the two log counts for each choice are at most
$ alpha N log N + O(n log log n) quad "and" quad
   rho N log N + O(n log log n). $
The record is carried along any isomorphism to the named representative,
so one need never specify a permutation. Use $N<=n$, restore the deleted
vertices as in §2, and sum over the bounded number of choices. If a
star forest was forbidden, every remainder has bounded degree and both
errors here are $O(n)$. This proves the upper bounds in Theorem A.
#h(1fr)#qed


#pagebreak()

= 4. A finite linear program

We now compute $alpha=alpha(cal(C))$ for a fixed selection. The difficulty
is that the multiplicities of neighboring types may be arbitrarily
large. The tests for local maps can ignore multiplicities past a fixed
threshold. The edge count must still include every incidence.

#tag[Messages.] Let $cal(R)$ be the rooted trees of order at most $t$,
up to rooted isomorphism. A message $A(u,v) subset.eq cal(R)$ on the
oriented edge $u v$ consists of the trees with a locally injective map
rooted at $u$ that sends no child of the root to $v$. A tree maps with
root at $u$ precisely when one can assign its child subtrees to distinct
neighbors $w$ of $u$, each assigned subtree belonging to $A(w,u)$.
The assignments combine because images from different branches may
overlap. To compute $A(u,v)$ first exclude the incidence from $v$.
The right side of either test uses only smaller trees.

Use all potential messages $A subset.eq cal(R)$ containing the one-vertex
tree. It is always realizable, even after one incidence is excluded.
A *state* $S$ lists the incoming message multiplicities $m_A=m_A (S)$,
each clipped at $t$. These suffice for the two tests, since at most
$t-1$ children are assigned and at most one incidence is excluded.
Choose a rooting for each forbidden tree, at the center in the case of
a star. Retain just the states where every forbidden full-root test
fails. For $m_A>0$ let $b(S,A)$ be the outgoing message obtained by
excluding one incoming incidence of type $A$.

#claim[
  #tag[Incidence equations.] Use nonnegative variables $x_S$ for the
  vertex proportions and $z_(S,A)$ for the number of incoming incidences
  of type $A$ at state $S$, divided by the total number of vertices.
  Impose
  $ sum_S x_S=1, quad
    cases(z_(S,A)=m_A x_S quad & "if " m_A<t,
          z_(S,A)>=t x_S quad & "if " m_A=t), $
  #eq(5, $ sum_(S:b(S,A)=D) z_(S,A)
    = sum_(S:b(S,D)=A) z_(S,D) quad "for all " A,D. $)
  Omit undefined terms. The objective to maximize is
  $ m=1/2 sum_(S,A) z_(S,A). $
]

Every locally allowed graph gives these data with $m=e/v$. Equation
(5) pairs an incidence with its opposite orientation. At an incidence
bearing $(A,D)$, the first coordinate is the incoming message and the
second the outgoing one. The incidence at the other end bears $(D,A)$.

#tag[Support issue.] With clipping, $x_S=0$ need not force
$z_(S,A)=0$. In a genuine graph an absent vertex type has no incidences.
In a limit a vanishing fraction of vertices can support a positive
fraction of all edges. We distinguish these two cases explicitly.

For example, for $P_4$ the locally allowed graphs are forests of stars.
A cycle accepts a local map from every path. In a tree every local map
of a tree is injective, and excluding $P_4$ bounds the diameter by two.
Stars of order $j$ have density $1-1/j$ and their centers carry
$(j-1)/j$ incidences per vertex of the graph. Once $j>t+1$ the center
state is constant, but its frequency $1/j$ tends to zero. This is an
optimal limit point, and no positive-order forest attains density one.

#pagebreak()

== Realization, optimization and attainment

#tag[Realization.] Take a rational feasible point with no incidence
mass at any absent state. Clear denominators by an even multiple $M$
of a common denominator. Give state $S$ exactly $M x_S$ vertices.
Each gets $m_A$ half-edges of type $(A,b(S,A))$ whenever $m_A>0$.
Distribute the remaining $M(z_(S,A)-m_A x_S)$ half-edges of this
type arbitrarily among them. This excess occurs only for clipped
entries. Pair opposite types using (5). The self-reversed types have
even totals. This yields a multigraph with the required incidences.

Here and in §16 a simple cover suffices. Choose an odd $q$ greater
than twice the edge count and replace each vertex by a fiber indexed
by $ZZ \/ q ZZ$. Orient every class of parallel nonloop edges alike
and give its edges distinct shifts $a$ modulo $q$. For each edge
join index $i$ to $i+a$ in the opposite fiber, for every $i$. At
each vertex give the loops distinct shifts from $1$ to $(q-1)/2$,
ordering the two incidences of each loop for the same rule. No loop
or repeated edge survives. Every lifted vertex has exactly the old
incidences, including both ends of each incident loop.

The prescribed messages on this simple graph are the actual messages.
Induct on tree order. For a singleton this uses its required presence.
At the next order the assigned incoming messages give the correct
smaller memberships, so the matching test with one incidence excluded
gives the correct outgoing memberships. The full-root tests now prove
local avoidance. The density equals $m$.

#tag[Pruning.] In the closed system, discard every state forced to
have $x_S=0$ and delete _all_ its incidence variables. Repeat until
stable. Each test is a rational linear optimization. No genuine graph
is lost, and the isolate state survives. Average feasible rational
points positive at each of the remaining states to obtain one point
positive everywhere. By mixing with this point, rational solutions
positive everywhere are dense in the remaining rational polyhedron $P$.

Realization and the bound of §2 give $m<=t-2$ throughout $P$.
Nonnegativity thus bounds every variable. The maximum on this
polytope is rational, computable and equal to $alpha$ by density.
A finite maximizer exists exactly when the optimal face contains a
point satisfying, at each state,
$ x_S>0 quad "or" quad sum_A z_(S,A)=0. $
This finite disjunction of rational systems with strict inequalities
is decidable and admits a rational point whenever feasible. A star
$K_(1,r)$ in $cal(C)$ forces at most $r-1$ incidences at any retained state,
since every message admits a leaf. There is then no clipped excess
and attainment follows.

#tag[Approximation.] Mix a rational optimum with the positive point
at weight $1/k$ on the latter. The realization uses $M=O(k)$ and
$q=O(k)$, giving for every integer $k>=1$ a graph of order $O(k^2)$
and density at least $alpha-O(1/k)$. #h(1fr)#qed

#tag[Reducing the number of states.] The full program suffices for
computability. One can restrict messages to the singleton and just the
child subtrees encountered recursively in the chosen rootings. All
queries to a neighbor then concern a tree on this list. Let $a$ and $b$
be the maximum child counts at full roots and message roots,
respectively. Clipping at $max(a,b+1)$ preserves both tests. A potential message may also be required to contain every
listed rooted subtree of each tree it contains. Restriction of a local
map proves this condition. The realization argument remains valid by
the same induction.

#pagebreak()

= 5. Counting lifts

Take a selection attaining the outer maximum in (1) and a locally
allowed base $H$ with $j=v(H)=O(log^2 n)$ and
$m=e(H)>=(lambda-O(1 \/ log n))j$, using $k=ceil(log n)$ in §4. If
a finite maximizer exists for this selection, take that fixed graph
instead. Put $q=floor(n/j)$, partition $j q$ labels into prescribed
fibers of size $q$, and replace each edge by an arbitrary perfect
matching between its fibers. Pad with isolates.

A forbidden tree embedding in this lift would project to a locally
injective map into $H$, since the matchings give only one neighbor
in each neighboring fiber. The base is simple, so different choices
of matchings give different labelled graphs. By Stirling's estimate,
#eq(6, $ log ((q!)^m) = m q log q+O(n)
  >= lambda n log n-O(n log log n). $)
Indeed $n-j<j q<=n$ and $log q=log n-O(log log n)$. For a fixed
maximizer the error is $O(n)$.

#align(center)[#fig(328,96)[
  #draw(((14,71),(54,19),(94,71)),((0,1),(1,2),(2,0)),accents:(1,))
  #at(11,77,$a$) #at(51,2,$b$) #at(92,77,$c$)
  #at(117,38,$arrow.l.long$)
  #for x in (180,240,300) {
    at(x - 11,12,rect(width: 22pt,height:66pt,radius:8pt,fill:wash))
  }
  #for i in range(3) {
    edge((180,20+25*i),(240,20+25*i))
    edge((240,20+25*i),(300,20+25*i))
  }
  #for i in range(3) {
    dot((180,20+25*i))
    dot((240,20+25*i),color:rust)
    dot((300,20+25*i))
  }
  #at(177,80,$a$) #at(237,80,$b$) #at(297,80,$c$)
]]
#caption(4)[A lift of a triangle with two matchings fixed. Matching
the last fiber back to the first by the identity produces three
triangles. A cyclic shift by one produces a single nine-cycle. The
projection is locally bijective in either case.]

#tag[Erasing short cycles.] Choose the matchings independently and
uniformly. For a cycle of length $3<=i<=t$ there are at most
$j^i q^i$ orders of vertices to consider. A valid choice requires
$i$ distinct matched pairs. Incompatible prescriptions have
probability zero. Otherwise sequential exposure gives probability at
most $(q-i)^(-i)$ for $q>i$. Thus the expected number of cycles of
length at most $t$ is $O_t (j^t)$. At least half the lifts have only
$O_t (j^t)$ such cycles.

Delete one edge from each surviving short cycle. No new cycle can
appear, and forest avoidance persists. Every forbidden cyclic graph
contains one of these cycle lengths, so every output avoids the
whole list. At most $exp(O_t (j^t log n))$ inputs give the same output,
by naming deleted pairs. Even for the growing base this costs $o(n)$
in the logarithm. This proves the labelled lower bound. For
$lambda>1$ divide by $n!$ to count isomorphism classes. Otherwise
use the edgeless graph. Without a forbidden forest start instead
from a fixed clique of arbitrarily large density and erase short
cycles as above. Both normalized logarithms then tend to infinity.
This completes Theorem A apart from sharpness. #h(1fr)#qed

#tag[Girth interpretation.] For a fixed tree selection $cal(C)$, let
$a_g$ be the supremum of $e/v$ for positive-order graphs avoiding
$cal(C)$ in the ordinary sense and of girth greater than $g$. Then
$ a_g=alpha(cal(C)) quad (g>=t). $
Indeed a locally injective map from a tree of order at most $t$ to
such a graph is injective, by the closed-walk argument of §3. This
gives the upper bound. For the reverse inequality take any fixed
locally allowed base, let the fiber size grow and delete
$O_(g,H) (1)$ edges by the same calculation with $g$ in place of
$t$. The density tends to that of the base. The example on page
one explains the necessity of selecting components first.


#pagebreak()

= 6. The threshold at one

#tag[Below one.] If no star forest is forbidden, choose a nonstar
component of every forbidden forest. Stars of all orders are locally
allowed, since a locally injective map of a tree into a tree is
injective. Similarly if there is no forbidden linear forest one can
use paths of every order. Either gives $lambda>=1$.

In the presence of both a forbidden star forest and a forbidden
linear forest, every selection $cal(C)$ bounds the degree and excludes a
path. Thus even for ordinary $cal(C)$-avoidance each connected component
has bounded order, at most $(1+t)^t$ by distance layers. Take a
largest tree avoiding some selection, of order $s$. This is an
effective finite search. No ordinary component for any selection
can have more vertices, by taking a spanning tree.

A cycle admits a locally injective map from every path, by going
around it repeatedly. So all locally allowed graphs are forests,
and the largest tree above is itself locally allowed for the
corresponding selection. Maximizing density over its components gives
#eq(7, $ lambda=1-1/s. $)
This proves the first test of §1. The value in (7) is realized, for
any prescribed $s>=1$, by forbidding $P_4$ and $K_(1,s)$. The locally
allowed graphs are precisely forests of stars of order at most $s$.

#tag[At most one.] If $e(H)>v(H)$, successively deleting vertices
of degree at most one leaves a nonempty graph with minimum degree at
least two and a vertex of degree at least three. Every tripod maps
locally injectively there. Start the arms at distinct neighbors and
continue without immediate reversal. A forbidden forest of tripods therefore
forces $alpha<=1$ for every selection.

Otherwise choose a nontripod component of each forbidden forest.
Subdivide every edge of $K_4$ to length greater than $2t$. Density
still exceeds one, since each subdivision adds one vertex and one edge.
The girth forces a local map of any of our trees to be injective. A
vertex of degree four is impossible, and two cubic vertices would
have images farther apart than the source permits. This proves the
second test.

#tag[Width.] In fact, $lambda<=1$ is equivalent both to bounded
treewidth and to bounded pathwidth. For the upper bound §8 gives a
path decomposition. Alternatively, a subcubic forest minor yields
a subdivision as a subgraph. Connect the at most three attachments
in each branch set by a tree, taking the median of three as branch
vertex, with zero-length routes allowed. A subdivided tripod contains
the original by shortening arms. Thus a forbidden forest of tripods
is excluded as a minor, and the forest theorem of Bienstock, Robertson,
Seymour and Thomas #cite(8) applies.

Conversely the subdivision argument applies to every subcubic graph
and avoids also the cyclic exclusions. Replace each vertex of a large
clique by a subcubic tree with a leaf for each incident edge, then
subdivide. This gives allowed graphs with arbitrarily large clique
minors, hence unbounded treewidth. To see the last step directly,
consider any tree decomposition. The bags meeting each connected
branch set form a subtree of its decomposition tree. These subtrees
intersect pairwise because of the edges between branch sets. Root
the decomposition tree and take the deepest among their nearest
nodes to the root. It lies in every other subtree, on the route
from that subtree's nearest node to an intersection with the chosen
subtree. Its bag therefore meets each disjoint branch set, giving
the requisite width lower bound. #h(1fr)#qed

#pagebreak()

= 7. The polynomial regime

Assume $lambda<1$. By §§2 and 6 there are computable $K,s$ such
that deleting a set $X$ of at most $K$ vertices leaves components
of order at most $s$. We can take $K$ large enough to cover every
small order. For an exact unlabelled count we need an intrinsic
exceptional set.

#tag[Two roles.] Let $E_0$ consist of the vertices of degree at
least $K+s$. Each lies in $X$ since every vertex outside $X$ has
degree at most $K+s-1$. In $G-E_0$ let $E_1$ be the union of all
components of order greater than $s$. Each of them meets
$X without E_0$, and after deleting those vertices each remaining
piece has order at most $s$ and is adjacent to that set. Thus
$ |E_0|<=K, quad |E_1|<=K+s K(K+s). $
Put $E=E_0 union E_1$. Fix the graph on $E$ with the roles distinguished.
A remaining component has one of finitely many types, given by a
connected graph of order at most $s$ colored by neighborhoods in
$E_0$. It has no edge to $E_1$.

#tag[Finite tests.] Take $M>max(t,K+s)$. The component multiplicities
clipped at $M$ determine whether the two role tests recover exactly
$E_0,E_1$ and whether the full graph avoids $cal(B)$. A degree comparison
uses only a fixed threshold. After removal of $E_0$ the remaining
components outside $E_1$ are already small. A forbidden copy meets at
most $t$ such components. We may therefore test the clipped graph
itself. Every accepted vector licenses arbitrary increases in its
coordinates equal to $M$, called free coordinates.

Choose one representative for each graph on $E$ with its two roles.
Its role-preserving automorphism group acts on the component types.
Intrinsic recovery of $E$ makes isomorphism of the full graphs exactly
orbit equivalence on multiplicity vectors. Average the fixed-vector
generating functions over this group. For each group element sum over
the accepted clipped vectors it fixes. A cycle of $q$ types of common
order $j$ has one common multiplicity in an actual fixed vector.
Its factor for a clipped value $r$ is
#eq(8, $ cases(x^(q j r) quad & r<M,
    x^(q j M)/(1-x^(q j)) quad & r=M.) $)
Multiply these factors and $x^abs(E)$ and sum over representatives.
This computes the rational generating function. All poles are roots
of unity, so partial fractions give eventual quasipolynomiality.

#tag[The leading term.] Let $u$ be the maximum number of free
coordinates. It is positive since all edgeless graphs occur. Any
vector attaining $u$ already represents a graph of order greater
than $t$. Adding isolates preserves the roles and cannot introduce
a forbidden copy, since added isolates in a copy can be replaced
by spare original vertices. Thus the isolated type with empty color
must itself be free. A summand with $u$ denominator factors fixes
all free types individually and contains $1/(1-x)$. Only $1$ can
have pole order $u$, and the identity contribution gives a positive
leading coefficient with no cancellation. This proves the common
leading term $c n^(u-1)$ with $c$ positive rational. #h(1fr)#qed

#tag[Example.] Forbidding $P_3$ allows a matching with isolates,
with no exceptional set needed. Its two component types have orders
one and two. Both multiplicities are free in the largest dimension.
Thus
$ sum_(n>=0) U_n x^n=1/((1-x)(1-x^2)), quad
  U_n=floor(n/2)+1. $
The pole at $-1$ accounts for the dependence on parity, which
disappears from the leading term.

#pagebreak()

= 8. The exponential range

Assume $lambda=1$. In particular $cal(B)$ contains a forest of tripods.
By §2 applied to this forest alone, after a bounded deletion we avoid
one of its components, hence the tripod $Y_t$ with three arms of length
$t$. We give a linear-length encoding up to isomorphism. The same
upper bound works whenever $lambda<=1$.

#tag[Windows along a path.] In each component choose a longest path
$v_0,dots,v_j$. Call $i$ interior if $min(i,j-i)>=t$. Let $Q$ be a
component off the path and $v_i w$ an edge into it. Every path in
$Q$ starting at $w$ has fewer than $t$ vertices. At an interior index
a longer path supplies a third arm of $Y_t$. Elsewhere its order is
at most $min(i,j-i)$ by maximality of the chosen path.

If $Q$ attaches to an interior $i$, every other attachment index $l$
satisfies $|l-i|<=2t$. Otherwise take a route through $Q$ from $v_i$
to $v_l$ and, if needed, continue back toward $v_i$ on the original
path. Its first $t$ edges form a third arm disjoint from the first
two outside $v_i$. The same argument works for a chord incident with
an interior vertex. Thus there are only $O_t (j+1)$ possible chords,
including pairs near the two ends.

Encode the path length in unary and the chords by a bit vector.
Provide one slot at each interior index and an extra slot for the
components attached only within the first or last $t$ positions.
Assign each $Q$ to an eligible slot. List the components there with
separators. Record a plane depth-first tree rooted at the chosen $w$
using parentheses. Every nontree edge joins an ancestor and descendant,
since the earlier endpoint examines it before finishing. The depth
is bounded by $t$. Per vertex it costs a bounded number of bits to
list ancestor edges and edges into the slot's window. This proves
$log U_n=O(n)$, including separators, empty slots and reinsertion of
the deleted vertices. A bounded-width path decomposition follows by
sliding the window along the path, retaining both ends' $t$ positions
and all deleted vertices. Pause for each assigned search, adding the
current search stack. Every edge occurs in a bag and each vertex
occupies an interval of bags.

#tag[Two lower bounds.] If no fork forest is forbidden, add optional
pendant edges at sites more than $t$ apart along a long path and at
least two steps from its ends. Every subtree of order at most $t$ is
a fork. The diameter path is unique, so choices differ up to reversal.

If no forbidden forest becomes linear after at most one vertex deletion,
join one extra vertex to any subset of similarly spaced sites. Every
cycle has length greater than $t$, and every forest subgraph becomes
linear after at most one deletion. Naming the extra vertex costs at
most $n$ choices and the path has two orientations. In both constructions
a path of order $floor(n/2)$ and isolate padding give $exp(Omega(n))$
types at every large order. This proves exponential growth whenever
either of the two tests fails.

#align(center)[#fig(390,56)[
  #for offset in (0,210) {
    for i in range(12) {edge((offset+15*i,45),(offset+15*i+15,45))}
    for i in (2,6,10) {
      edge((offset+15*i,45),(offset+15*(if offset==0 {i} else {6}),8),color:rust)
      dot((offset+15*(if offset==0 {i} else {6}),8),color:rust)
    }
    for i in range(13) {dot((offset+15*i,45))}
  }
]]
#caption(5)[Optional edges at widely separated sites. On the left
each edge has a private leaf. On the right the edges share a vertex.
The long gaps are shown schematically.]

#tag[Partition lower bound.] At $lambda=1$ the list cannot contain
both a star forest and a linear forest. Hence either all disjoint
unions of stars or all disjoint unions of paths are allowed. Select
independently one or zero components of each order from two to
$floor(sqrt(n))$, padding by isolates. This gives $log U_n=Omega(sqrt(n))$
in every case.


#pagebreak()

= 9. Long paths under both tests

Suppose $lambda=1$ and both tests of §8 pass. Apply the component
selection of §2 to a forbidden fork forest. If a star forest is
forbidden, apply it also to that forest. We get a named set $E$ of
at most $2t$ vertices and a remainder $H$ avoiding a fixed fork $F$
and, in the second case, a star. Specify the graph on $E$ and color
each vertex of $H$ by its neighborhood in $E$. We count descriptions
satisfying these restrictions and avoiding $cal(B)$ after reassembly.
Every sufficiently large allowed graph occurs and has at most
polynomially many descriptions, by choosing the names. No particular
selection procedure has to be enforced. Degrees below refer to $H$.

#tag[Lemma 2. Long components.] In a connected component take a
longest path $v_0,dots,v_(j-1)$. Every vertex $v_i$ with
$2t<=i<=j-1-2t$ has degree two. If $F$ is a path, such positions
cannot occur. Otherwise a third neighbor off the interval from
$i-t$ to $i+t$ supplies the short arm of a fork, with two arms of
length $t$ on the path. A chord to $v_l$ with $i+2<=l<=i+t$ gives
the short arm through $v_(i+1)$ and the two long arms through
$v_(i-1)$ and $v_l$, continuing from $v_l$ toward larger indices
for $t-1$ more edges. Reflection handles the other direction. Each
construction contains $F$.

If $j>=14t$, removing this middle segment of $j-4t$ vertices leaves
no path of order at least $10t$. Otherwise join the segment to such
a path by a shortest route. It meets the segment at an endpoint
since the interior degrees are two. Traverse the entire segment, the
route and the longer half of the new path. This uses at least
$j-4t+5t>j$ vertices.

The component is therefore a cycle or has a unique maximal chain of
at least $10t$ degree-two vertices. In a connected noncycle the
degree-two vertices induce disjoint paths, and any second long one
would survive removal of the segment. Removing the whole long chain
leaves one or two connected pieces, each of longest path order below
$10t$. The two outside neighbors may coincide. #h(1fr)#qed

#tag[Lemma 3. Attachments.] Reserve the first and last $t$ positions
of each such chain. Among all other positions on these chains and all
positions on these long cycles, only $O_t (1)$ have a nonempty color.

Take a forbidden forest $J$ with $J-x$ linear for a vertex $x$.
For any $u in E$, if $t$ positions bearing $u$ have disjoint windows
of $t$ steps on either side, map $x$ to $u$. Each path component of
$J-x$ contains at most one neighbor of $x$, by acyclicity. Give it a
window, put this neighbor at the center when present, and complete the
path there. This embeds $J$. Selecting a center rules out at most
$4t+1$ candidate positions, so fewer than $t(4t+1)$ positions per
$u$ are available. This proves the bound. #h(1fr)#qed

#tag[Bounded degree.] If $cal(B)$ contains a star forest then $H$ has
bounded degree. A connected graph of bounded degree and bounded
longest path has bounded order. Thus by Lemma 2, if we temporarily
erase nonempty colors at the positions of Lemma 3, there are at
most a fixed number $c$ of possible colored components at each
order. Specify the erased colors on a representative at polynomial
cost. The number of multisets of components of total order $n$ is
bounded above by the coefficient of $x^n$ in
$product_(j>=1) (1-x^j)^(-c)$. At $x=exp(-1/sqrt(n))$ the log of
this product is
$ c sum_(i>=1) 1/(i(exp(i/sqrt(n))-1))
   <= c sqrt(n) sum_(i>=1) i^(-2). $
The coefficient bound costs a further $sqrt(n)$ in the logarithm.
With §8 this gives $log U_n=Theta(sqrt(n))$.

#pagebreak()

= 10. A finite recursion for component types

#tag[Profiles.] For the general case use cumulative counts up to order
$n$. Adding isolates to any graph of order at least $t$ preserves
avoidance and is injective on isomorphism types of a fixed order, by
cancellation. Thus for the full descriptions of §9 these counts differ
from $U_n$ by at most polynomial factors, negligible by §8. Intermediate
counts use finite palettes, with isomorphisms required to respect colors.

The *profile* of a graph is the set of its induced colored subgraphs
on at most $M$ vertices up to isomorphism, including the empty sample.
Here $M$ is a large fixed integer chosen below. The profile of a
disjoint union is determined by the component profiles and their
multiplicities clipped at $M$, because a sample meets at most $M$
components. Compute it by taking all such small unions. One may
also attach a fixed named graph with edges prescribed by colors,
then forget color coordinates. Enumerate the sampled named vertices
and their edges to the rest. This computes the new profile exactly.
Inside the samples we can check _ordinary_ exclusion of every listed
graph of order at most $M$.

#tag[Bounded paths.] Put $b=14t$. The treedepth $td(G)$ is zero for
the empty graph, the maximum over components for a disconnected graph,
and $1+min_v td(G-v)$ for a connected nonempty graph. This recursion
gives monotonicity under taking subgraphs. For longest path order at most
$b$ a depth-first forest gives treedepth at most $b$, since every edge
joins comparable vertices. Delete the search roots recursively.

#claim[
  #tag[Lemma 4.] For $1<=d<=b$ a connected graph of longest path
  order at most $b$ and treedepth at least $d$ has a connected witness
  subgraph of depth at least $d$ on at most $h_d$ vertices, where
  $ h_1=1, quad h_d=h_(d-1)(1+h_(d-1)+b). $
  At depth exactly $d$ there are at most $h_d$ vertices whose removal
  lowers treedepth.
]

#tag[Proof of Lemma 4.] The first level is immediate. Take a witness
$W$ at level $d-1$. For each $v in W$, some component of $G-v$ has
depth at least $d-1$. Take another such witness there and connect it
to $W$ by a path in $G$. The union of $W$, these witnesses and the
paths is connected and has the asserted size bound. Any deletion
leaves one lower-level witness intact, so the union has depth at
least $d$. Every vertex lowering depth when $td(G)=d$ must lie in
every level-$d$ witness. #h(1fr)#qed

#tag[The recursion.] Take $M>max(b+1,h_b,t)$. The profile tests
the path bound and then exact treedepth, by taking the maximum depth
among induced samples. Generate connected types with longest path
order at most $b$ by increasing exact depth $d$, starting with
singletons. Mark a root that lowers depth, specify its color, and
take a multiset of smaller-depth connected graphs with one extra
color bit for adjacency to the root. Each child component must
contain a set bit for connectivity. The number of extra bits along
a recursion is bounded by $b$. Attach the root and test the resulting
profile. The rooted graph recovers its multiset exactly. By Lemma 4
forgetting the root costs a bounded factor.

For clarity, one finite step enumerates each possible root color
and every vector of child profile multiplicities clipped at $M$.
Reject a vector if a required profile is empty or lacks a neighbor
of the root. All remaining choices with that vector give the same
output profile. Test its path bound and depth, and retain the vector
only at its exact depth. Conversely any connected graph in range has
a root lowering depth. Its deletion gives one of the retained vectors.
This proves both completeness and termination.

#pagebreak()

== Long components and final assembly

For a component with a path of order at least $14t$ use a long cycle
or the unique long chain of Lemma 2. Generate one or two remaining
pieces by the bounded-path procedure, with longest path order below
$10t$. Color their attachment vertices by two names, each used once
and at least one per piece. Both names may occur on the same vertex.
Require each named vertex to have degree different from two after
attachment, tested by its name count and up to two neighbors in a
sample. Require a chain of at least $10t$ vertices. Orienting it
costs at most two choices.

#align(center)[#fig(376,80)[
  #at(0,5,rect(width:68pt,height:65pt,radius:30pt,fill:wash))
  #at(307,5,rect(width:68pt,height:65pt,radius:30pt,fill:wash))
  #for i in range(13) {edge((58+20*i,38),(78+20*i,38))}
  #for i in range(14) {dot((58+20*i,38),color:if i in (4,9){rust}else{sea})}
  #at(15,28,$Q_1$) #at(338,28,$Q_2$)
  #at(53,15,$a$) #at(314,15,$b$)
  #at(114,53,text(size:9.4pt,fill:slate)[chain of degree-two vertices])
]]
#caption(6)[A chain with two distinct remaining pieces. The named
vertices $a,b$ are outside the chain. Red positions have a neighbor
in $E$ and divide the interior into runs of empty color.]

#tag[Long runs.] Record the first and last $t$ colors of the chain
explicitly. In the rest, or on a cycle, specify the bounded number
of nonempty colors from Lemma 3 in order and the lengths of the
intervening runs of empty color, allowing zero lengths. For a marked
cycle start at a mark, giving boundedly many starts and two directions.
An unmarked cycle needs just its length.

For a sample of size at most $M$ from a run, list the consecutive
chosen blocks, with nonempty gaps between them. Record whether each
end is omitted. From run length $2M+1$ onward these patterns stabilize.
There must be a positive gap, possibly an end gap, and the at most
$M+1$ gaps can each take one position if needed. Put all excess into
one positive gap. Enumerate shorter runs exactly. The end flags allow
concatenation, closure into a cycle and attachment to the named pieces.
Thus we can compute every resulting profile and retain precisely
components meeting the path threshold and the chosen exclusions.
Lemma 2 ensures recovery of the entire long chain.

Call a long component exceptional if it has any nonempty color in
the positions controlled by Lemma 3. There are only boundedly many
exceptional components globally. Take their bounded product and
a multiset of all ordinary components, including those of longest
path order below $14t$. Attach $E$ and check $cal(B)$ using profiles.
The procedures of §10 and this final assembly use finite unions,
finite products with sizes added, fixed shifts, fixed finite classes
and one object at each sufficiently large run length. For each
component profile a clipped multiplicity means a multiset of a fixed
cardinality or one of cardinality at least a fixed threshold. Only
positive-order objects enter multisets.

#tag[Counting actual types.] The recursion needs only growth orders
for infinite inputs. It detects emptiness and finite support because
every accepted unbounded size choice in a nonempty construction yields
unbounded orders. Finite classes can be listed without repetitions. At a root or long chain, bounded multiplicity compares the
number of outputs with constructions from the _true_ child types.
We use this comparison to infer the growth of true output counts.
We never turn the possible roots into additional component types at
the next multiset step. Repeating even a bounded overcount once per
component could change the answer.

#pagebreak()

= 11. Counting multisets

Let $A(x)$ count input types of weight at most $x$, with positive
integer weights, and let $B(x)$ count their multisets of total weight
at most $x$. Write $g_(k,p)(x)=x/(ℓ_k (x))^(1/p)$, for integers
$k,p>=1$. A fixed lower bound on cardinality changes none of the
following orders, by inserting a fixed multiset at bounded cost.

#tab[
  #table(columns:(1fr,1fr),align:(left,left),
    [#tag[Input]], [#tag[Unrestricted multiset]],
    [A finite set of $p$ types], [$B(x)=Theta(x^p)$],
    [$A(x)=Theta(x^p)$], [$log B(x)=Theta(x^(p/(p+1)))$],
    [$log A(x)=Theta(x^(p/(p+1)))$], [$log B(x)=Theta(g_(1,p)(x))$],
    [$log A(x)=Theta(g_(k,p)(x))$], [$log B(x)=Theta(g_(k+1,p)(x))$],
  )
]

#tag[Finite and polynomial inputs.] In the first row count nonnegative
integer vectors under a single weighted sum bound. In the second, take
arbitrary subsets of the types of weight at most $y=c x^(1/(p+1))$.
A small constant $c>0$ guarantees $y A(y)<=x$, giving the lower bound.
If $a_j$ counts types of weight $j$, evaluate the multiset generating
function $product_j (1-z^j)^(-a_j)$ at $z=exp(-s)$, with $s>0$. Then
#eq(9, $ log B(x) <= s x + sum_(l>=1) 1/l sum_(j>=1) a_j exp(-s l j). $)
The inner sum equals $integral_0^infinity s l A(y) exp(-s l y) dif y$
and is $O((s l)^(-p))$. Set $s=x^(-1/(p+1))$.

#tag[The two larger inputs.] In the last two rows respectively take
$ y=(log x)^((p+1)/p) quad "or" quad
  y=(log x)(ℓ_(k+1)(x))^(1/p). $
Then $log A(y)=Theta(log x)$. Each input log order divided by its
argument eventually decreases. Multiplying $y$ by a fixed $a>0$
scales the two comparison functions asymptotically by $a^(p/(p+1))$
and $a$, respectively. Thus for fixed $0<c<1<C$ chosen suitably,
$A(c y)<=sqrt(x)$ and $A(C y)>=x^2$ for all large $x$.


Selecting $floor(x/(C y))$ distinct types from the latter gives
$log B(x)=Omega(x log x \/ y)$, using $binom(N,j)>=(N \/ j)^j$.
Conversely specify multiplicities for types up to weight $c y$ in
$O(sqrt(x) log x)$ bits. Order the remaining at most $x/(c y)$
items for an upper bound, recording the count and weights in
$O(log x)$ bits each. For $w>c y$ the decreasing ratio gives
$log A(w)=O(w log x \/ y)$. The total cost is $O(x log x \/ y)$,
as required.

Here $x log x \/ y$ equals $g_(1,p)(x)$ or $g_(k+1,p)(x)$,
respectively. The proof uses cumulative bounds only, so the possible
absence of types at particular weights causes no difficulty. This is
the feature needed for the profile restrictions in §10.

#tag[Combining estimates.] In finite unions take the largest order.
In fixed products of nonempty inputs add polynomial exponents when
all inputs grow at most polynomially. Otherwise take the largest log
order. Use budget $x$ per factor above and split it evenly below.
Multisets of fixed cardinality cost the same up to a constant as
ordered products. The table thus leaves only the stated orders of
Theorem B, finite counts or polynomial counts. The last two are
excluded at the top by the partition lower bound. #h(1fr)#qed


#pagebreak()

= 12. The labelled correction at and below one

Suppose $lambda<=1$. Without a forbidden linear forest every labelled
path is allowed. The upper bound $L_n<=n! U_n$ and §8 now give
$log L_n=n log n+O(n)$. Otherwise $P_t$ is forbidden, since it contains
every linear forest of order at most $t$. We may apply just the
bounded-path recursion of §10 with $b=t$, taking $M$ also larger than
every forbidden order. The full graph is itself a multiset of these
connected types, filtered by the original exclusions.

#tag[Normalized counts.] For a given profile let $a_j$ denote the
number of graphs on $j$ fixed labels divided by $j!$. Marking a root
lowering treedepth changes this by a bounded factor by Lemma 4. Use
the actual unrooted child counts at each step. Finite unions take sums
up to bounded factors. Products on disjoint label sets give ordinary
convolution after normalization, including the shift by one for a
root. For an unordered collection of $k$ nonempty components of one
profile the normalized count at order $n$ is
#eq(10, $ 1/(k!) sum_(j_1+dots+j_k=n, j_i>=1)
       a_(j_1) dots a_(j_k). $)
There are $k!$ orderings of components on distinct sets of labels
even if the abstract graphs are all isomorphic. The multiplicity
rules allow a fixed $k$ or every $k$ above a fixed threshold.

#claim[
  #tag[Inductive estimate.] For a nonempty class keep its finite
  support if finite. Otherwise keep positive integers $(d,r)$ giving
  $ log a_j <= -(j/d) ℓ_r (j)+O(j) $
  at every positive order and the reverse bound, up to $O(j)$, at
  some $j in [n-C log n,n]$ for every large $n$ and fixed $C$.
  Here $log 0=-infinity$. At small arguments truncate each iterated
  logarithm from below at one.
]

In nonempty finite unions and products with at least one infinite
factor choose the largest $r$, breaking ties by the largest $d$.
For fixed $k$ the same rule holds in (10). Indeed allocating orders
costs polynomially many choices, and for positive summands of total
size $n$,
$ sum_(i=1)^k j_i ℓ_r (j_i) >= n ℓ_r (n)-n log k. $
Use $ℓ_r (n)-ℓ_r (j_i)<=log(n \/ j_i)$, by the truncation, and
$sum_i j_i log(n \/ j_i)<=n log k$ by concavity. Fixed finite inputs
and shifts change the comparison by $O(log n)$. For a lower bound
use an order in the prescribed short interval for the selected input
and any fixed feasible sizes for the other factors. Empty inputs,
including the empty collection when permitted, are handled by the
usual sum and product rules.

#tab[
  #table(columns:(1.65fr,1fr),align:left,
    [#tag[Operation on normalized counts]], [#tag[Result]],
    [Union or product with an infinite input], [Largest $r$, then largest $d$],
    [Unrestricted collection from largest size $d$], [$(d,1)$],
    [Unrestricted collection from pair $(d,r)$], [$(d,r+1)$],
  )
]
The table assumes nonempty inputs. For the last two rows a fixed
lower bound on the number of components is allowed.

#pagebreak()

== Collections of unrestricted size

Sum (10) over every $k$ above a fixed threshold. A finite input with
largest positive order $d$ gives $(d,1)$. Indeed $k>=n/d$ and the
factorial denominator costs at least $(n/d)log n-O(n)$. There are at
most $2^n$ ordered lists of sizes, each product of input counts at
most exponential. Use $floor(n/d)$ items of order $d$ for the lower
bound at an order within $d$ of $n$.

#tag[The rule for infinite input is $(d,r) ↦ (d,r+1)$.]
Every summand pays a logarithmic cost, up to $O(n)$, of at least
#eq(11, $ (1/d) sum_i j_i ℓ_r (j_i)+log k!
   >= n/d ℓ_(r+1)(n)-O(n). $)
To see this, set $u=log n$. For every $j>=1$,
$ j ℓ_r (j)+(d u)/3 >= j ℓ_r (u)-O_d (j). $
For $j<u$ use the boundedness above of $log y-d y \/ 3$ for
$y=u/j$, and otherwise use monotonicity. If $k>=sqrt(n)$ then
$log(k!) >=k u \/ 3$ eventually. For smaller $k$ the total added term
is $O_d (sqrt(n) log n)$. This proves (11). The number of size lists
again costs only $O(n)$ in the logarithm.

For the reverse estimate use an available
$j in [log n-C log log n,log n]$ satisfying the input lower bound,
enlarging $C$ to allow rounding. Take $k=floor(n/j)$ components of
that order. Now $log(k!) = O(n)$, $n-k j=O(log n)$ and
$ℓ_r (j)<=ℓ_(r+1)(n)$. One term of (10) suffices. This also proves
the required short-interval property for the new class.

At the top, fill the remaining $O(log n)$ labels by specified
isolates. Once the original order exceeds $t$, avoidance persists
and the normalized log loss is at most $O(log^2 n)$. The final class
has infinite support. Multiplying by $n!$ gives (2). Comparing with
Theorem A and (7) gives $r=1$ exactly when $lambda<1$, and then
$d=s$. This proves Theorem C apart from its examples. #h(1fr)#qed

#tag[Transfer to local counts.] Let $L_n^* (cal(C))$ count locally allowed
graphs on $[n]$. For $lambda<=1$ we also have
#eq(12, $ log L_n=max_(cal(C)) log L_n^* (cal(C)) + O(n). $)
With a forbidden linear forest, each selection contains a path, so
its locally allowed graphs are exactly the ordinary $cal(C)$-free forests.
These avoid $cal(B)$. Conversely, after the deletion in §2, take a
depth-first spanning forest. It has height below $t$. Its roots have
at most $product_i j_i<=2^n$ choices for component orders $j_i$,
and extra ancestor edges need only bounded bits per vertex. Pad by
isolates and undo the deletion at exponential cost. Without a forbidden
linear forest, choose only nonpaths to allow every path, while all
locally allowed graphs for every choice have at most $n$ edges.
This proves (12) in the remaining case.

#claim[
  #tag[Example.] For $P_4$ the locally allowed graphs are star
  forests. Counting labelled stars with a specified center begins
  with an unrestricted collection of singletons followed by a
  one-vertex shift. A star has at most two possible centers, even
  at orders one and two. The normalized connected counts therefore
  have pair $(1,1)$. Taking a collection again gives $(1,2)$ for
  the forest. By (12) the ordinary count also satisfies
  $ log L_n=n log n-n log log n+O(n). $
  Thus extra triangle components allowed by the ordinary condition
  do not change the logarithm to this precision.
]

#pagebreak()

= 13. Realizing every slower order

We give separate families for Theorems B and C. Start with a class
$cal(T)_0$ of trees closed under connected subtrees. Let
$cal(T)_(i+1)$ consist of trees with a vertex whose deletion leaves
every component in $cal(T)_i$. The levels are nested and closed under
connected subtrees. A subtree contains the chosen separator or lies
on one side of it. If the longest path order starts bounded by $b_0$,
its bounds thereafter satisfy $b_(i+1)=2 b_i+1$.

#tag[Finite bases.] Suppose failure at level zero has a bounded
witness subtree. The same holds inductively at every fixed level.
For a failed tree at level $i+1$ first use a path of order
$b_(i+1)+1$ if present. Otherwise take a bounded level-$i$ failure
witness $W$. For each $v in W$, a component after deleting $v$
fails at level $i$. Take a bounded witness there and join it to
$W$ by a path. As in Lemma 4 the union has bounded order and after
any deletion retains an entire level-$i$ failure witness. These
bounds are effective.

To allow exactly forests with components from level $i$, forbid
$P_(b_i+1)$, all cycles of order at most $b_i$ and all failed trees
up to the witness bound. Longer cycles already contain the path.
If $b_i=1$, the path alone forces the edgeless class.

#tag[Unlabelled construction.] Fix $p>=1$. At level zero allow trees
with at most $p$ nonleaves, meaning vertices of degree at least two.
Here $b_0=p+2$. In a failed tree choose a connected set of $p+1$
nonleaves, possible since nonleaves induce a connected tree when
present. Attach one more neighbor at each leaf of this chosen tree.
The additions are distinct by acyclicity and give a witness of order
at most $2(p+1)$.

#align(center)[#fig(357,110)[
  #draw(((61,35),(36,12),(27,35),(32,66),(61,75),(93,35),(118,10),(127,35),(115,61)),
    ((0,1),(0,2),(0,3),(0,4),(0,5),(5,6),(5,7),(5,8)),accents:(0,5))
  #at(47,85,$cal(T)_0$)
  #draw(((252,10),(198,44),(252,44),(313,44),(177,70),(215,70),(232,70),(272,70),(297,70),(326,70),(345,55)),
    ((0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(3,10)),accents:(0,))
  #at(241,85,$cal(T)_1$)
]]
#caption(7)[Trees from the construction with $p=2$. At level zero
the nonleaves form a bounded tree. At level one the displayed
separator can have arbitrarily many rooted pieces. Here two of
those pieces are isomorphic.]

Both rooted and unrooted cumulative counts at level zero are
$Theta(n^p)$. Specify the nonleaf tree and its leaf multiplicities,
treating orders at most two separately. There are at most $2p+2$
inequivalent roots. A path of $p$ nonleaves with at least two
leaves attached at each gives the lower bound up to reflection.
To advance one level, take a multiset of rooted trees of the previous
level and join their roots to a new separator. Deleting that marked
separator recovers the input exactly. Marking or forgetting a vertex
costs at most a factor $n$, negligible in the logarithm from the first
multiset step on. One further multiset forms a forest. Section 11
and isolate padding give the power order of Theorem B at $i=0$
and its iterated-logarithm order with $k=i$ at every $i>=1$.

#tag[Labelled construction.] Begin instead with trees of order at most
$d$. The path bound is $d$ and a failure has a witness on $d+1$
vertices. Marking or forgetting one vertex costs at most a factor
$j$ at order $j$ and preserves the estimates of §12. The same separator
construction advances by one unrestricted collection per step. A
final collection for the forest realizes $(d,r)$ at level $r-1$.
#h(1fr)#qed


#pagebreak()

= 14. Sharpness for double stars

Let $S_(k,l)$ be the tree consisting of an edge with $k$ and $l$
private leaves at its ends, $1<=k<=l$. Throughout this section forbid
just this tree as an ordinary subgraph. Put $alpha=max(k,l/2)$
and let $delta$ be one for $l<2k$ and zero otherwise.

#claim[
  #tag[Proposition 5.] For $l>=2$,
  $ log L_n &= alpha n log n - delta k n log log n+O(n), \
    log U_n &= (alpha-1)n log n - delta k n log log n+O(n). $
  For $k=l=1$ the labelled formula holds and
  $log U_n=Theta(sqrt(n))$. In particular $S_(2,2)$ attains both
  error orders in Theorem A with a positive unlabelled coefficient.
]

#align(center)[#fig(381,95)[
  #draw(((15,20),(15,73),(50,47),(93,47),(128,20),(128,73)),((0,2),(1,2),(2,3),(3,4),(3,5)),accents:(2,3))
  #at(52,78,$S_(2,2)$)
  #for (i,neighbors) in ((0,2),(0,1),(1,2),(0,2),(0,1),(1,2)).enumerate() {
    for h in neighbors {edge((204+32*i,68),(231+53*h,10))}
  }
  #for i in range(6) {dot((204+32*i,68))}
  #for i in range(3) {dot((231+53*i,10),color:rust)}
  #at(229,78,text(size:9.5pt,fill:slate)[two neighbors per vertex])
]]
#caption(8)[A double star and the type of graph used for its lower
bound. Each bottom vertex chooses two neighbors in the top set.
Every edge has an end of degree two, preventing a local map.]

#tag[Local density and lower bounds.] A local map exists exactly
when some edge has degrees at least $k+1,l+1$ in some order. Partition
the vertices by degree into $A$ above $l$, $B'$ in $[k+1,l]$ and
$C'$ at most $k$. Every edge in a locally allowed graph touches
$C'$ or is internal to $B'$, so $e<=k|C'|+(l/2)|B'|<=alpha v$.
The graphs $K_(l+1)$ and $K_(k,r)$ as $r$ grows show that the
supremum equals $alpha$. For $l<2k$ equality would require all
vertices in $C'$, giving density at most $k/2$.

For $l>=2k$ use the lifts of $K_(l+1)$ from §5. For $l<2k$ reserve
$h=floor(n \/ log n)$ labels. Each other vertex independently chooses
$k$ of these as its whole neighborhood. The log count is
$ (n-h)log binom(h,k)=k n log n-k n log log n+O(n). $
Division by $n!$ gives the unlabelled lower bound when $k>=2$.
For $k=l=1$ the tree is $P_4$. Section 12 gives the labelled result.
Connected ordinary avoiders are stars or triangles, by considering a
longest path, so §§8–9 give matching partition bounds.

#tag[Hubs.] It remains to prove the unlabelled upper bound for $l>=2$,
since $L_n<=n! U_n$. Give names to the $h$ vertices of degree greater
than $k+l$. Every neighbor of such a hub has degree at most $k$.
Otherwise choose $k$ leaves at the neighbor and then $l$ fresh leaves
at the hub. The hubs therefore form an independent set.

Off the hubs, scan edges and discard each edge closing a triangle.
The discarded edges have endpoints at distance two in a graph of
maximum degree at most $k+l$. They cost only $exp(O(n))$ possibilities
to restore. Keep all edges to hubs, called contacts. In a connected
component off the hubs write $s,e,c$ for its order, internal size and
number of contacts. Use $A,B',C'$ as above, with degrees now taken
after reduction and including contacts. Only $C'$ has contacts.
Vertices of $A$ touch only $C'$, since any edge to $A$ or $B'$ would
give a double star by triangle-freeness and the absence of contacts
at its two ends.

#pagebreak()

== The deficit in a component

Let $p,q,w,x$ count internal edges of types $A C', B'C', B'B', C'C'$
respectively. We have
$ c+p+q+2x<=k|C'|, quad q+2w<=l|B'|, quad p<=(k+l)|A|. $
Substituting in $e=p+q+w+x$ gives the deficit bound
#eq(13, $ D=alpha s-e-c >= alpha|A|+(alpha-l/2)|B'|
    +(alpha-k)|C'|+x+q/2. $)
At fixed $s,e,c$, specify a plane spanning tree, additional internal
edges as in (3) and contact counts at each vertex. Including the
choices of named hubs gives at most
#eq(14, $ exp(O(s)) s^(e-s+1) max(1,h)^c $)
possibilities. Order components for an upper bound except where
indicated below. Compositions and the $O(s^2)$ admissible pairs
$(e,c)$ per component together cost only $exp(O(n))$.

#tag[Finite optimum.] If $l>=2k$, then $alpha=l/2$. For $e>=s$,
(13)–(14) cost at most $exp(O(s)) n^((alpha-1)s)$, absorbing the
factor $s$ into the exponential. For $e=s-1>=1$ we have $D>=1$.
This follows directly if $A$ is nonempty or $x>0$. Otherwise two
leaves of the tree belong to $C'$ and give $q>=2$. Thus the same
bound holds. For $j$ isolated nonhubs take a multiset of their
$O(n^k)$ possible neighborhoods. In general $O(W)$ types with
$W>=n$ give the following upper bound for multisets of size
$1<=j<=n$, with $c_0 W$ an integer bound for the number of types,
$ binom(c_0 W+j-1,j)
  <= ((e(c_0+1)W)/j)^j <= exp(O(n))(W/n)^j. $
Here $j log(n \/ j)=O(n)$ and $j=0$ contributes one. Use
$W=n^k$ here, with $k<=alpha$. This gives the total bound
$exp(O(n)) n^((alpha-1)(n-h))$ at fixed $h$.

#tag[Unattained optimum.] Now $l<2k$, $k>=2$ and $alpha=k$. Put
$ epsilon=min(1,k/(k+l),(2k-l)/l), quad
  eta=1-epsilon/(2+2 epsilon), quad R=max(h,n^eta). $
By (13), $D>=epsilon e$, charging $p$ to the $A$ term,
$q+w<=(l|B'|+q)/2$ to the $B'$ term and $q/2$, and $x$ to itself.
Also $D>=2$ for $e>=2$. Otherwise integrality forces $A$ empty
and $|B'|<=2$. Any vertex in $B'$ then has at least $k$ neighbors
in $C'$, so $q>=2$ and (13) exceeds one. If $B'$ is empty, $x=e$.

Since $e<=D/epsilon$ we have $(1-eta)(e+D)<=D/2$. Thus for $e>=2$,
$ eta(e+D)>=e+D/2>=e+1, quad n^(e+1)<=R^(k s-c), $
using $e+D=k s-c$. The nonexponential factor in (14) satisfies
$ s^(e-s+1) max(1,h)^c <= n^(e-s+1) R^c
  <= (R^k/n)^s. $
Isolates and one-edge components have
$O(R^k)$ and $O(R^(2k-2))$ types, respectively. Each endpoint of
an internal edge has at most $k-1$ contacts. The previous multiset
bound applies to both, since $R^2>=n$ gives
$R^(2k-2) \/ n<=(R^k \/ n)^2$.

The log count at fixed $h$ is at most $(n-h)(k log R-log n)+O(n)$.
For $h<=n^eta$ this saves a positive multiple of $n log n$ from
$(k-1)n log n$. Otherwise set $y=h log n \/ n$. Subtract the desired
main terms and use $k log h-log n>=(k eta-1)log n$. The excess before the $O(n)$ term satisfies
$ k n log y-h(k log h-log n) <= n[k log y-(k eta-1)y]. $
Since $k eta>1$, the bracket is bounded above for all $y>0$.
Sum over $h$ to finish the proof. #h(1fr)#qed


#pagebreak()

= 15. Iterated logarithms for local avoidance

Fix one nonempty list $cal(C)$ of trees of orders at least two. Here
$lambda=alpha(cal(C))$, and $L_n^*,U_n^*$ count locally allowed graphs,
optionally with finitely many cyclic graphs excluded as ordinary
subgraphs. This is itself an ordinary finite-list problem. For each
tree take all partitions identifying neither adjacent vertices nor
two neighbors of a common vertex. Forbid the simple quotient graph
by every such partition. A local map factors through the quotient by
its fibers and conversely any quotient copy gives a local map.
Nondiscrete quotients contain cycles because a local map into a tree
is injective.

Use the pruned polytope $P$ of §4 with objective $m$. Set $P_(-1)=P$
and let $P_0$ be its face maximizing $m$. Let $I_j$ consist of the
states with $x_S>0$ somewhere on $P_j$. For $i>=1$ put
$ D_i=I_(i-2) without I_(i-1), quad
   a_i=sum_(S in D_i,A) z_(S,A). $
If $D_i$ is empty, stop. Otherwise put
$ gamma_i=min_(P_(i-1)) a_i, quad
   P_i={p in P_(i-1):a_i (p)=gamma_i}. $
There are finitely many steps, say $r$, as the nonempty sets $D_i$
are disjoint. All minima are computable nonnegative rationals. Write
$ℓ_i=ℓ_i (n)$ throughout this section.

#claim[
  #tag[Theorem E.] Under the local exclusions above,
  #eq(15, $ log L_n^*=lambda n ℓ_1 - n sum_(i=1)^r gamma_i ℓ_(i+1)+O(n). $)
  For $lambda>1$ the same formula holds for $log U_n^*$ with leading
  term $(lambda-1)n ℓ_1$. For $lambda<=1$ the unlabelled count is at
  most exponential. All the $gamma_i$ vanish exactly when a finite
  graph satisfying the local conditions attains density $lambda$.
]

Indeed any finite maximizer survives every minimization at zero cost,
since no absent state has incidences. Conversely if all minima vanish,
choose a rational point on $P_r$ positive at every state in $I_r$
by averaging. All other states lie in the $D_i$ and carry no incidences.
Use §4 to realize this point. This attainment statement concerns the
local conditions alone.

#tag[The quantity to control.] Put $delta=lambda-m$ and
$f_i=sum_(S in D_i) x_S$. For fixed $beta,epsilon>0$ we will use,
uniformly on $P$,
#eq(16, $ beta delta ℓ_1 + sum_i a_i min(epsilon ℓ_1,log(1/f_i))
  >= sum_i gamma_i ℓ_(i+1) - O(1). $)
Set $log(1/0)=+infinity$. This estimate balances density loss against
the small number of possible endpoints in a rare state.

#tag[Proof of (16).] Write a feasible point as a convex combination
of vertices, and let $u_j$ be the total weight outside $P_j$. The
finite vertex sets and nested faces give constants $c,C>0$ such that
$ delta>=c u_0, quad f_i<=u_(i-1), quad
   a_i>=gamma_i+c u_i-C u_(i-1). $
Indeed vertices of $P_(i-1)$ outside $P_i$ have a fixed positive
gap above $gamma_i$ whenever such vertices exist. Increase $C$ for
vertices outside $P_(i-1)$.

#pagebreak()

== An upper bound including graph symmetries

For $r=0$ inequality (16) is immediate. Otherwise replace its minimum on the left by the smaller
$b_i=min(epsilon ℓ_1,log(1/u_(i-1)))$. Then $u_(i-1) b_i=O(1)$.
For fixed $A>0$, bounded $B>=0$, $0<=x<=1$ and $1<=t<=ℓ_1$,
$ A x t + B min(epsilon ℓ_1,log(1/x)) >= B log t-O(1). $
When clipped use $epsilon ℓ_1>=log ℓ_1$ eventually. Otherwise
$A x t-B log(x t)$ is uniformly bounded below. Apply this first to
$beta c u_0 ℓ_1+(gamma_1+c u_1)b_1$, then successively to
$c u_(i-1) ℓ_i+(gamma_i+c u_i)b_i$. The resulting terms telescope
to prove (16).

#tag[Edge counts.] Specify every vertex state and all incidence totals
at cost $exp(O(n))$ in possibilities, since there are fixed numbers
of states and messages and $O(n)$ edges. Give vertices in $D_i$ weight
$w_i=min(epsilon ℓ_1,log(1/f_i))$ and others weight zero. The degree
weighted sum of $w(v)$ is $n sum_i a_i w_i$. A set of $b=O(n)$ edges
has log cost at most
#eq(17, $ b ℓ_1-sum_(u v " recorded") (w(u)+w(v))+O(n). $)
Indeed group edges by endpoint weight classes. For $b'$ edges between
weights $w,w'$ there are at most $n^2 exp(-w-w')$ candidate pairs.
Use the binomial bound and $b' log(e n \/ b')=O(n)$, summing over
polynomially many class counts. Taking all edges and $beta=1$ in
(16) proves the labelled upper bound.

#tag[Permutations.] For $lambda>1$ choose $epsilon$ so that
$theta=1-2 epsilon>1/lambda$. Fix a permutation $pi$ of the labels
with $n-s$ cycles including fixed points, and count graphs fixed by
$pi$. Their states are invariant under $pi$. Record one representative
of each edge orbit, except opposite pairs on an even permutation
cycle. Those pairs form a single orbit per such cycle and need just
one bit. With $b$ representatives and $D=m n-b$, the loss in endpoint
weights is at most $2 epsilon D ℓ_1$. By (17) the log count is at most
#eq(18, $ m n ℓ_1-n sum_i a_i w_i-theta D ℓ_1+O(n). $)

Give each vertex in a permutation cycle of length $k$ the value
$p(v)=1-1/k$. Every edge orbit except opposite pairs has length at
least the larger endpoint cycle length. Within one cycle, a smaller
period could only swap the ends of an opposite pair. Across cycles
both endpoints must return. Thus one representative saves at least
the sum of $max(p(u),p(v))$ over its orbit. Opposite pairs are
omitted entirely. Consequently
#eq(19, $ D &>= sum_(u v in E) max(p(u),p(v)) \
 &= integral_0^1 (m n-e(G[{v:p(v)<t}])) dif t
 >= lambda s-delta n. $)
Indeed each edge contributes the length of the set of $t$ for which
at least one endpoint has value at least $t$. For the last inequality
use the density bound on induced subgraphs and compute
$ integral_0^1 abs({v:p(v)<t}) dif t =
    sum_v (1-p(v)) = n-s. $
Every permutation cycle of length $k$ contributes $k$ terms of
$1/k$ to the middle sum.

#pagebreak()

== Orbit loss and a matching lower bound

There are at most $2^n n^s$ such permutations. Insert labels in
increasing order, each as a singleton or immediately after an old
label in a cycle. Exactly $s$ insertions use an old label. Adding
$s ℓ_1+O(n)$ to (18) and using (19) and $theta lambda>1$ gives at most
$ lambda n ℓ_1-(1-theta)delta n ℓ_1-n sum_i a_i w_i+O(n). $
Apply (16) with $beta=1-theta$, sum over the specifications and $s$,
and divide by $n!$ by Burnside's formula. This proves the unlabelled
upper bound. For $lambda<=1$ the spanning tree count in §2 suffices.

#tag[Mixing the faces.] For each $-1<=j<=r$ fix a rational $p_j$
on $P_j$ positive on all states in $I_j$. Give $p_(i-2)$ weight
$1/ceil(ℓ_i)$ for $1<=i<=r$ and give $p_r$ all remaining weight.
For large $n$ this is a convex combination with
#eq(20, $ m=lambda-O(1/ℓ_1), quad a_i=gamma_i+O(1/ℓ_(i+1)),
 quad x_S=Omega(1/ℓ_i) quad (S in D_i). $)
Only mixing points outside $P_i$ can affect the $i$th cost. States
outside the $D_i$ have frequencies bounded below by a fixed positive
constant. If $r=0$ use $p_0$ alone.

Take the largest even multiple $N<=n$ of a common denominator, using
the product of the fixed denominators and the ceilings above. Then
$n-N=(log n)^(O(1))$ at most. On the first $N$ labels prescribe states
and distinguish half-edges as in §4, distributing each excess as evenly
as possible in its state. Equation (20) bounds the degree by $O(ℓ_i)$
in $D_i$ and $O(1)$ elsewhere. Pad with isolates. Pair opposite types
uniformly and independently by group. A group giving $j$ edges permits
$j!$ pairings for distinct types and $(2j)! \/ (2^j j!)$ for a
self-reversed type. There are finitely many groups. Stirling's estimate
and $j log(n \/ j)=O(n)$ give at least $m N log n-O(n)$ in log count.

Fix $g>=2$ at least the orders of the extra cyclic exclusions. The
expected total number of cycles of lengths at most $g$, including
loops and pairs of parallel edges, is at most $(log n)^(O(1))$.
Indeed each nonempty group has size at least $N \/ (log n)^(O(1))$
by the denominator bound. At length $j$ there are at most
$n^j O(log n)^(2j)$ choices of vertices and incident half-edges.
By successive exposure, specified disjoint pairs have probability
at most $((log n)^(O(1))/n)^j$.

For at least half the pairings delete at most $(log n)^(O(1))$
edges to obtain a simple graph of girth greater than $g$. Along each
surviving edge the actual message is contained in the prescribed
message, by induction on rooted order. Distinct assigned neighbors
use distinct incidences and every used incidence was available
before deletion. Thus all full-root exclusions still hold.

Writing $d_v$ for the original number of half-edges at $v$, the
surviving graph has at most $product_v d_v!$ assignments of its
labelled incidences to half-edges. Pairing the leftovers adds at
most $exp((log n)^(O(1)))$ possibilities. The degree bounds give
$ log product_v d_v! <= N sum_i a_i log ℓ_i + O(n)
    = n sum_i gamma_i ℓ_(i+1)+O(n). $
Together with (20) this proves the labelled lower bound in (15).
Divide by $n!$ for the unlabelled bound when $lambda>1$. #h(1fr)#qed

#pagebreak()

== Transfer and delayed corrections

#tag[Which ordinary classes inherit the expansion?] The quotient
construction at the start of §15 gives ordinary lists for every local
problem here. For a general ordinary list with $lambda<=1$, (12)
transfers (15) for the labelled count. Among selections of maximal
density, minimize the vector of penalties lexicographically after
padding with zeros. At the first unequal term the difference exceeds
$O(n)$, so the minimum gives the largest count to this precision.
By Theorem C, if $lambda=1$ and a linear forest is forbidden, the
minimum vector has just one nonzero entry, $gamma_(r-1)=1/d$ in
the notation of (2). In the other cases at or below one it is zero.

#claim[
  #tag[Remaining question.] For arbitrary ordinary lists with
  $lambda>1$, the same lexicographic rule supplies lower bounds for
  both counts by retaining local avoidance and excluding the cyclic
  members. Are these bounds always sharp through $O(n)$? Lemma 1
  spends $O(n log log n)$ bits, already as large as the first possible
  correction. If a star forest is forbidden, Theorem A and attainment
  give the answer with zero penalties.
]


#tag[An arbitrarily late first correction.] Fix $k>=1$. Begin with
$T_0=K_2$ and obtain $T_(j+1)$ from $T_j$ by adjoining enough leaves
at each old vertex to raise its degree to at least $k+1$. For the
local exclusion of $T_j$ alone, $j>=1$, we claim
#eq(21, $ log L_n^*=k n ℓ_1-k n ℓ_(j+1)+O(n). $)
For $k>=2$ subtract $n ℓ_1$ for $log U_n^*$ by Theorem E and uniqueness
of the expansion. Put $R(G)=G[{v:deg_G (v)>k}]$. A local map of
$T_(j+1)$ restricts to one from $T_j$ into $R(G)$, and any such map
extends using spare neighbors independently at each parent. Thus
avoidance means that $R^j (G)$ is edgeless. Each step removes at most
$k$ edges per removed vertex, and $e(G)<k v(G)$ for every nonempty
allowed graph. If the final set is empty use the last nonempty graph,
of maximum degree at most $k$, for strictness.

Use layers $V_0,dots,V_j$ of fixed labels with
$|V_i|=floor(n/ℓ_(j+1-i))$ for $1<=i<=j$ and $V_0$ the rest.
Each vertex of $V_(i-1)$ chooses $k$ neighbors in $V_i$ independently,
with no other edges. Each step removes at least the lowest remaining
layer. Density tends to $k$ and the log count is
$ sum_(i=1)^j |V_(i-1)| log binom(abs(V_i),k)
   = k n ℓ_1-k n ℓ_(j+1)+O(n), $
since $|V_j|ℓ_1=O(n)$ and $|V_(i-1)|ℓ_(j+2-i)=O(n)$ for $i>=2$.

For the upper bound induct from $j=0$, the edgeless case. Fix the
$h$ labels surviving one step. Among the other $s=n-h$ vertices let
$e$ count internal edges and $c$ contacts to survivors. Then
$2e+c<=k s$. By the binomial bound, the log cost outside the survivors
is at most $e log n+c log max(1,h)+O(n)<=k s log max(sqrt(n),h)+O(n)$.
For $h<sqrt(n)$ even after counting the survivors this is at most
$(k/2)n log n+o(n log n)$. Otherwise induction adds at most
$k h(log h-ℓ_j (h))+O(h)$ with $ℓ_j (h)>=ℓ_j/2$ eventually.
The saving from $k n log n$ is therefore at least
$ k[n log(n \/ h)+h ℓ_j \/ 2]-O(n) >= k n ℓ_(j+1)-O(n), $
using boundedness below of $y/2-log y$ at $y=h ℓ_j \/ n$. Choosing
the survivor set costs only $O(n)$ in the logarithm. This proves (21).


For the single *ordinary* exclusion $T_j$, (21) gives the lower bound.
Equality through $O(n)$ follows for $k=1$ by (12), since
$T_j=P_(2j+2)$, and for $j=1$ by §14. At $j=k=2$ simultaneous
extensions at different vertices can demand the same leaf. The
argument leaves this first case open without the quotient exclusions.


#pagebreak()

= 16. Prescribing the rational coefficient

We prove Theorem D. Necessity and the range below one follow from
§§4 and 6. For every rational $lambda>=1$ we construct two finite
lists of trees with local density supremum $lambda$, one attaining
it and one failing to attain it. Theorem A then gives the corresponding
speeds for the same trees forbidden as ordinary subgraphs.

#tag[The two constructions.] In the first we bound all degrees. In
the second we allow vertices of degree above an integer $b$, called
hubs, but force them to be independent and to have disjoint
neighborhoods. This takes just two local exclusions. Forbid paths
of lengths one and two, with leaves attached to raise both end
degrees to $b+1$. A map of the length-two path uses distinct ends,
and a map of either unpadded path between hubs extends by choosing
unused neighbors at each end independently.

If $2 lambda$ is integral, impose the degree bound $2 lambda$ by
a star for attainment, with equality on $K_(2 lambda+1)$. For
nonattainment take $b=2 lambda-1$ and just the two hub exclusions.
Removing the hubs leaves a graph $H$. Each remaining vertex accounts
for its degree in $G$ and one extra unit if adjacent to a hub, so
$2e(G)<=(b+1)v(H)$. With hubs this gives strict inequality against
$(b+1)v(G)$, and without hubs the degree bound $b$ suffices. Many
disjoint copies of $K_b$ with one common new neighbor approach equality.

Now write $2 lambda=b+f$ where $b>=2$ is integral, $0<f<1$ and
$rho=(1-f)/f$. For nonattainment first assume $b>=4$. We handle
smaller values by subdivision at the end. The following data let us
treat the two constructions together.

#tab[
  #table(columns:(.92fr,1.07fr,1.55fr,.86fr),
    [#tag[Goal]], [#tag[$H$]], [#tag[Marked set $A$ in $H$]], [#tag[Degree $u$]],
    [Attainment], [$G$, $Delta(G)<=b+1$], [Vertices of degree $b+1$], [$b+1$],
    [Nonattainment], [$G$ minus hubs], [Vertices adjacent to a hub in $G$], [$b-1$],
  )
]
Let $U$ be the marks of degree $u$ in $H$, called full marks.
All marks are full in the first row. In the second row each mark has
exactly one incident hub edge. Put
$ p=u-2>=1, quad Delta=sum_(v in V(H) without A) (b-deg_H (v)). $
Then $2e(G)<=b v(H)+|U|-Delta$. In the second row a nonfull mark
contributes at most $b$ including the extra unit. Thus it suffices
to enforce
#eq(22, $ rho |U| <= v(H)-|U| + (1+rho)Delta. $)
This gives $2e(G)<=(b+f)v(H)$. In the second row strictness against
$(b+f)v(G)$ follows with or without hubs as above.

For sharpness in either row we seek a fixed graph $H$ with
$A=U!=emptyset$, degree $b$ off $A$, degree $u$ on $A$ and
$v(H)-|U|=rho|U|$. Use $G=H$ in the first row. In the second use many
copies of $H$ and a single hub adjacent precisely to all their marks.
Indeed the identity $1/(1+rho)=f$ gives $|U|=f v(H)$ in the proposed
building block. The count $2e(G)=b v(H)+|U|$ holds with equality for
the first row, and in the second row it holds per copy before counting
the one extra vertex in the denominator. The hub degree exceeds $b$
for all sufficiently large numbers of copies.

#pagebreak()

== Reducing the density constraint to local tests

#tag[Testing the full marks.] To impose a local exclusion on $H[U]$,
discard a test tree of maximum degree above $u$ as impossible.
Otherwise pad each vertex with leaves up to degree $u$. In the second
row also give every original vertex its own new neighbor with $b$
private leaves, forcing a hub neighbor. A local map of the resulting
tree sends the original vertices into $U$. In the second row this
uses hub independence and uniqueness of the hub incidence. Conversely
every local map into $H[U]$ extends. Fill spare neighbor positions at
each original vertex independently, and for each added hub use spare
neighbors there. Different added hubs may have the same image.

#tag[Near the degree cap.] For $rho<=p/b$ set
$ 2 alpha=u-b rho=u+b-b/f>=2. $
If $f=P/Q$ in lowest terms, the denominator of $2 alpha$ is at most
$P<Q$. We construct the attained examples by induction on the
denominator of twice the target, beginning with the integral case.
Use the attained list at $alpha$ on $H[U]$ in both rows. The
full-mark cut in $H$ has at least
$ (u-2 alpha)|U|=b rho |U| $
edges. Every outside vertex has degree at most $b$, which gives (22).
For equality take $b$ copies of a maximizing graph at $alpha$, with
degree bound $ceil(2 alpha)<=u$. Use all copies as full marks. For
each original vertex $v$ introduce $u-deg(v)$ unmarked vertices,
each joined to all $b$ copies of $v$. Their degrees are $b$ and their
number divided by the number of marks is $(u-2 alpha)/b=rho$.

#tag[Farther from the cap.] Let $rho>p/b$. Choose $q>=2$ later.
Require the components of $H[U]$ to be trees of order at most $q$.
Use the full-mark test on all trees of order $q+1$ and maximum degree
at most $u$. A larger component contains such a tree, and a cycle
accepts a local path of arbitrary order. Conversely a local map of a
tree into a forest is injective.

Set $A_0=0$, $A_i=sum_(j=0)^(i-1)(b-1)^j$ and take $R$ least with
$p A_R>=rho$. For each nonempty connected $W subset.eq H[U]$ we
will give a contribution to every edge leaving $W$ in $H$ and require
#eq(23, $ sum_("exits of " W) "contribution" >= rho |W|. $)
The test will depend on a bounded neighborhood of $W$. To express it
using forbidden trees, we also need that violations persist along
locally injective maps.

All walks and distances here are in $H$. Start with an edge from $W$
to a vertex $v$ outside $W$. If $v in A$, stop and give $1/r(v)$
where $r(v)$ is its number of neighbors in $A$. Otherwise continue by
nonbacktracking walks up to length $R$. At a position of depth $i>=1$
with last vertex $v$, stop with zero unless $dist(v,A)=i$. When
equality holds call the position active. Write $k(v)$ for the number
of shortest paths from $v$ to $A$. Count at this position
#eq(24, $ (1+(b-deg_H (v)) A_(R-i))/(k(v)), $)
adding the contributions of all nonreversing continuations if $i<R$.
A later visit to any mark is inactive.

#pagebreak()

== Contributions along shortest paths

Apply (23) to each full component of $H[U]$. Direct exits to $A$
charge each member of $A without U$ at most one in all. Each unmarked
vertex at distance at most $R$ occurs actively at most $k(v)$ times,
by reversing shortest paths. Hence
$ rho |U| <= v(H)-|U| + A_(R-1) Delta. $
Since $p A_(R-1)<rho$, this implies (22).

#tag[The bound on one branch.] The total below an active position
at depth $i$, including itself, is at most $A_(R-i+1) \/ k(v)$.
An active child $w$ has $k(w)>=k(v)$ since every shortest path at
$v$ extends across $w v$. By backward induction, add at most
$(deg_H (v)-1)A_(R-i) \/ k(v)$ to (24). This gives the bound because
$A_(l+1)=1+(b-1)A_l$. The missing-degree term is chosen to account
for exactly the possible extra children.

#tag[Finite witnesses.] Enumerate all trees $J$ of radius at most
$q+2R+2$. In the first row use maximum degree $b+1$ and mark all
vertices of degree $b+1$. In the second use maximum degree $b$ and
mark any subset of vertices of degree at most $b-1$. In both cases
the full marks have degree $u$. Test (23) within this marked tree
for every connected $W$ of full marks with $1<=|W|<=q$. Forbid
each violating tree, in the second row first adjoining a separate
hub with $b$ new leaves at each mark. This is a finite list of trees.

A violation in $H$ produces such a witness. From a vertex of its
$W$ form the tree of nonbacktracking walks to depth $q+2R+2$, each
walk joined to its one-step extensions. Projection to the last vertex
is locally injective. Lift $W$ along its unique paths and in the
second row copy all marks. Every position tested lies within $q+R$
of the root. All walks of length at most $R$ from there lift uniquely,
including steps toward the root. Degrees in this range are correct,
so distances tested up to $R$ and all shortest-path counts agree.
The lifted $W$ violates (23). The added hubs in the second row can
be mapped to the actual neighboring hubs and their leaves fitted
independently.


#tag[Why the tests persist.] Conversely consider a local map of one
of the forbidden witnesses into $G$. Marks map to marks and full marks
to full marks. This follows from the degree cap in the first row. In
the second, the added hub neighbor maps to a hub and its parent must
be a nonhub by independence. At a full mark all incident edges of
$H$ are used bijectively, since the unique hub incidence has already
been used. Consequently $W$ maps injectively to $H[U]$, a forest,
and no extra edge inside its image is possible. Its exits are therefore
in bijection with the exits at its image.

We show that the contribution of each exit cannot increase. In the
second row the entire tree $J$ need not map into $H$, so first
consider how to compare distances. The first step from a full mark
along an exit stays in $H$. Any continuation from a vertex whose
image is active also stays in $H$, since that image is unmarked
and therefore has no hub neighbor. In the first row this is automatic.

From a source position whose image is in $H$, any path to a source
mark maps either to a walk to a mark of $H$, or to a walk leaving
$H$. In the latter case it meets a mark one step before leaving.
Thus distance to the marked set cannot increase. If the image at
depth $i$ is active, the source must be active too. Each of its
shortest paths maps to a shortest path in $H$. Distinct paths stay
distinct by local injectivity at their first divergence. In
particular $k$ cannot decrease at a position that stays active.

#pagebreak()

== Constructing equality

A direct exit to a mark still earns at most its old amount, since
the number of neighboring marks cannot decrease. If the first vertex
was unmarked and becomes marked, its new $r$ is at least the old
$k$, the number of marked neighbors at depth one. The new contribution
is at most $1/k$, already paid at the old first position. Any deeper
position becoming inactive contributes zero.

At a position staying active the old continuations inject into the
new ones. By backward induction the matched continuations earn no
more than before. Each extra continuation contributes at most
$A_(R-i) \/ k(v)$ by the branch bound, paid for by losing one unit
of missing degree in (24). This proves the desired inequality on
every exit. The image thus violates (23), establishing equivalence
with the finite local exclusions. #h(1fr)#qed

#tag[Building equality.] For $rho>p/b$ use many copies of a marked
path $v_1,dots,v_q$. Its vertices need $p$ edges to unmarked vertices
each, with one extra at either end to give degree $u=p+2$. Call the
available places for these edges slots. Write $c_i$ for the sum of
contributions from the slots of $v_i$. We will arrange
#eq(25, $ sum_(i=1)^q c_i=rho q, quad
  abs(sum_(i=1)^j c_i-j rho)<=1/2 quad (1<=j<q). $)
Every connected $W$ of full marks is an interval. By subtracting
prefixes, its shortfall in slot contributions is at most half a unit
per cut of the marked path, since the end discrepancies vanish.
Each cut supplies at least half a unit as a direct exit. This proves
(23). Every unmarked vertex below has degree $b$ and distance at most
$R$ from the marks. As all marks are full, every shortest path from
such a vertex is counted in the sum over full components. Thus the
first identity in (25) gives the required number of unmarked vertices.

#tag[One layer.] If $p/b<rho<=p$ then $R=1$. Choose
$1<=m<=b-1$ with $p/(m+1)<rho<=p/m$. Each slot meets an unmarked
vertex with $r in {m,m+1}$ marked neighbors, giving $1/r$. Set
$ S=m(m+1), quad tau=S rho-p m in (0,p]. $
Choose $q>=2$ with $q tau$ integral and at least $2m$. Let $N_j$
be the nearest integer to $j tau-m$, ties upward, clipped to
$[0,q tau-2m]$ for $0<=j<=q$. Give $N_j-N_(j-1)$ slots of type $m$
to position $j$ and the rest type $m+1$. Each difference lies in
$[0,p]$ by $tau<=p$.

For $1<=j<q$ the prefix discrepancy is
$ (p j+1)/(m+1)+N_j/S-j rho=(N_j+m-j tau)/S. $
Its absolute value is at most $m/S<=1/2$, including when clipped at
either end. Indeed the lower clipping error is at most $m$.
At the upper threshold $j tau-m-(q tau-2m)<=m$ as $j<=q$.
The full discrepancy is $(N_q+2m-q tau)/S=0$, proving
(25). Take a number of path copies divisible by both $m$ and $m+1$.
For every specified slot of type $r$, group the copies in sets of
$r$ and give each group one new common neighbor.

#pagebreak()

== Realizing the path contributions

#tag[Several layers.] If $rho>p$, put $tau=rho-p$ and choose $q>=2$
with $q tau$ integral. The extra slots at the two ends of each marked
path have a single common neighbor, giving $1/2$ each. Put
$ N_j=floor(j tau) quad (0<=j<q), quad N_q=q tau-1. $
At position $j$ distribute $p+N_j-N_(j-1)$ new unmarked vertices
among $p$ nonempty rooted trees, attaching one root to each ordinary
slot. Allow at most $b-1$ children and depth $R$ from the mark.
The increment lies in $[0,p(A_R-1)]$, including the last increment
$ceil(tau)-1$, because $tau<=p(A_R-1)$. Take an initial segment in
breadth-first order of $p$ such full trees starting with all roots.

#tag[Completing the degrees.] In both constructions repeat the whole
graph an even number of times greater than $b$. For each unmarked
vertex complete its degree to $b$ by a regular graph among its replicas.
Use opposite pairs of cyclic shifts and, for odd required degree, an
antipodal matching. These new edges join positions of equal depth.
Hence they preserve all distances and shortest paths to the marks.
In the second construction every new tree vertex has just one shortest
path, and the common neighbor has two and contributes no continuations.
The proper prefix discrepancy is therefore $N_j+1/2-j tau$ for $j>0$,
and the full one is $N_q+1-q tau=0$.

This gives (25) in both cases. It finishes the induction for attainment
and proves nonattainment for all target values at least two.

#tag[Example with a single layer.] Take $b=3$, $u=4$, $rho=3/2$,
so $p=2$ and the target density is $17/10$. Choose $m=1$, $q=2$.
Then $tau=1$, $N_0=N_1=N_2=0$ and every slot has type two. Use two
marked paths and three common neighbors for each pair of corresponding
marks, completing the unmarked degrees by matching replicas. Each mark
receives three half-units, and every four marks account for six
unmarked vertices. This gives total degree $4 × 4+6 × 3=34$ per
ten vertices after completion.


#tag[Example at $lambda=9/8$.] Use the attained construction. Then
$b=2$, $f=1/4$, $rho=3$, $u=3$, $p=1$ and $R=3$. Take $q=2$.
The ordinary slots receive paths of three and two vertices. The
extra slots lead to a single common neighbor. The contributions at
the two marks are $7/2$ and $5/2$, attaining the half-unit bound
in (25). The deficient endpoints are completed by matchings among
replicas. Each copy then accounts for two vertices of degree three
and six of degree two, giving the desired density.

#align(center)[#fig(353,103)[
  #draw(((17,62),(57,62),(97,62),(137,62),(215,62),(255,62),(295,62),(176,15)),
    ((0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(3,7),(4,7)),accents:(3,4))
  #at(131,70,$v_1$) #at(209,70,$v_2$)
  #at(170,23,$1/2$)
  #at(55,40,$3$) #at(252,40,$2$)
]]
#caption(9)[One path before completing degrees. Each long arm gives
its order to its mark. The top vertex splits one unit between the two
marks. The cut between $v_1$ and $v_2$ covers the shortfall at $v_2$.]

#pagebreak()

== Smaller unattained values by subdivision

Let $1<lambda<2$ be rational and set
#eq(26, $ x=1/(lambda-1), quad R=ceil(x)-1, quad
  alpha=(x+1)/(x-R)>2. $)
Then $R>=1$ and $0<x-R<=1$. Start with a list having unattained
supremum $alpha$ from the preceding construction.

Call a vertex of degree at least three a branch vertex. Forbid all
paths of lengths $1,dots,R$ with endpoints padded to degree three.
For each old exclusion subdivide every edge by $R$ new vertices
and pad every _original_ vertex to degree at least three. As before,
we forbid local maps from the resulting finite list of trees.

#align(center)[#fig(372,77)[
  #draw(((29,36),(100,36)),((0,1),),accents:(0,1))
  #at(50,49,$K_2$)
  #at(124,27,$arrow.r.long$)
  #draw(((201,36),(240,36),(279,36),(318,36),(176,10),(176,62),(343,10),(343,62)),
     ((0,1),(1,2),(2,3),(0,4),(0,5),(3,6),(3,7)),accents:(0,3))
  #at(245,48,$R=2$)
]]
#caption(10)[Replacing an edge when the old endpoints have degree
one. Only original vertices receive leaves. The two new internal
vertices impose the required distance between branch vertices.]

#tag[Strict upper bound.] Suppose some nonempty locally allowed graph
has density at least $lambda$. Repeatedly delete vertices of degree
at most one and discard cycle components. The density cannot decrease
and a nonempty graph remains since the starting density exceeded one.
Maximal strings between branch vertices with all internal vertices of
degree two give a multigraph on $V>0$ branch vertices, allowing loops
and parallel edges. Adjacent branch vertices would give a string with
no internal vertices. Every string must have length at least $R+1$
by the padded paths. This applies also to a string returning to
its starting vertex, since a local map may repeat an image.

Let $E_s$ count strings with exactly $R$ interior vertices and $E_l$
all longer strings. Then $E_s<alpha V$. Indeed take the multigraph
on the same $V$ vertices with just the short strings, and make a
finite simple cover as in §4. A local map of any old exclusion to
the cover would project to a map using distinct incident half-edges
at each source vertex. Expand the half-edges along their strings
and fit leaves at the branch vertices. The first neighbors on
distinct incidences are distinct in the original simple graph,
also for the two ends of a loop. This gives a forbidden local map.
The strict inequality follows by nonattainment at $alpha$.

The actual vertex count is at least $V+R E_s+(R+1)E_l$ and edges
minus vertices equal $E_s+E_l-V$. Density at least $1+1/x$ requires
$ (x-R)E_s+(x-R-1)E_l >= (x+1)V, $
contradicting $E_s<alpha V$ and (26).

#tag[Approaching the bound.] Use old locally allowed graphs with
densities tending to $alpha$ from below, starting above two. Delete
vertices of degree at most two until minimum degree is at least three.
Density can only increase and stays below $alpha$. Subdivide each
edge by $R$ vertices. Branch vertices are exactly the old vertices.
A positive-length nonbacktracking walk of length at most $R+1$
between branch vertices must traverse one subdivided edge. Thus the
short padded paths cannot map, and any map of a transformed old tree
would contract to a local map of the old tree. The densities tend to
$(R+1)alpha \/ (1+R alpha)=lambda$. This finishes Theorem D.
#h(1fr)#qed


#pagebreak()

= An application to independent vertex sets

Fix a tree $T$ with an edge, and let $r$ be a nonnegative integer.
Extend any graph $G$ by adding $r$ mutually nonadjacent vertices and
all edges from them to $G$. Denote the result by $J_r (G)$. Counting
such graphs without a copy of $T$ leads directly to forest lists.

#claim[
  #tag[Corollary.] Let $a$ be the size of the smaller side of the bipartition
  of $T$. For $r<a$ form the family
  $ cal(B)_r={T-D : D subset.eq V(T), D " independent", abs(D)<=r}. $
  The labelled count of $T$-free extensions on fixed old and new
  labels equals $L_n$ for $cal(B)_r$, where $n=v(G)$. Their count up to
  isomorphism, even with the added set forgotten, equals $U_n$.
  Thus all conclusions of Theorems A–C apply.
]

In any embedding of $T$ in $J_r (G)$, the vertices sent into the
added set form such a $D$ and the rest give $T-D$ in $G$. Conversely
any copy of $T-D$ extends using distinct added vertices, as no edge
of $T$ is required inside $D$. If $T-D$ had no edge, both $D$ and its complement would
be independent. As $T$ is connected these sets would be its two
bipartition classes, contradicting $|D|<=r<a$. The labelled equality follows by restriction. For the
unlabelled equality, complementing $J_r (G)$ gives the disjoint union
of the complement of $G$ and $K_r$. Cancel one copy of $K_r$ in the
component multiset, with nothing to cancel for $r=0$. #h(1fr)#qed

If $r>=a$, mapping the smaller side to the added set shows that every
extension with $n>=v(T)-a$ contains $T$. When $r<a$ and one allows
the added labels to vary over all $r$-subsets of $[n+r]$, the
labelled count is between $L_n$ and $binom(n+r,r)L_n$. Its logarithm
therefore changes by only $O(log n)$ for fixed $r$.

For example, take $T=P_5$ and $r=1$. Deleting the middle vertex
produces two disjoint edges and deleting a neighbor of the middle
produces $P_3$ with an isolate. These two restrictions force at most
one edge for $n>=4$, and that suffices for every other deletion.
There are exactly $1+binom(n,2)$ labelled bases and two isomorphism
types, illustrating the role of disconnected forests in this reduction.

#divider()
== References

#let entry(n,authors,name,details) = block(above: 7.2pt, below: 7.2pt)[
  #grid(columns: (24pt,1fr), [#cite(n)],
    [#authors #link(sources.at(n - 1),name). #details])
]
#{
  set text(size: 10.25pt)
  set par(leading: .54em, justify: false)
  entry(1,[V. Lozin.],[Graph problems and monotone classes],[Discrete Appl. Math. 383 (2026), 152–164. Theorems 4 and 6, pp. 156–157.])
  entry(2,[J. Balogh, B. Bollobás and D. Weinreich.],[Measures on monotone properties of graphs],[Discrete Appl. Math. 116 (2002), 17–36. Theorems 14–15.])
  entry(3,[J. Balogh, B. Bollobás, M. Saks and V. T. Sós.],[The unlabelled speed of a hereditary graph property],[J. Combin. Theory Ser. B 99 (2009), 9–19. Theorem 1 and §§4.1–4.2 of the linked manuscript.])
  entry(4,[O. Bernardi, M. Noy and D. Welsh.],[Growth constants of minor-closed classes of graphs],[J. Combin. Theory Ser. B 100 (2010), 468–484. Theorem 3.1 and remark, pp. 472–473.])
  entry(5,[S. Braunfeld.],[Monadic stability and growth rates of $omega$-categorical structures],[arXiv:1910.04380v3 (2021), Theorems 4.2 and 5.4.])
  entry(6,[C. Bordenave and P. Caputo.],[Large deviations of empirical neighborhood distribution in sparse random graphs],[arXiv:1308.5725v2 (2016), equations (3)–(4), Lemma 4.9 and Corollary 4.10.])
  entry(7,[V. Chvátal and L. Lovász.],[Every directed graph has a semi-kernel],[Hypergraph Seminar, Lecture Notes in Math. 411 (1974), 175.])
  entry(8,[D. Bienstock, N. Robertson, P. Seymour and R. Thomas.],[Quickly excluding a forest],[J. Combin. Theory Ser. B 52 (1991), 274–283.])
}
