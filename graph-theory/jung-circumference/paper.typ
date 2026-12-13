// Local, self-contained draft. The rendering uses bundled fonts.
#let ink = rgb("#1C2B3E")
#let teal = rgb("#1E527A")
#let slate = rgb("#4E6177")
#let dim = rgb("#A9C3D8")
#let pale = rgb("#F1F6FA")
#let rust = rgb("#A64220")
#let title = "A local proof of Jung’s circumference bound"
#set document(title: title, author: "Codex",
  date: datetime(year: 2026, month: 12, day: 13),
  description: "Longest cycles, prescribed ends and the local question of Ma, Ning and Zhao.")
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
#set text(font: "Libertinus Serif", size: 12pt, lang: "en", fill: ink)
#set par(leading: .7em, justify: true, spacing: 1.18em, first-line-indent: 0pt)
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
#let number(n, body) = block(width: 100%, above: 1.02em, below: 1.02em)[
  #grid(columns: (21pt, 1fr, 21pt), align: (left+horizon,center+horizon,right+horizon),
    [], [#math.equation(block: true, body.body)], [#label[(#n)]])
]
#let refnum(n) = text(fill: teal)[\[#n\]]
#let cells = (x, y) => if y == 0 { pale } else { white }
#set table(inset: (x: 8pt, y: 4pt), stroke: (x: none, y: .4pt + dim), fill: cells)

// Schematic figures. Coordinates are millimetres from the block origin.
#let pt(x,y) = (x*1mm,y*1mm)
#let segment(p,q,c: teal,w: 1.45pt) = place(top+left,
  line(start: pt(..p), end: pt(..q), stroke: w+c))
#let dot(x,y,c: ink,r: 2.4pt) = place(top+left, dx: x*1mm-r, dy: y*1mm-r,
  circle(radius: r, fill: c))
#let caption(x,y,t,c: ink,z: 11.2pt) = place(top+left, dx: x*1mm,
  dy: y*1mm, text(fill: c, size: z, t))
#let zone(x,y,w,h) = place(top+left, dx: x*1mm, dy: y*1mm,
  ellipse(width: w*1mm,height: h*1mm,fill: pale, stroke: .65pt+dim))
#let fig(n,body) = block(width: 100%, above: .4em, below: .9em)[
  #set text(fill: slate, size: 10.5pt)
  #set par(leading: .53em)
  #text(fill: teal, weight: "bold")[Figure #n.] #body
]
#meta(color: teal)[EXTREMAL GRAPH THEORY]
#v(5pt)
#text(size: 23pt, weight: "bold", title)
#v(3pt)
#text(size: 14pt, fill: slate)[Paths outside a cycle and the local question of Ma, Ning and Zhao]
#v(3pt)
#rule()
#v(2pt)
#mark[Abstract.] We prove a lower bound for the length of a cycle in
terms of the degrees and attachments of a single exterior component.
We require no lower bound on degree beyond local connectivity and
no upper bound on the order of the graph. The key step converts
degrees lost at cut vertices into longer routes to a block. We count
these routes at several thresholds with the same choices of ends.

#claim[
  #mark[Theorem 1.] Let $G$ be a finite simple undirected graph, $C$ a
  cycle of length $c$, and $H$ a component of $G-V(C)$. Suppose an
  integer $k>=2$ has the following properties.

  1. Every path between two distinct vertices of $C$ with interior
     in $H$ has length at most that of each of the two arcs of $C$
     joining them.
  2. From every vertex of $H$ there are $k$ paths to distinct
     vertices of $C$ meeting pairwise only at their start.
  3. Some path in $H$ has at least $k-1$ vertices.

  With $delta=min_(v in H) d_G (v)$, we have
  #number(1, $c>=k(delta-k+2).$)
]

Lengths count edges. Paths and cycles are simple and need not be
induced. A single vertex is a path. One can stop the paths in
assumption 2 at first contact with $C$. In particular $delta>=k$.

#mark[Context.] This answers Problem 1 of Ma, Ning and Zhao
#refnum(1), §7.3. Their Theorem 2.3 assumes $delta>=6k$.
The ambient 2-connectivity in the question is unnecessary.
For globally longest cycles in $k$-connected graphs, Jung
#refnum(4) announced a stronger inequality in 2001 as joint work with
Min Aung.
The outline omits some estimates. We make no priority claim for
the global or order-dependent consequences in §7. See also the
earlier proofs of the minimum-degree Bondy result #refnum(5) #refnum(6).

#mark[Proof strategy.] Take a longest path $P$ in $H$, of order $N$. We use fans from
each of its vertices to $C$ with interiors avoiding $P$. The more
endpoints these fans have in total, the longer $C$ must be. Each
missing endpoint leaves a degree requirement inside $H$. A lemma
on paths with prescribed ends turns these requirements into long
routes through a block of $H$. Branches at cut vertices present a
difficulty. They may supply many neighbors in $H$ without supplying
a route through the block. We retain the largest degree requirement
in each branch and use it to lengthen routes #mark[to] the block.

#pagebreak()
= 1. Detours and prescribed ends

For a connected graph $J$, let $d_J^"∗" (u,v)$ be the maximum length
of a path in $J$ joining $u,v$, with $d_J^"∗" (u,u)=0$. This satisfies
the triangle inequality. From a third vertex take a path to its first
meeting with a longest $u,v$ path. Appending each part separately
proves the inequality. This works also when the first path has
length zero.

For nonempty subsets $A,B subset.eq V(J)$ write
$Delta_J (A,B)=max_(u in A,v in B) d_J^"∗" (u,v)$. For any sequence of
nonempty sets we have
#number(2, $Delta_J (A_0,A_s)<=sum_(i=1) ^s Delta_J (A_(i-1),A_i) quad (s>=1).$)
Use any representative at each intermediate set.

Call a vertex of $C$ adjacent to $H$ a #mark[contact], and let $a$
count them. Thus $a>=k$. For distinct contacts $z,z'$, the longest
route from $z$ to $z'$ with nonempty interior in $H$ has length
$2+Delta_H (N_H (z),N_H (z'))$. By assumption 1 and (2), an arc
between these contacts containing $b$ other contacts in its interior
has length at least
#number(3, $2+2b+Delta_H (N_H (z),N_H (z')).$)
In particular $c>=2a$. When summing (3) on consecutive arcs, we
may use different routes in $H$ independently.

#mark[Lemma 2 (marked vertices).] Let $J$ be 2-connected and let
$x,y$ be distinct vertices. Mark $x,y$ and a set $A$ of other
vertices. Give each nonterminal $v$ a nonnegative real label $q_v$.
Suppose at least $q_v$ neighbors of $v$ are marked or are unmarked
vertices $u$ with $q_u>=q_v$. If $d=d_J^"∗" (x,y)$ then
#number(4, $sum_(v in A) q_v<=d|A|.$)
Moreover, if $R$ is any longest $x,y$ path and $W$ a component
of $J-V(R)$ with $b$ neighbors on $R$, including $theta$ of the
terminals, then
#number(5, $sum_(v in A ∩ W) q_v<=(d-b+theta)|A ∩ W|.$)

#mark[Proof.] Induct on $|V(J)|$. Since $J$ is 2-connected, $d>=2$.
Mark all previously unmarked vertices with $q_v>d$. This preserves
the hypotheses. It suffices to prove both bounds for the enlarged
set, since each added label exceeds both coefficients. Here
$b>=2$ by 2-connectivity.

Put $A_0=A ∩ V(R)$ using the enlarged set. Each vertex of $A_0$
with $q_v>d$ has at most $d$ neighbors on $R$. Every neighbor off
$R$ that counts toward this label must be marked. Therefore
#number(6, $sum_(v in A_0) (q_v-d) <=e_J (A_0,A ∖ A_0).$)
This finishes the spanning case, including graphs on three vertices.

#pagebreak()
= 1.1. Compressing the attachments

For a component $W$ as in (5), let $z_1,dots,z_b$ be its neighbors
on $R$ in order. Set
$ S=sum_(i=1) ^(b-1) Delta_W (N_W (z_i),N_W (z_(i+1))). $
Each consecutive gap must accommodate the corresponding detour of
length at least two, and the two end pieces together have length
at least $2-theta$. Thus $d>=2b-theta+S$.

Partition the $b$ neighbors arbitrarily into two nonempty classes.
Make a graph on $W$ and two new adjacent vertices $s,t$. Join
$s$ to the union of the neighborhoods in $W$ of the first class,
and $t$ to that of the second. This graph is 2-connected. Deleting
one new vertex leaves it connected. After deleting any $w in W$,
each component of $W-w$ has a neighbor on $R$, since $J-w$ is
connected.

#block(width:100%,height:31mm)[
  #zone(13,14,49,15)
  #zone(98,14,49,15)
  #segment((6,7),(69,7),c:ink,w:.9pt)
  #segment((106,7),(139,7),c:ink,w:.9pt)
  #for (i,x) in (17,30,45,58).enumerate() {
    let c = if i in (0,2) {teal} else {rust}
    let u = if i in (0,2) {106} else {139}
    let v = x + (37.5-x)*.38
    segment((x,7),(v,18),c:c,w:1pt)
    segment((u,7),(v+85,18),c:c,w:1pt)
    dot(x,7,c:c)
    dot(v,18,c:c,r:1.8pt)
    dot(v+85,18,c:c,r:1.8pt)
    caption(x - 2,1,[$z_#(i+1)$])
  }
  #dot(106,7,c:teal)
  #dot(139,7,c:rust)
  #caption(3,1,[$R$])
  #caption(105,1,[$s$])
  #caption(138,1,[$t$])
  #caption(35.5,22,[$W$])
  #caption(120.5,22,[$W$])
  #caption(76,13,[$arrow.r.long$],c:slate)
]
#fig(1)[The attachments of $W$ in two classes. Each new terminal receives
the union of the neighborhoods of its class. A vertex of $W$ can
lose at most $b-2$ incident edges under this operation.]

Mark $s,t$ and $A ∩ W$, and assign labels
$max(0,q_w-b+2)$ on $W$. Merging the neighbors on $R$ loses at
most $b-2$ counted neighbors at any vertex. The change to the
labels preserves comparisons inside $W$. The new graph has smaller
order since $d+1>2$. Every $s,t$ path has length at most $2+S$
by (2), as its two classes correspond to distinct vertices of $R$.
Induction with terminals $s,t$ gives
$ sum_(v in A ∩ W) q_v<=(S+b)|A ∩ W| <=(d-b+theta)|A ∩ W|. $
This proves (5). Each marked vertex in $W$ can send at most
$b-theta$ edges to $A_0$. Thus the shortfalls in (5) cover the
entire right side of (6), proving (4). #qed

= 2. Fan counts on the path

#mark[The case $k=2$.] Apply the same construction to $H$ and any
partition of the $a$ contacts into two nonempty classes. The
resulting graph is 2-connected. After deletion of $w in H$ every
remaining vertex has a path to $C$ avoiding $w$ by assumption 2.
Mark all of $H$ and give each vertex its degree in the new graph.
These degrees are at least $delta-a+2$, so (4) gives an $s,t$ path of
length at least $delta-a+2$. For any two distinct contacts, adding
(3) for their two arcs shows that a route between them with interior
in $H$ has length at most $2+(c-2a)/2$. This upper bound applies
also to every $s,t$ path. Hence $c>=2 delta$.

#mark[Symmetry.] Replacing $k$ by $min(k,delta-k+2)$ preserves
$k(delta-k+2)$ and can only weaken assumptions 2 and 3. Therefore
we can now suppose
#number(7, $k>=3,quad D:=delta-k+1>=k-1.$)

#pagebreak()
= 2.1. Degrees left after taking a fan

Fix a longest path $P$ of order $N$ in $H$.

For each $v in H$ let $f_v$ be the maximum number of paths from
$v$ to distinct contacts with pairwise intersection just $v$ and
interiors avoiding $P$ and $C$. Different starts need not use
disjoint fans. Set
$ q_v=max(0,delta-f_v). $
By Menger's theorem there is a separator of size $f_v$ from $v$
to $C$ in $G-(V(P) ∖ {v})$, allowed to contain contacts
but avoiding $v$. This version follows by adding a new sink adjacent
to all of $C$ and using the two-vertex theorem. Every neighbor of
$v$ on $C$ is in the separator. Every neighbor $u$ in $H-V(P)$
outside it has $f_u<=f_v$, since all its fan paths must meet
the separator. Consequently we can select $q_v$ different
#mark[counted neighbors] in $H$ for each $v$. Each is either on $P$
or has label at least $q_v$. These choices are fixed below.

#mark[Lemma 3.] The labels satisfy
#number(8, $q_v<=N-1 thin (v in P),quad 2q_v<=N-1 thin (v ∉ P).$)

#mark[Proof.] For $v in P$, if all its neighbors off $P$ lie in the
separator then $q_v<=N-1$. Otherwise let $W$ be a component
of $H-V(P)$ after deleting the separator, adjacent to $v$. For
$v ∉ P$, let $W$ instead be the component containing $v$ after
these same deletions. Every neighbor of $W$ on $C$ is in the
separator. If $W$ has $b$ neighbors on $P$, its minimum internal
degree is at least $delta-f_v-b$.

When $b>=1$, a path from any of these neighbors into $W$ can
continue greedily for a total of at least $delta-f_v-b+1$ edges.
The two end segments of $P$ up to the first and last such neighbors
must each be at least this long, since $P$ is longest. Successive
neighbors are separated by at least two edges on $P$ for the same
reason. Therefore
$ N-1>=2(delta-f_v-b+1)+2(b-1)=2(delta-f_v). $
#block(width:100%,height:39mm)[
  #zone(36,18,88,19)
  #segment((8,9),(152,9),w:1pt,c:ink)
  #for x in (38,64,96,122) {
    let v=x+(80-x)*.43
    segment((x,9),(v,23),w:1.1pt,c:rust)
    dot(x,9)
    dot(v,23,c:rust,r:2.1pt)
  }
  #segment((8,9),(38,9),w:2.3pt)
  #segment((122,9),(152,9),w:2.3pt)
  #dot(8,9)
  #dot(152,9)
  #caption(5,12,[$P$])
  #caption(19,2,[$>=g$],c:teal)
  #caption(133,2,[$>=g$],c:teal)
  #for x in (51,80,109) {caption(x - 4,2,[$>=2$])}
  #caption(77.5,28,[$W$])
]
#fig(2)[The case $b=4$ in Lemma 3. Each end segment in blue has at
least $g=delta-f_v-b+1$ edges. Otherwise replacing it by a path into
$W$ extends $P$. The three middle gaps each have length at least two.]

For $b=0$, take a shortest path from $P$ to $W$ in $H$ and
continue it greedily inside $W$ for at least $delta-f_v$ further
edges. The two distances on $P$ from the starting point to its
ends again give the bound. #qed

#pagebreak()
= 2.2. Choosing the fans together

#mark[Lemma 4.] Choose maximum fans for the vertices of $P$. Write
$S_z$ for the set of starts using contact $z$. Make the choices
maximize $sum_z|S_z|^2$. If at least two contacts are used, then
#number(9, $c>=a+sum_(v in P) f_v.$)

#mark[Proof.] Suppose $z,z'$ are distinct used contacts, $v in S_z$,
$w in S_(z')$ and $v!=w$. Two disjoint paths link the sets
${v,w}$ and ${z,z'}$ in some pairing, with interiors off $P,C$.
Indeed if no such paths exist, apply Menger in the graph induced
by the four terminals and $H-V(P)$. A single vertex $b$ separates
the sets. It must be internal since the two specified fan paths
each avoid the opposite terminals.

Both specified paths meet $b$. Switch the path of the fan from $v$ at
$b$ to the suffix toward $z'$ of the fan path from $w$. The suffix
after $b$ lies in the component of $z'$ after deleting $b$, which
cannot meet the prefix from $v$. Other paths of the fan from $v$ avoid
$b$. Their interiors are reachable from $v$ without $b$, so they
also avoid that suffix. None can already end at $z'$. This is a
valid switch, and the reverse change for the fan from $w$ is available
as an alternative. Switching one incidence from the smaller to
the larger count, breaking ties arbitrarily, strictly increases the
sum of squares. This proves the linkage assertion.

For each used contact let $s_z$ be the number of edges in the span
of its starts on $P$. The greatest distance between a start for $z$
and a start for $z'$ is at least $(s_z+s_(z') )/2$. This follows
by looking at the two opposite choices of extreme starts. Indeed
if the two spans in path coordinates are $[a_1,b_1],[a_2,b_2]$,
then $(b_1-a_2)+(b_2-a_1)=s_z+s_(z')$. If the
distance is positive, the linkage just proved and the intervening
segment of $P$ make a route through $H$ of length at least
$2+(s_z+s_(z') )/2$. At distance zero, connectedness gives length
at least two. For $a'$ used contacts, sum (3) on the cyclic gaps
between them. Since $s_z>=|S_z|-1$ for each used contact,
$ c>=2a'+sum_(z: S_z!=emptyset) s_z+2(a-a') >=2a-a'+sum_(v in P) f_v . $
This proves (9). #qed

When $N=k-1$ or $N<=D$, (8) gives $f_v>=k+D-N>=2$ on $P$.
In particular $a>=k+D-N$ and (9) gives
$ c>=(N+1)(k+D-N)=k(D+1)+(N+1-k)(D-N)>=k(D+1). $
Henceforth assume for contradiction that
#number(10, $N>=k,quad N>D,quad c<k(D+1).$)
Set $Q=sum_(v in P) q_v$. When (9) applies, it gives
$c>=k+delta N-Q$. Our goal is therefore
#number(11, $Q<=delta N-k D.$)
We will handle the exception of fewer than two used contacts at
the end.

#pagebreak()
= 3. Blocks and branches

Use the block-cut tree of $H$, counting each bridge as a block
on two vertices. We recall its elementary properties. Blocks
intersect in at most one vertex. Each component outside a block
attaches to just one vertex of it, since a path between two
different vertices with interior outside would enlarge the block
or contradict its being a bridge. The incidence graph of blocks
and cut vertices is a tree by connectedness and that same property.
In particular a simple path cannot leave a block and return.

The blocks containing edges of $P$ thus form a chain, in path order.
Write $P_B=P ∩ B$ for the segment in a chain block $B$. It is a
longest path in $B$ between its ends, since it can be replaced by
any such path. Consecutive segments share just their joining vertex,
and their edge sets partition $E(P)$. Call the union of the chain
blocks the chain. Each component outside the chain attaches at a
single chain vertex $w$. We call this component a branch at $w$.

#block(width:100%,height:66mm)[
  #let B(x,y,t,c:teal) = place(top+left,dx:(x - 10)*1mm,dy:(y - 5)*1mm,
    box(width:20mm,height:10mm,radius:2pt,stroke:.8pt+c,fill:white,
      align(center+horizon,text(fill:c,size:11pt,t))))
  #segment((20,16),(140,16),w:2pt)
  #for (x,t) in ((20,[$B_1$]),(60,[$B_2$]),(100,[$B_3$]),(140,[$B_4$])) {
    B(x,16,t)
  }
  #for (x,t) in ((40,[$v_1$]),(80,[$v_2$]),(120,[$v_3$])) {
    dot(x,16)
    caption(x - 2,9,t)
  }
  #segment((60,21),(60,55),c:rust)
  #segment((120,16),(98,38),c:rust)
  #segment((120,16),(142,38),c:rust)
  #segment((98,38),(98,60),c:rust)
  #for (x,y,t) in ((60,44,[$J_1$]),(60,60,[$J_2$]),(98,38,[$J_3$]),
                    (98,60,[$J_4$]),(142,38,[$J_5$])) {
    B(x,y,t,c:rust)
  }
  #dot(60,31,c:rust)
  #dot(60,52,c:rust)
  #dot(98,49,c:rust)
  #dot(120,16)
  #caption(54,29,[$w$])
  #caption(7,1,[chain of blocks along $P$],c:teal)
  #caption(5,42,[a branch at $w$],c:rust)
  #caption(112,51,[two branches at $v_3$],c:rust)
]
#fig(3)[The block-cut tree. Boxes stand for blocks, dots for cut
vertices and links for incidence. The branch at $w$ attaches to the chain
at a vertex of one block. A branch at $v_3$ attaches to it at a vertex
of two blocks. In both cases removing the attachment separates
each branch from $P$.]

For every chain vertex $w$ let $h_w$ be the maximum label of any
vertex in a branch at $w$, with value zero when none exists. Then
#number(12, $h_w<=M:=min{D,floor((N-1)/2)}.$)
One bound follows from (8). For the other, every branch vertex has
at least $k-1$ paths from its fan in assumption 2 avoiding $w$.
Before reaching $C$ they stay in that branch and so avoid $P$.
This gives $f_v>=k-1$ at each branch vertex $v$.

The next lemma recovers the height as a path length. Its paths may
overlap. In §5 we use only one of them for an individual approach
to a block, so no simultaneous disjointness at $w$ is needed.

#mark[Lemma 5.] If $h_w>0$, at least $k-1$ distinct contacts can be
reached from $w$ by paths of length at least $h_w+1$ with interiors
in a branch at $w$.

#pagebreak()
= 3.1. The branches and the shares

#mark[Proof.] Fix a branch attaining $h_w$. Root the block tree of
the branch together with $w$ at $w$, using a root node for $w$
even if it lies in only one block. Each block has a parent vertex
toward $w$. Choose a deepest block $J$ containing a vertex of label
$h_w$ other than its parent vertex $b$. Let $U$ consist of all such
vertices in $J-b$. Each member of $U$ has at least $h_w$ neighbors
in $U ∪ {b}$. Indeed a counted neighbor outside this set would
have label at least $h_w$ and lie farther down the tree, since no
branch vertex lies on $P$. Thus $|U|>=h_w$.

Every $y in J-b$ can be reached from $b$ inside $J$ by a path of
length at least $h_w$. This is immediate for $h_w=1$, including
bridges. Otherwise $J$ is 2-connected. Apply Lemma 2 with terminals
$b,y$, marking $U ∖ {y}$ in addition. Give those extra
marks label $h_w$ and all other nonterminals zero. There is at
least one extra mark and its counted neighbors satisfy the lemma.

The component of $H-b$ containing $J-b$ has at least $k-1$ contacts
by assumption 2, discarding the path through $b$ if necessary.
For each such contact choose a neighbor in that component. The
route from $w$ to this neighbor goes through the ancestor blocks
to $b$, through $J$ to the appropriate $y in J-b$, and onward
through descendant blocks if necessary. The tree property keeps
the pieces disjoint except at their joins. Use the long path just
proved inside $J$, then the last edge to the contact. #qed

For each $w$ with $h_w>0$, fix $k-1$ contacts given by Lemma 5.
For $v in P$ split $q_v$ into nonnegative integer shares $q_(v,B)$
among the one or two chain blocks containing $v$. If $q_v<=h_v$,
split arbitrarily. Otherwise all counted neighbors lie in incident
chain blocks, so assign each block the number of these neighbors
in it. Write
$ n_B=|E(P_B)|,quad Q_B=sum_(v in P_B) q_(v,B). $
Thus $sum_B n_B=N-1$ and $sum_B Q_B=Q$.

#mark[Lemma 6.] Suppose $R$ is an integer at least $n_B$ and at
least every $h_w$ for $w in B$. Then $q_u<=R$ for all
$u in B-V(P_B)$, and $q_(v,B) <=R$ for every $v in P_B$.
In fact if $q_v>R$ then $q_(v,B) <=n_B$.

#mark[Proof.] A vertex $u$ of $B$ off $P_B$ with $q_u>R$ would have
all counted neighbors in $B$, and those off $P_B$ would also have
label greater than $R$. In a bridge there is no such $u$.
Otherwise apply Lemma 2 to $B$ with the ends of $P_B$ as terminals,
marking all of $P_B$ and all such $u$. Assign the latter vertices
label $R+1$ and all other nonterminals zero. These labels are
admissible. A large off-segment label counts only neighbors
on the segment or other such labels. In particular all these neighbors
are marked. By (5) in any component of $B-V(P_B)$ with extra marks,
their average is at most $n_B$, a contradiction. Finally for
$q_v>R$ the share is determined by counted neighbors in $B$, all
now necessarily on $P_B$. There are at most $n_B$ of them. #qed

#pagebreak()
= 4. Routes through a block

Fix a chain block $B$ with
$ p:=n_B+1>=max(k,M+1). $
In particular $p>=3$ and $B$ is 2-connected. We will prove
#number(13, $Q_B<=(p-2)(D-1)+2(p-1).$)
By Lemma 6 with $R=p-1$ every share is at most $p-1$.
For $w in B$ and positive integers $j$ put
$ l_w=max(0,h_w-2),quad m_j=|{w in B:l_w>=j}|. $
Define
$ r=max({j>=1:m_j>=j} ∪ {0}),quad W=sum_(w in B) max(0,l_w-r)=sum_(j>r) m_j. $
We have $l_w+3<=p$, since $h_w<=M<=p-1$ and $p>=3$. Thus all
sums over levels are finite. Each level up to $r$ has at least $r$
vertices. At the next, $m_(r+1) <=r$ by maximality. This
choice permits us to lower labels by $r$ while ignoring at most
$r$ unmarked neighbors with $l_w>r$.

#mark[Lemma 7.] Let $d=min_(x!=y in B) d_B^"∗" (x,y)$. Then
#number(14, $Q_B<=(p-2)(d+r)+W+2(p-1).$)

#mark[Proof.] Fix terminals $x,y$ attaining $d$. For $v in B$ write
$b_v=q_(v,B)$ on $P_B$ and $b_v=q_v$ off $P_B$. Whenever
$b_v>l_v+2$, at least $b_v$ neighbors in $B$ either lie on $P_B$
or have $b_u>=b_v$. Indeed $q_v>=b_v>h_v$, so off $P_B$ all
counted neighbors are in $B$, and on $P_B$ the share counts
exactly the selected neighbors in $B$. Each of these neighbors
$u$ off $P_B$ has $b_u=q_u>=q_v$.

Apply Lemma 2 with $P_B$ and the terminals marked. Start with the
new labels $max(2,b_v-r)$ at all nonterminals. Lower to two
those on $P_B$ with $b_v<=l_v+2$ and those off $P_B$ with
$l_v>r$. Labels of two are admissible since $B$ has minimum
degree at least two. A vertex whose label is greater than two has
$b_v>l_v+2$, including off $P_B$ where $b_v>r+2$ and $l_v<=r$.
At most $r$ unmarked neighbors can be excluded by $l_u>r$.
Every other counted neighbor still qualifies. Marked neighbors
count automatically, and at the remaining unmarked neighbors
subtraction of $r$ preserves the needed comparison.

Suppose $i$ of $x,y$ lie on $P_B$. Those terminals account for
at most $i(p-1)$ of $Q_B$. At the $p-i$ other marks the loss per
mark from its share to its new label is at most
$r+max(0,l_v-r)$. The average-label bound (4) therefore gives
$ Q_B<=i(p-1)+(p-i)(d+r)+W . $
If $d+r<=p-1$, take the larger right side with $i=2$. Otherwise
(14) holds already by $Q_B<=p(p-1)$. #qed

#pagebreak()
= 5. Counting the routes leading to the block

Project the vertices of $H$ to $B$. Each vertex in $B$ projects to
itself. Each component of $H-V(B)$ projects to its unique attachment
in $B$. For each contact $z$, list the distinct projections of its
neighbors in $H$. This is its list of #mark[options]. For an option
$w$ give it weight $l_w$ if $z$ is one of the $k-1$ contacts fixed
for $w$ after Lemma 5, and zero otherwise. For each option $w$
use a route from $z$ to $w$ whose interior lies in $H-V(B)$. Its
length is at least one, and for a positive option it can be taken
of length at least $1+l_w+2$ by Lemma 5. Routes
to distinct options at different contacts are disjoint, since
their interiors are in components of $H-V(B)$ with different
projections.

#block(width:100%,height:72mm)[
  #zone(26,32,108,37)
  #segment((5,8),(155,8),w:1pt,c:ink)
  #for (x,t) in ((15,[$z$]),(60,[$z_1$]),(100,[$z_2$]),(145,[$z'$])) {
    caption(x - 2,1,t)
    dot(x,8,c:ink)
  }
  #caption(3,1,[$C$])
  #let through = ((15,8),(23,16),(21,24),(30,28),(35,38),(46,48))
  #let across = ((46,48),(63,55),(78,45),(96,53),(114,48))
  #let away = ((114,48),(125,38),(133,32),(130,23),(139,17),(145,8))
  #for (path,c) in ((through,rust),(away,rust),(across,teal)) {
    for (a,b) in path.slice(0,-1).zip(path.slice(1)) {
      segment(a,b,c:c)
    }
    for v in path.slice(1,-1) { dot(..v,c:c,r:1.9pt) }
  }
  #dot(46,48)
  #dot(114,48)
  #caption(42,49,[$x$])
  #caption(116,49,[$y$])
  #caption(78,35,[$B$])
  #caption(75,60,[$>= d$],c:teal)
  #caption(33,19,[$>= 1 + h_x$],c:rust)
  #caption(107,19,[$>= 1 + h_y$],c:rust)
  #caption(71,11,[$b=2$],c:slate)
]
#fig(4)[Two retained contacts $z,z'$ with two intervening deletions.
Here both chosen options are positive. The routes to $x$ and $y$
lie outside $B$ except for their ends. The blue part is a longest
$x,y$ path in $B$. Each end contributes the first edge and the height
$h=l+2$ for that option. The drawing suppresses other attachments.]

There are $k$ contacts at which one can choose distinct options.
Indeed $|B|>=k$. After deleting any fewer than $k$ vertices a
vertex of $B$ remains, and at least one of its paths in assumption
2 survives. By Menger there are $k$ vertex-disjoint $B,C$ paths.
Trimming to the last visit to $B$ before the first visit to $C$
gives the asserted representatives.

Call a contact a #mark[blocker] if its only option is a vertex $w$
with $l_w>0$ and the weight there is zero. Repeatedly remove a
blocker from the list of contacts whenever the remaining contacts
still allow $k$ distinct representatives. All positive options
survive. At most one blocker remains. Indeed any remaining blocker
with only option $w$ must occur in every selection of $k$ contacts
with distinct representatives. All $k-1$ positive occurrences of
$w$ must also be at selected contacts, since an unselected one
could replace the blocker. These $k-1$ contacts are not blockers
and each must offer an alternative to $w$.

The deletions are only for choosing endpoints of routes. Each
deleted contact still contributes two units of length by (3).
The illustration gives a lower bound of $6+d+h_x+h_y$ for the arc
shown there.

#pagebreak()
= 5.1. One pair for all levels

Read the retained contacts in cyclic order. Call a gap between
successive contacts #mark[strong] when distinct options can be
chosen at its ends. There are at least $k$ strong gaps. A
nonstrong gap has the same single option at both ends. Thus an
arc between successive members of any selection of $k$ contacts
with distinct representatives must contain a strong gap.

For every level $j>=1$ let $F_j$ be the sum over strong gaps of
the maximum number of ends at which weight at least $j$ can be
chosen, subject to choosing distinct options. For each gap a
single pair achieves all these maxima. Choose a pair maximizing
its larger weight and then its smaller. If it misses any level,
some other pair must have both weights at least that level, which
lies above the chosen smaller weight. Keep the larger option
fixed. Any option at that level at the opposite end must then
be the very same vertex, or we could improve the smaller weight.
That vertex has the same positive weight at either end. The other
pair therefore has the same maximum weight and improves the
smaller one, a contradiction.

Using these pairs and joining their routes by paths in $B$, we get
at least $d$ extra edges per strong gap, the weight at each of
its two ends, and two extra edges at each end of positive weight.
Equation (3) adds two for every contact, including those removed.
Thus
#number(15, $c>=2a+k d+2F_1+sum_(j>=1) F_j.$)

#claim[
  #mark[Why the two extra edges matter.] Take $k=a=3$ and three
  successive lists $[w^+,x]$, $[w^+,y]$, $[w]$, with $w^+$ indicating
  an option of weight one at $w$. The last contact is indispensable
  for the transversal. Only the gap between the first two contacts
  permits a positive end. It supplies exactly one, giving $F_1=1$.
  Here the full $3 F_1$ is needed in the next estimate.
]

#mark[Lemma 8.] For $e=a-k>=0$ we have
#number(16, $F_j >= k-(2e)/r quad (1<=j<=r, r>=2), \
  3F_1 >= k-2e quad (r=1), \
  (p-2) F_j >= k m_j quad (j>r).$)

#mark[Proof.] Fix a level $j$ with $m=m_j>=1$. Call an option
high at this level if its weight is at least $j$. There are
$m$ distinct high vertices, each offered high at exactly $k-1$
contacts. Let $A$ count contacts with at least two high options.
Each can use a high option at both adjacent gaps, since it can
avoid any one option at the other end. These contributions are
compatible when both ends have two or more high options. Thus
$F_j>=2A$. When $A>=k-1$, we have $F_j>=k$. This suffices throughout,
since $m_j<j<=p-3$ in the nonempty tail $j>r$. Suppose
$A<k-1$.

#pagebreak()
= 5.2. Counting the ends of gaps

Each high vertex $w$ occurs somewhere as the sole high option.
Choose one maximal consecutive run with sole high option $w$
for each $w$. Such a run is proper since at least $k$ contacts
remain. Each run contributes at its two borders, except possibly
where the neighboring contact is a blocker for $w$. Indeed a
neighbor with no high option can avoid $w$ unless it is that
blocker. If the neighbor has a different sole high option or
several high options, both ends contribute. These are incidences
of ends of gaps, so the two borders of different runs on the
same gap count separately. Let $beta=1$ if there is a remaining
blocker for a high vertex, and $beta=0$ otherwise. Since there
is at most one blocker,
#number(17, $F_j>=2A+2m-2 beta.$)

For $j<=r$ with $r>=2$, we have $m>=r$. Counting incidences
of high options gives $m(k-1)<=(m-1)A+a$. Multiplying (17) by
$m$ and using $m>=2$, we get
$ m F_j>=2m+2(m-1)A>=2(m-1)k-2e>=m k-2e . $
This proves the first line of (16).

We also have
#number(18, $F_j >= cases(k-1-e & "if" beta=0",", k-2 & "if" beta=1".")$)
For $beta=0$, fix any high vertex $w$. Consider the clockwise
gaps from its $k-1$ high occurrences. At most $e$ are nonstrong
since at least $k$ of at most $a$ gaps are strong. Each of these
strong gaps permits a high contribution. If the successor can
avoid $w$, use $w$ at the start. Otherwise its only option is $w$,
itself high there since $beta=0$. Use it at the successor and
a different option at the start. For $beta=1$, take the high
vertex $w$ with the blocker. Every high occurrence of $w$ offers
an alternative, by the representative argument. Its outgoing gap
is therefore strong, and the previous argument works at all these
gaps except possibly the one preceding the blocker. This proves
(18). In particular $3F_j>=k-2e$, using $2(k-1)>=k$ and
$3(k-2)>=k$. This gives the middle line in (16).

Finally, if $j>r$ and $m>=1$, then $m<j$ and some $h_w>=j+2$.
Hence $p>=M+1>=m+4$. For $beta=0$, (17) gives $F_j>=2m$,
which suffices since $2(p-2)>=k$. For $beta=1$,
(17)–(18) give $F_j>=max(2m-2,k-2)>=m$, including $m=1$.
Thus
$ (p-2)F_j>=(m+2)F_j>=m(F_j+2)>=m k. $
This proves (16), with the last line automatic for $m=0$. #qed

By (15) and (16), using the $2e$ from $2a$ to cover any deficit
on the first $r$ levels, we have
$ 2e+2F_1+sum_(1<=j<=r) F_j>=k r, quad (p-2)sum_(j>r) F_j>=k W. $
Consequently
$ (p-2)c>=k((p-2)(2+d+r)+W) >=k(2(p-2)+Q_B-2(p-1)) $
by (14). This also holds at $r=0$. With (10) it proves (13), in
fact strictly.

#pagebreak()
= 6. Adding the blocks

Call a chain block #mark[large] if $n_B>=M$, and #mark[small] otherwise.
Here $M>=1$ by (7) and (10). Every large block satisfies
#number(19, $Q_B<= (D+1)n_B-(D-1).$)
For $n_B>=k-1$ this is (13). For $1<=n_B<=k-2$ use
$Q_B<=n_B (n_B+1)$ from Lemma 6 with $R=n_B$. The difference
between the two upper bounds is
$(n_B-1)(D-1-n_B)>=0$ by (7).

Let $m$ count the large blocks, $s$ the total number of path edges
in small blocks, and $u$ the number of nonempty runs of consecutive
small blocks with a large block on #mark[both] sides. Then
$ s+m M<=N-1,quad u<=max(0,m-1). $

#mark[Lemma 9.] We have
#number(20, $sum_(B " small") Q_B <= (M+1)s+u M.$)

#mark[Proof.] Consider one maximal run of small blocks with $b$ path
edges in all. Each of its $b+1$ path vertices contributes at most
$M$ by Lemma 6, except possibly at a cut vertex between consecutive
blocks of the run. For consecutive blocks with $n,n'$ path edges,
the shared vertex contributes at most $M$ if its label is at most
$M$, and at most $n+n'$ otherwise by Lemma 6. The total excess
over $M$ is therefore at most the sum of $max(0,n+n'-M)$ over
successive pairs. This sum is at most $max(0,b-M)$. Indeed take
the first positive pair, if any. Its term is the sum of its two
lengths minus $M$. Each later term is at most the newly encountered
block length since the preceding length is less than $M$.

In particular, before considering the ends of the path, the sum
on the run is at most
$ M(b+1)+max(0,b-M). $
The result for this run is at most $(M+1)b$ if $b>=M$, and
at most $(M+1)b+M$ otherwise. For $b<M$ we still need the better
bound if the run reaches an end of $P$. Orient $P$ so that it
begins with the run and let $z$ be the last vertex of that run
on $P$. This run cannot contain all of $P$, since $2M<=N-1$. For
every vertex $w$ of its blocks, $h_w<=b$. Indeed if $h_w>0$,
discarding the final contact in Lemma 5 leaves a path in $H$ of
length at least $h_w$ from a branch to $w$. Continue it inside the
run to $z$, then follow the remaining $N-1-b$ edges of $P$. These
pieces are disjoint except at joins. Maximality of $P$ gives
$h_w<=b$.

Apply Lemma 6 with $R=b$ in each block of this run. Each path
vertex now contributes at most $b$ to this run. At a shared vertex
with label above $b$, its two shares together are at most
$n+n'<=b$. The total is at most $b(b+1)<=(M+1)b$, as required.
Summing gives (20). #qed

#pagebreak()
= 6.1. Completing the bound

There are $N-1-s$ path edges in large blocks. Summing (19) over
those blocks and adding (20) gives
$ Q<=(D+1)(N-1-s)-m(D-1)+(M+1)s+u M. $
Put $R=N-D>=1$. Subtract this upper bound from $delta N-k D$
in (11), using $delta=D+k-1$. We obtain
#number(21, $(k-2)R+(m-1)(D-1)+(D-M)s-u M.$)

- If $M<D$ then $D-1>=M$. For $m>=1$ this suffices because
  $u<=m-1$. For $m=0$ we have $u=0$ and
  $(D-M)s>=N-1>=D$.
- If $M=D$ then $R>=D+1$ since $2M<=N-1$. For $m=0$ this
  suffices directly. For $m>=1$ the expression is at least
  $(k-2)R-(m-1)$, positive since $(m-1)D<=R-1$.

This proves (11).

#mark[Finishing the proof.] If at least two contacts occur in the optimized
fans of Lemma 4, then $c>=k+delta N-Q>=k(D+1)$, contradicting
(10).

Otherwise $f_v<=1$ for every $v in P$, so
$q_v>=delta-1=D+k-2>M$. In the first chain block $B$ the first
vertex of $P$ contributes its entire label. Lemma 6 with
$R=max(M,n_B)$ gives $n_B>=D+k-2$, so (19) applies.
At least $n_B$ of its path vertices contribute their full labels
because only its last vertex may belong to another chain block.
Thus $Q_B>=n_B (D+k-2)>=n_B (D+1)$, contradicting (19) since
$D>=2$. This proves Theorem 1. #qed

= 7. Consequences and sharpness

#mark[Global bound.] Let $G$ be $k$-connected, $k>=2$, and $C$
a longest cycle. If $G-V(C)$ contains a path on at least $k-1$
vertices then
$ c>=k(delta(G)-k+2). $
An end of a longest path has at least $k$ neighbors on it. Joining it to
its farthest neighbor gives $c>=k+1$. Now Menger and maximality
give assumptions 2 and 1 for the component of the given path.

Jung #refnum(4), Theorem 4, announces the stronger bound
$ c>=2d(u_1)+sum_(i=2)^(k-1) d(u_i)-k(k-2) $
for some distinct $u_i$ outside $C$. The outline on pp. 59–60
omits some estimates for consecutive contacts. Theorem 1 does
not establish this sum.

For $2<=lambda<=delta(G)$ take $k=t=min{lambda,delta(G)-lambda+2}$.
Connectivity $t$ and exterior path order at least $t-1$ then give
$c>=lambda(delta(G)-lambda+2)$. This yields Nikoghosyan’s
Conjecture 5 #refnum(3), where $overline(p)>=t-2$ counts edges.
For $lambda=1$ and a cycle present, $c>=delta(G)+1$ follows from
the same longest-path argument if $delta(G)>=2$ and is immediate otherwise.

#pagebreak()
= 7.1. The order condition and sharp examples

#mark[Ma–Ning–Zhao Problem 2.] Retain assumptions 1–2 of Theorem 1
and write $n=|V(G)|$. If $(k+1) delta>=n+k(k-1)$ then every
path in $H$ has at most $k-1$ vertices. Indeed if $N>=k$,
Theorem 1 gives
$ |V(H)|<=n-c<=delta-k . $
Consequently every vertex in $H$ has at least
$delta-|V(H)|+1>=k+1$ direct neighbors on $C$. Apply Theorem 1
with $k+1$ in place of $k$ to obtain
$ c>=(k+1)(delta-k+1)>=n-k+1, $
contrary to $N>=k$. This is the argument of Ma–Ning–Zhao,
Proposition 7.3. Their Problem 2 assumes global longestness of
$C$ and the bound on $delta(G)$. The proof in #refnum(6) also
gives a route to that version. For $D subset.eq H$ of order at
least $k$, a set of fewer than $k$ vertices misses a vertex of
$D$ and one of its $k$ paths to $C$. This supplies the separator
bound used for $k>=4$. For $k in {2,3}$ use Proposition 7.3 of
#refnum(1) with Fan’s local result up to $k=4$ #refnum(7).

#mark[Minimum-degree Bondy consequence.] In a $k$-connected graph,
$(k+1) delta(G)>=n+k(k-1)$ forces every path outside any longest
cycle to have at most $k-1$ vertices. Apply the preceding result to
all components. The case $k=1$ with a cycle present follows from
Dirac's Hamiltonicity theorem. Taking
$t=min{k,delta(G)-k+1}$ in place of $k$ preserves the degree
condition since $(t+1)(delta(G)-t+2)$ is unchanged. Thus connectivity
$t$ suffices for the bound $t-1$ on path order, also yielding
Nikoghosyan’s Conjecture 2 #refnum(3).
In his notation $overline(p)<=t-2$, with $-1$ for an empty exterior.
For this symmetric formulation assume $1<=k<=delta(G)$.
Nikoghosyan also allows single vertices and edges as cycles of
length one and two. For a tree on at least two vertices,
$c=2=delta(G)+1$ under this convention. The only such tree
with $delta(G)>=n/2$ is $K_2$, with empty exterior.
Bondy's independent-set degree-sum condition lies beyond this argument.

#mark[Sharp examples.] Following Jung #refnum(4), p. 58, take a clique of size $t>=2$ and join each of
its vertices to all vertices of $t+1$ disjoint cliques of order
$b>=1$. The graph is $t$-connected and has minimum degree
$t+b-1$. A cycle meets at most $t$ of the outer cliques. One can
traverse $t$ whole outer cliques using the central vertices as
connectors. Hence $c=t(b+1)$ and some longest cycle leaves a single
clique of order $b$. With $t=k$ and $b>=k-1$ this attains (1).
With $t=k+1$ and $b=k-2$ for $k>=3$ the exterior has a path on
$k-2$ vertices and $c=k^2-1<k(delta(G)-k+2)=k^2$. Thus the
path threshold cannot be reduced by one.

#block(width:100%,height:45mm)[
  #let main = ((27,3),(40,8),(47,20),(44,32),(34,41),(20,41),(10,32),(7,20),(14,8))
  #let center = (main.at(0),main.at(3),main.at(6))
  #let ext = ((23,23),(31,23))
  #for v in center {
    for u in main + ext {if u != v { segment(v,u,c:dim,w:.55pt) }}
  }
  #for (v,u) in main.zip(main.slice(1)+(main.first(),)) {segment(v,u)}
  #segment(ext.first(),ext.last(),c:rust)
  #for v in main {dot(..v,c:teal,r:2pt)}
  #for v in center {dot(..v,r:3pt)}
  #for v in ext {dot(..v,c:rust)}
  #place(top+left,dx:56mm,dy:5mm, box(width:99mm)[
    #fig(5)[Equality in (1) for $k=3$ and $b=2$. The three dark vertices
    form the central clique, joined to all four outer pairs. The blue cycle
    has length nine and leaves the red edge outside. There is no way to
    visit all four pairs using three central vertices.]
    #v(3pt)
    $ delta=4, quad c=9, quad k(delta-k+2)=9. $
  ])
]

#pagebreak()
= Verification and sources

#mark[Scope.] This is a proposed written proof. It relies on Menger’s
theorem and the elementary properties of blocks. Only the degree
consequence for parameter one uses Dirac’s Hamiltonicity theorem.
The arguments for the main theorem apply to all finite orders.

#mark[Comparison.] The local estimate in Theorem 8.2 of
#refnum(5) covers $k-1<=N<=delta-k+1$ for $k>=3$, with weaker
connectivity assumptions. Here the local fan hypothesis allows the
extension to all $N>=k-1$, without a bound on the order of $G$.

#mark[Formal check.] Lean 4.28.0 checked the weighted contact counting,
replacement labels, chain estimate and arithmetic reductions. Its
statement for §6 assumes numerical and incidence data from a chain.
The proof that a graph supplies these data remains in the text.
In particular the marked-vertex lemma, fan switching and construction
of the routes have no formal verification. The 24 named endpoints and
all 502 project declarations passed the axiom audit. Nanoda 0.4.33
independently checked 3,586 declarations exported for those endpoints.

#mark[Finite controls.] The supporting scripts check 49,436 cyclic
contact lists for connected exteriors of order at most four with two
to four contacts. A separate check covers 33,020 admissible integral
labelings for Lemma 2 in 2-connected graphs through order five. The
contact tests also cover 69,968 generated instances. The written
proof uses none of these computations. Full scope and reproducible
commands are in FORMAL.md.

#mark[Provenance.] Codex developed the argument during an investigation
of intersections of longest paths and cycles. The auxiliary lemmas
in §1 were motivated by Fan’s methods #refnum(2) as reported in
#refnum(1) and by the proof of Theorem 4.1 there. Internal model
checks do not establish external review or priority.

#rule()
#set text(size: 11.2pt)
#set par(leading: .59em, spacing: .98em)

#refnum(1) J. Ma, B. Ning and Z. Zhao.
#link("https://arxiv.org/pdf/2606.03696v1#page=18")[Longest cycles and Dirac-type results in highly connected graphs].
_arXiv:2606.03696v1_, 2 June 2026, pp. 2, 4–7, 18. Also
#link("https://doi.org/10.1093/imrn/rnag249")[_IMRN_, 2026, issue 21, rnag249].
Numbering follows the preprint.

#refnum(2) G. Fan.
#link("https://doi.org/10.1016/0095-8956(90)90024-T")[Long cycles and the codiameter of a graph, I.]
_J. Combin. Theory Ser. B_ 49 (1990), 151–180.

#refnum(3) Zh. G. Nikoghosyan.
#link("https://arxiv.org/pdf/1405.1672v1#page=3")[On some Versions of Conjectures of Bondy and Jung].
_arXiv:1405.1672v1_, 7 May 2014, pp. 3–5.

#refnum(4) H. A. Jung.
#link("https://doi.org/10.1007/3-540-45506-X_5")[Degree Bounds for Long Paths and Cycles in $k$-Connected Graphs].
_Lecture Notes in Computer Science_ 2122 (2001), 56–60.
Theorem 4 and outline, pp. 59–60. See the global formulation in #refnum(1), p. 2.

#refnum(5) L. Mazur.
#link("https://www.proofatlas.ai/papers/bondy-longest-cycle-proof/Bondy_Longest_Cycle_Formalized_Proof_2026-08-16.pdf")[A Formalized Proof of Bondy’s Minimum-Degree Longest-Cycle Conjecture].
Public manuscript dated 16 August 2026. See Theorems 2.1 and 8.2.

#refnum(6) Open Math Agents.
#link("https://github.com/lefttosolve2/open-math-agents/pull/197934")[Minimum-degree Bondy conjecture, PR 197934],
opened 5 December 2026, and
#link("https://github.com/lefttosolve2/open-math-agents/issues/267197")[related priority discussion].
See the #link("https://github.com/lefttosolve2/open-math-agents/blob/4723e9e/proofs/Arxiv.2606.03696.bondy_conjecture.lean#L6399")[formal argument] for $k>=4$. We did not reproduce external formal proofs.

#refnum(7) T. Nagayama.
#link("https://doi.org/10.55937/sut/1078825021")[On a Conjecture of Fan Concerning Average Degrees and Long Cycles].
_SUT J. Math._ 39 (2003), 225–250. See Theorem A on p. 226.
