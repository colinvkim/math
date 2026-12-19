// Self-contained. Uses the fonts bundled with Typst 0.15.2.
#let ink = rgb("#162B3A")
#let key = rgb("#135F68")
#let fire = rgb("#B34629")
#let ash = rgb("#506577")
#let pale = rgb("#F0F6F6")
#let dim = rgb("#869DA9")
#let title = "Beyond two thirds of a path in a highly connected graph"
#set document(title: title, author: "Codex",
  date: datetime(year: 2026, month: 12, day: 18),
  description: "A partial result on the Bondy–Locke conjecture")
#let tag(body,color:ash) = text(font:"DejaVu Sans Mono",size:8.2pt,fill:color,body)
#let hr() = line(length:100%,stroke:.5pt + dim)
#set page(paper:"a4",margin:(x:25mm,y:24mm),
  header:context if counter(page).get().first()>1 [
    #tag[GRAPH THEORY]#h(1fr)#text(size:9.4pt,style:"italic",fill:ash,title)
    #v(-5pt)#hr()
  ],
  footer:[
    #hr()#v(-5pt)
    #tag[CODEX  /  GRAPH THEORY]#h(1fr)#tag[18 DEC 2026]#h(1fr)
    #context tag(color:key)[#counter(page).display() / #counter(page).final().first()]
  ])
#set text(font:"Libertinus Serif",size:12pt,lang:"en",fill:ink)
#set par(leading:.68em,justify:true,spacing:1.03em,first-line-indent:0pt)
#show math.equation.where(block:true): set block(above:.66em,below:.66em)
#show heading.where(level:1): h=>block(above:.83em,below:.7em)[
  #text(fill:key,weight:"bold",size:17pt,h.body)
]
#show link: set text(fill:key)
#let mark(body)=text(fill:key,weight:"bold",body)
#let cap(body)=text(size:10.1pt,fill:ash,body)
#let claim(body)=block(width:100%,fill:pale,inset:(x:11pt,y:9pt),
  stroke:(left:2pt+key),breakable:false,body)
#let qed=box(width:.56em,height:.56em,stroke:.65pt+key)
#let eq(n,body)=block(width:100%,above:.75em,below:.75em)[
  #grid(columns:(20pt,1fr,20pt),align:(left+horizon,center+horizon,right+horizon),
    [],[#math.display(body)],[#cap[(#n)]])
]
#let citeid(n)=text(fill:key)[\[#n\]]
#let shaded=(x,y)=>if y==0 {pale}else{white}
#set table(inset:(x:8pt,y:5pt),stroke:(x:none,y:.4pt+dim),fill:shaded)

#tag(color:key)[EXTREMAL GRAPH THEORY]
#v(4pt)
#text(size:24pt,weight:"bold",title)
#v(2pt)
#text(size:15pt,fill:ash)[A partial result on the Bondy–Locke conjecture]
#v(3pt)#hr()
#v(2pt)

#mark[Abstract.] We show that in every sufficiently highly connected graph
each path has a list of cycles through both its ends in which
every path edge occurs in a fraction greater than $2/3+10^(-30)$
of the list. For $n$-edge paths and connectivity $k$ we also
give the fraction $1-O(sqrt(n)/k)$ by merging disjoint cycles.
Both estimates allow arbitrary nonnegative weights.

= 1. The ratio and the overlap

Graphs are finite, simple and undirected unless stated otherwise.
A $k$-connected graph has at least $k+1$ vertices and stays connected
after deleting fewer than $k$ vertices. Paths and cycles are simple.
Lengths count edges. Write $c(G)$ for the circumference of $G$ and
$p(G)$ for its maximum path length.

In 1980 Bondy and Locke #citeid(1), p. 259, conjectured that the
infimum of $c(G)/p(G)$ over $k$-connected graphs tends to one as
$k$ tends to infinity. Their Theorem 2 on p. 258, proved in detail
by Locke #citeid(2), guarantees that a cycle retains at least
$ (2k-4)/(3k-4) $
of any given path for $k>=3$. Locke's analysis on pp. 207–211
also exhibits a limitation of the uniform traversal counts in that
approach. We pass this limiting fraction of two thirds.

#claim[
  #mark[Theorem 1.] Put $epsilon=10^(-30)$. For every $k>=k_0$
  as in (4), let $G$ be $k$-connected and $P$ any path between
  distinct vertices $a,b$ of $G$. There is a cycle $C$ through
  $a,b$ such that
  #eq(1,$ abs(E(C) inter E(P)) > (2/3 + epsilon) abs(E(P)). $)
]

Taking a longest path gives the same lower bound on $c(G)/p(G)$.
The threshold is very large. We do not obtain a ratio tending
to one uniformly. Theorem 6 gives weighted and simultaneous
versions. A second method in §§22–28 gives a ratio tending to
one for paths of length $o(k^2)$.

The first proof uses the order of overlaps of consecutive ears on a
path, as in #citeid(1) and #citeid(2). A choice of two labels
in that order produces *three* internally disjoint paths. We first
control their loss by a scheduling argument. Only later do we use
high connectivity away from $a,b$. The last step must coordinate
all three orders of contacts. Two orders at a time are insufficient,
as the example in §15 shows.

#pagebreak()
= 2. Choosing two labels

#claim[
  #mark[Lemma 2.] Suppose $r$ labels are available. A finite list
  of events is given, each a subset of the labels and a
  nonnegative weight. Start with two distinct labels, chosen freely.
  An event costs its weight if it contains exactly one current label,
  and zero otherwise. After an event containing both current labels
  they may be replaced by any two distinct members of that event.

  For each $0<nu<1$ there is a schedule of cost at most $nu$ times
  the total weight if $r>=R(nu)$, independently of the length of
  the list.
]

We use the following threshold. Put $b=ceil(2/nu)$ and define
#eq(2,$ alpha_0=1, quad n_i=8 b / alpha_i, quad
   alpha_(i+1)=alpha_i^2 2^(-n_i-4), quad R(nu)=ceil(2/alpha_b), $)
where the recursion uses $0<=i<b$. All $1/alpha_i$ are integers.

#mark[Proof.] Let $D$ be the total weight. Choose $i$ so the
events of size in $[delta r,alpha r)$, for
$delta=alpha_(i+1)$ and $alpha=alpha_i$, have total weight at most
$nu D/2$. The $b$ ranges are disjoint, so this is possible. Allow
their entire weight as a cost. Call events of size at least
$alpha r$ large, and those of size below $delta r$ small.

Add a first and a last event containing every label, both with
weight zero. Use the $n_i$ thresholds $q=2^j floor(delta r)$,
$0<=j<n_i$. All lie between two and $alpha^2 r/2$ by (2) and
$delta r>=2$. For a fixed threshold, from the first event go to
the first subsequent large event meeting the current one in at
least $q$ labels. Repeat to the last event. This itinerary depends
only on the sets and the threshold. On each step hold a uniformly
random pair of distinct labels from the intersection. All visited
events cost zero, and the changes there are legal.

Fix a large event $t$. Consider the thresholds for which $t$ is
strictly inside a step. The distinct starting events of these steps
have pairwise intersections of size less than $alpha^2 r/2$, since
from the earlier start the later one was skipped. If there are $m$
such sets of total size $D'$, sum squared multiplicities of labels
to obtain
$ (D')^2/r <= D'+m(m-1)alpha^2 r/2 <= D'+(D')^2/(2r), $
using $D'>=m alpha r$. Hence $m<=2/alpha$.

For each fixed start, write $a$ for the size of its intersection
with $t$. We have $a<q$ at the thresholds in question, and the
probability of paying at $t$ is at most $2a/q$. The sum over
doubling thresholds above $a$ is at most four. Thus the sum of
payment probabilities at $t$ over all thresholds is at most
$8/alpha$. For a small event the sum is at most four even with
different starts, using $2 floor(delta r)/q$. Average over the thresholds.
The total expected cost is at most $(nu/2+8/(alpha n_i))D<=nu D$.
This proves the lemma. #qed

#pagebreak()
= 3. A path and its vines

We recall the needed decomposition, including its proof. This part
also works in multigraphs. Distinct parallel edges can form a cycle.
Suppose there are $r+1$ distinct internally vertex-disjoint paths
between $a,b$, with $r>=2$, and let $P=v_0 dots v_m$ be any path
between them with $m>=2$.

#mark[Selecting ears.] Cut each of the given paths at all its
visits to $P$. A portion from $v_x$ to $v_y$ with $x+1<y$ is an
ear $[x,y]$. Ignore backward portions. All ear interiors miss $P$
and are pairwise disjoint. At each internal position at most
one ear starts and at most one ends. Every internal position
is strictly covered by at least $r$ ears, since at least $r$
of the given paths avoid it and must jump forward over it.

Keep an inclusion-minimal family still covering each internal
position at least $r$ times. Every ear now has a witness strictly
inside it covered by exactly $r$ ears. Exactly $r$ ears start at
zero. If there were more the shortest one would lack a witness.

#mark[Chaining.] Start a chain called a vine on each initial ear.
When processing position $y$, if a current ear ends there, extend
its vine by the unused ear strictly covering $y$ with the latest
start $x$. Such an ear exists, since the other live vines account
for at most $r-1$ covers. After processing any internal position,
the $r$ live ears cover it. An unused ear therefore cannot have its
witness at or before that position. No ear expires unused and all
vines finish at $m$.

The overlap $[x,y]$ is an #emph[arch]. The next ear in a vine
starts at or after the preceding ear's witness. Indeed the witness of the ear
ending at $y$ is strictly before $y$, and the new ear is unused
there with end past $y$. A witness
of the new ear is at or after its assignment at $y$. Thus starts
increase strictly and consecutive arches in a vine have disjoint
interiors. Two arches cannot cross in the order $x<x'<y<y'$
since the ear starting at $x'$ would have been available at $y$.

#let earfig()=block(width:100%,height:26mm,above:11pt,below:0pt)[
  #let lineat(x,y,u,v,c:key,w:1.4pt)=place(top+left,
    line(start:(x*1mm,y*1mm),end:(u*1mm,v*1mm),stroke:w+c))
  #let label(x,y,b)=place(top+left,dx:x*1mm,dy:y*1mm,text(size:10.2pt,b))
  #lineat(6,12,153,12,c:ash,w:1.1pt)
  #for (x,y,h) in ((6,109,2),(51,153,22)) {
    lineat(x,12,x+9,h)
    lineat(x+9,h,y - 9,h)
    lineat(y - 9,h,y,12)
  }
  #lineat(51,12,109,12,c:fire,w:2.2pt)
  #label(49,6,$x$)#label(108,14,$y$)
  #label(73,7,text(fill:fire)[arch])
]
#earfig()
#cap[*Figure 1.* The upper ear ends at $y$ and the lower one
starts at $x$. The overlap is an interval on $P$. The ears do
not meet each other there.]

#pagebreak()
= 4. Local passages

Every position strictly inside an arch is covered by at least
$r+1$ ears, two from that vine and one from each other vine.
For this last assertion use that each vine starts at zero and
ends at $m$ with successive ears strictly overlapping. No ear can
have its interval contained in an arch, since it would lack a witness. Thus a maximal
arch contains at most one arch of any vine. Otherwise the ear
between consecutive inner arches would lie inside the maximal one.
All internal ear endpoints are endpoints of arches, since the
ends and starts of successive ears in a vine define those arches.

Write $J=[L,R]$ for a maximal arch. Every vine $i$ present at $J$
has exactly one arch $[x_i,y_i]$ there, possibly the outer one
itself. Its input comes by ear to $y_i$ and its output leaves
by ear from $x_i$. Other vines bypass $J$ off the spine $P$.
Between consecutive maximal arches we can follow any selected
vine on its ear, and use $P$ as an additional route with input
at $L$ and output at $R$.

#mark[Using three paths.] Carry the spine and two selected vines.
For an unchanged pair of labels match the inputs to the outputs
in increasing order on $J$, using the corresponding intervals
of $P$, which may be trivial. An absent vine continues unchanged.
For just one present vine $i$ this uses $[L,x_i]$ and $[y_i,R]$.
When both are present, sort the two starts as $s_1<s_2$ and
the two ends as $t_1<t_2$. Each start is strictly before its own
end, so $s_1<t_1$ and $s_2<t_2$. The three passages are
$ [L,s_1], quad "the interval between "t_1" and "s_2, quad [t_2,R]. $
They are vertex-disjoint, even if $t_1=s_2$. The loss is at
most the sum of the two arch weights. When $s_2<t_1$, just the
intervals between the starts and between the ends are lost.

#let passfig()=block(width:100%,height:26mm,above:11pt,below:0pt)[
  #let wire(x,y,u,v,c:key,w:1.5pt)=place(top+left,line(
    start:(x*1mm,y*1mm),end:(u*1mm,v*1mm),stroke:w+c))
  #let label(x,y,b)=place(top+left,dx:x*1mm,dy:y*1mm,text(size:10pt,b))
  #wire(5,12,153,12,c:dim,w:.8pt)
  #for (a,b) in ((5,39),(53,101),(119,153)) {wire(a,12,b,12,w:2.3pt)}
  #for (a,b) in ((39,53),(101,119)) {wire(a,12,b,12,c:fire,w:1.6pt)}
  #for (a,b) in ((39,64),(53,77)) {wire(a,12,b,23)}
  #for (a,b) in ((101,76),(119,90)) {wire(a,12,b,1)}
  #for (a,b,y) in ((4,$L$,6),(37,$s_1$,6),(51,$s_2$,6),(99,$t_1$,14),(117,$t_2$,14),(152,$R$,6)) {label(a,y,b)}
]
#passfig()
#cap[*Figure 2.* A change of pair. The two incoming ears above
the spine only determine $t_1,t_2$. The outgoing ears below
determine $s_1,s_2$. The red portions alone are missed.]

#v(4pt)
If both entering and both departing labels lie in one group of
arches with a common edge, the same three intervals work using
the starts of the departing pair and the ends of the entering
pair. Indeed $s_2<t_1$ still holds.

At any point where successive maximal arches touch, join by the
spine. That vertex is used exactly once, even if the spine makes
a trivial passage in either piece. Every step matches the three
inputs to the three outputs. Private ear interiors and disjoint
spine passages therefore give three internally disjoint paths
from $a$ to $b$, with no separate components.



#pagebreak()
= 5. Almost all edges on three paths

#claim[
  #mark[Theorem 3.] For $0<epsilon<1$ put
  #eq(3,$ B=(ceil(8/epsilon)+1)^2, quad r_0=R(epsilon/(2B)). $)
  In a multigraph let $a,b$ be distinct vertices joined by
  $r_0+1$ distinct internally vertex-disjoint paths. For every
  $a,b$ path $P$ with nonnegative weights on its edges, three
  internally vertex-disjoint $a,b$ paths retain in their union
  at least $(1-epsilon)w(P)$ of its weight.
]

#mark[Proof.] For a single edge include it and two other paths.
Otherwise apply §§3–4 with $r=r_0$. We choose the two vines
and the changes of pair by Lemma 2.

Put $tau=epsilon/8$. For each maximal arch $J$ of positive
weight $w_J$, give each vertex a coordinate in $[0,1]$ by
dividing its distance in weight from the left end by $w_J$.
Temporarily ignore the arches inside $J$ of weight at most
$2 tau w_J$. Group the other labels present there by the two
integers
$ floor("start coordinate"/tau), quad floor("end coordinate"/tau). $
There are at most $B$ groups, including the group containing
the outer arch.

All arches within a group share an edge. Indeed the two endpoint
coordinates vary by less than $tau$ each, and every length
exceeds $2 tau$ in these coordinates. Thus the latest start
strictly precedes the earliest end. A change of pair within one
group is permitted by §4, and loses at most $2 tau w_J$.
The same bound holds for keeping both labels in one group.

List all groups as events in order of the maximal arches.
Give each group at $J$ the weight $w_J$. The groups there
are disjoint, so they may be processed in any order. If the
pair changes, both labels stay within that group and no
further change there is possible. At zero-weight maximal
arches keep the same pair and create no events.

Use Lemma 2 with $nu=epsilon/(2B)$. At every maximal arch
with a payment, charge the entire loss to that payment.
Without a payment either both labels are in one group, or
both are absent or ignored. The loss is at most $4 tau w_J$
by §4. The sum of event weights is at most $B w(P)$, hence
the total loss is at most
$ nu B w(P)+4 tau w(P)=epsilon w(P). $
The three paths supplied by §4 have the desired property. #qed

Theorem 3 needs only local connectivity between the two ends.
The best two of the paths give a cycle retaining a fraction at
least $2(1-epsilon)/3$. To beat two thirds, we next study the
case when they share the weight almost equally.

#pagebreak()
= 6. Two elementary local bounds

We will also need the following small case of the cover of
#citeid(2), in a local form as in the question of #citeid(3), §9.4.

#claim[
  #mark[Lemma 4.] In a multigraph let distinct vertices $p,q$
  admit three distinct internally vertex-disjoint paths. Give
  a path $Q$ nonnegative edge weights of sum $D$.
  + If $Q$ joins $p,q$, a cycle through them retains at least
    $2D/5$ of $Q$.
  + If $Q$ joins $q$ to a third vertex $v$ and avoids $p$,
    a path from $v$ to $p$ through $q$ retains at least
    $D/4$ of $Q$.
]

#mark[Proof.] First take the closed case, immediate for one
edge. Use §3 on $Q$ with $r=2$. At a maximal arch $[L,R]$
write $O$ for the outer vine, $i$ for the other vine and $0$
for the spine. Take unordered pairs $A=O i$, $B=0O$,
$C=0i$. The spine enters at $L$ and leaves at $R$, the
outer vine enters at $R$ and leaves at $L$. If present, the
other vine enters at $y$ and leaves at $x$ with $L<x<y<R$.

Join the two inputs to the two outputs in sorted order.
An absent vine, when selected, continues on its ear and is
left out of the sorting. Use the following ten transitions.
A double arrow means one copy each way. An identity preserves
the indicated pair.

#align(center)[
  #table(columns: (auto,auto,auto,auto,auto),align:center,
    [vine $i$], [changes], [id. $A$], [id. $B$], [id. $C$],
    [present], [$B arrow.l.r A$, $C arrow.l.r A$], [0], [3], [3],
    [absent], [$C arrow.l.r A$], [1], [4], [3])
]

With $i$ present put $I$ equal to the indicator of the edges
of $[x,y]$. The two $B,A$ changes use $[L,y]$ and $[x,R]$.
Each $C,A$ change uses $[x,y]$. The identities give three
copies of the complement, hence the count is
$1+I+2I+3(1-I)=4$. With $i$ absent, the $A$ identity and
three $C$ identities cover the whole arch.

On each side $A$ occurs twice and each spine pair four times.
Join the pieces with the same pairs. Where maximal arches
touch, the spine pairs join at the common vertex. For $A$,
at most one copy on either side uses that vertex, by the table.
Match these two uses to different partners. Thus each traversal
gives two internally disjoint paths, forming a cycle. Between
maximal arches, including at both ends, every spine edge occurs
eight times. This proves the closed bound by averaging.

For the open case append a new edge $v p$ of weight zero.
Eight cycles use this edge. The remaining two contribute at
most $2D$, so one of the eight retains at least
$(4D-2D)/8=D/4$. Delete the new edge in that cycle. #qed

#pagebreak()
= 7. A transverse linkage

For three internally disjoint paths $U,V,W$ from $a$ to $b$,
called arms, give their edges nonnegative weights, all other
edges weight zero. The height of a vertex on an arm is the
total weight on the arm up to that vertex, starting at $a$.

#claim[
  #mark[Theorem 5.] Suppose in a multigraph each arm has
  total weight $d>0$. Suppose also that after deleting $a,b$
  there are $10^8$ vertex-disjoint paths from vertices of $U$
  of height zero to vertices of $V$ of height $d$. Then there
  is a cycle through $a,b$ of weight greater than
  $(2+10^(-20))d$.
]

We first deduce the main theorem. Sections 8–17 prove
Theorem 5. The constants simplify the estimates. No attempt
has been made to optimize them.

#mark[Proof of Theorem 1.] Use (3) with $epsilon=10^(-30)$
and put
#eq(4,$ k_0=max(10^50,1+r_0). $)
Write $n=|E(P)|$. If $n<k$, deleting the internal vertices of
$P$ leaves a 2-connected graph. Find an $a,b$ path in it,
avoiding the edge $a b$ if $n=1$. Together with $P$ it forms
a cycle.

Suppose $n>=k$. There are $k$ internally disjoint $a,b$ paths
by Menger's theorem. For adjacent $a,b$, first delete their
edge. No set of fewer than $k-1$ other vertices separates them
there since, in the original graph, deletion of those vertices
leaves a 2-connected graph in which $a b$ is not a bridge.
Add this edge to the $k-1$ paths supplied by Menger.

Give the edges of $P$ weight $1/n$ and the other edges weight
zero. By Theorem 3 three internally disjoint $a,b$ paths
$U,V,W$ have total weight at least $1-epsilon$. If (1) fails,
any two weigh at most $2/3+epsilon$ because they form a cycle.
Thus each has weight at least $1/3-2 epsilon$.

Set to zero the weights on the first and last $10^8$ edges
of each arm. This costs at most $2 dot 10^8/n<epsilon$ per
arm and each has more than $2 dot 10^8$ edges. Reduce weights
further to give each arm total weight $d=1/3-3 epsilon$.
Set all other weights to zero.

After deletion of $a,b$ the graph is $(k-2)$-connected.
Apply Menger to the first $10^8$ interior vertices of $U$ and
the last $10^8$ interior vertices of $V$. These vertices
are at heights zero and $d$ respectively. Theorem 5 gives a
cycle through $a,b$ retaining more than
$ (2+10^(-20))(1/3-3 epsilon)>2/3+epsilon $
of $P$ in original weights. This is the required contradiction. #qed


#pagebreak()
= 8. Aligning the ends of rungs

#mark[Proof of Theorem 5.] Suppose every cycle through $a,b$
weighs at most $2d+eta$, where $eta=10^(-20)d$. Cut each
of the $10^8$ paths at every visit to the arms. Compress each
piece to a separate edge of weight zero, parallel to an arm
edge if necessary. Call the resulting paths strands. Their
vertices are interior to the arms. They are disjoint. A strand edge joining interior vertices
of distinct arms is called a rung. Each vertex is incident with at most two rungs, counting
multiplicity. Every simple cycle through $a,b$ in this model
lifts to one of at least its weight, since the compressed pieces
have disjoint interiors off the arms. Even if we duplicated an
arm edge, a cycle through $a,b$ cannot use both parallel copies
between two internal vertices.

For any two arms $E,F$, a simple $a,b$ path using just those
arms and strand edges between their vertices has weight at
most $d+eta$. Join it to the third arm. A switch from $E$ to
$F$ by a rung gains the difference of its two heights in that
order. Switching in the other direction negates this gain.
In particular the difference has absolute value at most $eta$.

We will lower edge weights on arms to make many rungs horizontal,
meaning that their ends have equal height. Deleting an interval
of heights means contracting it to a point and translating later
heights to the left. It costs its length, and only reduces
weights. Take every height scale on $[0,infinity)$, extending
past its arm in order to allow the same deletions on two scales.
Order vertices on each arm by traversal even at equal height.

#mark[A chain of rungs.] For two arms $E,F$ take a maximal
chain of their mutual rungs in strictly increasing vertex order
on both arms. If empty there is nothing to do. Let $e_i,f_i$
be the paired heights in this order and put $z_i=e_i-f_i$.

For any odd subsequence the alternating sum of the $z_i$,
starting with a plus sign, has absolute value at most $eta$.
Indeed this sum is the gain of switching at those rungs starting
on $E$, and its negative the gain starting on $F$. For even
subsequences the absolute value is at most $2 eta$, separating
the last term. Consequently
#eq(5,$ sum_i (z_(i+1)-z_i)_+ <= 2 eta, quad
        sum_i (z_i-z_(i+1))_+ <= 2 eta. $)
Take the endpoints of maximal runs of strictly positive
increments for the first inequality and of negative increments
for the second.

Reduce the longer of the two distances to the first rung to
equal the shorter. Do the same between each successive pair of
chain rungs. By (5) and $|z_1|<=eta$ this costs at most $5 eta$
on either arm, and makes every chain rung horizontal.

#pagebreak()
= 9. A common scale for a chosen arm

Each rung still having unequal heights spans a closed interval
of positive length containing a chain height. Otherwise both
of its ends would lie strictly in the same gap between consecutive
chain rungs, or both before or after the entire chain, allowing
an extension.

Consider a selection with disjoint closed intervals. Choose
one switch direction, $E$ to $F$ or $F$ to $E$, making gains
on a sublist of at least half their total length. Of this
sublist in increasing order, keep the odd positions or the
even ones, whichever have greater total length. Between
successive retained switches, return via a chain rung at a
height in the intervening unselected interval. This gives a
simple $a,b$ path by strict separation of these intervals.
Its gain above the resulting end height is at least a quarter
of the total length selected.

The path weighs at most $d+eta$ and the end height is at least
$d-5 eta$. Allowing $10 eta$ for endpoint changes, the selected
length is at most $44 eta$. Thus the union of *all* intervals
from mismatched rungs has length at most $132 eta$. We use here
and below that for a finite collection of intervals one can
choose disjoint ones with total length at least a third of the
union length. Repeatedly select a longest remaining interval
and discard all meeting it. Those discarded with any selection
are contained in its concentric triple.

Delete this union on both scales. All mutual rungs now have
equal heights and the cost per scale so far is at most $137 eta$.

#mark[Fixing one arm.] Choose one arm $E$ as primary.
Compare separately each pair involving $E$. On the original
scale of $E$ take the union of the two sets of deleted intervals.
For each other arm $F$, carry out the additional deletions of
$E$ on the matched scales of its comparison with $F$. That is,
delete on both the images of the extra intervals under the map
already used on $E$ for this pair. This makes the height map
of $E$ the same in both comparisons, and leaves all rungs
incident with $E$ horizontal. The total cost on each of the
three scales is at most $274 eta<300 eta$.

The rungs between the two other arms may still have unequal
heights. It is important to allow this. The example in §15
illustrates the issue.

#mark[Comparing path weights.] In these heights a simple
$a,b$ path on any two arms as in §8 has gain at most
$eta+300 eta$ over either arm. In particular this holds for
a path formed by disjoint detours on one arm through the other.
We can use all the detours simultaneously whenever they make
a simple path. This avoids any error proportional to the
number of detours.

#pagebreak()
= 10. Jumps on the primary arm

A strand edge with both ends on $E$ skips a rung incident with $E$
when its end on $E$ lies strictly between the ends of the edge
in vertex order. Consider such an edge of positive current
span $s$ skipping at least 64 rungs. Both ends are interior to $E$.
At least 32 of the skipped rungs go to the same other arm $F$.
Choose five of these with all endpoints distinct, possible by
the degree bound since each choice excludes at most three.

Two of the five differ in height by at most $s/4$. On $F$
replace the interval between them by their rungs and a route
on $E$. Go outward to one end of the strand edge, use that
edge, then return from its other end to the other rung.
On $E$ this retains at least $3s/4$. It costs at most $s/4$
on $F$ and gains at least $s/2$.

#let jumpfig()=block(width:100%,height:38mm,above:11pt,below:0pt)[
  #let wire(x,y,u,v,c:key,w:1.65pt)=place(top+left,line(
    start:(x*1mm,y*1mm),end:(u*1mm,v*1mm),stroke:w+c))
  #let label(x,y,b,c:ink)=place(top+left,dx:x*1mm,dy:y*1mm,text(size:10pt,fill:c,b))
  #for y in (15,30) {wire(12,y,151,y,c:dim,w:.7pt)}
  #for (x,y,u,v) in ((12,30,70,30),(70,30,70,15),(70,15,24,15),
    (24,15,35,5),(35,5,119,5),(119,5,130,15),(130,15,88,15),
    (88,15,88,30),(88,30,151,30)) {wire(x,y,u,v)}
  #wire(70,30,88,30,c:fire,w:1.5pt)
  #label(5,13,$E$)#label(5,28,$F$)
  #label(69,0,[strand edge],c:key)
  #label(72,32,[$<=s/4$],c:fire)
]
#jumpfig()
#cap[*Figure 3.* A jump over two rungs close in height pays
for a detour. Only the two outer subintervals of $E$ carry
weight along the detour. The rungs can have equal height.]

#v(3pt)
For a selection of disjoint closed spans, group by the two
choices of $F$. Within each group the replacements can be
used together, since their supporting intervals on both arms
are disjoint. By §9 their total gain per group is at most
$301 eta$. Thus the selected spans total at most $1204 eta$.
Delete on all three scales the union of the spans of *all*
such edges, of length at most $3612 eta$.

#claim[
  Set $K=10^4 eta$. The total cost on each scale is at most
  $3912 eta<K$. Every rung incident with $E$ is horizontal.
  No strand edge on $E$ of positive span skips 64 rungs. Every
  simple $a,b$ path on two arms as in §8 gains at most $3K$
  over either arm in the reduced weights.
]

Do this separately for each choice of primary arm $E$. Write
$rho_E$ for the final map of the heights on $E$ in its own
system. The following three sections use only one such system
at a time.


#pagebreak()
= 11. Gaps crossed by many strands

Fix a primary arm $E$. Cut each strand at its rungs and take
the maximal remaining portions on $E$, including their endpoints.
They are disjoint even if several belong to one strand. A
portion is a path using strand edges, possibly a single vertex.
Each end is a rung endpoint or a terminal of the strand.
At least one end is at a rung, since each strand starts and
finishes on different arms.

List the distinct heights of all the rung endpoints on $E$,
including also $rho_E (0)$ and $rho_E (d)$, the only possible
terminal heights. Consider each of the two orientations in
turn. In the decreasing orientation reverse vertex orders and
negate heights. In either case list the resulting heights as
$ h_0<h_1<dots<h_m, quad d-K<=h_m-h_0<=d. $
Read a portion from an endpoint at a rung to its other end
if the latter is strictly higher. Only portions admitting this
reading are eligible in this orientation.

A gap $[h_i,h_(i+1)]$ is *busy* if at least $10^7$ eligible
portions start at or below $h_i$ and end at or above $h_(i+1)$.
For each orientation write $T_E^+,$ respectively $T_E^-$,
for the sum of the lengths of its busy gaps. We will show
that such gaps occupy little total length.

#mark[Grouping the levels.] Call an index heavy if it has at
least 64 rung ends on $E$. Also declare indices $0,m$ heavy.
Take consecutive heavy indices $l,H$. For $l<=j<H$ put
#eq(6,$ D=4096, quad k_j=min(H,j+D), quad t_j=max(l,j-64). $)
In the first band $l=0$ exclude $1<=j<=64$. Use each other
index $j$ for which there is a busy gap with $j<=i<k_j$.

For a used index at least 1000 eligible portions start at or
below $h_j$ and end at or above $h_(k_j)$. Indeed any exception
among the $10^7$ portions of the busy gap has an endpoint
strictly between these levels. It must be at a rung and each
intervening level has at most 63 rung ends. Thus at most
$63(D-1)$ exceptions are possible.

#claim[
  #mark[Goal for one band.] A change of path on $E$ and one
  other arm $F$ will gain at least
  #eq(7,$ g_j=(h_(k_j)-h_j)/4-(h_j-h_(t_j)). $)
  It will use only a short range of levels, allowing many such
  changes to be made together.
]

#pagebreak()
= 12. Obtaining a gain in a band

First take $j>0$. Let $v$ be the last vertex on $E$ at height
$h_j$ incident with a rung. Choose one such rung to $F$.
On each of the indicated portions stop at the first arrival
at height at least $h_(k_j)$. Look back to the last vertex
$s$ at or before $v$ in the order of $E$. Such a vertex exists
since each start is at a rung at or below $h_j$. Keep the
piece from $s$ to the arrival, omitting at most one with $s=v$.

The height of $s$ is at least $h_(t_j)$. Otherwise the next
edge, which goes strictly past $v$, would skip 64 rung ends.
If $t_j=j-64$, there is a rung at each intervening level
from $j-64$ to $j-1$. If $t_j=l>0$, the edge skips all rungs
there, even when $j=l$ by the choice of $v$. The exclusions in
the first band ensure $t_j>0$. Each arrival has height at most
$h_(k_j+64)$ when this level exists. An edge from below
$h_(k_j)$ to beyond it would again skip at least 64 rung ends.

Take five of the pieces. Identify their starts $s$ to a
terminal $p$ and their arrivals to a terminal $q$. Include
also the segment of $E$ from $v$ to the first vertex at height
at least $h_(k_j)$, representing that last vertex by $q$ as
well. Use only the indicated edges. The internal vertices
of the pieces are strictly past $v$ and below the landing
height. We have five internally disjoint $p,q$ paths and a
path from $v$ to $q$ of weight at least $h_(k_j)-h_j$.

By the open case of Lemma 4 there is a $v,p$ path through $q$
retaining at least $(h_(k_j)-h_j)/4$. Restore its endpoint $s$
and expand the visit to $q$ by the interval of $E$ between
the actual vertices represented there. They may coincide.
This interval is at or above $h_(k_j)$, misses the rest of the
path and stays below the upper restriction whenever imposed.
In particular the landing on the extra segment is interior
even at the last height, since an interior arrival reaches it.

Approach $s$ along $E$, follow the lifted path back to $v$,
switch to $F$ at its rung and continue forward. All vertices
of this addition on $E$ except $s$ itself lie at or after
$v$, so the path is simple. It gains at least (7) since it
bypasses an interval of length at most $h_j-h_(t_j)$.

#let bandfig()=block(width:100%,height:24mm,above:10pt,below:0pt)[
  #let wire(x,y,u,v,c:key,w:1.5pt)=place(top+left,line(
    start:(x*1mm,y*1mm),end:(u*1mm,v*1mm),stroke:w+c))
  #let label(x,y,b)=place(top+left,dx:x*1mm,dy:y*1mm,text(size:10pt,b))
  #wire(10,6,151,6,c:dim,w:.7pt)
  #wire(10,19,151,19,c:dim,w:.7pt)
  #wire(10,6,38,6)
  #wire(38,6,62,6,c:fire,w:1.1pt)
  #wire(62,6,62,19)
  #wire(62,19,151,19)
  #for (x,y,u,v) in ((38,6,49,1),(49,1,117,1),(117,1,127,6),
    (127,6,113,6),(113,6,104,12),(104,12,75,12),(75,12,62,6)) {
    wire(x,y,u,v)
  }
  #label(4,4,$E$)#label(4,17,$F$)
  #label(37,8,$s$)#label(60,1,$v$)
  #label(114,8,[$q$ expanded])
]
#bandfig()
#cap[*Figure 4.* The lifted path can extend beyond $v$ before
returning to it. Only the short red interval is charged.]

#pagebreak()
= 13. The first level and the sum of gains

For $j=0$ the many portions start at rungs of the first height.
Choose five with starting rungs to the same $F$ and distinct
ends there, possible by the degree bound. Keep the portions up
to their first arrivals at height at least $h_(k_j)$.

Identify these arrivals to $q$ and the five opposite ends of
the rungs on $F$ to $p$. Keep the rungs. Include also the
interval on $E$ from one selected start up to the first vertex
*after that start* of height at least $h_(k_j)$, representing
that last vertex by $q$. We have a $p,q$ path of weight at
least $h_(k_j)-h_0$ and five internally disjoint $p,q$ paths.

The closed case of Lemma 4 gives a cycle through $p,q$
retaining at least a quarter of this weight. Delete $p$ and
expand $q$ as before. The two distinct ends on $F$ are at
the same height, since their rungs are horizontal. Replace
the intervening segment on $F$ by this route with its two
rungs. All strand pieces already avoid $a,b$. An internal arrival
ensures the landing of the extra segment is internal. This
segment and the expansion at $q$ therefore stay between internal
vertices. This gives (7) as a detour on $F$.

#mark[Combining the changes.] Fix $E$ and an orientation.
Use only positive $g_j$. The term for $j=0$ is at most $3K$.
Group the others by $F$ and residue modulo 5000. Within
each group the ranges used on $E$ are strictly separated.
Indeed they lie between levels $j-64$ and $j+D+64$ whenever
those levels exist, with the corresponding restriction absent
at the boundary. The switch rungs are also strictly ordered on
$F$. Use every other change in the group on a single path,
returning to $E$ at the rung of the intervening unselected
index each time. The baseline, because these rungs are horizontal,
is the difference between final and initial heights. This is
at least $d-K$ even in the reverse orientation.

The gain over this difference is at most $3K$, by §8. Summing
over the two parities and at most 10000 groups gives
#eq(8,$ sum_(j " used") max(g_j,0) <= 10^5 K. $)

Give the first index $j=l$ of each band multiplicity $D$ when
used and every other used index multiplicity one. Then each
busy gap contributes at least $D-64$ times to the first
differences $h_(k_j)-h_j$. For $i-l<D$ use the first index,
otherwise take $i-D+1<=j<=i$, with at most 64 exclusions.
Each gap contributes at most 64 times to the costs $h_j-h_(t_j)$,
which vanish at the first index. Thus (7) and (8) give
#eq(9,$ (D-64)T_E^(plus.minus)/4 <= 64d+D dot 10^5 K. $)


#pagebreak()
= 14. Testing five cuts

Use the system of §10 with primary arm $V$. Write
$lambda_U,lambda_V,lambda_W$ for the three maps from original
to current heights. In particular $lambda_V=rho_V$.
All $U,V$ and $V,W$ rungs are horizontal. There are further
nondecreasing contractions $f_U,f_W$, of cost at most $3K$
each, such that every $U,W$ rung with current heights $p,q$
in that order satisfies
#eq(10,$ f_U (p)=f_W (q). $)

To see this, start separately with primary arm $U$. In that
system the $U,W$ rungs are horizontal. On both scales there
delete the images of the original intervals collapsed to form
$lambda_U$ on $U$ and $lambda_W$ on $W$, using the corresponding
maps of the new system to take the images. Equalities of rung
heights persist. The resulting map on each arm is constant on
every interval collapsed by its $lambda$ map, so factors through
that map by a further contraction. Each cost is bounded by the
three original costs combined.

Take a generic height $t$ between $20K$ and $lambda_V (d)-20K$.
Define
$ t'=f_W^(-1)(f_U (t)). $
Omit the intervals collapsed by $f_U$, of total length at most
$3K$, and finitely many values to avoid nonunique inverses,
cuts at vertex heights and ties with other plateau values.
We allow $t=t'$ at this stage. On the remaining intervals the
map from $t$ to $t'$ is an injective piecewise translation.
We have $|t'-t|<=6K$, since each contraction moves heights by
at most its cost. In particular both cuts are internal on every arm.

#mark[Five tests.] Require every one of the following cuts
to avoid busy gaps in both orientations on its arm,
#eq(11,$ (U,t), quad (V,t), quad (W,t), quad (V,t'), quad (W,t'). $)
For a cut at height $s$ on arm $E$, recover its original
coordinate $z=lambda_E^(-1)(s)$ and inspect $rho_E (z)$ in
the system with primary arm $E$. For the reverse orientation
inspect its negative. Omit the $lambda_E$ images of intervals
collapsed by $rho_E$, at cost at most $K$ for each test.
The remaining change of coordinates is injective and piecewise
translation. Hence each test costs at most
#eq(12,$ K+8(64d+D dot 10^5 K)/(D-64)<0.13d $)
by (9), including both orientations. The set of surviving
$t$ has length greater than $d/4$, since the other losses were
at most $44K$.

#pagebreak()
= 15. Rungs forced by the cuts

Choose any surviving $t$. *Every* choice of one of the tested
cuts per arm has a rung with ends on opposite sides. Otherwise
all $10^8$ strands start below and finish above the chosen cuts,
and no rung changes sides. Each strand then has a portion on
some arm whose endpoints are on opposite sides. At least one
end is a rung endpoint, so the portion counts for one of the
two orientations of that arm in §11, in the gap containing the
cut. No tested gap is busy. The six choices account for fewer
than $6 dot 10^7$ portions, a contradiction.

First use $t$ on all arms. There is a $U,W$ rung with current
heights $p,q$ strictly straddling $t$, since the other two
types are horizontal. By (10), if $p<t<q$ we have $q<t'$.
Indeed $f_W (q)=f_U (p)<f_U (t)=f_W (t')$ by the generic
choice. If $p>t>q$ we similarly have $q>t'$.

Now use $t$ on $U$ and $t'$ on $W$. By (10) no $U,W$ rung
can cross. Taking $t$ on $V$ forces a horizontal $V,W$ rung
strictly between $t$ and $t'$. Taking $t'$ on $V$ forces
a horizontal $U,V$ rung strictly between them as well.

Let $J$ denote the closed interval between $p,q$ and $I$ that
between $p,t'$. Both contain $t$ in their interiors. We have
#eq(13,$ |J|<=6K, quad |I|<=2|J|+"loss"_(f_U)(I)+"loss"_(f_W)(I), $)
where the losses are lengths deleted on $I$. Indeed each of
$p,q$ moves by at most $3K$ to reach a common image, and the
contracted distances from $p$ to $t$ and $q$ to $t'$ agree.
Thus the latter uncontracted distance is at most the former
plus the losses on $I$.

#claim[
  #mark[Why two arms at a time do not suffice.] On three
  height scales, for $i=1,dots,N$ prescribe $U,W$ contacts at
  paired heights $(4i,4i+2)$ and $U,V$ and $V,W$ contacts
  at paired equal heights $4i+3/2$. Each pair separately can
  be aligned at cost at most two, by deleting an initial
  interval on $W$ for the first pair.

  Simultaneous alignment on three scales forces the images of
  $4i$ and $4i+3/2$ on $U$ to coincide. The former equals the
  image of $4i+2$ on $W$, at least that of $4i+3/2$ there,
  which agrees with the latter via $V$. The cost on $U$ alone
  is at least $3N/2$. This example concerns only the comparisons
  of heights.
]

#pagebreak()
= 16. Three switches on two paths

For a finite selection of disjoint closed intervals $I$ as in
§15, ordered from left to right, we claim
#eq(14,$ sum |J|<=30K. $)
Omit the last two for now, or all if there are fewer. Group
the others by whether $p<q$ or $p>q$ and by position modulo
three in the full selection.

For a group with $p<q$, start two paths at $a$ along $V,W$
respectively. For each selected interval of this group, switch
from $W$ at $q$ to $U$ at $p$. This gains $|J|$. At a
horizontal rung in the next interval of the full selection,
switch from $V$ to $W$, and at one in the following interval
switch from $U$ to $V$. The required horizontal rungs exist
by §15. The occupied arms are again $V,W$.

#let rotfig()=block(width:100%,height:45mm,above:13pt,below:0pt)[
  #let wire(x,y,u,v,c:key,w:1.8pt)=place(top+left,line(
    start:(x*1mm,y*1mm),end:(u*1mm,v*1mm),stroke:w+c))
  #let label(x,y,b,c:ink)=place(top+left,dx:x*1mm,dy:y*1mm,text(size:10pt,fill:c,b))
  #for (a,b) in ((30,59),(79,95),(118,137)) {
    place(top+left,dx:a*1mm,dy:4mm,rect(width:(b - a)*1mm,height:36mm,fill:pale))
  }
  #for (y,b) in ((8,$U$),(22,$V$),(36,$W$)) {
    wire(11,y,152,y,c:dim,w:.8pt)
    label(4,y - 2,b)
  }
  #for (x,y,u,v) in ((11,22,87,22),(87,22,87,36),(87,36,152,36)) {
    wire(x,y,u,v,c:fire)
  }
  #for (x,y,u,v) in ((11,36,51,36),(51,36,37,8),(37,8,127,8),
       (127,8,127,22),(127,22,152,22)) {wire(x,y,u,v)}
  #label(35,1,$p$)#label(50,38,$q$)
  #label(82,-2,[$V arrow.r W$])#label(122,-2,[$U arrow.r V$])
]
#rotfig()
#cap[*Figure 5.* One group with $p<q$. The occupied arms
return to $V,W$ after the three switches, with the two paths
interchanged. Crossings in the drawing away from endpoints
are not vertices.]

#v(4pt)
The intervals are strictly separated. Each switch enters an
unoccupied arm at a vertex strictly beyond all earlier uses
of that arm, including after a drop in height between arms.
All switch positions are internal. The two paths finish at $b$
with disjoint interiors. Their union is a cycle through $a,b$.
Its current weight is the sum of the two finishing heights
plus all the gains, by summing the changes of height along
each path. Thus the sum of gains of this group is at most
$2d+eta-2(d-K)<=3K$.

For $p>q$ begin on $U,V$ instead. The switches are from $U$
to $W$, then $V$ to $U$, then $W$ to $V$. Again the sum
is at most $3K$. The six groups cost at most $18K$, and by
(13) the last two intervals cost at most $12K$, proving (14).

#pagebreak()
= 17. End of the unweighted proof

By (13)–(14) every finite selection of disjoint $I$ has total
length at most
$ 2 dot 30K + 3K + 3K = 66 K, $
since $f_U$ and $f_W$ are fixed throughout. By the interval
argument of §9, every finite union of the $I$ has length at most
$198K$.

Their interiors cover the entire surviving set of heights $t$,
a finite union of intervals up to finitely many points. By §14
take compact subintervals of total length greater than $d/4$
in this set. A finite subcover by interiors of the $I$ would
give
$ d/4 < 198K = 198 dot 10^(-16) d, $
a contradiction. This proves Theorem 5 and completes the proof
of Theorem 1. #qed

#mark[The role of the weights.] Theorem 3 uses arbitrary
nonnegative weights and local connectivity. The deduction in
§7 uses unit weights on the given path to afford short discarded
segments at the ends of the arms. With general weights a single
terminal edge may carry a substantial fraction of the total.
We can handle that concentration by using the full strength of
high connectivity on a bounded family of specified edges.

#claim[
  #mark[Theorem 6.] With the same $k_0$ as in (4), let $G$ be a
  finite simple $k$-connected graph, $k>=k_0$, and $P$ an arbitrary
  path between distinct vertices $a,b$. Give the edges of $P$
  nonnegative weights of positive total. A cycle through $a,b$
  retains strictly more than $2/3+2 epsilon$ of this total, where
  $epsilon=10^(-30)$.

  Moreover, for each $G,P$ there is a finite nonempty list of
  cycles through $a,b$, allowing repetitions, in which *each*
  edge of $P$ occurs in a fraction strictly greater than
  $2/3+epsilon$ of the list. Its length can be taken to be
  $ceil(4 epsilon^(-2) ln(2|E(P)|))$.
]

Averaging over this list gives a fraction greater than
$2/3+epsilon$ for every admissible weight assignment. Locke
#citeid(2) achieves the lower fraction $(2k-4)/(3k-4)$ by
explicit counts depending only on $k$. Our bound on the
list length can depend on the length of the path.

#pagebreak()
= 18. Separated terminal heights

#claim[
  #mark[Lemma 7.] Theorem 5 remains true when, for some
  $0<=A<B<=d$ with $B-A>=d/4$, the $10^8$ paths after deleting
  $a,b$ run from vertices of $U$ at height at most $A$ to
  vertices of $V$ at height at least $B$.
]

#mark[Proof.] Assume the contrary. Sections 8–10 apply unchanged.
The strands still avoid both ends and each uses a rung.

In §§11–13, for a primary arm $E$ in forward orientation restrict
attention to the open strip
$ (a_E,b_E)=(rho_E (A),rho_E (B)). $
For the reverse orientation use $(-rho_E (B),-rho_E (A))$ instead.
No terminal of a strand lies in this strip. Keep $h_0$ equal to
the true minimum height of the oriented arm. Let $h_m$ be the
smallest vertex height at least $b_E$ and list all distinct
rung heights strictly between $h_0,h_m$ as the intermediate
levels. We still have $h_m-h_0<=d$.

Count only busy gaps meeting the strip in positive length,
charging their entire length. A cut in the strip away from
listed levels has the following property. Every eligible portion
with ends on opposite sides of the cut spans the entire gap
containing the cut. Indeed the lower end is at a rung. The
upper end is at a rung or a terminal, and an upper terminal
lies at or beyond $h_m$ by the choice of that level.

In (6) use $D=16384$. For a counted gap with $j<=i<k_j$,
at most $63(D-1)$ of its portions fail to span the levels
$h_j$ to $h_(k_j)$. A failing lower end is still at a rung.
A failing upper end would be at or above $h_(i+1)>a_E$ and
below $h_(k_j)<=h_m$, hence is also at a rung.

This leaves the required 1000 portions. The gain (7) follows
as before. Each use of the jump exclusion counts only actual
rung levels. In particular an arrival beyond $h_(k_j+64)$
would skip all the levels from $k_j$ through $k_j+63$, which
are strictly below the last level. At the last level the
landing is still internal by the presence of internal arrivals.
For $j=0$ the starting vertices are still at rungs of the
first height.

Use residues modulo 20000, so $D+128<20000$ gives separation.
The right side of (8) becomes $3 dot 10^5 K$, since
$3+2 dot 20000 dot 2 dot 3<3 dot 10^5$. Hence
#eq(15,$ (D-64)T_E^(plus.minus)/4<=64d+D dot 3 dot 10^5 K. $)

In §14 take $A+20K<t<B-20K$. Since $|t-t'|<=6K$, the original
coordinate of any of the five cuts lies in $(A,B)$. Make
the same exclusions of collapsed intervals and exceptional
values as in §14. All five tests are then within the
respective strips. By (15) each costs at most
$ K + 8(64d+D dot 3 dot 10^5 K)/(D-64)<0.032d. $
The surviving set has length at least
$d/4-43K-5 dot 0.032d>d/16$. All strands start below
and finish above every tested choice of three cuts. Thus the
count in §15 still forces a crossing rung. The switches in §16
give the same bound on finite unions in §17. It contradicts
$198K<d/16$, proving Lemma 7. #qed

#pagebreak()
= 19. Covering a linear forest

#claim[
  #mark[Lemma 8.] Let a linear forest of $e>=1$ edges in a
  simple graph be marked. If the connectivity is at least
  $e^3+3e$, some cycle contains every marked edge.
]

A linear connectivity bound in $e$ follows from Thomas and
Wollan #citeid(4), Corollary 1.2. Indeed, for $s>=2$ nontrivial
components, delete their interiors and use $10s$-connectivity
to link the ends in cyclic order. For a single component,
3-connectivity after deleting its interior gives a return path
avoiding its edges. We use only Menger for a self-contained
argument at the larger threshold.

#mark[Proof.] Ignore isolated vertices and orient the $s<=e$
nontrivial path components.
Greedily extend each at its finish by $L=e^2+1$ fresh vertices.
This uses at most $e+s+s L<=e^3+3e$ vertices in all, so minimum
degree suffices. Delete the interiors of the extended paths,
at most $e+s e^2$ vertices. The remaining connectivity is
at least $2e>=s$. Link the $s$ starts to the $s$ finishes
disjointly in any matching supplied by Menger. The extended
paths have length at least three. As every terminal is used,
the links avoid the extended paths internally. Their union
consists of disjoint
cycles, each carrying a mark and having length at least $L$.

On a cycle of order $n$ with $r$ marks, delete the marked
edges to obtain $r$ blocks of vertices. Split any block of
more than $ceil(n/2)$ vertices into two consecutive blocks
of at most this size.
Two vertices of one block delimit an unmarked arc shorter
than $n/2$.

If several cycles remain, take $L$ disjoint paths from one
with $r$ marks to the union of the others. Trim them to avoid
all cycles internally. There are at most $4r(e-r)<=e^2$ pairs
of endpoint blocks. Two links join the same pair of blocks,
thus the same pair of cycles. Use both links and the two arcs
complementary to the short unmarked arcs. This merges the
cycles, retains all marks and preserves length at least $L$,
since more than half of each cycle remains. Iterate. #qed

#pagebreak()
= 20. Handling heavy terminal edges

Write $M=10^8$. Any nonempty set of at most $6M$ edges of $P$
lies on a cycle through $a,b$. Indeed they form a linear forest.
For each of $a,b$ still missing add a single edge to a fresh
vertex, avoiding the other endpoint. Apply Lemma 8. Both
minimum degree and connectivity are at least $10^50$, and
$e<=6 M+2$.

#mark[Proof of Theorem 6.] Normalize the total to one and
suppose every cycle through $a,b$ retains at most
$2/3+2 epsilon$. By Theorem 3 the arms $U,V,W$ capture at least
$1-epsilon$ together. Each pair forms a cycle, so each arm
weighs at least
$ d=1/3-3 epsilon. $
Reduce weights to give each arm exactly this total, using zero
elsewhere. Every positive edge still belongs to $P$.

Call an arm long if its length exceeds $2M$. For a long arm
$i$ write $l_i,r_i$ for the weights of the first and last $M$
edges and $m_i=d-l_i-r_i$ for the remaining middle weight.
For a short arm take $m_i=0$, counting all its edges as end
edges.

If there are at least two long arms, consider each ordered pair
$i,j$ of distinct long arms. If $d-r_j-l_i>=d/4$, take
$A=l_i$, $B=d-r_j$ in Lemma 7. The first $M$ interior
vertices of $i$ and last $M$ of $j$ lie in the required ranges.
Menger after deleting $a,b$ gives the linkage. The resulting
cycle weighs more than $(2+10^(-20))d>2/3+2 epsilon$.

Thus $d-r_j-l_i<d/4$ for each pair. Adding the two directions
gives $m_i+m_j<d/2$. With two or three long arms the total
middle weight is therefore less than $3d/4$. The positive end
edges number at most $6M$ and capture more than
$9d/4>2/3+2 epsilon$. Prescribing them as above is a contradiction.
The same applies with no long arms, or a single long arm of
middle weight at most $3d/4$, since $9d/4$ itself suffices.

It remains that just one arm is long with $m_i>3d/4$.
The other two make a cycle $S$ of length at most $4M$ and
weight $2d$. Some edge $x y$ of $S$ lies outside $P$ since
$P$ contains no cycle. Temporarily delete the internal vertices
of the path $S-x y$. The remaining graph has connectivity
greater than three and contains $x,y$ and the entire middle
path of the long arm.

Lemma 4 applied between the two ends of this middle path gives
a cycle $C$ retaining at least $2m_i/5$. Join $x,y$ disjointly
to distinct points of $C$ by Menger, stopping at first contact
and allowing a trivial path at a vertex already on $C$.
Take an arc of $C$ of at least half its weight to obtain an $x,y$ path of weight
at least $m_i/5$. With $S-x y$ this yields a cycle through
$a,b$ of weight at least $2d+m_i/5>2/3+2 epsilon$. The new
path cannot be the edge $x y$ since its weight is positive.
This proves the weighted assertion.

#pagebreak()
= 21. A single list for every edge

#mark[Simultaneous coverage.] We build the list by repeatedly
discounting the edges already covered. This costs a factor
logarithmic in path length, irrespective of the order of $G$.

Write $n=|E(P)|$ and $h=2/3+epsilon$. Begin with weight one
on each edge of $P$. At each step choose a cycle through $a,b$
retaining a fraction greater than $h+epsilon$ of the current
weight. Multiply the weights on the covered edges by
$1-epsilon$. After $N$ steps the total weight is at most
$ n (1-epsilon(h+epsilon))^N <= n exp(-N epsilon(h+epsilon)). $

An edge covered at most $N h$ times now has weight at least
$ (1-epsilon)^(N h) >= exp(-N h(epsilon+epsilon^2)), $
since $-ln(1-x)<=x+x^2$ for $0<=x<=1/2$. This exceeds the
upper bound on the total as soon as
$ (1-h)epsilon^2 N > ln n. $
Take $N=ceil(4 epsilon^(-2) ln(2n))$. Since $1-h>1/4$, every
edge has the desired coverage. This proves Theorem 6. #qed

#claim[
  #mark[Corollary 9.] Under the same connectivity assumption,
  let $Q_1,Q_2$ be vertex-disjoint paths from $a$ to $x$ and
  $y$ to $b$ respectively. A path may be trivial. There is
  a finite nonempty list of $x,y$ paths through $a,b$ covering
  every edge of $Q_1$ and $Q_2$ in a fraction greater than
  $1/2+2 epsilon$ of the list. No order of $a,b$ is required.
]

#mark[Proof.] Add the edge $x y$ if missing. Use Theorem 6 on
the concatenation of $Q_1,x y,Q_2$. Retain just the cycles
containing $x y$ and delete this edge in each. The resulting
paths all belong to the original graph.

Put $h=2/3+epsilon$. For any given remaining edge fewer than
a fraction $1-h$ of the original cycles missed it, and more
than a fraction $h$ survived. The new coverage is therefore
strictly greater than
$ 1-(1-h)/h = 2-1/h > 1/2 + 2 epsilon. $
This proves the claim. #qed

#pagebreak()
= 22. Consequences and limits

Continue to assume $k>=k_0$ and $G$ is $k$-connected. For
instance take distinct nonconsecutive vertices $x,y$ on a
cycle of length $m$. Removing the first edge from $x$ toward
$y$ around the cycle and the first edge from $y$ onward in
the same direction leaves two paths to which the corollary
applies. Thus some $x,y$ path retains more than
$(1/2+2 epsilon)(m-2)$ cycle edges.

#mark[Two compulsory edges.] Let $Q_1,Q_2,Q_3$ be vertex-disjoint
nontrivial paths with endpoints $a,x$, $y,z$ and $u,b$,
respectively. Add $x y$ and $z u$ if necessary. Apply Theorem 6
to their concatenation in order. More than a fraction $2h-1$
of the cycles contain both joining edges. Keep those cycles
and remove both edges. Every member of the resulting list is
a pair of disjoint paths linking $\{x,y\}$ to $\{z,u\}$,
together containing $a,b$, possibly on the same path. For
each edge of the three given
paths the fraction of pairs covering it is greater than
$ 1-(1-h)/(2h-1)=(3h-2)/(2h-1)>8 epsilon. $
This estimate becomes zero at $h=2/3$. The pairing may vary
among members of the list.

#mark[The quadratic scale.] We now turn to a separate estimate
with no restriction of the form (4).

#claim[
  #mark[Theorem 10.] Let $k>=3$ and $G$ be $k$-connected.
  Let $P$ be a path of $n>=1$ edges between $a,b$ and give
  its edges nonnegative weights of total $W>0$. There is a
  cycle through $a,b$ retaining at least
  #eq(16,$ (1-10^4 sqrt(n)/k) W. $)
  In fact one can replace $n$ under the radical by $N$, the
  number of edges of $P$ whose indices differ by at most $k$
  from that of some positive edge or from $1$ or $n$.
]

In particular, for $n=o(k^2)$ the proportion tends to one.
This holds regardless of the order of $G$. If all positive
edges and the two terminal edges lie in $r$ intervals of
total length $t$, then $N<=t+2k r$. Thus the improved bound
can be useful even for arbitrarily long paths.

#pagebreak()
= 23. A packing by disjoint cycles

#claim[
  #mark[Lemma 11.] In a simple graph suppose $a,b$ admit $k$
  distinct internally vertex-disjoint paths. For any $a,b$
  path $P$ there is a list of $k+1$ systems of vertex-disjoint
  cycles, allowing repetitions, in which each edge of $P$
  occurs in at least $k-1$ systems.
]

#mark[Proof.] Orient $k$ copies of $P$ from $a$ to $b$, and
the $k$ given paths from $b$ to $a$. This directed multigraph
is balanced and the indegree of each vertex is at most $k+1$.
Indeed the two ends have indegree $k$ and each interior vertex
of $P$ lies on at most one of the given paths.

Cancel antiparallel arcs in pairs on each edge. Balance
persists and each edge of $P$ has at least $k-1$ copies left,
all pointing forward. This uses simplicity, since two of the
given paths cannot both be the direct edge. Add directed loops
to raise each indegree and outdegree to $k+1$.

Make two copies of the vertex set. Each arc is an edge from
its tail on the left to its head on the right. This regular
bipartite multigraph decomposes into perfect matchings.
Indeed the degree count gives Hall's condition, so one can
remove a perfect matching at each step.

Every matching selects one incoming and one outgoing arc at
each vertex. Discard loops. A directed cycle of length two is
impossible by cancellation. Thus each matching gives a system
of vertex-disjoint cycles, possibly empty. No matching takes
two copies of the same path edge, proving the count. #qed

#mark[From a packing to one cycle.] It remains to combine
cycles without losing much weight. We use the block argument
of Lemma 8. If two disjoint paths join the same two cycles,
avoiding all cycles internally, choose one arc between the
contacts on each cycle. Replacing the two arcs by the links
merges the cycles. We only charge weights carried over from
the original packing. All new edges have weight zero, even
if some later link recovers a previously discarded edge.

Two partitions will be useful. On a cycle of weight $w$,
group vertices by the integer part of their cumulative weight
from a fixed first vertex divided by $z>0$. Also split the
linear order of $s$ vertices into $ceil(s/B)$ consecutive
blocks with at most $B$ vertices each. The common refinement
has at most $ceil(s/B)+w/z$ blocks. Any two vertices in the same
block delimit an arc of weight less than $z$ and length
at most $B-1$.

#pagebreak()
= 24. Merging long cycles

#claim[
  #mark[Lemma 12.] In a $k$-connected graph let $j_0$ disjoint
  cycles have length at least $k$ each, $1<=j_0<=k/64$.
  Give their edges weights of total $W>=0$, all nonnegative.
  A cycle retains at least $(1-16 sqrt(j_0/k))W$.
]

#mark[Proof.] Suppose $W>0$. With $j>=2$ current cycles,
select one of weight at most $W/j$. Use §23 with
$ z=4 W/sqrt(j k), quad B=ceil(s/2) $
on each cycle of order $s$. Join the selected cycle to the
union of all others by $k$ disjoint paths using Menger.
Trim the paths so their interiors avoid all current cycles.

The selected cycle has at most
$ 2+W/(j z) = 2+1/4 sqrt(k/j) <= 1/2 sqrt(k/j) $
blocks, using $j<=k/64$. All others together have at most
$ 2(j-1)+W/z <= 1/2 sqrt(j k) $
blocks. Fewer than $k$ pairs of endpoint blocks are possible.
Two links with the same pair let us merge the corresponding
cycles. Delete the short arcs within these blocks, of length
less than half of each cycle. The new length is at least $k$.
The loss is at most $2z$.

Repeating, the total loss is at most
$ (8 W)/sqrt(k) sum_(j=2)^(j_0) 1/sqrt(j)
   <= 16 W sqrt(j_0/k). $
This proves the lemma. #qed

#mark[Proof of Theorem 10.] Use the stronger parameter $N$
from §22. Put $q=sqrt(N)/k$. We may suppose $q<10^(-4)$
since some cycle contains $a,b$. If $n<k$, the whole path
lies on a cycle by §7. Otherwise $N>=k$. Put
#eq(17,$ L=ceil(64 sqrt(N)), quad 3<= L <= 65 sqrt(N) < k. $)
Normalize the edge weights of $P$ to total one. Then *add*
one unit to the weight of the first edge and one to the last.
The augmented total is three. A loss below one unit in these
weights forces both prescribed endpoints to survive.

#pagebreak()
= 25. Weighted estimates for the initial packing

Choose a system uniformly from Lemma 11, using Menger as in
§7 to obtain the paths. Discard all cycles of order below
$L$ and those carrying no positive augmented weight. Write
$m$ for the number left and $D$ for the loss from the total
three. For any path edge, fix a run of $L$ consecutive path
edges containing it. If all were retained before discarding,
they belong to a common cycle of length greater than $L$.
Thus each positive edge is missed with probability at most
$2L/(k+1)$ after discarding. Hence
#eq(18,$ bb(E) D <= 6L/(k+1) <= 390q, quad bb(E)m <= 3N/k. $)

For the second estimate let $J$ be the set of $N$ edges in
§22, a union of at most $N/k$ intervals since each maximal
interval contains at least $k$ edges. The original system
misses at most $2N/(k+1)$ edges of $J$ in expectation.
Each missed edge increases the number of runs by at most one
and each remaining cycle contains a retained run.

For the remaining cycles of order $s<k$ and weight $w$ define
#eq(19,$ Phi=sum sqrt(w/s), quad Psi=sum (N w)/s^2. $)
We claim
#eq(20,$ bb(E) Phi <= 34 q, quad bb(E) Psi <= q. $)

#mark[The first sum.] Write $M(f)$ for the largest average
augmented weight on any interval of path edges containing
$f$. For $u>0$, at most $9/u$ edges satisfy $M(f)>u$.
Indeed select a longest witnessing interval, discard those
meeting it and repeat to exhaustion. The selected intervals
are disjoint and have total size at most $3/u$. Tripling
their lengths about their centers covers all the witnesses.
It follows that
$ sum_(f in J) sqrt(M(f)) <= integral_0^infinity
  min(N,9/t^2) dif t =6 sqrt(N). $

Among the maximal runs of path edges on a given cycle in (19),
choose one of largest average weight. This average is at least
$w/s$, since together the runs have weight $w$ and at most $s$
edges. Since $s<k<=n$, the run has a
neighboring omitted path edge $f$, already missing before
discarding since it touches this cycle. It lies in $J$ since the run has positive weight
and length below $k$. Including this neighbor leaves at least
half the average. Thus $w/s<=2M(f)$.

#pagebreak()
= 26. Merging shorter cycles

Each omitted edge is used by at most two neighboring runs.
Since it was omitted with probability at most $2/(k+1)$,
$ bb(E) Phi <= (4 sqrt(2))/(k+1) sum_(f in J) sqrt(M(f))
   <= 24 sqrt(2)q < 34 q. $

#mark[The second sum.] For an edge of positive weight and
$L<=u<k$, the probability it survives on a cycle of order
at most $u$ is at most $2 floor(u)/(k+1)$. Use a run of
$floor(u)$ edges as in (18). A simple cycle containing
that whole run has strictly larger order. Since
$ 1/s^2 = 1/k^2 + integral_s^k 2/u^3 dif u $
for $s<=k$, summing over the augmented weights gives
$ bb(E) Psi <= 3N(1/k^2 + integral_L^k 4/(k u^2) dif u)
 <= 3 q^2 + (12 N)/(k L) < q. $
This proves (20).

#mark[Selection.] The expectation of
#eq(21,$ D + m/sqrt(N) + 48 Phi + 1024 Psi + 48 sqrt(m/k) $)
is less than $4000 q$ by (18), (20) and concavity of the
square root. The probability that $m>6N/k$ is at most $1/2$.
Choose a system with $m<=6N/k$ and with (21) below
$10^4 q<1$, possible by Markov's inequality. It has $m>=1$.

While there are at least two cycles and a shortest one has
order $s<k$, take this cycle, of weight $w$, and use
#eq(22,$ z=32/s+4 sqrt(w/s)+(256 N w)/s^2. $)
Link it to all other cycles taken together by $s$ disjoint
paths, trimming as in §24. On this cycle partition as in
§23 with $B=ceil(s/4)$ using at most $4+w/z$ blocks. On a
target cycle of order $r>=s$ use $B=ceil(s/4)$ if $r<=2k$,
and $B=ceil(r/4)$ otherwise. Thus the total number of
target blocks is at most
$ 3/z + (9 m k)/s <= 3/z+(54 N)/s, $
since $ceil(r/B)<=1+8 k/s$ in the first case and at most
four in the second.

#pagebreak()
= 27. Summing all losses

As long as $s>=L$, the product of the two block counts,
divided by $s$, is at most
$ 12/(s z) + (216 N)/s^2 + (3 w)/(s z^2) + (54 N w)/(s^2 z)
  <= 12/32 + 216/4096 + 3/16 + 54/256 < 1. $
Here the last two terms vanish for $w=0$. As before two links
have the same pair of endpoint blocks. Merge along them at
a loss of at most $2z$. The new length is greater than
$ r+s/2 quad "if" r<=2k, quad 3(s+r)/4 quad "if" r>2k. $
Thus $s>=L$ is maintained. On either side, the length capped
at $k$ never decreases. For a shortest cycle used as the
source, its successor either reaches length $k$ or grows
by a factor greater than $3/2$.

Track an initial cycle through successive mergers. Each time
its current cycle is the source in a short merger (22), the
current source length is at least its initial length multiplied
by $(3/2)$ raised to the number of its previous such uses.
An initial cycle of order at least $k$ can never contribute
to a short source.

The current weight is at most the sum of the initial weights
of the cycles that have merged into it. Thus, summing over
short sources and using subadditivity of the square root,
$ sum sqrt(w/s) <= sum_(j>=0)(2/3)^(j/2) Phi <= 6 Phi, $
$ sum (N w)/s^2 <= sum_(j>=0)(2/3)^(2j) Psi <= 2 Psi. $
There are at most $m$ short mergers and $64/s<=1/sqrt(N)$.
The sum of $2z$ in (22) is therefore at most
$ m/sqrt(N)+48 Phi +1024 Psi. $

If more than one cycle remains, all orders are now at least
$k$. Since $m/k<=6q^2<1/64$, Lemma 12 applies. The remaining
weight is at most three, so this costs at most $48 sqrt(m/k)$.
Our loss is bounded by (21), below $10^4 q<1$. Both terminal
edges are preserved and the loss in the original normalized
weights is at most the augmented loss. This proves Theorem 10.
#qed

#pagebreak()
= 28. A short list below the quadratic scale

#claim[
  #mark[Corollary 13.] In Theorem 10 suppose
  $delta=10^4 sqrt(n)/k < 1/4$. There is a list of
  $ceil(3ln(2n)/delta)$ cycles through the prescribed ends
  of $P$, with each edge of $P$ covered in a fraction greater
  than $1-2delta$.
]

#mark[Proof.] Start with all path weights one. Repeatedly
choose a cycle through the ends missing at most a fraction
$delta$ of the current weight and double all missed weights.
After $T$ cycles the total is at most
$n(1+delta)^T<=n exp(delta T)$. An edge missed at least
$2delta T$ times has weight at least $2^(2delta T)$.
This is impossible for the stated list length, since
$3(2 ln 2-1)>1$. #qed

The same proof works on a specified nonempty subset $S$ of
path edges. Start and update weights only on $S$. Use
$delta=10^4 sqrt(N)/k<1/4$, where $N$ counts the indices
within $k$ of $S$ or the terminal edges. Take
$ceil(3 ln(2|S|)/delta)$ cycles and count coverage on $S$.

In the full list, one may condition on using any set of at most
$1/(4delta)$ path edges. At least half the cycles survive by
the union bound. In the resulting list every path edge has
coverage greater than $1-4delta$.

#mark[The remaining problem.] The question of #citeid(1)
remains open here. Theorem 10 uses high connectivity to
merge a packing one pair at a time. Without the restriction
on $N$ there may be too many cycles for the pair count in
§26. Theorem 6 is uniform in path length, but relies on
three arms of almost equal weight when the best cycle barely
attains two thirds. For unequal arms the comparison with a
complementary arm may have substantial slack. The estimates
in §8 then no longer force small changes of height.

= References

#citeid(1) J. A. Bondy and S. C. Locke.
#link("https://doi.org/10.1016/S0167-5060(08)70884-7")[Relative lengths of paths and cycles in $k$-connected graphs.]
Ann. Discrete Math. 8 (1980), 253–259.
Theorem 2 on p. 258 and the conjecture on p. 259.

#citeid(2) S. C. Locke.
#link("https://doi.org/10.1016/0095-8956(82)90036-3")[Relative lengths of paths and cycles in $k$-connected graphs.]
J. Combin. Theory Ser. B 32 (1982), 206–222.

#citeid(3) J. Ma, B. Ning and Z. Zhao.
#link("https://arxiv.org/abs/2609.20724v1")[Longest cycles intersect linearly in highly connected graphs.]
arXiv:2609.20724v1 (2026), Theorem 4.2 and §9.4.

#citeid(4) R. Thomas and P. Wollan.
#link("https://thomas.math.gatech.edu/PAP/klink.pdf#page=2")[An improved linear edge bound for graph linkages.]
European J. Combin. 26 (2005), 309–324, Corollary 1.2.

#pagebreak()
= Appendix. A deterministic schedule

Here is the version of Lemma 2 used in the accompanying formal
proof for integer weights. Use the classes of §2 and put
$A=1/alpha$, $d=floor(delta r)$, $n=8 b A$ and $D=d 2^n$,
so that $8A^2 D<=r$. The letters $d,D$ are local to this
appendix.

Maintain a family $cal(U)$ of possible starts, initially the
full set of labels alone. Upon seeing a large event $T$, remove
all members $S$ with $|S inter T|>=D$, then insert $T$. The
family has at most $2A$ members. Indeed for any $2A$ members,
their successive additions to the union each contribute at least
$r/A-2A D >= 3r/(4A)$ labels, which is impossible.

For each threshold $q=d 2^j$, $0<=j<n$, assign the following
charges per unit of weight, using the family before the event.
Charge $2d$ at a small event and $q$ at an intermediate one.
At a large event $T$ charge
$ sum_(S in cal(U), space |S inter T| < q) 2|S inter T|. $
For each $S in cal(U)$ and the remaining list there are $q$
labels in $S$, with nonnegative integer values $f(x)$ of sum at
most the remaining total charge, such that every distinct pair
$x,y$ of them admits a plan costing at most $(f(x)+f(y))/2$.
In particular the two smallest values give a plan costing at
most the charge divided by $q$.

Prove this backwards from zero values for the empty list.
If $T$ is large and $|S inter T|>=q$, choose the $q$ labels in
this intersection and change at $T$ to the best pair for the
remaining list starting in $T$. Assign its cost to every label.
Otherwise $S$ survives. Retain the labels given by induction.
At an intermediate event add its weight to every value.
At a small or large event add twice the weight just to values
of labels in the event. These increases suffice for each pair
and fit the charge.

Divide by $q$ and sum over thresholds. Per unit weight each
small event costs at most four and each large event at most
$4|cal(U)|<=8A$, by the same geometric sum as in §2. The
intermediate weight is at most a fraction $1/b$ of all weight.
Averaging gives the fraction $1/b+8A/n=2/b<=nu$.

The Lean files also treat both applications of Menger in §7
and selected numerical estimates for Theorem 1. The construction
of the three paths, Theorem 5 and the extensions in §§17–28
remain written arguments.
