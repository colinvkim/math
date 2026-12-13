// Typst Python binding 0.15.2. Bundled fonts and inline drawings.
#let title = "The partition gap for binary structures"
#let ink = rgb("#172533")
#let blue = rgb("#0a566c")
#let slate = rgb("#526775")
#let rule = rgb("#bbced3")
#let wash = rgb("#eff6f7")
#let small(body, col: slate) = text(font: "DejaVu Sans Mono", size: 8pt, fill: col, body)
#let hr() = line(length: 100%, stroke: .48pt + rule)
#let lead(body) = text(weight: "bold", fill: blue, body)
#let qed = box(height: .58em, width: .58em, stroke: .65pt + blue)
#let eq(n, formula) = block(width: 100%, above: .78em, below: .78em, breakable: false)[
  #grid(columns: (24pt, 1fr, 24pt), align: (left+horizon, center+horizon, right+horizon),
    [], [#math.display(formula)], [#text(fill: slate, size: 10pt)[(#n)]])
]
#let claim(body) = block(width: 100%, breakable: false, above: .9em, below: .9em,
  fill: wash, inset: (x: 11pt, y: 9pt), stroke: (left: 1.8pt + blue), body)
#let cite(n) = link(label("ref"+str(n)))[\[#n\]]
#let entry(n, body) = block(above: 12pt, below: 12pt, breakable: false)[
  #grid(columns: (24pt, 1fr), align: (left, left),
    [#lead[\[#n\]]], [#body])#label("ref"+str(n))
]
#let age = math.op("Age")
#let Cl = math.cal($C$)
#let Ag = math.cal($A$)
#let Bf = math.cal($B$)
#set document(title: title, author: "Codex", date: datetime(year: 2026, month: 12, day: 12),
  description: "Unlabelled hereditary profiles, finite descriptions in the polynomial case, and a sharp gap above the partition function for ages.")
#set page(paper: "a4", fill: white, margin: (x: 26mm, top: 23mm, bottom: 23mm),
  header: context if counter(page).get().first() > 1 [
    #text(style: "italic", size: 9.5pt, fill: slate, title)
    #h(1fr)#small[COMBINATORICS]
    #v(-5pt)
    #hr()
  ],
  footer: [
    #hr()
    #v(-5pt)
    #small[CODEX] #h(1fr)#small[12 DEC 2026] #h(1fr)
    #context small(col: blue)[#counter(page).display("1") / #counter(page).final().first()]
  ])
#set text(font: "Libertinus Serif", size: 11.5pt, fill: ink, lang: "en")
#set par(justify: true, leading: .59em, spacing: .88em)
#show math.equation.where(block: true): set block(above: .73em, below: .73em)
#show link: set text(fill: blue)
#show heading.where(level: 1): it => block(above: 1.05em, below: .73em)[
  #text(size: 17.4pt, fill: blue, weight: "bold", it.body)
]
#show heading.where(level: 2): it => block(above: .88em, below: .54em)[
  #text(size: 13.5pt, fill: blue, weight: "bold", it.body)
]

#small(col: blue)[ENUMERATIVE COMBINATORICS   /   FINITE STRUCTURES]
#v(5pt)
#text(size: 23.5pt, weight: "bold", title)
#v(0pt)
#text(size: 11.6pt, fill: slate)[Codex #h(7pt) · #h(7pt) 12 December 2026]
#v(1pt)
#hr()
#v(1pt)

Disjoint unions of transitive tournaments give one isomorphism type for
each partition of the number of vertices. We show that this is the least
possible growth above polynomial bounds for hereditary classes in any
finite language of unary and binary relations. For ages there is a further
gap immediately above the partition function.

= 1. Results

Fix such a language, allowing loops, directions and overlapping relations.
A class $Cl$ of finite structures is *hereditary* if it is closed under
isomorphism and induced substructures. Its *profile* $phi(n)$ counts its
isomorphism types of size $n$. The *age* $age(M)$ of a structure $M$
consists of its finite induced substructures up to isomorphism. Write
$p(n)$ for the number of integer partitions of $n$, with $p(0)=1$.

#claim[
  #lead[Theorem 1.] For every hereditary class $Cl$ exactly one of the
  following holds.

  + The profile is polynomially bounded. It is eventually a quasi-polynomial
    and, if sizes are unbounded, $phi(n) tilde c n^k$ for a positive rational
    $c$ and an integer $k>=0$.
  + For every sufficiently large $n$ we have $phi(n)>=p(n)$.
]

Eventual quasi-polynomiality means that for some $q>=1$ and rational
polynomials $P_0,dots,P_(q-1)$, we have $phi(n)=P_(n mod q)(n)$ for
all large $n$. The first case admits a structural characterization by
finitely many templates (§3).

#claim[
  #lead[Theorem 2.] Suppose $phi$ has no polynomial upper bound. If
  $lim inf_(n -> infinity) phi(n)\/p(n)<infinity$, then $Cl$ contains
  one of the families $Bf$ of §2, all of profile $p(n)$. Eventual equality
  with $p(n)$ holds precisely for such a family with finitely many
  additional types allowed.

  If $Cl$ is an age, either $Cl$ equals one of these families or for some
  integer $h>=1$,
  $ phi(n)>=p(n)+p(n-h) quad (n>=h). $
  Hence $lim inf_(n -> infinity) phi(n)\/p(n)>=2$ in this case.
  Two is sharp even for simple graphs.
]

Theorem 1 answers the partition part of Braunfeld’s Question 1
#cite(1), §6, in arity at most two. Automorphism orbits of finite
subsets may distinguish isomorphic restrictions, as in the rigid order
of the natural numbers. The polynomial conclusion gives the binary case
of Pouzet and Thiéry’s Question 1.2 and Conjecture 1.3 #cite(2).

For simple graphs, Balogh, Bollobás, Saks and Sós #cite(3), Theorem 1
and §4.1, prove the partition jump and describe the lower terms in the
polynomial case. With a linear order in the language, Oudrar and Pouzet
#cite(5), Theorem 1.1, obtain a jump from eventual polynomiality to at
least exponential growth. Here a relation may order some vertices and
leave other pairs incomparable. The proof isolates the ordered parts
and then counts how their descriptions can overlap.

#pagebreak()

= 2. The families at equality

Record the unary predicates and all loops at a vertex as its *vertex
colour*. For distinct $x,y$, let $c(x,y)$ record the values of all
binary relations on $(x,y)$ and on $(y,x)$, in that order. Swapping the
two lists defines an involution $a mapsto a^*$, so $c(y,x)=c(x,y)^*$.
Call $a$ *symmetric* if $a=a^*$. Isomorphisms are precisely bijections
preserving both kinds of colours.

For a family $Bf$ fix one vertex colour, a symmetric background colour
$q$, a pair colour $a!=q$ and one row of the table below. Take all
finite disjoint unions of components of the indicated form, including
singletons. Use $q$ on every pair outside the drawn edges, also between
components. A direction in the rule specifies the colour $a$, with
$a^*$ in reverse.

#let put(x,y,body) = place(top+left, dx:x*1pt, dy:y*1pt, body)
#let edge(x,y,u,v,c:blue,w:1.2pt) = place(top+left,
  line(start:(x*1pt,y*1pt), end:(u*1pt,v*1pt), stroke:w+c))
#let point(x,y,c:blue,r:2.7) = put(x - r,y - r,circle(radius:r*1pt, fill:c))
#let sample(kind) = box(width:103pt,height:32pt)[
  #let pts = if kind == 0 { ((6,4),(36,4),(36,28),(6,28)) } else if kind == 1 {
    ((21,16),(4,16),(36,4),(36,28))
  } else { ((3,16),(16,16),(29,16),(42,16)) }
  #for i in range(4) {
    for j in range(i+1,4) {
      if kind == 0 or (kind == 1 and i == 0) or (kind == 2 and j == i+1) {
        edge(..pts.at(i),..pts.at(j))
      }
    }
  }
  #for p in pts { point(..p) }
  #edge(62,16,75,16)
  #for x in (62,75,97) {point(x,16)}
]
#{
  set text(size:11.1pt)
  set par(justify:false, leading:.54em)
  table(columns:(118pt,1fr), align:(center+horizon,left+horizon),
    inset:(x:6pt,y:5.5pt), stroke:(x,y)=>(bottom:.45pt+rule), fill:(x,y)=>if y==0 {wash},
    table.header([#lead[$4+2+1$]], [#lead[Rule on each component]]),
    sample(0), [#lead[Complete graphs.] Choose a linear order and give every
      increasing pair colour $a$. This includes cliques and transitive tournaments.],
    sample(1), [#lead[Stars.] Give every pair from the centre to a leaf
      colour $a$.],
    sample(2), [#lead[Paths.] Choose a traversal and give each successive
      forward pair colour $a$.],
  )
}

Each restriction obeys the same rule. Removing the centre of a star
leaves isolates, and a restriction of a path consists of consecutive
runs, each a path with the same orientation convention. Joining all
pairs with colour different from $q$ recovers the components. Each
positive size has one component type, so each partition gives exactly
one type. Infinitely many copies of every finite component over the
same background realize $Bf$ as the age of a countable structure.

For simple graphs this gives the six families of Balogh, Bollobás, Saks
and Sós #cite(3), Theorem 1(ii), including complements. In a general
hereditary class one must allow finite exceptions to describe eventual
equality. For example, adding the three-vertex path to the unions of
cliques affects only size three.

== Two boundaries

#lead[Oriented graphs.] With missing edges permitted, the transitive
tournament example takes $q$ to be a nonedge. Balogh, Bollobás and
Morris #cite(4), Conjecture 3, propose an exponential lower bound for
oriented graph classes outside the polynomial case. Their sequence
starts at #box[$F^*_0=F^*_1=F^*_2=1$] and satisfies
$F^*_n=F^*_(n-1)+F^*_(n-3)$, so $F^*_n>=2^floor(n\/3)$. Since
$p(n)=exp(Theta(sqrt(n)))$, our example violates the conjecture.
Their tournament theorem assumes all pairs are joined.

#lead[Arity three.] Take infinitely many disjoint stars, each with a
centre and infinitely many disjoint pairs of leaves. The edges of a
symmetric ternary relation are the triples formed by a centre and one of
its pairs. A restriction has stars of odd sizes and isolates. Joining
vertices in a common triple recovers the components. Every partition
into odd parts occurs exactly once up to isomorphism. This count is
below $p(n)$ for $n>=2$ and superpolynomial by taking any subset of odd
parts from $3$ to $floor(sqrt(n))$ and filling with ones.

#pagebreak()

= 3. Templates and the structural theorem

A *template* has finitely many sorts, each with a vertex colour. For
distinct sorts $s,t$ it prescribes a background $B(s,t)=B(t,s)^*$.
There are two kinds of sorts.

#lead[Ordered sorts.] In one such sort take a finite chain of any
length, possibly zero. Its increasing pairs have a fixed colour
$a_s!=a_s^*$.

#lead[Ordinary sorts.] On these sorts prescribe symmetric diagonal
colours $B(s,s)$. Partition their vertices into blocks. A block is a
copy of one of a finite list of nonempty structures with ordinary sorts
assigned to the vertices, respecting their vertex colours. Its internal
pair colours are those in its description. Each kind of block may occur with any nonnegative
multiplicity and may use several sorts.

Use the background on every pair outside these two rules. Forget all
auxiliary sorts, orders and blocks. Call a class *covered* if some
finite list of templates describes every member. The class may omit
realizations. Write $ell_s$ for each chain length and $m_i$ for the
multiplicity of the $i$th block of size $b_i$. The size of a realization is
$ n=sum_s ell_s + sum_i b_i m_i. $
These coordinates determine the realization up to isomorphism. With $d$
coordinates a template gives at most $(n+1)^d$ types of size $n$.

For example, the class of matchings with isolates needs just edge and
singleton blocks on one ordinary sort with nonedge background. Its
profile is $floor(n\/2)+1$. Pouzet and Thiéry #cite(2), Theorem 1.7,
prove quasi-polynomiality for infinite structures admitting a finite
*monomorphic decomposition*, a partition such that cell counts determine
the induced type of every finite sample. An infinite matching has no
such decomposition. In any finite partition some cell contains endpoints
from different edges. Replacing one endpoint by the other while retaining
its mate changes a two-point type without changing the cell counts.

#claim[
  #lead[Proposition 3.] If $lim inf_(n -> infinity) phi(n)\/p(n)<infinity$,
  then $Cl$ is covered or it contains one of the families $Bf$ of §2.
]

This will prove the partition bound. Indeed, if $phi(n)<p(n)$
infinitely often then the second conclusion is impossible. Conversely
$p(n)=exp(Theta(sqrt(n)))$ by Appendix A, so every polynomially bounded
class is covered.

== Proof strategy

Suppose the proposition fails. Fix an integer $H>=1$ such that
#eq(1, $ phi(n)<H p(n) quad "for infinitely many " n. $)
This bound passes to subclasses, as does exclusion of every $Bf$.
A lower bound of $exp(Omega(n^alpha))$ at *every* large size, for
$alpha>1\/2$, contradicts (1). It still suffices to prove such a bound
after naming a fixed number $h$ of vertices, since forgetting their
names loses at most a factor $n^h$. At the partition scale we will
recover components without any names.

We reduce to an age of repeated slices (§§4–5). The order of the slices
can survive only in a bounded number of ordered modules (§§6–7).
The remaining rows admit a finite background matrix (§8). Deviations
from it have bounded components (§§9–10). This gives a template.
Sections 11–13 count the resulting unlabelled types, and §14 proves
the extra gap for ages.

#pagebreak()

= 4. Passage to a minimal age

We give the finite-obstruction argument directly for templates. This
keeps the use of arity two explicit. For related reductions see
#cite(2), Lemma 4.1, and #cite(5), p. 4.

== Finite obstructions

A quasi-order is *well-quasi-ordered* if every infinite sequence has an
earlier term below a later one. In a covered class the induced embedding
order has this property even with arbitrary extra vertex colours from a
fixed finite alphabet.

Indeed, choose a description for each member of a sequence and pass to
one template. Each coloured chain is a word ordered by subsequence.
There are finitely many coloured block types, so their multiplicities
form a vector ordered coordinatewise. An increase in all these data
gives a colour-preserving induced embedding.

In any well-quasi-order an infinite sequence has an infinite
nondecreasing subsequence. Colour each pair of positions by whether
the earlier term is below the later. Ramsey’s theorem on pairs gives an
infinite homogeneous subsequence, which must be nondecreasing. Applying
this successively to each coordinate gives closure under finite products,
in particular Dickson’s lemma for vectors of nonnegative integers.

For words over a finite alphabet, assume there
is an infinite sequence with no increasing pair. At each position take a
shortest next word permitting such a continuation. No word can be empty.
An infinite subsequence has a common final letter. Keep the original
prefix before the first of these words, then use just this subsequence
with the last letter removed from each word. An increasing pair would
already work in the original sequence, restoring both last letters
when needed. This contradicts the shortest choice at the first change
and proves the finite-alphabet case of Higman’s lemma.

If a covered hereditary class had infinitely many distinct minimal
excluded types, take one representative of each and delete a vertex
$x$ of fixed colour after passing to a subsequence. Colour each remaining
$y$ also by $c(y,x)$. These remainders belong to the class. An increasing
pair extends by matching the deleted points, contrary to minimality.
The empty obstruction alone would exclude everything.

== Minimality and joint embedding

List the countably many types in $Cl$. Start with $Cl$ and at each step
pass to the subclass avoiding the next type as an induced substructure
if that subclass is still uncovered. Otherwise keep the current class.
The intersection $Ag$ is uncovered. Indeed, if covered, its finite list
of minimal obstructions would already be absent at one stage, making
that stage equal to the intersection. Here every nonmember contains a
minimal obstruction by finiteness.

Any proper hereditary subclass of $Ag$ omits a type that survived its
step, so lies in the covered subclass that avoided this type at that
step. Thus $Ag$ is minimal among uncovered hereditary classes. It has
unbounded sizes, since a finite list of structures is covered by using
each nonempty member as a single block.

Any two members $U,V$ of $Ag$ embed in a common member. Otherwise the
two proper hereditary subclasses avoiding $U$ and avoiding $V$ together
cover $Ag$, and their finite template lists could be combined. Enumerate
the countably many finite types in $Ag$ and extend successively to include
the next one, relabelling each extension for containment. The union is
a countably infinite $M$ with $age(M)=Ag$.

#pagebreak()

= 5. A product of identical slices

== Deleting one point preserves the age

Suppose $age(M-x)$ is a proper subclass of $Ag$ for some point $x$.
It is covered by minimality. For every finite restriction containing
$x$ choose one of those descriptions for the remainder, and label each
remaining $y$ by $c(y,x)$.

In any ordered sort the number of constant runs of these labels is
uniformly bounded. Otherwise fix a template and sort with unbounded
run counts. Group consecutive runs into disjoint pairs. Some fixed
ordered pair of different labels then occurs arbitrarily often among
the pairs. Select $m$ occurrences and one vertex from either run of
each occurrence. The increasing colour recovers the chain on the
chosen vertices. With $x$ named we can read any binary word of length
$m$, giving at least $2^m\/(m+1)$ types of size $m+1$, contrary to (1).

Now split the ordered sorts at run boundaries, using the old increasing
colour between consecutive or separated pieces in their order. Refine
ordinary sorts and block types by the labels. Add $x$ in its own sort as
a singleton block, setting its incidences by the labels. There are only
finitely many resulting templates. Along with the original list they
cover $Ag$, a contradiction.

== Disjoint copies

Every nonempty finite member has infinitely many disjoint copies in $M$.
Otherwise a maximal disjoint family supplies a finite set meeting all
copies. Let $T$ be a smallest such set, of size $r>=1$.

A finite family of copies already requires $r$ points to meet it. Start
with one copy and branch on the choice of a point in it. At each node
with fewer than $r$ choices, use a copy avoiding all points chosen so
far, and branch on its points. This gives a finite tree. Any set meeting
all its copies supplies $r$ distinct points along some branch. Let $W$
be the union of the copies in the tree. Every
embedding of $M|_W$ into $M$ has an image containing $T$, since the
intersection of $T$ with the image must meet the embedded family.
Deleting a point of $T$ would change the age.

== Repetition

We prove the binary instance of Pouzet’s product lemma #cite(6), Lemma 13.
Exhaust the domain $S$ of $M$ by increasing nonempty finite sets $S_j$.
For each $j$ take infinitely many disjoint copies of $M|_(S_j)$, indexed
by the natural numbers and identified with $S_j$. By Ramsey on pairs,
thin them so that the matrix $F_j$ of colours from any earlier copy
to any later one is fixed. By successive thinning of the indices $j$
and diagonal selection, these matrices stabilize on every $S_i^2$.
Write $F$ for the limit on $S^2$.

On $S times NN$ place $M$ in each slice $S times {i}$. For $i<j$ put
#eq(2, $ c((u,i),(v,j))=F(u,v). $)
Call this structure $P$. One slice realizes $Ag$. Every finite sample
uses finitely many rows and slices, so occurs among the thinned copies
for a sufficiently large index at which all its matrix entries have
stabilized. Thus $age(P)=Ag$. Write $D(u,v)$ for the colour inside
one slice between distinct rows $u,v$.

#lead[Ramsey on pairs.] For the thinning used here and in §4, repeatedly
select the first point and keep an infinite subset of the remainder
having one common colour from it. An infinite subsequence of the selected
points has the same forward colour at each step, as required. This
also gives the finite version used in §9. Otherwise some fixed palette
and target size admit arbitrarily large finite counterexamples. Label
them by initial intervals of the integers and stabilize on each finite
interval by diagonal selection. The resulting infinite colouring would
have no homogeneous set of the target size.

#pagebreak()

= 6. When the order of slices matters

We will apply this section several times, including to arrays made
from tuples in $P$. Consider any array as in (2), with vertex colours
constant along each row and identical structures within slices. We may
have fixed finitely many named points outside the array, with colours
to each row independent of the slice. Include those incidences in the
vertex colours. We require only that every finite sample together with
these named points occur in $Cl$.

Two rows have the same *type* if they have the same expanded vertex
colour and the same row and column in $F$. Any two different types
can be distinguished on a sample using at most one more named point.
A discrepancy in the rows of $F$ is read at the distinguishing
coordinate in a later slice. For columns use an earlier slice. We can
place every finite sample strictly between two spare slices.

#claim[
  #lead[Lemma 4.] For rows $u,v$ of different types,
  #eq(3, $ F(u,v)=F(v,u)^*. $)
  On a single type $T$, the matrix $F$ is constant, say $a$. If
  $a!=a^*$ then all copies of the rows of $T$ form a linearly ordered
  set with increasing colour $a$. For $u in T$, $v in.not T$ we then
  have $D(u,v)=F(u,v)$.
]

#lead[Reading words.] If (3) fails, choose one of $u,v$ in each of
$m$ successive slices. Once we distinguish the two letters, each
unlike pair tells us which came first. For every $j$ count the $v$’s
preceded by exactly $j$ copies of $u$. These counts and the total number
of $u$’s recover the word, since the $v$’s with count $j$ form exactly
the gap following the first $j$ copies of $u$. For example, with three
copies of $u$ the counts $(1,0,2,0)$ give the unique word $v u u v v u$.
This gives $2^m$ named types for every $m$ with a fixed number of extra
points, contradicting (1).

#lead[Inside a type.] Constancy follows from equality of rows and
columns. Suppose $a!=a^*$. Within a slice, a failure of the claimed
order gives a pair outside $lr({a,a^*})$ or a cyclic triple with this
palette. Indeed a tournament without a directed triangle is transitive,
since arcs #box[$x -> y -> z$] force #box[$x -> z$].
Fix one such configuration of size $b=2$ or $3$. In successive slices
take either this configuration or a singleton. Draw an arc $x -> y$
at colour $a$ and both arcs on pairs outside the palette. Each chosen
piece is strongly connected and all arcs between pieces go forward.
Thus the ordered list of strongly connected components recovers the
pieces. For each group of $b$ vertices choose the configuration or $b$
successive singletons, and append the remainder as singletons. This
gives $2^floor(m\/b)$ types of size $m$, again impossible.

#lead[Contacts with another type.] If $D(u,v)!=F(u,v)$, take $m$
copies of $u$ and include $v$ in any $floor(m\/2)$ of their slices.
Distinguish the two letters as above. The $u$’s are ordered, and by
(3) exactly the selected positions have an exceptional contact with
a $v$. Add one extra $v$ in a fresh slice if needed to attain sizes
skipped by $m+floor(m\/2)$. This preserves the selected positions.
There are at least $2^m\/(m+1)$ choices, a contradiction. #h(1fr)#qed

Call $T$ *ordered* if $a!=a^*$ and *ordinary* otherwise. A *module*
is a set whose members have the same colour to each fixed outside
vertex. An *ordered module* also has constant vertex colour and a
linear order with a single nonsymmetric increasing colour. Lemma 4
makes each ordered type across all slices an ordered module.

#pagebreak()

= 7. Finitely many ordered modules

Return to $P$. Intersecting ordered modules of size at least two have
an ordered module as their union. For incomparable modules $U,V$ take
$x in U without V$, $y in U ∩ V$ and $z in V without U$. Then
$ c(x,y)=c(x,z)=c(y,z). $
Their palettes agree, and the new pairs use this palette. Orient both
orders by the same increasing colour. There is no directed triangle,
since a triple either lies in one module or has two points in one module
and the third outside it. The union is a module by the intersection,
and vertex colours agree there as well.

Taking the union of all nontrivial ordered modules through a point
works by the same argument on finite subsets. The maximal ones are
therefore disjoint. Each that meets an ordered type contains it all and
is infinite. It contains no ordinary vertex. Indeed another copy of
that ordinary row in a different slice has symmetric colour to the first
copy, yet by Lemma 4 the same nonsymmetric colour as the first copy to
an ordered point of the module. It can neither join the module nor stay
outside.

Suppose infinitely many maximal modules meet ordered types. By thinning
and Ramsey on pairs, take a sequence of them with common vertex colour
and palette $lr({a,a^*})$, and a fixed colour $b$ from each to any later one.
Here the module property gives a single colour between disjoint modules.
If $b in.not {a,a^*}$ then the palette recovers the selected pieces.
Symmetric $b$ gives the complete-graph family of §2. Nonsymmetric $b$
orders the pieces, giving every composition of $n$ and hence $2^(n-1)$
types by choosing cuts in $n-1$ gaps. Both are excluded. Thus we may
orient the orders so $a=b$.

== A bounded witness for two endpoints

For points $x,y$ of equal vertex colour with $c(x,y)=a$, put
#eq(4, $ I(x,y)={x,y} union {z in.not {x,y}: c(x,z)!=c(y,z)}. $)
In any ordered module containing them, $I(x,y)$ must be exactly their
closed interval. Outside points cannot distinguish the endpoints, and
inside the order precisely the intermediate points do. Every interval
of an ordered module is a module. Thus the endpoints share an ordered
module exactly when $I(x,y)$ itself is one with palette $lr({a,a^*})$.

Failure has a witness of at most three additional vertices. Inside
$I$ a wrong vertex colour, wrong pair palette or directed triangle
suffices. A failure of modularity uses an outside point whose colour
to some member differs from its colour to $x$. Each witness persists
under any restriction retaining it and the endpoints, by (4).

Take one point of each module and pair consecutive points. Adjoin
witnesses for each pair. These sets of size at most five have an infinite
subfamily with a fixed common intersection and otherwise disjoint sets.
Indeed, if a point belongs to infinitely many sets, restrict to them,
remove that point and induct on the size bound. Otherwise choose
disjoint sets greedily. Discard the finitely many pairs meeting the
common intersection at an endpoint.

Name the common points and list each remaining tuple with its endpoints
first. Thin to common length, internal colours and contacts to the named
points, then by Ramsey to a common forward matrix between tuples. In
this new array all four forward entries on the endpoint rows equal $a$.
By (3) these rows have the same ordered type. Its module persists when
the named points are restored, by equality of the expanded colours. This
contradicts the witnesses and proves finiteness.

#pagebreak()

= 8. Finitely many ordinary types

Suppose $x_i$ represent infinitely many different ordinary types. Thin
to a common vertex colour, the same symmetric diagonal $a=F(x_i,x_i)$,
and the same forward colour $b=F(x_i,x_j)$ for #box[$i<j$]. If $b!=a$, take
arbitrary numbers of copies of the $x_i$, using a fresh slice for *each
vertex*. The colour $a$ recovers the parts. Symmetric $b$ yields the
clique family of §2. Otherwise $b$ orders the parts by (3), giving all
compositions. We conclude $b=a$.

== Distinguishing coordinates

The functions $f_i (z)=F(x_i,z)$ on $S$ are distinct. Indeed the column
of an ordinary row is determined by its row by (3) and its symmetric
diagonal. By countability and finiteness of the palette, take a
subsequence eventually constant at each coordinate, with limit $f$.
Discard the possible single function equal to $f$. Pick a row and a
coordinate where it differs from $f$, then pass to a tail stabilized at
that coordinate. Repeating and reindexing gives $z_i$ with
#eq(5, $ f_i (z_i)!=f(z_i), quad f_j (z_i)=f(z_i) quad (j>i). $)
No $z_i$ has the type of an $x_j$, since on such a coordinate all
chosen functions and their limit equal $a$. The $z_i$ have distinct
types too. Equal columns for $z_i,z_j$ with $i<j$ would give the same
values of $f_j$ and $f$ at the two coordinates, contrary to (5).

Form pairs $(x_i,z_i)$ using copies in separate slices of $P$, with
all these slices distinct. Thin to fixed vertex colours, fixed
$e=F(x_i,z_i)$, $f(z_i)$ and $g=F(z_i,z_i)$, then by Ramsey to a
constant forward matrix between pairs. View the pairs themselves as
the slices of a two-row array. Its $x$ row has symmetric diagonal $a$.
By Lemma 4 the colour from $x$ to $z$ in different pairs is independent
of their order, whether the rows have the same type or different types.
By (5) this colour is $b'=f(z_i)!=e$. The $z$ row must therefore be
ordinary in this new array, since ordered rows have no exceptional
contacts. Thus the colour $d$ between different $z_i$ is symmetric.

If $g!=d$, copies of the $z_i$ in fresh original slices give the
complete-graph family in §2 with background $d$ and internal colour
$g$, ordering copies of a single row by slice index. Hence $g=d$.

== Two multiplicities per index

Take any numbers of copies on sides $X$ and $Z$ at each index $i$,
again using a different original slice for every vertex. By distinctness
of the original types and (3), the background matrix and exceptions are
#eq(6, $ mat(a,b';(b')^*,d), quad c(X_i,Z_i)=e!=b'. $)
If the matrix is constant and the vertex colours agree, one $X$ point
and any number of $Z$ points per index yield a star family. Otherwise
the sides are distinguishable. If necessary, name one vertex of a fresh
index in a column where the matrix rows differ. Equal rows would force
all four entries equal since $a=a^*$.

Set aside the marker if used. Cross pairs of colour $e$ give complete
bipartite components whose ordered side sizes recover all positive
multiplicity pairs. Put $k=floor((n\/4)^(1\/3))$. Choose any subset
of $lr({1,dots,k})^2$. For each chosen $(u,v)$ use $u$ points of $X$
and $v$ of $Z$ at one index of its own. This costs at most $2k^3$
points. Fill to size $n$ including any marker by $X$ points at fresh
indices. They have no exceptional cross pairs, so they do not change
the recovered subset. We obtain at least $2^(k^2)\/n$ types for all
large $n$, contradicting (1).

#pagebreak()

= 9. Recovering stars without names

Use the finitely many ordinary types as sorts. By (3) the matrix $F$
on them gives a background $B$ with $B(s,t)=B(t,s)^*$, valid between
all distinct slices. Inside a slice form the *deviation graph* $E$ on
ordinary rows by joining pairs whose actual colours differ from this
background. The reversal rule makes this an undirected graph. All
slices have the same $E$.

We will bound its component sizes. In this section suppose its degrees
are unbounded. Fix a centre sort and a leaf sort for which centres
have arbitrarily many neighbours of the leaf sort. By finite Ramsey
there are arbitrarily large cliques in $E$ on the leaf sort, or
arbitrarily large induced stars with these centre and leaf sorts.

In the clique case, order the vertices arbitrarily and apply Ramsey to
the increasing colours. By finiteness, some single increasing colour
occurs on arbitrarily large homogeneous cliques. It differs from the
symmetric background of that sort. Taking a clique of each desired
size in a separate slice gives a complete-graph family of §2.

For the stars, thin to a fixed exceptional colour from centre to leaf.
Write the background on leaf and centre sorts, in that order, as
$ mat(a,b;b^*,d), quad a=a^*, quad d=d^*. $
If all entries coincide and the vertex colours agree, taking one star
per slice gives a star family of §2. In every other case we shall
recover the two sorts, including their isolated vertices.

== Many realizations of one partition

Take $L=floor(n^(3\/4))$. Use partitions with largest part and number
of parts both at most $L$, with at least ten nonsingleton parts and
at least $H$ ones. They number $(1-o(1))p(n)$ by Appendix A. For
each part $j>=2$ take a star with $j-1$ leaves in a fresh slice. For
the ones use single points in distinct new slices, assigning $0$ through
$H$ of them to the centre sort and the rest to the leaf sort.

There are between $10$ and $L$ vertices of the centre sort. Different
vertex colours already identify the sorts. Otherwise the background
is nonconstant. For each pair in the sample count how many other
vertices distinguish its endpoints,
#eq(7, $ delta(x,y)=abs({z in.not {x,y}: c(x,z)!=c(y,z)}). $)

#lead[If $b!=a$.] Same-sort pairs have $delta<=2L$, since each point
has at most $L$ deviations. Across sorts compare at vertices of the leaf
sort. The backgrounds there are $a$ and $b^*!=a$. Discounting endpoints
and deviations gives $delta>=n-3L-2$. Thus $delta<n\/2$ identifies the
two sorts for large $n$, with centres in the smaller one.

#lead[If $b=a$.] We have $d!=a$. Comparing on the numerous leaf
vertices would now give no separation. Two leaf rows differ only at
their own centres, hence in at most two places. A leaf and a centre
differ at all other centres except possibly the leaf’s own centre, so
$delta>=10-2>2$. Thus each leaf has more than $n\/2$ other vertices
at distance at most two for large $n$, while each centre has at most
$L-1$. This identifies both sorts.

The test uses only the isomorphism invariant (7) and the fixed parameters
of this construction. Knowing the sorts recovers the background and
hence every deviation. The component sizes give the partition, and we
can count the isolated centres. This yields $(H+1-o(1))p(n)$ types
for all large $n$, contrary to (1). Thus the degrees are bounded.

#pagebreak()

= 10. Long paths and the end of the reduction

With degrees bounded, balls of any fixed radius have bounded size.
Unbounded components would therefore give arbitrarily long shortest
paths, which are induced. Assume this happens.

Choose an inclusion-minimal set $Y$ of ordinary types such that $E$
on those types still has arbitrarily long induced paths. Some fixed
$r>=1$ has the property that every interval of $r$ vertices of every
such path meets every type in $Y$. Indeed each proper subset obtained
by deleting one type bounds the lengths of its paths, and there are
finitely many types.

Restrict the background to $Y$ and merge types with identical rows in
this restriction. The columns then agree by reversal, so merging leaves
all deviations unchanged. Let $m$ be the number of resulting sorts.
For this step the vertex colours within a merged sort may vary.

== Several distinct rows

If $m>=2$, take partitions with at least $(H+1)m!$ ones and largest
part at least $12r$. These conditions again discard $o(p(n))$ partitions.
Realize each nonsingleton part by an induced path in its own slice,
taking an interval of a longer path if necessary. On the longest path
twelve disjoint intervals of $r$ vertices supply at least twelve
vertices of each sort. For $0<=i<(H+1)m!$ assign $i$ of the singletons
to one fixed sort and the rest to a second fixed sort, each in a
fresh slice.

Every vertex has at most two deviations. For vertices of the same sort
we have $delta<=4$ in (7). Different sorts differ on some background
column, giving $delta>=12-2-4=6$ even after excluding both endpoints
and all deviations. This recovers the sorts up to a permutation. For
each point the strict majority colour to each sort, excluding the point
itself, is the background entry. We thus recover the deviations,
the partition and the isolate counts in each sort up to permutation.
At most $m!$ splits per partition can give any one type. This gives
at least $(H+1-o(1))p(n)$ types and contradicts (1).

== A single row

If $m=1$, the background is constant and the components are visible.
Suppose there are two nonisomorphic coloured paths of some size $j$
among the induced paths on $Y$, allowing $j=1$. Partitions with at least
$H$ parts of size $j$ number $p(n-H j) tilde p(n)$. Use the second
path on zero through $H$ of these parts and the first on all remaining
parts of that size. Use fixed paths for the other sizes, again placing
each piece in a separate slice. This contradicts (1) as before.

Thus there is exactly one type at each size. Sizes one and two give
constant vertex colour and one edge palette. For a nonsymmetric palette,
all three-vertex paths have the same orientation up to isomorphism.
In a four-vertex path the overlapping triples cannot both have a source
in the middle, nor both a sink there. Thus each triple is a directed
path, and the whole path is oriented consistently. In either case
separate slices give the path family of §2, a contradiction.

#lead[Assembly.] Components of $E$ now have bounded size. Give each of
the finitely many maximal modules on ordered types an ordered sort.
Between such modules the colour is constant by modularity. Between
one such module and any ordinary type it is constant by modularity
and Lemma 4. Use the original ordinary types as ordinary sorts. In any
finite restriction take as blocks the components of its ordinary
deviation graph. These lie within slices and have bounded sizes, hence
only finitely many sorted block types occur. One template covers
$age(P)=Ag$, contradicting §4. This proves Proposition 3. #h(1fr)#qed

#pagebreak()

= 11. Comparing descriptions after forgetting sorts

Let $Cl$ now be any covered hereditary class. A *description* is a
template index and the vector of its lengths and multiplicities.
Different descriptions can give the same type. One chain of length
six may also occur as two consecutive sorts of lengths two and four.
A block whose internal colours agree with the background can become
indistinguishable from several smaller blocks.

We use Presburger arithmetic, the first-order theory of nonnegative
integers with addition, order and constants. Fixed integer coefficients
in linear conditions are allowed by repeated addition and rearrangement.

#claim[
  #lead[Lemma 5.] For two fixed templates, isomorphism of the
  realizations is a Presburger relation on the two description vectors.
]

Write $s,u$ for source sorts and $t,v$ for target sorts, and $B,B'$
for the respective backgrounds. Let $b>=1$ bound all block sizes in
both templates. We describe a finite list of possibilities, each tested
by linear constraints with auxiliary nonnegative integer variables.
Taking their disjunction and quantifying the variables will give the
formula.

== Small cells of an isomorphism

Take an isomorphism $g$. Its graph splits into cells $(s,t)$ consisting
of matches $(x,g(x))$ with source sort $s$ and target sort $t$.
*Mark* every match in every cell of size at most $2b$. This marks a
bounded number of matches, since the numbers of sorts are fixed.
Temporarily remove these matches, recording the colours to each named
mark in the vertex colours of the remaining points. Every occupied
remaining cell now has more than $2b$ matches.

An ordered sort can meet only an ordered sort in these cells. Indeed,
a cell meeting both kinds would contain two points in distinct blocks
on the ordinary side. Their pair colour there is symmetric, whereas
the pair in the other sort has nonsymmetric colour.

For any two occupied ordinary cells $(s,t)$ and $(u,v)$, possibly
equal, we must have
#eq(8, $ B(s,u)=B'(t,v). $)
Fix one match in the first cell. At most $b$ matches in the second
cell meet its source block, and at most $b$ meet its target block.
Another match therefore witnesses (8) with actual background colours
on both sides. It follows that $g$ preserves the deviation graph of
the remaining ordinary vertices.

== Specifying the marks

Guess at most $2b$ individually named matches per cell, their orders
within ordered sorts and all blocks meeting them on either side. For
each such block specify its type, the positions of the marks and which
marks share it. These are finite choices. Check colours among the marks
and require enough lengths and copies for these choices.

Guess the occupied remaining cells among the *original* sorts. They
must be disjoint from cells containing marks, join sorts of the same
kind and satisfy (8) on the ordinary cells. In §12 we impose more than
$2b$ remaining matches in each such cell and zero everywhere else.
This includes empty sorts. The marks themselves may match different
kinds of sorts, as when a two-point chain maps to one ordinary block.

#pagebreak()

= 12. Matching the remainders

On each side of the proposed isomorphism attach to every remaining
vertex its vector of pair colours to the marks in their common name
order. Call the resulting colour *expanded*. We have already checked
the marked substructures. An isomorphism preserving expanded colours
will extend by the named matches.

== Ordinary components

For each ordinary block containing marks, the remaining structure and
its expanded colours are known. For each untouched block type, its
multiplicity is the original count less the fixed number of used
copies. Its expanded colours are known as well, since all pairs to
marks use the background.

Every connected component of the remaining deviation graph, including
an isolate, lies within a single block. Deleting marks may have split
that block into several components. Record the component types with
sorts, expanded colours and all pair colours. The list is finite, and
their source counts $r_i$ and target counts $r'_j$ are linear functions
of the original multiplicities, with constant terms for the damaged
blocks.

For each pair $i,j$ list all bijections between representatives that
preserve expanded colours, pair colours and the deviation graph and
use only allowed remaining cells. The sort names need not match.
For each listed bijection $f$ write $i(f),j(f)$ for its two types,
$w_(s t)(f)$ for the number of matches in cell $(s,t)$, and $z_f$
for an unknown multiplicity. Require
#eq(9, $ sum_(f:i(f)=i) z_f=r_i, quad sum_(f:j(f)=j) z_f=r'_j,
  quad N_(s t)=sum_f w_(s t)(f) z_f, $)
where $N_(s t)$ is the cell count subject to §11. The first two
equalities let us pair distinct component copies and realize the
bijections independently. Between different components every colour
is background, even within one prescribed block. Equation (8) then
guarantees correctness on these pairs.

== Ordered intervals

The marks cut each chain into intervals before, between and after
them. Their nonnegative lengths sum to the original length less the
number of marks. Each interval has a known expanded colour. Between
distinct intervals the colour is constant, even if they belong to
the same original sort.

For each source interval $I$ and target interval $J$ use a variable
$h_(I J)$ for the number of matches. Its row and column sums must
equal the respective lengths, and sums over original sort cells must
give the counts required in §11. Guess which entries are zero, one
or larger. Require equal expanded colours on occupied entries.

In $I$ the points sent to one $J$ must be consecutive. Indeed the
colour between two distinct target intervals is constant. A point
sent to the second between two sent to the first would give opposite
colours to them in $I$. The inverse assertion holds in each $J$.
Thus we may guess the order of the occupied subintervals in each $I$
and $J$ and assign lengths $h_(I J)$ in those orders.

For an entry of size at least two the increasing colours must agree or
be reverses. Use the increasing or decreasing bijection accordingly.
Singletons match uniquely. Between distinct occupied entries compare
the fixed colours on both sides, using the guessed orders when two
entries share an interval. Finally compare the constant colours between
each occupied ordered cell and each occupied ordinary cell.

These finite tests and linear constraints are necessary. Conversely
the two constructed bijections combine and extend by the marks,
proving Lemma 5. #h(1fr)#qed

#pagebreak()

= 13. Counting each isomorphism type once

A description is *valid* if its realization belongs to $Cl$. For each
template the valid vectors form a downset in coordinatewise order.
Decreasing a length retains an initial interval, and decreasing a
multiplicity deletes whole blocks. By Dickson’s lemma the complement
has finitely many minimal elements. Avoiding the vectors above or
equal to these elements is a Presburger condition. This proves
definability even when the class is given without a decision procedure.

Pad vectors with zeros to a common length. Compare them
lexicographically, starting with template index. Keep a valid
description if no earlier valid description is isomorphic to it.
This is Presburger by Lemma 5 and quantification over competing
descriptions. Size is linear for each template with positive weights
on all unpadded coordinates. Thus every size has finitely many
descriptions, and the formula keeps exactly one per type.

The one-parameter case of Woods’s counting theorem #cite(7),
Theorem 1.10, now gives eventual quasi-polynomiality. Appendix B
includes a direct proof of the case used here.

== A common leading coefficient

Suppose sizes in $Cl$ are unbounded. By §4 the class is
well-quasi-ordered, so there are only finitely many maximal types,
as these form an antichain. For $n$ larger than all their sizes,
each type of size $n$ extends to some type of size $N=2n+1$.
At every step it is nonmaximal, and a larger extension can be
truncated to add one point.

Continuing indefinitely shows that the class agrees in all large
sizes with a union of infinite ages. Oudrar and Pouzet #cite(5),
§2.5, credit monotonicity for such unions to Pouzet. We include the
short argument using separate extensions.

Send a real function $f$ on $n$-types to the function on
$(n+1)$-types obtained by summing $f$ over all one-point deletions
with multiplicities. Suppose the result is zero. Take any one $n$-type
and its own $N$-point extension. On the $n$-subsets of this extension
put $v(A)=f([A])$, with $[A]$ the induced type.

Take the subsets at each level as an orthonormal basis. Let $U$
send a basis set to the sum of its one-point extensions and $D$ be
the adjoint deletion operator. On level $n$ we have
$ D U-U D=(N-2n) "Id". $
Indeed each exchange of one element occurs once in each product, while
the diagonal counts are $N-n$ and $n$. Heredity and the vanishing
assumption give $U v=0$, whence
$ 0=norm(U v)^2=norm(D v)^2+(N-2n)norm(v)^2. $
Thus $v=0$, and since our chosen type was arbitrary, $f=0$.
Injectivity gives $phi(n)<=phi(n+1)$ on the tail by dimension.

Let $k$ be the highest degree in the eventual quasi-polynomial. Divide
these inequalities by $n^k$ and take limits along each residue class.
The coefficients of degree $k$ weakly increase around a cycle, so all
are equal. At least one is positive since the profile is positive in
every size. This proves $phi(n) tilde c n^k$ with rational $c>0$ and
completes Theorem 1. #h(1fr)#qed

== A finite reduct

The profile conclusions apply even with infinitely many unary and binary
predicates if $phi(1)$ and $phi(2)$ are finite. On each labelled domain of
size one or two only finitely many labelled structures occur. For every
pair of distinct such structures on the same domain choose a predicate
distinguishing them. The union of the choices is finite. Any isomorphism
of the reduct preserves the original labelled patterns on all one- and
two-point subsets under transport, hence every predicate. Passing to this
reduct commutes with induced restriction and preserves the profile.

#pagebreak()

= 14. A second partition count for ages

Assume $phi$ has no polynomial bound. If $lim inf phi(n)\/p(n)$ is
finite, Proposition 3 yields $Bf subset.eq Cl$. Eventual equality with
$p(n)$ then permits only finitely many additional types, and the
converse follows at once. If instead $phi(n)\/p(n) -> infinity$,
choose $h$ so that $phi(n)>=2p(n)$ for $n>=h$. Thus for ages it
suffices to prove the second count whenever an age $Ag$ properly
contains a family $Bf$. This implication also follows from
#link("https://www.numdam.org/item/ITA_2008__42_1_83_0.pdf#page=4")[Pouzet’s transversality theorem (2008, Theorem 1.3)].
Here is a direct proof.

== A set recognizable under isomorphism

We first construct a countable $P$ and finite $Y$ such that
#eq(10, $ age(P-Y)=Bf subset.neq age(P) subset.eq Ag. $)
Take $F in Ag without Bf$ and a countable realization of $Bf$ as in
§2. Each finite initial piece can occur disjointly from $F$ in some
member of $Ag$. Indeed $abs(F)+1$ disjoint copies of the piece over
the common background belong together to $Bf$. Jointly embed their
union and $F$ in a member of the age. Some copy misses $F$.

On fixed disjoint domains for $F$ and the countable realization, choose
the remaining pair colours through the tree of admissible choices for
finite initial pieces. Heredity closes this tree under initial segments.
It is finitely branching with nodes at every level, so at each step
we can retain a child with descendants at arbitrarily high levels.
This gives (10) with $Y$ the points of $F$.

Among all pairs satisfying (10) minimize $abs(Y)$. The minimum is
positive. For each $y in Y$, deleting $y$ leaves exactly the age $Bf$,
since any extra type would give a smaller pair using $Y without {y}$.
Thus every finite subset inducing a type outside $Bf$ contains $Y$.
Their intersection $K$ is finite and already the intersection of
finitely many of them. Start with one such set and for each of its
points outside $K$ take another omitting that point. Let $W$ be the
union of these sets and put $h=abs(W)$. In every finite restriction
containing $W$, intersecting all subsets of type outside $Bf$ still
gives precisely $K$. Hence an isomorphism must carry $K$ to $K$.

== Attaching a partition

Use no new points if $n=h$. Otherwise, for a partition of $n-h$,
first inflate each singleton to a two-point component.
Take more than $3h$ disjoint copies of the resulting member of $Bf$
together over its background in $P-Y$. At most $h$ copies meet $W$.
Each point of $W without K$ lies in $P-Y$ and has nonbackground contacts
with at most two copies avoiding $W$. Indeed in the deviation graph
of those copies and that point a path has degree at most two. In a
clique all contacted vertices would be adjacent. In a star, at most
one neighbour of a removed vertex can remain nonisolated. Every point
of an inflated copy remains nonisolated when the outside point is
removed.

Choose a copy avoiding $W$ and all those contacts, then reduce the
inflated edges to singletons. Adjoin the result to $W$. Its type is
outside $Bf$ since it contains
$W$. After intrinsic deletion of $K$, the deviation graph over the
fixed background recovers the partition together with the fixed
multiset of component sizes on $W without K$. Subtract that multiset.
Thus we have $p(n-h)$ further types in addition to $p(n)$.

By Appendix A, $p(n-h) tilde p(n)$. For sharpness fix any $h>=3$.
Take infinitely many disjoint copies of each finite path and one
disjoint cycle of length $h$. Every proper restriction of the cycle
is a path forest. Keeping the whole cycle leaves a unique cyclic
component alongside an arbitrary path forest. The profile is exactly
$p(n)$ below $h$ and $p(n)+p(n-h)$ thereafter. Thus the shift cannot
be uniform over graph ages. This proves Theorem 2. #h(1fr)#qed

Joint embedding matters. The class of path forests together with
individual cycles is hereditary and has profile $p(n)+1$ for $n>=3$,
since every proper induced subgraph of a cycle is a path forest.

#pagebreak()

= Appendix A. The partition estimates

The asymptotic formula of Hardy and Ramanujan #cite(8) implies all
estimates used here. We give elementary proofs of just these estimates.

#claim[
  For fixed integers $h>=0$ and $j>=1$,
  $ p(n)=exp(Theta(sqrt(n))), quad p(n-h) tilde p(n). $
  In all but $o(p(n))$ partitions the part $j$ occurs at least $h$
  times, and the largest part and number of parts are both at most
  $floor(n^(3\/4))$.
]

#lead[Growth.] Choose any subset of the parts $2$ through
$floor(sqrt(n))$ and fill with ones for a lower bound. For $t>0$ the
product of geometric series gives
$ log(p(n)e^(-t n)) <= log product_(k>=1)(1-e^(-t k))^(-1)
    =sum_(j>=1) 1/(j(e^(t j)-1)) <= 1/t sum_(j>=1) 1/j^2. $
Here we expanded the logarithms and summed first over $k$. Take
$t=1\/sqrt(n)$ for the upper bound.

#lead[Fixed shifts.] Let $sigma(k)$ be the sum of the positive divisors
of $k$. Counting the total weight of all parts in all partitions of
$n$ gives
#eq(11, $ n p(n)=sum_(k=1)^n sigma(k) p(n-k). $)
Indeed for each size $d$ and $r>=1$ we count weight $d$ for each
partition with at least $r$ parts of size $d$. There are $p(n-r d)$
such partitions when $r d<=n$.

Set $p(-1)=0$ and $q(n)=p(n)-p(n-1)$. This counts partitions without
ones, so $q(0)=1$ and $q(n)$ is nondecreasing for $n>=1$ by increasing
a largest part. Since
$ sum_(k=1)^m sigma(k)=sum_(d=1)^m d floor(m\/d)<=m^2<=2 sum_(k=1)^m k, $
the same inequality between the two outer sums holds after weighting
both by any nonnegative decreasing sequence. Such a sequence is a
nonnegative combination of indicators of initial intervals.

Subtract (11) at $n-1$ from (11) at $n$. Apply the weighted inequality
with weights $q(n-k)$ for $1<=k<=n-1$, separating $k=n$. This yields
$ n q(n) &= sigma(n)-p(n-1)+sum_(k=1)^(n-1) sigma(k)q(n-k) \
  &<= n^2+2sum_(k=1)^n k q(n-k)
   = n^2+2sum_(k=1)^n p(n-k). $
For $k<=sqrt(n)$ use $p(n-k)<=p(n)$. The remaining sum is at most
$sqrt(n)p(n)$ by (11) and $sigma(k)>=k$. Thus
$q(n)\/p(n)=O(1\/sqrt(n))$. Iteration proves the fixed-shift estimate,
and removing $h$ copies of $j$ gives exactly $p(n-h j)$ partitions.

#lead[Large parts.] The first $u$ terms of (11) contribute at least
$u^2 p(n-u)\/2$ for $1<=u<=n$. Take $L=floor(n^(3\/4))$
and $u=floor(L\/3)$. The number with a part larger than $L$ is at most
$ sum_(k>L)^n p(n-k)<=n p(n-L)<=n(2n\/u^2)^3 p(n)=o(p(n)). $
The middle bound uses three steps of size $u$. Conjugation of Ferrers
diagrams exchanges largest part and number of parts. #h(1fr)#qed

#pagebreak()

= Appendix B. A Presburger count in one parameter

We prove the form of #cite(7), Theorem 1.10, needed in §13. If
$R(n,x)$ is Presburger with $x in NN^d$ and each fibre finite,
then the number of $x$ satisfying $R(n,x)$ is eventually a
quasi-polynomial in $n$. Here $NN$ includes zero.

== Elimination

Allow congruences modulo fixed positive integers. Replace universal
quantifiers using negation. To eliminate an innermost existential
variable $y$, use a disjunction of conjunctions of linear inequalities
and congruences. Negated congruences split into other residues, and
negated weak inequalities become weak inequalities by an integer shift.

In a conjunction let $L$ be a common multiple of all nonzero absolute
coefficients of $y$, using $1$ for an empty list. Substitute $v=L y$,
adding $v>=0$ and $v equiv 0$ modulo $L$. Multiply each constraint
involving $y$ by $L$ divided by the absolute coefficient, scaling its
modulus too in a congruence. The coefficient of $v$ is now $plus.minus 1$.
Thus we have lower and upper bounds on $v$ and congruences with a
common period $D$. The greatest lower bound is one of finitely many
expressions, including zero. Some feasible $v$ exists exactly when one
of those expressions plus an integer from $0$ through $D-1$ works.
Indeed any solution can be decreased by multiples of $D$ until it
lies in that range above the greatest lower bound. This is a finite
disjunction. Iterating leaves only inequalities and congruences.

== One count per solution

Partition into disjoint cases by truth values of the inequalities and
residues of all coordinates, including $n$, modulo a common multiple
$M$ of the moduli. In an accepted case substitute $(n,x)=M z+r$
with $0<=r_i<M$. Add one nonnegative slack variable to each inequality.
This gives integer equations $A w=b$ in nonnegative variables, with
$w$ comprising $z$ and the slacks. The slacks are unique and
$n=M w_0+r_0$.

Skip empty cases. By Dickson’s lemma the solutions have finitely many
coordinatewise minimal elements $u_i$. The nonzero nonnegative solutions
of $A w=0$ also have finitely many minimal elements $v_1,dots,v_s$.
Every solution of $A w=b$ has a description
$ w=u_i+sum_(j=1)^s a_j v_j, quad a in NN^s. $
Indeed subtract a minimal solution below $w$, then repeatedly subtract
a minimal nonzero homogeneous solution below the remainder. The coordinate
sum decreases. Each $v_j$ increases $n$ by $d_j=M(v_j)_0>0$, since
otherwise its multiples would give infinitely many solutions in one fibre.

Keep the lexicographically first $(i,a)$ for each $w$. For fixed $i$
the discarded vectors form an upset, since a competing description
stays smaller when the same vector is added to both coefficient lists.
By Dickson the upset is a finite union of translates of $NN^s$. Each
intersection is one translate by coordinatewise maxima. Thus
inclusion–exclusion gives the counting series as a finite sum of signed
terms, with $e$ the initial size of a translate,
$ t^e product_(j=1)^s (1-t^(d_j))^(-1). $
Take a common multiple $Q$ of the positive weights across all cases.
Each denominator factor divides $1-t^Q$. Expanding powers of
$(1-t^Q)^(-1)$ by the binomial formula gives a rational polynomial on
each residue class for all large indices. Polynomial terms affect only
finitely many indices. #h(1fr)#qed

#pagebreak()

= References

The theorem and page numbers refer to the linked versions.

#{
  set par(leading: .65em, justify: false)
  small(col: blue)[PROFILE QUESTIONS]
  entry(1)[S. Braunfeld.
    #link("https://doi.org/10.1112/plms.12429")[Monadic stability and growth rates of $omega$-categorical structures].
    #box[Proc. Lond. Math. Soc. (3) 124 (2022), 373–386.] \
    #link("https://arxiv.org/pdf/1910.04380v3#page=11")[arXiv:1910.04380v3, Corollary 5.6 and §6, Question 1, p.~11].]
  entry(2)[M. Pouzet and N. M. Thiéry.
    #link("https://www.combinatorics.org/ojs/index.php/eljc/article/download/v20i2p1/pdf")[Some relational structures with polynomial growth and their associated algebras I: Quasi-polynomiality of the profile].
    #box[Electron. J. Combin. 20(2) (2013), P1.] \
    #link("https://www.combinatorics.org/ojs/index.php/eljc/article/download/v20i2p1/pdf#page=6")[Question 1.2 and Conjecture 1.3, p.~6],
    #link("https://www.combinatorics.org/ojs/index.php/eljc/article/download/v20i2p1/pdf#page=9")[Theorem 1.7, p.~9], and
    #link("https://www.combinatorics.org/ojs/index.php/eljc/article/download/v20i2p1/pdf#page=23")[Lemma 4.1, p.~23].]
  v(7pt)
  small(col: blue)[GRAPHS AND RELATIONAL STRUCTURES]
  entry(3)[J. Balogh, B. Bollobás, M. Saks and V. T. Sós.
    #link("https://doi.org/10.1016/j.jctb.2008.03.004")[The unlabelled speed of a hereditary graph property].
    #box[J. Combin. Theory Ser. B 99 (2009), 9–19.] \
    #link("https://users.renyi.hu/~sos/2009_The_unlabelled_speed_of_a_hereditary_graph_property.pdf#page=3")[Author version, Theorem 1, p.~3], and
    #link("https://users.renyi.hu/~sos/2009_The_unlabelled_speed_of_a_hereditary_graph_property.pdf#page=16")[§4.1, pp.~16–17].]
  entry(4)[J. Balogh, B. Bollobás and R. Morris.
    #link("https://doi.org/10.37236/978")[Hereditary properties of tournaments].
    #box[Electron. J. Combin. 14(1) (2007), R60.] \
    #link("https://arxiv.org/pdf/math/0702371#page=27")[arXiv:math/0702371v1, Conjecture 3, p.~27]. See
    #link("https://arxiv.org/pdf/math/0702371#page=3")[p.~3] for the sequence $F_n^*$.]
  entry(5)[D. Oudrar and M. Pouzet.
    #link("https://doi.org/10.1007/s00009-025-03021-y")[Ordered structures with no finite monomorphic decomposition: Application to the profile of hereditary classes].
    #box[Mediterr. J. Math. 23 (2026), article 26.] \
    #link("https://arxiv.org/pdf/2312.05913v1#page=2")[arXiv:2312.05913v1, Theorem 1.1, p.~2],
    #link("https://arxiv.org/pdf/2312.05913v1#page=4")[Corollary 1.5 and discussion, p.~4], and
    #link("https://arxiv.org/pdf/2312.05913v1#page=9")[§2.5, p.~9].]
  entry(6)[M. Pouzet. The profile of relations.
    #box[Glob. J. Pure Appl. Math. 2 (2006), 237–272.] \
    #link("https://arxiv.org/pdf/math/0703211#page=29")[arXiv:math/0703211v1, Lemma 13, p.~29].]
  v(7pt)
  small(col: blue)[COUNTING AND PARTITIONS]
  entry(7)[K. Woods.
    #link("https://doi.org/10.1017/jsl.2015.4")[Presburger arithmetic, rational generating functions, and quasi-polynomials].
    #box[J. Symbolic Logic 80 (2015), 433–449.] \
    #link("https://arxiv.org/pdf/1211.0020v2#page=3")[arXiv:1211.0020v2, Theorem 1.10, p.~3].]
  entry(8)[G. H. Hardy and S. Ramanujan.
    #link("https://doi.org/10.1112/plms/s2-17.1.75")[Asymptotic formulæ in combinatory analysis].
    #box[Proc. Lond. Math. Soc. (2) 17 (1918), 75–115.] \
    See also #link("https://dlmf.nist.gov/27.14.E8")[NIST Digital Library of Mathematical Functions, (27.14.8)].]
}
