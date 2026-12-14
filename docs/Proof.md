# Proof map

[`WhiteheadDirect.whitehead`](../WhiteheadDirect/Whitehead.lean#L44-L50)
applies to a subcomplex $K$ of a Hausdorff aspherical CW complex $L$ of
dimension at most two. It gives [asphericity](../CyclicTowers/Topology.lean#L512-L513)
of $K$ and [local indicability](../CyclicTowers/Topology.lean#L388-L389) of
the kernel of $\pi_1(K,x) \to \pi_1(L,x)$ at every basepoint $x$.
Both conclusions follow from one theorem about maps into subcomplexes of
contractible spaces.

## The finite-source theorem

Let $B$ be a subcomplex of a contractible CW complex $E$ and let $A$ be a
finite connected CW complex. Assume both $A$ and $E$ are Hausdorff and
have dimension at most two. If $\pi_1(A,a)$ has no infinite cyclic
quotient, [`directTheorem`](../WhiteheadDirect/Whitehead.lean#L20-L21)
says that [every map](../WhiteheadDirect/ConseqCore.lean#L35-L42)
$A \to B$ is nullhomotopic.

[`theoremA`](../WhiteheadDirect/Whitehead.lean#L24-L34) uses the hypothesis

$$
\mathbb{Q} \otimes_{\mathbb{Z}} \pi_1(A,a)_{\mathrm{ab}} = 0.
$$

[`no_epi_of_rational`](../WhiteheadDirect/Rational.lean#L73-L81)
shows that this rules out a surjection onto $\mathbb{Z}$.

## Contractible subcomplexes

The target of a reduced map has one vertex. Its letters are the unoriented
edges, and a face is supported on the letters occurring in its attaching
word. By [independence of the boundary columns](../WhiteheadDirect/Balance.lean#L248-L266),
any family of faces uses at least as many letters as there are faces.
In the case of equality, the corresponding subcomplex is contractible.

Here is where group equations enter. For a system with identity exponent
matrix, [coefficient injectivity](../IdentitySystem/Main.lean#L43-L46)
follows from the [closed-diagram argument](../IdentitySystem/Main.lean#L26-L38)
and its [phase estimate](../IdentitySystem/OperatorShift.lean#L83).
[Applying this result](../WhiteheadDirect/IdentityBridge.lean#L28-L37)
to the remaining equations shows that the
[balanced presentation](../WhiteheadDirect/Balance.lean#L277)
has trivial group and invertible integral boundary. These two properties
give [contractibility](../WhiteheadDirect/Subrose.lean#L146-L151).

## Reductions and minimality

Suppose an essential map exists. A
[relative simplicial replacement](../WhiteheadDirect/ReplaceCW.lean#L109)
and a [finite nerve](../WhiteheadDirect/SimplicialNormal.lean#L37-L53)
give a reduced polygonal map. Compactness is needed only for the source.
The map to the new source is [surjective on fundamental groups](../WhiteheadDirect/SimplicialNormal.lean#L55-L63),
so the new source still has no infinite cyclic quotient.

Choose a [minimal counterexample](../WhiteheadDirect/MarkedMinimal.lean#L18-L26)
$f\colon X\to Y$. If face $j$ has $k_j$ preimages, retain it at levels
$1,\ldots,k_j$. At each level retain the letters that occur in the
remaining words. [Compare the levels](../WhiteheadDirect/Complexity.lean#L88-L100)
from the highest down. First minimize total word length, then maximize
the number of distinct letters at that level.

## Turn graphs

A dart is an oriented end of an edge. At level $d$, the graph
$\Gamma_d$ has the target darts of that level as vertices.
Each [turn](../CyclicTowers/Counting.lean#L126-L131) between consecutive
letters in a cyclic word joins the corresponding darts.

* [Collapse a balanced support](../WhiteheadDirect/PolygonalRules.lean#L36-L51)
  in the target and each component of its preimage in the source.
  This would shorten the words at the highest affected level. Hence
  every nonempty family of faces uses strictly more letters than faces.
* For a [Whitehead move](../WhiteheadDirect/PivotMove.lean#L33), split the
  target vertex and insert a new edge at crossing turns. A
  [single argument](../WhiteheadDirect/PivotSquare.lean#L30) checks both
  projections on each target disk by choosing one of its preimages.
  Then collapse
  the pivot edge and [each component above it](../WhiteheadDirect/GraphDrop.lean#L24-L33).
  Minimality [excludes a reducing partition](../WhiteheadDirect/PolygonalRules.lean#L55-L59).
  A singleton partition rules out [loops](../WhiteheadDirect/PolygonalRules.lean#L73).
  The same argument puts [opposite darts in the same component](../CyclicTowers/Cut.lean#L66)
  and rules out [cut vertices](../CyclicTowers/Cut.lean#L82).

## A simultaneous order

Choose [one order](../CyclicTowers/Bipolar.lean#L422) of the target darts
for all levels. In every component of every $\Gamma_d$, each dart except
the first and last has both an earlier and a later neighbour. Write $I_d$
for these internal darts and $F_d$ for the number of faces at level $d$.
The strict support bound in each component gives
[$|I_d|\ge 2F_d$](../CyclicTowers/Counting.lean#L266-L270).

## Counting darts

Let $P$ be the [union of the closed faces](../CyclicTowers/Counting.lean#L141-L154)
of $X$, with $V$ vertices, $E$ edges and $F$ faces. Two darts meeting at
a corner are partners. A dart is marked if it has partners with both
earlier and later labels.

* At each vertex of $P$, darts with the earliest and latest labels are
  [unmarked](../CyclicTowers/Counting.lean#L343-L364). These labels are distinct
  because every vertex occurs at a corner and the turn graph has no loops.
* For $i\in I_d$, [split its letter](../WhiteheadDirect/Split.lean#L69)
  according to whether the other dart of the turn comes before or after $i$.
  Each source edge with both kinds of passage contributes one bigon.
  Fewer than $d$ such bigons would improve the profile. Thus
  [at least $d$ marked darts](../CyclicTowers/Counting.lean#L385-L389)
  carry label $i$.

A face with $k_j$ preimages occurs at exactly $k_j$ levels. Summing
[over the levels and labels](../CyclicTowers/Counting.lean#L424-L463) gives

$$
2F=\sum_{d\ge 1}2F_d\le\sum_{d\ge 1}|I_d|
\le \#\{\text{marked darts of }P\}\le 2E-2V.
$$

On the other hand, [extend edge weights by zero](../WhiteheadDirect/CellRank.lean#L101)
from $P$ to $X$. If all face periods vanish, the weights on $X$ come
from a [vertex potential](../WhiteheadDirect/CellEuler.lean#L43-L54).
Restricting the potential to $P$ gives the strict
[Euler inequality](../WhiteheadDirect/CellEuler.lean#L59)
$V-E+F>0$. This contradicts the dart count and
[proves the map theorem](../WhiteheadDirect/PolygonalComplete.lean#L18-L23).

## Passing to an aspherical ambient complex

1. Apply the map theorem to the [two-sphere](../WhiteheadDirect/ConseqCube.lean#L145-L156)
   to get $\pi_2(B,b)=0$. A [pointed contractible cover](../WhiteheadDirect/Consequences.lean#L61-L98)
   then gives vanishing of every higher homotopy group.
2. Apply it to [finite presentation spaces](../WhiteheadDirect/Main.lean#L32-L47)
   with invertible rational boundary. These are built by
   [attaching disks to a one-vertex graph](../WhiteheadDirect/WordRose.lean#L42).
   The resulting
   [triviality of homomorphisms](../WhiteheadDirect/ConseqSpaces.lean#L125-L143)
   gives [local indicability](../CyclicTowers/Indicability.lean#L174-L185)
   of $\pi_1(B,b)$. This completes [`corollaryB`](../WhiteheadDirect/Whitehead.lean#L37-L41).
3. For $x \in K \subseteq L$, choose a pointed contractible cover over
   the component of $x$ in $L$. Apply the two conclusions to the
   [preimage of $K$](../WhiteheadDirect/ConseqCore.lean#L91).
   Higher homotopy groups [descend along the covering](../WhiteheadDirect/Consequences.lean#L130-L140),
   and the fundamental group upstairs [identifies with the inclusion kernel](../CyclicTowers/Topology.lean#L376-L380).
   [`DirectTheorem.whitehead_of_spaces`](../WhiteheadDirect/ConseqSpaces.lean#L145)
   combines the results point by point, allowing both $K$ and $L$ to be disconnected.
