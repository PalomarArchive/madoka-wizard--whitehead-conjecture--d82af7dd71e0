# Proof map

[`WhiteheadDirect.whitehead`](../WhiteheadDirect/Whitehead.lean#L40-L46)
applies to a subcomplex $K$ of a Hausdorff aspherical CW complex $L$ of
dimension at most two. It gives [asphericity](../CyclicTowers/Topology.lean#L509-L510)
of $K$ and [local indicability](../CyclicTowers/Topology.lean#L385-L386) of
the kernel of $\pi_1(K,x) \to \pi_1(L,x)$ at every basepoint $x$.
Both conclusions follow from one theorem about maps into subcomplexes of
contractible spaces.

## The finite-source theorem

Let $B$ be a subcomplex of a contractible CW complex $E$ and let $A$ be a
finite connected CW complex. Assume both $A$ and $E$ are Hausdorff and
have dimension at most two. If $\pi_1(A,a)$ has no infinite cyclic
quotient, [`directTheorem`](../WhiteheadDirect/Whitehead.lean#L16-L17)
says that [every map](../WhiteheadDirect/ConseqCore.lean#L19-L26)
$A \to B$ is nullhomotopic.

[`theoremA`](../WhiteheadDirect/Whitehead.lean#L20-L30) uses the hypothesis

$$
\mathbb{Q} \otimes_{\mathbb{Z}} \pi_1(A,a)_{\mathrm{ab}} = 0.
$$

[`no_epi_of_rational`](../WhiteheadDirect/Rational.lean#L72-L80)
shows that this rules out a surjection onto $\mathbb{Z}$.

## Choosing a minimal map

Suppose a map $A \to B$ is essential. A
[relative simplicial replacement](../WhiteheadDirect/ReplaceCW.lean#L102)
and a [finite nerve](../WhiteheadDirect/SimplicialNormal.lean#L42-L58)
give a [marked polygonal map](../WhiteheadDirect/PolygonalComplete.lean#L13-L17).
Compactness is used on the source, so $B$ may be infinite.

Consider all [essential marked maps](../WhiteheadDirect/MarkedMinimal.lean#L13-L22)
for which the source fundamental group has no infinite cyclic quotient.
[`exists_optimal`](../WhiteheadDirect/Complexity.lean#L116-L128) first
minimizes the largest face multiplicity. At level $d$, retain the attaching
words of faces with [multiplicity at least $d$](../CyclicTowers/Counting.lean#L115-L120).
From the highest level down, minimize total word length, then maximize
the number of distinct letters. Finally minimize the number of source edges.

The [elementary moves](../WhiteheadDirect/PolygonalRules.lean#L43-L51)
fold edges, cancel inverse pairs and restrict to one side of a bridge.
[`Model.normalized`](../WhiteheadDirect/Reduction.lean#L83-L107)
deduces local injectivity, reduced turns and use of every source edge.

## The counting contradiction

[`Model.graph_contradiction`](../WhiteheadDirect/Moves.lean#L132)
uses three more [geometric moves](../WhiteheadDirect/PolygonalRules.lean#L53-L61).

| Move | What minimality rules out |
| --- | --- |
| [Collapse](../WhiteheadDirect/Complexity.lean#L241) | A nonempty family of faces supported on as many letters as faces. |
| [Pivot](../WhiteheadDirect/Complexity.lean#L290) | A partition of the directions that reduces total word length at the highest affected level. |
| [Split](../WhiteheadDirect/Complexity.lean#L339) | A split of the occurrences of a letter that improves the profile within the height bound. |

The collapse is where the group equations enter.
[`IdentitySystem.identity_injective`](../IdentitySystem/Main.lean#L38-L41)
shows that the coefficient group embeds in the quotient by the relations
when the exponent matrix is the identity. Its
[closed-diagram argument](../IdentitySystem/Main.lean#L21-L33)
uses a [phase estimate](../IdentitySystem/OperatorShift.lean#L79) to show
that if all but one face product are trivial, the last is trivial too.
[`IdentityBridge.lean`](../WhiteheadDirect/IdentityBridge.lean#L24-L33)
supplies this result to [`Presented.balanced`](../WhiteheadDirect/Balance.lean#L267).
The supported presentation has trivial group and invertible integral
boundary, so its [realization is contractible](../WhiteheadDirect/ConseqTest.lean#L76).

The [turn graphs](../CyclicTowers/Components.lean#L149) admit a
[common bipolar order](../CyclicTowers/Bipolar.lean#L421).
Write $v$ and $e$ for the numbers of source vertices and edges, and
$k_j$ for the number of source disks over face $j$. Counting internal
directions across the levels gives [the first inequality](../CyclicTowers/Counting.lean#L475).
The [Euler characteristic bound](../WhiteheadDirect/CellEuler.lean#L63)
gives the second.

$$
2\sum_j k_j + 2v \le 2e,
\qquad
e < v + \sum_j k_j.
$$

This contradiction [proves the map theorem](../WhiteheadDirect/PolygonalComplete.lean#L25-L28).

## Passing to an aspherical ambient complex

1. Apply the map theorem to the [two-sphere](../WhiteheadDirect/ConseqCube.lean#L141-L152)
   to get $\pi_2(B,b)=0$. A [pointed contractible cover](../WhiteheadDirect/Consequences.lean#L57-L94)
   then gives vanishing of every higher homotopy group.
2. Apply it to [finite presentation spaces](../WhiteheadDirect/Main.lean#L57-L65)
   with invertible rational boundary. The resulting
   [triviality of homomorphisms](../WhiteheadDirect/ConseqSpaces.lean#L128-L146)
   gives [local indicability](../CyclicTowers/Indicability.lean#L175-L186)
   of $\pi_1(B,b)$. This completes [`corollaryB`](../WhiteheadDirect/Whitehead.lean#L33-L37).
3. For $x \in K \subseteq L$, choose a pointed contractible cover over
   the component of $x$ in $L$. Apply the two conclusions to the
   [preimage of $K$](../WhiteheadDirect/ConseqCore.lean#L75).
   Higher homotopy groups [descend along the covering](../WhiteheadDirect/Consequences.lean#L126-L136),
   and the fundamental group upstairs [identifies with the inclusion kernel](../CyclicTowers/Topology.lean#L373-L377).
   [`DirectTheorem.whitehead_of_spaces`](../WhiteheadDirect/ConseqSpaces.lean#L148)
   combines the results point by point, allowing both $K$ and $L$ to be disconnected.
