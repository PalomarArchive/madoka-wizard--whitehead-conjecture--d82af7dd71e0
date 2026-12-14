# Whitehead's asphericity conjecture in Lean 4

Let $K$ be a subcomplex of an aspherical Hausdorff CW complex $L$ of
dimension at most two. The [main theorem](WhiteheadDirect/Whitehead.lean#L40-L46)
settles Whitehead's conjecture by proving that $K$ is aspherical.
It also shows that the inclusion $i \colon K \hookrightarrow L$ induces
a homomorphism on fundamental groups with locally indicable kernel.
For every $x \in K$,

$$
\pi_n(K,x) = 0 \quad (n \ge 2),
\qquad
\ker\bigl(i_* \colon \pi_1(K,x) \to \pi_1(L,x)\bigr)
\text{ is locally indicable}.
$$

In other words, every nontrivial finitely generated subgroup of this
kernel surjects onto $\mathbb{Z}$. Both $K$ and $L$ may be infinite
or disconnected.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from the project root.

```sh
lake exe cache get
lake build
```

The project uses [Lean 4.36.0](lean-toolchain) and
[Mathlib at `fc4f59e`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
The default build includes an [axiom audit](WhiteheadDirect/Audit.lean)
that permits only `propext`, `Classical.choice` and `Quot.sound`.

## Main results

Both conclusions follow from a theorem about maps. Let $S$ be a subcomplex
of a contractible CW complex $E$, and let $X$ be a finite connected CW
complex. Assume that $X$ and $E$ are Hausdorff and have dimension at most
two. If $\pi_1(X)$ has no infinite cyclic quotient, the
[map theorem](WhiteheadDirect/Whitehead.lean#L16-L17) says that
every map $X \to S$ is nullhomotopic.

The [proof](docs/Proof.md) compares polygonal maps by face multiplicity,
word length and number of distinct letters. In a minimal counterexample,
[counting marked darts](CyclicTowers/Counting.lean#L454-L463) in the union
of the closed source faces forces its Euler characteristic to be at most
zero. The [source hypothesis](WhiteheadDirect/CellEuler.lean#L55) forces
it to be positive.

Taking $X = S^2$ gives $\pi_2(S) = 0$. Applying the same theorem to
[finite presentation complexes](WhiteheadDirect/ConseqSpaces.lean#L128-L146)
with invertible rational exponent matrices gives local indicability
of $\pi_1(S)$.

| Result | Lean declaration |
| --- | --- |
| Every subcomplex of $L$ is aspherical | [`WhiteheadDirect.aspherical_subcomplex`](WhiteheadDirect/Whitehead.lean#L51-L55) |
| The inclusion kernel is locally indicable | [`WhiteheadDirect.whitehead`](WhiteheadDirect/Whitehead.lean#L40-L46) |
| The second homotopy group of $K$ vanishes | [`WhiteheadDirect.piTwo_subcomplex`](WhiteheadDirect/Whitehead.lean#L58-L63) |
| For contractible $L$, the whole group $\pi_1(K,x)$ is locally indicable | [`WhiteheadDirect.corollaryB`](WhiteheadDirect/Whitehead.lean#L33-L37) |
| Maps $X \to S$ are nullhomotopic if $\mathbb{Q} \otimes_{\mathbb{Z}} \pi_1(X)_{\mathrm{ab}} = 0$ | [`WhiteheadDirect.theoremA`](WhiteheadDirect/Whitehead.lean#L20-L30) |
| Group equations with identity exponent matrix have a common solution in an overgroup | [`IdentitySystem.identity_solvable`](IdentitySystem/Main.lean#L49-L52) |

## Definitions and usage

| Mathematical object | Lean declaration | Source |
| --- | --- | --- |
| Dimension at most two | `DimLETwo` | [`Topology.lean`](CyclicTowers/Topology.lean#L438-L439) |
| Vanishing of all higher homotopy groups | `Aspherical` | [`Topology.lean`](CyclicTowers/Topology.lean#L515-L516) |
| Local indicability | `LocallyIndicable` | [`Topology.lean`](CyclicTowers/Topology.lean#L391-L392) |
| Rationalized abelianization | `RationalAbelianization` | [`Rational.lean`](WhiteheadDirect/Rational.lean#L20-L21) |

The following example uses just the asphericity conclusion.

```lean
import WhiteheadDirect.Whitehead

open Topology CyclicTowers.Topology

example {L : Type*} [TopologicalSpace L] [T2Space L]
    [CWComplex (Set.univ : Set L)]
    (hd : DimLETwo (Set.univ : Set L)) (hL : Aspherical L)
    (K : CWComplex.Subcomplex (Set.univ : Set L)) :
    Aspherical (K : Set L) :=
  WhiteheadDirect.aspherical_subcomplex hd hL K
```

Use `import WhiteheadDirect` for the full library. The [proof map](docs/Proof.md)
explains how the group equations enter the geometric argument. The
[development notes](docs/Development.md) cover individual build targets,
axiom checks and source credits.
