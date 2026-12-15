# Whitehead's asphericity conjecture in Lean 4

We prove that every map from a finite connected two-complex with vanishing
first rational homology to a subcomplex of a contractible two-complex is
nullhomotopic. Consequently, subcomplexes of aspherical two-complexes are
aspherical; this proves the Whitehead asphericity conjecture. The proof
relies on the solvability of nonsingular systems of equations over arbitrary
groups.

This repository contains a complete Lean 4 formalization of our results.

The [paper, arXiv:2612.22493](https://arxiv.org/abs/2612.22493), is by
Laurent Bartholdi, Vasily Ionin, Artem Kuzminskiy and Roman Mikhailov.
The [PDF](https://arxiv.org/pdf/2612.22493) and
[LaTeX source](https://arxiv.org/src/2612.22493) are available on arXiv.

## Main results

Throughout, a two-complex is a Hausdorff CW complex of dimension at most two.
Let $L$ be a two-complex, let $K$ be a subcomplex of $L$, and write
$i \colon K \hookrightarrow L$ for the inclusion. Let $X$ be a finite
connected two-complex.

**[Theorem A](WhiteheadDirect/Whitehead.lean#L24-L34).** If $L$ is contractible
and $H_1(X;\mathbb{Q}) = 0$, then every map $X \to K$ is nullhomotopic.

**[Corollary B](WhiteheadDirect/Whitehead.lean#L37-L41).** If $L$ is contractible,
then $K$ is aspherical and $\pi_1(K,x)$ is locally indicable for every $x \in K$.

**[Corollary C](WhiteheadDirect/Whitehead.lean#L44-L50).** If $L$ is aspherical,
then $K$ is aspherical and, for every $x \in K$, the kernel of

$$
i_* \colon \pi_1(K,x) \longrightarrow \pi_1(L,i(x))
$$

is locally indicable. The first assertion settles the Whitehead asphericity
conjecture.

A space is [aspherical](CyclicTowers/Topology.lean#L512-L513) if all its
homotopy groups in degrees at least two vanish at every base point.
A group is [locally indicable](CyclicTowers/Topology.lean#L388-L389) if
each of its nontrivial finitely generated subgroups surjects onto $\mathbb{Z}$.
The Lean statements allow $K$ and $L$ to be infinite or disconnected.

When $L$ is contractible, Theorem A with $X = S^2$ gives $\pi_2(K,x) = 0$.
Applying the same theorem to [finite presentation complexes](WhiteheadDirect/ConseqSpaces.lean#L125-L143)
gives local indicability. For aspherical $L$, apply Corollary B to the
preimage of $K$ in the universal cover of the component of $L$ containing
$x$. The [proof guide](docs/Proof.md) explains how this gives Corollary C.

## A note on the formalization

The only non-elementary input to the proof is Howie's conjecture on the
solvability of nonsingular systems of equations over arbitrary groups.
OpenAI proved it in a [preprint dated October 5, 2026](https://github.com/openai/math/blob/main/preprints/Nonsingular-systems-of-equations-over-arbitrary-groups-October-5-2026/nonsingular-systems-over-arbitrary-groups.pdf).

Let $G$ be any group, let $F_n$ be the free group on $x_1,\ldots,x_n$, and
let $w_1,\ldots,w_m \in G \ast F_n$. Write $a_{ij}$ for the exponent sum of
$x_j$ in $w_i$. If the matrix $(a_{ij})$ has rank $m$ over $\mathbb{Q}$,
then the natural homomorphism

$$
G \longrightarrow
\frac{G \ast F_n}{\langle\!\langle w_1,\ldots,w_m \rangle\!\rangle}
$$

is injective. The denominator denotes the normal closure of the relators.
Equivalently, the equations $w_1 = \cdots = w_m = 1$ have a simultaneous
solution in a group containing $G$.

The [Lean formalization accompanying OpenAI's proof](https://github.com/openai/math/blob/main/lean/docs/256.md)
covers only one equation in one variable with exponent sum $1$ or $-1$.
Our argument requires arbitrary $G$ and arbitrarily many variables, but
it suffices to take $m = n$ and the exponent-sum matrix equal to the identity
$I_n$. We [formalize this case](IdentitySystem/Main.lean#L43-L58) in this repository
and [apply it directly](WhiteheadDirect/IdentityBridge.lean#L28-L37), so
the proof requires no axioms beyond Lean's standard ones.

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

## Definitions and usage

| Mathematical object | Lean declaration | Source |
| --- | --- | --- |
| Dimension at most two | `DimLETwo` | [`Topology.lean`](CyclicTowers/Topology.lean#L435-L436) |
| Vanishing of all higher homotopy groups | `Aspherical` | [`Topology.lean`](CyclicTowers/Topology.lean#L512-L513) |
| Local indicability | `LocallyIndicable` | [`Topology.lean`](CyclicTowers/Topology.lean#L388-L389) |
| Rationalized abelianization | `RationalAbelianization` | [`Rational.lean`](WhiteheadDirect/Rational.lean#L22-L23) |

In Theorem A, Lean expresses the condition $H_1(X;\mathbb{Q}) = 0$ as
$\mathbb{Q} \otimes_{\mathbb{Z}} \pi_1(X,x)_{\mathrm{ab}} = 0$.
This [rules out an infinite cyclic quotient](WhiteheadDirect/Rational.lean#L73-L81)
of $\pi_1(X,x)$, which is the hypothesis used in the proof.

The following example uses just the [asphericity conclusion](WhiteheadDirect/Whitehead.lean#L55-L59)
of Corollary C.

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

## Statement conventions and comparison with Whitehead's question

The three declarations selected for Palomar are Theorem A and Corollaries B
and C above. Theorem A asserts nullhomotopy of every map from a finite
connected two-complex with vanishing first rational homology to a subcomplex
of a contractible two-complex. Corollary B gives asphericity and local
indicability for subcomplexes of contractible two-complexes. Corollary C
gives asphericity for subcomplexes of aspherical two-complexes, together with
local indicability of the kernel of the induced fundamental-group map.

Whitehead's 1941 question asks whether every subcomplex of an aspherical
two-dimensional complex is aspherical. The first conclusion of Corollary C
is this assertion. The Lean statement does not assume that the subcomplex
or ambient complex is finite or connected; it states higher-homotopy
vanishing and the kernel conclusion at every base point.

The formal statement uses a Hausdorff space with a Mathlib CW structure on
`Set.univ` and no cells above dimension two. Asphericity means that all
homotopy groups in degrees at least two vanish. The paper's introduction
uses the equivalent contractible-universal-cover definition for connected
CW complexes; that equivalence is not part of this formalization. Likewise,
the first-rational-homology hypothesis is represented by
`Subsingleton (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup X x)))`;
the comparison with singular homology is not formalized. Theorem A places
its source and ambient space in the same universe. These are explicit
statement conventions and scope qualifications, not additional mathematical
hypotheses hidden in the proof.

The group-theoretic input is proved within this repository in the case of
an identity exponent-sum matrix. The full nonsingular-matrix theorem of
the cited OpenAI preprint is not formalized here. None of the three
advertised Lean theorems assumes that theorem as a hypothesis or axiom.

## Literature and provenance

The account below follows the introduction and bibliography of
[the paper](https://arxiv.org/abs/2612.22493).
Whitehead posed the question in *On adding relations to homotopy groups*,
Annals of Mathematics (2) **42** (1941), 409–428. Earlier positive results
under restrictions on the fundamental group include Cockcroft,
*On two-dimensional aspherical complexes* (1954), Adams, *A new proof of a
theorem of W. H. Cockcroft* (1955), and Howie, *On locally indicable groups*
(1982). Bogley's *J. H. C. Whitehead's asphericity question* (1993),
pp. 309–334 in LMS Lecture Note Series 197, provides a survey.

The connection with equations over groups is developed in Howie's
*On pairs of 2-complexes and systems of equations over groups*,
Journal für die reine und angewandte Mathematik **324** (1981), 165–174.
The paper uses the OpenAI preprint *Nonsingular systems of equations over
arbitrary groups* (5 October 2026). Its accompanying formalization covers
one equation in one variable; the present development proves the
identity-matrix system case used by its argument. The question also connects
to the asphericity of ribbon-disc complements, discussed in Howie's
*On the asphericity of ribbon disc complements* (1985), and to
Bestvina–Brady's *Morse theory and finiteness properties of groups* (1997).
These connections place the result in geometric topology, algebraic
topology and combinatorial group theory.

The informal proof is the authors' preprint, not a refereed publication.
The formalization reuses and adapts material from OpenAI Math at
`0a7d702ba75db81ba09de7600adeefcd637588c1` and Tau Ceti at
`22551463964c5558f34eb05c0bf847b3daa36760`; see the retained file headers,
`NOTICE`, and [development notes](docs/Development.md).
The repository is released under Apache-2.0 with the authors' consent.

## Production and review

Vasily Ionin is the formalization author. Laurent Bartholdi is the
responsible maintainer for this Palomar preparation. The maintainer credits
Astra 6.3 and Claude Opus 5.2 with mathematics and writing. The paper's
existing AI-use statement specifically names ChatGPT 6.3 Astra for assistance
with the main proofs and initial manuscript.

Astra performed the original Lean development, as confirmed by the
responsible maintainer. The precise model version and orchestration setup
for that development were not specified. Codex assisted with the module-system
port, Palomar packaging, documentation and mechanical checks.

Laurent Bartholdi and Vasily Ionin reviewed the proof before approving
submission to Palomar. This was author review, distinct from the automated
build and axiom audits; it is not a claim of independent external peer review
or a line-by-line audit of the Lean source. Palomar's automated editorial
review is separate from this human review and from mechanical checking.
See [formalization.yaml](formalization.yaml) for the full disclosure.
