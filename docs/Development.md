# Development

## Lean build

Install [Elan](https://github.com/leanprover/elan) and run these commands
from the repository root.

```sh
lake exe cache get
lake build
```

[`lean-toolchain`](../lean-toolchain) selects Lean 4.36.0.
[`lakefile.toml`](../lakefile.toml) pins
[Mathlib at `fc4f59e`](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
[`lake-manifest.json`](../lake-manifest.json) records the transitive dependencies.

## Focused targets

| Command | Scope |
| --- | --- |
| `lake build IdentitySystem.Main` | Simultaneous solutions for systems with identity exponent matrix |
| `lake build WhiteheadDirect.MarkedMinimal` | Minimality, turn graphs and the count on closed faces |
| `lake build WhiteheadDirect.PolygonalComplete` | The geometric argument given coefficient injectivity |
| `lake build WhiteheadDirect.IdentityBridge` | Coefficient injectivity from the identity matrix case |
| `lake build WhiteheadDirect.Whitehead` | The map theorem, asphericity and local indicability |
| `lake build WhiteheadDirect.Audit` | The full library and its axiom dependencies |

The public results are in [`Whitehead.lean`](../WhiteheadDirect/Whitehead.lean).
The theorems in [`Main.lean`](../WhiteheadDirect/Main.lean) separate the
geometric and algebraic inputs. [`directTheorem`](../WhiteheadDirect/Whitehead.lean#L16-L17)
combines [the geometric argument](../WhiteheadDirect/PolygonalComplete.lean#L14-L19)
with [coefficient injectivity](../WhiteheadDirect/IdentityBridge.lean#L23-L33).
See the [proof map](Proof.md) for the intermediate steps.

## Inspecting assumptions

After the build, run

```sh
lake env lean Audit.lean
```

[`Audit.lean`](../Audit.lean) prints the definitions, types and axiom
dependencies of selected theorems. In particular, compare the type of
`WhiteheadDirect.whitehead` with the definitions of `Aspherical` and
`LocallyIndicable`. The type lists the hypotheses on the spaces. The
output of `#print axioms` lists the logical axioms used in the proof.

The default build also runs [`WhiteheadDirect/Audit.lean`](../WhiteheadDirect/Audit.lean).
It checks the transitive axiom dependencies of declarations imported
through [`WhiteheadDirect.lean`](../WhiteheadDirect.lean) from the
`WhiteheadDirect`, `CyclicTowers`, `IdentitySystem` and `OAI` libraries.
The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
Importing the library in another project does not run this check.

## Source credits

The repository includes material from two projects under the Apache
License 2.0. The source files retain their attribution and adaptation notes.

| Source | Examples in this repository | License |
| --- | --- | --- |
| [OpenAI Math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) | [Kervaire modules](../OAI/GroupTheory/Kervaire/), [lifted CW structures](../CyclicTowers/LiftedCW.lean), [disk extension](../CyclicTowers/DiskPort.lean) | [`LICENSE-OpenAI`](../LICENSE-OpenAI) |
| [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/22551463964c5558f34eb05c0bf847b3daa36760) | [Cyclic covers](../CyclicTowers/CyclicCover.lean), [pointed covers](../WhiteheadDirect/ConseqCover.lean) | [`LICENSE-TauCeti`](../LICENSE-TauCeti) |
