# Palomar preparation record

## Baseline

The unchanged Lean sources at `4dadbc93967ce1ac69a28a70d810ed7a2b5090de`
passed the baseline on GitHub Actions at
`55cd2cace59b1de4a11799391adf13934e55a15d` (only a CI workflow was added).
Run: https://github.com/madoka-wizard/whitehead-conjecture/actions/runs/49348447601

Commands: `lake exe cache get`; `cmp lean-toolchain .lake/packages/mathlib/lean-toolchain`;
`lake build OAI IdentitySystem CyclicTowers WhiteheadDirect WhiteheadDirect.Audit`.
All 18,969 build jobs completed successfully, with no warnings or errors.
The audit checked 4,148 WhiteheadDirect declarations, 1,078 CyclicTowers
declarations, 894 IdentitySystem declarations and 1,305 OAI declarations.
The slower duplicate local build was stopped after this clean CI result.

The toolchain remains `leanprover/lean4:v4.36.0` and the Mathlib revision
remains `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
All nine manifest dependencies use pinned public GitHub revisions; no
dependency supplies a top-level Challenge or Solution module.

## Policy compatibility

The current policy also permits canonical Tau Ceti and CSLib dependencies
in a Challenge; this project deliberately retains the requested Mathlib-only
Challenge. The current policy and validator allow 1–8 arXiv classifications
and 0–8 MSC classifications, although older template/how-to prose gives
1–2 and 1–8 respectively. The proposed classifications satisfy the current
policy and taxonomy snapshots.

Reference revisions:
- PalomarPolicy: `948d98a183daabdf3936c9524d3900ebe896d790`.
- PalomarTemplate: `2891de4c48955af824969a263d31b25e7a9a1406`.
- PalomarSubmission: `e54accd4d2753bddebc7a485cad6f6ca73ec6df5`.

## Module-port progress

The maintainer authorized the tested proof adaptation and similar adaptations
needed by the module port, with all theorem statements and hypotheses unchanged.

- OAI: `lake build OAI` passed (18,328 jobs).
- Proof adaptation in `OAI.KervaireSpectral.vectorCLM_complexify_real`:
  append `ext z; simp [complexify]` after `congr 2` to prove the remaining
  pointwise conjugation equality explicitly.
- Visibility changes are listed below.

All four library builds pass, including the combined command
`lake build OAI IdentitySystem CyclicTowers WhiteheadDirect WhiteheadDirect.Audit`.
`lake env lean Audit.lean`, `python3 scripts/check-lean-sources.py`, the external
source comparison, and `git diff --check` pass. Source-line links were updated.

Both audits are retained. The library audit uses public meta imports for Lean
elaboration utilities. Under module visibility it enumerates the imported
public environment: 3,769 WhiteheadDirect, 985 CyclicTowers, 787 IdentitySystem,
and 1,082 OAI declarations. These counts are lower than the non-module baseline;
this audit is not claimed to enumerate hidden private declarations. The root
audit confirms the named main results use only the three permitted axioms.

One additional import was needed in CyclicTowers/LiftedCW.lean:
`Mathlib.Analysis.Normed.Module.Convex`, for `convex_closedBall`.

Challenge and Solution compile with exactly three deliberate Challenge warnings.
The full final library/statement build passed (18,975 jobs). Local Comparator
cannot create its isolated network namespace: this workspace denies
NETLINK_ROUTE sockets. The unchanged sandboxed check runs in GitHub CI;
isolation was not disabled. GitHub metadata and licence checks passed at
68f9f291d8fa6e5a5c6383f335d3939bf3346ed8.

The dedicated preflight workflow remains workflow_dispatch-only. GitHub does
not register that new branch-only workflow before it reaches the default
branch. To run the requested full mechanical verification without touching
main, CI also invokes the same pinned reusable workflow on pushes to palomar
only. It does not submit, request editorial review, or register the project.
The full preflight report and Comparator results are still pending.

Confirmed maintainer decisions: Apache-2.0 consent from all authors;
Vasily Ionin is formalization author; Laurent Bartholdi is responsible
maintainer; Astra 6.3 and Claude Opus 5.2 assisted with mathematics and
writing; preflight relationship is “I am a responsible author or maintainer”.
Outstanding metadata: original Lean-specific automation, distinct human
review, source relationships/endorsements, optional paper arXiv identifier,
and final approval of the project description.

## Visibility changes

All listed declarations retain their existing statements and bodies.

| File | Declarations made public |
| --- | --- |
| `CyclicTowers/CyclicCover.lean` | `def along`, `def anchor`, `def init`, `def loop`, `lemma loop_add`, `theorem along_continuous`, `theorem along_end`, `theorem along_start` |
| `CyclicTowers/Realization.lean` | `def chart`, `def internalMap`, `lemma chart_val`, `lemma internal_closed`, `lemma internal_image` |
| `IdentitySystem/Euler.lean` | `theorem orbit_invariant` |
| `IdentitySystem/LetterCoordinates.lean` | `abbrev Fiber`, `def chooseDisk`, `def diagonal`, `def flatten`, `def forget`, `def minus`, `def plus`, `def retag`, `def untag`, `theorem band_partner` |
| `WhiteheadDirect/AttachmentPart.lean` | `def partSpace`, `theorem partSpace_closed` |
| `WhiteheadDirect/BalanceCollapse.lean` | `def rename`, `def splitAlphabet`, `def splitEquiv` |
| `WhiteheadDirect/Bigon.lean` | `def X`, `def Y`, `def hor`, `def ver` |
| `WhiteheadDirect/BouquetGraph.lean` | `def param`, `theorem param_end` |
| `WhiteheadDirect/CellChart.lean` | `theorem unique` |
| `WhiteheadDirect/CollapseCWMap.lean` | `theorem compactStage` |
| `WhiteheadDirect/EdgeMap.lean` | `abbrev unitCircle`, `def realize`, `def wind`, `theorem wind_boundary` |
| `WhiteheadDirect/GraphSpaceCW.lean` | `theorem disk_unique` |
| `WhiteheadDirect/MixedCounts.lean` | `def mixedOccurrences`, `def partition` |
| `WhiteheadDirect/NerveMap.lean` | `def weights`, `theorem weights_mem` |
| `WhiteheadDirect/NervePush.lean` | `def weights`, `def witness` |
| `WhiteheadDirect/OrientedEdge.lean` | `def parameter` |
| `WhiteheadDirect/Pivot.lean` | `theorem extend_inverse`, `theorem normal_le`, `theorem slide_inverse` |
| `WhiteheadDirect/PivotExpand.lean` | `theorem expand_join` |
| `WhiteheadDirect/PivotNumber.lean` | `abbrev pivotAt`, `def connectingIndex`, `def pivotReindex`, `def retainedIndex`, `theorem connector_letter` |
| `WhiteheadDirect/PivotRose.lean` | `def collapsePair`, `def newBaseEdges`, `def oldBaseEdges` |
| `WhiteheadDirect/PivotTarget.lean` | `theorem baseJoin` |
| `WhiteheadDirect/PivotTurn.lean` | `def crossPair`, `def crossPos`, `def successor`, `theorem pair_mem`, `theorem pos_mem` |
| `WhiteheadDirect/QuotientMoves.lean` | `theorem carrier_compact`, `theorem collapse_factors`, `theorem component_closed`, `theorem component_equiv`, `theorem quotient_t2`, `theorem single_equiv` |
| `WhiteheadDirect/ReattachSpace.lean` | `theorem at_graph`, `theorem interior` |
| `WhiteheadDirect/RelativeAttach.lean` | `def chart`, `def low`, `def q`, `theorem quotient` |
| `WhiteheadDirect/RelativeEquiv.lean` | `def reindex`, `theorem reindex_quotient` |
| `WhiteheadDirect/RimDisk.lean` | `theorem radius` |
| `WhiteheadDirect/RimGridClock.lean` | `theorem middle` |
| `WhiteheadDirect/RimGridPieces.lean` | `theorem arc_onto`, `theorem arc_unique`, `theorem join` |
| `WhiteheadDirect/RoseCW.lean` | `abbrev graph` |
| `WhiteheadDirect/ShortModel.lean` | `def pairEquiv` |
| `WhiteheadDirect/ShortRoseCells.lean` | `theorem away_vertex` |
| `WhiteheadDirect/SimplicialFinite.lean` | `def ofNerve`, `def toNerve`, `theorem continuous_ofNerve`, `theorem supported` |
| `WhiteheadDirect/Survivors.lean` | `def surviving` |
| `WhiteheadDirect/ThirdGraph.lean` | `theorem node_injective` |
| `WhiteheadDirect/TriangleParam.lean` | `def radius`, `def ratio` |
| `WhiteheadDirect/UnusedCell.lean` | `def remaining`, `theorem remaining_closed`, `theorem remaining_union` |
| `WhiteheadDirect/WordCycle.lean` | `theorem adjacent_of_order`, `theorem orbit`, `theorem unique_split` |
