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
