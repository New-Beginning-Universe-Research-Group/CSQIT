# audit_outputs — raw `#print axioms` machine-audit outputs

Generated 2026-11-10 with the pinned toolchain (`lean-toolchain`: Lean 4.29.0-rc6;
`lakefile.lean`: Mathlib @ 6fc4d4f887b81826d7e577d31ff43075f0833dc9).

Scope: the four upper libraries (`CSQIT_V1Bridge`, `CSQIT_LayerTower`,
`CSQIT_LayerCuts`, `CSQIT_Enhanced`) plus the definition-tier check.
The `CSQIT_W1` core audit is a build target itself
(`CSQIT_W1/AxiomAudit.lean`); the Appendix D audit is embedded in
`CSQIT_Appendices/AppendixD/`.

## Files

| file | content |
|---|---|
| `audit_CSQIT_<lib>.lean` | audit script: re-exports every theorem of the library and prints its axiom dependencies |
| `ax_CSQIT_<lib>.tsv` | machine-readable result: `theorem <TAB> category <TAB> axiom list` |
| `out_CSQIT_<lib>.txt` | raw stdout of `lake env lean audit_CSQIT_<lib>.lean` |
| `audit_defs.lean` / `out_defs.txt` | definition-tier check |

## Result summary (re-verified 2026-12-16)

325 audited theorems, all depending only on subsets of the three Lean kernel
axioms `{propext, Classical.choice, Quot.sound}`:

- `std3` (exactly the three): 228
- `propext+quot` (`propext, Quot.sound`): 48
- `propext` only: 19
- `none` (fully constructive, no axioms): 30
- custom axioms / `sorryAx`: **0**

This is the evidence behind the paper's Section 9.4 (toolchain audit
transparency): the `native_decide` incident was caught by exactly this
per-theorem dependency check and fixed before tagging.

Scope of the 325: the four libraries declare 335 theorem/lemma
declarations in total. The 10 not listed here are unnameable from
outside their module — 6 `private` lemmas and 4 pseudo-declarations that
occur only inside comments (itemised in `FOUNDATION_BASE.md` §1.3); their
kernel closures are covered transitively by the public theorems that use
them. Each `ax_CSQIT_<lib>.tsv` has exactly one row per `#print axioms`
line of the matching script (232 + 40 + 16 + 37 = 325).

## Regenerate

From the repository root, with the pinned toolchain:

```
lake update
lake build
lake env lean audit_outputs/audit_CSQIT_V1Bridge.lean
lake env lean audit_outputs/audit_CSQIT_LayerTower.lean
lake env lean audit_outputs/audit_CSQIT_LayerCuts.lean
lake env lean audit_outputs/audit_CSQIT_Enhanced.lean
lake env lean audit_outputs/audit_defs.lean
```
