# Reproducing CSQIT (paper-v23.3)

Commands to rebuild and re-audit the artifact accompanying *Honest
Boundaries in Formalized Mathematics: A Three-Tier Classification with
Concentrated Declarations* (bilingual EN/ZH edition). Every count below
is stated at tag `paper-v23.3` and can be re-derived from the sources.

## 1. Pinned anchors

| anchor | value |
|---|---|
| git tag (immutable) | `paper-v23.3` → tag object `85fb797` → commit `c07c22b` |
| Lean toolchain | `leanprover/lean4:v4.29.0-rc6` (`lean-toolchain`) |
| Mathlib | `6fc4d4f887b81826d7e577d31ff43075f0833dc9` (`lakefile.lean`) |
| Zenodo version DOI | `10.5281/zenodo.25183348` (record 25183348, zipped from this tag) |
| Zenodo concept DOI | `10.5281/zenodo.21188078` (always resolves to the latest version) |
| Software Heritage | snapshot `swh:1:snp:7b67af49594c8883ceeb5f5e60ff5fa81e51cd7d` |

Note on the DOI self-reference: the Zenodo zip is packaged before its
DOI is assigned, so the paper text inside the `paper-v23.3` archive
carries the previous version DOI (`10.5281/zenodo.24775668`); the
citation text on the default branch governs (see the Note in paper
Section 9).

## 2. Prerequisites

- `git`
- [elan](https://github.com/leanprover/elan) — installs the pinned
  toolchain automatically on the first `lake` invocation
- roughly 10 GB of free disk (Mathlib sources + build artifacts; the
  Mathlib cache restores most pre-built objects)

## 3. Full build

```bash
git clone https://github.com/New-Beginning-Universe-Research-Group/CSQIT.git
cd CSQIT
git checkout paper-v23.3            # or any later default-branch commit
lake update                         # fetch pinned dependencies
lake exe cache get                  # optional: restore Mathlib build cache
lake build
```

Expected at `paper-v23.3`: **2620 jobs** compile successfully
(including the Appendix D target), **0 errors**, and no
`declaration uses 'sorry'` in the build log (zero-sorry check):

```bash
lake build 2>&1 | grep -c "declaration uses 'sorry'"   # expect 0
```

## 4. Axiom audit of the CSQIT_W1 core (474 declarations)

`CSQIT_W1/` contains **33 `.lean` files** and **474
`theorem`/`lemma`/`corollary` declarations**. The audit file
`CSQIT_W1/AxiomAuditAll.lean` holds exactly **474 `#print axioms`
entries — one per declaration** (multiset-verified against the
sources; the file is not a build root, so run it explicitly):

```bash
lake env lean CSQIT_W1/AxiomAuditAll.lean | tee w1_audit.log
```

Every printed line must be a subset of `{propext, Classical.choice,
Quot.sound}`; `sorryAx` must never appear. The compact audit of the
core law list (`CSQIT_W1/AxiomAudit.lean`, a build target) prints the
same information for the central theorems.

## 5. Axiom audit of the four upper libraries (325 theorems)

`audit_outputs/` ships the scripts and raw outputs for the four upper
libraries (`CSQIT_V1Bridge`, `CSQIT_LayerTower`, `CSQIT_LayerCuts`,
`CSQIT_Enhanced`) plus the definition-tier check:

```bash
lake env lean audit_outputs/audit_CSQIT_V1Bridge.lean  | tee -a upper_audit.log
lake env lean audit_outputs/audit_CSQIT_LayerTower.lean | tee -a upper_audit.log
lake env lean audit_outputs/audit_CSQIT_LayerCuts.lean   | tee -a upper_audit.log
lake env lean audit_outputs/audit_CSQIT_Enhanced.lean    | tee -a upper_audit.log
lake env lean audit_outputs/audit_defs.lean              | tee -a upper_audit.log
```

Expected at `paper-v23.3` (see `audit_outputs/README.md`): **325
audited theorems** — 228 depend on exactly the three kernel axioms, 48
on `propext + Quot.sound`, 19 on `propext` only, 30 on nothing at all
(fully constructive); custom axioms and `sorryAx`: **0**.

The two populations are disjoint: **474** = `CSQIT_W1` core
declarations; **325** = the four upper libraries (232 `V1Bridge` +
40 `LayerTower` + 16 `LayerCuts` + 37 `Enhanced`). CI
(`.github/workflows/verify.yml`) re-runs both audits on every push and
fails on any axiom outside the three kernel axioms.

Scope caveat: the four libraries contain **335** theorem/lemma
declarations in total; **325** are nameable and are exactly the ones
audited here. The remaining 10 are not nameable from outside their
module — 6 `private` lemmas (2 in `CSQIT_Enhanced`, 4 in
`CSQIT_V1Bridge`) and 4 pseudo-declarations that appear only inside
comments (see `FOUNDATION_BASE.md` §1.3 for the itemised list; their
kernel closures are covered transitively by the public theorems that
use them).

**325 is not a whole-repository count.** The non-audited modules
(`Core/W2`, `Core/W3`, `Unified`, `DerivedLaws`, `Appendices`,
`CSQIT_Appendices`) lie outside both the 474-entry W1 audit and the
325-entry upper-library audit; a declaration in those directories is
covered by neither number, and quoting 325 as “all theorems in the
repository” is incorrect.

## 6. Headline numbers without Lean (pure arithmetic)

One-liners in any language; the Lean definitions live where indicated.

| quantity | closed form | value | source |
|---|---|---|---|
| inverse fine structure α⁻¹ | `137 + 9/250` | 137.036 | `CSQIT_W1/Foundation.lean` (`inverseFineStructure`) |
| Hubble constant H₀ | `α⁻¹ · 30 / 61` = `α⁻¹ / (2 + 1/30)` | 67.395 | `CSQIT_W1/Foundation.lean` (`hubbleConstant`) |
| closure total | `lcm(lcm(12,60),168) / 2` | 420 | `CSQIT_W1/Foundation.lean` (`totalClosure`) |
| dark-energy EOS, quantity 1 | `-1 + 8/(420·137)` | -0.99986 | `CSQIT_W1/PhysicalConnect.lean` (`darkEnergyEOS`, W1 via `norm_num`) |
| dark-energy EOS, quantity 2 | `-1 + 8/(420·α⁻¹)` | -0.99986 | `CSQIT_W1/WeaverPopulation.lean`, `CSQIT_W1/MinimalCost.lean` (`w_DE`, W1 via `rfl`/`rw`) |

**Two distinct `w_DE` quantities.** The repository contains two
independently proven W1 formulas that both round to `-0.99986` at five
decimals:

- `darkEnergyEOS = -1 + 8/((totalClosure : ℝ) * 137)` — integer `137`,
  expanded by `darkEnergyEOS_eq_explicit` (pure `norm_num`);
- `w_DE 8 = -1 + 8/(closure_exact * alpha_inv_exact)` — full
  α⁻¹ = 137.036, by `w_DE_at_8_formula` (`rfl`) and
  `w_DE_mkBase_eq` (`rw`).

When reproducing, state which quantity is meant; do not substitute one
for the other.

**Gravity `G(n)` lives in three tiers** — do not conflate them:

1. `CSQIT_W1/Foundation.lean` — `gravitationalConstant n`: **W1**
   pure-number formula (`planckMass_sqrt_c_over_G`,
   `gravitationalConstant_pos`).
2. `Unified/Constants/Gravity.lean` — `G_unit = 1 / k_out_Fin7²`: **W2**,
   derived under `EffectiveFin7Regular`, whose premise is **not
   instantiated** (see `W1-3_定义与适用范围清单.md`).
3. `CSQIT_W1/Foundation.lean` — `gravitationalConstant_interpretation
   : Prop := True`: **W3** marker (docstring: “W3 层概念”).

## 7. Continuous integration

`.github/workflows/verify.yml` runs on every push: `lake build` with a
zero-sorry gate, then both axiom audits, failing on any axiom outside
`{propext, Classical.choice, Quot.sound}`.

## 8. Citing

See `CITATION.cff`: version DOI `10.5281/zenodo.25183348`, concept DOI
`10.5281/zenodo.21188078`, immutable tag `paper-v23.3`, Software
Heritage snapshot `swh:1:snp:7b67af49594c8883ceeb5f5e60ff5fa81e51cd7d`.
