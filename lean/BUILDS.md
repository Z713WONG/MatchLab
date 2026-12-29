# Component builds and audits

[Replay](README.md) · [Control inventory](CONTROLS.md) · [Declaration index](../declarations.json) · [Hypotheses](ASSUMPTIONS.md)

The 17 evidence groups use 15 isolated builds. Two groups share counts and two share reversal. Each row counts ordinary modules, including successful test modules, and distinct names requested by its audit. Negative tests and their witnesses are separate.

| Component | Modules | Names | Claims | Pairs |
|---|---:|---:|---:|---|
| [counts](counts/Audit.lean) | 23 | 183 | 12 | [counts-cell](CONTROLS.md#counts-cell) |
| [reversal](reversal/Audit.lean) | 47 | 337 | 17 | [reversal-means](CONTROLS.md#reversal-means), [reversal-pose](CONTROLS.md#reversal-pose) |
| [threshold](threshold/Audit.lean) | 22 | 204 | 17 | [threshold-lens](CONTROLS.md#threshold-lens) |
| [contact](contact/Audit.lean) | 9 | 78 | 9 | [contact-clamp](CONTROLS.md#contact-clamp) |
| [ensemble](ensemble/Audit.lean) | 1 | 87 | 16 | [ensemble-sign](CONTROLS.md#ensemble-sign) |
| [pools](pools/Audit.lean) | 6 | 104 | 11 | [pools-shift](CONTROLS.md#pools-shift) |
| [geometry](geometry/Audit.lean) | 12 | 77 | 6 | [geometry-endpoint](CONTROLS.md#geometry-endpoint) |
| [clusters](clusters/Audit.lean) | 6 | 77 | 9 | [clusters-count](CONTROLS.md#clusters-count) |
| [hidden](hidden/Audit.lean) | 1 | 158 | 7 | [hidden-balance](CONTROLS.md#hidden-balance) |
| [transverse](transverse/Audit.lean) | 1 | 40 | 6 | [transverse-sign](CONTROLS.md#transverse-sign) |
| [rates](rates/Audit.lean) | 2 | 57 | 6 | [rates-product](CONTROLS.md#rates-product) |
| [stability](stability/Audit.lean) | 1 | 27 | 6 | [stability-shift](CONTROLS.md#stability-shift) |
| [rings](rings/Audit.lean) | 4 | 25 | 8 | [rings-boundary](CONTROLS.md#rings-boundary) |
| [rays](rays/Audit.lean) | 8 | 58 | 6 | [rays-spacing](CONTROLS.md#rays-spacing) |
| [obstructions](obstructions/Audit.lean) | 2 | 64 | 8 | [obstructions-sign](CONTROLS.md#obstructions-sign) |

The inventory contains 145 modules, 1,576 component-qualified names (967 theorem entries), 144 claims and 16 control pairs. The permitted axiom set is propext, Classical.choice and Quot.sound. See [manuscript scope](../FORMALIZATION.md) for the distinction between theorems, auxiliary declarations, and assumptions.
