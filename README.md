# MatchLab

**Personal research draft for discussion · Zhaolin Wang**

Can the distribution of the number of occupied edges determine the probability that one specified edge is occupied?

On a 20-cycle, exchange weights 2 and 3 in the pattern in [Example 1.2](pdf/01.pdf#page=1). The entire count distribution stays the same. At edge 10, numbered from zero, occupancy rises from 1,121,040/4,876,848 to 2,331,504/4,876,848. The difference is **934/3763**.

[Combined PDF](pdf/volume.pdf) · [15 notes](#notes) · [Results and proofs](RESULTS.md) · [Lean coverage](FORMALIZATION.md) · [Open questions](STATUS.md)

Run from this folder with Python 3.11 or newer. The two coefficient vectors agree and the output includes `gap 934/3763`.

```text
python -I -B -X utf8 check.py examples
```

**[1.2](RESULTS.md#item-1-2)** · [Note p. 1](pdf/01.pdf#page=1) · [Volume p. 2](pdf/volume.pdf#page=2) · [TeX L34](notes/01.tex#L34) · [Lean partial](FORMALIZATION.md#item-1-2) · [Exact gap](lean/counts/MatchingEdgeResponse/Exact.lean#L72)

Lean verifies the exact gap. The sampling argument is on paper. [Theorem 1.4](pdf/volume.pdf#page=3) gives a separate strict bound. [Sharpness](FORMALIZATION.md#item-1-5) still needs two convergence inputs in Lean.

## Four routes

- **1–3 · Identification and bounds.** Suppose all gains exceed one. A single baseline can lower the marked occupancy while raising the mean count and the probability of a nonempty matching exactly when the minimum alternating gain ratio L is below one. **[2.5](RESULTS.md#item-2-5)** · [Note p. 3](pdf/02.pdf#page=3) · [Volume p. 7](pdf/volume.pdf#page=7) · [TeX L66](notes/02.tex#L66) · [Lean exact](FORMALIZATION.md#item-2-5)
- **4–6 · Patterns and rates.** At B = 1 and q = .195, two pairs on 1,152 edges have identical input pair tables at every lag. The difference in mean site total variation lies in [27684702413, 27684702414] × 10⁻¹⁵. **[5.1](RESULTS.md#item-5-1)** · [Note p. 1](pdf/05.pdf#page=1) · [Volume p. 26](pdf/volume.pdf#page=26) · [TeX L9](notes/05.tex#L9) · [Lean partial](FORMALIZATION.md#item-5-1) · [Exact calculation](certificates/homometry.py)

  For each Q in (0,1) and each ordered pair of positive finite decay rates, the construction chooses a finite strip. At the scale ceiling, late even and odd winning intervals shrink at the respective exponential rates with a linear prefactor. The topology can depend on the pair. **[6.9](RESULTS.md#item-6-9)** · [Note p. 8](pdf/06.pdf#page=8) · [Volume p. 59](pdf/volume.pdf#page=59) · [TeX L304](notes/06.tex#L304) · [Lean partial](FORMALIZATION.md#item-6-9)

  The formal results concern selectors and ideal losses. The graph construction and stationary comparison are on paper.
- **7–11 · Physical models.** Follow [the clamp](pdf/volume.pdf#page=81) to [finite pools](pdf/volume.pdf#page=97) and [conditional pose tests](FORMALIZATION.md#item-9-2). The pose integrals need separate enclosures.
- **12–15 · Input laws and response.** Start with [single replacements](pdf/volume.pdf#page=114) and follow the [signed response tests](RESULTS.md#note-15). General L and unrestricted P1–P3 remain open.

## Notes

1. [Identical count laws and a sharp edge discrepancy](pdf/01.pdf) · [Results](RESULTS.md#note-1)
2. [When a strengthening bond loses occupancy](pdf/02.pdf) · [Results](RESULTS.md#note-2)
3. [Partner redistribution on finite networks](pdf/03.pdf) · [Results](RESULTS.md#note-3)
4. [Optimal partner patterns on a cycle](pdf/04.pdf) · [Results](RESULTS.md#note-4)
5. [Pair data, observed labels and cancellation](pdf/05.pdf) · [Results](RESULTS.md#note-5)
6. [Parity rates on periodic matching strips](pdf/06.pdf) · [Results](RESULTS.md#note-6)
7. [When do crowders favour a two-ended bridge?](pdf/07.pdf) · [Results](RESULTS.md#note-7)
8. [Linkage, correlated bridges and finite pools](pdf/08.pdf) · [Results](RESULTS.md#note-8)
9. [Three sites and the limits of product weights](pdf/09.pdf) · [Results](RESULTS.md#note-9)
10. [Connected bodies, shielding and fixed-count clustering](pdf/10.pdf) · [Results](RESULTS.md#note-10)
11. [Capture scales and numerical comparisons](pdf/11.pdf) · [Results](RESULTS.md#note-11)
12. [Tests on the full set of input laws](pdf/12.pdf) · [Results](RESULTS.md#note-12)
13. [Matrix tests for optimal matching inputs](pdf/13.pdf) · [Results](RESULTS.md#note-13)
14. [Perfect matchings and oscillatory wall losses](pdf/14.pdf) · [Results](RESULTS.md#note-14)
15. [Signed responses at a single change of phase](pdf/15.pdf) · [Results](RESULTS.md#note-15)

## Working locally

[Python API](API.md) · [Tests and certificates](CHECKS.md) · [Lean replay](lean/README.md) · [Source notices](NOTICES.md)

After extraction, open [index.html](index.html) in a browser to search and filter offline. On GitHub use the [Markdown directory](RESULTS.md).
