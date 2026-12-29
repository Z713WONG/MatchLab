# Reproducing the calculations

Use the repository root, Python 3.12.10 and ordinary assertions for the arithmetic scripts. Replace python with the full path to the interpreter if needed. The base tests and examples have no external dependencies.

```text
python -I -B -X utf8 check.py
python -I -B -X utf8 check.py examples
```

[The tests](check.py) compare the [package](matchlab/__init__.py) to independent subset enumeration on all 63 nonempty supports of the complete four-vertex graph and check the cycle, path, six-vertex and twenty-edge examples. The examples include both coefficient vectors, partition, mean, labelled occupancy, maximum and mean site variation, gap 934/3763 and a path example. Equality is exact. Invalid targets, graphs and weights are regression cases.

## Optional arithmetic

Run each Python file below with the same flags, for example `python -I -B -X utf8 certificates/eight.py`. Use `node certificates/interfaces.mjs` for the single JavaScript file. Each source supplies its inputs and expected inequalities. A failed assertion or nonzero exit invalidates that run. Run in sequence. Allow several minutes for all checks, including about two minutes and at least 1 GB of available memory for the largest potential calculation. Times vary by machine. The additional runtimes tested were NumPy 2.5.4, SymPy 1.14.0 and Node.js 24.18.0.

The certificate tests use exact comparisons, including comparisons of outward bounds, with no accepted tolerance for a failed inequality. For floating interval operations assume IEEE 754 binary64, round to nearest, correctly rounded basic arithmetic and square root, gradual underflow and adjacent representable endpoints as used in the source. Do not enable fast math. Diagnostic decimals and timings do not enter a certificate. See the [result index](RESULTS.md) for the reductions, domains, endpoint rules and sources.

| Input and expected check | Program | Extra runtime |
|---|---|---|
| Even-ring weights at budget four, 28 terminal boxes, upper bound below 0.81 | [ring_bound.py](ring_bound.py) | NumPy |
| Local corner polynomials and adjacent-pair threshold, coefficient signs | [corners.py](certificates/corners.py) | SymPy |
| Unit-ceiling pure periods and scalar crossings, signed brackets | [scalar.py](certificates/scalar.py) | NumPy |
| Three closed rectangles, separation inequalities for all admitted words | [rectangles.py](certificates/rectangles.py) | NumPy |
| Narrow spacing-eight interval, potential inequalities and exact integer comparisons | [eight.py](certificates/eight.py) | NumPy |
| Three allowed spacings and complementary pairs, restricted separation | [interfaces.mjs](certificates/interfaces.mjs) | Node.js |
| Pair tables, finite words, layer and gap identities | [homometry.py](certificates/homometry.py) | Standard library |
| Four twelve-letter words, enclosing the bulk difference | [twelve.py](certificates/twelve.py) | Standard library |
| Six-vertex port observables and tied labels, symbolic identities | [ports.py](certificates/ports.py) | SymPy |
| Fifteen-vertex construction, root and second-order signs | [tangent.py](certificates/tangent.py) | Standard library |
| Hard reference, nonzero rank witness by reduction of rational expressions | [walljets.py](certificates/walljets.py) | Standard library |
| Cells of sizes 50, 106 and 126, positive edges, controls and exact pivots | [strips.py](certificates/strips.py) | Standard library |
| Equal-core integrals, sharp threshold bracket and contact value between 1.2901331567 and 1.2901331570 | [bridge_check.py](certificates/bridge_check.py) | Standard library |
| Six chemical calibrations, signs at bracket endpoints | [chemical_check.py](certificates/chemical_check.py) | Standard library |
| Rational capture coefficient and slice signs | [length_check.py](certificates/length_check.py) | Standard library |
| Spacing derivative inequalities on the specified domain | [spacing_check.py](certificates/spacing_check.py) | Standard library |
| Signed Gaussian moments, finite lengths, log and affinity coefficients | [gaussian_check.py](certificates/gaussian_check.py) | Standard library |
| Sector boxes in millionths, signs, roots, caps and mask controls conditional on those boxes | [pose_boxes.py](pose_boxes.py) | Standard library |
| Four-sphere integral and all 1,820 fixed-count placements | [geometry_check.py](geometry_check.py) | Standard library |
| Rational triangle construction and graph lower bound above 0.8101, then the numerical comparisons below | [comparisons.py](comparisons.py) | Standard library |

## Numerical checks in Note 11

Run `python -I -B -X utf8 comparisons.py`. Only the initial triangle test uses exact arithmetic. The remaining tests reproduce selected numerical transformations. Their tolerances are regression tolerances. They do not bound integration errors or certify the supplied geometric inputs.

* The functions closure and response use nested Simpson sums on the displayed patch interval with 64 and 128 subdivisions per dimension. The two responses agree within 0.000001 across resolutions and within 0.00005 of 1.3091 and 1.0465 respectively.
* The function neighbor evaluates three supplied volume triples with the two stated binding factors. Absolute tolerance is 0.00001 for all six ratios.
* The script checks the two onset fractions within 0.00005, signed slope sums within 0.00000001, and both register error directions at the displayed rounded inputs.
* Two log comparisons from the supplied ratios have absolute tolerance 0.00001. Density extrapolations, empirical error bars, fine percentages and extrapolated phase boundaries have no certification from these tests.

Some checkers load adjacent arithmetic modules. Keep the tree intact. The document build and arithmetic checks need no remote data or proof assistant.

## Additional checks in this edition

The ten tests in [check.py](check.py) include an optional NumPy test. Without NumPy that method reports a skip. The fixed-width cases use signed and unsigned integers and prebuilt fractions. Two disjoint edges of weight 2³² have coefficients (1, 2³³, 2⁶⁴), partition (1 + 2³²)², one-edge marginal 2³²/(1 + 2³²) and mean twice that value. For cycles the reference calculation enumerates disjoint subsets in native arithmetic and sums half the three absolute changes after a one-edge rotation.

- Run [bounds.py](certificates/bounds.py) with the same isolated Python flags. It checks the kink, sample reset identities and detached sectors, both closure comparisons and the independent-pool bounds. The first examples test algebra only. Uniformity in the gap length comes from the proof. The pool inequalities use rational Taylor endpoints, a geometric remainder majorant, Machin's identity and one-sided root bounds. The smallest allowed scale controls the Gaussian floor and open denominator.
- Run [fine.py](certificates/fine.py) with NumPy for the final strict comparison in Note 7. It recomputes the capture interval and covers a whole quadrant with 24000 steps per diameter, using symmetry along the diagonal. For each square it rounds three half-widths upward, checks the integer squares and sums the increasing slice saving. Chunk sums fit in signed 64 bits and the accumulator is unbounded. The conversion from the integer sum uses a lower bound for pi from Machin’s identity. Only the first percentage has this extra one-sided check.
- [Lean reproduction](lean/README.md) is separate. After local extraction the [offline index](index.html) links each statement to its current evidence and any remaining mathematical gap.

## Proof tests

Use [the offline replay instructions](lean/README.md) with the [16 independent pairs](lean/CONTROLS.md). The replay and its regressions use explicit checks under both regular and optimized Python. Keep assertions enabled for the separate numerical scripts.
