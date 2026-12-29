# MatchLab 0.1.0 · Python API

[Home](README.md) · [Tests and numerical checks](CHECKS.md) · [Source](matchlab/__init__.py)

Python 3.11 or newer. Use the package directly from the repository root in a normal Python session.

```python
from fractions import Fraction
from matchlab import matching, cycle, cycle_tv

graph = [(0, 1, 1), (1, 2, Fraction(1, 2)), (2, 3, 1)]
result = matching(graph, (1, 2))
assert result.marginal == Fraction(1, 9)
z, probabilities = cycle([1, 2, 1, 2])
profile, peak, average = cycle_tv([1, 2, 1, 2], [2, 1, 2, 1])
```

* `matching(edges, target)` accepts an iterable of undirected triples with distinct hashable endpoints and a present target pair in either order. Omit isolated vertices. Disconnected components are allowed. The immutable result holds ascending matching-size weights in `coefficients`, their sum in `partition`, the expected size in `mean` and target occupancy in `marginal`. The empty matching has weight one. Divide coefficients by the partition to get probabilities.
* `cycle(weights)` returns the partition and all edge occupancies for a simple cycle of at least three vertices. Edge i joins i to i+1 modulo the length. `cycle_tv(first, second)` compares same-length lists at fixed labels. It returns each vertex's total variation over the two neighbours and vacancy, its maximum and its arithmetic mean.
* Use positive rational weights. Each numerator and denominator must be a positive non-Boolean integral value. All three interfaces use operator.index to convert both parts to unbounded Python integers before checking positivity or normalizing a Fraction. This includes fixed-width components inside an existing Fraction. Already rounded or overflowed inputs cannot be recovered. Convert decimals from strings with `Fraction("0.1")`. Floats and booleans raise TypeError. Loops, duplicate undirected edges, missing targets, nonpositive weights and invalid lengths raise ValueError. No implicit rounding is used.

The deletion recursion branches on the first available vertex, accumulating the unmatched subproblem and one shifted polynomial per possible partner. Fixing the target deletes both endpoints for its numerator. Worst case uses O(n² 2ⁿ) rational operations, O(n 2ⁿ) cached coefficients and linear recursion depth. Use small graphs. On cycles, prefix and suffix matrices give all marked traces with O(n) operations and storage. Integer bit length can still grow with n. The product model requires compatible weights as specified in [Note 9](pdf/09.pdf).

Regenerate the PDFs with `python -I -B -X utf8 build.py` using TeX Live 2024. The build reads the shared [style](notes/style.tex) and numbered sources, writes PDFs under pdf/ and creates a new intermediate directory beside this tree or in a sibling build/ directory. Allow write access there. No network or Lean installation is needed.
