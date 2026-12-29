# Dependencies and methods

The importable package and base checks use the Python standard library. Optional arithmetic scripts use NumPy, SymPy and Node.js as indicated in [CHECKS.md](CHECKS.md). They are not bundled. Source builds use pdfLaTeX, Latin Modern, AMS packages, mathtools, booktabs, graphicx, hyperref, geometry and microtype. PDF fonts are embedded by TeX Live.

The finite checkers include adaptations of earlier project calculations. The following references give context for methods used in the notes. The proofs and programs can be read offline.

* F. Bencs, Christoffel–Darboux Type Identities for the Independence Polynomial, arXiv 1409.2527, proof of Theorem 1.4. Alternating connected components in cross products.
* A. Sinclair, P. Srivastava, D. Štefankovič and Y. Yin, Spatial mixing and the connective constant: Optimal bounds, arXiv 1410.2595. Recursive correlation estimates.
* S. N. Cohen and E. Fausti, Hyperbolic contractivity and the Hilbert metric on probability measures, arXiv 2309.02413. The sharp conversion from a multiplicative range to total variation.
* Fisher and Selke, Physical Review Letters 44, 1502 (1980), and Fisher and Szpilka, Physical Review B 36, 644 (1987). Commensurate phases and interface comparisons.
* K. Bezdek and R. Connelly, Pushing disks apart: the Kneser–Poulsen conjecture in the plane, Theorem 2 and Corollary 4. The volume derivative of Csikós and small configurations.
* D. Marenduzzo, C. Micheletti and P. R. Cook, Biophysical Journal 90, 3712–3721 (2006), equations 1, 4 and 6. Ideal depletion and loop estimates.
* Jung, Sadeghi and Ha, Scientific Reports (2024), Table 1, equations 1–2 and Figures 5–6. The model length and energy conventions and distance-based cluster comparison.

The string geometry and balance coefficient in Note 7 are prescribed model inputs. The references above supply background and parameter conventions. The Lean sources depend on Lean and mathlib. No compiler, compiled library or dependency source tree is distributed. Component version files record the expected revisions.

No license is granted here.
