# Computing piecewise FIFO limit languages with cyclic message routes

[Zenodo DOI](https://doi.org/10.5281/zenodo.25741725)

**Independent preprint · 2026-12-29** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

[Ghafari et al., after Theorem 5.13](https://www.cs.utexas.edu/~tocl/a/465ghafari.pdf#page=21). The manuscript gives a construction of the full joint limit language for arbitrary communication cycles, including conditional transfers. Four supporting results are checked in Lean; the algorithm and completeness proof are on paper.

[Ghafari 等，定理 5.13 后](https://www.cs.utexas.edu/~tocl/a/465ghafari.pdf#page=21)。论文给出允许任意通信环及条件转发的联合极限语言构造。Lean 核验四项支撑结果，主算法与完备性为纸面证明。

## Verification

Lean 4.37.0 with Std: Excursion.overtake, Lift.threeRows, Routing.projectRun and Routing.sweep use only standard axioms. Seven finite cyclic routing regressions passed. Component classification, Ramsey extraction, certificate completeness and reduction to languages are not formalized.

[Lean source](Key.lean) · [Reproduction log](VERIFICATION.txt). The manuscript is not an end-to-end Lean proof. This AI-assisted preprint has not been peer reviewed. The venues cited below are sources of the questions, not publication venues for this work. No priority claim is made.

## Problem sources and related work

- [Ghafari, Gurfinkel, Klarlund and Trefler, ACM Trans. Comput. Logic 13(1), 7:1–7:33 (2012), §5, public manuscript p. 21](https://www.cs.utexas.edu/~tocl/a/465ghafari.pdf#page=21)
- [Reachability Problems in Piecewise FIFO Systems](https://doi.org/10.1145/2071368.2071375)

## Reproduce

Use the pinned Lean toolchain via elan, Python 3.10+ for any finite tests, and Tectonic for the PDF.

```sh
sh verify.sh
tectonic --untrusted paper/main.tex
```

## Citation and rights

See [citation metadata](CITATION.cff) and the [license](LICENSE). Copyright © 2026 Yuanhongde Wang. All rights reserved.
