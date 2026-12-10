# Sources of the Wiener construction

The physical-clock construction in `RiemannResearch/Analysis/PhysicalWienerPassageRows.lean` uses the continuous Brownian modification over the canonical Gaussian process. This directory contains its transitive Lean imports from the following two projects.

* [Brownian Motion at 5077304](https://github.com/RemyDegenne/brownian-motion/tree/5077304f5e73da8d521fe2e9102b4e7b2eec6e10).
* [Kolmogorov Extension at 7d76e18](https://github.com/RemyDegenne/kolmogorov_extension4/tree/7d76e184c3d2138a2741baf923b57e9a01b9cf25).

The project-local module prefix keeps Lake and Bazel on the same sources. Each file retains its upstream copyright and authorship. Both projects distribute their source under the [Apache License 2.0](LICENSE.md).

The project uses mathlib’s existing `Set.indicator_apply_apply` where the upstream snapshot defined the same lemma locally.
