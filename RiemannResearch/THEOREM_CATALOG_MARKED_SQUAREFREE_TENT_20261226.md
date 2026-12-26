# Marked squarefree tent

Mixed Research TP-01, paper-2667. The module `RiemannResearch.Analysis.MarkedSquarefreeTent` treats finite sets of labels.

- `marked_tent_product` expands the product of the smaller and larger masses into ordered contributions.
- `marked_powerset_erase` and `marked_powerset_sum` change summation order by marking one label inside and one outside a subset.
- `marked_tent_sum` applies this to the tent with an arbitrary signed coefficient and nonzero denominators.
- `tent_tail_mass` bounds the omitted absolute mass given a weighted moment bound.

Open analytic inputs include the translated Fourier sampling estimate, the sieve and Euler product bounds, the uniform exponential moment, and the signed balance among remaining sectors. The finite inequalities make no assertion of the twin-prime asymptotic.
