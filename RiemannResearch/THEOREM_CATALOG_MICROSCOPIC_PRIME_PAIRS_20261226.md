# Microscopic prime pairs and curvature

Module [MicroscopicPrimePairs](Analysis/MicroscopicPrimePairs.lean) in
`RiemannResearch.Analysis.MicroscopicPrimePairs`.

## Established results

- `lock_phase`, `lock_error`, `lock_response` give arbitrary fractional
  phases, the displacement bound and transfer for uniformly Lipschitz responses.
- `height_lower`, `window_nonneg`, `window_lower` give a compact detuning
  test for the actual dyadic height kernel.
- `prime_pair_bound`, `raw_diverges` give an unconditional lower bound
  and divergence on the actual prime band from T squared to T cubed.
- `central_diverges`, `sample_central`, `sample_diverges` extend the divergence
  to any positive normalized sampling of heights on the dyadic interval.
- `split_off`, `complement` retain the signed complement. Its divergence
  to negative infinity assumes a bounded upper estimate for the whole band.
- `cubic_remainder`, `curvature_gap` show how equal second moments and
  strict excess in the third moment defeat the curvature test for sufficiently
  small positive scales under explicit integrability conditions.

## Paper results and open estimates

[The arithmetic note](Analysis/MicroscopicPrimePairs.md) derives a normalized
leading limit, a smooth explicit-formula transfer and compensated localization
under RH. [The statistical note](Analysis/PairCurvatureCountermodel.md)
constructs an alternative process with sine pairs and a curvature deficit.
These constructions have not been formalized in full.

**Open.** The bounded signed fluctuation beyond ordinary Fourier support one,
the higher-order signed product estimates, the lower bound (22) and the
zeta GUE point-process limit remain unresolved here.
