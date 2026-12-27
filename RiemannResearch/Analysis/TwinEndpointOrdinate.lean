import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.TwinEndpointMasks
import RiemannResearch.Analysis.MellinTwinZeroTest
import RiemannResearch.Analysis.MellinPrimeResolvent
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.TwinPowerTransfer
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

/-!
# The two endpoint masks on actual zeta ordinates

Squarefree coefficients remove the proper prime powers before the
character contrast. The resulting polynomial in Fourier readings has
degree two. Only a finite number of frequencies is used at each cutoff.
-/

namespace RiemannResearch.Analysis.TwinEndpointMasks
noncomputable section
open CalibratedTwins Filter Finset MellinPrimeResolvent
open scoped Topology

def filtered (T : ℝ) (n : ℕ) : ℝ :=
  if Squarefree n then zeroCoeff T n else 0

theorem filtered_limit (n : ℕ) :
    Tendsto (fun T => filtered T n) atTop (𝓝 (indicator n)) := by
  by_cases hp : n.Prime
  · have hs : Squarefree n := hp.prime.squarefree
    simpa only [filtered, if_pos hs, indicator, if_pos hp, prime_one hp] using zeroCoeff_limit n
  rw [indicator, if_neg hp]
  by_cases hs : Squarefree n
  · have hnp : ¬ IsPrimePow n := by
      intro h
      obtain ⟨p,k,ha,hk,rfl⟩ := (TwinPowerTransfer.proper_iff n).mp ⟨h,hp⟩
      have hd : p * p ∣ p ^ k := by rw [← sq]; exact pow_dvd_pow p hk
      exact ha.prime.not_isUnit (hs p hd)
    simpa only [filtered, if_pos hs, coeff, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp,
      zero_div] using zeroCoeff_limit n
  simp only [filtered, if_neg hs]
  exact tendsto_const_nhds

def quadratic (N : ℕ) (T : ℝ) : ℝ :=
  ∑ n ∈ range N, chi n * (filtered T n * (filtered T (n - 2) - filtered T (n + 2)))

theorem quadratic_limit (N : ℕ) :
    Tendsto (quadratic N) atTop (𝓝 (contrast N)) := by
  unfold quadratic contrast
  apply tendsto_finsetSum
  intro n _
  have he : diff n = indicator n * (indicator (n - 2) - indicator (n + 2)) := by
    unfold diff A B
    ring
  rw [he]
  exact ((filtered_limit n).mul ((filtered_limit (n - 2)).sub
    (filtered_limit (n + 2)))).const_mul (chi n)

theorem quadratic_iff :
    (∀ b : ℝ, ∀ᶠ N : ℕ in atTop, ∀ᶠ T : ℝ in atTop, b < quadratic N T) ↔ Twins := by
  rw [← contrast_top_iff]
  constructor
  · intro h
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [h b] with N hN
    exact ge_of_tendsto (quadratic_limit N) (hN.mono (fun _ hh => hh.le))
  · intro h b
    filter_upwards [h.eventually (eventually_gt_atTop b)] with N hN
    exact (quadratic_limit N).eventually (lt_mem_nhds hN)

end
end RiemannResearch.Analysis.TwinEndpointMasks

run_cmd do
  for decl in [``RiemannResearch.Analysis.TwinEndpointMasks.filtered_limit,
      ``RiemannResearch.Analysis.TwinEndpointMasks.quadratic_limit,
      ``RiemannResearch.Analysis.TwinEndpointMasks.quadratic_iff] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
