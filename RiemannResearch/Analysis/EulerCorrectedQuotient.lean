import RiemannResearch.Analysis.EulerCorrectedZeta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Euler approximation on a regular compact contour

Fix a compact set K in Re s ≥ 1/2 avoiding the pole. The pointwise Euler
remainder gives a uniform estimate O_K(Q^(−1/2)) for the values. If ζ
is nonzero on K, its modulus has a positive minimum there (for nonempty
K), and the approximants eventually stay uniformly separated from zero.
Conversely such separation implies nonvanishing of ζ by pointwise convergence.

On this fixed K, the logarithmic derivative of the approximant is then
continuous and differs from ζ'/ζ by at most C_K Q^(−Re s) log(2Q). The
dependence on Re s is retained pointwise, so multiplication by a kernel
bounded by Q^(Re s − 1/2) still gives an error tending uniformly to zero.
The constants and onset depend on the compact set. This is an approximation
theorem at a fixed regular contour, with no estimate for growth of the
exact signed trace. The approximation itself is defined in
`EulerCorrectedZeta`.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.EulerCorrectedZeta

private theorem compact_norm_bound {K : Set ℂ} (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ K, ‖s‖ ≤ B := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (show ContinuousOn (fun s : ℂ => s) K from
    continuous_id.continuousOn)
  exact ⟨max B 0,le_max_right _ _,fun s h => (hB s h).trans (le_max_left _ _)⟩

/-- Value convergence is uniform even when K contains a zero. -/
theorem compact_value_error {K : Set ℂ} (hK : IsCompact K)
    (hs : ∀ s ∈ K, (1/2 : ℝ) ≤ s.re ∧ s ≠ 1) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ Q : ℕ in atTop, ∀ s ∈ K, ‖riemannZeta s - zetaApprox Q s‖ < ε := by
  obtain ⟨B,hB,hb⟩ := compact_norm_bound hK
  have hx : Tendsto (fun Q : ℕ => (Q:ℝ)^(-(1/2:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun Q : ℕ => (1+2*B)*(Q:ℝ)^(-(1/2:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hx.const_mul (1+2*B)
  filter_upwards [eventually_ge_atTop (1:ℕ), ht.eventually (eventually_lt_nhds he)] with Q hQ hsmall
  intro s h
  obtain ⟨hσ,h1⟩ := hs s h
  calc
    _ ≤ (1+2*‖s‖)*(Q:ℝ)^(-s.re) := value_error hQ hσ h1
    _ ≤ (1+2*B)*(Q:ℝ)^(-(1/2:ℝ)) := mul_le_mul
      (by linarith only [hb s h])
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hQ) (neg_le_neg hσ))
      (by positivity) (by positivity)
    _ < ε := hsmall

theorem tendsto_zetaApprox {s : ℂ} (hs : (1/2 : ℝ) ≤ s.re) (hs1 : s ≠ 1) :
    Tendsto (fun Q => zetaApprox Q s) atTop (𝓝 (riemannZeta s)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have h : ∀ z ∈ ({s} : Set ℂ), (1/2 : ℝ) ≤ z.re ∧ z ≠ 1 := by
    rintro z rfl
    exact ⟨hs, hs1⟩
  filter_upwards [compact_value_error isCompact_singleton h he] with Q hQ
  rw [dist_comm, dist_eq_norm]
  exact hQ s (Set.mem_singleton s)

/-- On a compact set avoiding the pole and all zeros, the exact denominator
has a uniform positive lower bound. -/
theorem compact_zeta_lower {K : Set ℂ} (hK : IsCompact K)
    (hs : ∀ s ∈ K, s ≠ 1 ∧ riemannZeta s ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ K, δ ≤ ‖riemannZeta s‖ := by
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨1,one_pos,by simp [h]⟩
  have hc : ContinuousOn riemannZeta K := fun s hx =>
    (analyticAt_riemannZeta (hs s hx).1).continuousAt.continuousWithinAt
  obtain ⟨a,ha,hmin⟩ := hK.exists_isMinOn h hc.norm
  exact ⟨‖riemannZeta a‖, norm_pos_iff.mpr (hs a ha).2, fun _ hx => hmin hx⟩

/-- The same compact set eventually keeps the Euler denominators away from zero. -/
theorem compact_denominator_lower {K : Set ℂ} (hK : IsCompact K)
    (hs : ∀ s ∈ K, (1/2 : ℝ) ≤ s.re ∧ s ≠ 1 ∧ riemannZeta s ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ Q : ℕ in atTop, ∀ s ∈ K, δ ≤ ‖zetaApprox Q s‖ := by
  obtain ⟨a,ha,hl⟩ := compact_zeta_lower hK fun s h => (hs s h).2
  refine ⟨a/2,half_pos ha,?_⟩
  have hd := compact_value_error hK (fun s h => ⟨(hs s h).1, (hs s h).2.1⟩) (half_pos ha)
  filter_upwards [hd] with Q hQ
  intro s h
  linarith only [norm_sub_norm_le (riemannZeta s) (zetaApprox Q s), hl s h, hQ s h]

theorem compact_denominator_lower_iff {K : Set ℂ} (hK : IsCompact K)
    (hs : ∀ s ∈ K, (1/2 : ℝ) ≤ s.re ∧ s ≠ 1) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ Q : ℕ in atTop, ∀ s ∈ K, δ ≤ ‖zetaApprox Q s‖) ↔
      ∀ s ∈ K, riemannZeta s ≠ 0 := by
  constructor
  · rintro ⟨δ,hd,hgap⟩ s h
    have hz := (tendsto_zetaApprox (hs s h).1 (hs s h).2).norm
    exact norm_pos_iff.mp (hd.trans_le (ge_of_tendsto hz (hgap.mono fun Q hQ => hQ s h)))
  · intro hn
    exact compact_denominator_lower hK fun s h => ⟨(hs s h).1,(hs s h).2,hn s h⟩

theorem continuousOn_zetaQuotient {K : Set ℂ}
    (hs : ∀ s ∈ K, (1/2 : ℝ) ≤ s.re ∧ s ≠ 1 ∧ riemannZeta s ≠ 0) :
    ContinuousOn (fun s => deriv riemannZeta s / riemannZeta s) K := by
  intro s h
  have ha := analyticAt_riemannZeta (hs s h).2.1
  exact (ha.deriv.continuousAt.div ha.continuousAt (hs s h).2.2).continuousWithinAt

/-- Weighted quotient perturbation after bounding the exact logarithmic
derivative and the approximate denominator. -/
private theorem quotient_bound {u v a b : ℂ} (hu : u ≠ 0)
    {D E B : ℝ} (hD : 0 < D) (hv : D ≤ ‖v‖) (hB : 0 ≤ B)
    (ha : ‖a/u‖ ≤ B) (h1 : ‖a-b‖ ≤ E) (h2 : ‖u-v‖ ≤ E) :
    ‖a/u - b/v‖ ≤ ((1+B)/D)*E := by
  have hv0 := norm_pos_iff.mp (hD.trans_le hv)
  have he : (a/u - b/v)*v = (a-b) - (a/u)*(u-v) := by
    field_simp <;> ring
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hD).mpr
  calc
    _ ≤ ‖a/u - b/v‖ * ‖v‖ := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
    _ = ‖(a-b) - (a/u)*(u-v)‖ := by rw [← norm_mul, he]
    _ ≤ ‖a-b‖ + ‖a/u‖ * ‖u-v‖ := by
      simpa only [norm_mul] using norm_sub_le (a-b) ((a/u)*(u-v))
    _ ≤ E + B*E := add_le_add h1 (mul_le_mul ha h2 (norm_nonneg _) hB)
    _ = _ := by ring

/-- The fixed-compact estimate retains the factor Q^(−Re s) before the
row kernel is applied. Both the constants and the eventual threshold may
depend on K. -/
theorem compact_quotient_error {K : Set ℂ} (hK : IsCompact K)
    (hs : ∀ s ∈ K, (1/2 : ℝ) ≤ s.re ∧ s ≠ 1 ∧ riemannZeta s ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Q : ℕ in atTop,
      ContinuousOn (fun s => deriv (zetaApprox Q) s / zetaApprox Q s) K ∧
      ∀ s ∈ K, ‖deriv riemannZeta s / riemannZeta s - deriv (zetaApprox Q) s / zetaApprox Q s‖ ≤
        C * Real.exp (-s.re * Real.log Q) * Real.log (2 * (Q:ℝ)) := by
  obtain ⟨D,hD,hdenom⟩ := compact_denominator_lower hK hs
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (continuousOn_zetaQuotient hs)
  obtain ⟨M,hM,hm⟩ := compact_norm_bound hK
  let L := max B 0
  have hL : 0 ≤ L := le_max_right _ _
  let A := 20 * (1 + M)
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨((1+L)/D)*A,by positivity,?_⟩
  have ht : Tendsto (fun Q : ℕ => Real.log (Q:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hdenom, eventually_ge_atTop (1:ℕ), ht.eventually_ge_atTop 1] with Q hg hQ hlog
  constructor
  · intro s h
    have ha := analyticAt_zetaApprox hQ (show 0 < s.re by linarith only [(hs s h).1]) (hs s h).2.1
    exact (ha.deriv.continuousAt.div ha.continuousAt (norm_pos_iff.mp (hD.trans_le (hg s h)))).continuousWithinAt
  intro s h
  have hq : 0 < (Q:ℝ) := by exact_mod_cast (show 0 < Q from hQ)
  obtain ⟨hσ,h1,hz⟩ := hs s h
  have hp := value_error hQ hσ h1
  have hd := deriv_error hQ hσ h1
  have hrpow : (Q:ℝ)^(-s.re) = Real.exp (-s.re * Real.log Q) := by
    rw [Real.rpow_def_of_pos hq, mul_comm]
  rw [hrpow] at hp hd
  let l := Real.log (2*(Q:ℝ))
  have hlog' : Real.log (Q:ℝ) ≤ l := Real.log_le_log hq (by linarith)
  have hl : 1 ≤ l := hlog.trans hlog'
  let E := A*l*Real.exp (-s.re * Real.log Q)
  have h1' : ‖riemannZeta s - zetaApprox Q s‖ ≤ E := by
    refine hp.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    calc
      _ ≤ A := by unfold A; linarith only [hm s h,hM]
      _ = A*1 := (mul_one _).symm
      _ ≤ A*l := mul_le_mul_of_nonneg_left hl hA
  have h2' : ‖deriv riemannZeta s - deriv (zetaApprox Q) s‖ ≤ E := by
    refine hd.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    calc
      _ ≤ (10*(1+M)) * (2*l) := mul_le_mul (by linarith only [hm s h])
        (by linarith only [hlog',hl]) (by linarith only [hlog]) (by positivity)
      _ = A*l := by unfold A; ring
  have hh : ‖deriv riemannZeta s / riemannZeta s‖ ≤ L := (hB s h).trans (le_max_left _ _)
  calc
    _ ≤ ((1+L)/D)*E := quotient_bound hz hD (hg s h) hL hh h2' h1'
    _ = _ := by unfold E l; ring

#print axioms compact_denominator_lower_iff
#print axioms compact_quotient_error

end RiemannResearch.Analysis.EulerCorrectedZeta
