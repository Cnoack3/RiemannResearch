import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.RunPrimeCriterion
import RiemannResearch.Analysis.RunTransfer
import RiemannResearch.Analysis.RunPrimeReading
import RiemannResearch.Analysis.LinearPowerDefect
import RiemannResearch.Analysis.ShortHeatDeterminant
import RiemannResearch.Analysis.HeatDeterminantRate
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCoshMass
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Determinant blocks from the fixed-slope comparison

At slope k² the fixed rectangle includes all positive ordinates through 2k².
Those above 2k decay as the base center increases. Removing them reduces
the number of tests to O(k log k). The two cofinal quantifiers must remain
in order. The center is not prescribed to be k⁴.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.PrimeRuns
open ActualZeroOrdinate PrimePhasePassage.SharedArray
open GaussianPrimePowerTest LinearPowerDefect

/-- A fixed center increment and the exponent of a single zero. -/
def modeAtom (j : ℕ) (t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (↑(t * rate j z) + ↑(t * freq j z) * Complex.I)

theorem modeAtom_norm (j : ℕ) (t : ℝ) (z : ℂ) :
    ‖modeAtom j t z‖ = Real.exp (t * rate j z) := by
  simp [modeAtom,Complex.norm_exp]

/-- Only the copies up to 2k are needed in a block. -/
def truncatedTrace (k : ℕ) (t : ℝ) :=
  ∑ z ∈ modes k, Real.exp (t * rate (k^2) z) * wave (k^2) t z

theorem truncatedTrace_powers (k : ℕ) (t : ℝ) (m : ℕ) :
    truncatedTrace k ((m:ℝ)*t) =
      2 * ∑ i : Copies (2*(k:ℝ)), (modeAtom (k^2) t i.1.1 ^ m).re := by
  classical
  have he (z : ℂ) : (modeAtom (k^2) t z ^ m).re =
      Real.exp ((m:ℝ)*t * rate (k^2) z) * Real.cos ((m:ℝ)*t * freq (k^2) z) := by
    rw [modeAtom, ← Complex.exp_nat_mul, Complex.exp_re]
    simp [← Complex.ofReal_natCast, Complex.mul_re, Complex.mul_im, mul_assoc]
  rw [truncatedTrace, modes, Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, he]
  rw [Finset.sum_subtype (p := fun z => z ∈ cutoff (2*(k:ℝ))) (cutoff (2*(k:ℝ))) (fun _ => Iff.rfl)
    (fun z => Real.exp ((m:ℝ)*t * rate (k^2) z) * wave (k^2) ((m:ℝ)*t) z)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  unfold wave
  ring

private theorem discarded_negative {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : z ∈ modes (k ^ 2)) (hne : z ∉ modes k) : rate (k^2) z < 0 := by
  obtain ⟨hz',hi,_⟩ := mem_cutoff.mp hz
  have hu : 2*(k:ℝ) < z.im := lt_of_not_ge fun h => hne (mem_cutoff.mpr ⟨hz',hi,h⟩)
  obtain ⟨_,h₁,h₂⟩ := hz'
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hpos : 0 < (k:ℝ) := by linarith
  rw [rate,Nat.cast_pow]
  have hsq : z.im^2 > 4*(k:ℝ)^2 := by nlinarith
  have hn : (z.re^2 - z.im^2 - 1/4) / (4*(k:ℝ)^2) < -(1/2) := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

theorem truncatedTrace_tail {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun t => runTrace (k^2) t - truncatedTrace k t) atTop (𝓝 0) := by
  classical
  have hsub : modes k ⊆ modes (k^2) := by
    apply ActualZeroCoshMass.cutoff_subset_of_le
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show k ≤ k^2 by nlinarith)) (by norm_num)
  have h (z : ℂ) (hz : z ∈ modes (k^2) \ modes k) :
      Tendsto (fun t => Real.exp (t * rate (k^2) z) * wave (k^2) t z) atTop (𝓝 0) := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hz
    simpa only [sub_zero] using mode_decay (k^2) z (discarded_negative hk h₁ h₂)
  have ht := tendsto_finsetSum _ h
  simpa only [runTrace,truncatedTrace,Finset.sum_sdiff_eq_sub hsub,Finset.sum_const_zero,sub_zero] using ht

theorem fixed_truncated_comparison {P : ℕ → ℝ → ℝ} (hp : FixedComparison P)
    {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun t => P (k^2) t - truncatedTrace k t) atTop (𝓝 (1/2)) := by
  have h := (hp (k^2) (by nlinarith)).add (truncatedTrace_tail hk)
  rw [add_zero] at h
  exact h.congr' (Eventually.of_forall fun t => by dsimp; ring)

private theorem all_multiples {p : ℝ → Prop} (hp : ∀ᶠ t in atTop, p t) :
    ∀ᶠ H : ℕ in atTop, ∀ r : ℕ, 0 < r → p ((r:ℝ) * H) := by
  obtain ⟨t,ht⟩ := eventually_atTop.mp hp
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop t] with H hH r hr
  exact ht _ (hH.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hr)))

/-- Normalized determinant defect at slope k² and center mH. -/
def blockDefect (P : ℕ → ℝ → ℝ) (k H m : ℕ) : ℝ :=
  P (k^2) ((m:ℝ)*H) ^ 2 - P (k^2) (((2*m:ℕ):ℝ)*H)

def IteratedBound (P : ℕ → ℝ → ℝ) (b τ : ℝ) : Prop :=
  ∃ᶠ k : ℕ in atTop, ∃ᶠ H : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ logHorizon 4 k →
    blockDefect P k H m ≤ τ * Real.exp ((((2*m:ℕ):ℝ)*H) * b)

/-- Half of the prescribed prime-only block, rounded down. -/
def halfBlock (k : ℕ) := logHorizon 4 k / 2

/-- A polynomial in the reciprocal squared radius. The coefficients
are signed, and the upper test allows cancellation between powers. -/
def signedBlock (P : ℕ → ℝ → ℝ) (k H : ℕ) (R : ℝ) : ℝ :=
  W (2 * halfBlock k) (fun m => blockDefect P k H m / R^(2*m))

def TriangleBound (P : ℕ → ℝ → ℝ) (b : ℝ) : Prop :=
  ∃ᶠ k : ℕ in atTop, ∃ᶠ H : ℕ in atTop, ∀ R : ℝ, 3 * Real.exp ((H:ℝ)*b) ≤ R →
    signedBlock P k H R ≤ (halfBlock k:ℝ)^2 / 2

private theorem fixed_triangle_violation {P : ℕ → ℝ → ℝ} (hp : FixedComparison P)
    {k : ℕ} (hk : 2 ≤ k) {z : ℂ} (hz : z ∈ modes k) {b : ℝ} (hb : 0 ≤ b)
    (hd : b < rate (k^2) z) (hJ : 10 * heatCount k ≤ logHorizon 4 k) :
    ∀ᶠ H : ℕ in atTop, ∃ R : ℝ,
      3 * Real.exp ((H:ℝ)*b) ≤ R ∧ ((halfBlock k:ℝ)^2 / 2) <
        signedBlock P k H R := by
  have ht := fixed_truncated_comparison hp hk
  have he : ∀ᶠ t : ℝ in atTop, |P (k^2) t - truncatedTrace k t| ≤ 1 := by
    filter_upwards [ht.eventually_const_lt (by norm_num : (-1:ℝ) < 1/2),
      ht.eventually_lt_const (by norm_num : (1:ℝ)/2 < 1)] with t hl hu
    exact abs_le.mpr ⟨hl.le,hu.le⟩
  have hv := tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr hd)
  filter_upwards [all_multiples he,hv.eventually_ge_atTop 2] with H hH hg
  let a : Copies (2*(k:ℝ)) := ⟨⟨z,hz⟩,⟨0,multiplicity_pos hz⟩⟩
  let w := fun i : Copies (2*(k:ℝ)) => modeAtom (k^2) H i.1.1
  let Q := fun r : ℕ => P (k^2) ((r:ℝ)*H)
  let s := Real.exp ((H:ℝ)*b)
  have hs : 1 ≤ s := Real.one_le_exp (mul_nonneg (by positivity) hb)
  have hl : 3 * s ≤ ‖w a‖ := by
    change 3 * Real.exp ((H:ℝ)*b) ≤ ‖modeAtom (k^2) H z‖
    rw [modeAtom_norm, ← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub]
    refine le_trans ?_ (Real.add_one_le_exp _)
    linarith only [hg]
  have hJ' : 5 * Fintype.card (Copies (2*(k:ℝ))) ≤ halfBlock k := by
    rw [card_copies]
    unfold halfBlock
    unfold heatCount at hJ
    omega
  have hQ (r : ℕ) (hr : 0 < r) (_ : PairedIndex (halfBlock k) r) :
      |Q r - 2 * ∑ i, (w i ^ r).re| ≤ s^r := by
    have hx := hH r hr
    rw [truncatedTrace_powers] at hx
    exact hx.trans (one_le_pow₀ hs)
  obtain ⟨R,hR,hbad⟩ := radius_defect w a (zero_lt_one.trans_le hs) hl Q _ hJ' hQ
  exact ⟨R,hl.trans hR,hbad⟩

theorem strip_of_triangle {P : ℕ → ℝ → ℝ} (hp : FixedComparison P)
    {b : ℝ} (hb : 0 ≤ b) (h : TriangleBound P b) :
    maximalDisplacement ≤ b := by
  have hr {T : ℝ} {z : ℂ} (hz : z ∈ cutoff T) : z.re - 1/2 ≤ b := by
    by_contra! hd
    have ht : Tendsto (fun k : ℕ => k^2) atTop atTop := tendsto_pow_atTop (by decide)
    have hz' := fixed_mode_above hz hd
    obtain ⟨k,hk,h₂,hN,⟨hm,_⟩,_,hd'⟩ := (h.and_eventually
      ((eventually_ge_atTop 2).and ((logHorizon_bounds logHorizon_four).and
        (hz'.and (ht.eventually hz'))))).exists
    obtain ⟨H,hg,R,hR,hbad⟩ := (hk.and_eventually
      (fixed_triangle_violation hp h₂ hm hb hd' hN.1)).exists
    exact hbad.not_ge (hg R hR)
  apply csSup_le (show positiveDisplacements.Nonempty from ⟨0,Or.inl rfl⟩)
  rintro _ (rfl|⟨T,ρ,hρ,rfl⟩)
  · exact hb
  · have hl := hr (reflect_mem hρ)
    rw [Zeta23.reflect_re] at hl
    exact abs_le.mpr ⟨by linarith only [hl],hr hρ⟩

theorem IteratedBound.triangle {P : ℕ → ℝ → ℝ} {b τ : ℝ}
    (h : IteratedBound P b τ) (hτ : τ ≤ 1/4) : TriangleBound P b := by
  apply h.mono
  intro k hk
  apply hk.mono
  intro H hH R hR
  have hpos : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hle : signedBlock P k H R ≤ W (2 * halfBlock k) (fun _ => 1/36) := by
    apply w_le
    intro m hm hM
    unfold halfBlock at hM
    have hd := hH m hm (by omega)
    rw [mul_assoc, Real.exp_nat_mul] at hd
    have hs := pow_le_pow_left₀ (by positivity) hR (2*m)
    rw [mul_pow] at hs
    have ht := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (by omega : 2 ≤ 2*m)
    have hu := mul_le_mul_of_nonneg_right ht
      (pow_nonneg (Real.exp_pos ((H:ℝ)*b)).le (2*m))
    apply (div_le_iff₀ (pow_pos hpos _)).mpr
    linarith only [hd,hs,hu,mul_le_mul_of_nonneg_right hτ
      (pow_nonneg (Real.exp_pos ((H:ℝ)*b)).le (2*m))]
  rw [w_const] at hle
  push_cast at hle
  linarith only [hle,sq_nonneg (halfBlock k:ℝ),Nat.cast_nonneg (α := ℝ) (halfBlock k)]

theorem strip_of_iterated_bound {P : ℕ → ℝ → ℝ} (hp : FixedComparison P)
    {b τ : ℝ} (hb : 0 ≤ b) (hτ : τ ≤ 1/4) (h : IteratedBound P b τ) :
    maximalDisplacement ≤ b :=
  strip_of_triangle hp hb (h.triangle hτ)

private theorem fixed_upper {P : ℕ → ℝ → ℝ} (hp : FixedComparison P)
    {j : ℕ} (hj : 4 ≤ j) {b : ℝ} (hb : maximalDisplacement ≤ b) :
    ∀ᶠ t : ℝ in atTop, |P j t - 1/2| ≤ Real.exp (t*b) / 16 := by
  have ht := hp j hj
  have hz := runTrace_small hj hb
  filter_upwards [ht.eventually_const_lt (by norm_num : (15:ℝ)/32 < 1/2),
    ht.eventually_lt_const (by norm_num : (1:ℝ)/2 < 17/32),
    hz.eventually_const_lt (by norm_num : (-1:ℝ)/32 < 0),
    hz.eventually_lt_const (by norm_num : (0:ℝ) < 1/32),
    eventually_ge_atTop (0:ℝ)] with t hl hu h₁ h₂ h₀
  rw [Real.exp_neg, ← div_eq_inv_mul,lt_div_iff₀ (Real.exp_pos _)] at h₁
  rw [Real.exp_neg, ← div_eq_inv_mul,div_lt_iff₀ (Real.exp_pos _)] at h₂
  have he := Real.one_le_exp (mul_nonneg h₀ (maximalDisplacement_nonneg.trans hb))
  rw [abs_le]
  constructor <;> linarith only [he,hl,hu,h₁,h₂]

private theorem iterated_upper {P : ℕ → ℝ → ℝ} (hp : FixedComparison P) {b : ℝ}
    (hb : maximalDisplacement ≤ b) {τ : ℝ} (hτ : τ = 1/4 ∨ (τ = 0 ∧ b = 0)) :
    IteratedBound P b τ := by
  apply Filter.Eventually.frequently
  filter_upwards [eventually_ge_atTop (2:ℕ)] with k hk
  apply Filter.Eventually.frequently
  filter_upwards [all_multiples (fixed_upper hp (by nlinarith : 4 ≤ k^2) hb)] with H h m hm _
  have hu := h (2*m) (by omega)
  have he : Real.exp ((((2*m:ℕ):ℝ)*H) * b) = Real.exp (((m:ℝ)*H)*b)^2 := by
    rw [sq,← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [he] at hu ⊢
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h m hm)
  have hl := (abs_le.mp hu).1
  let E := Real.exp (((m:ℝ)*H)*b)
  have hx : 0 ≤ E/16 + 1/2 - P (k^2) ((m:ℝ)*H) := by unfold E; linarith only [h₂]
  have hy : 0 ≤ E/16 + 1/2 + P (k^2) ((m:ℝ)*H) := by unfold E; linarith only [h₁]
  have hh := mul_nonneg hx hy
  unfold E at hh
  unfold blockDefect
  rcases hτ with rfl | ⟨rfl,rfl⟩
  · linarith only [hh,hl,sq_nonneg (Real.exp (((m:ℝ)*H)*b)-1),sq_nonneg (Real.exp (((m:ℝ)*H)*b))]
  · simp only [mul_zero,Real.exp_zero,one_pow,zero_mul] at hh hl ⊢
    linarith only [hh,hl]

theorem iterated_bound_iff_strip {P : ℕ → ℝ → ℝ} (hp : FixedComparison P)
    {b : ℝ} (hb : 0 ≤ b) :
    IteratedBound P b (1/4) ↔ maximalDisplacement ≤ b :=
  ⟨strip_of_iterated_bound hp hb le_rfl, fun hd => iterated_upper hp hd (Or.inl rfl)⟩

/-- The entire signed polynomial can be tested with a positive budget,
without a pointwise sign assumption on its coefficients. -/
theorem triangle_iff_strip {P : ℕ → ℝ → ℝ} (hp : FixedComparison P)
    {b : ℝ} (hb : 0 ≤ b) :
    TriangleBound P b ↔ maximalDisplacement ≤ b :=
  ⟨strip_of_triangle hp hb,
   fun hd => ((iterated_bound_iff_strip hp hb).mpr hd).triangle le_rfl⟩

theorem iterated_sign_iff_RH {P : ℕ → ℝ → ℝ} (hp : FixedComparison P) :
    IteratedBound P 0 0 ↔ RiemannHypothesis := by
  rw [← maximalDisplacement_eq_zero_iff_RH]
  exact ⟨fun h => le_antisymm (strip_of_iterated_bound hp le_rfl (by norm_num) h)
    maximalDisplacement_nonneg,fun hd => iterated_upper hp hd.le (Or.inr ⟨rfl,rfl⟩)⟩

/-- Prime sums only. The center H ranges over integers for each k separately. -/
def IteratedPrimeSign : Prop :=
  ∃ᶠ k : ℕ in atTop, ∃ᶠ H : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ logHorizon 4 k →
    let t := (m:ℝ)*H
    runPrimeSum (k^2) t ^ 2 + runPrimeSum (k^2) (2*t) ≤
      2 * runMain (k^2) t * runPrimeSum (k^2) t

theorem block_prime_identity (k H m : ℕ) :
    let t := (m:ℝ)*H
    blockDefect runReading k H m =
      (runPrimeSum (k^2) t ^ 2 + runPrimeSum (k^2) (2*t) -
        2 * runMain (k^2) t * runPrimeSum (k^2) t) / runScale (k^2) t ^ 2 := by
  have hm (j : ℕ) (t : ℝ) : runMain j (2*t) = runMain j t ^ 2 := by
    rw [runMain,runMain,sq,← Real.exp_add]
    congr 1
    ring
  have hs (j : ℕ) (t : ℝ) : runScale j (2*t) = runScale j t ^ 2 := by
    rw [runScale,runScale,sq,← Real.exp_add]
    congr 1
    ring
  have hr (j : ℕ) (t : ℝ) : runReading j t = (runMain j t - runPrimeSum j t) / runScale j t :=
    rfl
  dsimp only [blockDefect]
  rw [show ((2*m:ℕ):ℝ) * H = 2*((m:ℝ)*H) by push_cast; ring, hr,hr,hm,hs,div_pow,← sub_div]
  congr 1
  ring

/-- Apply to the repository's separate fixed-slope theorem
`PrimeRuns.prime_comparison`. No estimate uniform in the slope is used. -/
theorem iterated_prime_sign_iff_RH (hp : FixedComparison runReading) :
    IteratedPrimeSign ↔ RiemannHypothesis := by
  have h (k H m : ℕ) :
      blockDefect runReading k H m ≤ 0 ↔
        runPrimeSum (k^2) ((m:ℝ)*H) ^ 2 + runPrimeSum (k^2) (2*((m:ℝ)*H)) ≤
          2 * runMain (k^2) ((m:ℝ)*H) * runPrimeSum (k^2) ((m:ℝ)*H) := by
    rw [block_prime_identity, div_le_iff₀ (pow_pos (runScale_pos _ _) _), zero_mul, sub_nonpos]
  simpa only [IteratedBound,IteratedPrimeSign,zero_mul,h] using iterated_sign_iff_RH hp

/-- A prime-only criterion with the fixed-contour comparison supplied.
The arithmetic bound on the signed polynomial remains open. -/
theorem prime_triangle_iff_RH : TriangleBound runReading 0 ↔ RiemannHypothesis := by
  rw [triangle_iff_strip prime_comparison le_rfl, ← maximalDisplacement_eq_zero_iff_RH]
  exact ⟨fun h => le_antisymm h maximalDisplacement_nonneg, fun h => h.le⟩

#print axioms prime_triangle_iff_RH
#print axioms triangle_iff_strip
#print axioms iterated_bound_iff_strip
#print axioms iterated_prime_sign_iff_RH

end RiemannResearch.Analysis.PrimeRuns
