import RiemannResearch.Analysis.ContourFourierHardyLittlewood
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import RiemannResearch.Analysis.TwinDeltaVariation
import RiemannResearch.Analysis.TwinDivisorLiminf
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.TwinCRTConstant
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.PrimorialProjection
import RiemannResearch.Analysis.AllConductorPrimorial
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# Mellin recovery on separated twin bands

Source: Twin Primes From Zeta Bands, (1), (2), (7).
The analytic construction of the two smooth weights in (1) is an
explicit input. All occurrences count, even in the presence of
multiple zeros. No equality of ordinates across bands is possible
when the scale is positive.
-/
noncomputable section
open Filter Finset ArithmeticFunction
open scoped Topology ComplexConjugate ArithmeticFunction
namespace RiemannResearch.Analysis.MellinTwinBands
open ActualZeroOrdinate TwinPowerTransfer TwinDivisorProgressions
open CalibratedTwins (Twins count)
open ContourFourier (indicator HardyLittlewood remainder)
open TwinDelta (delta bit delta_sum)
open TwinCRT

def height (C : ℝ) (X : ℕ) : ℝ := C * X / Real.log (Real.log X)

def band (a b : ℝ) := univ.filter fun i : Copies b => a ≤ copyOrdinate b i

theorem separated {H : ℝ} {i : Copies (2 * H)} {j : Copies (4 * H)}
    (_hi : i ∈ band H (2 * H)) (hj : j ∈ band (3 * H) (4 * H)) :
    H ≤ copyOrdinate (4 * H) j - copyOrdinate (2 * H) i := by
  have hu : copyOrdinate (2 * H) i ≤ 2 * H := (mem_cutoff.mp i.1.property).2.2
  have hl := (mem_filter.mp hj).2
  linarith

abbrev Weights := ℕ → ℕ → ℝ → ℂ

def U (f : Weights) (X n : ℕ) (a b : ℝ) : ℂ :=
  ((-(2 * Real.pi * Real.sqrt n) / (X * Real.log n) : ℝ) : ℂ) *
    ∑ i ∈ band a b, f X n (copyOrdinate b i / X) *
      ZeroOrdinate.phase (Real.log n) (copyOrdinate b i)

def left (C : ℝ) (f : Weights) (X n : ℕ) :=
  U f X n (height C X) (2 * height C X)

def right (C : ℝ) (g : Weights) (X n : ℕ) :=
  U g X n (3 * height C X) (4 * height C X)

open Classical in
def mask (n : ℕ) : ℂ := if ∀ u j : ℕ, 2 ≤ u → 2 ≤ j → n ≠ u^j then 1 else 0

def target (n : ℕ) : ℂ := ((Λ n / Real.log n : ℝ) : ℂ)

theorem mask_target (n : ℕ) : mask n * target n = (indicator n : ℂ) := by
  classical
  by_cases hp : n.Prime
  · have hl := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hp.one_lt)
    have ht := (CalibratedTwins.prime_site (X := 0) hp.pos hp).2
    rw [mask,if_pos ht]
    simp [target,indicator,hp,vonMangoldt_apply_prime hp,div_self hl.ne']
  by_cases h : IsPrimePow n
  · obtain ⟨p,k,hp',hk,he⟩ := (proper_iff n).mp ⟨h,hp⟩
    have hm : ¬ (∀ u j : ℕ, 2 ≤ u → 2 ≤ j → n ≠ u^j) :=
      fun t => t p k hp'.two_le hk he.symm
    simp [mask,hm,indicator,hp]
  simp [target,vonMangoldt_eq_zero_iff.mpr h,indicator,hp]

theorem mask_error (n : ℕ) (u : ℂ) :
    ‖mask n * u - (indicator n : ℂ)‖ ≤ ‖u - target n‖ := by
  rw [← mask_target, ← mul_sub, norm_mul]
  unfold mask
  split <;> simp

theorem signed_error (a b c d : ℂ) :
    a * conj c - b * conj d =
      (a - b) * conj d + b * conj (c - d) + (a - b) * conj (c - d) := by
  rw [map_sub]
  ring

theorem product_error {a b c d : ℂ} {e : ℝ}
    (ha : ‖a - b‖ ≤ e) (hc : ‖c - d‖ ≤ e) (hb : ‖b‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    ‖a * conj c - b * conj d‖ ≤ 2*e + e^2 := by
  have he := (norm_nonneg _).trans ha
  rw [signed_error]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) (le_refl _)).trans ?_
  simp only [norm_mul,Complex.norm_conj]
  nlinarith [mul_le_mul ha hd (norm_nonneg _) he,
    mul_le_mul hb hc (norm_nonneg _) zero_le_one,
    mul_le_mul ha hc (norm_nonneg _) he]

def score (X : ℕ) (l r : ℕ → ℂ) : ℝ :=
  (∑ n ∈ block X, (mask n * l n) * conj (mask (n+2) * r (n+2))).re

def Q (C : ℝ) (f g : Weights) (X : ℕ) := score X (left C f X) (right C g X)

/-- Only the sampled consequences of the two uniform row estimates (1). -/
def Rows (C : ℝ) (f g : Weights) (X : ℕ) (e : ℝ) : Prop :=
  ∀ n ∈ block X, ‖left C f X n - target n‖ ≤ e ∧
    ‖right C g X (n+2) - target (n+2)‖ ≤ e

variable {C K : ℝ} {f g : Weights}

theorem score_exact (X : ℕ) : score X target target = delta X := by
  have hb : ∑ n ∈ block X, mask n * target n * conj (mask (n+2) * target (n+2)) =
      (delta X : ℂ) := by
    rw [delta_sum,Nat.cast_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [mask_target,mask_target]
    by_cases h1 : n.Prime <;> by_cases h2 : (n+2).Prime <;>
      simp [indicator,bit,h1,h2]
  rw [score,hb]
  simp

theorem block_error {X : ℕ} {e : ℝ} (h : Rows C f g X e) :
    |Q C f g X - delta X| ≤ X * (2*e + e^2) := by
  rw [← score_exact,Q,score,score,← Complex.sub_re,← sum_sub_distrib]
  refine (Complex.abs_re_le_norm _).trans ((_root_.norm_sum_le _ _).trans ?_)
  have hn (n : ℕ) : ‖(indicator n : ℂ)‖ ≤ 1 := by unfold indicator; split <;> simp
  calc
    _ ≤ ∑ _n ∈ block X, (2*e + e^2) := by
      refine sum_le_sum fun n hn' => ?_
      rw [mask_target,mask_target]
      exact product_error ((mask_error n _).trans (h n hn').1)
        ((mask_error (n+2) _).trans (h n hn').2) (hn n) (hn (n+2))
    _ = _ := by rw [sum_const,nsmul_eq_mul,PrimorialProjection.card_block]

def Approx (C K : ℝ) (f g : Weights) : Prop :=
  0 ≤ K ∧ ∀ᶠ X : ℕ in atTop, Rows C f g X (K / (X : ℝ)^4)

theorem power_limit (k : ℕ) (hk : k ≠ 0) (a : ℝ) :
    Tendsto (fun X : ℕ => a / (X : ℝ)^k) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hk).comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))

theorem recovery (h : Approx C K f g) :
    ∀ᶠ X : ℕ in atTop, |Q C f g X - delta X| ≤ 3*K / (X : ℝ)^3 := by
  have hs := (power_limit 4 (by decide) K).eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [h.2,hs,eventually_gt_atTop (0:ℕ)] with X hx hs' hp
  have he : 0 ≤ K / (X : ℝ)^4 := div_nonneg h.1 (by positivity)
  change K / (X : ℝ)^4 < 1 at hs'
  refine (block_error hx).trans ?_
  calc
    _ ≤ (X : ℝ) * (3 * (K / (X : ℝ)^4)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ = _ := by
      have : (0:ℝ) < X := by exact_mod_cast hp
      field_simp

theorem limit_error (h : Approx C K f g) :
    Tendsto (fun X : ℕ => Q C f g X - delta X) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (power_limit 3 (by decide) (3*K))
  simpa only [Real.norm_eq_abs] using recovery h

theorem crossing (h : Approx C K f g) :
    ∀ᶠ X : ℕ in atTop, (1/2 : ℝ) < Q C f g X ↔ 0 < delta X := by
  have he := (limit_error h).eventually (Metric.ball_mem_nhds (0:ℝ)
    (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [he] with X hx
  simp only [Real.dist_eq,sub_zero,abs_lt] at hx
  constructor
  · intro hq
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero] at hx
    linarith
  · intro hd
    have hd' : (1:ℝ) ≤ delta X := by exact_mod_cast (show 1 ≤ delta X from hd)
    linarith

theorem dyadic_iff (h : Approx C K f g) :
    Twins ↔ ∀ M : ℕ, ∃ j ≥ M, (1/2 : ℝ) < Q C f g (2^j) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (crossing h)
  constructor
  · intro ht M
    obtain ⟨p,hp,ha,hb⟩ := ht (2^(M+N))
    let j := Nat.log 2 (p-1)
    have h0 : 0 < (2:ℕ)^(M+N) := by positivity
    have h1 : 2 ^ j ≤ p-1 := Nat.pow_log_le_self 2 (by omega)
    have h2 : p-1 < 2 ^ (j+1) := Nat.lt_pow_succ_log_self (by decide) _
    have h3 : M+N ≤ j := by
      by_contra! hn
      have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show j+1 ≤ M+N by omega)
      omega
    have h4 : N ≤ 2^j := (show N ≤ j by omega).trans (Nat.lt_two_pow_self (n := j)).le
    refine ⟨j, by omega, (hN _ h4).mpr ?_⟩
    unfold delta count
    refine card_pos.mpr ⟨p,mem_filter.mpr ⟨?_,ha,hb⟩⟩
    rw [block,mem_Ioc]
    rw [pow_succ,mul_comm] at h2
    omega
  · intro hc M
    obtain ⟨j,hj,hq⟩ := hc (M+N)
    have h4 : M+N ≤ 2^j := hj.trans (Nat.lt_two_pow_self (n := j)).le
    have hd := (hN _ (by omega : N ≤ 2^j)).mp hq
    unfold delta count at hd
    obtain ⟨p,hp⟩ := card_pos.mp hd
    obtain ⟨hm,ha,hb⟩ := mem_filter.mp hp
    exact ⟨p,lt_of_le_of_lt (by omega : M ≤ 2^j) (mem_Ioc.mp hm).1,ha,hb⟩

theorem hardyLittlewood_iff (h : Approx C K f g) :
    Tendsto (fun X => onePair X * Q C f g X) atTop (𝓝 S) ↔ HardyLittlewood := by
  have hz : Tendsto onePair atTop (𝓝 0) := by
    unfold onePair
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_pow_atTop (1:ℝ) 2 zero_lt_one).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := hz.mul (limit_error h)
  rw [mul_zero] at he
  unfold HardyLittlewood
  constructor
  · intro ht
    have hh := ht.sub he
    rw [sub_zero] at hh
    refine hh.congr fun X => ?_
    simp only [pairDensity,delta]
    ring
  · intro ht
    have hh := ht.add he
    rw [add_zero] at hh
    refine hh.congr fun X => ?_
    simp only [pairDensity,delta]
    ring

theorem residual_iff (h : Approx C K f g)
    (rh : RiemannHypothesis) (gr : AllConductorPrimorial.allConductorGRH)
    {s : ℕ → Finset OddPrime} (hs : Tendsto s atTop atTop)
    (hq : ∀ᶠ X : ℕ in atTop, PrimorialProjection.wheel (s X) ^ 4 ≤ X) :
    Tendsto (remainder s) atTop (𝓝 0) ↔
      Tendsto (fun X => onePair X * Q C f g X) atTop (𝓝 S) :=
  (ContourFourier.residual_iff rh gr hs hq).trans (hardyLittlewood_iff h).symm

run_cmd do
  for decl in [``separated,
      ``mask_target,
      ``signed_error,
      ``product_error,
      ``block_error,
      ``recovery,
      ``limit_error,
      ``crossing,
      ``dyadic_iff,
      ``hardyLittlewood_iff,
      ``residual_iff] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.MellinTwinBands
end
