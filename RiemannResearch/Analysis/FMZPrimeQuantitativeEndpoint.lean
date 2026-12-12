import RiemannResearch.Analysis.FMZPrimeCriticalEndpoint
import RiemannResearch.Analysis.FMZCriticalSobolev
import RiemannResearch.Analysis.FourierWeakTail
import RiemannResearch.Analysis.FourierWeightedDuality
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr

/-!
# Quantitative critical FMZ estimates for finite integer bases

The split preserves the coefficient energy strictly above the chosen radius.
The analytic premise is the positive-slope one-log Selberg density estimate.
Source: the quantitative endpoint argument for the signed Fourier law in
Ford–Meng–Zaharescu, https://arxiv.org/abs/1511.06814.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FMZQuantitativeEndpoint

open FMZCriticalSobolev GeneralFrequencyFMZ ActualZeroOrdinate

abbrev Mode (d : ℕ) := Fin d → ℤ

def weight {d : ℕ} (k : Mode d) : ℝ := (1 + ‖k‖) ^ (d + 2)

def energyNorm {d : ℕ} (a : Mode d → ℂ) : ℝ :=
  Real.sqrt (∑' k, energy a k)

def above {d : ℕ} (a : Mode d → ℂ) (R : ℝ) (k : Mode d) : ℂ :=
  if R < ‖k‖ then a k else 0

def latticeConstant (d : ℕ) : ℝ := Real.sqrt ((3 : ℝ)^d + 2 * (5 : ℝ)^d)

theorem weight_pos {d : ℕ} (k : Mode d) : 0 < weight k := by
  unfold weight
  positivity

private theorem energy_nonneg {d : ℕ} (a : Mode d → ℂ) (k : Mode d) :
    0 ≤ energy a k := by unfold energy; positivity

theorem energy_above {d : ℕ} (a : Mode d → ℂ) (R : ℝ) (k : Mode d) :
    energy (above a R) k = if R < ‖k‖ then energy a k else 0 := by
  by_cases h : R < ‖k‖ <;> simp [above, h, energy]

theorem summable_energy_above {d : ℕ} {a : Mode d → ℂ} (hE : Summable (energy a)) (R : ℝ) :
    Summable (energy (above a R)) := by
  apply hE.of_norm_bounded
  intro k
  rw [energy_above]
  by_cases h : R < ‖k‖ <;> simp [h, Real.norm_eq_abs, abs_of_nonneg (energy_nonneg a k),
    energy_nonneg a k]

private theorem finite_mass {d : ℕ} {a : Mode d → ℂ} (hE : Summable (energy a))
    (s : Finset (Mode d)) {B : ℝ} (hB : ∑ k ∈ s, (weight k)⁻¹ ≤ B) :
    ∑ k ∈ s, ‖a k‖ ≤ energyNorm a * Real.sqrt B := by
  have h := weighted_finset_bound s (fun k => ‖a k‖) (fun _ => 1) weight
    weight_pos (by intro k _; positivity)
  simp only [mul_one, one_pow, one_div] at h
  have he : (∑ k ∈ s, ‖a k‖ ^ 2 * weight k) ≤ ∑' k, energy a k :=
    hE.sum_le_tsum s (fun k _ => energy_nonneg a k)
  exact h.trans (mul_le_mul (Real.sqrt_le_sqrt he) (Real.sqrt_le_sqrt hB)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem inverse_weight_all {d : ℕ} (s : Finset (Mode d)) :
    ∑ k ∈ s, (weight k)⁻¹ ≤ (3 : ℝ)^d + 2 * (5 : ℝ)^d := by
  classical
  let f := fun k : Mode d => ‖k‖ ≤ 1
  let t := s.filter f
  have hc : t.card ≤ 3 ^ d := (Finset.card_le_card
    (show t ⊆ latticeCube d 1 from fun k hk => mem_latticeCube k (by simpa only [Nat.cast_one] using (show ‖k‖ ≤ 1 from (Finset.mem_filter.mp hk).2)))).trans
    (by simpa using (latticeCube_card d 1).le)
  have hlow : ∑ k ∈ t, (weight k)⁻¹ ≤ (3 : ℝ)^d := by
    calc
      _ ≤ ∑ _k ∈ t, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [← one_div, div_le_iff₀ (weight_pos k), one_mul]
        exact one_le_pow₀ (by linarith [norm_nonneg k] : (1 : ℝ) ≤ 1 + ‖k‖)
      _ = (t.card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast hc
  have hhi := inverse_weight_sum_le (d := d) (R := 1) (by decide)
    (s.filter (fun k => ¬ f k)) (fun k hk => by
      simpa [f] using lt_of_not_ge (Finset.mem_filter.mp hk).2)
  rw [← Finset.sum_filter_add_sum_filter_not s f]
  exact add_le_add hlow (by simpa [weight] using hhi)

theorem total_mass_le {d : ℕ} {a : Mode d → ℂ} (hE : Summable (energy a)) :
    (∑' k, ‖a k‖) ≤ latticeConstant d * energyNorm a := by
  apply Real.tsum_le_of_sum_le (fun k => norm_nonneg _)
  intro s
  simpa [latticeConstant, mul_comm] using finite_mass hE s (inverse_weight_all s)

private theorem radial_tail_le_mass {d : ℕ} {a : Mode d → ℂ}
    (ha : Summable fun k => ‖a k‖) (x : ℝ) :
    modeTail a (fun k => ‖k‖) x ≤ ∑' k, ‖a k‖ := by
  apply (modeTail_summable ha _ x).tsum_le_tsum _ ha
  intro k
  split_ifs <;> simp

/-- Valid for small real cutoffs as well, which permits using lower cutoff zero
in the committed finite partial summation estimate. -/
theorem radius_tail_le {d : ℕ} {a : Mode d → ℂ} (hE : Summable (energy a))
    {x : ℝ} (hx : 0 ≤ x) :
    x * modeTail a (fun k => ‖k‖) x ≤ 2 * latticeConstant d * energyNorm a := by
  classical
  have hN : 0 ≤ energyNorm a := Real.sqrt_nonneg _
  by_cases h1 : x < 1
  · have h := (radial_tail_le_mass (summable_norm_of_energy hE) x).trans (total_mass_le hE)
    calc
      _ ≤ 2 * modeTail a (fun k => ‖k‖) x := mul_le_mul_of_nonneg_right
        (by linarith) (modeTail_nonneg ..)
      _ ≤ 2 * (latticeConstant d * energyNorm a) :=
        mul_le_mul_of_nonneg_left h (by norm_num)
      _ = _ := by ring
  · let m := ⌊x⌋₊
    have hm : 1 ≤ m := Nat.le_floor (by simpa using le_of_not_gt h1)
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hm0 : 0 < (m : ℝ) := by linarith
    have hmx : (m : ℝ) ≤ x := Nat.floor_le hx
    have hx2 : x ≤ 2 * (m : ℝ) := by
      have hh := Nat.lt_floor_add_one x
      change x < (m : ℝ) + 1 at hh
      linarith
    have ht : modeTail a (fun k => ‖k‖) x ≤
        energyNorm a * (latticeConstant d / (m : ℝ)) := by
      unfold modeTail
      apply Real.tsum_le_of_sum_le (fun k => by split_ifs <;> positivity)
      intro s
      let t := s.filter (fun k => x < ‖k‖)
      rw [← Finset.sum_filter]
      have hi := inverse_weight_sum_le hm t (fun k hk => hmx.trans_lt (Finset.mem_filter.mp hk).2)
      have hv := finite_mass hE t (by simpa only [weight] using hi)
      have hcoef : Real.sqrt (2 * (5 : ℝ)^d / (m : ℝ)^2) ≤ latticeConstant d / (m : ℝ) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_sq hm0.le]
        apply div_le_div_of_nonneg_right _ hm0.le
        apply Real.sqrt_le_sqrt
        have h3 : 0 ≤ (3 : ℝ)^d := by positivity
        linarith
      exact hv.trans (mul_le_mul_of_nonneg_left hcoef hN)
    calc
      _ ≤ (2 * (m : ℝ)) * (energyNorm a * (latticeConstant d / (m : ℝ))) :=
        mul_le_mul hx2 ht (modeTail_nonneg ..) (by positivity)
      _ = _ := by field_simp [hm0.ne'] <;> ring

private def cap {d : ℕ} (a : Mode d → ℂ) (y : ℝ) : ℝ :=
  ∑' k, ‖a k‖ * (min ‖k‖ y)^2

private theorem cap_bound {d : ℕ} {a : Mode d → ℂ} (hE : Summable (energy a))
    {y : ℝ} (hy : 0 ≤ y) : cap a y ≤ 32*y*latticeConstant d*energyNorm a := by
  have hG : 0 ≤ latticeConstant d := Real.sqrt_nonneg _
  have hN : 0 ≤ energyNorm a := Real.sqrt_nonneg _
  have h := capped_second_le a (fun k => ‖k‖) (summable_norm_of_energy hE) norm_nonneg
    (r := 0) (J := y) (A := 2*latticeConstant d*energyNorm a) le_rfl hy
    (by positivity) (fun t ht => radius_tail_le hE ht.1)
  calc
    cap a y ≤ 16*(0:ℝ)^2*(∑' k, ‖a k‖) + 16*y*(2*latticeConstant d*energyNorm a) := h
    _ = _ := by ring

/-- Critical energy controls the entire quadratic radial multiplier in a
finite ball at a cost linear in its radius. -/
theorem finite_quadratic_head {d : ℕ} {a : Mode d → ℂ} (hE : Summable (energy a))
    (s : Finset (Mode d)) {R : ℝ} (hR : 0 ≤ R) (hs : ∀ k ∈ s, ‖k‖ ≤ R) :
    ∑ k ∈ s, ‖a k‖ * (1 + ‖k‖) ^ 2 ≤
      2 * (1 + 32 * R) * latticeConstant d * energyNorm a := by
  have hc := capped_second_summable (summable_norm_of_energy hE)
    (w := fun k => ‖k‖) norm_nonneg hR
  have hm := (summable_norm_of_energy hE).sum_le_tsum s (fun k _ => norm_nonneg _)
  have hcap := hc.sum_le_tsum s (fun _ _ => by positivity)
  change _ ≤ cap a R at hcap
  calc
    _ ≤ ∑ k ∈ s, 2 * (‖a k‖ + ‖a k‖ * (min ‖k‖ R) ^ 2) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [min_eq_left (hs k hk)]
      nlinarith only [mul_nonneg (norm_nonneg (a k)) (sq_nonneg (1 - ‖k‖))]
    _ = 2 * ((∑ k ∈ s, ‖a k‖) + ∑ k ∈ s, ‖a k‖ * (min ‖k‖ R) ^ 2) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 2 * (latticeConstant d * energyNorm a + 32 * R * latticeConstant d * energyNorm a) :=
      mul_le_mul_of_nonneg_left (add_le_add (hm.trans (total_mass_le hE))
        (hcap.trans (cap_bound hE hR))) (by norm_num)
    _ = _ := by ring

private theorem head_bound {d : ℕ} {a : Mode d → ℂ} (hE : Summable (energy a))
    (v : Mode d → ℝ) {M R J : ℝ} (hR : 0 ≤ R) (hRJ : R ≤ J)
    (hv : ∀ k, |v k| ≤ M*‖k‖) :
    (∑' k, if ‖k‖ ≤ J then ‖a k‖*(v k)^2 else 0) ≤
      M^2 * (cap a R + cap (above a R) J) := by
  classical
  have ha := capped_second_summable (summable_norm_of_energy hE)
    (w := fun k => ‖k‖) norm_nonneg hR
  have hb := capped_second_summable (summable_norm_of_energy (summable_energy_above hE R))
    (w := fun k => ‖k‖) norm_nonneg (hR.trans hRJ)
  apply Real.tsum_le_of_sum_le (fun k => by split_ifs <;> positivity)
  intro s
  calc
    _ ≤ ∑ k ∈ s, M^2 * (‖a k‖*(min ‖k‖ R)^2 + ‖above a R k‖*(min ‖k‖ J)^2) := by
      apply Finset.sum_le_sum
      intro k hk
      by_cases hj : ‖k‖ ≤ J
      · rw [if_pos hj, min_eq_left hj]
        have hs : (v k)^2 ≤ M^2*‖k‖^2 := by
          have h := mul_self_le_mul_self (abs_nonneg _) (hv k)
          simpa only [← sq, sq_abs, mul_pow] using h
        have ht := mul_le_mul_of_nonneg_left hs (norm_nonneg (a k))
        by_cases hr : ‖k‖ ≤ R
        · simpa [above, not_lt.mpr hr, min_eq_left hr, mul_assoc, mul_left_comm, mul_comm] using ht
        · rw [above, if_pos (lt_of_not_ge hr)]
          nlinarith only [ht, mul_nonneg (sq_nonneg M) (mul_nonneg (norm_nonneg (a k))
            (sq_nonneg (min ‖k‖ R)))]
      · rw [if_neg hj]; positivity
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add (ha.sum_le_tsum s (by intros; positivity))
        (hb.sum_le_tsum s (by intros; positivity))) (sq_nonneg M)

theorem eventually_prime_critical_two_cutoff {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, 0 < p i)
    {M : ℝ} (hM : 0 < M)
    (hheight : (∑ i, Real.log (p i : ℝ)) ≤ M) {slope : ℝ} (hslope : 0 < slope) (hD : UniformSelbergDensity slope) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop,
      ∀ a : Mode d → ℂ, Summable (energy a) → ∀ R : ℝ, 0 ≤ R → R ≤ Real.log T / (8*M) →
      let v := angularFrequency (fun i => Real.log (p i : ℝ) / (2*Real.pi))
      ‖ActualZeroOrdinate.sum T (fun ρ => centeredOrbitTest a v ρ.im) / (T : ℂ) -
        ∑' k, a k * mainMode (v k)‖ ≤
        K * latticeConstant d * ((1+32*M^2*R)*energyNorm a/Real.log T +
          20*M*energyNorm (above a R)) := by
  classical
  let v := angularFrequency (fun i => Real.log (p i : ℝ) / (2*Real.pi))
  have hv := prime_frequency_bound p hp hheight
  obtain ⟨K,hK,herror⟩ := eventually_prime_critical_error_uniform p hp hM hheight hslope hD
  refine ⟨K,hK,?_⟩
  filter_upwards [herror, eventually_gt_atTop (1 : ℝ)] with T hall hT a hE
  have hbase := hall a (summable_norm_of_energy hE)
  intro R hR hRJ
  let L := Real.log T
  let J := L/(8*M)
  have hL : 0 < L := Real.log_pos hT
  have hJ : 0 < J := div_pos hL (by positivity)
  let b := above a R
  have hb : Summable (energy b) := summable_energy_above hE R
  have heq : modeTail a (fun k => ‖k‖) J = modeTail b (fun k => ‖k‖) J := by
    unfold modeTail
    apply tsum_congr
    intro k
    by_cases hj : J < ‖k‖
    · simp [b, above, hj, hRJ.trans_lt hj]
    · simp [hj]
  have hm : (∑' k, if ‖k‖ ≤ J then ‖a k‖*(v k)^2 else 0) ≤
      M^2 * (32*R*latticeConstant d*energyNorm a + 32*J*latticeConstant d*energyNorm b) :=
    (head_bound hE v hR hRJ hv).trans
      (mul_le_mul_of_nonneg_left (add_le_add (cap_bound hE hR) (cap_bound hb hJ.le)) (sq_nonneg M))
  have ht : L*modeTail a (fun k => ‖k‖) J ≤ 16*M*latticeConstant d*energyNorm b := by
    rw [heq]
    calc
      _ = (8*M)*(J*modeTail b (fun k => ‖k‖) J) := by
        dsimp only [J]; field_simp [hM.ne']
      _ ≤ (8*M)*(2*latticeConstant d*energyNorm b) :=
        mul_le_mul_of_nonneg_left (radius_tail_le hb hJ.le) (by positivity)
      _ = _ := by ring
  change ‖_‖ ≤ K * latticeConstant d *
    ((1+32*M^2*R)*energyNorm a/L + 20*M*energyNorm b)
  refine hbase.trans ?_
  calc
    _ ≤ K * ((latticeConstant d*energyNorm a)/L +
        (M^2*(32*R*latticeConstant d*energyNorm a +
          32*J*latticeConstant d*energyNorm b))/L + 16*M*latticeConstant d*energyNorm b) := by
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add
        (div_le_div_of_nonneg_right (total_mass_le hE) hL.le)
        (div_le_div_of_nonneg_right hm hL.le)) ht) hK.le
    _ = _ := by dsimp only [J]; field_simp [hL.ne', hM.ne'] <;> ring

/-- This single multiplier retains the full power and log-weight information
lost when the low-frequency norm is bounded by its unweighted total. -/
def majorantMode {d : ℕ} (v : Mode d → ℝ) (L J : ℝ) (k : Mode d) : ℝ :=
  L⁻¹ + if ‖k‖ ≤ J then (v k)^2/L else L

private theorem head_summable {d : ℕ} {a : Mode d → ℂ} (ha : Summable fun k => ‖a k‖)
    (v : Mode d → ℝ) {M J : ℝ} (hM : 0 ≤ M) (hv : ∀ k, |v k| ≤ M*‖k‖) :
    Summable (fun k => if ‖k‖ ≤ J then ‖a k‖*(v k)^2 else 0) := by
  apply (ha.mul_right ((M*J)^2)).of_norm_bounded
  intro k
  by_cases h : ‖k‖ ≤ J
  · have h' := (hv k).trans (mul_le_mul_of_nonneg_left h hM)
    have hs := mul_self_le_mul_self (abs_nonneg _) h'
    have hs' : (v k)^2 ≤ (M*J)^2 := by simpa only [← sq, sq_abs] using hs
    rw [if_pos h, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left hs' (norm_nonneg _)
  · rw [if_neg h, norm_zero]; positivity

private theorem majorant_sum {d : ℕ} {a : Mode d → ℂ} (ha : Summable fun k => ‖a k‖)
    (v : Mode d → ℝ) {M L J : ℝ} (hM : 0 ≤ M) (hv : ∀ k, |v k| ≤ M*‖k‖) :
    (∑' k, ‖a k‖)/L + (∑' k, if ‖k‖ ≤ J then ‖a k‖*(v k)^2 else 0)/L +
      L*modeTail a (fun k => ‖k‖) J = ∑' k, ‖a k‖ * majorantMode v L J k := by
  have hf := head_summable ha v (J := J) hM hv
  have ht := modeTail_summable ha (fun k => ‖k‖) J
  have H := ((ha.hasSum.mul_right L⁻¹).add (hf.hasSum.mul_right L⁻¹)).add (ht.hasSum.mul_right L)
  calc
    _ = (∑' k, (‖a k‖ * L⁻¹ + (if ‖k‖ ≤ J then ‖a k‖*(v k)^2 else 0) * L⁻¹ +
           (if J < ‖k‖ then ‖a k‖ else 0) * L)) := by
      rw [H.tsum_eq]; unfold modeTail; ring
    _ = _ := by
      apply tsum_congr
      intro k
      by_cases hk : ‖k‖ ≤ J
      · simp [majorantMode, hk, not_lt.mpr hk, div_eq_mul_inv] <;> ring
      · simp [majorantMode, hk, lt_of_not_ge hk] <;> ring

theorem inverse_summable (d : ℕ) : Summable fun k : Mode d => (weight k)⁻¹ := by
  have h := ActualPrimeTorusFMZ.summable_pi_int_one_add_norm_rpow
    (ι := Fin d) (-((d+2 : ℕ) : ℝ)) (by simp)
  refine h.congr fun k => ?_
  change _ = ((1 + ‖k‖)^(d+2))⁻¹
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]

/-- An actual signed bound with a computable series constant. Specialization
to w(k) = (1+r)^(2*s) or (1+log(1+r))^(2*q) requires only its shell sums. -/
theorem eventually_prime_critical_weighted {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, 0 < p i)
    {M : ℝ} (hM : 0 < M) (hheight : (∑ i, Real.log (p i : ℝ)) ≤ M)
    {slope : ℝ} (hslope : 0 < slope) (hD : UniformSelbergDensity slope) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop,
      ∀ (a : Mode d → ℂ) (w : Mode d → ℝ), (∀ k, 1 ≤ w k) →
      (Summable fun k => ‖a k‖^2 * (weight k*w k)) →
      let L := Real.log T
      let J := L/(8*M)
      let v := angularFrequency (fun i => Real.log (p i : ℝ)/(2*Real.pi))
      ‖ActualZeroOrdinate.sum T (fun ρ => centeredOrbitTest a v ρ.im) / (T : ℂ) -
          ∑' k, a k*mainMode (v k)‖ ≤
        K * (Real.sqrt (∑' k, ‖a k‖^2 * (weight k*w k)) *
          Real.sqrt (∑' k, (majorantMode v L J k)^2 / (weight k*w k))) := by
  classical
  let v := angularFrequency (fun i => Real.log (p i : ℝ)/(2*Real.pi))
  have hv := prime_frequency_bound p hp hheight
  obtain ⟨K, hK, hbase⟩ := eventually_prime_critical_error_uniform p hp hM hheight hslope hD
  refine ⟨K, hK, ?_⟩
  filter_upwards [hbase, eventually_gt_atTop (1 : ℝ)] with T hall hT a w hw hEw
  have hE : Summable (energy a) := by
    apply hEw.of_norm_bounded
    intro k
    rw [Real.norm_eq_abs, abs_of_nonneg (energy_nonneg a k)]
    change ‖a k‖^2 * weight k ≤ ‖a k‖^2 * (weight k * w k)
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (weight_pos k).le (hw k)) (sq_nonneg _)
  have ha := summable_norm_of_energy hE
  have herr := hall a ha
  let L := Real.log T
  let J := L/(8*M)
  have hL : 0 < L := Real.log_pos hT
  have hw' (k : Mode d) : 0 < weight k*w k :=
    mul_pos (weight_pos k) (zero_lt_one.trans_le (hw k))
  let B := L⁻¹ + (M*J)^2 / L + L
  have hq (k : Mode d) : 0 ≤ majorantMode v L J k := by
    unfold majorantMode; split_ifs <;> positivity
  have hqB (k : Mode d) : majorantMode v L J k ≤ B := by
    by_cases hj : ‖k‖ ≤ J
    · have h := mul_self_le_mul_self (abs_nonneg _) ((hv k).trans
        (mul_le_mul_of_nonneg_left hj hM.le))
      have hs : (v k)^2 ≤ (M*J)^2 := by simpa only [← sq, sq_abs] using h
      simp only [majorantMode, hj, if_true, B]
      linarith [div_le_div_of_nonneg_right hs hL.le]
    · simp only [majorantMode, hj, if_false, B]
      linarith [div_nonneg (sq_nonneg (M*J)) hL.le]
  have hInv : Summable (fun k : Mode d => (majorantMode v L J k)^2/(weight k*w k)) := by
    apply ((inverse_summable d).mul_left (B^2)).of_norm_bounded
    intro k
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hw' k).le)]
    calc
      _ ≤ B^2/(weight k*w k) := div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (hq k) (hqB k) 2) (hw' k).le
      _ ≤ B^2/weight k := div_le_div_of_nonneg_left (sq_nonneg _) (weight_pos k)
        (le_mul_of_one_le_right (weight_pos k).le (hw k))
      _ = _ := div_eq_mul_inv ..
  refine herr.trans (mul_le_mul_of_nonneg_left ?_ hK.le)
  rw [majorant_sum ha v (L := L) (J := J) hM.le hv]
  exact weighted_tsum_bound (fun k => ‖a k‖) (majorantMode v L J) (fun k => weight k*w k)
    hw' (fun k => mul_nonneg (norm_nonneg _) (hq k)) hEw hInv

end RiemannResearch.Analysis.FMZQuantitativeEndpoint
