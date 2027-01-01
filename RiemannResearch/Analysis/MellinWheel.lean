import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.PSeries
import RiemannResearch.Analysis.CompositeMellinWidths

open Filter Finset
open scoped Topology

noncomputable section
namespace RiemannResearch.Analysis.CompositeMellinTransfer

private theorem local_loss {p Z : ℝ} (hp : 2 ≤ p) (hZ : 0 < Z) :
    (1 - p⁻¹)⁻¹ ≤ Real.exp (2 * (Real.log p / p) / Z) *
      (1 - 1 / p ^ (1 + 1 / Z))⁻¹ := by
  have p₀ : 0 < p := by linarith
  have h₁ : 0 < 1 - p⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  have h₂ : (2 : ℝ) ≤ p ^ (1 + 1 / Z) := by
    exact hp.trans ((Real.rpow_one p).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_add_of_nonneg_right (by positivity))))
  have h₃ : 0 < 1 - 1 / p ^ (1 + 1 / Z) := by
    rw [one_div]
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  have hid : 1 / p ^ (1 + 1 / Z) = Real.exp (-(Real.log p / Z)) / p := by
    rw [Real.rpow_add p₀, Real.rpow_one, Real.rpow_def_of_pos p₀, Real.exp_neg,
      show Real.log p * (1 / Z) = Real.log p / Z by ring]
    ring
  have hlog : 0 ≤ Real.log p / Z := div_nonneg (Real.log_nonneg (by linarith)) hZ.le
  rw [← div_eq_mul_inv, le_div_iff₀ h₃, inv_mul_le_iff₀ h₁]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) h₁.le)
  rw [hid]
  have hb := Real.add_one_le_exp (-(Real.log p / Z))
  rw [show 2 * (Real.log p / p) / Z = 2 * (Real.log p / Z) / p by ring]
  generalize Real.log p / Z = a at hb hlog ⊢
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hb p₀.le, mul_le_mul_of_nonneg_right hp hlog]

private theorem product_loss (P : Finset ℕ) {Z : ℝ} (hZ : 1 ≤ Z)
    (hp : ∀ p ∈ P, Nat.Prime p) (hz : ∀ p ∈ P, Real.log p ≤ Z) :
    (∏ p ∈ P, (1 - (p : ℝ)⁻¹)⁻¹) ≤ Real.exp 16 *
      ∑' n : ℕ, 1 / (n : ℝ) ^ (1 + 1 / Z) := by
  have hZ' : 0 < Z := by linarith
  have h : 1 < 1 + 1 / Z := by simpa using one_div_pos.mpr hZ'
  let f : ℕ →* ℝ :=
    { toFun := fun n => 1 / (n : ℝ) ^ (1 + 1 / Z)
      map_one' := by simp
      map_mul' := by
        intro a b
        rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
        ring }
  have hs : Summable f := Real.summable_one_div_nat_rpow.mpr h
  have hn : ∀ n, 0 ≤ f n := by
    intro n
    change 0 ≤ 1 / (n : ℝ) ^ (1 + 1 / Z)
    positivity
  have hu : ∏ p ∈ P, (1 - f p)⁻¹ ≤ ∑' n, f n := by
    have he := EulerProduct.prod_filter_prime_geometric_eq_tsum_factoredNumbers hs P
    rw [show P.filter Nat.Prime = P from filter_eq_self.mpr hp] at he
    rw [he]
    exact Summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
      (fun n _ => hn n) (fun n => le_rfl) (hs.comp_injective Subtype.val_injective) hs
  have hw := log_weight P hZ hp hz
  refine le_trans (prod_le_prod (fun p h => ?_)
    (fun p h => local_loss (by exact_mod_cast (hp p h).two_le : 2 ≤ (p : ℝ)) hZ')) ?_
  · exact inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀
      (by exact_mod_cast (hp p h).one_le : 1 ≤ (p : ℝ))))
  rw [prod_mul_distrib, ← Real.exp_sum, ← Finset.sum_div, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le |>.trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((div_le_iff₀ hZ').mpr
      (by linarith))) (tsum_nonneg hn))

private theorem zeta_bound : ∀ᶠ Z : ℝ in atTop,
    ∑' n : ℕ, 1 / (n : ℝ) ^ (1 + 1 / Z) ≤ 2 * Z := by
  have ht : Tendsto (fun Z : ℝ => 1 + 1 / Z) atTop (𝓝[>] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).inv_tendsto_atTop
    · filter_upwards [eventually_gt_atTop 0] with Z hZ
      exact (show (1 : ℝ) < 1 + 1 / Z by simpa using one_div_pos.mpr hZ)
  filter_upwards [(tendsto_sub_mul_tsum_nat_rpow.comp ht).eventually
    (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num)), eventually_gt_atTop 0] with Z he hZ
  change (1 + 1 / Z - 1) * (∑' n : ℕ, 1 / (n : ℝ) ^ (1 + 1 / Z)) < 2 at he
  rw [add_sub_cancel_left, one_div, inv_mul_lt_iff₀ hZ, mul_comm Z] at he
  simpa only [one_div] using he.le

/-- The rough density of the wheel eventually keeps λ in [0,1]
on the entire physical interval. -/
theorem wheel_lower : ∀ᶠ X : ℕ in atTop,
    0 < (Nat.totient (wheel X (zetaCut X)) : ℝ) / wheel X (zetaCut X) ∧
    1 ≤ ((Nat.totient (wheel X (zetaCut X)) : ℝ) / wheel X (zetaCut X)) *
      Real.log X := by
  obtain ⟨Z₀, hZ₀⟩ := eventually_atTop.1 zeta_bound
  filter_upwards [small_atTop.eventually (eventually_ge_atTop 6250),
    small_atTop.eventually (eventually_ge_atTop Z₀),
    small_atTop.eventually (eventually_ge_atTop (2 * Real.exp 16)),
    log_atTop_nat.eventually (eventually_gt_atTop 0)] with X hs hu hc hx
  let s := small X
  let Z := Real.log X / s ^ 2
  change 6250 ≤ s at hs
  change 2 * Real.exp 16 ≤ s at hc
  change 0 < Real.log X at hx
  have hs0 : 0 < s := by linarith
  have hsz : s ≤ Z := by
    unfold Z
    rw [le_div_iff₀ (by positivity), ← show Real.exp s = Real.log X from Real.exp_log hx]
    refine le_trans ?_ (exp_dom_four hs)
    have m := mul_nonneg (show 0 ≤ s ^ 3 by positivity) (show 0 ≤ 2 * s - 1 by linarith)
    nlinarith
  let W := wheel X (zetaCut X)
  have hW : 0 < W := by
    change 0 < ∏ p ∈ wheelPrimes X, p
    exact Finset.prod_pos (fun p h => (mem_filter.mp h).2.1.pos)
  have hp : ∀ p ∈ W.primeFactors, Nat.Prime p := fun _ h => Nat.prime_of_mem_primeFactors h
  have hz : ∀ p ∈ W.primeFactors, Real.log p ≤ Z := by
    intro p h
    have he : W.primeFactors = wheelPrimes X :=
      Nat.primeFactors_prod (s := wheelPrimes X) (fun p h => (mem_filter.mp h).2.1)
    have hpp := hp p h
    rw [he] at h
    exact (Real.log_le_iff_le_exp (by exact_mod_cast hpp.pos : 0 < (p : ℝ))).mpr
      (mem_filter.mp h).2.2
  have hprod := product_loss W.primeFactors (by linarith : 1 ≤ Z) hp hz
  have htot : (Nat.totient W : ℝ) / (W : ℝ) =
      ∏ p ∈ W.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors W)
    push_cast at h
    rw [h, mul_div_cancel_left₀ _ (by positivity)]
  have hpos : 0 < (Nat.totient W : ℝ) / (W : ℝ) :=
    div_pos (by exact_mod_cast Nat.totient_pos.mpr hW) (by positivity)
  refine ⟨hpos, ?_⟩
  change 1 ≤ (Nat.totient W : ℝ) / (W : ℝ) * Real.log X
  rw [← inv_mul_le_iff₀ hpos, mul_one, htot, ← prod_inv_distrib]
  refine hprod.trans ((mul_le_mul_of_nonneg_left (hZ₀ Z (hu.trans hsz))
    (Real.exp_pos 16).le).trans ?_)
  unfold Z
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (show 2 * Real.exp 16 ≤ s ^ 2 by nlinarith) hx.le]

end RiemannResearch.Analysis.CompositeMellinTransfer
