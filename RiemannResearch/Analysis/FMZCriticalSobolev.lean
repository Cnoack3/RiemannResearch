import RiemannResearch.Analysis.PrimeTorusFourierDecay
import RiemannResearch.Analysis.FourierWeakTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs
/-!
# Critical Sobolev regularity for Fourier tests on an integer lattice

A dyadic cube count and finite Cauchy–Schwarz prove the weak first-tail
condition at the endpoint for the signed one-point FMZ argument.
See Ford–Meng–Zaharescu, https://arxiv.org/abs/1511.06814, Theorem 1,
for the original smoother tests and the arithmetic setting.
-/
open Filter Set
open scoped BigOperators Topology
noncomputable section
namespace RiemannResearch.Analysis.FMZCriticalSobolev

def latticeCube (d R : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(R : ℤ)) (R : ℤ)

theorem latticeCube_card (d R : ℕ) : (latticeCube d R).card = (2 * R + 1)^d := by
  simp [latticeCube, Fintype.card_piFinset, Int.card_Icc, two_mul]
  congr 1
  omega

theorem mem_latticeCube {d R : ℕ} (k : Fin d → ℤ) (h : ‖k‖ ≤ (R : ℝ)) : k ∈ latticeCube d R := by
  apply Fintype.mem_piFinset.mpr
  intro i
  apply Finset.mem_Icc.mpr
  have hh := (norm_le_pi_norm k i).trans h
  rw [Int.norm_eq_abs] at hh
  exact_mod_cast abs_le.mp hh

theorem norm_le_of_mem_latticeCube {d R : ℕ} {k : Fin d → ℤ} (hk : k ∈ latticeCube d R) :
    ‖k‖ ≤ (R : ℝ) := by
  apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg R)).2
  intro i
  have h := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hk i)
  rw [Int.norm_eq_abs]
  exact_mod_cast abs_le.mpr h

private theorem shell_bound {d R : ℕ} (hR : 1 ≤ R) (s : Finset (Fin d → ℤ))
    (hlo : ∀ k ∈ s, (R : ℝ) < ‖k‖) (hhi : ∀ k ∈ s, ‖k‖ ≤ 2 * (R : ℝ)) :
    (∑ k ∈ s, ((1 + ‖k‖)^(d+2))⁻¹) ≤ (5:ℝ)^d / (R:ℝ)^2 := by
  have hr : 0 < (R : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hR
  have hcard : s.card ≤ (2 * (2*R)+1)^d := by
    rw [← latticeCube_card]
    exact Finset.card_le_card (fun k hk => mem_latticeCube k (by simpa using hhi k hk))
  have hcount : (s.card : ℝ) ≤ (5 * (R:ℝ))^d := by
    exact_mod_cast hcard.trans (Nat.pow_le_pow_left (by omega : 2*(2*R)+1 ≤ 5*R) d)
  calc
    _ ≤ ∑ _k ∈ s, ((R:ℝ)^(d+2))⁻¹ := by
      exact Finset.sum_le_sum fun k hk => inv_anti₀ (pow_pos hr _)
        (pow_le_pow_left₀ hr.le (by linarith [hlo k hk]) _)
    _ = (s.card : ℝ) * ((R:ℝ)^(d+2))⁻¹ := by simp
    _ ≤ (5 * (R:ℝ))^d * ((R:ℝ)^(d+2))⁻¹ := by gcongr
    _ = _ := by rw [mul_pow, pow_add]; field_simp

private theorem dyadic_inverse_mass (d n : ℕ) :
    ∀ (R : ℕ), 1 ≤ R → ∀ (s : Finset (Fin d → ℤ)),
    (∀ k ∈ s, (R:ℝ) < ‖k‖) → (∀ k ∈ s, ‖k‖ ≤ (2:ℝ)^n * R) →
      ∑ k ∈ s, ((1+‖k‖)^(d+2))⁻¹ ≤ 2 * (5:ℝ)^d / (R:ℝ)^2 := by
  induction n with
  | zero =>
    intro R hR s hlo hhi
    have he : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk =>
      (not_lt_of_ge (by simpa using hhi k hk)) (hlo k hk)
    rw [he, Finset.sum_empty]
    positivity
  | succ n ih =>
    intro R hR s hlo hhi
    let p := fun k : Fin d → ℤ => ‖k‖ ≤ 2 * (R:ℝ)
    have hsmall := shell_bound hR (s.filter p)
      (fun k hk => hlo k (Finset.mem_filter.mp hk).1)
      (fun _ hk => (Finset.mem_filter.mp hk).2)
    have hfar := ih (2*R) (by omega) (s.filter (fun k => ¬p k))
      (fun k hk => by simpa [p] using lt_of_not_ge (Finset.mem_filter.mp hk).2)
      (fun k hk => by
        have h := hhi k (Finset.mem_filter.mp hk).1
        simpa only [pow_succ, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using h)
    have hr : 0 < (R:ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hR
    rw [← Finset.sum_filter_add_sum_filter_not s p]
    refine (add_le_add hsmall hfar).trans ?_
    push_cast
    field_simp
    nlinarith [pow_pos (show (0:ℝ)<5 by norm_num) d]

/-- Uniform inverse-weight tail on the integer lattice in the supremum norm. -/
theorem inverse_weight_sum_le {d R : ℕ} (hR : 1 ≤ R) (s : Finset (Fin d → ℤ))
    (hlo : ∀ k ∈ s, (R : ℝ) < ‖k‖) :
    ∑ k ∈ s, ((1+‖k‖)^(d+2))⁻¹ ≤ 2 * (5:ℝ)^d / (R:ℝ)^2 := by
  have hr : 0 < (R:ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hR
  have ht : Tendsto (fun n : ℕ => (2:ℝ)^n * (R:ℝ)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const hr
  obtain ⟨n,hn⟩ := (ht.eventually_ge_atTop (∑ k ∈ s, ‖k‖)).exists
  exact dyadic_inverse_mass d n R hR s hlo (fun k hk =>
    (Finset.single_le_sum (fun i _ => norm_nonneg i) hk).trans hn)

/-- The Fourier definition of the squared critical Sobolev norm, using the
equivalent weight given by the sup norm on the integer lattice. -/
def energy {d : ℕ} (a : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) : ℝ :=
  ‖a k‖^2 * (1+‖k‖)^(d+2)

theorem summable_norm_of_energy {d : ℕ} {a : (Fin d → ℤ) → ℂ}
    (ha : Summable (energy a)) : Summable (fun k => ‖a k‖) := by
  have hi : Summable (fun k : Fin d → ℤ => ((1+‖k‖)^(d+2))⁻¹) := by
    have h := ActualPrimeTorusFMZ.summable_pi_int_one_add_norm_rpow
      (ι := Fin d) (-((d+2 : ℕ) : ℝ)) (by simp)
    refine h.congr fun k => ?_
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  apply (ha.add hi).of_norm_bounded
  intro k
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  let w : ℝ := (1+‖k‖)^(d+2)
  have hw : 0 < w := by dsimp [w]; positivity
  change ‖a k‖ ≤ ‖a k‖^2 * w + w⁻¹
  apply (mul_le_mul_iff_of_pos_right hw).mp
  rw [add_mul, inv_mul_cancel₀ hw.ne']
  nlinarith only [sq_nonneg (‖a k‖*w - 1), mul_nonneg (norm_nonneg (a k)) hw.le]

/-- The critical index gives the little-o weak first tail, including equality
at s=d/2+1. No extra logarithm is required. -/
theorem tendsto_radius_mul_tail {d : ℕ} {a : (Fin d → ℤ) → ℂ}
    (ha : Summable (energy a)) :
    Tendsto (fun x : ℝ => x * RiemannResearch.Fourier.modeTail a (fun k => ‖k‖) x)
      atTop (𝓝 0) := by
  classical
  let E := energy a
  let H := fun x : ℝ => ∑' k, if x < ‖k‖ then E k else 0
  have hE (k) : 0 ≤ E k := by dsimp [E, energy]; positivity
  have hH (x) : 0 ≤ H x := tsum_nonneg (fun k => by split_ifs <;> simp [hE])
  have hs (x : ℝ) : Summable (fun k => if x < ‖k‖ then E k else 0) := by
    apply ha.of_norm_bounded
    intro k
    change ‖if x < ‖k‖ then E k else 0‖ ≤ E k
    split_ifs <;> simp [Real.norm_eq_abs, abs_of_nonneg (hE k), hE]
  have hlim : Tendsto H atTop (𝓝 0) := by
    have hp (k : Fin d → ℤ) : Tendsto (fun x : ℝ => if x < ‖k‖ then E k else 0) atTop (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ‖k‖] with x hx
      simp [not_lt.mpr hx]
    have hb : ∀ᶠ x : ℝ in atTop, ∀ k, ‖if x < ‖k‖ then E k else 0‖ ≤ E k := by
      apply Eventually.of_forall
      intro x k
      split_ifs <;> simp [Real.norm_eq_abs,abs_of_nonneg (hE k),hE]
    simpa [H] using tendsto_tsum_of_dominated_convergence ha hp hb
  let C := 2*(5:ℝ)^d
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hmajor : Tendsto (fun x : ℝ => 2*Real.sqrt (H x*C)) atTop (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp (hlim.mul_const C)).const_mul 2
  apply squeeze_zero' _ _ hmajor
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    exact mul_nonneg hx (RiemannResearch.Fourier.modeTail_nonneg ..)
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
    let R := ⌊x⌋₊
    have hR : 1 ≤ R := Nat.le_floor (by norm_num; linarith)
    have hR0 : 0 < (R:ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hR
    have hRx : (R:ℝ) ≤ x := Nat.floor_le (by linarith)
    have hxR : x ≤ 2*(R:ℝ) := by
      have h := Nat.lt_floor_add_one x
      change x < (R:ℝ)+1 at h
      have hh : (1:ℝ) ≤ R := by exact_mod_cast hR
      linarith
    let tail := RiemannResearch.Fourier.modeTail a (fun k => ‖k‖) x
    have ht0 : 0 ≤ tail := RiemannResearch.Fourier.modeTail_nonneg ..
    have hmass : (R:ℝ)*tail ≤ Real.sqrt (H x * C) := by
      change (R:ℝ) * (∑' k, if x < ‖k‖ then ‖a k‖ else 0) ≤ _
      rw [← tsum_mul_left]
      apply Real.tsum_le_of_sum_le
      · intro k
        change 0 ≤ (R : ℝ) * (if x < ‖k‖ then ‖a k‖ else 0)
        split_ifs <;> positivity
      · intro s
        let t := s.filter (fun k => x < ‖k‖)
        have hcut (k) (hk : k ∈ t) : x < ‖k‖ := (Finset.mem_filter.mp hk).2
        have heq : (∑ k ∈ s, (R:ℝ)*(if x < ‖k‖ then ‖a k‖ else 0)) =
            (R:ℝ)*∑ k ∈ t, ‖a k‖ := by
          rw [← Finset.mul_sum, Finset.sum_filter]
        rw [heq]
        have henergy : (∑ k ∈ t, E k) ≤ H x := by
          calc
            _ = ∑ k ∈ t, if x < ‖k‖ then E k else 0 :=
              Finset.sum_congr rfl fun k hk => (if_pos (hcut k hk)).symm
            _ ≤ _ := (hs x).sum_le_tsum t (fun k _ => by split_ifs <;> simp [hE])
        have hinv := inverse_weight_sum_le hR t (fun k hk => hRx.trans_lt (hcut k hk))
        have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul t (r:=fun k => ‖a k‖)
          (f:=E) (g:=fun k => ((1+‖k‖)^(d+2))⁻¹)
          (fun k _ => hE k) (fun k _ => by positivity) (fun k _ => by
            dsimp [E, energy]
            rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one])
        have hprod := hcs.trans (mul_le_mul henergy hinv
          (Finset.sum_nonneg (by intros; positivity)) (hH x))
        change _ ≤ H x * (C/(R:ℝ)^2) at hprod
        rw [← mul_div_assoc] at hprod
        have hh := (le_div_iff₀ (sq_pos_of_pos hR0)).mp hprod
        have ht : 0 ≤ (R:ℝ)*∑ k ∈ t, ‖a k‖ :=
          mul_nonneg hR0.le (Finset.sum_nonneg fun k _ => norm_nonneg _)
        apply le_trans (by rw [Real.sqrt_sq ht] :
          (R:ℝ)*∑ k ∈ t, ‖a k‖ ≤ Real.sqrt (((R:ℝ)*∑ k ∈ t, ‖a k‖)^2))
        apply Real.sqrt_le_sqrt
        simpa only [mul_pow, mul_comm] using hh
    calc
      x * tail ≤ (2*(R:ℝ)) * tail := mul_le_mul_of_nonneg_right hxR ht0
      _ ≤ _ := by linarith

/-- info: 'RiemannResearch.Analysis.FMZCriticalSobolev.tendsto_radius_mul_tail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_radius_mul_tail

end RiemannResearch.Analysis.FMZCriticalSobolev
