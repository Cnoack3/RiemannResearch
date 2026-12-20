import RiemannResearch.Analysis.FZCappedPacket
import RiemannResearch.Analysis.FMZMovingEdgeMass
import RiemannResearch.Analysis.LogPrimeEdgeLayers
import RiemannResearch.Analysis.SmoothEulerTransfer
import Mathlib.Tactic

/-!
# Integrable majorants for the edge packets

Near exp u the log spacing is comparable to 1/T as long as exp u ≤ K T.
The constant can depend on K. A Cauchy kernel has bounded overlap on
this grid, and its total frequency mass is at most π/(T log T).
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ZeroOrdinate MontgomeryPrimeTrace MontgomeryPositiveGap

open scoped ArithmeticFunction

def cauchyPeak (v : ℝ) := 1/(1+v^2)

theorem peak_pos (v : ℝ) : 0 < cauchyPeak v := by unfold cauchyPeak; positivity

theorem peak_integral (a b r : ℝ) :
    (∫ y in a..b, cauchyPeak (y - r)) ≤ Real.pi := by
  have hd (x : ℝ) : HasDerivAt (fun y => Real.arctan (y-r)) (cauchyPeak (x-r)) x := by
    have h := (Real.hasDerivAt_arctan (x-r)).comp x ((hasDerivAt_id' x).sub_const r)
    convert h using 1 <;> first | rfl | (dsimp [cauchyPeak]; ring)
  have hc : Continuous (fun y => cauchyPeak (y-r)) := by
    unfold cauchyPeak
    fun_prop (disch := intros; positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable _ _)]
  linarith [Real.arctan_lt_pi_div_two (b-r),Real.neg_pi_div_two_lt_arctan (a-r)]

theorem peak_grid (r : ℝ) (s : Finset ℕ) :
    (∑ n ∈ s, cauchyPeak ((n:ℝ) - r)) ≤ 4 * Real.pi := by
  have hc : Continuous (fun y => cauchyPeak (y-r)) := by
    unfold cauchyPeak
    fun_prop (disch := intros; positivity)
  have aux (m : ℕ) : (∑ n ∈ Finset.range m, cauchyPeak ((n:ℝ)-r)) ≤
      4 * ∫ y in (0:ℝ)..m, cauchyPeak (y-r) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep : cauchyPeak ((m:ℝ)-r) ≤
          ∫ y in (m:ℝ)..(m:ℝ)+1, 4*cauchyPeak (y-r) := by
        have hA : (∫ _y in (m:ℝ)..(m:ℝ)+1, cauchyPeak ((m:ℝ)-r)) = cauchyPeak ((m:ℝ)-r) := by
          simp
        refine hA.symm.le.trans (intervalIntegral.integral_mono_on (by linarith)
          intervalIntegrable_const ((hc.const_mul 4).intervalIntegrable _ _) ?_)
        intro y hy
        have hy' : (y-m)^2 ≤ 1 := by nlinarith [hy.1,hy.2]
        unfold cauchyPeak
        rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [hy',sq_nonneg ((m:ℝ)-r-(y-m)),sq_nonneg ((m:ℝ)-r)]
      rw [intervalIntegral.integral_const_mul] at hstep
      rw [Finset.sum_range_succ,Nat.cast_succ,← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 m) (hc.intervalIntegrable m (m+1)),mul_add]
      exact add_le_add ih hstep
  have hs : s ⊆ Finset.range (s.sup id + 1) := fun n hn =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hn))
  exact (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => (peak_pos _).le)).trans ((aux _).trans
      (mul_le_mul_of_nonneg_left (peak_integral _ _ _) (by norm_num)))

private theorem log_distance {v : ℝ} {n : ℕ} (hn : 0 < (n : ℝ)) :
    |(n:ℝ) - Real.exp v| ≤ |v - Real.log n| * max (Real.exp v) n := by
  rcases le_total (Real.exp v) (n:ℝ) with h|h
  · have hlog := Real.log_le_log (Real.exp_pos _) h
    rw [Real.log_exp] at hlog
    have he := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos v) hn)
    rw [Real.log_div (Real.exp_pos _).ne' hn.ne',Real.log_exp] at he
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonpos (sub_nonpos.mpr hlog),max_eq_right h]
    linarith only [mul_le_mul_of_nonneg_right he hn.le,div_mul_cancel₀ (Real.exp v) hn.ne']
  · have hp := Real.exp_pos v
    have hlog := Real.log_le_log hn h
    rw [Real.log_exp] at hlog
    have he := Real.log_le_sub_one_of_pos (div_pos hn hp)
    rw [Real.log_div hn.ne' hp.ne',Real.log_exp] at he
    rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonneg (sub_nonneg.mpr hlog),max_eq_left h]
    linarith only [mul_le_mul_of_nonneg_right he hp.le,div_mul_cancel₀ (n:ℝ) hp.ne']

def closePowers (T l r u : ℝ) : Finset ℕ :=
  (resonantSet T l r).filter (fun n : ℕ => |u-Real.log n| ≤ 1)

theorem close_overlap {T K u : ℝ} (ht : 0 < T) (hk : 1 ≤ K) (hu : Real.exp u ≤ K * T)
    (l r : ℝ) : (∑ n ∈ closePowers T l r u, cauchyPeak (T * (u - Real.log n))) ≤
      (3 * K) ^ 2 * (4 * Real.pi) := by
  have hk' := zero_lt_one.trans_le hk
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (peak_grid (Real.exp u)
    (closePowers T l r u)) (sq_nonneg (3*K)))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  obtain ⟨hn',hx⟩ := Finset.mem_filter.mp hn
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hn').1
  have hn₁ : (n:ℝ) ≤ 3*(K*T) := by
    have hn₂ : Real.log n ≤ 1+u := by linarith [(abs_le.mp hx).1]
    refine ((Real.log_le_iff_le_exp hn₀).mp hn₂).trans ?_
    rw [Real.exp_add]
    exact mul_le_mul (by linarith [Real.exp_one_lt_d9]) hu (Real.exp_pos _).le (by norm_num)
  have hd : |(n:ℝ)-Real.exp u| ≤ 3*K * |T*(u-Real.log n)| := by
    refine (log_distance hn₀).trans ?_
    rw [abs_mul,abs_of_pos ht]
    have hm : max (Real.exp u) n ≤ 3*(K*T) := max_le (by linarith [Real.exp_pos u]) hn₁
    exact (mul_le_mul_of_nonneg_left hm (abs_nonneg _)).trans_eq (by ring)
  have hs := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs,mul_pow,sq_abs] at hs
  unfold cauchyPeak
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hs,show (1:ℝ) ≤ (3*K)^2 from one_le_pow₀ (by linarith)]

def edgeProfile (T l r u : ℝ) :=
  ∑ n ∈ resonantSet T l r, (Λ n:ℝ)^2 / n * cauchyPeak (T*(u-Real.log n))

theorem profile_nonneg (T l r u : ℝ) : 0 ≤ edgeProfile T l r u :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (peak_pos _).le

theorem profile_cont (T l r : ℝ) : Continuous (edgeProfile T l r) := by
  unfold edgeProfile cauchyPeak
  fun_prop (disch := intros; positivity)

theorem peak_scaled {T : ℝ} (ht : 1 < T) (a b v : ℝ) :
    (∫ x in a..b, cauchyPeak (T * (x * Real.log T - v))) ≤ Real.pi / (T * Real.log T) := by
  have ht' := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  let f := fun x : ℝ => Real.arctan (T*(x*Real.log T-v))
  have hd (x : ℝ) : HasDerivAt f (T*Real.log T * cauchyPeak (T*(x*Real.log T-v))) x := by
    have h := (Real.hasDerivAt_arctan (T*(x*Real.log T-v))).comp x
      ((((hasDerivAt_id' x).mul_const (Real.log T)).sub_const v).const_mul T)
    convert h using 1 <;> first | rfl | (dsimp [cauchyPeak]; ring)
  have hc : Continuous (fun x => cauchyPeak (T*(x*Real.log T-v))) := by
    unfold cauchyPeak
    fun_prop (disch := intros; positivity)
  rw [le_div_iff₀ (by positivity),mul_comm,← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((hc.const_mul _).intervalIntegrable _ _)]
  unfold f
  linarith [Real.arctan_lt_pi_div_two (T*(b*Real.log T-v)),
    Real.neg_pi_div_two_lt_arctan (T*(a*Real.log T-v))]

theorem profile_integral {T l r : ℝ} (ht : 1 < T) (hlr : l ≤ r) (a b : ℝ) :
    (∫ x in a..b, edgeProfile T l r (x * Real.log T)) ≤
      Real.pi * Real.log T / T * (r * (primeLogCDF T r - primeLogCDF T l)) := by
  have ht' := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  have hi (n : ℕ) (_ : n ∈ resonantSet T l r) : IntervalIntegrable
      (fun x => (Λ n:ℝ)^2 / n * cauchyPeak (T*(x*Real.log T-Real.log n))) volume a b := by
    apply Continuous.intervalIntegrable
    unfold cauchyPeak
    fun_prop (disch := intros; positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (edge_packet_coeff ht hlr) (by positivity))
  unfold edgeProfile
  rw [intervalIntegral.integral_finsetSum hi,Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hn).1
  rw [intervalIntegral.integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (peak_scaled ht a b (Real.log n))
    (by positivity : 0 ≤ (Λ n:ℝ)^2 / n)).trans_eq ?_
  field_simp

/-- info: 'RiemannResearch.Analysis.AnnularPairs.close_overlap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms close_overlap

/-- info: 'RiemannResearch.Analysis.AnnularPairs.profile_integral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms profile_integral

end RiemannResearch.Analysis.AnnularPairs
