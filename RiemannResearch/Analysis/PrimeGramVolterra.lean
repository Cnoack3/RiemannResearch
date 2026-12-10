import RiemannResearch.Analysis.PrimeGramHilbert
import RiemannResearch.Analysis.PrimeGramMoments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integral divided differences without a spacing denominator

Iterating a scalar Volterra integral gives the confluent exponential columns.
The Newton recursion holds even at repeated nodes and its error bound involves
only the cluster radius. The frequency variable ranges over the unit interval.
-/
noncomputable section
open MeasureTheory Set
open scoped BigOperators Interval
namespace RiemannResearch.Analysis.PrimeGramCurvature

def wave (c u t : ℝ) : ℂ := Complex.exp (Complex.I * ((c*u*t : ℝ) : ℂ))

theorem wave_cont (c u : ℝ) : Continuous (wave c u) := by unfold wave; fun_prop

@[simp] theorem norm_wave (c u t : ℝ) : ‖wave c u t‖ = 1 := by
  rw [wave,mul_comm,Complex.norm_exp_ofReal_mul_I]

private theorem wave_sub (c u t s : ℝ) : wave c u (t-s) = wave c u t * wave c u (-s) := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem wave_mul_neg (c u v s : ℝ) : wave c u (-s) * wave c v s = wave c (v-u) s := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem wave_zero (c u : ℝ) : wave c u 0 = 1 := by simp [wave]

theorem wave_lipschitz_zero (c u t : ℝ) : ‖wave c u t - 1‖ ≤ |c| * |u| * |t| := by
  simpa [wave,Real.norm_eq_abs,abs_mul] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=c*u*t))

def volterra (c : ℝ) : List ℝ → ℝ → ℝ → ℂ
  | [], b, t => wave c b t
  | u::us, b, t => wave c u t * ∫ s in (0:ℝ)..t, wave c u (-s) * volterra c us b s

theorem volterra_cont (c : ℝ) (us : List ℝ) (b : ℝ) : Continuous (volterra c us b) := by
  induction us with
  | nil => exact wave_cont _ _
  | cons u us ih =>
    have h := ((wave_cont c u).comp continuous_neg).mul ih
    exact (wave_cont c u).mul (intervalIntegral.differentiable_integral_of_continuous h).continuous

theorem volterra_cons (c u b t : ℝ) (us : List ℝ) :
    volterra c (u::us) b t = ∫ s in (0:ℝ)..t, wave c u (t-s)*volterra c us b s := by
  change wave c u t * (∫ s in (0:ℝ)..t, wave c u (-s) * volterra c us b s) = _
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  change wave c u t * (wave c u (-s) * volterra c us b s) = wave c u (t-s) * volterra c us b s
  rw [wave_sub, mul_assoc]

theorem wave_hasDerivAt (c u t : ℝ) :
    HasDerivAt (wave c u) ((Complex.I * ((c*u : ℝ) : ℂ)) * wave c u t) t := by
  have hh : HasDerivAt (fun x : ℝ ↦ ((Complex.I * ((c*u:ℝ):ℂ)) * (x:ℂ)))
      (Complex.I * ((c*u:ℝ):ℂ)) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x:=t)).const_mul (Complex.I * ((c*u:ℝ):ℂ))
  unfold wave
  simp only [Complex.ofReal_mul, ← mul_assoc]
  convert hh.cexp using 1 <;> simp [mul_comm,mul_left_comm,mul_assoc]

theorem volterra_difference (c : ℝ) (us : List ℝ) (a b t : ℝ) :
    volterra c us b t - volterra c us a t =
      (Complex.I * ((c*(b-a):ℝ):ℂ)) * volterra c (us ++ [a]) b t := by
  let z := Complex.I * ((c*(b-a):ℝ):ℂ)
  induction us generalizing t with
  | nil =>
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a:=0) (b:=t) (fun s _ ↦ wave_hasDerivAt c (b-a) s)
      ((continuous_const.mul (wave_cont c (b-a))).intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul,wave_zero] at hi
    have hp : wave c a t * wave c (b-a) t = wave c b t := by
      unfold wave
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp only [List.nil_append,volterra,wave_mul_neg]
    rw [show z * (wave c a t * ∫ s in (0:ℝ)..t, wave c (b-a) s) =
      wave c a t * (z * ∫ s in (0:ℝ)..t, wave c (b-a) s) by ring]
    change z * (∫ s in (0:ℝ)..t, wave c (b-a) s) = _ at hi
    rw [hi,mul_sub,hp,mul_one]
  | cons u us ih =>
    have hi (b : ℝ) : IntervalIntegrable (fun s ↦ wave c u (-s)*volterra c us b s) volume 0 t :=
      (((wave_cont c u).comp continuous_neg).mul (volterra_cont c us b)).intervalIntegrable _ _
    simp only [List.cons_append,volterra]
    rw [← mul_sub, ← intervalIntegral.integral_sub (hi b) (hi a)]
    simp_rw [← mul_sub, ih]
    change _ = z * _
    rw [mul_left_comm z]
    apply congrArg (wave c u t * ·)
    conv_rhs => rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    ring

private def simplexMass (r : ℕ) (t : ℝ) : ℝ := t^r / r.factorial

private theorem simplexMass_step (r : ℕ) (t : ℝ) :
    (∫ s in (0:ℝ)..t, simplexMass r s) = simplexMass (r+1) t := by
  unfold simplexMass
  rw [intervalIntegral.integral_div,integral_pow,Nat.factorial_succ]
  push_cast
  have hr : (r:ℝ)+1 ≠ 0 := by positivity
  have hr' : (r.factorial:ℝ) ≠ 0 := by positivity
  simp only [zero_pow (Nat.succ_ne_zero _),sub_zero]
  field_simp <;> ring

theorem volterra_uniform_error {h : ℝ} (hh : 0 ≤ h) (c : ℝ) (us : List ℝ) (b : ℝ)
    (hs : ∀ u ∈ us, |u| ≤ h) (hb : |b| ≤ h) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖volterra c us b t - (t^(us.length)/(us.length.factorial : ℝ) : ℝ)‖ ≤
      (us.length+1:ℕ)*|c| * h := by
  induction us generalizing t with
  | nil =>
    simpa [volterra] using (wave_lipschitz_zero c b t).trans
      (calc |c| * |b| * |t| ≤ |c| * h*1 := mul_le_mul
              (mul_le_mul_of_nonneg_left hb (abs_nonneg c))
              (by simpa [abs_of_nonneg ht.1] using ht.2) (abs_nonneg _) (by positivity)
            _ = _ := by ring)
  | cons u us ih =>
    let r := us.length
    have hrest : ∀ v ∈ us, |v| ≤ h := fun v hv ↦ hs _ (List.mem_cons_of_mem _ hv)
    have hu := hs u (by simp)
    have hpoly : Continuous (simplexMass r) := by unfold simplexMass; fun_prop
    have hcmp : (∫ s in (0:ℝ)..t, (simplexMass r s : ℂ)) = (simplexMass (r+1) t : ℂ) := by
      rw [intervalIntegral.integral_ofReal, simplexMass_step]
    have hi : Continuous (fun s ↦ wave c u (t-s) * volterra c us b s) :=
      ((wave_cont c u).comp (continuous_const.sub continuous_id)).mul (volterra_cont c us b)
    change ‖volterra c (u::us) b t - (simplexMass (r+1) t : ℂ)‖ ≤ _
    have hpoly' : Continuous (fun s : ℝ ↦ (simplexMass r s:ℂ)) := Complex.continuous_ofReal.comp hpoly
    rw [volterra_cons, ← hcmp, ← intervalIntegral.integral_sub (hi.intervalIntegrable (μ:=volume) 0 t)
      (hpoly'.intervalIntegrable (μ:=volume) 0 t)]
    have hpt (s : ℝ) (hs₀ : s ∈ Ι (0:ℝ) t) :
        ‖wave c u (t-s)*volterra c us b s - (simplexMass r s : ℂ)‖ ≤
        ((r:ℝ)+2)*|c| * h := by
      rw [uIoc_of_le ht.1] at hs₀
      have hst : s ∈ Icc (0:ℝ) 1 := ⟨hs₀.1.le,hs₀.2.trans ht.2⟩
      have hsμ : ‖(simplexMass r s : ℂ)‖ ≤ 1 := by
        change ‖((s^r/(r.factorial:ℝ):ℝ):ℂ)‖ ≤ 1
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (pow_nonneg hst.1 _) (Nat.cast_nonneg _))]
        apply (div_le_one (by exact_mod_cast Nat.factorial_pos r)).mpr
        exact (pow_le_one₀ hst.1 hst.2).trans (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero r))
      have he := ih hrest hst
      have hp := (wave_lipschitz_zero c u (t-s)).trans (show |c| * |u| * |t-s| ≤ |c| * h by
        rw [abs_of_nonneg (sub_nonneg.mpr hs₀.2)]
        have hΔ : t-s ≤ 1 := by linarith [hst.1,ht.2]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (abs_nonneg c))
          (sub_nonneg.mpr hs₀.2)).trans (mul_le_of_le_one_right (by positivity) hΔ))
      calc
        _ = ‖wave c u (t-s)*(volterra c us b s - (simplexMass r s : ℂ)) +
              (wave c u (t-s)-1)*(simplexMass r s : ℂ)‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
        _ ≤ ((us.length+1:ℕ):ℝ)*|c| * h + |c| * h*1 := by
          simp only [norm_mul,norm_wave,one_mul]
          exact add_le_add he (mul_le_mul hp hsμ (norm_nonneg _) (by positivity))
        _ = _ := by dsimp [r]; push_cast; ring
    apply (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans
    rw [sub_zero,abs_of_nonneg ht.1]
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    exact (mul_le_of_le_one_right (by positivity) ht.2).trans_eq (by dsimp [r]; ring)


def nodePrefix (u : ℕ → ℝ) (r : ℕ) : List ℝ := (List.range r).map u

def prefixProduct (u : ℕ → ℝ) (r : ℕ) (b : ℝ) : ℂ :=
  ∏ i ∈ Finset.range r, ((b-u i : ℝ) : ℂ)

theorem wave_newton_remainder (c t : ℝ) (u : ℕ → ℝ) (r : ℕ) (b : ℝ) :
    wave c b t =
      (∑ i ∈ Finset.range r, (Complex.I*(c:ℂ))^i *
        volterra c (nodePrefix u i) (u i) t * prefixProduct u i b) +
      (Complex.I*(c:ℂ))^r * volterra c (nodePrefix u r) b t * prefixProduct u r b := by
  induction r with
  | zero => simp [nodePrefix, prefixProduct,volterra]
  | succ r ih =>
    have h := volterra_difference c (nodePrefix u r) (u r) b t
    have hp : nodePrefix u (r+1) = nodePrefix u r ++ [u r] := by
      simp [nodePrefix,List.range_succ]
    have hf : prefixProduct u (r+1) b = prefixProduct u r b * ((b-u r : ℝ) : ℂ) := by
      simp [prefixProduct,Finset.prod_range_succ]
    rw [Finset.sum_range_succ,pow_succ,hp,hf,ih]
    rw [show volterra c (nodePrefix u r) b t = volterra c (nodePrefix u r) (u r) t +
      (Complex.I * ((c*(b-u r):ℝ):ℂ)) * volterra c (nodePrefix u r ++ [u r]) b t by
        linear_combination h]
    push_cast
    ring

theorem wave_newton_at_node (c t : ℝ) (u : ℕ → ℝ) {k j : ℕ} (hj : j < k) :
    wave c (u j) t = ∑ i ∈ Finset.range k, (Complex.I*(c:ℂ))^i *
      volterra c (nodePrefix u i) (u i) t * prefixProduct u i (u j) := by
  have hz : prefixProduct u k (u j) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_range.mpr hj)
    simp
  simpa [hz] using wave_newton_remainder c t u k (u j)

theorem volterra_norm_le_one (c : ℝ) (us : List ℝ) (b : ℝ) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) : ‖volterra c us b t‖ ≤ 1 := by
  induction us generalizing t with
  | nil => simp [volterra]
  | cons a us ih =>
    rw [volterra_cons]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=1) ?_).trans
    · simpa [abs_of_nonneg ht.1] using ht.2
    · intro s hs
      rw [uIoc_of_le ht.1] at hs
      simpa [norm_mul] using ih (show s ∈ Icc (0:ℝ) 1 from ⟨hs.1.le,hs.2.trans ht.2⟩)

end RiemannResearch.Analysis.PrimeGramCurvature
