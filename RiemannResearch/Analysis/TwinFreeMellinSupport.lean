/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.PrimeOnlySineKernel
import RiemannResearch.RH.ParetoResiduePalmSineLimit

/-!
# A weighted prime support without twins with the same local Mellin limit

Each prime weight is transported to a prime within four sites. Repeated
destinations retain the sum of the incoming weights. Only the local
kernel and its Palm intensity are compared, not the full arithmetic data.
-/

noncomputable section
open Filter Finset
open scoped Topology
namespace RiemannResearch.Analysis.TwinFreeMellinSupport
open RiemannResearch.RH MontgomeryPrimeTrace RiemannResearch.RH.Pareto.ResidueMellin

def move (p : ℕ) : ℕ := if p = 3 then 7 else if (p+2).Prime then p+2 else p

theorem destination {p : ℕ} (hp : p.Prime) :
    (move p).Prime ∧ ¬(move p+2).Prime ∧ p ≤ move p ∧ move p ≤ p+4 := by
  by_cases h : p = 3
  · subst p
    decide
  rw [move,if_neg h]
  by_cases hq : (p+2).Prime
  · rw [if_pos hq]
    refine ⟨hq,?_,by omega,by omega⟩
    intro hr
    have h2 := hp.two_le
    have nd (n : ℕ) (hn : n.Prime) (hne : n ≠ 3) : ¬ 3 ∣ n := by
      intro hd
      rcases (Nat.dvd_prime hn).mp hd with h1|h3 <;> omega
    have := nd p hp h
    have hq' := nd _ hq (by omega)
    have hr' := nd _ hr (by omega)
    omega
  · rw [if_neg hq]
    exact ⟨hp,hq,le_rfl,by omega⟩

theorem no_twins {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : move p + 2 ≠ move q := by
  intro he
  exact (destination hp).2.1 (he.symm ▸ (destination hq).1)

private theorem phase_bound (a b : ℝ) :
    ‖Complex.exp ((a:ℂ)*Complex.I) - Complex.exp ((b:ℂ)*Complex.I)‖ ≤ |a-b| := by
  have he : Complex.exp ((a:ℂ)*Complex.I) - Complex.exp ((b:ℂ)*Complex.I) =
      (Complex.exp (Complex.I * ((a-b:ℝ):ℂ)) - 1) * Complex.exp ((b:ℂ)*Complex.I) := by
    rw [sub_mul,one_mul,← Complex.exp_add, Complex.ofReal_sub]
    congr 2
    ring
  rw [he,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
  simpa only [Real.norm_eq_abs] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=a-b))

private theorem move_bound {p : ℕ} (hp : p.Prime) {T : ℝ} (ht : 1 < T) (g : ℝ) :
    ‖centeredLogPhase T g (move p) - centeredLogPhase T g p‖ ≤
      4 * Real.pi * |g| / Real.log T := by
  have hp2 := hp.two_le
  obtain ⟨_,_,hl,hu⟩ := destination hp
  have hp0 : 0 < (p:ℝ) := by positivity
  have hle : (p:ℝ) ≤ move p := by exact_mod_cast hl
  have hm0 := hp0.trans_le hle
  have ht0 := Real.log_pos ht
  have hlog : |Real.log (move p) - Real.log p| ≤ 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hp0 hle)),← Real.log_div hm0.ne' hp0.ne']
    apply (Real.log_le_sub_one_of_pos (by positivity)).trans
    have hh : (move p:ℝ) ≤ 3*p := by exact_mod_cast (show move p ≤ 3*p by omega)
    linarith [(div_le_iff₀ hp0).mpr hh]
  unfold centeredLogPhase
  apply (phase_bound _ _).trans
  rw [← mul_sub, sub_sub_sub_cancel_right, ← sub_div, abs_mul, abs_div,
    abs_of_pos ht0,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
  calc
    _ ≤ 2 * Real.pi * |g| * (2 / Real.log T) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog ht0.le) (by positivity)
    _ = _ := by ring

def relocated (T g : ℝ) : ℂ :=
  ∑ p ∈ range (⌊T⌋₊ + 1), ((primeSquareWeight p / Real.log T : ℝ) : ℂ) *
    centeredLogPhase T g (move p)

theorem transfer {T : ℝ} (ht : 1 < T) (g : ℝ) :
    ‖relocated T g - primeOnlyKernel T g‖ ≤
      ‖primeOnlyKernel T 0‖ * (4 * Real.pi * |g| / Real.log T) := by
  have h0 : primeOnlyKernel T 0 =
      ((∑ n ∈ range (⌊T⌋₊+1), primeSquareWeight n / Real.log T : ℝ) : ℂ) := by
    simp [primeOnlyKernel, centeredLogPhase]
  have ht0 := Real.log_pos ht
  rw [h0,Complex.norm_real,Real.norm_eq_abs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  rw [relocated,primeOnlyKernel,← sum_sub_distrib,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
  by_cases hp : p.Prime
  · have hw : 0 ≤ primeSquareWeight p / Real.log T := by
      rw [primeSquareWeight,if_pos hp]
      exact div_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le))
        (by positivity)) ht0.le
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left (move_bound hp ht g) hw
  · simp [primeSquareWeight,hp]

theorem same_sine (g : ℝ) :
    Tendsto (fun T => relocated T g) atTop (𝓝 (Real.sinc (Real.pi*g) : ℂ)) := by
  have hm : Tendsto (fun T => ‖primeOnlyKernel T 0‖) atTop (𝓝 1) := by
    simpa using (primeOnlyKernel_tendsto 0).norm
  have hh := hm.mul (Real.tendsto_log_atTop.const_div_atTop (4 * Real.pi * |g|))
  rw [mul_zero] at hh
  have hd : Tendsto (fun T => relocated T g - primeOnlyKernel T g) atTop (𝓝 0) :=
    squeeze_zero_norm' ((eventually_gt_atTop (1:ℝ)).mono fun T ht => transfer ht g) hh
  simpa only [sub_add_cancel,zero_add] using hd.add (primeOnlyKernel_tendsto g)

theorem same_palm_diagonal (g : ℝ) :
    Tendsto (fun T => 1 - ‖relocated T g‖^2) atTop (𝓝 (reducedSineKernel g g)) := by
  rw [reducedSineKernel_diag]
  simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using
    ((same_sine g).norm.pow 2).const_sub (1:ℝ)

end RiemannResearch.Analysis.TwinFreeMellinSupport
