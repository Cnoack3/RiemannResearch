import RiemannResearch.Analysis.FourEdgeEulerMaclaurin

/-! Integration by parts for the periodic Bernoulli integrals. We integrate on
integer cells first, keeping both boundary terms. The primitives take equal
values at their two endpoints. -/

noncomputable section

open Complex Set MeasureTheory Filter
open scoped Topology
namespace RiemannResearch.Analysis.FourEdgeEulerMaclaurin

theorem continuous_beta (k : ℕ) : Continuous (beta k) := by
  by_cases hk : k ≤ 7
  · have he : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact continuous_const
    · exact continuous_const
    · change Continuous (fun t : ℝ => t^2/2-t/2+1/12)
      fun_prop
    · change Continuous (fun t : ℝ => t^3/6-t^2/4+t/12)
      fun_prop
    · change Continuous (fun t : ℝ => t^4/24-t^3/12+t^2/24-1/720)
      fun_prop
    · change Continuous (fun t : ℝ => t^5/120-t^4/48+t^3/72-t/720)
      fun_prop
    · change Continuous (fun t : ℝ => t^6/720-t^5/240+t^4/288-t^2/1440+1/30240)
      fun_prop
    · change Continuous (fun t : ℝ => t^7/5040-t^6/1440+t^5/1440-t^3/4320+t/30240)
      fun_prop
  · obtain ⟨n,rfl⟩ : ∃ n : ℕ, k=n+8 := ⟨k-8, by omega⟩
    exact continuous_const

theorem beta_successor_endpoint {k : ℕ} (h2 : 2 ≤ k) (h6 : k ≤ 6) :
    beta (k+1) 1 = beta (k+1) 0 := by
  interval_cases k <;> norm_num [beta]

theorem beta_successor_deriv {k : ℕ} (h2 : 2 ≤ k) (h6 : k ≤ 6) (t : ℝ) :
    HasDerivAt (beta (k+1)) (beta k t) t := by
  have h : HasDerivAt (fun y : ℝ => y) 1 t := hasDerivAt_id t
  have he : k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl
  · convert! (((h.pow 3).div_const 6).sub ((h.pow 2).div_const 4)).add (h.div_const 12) using 1 <;> simp [beta] <;> ring
  · convert! ((((h.pow 4).div_const 24).sub ((h.pow 3).div_const 12)).add ((h.pow 2).div_const 24)).sub_const (1/720) using 1 <;> simp [beta] <;> ring
  · convert! ((((h.pow 5).div_const 120).sub ((h.pow 4).div_const 48)).add ((h.pow 3).div_const 72)).sub (h.div_const 720) using 1 <;> simp [beta] <;> ring
  · convert! (((((h.pow 6).div_const 720).sub ((h.pow 5).div_const 240)).add ((h.pow 4).div_const 288)).sub ((h.pow 2).div_const 1440)).add_const (1/30240) using 1 <;> simp [beta] <;> ring
  · convert! (((((h.pow 7).div_const 5040).sub ((h.pow 6).div_const 1440)).add ((h.pow 5).div_const 1440)).sub ((h.pow 3).div_const 4320)).add (h.div_const 30240) using 1 <;> simp [beta] <;> ring

theorem integrable_integrand {k : ℕ} {s : ℂ} (hs : 1-(k:ℝ) < s.re) :
    IntegrableOn (integrand k s) (Ioi 1) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).exists_bound_of_continuousOn
    (continuous_beta k).continuousOn
  apply ((integrableOn_Ioi_rpow_of_lt (a := -s.re-(k:ℝ)) (by linarith) (by norm_num : 0<(1:ℝ))).const_mul C).mono'
  · unfold integrand
    exact ((Complex.measurable_ofReal.comp ((continuous_beta k).measurable.comp measurable_fract)).mul
      (by fun_prop)).aestronglyMeasurable
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    have hx1 : 1 < x := hx
    have hx0 : 0 < x := by linarith
    rw [integrand, norm_mul, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    have hr : (-s-(k:ℂ)).re = -s.re-(k:ℝ) := by simp
    rw [hr]
    exact mul_le_mul_of_nonneg_right (hC (Int.fract x) ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩)
      (Real.rpow_nonneg hx0.le _)

private theorem interval_integrable {k : ℕ} {s : ℂ} (hs : 1-(k:ℝ) < s.re)
    {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (integrand k s) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact (integrable_integrand hs).mono_set (fun x hx => ha.trans_lt hx.1)

private theorem cell_fract (n : ℕ) {x : ℝ} (hx : x ∈ Ioo ((1:ℝ)+n) ((1:ℝ)+n+1)) :
    Int.fract x = x-(1+n) := by
  calc
    _ = Int.fract ((x-(1+n))+(↑(n+1:ℕ):ℝ)) := congrArg _ (by push_cast; ring)
    _ = Int.fract (x-(1+n)) := Int.fract_add_natCast _ _
    _ = x-(1+n) := Int.fract_eq_self.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem deriv_real_cpow {x : ℝ} (hx : x ≠ 0) (p : ℂ) :
    HasDerivAt (fun y : ℝ => (y:ℂ)^p) (p*(x:ℂ)^(p-1)) x := by
  by_cases hp : p=0
  · subst p
    simpa using hasDerivAt_const x (1:ℂ)
  · exact hasDerivAt_ofReal_cpow_const hx hp

private theorem primitive_cell {k : ℕ} (h2 : 2 ≤ k) (h6 : k ≤ 6) (s : ℂ) (n : ℕ) :
    (∫ x : ℝ in (1+n)..(1+n+1), integrand k s x) =
      (beta (k+1) 0 : ℂ) *
        (((1+n+1:ℝ):ℂ)^(-s-(k:ℂ)) - ((1+n:ℝ):ℂ)^(-s-(k:ℂ))) +
      (s+(k:ℂ)) * ∫ x : ℝ in (1+n)..(1+n+1), integrand (k+1) s x := by
  let a : ℝ := 1+n
  let p : ℂ := -s-(k:ℂ)
  have hx0 {x : ℝ} (hx : x ∈ uIcc a (a+1)) : 0 < x := by
    rw [uIcc_of_le (by linarith)] at hx
    exact (show 0<a by dsimp [a]; positivity).trans_le hx.1
  have hd (x : ℝ) (hx : x ∈ uIcc a (a+1)) := deriv_real_cpow (hx0 hx).ne' p
  have hQ (x : ℝ) : HasDerivAt (fun y : ℝ => (beta (k+1) (y-a) : ℂ)) (beta k (x-a) : ℂ) x := by
    simpa [Function.comp_def] using!
      ((beta_successor_deriv h2 h6 (x-a)).comp x ((hasDerivAt_id x).sub_const a)).ofReal_comp
  have hi1 : IntervalIntegrable (fun x : ℝ => p*(x:ℂ)^(p-1)) volume a (a+1) := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    exact (continuousAt_const.mul
      (Complex.continuousAt_ofReal_cpow_const x (p-1) (Or.inr (hx0 hx).ne'))).continuousWithinAt
  have hi2 : IntervalIntegrable (fun x : ℝ => (beta k (x-a):ℂ)) volume a (a+1) :=
    (Complex.continuous_ofReal.comp ((continuous_beta k).comp (show Continuous (fun x : ℝ => x-a) from continuous_id.sub continuous_const))).intervalIntegrable _ _
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a:=a) (b:=a+1)
    hd (fun x _ => hQ x) hi1 hi2
  have hfr {x : ℝ} (hx : x ∈ uIoo a (a+1)) : Int.fract x = x-a := by
    rw [uIoo_of_lt (by linarith)] at hx
    exact cell_fract n hx
  have he1 : (∫ x : ℝ in a..a+1, integrand k s x) =
      ∫ x : ℝ in a..a+1, (x:ℂ)^p * (beta k (x-a):ℂ) := by
    apply intervalIntegral.integral_congr_uIoo
    intro x hx
    unfold integrand
    rw [hfr hx]
    exact mul_comm _ _
  have he2 : (∫ x : ℝ in a..a+1, p*(x:ℂ)^(p-1)*(beta (k+1) (x-a):ℂ)) =
      p * ∫ x : ℝ in a..a+1, integrand (k+1) s x := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_uIoo
    intro x hx
    change p*(x:ℂ)^(p-1)*(beta (k+1) (x-a):ℂ) =
      p*((beta (k+1) (Int.fract x):ℂ)*(x:ℂ)^(-s-(↑(k+1:ℕ):ℂ)))
    rw [hfr hx, show p-1 = -s-(↑(k+1:ℕ):ℂ) by dsimp [p]; push_cast; ring]
    ring
  change (∫ x : ℝ in a..a+1, integrand k s x) =
    (beta (k+1) 0 : ℂ) * (((a+1:ℝ):ℂ)^p-(a:ℂ)^p) +
      (s+(k:ℂ)) * ∫ x : ℝ in a..a+1, integrand (k+1) s x
  rw [he1, h, he2, show a+1-a=1 by ring, sub_self, beta_successor_endpoint h2 h6]
  dsimp [p]
  ring

private theorem primitive_finite {k : ℕ} (h2 : 2 ≤ k) (h6 : k ≤ 6) {s : ℂ} (hs : 1<s.re) (N : ℕ) :
    (∫ x : ℝ in 1..(1+N), integrand k s x) =
      (beta (k+1) 0 : ℂ) * (((1+N:ℝ):ℂ)^(-s-(k:ℂ))-1) +
        (s+(k:ℂ)) * ∫ x : ℝ in 1..(1+N), integrand (k+1) s x := by
  have hk : 1-(k:ℝ) < s.re := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hk1 : 1-((k+1:ℕ):ℝ) < s.re := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k]
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [Nat.cast_succ, ← add_assoc]
    have hc := primitive_cell h2 h6 s N
    have hN : (1:ℝ) ≤ 1+N := le_add_of_nonneg_right (Nat.cast_nonneg N)
    have hN' : (1:ℝ)+N ≤ 1+N+1 := by linarith
    have hp := intervalIntegral.integral_add_adjacent_intervals
      (interval_integrable hk le_rfl hN) (interval_integrable hk hN hN')
    have hq := intervalIntegral.integral_add_adjacent_intervals
      (interval_integrable hk1 le_rfl hN) (interval_integrable hk1 hN hN')
    rw [← hp, ← hq]
    linear_combination ih + hc

/-- Integration by parts of the actual periodic integral, including its
constant from the lower endpoint. -/
theorem integral_recurrence {k : ℕ} (h2 : 2 ≤ k) (h6 : k ≤ 6) {s : ℂ} (hs : 1<s.re) :
    integral k s = -(beta (k+1) 0 : ℂ) + (s+(k:ℂ)) * integral (k+1) s := by
  have hk : 1-(k:ℝ) < s.re := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hk1 : 1-((k+1:ℕ):ℝ) < s.re := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hseq : Tendsto (fun N : ℕ => (1:ℝ)+N) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun N : ℕ => ((1+N:ℝ):ℂ)^(-s-(k:ℂ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    convert! ((tendsto_rpow_neg_atTop (show 0<s.re+(k:ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) k])).comp hseq) using 1
    funext N
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    change (1+(N:ℝ))^(-s-(k:ℂ)).re = (1+(N:ℝ))^(-(s.re+(k:ℝ)))
    congr 1
    simp <;> ring
  have hI := intervalIntegral_tendsto_integral_Ioi 1 (integrable_integrand (s:=s) hk) hseq
  have hI' := intervalIntegral_tendsto_integral_Ioi 1 (integrable_integrand (s:=s) hk1) hseq
  have h := ((hpow.sub_const 1).const_mul (beta (k+1) 0:ℂ)).add (hI'.const_mul (s+(k:ℂ)))
  have hh := tendsto_nhds_unique hI
    (h.congr' (Eventually.of_forall (fun N => (primitive_finite h2 h6 hs N).symm)))
  simpa [integral] using hh

#print axioms integral_recurrence

end RiemannResearch.Analysis.FourEdgeEulerMaclaurin
