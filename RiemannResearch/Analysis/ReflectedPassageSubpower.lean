import RiemannResearch.Analysis.ReflectedPassagePrimeRows

/-!
# The power of the first omitted prime detected by optimized reflected passage

At the central endpoint take the raw reflected passage divided by the square
root of the mesh count. The first omitted prime has log `logCell (n^3) n 0`.
A fixed occurrence with displacement d contributes at least a constant
depending on the occurrence times the |d| - th power of this prime. This lower
bound holds for the optimized passage itself, because one allowed path spends
the entire clock interval in a favorable row. The matching upper bound uses
the amplitude bound on all cells and the unit total duration of a path.

The resulting characterization concerns a uniform bound over the whole
positive-height zero prefix along arbitrarily large cutoffs. In particular a
subpower bound over the prefix is equivalent to RH. The bound for the actual
zeros remains open. The earlier Airy convergence averages a bounded continuous
test over the sampled occurrence and has no such uniform quantifier.

Source: the prime-phase passage research discussion, the nth-prime asymptotic
in ReflectedPassagePrimeRows, and the deterministic passage stability estimate
in SharedPrimeArrayBounds.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualInfinitePrimeTorus ActualZeroOrdinate ActualZeroCollisionCertificate

/-- For a fixed positive ordinate, every power strictly smaller than the
absolute displacement is eventually exceeded by any fixed factor. -/
theorem reflectedOrigin_over_power_diverges (order : RowOrder) {a d γ : ℝ}
    (ha : a < |d|) (hγ : 0 < γ) :
    Tendsto (fun n : ℕ => reflectedOrigin order n (n^3) d γ /
      Real.exp (a * logCell (n^3) n 0)) atTop atTop := by
  let C := (2 * Real.pi + 1) / γ
  have hp : 0 < |d| - a := sub_pos.mpr ha
  apply tendsto_atTop.2
  intro B
  filter_upwards [reflectedOrigin_eventual_lower order d γ hγ,
    reflectedTopLog_tendsto_atTop.eventually_ge_atTop ((4 * B + |d| * C) / (|d| - a))] with n hlow hlog
  let L := logCell (n^3) n 0
  have hlinear : 4 * B + |d| * C ≤ L * (|d| - a) := (div_le_iff₀ hp).mp hlog
  have h : B ≤ Real.exp (|d| * (L-C) - a * L) / 4 := by
    nlinarith only [hlinear, Real.add_one_le_exp (|d| * (L-C) - a * L)]
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  calc
    B * Real.exp (a * L) ≤ (Real.exp (|d| * (L-C) - a * L) / 4) * Real.exp (a * L) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = Real.exp (|d| * (L-C)) / 4 := by
      rw [div_mul_eq_mul_div, ← Real.exp_add, sub_add_cancel]
    _ ≤ _ := hlow

/-- A cofinal upper bound by a constant times the a-th power of the first
omitted prime, simultaneous for every occurrence in the cumulative prefix. -/
def CofinalReflectedPowerBound (order : RowOrder) (a : ℝ) : Prop :=
  ∃ C : ℝ, ∀ H : ℝ, ∃ T : ℝ, H ≤ T ∧ ∀ ρ ∈ ActualZeroOrdinate.cutoff T,
    reflectedOrigin order (rows T) (mesh T) (ρ.re-1/2) ρ.im ≤
      C * Real.exp (a * logCell (mesh T) (rows T) 0)

/-- The obstruction direction works for every real exponent. -/
theorem displacement_le_of_cofinalReflectedPowerBound (order : RowOrder) {a : ℝ}
    (h : CofinalReflectedPowerBound order a) :
    ∀ H : ℝ, ∀ ρ ∈ ActualZeroOrdinate.cutoff H, |ρ.re - 1/2| ≤ a := by
  obtain ⟨C,hC⟩ := h
  intro H ρ hρ
  obtain ⟨hz,hpos,hheight⟩ := mem_cutoff.mp hρ
  by_contra! hne
  have hd := (reflectedOrigin_over_power_diverges order hne hpos).comp
    cubic_schedule_limits.rows_atTop
  obtain ⟨A,hA⟩ := eventually_atTop.1 (hd.eventually_gt_atTop C)
  obtain ⟨T,hT,hu⟩ := hC (max A H)
  have he : ρ ∈ ActualZeroOrdinate.cutoff T := mem_cutoff.mpr ⟨hz,hpos,hheight.trans ((le_max_right _ _).trans hT)⟩
  have hb := (div_le_iff₀ (Real.exp_pos _)).mpr (hu ρ he)
  exact (not_lt.mpr hb) (hA T ((le_max_left _ _).trans hT))

private theorem logCell_le_top {n m : ℕ} (j : Fin n) (r : ℕ) (hr : r < 3*m) :
    logCell m j r ≤ logCell m n 0 := by
  have hi : j.val*(3*m)+r ≤ n*(3*m)+0 := calc
    _ ≤ (j.val+1)*(3*m) := by rw [Nat.add_mul,Nat.one_mul]; omega
    _ ≤ n*(3*m) := Nat.mul_le_mul_right _ j.isLt
    _ = _ := rfl
  unfold logCell
  apply Real.log_le_log
  · exact_mod_cast (orderedPrime (j.val*(3*m)+r)).property.pos
  · exact_mod_cast orderedPrime_strictMono.monotone hi

private theorem topLog_pos (m n : ℕ) : 0 < logCell m n 0 := by
  unfold logCell
  apply Real.log_pos
  exact_mod_cast (orderedPrime (n*(3*m)+0)).property.one_lt

private theorem field_orbit_eq_pareto_zero (order : RowOrder) (n m : ℕ) (d γ x y : ℝ) :
    field .orbit order n m d γ x y = field .pareto order n m 0 γ x y := by
  have he (j : ℕ) : row .orbit m d γ j = row .pareto m 0 γ j := by
    funext t
    simp only [row,step,View.amplitude,zero_mul,Real.cosh_zero,one_mul]
  simp only [field,he]

/-- The simultaneous upper bound uses every fixed row, with unit total time. -/
theorem reflectedOrigin_top_upper (order : RowOrder) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (d γ : ℝ) :
    reflectedOrigin order n m d γ ≤ Real.sqrt 2 * Real.exp (|d| * logCell m n 0) := by
  let H := logCell m n 0
  let k := (n:ℝ)^(1/6:ℝ) * Real.sqrt (m:ℝ)
  let x := reflectedOrigin order n m d γ
  let y := reflectedOrigin order n m 0 γ
  have hk : 0 < k := by dsimp [k]; positivity
  have hd := field_difference .pareto .orbit order (m := m) hn d γ 0 0 H
    (by simp [left,right]) (topLog_pos m n).le (fun j r hr => logCell_le_top j r hr)
  have he : field .pareto order n m d γ 0 0 - field .orbit order n m d γ 0 0 = k * (x-y) := by
    rw [field_orbit_eq_pareto_zero, field_origin_reflected order n m hm,
      field_origin_reflected order n m hm]
    dsimp [k,x,y]
    ring
  rw [he] at hd
  have hd' : k*(x-y) ≤ k*(Real.sqrt 2 * (Real.exp (|d| * H)-1)) := by
    apply (le_abs_self _).trans
    simpa only [k,right,left,mul_zero,zero_mul,add_zero,sub_zero,mul_one] using hd
  have hxy : x-y ≤ Real.sqrt 2 * (Real.exp (|d| * H)-1) := le_of_mul_le_mul_left hd' hk
  have hy : y ≤ Real.sqrt 2 := (le_abs_self _).trans (reflectedOrigin_critical order hn hm γ)
  change x ≤ Real.sqrt 2 * Real.exp (|d| * H)
  nlinarith only [hxy,hy]

/-- The admissible power exponents are exactly the half-widths of strips
containing all positive-height zeros. The upper bound holds even before the
cofinal quantifier, once the cubic array has a row. -/
theorem cofinalReflectedPowerBound_iff_strip (order : RowOrder) (a : ℝ) :
    CofinalReflectedPowerBound order a ↔ ∀ H : ℝ, ∀ ρ ∈ ActualZeroOrdinate.cutoff H, |ρ.re - 1/2| ≤ a := by
  refine ⟨displacement_le_of_cofinalReflectedPowerBound order, ?_⟩
  intro h
  refine ⟨Real.sqrt 2, fun H => ?_⟩
  obtain ⟨T, hn, hT⟩ := ((cubic_schedule_limits.rows_atTop.eventually_gt_atTop 0).and
    (eventually_ge_atTop H)).exists
  refine ⟨T, hT, ?_⟩
  intro ρ hρ
  have hu := reflectedOrigin_top_upper order (m := mesh T) hn (by unfold mesh; positivity)
    (ρ.re-1/2) ρ.im
  apply hu.trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (h T ρ hρ) (topLog_pos _ _).le)

/-- Exact log growth for the optimized reflected origin at any fixed positive
ordinate. The passage is positive eventually, so the real logarithm here
has its ordinary meaning. -/
theorem reflectedOrigin_log_growth (order : RowOrder) (d γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun n : ℕ => Real.log (reflectedOrigin order n (n^3) d γ) / logCell (n^3) n 0)
      atTop (𝓝 |d|) := by
  have hlo := reflectedOrigin_eventual_lower order d γ hγ
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have h := (reflectedOrigin_over_power_diverges order hb hγ).eventually_gt_atTop 1
    filter_upwards [h] with n hn
    have hh : Real.exp (b * logCell (n^3) n 0) < reflectedOrigin order n (n^3) d γ := by
      simpa only [one_mul] using (lt_div_iff₀ (Real.exp_pos _)).mp hn
    apply (lt_div_iff₀ (topLog_pos _ _)).mpr
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hh
  · intro b hb
    have hb' : 0 < b - |d| := sub_pos.mpr hb
    filter_upwards [hlo, reflectedTopLog_tendsto_atTop.eventually_gt_atTop
      (Real.log (Real.sqrt 2) / (b - |d|)), eventually_gt_atTop (0 : ℕ)] with n hn hlog hnpos
    have hpos : 0 < reflectedOrigin order n (n^3) d γ := lt_of_lt_of_le (by positivity) hn
    have hu := Real.log_le_log hpos (reflectedOrigin_top_upper order (m := n^3) hnpos (by positivity) d γ)
    have htwo : Real.sqrt (2:ℝ) ≠ 0 := by positivity
    rw [Real.log_mul htwo (Real.exp_ne_zero _), Real.log_exp] at hu
    apply (div_lt_iff₀ (topLog_pos _ _)).mpr
    nlinarith only [(div_lt_iff₀ hb').mp hlog,hu]

/-- The cofinal cutoffs and the comparison constant may depend on a. -/
theorem cofinalReflectedSubpower_iff_RH (order : RowOrder) :
    (∀ a : ℝ, 0 < a → CofinalReflectedPowerBound order a) ↔ RiemannHypothesis := by
  have hc : (∀ T : ℝ, ∀ ρ ∈ ActualZeroOrdinate.cutoff T, ρ.re = 1/2) ↔ RiemannHypothesis :=
    MontgomeryFormFactor.cofinal_fejer_critical_line_iff.symm.trans
      MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH
  constructor
  · intro h
    apply hc.mp
    intro H ρ hρ
    by_contra hne
    have hp : 0 < |ρ.re - 1/2| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have ht := displacement_le_of_cofinalReflectedPowerBound order
      (h (|ρ.re - 1/2| / 2) (by linarith)) H ρ hρ
    linarith
  · intro h a ha
    apply (cofinalReflectedPowerBound_iff_strip order a).mpr
    intro T ρ hρ
    rw [hc.mpr h T ρ hρ, sub_self, abs_zero]
    exact ha.le

#print axioms reflectedOrigin_log_growth
#print axioms cofinalReflectedPowerBound_iff_strip
#print axioms cofinalReflectedSubpower_iff_RH

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
