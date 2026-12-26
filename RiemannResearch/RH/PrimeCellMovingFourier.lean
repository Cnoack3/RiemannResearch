import RiemannResearch.NumberTheory.PrimeNumberTheorem.Consequences
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import RiemannResearch.RH.PrimeCellFourier
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reciprocal prime cells at a moving Fourier center

Source: user-provided moving-center argument. We retain the cell midpoint and
both sinc factors in the exact identity. See PrimeCellMovingFourier.md for
the analytic estimates and the distinction between Gram and DPP scaling.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace RiemannResearch.RH.Pareto.PrimeCell

def cellCenter (j : ℕ) : ℝ :=
  (1 / (prime j : ℝ) + 1 / ((prime j : ℝ) + 1)) / 2

private theorem integrate_wave {l u x : ℝ} (h : l ≤ u) (hx : x ≠ 0) :
    (∫ t in Ioc l u, wave x t) =
      ((u - l : ℝ) : ℂ) * wave x ((u + l) / 2) *
        (Real.sinc (Real.pi * x * (u - l)) : ℂ) := by
  let c : ℂ := ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I
  let z : ℝ := Real.pi * x * (u - l)
  have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (by positivity) hx)) Complex.I_ne_zero
  have hw (t : ℝ) : wave x t = Complex.exp (c * t) := by
    unfold wave c
    rw [Complex.ofReal_mul, mul_right_comm]
  rw [← intervalIntegral.integral_of_le h]
  simp_rw [hw]
  rw [integral_exp_mul_complex hc]
  have hu : c * (u : ℂ) = c * (((u + l) / 2 : ℝ) : ℂ) + (z : ℂ) * Complex.I := by
    unfold c z
    push_cast
    ring
  have hl : c * (l : ℂ) = c * (((u + l) / 2 : ℝ) : ℂ) + (-(z : ℂ)) * Complex.I := by
    unfold c z
    push_cast
    ring
  have es : Complex.exp ((z : ℂ) * Complex.I) - Complex.exp (-(z : ℂ) * Complex.I) =
      2 * (z : ℂ) * (Real.sinc z : ℂ) * Complex.I := by
    have hs : z * Real.sinc z = Real.sin z := by
      by_cases hz : z = 0
      · simp [hz]
      rw [Real.sinc_of_ne_zero hz, mul_div_cancel₀ _ hz]
    rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      mul_assoc (2 : ℂ) (z : ℂ), ← Complex.ofReal_mul, hs, Complex.ofReal_sin]
    ring
  rw [hu, hl, Complex.exp_add, Complex.exp_add, ← mul_sub, es, div_eq_iff hc]
  unfold z c
  push_cast
  ring

theorem waveCell_sinc (x : ℝ) (j : ℕ) :
    waveCell x j = (mass j : ℂ) * wave x (cellCenter j) *
      (Real.sinc (Real.pi * x * mass j) : ℂ) := by
  by_cases hx : x = 0
  · simp [hx, waveCell_zero, wave]
  have hp : (0 : ℝ) < prime j := by exact_mod_cast (isPrime j).pos
  have hw : 1 / (prime j : ℝ) - 1 / ((prime j : ℝ) + 1) = mass j := by
    unfold mass
    field_simp
    ring
  rw [waveCell, cell, integrate_wave (one_div_le_one_div_of_le hp (by linarith)) hx, hw]
  rfl

theorem waveCell_decay {x : ℝ} (hx : 0 < x) (j : ℕ) :
    ‖waveCell x j‖ ≤ 1 / (Real.pi * x) := by
  have hm := mass_pos j
  rw [waveCell_sinc, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm,
    wave, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    Real.sinc_of_ne_zero (by positivity), abs_div,
    abs_of_pos (by positivity : 0 < Real.pi*x*mass j)]
  calc
    _ ≤ mass j * (1 / (Real.pi * x * mass j)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)) hm.le
    _ = _ := by field_simp

def cellTerm (x y : ℝ) (j : ℕ) : ℂ :=
  waveCell x j * star (waveCell y j) / (mass j : ℂ)

theorem cellTerm_norm (x y : ℝ) (j : ℕ) : ‖cellTerm x y j‖ ≤ mass j := by
  rw [cellTerm, norm_div, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (mass_pos j), div_le_iff₀ (mass_pos j)]
  exact mul_le_mul (waveCell_norm x j) (waveCell_norm y j) (norm_nonneg _) (mass_pos j).le

theorem cellTerm_summable (x y : ℝ) : Summable (cellTerm x y) :=
  Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (cellTerm_norm x y) sum_mass)

theorem cellTerm_sinc (x y : ℝ) (j : ℕ) :
    cellTerm x y j =
      (mass j : ℂ) * (Real.sinc (Real.pi * x * mass j) : ℂ) *
        (Real.sinc (Real.pi * y * mass j) : ℂ) * wave (x-y) (cellCenter j) := by
  have h (u : ℝ) : wave x u * star (wave y u) = wave (x-y) u := by
    simp only [wave, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [cellTerm, waveCell_sinc, waveCell_sinc, star_mul, star_mul, ← h,
    show star (mass j : ℂ) = (mass j : ℂ) by simp,
    show ∀ t : ℝ, star (t : ℂ) = (t : ℂ) by simp,
    div_eq_iff (Complex.ofReal_ne_zero.mpr (mass_pos j).ne')]
  ring

def atCenter (R a : ℝ) := R^2 + R*a

/-- W is the scaled cell length, V the scaled cell midpoint. -/
def profile (d r a b : ℝ) : ℂ :=
  let W := 1 / (r * (r+d))
  let V := (1/r + 1/(r+d)) / 2
  (W : ℂ) * (Real.sinc (Real.pi * (1 + d*a) * W) : ℂ) *
    (Real.sinc (Real.pi * (1 + d*b) * W) : ℂ) * wave (a-b) V

theorem scaled_cell {R : ℝ} (hR : 0 < R) (a b : ℝ) (j : ℕ) :
    ((R^2 : ℝ) : ℂ) * cellTerm (atCenter R a) (atCenter R b) j =
      profile (1/R) (prime j / R) a b := by
  have hp : (0 : ℝ) < prime j := by exact_mod_cast (isPrime j).pos
  have hw : 1 / ((prime j / R) * (prime j / R + 1 / R)) = R^2 * mass j := by
    unfold mass
    rw [← add_div]
    field_simp
  have hv : (1 / (prime j / R) + 1 / (prime j / R + 1 / R)) / 2 =
      R * cellCenter j := by
    unfold cellCenter
    rw [← add_div, div_div_eq_mul_div, div_div_eq_mul_div]
    ring
  have hs (a : ℝ) : Real.pi * (1 + 1 / R * a) * (R^2 * mass j) =
      Real.pi * atCenter R a * mass j := by
    unfold atCenter
    field_simp
  have he : wave (atCenter R a - atCenter R b) (cellCenter j) =
      wave (a-b) (R * cellCenter j) := by
    unfold wave atCenter
    congr 3
    ring
  unfold profile
  dsimp only
  rw [cellTerm_sinc, hw, hv, hs, hs, he, Complex.ofReal_mul]
  ring

open Asymptotics Real

/-- The density of the mesh of prime indices. -/
def mesh (R : ℝ) := R / log R

private theorem mesh_top : Tendsto mesh atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have h : Tendsto (fun R : ℝ => b * (log R / R)) atTop (𝓝 (b * 0)) :=
    tendsto_const_nhds.mul isLittleO_log_id_atTop.tendsto_div_nhds_zero
  filter_upwards [eventually_gt_atTop (1:ℝ), h.eventually (gt_mem_nhds
    (by simp : b * 0 < 1))] with R hR hh
  have hR' : 0 < R := by linarith
  simp only [← mul_div_assoc, div_lt_iff₀ hR', one_mul] at hh
  exact (le_div_iff₀ (log_pos hR)).mpr hh.le

private theorem index_pnt :
    Tendsto (fun u : ℝ => (prime ⌊u⌋₊ : ℝ) / (u * log u)) atTop (𝓝 1) := by
  have hf := Asymptotics.isEquivalent_nat_floor (R := ℝ)
  have h := (RiemannResearch.NumberTheory.PrimeNumberTheorem.nth_prime_asymp.comp_tendsto
    tendsto_nat_floor_atTop).trans (hf.mul (hf.log tendsto_id))
  exact (isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact mul_ne_zero (by linarith : x ≠ 0) (log_pos hx).ne')).mp h

private theorem log_mesh {t : ℝ} (ht : 0 < t) :
    Tendsto (fun R => log (mesh R * t) / log R) atTop (𝓝 1) := by
  have h : Tendsto (fun R => log (log R) / log R) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_atTop
  have hc : Tendsto (fun R => log t / log R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have hu := (tendsto_const_nhds (x := (1:ℝ)) |>.sub h).add hc
  rw [sub_zero, add_zero] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with R hR
  have hR' : 0 < R := by linarith
  have hl := log_pos hR
  dsimp only [mesh]
  rw [log_mul (by positivity) ht.ne', log_div hR'.ne' hl.ne']
  field_simp

theorem moving_prime {t : ℝ} (ht : 0 < t) :
    Tendsto (fun R => (prime ⌊mesh R * t⌋₊ : ℝ) / R) atTop (𝓝 t) := by
  have h := ((index_pnt.comp (mesh_top.atTop_mul_const ht)).mul
    (log_mesh ht)).mul (tendsto_const_nhds (x := t))
  rw [one_mul, one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (mesh_top.atTop_mul_const ht).eventually (eventually_gt_atTop 1)] with R hR hRt
  have hR' : 0 < R := by linarith
  have hl := log_pos hR
  have hx := log_pos hRt
  dsimp only [Function.comp_apply, mesh] at *
  rw [show R / log R * t = R * t / log R by ring] at hx
  field_simp

private theorem prime_lower :
    ∀ᶠ R in atTop, ∀ t : ℝ, 1 ≤ t → R * t / 4 ≤ prime ⌊mesh R * t⌋₊ := by
  have he := index_pnt.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))
  obtain ⟨M, hM⟩ := eventually_atTop.1 he
  filter_upwards [mesh_top.eventually (eventually_ge_atTop M),
    mesh_top.eventually (eventually_gt_atTop 1), eventually_gt_atTop (1:ℝ),
    (log_mesh zero_lt_one).eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))]
    with R hm hm' hR hr t ht
  have hl := log_pos hR
  have hmp : 0 < mesh R := by linarith
  have hmt := le_mul_of_one_le_right hmp.le ht
  have hmt' : 1 < mesh R * t := hm'.trans_le hmt
  have hp := hM (mesh R*t) (hm.trans hmt)
  simp only [mul_one, lt_div_iff₀ hl] at hr
  have hg := hr.le.trans (log_le_log hmp hmt)
  have htp : 0 < t := by linarith
  have hlog := log_pos hmt'
  calc
    _ = 1 / 2 * (mesh R * t * (1 / 2 * log R)) := by
      unfold mesh
      field_simp
      norm_num
    _ ≤ 1 / 2 * (mesh R * t * log (mesh R * t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (by positivity)) (by norm_num)
    _ ≤ _ := ((lt_div_iff₀ (by positivity : 0 < mesh R * t * log (mesh R*t))).mp hp).le

def stepKernel (R a b t : ℝ) : ℂ :=
  ((R^2 : ℝ) : ℂ) * cellTerm (atCenter R a) (atCenter R b) ⌊mesh R * t⌋₊

private theorem step_meas (R a b : ℝ) : Measurable (stepKernel R a b) :=
  measurable_const.mul
    ((measurable_of_countable (cellTerm (atCenter R a) (atCenter R b))).comp
      ((show Measurable (fun t : ℝ => mesh R * t) from
        measurable_const.mul measurable_id).nat_floor))

private def major (t : ℝ) : ℝ := 64 / (t+1)^2

private theorem major_integrable : IntegrableOn major (Ioi 0) := by
  have h := integrableOn_add_rpow_Ioi_of_lt (a := -2) (c := 0) (m := 1)
    (by norm_num) (by norm_num)
  unfold major
  simpa [Real.rpow_neg_ofNat, zpow_neg, div_eq_mul_inv, IntegrableOn] using
    (h.const_mul (64 : ℝ))

private theorem step_bound {R a : ℝ} (hR : 1 < R) (ha : R ^ 2 / 2 ≤ atCenter R a)
    (hl : ∀ t : ℝ, 1 ≤ t → R * t / 4 ≤ prime ⌊mesh R * t⌋₊)
    (b : ℝ) {t : ℝ} (ht : 0 < t) : ‖stepKernel R a b t‖ ≤ major t := by
  have hr : 0 < R := by linarith
  let j := ⌊mesh R * t⌋₊
  rw [stepKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg R)]
  rcases le_total t 1 with h | h
  · have hx : 0 < atCenter R a := by linarith [sq_pos_of_pos hr]
    have hm := mass_pos j
    have hc : ‖cellTerm (atCenter R a) (atCenter R b) j‖ ≤ 1 / (π * atCenter R a) := by
      rw [cellTerm, norm_div, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hm, div_le_iff₀ hm]
      exact mul_le_mul (waveCell_decay hx j) (waveCell_norm _ _) (norm_nonneg _) (by positivity)
    refine (mul_le_mul_of_nonneg_left hc (sq_nonneg R)).trans (le_trans (b := 2) ?_ ?_)
    · rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le hx.le]
    · rw [major, le_div_iff₀ (by positivity)]
      nlinarith
  · have hp : 0 < (prime j : ℝ) := by exact_mod_cast (isPrime j).pos
    have hh : R * (t + 1) ≤ 8 * (prime j : ℝ) := by
      have h' : R*t/4 ≤ (prime j : ℝ) := hl t h
      nlinarith
    refine (mul_le_mul_of_nonneg_left (cellTerm_norm _ _ j) (sq_nonneg R)).trans ?_
    rw [mass, major, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_le_pow_left₀ (by positivity) hh 2]

private theorem integral_step {R : ℝ} (hR : 1 < R) (a b : ℝ)
    (hi : IntegrableOn (stepKernel R a b) (Ioi 0)) :
    (∫ t in Ioi 0, stepKernel R a b t) =
      ((R * log R : ℝ) : ℂ) * sourceKernel (atCenter R a) (atCenter R b) := by
  let N := mesh R
  have hr : 0 < R := by linarith
  have hl := log_pos hR
  have hn : 0 < N := div_pos hr hl
  let S (j : ℕ) := Ico ((j:ℝ)/N) ((j+1:ℝ)/N)
  have hmem (t : ℝ) (j : ℕ) (ht : t ∈ S j) : ⌊N*t⌋₊ = j := by
    apply Nat.floor_eq_on_Ico
    rw [mul_comm]
    exact ⟨(div_le_iff₀ hn).mp ht.1, (lt_div_iff₀ hn).mp ht.2⟩
  have hu : (⋃ j, S j) = Ici 0 := by
    ext t
    rw [mem_iUnion]
    constructor
    · rintro ⟨j,hj⟩
      exact (div_nonneg (Nat.cast_nonneg j) hn.le).trans hj.1
    · intro ht
      have ht' : 0 ≤ N * t := mul_nonneg hn.le ht
      refine ⟨⌊N*t⌋₊, (div_le_iff₀ hn).mpr ?_, (lt_div_iff₀ hn).mpr ?_⟩
      · rw [mul_comm t]
        exact Nat.floor_le ht'
      · rw [mul_comm t]
        exact Nat.lt_floor_add_one _
  have hd : Pairwise (fun j k => Disjoint (S j) (S k)) := by
    intro i j hij
    exact disjoint_left.mpr fun t hi' hj => hij ((hmem t i hi').symm.trans (hmem t j hj))
  have hi' : IntegrableOn (stepKernel R a b) (⋃ j, S j) := by
    rw [hu, integrableOn_Ici_iff_integrableOn_Ioi]
    exact hi
  rw [← integral_Ici_eq_integral_Ioi, ← hu, integral_iUnion (fun _ => measurableSet_Ico) hd hi',
    sourceKernel, ← tsum_mul_left]
  apply tsum_congr
  intro j
  have he : ∫ t in S j, stepKernel R a b t =
      ∫ _ in S j, ((R^2 : ℝ) : ℂ) * cellTerm (atCenter R a) (atCenter R b) j := by
    apply setIntegral_congr_fun measurableSet_Ico
    intro t ht
    unfold stepKernel
    rw [show ⌊mesh R * t⌋₊ = j from hmem t j ht]
  have hv : volume.real (S j) = 1/N := by
    unfold S
    rw [Measure.real, Real.volume_Ico,
      show ((j:ℝ)+1)/N - j/N = 1/N by ring, ENNReal.toReal_ofReal (by positivity)]
  rw [he, setIntegral_const, hv, Complex.real_smul]
  change _ = ((R * log R : ℝ) : ℂ) * cellTerm (atCenter R a) (atCenter R b) j
  rw [← mul_assoc, ← Complex.ofReal_mul, show 1/N * R^2 = R * log R by
    unfold N mesh
    field_simp]

def density (v : ℝ) : ℝ := sinc (π * v^2) ^ 2

def movingLimit (h : ℝ) : ℂ := ∫ v in Ioi 0, (density v : ℂ) * wave h v

theorem limit_profile (a b : ℝ) :
    (∫ t in Ioi 0, profile 0 t a b) = movingLimit (a-b) := by
  unfold movingLimit
  rw [← integral_comp_rpow_Ioi (p := -1)
    (fun v => (density v : ℂ) * wave (a-b) v) (by norm_num)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have hw : 1 / (t * t) = (t⁻¹)^2 := by simp [pow_two]
  have hv : (1 / t + 1 / t) / 2 = t⁻¹ := by ring
  simp only [profile, density, add_zero, zero_mul, mul_one, hw, hv, abs_neg, abs_one,
    show (-1 : ℝ) - 1 = -2 by norm_num, Real.rpow_neg_one, Real.rpow_neg_ofNat,
    zpow_neg, zpow_ofNat, Complex.real_smul]
  push_cast
  ring

private theorem step_tendsto {ι : Type*} {l : Filter ι} {R a b : ι → ℝ} {u v t : ℝ}
    (hr : Tendsto R l atTop) (ha : Tendsto a l (𝓝 u)) (hb : Tendsto b l (𝓝 v))
    (ht : 0 < t) :
    Tendsto (fun i => stepKernel (R i) (a i) (b i) t) l (𝓝 (profile 0 t u v)) := by
  have hd : Tendsto (fun i => 1 / R i) l (𝓝 0) := tendsto_const_nhds.div_atTop hr
  have hc : ContinuousAt (fun x : ℝ × ℝ × ℝ × ℝ =>
      profile x.1 x.2.1 x.2.2.1 x.2.2.2) (0,t,u,v) := by
    unfold profile wave
    fun_prop (disch := simp [ht.ne'])
  have hp := (moving_prime ht).comp hr
  refine (hc.tendsto.comp (hd.prodMk_nhds (hp.prodMk_nhds (ha.prodMk_nhds hb)))).congr' ?_
  filter_upwards [hr.eventually (eventually_gt_atTop 0)] with i hi
  exact (scaled_cell hi (a i) (b i) ⌊mesh (R i) * t⌋₊).symm

/-- Joint convergence with freely varying bounded-window coordinates
converging to any prescribed pair. The arithmetic input is the PNT. -/
theorem moving_kernel {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {R a b : ι → ℝ} {u v : ℝ} (hr : Tendsto R l atTop)
    (ha : Tendsto a l (𝓝 u)) (hb : Tendsto b l (𝓝 v)) :
    Tendsto (fun i => ((R i * log (R i) : ℝ) : ℂ) *
      sourceKernel (atCenter (R i) (a i)) (atCenter (R i) (b i))) l
      (𝓝 (movingLimit (u-v))) := by
  have hB : ∀ᶠ i in l, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      ‖stepKernel (R i) (a i) (b i) t‖ ≤ major t := by
    filter_upwards [hr.eventually prime_lower, hr.eventually (eventually_gt_atTop 1),
      hr.eventually (eventually_gt_atTop (2*(1-u))),
      ha.eventually (lt_mem_nhds (by linarith : u-1 < u))] with i hp hi hr' hi'
    have hx : R i ^ 2 / 2 ≤ atCenter (R i) (a i) := by
      unfold atCenter
      nlinarith [mul_pos (by linarith : 0 < R i)
        (by linarith : 0 < R i / 2 + a i)]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact step_bound hi hx hp (b i) ht
  rw [← limit_profile u v]
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := fun i => stepKernel (R i) (a i) (b i)) (f := fun t => profile 0 t u v) major
    (Eventually.of_forall fun i => (step_meas _ _ _).aestronglyMeasurable)
    hB major_integrable (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact step_tendsto hr ha hb ht)
  refine h.congr' ?_
  filter_upwards [hB, hr.eventually (eventually_gt_atTop 1)] with i hi hR
  exact integral_step hR _ _ (Integrable.mono' major_integrable
    (step_meas _ _ _).aestronglyMeasurable hi)

/-- Passing from joint convergence to compact-uniform convergence requires
no independent regularity assumption on the limiting function. -/
private theorem local_of_joint {E : Type} [MetricSpace E]
    (G : ℝ → ℝ × ℝ → E) (g : ℝ × ℝ → E)
    (h : ∀ x, Tendsto (fun y : ℝ × (ℝ × ℝ) => G y.1 y.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (g x))) :
    TendstoLocallyUniformly G g atTop := by
  intro U hU x
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.mp hU
  obtain ⟨P,hP,Q,hQ,hPQ⟩ := eventually_prod_iff.mp
    ((h x).eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε/3)))
  refine ⟨{z | Q z}, hQ, ?_⟩
  filter_upwards [hP] with R hR y hy
  have hy' : Tendsto (fun r => G r y) atTop (𝓝 (g y)) :=
    (h y).comp (tendsto_id.prodMk tendsto_const_nhds)
  have hgy : dist (g y) (g x) ≤ ε/3 := by
    apply le_of_tendsto (hy'.dist (tendsto_const_nhds (x := g x)))
    filter_upwards [hP] with r hr
    exact (Metric.mem_ball.mp (hPQ hr hy)).le
  have hRy : dist (G R y) (g x) < ε/3 := hPQ hR hy
  apply hεU
  linarith [dist_triangle_right (g y) (G R y) (g x)]

/-- On every compact set of coordinate pairs the error tends uniformly to zero. -/
theorem moving_kernel_uniform :
    TendstoLocallyUniformly
      (fun R (x : ℝ × ℝ) => ((R * log R : ℝ) : ℂ) *
        sourceKernel (atCenter R x.1) (atCenter R x.2))
      (fun x => movingLimit (x.1-x.2)) atTop := by
  apply local_of_joint
  intro x
  exact moving_kernel tendsto_fst (tendsto_snd.fst_nhds) (tendsto_snd.snd_nhds)

private theorem density_int : IntegrableOn density (Ioi 0) := by
  have hc : Continuous density := by unfold density; fun_prop
  refine Integrable.mono' major_integrable hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  rw [Real.norm_eq_abs, density, abs_pow, major]
  rcases le_total t 1 with h | h
  · refine (pow_le_pow_left₀ (abs_nonneg _) (abs_sinc_le_one _) 2).trans ?_
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  · have hs : |sinc (π*t^2)| ≤ 1/t := by
      rw [sinc_of_ne_zero (by positivity), abs_div, abs_of_pos (by positivity : 0 < π*t^2)]
      refine (div_le_div_of_nonneg_right (abs_sin_le_one _) (by positivity)).trans ?_
      exact one_div_le_one_div_of_le ht
        (by nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg t)])
    refine (pow_le_pow_left₀ (abs_nonneg _) hs 2).trans ?_
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

theorem moving_mass_pos : 0 < (movingLimit 0).re := by
  have h : movingLimit 0 = ((∫ v in Ioi 0, density v : ℝ) : ℂ) := by
    simp [movingLimit, wave, integral_complex_ofReal]
  rw [h, Complex.ofReal_re]
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun t => show 0 ≤ density t from sq_nonneg _) density_int).mpr
  have hc : Continuous density := by unfold density; fun_prop
  have h0 : 0 < density 0 := by simp [density]
  have he := (hc.continuousAt (x := 0)).eventually (lt_mem_nhds h0)
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp he
  apply lt_of_lt_of_le (show 0 < volume (Ioo (0:ℝ) δ) by
    rw [Real.volume_Ioo]; simp [hδ]) (measure_mono ?_)
  intro t ht
  have ht' : t ∈ Metric.ball (0:ℝ) δ := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht.1] using ht.2
  exact ⟨show density t ≠ 0 from (show 0 < density t from h ht').ne', ht.1⟩

def gramDet (x y : ℝ) : ℝ :=
  1 - ‖sourceKernel x y‖^2 / (intensity x * intensity y)

def limitDet (h : ℝ) : ℝ := 1 - ‖movingLimit h‖^2 / (movingLimit 0).re^2

theorem moving_det_uniform :
    TendstoLocallyUniformly
      (fun R (x : ℝ × ℝ) => gramDet (atCenter R x.1) (atCenter R x.2))
      (fun x => limitDet (x.1-x.2)) atTop := by
  apply local_of_joint
  intro x
  let l := (atTop : Filter ℝ) ×ˢ 𝓝 x
  have hr : Tendsto (fun y : ℝ × (ℝ × ℝ) => y.1) l atTop := tendsto_fst
  have ha : Tendsto (fun y : ℝ × (ℝ × ℝ) => y.2.1) l (𝓝 x.1) := tendsto_snd.fst_nhds
  have hb : Tendsto (fun y : ℝ × (ℝ × ℝ) => y.2.2) l (𝓝 x.2) := tendsto_snd.snd_nhds
  have hx := (Complex.continuous_re.tendsto _).comp (moving_kernel hr ha ha)
  have hy := (Complex.continuous_re.tendsto _).comp (moving_kernel hr hb hb)
  simp only [Function.comp_def, sub_self, source_diagonal, ← Complex.ofReal_mul,
    Complex.ofReal_re] at hx hy
  have hh := moving_mass_pos
  have hz := (tendsto_const_nhds (x := (1:ℝ))).sub
    (((moving_kernel hr ha hb).norm.pow 2).div (hx.mul hy) (by positivity))
  rw [← pow_two (movingLimit 0).re] at hz
  refine hz.congr' ?_
  filter_upwards [hr.eventually (eventually_gt_atTop 1)] with y h
  have hc : 0 < y.1 * log y.1 := mul_pos (by linarith) (log_pos h)
  simp only [Pi.div_apply, gramDet]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, mul_pow,
    mul_mul_mul_comm (y.1 * log y.1) _ (y.1 * log y.1), ← pow_two (y.1 * log y.1),
    mul_div_mul_left _ _ (sq_pos_of_pos hc).ne']

end RiemannResearch.RH.Pareto.PrimeCell
