import RiemannResearch.Analysis.PrimeBoundaryMaskPhase
import RiemannResearch.Analysis.ActualZeroTailReflection

/-!
# Uniform comparison with the quadratic horizontal displacement

At a fixed positive frequency the real polynomial put on each zero
admits explicit lower and upper quadratic constants throughout the
critical strip. They give an absolute height-independent charge for
one exceptional zero in the arithmetic horizontal average.
-/

noncomputable section
open Real Zeta23
open scoped BigOperators
open RiemannResearch.Analysis.ActualZeroOrdinate

namespace RiemannResearch.Analysis.PrimeBoundaryMask

def lowerSlope (u : ℝ) : ℝ := u * exp (-u / 2) *
  (exp (-u / 2) - leftRadius u) * (rightRadius u - exp (u / 2))

def upperSlope (u : ℝ) : ℝ := u * exp (u / 2) *
  (exp (u / 2) - leftRadius u) * (rightRadius u - exp (-u / 2))

private theorem exp_chord_bounds {L U q : ℝ} (hL : L ≤ q) (hU : q ≤ U) (hL0 : L ≤ 0) (hU0 : 0 ≤ U) :
    exp L * |q| ≤ |exp q - 1| ∧ |exp q - 1| ≤ exp U * |q| := by
  have hq := Real.add_one_le_exp q
  have hn := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-q)) (Real.exp_pos q).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hn
  have hL' := Real.exp_le_exp.mpr hL
  have hU' := Real.exp_le_exp.mpr hU
  have hle : exp L ≤ 1 := by simpa using Real.exp_le_exp.mpr hL0
  have hge : 1 ≤ exp U := by simpa using Real.exp_le_exp.mpr hU0
  by_cases hp : 0 ≤ q
  · have hp' : 1 ≤ exp q := by simpa using Real.exp_le_exp.mpr hp
    rw [abs_of_nonneg hp, abs_of_nonneg (sub_nonneg.mpr hp')]
    constructor
    · linarith [mul_le_mul_of_nonneg_right hle hp]
    · linarith [mul_le_mul_of_nonneg_right hU' hp]
  · have hm := (not_le.mp hp).le
    have hm' : exp q ≤ 1 := by simpa using Real.exp_le_exp.mpr hm
    rw [abs_of_nonpos hm, abs_of_nonpos (sub_nonpos.mpr hm')]
    constructor
    · linarith [mul_le_mul_of_nonneg_right hL' (neg_nonneg.mpr hm)]
    · linarith [mul_le_mul_of_nonneg_right hge (neg_nonneg.mpr hm)]

private theorem real_radius_bounds {u d : ℝ} (hu : 0 ≤ u) (hd : |d| ≤ 1 / 2) :
    leftRadius u ≤ exp (-u / 2) ∧ exp (-u / 2) ≤ exp (u * d) ∧
      exp (u * d) ≤ exp (u / 2) ∧ exp (u / 2) ≤ rightRadius u := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hd
  unfold leftRadius rightRadius
  simp only [Real.exp_le_exp]
  exact ⟨by linarith, by nlinarith [mul_le_mul_of_nonneg_left hlo hu],
    by nlinarith [mul_le_mul_of_nonneg_left hhi hu], by linarith⟩

theorem lowerSlope_pos {u : ℝ} (hu : 0 < u) : 0 < lowerSlope u := by
  have hl : leftRadius u < exp (-u / 2) := by rw [leftRadius, Real.exp_lt_exp]; linarith
  have hr : exp (u / 2) < rightRadius u := by rw [rightRadius, Real.exp_lt_exp]; linarith
  exact mul_pos (mul_pos (mul_pos hu (Real.exp_pos _)) (sub_pos.mpr hl)) (sub_pos.mpr hr)

/-- Explicit two-sided bound on the polynomial at every point in the critical strip. -/
theorem mark_quadratic_bounds {u d : ℝ} (hu : 0 ≤ u) (hd : |d| ≤ 1 / 2) :
    lowerSlope u ^ 2 * d ^ 2 ≤ mark u d ∧ mark u d ≤ upperSlope u ^ 2 * d ^ 2 := by
  let x := exp (u * d)
  let a := leftRadius u
  let b := rightRadius u
  let l := exp (-u / 2)
  let r := exp (u / 2)
  obtain ⟨hal, hlx, hxr, hrb⟩ := real_radius_bounds hu hd
  have hx : a ≤ x := hal.trans hlx
  have hxb : x ≤ b := hxr.trans hrb
  obtain ⟨hlo, hhi⟩ := abs_le.mp hd
  have ⟨hE₁, hE₂⟩ := exp_chord_bounds
    (show -u / 2 ≤ u * d by nlinarith [mul_le_mul_of_nonneg_left hlo hu])
    (show u * d ≤ u / 2 by nlinarith [mul_le_mul_of_nonneg_left hhi hu]) (by linarith) (by linarith)
  rw [abs_mul, abs_of_nonneg hu] at hE₁ hE₂
  have he : mark u d = (|x - 1| * (x - a) * (b - x)) ^ 2 := by
    unfold mark mask
    dsimp only [a, b, x]
    simp only [mul_pow, sq_abs] <;> ring
  have hLo : lowerSlope u * |d| ≤ |x - 1| * (x - a) * (b - x) := by
    calc
      _ = (l * (u * |d|)) * (l - a) * (b - r) := by dsimp [lowerSlope, l, r, a, b]; ring
      _ ≤ _ := by
        exact mul_le_mul (mul_le_mul hE₁ (sub_le_sub_right hlx a)
          (sub_nonneg.mpr hal) (abs_nonneg _)) (sub_le_sub_left hxr b)
          (sub_nonneg.mpr hrb) (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hx))
  have hUp : |x - 1| * (x - a) * (b - x) ≤ upperSlope u * |d| := by
    calc
      _ ≤ (r * (u * |d|)) * (r - a) * (b - l) := by
        exact mul_le_mul (mul_le_mul hE₂ (sub_le_sub_right hxr a)
          (sub_nonneg.mpr hx) (mul_nonneg (Real.exp_pos _).le (mul_nonneg hu (abs_nonneg _))))
          (sub_le_sub_left hlx b) (sub_nonneg.mpr hxb)
          (mul_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg hu (abs_nonneg _)))
            (sub_nonneg.mpr (hx.trans hxr)))
      _ = _ := by dsimp [upperSlope, l, r, a, b]; ring
  have hL₀ : 0 ≤ lowerSlope u * |d| := mul_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg hu (Real.exp_pos _).le) (sub_nonneg.mpr hal))
      (sub_nonneg.mpr hrb)) (abs_nonneg _)
  have hP₀ := mul_nonneg (mul_nonneg (abs_nonneg (x - 1)) (sub_nonneg.mpr hx)) (sub_nonneg.mpr hxb)
  rw [he]
  exact ⟨by simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ hL₀ hLo 2,
    by simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ hP₀ hUp 2⟩

/-- A prime-uniform upper bound keeps the full displacement tilt. Its exponential
prefactor is cubic in the prime, independently of the height. -/
theorem mark_tilted_quadratic_upper {u d : ℝ} (hu : 0 ≤ u) (hd : |d| ≤ 1/2) :
    mark u d ≤ Real.exp (3*u) * u^2 * |d|^2 * Real.exp (4*u*|d|) := by
  let x := Real.exp (u*d)
  let r := Real.exp (u*|d|)
  let a := leftRadius u
  let b := rightRadius u
  obtain ⟨hal,hlx,hxr,hrb⟩ := real_radius_bounds hu hd
  have ha : a ≤ x := hal.trans hlx
  have hb : x ≤ b := hxr.trans hrb
  have hxr : x ≤ r := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self _) hu)
  have hx : |x-1| ≤ r * (u*|d|) := by
    have hh := (exp_chord_bounds (neg_abs_le (u*d)) (le_abs_self (u*d))
      (neg_nonpos.mpr (abs_nonneg _)) (abs_nonneg _)).2
    simpa only [abs_mul,abs_of_nonneg hu] using hh
  have hpos : 0 ≤ |x - 1| * (x-a)*(b-x) :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr ha)) (sub_nonneg.mpr hb)
  have hprod : |x - 1| * (x-a)*(b-x) ≤ (r*(u*|d|))*r*b := by
    have hx0 : 0 ≤ x := (Real.exp_pos _).le
    have ha0 : 0 ≤ a := (Real.exp_pos _).le
    have hr : 0 ≤ r := (Real.exp_pos _).le
    exact mul_le_mul (mul_le_mul hx (by linarith) (sub_nonneg.mpr ha)
      (mul_nonneg hr (mul_nonneg hu (abs_nonneg _)))) (by linarith)
      (sub_nonneg.mpr hb) (mul_nonneg (mul_nonneg hr (mul_nonneg hu (abs_nonneg _))) hr)
  have hb' : b^2 = Real.exp (3*u) := by
    dsimp [b,rightRadius]
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num <;> ring
  have hr' : r^4 = Real.exp (4*u*|d|) := by
    dsimp [r]
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num <;> ring
  calc
    mark u d = (|x - 1| * (x-a)*(b-x))^2 := by
      change ((x-1)*(x-a)*(x-b))^2 = _
      simp only [mul_pow,sq_abs]
      ring
    _ ≤ ((r*(u*|d|))*r*b)^2 := pow_le_pow_left₀ hpos hprod 2
    _ = b^2*u^2*|d|^2*r^4 := by ring
    _ = _ := by rw [hb',hr']

theorem cutoffMass_quadratic_bounds (T : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    lowerSlope u ^ 2 * horizontalEnergy T ≤ cutoffMass T u ∧
      cutoffMass T u ≤ upperSlope u ^ 2 * horizontalEnergy T := by
  have hb (ρ : ℂ) (hρ : ρ ∈ cutoff T) := mark_quadratic_bounds hu (displacement_lt_half hρ).le
  have h₁ := realSum_mono T _ _ (fun ρ hρ => (hb ρ hρ).1)
  have h₂ := realSum_mono T _ _ (fun ρ hρ => (hb ρ hρ).2)
  unfold horizontalEnergy cutoffMass realSum at *
  constructor
  · simpa only [Finset.mul_sum, mul_left_comm (zeroMult _ : ℝ)] using h₁
  · simpa only [Finset.mul_sum, mul_left_comm (zeroMult _ : ℝ)] using h₂

/-- The Laurent form of the cubic square is even once its middle harmonic is removed. -/
theorem mark_hyperbolic (u d : ℝ) :
    mark u d = 8 * Real.exp (3*u*d) * (Real.cosh (u*d)-1) *
      (Real.cosh (3*u/2)-Real.cosh (u*d)) ^ 2 := by
  let x := Real.exp (u*d)
  let b := rightRadius u
  have hx : x ≠ 0 := (Real.exp_pos _).ne'
  have hb : b ≠ 0 := (Real.exp_pos _).ne'
  have ha : leftRadius u = b⁻¹ := by
    dsimp [leftRadius,b,rightRadius]
    rw [show -3*u/2 = -(3*u/2) by ring, Real.exp_neg]
  have he : Real.exp (3*u*d) = x^3 := by
    rw [show 3*u*d = (3:ℕ)*(u*d) by push_cast; ring, Real.exp_nat_mul]
  have hc : Real.cosh (u*d) = (x+x⁻¹)/2 := by rw [Real.cosh_eq, Real.exp_neg]
  have hc' : Real.cosh (3*u/2) = (b+b⁻¹)/2 := by
    simp only [Real.cosh_eq, Real.exp_neg, b, rightRadius]
  rw [mark, mask, ha, he, hc, hc']
  change ((x-1)*(x-b⁻¹)*(x-b))^2 = _
  field_simp [hx,hb] <;> ring

def pairedMark (u d : ℝ) : ℝ :=
  8 * Real.cosh (3*u*d) * (Real.cosh (u*d)-1) * (Real.cosh (3*u/2)-Real.cosh (u*d))^2

theorem mark_pair_average (u d : ℝ) : (mark u d + mark u (-d))/2 = pairedMark u d := by
  rw [mark_hyperbolic, mark_hyperbolic]
  unfold pairedMark
  rw [show 3*u*(-d) = -(3*u*d) by ring, show u*(-d) = -(u*d) by ring, Real.cosh_neg,
      Real.cosh_eq (3*u*d)]
  ring

theorem cutoffMass_eq_paired (T u : ℝ) :
    cutoffMass T u = realSum T (fun ρ => pairedMark u (ρ.re-1/2)) := by
  let f (ρ : ℂ) := mark u (ρ.re-1/2)
  let g (ρ : ℂ) := mark u (-(ρ.re-1/2))
  have he (ρ : ℂ) : f (reflect ρ) = g ρ := by
    dsimp [f,g]
    rw [reflect_re]
    congr 1
    ring
  have hs := realSum_reflect T f
  simp_rw [he] at hs
  have hfun : (fun ρ : ℂ => pairedMark u (ρ.re-1/2)) = fun ρ => (f ρ + g ρ) * (1/2) := by
    funext ρ
    rw [← mark_pair_average]
    dsimp [f,g]
    ring
  rw [hfun, realSum_mul_const, realSum_add, hs]
  change realSum T f = (realSum T f + realSum T f) * (1/2)
  ring

/-- Reflection improves the persistent quadratic coefficient over the pointwise strip bound. -/
theorem reflected_cutoffMass_lower (T : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    (4*u^2*(Real.cosh (3*u/2)-Real.cosh (u/2))^2) * horizontalEnergy T ≤ cutoffMass T u := by
  let D := 4*u^2*(Real.cosh (3*u/2)-Real.cosh (u/2))^2
  have hx (ρ : ℂ) (hρ : ρ ∈ cutoff T) :
      (ρ.re-1/2)^2*D ≤ pairedMark u (ρ.re-1/2) := by
    let d := ρ.re-1/2
    have hd : |d| ≤ 1/2 := (displacement_lt_half hρ).le
    have hcu : Real.cosh (u*d) ≤ Real.cosh (u/2) := by
      apply Real.cosh_le_cosh.mpr
      rw [abs_mul, abs_of_nonneg hu, abs_of_nonneg (by positivity : 0 ≤ u/2)]
      nlinarith [mul_le_mul_of_nonneg_left hd hu]
    have hcg : Real.cosh (u/2) ≤ Real.cosh (3*u/2) := by
      apply Real.cosh_le_cosh.mpr
      rw [abs_of_nonneg (by positivity : 0 ≤ u/2), abs_of_nonneg (by positivity : 0 ≤ 3*u/2)]
      linarith
    have hgap := pow_le_pow_left₀ (sub_nonneg.mpr hcg) (sub_le_sub_left hcu (Real.cosh (3*u/2))) 2
    have hcos := Real.sq_div_two_le_cosh_sub_one (u*d)
    have hh := mul_le_mul (mul_le_mul (Real.one_le_cosh (3*u*d)) hcos
      (div_nonneg (sq_nonneg _) (by norm_num)) (Real.cosh_pos _).le)
      hgap (sq_nonneg _) (mul_nonneg (Real.cosh_pos _).le (sub_nonneg.mpr (Real.one_le_cosh _)))
    have hh' := mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 8)
    dsimp [D,pairedMark,d] at *
    nlinarith only [hh']
  have h := realSum_mono T _ _ hx
  rw [realSum_mul_const] at h
  rw [cutoffMass_eq_paired]
  simpa only [horizontalEnergy, D, mul_comm (realSum T _)] using h

/-- The hyperbolic spectral gap in the reflected bound has a simple prime-power factorization. -/
theorem cosh_gap_factor (u : ℝ) :
    2*(Real.cosh (3*u/2)-Real.cosh (u/2)) =
      (Real.exp u-1)^2*(Real.exp u+1)/Real.exp (3*u/2) := by
  let t := Real.exp (u/2)
  have ht : t ≠ 0 := (Real.exp_pos _).ne'
  have he : Real.exp u = t^2 := by
    calc
      _ = Real.exp ((2:ℕ)*(u/2)) := by congr 1; push_cast; ring
      _ = _ := Real.exp_nat_mul _ _
  have hb : Real.exp (3*u/2) = t^3 := by
    calc
      _ = Real.exp ((3:ℕ)*(u/2)) := by congr 1; push_cast; ring
      _ = _ := Real.exp_nat_mul _ _
  rw [Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg, he, hb]
  change 2*((t^3+(t^3)⁻¹)/2-(t+t⁻¹)/2) = (t^2-1)^2*(t^2+1)/t^3
  field_simp [ht] <;> ring

/-- The reflected prime coefficient is larger than the uniform pointwise coefficient
by the factor (p+1)². -/
theorem reflected_prime_cutoffMass_lower (T : ℝ) {p : ℕ} (hp : p.Prime) :
    ((Real.log p)^2*((p:ℝ)-1)^4*((p:ℝ)+1)^2/(p:ℝ)^3)*horizontalEnergy T ≤
      cutoffMass T (Real.log p) := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hu := Real.log_pos (show 1 < (p:ℝ) by exact_mod_cast hp.one_lt)
  have hG := cosh_gap_factor (Real.log p)
  rw [Real.exp_log hp0] at hG
  have hm := (eq_div_iff (Real.exp_pos (3*Real.log p/2)).ne').mp hG
  have hB : Real.exp (3*Real.log p/2)^2 = (p:ℝ)^3 := by
    rw [← Real.exp_nat_mul, show ((2:ℕ):ℝ)*(3*Real.log p/2) = ((3:ℕ):ℝ)*Real.log p by
      push_cast; ring, Real.exp_nat_mul, Real.exp_log hp0]
  have hsq := congrArg (fun z : ℝ => (Real.log p)^2*z^2) hm
  simp only [mul_pow, hB] at hsq
  have hr := reflected_cutoffMass_lower T hu.le
  have he : 4*(Real.log p)^2*(Real.cosh (3*Real.log p/2)-Real.cosh (Real.log p/2))^2 =
      (Real.log p)^2*((p:ℝ)-1)^4*((p:ℝ)+1)^2/(p:ℝ)^3 := by
    apply (eq_div_iff (pow_ne_zero 3 hp0.ne')).mpr
    nlinarith only [hsq]
  rwa [he] at hr

#print axioms reflected_prime_cutoffMass_lower

end RiemannResearch.Analysis.PrimeBoundaryMask
