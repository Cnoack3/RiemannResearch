import RiemannResearch.Analysis.FourEdgeTaylorBounds
import RiemannResearch.Analysis.HurwitzEulerMaclaurin

/-! The normalized Bernoulli polynomials of degrees two through seven,
the Euler–Maclaurin value with its actual periodic integral, and the numerical
bound for that value on the four-edge Taylor disks. -/

noncomputable section

open Complex MeasureTheory Set
open RiemannResearch.Analysis.FiniteDirichletTaylor
open RiemannResearch.Analysis.FourEdgeTaylorBounds

namespace RiemannResearch.Analysis.FourEdgeEulerMaclaurin

/-- Normalized Bernoulli polynomials B_k / k! for the orders used below. -/
def beta : ℕ → ℝ → ℝ
  | 2, t => t^2/2 - t/2 + 1/12
  | 3, t => t^3/6 - t^2/4 + t/12
  | 4, t => t^4/24 - t^3/12 + t^2/24 - 1/720
  | 5, t => t^5/120 - t^4/48 + t^3/72 - t/720
  | 6, t => t^6/720 - t^5/240 + t^4/288 - t^2/1440 + 1/30240
  | 7, t => t^7/5040 - t^6/1440 + t^5/1440 - t^3/4320 + t/30240
  | _, _ => 0

def integrand (k : ℕ) (s : ℂ) (x : ℝ) : ℂ :=
  (beta k (Int.fract x) : ℂ) * (x : ℂ) ^ (-s-(k:ℂ))

def integral (k : ℕ) (s : ℂ) : ℂ :=
  ∫ x : ℝ in Ioi 1, integrand k s x

def rising (s : ℂ) : ℕ → ℂ
  | 0 => 1
  | n+1 => rising s n * (s + (n:ℂ))

def value (s : ℂ) : ℂ :=
  1/(s-1) + 1/2 + rising s 1/12 - rising s 3/720 +
    rising s 5/30240 - rising s 7 * integral 7 s

/-- The unnormalized degree-seven Bernoulli polynomial has norm at most ten
on one period, including both endpoints. -/
theorem abs_raw_beta_seven_le {t : ℝ} (ht : t ∈ Icc 0 1) : |5040*beta 7 t| ≤ 10 := by
  have hp (n : ℕ) : 0 ≤ t^n ∧ t^n ≤ 1 :=
    ⟨pow_nonneg ht.1 n, pow_le_one₀ (n := n) ht.1 ht.2⟩
  have hβ : beta 7 t=t^7/5040-t^6/1440+t^5/1440-t^3/4320+t/30240 := rfl
  rw [hβ,abs_le]
  constructor <;> linarith only [(hp 7).1,(hp 7).2,(hp 6).1,(hp 6).2,(hp 5).1,(hp 5).2,
    (hp 3).1,(hp 3).2,ht.1,ht.2]

theorem abs_beta_seven_le {t : ℝ} (ht : t ∈ Icc 0 1) : |beta 7 t| ≤ 1 := by
  have hp (n : ℕ) : 0 ≤ t^n ∧ t^n ≤ 1 :=
    ⟨pow_nonneg ht.1 n, pow_le_one₀ (n := n) ht.1 ht.2⟩
  have hβ : beta 7 t=t^7/5040-t^6/1440+t^5/1440-t^3/4320+t/30240 := rfl
  rw [hβ,abs_le]
  constructor <;> linarith only [(hp 7).1,(hp 7).2,(hp 6).1,(hp 6).2,(hp 5).1,(hp 5).2,
    (hp 3).1,(hp 3).2,ht.1,ht.2]

theorem norm_integral_seven_le {s : ℂ} (h : -4 ≤ s.re) : ‖integral 7 s‖ ≤ 1/2 := by
  have hi := integrableOn_Ioi_rpow_of_lt (a := (-3:ℝ)) (by norm_num) (by norm_num : 0 < (1:ℝ))
  have he : ∀ᵐ x : ℝ ∂volume.restrict (Ioi 1), ‖integrand 7 s x‖ ≤ x^(-3:ℝ) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    have hx1 : 1 < x := hx
    have hx0 : 0 < x := by linarith
    rw [integrand, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    have hr : (-s-(↑(7:ℕ):ℂ)).re = -s.re-7 := by norm_num
    rw [hr]
    calc
      _ ≤ 1 * x^(-s.re-7) := mul_le_mul_of_nonneg_right
        (abs_beta_seven_le ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩) (Real.rpow_nonneg hx0.le _)
      _ ≤ x^(-3:ℝ) := by
        rw [one_mul]
        exact Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
  refine (norm_integral_le_of_norm_le hi he).trans_eq ?_
  rw [integral_Ioi_rpow_of_lt (by norm_num : (-3:ℝ)< -1) (by norm_num : 0<(1:ℝ))]
  norm_num

theorem norm_rising_le {s : ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hj : ∀ j : ℕ, j < 7 → ‖s+(j:ℂ)‖ ≤ D) (n : ℕ) (hn : n ≤ 7) :
    ‖rising s n‖ ≤ D^n := by
  induction n with
  | zero => simp [rising]
  | succ n ih =>
    rw [rising, norm_mul, pow_succ]
    exact mul_le_mul (ih (by omega)) (hj n (by omega)) (norm_nonneg _) (pow_nonneg hD n)

theorem disk_real_lower {s w : ℂ} (hw : w ∈ Metric.closedBall (FiniteDirichletTaylor.center s) 6) :
    -4 ≤ w.re := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  have hh := (abs_le.mp (Complex.abs_re_le_norm (w-FiniteDirichletTaylor.center s))).1
  change -‖w-FiniteDirichletTaylor.center s‖ ≤ w.re-2 at hh
  linarith

/-- The geometric pole separation on the radius-six disk. -/
theorem disk_pole_sqrt_separation {s w : ℂ} (him : 1 ≤ s.im)
    (hw : w ∈ Metric.closedBall (FiniteDirichletTaylor.center s) 6) : Real.sqrt 37 - 6 ≤ ‖w-1‖ := by
  have hsq : ‖FiniteDirichletTaylor.center s-1‖^2 = 1+(s.im+5)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, FiniteDirichletTaylor.center]
    ring
  have hc : Real.sqrt 37 ≤ dist (FiniteDirichletTaylor.center s) 1 := by
    rw [dist_eq_norm, Real.sqrt_le_iff]
    exact ⟨norm_nonneg _, by nlinarith [sq_nonneg (s.im-1)]⟩
  have ht := dist_triangle (FiniteDirichletTaylor.center s) w 1
  rw [dist_comm (FiniteDirichletTaylor.center s) w, dist_eq_norm w 1] at ht
  rw [Metric.mem_closedBall] at hw
  linarith

theorem disk_pole_separation {s w : ℂ} (him : 1 ≤ s.im) (hw : w ∈ Metric.closedBall (FiniteDirichletTaylor.center s) 6) :
    1/13 ≤ ‖w-1‖ := by
  have h₀ : (6+1/13:ℝ) ≤ Real.sqrt 37 := Real.le_sqrt_of_sq_le (by norm_num)
  linarith [disk_pole_sqrt_separation him hw]

/-- The elementary Euler–Maclaurin bound on the whole closed disk, including
the point where its real coordinate is -4. -/
theorem norm_value_le {s w : ℂ} {H : ℝ} (him : 1 ≤ s.im) (hH : s.im ≤ H)
    (hw : w ∈ Metric.closedBall (FiniteDirichletTaylor.center s) 6) : ‖value w‖ ≤ majorant H := by
  let D := H+20
  have hD : 1 ≤ D := by dsimp [D]; linarith
  have hD' : 0 ≤ D := zero_le_one.trans hD
  have hc : ‖FiniteDirichletTaylor.center s‖ ≤ s.im+7 := by
    have hh := Complex.norm_le_abs_re_add_abs_im (FiniteDirichletTaylor.center s)
    change ‖FiniteDirichletTaylor.center s‖ ≤ |(2:ℝ)|+|s.im+5| at hh
    rw [abs_of_nonneg (show 0 ≤ (2:ℝ) by norm_num),
      abs_of_nonneg (show 0 ≤ s.im+5 by linarith)] at hh
    linarith
  have hw' := Metric.mem_closedBall.mp hw
  have hn : ‖w‖ ≤ H+13 := by
    have ht := dist_triangle w (FiniteDirichletTaylor.center s) 0
    rw [dist_zero_right, dist_zero_right] at ht
    linarith
  have hj (j : ℕ) (hj : j < 7) : ‖w+(j:ℂ)‖ ≤ D := by
    have hj' : (j:ℝ) ≤ 6 := by exact_mod_cast (show j ≤ 6 by omega)
    have h := norm_add_le w (j:ℂ)
    rw [Complex.norm_natCast] at h
    dsimp [D]
    linarith
  have hb (n : ℕ) (h : n ≤ 7) : ‖rising w n‖ ≤ D^7 :=
    (norm_rising_le hD' hj n h).trans (pow_le_pow_right₀ hD h)
  have hr := norm_integral_seven_le (disk_real_lower hw)
  have hd := disk_pole_separation him hw
  have hp : ‖(1:ℂ)/(w-1)‖ ≤ 13 := by
    rw [norm_div, norm_one]
    exact (div_le_iff₀ (show 0 < ‖w-1‖ by linarith)).mpr (by linarith)
  have hh : ‖(1/2:ℂ)‖ = 1/2 := by norm_num [norm_div]
  have h1 : ‖rising w 1/12‖ ≤ D^7/12 := by rw [norm_div, norm_ofNat]; gcongr; exact hb 1 (by decide)
  have h3 : ‖rising w 3/720‖ ≤ D^7/720 := by rw [norm_div, norm_ofNat]; gcongr; exact hb 3 (by decide)
  have h5 : ‖rising w 5/30240‖ ≤ D^7/30240 := by rw [norm_div, norm_ofNat]; gcongr; exact hb 5 (by decide)
  have h7 : ‖rising w 7 * integral 7 w‖ ≤ D^7 * (1/2) := by
    rw [norm_mul]
    exact mul_le_mul (hb 7 le_rfl) hr (norm_nonneg _) (pow_nonneg hD' _)
  have hA := norm_add_le ((1:ℂ)/(w-1)) (1/2)
  have hB := norm_add_le ((1:ℂ)/(w-1)+1/2) (rising w 1/12)
  have hC := norm_sub_le ((1:ℂ)/(w-1)+1/2+rising w 1/12) (rising w 3/720)
  have hE := norm_add_le ((1:ℂ)/(w-1)+1/2+rising w 1/12-rising w 3/720) (rising w 5/30240)
  have hF := norm_sub_le ((1:ℂ)/(w-1)+1/2+rising w 1/12-rising w 3/720+rising w 5/30240)
    (rising w 7 * integral 7 w)
  change ‖1/(w-1)+1/2+rising w 1/12-rising w 3/720+rising w 5/30240-rising w 7 * integral 7 w‖ ≤ 20*D^7
  linarith [one_le_pow₀ hD (n := 7)]

#print axioms norm_value_le

end RiemannResearch.Analysis.FourEdgeEulerMaclaurin
