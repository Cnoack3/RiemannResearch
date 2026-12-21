import RiemannResearch.Analysis.FZPairProfile
import RiemannResearch.Analysis.TentFourierIntegral
import RiemannResearch.Analysis.MarkedFourierTail
import Mathlib.Tactic

/-!
# Integer dilations of the Fourier comparison at radius two

Source: user-provided argument for the third-scale profile and the capped
integer family. The comparison concerns continuous densities with fixed
atoms. No realization as point processes or zeta ordinates is used.
-/

noncomputable section
open MeasureTheory Set
namespace RiemannResearch.Analysis.PairProfile.Dilation
open TentFourierIntegral MarkedFourierTail

def kernel (k x : ℝ) := tent 1 x - k^2 * tent (1/k) x

def spectral (k a x : ℝ) := a * ((kernel k (x+2) + kernel k (x-2))/2)

def gap (k a u : ℝ) := a * (Real.cos (2*Real.pi*u*2) *
  (Real.sinc (Real.pi*u)^2 - Real.sinc (Real.pi*u/k)^2))

def change (k a r : ℝ) := ∫ x in (0:ℝ)..r, 2*(r-x)*spectral k a x

def loss (k a : ℝ) := 1 + (4 * change k a 1 - change k a 2)

def cap (k : ℝ) := min 1 (2/(k-1))

private theorem sin_bound (n : ℕ) (x : ℝ) :
    |Real.sin (n*x)| ≤ n * |Real.sin x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [add_mul,one_mul,Real.sin_add,add_mul,one_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans ih
    · rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)

theorem sinc_sq_le {n : ℕ} (hn : 2 ≤ n) (y : ℝ) :
    Real.sinc y ^ 2 ≤ Real.sinc (y/n) ^ 2 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  by_cases hy : y = 0
  · simp [hy]
  have h := sin_bound n (y/n)
  rw [mul_div_cancel₀ _ hp.ne'] at h
  have ha : |Real.sinc y| ≤ |Real.sinc (y/n)| := by
    rw [Real.sinc_of_ne_zero hy,Real.sinc_of_ne_zero (div_ne_zero hy hp.ne'),
      abs_div, abs_div, abs_div, abs_of_pos hp, div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (by rwa [mul_comm]) (abs_nonneg _)
  simpa using pow_le_pow_left₀ (abs_nonneg _) ha 2

theorem gap_nonneg {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (u : ℝ) : 0 ≤ 1 - Real.sinc (Real.pi*u)^2 + gap n a u := by
  have h1 : Real.sinc (Real.pi*u/n)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one (Real.pi*u/n)) 2
  have h2 : a * Real.cos (2*Real.pi*u*2) ≤ 1 :=
    (mul_le_of_le_one_right ha (Real.cos_le_one _)).trans ha'
  unfold gap
  linarith only [h1,mul_nonneg (sub_nonneg.mpr h2)
    (sub_nonneg.mpr (sinc_sq_le hn (Real.pi*u)))]

theorem kernel_zero {k x : ℝ} (hk : 2 ≤ k) (hx : 1 ≤ |x|) : kernel k x = 0 := by
  have ht : 1/k ≤ 1 := (div_le_iff₀ (by linarith : 0 < k)).mpr (by linarith)
  rw [kernel,tent_eq_zero_of_le_abs hx,tent_eq_zero_of_le_abs (ht.trans hx)]
  ring

theorem kernel_floor {k : ℝ} (hk : 2 ≤ k) (x : ℝ) : 1-k ≤ kernel k x := by
  have hp : 0 < k := by linarith
  have ht : 1/k ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  rcases le_total (1/k) |x| with h|h
  · rw [kernel,tent_eq_zero_of_le_abs h,mul_zero,sub_zero]
    exact le_trans (by linarith : 1-k ≤ 0) (le_max_right _ _)
  unfold kernel tent
  rw [max_eq_left (sub_nonneg.mpr (h.trans ht)),max_eq_left (sub_nonneg.mpr h),
    mul_sub,show k^2*(1/k) = k by field_simp]
  have hs : 0 ≤ k^2-1 := by nlinarith
  linarith only [mul_nonneg hs (abs_nonneg x)]

theorem band {k x : ℝ} (hk : 2 ≤ k) (a : ℝ) (hx : |x| ≤ 1) :
    spectral k a x = 0 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  rw [spectral,kernel_zero hk (by linarith [le_abs_self (x+2)] : 1 ≤ |x+2|),
    kernel_zero hk (by linarith [neg_le_abs (x-2)] : 1 ≤ |x-2|)]
  ring

theorem spectral_nonneg {k a : ℝ} (hk : 2 ≤ k) (ha : 0 ≤ a)
    (hb : a * (k - 1) ≤ 2) (x : ℝ) : 0 ≤ min |x| 1 + spectral k a x := by
  rcases le_total |x| 1 with h|h
  · rw [band hk a h,add_zero]
    exact le_min (abs_nonneg _) zero_le_one
  rw [min_eq_right h,spectral]
  rcases le_total 0 x with hx|hx
  · rw [kernel_zero hk (by linarith [le_abs_self (x+2)] : 1 ≤ |x+2|)]
    linarith only [hb,mul_le_mul_of_nonneg_left (kernel_floor hk (x-2)) ha]
  · rw [kernel_zero hk (by linarith [neg_le_abs (x-2)] : 1 ≤ |x-2|)]
    linarith only [hb,mul_le_mul_of_nonneg_left (kernel_floor hk (x+2)) ha]

theorem center {k : ℝ} (hk : 2 ≤ k) (a : ℝ) :
    min |(2 : ℝ)| 1 + spectral k a 2 = 1-a * (k - 1)/2 := by
  have hp : 0 < k := by linarith
  rw [spectral,kernel_zero hk (by norm_num : 1 ≤ |(2:ℝ)+2|),sub_self,kernel]
  simp only [tent,abs_zero,sub_zero,max_eq_left (by norm_num : (0:ℝ) ≤ 1),
    max_eq_left (by positivity : (0:ℝ) ≤ 1/k)]
  norm_num
  field_simp
  ring

/-- A single upper estimate on [1,3/2] can detect every positive amplitude. -/
theorem first_interval {k : ℝ} (hk : 2 ≤ k) (a : ℝ) :
    (∫ x in (1:ℝ)..(3/2), spectral k a x) = a/16 := by
  have ht : 1/k ≤ 1/2 := (div_le_iff₀ (by linarith : 0 < k)).mpr (by linarith)
  have he : (∫ x in (1:ℝ)..(3/2), spectral k a x) =
      ∫ x in (1:ℝ)..(3/2), a*((x-1)/2) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 3/2)] at hx
    obtain ⟨hl,hu⟩ := hx
    change spectral k a x = _
    rw [spectral,kernel_zero hk (by linarith [le_abs_self (x+2)] : 1 ≤ |x+2|),kernel,
      tent_eq_zero_of_le_abs (by linarith [neg_le_abs (x-2)] : 1/k ≤ |x-2|)]
    unfold tent
    rw [abs_of_nonpos (by linarith : x-2 ≤ 0),max_eq_left (by linarith)]
    ring
  let p := fun x : ℝ => a*((x-1)^2/4)
  have hp (x : ℝ) : HasDerivAt p (a*((x-1)/2)) x := by
    convert ((((hasDerivAt_id x).sub_const 1).pow 2).div_const 4).const_mul a using 1 <;>
      first | rfl | (simp only [id_eq]; ring)
  rw [he,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hp x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  unfold p
  ring

private def core (k u : ℝ) := tentTransform 1 u - k^2 * tentTransform (1/k) u

private theorem core_transform {k : ℝ} (hk : 2 ≤ k) (x : ℝ) :
    Integrable (fun u => wave x u * core k u) ∧
    (∫ u : ℝ, wave x u * core k u) = kernel k x := by
  obtain ⟨hi,he⟩ := transform 1 x zero_le_one
  obtain ⟨hj,hf⟩ := transform (1/k) x (one_div_nonneg.mpr (by linarith))
  have heq : (fun u => wave x u * core k u) = fun u =>
      wave x u * tentTransform 1 u - k^2 * (wave x u * tentTransform (1/k) u) := by
    funext u
    unfold core
    ring
  rw [heq, integral_sub hi (hj.const_mul (k^2)),integral_const_mul,he,hf]
  exact ⟨hi.sub (hj.const_mul (k^2)),rfl⟩

private theorem core_eq {k : ℝ} (hk : 2 ≤ k) (u : ℝ) :
    core k u = Real.sinc (Real.pi*u)^2 - Real.sinc (Real.pi*u/k)^2 := by
  have hk' : k ≠ 0 := by linarith
  by_cases h : u = 0
  · simp [h,core,tentTransform]
    field_simp
    ring
  have hp := mul_ne_zero Real.pi_ne_zero h
  rw [core,tentTransform,tentTransform,if_neg h,if_neg h,mul_one,
    show Real.pi*(1/k)*u = Real.pi*u/k by ring,
    Real.sinc_of_ne_zero hp, Real.sinc_of_ne_zero (div_ne_zero hp hk')]
  field_simp
  <;> ring

theorem cosine_transform {k : ℝ} (hk : 2 ≤ k) (a x : ℝ) :
    Integrable (fun u => Real.cos (2*Real.pi*u*x) * gap k a u) ∧
    (∫ u : ℝ, Real.cos (2*Real.pi*u*x) * gap k a u) = spectral k a x := by
  obtain ⟨hi,he⟩ := core_transform hk (x+2)
  obtain ⟨hj,hf⟩ := core_transform hk (x-2)
  have heq : (fun u => Real.cos (2*Real.pi*u*x) * gap k a u) =
      fun u => a * ((wave (x+2) u * core k u + wave (x-2) u * core k u)/2) := by
    funext u
    unfold gap wave
    rw [core_eq hk, mul_add (2*Real.pi*u) x, mul_sub (2*Real.pi*u) x,
      Real.cos_add, Real.cos_sub]
    ring
  rw [heq,integral_const_mul,integral_div,integral_add hi hj,he,hf]
  exact ⟨((hi.add hj).div_const _).const_mul _,rfl⟩

theorem loss_exact {k : ℝ} (hk : 2 ≤ k) (a : ℝ) :
    loss k a = 1 - a * (1-1/k)/6 := by
  have hp : 0 < k := by linarith
  have ht : 1/k ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have hz : change k a 1 = 0 := by
    unfold change
    refine Eq.trans (b := ∫ _ in (0:ℝ)..1, (0:ℝ)) ?_ (by simp)
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    change 2*(1-x)*spectral k a x = 0
    rw [band hk a (by rw [abs_of_nonneg hx.1]; exact hx.2 : |x| ≤ 1),mul_zero]
  have hf (v : ℝ) : Continuous (fun x : ℝ => (2-x)*tent v (x-2)) := by
    unfold tent
    fun_prop
  have he : change k a 2 = ∫ x in (0:ℝ)..2,
      a * ((2-x)*tent 1 (x-2) - k^2*((2-x)*tent (1/k) (x-2))) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 2)] at hx
    change 2*(2-x)*spectral k a x = _
    rw [spectral,kernel_zero hk (by linarith [hx.1,le_abs_self (x+2)] : 1 ≤ |x+2|),kernel]
    ring
  rw [loss,hz,he,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((hf 1).intervalIntegrable _ _)
      (((hf (1/k)).intervalIntegrable _ _).const_mul (k^2)),
    intervalIntegral.integral_const_mul,triangle_change zero_le_one (by norm_num),
    triangle_change (by positivity : (0:ℝ) ≤ 1/k) (by linarith)]
  field_simp
  ring

/-- Even with real k, the cap gives a unique minimizer. The spectral
part of the cap follows just from nonnegativity at the center. -/
theorem optimal {k a : ℝ} (hk : 2 ≤ k) (ha : a ≤ 1)
    (hs : 0 ≤ min |(2 : ℝ)| 1 + spectral k a 2) :
    8/9 ≤ loss k a ∧ (loss k a = 8/9 ↔ k = 3 ∧ a = 1) := by
  rw [center hk] at hs
  have hp : 0 < k := by linarith
  have h1 := mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ k-1)
  have h2 : 3*(a * (k - 1)) ≤ 2*k := by linarith only [h1,hs]
  rw [loss_exact hk]
  constructor
  · field_simp
    linarith only [h2]
  constructor
  · intro he
    field_simp at he
    have he' : k = 3 := by linarith only [h1,hs,he]
    subst k
    exact ⟨rfl,by linarith only [he]⟩
  · rintro ⟨rfl,rfl⟩
    norm_num

theorem capped_profile {n : ℕ} (hn : 2 ≤ n) :
    (∀ u, 0 ≤ 1 - Real.sinc (Real.pi*u)^2 + gap n (cap n) u) ∧
    (∀ x, 0 ≤ min |x| 1 + spectral n (cap n) x) ∧
    (∀ x : ℝ, |x| ≤ 1 → spectral n (cap n) x = 0) ∧
    8/9 ≤ loss n (cap n) ∧ (loss n (cap n) = 8/9 ↔ n = 3) := by
  have hk : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)-1 := by linarith
  have ha : 0 ≤ cap n := le_min zero_le_one (by positivity)
  have ha' : cap n ≤ 1 := min_le_left _ _
  have hb : cap n ≤ 2/((n:ℝ)-1) := min_le_right _ _
  have hs := spectral_nonneg hk ha ((le_div_iff₀ hp).mp hb)
  obtain ⟨hl,he⟩ := optimal hk ha' (hs 2)
  refine ⟨gap_nonneg hn ha ha',hs,fun x hx => band hk _ hx,hl,he.trans ?_⟩
  constructor
  · intro h
    exact_mod_cast h.1
  · rintro rfl
    norm_num [cap]

theorem third_profile :
    (∀ u, 0 ≤ 1 - Real.sinc (Real.pi*u)^2 + gap 3 1 u) ∧
    (∀ x, 0 ≤ min |x| 1 + spectral 3 1 x) ∧
    (∀ x : ℝ, |x| ≤ 1 → spectral 3 1 x = 0) ∧
    (∀ x : ℝ, Integrable (fun u => Real.cos (2*Real.pi*u*x) * gap 3 1 u) ∧
      (∫ u : ℝ, Real.cos (2*Real.pi*u*x) * gap 3 1 u) = spectral 3 1 x) ∧
    loss 3 1 = 8/9 := by
  have hk : (2:ℝ) ≤ 3 := by norm_num
  refine ⟨?_,spectral_nonneg hk zero_le_one (by norm_num),
    fun x hx => band hk _ hx,cosine_transform hk 1,?_⟩
  · simpa using gap_nonneg (n:=3) (by decide) zero_le_one le_rfl
  · rw [loss_exact hk]
    norm_num

/-- info: 'RiemannResearch.Analysis.PairProfile.Dilation.third_profile' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms third_profile

/-- info: 'RiemannResearch.Analysis.PairProfile.Dilation.capped_profile' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms capped_profile

end RiemannResearch.Analysis.PairProfile.Dilation
