import RiemannResearch.RH.ParetoGramWidth
import RiemannResearch.RH.ParetoGramDoubling
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Horizontal zeta profiles at arbitrary thresholds

Source: user-provided argument for the local profile and its inverse.
We use the factorization method of ParetoGramWidth. The multiplicative
error tends to one jointly in the height and the offset. In particular
the exterior estimate also works when the threshold equals the peak.
-/

noncomputable section
open Filter Set Zeta23
open scoped Topology
namespace RiemannResearch.RH.Pareto.GramTransport.Spectrum
open RiemannResearch.Analysis ActualZeroOrdinate

/-- Half the limiting width, clipped at the peak. -/
def radiusAt (c : ℝ) (m : ℕ) : ℝ :=
  if c < (2 : ℝ) ^ m then
    Real.sqrt ((4 - (c^2) ^ (m : ℝ)⁻¹) / ((c^2) ^ (m : ℝ)⁻¹ - 1))
  else 0

theorem radiusAt_nonneg (c : ℝ) (m : ℕ) : 0 ≤ radiusAt c m := by
  unfold radiusAt
  split
  · exact Real.sqrt_nonneg _
  · exact le_rfl

theorem radiusAt_zero {c : ℝ} {m : ℕ} (hm : (2 : ℝ) ^ m ≤ c) : radiusAt c m = 0 :=
  if_neg hm.not_gt

private theorem order_ne_zero {c : ℝ} {m : ℕ} (hc : 1 < c) (hm : c < (2 : ℝ) ^ m) :
    m ≠ 0 := by
  rintro rfl
  exact hc.not_ge (by simpa using hm.le)

private theorem peak (m : ℕ) : ((2 : ℝ) ^ m)^2 = (4 : ℝ)^m := by
  rw [← pow_mul, Nat.mul_comm m 2, pow_mul]
  norm_num

private theorem root_bounds {c : ℝ} {m : ℕ} (hc : 1 < c) (hm : c < (2 : ℝ) ^ m) :
    let p := (c^2) ^ (m : ℝ)⁻¹
    1 < p ∧ p < 4 ∧ p ^ m = c^2 := by
  let p := (c^2) ^ (m : ℝ)⁻¹
  have hc₀ := zero_lt_one.trans hc
  have hp : 0 < p := by unfold p; positivity
  have he : p ^ m = c^2 := by
    have hn : (m : ℝ) ≠ 0 := by exact_mod_cast order_ne_zero hc hm
    unfold p
    rw [← Real.rpow_natCast, ← Real.rpow_mul (sq_nonneg c), inv_mul_cancel₀ hn, Real.rpow_one]
  refine ⟨?_, ?_, he⟩
  · by_contra! hl
    have hu := pow_le_pow_left₀ hp.le (show p ≤ 1 from hl) m
    rw [he, one_pow] at hu
    nlinarith
  · by_contra! hl
    have hu := pow_le_pow_left₀ (by norm_num) (show 4 ≤ p from hl) m
    rw [he, ← peak] at hu
    exact ((sq_lt_sq₀ hc₀.le (show 0 ≤ (2:ℝ)^m by positivity)).mpr hm).not_ge hu

theorem radiusAt_pos {c : ℝ} {m : ℕ} (hc : 1 < c) (hm : c < (2 : ℝ) ^ m) :
    0 < radiusAt c m := by
  obtain ⟨h₁,h₂,_⟩ := root_bounds hc hm
  rw [radiusAt, if_pos hm]
  exact Real.sqrt_pos.2 (div_pos (sub_pos.mpr h₂) (sub_pos.mpr h₁))

theorem radiusAt_exact {c : ℝ} {m : ℕ} (hc : 1 < c) (hm : c < (2 : ℝ) ^ m) :
    profile (radiusAt c m) ^ m = c^2 := by
  obtain ⟨h₁,h₂,h₃⟩ := root_bounds hc hm
  let p := (c^2) ^ (m:ℝ)⁻¹
  change 1 < p at h₁
  change p < 4 at h₂
  have hr : radiusAt c m ^ 2 = (4-p)/(p-1) := by
    rw [radiusAt, if_pos hm]
    exact Real.sq_sqrt (div_nonneg (sub_nonneg.mpr h₂.le) (sub_nonneg.mpr h₁.le))
  have he : profile (radiusAt c m) = p := by
    rw [profile, div_eq_iff (by positivity), hr]
    have hn : p - 1 ≠ 0 := (sub_pos.mpr h₁).ne'
    field_simp
    ring
  rw [he]
  exact h₃

theorem radiusAt_three {m : ℕ} (hm : 2 ≤ m) : radiusAt 3 m = radius m := by
  have ht : (3 : ℝ) < 2^m :=
    lt_of_lt_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm)
  rw [radiusAt, if_pos ht, radius, show (3:ℝ)^2 = 9 by norm_num]

theorem double_width : 2 * radiusAt 3 2 = Real.sqrt 2 := by
  rw [radiusAt_three le_rfl, radius_two]

private theorem exterior {c u : ℝ} {m : ℕ} (hc : 1 < c) (hu : radiusAt c m < u) :
    profile u ^ m < c^2 := by
  have hr := radiusAt_nonneg c m
  have hp := hr.trans_lt hu
  by_cases hm : c < (2 : ℝ) ^ m
  · rw [← radiusAt_exact hc hm]
    exact pow_lt_pow_left₀ (profile_strict hr hp.le hu) (profile_pos _).le (order_ne_zero hc hm)
  by_cases hz : m = 0
  · rw [hz,pow_zero]
    nlinarith
  have hlt := pow_lt_pow_left₀ (profile_strict (show 0 ≤ (0:ℝ) from le_rfl) hp.le hp)
    (profile_pos _).le hz
  rw [show profile 0 = 4 by norm_num [profile], ← peak] at hlt
  exact hlt.trans_le (pow_le_pow_left₀ (by positivity) (le_of_not_gt hm) 2)

def exceeds (c t h : ℝ) : Prop :=
  c * ‖riemannZeta (point t h)‖ < ‖riemannZeta (point t (2*h))‖

def ratio (t h : ℝ) : ℝ := ‖riemannZeta (point t (2*h))‖ / ‖riemannZeta (point t h)‖

private theorem distance_sq (t a h : ℝ) :
    ‖point t h - point a 0‖ ^ 2 = h^2 + (t-a)^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, point_re, point_im]
  ring

/-- Joint factorization in (t,h). No bound on (t-a)/h is needed here. -/
theorem local_identity (a : ℝ) :
    ∃ f : ℝ × ℝ → ℝ, Tendsto f (𝓝 (a,0)) (𝓝 1) ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (a,0), 0 < p.2 →
        0 < ‖riemannZeta (point p.1 p.2)‖ ∧
        ratio p.1 p.2 ^ 2 = profile (|p.1-a| / p.2) ^ orderAt a * f p ^ 2 := by
  have ha := analyticAt_riemannZeta (point_ne_one a)
  obtain ⟨g,hg,hg₀,hfac⟩ := ha.analyticOrderAt_ne_top.mp
    (analyticOrderAt_riemannZeta_ne_top (point_ne_one a))
  have ht (k : ℝ) : Tendsto (fun p : ℝ × ℝ => point p.1 (k*p.2))
      (𝓝 (a,0)) (𝓝 (point a 0)) := by
    have hct : Continuous (fun p : ℝ × ℝ => point p.1 (k*p.2)) := by unfold point; fun_prop
    simpa using hct.tendsto (a,0)
  have h₁ : Tendsto (fun p : ℝ × ℝ => point p.1 p.2)
      (𝓝 (a,0)) (𝓝 (point a 0)) := by simpa using ht 1
  have hg₁ := (hg.continuousAt.tendsto.comp h₁).norm
  have hg₂ := (hg.continuousAt.tendsto.comp (ht 2)).norm
  have hn := norm_pos_iff.mpr hg₀
  have hf := hg₂.div hg₁ hn.ne'
  rw [div_self hn.ne'] at hf
  refine ⟨fun p => ‖g (point p.1 (2*p.2))‖ / ‖g (point p.1 p.2)‖, hf, ?_⟩
  filter_upwards [h₁.eventually hfac, (ht 2).eventually hfac, hg₁.eventually_const_lt hn]
    with p e₁ e₂ hgpos
  intro hp
  have hd : 0 < ‖point p.1 p.2 - point a 0‖ := by
    nlinarith [distance_sq p.1 a p.2, norm_nonneg (point p.1 p.2 - point a 0),
      sq_nonneg (p.1-a), sq_pos_of_pos hp]
  have hd' : 0 < p.2^2 + (p.1-a)^2 := by positivity
  have hv : profile (|p.1-a| / p.2) =
      ((2*p.2)^2 + (p.1-a)^2) / (p.2^2 + (p.1-a)^2) := by
    rw [profile, div_pow, sq_abs]
    field_simp
    ring
  change riemannZeta (point p.1 p.2) = _ ^ orderAt a * g _ at e₁
  change riemannZeta (point p.1 (2*p.2)) = _ ^ orderAt a * g _ at e₂
  constructor
  · rw [e₁, norm_mul, norm_pow]
    exact mul_pos (pow_pos hd _) hgpos
  · rw [ratio, e₁, e₂, norm_mul, norm_mul, norm_pow, norm_pow, div_pow, mul_pow, mul_pow,
      ← pow_mul, ← pow_mul, Nat.mul_comm (orderAt a) 2, pow_mul, pow_mul,
      distance_sq, distance_sq, hv, div_pow, div_pow, div_mul_div_comm]

/-- Additive tolerances also handle zero-width levels, even exactly at 2^m. -/
theorem local_bounds {a c ε : ℝ} (hc : 1 < c) (hε : 0 < ε) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (a,0), 0 < p.2 →
      (|p.1-a| ≤ (radiusAt c (orderAt a) - ε) * p.2 → exceeds c p.1 p.2) ∧
      (exceeds c p.1 p.2 → |p.1-a| ≤ (radiusAt c (orderAt a) + ε) * p.2) := by
  let l := radiusAt c (orderAt a) - ε
  let u := radiusAt c (orderAt a) + ε
  have h₁ : l < radiusAt c (orderAt a) := sub_lt_self _ hε
  have h₂ : radiusAt c (orderAt a) < u := lt_add_of_pos_right _ hε
  obtain ⟨f,hf,hfac⟩ := local_identity a
  have hb (x : ℝ) : Tendsto (fun p => profile x ^ orderAt a * f p ^ 2)
      (𝓝 (a,0)) (𝓝 (profile x ^ orderAt a)) := by
    simpa using (hf.pow 2).const_mul (profile x ^ orderAt a)
  have hel : ∀ᶠ p in 𝓝 (a,(0:ℝ)), 0 ≤ l → c^2 < profile l ^ orderAt a * f p ^ 2 := by
    by_cases hl : 0 ≤ l
    · have hm : c < (2:ℝ) ^ orderAt a := by
        by_contra! h
        rw [radiusAt_zero h] at h₁
        exact h₁.not_ge hl
      have hlo : c^2 < profile l ^ orderAt a := by
        rw [← radiusAt_exact hc hm]
        exact pow_lt_pow_left₀ (profile_strict hl (radiusAt_nonneg _ _) h₁)
          (profile_pos _).le (order_ne_zero hc hm)
      exact ((hb l).eventually_const_lt hlo).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => False.elim (hl h)
  filter_upwards [hfac,hel,(hb u).eventually_lt_const (exterior hc h₂)] with p hfac' el eu
  intro hp
  obtain ⟨hden,heq⟩ := hfac' hp
  have htest : exceeds c p.1 p.2 ↔ c^2 < profile (|p.1-a| / p.2) ^ orderAt a * f p ^ 2 := by
    rw [exceeds, ← heq, sq_lt_sq₀ (zero_lt_one.trans hc).le
      (show 0 ≤ ratio p.1 p.2 by unfold ratio; positivity), ratio, lt_div_iff₀ hden]
  have hx : 0 ≤ |p.1-a| / p.2 := by positivity
  constructor
  · intro h
    have hh : |p.1-a| / p.2 ≤ l := (div_le_iff₀ hp).mpr h
    have hl := hx.trans hh
    apply htest.mpr
    apply lt_of_lt_of_le (el hl)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (profile_pos _).le
      (profile_strict.antitoneOn hx hl hh) _) (sq_nonneg _)
  · intro h
    by_contra! hlt
    have hh : u < |p.1-a| / p.2 := (lt_div_iff₀ hp).mpr hlt
    have hu := (radiusAt_nonneg _ _).trans h₂.le
    apply (htest.mp h).not_ge
    apply le_trans _ eu.le
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (profile_pos _).le
      (profile_strict.antitoneOn hu hx hh.le) _) (sq_nonneg _)

/-- Uniform rescaled ratio on every fixed bounded range of x.
The square root is the positive power of the profile with exponent m/2. -/
theorem uniform_profile_limit (a : ℝ) {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x : ℝ, |x| ≤ K →
      |ratio (a+h*x) h - Real.sqrt (profile x ^ orderAt a)| < ε := by
  obtain ⟨f,hf,hfac⟩ := local_identity a
  let M := (2:ℝ) ^ orderAt a
  have hM : 0 < M := by unfold M; positivity
  have hv := hf.eventually (Metric.ball_mem_nhds (1 : ℝ) (div_pos hε hM))
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp
    (hfac.and ((hf.eventually_const_lt zero_lt_one).and hv))
  have hd' : 0 < d / (K + 1) := by positivity
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd')]
    with h hp hh
  change 0 < h at hp
  change h < d / (K + 1) at hh
  have hsmall := (lt_div_iff₀ (by positivity : 0 < K + 1)).mp hh
  intro x hx
  have hx' : a + h*x - a = h*x := by ring
  have hin : (a+h*x,h) ∈ Metric.ball (a,(0:ℝ)) d := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,hx',sub_zero,
      abs_mul,abs_of_pos hp]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hx hp.le]
  obtain ⟨ht,hpos,he⟩ := hball hin
  rw [Real.dist_eq] at he
  have he' := (lt_div_iff₀ hM).mp he
  have hq : |a+h*x-a| / h = |x| := by
    rw [div_eq_iff hp.ne',hx',abs_mul,abs_of_pos hp,mul_comm]
  have hr : ratio (a+h*x) h ^ 2 =
      profile (|a+h*x-a| / h) ^ orderAt a * f (a+h*x,h) ^ 2 := (ht hp).2
  rw [hq,show profile |x| = profile x by simp [profile]] at hr
  have hn := (pow_pos (profile_pos x) (orderAt a)).le
  have hratio : ratio (a+h*x) h = Real.sqrt (profile x ^ orderAt a) * f (a+h*x,h) := by
    have h₀ : 0 ≤ ratio (a+h*x) h := by unfold ratio; positivity
    rw [← Real.sqrt_sq h₀,hr,Real.sqrt_mul hn,Real.sqrt_sq hpos.le]
  have hu : Real.sqrt (profile x ^ orderAt a) ≤ M := by
    apply le_of_sq_le_sq _ hM.le
    rw [Real.sq_sqrt hn,show M^2 = (4:ℝ) ^ orderAt a from peak _]
    apply pow_le_pow_left₀ (profile_pos _).le
    rw [profile, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg x]
  rw [hratio,← mul_sub_one,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans_lt
    (by rw [mul_comm]; exact he')

end RiemannResearch.RH.Pareto.GramTransport.Spectrum
