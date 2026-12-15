import RiemannResearch.Analysis.FZMovingInterval
import RiemannResearch.Analysis.FZStripTransfer
import RiemannResearch.Analysis.ActualZeroCountNormalization
import Mathlib.Tactic

/-!
# Moving scales and both conventions at a jump

For a finite configuration a sufficiently small positive translation handles
all endpoint atoms simultaneously under reflection. This lets the negative
grid estimate, and the positive-scale vertical sample criterion, work in
both orientations. The signed normalization is that in Ford, Soundararajan
and Zaharescu, arXiv:0805.2745, Conjecture 1.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

theorem reflect_step (x : ℝ) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, (if Int.fract (-x) < u then (1:ℝ) else 0) =
      1 - (if Int.fract x < 1-u+d then (1:ℝ) else 0) +
        (if Int.fract x < d then (1:ℝ) else 0) := by
  have small {a : ℝ} (ha : 0 < a) : ∀ᶠ d : ℝ in 𝓝[>] 0, d < a :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)
  rcases (Int.fract_nonneg x).eq_or_lt with hx|hx
  · have he : Int.fract (-x) = 0 := by
      rw [Int.fract_eq_iff]
      refine ⟨le_rfl,zero_lt_one,-⌊x⌋,?_⟩
      unfold Int.fract at hx
      push_cast
      linarith
    filter_upwards [self_mem_nhdsWithin] with d hd
    have hd' : 0 < d := hd
    rw [he,if_pos hu,← hx,if_pos (by linarith : 0 < 1-u+d),if_pos hd']
    norm_num
  rw [Int.fract_neg hx.ne']
  by_cases h : 1 - Int.fract x < u
  · filter_upwards [small hx,
      small (show 0 < Int.fract x - (1-u) by linarith)]
      with d hd hd'
    rw [if_pos h,if_neg (by linarith : ¬ Int.fract x < 1-u+d),if_neg (not_lt.mpr hd.le)]
    norm_num
  · filter_upwards [small hx,self_mem_nhdsWithin] with d hd hd'
    have hp : 0 < d := hd'
    rw [if_neg h,if_pos (by linarith : Int.fract x < 1-u+d),if_neg (not_lt.mpr hd.le)]
    norm_num

theorem raw_reflect (α T : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1,
      raw (-α) T u = raw α T y - raw α T x := by
  rcases hu.1.eq_or_lt with h|h
  · refine ⟨0,left_mem_Icc.mpr zero_le_one,0,left_mem_Icc.mpr zero_le_one,?_⟩
    rw [← h,sub_self,raw]
    simp [starCount,point,not_lt.mpr (Int.fract_nonneg _)]
  have small {a : ℝ} (ha : 0 < a) : ∀ᶠ d : ℝ in 𝓝[>] 0, d < a :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)
  have hall := Filter.eventually_all.mpr
    (fun i : Copies T => reflect_step (α * copyOrdinate T i) h hu.2)
  obtain ⟨d,hd,hl,ht⟩ := (hall.and ((small h).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0))).exists
  have hp : 0 < d := ht
  refine ⟨1-u+d,⟨by linarith [hu.2],by linarith⟩,d,⟨hp.le,by linarith [hu.2]⟩,?_⟩
  have he := Finset.sum_congr (s₁ := (Finset.univ : Finset (Copies T))) rfl (fun i _ => hd i)
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    card_copies,nsmul_eq_mul,mul_one] at he
  unfold raw starCount point
  simp only [neg_mul]
  linarith

theorem sharp_raw (α T x y : ℝ) :
    sharp α T x y = (raw α T y - raw α T x) / T := by
  rw [sharp_count]
  unfold raw
  ring

/-- A single constant for every period, every height and both orientations.
The bound is independent of the choice of the two endpoints, including at atoms. -/
theorem uniform_grid :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T → ∀ h : ℝ, 0 < h → ∀ α : ℝ,
      |α| = 1/h → ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |sharp α T x y| ≤ C * ((1+Real.log (T+4)) * (h+T/h+1) / T) := by
  obtain ⟨C,hC,hc⟩ := negative_grid
  refine ⟨4*C,by positivity,?_⟩
  intro T ht h hh α hα x hx y hy
  have ht0 : 0 < T := by linarith
  let B := C * (1+Real.log (T+4)) * (h+T/h+1)
  have hb (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : |raw α T u| ≤ 2*B := by
    rcases le_total α 0 with h0|h0
    · rw [abs_of_nonpos h0] at hα
      rw [show α = -(1/h) by linarith]
      have ht' : |raw (-(1/h)) T u| ≤ B := hc T ht h hh u hu
      linarith [abs_nonneg (raw (-(1/h)) T u)]
    · rw [abs_of_nonneg h0] at hα
      obtain ⟨a,ha,b,hb,he⟩ := raw_reflect (-(1/h)) T hu
      rw [neg_neg] at he
      rw [hα,he]
      refine (abs_sub _ _).trans ?_
      unfold B
      linarith [hc T ht h hh a ha,hc T ht h hh b hb]
  rw [sharp_raw,abs_div,abs_of_pos ht0,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ ht0.le
  refine (abs_sub _ _).trans ?_
  have hx' := hb x hx
  have hy' := hb y hy
  unfold B at hx' hy'
  linarith

/-- Uniform signed interval asymptotic on all moving period bands with vanishing
cost. No assumption on zeta zeros, and no restriction on grid coincidences. -/
theorem moving_sharp {h α : ℝ → ℝ}
    (hh : ∀ᶠ T in atTop, 0 < h T) (ha : ∀ᶠ T in atTop, |α T| = 1 / h T)
    (hs : Tendsto (fun T => (1 + Real.log (T + 4)) * (h T + T / h T + 1) / T) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |sharp (α T) T x y| < ε := by
  obtain ⟨C,_,hc⟩ := uniform_grid
  intro ε hε
  have ht := hs.const_mul C
  rw [mul_zero] at ht
  filter_upwards [hh,ha,eventually_ge_atTop (1:ℝ),ht.eventually_lt_const hε]
    with T hhT haT htT hsmall
  intro x hx y hy
  exact (hc T htT _ hhT _ haT x hx y hy).trans_lt hsmall

/-- The primitive for either sign is odd about zero at a prime resonance.
Only its size matters in the moving estimate below. -/
def ArithmeticProfile (α : ℝ) (G : ℝ → ℝ) : Prop :=
  (Nonresonant |α| ∧ G = fun _ => 0) ∨
  ∃ p a q : ℕ, p.Prime ∧ 0 < a ∧ 0 < q ∧ a.Coprime q ∧
    |α| = scale p a q ∧ G = resonant p a q

theorem profile_small {α : ℝ} {G : ℝ → ℝ} (h : ArithmeticProfile α G) (x : ℝ) :
    |G x| ≤ |α| / 2 := by
  rcases h with ⟨_,rfl⟩|⟨p,a,q,hp,ha,hq,_,he,rfl⟩
  · simp only [abs_zero]
    positivity
  obtain ⟨hr,hl⟩ := radius_mem hp ha
  rw [he,resonant]
  refine (bias_bound hr hl (amp_pos hp hq).le q x).trans ?_
  refine (mul_le_mul_of_nonneg_left (Real.arcsin_le_pi_div_two _) (amp_pos hp hq).le).trans ?_
  have hp' : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have ha' : 1 ≤ (a:ℝ) := by exact_mod_cast ha
  have hlog := Real.log_pos hp'
  unfold amplitude scale
  field_simp
  <;> nlinarith [mul_le_mul_of_nonneg_right ha' hlog.le]

/-- Moving-scale version of FSZ Conjecture 1. Resonance parameters may vary
with T. The signed correction to the raw count is T times (G(y)-G(x)). -/
theorem moving_interval_law {h α : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (hh : ∀ᶠ T in atTop, 0 < h T) (ha : ∀ᶠ T in atTop, |α T| = 1 / h T)
    (hg : ∀ᶠ T in atTop, ArithmeticProfile (α T) (G T))
    (hs : Tendsto (fun T => (1 + Real.log (T + 4)) * (h T + T / h T + 1) / T) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |sharp (α T) T x y - (G T y - G T x)| < ε := by
  intro ε hε
  have hp : 0 < ε/2 := by positivity
  filter_upwards [moving_sharp hh ha hs _ hp,hh,ha,hg,eventually_gt_atTop (1:ℝ),
    hs.eventually_lt_const hp] with T ht hh' ha' hg' hT hsmall
  intro x hx y hy
  have hT' : 0 < T := by linarith
  have hb : |α T| < ε/2 := by
    rw [ha']
    refine lt_of_le_of_lt ?_ hsmall
    rw [le_div_iff₀ hT',one_div,mul_comm (h T)⁻¹,← div_eq_mul_inv]
    have hl := Real.log_nonneg (show 1 ≤ T+4 by linarith)
    exact (show T/h T ≤ h T+T/h T+1 by linarith).trans
      (le_mul_of_one_le_left (by positivity) (by linarith))
  refine (abs_sub _ _).trans_lt ?_
  linarith [ht x hx y hy,abs_sub (G T y) (G T x),profile_small hg' x,profile_small hg' y]

#print axioms moving_interval_law
#print axioms uniform_grid
#print axioms moving_sharp

end RiemannResearch.Analysis.FZInterval
