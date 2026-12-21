import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Annular variant of C. Noack's FMZ Shift Two, final section.
The support and signed transfers below are exact. The analytic estimates
for the modulated kernels and the zeta detector are separate inputs. -/
noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.FMZAnnular

def band (F : ℝ → ℂ) (a d : ℝ) := (F (d - a) + F (d + a)) / 2

def mask (F V : ℝ → ℂ) (c a d : ℝ) :=
  band F a d - (c : ℂ) * band V a d

theorem modulation (a d u : ℝ) :
    Real.cos (a * u) * Real.cos (d * u) =
      (Real.cos ((d - a) * u) + Real.cos ((d + a) * u)) / 2 ∧
    Real.cos (a * u) * Real.sin (d * u) =
      (Real.sin ((d - a) * u) + Real.sin ((d + a) * u)) / 2 := by
  simp only [sub_mul, add_mul, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
  constructor <;> ring

theorem outside {a w d : ℝ} (ha : w < a) (hw : 0 ≤ w)
    (hd : ¬ (a - w ≤ |d| ∧ |d| ≤ a + w)) :
    w < |d - a| ∧ w < |d + a| := by
  constructor
  · by_contra hn
    have h := le_of_not_gt hn
    obtain ⟨l,r⟩ := abs_le.mp h
    exact hd ⟨le_trans (by linarith : a - w ≤ d) (le_abs_self _),
      abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · by_contra hn
    have h := le_of_not_gt hn
    obtain ⟨l,r⟩ := abs_le.mp h
    exact hd ⟨le_trans (by linarith : a - w ≤ -d) (neg_le_abs _),
      abs_le.mpr ⟨by linarith, by linarith⟩⟩

variable {F V : ℝ → ℂ} {a w : ℝ}

theorem vanish (hF : ∀ d, w < |d| → F d = 0) (hV : ∀ d, w < |d| → V d = 0)
    (ha : w < a) (hw : 0 ≤ w) (c d : ℝ) (hd : ¬ (a - w ≤ |d| ∧ |d| ≤ a + w)) :
    mask F V c a d = 0 := by
  obtain ⟨l,r⟩ := outside ha hw hd
  simp [mask, band, hF _ l, hF _ r, hV _ l, hV _ r]

/-- Ordered products with arbitrary complex phases. Equal heights, even
with different labels, disappear. The sum branch lies above the band. -/
theorem restrict_pairs {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (A B : ι → ι → ℂ) (c : ℝ)
    (hF : ∀ d, w < |d| → F d = 0) (hV : ∀ d, w < |d| → V d = 0)
    (ha : w < a) (hw : 0 ≤ w) (hg : ∀ i ∈ s, a + w < 2 * g i) :
    (∑ i ∈ s, ∑ j ∈ s, (A i j * mask F V c a (g j - g i) +
      B i j * mask F V c a (g j + g i))) =
    ∑ i ∈ s, ∑ j ∈ s.filter (fun j => a - w ≤ |g j - g i| ∧ |g j - g i| ≤ a + w),
      A i j * mask F V c a (g j - g i) := by
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hsum : ¬ (a - w ≤ |g j + g i| ∧ |g j + g i| ≤ a + w) := by
    intro h
    linarith [h.2, le_abs_self (g j + g i), hg i hi, hg j hj]
  rw [vanish hF hV ha hw c _ hsum, mul_zero, add_zero]
  split
  · rfl
  · rename_i h
    rw [vanish hF hV ha hw c _ h, mul_zero]

theorem common_value {ι : Type*} (S : Set ι) (Q : ι → ℝ) (t ε : ℝ)
    (h : ∀ i ∈ S, |Q i - t / 2| ≤ ε) {i j : ι} (hi : i ∈ S) (hj : j ∈ S) :
    |Q i - Q j| ≤ 2 * ε := by
  obtain ⟨li,ui⟩ := abs_le.mp (h i hi)
  obtain ⟨lj,uj⟩ := abs_le.mp (h j hj)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem band_disjoint {a b w d : ℝ} (h : a + 2 * w < b)
    (hi : a - w ≤ |d| ∧ |d| ≤ a + w) : ¬ (b - w ≤ |d| ∧ |d| ≤ b + w) := by
  intro hj
  linarith [hi.2, hj.1]

theorem moment_lower {total middle tail main loss : ℝ}
    (ht : total = middle + tail) (hb : main ≤ total)
    (he : |tail| ≤ loss)
    {weighted rem : ℝ} (hw : 3 * middle / 4 ≤ weighted)
    (hr : |rem| ≤ loss) (hl : 7 * loss ≤ main) :
    main / 2 ≤ weighted + rem := by
  linarith [(abs_le.mp he).2, (abs_le.mp hr).1]

theorem background (f v : ℝ) (hv : v ≠ 0) : f - (f / v) * v = 0 := by
  rw [div_mul_cancel₀ _ hv, sub_self]

/-- f,v are background moments. A,B are responses against H + b.
The error hypotheses refer to the two individual, uncorrected kernels. -/
theorem transfer {O T Q A B f v : ℝ → ℝ} (C : ℝ)
    (ho : Tendsto (fun x => O x - (T x - 1 + C)) atTop (𝓝 0))
    (hf : Tendsto (fun x => A x - T x / 2) atTop (𝓝 0))
    (hv : Tendsto (fun x => (f x / v x) * B x) atTop (𝓝 0))
    (hn : ∀ᶠ x in atTop, v x ≠ 0)
    (hq : ∀ᶠ x in atTop, Q x = A x - f x - (f x / v x) * (B x - v x)) :
    Tendsto (fun x => O x - (C - 1 + 2 * Q x)) atTop (𝓝 0) := by
  have ht := (ho.sub (hf.add hf)).add (hv.add hv)
  simp only [sub_zero, add_zero] at ht
  apply ht.congr'
  filter_upwards [hn, hq] with x hx he
  change O x - (T x - 1 + C) - ((A x - T x / 2) + (A x - T x / 2)) +
    (f x / v x * B x + f x / v x * B x) = _
  rw [he, mul_sub (f x / v x) (B x) (v x), div_mul_cancel₀ _ hx]
  ring

def Above (F : ℝ → ℝ) (b : ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ M : ℝ, ∃ x ≥ M, b + η ≤ F x

theorem strict_iff {O Q : ℝ → ℝ} {C : ℝ}
    (h : Tendsto (fun x => O x - (C - 1 + 2 * Q x)) atTop (𝓝 0)) :
    Above O (C - 1) ↔ Above Q 0 := by
  constructor
  · rintro ⟨η,hp,ho⟩
    refine ⟨η / 4, by linarith, fun M => ?_⟩
    obtain ⟨N, hn⟩ := eventually_atTop.1 (h.eventually (Iio_mem_nhds (half_pos hp)))
    obtain ⟨x,hx,hu⟩ := ho (max M N)
    have he : O x - (C - 1 + 2 * Q x) < η / 2 := hn x (le_trans (le_max_right _ _) hx)
    exact ⟨x, le_trans (le_max_left _ _) hx, by linarith⟩
  · rintro ⟨η,hp,hq⟩
    refine ⟨η,hp,fun M => ?_⟩
    obtain ⟨N, hn⟩ := eventually_atTop.1 (h.eventually (Ioi_mem_nhds (neg_lt_zero.mpr hp)))
    obtain ⟨x,hx,hu⟩ := hq (max M N)
    have he : -η < O x - (C - 1 + 2 * Q x) := hn x (le_trans (le_max_right _ _) hx)
    exact ⟨x, le_trans (le_max_left _ _) hx, by linarith⟩

end RiemannResearch.Analysis.FMZAnnular
