import RiemannResearch.Analysis.FZGaussianFourier
import Mathlib.Tactic

/-!
# Removing all but logarithmically many harmonics

The omitted terms have a summable majorant independent of height.
-/

noncomputable section
open Set MeasureTheory Filter TopologicalSpace Asymptotics
open scoped Real FourierTransform Topology
namespace RiemannResearch.Analysis.FZInterval

def lowModes (k S : ℝ) : Finset ℤ :=
  Finset.Icc (-⌈10 * Real.log S / k⌉) ⌈10 * Real.log S / k⌉

def modeWeight (k : ℝ) (n : ℤ) := Real.exp (-k * |(n : ℝ)|)

theorem summable_modes {k : ℝ} (hk : 0 < k) : Summable (modeWeight k) := by
  have h := summable_geometric_of_lt_one (Real.exp_pos (-k)).le
    (Real.exp_lt_one_iff.mpr (by linarith : -k < 0))
  have he (n : ℕ) : Real.exp (-k) ^ n = Real.exp (-k * n) := by
    rw [← Real.exp_nat_mul, mul_comm]
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · exact h.congr fun n => by simp [modeWeight, he]
  · exact h.congr fun n => by simp [modeWeight, he]

theorem high_mode {k S : ℝ} (hk : 0 < k) (hs : 1 ≤ S) {n : ℤ} (hn : n ∉ lowModes k S) :
    S ^ 5 * modeWeight k n ≤ modeWeight (k / 2) n := by
  have h : 10 * Real.log S ≤ k * |(n : ℝ)| := by
    rw [mul_comm k, ← div_le_iff₀ hk]
    have hc := Int.le_ceil (10 * Real.log S / k)
    by_contra! hlt
    obtain ⟨h₁, h₂⟩ := abs_lt.mp (hlt.trans_le hc)
    exact hn (Finset.mem_Icc.mpr ⟨by exact_mod_cast h₁.le, by exact_mod_cast h₂.le⟩)
  have he : S ^ 5 = Real.exp (5 * Real.log S) := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
      Real.exp_log (zero_lt_one.trans_le hs)]
  rw [he, modeWeight, modeWeight, ← Real.exp_add, Real.exp_le_exp]
  linarith

theorem cut_modes {k S D : ℝ} (hk : 0 < k) (hs : 1 ≤ S) (hd : 0 ≤ D)
    (F : ℤ → ℂ) (hf : ∀ n : ℤ, ‖F n‖ ≤ D * S ^ 5 * modeWeight k n) :
    Summable (fun n => ‖F n‖) ∧
    ∑' n : ℤ, ‖F n‖ ≤ (∑ n ∈ lowModes k S, ‖F n‖) + D * ∑' n, modeWeight (k / 2) n := by
  let g := fun n => if n ∈ lowModes k S then ‖F n‖ else 0
  have hg : HasSum g (∑ n ∈ lowModes k S, ‖F n‖) := by
    unfold g
    have h1 : HasSum g (∑ n ∈ lowModes k S, g n) :=
      hasSum_sum_of_ne_finset_zero (s := lowModes k S) (f := g) (fun n hn => by simp [g, hn])
    rw [show (∑ n ∈ lowModes k S, g n) = ∑ n ∈ lowModes k S, ‖F n‖ from
      Finset.sum_congr rfl fun n hn => if_pos hn] at h1
    exact h1
  have hm := (summable_modes (show 0 < k / 2 by linarith)).hasSum.mul_left D
  have he (n : ℤ) : ‖F n‖ ≤ g n + D * modeWeight (k / 2) n := by
    unfold g
    split
    · exact le_add_of_nonneg_right (mul_nonneg hd (Real.exp_nonneg _))
    · rename_i hn
      rw [zero_add]
      exact (hf n).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (high_mode hk hs hn) hd)
  have ha := (hg.add hm).summable
  have hb : Summable (fun n => ‖F n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) he ha
  exact ⟨hb, (hb.tsum_le_tsum he ha).trans_eq (hg.add hm).tsum_eq⟩

theorem GaussianBand.rpow {f : ℂ → ℂ} {A q d : ℝ} (h : GaussianBand f A q d)
    (ha : 0 ≤ A) (hq : 0 < q) (hd : 0 < d) :
    (fun x : ℝ => f x) =O[cocompact ℝ] (fun x => |x| ^ (-(2 : ℝ))) := by
  refine isBigO_iff.mpr ⟨A / q, ?_⟩
  filter_upwards [(isCompact_singleton (x := (0 : ℝ))).compl_mem_cocompact] with x hx
  have hx' : x ≠ 0 := hx
  have ht : ‖f x‖ ≤ A * Real.exp (-q * x ^ 2) := by
    simpa using h.envelope x 0 (by simpa using hd.le)
  refine ht.trans ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _),
    Real.rpow_neg (abs_nonneg x), Real.rpow_two, sq_abs, neg_mul, Real.exp_neg,
    div_eq_mul_inv, mul_assoc, ← mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
    (by linarith [Real.add_one_le_exp (q * x ^ 2)])) ha

theorem GaussianBand.lattice {f : ℂ → ℂ} {A q d : ℝ} (h : GaussianBand f A q d)
    (ha : 0 ≤ A) (hq : 0 < q) (hd : 0 < d) (v : ℝ) :
    Summable (fun j : ℤ => f ↑(v + (j : ℝ))) := by
  have hm := (summable_modes (show 0 < q / 2 by positivity)).mul_left
    (A * Real.exp (q * (v ^ 2 + 1)))
  apply Summable.of_norm_bounded hm
  intro j
  have he : ‖f ↑(v + (j : ℝ))‖ ≤ A * Real.exp (-q * (v + (j : ℝ)) ^ 2) := by
    simpa using h.envelope (v + j) 0 (by simpa using hd.le)
  apply he.trans
  rw [modeWeight, mul_assoc A, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ ha
  apply Real.exp_le_exp.mpr
  have hx : -(v + (j : ℝ)) ^ 2 ≤ (v ^ 2 + 1) - |(j : ℝ)| / 2 := by
    nlinarith [sq_nonneg (2 * v + j), sq_nonneg (|(j : ℝ)| - 1 / 2), sq_abs (j : ℝ)]
  linarith only [mul_le_mul_of_nonneg_left hx hq.le]

theorem GaussianBand.poisson {f : ℂ → ℂ} {A q d : ℝ} (h : GaussianBand f A q d)
    (ha : 0 ≤ A) (hq : 0 < q) (hd : 0 < d) (v : ℝ)
    (hs : Summable (fun n : ℤ => ‖𝓕 (fun x : ℝ => f x) (n : ℝ)‖)) :
    ‖∑' j : ℤ, f ↑(v + (j : ℝ))‖ ≤ ∑' n : ℤ, ‖𝓕 (fun x : ℝ => f x) (n : ℝ)‖ := by
  have hc : Continuous (fun x : ℝ => f x) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (h.analytic x (by simpa using hd.le)).continuousAt.comp
      Complex.continuous_ofReal.continuousAt
  have he := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hc one_lt_two
    (h.rpow ha hq hd) hs.of_norm v
  have hw (n : ℤ) : ‖𝓕 (fun x : ℝ => f x) (n : ℝ) * fourier n (v : UnitAddCircle)‖ =
      ‖𝓕 (fun x : ℝ => f x) (n : ℝ)‖ := by rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
  refine (congrArg norm he).trans_le ?_
  exact (norm_tsum_le_tsum_norm (hs.congr (fun n => (hw n).symm))).trans_eq (tsum_congr hw)

#print axioms cut_modes
#print axioms GaussianBand.poisson

end RiemannResearch.Analysis.FZInterval
