import RiemannResearch.RH.ParetoModuloRank
import RiemannResearch.RH.ParetoModuloExponent
import Mathlib.Tactic

/-! # Removing the first block by physical orthogonal projection

Source: the user's passing problem. The cutoff and the shift are tied
together so that only one sequence of orthogonal estimates remains.
-/
noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.RH.Pareto.ModuloGram
open CoefficientStabilization RiemannResearch.Analysis.ExhaustiveWalk
open ModuloSimplicity

/-- Use Gram orthogonality to the first block, which is a restriction on
the actual physical vector even if it is padded with zero coefficients. -/
def TailBound (s : ℂ) (d : ℝ) (m : ℕ) : Prop :=
  ∀ n : ℕ, m ≤ n → ∀ a : Fin n → ℝ, synthesis a ∈ (finiteSpace m)ᗮ →
    2 * d ^ 2 * ‖symbol a s‖ ≤ ‖synthesis a‖

theorem combine {s : ℂ} {d : ℝ} {m : ℕ} (hs : 1 / 2 < s.re) (h1 : s ≠ 1)
    (hz : riemannZeta s / s ≠ 0) (hd : 0 < d)
    (hm : 16 * ((m : ℝ) + 1) * d ^ 2 ≤ 1) (ht : TailBound s d m) :
    Bound s (1 / d ^ 4) := by
  intro n a
  by_cases hn : m ≤ n
  · let f := synthesis a
    let p := (finiteSpace m).starProjection f
    have hp : p ∈ finiteSpace m := ((finiteSpace m).orthogonalProjectionOnto f).property
    have hu : f - p ∈ (finiteSpace m)ᗮ := Submodule.sub_starProjection_mem_orthogonal f
    have hf : f ∈ finiteSpace n := by
      apply Submodule.sum_mem
      intro j _
      exact (finiteSpace n).smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
    have hu' : f - p ∈ finiteSpace n :=
      (finiteSpace n).sub_mem hf (walkSpan_mono residueAtom id hn hp)
    obtain ⟨b,hb⟩ := finiteSpace_expansion m p hp
    obtain ⟨z,hz'⟩ := finiteSpace_expansion n (f - p) hu'
    change p = synthesis b at hb
    change f - p = synthesis z at hz'
    have he : synthesis a = synthesis b + synthesis z := by
      rw [← hb, ← hz']
      change f = p + (f - p)
      abel
    have horth : inner ℝ (synthesis b) (synthesis z) = 0 := by
      rw [← hb, ← hz']
      exact (Submodule.mem_orthogonal _ _).mp hu _ hp
    have hnorm : ‖synthesis a‖ ^ 2 = ‖synthesis b‖ ^ 2 + ‖synthesis z‖ ^ 2 := by
      rw [he, norm_add_sq_real, horth]
      ring
    have hadd : symbol a s = symbol b s + symbol z s := by
      apply mul_left_cancel₀ hz
      rw [mul_add, ← evaluate a hs h1, ← evaluate b hs h1, ← evaluate z hs h1,
        he, paretoMellin_add _ _ _ hs]
    have hhead : 2 * d ^ 2 * ‖symbol b s‖ ≤ ‖synthesis b‖ := by
      apply (mul_le_mul_of_nonneg_left (finite_rank hs.le b) (by positivity :
        0 ≤ 2 * d ^ 2)).trans
      linarith only [mul_le_mul_of_nonneg_right hm (norm_nonneg (synthesis b))]
    have htail := ht n hn z (by rw [← hz']; exact hu)
    have hb' : ‖synthesis b‖ ≤ ‖synthesis a‖ := by
      nlinarith [norm_nonneg (synthesis a), sq_nonneg ‖synthesis z‖]
    have ht' : ‖synthesis z‖ ≤ ‖synthesis a‖ := by
      nlinarith [norm_nonneg (synthesis a), sq_nonneg ‖synthesis b‖]
    have hh : d ^ 2 * ‖symbol a s‖ ≤ ‖synthesis a‖ := by
      rw [hadd]
      linarith only [hhead, htail, hb', ht', mul_le_mul_of_nonneg_left
        (norm_add_le (symbol b s) (symbol z s)) (sq_nonneg d)]
    have hq := pow_le_pow_left₀ (by positivity) hh 2
    rw [mul_pow, ← pow_mul, mul_comm] at hq
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    exact hq
  · apply fourth_small_rank hs.le hd
    have hnm : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_of_not_ge hn)
    linarith [mul_le_mul_of_nonneg_right hnm (sq_nonneg d), sq_nonneg d,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg d)]

def depth (k : ℕ) : ℕ := (k + 1) ^ 2 - 1

def radius (k : ℕ) : ℝ := (1 / 4) * ((k : ℝ) + 1)⁻¹

theorem depth_exact (k : ℕ) :
    16 * ((depth k : ℝ) + 1) * radius k ^ 2 = 1 := by
  have he : depth k + 1 = (k + 1) ^ 2 := Nat.sub_add_cancel (by
    have h : 0 < (k + 1) ^ 2 := by positivity
    omega)
  rw [← Nat.cast_add_one, he, radius]
  push_cast
  field_simp
  ring

theorem radius_zero : Tendsto radius atTop (𝓝[>] (0 : ℝ)) := by
  have h : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun k => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Eventually.of_forall (fun k => show 0 < radius k by unfold radius; positivity)⟩
  unfold radius
  simpa [Function.comp_def] using
    (tendsto_inv_atTop_zero.comp h).const_mul (1 / 4 : ℝ)

def TailTest (c : ℝ) : Prop :=
  ∃ᶠ k in atTop, TailBound (shift c (radius k)) (radius k) (depth k)

theorem tail_implies (c : ℝ) (h : TailTest c) : FourthTest c := by
  obtain ⟨a,ha,b,_,he⟩ := quotient_bounds c
  have hs' : ∀ᶠ d in 𝓝[>] (0 : ℝ), d < 1 / 2 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  intro hfail
  unfold TailTest at h
  apply h
  filter_upwards [radius_zero.eventually he, radius_zero.eventually hs',
    radius_zero.eventually hfail] with k hdq hd1 hn
  have hd : 0 < radius k := by unfold radius; positivity
  have hs : (shift c (radius k)).re = 1 / 2 + radius k := by simp [shift]
  have h1 : shift c (radius k) ≠ 1 := by
    intro hx
    rw [hx, Complex.one_re] at hs
    linarith
  have hz : riemannZeta (shift c (radius k)) / shift c (radius k) ≠ 0 := by
    intro hz
    have h₀ := hdq.1
    rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h₀
    exact (by positivity : 0 < a * radius k ^ (2 * order c)).not_ge h₀
  exact fun ht => hn (combine (by linarith) h1 hz hd (depth_exact k).le ht)

theorem tail_iff (rh : RiemannHypothesis) (c : ℝ) : TailTest c ↔ order c ≤ 1 := by
  refine ⟨fun h => (fourth_iff rh c).mp (tail_implies c h), ?_⟩
  intro hm
  obtain ⟨_,_,U,hU,h⟩ := sharp_exponent rh c
  have hu : 0 < 4 * U := by positivity
  have small : ∀ᶠ d in 𝓝[>] (0 : ℝ), d < (4 * U)⁻¹ ∧ d < 1 :=
    eventually_nhdsWithin_of_eventually_nhds
      ((gt_mem_nhds (inv_pos.mpr hu)).and (gt_mem_nhds zero_lt_one))
  apply Eventually.frequently
  filter_upwards [radius_zero.eventually h, radius_zero.eventually small] with k hk hsmall
  intro n _ a _
  have hd : 0 < radius k := by unfold radius; positivity
  have hb : radius k * (4 * U) < 1 :=
    (lt_div_iff₀ hu).mp (by rw [one_div]; exact hsmall.1)
  have hp := pow_le_pow_of_le_one hd.le hsmall.2.le (show 2 * order c + 1 ≤ 3 by omega)
  have hc : 4 * radius k ^ 4 * (U / radius k ^ (2 * order c + 1)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [hp, mul_lt_mul_of_pos_right hb (pow_pos hd 3)]
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow, mul_pow, ← pow_mul]
  calc
    _ ≤ 2 ^ 2 * radius k ^ (2 * 2) *
        (U / radius k ^ (2 * order c + 1) * ‖synthesis a‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hk.1 n a) (by positivity)
    _ ≤ _ := by
      norm_num
      linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg ‖synthesis a‖)]

theorem passing_iff_tails (rh : RiemannHypothesis) :
    (∀ R : ℕ, ∃ n : ℕ, 32 ≤ n ∧ Pass ((R : ℝ) + 1) n) ↔ ∀ c : ℝ, TailTest c := by
  simp_rw [passing_iff rh, fourth_iff rh, tail_iff rh]

end RiemannResearch.RH.Pareto.ModuloGram
