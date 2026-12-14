import RiemannResearch.Analysis.ActualZetaGoodLandauHorizontals
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.RH.WeilExplicitFormula.ZetaReflect
import RiemannResearch.RH.WeilExplicitFormula.WeilEF.Landau
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A local majorant on the full Landau strip
Use the proved zeta23 disk expansion and its multiplicity bound on both
halves, transporting the left half by the functional equation.
-/
noncomputable section
open MeasureTheory Set Filter Zeta23 Complex
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualZeroOrdinate
open ZeroOrdinate

private theorem disk_majorant :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 7 ≤ |s.im| → 1/2 ≤ s.re → s.re ≤ 2 →
      riemannZeta s ≠ 0 → ∃ S : Finset ℂ,
      (∀ ρ ∈ S, IsNontrivialZero ρ ∧ |ρ.im - s.im| ≤ 2) ∧
      (∑ ρ ∈ S, (zeroMult ρ : ℝ)) ≤ C*Real.log (|s.im|+3) ∧
      ‖logDeriv riemannZeta s‖ ≤ C*Real.log (|s.im|+3) +
        ∑ ρ ∈ S, (zeroMult ρ : ℝ) / ‖s-ρ‖ := by
  obtain ⟨C,hC,h⟩ := WeilEF.zeta_logDeriv_partial_fraction
  refine ⟨C,hC,?_⟩
  intro s ht hs1 hs2 hz
  obtain ⟨S,hS,hm,he⟩ := h s.im (by linarith)
  have hb : s ∈ Metric.closedBall (2 + s.im * I) (3/2) := by
    rw [Metric.mem_closedBall,dist_eq_norm]
    have hq : s - (2 + s.im * I) = ((s.re - 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [hq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  refine ⟨S,?_,hm,?_⟩
  · intro ρ hρ
    have hmem : ρ ∈ (↑S : Set ℂ) := hρ
    rw [hS] at hmem
    exact ⟨WeilEF.isNontrivialZero_of_mem_closedBall (by norm_num) hmem.1 hmem.2,
      (WeilEF.im_mem_of_mem_closedBall hmem.1).trans (by norm_num)⟩
  · have hf := he s hb hz
    apply (norm_le_norm_sub_add _ _).trans
    refine add_le_add hf ?_
    apply (_root_.norm_sum_le _ _).trans
    exact Finset.sum_le_sum fun ρ _ => by rw [norm_div,Complex.norm_natCast]; exact le_rfl

private theorem one_sub_zero {ρ : ℂ} (h : IsNontrivialZero ρ) (hi : ρ.im ≠ 0) :
    IsNontrivialZero (1-ρ) ∧ zeroMult (1-ρ) = zeroMult ρ := by
  have hz : riemannZeta (1-ρ) = 0 := by
    rw [XiPrime.Hardy.zeta_eq_chiFE_mul (s := 1-ρ) (by simp [hi]),sub_sub_cancel,h.1,mul_zero]
  exact ⟨⟨hz,by simp; linarith [h.2.2],by simp; linarith [h.2.1]⟩,by
    rw [zeroMult, zeroMult, analyticOrderAt_zeta_one_sub h.2.1 h.2.2]⟩

/-- Every pole is in the actual positive cutoff, including in the reflected
expansion. Bound both the regular part and the local multiplicity by C log T. -/
theorem local_landau_majorant :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 9 ≤ T → ∀ s : ℂ, s.im ∈ Icc T (2*T) →
      -1 ≤ s.re → s.re ≤ 2 → riemannZeta s ≠ 0 → ∃ S : Finset ℂ,
      S ⊆ cutoff (3*T) ∧ (∀ ρ ∈ S, |ρ.im - s.im| ≤ 2) ∧
      (∑ ρ ∈ S, (zeroMult ρ : ℝ)) ≤ C*Real.log T ∧
      ‖logDeriv riemannZeta s‖ ≤ C*Real.log T +
        ∑ ρ ∈ S, (zeroMult ρ : ℝ) / ‖s-ρ‖ := by
  obtain ⟨C,hC,h⟩ := disk_majorant
  obtain ⟨K,hK,hΓ⟩ := WeilEF.norm_logDeriv_GammaR_high_strip
  refine ⟨2*C+4*K,by positivity,?_⟩
  intro T hT s ht hs1 hs2 hz
  have hp : 0 < T := by linarith
  have hi : 0 < s.im := by linarith [ht.1]
  have him : 7 ≤ |s.im| := by rw [abs_of_pos hi]; linarith [ht.1]
  have hl : Real.log (|s.im|+3) ≤ 2*Real.log T := by
    rw [abs_of_pos hi, two_mul, ← Real.log_mul hp.ne' hp.ne']
    exact Real.log_le_log (by positivity) (by nlinarith [ht.2])
  have hg := (Real.log_le_log (by positivity : 0 < 2+|s.im|)
    (by linarith : 2+|s.im| ≤ |s.im|+3)).trans hl
  have hh := mul_le_mul_of_nonneg_left hl hC.le
  have hK0 : 0 ≤ K*Real.log T := mul_nonneg hK.le (Real.log_nonneg (by linarith))
  have hsub (ρ : ℂ) (hn : IsNontrivialZero ρ) (hd : |ρ.im - s.im| ≤ 2) :
      ρ ∈ cutoff (3*T) := by
    rw [abs_le] at hd
    exact mem_cutoff.mpr ⟨hn,by linarith [ht.1],by linarith [ht.2]⟩
  by_cases hr : 1/2 ≤ s.re
  · obtain ⟨S,hn,hm,he⟩ := h s him hr hs2 hz
    exact ⟨S,fun ρ hρ => hsub ρ (hn ρ hρ).1 (hn ρ hρ).2,fun ρ hρ => (hn ρ hρ).2,
      by linarith only [hm,hh,hK0],by linarith only [he,hh,hK0]⟩
  have hz' : riemannZeta (1-s) ≠ 0 := by
    intro he
    apply hz
    rw [XiPrime.Hardy.zeta_eq_chiFE_mul hi.ne',he,mul_zero]
  have him' : 7 ≤ |(1-s).im| := by simpa using him
  obtain ⟨S,hn,hm,he⟩ := h (1-s) him' (by simp;linarith) (by simp;linarith) hz'
  simp only [Complex.sub_im,Complex.one_im,zero_sub,abs_neg] at he hm
  have hd (ρ) (hρ : ρ ∈ S) : |(1-ρ).im-s.im| ≤ 2 := by
    have hq := (hn ρ hρ).2
    simp only [Complex.sub_im,Complex.one_im,zero_sub,abs_le] at hq ⊢
    constructor <;> linarith
  have ho (ρ) (hρ : ρ ∈ S) := one_sub_zero (hn ρ hρ).1 (by
    have hq := (hn ρ hρ).2
    simp only [Complex.sub_im,Complex.one_im,zero_sub,abs_le] at hq
    linarith [ht.1])
  let j := fun ρ : ℂ => 1-ρ
  have hj : Set.InjOn j S := by
    intro x _ y _ hxy
    dsimp [j] at hxy
    simpa using congrArg (fun z : ℂ => 1-z) hxy
  refine ⟨S.image j,?_,?_,?_,?_⟩
  · intro z hz₁
    obtain ⟨ρ,hρ,rfl⟩ := Finset.mem_image.mp hz₁
    exact hsub _ (ho ρ hρ).1 (hd ρ hρ)
  · intro z hz₁
    obtain ⟨ρ,hρ,rfl⟩ := Finset.mem_image.mp hz₁
    exact hd ρ hρ
  · rw [Finset.sum_image hj]
    apply (Finset.sum_congr rfl (g := fun ρ => (zeroMult ρ : ℝ))
      (fun ρ hρ => congrArg Nat.cast (ho ρ hρ).2)).le.trans
    linarith only [hm,hh,hK0]
  · have hs : (∑ ρ ∈ S.image j, (zeroMult ρ : ℝ) / ‖s-ρ‖) =
        ∑ ρ ∈ S, (zeroMult ρ : ℝ) / ‖1-s-ρ‖ := by
      rw [Finset.sum_image hj]
      apply Finset.sum_congr rfl
      intro ρ hρ
      dsimp [j]
      rw [(ho ρ hρ).2, show s-(1-ρ) = -(1-s-ρ) by ring,norm_neg]
    have hΓ₁ := (hΓ s hs1 hs2 him).trans (mul_le_mul_of_nonneg_left hg hK.le)
    have hΓ₂ := hΓ (1-s) (by simp;linarith) (by simp;linarith) him'
    simp only [Complex.sub_im,Complex.one_im,zero_sub,abs_neg] at hΓ₂
    have hΓ₃ := hΓ₂.trans (mul_le_mul_of_nonneg_left hg hK.le)
    rw [hs,logDeriv_riemannZeta_functional hi.ne' hz',XiPrime.Hardy.logDeriv_chiFE hi.ne']
    apply (norm_sub_le _ _).trans
    apply (add_le_add (norm_sub_le _ _) he).trans
    rw [norm_neg]
    linarith only [hh,hΓ₁,hΓ₃]

end RiemannResearch.Analysis.ActualZeroOrdinate
