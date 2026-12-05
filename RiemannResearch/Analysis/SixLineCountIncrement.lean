/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SixLineZeroWindow
import RiemannResearch.RH.WeilExplicitFormula.RvM.NcountWindow

/-! # A logarithmic lower bound on the actual count in every eight-unit window from height 64 -/

noncomputable section
open Zeta23 Zeta23.XiPrime
namespace RiemannResearch.Analysis.SixLineGap

private theorem kernel_compare {a y : ℝ} (ha : 4 ≤ a) :
    a/(a^2+y^2) ≤ (3/2)*((a+2)/((a+2)^2+y^2)) := by
  have hl : 0 < a^2+y^2 := by nlinarith [sq_nonneg y,sq_nonneg (a-4)]
  have hr : 0 < (a+2)^2+y^2 := by nlinarith [sq_nonneg y,sq_nonneg (a-4)]
  rw [← mul_div_assoc, div_le_div_iff₀ hl hr]
  nlinarith only [mul_nonneg (mul_nonneg (by linarith : 0 ≤ a) (by linarith : 0 ≤ a+2)) (sub_nonneg.mpr ha),
    mul_nonneg (by linarith : 0 ≤ a+6) (sq_nonneg y)]

private theorem kernel_cap {b y : ℝ} (hb1 : b ≤ 1) :
    six (fun s => kernel s b y) ≤ 2300 := by
  have h5 := kernel_compare (y:=y) (a:=5-b) (by linarith)
  have h9 := kernel_compare (y:=y) (a:=9-b) (by linarith)
  rw [show (5:ℝ)-b+2 = 7-b by ring] at h5
  rw [show (9:ℝ)-b+2 = 11-b by ring] at h9
  have cap (a r : ℝ) (hr : 0 < r) (ha : r ≤ a) : a/(a^2+y^2) ≤ 1/r := by
    rw [div_le_div_iff₀ (by nlinarith [sq_pos_of_pos (hr.trans_le ha),sq_nonneg y]) hr]
    nlinarith only [mul_nonneg (hr.trans_le ha).le (sub_nonneg.mpr ha),sq_nonneg y]
  have nn (s : ℝ) (hs : 1 ≤ s) : 0 ≤ (s-b)/((s-b)^2+y^2) :=
    div_nonneg (by linarith) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  dsimp [six,kernel]
  linarith only [h5,h9,cap (9-b) 8 (by norm_num) (by linarith),
    cap (13-b) 12 (by norm_num) (by linarith),nn 3 (by norm_num),nn 7 (by norm_num),nn 11 (by norm_num)]

private def windowFin (a b : ℝ) := (zerosIn_finite a b).toFinset

private def windowEmbedding (a b : ℝ) : ↥(windowFin a b) ↪ zetaZeroConfig.carrier where
  toFun z := ⟨z.1, ((zerosIn_finite a b).mem_toFinset.mp z.2).1⟩
  inj' _ _ h := Subtype.ext (congrArg (fun z : zetaZeroConfig.carrier => (z:ℂ)) h)

private def windowZeros (a b : ℝ) := (Finset.univ : Finset (windowFin a b)).map (windowEmbedding a b)

private theorem mem_window {a b : ℝ} (ρ : zetaZeroConfig.carrier) :
    ρ ∈ windowZeros a b ↔ a < (ρ:ℂ).im ∧ (ρ:ℂ).im ≤ b := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
    exact ((zerosIn_finite a b).mem_toFinset.mp i.property).2
  · intro h
    have hm : (ρ:ℂ) ∈ windowFin a b := (zerosIn_finite a b).mem_toFinset.mpr ⟨ρ.property,h⟩
    exact Finset.mem_map.mpr ⟨⟨(ρ:ℂ),hm⟩,Finset.mem_univ _,Subtype.ext rfl⟩

private theorem sum_window (a b : ℝ) :
    (∑ ρ ∈ windowZeros a b, (zeroMult (ρ:ℂ):ℝ)) = (Zeta23.Ncount a b : ℝ) := by
  classical
  rw [windowZeros,Finset.sum_map,Zeta23.Ncount,finsum_mem_eq_finite_toFinset_sum _ (zerosIn_finite a b),Nat.cast_sum]
  change (∑ i : ↥(windowFin a b), (zeroMult i.1 : ℝ)) = _
  exact Finset.sum_coe_sort (windowFin a b) (fun z : ℂ => (zeroMult z : ℝ))

private theorem reading_le_count (t : ℝ) :
    2 * six (fun s => (logDeriv xi (line s (t+4))).re) ≤ 4600 * (Zeta23.Ncount t (t+8) : ℝ) := by
  classical
  let S := windowZeros t (t+8)
  let f := fun ρ : zetaZeroConfig.carrier => if ρ ∈ S then 4600*(zeroMult (ρ:ℂ):ℝ) else 0
  have hf : HasSum f (∑ ρ ∈ S, f ρ)  := hasSum_sum_of_ne_finset_zero fun ρ h => by
    change (if ρ ∈ S then 4600*(zeroMult (ρ:ℂ):ℝ) else 0) = 0
    exact if_neg h
  have h := reading_hasSum (t+4)
  rw [←h.tsum_eq,←sum_window,Finset.mul_sum]
  have he : ∑ ρ ∈ S, f ρ = ∑ ρ ∈ S, 4600*(zeroMult (ρ:ℂ):ℝ) :=
    Finset.sum_congr rfl (fun ρ hρ => if_pos hρ)
  rw [←he,←hf.tsum_eq]
  apply h.summable.tsum_le_tsum _ hf.summable
  intro ρ
  have hb := ρ.2.2
  by_cases hρ : ρ ∈ S
  · simp only [f,if_pos hρ]
    rw [mul_comm (4600:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hdis : six (fun s => kernel s (ρ:ℂ).re (t+4-(ρ:ℂ).im) +
        kernel s (1-(ρ:ℂ).re) (t+4-(ρ:ℂ).im)) =
        six (fun s => kernel s (ρ:ℂ).re (t+4-(ρ:ℂ).im)) +
        six (fun s => kernel s (1-(ρ:ℂ).re) (t+4-(ρ:ℂ).im)) := by dsimp [six]; ring
    rw [hdis]
    linarith only [kernel_cap (y:=t+4-(ρ:ℂ).im) hb.2.le,
      kernel_cap (b:=1-(ρ:ℂ).re) (y:=t+4-(ρ:ℂ).im) (by linarith [hb.1])]
  · simp only [f,if_neg hρ]
    apply mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
    have hbad : ¬(t < (ρ:ℂ).im ∧ (ρ:ℂ).im ≤ t+8) := fun h => hρ ((mem_window ρ).mpr h)
    have hd : 16 ≤ (t+4-(ρ:ℂ).im)^2 := by
      by_cases hh : t < (ρ:ℂ).im
      · have ht := lt_of_not_ge (fun h => hbad ⟨hh,h⟩)
        nlinarith only [sq_nonneg (t+8-(ρ:ℂ).im), ht]
      · have ht := le_of_not_gt hh
        nlinarith only [sq_nonneg (t-(ρ:ℂ).im),ht]
    exact ReflectedGapPolynomial.six_reflected_nonpos hb.1.le hb.2.le hd

/-- Lower bound in the upper-inclusive interval, with all analytic multiplicities. -/
theorem window_count_lower {t : ℝ} (ht : 64 ≤ t) :
    (11/600 : ℝ)*Real.log t ≤ (Zeta23.Ncount t (t+8) : ℝ) := by
  by_cases hL : Real.log t ≤ 50
  · obtain ⟨ρ,hρ,hd⟩ := exists_zero_within_four (t+4) (by linarith)
    have hmem : (⟨ρ,hρ⟩ : zetaZeroConfig.carrier) ∈ windowZeros t (t+8) := by
      apply (mem_window _).mpr
      obtain ⟨h1,h2⟩ := abs_lt.mp hd
      change t < ρ.im ∧ ρ.im ≤ t+8
      constructor <;> linarith
    have hc := Finset.single_le_sum (f:=fun z : zetaZeroConfig.carrier => (zeroMult (z:ℂ):ℝ))
      (fun _ _ => Nat.cast_nonneg _) hmem
    rw [sum_window] at hc
    have hm : (1:ℝ) ≤ (zeroMult ρ:ℝ) := by exact_mod_cast (zetaSeam.one_le_mult ρ hρ)
    change (zeroMult ρ:ℝ) ≤ _ at hc
    linarith
  · have hg := signed_arch_growth (t:=t+4) (by linarith)
    have hp := signed_euler_bound (t+4)
    have hu := reading_le_count t
    rw [reading_eq_parts] at hu
    have hm := Real.log_le_log (by linarith : 0<t) (show t≤t+4 by linarith)
    linarith

end RiemannResearch.Analysis.SixLineGap
