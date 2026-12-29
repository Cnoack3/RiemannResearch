import RiemannResearch.Analysis.JacobiMellinArcs
import RiemannResearch.RH.RamanujanOrdinatePhases
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# Rational arcs as disjoint intervals

Source: JacobiFixedCapture.md, integration domain. The origin is one wrapped
arc, integrated with the same Haar normalization as the other arcs.
-/
noncomputable section
open MeasureTheory AddCircle Finset
open RiemannResearch.RH.Pareto
namespace RiemannResearch.Analysis.JacobiGap
local notation "ν₁" => (@AddCircle.haarAddCircle 1 inferInstance)
local notation "𝕋₁" => AddCircle (1 : ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem ball_integral (f : 𝕋₁ → E) (a : 𝕋₁) {B : ℝ} (hB : B < 1 / 2) :
    (∫ x in Metric.ball a B, f x ∂ν₁) =
      ∫ x in Set.Icc (-B) B, f (a + (x : 𝕋₁)) := by
  have hv : (volume : Measure 𝕋₁) = ν₁ := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := 1))
  rw [← hv, ← integral_indicator measurableSet_ball, ← integral_add_left_eq_self _ a,
    ← UnitAddCircle.integral_preimage (-1/2)]
  conv_rhs => rw [integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioo]
  let s := Set.Ioc (-1/2:ℝ) (-1/2+1)
  have hin : Set.Ioo (-B) B ⊆ s := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  by_cases h : x ∈ s
  · have hn : |x| ≤ |(1:ℝ)| / 2 := by
      rw [abs_one, abs_le]
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    have he : a + (x : 𝕋₁) ∈ Metric.ball a B ↔ x ∈ Set.Ioo (-B) B := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
        (AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr hn, abs_lt]
      rfl
    rw [Set.indicator_of_mem h]
    by_cases hx : x ∈ Set.Ioo (-B) B
    · rw [Set.indicator_of_mem (he.mpr hx), Set.indicator_of_mem hx]
    rw [Set.indicator_of_notMem (mt he.mp hx), Set.indicator_of_notMem hx]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt (@hin x) h)]

def arcCenter (q a : ℕ) : 𝕋₁ := (((a : ℝ) / q : ℝ) : 𝕋₁)

private theorem center_dist {q a d b : ℕ} (ha : a ∈ reducedResidues q)
    (hb : b ∈ reducedResidues d) (hne : q ≠ d ∨ a ≠ b) :
    1 / ((q:ℝ)*d) ≤ dist (arcCenter q a) (arcCenter d b) := by
  obtain ⟨ha,ha'⟩ := mem_filter.mp ha
  obtain ⟨hb,hb'⟩ := mem_filter.mp hb
  have hA := mem_range.mp ha
  have hB := mem_range.mp hb
  have hq : 0 < q := by omega
  have hd : 0 < d := by omega
  let z := (a:ℝ) / q - (b:ℝ) / d
  let k := round z
  let m := (a:ℤ)*d - b*(q:ℤ) - k*q*d
  have hm : (m:ℝ) = (z - k) * (q*d:ℝ) := by
    unfold m z
    push_cast
    field_simp
    <;> ring
  have hz : m ≠ 0 := by
    intro he
    rw [he,Int.cast_zero] at hm
    have h₁ : z = k := sub_eq_zero.mp
      ((mul_eq_zero.mp hm.symm).resolve_right (by positivity))
    have h₂ : (a:ℝ) / q < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hA)
    have h₃ : (b:ℝ) / d < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hB)
    have h₄ : (-1:ℤ) < k := by
      have h : (-1:ℝ) < (k:ℝ) := by
        rw [← h₁]
        unfold z
        linarith [show 0 ≤ (a:ℝ) / q by positivity]
      exact_mod_cast h
    have h₅ : k < (1:ℤ) := by
      have h : (k:ℝ) < 1 := by
        rw [← h₁]
        unfold z
        linarith [show 0 ≤ (b:ℝ) / d by positivity]
      exact_mod_cast h
    have hk : k = 0 := by omega
    have heq : a*d = b*q := by
      unfold m at he
      rw [hk,zero_mul,zero_mul,sub_zero,sub_eq_zero] at he
      exact_mod_cast he
    have hqd : q = d := Nat.dvd_antisymm
      (ha'.symm.dvd_of_dvd_mul_left (heq.symm ▸ dvd_mul_left q b))
      (hb'.symm.dvd_of_dvd_mul_left (heq ▸ dvd_mul_left d a))
    have hab : a = b := Nat.eq_of_mul_eq_mul_right hq (by rwa [← hqd] at heq)
    exact hne.elim (fun h => h hqd) (fun h => h hab)
  rw [arcCenter,arcCenter,dist_eq_norm, ← AddCircle.coe_sub,UnitAddCircle.norm_eq,
    div_le_iff₀ (by positivity : (0:ℝ) < q*d)]
  have hm' : (1:ℝ) ≤ |(m:ℝ)| := by
    have hm₀ : (0:ℤ) < |m| := abs_pos.mpr hz
    exact_mod_cast (show (1:ℤ) ≤ |m| by omega)
  rw [hm,abs_mul,abs_of_pos (by positivity : (0:ℝ) < q*d)] at hm'
  exact hm'

def arcWidth (X Q q : ℕ) : ℝ := (Q:ℝ) / (q * (X:ℝ))

theorem major_integral {X Q : ℕ} (h : 2 * Q ^ 2 < X) (f : 𝕋₁ → E) (hf : Continuous f) :
    (∫ x in majorSet X Q, f x ∂ν₁) =
      ∑ q ∈ Icc 1 Q, ∑ a ∈ reducedResidues q,
        ∫ v in Set.Icc (-(arcWidth X Q q)) (arcWidth X Q q),
          f (arcCenter q a + (v : 𝕋₁)) := by
  let U := fun q a => Metric.ball (arcCenter q a) (arcWidth X Q q)
  let V := fun q => ⋃ a ∈ reducedResidues q, U q a
  have hx : 2*(Q:ℝ)^2 < X := by exact_mod_cast h
  have hX : 0 < (X:ℝ) := by linarith [sq_nonneg (Q:ℝ)]
  have hsep (q d : ℕ) (hq : q ∈ Icc 1 Q) (hd : d ∈ Icc 1 Q) :
      arcWidth X Q q + arcWidth X Q d < 1 / ((q:ℝ)*d) := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hq
    obtain ⟨h₃,h₄⟩ := mem_Icc.mp hd
    have hq0 : 0 < q := h₁
    have hd0 : 0 < d := h₃
    have hq' : (q:ℝ) * Q ≤ (Q:ℝ) * Q := by gcongr
    have hd' : (d:ℝ) * Q ≤ (Q:ℝ) * Q := by gcongr
    unfold arcWidth
    field_simp
    nlinarith
  have hdis (q d : ℕ) (hq : q ∈ Icc 1 Q) (hd : d ∈ Icc 1 Q) (a b : ℕ)
      (ha : a ∈ reducedResidues q) (hb : b ∈ reducedResidues d)
      (hne : q ≠ d ∨ a ≠ b) : Disjoint (U q a) (U d b) := by
    apply Set.disjoint_left.mpr
    intro x h₁ h₂
    have hlt := add_lt_add (Metric.mem_ball.mp h₁) (Metric.mem_ball.mp h₂)
    rw [dist_comm x (arcCenter q a)] at hlt
    exact (not_lt.mpr (center_dist ha hb hne)) ((dist_triangle _ x _).trans_lt
      (hlt.trans (hsep q d hq hd)))
  have hi := hf.integrable_of_hasCompactSupport (μ := ν₁) (HasCompactSupport.of_compactSpace _)
  have hm (q : ℕ) : MeasurableSet (V q) :=
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_ball
  change (∫ x in ⋃ q ∈ Icc 1 Q, V q, f x ∂ν₁) = _
  rw [integral_biUnion_finset _ (fun q _ => hm q) ?_ (fun _ _ => hi.integrableOn)]
  · refine sum_congr rfl fun q hq => ?_
    unfold V
    rw [integral_biUnion_finset _ (fun _ _ => measurableSet_ball)
      (fun a ha b hb hne => hdis q q hq hq a b ha hb (Or.inr hne))
      (fun _ _ => hi.integrableOn)]
    refine sum_congr rfl fun a _ => ball_integral f _ ?_
    have h₁ := hsep q q hq hq
    have hq₁ : (1:ℝ) ≤ q := by exact_mod_cast (mem_Icc.mp hq).1
    have h₂ : 1 / ((q:ℝ)*q) ≤ 1 := by
      rw [div_le_iff₀ (by positivity : (0:ℝ) < q*q), one_mul]
      exact one_le_mul_of_one_le_of_one_le hq₁ hq₁
    linarith
  · intro q hq d hd hne
    refine Set.disjoint_left.mpr fun x hxq hxd => ?_
    obtain ⟨a,ha,ha'⟩ := Set.mem_iUnion₂.mp hxq
    obtain ⟨b,hb,hb'⟩ := Set.mem_iUnion₂.mp hxd
    exact Set.disjoint_left.mp (hdis q d hq hd a b ha hb (Or.inl hne)) ha' hb'

run_cmd do
  for ax in (← Lean.collectAxioms ``major_integral) do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unexpected transitive axiom {ax}"

end RiemannResearch.Analysis.JacobiGap
end
