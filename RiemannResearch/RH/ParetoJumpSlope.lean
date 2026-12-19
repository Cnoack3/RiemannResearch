import RiemannResearch.RH.ParetoCounting
import RiemannResearch.Analysis.ParityJump
import RiemannResearch.RH.ParetoGramParity
import RiemannResearch.Analysis.ZetaVerticalCurvature
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.Hardy.ZFunction
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Data.Real.Sign

/-! # The orientations of the actual jumps
The sign of the first derivative specifies the right-hand value of
Hardy's sign at each simple zero. Multiplying by the sign at the good
anchor converts this to the anchored Stieltjes measure.
-/

noncomputable section
open MeasureTheory Filter Finset Zeta23 Zeta23.RvM
open Zeta23.XiPrime (sline hardyZ hasDerivAt_ephase hasDerivAt_zeta_sline
  ephase ephase_ne_zero hardyZ_eq sline_ne_one ZC)
open RiemannResearch.Analysis.AlternatingGaps
open scoped Topology
namespace RiemannResearch.RH.Pareto

theorem actual_slope (rh : RiemannHypothesis)
    (hs : ∀ ρ, IsNontrivialZero ρ → zeroMult ρ = 1)
    {L U x : ℝ} (hx : x ∈ ordinates L U) :
    hardyZ x = 0 ∧ HasDerivAt hardyZ (deriv hardyZ x) x ∧ deriv hardyZ x ≠ 0 := by
  obtain ⟨ρ,hρ,rfl⟩ := mem_ordinates.mp hx
  have he : sline ρ.im = ρ := by
    apply Complex.ext
    · rw [Zeta23.XiPrime.sline_re, RH_implies_on_line rh hρ.1]
    · exact Zeta23.XiPrime.sline_im _
  have hz : riemannZeta (sline ρ.im) = 0 := by rw [he]; exact hρ.1.1
  have hd := (RiemannResearch.Analysis.ZeroCurvature.multiplicity_one
    (sline_ne_one ρ.im) hz).mp (by rw [he]; exact hs ρ hρ.1)
  have hc : HasDerivAt ZC (ephase ρ.im * (deriv riemannZeta (sline ρ.im) * Complex.I))
      ρ.im := by
    have hprod := (hasDerivAt_ephase ρ.im).mul (hasDerivAt_zeta_sline ρ.im)
    simp only [hz, mul_zero, zero_add] at hprod
    exact hprod
  have hr := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt ρ.im hc)
  have hreal : DifferentiableAt ℝ hardyZ ρ.im := hr.differentiableAt
  refine ⟨?_, hreal.hasDerivAt, ?_⟩
  · simp [hardyZ, ZC, hz]
  · have hi : HasDerivAt ZC ((deriv hardyZ ρ.im : ℝ) : ℂ) ρ.im := by
      simpa only [Function.comp_def, hardyZ_eq] using hreal.hasDerivAt.ofReal_comp
    have hne := mul_ne_zero (ephase_ne_zero ρ.im) (mul_ne_zero hd Complex.I_ne_zero)
    intro h
    apply hne
    rw [hc.unique hi, h, Complex.ofReal_zero]

theorem right_mark {L U x : ℝ} (hx : x ∈ ordinates L U) (hu : x < U) :
    ∀ᶠ t in 𝓝[>] x, GoodHeight t ∧ t ≤ U ∧ path (ordinates L U) t = mark (ordinates L U) x := by
  let s := ordinates L U
  have hx' : x ∈ s := hx
  have hlt : L < x := by
    obtain ⟨ρ,hρ,rfl⟩ := mem_ordinates.mp hx
    exact hρ.2.1
  have hev : ∀ᶠ t in 𝓝[>] x, ∀ y ∈ s, x < y → t < y := by
    apply (eventually_all_finset s).mpr
    intro y _
    by_cases h : x < y
    · exact ((eventually_lt_nhds h).filter_mono nhdsWithin_le_nhds).mono fun _ ht _ => ht
    exact Eventually.of_forall fun _ he => (h he).elim
  filter_upwards [hev, Ioc_mem_nhdsGT hu] with t ht htu
  refine ⟨?_, htu.2, ?_⟩
  · intro ρ hρ he
    have hmem : t ∈ s := mem_ordinates.mpr
      ⟨ρ, ⟨hρ, by rw [he]; exact hlt.trans htu.1, by rw [he]; exact htu.2⟩, he⟩
    exact (lt_irrefl t) (ht t hmem htu.1)
  · have hf : s.filter (· ≤ t) = insert x (s.filter (· < x)) := by
      ext z
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨hz,hle⟩
        rcases lt_trichotomy z x with h|h|h
        · exact Or.inr ⟨hz,h⟩
        · exact Or.inl h
        · exact (hle.not_gt (ht z hz h)).elim
      · rintro (rfl | ⟨hz,hzx⟩)
        · exact ⟨hx', htu.1.le⟩
        · exact ⟨hz, (hzx.trans htu.1).le⟩
    change path s t = mark s x
    rw [path, hf, card_insert_of_notMem (by simp), pow_succ, mark, mul_neg_one]

theorem deriv_sign {f : ℝ → ℝ} {x d : ℝ} (hz : f x = 0) (hd : HasDerivAt f d x)
    (hn : d ≠ 0) : ∀ᶠ t in 𝓝[>] x, f t / |f t| = Real.sign d := by
  have ht : Tendsto (slope f x) (𝓝[>] x) (𝓝 d) :=
    hd.tendsto_slope.mono_left (nhdsWithin_mono x (fun t h =>
      show t ≠ x from ne_of_gt (show x < t from h)))
  rcases lt_or_gt_of_ne hn with h | h
  · filter_upwards [self_mem_nhdsWithin, ht.eventually_lt_const h] with t hxt hp
    rw [slope_def_field, hz, sub_zero] at hp
    have hft := (div_lt_iff₀ (sub_pos.mpr (show x < t from hxt))).mp hp
    rw [zero_mul] at hft
    rw [Real.sign_of_neg h, abs_of_neg hft, div_neg, div_self hft.ne]
  · filter_upwards [self_mem_nhdsWithin, ht.eventually_const_lt h] with t hxt hp
    rw [slope_def_field, hz, sub_zero] at hp
    have hft := (lt_div_iff₀ (sub_pos.mpr (show x < t from hxt))).mp hp
    rw [zero_mul] at hft
    rw [Real.sign_of_pos h, abs_of_pos hft, div_self hft.ne']

theorem actual_mark (rh : RiemannHypothesis)
    (hs : ∀ ρ, IsNontrivialZero ρ → zeroMult ρ = 1)
    {L U x : ℝ} (hl : 1 ≤ L) (hg : GoodHeight L) (hu : GoodHeight U)
    (hx : x ∈ ordinates L U) :
    mark (ordinates L U) x = (hardyZ L / |hardyZ L|) * Real.sign (deriv hardyZ x) := by
  have hh : L < x ∧ x < U := by
    obtain ⟨ρ,hρ,rfl⟩ := mem_ordinates.mp hx
    exact ⟨hρ.2.1,lt_of_le_of_ne hρ.2.2 (hu ρ hρ.1)⟩
  obtain ⟨hz,hd,hn⟩ := actual_slope rh hs hx
  have he : ∀ᶠ t in 𝓝[>] x, x < t := self_mem_nhdsWithin
  obtain ⟨t,⟨ht,hU,hpath⟩,hsg,hxt⟩ :=
    ((right_mark hx hh.2).and ((deriv_sign hz hd hn).and he)).exists
  rw [← hpath, actual_path rh hs hl hg ht (hh.1.trans hxt) hU, twoSign_hardy, hsg]

theorem actual_signed_measure (rh : RiemannHypothesis)
    (hs : ∀ ρ, IsNontrivialZero ρ → zeroMult ρ = 1)
    {L U : ℝ} (hl : 1 ≤ L) (hg : GoodHeight L) (hu : GoodHeight U)
    {B : Set ℝ} (hB : MeasurableSet B) [DecidablePred (· ∈ B)] :
    halfJump (ordinates L U) B = ∑ x ∈ ordinates L U,
      if x ∈ B then (hardyZ L / |hardyZ L|) * Real.sign (deriv hardyZ x) else 0 := by
  rw [halfJump_apply _ hB]
  refine sum_congr rfl fun x hx => ?_
  rw [actual_mark rh hs hl hg hu hx]

end RiemannResearch.RH.Pareto
