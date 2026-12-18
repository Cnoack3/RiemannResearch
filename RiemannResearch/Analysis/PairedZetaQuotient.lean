import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact divisor of the paired zeta quotient

Source: RH edition of Primewise zero phases and exact conjugate pairing,
Theorem 7.2. The only hypotheses on the correction J are local analyticity
and nonvanishing. Establishing those hypotheses from an Euler product is
a separate obligation. We use the actual residue of zeta at one.
-/
noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PairedZetaQuotient

def regular (s : ℂ) : ℂ := if s = 1 then 1 else (s - 1) * riemannZeta s

theorem regular_away {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ regular s := by
  have ha : AnalyticAt ℂ (fun z => (z - 1) * riemannZeta z) s :=
    (analyticAt_id.sub analyticAt_const).mul (analyticAt_riemannZeta hs)
  apply ha.congr
  filter_upwards [eventually_ne_nhds hs] with z hz
  simp [regular, hz]

theorem regular_analytic (s : ℂ) : AnalyticAt ℂ regular s := by
  by_cases hs : s = 1
  · subst s
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact (regular_away hz).differentiableAt
    · rw [continuousAt_iff_punctured_nhds, show regular 1 = 1 by simp [regular]]
      apply riemannZeta_residue_one.congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hn : z ≠ 1 := hz
      simp [regular, hn, mul_comm]
  · exact regular_away hs

theorem regular_ne (rh : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    regular s ≠ 0 := by
  by_cases h : s = 1
  · simp [regular, h]
  rw [regular, if_neg h]
  refine mul_ne_zero (sub_ne_zero.mpr h) ?_
  intro hz
  have hh : s.re < 1 := lt_of_not_ge fun hi => riemannZeta_ne_zero_of_one_le_re hi hz
  have he := RH_implies_on_line rh (show IsNontrivialZero s from ⟨hz, by linarith, hh⟩)
  linarith

def unitPart (J : ℂ → ℂ) (s : ℂ) : ℂ := J s * (riemannZeta (2 * s) / regular s) ^ 2
def paired (J : ℂ → ℂ) (s : ℂ) : ℂ := (s - 1) ^ 2 * unitPart J s

theorem paired_eq (J : ℂ → ℂ) {s : ℂ} (hs : s ≠ 1) :
    paired J s = J s * (riemannZeta (2 * s) / riemannZeta s) ^ 2 := by
  rw [paired, unitPart, regular, if_neg hs]
  by_cases he : riemannZeta s = 0
  · simp [he]
  field_simp [sub_ne_zero.mpr hs]

theorem unitPart_properties (rh : RiemannHypothesis) {J : ℂ → ℂ} {s : ℂ}
    (hs : 1 / 2 < s.re) (ha : AnalyticAt ℂ J s) (hj : J s ≠ 0) :
    AnalyticAt ℂ (unitPart J) s ∧ unitPart J s ≠ 0 := by
  have hr : 1 < (2 * s).re := by simp; linarith
  have hn : 2 * s ≠ 1 := by intro he; simp [he] at hr
  have hz : AnalyticAt ℂ (fun z => riemannZeta (2 * z)) s :=
    (analyticAt_riemannZeta hn).comp (analyticAt_const.mul analyticAt_id)
  exact ⟨ha.mul ((hz.div (regular_analytic s) (regular_ne rh hs)).pow 2),
    mul_ne_zero hj (pow_ne_zero 2 (div_ne_zero
      (riemannZeta_ne_zero_of_one_le_re hr.le) (regular_ne rh hs)))⟩

theorem paired_divisor (rh : RiemannHypothesis) {J : ℂ → ℂ} {s : ℂ}
    (hs : 1 / 2 < s.re) (ha : AnalyticAt ℂ J s) (hj : J s ≠ 0) :
    AnalyticAt ℂ (paired J) s ∧ (paired J s = 0 ↔ s = 1) ∧
    analyticOrderAt (paired J) s = if s = 1 then 2 else 0 := by
  obtain ⟨hu, hn⟩ := unitPart_properties rh hs ha hj
  have hd : AnalyticAt ℂ (fun z => z - 1) s := analyticAt_id.sub analyticAt_const
  have hp : AnalyticAt ℂ (paired J) s := (hd.pow 2).mul hu
  have he : paired J s = 0 ↔ s = 1 := by simp [paired, hn, sub_eq_zero]
  refine ⟨hp, he, ?_⟩
  split_ifs with h
  · subst s
    have ho : analyticOrderAt (fun z : ℂ => z - 1) 1 = 1 :=
      hd.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp)
        (by simp [((hasDerivAt_id' (1 : ℂ)).sub_const 1).deriv])
    have eq : paired J = ((fun z : ℂ => z - 1) * (fun z => z - 1)) * unitPart J := by
      funext z
      simp only [Pi.mul_apply, paired, pow_two]
    rw [eq, analyticOrderAt_mul (hd.mul hd) hu,
      analyticOrderAt_mul hd hd, ho, hu.analyticOrderAt_eq_zero.mpr hn]
    norm_num
  · exact hp.analyticOrderAt_eq_zero.mpr (mt he.mp h)

/-- info: 'RiemannResearch.Analysis.PairedZetaQuotient.paired_divisor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paired_divisor

end RiemannResearch.Analysis.PairedZetaQuotient
