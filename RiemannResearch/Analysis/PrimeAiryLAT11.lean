import RiemannResearch.Analysis.PrimeAiryUpdate
import RiemannResearch.Analysis.PrimeAiryBoxTails
import Mathlib.Tactic.Linarith

/-!
# Specialization of the original tilt-indexed KSZ box statements

The conclusions below adapt KSZ.Work.LAT11.box and two_box_upper
with original quantification over time offsets, environments and tilts.
The statements are adapted under Apache-2.0 from the AI-generated work
prompted by Kołodziejek, Sorensen and Zeng (see KSZ-APACHE-LICENSE.md).
https://github.com/EvSorensen/DL-convergence-generalized-lattice-models/blob/73720f858a73670f0093dbc481926fa3c3893da9/Lean/KSZ/Work/LAT11.lean
The input J records only the data needed here from LAT05, including
tilt_mem and velocity_tilt_of_mem. X s and Y s are the two coefficients
of J.plane s. Upstream proofs of these inputs are not imported.
-/

open Filter Topology TopologicalSpace MeasureTheory ProbabilityTheory Set
noncomputable section
namespace RiemannResearch.Analysis.PrimeAiryLattice
open KSZ KSZ.Model RiemannResearch.Analysis PrimeAiryCorrection

structure Tilts where
  lo : ℝ
  hi : ℝ
  velocity : ℝ → ℝ
  tilt : ℝ → ℝ
  X : ℝ → ℝ
  Y : ℝ → ℝ
  tilt_mem : ∀ v, tilt v ∈ Icc lo hi
  inverse : ∀ v ∈ Icc (velocity hi) (velocity lo), velocity (tilt v) = v

def BoxConclusion (r : Rule) (J : Tilts) (K₀ : Set ℝ) :=
  ∀ c₀ C₀ : ℝ, 0 < c₀ → 0 < C₀ →
    ∃ C > 0, ∃ c > 0,
      ∀ s ∈ Icc J.lo J.hi, J.velocity s ∈ K₀ →
      ∀ (e : Environment) (k₀ w₀ m a : ℝ), 1 ≤ m → 1 ≤ a →
        (e.law : Measure Noise).real
            {ω | ∃ k i l j : ℤ,
              InBox (J.velocity s) k₀ w₀ (C₀ * m) (C₀ * m ^ (2 / 3 : ℝ)) k i ∧
              InBox (J.velocity s) k₀ w₀ (C₀ * m) (C₀ * m ^ (2 / 3 : ℝ)) l j ∧
              Feasible k i l j ∧
              c₀ * m ≤ (l : ℝ) - (k : ℝ) ∧
              C * a * m ^ (1 / 3 : ℝ) < |centeredHeight r J.X J.Y s ω k i l j|} ≤
          C * Real.exp (-c * a)

def UpperConclusion (r : Rule) (J : Tilts) (K₀ : Set ℝ) :=
  ∀ C_box D_gap : ℝ, 0 < C_box → 0 < D_gap →
    ∃ C > 0, ∃ c > 0,
      ∀ s ∈ Icc J.lo J.hi, J.velocity s ∈ K₀ →
      ∀ (e : Environment) (k₁_lo w₁_lo k₂_lo w₂_lo m a : ℝ), 1 ≤ m → 1 ≤ a →
        let w₁_mid : ℝ := w₁_lo + (C_box * m ^ (2 / 3 : ℝ)) / 2
        let w₂_mid : ℝ := w₂_lo + (C_box * m ^ (2 / 3 : ℝ)) / 2
        (e.law : Measure Noise).real
            {ω | ∃ k i l j : ℤ,
              InBox (J.velocity s) k₁_lo w₁_lo (C_box * m) (C_box * m ^ (2 / 3 : ℝ)) k i ∧
              InBox (J.velocity s) k₂_lo w₂_lo (C_box * m) (C_box * m ^ (2 / 3 : ℝ)) l j ∧
              Feasible k i l j ∧
              (l : ℝ) - (k : ℝ) ≤ D_gap * m ∧
              C * a * m ^ (1 / 3 : ℝ) - c * (w₂_mid - w₁_mid) ^ 2 / m <
                centeredHeight r J.X J.Y s ω k i l j} ≤
          C * Real.exp (-c * a)

variable {b : Scales} {r : Rule} {J : Tilts} {K₀ : Set ℝ}

theorem of_tilts (e : Environment) (nearby : K₀ ∈ 𝓝 b.v)
    (sub : K₀ ⊆ Icc (J.velocity J.hi) (J.velocity J.lo))
    (one : BoxConclusion r J K₀) (two : UpperConclusion r J K₀) :
    Nonempty (LAT11 r e b) := by
  obtain ⟨η,he,hη⟩ := Metric.mem_nhds_iff.mp nearby
  have mem (v : ℝ) (hv : |v - b.v| < η) : v ∈ K₀ :=
    hη (Metric.mem_ball.mpr (by rwa [Real.dist_eq]))
  let A := max 1 (4 * b.β)
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨C₁,p₁,c₁,q₁,h₁⟩ := one 1 A zero_lt_one hA
  obtain ⟨C₂,p₂,c₂,q₂,h₂⟩ := two A 1 hA zero_lt_one
  refine ⟨⟨η,he,J.X ∘ J.tilt,J.Y ∘ J.tilt,A,le_max_left _ _,le_max_right _ _,
    C₁,c₁,C₂,c₂,p₁,q₁,p₂,q₂,?_,?_⟩⟩
  · intro v hv w T a ht ha
    have eq := J.inverse v (sub (mem v hv))
    have hh := h₁ (J.tilt v) (J.tilt_mem v) (by rw [eq]; exact mem v hv) e 0 w T a ht ha
    simpa only [boxFail,centeredHeight,plane,Function.comp_apply,eq,one_mul,neg_mul] using hh
  · intro v hv w₁ w₂ T a ht ha
    have eq := J.inverse v (sub (mem v hv))
    have hh := h₂ (J.tilt v) (J.tilt_mem v) (by rw [eq]; exact mem v hv)
      e 0 w₁ 0 w₂ T a ht ha
    simpa only [upperFail,centeredHeight,plane,Function.comp_apply,eq,one_mul,neg_mul] using hh

local instance : MetricSpace Kernel := metrizableSpaceMetric Kernel
variable {V : Set ℝ} {I : Type} [TopologicalSpace I] [CompactSpace I]
    [SecondCountableTopology C(I, ℝ)] [SecondCountableTopology I] [T2Space I]
    {e : Environment} {P : Law} {m : ℕ → ℕ}

/-- The simultaneous limit from the uncombined KSZ inputs. -/
theorem from_LAT11 [(P : Measure Kernel).InnerRegularCompactLTTop]
    (conv : Tendsto (laws r b e) atTop (𝓝 P))
    (comp : ∀ᵐ K ∂(P : Measure Kernel), Composes K)
    (nearby : K₀ ∈ 𝓝 b.v) (sub : K₀ ⊆ Icc (J.velocity J.hi) (J.velocity J.lo))
    (one : BoxConclusion r J K₀) (two : UpperConclusion r J K₀) {γ : ℝ} (hg : 0 < γ)
    (shift : ∀ K : ℝ, 0 ≤ K → MeasurePreserving (shear (2 * K))
      (sheetLaw P : Measure Sheet) (sheetLaw P : Measure Sheet))
    (ac : (sheetLaw P : Measure Sheet).map pinned ≪ PrimeAiryBrownian.W)
    (hm : Tendsto m atTop atTop)
    (rate : Tendsto (fun n => (m n : ℝ) / N n ^ (2 / 3 : ℝ)) atTop (𝓝 0))
    {d : ℕ → ℤ} (hd : ∀ᶠ n in atTop, |(d n : ℝ) - space b n / m n| ≤ 1)
    (eval : ∀ᵐ ω ∂(e.law : Measure Noise), Evaluation V r γ ω)
    (hc : ∀ u, ContinuousOn (r.θ u) V) (a : ℝ) (y : C(I, ℝ)) {M : ℝ} (hy : ∀ i, |y i| ≤ M) :
    Tendsto (fun n => lawOf (e.law : Measure Noise) ((field_meas r b n).prodMk
      (correction_meas (update_meas hc b γ) (magnify b γ m n) a n (d n) y))) atTop
      (𝓝 (independent (pairLaw P) measurable_fst (continuous_common I a).measurable)) := by
  obtain ⟨D⟩ := of_tilts e nearby sub one two
  exact ksz_continuous_limit conv comp D hg shift ac hm rate hd eval hc a y hy

end RiemannResearch.Analysis.PrimeAiryLattice
