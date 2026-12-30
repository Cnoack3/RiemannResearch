import Mathlib.Topology.Sequences
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The Gaussian positive-part dichotomy

Source for the statement and proof strategy: *Mellin sampling at zeta ordinates*,
pp. 7–8, (D). An index is a label, so coincident ordinates count separately.
The analytic hypotheses below isolate summability, signed cancellation and
the abundance of samples above an exponential threshold on a discrepant
subsequence. No claim is made here that these inputs follow from RH.
-/

noncomputable section
open Filter
open scoped Topology

namespace RiemannResearch.Analysis.MellinSamplePositive

/-- The unnormalized Gaussian at label j. -/
def weight (γ : ℕ → ℝ) (R : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-((γ j - R)^2) / (2*R))

def mass (γ : ℕ → ℝ) (R : ℝ) : ℝ := ∑' j, weight γ R j

def avg (γ : ℕ → ℝ) (R : ℝ) (F : ℕ → ℝ) : ℝ :=
  (∑' j, weight γ R j * F j) / mass γ R

def pos (F : ℕ → ℝ) : ℕ → ℝ := fun j => max (F j) 0

/-- The limit superior is taken in height first, at a fixed Gaussian center R. -/
def positivePart (γ : ℕ → ℝ) (Δ : ℝ → ℕ → ℝ) (R : ℝ) : ℝ :=
  limsup (fun T => avg γ R (pos (Δ T))) atTop

def Bounded (F : ℕ → ℝ) : Prop := ∀ j, |F j| ≤ 2

def SignedEstimate (γ : ℕ → ℝ) (Δ : ℝ → ℕ → ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ R in atTop,
    ∀ T, |avg γ R (Δ T)| ≤ C * Real.exp (-c*R)

/-- A finite set of labels in a relative window, with cardinality at least Z_R.
The two different asymptotic counting estimates needed for this are
separated below. -/
def LargeSamples (γ F : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1/2 → ∀ᶠ R in atTop, ∃ s : Finset ℕ,
    mass γ R ≤ (s.card : ℝ) ∧ ∀ j ∈ s,
      |γ j - R| ≤ ε*R ∧ Real.exp (-ε*R) ≤ |F j|

variable {γ F : ℕ → ℝ} {Δ : ℝ → ℕ → ℝ} {R : ℝ}

theorem weight_pos (γ : ℕ → ℝ) (R : ℝ) (j : ℕ) :
    0 < weight γ R j := Real.exp_pos _

theorem mass_pos (hw : Summable (weight γ R)) : 0 < mass γ R :=
  hw.tsum_pos (fun j => (weight_pos _ _ j).le) 0 (weight_pos _ _ _)

theorem pos_bounded (h : Bounded F) : Bounded (pos F) := by
  intro j
  rw [pos, abs_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans (h j)) (by norm_num)

theorem weighted_summable (hw : Summable (weight γ R)) (h : Bounded F) :
    Summable (fun j => weight γ R j * F j) := by
  apply (hw.mul_right (2 : ℝ)).of_norm_bounded
  intro j
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (weight_pos _ _ _)]
  exact mul_le_mul_of_nonneg_left (h j) (weight_pos _ _ _).le

theorem avg_pos_bounds (hw : Summable (weight γ R)) (h : Bounded F) :
    0 ≤ avg γ R (pos F) ∧ avg γ R (pos F) ≤ 2 := by
  have hm := mass_pos hw
  have hp := pos_bounded h
  constructor
  · exact div_nonneg (tsum_nonneg fun j =>
      mul_nonneg (weight_pos _ _ _).le (le_max_right (F j) 0)) hm.le
  · apply (div_le_iff₀ hm).mpr
    calc
      _ ≤ ∑' j, weight γ R j * 2 :=
        (weighted_summable hw hp).tsum_le_tsum
          (fun j => mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hp j))
            (weight_pos _ _ _).le) (hw.mul_right 2)
      _ = 2 * mass γ R := by rw [hw.tsum_mul_right, mul_comm]; rfl

theorem positivePart_bounds (hw : Summable (weight γ R))
    (hΔ : ∀ T, Bounded (Δ T)) : 0 ≤ positivePart γ Δ R ∧ positivePart γ Δ R ≤ 2 := by
  have h0 : ∀ T, 0 ≤ avg γ R (pos (Δ T)) := fun T => (avg_pos_bounds hw (hΔ T)).1
  have h2 : ∀ᶠ T in atTop, avg γ R (pos (Δ T)) ≤ 2 :=
    Eventually.of_forall fun T => (avg_pos_bounds hw (hΔ T)).2
  constructor
  · refine le_limsup_of_le (isBoundedUnder_of_eventually_le h2) ?_
    intro b hb
    obtain ⟨t, ht⟩ := hb.exists
    exact (h0 t).trans ht
  · exact limsup_le_of_le (isCoboundedUnder_le_of_le _ h0) h2

theorem tendsto_avg {ι : Type*} {l : Filter ι} {U : ι → ℕ → ℝ}
    (hw : Summable (weight γ R)) (hb : ∀ t, Bounded (U t))
    (h : ∀ j, Tendsto (fun t => U t j) l (𝓝 (F j))) :
    Tendsto (fun t => avg γ R (U t)) l (𝓝 (avg γ R F)) := by
  unfold avg
  refine (tendsto_tsum_of_dominated_convergence
    (f := fun t j => weight γ R j * U t j) (g := fun j => weight γ R j * F j)
    (hw.mul_right (2 : ℝ)) (fun j => (h j).const_mul _) ?_).div_const _
  refine Eventually.of_forall fun t j => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (weight_pos _ _ _)]
  exact mul_le_mul_of_nonneg_left (hb t j) (weight_pos _ _ _).le

theorem positivePart_eq_zero (hw : Summable (weight γ R))
    (hΔ : ∀ T, Bounded (Δ T)) (h : ∀ j, Tendsto (fun T => Δ T j) atTop (𝓝 0)) :
    positivePart γ Δ R = 0 := by
  have hp : ∀ j, Tendsto (fun T => pos (Δ T) j) atTop (𝓝 (0 : ℝ)) := by
    intro j
    simpa only [pos, max_self] using (h j).max (tendsto_const_nhds (x := (0 : ℝ)))
  have ht := tendsto_avg (F := fun _ => 0) (U := fun T => pos (Δ T)) hw
    (fun T => pos_bounded (hΔ T)) hp
  simpa [positivePart, avg] using ht.limsup_eq


/-- A limit on a single height subsequence is below the original limsup. -/
theorem avg_pos_le_positivePart {φ : ℕ → ℝ}
    (hw : Summable (weight γ R)) (hΔ : ∀ T, Bounded (Δ T))
    (hφ : Tendsto φ atTop atTop)
    (h : ∀ j, Tendsto (fun n => Δ (φ n) j) atTop (𝓝 (F j))) :
    avg γ R (pos F) ≤ positivePart γ Δ R := by
  have hp : ∀ j, Tendsto (fun n => pos (Δ (φ n)) j) atTop (𝓝 (pos F j)) :=
    fun j => (h j).max tendsto_const_nhds
  have ht := tendsto_avg (F := pos F) (U := fun n => pos (Δ (φ n))) hw
    (fun n => pos_bounded (hΔ (φ n))) hp
  refine le_limsup_of_le (isBoundedUnder_of_eventually_le
    (Eventually.of_forall fun T => (avg_pos_bounds hw (hΔ T)).2)) ?_
  intro b hb
  exact le_of_tendsto ht (hφ.eventually hb)

theorem avg_identity (hw : Summable (weight γ R)) (hb : Bounded F) :
    2 * avg γ R (pos F) = avg γ R (fun j => |F j|) + avg γ R F := by
  have ha : Bounded (fun j => |F j|) := fun j => by simpa using hb j
  have hs := weighted_summable hw hb
  have hs' := weighted_summable hw ha
  have hp := weighted_summable hw (pos_bounded hb)
  unfold avg
  rw [← add_div, ← mul_div_assoc, ← hp.tsum_mul_left, ← hs'.tsum_add hs]
  congr 1
  apply tsum_congr
  intro j
  rcases le_total (F j) 0 with hj | hj
  · rw [pos, max_eq_right hj, abs_of_nonpos hj]
    ring
  · rw [pos, max_eq_left hj, abs_of_nonneg hj]
    ring

/-- In the window |γⱼ−R|≤εR, ε≤1, the Gaussian is at least exp(−εR). -/
theorem weight_lower {ε : ℝ} {j : ℕ} (hR : 0 < R)
    (he : ε ≤ 1) (hj : |γ j - R| ≤ ε*R) :
    Real.exp (-ε*R) ≤ weight γ R j := by
  apply Real.exp_le_exp.mpr
  apply (le_div_iff₀ (by positivity : 0 < 2*R)).mpr
  have hsq : (γ j - R)^2 ≤ (ε*R)^2 := by
    rw [← sq_abs (γ j - R)]
    exact pow_le_pow_left₀ (abs_nonneg _) hj 2
  have hn := (abs_nonneg _).trans hj
  have hr : ε*R ≤ R := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hr hn]

theorem large_abs_avg (hw : Summable (weight γ R)) (hb : Bounded F)
    {ε : ℝ} (hR : 0 < R) (he : ε ≤ 1) {s : Finset ℕ} (hs : mass γ R ≤ s.card)
    (hl : ∀ j ∈ s, |γ j - R| ≤ ε*R ∧ Real.exp (-ε*R) ≤ |F j|) :
    Real.exp (-(2*ε)*R) ≤ avg γ R (fun j => |F j|) := by
  have ha : Bounded (fun j => |F j|) := fun j => by simpa using hb j
  apply (le_div_iff₀ (mass_pos hw)).mpr
  calc
    _ ≤ Real.exp (-(2*ε)*R) * s.card :=
      mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
    _ = ∑ _j ∈ s, Real.exp (-(2*ε)*R) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ j ∈ s, weight γ R j * |F j| := by
      apply Finset.sum_le_sum
      intro j hj
      rw [show -(2*ε)*R = -ε*R + -ε*R by ring, Real.exp_add]
      exact mul_le_mul (weight_lower hR he (hl j hj).1) (hl j hj).2
        (Real.exp_pos _).le (weight_pos _ _ _).le
    _ ≤ _ := (weighted_summable hw ha).sum_le_tsum s fun j _ =>
      mul_nonneg (weight_pos _ _ _).le (abs_nonneg _)


/-- Absorb a constant into an exponential gap. -/
theorem eventually_mul_exp_lt (C : ℝ) {a b : ℝ} (h : b < a) :
    ∀ᶠ R : ℝ in atTop, C * Real.exp (-a * R) < Real.exp (-b * R) := by
  filter_upwards [eventually_gt_atTop (C / (a-b))] with R hR
  have h₁ : C < R * (a - b) := (div_lt_iff₀ (sub_pos.mpr h)).mp hR
  have h₂ : C < Real.exp (R * (a-b)) :=
    lt_of_lt_of_le (by linarith) (Real.add_one_le_exp _)
  calc
    _ < Real.exp (R * (a-b)) * Real.exp (-a*R) :=
      mul_lt_mul_of_pos_right h₂ (Real.exp_pos _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- A subsequential discrepancy forces positive-part averages larger than
every fixed exponential for all sufficiently large centers. -/
theorem eventually_exp_lt_positivePart {φ : ℕ → ℝ}
    (hw : ∀ R : ℝ, 0 < R → Summable (weight γ R))
    (hΔ : ∀ T, Bounded (Δ T)) (hs : SignedEstimate γ Δ)
    (hφ : Tendsto φ atTop atTop)
    (h : ∀ j, Tendsto (fun n => Δ (φ n) j) atTop (𝓝 (F j)))
    (hl : LargeSamples γ F) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ R in atTop, Real.exp (-d*R) < positivePart γ Δ R := by
  obtain ⟨C, c, _, hc, hs⟩ := hs
  let ε : ℝ := min 1 (min c d) / 4
  have he : 0 < ε := by unfold ε; positivity
  have hem : ε < 1/2 := by
    unfold ε
    linarith [min_le_left (1 : ℝ) (min c d)]
  have hec : 2*ε < c := by
    unfold ε
    linarith [min_le_right (1 : ℝ) (min c d), min_le_left c d]
  have hed : 2*ε < d := by
    unfold ε
    linarith [min_le_right (1 : ℝ) (min c d), min_le_right c d]
  have hb : Bounded F := fun j =>
    le_of_tendsto (h j).abs (Eventually.of_forall fun n => hΔ (φ n) j)
  filter_upwards [hs, hl ε he hem, eventually_gt_atTop (0 : ℝ),
    eventually_mul_exp_lt (2*C) hec, eventually_mul_exp_lt 4 hed]
    with R hsig hlarge hR hsmall hgoal
  obtain ⟨s, hs₁, hs₂⟩ := hlarge
  have hwR := hw R hR
  have ht := tendsto_avg (F := F) (U := fun n => Δ (φ n)) hwR (fun n => hΔ (φ n)) h
  have hsg : |avg γ R F| ≤ C * Real.exp (-c*R) :=
    le_of_tendsto ht.abs (Eventually.of_forall fun n => hsig (φ n))
  have hlo := large_abs_avg hwR hb hR (show ε ≤ 1 by linarith) hs₁ hs₂
  have hcmp := avg_pos_le_positivePart hwR hΔ hφ h
  have hid := avg_identity hwR hb
  linarith only [hgoal, hsmall, hlo, hcmp, hid, (abs_le.mp hsg).1]

/-- The nonzero branch of (D). Positivity is retained explicitly because
the real logarithm in Lean takes the value zero at zero. -/
theorem positivePart_log_rate {φ : ℕ → ℝ}
    (hw : ∀ R : ℝ, 0 < R → Summable (weight γ R))
    (hΔ : ∀ T, Bounded (Δ T)) (hs : SignedEstimate γ Δ)
    (hφ : Tendsto φ atTop atTop)
    (h : ∀ j, Tendsto (fun n => Δ (φ n) j) atTop (𝓝 (F j)))
    (hl : LargeSamples γ F) :
    (∀ᶠ R in atTop, 0 < positivePart γ Δ R) ∧
      Tendsto (fun R => Real.log (positivePart γ Δ R) / R) atTop (𝓝 0) := by
  have hlow : ∀ d : ℝ, 0 < d →
      ∀ᶠ R in atTop, Real.exp (-d*R) < positivePart γ Δ R :=
    fun _ hd => eventually_exp_lt_positivePart hw hΔ hs hφ h hl hd
  have hp : ∀ᶠ R in atTop, 0 < positivePart γ Δ R :=
    (hlow 1 one_pos).mono fun _ hx => (Real.exp_pos _).trans hx
  refine ⟨hp, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro a ha
    filter_upwards [hlow (-a) (neg_pos.mpr ha), eventually_gt_atTop (0 : ℝ)]
      with R hR hpos
    have hlog := Real.log_lt_log (Real.exp_pos _) hR
    rw [Real.log_exp, neg_neg] at hlog
    exact (lt_div_iff₀ hpos).mpr hlog
  · intro b hb
    filter_upwards [hp, eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (Real.log 2 / b)]
      with R hR hpos hbig
    apply (div_lt_iff₀ hpos).mpr
    have htop := Real.log_le_log hR (positivePart_bounds (hw R hpos) hΔ).2
    exact htop.trans_lt (by rw [mul_comm]; exact (div_lt_iff₀ hb).mp hbig)


/-- On a discrepant sequence, exponential decay on even one cofinal
set of Gaussian centers is impossible. -/
theorem no_exponential_subsequence {φ : ℕ → ℝ}
    (hw : ∀ R : ℝ, 0 < R → Summable (weight γ R))
    (hΔ : ∀ T, Bounded (Δ T)) (hs : SignedEstimate γ Δ)
    (hφ : Tendsto φ atTop atTop)
    (h : ∀ j, Tendsto (fun n => Δ (φ n) j) atTop (𝓝 (F j)))
    (hl : LargeSamples γ F) (C : ℝ) {d : ℝ} (hd : 0 < d) :
    ¬ ∃ᶠ R in atTop, positivePart γ Δ R ≤ C * Real.exp (-d*R) := by
  intro hfreq
  have h₁ := eventually_exp_lt_positivePart hw hΔ hs hφ h hl (half_pos hd)
  have h₂ := eventually_mul_exp_lt C (half_lt_self hd)
  obtain ⟨R, hR, ha, hb⟩ := (hfreq.and_eventually (h₁.and h₂)).exists
  exact (not_lt_of_ge hR) (hb.trans ha)

/-- A quantitative counting input, together with the asymptotic upper
bound on Z_R, supplies the finite sets used in the argument. -/
theorem largeSamples_of_counts
    (hZ : ∃ K : ℝ, 0 < K ∧ ∀ᶠ R in atTop,
      mass γ R ≤ K * Real.sqrt R * Real.log R)
    (hN : ∀ ε : ℝ, 0 < ε → ε < 1/2 → ∃ k : ℝ, 0 < k ∧
      ∀ᶠ R in atTop, ∃ s : Finset ℕ, k * R * Real.log R ≤ s.card ∧
        ∀ j ∈ s, |γ j - R| ≤ ε*R ∧ Real.exp (-ε*R) ≤ |F j|) :
    LargeSamples γ F := by
  intro ε he hε
  obtain ⟨K, hK, hZ⟩ := hZ
  obtain ⟨k, hk, hN⟩ := hN ε he hε
  filter_upwards [hZ, hN, eventually_gt_atTop ((K/k)^2), eventually_gt_atTop (1:ℝ)]
    with R hZ hN hR hR'
  obtain ⟨s, hcard, hsample⟩ := hN
  have hn := Real.sqrt_nonneg R
  have ha := Real.sq_sqrt (show 0 ≤ R by linarith)
  have hb : K/k ≤ Real.sqrt R := by nlinarith
  have hc := (div_le_iff₀ hk).mp hb
  refine ⟨s, hZ.trans (le_trans ?_ hcard), hsample⟩
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg hR'.le)
  calc
    K * Real.sqrt R ≤ Real.sqrt R * k * Real.sqrt R :=
      mul_le_mul_of_nonneg_right hc hn
    _ = k * R := by nlinarith only [congrArg (fun t => k * t) ha]


section CompactLaws

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [FirstCountableTopology X]
  {P : ℝ → X} {Q : X} {G : X → ℕ → ℝ}

/-- Compactness produces a discrepancy on actual heights tending to infinity. -/
theorem bad_limit (h : ¬ Tendsto P atTop (𝓝 Q)) :
    ∃ (Z : X) (φ : ℕ → ℝ), Z ≠ Q ∧ Tendsto φ atTop atTop ∧
      Tendsto (P ∘ φ) atTop (𝓝 Z) := by
  obtain ⟨s, hs, hn⟩ := not_tendsto_iff_exists_frequently_notMem.mp h
  have hh : ∀ n : ℕ, ∃ T : ℝ, P T ∉ s ∧ (n : ℝ) ≤ T :=
    fun n => (hn.and_eventually (eventually_ge_atTop (n : ℝ))).exists
  choose T ht ht' using hh
  have hT : Tendsto T atTop atTop :=
    tendsto_atTop_mono ht' tendsto_natCast_atTop_atTop
  obtain ⟨Z, ψ, hψ, hz⟩ := CompactSpace.tendsto_subseq (P ∘ T)
  refine ⟨Z, T ∘ ψ, ?_, hT.comp hψ.tendsto_atTop, hz⟩
  rintro rfl
  obtain ⟨n, hn⟩ := (show ∀ᶠ n in atTop, ((P ∘ T) ∘ ψ) n ∈ s from hz hs).exists
  exact ht (ψ n) hn

/-- Dichotomy (D), formulated on an arbitrary compact first-countable law
space. In the application G takes a law to its differences from Q at each
sample. The large-sample condition is required only for laws other than Q. -/
theorem dichotomy
    (hw : ∀ R : ℝ, 0 < R → Summable (weight γ R))
    (hc : ∀ j, Continuous (fun Z => G Z j)) (hQ : ∀ j, G Q j = 0)
    (hb : ∀ Z, Bounded (G Z)) (hs : SignedEstimate γ (G ∘ P))
    (hl : ∀ Z, Z ≠ Q → LargeSamples γ (G Z)) :
    (Tendsto P atTop (𝓝 Q) ∧ ∀ R : ℝ, 0 < R → positivePart γ (G ∘ P) R = 0) ∨
    (¬ Tendsto P atTop (𝓝 Q)) ∧
      (∀ᶠ R in atTop, 0 < positivePart γ (G ∘ P) R) ∧
      Tendsto (fun R => Real.log (positivePart γ (G ∘ P) R) / R) atTop (𝓝 0) := by
  by_cases h : Tendsto P atTop (𝓝 Q)
  · refine Or.inl ⟨h, fun R hR => positivePart_eq_zero (hw R hR) (fun t => hb (P t)) ?_⟩
    intro j
    rw [← hQ j]
    exact ((hc j).tendsto Q).comp h
  · obtain ⟨Z, φ, hz, hφ, ht⟩ := bad_limit h
    exact Or.inr ⟨h, positivePart_log_rate hw (fun t => hb (P t)) hs hφ
      (fun j => ((hc j).tendsto Z).comp ht) (hl Z hz)⟩

theorem law_limit_iff_cofinal_bound
    (hw : ∀ R : ℝ, 0 < R → Summable (weight γ R))
    (hc : ∀ j, Continuous (fun Z => G Z j)) (hQ : ∀ j, G Q j = 0)
    (hb : ∀ Z, Bounded (G Z)) (hs : SignedEstimate γ (G ∘ P))
    (hl : ∀ Z, Z ≠ Q → LargeSamples γ (G Z)) :
    Tendsto P atTop (𝓝 Q) ↔ ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
      ∃ᶠ R in atTop, positivePart γ (G ∘ P) R ≤ C * Real.exp (-d*R) := by
  constructor
  · intro h
    rcases dichotomy hw hc hQ hb hs hl with ⟨_, hzero⟩ | ⟨hn, _⟩
    · refine ⟨1, 1, one_pos, one_pos, Eventually.frequently ?_⟩
      filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
      rw [hzero R hR, one_mul]
      exact (Real.exp_pos _).le
    · exact (hn h).elim
  · rintro ⟨C, d, _, hd, hfreq⟩
    by_contra h
    obtain ⟨Z, φ, hz, hφ, ht⟩ := bad_limit h
    exact no_exponential_subsequence hw (fun t => hb (P t)) hs hφ
      (fun j => ((hc j).tendsto Z).comp ht) (hl Z hz) C hd hfreq

end CompactLaws


/-- Deducing the large-label hypothesis directly from the prefix-count
small-value estimate on page 7. Only the left half-window is needed. -/
theorem largeSamples_of_density {N : ℝ → ℕ}
    (hm : ∀ R : ℝ, 0 < R → ∀ j : ℕ, j < N R ↔ γ j ≤ R)
    (hpos : ∀ᶠ R : ℝ in atTop, 0 < (N R : ℝ))
    (hZ : Tendsto (fun R => mass γ R / N R) atTop (𝓝 0))
    (hN : ∀ ε : ℝ, 0 < ε → ε < 1/2 →
      Tendsto (fun R => (N ((1-ε)*R) : ℝ) / N R) atTop (𝓝 (1-ε)))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ → Finset ℕ,
      Tendsto (fun R => ((B R).card : ℝ) / N R) atTop (𝓝 0) ∧
      ∀ R : ℝ, 0 < R → ∀ j : ℕ, γ j ≤ R → |F j| ≤ Real.exp (-ε * γ j) → j ∈ B R) :
    LargeSamples γ F := by
  intro ε he hem
  obtain ⟨B, hb, hmem⟩ := hsmall ε he
  have ht := ((hZ.add hb).add (hN ε he hem)).eventually
    (gt_mem_nhds (show 0 + 0 + (1 - ε) < 1 by linarith))
  filter_upwards [ht, hpos, eventually_gt_atTop (0:ℝ)] with R h hpos hR
  change mass γ R / N R + ((B R).card : ℝ) / N R +
    (N ((1-ε)*R) : ℝ) / N R < 1 at h
  rw [← add_div, ← add_div, div_lt_iff₀ hpos, one_mul] at h
  let A := Finset.range (N R)
  let D := Finset.range (N ((1-ε)*R))
  let s := A \ (B R ∪ D)
  refine ⟨s, ?_, ?_⟩
  · have hcover : A ⊆ s ∪ (B R ∪ D) := by
      intro j hj
      by_cases hj' : j ∈ B R ∪ D
      · exact Finset.mem_union_right _ hj'
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hj, hj'⟩)
    have hcard : A.card ≤ s.card + ((B R).card + D.card) :=
      (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add le_rfl (Finset.card_union_le _ _)))
    unfold A D at hcard
    rw [Finset.card_range, Finset.card_range] at hcard
    have hcast : (N R : ℝ) ≤ s.card + ((B R).card + (N ((1-ε)*R) : ℝ)) := by
      exact_mod_cast hcard
    linarith
  · intro j hj
    obtain ⟨ha, hd⟩ := Finset.mem_sdiff.mp hj
    have hu := (hm R hR j).mp (Finset.mem_range.mp ha)
    have ht' : 0 < (1-ε)*R := mul_pos (by linarith) hR
    have hlo : (1-ε)*R < γ j := by
      apply lt_of_not_ge
      intro hx
      exact hd (Finset.mem_union_right _ (Finset.mem_range.mpr ((hm _ ht' j).mpr hx)))
    constructor
    · rw [abs_of_nonpos (sub_nonpos.mpr hu)]
      linarith
    · have hbound : Real.exp (-ε * γ j) < |F j| := by
        apply lt_of_not_ge
        intro hx
        exact hd (Finset.mem_union_left _ (hmem R hR j hu hx))
      exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hu (neg_nonpos.mpr he.le))).trans
        hbound.le

end RiemannResearch.Analysis.MellinSamplePositive
