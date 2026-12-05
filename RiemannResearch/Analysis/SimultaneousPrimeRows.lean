import RiemannResearch.Analysis.ReflectedPassagePrimeRows
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Order.Filter.Finite

/-!
# Simultaneous positive phases on a prime row

Fix a finite prefix of zero ordinates. Cover the compact closure of their
joint sine and cosine orbit with balls centered at finitely many orbit
points reached at positive times. Subtracting one of these times from the
logarithm of the top prime aligns every coordinate. For each candidate
time t, the row at fraction exp(−t) of the array approximates the shifted
logarithm uniformly over its cells by the indexed prime theorem in
`ReflectedPassagePrimeRows`. All estimates may depend on the prefix.
No independence or rational independence of ordinates is required.

The finite cover argument is the compactness mechanism underlying almost
periodicity of finite trigonometric sums. It uses the open-cover property
directly, without a quantitative recurrence estimate.
-/

noncomputable section
open Filter
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray

private theorem cos_sub_lower {a b : ℝ}
    (hc : |Real.cos a - Real.cos b| < 1 / 2)
    (hs : |Real.sin a - Real.sin b| < 1 / 2) :
    (2 / 3 : ℝ) ≤ Real.cos (a - b) := by
  have sq (x : ℝ) (hx : |x| < 1 / 2) : x^2 < 1 / 4 := by
    obtain ⟨hl,hu⟩ := abs_lt.mp hx
    nlinarith only [mul_pos (show 0 < 1/2 + x by linarith) (show 0 < 1/2 - x by linarith)]
  rw [Real.cos_sub]
  nlinarith only [sq _ hc, sq _ hs, Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]

/-- One of finitely many positive shifts synchronizes any finite family of
real frequencies. The family may include repeated or zero frequencies. -/
theorem finite_phase_shifts {ι : Type*} [Fintype ι] (γ : ι → ℝ) :
    ∃ S : Finset ℝ, (∀ t ∈ S, 0 < t) ∧
      ∀ x : ℝ, 0 < x → ∃ t ∈ S, ∀ i : ι, (2 / 3 : ℝ) ≤ Real.cos (γ i * (x - t)) := by
  classical
  let X := (ι × Bool) → ↥(Set.Icc (-1 : ℝ) 1)
  let v : ℝ → X := fun x ib =>
    if ib.2 then ⟨Real.cos (γ ib.1 * x), abs_le.mp (Real.abs_cos_le_one _)⟩
    else ⟨Real.sin (γ ib.1 * x), abs_le.mp (Real.abs_sin_le_one _)⟩
  let P := ↥(Set.Ioi (0 : ℝ))
  let A : Set X := Set.range (fun t : P => v (t:ℝ))
  let U : P → Set X := fun t => Metric.ball (v (t:ℝ)) (1 / 2)
  have hc : IsCompact (closure A) := isClosed_closure.isCompact
  have hcover : closure A ⊆ ⋃ t : P, U t := by
    intro z hz
    obtain ⟨_, ⟨t,rfl⟩, ht⟩ := Metric.mem_closure_iff.mp hz (1 / 2) (by norm_num)
    exact Set.mem_iUnion.mpr ⟨t, ht⟩
  obtain ⟨S,hS⟩ := hc.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hcover
  refine ⟨S.image (fun t : P => (t:ℝ)), ?_, ?_⟩
  · intro t ht
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ht
    exact a.property
  intro x hx
  have hxin : v x ∈ A := ⟨⟨x,hx⟩, rfl⟩
  obtain ⟨t,ht,hd⟩ := Set.mem_iUnion₂.mp (hS (subset_closure hxin))
  refine ⟨t.val, Finset.mem_image.mpr ⟨t,ht,rfl⟩, ?_⟩
  intro i
  change dist (v x) (v (t:ℝ)) < 1 / 2 at hd
  have hcoord (b : Bool) : dist (v x (i,b)) (v (t:ℝ) (i,b)) < (1 / 2:ℝ) :=
    (dist_le_pi_dist _ _ _).trans_lt hd
  have hcos := hcoord true
  have hsin := hcoord false
  change |Real.cos (γ i * x) - Real.cos (γ i * (t:ℝ))| < (1 / 2:ℝ) at hcos
  change |Real.sin (γ i * x) - Real.sin (γ i * (t:ℝ))| < (1 / 2:ℝ) at hsin
  rw [mul_sub]
  exact cos_sub_lower hcos hsin

/-- Finite time shifts for the actual prefix through H. -/
theorem finite_prefix_shifts (H : ℝ) :
    ∃ S : Finset ℝ, (∀ t ∈ S, 0 < t) ∧ ∀ x : ℝ, 0 < x → ∃ t ∈ S,
      ∀ ρ ∈ ActualZeroOrdinate.cutoff H, (2 / 3:ℝ) ≤ Real.cos (ρ.im * (x-t)) := by
  classical
  obtain ⟨S,hpos,hS⟩ := finite_phase_shifts (fun ρ : ↥(ActualZeroOrdinate.cutoff H) => ρ.val.im)
  refine ⟨S,hpos,fun x hx => ?_⟩
  obtain ⟨t,ht,ha⟩ := hS x hx
  exact ⟨t,ht,fun ρ hρ => ha ⟨ρ,hρ⟩⟩

/-- For a prescribed positive backward log shift, a complete row
approximates the shifted log uniformly. -/
theorem shifted_row_candidate {t ε : ℝ} (ht : 0 < t) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ j : Fin n, ∀ r < 3 * n^3,
      |logCell (n^3) j r - (logCell (n^3) n 0 - t)| ≤ ε := by
  let c := Real.exp (-t)
  have hc : 0 < c := Real.exp_pos _
  have hc1 : c < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have hlim (b : ℕ) : Tendsto (fun n : ℕ =>
      logCell (n^3) (⌊c * (n : ℝ)⌋₊ + b) 0 - logCell (n^3) n 0) atTop (𝓝 (-t)) := by
    have h := row_log_shift c hc b
    rwa [show Real.log c = -t from Real.log_exp _] at h
  filter_upwards [(hlim 0).eventually (eventually_gt_nhds (show -t - ε < -t by linarith)),
    (hlim 1).eventually (eventually_lt_nhds (show -t < -t + ε by linarith)),
    eventually_gt_atTop (0 : ℕ)] with n hl hh hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let j := ⌊c * (n : ℝ)⌋₊
  have hj : j < n := (Nat.floor_lt (mul_nonneg hc.le hn'.le)).mpr
    (by simpa only [one_mul] using mul_lt_mul_of_pos_right hc1 hn')
  refine ⟨⟨j,hj⟩,?_⟩
  intro r hr
  change -t - ε < logCell (n^3) j 0 - logCell (n^3) n 0 at hl
  change logCell (n^3) (j+1) 0 - logCell (n^3) n 0 < -t + ε at hh
  obtain ⟨hl',hh'⟩ := logCell_interval (n^3) j r hr
  change |logCell (n^3) j r - (logCell (n^3) n 0 - t)| ≤ ε
  rw [abs_le]
  constructor <;> linarith only [hl,hh,hl',hh']

/-- A uniformly small log error preserves the margin for every ordinate in
the fixed prefix. -/
theorem prefix_cos_lower {H u v : ℝ}
    (herr : |u - v| ≤ (1/6 : ℝ) / (|H|+1))
    (ha : ∀ ρ ∈ ActualZeroOrdinate.cutoff H, (2/3 : ℝ) ≤ Real.cos (ρ.im * v)) :
    ∀ ρ ∈ ActualZeroOrdinate.cutoff H, (1/2 : ℝ) ≤ Real.cos (ρ.im * u) := by
  have hpos : 0 < |H|+1 := by positivity
  intro ρ hρ
  obtain ⟨_,hg,hh⟩ := ActualZeroOrdinate.mem_cutoff.mp hρ
  have hdiff : |ρ.im * u - ρ.im * v| ≤ 1/6 := by
    rw [← mul_sub,abs_mul,abs_of_pos hg]
    calc
      _ ≤ (|H|+1)*|u-v| := mul_le_mul_of_nonneg_right
        (by linarith only [hh, le_abs_self H]) (abs_nonneg _)
      _ ≤ 1/6 := by rw [mul_comm]; exact (le_div_iff₀ hpos).mp herr
  have hcos := (abs_le.mp ((Real.abs_cos_sub_cos_le _ _).trans hdiff)).1
  linarith only [hcos, ha ρ hρ]

/-- All zeros through a fixed cutoff have cosine at least 1/2 on the
same whole row. Its logarithmic distance from the first omitted prime
stays bounded by a constant depending only on the cutoff. -/
theorem simultaneousPrefixRow (H : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∃ j : Fin n, ∀ r < 3 * n^3,
      logCell (n^3) n 0 - C ≤ logCell (n^3) j r ∧
      ∀ ρ ∈ ActualZeroOrdinate.cutoff H, (1/2 : ℝ) ≤ Real.cos (ρ.im * logCell (n^3) j r) := by
  classical
  obtain ⟨S,hpos,hS⟩ := finite_prefix_shifts H
  let ε := (1/6 : ℝ) / (|H|+1)
  have he : 0 < ε := by unfold ε; positivity
  have hsum : 0 ≤ ∑ t ∈ S, t := Finset.sum_nonneg (fun t ht => (hpos t ht).le)
  refine ⟨(∑ t ∈ S, t) + ε, add_nonneg hsum he.le,?_⟩
  have hrows : ∀ᶠ n : ℕ in atTop, ∀ t ∈ S, ∃ j : Fin n, ∀ r < 3 * n^3,
      |logCell (n^3) j r - (logCell (n^3) n 0 - t)| ≤ ε :=
    (eventually_all_finset S).mpr (fun t ht => shifted_row_candidate (hpos t ht) he)
  filter_upwards [hrows, reflectedTopLog_tendsto_atTop.eventually_gt_atTop 0] with n hr htop
  obtain ⟨t,ht,ha⟩ := hS _ htop
  obtain ⟨j,hj⟩ := hr t ht
  have ht' : t ≤ ∑ s ∈ S, s :=
    Finset.single_le_sum (f := fun s : ℝ => s) (fun s hs => (hpos s hs).le) ht
  refine ⟨j,fun r h => ⟨?_,prefix_cos_lower (hj r h) ha⟩⟩
  linarith only [(abs_le.mp (hj r h)).1, ht']

#print axioms finite_phase_shifts
#print axioms simultaneousPrefixRow

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
