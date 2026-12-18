import RiemannResearch.Analysis.PrimeSpectrumHeight
import RiemannResearch.Analysis.PrimeWordSampling
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Signed comparisons for shift two

Sources: the RH editions of the prime deletion, signed Haar, logarithmic
sampling, and parity manuscripts, p. i. The finite equalities retain the two
linear marginals. The limit arguments start with the two signed expansions.
-/
noncomputable section
open Filter
open scoped BigOperators Topology ArithmeticFunction
namespace RiemannResearch.Analysis.PrimeWordSampling

theorem centered_exact {ι : Type*} (I : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ I, a i * b i) =
      I.card + (∑ i ∈ I, (a i - 1) * (b i - 1)) +
      (∑ i ∈ I, (a i - 1)) + ∑ i ∈ I, (b i - 1) := by
  have hc : (I.card : ℝ) = ∑ _i ∈ I, (1 : ℝ) := by simp
  rw [hc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Arbitrary shift and asymmetric endpoint errors. -/
theorem centered_shift (I : Finset ℕ) (k : ℕ) (x a b : ℝ)
    (ha : |(∑ i ∈ I, ((Λ i : ℝ) - 1))| ≤ a)
    (hb : |(∑ i ∈ I, ((Λ (i + k) : ℝ) - 1))| ≤ b) :
    |(∑ i ∈ I, (Λ i : ℝ) * Λ (i + k)) - x -
      (∑ i ∈ I, ((Λ i : ℝ) - 1) * ((Λ (i + k) : ℝ) - 1))| ≤
      |(I.card : ℝ) - x| + a + b := by
  rw [centered_exact I (fun i => (Λ i : ℝ)) (fun i => (Λ (i + k) : ℝ))]
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith [neg_le_abs ((I.card : ℝ) - x)],
    by linarith [le_abs_self ((I.card : ℝ) - x)]⟩

/-- A strict margin means a fixed positive excess on a cofinal sequence.
This form also works when the signed remainders are unbounded. -/
def margin {ι : Type*} [Preorder ι] (D : ℝ) (R : ι → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ x in atTop, δ ≤ D + R x

private theorem margin_transfer {ι : Type*} [Preorder ι] {D S : ℝ} {R E : ι → ℝ}
    (h : Tendsto (fun x => (D + R x) - (S + E x)) atTop (𝓝 0))
    (hm : margin D R) : margin S E := by
  obtain ⟨δ, hp, hf⟩ := hm
  refine ⟨δ / 2, half_pos hp, ?_⟩
  exact (hf.and_eventually (h.eventually (gt_mem_nhds (half_pos hp)))).mono
    (fun x hx => by
      have ht : D + R x - (S + E x) < δ / 2 := hx.2
      linarith [hx.1])

theorem signed_transfer {ι : Type*} [Preorder ι] {D S : ℝ} {R E C : ι → ℝ}
    (hR : Tendsto (fun x => C x - (D + R x)) atTop (𝓝 0))
    (hE : Tendsto (fun x => C x - (S + E x)) atTop (𝓝 0)) :
    Tendsto (fun x => R x - E x) atTop (𝓝 (S - D)) ∧ (margin D R ↔ margin S E) := by
  have hh : Tendsto (fun x => (D + R x) - (S + E x)) atTop (𝓝 0) := by
    convert hE.sub hR using 2
    · ring
    · ring
  constructor
  · convert hh.add (tendsto_const_nhds (x := S - D)) using 2
    · ring
    · ring
  · exact ⟨margin_transfer hh, margin_transfer (by simpa only [neg_sub, neg_zero] using hh.neg)⟩



/-- One constant for every schedule, including singleton windows. The
right side uses only the zero statistic and never tests primality. -/
theorem twins_iff_windows (rh : RiemannHypothesis) :
    ∃ A : ℝ, 0 < A ∧ ∀ w : ℕ → ℕ, Twins ↔
    ∃ᶠ N : ℕ in atTop, ∃ n : ℕ, N ≤ n ∧ n ≤ N + w N ∧
      let X : ℝ := ((N + w N + 2 : ℕ) : ℝ)
      3 / 4 < min (spectralScore (A * X * Real.log X) n)
        (spectralScore (A * X * Real.log X) (n + 2)) := by
  obtain ⟨A, hA, he⟩ := uniform_score rh
  refine ⟨A, hA, fun w => ?_⟩
  let X (N : ℕ) : ℝ := ((N + w N + 2 : ℕ) : ℝ)
  have hx : Tendsto X atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.cast_le.mpr (show n ≤ n + w n + 2 by omega))
      tendsto_natCast_atTop_atTop
  have htest : ∀ᶠ N : ℕ in atTop, ∀ n, N ≤ n → n ≤ N + w N →
      (3 / 4 < min (spectralScore (A * X N * Real.log (X N)) n)
        (spectralScore (A * X N * Real.log (X N)) (n + 2)) ↔ n.Prime ∧ (n + 2).Prime) := by
    filter_upwards [hx.eventually he, eventually_ge_atTop 2] with N hN hn n hl hu
    have hb (m : ℕ) (h1 : 1 < m) (h2 : m ≤ N + w N + 2) :=
      decode h1 ((hN m h1 (Nat.cast_le.mpr h2)).trans_lt (by norm_num : (1:ℝ)/8 < 1/4))
    rw [lt_min_iff, hb n (by omega) (by omega), hb (n + 2) (by omega) (by omega)]
  constructor
  · intro h
    apply frequently_atTop.mpr
    intro M
    obtain ⟨K, hk⟩ := eventually_atTop.1 htest
    obtain ⟨n, hn, hp⟩ := h (max K M)
    refine ⟨n, by omega, n, le_rfl, by omega, ?_⟩
    exact (hk n (by omega) n le_rfl (by omega)).mpr hp
  · intro h M
    obtain ⟨N, ⟨n, hl, hu, hv⟩, ht, hm⟩ := (h.and_eventually
      (htest.and (eventually_ge_atTop M))).exists
    exact ⟨n, hm.trans hl, (ht n hl hu).mp hv⟩

/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.centered_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms centered_shift

/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.signed_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signed_transfer

/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.twins_iff_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twins_iff_windows

end RiemannResearch.Analysis.PrimeWordSampling
