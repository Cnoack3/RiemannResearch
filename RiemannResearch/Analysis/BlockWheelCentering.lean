import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import RiemannResearch.Analysis.PeriodicWeightedMean
import Lean.Elab.Tactic.Omega

/-! # Finite conditional centering on block and wheel cells

Source: user research program, PO-05 paper-295. The normalization
identity of a cell mean cancels the singleton centered term against
arbitrary cell-constant coefficients. This is only a finite identity;
it does not assert cancellation of higher mixed prime interactions.
-/

open scoped BigOperators

namespace RiemannResearch.Analysis.BlockWheelCentering

/-- Exact weighted centering against a cell-constant test. No positivity
or nonzero total weight is needed once the normalization is given. -/
theorem weighted_centered_sum {ι : Type*} (s : Finset ι) (w g : ι → ℝ)
    (m c : ℝ) (hm : (∑ i ∈ s, w i * g i) = m * (∑ i ∈ s, w i)) :
    (∑ i ∈ s, w i * (g i - m) * c) = 0 := by
  calc
    _ = (∑ i ∈ s, (w i * g i - m * w i)) * c := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = 0 := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hm, sub_self, zero_mul]

/-- The cellwise cancellation survives summation over any finite family
of cells, allowing a different constant test and mean on each cell. -/
theorem weighted_cells_centered_sum {κ ι : Type*} (K : Finset κ)
    (s : κ → Finset ι) (w g : κ → ι → ℝ) (m c : κ → ℝ)
    (hm : ∀ k ∈ K, (∑ i ∈ s k, w k i * g k i) = m k * (∑ i ∈ s k, w k i)) :
    (∑ k ∈ K, ∑ i ∈ s k, w k i * (g k i - m k) * c k) = 0 := by
  apply Finset.sum_eq_zero
  intro k hk
  exact weighted_centered_sum (s k) (w k) (g k) (m k) (c k) (hm k hk)

/--
info: 'RiemannResearch.Analysis.BlockWheelCentering.weighted_centered_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weighted_centered_sum

/--
info: 'RiemannResearch.Analysis.BlockWheelCentering.weighted_cells_centered_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weighted_cells_centered_sum


/-- Prefix calibration error for signed weighted blocks. Source: PO-05 paper-398. -/
def blockPrefixError (H E : ℕ → ℝ) (n : ℕ) : ℝ := PeriodicWeightedMean.partialSum (fun i => H i * E i) n
theorem block_calibration_identity (H E u : ℕ → ℝ) (M : ℕ) :
    (∑ i ∈ Finset.range (M+1), (H i*E i)*u i) = blockPrefixError H E (M+1)*u M + ∑ i ∈ Finset.range M, blockPrefixError H E (i+1)*(u i-u (i+1)) := by
  calc
    _ = blockPrefixError H E (M+1)*u (M+1) + ∑ i ∈ Finset.range (M+1), blockPrefixError H E (i+1)*(u i-u (i+1)) := by exact PeriodicWeightedMean.abel_identity (fun i => H i*E i) u (M+1)
    _ = _ := by rw [Finset.sum_range_succ]; ring
theorem block_calibration_bound (H E u : ℕ → ℝ) (M : ℕ) (B : ℝ)
    (hprefix : ∀ k ≤ M+1, |blockPrefixError H E k| ≤ B)
    (huM : 0 ≤ u M) (hdec : ∀ i < M, u (i+1) ≤ u i) :
    |∑ i ∈ Finset.range (M+1), (H i*E i)*u i| ≤ B*u 0 := by
  let w : ℕ → ℝ := fun i => u (min i M)
  have hw (i : ℕ) (hi : i < M+1) : w i = u i := by
    simp [w, min_eq_left (by omega : i ≤ M)]
  have hwn : 0 ≤ w (M+1) := by
    simpa [w, min_eq_right (Nat.le_succ M)] using huM
  have hwdec : ∀ i < M+1, w (i+1) ≤ w i := by
    intro i hi
    by_cases h : i < M
    · rw [hw i hi, hw (i+1) (by omega)]
      exact hdec i h
    · have e : i = M := by omega
      subst i
      simp [w, min_eq_right (Nat.le_succ M)]
  have hsum : (∑ i ∈ Finset.range (M+1), (H i*E i)*u i) = ∑ i ∈ Finset.range (M+1), (H i*E i)*w i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hw i (Finset.mem_range.mp hi)]
  have hb := PeriodicWeightedMean.abel_bound (fun i => H i*E i) w (M+1) B hprefix hwn hwdec
  rw [hsum, ← hw 0 (Nat.zero_lt_succ M)]
  exact hb

/-- info: 'RiemannResearch.Analysis.BlockWheelCentering.block_calibration_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms block_calibration_identity

/-- info: 'RiemannResearch.Analysis.BlockWheelCentering.block_calibration_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms block_calibration_bound

/-- Finite weighted nested refinement defect. Singleton terms vanish by
the exact tower normalization; every signed higher subset remains.
Source: PO-05 paper-483. -/
theorem weighted_refinement_defect {ι κ : Type*} [DecidableEq κ]
    (s : Finset ι) (D : Finset κ) (w : ι → ℝ) (mu : κ → ℝ)
    (δ : ι → κ → ℝ)
    (hc : ∀ d ∈ D, (∑ i ∈ s, w i * δ i d) = 0) :
    (∑ i ∈ s, w i * (∏ d ∈ D, (mu d + δ i d))) -
      (∑ i ∈ s, w i) * (∏ d ∈ D, mu d) =
      ∑ A ∈ D.powerset.filter (fun A => 2 ≤ A.card),
        (∏ d ∈ D \ A, mu d) * (∑ i ∈ s, w i * (∏ d ∈ A, δ i d)) := by
  let F : Finset κ → ℝ := fun A =>
    (∏ d ∈ D \ A, mu d) * (∑ i ∈ s, w i * (∏ d ∈ A, δ i d))
  have hexp : (∑ i ∈ s, w i * (∏ d ∈ D, (mu d + δ i d))) =
      ∑ A ∈ D.powerset, F A := by
    calc
      _ = ∑ i ∈ s, ∑ A ∈ D.powerset,
          w i * ((∏ d ∈ A, δ i d) * (∏ d ∈ D \ A, mu d)) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hprod : (∏ d ∈ D, (mu d + δ i d)) =
            ∏ d ∈ D, (δ i d + mu d) := by
          apply Finset.prod_congr rfl
          intro d hd
          exact add_comm _ _
        rw [hprod, Finset.prod_add, Finset.mul_sum]
      _ = ∑ A ∈ D.powerset, ∑ i ∈ s,
          w i * ((∏ d ∈ A, δ i d) * (∏ d ∈ D \ A, mu d)) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro A hA
        dsimp [F]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
  have he : F ∅ = (∑ i ∈ s, w i) * (∏ d ∈ D, mu d) := by
    simp [F, mul_comm]
  have hlarge : (∑ A ∈ D.powerset.filter (fun A => 2 ≤ A.card), F A) =
      ∑ A ∈ D.powerset.erase ∅, F A := by
    apply Finset.sum_subset
    · intro A hA
      rw [Finset.mem_filter] at hA
      apply Finset.mem_erase.mpr
      refine ⟨?_, hA.1⟩
      intro h
      subst A
      simpa using hA.2
    · intro A hA hnot
      have hnz : A.card ≠ 0 := fun h0 =>
        (Finset.mem_erase.mp hA).1 (Finset.card_eq_zero.mp h0)
      have hlt : ¬ 2 ≤ A.card := fun h2 =>
        hnot (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hA).2, h2⟩)
      have hone : A.card = 1 := by omega
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hone
      have ha : a ∈ D := (Finset.mem_powerset.mp
        ((Finset.mem_erase.mp hA).2)) (by simp)
      simp [F, hc a ha]
  have hsum := Finset.sum_erase_add D.powerset F (Finset.empty_mem_powerset D)
  rw [← hlarge, he] at hsum
  change _ = ∑ A ∈ D.powerset.filter (fun A => 2 ≤ A.card), F A
  rw [hexp, ← hsum]
  ring

/-- info: 'RiemannResearch.Analysis.BlockWheelCentering.weighted_refinement_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weighted_refinement_defect

/-- Exact signed rank-prefix discrepancy for a calibrated good cell.
Source: PO-05 paper-1224. The scalar calibration equations are hypotheses. -/
theorem rank_prefix_defect
    (A B S j N l lN i iN L e0 e0N e eN s sN : ℝ)
    (hN : N ≠ 0)
    (hc : A * j = S * l + e0)
    (hcN : A * N = S * lN + e0N)
    (hs : B * s = S * i + e)
    (hsN : B * sN = S * iN + eN) :
    B * (s - j / N * sN) =
      S * ((i - l * L) - j / N * (iN - lN * L)) +
        (e - L * e0) - j / N * (eN - L * e0N) := by
  have h1 : B * s - A * j * L = S * (i - l * L) + e - L * e0 := by
    rw [hs, hc]
    ring
  have h2 : B * sN - A * N * L = S * (iN - lN * L) + eN - L * e0N := by
    rw [hsN, hcN]
    ring
  calc
    B * (s - j / N * sN) = (B * s - A * j * L) - j / N * (B * sN - A * N * L) := by
      field_simp [hN] <;> ring
    _ = _ := by rw [h1, h2]; ring

/-- info: 'RiemannResearch.Analysis.BlockWheelCentering.rank_prefix_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rank_prefix_defect

/-- Exact signed rank-to-physical alignment defect for calibrated good cells.
Source: PO-05 paper-1307. Only two scalar count equations are assumed. -/
theorem rank_alignment_defect
    (A S j N H u e eN : ℝ) (hS : S ≠ 0) (hN : N ≠ 0)
    (hp : A * j = S * u + e) (hfull : A * N = S * H + eN) :
    u - j / N * H = (j / N * eN - e) / S := by
  have h1 : S * u = A * j - e := by rw [hp]; ring
  have h2 : S * H = A * N - eN := by rw [hfull]; ring
  apply (eq_div_iff hS).2
  calc
    (u - j / N * H) * S = S * u - (j / N) * (S * H) := by ring
    _ = _ := by rw [h1, h2]; field_simp [hN] <;> ring

/-- info: 'RiemannResearch.Analysis.BlockWheelCentering.rank_alignment_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rank_alignment_defect

/-- Exact signed comparison of parent and refined cell means (PO-05 paper-1389).
All four calibration equalities are assumptions, without dividing by counts. -/
theorem refined_mean_defect
    (A B S S' H L N N' m m' e0 e0' e1 e1' : ℝ)
    (hc : A * N = S * H + e0)
    (hc' : A * N' = S' * H + e0')
    (hs : B * N * m = S * H * L + e1)
    (hs' : B * N' * m' = S' * H * L + e1') :
    B * N * N' * (m' - m) =
      N * (e1' - L * e0') - N' * (e1 - L * e0) := by
  have h : B * N * m - A * N * L = e1 - L * e0 := by
    rw [hs, hc]
    ring
  have h' : B * N' * m' - A * N' * L = e1' - L * e0' := by
    rw [hs', hc']
    ring
  calc
    _ = N * (B * N' * m' - A * N' * L) -
        N' * (B * N * m - A * N * L) := by ring
    _ = _ := by rw [h', h]

/-- info: 'RiemannResearch.Analysis.BlockWheelCentering.refined_mean_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms refined_mean_defect

/-- PO-05, paper-1458. Signed centering defect with arbitrary subcell phases. -/
theorem phase_weighted_defect {ι R : Type*} [CommRing R]
    (s : Finset ι) (A H L M : R)
    (N S lam W e0 e1 phase : ι → R)
    (hc : ∀ a ∈ s, A * N a = S a * H + e0 a)
    (hs : ∀ a ∈ s, W a = lam a * S a * H * L + e1 a) :
    A * (∑ a ∈ s, phase a * (W a - N a * M)) =
      H * (∑ a ∈ s, phase a * S a * (A * lam a * L - M)) +
        ∑ a ∈ s, phase a * (A * e1 a - M * e0 a) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  calc
    _ = phase a * (A * W a - (A * N a) * M) := by ring
    _ = _ := by rw [hs a ha, hc a ha]; ring

/-- info: 'RiemannResearch.Analysis.BlockWheelCentering.phase_weighted_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phase_weighted_defect

end RiemannResearch.Analysis.BlockWheelCentering
