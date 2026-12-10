import RiemannResearch.Analysis.FMZCriticalSobolev

/-! # Logarithmically weighted FMZ phase tails

The phase-weighted endpoint and the explicit local energy bound of sections 3–4
of `FMZ_Sobolev_Endpoint.md` (Christian Noack, December 2026).
-/

noncomputable section

open Filter
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.FMZLogarithmicTail

open RiemannResearch.Fourier FMZCriticalSobolev

abbrev Lattice (d : ℕ) := Fin d → ℤ

/-! ## A squared logarithm on the actual phase frequency -/

def logFactor (t : ℝ) : ℝ := 1 + Real.log (1 + t)

def logTilt {d : ℕ} (a : Lattice d → ℂ) (u : Lattice d → ℝ)
    (k : Lattice d) : ℂ :=
  (logFactor (u k) : ℂ) * a k

def logEnergy {d : ℕ} (a : Lattice d → ℂ) (u : Lattice d → ℝ)
    (k : Lattice d) : ℝ :=
  energy a k * logFactor (u k) ^ 2

theorem one_le_logFactor {t : ℝ} (ht : 0 ≤ t) : 1 ≤ logFactor t := by
  unfold logFactor
  linarith [Real.log_nonneg (show 1 ≤ 1 + t by linarith)]

theorem norm_logTilt {d : ℕ} (a : Lattice d → ℂ) (u : Lattice d → ℝ)
    (k : Lattice d) (hk : 0 ≤ u k) :
    ‖logTilt a u k‖ = logFactor (u k) * ‖a k‖ := by
  rw [logTilt, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (zero_le_one.trans (one_le_logFactor hk))]

theorem energy_logTilt {d : ℕ} (a : Lattice d → ℂ) (u : Lattice d → ℝ)
    (k : Lattice d) (hk : 0 ≤ u k) :
    energy (logTilt a u) k = logEnergy a u k := by
  simp only [logEnergy, energy, norm_logTilt a u k hk]
  ring

theorem summable_energy_of_logEnergy {d : ℕ} (a : Lattice d → ℂ)
    (u : Lattice d → ℝ) (hu : ∀ k, 0 ≤ u k) (hE : Summable (logEnergy a u)) :
    Summable (energy a) := by
  apply hE.of_norm_bounded
  intro k
  have he : 0 ≤ energy a k := by unfold energy; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg he]
  have hf := one_le_logFactor (hu k)
  have hs : 1 ≤ logFactor (u k) ^ 2 := by
    nlinarith [sq_nonneg (logFactor (u k) - 1)]
  exact le_mul_of_one_le_right he hs

/-- Includes the critical radial log-tail theorem by taking u(k) = ‖k‖ and M = 1. -/
theorem tendsto_log_mul_phaseTail_of_logEnergy {d : ℕ}
    (a : Lattice d → ℂ) (u : Lattice d → ℝ) {M : ℝ} (hM : 0 < M)
    (hu : ∀ k, 0 ≤ u k) (hbound : ∀ k, u k ≤ M * ‖k‖)
    (hE : Summable (logEnergy a u)) :
    Tendsto (fun x : ℝ => x * Real.log (2 * x) * modeTail a u x) atTop (𝓝 0) := by
  classical
  let b := logTilt a u
  have hb : Summable (energy b) :=
    hE.congr fun k => (energy_logTilt a u k (hu k)).symm
  have ha := summable_norm_of_energy (summable_energy_of_logEnergy a u hu hE)
  have hab := summable_norm_of_energy hb
  have hr : Tendsto
      (fun x : ℝ => (x / M) * modeTail b (fun k => ‖k‖) (x / M)) atTop (𝓝 0) :=
    (tendsto_radius_mul_tail hb).comp (tendsto_id.atTop_div_const hM)
  have hmajor : Tendsto
      (fun x : ℝ => M * ((x / M) * modeTail b (fun k => ‖k‖) (x / M)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hr.const_mul M
  apply squeeze_zero' _ _ hmajor
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact mul_nonneg (mul_nonneg (by linarith) (Real.log_nonneg (by linarith)))
      (modeTail_nonneg a u x)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcompare : Real.log (2 * x) * modeTail a u x ≤
        modeTail b (fun k => ‖k‖) (x / M) := by
      unfold modeTail
      rw [← tsum_mul_left]
      apply ((modeTail_summable ha u x).mul_left (Real.log (2 * x))).tsum_le_tsum
        _ (modeTail_summable hab (fun k => ‖k‖) (x / M))
      intro k
      by_cases hk : x < u k
      · have hrad : x / M < ‖k‖ := (div_lt_iff₀ hM).2 (by
          simpa only [mul_comm M] using hk.trans_le (hbound k))
        have hlog : Real.log (2 * x) ≤ logFactor (u k) := by
          rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx0.ne']
          unfold logFactor
          linarith [Real.log_le_log hx0 (show x ≤ 1 + u k by linarith)]
        rw [if_pos hk, if_pos hrad]
        change Real.log (2 * x) * ‖a k‖ ≤ ‖logTilt a u k‖
        rw [norm_logTilt a u k (hu k)]
        exact mul_le_mul_of_nonneg_right hlog (norm_nonneg _)
      · simp only [if_neg hk, mul_zero]
        split_ifs <;> positivity
    calc
      x * Real.log (2 * x) * modeTail a u x =
          x * (Real.log (2 * x) * modeTail a u x) := by ring
      _ ≤ x * modeTail b (fun k => ‖k‖) (x / M) :=
        mul_le_mul_of_nonneg_left hcompare hx0.le
      _ = M * ((x / M) * modeTail b (fun k => ‖k‖) (x / M)) := by
        field_simp [hM.ne'] <;> ring

theorem tendsto_log_mul_radialTail_of_logEnergy {d : ℕ} (a : Lattice d → ℂ)
    (hE : Summable (logEnergy a (fun k => ‖k‖))) :
    Tendsto (fun x : ℝ => x * Real.log (2 * x) * modeTail a (fun k => ‖k‖) x)
      atTop (𝓝 0) :=
  tendsto_log_mul_phaseTail_of_logEnergy a (fun k => ‖k‖) (M := 1)
    (by norm_num) norm_nonneg (fun k => by simp) hE



/-- The explicit endpoint estimate uses only the energy above the phase cutoff. -/
theorem log_phase_tail_le_local_energy {d : ℕ}
    (a : Lattice d → ℂ) (u : Lattice d → ℝ) {M J : ℝ} (hM : 0 < M)
    (hu : ∀ k, 0 ≤ u k) (hbound : ∀ k, u k ≤ M * ‖k‖)
    (hE : Summable (logEnergy a u)) (hJ : 1 ≤ J) (hcut : 2 * M ≤ J) :
    J * Real.log (2 * J) * modeTail a u J ≤
      2 * M * Real.sqrt (2 * (5 : ℝ)^d) *
        Real.sqrt (∑' k, if J < u k then logEnergy a u k else 0) := by
  classical
  let x := J / M
  have hx : 2 ≤ x := (le_div_iff₀ hM).2 hcut
  let R := ⌊x⌋₊
  have hR : 1 ≤ R := Nat.le_floor (by norm_num; linarith)
  have hR0 : 0 < (R : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hR
  have hRx : (R : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxR : x ≤ 2 * (R : ℝ) := by
    have h := Nat.lt_floor_add_one x
    change x < (R : ℝ) + 1 at h
    have hh : (1 : ℝ) ≤ R := by exact_mod_cast hR
    linarith
  have hJR : J ≤ 2 * M * (R : ℝ) := by
    have h := (div_le_iff₀ hM).1 hxR
    linarith
  let E := logEnergy a u
  let H := ∑' k, if J < u k then E k else 0
  let C := 2 * (5 : ℝ)^d
  have he (k) : 0 ≤ E k := by dsimp [E, logEnergy, energy]; positivity
  have hH : 0 ≤ H := tsum_nonneg (fun k => by split_ifs <;> simp [he])
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hs : Summable (fun k => if J < u k then E k else 0) := by
    apply hE.of_norm_bounded
    intro k
    change ‖if J < u k then E k else 0‖ ≤ E k
    split_ifs <;> simp [Real.norm_eq_abs, abs_of_nonneg (he k), he]
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  have hlog0 : 0 ≤ Real.log (2 * J) := Real.log_nonneg (by linarith)
  have hlog (k) (hk : J < u k) : Real.log (2 * J) ≤ logFactor (u k) := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hJ0.ne']
    unfold logFactor
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.log_le_log hJ0 (show J ≤ 1 + u k by linarith)]
  have hmass : ((R : ℝ) * Real.log (2 * J)) * modeTail a u J ≤ Real.sqrt (H * C) := by
    unfold modeTail
    rw [← tsum_mul_left]
    apply Real.tsum_le_of_sum_le
    · intro k
      change 0 ≤ ((R : ℝ) * Real.log (2 * J)) * (if J < u k then ‖a k‖ else 0)
      split_ifs <;> positivity
    · intro s
      let t := s.filter (fun k => J < u k)
      have ht (k) (hk : k ∈ t) : J < u k := (Finset.mem_filter.mp hk).2
      rw [← Finset.mul_sum, ← Finset.sum_filter]
      change (R : ℝ) * Real.log (2 * J) * ∑ k ∈ t, ‖a k‖ ≤ _
      let b := logTilt a u
      have hlogsum : Real.log (2 * J) * (∑ k ∈ t, ‖a k‖) ≤ ∑ k ∈ t, ‖b k‖ := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro k hk
        rw [show ‖b k‖ = logFactor (u k) * ‖a k‖ from norm_logTilt a u k (hu k)]
        exact mul_le_mul_of_nonneg_right (hlog k (ht k hk)) (norm_nonneg _)
      have henergy : (∑ k ∈ t, E k) ≤ H := by
        calc
          _ = ∑ k ∈ t, if J < u k then E k else 0 :=
            Finset.sum_congr rfl fun k hk => (if_pos (ht k hk)).symm
          _ ≤ _ := hs.sum_le_tsum t (fun k _ => by split_ifs <;> simp [he])
      have hinv := inverse_weight_sum_le hR t (fun k hk => hRx.trans_lt
        ((div_lt_iff₀ hM).2 (by simpa [mul_comm] using (ht k hk).trans_le (hbound k))))
      have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul t (r := fun k => ‖b k‖)
        (f := E) (g := fun k => ((1 + ‖k‖)^(d+2))⁻¹)
        (fun k _ => he k) (fun k _ => by positivity) (fun k _ => by
          change ‖b k‖ ^ 2 ≤ logEnergy a u k * _
          rw [← energy_logTilt a u k (hu k)]
          dsimp only [energy, b]
          rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one])
      have hprod := hcs.trans (mul_le_mul henergy hinv
        (Finset.sum_nonneg (by intros; positivity)) hH)
      change _ ≤ H * (C / (R : ℝ)^2) at hprod
      rw [← mul_div_assoc] at hprod
      have hh := (le_div_iff₀ (sq_pos_of_pos hR0)).mp hprod
      have hnon : 0 ≤ (R : ℝ) * ∑ k ∈ t, ‖b k‖ :=
        mul_nonneg hR0.le (Finset.sum_nonneg fun k _ => norm_nonneg _)
      calc
        _ = (R : ℝ) * (Real.log (2 * J) * ∑ k ∈ t, ‖a k‖) := by ring
        _ ≤ (R : ℝ) * ∑ k ∈ t, ‖b k‖ := mul_le_mul_of_nonneg_left hlogsum hR0.le
        _ = Real.sqrt (((R : ℝ) * ∑ k ∈ t, ‖b k‖)^2) := (Real.sqrt_sq hnon).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by simpa only [mul_pow, mul_comm] using hh)
  calc
    _ ≤ (2 * M * (R : ℝ)) * Real.log (2 * J) * modeTail a u J :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJR hlog0) (modeTail_nonneg ..)
    _ = (2 * M) * (((R : ℝ) * Real.log (2 * J)) * modeTail a u J) := by ring
    _ ≤ (2 * M) * Real.sqrt (H * C) := mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = _ := by rw [Real.sqrt_mul hH]; dsimp [C, H, E]; ring

/-- Modes past the old FMZ cutoff already pay its full capped second-moment cost. -/
theorem split_cap_ge_phase_tail {ι : Type*} (a : ι → ℂ) (u : ι → ℝ)
    (ha : Summable (fun i => ‖a i‖)) (hu : ∀ i, 0 ≤ u i) {L : ℝ} (hL : 1 < L) :
    let U := L / (16 * Real.log L)
    L / 256 * modeTail a u U ≤
      (Real.log L)^2 / L * ∑' i, ‖a i‖ * (min (u i) U)^2 := by
  let U := L / (16 * Real.log L)
  have hl := Real.log_pos hL
  have hp := zero_lt_one.trans hL
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hid : (Real.log L)^2 / L * U^2 = L / 256 := by dsimp [U]; field_simp <;> ring
  have htail : U^2 * modeTail a u U ≤ ∑' i, ‖a i‖ * (min (u i) U)^2 := by
    unfold modeTail
    rw [← tsum_mul_left]
    apply ((modeTail_summable ha u U).mul_left (U^2)).tsum_le_tsum _
      (capped_second_summable ha hu hU)
    intro i
    by_cases h : U < u i
    · simp [h, min_eq_right h.le, mul_comm]
    · simp [h, mul_nonneg (norm_nonneg _) (sq_nonneg _)]
  change L / 256 * modeTail a u U ≤ _
  rw [← hid, mul_assoc]
  exact mul_le_mul_of_nonneg_left htail (by positivity)

/-- An explicit comparison height transfers a logarithmic tail obstruction
to the old split majorant, with the factor 1/16 from its crossover. -/
theorem logarithmic_tail_le_split_cap {ι : Type*} (a : ι → ℂ) (u : ι → ℝ)
    (ha : Summable (fun i => ‖a i‖)) (hu : ∀ i, 0 ≤ u i) {J : ℝ}
    (hJ : 1 ≤ J) (hlog : 1 ≤ Real.log (2 * J)) :
    let L := 16 * J * Real.log (2 * J)
    J * Real.log (2 * J) * modeTail a u J / 16 ≤
      (Real.log L)^2 / L * ∑' i, ‖a i‖ * (min (u i) (L / (16 * Real.log L)))^2 := by
  let L := 16 * J * Real.log (2 * J)
  have hJ0 : 0 ≤ J := zero_le_one.trans hJ
  have h2J : 2 * J ≤ L := by
    have hprod := mul_le_mul_of_nonneg_left hlog hJ0
    change 2 * J ≤ 16 * J * Real.log (2 * J)
    nlinarith only [hprod, hJ0]
  have hL : 1 < L := by linarith
  have hl := Real.log_pos hL
  have hcomp := Real.log_le_log (by linarith : 0 < 2 * J) h2J
  have hUJ : L / (16 * Real.log L) ≤ J := by
    apply (div_le_iff₀ (by positivity)).2
    change 16 * J * Real.log (2 * J) ≤ J * (16 * Real.log L)
    have hprod := mul_le_mul_of_nonneg_left hcomp hJ0
    linarith only [hprod]
  have hm : modeTail a u J ≤ modeTail a u (L / (16 * Real.log L)) := by
    apply (modeTail_summable ha u J).tsum_le_tsum _
      (modeTail_summable ha u (L / (16 * Real.log L)))
    intro i
    by_cases hi : J < u i
    · simp [hi, hUJ.trans_lt hi]
    · simp only [if_neg hi]; split_ifs <;> positivity
  calc
    _ = L / 256 * modeTail a u J := by dsimp [L]; ring
    _ ≤ L / 256 * modeTail a u (L / (16 * Real.log L)) :=
      mul_le_mul_of_nonneg_left hm (by linarith)
    _ ≤ _ := split_cap_ge_phase_tail a u ha hu hL

end RiemannResearch.Analysis.FMZLogarithmicTail
