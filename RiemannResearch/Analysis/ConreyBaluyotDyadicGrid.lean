import RiemannResearch.Analysis.ConreyBaluyotTransitionMoment
import RiemannResearch.Analysis.ConreyBaluyotTransitionTwists

/-!
# Actual mollified moments on a two-dimensional dyadic grid

Baluyot, *On the Zeros of Riemann's Zeta-function* (2017), Theorem 1.2.2
and §3.6, supplies a coupled moment for each fixed length below four
sevenths. This reduction uses only dyadic upper heights and integer strikes
in the shrinking transition strip. The moment need not be monotone in its
evaluation line: rounding is performed in the exact zero-excess inequality.
https://hdl.handle.net/1802/32855
-/

noncomputable section
open Set Filter
open scoped Topology
namespace RiemannResearch.Analysis.ConreyBaluyot
open ActualZeroOrdinate

/-- Tests at U = 2^j, y = (U/2)^θ and σ = 1/2 + k/log U. -/
def GridTransitionMoment (θ ε A : ℝ) : Prop :=
  ∃ C H : ℝ, 0 ≤ C ∧ 1 < H ∧ ∀ j : ℕ, let U := (2 : ℝ) ^ j;
    2 * H ≤ U → ∀ k : ℕ, A < (k : ℝ) →
      (4 / 3 - 2 * θ) * (k : ℝ) < 2 * Real.log (Real.log U) →
      (k : ℝ) ≤ Real.log U / 2 →
      let σ := 1 / 2 + (k : ℝ) / Real.log U;
      mollifiedSecondMoment σ ((U / 2) ^ θ) ε σ (U / 2) U ≤
        U / 2 + C * (U / 2) ^ (1 - 2 * θ * (σ - 1 / 2))

private theorem exists_grid_excess {θ ε A : ℝ} (hθ : 0 < θ) (hθhi : θ < 2 / 3)
    (hε : 0 ≤ ε) (hm : GridTransitionMoment θ ε A) :
    ∃ D H : ℝ, 0 ≤ D ∧ 1 < H ∧ ∀ T : ℝ, 2 * H ≤ T → (∃ j : ℕ, T = (2 : ℝ) ^ j) →
      ∀ k : ℕ, max A (2 / θ) < (k : ℝ) → (4 / 3 - 2 * θ) * (k : ℝ) < 2 * Real.log (Real.log T) →
        (k : ℝ) ≤ Real.log T / 2 →
        rightLogExcessWindow (T / 2) T (1 / 2 + (k : ℝ) / Real.log T)
          ≤ D * T * Real.exp (-(2 * θ) * (k : ℝ)) := by
  obtain ⟨η, B, H₀, hη, _, hB, hH₀, hW⟩ :=
    exists_uniform_dyadic_logExcess_of_prescribed_line_moment hε hθ
  obtain ⟨C, H₁, hC, hH₁, hm⟩ := hm
  have hgap : 0 < 4 / 3 - 2 * θ := by linarith only [hθhi]
  have hlim : Tendsto (fun T : ℝ => Real.log (Real.log T) / Real.log T) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  obtain ⟨H₂, htail⟩ := eventually_atTop.1
    (hlim.eventually_lt_const (show 0 < (4 / 3 - 2 * θ) * η / 2 by positivity))
  let H := max (max H₀ H₁) H₂
  have hH0 : H₀ ≤ H := (le_max_left _ _).trans (le_max_left _ _)
  have hH1 : H₁ ≤ H := (le_max_right _ _).trans (le_max_left _ _)
  have hH2 : H₂ ≤ H := le_max_right _ _
  refine ⟨C / (4 * Real.pi) + 3 * B, H, by positivity, hH₁.trans_le hH1, ?_⟩
  intro T hT hdy k hfloor hkhi hkhalf
  obtain ⟨j, hj⟩ := hdy
  let σ := 1 / 2 + (k : ℝ) / Real.log T
  let S := T / 2
  have hS0 : H₀ ≤ S := by dsimp [S]; linarith only [hT, hH0]
  have hS2 : 2 ≤ S := hH₀.trans hS0
  have hs : 0 < S := by linarith only [hS2]
  have hST : S ≤ T := by dsimp [S] at hS2 ⊢; linarith only [hS2]
  have h2S : 2 * S = T := by dsimp [S]; ring
  have ht := hs.trans_le hST
  have hL : 0 < Real.log T := Real.log_pos (by linarith only [hST, hS2])
  have hLS : 0 < Real.log S := Real.log_pos (by linarith only [hS2])
  have hid : (σ - 1 / 2) * Real.log T = (k : ℝ) := by
    dsimp only [σ]
    field_simp [hL.ne']
    ring
  have hlo : max A (2 / θ) < (σ - 1 / 2) * Real.log T := by rwa [hid]
  have hhi : (4 / 3 - 2 * θ) * ((σ - 1 / 2) * Real.log T) < 2 * Real.log (Real.log T) := by
    rwa [hid]
  have hσ : σ ∈ Icc (1 / 2 : ℝ) 1 := by
    have hk : (k : ℝ) / Real.log T ≤ 1 / 2 := (div_le_iff₀ hL).2 (by linarith only [hkhalf])
    exact ⟨le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hL.le),
      by dsimp [σ]; linarith only [hk]⟩
  have hsmall := htail T (show H₂ ≤ T by linarith only [hH2, hH₁, hH1, hT])
  change Real.log (Real.log T) / Real.log T < (4 / 3 - 2 * θ) * η / 2 at hsmall
  have hsmall' := (div_lt_iff₀ hL).mp hsmall
  have hbound : (σ - 1 / 2) * Real.log T < η * Real.log T := by
    apply (mul_lt_mul_iff_right₀ hgap).mp
    linarith only [hhi, hsmall']
  have hση : σ ≤ 1 / 2 + η := by
    linarith only [(mul_lt_mul_iff_left₀ hL).mp hbound]
  have hlogs : Real.log T ≤ 2 * Real.log S := by
    rw [← h2S, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hs.ne']
    linarith only [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hS2]
  have hleft : 1 / Real.log (S ^ θ) ≤ (2 / θ) / Real.log T := by
    rw [Real.log_rpow hs]
    apply (div_le_div_iff₀ (mul_pos hθ hLS) hL).2
    calc
      _ = Real.log T := one_mul _
      _ ≤ 2 * Real.log S := hlogs
      _ = _ := by field_simp
  have hlow := (div_lt_iff₀ hL).2 ((le_max_right A (2 / θ)).trans_lt hlo)
  have hσlo : 1 / 2 + 1 / Real.log (S ^ θ) ≤ σ := by linarith only [hleft, hlow]
  let p := 1 - 2 * θ * (σ - 1 / 2)
  have hp : 1 / 3 ≤ p := by
    dsimp [p]
    have h := mul_le_mul_of_nonneg_left
      (show σ - 1 / 2 ≤ 1 / 2 by linarith only [hσ.2]) (show 0 ≤ 2 * θ by positivity)
    linarith only [h, hθhi]
  have hcost : Real.log T ≤ 3 * T ^ p := by
    rw [Real.rpow_def_of_pos ht]
    have h := Real.add_one_le_exp (Real.log T * p)
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr hp) hL.le]
  have hmj := hm j
  dsimp only at hmj
  rw [← hj] at hmj
  have hmoment := hmj (by linarith only [hH1, hT]) k
    ((le_max_left _ _).trans_lt hfloor) hkhi hkhalf
  have hweighted := hW S σ hS0 hσlo hση (C * S ^ p) (by simpa only [h2S] using hmoment)
  rw [h2S] at hweighted
  have hpow : T ^ p = T * Real.exp (-((2 * θ) * Real.log T) * (σ - 1 / 2)) := by
    dsimp [p]
    rw [show 1 - 2 * θ * (σ - 1 / 2) = 1 + (-(2 * θ) * (σ - 1 / 2)) by ring,
      Real.rpow_add ht, Real.rpow_one, Real.rpow_def_of_pos ht]
    congr 2
    ring
  calc
    _ ≤ (C * S ^ p) / (4 * Real.pi) + B * Real.log S := hweighted
    _ ≤ (C * T ^ p) / (4 * Real.pi) + B * (3 * T ^ p) :=
      add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hs.le hST ((by norm_num : (0 : ℝ) ≤ 1 / 3).trans hp)) hC)
        (by positivity))
        (mul_le_mul_of_nonneg_left ((Real.log_le_log hs hST).trans hcost) hB)
    _ = _ := by
      rw [hpow,
        show -((2 * θ) * Real.log T) * (σ - 1 / 2) = -(2 * θ) * (k : ℝ) by rw [← hid]; ring]
      ring

/-- Convert bounds for a selected family of dyadic-block excesses on integer
strikes into block counts on the same family. The one-unit count shift and
the downward rounding together cost at most exp(2a). -/
private theorem count_on_powers_of_grid_excess {a D H B : ℝ}
    (ha : 0 < a) (ha' : a ≤ 4 / 3) (hD : 0 ≤ D) (hH : 1 < H) (hB : 0 ≤ B)
    (hex : ∀ T : ℝ, 2 * H ≤ T → (∃ j : ℕ, T = (2 : ℝ) ^ j) → ∀ k : ℕ, B < (k : ℝ) →
      (4 / 3 - a) * (k : ℝ) < 2 * Real.log (Real.log T) → (k : ℝ) ≤ Real.log T / 2 →
      rightLogExcessWindow (T / 2) T (1 / 2 + (k : ℝ) / Real.log T)
        ≤ D * T * Real.exp (-a * (k : ℝ))) :
    ∃ K H' : ℝ, 0 ≤ K ∧ 1 < H' ∧
      ∀ T : ℝ, 2 * H' ≤ T → (∃ j : ℕ, T = (2 : ℝ) ^ j) → ∀ σ ∈ Icc (1 / 2 : ℝ) 1,
        rightInclusiveWindow (T / 2) T σ ≤ K * T ^ (1 - a * (σ - 1 / 2)) * Real.log T := by
  obtain ⟨F, J, hF, hJ, hout⟩ := exists_selberg_count_outside_transition (B + 2) ha.le ha'
  let K := max F (D * Real.exp (2 * a))
  refine ⟨K, max H J, hF.le.trans (le_max_left _ _), hH.trans_le (le_max_left _ _), ?_⟩
  intro T hT hdy σ hσ
  have hT₁ : 1 < T := by linarith only [hT, hH, le_max_left H J]
  have hT₀ := zero_lt_one.trans hT₁
  have hℓ := Real.log_pos hT₁
  let u := (σ - 1 / 2) * Real.log T
  have scale (c : ℝ) (hc : c ≤ K) :
      c * T ^ (1 - a * (σ - 1 / 2)) * Real.log T ≤ K * T ^ (1 - a * (σ - 1 / 2)) * Real.log T :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hT₀.le _)) hℓ.le
  by_cases out : u ≤ B + 2 ∨ 2 * Real.log (Real.log T) ≤ (4 / 3 - a) * u
  · have hwin : rightInclusiveWindow (T / 2) T σ ≤ rightInclusiveCount T σ := by
      rw [rightInclusiveWindow_eq_sub (show T / 2 ≤ T by linarith only [hT₀])]
      exact sub_le_self _ (rightInclusiveCount_nonneg _ _)
    exact hwin.trans ((hout T (by linarith only [hT, hJ, le_max_right H J]) σ hσ out).trans
      (scale F (le_max_left _ _)))
  have hulo : B + 2 < u := lt_of_not_ge (fun h => out (.inl h))
  have huhi : (4 / 3 - a) * u < 2 * Real.log (Real.log T) := lt_of_not_ge (fun h => out (.inr h))
  let k := ⌊u - 1⌋₊
  have hk : (k : ℝ) ≤ u - 1 := Nat.floor_le (by linarith only [hB, hulo] : 0 ≤ u - 1)
  have hk' : u - 1 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hku : (k : ℝ) ≤ u := by linarith only [hk]
  have huH : u ≤ Real.log T / 2 := by
    dsimp only [u]
    have h := mul_le_mul_of_nonneg_right (show σ - 1 / 2 ≤ 1 / 2 by linarith only [hσ.2]) hℓ.le
    linarith only [h]
  have hα : 1 / 2 + (k : ℝ) / Real.log T < σ := by
    have hl : (k : ℝ) / Real.log T < σ - 1 / 2 :=
      (div_lt_iff₀ hℓ).2 (by dsimp [u] at hk; linarith only [hk])
    linarith only [hl]
  have hx := hex T (by linarith only [hT, le_max_left H J]) hdy k
    (by linarith only [hulo, hk'])
    ((mul_le_mul_of_nonneg_left hku (sub_nonneg.mpr ha')).trans_lt huhi)
    (hku.trans huH)
  have hgap : 1 ≤ (σ - (1 / 2 + (k : ℝ) / Real.log T)) * Real.log T := by
    have he : (σ - (1 / 2 + (k : ℝ) / Real.log T)) * Real.log T = u - (k : ℝ) := by
      dsimp only [u]
      field_simp [hℓ.ne']
      ring
    rw [he]
    linarith only [hk]
  have hexp : Real.exp (-a * (k : ℝ)) ≤ Real.exp (2 * a) * Real.exp (-a * u) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left (show u ≤ (k : ℝ) + 2 by linarith only [hk']) ha.le]
  have hn : rightInclusiveWindow (T / 2) T σ ≤
      (D * Real.exp (2 * a)) * T ^ (1 - a * (σ - 1 / 2)) * Real.log T := by
    apply rightInclusiveWindow_le_of_logExcess (α := 1 / 2 + (k : ℝ) / Real.log T) hα
    have he : T ^ (1 - a * (σ - 1 / 2)) = T * Real.exp (-a * u) := by
      rw [Real.rpow_def_of_pos hT₀,
        show Real.log T * (1 - a * (σ - 1 / 2)) = Real.log T + (-a * u) by dsimp [u]; ring,
        Real.exp_add, Real.exp_log hT₀]
    rw [he]
    calc
      _ ≤ D * T * Real.exp (-a * (k : ℝ)) := hx
      _ ≤ D * T * (Real.exp (2 * a) * Real.exp (-a * u)) :=
        mul_le_mul_of_nonneg_left hexp (mul_nonneg hD hT₀.le)
      _ = (D * Real.exp (2 * a)) * (T * Real.exp (-a * u)) * 1 := by ring
      _ ≤ (D * Real.exp (2 * a)) * (T * Real.exp (-a * u)) *
          ((σ - (1 / 2 + (k : ℝ) / Real.log T)) * Real.log T) :=
        mul_le_mul_of_nonneg_left hgap (by positivity)
      _ = _ := by ring
  exact hn.trans (scale _ (le_max_right _ _))

/-- It suffices to bound dyadic blocks whose endpoints are powers of two.
Every general block is covered by at most two such blocks. -/
theorem uniformSelbergDensity_of_powerTwoBlocks {a : ℝ} (ha : 0 ≤ a) (ha' : a < 2)
    (h : ∃ K H : ℝ, 0 ≤ K ∧ 1 < H ∧
      ∀ T : ℝ, 2 * H ≤ T → (∃ j : ℕ, T = (2 : ℝ) ^ j) → ∀ σ ∈ Icc (1 / 2 : ℝ) 1,
        rightInclusiveWindow (T / 2) T σ ≤ K * T ^ (1 - a * (σ - 1 / 2)) * Real.log T) :
    UniformSelbergDensity a := by
  obtain ⟨K, H, hK, hH, hblock⟩ := h
  apply uniformSelbergDensity_of_dyadic_windows ha ha'
  refine ⟨5 * K, 2 * H, by positivity, by linarith only [hH], ?_⟩
  intro T hT σ hσ
  have ht : 2 ≤ T := by linarith only [hH, hT]
  have hT0 : 0 < T := by linarith only [ht]
  have hL := Real.log_nonneg (show 1 ≤ T by linarith only [ht])
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let j := ⌊Real.log T / Real.log 2⌋₊
  let V := (2 : ℝ) ^ j
  have hV : 0 < V := by dsimp [V]; positivity
  have hj : (j : ℝ) ≤ Real.log T / Real.log 2 := Nat.floor_le (div_nonneg hL hL2.le)
  have hj' : Real.log T / Real.log 2 < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlogV : Real.log V = (j : ℝ) * Real.log 2 := by
    dsimp only [V]
    rw [Real.log_pow]
  have hVT : V ≤ T := (Real.log_le_log_iff hV hT0).mp (hlogV.trans_le ((le_div_iff₀ hL2).mp hj))
  have hTV : T ≤ 2 * V := by
    apply (Real.log_le_log_iff hT0 (by positivity)).mp
    rw [Real.log_mul (by norm_num) hV.ne', hlogV]
    linarith only [(div_lt_iff₀ hL2).mp hj']
  have hVbig : 2 * H ≤ V := by linarith only [hT, hTV]
  have hVone : 1 ≤ V := by linarith only [hH, hVbig]
  have hlower := hblock V hVbig ⟨j, rfl⟩ σ hσ
  have hupper := hblock (2 * V) (by linarith only [hVbig, hV])
    ⟨j + 1, by simp only [V, pow_succ, mul_comm]⟩ σ hσ
  rw [show 2 * V / 2 = V by ring] at hupper
  let p := 1 - a * (σ - 1 / 2)
  have hp1 : p ≤ 1 := sub_le_self _ (mul_nonneg ha (sub_nonneg.mpr hσ.1))
  have hp : 0 ≤ p := by
    dsimp only [p]
    have hf := mul_le_mul_of_nonneg_left (show σ - 1 / 2 ≤ 1 / 2 by linarith only [hσ.2]) ha
    linarith only [hf, ha']
  have hpow := Real.rpow_le_rpow hV.le hVT hp
  have hlog := Real.log_le_log hV hVT
  have hlo : K * V ^ p * Real.log V ≤ K * T ^ p * Real.log T :=
    mul_le_mul (mul_le_mul_of_nonneg_left hpow hK) hlog (Real.log_nonneg hVone)
      (mul_nonneg hK (Real.rpow_nonneg hT0.le _))
  have hpow' : (2 * V) ^ p ≤ 2 * T ^ p := by
    rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hV.le]
    apply mul_le_mul _ hpow (Real.rpow_nonneg hV.le _) (by norm_num)
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2 : ℝ)) hp1)
  have hlog' : Real.log (2 * V) ≤ 2 * Real.log T := by
    rw [Real.log_mul (by norm_num) hV.ne']
    linarith only [hlog, Real.log_le_log (by norm_num : 0 < (2 : ℝ)) ht]
  have hhi : K * (2 * V) ^ p * Real.log (2 * V) ≤ K * (2 * T ^ p) * (2 * Real.log T) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hpow' hK) hlog'
      (Real.log_nonneg (by linarith only [hVone])) (by positivity)
  have hc : rightInclusiveWindow (T / 2) T σ ≤
      rightInclusiveWindow (V / 2) V σ + rightInclusiveWindow V (2 * V) σ := by
    rw [rightInclusiveWindow_eq_sub (show T / 2 ≤ T by linarith only [hT0]),
      rightInclusiveWindow_eq_sub (show V / 2 ≤ V by linarith only [hV]),
      rightInclusiveWindow_eq_sub (show V ≤ 2 * V by linarith only [hV])]
    have h1 := rightInclusiveCount_monotone_height σ hTV
    have h2 := rightInclusiveCount_monotone_height σ
      (show V / 2 ≤ T / 2 by linarith only [hVT])
    linarith only [h1, h2]
  apply hc.trans ((add_le_add (hlower.trans hlo) (hupper.trans hhi)).trans_eq ?_)
  dsimp only [p]
  ring

/-- On the actual zero side the restricted excess on the dyadic integer grid
is equivalent to the entire uniform Selberg bound. -/
theorem uniformSelbergDensity_iff_gridTransitionExcess {a A : ℝ}
    (ha : 0 < a) (ha' : a ≤ 4 / 3) :
    UniformSelbergDensity a ↔
      ∃ D H : ℝ, 0 ≤ D ∧ 1 < H ∧ ∀ T : ℝ, 2 * H ≤ T →
        (∃ j : ℕ, T = (2 : ℝ) ^ j) → ∀ k : ℕ, A < (k : ℝ) →
        (4 / 3 - a) * (k : ℝ) < 2 * Real.log (Real.log T) → (k : ℝ) ≤ Real.log T / 2 →
        rightLogExcessWindow (T / 2) T (1 / 2 + (k : ℝ) / Real.log T)
          ≤ D * T * Real.exp (-a * (k : ℝ)) := by
  constructor
  · intro hd
    obtain ⟨D, H, hD, hH, hx⟩ := exists_dyadic_logExcess_of_uniformSelbergDensity ha hd
    refine ⟨D, H, hD, hH, ?_⟩
    intro T ht _ k _ _ hk
    have hL : 0 < Real.log T := Real.log_pos (by linarith only [ht, hH])
    have hline : 1 / 2 + (k : ℝ) / Real.log T ∈ Icc (1 / 2 : ℝ) 1 := by
      have hb := (div_le_iff₀ hL).2 (show (k : ℝ) ≤ (1 / 2) * Real.log T by linarith only [hk])
      exact ⟨le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hL.le), by linarith only [hb]⟩
    have he : -(a * Real.log T) * ((1 / 2 + (k : ℝ) / Real.log T) - 1 / 2) = -a * (k : ℝ) := by
      field_simp [hL.ne']
      ring
    simpa only [he] using hx T (by linarith only [ht, hH]) _ hline
  · rintro ⟨D, H, hD, hH, hx⟩
    exact uniformSelbergDensity_of_powerTwoBlocks ha.le (by linarith only [ha'])
      (count_on_powers_of_grid_excess (B := max A 0) ha ha' hD hH (le_max_right _ _)
        (fun T ht hd k hk => hx T ht hd k ((le_max_left _ _).trans_lt hk)))

/-- At most O(log log U) integer strikes at each dyadic height U
suffice for full inclusive one-log density with slope 2θ. -/
theorem uniformSelbergDensity_of_gridTransitionMoment {θ ε A : ℝ}
    (hθ : 0 < θ) (hθhi : θ < 2 / 3) (hε : 0 ≤ ε)
    (hm : GridTransitionMoment θ ε A) : UniformSelbergDensity (2 * θ) := by
  obtain ⟨D, H, hD, hH, hx⟩ := exists_grid_excess hθ hθhi hε hm
  have hB : 0 ≤ max A (2 / θ) := (show 0 ≤ 2 / θ by positivity).trans (le_max_right _ _)
  exact uniformSelbergDensity_of_powerTwoBlocks (by positivity) (by linarith only [hθhi])
    (count_on_powers_of_grid_excess (by positivity) (by linarith only [hθhi]) hD hH hB hx)

/-- A positive Gaussian width may be chosen afresh for each pair of grid
indices. Both the height and the prescribed evaluation line are sampled. -/
def GridTransitionGaussianCore (θ ε A : ℝ) : Prop :=
  ∃ C H : ℝ, 0 ≤ C ∧ 1 < H ∧ ∀ j : ℕ, let U := (2 : ℝ) ^ j;
    2 * H ≤ U → ∀ k : ℕ, A < (k : ℝ) →
      (4 / 3 - 2 * θ) * (k : ℝ) < 2 * Real.log (Real.log U) →
      (k : ℝ) ≤ Real.log U / 2 →
      let σ := 1 / 2 + (k : ℝ) / Real.log U;
      ∃ Δ : ℝ, 0 < Δ ∧ averagedDyadicGaussianCore σ ((U / 2) ^ θ) ε σ Δ (U / 2) ≤
        U / 2 + C * (U / 2) ^ (1 - 2 * θ * (σ - 1 / 2))

theorem gridTransitionMoment_iff_gaussianCore {θ ε A : ℝ} (hθ : 0 ≤ θ) :
    GridTransitionMoment θ ε A ↔ GridTransitionGaussianCore θ ε A := by
  constructor
  · rintro ⟨C, H, hC, hH, hm⟩
    refine ⟨C, H, hC, hH, ?_⟩
    intro j
    dsimp only
    intro hU k hk hl hhalf
    let U := (2 : ℝ) ^ j
    let S := U / 2
    let σ := 1 / 2 + (k : ℝ) / Real.log U
    have hS : 1 ≤ S := by dsimp only [S, U]; linarith only [hU, hH]
    have hc := (averagedDyadicGaussianCore_bounds σ (S ^ θ) ε σ zero_lt_one hS).2
    rw [show 2 * S = U by dsimp [S]; ring] at hc
    exact ⟨1, zero_lt_one, hc.trans (hm j hU k hk hl hhalf)⟩
  · rintro ⟨C, H, hC, hH, hm⟩
    let q : ℝ := max 2 θ
    refine ⟨2 * (C + 2), max H (Real.exp (2 * q)), by positivity, hH.trans_le (le_max_left _ _), ?_⟩
    intro j
    dsimp only
    intro hU k hk hl hhalf
    let U := (2 : ℝ) ^ j
    let S := U / 2
    let σ := 1 / 2 + (k : ℝ) / Real.log U
    have hUH : 2 * H ≤ U := by dsimp only [U]; linarith only [hU, le_max_left H (Real.exp (2 * q))]
    have hS : 1 < S := by dsimp only [S]; linarith only [hUH, hH]
    have hlog : 2 * q ≤ Real.log S := by
      rw [← Real.log_exp (2 * q)]
      apply Real.log_le_log (Real.exp_pos _)
      dsimp only [S, U]
      linarith only [hU, le_max_right H (Real.exp (2 * q))]
    have hlogU : 0 < Real.log U := Real.log_pos (by linarith only [hUH, hH])
    have hkhalf : (k : ℝ) / Real.log U ≤ 1 / 2 :=
      (div_le_iff₀ hlogU).2 (by dsimp [U]; linarith only [hhalf])
    have hw : 2 * θ * (σ - 1 / 2) ≤ q := by
      dsimp only [σ]
      linarith only [mul_le_mul_of_nonneg_left hkhalf hθ, le_max_right (2 : ℝ) θ]
    obtain ⟨Δ, hΔ, hc⟩ := hm j hUH k hk hl hhalf
    have hs := mollifiedSecondMoment_le_of_averagedDyadicGaussianCore σ (S ^ θ) ε σ
      hS hΔ hC (le_max_left _ _) hw hlog hc
    simpa only [show 2 * S = U by dsimp only [S]; ring] using hs

theorem uniformSelbergDensity_of_gridGaussianTwists {θ ε A : ℝ}
    (hθ : 0 < θ) (hθhi : θ < 2 / 3) (hε : 0 ≤ ε)
    (h : GridTransitionGaussianCore θ ε A) : UniformSelbergDensity (2 * θ) :=
  uniformSelbergDensity_of_gridTransitionMoment hθ hθhi hε
    ((gridTransitionMoment_iff_gaussianCore hθ.le).2 h)

/-- With the four-sevenths mollifier, only the integer strikes
A < k < (21/2) log log U and k ≤ (log U)/2 on U = 2^j enter. -/
theorem uniformSelbergDensity_eightSevenths_of_gridGaussianTwists {ε A : ℝ}
    (hε : 0 ≤ ε) (h : GridTransitionGaussianCore (4 / 7) ε A) :
    UniformSelbergDensity (8 / 7) := by
  convert uniformSelbergDensity_of_gridGaussianTwists (θ := 4 / 7)
    (by norm_num) (by norm_num) hε h using 1
  norm_num

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.uniformSelbergDensity_of_gridGaussianTwists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniformSelbergDensity_of_gridGaussianTwists

end RiemannResearch.Analysis.ConreyBaluyot
