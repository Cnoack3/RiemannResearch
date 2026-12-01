import RiemannResearch.Analysis.ActualSelbergEndpointMesh

/-!
# Localizing the Conrey–Baluyot density input for ordinate collisions

Use the microscopic displacement `x = log T * (σ - 1/2)`. Ingham's checked
estimate supplies the clean slope 8/7 once `x ≥ (21/2) log log T`.
For the open range only, it suffices to check the remaining counts at square
integer strikes. Rounding to a square costs a fixed factor when the source
slope is stronger than the target slope.

Baluyot, *On the Zeros of Riemann's Zeta-function*, Theorem 1.2.1 (2017),
<https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=183460&itemId=33320>,
proves the open family by a mollifier. Its sparse-strike condition below still
requires analytic input. The normalized exterior estimate is unconditional.
-/

noncomputable section
open Filter Set Zeta23
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- At a height T only the square strikes below the Ingham crossover enter. -/
def SquareStrikeDensityWindow (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ n : ℕ,
    (n : ℝ)^2 ≤ (21 / 2) * Real.log (Real.log T) →
    (n : ℝ)^2 ≤ Real.log T / 2 →
    rightInclusiveCount T (1 / 2 + (n : ℝ)^2 / Real.log T) ≤
      C * (T * Real.log T) * Real.exp (-a * (n : ℝ)^2)

theorem UniformSelbergDensity.squareStrikeWindow {a : ℝ} (hd : UniformSelbergDensity a) :
    SquareStrikeDensityWindow a := by
  obtain ⟨C, H, hC, hH, h⟩ := hd
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop H] with T ht n _ hn
  have ht1 : 1 < T := hH.trans_le ht
  have hL := Real.log_pos ht1
  let σ : ℝ := 1 / 2 + (n : ℝ)^2 / Real.log T
  have hσ : σ ∈ Icc (1 / 2 : ℝ) 1 := by
    dsimp only [σ]
    have half := (div_le_iff₀ hL).mpr
      (show (n : ℝ)^2 ≤ (1 / 2) * Real.log T by linarith only [hn])
    exact ⟨le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hL.le), by linarith⟩
  have strike : Real.log T * (σ - 1 / 2) = (n : ℝ)^2 := by
    dsimp only [σ]
    field_simp [hL.ne']
    <;> ring
  have hb := (selbergDensityBound_iff_exp T C a (zero_lt_one.trans ht1)).mp (h T ht) σ hσ
  have harg : -(a * Real.log T) * (σ - 1 / 2) = -a * (n : ℝ)^2 := by
    rw [← strike]
    ring
  rw [harg] at hb
  simpa only [σ, mul_assoc] using hb

/-- The sharp continuous cost of rounding a strike down to the preceding
square and then weakening a positive exponential slope. -/
theorem squareStrike_slope_rounding {a b u v : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hu : u ≤ (v + 1)^2) :
    -b * v^2 ≤ a*b/(b-a) + (-a*u) := by
  have hd : 0 < b - a := sub_pos.mpr hab
  have hs : (a*(v+1)^2 - b*v^2) * (b-a) ≤ a*b := by
    nlinarith only [sq_nonneg ((b-a)*v-a)]
  have hu' := mul_le_mul_of_nonneg_left hu ha
  have hcost := (le_div_iff₀ hd).mpr hs
  linarith only [hu', hcost]

/-- A stronger square-strike estimate controls the whole closed strip at
the target slope. No density input is used above the Ingham crossover. -/
theorem uniformSelbergDensity_of_squareStrikeWindow {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hae : a ≤ 8 / 7) (hb : SquareStrikeDensityWindow b) :
    UniformSelbergDensity a := by
  obtain ⟨C, hC, hg⟩ := hb
  obtain ⟨B, hB, he⟩ := endpoint_density_outside_window
  let P := C * Real.exp (a*b/(b-a))
  have hp : 0 ≤ P := mul_nonneg hC (Real.exp_pos _).le
  let K := max P B
  have hK : 0 ≤ K := hp.trans (le_max_left _ _)
  have hall : ∀ᶠ T : ℝ in atTop, SelbergDensityBound T K a := by
    filter_upwards [hg, he, eventually_gt_atTop (1 : ℝ)] with T hgT heT ht
    have ht0 := zero_lt_one.trans ht
    have hL := Real.log_pos ht
    apply (selbergDensityBound_iff_exp T K a ht0).mpr
    intro σ hσ
    let x := Real.log T * (σ - 1 / 2)
    have hx : 0 ≤ x := mul_nonneg hL.le (sub_nonneg.mpr hσ.1)
    have hpow : Real.exp (-(a * Real.log T) * (σ - 1 / 2)) = Real.exp (-a*x) := by
      congr 1
      dsimp only [x]
      ring
    rw [hpow]
    rcases le_total x ((21 / 2) * Real.log (Real.log T)) with hn | hfar
    · let n : ℕ := ⌊Real.sqrt x⌋₊
      have hf : (n : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
      have hf' : Real.sqrt x < (n : ℝ) + 1 := Nat.lt_floor_add_one _
      have hsq : (n : ℝ)^2 ≤ x := by
        simpa only [Real.sq_sqrt hx] using pow_le_pow_left₀ (Nat.cast_nonneg n) hf 2
      have hnext : x ≤ ((n : ℝ) + 1)^2 := by
        nlinarith only [Real.sq_sqrt hx, mul_nonneg (sub_nonneg.mpr hf'.le)
          (show 0 ≤ (n : ℝ) + 1 + Real.sqrt x by positivity)]
      have hhalf : x ≤ Real.log T / 2 := by
        dsimp only [x]
        nlinarith only [mul_nonneg hL.le (sub_nonneg.mpr hσ.2)]
      have hleft : 1 / 2 + (n : ℝ)^2 / Real.log T ≤ σ := by
        have h := (div_le_iff₀ hL).mpr
          (show (n : ℝ)^2 ≤ (σ - 1 / 2) * Real.log T by simpa only [x, mul_comm] using hsq)
        linarith only [h]
      have hcount := (rightInclusiveCount_antitone T hleft).trans (hgT n (hsq.trans hn) (hsq.trans hhalf))
      have hex := Real.exp_le_exp.mpr (squareStrike_slope_rounding ha hab hnext)
      rw [Real.exp_add] at hex
      calc
        _ ≤ C * (T * Real.log T) * Real.exp (-b * (n : ℝ)^2) := hcount
        _ ≤ C * (T * Real.log T) *
            (Real.exp (a*b/(b-a)) * Real.exp (-a*x)) :=
          mul_le_mul_of_nonneg_left hex (mul_nonneg hC (mul_nonneg ht0.le hL.le))
        _ = P * (T * Real.log T * Real.exp (-a*x)) := by dsimp only [P]; ring
        _ ≤ K * (T * Real.log T * Real.exp (-a*x)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ = _ := by ring
    · have hcount := heT σ hσ hfar
      rw [selberg_power_kernel_eq_exp T _ _ ht0] at hcount
      have hs : -((8 / 7) * Real.log T) * (σ - 1 / 2) ≤ -a*x := by
        have h := mul_le_mul_of_nonneg_right hae hx
        dsimp only [x] at h ⊢
        linarith only [h]
      calc
        _ ≤ B * (T * Real.log T * Real.exp (-((8 / 7) * Real.log T) * (σ - 1 / 2))) := hcount
        _ ≤ K * (T * Real.log T * Real.exp (-a*x)) :=
          mul_le_mul (le_max_right _ _)
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs) (mul_nonneg ht0.le hL.le))
            (by positivity) hK
        _ = _ := by ring
  obtain ⟨H, hH⟩ := eventually_atTop.mp hall
  exact ⟨K, max 2 H, hK, by linarith only [le_max_left (2 : ℝ) H],
    fun T hT => hH T ((le_max_right _ _).trans hT)⟩

/-- Testing the whole open family on square strikes is equivalent to testing
every real threshold and permits constants to depend on the slope. -/
theorem conreyBaluyotDensity_iff_squareStrikeWindows :
    ConreyBaluyotDensityHypothesis ↔
      ∀ b : ℝ, 0 < b → b < 8 / 7 → SquareStrikeDensityWindow b := by
  constructor
  · intro h b hb hb'
    exact (h b hb hb').squareStrikeWindow
  · intro h a ha ha'
    let b := (a + 8 / 7) / 2
    have hb : a < b := by dsimp only [b]; linarith only [ha']
    have hb' : b < 8 / 7 := by dsimp only [b]; linarith only [ha']
    exact uniformSelbergDensity_of_squareStrikeWindow ha.le hb ha'.le (h b (ha.trans hb) hb')

/-- A premise-free, single-logarithm actual-zero provider for the exterior
part of the collision estimate. It reaches the endpoint slope there. -/
theorem eventually_strictTail_ratio_le_endpoint_outside_window :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ δ ∈ Icc (0 : ℝ) (1 / 2),
      (21 / 2) * Real.log (Real.log T) ≤ Real.log T * δ →
      strictTail T δ / (Ncount 0 T : ℝ) ≤ C * Real.exp (-((8 / 7) * Real.log T) * δ) := by
  obtain ⟨B, hB, h⟩ := endpoint_density_outside_window
  let c : ℝ := 1 / (16 * Real.pi)
  have hc : 0 < c := by dsimp only [c]; positivity
  refine ⟨2*B/c, by positivity, ?_⟩
  filter_upwards [h, eventually_count_ge_log, eventually_gt_atTop (1 : ℝ)] with T hd hN hT δ hδ hw
  have ht0 := zero_lt_one.trans hT
  have hL := Real.log_pos hT
  have hN0 : 0 < (Ncount 0 T : ℝ) := lt_of_lt_of_le (mul_pos (mul_pos hc ht0) hL) hN
  have hσ : 1 / 2 + δ ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  have hb := hd (1 / 2 + δ) hσ (by simpa only [add_sub_cancel_left] using hw)
  rw [selberg_power_kernel_eq_exp T _ _ ht0, add_sub_cancel_left] at hb
  apply (div_le_iff₀ hN0).mpr
  calc
    _ ≤ 2 * rightInclusiveCount T (1 / 2 + δ) := strictTail_le_twice_inclusive T δ hδ.1
    _ ≤ 2 * (B * (T * Real.log T * Real.exp (-((8 / 7) * Real.log T) * δ))) :=
      mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = (2*B/c * Real.exp (-((8 / 7) * Real.log T) * δ)) * (c*T*Real.log T) := by
      field_simp [hc.ne']
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hN (by positivity)

end RiemannResearch.Analysis.ActualZeroOrdinate
