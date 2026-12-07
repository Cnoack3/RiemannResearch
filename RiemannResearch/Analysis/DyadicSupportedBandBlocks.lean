import RiemannResearch.Analysis.DyadicSupportedAnchors
import RiemannResearch.Analysis.PrimeGapBandLocalization
import RiemannResearch.Analysis.ActualSelbergDensityConventions
import RiemannResearch.Analysis.StationaryPalmSupportRH
import RiemannResearch.Analysis.DyadicHMHContour

/-! # Consecutive dyadic anchors in a horizontal strip

The denominator counts every actual occurrence in (T,2T]. A start is
discarded if the block crosses the upper endpoint or any one of its original
labels leaves the strip. East and west tails retain analytic multiplicities.
The Ingham input is provided by the repository. The one-log Selberg result
states the precise density input and also accepts the Conrey–Baluyot range.

Chourasiya and Simonič, arXiv:2507.15184, Corollary 1. Simonič,
J. Math. Anal. Appl. 491 (2020), 124303. Baluyot, On the Zeros of Riemann's
Zeta-function (2017), Theorem 1.2.1. -/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology BigOperators Classical
namespace RiemannResearch.Analysis.DyadicSupportedAnchors
open ActualZeroOrdinate ActualInfinitePrimeTorus DyadicPrimeGapZeroMode
open PrimeCountingWindow

/-- Every actual positive ordinate admits a generic anchoring height. -/
theorem actual_generic_cutoff {E : Set ℝ} (hE : E.Countable) {ρ : ℂ}
    (hρ : IsNontrivialZero ρ) (hpos : 0 < ρ.im) :
    ∃ T ∉ E, 2*Real.pi < T ∧ T < ρ.im ∧ ρ.im ≤ 2*T := by
  have h12 : 12 < ρ.im := by
    by_contra! h
    have hm : ρ ∈ cutoff 12 := mem_cutoff.mpr ⟨hρ,hpos,h⟩
    rw [ShiftedXiZeroCount.cutoff_empty_through_twelve le_rfl] at hm
    exact Finset.notMem_empty _ hm
  have ha : max (2*Real.pi) (ρ.im/2) < ρ.im :=
    max_lt (by linarith [Real.pi_lt_four]) (by linarith)
  obtain ⟨T,he,_,_,hπ,hl,hr⟩ := generic_cutoff_between hE ha le_rfl le_rfl
  exact ⟨T,he,hπ,hl,hr⟩

def blockStarts (T : ℝ) (k : ℕ) : Finset ℕ :=
  Finset.Ico (Ncount 0 T) (Ncount 0 (2*T) - k)

def retained (T : ℝ) (k : ℕ) (B : Finset (Copies (2*T))) : Finset ℕ :=
  blockStarts T k \ touchedStarts (2*T) k (Finset.univ \ B)

def band (T δ : ℝ) : Finset (Copies (2*T)) :=
  centralStrip (2*T) (Real.log (2*T) * δ)

def loss (T : ℝ) (k : ℕ) (B : Finset (Copies (2*T))) : ℝ :=
  (((ranks T).card - (retained T k B).card : ℕ) : ℝ) / ((ranks T).card : ℝ)

theorem retained_subset (T : ℝ) (k : ℕ) (B : Finset (Copies (2*T))) :
    retained T k B ⊆ ranks T := by
  intro i hi
  have hs := Finset.mem_Ico.mp (Finset.mem_sdiff.mp hi).1
  exact Finset.mem_Ico.mpr ⟨hs.1,hs.2.trans_le (Nat.sub_le _ _)⟩

theorem retained_readout {T : ℝ} {k i : ℕ} {B : Finset (Copies (2*T))}
    (hi : i ∈ retained T k B) {s : ℕ} (hs : s ≤ k) :
    i+s ∈ ranks T ∧ ∃ h : i+s < Ncount 0 (2*T), orderedCopies (2*T) ⟨i+s,h⟩ ∈ B := by
  classical
  obtain ⟨hin, hclean⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hin
  have hr : i+s < Ncount 0 (2*T) := by omega
  refine ⟨Finset.mem_Ico.mpr ⟨by omega,hr⟩, hr, ?_⟩
  by_contra hbad
  apply hclean
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr hhi, orderedCopies (2*T) ⟨i+s,hr⟩,
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hbad⟩, s, by omega, ?_⟩
  simp

/-- Finite bound including the last k labels at the dyadic boundary. -/
theorem discarded_card_le (T : ℝ) (k : ℕ) (B : Finset (Copies (2*T))) :
    (ranks T).card - (retained T k B).card ≤ k + (k+1)*(Finset.univ \ B).card := by
  let E := Finset.univ \ B
  have hb : (ranks T).card ≤ (blockStarts T k).card + k := by
    simp only [ranks, blockStarts, Nat.card_Ico]
    omega
  have hp := Finset.card_sdiff_add_card_inter (blockStarts T k) (touchedStarts (2*T) k E)
  have hi : (blockStarts T k ∩ touchedStarts (2*T) k E).card ≤ (touchedStarts (2*T) k E).card :=
    Finset.card_le_card Finset.inter_subset_right
  have ht := touchedStarts_card_le (2*T) k E
  change (ranks T).card - (blockStarts T k \ touchedStarts (2*T) k E).card ≤ k+(k+1)*E.card
  omega

theorem loss_eq_one_sub {T : ℝ} (hn : (ranks T).Nonempty) (k : ℕ) (B : Finset (Copies (2*T))) :
    loss T k B = 1 - ((retained T k B).card : ℝ) / ((ranks T).card : ℝ) := by
  unfold loss
  have hd : ((ranks T).card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hn).ne'
  rw [Nat.cast_sub (Finset.card_le_card (retained_subset T k B)), sub_div, div_self hd]

private theorem double_atTop : Tendsto (fun T : ℝ => 2*T) atTop atTop :=
  tendsto_atTop.mpr fun b => (eventually_ge_atTop (b/2)).mono fun _ h => by linarith

private theorem dyadic_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℝ in atTop,
      c * (2*T) * Real.log (2*T) ≤ ((ranks T).card : ℝ) := by
  obtain ⟨c, _, hc, _, hmass⟩ := DyadicZeroWasserstein.dyadic_mass_bounds
  refine ⟨c/4, by positivity, ?_⟩
  filter_upwards [hmass,eventually_ge_atTop (2:ℝ)] with T hT ht
  have ht0 : 0 < T := by linarith
  have hlog : Real.log (2*T) ≤ 2 * Real.log T := by
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) ht0.ne']
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) ht]
  rw [← signedRanks_eq, ranks_card_eq ht0.le]
  calc
    c/4 * (2*T) * Real.log (2*T) ≤ c/4 * (2*T) * (2 * Real.log T) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = c*T*Real.log T := by ring
    _ ≤ _ := hT.1

private theorem loss_bound {T F : ℝ} {B : Finset (Copies (2*T))} (k : ℕ)
    (hd : 0 < ((ranks T).card : ℝ))
    (hF : ((Finset.univ \ B).card : ℝ) ≤ F * ((ranks T).card : ℝ)) :
    loss T k B ≤ (k : ℝ) / ((ranks T).card : ℝ) + ((k : ℝ)+1)*F := by
  unfold loss
  apply (div_le_iff₀ hd).mpr
  have hcast : (((ranks T).card - (retained T k B).card : ℕ) : ℝ) ≤
      (k:ℝ)+((k:ℝ)+1)*((Finset.univ \ B).card : ℝ) := by exact_mod_cast discarded_card_le T k B
  calc
    _ ≤ _ := hcast
    _ ≤ (k:ℝ) + ((k:ℝ)+1)*(F*((ranks T).card : ℝ)) := by
      gcongr
    _ = _ := by field_simp

/-- Uniform in the strip width and in the number of consecutive gaps. -/
theorem ingham_block_loss :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, ∀ δ : ℝ, 0 ≤ δ →
      loss T k (band T δ) ≤ (k:ℝ)/((ranks T).card:ℝ) + ((k:ℝ)+1) *
        (C * (Real.log (2*T))^2 * Real.exp (-(4/3 : ℝ) * Real.log (2*T) * δ)) := by
  obtain ⟨C,hC,hI⟩ := ingham_movingBand_count_bound
  obtain ⟨c,hc,hD⟩ := dyadic_lower
  refine ⟨2*C/c, by positivity, ?_⟩
  filter_upwards [double_atTop.eventually hI,hD,eventually_gt_atTop (1:ℝ)] with T hI hD ht
  intro k δ hδ
  let U := 2*T
  have hU : 1 < U := by dsimp [U]; linarith
  have hL := Real.log_pos hU
  have hd : 0 < ((ranks T).card : ℝ) := lt_of_lt_of_le (mul_pos (mul_pos hc (zero_lt_one.trans hU)) hL) hD
  apply loss_bound k hd
  rw [band, horizontal_strip_outside_card hU]
  let g := (4/3 : ℝ) * Real.log U * δ - 3 * Real.log (Real.log U)
  have hσ : (1/2:ℝ) ≤ 1/2+δ := by linarith
  have hi := hI (1/2+δ) g hσ (by dsimp [g, U]; ring_nf <;> exact le_rfl)
  have htail := (strictTail_le_twice_inclusive U δ hδ).trans
    (mul_le_mul_of_nonneg_left hi (by norm_num : 0 ≤ (2:ℝ)))
  have hg : Real.exp (-g) = (Real.log U)^3 * Real.exp (-(4/3:ℝ)*Real.log U*δ) := by
    rw [show -g = 3*Real.log (Real.log U)+(-(4/3:ℝ)*Real.log U*δ) by dsimp [g]; ring]
    rw [Real.exp_add, show (3:ℝ)*Real.log (Real.log U) = (3:ℕ)*Real.log (Real.log U) by norm_num,
        Real.exp_nat_mul, Real.exp_log hL]
  rw [hg] at htail
  let F := (2*C/c) * (Real.log U)^2 * Real.exp (-(4/3:ℝ)*Real.log U*δ)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  calc
    strictTail U δ ≤ _ := htail
    _ = F * (c*U*Real.log U) := by dsimp [F]; field_simp [hc.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD hF

/-- Pay for a growing block explicitly. The width tends to zero whenever
log(k+1) and the chosen margin are both little-o of log(2T). -/
def inghamBlockWidth (T : ℝ) (k : ℕ) (g : ℝ) : ℝ :=
  (3/4 : ℝ) * (Real.log ((k:ℝ)+1) + 2*Real.log (Real.log (2*T)) + g) / Real.log (2*T)

theorem tuned_ingham_block_loss :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, ∀ g : ℝ, 0 ≤ g →
      loss T k (band T (inghamBlockWidth T k g)) ≤
        (k:ℝ)/((ranks T).card:ℝ) + C*Real.exp (-g) := by
  obtain ⟨C,hC,h⟩ := ingham_block_loss
  refine ⟨C,hC,?_⟩
  filter_upwards [h,double_atTop.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1)] with T hT hL
  intro k g hg
  let L := Real.log (2*T)
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hk : 0 < (k:ℝ)+1 := by positivity
  have hδ : 0 ≤ inghamBlockWidth T k g := by
    unfold inghamBlockWidth
    exact div_nonneg (mul_nonneg (by norm_num) (add_nonneg
      (add_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])) (mul_nonneg (by norm_num) (Real.log_nonneg hL))) hg)) hLp.le
  have hx : -(4/3:ℝ)*L*inghamBlockWidth T k g = -Real.log ((k:ℝ)+1) - 2 * Real.log L + (-g) := by
    change -(4/3:ℝ)*L*((3/4:ℝ)*(Real.log ((k:ℝ)+1)+2*Real.log L+g)/L) = _
    field_simp [hLp.ne'] <;> ring
  have he : Real.exp (-(4/3:ℝ)*L*inghamBlockWidth T k g) =
      ((k:ℝ)+1)⁻¹ * (L^2)⁻¹ * Real.exp (-g) := by
    rw [hx, Real.exp_add, Real.exp_sub, Real.exp_neg, Real.exp_log hk,
      show (2:ℝ)*Real.log L = (2:ℕ)*Real.log L by norm_num, Real.exp_nat_mul, Real.exp_log hLp]
    ring
  have hbound := hT k (inghamBlockWidth T k g) hδ
  change loss T k _ ≤ (k:ℝ)/_ + ((k:ℝ)+1)*(C*L^2*Real.exp (-(4/3:ℝ)*L*inghamBlockWidth T k g)) at hbound
  rw [he] at hbound
  calc
    _ ≤ _ := hbound
    _ = _ := by field_simp [hk.ne',hLp.ne'] <;> ring

/-- Any supplied one-log Selberg exponent gives its own constant and height
threshold. No uniformity in the exponent is claimed. -/
theorem selberg_block_loss {a : ℝ} (hs : UniformSelbergDensity a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, ∀ δ ∈ Icc (0:ℝ) (1/2),
      loss T k (band T δ) ≤ (k:ℝ)/((ranks T).card:ℝ) + ((k:ℝ)+1) *
        (C * Real.exp (-a * Real.log (2*T) * δ)) := by
  obtain ⟨C,H,hC,hH,hS⟩ := hs
  obtain ⟨c,hc,hD⟩ := dyadic_lower
  refine ⟨2*C/c, by positivity, ?_⟩
  filter_upwards [hD,double_atTop.eventually (eventually_ge_atTop H)] with T hD ht
  intro k δ hδ
  let U := 2*T
  have hU : 1 < U := hH.trans_le ht
  have hd : 0 < ((ranks T).card : ℝ) := lt_of_lt_of_le
    (mul_pos (mul_pos hc (zero_lt_one.trans hU)) (Real.log_pos hU)) hD
  apply loss_bound k hd
  rw [band, horizontal_strip_outside_card hU]
  have htail := strictTail_of_selbergDensity U C a δ (zero_lt_one.trans hU) hδ (hS U ht)
  let F := (2*C/c)*Real.exp (-a*Real.log U*δ)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  calc
    strictTail U δ ≤ _ := htail
    _ = F*(c*U*Real.log U) := by dsimp [F]; field_simp [hc.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD hF

/-- The published Conrey–Baluyot input is local to this theorem. -/
theorem conrey_baluyot_block_loss [ZeroDensityLiterature.ConreyBaluyot2017]
    {a : ℝ} (ha : 0 < a) (ha' : a < 8/7) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, ∀ δ ∈ Icc (0:ℝ) (1/2),
      loss T k (band T δ) ≤ (k:ℝ)/((ranks T).card:ℝ) + ((k:ℝ)+1) *
        (C * Real.exp (-a * Real.log (2*T) * δ)) :=
  selberg_block_loss (ZeroDensityLiterature.oneLogSlope ha ha')

/-- An upper bound for the arithmetic cost yields density one of genuine
consecutive blocks, even if the requested length grows with the cutoff. -/
theorem retained_density_of_bound (k : ℝ → ℕ) (B : (T : ℝ) → Finset (Copies (2*T)))
    (f : ℝ → ℝ) (hf : Tendsto f atTop (𝓝 0)) (hle : ∀ᶠ T : ℝ in atTop, loss T (k T) (B T) ≤ f T) :
    Tendsto (fun T => ((retained T (k T) (B T)).card : ℝ)/((ranks T).card : ℝ)) atTop (𝓝 1) := by
  have hz : Tendsto (fun T => loss T (k T) (B T)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun T => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hle hf
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub hz
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_anchor_nonempty] with T hT
  rw [signedRanks_eq] at hT
  rw [loss_eq_one_sub hT]
  ring


/-- The horizontal coordinate of a chronological occurrence. Padding above
the finite cutoff is never read by the dyadic sample. -/
def betaAt (T : ℝ) (i : ℕ) : ℝ :=
  if h : i < Ncount 0 (2*T) then (orderedCopies (2*T) ⟨i,h⟩).1.val.re else 1/2

def nearRanks (T b r : ℝ) : Finset ℕ :=
  (ranks T).filter fun i => |betaAt T i-b| < r

def nearFraction (T b r : ℝ) : ℝ :=
  ((nearRanks T b r).card : ℝ) / ((ranks T).card : ℝ)

/-- Every open horizontal neighborhood has positive upper occurrence
frequency. The height subsequence and the lower bound may depend on the radius. -/
def recurrentBeta (b : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ η : ℝ, 0 < η ∧ ∃ᶠ T : ℝ in atTop, η ≤ nearFraction T b r

private theorem retained_beta {T δ : ℝ} (hT : 1 < 2*T) {i : ℕ}
    (hi : i ∈ retained T 0 (band T δ)) : |betaAt T i-1/2| ≤ δ := by
  obtain ⟨_, hr, hmem⟩ := retained_readout hi (s := 0) (by omega)
  simp only [Nat.add_zero] at hr hmem
  have hm := (Finset.mem_filter.mp hmem).2
  change Real.log (2*T) * |(orderedCopies (2*T) ⟨i,hr⟩).1.val.re-1/2| ≤ Real.log (2*T)*δ at hm
  simpa [betaAt, hr] using (le_of_mul_le_mul_left hm (Real.log_pos hT))

private theorem fixed_tail {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun T : ℝ => strictTail (2*T) δ / ((ranks T).card : ℝ)) atTop (𝓝 0) := by
  have hf := (fixedStripConcentration_of_sublinearHorizontalEnergy sublinearHorizontalEnergy δ hδ).comp double_atTop
  have hm := hf.mul DyadicHMHContour.total_count_div_dyadic_count
  rw [zero_mul] at hm
  apply hm.congr'
  filter_upwards [double_atTop.eventually eventually_count_pos,eventually_gt_atTop (1:ℝ)] with T hN ht
  have hx : (Ncount 0 (2*T) : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [← signedRanks_eq, ranks_card_eq (by linarith : 0 ≤ T)]
  change strictTail (2*T) δ / (Ncount 0 (2*T) : ℝ) *
    ((Ncount 0 (2*T) : ℝ)/(Ncount T (2*T) : ℝ)) = _
  field_simp [hx]

private theorem dyadic_mass_atTop : Tendsto (fun T : ℝ => ((ranks T).card : ℝ)) atTop atTop := by
  obtain ⟨c,hc,hD⟩ := dyadic_lower
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [hD,eventually_ge_atTop (max 1 (b/(2*c))),
    double_atTop.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1)] with T hD ht hL
  have h1 := (le_max_left 1 (b/(2*c))).trans ht
  have hb := (div_le_iff₀ (by positivity : 0 < 2*c)).mp ((le_max_right _ _).trans ht)
  have hc2 : 0 ≤ c*(2*T) := mul_nonneg hc.le (by linarith)
  nlinarith only [hD, hb, mul_le_mul_of_nonneg_left hL hc2]

private theorem fixed_loss_tendsto (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun T => loss T k (band T δ)) atTop (𝓝 0) := by
  have ha := (tendsto_inv_atTop_zero.comp dyadic_mass_atTop).const_mul (k:ℝ)
  have hb := (fixed_tail hδ).const_mul ((k:ℝ)+1)
  have h := ha.add hb
  simp only [mul_zero,add_zero] at h
  apply squeeze_zero' (Eventually.of_forall (fun T => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) _ h
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
  have hc := discarded_card_le T k (band T δ)
  have hc' : (((ranks T).card - (retained T k (band T δ)).card : ℕ) : ℝ) ≤
      (k:ℝ) + ((k:ℝ)+1)*((Finset.univ \ band T δ).card : ℝ) := by exact_mod_cast hc
  rw [band, horizontal_strip_outside_card (by linarith : 1 < 2*T)] at hc'
  have hle := div_le_div_of_nonneg_right hc' (Nat.cast_nonneg (α := ℝ) (ranks T).card)
  simpa only [loss, band, Function.comp_apply, div_eq_mul_inv, add_mul, mul_assoc] using hle

/-- A single unbounded sequence and actual roots work for every fixed rank
offset and every prescribed nonzero gap. At stage n the readout covers all
2n+1 original occurrences in the centered window. -/
theorem cofinal_supported_blocks (S : Set ℝ) (hS : S.Countable) :
    ∃ T : ℕ → ℝ, ∃ j : ℕ → ℕ, Tendsto T atTop atTop ∧
      ∀ n : ℕ, 2 * Real.pi < T n ∧
        j n ∈ retained (T n) (2*n) (band (T n) (1/((n:ℝ)+1))) ∧
        ∀ s : ℕ, s ≤ 2*n → j n+s ∈ ranks (T n) ∧
          |betaAt (T n) (j n+s)-1/2| ≤ 1/((n:ℝ)+1) ∧
          ∀ u ∈ S, u ≠ 0 → horizontalMean (T n) u u = 0 ∧
            ∀ p ∈ (ranks (T n)).erase (j n+s), weight (T n) u u (j n+s) p = 0 := by
  classical
  obtain ⟨E,hE,he⟩ := all_anchor_singletons S hS
  have hchoose (n : ℕ) : ∃ T : ℝ, ∃ j : ℕ, (n:ℝ) < T ∧ 2*Real.pi < T ∧ T ∉ E ∧
      j ∈ retained T (2*n) (band T (1/((n:ℝ)+1))) := by
    let r : ℝ := 1/((n:ℝ)+1)
    have hr : 0 < r := by dsimp [r]; positivity
    have hlim := fixed_loss_tendsto (2*n) hr
    obtain ⟨B,hB⟩ := eventually_atTop.mp (hlim.eventually_lt_const (by norm_num : (0:ℝ)<1))
    obtain ⟨A,hA⟩ := eventually_atTop.mp eventually_anchor_nonempty
    let a := max (max A B) (max (n:ℝ) (2*Real.pi))
    obtain ⟨T,hTE,ht,_⟩ := (hE.dense_compl ℝ).exists_between (show a<a+1 by linarith)
    have hAB := (le_max_left (max A B) (max (n:ℝ) (2*Real.pi))).trans_lt ht
    have hnπ := (le_max_right (max A B) (max (n:ℝ) (2*Real.pi))).trans_lt ht
    have hne := hA T ((le_max_left A B).trans hAB.le)
    rw [signedRanks_eq] at hne
    have hgood := hB T ((le_max_right A B).trans hAB.le)
    rw [loss_eq_one_sub hne] at hgood
    have hsome : (retained T (2*n) (band T r)).Nonempty := by
      by_contra hz
      simp [Finset.not_nonempty_iff_eq_empty.mp hz] at hgood
    obtain ⟨j,hj⟩ := hsome
    exact ⟨T,j,(le_max_left _ _).trans_lt hnπ,(le_max_right _ _).trans_lt hnπ,hTE,hj⟩
  choose T j h using hchoose
  refine ⟨T,j,tendsto_atTop_mono (fun n => (h n).1.le) tendsto_natCast_atTop_atTop, ?_⟩
  intro n
  obtain ⟨_,hπ,hE',hj⟩ := h n
  refine ⟨hπ,hj,?_⟩
  intro s hs
  obtain ⟨hrank,hr,hmem⟩ := retained_readout hj hs
  have hm := (Finset.mem_filter.mp hmem).2
  change Real.log (2*T n)*|(orderedCopies (2*T n) ⟨j n+s,hr⟩).1.val.re-1/2| ≤
    Real.log (2*T n)*(1/((n:ℝ)+1)) at hm
  have hbig : 1 < 2*T n := by linarith [Real.pi_gt_three]
  refine ⟨hrank, by simpa [betaAt, hr] using le_of_mul_le_mul_left hm (Real.log_pos hbig), ?_⟩
  intro u hu hu0
  obtain ⟨hz,hj'⟩ := he (T n) hE' hπ u hu hu0
  exact ⟨hz,hj' (j n+s) hrank⟩

/-- Every open interval centered at 1/2 captures asymptotically all roots. -/
theorem near_center_tendsto_one {r : ℝ} (hr : 0 < r) :
    Tendsto (fun T => nearFraction T (1/2) r) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub (fixed_loss_tendsto 0 (half_pos hr))
  rw [sub_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
  · filter_upwards [eventually_anchor_nonempty,eventually_gt_atTop (1:ℝ)] with T hn ht
    rw [signedRanks_eq] at hn
    rw [loss_eq_one_sub hn, sub_sub_cancel]
    have hsub : retained T 0 (band T (r/2)) ⊆ nearRanks T (1/2) r := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨retained_subset _ _ _ hi,
        (retained_beta (by linarith) hi).trans_lt (by linarith)⟩
    exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (Nat.cast_nonneg _)
  · filter_upwards [eventually_anchor_nonempty] with T hn
    rw [signedRanks_eq] at hn
    have hd : 0 < ((ranks T).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hn
    apply (div_le_iff₀ hd).mpr
    rw [one_mul]
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ (ranks T))

/-- Every ball whose closure misses 1/2 has limiting occurrence mass zero. -/
theorem separated_neighborhood_tendsto_zero {b r : ℝ} (hsep : r < |b-1/2|) :
    Tendsto (fun T => nearFraction T b r) atTop (𝓝 0) := by
  let δ := |b-1/2|-r
  have hδ : 0 < δ := sub_pos.mpr hsep
  apply squeeze_zero' (Eventually.of_forall (fun T => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) _ (fixed_loss_tendsto 0 hδ)
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
  have hsub : nearRanks T b r ⊆ ranks T \ retained T 0 (band T δ) := by
    intro i hi
    obtain ⟨hir,hib⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_sdiff.mpr ⟨hir,?_⟩
    intro hgood
    have hi0 := retained_beta (by linarith : 1 < 2*T) hgood
    have htriangle : |b-(1/2:ℝ)| ≤ |betaAt T i-b|+|betaAt T i-1/2| := by
      calc
        _ ≤ |b-betaAt T i|+|betaAt T i-1/2| := abs_sub_le _ _ _
        _ = _ := by rw [abs_sub_comm b]
    dsimp [δ] at hi0
    linarith
  have hc := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset (retained_subset T 0 (band T δ))] at hc
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)

/-- The only horizontally recurrent value is 1/2. This criterion needs
neither stationarity nor a common subsequence for different neighborhoods. -/
theorem recurrentBeta_iff (b : ℝ) : recurrentBeta b ↔ b = 1/2 := by
  constructor
  · intro h
    by_contra hb
    let r := |b-1/2|/2
    have hp := abs_pos.mpr (sub_ne_zero.mpr hb)
    obtain ⟨η,hη,hfreq⟩ := h r (half_pos hp)
    apply hfreq
    exact ((separated_neighborhood_tendsto_zero (b := b) (r := r) (by dsimp [r]; linarith)).eventually_lt_const hη).mono
      (fun _ hlt => not_le.mpr hlt)
  · rintro rfl r hr
    refine ⟨1/2,by norm_num,?_⟩
    exact ((near_center_tendsto_one hr).eventually_const_lt (by norm_num : (1/2:ℝ) < 1)).mono
      (fun _ h => h.le) |>.frequently

/-- Positive upper recurrence of each original horizontal mark is exactly
the missing all-zero hypothesis. Each zero and radius may use its own heights. -/
theorem all_original_marks_recurrent_iff :
    (∀ T : ℝ, ∀ ρ ∈ cutoff T, recurrentBeta ρ.re) ↔ RiemannHypothesis := by
  simp_rw [recurrentBeta_iff]
  exact MontgomeryFormFactor.cofinal_fejer_critical_line_iff.symm.trans
    MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH

#print axioms cofinal_supported_blocks
#print axioms recurrentBeta_iff
#print axioms all_original_marks_recurrent_iff

#print axioms tuned_ingham_block_loss
#print axioms ingham_block_loss
#print axioms selberg_block_loss
#print axioms retained_density_of_bound
end RiemannResearch.Analysis.DyadicSupportedAnchors
