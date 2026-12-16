import RiemannResearch.RH.PrimeAiryGrid

/-!
# From the landscape inequality to the exact logarithmic cost

Source: C. Noack, Prime phases and the Airy sheet, Theorem 6, and
RiemannResearch/PrimeAiryRate.md. The one-point input is the asymptotic
in Baik, Buckingham and DiFranco (arXiv:0704.3636, eq. 16). The comparison
uses directed landscape composition (Dauvergne, Ortmann, Virág,
arXiv:1812.00309, Definition 10.1). Both inputs are explicit hypotheses.
-/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace RiemannResearch.RH.Burnol.PrimeAiryGrid

def normalizedCost (n : ℕ) (p : ℝ) : ℝ :=
  -12 * Real.log p / (Real.sqrt n)^3

/-- A property of a scalar distribution function. -/
structure SharpLeft (F : ℝ → ℝ) : Prop where
  positive : ∀ u, 0 < F u
  mono : Monotone F
  tail : Tendsto (fun x : ℝ => -12 * Real.log (F (-x)) / x^3) atTop (𝓝 1)

private theorem sqrt_top :
    Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem scaled_tail {F : ℝ → ℝ} (h : SharpLeft F) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => normalizedCost n (F (-(c * Real.sqrt n)))) atTop (𝓝 (c^3)) := by
  have hi := (h.tail.comp (sqrt_top.const_mul_atTop hc)).mul_const (c ^ 3)
  rw [one_mul] at hi
  refine hi.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold normalizedCost
  simp only [Function.comp_apply, mul_pow]
  field_simp

private theorem cost_mono (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    normalizedCost n b ≤ normalizedCost n a := by
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonpos_left (Real.log_le_log ha hab) (by norm_num)) (by positivity)

private theorem log_small :
    Tendsto (fun n : ℕ => 12 * Real.log (2 * ((n : ℝ)+1)) / (Real.sqrt n)^3)
      atTop (𝓝 0) := by
  have hl := (tendsto_const_nhds (x := (48:ℝ))).div_atTop sqrt_top
  refine squeeze_zero' ?_ ?_ hl
  · filter_upwards with n
    have h := Real.log_nonneg (show 1 ≤ 2*((n:ℝ)+1) by linarith [Nat.cast_nonneg (α:=ℝ) n])
    positivity
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  rw [show (Real.sqrt n)^3 = (n : ℝ) * Real.sqrt n by
        rw [pow_succ, Real.sq_sqrt (Nat.cast_nonneg _)],
      show 12 * Real.log (2 * ((n:ℝ)+1)) / ((n:ℝ) * Real.sqrt n) =
          12 * Real.log (2 * ((n:ℝ)+1)) / n / Real.sqrt n by ring]
  apply div_le_div_of_nonneg_right _ hp.le
  refine (div_le_iff₀ (by linarith : 0 < (n:ℝ))).mpr ?_
  linarith [Real.log_le_sub_one_of_pos (show 0 < 2*((n:ℝ)+1) by positivity)]

/-- With distinct cubic rates, the union error is at most half the main term. -/
theorem tail_separation {F : ℝ → ℝ} (h : SharpLeft F) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, 2 * ((n : ℝ)+1) * F (-(b * Real.sqrt n)) ≤
      F (-(a * Real.sqrt n)) := by
  have ht := (scaled_tail h (ha.trans hab)).sub log_small
  rw [sub_zero] at ht
  have hc : a^3 < b^3 := by gcongr
  filter_upwards [(scaled_tail h ha).eventually_lt ht hc] with n hn
  by_contra! hlt
  have hm := cost_mono n (h.positive _) hlt.le
  unfold normalizedCost at hm hn
  rw [Real.log_mul (by positivity) (h.positive _).ne', mul_add, add_div] at hm
  rw [neg_mul, neg_div, add_comm, ← sub_eq_add_neg] at hm
  exact hn.not_ge hm

theorem half_tail {F : ℝ → ℝ} (h : SharpLeft F) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => normalizedCost n (F (-(c * Real.sqrt n)) / 2))
      atTop (𝓝 (c^3)) := by
  have hcube : Tendsto (fun n : ℕ => (Real.sqrt n)^3) atTop atTop := by
    refine tendsto_atTop.2 fun x => ?_
    filter_upwards [sqrt_top.eventually (eventually_ge_atTop x),
      sqrt_top.eventually (eventually_ge_atTop 1)] with n hx hn
    have hp := mul_nonneg (sq_nonneg (Real.sqrt n)) (sub_nonneg.mpr hn)
    nlinarith only [hx, hn, hp, sq_nonneg (Real.sqrt n - 1)]
  have hsmall : Tendsto (fun n : ℕ => 12 * Real.log 2 / (Real.sqrt n)^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hcube
  have hsum := (scaled_tail h hc).add hsmall
  rw [add_zero] at hsum
  refine hsum.congr' (Eventually.of_forall fun n => ?_)
  simp only [normalizedCost]
  rw [Real.log_div (h.positive (-(c * Real.sqrt n))).ne' (by norm_num : (2:ℝ) ≠ 0)]
  ring

/-- Finite probability inequalities obtained by gluing two time intervals.
No asymptotic statement is assumed about the barrier probabilities. -/
structure GridBounds (s : ℕ) (F : ℝ → ℝ) (p : ℕ → ℝ) : Prop where
  unit : ∀ n, p n ≤ 1
  upper : ∀ n, 0 < n → p n ≤ F (1 - barrier s n)
  lower : ∀ n, 0 < n → ∀ r τ : ℝ, 0 < τ →
    F (-(barrier s n + r) / (1+τ) ^ (1/3 : ℝ)) -
      ((n:ℝ)+1) * F ((-r + 1 / τ) / τ ^ (1/3 : ℝ)) ≤ p n

variable {F : ℝ → ℝ} {p : ℕ → ℝ} {s : ℕ}

theorem grid_lower_tail (hs : 3 ≤ s) (h : SharpLeft F) (g : GridBounds s F p)
    {a : ℝ} (ha : Real.log (growth s) < a) :
    ∀ᶠ n : ℕ in atTop, F (-(a * Real.sqrt n)) / 2 ≤ p n := by
  have hnn := Real.log_nonneg (growth_ge_one s)
  have hap := hnn.trans_lt ha
  let δ := (a - Real.log (growth s))/3
  let b := a + 1
  have hd : 0 < δ := by unfold δ; linarith
  have hb : a < b := by unfold b; linarith
  have hbp := hap.trans hb
  let u := δ / b
  have hu : 0 < u := by unfold u; positivity
  have hbu : b * u = δ := mul_div_cancel₀ _ hbp.ne'
  let τ := u^3
  have hτ : 0 < τ := pow_pos hu 3
  have ht : τ ^ (1/3 : ℝ) = u := by
    unfold τ
    rw [← Real.rpow_natCast_mul hu.le]
    norm_num
  have hden : 1 ≤ (1+τ) ^ (1/3 : ℝ) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have hn := (barrier_rate hs).eventually (Iio_mem_nhds
    (show Real.log (growth s) < a - 2 * δ by unfold δ; linarith))
  filter_upwards [hn,tail_separation h hap hb,sqrt_top.eventually
    (eventually_ge_atTop ((1/τ)/δ)),eventually_gt_atTop 0] with n h1 h2 h3 hn'
  have hp : 0 < Real.sqrt n := by positivity
  have hm := (div_lt_iff₀ hp).mp h1
  have hc := (div_le_iff₀ hd).mp h3
  let r := δ * Real.sqrt n + 1/τ
  have hw : -(a * Real.sqrt n) ≤ -(barrier s n + r) / (1+τ) ^ (1/3 : ℝ) := by
    rw [le_div_iff₀ (zero_lt_one.trans_le hden)]
    have hprod := mul_le_mul_of_nonneg_left hden (mul_pos hap hp).le
    unfold r
    linarith only [hm,hc,hprod]
  have he : (-r + 1/τ) / τ ^ (1/3 : ℝ) = -(b * Real.sqrt n) := by
    rw [ht,div_eq_iff hu.ne']
    unfold r
    linear_combination Real.sqrt n * hbu
  have hlo := g.lower n hn' r τ hτ
  rw [he] at hlo
  linarith only [h.mono hw,hlo,h2]

theorem grid_upper_tail (hs : 3 ≤ s) (h : SharpLeft F) (g : GridBounds s F p)
    {a : ℝ} (ha : a < Real.log (growth s)) :
    ∀ᶠ n : ℕ in atTop, p n ≤ F (-(a * Real.sqrt n)) := by
  obtain ⟨b,hab,hb⟩ := exists_between ha
  filter_upwards [(barrier_rate hs).eventually (Ioi_mem_nhds hb),
      sqrt_top.eventually (eventually_ge_atTop (1/(b-a))),
      eventually_gt_atTop 0] with n h1 h2 hn
  apply (g.upper n hn).trans
  apply h.mono
  have hp : 0 < Real.sqrt n := by positivity
  have hm := (lt_div_iff₀ hp).mp h1
  have hc := (div_le_iff₀ (sub_pos.mpr hab)).mp h2
  linarith only [hm,hc]

theorem exact_grid_rate (hs : 3 ≤ s) (h : SharpLeft F) (g : GridBounds s F p) :
    (∀ᶠ n : ℕ in atTop, 0 < p n) ∧
    Tendsto (fun n => normalizedCost n (p n)) atTop (𝓝 (Real.log (growth s)^3)) := by
  let L := Real.log (growth s)
  have hl : 0 ≤ L := Real.log_nonneg (growth_ge_one s)
  have hp : ∀ᶠ n : ℕ in atTop, 0 < p n := by
    filter_upwards [grid_lower_tail hs h g (show L < L+1 by linarith)] with n hn
    exact lt_of_lt_of_le (half_pos (h.positive _)) hn
  refine ⟨hp,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro x hx
    change x < L^3 at hx
    by_cases hx' : x < 0
    · filter_upwards [hp] with n hn
      have he := cost_mono n hn (g.unit n)
      have hz : normalizedCost n 1 = 0 := by simp [normalizedCost]
      rw [hz] at he
      exact hx'.trans_le he
    have hlp : 0 < L := lt_of_le_of_ne hl (by
      intro he; rw [← he] at hx; norm_num at hx; exact hx' hx)
    have hc : Tendsto (fun a : ℝ => a^3) (𝓝[<] L) (𝓝 (L^3)) :=
      (continuousAt_id.pow 3).continuousWithinAt
    have hne : ∀ᶠ a in 𝓝[<] L, a < L := eventually_mem_nhdsWithin
    have hpos : ∀ᶠ a in 𝓝[<] L, 0 < a :=
      nhdsWithin_le_nhds (Ioi_mem_nhds hlp)
    obtain ⟨a,ha,hap,hxa⟩ := (hne.and (hpos.and (hc.eventually (Ioi_mem_nhds hx)))).exists
    filter_upwards [hp,grid_upper_tail hs h g ha,
      (scaled_tail h hap).eventually (Ioi_mem_nhds hxa)] with n hn h1 h2
    exact h2.trans_le (cost_mono n hn h1)
  · intro x hx
    change L^3 < x at hx
    have hc : Tendsto (fun a : ℝ => a^3) (𝓝[>] L) (𝓝 (L^3)) :=
      (continuousAt_id.pow 3).continuousWithinAt
    have hne : ∀ᶠ a in 𝓝[>] L, L < a := eventually_mem_nhdsWithin
    obtain ⟨a,ha,hax⟩ := (hne.and (hc.eventually (Iio_mem_nhds hx))).exists
    have ha' : 0 < a := hl.trans_lt ha
    filter_upwards [grid_lower_tail hs h g ha,
      (half_tail h ha').eventually (Iio_mem_nhds hax)] with n h1 h2
    exact (cost_mono n (half_pos (h.positive _)) h1).trans_lt h2

/-- For each finite mesh and extra duration the extension is allowed to
depend on the mesh and duration. The probability space and first slice
are fixed. No independence or arithmetic estimate is hidden here. -/
def LandscapeData {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Ω → ℝ → ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ τ : ℝ, 0 < τ → ∃ (B : Ω → ℕ → ℝ) (Z : Ω → ℝ),
    (∀ ω, ∀ j ≤ n, A ω ((j : ℝ) / n) - ((j : ℝ) / n) ^ 2 + B ω j ≤ Z ω) ∧
    (∀ j ≤ n, ∀ a, μ.real {ω | A ω ((j : ℝ) / n) ≤ a} = F a) ∧
    (∀ j ≤ n, ∀ a, μ.real {ω | B ω j ≤ a} =
      F ((a + ((j : ℝ) / n) ^ 2 / τ) / τ ^ (1/3 : ℝ))) ∧
    (∀ a, μ.real {ω | Z ω ≤ a} = F (a / (1+τ) ^ (1/3 : ℝ)))

theorem landscape_rate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Ω → ℝ → ℝ)
    (h : SharpLeft F) (ext : LandscapeData μ A F) (hs : 3 ≤ s) :
    (∀ᶠ n : ℕ in atTop, 0 < cdf μ A s n 0) ∧
    Tendsto (fun n => normalizedCost n (cdf μ A s n 0)) atTop
      (𝓝 (Real.log (growth s)^3)) := by
  refine exact_grid_rate (p := fun n => cdf μ A s n 0) hs h ⟨?_,?_,?_⟩
  · intro n
    exact measureReal_le_one
  · intro n hn
    obtain ⟨B,Z,hc,hf,hl,hw⟩ := ext n hn 1 zero_lt_one
    exact (cdf_sandwich μ A hn F h.mono B Z 1 1 zero_lt_one hc hf hl hw).2
  · intro n hn r τ ht
    obtain ⟨B,Z,hc,hf,hl,hw⟩ := ext n hn τ ht
    exact (cdf_sandwich μ A hn F h.mono B Z r τ ht hc hf hl hw).1

/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.scaled_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scaled_tail
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.tail_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tail_separation
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.half_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms half_tail
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.grid_lower_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms grid_lower_tail
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.grid_upper_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms grid_upper_tail
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.exact_grid_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exact_grid_rate
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.landscape_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms landscape_rate

end RiemannResearch.RH.Burnol.PrimeAiryGrid
