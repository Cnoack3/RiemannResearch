import RiemannResearch.Analysis.DyadicTieHeightAverage

/-!
# Geometric height samples for horizontal multiplicity

At frequency zero, the height average of the signed contour assigns each
ordered distinct-label tie the weight `jumpWeight`. We give the exact
remainder on a prescribed block, optimize the lower weight over a block of
fixed multiplicative width, and pass from a single geometric sampling
sequence to the full horizontal multiplicity hypothesis. The multiplicities
are those of actual zeta ordinates, including off-line occurrences.

For the horizontal multiplicity convention see Goldston, Lee, Schettler and
Suriajaya, *Pair Correlation Conjecture for the Zeros of the Riemann
Zeta-function I*, §7, <https://arxiv.org/abs/2503.15449>.
-/

noncomputable section
open Filter Asymptotics Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.DyadicHMHContour
open ActualZeroOrdinate ActualZeroCollisionCertificate DyadicAnchoredSinePairs

/-- For a block with multiplicative width b, align the two endpoints at
the same value of the triangular sampling weight. -/
def meshStart (b : ℝ) : ℝ := 6 / (b+2)
/-- Largest uniform lower weight attainable over a block of ratio b. -/
def meshFloor (b : ℝ) : ℝ := (4-b) / (b+2)

theorem mesh_weight_geometry {b : ℝ} (hb : 1 < b) (h4 : b < 4) :
    1 < meshStart b ∧ meshStart b < 2 ∧
    2 < b*meshStart b ∧ b*meshStart b < 4 ∧
    0 < meshFloor b ∧
    meshStart b - 1 = meshFloor b ∧ 2 - b*meshStart b/2 = meshFloor b := by
  have hd : 0 < b+2 := by linarith
  dsimp [meshStart, meshFloor]
  constructor
  · exact (lt_div_iff₀ hd).2 (by linarith)
  constructor
  · exact (div_lt_iff₀ hd).2 (by linarith)
  constructor
  · rw [← mul_div_assoc]
    exact (lt_div_iff₀ hd).2 (by linarith)
  constructor
  · rw [← mul_div_assoc]
    exact (div_lt_iff₀ hd).2 (by linarith)
  constructor
  · exact div_pos (by linarith) hd
  constructor <;> field_simp [hd.ne'] <;> ring

theorem jumpWeight_ge_meshFloor {b x : ℝ} (hb : 1 < b) (h4 : b < 4)
    (hx : meshStart b ≤ x) (hy : x ≤ b * meshStart b) :
    meshFloor b ≤ jumpWeight x := by
  obtain ⟨_,_,_,_,_,hleft,hright⟩ := mesh_weight_geometry hb h4
  unfold jumpWeight
  apply le_trans _ (le_max_right _ _)
  by_cases h : x ≤ 2
  · rw [min_eq_right h, max_eq_left (by linarith : x/2 ≤ 1)]
    linarith only [hx, hleft]
  · rw [min_eq_left (by linarith : 2 ≤ x), max_eq_right (by linarith : 1 ≤ x/2)]
    linarith only [hy, hright]

theorem jumpWeight_mesh_optimal {b : ℝ} (hb : 1 < b) (h4 : b < 4) (a : ℝ) :
    min (jumpWeight a) (jumpWeight (b*a)) ≤ meshFloor b := by
  obtain ⟨_,_,_,_,hp,hl,hr⟩ := mesh_weight_geometry hb h4
  by_cases ha : a ≤ meshStart b
  · apply (min_le_left _ _).trans
    unfold jumpWeight
    apply max_le hp.le
    linarith only [min_le_right (2:ℝ) a, le_max_left (1:ℝ) (a/2), ha, hl]
  · apply (min_le_right _ _).trans
    unfold jumpWeight
    apply max_le hp.le
    have hm := mul_le_mul_of_nonneg_left (le_of_not_ge ha) (show 0 ≤ b by linarith)
    linarith only [min_le_left (2:ℝ) (b*a), le_max_right (1:ℝ) (b*a/2), hm, hr]

theorem jumpWeight_mesh_blind {b : ℝ} (hb : 4 ≤ b) (a : ℝ) :
    min (jumpWeight a) (jumpWeight (b*a)) = 0 := by
  apply le_antisymm _ (le_min (le_max_left _ _) (le_max_left _ _))
  by_cases ha : a ≤ 1
  · apply (min_le_left _ _).trans
    apply max_le le_rfl
    linarith only [min_le_right (2:ℝ) a, le_max_left (1:ℝ) (a/2), ha]
  · apply (min_le_right _ _).trans
    apply max_le le_rfl
    have hba : 4 ≤ b*a := hb.trans (le_mul_of_one_le_right (by linarith : 0 ≤ b)
      (le_of_lt (lt_of_not_ge ha)))
    linarith only [min_le_left (2:ℝ) (b*a), le_max_right (1:ℝ) (b*a/2), hba]

/-- At ratio at least four, every point of the geometric grid gets exactly
zero triangular weight at every sampled height. This concerns point-mass
detection by the weight itself. -/
theorem jumpWeight_geometric_sites_eq_zero {b : ℝ} (hb : 4 ≤ b) (n m : ℕ) :
    jumpWeight (b^n/b^m) = 0 := by
  have hb1 : 1 ≤ b := by linarith
  have hb0 : 0 < b := zero_lt_one.trans_le hb1
  have hpos : 0 < b^m := pow_pos hb0 m
  unfold jumpWeight
  apply max_eq_left
  by_cases h : n ≤ m
  · have hu : b^n/b^m ≤ 1 := (div_le_one hpos).2 (pow_le_pow_right₀ hb1 h)
    linarith only [hu, min_le_right (2:ℝ) (b^n/b^m), le_max_left (1:ℝ) ((b^n/b^m)/2)]
  · have hp := pow_le_pow_right₀ (a := b) hb1 (show m+1 ≤ n by omega)
    rw [pow_succ] at hp
    have hl : 4 ≤ b^n/b^m :=
      hb.trans ((le_div_iff₀ hpos).2 (by simpa only [mul_comm] using hp))
    linarith only [hl, min_le_left (2:ℝ) (b^n/b^m), le_max_right (1:ℝ) ((b^n/b^m)/2)]

/-- Subtract the block with coefficient k from the triangular weight at each
actual ordinate. This equality retains both exterior tails and the interior
weight in excess of k. -/
theorem eventually_averagedJumpCount_box_remainder :
    ∀ᶠ T : ℝ in atTop, ∀ {l r : ℝ}, l ≤ r → r ≤ 4*T → ∀ k : ℝ,
      averagedJumpCount T = k * (prefixTies r - prefixTies l) +
        ∑ t ∈ actualOrdinateSupport (4*T),
          (jumpWeight (t/T) - if l < t ∧ t ≤ r then k else 0) *
            (actualOrdinateMultiplicity (4*T) t *
              (actualOrdinateMultiplicity (4*T) t - 1) : ℕ) := by
  filter_upwards [eventually_averagedJumpCount_eq_weighted_ties] with T hT
  intro l r hl hr k
  rw [hT, prefixTies_sub_eq_sum hl hr, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : l < t ∧ t ≤ r
  · simp only [if_pos h]
    ring
  · simp [h]

/-- A single height average controls all ties on the optimally shifted
multiplicative block. The constant is uniform over its ordinates. -/
theorem eventually_meshFloor_mul_ties_le {b : ℝ} (hb : 1 < b) (h4 : b < 4) :
    ∀ᶠ T : ℝ in atTop,
      meshFloor b * (prefixTies (b * meshStart b * T) - prefixTies (meshStart b * T)) ≤
        averagedJumpCount T := by
  obtain ⟨ha, _, _, hr, _, _, _⟩ := mesh_weight_geometry hb h4
  filter_upwards [eventually_averagedJumpCount_box_remainder, eventually_gt_atTop (0:ℝ)]
    with T he ht
  have hband : meshStart b * T ≤ b * meshStart b * T :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by linarith : 0 ≤ meshStart b) hb.le) ht.le
  rw [he hband (mul_le_mul_of_nonneg_right hr.le ht.le) (meshFloor b)]
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro t _
  apply mul_nonneg _ (Nat.cast_nonneg _)
  apply sub_nonneg.mpr
  split_ifs with h
  · exact jumpWeight_ge_meshFloor hb h4 ((le_div_iff₀ ht).2 h.1.le) ((div_le_iff₀ ht).2 h.2)
  · exact le_max_left _ _

/-- Small geometric increments of a nonnegative increasing prefix control all
real cutoffs. The comparison scale is the actual counting scale T log T. -/
private theorem prefix_small_of_geometric_increments {E : ℝ → ℝ}
    (hmono : Monotone E) (hn : ∀ t, 0 ≤ E t)
    {a b : ℝ} (ha : 1 ≤ a) (hb : 1 < b)
    (hstep : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
      E (a*b^(n+1)) - E (a*b^n) ≤ η * (b^n * Real.log (b^n))) :
    Tendsto (fun T : ℝ => E T / (T * Real.log T)) atTop (𝓝 0) := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hb0 : 0 < b := zero_lt_one.trans hb
  let g (n : ℕ) := b^n * Real.log (b^n)
  have hg (n : ℕ) : 0 ≤ g n :=
    mul_nonneg (pow_nonneg hb0.le _) (Real.log_nonneg (one_le_pow₀ hb.le))
  have hinc (n : ℕ) : (b-1) * g n ≤ g (n+1) - g n := by
    have hlog := Real.log_le_log (pow_pos hb0 n) (pow_le_pow_right₀ hb.le (Nat.le_succ n))
    have hprod := mul_le_mul_of_nonneg_left hlog (pow_nonneg hb0.le (n+1))
    dsimp only [g]
    rw [pow_succ] at hprod ⊢
    linarith only [hprod]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let d := ε / (4*b)
  have hd : 0 < d := div_pos hε (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hstep (d*(b-1)) (mul_pos hd (sub_pos.mpr hb)))
  have hind (n : ℕ) (hnN : N ≤ n) :
      E (a*b^n) ≤ E (a*b^N) + d*g n := by
    induction n, hnN using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (mul_nonneg hd.le (hg N))
    | succ n hnN ih =>
      have hs := hN n hnN
      change E (a*b^(n+1)) - E (a*b^n) ≤ (d*(b-1))*g n at hs
      have hdiff := mul_le_mul_of_nonneg_left (hinc n) hd.le
      linarith only [ih, hs, hdiff]
  filter_upwards [eventually_ge_atTop (a*b^N), eventually_ge_atTop b,
    Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_gt_atTop (E (a*b^N)/(ε/2))]
    with T hTN hTb hlogT hconst
  have ht : 0 < T := hb0.trans_le hTb
  have haT : a ≤ T := (le_mul_of_one_le_right ha0.le (one_le_pow₀ hb.le)).trans hTN
  obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near ((one_le_div ha0).2 haT) hb
  have hlo' : b^n * a ≤ T := (le_div_iff₀ ha0).mp hlo
  have hhi' : T < b^(n+1) * a := (div_lt_iff₀ ha0).mp hhi
  have hnN : N ≤ n+1 := by
    by_contra! h
    have hr := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb.le h.le) ha0.le
    linarith only [hr, hhi', hTN]
  have hnT : b^n ≤ T := (le_mul_of_one_le_right (pow_nonneg hb0.le _) ha).trans hlo'
  have hn1 : b^(n+1) ≤ b*T := by
    rw [pow_succ, mul_comm b T]
    exact mul_le_mul_of_nonneg_right hnT hb0.le
  have hlog : Real.log (b^(n+1)) ≤ 2 * Real.log T := by
    have hu := Real.log_le_log (pow_pos hb0 _) hn1
    rw [Real.log_mul hb0.ne' ht.ne'] at hu
    linarith only [hu, Real.log_le_log hb0 hTb]
  have hs : g (n+1) ≤ (2*b) * (T*Real.log T) := by
    change b^(n+1) * Real.log (b^(n+1)) ≤ _
    have hu := mul_le_mul hn1 hlog (Real.log_nonneg (one_le_pow₀ hb.le)) (mul_nonneg hb0.le ht.le)
    linarith only [hu]
  have hE : E T ≤ E (a*b^N) + d * ((2*b)*(T*Real.log T)) :=
    (hmono (by simpa only [mul_comm a] using hhi'.le)).trans
      ((hind (n+1) hnN).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs hd.le)))
  have hc : E (a*b^N) < (ε/2) * (T*Real.log T) := by
    have hsmall := (div_lt_iff₀ (half_pos hε)).mp hconst
    have hmul := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right ht.le hlogT) (half_pos hε).le
    linarith only [hsmall, hmul]
  have hd' : d*(2*b) = ε/2 := by dsimp [d]; field_simp [hb0.ne'] <;> ring
  rw [← mul_assoc, hd'] at hE
  have hden := mul_pos ht (zero_lt_one.trans_le hlogT)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hn T) hden.le), div_lt_iff₀ hden]
  linarith only [hE, hc]

/-- An eventual upper bound on the increments at the mesh points gives HMH
when its coefficient can be made arbitrarily small relative to dyadic mass. -/
private theorem hmh_of_mesh_increments {a b : ℝ} (ha : 1 ≤ a) (hb : 1 < b)
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
      prefixTies (a*b^(n+1)) - prefixTies (a*b^n) ≤ η * mass (block (b^n))) :
    (fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ)^2)
        ~[atTop] (fun T => (Ncount 0 T : ℝ)) := by
  have hpow : Tendsto (fun n : ℕ => b^n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hb
  obtain ⟨_, C, _, hC, hmass⟩ := DyadicZeroWasserstein.dyadic_mass_bounds
  have hE := prefix_small_of_geometric_increments (E := prefixTies) monotone_prefix_ties
    (fun _ => Nat.cast_nonneg _) ha hb (by
      intro η hη
      filter_upwards [h (η/C) (div_pos hη hC), hpow.eventually hmass] with n hs hm
      have hpn := pow_pos (zero_lt_one.trans hb) n
      have hD : mass (block (b^n)) ≤ C * b^n * Real.log (b^n) := by
        simpa only [block_mass hpn.le, DyadicZeroWasserstein.mass] using hm.2
      apply hs.trans ((mul_le_mul_of_nonneg_left hD (div_nonneg hη.le hC.le)).trans_eq ?_)
      field_simp [hC.ne'] <;> ring)
  have hN : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / (T * Real.log T))
      atTop (𝓝 (1 / (2*Real.pi))) := by
    apply (tendsto_count_div_mainTerm.div_const (2*Real.pi)).congr
    intro T
    change (Ncount 0 T : ℝ) / (T*Real.log T/(2*Real.pi)) / (2*Real.pi) = _
    rw [div_div, div_mul_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)]
  apply horizontalMultiplicity_iff_excess_ratio.mpr
  have hz := hE.div hN (by positivity : (1:ℝ)/(2*Real.pi) ≠ 0)
  rw [zero_div] at hz
  apply hz.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ), eventually_count_pos] with T ht hNpos
  change (prefixTies T/(T*Real.log T))/((Ncount 0 T : ℝ)/(T*Real.log T)) = _
  have hden : T*Real.log T ≠ 0 := (mul_pos (zero_lt_one.trans ht) (Real.log_pos ht)).ne'
  have hN0 : (Ncount 0 T : ℝ) ≠ 0 := by exact_mod_cast hNpos.ne'
  field_simp [hden, hN0, (Real.log_pos ht).ne', (zero_lt_one.trans ht).ne']

/-- Evaluating the unaveraged zero-gap jump at the individual heights b^n
already suffices when the blocks (b^n,2*b^n] cover all large heights. -/
theorem hmh_iff_geometric_signed_jump {b : ℝ} (hb : 1 < b) (h2 : b ≤ 2) :
    ((fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ)^2)
        ~[atTop] (fun T => (Ncount 0 T : ℝ))) ↔
      Tendsto (fun n : ℕ => DyadicPrimeGapZeroMode.horizontalMean (b^n) 0 0) atTop (𝓝 1) := by
  have hpow := tendsto_pow_atTop_atTop_of_one_lt hb
  constructor
  · intro hh
    exact (hmh_iff_signed_jump.mp hh).comp hpow
  · intro h
    apply hmh_of_mesh_increments (a := 1) le_rfl hb
    intro η hη
    have hsmall := h.eventually_lt_const (show 1 < 1+η by linarith)
    filter_upwards [hsmall, hpow.eventually eventually_jump_difference] with n hs he
    have hstep : b^(n+1) ≤ 2*b^n := by
      rw [pow_succ, mul_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left h2 (pow_nonneg (zero_lt_one.trans hb).le _)
    simpa only [one_mul] using calc
      prefixTies (b^(n+1)) - prefixTies (b^n) ≤ prefixTies (2*b^n) - prefixTies (b^n) :=
        sub_le_sub_right (monotone_prefix_ties hstep) _
      _ = _ := he.symm
      _ ≤ η * mass (block (b^n)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hs]) (mass_nonneg _)

/-- On the same mesh the signed central-strip increment is an equivalent
arithmetical test. The Ingham error at the two endpoints tends to zero. -/
theorem hmh_iff_geometric_central_difference {b : ℝ} (hb : 1 < b) (h2 : b ≤ 2) :
    ((fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ)^2)
        ~[atTop] (fun T => (Ncount 0 T : ℝ))) ↔
      Tendsto (fun n : ℕ => (centralExcess (2*b^n) - centralExcess (b^n)) /
        mass (block (b^n))) atTop (𝓝 0) := by
  have hpow := tendsto_pow_atTop_atTop_of_one_lt hb
  obtain ⟨K, _, hbound⟩ := signed_jump_central_error
  let J := fun n : ℕ => DyadicPrimeGapZeroMode.horizontalMean (b^n) 0 0
  let F := fun n : ℕ => (centralExcess (2*b^n) - centralExcess (b^n)) / mass (block (b^n))
  have herr : Tendsto (fun n => J n - 1 - F n) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ((Real.tendsto_log_atTop.const_div_atTop K).comp hpow)
    filter_upwards [hpow.eventually hbound] with n hn
    simpa only [J, F, Function.comp_apply, Real.norm_eq_abs] using hn
  rw [hmh_iff_geometric_signed_jump hb h2]
  change Tendsto J atTop (𝓝 1) ↔ Tendsto F atTop (𝓝 0)
  constructor
  · intro hj
    have h := (hj.sub_const 1).sub herr
    simpa only [sub_self, sub_zero, sub_sub_cancel] using h
  · intro hf
    have h := (herr.add hf).add_const 1
    simpa only [sub_add_cancel, zero_add] using h

/-- The central difference may have either sign. Its eventual upper bounds
on the raw-jump mesh suffice, since the exact tie count is nonnegative and
the outer-strip error vanishes. -/
theorem hmh_iff_geometric_central_upper {b : ℝ} (hb : 1 < b) (h2 : b ≤ 2) :
    ((fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ)^2)
        ~[atTop] (fun T => (Ncount 0 T : ℝ))) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        (centralExcess (2*b^n) - centralExcess (b^n)) / mass (block (b^n)) ≤ ε := by
  constructor
  · intro hh ε hε
    exact ((hmh_iff_geometric_central_difference hb h2).mp hh).eventually_le_const hε
  · intro hu
    apply (hmh_iff_geometric_signed_jump hb h2).mpr
    have hpow := tendsto_pow_atTop_atTop_of_one_lt hb
    obtain ⟨K, _, hbound⟩ := signed_jump_central_error
    have hlog := (Real.tendsto_log_atTop.const_div_atTop K).comp hpow
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hu (ε/2) (half_pos hε), hpow.eventually hbound,
      hlog.eventually_lt_const (half_pos hε), hpow.eventually eventually_ties_eq_horizontal]
      with n hcentral he hsmall ht
    have hn := tieMean_nonneg (b^n)
    rw [ht] at hn
    rw [Real.dist_eq, abs_of_nonneg hn]
    have hab := (le_abs_self _).trans he
    change K/Real.log (b^n) < ε/2 at hsmall
    linarith only [hcentral, hab, hsmall]

/-- The full horizontal multiplicity hypothesis is equivalent to decay of the
actual signed height averages on any one geometric mesh of ratio 1 < b < 4. -/
theorem hmh_iff_geometric_averagedJump {b : ℝ} (hb : 1 < b) (h4 : b < 4) :
    ((fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ)^2)
        ~[atTop] (fun T => (Ncount 0 T : ℝ))) ↔
      Tendsto (fun n : ℕ => averagedJumpCount (b^n) / mass (block (b^n))) atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ => b^n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hb
  constructor
  · intro hh
    have h := (hmh_iff_signed_jump.mp hh).sub_const 1
    rw [sub_self] at h
    have ht : Tendsto tieMean atTop (𝓝 0) :=
      h.congr' (eventually_ties_eq_horizontal.mono fun _ he => he.symm)
    exact (ties_vanish_iff_averagedJump.mp ht).comp hpow
  · intro hsample
    obtain ⟨hs, _, _, _, hk, _, _⟩ := mesh_weight_geometry hb h4
    apply hmh_of_mesh_increments hs.le hb
    intro η hη
    filter_upwards [hsample.eventually_lt_const (mul_pos hk hη), hpow.eventually block_mass_pos,
      hpow.eventually (eventually_meshFloor_mul_ties_le hb h4)] with n hr hd hw
    have he : b * meshStart b * b^n = meshStart b * b^(n+1) := by rw [pow_succ]; ring
    rw [he] at hw
    apply le_of_mul_le_mul_left _ hk
    calc
      meshFloor b * (prefixTies (meshStart b*b^(n+1)) - prefixTies (meshStart b*b^n))
          ≤ averagedJumpCount (b^n) := hw
      _ ≤ (meshFloor b*η) * mass (block (b^n)) := ((div_lt_iff₀ hd).mp hr).le
      _ = meshFloor b * (η * mass (block (b^n))) := mul_assoc _ _ _

/-- Only the two prefix strips at the sampled heights are needed for this
one-sided sufficient condition. Each uses its own Ingham width. -/
theorem hmh_of_geometric_central_upper {b : ℝ} (hb : 1 < b) (h4 : b < 4)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (centralExcess (4*b^n) - centralExcess (b^n)) / mass (block (b^n)) ≤ ε) :
    (fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ)^2)
        ~[atTop] (fun T => (Ncount 0 T : ℝ)) := by
  apply (hmh_iff_geometric_averagedJump hb h4).mpr
  have hpow : Tendsto (fun n : ℕ => b^n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hb
  obtain ⟨K, _, hu⟩ := averagedJumpCount_central_upper
  have hlog := (Real.tendsto_log_atTop.const_div_atTop K).comp hpow
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hpow.eventually eventually_averagedJumpCount_eq_weighted_ties,
    hpow.eventually hu, h (ε/2) (half_pos hε), hlog.eventually_lt_const (half_pos hε)]
    with n hw hupper hcentral hsmall
  have hn : 0 ≤ averagedJumpCount (b^n) := by
    rw [hw]
    exact Finset.sum_nonneg fun t _ => mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hn (mass_nonneg _))]
  change K/Real.log (b^n) < ε/2 at hsmall
  linarith only [hupper, hcentral, hsmall]

#print axioms eventually_averagedJumpCount_box_remainder
#print axioms jumpWeight_mesh_optimal
#print axioms hmh_iff_geometric_signed_jump
#print axioms jumpWeight_geometric_sites_eq_zero
#print axioms hmh_iff_geometric_central_difference
#print axioms hmh_iff_geometric_central_upper
#print axioms hmh_iff_geometric_averagedJump
#print axioms hmh_of_geometric_central_upper
end RiemannResearch.Analysis.DyadicHMHContour
