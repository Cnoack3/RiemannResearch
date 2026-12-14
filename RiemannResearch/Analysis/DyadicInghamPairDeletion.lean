import RiemannResearch.Analysis.DyadicHMHContour
import RiemannResearch.Analysis.ActualDyadicInghamStopLoss
import RiemannResearch.Analysis.PrimePhaseWindows
import RiemannResearch.Analysis.MontgomeryExceptionalPairs
import RiemannResearch.Analysis.MontgomeryLocalMass
import RiemannResearch.Analysis.ActualSelbergDensityInterpolation
import RiemannResearch.Analysis.ActualSelbergOne

/-!
# Pair deletion in a single dyadic strip

Every test uses the occurrence sample on (S,2S] and its original denominator.
A signed test of bounded magnitude on a fixed unfolded window is allowed.
In particular the singleton test counts ordered ties between distinct labels.
The horizontal multiplicity convention follows Goldston, Lee, Schettler and
Suriajaya, sections 7–8, <https://arxiv.org/abs/2503.15449>. The deletion
estimate uses the actual-zero Cauchy row bound in MontgomeryLocalMass.
-/

noncomputable section
open Filter Asymptotics Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.DyadicInghamPairDeletion
open ActualZeroOrdinate DyadicAnchoredSinePairs MontgomeryPositiveGap
open MontgomeryPoisson MontgomeryFormFactor MontgomeryLocalMass MontgomeryExceptionalPairs
open PrimeCountingWindow

private def toPrefix (S : ℝ) : Label (block S) ↪ Copies (2*S) where
  toFun i := ⟨⟨i.1.1,(Finset.mem_sdiff.mp i.1.2).1⟩,i.2⟩
  inj' := by
    rintro ⟨⟨z,hz⟩,i⟩ ⟨⟨w,hw⟩,j⟩ h
    have hv := congrArg (fun t : Copies (2*S) => t.1.1) h
    change z = w at hv
    subst w
    have hij : i = j := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    subst j
    rfl

private theorem toPrefix_val (S : ℝ) (i : Label (block S)) :
    ((toPrefix S i).1.1 : ℂ) = i.1.1 := rfl

open scoped Classical in
def kept (S d : ℝ) : Finset (Label (block S)) :=
  Finset.univ.filter (fun i => |i.1.1.re - 1/2| ≤ d)

open scoped Classical in
private def pairEntry (S : ℝ) (f : ℝ → ℝ) (e : Label (block S) × Label (block S)) : ℝ :=
  if e.1 = e.2 then 0 else f (unfoldingScale S * (e.2.1.1.im-e.1.1.1.im))

/-- Reduced ordered pair statistic after keeping both labels inside the strip.
A tied pair of different copies of the same root remains a genuine pair. -/
def retainedTest (S d : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∑ e ∈ kept S d ×ˢ kept S d, pairEntry S f e) / mass (block S)

/-- Exact signed error, with each incident ordered pair appearing once. -/
theorem deletion_eq_incident (S d : ℝ) (f : ℝ → ℝ) :
    anchoredTest S f - retainedTest S d f =
      (∑ e ∈ incident Finset.univ (Finset.univ \ kept S d), pairEntry S f e) / mass (block S) := by
  classical
  have hfull : anchoredTest S f =
      (∑ e ∈ (Finset.univ : Finset (Label (block S))) ×ˢ Finset.univ, pairEntry S f e) /
        mass (block S) := by
    rw [anchoredTest_eq_uniform_labels, label_card, Finset.sum_product]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_erase_add _ (fun j => pairEntry S f (i,j)) (Finset.mem_univ i)]
    simp only [pairEntry, eq_self, ite_true, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    rw [if_neg (Finset.ne_of_mem_erase hj).symm]
  have hcomp : Finset.univ \ (Finset.univ \ kept S d) = kept S d := by ext i; simp
  rw [hfull,retainedTest,← sub_div]
  simpa only [hcomp] using congrArg (fun v : ℝ => v / mass (block S))
    (signed_deletion_identity Finset.univ (Finset.univ \ kept S d) (Finset.subset_univ _)
      (pairEntry S f))

private theorem incident_le_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    (bad : Finset ι) (F : ι × ι → ℝ) (K : ι → ι → ℝ) {B : ℝ}
    (hF : ∀ i j, |F (i, j)| ≤ K i j) (hK : ∀ i j, 0 ≤ K i j)
    (hsym : ∀ i j, K i j = K j i) (hr : ∀ i, (∑ j, K i j) ≤ B) :
    |∑ e ∈ incident Finset.univ bad, F e| ≤ 2 * (bad.card : ℝ) * B := by
  classical
  let W := fun e : ι × ι => K e.1 e.2
  have hleft : (∑ e ∈ bad ×ˢ Finset.univ, W e) ≤ (bad.card : ℝ)*B := by
    rw [Finset.sum_product]
    exact (Finset.sum_le_sum (s := bad) fun i _ => hr i).trans_eq (by simp)
  have hright : (∑ e ∈ Finset.univ ×ˢ bad, W e) ≤ (bad.card : ℝ)*B := by
    rw [Finset.sum_product, Finset.sum_comm]
    calc
      _ = ∑ i ∈ bad, ∑ j, K i j := Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => hsym j i
      _ ≤ _ := (Finset.sum_le_sum (s := bad) fun i _ => hr i).trans_eq (by simp)
  have hu := Finset.sum_union_inter (s₁ := bad ×ˢ Finset.univ) (s₂ := Finset.univ ×ˢ bad) (f := W)
  have hpos : 0 ≤ ∑ e ∈ (bad ×ˢ Finset.univ) ∩ (Finset.univ ×ˢ bad), W e :=
    Finset.sum_nonneg fun e _ => hK _ _
  calc
    _ ≤ ∑ e ∈ incident Finset.univ bad, |F e| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ incident Finset.univ bad, W e := Finset.sum_le_sum fun e _ => hF e.1 e.2
    _ ≤ _ := by unfold incident; linarith only [hu,hpos,hleft,hright]

private theorem deleted_card_le {S : ℝ} (hS : 1 < S) (d : ℝ) :
    ((Finset.univ \ kept S d).card : ℝ) ≤ strictTail (2*S) d := by
  classical
  let E := Finset.univ \ kept S d
  have hT : 1 < 2*S := by linarith
  have hsub : E.map (toPrefix S) ⊆ Finset.univ \ centralStrip (2*S) (Real.log (2*S)*d) := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hp
    have hd : d < |i.1.1.re-1/2| := by simpa [E,kept] using hi
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro hb
    have hm := (Finset.mem_filter.mp hb).2
    change Real.log (2*S) * |((toPrefix S) i).1.1.re-1/2| ≤ Real.log (2*S)*d at hm
    rw [toPrefix_val] at hm
    exact (not_le.mpr (mul_lt_mul_of_pos_left hd (Real.log_pos hT))) hm
  rw [← horizontal_strip_outside_card hT d]
  exact_mod_cast (Finset.card_map (toPrefix S)).symm.trans_le (Finset.card_le_card hsub)

private theorem block_row (S y : ℝ) :
    (∑ i : Label (block S), cauchyWeight (y-i.1.1.im)) ≤
      ∑ i : Copies (2*S), cauchyWeight (y-copyOrdinate (2*S) i) := by
  classical
  let F := fun i : Copies (2*S) => cauchyWeight (y-copyOrdinate (2*S) i)
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ((Finset.univ : Finset (Label (block S))).map (toPrefix S)))
    (f := F) (fun i _ _ => cauchyWeight_nonneg _)
  simp only [Finset.sum_map, F, copyOrdinate, toPrefix_val] at h
  exact h

/-- Absolute deletion estimate uniform over the width and all signed test
functions supported on [-R,R] with a common supremum bound M. -/
theorem eventually_deletion_le_tail (R M : ℝ) (hM : 0 ≤ M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ S : ℝ in atTop, ∀ d : ℝ, ∀ f : ℝ → ℝ,
      (∀ u, |f u| ≤ M) → (∀ u, R < |u| → f u = 0) →
      |anchoredTest S f - retainedTest S d f| ≤
        B * Real.log (2*S+3) * strictTail (2*S) d / mass (block S) := by
  classical
  obtain ⟨C,hC,hrow⟩ := exists_actual_cauchy_row_bound
  refine ⟨4*M*C,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),block_mass_pos,scale_grow.eventually_ge_atTop R]
    with S hS hmass hscale
  intro d f hf hsupp
  have hscale0 := scale_pos hS
  let K := fun i j : Label (block S) => 2*M*cauchyWeight (i.1.1.im-j.1.1.im)
  have hK i j : 0 ≤ K i j := mul_nonneg (by positivity) (cauchyWeight_nonneg _)
  have hsym i j : K i j = K j i := by
    dsimp [K]
    rw [← cauchyWeight_neg (j.1.1.im-i.1.1.im),neg_sub]
  have hentry (i j : Label (block S)) : |pairEntry S f (i,j)| ≤ K i j := by
    by_cases he : i = j
    · simpa [pairEntry,he] using hK j j
    let v := j.1.1.im-i.1.1.im
    have hflip : i.1.1.im-j.1.1.im = -v := by dsimp [v]; ring
    by_cases hv : |v| ≤ 1
    · have hsq : v^2 ≤ 1 := by nlinarith only [sq_abs v, mul_self_le_mul_self (abs_nonneg v) hv]
      have hwt : 1 ≤ 2*cauchyWeight (i.1.1.im-j.1.1.im) := by
        rw [hflip,cauchyWeight_neg,cauchyWeight,← mul_div_assoc]
        apply (le_div_iff₀ (by positivity)).mpr
        linarith only [hsq]
      simp only [pairEntry, if_neg he]
      calc
        _ ≤ M := hf _
        _ = M*1 := (mul_one M).symm
        _ ≤ _ := (mul_le_mul_of_nonneg_left hwt hM).trans_eq (by dsimp [K]; ring)
    · have hlarge : R < |unfoldingScale S*v| := by
        rw [abs_mul,abs_of_pos hscale0]
        exact hscale.trans_lt (lt_mul_of_one_lt_right hscale0 (lt_of_not_ge hv))
      have hz := hsupp _ hlarge
      simpa [pairEntry,he,v] using (show |f (unfoldingScale S*v)| ≤ K i j by
        rw [hz,abs_zero]; exact hK i j)
  have hr (i : Label (block S)) : (∑ j, K i j) ≤ (2*M)*(C*Real.log (2*S+3)) := by
    dsimp [K]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((block_row S i.1.1.im).trans
      (hrow (2*S) (by linarith) i.1.1.im)) (by positivity)
  have h := incident_le_rows (Finset.univ \ kept S d) (pairEntry S f) K hentry hK hsym hr
  rw [deletion_eq_incident,abs_div,abs_of_pos hmass]
  apply div_le_div_of_nonneg_right _ hmass.le
  apply h.trans
  calc
    _ = (4*M*C*Real.log (2*S+3)) * ((Finset.univ \ kept S d).card : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (deleted_card_le hS d)
      (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))

/-- A cumulative logarithmic density loss of order p gives the same power
in the dyadic pair error. The denominator is the full dyadic count. -/
theorem deletion_of_density {a : ℝ} (ha : 0 < a) (p : ℕ) (hd : UniformLogLossDensity a p)
    (R M : ℝ) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ S : ℝ in atTop, ∀ x : ℝ, 0 ≤ x → ∀ f : ℝ → ℝ,
      (∀ u, |f u| ≤ M) → (∀ u, R < |u| → f u = 0) →
      |anchoredTest S f - retainedTest S (x/Real.log S) f| ≤
        K * (Real.log S)^p * Real.exp (-a*x) := by
  obtain ⟨C,H,hC,_,hcount⟩ := hd
  obtain ⟨B,hB,hdel⟩ := eventually_deletion_le_tail R M hM
  let c : ℝ := 1/(4*Real.pi)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨8*B*C*(2:ℝ)^p/c,by positivity,?_⟩
  filter_upwards [hdel,eventually_ge_atTop H,eventually_ge_atTop (4:ℝ),
    PrimePhaseWindows.eventually_dyadic_count_ge_log] with S hpair hH h4 hN
  intro x hx f hf hsupp
  let L := Real.log S
  let d := x/L
  have h1 : 1 < S := by linarith
  have hS : 0 < S := zero_lt_one.trans h1
  have hL : 0 < L := Real.log_pos h1
  have hd0 : 0 ≤ d := div_nonneg hx hL.le
  have hdx : L*d = x := by dsimp [d]; field_simp
  have h2S : S ≤ 2*S := by linarith
  have hcnt : c*S*L ≤ mass (block S) := by rw [block_mass hS.le]; exact hN
  have hmass : 0 < mass (block S) := (mul_pos (mul_pos hc hS) hL).trans_le hcnt
  have hlog : Real.log (2*S+3) ≤ 2*L := by
    calc
      _ ≤ Real.log (S*S) := Real.log_le_log (by positivity)
        (by nlinarith only [h4,sq_nonneg (S-2)])
      _ = _ := by rw [Real.log_mul hS.ne' hS.ne']; dsimp [L]; ring
  have h2L := (Real.log_le_log (by positivity : 0 < 2*S)
    (by linarith : 2*S ≤ 2*S+3)).trans hlog
  have hlog0 := Real.log_nonneg (show 1 ≤ 2*S by linarith)
  have hpow : (Real.log (2*S))^p ≤ (2:ℝ)^p * L^p :=
    (pow_le_pow_left₀ hlog0 h2L p).trans_eq (mul_pow _ _ _)
  have htail : strictTail (2*S) d ≤ (4*C*(2:ℝ)^p*S*L^p) * Real.exp (-a*x) := by
    by_cases hh : d ≤ 1/2
    · have hb := hcount (2*S) (hH.trans h2S) (1/2+d) ⟨by linarith,by linarith⟩
      rw [Real.rpow_natCast] at hb
      have hm := mul_le_mul_of_nonneg_right (Real.log_le_log hS h2S) hd0
      have harg : -(a*Real.log (2*S))*(1/2+d-1/2) ≤ -a*x := by
        have hle : x ≤ Real.log (2*S)*d := hdx.ge.trans hm
        linarith only [mul_le_mul_of_nonneg_left hle ha.le]
      have hmain := mul_le_mul
        (mul_le_mul_of_nonneg_left hpow (mul_nonneg hC (by positivity : 0 ≤ 2*S)))
        (Real.exp_le_exp.mpr harg) (Real.exp_pos _).le (by positivity)
      calc
        _ ≤ _ := strictTail_le_twice_inclusive (2*S) d hd0
        _ ≤ _ := mul_le_mul_of_nonneg_left (hb.trans hmain) (by norm_num : (0:ℝ) ≤ 2)
        _ = _ := by ring
    · have hz : strictTail (2*S) d = 0 := by
        unfold strictTail FiniteStrictTail.tail
        apply Finset.sum_eq_zero
        intro i _
        have hi : copyDisplacement (2*S) i < 1/2 := displacement_lt_half i.1.2
        simp [not_lt_of_ge (hi.le.trans (le_of_not_ge hh))]
      rw [hz]
      positivity
  apply (hpair d f hf hsupp).trans
  apply (div_le_iff₀ hmass).mpr
  calc
    _ ≤ (B*(2*L))*((4*C*(2:ℝ)^p*S*L^p)*Real.exp (-a*x)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hlog hB) htail
        (strictTail_nonneg _ _) (by positivity)
    _ = (8*B*C*(2:ℝ)^p/c*L^p*Real.exp (-a*x)) * (c*S*L) := by
      field_simp [hc.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcnt (by positivity)

/-- Actual unconditional deletion for every bounded test on a fixed unfolded window. -/
theorem unconditional_pair_deletion (R M : ℝ) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ S : ℝ in atTop, ∀ x : ℝ, 0 ≤ x → ∀ f : ℝ → ℝ,
      (∀ u, |f u| ≤ M) → (∀ u, R < |u| → f u = 0) →
      |anchoredTest S f - retainedTest S (x/Real.log S) f| ≤
        K * (Real.log S)^3 * Real.exp (-(4/3)*x) :=
  deletion_of_density (by norm_num : (0 : ℝ) < 4/3) 3 ingham_tangent_density_log_loss R M hM

/-- The one-log count gives one power of log in the pair error. -/
theorem oneLog_pair_deletion (h : DyadicInghamOneLog) (R M : ℝ) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ S : ℝ in atTop, ∀ x : ℝ, 0 ≤ x → ∀ f : ℝ → ℝ,
      (∀ u, |f u| ≤ M) → (∀ u, R < |u| → f u = 0) →
      |anchoredTest S f - retainedTest S (x/Real.log S) f| ≤
        K * Real.log S * Real.exp (-(4/3)*x) := by
  have hd := uniformLogLossDensity_of_uniformSelberg _
    (uniformSelbergDensity_four_thirds_of_dyadic_ingham_one_log h)
  simpa only [pow_one] using deletion_of_density (by norm_num : (0 : ℝ) < 4/3) 1
    (by simpa only [Nat.cast_one] using hd) R M hM

/-- Physical half-width for logarithmic density loss of order p. -/
def stripWidth (a : ℝ) (p : ℕ) (g : ℝ → ℝ) (S : ℝ) : ℝ :=
  (((p:ℝ)*Real.log (Real.log S)+g S)/a)/Real.log S

theorem moving_pair_deletion {a : ℝ} (ha : 0 < a) (p : ℕ) (hd : UniformLogLossDensity a p)
    (g : ℝ → ℝ) (hg : Tendsto g atTop atTop) (R M : ℝ) (hM : 0 ≤ M)
    (f : ℝ → ℝ) (hf : ∀ u, |f u| ≤ M) (hsupp : ∀ u, R < |u| → f u = 0) :
    Tendsto (fun S => anchoredTest S f - retainedTest S (stripWidth a p g S) f) atTop (𝓝 0) := by
  obtain ⟨K,_,hb⟩ := deletion_of_density ha p hd R M hM
  have hz : Tendsto (fun S => K*Real.exp (-(g S))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hg).const_mul K
  apply squeeze_zero_norm' _ hz
  filter_upwards [hb, hg.eventually_ge_atTop 0, Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with S h h0 hL
  let x := ((p:ℝ)*Real.log (Real.log S)+g S)/a
  have hx : 0 ≤ x := by
    have hll := Real.log_nonneg hL
    dsimp [x]
    positivity
  have hp : Real.exp ((p:ℝ)*Real.log (Real.log S)) = (Real.log S)^p := by
    rw [Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans_le hL)]
  rw [Real.norm_eq_abs]
  apply (h x hx f hf hsupp).trans_eq
  rw [← hp, mul_assoc, ← Real.exp_add]
  congr 2
  dsimp [x]
  field_simp
  <;> ring

/-- HMH is equivalent to decay of the retained singleton pair test at the
stated width whenever the indicated logarithmic density estimate is available. -/
theorem hmh_iff_retained_ties {a : ℝ} (ha : 0 < a) (p : ℕ) (hd : UniformLogLossDensity a p)
    (g : ℝ → ℝ) (hg : Tendsto g atTop atTop) :
    ((fun T : ℝ => ∑ τ ∈ ActualZeroCollisionCertificate.actualOrdinateSupport T,
        (ActualZeroCollisionCertificate.actualOrdinateMultiplicity T τ : ℝ)^2) ~[atTop]
      (fun T => (Ncount 0 T : ℝ))) ↔
      Tendsto (fun S => retainedTest S (stripWidth a p g S) (fun u => if u = 0 then 1 else 0))
        atTop (𝓝 0) := by
  let f := fun u : ℝ => if u = 0 then (1:ℝ) else 0
  have hf (u : ℝ) : |f u| ≤ 1 := by dsimp [f]; split_ifs <;> norm_num
  have hsupp (u : ℝ) (hu : 0 < |u|) : f u = 0 := by simp [f,abs_pos.mp hu]
  have hdel := moving_pair_deletion ha p hd g hg 0 1 zero_le_one f hf hsupp
  have hid := DyadicHMHContour.eventually_ties_eq_horizontal
  rw [DyadicHMHContour.hmh_iff_signed_jump]
  constructor
  · intro hh
    have hties : Tendsto tieMean atTop (𝓝 0) := by
      exact (show Tendsto (fun S => DyadicPrimeGapZeroMode.horizontalMean S 0 0 - 1)
        atTop (𝓝 0) by simpa using hh.sub_const 1).congr' (hid.mono fun _ h => h.symm)
    change Tendsto (fun S => retainedTest S (stripWidth a p g S) f) atTop (𝓝 0)
    simpa [tieMean,f] using hties.sub hdel
  · intro hh
    have ht : Tendsto tieMean atTop (𝓝 0) := by
      change Tendsto (fun S => anchoredTest S f) atTop (𝓝 0)
      simpa [f] using hdel.add hh
    have hsub : Tendsto (fun S => DyadicPrimeGapZeroMode.horizontalMean S 0 0 - 1)
        atTop (𝓝 0) := ht.congr' hid
    simpa using hsub.add_const 1

/-- For every bounded test in a fixed unfolded window, the square root
mollifier lowers the deletion cost to one logarithm at exponent one. -/
theorem selberg_pair_deletion (R M : ℝ) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ S : ℝ in atTop, ∀ x : ℝ, 0 ≤ x → ∀ f : ℝ → ℝ,
      (∀ u, |f u| ≤ M) → (∀ u, R < |u| → f u = 0) →
      |anchoredTest S f - retainedTest S (x/Real.log S) f| ≤
        K * Real.log S * Real.exp (-x) := by
  have hd := uniformLogLossDensity_of_uniformSelberg 1 uniformSelbergDensity_one
  simpa only [pow_one, neg_mul, one_mul] using deletion_of_density zero_lt_one 1
    (by simpa only [Nat.cast_one] using hd) R M hM

/-- At the improved half-width it remains to control ties inside the strip. -/
theorem hmh_iff_selberg_ties (g : ℝ → ℝ) (hg : Tendsto g atTop atTop) :
    ((fun T : ℝ => ∑ τ ∈ ActualZeroCollisionCertificate.actualOrdinateSupport T,
        (ActualZeroCollisionCertificate.actualOrdinateMultiplicity T τ : ℝ)^2) ~[atTop]
      (fun T => (Ncount 0 T : ℝ))) ↔
      Tendsto (fun S => retainedTest S ((Real.log (Real.log S) + g S) / Real.log S)
        (fun u => if u = 0 then 1 else 0)) atTop (𝓝 0) := by
  have hd := uniformLogLossDensity_of_uniformSelberg 1 uniformSelbergDensity_one
  simpa only [stripWidth, Nat.cast_one, one_mul, div_one] using
    hmh_iff_retained_ties zero_lt_one 1 (by simpa only [Nat.cast_one] using hd) g hg

/--
info: 'RiemannResearch.Analysis.DyadicInghamPairDeletion.hmh_iff_selberg_ties' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hmh_iff_selberg_ties

/-- The signed vertical estimate on the interior grid would imply both the
one-log count and HMH localization at the three-quarter coefficient. -/
theorem oneLog_and_hmh_reduction_of_signed_contour (h : DyadicInghamBand.GridSignedUpper)
    (g : ℝ → ℝ) (hg : Tendsto g atTop atTop) :
    DyadicInghamOneLog ∧
    (((fun T : ℝ => ∑ τ ∈ ActualZeroCollisionCertificate.actualOrdinateSupport T,
        (ActualZeroCollisionCertificate.actualOrdinateMultiplicity T τ : ℝ)^2) ~[atTop]
      (fun T => (Ncount 0 T : ℝ))) ↔
      Tendsto (fun S => retainedTest S (stripWidth (4/3) 1 g S) (fun u => if u = 0 then 1 else 0))
        atTop (𝓝 0)) := by
  have hc := DyadicInghamBand.oneLog_iff_gridSignedUpper.mpr h
  have hd := uniformLogLossDensity_of_uniformSelberg _
    (uniformSelbergDensity_four_thirds_of_dyadic_ingham_one_log hc)
  exact ⟨hc,hmh_iff_retained_ties (by norm_num : (0 : ℝ) < 4/3) 1
    (by simpa only [Nat.cast_one] using hd) g hg⟩

/--
info: 'RiemannResearch.Analysis.DyadicInghamPairDeletion.unconditional_pair_deletion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms unconditional_pair_deletion

/--
info: 'RiemannResearch.Analysis.DyadicInghamPairDeletion.oneLog_and_hmh_reduction_of_signed_contour' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms oneLog_and_hmh_reduction_of_signed_contour

end RiemannResearch.Analysis.DyadicInghamPairDeletion
