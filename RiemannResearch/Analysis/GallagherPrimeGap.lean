import RiemannResearch.Analysis.GallagherArithmeticInput
import RiemannResearch.Analysis.PrimeGapVoidDifference
import RiemannResearch.NumberTheory.PrimeNumberTheorem.Consequences

/-! # Exponential forward prime gaps from integer-anchor void probabilities

Secants of the finite void frequency squeeze the prime-rooted survival
function. The prime number theorem supplies its normalization; primes up to
X^θ, θ < 1, have vanishing mass. This gives the actual scale log p at each
anchor. Only void probabilities at fixed positive widths enter the transfer.
-/

noncomputable section
open Finset Filter Asymptotics
open scoped BigOperators Topology Classical
namespace RiemannResearch.Analysis.PrimeGapVoid
open PrimeTupleCountLaws LogarithmicPrimePairs
open RiemannResearch.NumberTheory.PrimeNumberTheorem

def IntegerVoidLaw : Prop := ∀ t : ℝ, 0 < t →
  Tendsto (fun X : ℕ => countMass (Finset.Ioc 0 X) (fun _ => shiftWidth t X) 0) atTop (𝓝 (Real.exp (-t)))

private def scale (X : ℕ) : ℝ := (X:ℝ)/Real.log X
private def fixedDensity (X : ℕ) (t : ℝ) := gapCount X (shiftWidth t X) / scale X
private def secant (X : ℕ) (a b : ℝ) := (voidCount X (shiftWidth a X) - voidCount X (shiftWidth b X)) /
  ((shiftWidth b X:ℝ) - (shiftWidth a X:ℝ)) / scale X

private theorem inverse_scale_limit : Tendsto (fun X : ℕ => 1/scale X) atTop (𝓝 0) := by
  simpa [scale,one_div,div_eq_mul_inv,Function.comp_def,mul_comm,Real.rpow_one] using
    ((isLittleO_log_rpow_atTop (r := 1) zero_lt_one).tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))

private theorem secant_limit (hv : IntegerVoidLaw) {a b : ℝ} (ha : 0<a) (hab : a < b) :
    Tendsto (fun X => secant X a b) atTop (𝓝 ((Real.exp (-a)-Real.exp (-b))/(b-a))) := by
  have hW (t : ℝ) (ht : 0 < t) := (tendsto_width_div_log ht).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := ((hv a ha).sub (hv b (ha.trans hab))).div ((hW b (ha.trans hab)).sub (hW a ha)) (sub_ne_zero.mpr hab.ne')
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with X hX
  have hX' : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0<X)
  have hl : 0 < Real.log X := Real.log_pos (by exact_mod_cast (by omega : 1<X))
  simp only [Pi.div_apply,Pi.sub_apply,Function.comp_apply,void_frequency,secant,scale]
  rw [← sub_div, ← sub_div, div_div_div_comm]

private theorem secant_bounds {a b : ℝ} (ha : 0<a) (hab : a<b) :
    ∀ᶠ X : ℕ in atTop, fixedDensity X b - 1/scale X ≤ secant X a b ∧
      secant X a b ≤ fixedDensity X a + 1/scale X := by
  have h := ((tendsto_width_div_log (ha.trans hab)).sub (tendsto_width_div_log ha)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hev := h.eventually_const_lt (sub_pos.mpr hab)
  filter_upwards [hev,eventually_ge_atTop 2] with X hW hX
  have hl : 0 < Real.log X := Real.log_pos (by exact_mod_cast (by omega : 1<X))
  change 0 < (shiftWidth b X:ℝ)/Real.log X - (shiftWidth a X:ℝ)/Real.log X at hW
  rw [← sub_div] at hW
  have hd := (div_pos_iff_of_pos_right hl).mp hW
  have hn : shiftWidth a X ≤ shiftWidth b X := by exact_mod_cast (sub_pos.mp hd).le
  have hs : 0 < scale X := div_pos (by exact_mod_cast (by omega : 0<X)) hl
  obtain ⟨h₁,h₂⟩ := void_secants X _ _ hn
  simp only [fixedDensity,secant,← sub_div,← add_div]
  exact ⟨div_le_div_of_nonneg_right ((le_div_iff₀ hd).mpr (by linarith only [h₁])) hs.le,
    div_le_div_of_nonneg_right ((div_le_iff₀ hd).mpr (by linarith only [h₂])) hs.le⟩

private theorem fixed_density_limit (hv : IntegerVoidLaw) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun X => fixedDensity X t) atTop (𝓝 (Real.exp (-t))) := by
  let F (x : ℝ) := -Real.exp (-x)
  have hD : HasDerivAt F (Real.exp (-t)) t := by
    have hd := (hasDerivAt_id t).neg.exp.neg
    change HasDerivAt F (-(Real.exp (-t)*(-1))) t at hd
    simpa only [mul_neg_one,neg_neg] using hd
  obtain ⟨hl,hr⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hD
  apply tendsto_order.2
  constructor
  · intro v hv'
    obtain ⟨b,hb,htb⟩ := ((hr.eventually_const_lt hv').and
      (self_mem_nhdsWithin : ∀ᶠ b in 𝓝[>] t, b ∈ Set.Ioi t)).exists
    have htb' : t<b := htb
    rw [slope_def_field] at hb
    have hh : v < (Real.exp (-t)-Real.exp (-b))/(b-t) := by simpa [F,sub_eq_add_neg,add_comm] using hb
    have h := ((secant_limit hv ht htb').sub inverse_scale_limit).eventually_const_lt (by simpa using hh)
    filter_upwards [h,secant_bounds ht htb'] with X hX hs
    change v < secant X t b - 1/scale X at hX
    linarith [hs.2]
  · intro v hv'
    obtain ⟨a,⟨ha,hat⟩,ha0⟩ := (((hl.eventually_lt_const hv').and
      (self_mem_nhdsWithin : ∀ᶠ a in 𝓝[<] t, a ∈ Set.Iio t)).and
      ((eventually_gt_nhds ht).filter_mono nhdsWithin_le_nhds)).exists
    have hat' : a<t := hat
    rw [slope_comm, slope_def_field] at ha
    have hh : (Real.exp (-a)-Real.exp (-t))/(t-a) < v := by simpa [F,sub_eq_add_neg,add_comm] using ha
    have h := ((secant_limit hv ha0 hat').add inverse_scale_limit).eventually_lt_const (by simpa using hh)
    filter_upwards [h,secant_bounds ha0 hat'] with X hX hs
    change secant X a t + 1/scale X < v at hX
    linarith [hs.1]

theorem primeStarts_card (X : ℕ) : (primeStarts X).card = Nat.primeCounting X := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  congr 1
  ext p
  simp only [primeStarts,mem_filter,mem_Ioc,Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩⟩

private theorem prime_mass_limit :
    Tendsto (fun X : ℕ => ((primeStarts X).card:ℝ)/scale X) atTop (𝓝 1) := by
  have hp := pi_alt'.comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))
  apply (isEquivalent_iff_tendsto_one ?_).mp hp |>.congr (fun X => ?_)
  · filter_upwards [eventually_ge_atTop 2] with X hX
    exact (div_pos (by exact_mod_cast (by omega : 0<X)) (Real.log_pos (by exact_mod_cast (by omega : 1<X)))).ne'
  · simp [Function.comp_def,primeStarts_card,scale]

/-- Fixed global logarithmic scale as an intermediate prime-rooted survival law. -/
theorem fixed_gap_limit (hv : IntegerVoidLaw) {t : ℝ} (ht : 0<t) :
    Tendsto (fun X => gapCount X (shiftWidth t X) / ((primeStarts X).card:ℝ)) atTop (𝓝 (Real.exp (-t))) := by
  have h := (fixed_density_limit hv ht).div prime_mass_limit one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with X hX
  have hs : scale X ≠ 0 := (div_pos (by exact_mod_cast (by omega : 0<X))
    (Real.log_pos (by exact_mod_cast (by omega : 1<X)) )).ne'
  simp [fixedDensity,div_div_div_cancel_right₀ hs]

private def actualCount (X : ℕ) (t : ℝ) := ∑ p ∈ primeStarts X,
  if t < (nextPrimeGap p:ℝ)/Real.log p then (1:ℝ) else 0

private theorem root_event {t : ℝ} (ht : 0 ≤ t) {X p : ℕ} (hX : 1 ≤ X) :
    emptyAt p (shiftWidth t X) = if t*Real.log X < (nextPrimeGap p:ℝ) then 1 else 0 := by
  have hl : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX)
  simp [emptyAt_eq_gap,shiftWidth,Nat.floor_lt (mul_nonneg ht hl)]

private theorem actual_bounds {s t : ℝ} (hs : 0<s) (hst : s<t) (X : ℕ) (hX : 2 ≤ X) :
    gapCount X (shiftWidth t X) ≤ actualCount X t ∧
    actualCount X t ≤ gapCount X (shiftWidth s X) + (X:ℝ)^(s/t) := by
  have hX' : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0<X)
  have ht := hs.trans hst
  let small : Finset ℕ := (primeStarts X).filter fun p : ℕ => (p:ℝ) ≤ (X:ℝ)^(s/t)
  have hsmall : (small.card:ℝ) ≤ (X:ℝ)^(s/t) := by
    have hsub : small ⊆ Finset.Ioc 0 ⌊(X:ℝ)^(s/t)⌋₊ := by
      intro p hp
      obtain ⟨hpr,hsmall⟩ := mem_filter.mp hp
      exact mem_Ioc.mpr ⟨(mem_filter.mp hpr).2.pos, Nat.le_floor hsmall⟩
    have hc := card_le_card hsub
    simp only [Nat.card_Ioc,Nat.sub_zero] at hc
    exact (by exact_mod_cast hc : (small.card:ℝ) ≤ ⌊(X:ℝ)^(s/t)⌋₊).trans (Nat.floor_le (Real.rpow_nonneg hX'.le _))
  constructor
  · apply sum_le_sum
    intro p hp
    have hpr := (mem_filter.mp hp).2
    have hpx := (mem_Ioc.mp (mem_filter.mp hp).1).2
    have hl := Real.log_pos (by exact_mod_cast hpr.one_lt : (1:ℝ)<p)
    have hlog := Real.log_le_log (by exact_mod_cast hpr.pos : (0:ℝ)<p) (by exact_mod_cast hpx : (p:ℝ)≤X)
    rw [root_event ht.le (by omega)]
    split_ifs with h₁ h₂ <;> norm_num
    exact h₂ ((lt_div_iff₀ hl).mpr ((mul_le_mul_of_nonneg_left hlog ht.le).trans_lt h₁))
  · have hb (p : ℕ) (hp : p ∈ primeStarts X) :
        (if t < (nextPrimeGap p:ℝ)/Real.log p then (1:ℝ) else 0) ≤ emptyAt p (shiftWidth s X) +
        (if (p:ℝ) ≤ (X:ℝ)^(s/t) then 1 else 0) := by
      have hpr := (mem_filter.mp hp).2
      have hl := Real.log_pos (by exact_mod_cast hpr.one_lt : (1:ℝ)<p)
      rw [root_event hs.le (by omega)]
      by_cases hsm : (p:ℝ) ≤ (X:ℝ)^(s/t)
      · simp only [if_pos hsm]; split_ifs <;> norm_num
      · simp only [if_neg hsm,add_zero]
        have hlog := Real.log_lt_log (Real.rpow_pos_of_pos hX' _) (lt_of_not_ge hsm)
        rw [Real.log_rpow hX'] at hlog
        have eq : t*((s/t)*Real.log X) = s*Real.log X := by field_simp
        have hc := mul_lt_mul_of_pos_left hlog ht
        rw [eq] at hc
        split_ifs with h₁ h₂ <;> norm_num
        exact h₂ (hc.trans ((lt_div_iff₀ hl).mp h₁))
    have h := sum_le_sum hb
    rw [sum_add_distrib, sum_boole (fun p : ℕ => (p:ℝ) ≤ (X:ℝ)^(s/t))] at h
    exact h.trans (add_le_add le_rfl hsmall)

private theorem small_anchor_limit {θ : ℝ} (hθ : θ < 1) :
    Tendsto (fun X : ℕ => (X:ℝ)^θ/((primeStarts X).card:ℝ)) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_atTop (sub_pos.mpr hθ)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).div prime_mass_limit one_ne_zero
  rw [zero_div] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with X hX
  have hx : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0<X)
  have hl := Real.log_pos (by exact_mod_cast (by omega : 1<X) : (1:ℝ)<X)
  simp only [Function.comp_def,Pi.div_apply,scale,Real.rpow_sub hx,Real.rpow_one]
  field_simp

/-- The exponential survival of the next-prime gap divided by the anchor's own log. -/
theorem normalized_prime_gap_of_void (hv : IntegerVoidLaw) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun X : ℕ => average (primeStarts X) fun p =>
      if t < (nextPrimeGap p:ℝ)/Real.log p then 1 else 0) atTop (𝓝 (Real.exp (-t))) := by
  change Tendsto (fun X => actualCount X t / ((primeStarts X).card:ℝ)) _ _
  rcases eq_or_lt_of_le ht with h | ht
  · subst t
    simp only [neg_zero,Real.exp_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 2] with X hX
    have hc : 0 < (primeStarts X).card := card_pos.mpr ⟨2,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by decide,hX⟩,Nat.prime_two⟩⟩
    have he (p : ℕ) (hp : p ∈ primeStarts X) : 0 < (nextPrimeGap p:ℝ)/Real.log p := by
      have hg := (shifts_empty_iff_gap p 0).mp (by simp [shifts])
      exact div_pos (by exact_mod_cast hg) (Real.log_pos (by exact_mod_cast (mem_filter.mp hp).2.one_lt))
    rw [actualCount,sum_boole,filter_true_of_mem he,div_self (Nat.cast_pos.mpr hc).ne']
  apply tendsto_order.2
  constructor
  · intro z hz
    filter_upwards [(fixed_gap_limit hv ht).eventually_const_lt hz,eventually_ge_atTop 2] with X hX hlarge
    exact hX.trans_le (div_le_div_of_nonneg_right (actual_bounds (half_pos ht) (half_lt_self ht) X hlarge).1 (Nat.cast_nonneg _))
  · intro z hz
    have hcont : Tendsto (fun s : ℝ => Real.exp (-s)) (𝓝[<] t) (𝓝 (Real.exp (-t))) :=
      (Real.continuous_exp.comp continuous_neg).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    obtain ⟨s,⟨hs,hs0⟩,hst⟩ := (((hcont.eventually_lt_const hz).and
      ((eventually_gt_nhds ht).filter_mono nhdsWithin_le_nhds)).and
      (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[<] t, s ∈ Set.Iio t)).exists
    have hst' : s<t := hst
    have h := (fixed_gap_limit hv hs0).add (small_anchor_limit ((div_lt_one ht).mpr hst'))
    rw [add_zero] at h
    filter_upwards [h.eventually_lt_const hs,eventually_ge_atTop 2] with X hX hlarge
    exact (div_le_div_of_nonneg_right (actual_bounds hs0 hst' X hlarge).2 (Nat.cast_nonneg _)).trans_lt (by rwa [add_div])

theorem normalized_prime_gap_of_comparison (h : ∀ t : ℝ, 0<t → Gallagher.ArithmeticComparison t)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun X : ℕ => average (primeStarts X) fun p =>
      if t < (nextPrimeGap p:ℝ)/Real.log p then 1 else 0) atTop (𝓝 (Real.exp (-t))) := by
  apply normalized_prime_gap_of_void _ ht
  intro s hs
  simpa [poissonCoefficient] using Gallagher.poisson_of_arithmetic_comparison hs.le (h s hs) 0


private def primeIndicator (n : ℕ) : ℝ := if n.Prime then 1 else 0

private theorem sum_starts (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.Ioc 0 n, f i) = ∑ i ∈ range n, f (i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le n) f, Finset.sum_range_succ (fun i => f (i + 1)) n, ih]

/-- Exact endpoint discrepancy between an ordinary shift frequency and the prime density. -/
theorem singleton_frequency_identity {d H : ℕ} (hd : d ∈ Finset.Ioc 0 H) (X : ℕ) :
    tupleFrequency (Finset.Ioc 0 X) (fun _ => H) {d} - ((primeStarts X).card:ℝ)/X =
      ((∑ j ∈ range d, primeIndicator (X+j+1)) - ∑ j ∈ range d, primeIndicator (j+1))/X := by
  have he : ((primeStarts X).card:ℝ) = ∑ i ∈ Finset.Ioc 0 X, primeIndicator i :=
    (sum_boole (R := ℝ) Nat.Prime _).symm
  rw [he]
  simp only [tupleFrequency,average,singleton_subset_iff,shifts,mem_filter,hd,true_and,
    Nat.card_Ioc,Nat.sub_zero,← sub_div]
  congr 1
  rw [sum_starts (fun i => if (i+d).Prime then (1:ℝ) else 0), sum_starts primeIndicator]
  have ha := sum_range_add (fun i => primeIndicator (i+1)) X d
  have hb := sum_range_add (fun i => primeIndicator (i+1)) d X
  rw [Nat.add_comm d X] at hb
  simp only [primeIndicator,Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] at ha hb ⊢
  linarith only [ha,hb]

private theorem singleton_main (X d : ℕ) : tupleMain X {d} = 1/Real.log X := by
  have hprod : tupleSingularSeries {d} = 1 := by
    change (∏' p, Gallagher.localFactor {d} p) = 1
    have hf (p : Nat.Primes) : Gallagher.localFactor {d} p = 1 := by
      have hp : 1 < (p.val:ℝ) := by exact_mod_cast p.property.one_lt
      have hx : 0 < 1-1/(p.val:ℝ) := sub_pos.mpr ((div_lt_one (by linarith)).mpr hp)
      have hn : 1 - (p.val : ℝ)⁻¹ ≠ 0 := by simpa only [one_div] using hx.ne'
      simp [Gallagher.localFactor, Gallagher.residues, hn]
    simp_rw [hf]
    exact tprod_one
  simp [tupleMain,hprod]

private theorem singleton_error {H d : ℕ} (hd : d ∈ Finset.Ioc 0 H) (X : ℕ) :
    |tupleFrequency (Finset.Ioc 0 X) (fun _ => H) {d} - tupleMain X {d}| ≤
      2*H/X + |((primeStarts X).card:ℝ)/X - 1/Real.log X| := by
  have hb (a : ℕ) : |∑ j ∈ range d, primeIndicator (a+j+1)| ≤ d := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc _ ≤ ∑ _j ∈ range d, (1:ℝ) := sum_le_sum fun j _ => by
              unfold primeIndicator; split_ifs <;> norm_num
         _ = _ := by simp
  have hright := hb X
  have hleft := hb 0
  simp only [Nat.zero_add] at hleft
  rw [singleton_main]
  apply (abs_sub_le _ (((primeStarts X).card:ℝ)/X) _).trans
  apply add_le_add _ le_rfl
  rw [singleton_frequency_identity hd,abs_div,Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (abs_sub _ _).trans
  have hdh : (d:ℝ) ≤ H := by exact_mod_cast (mem_Ioc.mp hd).2
  linarith

theorem order_zero_comparison (rate : ℝ) :
    Tendsto (fun X : ℕ => ∑ D ∈ (Finset.Ioc 0 (shiftWidth rate X)).powersetCard 0,
      |tupleFrequency (Finset.Ioc 0 X) (fun _ => shiftWidth rate X) D - tupleMain X D|) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 1] with X hX
  have hx : (X:ℝ) ≠ 0 := by exact_mod_cast (by omega : X ≠ 0)
  simp [tupleFrequency,average,tupleMain,tupleSingularSeries,hx]

/-- The prime number theorem discharges the first-order averaged absolute comparison. -/
theorem order_one_comparison {rate : ℝ} (hrate : 0 < rate) :
    Tendsto (fun X : ℕ => ∑ D ∈ (Finset.Ioc 0 (shiftWidth rate X)).powersetCard 1,
      |tupleFrequency (Finset.Ioc 0 X) (fun _ => shiftWidth rate X) D - tupleMain X D|) atTop (𝓝 0) := by
  have hp := ((prime_mass_limit.sub_const 1).norm)
  simp only [sub_self,norm_zero,Real.norm_eq_abs] at hp
  have hw := (tendsto_width_div_log hrate).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := (Gallagher.negligible_pattern_count hrate 2).add (hw.mul hp)
  simp only [mul_zero,zero_add] at h
  apply squeeze_zero' (Eventually.of_forall (fun _ => sum_nonneg (fun _ _ => abs_nonneg _))) _ h
  filter_upwards [eventually_ge_atTop 2] with X hX
  let H := shiftWidth rate X
  let P : ℝ := (primeStarts X).card
  have hx : (0:ℝ)<X := by exact_mod_cast (by omega : 0<X)
  have hl : 0 < Real.log X := Real.log_pos (by exact_mod_cast (by omega : 1<X))
  have he : P/(X:ℝ)-1/Real.log X = (P/scale X-1)/Real.log X := by
    dsimp [scale]
    field_simp <;> ring
  rw [powersetCard_one,sum_map]
  apply (sum_le_sum (s := Finset.Ioc 0 H) fun d hd => singleton_error hd X).trans
  simp only [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
  change (H:ℝ)*(2*H/X + |P/X-1/Real.log X|) ≤ (2:ℝ)*H^2/X + (H:ℝ)/Real.log X*|P/scale X-1|
  rw [he,abs_div,abs_of_pos hl]
  exact le_of_eq (by ring)

/-- For positive widths the first genuinely arithmetic comparisons begin at pairs. -/
theorem arithmetic_comparison_iff_from_pairs {rate : ℝ} (hrate : 0<rate) :
    Gallagher.ArithmeticComparison rate ↔ ∀ r : ℕ, 2 ≤ r → Tendsto (fun X : ℕ =>
      ∑ D ∈ (Finset.Ioc 0 (shiftWidth rate X)).powersetCard r,
        |tupleFrequency (Finset.Ioc 0 X) (fun _ => shiftWidth rate X) D - tupleMain X D|) atTop (𝓝 0) := by
  constructor
  · exact fun h r _ => h r
  · intro h r
    cases r with
    | zero => exact order_zero_comparison rate
    | succ r =>
      cases r with
      | zero => exact order_one_comparison hrate
      | succ r => exact h _ (by omega)

/--
info: 'RiemannResearch.Analysis.PrimeGapVoid.normalized_prime_gap_of_comparison' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms normalized_prime_gap_of_comparison
/--
info: 'RiemannResearch.Analysis.PrimeGapVoid.arithmetic_comparison_iff_from_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms arithmetic_comparison_iff_from_pairs

end RiemannResearch.Analysis.PrimeGapVoid
