import RiemannResearch.Analysis.TwoMarkPassage
import RiemannResearch.Analysis.GrowingPrimeCosineMoments
import RiemannResearch.Analysis.DyadicZeroWassersteinLaws
import RiemannResearch.Analysis.ActualPrimeTorusFMZSeries
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signed Fourier words on the two-mark dyadic sample

See TwoMarkGaussianLimit.md §§2–3 and RH/PrimePhaseTracyWidom.md (3).
The rational FMZ estimates are used at both endpoints of the same window.
-/

noncomputable section
open Filter MeasureTheory Zeta23 Set
open scoped Topology BigOperators ENNReal
namespace RiemannResearch.Analysis.TwoMarkArithmetic
open TwoMarkPassage TwoMarkLimit ActualZeroOrdinate PrimeTorusHaar ActualPrimeTorusFMZ
open MontgomeryLocalMass


/-- The exact bulk integral uses the same occurrence labels as the passage law. -/
theorem bulk_integral {T : ℝ} (hN : 0 < Ncount T (2 * T)) (hT : 0 ≤ T) (f : ℝ → ℂ) :
    (∫ x, f x ∂(bulkLaw T hN)) =
      (ActualZeroOrdinate.sum (2 * T) (fun ρ => f ρ.im) -
       ActualZeroOrdinate.sum T (fun ρ => f ρ.im)) / (Ncount T (2 * T) : ℂ) := by
  classical
  have he : (∑ i : WindowCopies T (2 * T), f i.1.val.im) =
      ∑ ρ ∈ (zerosIn_finite T (2 * T)).toFinset, (zeroMult ρ : ℂ) * f ρ.im := by
    simpa [WindowCopies, Fintype.sum_sigma] using
      Finset.sum_attach (zerosIn_finite T (2 * T)).toFinset (fun ρ : ℂ => (zeroMult ρ : ℂ) * f ρ.im)
  rw [sum_sub_eq_window_sum T (2 * T) hT (by linarith)]
  change (∫ x, f x ∂((Ncount T (2 * T) : ℝ≥0∞)⁻¹ •
    ∑ i : WindowCopies T (2 * T), Measure.dirac i.1.val.im)) = _
  rw [integral_smul_measure, integral_finsetSum_measure]
  · simp [integral_dirac, he, Complex.real_smul, div_eq_mul_inv, mul_comm]
  · intro i _
    apply integrable_dirac
    simp

theorem bulk_character_exact {T : ℝ} (hN : 0 < Ncount T (2 * T)) (hT : 0 ≤ T)
    (P : Finset ℕ) (k : ℕ → ℤ) (hp : ∀ p ∈ P, p.Prime) :
    (∫ x, character (fun p : P => k p) (primeOrbit P x) ∂(bulkLaw T hN)) -
      haarIntegral (character (fun p : P => k p)) =
      (centeredRationalOrdinate (2 * T) (PrimePhaseTorus.primeNumerator P k)
        (PrimePhaseTorus.primeDenominator P k) -
       centeredRationalOrdinate T (PrimePhaseTorus.primeNumerator P k)
        (PrimePhaseTorus.primeDenominator P k)) / (Ncount T (2 * T) : ℂ) := by
  have hn : (Ncount 0 (2 * T) : ℂ) = (Ncount 0 T : ℂ) + Ncount T (2 * T) := by
    exact_mod_cast Ncount_add (a := 0) (b := T) (c := 2 * T) hT (by linarith)
  have hn' : (Ncount T (2 * T) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [bulk_integral hN hT, ← centered_character_eq_rational P k hp,
    ← centered_character_eq_rational P k hp, hn]
  simp only [sampleFunctional_apply]
  field_simp
  ring

theorem rational_window :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ (_hN : 0 < Ncount T (2 * T))
      (a b : ℕ), 1 ≤ a → 1 ≤ b →
      horizontalLogRate T * rationalModeWeight a b ^ 2 ≤ 1 →
      horizontalLogRate (2 * T) * rationalModeWeight a b ^ 2 ≤ 1 →
      ‖(centeredRationalOrdinate (2 * T) a b - centeredRationalOrdinate T a b) /
        (Ncount T (2 * T) : ℂ)‖ ≤ C / Real.log T := by
  obtain ⟨B,hB,hb⟩ := eventually_centeredRationalOrdinate_remainder_loglog
  obtain ⟨c,_,hc,_,hm⟩ := DyadicZeroWasserstein.dyadic_mass_bounds
  have hd : Tendsto (fun T : ℝ => 2 * T) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  refine ⟨3 * (B+1) / c, by positivity, ?_⟩
  filter_upwards [hb, hd.eventually hb, hm, eventually_gt_atTop (1:ℝ)] with
    T ht ht' hmass ht1 hN a b ha hb' hw hw'
  have ht0 : 0 < T := by linarith
  have bound (u : ℝ) (hu : 0 < u)
      (h : ‖centeredRationalOrdinate u a b / (u:ℂ) - rationalFMZMain a b‖ ≤
        (B * horizontalLogRate u) * rationalModeWeight a b ^ 2)
      (hsmall : horizontalLogRate u * rationalModeWeight a b ^ 2 ≤ 1) :
      ‖centeredRationalOrdinate u a b‖ ≤ (B+1)*u := by
    have hh := norm_add_le (centeredRationalOrdinate u a b / (u:ℂ) - rationalFMZMain a b)
      (rationalFMZMain a b)
    rw [sub_add_cancel, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu] at hh
    apply (div_le_iff₀ hu).mp
    nlinarith only [hh,h,rationalFMZMain_norm_le_one ha hb',mul_le_mul_of_nonneg_left hsmall hB.le]
  rw [norm_div, Complex.norm_natCast]
  have hpos : 0 < (Ncount T (2 * T) : ℝ) := by exact_mod_cast hN
  have hlog := Real.log_pos ht1
  have hm' : c*T*Real.log T ≤ (Ncount T (2 * T) : ℝ) := hmass.1
  have hsum := (norm_sub_le _ _).trans (add_le_add
    (bound (2 * T) (by positivity) (ht' a b ha hb') hw') (bound T ht0 (ht a b ha hb') hw))
  apply (div_le_iff₀ hpos).mpr
  refine hsum.trans ?_
  calc
    _ = (3 * (B+1) / c / Real.log T) * (c*T*Real.log T) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm' (by positivity)

/-- Includes the zero mode. The two budget inequalities are only upper
bounds on the logarithmic weight of the signed word. -/
theorem eventually_bulk_character :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ (hN : 0 < Ncount T (2 * T))
      (P : Finset ℕ) (k : ℕ → ℤ), (∀ p ∈ P, p.Prime) →
      horizontalLogRate T * primeModeWeight P k ^ 2 ≤ 1 →
      horizontalLogRate (2 * T) * primeModeWeight P k ^ 2 ≤ 1 →
      ‖(∫ x, character (fun p : P => k p) (primeOrbit P x) ∂(bulkLaw T hN)) -
        haarIntegral (character (fun p : P => k p))‖ ≤ C / Real.log T := by
  obtain ⟨C,hc,h⟩ := rational_window
  refine ⟨C,hc,?_⟩
  filter_upwards [h, eventually_gt_atTop (0:ℝ)] with T ht hT hN P k hp hw hw'
  rw [bulk_character_exact hN hT.le P k hp]
  exact ht hN _ _ (PrimePhaseTorus.primeProduct_pos _ _ hp)
    (PrimePhaseTorus.primeProduct_pos _ _ hp) hw hw'

/-- The fixed-degree signed words have logarithmic weight at most
1 + d log(bX), so this larger window suffices at both heights. -/
theorem loglog_budget (A : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ v : ℝ, 0 ≤ v → v ≤ A * Real.log (Real.log T) →
      horizontalLogRate T * v ^ 2 ≤ 1 := by
  have hp : Tendsto (fun t : ℝ => Real.log t ^ 4 / t) atTop (𝓝 0) := by
    apply ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp Real.tendsto_log_atTop).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    simp only [Function.comp_def, Real.exp_neg, Real.exp_log ht, div_eq_mul_inv]
  have h := (hp.comp Real.tendsto_log_atTop).const_mul (A ^ 2)
  simp only [Function.comp_def, mul_zero] at h
  filter_upwards [h.eventually_le_const zero_lt_one, eventually_gt_atTop (1:ℝ)]
    with T ht ht' v hv hv'
  have hpos : 0 ≤ horizontalLogRate T := div_nonneg (sq_nonneg _) (Real.log_pos ht').le
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hv' 2) hpos).trans ?_
  unfold horizontalLogRate
  convert ht using 1
  ring

theorem eventually_words (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ (hN : 0 < Ncount T (2 * T))
      (P : Finset ℕ) (k : ℕ → ℤ), (∀ p ∈ P, p.Prime) →
      primeModeWeight P k ≤ A * Real.log (Real.log T) →
      ‖(∫ x, character (fun p : P => k p) (primeOrbit P x) ∂(bulkLaw T hN)) -
        haarIntegral (character (fun p : P => k p))‖ ≤ C / Real.log T := by
  obtain ⟨C,hc,h⟩ := eventually_bulk_character
  have hd : Tendsto (fun T : ℝ => 2 * T) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  refine ⟨C,hc,?_⟩
  filter_upwards [h,loglog_budget A,hd.eventually (loglog_budget A),eventually_gt_atTop (1:ℝ)]
    with T ht h1 h2 ht' hN P k hp hw
  have hv := zero_le_one.trans (one_le_primeModeWeight P k)
  apply ht hN P k hp (h1 _ hv hw)
  apply h2 _ hv
  exact hw.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (Real.log_pos ht')
    (Real.log_le_log (by linarith) (by linarith))) hA)

/-- The coefficient budget for every fixed degree vanishes on any admissible
sequence, even with the crude bound X on the normalized one-norm. -/
theorem power_cost {X T : ℕ → ℝ} (hx : Tendsto X atTop atTop)
    (ht : Tendsto T atTop atTop)
    (hs : Tendsto (fun n => Real.log (X n) / Real.log (Real.log (T n))) atTop (𝓝 0))
    (d : ℕ) :
    Tendsto (fun n => X n ^ d / Real.log (T n)) atTop (𝓝 0) := by
  have hl := Real.tendsto_log_atTop.comp ht
  have hll := Real.tendsto_log_atTop.comp hl
  have he := (hs.const_mul (d : ℝ)).eventually_le_const
    (show (d : ℝ) * 0 < 1/2 by norm_num)
  have hh : Tendsto (fun n => (d : ℝ) * Real.log (X n) - Real.log (Real.log (T n)))
      atTop atBot := by
    apply tendsto_atBot.2
    intro b
    filter_upwards [he, hll.eventually_gt_atTop 0, hll.eventually_gt_atTop (-2*b)]
      with n hn h1 h2
    change 0 < Real.log (Real.log (T n)) at h1
    change -2*b < Real.log (Real.log (T n)) at h2
    rw [← mul_div_assoc, div_le_iff₀ h1] at hn
    linarith
  apply (Real.tendsto_exp_atBot.comp hh).congr'
  filter_upwards [hx.eventually_gt_atTop 0,hl.eventually_gt_atTop 0] with n hn hl'
  change 0 < Real.log (T n) at hl'
  simp only [Function.comp_apply, Real.exp_sub, ← Real.log_pow,
    Real.exp_log (pow_pos hn d), Real.exp_log hl']

/-- For each distinct frequency the two real coordinates have variances
a²/2 and zero covariance. This is the exact resulting quadratic form. -/
def projected (s : Bool → Layer) (t : Coeff) :=
  ∑ b : Bool, ∑ i : Fin (s b).size,
    ((s b).a i ^ 2 / 2) * (t (b,false) ^ 2 + t (b,true) ^ 2)

theorem projected_eq (s : Bool → Layer) (t : Coeff) :
    projected s t = ‖t‖ ^ 2 := by
  unfold projected
  simp_rw [← Finset.sum_mul, fun b => (s b).unit, one_mul]
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp [Real.norm_eq_abs, sq_abs, add_comm]

theorem projected_limit (s : ℕ → Bool → Layer) (t : Coeff) :
    Tendsto (fun n => projected (s n) t) atTop (𝓝 (‖t‖ ^ 2)) := by
  simp_rw [projected_eq]
  exact tendsto_const_nhds

section Haar
open scoped ComplexConjugate
variable {W : ℝ → ℝ} (s : Sample W)

abbrev Atom := (Σ b : Bool, Fin (s.family b).size) × Bool

def bases : Finset ℕ :=
  Finset.univ.image (fun i : Σ b, Fin (s.family b).size => (s.family i.1).p i.2)

def index (i : Atom s) : bases s :=
  ⟨(s.family i.1.1).p i.1.2, Finset.mem_image.mpr ⟨i.1, Finset.mem_univ _, rfl⟩⟩

def atomFrequency (i : Atom s) : bases s → ℤ :=
  Pi.single (index s i) (if i.2 then ((s.family i.1.1).k i.1.2 : ℤ)
    else -((s.family i.1.1).k i.1.2 : ℤ))

theorem mode_injective : Function.Injective (atomFrequency s) := by
  rintro ⟨⟨b,i⟩,u⟩ ⟨⟨c,j⟩,v⟩ he
  have hi := (s.family b).power i
  have hj := (s.family c).power j
  have hx := congrFun he (index s (⟨b,i⟩,u))
  unfold atomFrequency at hx
  rw [Pi.single_eq_same] at hx
  have hf : index s (⟨b,i⟩,u) = index s (⟨c,j⟩,v) := by
    by_contra hne
    rw [Pi.single_eq_of_ne hne] at hx
    cases u <;> simp at hx <;> omega
  rw [hf, Pi.single_eq_same] at hx
  have heq : (s.family b).p i = (s.family c).p j := congrArg Subtype.val hf
  have hbc : b = c := by
    have h1 := (s.residue b i).2
    have h2 := (s.residue c j).2
    rw [heq] at h1
    cases b <;> cases c <;> simp_all
  subst c
  have hk : (s.family b).k i = (s.family b).k j ∧ u = v := by
    cases u <;> cases v <;> simp at hx ⊢ <;> omega
  have hij : i = j := (s.family b).ordered.injective (by rw [heq,hk.1])
  rw [hij,hk.2]

def amplitude (t : Coeff) (i : Atom s) : ℂ :=
  let b := i.1.1
  (((s.family b).a i.1.2 : ℂ) / 2) *
    (t (b,false) + (if i.2 then Complex.I else -Complex.I) * t (b,true))

def signal (t : Coeff) : C(Torus (bases s), ℂ) :=
  ∑ i, amplitude s t i • character (atomFrequency s i)

/-- Exact Haar second moment. Distinct powers of a common prime use the
same angle. Orthogonality follows from injectivity of the signed modes. -/
theorem haar_variance (t : Coeff) :
    haarIntegral (signal s t * star (signal s t)) = ((‖t‖ ^ 2 : ℝ) : ℂ) := by
  classical
  unfold signal
  rw [haarIntegral_finite_gram, ← projected_eq s.family t]
  simp only [(mode_injective s).eq_iff, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  unfold projected Atom
  rw [Fintype.sum_prod_type, Fintype.sum_sigma, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [amplitude, Complex.conj_I]
  ring_nf
  have htwo : conj (2 : ℂ) = 2 := by rw [show (2:ℂ) = 1 + 1 by norm_num, map_add, map_one]
  rw [htwo, Complex.I_sq]
  ring
end Haar

section Band
variable {W : ℝ → ℝ} {B : ℝ}

def LogBand (W : ℝ → ℝ) (B : ℝ) : Prop :=
  ∀ y, 0 < y → W y ≠ 0 → |Real.log y| ≤ B

theorem band (hw : LogBand W B) (s : Sample W) (b : Bool) (i : Fin (s.family b).size) :
    |Real.log (((s.family b).p i : ℝ) ^ (s.family b).k i) - Real.log s.X| ≤ B := by
  have hp : 0 < ((s.family b).p i : ℝ) ^ (s.family b).k i :=
    pow_pos (by exact_mod_cast ((s.family b).prime i).pos) _
  rw [← Real.log_div hp.ne' s.positive.ne']
  apply hw _ (div_pos hp s.positive)
  intro he
  have h := (s.family b).nz i
  rw [s.weights] at h
  simp [raw, he] at h

theorem size_bound (hw : LogBand W B) (s : Sample W) (b : Bool) :
    ((s.family b).size : ℝ) ≤ Real.exp B * s.X := by
  let l := s.family b
  let f := fun i => l.p i ^ l.k i
  let y := Real.exp B * s.X
  have pos (i) : 0 < f i := pow_pos (l.prime i).pos _
  have le (i) : (f i : ℝ) ≤ y := by
    have h : Real.log (f i : ℝ) ≤ B + Real.log s.X := by
      simpa [f,l] using sub_le_iff_le_add.mp (abs_le.mp (band hw s b i)).2
    simpa [Real.exp_add, Real.exp_log s.positive,
      Real.exp_log (show (0:ℝ) < f i by exact_mod_cast pos i), y] using Real.exp_le_exp.mpr h
  have hh : Finset.univ.image f ⊆ Finset.Icc 1 ⌊y⌋₊ := by
    intro k hk
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Icc.mpr ⟨pos i, Nat.le_floor (le i)⟩
  have h := Finset.card_le_card hh
  rw [Finset.card_image_of_injective _ l.ordered.injective, Finset.card_univ,
    Fintype.card_fin, Nat.card_Icc, Nat.add_sub_cancel] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (mul_nonneg (Real.exp_pos _).le s.positive.le))

end Band

section Signed
variable {W : ℝ → ℝ} {B : ℝ} (s : Sample W)

theorem bases_prime : ∀ p ∈ bases s, p.Prime := by
  intro p hp
  obtain ⟨⟨b,i⟩,_,rfl⟩ := Finset.mem_image.mp hp
  exact (s.family b).prime i

def exponent (i : Atom s) (p : ℕ) : ℤ :=
  if hp : p ∈ bases s then atomFrequency s i ⟨p,hp⟩ else 0

theorem one_frequency (i : Atom s) :
    (∑ p ∈ bases s, |(exponent s i p : ℝ)| * Real.log p) =
      Real.log (((s.family i.1.1).p i.1.2 : ℝ) ^ (s.family i.1.1).k i.1.2) := by
  rw [← Finset.sum_coe_sort]
  simp only [exponent, dif_pos (Subtype.property _), atomFrequency]
  rw [Finset.sum_eq_single (index s i)]
  · rw [Pi.single_eq_same, Real.log_pow]
    split <;> simp [index]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]
    simp
  · simp

theorem word_height (hw : LogBand W B) {j : ℕ} (f : Fin j → Atom s) :
    primeModeWeight (bases s) (fun p => ∑ u, exponent s (f u) p) ≤
      1 + j * (B + Real.log s.X) := by
  rw [primeModeWeight_eq _ _ (bases_prime s)]
  apply add_le_add_right
  simp only [Int.cast_sum]
  calc
    _ ≤ ∑ p ∈ bases s, ∑ u, |(exponent s (f u) p : ℝ)| * Real.log p := by
      refine Finset.sum_le_sum fun p hp => ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
        (Real.log_nonneg (by exact_mod_cast (bases_prime s p hp).one_le))
    _ ≤ _ := by
      rw [Finset.sum_comm]
      simp_rw [one_frequency]
      simpa [mul_add] using Finset.sum_le_sum (s := Finset.univ) (fun u _ =>
        sub_le_iff_le_add.mp (abs_le.mp (band hw s (f u).1.1 (f u).1.2)).2)

/-- One constant works for every fixed degree. Only the height threshold
depends on the degree, and no sign or balance restriction is required. -/
theorem signed_words (sample : ℕ → Sample W) (hw : LogBand W B)
    (ht : Tendsto (fun n => (sample n).T) atTop atTop)
    (hs : Tendsto (fun n => Real.log (sample n).X / Real.log (Real.log (sample n).T)) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, ∀ᶠ n in atTop, ∀ j ≤ d, ∀ f : Fin j → Atom (sample n),
      let P := bases (sample n)
      let k := fun p : P => ∑ u, atomFrequency (sample n) (f u) p
      ‖(∫ γ, character k (primeOrbit P γ) ∂(sample n).law) - haarIntegral (character k)‖ ≤
        C / Real.log (sample n).T := by
  obtain ⟨C,hC,h⟩ := eventually_words 1 zero_le_one
  refine ⟨C,hC,fun d => ?_⟩
  have hll := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp ht)
  have hcost := ((tendsto_const_nhds (x := 1 + (d:ℝ) * B)).div_atTop hll).add (hs.const_mul (d:ℝ))
  simp only [Function.comp_def, mul_zero, add_zero] at hcost
  filter_upwards [ht.eventually h, hll.eventually_gt_atTop 1,
    hcost.eventually_le_const zero_lt_one] with n hn h1 hc j hj f
  change 1 < Real.log (Real.log (sample n).T) at h1
  rw [← mul_div_assoc, ← add_div, div_le_iff₀ (by linarith)] at hc
  have hm := word_height (sample n) hw f
  have hh : 1 + (j:ℝ) * (B + Real.log (sample n).X) ≤ 1 * Real.log (Real.log (sample n).T) := by
    rcases le_total 0 (B + Real.log (sample n).X) with hp | hp
    · linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj : (j:ℝ) ≤ d) hp]
    · linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) j) hp]
  have ht' := hn (sample n).count _ _ (bases_prime (sample n)) (hm.trans hh)
  simpa only [exponent, dif_pos (Subtype.property _), Sample.law] using ht'

theorem amplitude_energy (t : Coeff) : ∑ i, ‖amplitude s t i‖ ^ 2 = ‖t‖ ^ 2 := by
  classical
  have h := haar_variance s t
  unfold signal at h
  rw [haarIntegral_finite_gram] at h
  simp only [(mode_injective s).eq_iff, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum] at h
  exact Complex.ofReal_injective h

theorem amplitude_mass (hw : LogBand W B) (t : Coeff) :
    ∑ i, ‖amplitude s t i‖ ≤ ‖t‖ ^ 2 + 4 * Real.exp B * s.X := by
  have h (i : Atom s) : ‖amplitude s t i‖ ≤ ‖amplitude s t i‖ ^ 2 + 1 := by
    nlinarith [sq_nonneg (‖amplitude s t i‖ - 1)]
  refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
  rw [Finset.sum_add_distrib, amplitude_energy, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  unfold Atom
  simp only [Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, Fintype.card_bool,
    Fintype.sum_bool]
  push_cast
  linarith [size_bound hw s true, size_bound hw s false]

theorem fixed_cost (sample : ℕ → Sample W) (hw : LogBand W B)
    (hx : Tendsto (fun n => (sample n).X) atTop atTop)
    (ht : Tendsto (fun n => (sample n).T) atTop atTop)
    (hs : Tendsto (fun n => Real.log (sample n).X / Real.log (Real.log (sample n).T)) atTop (𝓝 0))
    (t : Coeff) (C : ℝ) (hC : 0 ≤ C) (d : ℕ) :
    Tendsto (fun n => (∑ i, ‖amplitude (sample n) t i‖)^d * (C / Real.log (sample n).T))
      atTop (𝓝 0) := by
  let A := ‖t‖^2 + 4 * Real.exp B
  have h := (power_cost hx ht hs d).const_mul (A^d * C)
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [ht.eventually_gt_atTop 1] with n hn
    have hl := Real.log_pos hn
    positivity
  · filter_upwards [ht.eventually_gt_atTop 1, hx.eventually_gt_atTop 1] with n hn hX
    have hh : ∑ i, ‖amplitude (sample n) t i‖ ≤ A * (sample n).X := by
      refine (amplitude_mass (sample n) hw t).trans ?_
      unfold A
      nlinarith [sq_nonneg ‖t‖]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh d)
      (div_nonneg hC (Real.log_pos hn).le)).trans_eq ?_
    rw [mul_pow]
    ring

open TwoMarkMoments

def signedMode {d : ℕ} (f : Fin d → Atom s) (p : bases s) := ∑ u, atomFrequency s (f u) p

def actualWord {d : ℕ} (f : Fin d → Atom s) :=
  ∫ γ, character (signedMode s f) (primeOrbit (bases s) γ) ∂s.law

def haarWord {d : ℕ} (f : Fin d → Atom s) := haarIntegral (character (signedMode s f))

/-- Expanded mixed moments, allowing different marks or displacements in each slot. -/
theorem signed_transfer (sample : ℕ → Sample W) (hw : LogBand W B)
    (ht : Tendsto (fun n => (sample n).T) atTop atTop)
    (hs : Tendsto (fun n => Real.log (sample n).X / Real.log (Real.log (sample n).T)) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, ∀ᶠ n in atTop, ∀ c : Fin d → Atom (sample n) → ℂ,
      ‖model c (actualWord (sample n)) - model c (haarWord (sample n))‖ ≤
        (∏ i, ∑ j, ‖c i j‖) * (C / Real.log (sample n).T) := by
  obtain ⟨C,hC,h⟩ := signed_words sample hw ht hs
  refine ⟨C,hC,fun d => ?_⟩
  filter_upwards [h d] with n hn c
  unfold model
  rw [← Finset.sum_sub_distrib, Fintype.prod_sum (κ := fun _ : Fin d => Atom (sample n)),
    Finset.sum_mul]
  refine (_root_.norm_sum_le _ _).trans (Finset.sum_le_sum fun f _ => ?_)
  rw [← mul_sub, norm_mul, norm_prod]
  exact mul_le_mul_of_nonneg_left (hn d le_rfl f) (by positivity)

theorem projected_transfer (sample : ℕ → Sample W) (hw : LogBand W B)
    (hx : Tendsto (fun n => (sample n).X) atTop atTop)
    (ht : Tendsto (fun n => (sample n).T) atTop atTop)
    (hs : Tendsto (fun n => Real.log (sample n).X / Real.log (Real.log (sample n).T)) atTop (𝓝 0))
    (t : Coeff) (d : ℕ) :
    Tendsto (fun n => model (fun _ : Fin d => amplitude (sample n) t) (actualWord (sample n)) -
      model (fun _ : Fin d => amplitude (sample n) t) (haarWord (sample n))) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := signed_transfer sample hw ht hs
  refine squeeze_zero_norm' ?_ (fixed_cost sample hw hx ht hs t C hC.le d)
  filter_upwards [h d] with n hn
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    hn (fun _ => amplitude (sample n) t)

end Signed
end RiemannResearch.Analysis.TwoMarkArithmetic
