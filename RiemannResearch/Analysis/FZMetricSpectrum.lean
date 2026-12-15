import RiemannResearch.Analysis.FZMetricPacket
import RiemannResearch.Analysis.FZMovingInterval
import RiemannResearch.Analysis.ActualZeroDiscrepancy
import RiemannResearch.Analysis.FiniteOscillatoryKernel
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
# Metric square estimate for the actual zeta spectrum

The scale integral retains close pairs with their full multiplicity.
We use only the unconditional Backlund estimate and the gamma density.
See Ford–Soundararajan–Zaharescu, arXiv:0805.2745, Conjecture 1, for
the sharp-interval application. The scale average is a separate argument.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate
open ActualZeroAbelPairing ActualZeroDiscrepancy ZeroOrdinate
open scoped ENNReal

def CountSlope (T D : ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
    (Ncount 0 b:ℝ) - Ncount 0 a ≤ D * (b-a+1)

theorem global_slope :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T → CountSlope T (C*(1+Real.log (T+4))) := by
  obtain ⟨A,hA,ha⟩ := exists_abs_discrepancy_le_log
  obtain ⟨B,hB,hb⟩ := RvM.mu_le_log gammaFacts
  refine ⟨B+2*A,by positivity,?_⟩
  intro T ht a b h0 h1 h2
  let L := 1+Real.log (T+4)
  have hl : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have hl' : 0 < L := by linarith
  have he (t) (ht' : t ∈ Icc (0 : ℝ) T) : |discrepancy t| ≤ A*L := by
    refine (ha t ht'.1).trans (mul_le_mul_of_nonneg_left ?_ hA.le)
    exact add_le_add_right (Real.log_le_log (by linarith [ht'.1]) (by linarith [ht'.2])) _
  have hm : mu b ≤ B*L := by
    refine (MuFields.mu_monotoneOn (h0.trans h1) (show 0 ≤ T by linarith) h2).trans
      ((le_abs_self _).trans ((hb T ht).trans (mul_le_mul_of_nonneg_left ?_ hB.le)))
    unfold L
    linarith [Real.log_le_log (show 0 < T+3 by linarith) (show T+3 ≤ T+4 by linarith)]
  have hd1 := (abs_le.mp (he b ⟨h0.trans h1,h2⟩)).2
  have hd0 := (abs_le.mp (he a ⟨h0,h1.trans h2⟩)).1
  unfold discrepancy at hd0 hd1
  change _ ≤ (B+2*A)*L*(b-a+1)
  linarith only [hd0,hd1,(smooth_squeeze h0 h1).2,
    mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr h1),mul_pos hB hl',
    mul_nonneg (mul_pos hA hl').le (sub_nonneg.mpr h1)]

theorem copies_le_eq {a T : ℝ} (h : a ≤ T) :
    (∑ i : Copies T, if copyOrdinate T i ≤ a then (1:ℝ) else 0) = Ncount 0 a := by
  rw [show (∑ i : Copies T, if copyOrdinate T i ≤ a then (1:ℝ) else 0) =
      realSum T (fun z => if z.im ≤ a then 1 else 0) from
        (realSum_eq_copies T (fun z => if z.im ≤ a then 1 else 0)).symm,
    realSum,count_steps h]
  simp [mul_ite]

theorem copy_bounds {T : ℝ} (i : Copies T) :
    0 < copyOrdinate T i ∧ copyOrdinate T i ≤ T := (mem_cutoff.mp i.1.property).2

theorem slope_count {T D : ℝ} (ht : 1 ≤ T) (hd : 0 ≤ D) (hs : CountSlope T D) :
    (Ncount 0 T:ℝ) ≤ 2*D*T := by
  have hz := copies_le_eq (show (0:ℝ) ≤ T by linarith)
  have hh (i : Copies T) : ¬copyOrdinate T i ≤ 0 := not_le.mpr (copy_bounds i).1
  simp only [hh,if_false,Finset.sum_const_zero] at hz
  nlinarith [hs 0 T (by norm_num) (by linarith) le_rfl]

theorem spectrum_cont (T : ℝ) (k : ℤ) : Continuous (spectrum T k) :=
  continuous_finsetSum _ (fun _ _ => (wave_cont _).comp (continuous_id.mul continuous_const))

def freqDiff (T : ℝ) (k : ℤ) (i j : Copies T) :=
  2 * Real.pi * (k:ℝ) * (copyOrdinate T i - copyOrdinate T j)

theorem spectrum_integral {a b : ℝ} (hab : a ≤ b) (T : ℝ) (k : ℤ) :
    ((∫ α in Ioc a b, ‖spectrum T k α‖^2 : ℝ) : ℂ) =
      ∑ i : Copies T, ∑ j : Copies T, finitePhaseKernel a b (freqDiff T k i j) := by
  let f (i j : Copies T) (α : ℝ) :=
    Complex.exp (((freqDiff T k i j:ℂ) * Complex.I) * (α : ℂ))
  have hi (i j : Copies T) : IntervalIntegrable (f i j) volume a b :=
    (by unfold f; fun_prop : Continuous (f i j)).intervalIntegrable _ _
  have he (α : ℝ) : ((‖spectrum T k α‖^2 : ℝ) : ℂ) =
      ∑ i : Copies T, ∑ j : Copies T, f i j α := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    simp only [spectrum,map_sum,Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have aux (x : ℝ) : wave k x = mode x 0 0 k := by simp [mode]
    rw [aux,aux,mode_conj,neg_zero]
    simp only [mode,wave,fourier_coe_apply,← Complex.exp_add]
    unfold f
    congr 1
    unfold freqDiff
    push_cast
    ring
  rw [← integral_complex_ofReal,← intervalIntegral.integral_of_le hab]
  simp_rw [he]
  have hint (i : Copies T) : IntervalIntegrable (fun x => ∑ j, f i j x) volume a b := by
    rw [show (fun x => ∑ j, f i j x) = ∑ j, f i j from
      funext (fun x => (Finset.sum_apply _ _ _).symm)]
    exact IntervalIntegrable.sum Finset.univ (f:=f i) (fun j _ => hi i j)
  rw [intervalIntegral.integral_finsetSum (fun i _ => hint i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum (f:=f i) (fun j _ => hi i j)]
  exact Finset.sum_congr rfl fun j _ => integral_phase_eq_finitePhaseKernel _ _ _

theorem metric_row {a b T R D : ℝ} {k : ℤ} (hab : a ≤ b) (hk : k ≠ 0)
    (hr : 1 ≤ R) (hd : 0 ≤ D) (hs : CountSlope T D) (i : Copies T) :
    (∑ j : Copies T, ‖finitePhaseKernel a b (freqDiff T k i j)‖) ≤
      (Ncount 0 T:ℝ)*(2/R) + (b-a)*(3*D*R) := by
  let u := max 0 (copyOrdinate T i - R)
  let v := min T (copyOrdinate T i + R)
  have hr' : 0 < R := by linarith
  obtain ⟨hi,hi'⟩ := copy_bounds i
  have hul : u ≤ copyOrdinate T i := max_le hi.le (by linarith)
  have hvr : copyOrdinate T i ≤ v := le_min hi' (by linarith)
  have huv := hul.trans hvr
  have hvt : v ≤ T := min_le_left _ _
  have hx := hs u v (le_max_left _ _) huv hvt
  have hlen : v-u+1 ≤ 3*R := by
    unfold v u
    linarith [le_max_right 0 (copyOrdinate T i-R), min_le_right T (copyOrdinate T i+R)]
  have hy : (Ncount 0 v:ℝ)-Ncount 0 u ≤ 3*D*R :=
    hx.trans (by linarith [mul_le_mul_of_nonneg_left hlen hd])
  have hf (j : Copies T) (h : R ≤ |copyOrdinate T i-copyOrdinate T j|) :
      ‖finitePhaseKernel a b (freqDiff T k i j)‖ ≤ 2/R := by
    have hp : 1 ≤ |(k:ℝ)| := by
      rcases lt_or_gt_of_ne hk with h|h
      · exact le_trans (by exact_mod_cast (show (1 : ℤ) ≤ -k by omega)) (neg_le_abs _)
      · exact le_trans (by exact_mod_cast (show (1 : ℤ) ≤ k by omega)) (le_abs_self _)
    have hh : R ≤ |freqDiff T k i j| := by
      rw [freqDiff,abs_mul,abs_mul,abs_mul,abs_of_pos Real.pi_pos,
        abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact h.trans (le_mul_of_one_le_left (abs_nonneg _) (one_le_mul_of_one_le_of_one_le
        (by linarith [Real.pi_gt_three]) hp))
    exact (norm_finitePhaseKernel_le (abs_pos.mp (hr'.trans_le hh)) a b).trans
      (div_le_div_of_nonneg_left (by norm_num) hr' hh)
  refine le_trans (b:=∑ j : Copies T, (2/R + (b-a) *
    ((if copyOrdinate T j ≤ v then (1:ℝ) else 0) -
     (if copyOrdinate T j ≤ u then (1:ℝ) else 0)))) ?_ ?_
  · refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨hj,hj'⟩ := copy_bounds j
    by_cases h : copyOrdinate T j ≤ u
    · rw [if_pos h,if_pos (h.trans huv),sub_self,mul_zero,add_zero]
      exact hf j ((show R ≤ copyOrdinate T i-copyOrdinate T j by
        rcases le_max_iff.mp h with he|he <;> linarith).trans (le_abs_self _))
    rw [if_neg h]
    by_cases h' : copyOrdinate T j ≤ v
    · rw [if_pos h',← integral_phase_eq_finitePhaseKernel]
      have hb' := intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b) (C:=1)
        (f:=fun t : ℝ => Complex.exp (((freqDiff T k i j:ℂ)*Complex.I)*(t:ℂ)))
        (fun t _ => by rw [Complex.norm_exp]; simp)
      rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hb'
      linarith [show 0 ≤ 2/R by positivity]
    rw [if_neg h',sub_self,mul_zero,add_zero]
    exact hf j ((show R ≤ -(copyOrdinate T i-copyOrdinate T j) by
      have hx' : ¬copyOrdinate T j ≤ copyOrdinate T i + R := fun he => h' (le_min hj' he)
      linarith).trans (neg_le_abs _))
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,card_copies,nsmul_eq_mul,
    ← Finset.mul_sum,Finset.sum_sub_distrib,copies_le_eq hvt,copies_le_eq (huv.trans hvt)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hab))

theorem spectrum_square {a b R D : ℝ} {k : ℤ} (hab : a ≤ b) (hk : k ≠ 0)
    (hr : 1 ≤ R) (hd : 0 ≤ D) (hs : CountSlope (R ^ 2) D) :
    (∫ α in Ioc a b, ‖spectrum (R^2) k α‖^2) ≤ 2*(4+3*(b-a))*D^2*R^3 := by
  have hr' : 0 < R := by linarith
  have hn := slope_count (show 1 ≤ R^2 by nlinarith) hd hs
  have h := _root_.norm_sum_le Finset.univ
    (fun i : Copies (R^2) => ∑ j : Copies (R^2), finitePhaseKernel a b (freqDiff _ k i j))
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs,← Complex.norm_real,spectrum_integral hab]
  refine h.trans ((Finset.sum_le_sum (fun i _ =>
    (_root_.norm_sum_le _ _).trans (metric_row hab hk hr hd hs i))).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,card_copies,nsmul_eq_mul]
  have hp := sub_nonneg.mpr hab
  refine (mul_le_mul hn (add_le_add (mul_le_mul_of_nonneg_right hn
    (show 0 ≤ 2/R by positivity)) le_rfl) (by positivity) (by positivity)).trans_eq ?_
  field_simp
  ring

def gridModes (m : ℕ) := (Finset.Icc (-((m:ℤ)^3)) ((m:ℤ)^3)).erase 0

def gridPower (m : ℕ) (α : ℝ) := ∑ k ∈ gridModes m, ‖spectrum ((m:ℝ)^32) k α‖^2

theorem power_int (a b : ℝ) (m : ℕ) :
    IntegrableOn (gridPower m) (Ioc a b) volume :=
  (continuous_finsetSum _ (fun _ _ => (spectrum_cont _ _).norm.pow 2)).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self

theorem power_bound {a b : ℝ} (hab : a ≤ b) : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
    (∫ α in Ioc a b, gridPower m α) ≤ C*(m:ℝ)^53 := by
  obtain ⟨A,hA,h⟩ := global_slope
  have hpos : 0 < 4+3*(b-a) := by linarith
  let K := 2*(4+3*(b-a))*(40*A)^2
  have hK : 0 < K := by unfold K; positivity
  refine ⟨3*K,by positivity,?_⟩
  intro m hm
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < (m:ℝ) := by linarith
  have ht : 1 ≤ (m:ℝ)^32 := one_le_pow₀ hm'
  have hl : 1+Real.log ((m:ℝ)^32+4) ≤ 40*m := by
    have hh := Real.log_le_log (show (0:ℝ) < (m:ℝ)^32+4 by positivity)
      (show (m:ℝ)^32+4 ≤ 5*(m:ℝ)^32 by linarith)
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hh
    norm_num at hh
    linarith [Real.log_le_sub_one_of_pos hp,Real.log_le_sub_one_of_pos (show (0:ℝ)<5 by norm_num)]
  have hR : 1 ≤ (m:ℝ)^16 := one_le_pow₀ hm'
  have hs : CountSlope (((m:ℝ)^16)^2) (40*A*m) := by
    rw [← pow_mul]
    intro s t h0 h1 h2
    refine (h _ ht s t h0 h1 h2).trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    linarith [mul_le_mul_of_nonneg_left hl hA.le]
  have hcard : ((gridModes m).card : ℝ) ≤ 3*(m:ℝ)^3 := by
    refine (Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset _ _))).trans ?_
    rw [Int.card_Icc,← Int.cast_natCast (R:=ℝ),Int.toNat_of_nonneg (by
      have h3 : 0 ≤ (m:ℤ)^3 := by positivity
      omega)]
    push_cast
    linarith [show 1 ≤ (m:ℝ)^3 from one_le_pow₀ hm']
  unfold gridPower
  have hint (k : ℤ) : IntegrableOn (fun α => ‖spectrum ((m:ℝ)^32) k α‖^2) (Ioc a b) :=
    ((spectrum_cont _ k).norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [integral_finsetSum _ (fun i _ => hint i)]
  refine le_trans (b:=∑ _ ∈ gridModes m, K*(m:ℝ)^50) ?_ ?_
  · refine Finset.sum_le_sum fun k hk => ?_
    have hq := spectrum_square hab (Finset.mem_erase.mp hk).1 hR (by positivity) hs
    rw [← pow_mul] at hq
    exact hq.trans_eq (by unfold K; ring)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ K*(m:ℝ)^50)).trans_eq (by ring)

theorem ae_modes_on {a b : ℝ} (hab : a ≤ b) :
    ∀ᵐ α ∂(volume.restrict (Ioc a b)), ∀ᶠ m : ℕ in atTop,
      SmallModes ((m:ℝ)^32) α (1/(m:ℝ)^4) (m^3) := by
  let μ := volume.restrict (Ioc a b)
  let bad (m : ℕ) := {α | 1 ≤ m ∧ (m:ℝ)^56 ≤ gridPower m α}
  obtain ⟨C,hC,h⟩ := power_bound hab
  have hbad (m : ℕ) : μ (bad m) ≤ ENNReal.ofReal (C * (1/(m:ℝ)^3)) := by
    by_cases hm : 1 ≤ m
    · have hp : 0 < (m:ℝ) := by exact_mod_cast hm
      have hs := mul_meas_ge_le_integral_of_nonneg (μ:=μ)
        (ae_of_all _ fun α => show 0 ≤ gridPower m α from Finset.sum_nonneg fun k _ =>
          sq_nonneg _) (power_int a b m) ((m:ℝ)^56)
      have he : bad m = {α | (m:ℝ)^56 ≤ gridPower m α} := by ext; simp [bad,hm]
      rw [he,← ofReal_measureReal (measure_ne_top _ _)]
      apply ENNReal.ofReal_le_ofReal
      apply (mul_le_mul_iff_right₀ (show 0 < (m:ℝ)^56 by positivity)).mp
      refine hs.trans ((h m hm).trans_eq ?_)
      field_simp
    simp [bad,hm]
  have hsum : Summable (fun m : ℕ => C * (1/(m:ℝ)^3)) :=
    ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (3:ℕ)))).mul_left C
  have hev := ae_eventually_notMem (μ:=μ) (s:=bad)
    (ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hbad))
  filter_upwards [hev] with α hα
  filter_upwards [hα,eventually_ge_atTop (1:ℕ)] with m hm h1
  intro k hk hk'
  have hp : 0 < (m:ℝ) := by exact_mod_cast h1
  have ht : gridPower m α < (m:ℝ)^56 := lt_of_not_ge (fun hh => hm ⟨h1,hh⟩)
  have hk'' : k ∈ gridModes m := Finset.mem_erase.mpr ⟨hk',by simpa using hk⟩
  have hu := (Finset.single_le_sum (f:=fun i => ‖spectrum ((m:ℝ)^32) i α‖^2)
    (fun i _ => sq_nonneg _) hk'').trans ht.le
  rw [show (m:ℝ)^32 * (1/(m:ℝ)^4) = (m:ℝ)^28 by field_simp]
  rw [show (56:ℕ) = 28*2 by decide,pow_mul] at hu
  exact le_of_sq_le_sq hu (by positivity)

theorem ae_modes :
    ∀ᵐ α : ℝ, ∀ᶠ m : ℕ in atTop, SmallModes ((m:ℝ)^32) α (1/(m:ℝ)^4) (m^3) := by
  have hall (j : ℕ) := (ae_restrict_iff' measurableSet_Ioc).mp
    (ae_modes_on (a:=-(j:ℝ)) (b:=j) (by linarith [Nat.cast_nonneg (α:=ℝ) j]))
  filter_upwards [ae_all_iff.mpr hall] with α h
  obtain ⟨j,hj⟩ := exists_nat_gt |α|
  exact h j ⟨by linarith [neg_le_abs α],by linarith [le_abs_self α]⟩

end RiemannResearch.Analysis.FZInterval
