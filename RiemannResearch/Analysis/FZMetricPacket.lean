import RiemannResearch.Analysis.FZSharpInterval
import RiemannResearch.Analysis.FZSmoothedStep
import RiemannResearch.Analysis.FZActualPrimitive
import Mathlib.Tactic

/-!
# A finite harmonic test for all sharp prefixes

For the interval problem of Ford–Soundararajan–Zaharescu (arXiv:0805.2745,
Conjecture 1), an elementary substitute for a sharp Erdős–Turán inequality
suffices in the metric argument. Test the primitive on either side against
a positive squared packet. The constant mode, including all endpoint atoms,
cancels by comparison with another packet at the boundary.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

def spectrum (T : ℝ) (k : ℤ) (α : ℝ) :=
  ∑ i : Copies T, wave k (α * copyOrdinate T i)

theorem pair_le_spectrum {T B α : ℝ} {k : ℤ} (ht : 0 < T) (hk : k ≠ 0)
    (hs : ‖spectrum T k α‖ ≤ T * B) : ‖pair (M α T) (wave k)‖ ≤ B := by
  have hv := congrArg norm (primitive_wave α T k)
  rw [norm_mul,norm_neg,reading,int_wave,if_neg hk,mul_zero,sub_zero,norm_div,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] at hv
  simp only [point,wave_fract] at hv
  have hk' : 1 ≤ |(k:ℝ)| := by
    rcases lt_or_gt_of_ne hk with h|h
    · exact le_trans (by exact_mod_cast (show (1 : ℤ) ≤ -k by omega)) (neg_le_abs _)
    · exact le_trans (by exact_mod_cast (show (1 : ℤ) ≤ k by omega)) (le_abs_self _)
  have hr : 1 ≤ ‖rate k‖ := by
    simp only [rate,norm_mul,Complex.norm_I,mul_one,Complex.norm_ofNat,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_intCast]
    exact one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) hk'
  refine (le_mul_of_one_le_left (norm_nonneg _) hr).trans (hv.le.trans ?_)
  exact (div_le_iff₀ ht).mpr (by rw [mul_comm]; exact hs)

def packetIntegral (F : ℝ → ℝ) (n : ℕ) (x : ℝ) :=
  ∫ t, F t * ‖packet n x 0 t‖^2 ∂unitMeasure

theorem packet_pair (α T : ℝ) (n : ℕ) (x : ℝ) :
    (packetIntegral (M α T) n x : ℂ) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        mode x 0 0 ((i:ℤ)-j) * pair (M α T) (wave ((j:ℤ)-i)) := by
  let g (i j : ℕ) (t : ℝ) := mode x 0 0 ((i:ℤ)-j) *
    ((M α T t:ℂ) * wave ((j:ℤ)-i) t)
  have hi (i j : ℕ) : Integrable (g i j) unitMeasure :=
    (int_pair (meas_M α T) (abs_M α T)
      ((wave_cont _).integrableOn_Icc.mono_set Ioc_subset_Icc_self)).const_mul _
  have he (t : ℝ) : ((M α T t * ‖packet n x 0 t‖^2 : ℝ) : ℂ) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, g i j t := by
    rw [Complex.ofReal_mul,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    simp only [packet,map_sum,Finset.sum_mul]
    simp only [Finset.mul_sum,mode_conj,neg_zero,mode_add]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← sub_eq_add_neg, mode_shift x 0 t,neg_sub]
    unfold g
    ring
  rw [packetIntegral,← integral_complex_ofReal]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact integral_const_mul _ _

def SmallModes (T α B : ℝ) (n : ℕ) : Prop :=
  ∀ k ∈ Finset.Icc (-(n:ℤ)) (n:ℤ), k ≠ 0 → ‖spectrum T k α‖ ≤ T * B

theorem packet_compare {T α B : ℝ} {n : ℕ} (ht : 0 < T) (hb : 0 ≤ B)
    (h : SmallModes T α B n) (x y : ℝ) :
    packetIntegral (M α T) n x - packetIntegral (M α T) n y ≤ (n:ℝ)^2 * (2*B) := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,packet_pair,packet_pair,
    ← Finset.sum_sub_distrib]
  refine (_root_.norm_sum_le _ _).trans ?_
  refine le_trans (b:=∑ _ ∈ Finset.range n, ∑ _ ∈ Finset.range n, 2*B) ?_
    (by simp [sq,mul_assoc])
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← Finset.sum_sub_distrib]
  refine (_root_.norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  by_cases he : i = j
  · subst j
    simp only [sub_self,mode_zero,norm_zero]
    positivity
  have hk : (j:ℤ)-i ≠ 0 := by omega
  have hh := pair_le_spectrum ht hk (h _ (Finset.mem_Icc.mpr (by
    simp only [Finset.mem_range] at hi hj
    constructor <;> omega)) hk)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,mode_norm,mode_norm,zero_mul,Real.exp_zero,one_mul]
  linarith

theorem packet_integrable (α T : ℝ) (n : ℕ) (x : ℝ) :
    Integrable (fun t => M α T t * ‖packet n x 0 t‖^2) unitMeasure := by
  have hc : Continuous (fun t => ((‖packet n x 0 t‖^2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((packet_cont n x 0).norm.pow 2)
  have hh := int_pair (meas_M α T) (abs_M α T)
    (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  refine hh.re.congr (ae_of_all _ fun t => ?_)
  change ((M α T t:ℂ) * ((‖packet n x 0 t‖^2 : ℝ):ℂ)).re = M α T t * ‖packet n x 0 t‖^2
  rw [← Complex.ofReal_mul,Complex.ofReal_re]

theorem packet_local {T α a d : ℝ} (ht : 0 < T) (hd : 0 < d) (ha : 0 ≤ a)
    (ha' : a + 2 * d ≤ 1) (n : ℕ) :
    let L := (Ncount 0 T:ℝ) / T
    (M α T a - 2*L*d) * n - 2*L/d^2 ≤ packetIntegral (M α T) n (a+d) ∧
    packetIntegral (M α T) n (a+d) ≤ (M α T (a+2*d) + 2*L*d) * n + 2*L/d^2 := by
  intro L
  let w := fun t => ‖packet n (a+d) 0 t‖^2
  let u := M α T a - 2*L*d
  let v := M α T (a+2*d) + 2*L*d
  have hL : 0 ≤ L := by unfold L; positivity
  have hw : Integrable w unitMeasure :=
    ((packet_cont _ _ _).norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he : ∫ t, w t ∂unitMeasure = n := by simp [w,packet_parseval]
  have hs (t : ℝ) (hy : t ∈ Icc (0:ℝ) 1) : |M α T t| ≤ L := by
    simpa [abs_of_pos ht] using abs_M α T t hy
  have hboth : ∀ᵐ t ∂unitMeasure, u*w t-2*L/d^2 ≤ M α T t*w t ∧
      M α T t*w t ≤ v*w t+2*L/d^2 := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))]
      with t ht'
    have hy := Ioc_subset_Icc_self ht'
    have hw0 : 0 ≤ w t := sq_nonneg _
    by_cases hi : a ≤ t ∧ t ≤ a+2*d
    · have h1 := M_slope ht α a t ha hi.1 hy.2
      have h2 := M_slope ht α t (a+2*d) hy.1 hi.2 ha'
      change _ ≤ L*_ at h1 h2
      have hu : u ≤ M α T t := by unfold u; nlinarith [hi.2]
      have hv : M α T t ≤ v := by unfold v; nlinarith [hi.1]
      constructor <;> linarith [mul_le_mul_of_nonneg_right hu hw0,
        mul_le_mul_of_nonneg_right hv hw0,show 0 ≤ 2*L/d^2 by positivity]
    have hgap : d ≤ |offset (a+d) t| := by
      rw [offset_abs (by constructor <;> linarith) hy]
      refine le_min ?_ ?_
      · rw [le_abs]
        by_cases h : a ≤ t
        · exact Or.inr (by linarith [lt_of_not_ge (fun h' => hi ⟨h,h'⟩)])
        exact Or.inl (by linarith)
      · have ht0 := hy.1
        have ht1 := hy.2
        rcases le_total (a+d) t with h|h
        · rw [abs_of_nonpos (by linarith : a+d-t ≤ 0)]
          linarith
        rw [abs_of_nonneg (by linarith : 0 ≤ a+d-t)]
        linarith
    have hp := packet_edge n (a+d) 0 t
    simp only [abs_zero,mul_zero,Real.exp_zero] at hp
    have htail : w t ≤ 1/d^2 := by
      have hv := (mul_le_mul_of_nonneg_left hgap (norm_nonneg _)).trans hp
      rw [le_div_iff₀ (by positivity : 0 < d^2)]
      unfold w
      rw [← mul_pow]
      exact pow_le_one₀ (by positivity) hv
    have hu : u - M α T t ≤ 2*L := by
      unfold u
      nlinarith [abs_le.mp (hs a ⟨ha,by linarith⟩),abs_le.mp (hs t hy)]
    have hv : M α T t - v ≤ 2*L := by
      unfold v
      nlinarith [abs_le.mp (hs (a+2*d) ⟨by linarith,ha'⟩),abs_le.mp (hs t hy)]
    have ht2 := mul_le_mul_of_nonneg_left htail (show 0 ≤ 2*L by positivity)
    rw [← mul_div_assoc (2*L) 1 (d^2),mul_one] at ht2
    constructor <;> linarith [mul_le_mul_of_nonneg_right hu hw0,
      mul_le_mul_of_nonneg_right hv hw0]
  have h1 := integral_mono_ae ((hw.const_mul u).sub (integrable_const (2*L/d^2)))
    (packet_integrable α T n (a+d)) (hboth.mono fun _ h => h.1)
  have h2 := integral_mono_ae (packet_integrable α T n (a+d))
    ((hw.const_mul v).add (integrable_const (2*L/d^2))) (hboth.mono fun _ h => h.2)
  simp only [Pi.sub_apply,Pi.add_apply] at h1 h2
  rw [integral_sub (hw.const_mul u) (integrable_const _),integral_const_mul,he,
    integral_const] at h1
  rw [integral_add (hw.const_mul v) (integrable_const _),integral_const_mul,he,
    integral_const] at h2
  have hunit : unitMeasure.real univ = 1 := by simp [unitMeasure,Measure.real]
  rw [hunit,one_smul] at h1 h2
  exact ⟨h1,h2⟩

theorem packet_prefix {T α : ℝ} {m : ℕ} (ht : 0 < T) (hm : 2 ≤ m)
    (h : SmallModes T α (1 / (m : ℝ) ^ 4) (m ^ 3)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    |M α T u| ≤ (8*((Ncount 0 T:ℝ)/T)+2)/m := by
  let L := (Ncount 0 T:ℝ)/T
  let d := 1/(m:ℝ)
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < (m:ℝ) := by linarith
  have hd : 0 < d := by unfold d; positivity
  have hd' : 2*d ≤ 1 := by unfold d; field_simp; linarith
  have hL : 0 ≤ L := by unfold L; positivity
  have hdiff (a b : ℝ) (ha : 0 ≤ a) (ha' : a+2*d ≤ 1) (hb : 0 ≤ b) (hb' : b+2*d ≤ 1) :
      M α T a - M α T (b+2*d) ≤ (8*L+2)/m := by
    have x := (packet_local (α:=α) ht hd ha ha' (m^3)).1
    have y := (packet_local (α:=α) ht hd hb hb' (m^3)).2
    have z := packet_compare ht (by positivity) h (a+d) (b+d)
    push_cast at x y z
    apply (mul_le_mul_iff_left₀ (show 0 < (m:ℝ)^3 by positivity)).mp
    have he : 2*L/d^2 = 2*L*(m:ℝ)^2 := by unfold d; field_simp
    have he' : 4*L*d*(m:ℝ)^3 = 4*L*(m:ℝ)^2 := by unfold d; field_simp
    have he'' : ((m:ℝ)^3)^2 * (2 * (1 / (m:ℝ)^4)) = 2*(m:ℝ)^2 := by field_simp
    have he3 : (8*L+2)/m*(m:ℝ)^3 = (8*L+2)*(m:ℝ)^2 := by field_simp
    unfold L at he he' he3 ⊢
    linarith only [x,y,z,he,he',he'',he3]
  have hs : 2*d*L ≤ (8*L+2)/m := by
    unfold d
    field_simp
    linarith
  rw [abs_le]
  constructor
  · by_cases ha : 2*d ≤ u
    · have hh := hdiff 0 (u-2*d) le_rfl (by linarith) (by linarith) (by linarith [hu.2])
      rw [sub_add_cancel,(M_ends α T).1] at hh
      linarith
    have hh := M_slope ht α 0 u le_rfl hu.1 hu.2
    rw [(M_ends α T).1] at hh
    change _ ≤ L*_ at hh
    change -((8*L+2)/m) ≤ _
    nlinarith
  · by_cases ha : u+2*d ≤ 1
    · have hh := hdiff u (1-2*d) hu.1 ha (by linarith) (by linarith)
      rw [sub_add_cancel,(M_ends α T).2] at hh
      simpa using hh
    have hh := M_slope ht α u 1 hu.1 hu.2 le_rfl
    rw [(M_ends α T).2] at hh
    change _ ≤ L*_ at hh
    change _ ≤ (8*L+2)/m
    nlinarith

end RiemannResearch.Analysis.FZInterval
