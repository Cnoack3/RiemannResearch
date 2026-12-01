import RiemannResearch.Analysis.DyadicZeroWassersteinLaws
import RiemannResearch.Analysis.GaussianLandauGram

/-!
The Gaussian Fourier moment and summable-grid estimates in *Two joint laws
for zeta zeros in a dyadic height interval*. The physical ordinates have
analytic multiplicities and the scale vector is averaged over Lebesgue measure.
-/
noncomputable section
open Filter MeasureTheory Set Zeta23 ProbabilityTheory
open scoped BigOperators Topology ENNReal ComplexConjugate Pointwise
namespace RiemannResearch.Analysis.ActualDyadicJointLaws
open DyadicZeroWasserstein ActualZeroOrdinate MontgomeryLocalMass

/-- A mode of a real vector of scales. Each factor has unit modulus. -/
def vectorPhase {d : ℕ} (h : Fin d → ℝ) (γ : ℝ) (a : Fin d → ℝ) : ℂ :=
  ∏ j, Complex.exp (((h j * γ : ℝ) : ℂ) * Complex.I * (a j : ℂ))

def scaleGaussian (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d => gaussianReal 0 2)

instance (d : ℕ) : IsProbabilityMeasure (scaleGaussian d) := by
  unfold scaleGaussian
  infer_instance

private theorem scalar_gaussian_phase (v : ℝ) :
    (∫ t : ℝ, Complex.exp ((v : ℂ)*Complex.I*(t : ℂ)) ∂gaussianReal 0 2) =
      (Real.exp (-v^2) : ℂ) := by
  change complexMGF id (gaussianReal 0 2) ((v : ℂ)*Complex.I) = _
  rw [complexMGF_id_gaussianReal]
  simp only [NNReal.coe_ofNat, Complex.ofReal_ofNat, Complex.ofReal_zero, zero_mul, zero_add,
    mul_pow, Complex.I_sq, mul_neg_one]
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

private theorem phase_pair {d : ℕ} (h : Fin d → ℝ) (u v : ℝ) (a : Fin d → ℝ) :
    vectorPhase h u a * star (vectorPhase h v a) = vectorPhase h (u-v) a := by
  unfold vectorPhase
  change (∏ j, _) * conj (∏ j, _) = _
  rw [map_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

private theorem vectorPhase_integrable {d : ℕ} (h : Fin d → ℝ) (u : ℝ) :
    Integrable (vectorPhase h u) (scaleGaussian d) := by
  have hv : Continuous (vectorPhase h u) := by unfold vectorPhase; fun_prop
  apply Integrable.of_bound (C := 1) hv.aestronglyMeasurable
  apply ae_of_all
  intro a
  simp only [vectorPhase, norm_prod, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

theorem gaussian_vector_gram {d : ℕ} (T : ℝ) (h : Fin d → ℝ) :
    (∫ a, ‖∑ i : Copies T, vectorPhase h (copyOrdinate T i) a‖^2 ∂scaleGaussian d) =
      ∑ i : Copies T, ∑ j : Copies T,
        Real.exp (-(∑ k, (h k * (copyOrdinate T i - copyOrdinate T j))^2)) := by
  classical
  have hphase (v : ℝ) : (∫ a, vectorPhase h v a ∂scaleGaussian d) =
      (Real.exp (-(∑ j, (h j * v)^2)) : ℂ) := by
    unfold vectorPhase scaleGaussian
    rw [integral_fintype_prod_eq_prod (fun j (t : ℝ) => Complex.exp (((h j * v : ℝ) : ℂ) * Complex.I * (t : ℂ)))]
    simp_rw [scalar_gaussian_phase]
    rw [← Complex.ofReal_prod, ← Real.exp_sum, Finset.sum_neg_distrib]
  have hx (a : Fin d → ℝ) :
      ((‖∑ i : Copies T, vectorPhase h (copyOrdinate T i) a‖^2 : ℝ) : ℂ) =
        ∑ i : Copies T, ∑ j : Copies T, vectorPhase h (copyOrdinate T i - copyOrdinate T j) a := by
    rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, Finset.sum_mul]
    simp only [Finset.mul_sum, ← Complex.star_def, phase_pair]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [hx]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => vectorPhase_integrable _ _))]
  simp_rw [integral_finsetSum _ (fun j _ => vectorPhase_integrable _ _), hphase]
  push_cast
  rfl

/-- Gaussian smoothing bounds the complete pair sum, including every coincident label. -/
theorem gaussian_vector_gram_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (h : Fin d → ℝ), (∃ k, 1 ≤ |h k|) →
    ∀ T : ℝ, 0 ≤ T →
      (∫ a, ‖∑ i : Copies T, vectorPhase h (copyOrdinate T i) a‖^2 ∂scaleGaussian d) ≤
        (Ncount 0 T : ℝ) * C * Real.log (T+3) := by
  obtain ⟨C,hC,hrow⟩ := exists_actual_cauchy_row_bound
  refine ⟨C,hC,?_⟩
  rintro d h ⟨k,hk⟩ T hT
  have hbound (x : ℝ) : Real.exp (-(∑ j, (h j*x)^2)) ≤ MontgomeryPoisson.cauchyWeight x := by
    have hs := Finset.single_le_sum (s := Finset.univ)
      (f := fun j : Fin d => (h j*x)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ k)
    have hk2 : 1 ≤ (h k)^2 := by nlinarith [sq_abs (h k), sq_nonneg (|h k|-1)]
    have hx : x^2 ≤ ∑ j, (h j*x)^2 := by
      rw [mul_pow] at hs
      nlinarith [mul_le_mul_of_nonneg_right hk2 (sq_nonneg x)]
    rw [Real.exp_neg]
    unfold MontgomeryPoisson.cauchyWeight
    rw [← one_div]
    apply (div_le_div_iff₀ (Real.exp_pos _) (by positivity)).2
    nlinarith [Real.add_one_le_exp (∑ j, (h j*x)^2)]
  rw [gaussian_vector_gram, mul_assoc]
  calc
    _ ≤ ∑ _i : Copies T, C * Real.log (T+3) := by
      apply Finset.sum_le_sum
      intro i _
      exact (Finset.sum_le_sum (fun j _ => hbound _)).trans (hrow T hT _)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, card_copies, nsmul_eq_mul]

theorem volume_ac_scaleGaussian (d : ℕ) :
    (volume : Measure (Fin d → ℝ)) ≪ scaleGaussian d := by
  induction d with
  | zero =>
    rw [Measure.volume_pi_eq_dirac, scaleGaussian, Measure.pi_of_empty]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    have hv : MeasurePreserving e (volume : Measure (Fin (n+1) → ℝ))
        ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
      volume_preserving_piFinSuccAbove _ _
    have hg : MeasurePreserving e (scaleGaussian (n+1))
        ((gaussianReal 0 2).prod (scaleGaussian n)) :=
      measurePreserving_piFinSuccAbove (fun _ => gaussianReal 0 2) _
    have hp := (gaussianReal_absolutelyContinuous' 0 (by norm_num : (2 : NNReal) ≠ 0)).prod ih
    rw [← (hv.symm e).map_eq, ← (hg.symm e).map_eq]
    intro s hs
    rw [e.symm.map_apply] at hs ⊢
    exact hp hs

def modeEnergy {d : ℕ} (T : ℝ) (h a : Fin d → ℝ) : ℝ :=
  ‖∑ i : Copies T, vectorPhase h (copyOrdinate T i) a‖^2

private theorem modeEnergy_integrable {d : ℕ} (T : ℝ) (h : Fin d → ℝ) :
    Integrable (modeEnergy T h) (scaleGaussian d) := by
  have hcont : Continuous (modeEnergy T h) := by unfold modeEnergy vectorPhase; fun_prop
  apply Integrable.of_bound hcont.aestronglyMeasurable ((Ncount 0 T : ℝ)^2)
  apply ae_of_all
  intro a
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ modeEnergy T h a from sq_nonneg _)]
  unfold modeEnergy
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  apply (_root_.norm_sum_le _ _).trans
  have hsingle (i : Copies T) : ‖vectorPhase h (copyOrdinate T i) a‖ = 1 := by
    simp [vectorPhase, norm_prod, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  simp only [hsingle,Finset.sum_const,Finset.card_univ,card_copies,nsmul_eq_mul,mul_one, le_refl]

/-- Gaussian Markov and Borel–Cantelli for finite, moving families of actual
modes and heights. The numerical summability condition concerns only the
chosen grids, thresholds and the actual cumulative count. -/
theorem ae_grid_modes {d : ℕ} (times : ℕ → Finset ℝ) (modes : ℕ → Finset (Fin d → ℝ))
    (R : ℕ → ℝ) (hR : ∀ n, 0 < R n) (ht : ∀ n, ∀ t ∈ times n, 0 ≤ t)
    (hh : ∀ n, ∀ h ∈ modes n, ∃ k, 1 ≤ |h k|)
    (hs : Summable (fun n => (∑ t ∈ times n, ∑ _h ∈ modes n,
      (Ncount 0 t : ℝ)*Real.log (t+3))/(R n)^2)) :
    ∀ᵐ a : (Fin d → ℝ) ∂volume, ∀ᶠ n : ℕ in atTop, ∀ t ∈ times n, ∀ h ∈ modes n,
      modeEnergy t h a < (R n)^2 := by
  let μ := scaleGaussian d
  let : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let V := fun n => ∑ t ∈ times n, ∑ _h ∈ modes n, (Ncount 0 t : ℝ)*Real.log (t+3)
  let E := fun n a => ∑ t ∈ times n, ∑ h ∈ modes n, modeEnergy t h a
  let bad := fun n => {a | (R n)^2 ≤ E n a}
  have hi (n : ℕ) : Integrable (E n) μ :=
    integrable_finsetSum _ (fun t _ => integrable_finsetSum _ (fun h _ => modeEnergy_integrable t h))
  have hpos (n : ℕ) (a : Fin d → ℝ) : 0 ≤ E n a := by
    unfold E modeEnergy; positivity
  obtain ⟨C,hC,hb⟩ := gaussian_vector_gram_bound
  have hint (n : ℕ) : (∫ a, E n a ∂μ) ≤ C * V n := by
    dsimp [E,V]
    rw [integral_finsetSum _ (fun t _ => integrable_finsetSum _ (fun h _ => modeEnergy_integrable t h)),
      Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t htn
    rw [integral_finsetSum _ (fun h _ => modeEnergy_integrable t h), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro h hhn
    exact (hb d h (hh n h hhn) t (ht n t htn)).trans_eq (by ring)
  have hm (n : ℕ) : μ (bad n) ≤ ENNReal.ofReal (C * (V n/(R n)^2)) := by
    have hmark := mul_meas_ge_le_integral_of_nonneg (μ:=μ) (ae_of_all _ (hpos n)) (hi n) ((R n)^2)
    rw [← ofReal_measureReal (measure_ne_top μ (bad n))]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos (hR n))]
    apply le_trans _ (hint n)
    simpa [bad,mul_comm] using hmark
  have hbc := ae_eventually_notMem (μ:=μ) (s:=bad)
    (ne_top_of_le_ne_top (hs.mul_left C).tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hm))
  apply (volume_ac_scaleGaussian d).ae_le
  filter_upwards [hbc] with a ha
  filter_upwards [ha] with n hn t htn h hhn
  have hsub : modeEnergy t h a ≤ E n a := by
    apply (Finset.single_le_sum (f:=fun h => modeEnergy t h a)
      (fun h _ => sq_nonneg _) hhn).trans
    apply Finset.single_le_sum (f:=fun t => ∑ h ∈ modes n, modeEnergy t h a) _ htn
    intro t _
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  exact hsub.trans_lt (lt_of_not_ge hn)

/-- Polynomially many modes on a square-root mesh at exponential blocks.
For instance, a box of Fourier frequencies of logarithmic side length in
fixed dimension has polynomial cardinality as a function of n. -/
theorem ae_polynomial_grid_modes {d : ℕ} (times : ℕ → Finset ℝ)
    (modes : ℕ → Finset (Fin d → ℝ)) (q : ℕ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ht : ∀ n, ∀ t ∈ times n, 0 ≤ t ∧ t ≤ 512 * (256 : ℝ)^n)
    (hh : ∀ n, ∀ h ∈ modes n, ∃ k, 1 ≤ |h k|)
    (htc : ∀ n, ((times n).card : ℝ) ≤ A * (16 : ℝ)^n)
    (hhc : ∀ n, ((modes n).card : ℝ) ≤ B * ((n : ℝ)+1)^q) :
    ∀ᵐ a : (Fin d → ℝ) ∂volume, ∀ᶠ n : ℕ in atTop, ∀ t ∈ times n, ∀ h ∈ modes n,
      modeEnergy t h a < ((128 : ℝ)^n)^2 := by
  apply ae_grid_modes times modes (fun n => (128:ℝ)^n) (fun _ => by positivity)
    (fun n t htt => (ht n t htt).1) hh
  obtain ⟨C,hC,hN⟩ := exists_count_le_height_log
  let L := Real.log 515
  have hL : 0 ≤ L := Real.log_nonneg (by norm_num)
  let K := A*B*C*512*L^2
  have hb (n : ℕ) (t : ℝ) (hnt : t ∈ times n) :
      (Ncount 0 t : ℝ)*Real.log (t+3) ≤ C*512*(256:ℝ)^n*L^2*((n:ℝ)+1)^2 := by
    obtain ⟨ht0,htr⟩ := ht n t hnt
    have hpow : 1 ≤ (256:ℝ)^n := one_le_pow₀ (by norm_num)
    have hlo : 9 ≤ 512*(256:ℝ)^n := by linarith
    have hl (v : ℝ) (hv : 0 < v) (hv' : v ≤ 515*(256:ℝ)^n) :
        Real.log v ≤ ((n:ℝ)+1)*L := by
      have h := Real.log_le_log hv hv'
      rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at h
      have hmono : Real.log 256 ≤ L := Real.log_le_log (by norm_num) (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg (α:=ℝ) n)]
    have hc : (Ncount 0 t : ℝ) ≤ Ncount 0 (512*(256:ℝ)^n) := by
      exact_mod_cast Ncount_mono (a:=0) le_rfl htr
    have hcount := hc.trans ((hN _ hlo).trans (mul_le_mul_of_nonneg_left
      (hl _ (by positivity) (by nlinarith)) (by positivity)))
    have hlog := hl (t+3) (by linarith) (by linarith)
    apply (mul_le_mul hcount hlog (Real.log_nonneg (by linarith)) (by positivity)).trans_eq
    ring
  have hs0 := summable_pow_mul_geometric_of_norm_lt_one (q+2)
    (r:=(1/4:ℝ)) (by norm_num)
  have hs : Summable (fun n : ℕ => K * (((n:ℝ)+1)^(q+2)*(1/4:ℝ)^n)) := by
    have h := (((summable_nat_add_iff 1).2 hs0).mul_left (4*K))
    apply h.congr
    intro n
    push_cast
    rw [pow_succ (1/4:ℝ)]
    ring
  apply Summable.of_nonneg_of_le _ _ hs
  · intro n
    apply div_nonneg _ (sq_nonneg _)
    apply Finset.sum_nonneg
    intro t ht'
    exact Finset.sum_nonneg (fun h _ => mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by linarith [(ht n t ht').1])))
  · intro n
    let D := C*512*(256:ℝ)^n*L^2*((n:ℝ)+1)^2
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hsum : (∑ t ∈ times n, ∑ _h ∈ modes n, (Ncount 0 t : ℝ)*Real.log (t+3)) ≤
        ((times n).card : ℝ)*(((modes n).card : ℝ)*D) := by
      calc
        _ ≤ ∑ _t ∈ times n, ∑ _h ∈ modes n, D := by
          exact Finset.sum_le_sum (fun t htt => Finset.sum_le_sum (fun _ _ => hb n t htt))
        _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]
    have hcard := mul_le_mul (htc n) (mul_le_mul_of_nonneg_right (hhc n) hD)
      (mul_nonneg (Nat.cast_nonneg _) hD) (by positivity)
    apply (div_le_div_of_nonneg_right (hsum.trans hcard) (sq_nonneg _)).trans_eq
    have hg : (16:ℝ)^n*(256:ℝ)^n/((128:ℝ)^n)^2 = (1/4:ℝ)^n := by
      rw [← mul_pow, show ((128:ℝ)^n)^2 = (128^2:ℝ)^n by rw [←pow_mul, Nat.mul_comm, pow_mul], ←div_pow]
      norm_num
    calc
      _ = K*((n:ℝ)+1)^(q+2)*((16:ℝ)^n*(256:ℝ)^n/((128:ℝ)^n)^2) := by
        dsimp [D,K]; rw [pow_add]; ring
      _ = _ := by rw [hg]; ring

def frequencyGrid (d n : ℕ) : Finset (Fin d → ℝ) := by
  classical
  let H : ℤ := ((n+1 : ℕ) : ℤ)^2
  let box := Fintype.piFinset (fun _ : Fin d => Finset.Icc (-H) H)
  exact (box.erase 0).image (fun k j => 2*Real.pi*(k j : ℝ))

def timeGrid (n : ℕ) : Finset ℝ :=
  (Finset.range (512*16^n+1)).image (fun i : ℕ => (i:ℝ)*(16:ℝ)^n)

theorem ae_actual_grid (d : ℕ) :
    ∀ᵐ a : (Fin d → ℝ) ∂volume, ∀ᶠ n : ℕ in atTop, ∀ t ∈ timeGrid n,
      ∀ h ∈ frequencyGrid d n, modeEnergy t h a < ((128:ℝ)^n)^2 := by
  apply ae_polynomial_grid_modes timeGrid (frequencyGrid d) (2*d)
    (A:=513) (B:=(3:ℝ)^d) (by norm_num) (by positivity)
  · intro n t ht
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    have hle : i ≤ 512*16^n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hc : (i:ℝ) ≤ 512*(16:ℝ)^n := by exact_mod_cast hle
    refine ⟨by positivity,(mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_⟩
    rw [mul_assoc,← mul_pow]
    norm_num
  · intro n h hh
    classical
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hh
    have hk' : k ≠ 0 := (Finset.mem_erase.mp hk).1
    obtain ⟨j,hj⟩ : ∃ j, k j ≠ 0 := by
      by_contra! hn
      exact hk' (funext hn)
    refine ⟨j,?_⟩
    have hz : (1:ℝ) ≤ |(k j:ℝ)| := by
      rw [←Int.cast_abs]
      exact_mod_cast Int.one_le_abs hj
    rw [abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)]
    nlinarith [Real.pi_gt_three,mul_le_mul_of_nonneg_left hz
      (by positivity : 0≤2*Real.pi)]
  · intro n
    have h := Finset.card_image_le (s:=Finset.range (512*16^n+1))
      (f:=fun i : ℕ => (i:ℝ)*(16:ℝ)^n)
    rw [Finset.card_range] at h
    change (((Finset.range (512*16^n+1)).image _).card : ℝ) ≤ _
    have h' : (((Finset.range (512*16^n+1)).image (fun i : ℕ => (i:ℝ)*(16:ℝ)^n)).card:ℝ) ≤
        512*(16:ℝ)^n+1 := by exact_mod_cast h
    have : 1 ≤ (16:ℝ)^n := one_le_pow₀ (by norm_num)
    linarith
  · intro n
    classical
    let H : ℤ := ((n+1:ℕ):ℤ)^2
    let box := Fintype.piFinset (fun _ : Fin d => Finset.Icc (-H) H)
    have hcard : (frequencyGrid d n).card ≤ box.card :=
      Finset.card_image_le.trans (Finset.card_le_card (Finset.erase_subset _ _))
    have hc : (Finset.Icc (-H) H).card = 2*(n+1)^2+1 := by
      rw [Int.card_Icc]
      rw [show H = (((n+1)^2 : ℕ) : ℤ) by simp [H]]
      omega
    have hb : box.card = (2*(n+1)^2+1)^d := by
      simp [box,Fintype.card_piFinset,hc]
    rw [hb] at hcard
    have hh : ((frequencyGrid d n).card:ℝ) ≤ (2*((n:ℝ)+1)^2+1)^d := by exact_mod_cast hcard
    apply hh.trans
    have hbase : 2*((n:ℝ)+1)^2+1 ≤ 3*((n:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
    have := pow_le_pow_left₀ (by positivity) hbase d
    simpa only [mul_pow,pow_mul] using this


theorem vectorPhase_eq_phase {d : ℕ} (h a : Fin d → ℝ) (γ : ℝ) :
    vectorPhase h γ a = ZeroOrdinate.phase (∑ j, h j*a j) γ := by
  unfold vectorPhase ZeroOrdinate.phase
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem vector_signal_eq_ordinate {d : ℕ} (T : ℝ) (h a : Fin d → ℝ) :
    (∑ i : Copies T, vectorPhase h (copyOrdinate T i) a) = ordinateSum T (∑ j, h j*a j) := by
  simp only [vectorPhase_eq_phase]
  unfold ordinateSum
  rw [sum_eq_copies]
  rfl

private theorem signal_increment_le {T S : ℝ} (hS : 0 ≤ S) (hst : S ≤ T) (u : ℝ) :
    ‖ordinateSum T u - ordinateSum S u‖ ≤ (Ncount S T : ℝ) := by
  rw [ordinateSum,ordinateSum,sum_sub_eq_window_sum _ _ hS hst]
  apply (_root_.norm_sum_le _ _).trans
  simp only [norm_mul,ZeroOrdinate.phase_norm,mul_one,Complex.norm_natCast]
  rw [Ncount,finsum_mem_eq_finite_toFinset_sum _ (zerosIn_finite S T),Nat.cast_sum]

private theorem count_integer_span :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (S : ℝ) (k : ℕ), 0 ≤ S →
      (Ncount S (S+k) : ℝ) ≤ k * C * Real.log (S+k+3) := by
  obtain ⟨C,hC,hcount⟩ := RvM.zeta_local_zero_count
  refine ⟨C,hC,?_⟩
  intro S k hS
  induction k with
  | zero =>
    have hh := Ncount_add (show S ≤ S from le_rfl) (show S ≤ S from le_rfl)
    have hn : Ncount S S = 0 := by omega
    simp [hn]
  | succ k ih =>
    have hSk : 0 ≤ S+k := by positivity
    have hcnt := hcount (S+k)
    rw [abs_of_nonneg hSk] at hcnt
    have he : S+(k+1:ℕ) = S+(k:ℝ)+1 := by push_cast; ring
    have hadd : (Ncount S (S+(k+1:ℕ)):ℝ) = Ncount S (S+k) + (Ncount (S+k) (S+k+1):ℝ) := by
      rw [he]
      exact_mod_cast Ncount_add (by linarith [Nat.cast_nonneg (α:=ℝ) k] : S ≤ S+(k:ℝ)) (by linarith : S+(k:ℝ) ≤ S+k+1)
    rw [hadd,he,Nat.cast_succ]
    have hlo := Real.log_le_log (by positivity : 0 < S+(k:ℝ)+3)
      (by linarith : S+(k:ℝ)+3 ≤ S+k+1+3)
    nlinarith [mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ ((k:ℝ)+1)*C)]

/-- All real endpoints between grid points. The sum uses a physical
frequency in radians, obtained from the dot product with the scale vector. -/
theorem ae_all_real_fourier_blocks (d : ℕ) :
    ∀ᵐ a : (Fin d → ℝ) ∂volume, ∀ᶠ n : ℕ in atTop,
      ∀ t ∈ Icc (0:ℝ) (512*(256:ℝ)^n), ∀ h ∈ frequencyGrid d n,
        ‖ordinateSum t (∑ j, h j*a j)‖ ≤ 2*(128:ℝ)^n := by
  obtain ⟨C,hC,hcount⟩ := count_integer_span
  let L := Real.log 516
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hb : ∀ᶠ n : ℕ in atTop, (16:ℝ)^n*C*((n:ℝ)+1)*L ≤ (128:ℝ)^n := by
    have hlim := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ)<8)
    have hsmall := hlim.eventually_le_const (show (0:ℝ) < 1/(2*C*L) by positivity)
    filter_upwards [hsmall,eventually_ge_atTop 1] with n hn hn1
    simp only [pow_one] at hn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn1
    have h := (div_le_div_iff₀ (by positivity) (by positivity)).mp hn
    have hpow : (128:ℝ)^n = 16^n*8^n := by rw [←mul_pow]; norm_num
    rw [hpow,show (16:ℝ)^n*C*((n:ℝ)+1)*L = 16^n*(C*((n:ℝ)+1)*L) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hn' (show 0 ≤ C*L by positivity)]
  filter_upwards [ae_actual_grid d] with a ha
  filter_upwards [ha,hb] with n hn hbudget t ht h hh
  let m : ℕ := 16^n
  have hm : 0 < (m:ℝ) := by dsimp [m]; positivity
  let i := ⌊t/(m:ℝ)⌋₊
  let S := (i:ℝ)*(m:ℝ)
  have hs0 : 0 ≤ S := by dsimp [S]; positivity
  have hs : S ≤ t := by
    apply (le_div_iff₀ hm).mp
    exact Nat.floor_le (div_nonneg ht.1 hm.le)
  have htS : t ≤ S+m := by
    have h' := (div_lt_iff₀ hm).mp (Nat.lt_floor_add_one (t/(m:ℝ)))
    dsimp [S,i]; linarith only [h']
  have htop : (m:ℝ)^2 = (256:ℝ)^n := by
    dsimp [m]; push_cast; rw [←pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have hindex : i ≤ 512*16^n := by
    apply Nat.floor_le_of_le
    apply (div_le_iff₀ hm).2
    have he : ((512*16^n:ℕ):ℝ)*(m:ℝ) = 512*(256:ℝ)^n := by
      change ((512*m:ℕ):ℝ)*(m:ℝ) = _
      push_cast
      rw [←htop]; ring
    simpa only [he] using ht.2
  have hmem : S ∈ timeGrid n := Finset.mem_image.mpr
    ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hindex),by simp [m,S]⟩
  have hgrid := hn S hmem h hh
  rw [modeEnergy,vector_signal_eq_ordinate] at hgrid
  have hsmall : ‖ordinateSum S (∑ j,h j*a j)‖ ≤ (128:ℝ)^n := by
    nlinarith [norm_nonneg (ordinateSum S (∑ j,h j*a j)),pow_pos (by norm_num : 0<(128:ℝ)) n]
  have hinc := signal_increment_le hs0 hs (∑ j,h j*a j)
  have hcnt : (Ncount S t:ℝ) ≤ (Ncount S (S+m):ℝ) := by exact_mod_cast Ncount_mono le_rfl htS
  have hmle : (m:ℝ) ≤ (256:ℝ)^n := by dsimp [m]; push_cast; gcongr; norm_num
  have hlo : Real.log (S+m+3) ≤ ((n:ℝ)+1)*L := by
    have htt : S+m+3 ≤ 516*(256:ℝ)^n := by linarith [ht.2,one_le_pow₀ (by norm_num : (1:ℝ)≤256) (n:=n)]
    have htlog := Real.log_le_log (by positivity : 0 < S+m+3) htt
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at htlog
    have hmlo : Real.log 256 ≤ L := Real.log_le_log (by norm_num) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left hmlo (Nat.cast_nonneg (α:=ℝ) n)]
  have hdiff := hinc.trans (hcnt.trans ((hcount S m hs0).trans (mul_le_mul_of_nonneg_left hlo (by positivity))))
  have hm' : (m:ℝ) = (16:ℝ)^n := by simp [m]
  rw [hm'] at hdiff
  have tri := norm_sub_le (ordinateSum t (∑ j,h j*a j)-ordinateSum S (∑ j,h j*a j))
    (-ordinateSum S (∑ j,h j*a j))
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at tri
  nlinarith

/-- Fourier testing after binning the height. Both endpoints of every bin
can vary with the window. The estimate is simultaneous in the coefficients. -/
theorem ae_binned_fourier_bound (d : ℕ) :
    ∀ᵐ a : (Fin d → ℝ) ∂volume, ∀ᶠ n : ℕ in atTop,
      ∀ (B : ℕ) (left right : Fin B → ℝ)
        (coeff : Fin B → (Fin d → ℝ) → ℂ),
        (∀ j, left j ∈ Icc (0:ℝ) (512*(256:ℝ)^n)) →
        (∀ j, right j ∈ Icc (0:ℝ) (512*(256:ℝ)^n)) →
        (∀ j, ∀ h ∈ frequencyGrid d n, ‖coeff j h‖ ≤ 1) →
        ‖∑ j, ∑ h ∈ frequencyGrid d n, coeff j h *
          (ordinateSum (right j) (∑ k, h k*a k) -
           ordinateSum (left j) (∑ k, h k*a k))‖ ≤
          B * ((frequencyGrid d n).card * (4*(128:ℝ)^n)) := by
  filter_upwards [ae_all_real_fourier_blocks d] with a ha
  filter_upwards [ha] with n hn B left right coeff hl hr hc
  apply (_root_.norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j : Fin B, ∑ _h ∈ frequencyGrid d n, 4*(128:ℝ)^n := by
      apply Finset.sum_le_sum
      intro j _
      apply (_root_.norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro h hh
      rw [norm_mul]
      apply (mul_le_mul_of_nonneg_right (hc j h hh) (norm_nonneg _)).trans
      rw [one_mul]
      apply (norm_sub_le _ _).trans
      linarith [hn _ (hl j) h hh, hn _ (hr j) h hh]
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end RiemannResearch.Analysis.ActualDyadicJointLaws
