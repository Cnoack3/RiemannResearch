import RiemannResearch.Analysis.CenteredCharacterEnvelope
import RiemannResearch.LinearAlgebra.WindowCompressionComparison
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Fourier.LpSpace

/-!
# Finite-window comparison for the actual Dirichlet Mellin multiplier

All energies are integrals in Fourier frequency ξ. The corresponding angular
height is t = -2πξ. The comparison holds for every window and common coefficient
subspace. Independence of the selected rows is an explicit hypothesis.
Source: user-provided finite-window argument, 5 December 2026.
-/
noncomputable section
open MeasureTheory Set Filter Matrix RHLinalg
open scoped FourierTransform BigOperators ComplexOrder Topology
namespace RiemannResearch.ImprimitiveEuler
open WeightedMellin WindowComparison

def critical (ξ : ℝ) : ℂ := 1/2 + ((-2*Real.pi*ξ:ℝ):ℂ)*Complex.I

@[simp] theorem critical_re (ξ : ℝ) : (critical ξ).re = 1/2 := by simp [critical]

theorem critical_multiplier_bounds {M N : ℕ} (χ : DirichletCharacter ℂ M) (ξ : ℝ) :
    let S := (exceptionalPrimes M N).toList
    lower S ≤ ‖multiplier χ (exceptionalPrimes M N) (critical ξ)‖ ∧
      ‖multiplier χ (exceptionalPrimes M N) (critical ξ)‖ ≤ upper S := by
  have aux (l : List ℕ) (hl : ∀ p ∈ l, p.Prime) :
      lower l ≤ ‖(l.map fun p => 1 - coeff χ p*(p:ℂ)^(-critical ξ)).prod‖ ∧
      ‖(l.map fun p => 1 - coeff χ p*(p:ℂ)^(-critical ξ)).prod‖ ≤ upper l := by
    induction l with
    | nil => simp [lower, upper]
    | cons p l ih =>
      have hp := hl p (by simp)
      have ht : ∀ r ∈ l, r.Prime := fun r hr => hl r (by simp [hr])
      have hb : ‖coeff χ p * (p:ℂ)^(-critical ξ)‖ ≤ weight p := by
        rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re,
          critical_re, weight_eq_rpow (Nat.cast_pos.mpr hp.pos)]
        simpa only [coeff, one_mul] using mul_le_mul_of_nonneg_right (χ.norm_le_one (p:ZMod M))
          (show 0 ≤ (p:ℝ)^(-(1/2):ℝ) by positivity)
      have hlo : 1-weight p ≤ ‖1 - coeff χ p*(p:ℂ)^(-critical ξ)‖ :=
        (by have hh := norm_sub_norm_le (1:ℂ) (coeff χ p*(p:ℂ)^(-critical ξ))
            rw [norm_one] at hh; linarith)
      have hhi : ‖1 - coeff χ p*(p:ℂ)^(-critical ξ)‖ ≤ 1+weight p := by
        have hh := norm_sub_le (1:ℂ) (coeff χ p*(p:ℂ)^(-critical ξ))
        rw [norm_one] at hh; linarith
      obtain ⟨hlow,hup⟩ := ih ht
      simp only [lower, upper, List.map_cons, List.prod_cons, norm_mul] at *
      exact ⟨mul_le_mul hlo hlow (lower_pos l ht).le (norm_nonneg _),
        mul_le_mul hhi hup (norm_nonneg _) ((hhi.trans' (norm_nonneg _)))⟩
  simpa only [Finset.prod_map_toList, coeff, multiplier] using
    aux (exceptionalPrimes M N).toList (fun _ hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1)

def angularBase {M : ℕ} (χ : DirichletCharacter ℂ M) (ξ : ℝ) := mellin (centered χ) (-critical ξ)

theorem angularBase_memLp {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) :
    MemLp (angularBase χ) 2 volume := by
  have h2 := centered_memLp χ
  have h1 := profile_integrable_of_mellin _ (centered_mellin_convergent χ
    (s := (1/2:ℂ)) (by norm_num) (by norm_num))
  have he := fourier_L2_agrees _ h1 h2
  refine (Lp.memLp (𝓕 (h2.toLp _) : H)).ae_eq ?_
  filter_upwards [he] with ξ hξ
  rw [hξ, angularBase, critical, mellin_critical]
  field_simp [Real.pi_ne_zero]

def pairedAngular {M : ℕ} (χ : DirichletCharacter ℂ M) (r t : ℝ) (c d : ℂ) (ξ : ℝ) :=
  (c*(r:ℂ)^(-critical ξ) - d*(t:ℂ)^(-critical ξ))*angularBase χ ξ

theorem pairedAngular_memLp {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (c d : ℂ) :
    MemLp (pairedAngular χ r t c d) 2 volume := by
  let sym := fun ξ : ℝ => c*(r:ℂ)^(-critical ξ) - d*(t:ℂ)^(-critical ξ)
  have hn (x : ℝ) (hx : 0 < x) (ξ : ℝ) : ‖(x:ℂ)^(-critical ξ)‖ = weight x := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.neg_re, critical_re, weight_eq_rpow hx]
  have hr0 : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hme : Continuous sym := by
    dsimp [sym, critical]
    simp only [Complex.cpow_def_of_ne_zero hr0, Complex.cpow_def_of_ne_zero ht0]; fun_prop
  have hb := angularBase_memLp χ
  apply MemLp.of_le_mul hb (hme.aestronglyMeasurable.mul hb.aestronglyMeasurable)
    (c := ‖c‖*weight r+‖d‖*weight t)
  filter_upwards with ξ
  change ‖sym ξ * angularBase χ ξ‖ ≤ _
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa only [norm_mul, hn r hr ξ, hn t ht ξ] using
    norm_sub_le (c*(r:ℂ)^(-critical ξ)) (d*(t:ℂ)^(-critical ξ))

theorem pairedAngular_changeLevel {M N : ℕ} [NeZero M] [NeZero N] (h : M ∣ N)
    (χ : DirichletCharacter ℂ M) (r t : ℝ) (c d : ℂ) (ξ : ℝ) :
    pairedAngular (χ.changeLevel h) r t c d ξ =
      multiplier χ (exceptionalPrimes M N) (critical ξ)*pairedAngular χ r t c d ξ := by
  have hh := centered_mellin_changeLevel h χ (s := critical ξ)
    (by rw [critical_re]; norm_num) (Or.inr (by rw [critical_re]; norm_num))
  unfold pairedAngular angularBase
  rw [hh.2]
  ring

def physicalPair {M : ℕ} (χ : DirichletCharacter ℂ M) (r t : ℝ) (c d : ℂ) (x : ℝ) :=
  c*centered χ (x/r) - d*centered χ (x/t)

theorem pairedAngular_hasMellin {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (c d : ℂ) (ξ : ℝ) :
    HasMellin (physicalPair χ r t c d) (-critical ξ) (pairedAngular χ r t c d ξ) := by
  have hb := centered_mellin_convergent χ (s := critical ξ)
    (by rw [critical_re]; norm_num) (by rw [critical_re]; norm_num)
  have hscale (b : ℝ) (hp : 0 < b) :
      MellinConvergent (fun x => centered χ (x/b)) (-critical ξ) := by
    simpa only [div_eq_mul_inv, mul_comm _ b⁻¹] using
      (MellinConvergent.comp_mul_left (inv_pos.mpr hp)).mpr hb
  have hc := hasMellin_const_smul (hscale r hr) c
  have hd := hasMellin_const_smul (hscale t ht) d
  have he := hasMellin_sub hc.1 hd.1
  refine ⟨he.1,he.2.trans ?_⟩
  rw [hc.2, hd.2, dilation_mellin _ hr, dilation_mellin _ ht]
  simp only [pairedAngular, angularBase, smul_eq_mul]; ring

private theorem scaled_rep {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (r : ℝ)
    (hr : 0 < r) (c : ℂ) :
    ((c • dilation r (centeredVector χ) : H) : ℝ → ℂ) =ᵐ[volume]
      profile (fun x => c*centered χ (x/r)) := by
  have hh := (centered_memLp χ).coeFn_toLp
  have hs := (measurePreserving_add_right volume (Real.log r)).quasiMeasurePreserving.ae_eq_comp hh
  filter_upwards [Lp.coeFn_smul c (dilation r (centeredVector χ)),
    dilation_apply_ae r (centeredVector χ), hs] with u hu hd he
  change centeredVector χ (u+Real.log r) = profile (centered χ) (u+Real.log r) at he
  rw [hu]; simp only [Pi.smul_apply, smul_eq_mul]; rw [hd, he]
  have h := profile_dilation (centered χ) hr u
  change profile (fun x => centered χ (x/r)) u =
    (weight r:ℂ)*profile (centered χ) (u+Real.log r) at h
  rw [← h]
  simp only [profile, Complex.real_smul]; ring

theorem pairedFourier {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    (r t : {x : ℝ // 0 < x}) (c d : ℂ) :
    𝓕 (pairedRow χ r t c d) = (pairedAngular_memLp χ r.2 t.2 c d).toLp _ := by
  let f := physicalPair χ r t c d
  let g := pairedRow χ r t c d
  have hg : (g : ℝ → ℂ) =ᵐ[volume] profile f := by
    filter_upwards [Lp.coeFn_sub (c • dilation r (centeredVector χ))
      (d • dilation t (centeredVector χ)),
      scaled_rep χ r r.2 c, scaled_rep χ t t.2 d] with u hs hr ht
    change (c • dilation r (centeredVector χ) - d • dilation t (centeredVector χ) : H) u = _
    rw [hs, Pi.sub_apply, hr, ht]
    simp only [f, physicalPair, profile, Complex.real_smul]; ring
  have hf : MemLp (profile f) 2 volume := (Lp.memLp g).ae_eq hg
  have hfg : hf.toLp _ = g := Lp.ext (hf.coeFn_toLp.trans hg.symm)
  have h1 := (pairedAngular_hasMellin χ r.2 t.2 c d 0).1
  have h1' : MellinConvergent f (-(1/2:ℂ)) := by simpa [f,critical] using h1
  have H := fourier_L2_agrees _ (profile_integrable_of_mellin f h1') hf
  rw [hfg] at H
  have hclassical : (𝓕 (profile f) : ℝ → ℂ) =ᵐ[volume] pairedAngular χ r t c d := by
    filter_upwards with ξ
    have he := mellin_critical f (-2*Real.pi*ξ)
    have hn : -(-2*Real.pi*ξ)/(2*Real.pi) = ξ := by field_simp [Real.pi_ne_zero]
    rw [hn] at he
    exact he.symm.trans (pairedAngular_hasMellin χ r.2 t.2 c d ξ).2
  exact Lp.ext (H.trans (hclassical.trans (pairedAngular_memLp χ r.2 t.2 c d).coeFn_toLp.symm))

theorem pairedAngular_independent_iff {n M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    (r t : Fin n → {x : ℝ // 0 < x}) (c d : Fin n → ℂ) :
    LinearIndependent ℂ (fun i => (pairedAngular_memLp χ (r i).2 (t i).2 (c i) (d i)).toLp _) ↔
    LinearIndependent ℂ (fun i => pairedRow χ (r i) (t i) (c i) (d i)) := by
  simp_rw [← pairedFourier χ]
  let F := (Lp.fourierTransformₗᵢ ℝ ℂ).toLinearEquiv
  exact F.toLinearMap.linearIndependent_iff (LinearMap.ker_eq_bot.mpr F.injective)

section Gram
variable {n : ℕ}
def gramOn (v : Fin n → ℝ → ℂ) (W : Set ℝ) :=
  ProbabilityTheory.ContinuousProjectionDPP.windowCompression volume v W

def fullGram (v : Fin n → ℝ → ℂ) := gramOn v univ

private theorem gram_eq (v : Fin n → ℝ → ℂ) (W : Set ℝ) (hv : ∀ i, MemLp (v i) 2 volume) :
    gramOn v W = Matrix.gram ℂ (fun i => ((hv i).mono_measure
      (Measure.restrict_le_self : volume.restrict W ≤ volume)).toLp (v i)) := by
  ext i j
  rw [Matrix.gram_apply, L2.inner_def]
  change (∫ x in W, star (v i x)*v j x) = _
  apply integral_congr_ae
  filter_upwards [((hv i).mono_measure
    (Measure.restrict_le_self : volume.restrict W ≤ volume)).coeFn_toLp,
    ((hv j).mono_measure (Measure.restrict_le_self : volume.restrict W ≤ volume)).coeFn_toLp]
    with x hi hj
  rw [hi,hj]; simp [RCLike.inner_apply, mul_comm, RCLike.star_def]

private theorem fullGram_eq (v : Fin n → ℝ → ℂ) (hv : ∀ i, MemLp (v i) 2 volume) :
    fullGram v = Matrix.gram ℂ (fun i => (hv i).toLp (v i)) := by
  ext i j
  rw [Matrix.gram_apply, L2.inner_def]
  change (∫ x in (univ : Set ℝ), star (v i x) * v j x) = _
  rw [setIntegral_univ]
  apply integral_congr_ae
  filter_upwards [(hv i).coeFn_toLp, (hv j).coeFn_toLp] with x hi hj
  rw [hi, hj]
  simp [RCLike.inner_apply, mul_comm, RCLike.star_def]

theorem gramForm_integral (v : Fin n → ℝ → ℂ) (hv : ∀ i, MemLp (v i) 2 volume)
    (W : Set ℝ) (z : Fin n → ℂ) :
    hermForm (gramOn v W) z = ∫ x in W, ‖∑ i, z i*v i x‖^2 := by
  let V (i : Fin n) : Lp ℂ 2 (volume.restrict W) :=
    ((hv i).mono_measure Measure.restrict_le_self).toLp (v i)
  let y := ∑ i, z i • V i
  rw [hermForm, gram_eq v W hv, Matrix.star_dotProduct_gram_mulVec]
  change RCLike.re (inner ℂ y y) = _
  have e : RCLike.re (inner ℂ y y) = ∫ x in W, RCLike.re (inner ℂ (y x) (y x)) := by
    calc
      _ = RCLike.re (∫ x in W, inner ℂ (y x) (y x)) := congrArg RCLike.re (L2.inner_def y y)
      _ = _ := (integral_re (L2.integrable_inner y y)).symm
  rw [e]
  have he (i) : ((z i • V i : Lp ℂ 2 (volume.restrict W)) : ℝ → ℂ) =ᵐ[volume.restrict W]
      (fun x => z i*v i x) := (Lp.coeFn_smul _ _).trans
    (((hv i).mono_measure Measure.restrict_le_self).coeFn_toLp.mono fun x hx =>
      congrArg (fun a : ℂ => z i*a) hx)
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => z i • V i),
    (ae_all_iff.mpr he)] with x hx hxx
  rw [← norm_sq_eq_re_inner (𝕜 := ℂ)]
  change (∑ i, z i • V i : Lp ℂ 2 (volume.restrict W)) x = _ at hx
  rw [show y x = ∑ i, z i*v i x from hx.trans (Finset.sum_congr rfl fun i _ => hxx i)]

private theorem linearCombination_L2 (v : Fin n → ℝ → ℂ) (hv : ∀ i, MemLp (v i) 2 volume)
    (z : Fin n → ℂ) : MemLp (fun x => ∑ i, z i*v i x) 2 volume := by
  simpa only [Pi.smul_apply, smul_eq_mul] using
    (memLp_finsetSum Finset.univ (fun i _ => (hv i).const_smul (z i)))

theorem gram_multiplier_bounds (v v' : Fin n → ℝ → ℂ) (hv : ∀ i, MemLp (v i) 2 volume)
    (hv' : ∀ i, MemLp (v' i) 2 volume) (F : ℝ → ℂ) (e : ∀ i x, v' i x = F x * v i x)
    {a b : ℝ} (ha : 0 ≤ a) (hF : ∀ x, a ≤ ‖F x‖ ∧ ‖F x‖ ≤ b) (W : Set ℝ) (z : Fin n → ℂ) :
    a^2 * hermForm (gramOn v W) z ≤ hermForm (gramOn v' W) z ∧
    hermForm (gramOn v' W) z ≤ b^2 * hermForm (gramOn v W) z := by
  have hInt (u : Fin n → ℝ → ℂ) (hu : ∀ i, MemLp (u i) 2 volume) :
      IntegrableOn (fun x => ‖∑ i, z i*u i x‖^2) W :=
    ((memLp_two_iff_integrable_sq_norm (linearCombination_L2 u hu z).aestronglyMeasurable).mp
      (linearCombination_L2 u hu z)).integrableOn
  have he (x : ℝ) :
      ‖∑ i, z i*v' i x‖^2 = ‖F x‖^2 * ‖∑ i, z i*v i x‖^2 := by
    have h : ∑ i, z i*v' i x = F x*(∑ i, z i*v i x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [e]; ring
    rw [h, norm_mul, mul_pow]
  rw [gramForm_integral v hv, gramForm_integral v' hv', ← integral_const_mul, ← integral_const_mul]
  constructor
  · apply integral_mono ((hInt v hv).const_mul _) (hInt v' hv')
    intro x
    change a^2 * ‖∑ i, z i*v i x‖^2 ≤ ‖∑ i, z i*v' i x‖^2
    rw [he x]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha (hF x).1 _) (sq_nonneg _)
  · apply integral_mono (hInt v' hv') ((hInt v hv).const_mul _)
    intro x
    change ‖∑ i, z i*v' i x‖^2 ≤ b^2 * ‖∑ i, z i*v i x‖^2
    rw [he x]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hF x).2 _) (sq_nonneg _)

/-- Ordered eigenvalues for both compressions, with multiplicity, including zeros. -/
theorem window_spectral_bounds (v v' : Fin n → ℝ → ℂ) (hv : ∀ i, MemLp (v i) 2 volume)
    (hv' : ∀ i, MemLp (v' i) 2 volume) (F : ℝ → ℂ) (e : ∀ i x, v' i x = F x * v i x)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hF : ∀ x, a ≤ ‖F x‖ ∧ ‖F x‖ ≤ b)
    (hi : LinearIndependent ℂ (fun i => (hv i).toLp (v i))) (W : Set ℝ) :
    ∃ (g : (fullGram v).PosDef) (g' : (fullGram v').PosDef)
      (u : (compression g (gramOn v W)).PosSemidef)
      (u' : (compression g' (gramOn v' W)).PosSemidef),
      ∀ j, (a/b)^2*u.isHermitian.eigenvalues₀ j ≤ u'.isHermitian.eigenvalues₀ j ∧
        u'.isHermitian.eigenvalues₀ j ≤ (b/a)^2*u.isHermitian.eigenvalues₀ j := by
  have hg : (fullGram v).PosDef := by
    rw [fullGram_eq v hv]
    exact Matrix.posDef_gram_of_linearIndependent hi
  have ps (v : Fin n → ℝ → ℂ) (hv : ∀ i, MemLp (v i) 2 volume) (S : Set ℝ) :
      (gramOn v S).PosSemidef :=
    ProbabilityTheory.ContinuousProjectionDPP.windowCompression_posSemidef volume v hv S
  have bounds := gram_multiplier_bounds v v' hv hv' F e ha.le hF
  have hg' : (fullGram v').PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (ps v' hv' univ).isHermitian fun x hx => ?_
    apply RCLike.pos_iff.mpr
    exact ⟨(mul_pos (sq_pos_of_pos ha) (hg.re_dotProduct_pos hx)).trans_le (bounds univ x).1,
      (RCLike.nonneg_iff.mp ((ps v' hv' univ).dotProduct_mulVec_nonneg x)).2⟩
  have hu := compression_pos hg (ps v hv W)
  have hu' := compression_pos hg' (ps v' hv' W)
  refine ⟨hg,hg',hu,hu',fun j => ⟨?_,?_⟩⟩
  · have h := compression_eigen_upper hg' hg (ps v' hv' W) (ps v hv W)
        (a := (b^2)⁻¹) (b := (a^2)⁻¹) (by positivity) (by positivity)
        (fun x => by
          simp only [fullGram]
          rw [inv_mul_eq_div, div_le_iff₀ (sq_pos_of_pos hb)]
          exact (bounds univ x).2.trans_eq (mul_comm _ _))
        (fun x => by
          rw [inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos ha)]
          exact (mul_comm _ _).le.trans (bounds W x).1) j
    have hk : (a^2)⁻¹ / (b^2)⁻¹ = ((a / b)^2)⁻¹ := by field_simp
    rw [hk, inv_mul_eq_div, le_div_iff₀ (by positivity : 0 < (a/b)^2)] at h
    simpa only [mul_comm] using h
  · simpa only [div_pow] using compression_eigen_upper hg hg' (ps v hv W) (ps v' hv' W)
      (sq_pos_of_pos ha) (sq_pos_of_pos hb) (fun x => (bounds univ x).1) (fun x => (bounds W x).2) j

theorem paired_window_spectrum {M N : ℕ} [NeZero M] [NeZero N] (h : M ∣ N)
    (χ : DirichletCharacter ℂ M) (r t : Fin n → {x : ℝ // 0 < x}) (c d : Fin n → ℂ)
    (W : Set ℝ) :
    let v := fun i => pairedAngular χ (r i) (t i) (c i) (d i)
    let v' := fun i => pairedAngular (χ.changeLevel h) (r i) (t i) (c i) (d i)
    let S := (exceptionalPrimes M N).toList
    LinearIndependent ℂ (fun i => pairedRow χ (r i) (t i) (c i) (d i)) →
    ∃ (g : (fullGram v).PosDef) (g' : (fullGram v').PosDef)
      (u : (compression g (gramOn v W)).PosSemidef)
      (u' : (compression g' (gramOn v' W)).PosSemidef),
      ∀ j, (lower S/upper S)^2*u.isHermitian.eigenvalues₀ j ≤ u'.isHermitian.eigenvalues₀ j ∧
        u'.isHermitian.eigenvalues₀ j ≤ (upper S/lower S)^2*u.isHermitian.eigenvalues₀ j := by
  intro v v' S hi
  exact window_spectral_bounds v v' (fun i => pairedAngular_memLp χ (r i).2 (t i).2 (c i) (d i))
    (fun i => pairedAngular_memLp _ (r i).2 (t i).2 (c i) (d i))
    (fun x => multiplier χ (exceptionalPrimes M N) (critical x))
    (fun i x => pairedAngular_changeLevel h χ _ _ _ _ x)
    (lower_pos S (fun _ hp => Nat.prime_of_mem_primeFactors
      (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1)) (upper_pos S)
    (fun x => critical_multiplier_bounds χ x) ((pairedAngular_independent_iff χ r t c d).mpr hi) W

/-- Taking any common coefficient subspace commutes with the multiplier. -/
theorem combine_multiply {k : ℕ} (v v' : Fin n → ℝ → ℂ) (F : ℝ → ℂ)
    (h : ∀ i x, v' i x = F x * v i x) (B : Fin k → Fin n → ℂ) (j x) :
    (∑ i, B j i * v' i x) = F x * (∑ i, B j i * v i x) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [h]; ring

/-- Common evaluation hyperplane, also for a divided evaluation at a shared zero. -/
theorem evaluation_kernel {k : ℕ} (u u' : Fin k → ℂ) {F : ℂ} (hF : F ≠ 0)
    (h : ∀ i, u' i = F * u i) (z : Fin k → ℂ) :
    (∑ i, z i*u' i) = 0 ↔ (∑ i, z i*u i) = 0 := by
  have e : (∑ i, z i*u' i) = F*(∑ i, z i*u i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [h]; ring
  rw [e, mul_eq_zero]; simp [hF]

/-- A common removed factor in the punctured limit retains the same center multiplier. -/
theorem divided_evaluation {v v' F D : ℝ → ℂ} {x : ℝ} {u : ℂ}
    (he : ∀ y, v' y = F y*v y) (hF : ContinuousAt F x)
    (h : Tendsto (fun y => v y / D y) (𝓝[≠] x) (𝓝 u)) :
    Tendsto (fun y => v' y / D y) (𝓝[≠] x) (𝓝 (F x*u)) := by
  exact ((hF.tendsto.mono_left nhdsWithin_le_nhds).mul h).congr' (Eventually.of_forall
    (fun y => by
      change F y * (v y / D y) = v' y / D y
      rw [he y, mul_div_assoc]))

theorem critical_multiplier_continuous {M N : ℕ} (χ : DirichletCharacter ℂ M) :
    Continuous (fun ξ => multiplier χ (exceptionalPrimes M N) (critical ξ)) := by
  unfold multiplier
  apply continuous_finsetProd
  intro p hp
  have h0 : (p:ℂ) ≠ 0 := by
    exact_mod_cast (Nat.pos_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne'
  simp only [Complex.cpow_def_of_ne_zero h0, critical]
  fun_prop

/-- At an ordinary evaluation the primitive and induced rows impose the same
linear condition on coefficient vectors, even if the evaluation is zero. -/
theorem paired_evaluation_kernel {M N : ℕ} [NeZero M] [NeZero N] (h : M ∣ N)
    (χ : DirichletCharacter ℂ M) (r t : Fin n → ℝ) (c d z : Fin n → ℂ) (x : ℝ) :
    (∑ i, z i * pairedAngular (χ.changeLevel h) (r i) (t i) (c i) (d i) x) = 0 ↔
      (∑ i, z i * pairedAngular χ (r i) (t i) (c i) (d i) x) = 0 :=
  evaluation_kernel _ _ (multiplier_ne_zero χ (s := critical x) (by rw [critical_re]; norm_num))
    (fun i => pairedAngular_changeLevel h χ _ _ _ _ x) z

/-- Dividing by the same function at a shared zero preserves any existing
primitive limit and multiplies it by the nonvanishing Euler factor at the center. -/
theorem paired_divided_evaluation {M N : ℕ} [NeZero M] [NeZero N] (h : M ∣ N)
    (χ : DirichletCharacter ℂ M) (r t : ℝ) (c d : ℂ) {x : ℝ} {D : ℝ → ℂ} {u : ℂ}
    (hu : Tendsto (fun y => pairedAngular χ r t c d y / D y) (𝓝[≠] x) (𝓝 u)) :
    Tendsto (fun y => pairedAngular (χ.changeLevel h) r t c d y / D y) (𝓝[≠] x)
      (𝓝 (multiplier χ (exceptionalPrimes M N) (critical x)*u)) :=
  divided_evaluation (pairedAngular_changeLevel h χ r t c d)
    (critical_multiplier_continuous (N := N) χ).continuousAt hu

end Gram
end RiemannResearch.ImprimitiveEuler
