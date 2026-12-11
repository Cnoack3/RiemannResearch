import RiemannResearch.RH.SparseParetoCoreEvaluation
import RiemannResearch.RH.SparseParetoCoreSampling
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Canonical evaluation of the infinite sparse kernel

A fixed Taylor jet on a geometrically shrinking one-sided interval recovers
its constant coefficient. Its Taylor remainder is controlled by the global
strip bound. The local mass budget controls its remaining values. The degree
may depend on the finite vanishing order at the center.
-/
noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators

namespace RiemannResearch.RH.Pareto.SparseMellin.ArithmeticCore
open MellinFrequency

private abbrev Y : Set ℝ := Set.Icc 1 2

private theorem image_integral_le (g : ℝ → ℝ) (hg : Continuous g) (hp : ∀ t, 0 ≤ g t)
    {x a l u : ℝ} (ha : a ≠ 0) (hsub : ∀ y ∈ Y, x+a*y ∈ Set.Icc l u) :
    |a| * (∫ y in Y, g (x+a*y)) ≤ ∫ t in Set.Icc l u, g t := by
  let f (y : ℝ) := x + a*y
  have hder (y : ℝ) (_ : y ∈ Y) : HasDerivWithinAt f a Y y := by
    simpa [f] using (((hasDerivAt_id y).const_mul a).const_add x).hasDerivWithinAt (s := Y)
  have hinj : Set.InjOn f Y := by
    intro y _ z _ he
    exact mul_left_cancel₀ ha (add_left_cancel he)
  have hchange := integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hder hinj g
  simp only [smul_eq_mul, integral_const_mul] at hchange
  rw [← hchange]
  exact setIntegral_mono_set hg.integrableOn_Icc (ae_of_all _ hp)
    (ae_of_all _ fun t ⟨y, hy, hyt⟩ => hyt ▸ hsub y hy)

private theorem sampled_core_mass {k m : ℕ} {c r b x a H : ℝ} (hb : 0 < b) (hH : 0 < H)
    (ha : |a| = H) (hsub : ∀ y ∈ Y, x+a*y ∈ Set.Icc (c-r) (c+r))
    (hfar : ∀ y ∈ Y, H ≤ |x+a*y-c|)
    (henv : ∀ t ∈ Set.Icc (c-r) (c+r), b * |t-c|^m ≤ ‖zetaEnvelope t‖) :
    (b^2 * H^(2*m+1)) * (∫ y in Y, ‖arithmeticCore k (x+a*y)‖^2) ≤
      ∫ t in Set.Icc (c-r) (c+r), ‖feature k t‖^2 := by
  let L := (b * H^m)^2
  have hane : a ≠ 0 := by intro h; rw [h, abs_zero] at ha; linarith
  have hA : Continuous (fun y : ℝ => ‖arithmeticCore k (x+a*y)‖^2) :=
    ((coreMode_continuous k).comp (continuous_const.add (continuous_const.mul continuous_id))).norm.pow 2
  have hf : Continuous (fun t => ‖feature k t‖^2) := (modeFeature_continuous (index k)).norm.pow 2
  have hs (y : ℝ) (hy : y ∈ Y) : L * ‖arithmeticCore k (x+a*y)‖^2 ≤ ‖feature k (x+a*y)‖^2 := by
    have he := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH.le (hfar y hy) m) hb.le).trans
      (henv _ (hsub y hy))
    rw [feature_factorization, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 2) (sq_nonneg _)
  have hI : (∫ y in Y, L * ‖arithmeticCore k (x + a*y)‖^2) ≤
      ∫ y in Y, ‖feature k (x + a*y)‖^2 :=
    setIntegral_mono_on ((hA.const_mul L).integrableOn_Icc (μ := volume))
      ((hf.comp (continuous_const.add (continuous_const.mul continuous_id))).integrableOn_Icc)
      measurableSet_Icc hs
  rw [integral_const_mul] at hI
  have hJ := image_integral_le _ hf (fun _ => sq_nonneg _) hane hsub
  rw [ha] at hJ
  refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left hI hH.le).trans hJ)
  dsimp only [L]
  rw [pow_succ H (2*m), mul_pow b, ← pow_mul H m 2, Nat.mul_comm m 2]
  ring

private theorem sample_jet (k d : ℕ) (x a : ℝ) {H : ℝ} (ha : |a| = H)
    (hH : 0 < H) (hsmall : 2*H ≤ 1/2) :
    ∃ b : Fin (d+1) → ℂ, (∀ j, b j = coreTaylorCoeff k x j.val * (a : ℂ)^j.val) ∧
      b 0 = arithmeticCore k x ∧ ∀ y ∈ Y,
      ‖arithmeticCore k (x+a*y) - ∑ j, b j * (y : ℂ)^j.val‖ ≤
        (2 : ℝ)^(39+6*k) * (2*(2*H)^(d+1)) := by
  let b (j : Fin (d+1)) := coreTaylorCoeff k x j.val * (a : ℂ)^j.val
  refine ⟨b, fun _ => rfl, ?_, fun y hy => ?_⟩
  · simp [b, coreTaylorCoeff, iteratedDeriv_zero, coreEntire_real]
  have hd : |(x+a*y)-x| ≤ 2*H := by
    rw [add_sub_cancel_left, abs_mul, ha, abs_of_nonneg (by linarith [hy.1] : 0 ≤ y)]
    linarith [mul_le_mul_of_nonneg_left hy.2 hH.le]
  have ht := coreTaylor_tail k x (x+a*y) (d+1) hd hsmall
  have hpoly : (∑ j : Fin (d+1), b j * (y : ℂ)^j.val) =
      ∑ j ∈ Finset.range (d+1), coreTaylorCoeff k x j * (((x+a*y : ℝ) : ℂ) - (x : ℂ))^j := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [b]
    push_cast
    rw [add_sub_cancel_left, mul_pow, mul_assoc]
  rw [hpoly]
  exact ht

private theorem jet_to_point (d : ℕ) (j : Fin (d+1)) {F : ℝ → ℂ} (hF : Continuous F)
    (b : Fin (d+1) → ℂ) {e K : ℝ} (he : 0 ≤ e) (hK : 0 ≤ K)
    (hb : ‖b j‖^2 ≤ K * ∫ y in Y, ‖∑ j, b j * (y : ℂ)^j.val‖^2)
    (hrem : ∀ y ∈ Y, ‖F y - ∑ j, b j * (y : ℂ)^j.val‖ ≤ e) :
    ‖b j‖^2 ≤ (2*K) * ((∫ y in Y, ‖F y‖^2) + e^2) := by
  let p (y : ℝ) := ∑ j, b j * (y : ℂ)^j.val
  have hc : Continuous p := continuous_finsetSum _ fun j _ =>
    continuous_const.mul (Complex.continuous_ofReal.pow _)
  have hs (y) (hy : y ∈ Y) : ‖p y‖^2 ≤ 2*‖F y‖^2 + 2*e^2 := by
    have h := norm_sub_norm_le (p y) (F y)
    rw [norm_sub_rev] at h
    have hl : ‖p y‖ ≤ ‖F y‖ + e := by linarith [hrem y hy]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hl 2, sq_nonneg (‖F y‖ - e)]
  have h1 : IntegrableOn (fun y : ℝ => 2 * ‖F y‖^2) Y volume :=
    ((hF.norm.pow 2).const_mul 2).integrableOn_Icc
  have h2 : IntegrableOn (fun _ : ℝ => 2*e^2) Y volume := continuous_const.integrableOn_Icc
  have hI : (∫ y in Y, ‖p y‖^2) ≤ ∫ y in Y, 2 * ‖F y‖^2 + 2 * e^2 :=
    setIntegral_mono_on (hc.norm.pow 2).integrableOn_Icc (h1.add h2) measurableSet_Icc hs
  rw [integral_add h1 h2, integral_const_mul, setIntegral_const, smul_eq_mul] at hI
  have hvol : volume.real Y = 1 := by norm_num [Y, measureReal_def, Real.volume_Icc]
  rw [hvol, one_mul] at hI
  exact hb.trans ((mul_le_mul_of_nonneg_left hI hK).trans_eq (by ring))


private theorem sampling_ratio (n : ℕ) (hn : 0 < n) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ θ^n = 3/4 := by
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  let θ := (3/4 : ℝ) ^ (1/(n : ℝ))
  refine ⟨θ, Real.rpow_pos_of_pos (by norm_num) _, Real.rpow_lt_one (by norm_num)
    (by norm_num) (by positivity), ?_⟩
  dsimp only [θ]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 3/4)]
  rw [one_div_mul_cancel hnr.ne', Real.rpow_one]

private theorem scaled_energy {n k : ℕ} {θ r b S A : ℝ}
    (hr : 0 < r) (hb : 0 < b) (hθ : θ^n = 3/4)
    (h : (b^2 * (r*θ^k)^n) * A ≤ S * (1/2:ℝ)^k) :
    A ≤ (S / (b^2*r^n)) * (2/3:ℝ)^k := by
  have hpow : (θ^k)^n = (3/4:ℝ)^k := by rw [← pow_mul, Nat.mul_comm k n, pow_mul, hθ]
  have hs : (1/2:ℝ)^k = (3/4:ℝ)^k * (2/3:ℝ)^k := by rw [← mul_pow]; norm_num
  rw [mul_pow (r:ℝ), hpow, hs] at h
  have hpos : 0 < (b^2*r^n) * (3/4:ℝ)^k := by positivity
  apply (mul_le_mul_iff_right₀ hpos).mp
  calc
    _ = (b^2 * (r^n * (3/4:ℝ)^k)) * A := by ring
    _ ≤ _ := h
    _ = _ := by field_simp

private theorem scaled_remainder (d k : ℕ) (r θ : ℝ) :
    (2:ℝ)^(39+6*k) * (2*(2*(r*θ^k))^(d+1)) =
      ((2:ℝ)^40 * (2*r)^(d+1)) * (64 * θ^(d+1))^k := by
  rw [pow_add (2:ℝ) 39, pow_mul (2:ℝ) 6, ← mul_assoc (2:ℝ) r, mul_pow (2*r),
    ← pow_mul θ, Nat.mul_comm k (d+1), pow_mul, mul_pow (64:ℝ)]
  norm_num
  ring

/-- Every actual real center, including an envelope zero of any finite
multiplicity, has an interval with a summable squared-mode majorant. -/
theorem local_square_majorant (c : ℝ) : ∃ r : ℝ, 0 < r ∧ ∃ M : ℕ → ℝ, Summable M ∧
    ∀ k t, t ∈ Set.Icc (c-r) (c+r) → ‖arithmeticCore k t‖^2 ≤ M k := by
  obtain ⟨m, hm⟩ := zeta_order_finite c
  obtain ⟨b, δ, hb, hδ, henv⟩ := envelope_local_norm_lower c m hm
  let r := min (δ/4) (1/8)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have h3 : 3*r < δ := by have hh : r ≤ δ/4 := min_le_left _ _; linarith
  have hr2 : 2*r ≤ 1/2 := by have hh : r ≤ 1/8 := min_le_right _ _; linarith
  let n := 2*m+1
  obtain ⟨θ, hθ, hθ1, hθn⟩ := sampling_ratio n (by dsimp [n]; omega)
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1/64) hθ1
  let q := 64 * θ^(d+1)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := by
    have hpow : θ^(d+1) ≤ θ^d := by rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hθ1.le
    dsimp [q]; linarith
  have hq2 : q^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hq1) (show 0 < 1+q by linarith)]
  obtain ⟨K, hK, hsample⟩ := fixedDegree_sample_bound d
  obtain ⟨S, hS, hbudget⟩ := interval_mass_budget c (3*r)
  let W := S / (b^2 * r^n)
  let V := (2:ℝ)^40 * (2*r)^(d+1)
  let M (k : ℕ) := (2*K) * (W*(2/3:ℝ)^k + V^2*(q^2)^k)
  have hs : Summable M := (((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3)
    (by norm_num)).mul_left W).add ((summable_geometric_of_lt_one (sq_nonneg q) hq2).mul_left (V^2))).mul_left (2*K)
  refine ⟨r, hr, M, hs, fun k x hx => ?_⟩
  let H := r * θ^k
  have hH : 0 < H := by dsimp [H]; positivity
  have hHr : H ≤ r := mul_le_of_le_one_right hr.le (pow_le_one₀ hθ.le hθ1.le)
  let a := if c ≤ x then H else -H
  have hab : |a| = H := by dsimp [a]; split_ifs <;> simp [abs_of_pos hH]
  have hgeom (y : ℝ) (hy : y ∈ Y) :
      x+a*y ∈ Set.Icc (c-3*r) (c+3*r) ∧ H ≤ |x+a*y-c| := by
    have hhy := mul_le_mul_of_nonneg_left hy.2 hH.le
    have hly := mul_le_mul_of_nonneg_left hy.1 hH.le
    dsimp [a]
    split_ifs with hcx
    · exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, (le_abs.mpr (Or.inl (by linarith)))⟩
    · exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, (le_abs.mpr (Or.inr (by linarith)))⟩
  have hz (u : ℝ) (hu : u ∈ Set.Icc (c-3*r) (c+3*r)) :
      b*|u-c|^m ≤ ‖zetaEnvelope u‖ := henv u (abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hmI := (sampled_core_mass (k := k) hb hH hab (fun y hy => (hgeom y hy).1)
    (fun y hy => (hgeom y hy).2) hz).trans (hbudget k)
  have hI : (∫ y in Y, ‖arithmeticCore k (x+a*y)‖^2) ≤ W*(2/3:ℝ)^k :=
    scaled_energy hr hb hθn hmI
  obtain ⟨β, _, hβ0, hβ⟩ := sample_jet k d x a hab hH (by linarith)
  have hrem : (2:ℝ)^(39+6*k)*(2*(2*H)^(d+1)) = V*q^k := scaled_remainder d k r θ
  have he : 0 ≤ V*q^k := by dsimp [V]; positivity
  have hp := jet_to_point d 0 ((coreMode_continuous k).comp
      (continuous_const.add (continuous_const.mul continuous_id))) β he hK.le
      (hsample β) (fun y hy => (hβ y hy).trans_eq hrem)
  rw [hβ0, mul_pow, ← pow_mul q, Nat.mul_comm k 2, pow_mul] at hp
  exact hp.trans (mul_le_mul_of_nonneg_left (add_le_add hI le_rfl) (by positivity))

/-- Unconditional compact square summability for the published least selector. -/
theorem compactSquare : CompactSquareTarget := by
  classical
  choose r hr M hs hpoint using local_square_majorant
  have hn (c : ℝ) (k : ℕ) : 0 ≤ M c k :=
    (sq_nonneg _).trans (hpoint c k c ⟨by linarith [hr c], by linarith [hr c]⟩)
  intro R
  let U (c : ℝ) := Set.Ioo (c-r c) (c+r c)
  obtain ⟨s, hcover⟩ := (isCompact_Icc : IsCompact (box R)).elim_finite_subcover U
    (fun _ => isOpen_Ioo) (fun t _ => Set.mem_iUnion.2 ⟨t, by
      change t-r t < t ∧ t < t+r t
      constructor <;> linarith [hr t]⟩)
  refine ⟨fun k => ∑ c ∈ s, M c k, summable_finite_majorant s M hs, fun k t ht => ?_⟩
  obtain ⟨c, hc⟩ := Set.mem_iUnion.mp (hcover ht)
  obtain ⟨hcS, htU⟩ := Set.mem_iUnion.mp hc
  exact (hpoint c k t ⟨htU.1.le, htU.2.le⟩).trans
    (Finset.single_le_sum (f := fun c => M c k) (fun c _ => hn c k) hcS)

/-- The first Taylor coefficient has a local summable square majorant. The
two extra powers in the choice of sampling scale pay for differentiating. -/
theorem local_firstTaylor_square_majorant (c : ℝ) : ∃ r : ℝ, 0 < r ∧ ∃ M : ℕ → ℝ, Summable M ∧
    ∀ k t, t ∈ Set.Icc (c-r) (c+r) → ‖coreTaylorCoeff k t 1‖^2 ≤ M k := by
  obtain ⟨m, hm⟩ := zeta_order_finite c
  obtain ⟨b, δ, hb, hδ, henv⟩ := envelope_local_norm_lower c m hm
  let r := min (δ/4) (1/8)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have h3 : 3*r < δ := by have hh : r ≤ δ/4 := min_le_left _ _; linarith
  have hr2 : 2*r ≤ 1/2 := by have hh : r ≤ 1/8 := min_le_right _ _; linarith
  let n := 2*m+1
  obtain ⟨θ, hθ, hθ1, hθn⟩ := sampling_ratio (n+2) (by omega)
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1/64) hθ1
  let q := 64 * θ^(d+1)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := by
    have hpow : θ^(d+1) ≤ θ^d := by rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hθ1.le
    dsimp [q]; linarith
  have hq2 : q^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hq1) (show 0 < 1+q by linarith)]
  obtain ⟨K, hK, hsample⟩ := fixedDegree_all_coefficients (d+1)
  obtain ⟨S, hS, hbudget⟩ := interval_mass_budget c (3*r)
  let W := S / (b^2 * r^(n+2))
  let V := ((2:ℝ)^40 * (2*r)^(d+2))/r
  let M (k : ℕ) := (2*K) * (W*(2/3:ℝ)^k + V^2*(q^2)^k)
  have hs : Summable M := (((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3)
    (by norm_num)).mul_left W).add ((summable_geometric_of_lt_one (sq_nonneg q) hq2).mul_left (V^2))).mul_left (2*K)
  refine ⟨r, hr, M, hs, fun k x hx => ?_⟩
  let H := r * θ^k
  have hH : 0 < H := by dsimp [H]; positivity
  have hHr : H ≤ r := mul_le_of_le_one_right hr.le (pow_le_one₀ hθ.le hθ1.le)
  let a := if c ≤ x then H else -H
  have hab : |a| = H := by dsimp [a]; split_ifs <;> simp [abs_of_pos hH]
  have hgeom (y : ℝ) (hy : y ∈ Y) :
      x+a*y ∈ Set.Icc (c-3*r) (c+3*r) ∧ H ≤ |x+a*y-c| := by
    have hhy := mul_le_mul_of_nonneg_left hy.2 hH.le
    have hly := mul_le_mul_of_nonneg_left hy.1 hH.le
    dsimp [a]
    split_ifs with hcx
    · exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, (le_abs.mpr (Or.inl (by linarith)))⟩
    · exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, (le_abs.mpr (Or.inr (by linarith)))⟩
  have hz (u : ℝ) (hu : u ∈ Set.Icc (c-3*r) (c+3*r)) :
      b*|u-c|^m ≤ ‖zetaEnvelope u‖ := henv u (abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hmI := (sampled_core_mass (k := k) hb hH hab (fun y hy => (hgeom y hy).1)
    (fun y hy => (hgeom y hy).2) hz).trans (hbudget k)
  let J := ∫ y in Y, ‖arithmeticCore k (x+a*y)‖^2
  have hJn : (b^2 * (r*θ^k)^(n+2)) * (J/H^2) ≤ S*(1/2:ℝ)^k := by
    change (b^2 * H^(n+2)) * (J/H^2) ≤ _
    calc
      _ = (b^2 * H^n) * J := by rw [pow_add]; field_simp [hH.ne']
      _ ≤ _ := hmI
  have hI : J ≤ (W*(2/3:ℝ)^k)*H^2 :=
    (div_le_iff₀ (by positivity)).mp (scaled_energy hr hb hθn hJn)
  obtain ⟨β, hcoeff, _, hβ⟩ := sample_jet k (d+1) x a hab hH (by linarith)
  let j : Fin (d+1+1) := ⟨1,by omega⟩
  have hβj : ‖β j‖^2 = H^2 * ‖coreTaylorCoeff k x 1‖^2 := by
    rw [hcoeff]
    change ‖coreTaylorCoeff k x 1 * (a : ℂ)^1‖^2 = _
    rw [pow_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, hab, mul_pow]
    ring
  have hrem : (2:ℝ)^(39+6*k)*(2*(2*H)^((d+1)+1)) = H*(V*q^k) := by
    rw [scaled_remainder (d+1) k r θ]
    have hp : (64*θ^((d+1)+1))^k = q^k * θ^k := by
      rw [pow_succ θ (d+1), ← mul_assoc, mul_pow]
    rw [hp]
    dsimp only [H,V]
    field_simp [hr.ne']
    <;> ring
  have he : 0 ≤ H*(V*q^k) := by dsimp [V]; positivity
  have hp := jet_to_point (d+1) j ((coreMode_continuous k).comp
    (continuous_const.add (continuous_const.mul continuous_id))) β he hK.le
    (hsample β j) (fun y hy => (hβ y hy).trans_eq hrem)
  rw [hβj] at hp
  change H^2 * ‖coreTaylorCoeff k x 1‖^2 ≤ (2*K)*(J+(H*(V*q^k))^2) at hp
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hH)).mp
  calc
    H^2 * ‖coreTaylorCoeff k x 1‖^2 ≤ _ := hp
    _ ≤ (2*K)*((W*(2/3:ℝ)^k)*H^2 + (H*(V*q^k))^2) :=
      mul_le_mul_of_nonneg_left (add_le_add hI le_rfl) (by positivity)
    _ = H^2 * M k := by
      dsimp only [M]
      rw [← pow_mul q 2 k, Nat.mul_comm 2 k, pow_mul]
      ring

/-- Uniform square summability of the first Taylor coefficient on each box. -/
theorem compact_firstTaylor (R : ℕ) : ∃ M : ℕ → ℝ, Summable M ∧
    ∀ k t, t ∈ box R → ‖coreTaylorCoeff k t 1‖^2 ≤ M k := by
  classical
  choose r hr M hs hpoint using local_firstTaylor_square_majorant
  have hn (c : ℝ) (k : ℕ) : 0 ≤ M c k :=
    (sq_nonneg _).trans (hpoint c k c ⟨by linarith [hr c], by linarith [hr c]⟩)
  let U (c : ℝ) := Set.Ioo (c-r c) (c+r c)
  obtain ⟨s, hcover⟩ := (isCompact_Icc : IsCompact (box R)).elim_finite_subcover U
    (fun _ => isOpen_Ioo) (fun t _ => Set.mem_iUnion.2 ⟨t, by
      change t-r t < t ∧ t < t+r t
      constructor <;> linarith [hr t]⟩)
  refine ⟨fun k => ∑ c ∈ s, M c k, summable_finite_majorant s M hs, fun k t ht => ?_⟩
  obtain ⟨c, hc⟩ := Set.mem_iUnion.mp (hcover ht)
  obtain ⟨hcS, htU⟩ := Set.mem_iUnion.mp hc
  exact (hpoint c k t ⟨htU.1.le, htU.2.le⟩).trans
    (Finset.single_le_sum (f := fun c => M c k) (fun c _ => hn c k) hcS)

theorem coreGood_all (t : ℝ) : CoreGood t := coreGood_everywhere_of_compact compactSquare t

theorem coreKernel_continuous_uniform : UniformKernelTarget := uniformKernel_of_compact compactSquare

theorem canonical_ordinate (γ u : ℝ) :
    HasSum (fun k => arithmeticCore k γ * star (arithmeticCore k u)) (coreKernel γ u) :=
  core_kernel_hasSum (coreGood_all γ) (coreGood_all u)

theorem global_kernel_factor (t u : ℝ) :
    sparseKernel t u = zetaEnvelope t * coreKernel t u * star (zetaEnvelope u) :=
  kernel_factor_on_coreGood (coreGood_all t) (coreGood_all u)

theorem core_diagonal_strict (t : ℝ) : 0 < (coreKernel t t).re := by
  have hscalar : ((2 / Real.sqrt (Real.log 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_ne_zero (by norm_num)
      (Real.sqrt_pos.mpr (Real.log_pos (by norm_num))).ne')
  have h0 : arithmeticCore 0 t ≠ 0 := by
    rw [first_core]; exact mul_ne_zero hscalar (residueSymbol_zero_ne_zero t)
  have hn : coreRow t ≠ 0 := by
    intro he
    have hx := coreRow_coord (coreGood_all t) 0
    rw [he] at hx
    exact h0 hx.symm
  change 0 < (inner ℂ (coreRow t) (coreRow t)).re
  calc
    0 < ‖coreRow t‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hn)
    _ = _ := norm_sq_eq_re_inner (𝕜 := ℂ) (coreRow t)

end RiemannResearch.RH.Pareto.SparseMellin.ArithmeticCore
