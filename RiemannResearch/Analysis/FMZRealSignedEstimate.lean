import RiemannResearch.Analysis.FMZRealFrequencyEnvelope

/-!
# Unconditional signed estimate for a real torus direction

The estimate retains the clipped signed coefficients and the mass of the
punctured small-frequency set. The remaining error decays uniformly over
the critical Sobolev unit ball.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FMZQuantitativeEndpoint
open GeneralFrequencyFMZ ActualZeroOrdinate FMZCriticalSobolev

/-- The constants depend on the direction. The same cutoff works for all
critical tests and all zero occurrences up to height T. -/
theorem eventually_real_signed_estimate {d : ℕ} (α : Fin d → ℝ) (i : Fin d) (hi : α i ≠ 0) :
    ∃ b A D : ℝ, 0 ≤ b ∧ 0 ≤ A ∧ 0 < D ∧ ∀ᶠ T : ℝ in atTop, ∀ a : Mode d → ℂ,
      Summable (energy a) → ‖signedError T (angularHom α) a‖ ≤
        clippedMass a (angularHom α) b T + A * (Real.log T *
          nearZeroMass (angularHom α) (fun k => ‖a k‖) (Real.log T / 4)) +
        D * energyNorm a * criticalSignedRate T := by
  classical
  obtain ⟨C, K, hC, hK, hband⟩ := eventually_real_raw_window
  obtain ⟨A, hA, hcount⟩ := exists_normalized_ordinate_bound
  let v := angularHom α
  let m := 2 * Real.pi * α i
  let b₀ := 1 / (Real.pi * Real.exp 1)
  let b := C + b₀
  let M := 2 * Real.pi * ∑ j, |α j|
  have hb₀ : 0 ≤ b₀ := by dsimp [b₀]; positivity
  have hb : 0 ≤ b := add_nonneg hC hb₀
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hm : 0 < |m| := abs_pos.mpr (mul_ne_zero (by positivity) hi)
  let J := K * M ^ 2
  have hJ : 0 ≤ J := mul_nonneg hK.le (sq_nonneg M)
  let D := axisConstant d * (A + b + 50 * J)
  have hD : 0 < D := mul_pos (axisConstant_pos _) (by positivity)
  have hv (k : Mode d) : |v k| ≤ M * ‖k‖ := angularFrequency_bound α k
  have hcut : ∀ᶠ T : ℝ in atTop, Real.exp (-(Real.log T) / 4) ≤ |m| := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (-4 * Real.log |m|)] with T h
    calc
      _ ≤ Real.exp (Real.log |m|) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := Real.exp_log hm
  refine ⟨b, A + b₀, D, hb, by positivity, hD, ?_⟩
  filter_upwards [hband, eventually_fifthRadius_band M hM, eventually_ge_atTop (9 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1, hcut] with T hs hbands hT hL hlo a ha
  let L := Real.log T
  let x := L ^ (1 / 5 : ℝ)
  let h := fifthRadius L
  let r := (h : ℝ)
  let Q := J * (Real.log L) ^ 2
  let E := Q / L
  let V := (A + b + 50 * Q) / x
  let H := (A + b₀) * L
  let X := L / 4
  have hL0 := zero_lt_one.trans_le hL
  have hx : 1 ≤ x := Real.one_le_rpow hL (by norm_num)
  have hx0 := zero_lt_one.trans_le hx
  have hx5 : x ^ 5 = L := by
    dsimp only [x]; rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul hL0.le]; norm_num <;> rfl
  have hQ : 0 ≤ Q := mul_nonneg hJ (sq_nonneg _)
  have hE : 0 ≤ E := div_nonneg hQ hL0.le
  have hV : 0 ≤ V := div_nonneg (by positivity) hx0.le
  have hH : 0 ≤ H := mul_nonneg (by positivity) hL0.le
  obtain ⟨hh, hlow, hhigh⟩ := fifthRadius_bounds hL
  have hscale := fifth_scale hx hA.le hb hQ hE (norm_nonneg (rawMode T 0))
    (by rw [hx5]; exact hcount T 0 hT) (by dsimp only [E]; rw [hx5, div_mul_cancel₀ _ hL0.ne']) hlow hhigh
  have hregular (k : Mode d) (hk : ‖k‖ ≤ 4 * r) (haway : Real.exp (-X) ≤ |v k|) :
      ‖rawMode T (v k)‖ ≤ C + E * (1 + ‖k‖) ^ 2 := by
    have hh' : |v k| ≤ 4 * M * (fifthRadius (Real.log T) : ℝ) :=
      (hv k).trans ((mul_le_mul_of_nonneg_left hk hM).trans_eq (by dsimp only [r, h, L]; ring))
    have hscalar := hs (v k) (by simpa only [X, L, neg_div] using haway)
      (hh'.trans hbands.1) (hh'.trans hbands.2)
    have hnorm : |v k| ≤ M * (1 + ‖k‖) := (hv k).trans (by nlinarith only [hM])
    have hsq := pow_le_pow_left₀ (abs_nonneg (v k)) hnorm 2
    rw [sq_abs] at hsq
    have hd : 0 ≤ horizontalLogRate T := div_nonneg (sq_nonneg _) hL0.le
    have hh'' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hK.le) hd
    refine hscalar.trans (add_le_add le_rfl (hh''.trans_eq ?_))
    dsimp only [E, Q, J, horizontalLogRate, L]; ring
  have haxis (j : Mode d) (hj : j ∈ lineSegment (axisLine i) (4 * h)) (hj0 : j ≠ 0) :
      ‖rawMode T (v j)‖ ≤ V * h := by
    obtain ⟨n, _, _, he⟩ := mem_lineSegment.mp hj
    have hn : n ≠ 0 := fun hz => hj0 (by simpa [hz] using he.symm)
    have hn' : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast (show (1 : ℤ) ≤ |n| by have hpos : 0 < |n| := abs_pos.mpr hn; omega)
    have hu : |m| ≤ |v j| := by
      calc
        _ ≤ |(n : ℝ)| * |m| := le_mul_of_one_le_left (abs_nonneg _) hn'
        _ = |(n : ℝ) * m| := (abs_mul _ _).symm
        _ = |v j| := by rw [← he]; exact congrArg abs (angularHom_axis α i n).symm
    have hjrad : ‖j‖ ≤ 4 * r := by simpa only [Nat.cast_mul, Nat.cast_ofNat] using norm_mem_axisLine i hj
    have ha' := hregular j hjrad ((by simpa only [X, L, neg_div] using hlo : Real.exp (-X) ≤ |m|).trans hu)
    refine ha'.trans ((add_le_add (by dsimp only [b]; linarith only [hb₀] : C ≤ b)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (show 1 + ‖j‖ ≤ 1 + 4 * r by linarith only [hjrad]) 2) hE)).trans hscale.2)
  let q := centralEnvelope v b H X T
  have hq := centralEnvelope_mass v a (summable_norm_of_energy ha) (H:=H) hb X T
  have hhead (k : Mode d) (hk : ‖k‖ ≤ 2 * r) : ‖signedMode T (v k)‖ ≤ q k + E * (1 + ‖k‖) ^ 2 := by
    have hrest := mul_nonneg hE (sq_nonneg (1 + ‖k‖))
    have hnon := centralEnvelope_nonneg v hb hH X T k
    by_cases hz : v k = 0
    · have heq : signedMode T (v k) = 0 := by simp [hz, signedMode, ordinateMode, mainMode, orient]
      rw [heq, norm_zero]
      exact add_nonneg hnon hrest
    by_cases hn : |v k| ≤ Real.exp (-X)
    · have hh' : ‖signedMode T (v k)‖ ≤ A * L + b₀ := (norm_signedMode_le_raw T (v k)).trans
          (add_le_add (hcount T (v k) hT) (le_refl b₀))
      have hbH : A * L + b₀ ≤ H := by dsimp only [H]; nlinarith only [le_mul_of_one_le_right hb₀ hL]
      have hcond := And.intro (abs_pos.mpr hz) hn
      change _ ≤ (min _ b + (if _ then H else 0)) + _
      rw [if_pos hcond]
      exact (hh'.trans hbH).trans ((le_add_of_nonneg_left
        (le_min (norm_nonneg (signedMode T (v k))) hb)).trans (le_add_of_nonneg_right hrest))
    · have hj : ‖k‖ ≤ 4 * r := by linarith only [hk, Nat.cast_nonneg (α:=ℝ) h]
      have h' := (norm_signedMode_le_raw T (v k)).trans (add_le_add (hregular k hj (le_of_not_ge hn)) (le_refl b₀))
      change _ ≤ (min _ b + (if _ then H else 0)) + _
      rw [if_neg (fun h' => hn h'.2), add_zero]
      rcases le_total ‖signedMode T (v k)‖ b with hz|hz
      · rw [min_eq_left hz]; linarith only [hrest]
      · rw [min_eq_right hz]; dsimp only [b]; linarith only [h']
  have hsum := real_signed_with_envelope hh v i (by linarith) hE hV hb
    (by dsimp only [b]; linarith only [hC] : b₀ ≤ b) hscale.1 hscale.2 haxis
    a ha q (centralEnvelope_nonneg v hb hH X T) hq.1 hhead
  rw [show (∑' k, ‖a k‖ * q k) = _ from hq.2] at hsum
  have hcoeff : A + b + 50 * Q ≤ (A + b + 50 * J) * (1 + (Real.log L) ^ 2) := by
    dsimp only [Q]
    nlinarith only [hJ, mul_nonneg (add_nonneg hA.le hb) (sq_nonneg (Real.log L))]
  have hrate := div_le_div_of_nonneg_right hcoeff hx0.le
  have hN : 0 ≤ energyNorm a := Real.sqrt_nonneg _
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrate (axisConstant_pos d).le) hN
  refine hsum.trans ((add_le_add (le_refl (clippedMass a v b T + H *
    nearZeroMass v (fun k => ‖a k‖) X)) he).trans_eq ?_)
  dsimp only [H, D, X, x, L, v, criticalSignedRate]
  ring

end RiemannResearch.Analysis.FMZQuantitativeEndpoint
