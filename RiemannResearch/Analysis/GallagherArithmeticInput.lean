import RiemannResearch.Analysis.GallagherPrimeTuples

/-! # The remaining arithmetic hypothesis for ordinary prime counts

A uniform relative Hardy–Littlewood estimate is required only for admissible
sets. An inadmissible set of r shifts has at most r exceptional anchors, since
one of the translated primes must equal the obstructing prime.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical
namespace RiemannResearch.Analysis.Gallagher
open PrimeTupleCountLaws LogarithmicPrimePairs

def Admissible (D : Finset ℕ) : Prop := ∀ p : Nat.Primes, (residues D p).card < p.val

private theorem exists_obstruction {D : Finset ℕ} (hD : ¬ Admissible D) :
    ∃ p : Nat.Primes, residues D p = range p.val := by
  unfold Admissible at hD
  push Not at hD
  obtain ⟨p,hp⟩ := hD
  refine ⟨p,eq_of_subset_of_card_le ?_ (by simpa using hp)⟩
  intro a ha
  obtain ⟨d,_,rfl⟩ := mem_image.mp ha
  exact mem_range.mpr (Nat.mod_lt _ p.property.pos)

theorem singular_series_zero_of_obstruction {D : Finset ℕ} (hD : ¬ Admissible D) :
    tupleSingularSeries D = 0 := by
  obtain ⟨p,hp⟩ := exists_obstruction hD
  change (∏' q, localFactor D q) = 0
  exact tprod_of_exists_eq_zero ⟨p,by simp [localFactor,hp, (by exact_mod_cast p.property.ne_zero : (p.val:ℝ) ≠ 0)]⟩

/-- Every valid anchor of an inadmissible pattern lies in the image d ↦ p−d. -/
theorem obstructed_anchors_subset {D : Finset ℕ} {p : Nat.Primes}
    (hp : residues D p = range p.val) (X H : ℕ) :
    (Ioc 0 X).filter (fun n => D ⊆ shifts n H) ⊆ D.image (fun d => p.val-d) := by
  intro n hn
  have hd := (mem_filter.mp hn).2
  let a := (p.val - n % p.val) % p.val
  have ha : a ∈ residues D p := hp ▸ mem_range.mpr (Nat.mod_lt _ p.property.pos)
  obtain ⟨d,hD,he⟩ := mem_image.mp ha
  have hpr := (mem_filter.mp (hd hD)).2
  have hm : p.val ∣ n+d := Nat.dvd_of_mod_eq_zero (by
    rw [Nat.add_mod,he]
    simp only [a, Nat.add_mod_mod]
    rw [Nat.add_sub_of_le (Nat.mod_lt n p.property.pos).le, Nat.mod_self])
  have eq := (Nat.dvd_prime hpr).mp hm |>.resolve_left p.property.ne_one
  exact mem_image.mpr ⟨d,hD,by omega⟩

theorem obstructed_frequency_bound {D : Finset ℕ} (hD : ¬ Admissible D) (X H : ℕ) :
    |tupleFrequency (Ioc 0 X) (fun _ => H) D - tupleMain X D| ≤ (D.card:ℝ)/X := by
  obtain ⟨p,hp⟩ := exists_obstruction hD
  have hc := (card_le_card (obstructed_anchors_subset hp X H)).trans card_image_le
  simp only [tupleMain,singular_series_zero_of_obstruction hD,zero_div,sub_zero,
    tupleFrequency,average,sum_boole,Nat.card_Ioc,Nat.sub_zero,abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)

theorem singular_series_nonneg (D : Finset ℕ) : 0 ≤ tupleSingularSeries D := by
  change 0 ≤ ∏' p, localFactor D p
  by_cases h : Multipliable (localFactor D)
  · have hh : Tendsto (fun S : Finset Nat.Primes => ∏ p ∈ S, localFactor D p)
        atTop (𝓝 (∏' p, localFactor D p)) := h.hasProd
    exact ge_of_tendsto hh (Eventually.of_forall fun S => prod_nonneg fun p _ => localFactor_nonneg D p)
  · rw [tprod_eq_one_of_not_multipliable h]; norm_num

/-- Uniform fixed-order Hardy–Littlewood for admissible logarithmic shifts of integer starts. -/
def UniformHardyLittlewood (rate : ℝ) : Prop := ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∀ᶠ X : ℕ in atTop, ∀ D ∈ (Ioc 0 (shiftWidth rate X)).powersetCard r, Admissible D →
    |tupleFrequency (Ioc 0 X) (fun _ => shiftWidth rate X) D - tupleMain X D| ≤ ε * tupleMain X D

/-- A logarithmic family of fixed-order patterns contributes vanishing O(1/X) endpoint errors. -/
theorem negligible_pattern_count {rate : ℝ} (hrate : 0 < rate) (r : ℕ) :
    Tendsto (fun X : ℕ => (r:ℝ)*(shiftWidth rate X:ℝ)^r / X) atTop (𝓝 0) := by
  have hL : Tendsto (fun X : ℕ => (Real.log X)^r / (X:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.rpow_natCast] using
      ((isLittleO_log_rpow_rpow_atTop (r:ℝ) (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  have h := ((((tendsto_width_div_log hrate).comp (tendsto_natCast_atTop_atTop (R := ℝ))).pow r).mul hL).const_mul (r:ℝ)
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with X hX
  have hl : Real.log X ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1<X))).ne'
  dsimp [Function.comp_def]
  rw [div_pow]
  field_simp

theorem arithmetic_comparison_of_uniform {rate : ℝ} (hrate : 0 < rate) (hHL : UniformHardyLittlewood rate) :
    ArithmeticComparison rate := by
  intro r
  let sets (X : ℕ) := (Ioc 0 (shiftWidth rate X)).powersetCard r
  let L := poissonCoefficient rate r
  have hL : 0 ≤ L := div_nonneg (pow_nonneg hrate.le r) (Nat.cast_nonneg _)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε/(2*(L+1))
  have hη : 0 < η := div_pos hε (by linarith)
  have hmain := (logarithmic_main hrate.le r).eventually_le_const (show L < L+1 by linarith)
  have hbad := (negligible_pattern_count hrate r).eventually_lt_const (show 0 < ε/2 by linarith)
  filter_upwards [hHL r η hη,hmain,hbad,eventually_ge_atTop 2] with X ha hm hb hX
  have hl : 0 < Real.log X := Real.log_pos (by exact_mod_cast (by omega : 1<X))
  have hw : (sets X).card ≤ (shiftWidth rate X)^r := by
    simp only [sets, card_powersetCard, Nat.card_Ioc,Nat.sub_zero]
    exact Nat.choose_le_pow _ _
  have he (D : Finset ℕ) (hd : D ∈ sets X) :
      |tupleFrequency (Ioc 0 X) (fun _ => shiftWidth rate X) D - tupleMain X D| ≤
        η*tupleMain X D + (r:ℝ)/X := by
    by_cases hadm : Admissible D
    · exact (ha D hd hadm).trans (le_add_of_nonneg_right (by positivity))
    · have hz := obstructed_frequency_bound hadm X (shiftWidth rate X)
      rw [(mem_powersetCard.mp hd).2] at hz
      exact hz.trans (le_add_of_nonneg_left (mul_nonneg hη.le (div_nonneg (singular_series_nonneg D) (pow_pos hl _).le)))
  have herr := sum_le_sum he
  rw [sum_add_distrib, ← mul_sum,sum_const,nsmul_eq_mul] at herr
  have hpat : ((sets X).card : ℝ)*((r:ℝ)/X) ≤ (r:ℝ)*(shiftWidth rate X:ℝ)^r/X := by
    calc _ ≤ ((shiftWidth rate X)^r:ℝ)*((r:ℝ)/X) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (by positivity)
         _ = _ := by ring
  have hnorm : 0 ≤ ∑ D ∈ sets X, |tupleFrequency (Ioc 0 X) (fun _ => shiftWidth rate X) D - tupleMain X D| :=
    sum_nonneg fun _ _ => abs_nonneg _
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hnorm]
  have hηL : η*(L+1) = ε/2 := by dsimp [η]; field_simp <;> ring
  have hbase := mul_le_mul_of_nonneg_left hm hη.le
  change η*(∑ D ∈ sets X, tupleMain X D) ≤ η*(L+1) at hbase
  rw [hηL] at hbase
  change (∑ D ∈ sets X, _) < ε
  linarith

theorem short_interval_poisson_of_uniform {rate : ℝ} (hrate : 0 < rate)
    (hHL : UniformHardyLittlewood rate) (k : ℕ) :
    Tendsto (fun X : ℕ => countMass (Ioc 0 X) (fun _ => shiftWidth rate X) k) atTop
      (𝓝 (poissonCoefficient rate k * Real.exp (-rate))) :=
  poisson_of_arithmetic_comparison hrate.le (arithmetic_comparison_of_uniform hrate hHL) k

end RiemannResearch.Analysis.Gallagher
