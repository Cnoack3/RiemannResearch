import RiemannResearch.Analysis.PrimeOrbitPowerResonance
import RiemannResearch.Analysis.PrimeOrbitCovariance

/-! # Nonuniformity of empirical Haar covariance on the Hilbert unit ball -/
noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology ENNReal
namespace RiemannResearch.Analysis.PrimeOrbitCovariance
open ActualInfinitePrimeTorus ActualZeroOrdinate CompactCharacter CompactGaugeOrbitLaw
open CompactGaugeOrbit HilbertNuclear Z07EmpiricalFMZ
local instance : MeasurableSpace PrimeTorus := borel _
local instance : BorelSpace PrimeTorus := ⟨rfl⟩

private theorem gap_character (p : Nat.Primes) (k : ℕ) (z : PrimeTorus) :
    character (entryWord (p,k) (p,0)) z = character [(p,(k:ℤ))] z := by
  simp [entryWord,primePowerWord,character,coordinatePower]
  rw [zpow_add₀ (Circle.coe_ne_zero _)]
  simp [mul_assoc]

/-- At every nonempty height, a profile supported on just two powers of the
same prescribed prime has discrepancy exceeding one eighth in operator norm.
The higher power may exceed any externally prescribed cutoff. -/
theorem unit_ball_covariance_obstruction (p : Nat.Primes) (T : ℝ) (hn : 0 < Ncount 0 T) (K : ℕ) :
    ∃ (k : ℕ) (h : HilbertSpace), K < k ∧ ‖h‖ ≤ 1 ∧
      (∀ i : Index, i ≠ (p,k) → i ≠ (p,0) → h i = 0) ∧
      1/8 < ‖covariance h (empiricalProbability T) - covariance h primeHaar‖ := by
  classical
  obtain ⟨f,hf,hz,hm⟩ := fixed_height_high_power_resonance p T hn
  have he := (tendsto_order.mp hm.norm).1 (1/2:ℝ) (by norm_num)
  obtain ⟨n,hnorm,hK⟩ := (he.and (eventually_ge_atTop K)).exists
  let k := f n
  have hk : K < k := hK.trans_lt (hf n)
  let i : Index := (p,k)
  let j : Index := (p,0)
  have hij : i ≠ j := by
    intro h
    have he : k=0 := congrArg Prod.snd h
    omega
  let v := fun a : Index => (lp.single 2 a (1/2:ℂ) : HilbertSpace)
  let h := v i + v j
  have hval (a : Index) : ‖v a‖ = 1/2 := by rw [lp.norm_single (by norm_num : (0:ℝ≥0∞)<2)]; norm_num
  refine ⟨k,h,hk,(norm_add_le _ _).trans (by rw [hval,hval]; norm_num),?_,?_⟩
  · intro a hai haj
    change a ≠ i at hai
    change a ≠ j at haj
    change (v i) a + (v j) a = 0
    simp [v,lp.coeFn_single,Pi.single_eq_of_ne hai,Pi.single_eq_of_ne haj]
  · let B := covariance h (empiricalProbability T) - covariance h primeHaar
    have hi : h i = 1/2 := by change (v i) i+(v j) i=_; simp [v,lp.coeFn_single,Pi.single_eq_of_ne hij]
    have hj : h j = 1/2 := by change (v i) j+(v j) j=_; simp [v,lp.coeFn_single,Pi.single_eq_of_ne hij.symm]
    have hb : B (lp.single 2 j 1) i = (1/4:ℂ)*empiricalMoment [(p,(k:ℤ))] T := by
      change covariance h (empiricalProbability T) (lp.single 2 j 1) i - covariance h primeHaar (lp.single 2 j 1) i = _
      rw [covariance_entry,haar_covariance_entry,if_neg hij,sub_zero,hi,hj]
      have hc : (fun z => character (entryWord i j) z) = (fun z => character [(p,(k:ℤ))] z) :=
        funext (gap_character p k)
      rw [hc]
      unfold empiricalMoment
      congr 1 <;> norm_num
    have hc := (lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞) ≠ 0) (B (lp.single 2 j 1)) i).trans (B.le_opNorm _)
    rw [hb,norm_mul,lp.norm_single (by norm_num : (0:ℝ≥0∞) < 2)] at hc
    norm_num at hc
    change 1/8 < ‖B‖
    change 1/2 < ‖empiricalMoment [(p,(k:ℤ))] T‖ at hnorm
    linarith

end RiemannResearch.Analysis.PrimeOrbitCovariance
