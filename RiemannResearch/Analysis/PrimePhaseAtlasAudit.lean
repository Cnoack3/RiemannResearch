/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.ActualDyadicMetricEndpoint
import RiemannResearch.Analysis.ActualInghamMovingBand
import RiemannResearch.Analysis.ActualPrimeFieldAiryTransfer
import RiemannResearch.Analysis.ActualRationalJointVoid
import RiemannResearch.Analysis.ActualZeroCoshMass
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.CalibratedPrimeFieldMarginals
import RiemannResearch.Analysis.CertifiedShiftedRowTable
import RiemannResearch.Analysis.DyadicJointPrimalAssembly
import RiemannResearch.Analysis.DyadicMovingPrimePeak
import RiemannResearch.Analysis.FinitePrimeRowComposition
import RiemannResearch.Analysis.IntegratedThetaPrimeTwoInputs
import RiemannResearch.Analysis.JointVoidLaplaceLimit
import RiemannResearch.Analysis.MontgomeryAdjacentReverse
import RiemannResearch.Analysis.NativeWienerPassageCalibration
import RiemannResearch.Analysis.PassageKMTTheoremOne
import RiemannResearch.Analysis.PhysicalWienerPassageRows
import RiemannResearch.Analysis.PrimeMellinJumps
import RiemannResearch.Analysis.PrimePhaseDirectedPassage
import RiemannResearch.Analysis.PrimePowerReflectedMarkDetector
import RiemannResearch.Analysis.ReflectedPassageEdgeTail
import RiemannResearch.Analysis.ReflectedPassageGrowth
import RiemannResearch.Analysis.ReflectedPassageOrigin
import RiemannResearch.Analysis.ReflectedPassageTilt
import RiemannResearch.Analysis.ReflectedPrimeRowContour
import RiemannResearch.Analysis.RunEdgePrefactor
import RiemannResearch.Analysis.RunEdgeSecant
import RiemannResearch.Analysis.RunFiniteDifference
import RiemannResearch.Analysis.SharedPrimeArrayDyadic
import RiemannResearch.Analysis.SharedPrimeArrayPassage
import RiemannResearch.Analysis.SignedCoverageSineComparison
import RiemannResearch.Analysis.SparsePrimeCellDyadic
import RiemannResearch.Analysis.SparsePrimeCellMoment
import RiemannResearch.Analysis.SparsePrimeCellPassage
import RiemannResearch.Analysis.ThreeBlockParabolicConfinement
import RiemannResearch.Analysis.UnequalDurationPrimeClock
import RiemannResearch.RH.ParetoResidueMovingThinning

/-!
# Prime Phases and the Airy Sheet, v60

Transitive axiom audit of selected page anchors, including the original five
from PrimeAiryEvidence.lean (last five entries). This checks dependencies,
leaving all parameters of the statements explicit. PrimePhaseReflection
checks the new reflection and weak transfer results separately.
-/
open Lean in
run_cmd do
  let names : Array Name := #[
    ``RiemannResearch.Analysis.PrimePhasePassage.SharedArray.edgeRatio_one_iff_RH,
    ``RiemannResearch.Analysis.ActualZeroOrdinate.horizontalEnergy_eq_zero_iff,
    ``RiemannResearch.Analysis.MontgomeryPrimeTrace.pcc_counts_of_adjacent,
    ``RiemannResearch.Analysis.PrimeMellinJumps.all_one_prime_jumps_iff_RH,
    ``RiemannResearch.Analysis.PrimePhasePassage.passage_stability_of_increment_bound,
    ``RiemannResearch.Analysis.PrimePhasePassage.SharedArray.three_tendsto_diagonal,
    ``RiemannResearch.Analysis.PrimePhasePassage.SharedArray.minimum_tendsto_sheet,
    ``RiemannResearch.Analysis.PrimePhasePassage.SharedArray.tiltedOriginCDF_prefactor_eq,
    ``RiemannResearch.Analysis.PrimePhasePassage.SharedArray.tiltedOriginCDF_centered_log_tendsto,
    ``RiemannResearch.Analysis.PrimePhasePassage.SharedArray.tiltedOriginCDF_eq_occurrenceCDF_of_RH,
    ``RiemannResearch.Analysis.PrimePhasePassage.SharedArray.tiltedOriginCDF_at_cap_of_RH,
    ``RiemannResearch.Analysis.PrimeRuns.sparse_difference_iff_RH,
    ``RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells.excess_zero_on_line,
    ``RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells.excess_prefixUI_iff_RH,
    ``RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells.physicalWienerLaw_standard,
    ``RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells.nativeWienerPassage_one_origin,
    ``RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells.existsUnique_native_wiener_passage_limit,
    ``RiemannResearch.Analysis.PrimePhasePassage.SharedArray.actual_orbit_haar_bound,
    ``RiemannResearch.Analysis.PrimePhasePassage.SharedArray.orbit_and_minimum_of_strong_rows,
    ``RiemannResearch.Analysis.PrimePhasePassage.UnequalClock.rounding_bounds,
    ``RiemannResearch.Analysis.PrimePhasePassage.ParabolicConfinement.full_value_of_box,
    ``RiemannResearch.Analysis.PrimePhasePassage.RowComposition.prime_three_block_greatest,
    ``RiemannResearch.Analysis.PrimePhasePassage.SharedArray.eventually_dyadic_mean_square_discrepancy_ingham_rate,
    ``RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells.dyadic_modified_three_tendsto_of_tight,
    ``RiemannResearch.Analysis.ActualDyadicJointLaws.actual_metricJointLaw,
    ``RiemannResearch.Analysis.ActualDyadicJointLaws.metricJointLaw_of_actualBinAngularPlans,
    ``RiemannResearch.Analysis.ActualZeroOrdinate.tendsto_inclusiveFraction_inghamDensityBandEdge,
    ``RiemannResearch.Analysis.ActualZeroCoshMass.regularizedCoshMass_eq_zero_iff_RH,
    ``RiemannResearch.Analysis.PrimePowerReflectedMarkDetector.cofinal_prime_energy_iff_RH,
    ``RiemannResearch.Analysis.PrimePhasePassage.SharedArray.reflectedOrigin_critical,
    ``RiemannResearch.Analysis.PrimePhasePassage.SharedArray.totalOriginExcess_eq_zero_of_RH,
    ``RiemannResearch.Analysis.PrimePhasePassage.SharedArray.prefixOriginMax_log_growth,
    ``RiemannResearch.Analysis.PrimePhasePassage.SharedArray.reflectedPrimeRowContour_eq_trace,
    ``RiemannResearch.Analysis.PrimePhasePassage.SharedArray.cofinalReflectedRowContourOne_iff_RH,
    ``RiemannResearch.Analysis.PrimePhasePassage.SharedArray.certified_shifted_rows_iff_RH,
    ``RiemannResearch.Analysis.PrimePhasePassage.SharedArray.all_certified_shifts_of_RH,
    ``RiemannResearch.Analysis.IntegratedThetaPrimePassage.cofinal_primePassage_iff_of_two_inputs,
    ``RiemannResearch.Analysis.PrimePhasePassage.SharedArray.passageEdgeTail_mul_count,
    ``RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells.four_prime_airy_on_compact,
    ``RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells.kmtMomentConditions_rewardLaw,
    ``RiemannResearch.Analysis.AriasRodgersHeight.actualRationalHoleLimit_iff_signed,
    ``RiemannResearch.Analysis.SineGridCollision.laplace_limit_of_joint_voids,
    ``RiemannResearch.Analysis.DyadicSignedPairRemainder.moving_prime_axis_power_limit,
    ``RiemannResearch.Analysis.SignedCoverageEdge.hmh_density_of_countable_upper,
    ``RiemannResearch.RH.Pareto.ResidueMellin.moving_legalPalm_limit_iff_normalized_thinning]
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in names do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "unexpected axiom {ax} in {decl}"
