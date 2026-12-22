module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import PaperLib.Probability.CoveringHittingTimes.MeanHitting
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Basic

import PaperLib.Probability.CoveringHittingTimes.TailBounds
import PaperLib.Probability.RandomWalk.ElectricalNetwork.CommuteTime
import PaperLib.Probability.RandomWalk.ElectricalNetwork.Dirichlet
import TauCeti.Probability.Kernel.Invariance

/-!
# Cyclic Triangle Identity for Reversible Markov Chains

This module establishes the Coppersmith--Tetali--Winkler cyclic hitting-time triangle identity
for finite reversible Markov chains and symmetric conductance networks: for any three states
`x, y, z`,
`H(x, y) + H(y, z) + H(z, x) = H(x, z) + H(z, y) + H(y, x)`,
where `H(u, v)` denotes the expected first hitting time from `u` to `v`.

## Main declarations

* `ProbabilityTheory.Kernel.meanHittingTime_sub_symm_eq`: potential decomposition
  `H(y, z) - H(z, y) = ∑ x, π(x) * H(x, z) - ∑ x, π(x) * H(x, y)` for finite irreducible
  reversible Markov kernels.
* `ProbabilityTheory.Kernel.meanHittingTime_cyclic_add`: cyclic hitting-time identity
  `H(x, y) + H(y, z) + H(z, x) = H(x, z) + H(z, y) + H(y, x)` for finite irreducible reversible
  Markov kernels.
* `SimpleGraph.meanHittingTime_randomWalkKernel_cyclic_add`: specialization of the cyclic
  hitting-time identity to the simple random walk on a connected finite nontrivial graph.

## References

* Ryota Eguchi, Fukuhito Ooshita, Michiko Inoue, Sébastien Tixeuil, *Meeting Times of Non-atomic
  Random Walks*, arXiv:2305.11590 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

namespace Kernel

open MeasureTheory Finset

section ReversibleFinite

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]

private noncomputable def hitReal (κ : Kernel S S) [IsMarkovKernel κ] (u v : S) : ℝ :=
  (κ.meanHittingTime u v).toReal

private lemma hitReal_eq_one_add_sum [Fintype S] (κ : Kernel S S) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {u v : S} (huv : u ≠ v) :
    hitReal κ u v = 1 + ∑ w : S, (κ u).real {w} * hitReal κ w v := by
  have h1 := κ.meanSetHittingTime_eq_one_add_lintegral (measurableSet_singleton v)
    (Set.mem_singleton_iff.not.mpr huv)
  simp only [← κ.meanHittingTime_def] at h1
  have hfin_w : ∀ w : S, κ.meanHittingTime w v ≠ ⊤ :=
    fun w ↦ κ.meanHittingTime_ne_top_of_isIrreducible w v
  have hsum_lint :
      ∫⁻ w, κ.meanHittingTime w v ∂(κ u) =
        ∑ w : S, κ u {w} * κ.meanHittingTime w v := by
    rw [lintegral_fintype]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [mul_comm]
  rw [hsum_lint] at h1
  have hfin_sum : (∑ w : S, κ u {w} * κ.meanHittingTime w v) ≠ ⊤ := by
    rw [ENNReal.sum_ne_top]
    intro w _
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (hfin_w w)
  have hreal := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_add ENNReal.one_ne_top hfin_sum, ENNReal.toReal_one,
    ENNReal.toReal_sum (fun w _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (hfin_w w))] at hreal
  simpa [hitReal, Measure.real, ENNReal.toReal_mul] using hreal

private noncomputable def laplacianApply [Fintype S] (κ : Kernel S S)
    (g : S → ℝ) (u : S) : ℝ :=
  g u - ∑ w : S, (κ u).real {w} * g w

private lemma sum_pi_mul_laplacianApply_eq_zero [Fintype S] {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} (hrev : κ.IsReversible π) (g : S → ℝ) :
    ∑ u : S, (π {u}).toReal * laplacianApply κ g u = 0 := by
  have hbal : ∀ u w : S, (π {u}).toReal * (κ u).real {w} = (π {w}).toReal * (κ w).real {u} := by
    intro u w
    have h := (Kernel.isReversible_iff_singleton.mp hrev) u w
    have hr := congrArg ENNReal.toReal h
    simpa [Measure.real, ENNReal.toReal_mul] using hr
  have hprob : ∀ w : S, ∑ u : S, (κ w).real {u} = 1 := by
    intro w
    have h := sum_measure_singleton (μ := κ w) (s := Finset.univ)
    have hr := congrArg ENNReal.toReal h
    rw [Finset.coe_univ, measure_univ, ENNReal.toReal_one,
      ENNReal.toReal_sum (fun u _ ↦ measure_ne_top _ _)] at hr
    simpa [Measure.real] using hr
  have h1 :
      ∑ u : S, (π {u}).toReal * ∑ w : S, (κ u).real {w} * g w =
        ∑ w : S, (π {w}).toReal * g w := by
    calc ∑ u : S, (π {u}).toReal * ∑ w : S, (κ u).real {w} * g w
        = ∑ u : S, ∑ w : S, ((π {u}).toReal * (κ u).real {w}) * g w := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w _ ↦ by ring
      _ = ∑ w : S, ∑ u : S, ((π {w}).toReal * (κ w).real {u}) * g w := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
            rw [hbal u w]
      _ = ∑ w : S, (π {w}).toReal * g w * ∑ u : S, (κ w).real {u} := by
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ by ring
      _ = ∑ w : S, (π {w}).toReal * g w := by
            refine Finset.sum_congr rfl fun w _ ↦ by rw [hprob w, mul_one]
  simp only [laplacianApply, mul_sub, Finset.sum_sub_distrib, h1, sub_self]

private lemma sum_pi_mul_laplacianApply_symm [Fintype S] {κ : Kernel S S}
    {π : Measure S} (hrev : κ.IsReversible π) (f g : S → ℝ) :
    ∑ u : S, (π {u}).toReal * (f u * laplacianApply κ g u) =
      ∑ u : S, (π {u}).toReal * (laplacianApply κ f u * g u) := by
  have hbal : ∀ u w : S, (π {u}).toReal * (κ u).real {w} = (π {w}).toReal * (κ w).real {u} := by
    intro u w
    have h := (Kernel.isReversible_iff_singleton.mp hrev) u w
    have hr := congrArg ENNReal.toReal h
    simpa [Measure.real, ENNReal.toReal_mul] using hr
  have hcross :
      ∑ u : S, (π {u}).toReal * (f u * ∑ w : S, (κ u).real {w} * g w) =
        ∑ u : S, (π {u}).toReal * ((∑ w : S, (κ u).real {w} * f w) * g u) := by
    calc ∑ u : S, (π {u}).toReal * (f u * ∑ w : S, (κ u).real {w} * g w)
        = ∑ u : S, ∑ w : S, ((π {u}).toReal * (κ u).real {w}) * f u * g w := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun w _ ↦ by ring
      _ = ∑ w : S, ∑ u : S, ((π {w}).toReal * (κ w).real {u}) * f u * g w := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
            rw [hbal u w]
      _ = ∑ w : S, (π {w}).toReal * ((∑ u : S, (κ w).real {u} * f u) * g w) := by
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ ↦ by ring
  simp only [laplacianApply, mul_sub, sub_mul, Finset.sum_sub_distrib, hcross]

private lemma pi_mul_laplacianApply_hitReal_self [Fintype S] {κ : Kernel S S} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {π : Measure S} [IsProbabilityMeasure π]
    (hrev : κ.IsReversible π) (y : S) :
    (π {y}).toReal * laplacianApply κ (fun u ↦ hitReal κ u y) y = (π {y}).toReal - 1 := by
  classical
  have h0 := sum_pi_mul_laplacianApply_eq_zero hrev (fun u ↦ hitReal κ u y)
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun u : S ↦ (π {u}).toReal * laplacianApply κ (fun w ↦ hitReal κ w y) u)
    (Finset.mem_univ y)
  have hother :
      ∑ u ∈ Finset.univ.erase y,
        (π {u}).toReal * laplacianApply κ (fun w ↦ hitReal κ w y) u =
        ∑ u ∈ Finset.univ.erase y, (π {u}).toReal := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have huy : u ≠ y := (Finset.mem_erase.mp hu).1
    have hlap : laplacianApply κ (fun w ↦ hitReal κ w y) u = 1 := by
      simp [laplacianApply, hitReal_eq_one_add_sum κ huy]
    rw [hlap, mul_one]
  have hsum_pi : (π {y}).toReal + ∑ u ∈ Finset.univ.erase y, (π {u}).toReal = 1 := by
    have h := sum_measure_singleton (μ := π) (s := Finset.univ)
    have hr := congrArg ENNReal.toReal h
    rw [Finset.coe_univ, measure_univ, ENNReal.toReal_one,
      ENNReal.toReal_sum (fun u _ ↦ measure_ne_top _ _)] at hr
    rw [← Finset.add_sum_erase Finset.univ (fun u : S ↦ (π {u}).toReal) (Finset.mem_univ y)] at hr
    exact hr
  linarith

private lemma sum_pi_mul_hitReal_mul_laplacianApply [Fintype S] {κ : Kernel S S} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {π : Measure S} [IsProbabilityMeasure π]
    (hrev : κ.IsReversible π) (y z : S) :
    ∑ u : S, (π {u}).toReal * (hitReal κ u z * laplacianApply κ (fun w ↦ hitReal κ w y) u) =
      (∑ u : S, (π {u}).toReal * hitReal κ u z) - hitReal κ y z := by
  classical
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y)]
  have hdiag :
      (π {y}).toReal * (hitReal κ y z * laplacianApply κ (fun w ↦ hitReal κ w y) y) =
        ((π {y}).toReal - 1) * hitReal κ y z := by
    calc (π {y}).toReal * (hitReal κ y z * laplacianApply κ (fun w ↦ hitReal κ w y) y)
        = ((π {y}).toReal * laplacianApply κ (fun w ↦ hitReal κ w y) y) * hitReal κ y z := by ring
      _ = ((π {y}).toReal - 1) * hitReal κ y z := by rw [pi_mul_laplacianApply_hitReal_self hrev y]
  have hoff :
      ∑ u ∈ Finset.univ.erase y,
        (π {u}).toReal * (hitReal κ u z * laplacianApply κ (fun w ↦ hitReal κ w y) u) =
        ∑ u ∈ Finset.univ.erase y, (π {u}).toReal * hitReal κ u z := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have huy : u ≠ y := (Finset.mem_erase.mp hu).1
    have hlap : laplacianApply κ (fun w ↦ hitReal κ w y) u = 1 := by
      simp [laplacianApply, hitReal_eq_one_add_sum κ huy]
    rw [hlap, mul_one]
  rw [hdiag, hoff,
    ← Finset.add_sum_erase Finset.univ (fun u : S ↦ (π {u}).toReal * hitReal κ u z)
      (Finset.mem_univ y)]
  ring

/-- **Reversible hitting-time asymmetry decomposition.** For any finite irreducible Markov kernel
`κ` reversible with respect to a probability measure `π` and any states `y, z`, the antisymmetric
hitting-time difference `(κ.meanHittingTime y z).toReal - (κ.meanHittingTime z y).toReal` equals
the difference of stationary mean hitting times
`∑ x, π({x}) * H(x, z) - ∑ x, π({x}) * H(x, y)`. -/
theorem meanHittingTime_sub_symm_eq [Fintype S] {κ : Kernel S S} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {π : Measure S} [IsProbabilityMeasure π]
    (hrev : κ.IsReversible π) (y z : S) :
    (κ.meanHittingTime y z).toReal - (κ.meanHittingTime z y).toReal =
      (∑ x : S, (π {x}).toReal * (κ.meanHittingTime x z).toReal) -
        (∑ x : S, (π {x}).toReal * (κ.meanHittingTime x y).toReal) := by
  change hitReal κ y z - hitReal κ z y =
    (∑ x : S, (π {x}).toReal * hitReal κ x z) - (∑ x : S, (π {x}).toReal * hitReal κ x y)
  have h1 := sum_pi_mul_hitReal_mul_laplacianApply hrev y z
  have h2 := sum_pi_mul_hitReal_mul_laplacianApply hrev z y
  have hsymm := sum_pi_mul_laplacianApply_symm hrev
    (fun w ↦ hitReal κ w z) (fun w ↦ hitReal κ w y)
  have hcomm :
      ∑ u : S, (π {u}).toReal * (laplacianApply κ (fun w ↦ hitReal κ w z) u * hitReal κ u y) =
        ∑ u : S, (π {u}).toReal * (hitReal κ u y * laplacianApply κ (fun w ↦ hitReal κ w z) u) := by
    refine Finset.sum_congr rfl fun u _ ↦ by ring
  linarith

/-- **Cyclic triangle identity for reversible Markov chains.** For any finite irreducible Markov
kernel `κ` reversible with respect to a probability measure `π` and any three states `x, y, z`,
`H(x, y) + H(y, z) + H(z, x) = H(x, z) + H(z, y) + H(y, x)`. -/
theorem meanHittingTime_cyclic_add [Finite S] {κ : Kernel S S} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {π : Measure S} [IsProbabilityMeasure π]
    (hrev : κ.IsReversible π) (x y z : S) :
    (κ.meanHittingTime x y).toReal + (κ.meanHittingTime y z).toReal +
        (κ.meanHittingTime z x).toReal =
      (κ.meanHittingTime x z).toReal + (κ.meanHittingTime z y).toReal +
        (κ.meanHittingTime y x).toReal := by
  have := Fintype.ofFinite S
  have hxy := meanHittingTime_sub_symm_eq hrev x y
  have hyz := meanHittingTime_sub_symm_eq hrev y z
  have hzx := meanHittingTime_sub_symm_eq hrev z x
  linarith

end ReversibleFinite

end Kernel

end ProbabilityTheory

namespace SimpleGraph

open ProbabilityTheory MeasureTheory

/-- **Cyclic triangle identity for simple random walks on connected graphs.** For any connected
finite nontrivial undirected graph `G` and any three vertices `x, y, z`, the expected hitting times
`H(u, v) = (G.randomWalkKernel.meanHittingTime u v).toReal` satisfy
`H(x, y) + H(y, z) + H(z, x) = H(x, z) + H(z, y) + H(y, x)`. -/
theorem meanHittingTime_randomWalkKernel_cyclic_add {V : Type*} [Fintype V] [Nontrivial V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected)
    (x y z : V) :
    (G.randomWalkKernel.meanHittingTime x y).toReal +
        (G.randomWalkKernel.meanHittingTime y z).toReal +
        (G.randomWalkKernel.meanHittingTime z x).toReal =
      (G.randomWalkKernel.meanHittingTime x z).toReal +
        (G.randomWalkKernel.meanHittingTime z y).toReal +
        (G.randomWalkKernel.meanHittingTime y x).toReal := by
  have hirr : Kernel.IsIrreducible Measure.count G.randomWalkKernel :=
    G.isIrreducible_randomWalkKernel hG
  have htot_pos : 0 < totalConductance G.unitConductance := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne V
    have hne := G.randomWalkKernel.meanHittingTime_ne_top_of_isIrreducible a b
    simp only [G.randomWalkKernel_def] at hne
    exact totalConductance_pos_of_meanHittingTime_ne_top hab hne
  let π : Measure V :=
    (ENNReal.ofReal (totalConductance G.unitConductance))⁻¹ •
      conductanceMeasure G.unitConductance
  have : IsProbabilityMeasure π :=
    isProbabilityMeasure_inv_totalConductance_smul_conductanceMeasure htot_pos
  have hrev : G.randomWalkKernel.IsReversible π := by
    rw [G.randomWalkKernel_def, Kernel.isReversible_iff_singleton]
    intro u v
    have hbase := (Kernel.isReversible_iff_singleton.mp
      (isReversible_conductanceKernel G.isConductanceNetwork_unitConductance)) u v
    simp only [π, smul_apply, smul_eq_mul]
    calc (ENNReal.ofReal (totalConductance G.unitConductance))⁻¹ *
            conductanceMeasure G.unitConductance {u} *
            conductanceKernel G.unitConductance u {v}
        = (ENNReal.ofReal (totalConductance G.unitConductance))⁻¹ *
            (conductanceMeasure G.unitConductance {u} *
              conductanceKernel G.unitConductance u {v}) := by ring
      _ = (ENNReal.ofReal (totalConductance G.unitConductance))⁻¹ *
            (conductanceMeasure G.unitConductance {v} *
              conductanceKernel G.unitConductance v {u}) := by rw [hbase]
      _ = (ENNReal.ofReal (totalConductance G.unitConductance))⁻¹ *
            conductanceMeasure G.unitConductance {v} *
            conductanceKernel G.unitConductance v {u} := by ring
  exact G.randomWalkKernel.meanHittingTime_cyclic_add hrev x y z

end SimpleGraph
