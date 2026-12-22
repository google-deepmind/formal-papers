/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ParabolicCauchyRegularity.DiffusionMollification
public import PaperLib.Analysis.SpecialFunctions.LogJapaneseBracket

import PaperLib.Analysis.Matrix.NormInterop.EuclideanWithLpNormBridge
import TauCeti.Analysis.PDE.Parabolic.Holder.Backward
import TauCeti.Analysis.PDE.Parabolic.Holder.Bilinear
import TauCeti.Analysis.PDE.Parabolic.Holder.Weight.Estimate
import TauCeti.Analysis.PDE.Parabolic.Holder.Weight.Solvability

/-!
# Weighted Classical Forward and Backward Parabolic Cauchy Solvers

General `⟨·⟩^r`-weighted classical forward and backward parabolic Cauchy solvers on closed
Euclidean space-time slabs `[t₀, t₁] × ℝ^d` in `ParabolicC2HolderSpace α` with spatial first
derivatives in `ParabolicC2HolderSpace α'` (`0 < α' < α < 1`), together with their mollified
divergence-form rapidly decaying (`r = -(d + 3)`) forward and bracket-growing (`r = 1`) backward
specializations. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.ParabolicCauchyRegularity.weightedFirstOrderDeriv`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.weightedZerothOrderDeriv`: spatial partial
  derivatives of the `r * log ⟨·⟩`-conjugated first- and zeroth-order parabolic coefficients in
  `HolderSpace α`.
* `PaperLib.Analysis.ParabolicCauchyRegularity.WeightedForwardSolution`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.WeightedForwardSolution.u`: bundled
  `⟨·⟩^r`-weighted classical forward parabolic solution in `ParabolicC2HolderSpace α` with
  `ParabolicC2HolderSpace α'` spatial first derivatives, and its unweighted profile
  `u(t, x) = ⟨x⟩^r v(x, projIcc t)`.
* `PaperLib.Analysis.ParabolicCauchyRegularity.WeightedBackwardSolution`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.WeightedBackwardSolution.psi`: bundled
  `⟨·⟩^r`-weighted classical backward parabolic solution in `ParabolicC2HolderSpace α` with
  `ParabolicC2HolderSpace α'` spatial first derivatives, and its unweighted profile
  `ψ(t, x) = ⟨x⟩^r v(x, projIcc t)`.
* `PaperLib.Analysis.ParabolicCauchyRegularity.DecayingForwardSolution`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.DecayingForwardSolution.v`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.DecayingForwardSolution.dv`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.DecayingForwardSolution.u`: rapidly decaying
  (`r = -(d + 3)`) forward specialization for mollified divergence-form diffusions.
* `PaperLib.Analysis.ParabolicCauchyRegularity.BracketBackwardSolution`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.BracketBackwardSolution.v`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.BracketBackwardSolution.dv`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.BracketBackwardSolution.psi`: bracket-growing
  (`r = 1`) backward specialization for mollified divergence-form diffusions.

## Main results

* `PaperLib.Analysis.ParabolicCauchyRegularity.WeightedForwardSolution.u_init`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.WeightedForwardSolution.u_pde`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.WeightedForwardSolution.u_nonneg`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.exists_weightedForwardSolution`: initial trace,
  classical forward PDE, nonnegativity via the parabolic maximum principle, and existence for
  general uniformly elliptic `HolderSpace α` coefficients (`0 < α' < α < 1`) and `g ∈ C_c^∞`.
* `PaperLib.Analysis.ParabolicCauchyRegularity.WeightedBackwardSolution.psi_term`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.WeightedBackwardSolution.psi_pde`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.exists_weightedBackwardSolution`: terminal trace,
  classical backward PDE, and existence for general uniformly elliptic `HolderSpace α` coefficients
  (`0 < α' < α < 1`) and `F ∈ C_c^∞`.
* `PaperLib.Analysis.ParabolicCauchyRegularity.exists_decayingForwardSolution`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.exists_bracketBackwardSolution`: mollified
  divergence-form forward decaying and backward bracket-growing solver corollaries.

## References

* O. A. Ladyženskaja, V. A. Solonnikov, and N. N. Ural'ceva, *Linear and Quasi-linear Equations
  of Parabolic Type*, Translations of Mathematical Monographs 23, AMS, 1968.
  DOI: `10.1090/mmono/023`.
* S. D. Eidelman and N. V. Zhitarashu, *Parabolic Boundary Value Problems*, Birkhäuser, 1998.
  DOI: `10.1007/978-3-0348-8767-0`.
* A. M. Il'in, A. S. Kalashnikov, and O. A. Oleinik, *Linear Equations of the Second Order of
  Parabolic Type*, Russian Mathematical Surveys 17(3) (1962), 1–143.
  DOI: `10.1070/rm1962v017n03abeh004115`.
* A. Friedman, *Classes of solutions of linear systems of partial differential equations of
  parabolic type*, Duke Math. J. 24(3) (1957). DOI: `10.1215/s0012-7094-57-02450-x`.
* F. G. Dressel, *The fundamental solution of the parabolic equation*, Duke Math. J. 7(1) (1940),
  186–203, DOI: `10.1215/s0012-7094-40-00711-6`; *II*, Duke Math. J. 13(1) (1946), 61–70,
  DOI: `10.1215/s0012-7094-46-01307-5`.
-/

noncomputable section

namespace PaperLib.Analysis.ParabolicCauchyRegularity

open Filter MeasureTheory Metric Set Topology
open TauCeti TauCeti.PDE TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace
open PaperLib.Analysis.SpecialFunctions PaperLib.PDE
open scoped BoundedContinuousFunction ContDiff ENNReal InnerProductSpace NNReal

/-! ### Spatial derivatives of weighted coefficients and backward conjugation -/

section WeightedCoefficientDerivatives

/-- Spatial `e_k`-derivative of `euclideanWeightedFirstOrderCoeff` for `ℓ_r = r * log ⟨·⟩`. -/
public def weightedFirstOrderDeriv {d : ℕ} {t₀ t₁ : ℝ} {α : ℝ≥0} (hα : α ≤ 1) (r : ℝ)
    (a : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (da : Fin d → Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (db : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (k i : Fin d) : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ :=
  db k i + ∑ j : Fin d,
    ((da k i j + da k j i) * HolderSpace.compSlabSpaceL (dLogJapaneseBracketHolder hα r j) +
      (a i j + a j i) * HolderSpace.compSlabSpaceL (d2LogJapaneseBracketHolder hα r k j))

/-- Pointwise evaluation formula for `weightedFirstOrderDeriv`. -/
@[simp]
public theorem weightedFirstOrderDeriv_apply {d : ℕ} {t₀ t₁ : ℝ} {α : ℝ≥0} (hα : α ≤ 1) (r : ℝ)
    (a : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (da : Fin d → Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (db : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (k i : Fin d) (p : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) :
    weightedFirstOrderDeriv hα r a da db k i p =
      db k i p + ∑ j : Fin d,
        ((da k i j p + da k j i p) * dLogJapaneseBracket r j (p : ParabolicSpaceTime _).space +
          (a i j p + a j i p) *
            d2LogJapaneseBracket r k j (p : ParabolicSpaceTime _).space) := by
  simp [weightedFirstOrderDeriv]

/-- Spatial `e_k`-derivative of `euclideanWeightedZerothOrderCoeff` (with `c = 0`) for `ℓ_r`. -/
public def weightedZerothOrderDeriv {d : ℕ} {t₀ t₁ : ℝ} {α : ℝ≥0} (hα : α ≤ 1) (r : ℝ)
    (a : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (b : Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (da : Fin d → Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (db : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (k : Fin d) : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ :=
  ∑ i : Fin d, ∑ j : Fin d,
    (da k i j * HolderSpace.compSlabSpaceL
        (d2LogJapaneseBracketHolder hα r i j +
          dLogJapaneseBracketHolder hα r i * dLogJapaneseBracketHolder hα r j) +
      a i j * HolderSpace.compSlabSpaceL
        (d3LogJapaneseBracketHolder hα r k i j +
          d2LogJapaneseBracketHolder hα r k i * dLogJapaneseBracketHolder hα r j +
          dLogJapaneseBracketHolder hα r i * d2LogJapaneseBracketHolder hα r k j)) +
  ∑ i : Fin d,
    (db k i * HolderSpace.compSlabSpaceL (dLogJapaneseBracketHolder hα r i) +
      b i * HolderSpace.compSlabSpaceL (d2LogJapaneseBracketHolder hα r k i))

/-- Pointwise evaluation formula for `weightedZerothOrderDeriv`. -/
@[simp]
public theorem weightedZerothOrderDeriv_apply {d : ℕ} {t₀ t₁ : ℝ} {α : ℝ≥0} (hα : α ≤ 1) (r : ℝ)
    (a : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (b : Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (da : Fin d → Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (db : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (k : Fin d) (p : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) :
    weightedZerothOrderDeriv hα r a b da db k p =
      ∑ i : Fin d, ∑ j : Fin d,
        (da k i j p * (d2LogJapaneseBracket r i j (p : ParabolicSpaceTime _).space +
            dLogJapaneseBracket r i (p : ParabolicSpaceTime _).space *
              dLogJapaneseBracket r j (p : ParabolicSpaceTime _).space) +
          a i j p * (d3LogJapaneseBracket r k i j (p : ParabolicSpaceTime _).space +
            d2LogJapaneseBracket r k i (p : ParabolicSpaceTime _).space *
              dLogJapaneseBracket r j (p : ParabolicSpaceTime _).space +
            dLogJapaneseBracket r i (p : ParabolicSpaceTime _).space *
              d2LogJapaneseBracket r k j (p : ParabolicSpaceTime _).space)) +
      ∑ i : Fin d,
        (db k i p * dLogJapaneseBracket r i (p : ParabolicSpaceTime _).space +
          b i p * d2LogJapaneseBracket r k i (p : ParabolicSpaceTime _).space) := by
  simp [weightedZerothOrderDeriv]

private theorem hasDerivAt_weightedFirstOrderCoeff {d : ℕ} {t₀ t₁ : ℝ} {α : ℝ≥0} (hα : α ≤ 1)
    (r : ℝ)
    (a : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (b : Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (da : Fin d → Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (db : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (hda : ∀ k i j (t : Icc t₀ t₁) (v : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun s : ℝ ↦ a i j (slabMk (v + s • EuclideanSpace.single k 1) t))
        (da k i j (slabMk v t)) 0)
    (hdb : ∀ k i (t : Icc t₀ t₁) (v : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun s : ℝ ↦ b i (slabMk (v + s • EuclideanSpace.single k 1) t))
        (db k i (slabMk v t)) 0)
    (k i : Fin d) (t : Icc t₀ t₁) (v : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt
      (fun s : ℝ ↦ euclideanWeightedFirstOrderCoeff a b (dLogJapaneseBracketHolder hα r) i
        (slabMk (v + s • EuclideanSpace.single k 1) t))
      (weightedFirstOrderDeriv hα r a da db k i (slabMk v t)) 0 := by
  have hfun : (fun s : ℝ ↦ euclideanWeightedFirstOrderCoeff a b (dLogJapaneseBracketHolder hα r) i
      (slabMk (v + s • EuclideanSpace.single k 1) t)) =
      fun s : ℝ ↦ b i (slabMk (v + s • EuclideanSpace.single k 1) t) +
        ∑ j : Fin d, (a i j (slabMk (v + s • EuclideanSpace.single k 1) t) +
          a j i (slabMk (v + s • EuclideanSpace.single k 1) t)) *
          dLogJapaneseBracket r j (v + s • EuclideanSpace.single k 1) :=
    funext fun s ↦ by simp [euclideanWeightedFirstOrderCoeff_apply]
  rw [hfun]
  have hd := (hdb k i t v).add <| HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
    ((hda k i j t v).add (hda k j i t v)).mul (hasDerivAt_dLogJapaneseBracket r k j v)
  refine hd.congr_deriv ?_
  simp only [weightedFirstOrderDeriv_apply, space_slabMk, Pi.add_apply, zero_smul, add_zero]

private theorem hasDerivAt_weightedZerothOrderCoeff {d : ℕ} {t₀ t₁ : ℝ} {α : ℝ≥0} (hα : α ≤ 1)
    (r : ℝ)
    (a : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (b : Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (da : Fin d → Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (db : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (hda : ∀ k i j (t : Icc t₀ t₁) (v : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun s : ℝ ↦ a i j (slabMk (v + s • EuclideanSpace.single k 1) t))
        (da k i j (slabMk v t)) 0)
    (hdb : ∀ k i (t : Icc t₀ t₁) (v : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun s : ℝ ↦ b i (slabMk (v + s • EuclideanSpace.single k 1) t))
        (db k i (slabMk v t)) 0)
    (k : Fin d) (t : Icc t₀ t₁) (v : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt
      (fun s : ℝ ↦ euclideanWeightedZerothOrderCoeff a b 0
        (dLogJapaneseBracketHolder hα r) (d2LogJapaneseBracketHolder hα r)
        (slabMk (v + s • EuclideanSpace.single k 1) t))
      (weightedZerothOrderDeriv hα r a b da db k (slabMk v t)) 0 := by
  have hfun : (fun s : ℝ ↦ euclideanWeightedZerothOrderCoeff a b 0
      (dLogJapaneseBracketHolder hα r) (d2LogJapaneseBracketHolder hα r)
      (slabMk (v + s • EuclideanSpace.single k 1) t)) =
      fun s : ℝ ↦
        (∑ i : Fin d, ∑ j : Fin d, a i j (slabMk (v + s • EuclideanSpace.single k 1) t) *
          (d2LogJapaneseBracket r i j (v + s • EuclideanSpace.single k 1) +
            dLogJapaneseBracket r i (v + s • EuclideanSpace.single k 1) *
              dLogJapaneseBracket r j (v + s • EuclideanSpace.single k 1))) +
        (∑ i : Fin d, b i (slabMk (v + s • EuclideanSpace.single k 1) t) *
          dLogJapaneseBracket r i (v + s • EuclideanSpace.single k 1)) :=
    funext fun s ↦ by simp [euclideanWeightedZerothOrderCoeff_apply]
  rw [hfun]
  have hd := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
        (hda k i j t v).mul ((hasDerivAt_d2LogJapaneseBracket r k i j v).add
          ((hasDerivAt_dLogJapaneseBracket r k i v).mul
            (hasDerivAt_dLogJapaneseBracket r k j v)))).add
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      (hdb k i t v).mul (hasDerivAt_dLogJapaneseBracket r k i v))
  refine hd.congr_deriv ?_
  simp only [weightedZerothOrderDeriv_apply, space_slabMk, Pi.add_apply, Pi.mul_apply,
    zero_smul, add_zero, add_assoc]

end WeightedCoefficientDerivatives

/-! ### General weighted forward and backward parabolic solvers -/

section WeightedParabolicSolvers

/-- Packaged classical `⟨·⟩^r`-weighted forward solution of the linear parabolic equation
`∂_t u = ∑ i j, a i j ∂_i ∂_j u + ∑ i, b i ∂_i u` on `[t₀, t₁] × ℝ^d` with initial datum `g`,
together with its `ParabolicC2HolderSpace α'` spatial first derivatives. -/
public structure WeightedForwardSolution {d : ℕ} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {α α' : ℝ≥0} (hα : α ≤ 1) (hα' : α' ≤ α) (r : ℝ)
    (a : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (b : Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (da : Fin d → Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (db : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) where
  /-- Weighted forward solution `v(x, t) = ⟨x⟩^{-r} u(t, x)`. -/
  v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ ht
  /-- Spatial partial derivatives `∂_k v` of the weighted forward solution. -/
  dv : Fin d → ParabolicC2HolderSpace α' (EuclideanSpace ℝ (Fin d)) ℝ ht
  /-- The weighted solution `v` solves the `⟨·⟩^r`-conjugated homogeneous forward PDE. -/
  v_pde : euclideanParabolicOperatorL hα a
    (euclideanWeightedFirstOrderCoeff a b (dLogJapaneseBracketHolder hα r))
    (euclideanWeightedZerothOrderCoeff a b 0
      (dLogJapaneseBracketHolder hα r) (d2LogJapaneseBracketHolder hα r)) v = 0
  /-- Initial trace `v(x, t₀) = ⟨x⟩^{-r} g(x)` at the left slab endpoint `t₀`. -/
  v_init : ∀ x, v (slabMk x ⟨t₀, left_mem_Icc.2 ht.le⟩) = japaneseBracket x ^ (-r) * g x
  /-- Pointwise identification `dv k = ∂_{e_k} v` on the closed space-time slab. -/
  dv_eq : ∀ k p, dv k p = spatialFDerivL v p (EuclideanSpace.single k 1)
  /-- Differentiated forward parabolic equation satisfied by each spatial derivative `dv k`. -/
  dv_pde : ∀ k p,
    euclideanParabolicOperatorL (hα'.trans hα)
      (fun i j ↦ HolderSpace.inclusionL hα' (a i j))
      (fun i ↦ HolderSpace.inclusionL hα'
        (euclideanWeightedFirstOrderCoeff a b (dLogJapaneseBracketHolder hα r) i))
      (HolderSpace.inclusionL hα'
        (euclideanWeightedZerothOrderCoeff a b 0
          (dLogJapaneseBracketHolder hα r) (d2LogJapaneseBracketHolder hα r))) (dv k) p =
      ∑ i, ∑ j, da k i j p *
          spatialSecondFDerivL v p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ∑ i, weightedFirstOrderDeriv hα r a da db k i p *
          spatialFDerivL v p (EuclideanSpace.single i 1) +
        weightedZerothOrderDeriv hα r a b da db k p * v p

/-- Unweighted forward solution `u(t, x) = ⟨x⟩^r v(x, projIcc t)`. -/
public def WeightedForwardSolution.u {d : ℕ} {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    {α α' : ℝ≥0} {hα : α ≤ 1} {hα' : α' ≤ α} {r : ℝ}
    {a : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
    {b : Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
    {da : Fin d → Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
    {db : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : WeightedForwardSolution ht hα hα' r a b da db g)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  japaneseBracket x ^ r * sol.v (slabMk x (projIcc t₀ t₁ ht.le t))

/-- Pointwise evaluation formula for `WeightedForwardSolution.u`. -/
@[simp]
public theorem WeightedForwardSolution.u_apply {d : ℕ} {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    {α α' : ℝ≥0} {hα : α ≤ 1} {hα' : α' ≤ α} {r : ℝ}
    {a : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
    {b : Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
    {da : Fin d → Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
    {db : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : WeightedForwardSolution ht hα hα' r a b da db g)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sol.u t x = japaneseBracket x ^ r * sol.v (slabMk x (projIcc t₀ t₁ ht.le t)) := by
  simp [WeightedForwardSolution.u]

/-- Initial trace `sol.u t₀ x = g x` of the unweighted weighted-forward solution. -/
public theorem WeightedForwardSolution.u_init {d : ℕ} {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    {α α' : ℝ≥0} {hα : α ≤ 1} {hα' : α' ≤ α} {r : ℝ}
    {a : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
    {b : Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
    {da : Fin d → Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
    {db : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : WeightedForwardSolution ht hα hα' r a b da db g)
    (x : EuclideanSpace ℝ (Fin d)) :
    sol.u t₀ x = g x := by
  rw [WeightedForwardSolution.u, projIcc_of_mem ht.le (left_mem_Icc.2 ht.le), sol.v_init,
    ← mul_assoc, ← Real.rpow_add (japaneseBracket_pos x), add_neg_cancel, Real.rpow_zero, one_mul]

/-- The unweighted forward solution `sol.u` solves the non-divergence linear parabolic equation
`∂_t u = ∑ i j, a i j ∂_i ∂_j u + ∑ i, b i ∂_i u` on `[t₀, t₁] × ℝ^d`. -/
public theorem WeightedForwardSolution.u_pde {d : ℕ} {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    {α α' : ℝ≥0} {hα : α ≤ 1} {hα' : α' ≤ α} {r : ℝ}
    {a : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
    {b : Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
    {da : Fin d → Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
    {db : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : WeightedForwardSolution ht hα hα' r a b da db g)
    (t : Icc t₀ t₁) (x : EuclideanSpace ℝ (Fin d)) :
    derivWithin (fun s ↦ sol.u s x) (Icc t₀ t₁) t =
      ∑ i, ∑ j, a i j (slabMk x t) *
          fderiv ℝ (fderiv ℝ (sol.u t)) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ∑ i, b i (slabMk x t) * fderiv ℝ (sol.u t) x (EuclideanSpace.single i 1) := by
  have hconj := exp_mul_euclideanParabolicOperatorL_eq
    (a := a) (b := b) (c := 0)
    (dℓ := dLogJapaneseBracketHolder hα r) (d2ℓ := d2LogJapaneseBracketHolder hα r) hα
    ((contDiff_logJapaneseBracket r).of_le (by simp))
    (fun i w ↦ by simp [fderiv_logJapaneseBracket_single])
    (fun i j w ↦ by simp [fderiv_fderiv_logJapaneseBracket_single])
    sol.v (u := fun w s ↦ sol.u s w)
    (fun w s ↦ by
      rw [WeightedForwardSolution.u, projIcc_val, exp_logJapaneseBracket, japaneseBracket_apply])
    x t
  rw [sol.v_pde, HolderSpace.zero_apply, mul_zero] at hconj
  have h0 := sub_eq_zero.mp hconj.symm
  simp only [zero_mul, add_zero] at h0
  exact h0

/-- Nonnegativity `0 ≤ sol.u t x` on `[t₀, t₁] × ℝ^d` for nonnegative initial data `g` and
positive-semidefinite principal symbol `a`. -/
public theorem WeightedForwardSolution.u_nonneg {d : ℕ} {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    {α α' : ℝ≥0} {hα : α ≤ 1} {hα' : α' ≤ α} {r : ℝ}
    {a : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
    {b : Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
    {da : Fin d → Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
    {db : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : WeightedForwardSolution ht hα hα' r a b da db g)
    (ha_nonneg : ∀ (p : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) (ξ : EuclideanSpace ℝ (Fin d)),
      0 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
    (hg0 : ∀ x, 0 ≤ g x)
    {t : ℝ} (htmem : t ∈ Icc t₀ t₁) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ sol.u t x := by
  let b_w := euclideanWeightedFirstOrderCoeff a b (dLogJapaneseBracketHolder hα r)
  let c_w := euclideanWeightedZerothOrderCoeff a b 0
    (dLogJapaneseBracketHolder hα r) (d2LogJapaneseBracketHolder hα r)
  have hneg := le_exp_mul_mul_add_mul_of_euclideanParabolicOperatorL_le (b := b_w) (c := c_w)
    hα ha_nonneg (γ := ‖c_w‖)
    (fun q ↦ (le_abs_self _).trans (HolderSpace.norm_apply_le c_w q))
    (norm_nonneg c_w) le_rfl le_rfl (-sol.v)
    (fun q ↦ by
      have h0 : euclideanParabolicOperatorL hα a b_w c_w (-sol.v) q = 0 := by
        rw [map_neg, HolderSpace.neg_apply, sol.v_pde, HolderSpace.zero_apply, neg_zero]
      exact h0.le)
    (fun z ↦ by
      rw [ParabolicC2HolderSpace.neg_apply, sol.v_init]
      exact neg_nonpos.mpr (mul_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg z) _) (hg0 z)))
    (slabMk x ⟨t, htmem⟩)
  rw [ParabolicC2HolderSpace.neg_apply, zero_add, mul_zero, mul_zero, neg_nonpos] at hneg
  rw [WeightedForwardSolution.u, projIcc_of_mem ht.le htmem]
  exact mul_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg x) _) hneg

/-- Construct a classical `⟨·⟩^r`-weighted forward parabolic solution in `ParabolicC2HolderSpace α`
with `ParabolicC2HolderSpace α'` spatial first derivatives (`0 < α' < α < 1`) for uniformly
elliptic `HolderSpace α` coefficients `(a, b)` with spatial derivatives `(da, db)` and smooth
compactly supported initial datum `g ∈ C_c^∞`. -/
public theorem exists_weightedForwardSolution {d : ℕ} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {α α' : ℝ≥0} (hα'_pos : 0 < α') (hα'α : α' < α) (hα1 : α < 1) (r : ℝ)
    (a : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (b : Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (da : Fin d → Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (db : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    {lam : ℝ} (hlam : 0 < lam)
    (ha_low : ∀ (p : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) (ξ : EuclideanSpace ℝ (Fin d)),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
    (hda : ∀ k i j (t : Icc t₀ t₁) (x : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun s : ℝ ↦ a i j (slabMk (x + s • EuclideanSpace.single k 1) t))
        (da k i j (slabMk x t)) 0)
    (hdb : ∀ k i (t : Icc t₀ t₁) (x : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun s : ℝ ↦ b i (slabMk (x + s • EuclideanSpace.single k 1) t))
        (db k i (slabMk x t)) 0)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ ∞ g) (hsupp : HasCompactSupport g) :
    Nonempty (WeightedForwardSolution ht hα1.le hα'α.le r a b da db g) := by
  have hα_pos : 0 < α := hα'_pos.trans hα'α
  let b_w := euclideanWeightedFirstOrderCoeff a b (dLogJapaneseBracketHolder hα1.le r)
  let c_w := euclideanWeightedZerothOrderCoeff a b 0
    (dLogJapaneseBracketHolder hα1.le r) (d2LogJapaneseBracketHolder hα1.le r)
  let g_w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ japaneseBracket x ^ (-r) * g x
  have hg_w_cd : ContDiff ℝ ∞ g_w := by
    have hpow : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦ japaneseBracket x ^ (-r)) := by
      have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ japaneseBracket x ^ (-r)) =
          fun x ↦ Real.exp (logJapaneseBracket (-r) x) :=
        funext fun x ↦ by rw [exp_logJapaneseBracket, japaneseBracket_apply]
      rw [heq]
      exact (contDiff_logJapaneseBracket (-r)).exp
    exact hpow.mul hg
  have hg_w_supp : HasCompactSupport g_w := hsupp.mul_left
  let g_w_ck : CkHolderSpace 2 α (EuclideanSpace ℝ (Fin d)) ℝ :=
    ckHolderSpaceOfCompactSupport hα1.le (hg_w_cd.of_le (by norm_num)) hg_w_supp
  let v := (euclideanCauchyDataCLE ht hα_pos hα1 a b_w c_w hlam ha_low).symm (0, g_w_ck)
  have hv_eq := (euclideanCauchyDataCLE_symm_eq_iff (ht := ht) (hα := hα_pos)
    (hα1 := hα1) a b_w c_w hlam ha_low 0 g_w_ck v).mp rfl
  have hv_init : ∀ x, v (slabMk x ⟨t₀, left_mem_Icc.2 ht.le⟩) = g_w x := fun x ↦ by
    have hx := congrArg (fun f : CkHolderSpace 2 α _ ℝ ↦ f x) hv_eq.right
    simpa [g_w_ck] using hx
  have hdv_ex : ∀ k : Fin d, ∃ w : ParabolicC2HolderSpace α' (EuclideanSpace ℝ (Fin d)) ℝ ht,
      (∀ p, w p = spatialFDerivL v p (EuclideanSpace.single k 1)) ∧
      (∀ p, euclideanParabolicOperatorL (hα'α.le.trans hα1.le)
          (fun i j ↦ HolderSpace.inclusionL hα'α.le (a i j))
          (fun i ↦ HolderSpace.inclusionL hα'α.le (b_w i))
          (HolderSpace.inclusionL hα'α.le c_w) w p =
        ∑ i, ∑ j, da k i j p *
            spatialSecondFDerivL v p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          ∑ i, weightedFirstOrderDeriv hα1.le r a da db k i p *
            spatialFDerivL v p (EuclideanSpace.single i 1) +
          weightedZerothOrderDeriv hα1.le r a b da db k p * v p) := fun k ↦ by
    obtain ⟨w, hw1, hw2, -⟩ := exists_spatialPartial_forward hα'_pos hα'α hα1.le
      a b_w c_w hlam ha_low k
      (da k) (weightedFirstOrderDeriv hα1.le r a da db k)
      (weightedZerothOrderDeriv hα1.le r a b da db k)
      (hda k)
      (hasDerivAt_weightedFirstOrderCoeff hα1.le r a b da db hda hdb k)
      (hasDerivAt_weightedZerothOrderCoeff hα1.le r a b da db hda hdb k)
      (hg_w_cd.of_le (by norm_num)) hg_w_supp v hv_eq.left hv_init
    exact ⟨w, hw1, hw2⟩
  choose dv hdv_eq hdv_pde using hdv_ex
  exact ⟨⟨v, dv, hv_eq.left, hv_init, hdv_eq, hdv_pde⟩⟩

/-- Packaged classical `⟨·⟩^r`-weighted backward solution `ψ(t, x) = ⟨x⟩^r v(x, t)` of
`∂_t ψ + ∑ i j, a i j ∂_i ∂_j ψ + ∑ i, b i ∂_i ψ = 0` on `[t₀, t₁] × ℝ^d` with terminal datum
`ψ(t₁, x) = ⟨x⟩^r F(x)`, together with its `ParabolicC2HolderSpace α'` spatial derivatives. -/
public structure WeightedBackwardSolution {d : ℕ} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {α α' : ℝ≥0} (hα : α ≤ 1) (hα' : α' ≤ α) (r : ℝ)
    (a : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (b : Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (da : Fin d → Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (db : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) where
  /-- Weighted backward solution `v(x, t) = ⟨x⟩^{-r} ψ(t, x)`. -/
  v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ ht
  /-- Spatial partial derivatives `∂_k v` of the weighted backward solution. -/
  dv : Fin d → ParabolicC2HolderSpace α' (EuclideanSpace ℝ (Fin d)) ℝ ht
  /-- The weighted solution `v` solves the `⟨·⟩^r`-conjugated homogeneous backward PDE. -/
  v_pde : euclideanBackwardParabolicOperatorL hα a
    (euclideanWeightedFirstOrderCoeff a b (dLogJapaneseBracketHolder hα r))
    (euclideanWeightedZerothOrderCoeff a b 0
      (dLogJapaneseBracketHolder hα r) (d2LogJapaneseBracketHolder hα r)) v = 0
  /-- Terminal trace `v(x, t₁) = F(x)` at the right slab endpoint `t₁`. -/
  v_term : ∀ x, v (slabMk x ⟨t₁, right_mem_Icc.2 ht.le⟩) = F x
  /-- Pointwise identification `dv k = ∂_{e_k} v` on the closed space-time slab. -/
  dv_eq : ∀ k p, dv k p = spatialFDerivL v p (EuclideanSpace.single k 1)
  /-- Differentiated backward parabolic equation satisfied by each spatial derivative `dv k`. -/
  dv_pde : ∀ k p,
    euclideanBackwardParabolicOperatorL (hα'.trans hα)
      (fun i j ↦ HolderSpace.inclusionL hα' (a i j))
      (fun i ↦ HolderSpace.inclusionL hα'
        (euclideanWeightedFirstOrderCoeff a b (dLogJapaneseBracketHolder hα r) i))
      (HolderSpace.inclusionL hα'
        (euclideanWeightedZerothOrderCoeff a b 0
          (dLogJapaneseBracketHolder hα r) (d2LogJapaneseBracketHolder hα r))) (dv k) p +
      (∑ i, ∑ j, da k i j p *
          spatialSecondFDerivL v p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ∑ i, weightedFirstOrderDeriv hα r a da db k i p *
          spatialFDerivL v p (EuclideanSpace.single i 1) +
        weightedZerothOrderDeriv hα r a b da db k p * v p) = 0

/-- Unweighted backward solution `ψ(t, x) = ⟨x⟩^r v(x, projIcc t)`. -/
public def WeightedBackwardSolution.psi {d : ℕ} {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    {α α' : ℝ≥0} {hα : α ≤ 1} {hα' : α' ≤ α} {r : ℝ}
    {a : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
    {b : Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
    {da : Fin d → Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
    {db : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : WeightedBackwardSolution ht hα hα' r a b da db F)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  japaneseBracket x ^ r * sol.v (slabMk x (projIcc t₀ t₁ ht.le t))

/-- Pointwise evaluation formula for `WeightedBackwardSolution.psi`. -/
@[simp]
public theorem WeightedBackwardSolution.psi_apply {d : ℕ} {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    {α α' : ℝ≥0} {hα : α ≤ 1} {hα' : α' ≤ α} {r : ℝ}
    {a : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
    {b : Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
    {da : Fin d → Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
    {db : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : WeightedBackwardSolution ht hα hα' r a b da db F)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sol.psi t x = japaneseBracket x ^ r * sol.v (slabMk x (projIcc t₀ t₁ ht.le t)) := by
  simp [WeightedBackwardSolution.psi]

/-- Terminal trace `sol.psi t₁ x = ⟨x⟩^r F(x)` of the unweighted backward solution. -/
public theorem WeightedBackwardSolution.psi_term {d : ℕ} {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    {α α' : ℝ≥0} {hα : α ≤ 1} {hα' : α' ≤ α} {r : ℝ}
    {a : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
    {b : Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
    {da : Fin d → Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
    {db : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : WeightedBackwardSolution ht hα hα' r a b da db F)
    (x : EuclideanSpace ℝ (Fin d)) :
    sol.psi t₁ x = japaneseBracket x ^ r * F x := by
  rw [WeightedBackwardSolution.psi, projIcc_of_mem ht.le (right_mem_Icc.2 ht.le), sol.v_term]

/-- The unweighted backward solution `sol.psi` solves the non-divergence backward linear parabolic
equation `∂_t ψ + ∑ i j, a i j ∂_i ∂_j ψ + ∑ i, b i ∂_i ψ = 0` on `[t₀, t₁] × ℝ^d`. -/
public theorem WeightedBackwardSolution.psi_pde {d : ℕ} {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    {α α' : ℝ≥0} {hα : α ≤ 1} {hα' : α' ≤ α} {r : ℝ}
    {a : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
    {b : Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
    {da : Fin d → Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
    {db : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : WeightedBackwardSolution ht hα hα' r a b da db F)
    (t : Icc t₀ t₁) (x : EuclideanSpace ℝ (Fin d)) :
    derivWithin (fun s ↦ sol.psi s x) (Icc t₀ t₁) t +
      (∑ i, ∑ j, a i j (slabMk x t) *
          fderiv ℝ (fderiv ℝ (sol.psi t)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ∑ i, b i (slabMk x t) * fderiv ℝ (sol.psi t) x (EuclideanSpace.single i 1)) = 0 := by
  have hconj := exp_mul_euclideanBackwardParabolicOperatorL_eq
    (a := a) (b := b) (c := 0) hα
    ((contDiff_logJapaneseBracket r).of_le (by simp))
    (dℓ := dLogJapaneseBracketHolder hα r) (d2ℓ := d2LogJapaneseBracketHolder hα r)
    (fun i w ↦ by simp [fderiv_logJapaneseBracket_single])
    (fun i j w ↦ by simp [fderiv_fderiv_logJapaneseBracket_single])
    sol.v (u := fun w s ↦ sol.psi s w)
    (fun w s ↦ by
      rw [WeightedBackwardSolution.psi, projIcc_val, exp_logJapaneseBracket, japaneseBracket_apply])
    x t
  rw [sol.v_pde, HolderSpace.zero_apply, mul_zero] at hconj
  simp only [zero_mul, add_zero] at hconj
  exact hconj.symm

/-- Construct a classical `⟨·⟩^r`-weighted backward parabolic solution in `ParabolicC2HolderSpace α`
with `ParabolicC2HolderSpace α'` spatial first derivatives (`0 < α' < α < 1`) for uniformly
elliptic `HolderSpace α` coefficients `(a, b)` with spatial derivatives `(da, db)` and smooth
compactly supported terminal datum `F ∈ C_c^∞`. -/
public theorem exists_weightedBackwardSolution {d : ℕ} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {α α' : ℝ≥0} (hα'_pos : 0 < α') (hα'α : α' < α) (hα1 : α < 1) (r : ℝ)
    (a : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (b : Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (da : Fin d → Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (db : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    {lam : ℝ} (hlam : 0 < lam)
    (ha_low : ∀ (p : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) (ξ : EuclideanSpace ℝ (Fin d)),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
    (hda : ∀ k i j (t : Icc t₀ t₁) (x : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun s : ℝ ↦ a i j (slabMk (x + s • EuclideanSpace.single k 1) t))
        (da k i j (slabMk x t)) 0)
    (hdb : ∀ k i (t : Icc t₀ t₁) (x : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun s : ℝ ↦ b i (slabMk (x + s • EuclideanSpace.single k 1) t))
        (db k i (slabMk x t)) 0)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ ∞ F) (hsupp : HasCompactSupport F) :
    Nonempty (WeightedBackwardSolution ht hα1.le hα'α.le r a b da db F) := by
  have hα_pos : 0 < α := hα'_pos.trans hα'α
  let b_w := euclideanWeightedFirstOrderCoeff a b (dLogJapaneseBracketHolder hα1.le r)
  let c_w := euclideanWeightedZerothOrderCoeff a b 0
    (dLogJapaneseBracketHolder hα1.le r) (d2LogJapaneseBracketHolder hα1.le r)
  let F_ck : CkHolderSpace 2 α (EuclideanSpace ℝ (Fin d)) ℝ :=
    ckHolderSpaceOfCompactSupport hα1.le (hF.of_le (by norm_num)) hsupp
  let v := (euclideanSlabTerminalDataCLE ht hα_pos hα1 a b_w c_w hlam ha_low).symm (0, F_ck)
  have hv_eq := (euclideanSlabTerminalDataCLE_symm_eq_iff (ht := ht) (hα := hα_pos)
    (hα1 := hα1) a b_w c_w hlam ha_low 0 F_ck v).mp rfl
  have hv_term : ∀ x, v (slabMk x ⟨t₁, right_mem_Icc.2 ht.le⟩) = F x := fun x ↦ by
    have hx := congrArg (fun f : CkHolderSpace 2 α _ ℝ ↦ f x) hv_eq.right
    simpa [F_ck] using hx
  have hdv_ex : ∀ k : Fin d, ∃ w : ParabolicC2HolderSpace α' (EuclideanSpace ℝ (Fin d)) ℝ ht,
      (∀ p, w p = spatialFDerivL v p (EuclideanSpace.single k 1)) ∧
      (∀ p, euclideanBackwardParabolicOperatorL (hα'α.le.trans hα1.le)
          (fun i j ↦ HolderSpace.inclusionL hα'α.le (a i j))
          (fun i ↦ HolderSpace.inclusionL hα'α.le (b_w i))
          (HolderSpace.inclusionL hα'α.le c_w) w p +
        (∑ i, ∑ j, da k i j p *
            spatialSecondFDerivL v p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          ∑ i, weightedFirstOrderDeriv hα1.le r a da db k i p *
            spatialFDerivL v p (EuclideanSpace.single i 1) +
          weightedZerothOrderDeriv hα1.le r a b da db k p * v p) = 0) := fun k ↦ by
    obtain ⟨w, hw1, hw2, -⟩ := exists_spatialPartial_backward hα'_pos hα'α hα1.le
      a b_w c_w hlam ha_low k
      (da k) (weightedFirstOrderDeriv hα1.le r a da db k)
      (weightedZerothOrderDeriv hα1.le r a b da db k)
      (hda k)
      (hasDerivAt_weightedFirstOrderCoeff hα1.le r a b da db hda hdb k)
      (hasDerivAt_weightedZerothOrderCoeff hα1.le r a b da db hda hdb k)
      (hF.of_le (by norm_num)) hsupp v hv_eq.left hv_term
    exact ⟨w, hw1, hw2⟩
  choose dv hdv_eq hdv_pde using hdv_ex
  exact ⟨⟨v, dv, hv_eq.left, hv_term, hdv_eq, hdv_pde⟩⟩

private theorem exists_weighted_solver_nonvacuous {d : ℕ} (r : ℝ) :
    Nonempty (WeightedForwardSolution (d := d) (t₀ := (0 : ℝ)) (t₁ := (1 : ℝ)) zero_lt_one
      (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
      (NNReal.coe_le_coe.mp (by push_cast; norm_num) : (1 / 4 : ℝ≥0) ≤ 1 / 2) r
      (fun i j ↦ HolderSpace.const ((1 : Matrix (Fin d) (Fin d) ℝ) i j)) 0 0 0
      (mollifierBump d one_pos)) ∧
    Nonempty (WeightedBackwardSolution (d := d) (t₀ := (0 : ℝ)) (t₁ := (1 : ℝ)) zero_lt_one
      (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
      (NNReal.coe_le_coe.mp (by push_cast; norm_num) : (1 / 4 : ℝ≥0) ≤ 1 / 2) r
      (fun i j ↦ HolderSpace.const ((1 : Matrix (Fin d) (Fin d) ℝ) i j)) 0 0 0
      (mollifierBump d one_pos)) ∧
    (mollifierBump d one_pos) 0 = 1 := by
  let a : Fin d → Fin d → HolderSpace (1 / 2 : ℝ≥0)
      (slab (E := EuclideanSpace ℝ (Fin d)) (0 : ℝ) 1) ℝ :=
    fun i j ↦ HolderSpace.const ((1 : Matrix (Fin d) (Fin d) ℝ) i j)
  have ha_low : ∀ (p : slab (E := EuclideanSpace ℝ (Fin d)) (0 : ℝ) 1)
      (ξ : EuclideanSpace ℝ (Fin d)),
      1 * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ := fun p ξ ↦ by
    have hmat : (Matrix.of fun i j ↦ a i j p) = (1 : Matrix (Fin d) (Fin d) ℝ) := by
      ext i j; simp [a]
    rw [hmat, EuclideanSpace.WithLpInterop.toQuadraticForm'_eq_inner_toEuclideanLin]
    simp
  have hda : ∀ (k i j : Fin d) (t : Icc (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun s : ℝ ↦ a i j (slabMk (x + s • EuclideanSpace.single k 1) t))
        ((0 : Fin d → Fin d → Fin d →
          HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin d)) (0 : ℝ) 1) ℝ)
          k i j (slabMk x t)) 0 := fun k i j t x ↦ by
    simpa [a] using hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin d) (Fin d) ℝ) i j)
  have hdb : ∀ (k i : Fin d) (t : Icc (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun s : ℝ ↦
        (0 : Fin d →
          HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin d)) (0 : ℝ) 1) ℝ)
          i (slabMk (x + s • EuclideanSpace.single k 1) t))
        ((0 : Fin d → Fin d →
          HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin d)) (0 : ℝ) 1) ℝ)
          k i (slabMk x t)) 0 := fun k i t x ↦ by
    simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  refine ⟨exists_weightedForwardSolution zero_lt_one
      (NNReal.coe_lt_coe.mp (by push_cast; norm_num) : (0 : ℝ≥0) < 1 / 4)
      (NNReal.coe_lt_coe.mp (by push_cast; norm_num) : (1 / 4 : ℝ≥0) < 1 / 2)
      (NNReal.coe_lt_coe.mp (by push_cast; norm_num) : (1 / 2 : ℝ≥0) < 1)
      r a 0 0 0 one_pos ha_low hda hdb
      (mollifierBump d one_pos).contDiff (mollifierBump d one_pos).hasCompactSupport,
    exists_weightedBackwardSolution zero_lt_one
      (NNReal.coe_lt_coe.mp (by push_cast; norm_num) : (0 : ℝ≥0) < 1 / 4)
      (NNReal.coe_lt_coe.mp (by push_cast; norm_num) : (1 / 4 : ℝ≥0) < 1 / 2)
      (NNReal.coe_lt_coe.mp (by push_cast; norm_num) : (1 / 2 : ℝ≥0) < 1)
      r a 0 0 0 one_pos ha_low hda hdb
      (mollifierBump d one_pos).contDiff (mollifierBump d one_pos).hasCompactSupport,
    (mollifierBump d one_pos).one_of_mem_closedBall
      (by simp)⟩

end WeightedParabolicSolvers

/-! ### Mollified divergence-form parabolic solver corollaries -/

section MollifiedDivergenceCorollaries

private lemma mollifiedCoeffs_quadraticForm_ge {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε} {t₀ t₁ : ℝ}
    (hyK : ∀ t ∈ Icc t₀ t₁, y t ∈ K)
    (coeffs : MollifiedParabolicCoeffs (1 / 2 : ℝ≥0) (mollifierBump d hε) A y t₀ t₁)
    (p : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) (ξ : EuclideanSpace ℝ (Fin d)) :
    lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ coeffs.a i j p).toQuadraticForm' ξ := by
  have heq : (Matrix.of fun i j ↦ coeffs.a i j p) =
      mollifyDiffusion (mollifierBump d hε) (A (y (slabTime p)))
        (p : ParabolicSpaceTime _).space := by
    ext i j
    rw [Matrix.of_apply, mollifyDiffusion_apply, ← coeffs.a_eq, slabMk_space_slabTime]
  rw [heq, EuclideanSpace.WithLpInterop.toQuadraticForm'_eq_inner_toEuclideanLin]
  exact (hB.mollifyDiffusion_elliptic (mollifierBump d hε) (hyK _ (slabTime p).property) _ ξ).1

/-- Packaged classical rapidly decaying (`⟨·⟩^{-(d+3)}`) forward solution of
`∂_t u = div(A_ε ∇u)` on `[t₀, t₁] × ℝ^d` with initial datum `g ∈ C_c^∞`, together with its
`ParabolicC2HolderSpace (1 / 4 : ℝ≥0)` spatial first derivatives. -/
public structure DecayingForwardSolution {d m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin m)) {ε : ℝ} (hε : 0 < ε)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (g : EuclideanSpace ℝ (Fin d) → ℝ) where
  /-- Mollified parabolic coefficients on `[t₀, t₁]`. -/
  coeffs : MollifiedParabolicCoeffs (1 / 2 : ℝ≥0) (mollifierBump d hε) A y t₀ t₁
  /-- Underlying `⟨·⟩^{-(d+3)}`-weighted classical forward parabolic solution. -/
  toWeighted : WeightedForwardSolution ht (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
    (NNReal.coe_le_coe.mp (by push_cast; norm_num) : (1 / 4 : ℝ≥0) ≤ 1 / 2)
    (-((d : ℝ) + 3)) coeffs.a coeffs.b coeffs.da coeffs.db g

/-- Weighted forward solution `v(x, t) = ⟨x⟩^{d+3} u(t, x)` in
`ParabolicC2HolderSpace (1 / 2 : ℝ≥0)`. -/
public def DecayingForwardSolution.v {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : DecayingForwardSolution A y hε ht g) :
    ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin d)) ℝ ht :=
  sol.toWeighted.v

/-- Spatial partial derivatives `∂_k v` in `ParabolicC2HolderSpace (1 / 4 : ℝ≥0)`. -/
public def DecayingForwardSolution.dv {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : DecayingForwardSolution A y hε ht g) :
    Fin d → ParabolicC2HolderSpace (1 / 4 : ℝ≥0) (EuclideanSpace ℝ (Fin d)) ℝ ht :=
  sol.toWeighted.dv

/-- The weighted solution `sol.v` solves the `⟨·⟩^{-(d+3)}`-conjugated homogeneous forward PDE. -/
public theorem DecayingForwardSolution.v_pde {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : DecayingForwardSolution A y hε ht g) :
    euclideanParabolicOperatorL (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
      sol.coeffs.a
      (euclideanWeightedFirstOrderCoeff sol.coeffs.a sol.coeffs.b
        (dLogJapaneseBracketHolder (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) (-((d : ℝ) + 3))))
      (euclideanWeightedZerothOrderCoeff sol.coeffs.a sol.coeffs.b 0
        (dLogJapaneseBracketHolder (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) (-((d : ℝ) + 3)))
        (d2LogJapaneseBracketHolder (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) (-((d : ℝ) + 3))))
      sol.v = 0 := by
  exact sol.toWeighted.v_pde

/-- Initial trace `sol.v (x, t₀) = ⟨x⟩^{d+3} g(x)` at the left slab endpoint `t₀`. -/
public theorem DecayingForwardSolution.v_init {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : DecayingForwardSolution A y hε ht g) :
    ∀ x, sol.v (slabMk x ⟨t₀, left_mem_Icc.2 ht.le⟩) =
      japaneseBracket x ^ ((d : ℝ) + 3) * g x := fun x ↦ by
  simpa only [DecayingForwardSolution.v, neg_neg] using sol.toWeighted.v_init x

/-- Pointwise identification `sol.dv k = ∂_{e_k} sol.v` on the closed space-time slab. -/
public theorem DecayingForwardSolution.dv_eq {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : DecayingForwardSolution A y hε ht g) :
    ∀ k p, sol.dv k p = spatialFDerivL sol.v p (EuclideanSpace.single k 1) := by
  exact sol.toWeighted.dv_eq

/-- Differentiated forward parabolic equation satisfied by each spatial derivative `sol.dv k`. -/
public theorem DecayingForwardSolution.dv_pde {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : DecayingForwardSolution A y hε ht g) :
    ∀ k p,
      euclideanParabolicOperatorL
        (NNReal.coe_le_coe.mp (by push_cast; norm_num) : (1 / 4 : ℝ≥0) ≤ 1)
        (fun i j ↦ HolderSpace.inclusionL
          (NNReal.coe_le_coe.mp (by push_cast; norm_num) : (1 / 4 : ℝ≥0) ≤ 1 / 2)
          (sol.coeffs.a i j))
        (fun i ↦ HolderSpace.inclusionL
          (NNReal.coe_le_coe.mp (by push_cast; norm_num) : (1 / 4 : ℝ≥0) ≤ 1 / 2)
          (euclideanWeightedFirstOrderCoeff sol.coeffs.a sol.coeffs.b
            (dLogJapaneseBracketHolder (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) (-((d : ℝ) + 3))) i))
        (HolderSpace.inclusionL
          (NNReal.coe_le_coe.mp (by push_cast; norm_num) : (1 / 4 : ℝ≥0) ≤ 1 / 2)
          (euclideanWeightedZerothOrderCoeff sol.coeffs.a sol.coeffs.b 0
            (dLogJapaneseBracketHolder (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) (-((d : ℝ) + 3)))
            (d2LogJapaneseBracketHolder (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
              (-((d : ℝ) + 3))))) (sol.dv k) p =
        ∑ i, ∑ j, sol.coeffs.da k i j p *
            spatialSecondFDerivL sol.v p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          ∑ i, weightedFirstOrderDeriv (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) (-((d : ℝ) + 3))
            sol.coeffs.a sol.coeffs.da sol.coeffs.db k i p *
            spatialFDerivL sol.v p (EuclideanSpace.single i 1) +
          weightedZerothOrderDeriv (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) (-((d : ℝ) + 3))
            sol.coeffs.a sol.coeffs.b sol.coeffs.da sol.coeffs.db k p * sol.v p := by
  exact sol.toWeighted.dv_pde

/-- Unweighted rapidly decaying solution `u(t, x) = ⟨x⟩^{-(d+3)} v(x, t)`. -/
public def DecayingForwardSolution.u {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : DecayingForwardSolution A y hε ht g) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sol.toWeighted.u t x

/-- Pointwise evaluation formula for `DecayingForwardSolution.u`. -/
@[simp]
public theorem DecayingForwardSolution.u_apply {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : DecayingForwardSolution A y hε ht g) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sol.u t x =
      japaneseBracket x ^ (-((d : ℝ) + 3)) * sol.v (slabMk x (projIcc t₀ t₁ ht.le t)) := by
  simpa only [DecayingForwardSolution.u, DecayingForwardSolution.v] using
    sol.toWeighted.u_apply t x

/-- Initial trace `sol.u t₀ x = g x` of the unweighted decaying forward solution. -/
public theorem DecayingForwardSolution.u_init {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : DecayingForwardSolution A y hε ht g) (x : EuclideanSpace ℝ (Fin d)) :
    sol.u t₀ x = g x := by
  exact sol.toWeighted.u_init x

/-- The unweighted forward solution `sol.u` solves the non-divergence expansion of
`∂_t u = div(A_ε ∇u)` on `[t₀, t₁] × ℝ^d`. -/
public theorem DecayingForwardSolution.u_pde {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : DecayingForwardSolution A y hε ht g) (t : Icc t₀ t₁)
    (x : EuclideanSpace ℝ (Fin d)) :
    derivWithin (fun s ↦ sol.u s x) (Icc t₀ t₁) t =
      ∑ i, ∑ j, mollifyDiffusionEntry (mollifierBump d hε) (A (y t)) i j x *
          fderiv ℝ (fderiv ℝ (sol.u t)) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ∑ j, (∑ i, fderiv ℝ (mollifyDiffusionEntry (mollifierBump d hε) (A (y t)) i j) x
            (EuclideanSpace.single i 1)) *
          fderiv ℝ (sol.u t) x (EuclideanSpace.single j 1) := by
  have hu : sol.u = sol.toWeighted.u := funext fun _ ↦ funext fun _ ↦ rfl
  rw [hu]
  simpa only [sol.coeffs.a_eq, sol.coeffs.b_eq] using sol.toWeighted.u_pde t x

/-- Nonnegativity `0 ≤ sol.u t x` on `[t₀, t₁] × ℝ^d` for nonnegative initial data `g` when `y`
stays in `K`. -/
public theorem DecayingForwardSolution.u_nonneg {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} (hyK : ∀ t ∈ Icc t₀ t₁, y t ∈ K)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg0 : ∀ x, 0 ≤ g x)
    (sol : DecayingForwardSolution A y hε ht g)
    {t : ℝ} (htmem : t ∈ Icc t₀ t₁) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ sol.u t x := by
  exact sol.toWeighted.u_nonneg
    (fun p ξ ↦ le_trans (mul_nonneg hB.lam_pos.le (sq_nonneg ‖ξ‖))
      (mollifiedCoeffs_quadraticForm_ge hB hyK sol.coeffs p ξ))
    hg0 htmem x

/-- Construct a classical rapidly decaying (`⟨·⟩^{-(d+3)}`) forward solution of
`∂_t u = div(A_ε ∇u)` on `[t₀, t₁] × ℝ^d` for any `g ∈ C_c^∞` and `L_y`-Lipschitz
`y : [t₀, t₁] → K`. -/
public theorem exists_decayingForwardSolution {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A) (hU_open : IsOpen U)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) {y : ℝ → EuclideanSpace ℝ (Fin m)} {L_y : ℝ} (hLy0 : 0 ≤ L_y)
    (hyK : ∀ t ∈ Icc t₀ t₁, y t ∈ K)
    (hyLip : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ‖y t - y s‖ ≤ L_y * |t - s|)
    {ε : ℝ} (hε : 0 < ε)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ ∞ g) (hsupp : HasCompactSupport g) :
    Nonempty (DecayingForwardSolution A y hε ht g) := by
  obtain ⟨coeffs⟩ := exists_mollifiedParabolicCoeffs (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
    hB hU_open hLy0 hyK hyLip (mollifierBump d hε)
  obtain ⟨sol⟩ := exists_weightedForwardSolution ht
    (NNReal.coe_lt_coe.mp (by push_cast; norm_num) : (0 : ℝ≥0) < 1 / 4)
    (NNReal.coe_lt_coe.mp (by push_cast; norm_num) : (1 / 4 : ℝ≥0) < 1 / 2)
    (NNReal.coe_lt_coe.mp (by push_cast; norm_num) : (1 / 2 : ℝ≥0) < 1)
    (-((d : ℝ) + 3)) coeffs.a coeffs.b coeffs.da coeffs.db hB.lam_pos
    (mollifiedCoeffs_quadraticForm_ge hB hyK coeffs) coeffs.hasDeriv_a coeffs.hasDeriv_b hg hsupp
  exact ⟨⟨coeffs, sol⟩⟩

/-- Packaged classical `⟨·⟩`-growing backward solution `ψ(t, x) = ⟨x⟩ ψ̃(x, t)` of
`∂_t ψ + div(A_ε ∇ψ) = 0` on `[t₀, t₁] × ℝ^d` with terminal datum `ψ(t₁, x) = ⟨x⟩ F(x)`
(`F ∈ C_c^∞`), together with the `ParabolicC2HolderSpace (1 / 4 : ℝ≥0)` spatial derivatives
`∂_k ψ̃`. -/
public structure BracketBackwardSolution {d m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin m)) {ε : ℝ} (hε : 0 < ε)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (F : EuclideanSpace ℝ (Fin d) → ℝ) where
  /-- Mollified parabolic coefficients on `[t₀, t₁]`. -/
  coeffs : MollifiedParabolicCoeffs (1 / 2 : ℝ≥0) (mollifierBump d hε) A y t₀ t₁
  /-- Underlying `⟨·⟩`-weighted classical backward parabolic solution. -/
  toWeighted : WeightedBackwardSolution ht (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
    (NNReal.coe_le_coe.mp (by push_cast; norm_num) : (1 / 4 : ℝ≥0) ≤ 1 / 2)
    1 coeffs.a coeffs.b coeffs.da coeffs.db F

/-- Weighted backward solution `v(x, t) = ⟨x⟩⁻¹ ψ(t, x)` in
`ParabolicC2HolderSpace (1 / 2 : ℝ≥0)`. -/
public def BracketBackwardSolution.v {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : BracketBackwardSolution A y hε ht F) :
    ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin d)) ℝ ht :=
  sol.toWeighted.v

/-- Spatial partial derivatives `∂_k v` in `ParabolicC2HolderSpace (1 / 4 : ℝ≥0)`. -/
public def BracketBackwardSolution.dv {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : BracketBackwardSolution A y hε ht F) :
    Fin d → ParabolicC2HolderSpace (1 / 4 : ℝ≥0) (EuclideanSpace ℝ (Fin d)) ℝ ht :=
  sol.toWeighted.dv

/-- The weighted solution `sol.v` solves the `⟨·⟩`-conjugated homogeneous backward PDE. -/
public theorem BracketBackwardSolution.v_pde {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : BracketBackwardSolution A y hε ht F) :
    euclideanBackwardParabolicOperatorL (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
      sol.coeffs.a
      (euclideanWeightedFirstOrderCoeff sol.coeffs.a sol.coeffs.b
        (dLogJapaneseBracketHolder (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) 1))
      (euclideanWeightedZerothOrderCoeff sol.coeffs.a sol.coeffs.b 0
        (dLogJapaneseBracketHolder (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) 1)
        (d2LogJapaneseBracketHolder (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) 1)) sol.v = 0 := by
  exact sol.toWeighted.v_pde

/-- Terminal trace `sol.v (x, t₁) = F(x)` at the right slab endpoint `t₁`. -/
public theorem BracketBackwardSolution.v_term {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : BracketBackwardSolution A y hε ht F) :
    ∀ x, sol.v (slabMk x ⟨t₁, right_mem_Icc.2 ht.le⟩) = F x := by
  exact sol.toWeighted.v_term

/-- Pointwise identification `sol.dv k = ∂_{e_k} sol.v` on the closed space-time slab. -/
public theorem BracketBackwardSolution.dv_eq {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : BracketBackwardSolution A y hε ht F) :
    ∀ k p, sol.dv k p = spatialFDerivL sol.v p (EuclideanSpace.single k 1) := by
  exact sol.toWeighted.dv_eq

/-- Differentiated backward parabolic equation satisfied by each spatial derivative `sol.dv k`. -/
public theorem BracketBackwardSolution.dv_pde {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : BracketBackwardSolution A y hε ht F) :
    ∀ k p,
      euclideanBackwardParabolicOperatorL
        (NNReal.coe_le_coe.mp (by push_cast; norm_num) : (1 / 4 : ℝ≥0) ≤ 1)
        (fun i j ↦ HolderSpace.inclusionL
          (NNReal.coe_le_coe.mp (by push_cast; norm_num) : (1 / 4 : ℝ≥0) ≤ 1 / 2)
          (sol.coeffs.a i j))
        (fun i ↦ HolderSpace.inclusionL
          (NNReal.coe_le_coe.mp (by push_cast; norm_num) : (1 / 4 : ℝ≥0) ≤ 1 / 2)
          (euclideanWeightedFirstOrderCoeff sol.coeffs.a sol.coeffs.b
            (dLogJapaneseBracketHolder (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) 1) i))
        (HolderSpace.inclusionL
          (NNReal.coe_le_coe.mp (by push_cast; norm_num) : (1 / 4 : ℝ≥0) ≤ 1 / 2)
          (euclideanWeightedZerothOrderCoeff sol.coeffs.a sol.coeffs.b 0
            (dLogJapaneseBracketHolder (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) 1)
            (d2LogJapaneseBracketHolder (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) 1))) (sol.dv k) p +
        (∑ i, ∑ j, sol.coeffs.da k i j p *
            spatialSecondFDerivL sol.v p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          ∑ i, weightedFirstOrderDeriv (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) 1
            sol.coeffs.a sol.coeffs.da sol.coeffs.db k i p *
            spatialFDerivL sol.v p (EuclideanSpace.single i 1) +
          weightedZerothOrderDeriv (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) 1
            sol.coeffs.a sol.coeffs.b sol.coeffs.da sol.coeffs.db k p * sol.v p) = 0 := by
  exact sol.toWeighted.dv_pde

/-- Unweighted `⟨·⟩`-growing backward solution `ψ(t, x) = ⟨x⟩ v(x, t)`. -/
public def BracketBackwardSolution.psi {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : BracketBackwardSolution A y hε ht F) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sol.toWeighted.psi t x

/-- Pointwise evaluation formula for `BracketBackwardSolution.psi`. -/
@[simp]
public theorem BracketBackwardSolution.psi_apply {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : BracketBackwardSolution A y hε ht F) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sol.psi t x = japaneseBracket x * sol.v (slabMk x (projIcc t₀ t₁ ht.le t)) := by
  simpa only [BracketBackwardSolution.psi, BracketBackwardSolution.v, Real.rpow_one] using
    sol.toWeighted.psi_apply t x

/-- Terminal trace `sol.psi t₁ x = ⟨x⟩ F(x)` of the unweighted backward solution. -/
public theorem BracketBackwardSolution.psi_term {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : BracketBackwardSolution A y hε ht F) (x : EuclideanSpace ℝ (Fin d)) :
    sol.psi t₁ x = japaneseBracket x * F x := by
  simpa only [BracketBackwardSolution.psi, Real.rpow_one] using sol.toWeighted.psi_term x

/-- The unweighted backward solution `sol.psi` solves the non-divergence expansion of
`∂_t ψ + div(A_ε ∇ψ) = 0` on `[t₀, t₁] × ℝ^d`. -/
public theorem BracketBackwardSolution.psi_pde {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : BracketBackwardSolution A y hε ht F) (t : Icc t₀ t₁)
    (x : EuclideanSpace ℝ (Fin d)) :
    derivWithin (fun s ↦ sol.psi s x) (Icc t₀ t₁) t +
      (∑ i, ∑ j, mollifyDiffusionEntry (mollifierBump d hε) (A (y t)) i j x *
          fderiv ℝ (fderiv ℝ (sol.psi t)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ∑ j, (∑ i, fderiv ℝ (mollifyDiffusionEntry (mollifierBump d hε) (A (y t)) i j) x
            (EuclideanSpace.single i 1)) *
          fderiv ℝ (sol.psi t) x (EuclideanSpace.single j 1)) = 0 := by
  have hpsi : sol.psi = sol.toWeighted.psi := funext fun _ ↦ funext fun _ ↦ rfl
  rw [hpsi]
  simpa only [sol.coeffs.a_eq, sol.coeffs.b_eq] using sol.toWeighted.psi_pde t x

/-- Construct a classical `⟨·⟩`-growing backward solution of `∂_t ψ + div(A_ε ∇ψ) = 0` on
`[t₀, t₁] × ℝ^d` with terminal datum `ψ(t₁, x) = ⟨x⟩ F(x)` for any `F ∈ C_c^∞`. -/
public theorem exists_bracketBackwardSolution {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A) (hU_open : IsOpen U)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) {y : ℝ → EuclideanSpace ℝ (Fin m)} {L_y : ℝ} (hLy0 : 0 ≤ L_y)
    (hyK : ∀ t ∈ Icc t₀ t₁, y t ∈ K)
    (hyLip : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ‖y t - y s‖ ≤ L_y * |t - s|)
    {ε : ℝ} (hε : 0 < ε)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ ∞ F) (hsupp : HasCompactSupport F) :
    Nonempty (BracketBackwardSolution A y hε ht F) := by
  obtain ⟨coeffs⟩ := exists_mollifiedParabolicCoeffs (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
    hB hU_open hLy0 hyK hyLip (mollifierBump d hε)
  obtain ⟨sol⟩ := exists_weightedBackwardSolution ht
    (NNReal.coe_lt_coe.mp (by push_cast; norm_num) : (0 : ℝ≥0) < 1 / 4)
    (NNReal.coe_lt_coe.mp (by push_cast; norm_num) : (1 / 4 : ℝ≥0) < 1 / 2)
    (NNReal.coe_lt_coe.mp (by push_cast; norm_num) : (1 / 2 : ℝ≥0) < 1)
    1 coeffs.a coeffs.b coeffs.da coeffs.db hB.lam_pos
    (mollifiedCoeffs_quadraticForm_ge hB hyK coeffs) coeffs.hasDeriv_a coeffs.hasDeriv_b hF hsupp
  exact ⟨⟨coeffs, sol⟩⟩

end MollifiedDivergenceCorollaries

end PaperLib.Analysis.ParabolicCauchyRegularity
