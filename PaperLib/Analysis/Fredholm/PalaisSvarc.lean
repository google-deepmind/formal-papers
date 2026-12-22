/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fredholm.FlagFiltration
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Homotopy.Equiv

import PaperLib.Analysis.Fredholm.FiniteGLHomotopy
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue

/-!
# Generalized Palais–Švarc Lemma, Stabilized Determinant, and Sharpness

This module formalizes the generalized Palais–Švarc homotopy equivalence for Fredholm groups
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together
with Neumann-ball, determinant, and sharpness results:

1. **Generalized Palais–Švarc Lemma (unconditional proof and corollaries)**:
   For every normed perturbation class `P` on a Banach space `E` over `𝕜 ∈ {ℝ, ℂ}` and every
   `ℕ`-flag `F` on `E`, the inductive-limit inclusion `F.finiteGLInfIncl P : GL(∞) → GL_P(E)`
   is a homotopy equivalence (`elworthy_tromba_finiteGLInfIncl_homotopyEquiv`), proved via
   `PaperLib.ContinuousLinearMap.DeltaFlag.finiteGLInfIncl_homotopyEquiv_of_natFlag`.
   Immediate consequences cover arbitrary `PerturbationClass` and `BanachPerturbationClass`
   instances (`PerturbationClass.finiteGLInfIncl_homotopyEquiv`,
   `BanachPerturbationClass.finiteGLInfIncl_homotopyEquiv`).
2. **Unconditional Neumann-ball base case (under standard Lean axioms)**:
   In any small Neumann ball `U = {T ∈ GL_P(E) | ‖T - I‖_P < r}` (`r = (2 * (‖P.inclL‖ + 1))⁻¹`),
   both `U` and the inductive limit `⋃ n, GL(n) ∩ U` contract straight-line to the identity,
   so the inductive-limit inclusion into `U` is unconditionally a homotopy equivalence
   (`DeltaFlag.finiteGLInf_unitBall_homotopyEquiv`).
3. **Stabilized determinant and disconnectedness (under standard Lean axioms)**:
   For any `Δ`-flag `F`, restricting `T ∈ GL(n)` to `E_n` defines a level-independent continuous
   determinant `DeltaFlag.stabilizedDet : F.finiteGLInf P → 𝕜` taking values in `𝕜ˣ`. Over `ℝ`,
   the reflection along `E_2` has stabilized determinant `-1`, proving that `GL(∞)` is neither
   connected nor path-connected (`not_connectedSpace_finiteGLInf`,
   `not_pathConnectedSpace_finiteGLInf`).
4. **Sharpness counterexample (under standard Lean axioms)**:
   Perturbation axiom (3) (`Φ(E) + P = Φ(E)`) is essential: for `P = F(ℓ²)` and the canonical
   Hilbert flag on `ℓ²(ℕ, ℝ)`, an explicit trigonometric homotopy in `GL(ℓ²)` joins `1` to the
   first-coordinate reflection `J₀ ∈ GL(1)`, whereas `stabilizedDet` separates `1` and `J₀` in
   `GL(∞)`. Hence the ambient inclusion `GL(∞) → GL(ℓ²)` is not a homotopy equivalence
   (`DeltaFlag.not_homotopyEquiv_fullOpAlgebra`).

## Main declarations

* `ContinuousLinearMap.DeltaFlag.elworthy_tromba_finiteGLInfIncl_homotopyEquiv`
* `ContinuousLinearMap.DeltaFlag.elworthy_tromba_finiteGLInfIncl_homotopyEquiv_coe`,
  `ContinuousLinearMap.DeltaFlag.elworthy_tromba_nonempty_homotopyEquiv`,
  `ContinuousLinearMap.PerturbationClass.finiteGLInfIncl_homotopyEquiv`,
  `ContinuousLinearMap.BanachPerturbationClass.finiteGLInfIncl_homotopyEquiv`
* `ContinuousLinearMap.DeltaFlag.finiteGLInf_unitBall_homotopyEquiv`
* `ContinuousLinearMap.DeltaFlag.stabilizedDet`,
  `ContinuousLinearMap.DeltaFlag.not_connectedSpace_finiteGLInf`,
  `ContinuousLinearMap.DeltaFlag.not_pathConnectedSpace_finiteGLInf`
* `ContinuousLinearMap.DeltaFlag.not_homotopyEquiv_fullOpAlgebra`

## References

* K. D. Elworthy and A. J. Tromba, *Differential structures and Fredholm maps on Banach manifolds*,
  Proc. Sympos. Pure Math. XV, AMS (1970), pp. 45–94 (Theorem 1.3).
* R. S. Palais, *On the homotopy type of certain groups of operators*, Topology 3 (1965),
  271–279.
* A. S. Švarc, *On the homotopic topology of Banach spaces*, Dokl. Akad. Nauk SSSR 154 (1964),
  61–63.
* Ahmad Reza Haj Saeedi Sadegh, Jody Trout, *Fredholm $Δ$-Filtrations of Fredholm Groups*,
  arXiv:2608.15823 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ContinuousMap InnerProductSpace unitInterval

namespace ContinuousLinearMap

namespace DeltaFlag

/-! ### Section 1: Generalized Palais–Švarc Lemma and Corollaries -/

section PalaisSvarcEquiv

/-- **Generalized Palais–Švarc Lemma (Elworthy–Tromba, 1970, Theorem 1.3).**
For every normed perturbation class `P` on a Banach space `E` over `𝕜 ∈ {ℝ, ℂ}` and every
`ℕ`-flag `F` on `E`, the canonical inductive-limit inclusion
`F.finiteGLInfIncl P : F.finiteGLInf P → P.FredholmGroup` (`GL(∞) ↪ GL_P(E)`) is a homotopy
equivalence.

References:
- K. D. Elworthy and A. J. Tromba, *Differential structures and Fredholm maps on Banach manifolds*,
  Global Analysis (Proc. Sympos. Pure Math., Vol. XV, Berkeley, 1968), AMS, Providence, R.I.
  (1970), pp. 45–94, Theorem 1.3.
- R. S. Palais, *On the homotopy type of certain groups of operators*, Topology 3 (1965),
  271–279.
- A. S. Švarc, *On the homotopic topology of Banach spaces*, Dokl. Akad. Nauk SSSR 154 (1964),
  61–63. -/
theorem elworthy_tromba_finiteGLInfIncl_homotopyEquiv
    {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (P : NormedPerturbationClass 𝕜 E) (F : NatFlag 𝕜 E) :
    ∃ e : F.finiteGLInf P ≃ₕ P.FredholmGroup, e.toFun = F.finiteGLInfIncl P :=
  PaperLib.ContinuousLinearMap.DeltaFlag.finiteGLInfIncl_homotopyEquiv_of_natFlag P F

/-- Function-coercion form of the Generalized Palais–Švarc homotopy equivalence. -/
theorem elworthy_tromba_finiteGLInfIncl_homotopyEquiv_coe
    {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (P : NormedPerturbationClass 𝕜 E) (F : NatFlag 𝕜 E) :
    ∃ e : F.finiteGLInf P ≃ₕ P.FredholmGroup, ⇑e = F.finiteGLInfIncl P := by
  obtain ⟨e, he⟩ := elworthy_tromba_finiteGLInfIncl_homotopyEquiv P F
  exact ⟨e, congrArg DFunLike.coe he⟩

/-- Existence of a homotopy equivalence `GL(∞) ≃ₕ GL_P(E)`. -/
theorem elworthy_tromba_nonempty_homotopyEquiv
    {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (P : NormedPerturbationClass 𝕜 E) (F : NatFlag 𝕜 E) :
    Nonempty (F.finiteGLInf P ≃ₕ P.FredholmGroup) := by
  obtain ⟨e, -⟩ := elworthy_tromba_finiteGLInfIncl_homotopyEquiv P F
  exact ⟨e⟩

end PalaisSvarcEquiv

end DeltaFlag

namespace PerturbationClass

/-- For any perturbation class `P` on a Banach space `E` (endowing `GL_P(E)` with the operator-norm
topology via `P.toNormedPerturbationClass`) and any `ℕ`-flag `F` on `E`, the inclusion
`GL(∞) ↪ GL_P(E)` is a homotopy equivalence. -/
theorem finiteGLInfIncl_homotopyEquiv
    {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (P : PerturbationClass 𝕜 E) (F : NatFlag 𝕜 E) :
    ∃ e : F.finiteGLInf P.toNormedPerturbationClass ≃ₕ
        P.toNormedPerturbationClass.FredholmGroup,
      e.toFun = F.finiteGLInfIncl P.toNormedPerturbationClass :=
  DeltaFlag.elworthy_tromba_finiteGLInfIncl_homotopyEquiv P.toNormedPerturbationClass F

end PerturbationClass

namespace BanachPerturbationClass

/-- For any Banach perturbation class `P` on a Banach space `E` and any `ℕ`-flag `F` on `E`, the
inclusion `GL(∞) ↪ GL_P(E)` is a homotopy equivalence. -/
theorem finiteGLInfIncl_homotopyEquiv
    {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (P : BanachPerturbationClass 𝕜 E) (F : NatFlag 𝕜 E) :
    ∃ e : F.finiteGLInf P.toNormedPerturbationClass ≃ₕ P.FredholmGroup,
      e.toFun = F.finiteGLInfIncl P.toNormedPerturbationClass :=
  DeltaFlag.elworthy_tromba_finiteGLInfIncl_homotopyEquiv P.toNormedPerturbationClass F

end BanachPerturbationClass

/-! ### Section 2: Unconditional Neumann-Ball Homotopy Equivalence (Standard Lean Axioms) -/

namespace DeltaFlag

section UnitBall

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {Δ : ℕ+ → ℕ}

private noncomputable def smallBallRadius (P : NormedPerturbationClass 𝕜 E) : ℝ :=
  (2 * (‖P.inclL‖ + 1))⁻¹

private lemma smallBallRadius_pos (P : NormedPerturbationClass 𝕜 E) : 0 < smallBallRadius P := by
  unfold smallBallRadius
  positivity

private lemma isUnit_one_add_of_norm_lt [CompleteSpace E] {P : NormedPerturbationClass 𝕜 E}
    {K : P.Carrier} (hK : ‖K‖ < smallBallRadius P) :
    IsUnit (1 + P.inclL K) := by
  have hlt : ‖-(P.inclL K)‖ < 1 := by
    rw [norm_neg]
    have hmul : ‖P.inclL‖ * ‖K‖ ≤ ‖P.inclL‖ * smallBallRadius P :=
      mul_le_mul_of_nonneg_left hK.le (norm_nonneg P.inclL)
    have hdiv : ‖P.inclL‖ * smallBallRadius P < 1 := by
      unfold smallBallRadius
      have hpos : 0 < ‖P.inclL‖ + 1 := by positivity
      calc ‖P.inclL‖ * (2 * (‖P.inclL‖ + 1))⁻¹
          = ‖P.inclL‖ / (2 * (‖P.inclL‖ + 1)) := by rw [div_eq_mul_inv]
        _ < (2 * (‖P.inclL‖ + 1)) / (2 * (‖P.inclL‖ + 1)) := by
            gcongr
            linarith [norm_nonneg P.inclL]
        _ = 1 := div_self (by positivity)
    exact (P.inclL.le_opNorm K).trans_lt (hmul.trans_lt hdiv)
  simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hlt

private lemma smul_mem_openUnitOffset [CompleteSpace E] {P : NormedPerturbationClass 𝕜 E}
    {K : P.Carrier} (hK : ‖K‖ < smallBallRadius P) (t : I) :
    ((t : ℝ) : 𝕜) • K ∈ P.openUnitOffset := by
  rw [NormedPerturbationClass.mem_openUnitOffset_iff]
  refine isUnit_one_add_of_norm_lt ?_
  rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg t.property.1]
  calc (t : ℝ) * ‖K‖ ≤ 1 * ‖K‖ := mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg K)
    _ = ‖K‖ := one_mul _
    _ < smallBallRadius P := hK

private noncomputable def scaleBallOp [CompleteSpace E] (P : NormedPerturbationClass 𝕜 E)
    (t : I) (T : P.FredholmGroup) (hT : ‖T.toOffset‖ < smallBallRadius P) :
    P.FredholmGroup :=
  NormedPerturbationClass.FredholmGroup.ofOffset
    ⟨((t : ℝ) : 𝕜) • T.toOffset, smul_mem_openUnitOffset hT t⟩

private lemma norm_toOffset_scaleBallOp_lt [CompleteSpace E] (P : NormedPerturbationClass 𝕜 E)
    (t : I) (T : P.FredholmGroup) (hT : ‖T.toOffset‖ < smallBallRadius P) :
    ‖(scaleBallOp P t T hT).toOffset‖ < smallBallRadius P := by
  rw [scaleBallOp, NormedPerturbationClass.FredholmGroup.toOffset_ofOffset,
    norm_smul, RCLike.norm_ofReal, abs_of_nonneg t.property.1]
  calc (t : ℝ) * ‖T.toOffset‖
      ≤ 1 * ‖T.toOffset‖ := mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg _)
    _ = ‖T.toOffset‖ := one_mul _
    _ < smallBallRadius P := hT

private lemma scaleBallOp_mem_finiteGLSubgroup [CompleteSpace E] (F : DeltaFlag 𝕜 E Δ)
    (P : NormedPerturbationClass 𝕜 E) (n : ℕ+) (t : I) {T : P.FredholmGroup}
    (hTn : T ∈ F.finiteGLSubgroup P n) (hT : ‖T.toOffset‖ < smallBallRadius P) :
    scaleBallOp P t T hT ∈ F.finiteGLSubgroup P n := by
  rw [F.mem_finiteGLSubgroup_iff P n, scaleBallOp,
    NormedPerturbationClass.FredholmGroup.toOffset_ofOffset]
  exact (F.matrixSubmodule P n).smul_mem _ ((F.mem_finiteGLSubgroup_iff P n).1 hTn)

private lemma scaleBallOp_zero [CompleteSpace E] (P : NormedPerturbationClass 𝕜 E)
    (T : P.FredholmGroup) (hT : ‖T.toOffset‖ < smallBallRadius P) :
    scaleBallOp P 0 T hT = 1 := by
  apply NormedPerturbationClass.FredholmGroup.toOffset_injective
  rw [scaleBallOp, NormedPerturbationClass.FredholmGroup.toOffset_ofOffset,
    NormedPerturbationClass.FredholmGroup.toOffset_one]
  simp

private lemma scaleBallOp_one [CompleteSpace E] (P : NormedPerturbationClass 𝕜 E)
    (T : P.FredholmGroup) (hT : ‖T.toOffset‖ < smallBallRadius P) :
    scaleBallOp P 1 T hT = T := by
  apply NormedPerturbationClass.FredholmGroup.toOffset_injective
  rw [scaleBallOp, NormedPerturbationClass.FredholmGroup.toOffset_ofOffset]
  simp

private lemma continuous_scaleBallOp [CompleteSpace E] (P : NormedPerturbationClass 𝕜 E) :
    Continuous (fun p : I × {T : P.FredholmGroup | ‖T.toOffset‖ < smallBallRadius P} ↦
      (⟨scaleBallOp P p.1 p.2.val p.2.property,
        norm_toOffset_scaleBallOp_lt P p.1 p.2.val p.2.property⟩ :
        {T : P.FredholmGroup | ‖T.toOffset‖ < smallBallRadius P})) := by
  refine Continuous.subtype_mk ?_ _
  rw [(NormedPerturbationClass.FredholmGroup.isOpenEmbedding_toOffset P).isInducing.continuous_iff]
  have hcomp :
      NormedPerturbationClass.FredholmGroup.toOffset ∘
          (fun p : I × {T : P.FredholmGroup | ‖T.toOffset‖ < smallBallRadius P} ↦
            scaleBallOp P p.1 p.2.val p.2.property) =
        fun p ↦ ((p.1 : ℝ) : 𝕜) • p.2.val.toOffset := by
    funext p
    simp [scaleBallOp]
  rw [hcomp]
  have ht : Continuous (fun p : I × {T : P.FredholmGroup | ‖T.toOffset‖ < smallBallRadius P} ↦
      ((p.1 : ℝ) : 𝕜)) :=
    RCLike.continuous_ofReal.comp (continuous_subtypeVal.comp continuous_fst)
  have hK : Continuous (fun p : I × {T : P.FredholmGroup | ‖T.toOffset‖ < smallBallRadius P} ↦
      p.2.val.toOffset) :=
    (NormedPerturbationClass.FredholmGroup.continuous_toOffset P).comp
      (continuous_subtypeVal.comp continuous_snd)
  exact ht.smul hK

/-- **Unconditional Neumann-ball base case (under standard Lean axioms).**
For any `Δ`-flag `F` and normed perturbation class `P` on a Banach space `E`, inside the small
Neumann ball `U = {T ∈ GL_P(E) | ‖T - I‖_P < (2 * (‖P.inclL‖ + 1))⁻¹}`, the canonical inclusion
from `⋃ n, GL(n) ∩ U` (with the inductive limit topology) into `U` is a homotopy equivalence. -/
theorem finiteGLInf_unitBall_homotopyEquiv [CompleteSpace E]
    (P : NormedPerturbationClass 𝕜 E) (F : DeltaFlag 𝕜 E Δ) :
    let r : ℝ := (2 * (‖P.inclL‖ + 1))⁻¹
    let U : Set P.FredholmGroup := {T : P.FredholmGroup | ‖T.toOffset‖ < r}
    let S : ℕ+ → Set P.FredholmGroup := fun n ↦ (F.finiteGLSubgroup P n : Set P.FredholmGroup) ∩ U
    ∃ e : Topology.InductiveLimitUnion S ≃ₕ U,
      e.toFun = ⟨fun x ↦ ⟨x.val, (Set.mem_iUnion.1 x.mem).choose_spec.2⟩,
        (Topology.InductiveLimitUnion.continuous_val S).subtype_mk
          (fun x ↦ (Set.mem_iUnion.1 x.mem).choose_spec.2)⟩ := by
  intro r U S
  have hr : r = smallBallRadius P := rfl
  have hmemU : ∀ x : Topology.InductiveLimitUnion S, x.val ∈ U := fun x ↦
    (Set.mem_iUnion.1 x.mem).choose_spec.2
  let inc : C(Topology.InductiveLimitUnion S, U) :=
    ⟨fun x ↦ ⟨x.val, hmemU x⟩, (Topology.InductiveLimitUnion.continuous_val S).subtype_mk hmemU⟩
  have h1_ball : (1 : P.FredholmGroup) ∈ U := by
    change ‖(1 : P.FredholmGroup).toOffset‖ < r
    rw [NormedPerturbationClass.FredholmGroup.toOffset_one, norm_zero, hr]
    exact smallBallRadius_pos P
  have h1_step : (1 : P.FredholmGroup) ∈ S 1 :=
    ⟨(F.finiteGLSubgroup P 1).one_mem, h1_ball⟩
  let oneU : U := ⟨1, h1_ball⟩
  let oneInf : Topology.InductiveLimitUnion S :=
    Topology.InductiveLimitUnion.ofStep S 1 ⟨1, h1_step⟩
  let inv : C(U, Topology.InductiveLimitUnion S) := ContinuousMap.const U oneInf
  let hU_hom : ContinuousMap.Homotopy (inc.comp inv) (ContinuousMap.id U) :=
    { toFun := fun p ↦ ⟨scaleBallOp P p.1 p.2.val p.2.property,
        norm_toOffset_scaleBallOp_lt P p.1 p.2.val p.2.property⟩
      continuous_toFun := continuous_scaleBallOp P
      map_zero_left := fun x ↦ Subtype.ext
        ((scaleBallOp_zero P x.val x.property).trans
          (Topology.InductiveLimitUnion.ofStep_val (S := S) 1 ⟨1, h1_step⟩).symm)
      map_one_left := fun x ↦ Subtype.ext (scaleBallOp_one P x.val x.property) }
  have hInf_val : ∀ (t : I) (x : Topology.InductiveLimitUnion S),
      scaleBallOp P t x.val (by obtain ⟨n, hn⟩ := Set.mem_iUnion.1 x.mem; exact hn.2) ∈
        ⋃ n : ℕ+, S n := by
    intro t x
    obtain ⟨n, hxn, hxU⟩ := Set.mem_iUnion.1 x.mem
    exact Set.mem_iUnion.2 ⟨n,
      scaleBallOp_mem_finiteGLSubgroup F P n t hxn hxU,
      norm_toOffset_scaleBallOp_lt P t x.val hxU⟩
  let phi : Topology.InductiveLimitUnion S → C(I, Topology.InductiveLimitUnion S) := fun x ↦
    ⟨fun t ↦ ⟨scaleBallOp P t x.val
        (by obtain ⟨n, hn⟩ := Set.mem_iUnion.1 x.mem; exact hn.2), hInf_val t x⟩, by
      obtain ⟨n, hxn, hxU⟩ := Set.mem_iUnion.1 x.mem
      have hstep :
          (fun t : I ↦ (⟨scaleBallOp P t x.val _, hInf_val t x⟩ :
            Topology.InductiveLimitUnion S)) =
          Topology.InductiveLimitUnion.ofStep S n ∘ fun t : I ↦
            (⟨scaleBallOp P t x.val hxU,
              scaleBallOp_mem_finiteGLSubgroup F P n t hxn hxU,
              norm_toOffset_scaleBallOp_lt P t x.val hxU⟩ : S n) := by
        funext t
        exact Topology.InductiveLimitUnion.ext (by simp)
      rw [hstep]
      refine (Topology.InductiveLimitUnion.continuous_ofStep S n).comp ?_
      refine Continuous.subtype_mk ?_ _
      have hcont := (continuous_scaleBallOp P).comp
        (continuous_id.prodMk (continuous_const (y := (⟨x.val, hxU⟩ : U))))
      exact continuous_subtypeVal.comp hcont⟩
  have hphi_cont : Continuous phi := by
    rw [Topology.InductiveLimitUnion.continuous_iff]
    intro n
    refine ContinuousMap.continuous_of_continuous_uncurry
      (phi ∘ Topology.InductiveLimitUnion.ofStep S n) ?_
    have hcomp :
        (Function.uncurry fun x y ↦ ((phi ∘ Topology.InductiveLimitUnion.ofStep S n) x) y) =
        Topology.InductiveLimitUnion.ofStep S n ∘ fun p : S n × I ↦
          (⟨scaleBallOp P p.2 p.1.val p.1.property.2,
            scaleBallOp_mem_finiteGLSubgroup F P n p.2 p.1.property.1 p.1.property.2,
            norm_toOffset_scaleBallOp_lt P p.2 p.1.val p.1.property.2⟩ : S n) := by
      funext p
      refine Topology.InductiveLimitUnion.ext
        (NormedPerturbationClass.FredholmGroup.toOffset_injective ?_)
      have hval : (Topology.InductiveLimitUnion.ofStep S n p.1).val = p.1.val :=
        Topology.InductiveLimitUnion.ofStep_val n p.1
      have hL :
          (Function.uncurry
              (fun x y ↦ ((phi ∘ Topology.InductiveLimitUnion.ofStep S n) x) y) p).val =
            scaleBallOp P p.2 (Topology.InductiveLimitUnion.ofStep S n p.1).val
              (by
                obtain ⟨k, hk⟩ :=
                  Set.mem_iUnion.1 (Topology.InductiveLimitUnion.ofStep S n p.1).mem
                exact hk.2) :=
        rfl
      have hR :
          ((Topology.InductiveLimitUnion.ofStep S n ∘ fun p : S n × I ↦
              (⟨scaleBallOp P p.2 p.1.val p.1.property.2,
                scaleBallOp_mem_finiteGLSubgroup F P n p.2 p.1.property.1 p.1.property.2,
                norm_toOffset_scaleBallOp_lt P p.2 p.1.val p.1.property.2⟩ : S n)) p).val =
            scaleBallOp P p.2 p.1.val p.1.property.2 :=
        Topology.InductiveLimitUnion.ofStep_val n _
      have hOff : ∀ t T hT, (scaleBallOp P t T hT).toOffset = ((t : ℝ) : 𝕜) • T.toOffset :=
        fun _ _ _ ↦ NormedPerturbationClass.FredholmGroup.toOffset_ofOffset _
      rw [hL, hR]
      exact (hOff p.2 _ _).trans
        ((congrArg (fun T : P.FredholmGroup ↦ ((p.2 : ℝ) : 𝕜) • T.toOffset) hval).trans
          (hOff p.2 p.1.val p.1.property.2).symm)
    rw [hcomp]
    refine (Topology.InductiveLimitUnion.continuous_ofStep S n).comp ?_
    refine Continuous.subtype_mk ?_ _
    have hcont := (continuous_scaleBallOp P).comp
      (continuous_snd.prodMk
        ((continuous_subtypeVal.comp continuous_fst).subtype_mk
          fun p : S n × I ↦ (Set.mem_inter_iff _ _ _).1 p.1.property |>.2))
    exact continuous_subtypeVal.comp hcont
  let phiC : C(Topology.InductiveLimitUnion S, C(I, Topology.InductiveLimitUnion S)) :=
    ⟨phi, hphi_cont⟩
  have hInf_cont : Continuous (fun p : I × Topology.InductiveLimitUnion S ↦ phiC p.2 p.1) :=
    (ContinuousMap.continuous_uncurry_of_continuous phiC).comp continuous_swap
  let hInf_hom : ContinuousMap.Homotopy (inv.comp inc) (ContinuousMap.id _) :=
    { toFun := fun p ↦ phiC p.2 p.1
      continuous_toFun := hInf_cont
      map_zero_left := fun x ↦ Topology.InductiveLimitUnion.ext (by
        dsimp only [phiC, phi, inv, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
          ContinuousMap.const_apply]
        rw [scaleBallOp_zero, Topology.InductiveLimitUnion.ofStep_val])
      map_one_left := fun x ↦ Topology.InductiveLimitUnion.ext (by
        dsimp only [phiC, phi, ContinuousMap.id_apply, ContinuousMap.coe_mk]
        rw [scaleBallOp_one]) }
  exact ⟨⟨inc, inv, ⟨hInf_hom⟩, ⟨hU_hom⟩⟩, ContinuousMap.ext fun _ ↦ rfl⟩

end UnitBall

/-! ### Section 3: Stabilized Determinant on `GL(∞)` and Disconnectedness (Standard Lean Axioms) -/

section StabilizedDet

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {Δ : ℕ+ → ℕ}

private def restrictSubspaceEnd (F : DeltaFlag 𝕜 E Δ) (P : NormedPerturbationClass 𝕜 E)
    (n : ℕ+) (T : P.FredholmGroup) (hT : T ∈ F.finiteGLSubgroup P n) :
    F.subspace n →ₗ[𝕜] F.subspace n :=
  LinearMap.id + F.matrixSubmoduleEquiv P n ⟨T.toOffset, (F.mem_finiteGLSubgroup_iff P n).1 hT⟩

private lemma restrictSubspaceEnd_apply (F : DeltaFlag 𝕜 E Δ) (P : NormedPerturbationClass 𝕜 E)
    (n : ℕ+) (T : P.FredholmGroup) (hT : T ∈ F.finiteGLSubgroup P n) (x : F.subspace n) :
    (restrictSubspaceEnd F P n T hT x : E) = (T.toUnit : E →L[𝕜] E) x.val := by
  simp [restrictSubspaceEnd, NormedPerturbationClass.FredholmGroup.toCLM_toOffset]

private lemma det_restrictSubspaceEnd_eq_of_le (F : DeltaFlag 𝕜 E Δ)
    (P : NormedPerturbationClass 𝕜 E) {m n : ℕ+} (hmn : m ≤ n) (T : P.FredholmGroup)
    (hTm : T ∈ F.finiteGLSubgroup P m) :
    LinearMap.det (restrictSubspaceEnd F P n T (F.finiteGLSubgroup_mono_of_le P hmn hTm)) =
      LinearMap.det (restrictSubspaceEnd F P m T hTm) := by
  let Em := F.subspace m
  let En := F.subspace n
  let C : Submodule 𝕜 E := En ⊓ F.compl m
  have hCompl : IsCompl (Em.comap En.subtype) (C.comap En.subtype) := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · ext ⟨x, hx⟩
      simp only [Submodule.mem_inf, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_bot,
        C]
      refine ⟨fun ⟨h1, _, h2⟩ ↦ Subtype.ext ((F.isCompl m).disjoint.le_bot ⟨h1, h2⟩), fun h ↦ ?_⟩
      obtain rfl : x = 0 := congrArg Subtype.val h
      exact ⟨Submodule.zero_mem _, Submodule.zero_mem _, Submodule.zero_mem _⟩
    · ext ⟨x, hx⟩
      simp only [Submodule.mem_sup, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_top,
        iff_true, C]
      refine ⟨⟨F.proj m x, F.subspace_mono hmn (F.proj_mem_subspace m x)⟩,
        F.proj_mem_subspace m x,
        ⟨x - F.proj m x, En.sub_mem hx (F.subspace_mono hmn (F.proj_mem_subspace m x))⟩,
        ⟨En.sub_mem hx (F.subspace_mono hmn (F.proj_mem_subspace m x)),
          F.sub_proj_mem_compl m x⟩, ?_⟩
      ext
      simp
  let e1 : Em ≃ₗ[𝕜] Em.comap En.subtype :=
    { toFun := fun x ↦ ⟨⟨x.val, F.subspace_mono hmn x.property⟩, x.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun x ↦ ⟨x.val.val, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e2 := Submodule.prodEquivOfIsCompl (Em.comap En.subtype) (C.comap En.subtype) hCompl
  let e := (e1.prodCongr (LinearEquiv.refl 𝕜 (C.comap En.subtype))).trans e2
  let fM := restrictSubspaceEnd F P m T hTm
  let fN := restrictSubspaceEnd F P n T (F.finiteGLSubgroup_mono_of_le P hmn hTm)
  have he_apply : ∀ p : Em × C.comap En.subtype, (e p : E) = p.1.val + p.2.val.val := fun p ↦ rfl
  have hconj : e.symm.toLinearMap ∘ₗ fN ∘ₗ e.toLinearMap = fM.prodMap LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨x, y⟩
    have hy_compl : (T.toUnit : E →L[𝕜] E) y.val.val = y.val.val :=
      ((F.mem_finiteGLSubgroup_iff_mapsTo_and_eq_on_compl P m).1 hTm).2 y.val.val y.property.2
    apply e.injective
    change e (e.symm (fN (e (x, y)))) = e (fM x, y)
    rw [e.apply_symm_apply]
    apply Subtype.ext
    rw [restrictSubspaceEnd_apply, he_apply, he_apply, map_add,
      ← restrictSubspaceEnd_apply F P m T hTm x, hy_compl]
  have hdet := congrArg LinearMap.det hconj
  have hconj2 :
      e.symm.toLinearMap ∘ₗ fN ∘ₗ e.toLinearMap =
        e.symm.toLinearMap ∘ₗ fN ∘ₗ e.symm.symm.toLinearMap := rfl
  rw [hconj2, LinearMap.det_conj fN e.symm, LinearMap.det_prodMap, LinearMap.det_id, mul_one]
    at hdet
  exact hdet

private lemma det_restrictSubspaceEnd_eq_of_mem (F : DeltaFlag 𝕜 E Δ)
    (P : NormedPerturbationClass 𝕜 E) {m n : ℕ+} {T : P.FredholmGroup}
    (hTm : T ∈ F.finiteGLSubgroup P m) (hTn : T ∈ F.finiteGLSubgroup P n) :
    LinearMap.det (restrictSubspaceEnd F P m T hTm) =
      LinearMap.det (restrictSubspaceEnd F P n T hTn) := by
  have hm := det_restrictSubspaceEnd_eq_of_le F P (le_max_left m n) T hTm
  have hn := det_restrictSubspaceEnd_eq_of_le F P (le_max_right m n) T hTn
  exact hm.symm.trans hn

/-- The stabilized determinant `stabilizedDet : GL(∞) → 𝕜`, computed as `det(T|_{E_n})` for any
`n` such that `T ∈ GL(n)` and independent of the choice of `n`. -/
def stabilizedDet (F : DeltaFlag 𝕜 E Δ) (P : NormedPerturbationClass 𝕜 E)
    (x : F.finiteGLInf P) : 𝕜 :=
  let n := (Set.mem_iUnion.1 x.mem).choose
  let hn : x.val ∈ F.finiteGLSubgroup P n := (Set.mem_iUnion.1 x.mem).choose_spec
  LinearMap.det (restrictSubspaceEnd F P n x.val hn)

/-- For any `x ∈ GL(∞)` lying in `GL(n)`, `stabilizedDet` agrees with the determinant of `x`
restricted to `F.subspace n`. -/
theorem stabilizedDet_eq_det_of_mem (F : DeltaFlag 𝕜 E Δ) (P : NormedPerturbationClass 𝕜 E)
    {n : ℕ+} {x : F.finiteGLInf P} (hx : x.val ∈ F.finiteGLSubgroup P n) :
    F.stabilizedDet P x =
      LinearMap.det
        (LinearMap.id +
          F.matrixSubmoduleEquiv P n ⟨x.val.toOffset, (F.mem_finiteGLSubgroup_iff P n).1 hx⟩) := by
  unfold stabilizedDet
  exact det_restrictSubspaceEnd_eq_of_mem F P (Set.mem_iUnion.1 x.mem).choose_spec hx

@[simp]
theorem stabilizedDet_one (F : DeltaFlag 𝕜 E Δ) (P : NormedPerturbationClass 𝕜 E) :
    F.stabilizedDet P (Topology.InductiveLimitUnion.ofStep _ 1
      ⟨1, (F.finiteGLSubgroup P 1).one_mem⟩) = 1 := by
  let S : ℕ+ → Set P.FredholmGroup := fun n ↦ (F.finiteGLSubgroup P n : Set P.FredholmGroup)
  let x1 : F.finiteGLInf P :=
    Topology.InductiveLimitUnion.ofStep S 1 ⟨1, (F.finiteGLSubgroup P 1).one_mem⟩
  have hx1 : x1.val = 1 := Topology.InductiveLimitUnion.ofStep_val 1 _
  have hmem : x1.val ∈ F.finiteGLSubgroup P 1 := by
    rw [hx1]
    exact (F.finiteGLSubgroup P 1).one_mem
  change F.stabilizedDet P x1 = 1
  rw [F.stabilizedDet_eq_det_of_mem P (n := 1) hmem]
  have hid :
      LinearMap.id +
        F.matrixSubmoduleEquiv P 1 ⟨x1.val.toOffset, (F.mem_finiteGLSubgroup_iff P 1).1 hmem⟩ =
        LinearMap.id := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    simp [hx1]
  rw [hid, LinearMap.det_id]

/-- The stabilized determinant of every element of `GL(∞)` is nonzero. -/
theorem stabilizedDet_ne_zero (F : DeltaFlag 𝕜 E Δ) (P : NormedPerturbationClass 𝕜 E)
    (x : F.finiteGLInf P) :
    F.stabilizedDet P x ≠ 0 := by
  obtain ⟨n, hx⟩ := Set.mem_iUnion.1 x.mem
  rw [F.stabilizedDet_eq_det_of_mem P hx]
  let f : F.subspace n →ₗ[𝕜] F.subspace n :=
    LinearMap.id +
      F.matrixSubmoduleEquiv P n ⟨x.val.toOffset, (F.mem_finiteGLSubgroup_iff P n).1 hx⟩
  have hf_eq : f = restrictSubspaceEnd F P n x.val hx := rfl
  have hinj : Function.Injective f := by
    intro u v huv
    rw [hf_eq] at huv
    have hval : (x.val.toUnit : E →L[𝕜] E) u.val = (x.val.toUnit : E →L[𝕜] E) v.val := by
      simpa only [restrictSubspaceEnd_apply] using congrArg Subtype.val huv
    have hinv := congrArg (fun w ↦ ((x.val.toUnit⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E) w) hval
    have hleft : ∀ w : E,
        ((x.val.toUnit⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E) ((x.val.toUnit : E →L[𝕜] E) w) = w :=
      fun w ↦ congrArg (fun A : E →L[𝕜] E ↦ A w) x.val.toUnit.inv_mul
    rw [hleft, hleft] at hinv
    exact Subtype.ext hinv
  have hsurj : Function.Surjective f := LinearMap.injective_iff_surjective.1 hinj
  let e : F.subspace n ≃ₗ[𝕜] F.subspace n := LinearEquiv.ofBijective f ⟨hinj, hsurj⟩
  let u : (F.subspace n →ₗ[𝕜] F.subspace n)ˣ :=
    { val := f
      inv := e.symm.toLinearMap
      val_inv := LinearMap.ext fun z ↦ e.apply_symm_apply z
      inv_val := LinearMap.ext fun z ↦ e.symm_apply_apply z }
  exact (LinearMap.isUnit_det f ⟨u, rfl⟩).ne_zero

/-- The stabilized determinant `F.stabilizedDet P : F.finiteGLInf P → 𝕜` is continuous with
respect to the inductive-limit topology on `GL(∞)`. -/
@[fun_prop]
theorem continuous_stabilizedDet (F : DeltaFlag 𝕜 E Δ) (P : NormedPerturbationClass 𝕜 E) :
    Continuous (F.stabilizedDet P) := by
  classical
  let S : ℕ+ → Set P.FredholmGroup := fun n ↦ (F.finiteGLSubgroup P n : Set P.FredholmGroup)
  rw [Topology.InductiveLimitUnion.continuous_iff]
  intro n
  let b := Module.Basis.ofVectorSpace 𝕜 (F.subspace n)
  have hfn :
      (F.stabilizedDet P ∘ Topology.InductiveLimitUnion.ofStep S n) =
      fun T : S n ↦
        Matrix.det (LinearMap.toMatrix b b (restrictSubspaceEnd F P n T.val T.property)) := by
    funext T
    have hmem : (Topology.InductiveLimitUnion.ofStep S n T).val ∈ F.finiteGLSubgroup P n := by
      rw [Topology.InductiveLimitUnion.ofStep_val]
      exact T.property
    have hEq :
        (LinearMap.id + F.matrixSubmoduleEquiv P n
          ⟨(Topology.InductiveLimitUnion.ofStep S n T).val.toOffset,
            (F.mem_finiteGLSubgroup_iff P n).1 hmem⟩) =
          restrictSubspaceEnd F P n T.val T.property := by
      change restrictSubspaceEnd F P n (Topology.InductiveLimitUnion.ofStep S n T).val hmem =
        restrictSubspaceEnd F P n T.val T.property
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      rw [restrictSubspaceEnd_apply, restrictSubspaceEnd_apply,
        Topology.InductiveLimitUnion.ofStep_val]
    rw [Function.comp_apply, F.stabilizedDet_eq_det_of_mem P (n := n) hmem, hEq,
      LinearMap.det_toMatrix b]
  rw [hfn]
  refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
  have htoOffset : Continuous (NormedPerturbationClass.FredholmGroup.toOffset (P := P)) :=
    continuous_induced_dom
  have hclm : Continuous (fun T : S n ↦ (T.val.toUnit : E →L[𝕜] E) (b j : E)) := by
    have hmap : (fun T : S n ↦ (T.val.toUnit : E →L[𝕜] E) (b j : E)) =
        fun T ↦ (b j : E) + P.inclL T.val.toOffset (b j : E) := by
      funext T
      simp [NormedPerturbationClass.inclL_apply,
        NormedPerturbationClass.FredholmGroup.toCLM_toOffset]
    rw [hmap]
    exact continuous_const.add ((ContinuousLinearMap.apply 𝕜 E (b j : E)).continuous.comp
      (P.inclL.continuous.comp (htoOffset.comp continuous_subtypeVal)))
  have hsub : Continuous (fun T : S n ↦
      (⟨(T.val.toUnit : E →L[𝕜] E) (b j : E),
        ((F.mem_finiteGLSubgroup_iff_mapsTo_and_eq_on_compl P n).1 T.property).1
          (b j : E) (b j).property⟩ : F.subspace n)) :=
    hclm.subtype_mk _
  let coord : F.subspace n → 𝕜 := fun v ↦ b.repr v i
  have hcoord : Continuous coord :=
    LinearMap.continuous_of_finiteDimensional (b.coord i)
  have hfin : (fun T : S n ↦
      LinearMap.toMatrix b b (restrictSubspaceEnd F P n T.val T.property) i j) =
      fun T ↦ coord ⟨(T.val.toUnit : E →L[𝕜] E) (b j : E),
        ((F.mem_finiteGLSubgroup_iff_mapsTo_and_eq_on_compl P n).1 T.property).1
          (b j : E) (b j).property⟩ := by
    funext T
    rw [LinearMap.toMatrix_apply]
    simp only [coord, restrictSubspaceEnd]
    congr 2
    ext1
    simp [NormedPerturbationClass.FredholmGroup.toCLM_toOffset]
  rw [hfin]
  exact hcoord.comp hsub

/-- Reflection across a codimension-`1` hyperplane inside `F.subspace 2`, lying in `GL(2)` and
having stabilized determinant `-1`. -/
theorem exists_stabilizedDet_eq_neg_one (F : DeltaFlag 𝕜 E Δ) (P : NormedPerturbationClass 𝕜 E) :
    ∃ x : F.finiteGLInf P, F.stabilizedDet P x = -1 := by
  classical
  have hpos : 0 < Module.finrank 𝕜 (F.subspace 2) := by
    rw [F.finrank_subspace 2]
    have hlt : Δ 1 < Δ 2 := F.strictMono (by decide : (1 : ℕ+) < 2)
    omega
  have hnt : Nontrivial (F.subspace 2) := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨v, hv⟩ := exists_ne (0 : F.subspace 2)
  let b := Module.Basis.ofVectorSpace 𝕜 (F.subspace 2)
  have hex : ∃ i, b.repr v i ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hv (b.repr.injective (Finsupp.ext fun i ↦ by simp [h0 i]))
  let i0 := Classical.choose hex
  have hi0 : b.repr v i0 ≠ 0 := Classical.choose_spec hex
  let φ : F.subspace 2 →ₗ[𝕜] 𝕜 := (b.repr v i0)⁻¹ • b.coord i0
  have hφv : φ v = 1 := by
    simp [φ, inv_mul_cancel₀ hi0]
  let Rsub : F.subspace 2 →ₗ[𝕜] F.subspace 2 :=
    LinearMap.id - (2 : 𝕜) • (φ.smulRight v)
  let π2 : E →L[𝕜] F.subspace 2 := (F.subspace 2).projectionOntoL (F.compl 2) (F.isTopCompl 2)
  let ι2 : F.subspace 2 →L[𝕜] E := (F.subspace 2).subtypeL
  let K : E →L[𝕜] E := ι2.comp (((-2 : 𝕜) • (φ.smulRight v)).toContinuousLinearMap.comp π2)
  have hK_fin : (K : E →ₗ[𝕜] E).HasFiniteRange := by
    rw [LinearMap.hasFiniteRange_iff_range]
    have hle : (K : E →ₗ[𝕜] E).range ≤ F.subspace 2 := by
      rintro _ ⟨w, rfl⟩
      exact Submodule.coe_mem _
    exact (Module.Finite.iff_fg).1
      (FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle))
  have hK_P : K ∈ P.toSubmodule := P.finiteRank_le K hK_fin
  let Top : E →L[𝕜] E := 1 + K
  have hTop_sq : Top.comp Top = 1 := by
    ext x
    have hK_apply : ∀ w : E, K w = ((-2 : 𝕜) * φ (π2 w)) • (v : E) := fun w ↦ by
      change ((((-2 : 𝕜) • (φ.smulRight v)) (π2 w) : F.subspace 2) : E) = _
      rw [LinearMap.smul_apply, LinearMap.smulRight_apply, Submodule.coe_smul,
        Submodule.coe_smul, smul_smul]
    have hK_idem : K (K x) = (-2 : 𝕜) • K x := by
      rw [hK_apply (K x), hK_apply x]
      have hπv : π2 (((-2 : 𝕜) * φ (π2 x)) • (v : E)) = ((-2 : 𝕜) * φ (π2 x)) • v := by
        rw [map_smul]
        congr 1
        dsimp [π2]
        exact Submodule.projectionOntoL_apply_left (F.isTopCompl 2) v
      rw [hπv, map_smul, hφv, smul_eq_mul, mul_one, mul_smul]
    have h1 : Top (Top x) = x + 2 • K x + K (K x) := by
      simp only [Top, add_apply, one_apply_eq_self, map_add, two_smul]
      abel
    rw [ContinuousLinearMap.comp_apply, one_apply_eq_self, h1, hK_idem, two_smul]
    module
  let u : (E →L[𝕜] E)ˣ :=
    ⟨Top, Top, ContinuousLinearMap.ext fun x ↦ congrArg (fun f : E →L[𝕜] E ↦ f x) hTop_sq,
      ContinuousLinearMap.ext fun x ↦ congrArg (fun f : E →L[𝕜] E ↦ f x) hTop_sq⟩
  let T : P.FredholmGroup := ⟨u, by
    change Top - 1 ∈ P.toSubmodule
    simpa [Top] using hK_P⟩
  have hT2 : T ∈ F.finiteGLSubgroup P 2 := by
    rw [F.mem_finiteGLSubgroup_iff_mapsTo_and_eq_on_compl]
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · change Top x ∈ F.subspace 2
      simp only [Top, K, ι2, add_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply,
        Submodule.coe_subtypeL]
      exact (F.subspace 2).add_mem hx (Submodule.coe_mem _)
    · change Top y = y
      simp only [Top, K, ι2, π2, add_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply,
        Submodule.projectionOntoL_apply_right (F.isTopCompl 2) ⟨y, hy⟩, map_zero, add_zero]
  let S : ℕ+ → Set P.FredholmGroup := fun n ↦ (F.finiteGLSubgroup P n : Set P.FredholmGroup)
  let xT : F.finiteGLInf P := Topology.InductiveLimitUnion.ofStep S 2 ⟨T, hT2⟩
  have hxT : xT.val = T := Topology.InductiveLimitUnion.ofStep_val 2 _
  have hT2' : xT.val ∈ F.finiteGLSubgroup P 2 := by
    rw [hxT]
    exact hT2
  refine ⟨xT, ?_⟩
  rw [F.stabilizedDet_eq_det_of_mem P (n := 2) hT2']
  have hf_eq :
      (LinearMap.id +
        F.matrixSubmoduleEquiv P 2 ⟨xT.val.toOffset, (F.mem_finiteGLSubgroup_iff P 2).1 hT2'⟩) =
        Rsub := by
    apply LinearMap.ext
    rintro ⟨x, hx⟩
    apply Subtype.ext
    change (restrictSubspaceEnd F P 2 xT.val hT2' ⟨x, hx⟩ : E) = (Rsub ⟨x, hx⟩ : E)
    rw [restrictSubspaceEnd_apply, hxT]
    change (T.toUnit : E →L[𝕜] E) x = (Rsub ⟨x, hx⟩ : E)
    have hK_x : K x = ((-2 : 𝕜) * φ ⟨x, hx⟩) • (v : E) := by
      change ((((-2 : 𝕜) • (φ.smulRight v)) (π2 x) : F.subspace 2) : E) = _
      have hπx : π2 x = ⟨x, hx⟩ := Submodule.projectionOntoL_apply_left (F.isTopCompl 2) ⟨x, hx⟩
      rw [hπx, LinearMap.smul_apply, LinearMap.smulRight_apply, Submodule.coe_smul,
        Submodule.coe_smul, smul_smul]
    have hT_x : (T.toUnit : E →L[𝕜] E) x = x + ((-2 : 𝕜) * φ ⟨x, hx⟩) • (v : E) := by
      change x + K x = _
      rw [hK_x]
    have hR_x : (Rsub ⟨x, hx⟩ : E) = x - (2 : 𝕜) • (φ ⟨x, hx⟩ • (v : E)) := by
      change ((⟨x, hx⟩ - (2 : 𝕜) • (φ ⟨x, hx⟩ • v) : F.subspace 2) : E) = _
      rw [Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_smul]
    rw [hT_x, hR_x]
    module
  rw [hf_eq]
  have hcompl_ker : IsCompl (Submodule.span 𝕜 {v}) (LinearMap.ker φ) := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · ext x
      simp only [Submodule.mem_inf, Submodule.mem_span_singleton, LinearMap.mem_ker,
        Submodule.mem_bot]
      constructor
      · rintro ⟨⟨c, rfl⟩, h0⟩
        rw [map_smul, hφv, smul_eq_mul, mul_one] at h0
        simp [h0]
      · rintro rfl
        exact ⟨⟨0, zero_smul _ _⟩, map_zero φ⟩
    · ext x
      simp only [Submodule.mem_sup, Submodule.mem_span_singleton, LinearMap.mem_ker,
        Submodule.mem_top, iff_true]
      refine ⟨φ x • v, ⟨φ x, rfl⟩, x - φ x • v, ?_, by abel⟩
      simp [map_sub, map_smul, hφv]
  let e1 : 𝕜 ≃ₗ[𝕜] Submodule.span 𝕜 {v} :=
    LinearEquiv.toSpanNonzeroSingleton 𝕜 (F.subspace 2) v hv
  let e2 := Submodule.prodEquivOfIsCompl (Submodule.span 𝕜 {v}) (LinearMap.ker φ) hcompl_ker
  let e := (e1.prodCongr (LinearEquiv.refl 𝕜 _)).trans e2
  have he_apply : ∀ (a : 𝕜) (u : LinearMap.ker φ), e (a, u) = a • v + u.val := fun _ _ ↦ rfl
  have hconj :
      e.symm.toLinearMap ∘ₗ Rsub ∘ₗ e.toLinearMap =
        (LinearMap.mulLeft 𝕜 (-1 : 𝕜)).prodMap LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨c, w⟩
    apply e.injective
    change e (e.symm (Rsub (e (c, w)))) = e (LinearMap.mulLeft 𝕜 (-1 : 𝕜) c, w)
    rw [e.apply_symm_apply]
    have hw : φ w.val = 0 := w.property
    have hLHS : Rsub (e (c, w)) = (-c) • v + w.val := by
      rw [he_apply]
      change c • v + w.val - (2 : 𝕜) • (φ (c • v + w.val) • v) = (-c) • v + w.val
      rw [map_add, map_smul, hw, hφv, smul_eq_mul, mul_one, add_zero]
      module
    have hRHS : e (LinearMap.mulLeft 𝕜 (-1 : 𝕜) c, w) = (-c) • v + w.val := by
      rw [he_apply, LinearMap.mulLeft_apply, neg_one_mul]
    exact hLHS.trans hRHS.symm
  have hdet := congrArg LinearMap.det hconj
  have hconj2 :
      e.symm.toLinearMap ∘ₗ Rsub ∘ₗ e.toLinearMap =
        e.symm.toLinearMap ∘ₗ Rsub ∘ₗ e.symm.symm.toLinearMap := rfl
  rw [hconj2, LinearMap.det_conj Rsub e.symm, LinearMap.det_prodMap, LinearMap.det_mulLeft,
    LinearMap.det_id, mul_one] at hdet
  exact hdet

end StabilizedDet

section DisconnectedReal

/-- Over `ℝ`, `GL(∞) = F.finiteGLInf P` is not connected (`stabilizedDet` separates `1` from a
reflection of stabilized determinant `-1`). -/
theorem not_connectedSpace_finiteGLInf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Δ : ℕ+ → ℕ} (P : NormedPerturbationClass ℝ E) (F : DeltaFlag ℝ E Δ) :
    ¬ ConnectedSpace (F.finiteGLInf P) := by
  intro hconn
  obtain ⟨xNeg, hxNeg⟩ := F.exists_stabilizedDet_eq_neg_one P
  let xOne : F.finiteGLInf P :=
    Topology.InductiveLimitUnion.ofStep _ 1 ⟨1, (F.finiteGLSubgroup P 1).one_mem⟩
  have hxOne : F.stabilizedDet P xOne = 1 := F.stabilizedDet_one P
  have himg : IsPreconnected (Set.range (F.stabilizedDet P)) := by
    rw [← Set.image_univ]
    exact isPreconnected_univ.image (F.stabilizedDet P) (F.continuous_stabilizedDet P).continuousOn
  have hzero : (0 : ℝ) ∈ Set.range (F.stabilizedDet P) := by
    have hIcc := himg.Icc_subset ⟨xNeg, hxNeg⟩ ⟨xOne, hxOne⟩
    exact hIcc ⟨by norm_num, by norm_num⟩
  obtain ⟨z, hz⟩ := hzero
  exact F.stabilizedDet_ne_zero P z hz

/-- Over `ℝ`, `GL(∞) = F.finiteGLInf P` is not path-connected. -/
theorem not_pathConnectedSpace_finiteGLInf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Δ : ℕ+ → ℕ} (P : NormedPerturbationClass ℝ E) (F : DeltaFlag ℝ E Δ) :
    ¬ PathConnectedSpace (F.finiteGLInf P) := by
  intro hpc
  exact F.not_connectedSpace_finiteGLInf P hpc.connectedSpace

end DisconnectedReal

/-! ### Section 4: Sharpness Counterexample for Full Operator Algebra (Standard Lean Axioms) -/

section Sharpness

private abbrev RealL2Seq := lp (fun _ : ℕ ↦ ℝ) 2

private def l2SwapIndex (n : ℕ) : ℕ :=
  if n % 2 = 0 then n + 1 else n - 1

private lemma l2SwapIndex_involutive : Function.Involutive l2SwapIndex := by
  intro n
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have h1 : (2 * k) % 2 = 0 := by omega
    simp [l2SwapIndex, h1]
  · simp [l2SwapIndex]

private def l2SwapEquiv : ℕ ≃ ℕ :=
  l2SwapIndex_involutive.toPerm

private lemma l2SwapEquiv_apply (n : ℕ) : l2SwapEquiv n = l2SwapIndex n := rfl

private lemma memℓp_l2Rot (x : RealL2Seq) :
    Memℓp (fun n : ℕ ↦ if n % 2 = 0 then -x (n + 1) else x (n - 1)) 2 := by
  rw [memℓp_gen_iff (by simp)]
  simp only [ENNReal.toReal_ofNat]
  have hx : Summable (fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ)) := by
    simpa [ENNReal.toReal_ofNat] using (lp.memℓp x).summable (by norm_num)
  have hrew : (fun n : ℕ ↦ ‖if n % 2 = 0 then -x (n + 1) else x (n - 1)‖ ^ (2 : ℝ)) =
      fun n ↦ ‖x (l2SwapEquiv n)‖ ^ (2 : ℝ) := by
    funext n
    by_cases h : n % 2 = 0 <;> simp [l2SwapEquiv_apply, l2SwapIndex, h]
  rw [hrew]
  exact (l2SwapEquiv.summable_iff).2 hx

private noncomputable def l2QuarterRot : RealL2Seq →L[ℝ] RealL2Seq :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ if n % 2 = 0 then -x (n + 1) else x (n - 1), memℓp_l2Rot x⟩
      map_add' := fun x y ↦ by
        ext n
        change (if n % 2 = 0 then -(x + y) (n + 1) else (x + y) (n - 1)) =
          (if n % 2 = 0 then -x (n + 1) else x (n - 1)) +
            (if n % 2 = 0 then -y (n + 1) else y (n - 1))
        simp only [FunLike.coe_add, Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun c x ↦ by
        ext n
        change (if n % 2 = 0 then -(c • x) (n + 1) else (c • x) (n - 1)) =
          c * (if n % 2 = 0 then -x (n + 1) else x (n - 1))
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> ring }
    1
    (fun x ↦ by
      rw [one_mul]
      let y : RealL2Seq := ⟨fun n ↦ if n % 2 = 0 then -x (n + 1) else x (n - 1), memℓp_l2Rot x⟩
      change ‖y‖ ≤ ‖x‖
      have htsum :
          (∑' n : ℕ, ‖y n‖ ^ (2 : ℝ)) = ∑' n : ℕ, ‖x n‖ ^ (2 : ℝ) := by
        have hrew : (fun n : ℕ ↦ ‖y n‖ ^ (2 : ℝ)) = fun n ↦ ‖x (l2SwapEquiv n)‖ ^ (2 : ℝ) := by
          funext n
          change ‖if n % 2 = 0 then -x (n + 1) else x (n - 1)‖ ^ (2 : ℝ) = _
          by_cases h : n % 2 = 0 <;> simp [l2SwapEquiv_apply, l2SwapIndex, h]
        rw [hrew]
        exact Equiv.tsum_eq l2SwapEquiv (fun n ↦ ‖x n‖ ^ (2 : ℝ))
      have hn1 : ‖y‖ = (∑' n : ℕ, ‖y n‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
        simpa [ENNReal.toReal_ofNat] using lp.norm_eq_tsum_rpow (p := 2) (by simp) y
      have hn2 : ‖x‖ = (∑' n : ℕ, ‖x n‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
        simpa [ENNReal.toReal_ofNat] using lp.norm_eq_tsum_rpow (p := 2) (by simp) x
      rw [hn1, hn2, htsum])

private lemma l2QuarterRot_apply (x : RealL2Seq) (n : ℕ) :
    l2QuarterRot x n = if n % 2 = 0 then -x (n + 1) else x (n - 1) := rfl

private lemma l2QuarterRot_comp_self : l2QuarterRot.comp l2QuarterRot = -1 := by
  ext x n
  rw [ContinuousLinearMap.comp_apply, neg_apply, one_apply_eq_self, FunLike.coe_neg, Pi.neg_apply,
    l2QuarterRot_apply, l2QuarterRot_apply, l2QuarterRot_apply]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have h1 : (2 * k) % 2 = 0 := by omega
    simp [h1]
  · have h2 : (2 * k) % 2 = 0 := by omega
    simp [h2]

private lemma memℓp_l2ShiftRight (x : RealL2Seq) :
    Memℓp (fun n : ℕ ↦ if n = 0 then 0 else x (n - 1)) 2 := by
  rw [memℓp_gen_iff (by simp)]
  simp only [ENNReal.toReal_ofNat]
  have hx : Summable (fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ)) := by
    simpa [ENNReal.toReal_ofNat] using (lp.memℓp x).summable (by norm_num)
  rw [← summable_nat_add_iff 1]
  simpa using hx

private noncomputable def l2ShiftRight : RealL2Seq →L[ℝ] RealL2Seq :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ if n = 0 then 0 else x (n - 1), memℓp_l2ShiftRight x⟩
      map_add' := fun x y ↦ by
        ext n
        change (if n = 0 then 0 else (x + y) (n - 1)) =
          (if n = 0 then 0 else x (n - 1)) + (if n = 0 then 0 else y (n - 1))
        simp only [FunLike.coe_add, Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun c x ↦ by
        ext n
        change (if n = 0 then 0 else (c • x) (n - 1)) = c * (if n = 0 then 0 else x (n - 1))
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> ring }
    1
    (fun x ↦ by
      rw [one_mul]
      let y : RealL2Seq := ⟨fun n ↦ if n = 0 then 0 else x (n - 1), memℓp_l2ShiftRight x⟩
      change ‖y‖ ≤ ‖x‖
      have hx : Summable (fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ)) := by
        simpa [ENNReal.toReal_ofNat] using (lp.memℓp x).summable (by norm_num)
      have htsum : (∑' n : ℕ, ‖y n‖ ^ (2 : ℝ)) = ∑' n : ℕ, ‖x n‖ ^ (2 : ℝ) := by
        have hsum : Summable (fun n : ℕ ↦ ‖y n‖ ^ (2 : ℝ)) := by
          simpa [ENNReal.toReal_ofNat] using (lp.memℓp y).summable (by norm_num)
        rw [← hsum.sum_add_tsum_nat_add 1]
        have hzero : ∑ i ∈ Finset.range 1, ‖y i‖ ^ (2 : ℝ) = 0 := by
          simp [y]
        have hshift : (fun n : ℕ ↦ ‖y (n + 1)‖ ^ (2 : ℝ)) = fun n ↦ ‖x n‖ ^ (2 : ℝ) := by
          funext n
          simp [y]
        rw [hzero, zero_add, hshift]
      have hn1 : ‖y‖ = (∑' n : ℕ, ‖y n‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
        simpa [ENNReal.toReal_ofNat] using lp.norm_eq_tsum_rpow (p := 2) (by simp) y
      have hn2 : ‖x‖ = (∑' n : ℕ, ‖x n‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
        simpa [ENNReal.toReal_ofNat] using lp.norm_eq_tsum_rpow (p := 2) (by simp) x
      rw [hn1, hn2, htsum])

private lemma l2ShiftRight_apply (x : RealL2Seq) (n : ℕ) :
    l2ShiftRight x n = if n = 0 then 0 else x (n - 1) := rfl

private lemma memℓp_l2ShiftLeft (x : RealL2Seq) : Memℓp (fun n : ℕ ↦ x (n + 1)) 2 := by
  rw [memℓp_gen_iff (by simp)]
  simp only [ENNReal.toReal_ofNat]
  have hx : Summable (fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ)) := by
    simpa [ENNReal.toReal_ofNat] using (lp.memℓp x).summable (by norm_num)
  exact (summable_nat_add_iff 1).2 hx

private noncomputable def l2ShiftLeft : RealL2Seq →L[ℝ] RealL2Seq :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ x (n + 1), memℓp_l2ShiftLeft x⟩
      map_add' := fun x y ↦ by
        ext n
        change (x + y) (n + 1) = x (n + 1) + y (n + 1)
        simp
      map_smul' := fun c x ↦ by
        ext n
        change (c • x) (n + 1) = c * x (n + 1)
        simp }
    1
    (fun x ↦ by
      rw [one_mul]
      let y : RealL2Seq := ⟨fun n ↦ x (n + 1), memℓp_l2ShiftLeft x⟩
      change ‖y‖ ≤ ‖x‖
      have hx : Summable (fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ)) := by
        simpa [ENNReal.toReal_ofNat] using (lp.memℓp x).summable (by norm_num)
      have hle : (∑' n : ℕ, ‖y n‖ ^ (2 : ℝ)) ≤ ∑' n : ℕ, ‖x n‖ ^ (2 : ℝ) := by
        rw [← hx.sum_add_tsum_nat_add 1]
        simp only [Finset.sum_range_one]
        exact le_add_of_nonneg_left (by positivity)
      have hn1 : ‖y‖ = (∑' n : ℕ, ‖y n‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
        simpa [ENNReal.toReal_ofNat] using lp.norm_eq_tsum_rpow (p := 2) (by simp) y
      have hn2 : ‖x‖ = (∑' n : ℕ, ‖x n‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
        simpa [ENNReal.toReal_ofNat] using lp.norm_eq_tsum_rpow (p := 2) (by simp) x
      rw [hn1, hn2]
      exact Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) hle (by positivity))

private lemma l2ShiftLeft_apply (x : RealL2Seq) (n : ℕ) : l2ShiftLeft x n = x (n + 1) := rfl

private lemma l2ShiftLeft_comp_l2ShiftRight : l2ShiftLeft.comp l2ShiftRight = 1 := by
  ext x n
  rw [ContinuousLinearMap.comp_apply, one_apply_eq_self, l2ShiftLeft_apply, l2ShiftRight_apply]
  simp

private lemma l2ShiftRight_comp_l2ShiftLeft_apply (x : RealL2Seq) (n : ℕ) :
    (l2ShiftRight.comp l2ShiftLeft) x n = if n = 0 then 0 else x n := by
  rw [ContinuousLinearMap.comp_apply, l2ShiftRight_apply]
  cases n with
  | zero => simp
  | succ k => simp [l2ShiftLeft_apply]

private noncomputable def l2RotEven (θ : ℝ) : RealL2Seq →L[ℝ] RealL2Seq :=
  Real.cos θ • 1 + Real.sin θ • l2QuarterRot

private lemma l2RotEven_mul_neg (θ : ℝ) : l2RotEven θ * l2RotEven (-θ) = 1 := by
  have hQ2 : l2QuarterRot * l2QuarterRot = -1 := l2QuarterRot_comp_self
  have hneg : l2RotEven (-θ) = Real.cos θ • 1 - Real.sin θ • l2QuarterRot := by
    simp [l2RotEven, Real.cos_neg, Real.sin_neg, neg_smul, sub_eq_add_neg]
  rw [l2RotEven, hneg, add_mul, mul_sub, mul_sub]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, hQ2, smul_neg]
  rw [sub_neg_eq_add, mul_comm (Real.sin θ) (Real.cos θ)]
  have hcomb :
      ((Real.cos θ * Real.cos θ) • (1 : RealL2Seq →L[ℝ] RealL2Seq) -
          (Real.cos θ * Real.sin θ) • l2QuarterRot) +
        ((Real.cos θ * Real.sin θ) • l2QuarterRot +
          (Real.sin θ * Real.sin θ) • 1) =
        (Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ) • 1 := by
    rw [add_smul]
    abel
  rw [hcomb, ← sq, ← sq, Real.cos_sq_add_sin_sq, one_smul]

private noncomputable def l2RotTail (θ : ℝ) : RealL2Seq →L[ℝ] RealL2Seq :=
  (1 - l2ShiftRight.comp l2ShiftLeft) + l2ShiftRight.comp ((l2RotEven θ).comp l2ShiftLeft)

private lemma l2RotTail_mul_neg (θ : ℝ) : l2RotTail θ * l2RotTail (-θ) = 1 := by
  let P0 : RealL2Seq →L[ℝ] RealL2Seq := 1 - l2ShiftRight.comp l2ShiftLeft
  have hP0_sq : P0.comp P0 = P0 := by
    ext x n
    rw [ContinuousLinearMap.comp_apply]
    simp only [P0, sub_apply, one_apply_eq_self, l2ShiftRight_comp_l2ShiftLeft_apply]
    cases n with
    | zero => simp
    | succ k => simp
  have hP0_right : P0.comp l2ShiftRight = 0 := by
    ext x n
    rw [ContinuousLinearMap.comp_apply, zero_apply, FunLike.coe_zero, Pi.zero_apply]
    simp only [P0, sub_apply, one_apply_eq_self, l2ShiftRight_comp_l2ShiftLeft_apply,
      l2ShiftRight_apply]
    cases n with
    | zero => simp
    | succ k => simp
  have hleft_P0 : l2ShiftLeft.comp P0 = 0 := by
    ext x n
    rw [ContinuousLinearMap.comp_apply, zero_apply, FunLike.coe_zero, Pi.zero_apply,
      l2ShiftLeft_apply]
    simp only [P0, sub_apply, one_apply_eq_self, l2ShiftRight_comp_l2ShiftLeft_apply]
    simp
  have hprod : l2RotTail θ * l2RotTail (-θ) =
      P0 + l2ShiftRight.comp (((l2RotEven θ * l2RotEven (-θ))).comp l2ShiftLeft) := by
    change (P0 + l2ShiftRight.comp ((l2RotEven θ).comp l2ShiftLeft)).comp
      (P0 + l2ShiftRight.comp ((l2RotEven (-θ)).comp l2ShiftLeft)) = _
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add,
      hP0_sq]
    have h1 : P0.comp (l2ShiftRight.comp ((l2RotEven (-θ)).comp l2ShiftLeft)) = 0 := by
      rw [← ContinuousLinearMap.comp_assoc, hP0_right, ContinuousLinearMap.zero_comp]
    have h2 : (l2ShiftRight.comp ((l2RotEven θ).comp l2ShiftLeft)).comp P0 = 0 := by
      rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hleft_P0,
        ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero]
    have h3 : (l2ShiftRight.comp ((l2RotEven θ).comp l2ShiftLeft)).comp
        (l2ShiftRight.comp ((l2RotEven (-θ)).comp l2ShiftLeft)) =
        l2ShiftRight.comp (((l2RotEven θ * l2RotEven (-θ))).comp l2ShiftLeft) := by
      have hassoc : (l2ShiftRight.comp ((l2RotEven θ).comp l2ShiftLeft)).comp
          (l2ShiftRight.comp ((l2RotEven (-θ)).comp l2ShiftLeft)) =
          l2ShiftRight.comp ((l2RotEven θ).comp ((l2ShiftLeft.comp l2ShiftRight).comp
            ((l2RotEven (-θ)).comp l2ShiftLeft))) := by
        ext x n
        simp [ContinuousLinearMap.comp_apply]
      rw [hassoc, l2ShiftLeft_comp_l2ShiftRight, ContinuousLinearMap.one_def,
        ContinuousLinearMap.id_comp]
      rfl
    rw [h1, h2, h3, add_zero, zero_add]
  rw [hprod, l2RotEven_mul_neg θ, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  ext x n
  simp [P0]

private noncomputable def l2UnitLoop (t : I) : (RealL2Seq →L[ℝ] RealL2Seq)ˣ :=
  let θ := (t : ℝ) * Real.pi
  { val := l2RotEven θ * l2RotTail θ
    inv := l2RotTail (-θ) * l2RotEven (-θ)
    val_inv := by
      calc (l2RotEven θ * l2RotTail θ) * (l2RotTail (-θ) * l2RotEven (-θ))
          = l2RotEven θ * ((l2RotTail θ * l2RotTail (-θ)) * l2RotEven (-θ)) := by simp [mul_assoc]
        _ = l2RotEven θ * (1 * l2RotEven (-θ)) := by rw [l2RotTail_mul_neg]
        _ = l2RotEven θ * l2RotEven (-θ) := by rw [one_mul]
        _ = 1 := l2RotEven_mul_neg θ
    inv_val := by
      calc (l2RotTail (-θ) * l2RotEven (-θ)) * (l2RotEven θ * l2RotTail θ)
          = l2RotTail (-θ) * ((l2RotEven (-θ) * l2RotEven θ) * l2RotTail θ) := by
              simp [mul_assoc]
        _ = l2RotTail (-θ) * (1 * l2RotTail θ) := by
              have h := l2RotEven_mul_neg (-θ)
              rw [neg_neg] at h
              rw [h]
        _ = l2RotTail (-θ) * l2RotTail θ := by rw [one_mul]
        _ = 1 := by
              have h := l2RotTail_mul_neg (-θ)
              rw [neg_neg] at h
              exact h }

private lemma continuous_l2UnitLoop : Continuous l2UnitLoop := by
  rw [Units.isOpenEmbedding_val.isInducing.continuous_iff]
  have hRotEven : Continuous (fun θ : ℝ ↦ l2RotEven θ) :=
    (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  have hRotTail : Continuous (fun θ : ℝ ↦ l2RotTail θ) := by
    refine continuous_const.add ?_
    have hc1 : Continuous (fun T : RealL2Seq →L[ℝ] RealL2Seq ↦ l2ShiftRight.comp T) :=
      (ContinuousLinearMap.compL ℝ RealL2Seq RealL2Seq RealL2Seq l2ShiftRight).continuous
    have hc2 : Continuous (fun T : RealL2Seq →L[ℝ] RealL2Seq ↦ T.comp l2ShiftLeft) :=
      ((ContinuousLinearMap.compL ℝ RealL2Seq RealL2Seq RealL2Seq).flip l2ShiftLeft).continuous
    exact hc1.comp (hc2.comp hRotEven)
  have hθ : Continuous (fun t : I ↦ (t : ℝ) * Real.pi) :=
    continuous_subtypeVal.mul continuous_const
  exact (hRotEven.comp hθ).mul (hRotTail.comp hθ)

private lemma l2UnitLoop_zero : l2UnitLoop 0 = 1 := by
  apply Units.ext
  change l2RotEven ((0 : ℝ) * Real.pi) * l2RotTail ((0 : ℝ) * Real.pi) = 1
  simp only [zero_mul, l2RotEven, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero,
    l2RotTail, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  exact sub_add_cancel _ _

private lemma l2UnitLoop_one_apply (x : RealL2Seq) (n : ℕ) :
    ((l2UnitLoop 1 : (RealL2Seq →L[ℝ] RealL2Seq)ˣ) : RealL2Seq →L[ℝ] RealL2Seq) x n =
      if n = 0 then -x 0 else x n := by
  change (l2RotEven ((1 : ℝ) * Real.pi) * l2RotTail ((1 : ℝ) * Real.pi)) x n = _
  rw [one_mul]
  have hEven : l2RotEven Real.pi = -1 := by
    rw [l2RotEven, Real.cos_pi, Real.sin_pi, zero_smul, add_zero, neg_one_smul]
  have hTail : l2RotTail Real.pi = (1 - (2 : ℝ) • l2ShiftRight.comp l2ShiftLeft) := by
    simp only [l2RotTail, hEven]
    ext y k
    simp only [add_apply, sub_apply, smul_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply,
      neg_apply, map_neg, smul_eq_mul]
    ring
  rw [hEven, hTail, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  simp only [neg_apply, sub_apply, smul_apply, one_apply_eq_self, smul_eq_mul,
    l2ShiftRight_comp_l2ShiftLeft_apply]
  cases n with
  | zero => simp
  | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      ring

private lemma stdHilbertBasis_zero_apply (n : ℕ) :
    (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ RealL2Seq) 0) n =
      if 0 = n then 1 else 0 := by
  let b : HilbertBasis ℕ ℝ RealL2Seq := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ RealL2Seq)
  have hb_repr : b.repr = LinearIsometryEquiv.refl ℝ RealL2Seq := rfl
  have hin : b 0 n = ⟪b 0, b n⟫_ℝ := by
    have hn : (b 0) n = (b.repr (b 0)) n := by rw [hb_repr]; rfl
    rw [hn, real_inner_comm]
    exact b.repr_apply_apply (b 0) n
  rw [hin, orthonormal_iff_ite.1 b.orthonormal 0 n]

/-- **Sharpness counterexample (under standard Lean axioms).**
Perturbation condition (3) (`Φ(E) + P = Φ(E)`) is essential for the Generalized Palais–Švarc
homotopy equivalence: if `P.FredholmGroup` (`GL_P(E)`) is replaced by the full operator-algebra
unit group `GL(ℓ²) = (ℓ² →L[ℝ] ℓ²)ˣ` (corresponding to the full algebra `⊤`, which satisfies
perturbation axioms (1) and (2) as well as completeness, but drops axiom (3)), then the canonical
inclusion `GL(∞) → GL(ℓ²)` fails to admit a homotopy inverse, even though `GL(∞) ≃ₕ GL_F(ℓ²)`
holds for finite-rank perturbations `F(ℓ²)`. -/
theorem not_homotopyEquiv_fullOpAlgebra :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    let F := hilbertBasisNatFlag (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ E))
    let P := finiteRankNormedPerturbationClass ℝ E
    let inc : C(F.finiteGLInf P, (E →L[ℝ] E)ˣ) :=
      ⟨fun x ↦ x.val.toUnit,
        (Units.isOpenEmbedding_val.isInducing.continuous_iff.2 (by
          have hfun : (Units.val ∘ fun x : F.finiteGLInf P ↦ x.val.toUnit) =
              fun x ↦ 1 + P.inclL x.val.toOffset := by
            funext x
            ext v
            simp
          rw [hfun]
          exact continuous_const.add (P.inclL.continuous.comp
            ((NormedPerturbationClass.FredholmGroup.continuous_toOffset P).comp
              (Topology.InductiveLimitUnion.continuous_val _)))))⟩
    ¬ ∃ e : F.finiteGLInf P ≃ₕ (E →L[ℝ] E)ˣ, e.toFun = inc := by
  intro E F P inc ⟨e, he⟩
  let b : HilbertBasis ℕ ℝ E := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ E)
  have hb0 : ∀ n : ℕ, (b 0) n = if n = 0 then 1 else 0 := fun n ↦ by
    simpa [eq_comm] using stdHilbertBasis_zero_apply n
  have hsmul : ∀ (r : ℝ) (x : E) (n : ℕ), (r • x) n = r * x n := fun _ _ _ ↦ rfl
  let J0 : P.FredholmGroup :=
    ⟨l2UnitLoop 1, by
      change (((l2UnitLoop 1 : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) - 1) ∈
        P.toPerturbationClass.toSubmodule
      rw [PerturbationClass.mem_toSubmodule, finiteRankNormedPerturbationClass_toPerturbationClass,
        mem_finiteRankPerturbationClass_iff]
      rw [LinearMap.hasFiniteRange_iff_range]
      have hle : (((l2UnitLoop 1 : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) - 1 : E →ₗ[ℝ] E).range ≤
          Submodule.span ℝ {b 0} := by
        rintro _ ⟨x, rfl⟩
        refine Submodule.mem_span_singleton.2 ⟨-2 * x 0, ?_⟩
        ext n
        change (-2 * x 0) * b 0 n =
          ((l2UnitLoop 1 : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) x n - x n
        rw [l2UnitLoop_one_apply, hb0 n]
        cases n with
        | zero => simp; ring
        | succ k => simp
      have hfin_span : FiniteDimensional ℝ (Submodule.span ℝ {b 0}) :=
        FiniteDimensional.span_of_finite ℝ (Set.finite_singleton (b 0))
      exact (Module.Finite.iff_fg).1
        (FiniteDimensional.of_injective (Submodule.inclusion hle)
          (Submodule.inclusion_injective hle))⟩
  have hJ0_mem : J0 ∈ F.finiteGLSubgroup P 1 := by
    rw [F.mem_finiteGLSubgroup_iff_mapsTo_and_eq_on_compl]
    have hsub1 : F.subspace 1 = Submodule.span ℝ {b 0} := by
      dsimp only [F]
      rw [hilbertBasisNatFlag_subspace]
      ext v
      constructor
      · rintro ⟨x, rfl⟩
        change b.toSchauderBasis.proj 1 x ∈ Submodule.span ℝ {b 0}
        rw [SchauderBasis.proj_apply, Finset.range_one, Finset.sum_singleton]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      · intro hv
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
        refine ⟨c • b 0, ?_⟩
        change b.toSchauderBasis.proj 1 (c • b 0) = c • b 0
        rw [map_smul, SchauderBasis.proj_apply, Finset.range_one, Finset.sum_singleton]
        have hcoord : b.toSchauderBasis.coord 0 (b 0) = 1 := by
          have := b.toSchauderBasis.ortho 0 0
          simpa using this
        rw [hcoord, one_smul]
        rfl
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · rw [hsub1] at hx ⊢
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      refine Submodule.mem_span_singleton.2 ⟨-c, ?_⟩
      ext n
      change (-c) * b 0 n = ((J0.toUnit : E →L[ℝ] E) (c • b 0)) n
      rw [map_smul, hsmul, l2UnitLoop_one_apply, hb0 n, hb0 0]
      cases n with
      | zero => simp
      | succ k => simp
    · have hcompl1 : F.compl 1 = (F.subspace 1)ᗮ :=
        hilbertBasisNatFlag_compl_eq_orthogonal b 1
      rw [hcompl1, hsub1, Submodule.mem_orthogonal_singleton_iff_inner_left] at hy
      have hy0 : y 0 = 0 := by
        have hb_repr : b.repr = LinearIsometryEquiv.refl ℝ E := rfl
        have hcoe : (b.repr y) 0 = y 0 := by rw [hb_repr]; rfl
        rw [← hcoe, b.repr_apply_apply, real_inner_comm]
        exact hy
      ext n
      change ((J0.toUnit : E →L[ℝ] E) y) n = y n
      rw [l2UnitLoop_one_apply]
      cases n with
      | zero => simp [hy0]
      | succ k => simp
  let S : ℕ+ → Set P.FredholmGroup := fun n ↦ (F.finiteGLSubgroup P n : Set P.FredholmGroup)
  let xOne : F.finiteGLInf P :=
    Topology.InductiveLimitUnion.ofStep S 1 ⟨1, (F.finiteGLSubgroup P 1).one_mem⟩
  let xJ0 : F.finiteGLInf P :=
    Topology.InductiveLimitUnion.ofStep S 1 ⟨J0, hJ0_mem⟩
  have hxOne_val : xOne.val = 1 := Topology.InductiveLimitUnion.ofStep_val 1 _
  have hxJ0_val : xJ0.val = J0 := Topology.InductiveLimitUnion.ofStep_val 1 _
  have hxJ0_mem : xJ0.val ∈ F.finiteGLSubgroup P 1 := by
    rw [hxJ0_val]
    exact hJ0_mem
  have hdetOne : F.stabilizedDet P xOne = 1 := F.stabilizedDet_one P
  have hdetJ0 : F.stabilizedDet P xJ0 = -1 := by
    rw [F.stabilizedDet_eq_det_of_mem P (n := 1) hxJ0_mem]
    have hb0_ne : b 0 ≠ 0 := by
      intro h0
      have h1 := b.orthonormal.1 0
      rw [h0, norm_zero] at h1
      exact one_ne_zero h1.symm
    have hb0_mem : b 0 ∈ F.subspace 1 := by
      dsimp only [F]
      rw [hilbertBasisNatFlag_subspace]
      refine ⟨b 0, ?_⟩
      change b.toSchauderBasis.proj 1 (b 0) = b 0
      rw [SchauderBasis.proj_apply, Finset.range_one, Finset.sum_singleton]
      have hcoord : b.toSchauderBasis.coord 0 (b 0) = 1 := by
        have := b.toSchauderBasis.ortho 0 0
        simpa using this
      rw [hcoord, one_smul]
      rfl
    let v0 : F.subspace 1 := ⟨b 0, hb0_mem⟩
    have hv0_ne : v0 ≠ 0 := by
      intro h0
      exact hb0_ne (congrArg Subtype.val h0)
    have hspan : Submodule.span ℝ {v0} = ⊤ := by
      have hdim : Module.finrank ℝ (F.subspace 1) = 1 := F.finrank_subspace 1
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [finrank_span_singleton hv0_ne, hdim]
    have hmap_eq :
        LinearMap.id +
          F.matrixSubmoduleEquiv P 1
            ⟨xJ0.val.toOffset, (F.mem_finiteGLSubgroup_iff P 1).1 hxJ0_mem⟩ =
          (-1 : ℝ) • (LinearMap.id : F.subspace 1 →ₗ[ℝ] F.subspace 1) := by
      apply LinearMap.ext
      intro z
      have hz_span : z ∈ Submodule.span ℝ {v0} := hspan ▸ Submodule.mem_top
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hz_span
      have hLHS : ((restrictSubspaceEnd F P 1 xJ0.val hxJ0_mem z : F.subspace 1) : E) =
          (J0.toUnit : E →L[ℝ] E) (c • b 0) := by
        rw [restrictSubspaceEnd_apply, hxJ0_val, ← hc]
        rfl
      have hRHS : ((((-1 : ℝ) • (LinearMap.id : F.subspace 1 →ₗ[ℝ] F.subspace 1)) z :
          F.subspace 1) : E) = (-c) • b 0 := by
        rw [← hc, LinearMap.smul_apply, LinearMap.id_apply, Submodule.coe_smul,
          Submodule.coe_smul, smul_smul, neg_one_mul]
      apply Subtype.ext
      ext n
      change ((restrictSubspaceEnd F P 1 xJ0.val hxJ0_mem z : F.subspace 1) : E) n =
        ((((-1 : ℝ) • (LinearMap.id : F.subspace 1 →ₗ[ℝ] F.subspace 1)) z :
          F.subspace 1) : E) n
      rw [hLHS, hRHS]
      rw [map_smul, hsmul, hsmul, l2UnitLoop_one_apply, hb0 n, hb0 0]
      cases n with
      | zero => simp
      | succ k => simp
    rw [hmap_eq, LinearMap.det_smul, LinearMap.det_id, F.finrank_subspace 1]
    simp
  let pathGL : Path (inc xOne) (inc xJ0) :=
    { toFun := l2UnitLoop
      continuous_toFun := continuous_l2UnitLoop
      source' := by
        rw [l2UnitLoop_zero]
        apply Units.ext
        dsimp only [inc]
        change (1 : E →L[ℝ] E) = (xOne.val.toUnit : E →L[ℝ] E)
        rw [hxOne_val]
        rfl
      target' := by
        apply Units.ext
        dsimp only [inc]
        change (l2UnitLoop 1 : E →L[ℝ] E) = (xJ0.val.toUnit : E →L[ℝ] E)
        rw [hxJ0_val] }
  let pathMid : Path (e.symm (inc xOne)) (e.symm (inc xJ0)) := pathGL.map e.symm.continuous
  obtain ⟨HL⟩ := e.left_inv
  let pathLeft1 : Path (e.symm (inc xOne)) xOne :=
    { toFun := fun t ↦ HL (t, xOne)
      continuous_toFun := HL.continuous.comp (continuous_id.prodMk continuous_const)
      source' := by
        rw [HL.apply_zero]
        change e.symm (e.toFun xOne) = e.symm (inc xOne)
        rw [he]
      target' := HL.apply_one xOne }
  let pathLeft2 : Path (e.symm (inc xJ0)) xJ0 :=
    { toFun := fun t ↦ HL (t, xJ0)
      continuous_toFun := HL.continuous.comp (continuous_id.prodMk continuous_const)
      source' := by
        rw [HL.apply_zero]
        change e.symm (e.toFun xJ0) = e.symm (inc xJ0)
        rw [he]
      target' := HL.apply_one xJ0 }
  let pathInf : Path xOne xJ0 := (pathLeft1.symm.trans pathMid).trans pathLeft2
  let detPath : I → ℝ := fun t ↦ F.stabilizedDet P (pathInf t)
  have hdet_cont : Continuous detPath :=
    (F.continuous_stabilizedDet P).comp pathInf.continuous
  have hmem0 : (0 : ℝ) ∈ Set.Icc (detPath 1) (detPath 0) := by
    have h0 : detPath 0 = 1 := by
      change F.stabilizedDet P (pathInf 0) = 1
      rw [pathInf.source]
      exact hdetOne
    have h1 : detPath 1 = -1 := by
      change F.stabilizedDet P (pathInf 1) = -1
      rw [pathInf.target]
      exact hdetJ0
    rw [h0, h1]
    constructor <;> norm_num
  have himg := intermediate_value_Icc' (a := (0 : I)) (b := (1 : I)) zero_le_one
    hdet_cont.continuousOn hmem0
  obtain ⟨t₀, -, ht₀⟩ := himg
  exact F.stabilizedDet_ne_zero P (pathInf t₀) ht₀

end Sharpness

end DeltaFlag

end ContinuousLinearMap
