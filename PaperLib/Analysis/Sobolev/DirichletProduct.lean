/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.Duality.Riesz
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Sobolev.Poincare.W1p0

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Analysis.PDE.Spectrum.Interval.Basic
import TauCeti.Analysis.PDE.Spectrum.Interval.SineBasis
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Dirichlet Gradient Inner-Product Spaces, Product Sobolev Spaces, and Matrix Multipliers

This module equips `W^{1,2}_0(Ω)` on a bounded open domain `Ω ⊆ ℝ^{d+1}` with the exact Dirichlet
gradient inner product `(∇u, ∇v)_{L^2(Ω)}`, builds the finite `ℓ²`-product spaces
`DirichletProdSpace hOmega m = (H¹₀(Ω))^m` and `L2ProdSpace Omega m = (L²(Ω))^m` together with the
compact, injective, dense-range value embedding `dirichletProdValueL`, proves the sharp Poincaré
constant `1 / (√2 * π)` on the planar unit square `unitSquare = (0, 1)^2` via one-dimensional
coordinate slicing and Fubini's theorem, constructs bounded `L^∞` matrix multiplication operators
`l2MatrixMulOp` on `L2ProdSpace` with exact transpose adjoints and Frobenius/uniform norm bounds,
and exhibits an explicit sharpness and non-self-adjoint witness on `(0, 1)^2` for `m = 2`.

## Main declarations

* `Sobolev.DirichletGradSpace`, `Sobolev.DirichletGradSpace.core`,
  `Sobolev.DirichletGradSpace.toW1p0CLE`, `Sobolev.DirichletGradSpace.valueL`:
  `H¹₀(Ω)` with the exact gradient inner product `∫_Ω ⟪∇u, ∇v⟫`, completeness, and the injective,
  compact, dense-range value embedding into `L²(Ω)`.
* `Sobolev.DirichletProdSpace`, `Sobolev.L2ProdSpace`, `Sobolev.dirichletProdValueL`,
  `Sobolev.dirichletProdValueL_injective`, `Sobolev.isCompactOperator_dirichletProdValueL`,
  `Sobolev.denseRange_dirichletProdValueL`, `Sobolev.not_finiteDimensional_l2ProdSpace`,
  `Sobolev.exists_poincare_dirichletProdSpace`:
  `m`-fold product Sobolev and `L²` Hilbert spaces with compact dense-range embedding and Poincaré
  bound.
* `Sobolev.unitSquare`, `Sobolev.unitSquare_nonempty`, `Sobolev.unitSquare_isBounded`,
  `Sobolev.two_mul_pi_sq_mul_norm_value_sq_le_norm_gradient_sq_unitSquare`,
  `Sobolev.norm_dirichletProdValueL_unitSquare_le`:
  sharp Poincaré constant `1 / (√2 * π)` on the unit square `(0, 1)^2`.
* `Sobolev.l2MatrixMulOp`, `Sobolev.adjoint_l2MatrixMulOp`,
  `Sobolev.norm_l2MatrixMulOp_le`, `Sobolev.norm_l2MatrixMulOp_le_of_bound`,
  `Sobolev.norm_l2MatrixMulOp_le_mul_of_bound`:
  bounded matrix multiplication operators on `(L²(Ω))^m`, adjoint formula, and operator-norm bounds.
* `Sobolev.unitSquareFirstMode`, `Sobolev.unitSquareWitnessVec`,
  `Sobolev.norm_dirichletProdValueL_unitSquareWitnessVec_eq`,
  `Sobolev.unitSquareWitnessMatrix`:
  concrete `m = 2` sharpness witness attaining `1 / (√2 * π)` and nontrivial non-self-adjoint
  matrix multiplication witness on `(0, 1)^2`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Chapter 5 and Section 6.5.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Chapter 9.
* Kouta Sekine, Kazuaki Tanaka, Shin'ichi Oishi, *Inverse norm estimation of perturbed Laplace
  operators and corresponding eigenvalue problems*, arXiv:1910.02200 (2019) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

namespace Sobolev

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TauCeti.PDE
  TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Real

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Private `PiLp 2` helpers -/

section PiLpHelpers

private def piLpSingleL {m : ℕ} {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (i : Fin m) : Y →L[ℝ] PiLp 2 (fun _ : Fin m ↦ Y) :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ WithLp.toLp 2 (fun j ↦ if j = i then y else 0)
      map_add' := fun _ _ ↦ PiLp.ext fun j ↦ by by_cases hj : j = i <;> simp [hj]
      map_smul' := fun _ _ ↦ PiLp.ext fun j ↦ by by_cases hj : j = i <;> simp [hj] }
    1 fun y ↦ by
      rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg y)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [PiLp.norm_sq_eq_of_L2]
      have hsum : (∑ j : Fin m, ‖if j = i then y else (0 : Y)‖ ^ 2) =
          ∑ j : Fin m, if j = i then ‖y‖ ^ 2 else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
      rw [hsum, Finset.sum_ite_eq' Finset.univ i]; simp

private theorem isCompactOperator_of_coord_eq {m : ℕ} {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : X →L[ℝ] Y} (hT : IsCompactOperator T)
    (F : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ Y))
    (hF : ∀ u i, F u i = T (u i)) : IsCompactOperator F := by
  have hsum : F =
      ∑ i : Fin m, (piLpSingleL i).comp (T.comp (PiLp.proj 2 (fun _ : Fin m ↦ X) i)) := by
    refine ContinuousLinearMap.ext fun u ↦ PiLp.ext fun j ↦ ?_
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply]
    have hfun : ∀ s : Finset (Fin m),
        (∑ i ∈ s, piLpSingleL i (T (u i))) j = ∑ i ∈ s, if j = i then T (u i) else 0 := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]; rfl
    rw [hfun Finset.univ, Finset.sum_ite_eq Finset.univ j]; simp [hF u j]
  rw [hsum]
  have hmem : ∀ s : Finset (Fin m), IsCompactOperator (fun u : PiLp 2 (fun _ : Fin m ↦ X) ↦
      (∑ i ∈ s, (piLpSingleL i).comp (T.comp (PiLp.proj 2 (fun _ : Fin m ↦ X) i))) u) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty =>
      convert isCompactOperator_zero (M₁ := PiLp 2 (fun _ : Fin m ↦ X))
        (M₂ := PiLp 2 (fun _ : Fin m ↦ Y)) using 1
      funext u; simp
    | insert a s ha ih =>
      have haK : IsCompactOperator (fun u : PiLp 2 (fun _ : Fin m ↦ X) ↦
          ((piLpSingleL a).comp (T.comp (PiLp.proj 2 (fun _ : Fin m ↦ X) a))) u) :=
        (hT.comp_clm (PiLp.proj 2 (fun _ : Fin m ↦ X) a)).clm_comp (piLpSingleL a)
      convert haK.add ih using 1; funext u; simp [Finset.sum_insert ha]
  exact hmem Finset.univ

private theorem denseRange_of_coord_eq {m : ℕ} {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : X →L[ℝ] Y} (hT : DenseRange T)
    (F : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ Y))
    (hF : ∀ u i, F u i = T (u i)) : DenseRange F := by
  rw [Metric.denseRange_iff]; intro y ε hε
  by_cases hm : m = 0
  · subst hm; refine ⟨0, ?_⟩
    have h0 : F 0 = y := PiLp.ext fun i ↦ Fin.elim0 i
    simpa [h0] using hε
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    let δ : ℝ := ε / Real.sqrt (m : ℝ)
    choose x hx using fun i : Fin m ↦
      Metric.denseRange_iff.mp hT (y i) δ (div_pos hε (Real.sqrt_pos.mpr hm_pos))
    refine ⟨WithLp.toLp 2 x, ?_⟩
    rw [dist_comm, dist_eq_norm]; refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    rw [PiLp.norm_sq_eq_of_L2]
    have hlt : ∀ i : Fin m, ‖(F (WithLp.toLp 2 x) - y) i‖ ^ 2 < δ ^ 2 := fun i ↦ by
      rw [PiLp.sub_apply, hF, WithLp.ofLp_toLp, ← dist_eq_norm, dist_comm]
      exact pow_lt_pow_left₀ (hx i) dist_nonneg two_ne_zero
    calc ∑ i : Fin m, ‖(F (WithLp.toLp 2 x) - y) i‖ ^ 2
        < ∑ _i : Fin m, δ ^ 2 :=
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩
            fun i _ ↦ hlt i
      _ = (m : ℝ) * (ε ^ 2 / (m : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, δ,
            div_pow, Real.sq_sqrt hm_pos.le]
      _ = ε ^ 2 := mul_div_cancel₀ _ hm_pos.ne'

end PiLpHelpers

/-! ### Section 1: `DirichletGradSpace` (`H¹₀(Ω)` with exact gradient inner product) -/

section DirichletGrad

/-- The zero-boundary Sobolev space `H¹₀(Ω) = W^{1,2}_0(Ω)` on a bounded open set
`Ω ⊆ ℝ^{d+1}`, equipped with the exact Dirichlet gradient inner product
`(u, v) ↦ ∫_Ω ⟪∇u, ∇v⟫` and norm `‖∇u‖_{L²(Ω)}`. -/
@[ext]
structure DirichletGradSpace {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) where
  /-- The underlying element of `W^{1,2}_0(Ω)`. -/
  toW1p0 : W1p0 volume Omega 2

namespace DirichletGradSpace

section Algebraic

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
  {hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))}

/-- Zero element of `DirichletGradSpace hOmega`. -/
instance instZero : Zero (DirichletGradSpace hOmega) := ⟨⟨0⟩⟩

/-- Addition on `DirichletGradSpace hOmega`. -/
instance instAdd : Add (DirichletGradSpace hOmega) := ⟨fun u v ↦ ⟨u.toW1p0 + v.toW1p0⟩⟩

/-- Negation on `DirichletGradSpace hOmega`. -/
instance instNeg : Neg (DirichletGradSpace hOmega) := ⟨fun u ↦ ⟨-u.toW1p0⟩⟩

/-- Subtraction on `DirichletGradSpace hOmega`. -/
instance instSub : Sub (DirichletGradSpace hOmega) := ⟨fun u v ↦ ⟨u.toW1p0 - v.toW1p0⟩⟩

/-- Real scalar multiplication on `DirichletGradSpace hOmega`. -/
instance instSMul : SMul ℝ (DirichletGradSpace hOmega) := ⟨fun c u ↦ ⟨c • u.toW1p0⟩⟩

@[simp, grind =] theorem zero_toW1p0 : (0 : DirichletGradSpace hOmega).toW1p0 = 0 := rfl

@[simp, grind =] theorem add_toW1p0 (u v : DirichletGradSpace hOmega) :
    (u + v).toW1p0 = u.toW1p0 + v.toW1p0 := rfl

@[simp, grind =] theorem neg_toW1p0 (u : DirichletGradSpace hOmega) :
    (-u).toW1p0 = -u.toW1p0 := rfl

@[simp, grind =] theorem sub_toW1p0 (u v : DirichletGradSpace hOmega) :
    (u - v).toW1p0 = u.toW1p0 - v.toW1p0 := rfl

@[simp, grind =] theorem smul_toW1p0 (c : ℝ) (u : DirichletGradSpace hOmega) :
    (c • u).toW1p0 = c • u.toW1p0 := rfl

/-- Additive commutative group structure on `DirichletGradSpace hOmega`. -/
instance instAddCommGroup : AddCommGroup (DirichletGradSpace hOmega) where
  add_assoc _ _ _ := DirichletGradSpace.ext (add_assoc _ _ _)
  zero_add _ := DirichletGradSpace.ext (zero_add _)
  add_zero _ := DirichletGradSpace.ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := DirichletGradSpace.ext (neg_add_cancel _)
  add_comm _ _ := DirichletGradSpace.ext (add_comm _ _)
  sub_eq_add_neg _ _ := DirichletGradSpace.ext (sub_eq_add_neg _ _)

/-- Real vector space structure on `DirichletGradSpace hOmega`. -/
instance instModuleReal : Module ℝ (DirichletGradSpace hOmega) where
  one_smul _ := DirichletGradSpace.ext (one_smul _ _)
  mul_smul _ _ _ := DirichletGradSpace.ext (mul_smul _ _ _)
  smul_zero _ := DirichletGradSpace.ext (smul_zero _)
  smul_add _ _ _ := DirichletGradSpace.ext (smul_add _ _ _)
  add_smul _ _ _ := DirichletGradSpace.ext (add_smul _ _ _)
  zero_smul _ := DirichletGradSpace.ext (zero_smul _ _)

end Algebraic

section InnerProduct

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
  (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))

private theorem exists_poincare_w1p0
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p0 volume Omega 2,
      ‖W1p.value (u : W1p volume Omega 2)‖ ≤ C * ‖W1p.gradient (u : W1p volume Omega 2)‖ := by
  obtain ⟨r, hr⟩ := hOmega.subset_ball (0 : EuclideanSpace ℝ (Fin (d + 1)))
  let R : ℝ := max r 1
  have hsub : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆ Metric.ball 0 R :=
    hr.trans (Metric.ball_subset_ball (le_max_left r 1))
  refine ⟨2 * R, by dsimp only [R]; positivity, fun u ↦ ?_⟩
  exact W1p.norm_value_le_mul_norm_gradient_of_subset_ball (p := 2) hsub u.property

/-- Inner-product core on `DirichletGradSpace hOmega` given by the Dirichlet gradient integral
`∫_Ω ⟪∇u, ∇v⟫`. -/
@[expose, instance_reducible]
def core : InnerProductSpace.Core ℝ (DirichletGradSpace hOmega) where
  inner u v :=
    ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      ⟪W1p.gradient (u.toW1p0 : W1p volume Omega 2) x,
        W1p.gradient (v.toW1p0 : W1p volume Omega 2) x⟫_ℝ
  conj_inner_symm u v := by
    rw [conj_trivial]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ real_inner_comm _ _)
  re_inner_nonneg u := by
    rw [RCLike.re_to_real, ← W1p0.dirichletForm_apply, W1p0.dirichletForm_apply_self]
    exact sq_nonneg _
  add_left u v w := by
    simp only [← W1p0.dirichletForm_apply, add_toW1p0, map_add, add_apply]
  smul_left u v r := by
    simp only [← W1p0.dirichletForm_apply, smul_toW1p0, map_smul, smul_apply,
      smul_eq_mul, conj_trivial]
  definite u hu := by
    rw [← W1p0.dirichletForm_apply, W1p0.dirichletForm_apply_self, sq_eq_zero_iff] at hu
    obtain ⟨C, _, hC⟩ := exists_poincare_w1p0 hOmega
    have hval0 : ‖W1p.value (u.toW1p0 : W1p volume Omega 2)‖ = 0 :=
      le_antisymm (by simpa [hu] using hC u.toW1p0) (norm_nonneg _)
    have hval : W1p.value (u.toW1p0 : W1p volume Omega 2) =
        W1p.value (0 : W1p volume Omega 2) :=
      (norm_eq_zero.mp hval0).trans W1p.value.map_zero.symm
    exact DirichletGradSpace.ext (Subtype.ext (W1p.ext_value hval))

/-- Normed additive group structure on `DirichletGradSpace hOmega` induced by the Dirichlet
gradient norm. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (DirichletGradSpace hOmega) :=
  (core hOmega).toNormedAddCommGroup

/-- Hilbert inner-product structure on `DirichletGradSpace hOmega`. -/
noncomputable instance instInnerProductSpace :
    InnerProductSpace ℝ (DirichletGradSpace hOmega) where
  inner := (core hOmega).inner
  norm_smul_le r u := by
    have hinner : (core hOmega).inner (r • u) (r • u) = r * r * (core hOmega).inner u u := by
      rw [(core hOmega).smul_left, ← (core hOmega).conj_inner_symm, (core hOmega).smul_left]
      simp only [conj_trivial, mul_assoc]
    change √((core hOmega).inner (r • u) (r • u)) ≤ ‖r‖ * √((core hOmega).inner u u)
    rw [hinner, ← sq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
  norm_sq_eq_re_inner u := by
    change √((core hOmega).inner u u) ^ 2 = (core hOmega).inner u u
    exact Real.sq_sqrt ((core hOmega).re_inner_nonneg u)
  conj_inner_symm := (core hOmega).conj_inner_symm
  add_left := (core hOmega).add_left
  smul_left := (core hOmega).smul_left

/-- Explicit integral formula for the Dirichlet gradient inner product on `DirichletGradSpace`. -/
theorem inner_def (u v : DirichletGradSpace hOmega) :
    ⟪u, v⟫_ℝ =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
        ⟪W1p.gradient (u.toW1p0 : W1p volume Omega 2) x,
          W1p.gradient (v.toW1p0 : W1p volume Omega 2) x⟫_ℝ := rfl

/-- The inner product on `DirichletGradSpace` agrees with `TauCeti.W1p0.dirichletForm`. -/
@[simp, grind =]
theorem inner_eq_dirichletForm (u v : DirichletGradSpace hOmega) :
    ⟪u, v⟫_ℝ = W1p0.dirichletForm volume Omega u.toW1p0 v.toW1p0 := by
  change (core hOmega).inner u v = _
  exact (W1p0.dirichletForm_apply u.toW1p0 v.toW1p0).symm

/-- The squared norm on `DirichletGradSpace` equals `‖∇u‖_{L²(Ω)}^2`. -/
@[grind =]
theorem norm_sq_eq_norm_gradient_sq (u : DirichletGradSpace hOmega) :
    ‖u‖ ^ 2 = ‖W1p.gradient (u.toW1p0 : W1p volume Omega 2)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_dirichletForm hOmega u u,
    W1p0.dirichletForm_apply_self]

/-- The norm on `DirichletGradSpace` equals `‖∇u‖_{L²(Ω)}`. -/
@[simp, grind =]
theorem norm_eq_norm_gradient (u : DirichletGradSpace hOmega) :
    ‖u‖ = ‖W1p.gradient (u.toW1p0 : W1p volume Omega 2)‖ :=
  (sq_eq_sq₀ (norm_nonneg u) (norm_nonneg _)).mp (norm_sq_eq_norm_gradient_sq hOmega u)

/-- The Dirichlet gradient norm is bounded by the full `W^{1,2}_0` graph norm. -/
theorem norm_le_norm_toW1p0 (u : DirichletGradSpace hOmega) : ‖u‖ ≤ ‖u.toW1p0‖ := by
  rw [norm_eq_norm_gradient hOmega u, ← Submodule.norm_coe]
  exact W1p.norm_gradient_le (u.toW1p0 : W1p volume Omega 2)

/-- Poincaré equivalence on `DirichletGradSpace`: the full `W^{1,2}_0` graph norm is controlled by
a positive multiple of the Dirichlet gradient norm. -/
theorem exists_norm_toW1p0_le_mul_norm :
    ∃ K : ℝ, 0 < K ∧ ∀ u : DirichletGradSpace hOmega, ‖u.toW1p0‖ ≤ K * ‖u‖ := by
  obtain ⟨C, _, hpoinc⟩ := exists_poincare_w1p0 hOmega
  refine ⟨Real.sqrt (C ^ 2 + 1), Real.sqrt_pos.mpr (by positivity), fun u ↦ ?_⟩
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))
  have h1 : ‖u.toW1p0‖ ^ 2 =
      ‖W1p.value (u.toW1p0 : W1p volume Omega 2)‖ ^ 2 +
        ‖W1p.gradient (u.toW1p0 : W1p volume Omega 2)‖ ^ 2 := by
    rw [← Submodule.norm_coe]
    exact W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq _
  have hval : ‖W1p.value (u.toW1p0 : W1p volume Omega 2)‖ ^ 2 ≤ C ^ 2 * ‖u‖ ^ 2 := by
    rw [norm_sq_eq_norm_gradient_sq hOmega u]
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hpoinc u.toW1p0) 2
  calc ‖u.toW1p0‖ ^ 2
      = ‖W1p.value (u.toW1p0 : W1p volume Omega 2)‖ ^ 2 + ‖u‖ ^ 2 :=
        h1.trans (congrArg (_ + ·) (norm_sq_eq_norm_gradient_sq hOmega u).symm)
    _ ≤ C ^ 2 * ‖u‖ ^ 2 + 1 * ‖u‖ ^ 2 := by
        rw [one_mul]; exact add_le_add hval le_rfl
    _ = (Real.sqrt (C ^ 2 + 1) * ‖u‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring

/-- Canonical continuous linear equivalence `DirichletGradSpace hOmega ≃L[ℝ] W1p0 volume Omega 2`
witnessing topological equivalence of the Dirichlet gradient norm and the full `H¹` norm. -/
@[expose]
def toW1p0CLE : DirichletGradSpace hOmega ≃L[ℝ] W1p0 volume Omega 2 :=
  let K : ℝ := Classical.choose (exists_norm_toW1p0_le_mul_norm hOmega)
  let hK := Classical.choose_spec (exists_norm_toW1p0_le_mul_norm hOmega)
  { toFun := fun u ↦ u.toW1p0
    invFun := fun v ↦ ⟨v⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    continuous_toFun := AddMonoidHomClass.continuous_of_bound
      ({ toFun := fun u ↦ u.toW1p0, map_add' := fun _ _ ↦ rfl,
         map_smul' := fun _ _ ↦ rfl } : DirichletGradSpace hOmega →ₗ[ℝ] W1p0 volume Omega 2)
      K hK.2
    continuous_invFun := AddMonoidHomClass.continuous_of_bound
      ({ toFun := fun v ↦ (⟨v⟩ : DirichletGradSpace hOmega), map_add' := fun _ _ ↦ rfl,
         map_smul' := fun _ _ ↦ rfl } : W1p0 volume Omega 2 →ₗ[ℝ] DirichletGradSpace hOmega)
      1 fun v ↦ by simpa using norm_le_norm_toW1p0 hOmega ⟨v⟩ }

@[simp, grind =]
theorem toW1p0CLE_apply (u : DirichletGradSpace hOmega) : toW1p0CLE hOmega u = u.toW1p0 := rfl

@[simp, grind =]
theorem toW1p0CLE_symm_apply (v : W1p0 volume Omega 2) :
    ((toW1p0CLE hOmega).symm v).toW1p0 = v := rfl

/-- The inverse of `toW1p0CLE` is a norm contraction. -/
theorem norm_toW1p0CLE_symm_le (v : W1p0 volume Omega 2) :
    ‖(toW1p0CLE hOmega).symm v‖ ≤ ‖v‖ :=
  norm_le_norm_toW1p0 hOmega ((toW1p0CLE hOmega).symm v)

/-- Completeness of `DirichletGradSpace hOmega`, transferred from `W^{1,2}_0(Ω)` along
`toW1p0CLE`. -/
noncomputable instance instCompleteSpace : CompleteSpace (DirichletGradSpace hOmega) :=
  (completeSpace_congr (e := (toW1p0CLE hOmega).toEquiv)
    ((toW1p0CLE hOmega).toContinuousLinearMap.isUniformEmbedding_of_bound
      (K := 1) fun u ↦ by
        simpa only [NNReal.coe_one, one_mul, ContinuousLinearEquiv.coe_coe,
          toW1p0CLE_apply] using norm_le_norm_toW1p0 hOmega u)).mpr inferInstance

/-- The canonical continuous linear value embedding `DirichletGradSpace hOmega →L[ℝ] L²(Ω)`. -/
@[expose]
def valueL :
    DirichletGradSpace hOmega →L[ℝ]
      Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
  W1p0.valueL.comp (toW1p0CLE hOmega).toContinuousLinearMap

/-- Explicit composition formula for `DirichletGradSpace.valueL`. -/
theorem valueL_def :
    valueL hOmega = W1p0.valueL.comp (toW1p0CLE hOmega).toContinuousLinearMap := rfl

@[simp, grind =]
theorem valueL_apply (u : DirichletGradSpace hOmega) :
    valueL hOmega u = W1p.value (u.toW1p0 : W1p volume Omega 2) := by
  simp [valueL_def]

/-- The canonical value embedding `DirichletGradSpace.valueL` is injective. -/
theorem valueL_injective : Function.Injective (valueL hOmega) := by
  intro u v huv; rw [valueL_apply, valueL_apply] at huv
  exact DirichletGradSpace.ext (Subtype.ext (W1p.ext_value huv))

/-- By Rellich--Kondrachov, `DirichletGradSpace.valueL` is a compact operator. -/
theorem isCompactOperator_valueL : IsCompactOperator (valueL hOmega) := by
  rw [valueL_def]
  exact (W1p0.isCompactOperator_valueL (by simp) hOmega).comp_clm
    (toW1p0CLE hOmega).toContinuousLinearMap

/-- `DirichletGradSpace.valueL` has dense range in `L²(Ω)`. -/
theorem denseRange_valueL : DenseRange (valueL hOmega) := by
  rw [valueL_def, ContinuousLinearMap.coe_comp]
  exact W1p0.denseRange_valueL_two.comp (toW1p0CLE hOmega).surjective.denseRange
    W1p0.valueL.continuous

/-- Poincaré inequality on `DirichletGradSpace hOmega`: there exists `C_p > 0` such that
`‖valueL u‖ ≤ C_p * ‖u‖` for all `u`. -/
theorem exists_poincare :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ u : DirichletGradSpace hOmega, ‖valueL hOmega u‖ ≤ C_p * ‖u‖ := by
  obtain ⟨C_p, hCp, hbound⟩ := exists_poincare_w1p0 hOmega
  refine ⟨C_p, hCp, fun u ↦ ?_⟩
  rw [valueL_apply, norm_eq_norm_gradient]
  exact hbound u.toW1p0

end InnerProduct

end DirichletGradSpace

end DirichletGrad

/-! ### Section 2: Product Spaces `DirichletProdSpace` and `L2ProdSpace` -/

section ProductSpaces

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}

/-- The `m`-fold `ℓ²`-product of the Dirichlet gradient space `H¹₀(Ω)`. -/
abbrev DirichletProdSpace
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) (m : ℕ) :=
  PiLp 2 (fun _ : Fin m ↦ DirichletGradSpace hOmega)

/-- The `m`-fold `ℓ²`-product of `L²(Ω)`. -/
abbrev L2ProdSpace (Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))) (m : ℕ) :=
  PiLp 2 (fun _ : Fin m ↦ Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))

/-- The componentwise continuous linear value embedding
`DirichletProdSpace hOmega m →L[ℝ] L2ProdSpace Omega m`. -/
@[expose]
def dirichletProdValueL
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) (m : ℕ) :
    DirichletProdSpace hOmega m →L[ℝ] L2ProdSpace Omega m :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 (fun i ↦ DirichletGradSpace.valueL hOmega (u i))
      map_add' := fun u v ↦ PiLp.ext fun i ↦ map_add (DirichletGradSpace.valueL hOmega) (u i) (v i)
      map_smul' := fun c u ↦ PiLp.ext fun i ↦
        map_smul (DirichletGradSpace.valueL hOmega) c (u i) }
    ‖DirichletGradSpace.valueL hOmega‖ fun u ↦ le_of_sq_le_sq (by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        (pow_le_pow_left₀ (norm_nonneg _) ((DirichletGradSpace.valueL hOmega).le_opNorm (u i)) 2
          ).trans_eq (mul_pow _ _ 2))
      (mul_nonneg (norm_nonneg (DirichletGradSpace.valueL hOmega)) (norm_nonneg u))

@[simp, grind =]
theorem dirichletProdValueL_apply
    {hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))} {m : ℕ}
    (u : DirichletProdSpace hOmega m) (i : Fin m) :
    dirichletProdValueL hOmega m u i = DirichletGradSpace.valueL hOmega (u i) := rfl

/-- The product value embedding `dirichletProdValueL` is injective. -/
theorem dirichletProdValueL_injective
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) (m : ℕ) :
    Function.Injective (dirichletProdValueL hOmega m) := fun _ _ huv ↦
  PiLp.ext fun i ↦ DirichletGradSpace.valueL_injective hOmega (congrArg (fun w ↦ w i) huv)

/-- By Rellich--Kondrachov, `dirichletProdValueL` is a compact operator. -/
theorem isCompactOperator_dirichletProdValueL
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) (m : ℕ) :
    IsCompactOperator (dirichletProdValueL hOmega m) :=
  isCompactOperator_of_coord_eq (DirichletGradSpace.isCompactOperator_valueL hOmega)
    (dirichletProdValueL hOmega m) (fun u i ↦ dirichletProdValueL_apply u i)

/-- The product value embedding `dirichletProdValueL` has dense range in `L2ProdSpace Omega m`.
-/
theorem denseRange_dirichletProdValueL
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) (m : ℕ) :
    DenseRange (dirichletProdValueL hOmega m) :=
  denseRange_of_coord_eq (DirichletGradSpace.denseRange_valueL hOmega)
    (dirichletProdValueL hOmega m) (fun u i ↦ dirichletProdValueL_apply u i)

/-- Whenever `Ω` is nonempty and `m ≥ 1` (`[NeZero m]`), `L2ProdSpace Omega m` is
infinite-dimensional. -/
theorem not_finiteDimensional_l2ProdSpace
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    (m : ℕ) [NeZero m] :
    ¬ FiniteDimensional ℝ (L2ProdSpace Omega m) := by
  intro hfin
  let p0 : L2ProdSpace Omega m →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m ↦
      Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) (0 : Fin m))
  have hsurj : Function.Surjective p0 :=
    fun y ↦ ⟨WithLp.toLp 2 (fun i : Fin m ↦ if i = 0 then y else 0), by simp [p0]⟩
  have hfin0 : FiniteDimensional ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :=
    Module.Finite.of_surjective p0 hsurj
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin (d + 1))) :=
    ⟨⟨0, EuclideanSpace.single 0 1, fun h ↦ by
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ x 0) h; simp at h0⟩⟩
  exact L2.not_finiteDimensional_restrict_of_isOpen (𝕜 := ℝ) volume Omega.isOpen hOmega_ne hfin0

/-- Poincaré inequality on `DirichletProdSpace hOmega m`: there exists `C_p > 0` such that
`‖dirichletProdValueL hOmega m u‖ ≤ C_p * ‖u‖` for all `u`. -/
theorem exists_poincare_dirichletProdSpace
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) (m : ℕ) :
    ∃ C_p : ℝ, 0 < C_p ∧
      ∀ u : DirichletProdSpace hOmega m, ‖dirichletProdValueL hOmega m u‖ ≤ C_p * ‖u‖ := by
  obtain ⟨C_p, hCp, hbound⟩ := DirichletGradSpace.exists_poincare hOmega
  refine ⟨C_p, hCp, fun u ↦ le_of_sq_le_sq ?_ (mul_nonneg hCp.le (norm_nonneg u))⟩
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ by
    rw [dirichletProdValueL_apply]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hbound (u i)) 2).trans_eq (mul_pow _ _ 2)

end ProductSpaces

/-! ### Section 3: Sharp Poincaré Constant `1 / (√2 * π)` on `unitSquare = (0, 1)^2` -/

section UnitSquarePoincare

/-- The planar open unit square `(0, 1)^2 ⊆ EuclideanSpace ℝ (Fin 2)`. -/
def unitSquare : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x | x 0 ∈ Ioo 0 1 ∧ x 1 ∈ Ioo 0 1}, by
    have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := PiLp.continuous_apply 2 _ 0
    have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := PiLp.continuous_apply 2 _ 1
    exact (isOpen_Ioo.preimage hc0).inter (isOpen_Ioo.preimage hc1)⟩

/-- Carrier set characterization for `unitSquare`. -/
theorem coe_unitSquare :
    (unitSquare : Set (EuclideanSpace ℝ (Fin 2))) = {x | x 0 ∈ Ioo 0 1 ∧ x 1 ∈ Ioo 0 1} := by
  rfl

@[simp, grind =]
theorem mem_unitSquare_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ unitSquare ↔ x 0 ∈ Ioo 0 1 ∧ x 1 ∈ Ioo 0 1 := by
  rfl

/-- The open unit square `(0, 1)^2` is nonempty. -/
theorem unitSquare_nonempty : (unitSquare : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  ⟨WithLp.toLp 2 ![1 / 2, 1 / 2], by
    change (1 / 2 : ℝ) ∈ Ioo 0 1 ∧ (1 / 2 : ℝ) ∈ Ioo 0 1
    constructor <;> constructor <;> norm_num⟩

/-- The open unit square `(0, 1)^2` is bounded. -/
theorem unitSquare_isBounded : IsBounded (unitSquare : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨2, fun x hx ↦ ?_⟩
  rw [EuclideanSpace.norm_eq]; refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩; rw [Fin.sum_univ_two]
  have h0 : ‖x 0‖ ^ 2 ≤ 1 := by rw [Real.norm_eq_abs, sq_abs]; nlinarith [hx.1.1, hx.1.2]
  have h1 : ‖x 1‖ ^ 2 ≤ 1 := by rw [Real.norm_eq_abs, sq_abs]; nlinarith [hx.2.1, hx.2.2]
  linarith

private def squareSliceChart (i : Fin 2) :
    (ℝ × (Fin 1 → ℝ)) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) i).symm.trans
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private theorem measurePreserving_squareSliceChart (i : Fin 2) :
    MeasurePreserving (squareSliceChart i)
      ((volume : Measure ℝ).prod (volume : Measure (Fin 1 → ℝ)))
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) i).symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin 1 → ℝ)))
      (volume : Measure (Fin 2 → ℝ)) := by
    simpa [volume_pi] using
      (measurePreserving_piFinSuccAbove (fun _ : Fin 2 ↦ (volume : Measure ℝ)) i).symm
  exact (PiLp.volume_preserving_toLp (Fin 2)).comp h1

private def lineToSquare (i : Fin 2) (y : Fin 1 → ℝ) (z : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (i.insertNth (z 0) y)

private theorem lineToSquare_eq_add_smul (i : Fin 2) (y : Fin 1 → ℝ)
    (z : EuclideanSpace ℝ (Fin 1)) :
    lineToSquare i y z =
      WithLp.toLp 2 (i.insertNth (0 : ℝ) y) + z 0 • EuclideanSpace.single i (1 : ℝ) := by
  have hpi : i.insertNth (z 0) y = i.insertNth (0 : ℝ) y + z 0 • Pi.single i (1 : ℝ) := by
    funext j; refine Fin.succAboveCases i ?_ ?_ j <;> simp
  simp [lineToSquare, hpi]

private theorem hasFDerivAt_lineToSquare (i : Fin 2) (y : Fin 1 → ℝ)
    (z : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (lineToSquare i y) ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight
      (EuclideanSpace.single i (1 : ℝ))) z := by
  rw [show lineToSquare i y = fun w : EuclideanSpace ℝ (Fin 1) ↦
      WithLp.toLp 2 (i.insertNth (0 : ℝ) y) +
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) w) • EuclideanSpace.single i (1 : ℝ) from
    funext (lineToSquare_eq_add_smul i y)]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.smul_const
    (EuclideanSpace.single i (1 : ℝ))).const_add _

private theorem contDiff_lineToSquare (i : Fin 2) (y : Fin 1 → ℝ) :
    ContDiff ℝ ∞ (lineToSquare i y) := by
  rw [show lineToSquare i y = fun w : EuclideanSpace ℝ (Fin 1) ↦
      WithLp.toLp 2 (i.insertNth (0 : ℝ) y) +
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) w) • EuclideanSpace.single i (1 : ℝ) from
    funext (lineToSquare_eq_add_smul i y)]
  exact contDiff_const.add
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.smul contDiff_const)

private theorem integrable_fderiv_apply_sq (φ : 𝓓(unitSquare, ℝ)) (i : Fin 2) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single i (1 : ℝ))) ^ 2)
      volume :=
  ((continuous_pow 2).comp
    ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
    ).integrable_of_hasCompactSupport
    ((φ.hasCompactSupport.fderiv ℝ).comp_left
      (g := fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ (L (EuclideanSpace.single i (1 : ℝ))) ^ 2)
      (by simp))

private theorem integral_eq_integral_lineEquiv1D (f : EuclideanSpace ℝ (Fin 1) → ℝ) :
    ∫ z : EuclideanSpace ℝ (Fin 1), f z =
      ∫ t : ℝ, f ((OrthonormalBasis.singleton (Fin 1) ℝ).repr t) :=
  ((OrthonormalBasis.singleton (Fin 1) ℝ).measurePreserving_repr.integral_comp
    (OrthonormalBasis.singleton (Fin 1) ℝ).repr.toHomeomorph.measurableEmbedding f).symm

private theorem lineEquiv1D_apply_zero (t : ℝ) :
    (OrthonormalBasis.singleton (Fin 1) ℝ).repr t 0 = t := by
  simp

private def sliceTestFun (φ : 𝓓(unitSquare, ℝ)) (i : Fin 2) (y : Fin 1 → ℝ) :
    𝓓(intervalDomain 0 1, ℝ) :=
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ φ (lineToSquare i y z)
  have hgsupp : tsupport g ⊆ (intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))) :=
    (tsupport_comp_subset_preimage φ (contDiff_lineToSquare i y).continuous).trans fun z hz ↦ by
      have hsq : lineToSquare i y z ∈ unitSquare := φ.tsupport_subset hz
      have hzi : (lineToSquare i y z) i ∈ Ioo 0 1 := by fin_cases i <;> [exact hsq.1; exact hsq.2]
      simpa [lineToSquare, mem_intervalDomain] using hzi
  have hgcp : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun z hz ↦ by
      have hmem : z ∈ (intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))) :=
        hgsupp (subset_tsupport _ hz)
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp only [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      rw [SetLike.mem_coe, mem_intervalDomain] at hmem
      exact abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  ⟨g, φ.contDiff.comp (contDiff_lineToSquare i y), hgcp, hgsupp⟩

private theorem energyFormH1_one_zero_zero_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Omega : Opens (EuclideanSpace ℝ ι)} (u : W1p volume Omega 2) :
    energyFormH1 (fun _ ↦ 1) 0 0 u u = ‖W1p.gradient u‖ ^ 2 := by
  rw [energyFormH1_zero_zero_eq_setIntegral, ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [matrixBilinearForm_apply, Matrix.one_mulVec, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

private theorem slice_ineq_line (φ : 𝓓(unitSquare, ℝ)) (i : Fin 2) (y : Fin 1 → ℝ) :
    Real.pi ^ 2 * ∫ t : ℝ, (φ (squareSliceChart i (t, y))) ^ 2 ≤
      ∫ t : ℝ, (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
        (squareSliceChart i (t, y)) (EuclideanSpace.single i (1 : ℝ))) ^ 2 := by
  let ψ := sliceTestFun φ i y
  let u : W1p0 volume (intervalDomain 0 1) 2 :=
    ⟨W1p.ofTestFunctionₗ volume (intervalDomain 0 1) 2 ψ,
      W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩
  have hpoinc := (isGreatest_mul_norm_value_sq_le_energyFormH1_intervalDomain zero_lt_one).1 u
  have hval : ‖W1p.value (u : W1p volume (intervalDomain 0 1) 2)‖ ^ 2 =
      ∫ t : ℝ, (φ (squareSliceChart i (t, y))) ^ 2 := by
    rw [← W1p.integral_value_sq_eq_norm_value_sq]
    have hae : ∫ z in intervalDomain 0 1,
          W1p.value (u : W1p volume (intervalDomain 0 1) 2) z ^ 2 =
        ∫ z in intervalDomain 0 1, (ψ z) ^ 2 :=
      integral_congr_ae ((W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) ψ).mono
        fun z hz ↦ by dsimp only [u]; rw [hz])
    rw [hae, setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hz (ψ.tsupport_subset h))]]
    rw [integral_eq_integral_lineEquiv1D]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    simp [ψ, sliceTestFun, squareSliceChart, lineToSquare, lineEquiv1D_apply_zero t]
  have henergy :
      energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume (intervalDomain 0 1) 2)
          (u : W1p volume (intervalDomain 0 1) 2) =
        ∫ t : ℝ, (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
          (squareSliceChart i (t, y)) (EuclideanSpace.single i (1 : ℝ))) ^ 2 := by
    rw [energyFormH1_one_zero_zero_self, ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    have hae : ∫ z in intervalDomain 0 1,
          ‖W1p.gradient (u : W1p volume (intervalDomain 0 1) 2) z‖ ^ 2 =
        ∫ z in intervalDomain 0 1, ‖_root_.gradient (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) z‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume)
        (Omega := intervalDomain 0 1) 2 ψ] with z hz
      dsimp only [u]; rw [W1p.gradient_ofTestFunctionₗ, hz]
    rw [hae, setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        rw [gradient_of_notMem_tsupport fun h ↦ hz (ψ.tsupport_subset h), norm_zero,
          zero_pow two_ne_zero]]
    have hderiv : ∀ z : EuclideanSpace ℝ (Fin 1),
        ‖_root_.gradient (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) z‖ ^ 2 =
          (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (lineToSquare i y z)
            (EuclideanSpace.single i (1 : ℝ))) ^ 2 := fun z ↦ by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
      have h0 : _root_.gradient (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) z 0 =
          ⟪_root_.gradient (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) z,
            EuclideanSpace.single (0 : Fin 1) (1 : ℝ)⟫_ℝ := by
        simp only [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
      rw [h0, inner_gradient_left]
      have hcomp : HasFDerivAt (ψ : EuclideanSpace ℝ (Fin 1) → ℝ)
          ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (lineToSquare i y z)).comp
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight
              (EuclideanSpace.single i (1 : ℝ)))) z :=
        (φ.contDiff.differentiable (by simp) _).hasFDerivAt.comp z
          (hasFDerivAt_lineToSquare i y z)
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply]
      simp [EuclideanSpace.proj]
    simp_rw [hderiv, integral_eq_integral_lineEquiv1D]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    simp [squareSliceChart, lineToSquare, lineEquiv1D_apply_zero t]
  rw [hval, henergy] at hpoinc
  simpa only [sub_zero, div_one] using hpoinc

private theorem slice_ineq_coord (φ : 𝓓(unitSquare, ℝ)) (i : Fin 2) :
    Real.pi ^ 2 * ∫ x : EuclideanSpace ℝ (Fin 2), (φ x) ^ 2 ≤
      ∫ x : EuclideanSpace ℝ (Fin 2),
        (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single i (1 : ℝ))) ^ 2 := by
  let L : ℝ × (Fin 1 → ℝ) → ℝ := fun z ↦ (φ (squareSliceChart i z)) ^ 2
  let R : ℝ × (Fin 1 → ℝ) → ℝ := fun z ↦
    (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (squareSliceChart i z)
      (EuclideanSpace.single i (1 : ℝ))) ^ 2
  have hmp := measurePreserving_squareSliceChart i
  have hgL : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (φ x) ^ 2) volume :=
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ (φ x) ^ 2
      ).integrable_of_hasCompactSupport
      (φ.hasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp))
  have hLint : Integrable L ((volume : Measure ℝ).prod (volume : Measure (Fin 1 → ℝ))) :=
    (hmp.integrable_comp_emb (squareSliceChart i).measurableEmbedding).2 hgL
  have hRint : Integrable R ((volume : Measure ℝ).prod (volume : Measure (Fin 1 → ℝ))) :=
    (hmp.integrable_comp_emb (squareSliceChart i).measurableEmbedding).2
      (integrable_fderiv_apply_sq φ i)
  rw [show Real.pi ^ 2 * ∫ x : EuclideanSpace ℝ (Fin 2), (φ x) ^ 2 =
        ∫ y : Fin 1 → ℝ, Real.pi ^ 2 * ∫ t : ℝ, L (t, y) from by
      rw [← hmp.integral_comp (squareSliceChart i).measurableEmbedding,
        integral_prod_symm L hLint, integral_const_mul],
    show ∫ x : EuclideanSpace ℝ (Fin 2), (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x
          (EuclideanSpace.single i (1 : ℝ))) ^ 2 =
        ∫ y : Fin 1 → ℝ, ∫ t : ℝ, R (t, y) from by
      rw [← hmp.integral_comp (squareSliceChart i).measurableEmbedding, integral_prod_symm R hRint]]
  exact integral_mono (hLint.integral_prod_right.const_mul _) hRint.integral_prod_right
    (slice_ineq_line φ i)

/-- **Sharp Poincaré inequality on `unitSquare = (0, 1)^2`**: for every `u ∈ H¹₀(unitSquare)`,
`2 π² ‖u‖²_{L²} ≤ ‖∇u‖²_{L²}`. -/
theorem two_mul_pi_sq_mul_norm_value_sq_le_norm_gradient_sq_unitSquare
    (u : W1p0 volume unitSquare 2) :
    2 * Real.pi ^ 2 * ‖W1p.value (u : W1p volume unitSquare 2)‖ ^ 2 ≤
      ‖W1p.gradient (u : W1p volume unitSquare 2)‖ ^ 2 := by
  have hclosed : IsClosed {v : W1p volume unitSquare 2 |
      2 * Real.pi ^ 2 * ‖W1p.value v‖ ^ 2 ≤ ‖W1p.gradient v‖ ^ 2} :=
    isClosed_le
      (((W1p.value (mu := volume) (Omega := unitSquare) (p := 2)).continuous.norm.pow 2).const_mul
        (2 * Real.pi ^ 2))
      ((W1p.gradient (mu := volume) (Omega := unitSquare) (p := 2)).continuous.norm.pow 2)
  refine w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ ?_) u.property
  have hval : ‖W1p.value (W1p.ofTestFunctionₗ volume unitSquare 2 φ)‖ ^ 2 =
      ∫ x : EuclideanSpace ℝ (Fin 2), (φ x) ^ 2 := by
    rw [← W1p.integral_value_sq_eq_norm_value_sq]
    have hae : ∫ x in unitSquare, W1p.value (W1p.ofTestFunctionₗ volume unitSquare 2 φ) x ^ 2 =
        ∫ x in unitSquare, (φ x) ^ 2 :=
      integral_congr_ae ((W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ).mono
        fun x hx ↦ by dsimp only; rw [hx])
    rw [hae, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h)]]
  have hgrad : ‖W1p.gradient (W1p.ofTestFunctionₗ volume unitSquare 2 φ)‖ ^ 2 =
      ∫ x : EuclideanSpace ℝ (Fin 2),
        (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single 0 (1 : ℝ))) ^ 2 +
          (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x
            (EuclideanSpace.single 1 (1 : ℝ))) ^ 2 := by
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    have hae : ∫ x in unitSquare,
          ‖W1p.gradient (W1p.ofTestFunctionₗ volume unitSquare 2 φ) x‖ ^ 2 =
        ∫ x in unitSquare, ‖_root_.gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2 :=
      integral_congr_ae ((gradientTestFunctionLp_apply_ae (mu := volume) 2 φ).mono fun x hx ↦ by
        dsimp only; rw [W1p.gradient_ofTestFunctionₗ, hx])
    rw [hae, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [gradient_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h), norm_zero,
          zero_pow two_ne_zero]]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hcoord : ∀ j : Fin 2, ‖_root_.gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x j‖ ^ 2 =
        (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single j (1 : ℝ))) ^ 2 := by
      intro j
      have hj : _root_.gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x j =
          ⟪_root_.gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x,
            EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
        simp only [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
      rw [Real.norm_eq_abs, sq_abs, hj, inner_gradient_left]
    rw [hcoord 0, hcoord 1]
  change 2 * Real.pi ^ 2 * ‖W1p.value (W1p.ofTestFunctionₗ volume unitSquare 2 φ)‖ ^ 2 ≤
    ‖W1p.gradient (W1p.ofTestFunctionₗ volume unitSquare 2 φ)‖ ^ 2
  rw [hval, hgrad, integral_add (integrable_fderiv_apply_sq φ 0) (integrable_fderiv_apply_sq φ 1)]
  linarith [slice_ineq_coord φ 0, slice_ineq_coord φ 1]

/-- **Sharp Poincaré bound on `(H¹₀(unitSquare))^m`**:
`‖dirichletProdValueL unitSquare_isBounded m u‖ ≤ (1 / (√2 * π)) * ‖u‖`. -/
theorem norm_dirichletProdValueL_unitSquare_le (m : ℕ)
    (u : DirichletProdSpace unitSquare_isBounded m) :
    ‖dirichletProdValueL unitSquare_isBounded m u‖ ≤ (1 / (Real.sqrt 2 * Real.pi)) * ‖u‖ := by
  have hconst_pos : 0 < 2 * Real.pi ^ 2 := by positivity
  refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (norm_nonneg u))
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum,
    show (1 / (Real.sqrt 2 * Real.pi)) ^ 2 = (2 * Real.pi ^ 2)⁻¹ by
      rw [one_div, inv_pow, mul_pow, Real.sq_sqrt zero_le_two]]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [dirichletProdValueL_apply, DirichletGradSpace.valueL_apply,
    DirichletGradSpace.norm_sq_eq_norm_gradient_sq]
  have hi := two_mul_pi_sq_mul_norm_value_sq_le_norm_gradient_sq_unitSquare (u i).toW1p0
  calc ‖W1p.value ((u i).toW1p0 : W1p volume unitSquare 2)‖ ^ 2
      = (2 * Real.pi ^ 2)⁻¹ *
          (2 * Real.pi ^ 2 * ‖W1p.value ((u i).toW1p0 : W1p volume unitSquare 2)‖ ^ 2) := by
        field_simp [hconst_pos.ne']
    _ ≤ (2 * Real.pi ^ 2)⁻¹ * ‖W1p.gradient ((u i).toW1p0 : W1p volume unitSquare 2)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hconst_pos.le)

/-- Operator-norm bound `‖dirichletProdValueL unitSquare_isBounded m‖ ≤ 1 / (√2 * π)`. -/
theorem norm_dirichletProdValueL_unitSquare_opNorm_le (m : ℕ) :
    ‖dirichletProdValueL unitSquare_isBounded m‖ ≤ 1 / (Real.sqrt 2 * Real.pi) :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_dirichletProdValueL_unitSquare_le m)

end UnitSquarePoincare

/-! ### Section 4: Bounded Matrix Multiplication Operators on `L2ProdSpace` -/

section MatrixMulOp

variable {d m : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
  (q : Fin m → Fin m → (EuclideanSpace ℝ (Fin (d + 1)) → ℝ))
  (hq : ∀ i j, MemLp (q i j) ⊤
    (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))

private theorem norm_sum_l2Mul_sq_le (u : L2ProdSpace Omega m) :
    ‖WithLp.toLp 2 (fun i ↦ ∑ j : Fin m, (hq i j).toLp (q i j) • u j)‖ ^ 2 ≤
      (∑ i : Fin m, ∑ j : Fin m,
        (eLpNorm (q i j) ⊤
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))).toReal ^ 2) *
        ‖u‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : ‖∑ j : Fin m, (hq i j).toLp (q i j) • u j‖ ≤
      ∑ j : Fin m,
        (eLpNorm (q i j) ⊤
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))).toReal * ‖u j‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    refine (Lp.norm_smul_le (r := 2) ((hq i j).toLp (q i j)) (u j)).trans_eq ?_
    rw [Lp.norm_toLp]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j ↦ (eLpNorm (q i j) ⊤
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))).toReal)
    (fun j ↦ ‖u j‖)
  rw [← PiLp.norm_sq_eq_of_L2 _ u] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- The bounded `m × m` matrix multiplication operator on `L2ProdSpace Omega m` induced by
essentially bounded functions `q i j ∈ L^∞(Ω)`, mapping `u ↦ (i ↦ ∑ j, q i j • u j)`. -/
@[expose]
def l2MatrixMulOp : L2ProdSpace Omega m →L[ℝ] L2ProdSpace Omega m :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 (fun i ↦ ∑ j : Fin m, (hq i j).toLp (q i j) • u j)
      map_add' := fun _ _ ↦ PiLp.ext fun _ ↦ by
        simp only [PiLp.add_apply, Lp.add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ PiLp.ext fun _ ↦ by
        simp only [PiLp.smul_apply, RingHom.id_apply, Finset.smul_sum, ← Lp.smul_comm] }
    (Real.sqrt (∑ i : Fin m, ∑ j : Fin m,
      (eLpNorm (q i j) ⊤
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))).toReal ^ 2))
    fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        sq_nonneg _)]
      exact norm_sum_l2Mul_sq_le q hq u

@[simp, grind =]
theorem l2MatrixMulOp_apply (u : L2ProdSpace Omega m) (i : Fin m) :
    l2MatrixMulOp q hq u i = ∑ j : Fin m, (hq i j).toLp (q i j) • u j := rfl

/-- Pointwise almost-everywhere evaluation of `l2MatrixMulOp q hq u i` on `Ω`. -/
theorem l2MatrixMulOp_apply_ae (u : L2ProdSpace Omega m) (i : Fin m) :
    ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      l2MatrixMulOp q hq u i x = ∑ j : Fin m, q i j x * u j x := by
  rw [l2MatrixMulOp_apply]
  have hsum := Lp.coeFn_fun_finsetSum Finset.univ fun j : Fin m ↦ (hq i j).toLp (q i j) • u j
  have hterm : ∀ j : Fin m,
      ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
        ((hq i j).toLp (q i j) • u j) x = q i j x * u j x := fun j ↦ by
    filter_upwards [Lp.coeFn_lpSMul (r := 2) ((hq i j).toLp (q i j)) (u j),
      (hq i j).coeFn_toLp] with x h1 h2
    rw [h1, Pi.smul_apply', h2, smul_eq_mul]
  filter_upwards [hsum, ae_all_iff.2 hterm] with x hsx htx
  rw [hsx]; exact Finset.sum_congr rfl fun j _ ↦ htx j

/-- The Hilbert-space adjoint of `l2MatrixMulOp q hq` is multiplication by the pointwise transpose
matrix `(i, j) ↦ q j i`. -/
theorem adjoint_l2MatrixMulOp :
    (l2MatrixMulOp q hq).adjoint =
      l2MatrixMulOp (fun i j ↦ q j i) (fun i j ↦ hq j i) := by
  refine Eq.symm ((ContinuousLinearMap.eq_adjoint_iff
    (l2MatrixMulOp (fun i j ↦ q j i) (fun i j ↦ hq j i)) (l2MatrixMulOp q hq)).mpr
      fun v u ↦ ?_)
  simp only [PiLp.inner_apply, l2MatrixMulOp_apply, sum_inner, inner_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_lpSMul (r := 2) ((hq j i).toLp (q j i)) (v j),
    Lp.coeFn_lpSMul (r := 2) ((hq j i).toLp (q j i)) (u i), (hq j i).coeFn_toLp]
    with x h1 h2 hqji
  rw [h1, h2]; simp only [Pi.smul_apply', smul_eq_mul, hqji, RCLike.inner_apply, conj_trivial]; ring

/-- Application norm bound for `l2MatrixMulOp q hq` in terms of `‖q i j‖_{L^∞(Ω)}`. -/
theorem norm_l2MatrixMulOp_apply_le (u : L2ProdSpace Omega m) :
    ‖l2MatrixMulOp q hq u‖ ≤
      Real.sqrt (∑ i : Fin m, ∑ j : Fin m,
        (eLpNorm (q i j) ⊤
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))).toReal ^ 2) *
        ‖u‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact norm_sum_l2Mul_sq_le q hq u

/-- Frobenius-type `L^∞` operator-norm bound for `l2MatrixMulOp q hq`. -/
theorem norm_l2MatrixMulOp_le :
    ‖l2MatrixMulOp q hq‖ ≤
      Real.sqrt (∑ i : Fin m, ∑ j : Fin m,
        (eLpNorm (q i j) ⊤
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))).toReal ^ 2) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (norm_l2MatrixMulOp_apply_le q hq)

/-- Operator-norm bound for `l2MatrixMulOp q hq` from entrywise `L^∞` upper bounds `C i j`. -/
theorem norm_l2MatrixMulOp_le_of_bound (C : Fin m → Fin m → ℝ)
    (hC : ∀ i j,
      (eLpNorm (q i j) ⊤
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))).toReal ≤ C i j) :
    ‖l2MatrixMulOp q hq‖ ≤ Real.sqrt (∑ i : Fin m, ∑ j : Fin m, C i j ^ 2) :=
  (norm_l2MatrixMulOp_le q hq).trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦
    Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ ENNReal.toReal_nonneg (hC i j) 2))

/-- Uniform scalar operator-norm bound `‖l2MatrixMulOp q hq‖ ≤ m * C` from `‖q i j‖_{L^∞} ≤ C`.
-/
theorem norm_l2MatrixMulOp_le_mul_of_bound {C : ℝ}
    (hC : ∀ i j,
      (eLpNorm (q i j) ⊤
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))).toReal ≤ C) :
    ‖l2MatrixMulOp q hq‖ ≤ (m : ℝ) * C := by
  by_cases hm : m = 0
  · subst hm
    have h0 : l2MatrixMulOp q hq = 0 :=
      ContinuousLinearMap.ext fun _ ↦ PiLp.ext fun i ↦ Fin.elim0 i
    simp [h0]
  · have hC0 : 0 ≤ C :=
      ENNReal.toReal_nonneg.trans (hC ⟨0, Nat.pos_of_ne_zero hm⟩ ⟨0, Nat.pos_of_ne_zero hm⟩)
    refine (norm_l2MatrixMulOp_le_of_bound q hq (fun _ _ ↦ C) hC).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (m : ℝ) * ((m : ℝ) * C ^ 2) = ((m : ℝ) * C) ^ 2 by ring,
      Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg m) hC0)]

end MatrixMulOp

/-! ### Section 5: Concrete Sharpness and Matrix Witnesses on `unitSquare` (`m = 2`) -/

section UnitSquareWitness

private def unitSquareSineFn (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1)

private theorem contDiff_unitSquareSineFn : ContDiff ℝ ∞ unitSquareSineFn :=
  (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).sin.mul
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).sin

private theorem unitSquareSineFn_eq_zero_on_frontier {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))) :
    unitSquareSineFn x = 0 := by
  have hcl : closure (unitSquare : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {z : EuclideanSpace ℝ (Fin 2) | z 0 ∈ Icc 0 1 ∧ z 1 ∈ Icc 0 1} :=
    closure_minimal (fun z hz ↦ ⟨⟨hz.1.1.le, hz.1.2.le⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩)
      ((isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
        (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1)))
  rw [unitSquare.isOpen.frontier_eq] at hx
  have hle := hcl hx.1; have hnot := hx.2
  simp only [SetLike.mem_coe, mem_unitSquare_iff, mem_Ioo, not_and, not_lt] at hnot
  have hsin : ∀ t : ℝ, t = 0 ∨ t = 1 → Real.sin (Real.pi * t) = 0 := by
    rintro t (rfl | rfl) <;> simp
  by_cases h00 : x 0 = 0
  · rw [unitSquareSineFn, hsin _ (Or.inl h00), zero_mul]
  · by_cases h01 : x 0 = 1
    · rw [unitSquareSineFn, hsin _ (Or.inr h01), zero_mul]
    · have h1_not := hnot ⟨lt_of_le_of_ne hle.1.1 (Ne.symm h00), lt_of_le_of_ne hle.1.2 h01⟩
      have h1_edge : x 1 = 0 ∨ x 1 = 1 := by
        by_cases h10 : x 1 ≤ 0
        · exact Or.inl (le_antisymm h10 hle.2.1)
        · exact Or.inr (le_antisymm hle.2.2 (h1_not (not_le.mp h10)))
      rw [unitSquareSineFn, hsin _ h1_edge, mul_zero]

private theorem laplacian_unitSquareSineFn (x : EuclideanSpace ℝ (Fin 2)) :
    Δ unitSquareSineFn x = -(2 * Real.pi ^ 2) * unitSquareSineFn x := by
  let f0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ Real.sin (Real.pi * y 0)
  let f1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ Real.sin (Real.pi * y 1)
  have hf_comp : ∀ (j : Fin 2) (y : EuclideanSpace ℝ (Fin 2)),
      Δ (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (Real.pi * z j)) y =
        -(Real.pi ^ 2) * Real.sin (Real.pi * y j) := fun j y ↦ by
    let F : ℝ → ℝ := fun t ↦ Real.sin (Real.pi * t)
    let q : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) j
    have hF : ContDiff ℝ ∞ F := (contDiff_const.mul contDiff_id).sin
    have hq : ContDiff ℝ ∞ (q : EuclideanSpace ℝ (Fin 2) → ℝ) := q.contDiff
    have hdF : ∀ t : ℝ, deriv F t = Real.pi * Real.cos (Real.pi * t) := fun t ↦ by
      have h := ((hasDerivAt_id' t).const_mul Real.pi).sin
      rw [show F = fun s ↦ Real.sin (Real.pi * s) from rfl, h.deriv]; ring
    have hddF : ∀ t : ℝ, deriv (deriv F) t = -(Real.pi ^ 2) * Real.sin (Real.pi * t) := fun t ↦ by
      rw [show deriv F = fun s ↦ Real.pi * Real.cos (Real.pi * s) from funext hdF]
      have h := (((hasDerivAt_id' t).const_mul Real.pi).cos).const_mul Real.pi
      rw [h.deriv]; ring
    have hDq : ∇ (q : EuclideanSpace ℝ (Fin 2) → ℝ) y = EuclideanSpace.single j (1 : ℝ) := by
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective; ext v
      rw [toDual_gradient, q.fderiv, InnerProductSpace.toDual_apply_apply,
        EuclideanSpace.inner_single_left]
      simp [q]
    have hnorm1 : ‖EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp
    have hΔq : Δ (q : EuclideanSpace ℝ (Fin 2) → ℝ) y = 0 := by
      rw [laplacian_eq_traceL, show fderiv ℝ (fderiv ℝ (q : EuclideanSpace ℝ (Fin 2) → ℝ)) y = 0
        from by rw [show fderiv ℝ (q : EuclideanSpace ℝ (Fin 2) → ℝ) = fun _ ↦ q from
          funext fun _ ↦ q.fderiv]; simp]
      simp
    have hchain := (hF.of_le (by simp)).contDiffAt (x := q y) |>.laplacian_comp
      ((hq.of_le (by simp)).contDiffAt (x := y))
    change Δ (F ∘ q) y = -(Real.pi ^ 2) * Real.sin (Real.pi * y j)
    rw [hchain, hddF, hDq, hΔq, hnorm1, mul_one, mul_zero, add_zero]; rfl
  have hgrad01 : ⟪∇ f0 x, ∇ f1 x⟫_ℝ = 0 := by
    have hgrad_j : ∀ j : Fin 2,
        ∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (Real.pi * y j)) x =
          (Real.pi * Real.cos (Real.pi * x j)) • EuclideanSpace.single j (1 : ℝ) := fun j ↦ by
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective; ext v
      have hq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (Real.pi * y j))
          ((Real.pi * Real.cos (Real.pi * x j)) • EuclideanSpace.proj (𝕜 := ℝ) j) x := by
        have h1 := ((hasDerivAt_id' (x j)).const_mul Real.pi).sin
        have h2 := h1.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
        refine h2.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
        simp only [smul_apply, smul_eq_mul, mul_one]
        ring
      rw [toDual_gradient, hq.fderiv, InnerProductSpace.toDual_apply_apply,
        real_inner_smul_left, EuclideanSpace.inner_single_left]; simp
    rw [hgrad_j 0, hgrad_j 1, real_inner_smul_left, real_inner_smul_right,
      EuclideanSpace.inner_single_left]; simp
  have hf0 : ContDiff ℝ ∞ f0 :=
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).sin
  have hf1 : ContDiff ℝ ∞ f1 :=
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).sin
  have hmul := (hf0.of_le (by simp)).contDiffAt (x := x) |>.laplacian_fun_mul
    ((hf1.of_le (by simp)).contDiffAt (x := x))
  change Δ (fun y ↦ f0 y * f1 y) x = -(2 * Real.pi ^ 2) * (f0 x * f1 x)
  rw [hmul, hf_comp 0 x, hf_comp 1 x, hgrad01]; dsimp only [f0, f1]; ring

private theorem exists_unitSquareFirstMode :
    ∃ u : W1p0 volume unitSquare 2,
      W1p.value (u : W1p volume unitSquare 2) =ᵐ[volume.restrict unitSquare] unitSquareSineFn ∧
      ∀ v : W1p0 volume unitSquare 2,
        energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume unitSquare 2) (v : W1p volume unitSquare 2) =
          (2 * Real.pi ^ 2) *
            ⟪W1p.value (u : W1p volume unitSquare 2),
              W1p.value (v : W1p volume unitSquare 2)⟫_ℝ :=
  exists_value_ae_eq_and_energyFormH1_eq_of_laplacian_eq (mu := volume) unitSquare_isBounded
    (contDiff_unitSquareSineFn.of_le (by norm_num)).contDiffOn
    contDiff_unitSquareSineFn.continuous.continuousOn
    (fun _ hx ↦ unitSquareSineFn_eq_zero_on_frontier hx)
    (fun x _ ↦ laplacian_unitSquareSineFn x)

/-- The ground-state Dirichlet eigenmode `sin (π x₀) sin (π x₁)` in
`DirichletGradSpace unitSquare_isBounded`. -/
def unitSquareFirstMode : DirichletGradSpace unitSquare_isBounded :=
  ⟨Classical.choose exists_unitSquareFirstMode⟩

private theorem unitSquareFirstMode_ae_and_energy :
    W1p.value (unitSquareFirstMode.toW1p0 : W1p volume unitSquare 2) =ᵐ[
        volume.restrict unitSquare] unitSquareSineFn ∧
      ∀ v : W1p0 volume unitSquare 2,
        energyFormH1 (fun _ ↦ 1) 0 0
            (unitSquareFirstMode.toW1p0 : W1p volume unitSquare 2)
            (v : W1p volume unitSquare 2) =
          (2 * Real.pi ^ 2) *
            ⟪W1p.value (unitSquareFirstMode.toW1p0 : W1p volume unitSquare 2),
              W1p.value (v : W1p volume unitSquare 2)⟫_ℝ :=
  Classical.choose_spec exists_unitSquareFirstMode

/-- Almost everywhere on `unitSquare`, `DirichletGradSpace.valueL unitSquareFirstMode` equals
`x ↦ sin (π x₀) sin (π x₁)`. -/
theorem valueL_unitSquareFirstMode_ae :
    DirichletGradSpace.valueL unitSquare_isBounded unitSquareFirstMode =ᵐ[
        volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) := by
  rw [DirichletGradSpace.valueL_apply]
  exact unitSquareFirstMode_ae_and_energy.1

/-- `unitSquareFirstMode` is nonzero in `DirichletGradSpace unitSquare_isBounded`. -/
theorem unitSquareFirstMode_ne_zero : unitSquareFirstMode ≠ 0 := by
  intro h0
  have hval : W1p.value (unitSquareFirstMode.toW1p0 : W1p volume unitSquare 2) = 0 := by
    have hv := congrArg (DirichletGradSpace.valueL unitSquare_isBounded) h0
    rw [DirichletGradSpace.valueL_apply, map_zero] at hv; exact hv
  have hae : unitSquareSineFn =ᵐ[volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))]
      (0 : EuclideanSpace ℝ (Fin 2) → ℝ) := by
    filter_upwards [unitSquareFirstMode_ae_and_energy.1,
      Lp.coeFn_zero ℝ 2 (volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2))))]
      with x h1 h2
    rw [← h1, hval, h2]
  have hmid : WithLp.toLp 2 ![1 / 2, 1 / 2] ∈
      (unitSquare : Set (EuclideanSpace ℝ (Fin 2))) := by
    change (1 / 2 : ℝ) ∈ Ioo 0 1 ∧ (1 / 2 : ℝ) ∈ Ioo 0 1
    constructor <;> constructor <;> norm_num
  have hzero := Measure.eqOn_open_of_ae_eq (μ := volume) hae unitSquare.isOpen
    contDiff_unitSquareSineFn.continuous.continuousOn continuousOn_const hmid
  simp only [unitSquareSineFn, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at hzero
  rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one] at hzero
  exact one_ne_zero hzero

/-- `unitSquareFirstMode` attains the sharp Poincaré equality
`‖valueL unitSquareFirstMode‖ = (1 / (√2 * π)) * ‖unitSquareFirstMode‖`. -/
theorem norm_valueL_unitSquareFirstMode_eq :
    ‖DirichletGradSpace.valueL unitSquare_isBounded unitSquareFirstMode‖ =
      (1 / (Real.sqrt 2 * Real.pi)) * ‖unitSquareFirstMode‖ := by
  have hconst_pos : 0 < 2 * Real.pi ^ 2 := by positivity
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have henergy :
      ‖unitSquareFirstMode‖ ^ 2 =
        2 * Real.pi ^ 2 *
          ‖DirichletGradSpace.valueL unitSquare_isBounded unitSquareFirstMode‖ ^ 2 := by
    have hform := unitSquareFirstMode_ae_and_energy.2 unitSquareFirstMode.toW1p0
    rw [energyFormH1_one_zero_zero_self,
      ← DirichletGradSpace.norm_sq_eq_norm_gradient_sq unitSquare_isBounded unitSquareFirstMode,
      real_inner_self_eq_norm_sq,
      ← DirichletGradSpace.valueL_apply unitSquare_isBounded unitSquareFirstMode] at hform
    exact hform
  rw [mul_pow, show (1 / (Real.sqrt 2 * Real.pi)) ^ 2 = (2 * Real.pi ^ 2)⁻¹ by
      rw [one_div, inv_pow, mul_pow, Real.sq_sqrt zero_le_two], henergy]
  field_simp [hconst_pos.ne']

/-- Concrete nonzero element in `DirichletProdSpace unitSquare_isBounded 2` built from the
ground-state eigenmode on `(0, 1)^2`. -/
@[expose]
def unitSquareWitnessVec : DirichletProdSpace unitSquare_isBounded 2 :=
  WithLp.toLp 2 ![unitSquareFirstMode, (2 : ℝ) • unitSquareFirstMode]

/-- The concrete product witness `unitSquareWitnessVec` is nonzero. -/
theorem unitSquareWitnessVec_ne_zero : unitSquareWitnessVec ≠ 0 := by
  intro h0
  exact unitSquareFirstMode_ne_zero (by
    simpa [unitSquareWitnessVec] using
      congrArg (fun u : DirichletProdSpace unitSquare_isBounded 2 ↦ u 0) h0)

/-- Sharpness verification: `unitSquareWitnessVec` attains the exact `1 / (√2 * π)` Poincaré
bound with equality. -/
theorem norm_dirichletProdValueL_unitSquareWitnessVec_eq :
    ‖dirichletProdValueL unitSquare_isBounded 2 unitSquareWitnessVec‖ =
      (1 / (Real.sqrt 2 * Real.pi)) * ‖unitSquareWitnessVec‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [dirichletProdValueL_apply, unitSquareWitnessVec, WithLp.ofLp_toLp,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_smul, norm_smul, Real.norm_of_nonneg zero_le_two,
    norm_valueL_unitSquareFirstMode_eq]
  ring

/-- Concrete non-constant, non-symmetric `2 × 2` coefficient matrix on `unitSquare`. -/
@[expose]
def unitSquareWitnessMatrix : Fin 2 → Fin 2 → (EuclideanSpace ℝ (Fin 2) → ℝ) :=
  ![![fun _ ↦ 6, fun x ↦ 2 * x 0], ![fun x ↦ 4 * x 1, fun _ ↦ 4]]

private theorem ae_bound_unitSquareWitnessMatrix (i j : Fin 2) :
    ∀ᵐ x ∂volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2))),
      ‖unitSquareWitnessMatrix i j x‖ ≤ ![![(6 : ℝ), 2], ![4, 4]] i j := by
  fin_cases i <;> fin_cases j
  · exact Eventually.of_forall fun _ ↦ by norm_num [unitSquareWitnessMatrix]
  · filter_upwards [ae_restrict_mem unitSquare.isOpen.measurableSet] with x hx
    have h0 : ‖2 * x 0‖ ≤ 2 := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hx.1.1]
      linarith [hx.1.2]
    exact h0
  · filter_upwards [ae_restrict_mem unitSquare.isOpen.measurableSet] with x hx
    have h1 : ‖4 * x 1‖ ≤ 4 := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hx.2.1]
      linarith [hx.2.2]
    exact h1
  · exact Eventually.of_forall fun _ ↦ by norm_num [unitSquareWitnessMatrix]

/-- Every entry of `unitSquareWitnessMatrix` lies in `L^∞(unitSquare)`. -/
theorem memLp_unitSquareWitnessMatrix :
    ∀ i j : Fin 2, MemLp (unitSquareWitnessMatrix i j) ⊤
      (volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))) := by
  intro i j
  refine memLp_top_of_bound ?_ (![![(6 : ℝ), 2], ![4, 4]] i j)
    (ae_bound_unitSquareWitnessMatrix i j)
  fin_cases i <;> fin_cases j
  · exact aestronglyMeasurable_const
  · exact (continuous_const.mul (PiLp.continuous_apply 2 _ 0)).aestronglyMeasurable
  · exact (continuous_const.mul (PiLp.continuous_apply 2 _ 1)).aestronglyMeasurable
  · exact aestronglyMeasurable_const

/-- Operator-norm bound `‖l2MatrixMulOp unitSquareWitnessMatrix memLp_unitSquareWitnessMatrix‖ ≤ 10`
via `norm_l2MatrixMulOp_le_of_bound`. -/
theorem norm_l2MatrixMulOp_unitSquareWitnessMatrix_le :
    ‖l2MatrixMulOp unitSquareWitnessMatrix memLp_unitSquareWitnessMatrix‖ ≤ 10 := by
  let C : Fin 2 → Fin 2 → ℝ := ![![6, 2], ![4, 4]]
  have hC : ∀ i j : Fin 2,
      (eLpNorm (unitSquareWitnessMatrix i j) ⊤
        (volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2))))).toReal ≤ C i j := by
    intro i j
    rw [eLpNorm_exponent_top (memLp_unitSquareWitnessMatrix i j).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by fin_cases i <;> fin_cases j <;> norm_num [C])
      (eLpNormEssSup_le_of_ae_bound (ae_bound_unitSquareWitnessMatrix i j))
  have hsqrt : Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, C i j ^ 2) ≤ 10 := by
    rw [Real.sqrt_le_left (by norm_num)]; simp [C, Fin.sum_univ_two]; norm_num
  exact (norm_l2MatrixMulOp_le_of_bound unitSquareWitnessMatrix memLp_unitSquareWitnessMatrix
    C hC).trans hsqrt

/-- The witness matrix operator acts nontrivially on `L2ProdSpace unitSquare 2`. -/
theorem l2MatrixMulOp_unitSquareWitnessMatrix_ne_zero :
    l2MatrixMulOp unitSquareWitnessMatrix memLp_unitSquareWitnessMatrix ≠ 0 := by
  intro h0
  let v : L2ProdSpace unitSquare 2 :=
    WithLp.toLp 2 ![DirichletGradSpace.valueL unitSquare_isBounded unitSquareFirstMode, 0]
  have hv := congrArg
    (fun T : L2ProdSpace unitSquare 2 →L[ℝ] L2ProdSpace unitSquare 2 ↦ (T v) 0) h0
  simp only [zero_apply, PiLp.zero_apply, l2MatrixMulOp_apply,
    Fin.sum_univ_two, v, Matrix.cons_val_zero, Matrix.cons_val_one, Lp.smul_zero, add_zero] at hv
  have hv_ae :
      DirichletGradSpace.valueL unitSquare_isBounded unitSquareFirstMode =ᵐ[
          volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))]
        (0 : Lp ℝ 2 (volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2))))) := by
    filter_upwards [Lp.coeFn_lpSMul (r := 2)
        ((memLp_unitSquareWitnessMatrix 0 0).toLp (unitSquareWitnessMatrix 0 0))
        (DirichletGradSpace.valueL unitSquare_isBounded unitSquareFirstMode),
      (memLp_unitSquareWitnessMatrix 0 0).coeFn_toLp,
      Lp.coeFn_zero ℝ 2 (volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2))))]
      with x h1 h2 hzero
    have hx : ((memLp_unitSquareWitnessMatrix 0 0).toLp (unitSquareWitnessMatrix 0 0) •
        DirichletGradSpace.valueL unitSquare_isBounded unitSquareFirstMode) x = 0 := by
      rw [hv, hzero, Pi.zero_apply]
    rw [h1, Pi.smul_apply', h2, smul_eq_mul, unitSquareWitnessMatrix] at hx
    simp only [Matrix.cons_val_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at hx
    rw [hx, hzero, Pi.zero_apply]
  exact unitSquareFirstMode_ne_zero
    (DirichletGradSpace.valueL_injective unitSquare_isBounded
      ((Lp.ext hv_ae).trans (map_zero _).symm))

/-- The witness matrix operator is genuinely non-self-adjoint on `L2ProdSpace unitSquare 2`. -/
theorem adjoint_l2MatrixMulOp_unitSquareWitnessMatrix_ne :
    (l2MatrixMulOp unitSquareWitnessMatrix memLp_unitSquareWitnessMatrix).adjoint ≠
      l2MatrixMulOp unitSquareWitnessMatrix memLp_unitSquareWitnessMatrix := by
  intro hadj
  rw [adjoint_l2MatrixMulOp] at hadj
  let v : L2ProdSpace unitSquare 2 :=
    WithLp.toLp 2 ![0, DirichletGradSpace.valueL unitSquare_isBounded unitSquareFirstMode]
  have hv := congrArg
    (fun T : L2ProdSpace unitSquare 2 →L[ℝ] L2ProdSpace unitSquare 2 ↦ (T v) 0) hadj
  simp only [l2MatrixMulOp_apply, Fin.sum_univ_two, v, Matrix.cons_val_zero,
    Matrix.cons_val_one, Lp.smul_zero, zero_add] at hv
  have hae_diff :
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (4 * x 1 - 2 * x 0) * unitSquareSineFn x) =ᵐ[
          volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))]
        (0 : EuclideanSpace ℝ (Fin 2) → ℝ) := by
    have hae1 := l2MatrixMulOp_apply_ae
      (fun i j ↦ unitSquareWitnessMatrix j i) (fun i j ↦ memLp_unitSquareWitnessMatrix j i) v 0
    have hae2 := l2MatrixMulOp_apply_ae
      unitSquareWitnessMatrix memLp_unitSquareWitnessMatrix v 0
    have hzero := Lp.coeFn_zero ℝ 2 (volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2))))
    filter_upwards [hae1, hae2, hzero, valueL_unitSquareFirstMode_ae] with x h1 h2 h0 hsine
    have h12 :
        l2MatrixMulOp (fun i j ↦ unitSquareWitnessMatrix j i)
            (fun i j ↦ memLp_unitSquareWitnessMatrix j i) v 0 x =
          l2MatrixMulOp unitSquareWitnessMatrix memLp_unitSquareWitnessMatrix v 0 x := by
      rw [show l2MatrixMulOp (fun i j ↦ unitSquareWitnessMatrix j i)
          (fun i j ↦ memLp_unitSquareWitnessMatrix j i) v 0 =
        l2MatrixMulOp unitSquareWitnessMatrix memLp_unitSquareWitnessMatrix v 0 from by
          simpa [v] using hv]
    rw [h1, h2, Fin.sum_univ_two, Fin.sum_univ_two] at h12
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, h0, Pi.zero_apply, mul_zero,
      zero_add, hsine, unitSquareWitnessMatrix] at h12
    have h12' : 4 * x 1 * unitSquareSineFn x = 2 * x 0 * unitSquareSineFn x := h12
    simp only [Pi.zero_apply]; linarith
  have hpt : WithLp.toLp 2 ![1 / 4, 1 / 2] ∈
      (unitSquare : Set (EuclideanSpace ℝ (Fin 2))) := by
    change (1 / 4 : ℝ) ∈ Ioo 0 1 ∧ (1 / 2 : ℝ) ∈ Ioo 0 1
    constructor <;> constructor <;> norm_num
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (4 * x 1 - 2 * x 0) * unitSquareSineFn x) :=
    (((continuous_const.mul (PiLp.continuous_apply 2 _ 1)).sub
      (continuous_const.mul (PiLp.continuous_apply 2 _ 0))).mul
        contDiff_unitSquareSineFn.continuous)
  have hzero := Measure.eqOn_open_of_ae_eq (μ := volume) hae_diff unitSquare.isOpen
    hcont.continuousOn continuousOn_const hpt
  simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, unitSquareSineFn] at hzero
  have hpi : Real.sin (Real.pi * (1 / 4 : ℝ)) * Real.sin (Real.pi * (1 / 2 : ℝ)) ≠ 0 :=
    mul_ne_zero
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
  rcases mul_eq_zero.mp hzero with hlin | hsin
  · norm_num at hlin
  · exact hpi hsin

end UnitSquareWitness

end Sobolev
