module

public import PaperLib.Algebra.Quaternion.QuaternionOrderRigidity
public import PaperLib.Analysis.Complex.Fuchsian.LimitSet
public import PaperLib.Analysis.Complex.Fuchsian.NonElementary
public import PaperLib.Analysis.Complex.Fuchsian.Sanov
public import PaperLib.Geometry.Hyperbolic.SurfaceWitness
public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.ArithmeticHyperbolic.OrthogonalArithmetic
public import PaperLib.Topology.SurfaceMappingClass.TeichmullerSpace
public import TauCeti.Analysis.Complex.Fuchsian.Covolume
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.Alternating
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.Basic
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.Card
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.ComplexTrace
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.OrderOf
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.Projectivization
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.Solvable
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.SpecialUnitary
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.ZMod
public import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup

import PaperLib.Dynamics.Homogeneous.Mautner
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.LorentzStructure
import PaperLib.GroupTheory.ArithmeticLattice.Arithmetic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Affine
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation

/-!
# Arithmetic Fuchsian Groups, Commensurators, Axis Automorphisms, and Angle Multiplicity

This module develops Borel--Margulis arithmeticity for Fuchsian groups `Γ ≤ PSL(2, ℝ)` via the
canonical spin isomorphism `TauCeti.psl2RealToLorentz : PSL(2, ℝ) →* O⁺(2, 1)`, proves concrete
witnesses and sharpness counterexamples under standard Lean axioms, states the Takeuchi--Borel
quaternion-algebra characterization of arithmetic Fuchsian groups (`megatheorem`), derives the
Long--Reid commensurator and isoaxial commensurability theorems together with Borel's density
theorem as `@[megatheorem_corollary]` consequences via `QuaternionOrderRigidity`, and deduces
topological density, infinite-index axis automorphisms, open-neighborhood intersection transport,
and infinite angle multiplicity in `ℍ / Γ`.

## Main declarations

* **Arithmetic Fuchsian groups and group-theoretic invariance (standard Lean axioms)**:
  `PaperLib.Fuchsian.IsArithmetic`, `PaperLib.Fuchsian.isArithmetic_def`,
  `PaperLib.Fuchsian.isArithmetic_iff`, `PaperLib.Fuchsian.isArithmetic_of_commensurable`,
  `PaperLib.Fuchsian.isArithmetic_of_finiteIndex_le`, `PaperLib.Fuchsian.isArithmetic_conj_iff`,
  `PaperLib.Fuchsian.commensurator_conj`.
* **Concrete non-elementary arithmetic and non-arithmetic witnesses (standard Lean axioms)**:
  `PaperLib.Fuchsian.isArithmetic_range_psl2zToPSL2R`,
  `PaperLib.Fuchsian.isNonElementary_range_psl2zToPSL2R`,
  `PaperLib.Fuchsian.isArithmetic_sanovSubgroup`,
  `PaperLib.Fuchsian.dense_commensurator_range_psl2zToPSL2R`,
  `PaperLib.Fuchsian.not_isArithmetic_logTwoSubgroup_psl`,
  `PaperLib.Fuchsian.discreteTopology_zpowers_dilation`,
  `PaperLib.Fuchsian.axisSet_zpowers_dilation`,
  `PaperLib.Fuchsian.not_dense_autAxes_zpowers_dilation`,
  `PaperLib.Fuchsian.not_dense_commensurator_zpowers_dilation`,
  `PaperLib.Fuchsian.not_finiteIndex_subgroupOf_of_dense`.
* **Takeuchi--Borel quaternion-algebra characterization (`megatheorem`)**:
  `PaperLib.Fuchsian.exists_quaternionOrder_commensurable_of_isArithmetic`.
* **Long--Reid, Borel, and geometric corollaries (`@[megatheorem_corollary]`)**:
  `PaperLib.Fuchsian.longReid_commensurator_eq_autAxes`,
  `PaperLib.Fuchsian.longReid_commensurable_of_isIsoaxial_of_isArithmetic`,
  `PaperLib.Fuchsian.borel_dense_commensurator_of_isArithmetic`,
  `PaperLib.Fuchsian.dense_autAxes_of_isArithmetic`,
  `PaperLib.Fuchsian.not_finiteIndex_autAxes_of_isArithmetic`,
  `PaperLib.Fuchsian.exists_commensurable_axis_inter_in_open`,
  `PaperLib.Fuchsian.infinite_angle_multiplicity_of_isArithmetic`.

## References

* K. Takeuchi (1975), *A characterization of arithmetic Fuchsian groups*, J. Math. Soc. Japan
  27 (1975), no. 4, 600--612, Theorem 1. DOI: `10.2969/jmsj/02740600`.
* A. Borel (1966), *Density and maximality of arithmetic subgroups*, J. Reine Angew. Math.
  224 (1966), 78--89. DOI: `10.1515/crll.1966.224.78`.
* A. Borel (1981), *Commensurability classes and volumes of hyperbolic 3-manifolds*,
  Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) 8 (1981), no. 1, 1--33, §2.
* D. D. Long and A. W. Reid (1998), *On Fuchsian groups with the same set of axes*,
  Bull. London Math. Soc. 30 (1998), no. 5, 533--538, Theorem 1 and Corollary.
  DOI: `10.1112/s002460939800455x`.
* C. Maclachlan and A. W. Reid (2003), *The Arithmetic of Hyperbolic 3-Manifolds*,
  Graduate Texts in Mathematics 219, Springer-Verlag, New York, 2003, Definition 8.2.1 and
  Theorem 8.2.3. DOI: `10.1007/978-1-4757-6720-9`, ISBN `978-0-387-98386-8`.
* Greg McShane, *Geodesic intersections and isoxial Fuchsian groups*, arXiv:1709.08958 (2017)
  (source licensed under CC BY 4.0).
-/

public section
open PaperLib.Geometry.Hyperbolic

noncomputable section

open Filter Fuchsian Matrix MulAction Set Subgroup TauCeti TauCeti.UpperHalfPlane Topology
  UpperHalfPlane
open scoped InnerProductSpace MatrixGroups Pointwise Real

namespace PaperLib.Fuchsian

open Matrix.SpecialLinearGroup (dilation)

/-! ### 1. Borel--Margulis Arithmeticity for Subgroups of `PSL(2, ℝ)` -/

/-- A subgroup `Γ ≤ PSL(2, ℝ)` is **arithmetic** in the sense of Borel--Margulis if its image
under `TauCeti.psl2RealToLorentz : PSL(2, ℝ) →* OrthochronousLorentz (HypVec 1)` is an arithmetic
subgroup of `O⁺(2, 1)`. -/
def IsArithmetic (Γ : Subgroup PSL(2, ℝ)) : Prop :=
  IsArithmeticLorentzSubgroup (Γ.map psl2RealToLorentz)

/-- Definitional unfolding of `PaperLib.Fuchsian.IsArithmetic`. -/
theorem isArithmetic_def (Γ : Subgroup PSL(2, ℝ)) :
    IsArithmetic Γ = IsArithmeticLorentzSubgroup (Γ.map psl2RealToLorentz) := by
  rfl

/-- Characterization of `PaperLib.Fuchsian.IsArithmetic`. -/
@[simp, grind =]
theorem isArithmetic_iff {Γ : Subgroup PSL(2, ℝ)} :
    IsArithmetic Γ ↔ IsArithmeticLorentzSubgroup (Γ.map psl2RealToLorentz) :=
  Iff.rfl

/-- Arithmeticity in `PSL(2, ℝ)` is invariant under commensurability of subgroups. -/
theorem isArithmetic_of_commensurable {Γ₁ Γ₂ : Subgroup PSL(2, ℝ)}
    (hcomm : Subgroup.Commensurable Γ₁ Γ₂) (h₁ : IsArithmetic Γ₁) : IsArithmetic Γ₂ := by
  rw [isArithmetic_iff] at h₁ ⊢
  exact h₁.of_commensurable (hcomm.map psl2RealToLorentz)

/-- If `Γ₁ ≤ Γ₂` has finite relative index in `Γ₂`, then `Γ₁` is arithmetic if and only if `Γ₂`
is arithmetic. -/
theorem isArithmetic_of_finiteIndex_le {Γ₁ Γ₂ : Subgroup PSL(2, ℝ)}
    (hle : Γ₁ ≤ Γ₂) (hidx : Γ₁.relIndex Γ₂ ≠ 0) :
    IsArithmetic Γ₁ ↔ IsArithmetic Γ₂ := by
  have hcomm : Subgroup.Commensurable Γ₁ Γ₂ :=
    ⟨⟨hidx⟩, ⟨by rw [Subgroup.relIndex_eq_one.mpr hle]; exact one_ne_zero⟩⟩
  exact ⟨isArithmetic_of_commensurable hcomm, isArithmetic_of_commensurable hcomm.symm⟩

private lemma map_conjAct_psl2RealToLorentz (g : PSL(2, ℝ)) (Γ : Subgroup PSL(2, ℝ)) :
    (ConjAct.toConjAct g • Γ).map psl2RealToLorentz =
      TauCeti.conjSubgroup (psl2RealToLorentz g) (Γ.map psl2RealToLorentz) := by
  ext x
  rw [Subgroup.mem_map, TauCeti.mem_conjSubgroup_iff, Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
      ConjAct.toConjAct_smul, inv_inv] at hy
    refine ⟨g⁻¹ * y * g, hy, ?_⟩
    simp [map_mul, map_inv]
  · rintro ⟨y, hy, hyx⟩
    refine ⟨g * y * g⁻¹, ?_, ?_⟩
    · rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
        ConjAct.toConjAct_smul, inv_inv]
      simpa [mul_assoc] using hy
    · have hconj : psl2RealToLorentz g * psl2RealToLorentz y * (psl2RealToLorentz g)⁻¹ = x := by
        rw [hyx]; group
      simpa [map_mul, map_inv] using hconj

/-- Arithmeticity in `PSL(2, ℝ)` is invariant under conjugation by any element of `PSL(2, ℝ)`. -/
theorem isArithmetic_conj_iff (g : PSL(2, ℝ)) (Γ : Subgroup PSL(2, ℝ)) :
    IsArithmetic (ConjAct.toConjAct g • Γ) ↔ IsArithmetic Γ := by
  rw [isArithmetic_iff, isArithmetic_iff, map_conjAct_psl2RealToLorentz]
  exact IsArithmeticLorentzSubgroup.conjSubgroup (psl2RealToLorentz g) (Γ.map psl2RealToLorentz)

/-- Conjugation equivariance of the commensurator in `PSL(2, ℝ)`. -/
@[simp, grind =]
theorem commensurator_conj (g : PSL(2, ℝ)) (Γ : Subgroup PSL(2, ℝ)) :
    Subgroup.Commensurable.commensurator (ConjAct.toConjAct g • Γ) =
      ConjAct.toConjAct g • Subgroup.Commensurable.commensurator Γ := by
  ext h
  rw [Subgroup.Commensurable.commensurator_mem_iff, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
    ← ConjAct.toConjAct_inv, ConjAct.toConjAct_smul, inv_inv,
    Subgroup.Commensurable.commensurator_mem_iff]
  have heq : (MulAut.conj h • (ConjAct.toConjAct g • Γ)).map (MulAut.conj g⁻¹).toMonoidHom =
      MulAut.conj (g⁻¹ * h * g) • Γ := by
    ext x
    rw [Subgroup.mem_map, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← map_inv, MulAut.smul_def, inv_inv]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
        MulAut.conj_apply, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
        ConjAct.toConjAct_smul, inv_inv] at hy
      simpa [mul_assoc] using hy
    · intro hx
      refine ⟨g * x * g⁻¹, ?_, by group⟩
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
        MulAut.conj_apply, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
        ConjAct.toConjAct_smul, inv_inv]
      simpa [mul_assoc] using hx
  have heq2 : (ConjAct.toConjAct g • Γ).map (MulAut.conj g⁻¹).toMonoidHom = Γ := by
    ext x
    rw [Subgroup.mem_map]
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
      ConjAct.toConjAct_smul, inv_inv]
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa [mul_assoc] using hy
    · intro hx; exact ⟨g * x * g⁻¹, by simpa [mul_assoc] using hx, by group⟩
  rw [← Subgroup.Commensurable.map_injective_iff (f := (MulAut.conj g⁻¹).toMonoidHom)
    (MulAut.conj g⁻¹).injective, heq, heq2]

/-! ### 2. Concrete Arithmetic Witnesses (`PSL(2, ℤ)` and the Sanov Subgroup) -/

private abbrev sl2UnitE : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)

private lemma norm_sl2UnitE : ‖sl2UnitE‖ = 1 := by simp [sl2UnitE]

private def sl2SubgroupGL : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ) where
  carrier := {g : Matrix.GeneralLinearGroup (Fin 2) ℝ |
    (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul]
    rw [ha, hb, mul_one]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    have hmul : ((a : Matrix (Fin 2) (Fin 2) ℝ) *
        ((a⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)).det = 1 := by
      rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    rw [Matrix.det_mul, ha, one_mul] at hmul
    exact hmul

private lemma isRatAlgebraicGLSubgroup_sl2SubgroupGL :
    IsRatAlgebraicGLSubgroup 2 sl2SubgroupGL := by
  let p : MvPolynomial (Fin 2 × Fin 2) ℚ :=
    MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) -
      MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) - 1
  refine ⟨{p}, fun g ↦ ?_⟩
  simp only [Set.mem_singleton_iff, forall_eq, p, map_sub, map_mul, map_one,
    MvPolynomial.aeval_X]
  change (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1 ↔
    g 0 0 * g 1 1 - g 0 1 * g 1 0 - 1 = 0
  rw [Matrix.det_fin_two, sub_eq_zero]

private def sl2SubgroupToSL : sl2SubgroupGL →* SL(2, ℝ) where
  toFun g := ⟨(g.val : Matrix (Fin 2) (Fin 2) ℝ), g.property⟩
  map_one' := by ext i j; rfl
  map_mul' _ _ := by ext i j; rfl

private def sl2GLToLorentz : sl2SubgroupGL →* OrthochronousLorentz (HypVec 1) :=
  (sl2ToLorentz norm_sl2UnitE).comp sl2SubgroupToSL

private def hypVecBasis0 : ℝ × HypVec 1 := (1, 0)

private def hypVecBasis1 : ℝ × HypVec 1 := (0, WithLp.toLp 2 (sl2UnitE, 0))

private def hypVecBasis2 : ℝ × HypVec 1 := (0, WithLp.toLp 2 (0, 1))

private lemma hypVec_ext {u v : ℝ × HypVec 1} (h0 : u.1 = v.1)
    (h1 : u.2.fst 0 = v.2.fst 0) (h2 : u.2.snd = v.2.snd) : u = v := by
  refine Prod.ext h0 ((WithLp.ext_iff 2).mpr (Prod.ext ?_ h2))
  ext i; obtain rfl := Fin.eq_zero i; exact h1

private lemma hypVec_decomp (v : ℝ × HypVec 1) :
    v = v.1 • hypVecBasis0 + (v.2.fst 0) • hypVecBasis1 + v.2.snd • hypVecBasis2 := by
  apply hypVec_ext <;> simp [hypVecBasis0, hypVecBasis1, hypVecBasis2, sl2UnitE]

private def hypVecCoordEquiv : (ℝ × HypVec 1) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![v.1, v.2.fst 0, v.2.snd]
  invFun f := f 0 • hypVecBasis0 + f 1 • hypVecBasis1 + f 2 • hypVecBasis2
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv v := (hypVec_decomp v).symm
  right_inv f := by
    ext i
    fin_cases i <;> simp [hypVecBasis0, hypVecBasis1, hypVecBasis2, sl2UnitE]

private lemma sl2ToLorentzLinear_apply (e : EuclideanSpace ℝ (Fin 1))
    (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × HypVec 1) :
    sl2ToLorentzLinear e M v =
      let w := v.1 + v.2.snd
      let u := v.1 - v.2.snd
      let y := ⟪v.2.fst, e⟫_ℝ
      let w' := M 0 0 ^ 2 * w + 2 * M 0 0 * M 0 1 * y + M 0 1 ^ 2 * u
      let y' := M 0 0 * M 1 0 * w + (M 0 0 * M 1 1 + M 0 1 * M 1 0) * y + M 0 1 * M 1 1 * u
      let u' := M 1 0 ^ 2 * w + 2 * M 1 0 * M 1 1 * y + M 1 1 ^ 2 * u
      ((w' + u') / 2, WithLp.toLp 2 (v.2.fst + (y' - y) • e, (w' - u') / 2)) :=
  rfl

private lemma isPolyLorentzHom_sl2GLToLorentz :
    IsPolyLorentzHom sl2SubgroupGL sl2GLToLorentz := by
  let b : Module.Basis (Fin 3) ℝ (ℝ × HypVec 1) :=
    (Pi.basisFun ℝ (Fin 3)).map hypVecCoordEquiv.symm
  have hb0 : b 0 = hypVecBasis0 :=
    hypVecCoordEquiv.injective (by ext i; fin_cases i <;>
      simp [b, hypVecCoordEquiv, hypVecBasis0])
  have hb1 : b 1 = hypVecBasis1 :=
    hypVecCoordEquiv.injective (by ext i; fin_cases i <;>
      simp [b, hypVecCoordEquiv, hypVecBasis1, sl2UnitE])
  have hb2 : b 2 = hypVecBasis2 :=
    hypVecCoordEquiv.injective (by ext i; fin_cases i <;>
      simp [b, hypVecCoordEquiv, hypVecBasis2])
  have hb_eq : ∀ j : Fin 3, b j = ![hypVecBasis0, hypVecBasis1, hypVecBasis2] j := fun j ↦ by
    fin_cases j
    · exact hb0
    · exact hb1
    · exact hb2
  let Eij : Fin 3 → Fin 3 → ((ℝ × HypVec 1) →L[ℝ] (ℝ × HypVec 1)) := fun i j ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ (b.repr v j) • b i
        map_add' := fun v w ↦ by simp [map_add, add_smul]
        map_smul' := fun r v ↦ by simp [map_smul, smul_smul] }
  have hclm_decomp : ∀ T : (ℝ × HypVec 1) →L[ℝ] (ℝ × HypVec 1),
      T = ∑ i : Fin 3, ∑ j : Fin 3, (b.repr (T (b j)) i) • Eij i j := fun T ↦ by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hv : v = ∑ j : Fin 3, (b.repr v j) • b j := (b.sum_repr v).symm
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, sum_apply, smul_apply, Eij,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    have hsum : ∀ j : Fin 3, (b.repr v j) • T (b j) =
        ∑ i : Fin 3, (b.repr (T (b j)) i) • ((b.repr v j) • b i) := fun j ↦ by
      conv_lhs => rw [← b.sum_repr (T (b j)), Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, smul_smul, mul_comm]
    simp_rw [hsum]
    exact Finset.sum_comm
  have h_inner_e : ∀ x : EuclideanSpace ℝ (Fin 1), ⟪x, sl2UnitE⟫_ℝ = x 0 := fun x ↦ by
    simp [sl2UnitE]
  let X := MvPolynomial.X (R := ℝ) (σ := Fin 2 × Fin 2)
  let polyMat : Fin 3 → Fin 3 → MvPolynomial (Fin 2 × Fin 2) ℝ := fun i j ↦
    match i, j with
    | 0, 0 => (X (0, 0) ^ 2 + X (0, 1) ^ 2 + X (1, 0) ^ 2 + X (1, 1) ^ 2) *
        MvPolynomial.C (1 / 2 : ℝ)
    | 0, 1 => X (0, 0) * X (0, 1) + X (1, 0) * X (1, 1)
    | 0, 2 => (X (0, 0) ^ 2 - X (0, 1) ^ 2 + X (1, 0) ^ 2 - X (1, 1) ^ 2) *
        MvPolynomial.C (1 / 2 : ℝ)
    | 1, 0 => X (0, 0) * X (1, 0) + X (0, 1) * X (1, 1)
    | 1, 1 => X (0, 0) * X (1, 1) + X (0, 1) * X (1, 0)
    | 1, 2 => X (0, 0) * X (1, 0) - X (0, 1) * X (1, 1)
    | 2, 0 => (X (0, 0) ^ 2 + X (0, 1) ^ 2 - X (1, 0) ^ 2 - X (1, 1) ^ 2) *
        MvPolynomial.C (1 / 2 : ℝ)
    | 2, 1 => X (0, 0) * X (0, 1) - X (1, 0) * X (1, 1)
    | 2, 2 => (X (0, 0) ^ 2 - X (0, 1) ^ 2 - X (1, 0) ^ 2 + X (1, 1) ^ 2) *
        MvPolynomial.C (1 / 2 : ℝ)
  have hpoly_entry : ∀ (g : sl2SubgroupGL) (i j : Fin 3),
      b.repr ((sl2GLToLorentz g).toCLM (b j)) i =
        MvPolynomial.aeval (Function.uncurry (g.val : Matrix (Fin 2) (Fin 2) ℝ)) (polyMat i j) := by
    intro g i j
    have hval : (sl2GLToLorentz g).toCLM (b j) =
        sl2ToLorentzLinear sl2UnitE (g.val : Matrix (Fin 2) (Fin 2) ℝ) (b j) :=
      sl2ToLorentz_apply norm_sl2UnitE (sl2SubgroupToSL g) (b j)
    have hrepr : ∀ (w : ℝ × HypVec 1) (k : Fin 3),
        b.repr w k = hypVecCoordEquiv w k := fun w k ↦ by
      simp [b, hypVecCoordEquiv]
    rw [hval, sl2ToLorentzLinear_apply, hrepr, hb_eq j]
    fin_cases j <;> fin_cases i <;>
      simp [hypVecBasis0, hypVecBasis1, hypVecBasis2, hypVecCoordEquiv, polyMat, h_inner_e,
        sl2UnitE, X] <;>
      dsimp [Function.uncurry] <;>
      ring
  intro φ
  refine ⟨∑ i : Fin 3, ∑ j : Fin 3, MvPolynomial.C (φ (Eij i j)) * polyMat i j, fun g ↦ ?_⟩
  conv_lhs => rw [hclm_decomp (sl2GLToLorentz g).toCLM]
  simp only [map_sum, map_smul, map_mul, smul_eq_mul, MvPolynomial.aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hpoly_entry g i j, mul_comm]

private lemma isCompact_ker_sl2GLToLorentz :
    IsCompact (sl2GLToLorentz.ker : Set sl2SubgroupGL) := by
  let gNeg : sl2SubgroupGL := ⟨-1, by simp [sl2SubgroupGL, Matrix.det_neg]⟩
  refine Set.Finite.isCompact
    ((Set.finite_singleton (1 : sl2SubgroupGL)).insert gNeg |>.subset ?_)
  intro g hg
  rw [SetLike.mem_coe, MonoidHom.mem_ker] at hg
  have hpsl : psl2RealToLorentz ((sl2SubgroupToSL g : SL(2, ℝ)) : PSL(2, ℝ)) = 1 := by
    rw [psl2RealToLorentz_mk]
    exact hg
  have h1 : ((sl2SubgroupToSL g : SL(2, ℝ)) : PSL(2, ℝ)) = 1 :=
    psl2RealToLorentz_injective (hpsl.trans (map_one psl2RealToLorentz).symm)
  rw [QuotientGroup.eq_one_iff,
    Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at h1
  rcases h1 with h | h
  · right
    apply Subtype.ext; apply Units.ext; ext i j
    exact congrArg (fun M : SL(2, ℝ) ↦ (M : Matrix (Fin 2) (Fin 2) ℝ) i j) h
  · left
    apply Subtype.ext; apply Units.ext; ext i j
    exact congrArg (fun M : SL(2, ℝ) ↦ (M : Matrix (Fin 2) (Fin 2) ℝ) i j) h

private def sl2Rot (φ : ℝ) : SL(2, ℝ) :=
  ⟨Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then Real.cos φ else if i = 0 ∧ j = 1 then Real.sin φ
    else if i = 1 ∧ j = 0 then -Real.sin φ else Real.cos φ, by
      rw [Matrix.det_fin_two]; simp [← sq, Real.cos_sq_add_sin_sq]⟩

private lemma sl2ToLorentz_sl2Rot_apply (φ : ℝ) :
    sl2ToLorentz norm_sl2UnitE (sl2Rot φ) hypVecBasis0 = hypVecBasis0 ∧
    sl2ToLorentz norm_sl2UnitE (sl2Rot φ) hypVecBasis1 =
      (0, WithLp.toLp 2 (Real.cos (2 * φ) • sl2UnitE, Real.sin (2 * φ))) ∧
    sl2ToLorentz norm_sl2UnitE (sl2Rot φ) hypVecBasis2 =
      (0, WithLp.toLp 2 ((-Real.sin (2 * φ)) • sl2UnitE, Real.cos (2 * φ))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sl2ToLorentz_apply, sl2ToLorentzLinear_apply]
    apply hypVec_ext
    · simp [sl2Rot, hypVecBasis0, Real.cos_sq_add_sin_sq]
    · simp [sl2Rot, hypVecBasis0]; ring
    · simp [sl2Rot, hypVecBasis0]
  · rw [sl2ToLorentz_apply, sl2ToLorentzLinear_apply]
    apply hypVec_ext
    · simp [sl2Rot, hypVecBasis1]; ring
    · simp [sl2Rot, hypVecBasis1, Real.cos_two_mul']; ring
    · simp [sl2Rot, hypVecBasis1, Real.sin_two_mul]; ring
  · rw [sl2ToLorentz_apply, sl2ToLorentzLinear_apply]
    apply hypVec_ext
    · simp [sl2Rot, hypVecBasis2]
    · simp [sl2Rot, hypVecBasis2, Real.sin_two_mul]; ring
    · simp [sl2Rot, hypVecBasis2, Real.cos_two_mul']; ring

private lemma specialOrthochronousLorentzSubgroup_le_range_psl2RealToLorentz :
    specialOrthochronousLorentzSubgroup (HypVec 1) ≤ psl2RealToLorentz.range := by
  intro g hg
  let z : ℍ := upperHalfPlaneToHypSpace1.symm (g • (HyperboloidSpace.origin : HypSpace 1))
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq PSL(2, ℝ) UpperHalfPlane.I z
  have hk_fix : ((psl2RealToLorentz h)⁻¹ * g) • (HyperboloidSpace.origin : HypSpace 1) =
      HyperboloidSpace.origin := by
    rw [mul_smul, inv_smul_eq_iff]
    calc g • (HyperboloidSpace.origin : HypSpace 1)
        = upperHalfPlaneToHypSpace1 z := (upperHalfPlaneToHypSpace1.apply_symm_apply _).symm
      _ = upperHalfPlaneToHypSpace1 (h • UpperHalfPlane.I) := by rw [hh]
      _ = psl2RealToLorentz h • (HyperboloidSpace.origin : HypSpace 1) := by
          rw [upperHalfPlaneToHypSpace1_smul, upperHalfPlaneToHypSpace1_I]
  let k : OrthochronousLorentz (HypVec 1) := (psl2RealToLorentz h)⁻¹ * g
  have hk_det : (OrthochronousLorentz.detHom k : ℝ) = 1 := by
    have hh1 : OrthochronousLorentz.detHom (psl2RealToLorentz h) = 1 :=
      Units.val_eq_one.mp
        (mem_specialOrthochronousLorentzSubgroup.mp (psl2RealToLorentz_mem_special h))
    have hg1 : OrthochronousLorentz.detHom g = 1 :=
      Units.val_eq_one.mp (mem_specialOrthochronousLorentzSubgroup.mp hg)
    rw [map_mul, map_inv, hh1, hg1, inv_one, mul_one, Units.val_one]
  have hk0 : k hypVecBasis0 = hypVecBasis0 := by
    have h0 := congrArg HyperboloidSpace.toHyperboloid hk_fix
    simpa [k, HyperboloidSpace.toHyperboloid_smul, OrthochronousLorentz.coe_smul_hyperboloid,
      HyperboloidSpace.val_origin, hypVecBasis0] using congrArg Subtype.val h0
  have hform : ∀ u v : ℝ × HypVec 1,
      lorentzForm u v = -u.1 * v.1 + u.2.fst 0 * v.2.fst 0 + u.2.snd * v.2.snd := fun u v ↦ by
    rw [lorentzForm_apply, WithLp.prod_inner_apply, PiLp.inner_apply, Fin.sum_univ_one]
    simp [RCLike.inner_apply, conj_trivial]; ring
  have h0_1 : hypVecBasis0.1 = 1 := rfl
  have h0_21 : hypVecBasis0.2.fst 0 = 0 := rfl
  have h0_22 : hypVecBasis0.2.snd = 0 := rfl
  have h1_1 : hypVecBasis1.1 = 0 := rfl
  have h1_21 : hypVecBasis1.2.fst 0 = 1 := by simp [hypVecBasis1, sl2UnitE]
  have h1_22 : hypVecBasis1.2.snd = 0 := rfl
  have h2_1 : hypVecBasis2.1 = 0 := rfl
  have h2_21 : hypVecBasis2.2.fst 0 = 0 := rfl
  have h2_22 : hypVecBasis2.2.snd = 1 := rfl
  have hk1_0 : (k hypVecBasis1).1 = 0 := by
    have q := k.lorentzForm_map hypVecBasis0 hypVecBasis1
    rw [hk0, hform, hform, h0_1, h0_21, h0_22, h1_1, h1_21, h1_22] at q
    linarith
  have hk2_0 : (k hypVecBasis2).1 = 0 := by
    have q := k.lorentzForm_map hypVecBasis0 hypVecBasis2
    rw [hk0, hform, hform, h0_1, h0_21, h0_22, h2_1, h2_21, h2_22] at q
    linarith
  set a' := (k hypVecBasis1).2.fst 0
  set b' := (k hypVecBasis1).2.snd
  set b := (k hypVecBasis2).2.fst 0
  set a := (k hypVecBasis2).2.snd
  have hsq1 : a' ^ 2 + b' ^ 2 = 1 := by
    have q := k.lorentzForm_map hypVecBasis1 hypVecBasis1
    rw [hform, hform, hk1_0, h1_1, h1_21, h1_22] at q
    dsimp only [a', b']
    nlinarith
  have hsq2 : b ^ 2 + a ^ 2 = 1 := by
    have q := k.lorentzForm_map hypVecBasis2 hypVecBasis2
    rw [hform, hform, hk2_0, h2_1, h2_21, h2_22] at q
    dsimp only [a, b]
    nlinarith
  have h12 : a' * b + b' * a = 0 := by
    have q := k.lorentzForm_map hypVecBasis1 hypVecBasis2
    rw [hform, hform, hk1_0, hk2_0, h1_1, h1_21, h1_22, h2_1, h2_21, h2_22] at q
    dsimp only [a, b, a', b']
    linarith
  have hdet_mat : a' * a - b * b' = 1 := by
    let b3 : Module.Basis (Fin 3) ℝ (ℝ × HypVec 1) :=
      (Pi.basisFun ℝ (Fin 3)).map hypVecCoordEquiv.symm
    have hb0 : b3 0 = hypVecBasis0 :=
      hypVecCoordEquiv.injective (by ext i; fin_cases i <;>
        simp [b3, hypVecCoordEquiv, hypVecBasis0])
    have hb1 : b3 1 = hypVecBasis1 :=
      hypVecCoordEquiv.injective (by ext i; fin_cases i <;>
        simp [b3, hypVecCoordEquiv, hypVecBasis1, sl2UnitE])
    have hb2 : b3 2 = hypVecBasis2 :=
      hypVecCoordEquiv.injective (by ext i; fin_cases i <;>
        simp [b3, hypVecCoordEquiv, hypVecBasis2])
    have hcoord : ∀ v : ℝ × HypVec 1,
        hypVecCoordEquiv v 0 = v.1 ∧
        hypVecCoordEquiv v 1 = v.2.fst 0 ∧
        hypVecCoordEquiv v 2 = v.2.snd := fun _ ↦ ⟨rfl, rfl, rfl⟩
    rw [OrthochronousLorentz.detHom_apply_val, ← LinearMap.det_toMatrix b3] at hk_det
    have hM : ∀ i j : Fin 3,
        LinearMap.toMatrix b3 b3 k.toCLM.toLinearMap i j = hypVecCoordEquiv (k (b3 j)) i :=
      fun i j ↦ by simp [LinearMap.toMatrix_apply, b3, hypVecCoordEquiv]
    rw [Matrix.det_fin_three] at hk_det
    simp only [hM, hb0, hb1, hb2, hk0] at hk_det
    rw [(hcoord hypVecBasis0).1, (hcoord hypVecBasis0).2.1, (hcoord hypVecBasis0).2.2,
      h0_1, h0_21, h0_22,
      (hcoord (k hypVecBasis1)).1, (hcoord (k hypVecBasis1)).2.1,
      (hcoord (k hypVecBasis1)).2.2, hk1_0,
      (hcoord (k hypVecBasis2)).1, (hcoord (k hypVecBasis2)).2.1,
      (hcoord (k hypVecBasis2)).2.2, hk2_0] at hk_det
    dsimp only [a, b, a', b']
    linarith
  have ha'_eq : a' = a := by linear_combination -a' * hsq2 + a * hdet_mat + b * h12
  have hb'_eq : b' = -b := by linear_combination -b' * hsq2 - b * hdet_mat + a * h12
  let φ : ℝ := if 0 ≤ b then -(Real.arccos a / 2) else Real.arccos a / 2
  have hcos2 : Real.cos (2 * φ) = a := by
    have hab : -1 ≤ a ∧ a ≤ 1 := by
      rw [← abs_le, ← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg b]
    dsimp only [φ]
    split_ifs
    · rw [mul_neg, mul_div_cancel₀ _ two_ne_zero, Real.cos_neg, Real.cos_arccos hab.1 hab.2]
    · rw [mul_div_cancel₀ _ two_ne_zero, Real.cos_arccos hab.1 hab.2]
  have hsin2 : -Real.sin (2 * φ) = b := by
    dsimp only [φ]
    split_ifs with hb
    · rw [mul_neg, mul_div_cancel₀ _ two_ne_zero, Real.sin_neg, neg_neg, Real.sin_arccos,
        show 1 - a ^ 2 = b ^ 2 by linarith, Real.sqrt_sq hb]
    · push Not at hb
      rw [mul_div_cancel₀ _ two_ne_zero, Real.sin_arccos,
        show 1 - a ^ 2 = b ^ 2 by linarith, Real.sqrt_sq_eq_abs, abs_of_neg hb, neg_neg]
  have hk_eq : k = psl2RealToLorentz (sl2Rot φ : PSL(2, ℝ)) := by
    rw [psl2RealToLorentz_mk]
    obtain ⟨hs0, hs1, hs2⟩ := sl2ToLorentz_sl2Rot_apply φ
    have hk1_eq : k hypVecBasis1 = sl2ToLorentz norm_sl2UnitE (sl2Rot φ) hypVecBasis1 := by
      rw [hs1]
      apply hypVec_ext
      · exact hk1_0
      · simp [a', ha'_eq, hcos2, sl2UnitE]
      · simp [b', hb'_eq, ← hsin2]
    have hk2_eq : k hypVecBasis2 = sl2ToLorentz norm_sl2UnitE (sl2Rot φ) hypVecBasis2 := by
      rw [hs2]
      apply hypVec_ext
      · exact hk2_0
      · simp [b, ← hsin2, sl2UnitE]
      · simp [a, hcos2]
    refine OrthochronousLorentz.ext fun v ↦ ?_
    have hlin : ∀ T : OrthochronousLorentz (HypVec 1),
        T v = v.1 • T hypVecBasis0 + (v.2.fst 0) • T hypVecBasis1 +
          v.2.snd • T hypVecBasis2 := fun T ↦ by
      conv_lhs => rw [hypVec_decomp v]
      change T.toCLM _ = _
      simp only [map_add, map_smul]; rfl
    rw [hlin k, hlin (sl2ToLorentz norm_sl2UnitE (sl2Rot φ)), hk0, hs0, hk1_eq, hk2_eq]
  refine ⟨h * (sl2Rot φ : PSL(2, ℝ)), ?_⟩
  rw [map_mul, ← hk_eq]
  change psl2RealToLorentz h * ((psl2RealToLorentz h)⁻¹ * g) = g
  group

private lemma specialOrthochronousLorentzSubgroup_le_range_sl2GLToLorentz :
    specialOrthochronousLorentzSubgroup (HypVec 1) ≤ sl2GLToLorentz.range := by
  intro g hg
  obtain ⟨h, rfl⟩ := specialOrthochronousLorentzSubgroup_le_range_psl2RealToLorentz hg
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective h
  refine ⟨⟨(A : GL (Fin 2) ℝ), A.det_coe⟩, ?_⟩
  rw [psl2RealToLorentz_mk]
  rfl

private lemma map_integral_sl2GLToLorentz :
    ((integralGLSubgroup 2).subgroupOf sl2SubgroupGL).map sl2GLToLorentz =
      psl2zToPSL2R.range.map psl2RealToLorentz := by
  rw [← TauCeti.range_sl2zToPSL2R_eq_range_psl2zToPSL2R]
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, mem_integralGLSubgroup,
    MonoidHom.mem_range]
  constructor
  · rintro ⟨g, ⟨hg1, hg2⟩, rfl⟩
    choose zMat hzMat using hg1
    have hdet : (Matrix.of zMat).det = 1 := by
      apply Int.cast_injective (α := ℝ)
      rw [Int.cast_det, Int.cast_one]
      have hm : (Matrix.of zMat).map (Int.cast : ℤ → ℝ) =
          (g.val : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext i j; exact (hzMat i j).symm
      rw [hm]
      exact g.property
    let A : SL(2, ℤ) := ⟨Matrix.of zMat, hdet⟩
    refine ⟨sl2zToPSL2R A, ⟨A, rfl⟩, ?_⟩
    rw [sl2zToPSL2R_apply, psl2RealToLorentz_mk]
    symm
    change (sl2ToLorentz norm_sl2UnitE) (sl2SubgroupToSL g) =
      (sl2ToLorentz norm_sl2UnitE) (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) A)
    congr 1
    ext i j
    rw [Matrix.SpecialLinearGroup.map_apply_coe]
    exact hzMat i j
  · rintro ⟨_, ⟨A, rfl⟩, rfl⟩
    let M : SL(2, ℝ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) A
    let g : sl2SubgroupGL := ⟨(M : GL (Fin 2) ℝ), M.det_coe⟩
    refine ⟨g, ⟨fun i j ↦ ⟨A i j, ?_⟩, fun i j ↦ ⟨(A⁻¹ : SL(2, ℤ)) i j, ?_⟩⟩, ?_⟩
    · simp [g, M]
    · have hinv_gl : g.val⁻¹ = Matrix.SpecialLinearGroup.toGL M⁻¹ :=
        (map_inv Matrix.SpecialLinearGroup.toGL M).symm
      have hinv_mat : ((g.val⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
          ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) A⁻¹ : SL(2, ℝ)) :
            Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [hinv_gl, Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
          show M⁻¹ = Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) A⁻¹ from
            (map_inv (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) A).symm]
      rw [hinv_mat, Matrix.SpecialLinearGroup.map_apply_coe]
      rfl
    · rw [sl2zToPSL2R_apply, psl2RealToLorentz_mk]
      rfl

/-- **Positive arithmetic witness (`PSL(2, ℤ)`)**: the modular group `psl2zToPSL2R.range` is
Borel--Margulis arithmetic in `PSL(2, ℝ)`. -/
theorem isArithmetic_range_psl2zToPSL2R : IsArithmetic psl2zToPSL2R.range := by
  rw [isArithmetic_iff, ← map_integral_sl2GLToLorentz]
  exact ⟨2, sl2SubgroupGL, isRatAlgebraicGLSubgroup_sl2SubgroupGL, sl2GLToLorentz,
    isPolyLorentzHom_sl2GLToLorentz, isPolyLorentzHom_sl2GLToLorentz.continuous,
    isCompact_ker_sl2GLToLorentz, specialOrthochronousLorentzSubgroup_le_range_sl2GLToLorentz,
    Subgroup.Commensurable.refl _⟩

/-- `psl2zToPSL2R.range` is non-elementary. -/
theorem isNonElementary_range_psl2zToPSL2R : IsNonElementary psl2zToPSL2R.range :=
  isNonElementary_of_isCofinite TauCeti.ModularGroup.isCofinite_psl2zToPSL2RRange

/-- **Positive arithmetic witness (`sanovSubgroup`)**: the free cofinite non-elementary Sanov
subgroup `Fuchsian.sanovSubgroup ≤ PSL(2, ℝ)` is Borel--Margulis arithmetic. -/
theorem isArithmetic_sanovSubgroup : IsArithmetic sanovSubgroup := by
  have hle : sanovSubgroup ≤ psl2zToPSL2R.range := by
    rw [sanovSubgroup_eq_closure, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · rw [sanovA_def, ← TauCeti.range_sl2zToPSL2R_eq_range_psl2zToPSL2R]
      exact ⟨sanovMatA, rfl⟩
    · rw [sanovB_def, ← TauCeti.range_sl2zToPSL2R_eq_range_psl2zToPSL2R]
      exact ⟨sanovMatB, rfl⟩
  have hfi : (sanovSubgroup.subgroupOf psl2zToPSL2R.range).FiniteIndex :=
    ((Subgroup.isCofinite_iff_isCofinite_and_finiteIndex hle).mp sanovSubgroup_isCofinite).2
  have hidx : sanovSubgroup.relIndex psl2zToPSL2R.range ≠ 0 := hfi.index_ne_zero
  exact (isArithmetic_of_finiteIndex_le hle hidx).mpr isArithmetic_range_psl2zToPSL2R

/-- **Unconditional Borel density witness**: the commensurator of `psl2zToPSL2R.range` is dense in
`PSL(2, ℝ)` under standard Lean axioms. -/
theorem dense_commensurator_range_psl2zToPSL2R :
    Dense (Subgroup.Commensurable.commensurator psl2zToPSL2R.range : Set PSL(2, ℝ)) := by
  let φ : SL(2, ℚ) →* PSL(2, ℝ) :=
    (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))).comp
      (Matrix.SpecialLinearGroup.map (Rat.castHom ℝ))
  have hcomp : φ.comp (Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ)) = sl2zToPSL2R := by
    ext A
    change QuotientGroup.mk (Matrix.SpecialLinearGroup.map (Rat.castHom ℝ)
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ) A)) = sl2zToPSL2R A
    rw [sl2zToPSL2R_apply]
    congr 1
  have hmap_int : (Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ) :
      SL(2, ℤ) →* SL(2, ℚ)).range.map φ = psl2zToPSL2R.range := by
    rw [← TauCeti.range_sl2zToPSL2R_eq_range_psl2zToPSL2R, ← hcomp, MonoidHom.range_comp]
  have hrat_le : φ.range ≤ Subgroup.Commensurable.commensurator psl2zToPSL2R.range := by
    rintro _ ⟨q, rfl⟩
    have hq : q ∈ Subgroup.Commensurable.commensurator
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ) : SL(2, ℤ) →* SL(2, ℚ)).range := by
      rw [Matrix.SpecialLinearGroup.commensurator_range_map_intCast_rat]
      exact Subgroup.mem_top q
    rw [Subgroup.Commensurable.commensurator_mem_iff] at hq ⊢
    have hcomm := hq.map φ
    have hconj : (MulAut.conj q • (Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ) :
        SL(2, ℤ) →* SL(2, ℚ)).range).map φ = MulAut.conj (φ q) • psl2zToPSL2R.range := by
      rw [← hmap_int]
      ext x
      rw [Subgroup.mem_map, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      simp only [← map_inv, MulAut.smul_def, MulAut.conj_apply, inv_inv]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
          MulAut.conj_apply, inv_inv] at hy
        exact ⟨q⁻¹ * y * q, hy, by simp [map_mul, map_inv]⟩
      · rintro ⟨y, hy, hyx⟩
        refine ⟨q * y * q⁻¹, ?_, ?_⟩
        · rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
            MulAut.conj_apply, inv_inv]
          simpa [mul_assoc] using hy
        · rw [map_mul, map_mul, map_inv, hyx, map_inv]
          group
    rwa [hconj, hmap_int] at hcomm
  let C : Subgroup PSL(2, ℝ) :=
    (Subgroup.Commensurable.commensurator psl2zToPSL2R.range).topologicalClosure
  have hC_closed : IsClosed (C : Set PSL(2, ℝ)) := Subgroup.isClosed_topologicalClosure _
  have hup_mem : ∀ s : ℝ, ((Dynamics.sl2UpperHorocycle s : SL(2, ℝ)) : PSL(2, ℝ)) ∈ C := by
    intro s
    have hcont : Continuous fun t : ℝ ↦
        ((Dynamics.sl2UpperHorocycle t : SL(2, ℝ)) : PSL(2, ℝ)) :=
      continuous_quot_mk.comp Dynamics.continuous_sl2UpperHorocycle
    have hq_mem : ∀ q : ℚ,
        ((Dynamics.sl2UpperHorocycle (q : ℝ) : SL(2, ℝ)) : PSL(2, ℝ)) ∈ (C : Set PSL(2, ℝ)) := by
      intro q
      refine Subgroup.le_topologicalClosure _ (hrat_le ?_)
      let Q : SL(2, ℚ) := Matrix.SpecialLinearGroup.transvection (zero_ne_one' (Fin 2)) q
      refine ⟨Q, ?_⟩
      change QuotientGroup.mk (Matrix.SpecialLinearGroup.map (Rat.castHom ℝ) Q) = _
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Q, Matrix.SpecialLinearGroup.transvection_coe, Dynamics.sl2UpperHorocycle_apply]
    have hmem_cl : ((Dynamics.sl2UpperHorocycle s : SL(2, ℝ)) : PSL(2, ℝ)) ∈
        _root_.closure ((fun t : ℝ ↦ ((Dynamics.sl2UpperHorocycle t : SL(2, ℝ)) : PSL(2, ℝ))) ''
          Set.range ((↑) : ℚ → ℝ)) :=
      image_closure_subset_closure_image hcont ⟨s, Rat.denseRange_cast s, rfl⟩
    exact hC_closed.closure_subset_iff.mpr
      (Set.image_subset_iff.mpr (by rintro _ ⟨q, rfl⟩; exact hq_mem q)) hmem_cl
  have hlo_mem : ∀ s : ℝ, ((Dynamics.sl2LowerHorocycle s : SL(2, ℝ)) : PSL(2, ℝ)) ∈ C := by
    intro s
    have hcont_sl : Continuous Dynamics.sl2LowerHorocycle := by
      refine continuous_induced_rng.mpr
        (continuous_pi_iff.mpr fun i ↦ continuous_pi_iff.mpr fun j ↦ ?_)
      have hfun : (fun t : ℝ ↦ (Dynamics.sl2LowerHorocycle t : Matrix (Fin 2) (Fin 2) ℝ) i j) =
          fun t ↦ if i = j then 1 else if i = 1 ∧ j = 0 then t else 0 :=
        funext fun t ↦ Dynamics.sl2LowerHorocycle_apply t i j
      change Continuous (fun t : ℝ ↦
        (Dynamics.sl2LowerHorocycle t : Matrix (Fin 2) (Fin 2) ℝ) i j)
      rw [hfun]
      split_ifs <;> continuity
    have hcont : Continuous fun t : ℝ ↦
        ((Dynamics.sl2LowerHorocycle t : SL(2, ℝ)) : PSL(2, ℝ)) :=
      continuous_quot_mk.comp hcont_sl
    have hq_mem : ∀ q : ℚ,
        ((Dynamics.sl2LowerHorocycle (q : ℝ) : SL(2, ℝ)) : PSL(2, ℝ)) ∈ (C : Set PSL(2, ℝ)) := by
      intro q
      refine Subgroup.le_topologicalClosure _ (hrat_le ?_)
      let Q : SL(2, ℚ) := Matrix.SpecialLinearGroup.transvection (one_ne_zero' (Fin 2)) q
      refine ⟨Q, ?_⟩
      change QuotientGroup.mk (Matrix.SpecialLinearGroup.map (Rat.castHom ℝ) Q) = _
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Q, Matrix.SpecialLinearGroup.transvection_coe, Dynamics.sl2LowerHorocycle_apply]
    have hmem_cl : ((Dynamics.sl2LowerHorocycle s : SL(2, ℝ)) : PSL(2, ℝ)) ∈
        _root_.closure ((fun t : ℝ ↦ ((Dynamics.sl2LowerHorocycle t : SL(2, ℝ)) : PSL(2, ℝ))) ''
          Set.range ((↑) : ℚ → ℝ)) :=
      image_closure_subset_closure_image hcont ⟨s, Rat.denseRange_cast s, rfl⟩
    exact hC_closed.closure_subset_iff.mpr
      (Set.image_subset_iff.mpr (by rintro _ ⟨q, rfl⟩; exact hq_mem q)) hmem_cl
  let D : Subgroup SL(2, ℝ) := C.comap (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)))
  have hD_top : D = ⊤ := by
    rw [eq_top_iff, ← Dynamics.closure_range_sl2Horocycles_eq_top, Subgroup.closure_le]
    rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · exact hup_mem s
    · exact hlo_mem s
  have hC_top : C = ⊤ := by
    rw [eq_top_iff]
    intro g _
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
    exact (hD_top ▸ Subgroup.mem_top A : A ∈ D)
  exact Subgroup.dense_iff_topologicalClosure_eq_top.mpr hC_top

/-! ### 3. Non-Arithmetic and Sharpness Counterexamples (Standard Lean Axioms) -/

/-- **Non-arithmetic cyclic witness**: the hyperbolic subgroup generated by `dilation (log 2)` in
`PSL(2, ℝ)` is **not** Borel--Margulis arithmetic, because the ambient `O⁺(2, 1)` operator trace
of every positive power is `1 + 2^k + 2^{-k} ∉ ℤ`. -/
theorem not_isArithmetic_logTwoSubgroup_psl :
    ¬ IsArithmetic (Subgroup.zpowers ((dilation (Real.log 2) : SL(2, ℝ)) : PSL(2, ℝ))) := by
  intro harith
  rw [isArithmetic_iff] at harith
  let d : PSL(2, ℝ) := (dilation (Real.log 2) : SL(2, ℝ))
  have hmem : psl2RealToLorentz d ∈
      (Subgroup.zpowers d).map psl2RealToLorentz := ⟨d, Subgroup.mem_zpowers d, rfl⟩
  obtain ⟨k, hk_pos, hint⟩ := harith.exists_pow_isIntegral_trace hmem
  have hpow : psl2RealToLorentz d ^ k = lorentzBoost ((k : ℝ) * Real.log 2) := by
    rw [← map_pow]
    dsimp only [d]
    rw [← QuotientGroup.mk_pow, psl2RealToLorentz_mk]
    have hdil : (dilation (Real.log 2) : SL(2, ℝ)) ^ k =
        Dynamics.sl2Geodesic (((k : ℝ) * Real.log 2) / 2) := by
      rw [← zpow_natCast, Matrix.SpecialLinearGroup.dilation_zpow]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.SpecialLinearGroup.coe_dilation, Dynamics.sl2Geodesic_apply, mul_div_assoc]
    rw [hdil, sl2ToLorentz_geodesic norm_sl2UnitE]
  have htr : LinearMap.trace ℝ (ℝ × HypVec 1)
      ((psl2RealToLorentz d ^ k).toCLM).toLinearMap =
      (((1 + (2 : ℤ) ^ k + (2 : ℤ) ^ (2 * k) : ℤ) : ℚ) / ((2 : ℤ) ^ k : ℚ) : ℚ) := by
    rw [hpow]
    let b : Module.Basis (Fin 3) ℝ (ℝ × HypVec 1) :=
      (Pi.basisFun ℝ (Fin 3)).map hypVecCoordEquiv.symm
    have hb0 : b 0 = hypVecBasis0 :=
      hypVecCoordEquiv.injective (by ext i; fin_cases i <;>
        simp [b, hypVecCoordEquiv, hypVecBasis0])
    have hb1 : b 1 = hypVecBasis1 :=
      hypVecCoordEquiv.injective (by ext i; fin_cases i <;>
        simp [b, hypVecCoordEquiv, hypVecBasis1, sl2UnitE])
    have hb2 : b 2 = hypVecBasis2 :=
      hypVecCoordEquiv.injective (by ext i; fin_cases i <;>
        simp [b, hypVecCoordEquiv, hypVecBasis2])
    have hboost_apply : ∀ (t : ℝ) (v : ℝ × HypVec 1),
        lorentzBoost t v = (Real.cosh t * v.1 + Real.sinh t * v.2.snd,
          WithLp.toLp 2 (v.2.fst, Real.sinh t * v.1 + Real.cosh t * v.2.snd)) := fun t v ↦ by
      rw [lorentzBoost_eq_similarity, lorentzSimilarity_apply_eq]
      simp only [LinearIsometryEquiv.coe_refl, id_eq, inner_zero_right, mul_zero, add_zero,
        norm_zero, zero_pow two_ne_zero, smul_zero, ← Real.exp_neg]
      apply hypVec_ext
      · rw [Real.cosh_eq, Real.sinh_eq]; ring
      · simp
      · rw [Real.cosh_eq, Real.sinh_eq]; ring_nf
    rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, Fin.sum_univ_three]
    have hrepr : ∀ (w : ℝ × HypVec 1) (j : Fin 3),
        b.repr w j = hypVecCoordEquiv w j := fun w j ↦ by
      simp [b, hypVecCoordEquiv]
    have h00 : LinearMap.toMatrix b b
        (lorentzBoost ((k : ℝ) * Real.log 2)).toCLM.toLinearMap 0 0 =
        Real.cosh ((k : ℝ) * Real.log 2) := by
      rw [LinearMap.toMatrix_apply, hrepr, hb0]
      change (lorentzBoost ((k : ℝ) * Real.log 2) hypVecBasis0).1 = _
      rw [hboost_apply]; simp [hypVecBasis0]
    have h11 : LinearMap.toMatrix b b
        (lorentzBoost ((k : ℝ) * Real.log 2)).toCLM.toLinearMap 1 1 = 1 := by
      rw [LinearMap.toMatrix_apply, hrepr, hb1]
      change (lorentzBoost ((k : ℝ) * Real.log 2) hypVecBasis1).2.fst 0 = 1
      rw [hboost_apply]; simp [hypVecBasis1, sl2UnitE]
    have h22 : LinearMap.toMatrix b b
        (lorentzBoost ((k : ℝ) * Real.log 2)).toCLM.toLinearMap 2 2 =
        Real.cosh ((k : ℝ) * Real.log 2) := by
      rw [LinearMap.toMatrix_apply, hrepr, hb2]
      change (lorentzBoost ((k : ℝ) * Real.log 2) hypVecBasis2).2.snd = _
      rw [hboost_apply]; simp [hypVecBasis2]
    simp only [Matrix.diag_apply, h00, h11, h22]
    rw [Real.cosh_eq, show (k : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ k) by rw [Real.log_pow],
      Real.exp_neg, Real.exp_log (by positivity)]
    push_cast
    rw [show (2 : ℝ) ^ (2 * k) = ((2 : ℝ) ^ k) ^ 2 by rw [mul_comm, pow_mul]]
    have h2k : ((2 : ℝ) ^ k) ≠ 0 := by positivity
    field_simp [h2k]
    ring
  rw [htr, isIntegral_ratCast_iff] at hint
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [eq_intCast] at hz
  have h2k_ne : ((2 : ℚ) ^ k) ≠ 0 := by positivity
  have hz_int : z * (2 : ℤ) ^ k = 1 + (2 : ℤ) ^ k + (2 : ℤ) ^ (2 * k) := by
    have hq : ((z * (2 : ℤ) ^ k : ℤ) : ℚ) =
        ((1 + (2 : ℤ) ^ k + (2 : ℤ) ^ (2 * k) : ℤ) : ℚ) := by
      push_cast
      calc (z : ℚ) * (2 : ℚ) ^ k
          = (((1 + (2 : ℤ) ^ k + (2 : ℤ) ^ (2 * k) : ℤ) : ℚ) / (2 : ℚ) ^ k) * (2 : ℚ) ^ k := by
            simpa using congrArg (· * (2 : ℚ) ^ k) hz
        _ = 1 + (2 : ℚ) ^ k + (2 : ℚ) ^ (2 * k) := by
            push_cast; field_simp [h2k_ne]
    exact_mod_cast hq
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
  have heven := congrArg (· % 2) hz_int
  rw [pow_succ, ← mul_assoc, Int.mul_emod_left,
    show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ, Int.add_emod, Int.add_emod,
    Int.mul_emod_left] at heven
  norm_num at heven

/-- For every `t ≠ 0`, the cyclic dilation group `⟨dilation t⟩ ≤ PSL(2, ℝ)` is discrete. -/
theorem discreteTopology_zpowers_dilation (t : ℝ) (ht : t ≠ 0) :
    DiscreteTopology (Subgroup.zpowers ((dilation t : SL(2, ℝ)) : PSL(2, ℝ))) := by
  let Γ := Subgroup.zpowers ((dilation t : SL(2, ℝ)) : PSL(2, ℝ))
  let ε : ℝ := min (1 / 2) (min (1 - Real.exp (-|t| / 2)) (Real.exp (|t| / 2) - 1))
  have hε : 0 < ε := by
    have ht2 : 0 < |t| / 2 := half_pos (abs_pos.mpr ht)
    refine lt_min (by norm_num) (lt_min (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht2)))
  let W : Set PSL(2, ℝ) := QuotientGroup.mk '' {A : SL(2, ℝ) | |A 0 0 - 1| < ε}
  have hcont00 : Continuous fun A : SL(2, ℝ) ↦ A 0 0 :=
    (continuous_apply 0).comp ((continuous_apply 0).comp continuous_subtypeVal)
  have hopen : IsOpen W := QuotientGroup.isOpenQuotientMap_mk.isOpenMap _
    (isOpen_Iio.preimage (hcont00.sub continuous_const).abs)
  have hpre : (Subtype.val ⁻¹' W : Set Γ) = {1} := by
    ext ⟨g, hg⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, Subgroup.coe_one]
    constructor
    · rintro ⟨A, hA00, hAg⟩
      change |A 0 0 - 1| < ε at hA00
      obtain ⟨k, hgk⟩ := Subgroup.mem_zpowers_iff.mp hg
      have hA_eq : (A : PSL(2, ℝ)) = ((dilation ((k : ℝ) * t) : SL(2, ℝ)) : PSL(2, ℝ)) := by
        rw [hAg, ← hgk, ← QuotientGroup.mk_zpow, Matrix.SpecialLinearGroup.dilation_zpow]
      rcases Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mp hA_eq with hpos | hneg
      · have h00 : A 0 0 = Real.exp ((k : ℝ) * t / 2) := by
          simpa [Matrix.SpecialLinearGroup.coe_dilation] using
            (congrArg (fun M : SL(2, ℝ) ↦ M 0 0) hpos).symm
        have hk0 : k = 0 := by
          by_contra hk_ne
          have hge : |t| / 2 ≤ |(k : ℝ) * t / 2| := by
            rw [abs_div, abs_mul, abs_two]
            have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
            nlinarith [abs_pos.mpr ht]
          rw [h00] at hA00
          rcases le_abs.mp hge with h1 | h1
          · have hexp := Real.exp_le_exp.mpr h1
            have hε1 : ε ≤ Real.exp (|t| / 2) - 1 :=
              (min_le_right _ _).trans (min_le_right _ _)
            linarith [le_abs_self (Real.exp ((k : ℝ) * t / 2) - 1)]
          · have hexp := Real.exp_le_exp.mpr (show (k : ℝ) * t / 2 ≤ -|t| / 2 by linarith)
            have hε2 : ε ≤ 1 - Real.exp (-|t| / 2) :=
              (min_le_right _ _).trans (min_le_left _ _)
            linarith [neg_le_abs (Real.exp ((k : ℝ) * t / 2) - 1)]
        rw [← hgk, hk0, _root_.zpow_zero]
      · have h00 : A 0 0 = -Real.exp ((k : ℝ) * t / 2) := by
          have h := congrArg (fun M : SL(2, ℝ) ↦ M 0 0) hneg
          simp [Matrix.SpecialLinearGroup.coe_dilation] at h
          linarith
        have hlt : |A 0 0 - 1| < 1 / 2 := lt_of_lt_of_le hA00 (min_le_left _ _)
        rw [h00, abs_lt] at hlt
        linarith [Real.exp_pos ((k : ℝ) * t / 2)]
    · rintro rfl
      exact ⟨1, by simpa using hε, rfl⟩
  exact discreteTopology_of_isOpen_singleton_one
    (hpre ▸ (isOpen_induced_iff.mpr ⟨W, hopen, rfl⟩))

/-- For every `t ≠ 0`, the axis set of `⟨dilation t⟩ ≤ PSL(2, ℝ)` is the single vertical geodesic
`{Set.range (geodesicLine 1)}`. -/
theorem axisSet_zpowers_dilation (t : ℝ) (ht : t ≠ 0) :
    axisSet (Subgroup.zpowers ((dilation t : SL(2, ℝ)) : PSL(2, ℝ))) =
      {Set.range (geodesicLine 1)} := by
  let d : PSL(2, ℝ) := (dilation t : SL(2, ℝ))
  have hd_hyp : TauCeti.UpperHalfPlane.IsHyperbolic d := by
    rw [isHyperbolic_iff_pslIsHyperbolic, isHyperbolic_iff_exists_conj_dilation]
    rcases lt_or_gt_of_ne ht with hneg | hpos
    · refine ⟨TauCeti.pslS, -t, neg_pos.mpr hneg, ?_⟩
      rw [TauCeti.pslS_inv, TauCeti.UpperHalfPlane.pslS_mul_dilation_mul_pslS, neg_neg]
    · exact ⟨1, t, hpos, by simp [d]⟩
  have hd_axis : Set.range (geodesicLine (hyperbolicAxis hd_hyp)) =
      Set.range (geodesicLine 1) := by
    symm
    refine range_geodesicLine_eq_hyperbolicAxis_of_smul_range_eq hd_hyp ?_
    ext z
    simp only [Set.mem_smul_set, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      refine ⟨s + t, ?_⟩
      dsimp only [d]
      rw [smul_geodesicLine, mul_one, ← one_mul ((dilation t : SL(2, ℝ)) : PSL(2, ℝ)),
        geodesicLine_mul_dilation, add_comm]
    · rintro ⟨s, rfl⟩
      refine ⟨geodesicLine 1 (s - t), ⟨s - t, rfl⟩, ?_⟩
      dsimp only [d]
      rw [smul_geodesicLine, mul_one, ← one_mul ((dilation t : SL(2, ℝ)) : PSL(2, ℝ)),
        geodesicLine_mul_dilation, add_sub_cancel]
  ext L
  simp only [mem_axisSet_iff, Subgroup.mem_zpowers_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨g, hg_hyp, ⟨k, rfl⟩, rfl⟩
    have hinv : (d ^ k) • Set.range (geodesicLine 1) = Set.range (geodesicLine 1) := by
      have hdk : d ^ k = ((dilation ((k : ℝ) * t) : SL(2, ℝ)) : PSL(2, ℝ)) := by
        dsimp only [d]
        rw [← QuotientGroup.mk_zpow, Matrix.SpecialLinearGroup.dilation_zpow]
      ext z
      simp only [Set.mem_smul_set, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
        refine ⟨s + (k : ℝ) * t, ?_⟩
        rw [hdk, smul_geodesicLine, mul_one,
          ← one_mul ((dilation ((k : ℝ) * t) : SL(2, ℝ)) : PSL(2, ℝ)),
          geodesicLine_mul_dilation, add_comm]
      · rintro ⟨s, rfl⟩
        refine ⟨geodesicLine 1 (s - (k : ℝ) * t), ⟨s - (k : ℝ) * t, rfl⟩, ?_⟩
        rw [hdk, smul_geodesicLine, mul_one,
          ← one_mul ((dilation ((k : ℝ) * t) : SL(2, ℝ)) : PSL(2, ℝ)),
          geodesicLine_mul_dilation, add_sub_cancel]
    exact (range_geodesicLine_eq_hyperbolicAxis_of_smul_range_eq hg_hyp hinv).symm
  · rintro rfl
    exact ⟨d, hd_hyp, ⟨1, pow_one d⟩, hd_axis.symm⟩

/-- **Sharpness witness (`autAxes` non-density)**: for any `t ≠ 0`, `⟨dilation t⟩` is discrete yet
elementary, and every element of `autAxes ⟨dilation t⟩` preserves the imaginary axis `{re = 0}`,
so `autAxes ⟨dilation t⟩` is not dense in `PSL(2, ℝ)`. -/
theorem not_dense_autAxes_zpowers_dilation (t : ℝ) (ht : t ≠ 0) :
    ¬ Dense (autAxes
      (Subgroup.zpowers ((dilation t : SL(2, ℝ)) : PSL(2, ℝ))) : Set PSL(2, ℝ)) := by
  let Γ := Subgroup.zpowers ((dilation t : SL(2, ℝ)) : PSL(2, ℝ))
  let F : Set PSL(2, ℝ) := {g : PSL(2, ℝ) | (g • UpperHalfPlane.I).re = 0}
  have hF_closed : IsClosed F := by
    have hcont : Continuous fun g : PSL(2, ℝ) ↦ (g • UpperHalfPlane.I).re :=
      Complex.continuous_re.comp (UpperHalfPlane.continuous_coe.comp
        (continuous_id.smul continuous_const))
    exact isClosed_singleton.preimage hcont
  have hsub : (autAxes Γ : Set PSL(2, ℝ)) ⊆ F := by
    intro g hg
    have hL : g • Set.range (geodesicLine 1) ∈ axisSet Γ :=
      (mem_autAxes_iff_forall.mp hg _).mpr
        ((axisSet_zpowers_dilation t ht).symm ▸ Set.mem_singleton _)
    rw [axisSet_zpowers_dilation t ht, Set.mem_singleton_iff] at hL
    have hmem : g • UpperHalfPlane.I ∈ Set.range (geodesicLine 1) := by
      rw [← hL]
      exact Set.smul_mem_smul_set ⟨0, (geodesicLine_zero 1).trans (one_smul _ _)⟩
    obtain ⟨s, hs⟩ := hmem
    rw [geodesicLine_one_eq_dilation_smul_I] at hs
    have hre := congrArg (fun z : ℍ ↦ z.re) hs
    simpa [F, ← UpperHalfPlane.coe_re, UpperHalfPlane.pslMk_smul, coe_dilation_smul]
      using hre.symm
  intro hdense
  have hmem_F : Matrix.ProjectiveSpecialLinearGroup.upperRightHom (1 : ℝ) ∈ F :=
    closure_minimal hsub hF_closed (hdense _)
  have hre : ((Matrix.ProjectiveSpecialLinearGroup.upperRightHom (1 : ℝ)) •
      UpperHalfPlane.I).re = 1 := by
    rw [← UpperHalfPlane.coe_re, TauCeti.UpperHalfPlane.upperRightHom_smul,
      UpperHalfPlane.coe_vadd]
    simp
  linarith [show ((Matrix.ProjectiveSpecialLinearGroup.upperRightHom (1 : ℝ)) •
    UpperHalfPlane.I).re = 0 from hmem_F]

/-- **Sharpness witness (commensurator non-density)**: for any `t ≠ 0`, the commensurator of
`⟨dilation t⟩` is not dense in `PSL(2, ℝ)`, showing that Borel density requires non-elementary
cofiniteness. -/
theorem not_dense_commensurator_zpowers_dilation (t : ℝ) (ht : t ≠ 0) :
    ¬ Dense (Subgroup.Commensurable.commensurator
      (Subgroup.zpowers ((dilation t : SL(2, ℝ)) : PSL(2, ℝ))) : Set PSL(2, ℝ)) :=
  fun hd ↦ not_dense_autAxes_zpowers_dilation t ht
    (hd.mono (SetLike.coe_subset_coe.mpr (commensurator_le_autAxes _)))

/-- Under standard Lean axioms, a discrete subgroup `Γ ≤ PSL(2, ℝ)` cannot have finite-index
intersection (`Γ.subgroupOf Δ`) inside a dense subgroup `Δ ≤ PSL(2, ℝ)`. -/
theorem not_finiteIndex_subgroupOf_of_dense {Γ Δ : Subgroup PSL(2, ℝ)}
    [DiscreteTopology Γ] (hdense : Dense (Δ : Set PSL(2, ℝ))) :
    ¬ (Γ.subgroupOf Δ).FiniteIndex := by
  intro hfi
  have hclosed_Γ : IsClosed (Γ : Set PSL(2, ℝ)) := Subgroup.isClosed_of_discreteTopology
  have hfin_q : Finite (Δ ⧸ Γ.subgroupOf Δ) := Subgroup.finite_quotient_of_finiteIndex
  let S : Set PSL(2, ℝ) :=
    ⋃ q : Δ ⧸ Γ.subgroupOf Δ, ((q.out : PSL(2, ℝ)) • (Γ : Set PSL(2, ℝ)))
  have hS_closed : IsClosed S :=
    isClosed_iUnion_of_finite fun q ↦
      (Homeomorph.smul (q.out : PSL(2, ℝ))).isClosedMap _ hclosed_Γ
  have hΔ_sub : (Δ : Set PSL(2, ℝ)) ⊆ S := by
    intro d hd
    let q : Δ ⧸ Γ.subgroupOf Δ := QuotientGroup.mk ⟨d, hd⟩
    have hmem : (q.out)⁻¹ * ⟨d, hd⟩ ∈ Γ.subgroupOf Δ := by
      rw [← QuotientGroup.eq]
      exact QuotientGroup.out_eq' q
    refine Set.mem_iUnion.mpr ⟨q, ?_⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    exact Subgroup.mem_subgroupOf.mp hmem
  have hS_univ : S = Set.univ :=
    Set.univ_subset_iff.mp (hdense.closure_eq ▸ closure_minimal hΔ_sub hS_closed)
  have hcnt_Γ : Countable Γ := inferInstance
  have hS_cnt : S.Countable := Set.countable_iUnion fun q ↦
    (Set.countable_coe_iff.mp hcnt_Γ).image _
  have hcnt_PSL : Countable PSL(2, ℝ) := by
    rw [← Set.countable_univ_iff, ← hS_univ]
    exact hS_cnt
  have hunc_PSL : Uncountable PSL(2, ℝ) :=
    (Matrix.ProjectiveSpecialLinearGroup.upperRightHom_injective (R := ℝ)).uncountable
  exact not_countable_iff.mpr hunc_PSL hcnt_PSL

/-! ### 4. Takeuchi--Borel Quaternion-Algebra Characterization (`megatheorem`) -/

/-- **Takeuchi--Borel quaternion-algebra characterization of arithmetic Fuchsian groups**: every
discrete, cofinite, arithmetic Fuchsian group `G ≤ PSL(2, ℝ)` is commensurable in `PSL(2, ℝ)` with
the norm-`1` unit subgroup `Q.unitSubgroup` of a split quaternion order `Q = (k, B, 𝒪)` in
`M₂(ℝ)`.

Citations:
* K. Takeuchi (1975), *A characterization of arithmetic Fuchsian groups*, J. Math. Soc. Japan
  27 (1975), no. 4, 600--612, Theorem 1. DOI: `10.2969/jmsj/02740600`.
* A. Borel (1981), *Commensurability classes and volumes of hyperbolic 3-manifolds*,
  Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) 8 (1981), no. 1, 1--33, §2.
* C. Maclachlan and A. W. Reid (2003), *The Arithmetic of Hyperbolic 3-Manifolds*,
  Graduate Texts in Mathematics 219, Springer-Verlag, New York, 2003, Definition 8.2.1 and
  Theorem 8.2.3. DOI: `10.1007/978-1-4757-6720-9`, ISBN `978-0-387-98386-8`.

Justification: Proving this characterization from Borel--Margulis arithmeticity requires > 5,000
LOC of absent algebraic-group infrastructure: Zariski closure over `ℚ` of an arithmetic lattice
realizing `G ≤ PSL(2, ℝ)`, decomposition of the ambient semisimple `ℚ`-algebraic group into its
`ℚ`-simple factors, projection onto the unique noncompact factor to obtain a `ℚ`-isogeny with
the Weil restriction `Res_{k/ℚ}(SL₁(B))` of a quaternion algebra `B` over a totally real number
field `k` split at one real place and ramified at all other real places, and realization of an
order `𝒪 ⊆ B` in the conjugacy position of `G`. -/
megatheorem exists_quaternionOrder_commensurable_of_isArithmetic
    (G : Subgroup PSL(2, ℝ)) [DiscreteTopology G] (hcof : G.IsCofinite)
    (harith : IsArithmetic G) :
    ∃ Q : QuaternionOrder, Subgroup.Commensurable G Q.unitSubgroup

/-- Unconditional base-case witness under standard Lean axioms: the modular group
`psl2zToPSL2R.range` is commensurable with (in fact equal to) the norm-`1` unit subgroup of the
modular split quaternion order `(ℚ, M₂(ℚ), M₂(ℤ))`. -/
example : ∃ Q : QuaternionOrder, Subgroup.Commensurable psl2zToPSL2R.range Q.unitSubgroup :=
  ⟨modularQuaternionOrder,
    modularQuaternionOrder_unitSubgroup ▸ Subgroup.Commensurable.refl _⟩

/-- Hypothesis-sharpness counterexample under standard Lean axioms: without cofiniteness and
arithmeticity, the discrete cyclic dilation group `⟨dilation (log 2)⟩` is not commensurable with
the unit subgroup of any split quaternion order `Q`, because `Q.unitSubgroup` has dense
commensurator in `PSL(2, ℝ)` while `⟨dilation (log 2)⟩` does not. -/
example : ¬ ∃ Q : QuaternionOrder, Subgroup.Commensurable
    (Subgroup.zpowers ((Matrix.SpecialLinearGroup.dilation (Real.log 2) : SL(2, ℝ)) : PSL(2, ℝ)))
    Q.unitSubgroup := by
  rintro ⟨Q, hcomm⟩
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  exact not_dense_commensurator_zpowers_dilation (Real.log 2) hlog
    (hcomm.eq ▸ Q.dense_commensurator)

/-! ### 4b. Long--Reid and Borel Commensurator Corollaries (`@[megatheorem_corollary]`) -/

/-- **Long--Reid commensurator theorem (Theorem 1)**: for every discrete, cofinite,
non-elementary arithmetic Fuchsian group `Γ ≤ PSL(2, ℝ)`, the commensurator of `Γ` in
`PSL(2, ℝ)` coincides with its axis-automorphism group `autAxes Γ`.

Citation: D. D. Long and A. W. Reid (1998), *On Fuchsian groups with the same set of axes*,
Bull. London Math. Soc. 30 (1998), 533--538, Theorem 1. -/
@[megatheorem_corollary]
theorem longReid_commensurator_eq_autAxes
    (G : Subgroup PSL(2, ℝ)) [DiscreteTopology G] (hcof : G.IsCofinite)
    (hne : IsNonElementary G) (harith : IsArithmetic G) :
    Subgroup.Commensurable.commensurator G = autAxes G := by
  obtain ⟨Q, hcomm⟩ :=
    exists_quaternionOrder_commensurable_of_isArithmetic G hcof harith
  have hiso : IsIsoaxial G Q.unitSubgroup := isIsoaxial_of_commensurable hcomm
  have hneQ : (axisSet Q.unitSubgroup).Nonempty :=
    ((isIsoaxial_def _ _).mp hiso) ▸ nonempty_axisSet_of_isNonElementary hne
  rw [hcomm.eq, autAxes_eq_of_isIsoaxial hiso]
  exact Q.commensurator_eq_autAxes hneQ

/-- **Long--Reid isoaxial commensurability theorem (Corollary)**: two discrete, cofinite,
non-elementary arithmetic Fuchsian groups `Γ₁, Γ₂ ≤ PSL(2, ℝ)` that are isoaxial (`axisSet Γ₁ =
axisSet Γ₂`) are commensurable in `PSL(2, ℝ)`.

Citation: D. D. Long and A. W. Reid (1998), *On Fuchsian groups with the same set of axes*,
Bull. London Math. Soc. 30 (1998), 533--538, Corollary. -/
@[megatheorem_corollary]
theorem longReid_commensurable_of_isIsoaxial_of_isArithmetic
    {G1 G2 : Subgroup PSL(2, ℝ)} [DiscreteTopology G1] [DiscreteTopology G2]
    (hcof1 : G1.IsCofinite) (hcof2 : G2.IsCofinite)
    (hne1 : IsNonElementary G1) (hne2 : IsNonElementary G2)
    (ha1 : IsArithmetic G1) (ha2 : IsArithmetic G2) (hiso : IsIsoaxial G1 G2) :
    Subgroup.Commensurable G1 G2 := by
  have _ := hne2
  obtain ⟨Q1, hcomm1⟩ :=
    exists_quaternionOrder_commensurable_of_isArithmetic G1 hcof1 ha1
  obtain ⟨Q2, hcomm2⟩ :=
    exists_quaternionOrder_commensurable_of_isArithmetic G2 hcof2 ha2
  have hiso1 : IsIsoaxial G1 Q1.unitSubgroup := isIsoaxial_of_commensurable hcomm1
  have hiso2 : IsIsoaxial G2 Q2.unitSubgroup := isIsoaxial_of_commensurable hcomm2
  have hisoQ : IsIsoaxial Q1.unitSubgroup Q2.unitSubgroup :=
    hiso1.symm.trans (hiso.trans hiso2)
  have hneQ1 : (axisSet Q1.unitSubgroup).Nonempty :=
    ((isIsoaxial_def _ _).mp hiso1) ▸ nonempty_axisSet_of_isNonElementary hne1
  have hcommQ : Subgroup.Commensurable Q1.unitSubgroup Q2.unitSubgroup :=
    QuaternionOrder.commensurable_unitSubgroup_of_isIsoaxial hneQ1 hisoQ
  exact hcomm1.trans (hcommQ.trans hcomm2.symm)

/-- **Borel's density theorem for commensurators of arithmetic Fuchsian groups**: for every
discrete, cofinite, non-elementary arithmetic Fuchsian group `Γ ≤ PSL(2, ℝ)`, the commensurator
`Subgroup.Commensurable.commensurator Γ` is dense in `PSL(2, ℝ)`.

Citation: A. Borel (1966), *Density and maximality of arithmetic subgroups*,
J. Reine Angew. Math. 224 (1966), 78--89. -/
@[megatheorem_corollary]
theorem borel_dense_commensurator_of_isArithmetic
    (G : Subgroup PSL(2, ℝ)) [DiscreteTopology G] (hcof : G.IsCofinite)
    (hne : IsNonElementary G) (harith : IsArithmetic G) :
    Dense (Subgroup.Commensurable.commensurator G : Set PSL(2, ℝ)) := by
  have _ := hne
  obtain ⟨Q, hcomm⟩ :=
    exists_quaternionOrder_commensurable_of_isArithmetic G hcof harith
  rw [hcomm.eq]
  exact Q.dense_commensurator

/-! ### 5. Geometric Corollaries: Dense Axis Automorphisms and Infinite Angle Multiplicity -/

/-- **Density of axis automorphisms**: for every discrete, cofinite, non-elementary arithmetic
Fuchsian group `Γ ≤ PSL(2, ℝ)`, `autAxes Γ` is dense in `PSL(2, ℝ)`. -/
@[megatheorem_corollary]
theorem dense_autAxes_of_isArithmetic (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    (hcof : Γ.IsCofinite) (hne : IsNonElementary Γ) (harith : IsArithmetic Γ) :
    Dense (autAxes Γ : Set PSL(2, ℝ)) :=
  (borel_dense_commensurator_of_isArithmetic Γ hcof hne harith).mono
    (SetLike.coe_subset_coe.mpr (commensurator_le_autAxes Γ))

/-- **Infinite index of `Γ` in `autAxes Γ`**: for every discrete, cofinite, non-elementary
arithmetic Fuchsian group `Γ ≤ PSL(2, ℝ)`, `Γ` does not have finite index in `autAxes Γ`. -/
@[megatheorem_corollary]
theorem not_finiteIndex_autAxes_of_isArithmetic (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    (hcof : Γ.IsCofinite) (hne : IsNonElementary Γ) (harith : IsArithmetic Γ) :
    ¬ (Γ.subgroupOf (autAxes Γ)).FiniteIndex :=
  not_finiteIndex_subgroupOf_of_dense (dense_autAxes_of_isArithmetic Γ hcof hne harith)

private lemma exists_pow_mem_of_commensurator {Γ : Subgroup PSL(2, ℝ)}
    {g : PSL(2, ℝ)} (hg : g ∈ Subgroup.Commensurable.commensurator Γ)
    {a : PSL(2, ℝ)} (ha : a ∈ Γ) :
    ∃ m : ℕ, 0 < m ∧ (g * a * g⁻¹) ^ m ∈ Γ := by
  rw [Subgroup.Commensurable.commensurator_mem_iff] at hg
  have hidx : Γ.relIndex (MulAut.conj g • Γ) ≠ 0 := hg.2.relIndex_ne_zero
  have hmem : g * a * g⁻¹ ∈ MulAut.conj g • Γ := by
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
      MulAut.conj_apply]
    simpa [mul_assoc] using ha
  obtain ⟨m, hm_pos, _, hm_mem⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero hidx hmem
  exact ⟨m, hm_pos, hm_mem.1⟩

private lemma hyperbolicAxis_range_pow {x : PSL(2, ℝ)}
    (hx : TauCeti.UpperHalfPlane.IsHyperbolic x)
    {m : ℕ} (hxm : TauCeti.UpperHalfPlane.IsHyperbolic (x ^ m)) :
    Set.range (geodesicLine (hyperbolicAxis hxm)) =
      Set.range (geodesicLine (hyperbolicAxis hx)) := by
  symm
  refine range_geodesicLine_eq_hyperbolicAxis_of_smul_range_eq hxm ?_
  have hpow : ∀ k : ℕ, (x ^ k) • Set.range (geodesicLine (hyperbolicAxis hx)) =
      Set.range (geodesicLine (hyperbolicAxis hx)) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_smul, ih, smul_range_geodesicLine_hyperbolicAxis]
  exact hpow m

private lemma smul_pow_eq_geodesicLine_add {x : PSL(2, ℝ)}
    (hx : TauCeti.UpperHalfPlane.IsHyperbolic x) (t : ℝ) (m : ℕ) :
    (x ^ m) • geodesicLine (hyperbolicAxis hx) t =
      geodesicLine (hyperbolicAxis hx) (t + (m : ℝ) * translationLength hx) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_smul, ih, smul_geodesicLine_hyperbolicAxis]
    congr 1; push_cast; ring

private lemma orientedAngle_self_pow_mul_left {x : PSL(2, ℝ)}
    (hx : TauCeti.UpperHalfPlane.IsHyperbolic x) {z : ℍ}
    (hz : z ∈ Set.range (geodesicLine (hyperbolicAxis hx))) {m : ℕ} (hm : 0 < m) {w : ℍ} :
    UpperHalfPlane.orientedAngle z ((x ^ m) • z) w =
      UpperHalfPlane.orientedAngle z (x • z) w := by
  obtain ⟨t, rfl⟩ := hz
  let σ : PSL(2, ℝ) := hyperbolicAxis hx * ((dilation t : SL(2, ℝ)) : PSL(2, ℝ))
  have hσI : σ • UpperHalfPlane.I = geodesicLine (hyperbolicAxis hx) t := by
    rw [← geodesicLine_zero σ, show σ = hyperbolicAxis hx * ↑(dilation t) from rfl,
      geodesicLine_mul_dilation, add_zero]
  have h1 : σ⁻¹ • (x • geodesicLine (hyperbolicAxis hx) t) =
      geodesicLine 1 (translationLength hx) := by
    rw [smul_geodesicLine_hyperbolicAxis, inv_smul_eq_iff,
      show σ = hyperbolicAxis hx * ↑(dilation t) from rfl, smul_geodesicLine, mul_one,
      geodesicLine_mul_dilation, add_comm]
  have h2 : σ⁻¹ • ((x ^ m) • geodesicLine (hyperbolicAxis hx) t) =
      geodesicLine 1 ((m : ℝ) * translationLength hx) := by
    rw [smul_pow_eq_geodesicLine_add, inv_smul_eq_iff,
      show σ = hyperbolicAxis hx * ↑(dilation t) from rfl, smul_geodesicLine, mul_one,
      geodesicLine_mul_dilation, add_comm]
  have hne1 : geodesicLine (hyperbolicAxis hx) t ≠ x • geodesicLine (hyperbolicAxis hx) t := by
    intro heq
    have htr := translationLength_pos hx
    have heq2 : geodesicLine (hyperbolicAxis hx) t =
        geodesicLine (hyperbolicAxis hx) (t + translationLength hx) :=
      heq.trans (smul_geodesicLine_hyperbolicAxis hx t)
    linarith [geodesicLine_injective (hyperbolicAxis hx) heq2]
  have hne2 : geodesicLine (hyperbolicAxis hx) t ≠
      (x ^ m) • geodesicLine (hyperbolicAxis hx) t := by
    intro heq
    have htr := mul_pos (Nat.cast_pos.mpr hm) (translationLength_pos hx)
    have heq2 : geodesicLine (hyperbolicAxis hx) t =
        geodesicLine (hyperbolicAxis hx) (t + (m : ℝ) * translationLength hx) :=
      heq.trans (smul_pow_eq_geodesicLine_add hx t m)
    linarith [geodesicLine_injective (hyperbolicAxis hx) heq2]
  have hσz : σ⁻¹ • geodesicLine (hyperbolicAxis hx) t = UpperHalfPlane.I :=
    inv_smul_eq_iff.mpr hσI.symm
  have h0 : UpperHalfPlane.orientedAngle (geodesicLine (hyperbolicAxis hx) t)
      ((x ^ m) • geodesicLine (hyperbolicAxis hx) t) (x • geodesicLine (hyperbolicAxis hx) t) =
      0 := by
    rw [← orientedAngle_smul σ⁻¹ hne2 hne1, hσz, h1, h2]
    have hmpos : 0 < (m : ℝ) * translationLength hx :=
      mul_pos (Nat.cast_pos.mpr hm) (translationLength_pos hx)
    simpa using orientedAngle_I_geodesicLine_one_rotation hmpos (translationLength_pos hx) 0
  rw [← UpperHalfPlane.orientedAngle_add _ ((x ^ m) • geodesicLine (hyperbolicAxis hx) t)
    (x • geodesicLine (hyperbolicAxis hx) t) w, h0, zero_add]

/-- **Open-neighborhood commensurator axis transport**: given discrete cofinite non-elementary
arithmetic `Γ ≤ PSL(2, ℝ)`, hyperbolic elements `a, b ∈ Γ` with distinct intersecting axes at
`z₀ ∈ ℍ`, and any nonempty open set `U ⊆ ℍ`, there exist `g ∈ commensurator Γ` and positive
exponents `m₁, m₂ > 0` such that `p₁ = (g * a * g⁻¹) ^ m₁ ∈ Γ`, `p₂ = (g * b * g⁻¹) ^ m₂ ∈ Γ`,
their axes intersect at `g • z₀ ∈ U`, and `geodesicAxisAngle p₁ p₂ = geodesicAxisAngle a b`. -/
@[megatheorem_corollary]
theorem exists_commensurable_axis_inter_in_open
    (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] (hcof : Γ.IsCofinite)
    (hne : IsNonElementary Γ) (harith : IsArithmetic Γ)
    {a b : PSL(2, ℝ)} (ha : a ∈ Γ) (hb : b ∈ Γ)
    (hha : TauCeti.UpperHalfPlane.IsHyperbolic a)
    (hhb : TauCeti.UpperHalfPlane.IsHyperbolic b)
    (hab : AxesIntersect a b)
    {z₀ : ℍ}
    (hz₀₁ : z₀ ∈ Set.range (geodesicLine (hyperbolicAxis hha)))
    (hz₀₂ : z₀ ∈ Set.range (geodesicLine (hyperbolicAxis hhb)))
    {U : Set ℍ} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ∃ (g : PSL(2, ℝ)) (m₁ m₂ : ℕ),
      g ∈ Subgroup.Commensurable.commensurator Γ ∧
      0 < m₁ ∧ 0 < m₂ ∧
      (g * a * g⁻¹) ^ m₁ ∈ Γ ∧
      (g * b * g⁻¹) ^ m₂ ∈ Γ ∧
      g • z₀ ∈ U ∧
      AxesIntersect ((g * a * g⁻¹) ^ m₁) ((g * b * g⁻¹) ^ m₂) ∧
      geodesicAxisAngle ((g * a * g⁻¹) ^ m₁) ((g * b * g⁻¹) ^ m₂) = geodesicAxisAngle a b ∧
      ∃ (hp₁ : TauCeti.UpperHalfPlane.IsHyperbolic ((g * a * g⁻¹) ^ m₁))
        (hp₂ : TauCeti.UpperHalfPlane.IsHyperbolic ((g * b * g⁻¹) ^ m₂)),
        g • z₀ ∈ Set.range (geodesicLine (hyperbolicAxis hp₁)) ∩
          Set.range (geodesicLine (hyperbolicAxis hp₂)) := by
  obtain ⟨w, hwU⟩ := hU_ne
  obtain ⟨h₀, hh₀⟩ := MulAction.exists_smul_eq PSL(2, ℝ) z₀ w
  let V : Set PSL(2, ℝ) := {g : PSL(2, ℝ) | g • z₀ ∈ U}
  have hV_open : IsOpen V := hU_open.preimage (continuous_id.smul continuous_const)
  have hV_ne : V.Nonempty := ⟨h₀, by simpa [V, hh₀] using hwU⟩
  obtain ⟨g, hgU, hg_comm⟩ :=
    (borel_dense_commensurator_of_isArithmetic Γ hcof hne harith).inter_open_nonempty
      V hV_open hV_ne
  obtain ⟨m₁, hm₁, hp₁_mem⟩ := exists_pow_mem_of_commensurator hg_comm ha
  obtain ⟨m₂, hm₂, hp₂_mem⟩ := exists_pow_mem_of_commensurator hg_comm hb
  let x₁ : PSL(2, ℝ) := g * a * g⁻¹
  let x₂ : PSL(2, ℝ) := g * b * g⁻¹
  have hx₁ : TauCeti.UpperHalfPlane.IsHyperbolic x₁ := isHyperbolic_conj g hha
  have hx₂ : TauCeti.UpperHalfPlane.IsHyperbolic x₂ := isHyperbolic_conj g hhb
  have hp₁ : TauCeti.UpperHalfPlane.IsHyperbolic (x₁ ^ m₁) := by
    rw [isHyperbolic_iff_pslIsHyperbolic, ← zpow_natCast,
      isHyperbolic_zpow_iff (Int.natCast_ne_zero.mpr hm₁.ne')]
    exact (isHyperbolic_iff_pslIsHyperbolic _).mp hx₁
  have hp₂ : TauCeti.UpperHalfPlane.IsHyperbolic (x₂ ^ m₂) := by
    rw [isHyperbolic_iff_pslIsHyperbolic, ← zpow_natCast,
      isHyperbolic_zpow_iff (Int.natCast_ne_zero.mpr hm₂.ne')]
    exact (isHyperbolic_iff_pslIsHyperbolic _).mp hx₂
  have hax₁ : Set.range (geodesicLine (hyperbolicAxis hp₁)) =
      g • Set.range (geodesicLine (hyperbolicAxis hha)) :=
    (hyperbolicAxis_range_pow hx₁ hp₁).trans (range_geodesicLine_hyperbolicAxis_conj g hha)
  have hax₂ : Set.range (geodesicLine (hyperbolicAxis hp₂)) =
      g • Set.range (geodesicLine (hyperbolicAxis hhb)) :=
    (hyperbolicAxis_range_pow hx₂ hp₂).trans (range_geodesicLine_hyperbolicAxis_conj g hhb)
  have hne_p : Set.range (geodesicLine (hyperbolicAxis hp₁)) ≠
      Set.range (geodesicLine (hyperbolicAxis hp₂)) := by
    rw [hax₁, hax₂]
    intro heq
    have hne_ab := ((axesIntersect_iff hha hhb).mp hab).1
    exact hne_ab (by simpa [smul_smul] using congrArg (g⁻¹ • ·) heq)
  have hz_p₁ : g • z₀ ∈ Set.range (geodesicLine (hyperbolicAxis hp₁)) := by
    rw [hax₁]; exact Set.smul_mem_smul_set hz₀₁
  have hz_p₂ : g • z₀ ∈ Set.range (geodesicLine (hyperbolicAxis hp₂)) := by
    rw [hax₂]; exact Set.smul_mem_smul_set hz₀₂
  have hinter_p : AxesIntersect (x₁ ^ m₁) (x₂ ^ m₂) :=
    (axesIntersect_iff hp₁ hp₂).mpr ⟨hne_p, g • z₀, hz_p₁, hz_p₂⟩
  have hne_x : Set.range (geodesicLine (hyperbolicAxis hx₁)) ≠
      Set.range (geodesicLine (hyperbolicAxis hx₂)) := by
    rwa [← hyperbolicAxis_range_pow hx₁ hp₁, ← hyperbolicAxis_range_pow hx₂ hp₂]
  have hz_x₁ : g • z₀ ∈ Set.range (geodesicLine (hyperbolicAxis hx₁)) := by
    rw [range_geodesicLine_hyperbolicAxis_conj g hha]; exact Set.smul_mem_smul_set hz₀₁
  have hz_x₂ : g • z₀ ∈ Set.range (geodesicLine (hyperbolicAxis hx₂)) := by
    rw [range_geodesicLine_hyperbolicAxis_conj g hhb]; exact Set.smul_mem_smul_set hz₀₂
  have hang : geodesicAxisAngle (x₁ ^ m₁) (x₂ ^ m₂) = geodesicAxisAngle a b := by
    rw [geodesicAxisAngle_eq_orientedAngle hp₁ hp₂ hne_p hz_p₁ hz_p₂,
      orientedAngle_self_pow_mul_left hx₁ hz_x₁ hm₁,
      UpperHalfPlane.orientedAngle_rev,
      orientedAngle_self_pow_mul_left hx₂ hz_x₂ hm₂,
      ← UpperHalfPlane.orientedAngle_rev,
      ← geodesicAxisAngle_eq_orientedAngle hx₁ hx₂ hne_x hz_x₁ hz_x₂,
      geodesicAxisAngle_conj]
  exact ⟨g, m₁, m₂, hg_comm, hm₁, hm₂, hp₁_mem, hp₂_mem, hgU, hinter_p, hang,
    hp₁, hp₂, hz_p₁, hz_p₂⟩

private lemma infinite_ball_upperHalfPlane (x₀ : ℍ) :
    (Metric.ball x₀ 1).Infinite := by
  obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq PSL(2, ℝ) UpperHalfPlane.I x₀
  have hsub : geodesicLine σ '' Set.Ioo (-1 : ℝ) 1 ⊆ Metric.ball x₀ 1 := by
    rintro _ ⟨t, ht, rfl⟩
    rw [Metric.mem_ball, ← hσ, ← geodesicLine_zero σ, dist_geodesicLine, sub_zero]
    exact abs_lt.mpr ht
  exact ((Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).image
    fun s _ t _ h ↦ geodesicLine_injective σ h).mono hsub

/-- **Infinite angle multiplicity in `ℍ / Γ`**: for any discrete, cofinite, non-elementary
arithmetic Fuchsian group `Γ ≤ PSL(2, ℝ)` and any two hyperbolic elements `a, b ∈ Γ` with
distinct intersecting axes, infinitely many distinct `Γ`-orbits in `ℍ / Γ` are realized as
intersection points of axes of hyperbolic elements `p₁, p₂ ∈ Γ` meeting at the same oriented angle
`geodesicAxisAngle a b`. -/
@[megatheorem_corollary]
theorem infinite_angle_multiplicity_of_isArithmetic
    (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] (hcof : Γ.IsCofinite)
    (hne : IsNonElementary Γ) (harith : IsArithmetic Γ)
    {a b : PSL(2, ℝ)} (ha : a ∈ Γ) (hb : b ∈ Γ) (hab : AxesIntersect a b) :
    Set.Infinite {q : MulAction.orbitRel.Quotient Γ ℍ |
      ∃ p₁ ∈ Γ, ∃ p₂ ∈ Γ,
        ∃ (hp₁ : TauCeti.UpperHalfPlane.IsHyperbolic p₁)
          (hp₂ : TauCeti.UpperHalfPlane.IsHyperbolic p₂)
          (z : ℍ),
          AxesIntersect p₁ p₂ ∧
          geodesicAxisAngle p₁ p₂ = geodesicAxisAngle a b ∧
          z ∈ Set.range (geodesicLine (hyperbolicAxis hp₁)) ∩
            Set.range (geodesicLine (hyperbolicAxis hp₂)) ∧
          Quotient.mk (MulAction.orbitRel Γ ℍ) z = q} := by
  let S : Set (MulAction.orbitRel.Quotient Γ ℍ) :=
    {q : MulAction.orbitRel.Quotient Γ ℍ |
      ∃ p₁ ∈ Γ, ∃ p₂ ∈ Γ,
        ∃ (hp₁ : TauCeti.UpperHalfPlane.IsHyperbolic p₁)
          (hp₂ : TauCeti.UpperHalfPlane.IsHyperbolic p₂)
          (z : ℍ),
          AxesIntersect p₁ p₂ ∧
          geodesicAxisAngle p₁ p₂ = geodesicAxisAngle a b ∧
          z ∈ Set.range (geodesicLine (hyperbolicAxis hp₁)) ∩
            Set.range (geodesicLine (hyperbolicAxis hp₂)) ∧
          Quotient.mk (MulAction.orbitRel Γ ℍ) z = q}
  change S.Infinite
  by_contra hnot
  rw [Set.not_infinite] at hnot
  let F : Finset (MulAction.orbitRel.Quotient Γ ℍ) := hnot.toFinset
  let K : Set ℍ := Metric.closedBall UpperHalfPlane.I 1
  have hK : IsCompact K := isCompact_closedBall UpperHalfPlane.I 1
  have horb_fin : ∀ w : ℍ, (MulAction.orbit Γ w ∩ K).Finite := fun w ↦ by
    let T : Set Γ := {γ : Γ | ((γ • ·) '' {w} ∩ K).Nonempty}
    have hT : T.Finite :=
      ProperlyDiscontinuousSMul.finite_disjoint_inter_image isCompact_singleton hK
    refine (hT.image fun γ : Γ ↦ (γ : PSL(2, ℝ)) • w).subset ?_
    rintro z ⟨⟨γ, rfl⟩, hzK⟩
    exact ⟨γ, ⟨γ • w, ⟨w, rfl, rfl⟩, hzK⟩, rfl⟩
  let Z : Set ℍ := ⋃ q ∈ F, MulAction.orbit Γ q.out ∩ K
  have hZ_fin : Z.Finite := F.finite_toSet.biUnion fun q _ ↦ horb_fin q.out
  let U : Set ℍ := Metric.ball UpperHalfPlane.I 1 \ Z
  have hU_open : IsOpen U := Metric.isOpen_ball.sdiff hZ_fin.isClosed
  have hU_ne : U.Nonempty := by
    obtain ⟨w, hwB, hwZ⟩ :=
      ((infinite_ball_upperHalfPlane UpperHalfPlane.I).sdiff hZ_fin).nonempty
    exact ⟨w, hwB, hwZ⟩
  obtain ⟨hha, hhb, _, z₀, hz₀₁, hz₀₂⟩ := (axesIntersect_def a b).mp hab
  obtain ⟨g, m₁, m₂, _, _, _, hp₁_mem, hp₂_mem, hgU, hinter_p, hang_p, hp₁, hp₂, hzp₁, hzp₂⟩ :=
    exists_commensurable_axis_inter_in_open Γ hcof hne harith ha hb hha hhb hab hz₀₁ hz₀₂
      hU_open hU_ne
  let q : MulAction.orbitRel.Quotient Γ ℍ := Quotient.mk (MulAction.orbitRel Γ ℍ) (g • z₀)
  have hqS : q ∈ S :=
    ⟨(g * a * g⁻¹) ^ m₁, hp₁_mem, (g * b * g⁻¹) ^ m₂, hp₂_mem, hp₁, hp₂, g • z₀, hinter_p,
      hang_p, ⟨hzp₁, hzp₂⟩, rfl⟩
  have hqF : q ∈ F := hnot.mem_toFinset.mpr hqS
  have horb : g • z₀ ∈ MulAction.orbit Γ q.out := by
    have hrel : (MulAction.orbitRel Γ ℍ) (g • z₀) q.out :=
      Quotient.exact (Quotient.out_eq' q).symm
    obtain ⟨γ, hγ⟩ := hrel
    exact ⟨γ, hγ⟩
  have hwK : g • z₀ ∈ K := Metric.ball_subset_closedBall hgU.1
  exact hgU.2 (Set.mem_biUnion hqF ⟨horb, hwK⟩)

end PaperLib.Fuchsian
