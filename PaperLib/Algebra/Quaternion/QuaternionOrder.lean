module

public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.GroupTheory.Commensurable
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Basic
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

import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace

/-!
# Split Quaternion Orders in `M₂(ℝ)` and Commensurators

This module develops the algebraic and topological theory of split real quaternion orders
`(k, B, 𝒪)` in `M₂(ℝ)` and their norm-`1` unit groups in `PSL(2, ℝ)` solely under standard Lean
axioms:

* A **split quaternion order** (`PaperLib.Fuchsian.QuaternionOrder`) consists of a finite-degree
  subfield `k ⊆ ℝ`, a `4`-dimensional `k`-subalgebra `B ⊆ M₂(ℝ)` whose `ℝ`-span equals `M₂(ℝ)`,
  and a `ℤ`-order `𝒪 ⊆ B` (a subring finitely generated over `ℤ` that spans `B` over `ℚ`).
* Every element of `B` has trace and determinant in `k` and adjugate and inverse in `B`;
  moreover `B` is dense in `M₂(ℝ)`.
* Three `ℝ`-linearly independent traceless elements of `B` span `B⁰` over `k`, and any
  `G ∈ SL(2, ℝ)` whose conjugation preserves `B` on those three elements admits a nonzero
  intertwiner `b ∈ B` satisfying `b * eᵢ = Ad(G)(eᵢ) * b`.
* The projective positive-determinant group `Q.projectiveGroup ≤ PSL(2, ℝ)` commensurates the
  norm-`1` unit group `Q.unitSubgroup` via principal congruence subgroups of finite index, and is
  dense in `PSL(2, ℝ)` — hence `commensurator Q.unitSubgroup` is dense in `PSL(2, ℝ)`.
* Equality of projective groups forces equality of the underlying fields `k₁ = k₂` and algebras
  `B₁ = B₂`, and any two orders in the same algebra have commensurable unit groups.
* The modular split quaternion order `(ℚ, M₂(ℚ), M₂(ℤ))` has unit group `psl2zToPSL2R.range`.

## Main definitions

* `PaperLib.Fuchsian.QuaternionOrder`
* `PaperLib.Fuchsian.QuaternionOrder.unitSubgroup`
* `PaperLib.Fuchsian.QuaternionOrder.projectiveGroup`
* `PaperLib.Fuchsian.modularQuaternionOrder`

## Main results

* `PaperLib.Fuchsian.QuaternionOrder.trace_mem_field`,
  `PaperLib.Fuchsian.QuaternionOrder.det_mem_field`,
  `PaperLib.Fuchsian.QuaternionOrder.adjugate_mem_alg`,
  `PaperLib.Fuchsian.QuaternionOrder.inv_mem_alg`,
  `PaperLib.Fuchsian.QuaternionOrder.dense_alg`
* `PaperLib.Fuchsian.QuaternionOrder.span_algTraceless_of_linearIndependent`,
  `PaperLib.Fuchsian.QuaternionOrder.exists_nonzero_intertwiner_in_alg`
* `PaperLib.Fuchsian.QuaternionOrder.projectiveGroup_le_commensurator`,
  `PaperLib.Fuchsian.QuaternionOrder.dense_projectiveGroup`,
  `PaperLib.Fuchsian.QuaternionOrder.dense_commensurator`
* `PaperLib.Fuchsian.QuaternionOrder.field_eq_of_projectiveGroup_eq`,
  `PaperLib.Fuchsian.QuaternionOrder.alg_eq_of_projectiveGroup_eq`,
  `PaperLib.Fuchsian.QuaternionOrder.commensurable_unitSubgroup_of_alg_eq`
* `PaperLib.Fuchsian.modularQuaternionOrder_unitSubgroup`

## References

* K. Takeuchi (1975), *A characterization of arithmetic Fuchsian groups*, J. Math. Soc. Japan
  27 (1975), no. 4, 600--612. DOI: `10.2969/jmsj/02740600`.
* A. Borel (1981), *Commensurability classes and volumes of hyperbolic 3-manifolds*,
  Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) 8 (1981), no. 1, 1--33.
* D. D. Long and A. W. Reid (1998), *On Fuchsian groups with the same set of axes*,
  Bull. London Math. Soc. 30 (1998), no. 5, 533--538. DOI: `10.1112/s002460939800455x`.
* C. Maclachlan and A. W. Reid (2003), *The Arithmetic of Hyperbolic 3-Manifolds*,
  Graduate Texts in Mathematics 219, Springer-Verlag, New York, 2003, §8.2--§8.4.
  DOI: `10.1007/978-1-4757-6720-9`.
-/

public section

noncomputable section

open Matrix Set Subgroup Topology
open scoped MatrixGroups Pointwise Real

namespace PaperLib.Fuchsian

/-! ### 1. Split Quaternion Orders in `M₂(ℝ)` -/

/-- A **split quaternion order** in `M₂(ℝ)` consists of a number field `k ⊆ ℝ`, a `4`-dimensional
`k`-subalgebra `B ⊆ M₂(ℝ)` spanning `M₂(ℝ)` over `ℝ`, and a `ℤ`-order `𝒪 ⊆ B` (a subring finitely
generated over `ℤ` that spans `B` over `ℚ`). -/
structure QuaternionOrder where
  /-- The underlying number field `k ⊆ ℝ`. -/
  field : IntermediateField ℚ ℝ
  /-- `k` is a finite extension of `ℚ`. -/
  finiteDimensional_field : FiniteDimensional ℚ field
  /-- The quaternion `k`-subalgebra `B ⊆ M₂(ℝ)`. -/
  alg : Subalgebra field (Matrix (Fin 2) (Fin 2) ℝ)
  /-- `B` has dimension `4` over `k`. -/
  finrank_alg : Module.finrank field (Subalgebra.toSubmodule alg) = 4
  /-- `B` spans `M₂(ℝ)` over `ℝ` (split real place). -/
  span_alg : Submodule.span ℝ (alg : Set (Matrix (Fin 2) (Fin 2) ℝ)) = ⊤
  /-- The `ℤ`-order `𝒪 ⊆ B`. -/
  order : Subring (Matrix (Fin 2) (Fin 2) ℝ)
  /-- Every element of `𝒪` lies in `B`. -/
  order_subset : (order : Set (Matrix (Fin 2) (Fin 2) ℝ)) ⊆ alg
  /-- `𝒪` is finitely generated as a `ℤ`-module. -/
  finite_order : Module.Finite ℤ order
  /-- `𝒪` spans `B` over `ℚ`. -/
  span_order : ∀ x ∈ alg, ∃ n : ℕ, 0 < n ∧ (n : ℝ) • x ∈ order

attribute [instance] QuaternionOrder.finiteDimensional_field QuaternionOrder.finite_order

namespace QuaternionOrder

/-- Extensionality for `QuaternionOrder`: equality of field, algebra carrier, and order. -/
@[ext]
theorem ext {Q₁ Q₂ : QuaternionOrder} (hf : Q₁.field = Q₂.field)
    (ha : (Q₁.alg : Set (Matrix (Fin 2) (Fin 2) ℝ)) = (Q₂.alg : Set (Matrix (Fin 2) (Fin 2) ℝ)))
    (ho : Q₁.order = Q₂.order) : Q₁ = Q₂ := by
  cases Q₁ with
  | mk f₁ hfd₁ a₁ hfr₁ hsp₁ o₁ hos₁ hfo₁ hso₁ =>
    cases Q₂ with
    | mk f₂ hfd₂ a₂ hfr₂ hsp₂ o₂ hos₂ hfo₂ hso₂ =>
      simp only at hf ha ho
      subst hf; subst ho
      have ha' : a₁ = a₂ := SetLike.coe_injective ha
      subst ha'
      rfl

/-! ### 2. Basis Transfer, Trace, Determinant, Adjugate, and Density of `Q.alg` -/

private lemma ratCast_mem_field (Q : QuaternionOrder) (q : ℚ) : (q : ℝ) ∈ Q.field := by
  simp

private lemma natCast_mem_field (Q : QuaternionOrder) (n : ℕ) : (n : ℝ) ∈ Q.field := by
  simp

private def mat2EquivFun : Matrix (Fin 2) (Fin 2) ℝ ≃ₗ[ℝ] (Fin 2 × Fin 2 → ℝ) where
  toFun M p := M p.1 p.2
  invFun f := Matrix.of fun i j ↦ f (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv M := by ext i j; rfl
  right_inv f := by ext ⟨i, j⟩; rfl

private lemma finrank_mat2 : Module.finrank ℝ (Matrix (Fin 2) (Fin 2) ℝ) = 4 := by
  rw [mat2EquivFun.finrank_eq, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin]

private lemma finiteDimensional_alg (Q : QuaternionOrder) :
    FiniteDimensional Q.field (Subalgebra.toSubmodule Q.alg) :=
  Module.finite_of_finrank_pos (Q.finrank_alg.symm ▸ by decide)

/-- Construct a `4`-element `Q.field`-basis of `Subalgebra.toSubmodule Q.alg`. -/
private def algBasis (Q : QuaternionOrder) :
    Module.Basis (Fin 4) Q.field (Subalgebra.toSubmodule Q.alg) := by
  have : FiniteDimensional Q.field (Subalgebra.toSubmodule Q.alg) := Q.finiteDimensional_alg
  exact (Module.finBasis Q.field (Subalgebra.toSubmodule Q.alg)).reindex (finCongr Q.finrank_alg)

/-- Any `Q.field`-basis of `Subalgebra.toSubmodule Q.alg` is an `ℝ`-basis of `M₂(ℝ)`. -/
private def realBasisOfAlgBasis (Q : QuaternionOrder)
    (b : Module.Basis (Fin 4) Q.field (Subalgebra.toSubmodule Q.alg)) :
    Module.Basis (Fin 4) ℝ (Matrix (Fin 2) (Fin 2) ℝ) := by
  have hsp : ⊤ ≤ Submodule.span ℝ
      (Set.range (fun i : Fin 4 ↦ (b i : Matrix (Fin 2) (Fin 2) ℝ))) := by
    rw [← Q.span_alg, Submodule.span_le]
    intro x hx
    have hrepr : ∑ i : Fin 4, (b.repr ⟨x, hx⟩ i : ℝ) • (b i : Matrix (Fin 2) (Fin 2) ℝ) = x := by
      have h := congrArg (Subalgebra.toSubmodule Q.alg).subtype (b.sum_repr ⟨x, hx⟩)
      rw [map_sum] at h
      simp only [map_smul, Submodule.coe_subtype] at h
      exact h
    rw [← hrepr]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact basisOfTopLeSpanOfCardEqFinrank (fun i : Fin 4 ↦ (b i : Matrix (Fin 2) (Fin 2) ℝ)) hsp
    (by rw [Fintype.card_fin, finrank_mat2])

@[simp]
private lemma realBasisOfAlgBasis_apply (Q : QuaternionOrder)
    (b : Module.Basis (Fin 4) Q.field (Subalgebra.toSubmodule Q.alg)) (i : Fin 4) :
    Q.realBasisOfAlgBasis b i = (b i : Matrix (Fin 2) (Fin 2) ℝ) := by
  simp [realBasisOfAlgBasis]

private lemma realBasisOfAlgBasis_repr_mem (Q : QuaternionOrder)
    (b : Module.Basis (Fin 4) Q.field (Subalgebra.toSubmodule Q.alg))
    (y : Subalgebra.toSubmodule Q.alg) (i : Fin 4) :
    (Q.realBasisOfAlgBasis b).repr (y : Matrix (Fin 2) (Fin 2) ℝ) i = (b.repr y i : ℝ) := by
  have hsum : (y : Matrix (Fin 2) (Fin 2) ℝ) =
      ∑ j : Fin 4, (b.repr y j : ℝ) • Q.realBasisOfAlgBasis b j := by
    have h := congrArg (Subalgebra.toSubmodule Q.alg).subtype (b.sum_repr y)
    rw [map_sum] at h
    simp only [map_smul, Submodule.coe_subtype, ← realBasisOfAlgBasis_apply] at h
    exact h.symm
  change (Q.realBasisOfAlgBasis b).coord i (y : Matrix (Fin 2) (Fin 2) ℝ) = (b.repr y i : ℝ)
  rw [hsum, map_sum]
  simp only [map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

/-- The trace of left multiplication by `x` on `M₂(ℝ)` equals `2 * Matrix.trace x`. -/
private lemma trace_mulLeft_mat2 (x : Matrix (Fin 2) (Fin 2) ℝ) :
    LinearMap.trace ℝ (Matrix (Fin 2) (Fin 2) ℝ) (LinearMap.mulLeft ℝ x) = 2 * Matrix.trace x := by
  let b : Module.Basis (Fin 2 × Fin 2) ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
    (Pi.basisFun ℝ (Fin 2 × Fin 2)).map mat2EquivFun.symm
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  have hdiag : ∀ p : Fin 2 × Fin 2,
      LinearMap.toMatrix b b (LinearMap.mulLeft ℝ x) p p = x p.1 p.1 := fun ⟨i, j⟩ ↦ by
    rw [LinearMap.toMatrix_apply]
    have hrepr : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, b.repr M (i, j) = M i j := fun M ↦ by
      simp [b]; rfl
    rw [hrepr, LinearMap.mulLeft_apply, Matrix.mul_apply]
    have hbp : ∀ k l : Fin 2, (b (i, j)) k l = if k = i ∧ l = j then 1 else 0 := fun k l ↦ by
      simp [b, mat2EquivFun, Pi.basisFun_apply, Pi.single_apply, Prod.mk.injEq]
    simp only [hbp]
    fin_cases i <;> fin_cases j <;> simp
  simp only [Matrix.diag_apply, hdiag, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, Matrix.trace, Finset.mul_sum]

/-- For every `x ∈ Q.alg`, its matrix trace lies in `Q.field`. -/
theorem trace_mem_field (Q : QuaternionOrder) {x : Matrix (Fin 2) (Fin 2) ℝ} (hx : x ∈ Q.alg) :
    Matrix.trace x ∈ Q.field := by
  let b := Q.algBasis
  let bR := Q.realBasisOfAlgBasis b
  let L_k : Subalgebra.toSubmodule Q.alg →ₗ[Q.field] Subalgebra.toSubmodule Q.alg :=
    { toFun := fun y ↦ ⟨x * y.val, Q.alg.mul_mem hx y.property⟩
      map_add' := fun y z ↦ Subtype.ext (mul_add x y.val z.val)
      map_smul' := fun c y ↦ Subtype.ext (mul_smul_comm (c : ℝ) x y.val) }
  let L_R : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ := LinearMap.mulLeft ℝ x
  have hmat : ∀ i j : Fin 4,
      LinearMap.toMatrix bR bR L_R i j = ((LinearMap.toMatrix b b L_k i j : Q.field) : ℝ) := by
    intro i j
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, realBasisOfAlgBasis_apply]
    exact Q.realBasisOfAlgBasis_repr_mem b (L_k (b j)) i
  have htr : LinearMap.trace ℝ (Matrix (Fin 2) (Fin 2) ℝ) L_R =
      ((LinearMap.trace Q.field (Subalgebra.toSubmodule Q.alg) L_k : Q.field) : ℝ) := by
    rw [LinearMap.trace_eq_matrix_trace ℝ bR, LinearMap.trace_eq_matrix_trace Q.field b,
      Matrix.trace, Matrix.trace]
    simp only [Matrix.diag_apply, hmat, IntermediateField.coe_sum]
  rw [trace_mulLeft_mat2] at htr
  have hmem : (2 : ℝ) * Matrix.trace x ∈ Q.field :=
    htr ▸ (LinearMap.trace Q.field (Subalgebra.toSubmodule Q.alg) L_k).property
  have h2 : (2 : ℝ) ∈ Q.field := by simp
  have hdiv : ((2 : ℝ) * Matrix.trace x) / (2 : ℝ) ∈ Q.field := Q.field.div_mem hmem h2
  simpa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hdiv

/-- For every `x ∈ Q.alg`, its matrix determinant lies in `Q.field`. -/
theorem det_mem_field (Q : QuaternionOrder) {x : Matrix (Fin 2) (Fin 2) ℝ} (hx : x ∈ Q.alg) :
    Matrix.det x ∈ Q.field := by
  have hch : Matrix.det x • (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.trace x • x - x * x := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring
  have htr_mem : Matrix.trace x ∈ Q.field := Q.trace_mem_field hx
  have hdet_mat : Matrix.det x • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Q.alg := by
    rw [hch]
    have hsm : (⟨Matrix.trace x, htr_mem⟩ : Q.field) • x ∈ Q.alg := Q.alg.smul_mem hx _
    exact Q.alg.sub_mem hsm (Q.alg.mul_mem hx hx)
  have htr_det : Matrix.trace (Matrix.det x • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∈ Q.field :=
    Q.trace_mem_field hdet_mat
  rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, Nat.cast_ofNat] at htr_det
  have h2 : (2 : ℝ) ∈ Q.field := by simp
  have hdiv : (Matrix.det x * 2) / 2 ∈ Q.field := Q.field.div_mem htr_det h2
  simpa [mul_div_cancel_right₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hdiv

/-- For every `x ∈ Q.alg`, its adjugate lies in `Q.alg`. -/
theorem adjugate_mem_alg (Q : QuaternionOrder) {x : Matrix (Fin 2) (Fin 2) ℝ} (hx : x ∈ Q.alg) :
    Matrix.adjugate x ∈ Q.alg := by
  have hadj : Matrix.adjugate x = Matrix.trace x • (1 : Matrix (Fin 2) (Fin 2) ℝ) - x := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two]
  rw [hadj]
  have htr : Matrix.trace x ∈ Q.field := Q.trace_mem_field hx
  exact Q.alg.sub_mem (Q.alg.smul_mem Q.alg.one_mem ⟨Matrix.trace x, htr⟩) hx

/-- For every `x ∈ Q.alg`, its matrix inverse lies in `Q.alg`. -/
theorem inv_mem_alg (Q : QuaternionOrder) {x : Matrix (Fin 2) (Fin 2) ℝ} (hx : x ∈ Q.alg) :
    x⁻¹ ∈ Q.alg := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have hdet_inv : (Matrix.det x)⁻¹ ∈ Q.field := Q.field.inv_mem (Q.det_mem_field hx)
  exact Q.alg.smul_mem (Q.adjugate_mem_alg hx) ⟨(Matrix.det x)⁻¹, hdet_inv⟩

/-- `Q.alg` is dense in `M₂(ℝ)`. -/
theorem dense_alg (Q : QuaternionOrder) : Dense (Q.alg : Set (Matrix (Fin 2) (Fin 2) ℝ)) := by
  let b := Q.algBasis
  let bR := Q.realBasisOfAlgBasis b
  let φ : (Fin 4 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun c ↦ ∑ i : Fin 4, c i • bR i
  have hφ_cont : Continuous φ := by
    have h4 : φ = fun c ↦ c 0 • bR 0 + c 1 • bR 1 + c 2 • bR 2 + c 3 • bR 3 := by
      ext c i j; simp [φ, Fin.sum_univ_four, add_assoc]
    rw [h4]
    exact ((((continuous_apply 0).smul continuous_const).add
      ((continuous_apply 1).smul continuous_const)).add
      ((continuous_apply 2).smul continuous_const)).add
      ((continuous_apply 3).smul continuous_const)
  have hφ_surj : Function.Surjective φ := fun M ↦ ⟨fun i ↦ bR.repr M i, bR.sum_repr M⟩
  have hrat_dense : DenseRange (fun q : Fin 4 → ℚ ↦ fun i : Fin 4 ↦ (q i : ℝ)) := by
    rw [DenseRange, show Set.range (fun q : Fin 4 → ℚ ↦ fun i : Fin 4 ↦ (q i : ℝ)) =
        Set.univ.pi (fun _ : Fin 4 ↦ Set.range ((↑) : ℚ → ℝ)) by
      ext f
      simp only [Set.mem_range, Set.mem_univ_pi]
      exact ⟨fun ⟨q, hq⟩ i ↦ ⟨q i, congrFun hq i⟩,
        fun h ↦ ⟨fun i ↦ Classical.choose (h i), funext fun i ↦ Classical.choose_spec (h i)⟩⟩]
    exact dense_pi Set.univ fun _ _ ↦ Rat.denseRange_cast
  have hcomp : DenseRange (φ ∘ fun q : Fin 4 → ℚ ↦ fun i : Fin 4 ↦ (q i : ℝ)) :=
    hφ_surj.denseRange.comp hrat_dense hφ_cont
  refine hcomp.mono ?_
  rintro _ ⟨q, rfl⟩
  refine Q.alg.sum_mem fun i _ ↦ ?_
  rw [realBasisOfAlgBasis_apply]
  exact Q.alg.smul_mem (b i).property ⟨(q i : ℝ), Q.ratCast_mem_field (q i)⟩

/-- Three `ℝ`-linearly independent traceless elements of `Q.alg` span the traceless subspace of
`Q.alg` over `Q.field`. -/
theorem span_algTraceless_of_linearIndependent (Q : QuaternionOrder)
    {u : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ}
    (hu_alg : ∀ i, u i ∈ Q.alg) (hu_tr : ∀ i, Matrix.trace (u i) = 0)
    (hu_li : LinearIndependent ℝ u) :
    ∀ x ∈ Q.alg, Matrix.trace x = 0 →
      ∃ c : Fin 3 → Q.field, x = ∑ i : Fin 3, (c i : ℝ) • u i := by
  let v4 : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ := Fin.cons (1 : Matrix (Fin 2) (Fin 2) ℝ) u
  have hu_li4 : LinearIndependent ℝ v4 := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have htr := congrArg Matrix.trace hc
    rw [Matrix.trace_sum, Fin.sum_univ_succ, Matrix.trace_zero] at htr
    simp only [v4, Fin.cons_zero, Fin.cons_succ, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul, Nat.cast_ofNat, hu_tr, mul_zero, Finset.sum_const_zero,
      add_zero] at htr
    have hc0 : c 0 = 0 := by linarith
    rw [Fin.sum_univ_succ, hc0, zero_smul, zero_add] at hc
    have hrest := Fintype.linearIndependent_iff.mp hu_li (fun i ↦ c i.succ)
      (by simpa [v4, Fin.cons_succ] using hc)
    intro i
    exact Fin.cases hc0 hrest i
  have hu_li4_k : LinearIndependent Q.field
      (Fin.cons (⟨1, Q.alg.one_mem⟩ : Subalgebra.toSubmodule Q.alg)
        (fun i : Fin 3 ↦ (⟨u i, hu_alg i⟩ : Subalgebra.toSubmodule Q.alg))) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hval := congrArg (Subalgebra.toSubmodule Q.alg).subtype hc
    rw [map_sum, map_zero] at hval
    simp only [map_smul, Submodule.coe_subtype] at hval
    have hval' : ∑ i : Fin 4, (c i : ℝ) • v4 i = 0 := by
      rw [← hval]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Fin.cases ?_ (fun _ ↦ rfl) i
      rfl
    have h0 := Fintype.linearIndependent_iff.mp hu_li4 (fun i ↦ (c i : ℝ)) hval'
    intro i; exact Subtype.ext (h0 i)
  have : FiniteDimensional Q.field (Subalgebra.toSubmodule Q.alg) := Q.finiteDimensional_alg
  let b4 : Module.Basis (Fin 4) Q.field (Subalgebra.toSubmodule Q.alg) :=
    basisOfLinearIndependentOfCardEqFinrank hu_li4_k (by rw [Fintype.card_fin, Q.finrank_alg])
  intro x hx htx
  have hrepr := congrArg (Subalgebra.toSubmodule Q.alg).subtype (b4.sum_repr ⟨x, hx⟩)
  rw [map_sum] at hrepr
  simp only [map_smul, Submodule.coe_subtype] at hrepr
  rw [Fin.sum_univ_succ] at hrepr
  have hb0 : (b4 0 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by simp [b4]
  have hbs : ∀ i : Fin 3, (b4 i.succ : Matrix (Fin 2) (Fin 2) ℝ) = u i := fun i ↦ by simp [b4]
  simp only [hb0, hbs] at hrepr
  change (b4.repr ⟨x, hx⟩ 0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      ∑ i : Fin 3, (b4.repr ⟨x, hx⟩ i.succ : ℝ) • u i = x at hrepr
  have htr0 := congrArg Matrix.trace hrepr
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    Nat.cast_ofNat, Matrix.trace_sum, htx] at htr0
  simp only [Matrix.trace_smul, smul_eq_mul, hu_tr, mul_zero, Finset.sum_const_zero, add_zero]
    at htr0
  have hc0 : (b4.repr ⟨x, hx⟩ 0 : ℝ) = 0 := by linarith
  rw [hc0, zero_smul, zero_add] at hrepr
  exact ⟨fun i ↦ b4.repr ⟨x, hx⟩ i.succ, hrepr.symm⟩

/-- If `G ∈ SL(2, ℝ)` conjugates three elements `e i ∈ Q.alg` into `Q.alg`, then the
`Q.field`-linear intertwining system `b * e i = (G * e i * G⁻¹) * b` has a nonzero solution
`b ∈ Q.alg`. -/
theorem exists_nonzero_intertwiner_in_alg (Q : QuaternionOrder) (G : SL(2, ℝ))
    {e : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ} (he_alg : ∀ i, e i ∈ Q.alg)
    (hAd_alg : ∀ i, (G : Matrix (Fin 2) (Fin 2) ℝ) * e i *
      ((G⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) ∈ Q.alg) :
    ∃ b ∈ Q.alg, b ≠ 0 ∧ ∀ i : Fin 3,
      b * e i = ((G : Matrix (Fin 2) (Fin 2) ℝ) * e i *
        ((G⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) * b := by
  let AdE : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦
    (G : Matrix (Fin 2) (Fin 2) ℝ) * e i * ((G⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)
  let b := Q.algBasis
  let bR := Q.realBasisOfAlgBasis b
  let diff : Fin 3 → Fin 4 → Subalgebra.toSubmodule Q.alg := fun i j ↦
    ⟨(b j : Matrix (Fin 2) (Fin 2) ℝ) * e i - AdE i * (b j : Matrix (Fin 2) (Fin 2) ℝ),
      Q.alg.sub_mem (Q.alg.mul_mem (b j).property (he_alg i))
        (Q.alg.mul_mem (hAd_alg i) (b j).property)⟩
  let A_mat : Matrix (Fin 3 × Fin 4) (Fin 4) Q.field :=
    Matrix.of fun p j ↦ b.repr (diff p.1 j) p.2
  let Φ : (Fin 4 → Q.field) →ₗ[Q.field] (Fin 3 × Fin 4 → Q.field) := A_mat.mulVecLin
  have hΦ_not_inj : ¬ Function.Injective Φ := by
    intro hinj
    have hker : LinearMap.ker Φ = ⊥ := LinearMap.ker_eq_bot.mpr hinj
    obtain ⟨Ψ, hΨ⟩ := Φ.exists_leftInverse_of_injective hker
    let C_mat : Matrix (Fin 4) (Fin 3 × Fin 4) Q.field := LinearMap.toMatrix' Ψ
    have hCA : C_mat * A_mat = 1 := by
      ext l j
      have h1 : (C_mat * A_mat).mulVec (Pi.single j 1) l =
          (1 : Matrix (Fin 4) (Fin 4) Q.field).mulVec (Pi.single j 1) l := by
        rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
        change (LinearMap.toMatrix' Ψ).mulVecLin (Φ (Pi.single j 1)) l =
          (Pi.single j (1 : Q.field) : Fin 4 → Q.field) l
        rw [LinearMap.mulVecLin_toMatrix']
        exact congrFun (LinearMap.congr_fun hΨ (Pi.single j 1)) l
      simpa [Matrix.mulVec_single, mul_one] using h1
    have hCA_R : C_mat.map (algebraMap Q.field ℝ) * A_mat.map (algebraMap Q.field ℝ) = 1 := by
      rw [← Matrix.map_mul, hCA, Matrix.map_one (algebraMap Q.field ℝ) (map_zero _) (map_one _)]
    let vG : Fin 4 → ℝ := bR.repr (G : Matrix (Fin 2) (Fin 2) ℝ)
    have hAG : (A_mat.map (algebraMap Q.field ℝ)).mulVec vG = 0 := by
      ext ⟨i, k⟩
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
      have hG_sum : (G : Matrix (Fin 2) (Fin 2) ℝ) =
          ∑ j : Fin 4, vG j • (b j : Matrix (Fin 2) (Fin 2) ℝ) := by
        simpa only [vG, ← realBasisOfAlgBasis_apply] using
          (bR.sum_repr (G : Matrix (Fin 2) (Fin 2) ℝ)).symm
      have hG_ker : (G : Matrix (Fin 2) (Fin 2) ℝ) * e i -
          AdE i * (G : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
        dsimp only [AdE]
        rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one, mul_one, sub_self]
      have hrepr0 := congrArg (bR.coord k) hG_ker
      rw [map_zero] at hrepr0
      conv_lhs at hrepr0 => rw [hG_sum]
      simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
        ← Finset.sum_sub_distrib, ← smul_sub, map_sum, map_smul, Module.Basis.coord_apply,
        smul_eq_mul] at hrepr0
      rw [← hrepr0]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm, Matrix.map_apply]
      congr 1
      change ((b.repr (diff i j) k : Q.field) : ℝ) = _
      exact (Q.realBasisOfAlgBasis_repr_mem b (diff i j) k).symm
    have hvG0 : vG = 0 := by
      have h := congrArg (C_mat.map (algebraMap Q.field ℝ)).mulVec hAG
      rwa [Matrix.mulVec_mulVec, hCA_R, Matrix.one_mulVec, Matrix.mulVec_zero] at h
    have hG0 : (G : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
      rw [← bR.sum_repr (G : Matrix (Fin 2) (Fin 2) ℝ)]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [show bR.repr (G : Matrix (Fin 2) (Fin 2) ℝ) j = 0 from congrFun hvG0 j, zero_smul]
    have hdet0 := congrArg Matrix.det hG0
    rw [G.det_coe, Matrix.det_zero] at hdet0
    norm_num at hdet0
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := fun h ↦ hΦ_not_inj (LinearMap.ker_eq_bot.mp h)
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let B_mat : Matrix (Fin 2) (Fin 2) ℝ :=
    ∑ j : Fin 4, (w j : ℝ) • (b j : Matrix (Fin 2) (Fin 2) ℝ)
  have hB_mem : B_mat ∈ Q.alg := by
    refine Q.alg.sum_mem fun j _ ↦ ?_
    have hsmul : (w j : ℝ) • (b j : Matrix (Fin 2) (Fin 2) ℝ) =
        algebraMap Q.field (Matrix (Fin 2) (Fin 2) ℝ) (w j) * (b j : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul]
      rfl
    rw [hsmul]
    exact Q.alg.mul_mem (Q.alg.algebraMap_mem (w j)) (b j).property
  have hB_ne : B_mat ≠ 0 := by
    intro h0
    have hrepr0 : ∀ j : Fin 4, w j = 0 := fun j ↦ by
      have h := congrArg (bR.coord j) h0
      rw [map_zero] at h
      have hcoord : bR.coord j B_mat = (w j : ℝ) := by
        have hbR : ∀ x : Fin 4, (b x : Matrix (Fin 2) (Fin 2) ℝ) = bR x :=
          fun x ↦ (Q.realBasisOfAlgBasis_apply b x).symm
        dsimp only [B_mat]
        rw [map_sum]
        simp [Module.Basis.coord_apply, hbR, Finsupp.single_apply]
      rw [hcoord] at h
      exact Subtype.ext h
    exact hw_ne (funext hrepr0)
  refine ⟨B_mat, hB_mem, hB_ne, fun i ↦ ?_⟩
  apply sub_eq_zero.mp
  apply bR.repr.injective
  ext k
  rw [map_zero, zero_apply]
  change bR.coord k (B_mat * e i - AdE i * B_mat) = 0
  dsimp only [B_mat]
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    ← Finset.sum_sub_distrib, ← smul_sub, map_sum, map_smul, Module.Basis.coord_apply,
    smul_eq_mul]
  have hΦ0 : A_mat.mulVec w = 0 := hw_mem
  have hΦk : ((A_mat.mulVec w) (i, k) : ℝ) = 0 := by
    rw [congrFun hΦ0 (i, k)]
    rfl
  rw [Matrix.mulVec, dotProduct] at hΦk
  rw [← hΦk]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]
  congr 1
  exact Q.realBasisOfAlgBasis_repr_mem b (diff i j) k

/-! ### 3. Norm-1 Unit Subgroup, Projective Group, and Congruence Subgroups -/

/-- The norm-`1` unit subgroup of `Q.order` inside `SL(2, ℝ)`. -/
private def orderSLSubgroup (Q : QuaternionOrder) : Subgroup SL(2, ℝ) where
  carrier := {A : SL(2, ℝ) |
    (A : Matrix (Fin 2) (Fin 2) ℝ) ∈ Q.order ∧
      ((A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) ∈ Q.order}
  one_mem' := ⟨Q.order.one_mem, by simp [Q.order.one_mem]⟩
  mul_mem' {A B} hA hB :=
    ⟨by simpa using Q.order.mul_mem hA.1 hB.1,
     by rw [_root_.mul_inv_rev]; simpa using Q.order.mul_mem hB.2 hA.2⟩
  inv_mem' {A} hA := ⟨hA.2, by simpa using hA.1⟩

/-- The norm-`1` unit subgroup `P(𝒪¹) ≤ PSL(2, ℝ)` of a split quaternion order `Q`. -/
def unitSubgroup (Q : QuaternionOrder) : Subgroup PSL(2, ℝ) :=
  (Q.orderSLSubgroup).map (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)))

theorem mem_unitSubgroup_iff (Q : QuaternionOrder) {g : PSL(2, ℝ)} :
    g ∈ Q.unitSubgroup ↔ ∃ A : SL(2, ℝ), (A : PSL(2, ℝ)) = g ∧
      (A : Matrix (Fin 2) (Fin 2) ℝ) ∈ Q.order ∧
      ((A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) ∈ Q.order := by
  simp only [unitSubgroup, Subgroup.mem_map, QuotientGroup.mk'_apply]
  exact ⟨fun ⟨A, hA, hAg⟩ ↦ ⟨A, hAg, hA.1, hA.2⟩, fun ⟨A, hAg, h1, h2⟩ ↦ ⟨A, ⟨h1, h2⟩, hAg⟩⟩

/-- The projective positive-determinant group `P(B^{×,+}) ≤ PSL(2, ℝ)` of a split quaternion
order `Q`. -/
def projectiveGroup (Q : QuaternionOrder) : Subgroup PSL(2, ℝ) where
  carrier := {g : PSL(2, ℝ) | ∃ A : SL(2, ℝ), (A : PSL(2, ℝ)) = g ∧
    ∃ c : ℝ, c ≠ 0 ∧ c • (A : Matrix (Fin 2) (Fin 2) ℝ) ∈ Q.alg}
  one_mem' := ⟨1, rfl, 1, one_ne_zero, by simp [Q.alg.one_mem]⟩
  mul_mem' {g₁ g₂} h₁ h₂ := by
    obtain ⟨A₁, rfl, c₁, hc₁, hA₁⟩ := h₁
    obtain ⟨A₂, rfl, c₂, hc₂, hA₂⟩ := h₂
    refine ⟨A₁ * A₂, rfl, c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
    have hmul : (c₁ * c₂) • ((A₁ * A₂ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
        (c₁ • (A₁ : Matrix (Fin 2) (Fin 2) ℝ)) * (c₂ • (A₂ : Matrix (Fin 2) (Fin 2) ℝ)) := by
      rw [Matrix.SpecialLinearGroup.coe_mul, smul_mul_smul_comm]
    rw [hmul]
    exact Q.alg.mul_mem hA₁ hA₂
  inv_mem' {g} hg := by
    obtain ⟨A, rfl, c, hc, hA⟩ := hg
    refine ⟨A⁻¹, rfl, c, hc, ?_⟩
    have hinv : c • ((A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.adjugate (c • (A : Matrix (Fin 2) (Fin 2) ℝ)) := by
      rw [Matrix.SpecialLinearGroup.coe_inv]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
    rw [hinv]
    exact Q.adjugate_mem_alg hA

theorem mem_projectiveGroup_iff (Q : QuaternionOrder) {g : PSL(2, ℝ)} :
    g ∈ Q.projectiveGroup ↔ ∃ A : SL(2, ℝ), (A : PSL(2, ℝ)) = g ∧
      ∃ c : ℝ, c ≠ 0 ∧ c • (A : Matrix (Fin 2) (Fin 2) ℝ) ∈ Q.alg :=
  Iff.rfl

theorem unitSubgroup_le_projectiveGroup (Q : QuaternionOrder) :
    Q.unitSubgroup ≤ Q.projectiveGroup := fun _ hg ↦ by
  obtain ⟨A, rfl, hA, _⟩ := Q.mem_unitSubgroup_iff.mp hg
  exact ⟨A, rfl, 1, one_ne_zero, by simpa using Q.order_subset hA⟩

/-- Principal congruence subgroup of `Q.orderSLSubgroup` at level `m : ℕ`. -/
private def congruenceSLSubgroup (Q : QuaternionOrder) (m : ℕ) : Subgroup SL(2, ℝ) where
  carrier := {A : SL(2, ℝ) | A ∈ Q.orderSLSubgroup ∧
    ∃ Y ∈ Q.order, (A : Matrix (Fin 2) (Fin 2) ℝ) - 1 = (m : ℝ) • Y}
  one_mem' := ⟨Q.orderSLSubgroup.one_mem, 0, Q.order.zero_mem, by simp⟩
  mul_mem' {A B} hA hB := by
    refine ⟨Q.orderSLSubgroup.mul_mem hA.1 hB.1, ?_⟩
    obtain ⟨Y, hY, hAY⟩ := hA.2
    obtain ⟨Z, hZ, hBZ⟩ := hB.2
    have hAeq : (A : Matrix (Fin 2) (Fin 2) ℝ) = 1 + (m : ℝ) • Y := eq_add_of_sub_eq' hAY
    have hBeq : (B : Matrix (Fin 2) (Fin 2) ℝ) = 1 + (m : ℝ) • Z := eq_add_of_sub_eq' hBZ
    have hmYZ : (m : ℝ) • (Y * Z) ∈ Q.order := by
      rw [Nat.cast_smul_eq_nsmul]
      exact Q.order.nsmul_mem (Q.order.mul_mem hY hZ) m
    refine ⟨Y + Z + (m : ℝ) • (Y * Z), Q.order.add_mem (Q.order.add_mem hY hZ) hmYZ, ?_⟩
    rw [Matrix.SpecialLinearGroup.coe_mul, hAeq, hBeq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  inv_mem' {A} hA := by
    refine ⟨Q.orderSLSubgroup.inv_mem hA.1, ?_⟩
    obtain ⟨Y, hY, hAY⟩ := hA.2
    refine ⟨-(((A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * Y),
      Q.order.neg_mem (Q.order.mul_mem hA.1.2 hY), ?_⟩
    have hmul : ((A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
        ((A : Matrix (Fin 2) (Fin 2) ℝ) - 1) =
        1 - ((A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [mul_sub, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, mul_one]
    rw [hAY, Matrix.mul_smul] at hmul
    calc ((A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) - 1
        = -(1 - ((A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) := (neg_sub _ _).symm
      _ = -((m : ℝ) • (((A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * Y)) := by rw [← hmul]
      _ = (m : ℝ) • (-(((A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * Y)) := (smul_neg _ _).symm

private lemma finite_quotient_order_nsmul (Q : QuaternionOrder) {m : ℕ} (hm : 0 < m) :
    Finite (Q.order ⧸ ((m : ℤ) • (⊤ : Submodule ℤ Q.order))) := by
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℤ) (M := Q.order)
  let N : Submodule ℤ Q.order := (m : ℤ) • (⊤ : Submodule ℤ Q.order)
  let f : (S → Fin m) → (Q.order ⧸ N) :=
    fun c ↦ Submodule.Quotient.mk (∑ s : S, ((c s : ℕ) : ℤ) • (s : Q.order))
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
    have hx : x ∈ Submodule.span ℤ (S : Set Q.order) := hS.symm ▸ Submodule.mem_top
    rw [Finsupp.mem_span_iff_linearCombination] at hx
    obtain ⟨l, hl⟩ := hx
    have hmem : ∀ s : S, ((l s % (m : ℤ)).toNat) < m := fun s ↦ by
      have h1 : 0 ≤ l s % (m : ℤ) := Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hm.ne')
      have h2 : l s % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hm)
      omega
    refine ⟨fun s ↦ ⟨(l s % (m : ℤ)).toNat, hmem s⟩, ?_⟩
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk x
    rw [Submodule.Quotient.eq]
    have hdiff : (∑ s : S, (((l s % (m : ℤ)).toNat : ℕ) : ℤ) • (s : Q.order)) - x =
        (m : ℤ) • (- ∑ s : S, (l s / (m : ℤ)) • (s : Q.order)) := by
      have hx_eq : x = ∑ s : S, l s • (s : Q.order) := by
        rw [← hl, Finsupp.linearCombination_apply]
        exact Finsupp.sum_fintype l (fun i a ↦ a • (i : Q.order)) (fun _ ↦ zero_smul _ _)
      rw [hx_eq, ← Finset.sum_sub_distrib, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hmod : (((l s % (m : ℤ)).toNat : ℕ) : ℤ) = l s % (m : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hm.ne'))
      rw [hmod, ← sub_smul, smul_smul, ← _root_.neg_smul]
      congr 1
      have hdiv := Int.emod_add_mul_ediv (l s) (m : ℤ)
      linarith
    rw [hdiff]
    exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
  exact Finite.of_surjective f hsurj

private lemma isFiniteRelIndex_congruenceSLSubgroup (Q : QuaternionOrder) {m : ℕ} (hm : 0 < m) :
    (Q.congruenceSLSubgroup m).IsFiniteRelIndex Q.orderSLSubgroup := by
  let N : Submodule ℤ Q.order := (m : ℤ) • (⊤ : Submodule ℤ Q.order)
  have hfin : Finite (Q.order ⧸ N) := Q.finite_quotient_order_nsmul hm
  let H := (Q.congruenceSLSubgroup m).subgroupOf Q.orderSLSubgroup
  let φ : Q.orderSLSubgroup → (Q.order ⧸ N) := fun A ↦ Submodule.Quotient.mk ⟨A.val, A.property.1⟩
  have hwd : ∀ A B : Q.orderSLSubgroup, A⁻¹ * B ∈ H → φ A = φ B := by
    intro A B hAB
    rw [Subgroup.mem_subgroupOf] at hAB
    obtain ⟨Y, hY, hEq⟩ := hAB.2
    change Submodule.Quotient.mk (⟨A.val, A.property.1⟩ : Q.order) =
      Submodule.Quotient.mk (⟨B.val, B.property.1⟩ : Q.order)
    rw [Submodule.Quotient.eq]
    have hdiff : (⟨A.val, A.property.1⟩ : Q.order) - ⟨B.val, B.property.1⟩ =
        (m : ℤ) • (⟨-((A.val : Matrix (Fin 2) (Fin 2) ℝ) * Y),
          Q.order.neg_mem (Q.order.mul_mem A.property.1 hY)⟩ : Q.order) := by
      apply Subtype.ext
      let A' : Matrix (Fin 2) (Fin 2) ℝ := (A.val : SL(2, ℝ))
      let B' : Matrix (Fin 2) (Fin 2) ℝ := (B.val : SL(2, ℝ))
      change A' - B' = (m : ℤ) • (-(A' * Y))
      have hmul : A' * ((((A⁻¹ * B : Q.orderSLSubgroup).val : SL(2, ℝ)) :
          Matrix (Fin 2) (Fin 2) ℝ) - 1) = B' - A' := by
        rw [mul_sub, mul_one]
        congr 1
        change ((A.val : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
          (((A.val⁻¹ * B.val : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) = _
        rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_left]
      rw [hEq, Matrix.mul_smul] at hmul
      rw [← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast, smul_neg, hmul, neg_sub]
    rw [hdiff]
    exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
  let ψ : (Q.orderSLSubgroup ⧸ H) → (Q.order ⧸ N) :=
    Quotient.lift φ fun A B h ↦ hwd A B (QuotientGroup.leftRel_apply.mp h)
  have hinj : Function.Injective ψ := by
    intro q₁ q₂ hq
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨B, rfl⟩ := QuotientGroup.mk_surjective q₂
    change Submodule.Quotient.mk (⟨A.val, A.property.1⟩ : Q.order) =
      Submodule.Quotient.mk (⟨B.val, B.property.1⟩ : Q.order) at hq
    rw [Submodule.Quotient.eq] at hq
    obtain ⟨Z, _, hZ⟩ := Submodule.mem_map.mp hq
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    refine ⟨Q.orderSLSubgroup.mul_mem (Q.orderSLSubgroup.inv_mem A.property) B.property,
      -(((A.val⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * (Z : Matrix (Fin 2) (Fin 2) ℝ)),
      Q.order.neg_mem (Q.order.mul_mem A.property.2 Z.property), ?_⟩
    have hZ' : (A.val : Matrix (Fin 2) (Fin 2) ℝ) - (B.val : Matrix (Fin 2) (Fin 2) ℝ) =
        (m : ℝ) • (Z : Matrix (Fin 2) (Fin 2) ℝ) := by
      have h := congrArg Subtype.val hZ
      change (m : ℤ) • (Z : Matrix (Fin 2) (Fin 2) ℝ) =
        (A.val : Matrix (Fin 2) (Fin 2) ℝ) - (B.val : Matrix (Fin 2) (Fin 2) ℝ) at h
      rw [← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast] at h
      exact h.symm
    have hmul : ((A.val⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
        ((A.val : Matrix (Fin 2) (Fin 2) ℝ) - (B.val : Matrix (Fin 2) (Fin 2) ℝ)) =
        1 - (((A⁻¹ * B : Q.orderSLSubgroup).val : Matrix (Fin 2) (Fin 2) ℝ)) := by
      rw [mul_sub, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one]
      rfl
    rw [hZ', Matrix.mul_smul] at hmul
    calc (((A⁻¹ * B : Q.orderSLSubgroup).val : Matrix (Fin 2) (Fin 2) ℝ)) - 1
        = -(1 - (((A⁻¹ * B : Q.orderSLSubgroup).val : Matrix (Fin 2) (Fin 2) ℝ))) :=
            (neg_sub _ _).symm
      _ = -((m : ℝ) • (((A.val⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
            (Z : Matrix (Fin 2) (Fin 2) ℝ))) := by rw [← hmul]
      _ = (m : ℝ) • (-(((A.val⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
            (Z : Matrix (Fin 2) (Fin 2) ℝ))) := (smul_neg _ _).symm
  have hfinH : Finite (Q.orderSLSubgroup ⧸ H) := @Finite.of_injective _ _ hfin ψ hinj
  have hfiH : H.FiniteIndex := @Subgroup.finiteIndex_of_finite_quotient _ _ _ hfinH
  exact ⟨@Subgroup.index_ne_zero _ _ _ hfiH⟩

/-- Every element of `Q.projectiveGroup` commensurates `Q.unitSubgroup`. -/
theorem projectiveGroup_le_commensurator (Q : QuaternionOrder) :
    Q.projectiveGroup ≤ Subgroup.Commensurable.commensurator Q.unitSubgroup := by
  have hrel : ∀ g ∈ Q.projectiveGroup,
      Q.unitSubgroup.IsFiniteRelIndex (MulAut.conj g • Q.unitSubgroup) := by
    intro g hg
    obtain ⟨G, rfl, c, hc, hb⟩ := hg
    set b : Matrix (Fin 2) (Fin 2) ℝ := c • (G : Matrix (Fin 2) (Fin 2) ℝ)
    have hdet_b : Matrix.det b ≠ 0 := by
      rw [Matrix.det_smul, Fintype.card_fin, G.det_coe, mul_one]
      exact pow_ne_zero 2 hc
    have hbinv_mem : b⁻¹ ∈ Q.alg := Q.inv_mem_alg hb
    obtain ⟨m₁, hm₁, hmb₁⟩ := Q.span_order b hb
    obtain ⟨m₂, hm₂, hmb₂⟩ := Q.span_order b⁻¹ hbinv_mem
    let m : ℕ := m₁ * m₂
    have hm_pos : 0 < m := Nat.mul_pos hm₁ hm₂
    have hmb : (m : ℝ) • b ∈ Q.order := by
      have : (m : ℝ) • b = m₂ • ((m₁ : ℝ) • b) := by
        conv_rhs => rw [← Nat.cast_smul_eq_nsmul ℝ m₂, smul_smul]
        rw [mul_comm, ← Nat.cast_mul]
      rw [this]; exact Q.order.nsmul_mem hmb₁ m₂
    have hmbi : (m : ℝ) • b⁻¹ ∈ Q.order := by
      have : (m : ℝ) • b⁻¹ = m₁ • ((m₂ : ℝ) • b⁻¹) := by
        conv_rhs => rw [← Nat.cast_smul_eq_nsmul ℝ m₁, smul_smul]
        rw [← Nat.cast_mul]
      rw [this]; exact Q.order.nsmul_mem hmb₂ m₁
    have hconj_eq : ∀ X : Matrix (Fin 2) (Fin 2) ℝ,
        (G : Matrix (Fin 2) (Fin 2) ℝ) * X * ((G⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
        b * X * b⁻¹ := fun X ↦ by
      have hGG : (G : Matrix (Fin 2) (Fin 2) ℝ) *
          ((G⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
      have hbi : b⁻¹ = c⁻¹ • ((G⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [Matrix.inv_eq_right_inv]
        rw [show b = c • (G : Matrix (Fin 2) (Fin 2) ℝ) from rfl, smul_mul_smul_comm,
          mul_inv_cancel₀ hc, hGG, one_smul]
      rw [hbi, show b = c • (G : Matrix (Fin 2) (Fin 2) ℝ) from rfl, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have hsub : MulAut.conj (G : PSL(2, ℝ)) •
        ((Q.congruenceSLSubgroup (m * m)).map
          (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)))) ≤ Q.unitSubgroup := by
      rintro x hx
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
        MulAut.conj_apply, inv_inv, Subgroup.mem_map] at hx
      obtain ⟨A, hA, hAx⟩ := hx
      rw [QuotientGroup.mk'_apply] at hAx
      have hx_eq : x = ((G * A * G⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)) := by
        have h1 : (G : PSL(2, ℝ))⁻¹ * x * (G : PSL(2, ℝ)) = (A : PSL(2, ℝ)) := hAx.symm
        calc x = (G : PSL(2, ℝ)) * ((G : PSL(2, ℝ))⁻¹ * x * (G : PSL(2, ℝ))) *
                (G : PSL(2, ℝ))⁻¹ := by group
          _ = (G : PSL(2, ℝ)) * (A : PSL(2, ℝ)) * (G : PSL(2, ℝ))⁻¹ := by rw [h1]
          _ = _ := rfl
      rw [Q.mem_unitSubgroup_iff]
      refine ⟨G * A * G⁻¹, hx_eq.symm, ?_, ?_⟩
      · obtain ⟨Y, hY, hAY⟩ := hA.2
        have hAeq : (A : Matrix (Fin 2) (Fin 2) ℝ) = 1 + ((m * m : ℕ) : ℝ) • Y :=
          eq_add_of_sub_eq' hAY
        have hcalc : ((G * A * G⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
            1 + ((m : ℝ) • b) * Y * ((m : ℝ) • b⁻¹) := by
          rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hconj_eq, hAeq,
            mul_add, add_mul, mul_one, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_b)]
          congr 1
          simp [smul_smul]
        rw [hcalc]
        exact Q.order.add_mem Q.order.one_mem (Q.order.mul_mem (Q.order.mul_mem hmb hY) hmbi)
      · have hAinv := (Q.congruenceSLSubgroup (m * m)).inv_mem hA
        obtain ⟨Z, hZ, hAZ⟩ := hAinv.2
        have hAieq : ((A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = 1 + ((m * m : ℕ) : ℝ) • Z :=
          eq_add_of_sub_eq' hAZ
        have hinv_eq : (G * A * G⁻¹ : SL(2, ℝ))⁻¹ = G * A⁻¹ * G⁻¹ := by group
        rw [hinv_eq]
        have hcalc : ((G * A⁻¹ * G⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
            1 + ((m : ℝ) • b) * Z * ((m : ℝ) • b⁻¹) := by
          rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hconj_eq,
            hAieq, mul_add, add_mul, mul_one,
            Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_b)]
          congr 1
          simp [smul_smul]
        rw [hcalc]
        exact Q.order.add_mem Q.order.one_mem (Q.order.mul_mem (Q.order.mul_mem hmb hZ) hmbi)
    have hfi_map : ((Q.congruenceSLSubgroup (m * m)).map
        (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)))).IsFiniteRelIndex Q.unitSubgroup :=
      (Q.isFiniteRelIndex_congruenceSLSubgroup (Nat.mul_pos hm_pos hm_pos)).map _
    have : (MulAut.conj (G : PSL(2, ℝ)) •
        ((Q.congruenceSLSubgroup (m * m)).map
          (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))))).IsFiniteRelIndex
        (MulAut.conj (G : PSL(2, ℝ)) • Q.unitSubgroup) :=
      hfi_map.map _
    exact Subgroup.isFiniteRelIndex_of_le_left _ hsub
  intro g hg
  rw [Subgroup.Commensurable.commensurator_mem_iff]
  refine ⟨?_, hrel g hg⟩
  have hinv := hrel g⁻¹ (Q.projectiveGroup.inv_mem hg)
  have hmap := hinv.map (MulAut.conj g).toMonoidHom
  change (MulAut.conj g • Q.unitSubgroup).IsFiniteRelIndex
    (MulAut.conj g • (MulAut.conj g⁻¹ • Q.unitSubgroup)) at hmap
  rwa [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul] at hmap

/-- `Q.projectiveGroup` is dense in `PSL(2, ℝ)`. -/
theorem dense_projectiveGroup (Q : QuaternionOrder) :
    Dense (Q.projectiveGroup : Set PSL(2, ℝ)) := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨g, hgU⟩ := hUne
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  let mkPSL : SL(2, ℝ) → PSL(2, ℝ) := QuotientGroup.mk
  let f : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun X ↦ (Real.sqrt (Matrix.det X))⁻¹ • X
  let V : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
    {X : Matrix (Fin 2) (Fin 2) ℝ | 0 < Matrix.det X ∧
      ∃ h : Matrix.det (f X) = 1, mkPSL ⟨f X, h⟩ ∈ U}
  have hV_open : IsOpen V := by
    let W : Set (Matrix (Fin 2) (Fin 2) ℝ) := {X | 0 < Matrix.det X}
    have hW_open : IsOpen W := isOpen_lt continuous_const continuous_id.matrix_det
    have hdet_f : ∀ X : W, Matrix.det (f X.val) = 1 := fun ⟨X, hX⟩ ↦ by
      rw [Matrix.det_smul, Fintype.card_fin, inv_pow, Real.sq_sqrt hX.le, inv_mul_cancel₀ hX.ne']
    let φ : W → PSL(2, ℝ) := fun X ↦ mkPSL ⟨f X.val, hdet_f X⟩
    have hφ_cont : Continuous φ := by
      refine continuous_quot_mk.comp (continuous_induced_rng.mpr ?_)
      have hdet_cont : Continuous fun X : W ↦ Matrix.det X.val :=
        continuous_id.matrix_det.comp continuous_subtypeVal
      have hsqrt_ne : ∀ X : W, Real.sqrt (Matrix.det X.val) ≠ 0 :=
        fun X ↦ (Real.sqrt_pos.mpr X.property).ne'
      exact ((Real.continuous_sqrt.comp hdet_cont).inv₀ hsqrt_ne).smul continuous_subtypeVal
    have hpre_open : IsOpen ((Subtype.val : W → Matrix (Fin 2) (Fin 2) ℝ) '' (φ ⁻¹' U)) :=
      hW_open.isOpenMap_subtypeVal _ (hU.preimage hφ_cont)
    convert hpre_open using 1
    ext X
    simp only [V, W, φ, Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage, Subtype.exists]
    constructor
    · rintro ⟨hX, h1, hU'⟩
      exact ⟨X, hX, hU', rfl⟩
    · rintro ⟨Y, hY, hU', rfl⟩
      exact ⟨hY, hdet_f ⟨Y, hY⟩, hU'⟩
  have hA_mem : (A : Matrix (Fin 2) (Fin 2) ℝ) ∈ V := by
    refine ⟨by simp [A.det_coe], by simp [f, A.det_coe], ?_⟩
    have hEq : (⟨f (A : Matrix (Fin 2) (Fin 2) ℝ), by simp [f, A.det_coe]⟩ : SL(2, ℝ)) = A := by
      ext i j; simp [f, A.det_coe]
    simpa [mkPSL, hEq] using hgU
  obtain ⟨b, hbV, hb_alg⟩ := Q.dense_alg.inter_open_nonempty V hV_open ⟨A, hA_mem⟩
  obtain ⟨hb_pos, hb_det, hbU⟩ := hbV
  refine ⟨mkPSL ⟨f b, hb_det⟩, hbU, ?_⟩
  refine ⟨⟨f b, hb_det⟩, rfl, Real.sqrt (Matrix.det b), (Real.sqrt_pos.mpr hb_pos).ne', ?_⟩
  change Real.sqrt (Matrix.det b) • ((Real.sqrt (Matrix.det b))⁻¹ • b) ∈ Q.alg
  rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hb_pos).ne', one_smul]
  exact hb_alg

/-- The commensurator of `Q.unitSubgroup` is dense in `PSL(2, ℝ)`. -/
theorem dense_commensurator (Q : QuaternionOrder) :
    Dense (Subgroup.Commensurable.commensurator Q.unitSubgroup : Set PSL(2, ℝ)) :=
  Q.dense_projectiveGroup.mono (SetLike.coe_subset_coe.mpr Q.projectiveGroup_le_commensurator)

/-! ### 4. Field, Algebra, and Commensurability Recovery -/

/-- If two split quaternion orders have the same projective positive-determinant group in
`PSL(2, ℝ)`, then they have the same underlying number field `k ⊆ ℝ`. -/
theorem field_eq_of_projectiveGroup_eq {Q₁ Q₂ : QuaternionOrder}
    (h : Q₁.projectiveGroup = Q₂.projectiveGroup) : Q₁.field = Q₂.field := by
  have hle : ∀ (A B : QuaternionOrder),
      A.projectiveGroup ≤ B.projectiveGroup → A.field ≤ B.field := by
    intro A B hAB
    have hratio : ∀ x ∈ A.alg, 0 < Matrix.det x →
        (Matrix.trace x) ^ 2 / Matrix.det x ∈ B.field := by
      intro x hx hdet
      let s := Real.sqrt (Matrix.det x)
      have hs : 0 < s := Real.sqrt_pos.mpr hdet
      let M : SL(2, ℝ) := ⟨s⁻¹ • x, by
        rw [Matrix.det_smul, Fintype.card_fin, inv_pow, Real.sq_sqrt hdet.le,
          inv_mul_cancel₀ hdet.ne']⟩
      have hM_A : (M : PSL(2, ℝ)) ∈ A.projectiveGroup :=
        ⟨M, rfl, s, hs.ne', by
          change s • (s⁻¹ • x) ∈ A.alg
          rwa [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]⟩
      obtain ⟨N, hNM, c, hc, hN_B⟩ := hAB hM_A
      have hscal : ∃ μ : ℝ, μ ≠ 0 ∧ x = μ • (c • (N : Matrix (Fin 2) (Fin 2) ℝ)) := by
        rcases Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mp hNM with hEq | hEq
        · refine ⟨s / c, div_ne_zero hs.ne' hc, ?_⟩
          have hNM_coe : (N : Matrix (Fin 2) (Fin 2) ℝ) = s⁻¹ • x := by
            rw [← hEq]
          rw [hNM_coe, smul_smul, smul_smul, div_mul_cancel₀ _ hc, mul_inv_cancel₀ hs.ne', one_smul]
        · refine ⟨-(s / c), neg_ne_zero.mpr (div_ne_zero hs.ne' hc), ?_⟩
          have hNM_coe : (N : Matrix (Fin 2) (Fin 2) ℝ) = -(s⁻¹ • x) := by
            have hN_eq : N = -M := by rw [hEq, neg_neg]
            rw [hN_eq, Matrix.SpecialLinearGroup.coe_neg]
          rw [hNM_coe, smul_neg, _root_.neg_smul, smul_neg, neg_neg, smul_smul, smul_smul,
            div_mul_cancel₀ _ hc, mul_inv_cancel₀ hs.ne', one_smul]
      obtain ⟨μ, hμ, hx_eq⟩ := hscal
      set y : Matrix (Fin 2) (Fin 2) ℝ := c • (N : Matrix (Fin 2) (Fin 2) ℝ)
      have hval : (Matrix.trace x) ^ 2 / Matrix.det x = (Matrix.trace y) ^ 2 / Matrix.det y := by
        rw [hx_eq, Matrix.trace_smul, Matrix.det_smul, Fintype.card_fin, smul_eq_mul, mul_pow]
        have hμ2 : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ
        rw [mul_div_mul_left _ _ hμ2]
      rw [hval]
      exact B.field.div_mem (B.field.pow_mem (B.trace_mem_field hN_B) 2) (B.det_mem_field hN_B)
    let sl2 : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun M ↦ M - (Matrix.trace M / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let U : Set (Matrix (Fin 2) (Fin 2) ℝ) := {X | Matrix.det (sl2 X) < 0}
    have hU_open : IsOpen U := by
      have hcont : Continuous sl2 := by
        refine continuous_id.sub ?_
        have htr : Continuous fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ Matrix.trace X := by
          simp only [Matrix.trace_fin_two]
          exact (Continuous.matrix_elem continuous_id 0 0).add
            (Continuous.matrix_elem continuous_id 1 1)
        exact (htr.div_const 2).smul continuous_const
      exact isOpen_lt (continuous_id.matrix_det.comp hcont) continuous_const
    have hU_ne : U.Nonempty := ⟨Matrix.of ![![(1 : ℝ), 0], ![0, -1]], by
      change Matrix.det (sl2 (Matrix.of ![![(1 : ℝ), 0], ![0, -1]])) < 0
      have : sl2 (Matrix.of ![![(1 : ℝ), 0], ![0, -1]]) = Matrix.of ![![(1 : ℝ), 0], ![0, -1]] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [sl2, Matrix.trace_fin_two]
      rw [this, Matrix.det_fin_two]; norm_num⟩
    obtain ⟨x₀, hx₀U, hx₀_alg⟩ := A.dense_alg.inter_open_nonempty U hU_open hU_ne
    let e : Matrix (Fin 2) (Fin 2) ℝ := sl2 x₀
    have h2A : (2 : ℝ) ∈ A.field := by simp
    have h2B : (2 : ℝ) ∈ B.field := by simp
    have h4B : (4 : ℝ) ∈ B.field := by simp
    have he_alg : e ∈ A.alg :=
      A.alg.sub_mem hx₀_alg (A.alg.smul_mem A.alg.one_mem
        ⟨_, A.field.div_mem (A.trace_mem_field hx₀_alg) h2A⟩)
    have he_tr : Matrix.trace e = 0 := by
      simp [e, sl2, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]
    have he_det_neg : Matrix.det e < 0 := hx₀U
    have hdet_shift : ∀ t : ℝ, Matrix.det (t • (1 : Matrix (Fin 2) (Fin 2) ℝ) + e) =
        t ^ 2 + Matrix.det e := fun t ↦ by
      have he11 : e 1 1 = -e 0 0 := by rw [Matrix.trace_fin_two] at he_tr; linarith
      rw [Matrix.det_fin_two, Matrix.det_fin_two]
      simp [he11]; ring
    have htr_shift : ∀ t : ℝ, Matrix.trace (t • (1 : Matrix (Fin 2) (Fin 2) ℝ) + e) = 2 * t :=
      fun t ↦ by rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        smul_eq_mul, Nat.cast_ofNat, he_tr, add_zero, mul_comm]
    have hrat_mem : ∀ t ∈ A.field, 0 < t ^ 2 + Matrix.det e →
        4 * t ^ 2 / (t ^ 2 + Matrix.det e) ∈ B.field := fun t ht hpos ↦ by
      have hmem : t • (1 : Matrix (Fin 2) (Fin 2) ℝ) + e ∈ A.alg :=
        A.alg.add_mem (A.alg.smul_mem A.alg.one_mem ⟨t, ht⟩) he_alg
      have h := hratio _ hmem (by rwa [hdet_shift])
      rw [htr_shift, hdet_shift] at h
      simpa [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using h
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt (Real.sqrt (-Matrix.det e))
    have hn₀_pos : 0 < (n₀ : ℝ) := lt_of_le_of_lt (Real.sqrt_nonneg _) hn₀
    have hn₀_sq : 0 < (n₀ : ℝ) ^ 2 + Matrix.det e := by
      have h1 : -Matrix.det e < (n₀ : ℝ) ^ 2 := by
        rw [← Real.sq_sqrt (neg_nonneg.mpr he_det_neg.le)]
        exact sq_lt_sq' (by linarith [Real.sqrt_nonneg (-Matrix.det e)]) hn₀
      linarith
    have hc₀_mem : 4 * (n₀ : ℝ) ^ 2 / ((n₀ : ℝ) ^ 2 + Matrix.det e) ∈ B.field :=
      hrat_mem (n₀ : ℝ) (A.natCast_mem_field n₀) hn₀_sq
    set c₀ := 4 * (n₀ : ℝ) ^ 2 / ((n₀ : ℝ) ^ 2 + Matrix.det e)
    have hdet_e_B : Matrix.det e ∈ B.field := by
      have heq : Matrix.det e = 4 * (n₀ : ℝ) ^ 2 / c₀ - (n₀ : ℝ) ^ 2 := by
        dsimp only [c₀]
        have hn₀_ne : (n₀ : ℝ) ≠ 0 := hn₀_pos.ne'
        field_simp [hn₀_sq.ne', hn₀_ne]
        ring
      rw [heq]
      exact B.field.sub_mem
        (B.field.div_mem (B.field.mul_mem h4B (B.field.pow_mem (B.natCast_mem_field n₀) 2)) hc₀_mem)
        (B.field.pow_mem (B.natCast_mem_field n₀) 2)
    intro α hα
    have hsq_B : ∀ t ∈ A.field, 0 < t ^ 2 + Matrix.det e → t ^ 2 ∈ B.field := fun t ht hpos ↦ by
      have hc_mem := hrat_mem t ht hpos
      set c := 4 * t ^ 2 / (t ^ 2 + Matrix.det e)
      have hc_gt : 4 < c := by
        dsimp only [c]
        rw [lt_div_iff₀ hpos]
        linarith
      have hne4 : c - 4 ≠ 0 := by linarith
      have ht2 : t ^ 2 = -(c * Matrix.det e) / (c - 4) := by
        dsimp only [c]
        have hpos' : t ^ 2 + Matrix.det e ≠ 0 := hpos.ne'
        have hne4' : 4 * t ^ 2 / (t ^ 2 + Matrix.det e) - 4 ≠ 0 := hne4
        have hde : Matrix.det e ≠ 0 := he_det_neg.ne
        field_simp [hpos', hne4', hde]
        ring
      rw [ht2]
      exact B.field.div_mem (B.field.neg_mem (B.field.mul_mem hc_mem hdet_e_B))
        (B.field.sub_mem hc_mem h4B)
    obtain ⟨n, hn⟩ := exists_nat_gt (max (-α) (Real.sqrt (-Matrix.det e) - α))
    have hna_pos : 0 < (n : ℝ) + α := by
      linarith [le_max_left (-α) (Real.sqrt (-Matrix.det e) - α)]
    have hna_gt : Real.sqrt (-Matrix.det e) < (n : ℝ) + α := by
      linarith [le_max_right (-α) (Real.sqrt (-Matrix.det e) - α)]
    have hna_sq : 0 < ((n : ℝ) + α) ^ 2 + Matrix.det e := by
      have h1 : -Matrix.det e < ((n : ℝ) + α) ^ 2 := by
        rw [← Real.sq_sqrt (neg_nonneg.mpr he_det_neg.le)]
        exact sq_lt_sq' (by linarith [Real.sqrt_nonneg (-Matrix.det e)]) hna_gt
      linarith
    have hna1_sq : 0 < ((n : ℝ) + α + 1) ^ 2 + Matrix.det e := by nlinarith
    have h1 := hsq_B ((n : ℝ) + α) (A.field.add_mem (A.natCast_mem_field n) hα) hna_sq
    have h2 := hsq_B ((n : ℝ) + α + 1)
      (A.field.add_mem (A.field.add_mem (A.natCast_mem_field n) hα) A.field.one_mem) hna1_sq
    have hα_eq : α = (((n : ℝ) + α + 1) ^ 2 - ((n : ℝ) + α) ^ 2 - 1) / 2 - (n : ℝ) := by ring
    rw [hα_eq]
    exact B.field.sub_mem
      (B.field.div_mem (B.field.sub_mem (B.field.sub_mem h2 h1) B.field.one_mem) h2B)
      (B.natCast_mem_field n)
  exact le_antisymm (hle Q₁ Q₂ h.le) (hle Q₂ Q₁ h.symm.le)

/-- If two split quaternion orders have the same projective positive-determinant group in
`PSL(2, ℝ)`, then their quaternion algebras coincide inside `M₂(ℝ)`. -/
theorem alg_eq_of_projectiveGroup_eq {Q₁ Q₂ : QuaternionOrder}
    (h : Q₁.projectiveGroup = Q₂.projectiveGroup) :
    (Q₁.alg : Set (Matrix (Fin 2) (Fin 2) ℝ)) = (Q₂.alg : Set (Matrix (Fin 2) (Fin 2) ℝ)) := by
  have hfield : Q₁.field = Q₂.field := field_eq_of_projectiveGroup_eq h
  have hsub : ∀ (A B : QuaternionOrder), A.projectiveGroup ≤ B.projectiveGroup →
      A.field = B.field → (A.alg : Set (Matrix (Fin 2) (Fin 2) ℝ)) ⊆ B.alg := by
    intro A B hAB hf x hx
    obtain ⟨n, hn⟩ := exists_nat_gt (max (|Matrix.trace x| + 1) (|Matrix.det x| + 1))
    let r : ℝ := n
    have hr1 : |Matrix.trace x| + 1 < r := lt_of_le_of_lt (le_max_left _ _) hn
    have hr2 : |Matrix.det x| + 1 < r := lt_of_le_of_lt (le_max_right _ _) hn
    have hr_pos : 0 < r := by linarith [abs_nonneg (Matrix.trace x)]
    let x' : Matrix (Fin 2) (Fin 2) ℝ := r • (1 : Matrix (Fin 2) (Fin 2) ℝ) + x
    have hx'_alg : x' ∈ A.alg :=
      A.alg.add_mem (A.alg.smul_mem A.alg.one_mem ⟨r, A.natCast_mem_field n⟩) hx
    have hdet_x' : Matrix.det x' = r ^ 2 + Matrix.trace x * r + Matrix.det x := by
      rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
      simp [x']; ring
    have hdet_pos : 0 < Matrix.det x' := by
      rw [hdet_x']
      have h1 : -(Matrix.trace x * r) ≤ |Matrix.trace x| * r := by
        rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_le_abs _) hr_pos.le
      have h2 : -Matrix.det x ≤ |Matrix.det x| := neg_le_abs _
      nlinarith
    have htr_x' : Matrix.trace x' = 2 * r + Matrix.trace x := by
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
        Nat.cast_ofNat, mul_comm]
    have htr_pos : 0 < Matrix.trace x' := by
      rw [htr_x']; linarith [neg_le_abs (Matrix.trace x)]
    let s := Real.sqrt (Matrix.det x')
    have hs : 0 < s := Real.sqrt_pos.mpr hdet_pos
    let M : SL(2, ℝ) := ⟨s⁻¹ • x', by
      rw [Matrix.det_smul, Fintype.card_fin, inv_pow, Real.sq_sqrt hdet_pos.le,
        inv_mul_cancel₀ hdet_pos.ne']⟩
    have hM_A : (M : PSL(2, ℝ)) ∈ A.projectiveGroup :=
      ⟨M, rfl, s, hs.ne', by
        change s • (s⁻¹ • x') ∈ A.alg
        rwa [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]⟩
    obtain ⟨N, hNM, c, hc, hN_B⟩ := hAB hM_A
    have hscal : ∃ μ : ℝ, μ ≠ 0 ∧ x' = μ • (c • (N : Matrix (Fin 2) (Fin 2) ℝ)) := by
      rcases Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mp hNM with hEq | hEq
      · refine ⟨s / c, div_ne_zero hs.ne' hc, ?_⟩
        have hNM_coe : (N : Matrix (Fin 2) (Fin 2) ℝ) = s⁻¹ • x' := by
          rw [← hEq]
        rw [hNM_coe, smul_smul, smul_smul, div_mul_cancel₀ _ hc, mul_inv_cancel₀ hs.ne', one_smul]
      · refine ⟨-(s / c), neg_ne_zero.mpr (div_ne_zero hs.ne' hc), ?_⟩
        have hNM_coe : (N : Matrix (Fin 2) (Fin 2) ℝ) = -(s⁻¹ • x') := by
          have hN_eq : N = -M := by rw [hEq, neg_neg]
          rw [hN_eq, Matrix.SpecialLinearGroup.coe_neg]
        rw [hNM_coe, smul_neg, _root_.neg_smul, smul_neg, neg_neg, smul_smul, smul_smul,
          div_mul_cancel₀ _ hc, mul_inv_cancel₀ hs.ne', one_smul]
    obtain ⟨μ, _, hx'_eq⟩ := hscal
    set y : Matrix (Fin 2) (Fin 2) ℝ := c • (N : Matrix (Fin 2) (Fin 2) ℝ)
    have htr_eq : Matrix.trace x' = μ * Matrix.trace y := by
      rw [hx'_eq, Matrix.trace_smul, smul_eq_mul]
    have htry_ne : Matrix.trace y ≠ 0 := fun h0 ↦ htr_pos.ne' (by rw [htr_eq, h0, mul_zero])
    have hμ_B : μ ∈ B.field := by
      have hμ_eq : μ = Matrix.trace x' / Matrix.trace y := (eq_div_iff htry_ne).mpr htr_eq.symm
      rw [hμ_eq]
      exact B.field.div_mem (hf ▸ A.trace_mem_field hx'_alg) (B.trace_mem_field hN_B)
    have hx'_B : x' ∈ B.alg := hx'_eq ▸ B.alg.smul_mem hN_B ⟨μ, hμ_B⟩
    have hx_eq : x = x' - r • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by simp [x']
    rw [hx_eq]
    exact B.alg.sub_mem hx'_B (B.alg.smul_mem B.alg.one_mem ⟨r, B.natCast_mem_field n⟩)
  exact subset_antisymm (hsub Q₁ Q₂ h.le hfield) (hsub Q₂ Q₁ h.symm.le hfield.symm)

/-- Any two split quaternion orders in the same quaternion algebra have commensurable unit
subgroups in `PSL(2, ℝ)`. -/
theorem commensurable_unitSubgroup_of_alg_eq {Q₁ Q₂ : QuaternionOrder}
    (h : (Q₁.alg : Set (Matrix (Fin 2) (Fin 2) ℝ)) = (Q₂.alg : Set (Matrix (Fin 2) (Fin 2) ℝ))) :
    Subgroup.Commensurable Q₁.unitSubgroup Q₂.unitSubgroup := by
  have hrel : ∀ (A B : QuaternionOrder),
      (A.alg : Set (Matrix (Fin 2) (Fin 2) ℝ)) = (B.alg : Set (Matrix (Fin 2) (Fin 2) ℝ)) →
      B.unitSubgroup.IsFiniteRelIndex A.unitSubgroup := by
    intro A B hAB
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℤ) (M := A.order)
    have hex_m : ∀ s : S, ∃ m : ℕ, 0 < m ∧ (m : ℝ) • (s.val : Matrix (Fin 2) (Fin 2) ℝ) ∈ B.order :=
      fun s ↦ by
        have hsB : (s.val : Matrix (Fin 2) (Fin 2) ℝ) ∈ B.alg := by
          have : (s.val : Matrix (Fin 2) (Fin 2) ℝ) ∈ (A.alg : Set _) :=
            A.order_subset s.val.property
          rwa [hAB] at this
        exact B.span_order s.val hsB
    choose m hm_pos hm_mem using hex_m
    let M : ℕ := ∏ s ∈ (Finset.univ : Finset S), m s
    have hM_pos : 0 < M := Finset.prod_pos fun s _ ↦ hm_pos s
    have hM_mem : ∀ x ∈ A.order, (M : ℝ) • x ∈ B.order := fun x hx ↦ by
      have hx_span : (⟨x, hx⟩ : A.order) ∈ Submodule.span ℤ (S : Set A.order) :=
        hS.symm ▸ Submodule.mem_top
      rw [Finsupp.mem_span_iff_linearCombination] at hx_span
      obtain ⟨l, hl⟩ := hx_span
      have hx_eq : x = ∑ s : S, (l s : ℝ) • (s.val : Matrix (Fin 2) (Fin 2) ℝ) := by
        have hval := congrArg A.order.subtype hl
        rw [Finsupp.linearCombination_apply,
          Finsupp.sum_fintype l (fun i a ↦ a • (i : A.order)) (fun _ ↦ zero_smul _ _)] at hval
        simp only [map_sum, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ] at hval
        exact hval.symm
      rw [hx_eq, Finset.smul_sum]
      refine B.order.sum_mem fun s _ ↦ ?_
      have hdvd : m s ∣ M := Finset.dvd_prod_of_mem m (Finset.mem_univ s)
      obtain ⟨q, hq⟩ := hdvd
      have hterm : (M : ℝ) • ((l s : ℝ) • (s.val : Matrix (Fin 2) (Fin 2) ℝ)) =
          (l s * (q : ℤ)) • ((m s : ℝ) • (s.val : Matrix (Fin 2) (Fin 2) ℝ)) := by
        rw [hq, Nat.cast_mul, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_mul, Int.cast_natCast, smul_smul,
          smul_smul]
        congr 1; ring
      rw [hterm]
      exact B.order.zsmul_mem (hm_mem s) (l s * (q : ℤ))
    have hsub : (A.congruenceSLSubgroup M).map
        (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))) ≤ B.unitSubgroup := by
      rintro _ ⟨X, hX, rfl⟩
      rw [B.mem_unitSubgroup_iff]
      obtain ⟨Y, hY, hXY⟩ := hX.2
      obtain ⟨Z, hZ, hXZ⟩ := ((A.congruenceSLSubgroup M).inv_mem hX).2
      refine ⟨X, rfl, ?_, ?_⟩
      · rw [eq_add_of_sub_eq' hXY]
        exact B.order.add_mem B.order.one_mem (hM_mem Y hY)
      · rw [eq_add_of_sub_eq' hXZ]
        exact B.order.add_mem B.order.one_mem (hM_mem Z hZ)
    have : ((A.congruenceSLSubgroup M).map
        (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)))).IsFiniteRelIndex A.unitSubgroup :=
      (A.isFiniteRelIndex_congruenceSLSubgroup hM_pos).map _
    exact Subgroup.isFiniteRelIndex_of_le_left _ hsub
  exact ⟨hrel Q₂ Q₁ h.symm, hrel Q₁ Q₂ h⟩

end QuaternionOrder

/-! ### 5. Modular Witness -/

private noncomputable def modularAlg :
    Subalgebra (⊥ : IntermediateField ℚ ℝ) (Matrix (Fin 2) (Fin 2) ℝ) where
  carrier := {M : Matrix (Fin 2) (Fin 2) ℝ | ∀ i j, ∃ q : ℚ, M i j = q}
  mul_mem' {A B} hA hB i j := by
    choose qA hqA using hA
    choose qB hqB using hB
    refine ⟨∑ k : Fin 2, qA i k * qB k j, ?_⟩
    simp [Matrix.mul_apply, hqA, hqB]
  one_mem' i j := by
    by_cases h : i = j
    · subst h; exact ⟨1, by simp⟩
    · exact ⟨0, by simp [Matrix.one_apply_ne h]⟩
  add_mem' {A B} hA hB i j := by
    obtain ⟨qA, hqA⟩ := hA i j
    obtain ⟨qB, hqB⟩ := hB i j
    exact ⟨qA + qB, by simp [hqA, hqB]⟩
  zero_mem' _ _ := ⟨0, by simp⟩
  algebraMap_mem' r i j := by
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp r.property
    rw [Algebra.algebraMap_eq_smul_one]
    by_cases h : i = j
    · subst h
      refine ⟨q, ?_⟩
      change (r : ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ) i i = (q : ℝ)
      rw [Matrix.one_apply_eq, mul_one, ← hq]
      rfl
    · exact ⟨0, by simp [Matrix.one_apply_ne h]⟩

private noncomputable def modularOrder : Subring (Matrix (Fin 2) (Fin 2) ℝ) where
  carrier := {M : Matrix (Fin 2) (Fin 2) ℝ | ∀ i j, ∃ z : ℤ, M i j = z}
  mul_mem' {A B} hA hB i j := by
    choose zA hzA using hA
    choose zB hzB using hB
    refine ⟨∑ k : Fin 2, zA i k * zB k j, ?_⟩
    simp [Matrix.mul_apply, hzA, hzB]
  one_mem' i j := by
    by_cases h : i = j
    · subst h; exact ⟨1, by simp⟩
    · exact ⟨0, by simp [Matrix.one_apply_ne h]⟩
  add_mem' {A B} hA hB i j := by
    obtain ⟨zA, hzA⟩ := hA i j
    obtain ⟨zB, hzB⟩ := hB i j
    exact ⟨zA + zB, by simp [hzA, hzB]⟩
  zero_mem' _ _ := ⟨0, by simp⟩
  neg_mem' {A} hA i j := by
    obtain ⟨zA, hzA⟩ := hA i j
    exact ⟨-zA, by simp [hzA]⟩

/-- The modular split quaternion order `(ℚ, M₂(ℚ), M₂(ℤ))` in `M₂(ℝ)`. -/
def modularQuaternionOrder : QuaternionOrder where
  field := ⊥
  finiteDimensional_field :=
    Module.Finite.equiv (IntermediateField.botEquiv ℚ ℝ).symm.toLinearEquiv
  alg := modularAlg
  finrank_alg := by
    let e : (Fin 2 × Fin 2 → (⊥ : IntermediateField ℚ ℝ)) ≃ₗ[(⊥ : IntermediateField ℚ ℝ)]
        (Subalgebra.toSubmodule modularAlg) :=
      { toFun := fun f ↦ ⟨Matrix.of fun i j ↦ (f (i, j) : ℝ), fun i j ↦ by
          obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp (f (i, j)).property
          exact ⟨q, hq.symm⟩⟩
        invFun := fun M p ↦ ⟨M.val p.1 p.2, by
          obtain ⟨q, hq⟩ := M.property p.1 p.2
          exact IntermediateField.mem_bot.mpr ⟨q, hq.symm⟩⟩
        map_add' := fun _ _ ↦ by ext i j; rfl
        map_smul' := fun _ _ ↦ by ext i j; rfl
        left_inv := fun _ ↦ by ext ⟨i, j⟩; rfl
        right_inv := fun _ ↦ by ext i j; rfl }
    rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin]
  span_alg := by
    rw [eq_top_iff]
    intro M _
    have hdecomp : M = ∑ p : Fin 2 × Fin 2, M p.1 p.2 • Matrix.single p.1 p.2 (1 : ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.single, Fintype.sum_prod_type]
    rw [hdecomp]
    refine Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    intro i j
    by_cases h : p.1 = i ∧ p.2 = j
    · exact ⟨1, by simp [Matrix.single, h.1, h.2]⟩
    · exact ⟨0, by simp [Matrix.single, h]⟩
  order := modularOrder
  order_subset := fun _ hM i j ↦ by
    obtain ⟨z, hz⟩ := hM i j
    exact ⟨(z : ℚ), by simpa using hz⟩
  finite_order := by
    let e : (Fin 2 × Fin 2 → ℤ) ≃ₗ[ℤ] modularOrder :=
      { toFun := fun f ↦ ⟨Matrix.of fun i j ↦ (f (i, j) : ℝ), fun i j ↦ ⟨f (i, j), rfl⟩⟩
        invFun := fun M p ↦ Classical.choose (M.property p.1 p.2)
        map_add' := fun _ _ ↦ by ext i j; simp
        map_smul' := fun c f ↦ by
          apply Subtype.ext
          ext i j
          change ((c * f (i, j) : ℤ) : ℝ) = (c • Matrix.of fun i j ↦ (f (i, j) : ℝ)) i j
          rw [Matrix.smul_apply, zsmul_eq_mul, Int.cast_mul]
          rfl
        left_inv := fun f ↦ by
          ext ⟨i, j⟩
          exact Int.cast_injective (α := ℝ) (Classical.choose_spec
            (show ∃ z : ℤ, (f (i, j) : ℝ) = z from ⟨f (i, j), rfl⟩)).symm
        right_inv := fun M ↦ by
          ext i j
          exact (Classical.choose_spec (M.property i j)).symm }
    exact Module.Finite.equiv e
  span_order := fun M hM ↦ by
    choose q hq using hM
    let n : ℕ := ∏ p : Fin 2 × Fin 2, (q p.1 p.2).den
    have hn_pos : 0 < n := Finset.prod_pos fun p _ ↦ (q p.1 p.2).pos
    refine ⟨n, hn_pos, fun i j ↦ ?_⟩
    have hdvd : (q i j).den ∣ n := Finset.dvd_prod_of_mem
      (fun p : Fin 2 × Fin 2 ↦ (q p.1 p.2).den) (Finset.mem_univ (i, j))
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨(q i j).num * (k : ℤ), ?_⟩
    simp only [Matrix.smul_apply, smul_eq_mul, hq i j, hk, Nat.cast_mul]
    rw [show ((q i j : ℚ) : ℝ) = ((q i j).num : ℝ) / ((q i j).den : ℝ) by
      exact_mod_cast (Rat.num_div_den (q i j)).symm]
    have hden : ((q i j).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q i j).den_nz
    push_cast
    field_simp [hden]

/-- The unit subgroup of `modularQuaternionOrder` equals `psl2zToPSL2R.range`. -/
theorem modularQuaternionOrder_unitSubgroup :
    modularQuaternionOrder.unitSubgroup = psl2zToPSL2R.range := by
  rw [← TauCeti.range_sl2zToPSL2R_eq_range_psl2zToPSL2R]
  ext g
  rw [modularQuaternionOrder.mem_unitSubgroup_iff, MonoidHom.mem_range]
  constructor
  · rintro ⟨A, rfl, hA, _⟩
    choose z hz using hA
    have hdet : (Matrix.of z).det = 1 := by
      apply Int.cast_injective (α := ℝ)
      rw [Int.cast_det, Int.cast_one]
      have hm : (Matrix.of z).map (Int.cast : ℤ → ℝ) = (A : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext i j; exact (hz i j).symm
      rw [hm]
      exact A.det_coe
    let B : SL(2, ℤ) := ⟨Matrix.of z, hdet⟩
    refine ⟨B, ?_⟩
    rw [sl2zToPSL2R_apply]
    congr 1
    ext i j
    rw [Matrix.SpecialLinearGroup.map_apply_coe]
    exact (hz i j).symm
  · rintro ⟨A, rfl⟩
    let M : SL(2, ℝ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) A
    refine ⟨M, (sl2zToPSL2R_apply A).symm, fun i j ↦ ⟨A i j, ?_⟩,
      fun i j ↦ ⟨(A⁻¹ : SL(2, ℤ)) i j, ?_⟩⟩
    · simp [M]
    · have hinv : M⁻¹ = Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) A⁻¹ :=
        (map_inv (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) A).symm
      rw [hinv, Matrix.SpecialLinearGroup.map_apply_coe]
      rfl

end PaperLib.Fuchsian
