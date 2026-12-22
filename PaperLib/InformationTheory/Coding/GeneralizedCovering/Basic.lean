module

public import PaperLib.InformationTheory.Coding.GeneralizedCovering.PlotkinSum
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.InformationTheory.Coding.DirectSum

import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance
import TauCeti.InformationTheory.Coding.GeneratorParityCheck
import TauCeti.InformationTheory.Coding.InformationSet

/-!
# Joint `t`-Metrics, Generalized Covering Radii, and Scalar Extensions of Linear Codes

This module develops joint `t`-supports, `t`-weights, `t`-metrics, and `t`-balls on `t × ι`
matrices, the `t`-th generalized covering radius `R_t(C)` of a code `C ≤ ι → A`, its parity-check
column-span and degree-`t` scalar-extension characterizations, structural bounds under direct sums
and Plotkin sums, and the generalized sphere-covering bound:
1. **Joint `t`-support, `t`-weight, `t`-metric, and `t`-balls**: `CodingTheory.jointSupport`,
   `CodingTheory.jointWeight`, `CodingTheory.jointDist`, and `CodingTheory.jointBall` on
   `Matrix (Fin t) ι A`, identified with columnwise Hamming weight and Hamming distance on
   `ι → Fin t → A`, yielding metric axioms, translation invariance, coordinate-sum additivity,
   rowwise subadditivity, and the exact volume formula
   `(jointBall V r).card = hammingBallVolume (|A| ^ t) |ι| r`.
2. **Codeword matrix powers and generalized covering radii**: `CodingTheory.codeMatrixPow C t`
   (`C^t`) and `CodingTheory.generalizedCoveringRadius C t` (`R_t(C)`), together with ball-covering
   and pointwise characterizations, boundary evaluations at `t = 0`, `t = 1`, `C = ⊤`, and `C = ⊥`,
   and coordinate-reindexing invariance.
3. **Parity-check column-span characterization**: for a full-row-rank parity-check matrix `H` of
   `C ≤ ι → F`, `R_t(C)` is the smallest `r ≤ |ι|` such that every `t`-tuple of syndromes in
   `ρ → F` lies in the `F`-span of `r` columns of `H`.
4. **Scalar extension `C_E`**: `CodingTheory.scalarExtend E C` preserves generator matrices,
   parity-check matrices, Euclidean duals, Plotkin sums, dimension, and minimum Hamming distance
   for every field extension `E / F`, satisfies `R_t(C) = coveringRadius (C_E)` whenever
   `[E : F] = t`, and every finite field admits a degree-`t` finite field extension for `1 ≤ t`.
5. **Subadditivity, structural operations, sphere-covering bound, and concrete `t = 2` witnesses**:
   subadditivity and monotonicity in `t`, antitonicity in `C`, the codimension bound `n - k`,
   exact direct-sum additivity, Plotkin-sum subadditivity, the `q^{t(n - k)} ≤ V_{q^t, n, R_t(C)}`
   and logarithmic sphere-covering bounds, and exact `t = 2` evaluations on `Fin 3 → ZMod 2`.

## Main declarations
* `CodingTheory.jointSupport`, `CodingTheory.jointSupport_def`, `CodingTheory.mem_jointSupport`,
  `CodingTheory.jointWeight`, `CodingTheory.jointWeight_def`, `CodingTheory.jointDist`,
  `CodingTheory.jointDist_def`, `CodingTheory.jointBall`, `CodingTheory.jointBall_def`,
  `CodingTheory.mem_jointBall`, `CodingTheory.card_jointBall`.
* `CodingTheory.jointDist_self`, `CodingTheory.jointDist_comm`, `CodingTheory.jointDist_triangle`,
  `CodingTheory.jointDist_eq_zero`, `CodingTheory.jointDist_add_left`,
  `CodingTheory.jointDist_add_right`, `CodingTheory.jointDist_sub_eq`,
  `CodingTheory.jointDist_eq_jointWeight_sub`, `CodingTheory.jointWeight_sum`,
  `CodingTheory.jointDist_sum`, `CodingTheory.jointWeight_le_sum_row_hammingNorm`,
  `CodingTheory.jointDist_le_sum_row_hammingDist`.
* `CodingTheory.codeMatrixPow`, `CodingTheory.mem_codeMatrixPow_iff`,
  `CodingTheory.natCard_codeMatrixPow`, `CodingTheory.generalizedCoveringRadius`,
  `CodingTheory.generalizedCoveringRadius_def`, `CodingTheory.generalizedCoveringRadius_le_iff`,
  `CodingTheory.generalizedCoveringRadius_le_iff_iUnion_eq_univ`,
  `CodingTheory.exists_mem_codeMatrixPow_jointDist_le`,
  `CodingTheory.generalizedCoveringRadius_zero`, `CodingTheory.generalizedCoveringRadius_one`,
  `CodingTheory.generalizedCoveringRadius_top`, `CodingTheory.generalizedCoveringRadius_bot`,
  `CodingTheory.generalizedCoveringRadius_reindex`.
* `TauCeti.LinearCode.IsParityCheckMatrix.generalizedCoveringRadius_le_iff_card_le`,
  `TauCeti.LinearCode.IsParityCheckMatrix.generalizedCoveringRadius_le_iff`,
  `TauCeti.LinearCode.IsParityCheckMatrix.generalizedCoveringRadius_eq_sInf`.
* `CodingTheory.scalarExtend`, `CodingTheory.isGeneratorMatrix_scalarExtend`,
  `CodingTheory.isParityCheckMatrix_scalarExtend`,
  `CodingTheory.scalarExtend_euclideanDual`, `CodingTheory.scalarExtend_plotkinSum`,
  `CodingTheory.finrank_scalarExtend`, `CodingTheory.hammingMinDist_scalarExtend`,
  `CodingTheory.generalizedCoveringRadius_eq_coveringRadius_scalarExtend`,
  `CodingTheory.exists_finiteField_extension`.
* `CodingTheory.generalizedCoveringRadius_add_le`,
  `CodingTheory.generalizedCoveringRadius_le_mul_one`,
  `CodingTheory.generalizedCoveringRadius_mono_right`,
  `CodingTheory.generalizedCoveringRadius_anti_left`,
  `CodingTheory.generalizedCoveringRadius_le_card_sub_finrank`,
  `CodingTheory.generalizedCoveringRadius_directSum`,
  `CodingTheory.generalizedCoveringRadius_plotkinSum_le`,
  `CodingTheory.pow_le_hammingBallVolume_generalizedCoveringRadius`,
  `CodingTheory.sub_finrank_le_logb_hammingBallVolume_generalizedCoveringRadius`,
  `CodingTheory.generalizedCoveringRadius_repetitionCode_fin_three_zmod_two`,
  `CodingTheory.generalizedCoveringRadius_singleParityCheckCode_fin_three_zmod_two`.

## References

* Dor Elimelech, Hengjia Wei, Moshe Schwartz, *On the Generalized Covering Radii of Reed-Muller
  Codes*, arXiv:2107.09902 (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset Function Matrix Polynomial Set

namespace CodingTheory

open PaperLib.CodingTheory PaperLib.Submodule TauCeti

/-! ### Joint `t`-support, `t`-weight, `t`-metric, and `t`-balls -/

section JointMetric
variable {t : ℕ} {ι κ A : Type*}

section SupportAndWeight
variable [Fintype ι] [Zero A] [DecidableEq A]

/-- The joint `t`-support $\mathrm{supp}^{(t)}(V) = \{i \in \iota : \exists a, V_{a, i} \neq 0\}$
of a `t × ι` matrix `V : Matrix (Fin t) ι A`. -/
def jointSupport (V : Matrix (Fin t) ι A) : Finset ι :=
  Finset.univ.filter fun i ↦ ∃ a : Fin t, V a i ≠ 0

/-- Definitional expansion of `CodingTheory.jointSupport`. -/
theorem jointSupport_def (V : Matrix (Fin t) ι A) :
    jointSupport V = Finset.univ.filter fun i ↦ ∃ a : Fin t, V a i ≠ 0 := by rfl

@[simp, grind =]
theorem mem_jointSupport {V : Matrix (Fin t) ι A} {i : ι} :
    i ∈ jointSupport V ↔ ∃ a : Fin t, V a i ≠ 0 := Finset.mem_filter_univ i

/-- Row-union representation of `CodingTheory.jointSupport` when `[DecidableEq ι]`. -/
theorem jointSupport_eq_biUnion [DecidableEq ι] (V : Matrix (Fin t) ι A) :
    jointSupport V = Finset.univ.biUnion fun a : Fin t ↦ Finset.univ.filter fun i ↦ V a i ≠ 0 := by
  ext i; simp

@[simp]
theorem jointSupport_zero : jointSupport (0 : Matrix (Fin t) ι A) = ∅ := by ext i; simp

/-- The joint `t`-weight $\mathrm{wt}^{(t)}(V) = |\mathrm{supp}^{(t)}(V)|$ of `V`. -/
def jointWeight (V : Matrix (Fin t) ι A) : ℕ := (jointSupport V).card

/-- Definitional expansion of `CodingTheory.jointWeight`. -/
theorem jointWeight_def (V : Matrix (Fin t) ι A) : jointWeight V = (jointSupport V).card := by rfl

/-- Viewing the columns of `V` as vectors in `Fin t → A` identifies `jointWeight V` with the
ordinary Hamming weight `hammingNorm V.col`. -/
theorem jointWeight_eq_hammingNorm_col (V : Matrix (Fin t) ι A) :
    jointWeight V = hammingNorm V.col := by
  unfold hammingNorm
  rw [jointWeight_def, jointSupport_def]
  congr 1; ext i; simp [Function.ne_iff, Matrix.col_apply]

@[simp]
theorem jointWeight_zero : jointWeight (0 : Matrix (Fin t) ι A) = 0 := by
  rw [jointWeight_def, jointSupport_zero, Finset.card_empty]

@[simp, grind =]
theorem jointWeight_eq_zero {V : Matrix (Fin t) ι A} : jointWeight V = 0 ↔ V = 0 := by
  rw [jointWeight_eq_hammingNorm_col, hammingNorm_eq_zero]
  exact ⟨fun h ↦ Matrix.ext fun a i ↦ congrFun (congrFun h i) a, fun h ↦ h ▸ rfl⟩

/-- The joint `t`-weight of a `t × ι` matrix is bounded by `Fintype.card ι`. -/
theorem jointWeight_le_card (V : Matrix (Fin t) ι A) : jointWeight V ≤ Fintype.card ι := by
  rw [jointWeight_eq_hammingNorm_col]; exact hammingNorm_le_card_fintype

/-- Rowwise subadditivity of `jointWeight`: the joint `t`-weight of `V` is at most the sum of the
Hamming weights of its rows. -/
theorem jointWeight_le_sum_row_hammingNorm (V : Matrix (Fin t) ι A) :
    jointWeight V ≤ ∑ a : Fin t, hammingNorm (V a) := by
  classical rw [jointWeight_def, jointSupport_eq_biUnion]; exact Finset.card_biUnion_le

/-- Coordinate-block additivity of `jointWeight` on `Matrix.fromCols V₁ V₂`. -/
@[simp]
theorem jointWeight_fromCols [Fintype κ] (V₁ : Matrix (Fin t) ι A) (V₂ : Matrix (Fin t) κ A) :
    jointWeight (Matrix.fromCols V₁ V₂) = jointWeight V₁ + jointWeight V₂ := by
  have hcol : (Matrix.fromCols V₁ V₂).col = Sum.elim V₁.col V₂.col := by funext x a; cases x <;> rfl
  rw [jointWeight_eq_hammingNorm_col, hcol, hammingNorm_sumElim, ← jointWeight_eq_hammingNorm_col,
    ← jointWeight_eq_hammingNorm_col]

/-- Coordinate `Sum` additivity of `jointWeight` splitting `ι ⊕ κ` into left and right blocks. -/
theorem jointWeight_sum [Fintype κ] (V : Matrix (Fin t) (ι ⊕ κ) A) :
    jointWeight V =
      jointWeight (V.submatrix id Sum.inl) + jointWeight (V.submatrix id Sum.inr) := by
  have hcol : Matrix.fromCols (V.submatrix id Sum.inl) (V.submatrix id Sum.inr) = V := by
    ext a x; cases x <;> rfl
  rw [← jointWeight_fromCols, hcol]

end SupportAndWeight

section AddGroupWeight
variable [Fintype ι] [AddGroup A] [DecidableEq A]

@[simp]
theorem jointSupport_neg (V : Matrix (Fin t) ι A) : jointSupport (-V) = jointSupport V := by
  ext i; simp

@[simp]
theorem jointWeight_neg (V : Matrix (Fin t) ι A) : jointWeight (-V) = jointWeight V := by
  rw [jointWeight_def, jointSupport_neg, ← jointWeight_def]

/-- Subadditivity of `jointSupport` under matrix addition. -/
theorem jointSupport_add_subset [DecidableEq ι] (V U : Matrix (Fin t) ι A) :
    jointSupport (V + U) ⊆ jointSupport V ∪ jointSupport U := fun i hi ↦ by
  obtain ⟨a, ha⟩ := mem_jointSupport.mp hi
  rw [Finset.mem_union, mem_jointSupport, mem_jointSupport]
  by_contra hnot; push Not at hnot; exact ha (by simp [hnot.1 a, hnot.2 a])

/-- Subadditivity of `jointWeight` under matrix addition. -/
theorem jointWeight_add_le (V U : Matrix (Fin t) ι A) :
    jointWeight (V + U) ≤ jointWeight V + jointWeight U := by
  classical
  exact (Finset.card_le_card (jointSupport_add_subset V U)).trans (Finset.card_union_le _ _)

end AddGroupWeight

section DistAndBall
variable [Fintype ι] [DecidableEq A]

/-- The joint `t`-metric $d^{(t)}(V, U) = |\{i \in \iota : \exists a, V_{a, i} \neq U_{a, i}\}|$
on `Matrix (Fin t) ι A`. -/
def jointDist (V U : Matrix (Fin t) ι A) : ℕ :=
  (Finset.univ.filter fun i ↦ ∃ a : Fin t, V a i ≠ U a i).card

/-- Definitional expansion of `CodingTheory.jointDist`. -/
theorem jointDist_def (V U : Matrix (Fin t) ι A) :
    jointDist V U = (Finset.univ.filter fun i ↦ ∃ a : Fin t, V a i ≠ U a i).card := by rfl

/-- Viewing columns as vectors in `Fin t → A` identifies `jointDist V U` with
`hammingDist V.col U.col`. -/
theorem jointDist_eq_hammingDist_col (V U : Matrix (Fin t) ι A) :
    jointDist V U = hammingDist V.col U.col := by
  unfold hammingDist
  rw [jointDist_def]
  congr 1; ext i; simp [Function.ne_iff, Matrix.col_apply]

@[simp, grind =]
theorem jointDist_self (V : Matrix (Fin t) ι A) : jointDist V V = 0 := by
  rw [jointDist_eq_hammingDist_col, hammingDist_self]

/-- Symmetry of the joint `t`-metric `jointDist`. -/
theorem jointDist_comm (V U : Matrix (Fin t) ι A) : jointDist V U = jointDist U V := by
  rw [jointDist_eq_hammingDist_col, jointDist_eq_hammingDist_col, hammingDist_comm]

/-- Triangle inequality for the joint `t`-metric `jointDist`. -/
theorem jointDist_triangle (V U W : Matrix (Fin t) ι A) :
    jointDist V W ≤ jointDist V U + jointDist U W := by
  rw [jointDist_eq_hammingDist_col, jointDist_eq_hammingDist_col, jointDist_eq_hammingDist_col]
  exact hammingDist_triangle _ _ _

@[simp, grind =]
theorem jointDist_eq_zero {V U : Matrix (Fin t) ι A} : jointDist V U = 0 ↔ V = U := by
  rw [jointDist_eq_hammingDist_col, hammingDist_eq_zero]
  exact ⟨fun h ↦ Matrix.ext fun a i ↦ congrFun (congrFun h i) a, fun h ↦ h ▸ rfl⟩

/-- The joint `t`-distance never exceeds the coordinate length `Fintype.card ι`. -/
theorem jointDist_le_card (V U : Matrix (Fin t) ι A) : jointDist V U ≤ Fintype.card ι := by
  rw [jointDist_eq_hammingDist_col]; exact hammingDist_le_card_fintype

/-- Relabelling columns along an equivalence `e : κ ≃ ι` preserves `jointDist`. -/
@[simp]
theorem jointDist_submatrix_equiv [Fintype κ] (V U : Matrix (Fin t) ι A) (e : κ ≃ ι) :
    jointDist (V.submatrix id e) (U.submatrix id e) = jointDist V U := by
  rw [jointDist_eq_hammingDist_col, jointDist_eq_hammingDist_col]
  exact Equiv.hammingDist_comp e V.col U.col

/-- Rowwise subadditivity of `jointDist`: the joint `t`-distance between `V` and `U` is at most the
sum of the Hamming distances between their corresponding rows. -/
theorem jointDist_le_sum_row_hammingDist (V U : Matrix (Fin t) ι A) :
    jointDist V U ≤ ∑ a : Fin t, hammingDist (V a) (U a) := by
  classical
  have hbi : (Finset.univ.filter fun i ↦ ∃ a : Fin t, V a i ≠ U a i) =
      Finset.univ.biUnion fun a : Fin t ↦ Finset.univ.filter fun i ↦ V a i ≠ U a i := by ext i; simp
  rw [jointDist_def, hbi]; exact Finset.card_biUnion_le

/-- Coordinate-block additivity of `jointDist` on `Matrix.fromCols`. -/
@[simp]
theorem jointDist_fromCols [Fintype κ] (V₁ U₁ : Matrix (Fin t) ι A) (V₂ U₂ : Matrix (Fin t) κ A) :
    jointDist (Matrix.fromCols V₁ V₂) (Matrix.fromCols U₁ U₂) =
      jointDist V₁ U₁ + jointDist V₂ U₂ := by
  have hcol (M₁ : Matrix (Fin t) ι A) (M₂ : Matrix (Fin t) κ A) :
      (Matrix.fromCols M₁ M₂).col = Sum.elim M₁.col M₂.col := by funext x a; cases x <;> rfl
  rw [jointDist_eq_hammingDist_col, hcol, hcol, hammingDist_sumElim,
    ← jointDist_eq_hammingDist_col, ← jointDist_eq_hammingDist_col]

/-- Coordinate `Sum` additivity of `jointDist` splitting `ι ⊕ κ` into left and right blocks. -/
theorem jointDist_sum [Fintype κ] (V U : Matrix (Fin t) (ι ⊕ κ) A) :
    jointDist V U =
      jointDist (V.submatrix id Sum.inl) (U.submatrix id Sum.inl) +
        jointDist (V.submatrix id Sum.inr) (U.submatrix id Sum.inr) := by
  have hV : Matrix.fromCols (V.submatrix id Sum.inl) (V.submatrix id Sum.inr) = V := by
    ext a x; cases x <;> rfl
  have hU : Matrix.fromCols (U.submatrix id Sum.inl) (U.submatrix id Sum.inr) = U := by
    ext a x; cases x <;> rfl
  rw [← jointDist_fromCols, hV, hU]

@[simp]
theorem jointDist_zero_right [Zero A] (V : Matrix (Fin t) ι A) : jointDist V 0 = jointWeight V := by
  rw [jointDist_eq_hammingDist_col, jointWeight_eq_hammingNorm_col]
  exact hammingDist_zero_right V.col

@[simp]
theorem jointDist_zero_left [Zero A] (V : Matrix (Fin t) ι A) : jointDist 0 V = jointWeight V := by
  rw [jointDist_comm, jointDist_zero_right]

/-- Over an additive group alphabet, `jointDist V U` equals `jointWeight (V - U)`. -/
theorem jointDist_eq_jointWeight_sub [AddGroup A] (V U : Matrix (Fin t) ι A) :
    jointDist V U = jointWeight (V - U) := by
  rw [jointDist_eq_hammingDist_col, jointWeight_eq_hammingNorm_col]
  exact hammingDist_eq_hammingNorm_sub V.col U.col

/-- Left translation invariance of `jointDist`. -/
@[simp]
theorem jointDist_add_left [AddGroup A] (W V U : Matrix (Fin t) ι A) :
    jointDist (W + V) (W + U) = jointDist V U := by rw [jointDist_def, jointDist_def]; simp

/-- Right translation invariance of `jointDist`. -/
@[simp]
theorem jointDist_add_right [AddGroup A] (V U W : Matrix (Fin t) ι A) :
    jointDist (V + W) (U + W) = jointDist V U := by rw [jointDist_def, jointDist_def]; simp

/-- Right subtraction invariance of `jointDist`. -/
@[simp]
theorem jointDist_sub_eq [AddGroup A] (V U W : Matrix (Fin t) ι A) :
    jointDist (V - W) (U - W) = jointDist V U := by
  rw [sub_eq_add_neg, sub_eq_add_neg, jointDist_add_right]

/-- Closed joint `t`-ball $B_r^{(t)}(V) = \{U \in A^{t \times \iota} : d^{(t)}(V, U) \le r\}$
of radius `r` centered at `V : Matrix (Fin t) ι A`. -/
noncomputable def jointBall [Fintype A] (V : Matrix (Fin t) ι A) (r : ℕ) :
    Finset (Matrix (Fin t) ι A) := by
  classical exact Finset.univ.filter fun U ↦ jointDist V U ≤ r

/-- Definitional expansion of `CodingTheory.jointBall`. -/
theorem jointBall_def [Fintype A] [DecidableEq ι] (V : Matrix (Fin t) ι A) (r : ℕ) :
    jointBall V r = Finset.univ.filter fun U ↦ jointDist V U ≤ r := by
  ext U; unfold jointBall; simp

@[simp, grind =]
theorem mem_jointBall [Fintype A] {V U : Matrix (Fin t) ι A} {r : ℕ} :
    U ∈ jointBall V r ↔ jointDist V U ≤ r := by classical rw [jointBall_def]; simp

/-- Every `t × ι` matrix lies in every closed `t`-ball centered at itself. -/
theorem self_mem_jointBall [Fintype A] (V : Matrix (Fin t) ι A) (r : ℕ) : V ∈ jointBall V r := by
  simp

@[simp]
theorem jointBall_zero [Fintype A] (V : Matrix (Fin t) ι A) : jointBall V 0 = {V} := by
  ext U; simp [jointDist_comm V U]

/-- Monotonicity of `jointBall V r` in the radius `r`. -/
theorem jointBall_mono [Fintype A] (V : Matrix (Fin t) ι A) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    jointBall V r₁ ⊆ jointBall V r₂ := fun _ hU ↦
  mem_jointBall.mpr ((mem_jointBall.mp hU).trans hr)

/-- **Volume of a joint `t`-ball**: every closed `t`-ball of radius `r` in `Matrix (Fin t) ι A` has
exact cardinality `hammingBallVolume (Fintype.card A ^ t) (Fintype.card ι) r`. -/
@[simp]
theorem card_jointBall [Fintype A] (V : Matrix (Fin t) ι A) (r : ℕ) :
    (jointBall V r).card = hammingBallVolume (Fintype.card A ^ t) (Fintype.card ι) r := by
  let e : Matrix (Fin t) ι A ≃ (ι → Fin t → A) :=
    ⟨Matrix.col, fun W ↦ Matrix.of fun a i ↦ W i a, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hbij : (jointBall V r).card = (hammingBall (e V) r).card :=
    Finset.card_equiv e fun U ↦ by
      rw [mem_jointBall, mem_hammingBall, jointDist_eq_hammingDist_col]; rfl
  rw [hbij, card_hammingBall, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

end DistAndBall
end JointMetric

/-! ### Codeword matrix powers `C^t` and generalized covering radii `R_t(C)` -/

section CodeMatrixPowAndCovering

section Semiring
variable {R A ι κ : Type*} [Semiring R] [AddCommMonoid A] [Module R A]

/-- The `R`-submodule $C^t \le A^{t \times \iota}$ of `t × ι` matrices whose rows all belong to
`C : Submodule R (ι → A)`. -/
def codeMatrixPow (C : Submodule R (ι → A)) (t : ℕ) : Submodule R (Matrix (Fin t) ι A) where
  carrier := {V | ∀ a : Fin t, V a ∈ C}
  zero_mem' _ := C.zero_mem
  add_mem' hV hU a := C.add_mem (hV a) (hU a)
  smul_mem' r _ hV a := C.smul_mem r (hV a)

/-- Definitional expansion of the carrier of `CodingTheory.codeMatrixPow`. -/
theorem codeMatrixPow_def (C : Submodule R (ι → A)) (t : ℕ) :
    (codeMatrixPow C t : Set (Matrix (Fin t) ι A)) = {V | ∀ a : Fin t, V a ∈ C} := by rfl

@[simp, grind =]
theorem mem_codeMatrixPow_iff {C : Submodule R (ι → A)} {t : ℕ} {V : Matrix (Fin t) ι A} :
    V ∈ codeMatrixPow C t ↔ ∀ a : Fin t, V a ∈ C := by rfl

/-- Monotonicity of `codeMatrixPow C t` in the code `C`. -/
theorem codeMatrixPow_mono {C₁ C₂ : Submodule R (ι → A)} (h : C₁ ≤ C₂) (t : ℕ) :
    codeMatrixPow C₁ t ≤ codeMatrixPow C₂ t := fun _ hV a ↦ h (hV a)

/-- Linear equivalence identifying `codeMatrixPow C t` with `Fin t → C`. -/
def codeMatrixPowEquivPi (C : Submodule R (ι → A)) (t : ℕ) :
    codeMatrixPow C t ≃ₗ[R] (Fin t → C) where
  toFun V a := ⟨V.val a, V.property a⟩
  invFun f := ⟨Matrix.of fun a ↦ (f a).val, fun a ↦ (f a).property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The cardinality of `codeMatrixPow C t` is `Nat.card C ^ t`. -/
@[simp↓]
theorem natCard_codeMatrixPow (C : Submodule R (ι → A)) (t : ℕ) :
    Nat.card (codeMatrixPow C t) = Nat.card C ^ t := by
  rw [Nat.card_congr (codeMatrixPowEquivPi C t).toEquiv, Nat.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

section GeneralizedCoveringRadius
variable [Fintype ι] [Fintype A] [DecidableEq A]

/-- The `t`-th generalized covering radius
$R_t(C) = \min\{r \in \mathbb{N} : \bigcup_{W \in C^t} B_r^{(t)}(W) = A^{t \times \iota}\}$
of a code `C : Submodule R (ι → A)`. -/
noncomputable def generalizedCoveringRadius (C : Submodule R (ι → A)) (t : ℕ) : ℕ :=
  sInf {r : ℕ | (⋃ W ∈ codeMatrixPow C t, (jointBall W r : Set (Matrix (Fin t) ι A))) = Set.univ}

/-- Definitional expansion of `CodingTheory.generalizedCoveringRadius`. -/
theorem generalizedCoveringRadius_def (C : Submodule R (ι → A)) (t : ℕ) :
    generalizedCoveringRadius C t =
      sInf {r : ℕ |
        (⋃ W ∈ codeMatrixPow C t, (jointBall W r : Set (Matrix (Fin t) ι A))) = Set.univ} := by
  rfl

private lemma card_mem_generalizedCoveringSet (C : Submodule R (ι → A)) (t : ℕ) :
    (⋃ W ∈ codeMatrixPow C t,
      (jointBall W (Fintype.card ι) : Set (Matrix (Fin t) ι A))) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun V ↦
    Set.mem_biUnion (codeMatrixPow C t).zero_mem (mem_jointBall.mpr (jointDist_le_card 0 V))

/-- Ball-union characterization of `generalizedCoveringRadius C t ≤ r`. -/
theorem generalizedCoveringRadius_le_iff_iUnion_eq_univ (C : Submodule R (ι → A)) (t : ℕ)
    {r : ℕ} :
    generalizedCoveringRadius C t ≤ r ↔
      (⋃ W ∈ codeMatrixPow C t, (jointBall W r : Set (Matrix (Fin t) ι A))) = Set.univ := by
  let S : Set ℕ :=
    {r | (⋃ W ∈ codeMatrixPow C t, (jointBall W r : Set (Matrix (Fin t) ι A))) = Set.univ}
  rw [generalizedCoveringRadius_def]
  change sInf S ≤ r ↔ r ∈ S
  refine ⟨fun h ↦ ?_, fun h ↦ Nat.sInf_le h⟩
  have hmem : sInf S ∈ S := Nat.sInf_mem ⟨Fintype.card ι, card_mem_generalizedCoveringSet C t⟩
  dsimp only [S] at hmem ⊢
  rw [Set.mem_ofPred_eq, Set.eq_univ_iff_forall] at hmem ⊢
  intro V
  obtain ⟨W, hW, hV⟩ := Set.mem_iUnion₂.mp (hmem V)
  exact Set.mem_biUnion hW (jointBall_mono W h hV)

/-- Pointwise characterization of `generalizedCoveringRadius C t ≤ r`: every `t × ι` matrix `V`
admits a codeword matrix `W ∈ codeMatrixPow C t` within joint `t`-distance at most `r`. -/
theorem generalizedCoveringRadius_le_iff (C : Submodule R (ι → A)) (t : ℕ) {r : ℕ} :
    generalizedCoveringRadius C t ≤ r ↔
      ∀ V : Matrix (Fin t) ι A, ∃ W ∈ codeMatrixPow C t, jointDist V W ≤ r := by
  rw [generalizedCoveringRadius_le_iff_iUnion_eq_univ, Set.eq_univ_iff_forall]
  exact forall_congr' fun V ↦ by simp [jointDist_comm]

/-- Every `t × ι` matrix `V` admits `W ∈ codeMatrixPow C t` at joint `t`-distance at most
`generalizedCoveringRadius C t`. -/
theorem exists_mem_codeMatrixPow_jointDist_le (C : Submodule R (ι → A)) (t : ℕ)
    (V : Matrix (Fin t) ι A) :
    ∃ W ∈ codeMatrixPow C t, jointDist V W ≤ generalizedCoveringRadius C t :=
  (generalizedCoveringRadius_le_iff C t).mp le_rfl V

/-- Dual extremal witness: some `V : Matrix (Fin t) ι A` has joint `t`-distance at least
`generalizedCoveringRadius C t` to every `W ∈ codeMatrixPow C t`. -/
theorem exists_forall_mem_codeMatrixPow_le_jointDist (C : Submodule R (ι → A)) (t : ℕ) :
    ∃ V : Matrix (Fin t) ι A,
      ∀ W ∈ codeMatrixPow C t, generalizedCoveringRadius C t ≤ jointDist V W := by
  rcases Nat.eq_zero_or_pos (generalizedCoveringRadius C t) with h0 | hpos
  · exact ⟨0, fun _ _ ↦ by omega⟩
  · have hnot : ¬ generalizedCoveringRadius C t ≤ generalizedCoveringRadius C t - 1 := by omega
    rw [generalizedCoveringRadius_le_iff] at hnot; push Not at hnot
    obtain ⟨V, hV⟩ := hnot
    exact ⟨V, fun W hW ↦ by have := hV W hW; omega⟩

/-- The `t`-th generalized covering radius never exceeds the coordinate length `Fintype.card ι`. -/
theorem generalizedCoveringRadius_le_card (C : Submodule R (ι → A)) (t : ℕ) :
    generalizedCoveringRadius C t ≤ Fintype.card ι :=
  (generalizedCoveringRadius_le_iff_iUnion_eq_univ C t).mpr (card_mem_generalizedCoveringSet C t)

@[simp]
theorem generalizedCoveringRadius_zero (C : Submodule R (ι → A)) :
    generalizedCoveringRadius C 0 = 0 :=
  Nat.eq_zero_of_le_zero ((generalizedCoveringRadius_le_iff C 0).mpr fun V ↦
    ⟨0, (codeMatrixPow C 0).zero_mem, by rw [Subsingleton.elim V 0]; simp⟩)

/-- At `t = 1`, `generalizedCoveringRadius` equals the ordinary `TauCeti.coveringRadius`. -/
@[simp]
theorem generalizedCoveringRadius_one (C : Submodule R (ι → A)) :
    generalizedCoveringRadius C 1 = coveringRadius (C : Set (ι → A)) := by
  have hne : (C : Set (ι → A)).Nonempty := ⟨0, C.zero_mem⟩
  apply le_antisymm
  · rw [generalizedCoveringRadius_le_iff]; intro V
    obtain ⟨c, hc, hball⟩ := (coveringRadius_le_iff hne).mp le_rfl (V 0)
    refine ⟨Matrix.of fun _ ↦ c, fun _ ↦ hc, ?_⟩
    have hd : jointDist V (Matrix.of fun _ : Fin 1 ↦ c) = hammingDist (V 0) c := by
      unfold hammingDist; rw [jointDist_def]; congr 1
    rw [hd, hammingDist_comm]; exact mem_hammingBall.mp hball
  · rw [coveringRadius_le_iff hne]; intro y
    obtain ⟨W, hW, hdist⟩ :=
      exists_mem_codeMatrixPow_jointDist_le C 1 (Matrix.of fun _ : Fin 1 ↦ y)
    refine ⟨W 0, hW 0, mem_hammingBall.mpr ?_⟩
    have hd : jointDist (Matrix.of fun _ : Fin 1 ↦ y) W = hammingDist y (W 0) := by
      unfold hammingDist; rw [jointDist_def]; congr 1
    rw [hammingDist_comm, ← hd]; exact hdist

@[simp]
theorem generalizedCoveringRadius_top (t : ℕ) :
    generalizedCoveringRadius (⊤ : Submodule R (ι → A)) t = 0 :=
  Nat.eq_zero_of_le_zero ((generalizedCoveringRadius_le_iff _ t).mpr fun V ↦
    ⟨V, fun _ ↦ Submodule.mem_top, by simp⟩)

/-- For `1 ≤ t` over a nontrivial alphabet, the zero code `⊥` has generalized covering radius
`Fintype.card ι`. -/
theorem generalizedCoveringRadius_bot [Nontrivial A] {t : ℕ} (ht : 1 ≤ t) :
    generalizedCoveringRadius (⊥ : Submodule R (ι → A)) t = Fintype.card ι := by
  refine le_antisymm (generalizedCoveringRadius_le_card _ t) ?_
  obtain ⟨a₀, ha₀⟩ := exists_ne (0 : A)
  let V : Matrix (Fin t) ι A := Matrix.of fun _ _ ↦ a₀
  obtain ⟨W, hW, hdist⟩ := exists_mem_codeMatrixPow_jointDist_le (⊥ : Submodule R (ι → A)) t V
  have hW0 : W = 0 := Matrix.ext fun a i ↦ congrFun ((Submodule.mem_bot R).mp (hW a)) i
  rw [hW0, jointDist_zero_right] at hdist
  have huniv : jointSupport V = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun _ ↦ mem_jointSupport.mpr ⟨⟨0, ht⟩, ha₀⟩
  rw [jointWeight_def, huniv, Finset.card_univ] at hdist
  omega

/-! ### Subadditivity, monotonicity, and direct sums for `generalizedCoveringRadius` -/

/-- **Subadditivity in `t`**: `R_{t₁ + t₂}(C) ≤ R_{t₁}(C) + R_{t₂}(C)` for all `t₁, t₂ : ℕ`. -/
theorem generalizedCoveringRadius_add_le (C : Submodule R (ι → A)) (t₁ t₂ : ℕ) :
    generalizedCoveringRadius C (t₁ + t₂) ≤
      generalizedCoveringRadius C t₁ + generalizedCoveringRadius C t₂ := by
  classical
  rw [generalizedCoveringRadius_le_iff]; intro V
  let V₁ : Matrix (Fin t₁) ι A := Matrix.of fun a ↦ V (Fin.castAdd t₂ a)
  let V₂ : Matrix (Fin t₂) ι A := Matrix.of fun b ↦ V (Fin.natAdd t₁ b)
  obtain ⟨W₁, hW₁, hd₁⟩ := exists_mem_codeMatrixPow_jointDist_le C t₁ V₁
  obtain ⟨W₂, hW₂, hd₂⟩ := exists_mem_codeMatrixPow_jointDist_le C t₂ V₂
  let W : Matrix (Fin (t₁ + t₂)) ι A :=
    Matrix.of fun s ↦ if hs : s.val < t₁ then W₁ ⟨s.val, hs⟩ else W₂ ⟨s.val - t₁, by omega⟩
  have hW : W ∈ codeMatrixPow C (t₁ + t₂) := fun s ↦ by
    change (if hs : s.val < t₁ then W₁ ⟨s.val, hs⟩ else W₂ ⟨s.val - t₁, _⟩) ∈ C
    split_ifs with hs
    · exact hW₁ ⟨s.val, hs⟩
    · exact hW₂ ⟨s.val - t₁, by omega⟩
  refine ⟨W, hW, ?_⟩
  have hsub : (Finset.univ.filter fun i ↦ ∃ s : Fin (t₁ + t₂), V s i ≠ W s i) ⊆
      (Finset.univ.filter fun i ↦ ∃ a : Fin t₁, V₁ a i ≠ W₁ a i) ∪
        (Finset.univ.filter fun i ↦ ∃ b : Fin t₂, V₂ b i ≠ W₂ b i) := fun i hi ↦ by
    obtain ⟨s, hs_ne⟩ := (Finset.mem_filter.mp hi).2
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hs : s.val < t₁
    · refine Or.inl ⟨Finset.mem_univ i, ⟨s.val, hs⟩, ?_⟩
      have hVs : V₁ ⟨s.val, hs⟩ i = V s i := by congr 2
      have hWs : W s i = W₁ ⟨s.val, hs⟩ i := by simp [W, hs]
      rwa [hVs, ← hWs]
    · refine Or.inr ⟨Finset.mem_univ i, ⟨s.val - t₁, by omega⟩, ?_⟩
      have hVs : V₂ ⟨s.val - t₁, by omega⟩ i = V s i := by
        change V (Fin.natAdd t₁ ⟨s.val - t₁, _⟩) i = V s i
        congr 2; ext; dsimp; omega
      have hWs : W s i = W₂ ⟨s.val - t₁, by omega⟩ i := by simp [W, hs]
      rwa [hVs, ← hWs]
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hd₁ hd₂))

/-- Linear upper bound `R_t(C) ≤ t * R_1(C)` in terms of the first covering radius. -/
theorem generalizedCoveringRadius_le_mul_one (C : Submodule R (ι → A)) (t : ℕ) :
    generalizedCoveringRadius C t ≤ t * generalizedCoveringRadius C 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    exact (generalizedCoveringRadius_add_le C t 1).trans
      ((Nat.add_le_add_right ih _).trans_eq (by ring))

/-- **Monotonicity in `t`**: `t₁ ≤ t₂` implies `R_{t₁}(C) ≤ R_{t₂}(C)`. -/
theorem generalizedCoveringRadius_mono_right (C : Submodule R (ι → A)) {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) :
    generalizedCoveringRadius C t₁ ≤ generalizedCoveringRadius C t₂ := by
  rw [generalizedCoveringRadius_le_iff]; intro V₁
  let V₂ : Matrix (Fin t₂) ι A := Matrix.of fun b ↦ if hb : b.val < t₁ then V₁ ⟨b.val, hb⟩ else 0
  obtain ⟨W₂, hW₂, hd₂⟩ := exists_mem_codeMatrixPow_jointDist_le C t₂ V₂
  let W₁ : Matrix (Fin t₁) ι A := Matrix.of fun a ↦ W₂ ⟨a.val, a.isLt.trans_le ht⟩
  refine ⟨W₁, fun a ↦ hW₂ ⟨a.val, a.isLt.trans_le ht⟩, ?_⟩
  have hsub : (Finset.univ.filter fun i ↦ ∃ a : Fin t₁, V₁ a i ≠ W₁ a i) ⊆
      Finset.univ.filter fun i ↦ ∃ b : Fin t₂, V₂ b i ≠ W₂ b i := fun i hi ↦ by
    obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨a.val, a.isLt.trans_le ht⟩, ?_⟩
    simpa [V₂, W₁, a.isLt] using ha
  exact (Finset.card_le_card hsub).trans hd₂

/-- **Antitonicity in the code**: `C₁ ≤ C₂` implies `R_t(C₂) ≤ R_t(C₁)`. -/
theorem generalizedCoveringRadius_anti_left {C₁ C₂ : Submodule R (ι → A)} (h : C₁ ≤ C₂)
    (t : ℕ) : generalizedCoveringRadius C₂ t ≤ generalizedCoveringRadius C₁ t :=
  (generalizedCoveringRadius_le_iff C₂ t).mpr fun V ↦
    let ⟨W, hW, hd⟩ := exists_mem_codeMatrixPow_jointDist_le C₁ t V
    ⟨W, codeMatrixPow_mono h t hW, hd⟩

/-- **Exact direct-sum additivity**: `R_t(C ⊕ D) = R_t(C) + R_t(D)`. -/
@[simp]
theorem generalizedCoveringRadius_directSum [Fintype κ] (C : Submodule R (ι → A))
    (D : Submodule R (κ → A)) (t : ℕ) :
    generalizedCoveringRadius (C.directSum D) t =
      generalizedCoveringRadius C t + generalizedCoveringRadius D t := by
  apply le_antisymm
  · rw [generalizedCoveringRadius_le_iff]; intro V
    obtain ⟨W₁, hW₁, hd₁⟩ := exists_mem_codeMatrixPow_jointDist_le C t (V.submatrix id Sum.inl)
    obtain ⟨W₂, hW₂, hd₂⟩ := exists_mem_codeMatrixPow_jointDist_le D t (V.submatrix id Sum.inr)
    refine ⟨Matrix.fromCols W₁ W₂, fun a ↦ Submodule.mem_directSum_iff.mpr ⟨hW₁ a, hW₂ a⟩, ?_⟩
    rw [jointDist_sum]; exact Nat.add_le_add hd₁ hd₂
  · obtain ⟨V₁, hV₁⟩ := exists_forall_mem_codeMatrixPow_le_jointDist C t
    obtain ⟨V₂, hV₂⟩ := exists_forall_mem_codeMatrixPow_le_jointDist D t
    obtain ⟨W, hW, hd⟩ :=
      exists_mem_codeMatrixPow_jointDist_le (C.directSum D) t (Matrix.fromCols V₁ V₂)
    have hW₁ : W.submatrix id Sum.inl ∈ codeMatrixPow C t := fun a ↦
      (Submodule.mem_directSum_iff.mp (hW a)).1
    have hW₂ : W.submatrix id Sum.inr ∈ codeMatrixPow D t := fun a ↦
      (Submodule.mem_directSum_iff.mp (hW a)).2
    have hsum : jointDist (Matrix.fromCols V₁ V₂) W =
        jointDist V₁ (W.submatrix id Sum.inl) + jointDist V₂ (W.submatrix id Sum.inr) := by
      rw [jointDist_sum]; rfl
    exact (Nat.add_le_add (hV₁ _ hW₁) (hV₂ _ hW₂)).trans (hsum ▸ hd)

end GeneralizedCoveringRadius
end Semiring

section PlotkinAndReindex

/-- **Plotkin-sum subadditivity for generalized covering radii**:
`R_t(C₁ ⊞_P C₂) ≤ R_t(C₁) + R_t(C₂)` for all `t : ℕ`. -/
theorem generalizedCoveringRadius_plotkinSum_le {R A ι : Type*} [Ring R] [AddCommGroup A]
    [Module R A] [Fintype ι] [Fintype A] [DecidableEq A] (C₁ C₂ : Submodule R (ι → A)) (t : ℕ) :
    generalizedCoveringRadius (plotkinSum C₁ C₂) t ≤
      generalizedCoveringRadius C₁ t + generalizedCoveringRadius C₂ t := by
  rw [generalizedCoveringRadius_le_iff]; intro Y
  let Y₁ : Matrix (Fin t) ι A := Y.submatrix id Sum.inl
  let Y₂ : Matrix (Fin t) ι A := Y.submatrix id Sum.inr
  obtain ⟨U, hU, hd₁⟩ := exists_mem_codeMatrixPow_jointDist_le C₁ t Y₁
  obtain ⟨V, hV, hd₂⟩ := exists_mem_codeMatrixPow_jointDist_le C₂ t (Y₂ - U)
  refine ⟨Matrix.fromCols U (U + V), fun a ↦ sumElim_mem_plotkinSum (hU a) (hV a), ?_⟩
  have hshift : jointDist Y₂ (U + V) = jointDist (Y₂ - U) V := by
    rw [jointDist_eq_jointWeight_sub, jointDist_eq_jointWeight_sub, sub_add_eq_sub_sub]
  rw [jointDist_sum]; change jointDist Y₁ U + jointDist Y₂ (U + V) ≤ _
  rw [hshift]; exact Nat.add_le_add hd₁ hd₂

/-- Relabelling coordinates along `e : κ ≃ ι` preserves `generalizedCoveringRadius`. -/
@[simp]
theorem generalizedCoveringRadius_reindex {F ι κ : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] [Fintype κ] (C : LinearCode F ι) (e : κ ≃ ι) (t : ℕ) :
    generalizedCoveringRadius (reindex C e) t = generalizedCoveringRadius C t := by
  apply le_antisymm
  · rw [generalizedCoveringRadius_le_iff]; intro V
    obtain ⟨W, hW, hd⟩ := exists_mem_codeMatrixPow_jointDist_le C t (V.submatrix id e.symm)
    refine ⟨W.submatrix id e, fun a ↦ mem_reindex.mpr ⟨W a, hW a, fun _ ↦ rfl⟩, ?_⟩
    have hV : (V.submatrix id e.symm).submatrix id e = V := by ext a j; simp
    have hd' := jointDist_submatrix_equiv (V.submatrix id e.symm) W e
    rw [hV] at hd'; exact hd'.trans_le hd
  · rw [generalizedCoveringRadius_le_iff]; intro V
    obtain ⟨W, hW, hd⟩ := exists_mem_codeMatrixPow_jointDist_le (reindex C e) t (V.submatrix id e)
    have hW' : W.submatrix id e.symm ∈ codeMatrixPow C t := fun a ↦ by
      obtain ⟨x, hx, hxe⟩ := mem_reindex.mp (hW a)
      have heq : (W.submatrix id e.symm) a = x :=
        funext fun i ↦ by simpa using (hxe (e.symm i)).symm
      rwa [heq]
    refine ⟨W.submatrix id e.symm, hW', ?_⟩
    have hd' := jointDist_submatrix_equiv V (W.submatrix id e.symm) e
    have hW_eq : (W.submatrix id e.symm).submatrix id e = W := by ext a j; simp
    rw [← hd', hW_eq]; exact hd

/-- **Codimension upper bound**: `R_t(C) ≤ |ι| - finrank_F C` for every linear code `C ≤ ι → F`. -/
theorem generalizedCoveringRadius_le_card_sub_finrank {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] (C : LinearCode F ι) (t : ℕ) :
    generalizedCoveringRadius C t ≤ Fintype.card ι - Module.finrank F C := by
  classical
  obtain ⟨s, -, hs⟩ := exists_isInformationSet C
  rw [generalizedCoveringRadius_le_iff]; intro V
  let W : Matrix (Fin t) ι F := Matrix.of fun a ↦ (hs.equiv.symm (fun j : s ↦ V a j.val)).val
  have hW : W ∈ codeMatrixPow C t := fun a ↦ (hs.equiv.symm (fun j : s ↦ V a j.val)).property
  have hsub : (Finset.univ.filter fun i : ι ↦ ∃ a : Fin t, V a i ≠ W a i) ⊆ sᶜ.toFinset :=
    fun i hi ↦ Set.mem_toFinset.mpr fun his ↦
      let ⟨a, ha⟩ := (Finset.mem_filter.mp hi).2
      ha (hs.equiv_symm_apply (fun j : s ↦ V a j.val) ⟨i, his⟩).symm
  refine ⟨W, hW, (Finset.card_le_card hsub).trans_eq ?_⟩
  rw [Set.toFinset_card, Fintype.card_compl_set, Set.fintypeCard_eq_ncard, hs.ncard_eq_finrank]

end PlotkinAndReindex
end CodeMatrixPowAndCovering

end CodingTheory

/-! ### Parity-check column-span characterization of `R_t(C)` -/

namespace TauCeti.LinearCode

open TauCeti CodingTheory

section ParityCheckSpan
variable {F ι ρ : Type*} [Field F] [Fintype ι]

private lemma mulVec_mem_span_col_of_support {H : Matrix ρ ι F} {J : Finset ι} {u : ι → F}
    (hu : ∀ i, i ∉ J → u i = 0) :
    H *ᵥ u ∈ Submodule.span F ((fun i ↦ H.col i) '' (J : Set ι)) := by
  classical
  have heq : H *ᵥ u = ∑ i ∈ J, u i • H.col i := by
    ext m; rw [Matrix.mulVec, dotProduct, Finset.sum_apply]
    have hsum : ∑ i : ι, H m i * u i = ∑ i ∈ J, H m i * u i :=
      (Finset.sum_subset (Finset.subset_univ J) fun i _ hiJ ↦ by rw [hu i hiJ, mul_zero]).symm
    rw [hsum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.col_apply, mul_comm]
  rw [heq]
  exact Submodule.sum_mem _ fun i hi ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)

private lemma exists_support_mulVec_eq_of_mem_span_col {H : Matrix ρ ι F}
    {J : Finset ι} {y : ρ → F}
    (hy : y ∈ Submodule.span F ((fun i ↦ H.col i) '' (J : Set ι))) :
    ∃ u : ι → F, (∀ i, i ∉ J → u i = 0) ∧ H *ᵥ u = y := by
  classical
  refine Submodule.span_induction
    (p := fun y _ ↦ ∃ u : ι → F, (∀ i, i ∉ J → u i = 0) ∧ H *ᵥ u = y)
    (fun _ h ↦ ?_) ⟨0, fun _ _ ↦ rfl, Matrix.mulVec_zero H⟩
    (fun _ _ _ _ ⟨u₁, hu₁, hx₁⟩ ⟨u₂, hu₂, hx₂⟩ ↦
      ⟨u₁ + u₂, fun i hi ↦ by simp [hu₁ i hi, hu₂ i hi], by rw [Matrix.mulVec_add, hx₁, hx₂]⟩)
    (fun c _ _ ⟨u, hu, hx⟩ ↦
      ⟨c • u, fun i hi ↦ by simp [hu i hi], by rw [Matrix.mulVec_smul, hx]⟩) hy
  rcases h with ⟨j, hj, rfl⟩
  refine ⟨Pi.single j 1, fun i hi ↦ Pi.single_eq_of_ne (fun h : i = j ↦ hi (h.symm ▸ hj)) 1, ?_⟩
  ext m; simp [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.col_apply]

private lemma surjective_mulVecLin_of_linearIndependent_row [Finite ρ] {H : Matrix ρ ι F}
    (hli : LinearIndependent F H.row) : Function.Surjective H.mulVecLin := by
  cases nonempty_fintype ρ
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  rw [Matrix.finrank_range_mulVecLin, hli.rank_matrix, Module.finrank_fintype_fun_eq_card]

variable [Fintype F] [Finite ρ] [DecidableEq F]

/-- **Parity-check column-span characterization (`|J| ≤ r` form)**: for a full-row-rank parity-check
matrix `H` of `C`, `generalizedCoveringRadius C t ≤ r` holds if and only if every `t`-tuple of
syndromes `s : Fin t → (ρ → F)` lies in the `F`-span of at most `r` columns of `H`. -/
theorem IsParityCheckMatrix.generalizedCoveringRadius_le_iff_card_le {C : LinearCode F ι}
    {H : Matrix ρ ι F} (hH : C.IsParityCheckMatrix H) (hli : LinearIndependent F H.row)
    {t r : ℕ} :
    generalizedCoveringRadius C t ≤ r ↔
      ∀ s : Fin t → (ρ → F), ∃ J : Finset ι, J.card ≤ r ∧
        ∀ a : Fin t, s a ∈ Submodule.span F ((fun i ↦ H.col i) '' (J : Set ι)) := by
  have hsurj := surjective_mulVecLin_of_linearIndependent_row hli
  rw [CodingTheory.generalizedCoveringRadius_le_iff]
  constructor
  · intro hcov s
    choose v hv using fun a : Fin t ↦ hsurj (s a)
    let V : Matrix (Fin t) ι F := Matrix.of v
    obtain ⟨W, hW, hdist⟩ := hcov V
    refine ⟨jointSupport (V - W), ?_, fun a ↦ ?_⟩
    · rwa [← jointWeight_def, ← jointDist_eq_jointWeight_sub]
    · have hWa : H *ᵥ W a = 0 := (isParityCheckMatrix_iff_mem.mp hH (W a)).mp (hW a)
      have hsupp : ∀ i, i ∉ jointSupport (V - W) → (V a - W a) i = 0 := fun i hi ↦ by
        rw [mem_jointSupport] at hi; push Not at hi; exact hi a
      have hmul : H *ᵥ (V a - W a) = s a := by rw [Matrix.mulVec_sub, hWa, sub_zero]; exact hv a
      rw [← hmul]; exact mulVec_mem_span_col_of_support hsupp
  · intro hspan V
    obtain ⟨J, hJ_card, hJ_span⟩ := hspan fun a ↦ H *ᵥ V a
    choose u hu_supp hu_eq using fun a : Fin t ↦
      exists_support_mulVec_eq_of_mem_span_col (hJ_span a)
    let U : Matrix (Fin t) ι F := Matrix.of u
    let W : Matrix (Fin t) ι F := V - U
    have hW : W ∈ codeMatrixPow C t := fun a ↦ by
      rw [isParityCheckMatrix_iff_mem.mp hH]
      change H *ᵥ (V a - u a) = 0
      rw [Matrix.mulVec_sub, hu_eq a, sub_self]
    have hsub : jointSupport (V - W) ⊆ J := fun i hi ↦ by
      obtain ⟨a, ha⟩ := mem_jointSupport.mp hi
      by_contra hiJ
      have hsub_eq : (V - W) a i = u a i := sub_sub_cancel (V a i) (u a i)
      exact ha (hsub_eq.trans (hu_supp a i hiJ))
    refine ⟨W, hW, ?_⟩
    rw [jointDist_eq_jointWeight_sub, jointWeight_def]
    exact (Finset.card_le_card hsub).trans hJ_card

/-- **Parity-check column-span characterization (`|J| = r` form)**: for `r ≤ Fintype.card ι` and a
full-row-rank parity-check matrix `H` of `C`, `generalizedCoveringRadius C t ≤ r` holds if and only
if every `t`-tuple of syndromes lies in the `F`-span of a set of `r` columns of `H`. -/
theorem IsParityCheckMatrix.generalizedCoveringRadius_le_iff {C : LinearCode F ι}
    {H : Matrix ρ ι F} (hH : C.IsParityCheckMatrix H) (hli : LinearIndependent F H.row)
    {t r : ℕ} (hr : r ≤ Fintype.card ι) :
    generalizedCoveringRadius C t ≤ r ↔
      ∀ s : Fin t → (ρ → F), ∃ J : Finset ι, J.card = r ∧
        ∀ a : Fin t, s a ∈ Submodule.span F ((fun i ↦ H.col i) '' (J : Set ι)) := by
  classical
  rw [hH.generalizedCoveringRadius_le_iff_card_le hli]
  refine forall_congr' fun s ↦ ⟨fun ⟨J, hJ_le, hJ_span⟩ ↦ ?_,
    fun ⟨J, hJ_eq, hJ_span⟩ ↦ ⟨J, hJ_eq.le, hJ_span⟩⟩
  obtain ⟨J', hJJ', hJ'_card⟩ := Finset.exists_superset_card_eq hJ_le hr
  exact ⟨J', hJ'_card, fun a ↦
    Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hJJ')) (hJ_span a)⟩

/-- **Minimum parity-check column-span formula for `R_t(C)`**: for any full-row-rank parity-check
matrix `H` of `C`, `generalizedCoveringRadius C t` equals the smallest `r ≤ |ι|` such that every
`t`-tuple of syndromes lies in the `F`-span of `r` columns of `H`. -/
theorem IsParityCheckMatrix.generalizedCoveringRadius_eq_sInf {C : LinearCode F ι}
    {H : Matrix ρ ι F} (hH : C.IsParityCheckMatrix H) (hli : LinearIndependent F H.row)
    (t : ℕ) :
    generalizedCoveringRadius C t =
      sInf {r : ℕ | r ≤ Fintype.card ι ∧ ∀ s : Fin t → (ρ → F), ∃ J : Finset ι, J.card = r ∧
        ∀ a : Fin t, s a ∈ Submodule.span F ((fun i ↦ H.col i) '' (J : Set ι))} := by
  let S := {r : ℕ | r ≤ Fintype.card ι ∧ ∀ s : Fin t → (ρ → F), ∃ J : Finset ι, J.card = r ∧
    ∀ a : Fin t, s a ∈ Submodule.span F ((fun i ↦ H.col i) '' (J : Set ι))}
  have hmem : generalizedCoveringRadius C t ∈ S :=
    ⟨generalizedCoveringRadius_le_card C t,
      (hH.generalizedCoveringRadius_le_iff hli (generalizedCoveringRadius_le_card C t)).mp le_rfl⟩
  exact le_antisymm
    (le_csInf ⟨_, hmem⟩ fun r ⟨hr, hs⟩ ↦ (hH.generalizedCoveringRadius_le_iff hli hr).mpr hs)
    (Nat.sInf_le hmem)

end ParityCheckSpan
end TauCeti.LinearCode

/-! ### Scalar extension `C_E` of a linear code -/

namespace CodingTheory

open PaperLib.CodingTheory PaperLib.Submodule TauCeti

section ScalarExtend
open TauCeti.LinearCode
variable {F ι : Type*} [Field F]

/-- The scalar extension $C_E \le E^\iota$ of a linear code `C : LinearCode F ι` along a field
extension `E / F`, defined as the `E`-span of `(algebraMap F E ∘ ·) '' C`. -/
def scalarExtend (E : Type*) [Field E] [Algebra F E] (C : LinearCode F ι) : LinearCode E ι :=
  Submodule.span E ((fun x : ι → F ↦ algebraMap F E ∘ x) '' (C : Set (ι → F)))

/-- Definitional expansion of `TauCeti.LinearCode.scalarExtend`. -/
theorem scalarExtend_def (E : Type*) [Field E] [Algebra F E] (C : LinearCode F ι) :
    scalarExtend E C =
      Submodule.span E ((fun x : ι → F ↦ algebraMap F E ∘ x) '' (C : Set (ι → F))) := by rfl

/-- Coordinatewise inclusion sends every codeword `x ∈ C` into `C.scalarExtend E`. -/
theorem comp_algebraMap_mem_scalarExtend (E : Type*) [Field E] [Algebra F E]
    {C : LinearCode F ι} {x : ι → F} (hx : x ∈ C) :
    algebraMap F E ∘ x ∈ scalarExtend E C := Submodule.subset_span ⟨x, hx, rfl⟩

/-- Monotonicity of `scalarExtend E` with respect to code inclusion. -/
theorem scalarExtend_mono (E : Type*) [Field E] [Algebra F E] {C₁ C₂ : LinearCode F ι}
    (h : C₁ ≤ C₂) : scalarExtend E C₁ ≤ scalarExtend E C₂ :=
  Submodule.span_mono (Set.image_mono h)

@[simp]
theorem scalarExtend_bot (E : Type*) [Field E] [Algebra F E] :
    scalarExtend E (⊥ : LinearCode F ι) = ⊥ := by
  rw [scalarExtend_def, Submodule.bot_coe, Set.image_singleton]
  have h0 : algebraMap F E ∘ (0 : ι → F) = 0 := funext fun _ ↦ map_zero _
  rw [h0, Submodule.span_zero_singleton]

/-- Scalar extension commutes with `Submodule.span`. -/
theorem scalarExtend_span (E : Type*) [Field E] [Algebra F E] (S : Set (ι → F)) :
    scalarExtend E (Submodule.span F S) =
      Submodule.span E ((fun x : ι → F ↦ algebraMap F E ∘ x) '' S) := by
  rw [scalarExtend_def]
  refine le_antisymm (Submodule.span_le.mpr ?_)
    (Submodule.span_mono (Set.image_mono Submodule.subset_span))
  rintro _ ⟨x, hx, rfl⟩
  refine Submodule.span_induction
    (p := fun x _ ↦ algebraMap F E ∘ x ∈
      Submodule.span E ((fun y : ι → F ↦ algebraMap F E ∘ y) '' S))
    (fun y hy ↦ Submodule.subset_span ⟨y, hy, rfl⟩)
    (by
      have h0 : algebraMap F E ∘ (0 : ι → F) = 0 := funext fun _ ↦ map_zero _
      rw [h0]; exact Submodule.zero_mem _)
    (fun y₁ y₂ _ _ h₁ h₂ ↦ by
      have hadd : algebraMap F E ∘ (y₁ + y₂) =
          (algebraMap F E ∘ y₁) + (algebraMap F E ∘ y₂) := funext fun _ ↦ map_add _ _ _
      rw [hadd]; exact Submodule.add_mem _ h₁ h₂)
    (fun a y _ hy ↦ by
      have hsmul : algebraMap F E ∘ (a • y) = algebraMap F E a • (algebraMap F E ∘ y) :=
        funext fun _ ↦ map_mul _ _ _
      rw [hsmul]; exact Submodule.smul_mem _ _ hy) hx

/-- **Generator-matrix compatibility under scalar extension**: if `G` is a generator matrix for
`C`, then `G.map (algebraMap F E)` is a generator matrix for `scalarExtend E C`. -/
theorem isGeneratorMatrix_scalarExtend {ρ : Type*} [Fintype ρ] (E : Type*) [Field E] [Algebra F E]
    {C : LinearCode F ι} {G : Matrix ρ ι F} (hG : C.IsGeneratorMatrix G) :
    (scalarExtend E C).IsGeneratorMatrix (G.map (algebraMap F E)) := by
  rw [isGeneratorMatrix_def] at hG ⊢
  rw [← hG, Matrix.generatedBy_eq_span_rows, Matrix.generatedBy_eq_span_rows, scalarExtend_span]
  congr 1; ext w; simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]; rfl

/-- **Plotkin-sum compatibility under scalar extension**:
`(C₁ ⊞_P C₂)_E = (C₁)_E ⊞_P (C₂)_E`. -/
@[simp]
theorem scalarExtend_plotkinSum (E : Type*) [Field E] [Algebra F E]
    (C₁ C₂ : LinearCode F ι) :
    scalarExtend E (plotkinSum C₁ C₂) = plotkinSum (scalarExtend E C₁) (scalarExtend E C₂) :=
  span_image_comp_plotkinSum (algebraMap F E) C₁ C₂

private lemma linearIndependent_row_map_algebraMap {E ρ : Type*} [Field E] [Algebra F E]
    [Finite ρ] {G : Matrix ρ ι F} (hli : LinearIndependent F G.row) :
    LinearIndependent E (G.map (algebraMap F E)).row := by
  cases nonempty_fintype ρ
  let B := Module.Basis.ofVectorSpace F E
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc r
  apply B.ext_elem; intro s
  have hc_s : ∑ r' : ρ, B.coord s (c r') • G.row r' = 0 := by
    funext i
    have hi : ∑ r' : ρ, c r' * algebraMap F E (G r' i) = 0 := by
      simpa [Finset.sum_apply, Matrix.row_apply] using congrFun hc i
    have hmap := congrArg (B.coord s) hi
    rw [map_zero, map_sum] at hmap
    have hsum : ∑ r' : ρ, B.coord s (c r' * algebraMap F E (G r' i)) =
        ∑ r' : ρ, B.coord s (c r') * G r' i := Finset.sum_congr rfl fun r' _ ↦ by
      rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    simpa [Finset.sum_apply, Matrix.row_apply] using hsum.symm.trans hmap
  simpa [B.coord_apply] using hli (fun r' ↦ B.coord s (c r')) hc_s r

section FiniteCoords
variable [Finite ι]

/-- **Basis-coordinate characterization of `scalarExtend`**: for any `F`-basis `B` of `E`, a word
`w : ι → E` belongs to `scalarExtend E C` if and only if for every basis index `s`, the coordinate
word `fun i ↦ B.coord s (w i)` belongs to `C`. -/
theorem mem_scalarExtend_iff_forall_coord {E κ : Type*} [Field E] [Algebra F E]
    (B : Module.Basis κ F E) {C : LinearCode F ι} {w : ι → E} :
    w ∈ scalarExtend E C ↔ ∀ s : κ, (fun i ↦ B.coord s (w i)) ∈ C := by
  classical
  cases nonempty_fintype ι
  have hsum_repr (z : E) {S : Finset κ} (hS : (B.repr z).support ⊆ S) :
      z = ∑ t ∈ S, B.coord t z • B t := by
    have h := (B.linearCombination_repr z).symm
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
    exact h.trans (Finset.sum_subset hS fun t _ ht ↦ by
      rw [Finsupp.notMem_support_iff.mp ht, zero_smul])
  constructor
  · intro hw
    refine Submodule.span_induction
      (p := fun w _ ↦ ∀ s : κ, (fun i ↦ B.coord s (w i)) ∈ C)
      (fun _ hx s ↦ ?_)
      (fun s ↦ by
        have h0 : (fun i : ι ↦ B.coord s ((0 : ι → E) i)) = 0 := funext fun _ ↦ map_zero _
        rw [h0]; exact C.zero_mem)
      (fun w₁ w₂ _ _ hw₁ hw₂ s ↦ by
        have hadd : (fun i ↦ B.coord s ((w₁ + w₂) i)) =
            (fun i ↦ B.coord s (w₁ i)) + fun i ↦ B.coord s (w₂ i) :=
          funext fun i ↦ map_add (B.coord s) (w₁ i) (w₂ i)
        rw [hadd]; exact C.add_mem (hw₁ s) (hw₂ s))
      (fun e w₀ _ hw₀ s ↦ ?_) hw
    · rcases hx with ⟨x, hxC, rfl⟩
      have hlin : (fun i ↦ B.coord s ((algebraMap F E ∘ x) i)) = B.coord s 1 • x :=
        funext fun i ↦ by
          change B.coord s (algebraMap F E (x i)) = B.coord s 1 * x i
          rw [← mul_one (algebraMap F E (x i)), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
      rw [hlin]; exact C.smul_mem _ hxC
    · let S : Finset κ := Finset.univ.biUnion fun i : ι ↦ (B.repr (w₀ i)).support
      have hdecomp : (fun i ↦ B.coord s ((e • w₀) i)) =
          ∑ t ∈ S, B.coord s (e * B t) • fun i ↦ B.coord t (w₀ i) := funext fun i ↦ by
        have hw₀_i := hsum_repr (w₀ i)
          (Finset.subset_biUnion_of_mem (fun j ↦ (B.repr (w₀ j)).support) (Finset.mem_univ i))
        have hew : (e • w₀) i = ∑ t ∈ S, B.coord t (w₀ i) • (e * B t) := by
          change e * w₀ i = _
          conv_lhs => rw [hw₀_i]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ ↦ by
            rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm]
        rw [hew, map_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun t _ ↦ by
          rw [map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
      rw [hdecomp]; exact C.sum_mem fun t _ ↦ C.smul_mem _ (hw₀ t)
  · intro hcoord
    let S : Finset κ := Finset.univ.biUnion fun i : ι ↦ (B.repr (w i)).support
    have hw_eq : w = ∑ t ∈ S, B t • (algebraMap F E ∘ fun i ↦ B.coord t (w i)) := funext fun i ↦ by
      rw [Finset.sum_apply]
      have hw_i := hsum_repr (w i)
        (Finset.subset_biUnion_of_mem (fun j ↦ (B.repr (w j)).support) (Finset.mem_univ i))
      exact hw_i.trans (Finset.sum_congr rfl fun t _ ↦ by simp [Algebra.smul_def, mul_comm])
    rw [hw_eq]
    exact Submodule.sum_mem _ fun t _ ↦
      Submodule.smul_mem _ _ (comp_algebraMap_mem_scalarExtend E (hcoord t))

@[simp]
theorem scalarExtend_top (E : Type*) [Field E] [Algebra F E] :
    scalarExtend E (⊤ : LinearCode F ι) = ⊤ := by
  ext w; rw [mem_scalarExtend_iff_forall_coord (Module.Basis.ofVectorSpace F E)]; simp

/-- **Dimension preservation under scalar extension**: for every field extension `E / F`,
`Module.finrank E (scalarExtend E C) = Module.finrank F C`. -/
@[simp]
theorem finrank_scalarExtend (E : Type*) [Field E] [Algebra F E] (C : LinearCode F ι) :
    Module.finrank E (scalarExtend E C) = Module.finrank F C := by
  obtain ⟨G, hG, hli⟩ := exists_isGeneratorMatrix C
  have hcard := card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (isGeneratorMatrix_scalarExtend E hG) (linearIndependent_row_map_algebraMap (E := E) hli)
  simpa using hcard.symm

end FiniteCoords

section FintypeCoords
variable [Fintype ι]

/-- **Parity-check-matrix compatibility under scalar extension**: if `H` is a parity-check matrix
for `C`, then `H.map (algebraMap F E)` is a parity-check matrix for `scalarExtend E C`. -/
theorem isParityCheckMatrix_scalarExtend {ρ : Type*} (E : Type*) [Field E] [Algebra F E]
    {C : LinearCode F ι} {H : Matrix ρ ι F} (hH : C.IsParityCheckMatrix H) :
    (scalarExtend E C).IsParityCheckMatrix (H.map (algebraMap F E)) := by
  let B := Module.Basis.ofVectorSpace F E
  rw [isParityCheckMatrix_iff_mem] at hH ⊢
  intro w; rw [mem_scalarExtend_iff_forall_coord B]; simp_rw [hH]
  have hlin (s : Module.Basis.ofVectorSpaceIndex F E) (m : ρ) :
      B.coord s (∑ i : ι, algebraMap F E (H m i) * w i) = ∑ i : ι, H m i * B.coord s (w i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  constructor
  · intro h; ext m; apply B.ext_elem; intro s
    have hm : ∑ i : ι, H m i * B.coord s (w i) = 0 := congrFun (h s) m
    change B.coord s (∑ i : ι, algebraMap F E (H m i) * w i) = B.coord s 0
    rw [map_zero, hlin s m, hm]
  · intro hw s; ext m
    have hmap : B.coord s (∑ i : ι, algebraMap F E (H m i) * w i) = B.coord s 0 :=
      congrArg (B.coord s) (congrFun hw m)
    rw [map_zero, hlin s m] at hmap
    exact hmap

/-- **Euclidean dual compatibility under scalar extension**: `(C^\perp)_E = (C_E)^\perp`. -/
@[simp]
theorem scalarExtend_euclideanDual (E : Type*) [Field E] [Algebra F E] (C : LinearCode F ι) :
    scalarExtend E C.euclideanDual = (scalarExtend E C).euclideanDual := by
  obtain ⟨H, hH, -⟩ := exists_isParityCheckMatrix C
  have hgen : IsGeneratorMatrix C.euclideanDual H :=
    (isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual (C := C) (H := H)).mp hH
  have hgenE := isGeneratorMatrix_scalarExtend E hgen
  have hgenE' : IsGeneratorMatrix (scalarExtend E C).euclideanDual (H.map (algebraMap F E)) :=
    (isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual
      (C := scalarExtend E C) (H := H.map (algebraMap F E))).mp
      (isParityCheckMatrix_scalarExtend E hH)
  rw [isGeneratorMatrix_def] at hgenE hgenE'
  exact hgenE.symm.trans hgenE'

/-- **Minimum Hamming distance preservation under scalar extension**: for every field extension
`E / F`, `d_H(C_E) = d_H(C)`. -/
@[simp]
theorem hammingMinDist_scalarExtend [DecidableEq F] (E : Type*) [Field E] [Algebra F E]
    [DecidableEq E] (C : LinearCode F ι) :
    (scalarExtend E C : Set (ι → E)).hammingMinDist = (C : Set (ι → F)).hammingMinDist := by
  by_cases hC : C = ⊥
  · subst hC; simp
  · let B := Module.Basis.ofVectorSpace F E
    have hC_add : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC (Submodule.toAddSubgroup_injective h)
    obtain ⟨x₀, hx₀, hx₀_ne, hx₀_wt⟩ := Set.exists_hammingNorm_eq_hammingMinDist hC_add
    rw [Submodule.coe_toAddSubgroup] at hx₀_wt
    have hxE_mem : algebraMap F E ∘ x₀ ∈ scalarExtend E C := comp_algebraMap_mem_scalarExtend E hx₀
    have hxE_ne : algebraMap F E ∘ x₀ ≠ (0 : ι → E) := fun h ↦
      hx₀_ne (funext fun i ↦ (algebraMap F E).injective (by simpa using congrFun h i))
    have hCE_add : (scalarExtend E C).toAddSubgroup ≠ ⊥ := fun h ↦
      hxE_ne (AddSubgroup.mem_bot.mp
        (h ▸ (hxE_mem : algebraMap F E ∘ x₀ ∈ (scalarExtend E C).toAddSubgroup)))
    have hxE_wt : hammingNorm (algebraMap F E ∘ x₀) = hammingNorm x₀ :=
      hammingNorm_comp (fun _ ↦ algebraMap F E) (fun _ ↦ (algebraMap F E).injective)
        fun _ ↦ map_zero _
    apply le_antisymm
    · have hle := Set.hammingMinDist_le_hammingNorm (scalarExtend E C).zero_mem hxE_mem hxE_ne
      rwa [hxE_wt, hx₀_wt] at hle
    · rw [← Submodule.coe_toAddSubgroup (scalarExtend E C)]
      refine (Set.le_hammingMinDist_iff_hammingNorm hCE_add).mpr fun w hw hw_ne ↦ ?_
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw_ne
      have hrepr_ne : B.repr (w i₀) ≠ 0 := fun h ↦
        hi₀ (B.repr.injective (h.trans (map_zero _).symm))
      obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hrepr_ne
      have hs_ne : B.coord s (w i₀) ≠ 0 := Finsupp.mem_support_iff.mp hs
      let u : ι → F := fun i ↦ B.coord s (w i)
      have hu_mem : u ∈ C := (mem_scalarExtend_iff_forall_coord B).mp hw s
      have hu_ne : u ≠ 0 := fun h ↦ hs_ne (congrFun h i₀)
      have hwt_le : hammingNorm u ≤ hammingNorm w := Finset.card_le_card fun i hi ↦ by
        have hui : u i ≠ 0 := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun hwi ↦ hui (by simp [u, hwi])⟩
      exact (Set.hammingMinDist_le_hammingNorm C.zero_mem hu_mem hu_ne).trans hwt_le

/-- **Scalar-extension characterization of `R_t(C)`**: for any finite field extension `E / F` of
degree `Module.finrank F E = t`, `generalizedCoveringRadius C t` equals the ordinary covering
radius `coveringRadius (scalarExtend E C)`. -/
theorem generalizedCoveringRadius_eq_coveringRadius_scalarExtend [Fintype F] [DecidableEq F]
    {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra F E] (C : LinearCode F ι)
    {t : ℕ} (hdeg : Module.finrank F E = t) :
    generalizedCoveringRadius C t = coveringRadius (scalarExtend E C : Set (ι → E)) := by
  let B : Module.Basis (Fin t) F E := Module.finBasisOfFinrankEq F E hdeg
  let ψ : Matrix (Fin t) ι F ≃ (ι → E) :=
    { toFun := fun V i ↦ B.equivFun.symm (fun a ↦ V a i)
      invFun := fun w ↦ Matrix.of fun a i ↦ B.coord a (w i)
      left_inv := fun V ↦ Matrix.ext fun a i ↦ by
        change B.equivFun (B.equivFun.symm (fun b ↦ V b i)) a = V a i
        rw [LinearEquiv.apply_symm_apply]
      right_inv := fun w ↦ funext fun i ↦ B.equivFun.symm_apply_apply (w i) }
  have hψ (V : Matrix (Fin t) ι F) (i : ι) : ψ V i = B.equivFun.symm (fun a ↦ V a i) := rfl
  have hdist (V U : Matrix (Fin t) ι F) : jointDist V U = hammingDist (ψ V) (ψ U) := by
    unfold hammingDist; rw [jointDist_def]; congr 1; ext i
    rw [Finset.mem_filter, Finset.mem_filter, hψ, hψ, ne_eq, EmbeddingLike.apply_eq_iff_eq,
      ← ne_eq, Function.ne_iff]
  have hmem (V : Matrix (Fin t) ι F) : ψ V ∈ scalarExtend E C ↔ V ∈ codeMatrixPow C t := by
    rw [mem_scalarExtend_iff_forall_coord B, mem_codeMatrixPow_iff]
    exact forall_congr' fun a ↦ by
      have heq : (fun i ↦ B.coord a (ψ V i)) = V a := funext fun i ↦ by
        change B.equivFun (B.equivFun.symm (fun b ↦ V b i)) a = V a i
        rw [LinearEquiv.apply_symm_apply]
      rw [heq]
  have hne : (scalarExtend E C : Set (ι → E)).Nonempty := ⟨0, (scalarExtend E C).zero_mem⟩
  apply le_antisymm
  · rw [CodingTheory.generalizedCoveringRadius_le_iff]; intro V
    obtain ⟨c, hc, hball⟩ := (coveringRadius_le_iff hne).mp le_rfl (ψ V)
    refine ⟨ψ.symm c, (hmem (ψ.symm c)).mp (by simpa using hc), ?_⟩
    rw [hdist, ψ.apply_symm_apply, hammingDist_comm]; exact mem_hammingBall.mp hball
  · rw [coveringRadius_le_iff hne]; intro y
    obtain ⟨W, hW, hd⟩ := exists_mem_codeMatrixPow_jointDist_le C t (ψ.symm y)
    refine ⟨ψ W, (hmem W).mpr hW, mem_hammingBall.mpr ?_⟩
    have hy : y = ψ (ψ.symm y) := (ψ.apply_symm_apply y).symm
    rw [hammingDist_comm, hy, ← hdist]; exact hd

end FintypeCoords
end ScalarExtend

/-! ### Existence of degree-`t` finite field extensions and generalized sphere-covering bounds -/

section FiniteFieldExtensionAndSphereCovering

private lemma pow_card_pow_eq_self {F : Type*} [Field F] [Fintype F] (r : F) (t : ℕ) :
    r ^ (Fintype.card F ^ t) = r := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, pow_mul, ih, FiniteField.pow_card]

/-- **Existence of a degree-`t` finite field extension**: every finite field `F : Type u` and every
`1 ≤ t` admits a finite field extension `E : Type u` with `Module.finrank F E = t` and
`Fintype.card E = Fintype.card F ^ t`. -/
theorem exists_finiteField_extension.{u} {F : Type u} [Field F] [Fintype F] {t : ℕ} (ht : 1 ≤ t) :
    ∃ (E : Type u) (_ : Field E) (_ : Fintype E) (_ : Algebra F E),
      Module.finrank F E = t ∧ Fintype.card E = Fintype.card F ^ t := by
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  have ht0 : t ≠ 0 := by omega
  have hqt : 1 < q ^ t := Nat.one_lt_pow ht0 hq
  let g : F[X] := X ^ (q ^ t) - X
  let E : Type u := g.SplittingField
  have hfin : Finite E := Finite.of_equiv _ (Module.finBasis F E).equivFun.symm.toEquiv
  let instFintypeE : Fintype E := Fintype.ofFinite E
  obtain ⟨p, hp⟩ := CharP.exists F
  have : CharP F p := hp
  have : CharP E p := charP_of_injective_algebraMap' F p
  obtain ⟨m, hp_prime, hcard_F⟩ := FiniteField.card F p
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_dvd : p ∣ q ^ t := by
    have hqm : q = p ^ (m : ℕ) := hcard_F
    rw [hqm]; exact dvd_trans (dvd_pow_self p m.ne_zero) (dvd_pow_self _ ht0)
  have hsep : Separable g := galois_poly_separable p (q ^ t) hp_dvd
  have hne0 : g ≠ 0 := X_pow_sub_X_ne_zero hqt
  have hcard_roots : Fintype.card (g.rootSet E) = q ^ t := by
    rw [Polynomial.card_rootSet_eq_natDegree hsep (Polynomial.SplittingField.splits g)]
    exact Polynomial.natDegree_X_pow_sub_X hqt
  have hroots_univ : g.rootSet E = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    suffices ∀ x ∈ (⊤ : Subalgebra F E), x ∈ g.rootSet E from fun x ↦ this x Algebra.mem_top
    rw [← Polynomial.SplittingField.adjoin_rootSet (f := g)]
    intro x hx; rw [Algebra.mem_adjoin_iff] at hx
    have hq_pow : q ^ t = p ^ ((m : ℕ) * t) := by
      have hqm : q = p ^ (m : ℕ) := hcard_F
      rw [hqm, pow_mul]
    refine Subring.closure_induction
      (p := fun x _ ↦ x ∈ g.rootSet E)
      (fun y hy ↦ ?_) ?_ ?_ (fun a b _ _ ha hb ↦ ?_) (fun a _ ha ↦ ?_) (fun a b _ _ ha hb ↦ ?_) hx
      <;> rw [mem_rootSet_of_ne hne0]
    · rcases hy with ⟨r, rfl⟩ | hy_root
      · simp only [g, map_sub, aeval_X_pow, aeval_X]
        rw [← map_pow, pow_card_pow_eq_self r t, sub_self]
      · exact (mem_rootSet_of_ne hne0).mp hy_root
    · simp [g, zero_pow (by omega : q ^ t ≠ 0)]
    · simp [g]
    · rw [mem_rootSet_of_ne hne0] at ha hb
      simp only [g, map_sub, aeval_X_pow, aeval_X] at ha hb ⊢
      rw [hq_pow, add_pow_char_pow, ← hq_pow, sub_eq_zero.mp ha, sub_eq_zero.mp hb, sub_self]
    · rw [mem_rootSet_of_ne hne0] at ha
      simp only [g, map_sub, aeval_X_pow, aeval_X] at ha ⊢
      rw [neg_pow, hq_pow, neg_one_pow_char_pow, ← hq_pow, sub_eq_zero.mp ha]; ring
    · rw [mem_rootSet_of_ne hne0] at ha hb
      simp only [g, map_sub, aeval_X_pow, aeval_X] at ha hb ⊢
      rw [mul_pow, sub_eq_zero.mp ha, sub_eq_zero.mp hb, sub_self]
  have hcard_E : @Fintype.card E instFintypeE = q ^ t := by
    rw [@Fintype.card_eq_nat_card E instFintypeE, ← Nat.card_congr (Equiv.Set.univ E),
      ← hroots_univ, Nat.card_eq_fintype_card, hcard_roots]
  have hfinrank : Module.finrank F E = t := by
    have hpow := @Module.card_eq_pow_finrank F E _ _ _ _ instFintypeE
    rw [hcard_E] at hpow; exact Nat.pow_right_injective hq hpow.symm
  exact ⟨E, inferInstance, instFintypeE, inferInstance, hfinrank, hcard_E⟩

/-- **Generalized sphere-covering bound (multiplicative form)**: for every linear code
`C ≤ ι → F` over a finite field `F` and every `t : ℕ`,
`|F| ^ (t * (|ι| - finrank_F C)) ≤ V_{|F| ^ t, |ι|, R_t(C)}`. -/
theorem pow_le_hammingBallVolume_generalizedCoveringRadius {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] (C : LinearCode F ι) (t : ℕ) :
    Fintype.card F ^ (t * (Fintype.card ι - Module.finrank F C)) ≤
      hammingBallVolume (Fintype.card F ^ t) (Fintype.card ι) (generalizedCoveringRadius C t) := by
  classical
  let q := Fintype.card F
  let n := Fintype.card ι
  let k := Module.finrank F C
  let r := generalizedCoveringRadius C t
  let S : Finset (Matrix (Fin t) ι F) := (codeMatrixPow C t : Set (Matrix (Fin t) ι F)).toFinset
  have hk_le : k ≤ n := by simpa [n, k] using C.finrank_le
  have hcov := (generalizedCoveringRadius_le_iff C t).mp (le_rfl : r ≤ r)
  have huniv : (Finset.univ : Finset (Matrix (Fin t) ι F)) = S.biUnion fun W ↦ jointBall W r := by
    ext V; rw [Finset.mem_biUnion]
    simp only [Finset.mem_univ, S, Set.mem_toFinset, mem_jointBall, true_iff]
    obtain ⟨W, hW, hd⟩ := hcov V
    exact ⟨W, hW, (jointDist_comm W V).trans_le hd⟩
  have hcard_univ : (Finset.univ : Finset (Matrix (Fin t) ι F)).card = q ^ (t * n) := by
    rw [Finset.card_univ]
    change Fintype.card (Fin t → ι → F) = q ^ (t * n)
    simp [q, n, ← pow_mul, mul_comm]
  have hcard_code : S.card = q ^ (t * k) := by
    have hS : S.card = Nat.card (codeMatrixPow C t) := by
      dsimp only [S]
      rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
      rfl
    rw [hS, natCard_codeMatrixPow, Module.natCard_eq_pow_finrank (K := F),
      Nat.card_eq_fintype_card, ← pow_mul, mul_comm]
  have hmul_le : q ^ (t * n) ≤ q ^ (t * k) * hammingBallVolume (q ^ t) n r := by
    calc
      q ^ (t * n) = (Finset.univ : Finset (Matrix (Fin t) ι F)).card := hcard_univ.symm
      _ = (S.biUnion fun W ↦ jointBall W r).card := by rw [huniv]
      _ ≤ ∑ W ∈ S, (jointBall W r).card := Finset.card_biUnion_le
      _ = q ^ (t * k) * hammingBallVolume (q ^ t) n r := by
            rw [Finset.sum_congr rfl fun W _ ↦ card_jointBall W r, Finset.sum_const, smul_eq_mul,
              hcard_code]
  have hsplit : t * n = t * k + t * (n - k) := by rw [← Nat.mul_add, Nat.add_sub_of_le hk_le]
  rw [hsplit, pow_add] at hmul_le
  exact Nat.le_of_mul_le_mul_left hmul_le (pow_pos Fintype.card_pos (t * k))

/-- **Generalized sphere-covering bound (logarithmic form)**: for `1 ≤ t`,
`|ι| - finrank_F C ≤ log_{|F| ^ t}(V_{|F| ^ t, |ι|, R_t(C)})`. -/
theorem sub_finrank_le_logb_hammingBallVolume_generalizedCoveringRadius {F ι : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Fintype ι] (C : LinearCode F ι) {t : ℕ} (ht : 1 ≤ t) :
    (Fintype.card ι : ℝ) - Module.finrank F C ≤
      Real.logb ((Fintype.card F ^ t : ℕ) : ℝ)
        (hammingBallVolume (Fintype.card F ^ t) (Fintype.card ι)
          (generalizedCoveringRadius C t) : ℝ) := by
  let q := Fintype.card F
  let n := Fintype.card ι
  let k := Module.finrank F C
  have hk_le : k ≤ n := by simpa [n, k] using C.finrank_le
  have hqt_gt_one : 1 < q ^ t := Nat.one_lt_pow (by omega : t ≠ 0) Fintype.one_lt_card
  have hb : (1 : ℝ) < ((q ^ t : ℕ) : ℝ) := by exact_mod_cast hqt_gt_one
  have hnat := pow_le_hammingBallVolume_generalizedCoveringRadius C t
  rw [pow_mul] at hnat
  have hreal : (((q ^ t : ℕ) : ℝ)) ^ (n - k) ≤
      (hammingBallVolume (q ^ t) n (generalizedCoveringRadius C t) : ℝ) := by exact_mod_cast hnat
  have hpos_lhs : (0 : ℝ) < (((q ^ t : ℕ) : ℝ)) ^ (n - k) := by positivity
  have hpos_rhs : (0 : ℝ) < (hammingBallVolume (q ^ t) n (generalizedCoveringRadius C t) : ℝ) := by
    exact_mod_cast hammingBallVolume_pos (q ^ t) n (generalizedCoveringRadius C t)
  have hlog := (Real.logb_le_logb hb hpos_lhs hpos_rhs).mpr hreal
  rwa [Real.logb_pow, Real.logb_self_eq_one hb, mul_one, Nat.cast_sub hk_le] at hlog

end FiniteFieldExtensionAndSphereCovering

/-! ### Concrete `t = 2` non-vacuity witnesses on `Fin 3 → ZMod 2` -/

section ConcreteWitnesses

/-- **Exact `t = 2` generalized covering radius of the `[3, 1, 3]_2` repetition code**:
`R_2(repetitionCode (ZMod 2) (Fin 3)) = 2`, strictly separating `R_1 = 1` and `R_2 = 2` and
attaining both `t * R_1(C)` and `|ι| - finrank C` with equality. -/
theorem generalizedCoveringRadius_repetitionCode_fin_three_zmod_two :
    generalizedCoveringRadius (repetitionCode (ZMod 2) (Fin 3)) 2 = 2 := by
  have hdim : Module.finrank (ZMod 2) (repetitionCode (ZMod 2) (Fin 3)) = 1 := by
    have hcard : Nat.card (repetitionCode (ZMod 2) (Fin 3)) = 2 ^ 1 := by
      rw [natCard_repetitionCode]; simp
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2)] at hcard
    exact Nat.pow_right_injective (by decide : 1 < 2) (by simpa using hcard)
  apply le_antisymm
  · have hle := generalizedCoveringRadius_le_card_sub_finrank (repetitionCode (ZMod 2) (Fin 3)) 2
    rw [hdim] at hle; simpa using hle
  · by_contra hlt
    have hcov := pow_le_hammingBallVolume_generalizedCoveringRadius
      (repetitionCode (ZMod 2) (Fin 3)) 2
    rw [hdim, ZMod.card 2, Fintype.card_fin 3] at hcov
    set r := generalizedCoveringRadius (repetitionCode (ZMod 2) (Fin 3)) 2
    have hr1 : r = 0 ∨ r = 1 := by omega
    rcases hr1 with hr0 | hr1
    · rw [hr0, hammingBallVolume_zero_right] at hcov; norm_num at hcov
    · have hvol : hammingBallVolume (2 ^ 2) 3 1 = 10 := by
        simp [hammingSphereVolume_def]
      rw [hr1, hvol] at hcov; norm_num at hcov

/-- **Exact `t = 2` generalized covering radius of the `[3, 2, 2]_2` single-parity-check code**:
`R_2(singleParityCheckCode (ZMod 2) (Fin 3)) = 1`, witnessing `R_2(C) < 2 * R_1(C)`. -/
theorem generalizedCoveringRadius_singleParityCheckCode_fin_three_zmod_two :
    generalizedCoveringRadius (singleParityCheckCode (ZMod 2) (Fin 3)) 2 = 1 := by
  have hdim : Module.finrank (ZMod 2) (singleParityCheckCode (ZMod 2) (Fin 3)) = 2 := by
    have hcard : Nat.card (singleParityCheckCode (ZMod 2) (Fin 3)) = 2 ^ 2 := by
      rw [natCard_singleParityCheckCode]; simp
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2)] at hcard
    exact Nat.pow_right_injective (by decide : 1 < 2) (by simp)
  apply le_antisymm
  · have hle := generalizedCoveringRadius_le_card_sub_finrank
      (singleParityCheckCode (ZMod 2) (Fin 3)) 2
    rw [hdim] at hle; simpa using hle
  · by_contra hlt
    have hcov := pow_le_hammingBallVolume_generalizedCoveringRadius
      (singleParityCheckCode (ZMod 2) (Fin 3)) 2
    have hr0 : generalizedCoveringRadius (singleParityCheckCode (ZMod 2) (Fin 3)) 2 = 0 := by omega
    rw [hdim, hr0, hammingBallVolume_zero_right, ZMod.card 2, Fintype.card_fin 3] at hcov
    norm_num at hcov

end ConcreteWitnesses

end CodingTheory
