module

public import PaperLib.Statistics.OptimalDesign.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Topology.Instances.Matrix

/-!
# Locally $A$-Optimal Approximate Designs and Kiefer's Equivalence Theorem

Theory of locally $A$-optimal approximate experimental designs, strict convexity and directional
calculus of the matrix inverse-trace functional (reusing `Matrix.PosSemidef.trace_nonneg` and
`Matrix.PosDef.trace_pos` from Mathlib), Kiefer's $A$-optimality general equivalence theorem,
uniqueness of the optimal Fisher information matrix, and existence on compact design spaces.

## Main declarations

* `Matrix.PosDef.inv_one_sub_smul_add_smul_sub_eq`,
  `Matrix.PosDef.trace_inv_convex_combination_le`,
  `Matrix.PosDef.trace_inv_convex_combination_lt`, `Matrix.strictConvexOn_trace_inv_posDef`,
  `Matrix.convexOn_trace_inv_posDef`, `Matrix.PosDef.trace_inv_sub_trace_inv_mul_le`,
  `Matrix.PosDef.hasDerivAt_inv_segment`, `Matrix.PosDef.hasDerivAt_trace_inv_segment`.
* `ProbabilityTheory.IsLocallyAOptimal`, `ProbabilityTheory.isLocallyAOptimal_def`,
  `ProbabilityTheory.isLocallyAOptimal_iff`, `ProbabilityTheory.trace_inv_mul_infoMatrix_mul_inv`,
  `ProbabilityTheory.trace_inv_mul_infoMatrix_mul_inv_of_isHermitian`,
  `ProbabilityTheory.sum_quadForm_sq_inv_infoMatrix_eq_trace_inv`,
  `ProbabilityTheory.isLocallyAOptimal_iff_trace_inv_mul_infoMatrix_inv_le_one`,
  `ProbabilityTheory.isLocallyAOptimal_iff_quadForm_sq_le_trace_inv`,
  `ProbabilityTheory.IsLocallyAOptimal.infoMatrix_eq`,
  `ProbabilityTheory.exists_isLocallyAOptimal_of_compact`,
  `ProbabilityTheory.exists_isLocallyAOptimal_witnesses`.

## References

* Jiangtao Duan, Wei Gao, Yanyuan Ma, Hon Keung Tony Ng, *Efficient computational algorithms for
  approximate optimal designs*, arXiv:2102.12676 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Topology
open scoped BigOperators Matrix

/-! ### 1. Matrix Inverse-Trace Strict Convexity and Segment Calculus -/

namespace Matrix

section TraceInvConvexity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact remainder identity for the convexity of matrix inversion. -/
theorem PosDef.inv_one_sub_smul_add_smul_sub_eq {A B : Matrix ι ι ℝ} (hA : A.PosDef)
    (hB : B.PosDef) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a • A⁻¹ + b • B⁻¹ - (a • A + b • B)⁻¹ =
      (a * b) • ((A⁻¹ - B⁻¹) * (b • A⁻¹ + a • B⁻¹)⁻¹ * (A⁻¹ - B⁻¹)) := by
  set S := a • A + b • B; set T := b • A⁻¹ + a • B⁻¹
  have hS := (hA.smul ha).add (hB.smul hb); have hT := (hA.inv.smul hb).add (hB.inv.smul ha)
  let _ := hA.isUnit.invertible; let _ := hB.isUnit.invertible
  let _ := hS.isUnit.invertible; let _ := hT.isUnit.invertible
  have hT₁ : T = A⁻¹ * S * B⁻¹ := by
    simp only [S, T, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [Matrix.inv_mul_of_invertible, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.mul_inv_of_invertible, Matrix.mul_one, add_comm]
  have hT₂ : T = B⁻¹ * S * A⁻¹ := by
    simp only [S, T, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one,
      Matrix.inv_mul_of_invertible, Matrix.one_mul, add_comm]
  have hTinv₁ : T⁻¹ = B * S⁻¹ * A := Matrix.inv_eq_right_inv <| by
    rw [hT₁]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc B⁻¹ B,
      Matrix.inv_mul_of_invertible, Matrix.one_mul, ← Matrix.mul_assoc S S⁻¹,
      Matrix.mul_inv_of_invertible, Matrix.one_mul, Matrix.inv_mul_of_invertible]
  have hTinv₂ : T⁻¹ = A * S⁻¹ * B := Matrix.inv_eq_right_inv <| by
    rw [hT₂]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc A⁻¹ A,
      Matrix.inv_mul_of_invertible, Matrix.one_mul, ← Matrix.mul_assoc S S⁻¹,
      Matrix.mul_inv_of_invertible, Matrix.one_mul, Matrix.inv_mul_of_invertible]
  have hrhs : (A⁻¹ - B⁻¹) * T⁻¹ * (A⁻¹ - B⁻¹) = S⁻¹ * B * A⁻¹ - (2 : ℝ) • S⁻¹ + S⁻¹ * A * B⁻¹ := by
    have h1 : A⁻¹ * T⁻¹ * A⁻¹ = S⁻¹ * B * A⁻¹ := by rw [hTinv₂]; simp only [← Matrix.mul_assoc,
      Matrix.inv_mul_of_invertible, Matrix.one_mul]
    have h2 : A⁻¹ * T⁻¹ * B⁻¹ = S⁻¹ := by rw [hTinv₂]; simp only [Matrix.mul_assoc]; rw [
      Matrix.mul_inv_of_invertible, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.inv_mul_of_invertible, Matrix.one_mul]
    have h3 : B⁻¹ * T⁻¹ * A⁻¹ = S⁻¹ := by rw [hTinv₁]; simp only [Matrix.mul_assoc]; rw [
      Matrix.mul_inv_of_invertible, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.inv_mul_of_invertible, Matrix.one_mul]
    have h4 : B⁻¹ * T⁻¹ * B⁻¹ = S⁻¹ * A * B⁻¹ := by rw [hTinv₁]; simp only [← Matrix.mul_assoc,
      Matrix.inv_mul_of_invertible, Matrix.one_mul]
    simp only [Matrix.sub_mul, Matrix.mul_sub, h1, h2, h3, h4, two_smul]; abel
  have hlhs : S * (a • A⁻¹ + b • B⁻¹) - 1 = (a * b) • (B * A⁻¹ - (2 : ℝ) • 1 + A * B⁻¹) := by
    ext i j; simp only [S, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_add, Matrix.add_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_inv_of_invertible, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    linear_combination (a + b + 1) * hab * (if i = j then (1 : ℝ) else 0)
  rw [show a • A⁻¹ + b • B⁻¹ - S⁻¹ = S⁻¹ * (S * (a • A⁻¹ + b • B⁻¹) - 1) by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul,
        Matrix.mul_one],
    hlhs, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hrhs]

/-- Strict convexity inequality for `A ↦ A⁻¹.trace` on positive-definite matrices. -/
theorem PosDef.trace_inv_convex_combination_lt {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hne : A ≠ B) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    (a • A + b • B)⁻¹.trace < a * A⁻¹.trace + b * B⁻¹.trace := by
  let _ := hA.isUnit.invertible; let _ := hB.isUnit.invertible
  set D := A⁻¹ - B⁻¹; set T := b • A⁻¹ + a • B⁻¹
  have hT := (hA.inv.smul hb).add (hB.inv.smul ha)
  have hD_herm : D.IsHermitian := hA.inv.isHermitian.sub hB.inv.isHermitian
  have hDt : Dᵀ = D := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hD_herm
  have hpsd : (D * T⁻¹ * D).PosSemidef := (show D * T⁻¹ * D = Dᴴ * T⁻¹ * D by rw [hD_herm.eq]) ▸
    hT.inv.posSemidef.conjTranspose_mul_mul_same D
  have hD_ne : D ≠ 0 := fun hD0 ↦ hne <| by
    simpa only [Matrix.inv_inv_of_invertible] using congrArg Inv.inv (sub_eq_zero.mp hD0)
  have hquad_ne : D * T⁻¹ * D ≠ 0 := fun h0 ↦ hD_ne <| by
    ext i j; have hv (v : ι → ℝ) : D *ᵥ v = 0 := by
      have hdot : (D *ᵥ v) ⬝ᵥ (T⁻¹ *ᵥ (D *ᵥ v)) = 0 := by
        have h1 : v ⬝ᵥ ((D * T⁻¹ * D) *ᵥ v) = 0 := by rw [h0, Matrix.zero_mulVec, dotProduct_zero]
        rwa [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose, hDt] at h1
      by_contra hDv
      exact (hT.inv.dotProduct_mulVec_pos hDv).ne' (by simpa [star_trivial] using hdot)
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun (hv (Pi.single j 1)) i
  have htr_pos := lt_of_le_of_ne hpsd.trace_nonneg (Ne.symm (mt hpsd.trace_eq_zero_iff.mp hquad_ne))
  have hid := congrArg Matrix.trace (hA.inv_one_sub_smul_add_smul_sub_eq hB ha hb hab)
  simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at hid
  nlinarith [mul_pos ha hb]

/-- `A ↦ A⁻¹.trace` is strictly convex on `{A : Matrix ι ι ℝ | A.PosDef}`. -/
theorem strictConvexOn_trace_inv_posDef :
    StrictConvexOn ℝ {A : Matrix ι ι ℝ | A.PosDef} (fun A ↦ A⁻¹.trace) :=
  ⟨TauCeti.convex_setOfPred_posDef, fun _ hA _ hB hne _ _ ha hb hab ↦ by
    simpa only [smul_eq_mul] using hA.trace_inv_convex_combination_lt hB hne ha hb hab⟩

/-- `A ↦ A⁻¹.trace` is convex on `{A : Matrix ι ι ℝ | A.PosDef}`. -/
theorem convexOn_trace_inv_posDef : ConvexOn ℝ {A : Matrix ι ι ℝ | A.PosDef} (fun A ↦ A⁻¹.trace) :=
  strictConvexOn_trace_inv_posDef.convexOn

/-- Convexity inequality for `A ↦ A⁻¹.trace` on positive-definite matrices. -/
theorem PosDef.trace_inv_convex_combination_le {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a • A + b • B)⁻¹.trace ≤ a * A⁻¹.trace + b * B⁻¹.trace :=
  convexOn_trace_inv_posDef.2 hA hB ha hb hab

/-- First-order tangent inequality for `A ↦ A⁻¹.trace` on positive-definite matrices. -/
theorem PosDef.trace_inv_sub_trace_inv_mul_le {A B : Matrix ι ι ℝ} (hA : A.PosDef)
    (hB : B.PosDef) : A⁻¹.trace - (A⁻¹ * (B - A) * A⁻¹).trace ≤ B⁻¹.trace := by
  let _ := hA.isUnit.invertible; let _ := hB.isUnit.invertible
  set D := B⁻¹ - A⁻¹; have hD_herm : D.IsHermitian := hB.inv.isHermitian.sub hA.inv.isHermitian
  have hlhs : Dᴴ * B * D = B⁻¹ - A⁻¹ + A⁻¹ * (B - A) * A⁻¹ := by
    rw [hD_herm.eq]
    calc (B⁻¹ - A⁻¹) * B * (B⁻¹ - A⁻¹)
        = (1 - A⁻¹ * B) * (B⁻¹ - A⁻¹) := by rw [Matrix.sub_mul, Matrix.inv_mul_of_invertible]
      _ = B⁻¹ - A⁻¹ - A⁻¹ * (B * B⁻¹) + A⁻¹ * B * A⁻¹ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.one_mul,
            Matrix.mul_assoc A⁻¹ B B⁻¹]; abel
      _ = B⁻¹ - A⁻¹ + A⁻¹ * (B - A) * A⁻¹ := by
          rw [Matrix.mul_inv_of_invertible, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_assoc A⁻¹ A A⁻¹, Matrix.mul_inv_of_invertible, Matrix.mul_one]; abel
  have htr : 0 ≤ (B⁻¹ - A⁻¹ + A⁻¹ * (B - A) * A⁻¹).trace :=
    hlhs ▸ (hB.posSemidef.conjTranspose_mul_mul_same D).trace_nonneg
  simp only [Matrix.trace_add, Matrix.trace_sub] at htr; linarith

private lemma trace_inv_eq_sum_inv_eigenvalues {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    M⁻¹.trace = ∑ i : ι, (hM.isHermitian.eigenvalues i)⁻¹ := by
  let U : Matrix ι ι ℝ := (hM.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
  let lam := hM.isHermitian.eigenvalues
  have hU_self : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hM.isHermitian.eigenvectorUnitary
  have hself_U : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary
  have hspec : M = U * diagonal lam * Uᴴ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hM.isHermitian.spectral_theorem
  have hMinv : M⁻¹ = U * diagonal (fun i ↦ (lam i)⁻¹) * Uᴴ := Matrix.inv_eq_right_inv <| by
    rw [hspec]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hself_U, Matrix.one_mul, ← Matrix.mul_assoc (diagonal lam),
      Matrix.diagonal_mul_diagonal, show diagonal (fun i ↦ lam i * (lam i)⁻¹) = 1 by
        rw [← Matrix.diagonal_one]; congr 1; ext i
        exact mul_inv_cancel₀ (hM.eigenvalues_pos i).ne', Matrix.one_mul, hU_self]
  rw [hMinv, Matrix.trace_mul_cycle, hself_U, Matrix.one_mul, Matrix.trace_diagonal]

private lemma det_ge_of_trace_inv_le [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {C : ℝ} (hC : M⁻¹.trace ≤ C) : C⁻¹ ^ Fintype.card ι ≤ M.det := by
  have hC_pos : 0 < C := lt_of_lt_of_le hM.inv.trace_pos hC
  have heig_ge (i : ι) : C⁻¹ ≤ hM.isHermitian.eigenvalues i :=
    (inv_le_comm₀ (hM.eigenvalues_pos i) hC_pos).mp <|
      ((trace_inv_eq_sum_inv_eigenvalues hM) ▸ Finset.single_le_sum
        (fun j _ ↦ inv_nonneg.mpr (hM.eigenvalues_pos j).le) (Finset.mem_univ i)).trans hC
  rw [show M.det = ∏ i : ι, hM.isHermitian.eigenvalues i by
    simpa using hM.isHermitian.det_eq_prod_eigenvalues, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ inv_nonneg.mpr hC_pos.le) fun i _ ↦ heig_ge i

/-- Directional derivative of `t ↦ ((1 - t) • A + t • B)⁻¹` at `t = 0`. -/
theorem PosDef.hasDerivAt_inv_segment {A : Matrix ι ι ℝ} (hA : A.PosDef) (B : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((1 - t) • A + t • B)⁻¹) (-(A⁻¹ * (B - A) * A⁻¹)) 0 := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.l2OpNormedAlgebraReal
  obtain ⟨u, hu⟩ := hA.isUnit
  have hd : HasDerivAt (fun t : ℝ ↦ (1 - t) • A + t • B) (B - A) 0 :=
    (HasDerivAt.const_add A (by simpa only [one_smul, id_eq] using
      (hasDerivAt_id (0 : ℝ)).smul_const (B - A))).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by module)
  have hi := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq 0 hd (by simp [hu])
  simpa only [Function.comp_def, ← Matrix.nonsing_inv_eq_ringInverse,
    ContinuousLinearMap.mulLeftRight_apply, show ((u⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ) = A⁻¹
      by rw [← Ring.inverse_unit, hu, ← Matrix.nonsing_inv_eq_ringInverse]] using! hi

/-- Directional derivative of `t ↦ ((1 - t) • A + t • B)⁻¹.trace` at `t = 0`. -/
theorem PosDef.hasDerivAt_trace_inv_segment {A : Matrix ι ι ℝ} (hA : A.PosDef) (B : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((1 - t) • A + t • B)⁻¹.trace) (-((A⁻¹ * (B - A) * A⁻¹).trace)) 0 := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.l2OpNormedAlgebraReal
  let trCLM : Matrix ι ι ℝ →L[ℝ] ℝ := ⟨traceLinearMap ι ℝ ℝ, continuous_id.matrix_trace⟩
  have htr : ∀ M : Matrix ι ι ℝ, trCLM M = M.trace := fun _ ↦ rfl
  simpa only [Function.comp_def, htr, Matrix.trace_neg] using!
    trCLM.hasFDerivAt.comp_hasDerivAt 0 (hA.hasDerivAt_inv_segment B)

end TraceInvConvexity

end Matrix

/-! ### 2. Locally $A$-Optimal Designs and the Equivalence Theorem -/

namespace ProbabilityTheory

section AOptimality

variable {X ι : Type*}

/-- A discrete design `ξ_star` is locally $A$-optimal for `f : X → ι → ℝ` if
`(infoMatrix f ξ_star).PosDef` and `(infoMatrix f ξ_star)⁻¹.trace ≤ (infoMatrix f ξ)⁻¹.trace`
for every `ξ` with `(infoMatrix f ξ).PosDef`. -/
def IsLocallyAOptimal [Fintype ι] [DecidableEq ι] (f : X → ι → ℝ) (ξ_star : DiscreteDesign X) :
    Prop := (infoMatrix f ξ_star).PosDef ∧
  ∀ ξ : DiscreteDesign X, (infoMatrix f ξ).PosDef →
    (infoMatrix f ξ_star)⁻¹.trace ≤ (infoMatrix f ξ)⁻¹.trace

theorem isLocallyAOptimal_def [Fintype ι] [DecidableEq ι] (f : X → ι → ℝ)
    (ξ_star : DiscreteDesign X) : IsLocallyAOptimal f ξ_star ↔ (infoMatrix f ξ_star).PosDef ∧
      ∀ ξ : DiscreteDesign X, (infoMatrix f ξ).PosDef →
        (infoMatrix f ξ_star)⁻¹.trace ≤ (infoMatrix f ξ)⁻¹.trace := Iff.rfl

@[simp, grind =] theorem isLocallyAOptimal_iff [Fintype ι] [DecidableEq ι] (f : X → ι → ℝ)
    (ξ_star : DiscreteDesign X) : IsLocallyAOptimal f ξ_star ↔ (infoMatrix f ξ_star).PosDef ∧
      ∀ ξ : DiscreteDesign X, (infoMatrix f ξ).PosDef →
        (infoMatrix f ξ_star)⁻¹.trace ≤ (infoMatrix f ξ)⁻¹.trace := Iff.rfl

private lemma dotProduct_inv_mulVec_inv_mulVec [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) (v : ι → ℝ) :
    v ⬝ᵥ (M⁻¹ *ᵥ (M⁻¹ *ᵥ v)) = (M⁻¹ *ᵥ v) ⬝ᵥ (M⁻¹ *ᵥ v) := by
  have hsym : (M⁻¹)ᵀ = M⁻¹ := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM.inv
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym]

/-- Trace expansion of `M⁻¹ * infoMatrix f ξ * M⁻¹`. -/
theorem trace_inv_mul_infoMatrix_mul_inv [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (f : X → ι → ℝ) (ξ : DiscreteDesign X) : (M⁻¹ * infoMatrix f ξ * M⁻¹).trace =
      ∑ x ∈ ξ.support, ξ x * (f x ⬝ᵥ (M⁻¹ *ᵥ (M⁻¹ *ᵥ f x))) := by
  rw [Matrix.trace_mul_cycle, trace_mul_infoMatrix]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.mulVec_mulVec]

/-- Hermitian norm-squared trace expansion of `M⁻¹ * infoMatrix f ξ * M⁻¹`. -/
theorem trace_inv_mul_infoMatrix_mul_inv_of_isHermitian [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (f : X → ι → ℝ) (ξ : DiscreteDesign X) :
    (M⁻¹ * infoMatrix f ξ * M⁻¹).trace =
      ∑ x ∈ ξ.support, ξ x * ((M⁻¹ *ᵥ f x) ⬝ᵥ (M⁻¹ *ᵥ f x)) := by
  rw [trace_inv_mul_infoMatrix_mul_inv]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [dotProduct_inv_mulVec_inv_mulVec hM]

/-- Exact $A$-optimality trace identity for positive-definite `infoMatrix f ξ`. -/
theorem sum_quadForm_sq_inv_infoMatrix_eq_trace_inv [Fintype ι] [DecidableEq ι]
    (f : X → ι → ℝ) (ξ : DiscreteDesign X) (hpos : (infoMatrix f ξ).PosDef) :
    ∑ x ∈ ξ.support, ξ x * (((infoMatrix f ξ)⁻¹ *ᵥ f x) ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ f x)) =
      (infoMatrix f ξ)⁻¹.trace := by
  rw [← trace_inv_mul_infoMatrix_mul_inv_of_isHermitian hpos.isHermitian,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hpos.det_pos.ne'), Matrix.one_mul]

/-- **Design-averaging form of the $A$-optimality equivalence theorem**. -/
theorem isLocallyAOptimal_iff_trace_inv_mul_infoMatrix_inv_le_one [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (f : X → ι → ℝ) {ξ_star : DiscreteDesign X}
    (hpos : (infoMatrix f ξ_star).PosDef) :
    IsLocallyAOptimal f ξ_star ↔ ∀ ξ : DiscreteDesign X,
      ((infoMatrix f ξ_star)⁻¹ * infoMatrix f ξ * (infoMatrix f ξ_star)⁻¹).trace /
        (infoMatrix f ξ_star)⁻¹.trace ≤ 1 := by
  set M := infoMatrix f ξ_star; have htr_pos := hpos.inv.trace_pos
  have hMinv_M : M⁻¹ * M * M⁻¹ = M⁻¹ := by
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hpos.det_pos.ne'), Matrix.one_mul]
  constructor
  · intro hopt ξ; let B := infoMatrix f ξ
    have hge0 : 0 ≤ -((M⁻¹ * (B - M) * M⁻¹).trace) := by
      refine ge_of_tendsto
        (Matrix.PosDef.hasDerivAt_trace_inv_segment hpos B).tendsto_slope_zero_right ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hmix_pos : (infoMatrix f (DiscreteDesign.mix ξ_star ξ ht.1.le ht.2.le)).PosDef := by
        rw [infoMatrix_mix]; exact (hpos.smul (sub_pos.mpr ht.2)).add_posSemidef
          ((infoMatrix_posSemidef f ξ).smul ht.1.le)
      have hle := (isLocallyAOptimal_iff f ξ_star).mp hopt |>.2
        (DiscreteDesign.mix ξ_star ξ ht.1.le ht.2.le) hmix_pos
      rw [infoMatrix_mix] at hle
      simpa only [zero_add, sub_zero, one_smul, zero_smul, add_zero, smul_eq_mul] using
        mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr hle)
    rw [Matrix.mul_sub, Matrix.sub_mul, hMinv_M, Matrix.trace_sub] at hge0
    exact (div_le_one htr_pos).mpr (by linarith)
  · intro hbound; rw [isLocallyAOptimal_iff]; refine ⟨hpos, fun ξ hξ_pos ↦ ?_⟩
    have htr_le := (div_le_one htr_pos).mp (hbound ξ)
    have htan := Matrix.PosDef.trace_inv_sub_trace_inv_mul_le hpos hξ_pos
    rw [Matrix.mul_sub, Matrix.sub_mul, hMinv_M, Matrix.trace_sub] at htan; linarith

/-- **$A$-optimality equivalence theorem (pointwise form)**. -/
theorem isLocallyAOptimal_iff_quadForm_sq_le_trace_inv [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (f : X → ι → ℝ) {ξ_star : DiscreteDesign X} (hpos : (infoMatrix f ξ_star).PosDef) :
    IsLocallyAOptimal f ξ_star ↔ ∀ x : X,
      (f x ⬝ᵥ ((infoMatrix f ξ_star)⁻¹ *ᵥ ((infoMatrix f ξ_star)⁻¹ *ᵥ f x))) /
        (infoMatrix f ξ_star)⁻¹.trace ≤ 1 := by
  set M := infoMatrix f ξ_star; have htr_pos := hpos.inv.trace_pos
  rw [isLocallyAOptimal_iff_trace_inv_mul_infoMatrix_inv_le_one f hpos]
  constructor
  · intro h x; have hdir := h (DiscreteDesign.dirac x)
    rwa [trace_inv_mul_infoMatrix_mul_inv, DiscreteDesign.dirac_support, Finset.sum_singleton,
      DiscreteDesign.dirac_apply_self, one_mul] at hdir
  · intro h ξ; rw [trace_inv_mul_infoMatrix_mul_inv, div_le_one htr_pos]
    calc ∑ x ∈ ξ.support, ξ x * (f x ⬝ᵥ (M⁻¹ *ᵥ (M⁻¹ *ᵥ f x))) ≤
          ∑ x ∈ ξ.support, ξ x * M⁻¹.trace := Finset.sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_left ((div_le_one htr_pos).mp (h x)) (ξ.apply_nonneg x)
      _ = M⁻¹.trace := by rw [← Finset.sum_mul, ξ.sum_support_eq_one, one_mul]

/-- Uniqueness of the locally $A$-optimal information matrix. -/
theorem IsLocallyAOptimal.infoMatrix_eq [Fintype ι] [DecidableEq ι] {f : X → ι → ℝ}
    {ξ₁ ξ₂ : DiscreteDesign X} (h₁ : IsLocallyAOptimal f ξ₁) (h₂ : IsLocallyAOptimal f ξ₂) :
    infoMatrix f ξ₁ = infoMatrix f ξ₂ := by
  rw [isLocallyAOptimal_iff] at h₁ h₂
  by_contra hne; have htr_eq := le_antisymm (h₁.2 ξ₂ h₂.1) (h₂.2 ξ₁ h₁.1)
  let ξm := DiscreteDesign.mix ξ₁ ξ₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hMm : infoMatrix f ξm = (1 / 2 : ℝ) • infoMatrix f ξ₁ + (1 / 2 : ℝ) • infoMatrix f ξ₂ := by
    rw [infoMatrix_mix, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  have hMm_pos : (infoMatrix f ξm).PosDef := hMm ▸
    (h₁.1.smul (by norm_num : (0 : ℝ) < 1 / 2)).add (h₂.1.smul (by norm_num : (0 : ℝ) < 1 / 2))
  have hstrict := h₁.1.trace_inv_convex_combination_lt h₂.1 hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [← hMm, htr_eq] at hstrict; linarith [h₂.2 ξm hMm_pos]

private lemma isClosed_posSemidef_set [Finite ι] :
    IsClosed {M : Matrix ι ι ℝ | M.PosSemidef} := by
  let _ := Fintype.ofFinite ι
  have heq : {M : Matrix ι ι ℝ | M.PosSemidef} = {M : Matrix ι ι ℝ | M.IsHermitian} ∩
      ⋂ x : ι → ℝ, {M : Matrix ι ι ℝ | 0 ≤ x ⬝ᵥ (M *ᵥ x)} := by
    ext M; simp [Matrix.posSemidef_iff_dotProduct_mulVec, star_trivial]
  rw [heq]; refine (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter
    (isClosed_iInter fun x ↦ isClosed_le continuous_const ?_)
  simp only [dotProduct, Matrix.mulVec]; fun_prop

/-- **Existence of a locally $A$-optimal design** on a compact design space. -/
theorem exists_isLocallyAOptimal_of_compact [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [Fintype ι] [DecidableEq ι] (f : X → ι → ℝ) (hf : Continuous f)
    (hspan : Submodule.span ℝ (Set.range f) = ⊤) :
    ∃ ξ_star : DiscreteDesign X, IsLocallyAOptimal f ξ_star := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    obtain ⟨x₀⟩ := ‹Nonempty X›
    refine ⟨DiscreteDesign.dirac x₀, (isLocallyAOptimal_iff _ _).mpr
      ⟨Matrix.posDef_iff_dotProduct_mulVec.mpr
        ⟨infoMatrix_isHermitian f _, fun _ hv ↦ absurd (Subsingleton.elim _ 0) hv⟩,
       fun ξ _ ↦ ?_⟩⟩
    simp [Matrix.trace, Finset.univ_eq_empty]
  | inr hι_ne =>
    let Φ : X → Matrix ι ι ℝ := fun x ↦ elemInfoMatrix (f x)
    have hΦ_cont : Continuous Φ := continuous_matrix fun i j ↦
      ((continuous_apply i).comp hf).mul ((continuous_apply j).comp hf)
    let K := convexHull ℝ (Set.range Φ)
    have hM_mem_K (ξ : DiscreteDesign X) : infoMatrix f ξ ∈ K :=
      (convex_convexHull ℝ _).sum_mem (fun x _ ↦ ξ.apply_nonneg x) ξ.sum_support_eq_one
        fun x _ ↦ subset_convexHull ℝ _ ⟨x, rfl⟩
    obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℝ (Set.range f)
    have hs_top : Submodule.span ℝ (Set.range ((↑) : s → ι → ℝ)) = ⊤ := by
      simpa [Subtype.range_coe] using hs_span.trans hspan
    have _ := Module.Finite.finite_basis (Module.Basis.mk hs_li (le_of_eq hs_top.symm))
    let _ := Fintype.ofFinite s
    have hs_ne : Nonempty s := by
      by_contra hs_empty; have _ := not_nonempty_iff.mp hs_empty; obtain ⟨i₀⟩ := hι_ne
      have hv_mem : (Pi.single i₀ (1 : ℝ) : ι → ℝ) ∈
          Submodule.span ℝ (Set.range ((↑) : s → ι → ℝ)) := hs_top ▸ Submodule.mem_top
      rw [Set.range_eq_empty ((↑) : s → ι → ℝ), Submodule.span_empty, Submodule.mem_bot] at hv_mem
      simpa using congrFun hv_mem i₀
    choose x_s hx_s using fun u : s ↦ hs_sub u.property
    let e := (Fintype.equivFin s).symm
    let ξ₀ := DiscreteDesign.empiricalFin Fintype.card_pos fun i ↦ x_s (e i)
    have hξ₀_pos : (infoMatrix f ξ₀).PosDef := by
      let _ := Classical.decEq X
      rw [infoMatrix_posDef_iff_span_eq_top, DiscreteDesign.empiricalFin_support, eq_top_iff]
      intro v _; refine Submodule.span_mono ?_ (hs_top ▸ Submodule.mem_top : v ∈ _)
      rintro _ ⟨u, rfl⟩; rw [Finset.coe_image, Set.mem_image]
      exact ⟨x_s u, ⟨e.symm u, Finset.mem_univ _, by simp⟩, hx_s u⟩
    set C₀ := (infoMatrix f ξ₀)⁻¹.trace; let δ := C₀⁻¹ ^ Fintype.card ι
    have hδ_pos := pow_pos (inv_pos.mpr hξ₀_pos.inv.trace_pos) (Fintype.card ι)
    let K₀ := K ∩ ({M : Matrix ι ι ℝ | M.PosSemidef} ∩ {M : Matrix ι ι ℝ | δ ≤ M.det})
    have hK₀_cpt : IsCompact K₀ := ((isCompact_range hΦ_cont).convexHull).inter_right
      (isClosed_posSemidef_set.inter (isClosed_le continuous_const continuous_id.matrix_det))
    have hM₀_K₀ : infoMatrix f ξ₀ ∈ K₀ :=
      ⟨hM_mem_K ξ₀, hξ₀_pos.posSemidef, Matrix.det_ge_of_trace_inv_le hξ₀_pos le_rfl⟩
    obtain ⟨M_star, hM_star_K₀, hM_star_min⟩ := hK₀_cpt.exists_isMinOn ⟨_, hM₀_K₀⟩ fun M hM ↦
      (continuous_id.matrix_trace.continuousAt.comp
        (continuousAt_id.matrix_inv (lt_of_lt_of_le hδ_pos hM.2.2).ne')).continuousWithinAt
    have hM_star_pos : M_star.PosDef :=
      hM_star_K₀.2.1.posDef_iff_det_ne_zero.mpr (lt_of_lt_of_le hδ_pos hM_star_K₀.2.2).ne'
    obtain ⟨κ, _, w, z, hw0, hw1, hz, hM_eq⟩ :=
      (mem_convexHull_iff_exists_fintype (R := ℝ)).mp hM_star_K₀.1
    choose x_c hx_c using fun i : κ ↦ hz i
    let ξ_star := DiscreteDesign.finsetComb Finset.univ w (fun i ↦ DiscreteDesign.dirac (x_c i))
      (fun i _ ↦ hw0 i) hw1
    have hξ_star_eq : infoMatrix f ξ_star = M_star := by
      rw [infoMatrix_finsetComb, ← hM_eq]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [infoMatrix_dirac]; exact congrArg (w i • ·) (hx_c i)
    refine ⟨ξ_star, (isLocallyAOptimal_iff _ _).mpr ⟨hξ_star_eq ▸ hM_star_pos, fun ξ hξ_pos ↦ ?_⟩⟩
    rw [hξ_star_eq]; by_cases hle : (infoMatrix f ξ)⁻¹.trace ≤ C₀
    · exact hM_star_min ⟨hM_mem_K ξ, hξ_pos.posSemidef, Matrix.det_ge_of_trace_inv_le hξ_pos hle⟩
    · push Not at hle; exact (hM_star_min hM₀_K₀).trans hle.le

end AOptimality

/-! ### 3. Concrete Non-Vacuity Witnesses -/

section AOptimalWitnesses

/-- Positive and negative witnesses for `IsLocallyAOptimal` on `Fin 2`. -/
theorem exists_isLocallyAOptimal_witnesses :
    ∃ (f : Fin 2 → Fin 2 → ℝ) (ξ_opt ξ_bad : DiscreteDesign (Fin 2)),
      IsLocallyAOptimal f ξ_opt ∧ (infoMatrix f ξ_bad).PosDef ∧ ¬ IsLocallyAOptimal f ξ_bad := by
  let f : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else 0
  let ξ_opt := DiscreteDesign.empiricalFin (by norm_num : 0 < 2) id
  let ξ_bad := DiscreteDesign.mix (DiscreteDesign.dirac (0 : Fin 2))
    (DiscreteDesign.dirac (1 : Fin 2)) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hM_opt : infoMatrix f ξ_opt = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [infoMatrix_empiricalFin]; ext i j
    fin_cases i <;> fin_cases j <;> simp [f, Fin.sum_univ_two, elemInfoMatrix_apply]
  have hopt_pos : (infoMatrix f ξ_opt).PosDef :=
    hM_opt ▸ Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2)
  have hinv_opt : (infoMatrix f ξ_opt)⁻¹ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    Matrix.inv_eq_right_inv <| by
      rw [hM_opt, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
  have hopt : IsLocallyAOptimal f ξ_opt := by
    rw [isLocallyAOptimal_iff_quadForm_sq_le_trace_inv f hopt_pos]; intro x
    rw [hinv_opt, Matrix.trace_smul, Matrix.trace_one]
    fin_cases x <;> simp [f, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hM_bad : infoMatrix f ξ_bad = Matrix.diagonal ![(3 / 4 : ℝ), 1 / 4] := by
    rw [infoMatrix_mix, infoMatrix_dirac, infoMatrix_dirac]; ext i j
    fin_cases i <;> fin_cases j <;> simp [f, elemInfoMatrix_apply]; norm_num
  have hbad_pos : (infoMatrix f ξ_bad).PosDef := by
    rw [hM_bad, Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hinv_bad : (infoMatrix f ξ_bad)⁻¹ = Matrix.diagonal ![(4 / 3 : ℝ), 4] :=
    Matrix.inv_eq_right_inv <| by
      rw [hM_bad, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext i; fin_cases i <;> norm_num
  refine ⟨f, ξ_opt, ξ_bad, hopt, hbad_pos, fun h ↦ ?_⟩
  have hle := ((isLocallyAOptimal_iff f ξ_bad).mp h).2 ξ_opt hopt_pos
  rw [hinv_opt, hinv_bad, Matrix.trace_smul, Matrix.trace_one, Matrix.trace_diagonal] at hle
  norm_num [Fin.sum_univ_two] at hle

end AOptimalWitnesses

end ProbabilityTheory
