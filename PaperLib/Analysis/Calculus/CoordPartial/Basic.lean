module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.Basic

import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Coordinate Partial Derivatives on $\mathbb{R}^N$

This module develops first-order coordinate partial derivatives `coordPartial F i x` for maps
`F : (Fin N → ℝ) → E` valued in a real normed space `E`, together with algebraic calculus rules,
Fréchet derivative and `ContDiffOn` bridges, Schwarz–Clairaut mixed-partial symmetry, constancy on
open convex boxes, and matrix-inverse coordinate differentiation.

## Main declarations

* `coordPartial`, `coordPartial_def`: first-order partial derivative of `F : (Fin N → ℝ) → E`
  along the `i`-th coordinate at `x`, defined as `deriv (fun t ↦ F (Function.update x i t)) (x i)`.
* `coordPartial_const`, `coordPartial_apply`, `coordPartial_add`, `coordPartial_sub`,
  `coordPartial_neg`, `coordPartial_smul`, `coordPartial_mul`, `coordPartial_div`,
  `coordPartial_inv`, `coordPartial_transpose`, `coordPartial_matrix_mul`, `coordPartial_inner`,
  `coordPartial_dotProduct`: `@[simp]` coordinate partial differentiation rules for constants,
  coordinate projections, vector-space operations, scalar products and quotients, matrix transposes
  and products, Euclidean inner products, and `Fin M → ℝ` dot products.
* `coordPartial_congr_of_eventuallyEq`, `coordPartial_congrOn`: slice germ and open-set congruence.
* `coordLinearMap`, `HasFDerivAt.coordPartial_eq`, `HasFDerivAt.apply_eq_sum_coordPartial`,
  `ContDiffOn.coordPartial_eq_fderiv`, `ContDiffOn.coordPartial`,
  `ContDiffOn.hasFDerivAt_of_coordPartial`: bridges between coordinate partial derivatives, Fréchet
  derivatives, and `ContDiffOn` regularity.
* `coordPartial_comm`: Schwarz–Clairaut symmetry of mixed second coordinate partial derivatives for
  `C²` maps on open sets.
* `eq_update_of_coordPartial_eq_zero`, `eq_const_of_forall_coordPartial_eq_zero`: constancy along
  coordinates and on open convex boxes `Set.univ.pi I`.
* `coordPartial_matrix_inv`: coordinate partial derivative of nonsingular matrix inverses
  `(B y)⁻¹`.
* `quadWitness3`, `coordPartial_comm_quadWitness3`, `coordPartial_matrix_inv_witness`,
  `peanoWitness`, `not_coordPartial_comm_peanoWitness`,
  `not_eq_const_nonconvex_witness`: non-vacuity and sharpness witnesses.

## References

* Adam Doliwa, *Bäcklund transformations as integrable discretization. The geometric approach*,
  arXiv:2308.15959 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Matrix Set
open scoped ContDiff RealInnerProductSpace Topology

namespace CoordPartial

/-! ### 1. Definition, Congruence, and `@[simp]` Calculus Rules -/

section CoreDefs

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First-order coordinate partial derivative of `F : (Fin N → ℝ) → E` in the `i`-th coordinate
at `x : Fin N → ℝ`, defined as the ordinary derivative of the slice `t ↦ F (Function.update x i t)`
at `x i`. Takes the totalized fallback value `0` when the slice is not differentiable at `x i`. -/
noncomputable def coordPartial (F : (Fin N → ℝ) → E) (i : Fin N) (x : Fin N → ℝ) : E :=
  deriv (fun t ↦ F (Function.update x i t)) (x i)

/-- Definitional unfolding of `coordPartial`. -/
theorem coordPartial_def (F : (Fin N → ℝ) → E) (i : Fin N) (x : Fin N → ℝ) :
    coordPartial F i x = deriv (fun t ↦ F (Function.update x i t)) (x i) := rfl

/-- If two functions agree eventually along the `i`-th coordinate line through `x`, they have the
same `i`-th coordinate partial derivative at `x`. -/
theorem coordPartial_congr_of_eventuallyEq {F G : (Fin N → ℝ) → E} {i : Fin N} {x : Fin N → ℝ}
    (h : (fun t ↦ F (Function.update x i t)) =ᶠ[𝓝 (x i)] fun t ↦ G (Function.update x i t)) :
    coordPartial F i x = coordPartial G i x :=
  h.deriv_eq

/-- If two functions agree on an open set `U` containing `x`, they have the same `i`-th coordinate
partial derivative at `x`. -/
theorem coordPartial_congrOn {U : Set (Fin N → ℝ)} (hU : IsOpen U) {F G : (Fin N → ℝ) → E}
    {i : Fin N} {x : Fin N → ℝ} (hx : x ∈ U) (h : EqOn F G U) :
    coordPartial F i x = coordPartial G i x := by
  refine coordPartial_congr_of_eventuallyEq ?_
  have hcont : ContinuousAt (fun t ↦ Function.update x i t) (x i) :=
    (hasDerivAt_update x i (x i)).continuousAt
  have hmem : {t : ℝ | Function.update x i t ∈ U} ∈ 𝓝 (x i) :=
    hcont.preimage_mem_nhds (by simpa using hU.mem_nhds hx)
  filter_upwards [hmem] with t ht
  exact h ht

@[simp]
theorem coordPartial_const (c : E) (i : Fin N) (x : Fin N → ℝ) :
    coordPartial (fun _ ↦ c) i x = 0 := by
  simp [coordPartial_def]

@[simp]
theorem coordPartial_apply (j i : Fin N) (x : Fin N → ℝ) :
    coordPartial (fun y ↦ y j) i x = if j = i then 1 else 0 := by
  classical
  rw [coordPartial_def]
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

@[simp]
theorem coordPartial_add {F G : (Fin N → ℝ) → E} {i : Fin N} {x : Fin N → ℝ}
    (hF : DifferentiableAt ℝ (fun t ↦ F (Function.update x i t)) (x i))
    (hG : DifferentiableAt ℝ (fun t ↦ G (Function.update x i t)) (x i)) :
    coordPartial (fun y ↦ F y + G y) i x = coordPartial F i x + coordPartial G i x :=
  deriv_fun_add hF hG

@[simp]
theorem coordPartial_sub {F G : (Fin N → ℝ) → E} {i : Fin N} {x : Fin N → ℝ}
    (hF : DifferentiableAt ℝ (fun t ↦ F (Function.update x i t)) (x i))
    (hG : DifferentiableAt ℝ (fun t ↦ G (Function.update x i t)) (x i)) :
    coordPartial (fun y ↦ F y - G y) i x = coordPartial F i x - coordPartial G i x :=
  deriv_fun_sub hF hG

@[simp]
theorem coordPartial_neg (F : (Fin N → ℝ) → E) (i : Fin N) (x : Fin N → ℝ) :
    coordPartial (fun y ↦ -F y) i x = -coordPartial F i x :=
  deriv.neg

@[simp]
theorem coordPartial_smul {c : (Fin N → ℝ) → ℝ} {F : (Fin N → ℝ) → E} {i : Fin N} {x : Fin N → ℝ}
    (hc : DifferentiableAt ℝ (fun t ↦ c (Function.update x i t)) (x i))
    (hF : DifferentiableAt ℝ (fun t ↦ F (Function.update x i t)) (x i)) :
    coordPartial (fun y ↦ c y • F y) i x =
      coordPartial c i x • F x + c x • coordPartial F i x := by
  have heq : (fun t ↦ c (Function.update x i t) • F (Function.update x i t)) =
      (fun t ↦ c (Function.update x i t)) • fun t ↦ F (Function.update x i t) := rfl
  rw [coordPartial_def, heq, deriv_smul hc hF, add_comm]
  simp [coordPartial_def]

/-- Constant scalar multiple rule for `coordPartial`. -/
theorem coordPartial_const_smul (c : ℝ) (F : (Fin N → ℝ) → E) (i : Fin N) (x : Fin N → ℝ) :
    coordPartial (fun y ↦ c • F y) i x = c • coordPartial F i x :=
  deriv_const_smul_field c (fun t ↦ F (Function.update x i t))

end CoreDefs

section ScalarAndVectorRules

variable {N : ℕ}

@[simp]
theorem coordPartial_mul {F G : (Fin N → ℝ) → ℝ} {i : Fin N} {x : Fin N → ℝ}
    (hF : DifferentiableAt ℝ (fun t ↦ F (Function.update x i t)) (x i))
    (hG : DifferentiableAt ℝ (fun t ↦ G (Function.update x i t)) (x i)) :
    coordPartial (fun y ↦ F y * G y) i x =
      coordPartial F i x * G x + F x * coordPartial G i x := by
  simpa [coordPartial_def] using deriv_fun_mul hF hG

@[simp]
theorem coordPartial_div {F G : (Fin N → ℝ) → ℝ} {i : Fin N} {x : Fin N → ℝ}
    (hF : DifferentiableAt ℝ (fun t ↦ F (Function.update x i t)) (x i))
    (hG : DifferentiableAt ℝ (fun t ↦ G (Function.update x i t)) (x i))
    (hx : G x ≠ 0) :
    coordPartial (fun y ↦ F y / G y) i x =
      (coordPartial F i x * G x - F x * coordPartial G i x) / G x ^ 2 := by
  simpa [coordPartial_def] using deriv_fun_div hF hG (by simpa using hx)

@[simp]
theorem coordPartial_inv {F : (Fin N → ℝ) → ℝ} {i : Fin N} {x : Fin N → ℝ}
    (hF : DifferentiableAt ℝ (fun t ↦ F (Function.update x i t)) (x i))
    (hx : F x ≠ 0) :
    coordPartial (fun y ↦ (F y)⁻¹) i x = -coordPartial F i x / F x ^ 2 := by
  simpa [coordPartial_def] using deriv_fun_inv'' hF (by simpa using hx)

/-- Power rule for `coordPartial` of a real-valued map. -/
theorem coordPartial_pow {F : (Fin N → ℝ) → ℝ} {i : Fin N} {x : Fin N → ℝ} (m : ℕ)
    (hF : DifferentiableAt ℝ (fun t ↦ F (Function.update x i t)) (x i)) :
    coordPartial (fun y ↦ F y ^ m) i x = (m : ℝ) * F x ^ (m - 1) * coordPartial F i x := by
  simpa [coordPartial_def] using deriv_fun_pow hF m

/-- Chain rule for `coordPartial` under scalar post-composition `g ∘ F`. -/
theorem coordPartial_comp_scalar {g : ℝ → ℝ} {F : (Fin N → ℝ) → ℝ} {i : Fin N} {x : Fin N → ℝ}
    (hg : DifferentiableAt ℝ g (F x))
    (hF : DifferentiableAt ℝ (fun t ↦ F (Function.update x i t)) (x i)) :
    coordPartial (fun y ↦ g (F y)) i x = deriv g (F x) * coordPartial F i x := by
  have hg' : DifferentiableAt ℝ g (F (Function.update x i (x i))) := by simpa using hg
  simpa [coordPartial_def, Function.comp_def] using deriv_comp (x i) hg' hF

section MatrixCalculusRules

open scoped Matrix.Norms.Operator

private noncomputable def matEntryCLM {K L : Type*} [Fintype K] [Fintype L] (k : K) (l : L) :
    Matrix K L ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M k l
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun M ↦ by
      change ‖M k l‖ ≤ 1 * ‖M‖
      simpa only [one_mul] using Matrix.norm_apply_le_linfty_opNorm M k l

private noncomputable def matOfCLM {K L : Type*} [Fintype K] [Fintype L] :
    (K → L → ℝ) →L[ℝ] Matrix K L ℝ :=
  LinearMap.mkContinuous
    { toFun := Matrix.of
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (Fintype.card L)
    fun f ↦ by
      have hsup : ((Finset.univ : Finset K).sup fun k ↦ ∑ l : L, ‖f k l‖₊) ≤
          (Fintype.card L : NNReal) * ‖f‖₊ := by
        refine Finset.sup_le fun k _ ↦ ?_
        calc
          ∑ l : L, ‖f k l‖₊ ≤ ∑ _l : L, ‖f‖₊ :=
            Finset.sum_le_sum fun l _ ↦
              (nnNorm_le_pi_nnNorm (f k) l).trans (nnNorm_le_pi_nnNorm f k)
          _ = (Fintype.card L : NNReal) * ‖f‖₊ := by simp
      change ‖Matrix.of f‖ ≤ (Fintype.card L : ℝ) * ‖f‖
      rw [Matrix.linfty_opNorm_def]
      exact_mod_cast hsup

private theorem hasDerivAt_fintypeMatrix_iff_entrywise {K L : Type*} [Finite K] [Finite L]
    {A : ℝ → Matrix K L ℝ} {A' : Matrix K L ℝ} {s : ℝ} :
    HasDerivAt A A' s ↔ ∀ k l, HasDerivAt (fun t ↦ A t k l) (A' k l) s := by
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype L := Fintype.ofFinite L
  refine ⟨fun hA k l ↦ ?_, fun h_entry ↦ ?_⟩
  · exact (matEntryCLM k l).hasFDerivAt.comp_hasDerivAt s hA
  · have hpi : HasDerivAt (fun t k l ↦ A t k l) (fun k l ↦ A' k l) s :=
      hasDerivAt_pi.mpr fun k ↦ hasDerivAt_pi.mpr fun l ↦ h_entry k l
    exact (matOfCLM (K := K) (L := L)).hasFDerivAt.comp_hasDerivAt s hpi

@[simp]
theorem coordPartial_transpose {K L : Type*} [Fintype K] [Fintype L]
    (B : (Fin N → ℝ) → Matrix K L ℝ) (i : Fin N) (x : Fin N → ℝ) :
    coordPartial (fun y ↦ (B y)ᵀ) i x = (coordPartial B i x)ᵀ := by
  by_cases hdiff : ∀ k l, DifferentiableAt ℝ (fun t ↦ B (Function.update x i t) k l) (x i)
  · have hB : HasDerivAt (fun t ↦ B (Function.update x i t))
        (Matrix.of fun k l ↦ deriv (fun t ↦ B (Function.update x i t) k l) (x i)) (x i) :=
      hasDerivAt_fintypeMatrix_iff_entrywise.mpr fun k l ↦ (hdiff k l).hasDerivAt
    have hT : HasDerivAt (fun t ↦ (B (Function.update x i t))ᵀ)
        (Matrix.of fun k l ↦ deriv (fun t ↦ B (Function.update x i t) k l) (x i))ᵀ (x i) :=
      hasDerivAt_fintypeMatrix_iff_entrywise.mpr fun l k ↦ (hdiff k l).hasDerivAt
    exact hT.deriv.trans (congrArg Matrix.transpose hB.deriv.symm)
  · simp_rw [coordPartial_def]
    rw [deriv_zero_of_not_differentiableAt ?_, deriv_zero_of_not_differentiableAt ?_,
      Matrix.transpose_zero]
    · intro h
      exact hdiff fun k l ↦
        (hasDerivAt_fintypeMatrix_iff_entrywise.mp h.hasDerivAt k l).differentiableAt
    · intro h
      exact hdiff fun k l ↦
        (hasDerivAt_fintypeMatrix_iff_entrywise.mp h.hasDerivAt l k).differentiableAt

@[simp]
theorem coordPartial_matrix_mul {K L M : Type*} [Fintype K] [Fintype L] [Fintype M]
    {A : (Fin N → ℝ) → Matrix K L ℝ} {B : (Fin N → ℝ) → Matrix L M ℝ}
    {i : Fin N} {x : Fin N → ℝ}
    (hA : DifferentiableAt ℝ (fun t ↦ A (Function.update x i t)) (x i))
    (hB : DifferentiableAt ℝ (fun t ↦ B (Function.update x i t)) (x i)) :
    coordPartial (fun y ↦ A y * B y) i x =
      coordPartial A i x * B x + A x * coordPartial B i x := by
  have hAe : ∀ k l, HasDerivAt (fun t ↦ A (Function.update x i t) k l)
      (coordPartial A i x k l) (x i) :=
    hasDerivAt_fintypeMatrix_iff_entrywise.mp hA.hasDerivAt
  have hBe : ∀ l m, HasDerivAt (fun t ↦ B (Function.update x i t) l m)
      (coordPartial B i x l m) (x i) :=
    hasDerivAt_fintypeMatrix_iff_entrywise.mp hB.hasDerivAt
  have hmul : HasDerivAt (fun t ↦ A (Function.update x i t) * B (Function.update x i t))
      (coordPartial A i x * B x + A x * coordPartial B i x) (x i) := by
    rw [hasDerivAt_fintypeMatrix_iff_entrywise]
    intro k m
    simp only [Matrix.mul_apply, Matrix.add_apply]
    rw [← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun l _ ↦ by
      simpa [smul_eq_mul, add_comm] using (hAe k l).fun_smul (hBe l m)
  exact hmul.deriv

end MatrixCalculusRules

@[simp]
theorem coordPartial_inner {M : ℕ} {F G : (Fin N → ℝ) → EuclideanSpace ℝ (Fin M)}
    {i : Fin N} {x : Fin N → ℝ}
    (hF : DifferentiableAt ℝ (fun t ↦ F (Function.update x i t)) (x i))
    (hG : DifferentiableAt ℝ (fun t ↦ G (Function.update x i t)) (x i)) :
    coordPartial (fun y ↦ ⟪F y, G y⟫) i x =
      ⟪coordPartial F i x, G x⟫ + ⟪F x, coordPartial G i x⟫ := by
  rw [coordPartial_def, deriv_inner_apply (𝕜 := ℝ) hF hG, add_comm]
  simp [coordPartial_def]

@[simp]
theorem coordPartial_dotProduct {M : ℕ} {F G : (Fin N → ℝ) → (Fin M → ℝ)}
    {i : Fin N} {x : Fin N → ℝ}
    (hF : DifferentiableAt ℝ (fun t ↦ F (Function.update x i t)) (x i))
    (hG : DifferentiableAt ℝ (fun t ↦ G (Function.update x i t)) (x i)) :
    coordPartial (fun y ↦ F y ⬝ᵥ G y) i x =
      coordPartial F i x ⬝ᵥ G x + F x ⬝ᵥ coordPartial G i x := by
  have hterm : ∀ k : Fin M, HasDerivAt
      (fun t ↦ F (Function.update x i t) k * G (Function.update x i t) k)
      (coordPartial F i x k * G x k + F x k * coordPartial G i x k) (x i) := by
    intro k
    have hFk : HasDerivAt (fun t ↦ F (Function.update x i t) k) (coordPartial F i x k) (x i) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ ℝ) k).hasFDerivAt.comp_hasDerivAt
        (x i) hF.hasDerivAt
    have hGk : HasDerivAt (fun t ↦ G (Function.update x i t) k) (coordPartial G i x k) (x i) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ ℝ) k).hasFDerivAt.comp_hasDerivAt
        (x i) hG.hasDerivAt
    have hmul := hFk.fun_mul hGk
    simpa [coordPartial_def] using hmul
  have hsum : HasDerivAt
      (fun t ↦ ∑ k : Fin M, F (Function.update x i t) k * G (Function.update x i t) k)
      (∑ k : Fin M, (coordPartial F i x k * G x k + F x k * coordPartial G i x k)) (x i) :=
    HasDerivAt.fun_sum fun k _ ↦ hterm k
  rw [coordPartial_def]
  change deriv (fun t ↦ ∑ k : Fin M, F (Function.update x i t) k * G (Function.update x i t) k)
      (x i) = coordPartial F i x ⬝ᵥ G x + F x ⬝ᵥ coordPartial G i x
  rw [hsum.deriv]
  simp [dotProduct, Finset.sum_add_distrib]

end ScalarAndVectorRules

/-! ### 2. Bridges to Fréchet Derivatives and `ContDiffOn` -/

section FrechetBridge

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The continuous linear map `(Fin N → ℝ) →L[ℝ] E` sending `v` to `∑ i, v i • w i`. -/
noncomputable def coordLinearMap (w : Fin N → E) : (Fin N → ℝ) →L[ℝ] E :=
  ∑ i : Fin N, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).smulRight (w i)

@[simp]
theorem coordLinearMap_apply (w : Fin N → E) (v : Fin N → ℝ) :
    coordLinearMap w v = ∑ i, v i • w i := by
  simp [coordLinearMap]

/-- Evaluates `coordLinearMap w` on the `i`-th standard basis vector `Pi.single i 1`. -/
theorem coordLinearMap_single (w : Fin N → E) (i : Fin N) :
    coordLinearMap w (Pi.single i (1 : ℝ)) = w i := by
  classical
  simp [coordLinearMap_apply]

end FrechetBridge

end CoordPartial

section FrechetBridgeExt

open CoordPartial

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A Fréchet derivative of `F : (Fin N → ℝ) → E` at `x` induces the `i`-th coordinate slice
derivative `L (Pi.single i 1)` at `x i`. -/
theorem HasFDerivAt.hasDerivAt_update {F : (Fin N → ℝ) → E} {L : (Fin N → ℝ) →L[ℝ] E}
    {x : Fin N → ℝ} (hF : HasFDerivAt F L x) (i : Fin N) :
    HasDerivAt (fun t ↦ F (Function.update x i t)) (L (Pi.single i (1 : ℝ))) (x i) := by
  have hF' : HasFDerivAt F L (Function.update x i (x i)) := by simpa using hF
  exact hF'.comp_hasDerivAt (x i) (_root_.hasDerivAt_update x i (x i))

/-- A Fréchet derivative `L` of `F : (Fin N → ℝ) → E` at `x` evaluates on `Pi.single i 1` to
`CoordPartial.coordPartial F i x`. -/
theorem HasFDerivAt.coordPartial_eq {F : (Fin N → ℝ) → E} {L : (Fin N → ℝ) →L[ℝ] E}
    {i : Fin N} {x : Fin N → ℝ} (hF : HasFDerivAt F L x) :
    coordPartial F i x = L (Pi.single i (1 : ℝ)) :=
  (hF.hasDerivAt_update i).deriv

/-- Evaluates a Fréchet derivative `L` of `F` at `x` on any tangent vector `v : Fin N → ℝ` in
terms of the coordinate partial derivatives `CoordPartial.coordPartial F i x`. -/
theorem HasFDerivAt.apply_eq_sum_coordPartial {F : (Fin N → ℝ) → E} {L : (Fin N → ℝ) →L[ℝ] E}
    {x : Fin N → ℝ} (hF : HasFDerivAt F L x) (v : Fin N → ℝ) :
    L v = ∑ i, v i • coordPartial F i x := by
  classical
  have hv : v = ∑ i : Fin N, v i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_sum, map_smul, hF.coordPartial_eq]

/-- Identifies a Fréchet derivative `L` of `F` at `x` with `CoordPartial.coordLinearMap` of its
coordinate partial derivatives. -/
theorem HasFDerivAt.eq_coordLinearMap {F : (Fin N → ℝ) → E} {L : (Fin N → ℝ) →L[ℝ] E}
    {x : Fin N → ℝ} (hF : HasFDerivAt F L x) :
    L = coordLinearMap (fun i ↦ coordPartial F i x) := by
  ext v
  simp [hF.apply_eq_sum_coordPartial v]

/-- Each coordinate slice of a `C^n` map (`1 ≤ n`) on an open set `U` is differentiable at every
point `x ∈ U`. -/
theorem ContDiffOn.differentiableAt_update {n : WithTop ℕ∞} {U : Set (Fin N → ℝ)}
    {F : (Fin N → ℝ) → E} (hF : ContDiffOn ℝ n F U) (hU : IsOpen U) (hn : 1 ≤ n)
    {x : Fin N → ℝ} (hx : x ∈ U) (i : Fin N) :
    DifferentiableAt ℝ (fun t ↦ F (Function.update x i t)) (x i) :=
  (((hF.contDiffAt (hU.mem_nhds hx)).differentiableAt
    (ne_of_gt (lt_of_lt_of_le zero_lt_one hn))).hasFDerivAt.hasDerivAt_update i).differentiableAt

/-- On an open set `U`, the `i`-th coordinate partial derivative of a `C^n` map (`1 ≤ n`) equals
its Fréchet derivative evaluated on `Pi.single i 1`. -/
theorem ContDiffOn.coordPartial_eq_fderiv {n : WithTop ℕ∞} {U : Set (Fin N → ℝ)}
    {F : (Fin N → ℝ) → E} (hF : ContDiffOn ℝ n F U) (hU : IsOpen U) (hn : 1 ≤ n)
    {x : Fin N → ℝ} (hx : x ∈ U) (i : Fin N) :
    CoordPartial.coordPartial F i x = fderiv ℝ F x (Pi.single i (1 : ℝ)) :=
  ((hF.contDiffAt (hU.mem_nhds hx)).differentiableAt
    (ne_of_gt (lt_of_lt_of_le zero_lt_one hn))).hasFDerivAt.coordPartial_eq

/-- If `F : (Fin N → ℝ) → E` is `C^(n + 1)` on an open set `U`, then `CoordPartial.coordPartial F i`
is `C^n` on `U`. -/
theorem ContDiffOn.coordPartial {n : WithTop ℕ∞} {U : Set (Fin N → ℝ)}
    {F : (Fin N → ℝ) → E} (hF : ContDiffOn ℝ (n + 1) F U) (hU : IsOpen U) (i : Fin N) :
    ContDiffOn ℝ n (CoordPartial.coordPartial F i) U := by
  have h1 : (1 : WithTop ℕ∞) ≤ n + 1 := le_add_of_nonneg_left zero_le
  exact ((hF.fderiv_of_isOpen hU le_rfl).clm_apply contDiffOn_const).congr fun x hx ↦
    hF.coordPartial_eq_fderiv hU h1 hx i

/-- On an open set `U`, a `C¹` map `F : (Fin N → ℝ) → E` has Fréchet derivative at `x ∈ U` given
by `CoordPartial.coordLinearMap (fun i ↦ CoordPartial.coordPartial F i x)`. -/
theorem ContDiffOn.hasFDerivAt_of_coordPartial {U : Set (Fin N → ℝ)}
    {F : (Fin N → ℝ) → E} (hF : ContDiffOn ℝ 1 F U) (hU : IsOpen U)
    {x : Fin N → ℝ} (hx : x ∈ U) :
    HasFDerivAt F (coordLinearMap (fun i ↦ CoordPartial.coordPartial F i x)) x := by
  have hfd := ((hF.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  simpa [← hfd.eq_coordLinearMap] using hfd

/-- If `F i` is `C^n` on `U` for each `i : Fin N`, then `x ↦ CoordPartial.coordLinearMap
(fun i ↦ F i x)` is `C^n` on `U`. -/
theorem ContDiffOn.coordLinearMap {n : WithTop ℕ∞} {U : Set (Fin N → ℝ)}
    {F : Fin N → (Fin N → ℝ) → E} (hF : ∀ i, ContDiffOn ℝ n (F i) U) :
    ContDiffOn ℝ n (fun x ↦ CoordPartial.coordLinearMap (fun i ↦ F i x)) U := by
  classical
  have heq : (fun x ↦ CoordPartial.coordLinearMap (fun i ↦ F i x)) =
      ∑ i : Fin N, fun x ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).smulRight (F i x) := by
    ext x v
    simp [coordLinearMap_apply, Finset.sum_apply]
  rw [heq]
  exact Finset.sum_induction _ (fun g ↦ ContDiffOn ℝ n g U)
    (fun _ _ ha hb ↦ ha.add hb)
    (by simpa only [Pi.zero_def] using contDiffOn_const (c := (0 : (Fin N → ℝ) →L[ℝ] E)))
    fun i _ ↦ contDiffOn_const.smulRight (hF i)

end FrechetBridgeExt

namespace CoordPartial

/-! ### 3. Schwarz–Clairaut Symmetry and Constancy on Open Convex Boxes -/

section SchwarzAndConstancy

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Schwarz–Clairaut theorem** on an open domain in `Fin N → ℝ`: for a `C²` map
`F : (Fin N → ℝ) → E` on an open set `U`, the mixed second coordinate partial derivatives coincide
at every `x ∈ U`. -/
theorem coordPartial_comm {U : Set (Fin N → ℝ)} (hU : IsOpen U) {F : (Fin N → ℝ) → E}
    (hF : ContDiffOn ℝ 2 F U) {x : Fin N → ℝ} (hx : x ∈ U) (i j : Fin N) :
    coordPartial (coordPartial F i) j x = coordPartial (coordPartial F j) i x := by
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hfx : ContDiffAt ℝ 2 F x := hF.contDiffAt (hU.mem_nhds hx)
  have hsymm : IsSymmSndFDerivAt ℝ F x := hfx.isSymmSndFDerivAt (by simp)
  have hdf : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) x) x := by
    have hcd : ContDiffOn ℝ 1 (fderiv ℝ F) U := hF.fderiv_of_isOpen hU (by norm_num)
    exact ((hcd.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hi_eq : EqOn (coordPartial F i) (fun y ↦ fderiv ℝ F y (Pi.single i (1 : ℝ))) U :=
    fun y hy ↦ hF.coordPartial_eq_fderiv hU h12 hy i
  have hj_eq : EqOn (coordPartial F j) (fun y ↦ fderiv ℝ F y (Pi.single j (1 : ℝ))) U :=
    fun y hy ↦ hF.coordPartial_eq_fderiv hU h12 hy j
  have hLi := hdf.clm_apply (hasFDerivAt_const (Pi.single i (1 : ℝ)) x)
  have hLj := hdf.clm_apply (hasFDerivAt_const (Pi.single j (1 : ℝ)) x)
  rw [coordPartial_congrOn hU hx hi_eq, coordPartial_congrOn hU hx hj_eq,
    hLi.coordPartial_eq, hLj.coordPartial_eq]
  simpa using hsymm.eq (Pi.single j (1 : ℝ)) (Pi.single i (1 : ℝ))

/-- A `C¹` map on an open box `Set.univ.pi I` with `I i` convex whose `i`-th coordinate partial
derivative vanishes everywhere on the box is invariant under updating coordinate `i` within `I i`.
-/
theorem eq_update_of_coordPartial_eq_zero {I : Fin N → Set ℝ} (hIo : ∀ k, IsOpen (I k))
    {i : Fin N} (hIc : Convex ℝ (I i)) {F : (Fin N → ℝ) → E}
    (hF : ContDiffOn ℝ 1 F (Set.univ.pi I))
    (hzero : ∀ x ∈ Set.univ.pi I, coordPartial F i x = 0)
    {x : Fin N → ℝ} (hx : x ∈ Set.univ.pi I) {t : ℝ} (ht : t ∈ I i) :
    F (Function.update x i t) = F x := by
  have hU : IsOpen (Set.univ.pi I) := isOpen_set_pi Set.finite_univ fun k _ ↦ hIo k
  have hmem : ∀ s ∈ I i, Function.update x i s ∈ Set.univ.pi I := by
    intro s hs k _
    by_cases hk : k = i
    · subst hk
      simpa using hs
    · simpa [Function.update_of_ne hk] using hx k (Set.mem_univ k)
  have hconst := (hIo i).is_const_of_deriv_eq_zero hIc.isPreconnected
    (f := fun s ↦ F (Function.update x i s)) ?_ ?_ ht (hx i (Set.mem_univ i))
  · simpa using hconst
  · intro s hs
    simpa using (hF.differentiableAt_update hU le_rfl (hmem s hs) i).differentiableWithinAt
  · intro s hs
    simpa [coordPartial_def] using hzero (Function.update x i s) (hmem s hs)

/-- A `C¹` map on an open convex box `Set.univ.pi I` whose coordinate partial derivatives all
vanish on the box is constant on `Set.univ.pi I`. -/
theorem eq_const_of_forall_coordPartial_eq_zero {I : Fin N → Set ℝ}
    (hI : ∀ i, IsOpen (I i) ∧ Convex ℝ (I i)) {F : (Fin N → ℝ) → E}
    (hF : ContDiffOn ℝ 1 F (Set.univ.pi I))
    (hzero : ∀ i, ∀ x ∈ Set.univ.pi I, coordPartial F i x = 0)
    {x y : Fin N → ℝ} (hx : x ∈ Set.univ.pi I) (hy : y ∈ Set.univ.pi I) :
    F x = F y := by
  let z : ℕ → Fin N → ℝ := fun k j ↦ if (j : ℕ) < k then y j else x j
  have hz_mem : ∀ k, z k ∈ Set.univ.pi I := by
    intro k j _
    by_cases hj : (j : ℕ) < k
    · simpa [z, hj] using hy j (Set.mem_univ j)
    · simpa [z, hj] using hx j (Set.mem_univ j)
  have hz_step : ∀ k (hk : k < N), F (z (k + 1)) = F (z k) := by
    intro k hk
    let i : Fin N := ⟨k, hk⟩
    have hupd : z (k + 1) = Function.update (z k) i (y i) := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp [z, i]
      · have hne : (j : ℕ) ≠ k := fun h ↦ hj (Fin.ext h)
        have hlt : ((j : ℕ) < k + 1) ↔ ((j : ℕ) < k) := by omega
        simp [z, Function.update_of_ne hj, hlt]
    rw [hupd]
    exact eq_update_of_coordPartial_eq_zero (fun m ↦ (hI m).1) (hI i).2 hF (hzero i)
      (hz_mem k) (hy i (Set.mem_univ i))
  have hz_ind : ∀ k ≤ N, F (z k) = F (z 0) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih => exact (hz_step k hk).trans (ih (Nat.le_of_succ_le hk))
  have hz0 : z 0 = x := by
    ext j
    simp [z]
  have hzN : z N = y := by
    ext j
    simp [z, j.isLt]
  simpa [hz0, hzN] using (hz_ind N le_rfl).symm

end SchwarzAndConstancy

/-! ### 4. Matrix Inverse Coordinate Partial Derivative -/

section MatrixInverse

open scoped Matrix.Norms.Operator

/-- Coordinate partial derivative of the matrix inverse `y ↦ (B y)⁻¹` for a `C¹` square-matrix
map `B : (Fin N → ℝ) → Matrix K K ℝ` on an open set `U` at a point `x ∈ U` where `B x` is a
unit: `∂ᵢ (B⁻¹)(x) = -(B x)⁻¹ * ∂ᵢ B(x) * (B x)⁻¹`. -/
theorem coordPartial_matrix_inv {N : ℕ} {K : Type*} [Fintype K] [DecidableEq K]
    {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {B : (Fin N → ℝ) → Matrix K K ℝ} (hB : ContDiffOn ℝ 1 B U)
    {x : Fin N → ℝ} (hx : x ∈ U) (hunit : IsUnit (B x)) (i : Fin N) :
    coordPartial (fun y ↦ (B y)⁻¹) i x = -(B x)⁻¹ * coordPartial B i x * (B x)⁻¹ := by
  set m := Fintype.card K
  let e : K ≃ Fin m := Fintype.equivFin K
  have hB_diff : DifferentiableAt ℝ (fun t ↦ B (Function.update x i t)) (x i) :=
    hB.differentiableAt_update hU le_rfl hx i
  have hBe : ∀ k l, HasDerivAt (fun t ↦ B (Function.update x i t) k l)
      (coordPartial B i x k l) (x i) :=
    hasDerivAt_fintypeMatrix_iff_entrywise.mp hB_diff.hasDerivAt
  have hre : HasDerivAt (fun t ↦ Matrix.reindex e e (B (Function.update x i t)))
      (Matrix.reindex e e (coordPartial B i x)) (x i) :=
    hasDerivAt_matrix_iff_entrywise.mpr fun a b ↦ by
      simpa using hBe (e.symm a) (e.symm b)
  have hdet : IsUnit (Matrix.reindex e e (B (Function.update x i (x i)))).det := by
    rw [Function.update_eq_self, Matrix.det_reindex_self]
    exact (Matrix.isUnit_iff_isUnit_det (B x)).mp hunit
  have hinv := hasDerivAt_matrix_inv hre hdet
  have hinve := hasDerivAt_matrix_iff_entrywise.mp hinv
  have hreindex_inv : ∀ M : Matrix K K ℝ, Matrix.reindex e e (M⁻¹) = (Matrix.reindex e e M)⁻¹ := by
    intro M
    rw [Matrix.inv_def, Matrix.inv_def, Matrix.det_reindex_self, Matrix.adjugate_reindex]
    ext a b
    simp [Matrix.reindex_apply]
  have hderiv_inv : HasDerivAt (fun t ↦ (B (Function.update x i t))⁻¹)
      (-(B x)⁻¹ * coordPartial B i x * (B x)⁻¹) (x i) := by
    rw [hasDerivAt_fintypeMatrix_iff_entrywise]
    intro k l
    have hkl := hinve (e k) (e l)
    have hfun : (fun t ↦ (Matrix.reindex e e (B (Function.update x i t)))⁻¹ (e k) (e l)) =
        fun t ↦ (B (Function.update x i t))⁻¹ k l := by
      ext t
      rw [← hreindex_inv]
      simp
    have hval : (-(Matrix.reindex e e (B (Function.update x i (x i))))⁻¹ *
          Matrix.reindex e e (coordPartial B i x) *
          (Matrix.reindex e e (B (Function.update x i (x i))))⁻¹) (e k) (e l) =
        (-(B x)⁻¹ * coordPartial B i x * (B x)⁻¹) k l := by
      have hψ : ∀ M₁ M₂ : Matrix K K ℝ,
          Matrix.reindex e e (M₁ * M₂) = Matrix.reindex e e M₁ * Matrix.reindex e e M₂ :=
        fun M₁ M₂ ↦ (Matrix.reindexAlgEquiv ℝ ℝ e).map_mul M₁ M₂
      have hψn : ∀ M : Matrix K K ℝ, Matrix.reindex e e (-M) = -Matrix.reindex e e M :=
        fun M ↦ (Matrix.reindexAlgEquiv ℝ ℝ e).map_neg M
      rw [Function.update_eq_self, ← hreindex_inv, ← hψn, ← hψ, ← hψ]
      simp
    rwa [hfun, hval] at hkl
  exact hderiv_inv.deriv

end MatrixInverse

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuous quadratic polynomial witness on `Fin 3 → ℝ`:
`Q(x) = x₀² + 3 x₀ x₁ - 2 x₁ x₂ + 5 x₂²`. -/
def quadWitness3 (x : Fin 3 → ℝ) : ℝ :=
  x 0 ^ 2 + 3 * x 0 * x 1 - 2 * x 1 * x 2 + 5 * x 2 ^ 2

/-- Pointwise evaluation of `quadWitness3`. -/
theorem quadWitness3_apply (x : Fin 3 → ℝ) :
    quadWitness3 x = x 0 ^ 2 + 3 * x 0 * x 1 - 2 * x 1 * x 2 + 5 * x 2 ^ 2 := rfl

/-- `quadWitness3` is smooth (`C^2`) on all of `Fin 3 → ℝ`. -/
theorem contDiff_quadWitness3 : ContDiff ℝ 2 quadWitness3 := by
  unfold quadWitness3
  fun_prop

/-- First coordinate partial derivative of `quadWitness3` equals `2 x₀ + 3 x₁`. -/
theorem coordPartial_quadWitness3_zero (x : Fin 3 → ℝ) :
    coordPartial quadWitness3 0 x = 2 * x 0 + 3 * x 1 := by
  rw [coordPartial_def]
  have hderiv : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 3 * t * x 1 - 2 * x 1 * x 2 + 5 * x 2 ^ 2)
      (2 * x 0 + 3 * x 1) (x 0) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x 0) (x 0) := by
      simpa using hasDerivAt_pow 2 (x 0)
    have h2 : HasDerivAt (fun t : ℝ ↦ 3 * t * x 1) (3 * x 1) (x 0) := by
      simpa [mul_assoc, mul_comm] using (hasDerivAt_id (x 0)).const_mul (3 * x 1)
    have h3 : HasDerivAt (fun _ : ℝ ↦ 2 * x 1 * x 2) 0 (x 0) := hasDerivAt_const _ _
    have h4 : HasDerivAt (fun _ : ℝ ↦ 5 * x 2 ^ 2) 0 (x 0) := hasDerivAt_const _ _
    convert ((h1.fun_add h2).fun_sub h3).fun_add h4 using 1
    ring
  simpa [quadWitness3] using hderiv.deriv

/-- Second coordinate partial derivative of `quadWitness3` equals `3 x₀ - 2 x₂`. -/
theorem coordPartial_quadWitness3_one (x : Fin 3 → ℝ) :
    coordPartial quadWitness3 1 x = 3 * x 0 - 2 * x 2 := by
  rw [coordPartial_def]
  have hderiv : HasDerivAt (fun t : ℝ ↦ x 0 ^ 2 + 3 * x 0 * t - 2 * t * x 2 + 5 * x 2 ^ 2)
      (3 * x 0 - 2 * x 2) (x 1) := by
    have h1 : HasDerivAt (fun _ : ℝ ↦ x 0 ^ 2) 0 (x 1) := hasDerivAt_const _ _
    have h2 : HasDerivAt (fun t : ℝ ↦ 3 * x 0 * t) (3 * x 0) (x 1) := by
      simpa using (hasDerivAt_id (x 1)).const_mul (3 * x 0)
    have h3 : HasDerivAt (fun t : ℝ ↦ 2 * t * x 2) (2 * x 2) (x 1) := by
      simpa [mul_assoc, mul_comm] using (hasDerivAt_id (x 1)).const_mul (2 * x 2)
    have h4 : HasDerivAt (fun _ : ℝ ↦ 5 * x 2 ^ 2) 0 (x 1) := hasDerivAt_const _ _
    convert ((h1.fun_add h2).fun_sub h3).fun_add h4 using 1
    ring
  simpa [quadWitness3] using hderiv.deriv

/-- Third coordinate partial derivative of `quadWitness3` equals `-2 x₁ + 10 x₂`. -/
theorem coordPartial_quadWitness3_two (x : Fin 3 → ℝ) :
    coordPartial quadWitness3 2 x = -2 * x 1 + 10 * x 2 := by
  rw [coordPartial_def]
  have hderiv : HasDerivAt (fun t : ℝ ↦ x 0 ^ 2 + 3 * x 0 * x 1 - 2 * x 1 * t + 5 * t ^ 2)
      (-2 * x 1 + 10 * x 2) (x 2) := by
    have h1 : HasDerivAt (fun _ : ℝ ↦ x 0 ^ 2 + 3 * x 0 * x 1) 0 (x 2) := hasDerivAt_const _ _
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * x 1 * t) (2 * x 1) (x 2) := by
      simpa using (hasDerivAt_id (x 2)).const_mul (2 * x 1)
    have h3 : HasDerivAt (fun t : ℝ ↦ 5 * t ^ 2) (10 * x 2) (x 2) := by
      convert (hasDerivAt_pow 2 (x 2)).const_mul 5 using 1
      ring
    convert (h1.fun_sub h2).fun_add h3 using 1
    ring
  simpa [quadWitness3] using hderiv.deriv

/-- Mixed partial witness on `quadWitness3`: both `∂₁ ∂₀ Q` and `∂₀ ∂₁ Q` equal `3 ≠ 0`. -/
theorem coordPartial_comm_quadWitness3 (x : Fin 3 → ℝ) :
    coordPartial (coordPartial quadWitness3 0) 1 x = 3 ∧
      coordPartial (coordPartial quadWitness3 1) 0 x = 3 := by
  have h01 : coordPartial (coordPartial quadWitness3 0) 1 x = 3 := by
    have heq : coordPartial quadWitness3 0 = fun y ↦ 2 * y 0 + 3 * y 1 :=
      funext coordPartial_quadWitness3_zero
    rw [heq, coordPartial_def]
    have hderiv : HasDerivAt (fun t : ℝ ↦ 2 * x 0 + 3 * t) 3 (x 1) := by
      have h := (hasDerivAt_const (x 1) (2 * x 0)).fun_add ((hasDerivAt_id (x 1)).const_mul 3)
      simpa using h
    simp [hderiv.deriv]
  have h10 : coordPartial (coordPartial quadWitness3 1) 0 x = 3 := by
    have heq : coordPartial quadWitness3 1 = fun y ↦ 3 * y 0 - 2 * y 2 :=
      funext coordPartial_quadWitness3_one
    rw [heq, coordPartial_def]
    have hderiv : HasDerivAt (fun t : ℝ ↦ 3 * t - 2 * x 2) 3 (x 0) := by
      have h := ((hasDerivAt_id (x 0)).const_mul 3).fun_sub (hasDerivAt_const (x 0) (2 * x 2))
      simpa using h
    simp [hderiv.deriv]
  exact ⟨h01, h10⟩

section MatrixWitness

open scoped Matrix.Norms.Operator

/-- Non-vacuous matrix inverse witness: for `B(x) = [[1, x₀], [0, 1]]` on `Fin 2 → ℝ`,
`∂₀ (B⁻¹)(x)` equals `[[0, -1], [0, 0]]`. -/
theorem coordPartial_matrix_inv_witness (x : Fin 2 → ℝ) :
    let B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun y ↦ Matrix.of fun i j : Fin 2 ↦
        if i = j then 1 else if i = 0 ∧ j = 1 then y 0 else 0
    coordPartial (fun y ↦ (B y)⁻¹) 0 x =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then -1 else 0 := by
  dsimp only
  let B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun y ↦ Matrix.of fun i j : Fin 2 ↦
      if i = j then 1 else if i = 0 ∧ j = 1 then y 0 else 0
  have hB_inv : ∀ y : Fin 2 → ℝ, (B y)⁻¹ =
      Matrix.of fun i j : Fin 2 ↦
        if i = j then 1 else if i = 0 ∧ j = 1 then -y 0 else 0 := by
    intro y
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]
  have hderiv : HasDerivAt
      (fun t : ℝ ↦ (Matrix.of fun i j : Fin 2 ↦
        if i = j then (1 : ℝ) else if i = 0 ∧ j = 1 then -t else 0))
      (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (-1 : ℝ) else 0) (x 0) := by
    rw [hasDerivAt_matrix_iff_entrywise]
    intro i j
    fin_cases i <;> fin_cases j
    · simpa using hasDerivAt_const (x 0) (1 : ℝ)
    · simpa using (hasDerivAt_id (x 0)).fun_neg
    · simpa using hasDerivAt_const (x 0) (0 : ℝ)
    · simpa using hasDerivAt_const (x 0) (1 : ℝ)
  have heq : (fun t : ℝ ↦ (B (Function.update x 0 t))⁻¹) =
      fun t : ℝ ↦ Matrix.of fun i j : Fin 2 ↦
        if i = j then (1 : ℝ) else if i = 0 ∧ j = 1 then -t else 0 := by
    ext t i j
    rw [hB_inv]
    fin_cases i <;> fin_cases j <;> simp
  rw [coordPartial_def, heq]
  exact hderiv.deriv

end MatrixWitness

/-- Peano's classic counterexample on `Fin 2 → ℝ`: `P(x₀, x₁) = x₀ x₁ (x₀² - x₁²) / (x₀² + x₁²)`
away from `(0, 0)` and `P(0, 0) = 0`. -/
noncomputable def peanoWitness (x : Fin 2 → ℝ) : ℝ :=
  if x 0 = 0 ∧ x 1 = 0 then 0
  else x 0 * x 1 * (x 0 ^ 2 - x 1 ^ 2) / (x 0 ^ 2 + x 1 ^ 2)

/-- `peanoWitness` is Fréchet differentiable at the origin `(0, 0)` with derivative `0`. -/
theorem hasFDerivAt_peanoWitness_zero :
    HasFDerivAt peanoWitness (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : Fin 2 → ℝ) hc] with x hx
  have hx_norm : ‖x‖ < c := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have h00 : peanoWitness 0 = 0 := by simp [peanoWitness]
  rw [h00, sub_zero, zero_apply, sub_zero]
  by_cases hxz : x 0 = 0 ∧ x 1 = 0
  · simp [peanoWitness, hxz, mul_nonneg hc.le (norm_nonneg x)]
  · have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      rcases not_and_or.mp hxz with h0 | h1 <;> positivity
    have h0_le : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0
    have h1_le : |x 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 1
    have hdiff_le : |x 0 ^ 2 - x 1 ^ 2| ≤ x 0 ^ 2 + x 1 ^ 2 :=
      (abs_sub _ _).trans_eq (by simp)
    simp only [peanoWitness, zero_add]
    split_ifs with hxz'
    · exact absurd hxz' hxz
    · rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos hpos]
      calc
        |x 0| * |x 1| * |x 0 ^ 2 - x 1 ^ 2| / (x 0 ^ 2 + x 1 ^ 2)
            ≤ |x 0| * |x 1| * (x 0 ^ 2 + x 1 ^ 2) / (x 0 ^ 2 + x 1 ^ 2) := by gcongr
        _ = |x 0| * |x 1| := mul_div_cancel_right₀ _ hpos.ne'
        _ ≤ ‖x‖ * ‖x‖ := by gcongr
        _ ≤ c * ‖x‖ := mul_le_mul_of_nonneg_right hx_norm.le (norm_nonneg x)

private lemma hasDerivAt_rational_axis_zero {a : ℝ} (ha : a ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ a * t * (a ^ 2 - t ^ 2) / (a ^ 2 + t ^ 2)) a 0 := by
  have hpos : a ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by positivity
  have hnum : HasDerivAt (fun t : ℝ ↦ a * t * (a ^ 2 - t ^ 2)) (a ^ 3) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ a * t) a 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul a
    have h2 : HasDerivAt (fun t : ℝ ↦ a ^ 2 - t ^ 2) 0 0 := by
      convert (hasDerivAt_const (0 : ℝ) (a ^ 2)).fun_sub (hasDerivAt_pow 2 (0 : ℝ)) using 1
      ring
    convert h1.fun_mul h2 using 1
    ring
  have hden : HasDerivAt (fun t : ℝ ↦ a ^ 2 + t ^ 2) 0 0 := by
    convert (hasDerivAt_const (0 : ℝ) (a ^ 2)).fun_add (hasDerivAt_pow 2 (0 : ℝ)) using 1
    ring
  convert hnum.div hden hpos using 1
  field_simp
  ring

/-- Sharpness of `C²` regularity in `coordPartial_comm`: for `peanoWitness`, the mixed partials
at `0` satisfy `∂₁ ∂₀ P(0) = -1 ≠ 1 = ∂₀ ∂₁ P(0)`. -/
theorem not_coordPartial_comm_peanoWitness :
    coordPartial (coordPartial peanoWitness 0) 1 0 ≠
      coordPartial (coordPartial peanoWitness 1) 0 0 := by
  have h01 : coordPartial (coordPartial peanoWitness 0) 1 0 = -1 := by
    have hslice : ∀ y : ℝ,
        coordPartial peanoWitness 0 (Function.update (0 : Fin 2 → ℝ) 1 y) = -y := by
      intro y
      by_cases hy : y = 0
      · subst hy
        have hzero : Function.update (0 : Fin 2 → ℝ) 1 0 = 0 := by
          ext j; fin_cases j <;> simp
        rw [hzero, hasFDerivAt_peanoWitness_zero.coordPartial_eq]
        simp
      · have hfn : (fun t : ℝ ↦
            peanoWitness (Function.update (Function.update (0 : Fin 2 → ℝ) 1 y) 0 t)) =
            fun t : ℝ ↦ -(y * t * (y ^ 2 - t ^ 2) / (y ^ 2 + t ^ 2)) := by
          ext t
          have h0 : Function.update (Function.update (0 : Fin 2 → ℝ) 1 y) 0 t 0 = t := by simp
          have h1 : Function.update (Function.update (0 : Fin 2 → ℝ) 1 y) 0 t 1 = y := by
            rw [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), Function.update_self]
          rw [peanoWitness, h0, h1]
          split_ifs with h
          · exact absurd h.2 hy
          · ring
        rw [coordPartial_def, hfn]
        simp only [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Pi.zero_apply]
        exact (hasDerivAt_rational_axis_zero hy).fun_neg.deriv
    rw [coordPartial_def]
    simp_rw [hslice]
    simp
  have h10 : coordPartial (coordPartial peanoWitness 1) 0 0 = 1 := by
    have hslice : ∀ x : ℝ,
        coordPartial peanoWitness 1 (Function.update (0 : Fin 2 → ℝ) 0 x) = x := by
      intro x
      by_cases hx : x = 0
      · subst hx
        have hzero : Function.update (0 : Fin 2 → ℝ) 0 0 = 0 := by
          ext j; fin_cases j <;> simp
        rw [hzero, hasFDerivAt_peanoWitness_zero.coordPartial_eq]
        simp
      · have hfn : (fun t : ℝ ↦
            peanoWitness (Function.update (Function.update (0 : Fin 2 → ℝ) 0 x) 1 t)) =
            fun t : ℝ ↦ x * t * (x ^ 2 - t ^ 2) / (x ^ 2 + t ^ 2) := by
          ext t
          have hne : ¬ (x = 0 ∧ t = 0) := fun h ↦ hx h.1
          simp [peanoWitness, hne]
        rw [coordPartial_def, hfn]
        simp only [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), Pi.zero_apply]
        exact (hasDerivAt_rational_axis_zero hx).deriv
    rw [coordPartial_def]
    simp_rw [hslice]
    simp
  rw [h01, h10]
  norm_num

/-- Sharpness of box convexity in `eq_const_of_forall_coordPartial_eq_zero`: on the disconnected
open box `(ℝ \ {0}) ⊆ Fin 1 → ℝ`, the locally constant function `x ↦ if x 0 < 0 then 0 else 1`
has vanishing coordinate partial derivative everywhere yet takes distinct values at `-1` and `1`. -/
theorem not_eq_const_nonconvex_witness :
    let I : Fin 1 → Set ℝ := fun _ ↦ {t : ℝ | t ≠ 0}
    let F : (Fin 1 → ℝ) → ℝ := fun x ↦ if x 0 < 0 then 0 else 1
    (∀ i, IsOpen (I i)) ∧
      ContDiffOn ℝ 1 F (Set.univ.pi I) ∧
      (∀ i, ∀ x ∈ Set.univ.pi I, coordPartial F i x = 0) ∧
      (fun _ : Fin 1 ↦ (-1 : ℝ)) ∈ Set.univ.pi I ∧
      (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ Set.univ.pi I ∧
      F (fun _ ↦ -1) ≠ F (fun _ ↦ 1) := by
  intro I F
  refine ⟨fun _ ↦ isOpen_ne, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx0 : x 0 ≠ 0 := hx 0 (Set.mem_univ 0)
    have hcont : ContinuousAt (fun y : Fin 1 → ℝ ↦ y 0) x := (continuous_apply 0).continuousAt
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · have hev : F =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hcont.preimage_mem_nhds (Iio_mem_nhds hlt)] with y hy
        have hy' : y 0 < 0 := hy
        simp [F, hy']
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev |>.contDiffWithinAt
    · have hev : F =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [hcont.preimage_mem_nhds (Ioi_mem_nhds hgt)] with y hy
        have hy' : ¬ y 0 < 0 := not_lt.mpr hy.le
        simp [F, hy']
      exact (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq hev |>.contDiffWithinAt
  · rw [Fin.forall_fin_one]
    intro x hx
    have hx0 : x 0 ≠ 0 := hx 0 (Set.mem_univ 0)
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · have hev : (fun t : ℝ ↦ F (Function.update x 0 t)) =ᶠ[𝓝 (x 0)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hlt] with t ht
        have ht' : t < 0 := ht
        simp [F, ht']
      rw [coordPartial_def, hev.deriv_eq, deriv_const]
    · have hev : (fun t : ℝ ↦ F (Function.update x 0 t)) =ᶠ[𝓝 (x 0)] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt] with t ht
        have ht' : ¬ t < 0 := not_lt.mpr ht.le
        simp [F, ht']
      rw [coordPartial_def, hev.deriv_eq, deriv_const]
  · intro _ _
    norm_num [I]
  · intro _ _
    norm_num [I]
  · norm_num [F]

end Witnesses

end CoordPartial
