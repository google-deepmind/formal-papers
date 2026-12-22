module

public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Algebra.Quaternion.ComplexMatrix

import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.Algebra.Central.Quaternion
import PaperLib.Algebra.Quaternion.Basic

/-!
# The Quaternionic Double Cover of $\mathrm{SO}(4)$, $\mathrm{U}(2)$, and Hopf Equivariance

Coordinate and Cayley–Dickson identifications of $\mathbb{H}[\mathbb{R}]$, the double cover
$\phi \colon \mathrm{U}(\mathbb{H}[\mathbb{R}]) \times \mathrm{U}(\mathbb{H}[\mathbb{R}]) \to
\mathrm{SO}(4)$ given by $(a, b) \mapsto (x \mapsto a x \overline{b})$, its exact kernel
$\{(1, 1), (-1, -1)\}$ and reduced-trace free-action criterion on $\mathbb{R}^4 \setminus \{0\}$,
the canonical injective embedding $\mathrm{U}(2) \hookrightarrow \mathrm{SO}(4)$ with
orientation-reversing $\mathrm{O}(4)$ conjugation, and equivariance of the Hopf ratio map
$\mathbb{H}[\mathbb{R}] \to \mathbb{C} \cup \{\infty\}$ (`OnePoint ℂ`).

## Main declarations

* `finFourLinearEquiv`, `complexProdLinearEquiv`, `finFourToComplexProd`,
  `finFourToFinTwoComplex`: real coordinate and Cayley–Dickson equivalences on `ℍ[ℝ]`.
* `unitCircleQuat`, `jUnitary`: unit circle `e^{iθ}` and `j` in `unitary ℍ[ℝ]`.
* `doubleCoverSO4`, `doubleCoverSO4_eq_one_iff`, `card_ker_doubleCoverSO4`,
  `fixed_point_imp_re_eq`: double cover `unitary ℍ[ℝ] × unitary ℍ[ℝ] →* SO(4)`, kernel, and
  reduced-trace fixed-point obstruction.
* `u2ToSO4`, `unitCirclePairToU2`, `quatConjO4`, `orientRevConjSO4`: injective embedding
  `U(2) →* SO(4)`, bridge to `doubleCoverSO4`, and factor-swapping `O(4)` conjugation.
* `quatHopfOnePoint`, `onePointAntipode`, `hopfBaseAction`: Hopf ratio map into `OnePoint ℂ`,
  fixed-point-free antipode, and commuting Möbius base action.
-/

public section

open scoped Matrix OnePoint Quaternion

namespace Quaternion

/-! ### 1. Coordinate and Cayley–Dickson linear equivalences -/

/-- Coordinate `ℝ`-linear equivalence `(Fin 4 → ℝ) ≃ₗ[ℝ] ℍ[ℝ]`, `v ↦ ⟨v 0, v 1, v 2, v 3⟩`. -/
def finFourLinearEquiv : (Fin 4 → ℝ) ≃ₗ[ℝ] ℍ[ℝ] :=
  (QuaternionAlgebra.linearEquivTuple (-1 : ℝ) (0 : ℝ) (-1 : ℝ)).symm

theorem finFourLinearEquiv_def :
    finFourLinearEquiv = (QuaternionAlgebra.linearEquivTuple (-1 : ℝ) (0 : ℝ) (-1 : ℝ)).symm :=
  (rfl)

@[simp, grind =] theorem finFourLinearEquiv_apply (v : Fin 4 → ℝ) :
    finFourLinearEquiv v = ⟨v 0, v 1, v 2, v 3⟩ := (rfl)

@[simp, grind =] theorem finFourLinearEquiv_symm_apply (q : ℍ[ℝ]) :
    finFourLinearEquiv.symm q = ![q.re, q.imI, q.imJ, q.imK] := (rfl)

private lemma finFourLinearEquiv_symm_eq_repr (q : ℍ[ℝ]) :
    finFourLinearEquiv.symm q = (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)).repr q := rfl

/-- The Euclidean sum of squares of `v : Fin 4 → ℝ` equals `normSq (finFourLinearEquiv v)`. -/
theorem sum_sq_eq_normSq (v : Fin 4 → ℝ) :
    (∑ i : Fin 4, v i ^ 2) = normSq (finFourLinearEquiv v) := by
  rw [Fin.sum_univ_four, normSq_def']; simp only [finFourLinearEquiv_apply]

theorem dotProduct_self_eq_normSq (v : Fin 4 → ℝ) : v ⬝ᵥ v = normSq (finFourLinearEquiv v) := by
  rw [← sum_sq_eq_normSq]; simp [dotProduct, Fin.sum_univ_four, sq]

/-- Cayley–Dickson `ℝ`-linear equivalence `(ℂ × ℂ) ≃ₗ[ℝ] ℍ[ℝ]`, `(z₁, z₂) ↦ z₁ + z₂ * j`. -/
noncomputable def complexProdLinearEquiv : (ℂ × ℂ) ≃ₗ[ℝ] ℍ[ℝ] where
  toFun p := ⟨p.1.re, p.1.im, p.2.re, p.2.im⟩
  invFun q := (⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩)
  left_inv p := by cases p; simp
  right_inv q := by ext <;> rfl
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp, grind =] theorem complexProdLinearEquiv_apply (z₁ z₂ : ℂ) :
    complexProdLinearEquiv (z₁, z₂) = ⟨z₁.re, z₁.im, z₂.re, z₂.im⟩ := (rfl)

@[simp, grind =] theorem complexProdLinearEquiv_symm_apply (q : ℍ[ℝ]) :
    complexProdLinearEquiv.symm q = (⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩) := (rfl)

/-- Under `complexProdLinearEquiv`, `(z₁, z₂)` equals `z₁ + z₂ * j` in `ℍ[ℝ]`. -/
theorem complexProdLinearEquiv_eq_add_mul_j (z₁ z₂ : ℂ) :
    complexProdLinearEquiv (z₁, z₂) = (z₁ : ℍ[ℝ]) + (z₂ : ℍ[ℝ]) * (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) := by
  change (⟨z₁.re, z₁.im, z₂.re, z₂.im⟩ : ℍ[ℝ]) =
    (⟨z₁.re, z₁.im, 0, 0⟩ : ℍ[ℝ]) + (⟨z₂.re, z₂.im, 0, 0⟩ : ℍ[ℝ]) * (⟨0, 0, 1, 0⟩ : ℍ[ℝ])
  ext <;> simp

/-- Reduced norm under `complexProdLinearEquiv`: `normSq (z₁ + z₂ j) = ‖z₁‖² + ‖z₂‖²`. -/
@[grind =] theorem normSq_complexProdLinearEquiv (z₁ z₂ : ℂ) :
    normSq (complexProdLinearEquiv (z₁, z₂)) = Complex.normSq z₁ + Complex.normSq z₂ := by
  rw [normSq_def', Complex.normSq_apply, Complex.normSq_apply]
  simp only [complexProdLinearEquiv_apply, sq]; ring

/-- Coordinate `ℝ`-linear equivalence `(Fin 4 → ℝ) ≃ₗ[ℝ] (ℂ × ℂ)`. -/
noncomputable def finFourToComplexProd : (Fin 4 → ℝ) ≃ₗ[ℝ] (ℂ × ℂ) :=
  finFourLinearEquiv.trans complexProdLinearEquiv.symm

theorem finFourToComplexProd_def :
    finFourToComplexProd = finFourLinearEquiv.trans complexProdLinearEquiv.symm := (rfl)

@[simp, grind =] theorem finFourToComplexProd_apply (v : Fin 4 → ℝ) :
    finFourToComplexProd v = (⟨v 0, v 1⟩, ⟨v 2, v 3⟩) := (rfl)

@[simp, grind =] theorem finFourToComplexProd_symm_apply (z₁ z₂ : ℂ) :
    finFourToComplexProd.symm (z₁, z₂) = ![z₁.re, z₁.im, z₂.re, z₂.im] := by
  ext i; fin_cases i <;> simp [finFourToComplexProd]

@[grind =] theorem complexProdLinearEquiv_finFourToComplexProd (v : Fin 4 → ℝ) :
    complexProdLinearEquiv (finFourToComplexProd v) = finFourLinearEquiv v :=
  complexProdLinearEquiv.apply_symm_apply (finFourLinearEquiv v)

/-- Left multiplication by `w : ℂ` acts as `(z₁, z₂) ↦ (w * z₁, w * z₂)`. -/
theorem ofComplex_mul_complexProdLinearEquiv (w z₁ z₂ : ℂ) :
    (w : ℍ[ℝ]) * complexProdLinearEquiv (z₁, z₂) = complexProdLinearEquiv (w * z₁, w * z₂) := by
  change (⟨w.re, w.im, 0, 0⟩ : ℍ[ℝ]) * (⟨z₁.re, z₁.im, z₂.re, z₂.im⟩ : ℍ[ℝ]) =
    (⟨(w * z₁).re, (w * z₁).im, (w * z₂).re, (w * z₂).im⟩ : ℍ[ℝ])
  ext <;> simp <;> ring

/-- Left multiplication by `j = ⟨0, 0, 1, 0⟩` acts as `(z₁, z₂) ↦ (-star z₂, star z₁)`. -/
theorem j_mul_complexProdLinearEquiv (z₁ z₂ : ℂ) :
    (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * complexProdLinearEquiv (z₁, z₂) =
      complexProdLinearEquiv (-star z₂, star z₁) := by
  change (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * (⟨z₁.re, z₁.im, z₂.re, z₂.im⟩ : ℍ[ℝ]) =
    (⟨(-star z₂).re, (-star z₂).im, (star z₁).re, (star z₁).im⟩ : ℍ[ℝ])
  ext <;> simp

/-- Right multiplication by `star (α + β j)` acts as
`(z₁, z₂) ↦ (star α * z₁ + star β * z₂, -β * z₁ + α * z₂)`. -/
theorem complexProdLinearEquiv_mul_star (z₁ z₂ α β : ℂ) :
    complexProdLinearEquiv (z₁, z₂) * star (complexProdLinearEquiv (α, β)) =
      complexProdLinearEquiv (star α * z₁ + star β * z₂, -β * z₁ + α * z₂) := by
  change (⟨z₁.re, z₁.im, z₂.re, z₂.im⟩ : ℍ[ℝ]) * star (⟨α.re, α.im, β.re, β.im⟩ : ℍ[ℝ]) =
    (⟨(star α * z₁ + star β * z₂).re, (star α * z₁ + star β * z₂).im,
      (-β * z₁ + α * z₂).re, (-β * z₁ + α * z₂).im⟩ : ℍ[ℝ])
  ext <;> simp <;> ring

/-! ### 2. Unit-circle homomorphism and the unit quaternion `j` -/

/-- The unit quaternion `e^{iθ} = ⟨cos θ, sin θ, 0, 0⟩` in `unitary ℍ[ℝ]`. -/
noncomputable def unitCircleQuat (θ : ℝ) : unitary ℍ[ℝ] :=
  ⟨⟨Real.cos θ, Real.sin θ, 0, 0⟩, by
    rw [mem_unitary_iff_normSq_eq_one, normSq_def']; simp [Real.cos_sq_add_sin_sq θ]⟩

theorem unitCircleQuat_def (θ : ℝ) :
    (unitCircleQuat θ : ℍ[ℝ]) = ⟨Real.cos θ, Real.sin θ, 0, 0⟩ := (rfl)

@[simp, grind =] theorem re_unitCircleQuat (θ : ℝ) : (unitCircleQuat θ : ℍ[ℝ]).re = Real.cos θ :=
  (rfl)

@[simp, grind =] theorem imI_unitCircleQuat (θ : ℝ) : (unitCircleQuat θ : ℍ[ℝ]).imI = Real.sin θ :=
  (rfl)

@[simp, grind =] theorem imJ_unitCircleQuat (θ : ℝ) : (unitCircleQuat θ : ℍ[ℝ]).imJ = 0 := (rfl)

@[simp, grind =] theorem imK_unitCircleQuat (θ : ℝ) : (unitCircleQuat θ : ℍ[ℝ]).imK = 0 := (rfl)

theorem coe_unitCircleQuat_eq_coeComplex (θ : ℝ) :
    (unitCircleQuat θ : ℍ[ℝ]) = ((⟨Real.cos θ, Real.sin θ⟩ : ℂ) : ℍ[ℝ]) := (rfl)

@[simp, grind =] theorem unitCircleQuat_zero : unitCircleQuat 0 = 1 :=
  Subtype.ext <| by rw [unitCircleQuat_def, OneMemClass.coe_one]; ext <;> simp

@[simp, grind =] theorem unitCircleQuat_add (θ₁ θ₂ : ℝ) :
    unitCircleQuat (θ₁ + θ₂) = unitCircleQuat θ₁ * unitCircleQuat θ₂ := Subtype.ext <| by
  change (⟨Real.cos (θ₁ + θ₂), Real.sin (θ₁ + θ₂), 0, 0⟩ : ℍ[ℝ]) =
    (⟨Real.cos θ₁, Real.sin θ₁, 0, 0⟩ : ℍ[ℝ]) * (⟨Real.cos θ₂, Real.sin θ₂, 0, 0⟩ : ℍ[ℝ])
  ext <;> simp [Real.cos_add, Real.sin_add] <;> ring

@[simp, grind =] theorem star_unitCircleQuat (θ : ℝ) :
    star (unitCircleQuat θ) = unitCircleQuat (-θ) := Subtype.ext <| by
  change star (⟨Real.cos θ, Real.sin θ, 0, 0⟩ : ℍ[ℝ]) =
    (⟨Real.cos (-θ), Real.sin (-θ), 0, 0⟩ : ℍ[ℝ]); ext <;> simp

@[simp, grind =] theorem unitCircleQuat_neg (θ : ℝ) :
    unitCircleQuat (-θ) = (unitCircleQuat θ)⁻¹ := by rw [← star_unitCircleQuat]; rfl

@[simp, grind =] theorem unitCircleQuat_pi : unitCircleQuat Real.pi = -1 :=
  Subtype.ext <| by rw [unitCircleQuat_def, Unitary.coe_neg, OneMemClass.coe_one]; ext <;> simp

@[simp, grind =] theorem unitCircleQuat_two_pi : unitCircleQuat (2 * Real.pi) = 1 :=
  Subtype.ext <| by rw [unitCircleQuat_def, OneMemClass.coe_one]; ext <;> simp

/-- The unit quaternion `j = ⟨0, 0, 1, 0⟩` in `unitary ℍ[ℝ]`. -/
def jUnitary : unitary ℍ[ℝ] :=
  ⟨⟨0, 0, 1, 0⟩, by rw [mem_unitary_iff_normSq_eq_one, normSq_def']; norm_num⟩

theorem jUnitary_def : (jUnitary : ℍ[ℝ]) = ⟨0, 0, 1, 0⟩ := (rfl)

@[simp, grind =] theorem re_jUnitary : (jUnitary : ℍ[ℝ]).re = 0 := (rfl)

@[simp, grind =] theorem imI_jUnitary : (jUnitary : ℍ[ℝ]).imI = 0 := (rfl)

@[simp, grind =] theorem imJ_jUnitary : (jUnitary : ℍ[ℝ]).imJ = 1 := (rfl)

@[simp, grind =] theorem imK_jUnitary : (jUnitary : ℍ[ℝ]).imK = 0 := (rfl)

@[simp, grind =] theorem jUnitary_mul_self : jUnitary * jUnitary = -1 := Subtype.ext <| by
  change (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) = -(1 : ℍ[ℝ]); ext <;> simp

@[simp, grind =] theorem jUnitary_sq : jUnitary ^ 2 = -1 := by rw [sq, jUnitary_mul_self]

@[simp, grind =] theorem jUnitary_inv : jUnitary⁻¹ = -jUnitary := Subtype.ext <| by
  rw [← Unitary.star_eq_inv]
  change star (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) = -(⟨0, 0, 1, 0⟩ : ℍ[ℝ]); ext <;> simp

/-- Conjugation relation `j e^{iθ} j⁻¹ = e^{-iθ}` in `unitary ℍ[ℝ]`. -/
@[grind =] theorem jUnitary_mul_unitCircleQuat_mul_inv (θ : ℝ) :
    jUnitary * unitCircleQuat θ * jUnitary⁻¹ = unitCircleQuat (-θ) := Subtype.ext <| by
  rw [jUnitary_inv]
  change (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * (⟨Real.cos θ, Real.sin θ, 0, 0⟩ : ℍ[ℝ]) *
    -(⟨0, 0, 1, 0⟩ : ℍ[ℝ]) = (⟨Real.cos (-θ), Real.sin (-θ), 0, 0⟩ : ℍ[ℝ]); ext <;> simp

/-! ### 3. The double cover `unitary ℍ[ℝ] × unitary ℍ[ℝ] →* SO(4)` and its kernel -/

private lemma orthogonal_of_dotProduct_mulVec {M : Matrix (Fin 4) (Fin 4) ℝ}
    (h : ∀ v : Fin 4 → ℝ, (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ v) :
    M ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']; ext i j
  have hpol : ∀ u w : Fin 4 → ℝ, (M *ᵥ u) ⬝ᵥ (M *ᵥ w) = u ⬝ᵥ w := fun u w ↦ by
    have h1 := h (u + w)
    simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add] at h1
    linarith [h u, h w, dotProduct_comm (M *ᵥ w) (M *ᵥ u), dotProduct_comm w u]
  have hji := hpol (Pi.single j 1) (Pi.single i 1)
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_single,
    mul_one, Matrix.mulVec_single_one, Matrix.col_apply, dotProduct_single, mul_one] at hji
  rw [Matrix.one_apply, hji]; by_cases hij : i = j <;> simp [hij]

private noncomputable def doubleCoverMatrix (a b : ℍ[ℝ]) : Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toMatrix (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1))
    (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1))
    ((LinearMap.mulRight ℝ (star b)).comp (LinearMap.mulLeft ℝ a))

private lemma finFourLinearEquiv_doubleCoverMatrix_mulVec (a b : ℍ[ℝ]) (v : Fin 4 → ℝ) :
    finFourLinearEquiv (doubleCoverMatrix a b *ᵥ v) = a * finFourLinearEquiv v * star b := by
  apply finFourLinearEquiv.symm.injective
  have hv : v = (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)).repr (finFourLinearEquiv v) := by
    rw [← finFourLinearEquiv_symm_eq_repr, LinearEquiv.symm_apply_apply]
  rw [finFourLinearEquiv_symm_eq_repr, doubleCoverMatrix, hv, LinearMap.toMatrix_mulVec_repr]; rfl

/-- Quaternionic double cover `unitary ℍ[ℝ] × unitary ℍ[ℝ] →* SO(4)` sending `(a, b)` to the
matrix of `x ↦ a.val * x * (star b).val` in the standard basis `(1, i, j, k)`. -/
noncomputable def doubleCoverSO4 :
    unitary ℍ[ℝ] × unitary ℍ[ℝ] →* Matrix.specialOrthogonalGroup (Fin 4) ℝ where
  toFun p := ⟨doubleCoverMatrix p.1.val p.2.val, by
    have ha : normSq p.1.val = 1 := (mem_unitary_iff_normSq_eq_one p.1.val).mp p.1.property
    have hb : normSq p.2.val = 1 := (mem_unitary_iff_normSq_eq_one p.2.val).mp p.2.property
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    refine ⟨orthogonal_of_dotProduct_mulVec fun v ↦ ?_, ?_⟩
    · rw [dotProduct_self_eq_normSq, finFourLinearEquiv_doubleCoverMatrix_mulVec,
        map_mul, map_mul, normSq_star, ha, hb, one_mul, mul_one, dotProduct_self_eq_normSq]
    · have hn : ∀ x : ℍ[ℝ], QuaternionAlgebra.normForm (-1 : ℝ) 0 (-1) x = normSq x := fun x ↦ by
        rw [QuaternionAlgebra.normForm_apply, normSq_def]
      rw [doubleCoverMatrix, LinearMap.det_toMatrix, LinearMap.det_comp,
        QuaternionAlgebra.det_mulRight, QuaternionAlgebra.det_mulLeft,
        QuaternionAlgebra.normForm_star, hn, hn, ha, hb]; norm_num⟩
  map_one' := Subtype.ext <| by
    simp only [Prod.fst_one, Prod.snd_one, OneMemClass.coe_one, doubleCoverMatrix, star_one,
      LinearMap.mulLeft_one, LinearMap.mulRight_one, LinearMap.id_comp, LinearMap.toMatrix_id]
  map_mul' p q := Subtype.ext <| by
    have hcomp : ((LinearMap.mulRight ℝ (star (p.2.val * q.2.val))).comp
          (LinearMap.mulLeft ℝ (p.1.val * q.1.val))) =
        ((LinearMap.mulRight ℝ (star p.2.val)).comp (LinearMap.mulLeft ℝ p.1.val)).comp
          ((LinearMap.mulRight ℝ (star q.2.val)).comp (LinearMap.mulLeft ℝ q.1.val)) :=
      LinearMap.ext fun x ↦ by simp [mul_assoc]
    change doubleCoverMatrix (p.1.val * q.1.val) (p.2.val * q.2.val) = _
    rw [doubleCoverMatrix, hcomp,
      LinearMap.toMatrix_comp _ (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1))]; rfl

theorem doubleCoverSO4_def (p : unitary ℍ[ℝ] × unitary ℍ[ℝ]) :
    (doubleCoverSO4 p : Matrix (Fin 4) (Fin 4) ℝ) =
      LinearMap.toMatrix (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1))
        (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1))
        ((LinearMap.mulRight ℝ (star p.2.val)).comp (LinearMap.mulLeft ℝ p.1.val)) := (rfl)

/-- Action formula for `doubleCoverSO4`: `(doubleCoverSO4 (a, b)).val *ᵥ v` represents
`a.val * finFourLinearEquiv v * (star b).val`. -/
@[grind =] theorem finFourLinearEquiv_doubleCoverSO4_mulVec (a b : unitary ℍ[ℝ])
    (v : Fin 4 → ℝ) :
    finFourLinearEquiv ((doubleCoverSO4 (a, b)).val *ᵥ v) =
      a.val * finFourLinearEquiv v * (star b).val := by
  rw [Unitary.coe_star]; exact finFourLinearEquiv_doubleCoverMatrix_mulVec a.val b.val v

@[simp, grind =] theorem doubleCoverSO4_mulVec (a b : unitary ℍ[ℝ]) (v : Fin 4 → ℝ) :
    (doubleCoverSO4 (a, b)).val *ᵥ v =
      finFourLinearEquiv.symm (a.val * finFourLinearEquiv v * (star b).val) := by
  rw [← finFourLinearEquiv_doubleCoverSO4_mulVec, LinearEquiv.symm_apply_apply]

@[simp, grind =] theorem doubleCoverSO4_neg_neg (a b : unitary ℍ[ℝ]) :
    doubleCoverSO4 (-a, -b) = doubleCoverSO4 (a, b) :=
  Subtype.ext <| Matrix.ext_of_mulVec_single fun _ ↦ finFourLinearEquiv.injective <| by
    rw [finFourLinearEquiv_doubleCoverSO4_mulVec, finFourLinearEquiv_doubleCoverSO4_mulVec,
      Unitary.coe_star, Unitary.coe_star, Unitary.coe_neg, Unitary.coe_neg, star_neg]; simp

/-- Exact kernel characterization: `doubleCoverSO4 p = 1 ↔ p = (1, 1) ∨ p = (-1, -1)`. -/
theorem doubleCoverSO4_eq_one_iff (p : unitary ℍ[ℝ] × unitary ℍ[ℝ]) :
    doubleCoverSO4 p = 1 ↔ p = (1, 1) ∨ p = (-1, -1) := by
  rcases p with ⟨a, b⟩; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hact : ∀ q : ℍ[ℝ], a.val * q * star b.val = q := fun q ↦ by
      have hm : (doubleCoverSO4 (a, b)).val *ᵥ finFourLinearEquiv.symm q =
          finFourLinearEquiv.symm q := by rw [h]; simp
      have hfq := finFourLinearEquiv_doubleCoverSO4_mulVec a b (finFourLinearEquiv.symm q)
      rw [hm, LinearEquiv.apply_symm_apply, Unitary.coe_star] at hfq; exact hfq.symm
    have hab : a.val = b.val := by
      have h1 : a.val * star b.val = 1 := by simpa using hact 1
      calc a.val = (a.val * star b.val) * b.val := by
            rw [mul_assoc, Unitary.coe_star_mul_self b, mul_one]
        _ = b.val := by rw [h1, one_mul]
    have hcenter : a.val ∈ Subalgebra.center ℝ ℍ[ℝ] := Subalgebra.mem_center_iff.mpr fun q ↦ by
      have hq := hact q; rw [hab] at hq; rw [hab]
      calc q * b.val = (b.val * q * star b.val) * b.val := by rw [hq]
        _ = b.val * q := by rw [mul_assoc, mul_assoc, Unitary.coe_star_mul_self b, mul_one]
    rw [TauCeti.Quaternion.center_eq_bot (mul_right_injective₀ two_ne_zero), Algebra.mem_bot]
      at hcenter
    obtain ⟨r, hr⟩ := hcenter; have hr_coe : (r : ℍ[ℝ]) = a.val := by simpa using hr
    have hnorm : r ^ 2 = 1 := by
      have ha := (mem_unitary_iff_normSq_eq_one a.val).mp a.property
      rwa [← hr_coe, normSq_coe] at ha
    rcases sq_eq_one_iff.mp hnorm with rfl | rfl
    · left; have ha1 : a = 1 := Subtype.ext (by simpa using hr_coe.symm)
      exact Prod.ext ha1 (Subtype.ext (hab.symm.trans (congrArg Subtype.val ha1)))
    · right
      have ha1 : a = -1 := Subtype.ext <| by
        rw [Unitary.coe_neg, OneMemClass.coe_one]; simpa using hr_coe.symm
      exact Prod.ext ha1 (Subtype.ext (hab.symm.trans (congrArg Subtype.val ha1)))
  · rcases h with h1 | hneg1
    · rw [h1]; exact doubleCoverSO4.map_one
    · rw [hneg1, show ((-1, -1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]) = (-(1 : unitary ℍ[ℝ]), -1) from rfl,
        doubleCoverSO4_neg_neg]; exact doubleCoverSO4.map_one

@[grind =] theorem mem_ker_doubleCoverSO4_iff (p : unitary ℍ[ℝ] × unitary ℍ[ℝ]) :
    p ∈ doubleCoverSO4.ker ↔ p = (1, 1) ∨ p = (-1, -1) :=
  MonoidHom.mem_ker.trans (doubleCoverSO4_eq_one_iff p)

/-- The kernel of `Quaternion.doubleCoverSO4` has cardinality `2`. -/
theorem card_ker_doubleCoverSO4 : Nat.card doubleCoverSO4.ker = 2 := by
  have hne : ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]) ≠ (-1, -1) := fun h ↦ by
    have h1 := congrArg (fun x : unitary ℍ[ℝ] × unitary ℍ[ℝ] ↦ x.1.val.re) h
    simp only [OneMemClass.coe_one, re_one, Unitary.coe_neg, re_neg] at h1; norm_num at h1
  let e : Fin 2 ≃ doubleCoverSO4.ker :=
    { toFun := fun i ↦ if i = 0 then ⟨(1, 1), (mem_ker_doubleCoverSO4_iff _).mpr (Or.inl rfl)⟩
        else ⟨(-1, -1), (mem_ker_doubleCoverSO4_iff _).mpr (Or.inr rfl)⟩
      invFun := fun x ↦ by classical exact if x.val = (1, 1) then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> simp [hne.symm]
      right_inv := fun x ↦ by
        rcases (mem_ker_doubleCoverSO4_iff x.val).mp x.property with hx | hx <;>
          exact Subtype.ext (by simp [hx, hne.symm]) }
  simpa using Nat.card_congr e.symm

/-- Fixed-point criterion: `(doubleCoverSO4 (a, b)).val *ᵥ v = v` iff `a.val * q = q * b.val` for
`q = finFourLinearEquiv v`. -/
theorem doubleCoverSO4_mulVec_eq_self_iff (a b : unitary ℍ[ℝ]) (v : Fin 4 → ℝ) :
    (doubleCoverSO4 (a, b)).val *ᵥ v = v ↔
      ∃ q : ℍ[ℝ], q = finFourLinearEquiv v ∧ a.val * q = q * b.val := by
  refine ⟨fun hv ↦ ⟨finFourLinearEquiv v, rfl, ?_⟩, fun ⟨_, rfl, hq⟩ ↦ ?_⟩
  · have hfq := finFourLinearEquiv_doubleCoverSO4_mulVec a b v; rw [hv, Unitary.coe_star] at hfq
    calc a.val * finFourLinearEquiv v
        = (a.val * finFourLinearEquiv v * star b.val) * b.val := by
          rw [mul_assoc, mul_assoc, Unitary.coe_star_mul_self b, mul_one]
      _ = finFourLinearEquiv v * b.val := by rw [← hfq]
  · apply finFourLinearEquiv.injective
    have hb_mul : b.val * star b.val = 1 := Unitary.coe_mul_star_self b
    rw [finFourLinearEquiv_doubleCoverSO4_mulVec, Unitary.coe_star, hq, mul_assoc, hb_mul, mul_one]

/-- Reduced-trace obstruction: if `doubleCoverSO4 (a, b)` fixes `v ≠ 0`, then
`a.val.re = b.val.re`. -/
theorem fixed_point_imp_re_eq {a b : unitary ℍ[ℝ]} {v : Fin 4 → ℝ} (hv : v ≠ 0)
    (hfix : (doubleCoverSO4 (a, b)).val *ᵥ v = v) : a.val.re = b.val.re := by
  obtain ⟨q, hq_eq, hq⟩ := (doubleCoverSO4_mulVec_eq_self_iff a b v).mp hfix
  have hq0 : q ≠ 0 := hq_eq ▸ finFourLinearEquiv.map_ne_zero_iff.mpr hv
  have ha : a.val = q * (b.val * q⁻¹) := by
    rw [← mul_assoc, ← hq, mul_assoc, mul_inv_cancel₀ hq0, mul_one]
  rw [ha, QuaternionAlgebra.re_mul_comm (-1 : ℝ) (-1 : ℝ) q (b.val * q⁻¹), mul_assoc,
    inv_mul_cancel₀ hq0, mul_one]

/-- Free-action criterion on `ℝ⁴ \ {0}`: if `a.val.re ≠ b.val.re`, then `doubleCoverSO4 (a, b)`
has no nonzero fixed vectors. -/
theorem doubleCoverSO4_mulVec_ne_self_of_re_ne {a b : unitary ℍ[ℝ]} (hre : a.val.re ≠ b.val.re)
    {v : Fin 4 → ℝ} (hv : v ≠ 0) : (doubleCoverSO4 (a, b)).val *ᵥ v ≠ v :=
  fun hfix ↦ hre (fixed_point_imp_re_eq hv hfix)

/-! ### 4. Canonical embedding `U(2) →* SO(4)` and orientation-reversing `O(4)` conjugation -/

/-- Coordinate `ℝ`-linear equivalence `(Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℂ)`. -/
noncomputable def finFourToFinTwoComplex : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℂ) where
  toFun v := ![⟨v 0, v 1⟩, ⟨v 2, v 3⟩]
  invFun w := ![(w 0).re, (w 0).im, (w 1).re, (w 1).im]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv w := by ext i; fin_cases i <;> simp
  map_add' _ _ := by ext i; fin_cases i <;> apply Complex.ext <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> apply Complex.ext <;> simp

theorem finFourToFinTwoComplex_def (v : Fin 4 → ℝ) :
    finFourToFinTwoComplex v = ![⟨v 0, v 1⟩, ⟨v 2, v 3⟩] := (rfl)

@[simp, grind =] theorem finFourToFinTwoComplex_apply_zero (v : Fin 4 → ℝ) :
    finFourToFinTwoComplex v 0 = ⟨v 0, v 1⟩ := (rfl)

@[simp, grind =] theorem finFourToFinTwoComplex_apply_one (v : Fin 4 → ℝ) :
    finFourToFinTwoComplex v 1 = ⟨v 2, v 3⟩ := (rfl)

@[simp, grind =] theorem finFourToFinTwoComplex_symm_apply (w : Fin 2 → ℂ) :
    finFourToFinTwoComplex.symm w = ![(w 0).re, (w 0).im, (w 1).re, (w 1).im] := (rfl)

@[grind =] theorem finFourToComplexProd_eq_finTwo (v : Fin 4 → ℝ) :
    finFourToComplexProd v = (finFourToFinTwoComplex v 0, finFourToFinTwoComplex v 1) := (rfl)

private noncomputable def complexMatrixToRealMatrix (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toMatrix' (finFourToFinTwoComplex.symm.toLinearMap.comp
    (((Matrix.toLin' M).restrictScalars ℝ).comp finFourToFinTwoComplex.toLinearMap))

private lemma complexMatrixToRealMatrix_mulVec (M : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 4 → ℝ) :
    complexMatrixToRealMatrix M *ᵥ v =
      finFourToFinTwoComplex.symm (M *ᵥ finFourToFinTwoComplex v) := by
  rw [complexMatrixToRealMatrix, LinearMap.toMatrix'_mulVec]; rfl

/-- Canonical injective embedding `U(2) →* SO(4)` via `finFourToFinTwoComplex`. -/
noncomputable def u2ToSO4 :
    Matrix.unitaryGroup (Fin 2) ℂ →* Matrix.specialOrthogonalGroup (Fin 4) ℝ where
  toFun g := ⟨complexMatrixToRealMatrix g.val, by
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    have hstar : g.valᴴ * g.val = 1 := Matrix.UnitaryGroup.star_mul_self g
    refine ⟨orthogonal_of_dotProduct_mulVec fun v ↦ ?_, ?_⟩
    · have hn : ∀ u : Fin 4 → ℝ,
          ((u ⬝ᵥ u : ℝ) : ℂ) = star (finFourToFinTwoComplex u) ⬝ᵥ finFourToFinTwoComplex u :=
        fun u ↦ by
          apply Complex.ext <;> simp [dotProduct, Fin.sum_univ_two, Fin.sum_univ_four] <;> ring
      apply Complex.ofReal_injective
      rw [hn, hn, complexMatrixToRealMatrix_mulVec, LinearEquiv.apply_symm_apply,
        Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hstar,
        Matrix.vecMul_one]
    · rw [complexMatrixToRealMatrix, LinearMap.det_toMatrix']
      have hconj : finFourToFinTwoComplex.symm.toLinearMap.comp
            (((Matrix.toLin' g.val).restrictScalars ℝ).comp finFourToFinTwoComplex.toLinearMap) =
          (finFourToFinTwoComplex.symm : (Fin 2 → ℂ) →ₗ[ℝ] (Fin 4 → ℝ)) ∘ₗ
            ((Matrix.toLin' g.val).restrictScalars ℝ) ∘ₗ
            (finFourToFinTwoComplex.symm.symm : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 2 → ℂ)) :=
        LinearMap.ext fun _ ↦ rfl
      rw [hconj, LinearMap.det_conj, LinearMap.det_restrictScalars, Algebra.norm_complex_apply,
        Matrix.toLin'_apply', Matrix.det_mulVecLin]
      have hdet : (g.valᴴ * g.val).det = 1 := by rw [hstar, Matrix.det_one]
      rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.ofReal_eq_one] at hdet; exact hdet⟩
  map_one' := Subtype.ext <| Matrix.ext_of_mulVec_single fun i ↦ by
    change complexMatrixToRealMatrix 1 *ᵥ Pi.single i 1 = (1 : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ _
    rw [complexMatrixToRealMatrix_mulVec, Matrix.one_mulVec, LinearEquiv.symm_apply_apply,
      Matrix.one_mulVec]
  map_mul' g h := Subtype.ext <| Matrix.ext_of_mulVec_single fun i ↦ by
    change complexMatrixToRealMatrix (g.val * h.val) *ᵥ Pi.single i 1 =
      (complexMatrixToRealMatrix g.val * complexMatrixToRealMatrix h.val) *ᵥ Pi.single i 1
    rw [← Matrix.mulVec_mulVec, complexMatrixToRealMatrix_mulVec, complexMatrixToRealMatrix_mulVec,
      complexMatrixToRealMatrix_mulVec, LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec]

theorem u2ToSO4_def (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    (u2ToSO4 g : Matrix (Fin 4) (Fin 4) ℝ) =
      LinearMap.toMatrix' (finFourToFinTwoComplex.symm.toLinearMap.comp
        (((Matrix.toLin' g.val).restrictScalars ℝ).comp finFourToFinTwoComplex.toLinearMap)) :=
  (rfl)

@[simp, grind =] theorem u2ToSO4_mulVec (g : Matrix.unitaryGroup (Fin 2) ℂ) (v : Fin 4 → ℝ) :
    (u2ToSO4 g).val *ᵥ v = finFourToFinTwoComplex.symm (g.val *ᵥ finFourToFinTwoComplex v) :=
  complexMatrixToRealMatrix_mulVec g.val v

@[grind =] theorem finFourToFinTwoComplex_u2ToSO4_mulVec (g : Matrix.unitaryGroup (Fin 2) ℂ)
    (v : Fin 4 → ℝ) :
    finFourToFinTwoComplex ((u2ToSO4 g).val *ᵥ v) = g.val *ᵥ finFourToFinTwoComplex v := by
  rw [u2ToSO4_mulVec, LinearEquiv.apply_symm_apply]

/-- `Quaternion.u2ToSO4` is injective. -/
theorem u2ToSO4_injective : Function.Injective u2ToSO4 := fun g h hgh ↦
  Subtype.ext <| Matrix.ext_of_mulVec_single fun i ↦ by
    have hv := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦
      finFourToFinTwoComplex (M *ᵥ finFourToFinTwoComplex.symm (Pi.single i 1)))
      (congrArg Subtype.val hgh)
    rwa [finFourToFinTwoComplex_u2ToSO4_mulVec, finFourToFinTwoComplex_u2ToSO4_mulVec,
      LinearEquiv.apply_symm_apply] at hv

/-- `u2ToSO4 g` fixes a nonzero vector in `ℝ⁴` iff `det (g.val - 1) = 0`. -/
theorem exists_u2ToSO4_mulVec_eq_self_iff (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    (∃ v : Fin 4 → ℝ, v ≠ 0 ∧ (u2ToSO4 g).val *ᵥ v = v) ↔ (g.val - 1).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun ⟨v, hv, hfix⟩ ↦
    ⟨finFourToFinTwoComplex v, finFourToFinTwoComplex.map_ne_zero_iff.mpr hv, ?_⟩,
    fun ⟨w, hw, hzero⟩ ↦
    ⟨finFourToFinTwoComplex.symm w, finFourToFinTwoComplex.symm.map_ne_zero_iff.mpr hw, ?_⟩⟩
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← finFourToFinTwoComplex_u2ToSO4_mulVec, hfix,
      sub_self]
  · apply finFourToFinTwoComplex.injective
    rw [finFourToFinTwoComplex_u2ToSO4_mulVec, LinearEquiv.apply_symm_apply]
    rwa [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hzero

/-- Free-action criterion for `u2ToSO4 g` on `ℝ⁴ \ {0}` when `(g.val - 1).det ≠ 0`. -/
theorem u2ToSO4_mulVec_ne_self_of_det_ne_zero {g : Matrix.unitaryGroup (Fin 2) ℂ}
    (hdet : (g.val - 1).det ≠ 0) {v : Fin 4 → ℝ} (hv : v ≠ 0) : (u2ToSO4 g).val *ᵥ v ≠ v :=
  fun hfix ↦ hdet ((exists_u2ToSO4_mulVec_eq_self_iff g).mp ⟨v, hv, hfix⟩)

/-- The `2 × 2` unitary matrix
`(cos θ + i sin θ) • (unitaryEquivSpecialUnitaryGroup (star b)).valᵀ` representing
`(unitCircleQuat θ, b) ∈ S¹ × S³` in `U(2)`. -/
noncomputable def unitCirclePairToU2 (θ : ℝ) (b : unitary ℍ[ℝ]) :
    Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨(⟨Real.cos θ, Real.sin θ⟩ : ℂ) • (unitaryEquivSpecialUnitaryGroup (star b)).valᵀ, by
    have heθ : star (⟨Real.cos θ, Real.sin θ⟩ : ℂ) * ⟨Real.cos θ, Real.sin θ⟩ = 1 := by
      apply Complex.ext
      · simp [← sq, Real.cos_sq_add_sin_sq θ]
      · simp [mul_comm]
    have hT := Matrix.mem_unitaryGroup_iff'.mp <|
      Matrix.transpose_mem_unitaryGroup_iff.mpr
        (unitaryEquivSpecialUnitaryGroup (star b)).property.1
    rw [Matrix.mem_unitaryGroup_iff']
    change ((⟨Real.cos θ, Real.sin θ⟩ : ℂ) •
      (unitaryEquivSpecialUnitaryGroup (star b)).valᵀ)ᴴ * _ = 1
    rw [Matrix.conjTranspose_smul, smul_mul_smul_comm, heθ, one_smul]; exact hT⟩

theorem unitCirclePairToU2_def (θ : ℝ) (b : unitary ℍ[ℝ]) :
    (unitCirclePairToU2 θ b : Matrix (Fin 2) (Fin 2) ℂ) =
      (⟨Real.cos θ, Real.sin θ⟩ : ℂ) • (toComplexMatrix (star b.val))ᵀ := by
  change (⟨Real.cos θ, Real.sin θ⟩ : ℂ) • (unitaryEquivSpecialUnitaryGroup (star b)).valᵀ = _
  rw [coe_unitaryEquivSpecialUnitaryGroup_apply, Unitary.coe_star]

/-- Compatibility `u2ToSO4 (unitCirclePairToU2 θ b) = doubleCoverSO4 (unitCircleQuat θ, b)`. -/
theorem u2ToSO4_unitCirclePairToU2 (θ : ℝ) (b : unitary ℍ[ℝ]) :
    u2ToSO4 (unitCirclePairToU2 θ b) = doubleCoverSO4 (unitCircleQuat θ, b) := by
  apply Subtype.ext; apply Matrix.ext_of_mulVec_single fun i ↦ finFourLinearEquiv.injective ?_
  set v : Fin 4 → ℝ := Pi.single i 1
  have hprod : ∀ u : Fin 4 → ℝ, finFourLinearEquiv u =
      complexProdLinearEquiv (finFourToFinTwoComplex u 0, finFourToFinTwoComplex u 1) := fun u ↦ by
    rw [← finFourToComplexProd_eq_finTwo, complexProdLinearEquiv_finFourToComplexProd]
  have hb_prod : b.val = complexProdLinearEquiv (⟨b.val.re, b.val.imI⟩, ⟨b.val.imJ, b.val.imK⟩) :=
    (complexProdLinearEquiv_apply ⟨b.val.re, b.val.imI⟩ ⟨b.val.imJ, b.val.imK⟩).symm
  rw [finFourLinearEquiv_doubleCoverSO4_mulVec, coe_unitCircleQuat_eq_coeComplex, hprod v,
    ofComplex_mul_complexProdLinearEquiv, Unitary.coe_star, hb_prod,
    complexProdLinearEquiv_mul_star, hprod _, finFourToFinTwoComplex_u2ToSO4_mulVec]
  congr 1; rw [unitCirclePairToU2_def, toComplexMatrix_apply]
  refine Prod.ext ?_ ?_ <;> apply Complex.ext <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Orientation-reversing involution `diag ![1, -1, -1, -1] ∈ O(4)` representing `star`. -/
def quatConjO4 : Matrix.orthogonalGroup (Fin 4) ℝ :=
  ⟨Matrix.diagonal ![1, -1, -1, -1], by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp⟩

theorem quatConjO4_def :
    (quatConjO4 : Matrix (Fin 4) (Fin 4) ℝ) = Matrix.diagonal ![1, -1, -1, -1] := (rfl)

@[grind =] theorem finFourLinearEquiv_quatConjO4_mulVec (v : Fin 4 → ℝ) :
    finFourLinearEquiv (quatConjO4.val *ᵥ v) = star (finFourLinearEquiv v) := by
  change (⟨(Matrix.diagonal ![1, -1, -1, -1] *ᵥ v) 0, (Matrix.diagonal ![1, -1, -1, -1] *ᵥ v) 1,
    (Matrix.diagonal ![1, -1, -1, -1] *ᵥ v) 2, (Matrix.diagonal ![1, -1, -1, -1] *ᵥ v) 3⟩ :
      ℍ[ℝ]) = star (⟨v 0, v 1, v 2, v 3⟩ : ℍ[ℝ])
  ext <;> simp [Matrix.mulVec_diagonal]

@[simp, grind =] theorem det_quatConjO4 : (quatConjO4 : Matrix (Fin 4) (Fin 4) ℝ).det = -1 := by
  rw [quatConjO4_def, Matrix.det_diagonal, Fin.prod_univ_four]; norm_num

@[simp, grind =] theorem quatConjO4_mul_self : quatConjO4 * quatConjO4 = 1 :=
  Subtype.ext <| by
    rw [Submonoid.coe_mul, quatConjO4_def, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Conjugating `doubleCoverSO4 (a, b)` by `quatConjO4` swaps the two unit-quaternion factors. -/
theorem quatConjO4_conj_doubleCoverSO4 (a b : unitary ℍ[ℝ]) :
    quatConjO4.val * (doubleCoverSO4 (a, b)).val * quatConjO4.val =
      (doubleCoverSO4 (b, a)).val :=
  Matrix.ext_of_mulVec_single fun _ ↦ finFourLinearEquiv.injective <| by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, finFourLinearEquiv_quatConjO4_mulVec,
      finFourLinearEquiv_doubleCoverSO4_mulVec, finFourLinearEquiv_quatConjO4_mulVec,
      finFourLinearEquiv_doubleCoverSO4_mulVec]
    simp [Unitary.coe_star, mul_assoc]

private lemma conj_quatConjO4_mem_so4 (g : Matrix.specialOrthogonalGroup (Fin 4) ℝ) :
    quatConjO4.val * g.val * quatConjO4.val ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  have hg := Matrix.mem_specialOrthogonalGroup_iff.mp g.property
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨Submonoid.mul_mem _ (Submonoid.mul_mem _ quatConjO4.property hg.1) quatConjO4.property,
    ?_⟩
  rw [Matrix.det_mul, Matrix.det_mul, det_quatConjO4, hg.2]; norm_num

private lemma conj_quatConjO4_involutive (g : Matrix.specialOrthogonalGroup (Fin 4) ℝ) :
    quatConjO4.val * (quatConjO4.val * g.val * quatConjO4.val) * quatConjO4.val = g.val := by
  have hsq : quatConjO4.val * quatConjO4.val = 1 := congrArg Subtype.val quatConjO4_mul_self
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hsq, Matrix.one_mul, Matrix.mul_assoc, hsq,
    Matrix.mul_one]

/-- Orientation-reversing conjugation by `quatConjO4` as an involutive automorphism of `SO(4)`. -/
def orientRevConjSO4 :
    Matrix.specialOrthogonalGroup (Fin 4) ℝ ≃* Matrix.specialOrthogonalGroup (Fin 4) ℝ where
  toFun g := ⟨quatConjO4.val * g.val * quatConjO4.val, conj_quatConjO4_mem_so4 g⟩
  invFun g := ⟨quatConjO4.val * g.val * quatConjO4.val, conj_quatConjO4_mem_so4 g⟩
  left_inv g := Subtype.ext (conj_quatConjO4_involutive g)
  right_inv g := Subtype.ext (conj_quatConjO4_involutive g)
  map_mul' g h := Subtype.ext <| by
    have hsq : quatConjO4.val * quatConjO4.val = 1 := congrArg Subtype.val quatConjO4_mul_self
    change quatConjO4.val * (g.val * h.val) * quatConjO4.val =
      (quatConjO4.val * g.val * quatConjO4.val) * (quatConjO4.val * h.val * quatConjO4.val)
    calc quatConjO4.val * (g.val * h.val) * quatConjO4.val
        = quatConjO4.val * (g.val * (quatConjO4.val * quatConjO4.val) * h.val) *
            quatConjO4.val := by
          rw [hsq, Matrix.mul_one]
      _ = (quatConjO4.val * g.val * quatConjO4.val) *
            (quatConjO4.val * h.val * quatConjO4.val) := by
          simp only [Matrix.mul_assoc]

theorem orientRevConjSO4_def (g : Matrix.specialOrthogonalGroup (Fin 4) ℝ) :
    (orientRevConjSO4 g : Matrix (Fin 4) (Fin 4) ℝ) =
      quatConjO4.val * g.val * quatConjO4.val := (rfl)

@[simp, grind =] theorem orientRevConjSO4_symm : orientRevConjSO4.symm = orientRevConjSO4 := (rfl)

@[simp, grind =] theorem orientRevConjSO4_doubleCoverSO4 (a b : unitary ℍ[ℝ]) :
    orientRevConjSO4 (doubleCoverSO4 (a, b)) = doubleCoverSO4 (b, a) :=
  Subtype.ext (quatConjO4_conj_doubleCoverSO4 a b)

/-! ### 5. The Hopf ratio map to `OnePoint ℂ` and equivariance -/

private noncomputable def complexRatioOnePoint (z₁ z₂ : ℂ) : OnePoint ℂ := by
  classical exact if z₂ = 0 then ∞ else ((z₁ / z₂ : ℂ) : OnePoint ℂ)

private lemma complexRatioOnePoint_mul_left {c : ℂ} (hc : c ≠ 0) (z₁ z₂ : ℂ) :
    complexRatioOnePoint (c * z₁) (c * z₂) = complexRatioOnePoint z₁ z₂ := by
  by_cases hz₂ : z₂ = 0
  · simp [complexRatioOnePoint, hz₂]
  · simp [complexRatioOnePoint, hz₂, mul_ne_zero hc hz₂, mul_div_mul_left z₁ z₂ hc]

/-- Quaternionic Hopf ratio map `ℍ[ℝ] → OnePoint ℂ`, sending `z₁ + z₂ j` to `z₁ / z₂` (`∞` when
`z₂ = 0`). -/
noncomputable def quatHopfOnePoint (q : ℍ[ℝ]) : OnePoint ℂ :=
  complexRatioOnePoint (complexProdLinearEquiv.symm q).1 (complexProdLinearEquiv.symm q).2

theorem quatHopfOnePoint_complexProdLinearEquiv_of_ne_zero (z₁ : ℂ) {z₂ : ℂ} (hz₂ : z₂ ≠ 0) :
    quatHopfOnePoint (complexProdLinearEquiv (z₁, z₂)) = ((z₁ / z₂ : ℂ) : OnePoint ℂ) := by
  rw [quatHopfOnePoint, LinearEquiv.symm_apply_apply]; simp [complexRatioOnePoint, hz₂]

theorem quatHopfOnePoint_complexProdLinearEquiv_of_eq_zero (z₁ : ℂ) :
    quatHopfOnePoint (complexProdLinearEquiv (z₁, 0)) = ∞ := by
  rw [quatHopfOnePoint, LinearEquiv.symm_apply_apply]; simp [complexRatioOnePoint]

@[simp, grind =] theorem quatHopfOnePoint_one : quatHopfOnePoint 1 = ∞ := by
  have h1 : (1 : ℍ[ℝ]) = complexProdLinearEquiv (1, 0) := by ext <;> simp
  rw [h1, quatHopfOnePoint_complexProdLinearEquiv_of_eq_zero]

@[simp, grind =] theorem quatHopfOnePoint_jUnitary :
    quatHopfOnePoint jUnitary.val = ((0 : ℂ) : OnePoint ℂ) := by
  have hj : jUnitary.val = complexProdLinearEquiv (0, 1) := by ext <;> simp [jUnitary_def]
  rw [hj, quatHopfOnePoint_complexProdLinearEquiv_of_ne_zero 0 one_ne_zero, zero_div]

private noncomputable def onePointAntipodeFun (p : OnePoint ℂ) : OnePoint ℂ := by
  classical
  exact OnePoint.rec (0 : ℂ) (fun z : ℂ ↦ if z = 0 then ∞ else ((-(star z)⁻¹ : ℂ) : OnePoint ℂ)) p

private lemma onePointAntipodeFun_coe_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    onePointAntipodeFun (z : OnePoint ℂ) = ((-(star z)⁻¹ : ℂ) : OnePoint ℂ) := by
  classical change (if z = 0 then ∞ else ((-(star z)⁻¹ : ℂ) : OnePoint ℂ)) = _; simp [hz]

private lemma onePointAntipodeFun_involutive : Function.Involutive onePointAntipodeFun := fun p ↦ by
  induction p using OnePoint.rec with
  | infty => change (if (0 : ℂ) = 0 then ∞ else _) = ∞; simp
  | coe z =>
    by_cases hz : z = 0
    · subst hz; change onePointAntipodeFun (if (0 : ℂ) = 0 then ∞ else _) = _; simp; rfl
    · have hne : -(star z)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (star_ne_zero.mpr hz))
      rw [onePointAntipodeFun_coe_of_ne_zero hz, onePointAntipodeFun_coe_of_ne_zero hne,
        star_neg, star_inv₀, star_star, neg_inv, neg_neg, inv_inv]

/-- Antipodal involution on `OnePoint ℂ` (`∞ ↦ 0`, `0 ↦ ∞`, `z ↦ -(star z)⁻¹`). -/
noncomputable def onePointAntipode : OnePoint ℂ ≃ OnePoint ℂ where
  toFun := onePointAntipodeFun
  invFun := onePointAntipodeFun
  left_inv := onePointAntipodeFun_involutive
  right_inv := onePointAntipodeFun_involutive

@[simp, grind =] theorem onePointAntipode_symm : onePointAntipode.symm = onePointAntipode := (rfl)

@[simp, grind =] theorem onePointAntipode_apply_onePointAntipode (p : OnePoint ℂ) :
    onePointAntipode (onePointAntipode p) = p := onePointAntipodeFun_involutive p

@[simp, grind =] theorem onePointAntipode_infty : onePointAntipode ∞ = ((0 : ℂ) : OnePoint ℂ) :=
  (rfl)

@[simp, grind =] theorem onePointAntipode_zero : onePointAntipode ((0 : ℂ) : OnePoint ℂ) = ∞ := by
  change (if (0 : ℂ) = 0 then ∞ else _) = ∞; simp

@[simp, grind =] theorem onePointAntipode_coe_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    onePointAntipode (z : OnePoint ℂ) = ((-(star z)⁻¹ : ℂ) : OnePoint ℂ) :=
  onePointAntipodeFun_coe_of_ne_zero hz

/-- The antipodal map `Quaternion.onePointAntipode` has no fixed points on `OnePoint ℂ`. -/
theorem onePointAntipode_ne_self (p : OnePoint ℂ) : onePointAntipode p ≠ p := by
  induction p using OnePoint.rec with
  | infty => exact OnePoint.coe_ne_infty 0
  | coe z =>
    by_cases hz : z = 0
    · rw [hz, onePointAntipode_zero]; exact OnePoint.infty_ne_coe 0
    · rw [onePointAntipode_coe_of_ne_zero hz, ne_eq, OnePoint.coe_eq_coe]
      intro hEq; have hmul := congrArg (· * star z) hEq
      rw [neg_mul, inv_mul_cancel₀ (star_ne_zero.mpr hz), Complex.star_def, Complex.mul_conj]
        at hmul
      have hre := congrArg Complex.re hmul
      simp only [Complex.neg_re, Complex.one_re, Complex.ofReal_re] at hre
      linarith [Complex.normSq_nonneg z]

/-- Left multiplication by any nonzero `w : ℂ` preserves `Quaternion.quatHopfOnePoint`. -/
theorem quatHopfOnePoint_ofComplex_mul {w : ℂ} (hw : w ≠ 0) (q : ℍ[ℝ]) :
    quatHopfOnePoint ((w : ℍ[ℝ]) * q) = quatHopfOnePoint q := by
  rcases h : complexProdLinearEquiv.symm q with ⟨z₁, z₂⟩
  have hq : q = complexProdLinearEquiv (z₁, z₂) := by rw [← h, LinearEquiv.apply_symm_apply]
  rw [hq, ofComplex_mul_complexProdLinearEquiv, quatHopfOnePoint, quatHopfOnePoint,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, complexRatioOnePoint_mul_left hw]

/-- Left multiplication by `unitCircleQuat θ` fixes `Quaternion.quatHopfOnePoint`. -/
@[simp, grind =] theorem quatHopfOnePoint_unitCircleQuat_mul (θ : ℝ) (q : ℍ[ℝ]) :
    quatHopfOnePoint ((unitCircleQuat θ).val * q) = quatHopfOnePoint q := by
  have heθ : (⟨Real.cos θ, Real.sin θ⟩ : ℂ) ≠ 0 := fun h0 ↦ by
    have hnorm := congrArg Complex.normSq h0
    simp only [Complex.normSq_apply, map_zero] at hnorm; linarith [Real.cos_sq_add_sin_sq θ]
  rw [coe_unitCircleQuat_eq_coeComplex]; exact quatHopfOnePoint_ofComplex_mul heθ q

/-- Left multiplication by `jUnitary` intertwines `quatHopfOnePoint` with `onePointAntipode`. -/
theorem quatHopfOnePoint_jUnitary_mul {q : ℍ[ℝ]} (hq : q ≠ 0) :
    quatHopfOnePoint (jUnitary.val * q) = onePointAntipode (quatHopfOnePoint q) := by
  rcases h : complexProdLinearEquiv.symm q with ⟨z₁, z₂⟩
  have hq_eq : q = complexProdLinearEquiv (z₁, z₂) := by rw [← h, LinearEquiv.apply_symm_apply]
  have hz_ne : (z₁, z₂) ≠ (0, 0) := fun h0 ↦ hq (hq_eq.trans (h0 ▸ map_zero _))
  rw [hq_eq, jUnitary_def, j_mul_complexProdLinearEquiv]
  by_cases hz₂ : z₂ = 0
  · have hz₁ : z₁ ≠ 0 := fun h₁ ↦ hz_ne (Prod.ext h₁ hz₂)
    rw [hz₂, quatHopfOnePoint_complexProdLinearEquiv_of_eq_zero, onePointAntipode_infty,
      quatHopfOnePoint_complexProdLinearEquiv_of_ne_zero _ (star_ne_zero.mpr hz₁), star_zero,
      neg_zero, zero_div]
  · rw [quatHopfOnePoint_complexProdLinearEquiv_of_ne_zero _ hz₂]
    by_cases hz₁ : z₁ = 0
    · rw [hz₁, zero_div, onePointAntipode_zero, star_zero,
        quatHopfOnePoint_complexProdLinearEquiv_of_eq_zero]
    · rw [quatHopfOnePoint_complexProdLinearEquiv_of_ne_zero _ (star_ne_zero.mpr hz₁),
        onePointAntipode_coe_of_ne_zero (div_ne_zero hz₁ hz₂)]
      congr 1; rw [star_div₀, inv_div, neg_div]

private noncomputable def hopfOnePointSection (p : OnePoint ℂ) : ℍ[ℝ] :=
  OnePoint.rec (complexProdLinearEquiv (1, 0)) (fun z : ℂ ↦ complexProdLinearEquiv (z, 1)) p

private lemma hopfOnePointSection_ne_zero (p : OnePoint ℂ) : hopfOnePointSection p ≠ 0 := by
  induction p using OnePoint.rec with
  | infty =>
    change complexProdLinearEquiv (1, 0) ≠ 0; rw [ne_eq, LinearEquiv.map_eq_zero_iff]; simp
  | coe z =>
    change complexProdLinearEquiv (z, 1) ≠ 0; rw [ne_eq, LinearEquiv.map_eq_zero_iff]; simp

private lemma quatHopfOnePoint_hopfOnePointSection (p : OnePoint ℂ) :
    quatHopfOnePoint (hopfOnePointSection p) = p := by
  induction p using OnePoint.rec with
  | infty => exact quatHopfOnePoint_complexProdLinearEquiv_of_eq_zero 1
  | coe z =>
    change quatHopfOnePoint (complexProdLinearEquiv (z, 1)) = _
    rw [quatHopfOnePoint_complexProdLinearEquiv_of_ne_zero z one_ne_zero, div_one]

private lemma quatHopfOnePoint_mul_eq_hopfOnePointSection_mul {q : ℍ[ℝ]} (hq : q ≠ 0) (u : ℍ[ℝ]) :
    quatHopfOnePoint (q * u) = quatHopfOnePoint (hopfOnePointSection (quatHopfOnePoint q) * u) := by
  rcases h : complexProdLinearEquiv.symm q with ⟨z₁, z₂⟩
  have hq_eq : q = complexProdLinearEquiv (z₁, z₂) := by rw [← h, LinearEquiv.apply_symm_apply]
  have hz_ne : (z₁, z₂) ≠ (0, 0) := fun h0 ↦ hq (hq_eq.trans (h0 ▸ map_zero _))
  by_cases hz₂ : z₂ = 0
  · have hz₁ : z₁ ≠ 0 := fun h₁ ↦ hz_ne (Prod.ext h₁ hz₂)
    have hsec : hopfOnePointSection (quatHopfOnePoint q) = complexProdLinearEquiv (1, 0) := by
      rw [hq_eq, hz₂, quatHopfOnePoint_complexProdLinearEquiv_of_eq_zero]; rfl
    have hscale : q = (z₁ : ℍ[ℝ]) * complexProdLinearEquiv (1, 0) := by
      rw [hq_eq, hz₂, ofComplex_mul_complexProdLinearEquiv, mul_one, mul_zero]
    rw [hsec, hscale, mul_assoc, quatHopfOnePoint_ofComplex_mul hz₁]
  · have hsec : hopfOnePointSection (quatHopfOnePoint q) =
        complexProdLinearEquiv (z₁ / z₂, 1) := by
      rw [hq_eq, quatHopfOnePoint_complexProdLinearEquiv_of_ne_zero z₁ hz₂]; rfl
    have hscale : q = (z₂ : ℍ[ℝ]) * complexProdLinearEquiv (z₁ / z₂, 1) := by
      rw [hq_eq, ofComplex_mul_complexProdLinearEquiv, mul_div_cancel₀ z₁ hz₂, mul_one]
    rw [hsec, hscale, mul_assoc, quatHopfOnePoint_ofComplex_mul hz₂]

private lemma coe_unitary_ne_zero (u : unitary ℍ[ℝ]) : u.val ≠ 0 := fun h0 ↦ by
  have hn := (mem_unitary_iff_normSq_eq_one u.val).mp u.property
  rw [h0, map_zero] at hn; norm_num at hn

/-- Fractional-linear (Möbius) action of `b : unitary ℍ[ℝ]` on `OnePoint ℂ`, satisfying
`quatHopfOnePoint (q * (star b).val) = hopfBaseAction b (quatHopfOnePoint q)` for `q ≠ 0`. -/
noncomputable def hopfBaseAction (b : unitary ℍ[ℝ]) : OnePoint ℂ ≃ OnePoint ℂ where
  toFun p := quatHopfOnePoint (hopfOnePointSection p * (star b).val)
  invFun p := quatHopfOnePoint (hopfOnePointSection p * b.val)
  left_inv p := by
    have hb_mul : star b.val * b.val = 1 := Unitary.coe_star_mul_self b; dsimp only
    rw [← quatHopfOnePoint_mul_eq_hopfOnePointSection_mul
      (mul_ne_zero (hopfOnePointSection_ne_zero p) (coe_unitary_ne_zero (star b))) b.val,
      mul_assoc, Unitary.coe_star, hb_mul, mul_one, quatHopfOnePoint_hopfOnePointSection]
  right_inv p := by
    have hb_mul : b.val * star b.val = 1 := Unitary.coe_mul_star_self b; dsimp only
    rw [← quatHopfOnePoint_mul_eq_hopfOnePointSection_mul
      (mul_ne_zero (hopfOnePointSection_ne_zero p) (coe_unitary_ne_zero b)) (star b).val,
      mul_assoc, Unitary.coe_star, hb_mul, mul_one, quatHopfOnePoint_hopfOnePointSection]

/-- Right multiplication by `(star b).val` descends along `quatHopfOnePoint` to `hopfBaseAction b`.
-/
@[grind =] theorem quatHopfOnePoint_mul_star (b : unitary ℍ[ℝ]) {q : ℍ[ℝ]} (hq : q ≠ 0) :
    quatHopfOnePoint (q * (star b).val) = hopfBaseAction b (quatHopfOnePoint q) :=
  quatHopfOnePoint_mul_eq_hopfOnePointSection_mul hq (star b).val

@[simp, grind =] theorem hopfBaseAction_one (p : OnePoint ℂ) : hopfBaseAction 1 p = p := by
  change quatHopfOnePoint (hopfOnePointSection p * (star (1 : unitary ℍ[ℝ])).val) = p
  rw [star_one, OneMemClass.coe_one, mul_one, quatHopfOnePoint_hopfOnePointSection]

@[simp, grind =] theorem hopfBaseAction_mul (b₁ b₂ : unitary ℍ[ℝ]) (p : OnePoint ℂ) :
    hopfBaseAction (b₁ * b₂) p = hopfBaseAction b₁ (hopfBaseAction b₂ p) := by
  change quatHopfOnePoint (hopfOnePointSection p * (star (b₁ * b₂)).val) = _
  rw [star_mul, Submonoid.coe_mul, ← mul_assoc, quatHopfOnePoint_mul_star b₁
    (mul_ne_zero (hopfOnePointSection_ne_zero p) (coe_unitary_ne_zero (star b₂)))]; rfl

@[simp, grind =] theorem hopfBaseAction_symm (b : unitary ℍ[ℝ]) :
    (hopfBaseAction b).symm = hopfBaseAction b⁻¹ := by
  ext p; change quatHopfOnePoint (hopfOnePointSection p * b.val) =
    quatHopfOnePoint (hopfOnePointSection p * (star b⁻¹).val)
  rw [← Unitary.star_eq_inv, star_star]

private lemma complexProd_mul_star_unitary (b : unitary ℍ[ℝ]) (z₁ z₂ : ℂ) :
    complexProdLinearEquiv (z₁, z₂) * (star b).val =
      complexProdLinearEquiv
        (star (⟨b.val.re, b.val.imI⟩ : ℂ) * z₁ + star (⟨b.val.imJ, b.val.imK⟩ : ℂ) * z₂,
          -(⟨b.val.imJ, b.val.imK⟩ : ℂ) * z₁ + ⟨b.val.re, b.val.imI⟩ * z₂) := by
  rw [Unitary.coe_star]
  exact complexProdLinearEquiv_mul_star z₁ z₂ ⟨b.val.re, b.val.imI⟩ ⟨b.val.imJ, b.val.imK⟩

/-- Explicit Möbius formula for `hopfBaseAction b` on `z : ℂ` away from its pole. -/
theorem hopfBaseAction_coe_of_ne_zero (b : unitary ℍ[ℝ]) (z : ℂ)
    (hden : -(⟨b.val.imJ, b.val.imK⟩ : ℂ) * z + ⟨b.val.re, b.val.imI⟩ ≠ 0) :
    hopfBaseAction b (z : OnePoint ℂ) =
      ((((star (⟨b.val.re, b.val.imI⟩ : ℂ)) * z + star (⟨b.val.imJ, b.val.imK⟩ : ℂ)) /
        (-(⟨b.val.imJ, b.val.imK⟩ : ℂ) * z + ⟨b.val.re, b.val.imI⟩) : ℂ) : OnePoint ℂ) := by
  change quatHopfOnePoint (complexProdLinearEquiv (z, 1) * (star b).val) = _
  rw [complexProd_mul_star_unitary, mul_one, mul_one,
    quatHopfOnePoint_complexProdLinearEquiv_of_ne_zero _ hden]

/-- Explicit formula for `hopfBaseAction b` at its pole in `ℂ`. -/
theorem hopfBaseAction_coe_of_eq_zero (b : unitary ℍ[ℝ]) (z : ℂ)
    (hden : -(⟨b.val.imJ, b.val.imK⟩ : ℂ) * z + ⟨b.val.re, b.val.imI⟩ = 0) :
    hopfBaseAction b (z : OnePoint ℂ) = ∞ := by
  change quatHopfOnePoint (complexProdLinearEquiv (z, 1) * (star b).val) = ∞
  rw [complexProd_mul_star_unitary, mul_one, mul_one, hden,
    quatHopfOnePoint_complexProdLinearEquiv_of_eq_zero]

/-- Explicit formula for `hopfBaseAction b ∞` when `⟨b.val.imJ, b.val.imK⟩ = 0`. -/
theorem hopfBaseAction_infty_of_eq_zero (b : unitary ℍ[ℝ])
    (hβ : (⟨b.val.imJ, b.val.imK⟩ : ℂ) = 0) :
    hopfBaseAction b ∞ = ∞ := by
  change quatHopfOnePoint (complexProdLinearEquiv (1, 0) * (star b).val) = ∞
  rw [complexProd_mul_star_unitary, hβ, neg_zero, zero_mul, mul_zero, add_zero, zero_add,
    mul_zero, quatHopfOnePoint_complexProdLinearEquiv_of_eq_zero]

/-- Explicit formula for `hopfBaseAction b ∞` when `⟨b.val.imJ, b.val.imK⟩ ≠ 0`. -/
theorem hopfBaseAction_infty_of_ne_zero (b : unitary ℍ[ℝ])
    (hβ : (⟨b.val.imJ, b.val.imK⟩ : ℂ) ≠ 0) :
    hopfBaseAction b ∞ =
      ((-(star (⟨b.val.re, b.val.imI⟩ : ℂ)) / ⟨b.val.imJ, b.val.imK⟩ : ℂ) : OnePoint ℂ) := by
  change quatHopfOnePoint (complexProdLinearEquiv (1, 0) * (star b).val) = _
  rw [complexProd_mul_star_unitary, mul_one, mul_zero, add_zero, mul_one, mul_zero, add_zero,
    quatHopfOnePoint_complexProdLinearEquiv_of_ne_zero _ (neg_ne_zero.mpr hβ), div_neg, neg_div]

/-- `onePointAntipode` commutes with `hopfBaseAction b` for every `b : unitary ℍ[ℝ]`. -/
theorem onePointAntipode_hopfBaseAction (b : unitary ℍ[ℝ]) (p : OnePoint ℂ) :
    onePointAntipode (hopfBaseAction b p) = hopfBaseAction b (onePointAntipode p) := by
  set q := hopfOnePointSection p
  have hq : q ≠ 0 := hopfOnePointSection_ne_zero p
  rw [← quatHopfOnePoint_hopfOnePointSection p, ← quatHopfOnePoint_mul_star b hq,
    ← quatHopfOnePoint_jUnitary_mul (mul_ne_zero hq (coe_unitary_ne_zero (star b))),
    ← mul_assoc, quatHopfOnePoint_mul_star b (mul_ne_zero (coe_unitary_ne_zero jUnitary) hq),
    quatHopfOnePoint_jUnitary_mul hq]

/-- Full equivariance of `quatHopfOnePoint` under `doubleCoverSO4 (unitCircleQuat θ, b)`. -/
theorem quatHopfOnePoint_doubleCoverSO4_unitCircleQuat (θ : ℝ) (b : unitary ℍ[ℝ])
    {v : Fin 4 → ℝ} (hv : v ≠ 0) :
    quatHopfOnePoint (finFourLinearEquiv ((doubleCoverSO4 (unitCircleQuat θ, b)).val *ᵥ v)) =
      hopfBaseAction b (quatHopfOnePoint (finFourLinearEquiv v)) := by
  rw [finFourLinearEquiv_doubleCoverSO4_mulVec, mul_assoc, quatHopfOnePoint_unitCircleQuat_mul,
    quatHopfOnePoint_mul_star b (finFourLinearEquiv.map_ne_zero_iff.mpr hv)]

/-- Full equivariance of `quatHopfOnePoint` under
`doubleCoverSO4 (unitCircleQuat θ * jUnitary, b)`. -/
theorem quatHopfOnePoint_doubleCoverSO4_unitCircleQuat_mul_jUnitary (θ : ℝ) (b : unitary ℍ[ℝ])
    {v : Fin 4 → ℝ} (hv : v ≠ 0) :
    quatHopfOnePoint
        (finFourLinearEquiv ((doubleCoverSO4 (unitCircleQuat θ * jUnitary, b)).val *ᵥ v)) =
      onePointAntipode (hopfBaseAction b (quatHopfOnePoint (finFourLinearEquiv v))) := by
  have hq : finFourLinearEquiv v ≠ 0 := finFourLinearEquiv.map_ne_zero_iff.mpr hv
  rw [finFourLinearEquiv_doubleCoverSO4_mulVec, Submonoid.coe_mul, mul_assoc, mul_assoc,
    quatHopfOnePoint_unitCircleQuat_mul,
    quatHopfOnePoint_jUnitary_mul (mul_ne_zero hq (coe_unitary_ne_zero (star b))),
    quatHopfOnePoint_mul_star b hq]

end Quaternion
