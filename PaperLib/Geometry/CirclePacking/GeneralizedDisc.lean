module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SpecialLinear

/-!
# Generalized Discs and Möbius Actions on the Riemann Sphere

On the Riemann sphere `OnePoint ℂ`, conformal Möbius transformations mix bounded Euclidean discs,
Euclidean half-planes, and exteriors of closed Euclidean discs. Every oriented generalized disc is
parameterized by a normalized `2 × 2` Hermitian matrix of determinant `-1`, encoded by a triple
`(alpha, beta, gamma) : ℝ × ℂ × ℝ` satisfying `alpha * gamma - Complex.normSq beta = -1`.

## Main declarations

* `SphericalPacking.GeneralizedDisc`, `hermMatrix`, `quadForm`, `affineForm`, `openDisc`,
  `closedDisc`, `boundaryCircle`, `SphericalPacking.projPoint`.
* `SphericalPacking.GeneralizedDisc.compl`, `conjReflect`, `negConjReflect`,
  `SphericalPacking.sphereConjMap`, `SphericalPacking.negConjMap`.
* `SphericalPacking.GeneralizedDisc.instMulActionGL`, `instMulActionPGL`, `instMulActionPSL`,
  `instMulActionSL`, `SphericalPacking.conjGL`, `openDisc_smul`, `closedDisc_smul`,
  `boundaryCircle_smul`.
* `SphericalPacking.GeneralizedDisc.ofBall`, `upperHalfPlaneAt`, `upperHalfPlane`,
  `lowerHalfPlaneAt`, `lowerHalfPlane`, `exists_sl_smul_eq_upperHalfPlane`,
  `instIsPretransitivePSL`, `openDisc_injective`, `closedDisc_injective`, `boundaryCircle_eq_iff`.

## References

* H. Schwerdtfeger, *Geometry of Complex Numbers*, Dover, 1979, Chapter I.
* A. F. Beardon, *The Geometry of Discrete Groups*, Springer, 1983, §§3.1–3.2.
* K. Stephenson, *Introduction to Circle Packing*, Cambridge Univ. Press, 2005.
* Kenneth Stephenson, *A discrete Schwarzian derivative via circle packing*, arXiv:2503.06334
  (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Complex Matrix OnePoint Set
open scoped MatrixGroups Pointwise

namespace SphericalPacking

/-! ### 1. Carrier, Hermitian Matrix, and Spherical Point Sets -/

/-- A generalized disc on `OnePoint ℂ`, given by a normalized Hermitian triple of det `-1`. -/
@[ext]
structure GeneralizedDisc where
  /-- Top-left real entry (`> 0` bounded disc, `= 0` half-plane, `< 0` exterior disc). -/
  alpha : ℝ
  /-- Top-right complex off-diagonal entry. -/
  beta : ℂ
  /-- Bottom-right real entry. -/
  gamma : ℝ
  /-- Lorentzian normalization `alpha * gamma - |beta|^2 = -1`. -/
  det_eq : alpha * gamma - Complex.normSq beta = -1

namespace GeneralizedDisc
section BasicAPI
variable (D : GeneralizedDisc)

theorem normSq_beta_eq : Complex.normSq D.beta = D.alpha * D.gamma + 1 := by linarith [D.det_eq]

theorem norm_beta_sq : ‖D.beta‖ ^ 2 = D.alpha * D.gamma + 1 := by
  rw [← Complex.normSq_eq_norm_sq, D.normSq_beta_eq]

/-- The `2 × 2` normalized Hermitian matrix `![![alpha, beta], ![star beta, gamma]]` of `D`. -/
def hermMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(D.alpha : ℂ), D.beta], ![star D.beta, (D.gamma : ℂ)]]

theorem hermMatrix_def : D.hermMatrix =
    Matrix.of ![![(D.alpha : ℂ), D.beta], ![star D.beta, (D.gamma : ℂ)]] := by rfl

@[simp, grind =] theorem hermMatrix_zero_zero : D.hermMatrix 0 0 = D.alpha := by rfl

@[simp, grind =] theorem hermMatrix_zero_one : D.hermMatrix 0 1 = D.beta := by rfl

@[simp, grind =] theorem hermMatrix_one_zero : D.hermMatrix 1 0 = star D.beta := by rfl

@[simp, grind =] theorem hermMatrix_one_one : D.hermMatrix 1 1 = D.gamma := by rfl

theorem isHermitian_hermMatrix : D.hermMatrix.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hermMatrix_def]

@[simp, grind =] theorem det_hermMatrix : D.hermMatrix.det = -1 := by
  rw [Matrix.det_fin_two, hermMatrix_zero_zero, hermMatrix_zero_one, hermMatrix_one_zero,
    hermMatrix_one_one, RCLike.star_def, Complex.mul_conj]
  exact_mod_cast D.det_eq

/-- Homogeneous Hermitian quadratic form `Q_D(z₁, z₂)` on `ℂ × ℂ`. -/
def quadForm (z₁ z₂ : ℂ) : ℝ :=
  D.alpha * Complex.normSq z₁ + 2 * (star D.beta * z₁ * star z₂).re + D.gamma * Complex.normSq z₂

theorem quadForm_def (z₁ z₂ : ℂ) : D.quadForm z₁ z₂ = D.alpha * Complex.normSq z₁ +
    2 * (star D.beta * z₁ * star z₂).re + D.gamma * Complex.normSq z₂ := by rfl

@[simp, grind =] theorem quadForm_one_zero : D.quadForm 1 0 = D.alpha := by simp [quadForm_def]

theorem ofReal_quadForm_eq_dotProduct (z₁ z₂ : ℂ) :
    (D.quadForm z₁ z₂ : ℂ) = star ![z₁, z₂] ⬝ᵥ (D.hermMatrix *ᵥ ![z₁, z₂]) := by
  simp only [quadForm_def, Matrix.mulVec_fin_two, hermMatrix_zero_zero, hermMatrix_zero_one,
    hermMatrix_one_zero, hermMatrix_one_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.star_def, dotProduct, Fin.sum_univ_two, RCLike.star_def]
  apply Complex.ext <;> simp [Complex.normSq_apply] <;> ring

theorem quadForm_smul (c z₁ z₂ : ℂ) :
    D.quadForm (c * z₁) (c * z₂) = Complex.normSq c * D.quadForm z₁ z₂ := by
  have hm : star D.beta * (c * z₁) * (star z₂ * star c) =
      (Complex.normSq c : ℂ) * (star D.beta * z₁ * star z₂) := by
    rw [RCLike.star_def, ← Complex.mul_conj c]; ring
  simp only [quadForm_def, map_mul, star_mul, hm, Complex.re_ofReal_mul]; ring

/-- Affine evaluation `q_D(z) = alpha |z|² + 2 Re(conj(beta) z) + gamma` on `ℂ`. -/
def affineForm (z : ℂ) : ℝ := D.alpha * Complex.normSq z + 2 * (star D.beta * z).re + D.gamma
variable (z : ℂ)
theorem affineForm_def : D.affineForm z =
    D.alpha * Complex.normSq z + 2 * (star D.beta * z).re + D.gamma := by rfl

theorem affineForm_eq_quadForm :
    D.affineForm z = D.quadForm z 1 := by simp [affineForm_def, quadForm_def]

/-- Open interior `D° ⊆ OnePoint ℂ` cut out by `Q_D < 0`. -/
def openDisc : Set (OnePoint ℂ) := {p | p.elim (D.alpha < 0) (fun w ↦ D.affineForm w < 0)}

theorem openDisc_def :
    D.openDisc = {p | p.elim (D.alpha < 0) (fun w ↦ D.affineForm w < 0)} := by rfl

/-- Closed generalized disc `D̄ ⊆ OnePoint ℂ` cut out by `Q_D ≤ 0`. -/
def closedDisc : Set (OnePoint ℂ) := {p | p.elim (D.alpha ≤ 0) (fun w ↦ D.affineForm w ≤ 0)}

theorem closedDisc_def :
    D.closedDisc = {p | p.elim (D.alpha ≤ 0) (fun w ↦ D.affineForm w ≤ 0)} := by rfl

/-- Boundary circle `∂D ⊆ OnePoint ℂ` cut out by `Q_D = 0`. -/
def boundaryCircle : Set (OnePoint ℂ) := {p | p.elim (D.alpha = 0) (fun w ↦ D.affineForm w = 0)}

theorem boundaryCircle_def :
    D.boundaryCircle = {p | p.elim (D.alpha = 0) (fun w ↦ D.affineForm w = 0)} := by rfl

@[simp, grind =] theorem coe_mem_openDisc : (z : OnePoint ℂ) ∈ D.openDisc ↔ D.affineForm z < 0 :=
  by rfl

@[simp, grind =] theorem infty_mem_openDisc : (∞ : OnePoint ℂ) ∈ D.openDisc ↔ D.alpha < 0 := by rfl

@[simp, grind =] theorem coe_mem_closedDisc :
    (z : OnePoint ℂ) ∈ D.closedDisc ↔ D.affineForm z ≤ 0 := by rfl

@[simp, grind =] theorem infty_mem_closedDisc :
    (∞ : OnePoint ℂ) ∈ D.closedDisc ↔ D.alpha ≤ 0 := by rfl

@[simp, grind =] theorem coe_mem_boundaryCircle :
    (z : OnePoint ℂ) ∈ D.boundaryCircle ↔ D.affineForm z = 0 := by rfl

@[simp, grind =] theorem infty_mem_boundaryCircle :
    (∞ : OnePoint ℂ) ∈ D.boundaryCircle ↔ D.alpha = 0 := by rfl
end BasicAPI

/-- A generalized disc is uniquely determined by its normalized Hermitian matrix. -/
theorem hermMatrix_injective : Function.Injective hermMatrix := fun _ _ h ↦ by
  ext
  · exact Complex.ofReal_injective (by simpa using congr_fun (congr_fun h 0) 0)
  · simpa using congr_fun (congr_fun h 0) 1
  · exact Complex.ofReal_injective (by simpa using congr_fun (congr_fun h 1) 1)

end GeneralizedDisc

/-- Projective point `[z₁ : z₂] ∈ OnePoint ℂ` (`∞` if `z₂ = 0`, else `z₁ / z₂`). -/
def projPoint (z₁ z₂ : ℂ) : OnePoint ℂ := if z₂ = 0 then ∞ else ↑(z₁ / z₂)

theorem projPoint_def (z₁ z₂ : ℂ) : projPoint z₁ z₂ = if z₂ = 0 then ∞ else ↑(z₁ / z₂) := by rfl

@[simp, grind =] theorem projPoint_zero_right (z : ℂ) : projPoint z 0 = ∞ := by simp [projPoint_def]

@[simp] theorem projPoint_one_right (z : ℂ) : projPoint z 1 = (z : OnePoint ℂ) := by
  simp [projPoint_def]

theorem projPoint_of_ne_zero {z₁ z₂ : ℂ} (hz₂ : z₂ ≠ 0) :
    projPoint z₁ z₂ = ((z₁ / z₂ : ℂ) : OnePoint ℂ) := by simp [projPoint_def, hz₂]

private lemma exists_projPoint_rep (p : OnePoint ℂ) :
    ∃ z₁ z₂ : ℂ, (z₁ ≠ 0 ∨ z₂ ≠ 0) ∧ p = projPoint z₁ z₂ := by
  cases p with
  | infty => exact ⟨1, 0, Or.inl one_ne_zero, (projPoint_zero_right 1).symm⟩
  | coe z => exact ⟨z, 1, Or.inr one_ne_zero, (projPoint_one_right z).symm⟩

namespace GeneralizedDisc

private lemma exists_pos_quadForm_projPoint (D : GeneralizedDisc) {z₁ z₂ : ℂ}
    (h : z₁ ≠ 0 ∨ z₂ ≠ 0) :
    ∃ c > 0, D.quadForm z₁ z₂ = c * (projPoint z₁ z₂).elim D.alpha D.affineForm := by
  by_cases hz₂ : z₂ = 0
  · subst hz₂; refine ⟨Complex.normSq z₁, Complex.normSq_pos.mpr (h.resolve_right (by simp)), ?_⟩
    simpa [projPoint_zero_right] using D.quadForm_smul z₁ 1 0
  · refine ⟨Complex.normSq z₂, Complex.normSq_pos.mpr hz₂, ?_⟩
    rw [projPoint_of_ne_zero hz₂, OnePoint.elim_some, affineForm_eq_quadForm, ← quadForm_smul,
      mul_div_cancel₀ _ hz₂, mul_one]

theorem projPoint_mem_openDisc_iff (D : GeneralizedDisc) {z₁ z₂ : ℂ} (h : z₁ ≠ 0 ∨ z₂ ≠ 0) :
    projPoint z₁ z₂ ∈ D.openDisc ↔ D.quadForm z₁ z₂ < 0 := by
  obtain ⟨c, hc, hq⟩ := D.exists_pos_quadForm_projPoint h; rw [hq]; cases projPoint z₁ z₂ <;>
    exact ⟨mul_neg_of_pos_of_neg hc, (neg_of_mul_neg_right · hc.le)⟩

theorem projPoint_mem_closedDisc_iff (D : GeneralizedDisc) {z₁ z₂ : ℂ} (h : z₁ ≠ 0 ∨ z₂ ≠ 0) :
    projPoint z₁ z₂ ∈ D.closedDisc ↔ D.quadForm z₁ z₂ ≤ 0 := by
  obtain ⟨c, hc, hq⟩ := D.exists_pos_quadForm_projPoint h; rw [hq]; cases projPoint z₁ z₂ <;>
    exact ⟨mul_nonpos_of_nonneg_of_nonpos hc.le, (nonpos_of_mul_nonpos_right · hc)⟩

theorem projPoint_mem_boundaryCircle_iff (D : GeneralizedDisc) {z₁ z₂ : ℂ} (h : z₁ ≠ 0 ∨ z₂ ≠ 0) :
    projPoint z₁ z₂ ∈ D.boundaryCircle ↔ D.quadForm z₁ z₂ = 0 := by
  obtain ⟨c, hc, hq⟩ := D.exists_pos_quadForm_projPoint h; rw [hq, mul_eq_zero]
  cases projPoint z₁ z₂ <;> exact ⟨Or.inr, fun hp ↦ hp.resolve_left hc.ne'⟩

/-! ### 2. Complementation and Anti-Conformal Reflections -/

section Compl
variable (D : GeneralizedDisc)

/-- Orientation-reversed complement `(-alpha, -beta, -gamma)` of `D`. -/
def compl : GeneralizedDisc := ⟨-D.alpha, -D.beta, -D.gamma, by simpa using D.det_eq⟩

theorem compl_def : D.compl = ⟨-D.alpha, -D.beta, -D.gamma, by simpa using D.det_eq⟩ := by rfl

@[simp, grind =] theorem alpha_compl : D.compl.alpha = -D.alpha := by rfl

@[simp, grind =] theorem beta_compl : D.compl.beta = -D.beta := by rfl

@[simp, grind =] theorem gamma_compl : D.compl.gamma = -D.gamma := by rfl

@[simp, grind =] theorem hermMatrix_compl : D.compl.hermMatrix = -D.hermMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hermMatrix_def]

@[simp, grind =] theorem quadForm_compl (z₁ z₂ : ℂ) : D.compl.quadForm z₁ z₂ = -D.quadForm z₁ z₂ :=
  by simp only [quadForm_def, alpha_compl, beta_compl, gamma_compl,
    star_neg, neg_mul, Complex.neg_re]; ring

@[simp, grind =] theorem affineForm_compl (z : ℂ) : D.compl.affineForm z = -D.affineForm z := by
  rw [affineForm_eq_quadForm, affineForm_eq_quadForm, quadForm_compl]

@[simp, grind =] theorem compl_compl : D.compl.compl = D := by ext <;> simp

/-- No generalized disc equals its own complement. -/
theorem compl_ne_self : D.compl ≠ D := fun h ↦ by
  have ha : D.alpha = 0 := by linarith [show -D.alpha = D.alpha by simpa using congr_arg alpha h]
  have hb' : -D.beta = D.beta := by simpa using congr_arg beta h
  have hb : D.beta = 0 := by linear_combination -(1 / 2 : ℂ) * hb'
  have hdet := D.det_eq; rw [ha, hb] at hdet; norm_num at hdet

@[simp] theorem openDisc_compl : D.compl.openDisc = D.closedDiscᶜ := by ext p; cases p <;> simp

@[simp] theorem closedDisc_compl : D.compl.closedDisc = D.openDiscᶜ := by ext p; cases p <;> simp

@[simp] theorem boundaryCircle_compl : D.compl.boundaryCircle = D.boundaryCircle := by
  ext p; cases p <;> simp

theorem openDisc_subset_closedDisc : D.openDisc ⊆ D.closedDisc := fun p _ ↦ by
  cases p <;> simp_all [le_of_lt]

theorem boundaryCircle_subset_closedDisc : D.boundaryCircle ⊆ D.closedDisc := fun p _ ↦ by
  cases p <;> simp_all

theorem disjoint_openDisc_boundaryCircle : Disjoint D.openDisc D.boundaryCircle :=
  Set.disjoint_left.mpr fun p _ _ ↦ by cases p <;> simp_all

@[simp] theorem openDisc_union_boundaryCircle : D.openDisc ∪ D.boundaryCircle = D.closedDisc := by
  ext p; cases p <;> simp [le_iff_lt_or_eq]
end Compl
end GeneralizedDisc

private def sphereRefl (f : ℂ → ℂ) (hf : Function.Involutive f) : OnePoint ℂ ≃ OnePoint ℂ where
  toFun p := p.elim ∞ fun z : ℂ ↦ (f z : OnePoint ℂ)
  invFun p := p.elim ∞ fun z : ℂ ↦ (f z : OnePoint ℂ)
  left_inv p := by cases p <;> simp [hf _]
  right_inv p := by cases p <;> simp [hf _]

/-- Complex-conjugation reflection on `OnePoint ℂ` (`∞ ↦ ∞`, `z ↦ star z`). -/
def sphereConjMap : OnePoint ℂ ≃ OnePoint ℂ := sphereRefl star star_involutive

@[simp, grind =] theorem sphereConjMap_infty : sphereConjMap ∞ = ∞ := by rfl

@[simp, grind =] theorem sphereConjMap_coe (z : ℂ) :
    sphereConjMap (z : OnePoint ℂ) = ((star z : ℂ) : OnePoint ℂ) := by rfl

@[simp, grind =] theorem sphereConjMap_symm : sphereConjMap.symm = sphereConjMap := by
  ext p; cases p <;> rfl

@[simp, grind =] theorem sphereConjMap_sphereConjMap (p : OnePoint ℂ) :
    sphereConjMap (sphereConjMap p) = p :=
  sphereConjMap.left_inv p

/-- Negative-conjugation reflection across the imaginary axis (`∞ ↦ ∞`, `z ↦ -star z`). -/
def negConjMap : OnePoint ℂ ≃ OnePoint ℂ := sphereRefl (fun z ↦ -star z) fun z ↦ by simp

@[simp, grind =] theorem negConjMap_infty : negConjMap ∞ = ∞ := by rfl

@[simp, grind =] theorem negConjMap_coe (z : ℂ) :
    negConjMap (z : OnePoint ℂ) = ((-star z : ℂ) : OnePoint ℂ) := by rfl

@[simp, grind =] theorem negConjMap_symm : negConjMap.symm = negConjMap := by
  ext p; cases p <;> rfl

@[simp, grind =] theorem negConjMap_negConjMap (p : OnePoint ℂ) : negConjMap (negConjMap p) = p :=
  negConjMap.left_inv p

namespace GeneralizedDisc
section Reflections
variable (D : GeneralizedDisc)

/-- Complex-conjugation reflection `(alpha, star beta, gamma)` of a generalized disc. -/
def conjReflect : GeneralizedDisc :=
  ⟨D.alpha, star D.beta, D.gamma, by simpa [RCLike.star_def] using D.det_eq⟩

theorem conjReflect_def : D.conjReflect =
    ⟨D.alpha, star D.beta, D.gamma, by simpa [RCLike.star_def] using D.det_eq⟩ := by rfl

@[simp, grind =] theorem alpha_conjReflect : D.conjReflect.alpha = D.alpha := by rfl

@[simp, grind =] theorem beta_conjReflect : D.conjReflect.beta = star D.beta := by rfl

@[simp, grind =] theorem gamma_conjReflect : D.conjReflect.gamma = D.gamma := by rfl

@[simp, grind =] theorem hermMatrix_conjReflect :
    D.conjReflect.hermMatrix = D.hermMatrix.map (starRingEnd ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hermMatrix_def, RCLike.star_def]

@[simp, grind =] theorem conjReflect_conjReflect :
    D.conjReflect.conjReflect = D := by ext <;> simp

@[simp] theorem conjReflect_compl : D.compl.conjReflect = D.conjReflect.compl := by ext <;> simp

@[simp, grind =] theorem affineForm_conjReflect (z : ℂ) :
    D.conjReflect.affineForm z = D.affineForm (star z) := by
  simp only [affineForm_def, alpha_conjReflect, beta_conjReflect, gamma_conjReflect,
    Complex.normSq_apply, RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

private lemma image_refl_eq {D R : GeneralizedDisc} (m : OnePoint ℂ ≃ OnePoint ℂ) (hm : m.symm = m)
    {P : GeneralizedDisc → Set (OnePoint ℂ)}
    (hp : ∀ p : OnePoint ℂ, p ∈ P R ↔ m p ∈ P D) : P R = m '' P D := by
  ext p; rw [Equiv.image_eq_preimage_symm, hm]; exact hp p

@[simp] theorem openDisc_conjReflect : D.conjReflect.openDisc = sphereConjMap '' D.openDisc :=
  image_refl_eq sphereConjMap sphereConjMap_symm fun p ↦ by cases p <;> simp

@[simp] theorem closedDisc_conjReflect :
    D.conjReflect.closedDisc = sphereConjMap '' D.closedDisc :=
  image_refl_eq sphereConjMap sphereConjMap_symm fun p ↦ by cases p <;> simp

@[simp] theorem boundaryCircle_conjReflect :
    D.conjReflect.boundaryCircle = sphereConjMap '' D.boundaryCircle :=
  image_refl_eq sphereConjMap sphereConjMap_symm fun p ↦ by cases p <;> simp

/-- Negative-conjugation reflection `(alpha, -star beta, gamma)` of a generalized disc. -/
def negConjReflect : GeneralizedDisc :=
  ⟨D.alpha, -star D.beta, D.gamma, by simpa [RCLike.star_def] using D.det_eq⟩

theorem negConjReflect_def : D.negConjReflect =
    ⟨D.alpha, -star D.beta, D.gamma, by simpa [RCLike.star_def] using D.det_eq⟩ := by rfl

@[simp, grind =] theorem alpha_negConjReflect : D.negConjReflect.alpha = D.alpha := by rfl

@[simp, grind =] theorem beta_negConjReflect : D.negConjReflect.beta = -star D.beta := by rfl

@[simp, grind =] theorem gamma_negConjReflect : D.negConjReflect.gamma = D.gamma := by rfl

@[simp, grind =] theorem negConjReflect_negConjReflect :
    D.negConjReflect.negConjReflect = D := by ext <;> simp

@[simp] theorem negConjReflect_compl :
    D.compl.negConjReflect = D.negConjReflect.compl := by ext <;> simp

@[simp, grind =] theorem affineForm_negConjReflect (z : ℂ) :
    D.negConjReflect.affineForm z = D.affineForm (-star z) := by
  simp only [affineForm_def, alpha_negConjReflect, beta_negConjReflect, gamma_negConjReflect,
    Complex.normSq_apply, RCLike.star_def, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.conj_re, Complex.conj_im]; ring

@[simp] theorem openDisc_negConjReflect : D.negConjReflect.openDisc = negConjMap '' D.openDisc :=
  image_refl_eq negConjMap negConjMap_symm fun p ↦ by cases p <;> simp

@[simp] theorem closedDisc_negConjReflect :
    D.negConjReflect.closedDisc = negConjMap '' D.closedDisc :=
  image_refl_eq negConjMap negConjMap_symm fun p ↦ by cases p <;> simp

@[simp] theorem boundaryCircle_negConjReflect :
    D.negConjReflect.boundaryCircle = negConjMap '' D.boundaryCircle :=
  image_refl_eq negConjMap negConjMap_symm fun p ↦ by cases p <;> simp
end Reflections
end GeneralizedDisc

/-! ### 3. Möbius Congruence Actions (`GL (Fin 2) ℂ`, `PGL(2, ℂ)`, `PSL(2, ℂ)`) -/

/-- Entrywise complex conjugation automorphism on `GL (Fin 2) ℂ`. -/
def conjGL : GL (Fin 2) ℂ →* GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.map (starRingEnd ℂ)

theorem conjGL_def (g : GL (Fin 2) ℂ) :
    conjGL g = Matrix.GeneralLinearGroup.map (starRingEnd ℂ) g := by rfl

@[simp, grind =] theorem coe_conjGL (g : GL (Fin 2) ℂ) :
    ((conjGL g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      (g : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ) := by rfl

namespace GeneralizedDisc

private def smulHermMatrix (g : GL (Fin 2) ℂ) (D : GeneralizedDisc) : Matrix (Fin 2) (Fin 2) ℂ :=
  (‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖⁻¹ : ℝ) •
    ((g : Matrix (Fin 2) (Fin 2) ℂ).adjugate.conjTranspose * D.hermMatrix *
      (g : Matrix (Fin 2) (Fin 2) ℂ).adjugate)

private lemma isHermitian_smulHermMatrix (g : GL (Fin 2) ℂ) (D : GeneralizedDisc) :
    (smulHermMatrix g D).IsHermitian := by
  rw [Matrix.IsHermitian, smulHermMatrix, Matrix.conjTranspose_smul, star_trivial,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    D.isHermitian_hermMatrix.eq, Matrix.mul_assoc]

private lemma det_smulHermMatrix (g : GL (Fin 2) ℂ) (D : GeneralizedDisc) :
    (smulHermMatrix g D).det = -1 := by
  set M : Matrix (Fin 2) (Fin 2) ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ)
  have hnorm : ‖M.det‖ ≠ 0 := norm_ne_zero_iff.mpr g.det_ne_zero
  have hadj : M.adjugate.det = M.det := by
    rw [Matrix.adjugate_fin_two, Matrix.det_fin_two, Matrix.det_fin_two]; simp; ring
  have hsmul : ((‖M.det‖⁻¹ : ℝ) • (M.adjugate.conjTranspose * D.hermMatrix * M.adjugate)) =
      (((‖M.det‖⁻¹ : ℝ) : ℂ) • (M.adjugate.conjTranspose * D.hermMatrix * M.adjugate)) := by
    ext i j; simp [Complex.real_smul]
  rw [smulHermMatrix, hsmul, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_conjTranspose, hadj, D.det_hermMatrix, RCLike.star_def]
  have hc : (starRingEnd ℂ) M.det * -1 * M.det = -((‖M.det‖ : ℂ) ^ 2) := by
    rw [show (starRingEnd ℂ) M.det * -1 * M.det = -(M.det * (starRingEnd ℂ) M.det) by ring,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  rw [hc]; push_cast; field_simp [hnorm]

private lemma smulHermMatrix_mk (g : GL (Fin 2) ℂ) (D : GeneralizedDisc) :
    Matrix.of ![![((smulHermMatrix g D 0 0).re : ℂ), smulHermMatrix g D 0 1],
      ![star (smulHermMatrix g D 0 1), ((smulHermMatrix g D 1 1).re : ℂ)]] =
      smulHermMatrix g D := by
  have hH := isHermitian_smulHermMatrix g D; ext i j; fin_cases i <;> fin_cases j
  · exact Complex.ext rfl (Complex.conj_eq_iff_im.mp (congr_fun (congr_fun hH 0) 0)).symm
  · rfl
  · simpa using congr_fun (congr_fun hH 1) 0
  · exact Complex.ext rfl (Complex.conj_eq_iff_im.mp (congr_fun (congr_fun hH 1) 1)).symm

/-- Normalized adjugate congruence action of `GL (Fin 2) ℂ` on `GeneralizedDisc`. -/
def glSmul (g : GL (Fin 2) ℂ) (D : GeneralizedDisc) : GeneralizedDisc where
  alpha := (smulHermMatrix g D 0 0).re; beta := smulHermMatrix g D 0 1
  gamma := (smulHermMatrix g D 1 1).re
  det_eq := by
    have hdet := det_smulHermMatrix g D
    rw [← smulHermMatrix_mk g D, Matrix.det_fin_two] at hdet
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.star_def,
      Complex.mul_conj] at hdet
    exact_mod_cast hdet

private lemma hermMatrix_glSmul (g : GL (Fin 2) ℂ) (D : GeneralizedDisc) :
    (glSmul g D).hermMatrix = smulHermMatrix g D := by
  rw [hermMatrix_def]; exact smulHermMatrix_mk g D

/-- Left group action of `GL (Fin 2) ℂ` on `GeneralizedDisc`. -/
instance instMulActionGL : MulAction (GL (Fin 2) ℂ) GeneralizedDisc where
  smul := glSmul
  one_smul D := hermMatrix_injective <| by
    change (glSmul 1 D).hermMatrix = D.hermMatrix; rw [hermMatrix_glSmul]; simp [smulHermMatrix]
  mul_smul g₁ g₂ D := hermMatrix_injective <| by
    have hadj : ((g₁ : Matrix (Fin 2) (Fin 2) ℂ) * (g₂ : Matrix (Fin 2) (Fin 2) ℂ)).adjugate =
        (g₂ : Matrix (Fin 2) (Fin 2) ℂ).adjugate * (g₁ : Matrix (Fin 2) (Fin 2) ℂ).adjugate := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    change (glSmul (g₁ * g₂) D).hermMatrix = (glSmul g₁ (glSmul g₂ D)).hermMatrix
    rw [hermMatrix_glSmul, hermMatrix_glSmul]
    simp only [smulHermMatrix, hermMatrix_glSmul, Units.val_mul, Matrix.det_mul, norm_mul,
      mul_inv, hadj, Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      Matrix.mul_assoc]

/-- Normalized adjugate congruence formula for the Hermitian matrix of `g • D`. -/
theorem hermMatrix_smul (g : GL (Fin 2) ℂ) (D : GeneralizedDisc) :
    (g • D).hermMatrix = (‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖⁻¹ : ℝ) •
      ((g : Matrix (Fin 2) (Fin 2) ℂ).adjugate.conjTranspose * D.hermMatrix *
        (g : Matrix (Fin 2) (Fin 2) ℂ).adjugate) := hermMatrix_glSmul g D

@[simp] theorem scalar_smul (u : ℂˣ) (D : GeneralizedDisc) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) u • D = D := by
  apply hermMatrix_injective; rw [hermMatrix_smul]
  have hcoe : ((Matrix.GeneralLinearGroup.scalar (Fin 2) u : GL (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) = (u : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
  have hadj : ((u : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).adjugate =
      (u : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
  have hu : ‖(u : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr u.ne_zero
  rw [hcoe, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, norm_pow, hadj,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one, smul_smul, RCLike.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  ext i j; simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  push_cast; field_simp [hu]

@[simp] theorem compl_smul (g : GL (Fin 2) ℂ) (D : GeneralizedDisc) :
    g • D.compl = (g • D).compl := hermMatrix_injective <| by
  rw [hermMatrix_compl, hermMatrix_smul, hermMatrix_smul, hermMatrix_compl,
    Matrix.mul_neg, Matrix.neg_mul, smul_neg]

/-- Compatibility of the `GL (Fin 2) ℂ` action with complex-conjugation reflection. -/
theorem conjReflect_smul (g : GL (Fin 2) ℂ) (D : GeneralizedDisc) :
    (g • D).conjReflect = conjGL g • D.conjReflect := hermMatrix_injective <| by
  rw [hermMatrix_conjReflect, hermMatrix_smul, hermMatrix_smul,
    hermMatrix_conjReflect, coe_conjGL]
  set M : Matrix (Fin 2) (Fin 2) ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ)
  have hnorm : ‖(M.map (starRingEnd ℂ)).det‖ = ‖M.det‖ := by
    rw [show (M.map (starRingEnd ℂ)).det = (starRingEnd ℂ) M.det by
      rw [Matrix.det_fin_two, Matrix.det_fin_two]; simp, RCLike.norm_conj]
  have hadj : (M.map (starRingEnd ℂ)).adjugate = M.adjugate.map (starRingEnd ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
  have hct : (M.adjugate.map (starRingEnd ℂ)).conjTranspose =
      M.adjugate.conjTranspose.map (starRingEnd ℂ) := by
    ext i j; simp [Matrix.conjTranspose_apply, RCLike.star_def]
  rw [hnorm, hadj, hct]; ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul]

/-- Conformal covariance `Q_{g • D}(g v) = ‖det g‖ Q_D(v)` of the homogeneous Hermitian form. -/
theorem quadForm_smul_mulVec (g : GL (Fin 2) ℂ) (D : GeneralizedDisc) (z₁ z₂ : ℂ) :
    (g • D).quadForm (g 0 0 * z₁ + g 0 1 * z₂) (g 1 0 * z₁ + g 1 1 * z₂) =
      ‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖ * D.quadForm z₁ z₂ := by
  apply Complex.ofReal_injective
  rw [ofReal_quadForm_eq_dotProduct, Complex.ofReal_mul, ofReal_quadForm_eq_dotProduct,
    hermMatrix_smul]
  set M : Matrix (Fin 2) (Fin 2) ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ)
  set v : Fin 2 → ℂ := ![z₁, z₂]
  have hmv : ![g 0 0 * z₁ + g 0 1 * z₂, g 1 0 * z₁ + g 1 1 * z₂] = M *ᵥ v := by
    rw [Matrix.mulVec_fin_two]; rfl
  have hnorm_ne : (‖M.det‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr g.det_ne_zero)
  have hadj_v : M.adjugate *ᵥ (M *ᵥ v) = M.det • v := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hreal : ∀ u : Fin 2 → ℂ, ((‖M.det‖⁻¹ : ℝ) • u) = (((‖M.det‖⁻¹ : ℝ) : ℂ) • u) :=
    fun u ↦ by ext i; simp [Complex.real_smul]
  have hct_dot : ∀ x y : Fin 2 → ℂ,
      star x ⬝ᵥ (M.adjugate.conjTranspose *ᵥ y) = star (M.adjugate *ᵥ x) ⬝ᵥ y := fun x y ↦ by
    simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Pi.star_def, star_add, star_mul]; ring
  have hvec : (M.adjugate.conjTranspose * D.hermMatrix * M.adjugate) *ᵥ (M *ᵥ v) =
      M.adjugate.conjTranspose *ᵥ (D.hermMatrix *ᵥ (M.det • v)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hadj_v]
  rw [hmv, Matrix.smul_mulVec, hreal, dotProduct_smul, hvec, hct_dot, hadj_v,
    Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct]
  simp only [smul_eq_mul, RCLike.star_def]
  have hdet_sq : M.det * (starRingEnd ℂ) M.det = (‖M.det‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  rw [← mul_assoc M.det, hdet_sq, Complex.ofReal_inv]; field_simp [hnorm_ne]

private lemma gl_smul_projPoint (g : GL (Fin 2) ℂ) {z₁ z₂ : ℂ} (h : z₁ ≠ 0 ∨ z₂ ≠ 0) :
    g • projPoint z₁ z₂ = projPoint (g 0 0 * z₁ + g 0 1 * z₂) (g 1 0 * z₁ + g 1 1 * z₂) := by
  by_cases hz₂ : z₂ = 0
  · subst hz₂; have hz₁ : z₁ ≠ 0 := h.resolve_right (by simp)
    rw [projPoint_zero_right, OnePoint.smul_infty_eq_ite]
    simp only [mul_zero, add_zero, projPoint_def, mul_eq_zero, hz₁, or_false]
    split_ifs <;> simp [mul_div_mul_right _ _ hz₁]
  · rw [projPoint_of_ne_zero hz₂, OnePoint.smul_some_eq_ite, projPoint_def]
    have hd : g.val 1 0 * z₁ + g.val 1 1 * z₂ = (g.val 1 0 * (z₁ / z₂) + g.val 1 1) * z₂ := by
      field_simp [hz₂]
    have hn : g.val 0 0 * z₁ + g.val 0 1 * z₂ = (g.val 0 0 * (z₁ / z₂) + g.val 0 1) * z₂ := by
      field_simp [hz₂]
    simp only [hd, hn, mul_eq_zero, hz₂, or_false, mul_div_mul_right _ _ hz₂]

private lemma mulVec_ne_zero_or (g : GL (Fin 2) ℂ) {z₁ z₂ : ℂ} (h : z₁ ≠ 0 ∨ z₂ ≠ 0) :
    g 0 0 * z₁ + g 0 1 * z₂ ≠ 0 ∨ g 1 0 * z₁ + g 1 1 * z₂ ≠ 0 := by
  by_contra h0; push Not at h0; set v : Fin 2 → ℂ := ![z₁, z₂]
  have hmv : g.val *ᵥ v = 0 := by
    rw [Matrix.mulVec_fin_two]; ext i; fin_cases i <;> simp [v, h0.1, h0.2]
  have hv0 : v = 0 := by
    have h1 := congr_arg ((g⁻¹ : GL (Fin 2) ℂ).val *ᵥ ·) hmv
    rwa [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Units.inv_mul g, Matrix.one_mulVec] at h1
  exact h.elim (fun h1 ↦ h1 (congr_fun hv0 0)) (fun h2 ↦ h2 (congr_fun hv0 1))

private lemma smul_mem_openDisc_iff (g : GL (Fin 2) ℂ) (D : GeneralizedDisc) (p : OnePoint ℂ) :
    g • p ∈ (g • D).openDisc ↔ p ∈ D.openDisc := by
  have hpos : 0 < ‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖ := norm_pos_iff.mpr g.det_ne_zero
  obtain ⟨z₁, z₂, ho, rfl⟩ := exists_projPoint_rep p
  rw [gl_smul_projPoint g ho, projPoint_mem_openDisc_iff _ (mulVec_ne_zero_or g ho),
    projPoint_mem_openDisc_iff _ ho, quadForm_smul_mulVec]
  exact ⟨(neg_of_mul_neg_right · hpos.le), mul_neg_of_pos_of_neg hpos⟩

private lemma smul_mem_boundaryCircle_iff (g : GL (Fin 2) ℂ) (D : GeneralizedDisc)
    (p : OnePoint ℂ) : g • p ∈ (g • D).boundaryCircle ↔ p ∈ D.boundaryCircle := by
  have hne : ‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖ ≠ 0 := norm_ne_zero_iff.mpr g.det_ne_zero
  obtain ⟨z₁, z₂, ho, rfl⟩ := exists_projPoint_rep p
  rw [gl_smul_projPoint g ho, projPoint_mem_boundaryCircle_iff _ (mulVec_ne_zero_or g ho),
    projPoint_mem_boundaryCircle_iff _ ho, quadForm_smul_mulVec, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left hne, Or.inr⟩

section SetEquiv
variable (g : GL (Fin 2) ℂ) (D : GeneralizedDisc)
@[simp] theorem openDisc_smul : (g • D).openDisc = g • D.openDisc := by
  ext p; rw [Set.mem_smul_set_iff_inv_smul_mem]; simpa using smul_mem_openDisc_iff g D (g⁻¹ • p)

theorem openDisc_smul_eq_image :
    (g • D).openDisc = (g • ·) '' D.openDisc := by rw [openDisc_smul, Set.image_smul]

@[simp] theorem boundaryCircle_smul : (g • D).boundaryCircle = g • D.boundaryCircle := by
  ext p; rw [Set.mem_smul_set_iff_inv_smul_mem]
  simpa using smul_mem_boundaryCircle_iff g D (g⁻¹ • p)

theorem boundaryCircle_smul_eq_image :
    (g • D).boundaryCircle = (g • ·) '' D.boundaryCircle := by
  rw [boundaryCircle_smul, Set.image_smul]

@[simp] theorem closedDisc_smul : (g • D).closedDisc = g • D.closedDisc := by
  rw [← openDisc_union_boundaryCircle, ← openDisc_union_boundaryCircle,
    openDisc_smul, boundaryCircle_smul, Set.smul_set_union]

theorem closedDisc_smul_eq_image :
    (g • D).closedDisc = (g • ·) '' D.closedDisc := by rw [closedDisc_smul, Set.image_smul]
end SetEquiv

/-- Descended action of `PGL(2, ℂ)` on `GeneralizedDisc`. -/
instance instMulActionPGL : MulAction PGL(2, ℂ) GeneralizedDisc :=
  Matrix.ProjGenLinGroup.mulActionOfGL scalar_smul

@[simp] theorem pglMk_smul (g : GL (Fin 2) ℂ) (D : GeneralizedDisc) :
    Matrix.ProjGenLinGroup.mk g • D = g • D := by rfl

/-- Descended action of `PSL(2, ℂ)` on `GeneralizedDisc` via `toPGL : PSL(2, ℂ) →* PGL(2, ℂ)`. -/
instance instMulActionPSL : MulAction PSL(2, ℂ) GeneralizedDisc :=
  MulAction.compHom GeneralizedDisc Matrix.ProjectiveSpecialLinearGroup.toPGL

@[simp] theorem toPGL_smul (g : PSL(2, ℂ)) (D : GeneralizedDisc) :
    Matrix.ProjectiveSpecialLinearGroup.toPGL g • D = g • D := by rfl

@[simp] theorem pslMk_smul (g : SL(2, ℂ)) (D : GeneralizedDisc) :
    (g : PSL(2, ℂ)) • D = (g : GL (Fin 2) ℂ) • D := by rfl

/-- Induced action of `SL(2, ℂ)` on `GeneralizedDisc`. -/
instance instMulActionSL : MulAction SL(2, ℂ) GeneralizedDisc :=
  MulAction.compHom GeneralizedDisc Matrix.SpecialLinearGroup.toGL

theorem sl_smul_def (g : SL(2, ℂ)) (D : GeneralizedDisc) :
    g • D = (g : GL (Fin 2) ℂ) • D := by rfl

section ProjectiveSetEquiv
variable (g : PGL(2, ℂ)) (h : PSL(2, ℂ)) (D : GeneralizedDisc)
private lemma pgl_set_smul {f : GeneralizedDisc → Set (OnePoint ℂ)}
    (hf : ∀ x : GL (Fin 2) ℂ, f (x • D) = x • f D) : f (g • D) = g • f D := by
  induction g using Matrix.ProjGenLinGroup.induction_on with
  | mk x => ext p; simp [Set.mem_smul_set_iff_inv_smul_mem, ← map_inv, hf]

private lemma psl_set_smul {f : GeneralizedDisc → Set (OnePoint ℂ)}
    (hf : ∀ x : GL (Fin 2) ℂ, f (x • D) = x • f D) : f (h • D) = h • f D := by
  induction h using QuotientGroup.induction_on with
  | H x => ext p; simp [Set.mem_smul_set_iff_inv_smul_mem, ← QuotientGroup.mk_inv, hf]

@[simp] theorem compl_pgl_smul : g • D.compl = (g • D).compl := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk g => simp

@[simp] theorem openDisc_pgl_smul :
    (g • D).openDisc = g • D.openDisc := pgl_set_smul g D (openDisc_smul · D)

@[simp] theorem closedDisc_pgl_smul :
    (g • D).closedDisc = g • D.closedDisc := pgl_set_smul g D (closedDisc_smul · D)

@[simp] theorem boundaryCircle_pgl_smul :
    (g • D).boundaryCircle = g • D.boundaryCircle := pgl_set_smul g D (boundaryCircle_smul · D)

@[simp] theorem compl_psl_smul :
    h • D.compl = (h • D).compl := by rw [← toPGL_smul, ← toPGL_smul, compl_pgl_smul]

@[simp] theorem openDisc_psl_smul :
    (h • D).openDisc = h • D.openDisc := psl_set_smul h D (openDisc_smul · D)

@[simp] theorem closedDisc_psl_smul :
    (h • D).closedDisc = h • D.closedDisc := psl_set_smul h D (closedDisc_smul · D)

@[simp] theorem boundaryCircle_psl_smul :
    (h • D).boundaryCircle = h • D.boundaryCircle := psl_set_smul h D (boundaryCircle_smul · D)
end ProjectiveSetEquiv

/-! ### 4. Euclidean Realizations, `PSL(2, ℂ)` Transitivity, and Faithfulness -/

section OfBall
variable (c : ℂ) (r : ℝ) (hr : 0 < r)

/-- Generalized disc realizing the bounded Euclidean disc `Metric.ball c r` (`r > 0`). -/
def ofBall : GeneralizedDisc where
  alpha := 1 / r; beta := -c / r; gamma := (Complex.normSq c - r ^ 2) / r
  det_eq := by
    have hns : Complex.normSq (-c / (r : ℂ)) = Complex.normSq c / r ^ 2 := by
      rw [map_div₀, Complex.normSq_neg, Complex.normSq_ofReal]; ring
    rw [hns]; field_simp [hr.ne']; ring

variable (z : ℂ)
@[simp, grind =] theorem alpha_ofBall : (ofBall c r hr).alpha = 1 / r := by rfl

@[simp, grind =] theorem beta_ofBall : (ofBall c r hr).beta = -c / r := by rfl

@[simp, grind =] theorem gamma_ofBall :
    (ofBall c r hr).gamma = (Complex.normSq c - r ^ 2) / r := by rfl

@[simp, grind =] theorem affineForm_ofBall :
    (ofBall c r hr).affineForm z = (Complex.normSq (z - c) - r ^ 2) / r := by
  have hsub : Complex.normSq (z - c) =
      Complex.normSq z - 2 * (star c * z).re + Complex.normSq c := by
    simp only [Complex.normSq_apply, RCLike.star_def, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hstar : (star (-c / (r : ℂ)) * z).re = -(star c * z).re / r := by
    rw [show star (-c / (r : ℂ)) * z = (-(1 / r) : ℝ) • (star c * z) by
      simp [Complex.real_smul, RCLike.star_def, div_eq_mul_inv]; ring, Complex.smul_re]; ring
  rw [affineForm_def, alpha_ofBall, beta_ofBall, gamma_ofBall, hsub, hstar]
  field_simp [hr.ne']; ring

theorem coe_mem_openDisc_ofBall :
    (z : OnePoint ℂ) ∈ (ofBall c r hr).openDisc ↔ z ∈ Metric.ball c r := by
  rw [coe_mem_openDisc, affineForm_ofBall, div_lt_iff₀ hr, zero_mul, sub_neg,
    Complex.normSq_eq_norm_sq, ← dist_eq_norm, Metric.mem_ball]; exact sq_lt_sq₀ dist_nonneg hr.le

theorem coe_mem_closedDisc_ofBall :
    (z : OnePoint ℂ) ∈ (ofBall c r hr).closedDisc ↔ z ∈ Metric.closedBall c r := by
  rw [coe_mem_closedDisc, affineForm_ofBall, div_le_iff₀ hr, zero_mul, sub_nonpos,
    Complex.normSq_eq_norm_sq, ← dist_eq_norm, Metric.mem_closedBall]
  exact sq_le_sq₀ dist_nonneg hr.le

theorem coe_mem_boundaryCircle_ofBall :
    (z : OnePoint ℂ) ∈ (ofBall c r hr).boundaryCircle ↔ z ∈ Metric.sphere c r := by
  rw [coe_mem_boundaryCircle, affineForm_ofBall, div_eq_zero_iff]
  simp only [hr.ne', or_false, sub_eq_zero, Complex.normSq_eq_norm_sq, ← dist_eq_norm,
    Metric.mem_sphere]; exact sq_eq_sq₀ dist_nonneg hr.le

theorem infty_notMem_openDisc_ofBall : (∞ : OnePoint ℂ) ∉ (ofBall c r hr).openDisc := by
  rw [infty_mem_openDisc, alpha_ofBall, not_lt]; positivity

theorem infty_notMem_closedDisc_ofBall : (∞ : OnePoint ℂ) ∉ (ofBall c r hr).closedDisc := by
  rw [infty_mem_closedDisc, alpha_ofBall, not_le]; positivity

theorem infty_notMem_boundaryCircle_ofBall :
    (∞ : OnePoint ℂ) ∉ (ofBall c r hr).boundaryCircle := by
  rw [infty_mem_boundaryCircle, alpha_ofBall]; positivity

private lemma set_ofBall_eq {S : Set (OnePoint ℂ)} {T : Set ℂ} (hinf : ∞ ∉ S)
    (hcoe : ∀ w : ℂ, (w : OnePoint ℂ) ∈ S ↔ w ∈ T) : S = ((↑) : ℂ → OnePoint ℂ) '' T := by
  ext p; cases p with | infty => simp [hinf] | coe w => simp [hcoe w]

theorem openDisc_ofBall :
    (ofBall c r hr).openDisc = ((↑) : ℂ → OnePoint ℂ) '' Metric.ball c r :=
  set_ofBall_eq (infty_notMem_openDisc_ofBall c r hr) (coe_mem_openDisc_ofBall c r hr)

theorem closedDisc_ofBall :
    (ofBall c r hr).closedDisc = ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall c r :=
  set_ofBall_eq (infty_notMem_closedDisc_ofBall c r hr) (coe_mem_closedDisc_ofBall c r hr)

theorem boundaryCircle_ofBall :
    (ofBall c r hr).boundaryCircle = ((↑) : ℂ → OnePoint ℂ) '' Metric.sphere c r :=
  set_ofBall_eq (infty_notMem_boundaryCircle_ofBall c r hr) (coe_mem_boundaryCircle_ofBall c r hr)
end OfBall

/-- Generalized disc `(0, -I, 2 * d)` realizing `{z : ℂ | d < z.im}`. -/
def upperHalfPlaneAt (d : ℝ) : GeneralizedDisc := ⟨0, -Complex.I, 2 * d, by simp⟩

/-- Standard upper half-plane `(0, -I, 0)` with open interior `{z : ℂ | 0 < z.im}`. -/
def upperHalfPlane : GeneralizedDisc := upperHalfPlaneAt 0

/-- Generalized disc `(0, I, -2 * d)` realizing `{z : ℂ | z.im < d}`. -/
def lowerHalfPlaneAt (d : ℝ) : GeneralizedDisc := ⟨0, Complex.I, -2 * d, by simp⟩

/-- Standard lower half-plane `(0, I, 0)` with open interior `{z : ℂ | z.im < 0}`. -/
def lowerHalfPlane : GeneralizedDisc := lowerHalfPlaneAt 0

section HalfPlanes
variable (d : ℝ) (z : ℂ)
theorem upperHalfPlaneAt_def : upperHalfPlaneAt d = ⟨0, -Complex.I, 2 * d, by simp⟩ := by rfl

@[simp, grind =] theorem alpha_upperHalfPlaneAt : (upperHalfPlaneAt d).alpha = 0 := by rfl

@[simp, grind =] theorem beta_upperHalfPlaneAt :
    (upperHalfPlaneAt d).beta = -Complex.I := by rfl

@[simp, grind =] theorem gamma_upperHalfPlaneAt : (upperHalfPlaneAt d).gamma = 2 * d := by rfl

@[simp, grind =] theorem affineForm_upperHalfPlaneAt :
    (upperHalfPlaneAt d).affineForm z = 2 * (d - z.im) := by
  simp only [affineForm_def, alpha_upperHalfPlaneAt, beta_upperHalfPlaneAt,
    gamma_upperHalfPlaneAt, zero_mul, zero_add, star_neg, RCLike.star_def, Complex.conj_I,
    neg_neg, Complex.mul_re, Complex.I_re, Complex.I_im]; ring

theorem coe_mem_openDisc_upperHalfPlaneAt :
    (z : OnePoint ℂ) ∈ (upperHalfPlaneAt d).openDisc ↔ d < z.im := by
  rw [coe_mem_openDisc, affineForm_upperHalfPlaneAt]; constructor <;> intro h <;> linarith

theorem coe_mem_closedDisc_upperHalfPlaneAt :
    (z : OnePoint ℂ) ∈ (upperHalfPlaneAt d).closedDisc ↔ d ≤ z.im := by
  rw [coe_mem_closedDisc, affineForm_upperHalfPlaneAt]; constructor <;> intro h <;> linarith

theorem coe_mem_boundaryCircle_upperHalfPlaneAt :
    (z : OnePoint ℂ) ∈ (upperHalfPlaneAt d).boundaryCircle ↔ z.im = d := by
  rw [coe_mem_boundaryCircle, affineForm_upperHalfPlaneAt]; constructor <;> intro h <;> linarith

theorem upperHalfPlane_def : upperHalfPlane = upperHalfPlaneAt 0 := by rfl

@[simp, grind =] theorem alpha_upperHalfPlane : upperHalfPlane.alpha = 0 := by rfl

@[simp, grind =] theorem beta_upperHalfPlane : upperHalfPlane.beta = -Complex.I := by rfl

@[simp, grind =] theorem gamma_upperHalfPlane :
    upperHalfPlane.gamma = 0 := by simp [upperHalfPlane_def]

@[simp, grind =] theorem affineForm_upperHalfPlane : upperHalfPlane.affineForm z = -2 * z.im := by
  rw [upperHalfPlane_def, affineForm_upperHalfPlaneAt]; ring

theorem coe_mem_openDisc_upperHalfPlane :
    (z : OnePoint ℂ) ∈ upperHalfPlane.openDisc ↔ 0 < z.im := coe_mem_openDisc_upperHalfPlaneAt 0 z

theorem coe_mem_closedDisc_upperHalfPlane :
    (z : OnePoint ℂ) ∈ upperHalfPlane.closedDisc ↔ 0 ≤ z.im :=
  coe_mem_closedDisc_upperHalfPlaneAt 0 z

theorem coe_mem_boundaryCircle_upperHalfPlane :
    (z : OnePoint ℂ) ∈ upperHalfPlane.boundaryCircle ↔ z.im = 0 :=
  coe_mem_boundaryCircle_upperHalfPlaneAt 0 z

theorem lowerHalfPlaneAt_def : lowerHalfPlaneAt d = ⟨0, Complex.I, -2 * d, by simp⟩ := by rfl

@[simp, grind =] theorem alpha_lowerHalfPlaneAt : (lowerHalfPlaneAt d).alpha = 0 := by rfl

@[simp, grind =] theorem beta_lowerHalfPlaneAt : (lowerHalfPlaneAt d).beta = Complex.I := by rfl

@[simp, grind =] theorem gamma_lowerHalfPlaneAt : (lowerHalfPlaneAt d).gamma = -2 * d := by rfl

theorem compl_upperHalfPlaneAt :
    (upperHalfPlaneAt d).compl = lowerHalfPlaneAt d := by ext <;> simp

theorem compl_lowerHalfPlaneAt : (lowerHalfPlaneAt d).compl = upperHalfPlaneAt d := by
  rw [← compl_upperHalfPlaneAt, compl_compl]

@[simp, grind =] theorem affineForm_lowerHalfPlaneAt :
    (lowerHalfPlaneAt d).affineForm z = 2 * (z.im - d) := by
  rw [← compl_upperHalfPlaneAt, affineForm_compl, affineForm_upperHalfPlaneAt]; ring

theorem coe_mem_openDisc_lowerHalfPlaneAt :
    (z : OnePoint ℂ) ∈ (lowerHalfPlaneAt d).openDisc ↔ z.im < d := by
  rw [coe_mem_openDisc, affineForm_lowerHalfPlaneAt]; constructor <;> intro h <;> linarith

theorem coe_mem_closedDisc_lowerHalfPlaneAt :
    (z : OnePoint ℂ) ∈ (lowerHalfPlaneAt d).closedDisc ↔ z.im ≤ d := by
  rw [coe_mem_closedDisc, affineForm_lowerHalfPlaneAt]; constructor <;> intro h <;> linarith

theorem coe_mem_boundaryCircle_lowerHalfPlaneAt :
    (z : OnePoint ℂ) ∈ (lowerHalfPlaneAt d).boundaryCircle ↔ z.im = d := by
  rw [coe_mem_boundaryCircle, affineForm_lowerHalfPlaneAt]; constructor <;> intro h <;> linarith

theorem lowerHalfPlane_def : lowerHalfPlane = lowerHalfPlaneAt 0 := by rfl

@[simp, grind =] theorem alpha_lowerHalfPlane : lowerHalfPlane.alpha = 0 := by rfl

@[simp, grind =] theorem beta_lowerHalfPlane : lowerHalfPlane.beta = Complex.I := by rfl

@[simp, grind =] theorem gamma_lowerHalfPlane :
    lowerHalfPlane.gamma = 0 := by simp [lowerHalfPlane_def]

@[simp, grind =] theorem affineForm_lowerHalfPlane : lowerHalfPlane.affineForm z = 2 * z.im := by
  rw [lowerHalfPlane_def, affineForm_lowerHalfPlaneAt]; ring

theorem compl_upperHalfPlane : upperHalfPlane.compl = lowerHalfPlane := compl_upperHalfPlaneAt 0

theorem compl_lowerHalfPlane : lowerHalfPlane.compl = upperHalfPlane := compl_lowerHalfPlaneAt 0

theorem coe_mem_openDisc_lowerHalfPlane :
    (z : OnePoint ℂ) ∈ lowerHalfPlane.openDisc ↔ z.im < 0 := coe_mem_openDisc_lowerHalfPlaneAt 0 z

theorem coe_mem_closedDisc_lowerHalfPlane :
    (z : OnePoint ℂ) ∈ lowerHalfPlane.closedDisc ↔ z.im ≤ 0 :=
  coe_mem_closedDisc_lowerHalfPlaneAt 0 z

theorem coe_mem_boundaryCircle_lowerHalfPlane :
    (z : OnePoint ℂ) ∈ lowerHalfPlane.boundaryCircle ↔ z.im = 0 :=
  coe_mem_boundaryCircle_lowerHalfPlaneAt 0 z
end HalfPlanes

/-- Every generalized disc with `0 < alpha` is a bounded Euclidean disc `ofBall`. -/
theorem eq_ofBall_of_alpha_pos {D : GeneralizedDisc} (hα : 0 < D.alpha) :
    D = ofBall (-D.beta / D.alpha) (1 / D.alpha) (one_div_pos.mpr hα) := by
  have hcne : (D.alpha : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  ext
  · simp
  · simp only [beta_ofBall, Complex.ofReal_one, Complex.ofReal_div]; field_simp [hcne]
  · simp only [gamma_ofBall, map_div₀, Complex.normSq_neg, Complex.normSq_ofReal]
    have hdet := D.normSq_beta_eq; field_simp [hα.ne']; nlinarith

theorem normSq_beta_eq_one_of_alpha_eq_zero {D : GeneralizedDisc} (hα : D.alpha = 0) :
    Complex.normSq D.beta = 1 := by simpa [hα] using D.normSq_beta_eq

theorem norm_beta_eq_one_of_alpha_eq_zero {D : GeneralizedDisc} (hα : D.alpha = 0) :
    ‖D.beta‖ = 1 := by
  have hsq : ‖D.beta‖ ^ 2 = 1 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, normSq_beta_eq_one_of_alpha_eq_zero hα, one_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

theorem coe_mem_openDisc_of_alpha_eq_zero {D : GeneralizedDisc} (hα : D.alpha = 0) (z : ℂ) :
    (z : OnePoint ℂ) ∈ D.openDisc ↔ (star D.beta * z).re < -D.gamma / 2 := by
  rw [coe_mem_openDisc, affineForm_def, hα, zero_mul, zero_add]
  constructor <;> intro h <;> linarith

theorem coe_mem_boundaryCircle_of_alpha_eq_zero {D : GeneralizedDisc} (hα : D.alpha = 0)
    (z : ℂ) : (z : OnePoint ℂ) ∈ D.boundaryCircle ↔ (star D.beta * z).re = -D.gamma / 2 := by
  rw [coe_mem_boundaryCircle, affineForm_def, hα, zero_mul, zero_add]
  constructor <;> intro h <;> linarith

/-- Every generalized disc with `alpha < 0` is the exterior complement of a bounded `ofBall`. -/
theorem eq_compl_ofBall_of_alpha_neg {D : GeneralizedDisc} (hα : D.alpha < 0) :
    D = (ofBall (-D.beta / D.alpha) (-1 / D.alpha)
      (div_pos_of_neg_of_neg neg_one_lt_zero hα)).compl := by
  have h := congr_arg compl (eq_ofBall_of_alpha_pos (D := D.compl) (by simp [hα]))
  rw [compl_compl] at h; exact h.trans (congr_arg compl (by ext <;> simp [div_neg, neg_div]))

private lemma glMk_smul_eq {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsUnit M.det) (s : ℝ)
    (hs : ‖M.det‖ = s) {D E : GeneralizedDisc}
    (h : s⁻¹ • (M.adjugate.conjTranspose * D.hermMatrix * M.adjugate) = E.hermMatrix) :
    Matrix.GeneralLinearGroup.mk'' M hM • D = E := by
  apply hermMatrix_injective; rw [hermMatrix_smul]
  change (‖M.det‖⁻¹ : ℝ) • (M.adjugate.conjTranspose * D.hermMatrix * M.adjugate) = E.hermMatrix
  rwa [hs]

private lemma exists_gl_smul_ofBall_eq_upperHalfPlane (c : ℂ) (r : ℝ) (hr : 0 < r) :
    ∃ g : GL (Fin 2) ℂ, g • ofBall c r hr = upperHalfPlane := by
  have hcne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let M₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, -c], ![0, (r : ℂ)]]
  have hdet₁ : M₁.det = (r : ℂ) := by simp [M₁, Matrix.det_fin_two]
  have hM₁ : IsUnit M₁.det := by rw [hdet₁]; exact isUnit_iff_ne_zero.mpr hcne
  have hg₁ : Matrix.GeneralLinearGroup.mk'' M₁ hM₁ • ofBall c r hr = ofBall 0 1 zero_lt_one := by
    refine glMk_smul_eq hM₁ r (by rw [hdet₁, Complex.norm_real, Real.norm_of_nonneg hr.le]) ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M₁, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hermMatrix_def,
        Complex.real_smul, RCLike.star_def, hr.ne']
    · field_simp [hcne]; ring
    · ring
    · field_simp [hcne]; linear_combination -(Complex.mul_conj c)
  let M₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![-Complex.I, Complex.I], ![1, 1]]
  have hdet₂ : M₂.det = -2 * Complex.I := by simp [M₂, Matrix.det_fin_two]; ring
  have hM₂ : IsUnit M₂.det := by
    rw [hdet₂]; exact isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  have hg₂ : Matrix.GeneralLinearGroup.mk'' M₂ hM₂ • ofBall 0 1 zero_lt_one = upperHalfPlane := by
    refine glMk_smul_eq hM₂ 2 (by rw [hdet₂, norm_mul, Complex.norm_I]; norm_num) ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M₂, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hermMatrix_def,
        Complex.real_smul, RCLike.star_def] <;> ring
  exact ⟨Matrix.GeneralLinearGroup.mk'' M₂ hM₂ * Matrix.GeneralLinearGroup.mk'' M₁ hM₁,
    by rw [mul_smul, hg₁, hg₂]⟩

private lemma exists_gl_smul_eq_upperHalfPlane (D : GeneralizedDisc) :
    ∃ g : GL (Fin 2) ℂ, g • D = upperHalfPlane := by
  rcases lt_trichotomy D.alpha 0 with hα | hα | hα
  · obtain ⟨g, hg⟩ := exists_gl_smul_ofBall_eq_upperHalfPlane (-D.beta / D.alpha) (-1 / D.alpha)
      (div_pos_of_neg_of_neg neg_one_lt_zero hα)
    let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![-1, 0], ![0, 1]]
    have hdet : M.det = -1 := by simp [M, Matrix.det_fin_two]
    have hM : IsUnit M.det := by rw [hdet]; norm_num
    have hswap : Matrix.GeneralLinearGroup.mk'' M hM • lowerHalfPlane = upperHalfPlane := by
      refine glMk_smul_eq hM 1 (by rw [hdet]; norm_num) ?_
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hermMatrix_def]
    exact ⟨Matrix.GeneralLinearGroup.mk'' M hM * g, by
      rw [eq_compl_ofBall_of_alpha_neg hα, mul_smul, compl_smul, hg, compl_upperHalfPlane, hswap]⟩
  · have hnb : ‖D.beta‖ = 1 := norm_beta_eq_one_of_alpha_eq_zero hα
    have hsq : D.beta.re ^ 2 + D.beta.im ^ 2 = 1 := by
      simpa [Complex.normSq_apply, sq] using normSq_beta_eq_one_of_alpha_eq_zero hα
    set halfGamma : ℝ := D.gamma / 2
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![-Complex.I * star D.beta, -Complex.I * (halfGamma : ℂ)], ![0, 1]]
    have hnorm : ‖M.det‖ = 1 := by simp [M, Matrix.det_fin_two, norm_neg, Complex.norm_I, hnb]
    have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr (norm_ne_zero_iff.mp (by linarith))
    refine ⟨Matrix.GeneralLinearGroup.mk'' M hM, glMk_smul_eq hM 1 hnorm ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [M, hα, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hermMatrix_def,
        RCLike.star_def] <;> nlinarith [hsq, show halfGamma = D.gamma / 2 from rfl]
  · rw [eq_ofBall_of_alpha_pos hα]; exact exists_gl_smul_ofBall_eq_upperHalfPlane _ _ _

/-- Every generalized disc can be mapped to `upperHalfPlane` by an element of `SL(2, ℂ)`. -/
theorem exists_sl_smul_eq_upperHalfPlane (D : GeneralizedDisc) :
    ∃ g : SL(2, ℂ), (g : PSL(2, ℂ)) • D = upperHalfPlane := by
  obtain ⟨g, hg⟩ := exists_gl_smul_eq_upperHalfPlane D
  obtain ⟨s, u, hsu⟩ := Matrix.GeneralLinearGroup.exists_toGL_mul_scalar_eq g
  exact ⟨s, by rw [pslMk_smul, ← hg, ← hsu, mul_smul, scalar_smul]⟩

/-- `PSL(2, ℂ)` acts transitively on `GeneralizedDisc`. -/
instance instIsPretransitivePSL : MulAction.IsPretransitive PSL(2, ℂ) GeneralizedDisc where
  exists_smul_eq D₁ D₂ := by
    obtain ⟨g₁, hg₁⟩ := exists_sl_smul_eq_upperHalfPlane D₁
    obtain ⟨g₂, hg₂⟩ := exists_sl_smul_eq_upperHalfPlane D₂
    exact ⟨(g₂ : PSL(2, ℂ))⁻¹ * (g₁ : PSL(2, ℂ)), by rw [mul_smul, hg₁, ← hg₂, inv_smul_smul]⟩

/-- `PGL(2, ℂ)` acts transitively on `GeneralizedDisc`. -/
instance instIsPretransitivePGL : MulAction.IsPretransitive PGL(2, ℂ) GeneralizedDisc where
  exists_smul_eq D₁ D₂ := by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (PSL(2, ℂ)) D₁ D₂
    exact ⟨Matrix.ProjectiveSpecialLinearGroup.toPGL g, by rwa [toPGL_smul]⟩

/-- `GL (Fin 2) ℂ` acts transitively on `GeneralizedDisc`. -/
instance instIsPretransitiveGL : MulAction.IsPretransitive (GL (Fin 2) ℂ) GeneralizedDisc where
  exists_smul_eq D₁ D₂ := by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq PGL(2, ℂ) D₁ D₂
    induction g using Matrix.ProjGenLinGroup.induction_on with | mk g => exact ⟨g, hg⟩

/-- The open interior of every generalized disc is nonempty. -/
theorem openDisc_nonempty (D : GeneralizedDisc) : D.openDisc.Nonempty := by
  obtain ⟨g, hg⟩ := exists_gl_smul_eq_upperHalfPlane D
  have hI : (Complex.I : OnePoint ℂ) ∈ (g • D).openDisc := by
    rw [hg, coe_mem_openDisc_upperHalfPlane]; simp
  rw [openDisc_smul_eq_image] at hI; rcases hI with ⟨p, hp, -⟩; exact ⟨p, hp⟩

/-- The boundary circle of every generalized disc is nonempty. -/
theorem boundaryCircle_nonempty (D : GeneralizedDisc) : D.boundaryCircle.Nonempty := by
  obtain ⟨g, hg⟩ := exists_gl_smul_eq_upperHalfPlane D
  have h0 : ((0 : ℂ) : OnePoint ℂ) ∈ (g • D).boundaryCircle := by
    rw [hg, coe_mem_boundaryCircle_upperHalfPlane]; simp
  rw [boundaryCircle_smul_eq_image] at h0; rcases h0 with ⟨p, hp, -⟩; exact ⟨p, hp⟩

private lemma eq_upperHalfPlane_of_openDisc_eq {E : GeneralizedDisc}
    (h : E.openDisc = upperHalfPlane.openDisc) : E = upperHalfPlane := by
  have hα_nn : 0 ≤ E.alpha := not_lt.mp ((infty_mem_openDisc E).not.mp
    (by rw [h, infty_mem_openDisc, alpha_upperHalfPlane]; exact lt_irrefl 0))
  have hα : E.alpha = 0 := by
    by_contra hne; have hpos : 0 < E.alpha := lt_of_le_of_ne hα_nn (Ne.symm hne)
    set c : ℂ := -E.beta / E.alpha; set z : ℂ := ((‖c‖ + 1 / E.alpha + 1 : ℝ) : ℂ) + Complex.I
    have hz : (z : OnePoint ℂ) ∈ E.openDisc := by
      rw [h, coe_mem_openDisc_upperHalfPlane]; simp [z]
    rw [eq_ofBall_of_alpha_pos hpos, coe_mem_openDisc_ofBall, Metric.mem_ball, dist_eq_norm] at hz
    linarith [Complex.re_le_norm c, show ‖c‖ + 1 / E.alpha + 1 - c.re ≤ ‖z - c‖ by
      simpa [z] using Complex.re_le_norm (z - c)]
  have hmem : ∀ x y : ℝ, 2 * (E.beta.re * x + E.beta.im * y) + E.gamma < 0 ↔ 0 < y := fun x y ↦ by
    have hz := congr_arg ((((x : ℂ) + (y : ℂ) * Complex.I : ℂ) : OnePoint ℂ) ∈ ·) h
    simp only [eq_iff_iff] at hz
    rw [coe_mem_openDisc_upperHalfPlane, coe_mem_openDisc, affineForm_def, hα] at hz
    convert hz using 2
    · simp only [zero_mul, zero_add, RCLike.star_def, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.mul_im]; ring
    · simp
  have hbre : E.beta.re = 0 := by
    by_contra hne
    have h1 := (hmem (-(2 * E.beta.im + E.gamma) / (2 * E.beta.re)) 1).mpr zero_lt_one
    have h2 : E.beta.re * (-(2 * E.beta.im + E.gamma) / (2 * E.beta.re)) =
        -(2 * E.beta.im + E.gamma) / 2 := by field_simp [hne]
    linarith
  have hbim_sq : E.beta.im ^ 2 = 1 := by
    have hns := normSq_beta_eq_one_of_alpha_eq_zero hα; rw [Complex.normSq_apply, hbre] at hns
    nlinarith
  have hI := (hmem 0 1).mpr zero_lt_one; have h0 := (hmem 0 0).not.mpr (lt_irrefl 0)
  have hbim : E.beta.im = -1 := (sq_eq_one_iff.mp hbim_sq).resolve_left (by linarith)
  have hgamma : E.gamma = 0 := by
    by_contra hgne; have hgpos : 0 < E.gamma := lt_of_le_of_ne (by linarith) (Ne.symm hgne)
    have hhalf := (hmem 0 (E.gamma / 4)).mpr (by linarith); rw [hbim] at hhalf; linarith
  ext <;> [exact hα; exact Complex.ext (by simp [hbre]) (by simp [hbim]); simp [hgamma]]

/-- A generalized disc is uniquely determined by its open interior on `OnePoint ℂ`. -/
theorem openDisc_injective : Function.Injective openDisc := fun D₁ D₂ h ↦ by
  obtain ⟨g, hg⟩ := exists_gl_smul_eq_upperHalfPlane D₂
  have hg₁ : (g • D₁).openDisc = upperHalfPlane.openDisc := by
    rw [openDisc_smul, h, ← openDisc_smul, hg]
  exact MulAction.injective g ((eq_upperHalfPlane_of_openDisc_eq hg₁).trans hg.symm)

@[simp] theorem openDisc_eq_iff {D₁ D₂ : GeneralizedDisc} :
    D₁.openDisc = D₂.openDisc ↔ D₁ = D₂ := openDisc_injective.eq_iff

/-- A generalized disc is uniquely determined by its closed disc on `OnePoint ℂ`. -/
theorem closedDisc_injective : Function.Injective closedDisc := fun D₁ D₂ h ↦ by
  have hc : D₁.compl.openDisc = D₂.compl.openDisc := by rw [openDisc_compl, openDisc_compl, h]
  rw [← compl_compl D₁, ← compl_compl D₂, openDisc_injective hc]

@[simp] theorem closedDisc_eq_iff {D₁ D₂ : GeneralizedDisc} :
    D₁.closedDisc = D₂.closedDisc ↔ D₁ = D₂ := closedDisc_injective.eq_iff

private lemma eq_or_compl_upperHalfPlane_of_boundaryCircle_eq {E : GeneralizedDisc}
    (h : E.boundaryCircle = upperHalfPlane.boundaryCircle) :
    E = upperHalfPlane ∨ E = upperHalfPlane.compl := by
  have hα : E.alpha = 0 := (infty_mem_boundaryCircle E).mp
    (by rw [h, infty_mem_boundaryCircle, alpha_upperHalfPlane])
  have hgamma : E.gamma = 0 := by
    have h0 : ((0 : ℂ) : OnePoint ℂ) ∈ E.boundaryCircle := by
      rw [h, coe_mem_boundaryCircle_upperHalfPlane]; simp
    rw [coe_mem_boundaryCircle, affineForm_def, hα] at h0; simpa using h0
  have hbre : E.beta.re = 0 := by
    have h1 : ((1 : ℂ) : OnePoint ℂ) ∈ E.boundaryCircle := by
      rw [h, coe_mem_boundaryCircle_upperHalfPlane]; simp
    rw [coe_mem_boundaryCircle, affineForm_def, hα, hgamma] at h1
    simp only [zero_mul, zero_add, add_zero, mul_one, RCLike.star_def, Complex.conj_re] at h1
    linarith
  have hbim_sq : E.beta.im ^ 2 = 1 := by
    have hns := normSq_beta_eq_one_of_alpha_eq_zero hα; rw [Complex.normSq_apply, hbre] at hns
    nlinarith
  rcases sq_eq_one_iff.mp hbim_sq with h1 | hm1
  · right; ext <;> [simp [hα]; exact Complex.ext (by simp [hbre]) (by simp [h1]); simp [hgamma]]
  · left; ext <;> [exact hα; exact Complex.ext (by simp [hbre]) (by simp [hm1]); simp [hgamma]]

/-- Two generalized discs share the same boundary circle iff they are equal or complementary. -/
theorem boundaryCircle_eq_iff {D₁ D₂ : GeneralizedDisc} :
    D₁.boundaryCircle = D₂.boundaryCircle ↔ D₁ = D₂ ∨ D₁ = D₂.compl := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  obtain ⟨g, hg⟩ := exists_gl_smul_eq_upperHalfPlane D₂
  have hg₁ : (g • D₁).boundaryCircle = upperHalfPlane.boundaryCircle := by
    rw [boundaryCircle_smul, h, ← boundaryCircle_smul, hg]
  rcases eq_or_compl_upperHalfPlane_of_boundaryCircle_eq hg₁ with heq | heq
  · exact Or.inl (MulAction.injective g (heq.trans hg.symm))
  · have h2 : g • D₁ = g • D₂.compl := by rw [compl_smul, hg, heq]
    exact Or.inr (MulAction.injective g h2)

end GeneralizedDisc
end SphericalPacking
end
