module

public import PaperLib.Geometry.PseudoRiemannian.ParametricHypersurface

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Third Fundamental Form and Coordinate Beltrami--Laplace Operators

Coordinate-level third fundamental form
$III_{ij}(x) = \langle \partial_i N(x), \partial_j N(x) \rangle_\varepsilon$ and general coordinate
Beltrami--Laplace operator
$\Delta^g p(x) = -|\det g(x)|^{-1/2} \sum_{k,j}
\partial_j \bigl(|\det g|^{1/2} g^{kj} \partial_k p\bigr)(x)$
for $n$-parameter maps $\Psi \colon \mathbb{R}^n \to \mathbb{R}^m$ in a pseudo-Euclidean space
$E_\varepsilon^m = (\mathbb{R}^m, \langle \cdot, \cdot \rangle_\varepsilon)$, built on
`PseudoEuclidean.firstFundForm`, `secondFundForm`, and `shapeOp` from
`PaperLib.Geometry.PseudoRiemannian.ParametricHypersurface`.

## Main declarations

- `PseudoEuclidean.thirdFundForm`, `PseudoEuclidean.isSymm_thirdFundForm`,
  `PseudoEuclidean.thirdFundForm_neg`, `PseudoEuclidean.thirdFundForm_comp_isometry`,
  `PseudoEuclidean.thirdFundForm_eq_mul_inv_mul_transpose`,
  `PseudoEuclidean.thirdFundForm_eq_secondFundForm_mul_shapeOp`,
  `PseudoEuclidean.thirdFundForm_fin2_entries`, `PseudoEuclidean.thirdFundForm_det_eq`
- `PseudoEuclidean.coordBeltramiLaplacian`, `PseudoEuclidean.coordBeltramiLaplacianVec`,
  `PseudoEuclidean.coordBeltramiLaplacian_const`,
  `PseudoEuclidean.coordBeltramiLaplacian_neg_metric`,
  `PseudoEuclidean.coordBeltramiLaplacianVec_comp_linearMap`,
  `PseudoEuclidean.coordBeltramiLaplacian_diag2`,
  `PseudoEuclidean.coordBeltramiLaplacian_diag2_reparam`
- `PseudoEuclidean.thirdFundLaplacian`, `PseudoEuclidean.thirdFundLaplacianVec`,
  `PseudoEuclidean.thirdFundLaplacian_neg`,
  `PseudoEuclidean.thirdFundLaplacianVec_comp_isometry`
- Concrete Euclidean and Lorentzian witnesses (`exists_sphere_thirdFundLaplacian`,
  `exists_hyperbolicPlane_thirdFundLaplacian`, `exists_flatPlane_thirdFundForm_zero`).

## References

* Hassan Al-Zoubi, Alev Kelleci, Tareq Hamadneh, *Surfaces of coordinate finite type in the
  Lorentz-Minkowski 3-space*, arXiv:2208.12578 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Matrix

namespace PseudoEuclidean

/-! ### 1. Third Fundamental Form of a Parametric Hypersurface -/

section ThirdFundForm
variable {n m : ℕ}

section ExplicitThirdForm
variable (ε : Fin m → ℝ) (N : (Fin n → ℝ) → Fin m → ℝ) (x : Fin n → ℝ)

/-- Third fundamental form matrix `III_{ij}(x) = ⟨∂_i N(x), ∂_j N(x)⟩_ε` associated to a normal
field `N : (Fin n → ℝ) → Fin m → ℝ` in `(ℝ^m, ⟨·, ·⟩_ε)`. -/
noncomputable def thirdFundForm : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ signedInner ε (coordPartial i N x) (coordPartial j N x)

theorem thirdFundForm_def :
    thirdFundForm ε N x =
      Matrix.of fun i j ↦ signedInner ε (coordPartial i N x) (coordPartial j N x) := by rfl

@[simp, grind =] theorem thirdFundForm_apply (i j : Fin n) :
    thirdFundForm ε N x i j = signedInner ε (coordPartial i N x) (coordPartial j N x) := by rfl

/-- Entrywise symmetry `III_{ij}(x) = III_{ji}(x)` of `thirdFundForm`. -/
theorem thirdFundForm_comm (i j : Fin n) :
    thirdFundForm ε N x i j = thirdFundForm ε N x j i :=
  signedInner_comm ε (coordPartial i N x) (coordPartial j N x)

/-- Matrix symmetry `(thirdFundForm ε N x).IsSymm`. -/
theorem isSymm_thirdFundForm : (thirdFundForm ε N x).IsSymm := by
  ext i j; exact thirdFundForm_comm ε N x j i

/-- Negating the normal field leaves `thirdFundForm` unchanged. -/
@[simp, grind =] theorem thirdFundForm_neg :
    thirdFundForm ε (-N) x = thirdFundForm ε N x := by
  ext i j
  have hneg : ∀ k : Fin n, coordPartial k (-N) x = -coordPartial k N x :=
    fun k ↦ coordPartial_neg k N x
  simp only [thirdFundForm_apply, hneg, signedInner_neg_left, signedInner_neg_right, neg_neg]

/-- Scaling the normal field by a constant `s : ℝ` scales `thirdFundForm` by `s ^ 2`. -/
theorem thirdFundForm_smul (s : ℝ) :
    thirdFundForm ε (s • N) x = (s ^ 2) • thirdFundForm ε N x := by
  ext i j
  have hsmul : ∀ k : Fin n, coordPartial k (s • N) x = s • coordPartial k N x :=
    fun k ↦ coordPartial_smul k s N x
  simp only [thirdFundForm_apply, Matrix.smul_apply, smul_eq_mul, hsmul,
    signedInner_smul_left, signedInner_smul_right]
  ring

end ExplicitThirdForm

private lemma coordPartial_comp_linearMap {k : ℕ} (L : (Fin m → ℝ) →ₗ[ℝ] (Fin k → ℝ))
    {N : (Fin n → ℝ) → Fin m → ℝ} {x : Fin n → ℝ} (i : Fin n)
    (hN : DifferentiableAt ℝ (fun t ↦ N (Function.update x i t)) (x i)) :
    coordPartial i (fun y ↦ L (N y)) x = L (coordPartial i N x) := by
  let M : Matrix (Fin k) (Fin m) ℝ := LinearMap.toMatrix' L
  have hLM : ∀ v : Fin m → ℝ, ∀ b : Fin k, L v b = ∑ a : Fin m, M b a * v a := fun v b ↦ by
    have hv : L v = M.mulVec v := by simp [M]
    rw [hv, Matrix.mulVec, dotProduct]
  have hpi : ∀ a : Fin m,
      HasDerivAt (fun t ↦ N (Function.update x i t) a) (coordPartial i N x a) (x i) := fun a ↦ by
    simpa [coordPartial_def] using (hasDerivAt_pi.mp hN.hasDerivAt) a
  refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun b ↦ ?_)
  have hfun : (fun t ↦ L (N (Function.update x i t)) b) =
      fun t ↦ ∑ a : Fin m, M b a * N (Function.update x i t) a := by
    ext t; exact hLM _ b
  rw [hfun, hLM (coordPartial i N x) b]
  exact HasDerivAt.fun_sum fun a _ ↦ (hpi a).const_mul (M b a)

/-- Congruence of `thirdFundForm` under agreement on a neighborhood of `x`. -/
theorem thirdFundForm_congr_of_nhds {ε : Fin m → ℝ} {N₁ N₂ : (Fin n → ℝ) → Fin m → ℝ}
    {x : Fin n → ℝ} (hN : N₁ =ᶠ[nhds x] N₂) :
    thirdFundForm ε N₁ x = thirdFundForm ε N₂ x := by
  ext i j
  simp only [thirdFundForm_apply, coordPartial_congr_of_nhds hN]

/-- Linear pseudo-Euclidean isometries preserve `thirdFundForm`. -/
theorem thirdFundForm_comp_isometry {k : ℕ} {ε : Fin m → ℝ} {ε' : Fin k → ℝ}
    (T : (Fin m → ℝ) →ₗ[ℝ] (Fin k → ℝ))
    (hT : ∀ u v : Fin m → ℝ, signedInner ε' (T u) (T v) = signedInner ε u v)
    {N : (Fin n → ℝ) → Fin m → ℝ} {x : Fin n → ℝ}
    (hN : ∀ i : Fin n, DifferentiableAt ℝ (fun t ↦ N (Function.update x i t)) (x i)) :
    thirdFundForm ε' (fun y ↦ T (N y)) x = thirdFundForm ε N x := by
  ext i j
  simp only [thirdFundForm_apply, coordPartial_comp_linearMap T i (hN i),
    coordPartial_comp_linearMap T j (hN j), hT]

/-- Algebraic Weingarten relation `III = II * I⁻¹ * IIᵀ` whenever each normal derivative
`∂_i N(x)` lies in the tangent span of `{∂_k Ψ(x)}`, `I(x)` is non-degenerate, and the Weingarten
identity `h_{ij}(x) = -⟨∂_j Ψ(x), ∂_i N(x)⟩_ε` holds. -/
theorem thirdFundForm_eq_mul_inv_mul_transpose {ε : Fin m → ℝ}
    {Ψ N : (Fin n → ℝ) → Fin m → ℝ} {x : Fin n → ℝ}
    (hdet : (firstFundForm ε Ψ x).det ≠ 0)
    (hspan : ∀ i : Fin n, ∃ c : Fin n → ℝ, coordPartial i N x = ∑ k, c k • coordPartial k Ψ x)
    (hweing : ∀ i j : Fin n,
      secondFundForm ε Ψ N x i j = -signedInner ε (coordPartial j Ψ x) (coordPartial i N x)) :
    thirdFundForm ε N x =
      secondFundForm ε Ψ N x * (firstFundForm ε Ψ x)⁻¹ * (secondFundForm ε Ψ N x)ᵀ := by
  choose c hc using hspan
  let C : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k ↦ c i k
  have hCg : C * firstFundForm ε Ψ x = -secondFundForm ε Ψ N x := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.neg_apply, C, Matrix.of_apply, firstFundForm_apply,
      hweing i j, neg_neg, hc i, signedInner_sum_right, signedInner_smul_right]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [signedInner_comm]
  have hCeq : C = -secondFundForm ε Ψ N x * (firstFundForm ε Ψ x)⁻¹ := by
    calc C = C * (firstFundForm ε Ψ x * (firstFundForm ε Ψ x)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.mul_one]
      _ = (C * firstFundForm ε Ψ x) * (firstFundForm ε Ψ x)⁻¹ := by rw [Matrix.mul_assoc]
      _ = -secondFundForm ε Ψ N x * (firstFundForm ε Ψ x)⁻¹ := by rw [hCg]
  have hIII : thirdFundForm ε N x = C * (-secondFundForm ε Ψ N x)ᵀ := by
    ext i j
    simp only [thirdFundForm_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply,
      C, Matrix.of_apply, hc i, signedInner_sum_left, signedInner_smul_left]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hwk : signedInner ε (coordPartial k Ψ x) (coordPartial j N x) =
        -secondFundForm ε Ψ N x j k := by linarith [hweing j k]
    rw [hwk]
  rw [hIII, hCeq, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg]

/-- When `secondFundForm` is symmetric, the third fundamental form satisfies `III = II * S`. -/
theorem thirdFundForm_eq_secondFundForm_mul_shapeOp {ε : Fin m → ℝ}
    {Ψ N : (Fin n → ℝ) → Fin m → ℝ} {x : Fin n → ℝ}
    (hdet : (firstFundForm ε Ψ x).det ≠ 0)
    (hsymm : (secondFundForm ε Ψ N x).IsSymm)
    (hspan : ∀ i : Fin n, ∃ c : Fin n → ℝ, coordPartial i N x = ∑ k, c k • coordPartial k Ψ x)
    (hweing : ∀ i j : Fin n,
      secondFundForm ε Ψ N x i j = -signedInner ε (coordPartial j Ψ x) (coordPartial i N x)) :
    thirdFundForm ε N x = secondFundForm ε Ψ N x * shapeOp ε Ψ N x := by
  rw [thirdFundForm_eq_mul_inv_mul_transpose hdet hspan hweing, hsymm.eq, shapeOp_def,
    Matrix.mul_assoc]

/-- Explicit `2 × 2` entries of `h * g⁻¹ * h` for symmetric `2 × 2` matrices `g` and `h` with
`det g ≠ 0`, expressing `e_{11}, e_{12}, e_{22}` in terms of `(E, F, G)` and `(L, M, N)`. -/
theorem mul_inv_mul_fin2_entries {g h : Matrix (Fin 2) (Fin 2) ℝ}
    (hg : g.IsSymm) (hh : h.IsSymm) (hdet : g.det ≠ 0) :
    let E := g 0 0; let F := g 0 1; let G := g 1 1
    let L := h 0 0; let M := h 0 1; let N := h 1 1
    (h * g⁻¹ * h) 0 0 = (E * M ^ 2 - 2 * F * L * M + G * L ^ 2) / (E * G - F ^ 2) ∧
    (h * g⁻¹ * h) 0 1 = (E * M * N - F * L * N + G * L * M - F * M ^ 2) / (E * G - F ^ 2) ∧
    (h * g⁻¹ * h) 1 1 = (G * M ^ 2 - 2 * F * N * M + E * N ^ 2) / (E * G - F ^ 2) := by
  have hg10 : g 1 0 = g 0 1 := by simpa using congr_fun (congr_fun hg 0) 1
  have hh10 : h 1 0 = h 0 1 := by simpa using congr_fun (congr_fun hh 0) 1
  have hgd : g.det = g 0 0 * g 1 1 - g 0 1 ^ 2 := by
    rw [Matrix.det_fin_two, hg10]; ring
  have hinv : g⁻¹ = g.det⁻¹ • Matrix.of ![![g 1 1, -g 0 1], ![-g 0 1, g 0 0]] := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two, hg10]
  have hd0 : g 0 0 * g 1 1 - g 0 1 ^ 2 ≠ 0 := by rwa [← hgd]
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [hinv, Matrix.mul_smul, Matrix.smul_mul]
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hh10, hgd]
      field_simp [hd0]; ring

/-- Explicit `2 × 2` entries of `thirdFundForm` in terms of `firstFundForm` and `secondFundForm`. -/
theorem thirdFundForm_fin2_entries {ε : Fin m → ℝ} {Ψ N : (Fin 2 → ℝ) → Fin m → ℝ}
    {x : Fin 2 → ℝ} (hdet : (firstFundForm ε Ψ x).det ≠ 0)
    (hsymm : (secondFundForm ε Ψ N x).IsSymm)
    (hspan : ∀ i : Fin 2, ∃ c : Fin 2 → ℝ, coordPartial i N x = ∑ k, c k • coordPartial k Ψ x)
    (hweing : ∀ i j : Fin 2,
      secondFundForm ε Ψ N x i j = -signedInner ε (coordPartial j Ψ x) (coordPartial i N x)) :
    let E := firstFundForm ε Ψ x 0 0
    let F := firstFundForm ε Ψ x 0 1
    let G := firstFundForm ε Ψ x 1 1
    let L := secondFundForm ε Ψ N x 0 0
    let M := secondFundForm ε Ψ N x 0 1
    let N' := secondFundForm ε Ψ N x 1 1
    thirdFundForm ε N x 0 0 = (E * M ^ 2 - 2 * F * L * M + G * L ^ 2) / (E * G - F ^ 2) ∧
    thirdFundForm ε N x 0 1 =
      (E * M * N' - F * L * N' + G * L * M - F * M ^ 2) / (E * G - F ^ 2) ∧
    thirdFundForm ε N x 1 1 = (G * M ^ 2 - 2 * F * N' * M + E * N' ^ 2) / (E * G - F ^ 2) := by
  have heq := thirdFundForm_eq_secondFundForm_mul_shapeOp hdet hsymm hspan hweing
  rw [shapeOp_def, ← Matrix.mul_assoc] at heq
  dsimp only
  rw [heq]
  exact mul_inv_mul_fin2_entries (isSymm_firstFundForm ε Ψ x) hsymm hdet

/-- Determinant identity `det III = (det II)^2 / det I` under `III = II * S`. -/
theorem thirdFundForm_det_eq {ε : Fin m → ℝ} {Ψ N : (Fin n → ℝ) → Fin m → ℝ} {x : Fin n → ℝ}
    (hdet : (firstFundForm ε Ψ x).det ≠ 0)
    (hIII : thirdFundForm ε N x = secondFundForm ε Ψ N x * shapeOp ε Ψ N x) :
    (thirdFundForm ε N x).det =
      (secondFundForm ε Ψ N x).det ^ 2 / (firstFundForm ε Ψ x).det := by
  rw [hIII, shapeOp_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv']
  field_simp [hdet]

end ThirdFundForm

/-! ### 2. Coordinate Beltrami--Laplace Operator for General Non-Degenerate Metrics -/

section BeltramiLaplacian
variable {n m : ℕ}

private lemma matrix_inv_neg (A : Matrix (Fin n) (Fin n) ℝ) : (-A)⁻¹ = -A⁻¹ := by
  by_cases hdet : A.det = 0
  · have hnd : (-A).det = 0 := by rw [Matrix.det_neg, hdet, mul_zero]
    rw [Matrix.inv_def, Matrix.inv_def, hdet, hnd, Ring.inverse_zero, zero_smul, zero_smul,
      neg_zero]
  · have hmul : (-A) * (-A⁻¹) = 1 := by
      rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg,
        Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet)]
    exact Matrix.inv_eq_right_inv hmul

section ExplicitBeltrami
variable (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)

/-- Coordinate Beltrami--Laplace operator
`Δ^g p(x) = -(1 / √|det g(x)|) * ∑_{k, j} ∂_j (√|det g| * (g⁻¹)_{k j} * ∂_k p)(x)`
associated to a metric matrix field `g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ`. -/
noncomputable def coordBeltramiLaplacian (p : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  -(1 / Real.sqrt |(g x).det|) *
    ∑ k : Fin n, ∑ j : Fin n,
      coordPartialScalar j
        (fun y ↦ Real.sqrt |(g y).det| * (g y)⁻¹ k j * coordPartialScalar k p y) x

theorem coordBeltramiLaplacian_def (p : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    coordBeltramiLaplacian g p x =
      -(1 / Real.sqrt |(g x).det|) *
        ∑ k : Fin n, ∑ j : Fin n,
          coordPartialScalar j
            (fun y ↦ Real.sqrt |(g y).det| * (g y)⁻¹ k j * coordPartialScalar k p y) x := by rfl

/-- Componentwise coordinate Beltrami--Laplace operator on vector-valued maps
`Ψ : (Fin n → ℝ) → Fin m → ℝ`. -/
noncomputable def coordBeltramiLaplacianVec (Ψ : (Fin n → ℝ) → Fin m → ℝ) (x : Fin n → ℝ) :
    Fin m → ℝ :=
  fun a ↦ coordBeltramiLaplacian g (fun y ↦ Ψ y a) x

theorem coordBeltramiLaplacianVec_def (Ψ : (Fin n → ℝ) → Fin m → ℝ) (x : Fin n → ℝ) :
    coordBeltramiLaplacianVec g Ψ x =
      fun a ↦ coordBeltramiLaplacian g (fun y ↦ Ψ y a) x := by rfl

@[simp, grind =] theorem coordBeltramiLaplacianVec_apply (Ψ : (Fin n → ℝ) → Fin m → ℝ)
    (x : Fin n → ℝ) (a : Fin m) :
    coordBeltramiLaplacianVec g Ψ x a = coordBeltramiLaplacian g (fun y ↦ Ψ y a) x := by rfl

/-- `coordBeltramiLaplacian` annihilates constant scalar functions. -/
@[simp] theorem coordBeltramiLaplacian_const (c : ℝ) (x : Fin n → ℝ) :
    coordBeltramiLaplacian g (fun _ ↦ c) x = 0 := by
  rw [coordBeltramiLaplacian_def]
  simp only [coordPartialScalar_const, mul_zero, Finset.sum_const_zero]

/-- `coordBeltramiLaplacian` vanishes on `0`. -/
@[simp, grind =] theorem coordBeltramiLaplacian_zero (x : Fin n → ℝ) :
    coordBeltramiLaplacian g (0 : (Fin n → ℝ) → ℝ) x = 0 :=
  coordBeltramiLaplacian_const g 0 x

/-- `coordBeltramiLaplacianVec` annihilates constant vector-valued functions. -/
@[simp] theorem coordBeltramiLaplacianVec_const (c : Fin m → ℝ) (x : Fin n → ℝ) :
    coordBeltramiLaplacianVec g (fun _ ↦ c) x = 0 := by
  ext a; simp [coordBeltramiLaplacianVec_apply]

/-- Negating the function negates `coordBeltramiLaplacian`. -/
theorem coordBeltramiLaplacian_neg (p : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    coordBeltramiLaplacian g (fun y ↦ -p y) x = -coordBeltramiLaplacian g p x := by
  rw [coordBeltramiLaplacian_def, coordBeltramiLaplacian_def]
  have hterm : ∀ k j : Fin n,
      coordPartialScalar j
        (fun y ↦ Real.sqrt |(g y).det| * (g y)⁻¹ k j * coordPartialScalar k (fun z ↦ -p z) y) x =
      -coordPartialScalar j
        (fun y ↦ Real.sqrt |(g y).det| * (g y)⁻¹ k j * coordPartialScalar k p y) x := by
    intro k j
    have heq : (fun y ↦ Real.sqrt |(g y).det| * (g y)⁻¹ k j *
        coordPartialScalar k (fun z ↦ -p z) y) =
      fun y ↦ -(Real.sqrt |(g y).det| * (g y)⁻¹ k j * coordPartialScalar k p y) := by
      ext y; rw [coordPartialScalar_neg, mul_neg]
    rw [heq, coordPartialScalar_neg]
  simp only [hterm, Finset.sum_neg_distrib, mul_neg]

/-- Scaling the function by `c : ℝ` scales `coordBeltramiLaplacian` by `c`. -/
theorem coordBeltramiLaplacian_smul (c : ℝ) (p : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    coordBeltramiLaplacian g (fun y ↦ c * p y) x = c * coordBeltramiLaplacian g p x := by
  rw [coordBeltramiLaplacian_def, coordBeltramiLaplacian_def]
  have hterm : ∀ k j : Fin n,
      coordPartialScalar j
        (fun y ↦ Real.sqrt |(g y).det| * (g y)⁻¹ k j *
          coordPartialScalar k (fun z ↦ c * p z) y) x =
      c * coordPartialScalar j
        (fun y ↦ Real.sqrt |(g y).det| * (g y)⁻¹ k j * coordPartialScalar k p y) x := by
    intro k j
    have heq : (fun y ↦ Real.sqrt |(g y).det| * (g y)⁻¹ k j *
        coordPartialScalar k (fun z ↦ c * p z) y) =
      fun y ↦ c * (Real.sqrt |(g y).det| * (g y)⁻¹ k j * coordPartialScalar k p y) := by
      ext y; rw [coordPartialScalar_smul]; ring
    rw [heq, coordPartialScalar_smul]
  simp only [hterm, ← Finset.mul_sum]; ring

/-- Negating the metric tensor field negates `coordBeltramiLaplacian`. -/
theorem coordBeltramiLaplacian_neg_metric (p : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    coordBeltramiLaplacian (fun y ↦ -g y) p x = -coordBeltramiLaplacian g p x := by
  have hdet : ∀ y, |(-g y).det| = |(g y).det| := fun y ↦ by
    rw [Matrix.det_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hinv : ∀ y, (-g y)⁻¹ = -(g y)⁻¹ := fun y ↦ matrix_inv_neg (g y)
  rw [coordBeltramiLaplacian_def, coordBeltramiLaplacian_def, hdet x]
  have hterm : ∀ k j : Fin n,
      coordPartialScalar j
        (fun y ↦ Real.sqrt |(-g y).det| * (-g y)⁻¹ k j * coordPartialScalar k p y) x =
      -coordPartialScalar j
        (fun y ↦ Real.sqrt |(g y).det| * (g y)⁻¹ k j * coordPartialScalar k p y) x := by
    intro k j
    have heq : (fun y ↦ Real.sqrt |(-g y).det| * (-g y)⁻¹ k j * coordPartialScalar k p y) =
      fun y ↦ -(Real.sqrt |(g y).det| * (g y)⁻¹ k j * coordPartialScalar k p y) := by
      ext y; rw [hdet y, hinv y, Matrix.neg_apply]; ring
    rw [heq, coordPartialScalar_neg]
  simp only [hterm, Finset.sum_neg_distrib, mul_neg]

/-- Negating the metric tensor field negates `coordBeltramiLaplacianVec`. -/
theorem coordBeltramiLaplacianVec_neg_metric (Ψ : (Fin n → ℝ) → Fin m → ℝ) (x : Fin n → ℝ) :
    coordBeltramiLaplacianVec (fun y ↦ -g y) Ψ x = -coordBeltramiLaplacianVec g Ψ x := by
  ext a; exact coordBeltramiLaplacian_neg_metric g (fun y ↦ Ψ y a) x

end ExplicitBeltrami

private lemma tendsto_update_nhds_local {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    Filter.Tendsto (Function.update x i) (nhds (x i)) (nhds x) := by
  rw [tendsto_pi_nhds]
  intro j
  by_cases hji : j = i
  · subst hji; simp only [Function.update_self]; exact Filter.tendsto_id
  · simp [Function.update_of_ne hji]

private lemma eventually_finset_forall {α ι : Type*} {l : Filter α} (s : Finset ι)
    {P : ι → α → Prop} (h : ∀ i ∈ s, ∀ᶠ x in l, P i x) :
    ∀ᶠ x in l, ∀ i ∈ s, P i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Filter.Eventually.of_forall fun _ _ hi ↦ (Finset.notMem_empty _ hi).elim
  | @insert a t _ ih =>
    have ha := h a (Finset.mem_insert_self a t)
    have ht := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    filter_upwards [ha, ht] with x hxa hxt i hi
    rcases Finset.mem_insert.mp hi with rfl | hit
    · exact hxa
    · exact hxt i hit

/-- Congruence of `coordBeltramiLaplacian` under neighborhood agreement of metric and function. -/
theorem coordBeltramiLaplacian_congr_of_nhds
    {g₁ g₂ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {p₁ p₂ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hg : g₁ =ᶠ[nhds x] g₂) (hp : p₁ =ᶠ[nhds x] p₂) :
    coordBeltramiLaplacian g₁ p₁ x = coordBeltramiLaplacian g₂ p₂ x := by
  rw [coordBeltramiLaplacian_def, coordBeltramiLaplacian_def, hg.eq_of_nhds]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  refine coordPartialScalar_congr_of_nhds ?_
  filter_upwards [hg, hp.eventually_nhds] with y hy hpy
  rw [hy, coordPartialScalar_congr_of_nhds hpy]

/-- Congruence of `coordBeltramiLaplacianVec` under neighborhood agreement. -/
theorem coordBeltramiLaplacianVec_congr_of_nhds
    {g₁ g₂ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {Ψ₁ Ψ₂ : (Fin n → ℝ) → Fin m → ℝ}
    {x : Fin n → ℝ} (hg : g₁ =ᶠ[nhds x] g₂) (hΨ : Ψ₁ =ᶠ[nhds x] Ψ₂) :
    coordBeltramiLaplacianVec g₁ Ψ₁ x = coordBeltramiLaplacianVec g₂ Ψ₂ x := by
  ext a
  exact coordBeltramiLaplacian_congr_of_nhds hg (hΨ.mono fun _ hy ↦ congr_fun hy a)

/-- Additivity of `coordBeltramiLaplacian` for sufficiently slice-differentiable functions. -/
theorem coordBeltramiLaplacian_add {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {p₁ p₂ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hp₁ : ∀ k : Fin n, ∀ᶠ y in nhds x,
      DifferentiableAt ℝ (fun t ↦ p₁ (Function.update y k t)) (y k))
    (hp₂ : ∀ k : Fin n, ∀ᶠ y in nhds x,
      DifferentiableAt ℝ (fun t ↦ p₂ (Function.update y k t)) (y k))
    (hdiff₁ : ∀ k j : Fin n, DifferentiableAt ℝ
      (fun t ↦ Real.sqrt |(g (Function.update x j t)).det| *
        (g (Function.update x j t))⁻¹ k j *
        coordPartialScalar k p₁ (Function.update x j t)) (x j))
    (hdiff₂ : ∀ k j : Fin n, DifferentiableAt ℝ
      (fun t ↦ Real.sqrt |(g (Function.update x j t)).det| *
        (g (Function.update x j t))⁻¹ k j *
        coordPartialScalar k p₂ (Function.update x j t)) (x j)) :
    coordBeltramiLaplacian g (fun y ↦ p₁ y + p₂ y) x =
      coordBeltramiLaplacian g p₁ x + coordBeltramiLaplacian g p₂ x := by
  rw [coordBeltramiLaplacian_def, coordBeltramiLaplacian_def, coordBeltramiLaplacian_def, ← mul_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfeq : (fun y ↦ Real.sqrt |(g y).det| * (g y)⁻¹ k j *
      coordPartialScalar k (fun z ↦ p₁ z + p₂ z) y) =ᶠ[nhds x]
    fun y ↦ Real.sqrt |(g y).det| * (g y)⁻¹ k j * coordPartialScalar k p₁ y +
      Real.sqrt |(g y).det| * (g y)⁻¹ k j * coordPartialScalar k p₂ y := by
    filter_upwards [hp₁ k, hp₂ k] with y h1 h2
    rw [coordPartialScalar_add h1 h2, mul_add]
  rw [coordPartialScalar_congr_of_nhds hfeq, coordPartialScalar_add (hdiff₁ k j) (hdiff₂ k j)]

/-- Finite-sum linearity of `coordBeltramiLaplacian`. -/
theorem coordBeltramiLaplacian_finset_sum {ι : Type*} (s : Finset ι)
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {p : ι → (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hp : ∀ i ∈ s, ∀ k : Fin n, ∀ᶠ y in nhds x,
      DifferentiableAt ℝ (fun t ↦ p i (Function.update y k t)) (y k))
    (hdiff : ∀ i ∈ s, ∀ k j : Fin n, DifferentiableAt ℝ
      (fun t ↦ Real.sqrt |(g (Function.update x j t)).det| *
        (g (Function.update x j t))⁻¹ k j *
        coordPartialScalar k (p i) (Function.update x j t)) (x j)) :
    coordBeltramiLaplacian g (fun y ↦ ∑ i ∈ s, p i y) x =
      ∑ i ∈ s, coordBeltramiLaplacian g (p i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have hpa : ∀ k, ∀ᶠ y in nhds x,
        DifferentiableAt ℝ (fun r ↦ p a (Function.update y k r)) (y k) :=
      hp a (Finset.mem_insert_self a t)
    have hpt : ∀ k, ∀ᶠ y in nhds x,
        DifferentiableAt ℝ (fun r ↦ ∑ i ∈ t, p i (Function.update y k r)) (y k) := by
      intro k
      have hall := eventually_finset_forall t fun i hi ↦ hp i (Finset.mem_insert_of_mem hi) k
      filter_upwards [hall] with y hy
      exact DifferentiableAt.fun_sum hy
    have hd_sum : ∀ k j : Fin n, DifferentiableAt ℝ
        (fun r ↦ Real.sqrt |(g (Function.update x j r)).det| *
          (g (Function.update x j r))⁻¹ k j *
          coordPartialScalar k (fun z ↦ ∑ i ∈ t, p i z) (Function.update x j r)) (x j) := by
      intro k j
      have hfeq : (fun r ↦ Real.sqrt |(g (Function.update x j r)).det| *
          (g (Function.update x j r))⁻¹ k j *
          coordPartialScalar k (fun z ↦ ∑ i ∈ t, p i z) (Function.update x j r)) =ᶠ[nhds (x j)]
        fun r ↦ ∑ i ∈ t, Real.sqrt |(g (Function.update x j r)).det| *
          (g (Function.update x j r))⁻¹ k j *
          coordPartialScalar k (p i) (Function.update x j r) := by
        have hall := eventually_finset_forall t fun i hi ↦ hp i (Finset.mem_insert_of_mem hi) k
        filter_upwards [(tendsto_update_nhds_local x j).eventually hall] with r hr
        have hpart : coordPartialScalar k (fun z ↦ ∑ i ∈ t, p i z) (Function.update x j r) =
            ∑ i ∈ t, coordPartialScalar k (p i) (Function.update x j r) := by
          simp only [coordPartialScalar_def]
          exact deriv_fun_sum hr
        rw [hpart, Finset.mul_sum]
      exact (DifferentiableAt.fun_sum fun i hi ↦
        hdiff i (Finset.mem_insert_of_mem hi) k j).congr_of_eventuallyEq hfeq
    have hfun : (fun y ↦ ∑ i ∈ insert a t, p i y) =
        fun y ↦ p a y + ∑ i ∈ t, p i y := by
      ext y; exact Finset.sum_insert hat
    rw [hfun, coordBeltramiLaplacian_add hpa hpt (hdiff a (Finset.mem_insert_self a t)) hd_sum,
      ih (fun i hi ↦ hp i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hdiff i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert hat]

/-- `coordBeltramiLaplacianVec` commutes with any linear map `L : (Fin m → ℝ) →ₗ[ℝ] (Fin k → ℝ)`
on slice-regular maps. -/
theorem coordBeltramiLaplacianVec_comp_linearMap {k : ℕ}
    (L : (Fin m → ℝ) →ₗ[ℝ] (Fin k → ℝ))
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {Ψ : (Fin n → ℝ) → Fin m → ℝ} {x : Fin n → ℝ}
    (hΨ : ∀ a : Fin m, ∀ i : Fin n, ∀ᶠ y in nhds x,
      DifferentiableAt ℝ (fun t ↦ Ψ (Function.update y i t) a) (y i))
    (hdiff : ∀ a : Fin m, ∀ i j : Fin n, DifferentiableAt ℝ
      (fun t ↦ Real.sqrt |(g (Function.update x j t)).det| *
        (g (Function.update x j t))⁻¹ i j *
        coordPartialScalar i (fun z ↦ Ψ z a) (Function.update x j t)) (x j)) :
    coordBeltramiLaplacianVec g (fun y ↦ L (Ψ y)) x = L (coordBeltramiLaplacianVec g Ψ x) := by
  let M : Matrix (Fin k) (Fin m) ℝ := LinearMap.toMatrix' L
  have hLM : ∀ v : Fin m → ℝ, ∀ b : Fin k, L v b = ∑ a : Fin m, M b a * v a := fun v b ↦ by
    have hv : L v = M.mulVec v := by simp [M]
    rw [hv, Matrix.mulVec, dotProduct]
  ext b
  rw [coordBeltramiLaplacianVec_apply, hLM (coordBeltramiLaplacianVec g Ψ x) b]
  have hfun : (fun y ↦ L (Ψ y) b) = fun y ↦ ∑ a : Fin m, M b a * Ψ y a := by
    ext y; exact hLM (Ψ y) b
  rw [hfun, coordBeltramiLaplacian_finset_sum Finset.univ]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [coordBeltramiLaplacian_smul, coordBeltramiLaplacianVec_apply]
  · intro a _ i
    filter_upwards [hΨ a i] with y hy
    exact hy.const_mul (M b a)
  · intro a _ i j
    have heq : (fun t ↦ Real.sqrt |(g (Function.update x j t)).det| *
        (g (Function.update x j t))⁻¹ i j *
        coordPartialScalar i (fun z ↦ M b a * Ψ z a) (Function.update x j t)) =
      fun t ↦ M b a * (Real.sqrt |(g (Function.update x j t)).det| *
        (g (Function.update x j t))⁻¹ i j *
        coordPartialScalar i (fun z ↦ Ψ z a) (Function.update x j t)) := by
      ext t; rw [coordPartialScalar_smul]; ring
    rw [heq]
    exact (hdiff a i j).const_mul (M b a)

end BeltramiLaplacian

/-! ### 3. Diagonal `2 × 2` Metric Formula and 1D Reparametrization Invariance -/

section DiagonalTwoDim

private lemma fin2_update_zero (s θ t : ℝ) :
    Function.update (![s, θ] : Fin 2 → ℝ) 0 t = ![t, θ] := by
  ext i; fin_cases i <;> simp

private lemma fin2_update_one (s θ u : ℝ) :
    Function.update (![s, θ] : Fin 2 → ℝ) 1 u = ![s, u] := by
  ext i; fin_cases i <;> simp

private lemma inv_diagonal_fin2 {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    (Matrix.diagonal ![α, β])⁻¹ = Matrix.diagonal ![α⁻¹, β⁻¹] := by
  have hmul : Matrix.diagonal ![α, β] * Matrix.diagonal ![α⁻¹, β⁻¹] = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [hα, hβ]
  exact Matrix.inv_eq_right_inv hmul

private lemma hasDerivAt_sqrt_abs_mul {a b : ℝ → ℝ} {s : ℝ}
    (ha : DifferentiableAt ℝ a s) (hb : DifferentiableAt ℝ b s) (ha0 : a s ≠ 0) (hb0 : b s ≠ 0) :
    HasDerivAt (fun t ↦ Real.sqrt |a t * b t|)
      ((deriv a s * b s + a s * deriv b s) * Real.sqrt |a s * b s| / (2 * (a s * b s))) s := by
  have hab_ne : a s * b s ≠ 0 := mul_ne_zero ha0 hb0
  have hab_d : HasDerivAt (fun t ↦ a t * b t) (deriv a s * b s + a s * deriv b s) s :=
    ha.hasDerivAt.fun_mul hb.hasDerivAt
  have hab_cont : ContinuousAt (fun t ↦ a t * b t) s := ha.continuousAt.mul hb.continuousAt
  rcases lt_or_gt_of_ne hab_ne with hneg | hpos
  · have hev : (fun t ↦ Real.sqrt |a t * b t|) =ᶠ[nhds s] fun t ↦ Real.sqrt (-(a t * b t)) := by
      filter_upwards [hab_cont.eventually (gt_mem_nhds hneg)] with t ht
      rw [abs_of_neg ht]
    have hsqrt : HasDerivAt (fun t ↦ Real.sqrt |a t * b t|)
        (-(deriv a s * b s + a s * deriv b s) / (2 * Real.sqrt (-(a s * b s)))) s := by
      simpa using (hab_d.fun_neg.sqrt (neg_ne_zero.mpr hab_ne)).congr_of_eventuallyEq hev
    have hval : (-(deriv a s * b s + a s * deriv b s)) / (2 * Real.sqrt (-(a s * b s))) =
        (deriv a s * b s + a s * deriv b s) * Real.sqrt |a s * b s| / (2 * (a s * b s)) := by
      rw [abs_of_neg hneg]
      have hsq : Real.sqrt (-(a s * b s)) ^ 2 = -(a s * b s) :=
        Real.sq_sqrt (neg_nonneg.mpr (le_of_lt hneg))
      have hrne : Real.sqrt (-(a s * b s)) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr hneg))
      rw [div_eq_div_iff (mul_ne_zero two_ne_zero hrne) (mul_ne_zero two_ne_zero hab_ne)]
      calc -(deriv a s * b s + a s * deriv b s) * (2 * (a s * b s))
          = (deriv a s * b s + a s * deriv b s) * (2 * (-(a s * b s))) := by ring
        _ = (deriv a s * b s + a s * deriv b s) * (2 * Real.sqrt (-(a s * b s)) ^ 2) := by
            rw [hsq]
        _ = (deriv a s * b s + a s * deriv b s) * Real.sqrt (-(a s * b s)) *
              (2 * Real.sqrt (-(a s * b s))) := by ring
    rwa [hval] at hsqrt
  · have hev : (fun t ↦ Real.sqrt |a t * b t|) =ᶠ[nhds s] fun t ↦ Real.sqrt (a t * b t) := by
      filter_upwards [hab_cont.eventually (lt_mem_nhds hpos)] with t ht
      rw [abs_of_pos ht]
    have hsqrt : HasDerivAt (fun t ↦ Real.sqrt |a t * b t|)
        ((deriv a s * b s + a s * deriv b s) / (2 * Real.sqrt (a s * b s))) s :=
      (hab_d.sqrt hab_ne).congr_of_eventuallyEq hev
    have hval : (deriv a s * b s + a s * deriv b s) / (2 * Real.sqrt (a s * b s)) =
        (deriv a s * b s + a s * deriv b s) * Real.sqrt |a s * b s| / (2 * (a s * b s)) := by
      rw [abs_of_pos hpos]
      have hsq : Real.sqrt (a s * b s) ^ 2 = a s * b s := Real.sq_sqrt (le_of_lt hpos)
      have hrne : Real.sqrt (a s * b s) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
      rw [div_eq_div_iff (mul_ne_zero two_ne_zero hrne) (mul_ne_zero two_ne_zero hab_ne)]
      calc (deriv a s * b s + a s * deriv b s) * (2 * (a s * b s))
          = (deriv a s * b s + a s * deriv b s) * (2 * Real.sqrt (a s * b s) ^ 2) := by rw [hsq]
        _ = (deriv a s * b s + a s * deriv b s) * Real.sqrt (a s * b s) *
              (2 * Real.sqrt (a s * b s)) := by ring
    rwa [hval] at hsqrt

/-- Explicit coordinate Beltrami--Laplace formula for a diagonal `2 × 2` metric
`g(s, θ) = diag(a(s), b(s))` depending only on the first coordinate `s`:
`Δ^g p(s, θ) = -(1/a) ∂_0^2 p - (1/b) ∂_1^2 p + ((a' b - a b') / (2 a^2 b)) ∂_0 p`. -/
theorem coordBeltramiLaplacian_diag2 {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {a b : ℝ → ℝ} {p : (Fin 2 → ℝ) → ℝ} {s θ : ℝ}
    (ha : DifferentiableAt ℝ a s) (hb : DifferentiableAt ℝ b s)
    (ha0 : a s ≠ 0) (hb0 : b s ≠ 0)
    (hg : g =ᶠ[nhds ![s, θ]] fun y ↦ Matrix.diagonal ![a (y 0), b (y 0)])
    (hp0 : DifferentiableAt ℝ (fun t ↦ coordPartialScalar 0 p ![t, θ]) s)
    (hp1 : DifferentiableAt ℝ (fun u ↦ coordPartialScalar 1 p ![s, u]) θ) :
    coordBeltramiLaplacian g p ![s, θ] =
      -(1 / a s) * coordPartialScalar 0 (coordPartialScalar 0 p) ![s, θ] -
        (1 / b s) * coordPartialScalar 1 (coordPartialScalar 1 p) ![s, θ] +
        (deriv a s * b s - a s * deriv b s) / (2 * a s ^ 2 * b s) *
          coordPartialScalar 0 p ![s, θ] := by
  have hg_diag : coordBeltramiLaplacian g p ![s, θ] =
      coordBeltramiLaplacian (fun y ↦ Matrix.diagonal ![a (y 0), b (y 0)]) p ![s, θ] :=
    coordBeltramiLaplacian_congr_of_nhds hg Filter.EventuallyEq.rfl
  rw [hg_diag, coordBeltramiLaplacian_def]
  have hab_ne : a s * b s ≠ 0 := mul_ne_zero ha0 hb0
  have hsq_pos : 0 < Real.sqrt |a s * b s| := Real.sqrt_pos.mpr (abs_pos.mpr hab_ne)
  have hsq_ne : Real.sqrt |a s * b s| ≠ 0 := ne_of_gt hsq_pos
  have hdet_eq : ∀ y : Fin 2 → ℝ,
      (Matrix.diagonal ![a (y 0), b (y 0)]).det = a (y 0) * b (y 0) := fun y ↦ by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]; rfl
  have hne_ev : ∀ᶠ t in nhds s, a t ≠ 0 ∧ b t ≠ 0 :=
    (ha.continuousAt.eventually_ne ha0).and (hb.continuousAt.eventually_ne hb0)
  have h01 : coordPartialScalar 1
      (fun y ↦ Real.sqrt |(Matrix.diagonal ![a (y 0), b (y 0)]).det| *
        (Matrix.diagonal ![a (y 0), b (y 0)])⁻¹ 0 1 * coordPartialScalar 0 p y) ![s, θ] = 0 := by
    have hev : (fun u ↦ Real.sqrt |(Matrix.diagonal ![a ((Function.update ![s, θ] 1 u) 0),
        b ((Function.update ![s, θ] 1 u) 0)]).det| *
        (Matrix.diagonal ![a ((Function.update ![s, θ] 1 u) 0),
          b ((Function.update ![s, θ] 1 u) 0)])⁻¹ 0 1 *
        coordPartialScalar 0 p (Function.update ![s, θ] 1 u)) = fun _ ↦ 0 := by
      ext u
      simp [fin2_update_one, inv_diagonal_fin2 ha0 hb0]
    rw [coordPartialScalar_def, hev, deriv_const]
  have h10 : coordPartialScalar 0
      (fun y ↦ Real.sqrt |(Matrix.diagonal ![a (y 0), b (y 0)]).det| *
        (Matrix.diagonal ![a (y 0), b (y 0)])⁻¹ 1 0 * coordPartialScalar 1 p y) ![s, θ] = 0 := by
    have hev : (fun t ↦ Real.sqrt |(Matrix.diagonal ![a ((Function.update ![s, θ] 0 t) 0),
        b ((Function.update ![s, θ] 0 t) 0)]).det| *
        (Matrix.diagonal ![a ((Function.update ![s, θ] 0 t) 0),
          b ((Function.update ![s, θ] 0 t) 0)])⁻¹ 1 0 *
        coordPartialScalar 1 p (Function.update ![s, θ] 0 t)) =ᶠ[nhds s] fun _ ↦ 0 := by
      filter_upwards [hne_ev] with t ⟨hat, hbt⟩
      simp [fin2_update_zero, inv_diagonal_fin2 hat hbt]
    have h0 : (![s, θ] : Fin 2 → ℝ) 0 = s := rfl
    rw [coordPartialScalar_def, h0, hev.deriv_eq, deriv_const]
  have h11 : coordPartialScalar 1
      (fun y ↦ Real.sqrt |(Matrix.diagonal ![a (y 0), b (y 0)]).det| *
        (Matrix.diagonal ![a (y 0), b (y 0)])⁻¹ 1 1 * coordPartialScalar 1 p y) ![s, θ] =
      Real.sqrt |a s * b s| * (b s)⁻¹ * coordPartialScalar 1 (coordPartialScalar 1 p) ![s, θ] := by
    have heq : (fun u ↦ Real.sqrt |(Matrix.diagonal ![a ((Function.update ![s, θ] 1 u) 0),
        b ((Function.update ![s, θ] 1 u) 0)]).det| *
        (Matrix.diagonal ![a ((Function.update ![s, θ] 1 u) 0),
          b ((Function.update ![s, θ] 1 u) 0)])⁻¹ 1 1 *
        coordPartialScalar 1 p (Function.update ![s, θ] 1 u)) =
      fun u ↦ (Real.sqrt |a s * b s| * (b s)⁻¹) * coordPartialScalar 1 p ![s, u] := by
      ext u
      simp [fin2_update_one, inv_diagonal_fin2 ha0 hb0]
    have hd : HasDerivAt (fun u ↦ (Real.sqrt |a s * b s| * (b s)⁻¹) *
        coordPartialScalar 1 p ![s, u])
        ((Real.sqrt |a s * b s| * (b s)⁻¹) *
          deriv (fun u ↦ coordPartialScalar 1 p ![s, u]) θ) θ :=
      hp1.hasDerivAt.const_mul _
    have h1 : (![s, θ] : Fin 2 → ℝ) 1 = θ := rfl
    rw [coordPartialScalar_def, heq, h1, hd.deriv]
    simp [coordPartialScalar_def, fin2_update_one]
  have h00 : coordPartialScalar 0
      (fun y ↦ Real.sqrt |(Matrix.diagonal ![a (y 0), b (y 0)]).det| *
        (Matrix.diagonal ![a (y 0), b (y 0)])⁻¹ 0 0 * coordPartialScalar 0 p y) ![s, θ] =
      ((a s * deriv b s - deriv a s * b s) * Real.sqrt |a s * b s| / (2 * a s ^ 2 * b s)) *
        coordPartialScalar 0 p ![s, θ] +
      Real.sqrt |a s * b s| * (a s)⁻¹ * coordPartialScalar 0 (coordPartialScalar 0 p) ![s, θ] := by
    have hev : (fun t ↦ Real.sqrt |(Matrix.diagonal ![a ((Function.update ![s, θ] 0 t) 0),
        b ((Function.update ![s, θ] 0 t) 0)]).det| *
        (Matrix.diagonal ![a ((Function.update ![s, θ] 0 t) 0),
          b ((Function.update ![s, θ] 0 t) 0)])⁻¹ 0 0 *
        coordPartialScalar 0 p (Function.update ![s, θ] 0 t)) =ᶠ[nhds s]
      fun t ↦ (Real.sqrt |a t * b t| * (a t)⁻¹) * coordPartialScalar 0 p ![t, θ] := by
      filter_upwards [hne_ev] with t ⟨hat, hbt⟩
      simp [fin2_update_zero, inv_diagonal_fin2 hat hbt]
    have hw := hasDerivAt_sqrt_abs_mul ha hb ha0 hb0
    have hcoeff : HasDerivAt (fun t ↦ Real.sqrt |a t * b t| * (a t)⁻¹)
        ((a s * deriv b s - deriv a s * b s) * Real.sqrt |a s * b s| / (2 * a s ^ 2 * b s)) s := by
      have hm := hw.fun_mul (ha.hasDerivAt.inv ha0)
      convert hm using 1
      simp only [Pi.inv_apply]
      field_simp [ha0, hb0]; ring
    have hprod := hcoeff.fun_mul hp0.hasDerivAt
    have h0 : (![s, θ] : Fin 2 → ℝ) 0 = s := rfl
    rw [coordPartialScalar_def, h0, hev.deriv_eq, hprod.deriv]
    simp [coordPartialScalar_def, fin2_update_zero]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, h00, h01, h10, h11, hdet_eq]
  simp only [Matrix.cons_val_zero, add_zero, zero_add]
  field_simp [hsq_ne, ha0, hb0]
  ring

/-- 1D first-coordinate reparametrization invariance of the diagonal `2 × 2` Beltrami--Laplace
operator under `(s, θ) ↦ (u(s), θ)` with `u'(s) ≠ 0`. -/
theorem coordBeltramiLaplacian_diag2_reparam
    {g₁ g₂ : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {u a b : ℝ → ℝ} {p : (Fin 2 → ℝ) → ℝ} {s θ : ℝ}
    (hu : ∀ᶠ t in nhds s, DifferentiableAt ℝ u t)
    (hu' : DifferentiableAt ℝ (deriv u) s) (hu'0 : deriv u s ≠ 0)
    (ha : DifferentiableAt ℝ a (u s)) (hb : DifferentiableAt ℝ b (u s))
    (ha0 : a (u s) ≠ 0) (hb0 : b (u s) ≠ 0)
    (hg₁ : g₁ =ᶠ[nhds ![s, θ]] fun y ↦
      Matrix.diagonal ![deriv u (y 0) ^ 2 * a (u (y 0)), b (u (y 0))])
    (hg₂ : g₂ =ᶠ[nhds ![u s, θ]] fun y ↦ Matrix.diagonal ![a (y 0), b (y 0)])
    (hp_slice : ∀ᶠ r in nhds (u s), DifferentiableAt ℝ (fun t ↦ p ![t, θ]) r)
    (hp0 : DifferentiableAt ℝ (fun t ↦ coordPartialScalar 0 p ![t, θ]) (u s))
    (hp1 : DifferentiableAt ℝ (fun v ↦ coordPartialScalar 1 p ![u s, v]) θ) :
    coordBeltramiLaplacian g₁ (fun y ↦ p ![u (y 0), y 1]) ![s, θ] =
      coordBeltramiLaplacian g₂ p ![u s, θ] := by
  have hus : DifferentiableAt ℝ u s := hu.self_of_nhds
  let A : ℝ → ℝ := fun t ↦ deriv u t ^ 2 * a (u t)
  let B : ℝ → ℝ := fun t ↦ b (u t)
  have hAd : HasDerivAt A (2 * deriv u s * deriv (deriv u) s * a (u s) +
      deriv u s ^ 3 * deriv a (u s)) s := by
    have h1 : HasDerivAt A
        (↑(2 : ℕ) * deriv u s ^ (2 - 1) * deriv (deriv u) s * a (u s) +
          deriv u s ^ 2 * (deriv a (u s) * deriv u s)) s :=
      (hu'.hasDerivAt.pow 2).fun_mul (ha.hasDerivAt.comp s hus.hasDerivAt)
    have hval : ↑(2 : ℕ) * deriv u s ^ (2 - 1) * deriv (deriv u) s * a (u s) +
        deriv u s ^ 2 * (deriv a (u s) * deriv u s) =
        2 * deriv u s * deriv (deriv u) s * a (u s) + deriv u s ^ 3 * deriv a (u s) := by
      norm_num; ring
    rwa [hval] at h1
  have hBd : HasDerivAt B (deriv b (u s) * deriv u s) s :=
    hb.hasDerivAt.comp s hus.hasDerivAt
  have hq0_ev : (fun t ↦ coordPartialScalar 0 (fun y ↦ p ![u (y 0), y 1]) ![t, θ]) =ᶠ[nhds s]
      fun t ↦ coordPartialScalar 0 p ![u t, θ] * deriv u t := by
    filter_upwards [hu, hus.continuousAt.eventually hp_slice] with t hut hpt
    have hc : HasDerivAt (fun r ↦ p ![u r, θ])
        (deriv (fun r ↦ p ![r, θ]) (u t) * deriv u t) t :=
      hpt.hasDerivAt.comp t hut.hasDerivAt
    simpa [coordPartialScalar_def, fin2_update_zero] using hc.deriv
  have hq0_at : coordPartialScalar 0 (fun y ↦ p ![u (y 0), y 1]) ![s, θ] =
      coordPartialScalar 0 p ![u s, θ] * deriv u s := hq0_ev.self_of_nhds
  have hq0_d : HasDerivAt (fun t ↦ coordPartialScalar 0 (fun y ↦ p ![u (y 0), y 1]) ![t, θ])
      (coordPartialScalar 0 (coordPartialScalar 0 p) ![u s, θ] * deriv u s ^ 2 +
        coordPartialScalar 0 p ![u s, θ] * deriv (deriv u) s) s := by
    have hcomp := (hp0.hasDerivAt.comp s hus.hasDerivAt).fun_mul hu'.hasDerivAt
    have hcongr := hcomp.congr_of_eventuallyEq hq0_ev
    convert hcongr using 1
    have hp00 : coordPartialScalar 0 (coordPartialScalar 0 p) ![u s, θ] =
        deriv (fun t ↦ coordPartialScalar 0 p ![t, θ]) (u s) := by
      simp [coordPartialScalar_def, fin2_update_zero]
    rw [hp00, Function.comp_apply]; ring
  have hq00_at : coordPartialScalar 0
      (coordPartialScalar 0 (fun y ↦ p ![u (y 0), y 1])) ![s, θ] =
      coordPartialScalar 0 (coordPartialScalar 0 p) ![u s, θ] * deriv u s ^ 2 +
        coordPartialScalar 0 p ![u s, θ] * deriv (deriv u) s := by
    simpa [coordPartialScalar_def, fin2_update_zero] using hq0_d.deriv
  have hq1_eq : (fun v ↦ coordPartialScalar 1 (fun y ↦ p ![u (y 0), y 1]) ![s, v]) =
      fun v ↦ coordPartialScalar 1 p ![u s, v] := by
    ext v; simp [coordPartialScalar_def, fin2_update_one]
  have hq1_diff : DifferentiableAt ℝ
      (fun v ↦ coordPartialScalar 1 (fun y ↦ p ![u (y 0), y 1]) ![s, v]) θ := by
    rw [hq1_eq]; exact hp1
  have hq11_at : coordPartialScalar 1
      (coordPartialScalar 1 (fun y ↦ p ![u (y 0), y 1])) ![s, θ] =
      coordPartialScalar 1 (coordPartialScalar 1 p) ![u s, θ] := by
    have h1 : coordPartialScalar 1 (coordPartialScalar 1 (fun y ↦ p ![u (y 0), y 1])) ![s, θ] =
        deriv (fun v ↦ coordPartialScalar 1 (fun y ↦ p ![u (y 0), y 1]) ![s, v]) θ := by
      simp [coordPartialScalar_def, fin2_update_one]
    have h2 : coordPartialScalar 1 (coordPartialScalar 1 p) ![u s, θ] =
        deriv (fun v ↦ coordPartialScalar 1 p ![u s, v]) θ := by
      simp [coordPartialScalar_def, fin2_update_one]
    rw [h1, h2, hq1_eq]
  have hA0 : A s ≠ 0 := mul_ne_zero (pow_ne_zero 2 hu'0) ha0
  have hB0 : B s ≠ 0 := hb0
  rw [coordBeltramiLaplacian_diag2 hAd.differentiableAt hBd.differentiableAt hA0 hB0 hg₁
      hq0_d.differentiableAt hq1_diff,
    coordBeltramiLaplacian_diag2 ha hb ha0 hb0 hg₂ hp0 hp1,
    hAd.deriv, hBd.deriv, hq0_at, hq00_at, hq11_at]
  dsimp only [A, B]
  field_simp [hu'0, ha0, hb0]
  ring

end DiagonalTwoDim

/-! ### 4. Third-Fundamental-Form Beltrami--Laplace Operator -/

section ThirdFundLaplacian
variable {n m : ℕ}

section ExplicitTFL
variable (ε : Fin m → ℝ) (N : (Fin n → ℝ) → Fin m → ℝ)

/-- Beltrami--Laplace operator `Δ^{III}` associated with the third fundamental form
`thirdFundForm ε N`. -/
noncomputable def thirdFundLaplacian (p : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  coordBeltramiLaplacian (thirdFundForm ε N) p x

theorem thirdFundLaplacian_def (p : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    thirdFundLaplacian ε N p x = coordBeltramiLaplacian (thirdFundForm ε N) p x := by rfl

/-- Componentwise Beltrami--Laplace operator `Δ^{III}` on vector-valued maps
`Ψ : (Fin n → ℝ) → Fin m → ℝ`. -/
noncomputable def thirdFundLaplacianVec (Ψ : (Fin n → ℝ) → Fin m → ℝ) (x : Fin n → ℝ) :
    Fin m → ℝ :=
  coordBeltramiLaplacianVec (thirdFundForm ε N) Ψ x

theorem thirdFundLaplacianVec_def (Ψ : (Fin n → ℝ) → Fin m → ℝ) (x : Fin n → ℝ) :
    thirdFundLaplacianVec ε N Ψ x = coordBeltramiLaplacianVec (thirdFundForm ε N) Ψ x := by rfl

@[simp, grind =] theorem thirdFundLaplacianVec_apply (Ψ : (Fin n → ℝ) → Fin m → ℝ)
    (x : Fin n → ℝ) (a : Fin m) :
    thirdFundLaplacianVec ε N Ψ x a = thirdFundLaplacian ε N (fun y ↦ Ψ y a) x := by rfl

/-- Negating the unit normal field leaves `thirdFundLaplacian` unchanged. -/
@[simp, grind =] theorem thirdFundLaplacian_neg (p : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    thirdFundLaplacian ε (-N) p x = thirdFundLaplacian ε N p x := by
  have heq : thirdFundForm ε (-N) = thirdFundForm ε N := funext fun y ↦ thirdFundForm_neg ε N y
  rw [thirdFundLaplacian_def, thirdFundLaplacian_def, heq]

/-- Negating the unit normal field leaves `thirdFundLaplacianVec` unchanged. -/
@[simp, grind =] theorem thirdFundLaplacianVec_neg (Ψ : (Fin n → ℝ) → Fin m → ℝ) (x : Fin n → ℝ) :
    thirdFundLaplacianVec ε (-N) Ψ x = thirdFundLaplacianVec ε N Ψ x := by
  ext a; exact thirdFundLaplacian_neg ε N (fun y ↦ Ψ y a) x

end ExplicitTFL

/-- Equivariance of `thirdFundLaplacianVec` under linear pseudo-Euclidean isometries
`T : (Fin m → ℝ) →ₗ[ℝ] (Fin k → ℝ)`. -/
theorem thirdFundLaplacianVec_comp_isometry {k : ℕ} {ε : Fin m → ℝ} {ε' : Fin k → ℝ}
    (T : (Fin m → ℝ) →ₗ[ℝ] (Fin k → ℝ))
    (hT : ∀ u v : Fin m → ℝ, signedInner ε' (T u) (T v) = signedInner ε u v)
    {Ψ N : (Fin n → ℝ) → Fin m → ℝ} {x : Fin n → ℝ}
    (hN : ∀ᶠ y in nhds x, ∀ i : Fin n,
      DifferentiableAt ℝ (fun t ↦ N (Function.update y i t)) (y i))
    (hΨ : ∀ a : Fin m, ∀ i : Fin n, ∀ᶠ y in nhds x,
      DifferentiableAt ℝ (fun t ↦ Ψ (Function.update y i t) a) (y i))
    (hdiff : ∀ a : Fin m, ∀ i j : Fin n, DifferentiableAt ℝ
      (fun t ↦ Real.sqrt |(thirdFundForm ε N (Function.update x j t)).det| *
        (thirdFundForm ε N (Function.update x j t))⁻¹ i j *
        coordPartialScalar i (fun z ↦ Ψ z a) (Function.update x j t)) (x j)) :
    thirdFundLaplacianVec ε' (fun y ↦ T (N y)) (fun y ↦ T (Ψ y)) x =
      T (thirdFundLaplacianVec ε N Ψ x) := by
  have hg : thirdFundForm ε' (fun y ↦ T (N y)) =ᶠ[nhds x] thirdFundForm ε N := by
    filter_upwards [hN] with y hy
    exact thirdFundForm_comp_isometry T hT hy
  rw [thirdFundLaplacianVec_def, thirdFundLaplacianVec_def,
    coordBeltramiLaplacianVec_congr_of_nhds hg Filter.EventuallyEq.rfl]
  exact coordBeltramiLaplacianVec_comp_linearMap T hΨ hdiff

end ThirdFundLaplacian

/-! ### 5. Concrete Euclidean and Lorentzian Non-Vacuity Witnesses -/

section Witnesses

private noncomputable def sphereParam (y : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![Real.sin (y 0) * Real.cos (y 1), Real.sin (y 0) * Real.sin (y 1), Real.cos (y 0)]

private noncomputable def hypPlaneParam (y : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![Real.sinh (y 0) * Real.cos (y 1), Real.sinh (y 0) * Real.sin (y 1), Real.cosh (y 0)]

private lemma sphereParam_thirdFundForm (y : Fin 2 → ℝ) :
    thirdFundForm ![1, 1, 1] sphereParam y = Matrix.diagonal ![1, Real.sin (y 0) ^ 2] := by
  have h0 : coordPartial 0 sphereParam y =
      ![Real.cos (y 0) * Real.cos (y 1), Real.cos (y 0) * Real.sin (y 1), -Real.sin (y 0)] := by
    refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ ?_)
    match a with
    | 0 => exact (Real.hasDerivAt_sin (y 0)).mul_const (Real.cos (y 1))
    | 1 => exact (Real.hasDerivAt_sin (y 0)).mul_const (Real.sin (y 1))
    | 2 => exact Real.hasDerivAt_cos (y 0)
  have h1 : coordPartial 1 sphereParam y =
      ![-Real.sin (y 0) * Real.sin (y 1), Real.sin (y 0) * Real.cos (y 1), 0] := by
    refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ ?_)
    match a with
    | 0 =>
      simpa [sphereParam, mul_neg, neg_mul] using
        (Real.hasDerivAt_cos (y 1)).const_mul (Real.sin (y 0))
    | 1 => exact (Real.hasDerivAt_sin (y 1)).const_mul (Real.sin (y 0))
    | 2 => exact hasDerivAt_const (y 1) (Real.cos (y 0))
  ext i j
  rw [thirdFundForm_apply, signedInner_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp only [h0, h1, Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
    not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one, one_mul, mul_zero, add_zero]
  · nlinarith [Real.sin_sq_add_cos_sq (y 0), Real.sin_sq_add_cos_sq (y 1)]
  · ring
  · ring
  · nlinarith [Real.sin_sq_add_cos_sq (y 1)]

private lemma hypPlaneParam_thirdFundForm (y : Fin 2 → ℝ) :
    thirdFundForm ![1, 1, -1] hypPlaneParam y = Matrix.diagonal ![1, Real.sinh (y 0) ^ 2] := by
  have h0 : coordPartial 0 hypPlaneParam y =
      ![Real.cosh (y 0) * Real.cos (y 1), Real.cosh (y 0) * Real.sin (y 1), Real.sinh (y 0)] := by
    refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ ?_)
    match a with
    | 0 => exact (Real.hasDerivAt_sinh (y 0)).mul_const (Real.cos (y 1))
    | 1 => exact (Real.hasDerivAt_sinh (y 0)).mul_const (Real.sin (y 1))
    | 2 => exact Real.hasDerivAt_cosh (y 0)
  have h1 : coordPartial 1 hypPlaneParam y =
      ![-Real.sinh (y 0) * Real.sin (y 1), Real.sinh (y 0) * Real.cos (y 1), 0] := by
    refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ ?_)
    match a with
    | 0 =>
      simpa [hypPlaneParam, mul_neg, neg_mul] using
        (Real.hasDerivAt_cos (y 1)).const_mul (Real.sinh (y 0))
    | 1 => exact (Real.hasDerivAt_sin (y 1)).const_mul (Real.sinh (y 0))
    | 2 => exact hasDerivAt_const (y 1) (Real.cosh (y 0))
  ext i j
  rw [thirdFundForm_apply, signedInner_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp only [h0, h1, Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
    not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one, one_mul, mul_zero, add_zero]
  · nlinarith [Real.cosh_sq_sub_sinh_sq (y 0), Real.sin_sq_add_cos_sq (y 1)]
  · ring
  · ring
  · nlinarith [Real.sin_sq_add_cos_sq (y 1)]

/-- Positive Euclidean witness: on the unit sphere `S² ⊂ ℝ³`, `Δ^{III} Ψ = 2 Ψ` at `(π/2, 0)`. -/
theorem exists_sphere_thirdFundLaplacian :
    ∃ (Ψ N : (Fin 2 → ℝ) → Fin 3 → ℝ) (x : Fin 2 → ℝ),
      thirdFundForm ![1, 1, 1] N x = 1 ∧
      thirdFundLaplacianVec ![1, 1, 1] N Ψ x = (2 : ℝ) • Ψ x := by
  refine ⟨sphereParam, sphereParam, ![Real.pi / 2, 0], ?_, ?_⟩
  · rw [sphereParam_thirdFundForm]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Real.sin_pi_div_two]
  · have ha : DifferentiableAt ℝ (fun _ : ℝ ↦ (1 : ℝ)) (Real.pi / 2) := differentiableAt_const 1
    have hb : DifferentiableAt ℝ (fun t : ℝ ↦ Real.sin t ^ 2) (Real.pi / 2) :=
      (Real.differentiableAt_sin).pow 2
    have ha0 : (1 : ℝ) ≠ 0 := one_ne_zero
    have hb0 : Real.sin (Real.pi / 2) ^ 2 ≠ 0 := by simp [Real.sin_pi_div_two]
    have hg : thirdFundForm ![1, 1, 1] sphereParam =ᶠ[nhds ![Real.pi / 2, 0]]
        fun y ↦ Matrix.diagonal ![(fun _ ↦ (1 : ℝ)) (y 0), (fun t ↦ Real.sin t ^ 2) (y 0)] :=
      Filter.Eventually.of_forall sphereParam_thirdFundForm
    have hbd : deriv (fun t : ℝ ↦ Real.sin t ^ 2) (Real.pi / 2) = 0 :=
      (((Real.hasDerivAt_sin (Real.pi / 2)).pow 2).deriv).trans (by simp [Real.cos_pi_div_two])
    ext a
    rw [thirdFundLaplacianVec_apply, thirdFundLaplacian_def, Pi.smul_apply, smul_eq_mul]
    match a with
    | 0 =>
      have h0 : ∀ y : Fin 2 → ℝ,
          coordPartialScalar 0 (fun z ↦ sphereParam z 0) y = Real.cos (y 0) * Real.cos (y 1) :=
        fun y ↦ HasDerivAt.coordPartialScalar_eq <| by
          simpa [sphereParam] using (Real.hasDerivAt_sin (y 0)).mul_const (Real.cos (y 1))
      have h1 : ∀ y : Fin 2 → ℝ,
          coordPartialScalar 1 (fun z ↦ sphereParam z 0) y = -Real.sin (y 0) * Real.sin (y 1) :=
        fun y ↦ HasDerivAt.coordPartialScalar_eq <| by
          simpa [sphereParam, mul_neg, neg_mul] using
            (Real.hasDerivAt_cos (y 1)).const_mul (Real.sin (y 0))
      have h00 : coordPartialScalar 0 (coordPartialScalar 0 (fun z ↦ sphereParam z 0))
          ![Real.pi / 2, 0] = -1 := by
        have hd := (Real.hasDerivAt_cos (Real.pi / 2)).mul_const (Real.cos 0)
        have h := HasDerivAt.coordPartialScalar_eq (f := coordPartialScalar 0
          (fun z ↦ sphereParam z 0)) (x := ![Real.pi / 2, 0]) (i := 0) (by simpa [h0] using hd)
        simpa [Real.sin_pi_div_two] using h
      have h11 : coordPartialScalar 1 (coordPartialScalar 1 (fun z ↦ sphereParam z 0))
          ![Real.pi / 2, 0] = -1 := by
        have hd := (Real.hasDerivAt_sin 0).const_mul (-Real.sin (Real.pi / 2))
        have h := HasDerivAt.coordPartialScalar_eq (f := coordPartialScalar 1
          (fun z ↦ sphereParam z 0)) (x := ![Real.pi / 2, 0]) (i := 1) (by simpa [h1] using hd)
        simpa [Real.sin_pi_div_two] using h
      rw [coordBeltramiLaplacian_diag2 ha hb ha0 hb0 hg (by simp [h0]) (by simp [h1]),
        h00, h11, hbd]
      simp [sphereParam, Real.sin_pi_div_two]; ring
    | 1 =>
      have h0 : ∀ y : Fin 2 → ℝ,
          coordPartialScalar 0 (fun z ↦ sphereParam z 1) y = Real.cos (y 0) * Real.sin (y 1) :=
        fun y ↦ HasDerivAt.coordPartialScalar_eq <| by
          simpa [sphereParam] using (Real.hasDerivAt_sin (y 0)).mul_const (Real.sin (y 1))
      have h1 : ∀ y : Fin 2 → ℝ,
          coordPartialScalar 1 (fun z ↦ sphereParam z 1) y = Real.sin (y 0) * Real.cos (y 1) :=
        fun y ↦ HasDerivAt.coordPartialScalar_eq <| by
          simpa [sphereParam] using (Real.hasDerivAt_sin (y 1)).const_mul (Real.sin (y 0))
      have h00 : coordPartialScalar 0 (coordPartialScalar 0 (fun z ↦ sphereParam z 1))
          ![Real.pi / 2, 0] = 0 := by
        have hd := (Real.hasDerivAt_cos (Real.pi / 2)).mul_const (Real.sin 0)
        have h := HasDerivAt.coordPartialScalar_eq (f := coordPartialScalar 0
          (fun z ↦ sphereParam z 1)) (x := ![Real.pi / 2, 0]) (i := 0) (by simpa [h0] using hd)
        simpa using h
      have h11 : coordPartialScalar 1 (coordPartialScalar 1 (fun z ↦ sphereParam z 1))
          ![Real.pi / 2, 0] = 0 := by
        have hd := (Real.hasDerivAt_cos 0).const_mul (Real.sin (Real.pi / 2))
        have h := HasDerivAt.coordPartialScalar_eq (f := coordPartialScalar 1
          (fun z ↦ sphereParam z 1)) (x := ![Real.pi / 2, 0]) (i := 1) (by simpa [h1] using hd)
        simpa using h
      rw [coordBeltramiLaplacian_diag2 ha hb ha0 hb0 hg (by simp [h0]) (by simp [h1]),
        h00, h11, hbd]
      simp [sphereParam]
    | 2 =>
      have h0 : ∀ y : Fin 2 → ℝ,
          coordPartialScalar 0 (fun z ↦ sphereParam z 2) y = -Real.sin (y 0) :=
        fun y ↦ HasDerivAt.coordPartialScalar_eq <| by
          simpa [sphereParam] using Real.hasDerivAt_cos (y 0)
      have h1 : ∀ y : Fin 2 → ℝ,
          coordPartialScalar 1 (fun z ↦ sphereParam z 2) y = 0 :=
        fun y ↦ HasDerivAt.coordPartialScalar_eq <| by
          simpa [sphereParam] using hasDerivAt_const (y 1) (Real.cos (y 0))
      have h00 : coordPartialScalar 0 (coordPartialScalar 0 (fun z ↦ sphereParam z 2))
          ![Real.pi / 2, 0] = 0 := by
        have hd := (Real.hasDerivAt_sin (Real.pi / 2)).fun_neg
        have h := HasDerivAt.coordPartialScalar_eq (f := coordPartialScalar 0
          (fun z ↦ sphereParam z 2)) (x := ![Real.pi / 2, 0]) (i := 0) (by simpa [h0] using hd)
        simpa [Real.cos_pi_div_two] using h
      have h11 : coordPartialScalar 1 (coordPartialScalar 1 (fun z ↦ sphereParam z 2))
          ![Real.pi / 2, 0] = 0 := by
        have h := HasDerivAt.coordPartialScalar_eq (f := coordPartialScalar 1
          (fun z ↦ sphereParam z 2)) (x := ![Real.pi / 2, 0]) (i := 1)
          (by simpa [h1] using hasDerivAt_const (0 : ℝ) (0 : ℝ))
        simpa using h
      rw [coordBeltramiLaplacian_diag2 ha hb ha0 hb0 hg (by simp [h0]) (by simp [h1]),
        h00, h11, hbd]
      simp [sphereParam, Real.cos_pi_div_two]

/-- Positive Lorentzian witness: on the hyperbolic plane `H²(0, 1) ⊂ E_1^3` (signature
`(+, +, -)`), `Δ^{III} Ψ = (-2) • Ψ` at `(1, 0)`. -/
theorem exists_hyperbolicPlane_thirdFundLaplacian :
    ∃ (Ψ N : (Fin 2 → ℝ) → Fin 3 → ℝ) (x : Fin 2 → ℝ),
      IsUnitNormalAt ![1, 1, -1] Ψ N x ∧
      thirdFundLaplacianVec ![1, 1, -1] N Ψ x = (-2 : ℝ) • Ψ x := by
  refine ⟨hypPlaneParam, hypPlaneParam, ![1, 0], ?_, ?_⟩
  · refine ⟨?_, fun i ↦ ?_⟩
    · have hnorm : signedInner ![1, 1, -1] (hypPlaneParam ![1, 0]) (hypPlaneParam ![1, 0]) =
          Real.sinh 1 ^ 2 - Real.cosh 1 ^ 2 := by
        rw [signedInner_apply, Fin.sum_univ_three]
        simp [hypPlaneParam]; ring
      rw [hnorm]
      nlinarith [Real.cosh_sq_sub_sinh_sq 1]
    · match i with
      | 0 =>
        have h0 : coordPartial 0 hypPlaneParam ![1, 0] = ![Real.cosh 1, 0, Real.sinh 1] := by
          refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ ?_)
          match a with
          | 0 => simpa [hypPlaneParam] using (Real.hasDerivAt_sinh 1).mul_const (Real.cos 0)
          | 1 => simpa [hypPlaneParam] using (Real.hasDerivAt_sinh 1).mul_const (Real.sin 0)
          | 2 => exact Real.hasDerivAt_cosh 1
        rw [h0, signedInner_apply, Fin.sum_univ_three]
        simp [hypPlaneParam]; ring
      | 1 =>
        have h1 : coordPartial 1 hypPlaneParam ![1, 0] = ![0, Real.sinh 1, 0] := by
          refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ ?_)
          match a with
          | 0 => simpa [hypPlaneParam] using (Real.hasDerivAt_cos 0).const_mul (Real.sinh 1)
          | 1 => simpa [hypPlaneParam] using (Real.hasDerivAt_sin 0).const_mul (Real.sinh 1)
          | 2 => exact hasDerivAt_const 0 (Real.cosh 1)
        rw [h1, signedInner_apply, Fin.sum_univ_three]
        simp [hypPlaneParam]
  · have ha : DifferentiableAt ℝ (fun _ : ℝ ↦ (1 : ℝ)) 1 := differentiableAt_const 1
    have hb : DifferentiableAt ℝ (fun t : ℝ ↦ Real.sinh t ^ 2) 1 :=
      (Real.differentiableAt_sinh).pow 2
    have ha0 : (1 : ℝ) ≠ 0 := one_ne_zero
    have hsh1 : Real.sinh 1 ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr one_pos)
    have hb0 : Real.sinh 1 ^ 2 ≠ 0 := pow_ne_zero 2 hsh1
    have hg : thirdFundForm ![1, 1, -1] hypPlaneParam =ᶠ[nhds ![1, 0]]
        fun y ↦ Matrix.diagonal ![(fun _ ↦ (1 : ℝ)) (y 0), (fun t ↦ Real.sinh t ^ 2) (y 0)] :=
      Filter.Eventually.of_forall hypPlaneParam_thirdFundForm
    have hbd : deriv (fun t : ℝ ↦ Real.sinh t ^ 2) 1 = 2 * Real.sinh 1 * Real.cosh 1 :=
      (((Real.hasDerivAt_sinh 1).pow 2).deriv).trans (by norm_num)
    ext a
    rw [thirdFundLaplacianVec_apply, thirdFundLaplacian_def, Pi.smul_apply, smul_eq_mul]
    match a with
    | 0 =>
      have h0 : ∀ y : Fin 2 → ℝ,
          coordPartialScalar 0 (fun z ↦ hypPlaneParam z 0) y = Real.cosh (y 0) * Real.cos (y 1) :=
        fun y ↦ HasDerivAt.coordPartialScalar_eq <| by
          simpa [hypPlaneParam] using (Real.hasDerivAt_sinh (y 0)).mul_const (Real.cos (y 1))
      have h1 : ∀ y : Fin 2 → ℝ,
          coordPartialScalar 1 (fun z ↦ hypPlaneParam z 0) y = -Real.sinh (y 0) * Real.sin (y 1) :=
        fun y ↦ HasDerivAt.coordPartialScalar_eq <| by
          simpa [hypPlaneParam, mul_neg, neg_mul] using
            (Real.hasDerivAt_cos (y 1)).const_mul (Real.sinh (y 0))
      have h00 : coordPartialScalar 0 (coordPartialScalar 0 (fun z ↦ hypPlaneParam z 0))
          ![1, 0] = Real.sinh 1 := by
        have hd := (Real.hasDerivAt_cosh 1).mul_const (Real.cos 0)
        simpa [h0] using HasDerivAt.coordPartialScalar_eq (f := coordPartialScalar 0
          (fun z ↦ hypPlaneParam z 0)) (x := ![1, 0]) (i := 0) (by simpa [h0] using hd)
      have h11 : coordPartialScalar 1 (coordPartialScalar 1 (fun z ↦ hypPlaneParam z 0))
          ![1, 0] = -Real.sinh 1 := by
        have hd := (Real.hasDerivAt_sin 0).const_mul (-Real.sinh 1)
        simpa [h1] using HasDerivAt.coordPartialScalar_eq (f := coordPartialScalar 1
          (fun z ↦ hypPlaneParam z 0)) (x := ![1, 0]) (i := 1) (by simpa [h1] using hd)
      rw [coordBeltramiLaplacian_diag2 ha hb ha0 hb0 hg (by simp [h0]) (by simp [h1]),
        h00, h11, h0 ![1, 0], hbd]
      simp only [hypPlaneParam, deriv_const, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.cos_zero, mul_one]
      field_simp [hsh1]
      nlinarith [Real.cosh_sq_sub_sinh_sq 1]
    | 1 =>
      have h0 : ∀ y : Fin 2 → ℝ,
          coordPartialScalar 0 (fun z ↦ hypPlaneParam z 1) y = Real.cosh (y 0) * Real.sin (y 1) :=
        fun y ↦ HasDerivAt.coordPartialScalar_eq <| by
          simpa [hypPlaneParam] using (Real.hasDerivAt_sinh (y 0)).mul_const (Real.sin (y 1))
      have h1 : ∀ y : Fin 2 → ℝ,
          coordPartialScalar 1 (fun z ↦ hypPlaneParam z 1) y = Real.sinh (y 0) * Real.cos (y 1) :=
        fun y ↦ HasDerivAt.coordPartialScalar_eq <| by
          simpa [hypPlaneParam] using (Real.hasDerivAt_sin (y 1)).const_mul (Real.sinh (y 0))
      have h00 : coordPartialScalar 0 (coordPartialScalar 0 (fun z ↦ hypPlaneParam z 1))
          ![1, 0] = 0 := by
        have hd := (Real.hasDerivAt_cosh 1).mul_const (Real.sin 0)
        simpa [h0] using HasDerivAt.coordPartialScalar_eq (f := coordPartialScalar 0
          (fun z ↦ hypPlaneParam z 1)) (x := ![1, 0]) (i := 0) (by simpa [h0] using hd)
      have h11 : coordPartialScalar 1 (coordPartialScalar 1 (fun z ↦ hypPlaneParam z 1))
          ![1, 0] = 0 := by
        have hd := (Real.hasDerivAt_cos 0).const_mul (Real.sinh 1)
        simpa [h1] using HasDerivAt.coordPartialScalar_eq (f := coordPartialScalar 1
          (fun z ↦ hypPlaneParam z 1)) (x := ![1, 0]) (i := 1) (by simpa [h1] using hd)
      rw [coordBeltramiLaplacian_diag2 ha hb ha0 hb0 hg (by simp [h0]) (by simp [h1]),
        h00, h11, h0 ![1, 0], hbd]
      simp [hypPlaneParam]
    | 2 =>
      have h0 : ∀ y : Fin 2 → ℝ,
          coordPartialScalar 0 (fun z ↦ hypPlaneParam z 2) y = Real.sinh (y 0) :=
        fun y ↦ HasDerivAt.coordPartialScalar_eq <| by
          simpa [hypPlaneParam] using Real.hasDerivAt_cosh (y 0)
      have h1 : ∀ y : Fin 2 → ℝ,
          coordPartialScalar 1 (fun z ↦ hypPlaneParam z 2) y = 0 :=
        fun y ↦ HasDerivAt.coordPartialScalar_eq <| by
          simpa [hypPlaneParam] using hasDerivAt_const (y 1) (Real.cosh (y 0))
      have h00 : coordPartialScalar 0 (coordPartialScalar 0 (fun z ↦ hypPlaneParam z 2))
          ![1, 0] = Real.cosh 1 := by
        have hd := Real.hasDerivAt_sinh 1
        simpa [h0] using HasDerivAt.coordPartialScalar_eq (f := coordPartialScalar 0
          (fun z ↦ hypPlaneParam z 2)) (x := ![1, 0]) (i := 0) (by simpa [h0] using hd)
      have h11 : coordPartialScalar 1 (coordPartialScalar 1 (fun z ↦ hypPlaneParam z 2))
          ![1, 0] = 0 := by
        simpa [h1] using HasDerivAt.coordPartialScalar_eq (f := coordPartialScalar 1
          (fun z ↦ hypPlaneParam z 2)) (x := ![1, 0]) (i := 1)
          (by simpa [h1] using hasDerivAt_const (0 : ℝ) (0 : ℝ))
      have hval2 : hypPlaneParam ![1, 0] 2 = Real.cosh 1 := rfl
      rw [coordBeltramiLaplacian_diag2 ha hb ha0 hb0 hg (by simp [h0]) (by simp [h1]),
        h00, h11, h0 ![1, 0], hbd, hval2]
      simp only [deriv_const, Matrix.cons_val_zero]
      field_simp [hsh1]
      ring

/-- Negative witness: a flat plane with constant unit normal has vanishing third fundamental
form (`det III = 0`). -/
theorem exists_flatPlane_thirdFundForm_zero :
    ∃ (N : (Fin 2 → ℝ) → Fin 3 → ℝ),
      thirdFundForm ![1, 1, 1] N 0 = 0 ∧ (thirdFundForm ![1, 1, 1] N 0).det = 0 := by
  refine ⟨fun _ ↦ ![0, 0, 1], ?_, ?_⟩
  · ext i j; simp [thirdFundForm_apply, coordPartial_const]
  · have h0 : thirdFundForm ![1, 1, 1] (fun _ : Fin 2 → ℝ ↦ ![0, 0, 1]) 0 = 0 := by
      ext i j; simp [thirdFundForm_apply, coordPartial_const]
    rw [h0, Matrix.det_zero]

end Witnesses

end PseudoEuclidean
