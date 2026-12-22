module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Pseudo-Riemannian Moving Frames, Structure Equations, and Intrinsic Laplacians

This module develops the linear-algebraic and moving-frame calculus of pseudo-Euclidean spaces
$E_s^m = (\mathbb{R}^m, \langle \cdot, \cdot \rangle_\varepsilon)$ and adapted pseudo-orthonormal
moving frames along nondegenerate submanifolds $M^n \subset E_s^{n+k}$:

1. Causal sign vectors (`PseudoEuclidean.IsCausalSignVec`, `PseudoEuclidean.pseudoEuclideanSign`,
   `PseudoEuclidean.e42Sign`), diagonal symmetric bilinear forms
   (`PseudoEuclidean.signedBilinForm`), signed inner products (`PseudoEuclidean.signedInner`,
   `PseudoEuclidean.pseudoEuclideanInner`, `PseudoEuclidean.e42Inner`), dual bijectivity,
   nondegeneracy, and curve product rules (`PseudoEuclidean.hasDerivAt_signedInner`,
   `PseudoEuclidean.hasDerivAt_e42Inner`).
2. Pseudo-orthonormal frames (`PseudoEuclidean.IsPseudoOrthonormalFrame`), normalized dual coframes
   (`PseudoEuclidean.dualOneForm`), Kronecker duality, linear independence, unique coordinate
   expansion (`PseudoEuclidean.eq_sum_dualOneForm_smul`), skew-symmetric Cartan connection matrices
   (`PseudoEuclidean.IsSkewConnectionMatrix`), ambient covariant differentiation
   (`PseudoEuclidean.frameCovDerivVec`), and metric compatibility.
3. Tangent/normal block splitting on `Fin (n + k)` via `Fin.castAdd k` and `Fin.natAdd n`:
   `PseudoEuclidean.tangentConnectionVec`, `PseudoEuclidean.secondFFVec`,
   `PseudoEuclidean.gaussFormulaVec`, `PseudoEuclidean.weingartenShapeVec`,
   `PseudoEuclidean.normalConnectionVec`, `PseudoEuclidean.normalConnectionVecUnsigned`,
   `PseudoEuclidean.weingartenFormulaVec`, shape-operator duality,
   `PseudoEuclidean.IsSymmetricSecondFF`, and `PseudoEuclidean.IsTotallyGeodesicSecondFF`.
4. Van der Waerden--Bortolotti derivative (`PseudoEuclidean.covDerivSecondFF`), Codazzi equation
   (`PseudoEuclidean.SatisfiesCodazziEq`), curvature tensor (`PseudoEuclidean.curvatureTensor`),
   Gauss equation (`PseudoEuclidean.SatisfiesGaussEq`), and surface Gaussian curvature
   (`PseudoEuclidean.surfaceGaussianCurvature`).
5. Intrinsic signed Laplace--Beltrami operator (`PseudoEuclidean.pseudoLaplacian`,
   `PseudoEuclidean.surfacePseudoLaplacian`) vs. `PseudoEuclidean.unweightedLaplacian`, Riemannian
   coincidence, and Lorentzian surface separation.

## Main declarations

- `PseudoEuclidean.IsCausalSignVec`, `PseudoEuclidean.pseudoEuclideanSign`,
  `PseudoEuclidean.e42Sign`, `PseudoEuclidean.signedBilinForm`, `PseudoEuclidean.signedInner`,
  `PseudoEuclidean.pseudoEuclideanInner`, `PseudoEuclidean.e42Inner`
- `PseudoEuclidean.bijective_signedBilinForm`, `PseudoEuclidean.nondegenerate_signedBilinForm`,
  `PseudoEuclidean.hasDerivAt_signedInner`, `PseudoEuclidean.hasDerivAt_e42Inner`
- `PseudoEuclidean.IsPseudoOrthonormalFrame`, `PseudoEuclidean.dualOneForm`,
  `PseudoEuclidean.eq_sum_dualOneForm_smul`, `PseudoEuclidean.IsSkewConnectionMatrix`,
  `PseudoEuclidean.frameCovDerivVec`, `PseudoEuclidean.signedInner_frameCovDerivVec_add`
- `PseudoEuclidean.tangentConnectionVec`, `PseudoEuclidean.secondFFVec`,
  `PseudoEuclidean.gaussFormulaVec`, `PseudoEuclidean.weingartenShapeVec`,
  `PseudoEuclidean.normalConnectionVec`, `PseudoEuclidean.normalConnectionVecUnsigned`,
  `PseudoEuclidean.weingartenFormulaVec`, `PseudoEuclidean.IsSymmetricSecondFF`,
  `PseudoEuclidean.IsTotallyGeodesicSecondFF`
- `PseudoEuclidean.covDerivSecondFF`, `PseudoEuclidean.SatisfiesCodazziEq`,
  `PseudoEuclidean.curvatureTensor`, `PseudoEuclidean.SatisfiesGaussEq`,
  `PseudoEuclidean.surfaceGaussianCurvature`
- `PseudoEuclidean.pseudoLaplacian`, `PseudoEuclidean.surfacePseudoLaplacian`,
  `PseudoEuclidean.unweightedLaplacian`,
  `PseudoEuclidean.pseudoLaplacian_eq_unweightedLaplacian_of_riemannian`,
  `PseudoEuclidean.exists_pseudoLaplacian_ne_unweightedLaplacian_lorentzian`

## References

* Soley Ersoy, Murat Tosun, Hiroo Matsuda, *Generalized Mannheim Curves in Minkowski space-time
  $E_1^4$*, arXiv:1006.4470 (2010) (source licensed under CC BY 3.0).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace PseudoEuclidean

section CausalMetric
/-- A weight vector `ε : Fin m → ℝ` is a causal sign vector if `ε i ^ 2 = 1` for every `i`. -/
def IsCausalSignVec {m : ℕ} (ε : Fin m → ℝ) : Prop := ∀ i : Fin m, ε i ^ 2 = 1

/-- Definitional unfolding of `PseudoEuclidean.IsCausalSignVec`. -/
theorem isCausalSignVec_def {m : ℕ} (ε : Fin m → ℝ) :
    IsCausalSignVec ε = (∀ i : Fin m, ε i ^ 2 = 1) := rfl

/-- Equivalence unfolding `PseudoEuclidean.IsCausalSignVec`. -/
@[simp, grind =] theorem isCausalSignVec_iff {m : ℕ} {ε : Fin m → ℝ} :
    IsCausalSignVec ε ↔ ∀ i : Fin m, ε i ^ 2 = 1 := Iff.rfl

/-- Characterization of causal sign vectors by coordinate values in `{1, -1}`. -/
theorem isCausalSignVec_iff_eq_one_or_neg_one {m : ℕ} {ε : Fin m → ℝ} :
    IsCausalSignVec ε ↔ ∀ i : Fin m, ε i = 1 ∨ ε i = -1 := by
  simp only [isCausalSignVec_iff, sq_eq_one_iff]

/-- Each coordinate of a causal sign vector squares to `1`. -/
theorem IsCausalSignVec.sq_eq_one {m : ℕ} {ε : Fin m → ℝ} (hε : IsCausalSignVec ε) (i : Fin m) :
    ε i ^ 2 = 1 := hε i

/-- Each coordinate of a causal sign vector satisfies `ε i * ε i = 1`. -/
theorem IsCausalSignVec.mul_self {m : ℕ} {ε : Fin m → ℝ} (hε : IsCausalSignVec ε) (i : Fin m) :
    ε i * ε i = 1 := by simpa [sq] using hε i

/-- Every coordinate of a causal sign vector is nonzero. -/
theorem IsCausalSignVec.ne_zero {m : ℕ} {ε : Fin m → ℝ} (hε : IsCausalSignVec ε) (i : Fin m) :
    ε i ≠ 0 := fun h0 ↦ by have h1 := hε i; rw [h0] at h1; norm_num at h1

/-- The constant all-ones vector on `Fin m` is a causal sign vector. -/
theorem isCausalSignVec_ones (m : ℕ) : IsCausalSignVec (fun _ : Fin m ↦ (1 : ℝ)) :=
  fun _ ↦ by norm_num

/-- Standard pseudo-Euclidean causal sign vector on `Fin m` of index `s`. -/
def pseudoEuclideanSign (m s : ℕ) (i : Fin m) : ℝ := if (i : ℕ) < m - s then 1 else -1

/-- Evaluation formula for `PseudoEuclidean.pseudoEuclideanSign`. -/
@[simp, grind =] theorem pseudoEuclideanSign_apply (m s : ℕ) (i : Fin m) :
    pseudoEuclideanSign m s i = if (i : ℕ) < m - s then 1 else -1 := rfl

/-- Every `pseudoEuclideanSign m s` is a causal sign vector. -/
theorem isCausalSignVec_pseudoEuclideanSign (m s : ℕ) :
    IsCausalSignVec (pseudoEuclideanSign m s) :=
  fun i ↦ by rw [pseudoEuclideanSign_apply]; split_ifs <;> norm_num

/-- Causal sign vector `![1, 1, -1, -1]` of neutral four-space `E_2^4`. -/
def e42Sign : Fin 4 → ℝ := ![1, 1, -1, -1]

/-- Definitional unfolding of `PseudoEuclidean.e42Sign`. -/
theorem e42Sign_def : e42Sign = ![1, 1, -1, -1] := rfl

/-- Coordinate `0` of `PseudoEuclidean.e42Sign` equals `1`. -/
@[simp, grind =] theorem e42Sign_zero : e42Sign 0 = 1 := rfl

/-- Coordinate `1` of `PseudoEuclidean.e42Sign` equals `1`. -/
@[simp, grind =] theorem e42Sign_one : e42Sign 1 = 1 := rfl

/-- Coordinate `2` of `PseudoEuclidean.e42Sign` equals `-1`. -/
@[simp, grind =] theorem e42Sign_two : e42Sign 2 = -1 := rfl

/-- Coordinate `3` of `PseudoEuclidean.e42Sign` equals `-1`. -/
@[simp, grind =] theorem e42Sign_three : e42Sign 3 = -1 := rfl

/-- Identification of `e42Sign` with `pseudoEuclideanSign 4 2`. -/
theorem e42Sign_eq_pseudoEuclideanSign : e42Sign = pseudoEuclideanSign 4 2 := by
  ext i; fin_cases i <;> norm_num [pseudoEuclideanSign_apply]

/-- The neutral sign vector `e42Sign` is causal. -/
theorem isCausalSignVec_e42Sign : IsCausalSignVec e42Sign :=
  fun i ↦ by fin_cases i <;> norm_num

/-- Diagonal `ℝ`-bilinear form `Matrix.toBilin' (Matrix.diagonal ε)` on `Fin m → ℝ`. -/
def signedBilinForm {m : ℕ} (ε : Fin m → ℝ) : LinearMap.BilinForm ℝ (Fin m → ℝ) :=
  Matrix.toBilin' (Matrix.diagonal ε)

/-- Definitional unfolding of `PseudoEuclidean.signedBilinForm`. -/
theorem signedBilinForm_def {m : ℕ} (ε : Fin m → ℝ) :
    signedBilinForm ε = Matrix.toBilin' (Matrix.diagonal ε) := rfl

/-- Coordinate sum formula for `PseudoEuclidean.signedBilinForm`. -/
@[simp, grind =] theorem signedBilinForm_apply {m : ℕ} (ε : Fin m → ℝ) (u v : Fin m → ℝ) :
    signedBilinForm ε u v = ∑ i : Fin m, ε i * u i * v i := by
  rw [signedBilinForm_def, Matrix.toBilin'_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [Matrix.diagonal_apply_eq, mul_comm, mul_left_comm]
  · intro j _ hji; simp [Matrix.diagonal_apply_ne' _ hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Signed inner product `⟨u, v⟩_ε = ∑ i, ε i * u i * v i` on `Fin m → ℝ`. -/
def signedInner {m : ℕ} (ε : Fin m → ℝ) (u v : Fin m → ℝ) : ℝ :=
  signedBilinForm ε u v

/-- Definitional unfolding of `PseudoEuclidean.signedInner`. -/
theorem signedInner_def {m : ℕ} (ε : Fin m → ℝ) (u v : Fin m → ℝ) :
    signedInner ε u v = signedBilinForm ε u v := rfl

/-- Coordinate sum formula for `PseudoEuclidean.signedInner`. -/
@[simp, grind =] theorem signedInner_apply {m : ℕ} (ε : Fin m → ℝ) (u v : Fin m → ℝ) :
    signedInner ε u v = ∑ i : Fin m, ε i * u i * v i :=
  signedBilinForm_apply ε u v

/-- Standard pseudo-Euclidean inner product of index `s` on `Fin m → ℝ`. -/
def pseudoEuclideanInner (m s : ℕ) (u v : Fin m → ℝ) : ℝ :=
  signedInner (pseudoEuclideanSign m s) u v

/-- Definitional unfolding of `PseudoEuclidean.pseudoEuclideanInner`. -/
theorem pseudoEuclideanInner_def (m s : ℕ) (u v : Fin m → ℝ) :
    pseudoEuclideanInner m s u v = signedInner (pseudoEuclideanSign m s) u v := rfl

/-- Coordinate sum formula for `PseudoEuclidean.pseudoEuclideanInner`. -/
@[simp, grind =] theorem pseudoEuclideanInner_apply (m s : ℕ) (u v : Fin m → ℝ) :
    pseudoEuclideanInner m s u v =
      ∑ i : Fin m, (if (i : ℕ) < m - s then (1 : ℝ) else -1) * u i * v i := by
  simp [pseudoEuclideanInner_def]

/-- Neutral pseudo-Euclidean inner product `u 0 * v 0 + u 1 * v 1 - u 2 * v 2 - u 3 * v 3`. -/
def e42Inner (u v : Fin 4 → ℝ) : ℝ := signedInner e42Sign u v

/-- Definitional unfolding of `PseudoEuclidean.e42Inner`. -/
theorem e42Inner_def (u v : Fin 4 → ℝ) : e42Inner u v = signedInner e42Sign u v := rfl

/-- Explicit coordinate formula for `PseudoEuclidean.e42Inner`. -/
@[simp, grind =] theorem e42Inner_apply (u v : Fin 4 → ℝ) :
    e42Inner u v = u 0 * v 0 + u 1 * v 1 - u 2 * v 2 - u 3 * v 3 := by
  rw [e42Inner_def, signedInner_apply, Fin.sum_univ_four]
  simp only [e42Sign_zero, e42Sign_one, e42Sign_two, e42Sign_three]; ring

/-- Symmetry of `PseudoEuclidean.signedBilinForm` for any weight vector `ε`. -/
theorem isSymm_signedBilinForm {m : ℕ} (ε : Fin m → ℝ) : (signedBilinForm ε).IsSymm := by
  rw [signedBilinForm_def, Matrix.isSymm_toBilin'_iff_isSymm]; exact Matrix.isSymm_diagonal ε

/-- Symmetry `⟨u, v⟩_ε = ⟨v, u⟩_ε` of `PseudoEuclidean.signedInner`. -/
theorem signedInner_comm {m : ℕ} (ε : Fin m → ℝ) (u v : Fin m → ℝ) :
    signedInner ε u v = signedInner ε v u := (isSymm_signedBilinForm ε).eq u v

/-- Left zero vanishing of `PseudoEuclidean.signedInner`. -/
theorem signedInner_zero_left {m : ℕ} (ε v : Fin m → ℝ) :
    signedInner ε 0 v = 0 := by simp

/-- Right zero vanishing of `PseudoEuclidean.signedInner`. -/
theorem signedInner_zero_right {m : ℕ} (ε u : Fin m → ℝ) :
    signedInner ε u 0 = 0 := by simp

/-- Left additivity of `PseudoEuclidean.signedInner`. -/
theorem signedInner_add_left {m : ℕ} (ε u₁ u₂ v : Fin m → ℝ) :
    signedInner ε (u₁ + u₂) v = signedInner ε u₁ v + signedInner ε u₂ v :=
  LinearMap.map_add₂ (signedBilinForm ε) u₁ u₂ v

/-- Right additivity of `PseudoEuclidean.signedInner`. -/
theorem signedInner_add_right {m : ℕ} (ε u v₁ v₂ : Fin m → ℝ) :
    signedInner ε u (v₁ + v₂) = signedInner ε u v₁ + signedInner ε u v₂ :=
  map_add (signedBilinForm ε u) v₁ v₂

/-- Left subtractivity of `PseudoEuclidean.signedInner`. -/
theorem signedInner_sub_left {m : ℕ} (ε u₁ u₂ v : Fin m → ℝ) :
    signedInner ε (u₁ - u₂) v = signedInner ε u₁ v - signedInner ε u₂ v :=
  LinearMap.map_sub₂ (signedBilinForm ε) u₁ u₂ v

/-- Right subtractivity of `PseudoEuclidean.signedInner`. -/
theorem signedInner_sub_right {m : ℕ} (ε u v₁ v₂ : Fin m → ℝ) :
    signedInner ε u (v₁ - v₂) = signedInner ε u v₁ - signedInner ε u v₂ :=
  map_sub (signedBilinForm ε u) v₁ v₂

/-- Left negation compatibility of `PseudoEuclidean.signedInner`. -/
theorem signedInner_neg_left {m : ℕ} (ε u v : Fin m → ℝ) :
    signedInner ε (-u) v = -signedInner ε u v := LinearMap.map_neg₂ (signedBilinForm ε) u v

/-- Right negation compatibility of `PseudoEuclidean.signedInner`. -/
theorem signedInner_neg_right {m : ℕ} (ε u v : Fin m → ℝ) :
    signedInner ε u (-v) = -signedInner ε u v := map_neg (signedBilinForm ε u) v

/-- Left scalar homogeneity of `PseudoEuclidean.signedInner`. -/
theorem signedInner_smul_left {m : ℕ} (ε : Fin m → ℝ) (c : ℝ) (u v : Fin m → ℝ) :
    signedInner ε (c • u) v = c * signedInner ε u v := by
  rw [signedInner_def, signedInner_def, LinearMap.map_smul₂, smul_eq_mul]

/-- Right scalar homogeneity of `PseudoEuclidean.signedInner`. -/
theorem signedInner_smul_right {m : ℕ} (ε : Fin m → ℝ) (c : ℝ) (u v : Fin m → ℝ) :
    signedInner ε u (c • v) = c * signedInner ε u v := by
  rw [signedInner_def, signedInner_def, map_smul, smul_eq_mul]

/-- Left finite-sum additivity of `PseudoEuclidean.signedInner`. -/
theorem signedInner_sum_left {m : ℕ} {ι : Type*} (ε : Fin m → ℝ) (s : Finset ι)
    (f : ι → Fin m → ℝ) (v : Fin m → ℝ) :
    signedInner ε (∑ a ∈ s, f a) v = ∑ a ∈ s, signedInner ε (f a) v := by
  rw [signedInner_comm, signedInner_def, map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ signedInner_comm ε v (f a)

/-- Right finite-sum additivity of `PseudoEuclidean.signedInner`. -/
theorem signedInner_sum_right {m : ℕ} {ι : Type*} (ε u : Fin m → ℝ)
    (s : Finset ι) (f : ι → Fin m → ℝ) :
    signedInner ε u (∑ a ∈ s, f a) = ∑ a ∈ s, signedInner ε u (f a) :=
  map_sum (signedBilinForm ε u) f s

/-- Pairing with a right standard basis vector `Pi.single i 1`. -/
theorem signedInner_single_right {m : ℕ} (ε u : Fin m → ℝ) (i : Fin m) :
    signedInner ε u (Pi.single i 1) = ε i * u i := by
  rw [signedInner_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Pairing with a left standard basis vector `Pi.single i 1`. -/
theorem signedInner_single_left {m : ℕ} (ε : Fin m → ℝ) (i : Fin m)
    (v : Fin m → ℝ) : signedInner ε (Pi.single i 1) v = ε i * v i := by
  rw [signedInner_comm, signedInner_single_right]

/-- Pairing of two standard coordinate basis vectors under `PseudoEuclidean.signedInner`. -/
@[grind =] theorem signedInner_pi_single {m : ℕ} (ε : Fin m → ℝ) (i j : Fin m) :
    signedInner ε (Pi.single i 1) (Pi.single j 1) = if i = j then ε i else 0 := by
  rw [signedInner_single_left]; by_cases hij : i = j <;> [subst hij; skip] <;> simp [*]

/-- Left separation of `PseudoEuclidean.signedInner` for causal sign vectors. -/
theorem eq_zero_of_forall_signedInner {m : ℕ} {ε : Fin m → ℝ} (hε : IsCausalSignVec ε)
    {u : Fin m → ℝ} (hu : ∀ v : Fin m → ℝ, signedInner ε u v = 0) : u = 0 := by
  ext i
  have h1 : ε i * u i = 0 := by rw [← signedInner_single_right]; exact hu (Pi.single i 1)
  exact (mul_eq_zero.mp h1).resolve_left (hε.ne_zero i)

/-- Nondegeneracy equivalence for `PseudoEuclidean.signedInner` under a causal sign vector `ε`. -/
theorem signedInner_eq_zero_forall_iff {m : ℕ} {ε : Fin m → ℝ} (hε : IsCausalSignVec ε)
    (u : Fin m → ℝ) : (∀ v : Fin m → ℝ, signedInner ε u v = 0) ↔ u = 0 :=
  ⟨eq_zero_of_forall_signedInner hε, fun hu v ↦ by simp [hu]⟩

/-- Bijectivity of `u ↦ signedBilinForm ε u` into the algebraic dual when `ε` is causal. -/
theorem bijective_signedBilinForm {m : ℕ} {ε : Fin m → ℝ} (hε : IsCausalSignVec ε) :
    Function.Bijective (signedBilinForm ε) := by
  refine ⟨fun u v huv ↦ sub_eq_zero.mp (eq_zero_of_forall_signedInner hε fun w ↦ ?_),
    fun φ ↦ ⟨fun i ↦ ε i * φ (Pi.single i 1), LinearMap.ext fun w ↦ ?_⟩⟩
  · rw [signedInner_sub_left, signedInner_def, signedInner_def, DFunLike.congr_fun huv w, sub_self]
  · have hw : w = ∑ i : Fin m, w i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw]
    rw [map_sum]
    change signedInner ε (fun i ↦ ε i * φ (Pi.single i 1)) w = _
    rw [signedInner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.map_smul, smul_eq_mul]
    have hmul : ε i * (ε i * φ (Pi.single i 1)) * w i =
        (ε i * ε i) * (w i * φ (Pi.single i 1)) := by ring
    rw [hmul, hε.mul_self i, one_mul]

/-- Nondegeneracy of `PseudoEuclidean.signedBilinForm` for every causal sign vector. -/
theorem nondegenerate_signedBilinForm {m : ℕ} {ε : Fin m → ℝ} (hε : IsCausalSignVec ε) :
    (signedBilinForm ε).Nondegenerate :=
  ⟨fun _ hu ↦ eq_zero_of_forall_signedInner hε hu,
    fun _ hv ↦ eq_zero_of_forall_signedInner hε fun u ↦ (signedInner_comm ε _ u).trans (hv u)⟩

/-- Product rule for differentiating the signed inner product of two curves `ℝ → Fin m → ℝ`. -/
theorem hasDerivAt_signedInner {m : ℕ} (ε : Fin m → ℝ) {u v : ℝ → Fin m → ℝ}
    {u' v' : Fin m → ℝ} {t : ℝ} (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ signedInner ε (u s) (v s))
      (signedInner ε u' (v t) + signedInner ε (u t) v') t := by
  have hu_c : ∀ i : Fin m, HasDerivAt (fun s ↦ u s i) (u' i) t := hasDerivAt_pi.mp hu
  have hv_c : ∀ i : Fin m, HasDerivAt (fun s ↦ v s i) (v' i) t := hasDerivAt_pi.mp hv
  have hsum : HasDerivAt (fun s ↦ ∑ i : Fin m, ε i * u s i * v s i)
      (∑ i : Fin m, (ε i * u' i * v t i + ε i * u t i * v' i)) t := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have h1 : HasDerivAt (fun s ↦ (ε i * u s i) * v s i)
        ((0 * u t i + ε i * u' i) * v t i + (ε i * u t i) * v' i) t :=
      ((hasDerivAt_const t (ε i)).mul (hu_c i)).mul (hv_c i)
    simpa [mul_assoc] using h1
  simpa [signedInner_apply, Finset.sum_add_distrib] using hsum

/-- Product rule for differentiating the neutral `E_2^4` inner product of two curves. -/
theorem hasDerivAt_e42Inner {u v : ℝ → Fin 4 → ℝ} {u' v' : Fin 4 → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ e42Inner (u s) (v s)) (e42Inner u' (v t) + e42Inner (u t) v') t :=
  hasDerivAt_signedInner e42Sign hu hv

/-- Positive non-vacuity witness for `PseudoEuclidean.IsCausalSignVec` on `Fin 4 → ℝ`. -/
theorem exists_isCausalSignVec : ∃ ε : Fin 4 → ℝ, IsCausalSignVec ε :=
  ⟨e42Sign, isCausalSignVec_e42Sign⟩

/-- Negative non-tautology witness for `PseudoEuclidean.IsCausalSignVec` on `Fin 4 → ℝ`. -/
theorem exists_not_isCausalSignVec : ∃ ε : Fin 4 → ℝ, ¬ IsCausalSignVec ε :=
  ⟨0, fun h ↦ by have h0 := h 0; norm_num at h0⟩

/-- Existence of a nonzero isotropic (null) vector in neutral four-space `E_2^4`. -/
theorem exists_isotropic_e42Inner : ∃ u : Fin 4 → ℝ, u ≠ 0 ∧ e42Inner u u = 0 :=
  ⟨![1, 0, 1, 0], fun h ↦ by have h0 := congr_fun h 0; norm_num at h0,
    by rw [e42Inner_apply]; norm_num⟩
end CausalMetric

section AdaptedFrame
/-- A tuple of `m` vectors `e : Fin m → Fin m → ℝ` is a pseudo-orthonormal frame with causal signs
`η` in `(ℝ^m, ⟨·, ·⟩_ε)` if `⟨e a, e b⟩_ε = η a * δ_{ab}` for all `a, b`. -/
def IsPseudoOrthonormalFrame {m : ℕ} (ε η : Fin m → ℝ) (e : Fin m → Fin m → ℝ) : Prop :=
  IsCausalSignVec η ∧ ∀ a b : Fin m, signedInner ε (e a) (e b) = if a = b then η a else 0

/-- Definitional unfolding of `PseudoEuclidean.IsPseudoOrthonormalFrame`. -/
theorem isPseudoOrthonormalFrame_def {m : ℕ} (ε η : Fin m → ℝ) (e : Fin m → Fin m → ℝ) :
    IsPseudoOrthonormalFrame ε η e =
      (IsCausalSignVec η ∧ ∀ a b : Fin m, signedInner ε (e a) (e b) = if a = b then η a else 0) :=
  rfl

/-- Equivalence unfolding `PseudoEuclidean.IsPseudoOrthonormalFrame`. -/
@[simp, grind =] theorem isPseudoOrthonormalFrame_iff {m : ℕ} {ε η : Fin m → ℝ}
    {e : Fin m → Fin m → ℝ} :
    IsPseudoOrthonormalFrame ε η e ↔
      IsCausalSignVec η ∧ ∀ a b : Fin m, signedInner ε (e a) (e b) = if a = b then η a else 0 :=
  Iff.rfl

/-- The causal sign vector `η` of a pseudo-orthonormal frame is causal. -/
theorem IsPseudoOrthonormalFrame.isCausalSignVec {m : ℕ} {ε η : Fin m → ℝ}
    {e : Fin m → Fin m → ℝ} (he : IsPseudoOrthonormalFrame ε η e) : IsCausalSignVec η := he.1

/-- Pairwise signed inner product formula `⟨e a, e b⟩_ε = η a * δ_{ab}` of a frame. -/
theorem IsPseudoOrthonormalFrame.signedInner_eq {m : ℕ} {ε η : Fin m → ℝ}
    {e : Fin m → Fin m → ℝ} (he : IsPseudoOrthonormalFrame ε η e) (a b : Fin m) :
    signedInner ε (e a) (e b) = if a = b then η a else 0 := he.2 a b

/-- Self-pairing `⟨e a, e a⟩_ε = η a` of a pseudo-orthonormal frame vector. -/
theorem IsPseudoOrthonormalFrame.signedInner_self {m : ℕ} {ε η : Fin m → ℝ}
    {e : Fin m → Fin m → ℝ} (he : IsPseudoOrthonormalFrame ε η e) (a : Fin m) :
    signedInner ε (e a) (e a) = η a := by simpa using he.2 a a

/-- Orthogonality `⟨e a, e b⟩_ε = 0` of distinct pseudo-orthonormal frame vectors. -/
theorem IsPseudoOrthonormalFrame.signedInner_of_ne {m : ℕ} {ε η : Fin m → ℝ}
    {e : Fin m → Fin m → ℝ} (he : IsPseudoOrthonormalFrame ε η e) {a b : Fin m} (hab : a ≠ b) :
    signedInner ε (e a) (e b) = 0 := by simpa [hab] using he.2 a b

private lemma signedInner_sum_smul_frame {m ι : ℕ} {ε η : Fin m → ℝ}
    {e : Fin m → Fin m → ℝ} (he : IsPseudoOrthonormalFrame ε η e) (f : Fin ι → Fin m)
    (hf : Function.Injective f) (c : Fin ι → ℝ) (q : Fin ι) :
    signedInner ε (∑ p : Fin ι, (η (f p) * c p) • e (f p)) (e (f q)) = c q := by
  rw [signedInner_sum_left, Finset.sum_eq_single q]
  · rw [signedInner_smul_left, he.signedInner_self]
    have hmul : η (f q) * c q * η (f q) = (η (f q) * η (f q)) * c q := by ring
    rw [hmul, he.isCausalSignVec.mul_self (f q), one_mul]
  · intro p _ hpq; rw [signedInner_smul_left, he.signedInner_of_ne (hf.ne hpq), mul_zero]
  · intro hq; exact absurd (Finset.mem_univ q) hq

/-- Standard coordinate basis `(Pi.single i 1)` is a pseudo-orthonormal frame with signs `ε`. -/
theorem isPseudoOrthonormalFrame_stdBasis {m : ℕ} {ε : Fin m → ℝ} (hε : IsCausalSignVec ε) :
    IsPseudoOrthonormalFrame ε ε (fun i ↦ Pi.single i 1) :=
  ⟨hε, fun a b ↦ signedInner_pi_single ε a b⟩

/-- Normalized dual `1`-form functional `ω_a(v) = η a * ⟨v, e a⟩_ε`. -/
def dualOneForm {m : ℕ} (ε η : Fin m → ℝ) (e : Fin m → Fin m → ℝ)
    (a : Fin m) : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
  η a • (signedBilinForm ε).flip (e a)

/-- Definitional unfolding of `PseudoEuclidean.dualOneForm`. -/
theorem dualOneForm_def {m : ℕ} (ε η : Fin m → ℝ) (e : Fin m → Fin m → ℝ) (a : Fin m) :
    dualOneForm ε η e a = η a • (signedBilinForm ε).flip (e a) := rfl

/-- Evaluation formula `dualOneForm ε η e a v = η a * signedInner ε v (e a)`. -/
@[simp, grind =] theorem dualOneForm_apply {m : ℕ} (ε η : Fin m → ℝ) (e : Fin m → Fin m → ℝ)
    (a : Fin m) (v : Fin m → ℝ) :
    dualOneForm ε η e a v = η a * signedInner ε v (e a) := by simp [dualOneForm_def]

/-- Kronecker delta duality `ω_a(e_b) = δ_{ab}` for a pseudo-orthonormal frame. -/
theorem dualOneForm_frame {m : ℕ} {ε η : Fin m → ℝ} {e : Fin m → Fin m → ℝ}
    (he : IsPseudoOrthonormalFrame ε η e) (a b : Fin m) :
    dualOneForm ε η e a (e b) = if a = b then 1 else 0 := by
  rw [dualOneForm_apply, he.signedInner_eq b a]
  by_cases hab : a = b
  · subst hab; simp [he.isCausalSignVec.mul_self a]
  · simp [hab, Ne.symm hab]

/-- Every pseudo-orthonormal frame on `Fin m → ℝ` is linearly independent over `ℝ`. -/
theorem linearIndependent_of_isPseudoOrthonormalFrame {m : ℕ} {ε η : Fin m → ℝ}
    {e : Fin m → Fin m → ℝ} (he : IsPseudoOrthonormalFrame ε η e) :
    LinearIndependent ℝ e := by
  rw [Fintype.linearIndependent_iff]; intro g hg a
  have hval := congr_arg (dualOneForm ε η e a) hg
  rw [map_zero, map_sum, Finset.sum_eq_single a] at hval
  · simpa [dualOneForm_frame he] using hval
  · intro b _ hba; simp [dualOneForm_frame he, Ne.symm hba]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Coordinate expansion `v = ∑ a, ω_a(v) • e a` of any `v : Fin m → ℝ` in a pseudo-orthonormal
frame `e` when `ε` is causal. -/
theorem eq_sum_dualOneForm_smul {m : ℕ} {ε η : Fin m → ℝ} {e : Fin m → Fin m → ℝ}
    (hε : IsCausalSignVec ε) (he : IsPseudoOrthonormalFrame ε η e) (v : Fin m → ℝ) :
    v = ∑ a : Fin m, dualOneForm ε η e a v • e a := by
  cases m with
  | zero => ext i; exact Fin.elim0 i
  | succ m' =>
    have htop : Submodule.span ℝ (Set.range e) = ⊤ :=
      (linearIndependent_of_isPseudoOrthonormalFrame he).span_eq_top_of_card_eq_finrank (by simp)
    have horth : ∀ b : Fin (m' + 1),
        signedInner ε (v - ∑ a : Fin (m' + 1), dualOneForm ε η e a v • e a) (e b) = 0 := fun b ↦ by
      rw [signedInner_sub_left]
      have hs := signedInner_sum_smul_frame he id Function.injective_id
        (fun a ↦ signedInner ε v (e a)) b
      simpa [dualOneForm_apply] using sub_eq_zero.mpr hs.symm
    refine sub_eq_zero.mp (eq_zero_of_forall_signedInner hε fun w ↦ ?_)
    have hw_mem : w ∈ Submodule.span ℝ (Set.range e) := by rw [htop]; trivial
    refine Submodule.span_induction ?_ (signedInner_zero_right ε _) ?_ ?_ hw_mem
    · rintro _ ⟨b, rfl⟩; exact horth b
    · intro x y _ _ hx hy; rw [signedInner_add_right, hx, hy, add_zero]
    · intro c x _ hx; rw [signedInner_smul_right, hx, mul_zero]

/-- Skew-symmetry condition `ω a b + ω b a = 0` for a Cartan connection matrix `ω`. -/
def IsSkewConnectionMatrix {m : ℕ} (ω : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ a b : Fin m, ω a b + ω b a = 0

/-- Definitional unfolding of `PseudoEuclidean.IsSkewConnectionMatrix`. -/
theorem isSkewConnectionMatrix_def {m : ℕ} (ω : Matrix (Fin m) (Fin m) ℝ) :
    IsSkewConnectionMatrix ω = (∀ a b : Fin m, ω a b + ω b a = 0) := rfl

/-- Equivalence unfolding `PseudoEuclidean.IsSkewConnectionMatrix`. -/
@[simp, grind =] theorem isSkewConnectionMatrix_iff {m : ℕ} {ω : Matrix (Fin m) (Fin m) ℝ} :
    IsSkewConnectionMatrix ω ↔ ∀ a b : Fin m, ω a b + ω b a = 0 := Iff.rfl

/-- Antisymmetry `ω b a = -ω a b` of a skew-symmetric Cartan connection matrix. -/
theorem IsSkewConnectionMatrix.apply_swap {m : ℕ} {ω : Matrix (Fin m) (Fin m) ℝ}
    (hω : IsSkewConnectionMatrix ω) (a b : Fin m) : ω b a = -ω a b :=
  eq_neg_of_add_eq_zero_right (hω a b)

/-- Diagonal entries `ω a a = 0` of a skew-symmetric Cartan connection matrix vanish. -/
theorem IsSkewConnectionMatrix.diag_eq_zero {m : ℕ} {ω : Matrix (Fin m) (Fin m) ℝ}
    (hω : IsSkewConnectionMatrix ω) (a : Fin m) : ω a a = 0 := by linarith [hω a a]

/-- Ambient covariant derivative vector `∇̃_X e_a = ∑ b, (η b * ω a b) • e b`. -/
def frameCovDerivVec {m : ℕ} (η : Fin m → ℝ) (e : Fin m → Fin m → ℝ)
    (ω : Matrix (Fin m) (Fin m) ℝ) (a : Fin m) : Fin m → ℝ :=
  ∑ b : Fin m, (η b * ω a b) • e b

/-- Definitional unfolding of `PseudoEuclidean.frameCovDerivVec`. -/
theorem frameCovDerivVec_def {m : ℕ} (η : Fin m → ℝ) (e : Fin m → Fin m → ℝ)
    (ω : Matrix (Fin m) (Fin m) ℝ) (a : Fin m) :
    frameCovDerivVec η e ω a = ∑ b : Fin m, (η b * ω a b) • e b := rfl

/-- Coordinate evaluation formula for `PseudoEuclidean.frameCovDerivVec`. -/
@[simp, grind =] theorem frameCovDerivVec_apply {m : ℕ} (η : Fin m → ℝ) (e : Fin m → Fin m → ℝ)
    (ω : Matrix (Fin m) (Fin m) ℝ) (a i : Fin m) :
    frameCovDerivVec η e ω a i = ∑ b : Fin m, η b * ω a b * e b i := by
  simp [frameCovDerivVec_def, Finset.sum_apply, smul_eq_mul]

/-- Pairing `∇̃_X e_a` against `e_c` recovers the Cartan connection entry `ω a c`. -/
theorem signedInner_frameCovDerivVec_right {m : ℕ} {ε η : Fin m → ℝ} {e : Fin m → Fin m → ℝ}
    (he : IsPseudoOrthonormalFrame ε η e) (ω : Matrix (Fin m) (Fin m) ℝ) (a c : Fin m) :
    signedInner ε (frameCovDerivVec η e ω a) (e c) = ω a c :=
  signedInner_sum_smul_frame he id Function.injective_id (fun b ↦ ω a b) c

/-- Metric compatibility `⟨∇̃_X e_a, e_c⟩_ε + ⟨e_a, ∇̃_X e_c⟩_ε = 0` for skew-symmetric `ω`. -/
theorem signedInner_frameCovDerivVec_add {m : ℕ} {ε η : Fin m → ℝ} {e : Fin m → Fin m → ℝ}
    (he : IsPseudoOrthonormalFrame ε η e) {ω : Matrix (Fin m) (Fin m) ℝ}
    (hω : IsSkewConnectionMatrix ω) (a c : Fin m) :
    signedInner ε (frameCovDerivVec η e ω a) (e c) +
      signedInner ε (e a) (frameCovDerivVec η e ω c) = 0 := by
  rw [signedInner_frameCovDerivVec_right he, signedInner_comm ε (e a),
    signedInner_frameCovDerivVec_right he]
  exact hω a c

/-- Equivalence between metric compatibility of `frameCovDerivVec` and skew-symmetry of `ω`. -/
theorem signedInner_frameCovDerivVec_add_iff_isSkewConnectionMatrix {m : ℕ} {ε η : Fin m → ℝ}
    {e : Fin m → Fin m → ℝ} (he : IsPseudoOrthonormalFrame ε η e) (ω : Matrix (Fin m) (Fin m) ℝ) :
    (∀ a c : Fin m, signedInner ε (frameCovDerivVec η e ω a) (e c) +
      signedInner ε (e a) (frameCovDerivVec η e ω c) = 0) ↔ IsSkewConnectionMatrix ω := by
  refine ⟨fun h a c ↦ ?_, fun hω a c ↦ signedInner_frameCovDerivVec_add he hω a c⟩
  have hac := h a c
  rwa [signedInner_frameCovDerivVec_right he, signedInner_comm ε (e a),
    signedInner_frameCovDerivVec_right he] at hac

/-- Positive non-vacuity witness for `PseudoEuclidean.IsPseudoOrthonormalFrame` in `E_2^4`. -/
theorem exists_isPseudoOrthonormalFrame :
    ∃ e : Fin 4 → Fin 4 → ℝ, IsPseudoOrthonormalFrame e42Sign e42Sign e :=
  ⟨fun i ↦ Pi.single i 1, isPseudoOrthonormalFrame_stdBasis isCausalSignVec_e42Sign⟩

/-- Negative non-tautology witness for `PseudoEuclidean.IsPseudoOrthonormalFrame` in `E_2^4`. -/
theorem exists_not_isPseudoOrthonormalFrame :
    ∃ e : Fin 4 → Fin 4 → ℝ, ¬ IsPseudoOrthonormalFrame e42Sign e42Sign e :=
  ⟨0, fun he ↦ by have h0 := he.signedInner_self 0; simp at h0⟩

/-- Positive non-vacuity witness for a nonzero `PseudoEuclidean.IsSkewConnectionMatrix`. -/
theorem exists_isSkewConnectionMatrix :
    ∃ ω : Matrix (Fin 2) (Fin 2) ℝ, ω ≠ 0 ∧ IsSkewConnectionMatrix ω :=
  ⟨Matrix.of ![![0, 1], ![-1, 0]],
    fun h ↦ by have h01 := congr_fun (congr_fun h 0) 1; norm_num at h01,
    fun a b ↦ by fin_cases a <;> fin_cases b <;> norm_num⟩

/-- Negative non-tautology witness for `PseudoEuclidean.IsSkewConnectionMatrix` on `Fin 2`. -/
theorem exists_not_isSkewConnectionMatrix :
    ∃ ω : Matrix (Fin 2) (Fin 2) ℝ, ¬ IsSkewConnectionMatrix ω :=
  ⟨1, fun h ↦ by have h00 := h 0 0; norm_num at h00⟩
end AdaptedFrame

section GaussWeingarten
/-- Induced tangential Levi-Civita connection vector along an adapted frame on `Fin (n + k)`. -/
def tangentConnectionVec {n k : ℕ} (η : Fin (n + k) → ℝ)
    (e : Fin (n + k) → Fin (n + k) → ℝ) (ωTan : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) : Fin (n + k) → ℝ :=
  ∑ j : Fin n, (η (Fin.castAdd k j) * ωTan i j) • e (Fin.castAdd k j)

/-- Definitional unfolding of `PseudoEuclidean.tangentConnectionVec`. -/
theorem tangentConnectionVec_def {n k : ℕ} (η : Fin (n + k) → ℝ)
    (e : Fin (n + k) → Fin (n + k) → ℝ) (ωTan : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    tangentConnectionVec η e ωTan i =
      ∑ j : Fin n, (η (Fin.castAdd k j) * ωTan i j) • e (Fin.castAdd k j) := rfl

/-- Coordinate evaluation formula for `PseudoEuclidean.tangentConnectionVec`. -/
@[simp, grind =] theorem tangentConnectionVec_apply {n k : ℕ} (η : Fin (n + k) → ℝ)
    (e : Fin (n + k) → Fin (n + k) → ℝ) (ωTan : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) (a : Fin (n + k)) :
    tangentConnectionVec η e ωTan i a =
      ∑ j : Fin n, η (Fin.castAdd k j) * ωTan i j * e (Fin.castAdd k j) a := by
  simp [tangentConnectionVec_def, Finset.sum_apply, smul_eq_mul]

/-- Normal-valued second fundamental form vector
`h(e_i, e_ℓ) = ∑ r : Fin k, (η (Fin.natAdd n r) * hCoeff i ℓ r) • e (Fin.natAdd n r)`. -/
def secondFFVec {n k : ℕ} (η : Fin (n + k) → ℝ) (e : Fin (n + k) → Fin (n + k) → ℝ)
    (hCoeff : Fin n → Fin n → Fin k → ℝ) (i ℓ : Fin n) : Fin (n + k) → ℝ :=
  ∑ r : Fin k, (η (Fin.natAdd n r) * hCoeff i ℓ r) • e (Fin.natAdd n r)

/-- Definitional unfolding of `PseudoEuclidean.secondFFVec`. -/
theorem secondFFVec_def {n k : ℕ} (η : Fin (n + k) → ℝ) (e : Fin (n + k) → Fin (n + k) → ℝ)
    (hCoeff : Fin n → Fin n → Fin k → ℝ) (i ℓ : Fin n) :
    secondFFVec η e hCoeff i ℓ =
      ∑ r : Fin k, (η (Fin.natAdd n r) * hCoeff i ℓ r) • e (Fin.natAdd n r) := rfl

/-- Coordinate evaluation formula for `PseudoEuclidean.secondFFVec`. -/
@[simp, grind =] theorem secondFFVec_apply {n k : ℕ} (η : Fin (n + k) → ℝ)
    (e : Fin (n + k) → Fin (n + k) → ℝ) (hCoeff : Fin n → Fin n → Fin k → ℝ)
    (i ℓ : Fin n) (a : Fin (n + k)) :
    secondFFVec η e hCoeff i ℓ a =
      ∑ r : Fin k, η (Fin.natAdd n r) * hCoeff i ℓ r * e (Fin.natAdd n r) a := by
  simp [secondFFVec_def, Finset.sum_apply, smul_eq_mul]

/-- Gauss decomposition vector `∇_{e_ℓ} e_i + h(e_i, e_ℓ)`. -/
def gaussFormulaVec {n k : ℕ} (η : Fin (n + k) → ℝ) (e : Fin (n + k) → Fin (n + k) → ℝ)
    (ωTan : Matrix (Fin n) (Fin n) ℝ) (hCoeff : Fin n → Fin n → Fin k → ℝ)
    (i ℓ : Fin n) : Fin (n + k) → ℝ :=
  tangentConnectionVec η e ωTan i + secondFFVec η e hCoeff i ℓ

/-- Definitional unfolding of `PseudoEuclidean.gaussFormulaVec`. -/
theorem gaussFormulaVec_def {n k : ℕ} (η : Fin (n + k) → ℝ)
    (e : Fin (n + k) → Fin (n + k) → ℝ) (ωTan : Matrix (Fin n) (Fin n) ℝ)
    (hCoeff : Fin n → Fin n → Fin k → ℝ) (i ℓ : Fin n) :
    gaussFormulaVec η e ωTan hCoeff i ℓ =
      tangentConnectionVec η e ωTan i + secondFFVec η e hCoeff i ℓ := rfl

/-- Coordinate evaluation formula for `PseudoEuclidean.gaussFormulaVec`. -/
@[simp, grind =] theorem gaussFormulaVec_apply {n k : ℕ} (η : Fin (n + k) → ℝ)
    (e : Fin (n + k) → Fin (n + k) → ℝ) (ωTan : Matrix (Fin n) (Fin n) ℝ)
    (hCoeff : Fin n → Fin n → Fin k → ℝ) (i ℓ : Fin n) (a : Fin (n + k)) :
    gaussFormulaVec η e ωTan hCoeff i ℓ a =
      tangentConnectionVec η e ωTan i a + secondFFVec η e hCoeff i ℓ a := rfl

/-- Weingarten shape-operator vector
`A_{e_r} e_ℓ = ∑ j : Fin n, (η (Fin.castAdd k j) * hCoeff j ℓ r) • e (Fin.castAdd k j)`. -/
def weingartenShapeVec {n k : ℕ} (η : Fin (n + k) → ℝ) (e : Fin (n + k) → Fin (n + k) → ℝ)
    (hCoeff : Fin n → Fin n → Fin k → ℝ) (r : Fin k) (ℓ : Fin n) : Fin (n + k) → ℝ :=
  ∑ j : Fin n, (η (Fin.castAdd k j) * hCoeff j ℓ r) • e (Fin.castAdd k j)

/-- Definitional unfolding of `PseudoEuclidean.weingartenShapeVec`. -/
theorem weingartenShapeVec_def {n k : ℕ} (η : Fin (n + k) → ℝ)
    (e : Fin (n + k) → Fin (n + k) → ℝ) (hCoeff : Fin n → Fin n → Fin k → ℝ)
    (r : Fin k) (ℓ : Fin n) :
    weingartenShapeVec η e hCoeff r ℓ =
      ∑ j : Fin n, (η (Fin.castAdd k j) * hCoeff j ℓ r) • e (Fin.castAdd k j) := rfl

/-- Coordinate evaluation formula for `PseudoEuclidean.weingartenShapeVec`. -/
@[simp, grind =] theorem weingartenShapeVec_apply {n k : ℕ} (η : Fin (n + k) → ℝ)
    (e : Fin (n + k) → Fin (n + k) → ℝ) (hCoeff : Fin n → Fin n → Fin k → ℝ)
    (r : Fin k) (ℓ : Fin n) (a : Fin (n + k)) :
    weingartenShapeVec η e hCoeff r ℓ a =
      ∑ j : Fin n, η (Fin.castAdd k j) * hCoeff j ℓ r * e (Fin.castAdd k j) a := by
  simp [weingartenShapeVec_def, Finset.sum_apply, smul_eq_mul]

/-- Signed normal connection vector
`D_{e_ℓ} e_r = ∑ t : Fin k, (η (Fin.natAdd n t) * ωNorm r t) • e (Fin.natAdd n t)`. -/
def normalConnectionVec {n k : ℕ} (η : Fin (n + k) → ℝ) (e : Fin (n + k) → Fin (n + k) → ℝ)
    (ωNorm : Matrix (Fin k) (Fin k) ℝ) (r : Fin k) : Fin (n + k) → ℝ :=
  ∑ t : Fin k, (η (Fin.natAdd n t) * ωNorm r t) • e (Fin.natAdd n t)

/-- Definitional unfolding of `PseudoEuclidean.normalConnectionVec`. -/
theorem normalConnectionVec_def {n k : ℕ} (η : Fin (n + k) → ℝ)
    (e : Fin (n + k) → Fin (n + k) → ℝ) (ωNorm : Matrix (Fin k) (Fin k) ℝ) (r : Fin k) :
    normalConnectionVec η e ωNorm r =
      ∑ t : Fin k, (η (Fin.natAdd n t) * ωNorm r t) • e (Fin.natAdd n t) := rfl

/-- Coordinate evaluation formula for `PseudoEuclidean.normalConnectionVec`. -/
@[simp, grind =] theorem normalConnectionVec_apply {n k : ℕ} (η : Fin (n + k) → ℝ)
    (e : Fin (n + k) → Fin (n + k) → ℝ) (ωNorm : Matrix (Fin k) (Fin k) ℝ)
    (r : Fin k) (a : Fin (n + k)) :
    normalConnectionVec η e ωNorm r a =
      ∑ t : Fin k, η (Fin.natAdd n t) * ωNorm r t * e (Fin.natAdd n t) a := by
  simp [normalConnectionVec_def, Finset.sum_apply, smul_eq_mul]

/-- Unweighted normal connection expression `∑ t : Fin k, ωNorm r t • e (Fin.natAdd n t)`. -/
def normalConnectionVecUnsigned {n k : ℕ} (e : Fin (n + k) → Fin (n + k) → ℝ)
    (ωNorm : Matrix (Fin k) (Fin k) ℝ) (r : Fin k) : Fin (n + k) → ℝ :=
  ∑ t : Fin k, ωNorm r t • e (Fin.natAdd n t)

/-- Definitional unfolding of `PseudoEuclidean.normalConnectionVecUnsigned`. -/
theorem normalConnectionVecUnsigned_def {n k : ℕ} (e : Fin (n + k) → Fin (n + k) → ℝ)
    (ωNorm : Matrix (Fin k) (Fin k) ℝ) (r : Fin k) :
    normalConnectionVecUnsigned e ωNorm r = ∑ t : Fin k, ωNorm r t • e (Fin.natAdd n t) := rfl

/-- Coordinate evaluation formula for `PseudoEuclidean.normalConnectionVecUnsigned`. -/
@[simp, grind =] theorem normalConnectionVecUnsigned_apply {n k : ℕ}
    (e : Fin (n + k) → Fin (n + k) → ℝ) (ωNorm : Matrix (Fin k) (Fin k) ℝ)
    (r : Fin k) (a : Fin (n + k)) :
    normalConnectionVecUnsigned e ωNorm r a =
      ∑ t : Fin k, ωNorm r t * e (Fin.natAdd n t) a := by
  simp [normalConnectionVecUnsigned_def, Finset.sum_apply, smul_eq_mul]

/-- Weingarten decomposition vector `-A_{e_r} e_ℓ + D_{e_ℓ} e_r`. -/
def weingartenFormulaVec {n k : ℕ} (η : Fin (n + k) → ℝ) (e : Fin (n + k) → Fin (n + k) → ℝ)
    (hCoeff : Fin n → Fin n → Fin k → ℝ) (ωNorm : Matrix (Fin k) (Fin k) ℝ)
    (r : Fin k) (ℓ : Fin n) : Fin (n + k) → ℝ :=
  -weingartenShapeVec η e hCoeff r ℓ + normalConnectionVec η e ωNorm r

/-- Definitional unfolding of `PseudoEuclidean.weingartenFormulaVec`. -/
theorem weingartenFormulaVec_def {n k : ℕ} (η : Fin (n + k) → ℝ)
    (e : Fin (n + k) → Fin (n + k) → ℝ) (hCoeff : Fin n → Fin n → Fin k → ℝ)
    (ωNorm : Matrix (Fin k) (Fin k) ℝ) (r : Fin k) (ℓ : Fin n) :
    weingartenFormulaVec η e hCoeff ωNorm r ℓ =
      -weingartenShapeVec η e hCoeff r ℓ + normalConnectionVec η e ωNorm r := rfl

/-- Coordinate evaluation formula for `PseudoEuclidean.weingartenFormulaVec`. -/
@[simp, grind =] theorem weingartenFormulaVec_apply {n k : ℕ} (η : Fin (n + k) → ℝ)
    (e : Fin (n + k) → Fin (n + k) → ℝ) (hCoeff : Fin n → Fin n → Fin k → ℝ)
    (ωNorm : Matrix (Fin k) (Fin k) ℝ) (r : Fin k) (ℓ : Fin n) (a : Fin (n + k)) :
    weingartenFormulaVec η e hCoeff ωNorm r ℓ a =
      -weingartenShapeVec η e hCoeff r ℓ a + normalConnectionVec η e ωNorm r a := rfl

/-- Gauss formula: the ambient covariant derivative of a tangent frame vector `e (Fin.castAdd k i)`
splits into `tangentConnectionVec + secondFFVec`. -/
theorem frameCovDerivVec_castAdd_eq_gaussFormulaVec {n k : ℕ} (η : Fin (n + k) → ℝ)
    (e : Fin (n + k) → Fin (n + k) → ℝ) (ω : Fin n → Matrix (Fin (n + k)) (Fin (n + k)) ℝ)
    (i ℓ : Fin n) :
    frameCovDerivVec η e (ω ℓ) (Fin.castAdd k i) =
      gaussFormulaVec η e
        (Matrix.of fun p q ↦ ω ℓ (Fin.castAdd k p) (Fin.castAdd k q))
        (fun p q r ↦ ω q (Fin.castAdd k p) (Fin.natAdd n r)) i ℓ := by
  rw [frameCovDerivVec_def, Fin.sum_univ_add, gaussFormulaVec_def, tangentConnectionVec_def,
    secondFFVec_def]; rfl

/-- Weingarten formula: when `ω ℓ` is skew-symmetric, the ambient covariant derivative of a normal
frame vector `e (Fin.natAdd n r)` equals `-A_{e_r} e_ℓ + D_{e_ℓ} e_r`. -/
theorem frameCovDerivVec_natAdd_eq_weingartenFormulaVec {n k : ℕ} (η : Fin (n + k) → ℝ)
    (e : Fin (n + k) → Fin (n + k) → ℝ) {ω : Fin n → Matrix (Fin (n + k)) (Fin (n + k)) ℝ}
    {ℓ : Fin n} (hω : IsSkewConnectionMatrix (ω ℓ)) (r : Fin k) :
    frameCovDerivVec η e (ω ℓ) (Fin.natAdd n r) =
      weingartenFormulaVec η e
        (fun p q s ↦ ω q (Fin.castAdd k p) (Fin.natAdd n s))
        (Matrix.of fun s t ↦ ω ℓ (Fin.natAdd n s) (Fin.natAdd n t)) r ℓ := by
  rw [frameCovDerivVec_def, Fin.sum_univ_add, weingartenFormulaVec_def, weingartenShapeVec_def,
    normalConnectionVec_def, ← Finset.sum_neg_distrib]
  exact congrArg (· + _) (Finset.sum_congr rfl fun j _ ↦ by
    rw [hω.apply_swap (Fin.castAdd k j) (Fin.natAdd n r), mul_neg, neg_smul])

/-- Pairing `h(e_i, e_ℓ)` against a normal frame vector `e_r` recovers `hCoeff i ℓ r`. -/
theorem signedInner_secondFFVec_normal {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {e : Fin (n + k) → Fin (n + k) → ℝ} (he : IsPseudoOrthonormalFrame ε η e)
    (hCoeff : Fin n → Fin n → Fin k → ℝ) (i ℓ : Fin n) (r : Fin k) :
    signedInner ε (secondFFVec η e hCoeff i ℓ) (e (Fin.natAdd n r)) = hCoeff i ℓ r :=
  signedInner_sum_smul_frame he (Fin.natAdd n) (Fin.natAdd_injective k n) (hCoeff i ℓ) r

/-- The second fundamental form vector `h(e_i, e_ℓ)` is orthogonal to every tangent frame vector. -/
theorem signedInner_secondFFVec_tangent {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {e : Fin (n + k) → Fin (n + k) → ℝ} (he : IsPseudoOrthonormalFrame ε η e)
    (hCoeff : Fin n → Fin n → Fin k → ℝ) (i ℓ j : Fin n) :
    signedInner ε (secondFFVec η e hCoeff i ℓ) (e (Fin.castAdd k j)) = 0 := by
  rw [secondFFVec_def, signedInner_sum_left]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hne : Fin.natAdd n r ≠ Fin.castAdd k j := fun heq ↦ by
    have hval := congr_arg Fin.val heq; simp only [Fin.val_natAdd, Fin.val_castAdd] at hval; omega
  rw [signedInner_smul_left, he.signedInner_of_ne hne, mul_zero]

/-- Pairing `A_{e_r} e_ℓ` against a tangent frame vector `e_i` recovers `hCoeff i ℓ r`. -/
theorem signedInner_weingartenShapeVec_tangent {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {e : Fin (n + k) → Fin (n + k) → ℝ} (he : IsPseudoOrthonormalFrame ε η e)
    (hCoeff : Fin n → Fin n → Fin k → ℝ) (r : Fin k) (ℓ i : Fin n) :
    signedInner ε (weingartenShapeVec η e hCoeff r ℓ) (e (Fin.castAdd k i)) = hCoeff i ℓ r :=
  signedInner_sum_smul_frame he (Fin.castAdd k) (Fin.castAdd_injective n k)
    (fun j ↦ hCoeff j ℓ r) i

/-- Weingarten--second-fundamental-form duality:
`⟨A_{e_r} e_ℓ, e_i⟩_ε = ⟨h(e_i, e_ℓ), e_r⟩_ε`. -/
theorem signedInner_weingartenShapeVec_eq_signedInner_secondFFVec {n k : ℕ}
    {ε η : Fin (n + k) → ℝ} {e : Fin (n + k) → Fin (n + k) → ℝ}
    (he : IsPseudoOrthonormalFrame ε η e) (hCoeff : Fin n → Fin n → Fin k → ℝ)
    (r : Fin k) (i ℓ : Fin n) :
    signedInner ε (weingartenShapeVec η e hCoeff r ℓ) (e (Fin.castAdd k i)) =
      signedInner ε (secondFFVec η e hCoeff i ℓ) (e (Fin.natAdd n r)) := by
  rw [signedInner_weingartenShapeVec_tangent he, signedInner_secondFFVec_normal he]

/-- Symmetry of a second fundamental form coefficient array `hCoeff i j r = hCoeff j i r`. -/
def IsSymmetricSecondFF {n k : ℕ} (hCoeff : Fin n → Fin n → Fin k → ℝ) : Prop :=
  ∀ i j : Fin n, ∀ r : Fin k, hCoeff i j r = hCoeff j i r

/-- Definitional unfolding of `PseudoEuclidean.IsSymmetricSecondFF`. -/
theorem isSymmetricSecondFF_def {n k : ℕ} (hCoeff : Fin n → Fin n → Fin k → ℝ) :
    IsSymmetricSecondFF hCoeff = (∀ i j : Fin n, ∀ r : Fin k, hCoeff i j r = hCoeff j i r) := rfl

/-- Equivalence unfolding `PseudoEuclidean.IsSymmetricSecondFF`. -/
@[simp, grind =] theorem isSymmetricSecondFF_iff {n k : ℕ} {hCoeff : Fin n → Fin n → Fin k → ℝ} :
    IsSymmetricSecondFF hCoeff ↔ ∀ i j : Fin n, ∀ r : Fin k, hCoeff i j r = hCoeff j i r := Iff.rfl

/-- Symmetry of the vector-valued second fundamental form `h(e_i, e_j) = h(e_j, e_i)` is equivalent
to symmetry of its coefficient array `hCoeff`. -/
theorem secondFFVec_comm_iff_isSymmetricSecondFF {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {e : Fin (n + k) → Fin (n + k) → ℝ} (he : IsPseudoOrthonormalFrame ε η e)
    (hCoeff : Fin n → Fin n → Fin k → ℝ) :
    (∀ i j : Fin n, secondFFVec η e hCoeff i j = secondFFVec η e hCoeff j i) ↔
      IsSymmetricSecondFF hCoeff := by
  refine ⟨fun h i j r ↦ ?_, fun hsym i j ↦ ?_⟩
  · have hij := congr_arg (fun v ↦ signedInner ε v (e (Fin.natAdd n r))) (h i j)
    rwa [signedInner_secondFFVec_normal he, signedInner_secondFFVec_normal he] at hij
  · simp only [secondFFVec_def]; exact Finset.sum_congr rfl fun r _ ↦ by rw [hsym i j r]

/-- Self-adjointness `⟨A_{e_r} e_ℓ, e_i⟩_ε = ⟨e_ℓ, A_{e_r} e_i⟩_ε` of the Weingarten shape operator
for a symmetric second fundamental form. -/
theorem signedInner_weingartenShapeVec_selfAdjoint {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {e : Fin (n + k) → Fin (n + k) → ℝ} (he : IsPseudoOrthonormalFrame ε η e)
    {hCoeff : Fin n → Fin n → Fin k → ℝ} (hsym : IsSymmetricSecondFF hCoeff)
    (r : Fin k) (i ℓ : Fin n) :
    signedInner ε (weingartenShapeVec η e hCoeff r ℓ) (e (Fin.castAdd k i)) =
      signedInner ε (e (Fin.castAdd k ℓ)) (weingartenShapeVec η e hCoeff r i) := by
  rw [signedInner_weingartenShapeVec_tangent he, signedInner_comm ε (e (Fin.castAdd k ℓ)),
    signedInner_weingartenShapeVec_tangent he, hsym i ℓ r]

/-- Total geodesicity of a second fundamental form coefficient array `hCoeff i j r = 0`. -/
def IsTotallyGeodesicSecondFF {n k : ℕ} (hCoeff : Fin n → Fin n → Fin k → ℝ) : Prop :=
  ∀ i j : Fin n, ∀ r : Fin k, hCoeff i j r = 0

/-- Definitional unfolding of `PseudoEuclidean.IsTotallyGeodesicSecondFF`. -/
theorem isTotallyGeodesicSecondFF_def {n k : ℕ} (hCoeff : Fin n → Fin n → Fin k → ℝ) :
    IsTotallyGeodesicSecondFF hCoeff = (∀ i j : Fin n, ∀ r : Fin k, hCoeff i j r = 0) := rfl

/-- Equivalence unfolding `PseudoEuclidean.IsTotallyGeodesicSecondFF`. -/
@[simp, grind =] theorem isTotallyGeodesicSecondFF_iff {n k : ℕ}
    {hCoeff : Fin n → Fin n → Fin k → ℝ} :
    IsTotallyGeodesicSecondFF hCoeff ↔ ∀ i j : Fin n, ∀ r : Fin k, hCoeff i j r = 0 := Iff.rfl

/-- Vanishing of the vector-valued second fundamental form `h(e_i, e_j) = 0` for all `i, j` is
equivalent to total geodesicity of its coefficient array `hCoeff`. -/
theorem secondFFVec_eq_zero_iff_isTotallyGeodesicSecondFF {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {e : Fin (n + k) → Fin (n + k) → ℝ} (he : IsPseudoOrthonormalFrame ε η e)
    (hCoeff : Fin n → Fin n → Fin k → ℝ) :
    (∀ i j : Fin n, secondFFVec η e hCoeff i j = 0) ↔ IsTotallyGeodesicSecondFF hCoeff := by
  refine ⟨fun h i j r ↦ ?_, fun h0 i j ↦ by simp [secondFFVec_def, h0 i j]⟩
  have hij := congr_arg (fun v ↦ signedInner ε v (e (Fin.natAdd n r))) (h i j)
  rwa [signedInner_secondFFVec_normal he, signedInner_zero_left] at hij

/-- Metric compatibility of the signed normal connection `D` on the normal bundle. -/
theorem signedInner_normalConnectionVec_add {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {e : Fin (n + k) → Fin (n + k) → ℝ} (he : IsPseudoOrthonormalFrame ε η e)
    {ωNorm : Matrix (Fin k) (Fin k) ℝ} (hω : IsSkewConnectionMatrix ωNorm) (r t : Fin k) :
    signedInner ε (normalConnectionVec η e ωNorm r) (e (Fin.natAdd n t)) +
      signedInner ε (e (Fin.natAdd n r)) (normalConnectionVec η e ωNorm t) = 0 := by
  have eval_n : ∀ p q : Fin k,
      signedInner ε (normalConnectionVec η e ωNorm p) (e (Fin.natAdd n q)) = ωNorm p q :=
    fun p q ↦ signedInner_sum_smul_frame he (Fin.natAdd n) (Fin.natAdd_injective k n) (ωNorm p) q
  rw [eval_n r t, signedInner_comm ε (e (Fin.natAdd n r)), eval_n t r]
  exact hω r t

/-- Coincidence of signed and unweighted normal connections when all normal directions are
spacelike (`η (Fin.natAdd n t) = 1`). -/
theorem normalConnectionVec_eq_unsigned_of_spacelike {n k : ℕ} {η : Fin (n + k) → ℝ}
    (hη : ∀ t : Fin k, η (Fin.natAdd n t) = 1) (e : Fin (n + k) → Fin (n + k) → ℝ)
    (ωNorm : Matrix (Fin k) (Fin k) ℝ) (r : Fin k) :
    normalConnectionVec η e ωNorm r = normalConnectionVecUnsigned e ωNorm r := by
  simp [normalConnectionVec_def, normalConnectionVecUnsigned_def, hη]

/-- Separation of signed and unweighted normal connections in neutral `4`-space `E_2^4`. -/
theorem exists_normalConnectionVec_ne_unsigned :
    ∃ ωNorm : Matrix (Fin 2) (Fin 2) ℝ, IsSkewConnectionMatrix ωNorm ∧
      normalConnectionVec (n := 2) (k := 2) e42Sign (fun i ↦ Pi.single i 1) ωNorm 0 ≠
        normalConnectionVecUnsigned (n := 2) (k := 2) (fun i ↦ Pi.single i 1) ωNorm 0 := by
  refine ⟨Matrix.of ![![0, 1], ![-1, 0]], fun a b ↦ by fin_cases a <;> fin_cases b <;> norm_num,
    fun h ↦ ?_⟩
  have h3 := congr_fun h 3
  simp [normalConnectionVec_apply, normalConnectionVecUnsigned_apply, Fin.sum_univ_two,
    Fin.natAdd] at h3
  norm_num at h3

/-- Non-totally-geodesic witness for `PseudoEuclidean.IsSymmetricSecondFF`. -/
theorem exists_isSymmetricSecondFF_not_totallyGeodesic :
    ∃ hCoeff : Fin 2 → Fin 2 → Fin 2 → ℝ,
      IsSymmetricSecondFF hCoeff ∧ ¬ IsTotallyGeodesicSecondFF hCoeff :=
  ⟨fun _ _ _ ↦ 1, fun _ _ _ ↦ rfl, fun h ↦ by have h0 := h 0 0 0; norm_num at h0⟩

/-- Negative non-tautology witness for `PseudoEuclidean.IsSymmetricSecondFF`. -/
theorem exists_not_isSymmetricSecondFF :
    ∃ hCoeff : Fin 2 → Fin 2 → Fin 2 → ℝ, ¬ IsSymmetricSecondFF hCoeff :=
  ⟨fun i j _ ↦ if i < j then 1 else 0, fun h ↦ by have h01 := h 0 1 0; norm_num at h01⟩

/-- Positive non-vacuity witness for `PseudoEuclidean.IsTotallyGeodesicSecondFF`. -/
theorem exists_isTotallyGeodesicSecondFF :
    ∃ hCoeff : Fin 2 → Fin 2 → Fin 2 → ℝ, IsTotallyGeodesicSecondFF hCoeff :=
  ⟨fun _ _ _ ↦ 0, fun _ _ _ ↦ rfl⟩
end GaussWeingarten

section CodazziGauss
/-- Van der Waerden--Bortolotti covariant derivative
`(∇̄_X h)(Y, Z) = D_X(h(Y, Z)) - h(∇_X Y, Z) - h(Y, ∇_X Z)` of a second fundamental form `h`. -/
def covDerivSecondFF {V N : Type*} [AddCommGroup N] (nabla : V → V → V) (normConn : V → N → N)
    (h : V → V → N) (x y z : V) : N :=
  normConn x (h y z) - h (nabla x y) z - h y (nabla x z)

/-- Evaluation formula for `PseudoEuclidean.covDerivSecondFF`. -/
@[simp, grind =] theorem covDerivSecondFF_apply {V N : Type*} [AddCommGroup N] (nabla : V → V → V)
    (normConn : V → N → N) (h : V → V → N) (x y z : V) :
    covDerivSecondFF nabla normConn h x y z =
      normConn x (h y z) - h (nabla x y) z - h y (nabla x z) := rfl

/-- Codazzi equation `(∇̄_X h)(Y, Z) = (∇̄_Y h)(X, Z)` for all tangent vectors `X, Y, Z`. -/
def SatisfiesCodazziEq {V N : Type*} [AddCommGroup N] (nabla : V → V → V) (normConn : V → N → N)
    (h : V → V → N) : Prop :=
  ∀ x y z : V, covDerivSecondFF nabla normConn h x y z = covDerivSecondFF nabla normConn h y x z

/-- Definitional unfolding of `PseudoEuclidean.SatisfiesCodazziEq`. -/
theorem satisfiesCodazziEq_def {V N : Type*} [AddCommGroup N] (nabla : V → V → V)
    (normConn : V → N → N) (h : V → V → N) :
    SatisfiesCodazziEq nabla normConn h =
      (∀ x y z : V, covDerivSecondFF nabla normConn h x y z =
        covDerivSecondFF nabla normConn h y x z) := rfl

/-- Equivalence unfolding `PseudoEuclidean.SatisfiesCodazziEq`. -/
@[simp, grind =] theorem satisfiesCodazziEq_iff {V N : Type*} [AddCommGroup N]
    {nabla : V → V → V} {normConn : V → N → N} {h : V → V → N} :
    SatisfiesCodazziEq nabla normConn h ↔
      ∀ x y z : V, covDerivSecondFF nabla normConn h x y z =
        covDerivSecondFF nabla normConn h y x z := Iff.rfl

/-- Riemann curvature tensor `R(X, Y)Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_{[X, Y]} Z`. -/
def curvatureTensor {V : Type*} [AddCommGroup V] (nabla lieBracket : V → V → V) (x y z : V) : V :=
  nabla x (nabla y z) - nabla y (nabla x z) - nabla (lieBracket x y) z

/-- Evaluation formula for `PseudoEuclidean.curvatureTensor`. -/
@[simp, grind =] theorem curvatureTensor_apply {V : Type*} [AddCommGroup V]
    (nabla lieBracket : V → V → V) (x y z : V) :
    curvatureTensor nabla lieBracket x y z =
      nabla x (nabla y z) - nabla y (nabla x z) - nabla (lieBracket x y) z := rfl

/-- Skew-symmetry `R(Y, X)Z = -R(X, Y)Z` when `[Y, X] = -[X, Y]` and `∇_{-W} Z = -∇_W Z`. -/
theorem curvatureTensor_swap {V : Type*} [AddCommGroup V] {nabla lieBracket : V → V → V}
    (hneg : ∀ w z : V, nabla (-w) z = -nabla w z)
    (hlie : ∀ x y : V, lieBracket y x = -lieBracket x y) (x y z : V) :
    curvatureTensor nabla lieBracket y x z = -curvatureTensor nabla lieBracket x y z := by
  rw [curvatureTensor_apply, curvatureTensor_apply, hlie x y, hneg]; abel

/-- Diagonal vanishing `R(X, X)Z = 0` when `[X, X] = 0` and `∇_0 Z = 0`. -/
theorem curvatureTensor_self {V : Type*} [AddCommGroup V] {nabla lieBracket : V → V → V}
    (hzero : ∀ z : V, nabla 0 z = 0) (hlie : ∀ x : V, lieBracket x x = 0) (x z : V) :
    curvatureTensor nabla lieBracket x x z = 0 := by
  rw [curvatureTensor_apply, hlie x, hzero z, sub_self, sub_zero]

/-- Gauss equation `⟨R(X, Y)Z, W⟩_V = ⟨h(X, W), h(Y, Z)⟩_N - ⟨h(X, Z), h(Y, W)⟩_N`. -/
def SatisfiesGaussEq {V N : Type*} (innerV : V → V → ℝ) (innerN : N → N → ℝ)
    (curv : V → V → V → V) (h : V → V → N) : Prop :=
  ∀ x y z w : V, innerV (curv x y z) w = innerN (h x w) (h y z) - innerN (h x z) (h y w)

/-- Definitional unfolding of `PseudoEuclidean.SatisfiesGaussEq`. -/
theorem satisfiesGaussEq_def {V N : Type*} (innerV : V → V → ℝ) (innerN : N → N → ℝ)
    (curv : V → V → V → V) (h : V → V → N) :
    SatisfiesGaussEq innerV innerN curv h =
      (∀ x y z w : V,
        innerV (curv x y z) w = innerN (h x w) (h y z) - innerN (h x z) (h y w)) := rfl

/-- Equivalence unfolding `PseudoEuclidean.SatisfiesGaussEq`. -/
@[simp, grind =] theorem satisfiesGaussEq_iff {V N : Type*} {innerV : V → V → ℝ}
    {innerN : N → N → ℝ} {curv : V → V → V → V} {h : V → V → N} :
    SatisfiesGaussEq innerV innerN curv h ↔
      ∀ x y z w : V,
        innerV (curv x y z) w = innerN (h x w) (h y z) - innerN (h x z) (h y w) := Iff.rfl

/-- Surface Gaussian curvature `K = η₁ * η₂ * ⟨R(e₁, e₂)e₂, e₁⟩_V`. -/
def surfaceGaussianCurvature {V : Type*} (innerV : V → V → ℝ) (curv : V → V → V → V)
    (η₁ η₂ : ℝ) (e₁ e₂ : V) : ℝ :=
  η₁ * η₂ * innerV (curv e₁ e₂ e₂) e₁

/-- Evaluation formula for `PseudoEuclidean.surfaceGaussianCurvature`. -/
@[simp, grind =] theorem surfaceGaussianCurvature_apply {V : Type*} (innerV : V → V → ℝ)
    (curv : V → V → V → V) (η₁ η₂ : ℝ) (e₁ e₂ : V) :
    surfaceGaussianCurvature innerV curv η₁ η₂ e₁ e₂ = η₁ * η₂ * innerV (curv e₁ e₂ e₂) e₁ := rfl

/-- Gauss equation formula `K = η₁ * η₂ * (⟨h(e₁, e₁), h(e₂, e₂)⟩_N - ⟨h(e₁, e₂), h(e₁, e₂)⟩_N)`
for surface Gaussian curvature when `h(e₁, e₂) = h(e₂, e₁)`. -/
theorem surfaceGaussianCurvature_eq_of_gauss {V N : Type*} {innerV : V → V → ℝ}
    {innerN : N → N → ℝ} {curv : V → V → V → V} {h : V → V → N}
    (hgauss : SatisfiesGaussEq innerV innerN curv h) (η₁ η₂ : ℝ) {e₁ e₂ : V}
    (hsym : h e₁ e₂ = h e₂ e₁) :
    surfaceGaussianCurvature innerV curv η₁ η₂ e₁ e₂ =
      η₁ * η₂ * (innerN (h e₁ e₁) (h e₂ e₂) - innerN (h e₁ e₂) (h e₁ e₂)) := by
  rw [surfaceGaussianCurvature_apply, hgauss e₁ e₂ e₂ e₁, ← hsym]

/-- Coordinate formula for the Gaussian curvature of a surface (`n = 2`) in `(ℝ^{2+k}, ⟨·, ·⟩_ε)`
in an adapted pseudo-orthonormal frame with symmetric second fundamental form `hCoeff`. -/
theorem surfaceGaussianCurvature_secondFFVec_fin2 {k : ℕ} {ε η : Fin (2 + k) → ℝ}
    {e : Fin (2 + k) → Fin (2 + k) → ℝ} (he : IsPseudoOrthonormalFrame ε η e)
    {curv : (Fin (2 + k) → ℝ) → (Fin (2 + k) → ℝ) → (Fin (2 + k) → ℝ) → Fin (2 + k) → ℝ}
    {h : (Fin (2 + k) → ℝ) → (Fin (2 + k) → ℝ) → Fin (2 + k) → ℝ}
    (hgauss : SatisfiesGaussEq (signedInner ε) (signedInner ε) curv h)
    {hCoeff : Fin 2 → Fin 2 → Fin k → ℝ} (hsym : IsSymmetricSecondFF hCoeff)
    (hh : ∀ i j : Fin 2, h (e (Fin.castAdd k i)) (e (Fin.castAdd k j)) =
      secondFFVec η e hCoeff i j) :
    surfaceGaussianCurvature (signedInner ε) curv
      (η (Fin.castAdd k 0)) (η (Fin.castAdd k 1))
      (e (Fin.castAdd k 0)) (e (Fin.castAdd k 1)) =
      η (Fin.castAdd k 0) * η (Fin.castAdd k 1) *
        ∑ r : Fin k, η (Fin.natAdd 2 r) * (hCoeff 0 0 r * hCoeff 1 1 r - hCoeff 0 1 r ^ 2) := by
  have h12 : h (e (Fin.castAdd k 0)) (e (Fin.castAdd k 1)) =
      h (e (Fin.castAdd k 1)) (e (Fin.castAdd k 0)) := by
    rw [hh 0 1, hh 1 0]
    exact (secondFFVec_comm_iff_isSymmetricSecondFF he hCoeff).mpr hsym 0 1
  rw [surfaceGaussianCurvature_eq_of_gauss hgauss _ _ h12, hh 0 0, hh 1 1, hh 0 1]
  have pair_ff : ∀ i j p q : Fin 2,
      signedInner ε (secondFFVec η e hCoeff i j) (secondFFVec η e hCoeff p q) =
        ∑ r : Fin k, η (Fin.natAdd 2 r) * (hCoeff i j r * hCoeff p q r) := fun i j p q ↦ by
    rw [secondFFVec_def η e hCoeff p q, signedInner_sum_right]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [signedInner_smul_right, signedInner_secondFFVec_normal he]; ring
  rw [pair_ff 0 0 1 1, pair_ff 0 1 0 1, ← Finset.sum_sub_distrib]
  exact congr_arg _ (Finset.sum_congr rfl fun r _ ↦ by ring)

/-- Positive non-vacuity witness for `PseudoEuclidean.SatisfiesCodazziEq` on `ℝ^2` with `h ≠ 0`. -/
theorem exists_satisfiesCodazziEq :
    ∃ (nabla normConn h : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin 2 → ℝ),
      h ≠ 0 ∧ SatisfiesCodazziEq nabla normConn h := by
  refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun x y ↦ ![x 0 * y 0, 0], fun h0 ↦ ?_, fun _ _ _ ↦ by simp⟩
  have h1 := congr_fun (congr_fun (congr_fun h0 ![1, 0]) ![1, 0]) 0; norm_num at h1

/-- Negative non-tautology witness for `PseudoEuclidean.SatisfiesCodazziEq` on `ℝ^2`. -/
theorem exists_not_satisfiesCodazziEq :
    ∃ (nabla normConn h : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin 2 → ℝ),
      ¬ SatisfiesCodazziEq nabla normConn h :=
  ⟨fun _ _ ↦ 0, fun x n ↦ x 0 • n, fun _ z ↦ z, fun hcod ↦ by
    have h1 := congr_fun (hcod ![1, 0] ![0, 1] ![1, 0]) 0; norm_num [covDerivSecondFF_apply] at h1⟩

/-- Positive non-vacuity witness for `PseudoEuclidean.SatisfiesGaussEq` on `ℝ^2` with `curv ≠ 0`. -/
theorem exists_satisfiesGaussEq :
    ∃ (curv : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin 2 → ℝ)
      (h : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin 2 → ℝ),
      curv ≠ 0 ∧
        SatisfiesGaussEq (signedInner (fun _ ↦ 1)) (signedInner (fun _ ↦ 1)) curv h := by
  let B := signedInner (fun _ : Fin 2 ↦ (1 : ℝ))
  refine ⟨fun x y z ↦ B y z • x - B x z • y, fun x y ↦ ![x 0 * y 0 + x 1 * y 1, 0], ?_, ?_⟩
  · intro hc
    have h1 := congr_fun (congr_fun (congr_fun (congr_fun hc ![1, 0]) ![0, 1]) ![0, 1]) 0
    simp [B, Fin.sum_univ_two] at h1
  · intro x y z w; simp [B, Fin.sum_univ_two]; ring

/-- Negative non-tautology witness for `PseudoEuclidean.SatisfiesGaussEq` on `ℝ^2`. -/
theorem exists_not_satisfiesGaussEq :
    ∃ (curv : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin 2 → ℝ)
      (h : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin 2 → ℝ),
      ¬ SatisfiesGaussEq (signedInner (fun _ ↦ 1)) (signedInner (fun _ ↦ 1)) curv h :=
  ⟨fun _ _ _ ↦ ![1, 0], fun _ _ ↦ 0, fun hg ↦ by
    have h1 := hg 0 0 0 ![1, 0]; simp [Fin.sum_univ_two] at h1⟩
end CodazziGauss

section LaplaceBeltrami
/-- Intrinsic pseudo-Riemannian Laplace--Beltrami operator
`Δ_η f = -∑ i : Fin n, η i • (∇̃_{e_i} ∇̃_{e_i} f - ∇̃_{∇_{e_i} e_i} f)`. -/
def pseudoLaplacian {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]
    (η : Fin n → ℝ) (d2 dConn : Fin n → W) : W :=
  -∑ i : Fin n, η i • (d2 i - dConn i)

/-- Evaluation formula for `PseudoEuclidean.pseudoLaplacian`. -/
@[simp, grind =] theorem pseudoLaplacian_apply {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]
    (η : Fin n → ℝ) (d2 dConn : Fin n → W) :
    pseudoLaplacian η d2 dConn = -∑ i : Fin n, η i • (d2 i - dConn i) := rfl

/-- Two-dimensional surface Laplace--Beltrami expression
`-(η₁ • (d2₁ - dConn₁) + η₂ • (d2₂ - dConn₂))`. -/
def surfacePseudoLaplacian {W : Type*} [AddCommGroup W] [Module ℝ W]
    (η₁ η₂ : ℝ) (d2₁ dConn₁ d2₂ dConn₂ : W) : W :=
  -(η₁ • (d2₁ - dConn₁) + η₂ • (d2₂ - dConn₂))

/-- Evaluation formula for `PseudoEuclidean.surfacePseudoLaplacian`. -/
@[simp, grind =] theorem surfacePseudoLaplacian_apply {W : Type*} [AddCommGroup W] [Module ℝ W]
    (η₁ η₂ : ℝ) (d2₁ dConn₁ d2₂ dConn₂ : W) :
    surfacePseudoLaplacian η₁ η₂ d2₁ dConn₁ d2₂ dConn₂ =
      -(η₁ • (d2₁ - dConn₁) + η₂ • (d2₂ - dConn₂)) := rfl

/-- Unweighted sum `-∑ i : Fin n, (d2 i - dConn i)` omitting causal sign weights. -/
def unweightedLaplacian {n : ℕ} {W : Type*} [AddCommGroup W] (d2 dConn : Fin n → W) : W :=
  -∑ i : Fin n, (d2 i - dConn i)

/-- Evaluation formula for `PseudoEuclidean.unweightedLaplacian`. -/
@[simp, grind =] theorem unweightedLaplacian_apply {n : ℕ} {W : Type*} [AddCommGroup W]
    (d2 dConn : Fin n → W) : unweightedLaplacian d2 dConn = -∑ i : Fin n, (d2 i - dConn i) := rfl

/-- Vanishing of `PseudoEuclidean.pseudoLaplacian` on zero derivative data. -/
theorem pseudoLaplacian_zero {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]
    (η : Fin n → ℝ) : pseudoLaplacian η (0 : Fin n → W) (0 : Fin n → W) = 0 := by simp

/-- Additivity of `PseudoEuclidean.pseudoLaplacian` in `(d2, dConn)`. -/
theorem pseudoLaplacian_add {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]
    (η : Fin n → ℝ) (d2 dConn e2 eConn : Fin n → W) :
    pseudoLaplacian η (d2 + e2) (dConn + eConn) =
      pseudoLaplacian η d2 dConn + pseudoLaplacian η e2 eConn := by
  simp only [pseudoLaplacian_apply, Pi.add_apply, ← neg_add_rev, ← Finset.sum_add_distrib]
  exact congr_arg _ (Finset.sum_congr rfl fun i _ ↦ by rw [← smul_add]; congr 1; abel)

/-- Scalar homogeneity of `PseudoEuclidean.pseudoLaplacian` over `ℝ`. -/
theorem pseudoLaplacian_smul {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]
    (η : Fin n → ℝ) (c : ℝ) (d2 dConn : Fin n → W) :
    pseudoLaplacian η (c • d2) (c • dConn) = c • pseudoLaplacian η d2 dConn := by
  simp only [pseudoLaplacian_apply, Pi.smul_apply, smul_neg, Finset.smul_sum]
  exact congr_arg _ (Finset.sum_congr rfl fun i _ ↦ by rw [← smul_sub, smul_comm])

/-- Coincidence of `surfacePseudoLaplacian` with `pseudoLaplacian` on `Fin 2`. -/
theorem surfacePseudoLaplacian_eq_pseudoLaplacian {W : Type*} [AddCommGroup W] [Module ℝ W]
    (η : Fin 2 → ℝ) (d2 dConn : Fin 2 → W) :
    surfacePseudoLaplacian (η 0) (η 1) (d2 0) (dConn 0) (d2 1) (dConn 1) =
      pseudoLaplacian η d2 dConn := by
  rw [surfacePseudoLaplacian_apply, pseudoLaplacian_apply, Fin.sum_univ_two]

/-- In Riemannian signature (`η i = 1` for all `i`), `pseudoLaplacian` coincides with
`unweightedLaplacian`. -/
theorem pseudoLaplacian_eq_unweightedLaplacian_of_riemannian {n : ℕ} {W : Type*}
    [AddCommGroup W] [Module ℝ W] {η : Fin n → ℝ} (hη : ∀ i : Fin n, η i = 1)
    (d2 dConn : Fin n → W) :
    pseudoLaplacian η d2 dConn = unweightedLaplacian d2 dConn := by simp [hη]

/-- Lorentzian surface counterexample (`η = ![-1, 1]`): the causal sign weights in
`PseudoEuclidean.pseudoLaplacian` cannot be omitted in indefinite signature. -/
theorem exists_pseudoLaplacian_ne_unweightedLaplacian_lorentzian :
    ∃ (η : Fin 2 → ℝ) (d2 dConn : Fin 2 → ℝ),
      IsCausalSignVec η ∧ η 0 = -1 ∧ η 1 = 1 ∧
        pseudoLaplacian η d2 dConn ≠ unweightedLaplacian d2 dConn := by
  refine ⟨![-1, 1], ![1, 0], 0, fun i ↦ by fin_cases i <;> norm_num, rfl, rfl, ?_⟩
  simp only [pseudoLaplacian_apply, unweightedLaplacian_apply, Fin.sum_univ_two]; norm_num
end LaplaceBeltrami
end PseudoEuclidean
