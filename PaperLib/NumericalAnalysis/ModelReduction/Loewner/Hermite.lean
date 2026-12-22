module

public import PaperLib.LinearAlgebra.Matrix.PencilPoleResidue.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Coalescent Hermite Tangential Loewner Realizations and Rank-One Spectral Norms

Reusable algebraic and complex-analytic foundations for coalescent Hermite tangential Loewner
realizations (Mayo–Antoulas 2007, Beattie–Gugercin 2012) and rank-one Euclidean spectral
operator norms inside `namespace Matrix`:

1. **Hermite tangential Loewner descriptor realization**: `Matrix.hermiteLoewnerB`,
   `Matrix.hermiteLoewnerC`, `Matrix.hermiteLoewnerE`, `Matrix.hermiteLoewnerA`, unit-vector
   pencil identities (`Matrix.hermiteLoewner_pencil_mulVec_single`,
   `Matrix.single_vecMul_hermiteLoewner_pencil`), bitangential value interpolation, algebraic
   resolvent-product Hermite identity (`Matrix.hermiteLoewner_resolvent_product`), complex
   `L2Operator` derivative of `Matrix.pencilTransfer` (`Matrix.hasDerivAt_pencilTransfer_l2Op`),
   and complex Hermite derivative interpolation (`Matrix.deriv_pencilTransfer_hermiteLoewner`).
2. **Exact first-order Petrov–Galerkin equivalence**: for any first-order descriptor system
   `(E, A, B, C)` and injective nodes `σ` with regular `σ j • E - A`, the Petrov–Galerkin
   projected system `(Wᴴ * E * V, Wᴴ * A * V, Wᴴ * B, C * V)` coincides entrywise with
   `(E_L, A_L, B_L, C_L)` (`Matrix.petrovGalerkin_eq_hermiteLoewner`).
3. **Rank-one spectral operator norm**: `Matrix.l2_opNorm_vecMulVec_star` and
   `Matrix.l2_opNorm_smul_vecMulVec_star` under `Matrix.Norms.L2Operator` over `[RCLike 𝕜]`.
4. **Concrete `Fin 2` witnesses**: positive witness on `ℂ` and generalized-eigenvalue sharpness
   witness showing failure when `σ 0 • E_L - A_L` is singular.

## Main declarations

* `Matrix.hermiteLoewnerB`, `Matrix.hermiteLoewnerC`, `Matrix.hermiteLoewnerE`,
  `Matrix.hermiteLoewnerA`, `Matrix.hermiteLoewner_pencil_mulVec_single`,
  `Matrix.single_vecMul_hermiteLoewner_pencil`, `Matrix.pencilTransfer_hermiteLoewner_right`,
  `Matrix.pencilTransfer_hermiteLoewner_left`, `Matrix.hermiteLoewner_resolvent_product`.
* `Matrix.hasDerivAt_pencilTransfer_l2Op`, `Matrix.deriv_pencilTransfer_hermiteLoewner`,
  `Matrix.petrovGalerkin_eq_hermiteLoewner`.
* `Matrix.l2_opNorm_vecMulVec_star`, `Matrix.l2_opNorm_smul_vecMulVec_star`.
* `Matrix.hermiteLoewner_witness_fin_two`,
  `Matrix.not_hermiteLoewner_interp_at_eigenvalue_witness_fin_two`.

## References

* Quirin Aumann, Steffen W. R. Werner, *Adaptive choice of near-optimal expansion points for
  interpolation-based structure-preserving model reduction*, arXiv:2305.10806 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace Matrix

private lemma inv_mulVec_cancel_her {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : IsUnit A) (x : n → R) : A⁻¹ *ᵥ (A *ᵥ x) = x := by
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul A ((isUnit_iff_isUnit_det A).1 hA), one_mulVec]

private lemma vecMul_inv_cancel_her {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : IsUnit A) (x : n → R) : (x ᵥ* A) ᵥ* A⁻¹ = x := by
  rw [vecMul_vecMul, Matrix.mul_nonsing_inv A ((isUnit_iff_isUnit_det A).1 hA), vecMul_one]

private lemma isUnit_conjTranspose_her {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]
    [StarRing 𝕜] {A : Matrix n n 𝕜} (hA : IsUnit A) : IsUnit Aᴴ := by
  rw [isUnit_iff_isUnit_det, det_conjTranspose]
  exact ((isUnit_iff_isUnit_det A).1 hA).star

private lemma star_vecMul_eq_star_mulVec_conjTranspose {p m 𝕜 : Type*} [Fintype p] [CommRing 𝕜]
    [StarRing 𝕜] (c : p → 𝕜) (M : Matrix p m 𝕜) : star c ᵥ* M = star (Mᴴ *ᵥ c) := by
  ext j; simp [vecMul, mulVec, dotProduct, mul_comm]

/-! ### 1. Hermite Tangential Loewner Matrices & Algebraic Interpolation -/

section DefsAndAlgebra

/-- Input matrix `B_L` of the Hermite tangential Loewner realization. -/
def hermiteLoewnerB {r m p F : Type*} [Fintype p] [CommSemiring F] [Star F] (c : r → p → F)
    (Hval : r → Matrix p m F) : Matrix r m F :=
  of fun i k ↦ (star (c i) ᵥ* Hval i) k

/-- Definitional expansion of `Matrix.hermiteLoewnerB`. -/
theorem hermiteLoewnerB_def {r m p F : Type*} [Fintype p] [CommSemiring F] [Star F]
    (c : r → p → F) (Hval : r → Matrix p m F) :
    hermiteLoewnerB c Hval = of fun i k ↦ (star (c i) ᵥ* Hval i) k := rfl

@[simp, grind =]
theorem hermiteLoewnerB_apply {r m p F : Type*} [Fintype p] [CommSemiring F] [Star F]
    (c : r → p → F) (Hval : r → Matrix p m F) (i : r) (k : m) :
    hermiteLoewnerB c Hval i k = (star (c i) ᵥ* Hval i) k := rfl

/-- Output matrix `C_L` of the Hermite tangential Loewner realization. -/
def hermiteLoewnerC {r m p F : Type*} [Fintype m] [CommSemiring F] (b : r → m → F)
    (Hval : r → Matrix p m F) : Matrix p r F :=
  of fun k j ↦ (Hval j *ᵥ b j) k

/-- Definitional expansion of `Matrix.hermiteLoewnerC`. -/
theorem hermiteLoewnerC_def {r m p F : Type*} [Fintype m] [CommSemiring F] (b : r → m → F)
    (Hval : r → Matrix p m F) :
    hermiteLoewnerC b Hval = of fun k j ↦ (Hval j *ᵥ b j) k := rfl

@[simp, grind =]
theorem hermiteLoewnerC_apply {r m p F : Type*} [Fintype m] [CommSemiring F] (b : r → m → F)
    (Hval : r → Matrix p m F) (k : p) (j : r) :
    hermiteLoewnerC b Hval k j = (Hval j *ᵥ b j) k := rfl

variable {r m p F : Type*} [Fintype m] [Fintype p] [DecidableEq r] [Field F] [StarRing F]

/-- Descriptor matrix `E_L` of the Hermite tangential Loewner realization at nodes `σ`. -/
def hermiteLoewnerE (σ : r → F) (b : r → m → F) (c : r → p → F)
    (Hval Hder : r → Matrix p m F) : Matrix r r F :=
  of fun i j ↦
    if i = j then -(star (c i) ⬝ᵥ (Hder i *ᵥ b i))
    else -(star (c i) ⬝ᵥ ((Hval i - Hval j) *ᵥ b j)) / (σ i - σ j)

/-- Definitional expansion of `Matrix.hermiteLoewnerE`. -/
theorem hermiteLoewnerE_def (σ : r → F) (b : r → m → F) (c : r → p → F)
    (Hval Hder : r → Matrix p m F) :
    hermiteLoewnerE σ b c Hval Hder =
      of fun i j ↦
        if i = j then -(star (c i) ⬝ᵥ (Hder i *ᵥ b i))
        else -(star (c i) ⬝ᵥ ((Hval i - Hval j) *ᵥ b j)) / (σ i - σ j) := rfl

@[simp, grind =]
theorem hermiteLoewnerE_apply (σ : r → F) (b : r → m → F) (c : r → p → F)
    (Hval Hder : r → Matrix p m F) (i j : r) :
    hermiteLoewnerE σ b c Hval Hder i j =
      if i = j then -(star (c i) ⬝ᵥ (Hder i *ᵥ b i))
      else -(star (c i) ⬝ᵥ ((Hval i - Hval j) *ᵥ b j)) / (σ i - σ j) := rfl

/-- State matrix `A_L` of the Hermite tangential Loewner realization at nodes `σ`. -/
def hermiteLoewnerA (σ : r → F) (b : r → m → F) (c : r → p → F)
    (Hval Hder : r → Matrix p m F) : Matrix r r F :=
  of fun i j ↦
    if i = j then -(σ i * (star (c i) ⬝ᵥ (Hder i *ᵥ b i)) + star (c i) ⬝ᵥ (Hval i *ᵥ b i))
    else -(star (c i) ⬝ᵥ ((σ i • Hval i - σ j • Hval j) *ᵥ b j)) / (σ i - σ j)

/-- Definitional expansion of `Matrix.hermiteLoewnerA`. -/
theorem hermiteLoewnerA_def (σ : r → F) (b : r → m → F) (c : r → p → F)
    (Hval Hder : r → Matrix p m F) :
    hermiteLoewnerA σ b c Hval Hder =
      of fun i j ↦
        if i = j then -(σ i * (star (c i) ⬝ᵥ (Hder i *ᵥ b i)) + star (c i) ⬝ᵥ (Hval i *ᵥ b i))
        else -(star (c i) ⬝ᵥ ((σ i • Hval i - σ j • Hval j) *ᵥ b j)) / (σ i - σ j) := rfl

@[simp, grind =]
theorem hermiteLoewnerA_apply (σ : r → F) (b : r → m → F) (c : r → p → F)
    (Hval Hder : r → Matrix p m F) (i j : r) :
    hermiteLoewnerA σ b c Hval Hder i j =
      if i = j then -(σ i * (star (c i) ⬝ᵥ (Hder i *ᵥ b i)) + star (c i) ⬝ᵥ (Hval i *ᵥ b i))
      else -(star (c i) ⬝ᵥ ((σ i • Hval i - σ j • Hval j) *ᵥ b j)) / (σ i - σ j) := rfl

/-- **Right unit-vector Hermite Loewner pencil identity** at `σ j`. -/
theorem hermiteLoewner_pencil_mulVec_single [Fintype r] {σ : r → F} (hσ : Function.Injective σ)
    (b : r → m → F) (c : r → p → F) (Hval Hder : r → Matrix p m F) (j : r) :
    (σ j • hermiteLoewnerE σ b c Hval Hder - hermiteLoewnerA σ b c Hval Hder) *ᵥ
        Pi.single j 1 =
      hermiteLoewnerB c Hval *ᵥ b j := by
  rw [mulVec_single_one]; ext i
  have hBL : (hermiteLoewnerB c Hval *ᵥ b j) i = star (c i) ⬝ᵥ (Hval i *ᵥ b j) :=
    (dotProduct_mulVec (star (c i)) (Hval i) (b j)).symm
  rw [hBL]
  simp only [col_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    hermiteLoewnerE_apply, hermiteLoewnerA_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; ring
  · simp only [hij, ↓reduceIte, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, ← mul_div_assoc, ← sub_div]
    have hne : σ i - σ j ≠ 0 := sub_ne_zero.2 (hσ.ne hij)
    have hnum : σ j * -(star (c i) ⬝ᵥ (Hval i *ᵥ b j) - star (c i) ⬝ᵥ (Hval j *ᵥ b j)) -
        -(σ i * (star (c i) ⬝ᵥ (Hval i *ᵥ b j)) - σ j * (star (c i) ⬝ᵥ (Hval j *ᵥ b j))) =
        (σ i - σ j) * (star (c i) ⬝ᵥ (Hval i *ᵥ b j)) := by ring
    rw [hnum, mul_div_cancel_left₀ _ hne]

/-- **Left unit-vector Hermite Loewner pencil identity** at `σ i`. -/
theorem single_vecMul_hermiteLoewner_pencil [Fintype r] {σ : r → F} (hσ : Function.Injective σ)
    (b : r → m → F) (c : r → p → F) (Hval Hder : r → Matrix p m F) (i : r) :
    Pi.single i 1 ᵥ* (σ i • hermiteLoewnerE σ b c Hval Hder - hermiteLoewnerA σ b c Hval Hder) =
      star (c i) ᵥ* hermiteLoewnerC b Hval := by
  rw [single_vecMul, one_smul]; ext j; change _ = star (c i) ⬝ᵥ (Hval j *ᵥ b j)
  simp only [row_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    hermiteLoewnerE_apply, hermiteLoewnerA_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; ring
  · simp only [hij, ↓reduceIte, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, ← mul_div_assoc, ← sub_div]
    have hne : σ i - σ j ≠ 0 := sub_ne_zero.2 (hσ.ne hij)
    have hnum : σ i * -(star (c i) ⬝ᵥ (Hval i *ᵥ b j) - star (c i) ⬝ᵥ (Hval j *ᵥ b j)) -
        -(σ i * (star (c i) ⬝ᵥ (Hval i *ᵥ b j)) - σ j * (star (c i) ⬝ᵥ (Hval j *ᵥ b j))) =
        (σ i - σ j) * (star (c i) ⬝ᵥ (Hval j *ᵥ b j)) := by ring
    rw [hnum, mul_div_cancel_left₀ _ hne]

/-- **Right tangential value interpolation for the Hermite Loewner realization** at `σ j`. -/
theorem pencilTransfer_hermiteLoewner_right [Fintype r] {σ : r → F} (hσ : Function.Injective σ)
    (b : r → m → F) (c : r → p → F) (Hval Hder : r → Matrix p m F) {j : r}
    (hunit : IsUnit (σ j • hermiteLoewnerE σ b c Hval Hder - hermiteLoewnerA σ b c Hval Hder)) :
    pencilTransfer (hermiteLoewnerE σ b c Hval Hder) (hermiteLoewnerA σ b c Hval Hder)
        (hermiteLoewnerB c Hval) (hermiteLoewnerC b Hval) (σ j) *ᵥ b j =
      Hval j *ᵥ b j := by
  have hres : (σ j • hermiteLoewnerE σ b c Hval Hder - hermiteLoewnerA σ b c Hval Hder)⁻¹ *ᵥ
      (hermiteLoewnerB c Hval *ᵥ b j) = Pi.single j 1 := by
    rw [← hermiteLoewner_pencil_mulVec_single hσ b c Hval Hder j, inv_mulVec_cancel_her hunit]
  rw [pencilTransfer_def, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hres,
    mulVec_single_one]
  rfl

/-- **Left tangential value interpolation for the Hermite Loewner realization** at `σ j`. -/
theorem pencilTransfer_hermiteLoewner_left [Fintype r] {σ : r → F} (hσ : Function.Injective σ)
    (b : r → m → F) (c : r → p → F) (Hval Hder : r → Matrix p m F) {j : r}
    (hunit : IsUnit (σ j • hermiteLoewnerE σ b c Hval Hder - hermiteLoewnerA σ b c Hval Hder)) :
    star (c j) ᵥ* pencilTransfer (hermiteLoewnerE σ b c Hval Hder)
        (hermiteLoewnerA σ b c Hval Hder) (hermiteLoewnerB c Hval) (hermiteLoewnerC b Hval)
        (σ j) =
      star (c j) ᵥ* Hval j := by
  have hres : (star (c j) ᵥ* hermiteLoewnerC b Hval) ᵥ*
      (σ j • hermiteLoewnerE σ b c Hval Hder - hermiteLoewnerA σ b c Hval Hder)⁻¹ =
      Pi.single j 1 := by
    rw [← single_vecMul_hermiteLoewner_pencil hσ b c Hval Hder j, vecMul_inv_cancel_her hunit]
  rw [pencilTransfer_def, ← vecMul_vecMul, ← vecMul_vecMul, hres, single_vecMul, one_smul]
  rfl

/-- **Algebraic Hermite derivative interpolation for the Hermite Loewner realization** at `σ j`. -/
theorem hermiteLoewner_resolvent_product [Fintype r] {σ : r → F} (hσ : Function.Injective σ)
    (b : r → m → F) (c : r → p → F) (Hval Hder : r → Matrix p m F) {j : r}
    (hunit : IsUnit (σ j • hermiteLoewnerE σ b c Hval Hder - hermiteLoewnerA σ b c Hval Hder)) :
    -(star (c j) ⬝ᵥ
        ((hermiteLoewnerC b Hval *
          (σ j • hermiteLoewnerE σ b c Hval Hder - hermiteLoewnerA σ b c Hval Hder)⁻¹ *
          hermiteLoewnerE σ b c Hval Hder *
          (σ j • hermiteLoewnerE σ b c Hval Hder - hermiteLoewnerA σ b c Hval Hder)⁻¹ *
          hermiteLoewnerB c Hval) *ᵥ b j)) =
      star (c j) ⬝ᵥ (Hder j *ᵥ b j) := by
  set E_L := hermiteLoewnerE σ b c Hval Hder
  set A_L := hermiteLoewnerA σ b c Hval Hder
  have hR : (σ j • E_L - A_L)⁻¹ *ᵥ (hermiteLoewnerB c Hval *ᵥ b j) = Pi.single j 1 := by
    rw [← hermiteLoewner_pencil_mulVec_single hσ b c Hval Hder j, inv_mulVec_cancel_her hunit]
  have hL : (star (c j) ᵥ* hermiteLoewnerC b Hval) ᵥ* (σ j • E_L - A_L)⁻¹ = Pi.single j 1 := by
    rw [← single_vecMul_hermiteLoewner_pencil hσ b c Hval Hder j, vecMul_inv_cancel_her hunit]
  have hprod : star (c j) ⬝ᵥ ((hermiteLoewnerC b Hval * (σ j • E_L - A_L)⁻¹ * E_L *
      (σ j • E_L - A_L)⁻¹ * hermiteLoewnerB c Hval) *ᵥ b j) = E_L j j := by
    calc _ = star (c j) ⬝ᵥ ((hermiteLoewnerC b Hval * (σ j • E_L - A_L)⁻¹) *ᵥ
          (E_L *ᵥ ((σ j • E_L - A_L)⁻¹ *ᵥ (hermiteLoewnerB c Hval *ᵥ b j)))) := by
          simp only [Matrix.mul_assoc, mulVec_mulVec]
      _ = ((star (c j) ᵥ* hermiteLoewnerC b Hval) ᵥ* (σ j • E_L - A_L)⁻¹) ⬝ᵥ
          (E_L *ᵥ ((σ j • E_L - A_L)⁻¹ *ᵥ (hermiteLoewnerB c Hval *ᵥ b j))) := by
          rw [dotProduct_mulVec, vecMul_vecMul]
      _ = E_L j j := by rw [hL, hR]; simp [mulVec_single]
  rw [hprod]
  simp [E_L]

end DefsAndAlgebra

/-! ### 2. Complex Hermite Derivative & Exact Petrov–Galerkin Equivalence -/

section ComplexHermiteLoewner

open scoped Matrix.Norms.L2Operator

private noncomputable def mulMatrixCLM (m n l : Type*) [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype l] [DecidableEq l] : Matrix m n ℂ →L[ℂ] Matrix n l ℂ →L[ℂ] Matrix m l ℂ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (· * ·) Matrix.add_mul Matrix.smul_mul Matrix.mul_add
      (fun c A B ↦ Matrix.mul_smul A c B))
    1 (fun A B ↦ by simpa only [LinearMap.mk₂_apply, one_mul] using! Matrix.l2_opNorm_mul A B)

private lemma hasDerivAt_matrix_mul {m n l : Type*} [Finite m] [Fintype n] [Finite l]
    {X : ℂ → Matrix m n ℂ} {Y : ℂ → Matrix n l ℂ} {X' : Matrix m n ℂ} {Y' : Matrix n l ℂ}
    {σ : ℂ} (hX : HasDerivAt X X' σ) (hY : HasDerivAt Y Y' σ) :
    HasDerivAt (fun s ↦ X s * Y s) (X σ * Y' + X' * Y σ) σ := by
  classical
  have _ := Fintype.ofFinite m; have _ := Fintype.ofFinite l; let M := mulMatrixCLM m n l
  have hX' : @HasDerivAt ℂ _ (Matrix m n ℂ) NormedAddCommGroup.toAddCommGroup NormedSpace.toModule
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ X X' σ := by simpa using! hX
  have hY' : @HasDerivAt ℂ _ (Matrix n l ℂ) NormedAddCommGroup.toAddCommGroup NormedSpace.toModule
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ Y Y' σ := by simpa using! hY
  have hMX := (M.hasFDerivAt (x := X σ)).comp_hasDerivAt σ hX'
  simpa only [M, mulMatrixCLM, LinearMap.mkContinuous₂_apply, LinearMap.mk₂_apply, add_comm] using!
    hMX.clm_apply hY'

/-- Complex derivative of `Matrix.pencilTransfer` under `Matrix.Norms.L2Operator`. -/
theorem hasDerivAt_pencilTransfer_l2Op {n m p : Type*} [Fintype n] [DecidableEq n] [Finite m]
    [Finite p] (E A : Matrix n n ℂ) (B : Matrix n m ℂ) (C : Matrix p n ℂ) {σ : ℂ}
    (hunit : IsUnit (σ • E - A)) :
    HasDerivAt (pencilTransfer E A B C) (-(C * (σ • E - A)⁻¹ * E * (σ • E - A)⁻¹ * B)) σ := by
  classical
  have _ := Fintype.ofFinite m; have _ := Fintype.ofFinite p
  obtain ⟨u, hu⟩ := hunit
  have hK : HasDerivAt (fun s : ℂ ↦ s • E - A) E σ := by
    simpa only [one_smul] using! ((hasDerivAt_id σ).smul_const E).sub_const A
  have hinv : HasDerivAt (fun s : ℂ ↦ (s • E - A)⁻¹)
      (-((σ • E - A)⁻¹ * E * (σ • E - A)⁻¹)) σ := by
    have hcomp := (hasFDerivAt_ringInverse (𝕜 := ℂ) u).comp_hasDerivAt_of_eq σ hK hu
    simpa [Matrix.nonsing_inv_eq_ringInverse, hu, ContinuousLinearMap.mulLeftRight_apply] using!
      hcomp
  have hCinv := hasDerivAt_matrix_mul (hasDerivAt_const σ C) hinv
  have hprod := hasDerivAt_matrix_mul hCinv (hasDerivAt_const σ B)
  have hfun : (fun s : ℂ ↦ C * (s • E - A)⁻¹ * B) = pencilTransfer E A B C := by
    ext s i j; rfl
  have heq : (C * (σ • E - A)⁻¹) * (0 : Matrix n m ℂ) +
      (C * -((σ • E - A)⁻¹ * E * (σ • E - A)⁻¹) + (0 : Matrix p n ℂ) * (σ • E - A)⁻¹) * B =
      -(C * (σ • E - A)⁻¹ * E * (σ • E - A)⁻¹ * B) := by
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_assoc, zero_add, add_zero]
  rw [hfun, heq] at hprod
  exact hprod

/-- **Complex Hermite derivative interpolation for the Hermite Loewner realization** over `ℂ`. -/
theorem deriv_pencilTransfer_hermiteLoewner {r m p : Type*} [Fintype r] [DecidableEq r] [Fintype m]
    [Fintype p] {σ : r → ℂ} (hσ : Function.Injective σ) (b : r → m → ℂ) (c : r → p → ℂ)
    (Hval Hder : r → Matrix p m ℂ) {j : r}
    (hunit : IsUnit (σ j • hermiteLoewnerE σ b c Hval Hder - hermiteLoewnerA σ b c Hval Hder)) :
    star (c j) ⬝ᵥ
        (deriv (pencilTransfer (hermiteLoewnerE σ b c Hval Hder) (hermiteLoewnerA σ b c Hval Hder)
          (hermiteLoewnerB c Hval) (hermiteLoewnerC b Hval)) (σ j) *ᵥ b j) =
      star (c j) ⬝ᵥ (Hder j *ᵥ b j) := by
  classical
  have hd : deriv (pencilTransfer (hermiteLoewnerE σ b c Hval Hder)
      (hermiteLoewnerA σ b c Hval Hder) (hermiteLoewnerB c Hval) (hermiteLoewnerC b Hval))
      (σ j) = -(hermiteLoewnerC b Hval *
      (σ j • hermiteLoewnerE σ b c Hval Hder - hermiteLoewnerA σ b c Hval Hder)⁻¹ *
      hermiteLoewnerE σ b c Hval Hder *
      (σ j • hermiteLoewnerE σ b c Hval Hder - hermiteLoewnerA σ b c Hval Hder)⁻¹ *
      hermiteLoewnerB c Hval) := by
    simpa using! (hasDerivAt_pencilTransfer_l2Op _ _ _ _ hunit).deriv
  rw [hd, neg_mulVec, dotProduct_neg]
  exact hermiteLoewner_resolvent_product hσ b c Hval Hder hunit

end ComplexHermiteLoewner

section PetrovGalerkinEquivalence

/-- **Exact Petrov–Galerkin equivalence for Hermite tangential Loewner realizations**: for a
first-order descriptor system `(E, A, B, C)` and injective `σ : r → F` with `∀ j, IsUnit (σ j • E -
A)`, `(Wᴴ * E * V, Wᴴ * A * V, Wᴴ * B, C * V) = (E_L, A_L, B_L, C_L)`. -/
theorem petrovGalerkin_eq_hermiteLoewner {n m p r F : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p] [DecidableEq r] [Field F] [StarRing F]
    (E A : Matrix n n F) (B : Matrix n m F) (C : Matrix p n F) {σ : r → F}
    (hσ : Function.Injective σ) (b : r → m → F) (c : r → p → F)
    (hunit : ∀ j : r, IsUnit (σ j • E - A)) :
    let Hval : r → Matrix p m F := fun j ↦ pencilTransfer E A B C (σ j)
    let Hder : r → Matrix p m F := fun j ↦ -(C * (σ j • E - A)⁻¹ * E * (σ j • E - A)⁻¹ * B)
    let V : Matrix n r F := of fun k j ↦ ((σ j • E - A)⁻¹ *ᵥ (B *ᵥ b j)) k
    let W : Matrix n r F := of fun k i ↦ ((star (σ i) • Eᴴ - Aᴴ)⁻¹ *ᵥ (Cᴴ *ᵥ c i)) k
    Wᴴ * E * V = hermiteLoewnerE σ b c Hval Hder ∧
      Wᴴ * A * V = hermiteLoewnerA σ b c Hval Hder ∧
      Wᴴ * B = hermiteLoewnerB c Hval ∧ C * V = hermiteLoewnerC b Hval := by
  intro Hval Hder V W
  have hWH_row (i : r) : (fun k ↦ Wᴴ i k) = star (c i) ᵥ* (C * (σ i • E - A)⁻¹) := by
    ext k
    have hp : star (σ i) • Eᴴ - Aᴴ = (σ i • E - A)ᴴ := by rw [conjTranspose_sub, conjTranspose_smul]
    change star (((star (σ i) • Eᴴ - Aᴴ)⁻¹ *ᵥ (Cᴴ *ᵥ c i)) k) = _
    rw [hp, ← conjTranspose_nonsing_inv, mulVec_mulVec, ← conjTranspose_mul,
      star_vecMul_eq_star_mulVec_conjTranspose]
    rfl
  have hWH_entry (M : Matrix n n F) (i j : r) : (Wᴴ * M * V) i j =
      star (c i) ⬝ᵥ ((C * (σ i • E - A)⁻¹ * M * (σ j • E - A)⁻¹ * B) *ᵥ b j) := by
    have hcol : (M * V).col j = M *ᵥ ((σ j • E - A)⁻¹ *ᵥ (B *ᵥ b j)) := by
      ext k; simp [Matrix.mul_apply, mulVec, dotProduct, V]
    rw [Matrix.mul_assoc]; change (fun l ↦ Wᴴ i l) ⬝ᵥ (M * V).col j = _
    rw [hcol, hWH_row i, ← dotProduct_mulVec]; simp only [Matrix.mul_assoc, mulVec_mulVec]
  have hE_ij (i j : r) : (σ i - σ j) • (C * (σ i • E - A)⁻¹ * E * (σ j • E - A)⁻¹ * B) =
      -(Hval i - Hval j) := by
    have hdet_i : IsUnit (σ i • E - A).det := (isUnit_iff_isUnit_det (σ i • E - A)).1 (hunit i)
    have hdet_j : IsUnit (σ j • E - A).det := (isUnit_iff_isUnit_det (σ j • E - A)).1 (hunit j)
    have hsub : (σ i - σ j) • E = (σ i • E - A) - (σ j • E - A) := by rw [sub_smul]; abel
    have hres : (σ i - σ j) • ((σ i • E - A)⁻¹ * E * (σ j • E - A)⁻¹) =
        -((σ i • E - A)⁻¹ - (σ j • E - A)⁻¹) := by
      calc (σ i - σ j) • ((σ i • E - A)⁻¹ * E * (σ j • E - A)⁻¹)
          = (σ i • E - A)⁻¹ * ((σ i • E - A) - (σ j • E - A)) * (σ j • E - A)⁻¹ := by
            rw [← hsub]; simp only [Matrix.smul_mul, Matrix.mul_smul]
        _ = (1 - (σ i • E - A)⁻¹ * (σ j • E - A)) * (σ j • E - A)⁻¹ := by
            rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hdet_i]
        _ = -((σ i • E - A)⁻¹ - (σ j • E - A)⁻¹) := by
            rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet_j,
              Matrix.mul_one]
            abel
    calc (σ i - σ j) • (C * (σ i • E - A)⁻¹ * E * (σ j • E - A)⁻¹ * B)
        = C * ((σ i - σ j) • ((σ i • E - A)⁻¹ * E * (σ j • E - A)⁻¹)) * B := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      _ = -(Hval i - Hval j) := by
          rw [hres]; simp only [Hval, pencilTransfer_def, Matrix.mul_neg, Matrix.neg_mul,
            Matrix.mul_sub, Matrix.sub_mul]
  have hE_eq : Wᴴ * E * V = hermiteLoewnerE σ b c Hval Hder := by
    ext i j; rw [hWH_entry E i j, hermiteLoewnerE_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, Hder, neg_mulVec, dotProduct_neg, neg_neg]
    · simp only [hij, ↓reduceIte]; have hne : σ i - σ j ≠ 0 := sub_ne_zero.2 (hσ.ne hij)
      apply (mul_right_inj' hne).1; rw [mul_div_cancel₀ _ hne]
      simpa only [smul_mulVec, dotProduct_smul, smul_eq_mul, neg_mulVec, dotProduct_neg] using
        congrArg (fun M : Matrix p m F ↦ star (c i) ⬝ᵥ (M *ᵥ b j)) (hE_ij i j)
  have hA_eq : Wᴴ * A * V = hermiteLoewnerA σ b c Hval Hder := by
    ext i j; rw [hWH_entry A i j, hermiteLoewnerA_apply]
    have hdet_i : IsUnit (σ i • E - A).det := (isUnit_iff_isUnit_det (σ i • E - A)).1 (hunit i)
    have hinv_A : (σ i • E - A)⁻¹ * A = σ i • ((σ i • E - A)⁻¹ * E) - 1 := by
      calc (σ i • E - A)⁻¹ * A = (σ i • E - A)⁻¹ * (σ i • E - (σ i • E - A)) :=
            congrArg ((σ i • E - A)⁻¹ * ·) (by abel)
        _ = σ i • ((σ i • E - A)⁻¹ * E) - 1 := by
            rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hdet_i]
    have hA_res : C * (σ i • E - A)⁻¹ * A * (σ j • E - A)⁻¹ * B =
        σ i • (C * (σ i • E - A)⁻¹ * E * (σ j • E - A)⁻¹ * B) - Hval j := by
      calc C * (σ i • E - A)⁻¹ * A * (σ j • E - A)⁻¹ * B
          = C * ((σ i • E - A)⁻¹ * A) * (σ j • E - A)⁻¹ * B := by simp only [Matrix.mul_assoc]
        _ = σ i • (C * (σ i • E - A)⁻¹ * E * (σ j • E - A)⁻¹ * B) - Hval j := by
            rw [hinv_A]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
              Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc, Hval, pencilTransfer_def]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, hA_res, Hder, sub_mulVec, smul_mulVec, neg_mulVec,
        dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul]; ring
    · simp only [hij, ↓reduceIte]; have hne : σ i - σ j ≠ 0 := sub_ne_zero.2 (hσ.ne hij)
      have hH : (σ i - σ j) • (C * (σ i • E - A)⁻¹ * A * (σ j • E - A)⁻¹ * B) =
          -(σ i • Hval i - σ j • Hval j) := by
        rw [hA_res, smul_sub, smul_comm (σ i - σ j) (σ i), hE_ij i j]; ext k l
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]; ring
      apply (mul_right_inj' hne).1; rw [mul_div_cancel₀ _ hne]
      simpa only [smul_mulVec, dotProduct_smul, smul_eq_mul, neg_mulVec, dotProduct_neg] using
        congrArg (fun M : Matrix p m F ↦ star (c i) ⬝ᵥ (M *ᵥ b j)) hH
  have hB_eq : Wᴴ * B = hermiteLoewnerB c Hval := by
    ext i k; change ((fun l ↦ Wᴴ i l) ᵥ* B) k = (star (c i) ᵥ* Hval i) k
    rw [hWH_row i]; simp only [Hval, pencilTransfer_def, vecMul_vecMul]
  have hC_eq : C * V = hermiteLoewnerC b Hval := by
    ext k j; simp only [hermiteLoewnerC_apply, V, Hval, pencilTransfer_def, Matrix.mul_assoc,
      ← mulVec_mulVec]; rfl
  exact ⟨hE_eq, hA_eq, hB_eq, hC_eq⟩

end PetrovGalerkinEquivalence

/-! ### 3. Rank-One Euclidean Spectral Norm Identity -/

section RankOneNorm

open scoped Matrix.Norms.L2Operator

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- **Euclidean spectral operator norm of `vecMulVec u (star v)`** over `[RCLike 𝕜]`. -/
theorem l2_opNorm_vecMulVec_star (u : m → 𝕜) (v : n → 𝕜) :
    ‖vecMulVec u (star v)‖ = ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  let x : EuclideanSpace 𝕜 m := WithLp.toLp 2 u
  let y : EuclideanSpace 𝕜 n := WithLp.toLp 2 v
  have hmat : vecMulVec u (star v) = toEuclideanLin.symm (InnerProductSpace.rankOne 𝕜 x y) :=
    (InnerProductSpace.symm_toEuclideanLin_rankOne x y).symm
  have hclm : (toEuclideanLin (𝕜 := 𝕜) (m := m) (n := n)).trans LinearMap.toContinuousLinearMap
      (vecMulVec u (star v)) = InnerProductSpace.rankOne 𝕜 x y := by
    rw [hmat, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]; ext z i; rfl
  rw [l2_opNorm_def, hclm, InnerProductSpace.norm_rankOne]

/-- **Euclidean spectral operator norm of `α • vecMulVec u (star v)`**. -/
theorem l2_opNorm_smul_vecMulVec_star (α : 𝕜) (u : m → 𝕜) (v : n → 𝕜) :
    ‖α • vecMulVec u (star v)‖ = ‖α‖ * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  rw [norm_smul, l2_opNorm_vecMulVec_star, mul_assoc]

end RankOneNorm

/-! ### 4. Concrete `Fin 2` Positive & Sharpness Witnesses -/

section Witnesses

open scoped Matrix.Norms.L2Operator

private lemma isUnit_diagonal_two_her {F : Type*} [Field F] {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsUnit (diagonal ![a, b]) := by
  rw [isUnit_iff_isUnit_det, det_diagonal, Fin.prod_univ_two]
  exact (mul_ne_zero ha hb).isUnit

private lemma inv_diagonal_two_her {F : Type*} [Field F] {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    (diagonal ![a, b])⁻¹ = diagonal ![a⁻¹, b⁻¹] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, ha, hb]

/-- **Positive `Fin 2` witness** over `ℂ` jointly inhabiting exact Hermite Loewner
Petrov–Galerkin equivalence and complex bitangential value and Hermite derivative matching. -/
theorem hermiteLoewner_witness_fin_two :
    let E : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![2, 1]
    let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![-1, -3]
    let B : Matrix (Fin 2) (Fin 2) ℂ := 1
    let C : Matrix (Fin 2) (Fin 2) ℂ := 1
    let e₀ : Fin 2 → ℂ := ![1, 0]
    let e₁ : Fin 2 → ℂ := ![0, 1]
    let μ : Fin 2 → ℂ := ![0, 1]
    let dir : Fin 2 → Fin 2 → ℂ := ![e₀, e₁]
    let Hval : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun j ↦ pencilTransfer E A B C (μ j)
    let Hder : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
      fun j ↦ -(C * (μ j • E - A)⁻¹ * E * (μ j • E - A)⁻¹ * B)
    let V₂ : Matrix (Fin 2) (Fin 2) ℂ := of fun k j ↦ ((μ j • E - A)⁻¹ *ᵥ (B *ᵥ dir j)) k
    let W₂ : Matrix (Fin 2) (Fin 2) ℂ :=
      of fun k i ↦ ((star (μ i) • Eᴴ - Aᴴ)⁻¹ *ᵥ (Cᴴ *ᵥ dir i)) k
    W₂ᴴ * E * V₂ = hermiteLoewnerE μ dir dir Hval Hder ∧
      W₂ᴴ * A * V₂ = hermiteLoewnerA μ dir dir Hval Hder ∧
      W₂ᴴ * B = hermiteLoewnerB dir Hval ∧ C * V₂ = hermiteLoewnerC dir Hval ∧
      ∀ j : Fin 2,
        pencilTransfer (hermiteLoewnerE μ dir dir Hval Hder) (hermiteLoewnerA μ dir dir Hval Hder)
            (hermiteLoewnerB dir Hval) (hermiteLoewnerC dir Hval) (μ j) *ᵥ dir j =
          Hval j *ᵥ dir j ∧
        star (dir j) ᵥ*
            pencilTransfer (hermiteLoewnerE μ dir dir Hval Hder)
              (hermiteLoewnerA μ dir dir Hval Hder) (hermiteLoewnerB dir Hval)
              (hermiteLoewnerC dir Hval) (μ j) =
          star (dir j) ᵥ* Hval j ∧
        star (dir j) ⬝ᵥ
            (deriv (pencilTransfer (hermiteLoewnerE μ dir dir Hval Hder)
              (hermiteLoewnerA μ dir dir Hval Hder) (hermiteLoewnerB dir Hval)
              (hermiteLoewnerC dir Hval)) (μ j) *ᵥ dir j) =
          star (dir j) ⬝ᵥ (Hder j *ᵥ dir j) := by
  intro E A B C e₀ e₁ μ dir Hval Hder V₂ W₂
  have hK1_eq : 1 • E - A = diagonal ![(3 : ℂ), 4] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, A] <;> norm_num
  have hK1 : IsUnit (1 • E - A) := hK1_eq ▸ isUnit_diagonal_two_her (by norm_num) (by norm_num)
  have hK1_inv : (1 • E - A)⁻¹ = diagonal ![(3 : ℂ)⁻¹, 4⁻¹] :=
    hK1_eq ▸ inv_diagonal_two_her (a := (3 : ℂ)) (b := 4) (by norm_num) (by norm_num)
  have hμ_inj : Function.Injective μ := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [μ] at hij ⊢
  have hnegA : -A = diagonal ![(1 : ℂ), 3] := by ext r c; fin_cases r <;> fin_cases c <;> simp [A]
  have hμ_unit : ∀ j : Fin 2, IsUnit (μ j • E - A) := by
    rw [Fin.forall_fin_two]; refine ⟨?_, by simpa [μ] using hK1⟩
    have h0 : μ 0 • E - A = -A := by simp [μ]
    rw [h0, hnegA]; exact isUnit_diagonal_two_her (by norm_num) (by norm_num)
  obtain ⟨hEL, hAL, hBL, hCL⟩ := petrovGalerkin_eq_hermiteLoewner E A B C hμ_inj dir dir hμ_unit
  change W₂ᴴ * E * V₂ = hermiteLoewnerE μ dir dir Hval Hder at hEL
  change W₂ᴴ * A * V₂ = hermiteLoewnerA μ dir dir Hval Hder at hAL
  have hV₂_eq : V₂ = diagonal ![(1 : ℂ), 4⁻¹] := by
    have hA_inv : (-A)⁻¹ = diagonal ![(1 : ℂ), 3⁻¹] := by
      rw [hnegA, inv_diagonal_two_her (by norm_num) (by norm_num)]; simp
    have hEA_inv : (E - A)⁻¹ = diagonal ![(3 : ℂ)⁻¹, 4⁻¹] := by simpa using hK1_inv
    ext k j; fin_cases k <;> fin_cases j <;>
      simp [V₂, B, μ, dir, e₀, e₁, hA_inv, hEA_inv, mulVec, dotProduct]
  have hW₂_eq : W₂ = V₂ := by
    have hEH : Eᴴ = E := by ext r c; fin_cases r <;> fin_cases c <;> simp [E]
    have hAH : Aᴴ = A := by ext r c; fin_cases r <;> fin_cases c <;> simp [A]
    ext k i; have hμs : star (μ i) = μ i := by fin_cases i <;> simp [μ]
    change ((star (μ i) • Eᴴ - Aᴴ)⁻¹ *ᵥ (Cᴴ *ᵥ dir i)) k = ((μ i • E - A)⁻¹ *ᵥ (B *ᵥ dir i)) k
    rw [hμs, hEH, hAH]; simp [B, C]
  have hV₂_unit : IsUnit V₂ := hV₂_eq ▸ isUnit_diagonal_two_her (by norm_num) (by norm_num)
  have hHL_unit (j : Fin 2) : IsUnit (μ j • hermiteLoewnerE μ dir dir Hval Hder -
      hermiteLoewnerA μ dir dir Hval Hder) := by
    have hp : μ j • hermiteLoewnerE μ dir dir Hval Hder - hermiteLoewnerA μ dir dir Hval Hder =
        V₂ᴴ * (μ j • E - A) * V₂ := by
      rw [← hEL, ← hAL, hW₂_eq]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hp]; exact ((isUnit_conjTranspose_her hV₂_unit).mul (hμ_unit j)).mul hV₂_unit
  exact ⟨hEL, hAL, hBL, hCL, fun j ↦
    ⟨pencilTransfer_hermiteLoewner_right hμ_inj dir dir Hval Hder (hHL_unit j),
      pencilTransfer_hermiteLoewner_left hμ_inj dir dir Hval Hder (hHL_unit j),
      deriv_pencilTransfer_hermiteLoewner hμ_inj dir dir Hval Hder (hHL_unit j)⟩⟩

/-- **Sharpness `Fin 2` witness (generalized-eigenvalue failure of Hermite Loewner interpolation)**:
when `E_L` is invertible (`det E_L = 1`) and `σ 0 = 0` is a generalized eigenvalue
(`¬IsUnit (σ 0 • E_L - A_L)`), right tangential value interpolation fails both at `σ 0` and across
every regular point `s ∉ {0, 3}`. -/
theorem not_hermiteLoewner_interp_at_eigenvalue_witness_fin_two :
    let σ : Fin 2 → ℝ := ![0, 1]
    let dir : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
    let Hval : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0, diagonal ![0, 2]]
    let Hder : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![1, 1]
    let E_L := hermiteLoewnerE σ dir dir Hval Hder
    let A_L := hermiteLoewnerA σ dir dir Hval Hder
    let B_L := hermiteLoewnerB dir Hval
    let C_L := hermiteLoewnerC dir Hval
    Function.Injective σ ∧ IsUnit E_L ∧ ¬ IsUnit (σ 0 • E_L - A_L) ∧
      pencilTransfer E_L A_L B_L C_L (σ 0) *ᵥ dir 0 ≠ Hval 0 *ᵥ dir 0 ∧
      ∀ s : ℝ, s ≠ 0 → s ≠ 3 →
        IsUnit (s • E_L - A_L) ∧
          pencilTransfer E_L A_L B_L C_L s *ᵥ dir 0 = 0 ∧
          pencilTransfer E_L A_L B_L C_L s *ᵥ dir 0 ≠ Hval 0 *ᵥ dir 0 := by
  intro σ dir Hval Hder E_L A_L B_L C_L
  have hσ : Function.Injective σ := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [σ] at hij ⊢
  have hEL_eq : E_L = Matrix.of fun i j : Fin 2 ↦
      if i = j then (-1 : ℝ) else if i = 1 ∧ j = 0 then 1 else 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E_L, hermiteLoewnerE, σ, dir, Hval, Hder, dotProduct, mulVec]
  have hAL_eq : A_L = Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (-3 : ℝ) else 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A_L, hermiteLoewnerA, σ, dir, Hval, Hder, dotProduct, mulVec]; norm_num
  have hEL_unit : IsUnit E_L := by
    rw [isUnit_iff_isUnit_det, hEL_eq, det_fin_two]; norm_num
  have hpencil_det (s : ℝ) : (s • E_L - A_L).det = s * (s - 3) := by
    rw [hEL_eq, hAL_eq, det_fin_two]; simp; ring
  have hnot_σ0 : ¬ IsUnit (σ 0 • E_L - A_L) := by
    rw [isUnit_iff_isUnit_det, hpencil_det]; simp [σ]
  have hBL0 : B_L *ᵥ dir 0 = 0 := by
    ext i; fin_cases i; all_goals
      simp [B_L, hermiteLoewnerB, dir, Hval, mulVec, vecMul, dotProduct]
  have hHval0_ne : (0 : Fin 2 → ℝ) ≠ Hval 0 *ᵥ dir 0 := fun h0 ↦ by
    have h1 := congrFun h0 1
    simp [Hval, dir, mulVec, dotProduct] at h1
  have hzero_all (s : ℝ) : pencilTransfer E_L A_L B_L C_L s *ᵥ dir 0 = 0 := by
    rw [pencilTransfer_def, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hBL0, mulVec_zero,
      mulVec_zero]
  refine ⟨hσ, hEL_unit, hnot_σ0, (hzero_all (σ 0)).symm ▸ hHval0_ne, fun s hs0 hs3 ↦ ?_⟩
  have hs_unit : IsUnit (s • E_L - A_L) := by
    rw [isUnit_iff_isUnit_det, hpencil_det, isUnit_iff_ne_zero]
    exact mul_ne_zero hs0 (sub_ne_zero.2 hs3)
  exact ⟨hs_unit, hzero_all s, (hzero_all s).symm ▸ hHval0_ne⟩

end Witnesses

end Matrix
