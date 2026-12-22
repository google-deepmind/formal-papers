module

public import PaperLib.NumericalAnalysis.LinearAlgebra.TProduct.Defs
public import Mathlib.Analysis.Fourier.ZMod
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Tube-Wise Discrete Fourier Transform, Real Conjugate Symmetry, and Parseval Geometry

Spectral diagonalization of the Kilmer–Martin T-product along mode-3 tubes via the discrete
Fourier transform on `Fin p ≃+* ZMod p`:

1. **Tube-wise DFT and inverse DFT**: `Matrix.tFft`, `Matrix.tIfft`, and the `ℂ`-linear equivalence
   `Matrix.tFftLinearEquiv` built on `ZMod.dft` and `ZMod.finEquiv p`, with inversion, linearity,
   zeroth-frequency sum, submatrix commutation, and injectivity APIs.
2. **Real-Fourier conjugate symmetry and half-spectrum lift**: real-to-complex embedding
   `Matrix.tComplexOfReal`, real-part extraction `Matrix.tRe`, real-tensor transforms
   `Matrix.tFftReal` and `Matrix.tIfftReal`, conjugate-symmetry predicate `Matrix.IsConjSymmFreq`,
   exact characterization `isConjSymmFreq_iff_exists_tFftReal`, and half-spectrum conjugate
   reflection `Matrix.tConjSymmLift` (`ALG:Tp`).
3. **Fourier convolution theorem and slicewise structural bridges**: `tFft_tMul`, `tFftReal_tMul`,
   `tFft_tIdentity`, `tFft_tConjTranspose`, `tFft_tTranspose`, `tFftReal_tTranspose`, and Fourier
   characterizations of `IsTSymmetric`, `IsTOrthonormalCols`, `IsTUnitaryCols`, `IsTOrthogonal`,
   `IsTUnitary`, and `IsFDiagonal`.
4. **Parseval–Frobenius Plancherel identities**: complex trace inner-product and Frobenius
   norm-squared identities, together with real `tFrobInner_eq_tFftReal` and
   `tFrobNormSq_eq_sum_frobenius_norm_sq_tFftReal` (Eq. `eq_fou`).
5. **Concrete `p = 3` (`2 × 2 × 3`) witness**: non-real conjugate-paired frequency slices and
   exact Parseval identity verification `7 = 7`.

## Main declarations

- `Matrix.tFft`, `Matrix.tIfft`, `Matrix.tFftLinearEquiv`, `Matrix.tFft_tIfft`,
  `Matrix.tIfft_tFft`, `Matrix.tFft_apply_zero`, `Matrix.tFft_injective`, `Matrix.tFft_inj`.
- `Matrix.tComplexOfReal`, `Matrix.tRe`, `Matrix.tFftReal`, `Matrix.tIfftReal`,
  `Matrix.IsConjSymmFreq`, `Matrix.isConjSymmFreq_tFftReal`,
  `Matrix.tComplexOfReal_tIfftReal_of_isConjSymmFreq`,
  `Matrix.tFftReal_tIfftReal_of_isConjSymmFreq`,
  `Matrix.tIfftReal_tFftReal`, `Matrix.isConjSymmFreq_iff_exists_tFftReal`,
  `Matrix.tConjSymmLift`, `Matrix.isConjSymmFreq_tConjSymmLift`,
  `Matrix.tMul_eq_tIfftReal_tConjSymmLift`.
- `Matrix.tFft_tMul`, `Matrix.tFftReal_tMul`, `Matrix.tFft_tIdentity`, `Matrix.tFftReal_tIdentity`,
  `Matrix.tFft_tConjTranspose`, `Matrix.tFft_tTranspose`, `Matrix.tFftReal_tTranspose`,
  `Matrix.isTSymmetric_iff_tFftReal_isHermitian`, `Matrix.isTOrthonormalCols_iff_tFftReal`,
  `Matrix.isTOrthogonal_iff_tFftReal_mem_unitaryGroup`, `Matrix.isFDiagonal_iff_tFftReal`.
- `Matrix.sum_trace_conjTranspose_mul_eq_tFft`, `Matrix.sum_frobenius_norm_sq_eq_tFft`,
  `Matrix.tFrobInner_eq_tFftReal`, `Matrix.tFrobNormSq_eq_sum_frobenius_norm_sq_tFftReal`.
- `Matrix.exists_isConjSymmFreq_nonreal_slice_parseval_fin_three`.

## References

* Salman Ahmadi-Asl, Naeim Rezaeian, Cesar F. Caiafa, Andre L. F. de Almeidad, *Efficient
  Techniques for Low-Rank Tensor Approximation and Applications in Robust Object Detection*,
  arXiv:2412.02598 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace Matrix

/-! ### 1. Tube-wise discrete Fourier transform and inverse DFT -/

section TubeDFT

variable {m n : Type*} {p : ℕ} [NeZero p]

/-- Unnormalized tube-wise discrete Fourier transform on `Fin p → Matrix m n ℂ`, applying
`ZMod.dft` along mode 3 via `ZMod.finEquiv p : Fin p ≃+* ZMod p`. -/
noncomputable def tFft (X : Fin p → Matrix m n ℂ) : Fin p → Matrix m n ℂ :=
  fun ξ ↦ ZMod.dft (X ∘ (ZMod.finEquiv p).symm) (ZMod.finEquiv p ξ)

/-- Inverse tube-wise discrete Fourier transform on `Fin p → Matrix m n ℂ`. -/
noncomputable def tIfft (F : Fin p → Matrix m n ℂ) : Fin p → Matrix m n ℂ :=
  fun k ↦ ZMod.dft.symm (F ∘ (ZMod.finEquiv p).symm) (ZMod.finEquiv p k)

/-- Definitional expansion of `Matrix.tFft`. -/
theorem tFft_def (X : Fin p → Matrix m n ℂ) :
    tFft X = fun ξ ↦ ZMod.dft (X ∘ (ZMod.finEquiv p).symm) (ZMod.finEquiv p ξ) := rfl

/-- Definitional expansion of `Matrix.tIfft`. -/
theorem tIfft_def (F : Fin p → Matrix m n ℂ) :
    tIfft F = fun k ↦ ZMod.dft.symm (F ∘ (ZMod.finEquiv p).symm) (ZMod.finEquiv p k) := rfl

/-- Sum formula for `Matrix.tFft` at frequency residue `ξ : Fin p`. -/
theorem tFft_apply (X : Fin p → Matrix m n ℂ) (ξ : Fin p) :
    tFft X ξ =
      ∑ k : Fin p, ZMod.stdAddChar (-(ZMod.finEquiv p k * ZMod.finEquiv p ξ)) • X k := by
  dsimp only [tFft]
  rw [ZMod.dft_apply]
  refine Fintype.sum_equiv (ZMod.finEquiv p).toEquiv.symm _ _ fun z ↦ ?_
  simp

/-- Sum formula for `Matrix.tIfft` at frontal-slice index `k : Fin p`. -/
theorem tIfft_apply (F : Fin p → Matrix m n ℂ) (k : Fin p) :
    tIfft F k =
      (p : ℂ)⁻¹ • ∑ ξ : Fin p, ZMod.stdAddChar (ZMod.finEquiv p ξ * ZMod.finEquiv p k) • F ξ := by
  dsimp only [tIfft]
  rw [ZMod.invDFT_apply]
  congr 1
  refine Fintype.sum_equiv (ZMod.finEquiv p).toEquiv.symm _ _ fun z ↦ ?_
  simp

/-- Entrywise expansion of `Matrix.tFft X ξ i j`. -/
theorem tFft_entry (X : Fin p → Matrix m n ℂ) (ξ : Fin p) (i : m) (j : n) :
    tFft X ξ i j =
      ∑ k : Fin p, ZMod.stdAddChar (-(ZMod.finEquiv p k * ZMod.finEquiv p ξ)) * X k i j := by
  simp [tFft_apply, Matrix.sum_apply]

/-- Entrywise expansion of `Matrix.tIfft F k i j`. -/
theorem tIfft_entry (F : Fin p → Matrix m n ℂ) (k : Fin p) (i : m) (j : n) :
    tIfft F k i j =
      (p : ℂ)⁻¹ *
        ∑ ξ : Fin p, ZMod.stdAddChar (ZMod.finEquiv p ξ * ZMod.finEquiv p k) * F ξ i j := by
  simp [tIfft_apply, Matrix.sum_apply, smul_eq_mul]

/-- Left Fourier inversion `tIfft (tFft X) = X`. -/
@[simp, grind =]
theorem tIfft_tFft (X : Fin p → Matrix m n ℂ) : tIfft (tFft X) = X := by
  ext k
  dsimp only [tIfft]
  have hcomp : tFft X ∘ (ZMod.finEquiv p).symm = ZMod.dft (X ∘ (ZMod.finEquiv p).symm) :=
    funext fun z ↦ by dsimp only [Function.comp_apply, tFft]; simp
  rw [hcomp, ZMod.dft.symm_apply_apply]
  simp

/-- Right Fourier inversion `tFft (tIfft F) = F`. -/
@[simp, grind =]
theorem tFft_tIfft (F : Fin p → Matrix m n ℂ) : tFft (tIfft F) = F := by
  ext ξ
  dsimp only [tFft]
  have hcomp : tIfft F ∘ (ZMod.finEquiv p).symm = ZMod.dft.symm (F ∘ (ZMod.finEquiv p).symm) :=
    funext fun z ↦ by dsimp only [Function.comp_apply, tIfft]; simp
  rw [hcomp, ZMod.dft.apply_symm_apply]
  simp

@[simp, grind =]
theorem tFft_zero : tFft (0 : Fin p → Matrix m n ℂ) = 0 := by
  ext ξ i j; simp [tFft_entry]

@[simp, grind =]
theorem tIfft_zero : tIfft (0 : Fin p → Matrix m n ℂ) = 0 := by
  ext k i j; simp [tIfft_entry]

@[simp, grind =]
theorem tFft_add (X Y : Fin p → Matrix m n ℂ) : tFft (X + Y) = tFft X + tFft Y := by
  ext ξ i j; simp [tFft_entry, mul_add, Finset.sum_add_distrib]

@[simp, grind =]
theorem tFft_sub (X Y : Fin p → Matrix m n ℂ) : tFft (X - Y) = tFft X - tFft Y := by
  ext ξ i j; simp [tFft_entry, mul_sub, Finset.sum_sub_distrib]

@[simp, grind =]
theorem tFft_smul (c : ℂ) (X : Fin p → Matrix m n ℂ) : tFft (c • X) = c • tFft X := by
  ext ξ i j; simp [tFft_entry, Finset.mul_sum, mul_left_comm]

@[simp, grind =]
theorem tIfft_add (F G : Fin p → Matrix m n ℂ) : tIfft (F + G) = tIfft F + tIfft G := by
  ext k i j; simp [tIfft_entry, mul_add, Finset.sum_add_distrib]

@[simp, grind =]
theorem tIfft_sub (F G : Fin p → Matrix m n ℂ) : tIfft (F - G) = tIfft F - tIfft G := by
  ext k i j; simp [tIfft_entry, mul_sub, Finset.sum_sub_distrib]

@[simp, grind =]
theorem tIfft_smul (c : ℂ) (F : Fin p → Matrix m n ℂ) : tIfft (c • F) = c • tIfft F := by
  ext k i j; simp [tIfft_entry, Finset.mul_sum, mul_left_comm]

end TubeDFT

/-- Tube-wise DFT bundled as a `ℂ`-linear equivalence
`(Fin p → Matrix m n ℂ) ≃ₗ[ℂ] (Fin p → Matrix m n ℂ)`, with inverse `Matrix.tIfft`. -/
noncomputable def tFftLinearEquiv (m n : Type*) (p : ℕ) [NeZero p] :
    (Fin p → Matrix m n ℂ) ≃ₗ[ℂ] (Fin p → Matrix m n ℂ) where
  toFun := tFft
  invFun := tIfft
  left_inv := tIfft_tFft
  right_inv := tFft_tIfft
  map_add' := tFft_add
  map_smul' := tFft_smul

section TubeDFTEquivLemmas

variable {m n : Type*} {p : ℕ} [NeZero p]

/-- Definitional expansion of `Matrix.tFftLinearEquiv`. -/
theorem tFftLinearEquiv_def :
    tFftLinearEquiv m n p =
      { toFun := tFft, invFun := tIfft, left_inv := tIfft_tFft, right_inv := tFft_tIfft,
        map_add' := tFft_add, map_smul' := tFft_smul } := rfl

@[simp, grind =]
theorem tFftLinearEquiv_apply (X : Fin p → Matrix m n ℂ) :
    tFftLinearEquiv m n p X = tFft X := rfl

@[simp, grind =]
theorem tFftLinearEquiv_symm_apply (F : Fin p → Matrix m n ℂ) :
    (tFftLinearEquiv m n p).symm F = tIfft F := rfl

/-- Injectivity of `Matrix.tFft`. -/
theorem tFft_injective : Function.Injective (tFft (m := m) (n := n) (p := p)) :=
  (tFftLinearEquiv m n p).injective

/-- Injectivity of `Matrix.tIfft`. -/
theorem tIfft_injective : Function.Injective (tIfft (m := m) (n := n) (p := p)) :=
  (tFftLinearEquiv m n p).symm.injective

@[simp, grind =]
theorem tFft_inj {X Y : Fin p → Matrix m n ℂ} : tFft X = tFft Y ↔ X = Y :=
  tFft_injective.eq_iff

@[simp, grind =]
theorem tIfft_inj {F G : Fin p → Matrix m n ℂ} : tIfft F = tIfft G ↔ F = G :=
  tIfft_injective.eq_iff

/-- Zeroth-frequency slice `tFft X 0` equals the sum of all frontal slices. -/
theorem tFft_apply_zero (X : Fin p → Matrix m n ℂ) : tFft X 0 = ∑ k : Fin p, X k := by
  simp [tFft_apply]

/-- Zeroth frontal slice `tIfft F 0` equals the uniform average of all frequency slices. -/
theorem tIfft_apply_zero (F : Fin p → Matrix m n ℂ) :
    tIfft F 0 = (p : ℂ)⁻¹ • ∑ ξ : Fin p, F ξ := by
  simp [tIfft_apply]

/-- `Matrix.tFft` commutes with frontal-slice `Matrix.submatrix`. -/
theorem tFft_submatrix {l o : Type*} (X : Fin p → Matrix m n ℂ) (f : l → m) (g : o → n)
    (ξ : Fin p) :
    tFft (fun k ↦ (X k).submatrix f g) ξ = (tFft X ξ).submatrix f g := by
  ext i j; simp [tFft_entry]

/-- `Matrix.tIfft` commutes with frontal-slice `Matrix.submatrix`. -/
theorem tIfft_submatrix {l o : Type*} (F : Fin p → Matrix m n ℂ) (f : l → m) (g : o → n)
    (k : Fin p) :
    tIfft (fun ξ ↦ (F ξ).submatrix f g) k = (tIfft F k).submatrix f g := by
  ext i j; simp [tIfft_entry]

end TubeDFTEquivLemmas

/-! ### 2. Real embeddings, conjugate symmetry, and half-spectrum lift (`ALG:Tp`) -/

section RealFourier

variable {m n q : Type*} {p : ℕ}

/-- Embeds a real third-order tensor `Fin p → Matrix m n ℝ` into `Fin p → Matrix m n ℂ`. -/
def tComplexOfReal (X : Fin p → Matrix m n ℝ) : Fin p → Matrix m n ℂ :=
  fun k ↦ (X k).map Complex.ofReal

/-- Extracts the entrywise real part `Fin p → Matrix m n ℝ` of a complex tensor. -/
def tRe (X : Fin p → Matrix m n ℂ) : Fin p → Matrix m n ℝ :=
  fun k ↦ (X k).map Complex.re

/-- Definitional expansion of `Matrix.tComplexOfReal`. -/
theorem tComplexOfReal_def (X : Fin p → Matrix m n ℝ) :
    tComplexOfReal X = fun k ↦ (X k).map Complex.ofReal := rfl

@[simp, grind =]
theorem tComplexOfReal_apply (X : Fin p → Matrix m n ℝ) (k : Fin p) (i : m) (j : n) :
    tComplexOfReal X k i j = (X k i j : ℂ) := rfl

/-- Definitional expansion of `Matrix.tRe`. -/
theorem tRe_def (X : Fin p → Matrix m n ℂ) :
    tRe X = fun k ↦ (X k).map Complex.re := rfl

@[simp, grind =]
theorem tRe_apply (X : Fin p → Matrix m n ℂ) (k : Fin p) (i : m) (j : n) :
    tRe X k i j = (X k i j).re := rfl

@[simp, grind =]
theorem tRe_tComplexOfReal (X : Fin p → Matrix m n ℝ) : tRe (tComplexOfReal X) = X := by
  ext k i j; simp

theorem tComplexOfReal_injective :
    Function.Injective (tComplexOfReal (m := m) (n := n) (p := p)) := by
  intro X Y hXY
  ext k i j
  exact Complex.ofReal_injective (congrFun (congrFun (congrFun hXY k) i) j)

@[simp, grind =]
theorem tComplexOfReal_inj {X Y : Fin p → Matrix m n ℝ} :
    tComplexOfReal X = tComplexOfReal Y ↔ X = Y :=
  tComplexOfReal_injective.eq_iff

@[simp, grind =]
theorem tComplexOfReal_zero : tComplexOfReal (0 : Fin p → Matrix m n ℝ) = 0 := by
  ext k i j; simp

@[simp, grind =]
theorem tComplexOfReal_add (X Y : Fin p → Matrix m n ℝ) :
    tComplexOfReal (X + Y) = tComplexOfReal X + tComplexOfReal Y := by ext k i j; simp

@[simp, grind =]
theorem tComplexOfReal_sub (X Y : Fin p → Matrix m n ℝ) :
    tComplexOfReal (X - Y) = tComplexOfReal X - tComplexOfReal Y := by ext k i j; simp

@[simp, grind =]
theorem tComplexOfReal_smul (c : ℝ) (X : Fin p → Matrix m n ℝ) :
    tComplexOfReal (c • X) = (c : ℂ) • tComplexOfReal X := by ext k i j; simp

@[simp, grind =]
theorem tComplexOfReal_tTranspose (X : Fin p → Matrix m n ℝ) :
    tComplexOfReal (tTranspose X) = tConjTranspose (tComplexOfReal X) := by
  ext k i j; simp [tTranspose_apply, tConjTranspose_apply]

@[simp, grind =]
theorem tComplexOfReal_tMul [Fintype n] (X : Fin p → Matrix m n ℝ) (Y : Fin p → Matrix n q ℝ) :
    tComplexOfReal (tMul X Y) = tMul (tComplexOfReal X) (tComplexOfReal Y) := by
  ext k i j; simp [tMul_entry]

@[simp, grind =]
theorem tComplexOfReal_tIdentity [NeZero p] [DecidableEq m] :
    tComplexOfReal (tIdentity m p ℝ) = tIdentity m p ℂ := by
  ext k i j
  by_cases hk : k = 0
  · subst hk; by_cases hij : i = j <;> simp [hij]
  · simp [hk]

theorem tComplexOfReal_submatrix {l o : Type*} (X : Fin p → Matrix m n ℝ) (f : l → m)
    (g : o → n) :
    tComplexOfReal (fun k ↦ (X k).submatrix f g) = fun k ↦ (tComplexOfReal X k).submatrix f g := by
  ext k i j; simp

/-- A frequency family `F : Fin p → Matrix m n ℂ` is *conjugate symmetric* if negating the cyclic
frequency conjugates every entry: `F (-ξ) = (F ξ).map star`. -/
def IsConjSymmFreq (F : Fin p → Matrix m n ℂ) : Prop :=
  ∀ ξ : Fin p, F (-ξ) = (F ξ).map star

/-- Definitional characterization of `Matrix.IsConjSymmFreq`. -/
theorem isConjSymmFreq_def (F : Fin p → Matrix m n ℂ) :
    IsConjSymmFreq F ↔ ∀ ξ : Fin p, F (-ξ) = (F ξ).map star := Iff.rfl

@[simp, grind =]
theorem isConjSymmFreq_iff {F : Fin p → Matrix m n ℂ} :
    IsConjSymmFreq F ↔ ∀ ξ : Fin p, F (-ξ) = (F ξ).map star := Iff.rfl

/-- Every self-conjugate frequency slice (`-ξ = ξ`) of a conjugate-symmetric family is real. -/
theorem IsConjSymmFreq.im_eq_zero_of_neg_eq {F : Fin p → Matrix m n ℂ} (hF : IsConjSymmFreq F)
    {ξ : Fin p} (hξ : -ξ = ξ) (i : m) (j : n) :
    (F ξ i j).im = 0 := by
  have h := congrFun (congrFun (hF ξ) i) j
  rw [hξ, map_apply, Complex.star_def] at h
  have him := congrArg Complex.im h
  simp only [Complex.conj_im] at him
  linarith

/-- Self-conjugate frequency slices of a conjugate-symmetric family are fixed by `star`. -/
theorem IsConjSymmFreq.map_star_of_neg_eq {F : Fin p → Matrix m n ℂ} (hF : IsConjSymmFreq F)
    {ξ : Fin p} (hξ : -ξ = ξ) :
    (F ξ).map star = F ξ :=
  (hF ξ).symm.trans (congrArg F hξ)

theorem isConjSymmFreq_zero : IsConjSymmFreq (0 : Fin p → Matrix m n ℂ) := by
  intro ξ; ext i j; simp

theorem IsConjSymmFreq.add {F G : Fin p → Matrix m n ℂ} (hF : IsConjSymmFreq F)
    (hG : IsConjSymmFreq G) : IsConjSymmFreq (F + G) := fun ξ ↦ by
  ext i j
  simp [congrFun (congrFun (hF ξ) i) j, congrFun (congrFun (hG ξ) i) j]

theorem IsConjSymmFreq.smul (c : ℝ) {F : Fin p → Matrix m n ℂ} (hF : IsConjSymmFreq F) :
    IsConjSymmFreq ((c : ℂ) • F) := fun ξ ↦ by
  ext i j
  simp [congrFun (congrFun (hF ξ) i) j]

theorem IsConjSymmFreq.mul [Fintype n] {F : Fin p → Matrix m n ℂ} {G : Fin p → Matrix n q ℂ}
    (hF : IsConjSymmFreq F) (hG : IsConjSymmFreq G) :
    IsConjSymmFreq (fun ξ ↦ F ξ * G ξ) := fun ξ ↦ by
  dsimp only
  rw [hF ξ, hG ξ]
  exact (Matrix.map_mul (L := F ξ) (M := G ξ) (f := starRingEnd ℂ)).symm

theorem IsConjSymmFreq.conjTranspose {F : Fin p → Matrix m n ℂ} (hF : IsConjSymmFreq F) :
    IsConjSymmFreq (fun ξ ↦ (F ξ)ᴴ) := fun ξ ↦ by
  dsimp only
  rw [hF ξ]
  exact (Matrix.conjTranspose_map star (fun _ ↦ rfl)).symm

theorem IsConjSymmFreq.submatrix {l o : Type*} {F : Fin p → Matrix m n ℂ} (hF : IsConjSymmFreq F)
    (f : l → m) (g : o → n) :
    IsConjSymmFreq (fun ξ ↦ (F ξ).submatrix f g) := fun ξ ↦ by
  dsimp only
  rw [hF ξ, Matrix.submatrix_map]

/-- Half-spectrum conjugate reflection lift (`ALG:Tp`): preserves `F ξ` on `2 * ξ.1 ≤ p` and fills
the remaining frequencies `p < 2 * ξ.1` by entrywise conjugation `(F (-ξ)).map star`. -/
def tConjSymmLift (F : Fin p → Matrix m n ℂ) : Fin p → Matrix m n ℂ :=
  fun ξ ↦ if 2 * ξ.val ≤ p then F ξ else (F (-ξ)).map star

/-- Definitional expansion of `Matrix.tConjSymmLift`. -/
theorem tConjSymmLift_def (F : Fin p → Matrix m n ℂ) :
    tConjSymmLift F = fun ξ ↦ if 2 * ξ.val ≤ p then F ξ else (F (-ξ)).map star := rfl

@[simp, grind =]
theorem tConjSymmLift_apply_of_two_mul_le (F : Fin p → Matrix m n ℂ) {ξ : Fin p}
    (hξ : 2 * ξ.val ≤ p) :
    tConjSymmLift F ξ = F ξ :=
  ite_eq_left_iff.mpr fun h ↦ absurd hξ h

@[simp, grind =]
theorem tConjSymmLift_apply_of_lt_two_mul (F : Fin p → Matrix m n ℂ) {ξ : Fin p}
    (hξ : p < 2 * ξ.val) :
    tConjSymmLift F ξ = (F (-ξ)).map star :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hξ)

private lemma neg_val_fin {ξ : Fin p} (h0 : 0 < ξ.val) : (-ξ).val = p - ξ.val := by
  let _ : NeZero p := ⟨Nat.ne_zero_of_lt (lt_trans h0 ξ.isLt)⟩
  have hne : ξ ≠ 0 := Fin.ext_iff.not.mpr h0.ne'
  rw [Fin.val_neg]
  simp [hne]

/-- **Half-spectrum conjugate-symmetry extension**: `Matrix.tConjSymmLift F` is conjugate symmetric
whenever `F` is real on self-conjugate residues `-ξ = ξ`. -/
theorem isConjSymmFreq_tConjSymmLift {F : Fin p → Matrix m n ℂ}
    (hself : ∀ ξ : Fin p, -ξ = ξ → (F ξ).map star = F ξ) :
    IsConjSymmFreq (tConjSymmLift F) := by
  intro ξ
  let _ : NeZero p := ⟨Nat.ne_zero_of_lt (lt_of_le_of_lt (Nat.zero_le _) ξ.isLt)⟩
  by_cases h0 : ξ.val = 0
  · have hξ0 : ξ = 0 := Fin.ext h0
    have hneg : -ξ = ξ := by simp [hξ0]
    rw [hneg, tConjSymmLift_apply_of_two_mul_le F (by simp [h0]), hself ξ hneg]
  · have hpos : 0 < ξ.val := Nat.pos_of_ne_zero h0
    have hnv : (-ξ).val = p - ξ.val := neg_val_fin hpos
    rcases lt_trichotomy (2 * ξ.val) p with hlt | heq | hgt
    · have hgt' : p < 2 * (-ξ).val := by omega
      rw [tConjSymmLift_apply_of_lt_two_mul F hgt', tConjSymmLift_apply_of_two_mul_le F hlt.le,
        neg_neg]
    · have hneg : -ξ = ξ := Fin.ext (by omega)
      rw [hneg, tConjSymmLift_apply_of_two_mul_le F heq.le, hself ξ hneg]
    · have hlt' : 2 * (-ξ).val ≤ p := by omega
      rw [tConjSymmLift_apply_of_two_mul_le F hlt', tConjSymmLift_apply_of_lt_two_mul F hgt]
      ext i j; simp

/-- `Matrix.tConjSymmLift` leaves conjugate-symmetric frequency families unchanged. -/
theorem tConjSymmLift_eq_self {F : Fin p → Matrix m n ℂ} (hF : IsConjSymmFreq F) :
    tConjSymmLift F = F := by
  ext ξ : 1
  by_cases h : 2 * ξ.val ≤ p
  · rw [tConjSymmLift_apply_of_two_mul_le F h]
  · rw [tConjSymmLift_apply_of_lt_two_mul F (not_le.mp h), ← hF (-ξ), neg_neg]

variable [NeZero p]

/-- Tube-wise discrete Fourier transform of a real tensor `X : Fin p → Matrix m n ℝ`. -/
noncomputable def tFftReal (X : Fin p → Matrix m n ℝ) : Fin p → Matrix m n ℂ :=
  tFft (tComplexOfReal X)

/-- Real-valued inverse discrete Fourier transform `tRe (tIfft F)`. -/
noncomputable def tIfftReal (F : Fin p → Matrix m n ℂ) : Fin p → Matrix m n ℝ :=
  tRe (tIfft F)

/-- Definitional expansion of `Matrix.tFftReal`. -/
theorem tFftReal_def (X : Fin p → Matrix m n ℝ) :
    tFftReal X = tFft (tComplexOfReal X) := rfl

/-- Definitional expansion of `Matrix.tIfftReal`. -/
theorem tIfftReal_def (F : Fin p → Matrix m n ℂ) :
    tIfftReal F = tRe (tIfft F) := rfl

@[simp, grind =]
theorem tFftReal_zero : tFftReal (0 : Fin p → Matrix m n ℝ) = 0 := by simp [tFftReal_def]

@[simp, grind =]
theorem tFftReal_add (X Y : Fin p → Matrix m n ℝ) :
    tFftReal (X + Y) = tFftReal X + tFftReal Y := by simp [tFftReal_def]

@[simp, grind =]
theorem tFftReal_sub (X Y : Fin p → Matrix m n ℝ) :
    tFftReal (X - Y) = tFftReal X - tFftReal Y := by simp [tFftReal_def]

@[simp, grind =]
theorem tFftReal_smul (c : ℝ) (X : Fin p → Matrix m n ℝ) :
    tFftReal (c • X) = (c : ℂ) • tFftReal X := by
  rw [tFftReal_def, tComplexOfReal_smul, tFft_smul, tFftReal_def]

@[simp, grind =]
theorem tIfftReal_zero : tIfftReal (0 : Fin p → Matrix m n ℂ) = 0 := by
  ext k i j; simp [tIfftReal_def]

/-- `Matrix.tFftReal` is injective. -/
theorem tFftReal_injective : Function.Injective (tFftReal (m := m) (n := n) (p := p)) :=
  tFft_injective.comp tComplexOfReal_injective

@[simp, grind =]
theorem tFftReal_inj {X Y : Fin p → Matrix m n ℝ} : tFftReal X = tFftReal Y ↔ X = Y :=
  tFftReal_injective.eq_iff

@[simp, grind =]
theorem tIfftReal_tFftReal (X : Fin p → Matrix m n ℝ) : tIfftReal (tFftReal X) = X := by
  simp [tIfftReal_def, tFftReal_def]

theorem tFftReal_apply_zero (X : Fin p → Matrix m n ℝ) :
    tFftReal X 0 = (∑ k : Fin p, X k).map Complex.ofReal := by
  rw [tFftReal_def, tFft_apply_zero]
  ext i j
  simp [Matrix.sum_apply]

theorem tFftReal_submatrix {l o : Type*} (X : Fin p → Matrix m n ℝ) (f : l → m) (g : o → n)
    (ξ : Fin p) :
    tFftReal (fun k ↦ (X k).submatrix f g) ξ = (tFftReal X ξ).submatrix f g := by
  rw [tFftReal_def, tComplexOfReal_submatrix, tFft_submatrix, tFftReal_def]

private lemma star_stdAddChar (z : ZMod p) :
    star (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
  have hmul : ZMod.stdAddChar z * ZMod.stdAddChar (-z) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hnorm : ‖ZMod.stdAddChar z‖ = 1 := by
    rw [ZMod.stdAddChar_apply]
    exact Circle.norm_coe _
  rw [Complex.star_def, ← Complex.inv_eq_conj hnorm]
  exact inv_eq_of_mul_eq_one_right hmul

/-- The Fourier transform of every real tensor is conjugate symmetric. -/
theorem isConjSymmFreq_tFftReal (X : Fin p → Matrix m n ℝ) : IsConjSymmFreq (tFftReal X) := by
  intro ξ
  ext i j
  rw [tFftReal_def, map_apply, tFft_entry, tFft_entry, star_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [star_mul, star_stdAddChar, neg_neg, RingEquiv.map_neg, mul_neg, neg_neg,
    tComplexOfReal_apply, Complex.star_def, Complex.conj_ofReal, mul_comm]

/-- For a conjugate-symmetric family `F`, `tIfft F` has zero imaginary part and equals
`tComplexOfReal (tIfftReal F)`. -/
theorem tComplexOfReal_tIfftReal_of_isConjSymmFreq {F : Fin p → Matrix m n ℂ}
    (hF : IsConjSymmFreq F) :
    tComplexOfReal (tIfftReal F) = tIfft F := by
  have him : ∀ k i j, (tIfft F k i j).im = 0 := by
    intro k i j
    have hconj : star (tIfft F k i j) = tIfft F k i j := by
      rw [tIfft_entry, star_mul, star_sum, Complex.star_def]
      have hpinv : (starRingEnd ℂ) (p : ℂ)⁻¹ = (p : ℂ)⁻¹ := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.conj_ofReal]
      rw [hpinv, mul_comm]
      congr 1
      refine Fintype.sum_equiv (Equiv.neg (Fin p)) _ _ fun ξ ↦ ?_
      rw [Equiv.neg_apply, ← Complex.star_def, star_mul, star_stdAddChar, RingEquiv.map_neg,
        neg_mul, hF ξ, Matrix.map_apply, mul_comm]
    have hre : (star (tIfft F k i j)).im = (tIfft F k i j).im := congrArg Complex.im hconj
    rw [Complex.star_def, Complex.conj_im] at hre
    linarith
  ext k i j
  exact Complex.ext rfl (him k i j).symm

/-- **Real-Fourier inversion on conjugate-symmetric spectra**:
`tFftReal (tIfftReal F) = F` whenever `IsConjSymmFreq F`. -/
theorem tFftReal_tIfftReal_of_isConjSymmFreq {F : Fin p → Matrix m n ℂ} (hF : IsConjSymmFreq F) :
    tFftReal (tIfftReal F) = F := by
  rw [tFftReal_def, tComplexOfReal_tIfftReal_of_isConjSymmFreq hF, tFft_tIfft]

/-- **Real-Fourier characterization**: a complex frequency family `F` arises as `tFftReal X` for
some real tensor `X` if and only if `F` is conjugate symmetric. -/
theorem isConjSymmFreq_iff_exists_tFftReal {F : Fin p → Matrix m n ℂ} :
    IsConjSymmFreq F ↔ ∃ X : Fin p → Matrix m n ℝ, tFftReal X = F :=
  ⟨fun hF ↦ ⟨tIfftReal F, tFftReal_tIfftReal_of_isConjSymmFreq hF⟩,
    fun ⟨X, hX⟩ ↦ hX ▸ isConjSymmFreq_tFftReal X⟩

end RealFourier

/-! ### 3. Fourier convolution theorem and slicewise structural bridges -/

section ConvolutionAndBridges

variable {m n q : Type*} {p : ℕ} [NeZero p]

/-- **Complex Fourier convolution theorem**: `tFft (tMul X Y) ξ = tFft X ξ * tFft Y ξ`. -/
@[simp, grind =]
theorem tFft_tMul [Fintype n] (X : Fin p → Matrix m n ℂ) (Y : Fin p → Matrix n q ℂ)
    (ξ : Fin p) :
    tFft (tMul X Y) ξ = tFft X ξ * tFft Y ξ := by
  ext i l
  rw [tFft_entry, Matrix.mul_apply]
  simp_rw [tFft_entry, tMul_entry, Finset.mul_sum]
  calc
    ∑ k : Fin p, ∑ j : Fin p, ∑ c : n,
        ZMod.stdAddChar (-(ZMod.finEquiv p k * ZMod.finEquiv p ξ)) *
          (X (k - j) i c * Y j c l)
      = ∑ k : Fin p, ∑ c : n, ∑ j : Fin p,
          ZMod.stdAddChar (-(ZMod.finEquiv p k * ZMod.finEquiv p ξ)) *
            (X (k - j) i c * Y j c l) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c : n, ∑ k : Fin p, ∑ j : Fin p,
          ZMod.stdAddChar (-(ZMod.finEquiv p k * ZMod.finEquiv p ξ)) *
            (X (k - j) i c * Y j c l) := Finset.sum_comm
    _ = ∑ c : n,
          (∑ s : Fin p,
            ZMod.stdAddChar (-(ZMod.finEquiv p s * ZMod.finEquiv p ξ)) * X s i c) *
          (∑ j : Fin p,
            ZMod.stdAddChar (-(ZMod.finEquiv p j * ZMod.finEquiv p ξ)) * Y j c l) := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          refine (Fintype.sum_equiv (Equiv.addRight j) _ _ fun s ↦ ?_).symm
          have hchar :
              ZMod.stdAddChar (-(ZMod.finEquiv p (s + j) * ZMod.finEquiv p ξ)) =
                ZMod.stdAddChar (-(ZMod.finEquiv p s * ZMod.finEquiv p ξ)) *
                  ZMod.stdAddChar (-(ZMod.finEquiv p j * ZMod.finEquiv p ξ)) := by
            rw [← AddChar.map_add_eq_mul]
            congr 1
            rw [RingEquiv.map_add]
            ring
          have hadd : Equiv.addRight j s = s + j := rfl
          rw [hadd, add_sub_cancel_right, hchar]
          ring
    _ = ∑ c : n, ∑ j : Fin p,
          (∑ s : Fin p,
            ZMod.stdAddChar (-(ZMod.finEquiv p s * ZMod.finEquiv p ξ)) * X s i c) *
          (ZMod.stdAddChar (-(ZMod.finEquiv p j * ZMod.finEquiv p ξ)) * Y j c l) := by
        simp_rw [Finset.mul_sum]

/-- **Real Fourier convolution theorem**: `tFftReal (tMul X Y) ξ = tFftReal X ξ * tFftReal Y ξ`.
-/
@[simp, grind =]
theorem tFftReal_tMul [Fintype n] (X : Fin p → Matrix m n ℝ) (Y : Fin p → Matrix n q ℝ)
    (ξ : Fin p) :
    tFftReal (tMul X Y) ξ = tFftReal X ξ * tFftReal Y ξ := by
  rw [tFftReal_def, tComplexOfReal_tMul, tFft_tMul, tFftReal_def, tFftReal_def]

/-- Half-spectrum frequency formula for `tFftReal (tMul X Y)` (`ALG:Tp`). -/
theorem tFftReal_tMul_eq_tConjSymmLift [Fintype n] (X : Fin p → Matrix m n ℝ)
    (Y : Fin p → Matrix n q ℝ) :
    tFftReal (tMul X Y) = tConjSymmLift (fun ξ ↦ tFftReal X ξ * tFftReal Y ξ) := by
  have hfreq : (fun ξ ↦ tFftReal X ξ * tFftReal Y ξ) = tFftReal (tMul X Y) := by
    ext ξ i j; rw [tFftReal_tMul]
  rw [hfreq, tConjSymmLift_eq_self (isConjSymmFreq_tFftReal _)]

/-- **Algorithm 1 (`ALG:Tp`) half-spectrum Fourier T-product identity**: `tMul X Y` equals
`tIfftReal (tConjSymmLift fun ξ ↦ tFftReal X ξ * tFftReal Y ξ)`. -/
theorem tMul_eq_tIfftReal_tConjSymmLift [Fintype n] (X : Fin p → Matrix m n ℝ)
    (Y : Fin p → Matrix n q ℝ) :
    tMul X Y = tIfftReal (tConjSymmLift fun ξ ↦ tFftReal X ξ * tFftReal Y ξ) := by
  rw [← tFftReal_tMul_eq_tConjSymmLift, tIfftReal_tFftReal]

/-- Every Fourier slice of `tIdentity m p ℂ` is the identity matrix `1`. -/
@[simp, grind =]
theorem tFft_tIdentity [DecidableEq m] (ξ : Fin p) :
    tFft (tIdentity m p ℂ) ξ = 1 := by
  simp [tFft_apply]

/-- Every Fourier slice of `tIdentity m p ℝ` is the identity matrix `1`. -/
@[simp, grind =]
theorem tFftReal_tIdentity [DecidableEq m] (ξ : Fin p) :
    tFftReal (tIdentity m p ℝ) ξ = 1 := by
  rw [tFftReal_def, tComplexOfReal_tIdentity, tFft_tIdentity]

/-- `Matrix.tFft` intertwines `Matrix.tConjTranspose` with slicewise conjugate transpose `ᴴ`. -/
@[simp, grind =]
theorem tFft_tConjTranspose (X : Fin p → Matrix m n ℂ) (ξ : Fin p) :
    tFft (tConjTranspose X) ξ = (tFft X ξ)ᴴ := by
  ext j i
  rw [tFft_entry, conjTranspose_apply, tFft_entry, star_sum]
  refine Fintype.sum_equiv (Equiv.neg (Fin p)) _ _ fun k ↦ ?_
  rw [Equiv.neg_apply, tConjTranspose_apply, conjTranspose_apply, star_mul, star_stdAddChar,
    RingEquiv.map_neg, neg_mul, neg_neg, mul_comm]

/-- `Matrix.tFft` sends `Matrix.tTranspose X` at frequency `ξ` to `(tFft X (-ξ))ᵀ`. -/
@[simp, grind =]
theorem tFft_tTranspose (X : Fin p → Matrix m n ℂ) (ξ : Fin p) :
    tFft (tTranspose X) ξ = (tFft X (-ξ))ᵀ := by
  ext j i
  rw [tFft_entry, transpose_apply, tFft_entry]
  refine Fintype.sum_equiv (Equiv.neg (Fin p)) _ _ fun k ↦ ?_
  simp [neg_neg]

/-- For real tensors `X`, `tFftReal (tTranspose X) ξ = (tFftReal X ξ)ᴴ`. -/
@[simp, grind =]
theorem tFftReal_tTranspose (X : Fin p → Matrix m n ℝ) (ξ : Fin p) :
    tFftReal (tTranspose X) ξ = (tFftReal X ξ)ᴴ := by
  rw [tFftReal_def, tComplexOfReal_tTranspose, tFft_tConjTranspose, tFftReal_def]

/-- A real square tensor is t-symmetric (`IsTSymmetric X`) if and only if every Fourier slice
`tFftReal X ξ` is Hermitian. -/
theorem isTSymmetric_iff_tFftReal_isHermitian {X : Fin p → Matrix m m ℝ} :
    IsTSymmetric X ↔ ∀ ξ : Fin p, (tFftReal X ξ).IsHermitian := by
  rw [isTSymmetric_iff, ← tFftReal_inj]
  refine ⟨fun h ξ ↦ ?_, fun h ↦ funext fun ξ ↦ ?_⟩
  · have hξ := congrFun h ξ
    rwa [tFftReal_tTranspose] at hξ
  · rw [tFftReal_tTranspose, (h ξ).eq]

/-- A complex tensor `U` has t-unitary lateral slices (`IsTUnitaryCols U`) if and only if every
Fourier slice `tFft U ξ` has unitary columns (`(tFft U ξ)ᴴ * tFft U ξ = 1`). -/
theorem isTUnitaryCols_iff_tFft [Fintype m] [DecidableEq n] {U : Fin p → Matrix m n ℂ} :
    IsTUnitaryCols U ↔ ∀ ξ : Fin p, (tFft U ξ)ᴴ * tFft U ξ = 1 := by
  rw [isTUnitaryCols_iff, ← tFft_inj]
  simp_rw [funext_iff, tFft_tMul, tFft_tConjTranspose, tFft_tIdentity]

/-- A real tensor `Q` has t-orthonormal lateral slices (`IsTOrthonormalCols Q`) if and only if
every Fourier slice `tFftReal Q ξ` has unitary columns (`(tFftReal Q ξ)ᴴ * tFftReal Q ξ = 1`). -/
theorem isTOrthonormalCols_iff_tFftReal [Fintype m] [DecidableEq n] {Q : Fin p → Matrix m n ℝ} :
    IsTOrthonormalCols Q ↔ ∀ ξ : Fin p, (tFftReal Q ξ)ᴴ * tFftReal Q ξ = 1 := by
  rw [isTOrthonormalCols_iff, ← tFftReal_inj]
  simp_rw [funext_iff, tFftReal_tMul, tFftReal_tTranspose, tFftReal_tIdentity]

/-- A square complex tensor `U` is t-unitary (`IsTUnitary U`) if and only if every Fourier slice
`tFft U ξ` lies in `Matrix.unitaryGroup m ℂ`. -/
theorem isTUnitary_iff_tFft_mem_unitaryGroup [Fintype m] [DecidableEq m]
    {U : Fin p → Matrix m m ℂ} :
    IsTUnitary U ↔ ∀ ξ : Fin p, tFft U ξ ∈ Matrix.unitaryGroup m ℂ := by
  rw [isTUnitary_iff]
  constructor
  · rintro ⟨_, h2⟩ ξ
    refine Matrix.mem_unitaryGroup_iff.mpr ?_
    simpa only [Matrix.star_eq_conjTranspose, ← tFft_tConjTranspose, ← tFft_tMul,
      tFft_tIdentity] using congrFun (congrArg tFft h2) ξ
  · intro h
    refine ⟨tFft_injective (funext fun ξ ↦ ?_), tFft_injective (funext fun ξ ↦ ?_)⟩
    · have h' := Matrix.mem_unitaryGroup_iff'.mp (h ξ)
      simpa only [Matrix.star_eq_conjTranspose, ← tFft_tConjTranspose, ← tFft_tMul,
        tFft_tIdentity] using h'
    · have h' := Matrix.mem_unitaryGroup_iff.mp (h ξ)
      simpa only [Matrix.star_eq_conjTranspose, ← tFft_tConjTranspose, ← tFft_tMul,
        tFft_tIdentity] using h'

/-- A square real tensor `Q` is t-orthogonal (`IsTOrthogonal Q`) if and only if every Fourier slice
`tFftReal Q ξ` lies in `Matrix.unitaryGroup m ℂ`. -/
theorem isTOrthogonal_iff_tFftReal_mem_unitaryGroup [Fintype m] [DecidableEq m]
    {Q : Fin p → Matrix m m ℝ} :
    IsTOrthogonal Q ↔ ∀ ξ : Fin p, tFftReal Q ξ ∈ Matrix.unitaryGroup m ℂ := by
  rw [isTOrthogonal_iff, ← tFftReal_inj, ← tFftReal_inj]
  constructor
  · rintro ⟨_, h2⟩ ξ
    refine Matrix.mem_unitaryGroup_iff.mpr ?_
    simpa only [Matrix.star_eq_conjTranspose, ← tFftReal_tTranspose, ← tFftReal_tMul,
      tFftReal_tIdentity] using congrFun h2 ξ
  · intro h
    refine ⟨funext fun ξ ↦ ?_, funext fun ξ ↦ ?_⟩
    · have h' := Matrix.mem_unitaryGroup_iff'.mp (h ξ)
      simpa only [Matrix.star_eq_conjTranspose, ← tFftReal_tTranspose, ← tFftReal_tMul,
        tFftReal_tIdentity] using h'
    · have h' := Matrix.mem_unitaryGroup_iff.mp (h ξ)
      simpa only [Matrix.star_eq_conjTranspose, ← tFftReal_tTranspose, ← tFftReal_tMul,
        tFftReal_tIdentity] using h'

/-- A complex rectangular tensor `D : Fin p → Matrix (Fin m') (Fin n') ℂ` is f-diagonal if and
only if every Fourier slice `tFft D ξ` is diagonal. -/
theorem isFDiagonal_iff_tFft {m' n' : ℕ} {D : Fin p → Matrix (Fin m') (Fin n') ℂ} :
    IsFDiagonal D ↔ ∀ ξ : Fin p, ∀ i : Fin m', ∀ j : Fin n', (i : ℕ) ≠ (j : ℕ) →
      tFft D ξ i j = 0 := by
  rw [isFDiagonal_iff]
  refine ⟨fun h ξ i j hij ↦ ?_, fun h k i j hij ↦ ?_⟩
  · rw [tFft_entry]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [h k i j hij, mul_zero]
  · rw [← tIfft_tFft D, tIfft_entry]
    have hsum : ∑ ξ : Fin p, ZMod.stdAddChar (ZMod.finEquiv p ξ * ZMod.finEquiv p k) *
        tFft D ξ i j = 0 :=
      Finset.sum_eq_zero fun ξ _ ↦ by rw [h ξ i j hij, mul_zero]
    rw [hsum, mul_zero]

/-- A real rectangular tensor `D : Fin p → Matrix (Fin m') (Fin n') ℝ` is f-diagonal if and only
if every Fourier slice `tFftReal D ξ` is diagonal. -/
theorem isFDiagonal_iff_tFftReal {m' n' : ℕ} {D : Fin p → Matrix (Fin m') (Fin n') ℝ} :
    IsFDiagonal D ↔ ∀ ξ : Fin p, ∀ i : Fin m', ∀ j : Fin n', (i : ℕ) ≠ (j : ℕ) →
      tFftReal D ξ i j = 0 := by
  have h1 : IsFDiagonal D ↔ IsFDiagonal (tComplexOfReal D) := by
    simp [isFDiagonal_iff, tComplexOfReal_apply]
  rw [h1, isFDiagonal_iff_tFft]
  rfl

end ConvolutionAndBridges

/-! ### 4. Parseval–Frobenius Plancherel identities -/

section Parseval

variable {m n : Type*} {p : ℕ} [NeZero p]

/-- **Complex Parseval trace inner-product identity**:
`∑ k : Fin p, ((X k)ᴴ * Y k).trace = (p : ℂ)⁻¹ * ∑ ξ : Fin p, ((tFft X ξ)ᴴ * tFft Y ξ).trace`. -/
theorem sum_trace_conjTranspose_mul_eq_tFft [Fintype m] [Fintype n]
    (X Y : Fin p → Matrix m n ℂ) :
    ∑ k : Fin p, ((X k)ᴴ * Y k).trace =
      (p : ℂ)⁻¹ * ∑ ξ : Fin p, ((tFft X ξ)ᴴ * tFft Y ξ).trace := by
  have h0 : tMul (tConjTranspose X) Y 0 = ∑ k : Fin p, (X k)ᴴ * Y k := by
    simp [tMul_apply, tConjTranspose_apply]
  have hinv : tMul (tConjTranspose X) Y 0 =
      (p : ℂ)⁻¹ • ∑ ξ : Fin p, (tFft X ξ)ᴴ * tFft Y ξ := by
    conv_lhs => rw [← tIfft_tFft (tMul (tConjTranspose X) Y), tIfft_apply_zero]
    simp [tFft_tMul, tFft_tConjTranspose]
  calc
    ∑ k : Fin p, ((X k)ᴴ * Y k).trace
      = (∑ k : Fin p, (X k)ᴴ * Y k).trace := (trace_sum _ _).symm
    _ = ((p : ℂ)⁻¹ • ∑ ξ : Fin p, (tFft X ξ)ᴴ * tFft Y ξ).trace := by rw [← h0, hinv]
    _ = (p : ℂ)⁻¹ * ∑ ξ : Fin p, ((tFft X ξ)ᴴ * tFft Y ξ).trace := by
        rw [trace_smul, smul_eq_mul, trace_sum]

open scoped Matrix.Norms.Frobenius InnerProductSpace in
/-- **Complex Parseval–Frobenius norm identity**:
`∑ k : Fin p, ‖X k‖ ^ 2 = (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖tFft X ξ‖ ^ 2`. -/
theorem sum_frobenius_norm_sq_eq_tFft [Fintype m] [Fintype n] (X : Fin p → Matrix m n ℂ) :
    ∑ k : Fin p, ‖X k‖ ^ 2 = (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖tFft X ξ‖ ^ 2 := by
  have hC := sum_trace_conjTranspose_mul_eq_tFft X X
  have hnorm (A : Matrix m n ℂ) : (Aᴴ * A).trace = ((‖A‖ ^ 2 : ℝ) : ℂ) := by
    rw [← frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
    simp
  simp_rw [hnorm] at hC
  have hre := congrArg Complex.re hC
  have him : ((p : ℂ)⁻¹).im = 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
  have hre_p : ((p : ℂ)⁻¹).re = (p : ℝ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
  rw [Complex.re_sum, Complex.mul_re, him, zero_mul, sub_zero, hre_p, Complex.re_sum] at hre
  simpa only [Complex.ofReal_re] using hre

/-- **Real Parseval inner-product identity**:
`tFrobInner X Y = (p : ℝ)⁻¹ * ∑ ξ : Fin p, RCLike.re ((tFftReal X ξ)ᴴ * tFftReal Y ξ).trace`. -/
theorem tFrobInner_eq_tFftReal [Fintype m] [Fintype n] (X Y : Fin p → Matrix m n ℝ) :
    tFrobInner X Y =
      (p : ℝ)⁻¹ * ∑ ξ : Fin p, RCLike.re ((tFftReal X ξ)ᴴ * tFftReal Y ξ).trace := by
  have hre : tFrobInner X Y =
      (∑ k : Fin p, ((tComplexOfReal X k)ᴴ * tComplexOfReal Y k).trace).re := by
    rw [tFrobInner_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [trace, Complex.re_sum]
    simp_rw [diag_apply, Matrix.mul_apply, conjTranspose_apply, tComplexOfReal_apply,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.re_sum,
      Complex.ofReal_re]
    exact Finset.sum_comm
  rw [hre, sum_trace_conjTranspose_mul_eq_tFft, Complex.mul_re]
  have him : ((p : ℂ)⁻¹).im = 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
  have hre_p : ((p : ℂ)⁻¹).re = (p : ℝ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
  rw [him, zero_mul, sub_zero, hre_p, Complex.re_sum]
  rfl

open scoped Matrix.Norms.Frobenius in
/-- **Real Parseval–Frobenius identity (Eq. `eq_fou`)**:
`tFrobNormSq X = (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖tFftReal X ξ‖ ^ 2`. -/
theorem tFrobNormSq_eq_sum_frobenius_norm_sq_tFftReal [Fintype m] [Fintype n]
    (X : Fin p → Matrix m n ℝ) :
    tFrobNormSq X = (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖tFftReal X ξ‖ ^ 2 := by
  have hnorm : ∑ k : Fin p, ‖tComplexOfReal X k‖ ^ 2 = ∑ k : Fin p, ‖X k‖ ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [frobenius_norm_sq_eq_sum_normSq]
    open scoped InnerProductSpace in
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    simp [Complex.normSq_ofReal]
  rw [tFrobNormSq_eq_sum_frobenius_norm_sq, ← hnorm, sum_frobenius_norm_sq_eq_tFft, tFftReal_def]

end Parseval

/-! ### 5. Concrete `p = 3` (`2 × 2 × 3`) Fourier and Parseval witness -/

section Witnesses

open scoped Matrix.Norms.Frobenius in
/-- **Non-real conjugate-paired frequency slices and Parseval verification at `p = 3`**:
on `X : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ` with `X 0 = 1`, `X 1 = [[2, 0], [0, 0]]`, and
`X 2 = [[0, 1], [0, 0]]`, `tFftReal X` is conjugate symmetric, `tFftReal X 0` is real,
`tFftReal X 1 0 0` has nonzero imaginary part, `tFftReal X 2 = (tFftReal X 1).map star`, and
both sides of the Parseval identity equal `7`. -/
theorem exists_isConjSymmFreq_nonreal_slice_parseval_fin_three :
    ∃ X : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ,
      IsConjSymmFreq (tFftReal X) ∧
      (∀ i j : Fin 2, (tFftReal X 0 i j).im = 0) ∧
      (tFftReal X 1 0 0).im ≠ 0 ∧
      tFftReal X 2 = (tFftReal X 1).map star ∧
      tFrobNormSq X = 7 ∧
      (3 : ℝ)⁻¹ * ∑ ξ : Fin 3, ‖tFftReal X ξ‖ ^ 2 = 7 := by
  let X : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ match k with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else 0
    | ⟨2, _⟩ => Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  have hcs : IsConjSymmFreq (tFftReal X) := isConjSymmFreq_tFftReal X
  have h0_im : ∀ i j : Fin 2, (tFftReal X 0 i j).im = 0 := by
    intro i j
    rw [tFftReal_apply_zero]
    simp
  have h21 : tFftReal X 2 = (tFftReal X 1).map star := by
    simpa [show (-1 : Fin 3) = 2 from rfl] using hcs 1
  have h100_im : (tFftReal X 1 0 0).im ≠ 0 := by
    rw [tFftReal_def, tFft_entry, Fin.sum_univ_three]
    have hs1 : ZMod.stdAddChar (-(ZMod.finEquiv 3 1 * ZMod.finEquiv 3 1)) =
        Complex.exp (-2 * Real.pi * Complex.I / 3) := by
      have hz : -(ZMod.finEquiv 3 1 * ZMod.finEquiv 3 1) = ((-1 : ℤ) : ZMod 3) := by decide
      rw [hz, ZMod.stdAddChar_coe]
      push_cast; congr 1; ring
    have hs1_im : (ZMod.stdAddChar (-(ZMod.finEquiv 3 1 * ZMod.finEquiv 3 1))).im =
        -Real.sqrt 3 / 2 := by
      rw [hs1]
      have harg : -2 * Real.pi * Complex.I / 3 = ((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_im, Complex.I_re, Real.sin_neg,
        show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
        Real.sin_pi_sub, Real.sin_pi_div_three]
      ring
    simp only [tComplexOfReal_apply, Fin.isValue, X, Matrix.one_apply_eq, Complex.ofReal_one,
      Matrix.of_apply, and_self, ↓reduceIte, Complex.ofReal_ofNat]
    simp only [Fin.isValue, Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, hs1_im]
    norm_num [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]
  have hfrob : tFrobNormSq X = 7 := by
    rw [tFrobNormSq_def, tFrobInner_def, Fin.sum_univ_three]
    norm_num [Fin.sum_univ_two, X, Matrix.one_apply]
  have hparseval : (3 : ℝ)⁻¹ * ∑ ξ : Fin 3, ‖tFftReal X ξ‖ ^ 2 = 7 := by
    have h := tFrobNormSq_eq_sum_frobenius_norm_sq_tFftReal X
    linarith
  exact ⟨X, hcs, h0_im, h100_im, h21, hfrob, hparseval⟩

end Witnesses

end Matrix
