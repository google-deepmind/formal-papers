module

public import PaperLib.Analysis.Matrix.PencilInertia
public import Mathlib.Analysis.InnerProductSpace.SingularValues

import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer.MinMax
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Sylvester's Law of Inertia and Ostrowski's Congruence Eigenvalue Theorem

This module develops the full inertia triple `(negInertia, zeroInertia, posInertia)` for Hermitian
matrices over `[RCLike 𝕜]`, Sylvester's law of inertia for `*`-congruence and real congruence, and
Ostrowski's quantitative eigenvalue-ratio theorem bounding every ordered eigenvalue of `S * B * Sᴴ`
between the squared extremal singular values of `S` times the corresponding eigenvalue of `B`.

## Main declarations

- **Zero inertia and full inertia triple**:
  `Matrix.IsHermitian.zeroInertia`, `Matrix.IsHermitian.zeroInertia_def`,
  `Matrix.IsHermitian.zeroInertia_eq_nullity`, `Matrix.IsHermitian.zeroInertia_congr_eq`,
  `Matrix.IsHermitian.zeroInertia_neg`, `Matrix.IsHermitian.zeroInertia_map_algebraMap_real`,
  `Matrix.IsHermitian.posInertia_map_algebraMap_real`,
  `Matrix.IsHermitian.negInertia_map_algebraMap_real`,
  `Matrix.IsHermitian.inertiaTriple`, `Matrix.IsHermitian.inertiaTriple_def`,
  `Matrix.IsHermitian.inertiaTriple_fst`, `Matrix.IsHermitian.inertiaTriple_snd_fst`,
  `Matrix.IsHermitian.inertiaTriple_snd_snd`, `Matrix.IsHermitian.inertiaTriple_congr_eq`,
  `Matrix.IsHermitian.negInertia_add_zeroInertia_add_posInertia`,
  `Matrix.IsHermitian.signature_eq_inertiaTriple`, `Matrix.IsHermitian.zeroInertia_diagonal`,
  `Matrix.IsHermitian.inertiaTriple_diagonal`.
- **Sylvester's law of inertia for the full triple**:
  `Matrix.IsHermitian.posInertia_conjTranspose_mul_mul`,
  `Matrix.IsHermitian.posInertia_transpose_mul_mul`,
  `Matrix.IsHermitian.posInertia_mul_mul_transpose`,
  `Matrix.IsHermitian.zeroInertia_congr`,
  `Matrix.IsHermitian.zeroInertia_conjTranspose_mul_mul`,
  `Matrix.IsHermitian.zeroInertia_transpose_mul_mul`,
  `Matrix.IsHermitian.zeroInertia_mul_mul_transpose`,
  `Matrix.IsHermitian.inertiaTriple_congr`,
  `Matrix.IsHermitian.inertiaTriple_conjTranspose_mul_mul`,
  `Matrix.IsHermitian.inertiaTriple_transpose_mul_mul`,
  `Matrix.IsHermitian.inertiaTriple_mul_mul_transpose`, together with `IsUnit S` overloads
  `*_of_isUnit`.
- **Singular-value Rayleigh bounds and Ostrowski's congruence eigenvalue theorem**:
  `Matrix.sq_singularValue_last_mul_sq_norm_le_sq_norm_conjTranspose_toEuclideanLin`,
  `Matrix.sq_norm_conjTranspose_toEuclideanLin_le_sq_singularValue_zero_mul_sq_norm`,
  `Matrix.singularValue_last_pos_of_isUnit_det`,
  `Matrix.IsHermitian.eigenvaluesInc_mul_mul_conjTranspose_of_nonneg`,
  `Matrix.IsHermitian.eigenvaluesInc_mul_mul_conjTranspose_of_nonpos`,
  `Matrix.IsHermitian.exists_ostrowski_eigenvaluesInc`,
  `Matrix.IsHermitian.exists_ostrowski_eigenvalues₀`,
  `Matrix.IsHermitian.exists_ostrowski_eigenvaluesInc_real`,
  `Matrix.IsHermitian.exists_ostrowski_diagonal_sqrt_eigenvaluesInc`.
- **Concrete `Fin 2` non-vacuity and sharpness witnesses**:
  `Matrix.exists_ostrowski_and_inertia_fin_two_witness`,
  `Matrix.exists_singular_congruence_inertia_drop_fin_two`.

## References

* Santanu Mandal, Ranjit Mehatari, *Spectral properties of $\mathcal{C}$-graphs*,
  arXiv:2212.07319 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset InnerProductSpace Matrix

namespace Matrix

/-! ### 1. Zero Inertia, Inertia Triple, and Sylvester's Law of Inertia -/

namespace IsHermitian

section InertiaTriple

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] {A : Matrix ι ι 𝕜}

private lemma posInertia_congr_eq {A B : Matrix ι ι 𝕜} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) : hA.posInertia = hB.posInertia := by
  subst h; rfl

/-- The zero index of inertia of a Hermitian matrix `A`: the number of zero eigenvalues of `A`,
counted with multiplicity. -/
noncomputable def zeroInertia (hA : A.IsHermitian) : ℕ := by
  classical exact #{i : ι | hA.eigenvalues i = 0}

/-- Definitional expansion of `Matrix.IsHermitian.zeroInertia` in terms of `hA.eigenvalues`. -/
theorem zeroInertia_def [DecidableEq ι] (hA : A.IsHermitian) :
    hA.zeroInertia = #{i : ι | hA.eigenvalues i = 0} := by
  rw [zeroInertia]; congr!

/-- The zero index of inertia of a Hermitian matrix equals its nullity. -/
@[simp, grind =]
theorem zeroInertia_eq_nullity (hA : A.IsHermitian) : hA.zeroInertia = A.nullity := by
  classical
  rw [hA.zeroInertia_def, hA.card_eigenvalues_eq_zero]

/-- `IsHermitian.zeroInertia` depends only on the matrix, not on the proof of Hermiticity. -/
theorem zeroInertia_congr_eq {A B : Matrix ι ι 𝕜} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) : hA.zeroInertia = hB.zeroInertia := by
  subst h; rfl

/-- `zeroInertia` equals the number of zero entries in `eigenvaluesInc`. -/
theorem zeroInertia_eq_card_eigenvaluesInc [DecidableEq ι] (hA : A.IsHermitian) :
    hA.zeroInertia = #{i : Fin (Fintype.card ι) | hA.eigenvaluesInc i = 0} := by
  rw [hA.zeroInertia_def, hA.card_eigenvalues_eq_card_eigenvaluesInc (fun x ↦ x = 0)]

/-- The zero matrix has zero inertia equal to `Fintype.card ι`. -/
@[grind =]
theorem zeroInertia_zero :
    (Matrix.isHermitian_zero : (0 : Matrix ι ι 𝕜).IsHermitian).zeroInertia = Fintype.card ι := by
  rw [zeroInertia_eq_nullity, Matrix.nullity_zero]

/-- Any Hermitian matrix on an empty index type has zero inertia `0`. -/
@[grind =]
theorem zeroInertia_of_isEmpty [IsEmpty ι] (hA : A.IsHermitian) : hA.zeroInertia = 0 := by
  rw [zeroInertia_eq_nullity, Matrix.nullity_of_isEmpty]

/-- Negating a Hermitian matrix preserves its zero inertia. -/
@[grind =]
theorem zeroInertia_neg (hA : A.IsHermitian) : hA.neg.zeroInertia = hA.zeroInertia := by
  rw [zeroInertia_eq_nullity, zeroInertia_eq_nullity, Matrix.nullity_neg]

/-- Lifting a real symmetric matrix to `𝕜` via `algebraMap ℝ 𝕜` preserves `zeroInertia`. -/
@[grind =]
theorem zeroInertia_map_algebraMap_real {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (hA.map_algebraMap_real (𝕜 := 𝕜)).zeroInertia = hA.zeroInertia := by
  classical
  rw [zeroInertia_def, zeroInertia_def, hA.eigenvalues_map_algebraMap_real (𝕜 := 𝕜)]

/-- Lifting a real symmetric matrix to `𝕜` via `algebraMap ℝ 𝕜` preserves `posInertia`. -/
@[grind =]
theorem posInertia_map_algebraMap_real {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (hA.map_algebraMap_real (𝕜 := 𝕜)).posInertia = hA.posInertia := by
  classical
  rw [posInertia_def, posInertia_def, hA.eigenvalues_map_algebraMap_real (𝕜 := 𝕜)]

/-- Lifting a real symmetric matrix to `𝕜` via `algebraMap ℝ 𝕜` preserves `negInertia`. -/
@[grind =]
theorem negInertia_map_algebraMap_real {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (hA.map_algebraMap_real (𝕜 := 𝕜)).negInertia = hA.negInertia := by
  classical
  rw [negInertia_def, negInertia_def, hA.eigenvalues_map_algebraMap_real (𝕜 := 𝕜)]

/-- The full inertia triple `(negInertia, zeroInertia, posInertia)` of a Hermitian matrix `A`. -/
noncomputable def inertiaTriple (hA : A.IsHermitian) : ℕ × ℕ × ℕ :=
  (hA.negInertia, hA.zeroInertia, hA.posInertia)

/-- Definitional expansion of `Matrix.IsHermitian.inertiaTriple`. -/
theorem inertiaTriple_def (hA : A.IsHermitian) :
    hA.inertiaTriple = (hA.negInertia, hA.zeroInertia, hA.posInertia) :=
  rfl

/-- The first component of `hA.inertiaTriple` is `hA.negInertia`. -/
@[simp, grind =]
theorem inertiaTriple_fst (hA : A.IsHermitian) : hA.inertiaTriple.1 = hA.negInertia := rfl

/-- The second component of `hA.inertiaTriple` is `hA.zeroInertia`. -/
@[simp, grind =]
theorem inertiaTriple_snd_fst (hA : A.IsHermitian) :
    hA.inertiaTriple.2.1 = hA.zeroInertia := rfl

/-- The third component of `hA.inertiaTriple` is `hA.posInertia`. -/
@[simp, grind =]
theorem inertiaTriple_snd_snd (hA : A.IsHermitian) :
    hA.inertiaTriple.2.2 = hA.posInertia := rfl

/-- `IsHermitian.inertiaTriple` depends only on the matrix, not on the proof of Hermiticity. -/
theorem inertiaTriple_congr_eq {A B : Matrix ι ι 𝕜} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) : hA.inertiaTriple = hB.inertiaTriple := by
  subst h; rfl

/-- The three inertia indices of a Hermitian matrix sum to the matrix order `Fintype.card ι`. -/
theorem negInertia_add_zeroInertia_add_posInertia (hA : A.IsHermitian) :
    hA.negInertia + hA.zeroInertia + hA.posInertia = Fintype.card ι := by
  have h := hA.posInertia_add_negInertia_add_nullity
  rw [← hA.zeroInertia_eq_nullity] at h
  omega

/-- The Hermitian signature equals `posInertia - negInertia` read off from `inertiaTriple`. -/
theorem signature_eq_inertiaTriple (hA : A.IsHermitian) :
    hA.signature = (hA.inertiaTriple.2.2 : ℤ) - hA.inertiaTriple.1 :=
  hA.signature_eq_posInertia_sub_negInertia

/-- The zero matrix has inertia triple `(0, Fintype.card ι, 0)`. -/
@[simp, grind =]
theorem inertiaTriple_zero :
    (Matrix.isHermitian_zero : (0 : Matrix ι ι 𝕜).IsHermitian).inertiaTriple =
      (0, Fintype.card ι, 0) := by
  simp [inertiaTriple_def]

/-- Any Hermitian matrix on an empty index type has inertia triple `(0, 0, 0)`. -/
@[simp, grind =]
theorem inertiaTriple_of_isEmpty [IsEmpty ι] (hA : A.IsHermitian) :
    hA.inertiaTriple = (0, 0, 0) := by
  simp [inertiaTriple_def]

/-- Negating a Hermitian matrix swaps `negInertia` and `posInertia` while preserving
`zeroInertia`. -/
@[simp, grind =]
theorem inertiaTriple_neg (hA : A.IsHermitian) :
    hA.neg.inertiaTriple = (hA.posInertia, hA.zeroInertia, hA.negInertia) := by
  rw [inertiaTriple_def, hA.negInertia_neg, hA.zeroInertia_neg, hA.posInertia_neg]

/-- Lifting a real symmetric matrix to `𝕜` via `algebraMap ℝ 𝕜` preserves `inertiaTriple`. -/
@[grind =]
theorem inertiaTriple_map_algebraMap_real {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (hA.map_algebraMap_real (𝕜 := 𝕜)).inertiaTriple = hA.inertiaTriple := by
  rw [inertiaTriple_def, inertiaTriple_def, hA.negInertia_map_algebraMap_real,
    hA.zeroInertia_map_algebraMap_real, hA.posInertia_map_algebraMap_real]

end InertiaTriple

section Sylvester

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- **Sylvester's law of inertia (`Sᴴ * B * S`)**: invertible right `*`-congruence preserves
`posInertia`. -/
theorem posInertia_conjTranspose_mul_mul {B S : Matrix ι ι 𝕜}
    (hS : IsUnit S.det) (hB : B.IsHermitian) :
    (isHermitian_conjTranspose_mul_mul S hB).posInertia = hB.posInertia := by
  have hSH : IsUnit Sᴴ.det := by rw [det_conjTranspose]; exact hS.star
  rw [posInertia_congr_eq (by rw [conjTranspose_conjTranspose])
    (isHermitian_conjTranspose_mul_mul S hB) (isHermitian_mul_mul_conjTranspose Sᴴ hB)]
  exact hB.posInertia_congr hSH

/-- **Sylvester's law of inertia (`Sᵀ * B * S`)**: invertible right real congruence preserves
`posInertia`. -/
theorem posInertia_transpose_mul_mul {B S : Matrix ι ι ℝ}
    (hS : IsUnit S.det) (hB : B.IsHermitian) :
    (isHermitian_transpose_mul_mul S hB).posInertia = hB.posInertia :=
  (posInertia_congr_eq (by rw [conjTranspose_eq_transpose_of_trivial])
    _ (isHermitian_conjTranspose_mul_mul S hB)).trans (posInertia_conjTranspose_mul_mul hS hB)

/-- **Sylvester's law of inertia (`S * B * Sᵀ`)**: invertible left real congruence preserves
`posInertia`. -/
theorem posInertia_mul_mul_transpose {B S : Matrix ι ι ℝ}
    (hS : IsUnit S.det) (hB : B.IsHermitian) :
    (isHermitian_mul_mul_transpose S hB).posInertia = hB.posInertia :=
  (posInertia_congr_eq (by rw [conjTranspose_eq_transpose_of_trivial])
    _ (isHermitian_mul_mul_conjTranspose S hB)).trans (hB.posInertia_congr hS)

/-- **Sylvester's law of inertia (`S * B * Sᴴ`)**: invertible left `*`-congruence preserves
`zeroInertia`. -/
theorem zeroInertia_congr {B S : Matrix ι ι 𝕜}
    (hS : IsUnit S.det) (hB : B.IsHermitian) :
    (isHermitian_mul_mul_conjTranspose S hB).zeroInertia = hB.zeroInertia := by
  have hSH : IsUnit Sᴴ.det := by rw [det_conjTranspose]; exact hS.star
  rw [zeroInertia_eq_nullity, zeroInertia_eq_nullity, Matrix.nullity_congr hS hSH B]

/-- **Sylvester's law of inertia (`Sᴴ * B * S`)**: invertible right `*`-congruence preserves
`zeroInertia`. -/
theorem zeroInertia_conjTranspose_mul_mul {B S : Matrix ι ι 𝕜}
    (hS : IsUnit S.det) (hB : B.IsHermitian) :
    (isHermitian_conjTranspose_mul_mul S hB).zeroInertia = hB.zeroInertia := by
  have hSH : IsUnit Sᴴ.det := by rw [det_conjTranspose]; exact hS.star
  rw [zeroInertia_eq_nullity, zeroInertia_eq_nullity, Matrix.nullity_congr hSH hS B]

/-- **Sylvester's law of inertia (`Sᵀ * B * S`)**: invertible right real congruence preserves
`zeroInertia`. -/
theorem zeroInertia_transpose_mul_mul {B S : Matrix ι ι ℝ}
    (hS : IsUnit S.det) (hB : B.IsHermitian) :
    (isHermitian_transpose_mul_mul S hB).zeroInertia = hB.zeroInertia :=
  (zeroInertia_congr_eq (by rw [conjTranspose_eq_transpose_of_trivial])
    _ (isHermitian_conjTranspose_mul_mul S hB)).trans (zeroInertia_conjTranspose_mul_mul hS hB)

/-- **Sylvester's law of inertia (`S * B * Sᵀ`)**: invertible left real congruence preserves
`zeroInertia`. -/
theorem zeroInertia_mul_mul_transpose {B S : Matrix ι ι ℝ}
    (hS : IsUnit S.det) (hB : B.IsHermitian) :
    (isHermitian_mul_mul_transpose S hB).zeroInertia = hB.zeroInertia :=
  (zeroInertia_congr_eq (by rw [conjTranspose_eq_transpose_of_trivial])
    _ (isHermitian_mul_mul_conjTranspose S hB)).trans (zeroInertia_congr hS hB)

/-- **Sylvester's law of inertia (`S * B * Sᴴ`)**: invertible left `*`-congruence preserves the
full inertia triple. -/
theorem inertiaTriple_congr {B S : Matrix ι ι 𝕜}
    (hS : IsUnit S.det) (hB : B.IsHermitian) :
    (isHermitian_mul_mul_conjTranspose S hB).inertiaTriple = hB.inertiaTriple := by
  rw [inertiaTriple_def, inertiaTriple_def, hB.negInertia_congr hS,
    zeroInertia_congr hS hB, hB.posInertia_congr hS]

/-- **Sylvester's law of inertia (`Sᴴ * B * S`)**: invertible right `*`-congruence preserves the
full inertia triple. -/
theorem inertiaTriple_conjTranspose_mul_mul {B S : Matrix ι ι 𝕜}
    (hS : IsUnit S.det) (hB : B.IsHermitian) :
    (isHermitian_conjTranspose_mul_mul S hB).inertiaTriple = hB.inertiaTriple := by
  rw [inertiaTriple_def, inertiaTriple_def, hB.negInertia_conjTranspose_mul_mul hS,
    zeroInertia_conjTranspose_mul_mul hS hB, posInertia_conjTranspose_mul_mul hS hB]

/-- **Sylvester's law of inertia (`Sᵀ * B * S`)**: invertible right real congruence preserves the
full inertia triple. -/
theorem inertiaTriple_transpose_mul_mul {B S : Matrix ι ι ℝ}
    (hS : IsUnit S.det) (hB : B.IsHermitian) :
    (isHermitian_transpose_mul_mul S hB).inertiaTriple = hB.inertiaTriple := by
  rw [inertiaTriple_def, inertiaTriple_def, hB.negInertia_transpose_mul_mul hS,
    zeroInertia_transpose_mul_mul hS hB, posInertia_transpose_mul_mul hS hB]

/-- **Sylvester's law of inertia (`S * B * Sᵀ`)**: invertible left real congruence preserves the
full inertia triple. -/
theorem inertiaTriple_mul_mul_transpose {B S : Matrix ι ι ℝ}
    (hS : IsUnit S.det) (hB : B.IsHermitian) :
    (isHermitian_mul_mul_transpose S hB).inertiaTriple = hB.inertiaTriple := by
  rw [inertiaTriple_def, inertiaTriple_def, hB.negInertia_mul_mul_transpose hS,
    zeroInertia_mul_mul_transpose hS hB, posInertia_mul_mul_transpose hS hB]

/-- Invertible left `*`-congruence (`IsUnit S`) preserves `posInertia`. -/
theorem posInertia_congr_of_isUnit {B S : Matrix ι ι 𝕜} (hS : IsUnit S) (hB : B.IsHermitian) :
    (isHermitian_mul_mul_conjTranspose S hB).posInertia = hB.posInertia :=
  hB.posInertia_congr ((Matrix.isUnit_iff_isUnit_det S).mp hS)

/-- Invertible right `*`-congruence (`IsUnit S`) preserves `posInertia`. -/
theorem posInertia_conjTranspose_mul_mul_of_isUnit {B S : Matrix ι ι 𝕜}
    (hS : IsUnit S) (hB : B.IsHermitian) :
    (isHermitian_conjTranspose_mul_mul S hB).posInertia = hB.posInertia :=
  posInertia_conjTranspose_mul_mul ((Matrix.isUnit_iff_isUnit_det S).mp hS) hB

/-- Invertible right real congruence (`IsUnit S`) preserves `posInertia`. -/
theorem posInertia_transpose_mul_mul_of_isUnit {B S : Matrix ι ι ℝ}
    (hS : IsUnit S) (hB : B.IsHermitian) :
    (isHermitian_transpose_mul_mul S hB).posInertia = hB.posInertia :=
  posInertia_transpose_mul_mul ((Matrix.isUnit_iff_isUnit_det S).mp hS) hB

/-- Invertible left real congruence (`IsUnit S`) preserves `posInertia`. -/
theorem posInertia_mul_mul_transpose_of_isUnit {B S : Matrix ι ι ℝ}
    (hS : IsUnit S) (hB : B.IsHermitian) :
    (isHermitian_mul_mul_transpose S hB).posInertia = hB.posInertia :=
  posInertia_mul_mul_transpose ((Matrix.isUnit_iff_isUnit_det S).mp hS) hB

/-- Invertible left `*`-congruence (`IsUnit S`) preserves `negInertia`. -/
theorem negInertia_congr_of_isUnit {B S : Matrix ι ι 𝕜} (hS : IsUnit S) (hB : B.IsHermitian) :
    (isHermitian_mul_mul_conjTranspose S hB).negInertia = hB.negInertia :=
  hB.negInertia_congr ((Matrix.isUnit_iff_isUnit_det S).mp hS)

/-- Invertible right `*`-congruence (`IsUnit S`) preserves `negInertia`. -/
theorem negInertia_conjTranspose_mul_mul_of_isUnit {B S : Matrix ι ι 𝕜}
    (hS : IsUnit S) (hB : B.IsHermitian) :
    (isHermitian_conjTranspose_mul_mul S hB).negInertia = hB.negInertia :=
  hB.negInertia_conjTranspose_mul_mul ((Matrix.isUnit_iff_isUnit_det S).mp hS)

/-- Invertible right real congruence (`IsUnit S`) preserves `negInertia`. -/
theorem negInertia_transpose_mul_mul_of_isUnit {B S : Matrix ι ι ℝ}
    (hS : IsUnit S) (hB : B.IsHermitian) :
    (isHermitian_transpose_mul_mul S hB).negInertia = hB.negInertia :=
  hB.negInertia_transpose_mul_mul ((Matrix.isUnit_iff_isUnit_det S).mp hS)

/-- Invertible left real congruence (`IsUnit S`) preserves `negInertia`. -/
theorem negInertia_mul_mul_transpose_of_isUnit {B S : Matrix ι ι ℝ}
    (hS : IsUnit S) (hB : B.IsHermitian) :
    (isHermitian_mul_mul_transpose S hB).negInertia = hB.negInertia :=
  hB.negInertia_mul_mul_transpose ((Matrix.isUnit_iff_isUnit_det S).mp hS)

/-- Invertible left `*`-congruence (`IsUnit S`) preserves `zeroInertia`. -/
theorem zeroInertia_congr_of_isUnit {B S : Matrix ι ι 𝕜} (hS : IsUnit S) (hB : B.IsHermitian) :
    (isHermitian_mul_mul_conjTranspose S hB).zeroInertia = hB.zeroInertia :=
  zeroInertia_congr ((Matrix.isUnit_iff_isUnit_det S).mp hS) hB

/-- Invertible right `*`-congruence (`IsUnit S`) preserves `zeroInertia`. -/
theorem zeroInertia_conjTranspose_mul_mul_of_isUnit {B S : Matrix ι ι 𝕜}
    (hS : IsUnit S) (hB : B.IsHermitian) :
    (isHermitian_conjTranspose_mul_mul S hB).zeroInertia = hB.zeroInertia :=
  zeroInertia_conjTranspose_mul_mul ((Matrix.isUnit_iff_isUnit_det S).mp hS) hB

/-- Invertible right real congruence (`IsUnit S`) preserves `zeroInertia`. -/
theorem zeroInertia_transpose_mul_mul_of_isUnit {B S : Matrix ι ι ℝ}
    (hS : IsUnit S) (hB : B.IsHermitian) :
    (isHermitian_transpose_mul_mul S hB).zeroInertia = hB.zeroInertia :=
  zeroInertia_transpose_mul_mul ((Matrix.isUnit_iff_isUnit_det S).mp hS) hB

/-- Invertible left real congruence (`IsUnit S`) preserves `zeroInertia`. -/
theorem zeroInertia_mul_mul_transpose_of_isUnit {B S : Matrix ι ι ℝ}
    (hS : IsUnit S) (hB : B.IsHermitian) :
    (isHermitian_mul_mul_transpose S hB).zeroInertia = hB.zeroInertia :=
  zeroInertia_mul_mul_transpose ((Matrix.isUnit_iff_isUnit_det S).mp hS) hB

/-- Invertible left `*`-congruence (`IsUnit S`) preserves `inertiaTriple`. -/
theorem inertiaTriple_congr_of_isUnit {B S : Matrix ι ι 𝕜} (hS : IsUnit S) (hB : B.IsHermitian) :
    (isHermitian_mul_mul_conjTranspose S hB).inertiaTriple = hB.inertiaTriple :=
  inertiaTriple_congr ((Matrix.isUnit_iff_isUnit_det S).mp hS) hB

/-- Invertible right `*`-congruence (`IsUnit S`) preserves `inertiaTriple`. -/
theorem inertiaTriple_conjTranspose_mul_mul_of_isUnit {B S : Matrix ι ι 𝕜}
    (hS : IsUnit S) (hB : B.IsHermitian) :
    (isHermitian_conjTranspose_mul_mul S hB).inertiaTriple = hB.inertiaTriple :=
  inertiaTriple_conjTranspose_mul_mul ((Matrix.isUnit_iff_isUnit_det S).mp hS) hB

/-- Invertible right real congruence (`IsUnit S`) preserves `inertiaTriple`. -/
theorem inertiaTriple_transpose_mul_mul_of_isUnit {B S : Matrix ι ι ℝ}
    (hS : IsUnit S) (hB : B.IsHermitian) :
    (isHermitian_transpose_mul_mul S hB).inertiaTriple = hB.inertiaTriple :=
  inertiaTriple_transpose_mul_mul ((Matrix.isUnit_iff_isUnit_det S).mp hS) hB

/-- Invertible left real congruence (`IsUnit S`) preserves `inertiaTriple`. -/
theorem inertiaTriple_mul_mul_transpose_of_isUnit {B S : Matrix ι ι ℝ}
    (hS : IsUnit S) (hB : B.IsHermitian) :
    (isHermitian_mul_mul_transpose S hB).inertiaTriple = hB.inertiaTriple :=
  inertiaTriple_mul_mul_transpose ((Matrix.isUnit_iff_isUnit_det S).mp hS) hB

/-- The zero inertia of a real-valued diagonal matrix counts its zero diagonal entries. -/
theorem zeroInertia_diagonal {d : ι → ℝ} :
    (Matrix.isHermitian_diagonal_of_self_adjoint (fun i ↦ (d i : 𝕜))
      (by ext i; simp)).zeroInertia = #{i : ι | d i = 0} := by
  classical
  rw [zeroInertia_eq_nullity, Matrix.nullity_diagonal]
  refine Finset.card_bij (fun i _ ↦ i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ h)
    (fun i hi ↦ ⟨i, ?_, rfl⟩) <;>
  simpa [RCLike.ofReal_eq_zero] using hi

/-- The inertia triple of a real-valued diagonal matrix counts its negative, zero, and positive
diagonal entries. -/
@[simp]
theorem inertiaTriple_diagonal {d : ι → ℝ} :
    (Matrix.isHermitian_diagonal_of_self_adjoint (fun i ↦ (d i : 𝕜))
      (by ext i; simp)).inertiaTriple =
      (#{i : ι | d i < 0}, #{i : ι | d i = 0}, #{i : ι | 0 < d i}) := by
  rw [inertiaTriple_def, negInertia_diagonal, zeroInertia_diagonal, posInertia_diagonal]

end Sylvester

end IsHermitian

/-! ### 2. Singular-Value Rayleigh Bounds and Ostrowski's Congruence Theorem -/

section SingularValueRayleigh

private lemma sq_norm_conjTranspose_toEuclideanLin_eq_sum_sq_singularValues
    {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι 𝕜) (y : EuclideanSpace 𝕜 ι) :
    ‖(toEuclideanLin Sᴴ) y‖ ^ 2 =
      ∑ i : Fin (Fintype.card ι),
        (toEuclideanLin S).singularValues i ^ 2 *
          ‖((toEuclideanLin Sᴴ).isSymmetric_adjoint_comp_self.eigenvectorBasis
            finrank_euclideanSpace).repr y i‖ ^ 2 := by
  set T := toEuclideanLin Sᴴ
  have hnorm : ‖T y‖ ^ 2 = RCLike.re ⟪(T.adjoint ∘ₗ T) y, y⟫_𝕜 := by
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [hnorm, T.isSymmetric_adjoint_comp_self.re_inner_apply_self_eq_sum_eigenvalues_mul_sq
    finrank_euclideanSpace y]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← T.sq_singularValues_fin finrank_euclideanSpace i,
    show T = (toEuclideanLin S).adjoint from toEuclideanLin_conjTranspose_eq_adjoint S,
    LinearMap.singularValues_adjoint]

private lemma sum_sq_norm_repr_eigenvectorBasis
    {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι 𝕜) (y : EuclideanSpace 𝕜 ι) :
    ∑ i : Fin (Fintype.card ι),
        ‖((toEuclideanLin Sᴴ).isSymmetric_adjoint_comp_self.eigenvectorBasis
          finrank_euclideanSpace).repr y i‖ ^ 2 = ‖y‖ ^ 2 := by
  set b := (toEuclideanLin Sᴴ).isSymmetric_adjoint_comp_self.eigenvectorBasis
    finrank_euclideanSpace
  simp_rw [b.repr_apply_apply]
  exact b.sum_sq_norm_inner_right y

/-- Lower singular-value Rayleigh bound for `toEuclideanLin Sᴴ`:
`σ_{n-1}(S)^2 * ‖y‖^2 ≤ ‖(toEuclideanLin Sᴴ) y‖^2`. -/
theorem sq_singularValue_last_mul_sq_norm_le_sq_norm_conjTranspose_toEuclideanLin
    {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι 𝕜) (y : EuclideanSpace 𝕜 ι) :
    ((toEuclideanLin S).singularValues (Fintype.card ι - 1)) ^ 2 * ‖y‖ ^ 2 ≤
      ‖(toEuclideanLin Sᴴ) y‖ ^ 2 := by
  rcases isEmpty_or_nonempty ι with hemp | hne
  · have hy : y = 0 := Subsingleton.elim y 0
    simp [hy]
  · rw [sq_norm_conjTranspose_toEuclideanLin_eq_sum_sq_singularValues S y,
      ← sum_sq_norm_repr_eigenvectorBasis S y, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hle : (i : ℕ) ≤ Fintype.card ι - 1 := Nat.le_sub_one_of_lt i.isLt
    exact pow_le_pow_left₀ ((toEuclideanLin S).singularValues_nonneg _)
      ((toEuclideanLin S).singularValues_antitone hle) 2

/-- Upper singular-value Rayleigh bound for `toEuclideanLin Sᴴ`:
`‖(toEuclideanLin Sᴴ) y‖^2 ≤ σ_0(S)^2 * ‖y‖^2`. -/
theorem sq_norm_conjTranspose_toEuclideanLin_le_sq_singularValue_zero_mul_sq_norm
    {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι 𝕜) (y : EuclideanSpace 𝕜 ι) :
    ‖(toEuclideanLin Sᴴ) y‖ ^ 2 ≤
      ((toEuclideanLin S).singularValues 0) ^ 2 * ‖y‖ ^ 2 := by
  rw [sq_norm_conjTranspose_toEuclideanLin_eq_sum_sq_singularValues S y,
    ← sum_sq_norm_repr_eigenvectorBasis S y, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact pow_le_pow_left₀ ((toEuclideanLin S).singularValues_nonneg _)
    ((toEuclideanLin S).singularValues_antitone (Nat.zero_le _)) 2

/-- Every invertible square matrix over a nonempty finite index type has strictly positive smallest
singular value `σ_{n-1}(S) > 0`. -/
theorem singularValue_last_pos_of_isUnit_det
    {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (S : Matrix ι ι 𝕜) (hS : IsUnit S.det) :
    0 < (toEuclideanLin S).singularValues (Fintype.card ι - 1) := by
  have hSunit : IsUnit S := (Matrix.isUnit_iff_isUnit_det S).mpr hS
  have hinj : Function.Injective (toEuclideanLin S) := fun x y hxy ↦ by
    apply WithLp.ofLp_injective
    exact Matrix.mulVec_injective_of_isUnit hSunit (congrArg WithLp.ofLp hxy)
  have hlt : Fintype.card ι - 1 < Module.finrank 𝕜 (EuclideanSpace 𝕜 ι) := by
    rw [finrank_euclideanSpace]
    exact Nat.sub_lt Fintype.card_pos Nat.one_pos
  exact (LinearMap.injective_iff_forall_lt_finrank_singularValues_pos
    (toEuclideanLin S)).mp hinj (Fintype.card ι - 1) hlt

end SingularValueRayleigh

section Ostrowski

private noncomputable def starCongrEquiv
    {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι 𝕜) (hS : IsUnit S.det) :
    EuclideanSpace 𝕜 ι ≃ₗ[𝕜] EuclideanSpace 𝕜 ι :=
  have hSH : IsUnit Sᴴ.det := by rw [det_conjTranspose]; exact hS.star
  LinearEquiv.ofLinearMap (toEuclideanLin Sᴴ) (toEuclideanLin (Sᴴ)⁻¹)
    (by simp only [toEuclideanLin, ← toLpLin_mul_same, mul_nonsing_inv _ hSH, toLpLin_one])
    (by simp only [toEuclideanLin, ← toLpLin_mul_same, nonsing_inv_mul _ hSH, toLpLin_one])

private lemma re_inner_real_smul {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (T : E →ₗ[𝕜] E) (r : ℝ) (z : E) :
    RCLike.re ⟪T ((r : 𝕜) • z), (r : 𝕜) • z⟫_𝕜 = r ^ 2 * RCLike.re ⟪T z, z⟫_𝕜 := by
  rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal]
  have hmul : (r : 𝕜) * ((r : 𝕜) * ⟪T z, z⟫_𝕜) = ((r ^ 2 : ℝ) : 𝕜) * ⟪T z, z⟫_𝕜 := by
    push_cast; ring
  rw [hmul, RCLike.re_ofReal_mul]

private lemma re_inner_mul_mul_conjTranspose
    {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (B S : Matrix ι ι 𝕜) (x : EuclideanSpace 𝕜 ι) :
    RCLike.re ⟪toEuclideanLin (S * B * Sᴴ) x, x⟫_𝕜 =
      RCLike.re ⟪toEuclideanLin B (toEuclideanLin Sᴴ x), toEuclideanLin Sᴴ x⟫_𝕜 := by
  have hcomp : toEuclideanLin (S * B * Sᴴ) x =
      toEuclideanLin S (toEuclideanLin B (toEuclideanLin Sᴴ x)) := by
    simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  have hadj : (toEuclideanLin Sᴴ : EuclideanSpace 𝕜 ι →ₗ[𝕜] EuclideanSpace 𝕜 ι) =
      LinearMap.adjoint (toEuclideanLin S) :=
    toEuclideanLin_conjTranspose_eq_adjoint S
  rw [hcomp, ← LinearMap.adjoint_inner_right, ← hadj]

private lemma eigenvalue_congr_lower
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] {n : ℕ} (hn : Module.finrank 𝕜 E = n)
    {TC TB : E →ₗ[𝕜] E} (hTC : TC.IsSymmetric) (hTB : TB.IsSymmetric)
    (e : E ≃ₗ[𝕜] E)
    (hquad : ∀ x, RCLike.re ⟪TC x, x⟫_𝕜 = RCLike.re ⟪TB (e x), e x⟫_𝕜)
    {c : ℝ} (hnorm : ∀ x, c * ‖x‖ ^ 2 ≤ ‖e x‖ ^ 2)
    (k : Fin n) (hlam : 0 ≤ hTB.eigenvalues hn k) :
    c * hTB.eigenvalues hn k ≤ hTC.eigenvalues hn k := by
  obtain ⟨W, hWdim, hW⟩ := hTB.exists_submodule_forall_unit_eigenvalue_le_re_inner hn k
  let V : Submodule 𝕜 E := W.map e.symm.toLinearMap
  have hVdim : Module.finrank 𝕜 V = (k : ℕ) + 1 :=
    (e.symm.finrank_map_eq W).trans hWdim
  obtain ⟨x, hxV, hx1, hxle⟩ := hTC.exists_unit_vector_re_inner_le_eigenvalue hn k V hVdim
  rcases Submodule.mem_map.mp hxV with ⟨w, hwW, hwx⟩
  have hy_eq : e x = w := by rw [← hwx]; exact e.apply_symm_apply w
  have hyW : e x ∈ W := hy_eq ▸ hwW
  have hy_ne : e x ≠ 0 := fun h0 ↦ by
    have hx0 : x = 0 := e.injective (h0.trans (map_zero e).symm)
    simp [hx0] at hx1
  have hy_norm_ne : ‖e x‖ ≠ 0 := norm_ne_zero_iff.mpr hy_ne
  let r : ℝ := ‖e x‖⁻¹
  have hu_norm : ‖(r : 𝕜) • e x‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm, inv_mul_cancel₀ hy_norm_ne]
  have hu_le : hTB.eigenvalues hn k ≤ RCLike.re ⟪TB ((r : 𝕜) • e x), (r : 𝕜) • e x⟫_𝕜 :=
    hW ((r : 𝕜) • e x) (W.smul_mem _ hyW) hu_norm
  rw [re_inner_real_smul, ← hquad x] at hu_le
  have hy_sq_pos : 0 < ‖e x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy_ne)
  have hmul_le : hTB.eigenvalues hn k * ‖e x‖ ^ 2 ≤ RCLike.re ⟪TC x, x⟫_𝕜 := by
    have h1 := mul_le_mul_of_nonneg_right hu_le hy_sq_pos.le
    have hr2 : r ^ 2 * RCLike.re ⟪TC x, x⟫_𝕜 * ‖e x‖ ^ 2 = RCLike.re ⟪TC x, x⟫_𝕜 := by
      dsimp [r]; field_simp [hy_norm_ne]
    rwa [hr2] at h1
  have hcx : c ≤ ‖e x‖ ^ 2 := by simpa [hx1] using hnorm x
  calc c * hTB.eigenvalues hn k
      = hTB.eigenvalues hn k * c := mul_comm _ _
    _ ≤ hTB.eigenvalues hn k * ‖e x‖ ^ 2 := mul_le_mul_of_nonneg_left hcx hlam
    _ ≤ RCLike.re ⟪TC x, x⟫_𝕜 := hmul_le
    _ ≤ hTC.eigenvalues hn k := hxle

private lemma eigenvalue_congr_upper
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] {n : ℕ} (hn : Module.finrank 𝕜 E = n)
    {TC TB : E →ₗ[𝕜] E} (hTC : TC.IsSymmetric) (hTB : TB.IsSymmetric)
    (e : E ≃ₗ[𝕜] E)
    (hquad : ∀ x, RCLike.re ⟪TC x, x⟫_𝕜 = RCLike.re ⟪TB (e x), e x⟫_𝕜)
    {C : ℝ} (hnorm : ∀ x, ‖e x‖ ^ 2 ≤ C * ‖x‖ ^ 2)
    (k : Fin n) (hlam : 0 ≤ hTB.eigenvalues hn k) :
    hTC.eigenvalues hn k ≤ C * hTB.eigenvalues hn k := by
  obtain ⟨V, hVdim, hV⟩ := hTC.exists_submodule_forall_unit_eigenvalue_le_re_inner hn k
  let W : Submodule 𝕜 E := V.map e.toLinearMap
  have hWdim : Module.finrank 𝕜 W = (k : ℕ) + 1 :=
    (e.finrank_map_eq V).trans hVdim
  obtain ⟨u, huW, hu1, hule⟩ := hTB.exists_unit_vector_re_inner_le_eigenvalue hn k W hWdim
  rcases Submodule.mem_map.mp huW with ⟨z, hzV, hzu⟩
  have hz_ne : z ≠ 0 := fun h0 ↦ by
    have hu0 : u = 0 := by rw [← hzu, h0, map_zero]
    simp [hu0] at hu1
  have hz_norm_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz_ne
  let r : ℝ := ‖z‖⁻¹
  have hx_norm : ‖(r : 𝕜) • z‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm, inv_mul_cancel₀ hz_norm_ne]
  have hx_le : hTC.eigenvalues hn k ≤ RCLike.re ⟪TC ((r : 𝕜) • z), (r : 𝕜) • z⟫_𝕜 :=
    hV ((r : 𝕜) • z) (V.smul_mem _ hzV) hx_norm
  rw [hquad, map_smul, re_inner_real_smul, show e z = u from hzu] at hx_le
  have hz_sq_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz_ne)
  have hmul_le : ‖z‖ ^ 2 * hTC.eigenvalues hn k ≤ RCLike.re ⟪TB u, u⟫_𝕜 := by
    have h1 := mul_le_mul_of_nonneg_left hx_le hz_sq_pos.le
    have hr2 : ‖z‖ ^ 2 * (r ^ 2 * RCLike.re ⟪TB u, u⟫_𝕜) = RCLike.re ⟪TB u, u⟫_𝕜 := by
      dsimp [r]; field_simp [hz_norm_ne]
    rwa [hr2] at h1
  have h1_le : 1 ≤ C * ‖z‖ ^ 2 := by
    have hz : ‖e z‖ ^ 2 ≤ C * ‖z‖ ^ 2 := hnorm z
    have hzu' : e z = u := hzu
    rw [hzu', hu1, one_pow] at hz
    exact hz
  have hrhs : hTB.eigenvalues hn k ≤ ‖z‖ ^ 2 * (C * hTB.eigenvalues hn k) := by
    calc hTB.eigenvalues hn k
        = 1 * hTB.eigenvalues hn k := (one_mul _).symm
      _ ≤ (C * ‖z‖ ^ 2) * hTB.eigenvalues hn k := mul_le_mul_of_nonneg_right h1_le hlam
      _ = ‖z‖ ^ 2 * (C * hTB.eigenvalues hn k) := by ring
  exact le_of_mul_le_mul_left (hmul_le.trans (hule.trans hrhs)) hz_sq_pos

namespace IsHermitian

/-- **Ostrowski's congruence eigenvalue inequality (nonnegative eigenvalue branch)**:
if `0 ≤ hB.eigenvaluesInc p`, then
`σ_{n-1}(S)^2 * λ_p(B) ≤ λ_p(S * B * Sᴴ) ≤ σ_0(S)^2 * λ_p(B)`. -/
theorem eigenvaluesInc_mul_mul_conjTranspose_of_nonneg
    {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {B S : Matrix ι ι 𝕜} (hB : B.IsHermitian) (hS : IsUnit S.det)
    (hC : (S * B * Sᴴ).IsHermitian) {p : Fin (Fintype.card ι)}
    (hp : 0 ≤ hB.eigenvaluesInc p) :
    ((toEuclideanLin S).singularValues (Fintype.card ι - 1)) ^ 2 * hB.eigenvaluesInc p ≤
      hC.eigenvaluesInc p ∧
    hC.eigenvaluesInc p ≤
      ((toEuclideanLin S).singularValues 0) ^ 2 * hB.eigenvaluesInc p := by
  let e := starCongrEquiv S hS
  have hquad : ∀ x : EuclideanSpace 𝕜 ι,
      RCLike.re ⟪toEuclideanLin (S * B * Sᴴ) x, x⟫_𝕜 =
        RCLike.re ⟪toEuclideanLin B (e x), e x⟫_𝕜 :=
    fun x ↦ re_inner_mul_mul_conjTranspose B S x
  have hTB : (toEuclideanLin B).IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hB
  have hTC : (toEuclideanLin (S * B * Sᴴ)).IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hC
  have hpB : hB.eigenvaluesInc p = hTB.eigenvalues finrank_euclideanSpace p.rev := by
    conv_lhs => rw [← Fin.rev_rev p, hB.eigenvaluesInc_rev_eq_eigenvalues₀]
    rfl
  have hpC : hC.eigenvaluesInc p = hTC.eigenvalues finrank_euclideanSpace p.rev := by
    conv_lhs => rw [← Fin.rev_rev p, hC.eigenvaluesInc_rev_eq_eigenvalues₀]
    rfl
  rw [hpB] at hp
  rw [hpB, hpC]
  exact ⟨eigenvalue_congr_lower finrank_euclideanSpace hTC hTB e hquad
      (fun x ↦ sq_singularValue_last_mul_sq_norm_le_sq_norm_conjTranspose_toEuclideanLin S x)
      p.rev hp,
    eigenvalue_congr_upper finrank_euclideanSpace hTC hTB e hquad
      (fun x ↦ sq_norm_conjTranspose_toEuclideanLin_le_sq_singularValue_zero_mul_sq_norm S x)
      p.rev hp⟩

/-- **Ostrowski's congruence eigenvalue inequality (nonpositive eigenvalue branch)**:
if `hB.eigenvaluesInc p ≤ 0`, then
`σ_0(S)^2 * λ_p(B) ≤ λ_p(S * B * Sᴴ) ≤ σ_{n-1}(S)^2 * λ_p(B)`. -/
theorem eigenvaluesInc_mul_mul_conjTranspose_of_nonpos
    {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {B S : Matrix ι ι 𝕜} (hB : B.IsHermitian) (hS : IsUnit S.det)
    (hC : (S * B * Sᴴ).IsHermitian) {p : Fin (Fintype.card ι)}
    (hp : hB.eigenvaluesInc p ≤ 0) :
    ((toEuclideanLin S).singularValues 0) ^ 2 * hB.eigenvaluesInc p ≤
      hC.eigenvaluesInc p ∧
    hC.eigenvaluesInc p ≤
      ((toEuclideanLin S).singularValues (Fintype.card ι - 1)) ^ 2 * hB.eigenvaluesInc p := by
  have hp_neg : 0 ≤ hB.neg.eigenvaluesInc p.rev := by
    rw [hB.eigenvaluesInc_neg, Fin.rev_rev]
    exact neg_nonneg.mpr hp
  have hCneg : (S * (-B) * Sᴴ).IsHermitian := isHermitian_mul_mul_conjTranspose S hB.neg
  obtain ⟨hlo, hhi⟩ := hB.neg.eigenvaluesInc_mul_mul_conjTranspose_of_nonneg hS hCneg hp_neg
  have hB_eq : hB.neg.eigenvaluesInc p.rev = -hB.eigenvaluesInc p := by
    rw [hB.eigenvaluesInc_neg, Fin.rev_rev]
  have hC_eq : hCneg.eigenvaluesInc p.rev = -hC.eigenvaluesInc p := by
    have hmat : S * (-B) * Sᴴ = -(S * B * Sᴴ) := by simp
    rw [eigenvaluesInc_congr hmat hCneg hC.neg, hC.eigenvaluesInc_neg, Fin.rev_rev]
  rw [hB_eq, hC_eq] at hlo hhi
  exact ⟨by linarith, by linarith⟩

/-- **Ostrowski's congruence eigenvalue theorem (ascending order)**: for every
`p : Fin (Fintype.card ι)`, there exists `θ : ℝ` with
`σ_{n-1}(S)^2 ≤ θ ≤ σ_0(S)^2` and `0 < θ` such that
`hC.eigenvaluesInc p = θ * hB.eigenvaluesInc p`. -/
theorem exists_ostrowski_eigenvaluesInc
    {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {B S : Matrix ι ι 𝕜} (hB : B.IsHermitian) (hS : IsUnit S.det)
    (hC : (S * B * Sᴴ).IsHermitian) (p : Fin (Fintype.card ι)) :
    ∃ θ : ℝ,
      ((toEuclideanLin S).singularValues (Fintype.card ι - 1)) ^ 2 ≤ θ ∧
      θ ≤ ((toEuclideanLin S).singularValues 0) ^ 2 ∧
      0 < θ ∧
      hC.eigenvaluesInc p = θ * hB.eigenvaluesInc p := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp p.pos
  set a : ℝ := ((toEuclideanLin S).singularValues (Fintype.card ι - 1)) ^ 2
  set b : ℝ := ((toEuclideanLin S).singularValues 0) ^ 2
  have ha_pos : 0 < a := sq_pos_of_pos (singularValue_last_pos_of_isUnit_det S hS)
  have hab : a ≤ b := pow_le_pow_left₀ ((toEuclideanLin S).singularValues_nonneg _)
    ((toEuclideanLin S).singularValues_antitone (Nat.zero_le _)) 2
  rcases lt_trichotomy (hB.eigenvaluesInc p) 0 with hlt | heq | hgt
  · obtain ⟨hlo, hhi⟩ := hB.eigenvaluesInc_mul_mul_conjTranspose_of_nonpos hS hC hlt.le
    refine ⟨hC.eigenvaluesInc p / hB.eigenvaluesInc p, ?_, ?_, ?_, ?_⟩
    · exact (le_div_iff_of_neg hlt).mpr hhi
    · exact (div_le_iff_of_neg hlt).mpr hlo
    · exact ha_pos.trans_le ((le_div_iff_of_neg hlt).mpr hhi)
    · exact (div_mul_cancel₀ _ hlt.ne).symm
  · obtain ⟨hlo, hhi⟩ := hB.eigenvaluesInc_mul_mul_conjTranspose_of_nonneg hS hC heq.ge
    rw [heq, mul_zero] at hlo hhi
    refine ⟨a, le_rfl, hab, ha_pos, ?_⟩
    rw [heq, mul_zero]
    exact le_antisymm hhi hlo
  · obtain ⟨hlo, hhi⟩ := hB.eigenvaluesInc_mul_mul_conjTranspose_of_nonneg hS hC hgt.le
    refine ⟨hC.eigenvaluesInc p / hB.eigenvaluesInc p, ?_, ?_, ?_, ?_⟩
    · exact (le_div_iff₀ hgt).mpr hlo
    · exact (div_le_iff₀ hgt).mpr hhi
    · exact ha_pos.trans_le ((le_div_iff₀ hgt).mpr hlo)
    · exact (div_mul_cancel₀ _ hgt.ne').symm

/-- **Ostrowski's congruence eigenvalue theorem (decreasing order)**: for every
`p : Fin (Fintype.card ι)`, there exists `θ : ℝ` with
`σ_{n-1}(S)^2 ≤ θ ≤ σ_0(S)^2` and `0 < θ` such that
`hC.eigenvalues₀ p = θ * hB.eigenvalues₀ p`. -/
theorem exists_ostrowski_eigenvalues₀
    {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {B S : Matrix ι ι 𝕜} (hB : B.IsHermitian) (hS : IsUnit S.det)
    (hC : (S * B * Sᴴ).IsHermitian) (p : Fin (Fintype.card ι)) :
    ∃ θ : ℝ,
      ((toEuclideanLin S).singularValues (Fintype.card ι - 1)) ^ 2 ≤ θ ∧
      θ ≤ ((toEuclideanLin S).singularValues 0) ^ 2 ∧
      0 < θ ∧
      hC.eigenvalues₀ p = θ * hB.eigenvalues₀ p := by
  rw [← hC.eigenvaluesInc_rev_eq_eigenvalues₀, ← hB.eigenvaluesInc_rev_eq_eigenvalues₀]
  exact hB.exists_ostrowski_eigenvaluesInc hS hC p.rev

/-- **Ostrowski's congruence eigenvalue theorem over `ℝ` (`S * B * Sᵀ`)**: for every
`p : Fin (Fintype.card ι)`, there exists `θ : ℝ` with
`σ_{n-1}(S)^2 ≤ θ ≤ σ_0(S)^2` and `0 < θ` such that
`hC.eigenvaluesInc p = θ * hB.eigenvaluesInc p`. -/
theorem exists_ostrowski_eigenvaluesInc_real
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B S : Matrix ι ι ℝ} (hB : B.IsHermitian) (hS : IsUnit S.det)
    (hC : (S * B * Sᵀ).IsHermitian) (p : Fin (Fintype.card ι)) :
    ∃ θ : ℝ,
      ((toEuclideanLin S).singularValues (Fintype.card ι - 1)) ^ 2 ≤ θ ∧
      θ ≤ ((toEuclideanLin S).singularValues 0) ^ 2 ∧
      0 < θ ∧
      hC.eigenvaluesInc p = θ * hB.eigenvaluesInc p :=
  hB.exists_ostrowski_eigenvaluesInc hS hC p

private lemma diagonal_sqrt_sq_norm_bounds
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (d : ι → ℝ) (hd : ∀ i, 0 < d i) (y : EuclideanSpace ℝ ι) :
    let S : Matrix ι ι ℝ := diagonal (fun i ↦ √(d i))
    Finset.univ.inf' Finset.univ_nonempty d * ‖y‖ ^ 2 ≤ ‖(toEuclideanLin Sᴴ) y‖ ^ 2 ∧
      ‖(toEuclideanLin Sᴴ) y‖ ^ 2 ≤ Finset.univ.sup' Finset.univ_nonempty d * ‖y‖ ^ 2 := by
  intro S
  have hS_herm : Sᴴ = S := by
    rw [conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
  have hnorm_eq : ‖(toEuclideanLin Sᴴ) y‖ ^ 2 = ∑ i : ι, d i * ‖y i‖ ^ 2 := by
    rw [hS_herm, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have happly : (toEuclideanLin S y) i = √(d i) * y i := by
      simp [S, toEuclideanLin, toLpLin_apply, mulVec_diagonal]
    rw [happly, norm_mul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hd i).le]
  rw [hnorm_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (Finset.univ.inf'_le d (Finset.mem_univ i)) (sq_nonneg _),
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (Finset.univ.le_sup' d (Finset.mem_univ i)) (sq_nonneg _)⟩

private lemma singularValues_diagonal_sqrt_bounds
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    let S : Matrix ι ι ℝ := diagonal (fun i ↦ √(d i))
    Finset.univ.inf' Finset.univ_nonempty d ≤
      ((toEuclideanLin S).singularValues (Fintype.card ι - 1)) ^ 2 ∧
    ((toEuclideanLin S).singularValues 0) ^ 2 ≤
      Finset.univ.sup' Finset.univ_nonempty d := by
  intro S
  set T := toEuclideanLin Sᴴ
  set b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis finrank_euclideanSpace
  have hsv_eq : ∀ k : Fin (Fintype.card ι),
      (toEuclideanLin S).singularValues k ^ 2 = ‖T (b k)‖ ^ 2 := by
    intro k
    have hrepr : ∀ i : Fin (Fintype.card ι),
        ‖b.repr (b k) i‖ ^ 2 = if i = k then 1 else 0 := by
      intro i
      rw [b.repr_apply_apply, (orthonormal_iff_ite.mp b.orthonormal) i k]
      split_ifs <;> simp
    have hsum : ‖T (b k)‖ ^ 2 =
        ∑ i : Fin (Fintype.card ι),
          (toEuclideanLin S).singularValues i ^ 2 * ‖b.repr (b k) i‖ ^ 2 :=
      sq_norm_conjTranspose_toEuclideanLin_eq_sum_sq_singularValues S (b k)
    rw [hsum]
    simp_rw [hrepr, mul_ite, mul_one, mul_zero]
    simp
  let klast : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let kzero : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
  have hlast_bnd := (diagonal_sqrt_sq_norm_bounds d hd (b klast)).1
  have hzero_bnd := (diagonal_sqrt_sq_norm_bounds d hd (b kzero)).2
  rw [b.orthonormal.1 klast, one_pow, mul_one, ← hsv_eq klast] at hlast_bnd
  rw [b.orthonormal.1 kzero, one_pow, mul_one, ← hsv_eq kzero] at hzero_bnd
  exact ⟨hlast_bnd, hzero_bnd⟩

/-- **Positive diagonal congruence specialization of Ostrowski's theorem**:
for `[Nonempty ι]`, `d : ι → ℝ` with `∀ i, 0 < d i`, `B : Matrix ι ι ℝ`, `hB : B.IsHermitian`,
`S = diagonal (fun i ↦ √(d i))`, and `C = S * B * S`, every ordered eigenvalue `hC.eigenvaluesInc p`
equals `θ * hB.eigenvaluesInc p` for some `θ` between `min_i d_i` and `max_i d_i`. -/
theorem exists_ostrowski_diagonal_sqrt_eigenvaluesInc
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) {B : Matrix ι ι ℝ} (hB : B.IsHermitian)
    {S C : Matrix ι ι ℝ} (hS : S = diagonal (fun i ↦ √(d i))) (hC_eq : C = S * B * S)
    (hC : C.IsHermitian) (p : Fin (Fintype.card ι)) :
    ∃ θ : ℝ,
      Finset.univ.inf' Finset.univ_nonempty d ≤ θ ∧
      θ ≤ Finset.univ.sup' Finset.univ_nonempty d ∧
      hC.eigenvaluesInc p = θ * hB.eigenvaluesInc p := by
  subst hS
  set S : Matrix ι ι ℝ := diagonal (fun i ↦ √(d i))
  have hST : Sᵀ = S := diagonal_transpose _
  have hC_eq' : C = S * B * Sᵀ := by rw [hC_eq, hST]
  have hC' : (S * B * Sᵀ).IsHermitian := hC_eq' ▸ hC
  have hS_det : IsUnit S.det := by
    rw [det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.sqrt_pos.mpr (hd i)).ne'
  obtain ⟨θ, hθ_lo, hθ_hi, -, hθ_eq⟩ := hB.exists_ostrowski_eigenvaluesInc_real hS_det hC' p
  obtain ⟨hmin_lo, hmax_hi⟩ := singularValues_diagonal_sqrt_bounds d hd
  refine ⟨θ, hmin_lo.trans hθ_lo, hθ_hi.trans hmax_hi, ?_⟩
  rw [eigenvaluesInc_congr hC_eq' hC hC', hθ_eq]

end IsHermitian

end Ostrowski

/-! ### 3. Concrete `Fin 2` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma mono_neg_one_one : Monotone (![-1, 1] : Fin 2 → ℝ) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all

private lemma mono_neg_three_three : Monotone (![-3, 3] : Fin 2 → ℝ) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all

private lemma inertiaTriple_eq_of_eq_diagonal_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.IsHermitian) {d : Fin 2 → ℝ} (hAd : A = diagonal d)
    {nneg nzero npos : ℕ}
    (h1 : #{i : Fin 2 | d i < 0} = nneg)
    (h2 : #{i : Fin 2 | d i = 0} = nzero)
    (h3 : #{i : Fin 2 | 0 < d i} = npos) :
    hA.inertiaTriple = (nneg, nzero, npos) := by
  rw [IsHermitian.inertiaTriple_congr_eq hAd hA (isHermitian_diagonal d),
    IsHermitian.inertiaTriple_diagonal, h1, h2, h3]

private lemma eigenvaluesInc_eq_of_eq_reindex_swap_diagonal {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.IsHermitian) {d : Fin 2 → ℝ} (hd : Monotone d)
    (hAd : A = reindex (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1) (diagonal d)) :
    hA.eigenvaluesInc = d := by
  have hdiag : (diagonal d).IsHermitian := isHermitian_diagonal d
  rw [IsHermitian.eigenvaluesInc_congr hAd hA (hdiag.reindex _)]
  ext i
  rw [hdiag.eigenvaluesInc_reindex, hdiag.eigenvaluesInc_diagonal hd]
  rfl

/-- Non-vacuity witness on `Fin 2`: the non-commuting indefinite pair
`B = diag(1, -1)` and `S = ![![2, 1], ![1, 2]]` satisfies `IsUnit S.det`, preserves the
full inertia triple `(1, 0, 1)`, shifts the eigenvalues to `![-3, 3]`, and realizes the
Ostrowski multiplier `θ = 3` strictly inside `[σ₁(S)^2, σ₀(S)^2] = [1, 9]`. -/
theorem exists_ostrowski_and_inertia_fin_two_witness :
    ∃ (B S : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.IsHermitian)
      (hC : (S * B * Sᴴ).IsHermitian),
      IsUnit S.det ∧
      S * B ≠ B * S ∧
      hB.inertiaTriple = (1, 0, 1) ∧
      hC.inertiaTriple = (1, 0, 1) ∧
      (toEuclideanLin S).singularValues 0 = 3 ∧
      (toEuclideanLin S).singularValues 1 = 1 ∧
      (∀ p : Fin 2, ∃ θ : ℝ,
        ((toEuclideanLin S).singularValues 1) ^ 2 ≤ θ ∧
        θ ≤ ((toEuclideanLin S).singularValues 0) ^ 2 ∧
        0 < θ ∧
        hC.eigenvaluesInc p = θ * hB.eigenvaluesInc p) ∧
      hC.eigenvaluesInc ≠ hB.eigenvaluesInc := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, -1]]
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  have hB : B.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hS_det_eq : S.det = 3 := by
    rw [det_fin_two]; simp [S]; norm_num
  have hS : IsUnit S.det := by rw [hS_det_eq]; norm_num
  have hC : (S * B * Sᴴ).IsHermitian := isHermitian_mul_mul_conjTranspose S hB
  have hnoncomm : S * B ≠ B * S := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [B, S, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  have hB_eq : B = diagonal (![1, -1] : Fin 2 → ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hB_triple : hB.inertiaTriple = (1, 0, 1) :=
    inertiaTriple_eq_of_eq_diagonal_fin_two hB hB_eq
      (by rw [Finset.card_filter, Fin.sum_univ_two]; norm_num)
      (by rw [Finset.card_filter, Fin.sum_univ_two]; norm_num)
      (by rw [Finset.card_filter, Fin.sum_univ_two]; norm_num)
  have hC_triple : hC.inertiaTriple = (1, 0, 1) := by
    rw [IsHermitian.inertiaTriple_congr_eq rfl hC (isHermitian_mul_mul_conjTranspose S hB),
      IsHermitian.inertiaTriple_congr hS hB, hB_triple]
  let U : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![1 / √2, 1 / √2], ![1 / √2, -(1 / √2)]]
  have hU_mem : U ∈ unitaryGroup (Fin 2) ℝ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> norm_num
  let Uu : unitaryGroup (Fin 2) ℝ := ⟨U, hU_mem⟩
  have hS_svd : S = (Uu : Matrix (Fin 2) (Fin 2) ℝ) *
      diagonal (![(3 : ℝ), 1]) * Uu := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, Uu, U, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
      ring_nf <;> norm_num
  have hanti31 : Antitone (![(3 : ℝ), 1]) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hnonneg31 : ∀ i : Fin 2, 0 ≤ (![(3 : ℝ), 1]) i := fun i ↦ by
    fin_cases i <;> norm_num
  have hsv0 : (toEuclideanLin S).singularValues 0 = 3 :=
    singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
      S ![3, 1] hnonneg31 hanti31 Uu Uu hS_svd 0
  have hsv1 : (toEuclideanLin S).singularValues 1 = 1 :=
    singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
      S ![3, 1] hnonneg31 hanti31 Uu Uu hS_svd 1
  have hB_perm : B = reindex (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1)
      (diagonal (![-1, 1] : Fin 2 → ℝ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hB_inc : hB.eigenvaluesInc = ![-1, 1] :=
    eigenvaluesInc_eq_of_eq_reindex_swap_diagonal hB mono_neg_one_one hB_perm
  have hC_eq : S * B * Sᴴ = reindex (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1)
      (diagonal (![-3, 3] : Fin 2 → ℝ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, S, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hC_inc : hC.eigenvaluesInc = ![-3, 3] :=
    eigenvaluesInc_eq_of_eq_reindex_swap_diagonal hC mono_neg_three_three hC_eq
  have host : ∀ p : Fin 2, ∃ θ : ℝ,
      ((toEuclideanLin S).singularValues 1) ^ 2 ≤ θ ∧
      θ ≤ ((toEuclideanLin S).singularValues 0) ^ 2 ∧
      0 < θ ∧
      hC.eigenvaluesInc p = θ * hB.eigenvaluesInc p :=
    fun p ↦ hB.exists_ostrowski_eigenvaluesInc hS hC p
  have hne_inc : hC.eigenvaluesInc ≠ hB.eigenvaluesInc := fun h ↦ by
    have h0 := congrFun h 0
    rw [hC_inc, hB_inc] at h0
    change (-3 : ℝ) = -1 at h0
    norm_num at h0
  exact ⟨B, S, hB, hC, hS, hnoncomm, hB_triple, hC_triple, hsv0, hsv1, host, hne_inc⟩

/-- Sharpness witness on `Fin 2` for Sylvester's law of inertia: when `S` is singular
(`¬ IsUnit S.det`), congruence `S * B * Sᴴ` can drop `negInertia` and increase `zeroInertia`,
so `IsUnit S.det` cannot be omitted. -/
theorem exists_singular_congruence_inertia_drop_fin_two :
    ∃ (B S : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.IsHermitian)
      (hC : (S * B * Sᴴ).IsHermitian),
      B ≠ 0 ∧ S ≠ 0 ∧ ¬ IsUnit S.det ∧
      hB.inertiaTriple = (1, 0, 1) ∧
      hC.inertiaTriple = (0, 1, 1) ∧
      hC.negInertia < hB.negInertia ∧
      hB.zeroInertia < hC.zeroInertia ∧
      hC.inertiaTriple ≠ hB.inertiaTriple := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal (![1, -1] : Fin 2 → ℝ)
  let S : Matrix (Fin 2) (Fin 2) ℝ := diagonal (![1, 0] : Fin 2 → ℝ)
  have hB : B.IsHermitian := isHermitian_diagonal _
  have hC : (S * B * Sᴴ).IsHermitian := isHermitian_mul_mul_conjTranspose S hB
  have hB_ne : B ≠ 0 := fun h ↦ by simpa [B] using congrFun (congrFun h 0) 0
  have hS_ne : S ≠ 0 := fun h ↦ by simpa [S] using congrFun (congrFun h 0) 0
  have hS_det : S.det = 0 := by simp [S, det_diagonal]
  have hS_not_unit : ¬ IsUnit S.det := by rw [hS_det]; exact not_isUnit_zero
  have hB_triple : hB.inertiaTriple = (1, 0, 1) :=
    inertiaTriple_eq_of_eq_diagonal_fin_two hB rfl
      (by rw [Finset.card_filter, Fin.sum_univ_two]; norm_num)
      (by rw [Finset.card_filter, Fin.sum_univ_two]; norm_num)
      (by rw [Finset.card_filter, Fin.sum_univ_two]; norm_num)
  have hC_eq : S * B * Sᴴ = diagonal (![1, 0] : Fin 2 → ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, S, Matrix.mul_apply, Fin.sum_univ_two]
  have hC_triple : hC.inertiaTriple = (0, 1, 1) :=
    inertiaTriple_eq_of_eq_diagonal_fin_two hC hC_eq
      (by rw [Finset.card_filter, Fin.sum_univ_two]; norm_num)
      (by rw [Finset.card_filter, Fin.sum_univ_two]; norm_num)
      (by rw [Finset.card_filter, Fin.sum_univ_two]; norm_num)
  have hneg_lt : hC.negInertia < hB.negInertia := by
    have h1 : hC.negInertia = 0 := by rw [← IsHermitian.inertiaTriple_fst, hC_triple]
    have h2 : hB.negInertia = 1 := by rw [← IsHermitian.inertiaTriple_fst, hB_triple]
    omega
  have hzero_lt : hB.zeroInertia < hC.zeroInertia := by
    have h1 : hB.zeroInertia = 0 := by rw [← IsHermitian.inertiaTriple_snd_fst, hB_triple]
    have h2 : hC.zeroInertia = 1 := by rw [← IsHermitian.inertiaTriple_snd_fst, hC_triple]
    omega
  have hne_triple : hC.inertiaTriple ≠ hB.inertiaTriple := by
    rw [hC_triple, hB_triple]; decide
  exact ⟨B, S, hB, hC, hB_ne, hS_ne, hS_not_unit, hB_triple, hC_triple,
    hneg_lt, hzero_lt, hne_triple⟩

end Witnesses

end Matrix
