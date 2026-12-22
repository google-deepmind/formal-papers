module

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.Normal

/-!
# Discrete-Time Kalman–Yakubovich–Popov Lemma and Strict Positive-Definite Corollary

Frequency-domain and linear-matrix-inequality (LMI) equivalence for discrete-time linear
time-invariant systems $(A, B)$ with quadratic supply rate $\Pi$:

1. **Discrete-time KYP matrix and frequency-domain Hermitian form**:
   `Matrix.discreteKYPMatrix` and `Matrix.discreteKYPFreqMat`, with symmetry and Hermitian
   preservation (`Matrix.isSymm_discreteKYPMatrix`, `Matrix.isHermitian_discreteKYPFreqMat`).
2. **Discrete-time Kalman–Yakubovich–Popov lemma** (`Matrix.exists_isSymm_discreteKYP_iff`):
   when $\det(e^{i\omega} I - A) \neq 0$ for all $\omega \in \mathbb{R}$, strict negative
   definiteness of the frequency-domain inequality (FDI) across all $\omega \in \mathbb{R}$ is
   equivalent to the existence of a real symmetric matrix $P = P^\top$ satisfying the strict LMI
   $\Pi + \begin{bmatrix} A^\top P A - P & A^\top P B \\
   B^\top P A & B^\top P B \end{bmatrix} \prec 0$.
3. **Strict positive-definite KYPC corollary** (`Matrix.exists_posDef_discreteKYP_iff`) and
   **contraction-rate perturbation** (`Matrix.exists_rho_lt_one_discreteKYP_of_exists_posDef`):
   when $A$ is strictly Schur stable and the upper-left block $\Pi_{11}$ is positive semidefinite,
   any symmetric LMI solution is automatically positive definite ($P \succ 0$), and perturbs to a
   strict decay rate $\rho \in (0, 1)$.
4. **One-dimensional witness and sharpness** (`Matrix.discreteKYP_fin1_witness`,
   `Matrix.not_exists_posDef_discreteKYP_of_not_isSchurStable`).

## Main declarations

- `Matrix.discreteKYPMatrix`, `Matrix.discreteKYPFreqMat`, `Matrix.isSymm_discreteKYPMatrix`,
  `Matrix.isHermitian_discreteKYPFreqMat`.
- `Matrix.exists_isSymm_discreteKYP_iff`.
- `Matrix.exists_posDef_discreteKYP_iff`,
  `Matrix.exists_rho_lt_one_discreteKYP_of_exists_posDef`.
- `Matrix.discreteKYP_fin1_witness`, `Matrix.not_exists_posDef_discreteKYP_of_not_isSchurStable`.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder Topology InnerProductSpace

namespace Matrix

section Definitions

variable {n m : Type*} [Fintype n]

/-- The discrete-time Kalman–Yakubovich–Popov LMI matrix
$\Pi + \begin{bmatrix} A^\top P A - P & A^\top P B \\ B^\top P A & B^\top P B \end{bmatrix}$. -/
def discreteKYPMatrix (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (PiMat : Matrix (n ⊕ m) (n ⊕ m) ℝ) (P : Matrix n n ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  PiMat + fromBlocks (Aᵀ * P * A - P) (Aᵀ * P * B) (Bᵀ * P * A) (Bᵀ * P * B)

/-- Definitional unfolding of `Matrix.discreteKYPMatrix`. -/
theorem discreteKYPMatrix_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (PiMat : Matrix (n ⊕ m) (n ⊕ m) ℝ) (P : Matrix n n ℝ) :
    discreteKYPMatrix A B PiMat P =
      PiMat + fromBlocks (Aᵀ * P * A - P) (Aᵀ * P * B) (Bᵀ * P * A) (Bᵀ * P * B) := rfl

/-- `Matrix.discreteKYPMatrix` is symmetric whenever `PiMat` and `P` are symmetric. -/
theorem isSymm_discreteKYPMatrix {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {PiMat : Matrix (n ⊕ m) (n ⊕ m) ℝ} {P : Matrix n n ℝ}
    (hPi : PiMat.IsSymm) (hP : P.IsSymm) : (discreteKYPMatrix A B PiMat P).IsSymm := by
  rw [discreteKYPMatrix_def, IsSymm, transpose_add, hPi.eq, fromBlocks_transpose]
  congr 1
  ext (i | i) (j | j) <;>
    simp [fromBlocks, Matrix.mul_assoc, hP.eq]

variable [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The frequency-domain quadratic form matrix
$G(\omega)^* \Pi_{\mathbb{C}} G(\omega)$ at angular frequency $\omega \in \mathbb{R}$, where
$G(\omega) = \begin{bmatrix} (e^{i\omega} I - A)^{-1} B \\ I \end{bmatrix}$. -/
noncomputable def discreteKYPFreqMat (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (PiMat : Matrix (n ⊕ m) (n ⊕ m) ℝ) (ω : ℝ) : Matrix m m ℂ :=
  let z : ℂ := Complex.exp (Complex.I * ω)
  let Ac : Matrix n n ℂ := A.map Complex.ofRealHom
  let Bc : Matrix n m ℂ := B.map Complex.ofRealHom
  let Pic : Matrix (n ⊕ m) (n ⊕ m) ℂ := PiMat.map Complex.ofRealHom
  let G : Matrix (n ⊕ m) m ℂ := fromRows ((z • (1 : Matrix n n ℂ) - Ac)⁻¹ * Bc) 1
  Gᴴ * Pic * G

/-- Definitional unfolding of `Matrix.discreteKYPFreqMat`. -/
theorem discreteKYPFreqMat_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (PiMat : Matrix (n ⊕ m) (n ⊕ m) ℝ) (ω : ℝ) :
    discreteKYPFreqMat A B PiMat ω =
      let z : ℂ := Complex.exp (Complex.I * ω)
      let Ac : Matrix n n ℂ := A.map Complex.ofRealHom
      let Bc : Matrix n m ℂ := B.map Complex.ofRealHom
      let Pic : Matrix (n ⊕ m) (n ⊕ m) ℂ := PiMat.map Complex.ofRealHom
      let G : Matrix (n ⊕ m) m ℂ := fromRows ((z • (1 : Matrix n n ℂ) - Ac)⁻¹ * Bc) 1
      Gᴴ * Pic * G := rfl

/-- `Matrix.discreteKYPFreqMat` is Hermitian whenever `PiMat` is symmetric. -/
theorem isHermitian_discreteKYPFreqMat {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {PiMat : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hPi : PiMat.IsSymm) (ω : ℝ) :
    (discreteKYPFreqMat A B PiMat ω).IsHermitian := by
  rw [discreteKYPFreqMat_def]
  dsimp only
  have hPic : (PiMat.map Complex.ofRealHom).IsHermitian := by
    ext i j
    simp [conjTranspose_apply, hPi.apply i j]
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    hPic.eq, Matrix.mul_assoc]

end Definitions

section Helpers

private def symMatSubmodule (ι : Type*) : Submodule ℝ (Matrix ι ι ℝ) where
  carrier := {S | S.IsSymm}
  zero_mem' := isSymm_zero
  add_mem' h1 h2 := h1.add h2
  smul_mem' c _ h := h.smul c

private abbrev SymMat (ι : Type*) := symMatSubmodule ι

private lemma posDef_real_iff {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} :
    M.PosDef ↔ M.IsSymm ∧ ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (M *ᵥ x) := by
  rw [posDef_iff_dotProduct_mulVec, isHermitian_iff_isSymm]
  simp only [star_trivial]

private lemma posSemidef_real_iff {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} :
    M.PosSemidef ↔ M.IsSymm ∧ ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  rw [posSemidef_iff_dotProduct_mulVec, isHermitian_iff_isSymm]
  simp only [star_trivial]

private lemma neg_discreteKYPMatrix_posDef_of_fdi_helper {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {PiMat : Matrix (n ⊕ m) (n ⊕ m) ℝ} {P : Matrix n n ℝ}
    (hPi : PiMat.IsSymm) (hP : P.IsSymm) (hLMI : (-(discreteKYPMatrix A B PiMat P)).PosDef)
    (ω : ℝ) (hdet : (Complex.exp (Complex.I * ω) • (1 : Matrix n n ℂ) -
      A.map Complex.ofRealHom).det ≠ 0) :
    (-(discreteKYPFreqMat A B PiMat ω)).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_discreteKYPFreqMat hPi ω).neg, fun u hu ↦ ?_⟩
  let z : ℂ := Complex.exp (Complex.I * ω)
  let Ac : Matrix n n ℂ := A.map Complex.ofRealHom
  let Bc : Matrix n m ℂ := B.map Complex.ofRealHom
  let Pc : Matrix n n ℂ := P.map Complex.ofRealHom
  let Pic : Matrix (n ⊕ m) (n ⊕ m) ℂ := PiMat.map Complex.ofRealHom
  have hdet_u : IsUnit (z • (1 : Matrix n n ℂ) - Ac).det := isUnit_iff_ne_zero.mpr hdet
  have hunit : IsUnit (z • (1 : Matrix n n ℂ) - Ac) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hdet_u
  let R : Matrix n m ℂ := (z • (1 : Matrix n n ℂ) - Ac)⁻¹ * Bc
  let x : n → ℂ := R *ᵥ u
  let v : n ⊕ m → ℂ := Sum.elim x u
  have hv : v ≠ 0 := fun h0 ↦ hu (by ext i; exact congr_fun h0 (Sum.inr i))
  have hAxBu : Ac *ᵥ x + Bc *ᵥ u = z • x := by
    have hmul : (z • (1 : Matrix n n ℂ) - Ac) * R = Bc := by
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet_u, Matrix.one_mul]
    have hvec : (z • (1 : Matrix n n ℂ) - Ac) *ᵥ x = Bc *ᵥ u := by
      rw [show x = R *ᵥ u from rfl, mulVec_mulVec, hmul]
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_iff_eq_add] at hvec
    exact (add_comm _ _).trans hvec.symm
  have hz_norm : star z * z = 1 := by
    rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    have : ‖z‖ = 1 := by simp [z]
    rw [this, one_pow, Complex.ofReal_one]
  have hLMIc : (-(discreteKYPMatrix A B PiMat P).map Complex.ofRealHom).PosDef := by
    rw [posDef_iff_dotProduct_mulVec] at hLMI ⊢
    refine ⟨?_, fun w hw ↦ ?_⟩
    · ext i j
      simp [conjTranspose_apply, (isSymm_discreteKYPMatrix hPi hP).apply i j]
    · set wr : n ⊕ m → ℝ := fun i ↦ (w i).re
      set wi : n ⊕ m → ℝ := fun i ↦ (w i).im
      have hne : wr ≠ 0 ∨ wi ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hw (by ext i; exact Complex.ext (congr_fun hall.1 i) (congr_fun hall.2 i))
      have hquad : star w ⬝ᵥ ((-(discreteKYPMatrix A B PiMat P).map Complex.ofRealHom) *ᵥ w) =
          ((wr ⬝ᵥ ((-(discreteKYPMatrix A B PiMat P)) *ᵥ wr) +
            wi ⬝ᵥ ((-(discreteKYPMatrix A B PiMat P)) *ᵥ wi) : ℝ) : ℂ) := by
        have hsym : (-(discreteKYPMatrix A B PiMat P)).IsSymm :=
          (A.isSymm_discreteKYPMatrix hPi hP).neg
        have hsym_ij : ∀ i j, (-(discreteKYPMatrix A B PiMat P) i j) =
            (-(discreteKYPMatrix A B PiMat P) j i) := fun i j ↦ by
          simpa using hsym.apply j i
        apply Complex.ext
        · simp [dotProduct, mulVec, wr, wi, Finset.sum_add_distrib]
          ring
        · simp only [dotProduct, mulVec, Complex.ofReal_im]
          have hskew : ∑ i, ∑ j, ((w i).re * (w j).im - (w i).im * (w j).re) *
              (-(discreteKYPMatrix A B PiMat P) i j) = 0 := by
            have hswap : ∑ i, ∑ j, ((w i).re * (w j).im - (w i).im * (w j).re) *
                (-(discreteKYPMatrix A B PiMat P) i j) =
                ∑ i, ∑ j, ((w i).re * (w j).im - (w i).im * (w j).re) *
                  (-(discreteKYPMatrix A B PiMat P) j i) :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsym_ij i j]
            rw [hswap, Finset.sum_comm]
            have hneg : ∑ y, ∑ x, ((w x).re * (w y).im - (w x).im * (w y).re) *
                (-(discreteKYPMatrix A B PiMat P) y x) =
                -(∑ i, ∑ j, ((w i).re * (w j).im - (w i).im * (w j).re) *
                  (-(discreteKYPMatrix A B PiMat P) i j)) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun x _ ↦ by ring
            have hss : (∑ y, ∑ x, ((w x).re * (w y).im - (w x).im * (w y).re) *
                (-(discreteKYPMatrix A B PiMat P) y x)) = 0 := by
              have hsame : (∑ y, ∑ x, ((w x).re * (w y).im - (w x).im * (w y).re) *
                  (-(discreteKYPMatrix A B PiMat P) y x)) =
                  ∑ i, ∑ j, ((w i).re * (w j).im - (w i).im * (w j).re) *
                    (-(discreteKYPMatrix A B PiMat P) i j) :=
                (hswap.trans Finset.sum_comm).symm
              linarith [hsame, hneg]
            exact hss
          have hpair : ∑ i, ∑ j, ((w i).re * (w j).im - (w i).im * (w j).re) *
              (-(discreteKYPMatrix A B PiMat P) i j) =
              (∑ x, star w x * ∑ x_1,
                (-(discreteKYPMatrix A B PiMat P).map ⇑Complex.ofRealHom) x x_1 * w x_1).im := by
            simp only [mul_neg, Finset.sum_neg_distrib,
              Pi.star_apply, RCLike.star_def, Matrix.neg_apply, map_apply,
              Complex.ofRealHom_eq_coe, neg_mul, Complex.im_sum, Complex.mul_im,
              Complex.conj_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
              add_zero, Complex.conj_im, Complex.mul_re, sub_zero, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          rw [← hpair, hskew]
      rw [hquad]
      have hnonneg : ∀ y : n ⊕ m → ℝ,
          0 ≤ y ⬝ᵥ ((-(discreteKYPMatrix A B PiMat P)) *ᵥ y) := fun y ↦ by
        by_cases h0 : y = 0
        · simp [h0]
        · simpa using (hLMI.2 h0).le
      exact_mod_cast (by
        rcases hne with hwr | hwi
        · exact add_pos_of_pos_of_nonneg (by simpa using hLMI.2 hwr) (hnonneg wi)
        · exact add_pos_of_nonneg_of_pos (hnonneg wr) (by simpa using hLMI.2 hwi))
  have hpos := (posDef_iff_dotProduct_mulVec.mp hLMIc).2 hv
  have hPcancel : star v ⬝ᵥ
      ((fromBlocks (Aᵀ * P * A - P) (Aᵀ * P * B) (Bᵀ * P * A) (Bᵀ * P * B)).map
        Complex.ofRealHom *ᵥ v) = 0 := by
    have hPc : Pcᴴ = Pc := by
      ext i j; simp [Pc, conjTranspose_apply, hP.apply i j]
    have hquad : star v ⬝ᵥ
        ((fromBlocks (Aᵀ * P * A - P) (Aᵀ * P * B) (Bᵀ * P * A) (Bᵀ * P * B)).map
          Complex.ofRealHom *ᵥ v) =
        star (Ac *ᵥ x + Bc *ᵥ u) ⬝ᵥ (Pc *ᵥ (Ac *ᵥ x + Bc *ᵥ u)) -
          star x ⬝ᵥ (Pc *ᵥ x) := by
      have hmap : (fromBlocks (Aᵀ * P * A - P) (Aᵀ * P * B) (Bᵀ * P * A) (Bᵀ * P * B)).map
          Complex.ofRealHom =
          fromBlocks (Acᴴ * Pc * Ac - Pc) (Acᴴ * Pc * Bc) (Bcᴴ * Pc * Ac) (Bcᴴ * Pc * Bc) := by
        ext (i | i) (j | j) <;>
          simp [fromBlocks, Ac, Bc, Pc, conjTranspose_apply, Matrix.sub_apply, Matrix.mul_apply]
      have hadjAc : ∀ (w₁ w₂ : n → ℂ),
          star w₂ ⬝ᵥ ((Acᴴ * Pc) *ᵥ w₁) = star (Ac *ᵥ w₂) ⬝ᵥ (Pc *ᵥ w₁) := fun w₁ w₂ ↦ by
        rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
      have hadjBc : ∀ (w₁ : n → ℂ) (w₂ : m → ℂ),
          star w₂ ⬝ᵥ ((Bcᴴ * Pc) *ᵥ w₁) = star (Bc *ᵥ w₂) ⬝ᵥ (Pc *ᵥ w₁) := fun w₁ w₂ ↦ by
        rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
      rw [hmap]
      have hsplit : star v ⬝ᵥ
          (fromBlocks (Acᴴ * Pc * Ac - Pc) (Acᴴ * Pc * Bc) (Bcᴴ * Pc * Ac) (Bcᴴ * Pc * Bc) *ᵥ v) =
          star x ⬝ᵥ ((Acᴴ * Pc * Ac - Pc) *ᵥ x + (Acᴴ * Pc * Bc) *ᵥ u) +
          star u ⬝ᵥ ((Bcᴴ * Pc * Ac) *ᵥ x + (Bcᴴ * Pc * Bc) *ᵥ u) := by
        simp only [v, dotProduct, mulVec, Pi.star_apply, Fintype.sum_sum_type, Sum.elim_inl,
          Sum.elim_inr, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
          fromBlocks_apply₂₂, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      rw [hsplit, sub_mulVec, dotProduct_add, dotProduct_sub, dotProduct_add,
        star_add, add_dotProduct, mulVec_add, dotProduct_add, dotProduct_add,
        ← mulVec_mulVec x (Acᴴ * Pc) Ac, hadjAc (Ac *ᵥ x) x,
        ← mulVec_mulVec u (Acᴴ * Pc) Bc, hadjAc (Bc *ᵥ u) x,
        ← mulVec_mulVec x (Bcᴴ * Pc) Ac, hadjBc (Ac *ᵥ x) u,
        ← mulVec_mulVec u (Bcᴴ * Pc) Bc, hadjBc (Bc *ᵥ u) u]
      ring
    rw [hquad, hAxBu]
    have hsmul : star (z • x) ⬝ᵥ (Pc *ᵥ (z • x)) = (star z * z) * (star x ⬝ᵥ (Pc *ᵥ x)) := by
      simp only [dotProduct, mulVec, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsmul, hz_norm, one_mul, sub_self]
  have hfreq : star u ⬝ᵥ ((-(discreteKYPFreqMat A B PiMat ω)) *ᵥ u) =
      star v ⬝ᵥ ((-(discreteKYPMatrix A B PiMat P).map Complex.ofRealHom) *ᵥ v) := by
    rw [discreteKYPMatrix_def, discreteKYPFreqMat_def]
    dsimp only
    have hnegP : star v ⬝ᵥ
        ((-(fromBlocks (Aᵀ * P * A - P) (Aᵀ * P * B) (Bᵀ * P * A) (Bᵀ * P * B)).map
          Complex.ofRealHom) *ᵥ v) = 0 := by
      rw [Matrix.neg_mulVec, dotProduct_neg, hPcancel, neg_zero]
    rw [Matrix.map_add _ (map_add _), neg_add, add_mulVec, dotProduct_add, hnegP, add_zero]
    let G : Matrix (n ⊕ m) m ℂ := fromRows R (1 : Matrix m m ℂ)
    have hGv : G *ᵥ u = v := by
      ext (i | i)
      · simp [G, v, x, R]
      · simp [G, v, one_mulVec]
    have hstar : star u ᵥ* Gᴴ = star v := by
      rw [← hGv]
      ext j
      simp only [vecMul, mulVec, dotProduct, Pi.star_apply, conjTranspose_apply, star_sum,
        star_mul']
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm (star (u i)) (star (G j i))
    change star u ⬝ᵥ ((-(Gᴴ * Pic * G)) *ᵥ u) = star v ⬝ᵥ ((-Pic) *ᵥ v)
    rw [neg_mulVec, dotProduct_neg, neg_mulVec, dotProduct_neg]
    congr 1
    rw [Matrix.mul_assoc]
    simp only [← mulVec_mulVec, dotProduct_mulVec, hGv, hstar]
  rwa [hfreq]

private lemma isOpen_neg_posDef_symMat (ι : Type*) [Finite ι] :
    IsOpen {S : SymMat ι | (-S.val).PosDef} := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [isOpen_induced_iff]
  refine ⟨{M : Matrix ι ι ℝ | ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ ((-M) *ᵥ x)}, ?_, ?_⟩
  · by_cases hne : IsEmpty ι
    · have huniv : {M : Matrix ι ι ℝ | ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ ((-M) *ᵥ x)} = Set.univ := by
        ext M
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact fun x hx ↦ False.elim (hx (by ext i; exact hne.elim i))
      rw [huniv]
      exact isOpen_univ
    · have : Nonempty ι := not_isEmpty_iff.mp hne
      rw [isOpen_iff_mem_nhds]
      intro M hpos
      change ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ ((-M) *ᵥ x) at hpos
      let sp : Set (EuclideanSpace ℝ ι) := Metric.sphere 0 1
      have hcomp : IsCompact sp := isCompact_sphere 0 1
      have hsp_ne : sp.Nonempty := by
        obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
        refine ⟨EuclideanSpace.single i₀ 1, ?_⟩
        simp [sp]
      let q : EuclideanSpace ℝ ι → ℝ := fun x ↦ x.ofLp ⬝ᵥ ((-M) *ᵥ x.ofLp)
      have hcont : Continuous q := by
        unfold q dotProduct mulVec
        fun_prop
      obtain ⟨xmin, hxmin_mem, hxmin_le⟩ := hcomp.exists_isMinOn hsp_ne hcont.continuousOn
      have hxmin_ne : xmin.ofLp ≠ 0 := by
        intro h0
        have hnorm : ‖xmin‖ = 1 := by simpa [sp] using hxmin_mem
        have : xmin = 0 := WithLp.ofLp_injective 2 h0
        simp [this] at hnorm
      set δ : ℝ := q xmin
      have hδ : 0 < δ := hpos xmin.ofLp hxmin_ne
      have hcard : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      set ε : ℝ := δ / (2 * (Fintype.card ι : ℝ) ^ 2)
      have hε : 0 < ε := by positivity
      have hnhds : {T : Matrix ι ι ℝ |
          ∀ i ∈ (Set.univ : Set ι), ∀ j ∈ (Set.univ : Set ι),
            T i j ∈ Metric.ball (M i j) ε} ∈ nhds M := by
        have hcoord : ∀ i j : ι,
            {T : Matrix ι ι ℝ | T i j ∈ Metric.ball (M i j) ε} ∈ nhds M := fun i j ↦
          (by fun_prop : Continuous fun T : Matrix ι ι ℝ ↦ T i j).continuousAt.preimage_mem_nhds
            (Metric.ball_mem_nhds (M i j) hε)
        have hall : (⋂ i ∈ (Finset.univ : Finset ι), ⋂ j ∈ (Finset.univ : Finset ι),
            {T : Matrix ι ι ℝ | T i j ∈ Metric.ball (M i j) ε}) ∈ nhds M :=
          (Filter.biInter_finset_mem Finset.univ).mpr fun i _ ↦
            (Filter.biInter_finset_mem Finset.univ).mpr fun j _ ↦ hcoord i j
        refine Filter.mem_of_superset hall ?_
        intro T hT i _ j _
        simp only [Set.mem_iInter, Finset.mem_univ, Set.mem_ofPred_eq, true_imp_iff] at hT
        exact hT i j
      refine Filter.mem_of_superset hnhds ?_
      intro T hT y hy
      let v : EuclideanSpace ℝ ι := WithLp.toLp 2 y
      have hv_ne : v ≠ 0 := fun h0 ↦ hy (congr_arg WithLp.ofLp h0)
      have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      let u : EuclideanSpace ℝ ι := (‖v‖⁻¹) • v
      have hu_mem : u ∈ sp := by
        simp [sp, u, norm_smul, inv_mul_cancel₀ hv_norm.ne']
      have hδ_le : δ ≤ q u := hxmin_le hu_mem
      have hu_coord : ∀ i : ι, |u.ofLp i| ≤ 1 := fun i ↦ by
        have h1 : ‖u.ofLp i‖ ≤ ‖u‖ := PiLp.norm_apply_le u i
        have hu1 : ‖u‖ = 1 := by simpa [sp] using hu_mem
        simpa [Real.norm_eq_abs, hu1] using h1
      have hentry : ∀ i j : ι, |T i j - M i j| ≤ ε := fun i j ↦ by
        have hmem := hT i (Set.mem_univ i) j (Set.mem_univ j)
        rw [Metric.mem_ball, Real.dist_eq] at hmem
        exact hmem.le
      have hdiff : q u - u.ofLp ⬝ᵥ ((-T) *ᵥ u.ofLp) ≤ δ / 2 := by
        have hsum : q u - u.ofLp ⬝ᵥ ((-T) *ᵥ u.ofLp) =
            ∑ i : ι, ∑ j : ι, u.ofLp i * (T i j - M i j) * u.ofLp j := by
          simp only [q, dotProduct, mulVec, Matrix.neg_apply, Finset.mul_sum,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum]
        calc ∑ i : ι, ∑ j : ι, u.ofLp i * (T i j - M i j) * u.ofLp j
            ≤ ∑ i : ι, ∑ j : ι, |u.ofLp i * (T i j - M i j) * u.ofLp j| :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ le_abs_self _
          _ ≤ ∑ _i : ι, ∑ _j : ι, ε := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul, abs_mul]
              calc |u.ofLp i| * |T i j - M i j| * |u.ofLp j|
                  ≤ 1 * ε * 1 := by
                    gcongr
                    · exact hu_coord i
                    · exact hentry i j
                    · exact hu_coord j
                _ = ε := by ring
          _ = (Fintype.card ι : ℝ) ^ 2 * ε := by
              simp [sq, mul_assoc]
          _ = δ / 2 := by
              dsimp only [ε]
              field_simp
      have hu_pos : 0 < u.ofLp ⬝ᵥ ((-T) *ᵥ u.ofLp) := by linarith
      have hy_eq : y = ‖v‖ • u.ofLp := by
        ext i
        dsimp only [u, v]
        simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
        rw [← mul_assoc, mul_inv_cancel₀ hv_norm.ne', one_mul]
      have hscale : y ⬝ᵥ ((-T) *ᵥ y) = ‖v‖ ^ 2 * (u.ofLp ⬝ᵥ ((-T) *ᵥ u.ofLp)) := by
        rw [hy_eq]
        simp only [dotProduct, mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hscale]
      exact mul_pos (sq_pos_of_pos hv_norm) hu_pos
  · ext S
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, posDef_real_iff,
      (show S.val.IsSymm from S.property).neg, true_and]

private lemma convex_neg_posDef_symMat (ι : Type*) [Finite ι] :
    Convex ℝ {S : SymMat ι | (-S.val).PosDef} := by
  have : Fintype ι := Fintype.ofFinite ι
  intro S₁ h₁ S₂ h₂ a b ha hb hab
  change (-S₁.val).PosDef at h₁
  change (-S₂.val).PosDef at h₂
  change (-(a • S₁ + b • S₂).val).PosDef
  rw [posDef_real_iff] at h₁ h₂ ⊢
  refine ⟨(a • S₁ + b • S₂).property.neg, fun x hx ↦ ?_⟩
  have hlin : x ⬝ᵥ ((-(a • S₁ + b • S₂).val) *ᵥ x) =
      a * (x ⬝ᵥ ((-S₁.val) *ᵥ x)) + b * (x ⬝ᵥ ((-S₂.val) *ᵥ x)) := by
    simp only [Submodule.coe_add, Submodule.coe_smul, neg_add, ← smul_neg, add_mulVec,
      smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [hlin]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp [h₂.2 x hx]
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (h₁.2 x hx))
      (mul_nonneg hb (h₂.2 x hx).le)

private lemma exists_symm_trace_eq_dual {ι : Type*} [Fintype ι]
    (φ : StrongDual ℝ (SymMat ι)) :
    ∃ W : Matrix ι ι ℝ, W.IsSymm ∧ ∀ S : SymMat ι, φ S = (W * S.val).trace := by
  classical
  let E : ι → ι → SymMat ι := fun i j ↦
    ⟨single i j (1 : ℝ) + single j i (1 : ℝ),
      show (single i j (1 : ℝ) + single j i (1 : ℝ)).IsSymm by
        ext a b
        simp only [Matrix.add_apply, transpose_apply, single_apply, and_comm, add_comm]⟩
  have hE_apply : ∀ i j a b,
      (E i j).val a b = (if i = a ∧ j = b then 1 else 0) + (if j = a ∧ i = b then 1 else 0) :=
    fun _ _ _ _ ↦ rfl
  have hE_symm : ∀ i j, E j i = E i j := fun i j ↦ by
    ext a b
    simp only [hE_apply]
    ring
  let W : Matrix ι ι ℝ := Matrix.of fun i j ↦ φ (E i j) / 2
  refine ⟨W, ?_, fun S ↦ ?_⟩
  · ext i j
    dsimp only [W, transpose_apply, of_apply]
    rw [hE_symm]
  · have hdecomp : S = ∑ i, ∑ j, (S.val i j / 2) • E i j := by
      ext a b
      simp only [Submodule.coe_sum, Submodule.coe_smul, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, hE_apply, mul_add, Finset.sum_add_distrib]
      have hs1 : ∑ i, ∑ j, (S.val i j / 2) * (if i = a ∧ j = b then (1 : ℝ) else 0) =
          S.val a b / 2 := by
        simp [ite_and, Finset.sum_ite_eq']
      have hs2 : ∑ i, ∑ j, (S.val i j / 2) * (if j = a ∧ i = b then (1 : ℝ) else 0) =
          S.val b a / 2 := by
        simp [ite_and, Finset.sum_ite_eq']
      rw [hs1, hs2, (show S.val.IsSymm from S.property).apply b a]
      ring
    conv_lhs => rw [hdecomp]
    simp only [map_sum, map_smul, smul_eq_mul, trace, diag_apply, Matrix.mul_apply, W, of_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(show S.val.IsSymm from S.property).apply j i]
    ring

private lemma exists_unitary_mul_eq_of_mul_transpose_eq {n r : Type*}
    [Finite n] [Fintype r] [DecidableEq r]
    {X₁ X₀ : Matrix n r ℝ} (h : X₁ * X₁ᵀ = X₀ * X₀ᵀ) :
    ∃ U ∈ unitaryGroup r ℂ,
      X₁.map Complex.ofRealHom = X₀.map Complex.ofRealHom * U := by
  classical
  have : Fintype n := Fintype.ofFinite n
  let V := EuclideanSpace ℝ r
  let T₀ : EuclideanSpace ℝ n →ₗ[ℝ] V :=
    { toFun := fun y ↦ WithLp.toLp 2 (X₀ᵀ *ᵥ y.ofLp)
      map_add' := fun y₁ y₂ ↦ by
        rw [WithLp.ofLp_add, mulVec_add, WithLp.toLp_add]
      map_smul' := fun c y ↦ by
        rw [WithLp.ofLp_smul, mulVec_smul, WithLp.toLp_smul]
        rfl }
  let T₁ : EuclideanSpace ℝ n →ₗ[ℝ] V :=
    { toFun := fun y ↦ WithLp.toLp 2 (X₁ᵀ *ᵥ y.ofLp)
      map_add' := fun y₁ y₂ ↦ by
        rw [WithLp.ofLp_add, mulVec_add, WithLp.toLp_add]
      map_smul' := fun c y ↦ by
        rw [WithLp.ofLp_smul, mulVec_smul, WithLp.toLp_smul]
        rfl }
  have hnorm : ∀ y : EuclideanSpace ℝ n, ‖T₁ y‖ = ‖T₀ y‖ := by
    intro y
    have hsq : ∀ M : Matrix n r ℝ,
        ‖(WithLp.toLp 2 (Mᵀ *ᵥ y.ofLp) : V)‖ ^ 2 = y.ofLp ⬝ᵥ ((M * Mᵀ) *ᵥ y.ofLp) := fun M ↦ by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq, abs_mul_abs_self, mulVec, dotProduct,
        transpose_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have h12 : ‖T₁ y‖ ^ 2 = ‖T₀ y‖ ^ 2 := by
      dsimp only [T₁, T₀, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hsq X₁, hsq X₀, h]
    nlinarith [norm_nonneg (T₁ y), norm_nonneg (T₀ y)]
  let S : Submodule ℝ V := LinearMap.range T₀
  have hwelldef : ∀ y₁ y₂ : EuclideanSpace ℝ n, T₀ y₁ = T₀ y₂ → T₁ y₁ = T₁ y₂ := by
    intro y₁ y₂ hy
    have h0 : ‖T₁ (y₁ - y₂)‖ = 0 := by
      rw [hnorm, map_sub, hy, sub_self, norm_zero]
    rw [map_sub] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  let Llin : S →ₗ[ℝ] V :=
    { toFun := fun s ↦ T₁ s.property.choose
      map_add' := fun s₁ s₂ ↦ by
        have h1 := s₁.property.choose_spec
        have h2 := s₂.property.choose_spec
        have h12 := (s₁ + s₂).property.choose_spec
        rw [← map_add T₁]
        exact hwelldef _ _ (h12.trans (by simp [h1, h2]))
      map_smul' := fun c s ↦ by
        have h1 := s.property.choose_spec
        have hcs := (c • s).property.choose_spec
        rw [← map_smul T₁]
        exact hwelldef _ _ (hcs.trans (by simp [h1])) }
  let L : S →ₗᵢ[ℝ] V :=
    { toLinearMap := Llin
      norm_map' := fun s ↦ by
        dsimp only [Llin, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hnorm, s.property.choose_spec]
        rfl }
  let E : V →ₗᵢ[ℝ] V := L.extend
  let Q : Matrix r r ℝ := Matrix.of fun i j ↦ (E (EuclideanSpace.single j 1)).ofLp i
  have hQ_orth : Qᵀ * Q = 1 := by
    ext i j
    have hij := E.inner_map_map (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
    rw [PiLp.inner_apply, PiLp.inner_apply] at hij
    simp only [Q, Matrix.mul_apply, Matrix.one_apply, transpose_apply, of_apply,
      RCLike.inner_apply, conj_trivial, PiLp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hij ⊢
    simpa [eq_comm] using hij
  have hEQ : ∀ y : EuclideanSpace ℝ n, E (T₀ y) = T₁ y := fun y ↦ by
    have hmem : T₀ y ∈ S := ⟨y, rfl⟩
    have := L.extend_apply ⟨T₀ y, hmem⟩
    dsimp only [E, L, Llin, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk] at this
    exact this.trans (hwelldef _ _ hmem.choose_spec)
  have hQX : Q * X₀ᵀ = X₁ᵀ := by
    ext i j
    have hsum_single : T₀ (EuclideanSpace.single j 1) =
        ∑ k : r, X₀ j k • EuclideanSpace.single k 1 := by
      ext a
      simp only [T₀, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_sum, WithLp.ofLp_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, transpose_apply,
        PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      rw [Finset.sum_ite_eq]
      simp
    have hy := congr_arg (fun v : V ↦ v.ofLp i) (hEQ (EuclideanSpace.single j 1))
    rw [hsum_single, map_sum] at hy
    simp only [map_smul] at hy
    have hrhs : (T₁ (EuclideanSpace.single j 1)).ofLp i = X₁ j i := by
      simp [T₁]
    have hofLp : ∀ (s : Finset r) (f : r → V),
        (∑ x ∈ s, f x).ofLp i = ∑ x ∈ s, (f x).ofLp i := by
      intro s f
      dsimp only [V]
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [hrhs, hofLp] at hy
    dsimp only [V] at hy
    simp only [PiLp.smul_apply, smul_eq_mul] at hy
    simp only [transpose_apply]
    rw [← hy]
    simp [Q, Matrix.mul_apply, mul_comm]
  let U : Matrix r r ℂ := Qᵀ.map Complex.ofRealHom
  refine ⟨U, ?_, ?_⟩
  · rw [mem_unitaryGroup_iff]
    have h1 : U * star U = (Qᵀ * Q).map Complex.ofRealHom := by
      ext i j
      simp [U, Matrix.mul_apply, star_apply, RCLike.star_def, Complex.conj_ofReal]
    rw [h1, hQ_orth]
    simp
  · have hXQ : X₀ * Qᵀ = X₁ := by
      rw [← transpose_transpose (X₀ * Qᵀ), transpose_mul, transpose_transpose, hQX,
        transpose_transpose]
    calc X₁.map Complex.ofRealHom
        = (X₀ * Qᵀ).map Complex.ofRealHom := by rw [hXQ]
      _ = X₀.map Complex.ofRealHom * U := by
          ext i j
          simp [U, Matrix.mul_apply]

private lemma quad_form_fromBlocks {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M : Matrix n n ℝ)
    (x : n → ℝ) (u : m → ℝ) :
    let y : n → ℝ := A *ᵥ x + B *ᵥ u
    let z : n ⊕ m → ℝ := Sum.elim x u
    y ⬝ᵥ (M *ᵥ y) - x ⬝ᵥ (M *ᵥ x) =
      z ⬝ᵥ (fromBlocks (Aᵀ * M * A - M) (Aᵀ * M * B) (Bᵀ * M * A) (Bᵀ * M * B) *ᵥ z) := by
  intro y z
  have hadjA : ∀ (w₁ w₂ : n → ℝ),
      (A *ᵥ w₂) ⬝ᵥ (M *ᵥ w₁) = w₂ ⬝ᵥ ((Aᵀ * M) *ᵥ w₁) := fun w₁ w₂ ↦ by
    rw [dotProduct_comm, dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, mulVec_mulVec]
  have hadjB : ∀ (w₁ : n → ℝ) (w₂ : m → ℝ),
      (B *ᵥ w₂) ⬝ᵥ (M *ᵥ w₁) = w₂ ⬝ᵥ ((Bᵀ * M) *ᵥ w₁) := fun w₁ w₂ ↦ by
    rw [dotProduct_comm, dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, mulVec_mulVec]
  have hsplit : z ⬝ᵥ
      (fromBlocks (Aᵀ * M * A - M) (Aᵀ * M * B) (Bᵀ * M * A) (Bᵀ * M * B) *ᵥ z) =
      x ⬝ᵥ ((Aᵀ * M * A - M) *ᵥ x + (Aᵀ * M * B) *ᵥ u) +
      u ⬝ᵥ ((Bᵀ * M * A) *ᵥ x + (Bᵀ * M * B) *ᵥ u) := by
    simp only [z, dotProduct, mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  dsimp only [y]
  rw [hsplit, sub_mulVec, dotProduct_add, dotProduct_sub, dotProduct_add,
    add_dotProduct, mulVec_add, dotProduct_add, dotProduct_add,
    hadjA (A *ᵥ x) x, hadjA (B *ᵥ u) x, hadjB (A *ᵥ x) u, hadjB (B *ᵥ u) u]
  simp only [mulVec_mulVec]
  ring

private lemma trace_kyp_quad_eq {n m : Type*}
    [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M : Matrix n n ℝ)
    (G0 : Matrix (n ⊕ m) (n ⊕ m) ℝ) :
    let X₀ : Matrix n (n ⊕ m) ℝ := of fun i k ↦ G0 (Sum.inl i) k
    let U₀ : Matrix m (n ⊕ m) ℝ := of fun j k ↦ G0 (Sum.inr j) k
    let X₁ : Matrix n (n ⊕ m) ℝ := A * X₀ + B * U₀
    (M * (X₁ * X₁ᵀ - X₀ * X₀ᵀ)).trace =
      (G0 * G0ᵀ * fromBlocks (Aᵀ * M * A - M) (Aᵀ * M * B) (Bᵀ * M * A) (Bᵀ * M * B)).trace := by
  intro X₀ U₀ X₁
  have hcyc1 : (M * (X₁ * X₁ᵀ - X₀ * X₀ᵀ)).trace =
      (X₁ᵀ * M * X₁ - X₀ᵀ * M * X₀).trace := by
    rw [Matrix.mul_sub, trace_sub, ← Matrix.mul_assoc, trace_mul_comm (M * X₁) X₁ᵀ,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm (M * X₀) X₀ᵀ, ← trace_sub,
      Matrix.mul_assoc, Matrix.mul_assoc]
  have hcyc2 : (G0 * G0ᵀ * fromBlocks (Aᵀ * M * A - M) (Aᵀ * M * B)
      (Bᵀ * M * A) (Bᵀ * M * B)).trace =
      (G0ᵀ * fromBlocks (Aᵀ * M * A - M) (Aᵀ * M * B)
        (Bᵀ * M * A) (Bᵀ * M * B) * G0).trace := by
    rw [Matrix.mul_assoc, trace_mul_comm G0 (G0ᵀ * _)]
  rw [hcyc1, hcyc2]
  simp only [Matrix.trace, Matrix.diag, Matrix.sub_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let x : n → ℝ := fun i ↦ G0 (Sum.inl i) k
  let u : m → ℝ := fun j ↦ G0 (Sum.inr j) k
  have hX₁k : ∀ i, X₁ i k = (A *ᵥ x + B *ᵥ u) i := fun i ↦ by
    simp [X₁, X₀, U₀, x, u, of_apply, Matrix.add_apply, Matrix.mul_apply, mulVec, dotProduct]
  have hcol1 : (X₁ᵀ * M * X₁) k k = (A *ᵥ x + B *ᵥ u) ⬝ᵥ (M *ᵥ (A *ᵥ x + B *ᵥ u)) := by
    simp only [Matrix.mul_apply, transpose_apply, hX₁k, dotProduct, mulVec]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hcol0 : (X₀ᵀ * M * X₀) k k = x ⬝ᵥ (M *ᵥ x) := by
    simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, X₀, x, of_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hcolz : (G0ᵀ * fromBlocks (Aᵀ * M * A - M) (Aᵀ * M * B)
      (Bᵀ * M * A) (Bᵀ * M * B) * G0) k k =
      (Sum.elim x u) ⬝ᵥ (fromBlocks (Aᵀ * M * A - M) (Aᵀ * M * B)
        (Bᵀ * M * A) (Bᵀ * M * B) *ᵥ (Sum.elim x u)) := by
    have hz : (fun a : n ⊕ m ↦ G0 a k) = Sum.elim x u := by
      ext a; cases a <;> rfl
    simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, ← hz]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hcol1, hcol0, hcolz]
  exact quad_form_fromBlocks A B M x u

end Helpers

section MainTheorems

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **Discrete-Time Kalman–Yakubovich–Popov Lemma** (Rantzer, 1996):
given $A \in \mathbb{R}^{n \times n}$, $B \in \mathbb{R}^{n \times m}$, and a real symmetric
matrix $\Pi \in \mathbb{R}^{(n+m) \times (n+m)}$ such that $\det(e^{i\omega} I - A) \neq 0$ for
all $\omega \in \mathbb{R}$, the strict frequency-domain inequality
$G(\omega)^* \Pi_{\mathbb{C}} G(\omega) \prec 0$ holds for all $\omega \in \mathbb{R}$ if and
only if there exists a real symmetric matrix $P = P^\top \in \mathbb{R}^{n \times n}$ satisfying
the strict LMI
$\Pi + \begin{bmatrix} A^\top P A - P & A^\top P B \\ B^\top P A & B^\top P B \end{bmatrix}
\prec 0$. -/
theorem exists_isSymm_discreteKYP_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {PiMat : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hPi : PiMat.IsSymm)
    (hdet : ∀ ω : ℝ, (Complex.exp (Complex.I * ω) • (1 : Matrix n n ℂ) -
      A.map Complex.ofRealHom).det ≠ 0) :
    (∀ ω : ℝ, (-(discreteKYPFreqMat A B PiMat ω)).PosDef) ↔
      ∃ P : Matrix n n ℝ, P.IsSymm ∧ (-(discreteKYPMatrix A B PiMat P)).PosDef := by
  refine ⟨fun hfdi ↦ ?_, fun ⟨P, hP, hLMI⟩ ω ↦
    neg_discreteKYPMatrix_posDef_of_fdi_helper hPi hP hLMI ω (hdet ω)⟩
  by_contra hno
  push Not at hno
  let Copen : Set (SymMat (n ⊕ m)) := {S | (-S.val).PosDef}
  let Lmap : SymMat n →ₗ[ℝ] SymMat (n ⊕ m) :=
    { toFun := fun P ↦
        ⟨fromBlocks (Aᵀ * P.val * A - P.val) (Aᵀ * P.val * B) (Bᵀ * P.val * A) (Bᵀ * P.val * B), by
          change (fromBlocks (Aᵀ * P.val * A - P.val) (Aᵀ * P.val * B)
            (Bᵀ * P.val * A) (Bᵀ * P.val * B)).IsSymm
          have hz : (0 : Matrix (n ⊕ m) (n ⊕ m) ℝ).IsSymm := isSymm_zero
          have := isSymm_discreteKYPMatrix (A := A) (B := B) hz P.property
          simpa [discreteKYPMatrix_def] using this⟩
      map_add' := fun P Q ↦ by
        ext (i | i) (j | j)
        · simp [fromBlocks, Matrix.add_mul, Matrix.mul_add]; ring
        · simp [fromBlocks, Matrix.add_mul, Matrix.mul_add, Matrix.add_apply]
        · simp [fromBlocks, Matrix.add_mul, Matrix.mul_add, Matrix.add_apply]
        · simp [fromBlocks, Matrix.add_mul, Matrix.mul_add, Matrix.add_apply]
      map_smul' := fun c P ↦ by
        ext (i | i) (j | j)
        · simp [fromBlocks, Matrix.smul_mul, Matrix.mul_smul]; ring
        · simp [fromBlocks, Matrix.smul_mul]
        · simp [fromBlocks, Matrix.mul_smul]
        · simp [fromBlocks] }
  let Kaff : Set (SymMat (n ⊕ m)) :=
    {S | ∃ P : SymMat n, S = ⟨PiMat, hPi⟩ + Lmap P}
  have hdisj : Disjoint Copen Kaff := by
    rw [Set.disjoint_left]
    rintro S hS ⟨P, rfl⟩
    exact hno P.val P.property hS
  have hKconv : Convex ℝ Kaff := by
    rintro _ ⟨P₁, rfl⟩ _ ⟨P₂, rfl⟩ a b _ _ hab
    refine ⟨a • P₁ + b • P₂, ?_⟩
    calc a • (⟨PiMat, hPi⟩ + Lmap P₁) + b • (⟨PiMat, hPi⟩ + Lmap P₂)
        = (a + b) • ⟨PiMat, hPi⟩ + (a • Lmap P₁ + b • Lmap P₂) := by
          rw [smul_add, smul_add, add_smul]
          abel
      _ = ⟨PiMat, hPi⟩ + Lmap (a • P₁ + b • P₂) := by
          rw [hab, one_smul, map_add, map_smul, map_smul]
  obtain ⟨φ, u, hlt, hge⟩ := geometric_hahn_banach_open
    (convex_neg_posDef_symMat (n ⊕ m)) (isOpen_neg_posDef_symMat (n ⊕ m)) hKconv hdisj
  let negOne : SymMat (n ⊕ m) := ⟨-1, (isSymm_one (α := ℝ)).neg⟩
  have hnegOne_mem : negOne ∈ Copen := by
    change (-(-1 : Matrix (n ⊕ m) (n ⊕ m) ℝ)).PosDef
    rw [neg_neg]
    exact PosDef.one
  have hu_nonneg : 0 ≤ u := by
    by_contra hu
    push Not at hu
    let t : ℝ := u / φ negOne
    have hphi_neg : φ negOne < 0 := by
      have h2 : ∀ s : ℝ, 0 < s → s * φ negOne < u := fun s hs ↦ by
        have hmem : s • negOne ∈ Copen := by
          change (-(s • (-1 : Matrix (n ⊕ m) (n ⊕ m) ℝ))).PosDef
          rw [smul_neg, neg_neg]
          exact PosDef.one.smul hs
        simpa [map_smul] using hlt (s • negOne) hmem
      by_contra hnonneg
      push Not at hnonneg
      have := h2 ((|u| + 1) / (φ negOne + 1)) (by positivity)
      have hmul : ((|u| + 1) / (φ negOne + 1)) * φ negOne ≥ 0 := by positivity
      linarith
    have ht : 0 < t := div_pos_of_neg_of_neg hu hphi_neg
    have hmem : t • negOne ∈ Copen := by
      change (-(t • (-1 : Matrix (n ⊕ m) (n ⊕ m) ℝ))).PosDef
      rw [smul_neg, neg_neg]
      exact PosDef.one.smul ht
    have hlt_t := hlt (t • negOne) hmem
    rw [map_smul, smul_eq_mul] at hlt_t
    have hcancel : t * φ negOne = u := div_mul_cancel₀ _ hphi_neg.ne
    linarith
  have hφ_Pi : 0 ≤ φ ⟨PiMat, hPi⟩ := by
    have h0 : (⟨PiMat, hPi⟩ : SymMat (n ⊕ m)) ∈ Kaff :=
      ⟨0, by ext i j; simp [Lmap]⟩
    linarith [hge ⟨PiMat, hPi⟩ h0]
  have hφ_L : ∀ P : SymMat n, φ (Lmap P) = 0 := fun P ↦ by
    have hbound : ∀ t : ℝ, u ≤ φ ⟨PiMat, hPi⟩ + t * φ (Lmap P) := fun t ↦ by
      have hmem : ⟨PiMat, hPi⟩ + Lmap (t • P) ∈ Kaff := ⟨t • P, rfl⟩
      have := hge _ hmem
      rwa [map_add, map_smul, map_smul, smul_eq_mul] at this
    by_contra hne
    have := hbound ((u - φ ⟨PiMat, hPi⟩ - 1) / φ (Lmap P))
    rw [div_mul_cancel₀ _ hne] at this
    linarith
  obtain ⟨W, hW_symm, hW_eq⟩ := exists_symm_trace_eq_dual φ
  have hW_psd : W.PosSemidef := by
    rw [posSemidef_real_iff]
    refine ⟨hW_symm, fun w ↦ ?_⟩
    by_cases hw : w = 0
    · simp [hw]
    · have hsym_t : ∀ t : ℝ, (-(t • vecMulVec w w) - (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ)).IsSymm :=
        fun t ↦ by
          ext i j
          simp [vecMulVec_apply, Matrix.one_apply, eq_comm, mul_comm]
      have hlt_t : ∀ t : ℝ, 0 < t →
          φ ⟨-(t • vecMulVec w w) - 1, hsym_t t⟩ < u := fun t ht ↦ by
        apply hlt
        change (-(-(t • vecMulVec w w) - (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ))).PosDef
        rw [posDef_real_iff]
        refine ⟨(hsym_t t).neg, fun y hy ↦ ?_⟩
        have hquad : y ⬝ᵥ ((-(-(t • vecMulVec w w) - 1)) *ᵥ y) =
            t * (y ⬝ᵥ w) ^ 2 + y ⬝ᵥ y := by
          have h1 : ∀ i, ((-(-(t • vecMulVec w w) - 1)) *ᵥ y) i =
              y i + t * (y ⬝ᵥ w) * w i := fun i ↦ by
            simp only [neg_sub, sub_neg_eq_add, mulVec, dotProduct, Matrix.add_apply,
              Matrix.smul_apply, Matrix.one_apply, vecMulVec_apply, smul_eq_mul, add_mul,
              ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
            refine congr_arg₂ (· + ·) ?_ ?_
            · simp
            · refine Finset.sum_congr rfl fun j _ ↦ by ring
          simp only [dotProduct, h1, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
            Finset.sum_mul, sq]
          rw [add_comm]
          refine congr_arg₂ (· + ·) ?_ rfl
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hquad]
        have hyy : 0 < y ⬝ᵥ y := by
          obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
          exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (y i))
            ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
        linarith [mul_nonneg ht.le (sq_nonneg (y ⬝ᵥ w))]
      have htr_eq : ∀ t : ℝ,
          φ ⟨-(t • vecMulVec w w) - 1, hsym_t t⟩ =
          -t * (w ⬝ᵥ (W *ᵥ w)) - W.trace := fun t ↦ by
        rw [hW_eq]
        simp only [trace, diag_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.neg_apply,
          Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, mul_sub, mul_neg, mul_one,
          Finset.sum_sub_distrib, dotProduct, mulVec, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      by_contra hneg_w
      push Not at hneg_w
      let t₀ : ℝ := max 1 ((u + W.trace + 1) / (-(w ⬝ᵥ (W *ᵥ w))))
      have hpos_t : 0 < t₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hge_t : (u + W.trace + 1) / (-(w ⬝ᵥ (W *ᵥ w))) ≤ t₀ := le_max_right _ _
      have := hlt_t t₀ hpos_t
      rw [htr_eq] at this
      have hden_pos : 0 < -(w ⬝ᵥ (W *ᵥ w)) := by linarith
      have hmul_ge : u + W.trace + 1 ≤ t₀ * (-(w ⬝ᵥ (W *ᵥ w))) := by
        calc u + W.trace + 1
            = ((u + W.trace + 1) / (-(w ⬝ᵥ (W *ᵥ w)))) * (-(w ⬝ᵥ (W *ᵥ w))) :=
              (div_mul_cancel₀ _ hden_pos.ne').symm
          _ ≤ t₀ * (-(w ⬝ᵥ (W *ᵥ w))) :=
              mul_le_mul_of_nonneg_right hge_t hden_pos.le
      linarith
  have hW_ne : W ≠ 0 := by
    intro hW0
    have h1 := hlt negOne hnegOne_mem
    have h2 := hge ⟨PiMat, hPi⟩ ⟨0, by simp⟩
    rw [hW_eq, hW0, Matrix.zero_mul, trace_zero] at h1 h2
    linarith
  obtain ⟨F, hF⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp hW_psd
  rw [conjTranspose_eq_transpose_of_trivial] at hF
  let G0 : Matrix (n ⊕ m) (n ⊕ m) ℝ := Fᵀ
  have hW_GG : W = G0 * G0ᵀ := by simpa [G0] using hF
  let X₀ : Matrix n (n ⊕ m) ℝ := of fun i k ↦ G0 (Sum.inl i) k
  let U₀ : Matrix m (n ⊕ m) ℝ := of fun j k ↦ G0 (Sum.inr j) k
  let X₁ : Matrix n (n ⊕ m) ℝ := A * X₀ + B * U₀
  have hXX : X₁ * X₁ᵀ = X₀ * X₀ᵀ := by
    ext i j
    let Pij : SymMat n := ⟨single i j (1 : ℝ) + single j i (1 : ℝ),
      show (single i j (1 : ℝ) + single j i (1 : ℝ)).IsSymm by
        ext a b
        simp only [Matrix.add_apply, transpose_apply, single_apply, and_comm, add_comm]⟩
    have hP0 := hφ_L Pij
    rw [hW_eq, hW_GG] at hP0
    change (G0 * G0ᵀ * fromBlocks (Aᵀ * Pij.val * A - Pij.val) (Aᵀ * Pij.val * B)
      (Bᵀ * Pij.val * A) (Bᵀ * Pij.val * B)).trace = 0 at hP0
    have htr0 : (Pij.val * (X₁ * X₁ᵀ - X₀ * X₀ᵀ)).trace = 0 := by
      rw [trace_kyp_quad_eq]
      exact hP0
    have hsym_diff : (X₁ * X₁ᵀ - X₀ * X₀ᵀ).IsSymm := by
      ext a b; simp [Matrix.mul_apply, transpose_apply, mul_comm]
    have htr_single : ∀ a b : n, ∀ M : Matrix n n ℝ,
        (single a b (1 : ℝ) * M).trace = M b a := fun a b M ↦ by
      simp only [trace, diag_apply, Matrix.mul_apply, single_apply, ite_mul, one_mul, zero_mul,
        ite_and]
      rw [Finset.sum_comm]
      simp
    have htr0' : (X₁ * X₁ᵀ - X₀ * X₀ᵀ) j i + (X₁ * X₁ᵀ - X₀ * X₀ᵀ) i j = 0 := by
      simpa [Pij, Matrix.add_mul, trace_add, htr_single] using htr0
    rw [← hsym_diff.apply j i] at htr0'
    have hsub0 : (X₁ * X₁ᵀ - X₀ * X₀ᵀ) i j = 0 := by linarith
    exact sub_eq_zero.mp hsub0
  obtain ⟨U, hU_unit, hUX⟩ := exists_unitary_mul_eq_of_mul_transpose_eq hXX
  have hU_norm : IsStarNormal U := isStarNormal_of_mem_unitary hU_unit
  obtain ⟨V, hV_unit, d, hVd⟩ := exists_mem_unitaryGroup_star_mul_mul_eq_diagonal U
  have hUV : U * V = V * diagonal d := by
    calc U * V = (V * star V) * (U * V) := by
          rw [mem_unitaryGroup_iff.mp hV_unit, Matrix.one_mul]
      _ = V * (star V * U * V) := by simp [Matrix.mul_assoc]
      _ = V * diagonal d := by rw [hVd]
  have hd_unit : ∀ k : n ⊕ m, star (d k) * d k = 1 := fun k ↦ by
    have hdiag : star (diagonal d) * diagonal d = 1 := by
      rw [← hVd]
      calc star (star V * U * V) * (star V * U * V)
          = star V * (star U * (V * star V) * U) * V := by
            simp only [star_mul, star_star, Matrix.mul_assoc]
        _ = star V * (star U * U) * V := by
            rw [mem_unitaryGroup_iff.mp hV_unit, Matrix.mul_one]
        _ = star V * V := by
            rw [mem_unitaryGroup_iff'.mp hU_unit, Matrix.mul_one]
        _ = 1 := mem_unitaryGroup_iff'.mp hV_unit
    simpa [Matrix.mul_apply, diagonal_apply] using congr_fun (congr_fun hdiag k) k
  let Ac : Matrix n n ℂ := A.map Complex.ofRealHom
  let Bc : Matrix n m ℂ := B.map Complex.ofRealHom
  let Pic : Matrix (n ⊕ m) (n ⊕ m) ℂ := PiMat.map Complex.ofRealHom
  let Gc : Matrix (n ⊕ m) (n ⊕ m) ℂ := G0.map Complex.ofRealHom
  let Xc : Matrix n (n ⊕ m) ℂ := X₀.map Complex.ofRealHom
  let Uc : Matrix m (n ⊕ m) ℂ := U₀.map Complex.ofRealHom
  have hAXBU : Ac * (Xc * V) + Bc * (Uc * V) = (Xc * V) * diagonal d := by
    calc Ac * (Xc * V) + Bc * (Uc * V)
        = (X₁.map Complex.ofRealHom) * V := by
          dsimp only [X₁, Ac, Bc, Xc, Uc]
          rw [Matrix.map_add _ (RingHom.map_add _), Matrix.map_mul, Matrix.map_mul,
            Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = (Xc * U) * V := by rw [hUX]
      _ = (Xc * V) * diagonal d := by rw [Matrix.mul_assoc, hUV, ← Matrix.mul_assoc]
  have htr_re : ((Gc * V)ᴴ * Pic * (Gc * V)).trace.re = (W * PiMat).trace := by
    have hV_star : V * Vᴴ = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hV_unit
    have htr_c : ((Gc * V)ᴴ * Pic * (Gc * V)).trace =
        ((G0 * G0ᵀ * PiMat).map Complex.ofRealHom).trace := by
      calc ((Gc * V)ᴴ * Pic * (Gc * V)).trace
          = (Vᴴ * (Gcᴴ * Pic * Gc) * V).trace := by
            simp [conjTranspose_mul, Matrix.mul_assoc]
        _ = (V * Vᴴ * (Gcᴴ * Pic * Gc)).trace := by rw [trace_mul_cycle]
        _ = (Gcᴴ * Pic * Gc).trace := by rw [hV_star, Matrix.one_mul]
        _ = (Gc * Gcᴴ * Pic).trace := by rw [trace_mul_cycle]
        _ = ((G0 * G0ᵀ * PiMat).map Complex.ofRealHom).trace := by
            congr 1
            ext i j
            simp [Gc, Pic, Matrix.mul_apply, conjTranspose_apply, transpose_apply,
              RCLike.star_def, Complex.conj_ofReal]
    rw [htr_c, ← hW_GG]
    simp [trace, Matrix.mul_apply]
  have hsum_nonneg : 0 ≤ ∑ k : n ⊕ m,
      (((Gc * V)ᴴ * Pic * (Gc * V)) k k).re := by
    have htr_eq_sum : ((Gc * V)ᴴ * Pic * (Gc * V)).trace.re =
        ∑ k : n ⊕ m, (((Gc * V)ᴴ * Pic * (Gc * V)) k k).re := by
      simp [trace]
    rw [← htr_eq_sum, htr_re, ← hW_eq ⟨PiMat, hPi⟩]
    exact hφ_Pi
  have hcol_decomp : ∀ k : n ⊕ m, ∃ (ω : ℝ) (xk : n → ℂ) (uk : m → ℂ),
      (∀ r : n ⊕ m, (Gc * V) r k = Sum.elim xk uk r) ∧
      xk = ((Complex.exp (Complex.I * ω) • (1 : Matrix n n ℂ) - Ac)⁻¹ * Bc) *ᵥ uk ∧
      (((Gc * V)ᴴ * Pic * (Gc * V)) k k) =
        star uk ⬝ᵥ (discreteKYPFreqMat A B PiMat ω *ᵥ uk) := by
    intro k
    have hnorm1 : ‖d k‖ = 1 := by
      have h1c : (Complex.normSq (d k) : ℂ) = 1 := by
        rw [Complex.normSq_eq_conj_mul_self]
        simpa [RCLike.star_def] using hd_unit k
      have h1 : Complex.normSq (d k) = 1 := Complex.ofReal_inj.mp h1c
      rw [Complex.normSq_eq_norm_sq] at h1
      nlinarith [norm_nonneg (d k)]
    obtain ⟨ω, hω⟩ : ∃ ω : ℝ, Complex.exp (Complex.I * ω) = d k := by
      refine ⟨Complex.arg (d k), ?_⟩
      have hne0 : d k ≠ 0 := by intro h0; simp [h0] at hnorm1
      conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (d k)]
      rw [hnorm1, Complex.ofReal_one, one_mul, mul_comm]
    let xk : n → ℂ := fun i ↦ (Xc * V) i k
    let uk : m → ℂ := fun j ↦ (Uc * V) j k
    have hcol_eq : Ac *ᵥ xk + Bc *ᵥ uk = d k • xk := by
      ext i
      have hij := congr_fun (congr_fun hAXBU i) k
      simpa [xk, uk, mulVec, dotProduct, Matrix.mul_apply, diagonal_apply, mul_comm] using hij
    have hdet_k : IsUnit (d k • (1 : Matrix n n ℂ) - Ac).det :=
      (isUnit_iff_ne_zero).mpr (hω ▸ hdet ω)
    have hxk : xk = ((d k • (1 : Matrix n n ℂ) - Ac)⁻¹ * Bc) *ᵥ uk := by
      have h1 : (d k • (1 : Matrix n n ℂ) - Ac) *ᵥ xk = Bc *ᵥ uk := by
        rw [sub_mulVec, smul_mulVec, one_mulVec, ← hcol_eq, add_sub_cancel_left]
      rw [← mulVec_mulVec, ← h1, mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hdet_k, one_mulVec]
    have hcol_G : ∀ r : n ⊕ m, (Gc * V) r k = Sum.elim xk uk r := by
      rintro (i | j)
      · simp [xk, Gc, Xc, Matrix.mul_apply, X₀, of_apply]
      · simp [uk, Gc, Uc, Matrix.mul_apply, U₀, of_apply]
    have hquad_k : (((Gc * V)ᴴ * Pic * (Gc * V)) k k) =
        star uk ⬝ᵥ (discreteKYPFreqMat A B PiMat ω *ᵥ uk) := by
      have hGv : fromRows (((d k • (1 : Matrix n n ℂ) - Ac)⁻¹) * Bc) (1 : Matrix m m ℂ) *ᵥ uk =
          Sum.elim xk uk := by
        ext (i | j)
        · simp [hxk, fromRows_apply_inl, mulVec, dotProduct]
        · simp [fromRows_apply_inr, mulVec, dotProduct, Matrix.one_apply]
      have hlhs : (((Gc * V)ᴴ * Pic * (Gc * V)) k k) =
          star (Sum.elim xk uk) ⬝ᵥ (Pic *ᵥ Sum.elim xk uk) := by
        simp only [Matrix.mul_apply, conjTranspose_apply, dotProduct, mulVec, hcol_G,
          Pi.star_apply, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      rw [discreteKYPFreqMat_def]
      dsimp only
      rw [hω, hlhs, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec (star uk) (fromRows _ 1)ᴴ _, vecMul_conjTranspose, star_star, hGv]
    exact ⟨ω, xk, uk, hcol_G, hω ▸ hxk, hquad_k⟩
  have hterm_le : ∀ k : n ⊕ m, (((Gc * V)ᴴ * Pic * (Gc * V)) k k).re ≤ 0 := by
    intro k
    obtain ⟨ω, _, uk, _, _, hquad_k⟩ := hcol_decomp k
    rw [hquad_k]
    by_cases huk : uk = 0
    · simp [huk]
    · have hpos_k := (posDef_iff_dotProduct_mulVec.mp (hfdi ω)).2 huk
      simp only [neg_mulVec, dotProduct_neg, neg_pos] at hpos_k
      exact (Complex.le_def.mp hpos_k.le).1
  have hall_zero : ∀ k : n ⊕ m, (((Gc * V)ᴴ * Pic * (Gc * V)) k k).re = 0 := fun k ↦
    le_antisymm (hterm_le k) (by
      by_contra hlt0
      push Not at hlt0
      have hsum_lt : ∑ j : n ⊕ m, (((Gc * V)ᴴ * Pic * (Gc * V)) j j).re < 0 :=
        Finset.sum_neg' (fun j _ ↦ hterm_le j) ⟨k, Finset.mem_univ k, hlt0⟩
      linarith)
  have hV_inj : ∀ k : n ⊕ m, (fun r : n ⊕ m ↦ (Gc * V) r k) = 0 := by
    intro k
    obtain ⟨ω, xk, uk, hcol_G, hxk, hquad_k⟩ := hcol_decomp k
    have huk0 : uk = 0 := by
      by_contra huk
      have hpos_k := (posDef_iff_dotProduct_mulVec.mp (hfdi ω)).2 huk
      simp only [neg_mulVec, dotProduct_neg, neg_pos] at hpos_k
      have hlt_re := (Complex.lt_def.mp hpos_k).1
      simp only [Complex.zero_re] at hlt_re
      have hz := hall_zero k
      rw [hquad_k] at hz
      linarith
    have hxk0 : xk = 0 := by simp [hxk, huk0]
    ext (i | j)
    · simp [hcol_G, hxk0]
    · simp [hcol_G, huk0]
  have hGc0 : Gc = 0 := by
    have hGV0 : Gc * V = 0 := by
      ext r k; exact congr_fun (hV_inj k) r
    have hV_star : V * Vᴴ = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hV_unit
    calc Gc = Gc * (V * Vᴴ) := by rw [hV_star, Matrix.mul_one]
      _ = (Gc * V) * Vᴴ := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hGV0, Matrix.zero_mul]
  have hG00 : G0 = 0 := by
    ext i j
    have := congr_fun (congr_fun hGc0 i) j
    simpa [Gc] using this
  apply hW_ne
  rw [hW_GG, hG00, Matrix.zero_mul]

end MainTheorems

section PositiveDefiniteCorollaries

/-- **Strict Positive-Definite KYPC Corollary** (Xiong et al., 2020):
if $A$ is strictly Schur stable and the upper-left $n \times n$ block $\Pi_{11}$ of $\Pi$ is
positive semidefinite, then the strict FDI holds for all $\omega \in \mathbb{R}$ if and only if
there exists a positive definite matrix $P \succ 0$ satisfying the strict LMI. -/
theorem exists_posDef_discreteKYP_iff {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {PiMat : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hPi : PiMat.IsSymm)
    (hA : A.IsSchurStable) (hPi₁₁ : (PiMat.toBlocks₁₁).PosSemidef) :
    (∀ ω : ℝ, (-(discreteKYPFreqMat A B PiMat ω)).PosDef) ↔
      ∃ P : Matrix n n ℝ, P.PosDef ∧ (-(discreteKYPMatrix A B PiMat P)).PosDef := by
  have hdet : ∀ ω : ℝ, (Complex.exp (Complex.I * ω) • (1 : Matrix n n ℂ) -
      A.map Complex.ofRealHom).det ≠ 0 := by
    intro ω h0
    have hmem : Complex.exp (Complex.I * ω) ∈ spectrum ℂ (A.map Complex.ofRealHom) := by
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
        isUnit_iff_ne_zero, not_not]
      exact h0
    have hlt := (isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hA) _ hmem
    have hnorm : ‖Complex.exp (Complex.I * ω)‖ = 1 := by
      simp
    linarith
  rw [exists_isSymm_discreteKYP_iff hPi hdet]
  refine ⟨fun ⟨P, hP, hLMI⟩ ↦ ⟨P, ?_, hLMI⟩,
    fun ⟨P, hP, hLMI⟩ ↦ ⟨P, isHermitian_iff_isSymm.mp hP.1, hLMI⟩⟩
  have hsub : (-(discreteKYPMatrix A B PiMat P)).submatrix Sum.inl Sum.inl |>.PosDef :=
    hLMI.submatrix Sum.inl_injective
  have hQ_pos : (steinLinearMap A P).PosDef := by
    rw [posDef_real_iff] at hsub ⊢
    refine ⟨isSymm_steinLinearMap A hP, fun x hx ↦ ?_⟩
    have h1 := hsub.2 x hx
    have h2 : 0 ≤ x ⬝ᵥ (PiMat.toBlocks₁₁ *ᵥ x) := (posSemidef_real_iff.mp hPi₁₁).2 x
    have hrel : (-(discreteKYPMatrix A B PiMat P)).submatrix Sum.inl Sum.inl =
        steinLinearMap A P - PiMat.toBlocks₁₁ := by
      ext i j
      simp [discreteKYPMatrix_def, steinLinearMap_apply, toBlocks₁₁, sub_eq_add_neg, add_comm]
    rw [hrel, sub_mulVec, dotProduct_sub] at h1
    linarith
  have hP_eq : P = steinSeries A (steinLinearMap A P) :=
    hA.eq_steinSeries_of_steinLinearMap_eq rfl
  rw [hP_eq]
  exact hA.posDef_steinSeries hQ_pos

/-- Perturbing a strict positive-definite discrete KYP LMI solution $P \succ 0$ produces a strict
contraction factor $\rho \in (0, 1)$ satisfying
$\Pi + \begin{bmatrix} A^\top P A - \rho^2 P & A^\top P B \\ B^\top P A & B^\top P B \end{bmatrix}
\prec 0$. -/
theorem exists_rho_lt_one_discreteKYP_of_exists_posDef {n m : Type*} [Fintype n] [Finite m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {PiMat : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hPi : PiMat.IsSymm)
    (h : ∃ P : Matrix n n ℝ, P.PosDef ∧ (-(discreteKYPMatrix A B PiMat P)).PosDef) :
    ∃ P : Matrix n n ℝ, ∃ ρ : ℝ, P.PosDef ∧ 0 < ρ ∧ ρ < 1 ∧
      (-(PiMat + fromBlocks (Aᵀ * P * A - ρ ^ 2 • P)
        (Aᵀ * P * B) (Bᵀ * P * A) (Bᵀ * P * B))).PosDef := by
  classical
  have : Fintype m := Fintype.ofFinite m
  obtain ⟨P, hP, hLMI⟩ := h
  have hP_symm : P.IsSymm := isHermitian_iff_isSymm.mp hP.1
  have hopen : IsOpen {S : SymMat (n ⊕ m) | (-S.val).PosDef} := isOpen_neg_posDef_symMat (n ⊕ m)
  let fam : ℝ → SymMat (n ⊕ m) := fun r ↦
    ⟨PiMat + fromBlocks (Aᵀ * P * A - r ^ 2 • P) (Aᵀ * P * B) (Bᵀ * P * A) (Bᵀ * P * B), by
      refine hPi.add ?_
      rw [IsSymm, fromBlocks_transpose, transpose_sub, transpose_smul, transpose_mul,
        transpose_mul, transpose_transpose, hP_symm.eq, Matrix.mul_assoc]
      congr 1 <;> simp [transpose_mul, hP_symm.eq, Matrix.mul_assoc]⟩
  have hcont : Continuous fam := by
    refine Continuous.subtype_mk (continuous_pi_iff.mpr fun i ↦ continuous_pi_iff.mpr fun j ↦ ?_) _
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [Matrix.add_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] <;> fun_prop
  have h1_mem : fam 1 ∈ {S : SymMat (n ⊕ m) | (-S.val).PosDef} := by
    change (-(fam 1).val).PosDef
    have : (fam 1).val = discreteKYPMatrix A B PiMat P := by
      simp [fam, discreteKYPMatrix_def]
    rwa [this]
  have hnhds : ∀ᶠ r in 𝓝 (1 : ℝ), fam r ∈ {S : SymMat (n ⊕ m) | (-S.val).PosDef} :=
    hcont.continuousAt.preimage_mem_nhds (hopen.mem_nhds h1_mem)
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨ε, hε, hball⟩ := hnhds
  let ρ : ℝ := max (1 / 2) (1 - ε / 2)
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hρ1 : ρ < 1 := max_lt (by norm_num) (by linarith)
  have hdist : dist ρ 1 < ε := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    have : 1 - ε / 2 ≤ ρ := le_max_right _ _
    linarith
  exact ⟨P, ρ, hP, hρ0, hρ1, hball hdist⟩

end PositiveDefiniteCorollaries

section Witnesses

/-- One-dimensional base-case witness: for $A = 0$, $B = 1$, and
$\Pi = \mathrm{diag}(-1, -2)$, the frequency-domain inequality holds with
$G(\omega)^* \Pi G(\omega) = -3 < 0$ and $P = I_1 \succ 0$ solves the strict discrete KYP LMI. -/
theorem discreteKYP_fin1_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let PiMat : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fromBlocks (-1) 0 0 (-2)
    (∀ ω : ℝ, (-(discreteKYPFreqMat A B PiMat ω)).PosDef) ∧
      ∃ P : Matrix (Fin 1) (Fin 1) ℝ, P.PosDef ∧ (-(discreteKYPMatrix A B PiMat P)).PosDef := by
  intro A B PiMat
  have hPi_symm : PiMat.IsSymm := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [PiMat, fromBlocks]
  refine ⟨fun ω ↦ ?_, 1, PosDef.one, ?_⟩
  · rw [posDef_iff_dotProduct_mulVec]
    refine ⟨(isHermitian_discreteKYPFreqMat hPi_symm ω).neg, fun u hu ↦ ?_⟩
    have hu0 : u 0 ≠ 0 := fun h0 ↦ hu (by ext i; fin_cases i; exact h0)
    have hinv : (Complex.exp (Complex.I * ω) • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
        A.map Complex.ofRealHom)⁻¹ =
        Complex.exp (-Complex.I * ω) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      apply Matrix.inv_eq_right_inv
      ext i j; fin_cases i; fin_cases j
      simp [A, ← Complex.exp_add]
    have hfreq00 : discreteKYPFreqMat A B PiMat ω 0 0 = -3 := by
      rw [discreteKYPFreqMat_def]
      dsimp only
      rw [hinv]
      simp only [B, PiMat, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique,
        Fin.default_eq_zero, Fin.isValue, conjTranspose_apply, fromRows_apply_inl,
        fromRows_apply_inr, Matrix.smul_apply, Matrix.one_apply, Matrix.neg_apply,
        Matrix.zero_apply, ↓reduceIte, smul_eq_mul, mul_one,
        Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, map_one, neg_neg, Complex.conj_I,
        Complex.conj_ofReal, map_apply, Complex.ofRealHom_eq_coe, fromBlocks_apply₁₁,
        fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.ofNat_apply,
        Complex.ofReal_neg, Complex.ofReal_one, Nat.cast_ofNat, Complex.ofReal_ofNat,
        Complex.ofReal_zero]
      have hexp : Complex.exp (-Complex.I * ↑ω) * Complex.exp (Complex.I * ↑ω) = 1 := by
        rw [← Complex.exp_add, show -Complex.I * ↑ω + Complex.I * ↑ω = 0 by ring, Complex.exp_zero]
      linear_combination (-1 : ℂ) * hexp
    have hquad : star u ⬝ᵥ ((-(discreteKYPFreqMat A B PiMat ω)) *ᵥ u) =
        3 * Complex.normSq (u 0) := by
      simp only [dotProduct, mulVec, Fintype.sum_unique, Fin.default_eq_zero, Fin.isValue,
        Matrix.neg_apply, hfreq00, neg_neg, Complex.normSq_eq_conj_mul_self, Pi.star_apply,
        Complex.star_def]
      ring
    rw [hquad]
    exact_mod_cast mul_pos (by norm_num) (Complex.normSq_pos.mpr hu0)
  · rw [posDef_real_iff]
    refine ⟨(isSymm_discreteKYPMatrix hPi_symm (isSymm_one (α := ℝ))).neg,
      fun x hx ↦ ?_⟩
    have hx_ne : x (Sum.inl 0) ≠ 0 ∨ x (Sum.inr 0) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hx (by ext i; rcases i with i | i <;> fin_cases i <;> simp [hall])
    have hentry : ∀ i j : Fin 1 ⊕ Fin 1,
        (-(discreteKYPMatrix A B PiMat (1 : Matrix (Fin 1) (Fin 1) ℝ))) i j =
          if i = j then (if i = Sum.inl 0 then 2 else 1) else 0 := by
      intro i j
      rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [discreteKYPMatrix_def, A, B, PiMat, fromBlocks, Matrix.ofNat_apply] <;> norm_num
    have hquad : x ⬝ᵥ ((-(discreteKYPMatrix A B PiMat (1 : Matrix (Fin 1) (Fin 1) ℝ))) *ᵥ x) =
        2 * x (Sum.inl 0) ^ 2 + x (Sum.inr 0) ^ 2 := by
      simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fintype.sum_unique, Fin.default_eq_zero,
        Fin.isValue, hentry, ↓reduceIte, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq]
      ring
    rw [hquad]
    rcases hx_ne with h1 | h2
    · exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (sq_pos_iff.mpr h1))
        (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (sq_nonneg _))
        (sq_pos_iff.mpr h2)

/-- Sharpness witness for `Matrix.exists_posDef_discreteKYP_iff`: when $A = I_1$ (not Schur stable),
$B = 0$, and $\Pi = 0$, no $P \succ 0$ can satisfy $-(discreteKYPMatrix A B Π P) \succ 0$, since the
upper-left block $A^\top P A - P = 0$ vanishes identically. -/
theorem not_exists_posDef_discreteKYP_of_not_isSchurStable :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 0
    let PiMat : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := 0
    ¬ ∃ P : Matrix (Fin 1) (Fin 1) ℝ, P.PosDef ∧ (-(discreteKYPMatrix A B PiMat P)).PosDef := by
  intro A B PiMat ⟨P, _, hLMI⟩
  have h1 := (posDef_real_iff.mp hLMI).2 (Sum.elim 1 0) (fun h0 ↦ by
    have := congr_fun h0 (Sum.inl 0)
    simp at this)
  simp [discreteKYPMatrix_def, A, B, PiMat, dotProduct, mulVec] at h1

end Witnesses

end Matrix
