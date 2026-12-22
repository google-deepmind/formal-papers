module

public import PaperLib.Analysis.Matrix.JointNumericalRange

import PaperLib.Analysis.Matrix.CongruenceDiag

/-!
# Complex Finsler's Lemma and Simultaneous Congruence of Non-Isotropic Hermitian Pairs

Given two Hermitian matrices $A, B \in M_{n \times n}(\mathbb{C})$ whose nonzero isotropic cones
$S_0(A)$ and $S_0(B)$ are disjoint (equivalently, no nonzero vector $x \in \ell^2(n, \mathbb{C})$
satisfies $\langle x, A x \rangle = \langle x, B x \rangle = 0$), Toeplitz–Hausdorff convexity of
$W(A + i B)$ combined with geometric Hahn–Banach separation yields **Complex Finsler's lemma**:
there exist real scalars $\alpha, \beta \in \mathbb{R}$ such that $\alpha A + \beta B$ is positive
definite. Combining Complex Finsler's lemma with simultaneous $*$-congruence diagonalization against
a positive-definite form yields **Thompson's simultaneous $*$-congruence reduction**: up to
reindexing along a bijection $e \colon \mathrm{Fin}\,p \oplus \mathrm{Fin}\,q \oplus \mathrm{Fin}\,r
\simeq n$ and $*$-congruence by an invertible matrix $X$, $A$ reduces to the canonical inertia block
matrix $I_p \oplus (-I_q) \oplus 0_r$ while $B$ simultaneously reduces to a real diagonal matrix.

## Main declarations

- `Matrix.disjoint_isotropicCone_iff`: equivalence between
  `Disjoint A.isotropicCone B.isotropicCone` and absence of common nonzero isotropic vectors.
- `Matrix.exists_posDef_smul_add_smul_of_isHermitian`,
  `Matrix.exists_posDef_smul_add_smul_of_disjoint_isotropicCone`: Complex Finsler's lemma.
- `Matrix.signBlockDiag`, `Matrix.isHermitian_signBlockDiag`: canonical Hermitian sign-block
  diagonal matrix $I_p \oplus (-I_q) \oplus 0_r$.
- `Matrix.exists_simultaneous_real_diagonal_of_isHermitian`: simultaneous $*$-congruence
  diagonalization of a non-isotropic Hermitian pair.
- `Matrix.exists_congruence_signBlockDiag_and_diagonal_of_isHermitian`,
  `Matrix.exists_congruence_signBlockDiag_and_diagonal_of_disjoint_isotropicCone`: Thompson's
  simultaneous $*$-congruence reduction.
- `Matrix.exists_indefinite_noncommuting_isHermitian_fin_two_no_common_isotropic`,
  `Matrix.exists_isHermitian_fin_two_not_posDef_smul_add_smul`: `2 × 2` examples of indefinite
  non-commuting Hermitian pairs without common isotropic vectors and of Pauli matrices sharing an
  isotropic vector.

## References

* Vadym Koval, Patryk Pagacz, *Matrix pencils with the numerical range equal to the whole
  complex plane*, arXiv:2205.05051 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set
open scoped ComplexOrder InnerProductSpace

namespace Matrix

section PrivateHelpers

private lemma inner_toEuclideanLin_eq_dotProduct {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (x y : EuclideanSpace ℂ n) :
    ⟪x, A.toEuclideanLin y⟫_ℂ = star x.ofLp ⬝ᵥ A *ᵥ y.ofLp := by
  simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, ← RCLike.star_def, dotProduct,
    Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma inner_eq_ofReal_re_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (x : EuclideanSpace ℂ n) :
    ⟪x, H.toEuclideanLin x⟫_ℂ = ((⟪x, H.toEuclideanLin x⟫_ℂ).re : ℂ) := by
  have hadj : ⟪x, Hᴴ.toEuclideanLin x⟫_ℂ = star ⟪x, H.toEuclideanLin x⟫_ℂ := by
    rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right, RCLike.star_def,
      inner_conj_symm]
  rw [hH.eq, Complex.star_def] at hadj
  exact Complex.ext rfl (Complex.conj_eq_iff_im.mp hadj.symm)

private lemma norm_inv_smul_eq_one {n : Type*} [Fintype n]
    {x : EuclideanSpace ℂ n} (hx : x ≠ 0) : ‖(‖x‖ : ℂ)⁻¹ • x‖ = 1 := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    inv_mul_cancel₀ hpos.ne']

end PrivateHelpers

section FinslerAndThompson

/-- Two square matrices `A, B` have disjoint nonzero isotropic cones if and only if every nonzero
vector fails to be isotropic for at least one of `A` or `B`. -/
theorem disjoint_isotropicCone_iff {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} :
    Disjoint A.isotropicCone B.isotropicCone ↔
      ∀ x : EuclideanSpace 𝕜 n, x ≠ 0 →
        ⟪x, A.toEuclideanLin x⟫_𝕜 ≠ 0 ∨ ⟪x, B.toEuclideanLin x⟫_𝕜 ≠ 0 := by
  rw [Set.disjoint_iff]
  refine ⟨fun h x hx ↦ ?_, fun h x ⟨hxA, hxB⟩ ↦ ?_⟩
  · by_contra hboth; push Not at hboth
    exact h ⟨mem_isotropicCone_iff.mpr ⟨hx, hboth.1⟩, mem_isotropicCone_iff.mpr ⟨hx, hboth.2⟩⟩
  · rw [mem_isotropicCone_iff] at hxA hxB
    exact (h x hxA.1).elim (fun hA ↦ hA hxA.2) (fun hB ↦ hB hxB.2)

/-- **Complex Finsler's Lemma**: if `A, B : Matrix n n ℂ` are Hermitian and share no common nonzero
isotropic vector, then there exist `α, β : ℝ` such that `α • A + β • B` is positive definite. -/
theorem exists_posDef_smul_add_smul_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hiso : ∀ x : EuclideanSpace ℂ n, x ≠ 0 →
      ⟪x, A.toEuclideanLin x⟫_ℂ ≠ 0 ∨ ⟪x, B.toEuclideanLin x⟫_ℂ ≠ 0) :
    ∃ α β : ℝ, (α • A + β • B).PosDef := by
  let C : Matrix n n ℂ := A + Complex.I • B
  have hC_inner (x : EuclideanSpace ℂ n) :
      ⟪x, C.toEuclideanLin x⟫_ℂ =
        ⟨(⟪x, A.toEuclideanLin x⟫_ℂ).re, (⟪x, B.toEuclideanLin x⟫_ℂ).re⟩ := by
    have hAx := inner_eq_ofReal_re_of_isHermitian hA x
    have hBx := inner_eq_ofReal_re_of_isHermitian hB x
    have hCx : C.toEuclideanLin x = A.toEuclideanLin x + Complex.I • B.toEuclideanLin x := by
      simp [C, toEuclideanLin]
    rw [hCx, inner_add_right, inner_smul_right, hAx, hBx]
    apply Complex.ext <;> simp
  have h0_not_mem : (0 : ℂ) ∉ C.numericalRange := fun hmem ↦ by
    obtain ⟨x, hx, hCx⟩ := mem_numericalRange_iff.mp hmem
    have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
    rw [hC_inner] at hCx
    have hAre : (⟪x, A.toEuclideanLin x⟫_ℂ).re = 0 := congrArg Complex.re hCx
    have hBre : (⟪x, B.toEuclideanLin x⟫_ℂ).re = 0 := congrArg Complex.im hCx
    have hA0 : ⟪x, A.toEuclideanLin x⟫_ℂ = 0 := by
      rw [inner_eq_ofReal_re_of_isHermitian hA x, hAre, Complex.ofReal_zero]
    have hB0 : ⟪x, B.toEuclideanLin x⟫_ℂ = 0 := by
      rw [inner_eq_ofReal_re_of_isHermitian hB x, hBre, Complex.ofReal_zero]
    exact (hiso x hx_ne).elim (fun h ↦ h hA0) (fun h ↦ h hB0)
  obtain ⟨f, u, hfu, hsep⟩ := geometric_hahn_banach_point_closed (convex_numericalRange C)
    C.isCompact_numericalRange.isClosed h0_not_mem
  rw [map_zero] at hfu
  let α : ℝ := f 1
  let β : ℝ := f Complex.I
  have hf_eval (z : ℂ) : f z = α * z.re + β * z.im := by
    conv_lhs => rw [← Complex.re_add_im z]
    have hcast : ((z.re : ℂ) + (z.im : ℂ) * Complex.I) = z.re • (1 : ℂ) + z.im • Complex.I := by
      simp [Complex.real_smul]
    rw [hcast, map_add, map_smul, map_smul]; simp [α, β, mul_comm]
  have hS_herm : (α • A + β • B).IsHermitian := by
    ext i j; simp [hA.apply, hB.apply, Complex.real_smul]
  refine ⟨α, β, posDef_iff_dotProduct_mulVec.mpr ⟨hS_herm, fun v hv ↦ ?_⟩⟩
  let x : EuclideanSpace ℂ n := WithLp.toLp 2 v
  have hx_ne : x ≠ 0 := fun h0 ↦ hv (congrArg WithLp.ofLp h0)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  let y : EuclideanSpace ℂ n := (‖x‖ : ℂ)⁻¹ • x
  have hx_eq : x = (‖x‖ : ℂ) • y :=
    (smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hx_pos.ne') x).symm
  have hpos_y : 0 < α * (⟪y, A.toEuclideanLin y⟫_ℂ).re +
      β * (⟪y, B.toEuclideanLin y⟫_ℂ).re := by
    have hf_pos : 0 < f ⟪y, C.toEuclideanLin y⟫_ℂ :=
      hfu.trans (hsep _ (mem_numericalRange_iff.mpr ⟨y, norm_inv_smul_eq_one hx_ne, rfl⟩))
    rwa [hf_eval, hC_inner] at hf_pos
  let qval : ℝ := ‖x‖ ^ 2 * (α * (⟪y, A.toEuclideanLin y⟫_ℂ).re +
    β * (⟪y, B.toEuclideanLin y⟫_ℂ).re)
  have hquad : star v ⬝ᵥ (α • A + β • B) *ᵥ v = (qval : ℂ) := by
    have hAy := inner_eq_ofReal_re_of_isHermitian hA y
    have hBy := inner_eq_ofReal_re_of_isHermitian hB y
    have hxy (M : Matrix n n ℂ) :
        ⟪x, M.toEuclideanLin x⟫_ℂ = (‖x‖ : ℂ) ^ 2 * ⟪y, M.toEuclideanLin y⟫_ℂ := by
      conv_lhs => rw [hx_eq]
      rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      ring
    change star x.ofLp ⬝ᵥ (α • A + β • B) *ᵥ x.ofLp = (qval : ℂ)
    rw [add_mulVec, dotProduct_add, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul,
      ← inner_toEuclideanLin_eq_dotProduct, ← inner_toEuclideanLin_eq_dotProduct, hxy A, hxy B,
      hAy, hBy, Complex.real_smul, Complex.real_smul]
    dsimp only [qval]; push_cast; ring
  rw [hquad, RCLike.pos_iff]
  exact ⟨by simpa using mul_pos (sq_pos_of_pos hx_pos) hpos_y, by simp⟩

/-- **Complex Finsler's Lemma (isotropic-cone form)**: if Hermitian matrices `A, B` have disjoint
nonzero isotropic cones, some real linear combination `α • A + β • B` is positive definite. -/
theorem exists_posDef_smul_add_smul_of_disjoint_isotropicCone {n : Type*} [Fintype n]
    [DecidableEq n] {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hdisj : Disjoint A.isotropicCone B.isotropicCone) :
    ∃ α β : ℝ, (α • A + β • B).PosDef :=
  exists_posDef_smul_add_smul_of_isHermitian hA hB (disjoint_isotropicCone_iff.mp hdisj)

/-- The canonical Hermitian sign-block diagonal matrix `I_p ⊕ (-I_q) ⊕ 0_r` on
`Fin p ⊕ Fin q ⊕ Fin r`. -/
def signBlockDiag (p q r : ℕ) : Matrix (Fin p ⊕ Fin q ⊕ Fin r) (Fin p ⊕ Fin q ⊕ Fin r) ℂ :=
  diagonal (Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ -1) (fun _ ↦ 0)))

/-- Definitional expansion of `Matrix.signBlockDiag`. -/
theorem signBlockDiag_def (p q r : ℕ) :
    signBlockDiag p q r =
      diagonal (Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ -1) (fun _ ↦ 0))) := by rfl

@[simp, grind =]
theorem signBlockDiag_apply (p q r : ℕ) (i j : Fin p ⊕ Fin q ⊕ Fin r) :
    signBlockDiag p q r i j =
      if i = j then Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ -1) (fun _ ↦ 0)) i else 0 :=
  diagonal_apply _ i j

/-- `signBlockDiag p q r` is Hermitian for all `p, q, r : ℕ`. -/
theorem isHermitian_signBlockDiag (p q r : ℕ) : (signBlockDiag p q r).IsHermitian := by
  rw [IsHermitian]; ext i j
  by_cases hij : i = j
  · subst hij; rcases i with i | i | i <;> simp
  · have hji : j ≠ i := Ne.symm hij
    simp [signBlockDiag_apply, hij, hji]

/-- If `A, B : Matrix ι ι ℂ` are Hermitian and share no common nonzero isotropic vector, then they
are simultaneously $*$-congruent to real diagonal matrices. -/
theorem exists_simultaneous_real_diagonal_of_isHermitian {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hiso : ∀ x : EuclideanSpace ℂ ι, x ≠ 0 →
      ⟪x, A.toEuclideanLin x⟫_ℂ ≠ 0 ∨ ⟪x, B.toEuclideanLin x⟫_ℂ ≠ 0) :
    ∃ (P : Matrix ι ι ℂ) (a b : ι → ℝ),
      IsUnit P ∧ Pᴴ * A * P = diagonal (Complex.ofReal ∘ a) ∧
        Pᴴ * B * P = diagonal (Complex.ofReal ∘ b) := by
  obtain ⟨α, β, hS⟩ := exists_posDef_smul_add_smul_of_isHermitian hA hB hiso
  let S : Matrix ι ι ℂ := α • A + β • B
  by_cases hι : IsEmpty ι
  · refine ⟨1, 0, 0, isUnit_one, ?_, ?_⟩ <;> (ext i; exact hι.elim i)
  · have : Nonempty ι := not_isEmpty_iff.mp hι
    by_cases hβ : β ≠ 0
    · obtain ⟨P, a, hP, hPSP, hPAP⟩ :=
        PosDef.exists_simultaneous_conjTranspose_congruence_diag hS hA
      rw [RCLike.ofReal_eq_complex_ofReal] at hPAP
      refine ⟨P, a, fun i ↦ β⁻¹ * (1 - α * a i), hP, hPAP, ?_⟩
      have hB_eq : B = β⁻¹ • (S - α • A) := by
        dsimp only [S]; rw [add_sub_cancel_left, inv_smul_smul₀ hβ]
      have hPBP : Pᴴ * B * P = β⁻¹ • (Pᴴ * S * P - α • (Pᴴ * A * P)) := by
        rw [hB_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_smul, Matrix.smul_mul]
      rw [hPBP, hPSP, hPAP]
      ext i j; by_cases hij : i = j <;> simp [hij, Complex.real_smul]
    · push Not at hβ
      have hS_eq : S = α • A := by simp [S, hβ]
      have hα : α ≠ 0 := by
        rintro rfl; simp only [zero_smul] at hS_eq
        have h0_pd : (0 : Matrix ι ι ℂ).PosDef := hS_eq ▸ hS
        obtain ⟨i₀⟩ := ‹Nonempty ι›
        have hv₀ : (fun _ : ι ↦ (1 : ℂ)) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 i₀)
        have hpos := h0_pd.dotProduct_mulVec_pos hv₀
        rw [zero_mulVec, dotProduct_zero] at hpos
        exact lt_irrefl 0 hpos
      obtain ⟨P, b, hP, hPSP, hPBP⟩ :=
        PosDef.exists_simultaneous_conjTranspose_congruence_diag hS hB
      rw [RCLike.ofReal_eq_complex_ofReal] at hPBP
      refine ⟨P, fun _ ↦ α⁻¹, b, hP, ?_, hPBP⟩
      have hPAP : Pᴴ * A * P = α⁻¹ • (Pᴴ * S * P) := by
        rw [show A = α⁻¹ • S by rw [hS_eq, inv_smul_smul₀ hα], Matrix.mul_smul, Matrix.smul_mul]
      rw [hPAP, hPSP]
      ext i j; by_cases hij : i = j <;> simp [hij, Complex.real_smul]

/-- **Thompson's simultaneous $*$-congruence reduction**: if `A, B : Matrix ι ι ℂ` are Hermitian
and share no common nonzero isotropic vector, then there exist `p, q, r : ℕ`, `e : Fin p ⊕ Fin q ⊕
Fin r ≃ ι`, an invertible `X : Matrix ι ι ℂ`, and `d : Fin p ⊕ Fin q ⊕ Fin r → ℝ` such that
`(Xᴴ * A * X).submatrix e e = signBlockDiag p q r` and
`(Xᴴ * B * X).submatrix e e = diagonal (Complex.ofReal ∘ d)`. -/
theorem exists_congruence_signBlockDiag_and_diagonal_of_isHermitian
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hiso : ∀ x : EuclideanSpace ℂ ι, x ≠ 0 →
      ⟪x, A.toEuclideanLin x⟫_ℂ ≠ 0 ∨ ⟪x, B.toEuclideanLin x⟫_ℂ ≠ 0) :
    ∃ (p q r : ℕ) (e : Fin p ⊕ Fin q ⊕ Fin r ≃ ι) (X : Matrix ι ι ℂ)
      (d : Fin p ⊕ Fin q ⊕ Fin r → ℝ),
      IsUnit X ∧ (Xᴴ * A * X).submatrix e e = signBlockDiag p q r ∧
        (Xᴴ * B * X).submatrix e e = diagonal (Complex.ofReal ∘ d) := by
  obtain ⟨P, a, b, hP, hPAP, hPBP⟩ :=
    exists_simultaneous_real_diagonal_of_isHermitian hA hB hiso
  let s : ι → ℝ := fun i ↦ if a i = 0 then 1 else (Real.sqrt |a i|)⁻¹
  have hs_pos (i : ι) : 0 < s i := by
    dsimp only [s]; split_ifs with ha
    · exact zero_lt_one
    · exact inv_pos.mpr (Real.sqrt_pos.mpr (abs_pos.mpr ha))
  let D : Matrix ι ι ℂ := diagonal fun i ↦ (s i : ℂ)
  have hD_herm : Dᴴ = D := by ext i j; by_cases hij : i = j <;> simp [D, hij, eq_comm]
  have hD_prod : D * diagonal (fun i ↦ ((s i)⁻¹ : ℂ)) = 1 ∧
      diagonal (fun i ↦ ((s i)⁻¹ : ℂ)) * D = 1 := by
    constructor <;>
      · dsimp only [D]; rw [diagonal_mul_diagonal]
        ext i j
        have hsi : (s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs_pos i).ne'
        by_cases hij : i = j
        · subst hij; simp [mul_inv_cancel₀ hsi, inv_mul_cancel₀ hsi]
        · simp [hij]
  have hD_unit : IsUnit D := ⟨⟨D, diagonal fun i ↦ ((s i)⁻¹ : ℂ), hD_prod.1, hD_prod.2⟩, rfl⟩
  let X : Matrix ι ι ℂ := P * D
  have hXAX : Xᴴ * A * X = diagonal fun i ↦ ((s i ^ 2 * a i : ℝ) : ℂ) := by
    calc Xᴴ * A * X = D * (Pᴴ * A * P) * D := by
          simp only [X, conjTranspose_mul, hD_herm, Matrix.mul_assoc]
      _ = diagonal fun i ↦ ((s i ^ 2 * a i : ℝ) : ℂ) := by
          dsimp only [D]; rw [hPAP, diagonal_mul_diagonal, diagonal_mul_diagonal]
          congr 1; ext i; simp only [Function.comp_apply]; push_cast; ring
  have hXBX : Xᴴ * B * X = diagonal fun i ↦ ((s i ^ 2 * b i : ℝ) : ℂ) := by
    calc Xᴴ * B * X = D * (Pᴴ * B * P) * D := by
          simp only [X, conjTranspose_mul, hD_herm, Matrix.mul_assoc]
      _ = diagonal fun i ↦ ((s i ^ 2 * b i : ℝ) : ℂ) := by
          dsimp only [D]; rw [hPBP, diagonal_mul_diagonal, diagonal_mul_diagonal]
          congr 1; ext i; simp only [Function.comp_apply]; push_cast; ring
  have hsa (i : ι) : ((s i ^ 2 * a i : ℝ) : ℂ) =
      if 0 < a i then 1 else if a i < 0 then -1 else 0 := by
    rcases lt_trichotomy 0 (a i) with hpos | hzero | hneg
    · have hne : a i ≠ 0 := hpos.ne'
      simp only [s, hne, ↓reduceIte, hpos, abs_of_pos hpos, inv_pow, Real.sq_sqrt hpos.le,
        inv_mul_cancel₀ hne, Complex.ofReal_one]
    · rw [← hzero]; simp [s]
    · have hne : a i ≠ 0 := hneg.ne
      have hnot_pos : ¬ 0 < a i := not_lt.mpr hneg.le
      simp only [s, hne, ↓reduceIte, hnot_pos, hneg, abs_of_neg hneg, inv_pow,
        Real.sq_sqrt (neg_pos.mpr hneg).le]
      rw [show (-a i)⁻¹ * a i = -1 by field_simp [hne], Complex.ofReal_neg, Complex.ofReal_one]
  let Spos := {i : ι // 0 < a i}
  let Sneg := {i : ι // a i < 0}
  let Szero := {i : ι // a i = 0}
  let eSum : Spos ⊕ Sneg ⊕ Szero ≃ ι :=
    { toFun := Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
      invFun := fun i ↦ if hp : 0 < a i then Sum.inl ⟨i, hp⟩
        else if hn : a i < 0 then Sum.inr (Sum.inl ⟨i, hn⟩)
        else Sum.inr (Sum.inr ⟨i, le_antisymm (le_of_not_gt hp) (not_lt.mp hn)⟩)
      left_inv := by
        rintro (⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩)
        · simp [h]
        · simp [not_lt.mpr h.le, h]
        · simp [h]
      right_inv := fun i ↦ by dsimp only; split_ifs <;> rfl }
  let e : Fin (Fintype.card Spos) ⊕ Fin (Fintype.card Sneg) ⊕ Fin (Fintype.card Szero) ≃ ι :=
    ((Fintype.equivFin Spos).symm.sumCongr
      ((Fintype.equivFin Sneg).symm.sumCongr (Fintype.equivFin Szero).symm)).trans eSum
  refine ⟨_, _, _, e, X, fun k ↦ s (e k) ^ 2 * b (e k), hP.mul hD_unit, ?_, ?_⟩
  · rw [hXAX, signBlockDiag_def]; ext u v
    by_cases huv : u = v
    · subst huv; simp only [submatrix_apply, diagonal_apply_eq, hsa]
      rcases u with u | u | u
      · simp [e, eSum, ((Fintype.equivFin Spos).symm u).property]
      · have hu := ((Fintype.equivFin Sneg).symm u).property
        simp [e, eSum, not_lt.mpr hu.le, hu]
      · simp [e, eSum, ((Fintype.equivFin Szero).symm u).property]
    · simp [submatrix_apply, huv, e.injective.ne huv]
  · rw [hXBX]; ext u v
    by_cases huv : u = v
    · subst huv; simp [submatrix_apply]
    · simp [submatrix_apply, huv, e.injective.ne huv]

/-- **Thompson's simultaneous $*$-congruence reduction (isotropic-cone form)**: simultaneous
$*$-congruence reduction to `signBlockDiag p q r` and a real diagonal matrix when `A.isotropicCone`
and `B.isotropicCone` are disjoint. -/
theorem exists_congruence_signBlockDiag_and_diagonal_of_disjoint_isotropicCone
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hdisj : Disjoint A.isotropicCone B.isotropicCone) :
    ∃ (p q r : ℕ) (e : Fin p ⊕ Fin q ⊕ Fin r ≃ ι) (X : Matrix ι ι ℂ)
      (d : Fin p ⊕ Fin q ⊕ Fin r → ℝ),
      IsUnit X ∧ (Xᴴ * A * X).submatrix e e = signBlockDiag p q r ∧
        (Xᴴ * B * X).submatrix e e = diagonal (Complex.ofReal ∘ d) :=
  exists_congruence_signBlockDiag_and_diagonal_of_isHermitian hA hB
    (disjoint_isotropicCone_iff.mp hdisj)

/-- There exist non-commuting indefinite `2 × 2` Hermitian complex matrices `A, B` (neither `±A`
nor `±B` is positive semidefinite) that share no common nonzero isotropic vector and satisfy
`(A + B).PosDef`. -/
theorem exists_indefinite_noncommuting_isHermitian_fin_two_no_common_isotropic :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ,
      A.IsHermitian ∧ B.IsHermitian ∧ A * B ≠ B * A ∧
      ¬ A.PosSemidef ∧ ¬ (-A).PosSemidef ∧ ¬ B.PosSemidef ∧ ¬ (-B).PosSemidef ∧
      (A + B).PosDef ∧
      ∀ x : EuclideanSpace ℂ (Fin 2), x ≠ 0 →
        ⟪x, A.toEuclideanLin x⟫_ℂ ≠ 0 ∨ ⟪x, B.toEuclideanLin x⟫_ℂ ≠ 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![4, 1], ![1, -1]]
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![-1, Complex.I], ![-Complex.I, 4]]
  have hA : A.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hB : B.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hnc : A * B ≠ B * A := fun h ↦ by
    have h00 := congrArg Complex.im (congrFun (congrFun h 0) 0)
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h00; norm_num at h00
  have hnot_psd {M : Matrix (Fin 2) (Fin 2) ℂ} (i : Fin 2) (hi : (M i i).re < 0) :
      ¬ M.PosSemidef := fun hM ↦ by
    have hnn := (RCLike.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg (Pi.single i 1))).1
    fin_cases i
    · simp only [Fin.zero_eta] at hi
      simp [Pi.single, dotProduct, mulVec, Fin.sum_univ_two] at hnn; linarith
    · simp only [Fin.mk_one] at hi
      simp [Pi.single, dotProduct, mulVec, Fin.sum_univ_two] at hnn; linarith
  have hAB_pos : (A + B).PosDef := by
    refine posDef_iff_dotProduct_mulVec.mpr ⟨hA.add hB, fun v hv ↦ ?_⟩
    have hv_ne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h; push Not at h; exact hv (by ext i; fin_cases i <;> [exact h.1; exact h.2])
    have hsum_pos : 0 < (v 0).re ^ 2 + (v 0).im ^ 2 + (v 1).re ^ 2 + (v 1).im ^ 2 := by
      rcases hv_ne with h0 | h1
      · have h0p : 0 < ‖v 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h0)
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h0p
        nlinarith [sq_nonneg (v 1).re, sq_nonneg (v 1).im]
      · have h1p : 0 < ‖v 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1)
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1p
        nlinarith [sq_nonneg (v 0).re, sq_nonneg (v 0).im]
    have hAB_eq : A + B = Matrix.of ![![3, 1 + Complex.I], ![1 - Complex.I, 3]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [A, B, Matrix.add_apply, of_apply, Fin.zero_eta, Fin.mk_one, cons_val_zero,
          cons_val_one, sub_eq_add_neg] <;> norm_num
    have him : (star v ⬝ᵥ (A + B) *ᵥ v).im = 0 := by
      have h := congrArg Complex.im
        (inner_eq_ofReal_re_of_isHermitian (hA.add hB) (WithLp.toLp 2 v))
      rwa [inner_toEuclideanLin_eq_dotProduct, Complex.ofReal_im] at h
    have hre : (star v ⬝ᵥ (A + B) *ᵥ v).re =
        2 * ((v 0).re ^ 2 + (v 0).im ^ 2 + (v 1).re ^ 2 + (v 1).im ^ 2) +
          ((v 0).re + (v 1).re - (v 1).im) ^ 2 + ((v 0).im + (v 1).re + (v 1).im) ^ 2 -
          ((v 1).re ^ 2 + (v 1).im ^ 2) := by
      rw [hAB_eq]
      simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, of_apply, cons_val_zero,
        cons_val_one, Complex.star_def, Complex.add_re, Complex.mul_re, Complex.mul_im,
        Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im,
        Complex.conj_re, Complex.conj_im]
      ring
    rw [RCLike.pos_iff, RCLike.re_to_complex, RCLike.im_to_complex, hre, him]
    refine ⟨?_, rfl⟩
    have hsum2 : (v 1).re ^ 2 + (v 1).im ^ 2 ≤
        (v 0).re ^ 2 + (v 0).im ^ 2 + (v 1).re ^ 2 + (v 1).im ^ 2 := by
      nlinarith [sq_nonneg (v 0).re, sq_nonneg (v 0).im]
    nlinarith [sq_nonneg ((v 0).re + (v 1).re - (v 1).im),
      sq_nonneg ((v 0).im + (v 1).re + (v 1).im), hsum_pos, hsum2]
  refine ⟨A, B, hA, hB, hnc,
    hnot_psd 1 (by dsimp [A]; norm_num), hnot_psd 0 (by simp [A]),
    hnot_psd 0 (by dsimp [B]; norm_num), hnot_psd 1 (by simp [B]), hAB_pos, fun x hx ↦ ?_⟩
  by_contra hboth; push Not at hboth
  have hsum0 : star x.ofLp ⬝ᵥ (A + B) *ᵥ x.ofLp = 0 := by
    rw [← inner_toEuclideanLin_eq_dotProduct, map_add, LinearMap.add_apply, inner_add_right,
      hboth.1, hboth.2, add_zero]
  have hpos := hAB_pos.dotProduct_mulVec_pos (fun h0 ↦ hx (WithLp.ofLp_injective 2 h0))
  rw [hsum0] at hpos; exact lt_irrefl 0 hpos

/-- **Sharpness of the no-common-isotropic hypothesis in Complex Finsler's Lemma**: the `2 × 2`
Hermitian Pauli matrices `σ_z` and `σ_x` share the nonzero isotropic vector `!₂[1, Complex.I]` and
satisfy `¬ (α • σ_z + β • σ_x).PosDef` for all `α, β : ℝ`. -/
theorem exists_isHermitian_fin_two_not_posDef_smul_add_smul :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ,
      A.IsHermitian ∧ B.IsHermitian ∧
      (∃ x : EuclideanSpace ℂ (Fin 2), x ≠ 0 ∧
        ⟪x, A.toEuclideanLin x⟫_ℂ = 0 ∧ ⟪x, B.toEuclideanLin x⟫_ℂ = 0) ∧
      ∀ α β : ℝ, ¬ (α • A + β • B).PosDef := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, -1]]
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
  let u : EuclideanSpace ℂ (Fin 2) := !₂[1, Complex.I]
  have hu_ne : u ≠ 0 := fun h0 ↦ one_ne_zero (congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h0)
  have huA : ⟪u, A.toEuclideanLin u⟫_ℂ = 0 := by
    rw [inner_toEuclideanLin_eq_dotProduct]; simp [A, u, dotProduct, mulVec, Fin.sum_univ_two]
  have huB : ⟪u, B.toEuclideanLin u⟫_ℂ = 0 := by
    rw [inner_toEuclideanLin_eq_dotProduct]
    apply Complex.ext <;> simp [B, u, dotProduct, mulVec, Fin.sum_univ_two]
  refine ⟨A, B, by ext i j; fin_cases i <;> fin_cases j <;> simp [A],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [B],
    ⟨u, hu_ne, huA, huB⟩, fun α β hpd ↦ ?_⟩
  have hpos := hpd.dotProduct_mulVec_pos (x := u.ofLp) (fun h0 ↦ hu_ne (WithLp.ofLp_injective 2 h0))
  have h0 : star u.ofLp ⬝ᵥ (α • A + β • B) *ᵥ u.ofLp = 0 := by
    rw [add_mulVec, dotProduct_add, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul,
      ← inner_toEuclideanLin_eq_dotProduct, ← inner_toEuclideanLin_eq_dotProduct, huA, huB,
      smul_zero, smul_zero, add_zero]
  rw [h0] at hpos; exact lt_irrefl 0 hpos

end FinslerAndThompson

end Matrix
