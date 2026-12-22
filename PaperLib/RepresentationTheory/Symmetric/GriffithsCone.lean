module

public import PaperLib.RepresentationTheory.SymmetricGroup.Immanant
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.DualJacobiTrudi

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# $\mathrm{GL}_r(\mathbb{C})$-Invariant Matrix Polynomials and the Griffiths Positive Cone

This module develops the space $I_i$ of $\mathrm{GL}_r(\mathbb{C})$-invariant homogeneous
polynomials of degree $i$ on $r \times r$ complex matrices, the matrix Chern coefficients
$c_k(A)$, the Griffiths positive cone $\Pi_i \subseteq I_i$, and the pure-proof in Lean with
standard axioms of the
Fulton--Lazarsfeld theorem that every Schur polynomial $S_\mu(c_1(A), \dots, c_r(A))$ lies in
$\Pi_i$ as an exact polynomial identity in `MvPolynomial (Fin r × Fin r) ℂ`.

## Main declarations

* `TauCeti.sum_spechtChar_mul_spechtChar_right`: Specht character convolution identity
  $\sum_{\tau \in \mathfrak{S}_i} \chi^\mu(\sigma \tau) \chi^\mu(\tau) =
  (i! / f^\mu) \chi^\mu(\sigma)$.
* `TauCeti.IsHomogeneousMatrixPoly`, `TauCeti.IsGLConjInvariant`,
  `TauCeti.IsGLInvariantHomogeneousPoly`, `TauCeti.glInvariantHomogeneousSubmodule`:
  homogeneous $\mathrm{GL}_r(\mathbb{C})$-conjugation-invariant matrix polynomials $I_i$.
* `TauCeti.eq_of_isGLConjInvariant_of_eq_diagonal`: diagonal uniqueness for
  $\mathrm{GL}_r(\mathbb{C})$-invariant matrix polynomials via Hermitian diagonalization and
  holomorphic continuation.
* `TauCeti.matrixChernPoly`, `TauCeti.matrixChernCoeff`, `TauCeti.matrixChernCoeffInt`,
  `TauCeti.univMatrixChernCoeff`, `TauCeti.univMatrixChernCoeffInt`: matrix Chern polynomial
  $\det(t I_r + A) = \sum_{k=0}^r c_k(A) t^{r-k}$ and its universal multivariate polynomials.
* `TauCeti.griffithsTensorPoly`, `TauCeti.IsGriffithsPositive`: Griffiths tensor contraction
  and the Griffiths positive cone $\Pi_i \subseteq I_i$, with convex-cone and graded-product
  closure, outer-product decomposition, and positivity on $A A^{\mathsf{H}}$.
* `TauCeti.cycleTracePoly`, `TauCeti.schurGriffithsTensor`,
  `TauCeti.univDualJacobiTrudiSchur`: cycle-trace polynomials, Specht-character Griffiths
  tensors, and universal dual Jacobi--Trudi Schur matrix polynomials.
* `TauCeti.univDualJacobiTrudiSchur_eq_griffithsTensorPoly`,
  `TauCeti.isGriffithsPositive_univDualJacobiTrudiSchur`,
  `TauCeti.isGriffithsPositive_sum_univDualJacobiTrudiSchur`: exact Griffiths representation
  and Griffiths positivity of all Schur polynomials and their nonnegative real combinations.
* `TauCeti.isGriffithsPositive_univMatrixChernCoeff_one`,
  `TauCeti.not_isGriffithsPositive_neg_univMatrixChernCoeff_one`: non-vacuity and sharpness
  witnesses separating $\Pi_1 \subsetneq I_1$ for $r \ge 1$.
-/

@[expose] public section

open scoped ComplexOrder Matrix

namespace TauCeti

/-! ### 1. Specht Character Convolution -/

section SpechtConvolution

/-- Convolution identity for complexified integer Specht characters:
$\sum_{\tau \in \mathfrak{S}_i} \chi^\mu(\sigma \tau) \chi^\mu(\tau) =
\frac{i!}{f^\mu} \chi^\mu(\sigma)$. -/
theorem sum_spechtChar_mul_spechtChar_right {i : ℕ} (μ : i.Partition)
    (σ : Equiv.Perm (Fin i)) :
    ∑ τ : Equiv.Perm (Fin i), (spechtChar μ (σ * τ) : ℂ) * (spechtChar μ τ : ℂ) =
      ((i.factorial : ℂ) / (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ)) *
        (spechtChar μ σ : ℂ) := by
  classical
  set z := spechtCentralIdempotent ℂ μ
  set c : ℂ := algebraMap ℚ ℂ
    ((Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℚ) / (i.factorial : ℚ))
  have hz_coeff : ∀ g : Equiv.Perm (Fin i), z.coeff g = c * (spechtChar μ g : ℂ) :=
    fun g ↦ spechtCentralIdempotent_coeff ℂ μ g
  have hmul_coeff : (z * z).coeff σ =
      ∑ τ : Equiv.Perm (Fin i), z.coeff (σ * τ) * z.coeff τ⁻¹ := by
    have hz_sum : z = ∑ g : Equiv.Perm (Fin i), z.coeff g • MonoidAlgebra.single g (1 : ℂ) := by
      ext g
      rw [MonoidAlgebra.coeff_sum, sum_apply, Finset.sum_eq_single g]
      · simp
      · exact fun h _ hne ↦ by simp [hne]
      · exact fun hg ↦ False.elim (hg (Finset.mem_univ g))
    calc (z * z).coeff σ
        = ((∑ g : Equiv.Perm (Fin i), z.coeff g • MonoidAlgebra.single g (1 : ℂ)) *
            (∑ h : Equiv.Perm (Fin i), z.coeff h • MonoidAlgebra.single h (1 : ℂ))).coeff σ := by
          conv_lhs => rw [hz_sum]
      _ = ∑ h : Equiv.Perm (Fin i), z.coeff (σ * h⁻¹) * z.coeff h := by
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, MonoidAlgebra.single_mul_single,
            one_mul, smul_smul, MonoidAlgebra.coeff_sum, sum_apply,
            MonoidAlgebra.coeff_smul_apply, smul_eq_mul, MonoidAlgebra.coeff_single,
            Finsupp.single_apply, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          rw [Finset.sum_eq_single (σ * h⁻¹)]
          · simp
          · exact fun g _ hne ↦
              ite_eq_right fun heq ↦ hne (by rw [heq, mul_inv_cancel_right])
          · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
      _ = ∑ τ : Equiv.Perm (Fin i), z.coeff (σ * τ) * z.coeff τ⁻¹ :=
          (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin i)))
            (fun h ↦ z.coeff (σ * h⁻¹) * z.coeff h)).symm.trans
            (Finset.sum_congr rfl fun τ _ ↦ by simp)
  have hEq : (z * z).coeff σ = z.coeff σ :=
    congrArg (fun x ↦ x.coeff σ) (isIdempotentElem_spechtCentralIdempotent ℂ μ)
  rw [hmul_coeff] at hEq
  simp_rw [hz_coeff, spechtChar_inv] at hEq
  have hfactor : ∑ τ : Equiv.Perm (Fin i),
      (c * (spechtChar μ (σ * τ) : ℂ)) * (c * (spechtChar μ τ : ℂ)) =
      c * c * ∑ τ : Equiv.Perm (Fin i), (spechtChar μ (σ * τ) : ℂ) * (spechtChar μ τ : ℂ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfactor] at hEq
  have hf_ne : (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (finrank_spechtModule_pos μ).ne'
  have hi_ne : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos i).ne'
  have hc_eq : c = (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ) / (i.factorial : ℂ) := by
    simp [c]
  have hcancel : c * ∑ τ : Equiv.Perm (Fin i),
      (spechtChar μ (σ * τ) : ℂ) * (spechtChar μ τ : ℂ) = (spechtChar μ σ : ℂ) :=
    mul_left_cancel₀ (hc_eq ▸ div_ne_zero hf_ne hi_ne) (by rw [← mul_assoc]; exact hEq)
  rw [hc_eq] at hcancel
  have hmul := congrArg (((i.factorial : ℂ) /
    (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ)) * ·) hcancel
  rw [← mul_assoc, div_mul_div_cancel₀' hi_ne, div_self hf_ne, one_mul] at hmul
  exact hmul

end SpechtConvolution

/-! ### 2. $\mathrm{GL}_r(\mathbb{C})$-Invariant Matrix Polynomials & Diagonal Uniqueness -/

section GLInvariantMatrixPoly

/-- A multivariate polynomial in the $r \times r$ complex matrix entries is homogeneous of
degree $i$. -/
def IsHomogeneousMatrixPoly (r i : ℕ) (P : MvPolynomial (Fin r × Fin r) ℂ) : Prop :=
  P.IsHomogeneous i

@[simp, grind =]
theorem isHomogeneousMatrixPoly_iff {r i : ℕ} {P : MvPolynomial (Fin r × Fin r) ℂ} :
    IsHomogeneousMatrixPoly r i P ↔ P.IsHomogeneous i :=
  Iff.rfl

/-- A multivariate polynomial $P \in \mathbb{C}[X_{ab}]_{a,b \in \mathrm{Fin}\,r}$ is
$\mathrm{GL}_r(\mathbb{C})$-conjugation invariant if $P(g A g^{-1}) = P(A)$ for all
$g \in \mathrm{GL}_r(\mathbb{C})$ and $A \in M_r(\mathbb{C})$. -/
def IsGLConjInvariant (r : ℕ) (P : MvPolynomial (Fin r × Fin r) ℂ) : Prop :=
  ∀ (g : Matrix.GeneralLinearGroup (Fin r) ℂ) (A : Matrix (Fin r) (Fin r) ℂ),
    MvPolynomial.aeval
      (Function.uncurry
        ((g : Matrix (Fin r) (Fin r) ℂ) * A *
          ((g⁻¹ : Matrix.GeneralLinearGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)))
      P =
      MvPolynomial.aeval (Function.uncurry A) P

@[simp, grind =]
theorem isGLConjInvariant_iff {r : ℕ} {P : MvPolynomial (Fin r × Fin r) ℂ} :
    IsGLConjInvariant r P ↔
      ∀ (g : Matrix.GeneralLinearGroup (Fin r) ℂ) (A : Matrix (Fin r) (Fin r) ℂ),
        MvPolynomial.aeval
          (Function.uncurry
            ((g : Matrix (Fin r) (Fin r) ℂ) * A *
              ((g⁻¹ : Matrix.GeneralLinearGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ))) P =
          MvPolynomial.aeval (Function.uncurry A) P :=
  Iff.rfl

/-- The zero matrix polynomial is $\mathrm{GL}_r(\mathbb{C})$-conjugation invariant. -/
theorem isGLConjInvariant_zero (r : ℕ) :
    IsGLConjInvariant r (0 : MvPolynomial (Fin r × Fin r) ℂ) := fun _ _ ↦ by simp

/-- The constant polynomial $1$ is $\mathrm{GL}_r(\mathbb{C})$-conjugation invariant. -/
theorem isGLConjInvariant_one (r : ℕ) :
    IsGLConjInvariant r (1 : MvPolynomial (Fin r × Fin r) ℂ) := fun _ _ ↦ by simp

/-- Every constant scalar polynomial is $\mathrm{GL}_r(\mathbb{C})$-conjugation invariant. -/
theorem isGLConjInvariant_C (r : ℕ) (c : ℂ) :
    IsGLConjInvariant r (MvPolynomial.C c) := fun _ _ ↦ by simp

/-- $\mathrm{GL}_r(\mathbb{C})$-conjugation invariance is closed under addition. -/
theorem IsGLConjInvariant.add {r : ℕ} {P Q : MvPolynomial (Fin r × Fin r) ℂ}
    (hP : IsGLConjInvariant r P) (hQ : IsGLConjInvariant r Q) :
    IsGLConjInvariant r (P + Q) := fun g A ↦ by rw [map_add, map_add, hP g A, hQ g A]

/-- $\mathrm{GL}_r(\mathbb{C})$-conjugation invariance is closed under negation. -/
theorem IsGLConjInvariant.neg {r : ℕ} {P : MvPolynomial (Fin r × Fin r) ℂ}
    (hP : IsGLConjInvariant r P) :
    IsGLConjInvariant r (-P) := fun g A ↦ by rw [map_neg, map_neg, hP g A]

/-- $\mathrm{GL}_r(\mathbb{C})$-conjugation invariance is closed under subtraction. -/
theorem IsGLConjInvariant.sub {r : ℕ} {P Q : MvPolynomial (Fin r × Fin r) ℂ}
    (hP : IsGLConjInvariant r P) (hQ : IsGLConjInvariant r Q) :
    IsGLConjInvariant r (P - Q) := fun g A ↦ by rw [map_sub, map_sub, hP g A, hQ g A]

/-- $\mathrm{GL}_r(\mathbb{C})$-conjugation invariance is closed under scalar multiplication. -/
theorem IsGLConjInvariant.smul {r : ℕ} {P : MvPolynomial (Fin r × Fin r) ℂ}
    (c : ℂ) (hP : IsGLConjInvariant r P) :
    IsGLConjInvariant r (c • P) := fun g A ↦ by rw [map_smul, map_smul, hP g A]

/-- $\mathrm{GL}_r(\mathbb{C})$-conjugation invariance is closed under multiplication. -/
theorem IsGLConjInvariant.mul {r : ℕ} {P Q : MvPolynomial (Fin r × Fin r) ℂ}
    (hP : IsGLConjInvariant r P) (hQ : IsGLConjInvariant r Q) :
    IsGLConjInvariant r (P * Q) := fun g A ↦ by rw [map_mul, map_mul, hP g A, hQ g A]

/-- $\mathrm{GL}_r(\mathbb{C})$-conjugation invariance is closed under finite sums. -/
theorem isGLConjInvariant_sum {r : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin r × Fin r) ℂ) (hf : ∀ a ∈ s, IsGLConjInvariant r (f a)) :
    IsGLConjInvariant r (∑ a ∈ s, f a) := fun g A ↦ by
  rw [map_sum, map_sum]; exact Finset.sum_congr rfl fun a ha ↦ hf a ha g A

/-- $\mathrm{GL}_r(\mathbb{C})$-conjugation invariance is closed under finite products. -/
theorem isGLConjInvariant_prod {r : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin r × Fin r) ℂ) (hf : ∀ a ∈ s, IsGLConjInvariant r (f a)) :
    IsGLConjInvariant r (∏ a ∈ s, f a) := fun g A ↦ by
  rw [map_prod, map_prod]; exact Finset.prod_congr rfl fun a ha ↦ hf a ha g A

/-- The space $I_i$ predicate: $P$ is a homogeneous matrix polynomial of degree $i$ that is
invariant under $\mathrm{GL}_r(\mathbb{C})$-conjugation. -/
def IsGLInvariantHomogeneousPoly (r i : ℕ) (P : MvPolynomial (Fin r × Fin r) ℂ) : Prop :=
  IsHomogeneousMatrixPoly r i P ∧ IsGLConjInvariant r P

/-- Definitional unfolding of `IsGLInvariantHomogeneousPoly`. -/
theorem isGLInvariantHomogeneousPoly_def {r i : ℕ} {P : MvPolynomial (Fin r × Fin r) ℂ} :
    IsGLInvariantHomogeneousPoly r i P =
      (IsHomogeneousMatrixPoly r i P ∧ IsGLConjInvariant r P) :=
  rfl

@[simp, grind =]
theorem isGLInvariantHomogeneousPoly_iff {r i : ℕ} {P : MvPolynomial (Fin r × Fin r) ℂ} :
    IsGLInvariantHomogeneousPoly r i P ↔
      IsHomogeneousMatrixPoly r i P ∧ IsGLConjInvariant r P :=
  Iff.rfl

/-- The zero polynomial belongs to $I_i$ for every $r$ and $i$. -/
theorem isGLInvariantHomogeneousPoly_zero (r i : ℕ) :
    IsGLInvariantHomogeneousPoly r i (0 : MvPolynomial (Fin r × Fin r) ℂ) :=
  ⟨MvPolynomial.isHomogeneous_zero _ _ _, isGLConjInvariant_zero r⟩

/-- $I_i$ is closed under addition. -/
theorem IsGLInvariantHomogeneousPoly.add {r i : ℕ} {P Q : MvPolynomial (Fin r × Fin r) ℂ}
    (hP : IsGLInvariantHomogeneousPoly r i P) (hQ : IsGLInvariantHomogeneousPoly r i Q) :
    IsGLInvariantHomogeneousPoly r i (P + Q) := ⟨hP.1.add hQ.1, hP.2.add hQ.2⟩

/-- $I_i$ is closed under negation. -/
theorem IsGLInvariantHomogeneousPoly.neg {r i : ℕ} {P : MvPolynomial (Fin r × Fin r) ℂ}
    (hP : IsGLInvariantHomogeneousPoly r i P) :
    IsGLInvariantHomogeneousPoly r i (-P) := ⟨hP.1.neg, hP.2.neg⟩

/-- $I_i$ is closed under subtraction. -/
theorem IsGLInvariantHomogeneousPoly.sub {r i : ℕ} {P Q : MvPolynomial (Fin r × Fin r) ℂ}
    (hP : IsGLInvariantHomogeneousPoly r i P) (hQ : IsGLInvariantHomogeneousPoly r i Q) :
    IsGLInvariantHomogeneousPoly r i (P - Q) := ⟨hP.1.sub hQ.1, hP.2.sub hQ.2⟩

/-- $I_i$ is closed under complex scalar multiplication. -/
theorem IsGLInvariantHomogeneousPoly.smul {r i : ℕ} {P : MvPolynomial (Fin r × Fin r) ℂ}
    (c : ℂ) (hP : IsGLInvariantHomogeneousPoly r i P) :
    IsGLInvariantHomogeneousPoly r i (c • P) :=
  ⟨by rw [isHomogeneousMatrixPoly_iff, MvPolynomial.smul_eq_C_mul]; exact hP.1.C_mul c,
    hP.2.smul c⟩

/-- Graded multiplication sends $I_i \times I_j$ into $I_{i+j}$. -/
theorem IsGLInvariantHomogeneousPoly.mul {r i j : ℕ} {P Q : MvPolynomial (Fin r × Fin r) ℂ}
    (hP : IsGLInvariantHomogeneousPoly r i P) (hQ : IsGLInvariantHomogeneousPoly r j Q) :
    IsGLInvariantHomogeneousPoly r (i + j) (P * Q) := ⟨hP.1.mul hQ.1, hP.2.mul hQ.2⟩

/-- $I_i$ is closed under finite sums. -/
theorem isGLInvariantHomogeneousPoly_sum {r i : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin r × Fin r) ℂ)
    (hf : ∀ a ∈ s, IsGLInvariantHomogeneousPoly r i (f a)) :
    IsGLInvariantHomogeneousPoly r i (∑ a ∈ s, f a) :=
  ⟨MvPolynomial.IsHomogeneous.sum s f i fun a ha ↦ (hf a ha).1,
    isGLConjInvariant_sum s f fun a ha ↦ (hf a ha).2⟩

/-- The complex vector subspace $I_i \subseteq \mathbb{C}[X_{ab}]$ of
$\mathrm{GL}_r(\mathbb{C})$-invariant homogeneous matrix polynomials of degree $i$. -/
def glInvariantHomogeneousSubmodule (r i : ℕ) :
    Submodule ℂ (MvPolynomial (Fin r × Fin r) ℂ) where
  carrier := {P | IsGLInvariantHomogeneousPoly r i P}
  zero_mem' := isGLInvariantHomogeneousPoly_zero r i
  add_mem' hP hQ := hP.add hQ
  smul_mem' c _ hP := hP.smul c

@[simp, grind =]
theorem mem_glInvariantHomogeneousSubmodule {r i : ℕ} {P : MvPolynomial (Fin r × Fin r) ℂ} :
    P ∈ glInvariantHomogeneousSubmodule r i ↔ IsGLInvariantHomogeneousPoly r i P :=
  Iff.rfl

/-- **Diagonal uniqueness for $\mathrm{GL}_r(\mathbb{C})$-invariant matrix polynomials**:
if two $\mathrm{GL}_r(\mathbb{C})$-conjugation-invariant polynomials agree on all real diagonal
matrices, then they are equal as polynomials in `MvPolynomial (Fin r × Fin r) ℂ`. -/
theorem eq_of_isGLConjInvariant_of_eq_diagonal {r : ℕ} {P Q : MvPolynomial (Fin r × Fin r) ℂ}
    (hP : IsGLConjInvariant r P) (hQ : IsGLConjInvariant r Q)
    (hdiag : ∀ d : Fin r → ℝ,
      MvPolynomial.aeval (Function.uncurry (Matrix.diagonal fun a ↦ (d a : ℂ))) P =
        MvPolynomial.aeval (Function.uncurry (Matrix.diagonal fun a ↦ (d a : ℂ))) Q) :
    P = Q := by
  have hherm : ∀ H : Matrix (Fin r) (Fin r) ℂ, H.IsHermitian →
      MvPolynomial.aeval (Function.uncurry H) P =
        MvPolynomial.aeval (Function.uncurry H) Q := by
    intro H hH
    let U : Matrix.unitaryGroup (Fin r) ℂ := hH.eigenvectorUnitary
    let g : Matrix.GeneralLinearGroup (Fin r) ℂ :=
      ⟨(U : Matrix (Fin r) (Fin r) ℂ), star (U : Matrix (Fin r) (Fin r) ℂ),
        Unitary.coe_mul_star_self U, Unitary.coe_star_mul_self U⟩
    have hspec : H = (g : Matrix (Fin r) (Fin r) ℂ) *
        Matrix.diagonal (fun a ↦ (hH.eigenvalues a : ℂ)) *
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) := by
      simpa [g, U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hH.spectral_theorem
    rw [hspec, hP g, hQ g]
    exact hdiag hH.eigenvalues
  have hall : ∀ A : Matrix (Fin r) (Fin r) ℂ,
      MvPolynomial.aeval (Function.uncurry A) P =
        MvPolynomial.aeval (Function.uncurry A) Q := by
    intro A
    let H₁ : Matrix (Fin r) (Fin r) ℂ := (2⁻¹ : ℂ) • (A + Aᴴ)
    let H₂ : Matrix (Fin r) (Fin r) ℂ := ((2 * Complex.I)⁻¹ : ℂ) • (A - Aᴴ)
    have hH₁ : H₁.IsHermitian := by
      ext a b
      simp only [H₁, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
        smul_eq_mul, star_mul', star_add, star_star, star_inv₀, star_ofNat]
      ring
    have hH₂ : H₂.IsHermitian := by
      ext a b
      simp only [H₂, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply,
        smul_eq_mul, star_mul', star_sub, star_inv₀, star_ofNat, Complex.star_def,
        Complex.conj_conj, Complex.conj_I]
      ring
    have hA : H₁ + Complex.I • H₂ = A := by
      ext a b
      simp only [H₁, H₂, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.conjTranspose_apply, smul_eq_mul]
      have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      field_simp [h2I]
      ring
    let φ : MvPolynomial (Fin r × Fin r) ℂ →ₐ[ℂ] Polynomial ℂ :=
      MvPolynomial.aeval fun ij ↦
        Polynomial.C (H₁ ij.1 ij.2) + Polynomial.C (H₂ ij.1 ij.2) * Polynomial.X
    let p : Polynomial ℂ := φ (P - Q)
    have hp_eval : ∀ z : ℂ, p.eval z =
        MvPolynomial.aeval (Function.uncurry (H₁ + z • H₂)) (P - Q) := by
      intro z
      change Polynomial.aeval z (φ (P - Q)) = _
      have hcomp : (Polynomial.aeval z).comp φ =
          MvPolynomial.aeval (Function.uncurry (H₁ + z • H₂)) := by
        apply MvPolynomial.algHom_ext
        intro ij
        simp only [AlgHom.comp_apply, φ, MvPolynomial.aeval_X, map_add, map_mul,
          Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply,
          Function.uncurry, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
      exact DFunLike.congr_fun hcomp (P - Q)
    have hp_zero : p = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine (Set.infinite_range_of_injective Complex.ofReal_injective).mono ?_
      rintro z ⟨t, rfl⟩
      change p.IsRoot (t : ℂ)
      rw [Polynomial.IsRoot.def, hp_eval (t : ℂ), map_sub, sub_eq_zero]
      refine hherm _ ?_
      ext a b
      have h1 := congrFun (congrFun hH₁.eq a) b
      have h2 := congrFun (congrFun hH₂.eq a) b
      simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, star_add, star_mul', Complex.star_def, Complex.conj_ofReal] at h1 h2 ⊢
      rw [h1, h2]
    have hI : p.eval Complex.I = 0 := by rw [hp_zero, Polynomial.eval_zero]
    rw [hp_eval Complex.I, hA, map_sub, sub_eq_zero] at hI
    exact hI
  apply MvPolynomial.funext
  intro x
  have hx := hall (Matrix.of fun a b ↦ x (a, b))
  have hfun : Function.uncurry (Matrix.of fun a b ↦ x (a, b)) = x := by ext ⟨a, b⟩; rfl
  rw [hfun] at hx
  simpa [MvPolynomial.aeval_def] using hx

end GLInvariantMatrixPoly

/-! ### 3. Matrix Chern Polynomial and Universal Chern Coefficients -/

section MatrixChern

variable {R : Type*} [CommRing R]

/-- The matrix Chern polynomial $\det(t I_r + A) \in R[t]$ for $A \in M_r(R)$. -/
noncomputable def matrixChernPoly (r : ℕ) (A : Matrix (Fin r) (Fin r) R) : Polynomial R :=
  (Matrix.scalar (Fin r) Polynomial.X + A.map Polynomial.C).det

/-- Definitional unfolding of `matrixChernPoly`. -/
theorem matrixChernPoly_def (r : ℕ) (A : Matrix (Fin r) (Fin r) R) :
    matrixChernPoly r A = (Matrix.scalar (Fin r) Polynomial.X + A.map Polynomial.C).det := rfl

/-- The matrix Chern polynomial $\det(t I_r + A)$ equals the characteristic polynomial of $-A$. -/
theorem matrixChernPoly_eq_charpoly_neg (r : ℕ) (A : Matrix (Fin r) (Fin r) R) :
    matrixChernPoly r A = (-A).charpoly := by
  rw [matrixChernPoly_def, Matrix.charpoly, Matrix.charmatrix]
  congr 1; ext a b; by_cases hab : a = b <;> simp [hab]

/-- The matrix Chern polynomial is monic. -/
theorem matrixChernPoly_monic (r : ℕ) (A : Matrix (Fin r) (Fin r) R) :
    (matrixChernPoly r A).Monic := by
  rw [matrixChernPoly_eq_charpoly_neg]; exact Matrix.charpoly_monic (-A)

/-- The matrix Chern polynomial of an $r \times r$ matrix has natural degree at most $r$. -/
theorem natDegree_matrixChernPoly_le (r : ℕ) (A : Matrix (Fin r) (Fin r) R) :
    (matrixChernPoly r A).natDegree ≤ r := by
  nontriviality R; rw [matrixChernPoly_eq_charpoly_neg]; simp

/-- Ring homomorphisms commute with `matrixChernPoly`. -/
theorem matrixChernPoly_map {S : Type*} [CommRing S] (f : R →+* S) (r : ℕ)
    (A : Matrix (Fin r) (Fin r) R) :
    (matrixChernPoly r A).map f = matrixChernPoly r (A.map f) := by
  rw [matrixChernPoly_def, matrixChernPoly_def]
  have h := RingHom.map_det (Polynomial.mapRingHom f)
    (Matrix.scalar (Fin r) Polynomial.X + A.map Polynomial.C)
  rw [Polynomial.coe_mapRingHom] at h
  rw [h]; congr 1; ext a b; by_cases hab : a = b <;> simp [hab]

/-- Conjugation invariance of `matrixChernPoly`. -/
theorem matrixChernPoly_conj (r : ℕ) (g : Matrix.GeneralLinearGroup (Fin r) R)
    (A : Matrix (Fin r) (Fin r) R) :
    matrixChernPoly r
      ((g : Matrix (Fin r) (Fin r) R) * A *
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin r) R) : Matrix (Fin r) (Fin r) R)) =
      matrixChernPoly r A := by
  rw [matrixChernPoly_eq_charpoly_neg, matrixChernPoly_eq_charpoly_neg]
  have hneg : -((g : Matrix (Fin r) (Fin r) R) * A *
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin r) R) : Matrix (Fin r) (Fin r) R)) =
      ((g : Matrix (Fin r) (Fin r) R) * (-A)) *
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin r) R) : Matrix (Fin r) (Fin r) R) := by simp
  rw [hneg, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    show ((g⁻¹ : Matrix.GeneralLinearGroup (Fin r) R) : Matrix (Fin r) (Fin r) R) *
      (g : Matrix (Fin r) (Fin r) R) = 1 from Units.inv_mul g, Matrix.one_mul]

/-- The matrix Chern polynomial of a diagonal matrix is $\prod_a (t + d_a)$. -/
theorem matrixChernPoly_diagonal (r : ℕ) (d : Fin r → R) :
    matrixChernPoly r (Matrix.diagonal d) =
      ∏ a : Fin r, (Polynomial.X + Polynomial.C (d a)) := by
  rw [matrixChernPoly_def]
  have hdiag : Matrix.scalar (Fin r) Polynomial.X + (Matrix.diagonal d).map Polynomial.C =
      Matrix.diagonal (fun a : Fin r ↦ Polynomial.X + Polynomial.C (d a)) := by
    ext a b; by_cases hab : a = b <;> simp [hab]
  rw [hdiag, Matrix.det_diagonal]

/-- The $k$-th matrix Chern coefficient $c_k(A)$, defined as the coefficient of $t^{r-k}$ in
$\det(t I_r + A)$ for $k \le r$ and $0$ for $k > r$. -/
noncomputable def matrixChernCoeff (r : ℕ) (A : Matrix (Fin r) (Fin r) R) (k : ℕ) : R :=
  if k ≤ r then (matrixChernPoly r A).coeff (r - k) else 0

/-- Definitional unfolding of `matrixChernCoeff`. -/
theorem matrixChernCoeff_def (r : ℕ) (A : Matrix (Fin r) (Fin r) R) (k : ℕ) :
    matrixChernCoeff r A k = if k ≤ r then (matrixChernPoly r A).coeff (r - k) else 0 := rfl

@[simp, grind =]
theorem matrixChernCoeff_of_gt {r k : ℕ} (hk : r < k) (A : Matrix (Fin r) (Fin r) R) :
    matrixChernCoeff r A k = 0 := by
  rw [matrixChernCoeff_def, ite_eq_right (not_le.mpr hk)]

/-- The $0$-th matrix Chern coefficient is $c_0(A) = 1$. -/
@[simp, grind =]
theorem matrixChernCoeff_zero (r : ℕ) (A : Matrix (Fin r) (Fin r) R) :
    matrixChernCoeff r A 0 = 1 := by
  nontriviality R
  rw [matrixChernCoeff_def, ite_eq_left (Nat.zero_le r), Nat.sub_zero,
    matrixChernPoly_eq_charpoly_neg]
  have hdeg : (-A).charpoly.natDegree = r := by simp
  rw [show (-A).charpoly.coeff r = (-A).charpoly.coeff (-A).charpoly.natDegree from
    congrArg _ hdeg.symm]
  exact (Matrix.charpoly_monic (-A)).coeff_natDegree

/-- For $1 \le r$, the first matrix Chern coefficient equals the trace:
$c_1(A) = \mathrm{tr}(A)$. -/
@[simp, grind =]
theorem matrixChernCoeff_one {r : ℕ} (hr : 1 ≤ r) (A : Matrix (Fin r) (Fin r) R) :
    matrixChernCoeff r A 1 = A.trace := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  rw [matrixChernCoeff_def, ite_eq_left hr, matrixChernPoly_eq_charpoly_neg]
  have htr := Matrix.trace_eq_neg_charpoly_coeff (-A)
  simp only [Fintype.card_fin, Matrix.trace_neg] at htr
  exact neg_inj.mp htr.symm

/-- The top matrix Chern coefficient equals the determinant: $c_r(A) = \det(A)$. -/
@[simp, grind =]
theorem matrixChernCoeff_rank (r : ℕ) (A : Matrix (Fin r) (Fin r) R) :
    matrixChernCoeff r A r = A.det := by
  rw [matrixChernCoeff_def, ite_eq_left le_rfl, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero,
    matrixChernPoly_def]
  have h := RingHom.map_det (Polynomial.evalRingHom (0 : R))
    (Matrix.scalar (Fin r) Polynomial.X + A.map Polynomial.C)
  rw [Polynomial.coe_evalRingHom] at h
  rw [h]; congr 1; ext a b; by_cases hab : a = b <;> simp [hab]

/-- Ring homomorphisms commute with `matrixChernCoeff`. -/
theorem matrixChernCoeff_map {S : Type*} [CommRing S] (f : R →+* S) (r : ℕ)
    (A : Matrix (Fin r) (Fin r) R) (k : ℕ) :
    f (matrixChernCoeff r A k) = matrixChernCoeff r (A.map f) k := by
  rw [matrixChernCoeff_def, matrixChernCoeff_def]
  split_ifs
  · rw [← Polynomial.coeff_map, matrixChernPoly_map]
  · exact map_zero f

/-- Conjugation invariance of `matrixChernCoeff`. -/
theorem matrixChernCoeff_conj (r : ℕ) (g : Matrix.GeneralLinearGroup (Fin r) R)
    (A : Matrix (Fin r) (Fin r) R) (k : ℕ) :
    matrixChernCoeff r
      ((g : Matrix (Fin r) (Fin r) R) * A *
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin r) R) : Matrix (Fin r) (Fin r) R)) k =
      matrixChernCoeff r A k := by
  rw [matrixChernCoeff_def, matrixChernCoeff_def, matrixChernPoly_conj]

/-- Expansion $\det(t I_r + A) = \sum_{k=0}^r c_k(A) t^{r-k}$. -/
theorem matrixChernPoly_eq_sum (r : ℕ) (A : Matrix (Fin r) (Fin r) R) :
    matrixChernPoly r A =
      ∑ k ∈ Finset.range (r + 1),
        Polynomial.C (matrixChernCoeff r A k) * Polynomial.X ^ (r - k) := by
  have hdeg : (matrixChernPoly r A).natDegree < r + 1 :=
    Nat.lt_succ_of_le (natDegree_matrixChernPoly_le r A)
  rw [Polynomial.as_sum_range_C_mul_X_pow' (matrixChernPoly r A) hdeg]
  rw [← Finset.sum_range_reflect
    (fun m ↦ Polynomial.C ((matrixChernPoly r A).coeff m) * Polynomial.X ^ m) (r + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show r + 1 - 1 - k = r - k by omega, matrixChernCoeff_def, ite_eq_left hkr]

/-- On a diagonal matrix, $c_k(\mathrm{diag}(d)) = e_k(d_1, \dots, d_r)$. -/
theorem matrixChernCoeff_diagonal (r : ℕ) (d : Fin r → R) (k : ℕ) :
    matrixChernCoeff r (Matrix.diagonal d) k =
      MvPolynomial.eval d (MvPolynomial.esymm (Fin r) R k) := by
  classical
  rw [MvPolynomial.esymm, map_sum]
  simp_rw [map_prod, MvPolynomial.eval_X]
  by_cases hkr : k ≤ r
  · rw [matrixChernCoeff_def, ite_eq_left hkr, matrixChernPoly_diagonal, Finset.prod_add]
    change (Polynomial.lcoeff R (r - k)) _ = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply]
    have hterm : ∀ s : Finset (Fin r),
        ((∏ a ∈ s, Polynomial.X) * ∏ a ∈ Finset.univ \ s, Polynomial.C (d a)).coeff (r - k) =
          if (Finset.univ \ s).card = k then ∏ a ∈ Finset.univ \ s, d a else 0 := fun s ↦ by
      rw [Finset.prod_const, ← map_prod, mul_comm, Polynomial.coeff_C_mul_X_pow]
      have hcard : (Finset.univ \ s).card + s.card = r := by
        simpa [Finset.card_univ] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ s)
      have hiff : r - k = s.card ↔ (Finset.univ \ s).card = k := by omega
      by_cases hs : (Finset.univ \ s).card = k
      · rw [ite_eq_left hs, ite_eq_left (hiff.mpr hs)]
      · rw [ite_eq_right hs, ite_eq_right (mt hiff.mp hs)]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun s ↦ Finset.univ \ s) (fun t ↦ Finset.univ \ t)
      (fun s hs ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hs).2⟩)
      (fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ t)]
        exact (Finset.mem_powersetCard.mp ht).2⟩)
      (fun s _ ↦ Finset.sdiff_sdiff_eq_self (Finset.subset_univ s))
      (fun t _ ↦ Finset.sdiff_sdiff_eq_self (Finset.subset_univ t))
      (fun _ _ ↦ rfl)
  · have hlt : r < k := not_le.mp hkr
    rw [matrixChernCoeff_of_gt hlt,
      Finset.powersetCard_eq_empty.mpr (by simpa using hlt), Finset.sum_empty]

/-- Integer-indexed matrix Chern coefficient $c_k(A)$, vanishing for $k < 0$. -/
noncomputable def matrixChernCoeffInt (r : ℕ) (A : Matrix (Fin r) (Fin r) R) (k : ℤ) : R :=
  if k < 0 then 0 else matrixChernCoeff r A k.toNat

/-- Definitional unfolding of `matrixChernCoeffInt`. -/
theorem matrixChernCoeffInt_def (r : ℕ) (A : Matrix (Fin r) (Fin r) R) (k : ℤ) :
    matrixChernCoeffInt r A k = if k < 0 then 0 else matrixChernCoeff r A k.toNat := rfl

@[simp, grind =]
theorem matrixChernCoeffInt_of_neg {r : ℕ} {k : ℤ} (hk : k < 0)
    (A : Matrix (Fin r) (Fin r) R) :
    matrixChernCoeffInt r A k = 0 := by rw [matrixChernCoeffInt_def, ite_eq_left hk]

@[simp, grind =]
theorem matrixChernCoeffInt_of_nonneg {r : ℕ} {k : ℤ} (hk : 0 ≤ k)
    (A : Matrix (Fin r) (Fin r) R) :
    matrixChernCoeffInt r A k = matrixChernCoeff r A k.toNat := by
  rw [matrixChernCoeffInt_def, ite_eq_right (not_lt.mpr hk)]

/-- On natural indices, `matrixChernCoeffInt` agrees with `matrixChernCoeff`. -/
theorem matrixChernCoeffInt_natCast (r : ℕ) (A : Matrix (Fin r) (Fin r) R) (k : ℕ) :
    matrixChernCoeffInt r A k = matrixChernCoeff r A k := by simp

/-- Ring homomorphisms commute with `matrixChernCoeffInt`. -/
theorem matrixChernCoeffInt_map {S : Type*} [CommRing S] (f : R →+* S) (r : ℕ)
    (A : Matrix (Fin r) (Fin r) R) (k : ℤ) :
    f (matrixChernCoeffInt r A k) = matrixChernCoeffInt r (A.map f) k := by
  rw [matrixChernCoeffInt_def, matrixChernCoeffInt_def]
  split_ifs
  · exact map_zero f
  · exact matrixChernCoeff_map f r A k.toNat

/-- Conjugation invariance of `matrixChernCoeffInt`. -/
theorem matrixChernCoeffInt_conj (r : ℕ) (g : Matrix.GeneralLinearGroup (Fin r) R)
    (A : Matrix (Fin r) (Fin r) R) (k : ℤ) :
    matrixChernCoeffInt r
      ((g : Matrix (Fin r) (Fin r) R) * A *
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin r) R) : Matrix (Fin r) (Fin r) R)) k =
      matrixChernCoeffInt r A k := by
  rw [matrixChernCoeffInt_def, matrixChernCoeffInt_def]
  split_ifs
  · rfl
  · exact matrixChernCoeff_conj r g A k.toNat

/-- On a diagonal matrix, `matrixChernCoeffInt` evaluates to `esymmInt`. -/
theorem matrixChernCoeffInt_diagonal (r : ℕ) (d : Fin r → R) (k : ℤ) :
    matrixChernCoeffInt r (Matrix.diagonal d) k =
      MvPolynomial.eval d (esymmInt (Fin r) R k) := by
  by_cases hk : k < 0
  · rw [matrixChernCoeffInt_of_neg hk, esymmInt_of_neg hk, map_zero]
  · have hnn : 0 ≤ k := not_lt.mp hk
    rw [matrixChernCoeffInt_of_nonneg hnn, esymmInt_of_nonneg hnn, matrixChernCoeff_diagonal]

end MatrixChern

section UniversalMatrixChern

/-- The universal $k$-th matrix Chern polynomial in `MvPolynomial (Fin r × Fin r) ℂ`. -/
noncomputable def univMatrixChernCoeff (r k : ℕ) : MvPolynomial (Fin r × Fin r) ℂ :=
  matrixChernCoeff r (Matrix.of fun a b ↦ MvPolynomial.X (a, b)) k

/-- Definitional unfolding of `univMatrixChernCoeff`. -/
theorem univMatrixChernCoeff_def (r k : ℕ) :
    univMatrixChernCoeff r k =
      matrixChernCoeff r (Matrix.of fun a b ↦ MvPolynomial.X (a, b)) k := rfl

/-- Evaluating `univMatrixChernCoeff r k` at any matrix $A \in M_r(B)$ over a commutative
$\mathbb{C}$-algebra $B$ recovers `matrixChernCoeff r A k`. -/
@[simp, grind =]
theorem aeval_univMatrixChernCoeff {B : Type*} [CommRing B] [Algebra ℂ B]
    (r k : ℕ) (A : Matrix (Fin r) (Fin r) B) :
    MvPolynomial.aeval (Function.uncurry A) (univMatrixChernCoeff r k) =
      matrixChernCoeff r A k := by
  rw [univMatrixChernCoeff_def]
  let f : MvPolynomial (Fin r × Fin r) ℂ →+* B :=
    (MvPolynomial.aeval (Function.uncurry A)).toRingHom
  have h := matrixChernCoeff_map f r (Matrix.of fun a b ↦ MvPolynomial.X (a, b)) k
  change f _ = _
  rw [h]; congr 1; ext a b; simp [f, Function.uncurry]

/-- Degree-$0$ normalization of `univMatrixChernCoeff`: $c_0 = 1$. -/
theorem univMatrixChernCoeff_zero (r : ℕ) : univMatrixChernCoeff r 0 = 1 :=
  matrixChernCoeff_zero r _

/-- Above-rank vanishing of `univMatrixChernCoeff`: $c_k = 0$ for $k > r$. -/
theorem univMatrixChernCoeff_of_gt {r k : ℕ} (hk : r < k) : univMatrixChernCoeff r k = 0 :=
  matrixChernCoeff_of_gt hk _

/-- First universal matrix Chern polynomial equals the trace $\sum_a X_{aa}$ for $1 \le r$. -/
theorem univMatrixChernCoeff_one {r : ℕ} (hr : 1 ≤ r) :
    univMatrixChernCoeff r 1 = ∑ a : Fin r, MvPolynomial.X (a, a) := by
  rw [univMatrixChernCoeff_def, matrixChernCoeff_one hr]; simp [Matrix.trace, Matrix.diag]

/-- Every universal matrix Chern polynomial `univMatrixChernCoeff r k` lies in $I_k$. -/
theorem isGLInvariantHomogeneousPoly_univMatrixChernCoeff (r k : ℕ) :
    IsGLInvariantHomogeneousPoly r k (univMatrixChernCoeff r k) := by
  refine ⟨?_, fun g A ↦ by
    rw [aeval_univMatrixChernCoeff, aeval_univMatrixChernCoeff, matrixChernCoeff_conj]⟩
  rw [isHomogeneousMatrixPoly_iff, univMatrixChernCoeff_def, matrixChernCoeff_def]
  split_ifs with hkr
  · let e := (MvPolynomial.optionEquivLeft ℂ (Fin r × Fin r)).symm
    have hdet_hom :
        (e (matrixChernPoly r (Matrix.of fun a b ↦ MvPolynomial.X (a, b)))).IsHomogeneous r := by
      rw [matrixChernPoly_def]
      have hmap := RingHom.map_det e.toRingHom
        (Matrix.scalar (Fin r) Polynomial.X +
          (Matrix.of fun a b ↦ MvPolynomial.X (a, b)).map Polynomial.C)
      change (e.toRingHom _).IsHomogeneous r
      rw [hmap, Matrix.det_apply]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul,
        show ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Option (Fin r × Fin r)) ℂ) =
          MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ) by simp]
      apply MvPolynomial.IsHomogeneous.C_mul
      convert MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (Fin r)) _
        (fun _ ↦ 1) (fun a _ ↦ ?_) using 1
      · simp
      · change (e ((Matrix.scalar (Fin r) Polynomial.X) (σ a) a +
          Polynomial.C (MvPolynomial.X (σ a, a)))).IsHomogeneous 1
        rw [map_add, Matrix.scalar_apply]
        by_cases hσ : σ a = a
        · rw [Matrix.diagonal_apply, ite_eq_left hσ]
          simp only [e, MvPolynomial.optionEquivLeft_symm_X, MvPolynomial.optionEquivLeft_symm_C_X]
          exact (MvPolynomial.isHomogeneous_X ℂ none).add (MvPolynomial.isHomogeneous_X ℂ _)
        · rw [Matrix.diagonal_apply, ite_eq_right hσ, map_zero, zero_add]
          simp only [e, MvPolynomial.optionEquivLeft_symm_C_X]
          exact MvPolynomial.isHomogeneous_X ℂ _
    exact MvPolynomial.IsHomogeneous.coeff_isHomogeneous_of_optionEquivLeft_symm
      hdet_hom (r - k) k (Nat.sub_add_cancel hkr)
  · exact MvPolynomial.isHomogeneous_zero _ _ _

/-- Integer-indexed universal matrix Chern polynomial, vanishing for $k < 0$. -/
noncomputable def univMatrixChernCoeffInt (r : ℕ) (k : ℤ) : MvPolynomial (Fin r × Fin r) ℂ :=
  if k < 0 then 0 else univMatrixChernCoeff r k.toNat

/-- Definitional unfolding of `univMatrixChernCoeffInt`. -/
theorem univMatrixChernCoeffInt_def (r : ℕ) (k : ℤ) :
    univMatrixChernCoeffInt r k = if k < 0 then 0 else univMatrixChernCoeff r k.toNat := rfl

@[simp, grind =]
theorem univMatrixChernCoeffInt_of_neg {r : ℕ} {k : ℤ} (hk : k < 0) :
    univMatrixChernCoeffInt r k = 0 := by rw [univMatrixChernCoeffInt_def, ite_eq_left hk]

@[simp, grind =]
theorem univMatrixChernCoeffInt_of_nonneg {r : ℕ} {k : ℤ} (hk : 0 ≤ k) :
    univMatrixChernCoeffInt r k = univMatrixChernCoeff r k.toNat := by
  rw [univMatrixChernCoeffInt_def, ite_eq_right (not_lt.mpr hk)]

@[simp, grind =]
theorem aeval_univMatrixChernCoeffInt {B : Type*} [CommRing B] [Algebra ℂ B]
    (r : ℕ) (k : ℤ) (A : Matrix (Fin r) (Fin r) B) :
    MvPolynomial.aeval (Function.uncurry A) (univMatrixChernCoeffInt r k) =
      matrixChernCoeffInt r A k := by
  rw [univMatrixChernCoeffInt_def, matrixChernCoeffInt_def]
  split_ifs
  · exact map_zero _
  · exact aeval_univMatrixChernCoeff r k.toNat A

/-- Every integer-indexed universal matrix Chern polynomial is $\mathrm{GL}_r(\mathbb{C})$
conjugation invariant. -/
theorem isGLConjInvariant_univMatrixChernCoeffInt (r : ℕ) (k : ℤ) :
    IsGLConjInvariant r (univMatrixChernCoeffInt r k) := by
  rw [univMatrixChernCoeffInt_def]
  split_ifs
  · exact isGLConjInvariant_zero r
  · exact (isGLInvariantHomogeneousPoly_univMatrixChernCoeff r k.toNat).2

end UniversalMatrixChern

/-! ### 4. Griffiths Tensor Contraction and the Positive Cone $\Pi_i \subseteq I_i$ -/

section GriffithsCone

/-- The Griffiths tensor contraction polynomial attached to a family of matrices
$p(\rho) \in M_{\mathfrak{S}_i}(\mathbb{C})$ indexed by
$\rho : \mathrm{Fin}\, i \to \mathrm{Fin}\, r$:
$$\sum_{\rho, \pi, \tau} p(\rho)_{\pi, \tau}
\prod_{a=0}^{i-1} X_{\rho(\pi(a)), \rho(\tau(a))}.$$ -/
noncomputable def griffithsTensorPoly (r i : ℕ)
    (p : (Fin i → Fin r) → Matrix (Equiv.Perm (Fin i)) (Equiv.Perm (Fin i)) ℂ) :
    MvPolynomial (Fin r × Fin r) ℂ :=
  ∑ ρ : Fin i → Fin r, ∑ π : Equiv.Perm (Fin i), ∑ τ : Equiv.Perm (Fin i),
    MvPolynomial.C (p ρ π τ) * ∏ a : Fin i, MvPolynomial.X (ρ (π a), ρ (τ a))

/-- Definitional unfolding of `griffithsTensorPoly`. -/
theorem griffithsTensorPoly_def (r i : ℕ)
    (p : (Fin i → Fin r) → Matrix (Equiv.Perm (Fin i)) (Equiv.Perm (Fin i)) ℂ) :
    griffithsTensorPoly r i p =
      ∑ ρ : Fin i → Fin r, ∑ π : Equiv.Perm (Fin i), ∑ τ : Equiv.Perm (Fin i),
        MvPolynomial.C (p ρ π τ) * ∏ a : Fin i, MvPolynomial.X (ρ (π a), ρ (τ a)) := rfl

@[simp]
theorem griffithsTensorPoly_zero (r i : ℕ) : griffithsTensorPoly r i 0 = 0 := by
  simp [griffithsTensorPoly_def]

/-- `griffithsTensorPoly` is additive in the tensor family `p`. -/
theorem griffithsTensorPoly_add (r i : ℕ)
    (p q : (Fin i → Fin r) → Matrix (Equiv.Perm (Fin i)) (Equiv.Perm (Fin i)) ℂ) :
    griffithsTensorPoly r i (p + q) = griffithsTensorPoly r i p + griffithsTensorPoly r i q := by
  simp only [griffithsTensorPoly_def, Pi.add_apply, Matrix.add_apply, map_add, add_mul,
    Finset.sum_add_distrib]

/-- `griffithsTensorPoly` commutes with complex scalar multiplication. -/
theorem griffithsTensorPoly_smul (r i : ℕ) (c : ℂ)
    (p : (Fin i → Fin r) → Matrix (Equiv.Perm (Fin i)) (Equiv.Perm (Fin i)) ℂ) :
    griffithsTensorPoly r i (fun ρ ↦ c • p ρ) = c • griffithsTensorPoly r i p := by
  simp only [griffithsTensorPoly_def, Matrix.smul_apply, smul_eq_mul, map_mul,
    MvPolynomial.smul_eq_C_mul, Finset.mul_sum, mul_assoc]

/-- `griffithsTensorPoly` commutes with finite sums of tensor families. -/
theorem griffithsTensorPoly_sum {ι : Type*} (s : Finset ι) (r i : ℕ)
    (p : ι → (Fin i → Fin r) → Matrix (Equiv.Perm (Fin i)) (Equiv.Perm (Fin i)) ℂ) :
    griffithsTensorPoly r i (fun ρ ↦ ∑ a ∈ s, p a ρ) =
      ∑ a ∈ s, griffithsTensorPoly r i (p a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [griffithsTensorPoly_def]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (griffithsTensorPoly_add r i (p a) (fun ρ ↦ ∑ b ∈ s, p b ρ)).trans (by rw [ih])

/-- Every Griffiths tensor contraction polynomial is homogeneous of degree $i$. -/
theorem isHomogeneous_griffithsTensorPoly (r i : ℕ)
    (p : (Fin i → Fin r) → Matrix (Equiv.Perm (Fin i)) (Equiv.Perm (Fin i)) ℂ) :
    (griffithsTensorPoly r i p).IsHomogeneous i := by
  rw [griffithsTensorPoly_def]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun ρ _ ↦
    MvPolynomial.IsHomogeneous.sum _ _ _ fun π _ ↦
      MvPolynomial.IsHomogeneous.sum _ _ _ fun τ _ ↦ ?_
  apply MvPolynomial.IsHomogeneous.C_mul
  convert MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (Fin i))
    (fun a ↦ (MvPolynomial.X (ρ (π a), ρ (τ a)) : MvPolynomial (Fin r × Fin r) ℂ))
    (fun _ ↦ 1) (fun a _ ↦ MvPolynomial.isHomogeneous_X ℂ _) using 1
  simp

/-- A polynomial $P \in I_i$ belongs to the **Griffiths positive cone** $\Pi_i$ if it is
$\mathrm{GL}_r(\mathbb{C})$-invariant, homogeneous of degree $i$, and admits a representation
$P = \mathrm{griffithsTensorPoly}\, r\, i\, p$ with $p(\rho)$ positive semidefinite for every
$\rho : \mathrm{Fin}\, i \to \mathrm{Fin}\, r$. -/
def IsGriffithsPositive (r i : ℕ) (P : MvPolynomial (Fin r × Fin r) ℂ) : Prop :=
  IsGLInvariantHomogeneousPoly r i P ∧
    ∃ p : (Fin i → Fin r) → Matrix (Equiv.Perm (Fin i)) (Equiv.Perm (Fin i)) ℂ,
      (∀ ρ, (p ρ).PosSemidef) ∧ P = griffithsTensorPoly r i p

/-- Definitional unfolding of `IsGriffithsPositive`. -/
theorem isGriffithsPositive_def {r i : ℕ} {P : MvPolynomial (Fin r × Fin r) ℂ} :
    IsGriffithsPositive r i P =
      (IsGLInvariantHomogeneousPoly r i P ∧
        ∃ p : (Fin i → Fin r) → Matrix (Equiv.Perm (Fin i)) (Equiv.Perm (Fin i)) ℂ,
          (∀ ρ, (p ρ).PosSemidef) ∧ P = griffithsTensorPoly r i p) := rfl

@[simp, grind =]
theorem isGriffithsPositive_iff {r i : ℕ} {P : MvPolynomial (Fin r × Fin r) ℂ} :
    IsGriffithsPositive r i P ↔
      IsGLInvariantHomogeneousPoly r i P ∧
        ∃ p : (Fin i → Fin r) → Matrix (Equiv.Perm (Fin i)) (Equiv.Perm (Fin i)) ℂ,
          (∀ ρ, (p ρ).PosSemidef) ∧ P = griffithsTensorPoly r i p := Iff.rfl

/-- Zero lies in the Griffiths positive cone $\Pi_i$. -/
theorem isGriffithsPositive_zero (r i : ℕ) :
    IsGriffithsPositive r i (0 : MvPolynomial (Fin r × Fin r) ℂ) :=
  ⟨isGLInvariantHomogeneousPoly_zero r i, 0, fun _ ↦ Matrix.PosSemidef.zero,
    (griffithsTensorPoly_zero r i).symm⟩

/-- The Griffiths positive cone $\Pi_i$ is closed under addition. -/
theorem IsGriffithsPositive.add {r i : ℕ} {P Q : MvPolynomial (Fin r × Fin r) ℂ}
    (hP : IsGriffithsPositive r i P) (hQ : IsGriffithsPositive r i Q) :
    IsGriffithsPositive r i (P + Q) := by
  rcases hP with ⟨hPinv, p, hp, rfl⟩
  rcases hQ with ⟨hQinv, q, hq, rfl⟩
  exact ⟨hPinv.add hQinv, p + q, fun ρ ↦ (hp ρ).add (hq ρ), (griffithsTensorPoly_add r i p q).symm⟩

/-- The Griffiths positive cone $\Pi_i$ is closed under nonnegative real scalar multiplication. -/
theorem IsGriffithsPositive.smul_nonneg {r i : ℕ} {P : MvPolynomial (Fin r × Fin r) ℂ}
    {c : ℝ} (hc : 0 ≤ c) (hP : IsGriffithsPositive r i P) :
    IsGriffithsPositive r i ((c : ℂ) • P) := by
  rcases hP with ⟨hPinv, p, hp, rfl⟩
  exact ⟨hPinv.smul (c : ℂ), fun ρ ↦ (c : ℂ) • p ρ,
    fun ρ ↦ (hp ρ).smul (Complex.zero_le_real.mpr hc), (griffithsTensorPoly_smul r i c p).symm⟩

/-- The Griffiths positive cone $\Pi_i$ is closed under finite sums. -/
theorem IsGriffithsPositive.sum {r i : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin r × Fin r) ℂ)
    (hf : ∀ a ∈ s, IsGriffithsPositive r i (f a)) :
    IsGriffithsPositive r i (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isGriffithsPositive_zero r i
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Outer-product spectral representation of a complex positive semidefinite matrix. -/
private theorem posSemidef_eq_sum_outer {α : Type*} [Fintype α]
    {M : Matrix α α ℂ} (hM : M.PosSemidef) :
    ∃ (lam : α → ℝ) (q : α → α → ℂ),
      (∀ k, 0 ≤ lam k) ∧
      ∀ a b, M a b = ∑ k : α, (lam k : ℂ) * q k a * star (q k b) := by
  classical
  refine ⟨hM.isHermitian.eigenvalues,
    fun k a ↦ (hM.isHermitian.eigenvectorUnitary : Matrix α α ℂ) a k,
    fun k ↦ hM.eigenvalues_nonneg k, fun a b ↦ ?_⟩
  have hspec := congrFun (congrFun hM.isHermitian.spectral_theorem a) b
  rw [Unitary.conjStarAlgAut_apply] at hspec
  rw [hspec, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.mul_diagonal, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
  ring

/-- Kronecker product of two complex positive semidefinite matrices is positive semidefinite. -/
private theorem posSemidef_kronecker {α β : Type*} [Finite α] [Finite β]
    {A : Matrix α α ℂ} {B : Matrix β β ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.of fun (p q : α × β) ↦ A p.1 q.1 * B p.2 q.2).PosSemidef := by
  have := Fintype.ofFinite α; have := Fintype.ofFinite β; classical
  obtain ⟨lamA, qA, hlamA, hAeq⟩ := posSemidef_eq_sum_outer hA
  obtain ⟨lamB, qB, hlamB, hBeq⟩ := posSemidef_eq_sum_outer hB
  have hdecomp : (Matrix.of fun (p q : α × β) ↦ A p.1 q.1 * B p.2 q.2) =
      ∑ kl : α × β, ((lamA kl.1 * lamB kl.2 : ℝ) : ℂ) •
        Matrix.vecMulVec (fun p : α × β ↦ qA kl.1 p.1 * qB kl.2 p.2)
          (star (fun p : α × β ↦ qA kl.1 p.1 * qB kl.2 p.2)) := by
    ext p q
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, smul_eq_mul, star_mul', Fintype.sum_prod_type]
    rw [hAeq p.1 q.1, hBeq p.2 q.2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by push_cast; ring
  rw [hdecomp]
  exact Matrix.posSemidef_sum Finset.univ fun kl _ ↦
    (Matrix.posSemidef_vecMulVec_self_star _).smul
      (Complex.zero_le_real.mpr (mul_nonneg (hlamA kl.1) (hlamB kl.2)))

/-- The Griffiths positive cone is closed under multiplication:
$\Pi_i \cdot \Pi_j \subseteq \Pi_{i+j}$. -/
theorem IsGriffithsPositive.mul {r i j : ℕ} {P Q : MvPolynomial (Fin r × Fin r) ℂ}
    (hP : IsGriffithsPositive r i P) (hQ : IsGriffithsPositive r j Q) :
    IsGriffithsPositive r (i + j) (P * Q) := by
  classical
  rcases hP with ⟨hPinv, p, hp, rfl⟩
  rcases hQ with ⟨hQinv, q, hq, rfl⟩
  refine ⟨hPinv.mul hQinv, ?_⟩
  let embedPerm : Equiv.Perm (Fin i) × Equiv.Perm (Fin j) → Equiv.Perm (Fin (i + j)) :=
    fun π ↦ finSumFinEquiv.symm.trans ((Equiv.sumCongr π.1 π.2).trans finSumFinEquiv)
  let E : Matrix (Equiv.Perm (Fin (i + j))) (Equiv.Perm (Fin i) × Equiv.Perm (Fin j)) ℂ :=
    Matrix.of fun π π12 ↦ if embedPerm π12 = π then 1 else 0
  let ρL : (Fin (i + j) → Fin r) → (Fin i → Fin r) := fun ρ a ↦ ρ (finSumFinEquiv (Sum.inl a))
  let ρR : (Fin (i + j) → Fin r) → (Fin j → Fin r) := fun ρ b ↦ ρ (finSumFinEquiv (Sum.inr b))
  let K : (Fin (i + j) → Fin r) →
      Matrix (Equiv.Perm (Fin i) × Equiv.Perm (Fin j))
        (Equiv.Perm (Fin i) × Equiv.Perm (Fin j)) ℂ :=
    fun ρ ↦ Matrix.of fun π12 τ12 ↦ p (ρL ρ) π12.1 τ12.1 * q (ρR ρ) π12.2 τ12.2
  let M : (Fin (i + j) → Fin r) → Matrix (Equiv.Perm (Fin (i + j))) (Equiv.Perm (Fin (i + j))) ℂ :=
    fun ρ ↦ E * K ρ * Eᴴ
  refine ⟨M, fun ρ ↦
    (posSemidef_kronecker (hp (ρL ρ)) (hq (ρR ρ))).mul_mul_conjTranspose_same E, ?_⟩
  have hM_apply : ∀ ρ π τ, M ρ π τ =
      ∑ π12 : Equiv.Perm (Fin i) × Equiv.Perm (Fin j),
        ∑ τ12 : Equiv.Perm (Fin i) × Equiv.Perm (Fin j),
          if embedPerm π12 = π ∧ embedPerm τ12 = τ
          then p (ρL ρ) π12.1 τ12.1 * q (ρR ρ) π12.2 τ12.2 else 0 := fun ρ π τ ↦ by
    simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, E, K, Matrix.of_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π12 _ ↦ Finset.sum_congr rfl fun τ12 _ ↦ ?_
    by_cases h1 : embedPerm π12 = π <;> by_cases h2 : embedPerm τ12 = τ <;> simp [h1, h2]
  have hinner : ∀ ρ : Fin (i + j) → Fin r,
      ∑ π : Equiv.Perm (Fin (i + j)), ∑ τ : Equiv.Perm (Fin (i + j)),
        MvPolynomial.C (M ρ π τ) * ∏ c : Fin (i + j), MvPolynomial.X (ρ (π c), ρ (τ c)) =
      (∑ π₁ : Equiv.Perm (Fin i), ∑ τ₁ : Equiv.Perm (Fin i),
        MvPolynomial.C (p (ρL ρ) π₁ τ₁) *
          ∏ a : Fin i, MvPolynomial.X (ρL ρ (π₁ a), ρL ρ (τ₁ a))) *
      (∑ π₂ : Equiv.Perm (Fin j), ∑ τ₂ : Equiv.Perm (Fin j),
        MvPolynomial.C (q (ρR ρ) π₂ τ₂) *
          ∏ b : Fin j, MvPolynomial.X (ρR ρ (π₂ b), ρR ρ (τ₂ b))) := by
    intro ρ
    let term (π τ : Equiv.Perm (Fin (i + j)))
        (π12 τ12 : Equiv.Perm (Fin i) × Equiv.Perm (Fin j)) :
        MvPolynomial (Fin r × Fin r) ℂ :=
      MvPolynomial.C (if embedPerm π12 = π ∧ embedPerm τ12 = τ
        then p (ρL ρ) π12.1 τ12.1 * q (ρR ρ) π12.2 τ12.2 else 0) *
        ∏ c : Fin (i + j), MvPolynomial.X (ρ (π c), ρ (τ c))
    have hstep :
        ∑ π, ∑ τ, MvPolynomial.C (M ρ π τ) * ∏ c, MvPolynomial.X (ρ (π c), ρ (τ c)) =
        ∑ π12, ∑ τ12, ∑ π, ∑ τ, term π τ π12 τ12 := by
      have h1 : ∑ π, ∑ τ, MvPolynomial.C (M ρ π τ) * ∏ c, MvPolynomial.X (ρ (π c), ρ (τ c)) =
          ∑ π, ∑ τ, ∑ π12, ∑ τ12, term π τ π12 τ12 :=
        Finset.sum_congr rfl fun π _ ↦ Finset.sum_congr rfl fun τ _ ↦ by
          simp only [hM_apply, map_sum, Finset.sum_mul, term]
      rw [h1]
      trans ∑ π, ∑ π12, ∑ τ, ∑ τ12, term π τ π12 τ12
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun π12 _ ↦ ?_
      trans ∑ π, ∑ τ12, ∑ τ, term π τ π12 τ12
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      exact Finset.sum_comm
    have hcollapse : ∀ π12 τ12, ∑ π, ∑ τ, term π τ π12 τ12 =
        (MvPolynomial.C (p (ρL ρ) π12.1 τ12.1) *
          ∏ a : Fin i, MvPolynomial.X (ρL ρ (π12.1 a), ρL ρ (τ12.1 a))) *
        (MvPolynomial.C (q (ρR ρ) π12.2 τ12.2) *
          ∏ b : Fin j, MvPolynomial.X (ρR ρ (π12.2 b), ρR ρ (τ12.2 b))) := fun π12 τ12 ↦ by
      rw [Finset.sum_eq_single (embedPerm π12)]
      · rw [Finset.sum_eq_single (embedPerm τ12)]
        · simp only [term, and_self, ↓reduceIte, map_mul]
          rw [← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type]
          simp only [embedPerm, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
            Sum.map_inl, Sum.map_inr, ρL, ρR]
          ring
        · exact fun τ _ hτ ↦ by simp [term, hτ.symm]
        · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
      · exact fun π _ hπ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [term, hπ.symm]
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
    rw [hstep]
    simp_rw [hcollapse, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun π₁ _ ↦ ?_
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun π₂ _ ↦ (Finset.mul_sum ..).symm
  rw [griffithsTensorPoly_def, griffithsTensorPoly_def, griffithsTensorPoly_def]
  simp_rw [hinner]
  let splitEquiv : (Fin (i + j) → Fin r) ≃ (Fin i → Fin r) × (Fin j → Fin r) :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl (Fin r))).trans
      (Equiv.sumArrowEquivProdArrow (Fin i) (Fin j) (Fin r))
  symm
  calc ∑ ρ : Fin (i + j) → Fin r,
        (∑ π₁, ∑ τ₁, MvPolynomial.C (p (ρL ρ) π₁ τ₁) *
          ∏ a, MvPolynomial.X (ρL ρ (π₁ a), ρL ρ (τ₁ a))) *
        (∑ π₂, ∑ τ₂, MvPolynomial.C (q (ρR ρ) π₂ τ₂) *
          ∏ b, MvPolynomial.X (ρR ρ (π₂ b), ρR ρ (τ₂ b)))
      = ∑ ρ12 : (Fin i → Fin r) × (Fin j → Fin r),
          (∑ π₁, ∑ τ₁, MvPolynomial.C (p ρ12.1 π₁ τ₁) *
            ∏ a, MvPolynomial.X (ρ12.1 (π₁ a), ρ12.1 (τ₁ a))) *
          (∑ π₂, ∑ τ₂, MvPolynomial.C (q ρ12.2 π₂ τ₂) *
            ∏ b, MvPolynomial.X (ρ12.2 (π₂ b), ρ12.2 (τ₂ b))) :=
        Fintype.sum_equiv splitEquiv _ _ fun ρ ↦ by
          have hsp : splitEquiv ρ = (ρL ρ, ρR ρ) := by ext a <;> simp [splitEquiv, ρL, ρR]
          rw [hsp]
    _ = _ := by
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ρ₁ _ ↦ ?_
        dsimp only; rw [Finset.mul_sum]

/-- Spectral outer-product decomposition of a Griffiths positive polynomial:
$p(\rho)_{\pi, \tau} = \sum_k \lambda_{\rho, k} q_{\rho, k, \pi} \overline{q_{\rho, k, \tau}}$
with $\lambda_{\rho, k} \ge 0$. -/
theorem IsGriffithsPositive.exists_sum_outer {r i : ℕ} {P : MvPolynomial (Fin r × Fin r) ℂ}
    (hP : IsGriffithsPositive r i P) :
    ∃ (lam : (Fin i → Fin r) → Equiv.Perm (Fin i) → ℝ)
      (q : (Fin i → Fin r) → Equiv.Perm (Fin i) → Equiv.Perm (Fin i) → ℂ),
      (∀ ρ k, 0 ≤ lam ρ k) ∧
      P = griffithsTensorPoly r i (fun ρ π τ ↦
        ∑ k : Equiv.Perm (Fin i), (lam ρ k : ℂ) * q ρ k π * star (q ρ k τ)) := by
  classical
  rcases hP with ⟨_, p, hp, rfl⟩
  choose lam q hlam hdecomp using fun ρ ↦ posSemidef_eq_sum_outer (hp ρ)
  exact ⟨lam, q, hlam, congrArg (griffithsTensorPoly r i) (by ext ρ π τ; exact hdecomp ρ π τ)⟩

/-- Any polynomial $P \in I_i$ represented by a finite outer-product sum
$p(\rho)_{\pi, \tau} = \sum_{j \in s} \lambda_{\rho, j} q_{\rho, j, \pi}
\overline{q_{\rho, j, \tau}}$ with $\lambda_{\rho, j} \ge 0$ over an arbitrary finite set
`s : Finset J` belongs to the Griffiths positive cone $\Pi_i$. -/
theorem isGriffithsPositive_of_exists_sum_outer {r i : ℕ} {J : Type*} (s : Finset J)
    {P : MvPolynomial (Fin r × Fin r) ℂ} (hP : IsGLInvariantHomogeneousPoly r i P)
    (lam : (Fin i → Fin r) → J → ℝ)
    (q : (Fin i → Fin r) → J → Equiv.Perm (Fin i) → ℂ)
    (hlam : ∀ ρ, ∀ j ∈ s, 0 ≤ lam ρ j)
    (heq : P = griffithsTensorPoly r i (fun ρ ↦ Matrix.of fun π τ ↦
      ∑ j ∈ s, (lam ρ j : ℂ) * q ρ j π * star (q ρ j τ))) :
    IsGriffithsPositive r i P := by
  refine ⟨hP, fun ρ ↦ Matrix.of fun π τ ↦ ∑ j ∈ s, (lam ρ j : ℂ) * q ρ j π * star (q ρ j τ),
    fun ρ ↦ ?_, heq⟩
  dsimp only
  have hmat : (Matrix.of fun π τ ↦ ∑ j ∈ s, (lam ρ j : ℂ) * q ρ j π * star (q ρ j τ)) =
      ∑ j ∈ s, (lam ρ j : ℂ) • Matrix.vecMulVec (q ρ j) (star (q ρ j)) := by
    ext π τ
    simp [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, mul_assoc]
  rw [hmat]
  exact Matrix.posSemidef_sum s fun j hj ↦
    (Matrix.posSemidef_vecMulVec_self_star _).smul (Complex.zero_le_real.mpr (hlam ρ j hj))

/-- Full equivalence between positive-semidefinite Griffiths tensor representations and arbitrary
finite nonnegative outer-product sum representations for $P \in \Pi_i$. -/
theorem isGriffithsPositive_iff_exists_sum_outer {r i : ℕ} {P : MvPolynomial (Fin r × Fin r) ℂ} :
    IsGriffithsPositive r i P ↔
      IsGLInvariantHomogeneousPoly r i P ∧
        ∃ (J : Type) (s : Finset J) (lam : (Fin i → Fin r) → J → ℝ)
          (q : (Fin i → Fin r) → J → Equiv.Perm (Fin i) → ℂ),
          (∀ ρ, ∀ j ∈ s, 0 ≤ lam ρ j) ∧
          P = griffithsTensorPoly r i (fun ρ ↦ Matrix.of fun π τ ↦
            ∑ j ∈ s, (lam ρ j : ℂ) * q ρ j π * star (q ρ j τ)) := by
  refine ⟨fun hP ↦ ⟨hP.1, ?_⟩, fun ⟨hP, _, s, lam, q, hlam, heq⟩ ↦
    isGriffithsPositive_of_exists_sum_outer s hP lam q hlam heq⟩
  obtain ⟨lam, q, hlam, heq⟩ := hP.exists_sum_outer
  exact ⟨Equiv.Perm (Fin i), Finset.univ, lam, q, fun ρ j _ ↦ hlam ρ j, heq⟩

/-- Evaluating a Griffiths positive polynomial at any Hermitian positive semidefinite product
$A A^{\mathsf{H}}$ yields a nonnegative real complex number ($0 \le P(A A^{\mathsf{H}})$ in
`ComplexOrder`). -/
theorem IsGriffithsPositive.eval_mul_conjTranspose_nonneg {r i m : ℕ}
    {P : MvPolynomial (Fin r × Fin r) ℂ} (hP : IsGriffithsPositive r i P)
    (A : Matrix (Fin r) (Fin m) ℂ) :
    0 ≤ MvPolynomial.aeval (Function.uncurry (A * Aᴴ)) P := by
  classical
  rcases hP with ⟨_, p, hp, rfl⟩
  rw [griffithsTensorPoly_def, map_sum]
  refine Finset.sum_nonneg fun ρ _ ↦ ?_
  rw [map_sum]
  simp_rw [map_sum, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
    map_prod, MvPolynomial.aeval_X, Function.uncurry, Matrix.mul_apply, Matrix.conjTranspose_apply]
  let f (π τ : Equiv.Perm (Fin i)) (κ : Fin i → Fin m) : ℂ :=
    p ρ π τ * ((∏ a : Fin i, A (ρ (π a)) (κ a)) * star (∏ a : Fin i, A (ρ (τ a)) (κ a)))
  have hswap :
      ∑ π, ∑ τ, p ρ π τ * ∏ a, ∑ k, A (ρ (π a)) k * star (A (ρ (τ a)) k) =
      ∑ κ, ∑ π, ∑ τ, f π τ κ := by
    have h1 : ∑ π, ∑ τ, p ρ π τ * ∏ a, ∑ k, A (ρ (π a)) k * star (A (ρ (τ a)) k) =
        ∑ π, ∑ τ, ∑ κ, f π τ κ :=
      Finset.sum_congr rfl fun π _ ↦ Finset.sum_congr rfl fun τ _ ↦ by
        rw [Fintype.prod_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun κ _ ↦ by rw [Finset.prod_mul_distrib, ← star_prod]
    rw [h1]
    trans ∑ π, ∑ κ, ∑ τ, f π τ κ
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_nonneg fun κ _ ↦ ?_
  let v : Equiv.Perm (Fin i) → ℂ := fun τ ↦ star (∏ a : Fin i, A (ρ (τ a)) (κ a))
  have hquad : ∑ π, ∑ τ, f π τ κ = star v ⬝ᵥ ((p ρ) *ᵥ v) := by
    simp only [f, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, v, star_star]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hquad]
  exact (hp ρ).dotProduct_mulVec_nonneg v

end GriffithsCone

/-! ### 5. Cycle-Trace Polynomials, Schur Polynomials, and Fulton--Lazarsfeld Positivity -/

section FultonLazarsfeld

/-- The cycle-trace matrix polynomial attached to $\sigma \in \mathfrak{S}_i$:
$\sum_{\rho : \mathrm{Fin}\, i \to \mathrm{Fin}\, r}
\prod_{a=0}^{i-1} X_{\rho(\sigma(a)), \rho(a)}$. -/
noncomputable def cycleTracePoly (r : ℕ) {i : ℕ} (σ : Equiv.Perm (Fin i)) :
    MvPolynomial (Fin r × Fin r) ℂ :=
  ∑ ρ : Fin i → Fin r, ∏ a : Fin i, MvPolynomial.X (ρ (σ a), ρ a)

/-- Definitional unfolding of `cycleTracePoly`. -/
theorem cycleTracePoly_def (r : ℕ) {i : ℕ} (σ : Equiv.Perm (Fin i)) :
    cycleTracePoly r σ = ∑ ρ : Fin i → Fin r, ∏ a : Fin i, MvPolynomial.X (ρ (σ a), ρ a) := rfl

/-- Every cycle-trace polynomial is homogeneous of degree $i$. -/
theorem isHomogeneous_cycleTracePoly (r : ℕ) {i : ℕ} (σ : Equiv.Perm (Fin i)) :
    (cycleTracePoly r σ).IsHomogeneous i := by
  rw [cycleTracePoly_def]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun ρ _ ↦ ?_
  convert MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (Fin i))
    (fun a ↦ (MvPolynomial.X (ρ (σ a), ρ a) : MvPolynomial (Fin r × Fin r) ℂ))
    (fun _ ↦ 1) (fun a _ ↦ MvPolynomial.isHomogeneous_X ℂ _) using 1
  simp

/-- Every cycle-trace polynomial is $\mathrm{GL}_r(\mathbb{C})$-conjugation invariant. -/
theorem isGLConjInvariant_cycleTracePoly (r : ℕ) {i : ℕ} (σ : Equiv.Perm (Fin i)) :
    IsGLConjInvariant r (cycleTracePoly r σ) := by
  classical
  intro g A
  set B : Matrix (Fin r) (Fin r) ℂ := (g : Matrix (Fin r) (Fin r) ℂ)
  set Binv : Matrix (Fin r) (Fin r) ℂ :=
    ((g⁻¹ : Matrix.GeneralLinearGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)
  have hBB : Binv * B = 1 := Units.inv_mul g
  rw [cycleTracePoly_def, map_sum, map_sum]
  simp_rw [map_prod, MvPolynomial.aeval_X, Function.uncurry]
  have hexpand : ∀ ρ : Fin i → Fin r,
      ∏ a : Fin i, (B * A * Binv) (ρ (σ a)) (ρ a) =
        ∑ uv : Fin i → Fin r × Fin r,
          (∏ a : Fin i, A (uv a).1 (uv a).2) *
          (∏ a : Fin i, (Binv (uv a).2 (ρ a) * B (ρ a) (uv (σ⁻¹ a)).1)) := fun ρ ↦ by
    have hentry : ∀ a : Fin i,
        (B * A * Binv) (ρ (σ a)) (ρ a) =
          ∑ x : Fin r × Fin r, B (ρ (σ a)) x.1 * A x.1 x.2 * Binv x.2 (ρ a) := fun a ↦ by
      simp only [Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
    simp_rw [hentry, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun uv _ ↦ ?_
    simp_rw [Finset.prod_mul_distrib]
    have hBshift : ∏ a : Fin i, B (ρ (σ a)) (uv a).1 = ∏ a : Fin i, B (ρ a) (uv (σ⁻¹ a)).1 :=
      (Equiv.prod_comp σ⁻¹ (fun a ↦ B (ρ (σ a)) (uv a).1)).symm.trans
        (Finset.prod_congr rfl fun a _ ↦ by simp)
    rw [hBshift]; ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hinner : ∀ uv : Fin i → Fin r × Fin r,
      ∑ ρ : Fin i → Fin r,
        (∏ a : Fin i, A (uv a).1 (uv a).2) *
        (∏ a : Fin i, (Binv (uv a).2 (ρ a) * B (ρ a) (uv (σ⁻¹ a)).1)) =
      if (fun a ↦ (uv a).2) = (fun a ↦ (uv (σ⁻¹ a)).1)
      then ∏ a : Fin i, A (uv a).1 (uv a).2 else 0 := fun uv ↦ by
    rw [← Finset.mul_sum,
      (Fintype.prod_sum fun a k ↦ Binv (uv a).2 k * B k (uv (σ⁻¹ a)).1).symm]
    have hmul : ∀ a : Fin i,
        ∑ k : Fin r, Binv (uv a).2 k * B k (uv (σ⁻¹ a)).1 =
          if (uv a).2 = (uv (σ⁻¹ a)).1 then 1 else 0 := fun a ↦ by
      simpa [Matrix.mul_apply, Matrix.one_apply] using
        congrFun (congrFun hBB (uv a).2) (uv (σ⁻¹ a)).1
    simp_rw [hmul]
    by_cases heq : (fun a ↦ (uv a).2) = (fun a ↦ (uv (σ⁻¹ a)).1)
    · rw [ite_eq_left heq]
      have h1 : (∏ a : Fin i, if (uv a).2 = (uv (σ⁻¹ a)).1 then (1 : ℂ) else 0) = 1 :=
        Finset.prod_eq_one fun a _ ↦ ite_eq_left (congrFun heq a)
      rw [h1, mul_one]
    · rw [ite_eq_right heq]
      have hex : ∃ a : Fin i, (uv a).2 ≠ (uv (σ⁻¹ a)).1 := by
        by_contra hall; push Not at hall; exact heq (funext hall)
      obtain ⟨a₀, ha₀⟩ := hex
      have h0 : (∏ a : Fin i, if (uv a).2 = (uv (σ⁻¹ a)).1 then (1 : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ a₀) (ite_eq_right ha₀)
      rw [h0, mul_zero]
  simp_rw [hinner]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun uv a ↦ (uv a).1) (fun u a ↦ (u a, u (σ⁻¹ a)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    (fun uv huv ↦ funext fun a ↦ Prod.ext rfl (congrFun (Finset.mem_filter.mp huv).2 a).symm)
    (fun _ _ ↦ rfl)
    (fun uv huv ↦ ?_)
  have hrewrite : ∏ a : Fin i, A (uv a).1 (uv a).2 =
      ∏ a : Fin i, A (uv a).1 (uv (σ⁻¹ a)).1 :=
    Finset.prod_congr rfl fun a _ ↦ by rw [congrFun (Finset.mem_filter.mp huv).2 a]
  rw [hrewrite]
  exact (Equiv.prod_comp σ (fun a ↦ A (uv a).1 (uv (σ⁻¹ a)).1)).symm.trans
    (Finset.prod_congr rfl fun a _ ↦ by simp)

/-- Evaluating `cycleTracePoly r σ` on a diagonal matrix gives the power-sum symmetric polynomial
$p_{\rho(\sigma)}$ evaluated on the diagonal entries. -/
theorem aeval_diagonal_cycleTracePoly (r : ℕ) {i : ℕ} (σ : Equiv.Perm (Fin i)) (d : Fin r → ℂ) :
    MvPolynomial.aeval (Function.uncurry (Matrix.diagonal d)) (cycleTracePoly r σ) =
      MvPolynomial.eval d (MvPolynomial.psumPart (Fin r) ℂ σ.partition) := by
  classical
  rw [cycleTracePoly_def, psumPart_partition_eq_sum_prod_X, map_sum, map_sum]
  simp_rw [map_prod, MvPolynomial.aeval_X, MvPolynomial.eval_X, Function.uncurry]
  have hterm : ∀ ρ : Fin i → Fin r,
      ∏ a : Fin i, Matrix.diagonal d (ρ (σ a)) (ρ a) =
        if ρ ∘ σ = ρ then ∏ a : Fin i, d (ρ a) else 0 := fun ρ ↦ by
    by_cases hρ : ρ ∘ σ = ρ
    · rw [ite_eq_left hρ]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      have ha : ρ (σ a) = ρ a := congrFun hρ a
      rw [ha, Matrix.diagonal_apply_eq]
    · rw [ite_eq_right hρ]
      have hex : ∃ a : Fin i, ρ (σ a) ≠ ρ a := by
        by_contra hall; push Not at hall; exact hρ (funext hall)
      obtain ⟨a₀, ha₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ a₀) (Matrix.diagonal_apply_ne d ha₀)
  simp_rw [hterm, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext ρ; simp) fun _ _ ↦ rfl

/-- The Griffiths tensor attached to a partition $\mu \vdash i$:
$$p^\mu(\rho)_{\pi, \tau} = \frac{f^\mu}{(i!)^2} \chi^\mu(\pi) \chi^\mu(\tau).$$ -/
noncomputable def schurGriffithsTensor (r : ℕ) {i : ℕ} (μ : i.Partition) :
    (Fin i → Fin r) → Matrix (Equiv.Perm (Fin i)) (Equiv.Perm (Fin i)) ℂ :=
  fun _ π τ ↦
    (((Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℝ) / ((i.factorial : ℝ) ^ 2) : ℝ) : ℂ) *
      (spechtChar μ π : ℂ) * (spechtChar μ τ : ℂ)

/-- Definitional unfolding of `schurGriffithsTensor`. -/
theorem schurGriffithsTensor_def (r : ℕ) {i : ℕ} (μ : i.Partition) (ρ : Fin i → Fin r)
    (π τ : Equiv.Perm (Fin i)) :
    schurGriffithsTensor r μ ρ π τ =
      (((Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℝ) / ((i.factorial : ℝ) ^ 2) : ℝ) : ℂ) *
        (spechtChar μ π : ℂ) * (spechtChar μ τ : ℂ) := rfl

/-- For every $\rho : \mathrm{Fin}\, i \to \mathrm{Fin}\, r$, the matrix
`schurGriffithsTensor r μ ρ` is positive semidefinite. -/
theorem posSemidef_schurGriffithsTensor (r : ℕ) {i : ℕ} (μ : i.Partition)
    (ρ : Fin i → Fin r) :
    (schurGriffithsTensor r μ ρ).PosSemidef := by
  let c : ℝ := (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℝ) / ((i.factorial : ℝ) ^ 2)
  let v : Equiv.Perm (Fin i) → ℂ := fun π ↦ (spechtChar μ π : ℂ)
  have hmat : schurGriffithsTensor r μ ρ = (c : ℂ) • Matrix.vecMulVec v (star v) := by
    ext π τ
    simp only [schurGriffithsTensor_def, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, smul_eq_mul, v, c, star_intCast, mul_assoc]
  rw [hmat]
  exact (Matrix.posSemidef_vecMulVec_self_star v).smul (Complex.zero_le_real.mpr (by positivity))

/-- Contracting `schurGriffithsTensor r μ` simplifies via the Specht character convolution
identity to $(i!)^{-1} \sum_{\sigma} \chi^\mu(\sigma)\, \mathrm{cycleTracePoly}\, r\, \sigma$. -/
theorem griffithsTensorPoly_schurGriffithsTensor (r : ℕ) {i : ℕ} (μ : i.Partition) :
    griffithsTensorPoly r i (schurGriffithsTensor r μ) =
      (i.factorial : ℂ)⁻¹ •
        ∑ σ : Equiv.Perm (Fin i), (spechtChar μ σ : ℂ) • cycleTracePoly r σ := by
  classical
  set c : ℂ :=
    (((Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℝ) / ((i.factorial : ℝ) ^ 2) : ℝ) : ℂ)
  have hreidx : ∀ ρ : Fin i → Fin r,
      ∑ π : Equiv.Perm (Fin i), ∑ τ : Equiv.Perm (Fin i),
        MvPolynomial.C (c * (spechtChar μ π : ℂ) * (spechtChar μ τ : ℂ)) *
          ∏ a : Fin i, MvPolynomial.X (ρ (π a), ρ (τ a)) =
      ∑ σ : Equiv.Perm (Fin i),
        MvPolynomial.C (c * ∑ τ : Equiv.Perm (Fin i),
            (spechtChar μ (σ * τ) : ℂ) * (spechtChar μ τ : ℂ)) *
          ∏ a : Fin i, MvPolynomial.X (ρ (σ a), ρ a) := fun ρ ↦ by
    rw [Finset.sum_comm]
    have hshift : ∀ τ : Equiv.Perm (Fin i),
        ∑ π : Equiv.Perm (Fin i),
          MvPolynomial.C (c * (spechtChar μ π : ℂ) * (spechtChar μ τ : ℂ)) *
            ∏ a : Fin i, MvPolynomial.X (ρ (π a), ρ (τ a)) =
        ∑ σ : Equiv.Perm (Fin i),
          MvPolynomial.C (c * ((spechtChar μ (σ * τ) : ℂ) * (spechtChar μ τ : ℂ))) *
            ∏ a : Fin i, MvPolynomial.X (ρ (σ a), ρ a) := fun τ ↦ by
      refine (Equiv.sum_comp (Equiv.mulRight τ)
        (fun π ↦ MvPolynomial.C (c * (spechtChar μ π : ℂ) * (spechtChar μ τ : ℂ)) *
          ∏ a : Fin i, MvPolynomial.X (ρ (π a), ρ (τ a)))).symm.trans ?_
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp only [Equiv.coe_mulRight, mul_assoc]
      congr 1
      exact (Equiv.prod_comp τ⁻¹
        (fun a ↦ MvPolynomial.X (ρ ((σ * τ) a), ρ (τ a)))).symm.trans
        (Finset.prod_congr rfl fun a _ ↦ by simp [Equiv.Perm.mul_apply])
    simp_rw [hshift]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [Finset.mul_sum, map_sum, Finset.sum_mul]
  rw [griffithsTensorPoly_def]
  simp_rw [schurGriffithsTensor_def]
  change ∑ ρ : Fin i → Fin r, ∑ π : Equiv.Perm (Fin i), ∑ τ : Equiv.Perm (Fin i),
      MvPolynomial.C (c * (spechtChar μ π : ℂ) * (spechtChar μ τ : ℂ)) *
        ∏ a : Fin i, MvPolynomial.X (ρ (π a), ρ (τ a)) = _
  simp_rw [hreidx]
  rw [Finset.sum_comm]
  have hf_ne : (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (finrank_spechtModule_pos μ).ne'
  have hi_ne : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos i).ne'
  have hcoeff : ∀ σ : Equiv.Perm (Fin i),
      c * ∑ τ : Equiv.Perm (Fin i), (spechtChar μ (σ * τ) : ℂ) * (spechtChar μ τ : ℂ) =
        (i.factorial : ℂ)⁻¹ * (spechtChar μ σ : ℂ) := fun σ ↦ by
    rw [sum_spechtChar_mul_spechtChar_right μ σ,
      show c = (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ) / ((i.factorial : ℂ) ^ 2) by
        simp [c]]
    field_simp [hf_ne, hi_ne]
  simp_rw [hcoeff, ← Finset.mul_sum, ← cycleTracePoly_def, map_mul,
    MvPolynomial.smul_eq_C_mul, Finset.mul_sum, mul_assoc]

/-- The universal dual Jacobi--Trudi Schur matrix polynomial $S_\mu(c_1(X), \dots, c_r(X))$
in `MvPolynomial (Fin r × Fin r) ℂ`. -/
noncomputable def univDualJacobiTrudiSchur (r : ℕ) {i : ℕ} (μ : i.Partition) :
    MvPolynomial (Fin r × Fin r) ℂ :=
  (Matrix.of fun a b : Fin i ↦
    univMatrixChernCoeffInt r
      (((YoungDiagram.ofPartition μ).colLen a : ℤ) - (a : ℕ) + (b : ℕ))).det

/-- Definitional unfolding of `univDualJacobiTrudiSchur`. -/
theorem univDualJacobiTrudiSchur_def (r : ℕ) {i : ℕ} (μ : i.Partition) :
    univDualJacobiTrudiSchur r μ =
      (Matrix.of fun a b : Fin i ↦
        univMatrixChernCoeffInt r
          (((YoungDiagram.ofPartition μ).colLen a : ℤ) - (a : ℕ) + (b : ℕ))).det := rfl

/-- Every universal dual Jacobi--Trudi Schur polynomial is
$\mathrm{GL}_r(\mathbb{C})$-conjugation invariant. -/
theorem isGLConjInvariant_univDualJacobiTrudiSchur (r : ℕ) {i : ℕ} (μ : i.Partition) :
    IsGLConjInvariant r (univDualJacobiTrudiSchur r μ) := by
  rw [univDualJacobiTrudiSchur_def, Matrix.det_apply]
  refine isGLConjInvariant_sum _ _ fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul,
    show ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin r × Fin r) ℂ) =
      MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ) by simp]
  exact (isGLConjInvariant_C r _).mul
    (isGLConjInvariant_prod _ _ fun a _ ↦ isGLConjInvariant_univMatrixChernCoeffInt r _)

/-- Evaluating `univDualJacobiTrudiSchur r μ` on a diagonal matrix gives the Schur polynomial
$s_\mu(d_1, \dots, d_r)$. -/
theorem aeval_diagonal_univDualJacobiTrudiSchur (r : ℕ) {i : ℕ} (μ : i.Partition)
    (d : Fin r → ℂ) :
    MvPolynomial.aeval (Function.uncurry (Matrix.diagonal d)) (univDualJacobiTrudiSchur r μ) =
      MvPolynomial.eval d (schurPoly (Fin r) ℂ μ) := by
  have hrow : (YoungDiagram.ofPartition μ).rowLen 0 ≤ i := by
    have hsub : (Finset.range ((YoungDiagram.ofPartition μ).rowLen 0)).image (fun j ↦ (0, j)) ⊆
        (YoungDiagram.ofPartition μ).cells := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      exact (YoungDiagram.mem_iff_lt_rowLen).mpr (Finset.mem_range.mp hj)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h), Finset.card_range]
      at hcard
    change (YoungDiagram.ofPartition μ).rowLen 0 ≤ (YoungDiagram.ofPartition μ).card at hcard
    rwa [YoungDiagram.card_ofPartition μ] at hcard
  rw [Nat.Partition.schurPoly_eq_det_esymmInt μ hrow, univDualJacobiTrudiSchur_def]
  have h1 := RingHom.map_det (MvPolynomial.aeval (Function.uncurry (Matrix.diagonal d))).toRingHom
    (Matrix.of fun a b : Fin i ↦
      univMatrixChernCoeffInt r (((YoungDiagram.ofPartition μ).colLen a : ℤ) - (a : ℕ) + (b : ℕ)))
  have h2 := RingHom.map_det (MvPolynomial.eval d : MvPolynomial (Fin r) ℂ →+* ℂ)
    (Matrix.of fun a b : Fin i ↦
      esymmInt (Fin r) ℂ (((YoungDiagram.ofPartition μ).colLen a : ℤ) - (a : ℕ) + (b : ℕ)))
  change (MvPolynomial.aeval (Function.uncurry (Matrix.diagonal d))).toRingHom _ = _
  rw [h1, h2]
  congr 1; ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, aeval_univMatrixChernCoeffInt, matrixChernCoeffInt_diagonal]

/-- **Exact Fulton--Lazarsfeld identity**: every universal dual Jacobi--Trudi Schur polynomial
equals the Griffiths tensor contraction of `schurGriffithsTensor r μ` in
`MvPolynomial (Fin r × Fin r) ℂ`. -/
theorem univDualJacobiTrudiSchur_eq_griffithsTensorPoly (r : ℕ) {i : ℕ} (μ : i.Partition) :
    univDualJacobiTrudiSchur r μ = griffithsTensorPoly r i (schurGriffithsTensor r μ) := by
  have hRinv : IsGLConjInvariant r (griffithsTensorPoly r i (schurGriffithsTensor r μ)) := by
    rw [griffithsTensorPoly_schurGriffithsTensor]
    exact (isGLConjInvariant_sum _ _ fun σ _ ↦ (isGLConjInvariant_cycleTracePoly r σ).smul _).smul _
  refine eq_of_isGLConjInvariant_of_eq_diagonal
    (isGLConjInvariant_univDualJacobiTrudiSchur r μ) hRinv fun d ↦ ?_
  rw [aeval_diagonal_univDualJacobiTrudiSchur, griffithsTensorPoly_schurGriffithsTensor,
    map_smul, map_sum]
  simp_rw [map_smul, aeval_diagonal_cycleTracePoly]
  have hfrob := congrArg (MvPolynomial.eval (fun a ↦ (d a : ℂ)))
    (sum_spechtChar_smul_psumPart (σ := Fin r) ℂ μ)
  rw [map_sum] at hfrob
  simp only [zsmul_eq_mul, nsmul_eq_mul, smul_eq_mul, map_mul, map_intCast, map_natCast] at hfrob ⊢
  rw [hfrob, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_pos i).ne'), one_mul]

/-- **Fulton--Lazarsfeld theorem (Griffiths positivity of Schur polynomials)**:
for every rank $r$, degree $i$, and partition $\mu \vdash i$, the universal Schur matrix
polynomial $S_\mu(c_1, \dots, c_r)$ belongs to the Griffiths positive cone $\Pi_i$. -/
theorem isGriffithsPositive_univDualJacobiTrudiSchur (r : ℕ) {i : ℕ} (μ : i.Partition) :
    IsGriffithsPositive r i (univDualJacobiTrudiSchur r μ) := by
  have heq := univDualJacobiTrudiSchur_eq_griffithsTensorPoly r μ
  exact ⟨⟨by rw [isHomogeneousMatrixPoly_iff, heq]; exact isHomogeneous_griffithsTensorPoly r i _,
    isGLConjInvariant_univDualJacobiTrudiSchur r μ⟩,
    schurGriffithsTensor r μ, posSemidef_schurGriffithsTensor r μ, heq⟩

/-- Every nonnegative real linear combination of universal Schur matrix polynomials of degree $i$
lies in the Griffiths positive cone $\Pi_i$. -/
theorem isGriffithsPositive_sum_univDualJacobiTrudiSchur (r i : ℕ)
    (a : i.Partition → ℝ) (ha : ∀ μ, 0 ≤ a μ) :
    IsGriffithsPositive r i
      (∑ μ : i.Partition, (a μ : ℂ) • univDualJacobiTrudiSchur r μ) :=
  IsGriffithsPositive.sum Finset.univ _ fun μ _ ↦
    (isGriffithsPositive_univDualJacobiTrudiSchur r μ).smul_nonneg (ha μ)

end FultonLazarsfeld

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness: the first Chern polynomial $c_1(X) = \mathrm{tr}(X)$ is Griffiths
positive for every rank $r$. -/
theorem isGriffithsPositive_univMatrixChernCoeff_one (r : ℕ) :
    IsGriffithsPositive r 1 (univMatrixChernCoeff r 1) := by
  by_cases hr : 1 ≤ r
  · refine ⟨isGLInvariantHomogeneousPoly_univMatrixChernCoeff r 1,
      fun _ ↦ (1 : Matrix (Equiv.Perm (Fin 1)) (Equiv.Perm (Fin 1)) ℂ),
      fun _ ↦ Matrix.PosSemidef.one, ?_⟩
    rw [univMatrixChernCoeff_one hr, griffithsTensorPoly_def]
    have hperm : ∀ ρ : Fin 1 → Fin r,
        ∑ π : Equiv.Perm (Fin 1), ∑ τ : Equiv.Perm (Fin 1),
          MvPolynomial.C ((1 : Matrix (Equiv.Perm (Fin 1)) (Equiv.Perm (Fin 1)) ℂ) π τ) *
            ∏ a : Fin 1, MvPolynomial.X (ρ (π a), ρ (τ a)) =
        MvPolynomial.X (ρ 0, ρ 0) := fun ρ ↦ by
      rw [Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin 1)),
        Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin 1))]
      simp
    simp_rw [hperm]
    exact (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin r)) _ _ fun _ ↦ rfl).symm
  · have hr0 : r = 0 := by omega
    subst hr0
    rw [univMatrixChernCoeff_of_gt (by decide : 0 < 1)]
    exact isGriffithsPositive_zero 0 1

/-- Sharpness witness: for every $r \ge 1$, $-c_1(X) = -\mathrm{tr}(X)$ lies in $I_1$ but is not
Griffiths positive ($\Pi_1 \subsetneq I_1$). -/
theorem not_isGriffithsPositive_neg_univMatrixChernCoeff_one {r : ℕ} (hr : 1 ≤ r) :
    ¬ IsGriffithsPositive r 1 (-univMatrixChernCoeff r 1) := by
  intro hpos
  have hge := hpos.eval_mul_conjTranspose_nonneg (1 : Matrix (Fin r) (Fin r) ℂ)
  rw [Matrix.conjTranspose_one, Matrix.mul_one, map_neg, aeval_univMatrixChernCoeff,
    matrixChernCoeff_one hr, Matrix.trace_one, Fintype.card_fin] at hge
  have hre : (0 : ℝ) ≤ (-(r : ℂ)).re := (Complex.nonneg_iff.mp hge).1
  simp only [Complex.neg_re, Complex.natCast_re] at hre
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  linarith

end Witnesses

end TauCeti
