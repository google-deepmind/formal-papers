module

public import PaperLib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Geometry.RealAlgebraic.SignDetermination.Moments
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power
public import TauCeti.LinearAlgebra.Matrix.Signature

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Symmetric Matrix Signatures, Descartes Variations, and BKR Sign Counting

This module develops polynomial functional calculus on real symmetric (`Matrix.IsHermitian` over
`ℝ`) matrices, ascending eigenvalue enumerations and half-open monotone interval counting, spectral
inertia and Descartes sign-variation formulas for `Matrix.signature`, and the Kronecker-power
Ben-Or–Kozen–Reif (BKR) sign-determination bridge connecting `TauCeti.SignDetermination`
(`signMatrix`, `signInverse`, `fullMatrix`, `fullInverse`, and `Function.occCount`) to spectral
signatures of polynomial families on real symmetric matrices.

## Main declarations

* **Polynomial functional calculus on real symmetric matrices**:
  `Matrix.IsHermitian.isHermitian_aeval`, `Matrix.IsHermitian.aeval_eq_conjStarAlgAut_diagonal`,
  `Matrix.IsHermitian.charpoly_aeval`, `Matrix.IsHermitian.splits_charpoly_aeval`,
  `Matrix.IsHermitian.roots_charpoly_aeval`.
* **Ascending eigenvalues and monotone interval counting**:
  `Matrix.IsHermitian.ascEigenvalues`, `Matrix.IsHermitian.ascEigenvalues_def`,
  `Matrix.IsHermitian.ascEigenvalues_apply`, `Matrix.IsHermitian.ascEigenvalues_mono`,
  `Matrix.IsHermitian.ascEigenvaluesFin`, `Matrix.IsHermitian.ascEigenvaluesFin_def`,
  `Matrix.IsHermitian.ascEigenvaluesFin_apply`, `Matrix.IsHermitian.ascEigenvaluesFin_mono`,
  `Matrix.IsHermitian.charpoly_eq_prod_ascEigenvaluesFin`,
  `Matrix.IsHermitian.roots_charpoly_eq_ascEigenvaluesFin`,
  `Matrix.IsHermitian.roots_charpoly_aeval_eq_ascEigenvaluesFin`,
  `Matrix.IsHermitian.roots_charpoly_countP_eq_card_filter_ascEigenvaluesFin`,
  `Matrix.monotoneCell`, `Matrix.monotoneCell_def`, `Matrix.mem_monotoneCell_iff`,
  `Matrix.card_filter_gt_eq_iff_mem_monotoneCell`.
* **Spectral inertia, signature, and Descartes sign-variation formulas**:
  `Matrix.IsHermitian.signature_eq_sum_sign_eigenvalues`,
  `Matrix.IsHermitian.signature_eq_sum_sign_ascEigenvaluesFin`,
  `Matrix.IsHermitian.signature_eq_roots_countP_sub`,
  `Matrix.IsHermitian.signature_aeval_eq_sum_sign_eigenvalues`,
  `Matrix.IsHermitian.signature_aeval_eq_sum_sign_ascEigenvaluesFin`,
  `Matrix.IsHermitian.signature_aeval_eq_card_sub_card`,
  `Matrix.IsHermitian.signature_eq_signVariations_charpoly`,
  `Matrix.IsHermitian.signature_eq_signVariations_charpoly_fin`.
* **Kronecker-power BKR sign determination for symmetric matrix polynomial families**:
  `TauCeti.SignDetermination.signMatrix_apply_sign`,
  `TauCeti.SignDetermination.fullMatrix_eq_kroneckerPower_signMatrix`,
  `TauCeti.SignDetermination.fullInverse_eq_kroneckerPower_signInverse`,
  `Matrix.IsHermitian.sum_prod_sign_eval_eigenvalues_int`,
  `Matrix.IsHermitian.sum_prod_sign_eval_eigenvalues_rat`,
  `Matrix.IsHermitian.sum_prod_sign_eval_ascEigenvaluesFin_int`,
  `Matrix.IsHermitian.sum_prod_sign_eval_ascEigenvaluesFin_rat`,
  `Matrix.IsHermitian.fullMatrix_mulVec_occCount_eigenvalues`,
  `Matrix.IsHermitian.fullInverse_mulVec_signature_eigenvalues`,
  `Matrix.IsHermitian.fullMatrix_mulVec_occCount_ascEigenvaluesFin`,
  `Matrix.IsHermitian.fullInverse_mulVec_signature_ascEigenvaluesFin`.
* **Concrete nontrivial witnesses and sharpness**:
  `Matrix.symmSigWitnessFinThree`, `Matrix.symmSigWitnessFinThree_def`,
  `Matrix.isHermitian_symmSigWitnessFinThree`,
  `Matrix.symmSigWitnessFinThree_descartes_and_aeval`,
  `Matrix.symmSigWitnessFinThree_bkr_fin_two`,
  `Matrix.skewWitnessFinTwo`, `Matrix.skewWitnessFinTwo_def`,
  `Matrix.skewWitnessFinTwo_signature_ne_signVariations`.

## References

* Hoon Hong, Daniel Profili, J. Rafael Sendra, *Conditions for eigenvalue configurations of two
  real symmetric matrices (signature approach)*, arXiv:2401.00866 (2024) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Polynomial SignType
open scoped Matrix Polynomial

namespace Matrix

/-! ### 1. Polynomial Functional Calculus on Real Symmetric Matrices -/

section FunctionalCalculus

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma aeval_diagonal_real (d : n → ℝ) (p : ℝ[X]) :
    Polynomial.aeval (diagonal d) p = diagonal (fun i ↦ p.eval (d i)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  | monomial k r =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
      diagonal_pow]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]

/-- Orthogonal diagonalization conjugation identity for a polynomial `p : ℝ[X]` evaluated at a real
symmetric matrix `A`: `p(A) = U * diagonal (p ∘ λ) * U^*` via `Unitary.conjStarAlgAut`. -/
theorem IsHermitian.aeval_eq_conjStarAlgAut_diagonal {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (p : ℝ[X]) :
    Polynomial.aeval A p =
      Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hA.eigenvectorUnitary
        (diagonal fun i ↦ p.eval (hA.eigenvalues i)) := by
  let φ : Matrix n n ℝ →ₐ[ℝ] Matrix n n ℝ :=
    (Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hA.eigenvectorUnitary).toAlgEquiv.toAlgHom
  have hspec : A = φ (diagonal hA.eigenvalues) := by
    simpa [φ, Function.comp_def] using hA.spectral_theorem
  conv_lhs => rw [hspec]
  rw [Polynomial.aeval_algHom_apply φ, aeval_diagonal_real]
  rfl

/-- Evaluating any real polynomial `p : ℝ[X]` at a real symmetric (`IsHermitian`) matrix `A`
produces a real symmetric matrix. -/
theorem IsHermitian.isHermitian_aeval {A : Matrix n n ℝ} (hA : A.IsHermitian) (p : ℝ[X]) :
    (Polynomial.aeval A p).IsHermitian := by
  rw [hA.aeval_eq_conjStarAlgAut_diagonal p, Unitary.conjStarAlgAut_apply,
    Matrix.star_eq_conjTranspose]
  exact isHermitian_mul_mul_conjTranspose _
    (isHermitian_diagonal_of_self_adjoint _ (by ext i; simp))

/-- The characteristic polynomial of `Polynomial.aeval A p` for a real symmetric matrix `A` factors
into linear terms `∏ i, (X - C (p.eval (hA.eigenvalues i)))`. -/
theorem IsHermitian.charpoly_aeval {A : Matrix n n ℝ} (hA : A.IsHermitian) (p : ℝ[X]) :
    (Polynomial.aeval A p).charpoly = ∏ i, (X - C (p.eval (hA.eigenvalues i))) := by
  rw [hA.aeval_eq_conjStarAlgAut_diagonal p, Unitary.conjStarAlgAut_apply,
    charpoly_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul,
    charpoly_diagonal]

/-- For a real symmetric matrix `A` and `p : ℝ[X]`, the characteristic polynomial of
`Polynomial.aeval A p` splits completely over `ℝ`. -/
theorem IsHermitian.splits_charpoly_aeval {A : Matrix n n ℝ} (hA : A.IsHermitian) (p : ℝ[X]) :
    (Polynomial.aeval A p).charpoly.Splits := by
  rw [hA.charpoly_aeval p]
  exact Splits.prod fun _ _ ↦ Splits.X_sub_C _

/-- The root multiset of the characteristic polynomial of `Polynomial.aeval A p` is the multiset
image of `hA.eigenvalues` under `p.eval`. -/
theorem IsHermitian.roots_charpoly_aeval {A : Matrix n n ℝ} (hA : A.IsHermitian) (p : ℝ[X]) :
    (Polynomial.aeval A p).charpoly.roots =
      (Finset.univ.val.map hA.eigenvalues).map p.eval := by
  rw [hA.charpoly_aeval p, Polynomial.roots_prod]
  · simp [Multiset.map_map]
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

end FunctionalCalculus

/-! ### 2. Ascending Eigenvalues and Monotone Interval Counting -/

namespace IsHermitian

section AscEigenvalues

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Nondecreasing enumeration of the eigenvalues of a real symmetric matrix `A : Matrix n n ℝ`,
indexed by `Fin (Fintype.card n)` and obtained by reversing `Matrix.IsHermitian.eigenvalues₀`. -/
noncomputable def ascEigenvalues {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    Fin (Fintype.card n) → ℝ :=
  hA.eigenvalues₀ ∘ Fin.revPerm

/-- Definitional equality for `Matrix.IsHermitian.ascEigenvalues`. -/
theorem ascEigenvalues_def {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    hA.ascEigenvalues = hA.eigenvalues₀ ∘ Fin.revPerm :=
  rfl

@[simp, grind =]
theorem ascEigenvalues_apply {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (i : Fin (Fintype.card n)) :
    hA.ascEigenvalues i = hA.eigenvalues₀ i.rev :=
  rfl

/-- The ascending eigenvalue enumeration `hA.ascEigenvalues` is monotone. -/
theorem ascEigenvalues_mono {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    Monotone hA.ascEigenvalues :=
  fun _ _ hij ↦ hA.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

end AscEigenvalues

section AscEigenvaluesFin

variable {m : ℕ}

/-- Direct `Fin m`-indexed nondecreasing eigenvalue enumeration of a real symmetric matrix
`A : Matrix (Fin m) (Fin m) ℝ`. -/
noncomputable def ascEigenvaluesFin {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) :
    Fin m → ℝ :=
  fun i ↦ hA.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i.rev)

/-- Definitional equality for `Matrix.IsHermitian.ascEigenvaluesFin`. -/
theorem ascEigenvaluesFin_def {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) :
    hA.ascEigenvaluesFin = fun i ↦ hA.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i.rev) :=
  rfl

@[simp, grind =]
theorem ascEigenvaluesFin_apply {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) (i : Fin m) :
    hA.ascEigenvaluesFin i = hA.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i.rev) :=
  rfl

/-- The `Fin m`-indexed ascending eigenvalue enumeration `hA.ascEigenvaluesFin` is monotone. -/
theorem ascEigenvaluesFin_mono {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) :
    Monotone hA.ascEigenvaluesFin := by
  intro i j hij
  exact hA.eigenvalues₀_antitone (by simpa [Fin.le_def] using Fin.rev_le_rev.mpr hij)

private noncomputable def ascEigenvaluesFinEquiv (m : ℕ) : Fin m ≃ Fin m :=
  ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm.trans
    (finCongr (Fintype.card_fin m))).trans Fin.revPerm

private lemma eigenvalues_eq_ascEigenvaluesFin_comp {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) :
    hA.eigenvalues = hA.ascEigenvaluesFin ∘ ascEigenvaluesFinEquiv m := by
  ext i
  simp [IsHermitian.eigenvalues, ascEigenvaluesFin_apply, ascEigenvaluesFinEquiv]

private lemma multiset_map_eigenvalues_eq_ascEigenvaluesFin {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) :
    Finset.univ.val.map hA.eigenvalues = Finset.univ.val.map hA.ascEigenvaluesFin := by
  rw [eigenvalues_eq_ascEigenvaluesFin_comp hA, ← Multiset.map_map]
  congr 1
  simp

/-- The characteristic polynomial of a real symmetric `Fin m × Fin m` matrix factors over its
ascending eigenvalues `hA.ascEigenvaluesFin`. -/
theorem charpoly_eq_prod_ascEigenvaluesFin {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) :
    A.charpoly = ∏ i : Fin m, (X - C (hA.ascEigenvaluesFin i)) := by
  rw [hA.charpoly_eq]
  refine Fintype.prod_equiv (ascEigenvaluesFinEquiv m) _ _ fun i ↦ ?_
  have hi := congrFun (eigenvalues_eq_ascEigenvaluesFin_comp hA) i
  simp [hi]

/-- The root multiset of the characteristic polynomial of `A : Matrix (Fin m) (Fin m) ℝ` equals
`Finset.univ.val.map hA.ascEigenvaluesFin`. -/
theorem roots_charpoly_eq_ascEigenvaluesFin {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) :
    A.charpoly.roots = Finset.univ.val.map hA.ascEigenvaluesFin := by
  simpa [Function.comp_def] using
    hA.roots_charpoly_eq_eigenvalues.trans (multiset_map_eigenvalues_eq_ascEigenvaluesFin hA)

/-- For `A : Matrix (Fin m) (Fin m) ℝ` symmetric and `p : ℝ[X]`, the roots of
`(Polynomial.aeval A p).charpoly` are `(Finset.univ.val.map hA.ascEigenvaluesFin).map p.eval`. -/
theorem roots_charpoly_aeval_eq_ascEigenvaluesFin {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (p : ℝ[X]) :
    (Polynomial.aeval A p).charpoly.roots =
      (Finset.univ.val.map hA.ascEigenvaluesFin).map p.eval := by
  rw [hA.roots_charpoly_aeval p, multiset_map_eigenvalues_eq_ascEigenvaluesFin hA]

/-- Counting characteristic-polynomial roots satisfying a decidable predicate `P` agrees with the
cardinality of indices `i : Fin m` where `P (hA.ascEigenvaluesFin i)` holds. -/
theorem roots_charpoly_countP_eq_card_filter_ascEigenvaluesFin {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (P : ℝ → Prop) [DecidablePred P] :
    A.charpoly.roots.countP P =
      (Finset.univ.filter fun i : Fin m ↦ P (hA.ascEigenvaluesFin i)).card := by
  rw [hA.roots_charpoly_eq_ascEigenvaluesFin, Multiset.countP_map, Finset.card_def,
    Finset.filter_val, ← Multiset.countP_eq_card_filter]

end AscEigenvaluesFin

end IsHermitian

section MonotoneCell

variable {K : Type*} {m : ℕ}

/-- Half-open interval cell associated to index `t : Fin m` of a tuple `α : Fin m → K`:
`Set.Ico (α t) (α ⟨t.val + 1, h⟩)` when `t.val + 1 < m`, and `Set.Ici (α t)` at the top index. -/
def monotoneCell [Preorder K] (α : Fin m → K) (t : Fin m) : Set K :=
  if h : t.val + 1 < m then Set.Ico (α t) (α ⟨t.val + 1, h⟩) else Set.Ici (α t)

/-- Definitional equality for `Matrix.monotoneCell`. -/
theorem monotoneCell_def [Preorder K] (α : Fin m → K) (t : Fin m) :
    monotoneCell α t =
      if h : t.val + 1 < m then Set.Ico (α t) (α ⟨t.val + 1, h⟩) else Set.Ici (α t) :=
  rfl

@[simp, grind =]
theorem mem_monotoneCell_iff [Preorder K] {α : Fin m → K} {t : Fin m} {x : K} :
    x ∈ monotoneCell α t ↔ α t ≤ x ∧ ∀ h : t.val + 1 < m, x < α ⟨t.val + 1, h⟩ := by
  rw [monotoneCell_def]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- **Monotone tuple interval-counting equivalence**: for a monotone tuple `α : Fin m → K` in a
linear order `K`, the number of indices `i : Fin m` with `x < α i` equals `m - 1 - t.val` if and
only if `x ∈ monotoneCell α t`. -/
theorem card_filter_gt_eq_iff_mem_monotoneCell [LinearOrder K] {α : Fin m → K} (hα : Monotone α)
    (x : K) (t : Fin m) :
    (Finset.univ.filter fun i : Fin m ↦ x < α i).card = m - 1 - t.val ↔
      x ∈ monotoneCell α t := by
  have hcomp :
      (Finset.univ.filter fun i : Fin m ↦ x < α i).card +
        (Finset.univ.filter fun i : Fin m ↦ α i ≤ x).card = m := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun i : Fin m ↦ x < α i)
    simpa only [not_lt, Finset.card_univ, Fintype.card_fin] using h
  have ht : t.val < m := t.isLt
  have hcard_eq :
      (Finset.univ.filter fun i : Fin m ↦ x < α i).card = m - 1 - t.val ↔
        (Finset.univ.filter fun i : Fin m ↦ α i ≤ x).card = t.val + 1 := by
    omega
  rw [hcard_eq, mem_monotoneCell_iff]
  have hlow : t.val < (Finset.univ.filter fun i : Fin m ↦ α i ≤ x).card ↔ α t ≤ x :=
    Tuple.lt_card_le_iff_apply_le_of_monotone hα
  by_cases hsucc : t.val + 1 < m
  · let t' : Fin m := ⟨t.val + 1, hsucc⟩
    have hhigh : t.val + 1 < (Finset.univ.filter fun i : Fin m ↦ α i ≤ x).card ↔ α t' ≤ x :=
      Tuple.lt_card_le_iff_apply_le_of_monotone (j := t') hα
    constructor
    · intro hc
      refine ⟨hlow.mp (by omega), fun _ ↦ ?_⟩
      change x < α t'
      rw [← not_le]
      intro hle
      have hlt := hhigh.mpr hle
      omega
    · rintro ⟨hle, hlt⟩
      have h1 : t.val < (Finset.univ.filter fun i : Fin m ↦ α i ≤ x).card := hlow.mpr hle
      have h2 : ¬ t.val + 1 < (Finset.univ.filter fun i : Fin m ↦ α i ≤ x).card := by
        rw [hhigh, not_le]
        exact hlt hsucc
      omega
  · have htm : t.val + 1 = m := by omega
    have hle_m : (Finset.univ.filter fun i : Fin m ↦ α i ≤ x).card ≤ m := by omega
    constructor
    · intro hc
      exact ⟨hlow.mp (by omega), fun h ↦ (hsucc h).elim⟩
    · rintro ⟨hle, -⟩
      have h1 : t.val < (Finset.univ.filter fun i : Fin m ↦ α i ≤ x).card := hlow.mpr hle
      omega

end MonotoneCell

/-! ### 3. Spectral Inertia, Signature, and Descartes Sign-Variation Formula -/

namespace IsHermitian

section SignatureGeneral

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma sign_cast_int_eq_ite (x : ℝ) :
    (SignType.sign x : ℤ) = if 0 < x then 1 else if x < 0 then -1 else 0 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [sign_neg hx, hx, asymm hx]
  · simp
  · simp [sign_pos hx, hx]

/-- The quadratic-form signature `A.signature` of a real symmetric matrix equals the sum of the
signs of its eigenvalues `hA.eigenvalues`. -/
theorem signature_eq_sum_sign_eigenvalues {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    A.signature = ∑ i, (SignType.sign (hA.eigenvalues i) : ℤ) := by
  let U : Matrix n n ℝ := hA.eigenvectorUnitary
  have hUT_det : IsUnit Uᵀ.det := by
    rw [det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det U).mp Unitary.isUnit_coe
  have hcongr : Uᵀ * A * (Uᵀ)ᵀ = diagonal hA.eigenvalues := by
    have h := hA.conjStarAlgAut_star_eigenvectorUnitary
    simpa [U, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using h
  rw [Matrix.signature_eq_of_congr_diagonal hUT_det hcongr]
  exact Finset.sum_congr rfl fun i _ ↦ (sign_cast_int_eq_ite (hA.eigenvalues i)).symm

/-- For a real symmetric `Fin m × Fin m` matrix `A`, `A.signature` equals the sum of the signs of
its ascending eigenvalues `hA.ascEigenvaluesFin`. -/
theorem signature_eq_sum_sign_ascEigenvaluesFin {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) :
    A.signature = ∑ i : Fin m, (SignType.sign (hA.ascEigenvaluesFin i) : ℤ) := by
  rw [hA.signature_eq_sum_sign_eigenvalues]
  refine Fintype.sum_equiv (ascEigenvaluesFinEquiv m) _ _ fun i ↦ ?_
  rw [congrFun (eigenvalues_eq_ascEigenvaluesFin_comp hA) i, Function.comp_apply]

/-- The signature of a real symmetric matrix equals the number of positive roots of `A.charpoly`
minus the number of negative roots (counted with multiplicity). -/
theorem signature_eq_roots_countP_sub {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    A.signature =
      (A.charpoly.roots.countP (0 < ·) : ℤ) - (A.charpoly.roots.countP (· < 0) : ℤ) := by
  have hroots : A.charpoly.roots = Finset.univ.val.map hA.eigenvalues := by
    simpa [Function.comp_def] using hA.roots_charpoly_eq_eigenvalues
  have hpos :
      A.charpoly.roots.countP (0 < ·) =
        (Finset.univ.filter fun i : n ↦ 0 < hA.eigenvalues i).card := by
    rw [hroots, Multiset.countP_map, Finset.card_def, Finset.filter_val,
      ← Multiset.countP_eq_card_filter]
  have hneg :
      A.charpoly.roots.countP (· < 0) =
        (Finset.univ.filter fun i : n ↦ hA.eigenvalues i < 0).card := by
    rw [hroots, Multiset.countP_map, Finset.card_def, Finset.filter_val,
      ← Multiset.countP_eq_card_filter]
  rw [hA.signature_eq_sum_sign_eigenvalues, hpos, hneg, Finset.card_filter, Finset.card_filter,
    Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases lt_trichotomy (hA.eigenvalues i) 0 with hx | hx | hx
  · simp [sign_neg hx, hx, asymm hx]
  · simp [hx]
  · simp [sign_pos hx, hx, asymm hx]

/-- For a real symmetric matrix `A : Matrix n n ℝ` and `p : ℝ[X]`, the signature of
`Polynomial.aeval A p` equals `∑ i : n, (SignType.sign (p.eval (hA.eigenvalues i)) : ℤ)`. -/
theorem signature_aeval_eq_sum_sign_eigenvalues {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (p : ℝ[X]) :
    (Polynomial.aeval A p).signature =
      ∑ i : n, (SignType.sign (p.eval (hA.eigenvalues i)) : ℤ) := by
  let U : Matrix n n ℝ := hA.eigenvectorUnitary
  have hUT_det : IsUnit Uᵀ.det := by
    rw [det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det U).mp Unitary.isUnit_coe
  have hcongr : Uᵀ * Polynomial.aeval A p * (Uᵀ)ᵀ = diagonal fun i ↦ p.eval (hA.eigenvalues i) := by
    rw [transpose_transpose, hA.aeval_eq_conjStarAlgAut_diagonal p, Unitary.conjStarAlgAut_apply]
    have hstar : (Uᵀ : Matrix n n ℝ) = star (hA.eigenvectorUnitary : Matrix n n ℝ) := by
      simp [U, Matrix.star_eq_conjTranspose]
    have hU : U = (hA.eigenvectorUnitary : Matrix n n ℝ) := rfl
    rw [hstar, hU, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Unitary.coe_star_mul_self,
      Matrix.one_mul, Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.mul_one]
  rw [Matrix.signature_eq_of_congr_diagonal hUT_det hcongr]
  exact Finset.sum_congr rfl fun i _ ↦ (sign_cast_int_eq_ite (p.eval (hA.eigenvalues i))).symm

/-- For a real symmetric matrix `A : Matrix (Fin m) (Fin m) ℝ` and `p : ℝ[X]`, the signature of
`Polynomial.aeval A p` equals `∑ j : Fin m, (SignType.sign (p.eval (hA.ascEigenvaluesFin j)) : ℤ)`.
-/
theorem signature_aeval_eq_sum_sign_ascEigenvaluesFin {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (p : ℝ[X]) :
    (Polynomial.aeval A p).signature =
      ∑ j : Fin m, (SignType.sign (p.eval (hA.ascEigenvaluesFin j)) : ℤ) := by
  rw [hA.signature_aeval_eq_sum_sign_eigenvalues p]
  refine Fintype.sum_equiv (ascEigenvaluesFinEquiv m) _ _ fun i ↦ ?_
  rw [congrFun (eigenvalues_eq_ascEigenvaluesFin_comp hA) i, Function.comp_apply]

/-- For a real symmetric matrix `A : Matrix (Fin m) (Fin m) ℝ` and any `p : ℝ[X]`, the signature of
`Polynomial.aeval A p` counts indices `j : Fin m` with `0 < p.eval (hA.ascEigenvaluesFin j)` minus
those with `p.eval (hA.ascEigenvaluesFin j) < 0`. -/
theorem signature_aeval_eq_card_sub_card {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (p : ℝ[X]) :
    (Polynomial.aeval A p).signature =
      ((Finset.univ.filter fun j : Fin m ↦ 0 < p.eval (hA.ascEigenvaluesFin j)).card : ℤ) -
        ((Finset.univ.filter fun j : Fin m ↦ p.eval (hA.ascEigenvaluesFin j) < 0).card : ℤ) := by
  rw [(hA.isHermitian_aeval p).signature_eq_roots_countP_sub,
    hA.roots_charpoly_aeval_eq_ascEigenvaluesFin p, Multiset.map_map, Multiset.countP_map,
    Multiset.countP_map]
  simp only [Function.comp_def, ← Finset.filter_val, ← Finset.card_def]

/-- **Descartes sign-variation formula for the signature of a real symmetric matrix**: for
`A : Matrix n n ℝ` symmetric of size `d := Fintype.card n` and ascending characteristic-polynomial
coefficient signs `s := List.ofFn fun j : Fin d ↦ SignType.sign (A.charpoly.coeff j.val)`,
`A.signature = 2 * List.signVariations (s ++ [1]) + List.leadingZeroCount (s ++ [1]) - d`. -/
theorem signature_eq_signVariations_charpoly {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    let d := Fintype.card n
    let s : List SignType := List.ofFn fun j : Fin d ↦ SignType.sign (A.charpoly.coeff j.val)
    A.signature =
      2 * (List.signVariations (s ++ [1]) : ℤ) + (List.leadingZeroCount (s ++ [1]) : ℤ) -
        (d : ℤ) := by
  intro d s
  rw [hA.signature_eq_roots_countP_sub]
  exact Polynomial.roots_countP_pos_sub_countP_neg_eq_of_splits A.charpoly_monic
    (Matrix.charpoly_natDegree_eq_dim A) hA.splits_charpoly

/-- `Fin m`-indexed specialization of `Matrix.IsHermitian.signature_eq_signVariations_charpoly`. -/
theorem signature_eq_signVariations_charpoly_fin {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) :
    let s : List SignType := List.ofFn fun j : Fin m ↦ SignType.sign (A.charpoly.coeff j.val)
    A.signature =
      2 * (List.signVariations (s ++ [1]) : ℤ) + (List.leadingZeroCount (s ++ [1]) : ℤ) -
        (m : ℤ) := by
  intro s
  rw [hA.signature_eq_roots_countP_sub]
  exact Polynomial.roots_countP_pos_sub_countP_neg_eq_of_splits A.charpoly_monic
    (by simp [Matrix.charpoly_natDegree_eq_dim]) hA.splits_charpoly

end SignatureGeneral

end IsHermitian

end Matrix

/-! ### 4. Kronecker-Power BKR Sign Determination for Symmetric Matrix Polynomial Families -/

namespace TauCeti.SignDetermination

/-- Over any linearly ordered strict ordered commutative ring `K`, evaluating the one-coordinate
BKR matrix `signMatrix` at `(e, SignType.sign x)` produces `(SignType.sign (x ^ e.val) : ℚ)`. -/
theorem signMatrix_apply_sign {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (e : Fin 3) (x : K) :
    signMatrix e (SignType.sign x) = (SignType.sign (x ^ e.val) : ℚ) := by
  rw [signMatrix_apply, sign_pow, SignType.coe_pow]

/-- The full ternary BKR moment matrix `fullMatrix κ` is the `κ`-fold `Matrix.kroneckerPower` of
the one-coordinate matrix `signMatrix`. -/
theorem fullMatrix_eq_kroneckerPower_signMatrix (κ : Type*) [Fintype κ] :
    fullMatrix κ = signMatrix.kroneckerPower κ := by
  ext e σ
  simp

/-- The full ternary Lagrange inverse matrix `fullInverse κ` is the `κ`-fold
`Matrix.kroneckerPower` of `signInverse`. -/
theorem fullInverse_eq_kroneckerPower_signInverse (κ : Type*) [Fintype κ] :
    fullInverse κ = signInverse.kroneckerPower κ := by
  ext σ e
  simp

end TauCeti.SignDetermination

namespace Matrix.IsHermitian

section BKRSymmetric

open TauCeti.SignDetermination

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]

/-- Integer ternary sign-moment identity for a polynomial family `p : κ → ℝ[X]` on the eigenvalues
`hG.eigenvalues` of a real symmetric matrix `G : Matrix n n ℝ`. -/
theorem sum_prod_sign_eval_eigenvalues_int {G : Matrix n n ℝ} (hG : G.IsHermitian)
    (p : κ → ℝ[X]) (e : κ → Fin 3) :
    (∑ i : n, ∏ k : κ, (SignType.sign ((p k).eval (hG.eigenvalues i)) : ℤ) ^ (e k).val) =
      (Polynomial.aeval G (∏ k : κ, p k ^ (e k).val)).signature := by
  rw [hG.signature_aeval_eq_sum_sign_eigenvalues]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hhom :
      (SignType.sign ((∏ k : κ, p k ^ (e k).val).eval (hG.eigenvalues i)) : ℤ) =
        ∏ k : κ, (SignType.sign (((p k ^ (e k).val).eval (hG.eigenvalues i))) : ℤ) := by
    rw [Polynomial.eval_prod]
    exact map_prod ((SignType.castHom (α := ℤ)).comp (signHom (α := ℝ)))
      (fun k : κ ↦ (p k ^ (e k).val).eval (hG.eigenvalues i)) Finset.univ
  rw [hhom]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp [Polynomial.eval_pow, sign_pow]

/-- Rational ternary sign-moment identity for a polynomial family `p : κ → ℝ[X]` on the eigenvalues
`hG.eigenvalues` of a real symmetric matrix `G : Matrix n n ℝ`. -/
theorem sum_prod_sign_eval_eigenvalues_rat {G : Matrix n n ℝ} (hG : G.IsHermitian)
    (p : κ → ℝ[X]) (e : κ → Fin 3) :
    (∑ i : n, ∏ k : κ, (SignType.sign ((p k).eval (hG.eigenvalues i)) : ℚ) ^ (e k).val) =
      ((Polynomial.aeval G (∏ k : κ, p k ^ (e k).val)).signature : ℚ) := by
  rw [← hG.sum_prod_sign_eval_eigenvalues_int p e]
  simp [Int.cast_sum, Int.cast_prod, Int.cast_pow]

/-- Integer ternary sign-moment identity for a polynomial family `p : κ → ℝ[X]` on the ascending
eigenvalues `hG.ascEigenvaluesFin` of a real symmetric matrix `G : Matrix (Fin m) (Fin m) ℝ`. -/
theorem sum_prod_sign_eval_ascEigenvaluesFin_int {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.IsHermitian) (p : κ → ℝ[X]) (e : κ → Fin 3) :
    (∑ j : Fin m,
        ∏ k : κ, (SignType.sign ((p k).eval (hG.ascEigenvaluesFin j)) : ℤ) ^ (e k).val) =
      (Polynomial.aeval G (∏ k : κ, p k ^ (e k).val)).signature := by
  rw [hG.signature_aeval_eq_sum_sign_ascEigenvaluesFin]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hhom :
      (SignType.sign ((∏ k : κ, p k ^ (e k).val).eval (hG.ascEigenvaluesFin j)) : ℤ) =
        ∏ k : κ, (SignType.sign (((p k ^ (e k).val).eval (hG.ascEigenvaluesFin j))) : ℤ) := by
    rw [Polynomial.eval_prod]
    exact map_prod ((SignType.castHom (α := ℤ)).comp (signHom (α := ℝ)))
      (fun k : κ ↦ (p k ^ (e k).val).eval (hG.ascEigenvaluesFin j)) Finset.univ
  rw [hhom]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp [Polynomial.eval_pow, sign_pow]

/-- Rational ternary sign-moment identity for a polynomial family `p : κ → ℝ[X]` on the ascending
eigenvalues `hG.ascEigenvaluesFin` of a real symmetric matrix `G : Matrix (Fin m) (Fin m) ℝ`. -/
theorem sum_prod_sign_eval_ascEigenvaluesFin_rat {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.IsHermitian) (p : κ → ℝ[X]) (e : κ → Fin 3) :
    (∑ j : Fin m,
        ∏ k : κ, (SignType.sign ((p k).eval (hG.ascEigenvaluesFin j)) : ℚ) ^ (e k).val) =
      ((Polynomial.aeval G (∏ k : κ, p k ^ (e k).val)).signature : ℚ) := by
  rw [← hG.sum_prod_sign_eval_ascEigenvaluesFin_int p e]
  simp [Int.cast_sum, Int.cast_prod, Int.cast_pow]

variable [DecidableEq κ]

/-- **Forward spectral BKR identity (`eigenvalues` form)**: `fullMatrix κ` maps the sign-condition
occurrence counts of `p` on `hG.eigenvalues` to the spectral signatures of `∏ k, p k ^ (e k).val`.
-/
theorem fullMatrix_mulVec_occCount_eigenvalues {G : Matrix n n ℝ} (hG : G.IsHermitian)
    (p : κ → ℝ[X]) :
    let obs : n → κ → SignType := fun i k ↦ SignType.sign ((p k).eval (hG.eigenvalues i))
    fullMatrix κ *ᵥ (fun s : κ → SignType ↦ (Function.occCount obs s : ℚ)) =
      fun e : κ → Fin 3 ↦ ((Polynomial.aeval G (∏ k : κ, p k ^ (e k).val)).signature : ℚ) := by
  intro obs
  rw [fullMatrix_mulVec_occCount κ obs]
  funext e
  exact hG.sum_prod_sign_eval_eigenvalues_rat p e

/-- **Inverted spectral BKR identity (`eigenvalues` form)**: `fullInverse κ` recovers every
sign-condition occurrence count of `p` on `hG.eigenvalues` from the matrix signatures of
`Polynomial.aeval G (∏ k, p k ^ (e k).val)`. -/
theorem fullInverse_mulVec_signature_eigenvalues {G : Matrix n n ℝ}
    (hG : G.IsHermitian) (p : κ → ℝ[X]) :
    let obs : n → κ → SignType := fun i k ↦ SignType.sign ((p k).eval (hG.eigenvalues i))
    fullInverse κ *ᵥ
        (fun e : κ → Fin 3 ↦ ((Polynomial.aeval G (∏ k : κ, p k ^ (e k).val)).signature : ℚ)) =
      fun s : κ → SignType ↦ (Function.occCount obs s : ℚ) := by
  intro obs
  rw [← fullMatrix_mulVec_occCount_eigenvalues hG p, Matrix.mulVec_mulVec,
    fullInverse_mul_fullMatrix, Matrix.one_mulVec]

/-- **Forward spectral BKR identity (`ascEigenvaluesFin` form)**: `fullMatrix κ` maps the
sign-condition occurrence counts of `p` on `hG.ascEigenvaluesFin` to the spectral signatures of
`Polynomial.aeval G (∏ k, p k ^ (e k).val)`. -/
theorem fullMatrix_mulVec_occCount_ascEigenvaluesFin {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.IsHermitian) (p : κ → ℝ[X]) :
    let obs : Fin m → κ → SignType :=
      fun j k ↦ SignType.sign ((p k).eval (hG.ascEigenvaluesFin j))
    fullMatrix κ *ᵥ (fun s : κ → SignType ↦ (Function.occCount obs s : ℚ)) =
      fun e : κ → Fin 3 ↦ ((Polynomial.aeval G (∏ k : κ, p k ^ (e k).val)).signature : ℚ) := by
  intro obs
  rw [fullMatrix_mulVec_occCount κ obs]
  funext e
  exact hG.sum_prod_sign_eval_ascEigenvaluesFin_rat p e

/-- **Inverted spectral BKR identity (`ascEigenvaluesFin` form)**: `fullInverse κ` recovers every
sign-condition occurrence count of `p` on `hG.ascEigenvaluesFin` from the matrix signatures of
`Polynomial.aeval G (∏ k, p k ^ (e k).val)`. -/
theorem fullInverse_mulVec_signature_ascEigenvaluesFin {m : ℕ}
    {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.IsHermitian) (p : κ → ℝ[X]) :
    let obs : Fin m → κ → SignType :=
      fun j k ↦ SignType.sign ((p k).eval (hG.ascEigenvaluesFin j))
    fullInverse κ *ᵥ
        (fun e : κ → Fin 3 ↦ ((Polynomial.aeval G (∏ k : κ, p k ^ (e k).val)).signature : ℚ)) =
      fun s : κ → SignType ↦ (Function.occCount obs s : ℚ) := by
  intro obs
  rw [← fullMatrix_mulVec_occCount_ascEigenvaluesFin hG p, Matrix.mulVec_mulVec,
    fullInverse_mul_fullMatrix, Matrix.one_mulVec]

end BKRSymmetric

end Matrix.IsHermitian

/-! ### 5. Concrete Nontrivial Witnesses and Sharpness -/

namespace Matrix

section Witnesses

open TauCeti.SignDetermination

/-- Concrete `3 × 3` real symmetric diagonal matrix `diag(-1, 0, 2)` with one negative, one zero,
and one positive eigenvalue. -/
def symmSigWitnessFinThree : Matrix (Fin 3) (Fin 3) ℝ :=
  diagonal ![-1, 0, 2]

/-- Definitional equality for `Matrix.symmSigWitnessFinThree`. -/
theorem symmSigWitnessFinThree_def :
    symmSigWitnessFinThree = diagonal ![-1, 0, 2] :=
  rfl

/-- `Matrix.symmSigWitnessFinThree` is Hermitian (real symmetric). -/
theorem isHermitian_symmSigWitnessFinThree : symmSigWitnessFinThree.IsHermitian :=
  isHermitian_diagonal_of_self_adjoint _ (by ext i; fin_cases i <;> simp)

/-- Witness 1: on `symmSigWitnessFinThree = diag(-1, 0, 2)`, the signature is `0`, the Descartes
sign-variation formula evaluates to `2 * 1 + 1 - 3 = 0`, and evaluating `p(X) = X^2 - 1` produces
`p(A) = diag(0, -1, 3)` of signature `0` (`1` positive and `1` negative eigenvalue). -/
theorem symmSigWitnessFinThree_descartes_and_aeval :
    let A := symmSigWitnessFinThree
    let s : List SignType := List.ofFn fun j : Fin 3 ↦ SignType.sign (A.charpoly.coeff j.val)
    A.signature = 0 ∧
      List.signVariations (s ++ [1]) = 1 ∧
      List.leadingZeroCount (s ++ [1]) = 1 ∧
      (Polynomial.aeval A (X ^ 2 - 1 : ℝ[X])).signature = 0 := by
  intro A s
  have hA : A = diagonal ![-1, 0, 2] := rfl
  have hchar : A.charpoly = X ^ 3 - X ^ 2 - 2 * X := by
    rw [hA, charpoly_diagonal, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_neg, map_one,
      map_zero, map_ofNat]
    ring
  have hs : s = [0, -1, -1] := by
    simp [s, hchar, List.ofFn_succ, coeff_X, show (-2 : ℝ) < 0 by norm_num]
  have hsig : A.signature = 0 := by
    rw [hA, signature_diagonal, Fin.sum_univ_three]
    norm_num
  have haeval : Polynomial.aeval A (X ^ 2 - 1 : ℝ[X]) = diagonal ![0, -1, 3] := by
    rw [hA, aeval_diagonal_real]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    norm_num
  have haeval_sig : (Polynomial.aeval A (X ^ 2 - 1 : ℝ[X])).signature = 0 := by
    rw [haeval, signature_diagonal, Fin.sum_univ_three]
    norm_num
  refine ⟨hsig, ?_, ?_, haeval_sig⟩
  · rw [hs]; decide
  · rw [hs]; decide

/-- Witness 2: two-polynomial (`κ = Fin 2`) BKR sign-condition count recovery via `fullInverse` on
the eigenvalues `(-1, 0, 2)` of `symmSigWitnessFinThree` for `p₀ = X` and `p₁ = X - 1`, where the
realized sign pairs `(-1, -1)`, `(0, -1)`, and `(1, 1)` have multiplicity `1` and `(1, -1)` has
multiplicity `0`. -/
theorem symmSigWitnessFinThree_bkr_fin_two :
    let p : Fin 2 → ℝ[X] := ![X, X - 1]
    (fullInverse (Fin 2) *ᵥ
        (fun e : Fin 2 → Fin 3 ↦
          ((Polynomial.aeval symmSigWitnessFinThree
            (∏ k : Fin 2, p k ^ (e k).val)).signature : ℚ))) ![1, 1] = 1 ∧
      (fullInverse (Fin 2) *ᵥ
        (fun e : Fin 2 → Fin 3 ↦
          ((Polynomial.aeval symmSigWitnessFinThree
            (∏ k : Fin 2, p k ^ (e k).val)).signature : ℚ))) ![0, -1] = 1 ∧
      (fullInverse (Fin 2) *ᵥ
        (fun e : Fin 2 → Fin 3 ↦
          ((Polynomial.aeval symmSigWitnessFinThree
            (∏ k : Fin 2, p k ^ (e k).val)).signature : ℚ))) ![1, -1] = 0 := by
  intro p
  let hG := isHermitian_symmSigWitnessFinThree
  rw [IsHermitian.fullInverse_mulVec_signature_ascEigenvaluesFin hG p]
  let obs : Fin 3 → Fin 2 → SignType :=
    fun j k ↦ SignType.sign ((p k).eval (hG.ascEigenvaluesFin j))
  have heig : Multiset.map hG.ascEigenvaluesFin Finset.univ.val = {-1, 0, 2} := by
    rw [← hG.roots_charpoly_eq_ascEigenvaluesFin, symmSigWitnessFinThree_def, charpoly_diagonal,
      Fin.prod_univ_three]
    have hf0 : (X - C (![-1, 0, 2] 0 : ℝ)) ≠ 0 := X_sub_C_ne_zero _
    have hf1 : (X - C (![-1, 0, 2] 1 : ℝ)) ≠ 0 := X_sub_C_ne_zero _
    have hf2 : (X - C (![-1, 0, 2] 2 : ℝ)) ≠ 0 := X_sub_C_ne_zero _
    rw [roots_mul (mul_ne_zero (mul_ne_zero hf0 hf1) hf2), roots_mul (mul_ne_zero hf0 hf1),
      roots_X_sub_C, roots_X_sub_C, roots_X_sub_C]
    simp
  have hmono := hG.ascEigenvaluesFin_mono
  have h01 : hG.ascEigenvaluesFin 0 ≤ hG.ascEigenvaluesFin 1 := hmono (by decide)
  have h12 : hG.ascEigenvaluesFin 1 ≤ hG.ascEigenvaluesFin 2 := hmono (by decide)
  have hlist_perm :
      List.Perm [hG.ascEigenvaluesFin 0, hG.ascEigenvaluesFin 1, hG.ascEigenvaluesFin 2]
        [-1, 0, 2] := by
    rw [← Multiset.coe_eq_coe]
    have hcoe :
        (([hG.ascEigenvaluesFin 0, hG.ascEigenvaluesFin 1, hG.ascEigenvaluesFin 2] : List ℝ) :
          Multiset ℝ) = Multiset.map hG.ascEigenvaluesFin Finset.univ.val := by
      rw [Fin.univ_val_map, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      rfl
    rw [hcoe, heig]
    rfl
  have hsorted1 :
      List.Pairwise (· ≤ ·)
        [hG.ascEigenvaluesFin 0, hG.ascEigenvaluesFin 1, hG.ascEigenvaluesFin 2] :=
    List.pairwise_cons.mpr ⟨fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact h01
      · exact h01.trans h12,
      List.pairwise_cons.mpr ⟨fun x hx ↦ by
        simp only [List.mem_singleton] at hx
        subst hx
        exact h12, List.pairwise_singleton _ _⟩⟩
  have hsorted2 : List.Pairwise (· ≤ ·) [(-1 : ℝ), 0, 2] := by norm_num
  have hlist_eq := hlist_perm.eq_of_pairwise' hsorted1 hsorted2
  have hv0 : hG.ascEigenvaluesFin 0 = -1 := by
    injection hlist_eq
  have hv1 : hG.ascEigenvaluesFin 1 = 0 := by
    injection hlist_eq with _ htail
    injection htail
  have hv2 : hG.ascEigenvaluesFin 2 = 2 := by
    injection hlist_eq with _ htail
    injection htail with _ htail2
    injection htail2
  have hs0 : obs 0 = ![-1, -1] := by
    ext k
    fin_cases k
    · change SignType.sign ((p 0).eval (hG.ascEigenvaluesFin 0)) = ![-1, -1] 0
      rw [hv0]
      simp [p, show (-1 : ℝ) < 0 by norm_num]
    · change SignType.sign ((p 1).eval (hG.ascEigenvaluesFin 0)) = ![-1, -1] 1
      rw [hv0]
      simp [p, show (-1 - 1 : ℝ) < 0 by norm_num]
  have hs1 : obs 1 = ![0, -1] := by
    ext k
    fin_cases k
    · change SignType.sign ((p 0).eval (hG.ascEigenvaluesFin 1)) = ![0, -1] 0
      rw [hv1]
      simp [p]
    · change SignType.sign ((p 1).eval (hG.ascEigenvaluesFin 1)) = ![0, -1] 1
      rw [hv1]
      simp [p]
  have hs2 : obs 2 = ![1, 1] := by
    ext k
    fin_cases k
    · change SignType.sign ((p 0).eval (hG.ascEigenvaluesFin 2)) = ![1, 1] 0
      rw [hv2]
      simp [p]
    · change SignType.sign ((p 1).eval (hG.ascEigenvaluesFin 2)) = ![1, 1] 1
      rw [hv2]
      simp [p, show (0 : ℝ) < 2 - 1 by norm_num]
  have hcount (s : Fin 2 → SignType) :
      Function.occCount obs s =
        (if (![-1, -1] : Fin 2 → SignType) = s then 1 else 0) +
          ((if (![0, -1] : Fin 2 → SignType) = s then 1 else 0) +
            (if (![1, 1] : Fin 2 → SignType) = s then 1 else 0)) := by
    rw [Function.occCount_eq_sum, Fin.sum_univ_three, hs0, hs1, hs2, add_assoc]
  have hne_11_m1m1 : (![-1, -1] : Fin 2 → SignType) ≠ ![1, 1] := by
    intro h; have h0 := congrFun h 0; revert h0; decide
  have hne_11_0m1 : (![0, -1] : Fin 2 → SignType) ≠ ![1, 1] := by
    intro h; have h0 := congrFun h 0; revert h0; decide
  have hne_0m1_m1m1 : (![-1, -1] : Fin 2 → SignType) ≠ ![0, -1] := by
    intro h; have h0 := congrFun h 0; revert h0; decide
  have hne_0m1_11 : (![1, 1] : Fin 2 → SignType) ≠ ![0, -1] := by
    intro h; have h0 := congrFun h 0; revert h0; decide
  have hne_1m1_m1m1 : (![-1, -1] : Fin 2 → SignType) ≠ ![1, -1] := by
    intro h; have h0 := congrFun h 0; revert h0; decide
  have hne_1m1_0m1 : (![0, -1] : Fin 2 → SignType) ≠ ![1, -1] := by
    intro h; have h0 := congrFun h 0; revert h0; decide
  have hne_1m1_11 : (![1, 1] : Fin 2 → SignType) ≠ ![1, -1] := by
    intro h; have h1 := congrFun h 1; revert h1; decide
  refine ⟨?_, ?_, ?_⟩
  · change (Function.occCount obs ![1, 1] : ℚ) = 1
    rw [hcount ![1, 1]]
    simp [hne_11_m1m1, hne_11_0m1]
  · change (Function.occCount obs ![0, -1] : ℚ) = 1
    rw [hcount ![0, -1]]
    simp [hne_0m1_m1m1, hne_0m1_11]
  · change (Function.occCount obs ![1, -1] : ℚ) = 0
    rw [hcount ![1, -1]]
    simp [hne_1m1_m1m1, hne_1m1_0m1, hne_1m1_11]

/-- The `2 × 2` real skew-symmetric rotation matrix `((0, -1), (1, 0))` (defined via `Matrix.of`).
-/
def skewWitnessFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, -1], ![1, 0]]

/-- Definitional equality for `Matrix.skewWitnessFinTwo`. -/
theorem skewWitnessFinTwo_def :
    skewWitnessFinTwo = Matrix.of ![![0, -1], ![1, 0]] :=
  rfl

/-- Sharpness of `IsHermitian` in `Matrix.IsHermitian.signature_eq_signVariations_charpoly_fin`:
for the skew-symmetric matrix `A = ((0, -1), (1, 0))`, `A.signature = 0` (since `A + Aᵀ = 0`),
whereas `A.charpoly = X^2 + 1` has no real roots and its Descartes sign-variation expression
evaluates to `2 * 0 + 0 - 2 = -2 ≠ 0`. -/
theorem skewWitnessFinTwo_signature_ne_signVariations :
    let A := skewWitnessFinTwo
    let s : List SignType := List.ofFn fun j : Fin 2 ↦ SignType.sign (A.charpoly.coeff j.val)
    ¬ A.IsHermitian ∧
      A.signature = 0 ∧
      2 * (List.signVariations (s ++ [1]) : ℤ) + (List.leadingZeroCount (s ++ [1]) : ℤ) - 2 =
        -2 ∧
      A.signature ≠
        2 * (List.signVariations (s ++ [1]) : ℤ) + (List.leadingZeroCount (s ++ [1]) : ℤ) - 2 := by
  intro A s
  have hnotH : ¬ A.IsHermitian := by
    intro hH
    have h01 := congrFun (congrFun hH.eq 0) 1
    simp [A, skewWitnessFinTwo_def] at h01
    linarith
  have hadd : A + Aᵀ = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, skewWitnessFinTwo_def]
  have hsig : A.signature = 0 := by
    rw [← signature_add_transpose A, hadd, signature_zero]
  have hchar : A.charpoly = X ^ 2 + 1 := by
    rw [charpoly_fin_two]
    ext k
    simp [A, skewWitnessFinTwo_def, Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two]
  have hs : s = [1, 0] := by
    simp [s, hchar, List.ofFn_succ, Polynomial.coeff_one]
  have hdesc :
      2 * (List.signVariations (s ++ [1]) : ℤ) + (List.leadingZeroCount (s ++ [1]) : ℤ) - 2 =
        -2 := by
    have hv : List.signVariations (s ++ [1]) = 0 := by rw [hs]; decide
    have hz : List.leadingZeroCount (s ++ [1]) = 0 := by rw [hs]; decide
    omega
  exact ⟨hnotH, hsig, hdesc, by omega⟩

end Witnesses

end Matrix
