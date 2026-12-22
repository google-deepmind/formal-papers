module

public import PaperLib.FieldTheory.Finite.QuadraticInvolution
public import PaperLib.RepresentationTheory.GaloisDeformation.MazurTangent
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace

import PaperLib.NumberTheory.GaussSum.QuadraticForm
import Mathlib.Data.Matrix.Basis
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.BilinearForm.Diagonalization
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Symmetric
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Quadric

/-!
# Symmetric Matrix Congruence, One-Step Border Rank Classification, and Class-Fiber Character Sums

This module develops the linear-algebraic and character-sum foundations for Egawa's association
scheme of symmetric matrices (quadratic forms) over finite fields of odd characteristic, stated on
the canonical symmetric-matrix submodule `Matrix.symmSubmodule` from
`PaperLib.RepresentationTheory.GaloisDeformation.MazurTangent`:

1. **Cardinality, congruence automorphisms, and prefix-supported diagonalization**:
   `Matrix.instFintypeSymmSubmodule`, `Matrix.natCard_symmSubmodule`,
   `Matrix.fintypeCard_symmSubmodule`, `Matrix.unitCongrSymmEquiv`, and
   `Matrix.exists_isUnit_transpose_mul_mul_eq_diagonal_of_rank`.
2. **One-step symmetric border matrices, canonical forms, and exact border rank dichotomy**:
   `Matrix.symBorder1`, `Matrix.symBorder1Equiv`, `Matrix.symCastUp`,
   `Matrix.rank_symBorder1_diagonal`, `Matrix.rank_symCastUp`, and
   `Matrix.exists_isUnit_transpose_mul_mul_eq_symBorder1_one`.
3. **Paired rank classes, trace bicharacter, and parity-collapsed class-fiber character sums**:
   `AssociationScheme.symRankClass`, `AssociationScheme.symTraceBichar`,
   `AssociationScheme.symRankCharSum`, `AssociationScheme.card_symBorder1_rank_eq`,
   `AssociationScheme.card_symBorder1_symRankClass_eq`, and
   `AssociationScheme.symRankCharSum_symCastUp`.

All declarations are proved under standard Lean axioms.

## Main declarations

* `Matrix.instFintypeSymmSubmodule`, `Matrix.natCard_symmSubmodule`,
  `Matrix.fintypeCard_symmSubmodule`, `Matrix.unitCongrSymmEquiv`,
  `Matrix.rank_unitCongrSymmEquiv`,
  `Matrix.exists_isUnit_transpose_mul_mul_eq_diagonal_of_rank`.
* `Matrix.symBorder1`, `Matrix.symBorder1Equiv`, `Matrix.symCastUp`,
  `Matrix.trace_symBorder1_mul_symBorder1`, `Matrix.rank_symBorder1_diagonal`,
  `Matrix.rank_symCastUp`, `Matrix.exists_isUnit_transpose_mul_mul_eq_symBorder1_one`.
* `AssociationScheme.symRankClass`, `AssociationScheme.symRankClass_eq_zero_iff`,
  `AssociationScheme.symRankClass_eq_iff_of_one_le`, `AssociationScheme.symRankClass_surjective`.
* `AssociationScheme.symTraceBichar`, `AssociationScheme.symTraceBichar_symm`,
  `AssociationScheme.symTraceBichar_nondeg`, `AssociationScheme.symTraceBichar_mul_mul_transpose`.
* `AssociationScheme.symRankCharSum`, `AssociationScheme.symRankCharSum_unitCongrSymmEquiv`,
  `AssociationScheme.card_symBorder1_rank_eq`, `AssociationScheme.card_symBorder1_symRankClass_eq`,
  `AssociationScheme.symRankCharSum_symCastUp`.

## References

* Xiaogang Liu, Yuan Luo, *The weight distributions of some cyclic codes with three or four
  nonzeros over F3*, arXiv:1302.0394 (2013) (source licensed under CC BY 3.0).
-/

public section

open scoped Matrix BigOperators

namespace Matrix

private lemma ite_pos {α : Type*} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := ite_eq_left_iff.mpr fun h' ↦ absurd h h'

private lemma ite_neg {α : Type*} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := ite_eq_right_iff.mpr fun h' ↦ absurd h' h

private lemma fin_last_ne_castSucc {m : ℕ} (j : Fin m) : Fin.last m ≠ Fin.castSucc j :=
  (Fin.castSucc_ne_last j).symm

/-! ### 1. Cardinality, congruence automorphisms, and prefix-supported diagonalization -/

section CardAndCongruence

/-- Finite-type instance on `Matrix.symmSubmodule n R` induced by `Matrix.symmUpperLinearEquiv`. -/
instance instFintypeSymmSubmodule (n R : Type*) [Fintype n] [LinearOrder n]
    [CommSemiring R] [Fintype R] : Fintype (symmSubmodule n R) :=
  Fintype.ofEquiv ({p : n × n // p.1 ≤ p.2} → R) (symmUpperLinearEquiv n R).symm.toEquiv

/-- Over any commutative semiring $R$, `Nat.card` of $\mathrm{Sym}_m(R)$ equals
$|R|^{m(m + 1) / 2}$. -/
theorem natCard_symmSubmodule (m : ℕ) (R : Type*) [CommSemiring R] :
    Nat.card (symmSubmodule (Fin m) R) = Nat.card R ^ (m * (m + 1) / 2) := by
  have heq : Nat.card (symmSubmodule (Fin m) R) =
      Nat.card {M : Matrix (Fin m) (Fin m) R // M.IsSymm} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)
  rw [heq, Matrix.natCard_isSymm, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel,
    mul_comm]

/-- Over any finite commutative semiring $R$, `Fintype.card` of $\mathrm{Sym}_m(R)$ equals
$|R|^{m(m + 1) / 2}$. -/
theorem fintypeCard_symmSubmodule (m : ℕ) (R : Type*) [CommSemiring R] [Fintype R] :
    Fintype.card (symmSubmodule (Fin m) R) = Fintype.card R ^ (m * (m + 1) / 2) := by
  rw [← Nat.card_eq_fintype_card, natCard_symmSubmodule, Nat.card_eq_fintype_card]

/-- Symmetric congruence $A \mapsto P^{\mathsf{T}} A P$ by a unit matrix $P \in M_\iota(R)^\times$
defines an additive automorphism of `Matrix.symmSubmodule ι R`. -/
noncomputable def unitCongrSymmEquiv {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    {P : Matrix ι ι R} (hP : IsUnit P) : symmSubmodule ι R ≃+ symmSubmodule ι R where
  toFun A := ⟨Pᵀ * A.val * P, by
    rw [mem_symmSubmodule_iff, transpose_mul, transpose_mul, transpose_transpose, A.property,
      Matrix.mul_assoc]⟩
  invFun B := let Q : Matrix ι ι R := ↑hP.unit⁻¹; ⟨Qᵀ * B.val * Q, by
    rw [mem_symmSubmodule_iff, transpose_mul, transpose_mul, transpose_transpose, B.property,
      Matrix.mul_assoc]⟩
  left_inv A := by
    ext i j; let Q : Matrix ι ι R := ↑hP.unit⁻¹
    change (Qᵀ * (Pᵀ * A.val * P) * Q) i j = A.val i j
    rw [show Qᵀ * (Pᵀ * A.val * P) * Q = (P * Q)ᵀ * A.val * (P * Q) by
      simp only [transpose_mul, Matrix.mul_assoc], hP.mul_val_inv, transpose_one,
      Matrix.one_mul, Matrix.mul_one]
  right_inv B := by
    ext i j; let Q : Matrix ι ι R := ↑hP.unit⁻¹
    change (Pᵀ * (Qᵀ * B.val * Q) * P) i j = B.val i j
    rw [show Pᵀ * (Qᵀ * B.val * Q) * P = (Q * P)ᵀ * B.val * (Q * P) by
      simp only [transpose_mul, Matrix.mul_assoc], hP.val_inv_mul, transpose_one,
      Matrix.one_mul, Matrix.mul_one]
  map_add' A₁ A₂ := Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])

@[simp, grind =] theorem coe_unitCongrSymmEquiv_apply {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] {P : Matrix ι ι R} (hP : IsUnit P) (A : symmSubmodule ι R) :
    (unitCongrSymmEquiv hP A : Matrix ι ι R) = Pᵀ * A.val * P := by rfl

/-- Unit congruence `Matrix.unitCongrSymmEquiv` preserves matrix rank over any commutative ring. -/
theorem rank_unitCongrSymmEquiv {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {P : Matrix ι ι R} (hP : IsUnit P) (A : symmSubmodule ι R) :
    (unitCongrSymmEquiv hP A).val.rank = A.val.rank := rank_transpose_mul_mul_eq_of_isUnit A.val hP

private lemma two_ne_zero_of_ringChar_ne_two {F : Type*} [Field F] (hF : ringChar F ≠ 2) :
    (2 : F) ≠ 0 := by
  intro h2
  have hdvd : ringChar F ∣ 2 := by rw [← CharP.cast_eq_zero_iff F (ringChar F) 2]; norm_cast
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
  · rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | h0 <;> [exact hp.ne_one h1; omega]
  · exact hF h2'

private def permMatrix {n R : Type*} [DecidableEq n] [Semiring R] (σ : Equiv.Perm n) :
    Matrix n n R := Matrix.of fun i j ↦ if i = σ j then 1 else 0

@[simp] private lemma permMatrix_apply {n R : Type*} [DecidableEq n] [Semiring R]
    (σ : Equiv.Perm n) (i j : n) : permMatrix (R := R) σ i j = if i = σ j then 1 else 0 := rfl

private lemma permMatrix_mul {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (σ τ : Equiv.Perm n) :
    permMatrix (R := R) σ * permMatrix (R := R) τ = permMatrix (R := R) (σ * τ) := by
  ext i j; simp only [Matrix.mul_apply, permMatrix_apply, Equiv.Perm.coe_mul, Function.comp_apply]
  rw [Finset.sum_eq_single (τ j) (fun k _ hk ↦ by simp [hk]) (by simp)]
  by_cases h : i = σ (τ j) <;> simp [h]

private lemma permMatrix_one {n R : Type*} [DecidableEq n] [Semiring R] :
    permMatrix (R := R) (1 : Equiv.Perm n) = 1 := by
  ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]

private lemma isUnit_permMatrix {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (σ : Equiv.Perm n) : IsUnit (permMatrix (R := R) σ) :=
  ⟨⟨permMatrix σ, permMatrix σ⁻¹, by rw [permMatrix_mul, mul_inv_cancel, permMatrix_one],
    by rw [permMatrix_mul, inv_mul_cancel, permMatrix_one]⟩, rfl⟩

private lemma transpose_permMatrix_mul_diagonal_mul {n R : Type*} [Fintype n] [DecidableEq n]
    [CommSemiring R] (σ : Equiv.Perm n) (d : n → R) :
    (permMatrix (R := R) σ)ᵀ * diagonal d * permMatrix (R := R) σ = diagonal (d ∘ σ) := by
  ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, permMatrix_apply, diagonal_apply,
    Function.comp_apply]
  rw [Finset.sum_eq_single (σ j) (fun k _ hk ↦ by simp [hk]) (by simp)]
  simp only [↓reduceIte, mul_one]
  rw [Finset.sum_eq_single (σ i) (fun k _ hk ↦ by simp [hk]) (by simp)]; simp [σ.injective.eq_iff]

private lemma card_filter_val_lt {m r : ℕ} (hr : r ≤ m) :
    (Finset.univ.filter fun i : Fin m ↦ i.val < r).card = r := by
  have heq : (Finset.univ : Finset (Fin r)).card =
      (Finset.univ.filter fun i : Fin m ↦ i.val < r).card :=
    Finset.card_nbij (fun k : Fin r ↦ (⟨k.val, lt_of_lt_of_le k.isLt hr⟩ : Fin m))
      (fun k _ ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩))
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2⟩,
        Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩)
  simpa using heq.symm

/-- **Prefix-supported congruence diagonalization**: over any field $F$ with
$\mathrm{char}(F) \ne 2$, every symmetric matrix $A \in \mathrm{Sym}_m(F)$ of rank $r$ is
congruent via a unit matrix $P \in \mathrm{GL}_m(F)$ to a diagonal matrix $\mathrm{diag}(d)$
whose nonzero entries are supported in the initial prefix $\{i \in \mathrm{Fin}\,m \mid i < r\}$. -/
theorem exists_isUnit_transpose_mul_mul_eq_diagonal_of_rank {F : Type*} [Field F]
    (hF : ringChar F ≠ 2) {m : ℕ} (A : symmSubmodule (Fin m) F) :
    ∃ (P : Matrix (Fin m) (Fin m) F) (d : Fin m → F),
      IsUnit P ∧ Pᵀ * A.val * P = diagonal d ∧
      ∀ i : Fin m, d i ≠ 0 ↔ i.val < A.val.rank := by
  classical
  let _ : Invertible (2 : F) := invertibleOfNonzero (two_ne_zero_of_ringChar_ne_two hF)
  obtain ⟨P₀, d₀, hP₀, hdiag₀⟩ :=
    Matrix.IsSymm.exists_isUnit_transpose_mul_mul_eq_diagonal A.property
  let S : Finset (Fin m) := Finset.univ.filter fun i ↦ d₀ i ≠ 0
  let T : Finset (Fin m) := Finset.univ.filter fun i ↦ i.val < A.val.rank
  have hr_le : A.val.rank ≤ m := by simpa using A.val.rank_le_width
  have hS_card : S.card = A.val.rank :=
    rank_eq_card_filter_of_transpose_mul_mul_eq_diagonal hP₀ hdiag₀
  have hT_card : T.card = A.val.rank := card_filter_val_lt hr_le
  have hcard_eq : Fintype.card {i : Fin m // i ∈ T} = Fintype.card {i : Fin m // i ∈ S} := by
    rw [Fintype.card_coe, Fintype.card_coe, hT_card, hS_card]
  have hcard_compl : Fintype.card {i : Fin m // i ∉ T} = Fintype.card {i : Fin m // i ∉ S} := by
    have h1 := Fintype.card_subtype_compl (fun i : Fin m ↦ i ∈ T)
    have h2 := Fintype.card_subtype_compl (fun i : Fin m ↦ i ∈ S); omega
  let e₁ : {i : Fin m // i ∈ T} ≃ {i : Fin m // i ∈ S} := Fintype.equivOfCardEq hcard_eq
  let e₂ : {i : Fin m // i ∉ T} ≃ {i : Fin m // i ∉ S} := Fintype.equivOfCardEq hcard_compl
  let σ : Equiv.Perm (Fin m) :=
    (Equiv.sumCompl (· ∈ T)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ S)))
  have hσ_iff : ∀ i : Fin m, σ i ∈ S ↔ i ∈ T := fun i ↦ by
    by_cases hi : i ∈ T
    · simp only [σ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hi,
        Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
      exact ⟨fun _ ↦ hi, fun _ ↦ (e₁ ⟨i, hi⟩).property⟩
    · simp only [σ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hi,
        Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
      exact ⟨fun h ↦ absurd h (e₂ ⟨i, hi⟩).property, fun h ↦ absurd h hi⟩
  refine ⟨P₀ * permMatrix σ, d₀ ∘ σ, hP₀.mul (isUnit_permMatrix σ), ?_, fun i ↦ ?_⟩
  · calc (P₀ * permMatrix σ)ᵀ * A.val * (P₀ * permMatrix σ)
        = (permMatrix σ)ᵀ * (P₀ᵀ * A.val * P₀) * permMatrix σ := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = diagonal (d₀ ∘ σ) := by rw [hdiag₀, transpose_permMatrix_mul_diagonal_mul]
  · exact (by simp [S] : d₀ (σ i) ≠ 0 ↔ σ i ∈ S).trans ((hσ_iff i).trans (by simp [T]))

end CardAndCongruence

/-! ### 2. One-step symmetric border matrices, canonical forms, and border rank classification -/

section SymBorder1

/-- One-step symmetric border matrix adjoining column/row $u \in R^m$ and bottom-right corner
$\beta \in R$ to $B' \in M_m(R)$. -/
def symBorder1 {R : Type*} {m : ℕ} (B' : Matrix (Fin m) (Fin m) R) (u : Fin m → R) (β : R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of (Fin.lastCases (Fin.lastCases β u) (fun i ↦ Fin.lastCases (u i) (B' i)))

@[simp, grind =] theorem symBorder1_castSucc_castSucc {R : Type*} {m : ℕ}
    (B' : Matrix (Fin m) (Fin m) R) (u : Fin m → R) (β : R) (i j : Fin m) :
    symBorder1 B' u β (Fin.castSucc i) (Fin.castSucc j) = B' i j := by simp [symBorder1]

@[simp, grind =] theorem symBorder1_castSucc_last {R : Type*} {m : ℕ}
    (B' : Matrix (Fin m) (Fin m) R) (u : Fin m → R) (β : R) (i : Fin m) :
    symBorder1 B' u β (Fin.castSucc i) (Fin.last m) = u i := by simp [symBorder1]

@[simp, grind =] theorem symBorder1_last_castSucc {R : Type*} {m : ℕ}
    (B' : Matrix (Fin m) (Fin m) R) (u : Fin m → R) (β : R) (j : Fin m) :
    symBorder1 B' u β (Fin.last m) (Fin.castSucc j) = u j := by simp [symBorder1]

@[simp, grind =] theorem symBorder1_last_last {R : Type*} {m : ℕ}
    (B' : Matrix (Fin m) (Fin m) R) (u : Fin m → R) (β : R) :
    symBorder1 B' u β (Fin.last m) (Fin.last m) = β := by simp [symBorder1]

@[simp] theorem transpose_symBorder1 {R : Type*} {m : ℕ} (B' : Matrix (Fin m) (Fin m) R)
    (u : Fin m → R) (β : R) : (symBorder1 B' u β)ᵀ = symBorder1 B'ᵀ u β := by
  ext i j; refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
    simp

theorem symBorder1_mem_symmSubmodule_iff {R : Type*} [CommSemiring R] {m : ℕ}
    {B' : Matrix (Fin m) (Fin m) R} {u : Fin m → R} {β : R} :
    symBorder1 B' u β ∈ symmSubmodule (Fin (m + 1)) R ↔ B' ∈ symmSubmodule (Fin m) R := by
  rw [mem_symmSubmodule_iff, mem_symmSubmodule_iff, transpose_symBorder1]
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h ↦ by rw [h]⟩
  simpa using congr_fun (congr_fun h (Fin.castSucc i)) (Fin.castSucc j)

/-- Canonical equivalence decomposing $\mathrm{Sym}_{m+1}(R)$ into a principal $m \times m$
symmetric submatrix $B'$, a border vector $u \in R^m$, and a corner scalar $\beta \in R$. -/
def symBorder1Equiv (R : Type*) [CommSemiring R] (m : ℕ) :
    symmSubmodule (Fin m) R × (Fin m → R) × R ≃ symmSubmodule (Fin (m + 1)) R where
  toFun p := ⟨symBorder1 p.1.val p.2.1 p.2.2, symBorder1_mem_symmSubmodule_iff.mpr p.1.property⟩
  invFun B :=
    (⟨Matrix.of fun i j ↦ B.val (Fin.castSucc i) (Fin.castSucc j), by
      rw [mem_symmSubmodule_iff]; ext i j
      simpa [Matrix.transpose_apply] using
        congr_fun (congr_fun B.property (Fin.castSucc i)) (Fin.castSucc j)⟩,
      fun i ↦ B.val (Fin.castSucc i) (Fin.last m), B.val (Fin.last m) (Fin.last m))
  left_inv p := by rcases p with ⟨⟨B', hB'⟩, u, β⟩; ext <;> simp
  right_inv B := by
    ext i j; refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp
    · simpa [Matrix.transpose_apply] using
        congr_fun (congr_fun B.property (Fin.last m)) (Fin.castSucc j')
    · simp
    · simp

@[simp, grind =] theorem symBorder1Equiv_apply_coe {R : Type*} [CommSemiring R] {m : ℕ}
    (p : symmSubmodule (Fin m) R × (Fin m → R) × R) :
    (symBorder1Equiv R m p : Matrix (Fin (m + 1)) (Fin (m + 1)) R) =
      symBorder1 p.1.val p.2.1 p.2.2 := by rfl

/-- Zero-bordered embedding $\mathrm{Sym}_m(R) \to \mathrm{Sym}_{m+1}(R)$ sending $A_0$ to
`Matrix.symBorder1 A₀.1 0 0`. -/
def symCastUp {R : Type*} [CommSemiring R] {m : ℕ} (A₀ : symmSubmodule (Fin m) R) :
    symmSubmodule (Fin (m + 1)) R :=
  ⟨symBorder1 A₀.val 0 0, symBorder1_mem_symmSubmodule_iff.mpr A₀.property⟩

@[simp, grind =] theorem coe_symCastUp {R : Type*} [CommSemiring R] {m : ℕ}
    (A₀ : symmSubmodule (Fin m) R) :
    (symCastUp A₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) R) = symBorder1 A₀.val 0 0 := by rfl

/-- Trace formula for the product of two bordered matrices:
$\mathrm{tr}(\mathrm{symBorder1}(A_1, v_1, \alpha_1)\,\mathrm{symBorder1}(A_2, v_2, \alpha_2)) =
\mathrm{tr}(A_1 A_2) + 2(v_1 \cdot v_2) + \alpha_1 \alpha_2$. -/
theorem trace_symBorder1_mul_symBorder1 {R : Type*} [CommSemiring R] {m : ℕ}
    (A₁ A₂ : Matrix (Fin m) (Fin m) R) (v₁ v₂ : Fin m → R) (α₁ α₂ : R) :
    Matrix.trace (symBorder1 A₁ v₁ α₁ * symBorder1 A₂ v₂ α₂) =
      Matrix.trace (A₁ * A₂) + 2 * (v₁ ⬝ᵥ v₂) + α₁ * α₂ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, dotProduct]
  rw [Fin.sum_univ_castSucc]
  have hcast : ∀ i : Fin m,
      (∑ k : Fin (m + 1), symBorder1 A₁ v₁ α₁ (Fin.castSucc i) k *
        symBorder1 A₂ v₂ α₂ k (Fin.castSucc i)) =
      (∑ j : Fin m, A₁ i j * A₂ j i) + v₁ i * v₂ i := fun i ↦ by rw [Fin.sum_univ_castSucc]; simp
  have hlast :
      (∑ k : Fin (m + 1), symBorder1 A₁ v₁ α₁ (Fin.last m) k *
        symBorder1 A₂ v₂ α₂ k (Fin.last m)) =
      (∑ j : Fin m, v₁ j * v₂ j) + α₁ * α₂ := by rw [Fin.sum_univ_castSucc]; simp
  simp_rw [hcast, hlast, Finset.sum_add_distrib]; ring

private lemma symBorder1_one_zero_one {R : Type*} [Zero R] [One R] {m : ℕ} :
    symBorder1 (1 : Matrix (Fin m) (Fin m) R) 0 1 = 1 := by
  ext i j; refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
    simp [Matrix.one_apply, fin_last_ne_castSucc, Fin.castSucc_ne_last]

private lemma symBorder1_zero_one_mul {R : Type*} [Semiring R] {m : ℕ}
    (P Q : Matrix (Fin m) (Fin m) R) :
    symBorder1 P 0 1 * symBorder1 Q 0 1 = symBorder1 (P * Q) 0 1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
    simp [Matrix.mul_apply]

private lemma isUnit_symBorder1_zero_one {R : Type*} [Semiring R] {m : ℕ}
    {P : Matrix (Fin m) (Fin m) R} (hP : IsUnit P) : IsUnit (symBorder1 P 0 1) :=
  ⟨⟨symBorder1 P 0 1, symBorder1 (↑hP.unit⁻¹) 0 1,
    by rw [symBorder1_zero_one_mul, hP.mul_val_inv, symBorder1_one_zero_one],
    by rw [symBorder1_zero_one_mul, hP.val_inv_mul, symBorder1_one_zero_one]⟩, rfl⟩

private lemma transpose_symBorder1_zero_one_mul {R : Type*} [CommSemiring R] {m : ℕ}
    (P M : Matrix (Fin m) (Fin m) R) (u : Fin m → R) (β : R) :
    (symBorder1 P 0 1)ᵀ * symBorder1 M u β * symBorder1 P 0 1 =
      symBorder1 (Pᵀ * M * P) (Pᵀ *ᵥ u) β := by
  ext i j; rw [transpose_symBorder1, Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp
  · simp only [symBorder1_last_castSucc, symBorder1_last_last, symBorder1_castSucc_castSucc,
      Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, one_mul, mul_zero, add_zero,
      mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  · simp [mulVec, dotProduct, Matrix.transpose_apply]
  · simp [Matrix.mul_apply]

private lemma rank_symBorder1_congr {R : Type*} [CommRing R] {m : ℕ}
    {P : Matrix (Fin m) (Fin m) R} (hP : IsUnit P)
    (M : Matrix (Fin m) (Fin m) R) (u : Fin m → R) (β : R) :
    (symBorder1 M u β).rank = (symBorder1 (Pᵀ * M * P) (Pᵀ *ᵥ u) β).rank := by
  rw [← rank_transpose_mul_mul_eq_of_isUnit _ (isUnit_symBorder1_zero_one hP),
    transpose_symBorder1_zero_one_mul]

private def borderShear {R : Type*} [Zero R] [One R] {m : ℕ} (w : Fin m → R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of (Fin.lastCases (Fin.lastCases 1 0)
    (fun i ↦ Fin.lastCases (w i) (fun j ↦ (1 : Matrix (Fin m) (Fin m) R) i j)))

@[simp] private lemma borderShear_castSucc_castSucc {R : Type*} [Zero R] [One R] {m : ℕ}
    (w : Fin m → R) (i j : Fin m) :
    borderShear w (Fin.castSucc i) (Fin.castSucc j) =
      (1 : Matrix (Fin m) (Fin m) R) i j := by simp [borderShear]

@[simp] private lemma borderShear_castSucc_last {R : Type*} [Zero R] [One R] {m : ℕ}
    (w : Fin m → R) (i : Fin m) :
    borderShear w (Fin.castSucc i) (Fin.last m) = w i := by simp [borderShear]

@[simp] private lemma borderShear_last_castSucc {R : Type*} [Zero R] [One R] {m : ℕ}
    (w : Fin m → R) (j : Fin m) :
    borderShear w (Fin.last m) (Fin.castSucc j) = 0 := by simp [borderShear]

@[simp] private lemma borderShear_last_last {R : Type*} [Zero R] [One R] {m : ℕ} (w : Fin m → R) :
    borderShear w (Fin.last m) (Fin.last m) = 1 := by simp [borderShear]

private lemma borderShear_zero {R : Type*} [Zero R] [One R] {m : ℕ} :
    borderShear (0 : Fin m → R) = 1 := by
  ext i j; refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
    simp [Matrix.one_apply, fin_last_ne_castSucc, Fin.castSucc_ne_last]

private lemma borderShear_mul {R : Type*} [Semiring R] {m : ℕ} (w₁ w₂ : Fin m → R) :
    borderShear w₁ * borderShear w₂ = borderShear (w₁ + w₂) := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
    simp [Matrix.one_apply, add_comm]

private lemma isUnit_borderShear {R : Type*} [Ring R] {m : ℕ} (w : Fin m → R) :
    IsUnit (borderShear w) :=
  ⟨⟨borderShear w, borderShear (-w),
    by rw [borderShear_mul, add_neg_cancel, borderShear_zero],
    by rw [borderShear_mul, neg_add_cancel, borderShear_zero]⟩, rfl⟩

private lemma transpose_borderShear_mul_symBorder1_diagonal_mul {F : Type*} [Field F]
    {m s : ℕ} {d : Fin m → F} (hd : ∀ i : Fin m, d i ≠ 0 ↔ i.val < s)
    (v : Fin m → F) (β : F) :
    let w : Fin m → F := fun i ↦ -(d i)⁻¹ * v i
    (borderShear w)ᵀ * symBorder1 (diagonal d) v β * borderShear w =
      symBorder1 (diagonal d) (fun i ↦ if i.val < s then 0 else v i)
        (β - ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < s), (d i)⁻¹ * (v i) ^ 2) := by
  intro w
  have hdw : ∀ i : Fin m, d i * w i + v i = if i.val < s then 0 else v i := fun i ↦ by
    by_cases hi : i.val < s
    · have hdi : d i ≠ 0 := (hd i).mpr hi
      simp only [hi, ↓reduceIte, w]; field_simp [hdi]; ring
    · simp [hi, not_not.mp (mt (hd i).mp hi)]
  have hw_orth : ∀ i : Fin m, w i * (d i * w i + v i) = 0 := fun i ↦ by
    rw [hdw i]; by_cases hi : i.val < s <;> simp [hi, w, fun h : ¬ i.val < s ↦
      not_not.mp (mt (hd i).mp h)]
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.transpose_apply]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp only [borderShear_castSucc_last, borderShear_last_last, symBorder1_castSucc_castSucc,
      symBorder1_last_castSucc, symBorder1_castSucc_last, symBorder1_last_last, diagonal_apply,
      one_mul, mul_one]
    have hinner : ∀ a : Fin m,
        ((∑ b : Fin m, w b * if b = a then d b else 0) + v a) * w a = 0 := fun a ↦ by
      rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [hba]) (by simp)]
      simp only [↓reduceIte]; rw [mul_comm (w a) (d a), mul_comm _ (w a)]; exact hw_orth a
    simp_rw [hinner, Finset.sum_const_zero, zero_add]
    have hcongr : (∑ b : Fin m, w b * v b) =
        -(∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < s), (d i)⁻¹ * (v i) ^ 2) := by
      rw [← Finset.sum_neg_distrib, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : a.val < s
      · simp only [ha, ↓reduceIte, w]; ring
      · simp [ha, w, not_not.mp (mt (hd a).mp ha)]
    rw [hcongr]; ring
  · simp only [borderShear_castSucc_last, borderShear_last_last, borderShear_castSucc_castSucc,
      borderShear_last_castSucc, symBorder1_castSucc_castSucc, symBorder1_last_castSucc,
      diagonal_apply, Matrix.one_apply, one_mul, mul_zero, add_zero]
    rw [Finset.sum_eq_single j' (fun a _ haj ↦ by simp [haj]) (by simp)]
    simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single j' (fun b _ hbj ↦ by simp [hbj]) (by simp)]
    simp only [↓reduceIte]; rw [mul_comm (w j') (d j'), hdw j']
  · simp only [borderShear_castSucc_castSucc, borderShear_last_castSucc, borderShear_castSucc_last,
      borderShear_last_last, symBorder1_castSucc_castSucc, symBorder1_castSucc_last,
      diagonal_apply, Matrix.one_apply, zero_mul, add_zero, mul_one]
    have hinner : ∀ a : Fin m,
        (∑ b : Fin m, (if b = i' then (1 : F) else 0) * if b = a then d b else 0) * w a =
          if a = i' then d i' * w i' else 0 := fun a ↦ by
      rw [Finset.sum_eq_single i' (fun b _ hbi ↦ by simp [hbi]) (by simp)]
      rcases eq_or_ne a i' with rfl | hai
      · simp
      · simp [hai, Ne.symm hai]
    simp_rw [hinner]
    rw [Finset.sum_eq_single i' (fun a _ hai ↦ by simp [hai]) (by simp),
      Finset.sum_eq_single i' (fun b _ hbi ↦ by rw [ite_neg hbi, zero_mul]) (by simp)]
    simp [hdw i']
  · simp only [borderShear_castSucc_castSucc, borderShear_last_castSucc,
      symBorder1_castSucc_castSucc, diagonal_apply, Matrix.one_apply, zero_mul, mul_zero, add_zero]
    rw [Finset.sum_eq_single j' (fun a _ haj ↦ by simp [haj]) (by simp)]
    simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single i' (fun b _ hbi ↦ by simp [hbi]) (by simp)]; simp

private def killOtherCoords {F : Type*} [Field F] {m : ℕ} (i₀ : Fin m) (u : Fin m → F) :
    Matrix (Fin m) (Fin m) F :=
  Matrix.of fun a b ↦ (1 : Matrix (Fin m) (Fin m) F) a b + if a = i₀ ∧ b ≠ i₀ then u b else 0

@[simp] private lemma killOtherCoords_apply {F : Type*} [Field F] {m : ℕ}
    (i₀ : Fin m) (u : Fin m → F) (a b : Fin m) :
    killOtherCoords i₀ u a b =
      (if a = b then 1 else 0) + if a = i₀ ∧ b ≠ i₀ then u b else 0 := by
  simp [killOtherCoords, Matrix.one_apply]

private lemma killOtherCoords_mul {F : Type*} [Field F] {m : ℕ} (i₀ : Fin m) (u₁ u₂ : Fin m → F) :
    killOtherCoords i₀ u₁ * killOtherCoords i₀ u₂ = killOtherCoords i₀ (u₁ + u₂) := by
  ext a b; simp only [Matrix.mul_apply, killOtherCoords_apply, Pi.add_apply]
  have hterm : ∀ k : Fin m,
      ((if a = k then (1 : F) else 0) + if a = i₀ ∧ k ≠ i₀ then u₁ k else 0) *
        ((if k = b then (1 : F) else 0) + if k = i₀ ∧ b ≠ i₀ then u₂ b else 0) =
      (if a = k ∧ k = b then 1 else 0) + (if a = k ∧ k = i₀ ∧ b ≠ i₀ then u₂ b else 0) +
        (if a = i₀ ∧ k ≠ i₀ ∧ k = b then u₁ b else 0) := fun k ↦ by
    by_cases hak : a = k <;> by_cases hkb : k = b <;> by_cases hai : a = i₀ <;>
      by_cases hki : k = i₀ <;> by_cases hbi : b = i₀ <;> simp_all
  simp_rw [hterm, Finset.sum_add_distrib]
  have s1 : (∑ k : Fin m, if a = k ∧ k = b then (1 : F) else 0) = if a = b then 1 else 0 := by
    rw [Finset.sum_eq_single b (fun k _ hkb ↦ by simp [hkb]) (by simp)]; simp
  have s2 : (∑ k : Fin m, if a = k ∧ k = i₀ ∧ b ≠ i₀ then u₂ b else 0) =
      if a = i₀ ∧ b ≠ i₀ then u₂ b else 0 := by
    rw [Finset.sum_eq_single i₀ (fun k _ hki ↦ by simp [hki]) (by simp)]; simp
  have s3 : (∑ k : Fin m, if a = i₀ ∧ k ≠ i₀ ∧ k = b then u₁ b else 0) =
      if a = i₀ ∧ b ≠ i₀ then u₁ b else 0 := by
    rw [Finset.sum_eq_single b (fun k _ hkb ↦ by simp [hkb]) (by simp)]; simp
  rw [s1, s2, s3]; by_cases h : a = i₀ ∧ b ≠ i₀ <;> simp [h, add_assoc, add_comm (u₂ b)]

private lemma isUnit_killOtherCoords {F : Type*} [Field F] {m : ℕ} (i₀ : Fin m) (u : Fin m → F) :
    IsUnit (killOtherCoords i₀ u) :=
  ⟨⟨killOtherCoords i₀ u, killOtherCoords i₀ (-u),
    by rw [killOtherCoords_mul, add_neg_cancel]; ext a b; simp [Matrix.one_apply],
    by rw [killOtherCoords_mul, neg_add_cancel]; ext a b; simp [Matrix.one_apply]⟩, rfl⟩

private lemma rank_symBorder1_diagonal_of_ne_zero {F : Type*} [Field F]
    {m s : ℕ} {d : Fin m → F} (hd : ∀ i : Fin m, d i ≠ 0 ↔ i.val < s)
    {v₂ : Fin m → F} {i₀ : Fin m} (hi₀_ge : s ≤ i₀.val) (hc : v₂ i₀ ≠ 0) (γ : F) :
    (symBorder1 (diagonal d) v₂ γ).rank = s + 2 := by
  classical
  have hs_le : s ≤ m := le_trans hi₀_ge (Nat.le_of_lt i₀.isLt)
  have hdi₀ : d i₀ = 0 := not_not.mp (mt (hd i₀).mp (not_lt.mpr hi₀_ge))
  let E := killOtherCoords i₀ (fun b ↦ -(v₂ i₀)⁻¹ * v₂ b)
  have hdiag_E : diagonal d * E = diagonal d := by
    ext a b; rw [diagonal_mul]
    by_cases ha : a = i₀
    · rw [ha, hdi₀, zero_mul, diagonal_apply]; exact (ite_eq_right_iff.mpr fun _ ↦ hdi₀).symm
    · simp [E, ha, diagonal_apply]
  have hEt_diag_E : Eᵀ * diagonal d * E = diagonal d := by
    have hEt : Eᵀ * diagonal d = diagonal d := by
      have h := congr_arg transpose hdiag_E; rwa [transpose_mul, diagonal_transpose] at h
    rw [hEt, hdiag_E]
  have hEt_v₂ : Eᵀ *ᵥ v₂ = Pi.single i₀ (v₂ i₀) := by
    ext b; simp only [E, mulVec, dotProduct, Matrix.transpose_apply, killOtherCoords_apply]
    by_cases hb : i₀ = b
    · subst hb; rw [Finset.sum_eq_single i₀ (fun a _ hai ↦ by simp [hai]) (by simp)]; simp
    · have hbi : b ≠ i₀ := Ne.symm hb
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hbi, Finset.mem_univ b⟩),
        Finset.sum_eq_zero (fun a ha ↦ by
          rcases Finset.mem_erase.mp ha with ⟨hab, ha'⟩
          rcases Finset.mem_erase.mp ha' with ⟨hai, _⟩; simp [hai, hab])]
      simp only [hb, hbi, ↓reduceIte, true_and, false_and, zero_add, add_zero, one_mul,
        Pi.single_eq_of_ne hbi]
      rw [ite_pos hbi]; field_simp [hc]; ring
  rw [rank_symBorder1_congr (isUnit_killOtherCoords i₀ _), hEt_diag_E, hEt_v₂]
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
    (borderShear (Pi.single i₀ (-γ * (v₂ i₀)⁻¹)))ᵀ
  have hL_unit : IsUnit L := (isUnit_iff_isUnit_det L).mpr (by
    dsimp only [L]; rw [det_transpose]; exact (isUnit_iff_isUnit_det _).mp (isUnit_borderShear _))
  have hLM : L * symBorder1 (diagonal d) (Pi.single i₀ (v₂ i₀)) γ =
      symBorder1 (diagonal d) (Pi.single i₀ (v₂ i₀)) 0 := by
    ext a b; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;> refine Fin.lastCases ?_ (fun b' ↦ ?_) b
    · simp only [L, Matrix.transpose_apply, borderShear_castSucc_last, borderShear_last_last,
        symBorder1_castSucc_last, symBorder1_last_last, one_mul]
      rw [Finset.sum_eq_single i₀ (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk]) (by simp)]
      simp only [Pi.single_eq_same]; field_simp [hc]; ring
    · simp only [L, Matrix.transpose_apply, borderShear_castSucc_last, borderShear_last_last,
        symBorder1_castSucc_castSucc, symBorder1_last_castSucc, diagonal_apply, one_mul]
      rw [Finset.sum_eq_single i₀ (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk]) (by simp)]
      by_cases hb' : i₀ = b'
      · subst hb'; simp [hdi₀]
      · simp [hb']
    · simp [L, Matrix.one_apply]
    · simp [L, Matrix.one_apply]
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap (Fin.castSucc i₀) (Fin.last m)
  let d' : Fin (m + 1) → F :=
    Fin.lastCases (motive := fun _ ↦ F) (v₂ i₀) (fun j ↦ if j = i₀ then v₂ i₀ else d j)
  have hswap_diag :
      symBorder1 (diagonal d) (Pi.single i₀ (v₂ i₀)) 0 * permMatrix σ = diagonal d' := by
    ext a b; simp only [Matrix.mul_apply, permMatrix_apply]
    rw [Finset.sum_eq_single (σ b) (fun k _ hk ↦ by simp [hk]) (by simp)]
    simp only [↓reduceIte, mul_one]
    refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;> refine Fin.lastCases ?_ (fun b' ↦ ?_) b
    · simp [σ, Equiv.swap_apply_right, d']
    · by_cases hb' : b' = i₀
      · subst hb'; simp [σ, Equiv.swap_apply_left, fin_last_ne_castSucc]
      · have hne_b : Fin.castSucc b' ≠ Fin.castSucc i₀ := fun h ↦ hb' (Fin.castSucc_injective m h)
        simp [σ, Equiv.swap_apply_of_ne_of_ne hne_b (Fin.castSucc_ne_last b'),
          Pi.single_eq_of_ne hb', fin_last_ne_castSucc]
    · by_cases ha' : a' = i₀
      · subst ha'; simp [σ, Equiv.swap_apply_right, hdi₀, Fin.castSucc_ne_last]
      · simp [σ, Equiv.swap_apply_right, ha', Fin.castSucc_ne_last]
    · by_cases hb' : b' = i₀
      · subst hb'
        by_cases ha' : a' = b' <;> simp [σ, Equiv.swap_apply_left, d', ha']
      · have hne_b : Fin.castSucc b' ≠ Fin.castSucc i₀ := fun h ↦ hb' (Fin.castSucc_injective m h)
        by_cases ha' : a' = b' <;>
          simp [σ, Equiv.swap_apply_of_ne_of_ne hne_b (Fin.castSucc_ne_last b'), d', ha', hb']
  have hdetL : IsUnit L.det := (isUnit_iff_isUnit_det L).mp hL_unit
  have hdetS : IsUnit (permMatrix (R := F) σ).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_permMatrix σ)
  rw [← rank_mul_eq_right_of_isUnit_det L _ hdetL, hLM,
    ← rank_mul_eq_left_of_isUnit_det (permMatrix σ) _ hdetS, hswap_diag, rank_diagonal,
    Fintype.card_subtype]
  have hsplit : (Finset.univ.filter fun k : Fin (m + 1) ↦ d' k ≠ 0) =
      insert (Fin.last m) (insert (Fin.castSucc i₀)
        ((Finset.univ.filter fun j : Fin m ↦ j.val < s).map
          ⟨Fin.castSucc, Fin.castSucc_injective m⟩)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_map, Function.Embedding.coeFn_mk]
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simp [d', hc, fin_last_ne_castSucc]
    · simp only [Fin.castSucc_ne_last, false_or, Fin.castSucc_inj, d', Fin.lastCases_castSucc]
      by_cases hj : j = i₀
      · subst hj; simp [hc]
      · simp only [hj, ↓reduceIte, hd j, false_or]
        exact ⟨fun h ↦ ⟨j, h, rfl⟩, fun ⟨j', hj', heq⟩ ↦ heq ▸ hj'⟩
  have hnot1 : Fin.castSucc i₀ ∉ (Finset.univ.filter fun j : Fin m ↦ j.val < s).map
      ⟨Fin.castSucc, Fin.castSucc_injective m⟩ := by simp [not_lt.mpr hi₀_ge]
  have hnot2 : Fin.last m ∉ insert (Fin.castSucc i₀)
      ((Finset.univ.filter fun j : Fin m ↦ j.val < s).map
        ⟨Fin.castSucc, Fin.castSucc_injective m⟩) := by simp [fin_last_ne_castSucc]
  rw [hsplit, Finset.card_insert_of_notMem hnot2, Finset.card_insert_of_notMem hnot1,
    Finset.card_map, card_filter_val_lt hs_le]

/-- **Exact border rank formula on a prefix-supported diagonal matrix**: if $s \le m$ and
$d : \mathrm{Fin}\,m \to F$ satisfies $d_i \ne 0 \iff i < s$, then for any border vector
$v \in F^m$ and corner $\beta \in F$, the rank of $\mathrm{symBorder1}(\mathrm{diag}(d), v, \beta)$
equals $s$ if $v_i = 0$ ($\forall i \ge s$) and $\beta = \sum_{i < s} d_i^{-1} v_i^2$, equals
$s + 1$ if $v_i = 0$ ($\forall i \ge s$) and $\beta \ne \sum_{i < s} d_i^{-1} v_i^2$, and equals
$s + 2$ whenever $\exists i \ge s,\, v_i \ne 0$. -/
theorem rank_symBorder1_diagonal {F : Type*} [Field F] {m s : ℕ} (hs : s ≤ m) {d : Fin m → F}
    (hd : ∀ i : Fin m, d i ≠ 0 ↔ i.val < s) (v : Fin m → F) (β : F)
    [Decidable (∀ i : Fin m, s ≤ i.val → v i = 0)] [DecidableEq F] :
    (symBorder1 (diagonal d) v β).rank =
      if ∀ i : Fin m, s ≤ i.val → v i = 0 then
        if β = ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < s), (d i)⁻¹ * (v i) ^ 2
        then s else s + 1
      else s + 2 := by
  let w : Fin m → F := fun i ↦ -(d i)⁻¹ * v i
  let v₂ : Fin m → F := fun i ↦ if i.val < s then 0 else v i
  let qval : F := ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < s), (d i)⁻¹ * (v i) ^ 2
  have hr_eq : (symBorder1 (diagonal d) v β).rank =
      (symBorder1 (diagonal d) v₂ (β - qval)).rank := by
    rw [← rank_transpose_mul_mul_eq_of_isUnit _ (isUnit_borderShear w),
      transpose_borderShear_mul_symBorder1_diagonal_mul hd v β]
  rw [hr_eq]
  by_cases hv : ∀ i : Fin m, s ≤ i.val → v i = 0
  · rw [ite_pos hv]
    have hv₂0 : v₂ = 0 := by
      ext i; dsimp only [v₂]
      by_cases hi : i.val < s <;> simp [hi, fun h : ¬ i.val < s ↦ hv i (not_lt.mp h)]
    have hdiag_ext : symBorder1 (diagonal d) 0 (β - qval) =
        diagonal (Fin.lastCases (motive := fun _ ↦ F) (β - qval) d) := by
      ext i j; refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        <;> simp [diagonal_apply, fin_last_ne_castSucc, Fin.castSucc_ne_last]
    rw [hv₂0, hdiag_ext, rank_diagonal, Fintype.card_subtype]
    by_cases hβ : β = qval
    · rw [ite_pos hβ, hβ, sub_self]
      have hfilt : (Finset.univ.filter fun i : Fin m ↦ i.val < s).card =
          (Finset.univ.filter fun k : Fin (m + 1) ↦
            Fin.lastCases (motive := fun _ ↦ F) 0 d k ≠ 0).card :=
        Finset.card_nbij Fin.castSucc
          (fun i hi ↦ Finset.mem_coe.mpr <| Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa using (hd i).mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2⟩)
          (fun _ _ _ _ h ↦ Fin.castSucc_injective m h)
          (fun k hk ↦ by
            refine Fin.lastCases (fun hlast ↦ ?_) (fun i hi ↦ ⟨i, ?_, rfl⟩) k hk
            · have h0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hlast)).2
              simp at h0
            · exact Finset.mem_coe.mpr <| Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (hd i).mp (by simpa using (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2)⟩)
      rw [← hfilt, card_filter_val_lt hs]
    · rw [ite_neg hβ]
      have hsub_ne : β - qval ≠ 0 := sub_ne_zero.mpr hβ
      have hsplit : (Finset.univ.filter fun k : Fin (m + 1) ↦
            Fin.lastCases (motive := fun _ ↦ F) (β - qval) d k ≠ 0) =
          insert (Fin.last m)
            ((Finset.univ.filter fun j : Fin m ↦ j.val < s).map
              ⟨Fin.castSucc, Fin.castSucc_injective m⟩) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_map, Function.Embedding.coeFn_mk]
        refine Fin.lastCases ?_ (fun j ↦ ?_) k
        · simp [hsub_ne]
        · simp only [Fin.castSucc_ne_last, false_or, Fin.castSucc_inj, Fin.lastCases_castSucc, hd j]
          exact ⟨fun h ↦ ⟨j, h, rfl⟩, fun ⟨j', hj', heq⟩ ↦ heq ▸ hj'⟩
      have hnot : Fin.last m ∉ (Finset.univ.filter fun j : Fin m ↦ j.val < s).map
          ⟨Fin.castSucc, Fin.castSucc_injective m⟩ := by simp
      rw [hsplit, Finset.card_insert_of_notMem hnot, Finset.card_map, card_filter_val_lt hs]
  · rw [ite_neg hv]; push Not at hv; obtain ⟨i₀, hi₀_ge, hvi₀⟩ := hv
    exact rank_symBorder1_diagonal_of_ne_zero hd hi₀_ge (by simp [v₂, not_lt.mpr hi₀_ge, hvi₀]) _

/-- Zero-bordered embedding `Matrix.symCastUp` preserves matrix rank over any field $F$ with
$\mathrm{char}(F) \ne 2$. -/
theorem rank_symCastUp {F : Type*} [Field F] (hF : ringChar F ≠ 2) {m : ℕ}
    (A₀ : symmSubmodule (Fin m) F) : (symCastUp A₀).val.rank = A₀.val.rank := by
  classical
  obtain ⟨P, d, hP, hdiag, hd⟩ := exists_isUnit_transpose_mul_mul_eq_diagonal_of_rank hF A₀
  have hr : A₀.val.rank ≤ m := by simpa using A₀.val.rank_le_width
  rw [coe_symCastUp, rank_symBorder1_congr hP, mulVec_zero, hdiag, rank_symBorder1_diagonal hr hd]
  simp

private lemma three_le_card_of_ringChar_ne_two {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) : 3 ≤ Fintype.card F := by
  classical
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hF
  have h1m1 : (1 : F) ≠ -1 := fun h ↦ h2 (by linear_combination h)
  have h0m1 : (0 : F) ≠ -1 := fun h ↦ one_ne_zero (neg_eq_zero.mp h.symm)
  have hcard : ({(0 : F), 1, -1} : Finset F).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [zero_ne_one, h0m1]),
      Finset.card_insert_of_notMem (by simp [h1m1]), Finset.card_singleton]
  exact hcard ▸ Finset.card_le_univ _

private lemma exists_two_by_two_diag_congr {F : Type*} [Field F] [Finite F]
    (hF : ringChar F ≠ 2) {b₁ b₂ : F} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    ∃ Q : Matrix (Fin 2) (Fin 2) F,
      Q.det = 1 ∧ Qᵀ * diagonal ![b₁, b₂] * Q = diagonal ![1, b₁ * b₂] := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let w : Fin 2 → F := ![b₁, b₂]
  have hw : ∀ i : Fin 2, w i ≠ 0 := fun i ↦ by fin_cases i <;> assumption
  have hquad := TauCeti.card_sum_mul_sq_eq_of_card_eq_two_mul_add_two (F := F) (ι := Fin 2)
    hF (m := 0) (by simp) hw 1
  simp only [mul_zero, zero_add, pow_zero, pow_one, mul_one, one_ne_zero, ↓reduceIte] at hquad
  have hq3 : (3 : ℤ) ≤ Fintype.card F := by exact_mod_cast three_le_card_of_ringChar_ne_two hF
  have hchi_ge : (-1 : ℤ) ≤ quadraticChar F (-1 * ∏ i : Fin 2, w i) * -1 := by
    have hne : (-1 : F) * ∏ i : Fin 2, w i ≠ 0 :=
      mul_ne_zero (by norm_num) (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hw i)
    rcases quadraticChar_dichotomy hne with h | h <;> rw [h] <;> omega
  have hpos : 0 < (Finset.univ.filter fun x : Fin 2 → F ↦ ∑ i : Fin 2, w i * x i ^ 2 = 1).card := by
    have : (0 : ℤ) <
        ((Finset.univ.filter fun x : Fin 2 → F ↦ ∑ i : Fin 2, w i * x i ^ 2 = 1).card : ℤ) := by
      linarith
    exact_mod_cast this
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
  have hxy : b₁ * z 0 ^ 2 + b₂ * z 1 ^ 2 = 1 := by
    simpa [w, Fin.sum_univ_two] using (Finset.mem_filter.mp hz).2
  let Q : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then z 0 else -b₂ * z 1) else (if j = 0 then z 1 else b₁ * z 0)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  refine ⟨Q, ?_, ?_⟩
  · simp only [Q, det_fin_two, of_apply, h10, ↓reduceIte]; linear_combination hxy
  · ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, diagonal_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [Q, Fin.zero_eta, Fin.mk_one, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        h10, h01, ↓reduceIte]
    · linear_combination hxy
    · ring
    · ring
    · linear_combination b₁ * b₂ * hxy

private lemma symBorder1_zero_one_eq_reindex_fromBlocks {R : Type*} [Zero R] [One R] {m : ℕ}
    (P : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    symBorder1 P 0 1 =
      Matrix.reindex (finSumFinEquiv : Fin (m + 1) ⊕ Fin 1 ≃ Fin (m + 2))
        (finSumFinEquiv : Fin (m + 1) ⊕ Fin 1 ≃ Fin (m + 2))
        (Matrix.fromBlocks P 0 0 (1 : Matrix (Fin 1) (Fin 1) R)) := by
  let e : Fin (m + 1) ⊕ Fin 1 ≃ Fin (m + 2) := finSumFinEquiv
  have hi : ∀ i : Fin (m + 1), e (Sum.inl i) = Fin.castSucc i := fun _ ↦ by ext; simp [e]
  have hl : ∀ j : Fin 1, e (Sum.inr j) = Fin.last (m + 1) := fun j ↦ by ext; simp [e]
  ext a b; obtain ⟨x, rfl⟩ := e.surjective a; obtain ⟨y, rfl⟩ := e.surjective b
  change symBorder1 P 0 1 (e x) (e y) =
    Matrix.fromBlocks P 0 0 (1 : Matrix (Fin 1) (Fin 1) R) (e.symm (e x)) (e.symm (e y))
  rw [e.symm_apply_apply, e.symm_apply_apply]
  rcases x with i | i <;> rcases y with j | j
  · rw [hi i, hi j]; simp
  · rw [hi i, hl j]; simp
  · rw [hl i, hi j]; simp
  · rw [hl i, hl j]; fin_cases i; fin_cases j; simp

/-- **Canonical congruence form of nondegenerate diagonal matrices over odd finite fields**:
over any finite field $F$ with $\mathrm{char}(F) \ne 2$, every diagonal matrix
$\mathrm{diag}(d) \in \mathrm{Sym}_{m+1}(F)$ with all $d_i \ne 0$ admits
$Q \in \mathrm{SL}_{m+1}(F)$ ($\det Q = 1$, `IsUnit Q`) with
$Q^{\mathsf{T}} \mathrm{diag}(d) Q = \mathrm{symBorder1}(I_m, 0, \prod_i d_i)$. -/
theorem exists_isUnit_transpose_mul_mul_eq_symBorder1_one {F : Type*} [Field F] [Finite F]
    (hF : ringChar F ≠ 2) {m : ℕ} {d : Fin (m + 1) → F} (hd : ∀ i : Fin (m + 1), d i ≠ 0) :
    ∃ Q : Matrix (Fin (m + 1)) (Fin (m + 1)) F,
      Q.det = 1 ∧ IsUnit Q ∧ Qᵀ * diagonal d * Q = symBorder1 1 0 (∏ i : Fin (m + 1), d i) := by
  induction m with
  | zero =>
    refine ⟨1, det_one, isUnit_one, ?_⟩
    rw [transpose_one, Matrix.one_mul, Matrix.mul_one, Fin.prod_univ_one]
    ext i j; fin_cases i; fin_cases j
    have h0 : (0 : Fin 1) = Fin.last 0 := rfl
    simp only [Fin.zero_eta, diagonal_apply_eq]; rw [h0, symBorder1_last_last]
  | succ m ih =>
    let d' : Fin (m + 1) → F := d ∘ Fin.castSucc
    obtain ⟨Q₁, hdet₁, hunit₁, hQ₁⟩ := ih (d := d') (fun i ↦ hd (Fin.castSucc i))
    let b₁ : F := ∏ i : Fin (m + 1), d' i
    let b₂ : F := d (Fin.last (m + 1))
    obtain ⟨R₂, hdet₂, hR₂⟩ := exists_two_by_two_diag_congr hF (b₁ := b₁) (b₂ := b₂)
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd (Fin.castSucc i)) (hd (Fin.last (m + 1)))
    let e : Fin m ⊕ Fin 2 ≃ Fin (m + 2) := finSumFinEquiv
    have he_inl : ∀ i : Fin m, e (Sum.inl i) = Fin.castSucc (Fin.castSucc i) := fun _ ↦ by
      ext; simp [e]
    have he_inr0 : e (Sum.inr 0) = Fin.castSucc (Fin.last m) := by ext; simp [e]
    have he_inr1 : e (Sum.inr 1) = Fin.last (m + 1) := by ext; simp [e]
    let B₂ : Matrix (Fin (m + 2)) (Fin (m + 2)) F :=
      Matrix.reindex e e (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) F) 0 0 R₂)
    have hdetB₂ : B₂.det = 1 := by simp [B₂, det_fromBlocks_zero₂₁, hdet₂]
    have hunitB₂ : IsUnit B₂ := (isUnit_iff_isUnit_det B₂).mpr (hdetB₂ ▸ isUnit_one)
    have hdet_bd : (symBorder1 Q₁ 0 1).det = 1 := by
      rw [symBorder1_zero_one_eq_reindex_fromBlocks, det_reindex_self, det_fromBlocks_zero₂₁,
        hdet₁, det_one, mul_one]
    let Q : Matrix (Fin (m + 2)) (Fin (m + 2)) F := symBorder1 Q₁ 0 1 * B₂
    have hstep1 : (symBorder1 Q₁ 0 1)ᵀ * diagonal d * symBorder1 Q₁ 0 1 =
        symBorder1 (symBorder1 1 0 b₁) 0 b₂ := by
      have hd_eq : diagonal d = symBorder1 (diagonal d') 0 b₂ := by
        ext a b; refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;> refine Fin.lastCases ?_ (fun b' ↦ ?_) b
          <;> simp [diagonal_apply, d', b₂, fin_last_ne_castSucc, Fin.castSucc_ne_last]
      rw [hd_eq, transpose_symBorder1_zero_one_mul, mulVec_zero, hQ₁]
    have hpair_eq : ∀ c₁ c₂ : F,
        symBorder1 (symBorder1 (1 : Matrix (Fin m) (Fin m) F) 0 c₁) 0 c₂ =
          Matrix.reindex e e
            (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) F) 0 0 (diagonal ![c₁, c₂])) :=
      fun c₁ c₂ ↦ by
        ext a b; obtain ⟨x, rfl⟩ := e.surjective a; obtain ⟨y, rfl⟩ := e.surjective b
        change symBorder1 (symBorder1 1 0 c₁) 0 c₂ (e x) (e y) =
          Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) F) 0 0 (diagonal ![c₁, c₂])
            (e.symm (e x)) (e.symm (e y))
        rw [e.symm_apply_apply, e.symm_apply_apply]
        rcases x with i | i <;> rcases y with j | j
        · rw [he_inl i, he_inl j]; simp
        · fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
            [rw [he_inl i, he_inr0]; rw [he_inl i, he_inr1]] <;> simp
        · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
            [rw [he_inr0, he_inl j]; rw [he_inr1, he_inl j]] <;> simp
        · fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
            [rw [he_inr0]; rw [he_inr0, he_inr1]; rw [he_inr1, he_inr0]; rw [he_inr1]] <;> simp
    have hprod : b₁ * b₂ = ∏ i : Fin (m + 2), d i := by rw [Fin.prod_univ_castSucc]; rfl
    refine ⟨Q, by rw [det_mul, hdet_bd, hdetB₂, mul_one],
      (isUnit_symBorder1_zero_one hunit₁).mul hunitB₂, ?_⟩
    calc Qᵀ * diagonal d * Q
        = B₂ᵀ * ((symBorder1 Q₁ 0 1)ᵀ * diagonal d * symBorder1 Q₁ 0 1) * B₂ := by
          dsimp only [Q]; simp only [transpose_mul, Matrix.mul_assoc]
      _ = B₂ᵀ * Matrix.reindex e e (Matrix.fromBlocks 1 0 0 (diagonal ![b₁, b₂])) * B₂ := by
          rw [hstep1, hpair_eq]
      _ = Matrix.reindex e e (Matrix.fromBlocks 1 0 0 (R₂ᵀ * diagonal ![b₁, b₂] * R₂)) := by
          dsimp only [B₂]
          simp [reindex_apply, transpose_submatrix, submatrix_mul_equiv, fromBlocks_transpose,
            fromBlocks_multiply, Matrix.mul_assoc]
      _ = symBorder1 1 0 (∏ i : Fin (m + 2), d i) := by
          rw [hR₂, ← hpair_eq 1 (b₁ * b₂), symBorder1_one_zero_one, hprod]

end SymBorder1

end Matrix

/-! ### 3. Paired rank classes, trace bicharacter, and parity-collapsed character sums -/

namespace AssociationScheme

private lemma ite_pos {α : Type*} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := ite_eq_left_iff.mpr fun h' ↦ absurd h h'

private lemma ite_neg {α : Type*} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := ite_eq_right_iff.mpr fun h' ↦ absurd h' h

section RankClassAndBichar

private lemma matrix_eq_zero_of_rank_eq_zero {F : Type*} [Field F] {m : ℕ}
    {M : Matrix (Fin m) (Fin m) F} (hr : M.rank = 0) : M = 0 := by
  obtain ⟨L, R, rfl⟩ := Matrix.exists_eq_mul_of_rank_le M (le_of_eq hr)
  ext i j; simp [Matrix.mul_apply]

/-- Paired rank-class map on $\mathrm{Sym}_m(F)$ sending $A$ to
$\lfloor (\mathrm{rank}(A) + 1) / 2 \rfloor \in \{0, \dots, \lfloor (m + 1) / 2 \rfloor\}$. -/
noncomputable def symRankClass (F : Type*) [Field F] (m : ℕ)
    (A : Matrix.symmSubmodule (Fin m) F) : Fin ((m + 1) / 2 + 1) :=
  ⟨(A.val.rank + 1) / 2, by
    have hr : A.val.rank ≤ m := by simpa using A.val.rank_le_width
    omega⟩

theorem symRankClass_def (F : Type*) [Field F] (m : ℕ) (A : Matrix.symmSubmodule (Fin m) F) :
    (symRankClass F m A).val = (A.val.rank + 1) / 2 := by rfl

@[simp, grind =] theorem symRankClass_val (F : Type*) [Field F] (m : ℕ)
    (A : Matrix.symmSubmodule (Fin m) F) :
    (symRankClass F m A).val = (A.val.rank + 1) / 2 := by rfl

@[simp] theorem symRankClass_zero (F : Type*) [Field F] (m : ℕ) : symRankClass F m 0 = 0 := by
  ext; simp

/-- A symmetric matrix $A \in \mathrm{Sym}_m(F)$ has `symRankClass F m A = 0` if and only if
$A = 0$. -/
@[simp] theorem symRankClass_eq_zero_iff (F : Type*) [Field F] (m : ℕ)
    (A : Matrix.symmSubmodule (Fin m) F) : symRankClass F m A = 0 ↔ A = 0 := by
  rw [Fin.ext_iff, symRankClass_val, Fin.val_zero]
  exact ⟨fun h ↦ Subtype.ext (matrix_eq_zero_of_rank_eq_zero (by omega)),
    fun h ↦ by subst h; simp⟩

@[simp] theorem symRankClass_neg (F : Type*) [Field F] (m : ℕ)
    (A : Matrix.symmSubmodule (Fin m) F) :
    symRankClass F m (-A) = symRankClass F m A := by ext; simp [Matrix.rank_neg]

@[simp] theorem symRankClass_unitCongrSymmEquiv {F : Type*} [Field F] {m : ℕ}
    {P : Matrix (Fin m) (Fin m) F} (hP : IsUnit P) (A : Matrix.symmSubmodule (Fin m) F) :
    symRankClass F m (Matrix.unitCongrSymmEquiv hP A) = symRankClass F m A := by
  ext; rw [symRankClass_val, symRankClass_val, Matrix.rank_unitCongrSymmEquiv hP A]

/-- For $1 \le k \le \lfloor (m + 1) / 2 \rfloor$, `symRankClass F m A = k` holds if and only if
$\mathrm{rank}(A) = 2k - 1$ or $\mathrm{rank}(A) = 2k$. -/
theorem symRankClass_eq_iff_of_one_le {F : Type*} [Field F] {m : ℕ}
    {k : Fin ((m + 1) / 2 + 1)} (hk : 1 ≤ k.val) (A : Matrix.symmSubmodule (Fin m) F) :
    symRankClass F m A = k ↔ A.val.rank = 2 * k.val - 1 ∨ A.val.rank = 2 * k.val := by
  rw [Fin.ext_iff, symRankClass_val]; omega

/-- Over any field $F$ and dimension $m \in \mathbb{N}$, the paired rank-class map
`symRankClass F m` is surjective onto `Fin ((m + 1) / 2 + 1)`. -/
theorem symRankClass_surjective (F : Type*) [Field F] (m : ℕ) :
    Function.Surjective (symRankClass F m) := by
  classical
  intro k; by_cases hk0 : k.val = 0
  · exact ⟨0, Fin.ext (by simp [hk0])⟩
  · let r : ℕ := 2 * k.val - 1
    have hr_le : r ≤ m := by omega
    let d : Fin m → F := fun i ↦ if i.val < r then 1 else 0
    refine ⟨⟨Matrix.diagonal d, Matrix.isSymm_diagonal d⟩, Fin.ext ?_⟩
    rw [symRankClass_val, Matrix.rank_diagonal, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun i : Fin m ↦ d i ≠ 0) =
        Finset.univ.filter fun i : Fin m ↦ i.val < r := by ext i; simp [d]
    have hcard : (Finset.univ : Finset (Fin r)).card =
        (Finset.univ.filter fun i : Fin m ↦ i.val < r).card :=
      Finset.card_nbij (fun j : Fin r ↦ (⟨j.val, lt_of_lt_of_le j.isLt hr_le⟩ : Fin m))
        (fun j _ ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩))
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2⟩,
          Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩)
    rw [hfilt, ← hcard, Finset.card_univ, Fintype.card_fin]; omega

/-- Standard symmetric trace bicharacter $\chi(A, B) = \psi(\mathrm{tr}(AB))$ on
`Matrix.symmSubmodule (Fin m) F` over a finite field $F$. -/
noncomputable def symTraceBichar {F : Type*} [Field F] [Finite F] {m : ℕ}
    (A B : Matrix.symmSubmodule (Fin m) F) : ℂ :=
  AddChar.FiniteField.stdAddChar F (Matrix.trace (A.val * B.val))

theorem symTraceBichar_def {F : Type*} [Field F] [Finite F] {m : ℕ}
    (A B : Matrix.symmSubmodule (Fin m) F) :
    symTraceBichar A B = AddChar.FiniteField.stdAddChar F (Matrix.trace (A.val * B.val)) := by rfl

@[simp] theorem symTraceBichar_zero_left {F : Type*} [Field F] [Finite F] {m : ℕ}
    (B : Matrix.symmSubmodule (Fin m) F) :
    symTraceBichar (0 : Matrix.symmSubmodule (Fin m) F) B = 1 := by simp [symTraceBichar_def]

@[simp] theorem symTraceBichar_zero_right {F : Type*} [Field F] [Finite F] {m : ℕ}
    (A : Matrix.symmSubmodule (Fin m) F) :
    symTraceBichar A (0 : Matrix.symmSubmodule (Fin m) F) = 1 := by simp [symTraceBichar_def]

theorem symTraceBichar_add_left {F : Type*} [Field F] [Finite F] {m : ℕ}
    (A₁ A₂ B : Matrix.symmSubmodule (Fin m) F) :
    symTraceBichar (A₁ + A₂) B = symTraceBichar A₁ B * symTraceBichar A₂ B := by
  simp [symTraceBichar_def, add_mul, Matrix.trace_add, AddChar.map_add_eq_mul]

theorem symTraceBichar_add_right {F : Type*} [Field F] [Finite F] {m : ℕ}
    (A B₁ B₂ : Matrix.symmSubmodule (Fin m) F) :
    symTraceBichar A (B₁ + B₂) = symTraceBichar A B₁ * symTraceBichar A B₂ := by
  simp [symTraceBichar_def, mul_add, Matrix.trace_add, AddChar.map_add_eq_mul]

theorem symTraceBichar_symm {F : Type*} [Field F] [Finite F] {m : ℕ}
    (A B : Matrix.symmSubmodule (Fin m) F) :
    symTraceBichar A B = symTraceBichar B A := by
  rw [symTraceBichar_def, symTraceBichar_def, Matrix.trace_mul_comm]

theorem symTraceBichar_conj {F : Type*} [Field F] [Finite F] {m : ℕ}
    (A B : Matrix.symmSubmodule (Fin m) F) :
    star (symTraceBichar A B) = symTraceBichar (-A) B := by
  let p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F p
  have hmul : symTraceBichar A B * symTraceBichar (-A) B = 1 := by
    rw [← symTraceBichar_add_left, add_neg_cancel, symTraceBichar_zero_left]
  have hpow : (symTraceBichar A B) ^ p = 1 := by
    rw [symTraceBichar_def, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero F p,
      zero_mul, AddChar.map_zero_eq_one]
  have hnorm : ‖symTraceBichar A B‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.ne_zero).mp (by rw [← norm_pow, hpow, norm_one])
  have hstar : symTraceBichar A B * star (symTraceBichar A B) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow,
      Complex.ofReal_one]
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hmul) (hstar.trans hmul.symm)

/-- Adjointness of congruence under `symTraceBichar`:
$\chi(P^{\mathsf{T}} A P, B) = \chi(A, P B P^{\mathsf{T}})$. -/
theorem symTraceBichar_mul_mul_transpose {F : Type*} [Field F] [Finite F] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) F) (A B : Matrix.symmSubmodule (Fin m) F) :
    symTraceBichar ⟨Pᵀ * A.val * P, by
        rw [Matrix.mem_symmSubmodule_iff, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, A.property, Matrix.mul_assoc]⟩ B =
      symTraceBichar A ⟨P * B.val * Pᵀ, by
        rw [Matrix.mem_symmSubmodule_iff, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, B.property, Matrix.mul_assoc]⟩ := by
  simp only [symTraceBichar_def]; congr 1
  have h1 : Pᵀ * A.val * P * B.val = Pᵀ * (A.val * P * B.val) := by simp only [Matrix.mul_assoc]
  have h2 : A.val * P * B.val * Pᵀ = A.val * (P * B.val * Pᵀ) := by simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm, h2]

/-- **Nondegeneracy of `symTraceBichar` in odd characteristic**: over any finite field $F$ with
$\mathrm{char}(F) \ne 2$, if $\chi(A, B) = 1$ for every $B \in \mathrm{Sym}_m(F)$, then $A = 0$. -/
theorem symTraceBichar_nondeg {F : Type*} [Field F] [Finite F] {m : ℕ}
    (hF : ringChar F ≠ 2) (A : Matrix.symmSubmodule (Fin m) F)
    (hA : ∀ B : Matrix.symmSubmodule (Fin m) F, symTraceBichar A B = 1) : A = 0 := by
  classical
  by_contra hne
  obtain ⟨i, j, hij_ne⟩ : ∃ i j : Fin m, A.val i j ≠ 0 := by
    by_contra! hall; exact hne (Subtype.ext (Matrix.ext fun i j ↦ hall i j))
  have h2 : (2 : F) ≠ 0 := by
    intro h20
    have hdvd : ringChar F ∣ 2 := by rw [← CharP.cast_eq_zero_iff F (ringChar F) 2]; norm_cast
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
    · exact (CharP.char_is_prime F (ringChar F)).ne_one h1
    · exact hF h2'
  obtain ⟨z, hz⟩ : ∃ z : F, AddChar.FiniteField.stdAddChar F z ≠ 1 := by
    by_contra! hall; exact AddChar.FiniteField.stdAddChar_ne_one F (DFunLike.ext _ _ hall)
  have htr_single : ∀ (a b : Fin m) (c : F),
      Matrix.trace (A.val * Matrix.single a b c) = A.val b a * c := fun a b c ↦ by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single b (fun k _ hkb ↦ by
      rw [Finset.sum_eq_zero fun l _ ↦ by simp [Ne.symm hkb]]) (by simp)]
    rw [Finset.sum_eq_single a (fun l _ hla ↦ by simp [Ne.symm hla]) (by simp)]; simp
  by_cases hij : i = j
  · subst hij; let c : F := z * (A.val i i)⁻¹
    let B : Matrix.symmSubmodule (Fin m) F :=
      ⟨Matrix.single i i c, by rw [Matrix.mem_symmSubmodule_iff, Matrix.transpose_single]⟩
    have hval := hA B; rw [symTraceBichar_def, htr_single i i c] at hval
    have hmul : A.val i i * c = z := by dsimp [c]; field_simp [hij_ne]
    exact hz (hmul ▸ hval)
  · let c : F := z * (2 * A.val i j)⁻¹
    let B : Matrix.symmSubmodule (Fin m) F :=
      ⟨Matrix.single i j c + Matrix.single j i c, by
        rw [Matrix.mem_symmSubmodule_iff, Matrix.transpose_add, Matrix.transpose_single,
          Matrix.transpose_single, add_comm]⟩
    have hji : A.val j i = A.val i j := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun A.property i) j
    have htr : Matrix.trace (A.val * B.val) = z := by
      change Matrix.trace (A.val * (Matrix.single i j c + Matrix.single j i c)) = z
      rw [mul_add, Matrix.trace_add, htr_single i j c, htr_single j i c, hji]
      dsimp [c]; have h2a : 2 * A.val i j ≠ 0 := mul_ne_zero h2 hij_ne
      field_simp [h2a]; ring
    exact hz (htr ▸ symTraceBichar_def A B ▸ hA B)

end RankClassAndBichar

section RankCharSumAndBorderFibers

/-- Class character sum over symmetric $m \times m$ matrices of paired rank class $k$:
$$\mathrm{symRankCharSum}(F, m, k, A) =
\sum_{B \in \mathrm{Sym}_m(F) : \lfloor (\mathrm{rank}(B)+1)/2 \rfloor = k} \chi(A, B).$$ -/
noncomputable def symRankCharSum (F : Type*) [Field F] [Finite F] (m k : ℕ)
    (A : Matrix.symmSubmodule (Fin m) F) : ℂ :=
  ∑ B ∈ (Set.toFinite {B : Matrix.symmSubmodule (Fin m) F | (B.val.rank + 1) / 2 = k}).toFinset,
    symTraceBichar A B

theorem symRankCharSum_eq_sum (F : Type*) [Field F] [Fintype F] (m k : ℕ)
    (A : Matrix.symmSubmodule (Fin m) F)
    [DecidablePred fun B : Matrix.symmSubmodule (Fin m) F ↦ (B.val.rank + 1) / 2 = k] :
    symRankCharSum F m k A =
      ∑ B ∈ Finset.univ.filter (fun B : Matrix.symmSubmodule (Fin m) F ↦ (B.val.rank + 1) / 2 = k),
        symTraceBichar A B := by rw [symRankCharSum]; congr 1; ext B; simp

@[simp]
theorem symRankCharSum_zero_class (F : Type*) [Field F] [Finite F] (m : ℕ)
    (A : Matrix.symmSubmodule (Fin m) F) : symRankCharSum F m 0 A = 1 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F; rw [symRankCharSum_eq_sum]
  have hfilt : (Finset.univ.filter fun B : Matrix.symmSubmodule (Fin m) F ↦
      (B.val.rank + 1) / 2 = 0) = {0} := by
    ext B; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ Subtype.ext (matrix_eq_zero_of_rank_eq_zero (by omega)),
      fun h ↦ by subst h; simp⟩
  rw [hfilt, Finset.sum_singleton, symTraceBichar_zero_right]

theorem symRankCharSum_eq_zero_of_gt (F : Type*) [Field F] [Finite F] {m k : ℕ}
    (hk : (m + 1) / 2 < k) (A : Matrix.symmSubmodule (Fin m) F) :
    symRankCharSum F m k A = 0 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F; rw [symRankCharSum_eq_sum]
  refine Finset.sum_eq_zero fun B hB ↦ ?_
  have hr : B.val.rank ≤ m := by simpa using B.val.rank_le_width
  have hBk := (Finset.mem_filter.mp hB).2; omega

/-- Congruence invariance of `symRankCharSum` under $A \mapsto P^{\mathsf{T}} A P$ (`IsUnit P`). -/
theorem symRankCharSum_unitCongrSymmEquiv {F : Type*} [Field F] [Finite F] {m : ℕ}
    {P : Matrix (Fin m) (Fin m) F} (hP : IsUnit P) (k : ℕ)
    (A : Matrix.symmSubmodule (Fin m) F) :
    symRankCharSum F m k (Matrix.unitCongrSymmEquiv hP A) = symRankCharSum F m k A := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  rw [symRankCharSum_eq_sum, symRankCharSum_eq_sum]
  have hPt : IsUnit Pᵀ := by
    rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
  let e := Matrix.unitCongrSymmEquiv hPt
  have hterm : ∀ B : Matrix.symmSubmodule (Fin m) F,
      symTraceBichar (Matrix.unitCongrSymmEquiv hP A) B = symTraceBichar A (e B) := fun B ↦ by
    have heB : e B = ⟨P * B.val * Pᵀ, by
        rw [Matrix.mem_symmSubmodule_iff, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, B.property, Matrix.mul_assoc]⟩ :=
      Subtype.ext (by change Pᵀᵀ * B.val * Pᵀ = P * B.val * Pᵀ; rw [Matrix.transpose_transpose])
    rw [heB]; exact symTraceBichar_mul_mul_transpose P A B
  simp_rw [hterm]
  refine Finset.sum_nbij e (fun B hB ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun C hC ↦ ⟨e.symm C, ?_, e.apply_symm_apply C⟩) (fun _ _ ↦ rfl)
  · rw [Finset.mem_filter] at hB ⊢
    exact ⟨Finset.mem_univ _, by rw [Matrix.rank_unitCongrSymmEquiv hPt B]; exact hB.2⟩
  · rw [Finset.mem_coe, Finset.mem_filter] at hC ⊢
    have hr : (e (e.symm C)).val.rank = (e.symm C).val.rank := Matrix.rank_unitCongrSymmEquiv hPt _
    rw [e.apply_symm_apply] at hr; exact ⟨Finset.mem_univ _, hr ▸ hC.2⟩

private lemma card_filter_zero_tail (F : Type*) [Zero F] [Fintype F] {m s : ℕ} (hs : s ≤ m)
    [DecidablePred fun v : Fin m → F ↦ ∀ i : Fin m, s ≤ i.val → v i = 0] :
    (Finset.univ.filter fun v : Fin m → F ↦ ∀ i : Fin m, s ≤ i.val → v i = 0).card =
      Fintype.card F ^ s := by
  have hbij : {v : Fin m → F // ∀ i : Fin m, s ≤ i.val → v i = 0} ≃ (Fin s → F) :=
    { toFun := fun ⟨v, _⟩ j ↦ v ⟨j.val, lt_of_lt_of_le j.isLt hs⟩
      invFun := fun w ↦ ⟨fun i ↦ if hi : i.val < s then w ⟨i.val, hi⟩ else 0,
        fun i hi ↦ by simp [not_lt.mpr hi]⟩
      left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext <| funext fun i ↦ by
        by_cases hi : i.val < s <;> simp [hi, fun h : ¬ i.val < s ↦ hv i (not_lt.mp h)]
      right_inv := fun w ↦ funext fun j ↦ by simp [j.isLt] }
  rw [← Fintype.card_subtype, Fintype.card_congr hbij, Fintype.card_fun, Fintype.card_fin]

/-- **Exact rank-fiber counts for one-step symmetric border matrices**: over a finite field $F$ of
characteristic $\ne 2$ ($q = |F|$), for $B' \in \mathrm{Sym}_m(F)$ of rank $s$, among $(u, \beta)$
there are $q^s$ of rank $s$, $q^{s+1} - q^s$ of rank $s + 1$, $q^{m+1} - q^{s+1}$ of rank $s + 2$,
and $0$ otherwise. -/
theorem card_symBorder1_rank_eq {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2)
    {m : ℕ} (B' : Matrix.symmSubmodule (Fin m) F) (r : ℕ)
    [DecidablePred fun p : (Fin m → F) × F ↦ (Matrix.symBorder1 B'.val p.1 p.2).rank = r] :
    (Finset.univ.filter fun p : (Fin m → F) × F ↦
      (Matrix.symBorder1 B'.val p.1 p.2).rank = r).card =
      if r = B'.val.rank then Fintype.card F ^ B'.val.rank
      else if r = B'.val.rank + 1 then
        Fintype.card F ^ (B'.val.rank + 1) - Fintype.card F ^ B'.val.rank
      else if r = B'.val.rank + 2 then
        Fintype.card F ^ (m + 1) - Fintype.card F ^ (B'.val.rank + 1)
      else 0 := by
  classical
  set s := B'.val.rank
  have hs_le : s ≤ m := by simpa [s] using B'.val.rank_le_width
  obtain ⟨P, d, hP, hdiag, hd⟩ := Matrix.exists_isUnit_transpose_mul_mul_eq_diagonal_of_rank hF B'
  have hPt : IsUnit Pᵀ := by
    rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
  let Q : Matrix (Fin m) (Fin m) F := ↑hPt.unit⁻¹
  have hQP : Q * Pᵀ = 1 := hPt.val_inv_mul; have hPQ : Pᵀ * Q = 1 := hPt.mul_val_inv
  let e : (Fin m → F) × F ≃ (Fin m → F) × F :=
    { toFun := fun p ↦ (Pᵀ *ᵥ p.1, p.2), invFun := fun p ↦ (Q *ᵥ p.1, p.2)
      left_inv := fun ⟨u, β⟩ ↦ Prod.ext
        (by dsimp only; rw [Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec]) rfl
      right_inv := fun ⟨v, β⟩ ↦ Prod.ext
        (by dsimp only; rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]) rfl }
  have he_app : ∀ p, e p = (Pᵀ *ᵥ p.1, p.2) := fun _ ↦ rfl
  have he_sym : ∀ q, e.symm q = (Q *ᵥ q.1, q.2) := fun _ ↦ rfl
  have hrank_u : ∀ u β, (Matrix.symBorder1 B'.val u β).rank =
      (Matrix.symBorder1 (Matrix.diagonal d) (Pᵀ *ᵥ u) β).rank :=
    fun u β ↦ by rw [Matrix.rank_symBorder1_congr hP, hdiag]
  have hbij_card :
      (Finset.univ.filter fun p : (Fin m → F) × F ↦
        (Matrix.symBorder1 B'.val p.1 p.2).rank = r).card =
      (Finset.univ.filter fun p : (Fin m → F) × F ↦
        (Matrix.symBorder1 (Matrix.diagonal d) p.1 p.2).rank = r).card :=
    Finset.card_nbij e
      (fun p hp ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
        exact ⟨Finset.mem_univ _, by rw [he_app, ← hrank_u p.1 p.2]; exact hp.2⟩)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun q hq ↦ ⟨e.symm q, by
        rw [Finset.mem_coe, Finset.mem_filter] at hq ⊢; refine ⟨Finset.mem_univ _, ?_⟩
        rw [hrank_u, he_sym, Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]; exact hq.2,
        e.apply_symm_apply q⟩)
  rw [hbij_card]
  let Z : Finset (Fin m → F) := Finset.univ.filter fun v : Fin m → F ↦
    ∀ i : Fin m, s ≤ i.val → v i = 0
  let NZ : Finset (Fin m → F) := Finset.univ.filter fun v : Fin m → F ↦
    ¬ ∀ i : Fin m, s ≤ i.val → v i = 0
  have hZ_card : Z.card = Fintype.card F ^ s := card_filter_zero_tail F hs_le
  have hNZ_card : NZ.card = Fintype.card F ^ m - Fintype.card F ^ s := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m → F)))
      (p := fun v : Fin m → F ↦ ∀ i : Fin m, s ≤ i.val → v i = 0)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hadd
    change Z.card + NZ.card = Fintype.card F ^ m at hadd; omega
  let qval : (Fin m → F) → F := fun v ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < s), (d i)⁻¹ * (v i) ^ 2
  have hrank_d : ∀ v : Fin m → F, ∀ β : F,
      (Matrix.symBorder1 (Matrix.diagonal d) v β).rank =
        if ∀ i : Fin m, s ≤ i.val → v i = 0 then
          if β = qval v then s else s + 1
        else s + 2 := fun v β ↦ Matrix.rank_symBorder1_diagonal hs_le hd v β
  by_cases hrs : r = s
  · subst hrs; rw [ite_pos rfl]
    have hset : (Finset.univ.filter fun p : (Fin m → F) × F ↦
        (Matrix.symBorder1 (Matrix.diagonal d) p.1 p.2).rank = s) =
        Z.biUnion (fun v ↦ {(v, qval v)}) := by
      ext ⟨v, β⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_singleton, Prod.mk.injEq, Z, hrank_d v β]
      by_cases hv : ∀ i : Fin m, s ≤ i.val → v i = 0
      · by_cases hβ : β = qval v
        · rw [ite_pos hv, ite_pos hβ]; exact ⟨fun _ ↦ ⟨v, hv, rfl, hβ⟩, fun _ ↦ rfl⟩
        · rw [ite_pos hv, ite_neg hβ]; exact ⟨fun h ↦ by omega, fun ⟨_, _, rfl, hq⟩ ↦ absurd hq hβ⟩
      · rw [ite_neg hv]; exact ⟨fun h ↦ by omega, fun ⟨_, hv', rfl, _⟩ ↦ absurd hv' hv⟩
    rw [hset, Finset.card_biUnion (fun v₁ _ v₂ _ hne ↦ by simp [hne])]; simp [hZ_card]
  · rw [ite_neg hrs]
    by_cases hrs1 : r = s + 1
    · subst hrs1; rw [ite_pos rfl]
      have hset : (Finset.univ.filter fun p : (Fin m → F) × F ↦
          (Matrix.symBorder1 (Matrix.diagonal d) p.1 p.2).rank = s + 1) =
          Z.biUnion (fun v ↦ (Finset.univ.erase (qval v)).map
            ⟨fun β ↦ (v, β), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := by
        ext ⟨v, β⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_map, Finset.mem_erase, Z, hrank_d v β]
        by_cases hv : ∀ i : Fin m, s ≤ i.val → v i = 0
        · by_cases hβ : β = qval v
          · rw [ite_pos hv, ite_pos hβ]; refine ⟨fun h ↦ by omega, fun ⟨_, _, _, hb', heq⟩ ↦ ?_⟩
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact absurd hβ hb'.1
          · rw [ite_pos hv, ite_neg hβ]; exact ⟨fun _ ↦ ⟨v, hv, β, ⟨hβ, trivial⟩, rfl⟩, fun _ ↦ rfl⟩
        · rw [ite_neg hv]
          exact ⟨fun h ↦ by omega, fun ⟨_, hv', _, _, heq⟩ ↦ absurd ((Prod.mk.inj heq).1 ▸ hv') hv⟩
      rw [hset, Finset.card_biUnion (fun v₁ _ v₂ _ hne ↦ Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
        simp only [Finset.mem_map] at hp1 hp2
        obtain ⟨_, _, rfl⟩ := hp1; obtain ⟨_, _, heq⟩ := hp2
        exact hne (Prod.mk.inj heq).1.symm)]
      have hcard_erase : ∀ v ∈ Z, ((Finset.univ.erase (qval v)).map
          ⟨fun β : F ↦ (v, β), fun _ _ h ↦ (Prod.mk.inj h).2⟩).card = Fintype.card F - 1 :=
        fun _ _ ↦ by simp
      rw [Finset.sum_congr rfl hcard_erase, Finset.sum_const, smul_eq_mul, hZ_card,
        Nat.mul_sub_left_distrib, mul_one, ← pow_succ]
    · rw [ite_neg hrs1]
      by_cases hrs2 : r = s + 2
      · subst hrs2; rw [ite_pos rfl]
        have hset : (Finset.univ.filter fun p : (Fin m → F) × F ↦
            (Matrix.symBorder1 (Matrix.diagonal d) p.1 p.2).rank = s + 2) =
            NZ ×ˢ (Finset.univ : Finset F) := by
          ext ⟨v, β⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true,
            NZ, hrank_d v β]
          by_cases hv : ∀ i : Fin m, s ≤ i.val → v i = 0
          · by_cases hβ : β = qval v <;>
              [rw [ite_pos hv, ite_pos hβ]; rw [ite_pos hv, ite_neg hβ]] <;>
              exact ⟨fun h ↦ by omega, fun h ↦ absurd hv h⟩
          · rw [ite_neg hv]; exact ⟨fun _ ↦ hv, fun _ ↦ rfl⟩
        rw [hset, Finset.card_product, Finset.card_univ, hNZ_card, Nat.sub_mul, ← pow_succ,
          ← pow_succ]
      · rw [ite_neg hrs2, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ⟨v, β⟩ _; rw [hrank_d v β]
        by_cases hv : ∀ i : Fin m, s ≤ i.val → v i = 0
        · by_cases hβ : β = qval v <;>
            [rw [ite_pos hv, ite_pos hβ]; rw [ite_pos hv, ite_neg hβ]] <;> omega
        · rw [ite_neg hv]; exact Ne.symm hrs2

/-- **Parity collapse of paired rank-class fibers for bordered symmetric matrices**: over a finite
field $F$ of characteristic $\ne 2$ with $q = |F|$, for any $B' \in \mathrm{Sym}_m(F)$ with paired
rank class $j = \lfloor (\mathrm{rank}(B') + 1) / 2 \rfloor$, the number of pairs
$(u, \beta) \in F^m \times F$ with
$\lfloor (\mathrm{rank}(\mathrm{symBorder1}(B', u, \beta)) + 1) / 2 \rfloor = k$ depends *only*
on $j$: it equals $q^{2j}$ if $k = j$, $q^{m+1} - q^{2j}$ if $k = j + 1$, and $0$ otherwise. -/
theorem card_symBorder1_symRankClass_eq {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2)
    {m : ℕ} (B' : Matrix.symmSubmodule (Fin m) F) (k : ℕ)
    [DecidablePred fun p : (Fin m → F) × F ↦
      ((Matrix.symBorder1 B'.val p.1 p.2).rank + 1) / 2 = k] :
    (Finset.univ.filter fun p : (Fin m → F) × F ↦
      ((Matrix.symBorder1 B'.val p.1 p.2).rank + 1) / 2 = k).card =
      if k = (B'.val.rank + 1) / 2 then Fintype.card F ^ (2 * ((B'.val.rank + 1) / 2))
      else if k = (B'.val.rank + 1) / 2 + 1 then
        Fintype.card F ^ (m + 1) - Fintype.card F ^ (2 * ((B'.val.rank + 1) / 2))
      else 0 := by
  classical
  set s := B'.val.rank with hs_def
  set j := (s + 1) / 2
  set q := Fintype.card F
  have hq_pos : 0 < q := Fintype.card_pos_iff.mpr ⟨0⟩
  have hs_le : s ≤ m := by simpa [s] using B'.val.rank_le_width
  let F_r : ℕ → Finset ((Fin m → F) × F) := fun r ↦
    Finset.univ.filter fun p ↦ (Matrix.symBorder1 B'.val p.1 p.2).rank = r
  have hdisj01 : Disjoint (F_r s) (F_r (s + 1)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hdisj12 : Disjoint (F_r (s + 1)) (F_r (s + 2)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hcard0 : (F_r s).card = q ^ s := by
    have h := card_symBorder1_rank_eq hF B' s; rw [← hs_def, ite_pos rfl] at h; exact h
  have hcard1 : (F_r (s + 1)).card = q ^ (s + 1) - q ^ s := by
    have h := card_symBorder1_rank_eq hF B' (s + 1)
    rw [← hs_def, ite_neg (by omega), ite_pos rfl] at h; exact h
  have hcard2 : (F_r (s + 2)).card = q ^ (m + 1) - q ^ (s + 1) := by
    have h := card_symBorder1_rank_eq hF B' (s + 2)
    rw [← hs_def, ite_neg (by omega), ite_neg (by omega), ite_pos rfl] at h; exact h
  have hrange : ∀ p : (Fin m → F) × F,
      (Matrix.symBorder1 B'.val p.1 p.2).rank = s ∨
      (Matrix.symBorder1 B'.val p.1 p.2).rank = s + 1 ∨
      (Matrix.symBorder1 B'.val p.1 p.2).rank = s + 2 := fun p ↦ by
    by_contra! hnot
    have h0 := card_symBorder1_rank_eq hF B' (Matrix.symBorder1 B'.val p.1 p.2).rank
    rw [← hs_def, ite_neg hnot.1, ite_neg hnot.2.1, ite_neg hnot.2.2,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    exact h0 (Finset.mem_univ p) rfl
  have hpow_s_s1 : q ^ s ≤ q ^ (s + 1) := Nat.pow_le_pow_right hq_pos (Nat.le_succ s)
  have hpow_s1_m1 : q ^ (s + 1) ≤ q ^ (m + 1) :=
    Nat.pow_le_pow_right hq_pos (Nat.succ_le_succ hs_le)
  have hadd01 : q ^ s + (q ^ (s + 1) - q ^ s) = q ^ (s + 1) := Nat.add_sub_of_le hpow_s_s1
  have hadd12 : (q ^ (s + 1) - q ^ s) + (q ^ (m + 1) - q ^ (s + 1)) = q ^ (m + 1) - q ^ s := by
    omega
  rcases Nat.even_or_odd' s with ⟨t, hs_eq | hs_eq⟩
  · have hj : j = t := by omega
    by_cases hkj : k = j
    · subst hkj; rw [ite_pos rfl]
      have hset : (Finset.univ.filter fun p : (Fin m → F) × F ↦
          ((Matrix.symBorder1 B'.val p.1 p.2).rank + 1) / 2 = j) = F_r s := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, F_r]
        rcases hrange p with h | h | h <;> rw [h] <;> omega
      rw [hset, hcard0, hs_eq, hj]
    · rw [ite_neg hkj]
      by_cases hkj1 : k = j + 1
      · subst hkj1; rw [ite_pos rfl]
        have hset : (Finset.univ.filter fun p : (Fin m → F) × F ↦
            ((Matrix.symBorder1 B'.val p.1 p.2).rank + 1) / 2 = j + 1) =
            F_r (s + 1) ∪ F_r (s + 2) := by
          ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, F_r]
          rcases hrange p with h | h | h <;> rw [h] <;> omega
        rw [hset, Finset.card_union_of_disjoint hdisj12, hcard1, hcard2, hadd12, hs_eq, hj]
      · rw [ite_neg hkj1, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p _; rcases hrange p with h | h | h <;> rw [h] <;> omega
  · have h2j : 2 * j = s + 1 := by omega
    by_cases hkj : k = j
    · subst hkj; rw [ite_pos rfl]
      have hset : (Finset.univ.filter fun p : (Fin m → F) × F ↦
          ((Matrix.symBorder1 B'.val p.1 p.2).rank + 1) / 2 = j) = F_r s ∪ F_r (s + 1) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, F_r]
        rcases hrange p with h | h | h <;> rw [h] <;> omega
      rw [hset, Finset.card_union_of_disjoint hdisj01, hcard0, hcard1, hadd01, h2j]
    · rw [ite_neg hkj]
      by_cases hkj1 : k = j + 1
      · subst hkj1; rw [ite_pos rfl]
        have hset : (Finset.univ.filter fun p : (Fin m → F) × F ↦
            ((Matrix.symBorder1 B'.val p.1 p.2).rank + 1) / 2 = j + 1) = F_r (s + 2) := by
          ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, F_r]
          rcases hrange p with h | h | h <;> rw [h] <;> omega
        rw [hset, hcard2, h2j]
      · rw [ite_neg hkj1, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p _; rcases hrange p with h | h | h <;> rw [h] <;> omega

/-- **Two-term dimension-step recursion for `symRankCharSum` under zero-bordering**: over any
finite field $F$ of characteristic $\ne 2$ with $q = |F|$, for every $A_0 \in \mathrm{Sym}_m(F)$
and every $k \ge 1$,
$$\mathrm{symRankCharSum}(F, m + 1, k, \mathrm{symCastUp}(A_0)) =
q^{2k}\,\mathrm{symRankCharSum}(F, m, k, A_0) +
(q^{m+1} - q^{2(k-1)})\,\mathrm{symRankCharSum}(F, m, k - 1, A_0).$$ -/
theorem symRankCharSum_symCastUp {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2)
    {m k : ℕ} (hk : 1 ≤ k) (A₀ : Matrix.symmSubmodule (Fin m) F) :
    symRankCharSum F (m + 1) k (Matrix.symCastUp A₀) =
      (Fintype.card F : ℂ) ^ (2 * k) * symRankCharSum F m k A₀ +
        ((Fintype.card F : ℂ) ^ (m + 1) - (Fintype.card F : ℂ) ^ (2 * (k - 1))) *
          symRankCharSum F m (k - 1) A₀ := by
  classical
  set q := Fintype.card F
  have hq_pos : 0 < q := Fintype.card_pos_iff.mpr ⟨0⟩
  rw [symRankCharSum_eq_sum, symRankCharSum_eq_sum, symRankCharSum_eq_sum]
  let e := Matrix.symBorder1Equiv F m
  have hB_coe : ∀ B : Matrix.symmSubmodule (Fin (m + 1)) F,
      B.val = Matrix.symBorder1 (e.symm B).1.val (e.symm B).2.1 (e.symm B).2.2 := fun B ↦ by
    rw [← Matrix.symBorder1Equiv_apply_coe, e.apply_symm_apply]
  have hsum_equiv :
      (∑ B ∈ Finset.univ.filter (fun B : Matrix.symmSubmodule (Fin (m + 1)) F ↦
          (B.val.rank + 1) / 2 = k), symTraceBichar (Matrix.symCastUp A₀) B) =
      ∑ p ∈ Finset.univ.filter (fun p : Matrix.symmSubmodule (Fin m) F × ((Fin m → F) × F) ↦
          ((Matrix.symBorder1 p.1.val p.2.1 p.2.2).rank + 1) / 2 = k),
        symTraceBichar A₀ p.1 := by
    refine Finset.sum_nbij e.symm (fun B hB ↦ ?_) (fun _ _ _ _ h ↦ e.symm.injective h)
      (fun p hp ↦ ⟨e p, ?_, e.symm_apply_apply p⟩) (fun B _ ↦ ?_)
    · rw [Finset.mem_filter] at hB ⊢
      exact ⟨Finset.mem_univ _, by rw [← hB_coe B]; exact hB.2⟩
    · rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _, by rw [Matrix.symBorder1Equiv_apply_coe]; exact hp.2⟩
    · simp only [symTraceBichar_def, Matrix.coe_symCastUp]
      rw [hB_coe B, Matrix.trace_symBorder1_mul_symBorder1]; simp
  rw [hsum_equiv]
  have hprod :
      (∑ p ∈ Finset.univ.filter (fun p : Matrix.symmSubmodule (Fin m) F × ((Fin m → F) × F) ↦
          ((Matrix.symBorder1 p.1.val p.2.1 p.2.2).rank + 1) / 2 = k),
        symTraceBichar A₀ p.1) =
      ∑ B' : Matrix.symmSubmodule (Fin m) F,
        symTraceBichar A₀ B' *
          ((Finset.univ.filter fun uβ : (Fin m → F) × F ↦
            ((Matrix.symBorder1 B'.val uβ.1 uβ.2).rank + 1) / 2 = k).card : ℂ) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun B' _ ↦ ?_
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun uβ _ ↦ by split_ifs <;> simp
  rw [hprod]
  have hsplit : ∀ B' : Matrix.symmSubmodule (Fin m) F,
      symTraceBichar A₀ B' *
        ((Finset.univ.filter fun uβ : (Fin m → F) × F ↦
          ((Matrix.symBorder1 B'.val uβ.1 uβ.2).rank + 1) / 2 = k).card : ℂ) =
      (if (B'.val.rank + 1) / 2 = k then (q : ℂ) ^ (2 * k) * symTraceBichar A₀ B' else 0) +
      (if (B'.val.rank + 1) / 2 = k - 1 then
        ((q : ℂ) ^ (m + 1) - (q : ℂ) ^ (2 * (k - 1))) * symTraceBichar A₀ B' else 0) := fun B' ↦ by
    rw [card_symBorder1_symRankClass_eq hF B' k]
    have hr : B'.val.rank ≤ m := by simpa using B'.val.rank_le_width
    by_cases h1 : k = (B'.val.rank + 1) / 2
    · have h2 : (B'.val.rank + 1) / 2 ≠ k - 1 := by omega
      rw [ite_pos h1, ite_pos h1.symm, ite_neg h2]
      simp only [add_zero, Nat.cast_pow, q]; rw [← h1]; ring
    · have h1' : (B'.val.rank + 1) / 2 ≠ k := Ne.symm h1
      rw [ite_neg h1, ite_neg h1', zero_add]
      by_cases h2 : k = (B'.val.rank + 1) / 2 + 1
      · have h2' : (B'.val.rank + 1) / 2 = k - 1 := by omega
        have hle_pow : q ^ (2 * ((B'.val.rank + 1) / 2)) ≤ q ^ (m + 1) :=
          Nat.pow_le_pow_right hq_pos (by omega)
        rw [ite_pos h2, ite_pos h2', Nat.cast_sub hle_pow]
        simp only [Nat.cast_pow, q]; rw [h2']; ring
      · have h2' : (B'.val.rank + 1) / 2 ≠ k - 1 := by omega
        rw [ite_neg h2, ite_neg h2']; simp
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.mul_sum]

end RankCharSumAndBorderFibers

end AssociationScheme
