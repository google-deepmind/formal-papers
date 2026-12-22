module

public import PaperLib.Combinatorics.AssociationScheme.HermitianEigenvalue
public import PaperLib.LinearAlgebra.SesquilinearForm.HermitianCharacter

import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Hermitian Rank-One Perturbations, Trace Bicharacter, and Eigenvalue Recurrence

This module establishes the trace bicharacter, rank-one vector parameterization, exact rank-one
perturbation counts, three-term recurrence, and exact rank-class character sum evaluations on the
space $H_n(E, \sigma) = \mathrm{hermitianAddSubgroup}\,\sigma\,(\mathrm{Fin}\,n)$ of $n \times n$
$\sigma$-Hermitian matrices over a finite field $E$ with quadratic involution $\sigma$:

1. **Rank class map and unit $\sigma$-congruence**:
   - `AssociationScheme.hermitianRankClass`: maps $X \in H_n(E, \sigma)$ to its rank in
     $\mathrm{Fin}(n + 1)$, with surjectivity and zero/negation laws.
   - `AssociationScheme.sigmaCongruenceAddEquiv`: additive automorphism of $H_n(E, \sigma)$ induced
     by unit $\sigma$-congruence, preserving `hermitianRankClass`.
2. **Trace bicharacter $P_X(Y) = \psi(\mathrm{Tr}(X^* Y))$ and rank-class character sums**:
   - `AssociationScheme.hermitianTraceBichar`: nondegenerate symmetric unitary bicharacter on
     $H_n(E, \sigma)$ built from `AddChar.FiniteField.stdAddChar` on $\mathrm{Fix}(\sigma)$.
   - `AssociationScheme.hermitianRankCharSum`: rank-class character sums
     $P_i(Y) = \sum_{\mathrm{rank}(X) = i} P_X(Y)$, congruence invariance, rank-one vector
     parameterization ($q + 1$ vectors per rank-one Hermitian matrix), the relation
     $\chi(A) = (q + 1) P_1(A) + P_0(A)$, and evaluation $P_1(Y) = P_1(q, n, \mathrm{rank}(Y))$.
3. **Rank-one perturbation counting, three-term recurrence, and valency evaluation**:
   - Exact rank-one perturbation counts for a rank-$k$ Hermitian matrix $Z$: $b_k$ perturbations of
     rank $k + 1$, $c_k$ of rank $k - 1$, and $a_k$ of rank $k$.
   - Three-term recurrence $P_1(Y) P_k(Y) = c_{k+1} P_{k+1}(Y) + a_k P_k(Y) + b_{k-1} P_{k-1}(Y)$,
     exact identification $P_k(Y) = \mathrm{hermitianP}(q, n, k, \mathrm{rank}(Y))$, and exact
     rank-class cardinalities $\#\{X \in H_n(E, \sigma) \mid \mathrm{rank}(X) = k\} =
     \mathrm{hermitianValency}(q, n, k)$.

## Main declarations

* `AssociationScheme.hermitianRankClass`, `AssociationScheme.sigmaCongruenceAddEquiv`:
  rank class map and unit $\sigma$-congruence automorphism of $H_n(E, \sigma)$.
* `AssociationScheme.trace_mul_mem_eqLocusField`, `AssociationScheme.hermitianTraceBichar`,
  `AssociationScheme.hermitianTraceBichar_nondeg`, `AssociationScheme.hermitianRankCharSum`:
  nondegenerate symmetric Hermitian trace bicharacter and rank-class character sums.
* `AssociationScheme.exists_rankOneHermitian_of_rank_eq_one`,
  `AssociationScheme.hermitianTotalChar_eq_mul_hermitianRankCharSum_one_add`,
  `AssociationScheme.hermitianRankCharSum_one_eq_hermitianP1`: rank-one parameterization,
  total character identity, and first-relation eigenvalue evaluation.
* `AssociationScheme.hermitianRankCharSum_three_term_recurrence`,
  `AssociationScheme.hermitianRankCharSum_eq_hermitianP`,
  `AssociationScheme.card_hermitianRankClass_eq_hermitianValency`: three-term recurrence, exact
  eigenvalue evaluation, and rank-class cardinality formula.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace AssociationScheme

section RankClass

variable {E : Type*} [Field E]

/-- Rank class map on `Matrix.hermitianAddSubgroup σ (Fin n)`, sending $h$ to
$\mathrm{rank}(h) \in \mathrm{Fin}(n + 1)$. -/
noncomputable def hermitianRankClass (σ : E →+* E) (n : ℕ)
    (h : Matrix.hermitianAddSubgroup σ (Fin n)) : Fin (n + 1) :=
  ⟨h.val.rank, Nat.lt_succ_of_le (by simpa using Matrix.rank_le_width h.val)⟩

/-- Definitional unfolding of `AssociationScheme.hermitianRankClass`. -/
theorem hermitianRankClass_def (σ : E →+* E) (n : ℕ)
    (h : Matrix.hermitianAddSubgroup σ (Fin n)) :
    (hermitianRankClass σ n h : ℕ) = h.val.rank := rfl

@[simp, grind =]
theorem hermitianRankClass_val (σ : E →+* E) (n : ℕ)
    (h : Matrix.hermitianAddSubgroup σ (Fin n)) :
    (hermitianRankClass σ n h).val = h.val.rank := rfl

@[simp]
theorem hermitianRankClass_zero (σ : E →+* E) (n : ℕ) :
    hermitianRankClass σ n 0 = 0 := by
  ext; simp

@[simp]
theorem hermitianRankClass_neg (σ : E →+* E) (n : ℕ)
    (h : Matrix.hermitianAddSubgroup σ (Fin n)) :
    hermitianRankClass σ n (-h) = hermitianRankClass σ n h := by
  ext
  change (-h.val).rank = h.val.rank
  exact Matrix.rank_neg h.val

/-- The rank class of $h \in H_n(E, \sigma)$ is $0$ if and only if $h = 0$. -/
theorem hermitianRankClass_eq_zero_iff (σ : E →+* E) (n : ℕ)
    (h : Matrix.hermitianAddSubgroup σ (Fin n)) :
    hermitianRankClass σ n h = 0 ↔ h = 0 := by
  rw [Fin.ext_iff, hermitianRankClass_val, Fin.val_zero, Matrix.rank_eq_zero_iff, Subtype.ext_iff,
    ZeroMemClass.coe_zero]

/-- Every rank $k \in \mathrm{Fin}(n + 1)$ is attained by the canonical diagonal Hermitian
projector `Matrix.canonicalHermitianProj E n k`. -/
theorem hermitianRankClass_surjective (σ : E →+* E) (n : ℕ) :
    Function.Surjective (hermitianRankClass σ n) := fun k ↦ by
  refine ⟨⟨Matrix.canonicalHermitianProj E n k.val,
    Matrix.isSigmaHermitian_canonicalHermitianProj σ n k.val⟩, ?_⟩
  ext
  exact Matrix.rank_canonicalHermitianProj_of_le E (Nat.le_of_lt_succ k.isLt)

/-- Unit $\sigma$-congruence induces an additive automorphism of `Matrix.hermitianAddSubgroup`
preserving `hermitianRankClass`. -/
noncomputable def sigmaCongruenceAddEquiv {n : ℕ} {σ : E →+* E}
    (hσ : Function.Involutive σ) {P : Matrix (Fin n) (Fin n) E} (hP : IsUnit P) :
    Matrix.hermitianAddSubgroup σ (Fin n) ≃+ Matrix.hermitianAddSubgroup σ (Fin n) where
  toFun h := ⟨Matrix.sigmaCongruence σ P h.val, h.property.sigmaCongruence hσ P⟩
  invFun h :=
    ⟨Matrix.sigmaCongruence σ (↑hP.unit⁻¹ : Matrix (Fin n) (Fin n) E) h.val,
      h.property.sigmaCongruence hσ _⟩
  left_inv h := by
    ext i j
    change (Matrix.sigmaCongruence σ (↑hP.unit⁻¹ : Matrix (Fin n) (Fin n) E)
      (Matrix.sigmaCongruence σ P h.val)) i j = h.val i j
    rw [← Matrix.sigmaCongruence_mul, hP.mul_val_inv, Matrix.sigmaCongruence_one]
  right_inv h := by
    ext i j
    change (Matrix.sigmaCongruence σ P (Matrix.sigmaCongruence σ
      (↑hP.unit⁻¹ : Matrix (Fin n) (Fin n) E) h.val)) i j = h.val i j
    rw [← Matrix.sigmaCongruence_mul, hP.val_inv_mul, Matrix.sigmaCongruence_one]
  map_add' h₁ h₂ := Subtype.ext (Matrix.sigmaCongruence_add σ P h₁.val h₂.val)

@[simp]
theorem sigmaCongruenceAddEquiv_coe {n : ℕ} {σ : E →+* E} (hσ : Function.Involutive σ)
    {P : Matrix (Fin n) (Fin n) E} (hP : IsUnit P)
    (h : Matrix.hermitianAddSubgroup σ (Fin n)) :
    (sigmaCongruenceAddEquiv hσ hP h).val = Matrix.sigmaCongruence σ P h.val := rfl

@[simp]
theorem hermitianRankClass_sigmaCongruenceAddEquiv {n : ℕ} {σ : E →+* E}
    (hσ : Function.Involutive σ) {P : Matrix (Fin n) (Fin n) E} (hP : IsUnit P)
    (h : Matrix.hermitianAddSubgroup σ (Fin n)) :
    hermitianRankClass σ n (sigmaCongruenceAddEquiv hσ hP h) = hermitianRankClass σ n h := by
  ext
  exact Matrix.rank_sigmaCongruence_of_isUnit σ hP h.val

end RankClass

section TraceBicharacter

variable {E : Type*} [Field E]

/-- For $\sigma$-Hermitian matrices $X, Y \in H_n(E, \sigma)$, the trace $\mathrm{Tr}(X Y)$ lies
in the fixed subfield $\mathrm{Fix}(\sigma)$. -/
theorem trace_mul_mem_eqLocusField {n : Type*} [Fintype n] {σ : E →+* E}
    {X Y : Matrix n n E} (hX : X.IsSigmaHermitian σ) (hY : Y.IsSigmaHermitian σ) :
    (X * Y).trace ∈ σ.eqLocusField (RingHom.id E) := by
  rw [RingHom.mem_eqLocusField, RingHom.id_apply]
  have hmap : σ (X * Y).trace = ((X * Y).sigmaConjTranspose σ).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.sigmaConjTranspose_apply, map_sum]
  rw [hmap, Matrix.sigmaConjTranspose_mul, hY.eq, hX.eq, Matrix.trace_mul_comm]

/-- The Hermitian trace bicharacter $P_X(Y) = \psi(\mathrm{Tr}(X^* Y)) = \psi(\mathrm{Tr}(X Y))$
on $H_n(E, \sigma)$, where $\psi = \mathrm{AddChar.FiniteField.stdAddChar}(\mathrm{Fix}(\sigma))$.
-/
noncomputable def hermitianTraceBichar [Finite E] {n : ℕ} {σ : E →+* E}
    (X Y : Matrix.hermitianAddSubgroup σ (Fin n)) : ℂ :=
  AddChar.FiniteField.stdAddChar (σ.eqLocusField (RingHom.id E))
    ⟨(X.val * Y.val).trace, trace_mul_mem_eqLocusField X.property Y.property⟩

/-- Definitional unfolding of `AssociationScheme.hermitianTraceBichar`. -/
theorem hermitianTraceBichar_def [Finite E] {n : ℕ} {σ : E →+* E}
    (X Y : Matrix.hermitianAddSubgroup σ (Fin n)) :
    hermitianTraceBichar X Y =
      AddChar.FiniteField.stdAddChar (σ.eqLocusField (RingHom.id E))
        ⟨(X.val * Y.val).trace, trace_mul_mem_eqLocusField X.property Y.property⟩ := rfl

@[simp]
theorem hermitianTraceBichar_zero_left [Finite E] {n : ℕ} {σ : E →+* E}
    (Y : Matrix.hermitianAddSubgroup σ (Fin n)) :
    hermitianTraceBichar (0 : Matrix.hermitianAddSubgroup σ (Fin n)) Y = 1 := by
  rw [hermitianTraceBichar_def]
  have h0 : (⟨((0 : Matrix.hermitianAddSubgroup σ (Fin n)).val * Y.val).trace,
      trace_mul_mem_eqLocusField (0 : Matrix.hermitianAddSubgroup σ (Fin n)).property Y.property⟩ :
      σ.eqLocusField (RingHom.id E)) = 0 := by ext; simp
  rw [h0, AddChar.map_zero_eq_one]

@[simp]
theorem hermitianTraceBichar_zero_right [Finite E] {n : ℕ} {σ : E →+* E}
    (X : Matrix.hermitianAddSubgroup σ (Fin n)) :
    hermitianTraceBichar X (0 : Matrix.hermitianAddSubgroup σ (Fin n)) = 1 := by
  rw [hermitianTraceBichar_def]
  have h0 : (⟨(X.val * (0 : Matrix.hermitianAddSubgroup σ (Fin n)).val).trace,
      trace_mul_mem_eqLocusField X.property (0 : Matrix.hermitianAddSubgroup σ (Fin n)).property⟩ :
      σ.eqLocusField (RingHom.id E)) = 0 := by ext; simp
  rw [h0, AddChar.map_zero_eq_one]

/-- Left additivity of the Hermitian trace bicharacter:
$\chi(X_1 + X_2, Y) = \chi(X_1, Y)\,\chi(X_2, Y)$. -/
theorem hermitianTraceBichar_add_left [Finite E] {n : ℕ} {σ : E →+* E}
    (X₁ X₂ Y : Matrix.hermitianAddSubgroup σ (Fin n)) :
    hermitianTraceBichar (X₁ + X₂) Y =
      hermitianTraceBichar X₁ Y * hermitianTraceBichar X₂ Y := by
  rw [hermitianTraceBichar_def, hermitianTraceBichar_def, hermitianTraceBichar_def,
    ← AddChar.map_add_eq_mul]
  congr 1; ext
  simp [Matrix.add_mul, Matrix.trace_add]

/-- Symmetry of the Hermitian trace bicharacter: $\chi(X, Y) = \chi(Y, X)$. -/
theorem hermitianTraceBichar_symm [Finite E] {n : ℕ} {σ : E →+* E}
    (X Y : Matrix.hermitianAddSubgroup σ (Fin n)) :
    hermitianTraceBichar X Y = hermitianTraceBichar Y X := by
  rw [hermitianTraceBichar_def, hermitianTraceBichar_def]
  congr 1; ext
  exact Matrix.trace_mul_comm X.val Y.val

/-- Complex conjugation of the Hermitian trace bicharacter:
$\overline{\chi(X, Y)} = \chi(-X, Y)$. -/
theorem hermitianTraceBichar_conj [Finite E] {n : ℕ} {σ : E →+* E}
    (X Y : Matrix.hermitianAddSubgroup σ (Fin n)) :
    star (hermitianTraceBichar X Y) = hermitianTraceBichar (-X) Y := by
  let F := σ.eqLocusField (RingHom.id E)
  let _ : CharP F (ringChar F) := ringChar.charP F
  have hchar : 0 < ringChar F := (CharP.char_is_prime F (ringChar F)).pos
  rw [hermitianTraceBichar_def, hermitianTraceBichar_def, RCLike.star_def,
    AddChar.starComp_apply hchar, AddChar.inv_apply]
  refine congr_arg (AddChar.FiniteField.stdAddChar F) (Subtype.ext ?_)
  simp [Matrix.trace_neg]

private lemma trace_mul_single {n : ℕ} (X : Matrix (Fin n) (Fin n) E) (u v : Fin n) (d : E) :
    (X * Matrix.single u v d).trace = X v u * d := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single, Matrix.of_apply]
  rw [Finset.sum_eq_single v]
  · rw [Finset.sum_eq_single u]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ u)).elim
  · intro r _ hr
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [Ne.symm hr]
  · intro h; exact (h (Finset.mem_univ v)).elim

/-- **Nondegeneracy of `hermitianTraceBichar`**: if $P_X(Y) = 1$ for all $Y \in H_n(E, \sigma)$,
then $X = 0$. -/
theorem hermitianTraceBichar_nondeg [Finite E] {n : ℕ} {σ : E →+* E}
    (hσ : FiniteField.IsQuadraticInvolution σ) (X : Matrix.hermitianAddSubgroup σ (Fin n))
    (hX : ∀ Y : Matrix.hermitianAddSubgroup σ (Fin n), hermitianTraceBichar X Y = 1) :
    X = 0 := by
  classical
  let F := σ.eqLocusField (RingHom.id E)
  have hprim := AddChar.FiniteField.isPrimitive_stdAddChar F
  have htr_zero : ∀ Y : Matrix.hermitianAddSubgroup σ (Fin n), (X.val * Y.val).trace = 0 :=
      fun Y ↦ by
    let a : F := ⟨(X.val * Y.val).trace, trace_mul_mem_eqLocusField X.property Y.property⟩
    by_contra ha0
    have haF : a ≠ 0 := fun h ↦ ha0 (congr_arg Subtype.val h)
    have hne1 : (AddChar.FiniteField.stdAddChar F).mulShift a ≠ 1 := hprim haF
    rw [AddChar.ne_one_iff] at hne1
    obtain ⟨c, hc⟩ := hne1
    let cY : Matrix.hermitianAddSubgroup σ (Fin n) :=
      ⟨(c : E) • Y.val, Y.property.smul_of_map_eq c.property⟩
    have h1 := hX cY
    rw [hermitianTraceBichar_def] at h1
    have hca : (⟨(X.val * cY.val).trace, trace_mul_mem_eqLocusField X.property cY.property⟩ : F) =
        c * a := by
      ext
      simp [cY, Matrix.trace_smul, a]
    rw [hca, mul_comm] at h1
    exact hc h1
  ext i j
  by_cases hij : i = j
  · subst hij
    let D : Matrix.hermitianAddSubgroup σ (Fin n) :=
      ⟨Matrix.single i i (1 : E), Matrix.IsSigmaHermitian.ext fun a b ↦ by
        simp only [Matrix.single, Matrix.of_apply]
        by_cases ha : i = a <;> by_cases hb : i = b <;> simp [ha, hb]⟩
    have htr := htr_zero D
    rw [show D.val = Matrix.single i i (1 : E) from rfl, trace_mul_single, mul_one] at htr
    exact htr
  · by_contra hne
    have htr_off : ∀ c : E, σ (c * X.val i j) + c * X.val i j = 0 := fun c ↦ by
      let S : Matrix (Fin n) (Fin n) E := Matrix.single j i c + Matrix.single i j (σ c)
      have hS : S.IsSigmaHermitian σ := Matrix.IsSigmaHermitian.ext fun a b ↦ by
        simp only [S, Matrix.add_apply, Matrix.single, Matrix.of_apply, map_add]
        by_cases h1 : j = b ∧ i = a
        · rcases h1 with ⟨rfl, rfl⟩
          simp [hij, Ne.symm hij]
        · by_cases h2 : i = b ∧ j = a
          · rcases h2 with ⟨rfl, rfl⟩
            simp [hij, Ne.symm hij, hσ.involutive c]
          · have h1' : ¬ (i = a ∧ j = b) := fun h ↦ h1 ⟨h.2, h.1⟩
            have h2' : ¬ (j = a ∧ i = b) := fun h ↦ h2 ⟨h.2, h.1⟩
            simp [h1, h2, h1', h2']
      have htr := htr_zero ⟨S, hS⟩
      change (X.val * (Matrix.single j i c + Matrix.single i j (σ c))).trace = 0 at htr
      rw [Matrix.mul_add, Matrix.trace_add, trace_mul_single, trace_mul_single] at htr
      have hji : X.val j i = σ (X.val i j) := (X.property.apply j i).symm
      rw [hji, mul_comm (X.val i j) c, mul_comm (σ (X.val i j)) (σ c), ← map_mul, add_comm] at htr
      exact htr
    obtain ⟨t, ht⟩ := hσ.relTrace_surjective (1 : F)
    have htval : t + σ t = 1 := congr_arg Subtype.val ht
    have h0 := htr_off (t * (X.val i j)⁻¹)
    have hne' : X.val i j ≠ 0 := hne
    rw [mul_assoc, inv_mul_cancel₀ hne', mul_one, add_comm] at h0
    exact one_ne_zero (htval.symm.trans h0)

/-- The trace bicharacter at a rank-one Hermitian matrix $u u^*$ equals the point character
$\chi_u(A)$. -/
theorem hermitianTraceBichar_rankOneHermitian [Finite E] {n : ℕ} {σ : E →+* E}
    (hσ : Function.Involutive σ) (u : Fin n → E) (A : Matrix.hermitianAddSubgroup σ (Fin n)) :
    hermitianTraceBichar ⟨Matrix.rankOneHermitian σ u,
      Matrix.isSigmaHermitian_rankOneHermitian hσ u⟩ A = Matrix.hermitianPointChar hσ u A := by
  rw [hermitianTraceBichar_def, Matrix.hermitianPointChar_apply]
  congr 1; ext
  exact Matrix.trace_rankOneHermitian_mul_eq_hermitianFormEval σ A.val u

/-- The rank-$i$ character sum $P_i(Y) = \sum_{\mathrm{rank}(X) = i} P_X(Y)$ on $H_n(E, \sigma)$.
-/
noncomputable def hermitianRankCharSum [Finite E] {n : ℕ} {σ : E →+* E}
    (i : ℕ) (Y : Matrix.hermitianAddSubgroup σ (Fin n)) : ℂ :=
  let _ := Fintype.ofFinite (Matrix.hermitianAddSubgroup σ (Fin n))
  let _ := Classical.decEq (Matrix.hermitianAddSubgroup σ (Fin n))
  ∑ X ∈ Finset.univ.filter (fun X : Matrix.hermitianAddSubgroup σ (Fin n) ↦ X.val.rank = i),
    hermitianTraceBichar X Y

/-- Definitional sum expression for `AssociationScheme.hermitianRankCharSum`. -/
theorem hermitianRankCharSum_eq_sum [Finite E] {n : ℕ} {σ : E →+* E}
    [Fintype (Matrix.hermitianAddSubgroup σ (Fin n))]
    (i : ℕ) (Y : Matrix.hermitianAddSubgroup σ (Fin n))
    [DecidablePred fun X : Matrix.hermitianAddSubgroup σ (Fin n) ↦ X.val.rank = i] :
    hermitianRankCharSum i Y =
      ∑ X ∈ Finset.univ.filter (fun X : Matrix.hermitianAddSubgroup σ (Fin n) ↦ X.val.rank = i),
        hermitianTraceBichar X Y := by
  unfold hermitianRankCharSum
  convert rfl

@[simp]
theorem hermitianRankCharSum_zero [Finite E] {n : ℕ} {σ : E →+* E}
    (Y : Matrix.hermitianAddSubgroup σ (Fin n)) :
    hermitianRankCharSum 0 Y = 1 := by
  classical
  let _ := Fintype.ofFinite (Matrix.hermitianAddSubgroup σ (Fin n))
  rw [hermitianRankCharSum_eq_sum]
  have hfilt : Finset.univ.filter (fun X : Matrix.hermitianAddSubgroup σ (Fin n) ↦ X.val.rank = 0) =
      {0} := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    have hiff : X.val.rank = 0 ↔ hermitianRankClass σ n X = 0 := by
      simp [Fin.ext_iff]
    exact hiff.trans (hermitianRankClass_eq_zero_iff σ n X)
  rw [hfilt, Finset.sum_singleton, hermitianTraceBichar_zero_left]

/-- **Congruence invariance of `hermitianRankCharSum`**: for any invertible $P \in \mathrm{GL}_n(E)$
and any $Y \in H_n(E, \sigma)$, $P_i(P^* Y P) = P_i(Y)$. -/
theorem hermitianRankCharSum_sigmaCongruence [Finite E] {n : ℕ} {σ : E →+* E}
    (hσ : Function.Involutive σ) {P : Matrix (Fin n) (Fin n) E} (hP : IsUnit P)
    (i : ℕ) (Y : Matrix.hermitianAddSubgroup σ (Fin n)) :
    hermitianRankCharSum i ⟨Matrix.sigmaCongruence σ P Y.val, Y.property.sigmaCongruence hσ P⟩ =
      hermitianRankCharSum i Y := by
  classical
  let _ := Fintype.ofFinite (Matrix.hermitianAddSubgroup σ (Fin n))
  rw [hermitianRankCharSum_eq_sum, hermitianRankCharSum_eq_sum]
  let Q : Matrix (Fin n) (Fin n) E := P.sigmaConjTranspose σ
  have hQ : IsUnit Q := Matrix.IsUnit.sigmaConjTranspose σ hP
  let e := sigmaCongruenceAddEquiv hσ hQ
  refine Finset.sum_bij (fun X _ ↦ e X) ?_ ?_ ?_ ?_
  · intro X hX
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
    exact (Matrix.rank_sigmaCongruence_of_isUnit σ hQ X.val).trans hX
  · intro X₁ _ X₂ _ h; exact e.injective h
  · intro Z hZ
    refine ⟨e.symm Z, ?_, e.apply_symm_apply Z⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hZ ⊢
    have h1 := Matrix.rank_sigmaCongruence_of_isUnit σ hQ (e.symm Z).val
    have h2 : Matrix.sigmaCongruence σ Q (e.symm Z).val = Z.val :=
      congr_arg Subtype.val (e.apply_symm_apply Z)
    rw [h2] at h1
    exact h1.symm.trans hZ
  · intro X _
    rw [hermitianTraceBichar_def, hermitianTraceBichar_def]
    congr 1; ext
    change (X.val * (P.sigmaConjTranspose σ * Y.val * P)).trace =
      (((P.sigmaConjTranspose σ).sigmaConjTranspose σ * X.val * P.sigmaConjTranspose σ) *
          Y.val).trace
    rw [Matrix.sigmaConjTranspose_sigmaConjTranspose hσ P]
    calc (X.val * (P.sigmaConjTranspose σ * Y.val * P)).trace
        = ((X.val * P.sigmaConjTranspose σ * Y.val) * P).trace := by simp [Matrix.mul_assoc]
      _ = (P * (X.val * P.sigmaConjTranspose σ * Y.val)).trace := Matrix.trace_mul_comm _ P
      _ = (P * X.val * P.sigmaConjTranspose σ * Y.val).trace := by simp [Matrix.mul_assoc]

/-- **`hermitianRankCharSum` depends only on $\mathrm{rank}(Y)$**. -/
theorem hermitianRankCharSum_eq_of_rank_eq [Finite E] {n : ℕ} {σ : E →+* E}
    (hσ : FiniteField.IsQuadraticInvolution σ) (i : ℕ)
    {Y₁ Y₂ : Matrix.hermitianAddSubgroup σ (Fin n)} (hr : Y₁.val.rank = Y₂.val.rank) :
    hermitianRankCharSum i Y₁ = hermitianRankCharSum i Y₂ := by
  obtain ⟨P₁, hP₁, h1⟩ :=
    Matrix.exists_sigmaCongruence_eq_canonicalHermitianProj hσ.involutive hσ.ne_id Y₁.property
  obtain ⟨P₂, hP₂, h2⟩ :=
    Matrix.exists_sigmaCongruence_eq_canonicalHermitianProj hσ.involutive hσ.ne_id Y₂.property
  have h1' : (⟨Matrix.sigmaCongruence σ P₁ Y₁.val, Y₁.property.sigmaCongruence hσ.involutive P₁⟩ :
      Matrix.hermitianAddSubgroup σ (Fin n)) =
      ⟨Matrix.canonicalHermitianProj E n Y₁.val.rank,
        Matrix.isSigmaHermitian_canonicalHermitianProj σ n Y₁.val.rank⟩ := Subtype.ext h1
  have h2' : (⟨Matrix.sigmaCongruence σ P₂ Y₂.val, Y₂.property.sigmaCongruence hσ.involutive P₂⟩ :
      Matrix.hermitianAddSubgroup σ (Fin n)) =
      ⟨Matrix.canonicalHermitianProj E n Y₁.val.rank,
        Matrix.isSigmaHermitian_canonicalHermitianProj σ n Y₁.val.rank⟩ := Subtype.ext (hr ▸ h2)
  rw [← hermitianRankCharSum_sigmaCongruence hσ.involutive hP₁ i Y₁,
    ← hermitianRankCharSum_sigmaCongruence hσ.involutive hP₂ i Y₂, h1', h2']

end TraceBicharacter

section RankOneParamAndRecurrence

variable {E : Type*} [Field E]

/-- Equality criterion for rank-one Hermitian matrices: $u u^* = v v^*$ for $u \ne 0$ iff
$v = \lambda u$ with $\lambda \sigma(\lambda) = 1$. -/
private lemma rankOneHermitian_eq_iff {n : ℕ} {σ : E →+* E}
    (hσ : Function.Involutive σ) {u v : Fin n → E} (hu : u ≠ 0) :
    Matrix.rankOneHermitian σ v = Matrix.rankOneHermitian σ u ↔
      ∃ c : E, σ.relNorm hσ c = 1 ∧ v = c • u := by
  constructor
  · intro heq
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
    have hj' : u j ≠ 0 := hj
    have hσj : σ (u j) ≠ 0 := (map_ne_zero σ).mpr hj'
    let c : E := v j * (u j)⁻¹
    have h2 : v j * σ (v j) = u j * σ (u j) := congr_fun (congr_fun heq j) j
    have hvj : v j ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at h2
      exact mul_ne_zero hj' hσj h2.symm
    have hσvj : σ (v j) ≠ 0 := (map_ne_zero σ).mpr hvj
    have hv_eq : v = c • u := by
      ext i
      have h1 : v i * σ (v j) = u i * σ (u j) := congr_fun (congr_fun heq i) j
      simp only [Pi.smul_apply, smul_eq_mul, c]
      apply mul_right_cancel₀ hσvj
      calc v i * σ (v j) = u i * σ (u j) := h1
        _ = (v j * (u j)⁻¹ * u i) * σ (v j) := by
          have h3 : (v j * (u j)⁻¹ * u i) * σ (v j) = u i * (u j)⁻¹ * (v j * σ (v j)) := by ring
          rw [h3, h2]
          field_simp [hj']
    have hnorm : σ.relNorm hσ c = 1 := by
      ext
      rw [RingHom.coe_relNorm_apply, OneMemClass.coe_one]
      have hprod : (c * σ c) * (u j * σ (u j)) = 1 * (u j * σ (u j)) := by
        have hc : v j = c * u j := by
          simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hv_eq j
        rw [hc, map_mul] at h2
        linear_combination h2
      exact mul_right_cancel₀ (mul_ne_zero hj' hσj) hprod
    exact ⟨c, hnorm, hv_eq⟩
  · rintro ⟨c, hc, rfl⟩
    rw [Matrix.rankOneHermitian_smul]
    have hc1 : c * σ c = 1 := congr_arg Subtype.val hc
    rw [hc1, one_smul]

variable [Finite E]

/-- Every rank-$1$ $\sigma$-Hermitian matrix $X \in H_n(E, \sigma)$ has the form
`Matrix.rankOneHermitian σ u` for some $u \in E^n \setminus \{0\}$. -/
theorem exists_rankOneHermitian_of_rank_eq_one {n : ℕ} {σ : E →+* E}
    (hσ : FiniteField.IsQuadraticInvolution σ)
    {X : Matrix (Fin n) (Fin n) E} (hX : X.IsSigmaHermitian σ) (hr : X.rank = 1) :
    ∃ u : Fin n → E, u ≠ 0 ∧ Matrix.rankOneHermitian σ u = X := by
  classical
  obtain ⟨P, hP, hcong⟩ :=
    Matrix.exists_sigmaCongruence_eq_canonicalHermitianProj hσ.involutive hσ.ne_id hX
  rw [hr] at hcong
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    have : X.rank ≤ 0 := by simpa using Matrix.rank_le_width X
    omega
  let e₀ : Fin n → E := Pi.single ⟨0, hn⟩ 1
  have he₀ : Matrix.rankOneHermitian σ e₀ = Matrix.canonicalHermitianProj E n 1 := by
    ext i j
    simp only [Matrix.rankOneHermitian_apply, Matrix.canonicalHermitianProj_apply, e₀,
      Pi.single_apply]
    by_cases hi : i = ⟨0, hn⟩ <;> by_cases hj : j = ⟨0, hn⟩
    · subst hi; subst hj; simp
    · subst hi; simp [hj, Ne.symm hj]
    · subst hj; simp [hi]
    · have hi' : ¬ (i : ℕ) < 1 := fun hlt ↦ hi (Fin.ext (Nat.lt_one_iff.mp hlt))
      simp [hi, hj, hi']
  let Q : Matrix (Fin n) (Fin n) E := ↑hP.unit⁻¹
  have hXQ : Matrix.sigmaCongruence σ Q (Matrix.canonicalHermitianProj E n 1) = X := by
    rw [← hcong, ← Matrix.sigmaCongruence_def, ← Matrix.sigmaCongruence_mul, hP.mul_val_inv,
      Matrix.sigmaCongruence_one]
  let u : Fin n → E := Q.sigmaConjTranspose σ *ᵥ e₀
  have hu_eq : Matrix.rankOneHermitian σ u = X := by
    rw [← Matrix.sigmaCongruence_rankOneHermitian hσ.involutive Q e₀, he₀, hXQ]
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    rw [h0, Matrix.rankOneHermitian_zero] at hu_eq
    rw [← hu_eq, Matrix.rank_zero] at hr
    exact zero_ne_one hr
  exact ⟨u, hu_ne, hu_eq⟩

/-- Every rank-$1$ $\sigma$-Hermitian matrix $X \in H_n(E, \sigma)$ has exactly $q + 1$
vector representations $u \in E^n$ with $u u^* = X$. -/
private lemma card_rankOneHermitian_fiber {n : ℕ} {σ : E →+* E}
    (hσ : FiniteField.IsQuadraticInvolution σ)
    {X : Matrix (Fin n) (Fin n) E} (hX : X.IsSigmaHermitian σ) (hr : X.rank = 1) :
    Nat.card {u : Fin n → E // Matrix.rankOneHermitian σ u = X} = Matrix.fixedFieldCard σ + 1 := by
  classical
  obtain ⟨u, hu, rfl⟩ := exists_rankOneHermitian_of_rank_eq_one hσ hX hr
  let K := σ.eqLocusField (RingHom.id E)
  let N1 := {c : E // σ.relNorm hσ.involutive c = (1 : K)}
  have hbij : {v : Fin n → E // Matrix.rankOneHermitian σ v = Matrix.rankOneHermitian σ u} ≃ N1 :=
    Equiv.symm
      { toFun := fun ⟨c, hc⟩ ↦ ⟨c • u, (rankOneHermitian_eq_iff hσ.involutive hu).mpr ⟨c, hc, rfl⟩⟩
        invFun := fun ⟨v, hv⟩ ↦
          ⟨Classical.choose ((rankOneHermitian_eq_iff hσ.involutive hu).mp hv),
            (Classical.choose_spec ((rankOneHermitian_eq_iff hσ.involutive hu).mp hv)).1⟩
        left_inv := fun ⟨c, hc⟩ ↦ by
          apply Subtype.ext
          have hspec := Classical.choose_spec
            ((rankOneHermitian_eq_iff hσ.involutive hu).mp
              ((rankOneHermitian_eq_iff hσ.involutive hu).mpr ⟨c, hc, rfl⟩))
          obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
          have hcoord := congr_fun hspec.2 j
          simp only [Pi.smul_apply, smul_eq_mul] at hcoord
          exact mul_right_cancel₀ hj hcoord.symm
        right_inv := fun ⟨v, hv⟩ ↦ by
          apply Subtype.ext
          exact (Classical.choose_spec ((rankOneHermitian_eq_iff hσ.involutive hu).mp hv)).2.symm }
  rw [Nat.card_congr hbij]
  exact hσ.natCard_relNorm_fiber_of_ne_zero one_ne_zero

/-- **Total character decomposition**: $\chi(A) = (q + 1) P_1(A) + P_0(A)$. -/
theorem hermitianTotalChar_eq_mul_hermitianRankCharSum_one_add {n : ℕ} {σ : E →+* E}
    (hσ : FiniteField.IsQuadraticInvolution σ)
    (A : Matrix.hermitianAddSubgroup σ (Fin n)) :
    Matrix.hermitianTotalChar hσ.involutive A =
      ((Matrix.fixedFieldCard σ : ℂ) + 1) * hermitianRankCharSum 1 A +
        hermitianRankCharSum 0 A := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  let H := Matrix.hermitianAddSubgroup σ (Fin n)
  let _ : Fintype H := Fintype.ofFinite H
  rw [Matrix.hermitianTotalChar_def, hermitianRankCharSum_eq_sum, hermitianRankCharSum_zero]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n → E)), add_comm]
  congr 1
  · let f : (Fin n → E) → H := fun u ↦
      ⟨Matrix.rankOneHermitian σ u, Matrix.isSigmaHermitian_rankOneHermitian hσ.involutive u⟩
    have hmaps : ((Finset.univ.erase (0 : Fin n → E) : Finset (Fin n → E)) : Set (Fin n → E)).MapsTo
        f (Finset.univ.filter fun X : H ↦ X.val.rank = 1) := by
      intro u hu
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter,
        f] at hu ⊢
      exact ⟨trivial, Matrix.rank_rankOneHermitian_of_ne_zero σ hu⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun X hX ↦ ?_
    have hXr : X.val.rank = 1 := (Finset.mem_filter.mp hX).2
    have hfilt_eq : (Finset.univ.erase (0 : Fin n → E)).filter (fun u ↦ f u = X) =
        Finset.univ.filter fun u : Fin n → E ↦ Matrix.rankOneHermitian σ u = X.val := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and, f,
        Subtype.ext_iff]
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun h0 ↦ ?_, h⟩⟩
      rw [h0, Matrix.rankOneHermitian_zero] at h
      rw [← h, Matrix.rank_zero] at hXr
      exact zero_ne_one hXr
    have hterm : ∀ u ∈ (Finset.univ.erase (0 : Fin n → E)).filter (fun u ↦ f u = X),
        Matrix.hermitianPointChar hσ.involutive u A = hermitianTraceBichar X A := by
      intro u hu
      have hfu : f u = X := (Finset.mem_filter.mp hu).2
      rw [← hfu, hermitianTraceBichar_rankOneHermitian]
    have hcard : (Finset.univ.filter fun u : Fin n → E ↦ Matrix.rankOneHermitian σ u = X.val).card =
        Matrix.fixedFieldCard σ + 1 := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact card_rankOneHermitian_fiber hσ X.property hXr
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hfilt_eq, hcard]
    push_cast; rfl
  · rw [Matrix.hermitianPointChar_apply]
    have h0 : (⟨Matrix.hermitianFormEval σ A.val (0 : Fin n → E),
        Matrix.hermitianFormEval_mem_eqLocusField hσ.involutive A.property 0⟩ :
        σ.eqLocusField (RingHom.id E)) = 0 := by ext; simp
    rw [h0, AddChar.map_zero_eq_one]

/-- **First-relation eigenvalue evaluation**: $P_1(Y) = ((-q)^{2n - \mathrm{rank}(Y)} - 1)/(q + 1)$.
-/
theorem hermitianRankCharSum_one_eq_hermitianP1 {n : ℕ} {σ : E →+* E}
    (hσ : FiniteField.IsQuadraticInvolution σ) (Y : Matrix.hermitianAddSubgroup σ (Fin n)) :
    hermitianRankCharSum 1 Y = (hermitianP1 (Matrix.fixedFieldCard σ : ℚ) n Y.val.rank : ℂ) := by
  have h2 := hermitianTotalChar_eq_mul_hermitianRankCharSum_one_add hσ Y
  rw [Matrix.hermitianTotalChar_eq_neg_one_pow_mul_pow hσ Y, hermitianRankCharSum_zero] at h2
  have hq1 : ((Matrix.fixedFieldCard σ : ℂ) + 1) ≠ 0 := by
    have : 1 < Matrix.fixedFieldCard σ :=
      FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ)
    exact_mod_cast (by omega : Matrix.fixedFieldCard σ + 1 ≠ 0)
  apply mul_left_cancel₀ hq1
  rw [hermitianP1_def]
  push_cast
  rw [mul_div_cancel₀ _ hq1]
  have hpow : (-(Matrix.fixedFieldCard σ : ℂ)) ^ (2 * n - Y.val.rank) =
      (-1 : ℂ) ^ Y.val.rank * (Matrix.fixedFieldCard σ : ℂ) ^ (2 * n - Y.val.rank) := by
    have hle : Y.val.rank ≤ n := by simpa using Matrix.rank_le_width Y.val
    rw [neg_eq_neg_one_mul, mul_pow]
    congr 1
    have hpar : (-1 : ℂ) ^ (2 * n - Y.val.rank) * (-1 : ℂ) ^ Y.val.rank = 1 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : Y.val.rank ≤ 2 * n)]
      exact Even.neg_one_pow ⟨n, by omega⟩
    have hsq : (-1 : ℂ) ^ Y.val.rank * (-1 : ℂ) ^ Y.val.rank = 1 := by
      rw [← pow_add]
      exact Even.neg_one_pow ⟨Y.val.rank, rfl⟩
    have hne : (-1 : ℂ) ^ Y.val.rank ≠ 0 := pow_ne_zero _ (by norm_num)
    exact mul_right_cancel₀ hne (hpar.trans hsq.symm)
  rw [hpow]
  linear_combination -h2

/-- Rank classification of `canonicalHermitianProj E n k + rankOneHermitian σ u`. -/
private lemma rank_canonicalHermitianProj_add_rankOneHermitian {n k : ℕ} (hk : k ≤ n)
    {σ : E →+* E} (u : Fin n → E) :
    let P := Matrix.canonicalHermitianProj E n k
    let R := Matrix.rankOneHermitian σ u
    ((∃ i : Fin n, k ≤ (i : ℕ) ∧ u i ≠ 0) → (P + R).rank = k + 1) ∧
    ((∀ i : Fin n, k ≤ (i : ℕ) → u i = 0) →
      (1 + ∑ i : Fin k, σ (u ⟨i.val, i.isLt.trans_le hk⟩) * u ⟨i.val, i.isLt.trans_le hk⟩ = 0 →
        (P + R).rank = k - 1) ∧
      (1 + ∑ i : Fin k, σ (u ⟨i.val, i.isLt.trans_le hk⟩) * u ⟨i.val, i.isLt.trans_le hk⟩ ≠ 0 →
        (P + R).rank = k)) := by
  classical
  dsimp only
  set P := Matrix.canonicalHermitianProj E n k
  set R := Matrix.rankOneHermitian σ u
  have hPrank : P.rank = k := Matrix.rank_canonicalHermitianProj_of_le E hk
  have hRle : R.rank ≤ 1 := Matrix.rank_rankOneHermitian_le σ u
  have hupper : (P + R).rank ≤ k + 1 :=
    (Matrix.rank_add_le P R).trans (by rw [hPrank]; exact Nat.add_le_add_left hRle k)
  have hlower : k ≤ (P + R).rank + 1 := by
    have hsub : P = (P + R) + (-R) := by abel
    have h1 := Matrix.rank_add_le (P + R) (-R)
    rw [← hsub, hPrank, Matrix.rank_neg] at h1
    omega
  constructor
  · rintro ⟨i₀, hi₀k, hi₀ne⟩
    refine le_antisymm hupper ?_
    let eIdx : Fin (k + 1) → Fin n := fun j ↦
      if h : (j : ℕ) < k then ⟨j.val, h.trans_le hk⟩ else i₀
    let S : Matrix (Fin (k + 1)) (Fin (k + 1)) E := (P + R).submatrix eIdx eIdx
    suffices hdet : S.det ≠ 0 by
      have hSrank : S.rank = k + 1 := by
        simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
      exact hSrank ▸ Matrix.rank_submatrix_le (P + R) eIdx eIdx
    let eSum : Fin k ⊕ Fin 1 ≃ Fin (k + 1) := finSumFinEquiv
    have hne_i₀ : ∀ a : Fin k, (⟨a.val, a.isLt.trans_le hk⟩ : Fin n) ≠ i₀ := fun a h ↦ by
      have hv : a.val = i₀.val := congr_arg Fin.val h
      have ha : a.val < k := a.isLt
      omega
    have hblk : S.submatrix eSum eSum =
        Matrix.fromBlocks
          (1 + Matrix.vecMulVec (fun a : Fin k ↦ u ⟨a.val, a.isLt.trans_le hk⟩)
            (fun a : Fin k ↦ σ (u ⟨a.val, a.isLt.trans_le hk⟩)))
          (Matrix.of fun (a : Fin k) (_ : Fin 1) ↦ u ⟨a.val, a.isLt.trans_le hk⟩ * σ (u i₀))
          (Matrix.of fun (_ : Fin 1) (b : Fin k) ↦ u i₀ * σ (u ⟨b.val, b.isLt.trans_le hk⟩))
          (Matrix.of fun (_ _ : Fin 1) ↦ u i₀ * σ (u i₀)) := by
      ext (a | a) (b | b)
      · simp only [Matrix.submatrix_apply, S, P, R, Matrix.add_apply,
          Matrix.canonicalHermitianProj_apply, Matrix.rankOneHermitian_apply, eIdx,
          Matrix.fromBlocks_apply₁₁, Matrix.one_apply, Matrix.vecMulVec_apply,
          eSum, finSumFinEquiv_apply_left, Fin.val_castAdd, a.isLt, b.isLt, ↓reduceDIte]
        by_cases hab : a = b
        · subst hab; simp
        · have hab' : (⟨a.val, a.isLt.trans_le hk⟩ : Fin n) ≠ ⟨b.val, b.isLt.trans_le hk⟩ :=
            fun h ↦ hab (Fin.ext (Fin.mk.inj h))
          simp [hab, hab']
      · simp [Matrix.submatrix_apply, S, P, R, eIdx, eSum, a.isLt, hne_i₀ a]
      · simp [Matrix.submatrix_apply, S, P, R, eIdx, eSum, b.isLt, (hne_i₀ b).symm]
      · have hi₀' : ¬ (i₀ : ℕ) < k := not_lt.mpr hi₀k
        simp [Matrix.submatrix_apply, S, P, R, eIdx, eSum, hi₀']
    rw [← Matrix.det_submatrix_equiv_self eSum S, hblk]
    let d : E := u i₀ * σ (u i₀)
    have hd : d ≠ 0 := mul_ne_zero hi₀ne ((map_ne_zero σ).mpr hi₀ne)
    let D : Matrix (Fin 1) (Fin 1) E := Matrix.of fun _ _ ↦ d
    let instD : Invertible D :=
      ⟨Matrix.of fun _ _ ↦ d⁻¹,
        by ext a b; fin_cases a; fin_cases b; simp [D, Matrix.mul_apply, inv_mul_cancel₀ hd],
        by ext a b; fin_cases a; fin_cases b; simp [D, Matrix.mul_apply, mul_inv_cancel₀ hd]⟩
    rw [Matrix.det_fromBlocks₂₂]
    have hschur : (1 + Matrix.vecMulVec (fun a : Fin k ↦ u ⟨a.val, a.isLt.trans_le hk⟩)
          (fun a : Fin k ↦ σ (u ⟨a.val, a.isLt.trans_le hk⟩))) -
        (Matrix.of fun (a : Fin k) (_ : Fin 1) ↦ u ⟨a.val, a.isLt.trans_le hk⟩ * σ (u i₀)) * ⅟D *
        (Matrix.of fun (_ : Fin 1) (b : Fin k) ↦ u i₀ * σ (u ⟨b.val, b.isLt.trans_le hk⟩)) = 1 := by
      ext a b
      have hinv : (⅟D) 0 0 = d⁻¹ := rfl
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
        Matrix.of_apply, Fin.sum_univ_one, hinv]
      have hterm : u ⟨a.val, a.isLt.trans_le hk⟩ * σ (u i₀) * d⁻¹ *
          (u i₀ * σ (u ⟨b.val, b.isLt.trans_le hk⟩)) =
          u ⟨a.val, a.isLt.trans_le hk⟩ * σ (u ⟨b.val, b.isLt.trans_le hk⟩) := by
        dsimp only [d]; field_simp [hi₀ne, (map_ne_zero σ).mpr hi₀ne]
      rw [hterm, add_sub_cancel_right]
    rw [hschur, Matrix.det_one, mul_one, Matrix.det_unique]
    exact hd
  · intro hsupp
    let eFull : Fin k ⊕ Fin (n - k) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
    let u₁ : Fin k → E := fun a ↦ u ⟨a.val, a.isLt.trans_le hk⟩
    let M : Matrix (Fin k) (Fin k) E := 1 + Matrix.vecMulVec u₁ (σ ∘ u₁)
    have hblock : (P + R).submatrix eFull eFull = Matrix.fromBlocks M 0 0 0 := by
      ext (a | a) (b | b)
      · have ha' : eFull (Sum.inl a) = ⟨a.val, a.isLt.trans_le hk⟩ := Fin.ext (by simp [eFull])
        have hb' : eFull (Sum.inl b) = ⟨b.val, b.isLt.trans_le hk⟩ := Fin.ext (by simp [eFull])
        simp only [Matrix.submatrix_apply, P, R, Matrix.add_apply,
          Matrix.canonicalHermitianProj_apply, Matrix.rankOneHermitian_apply, ha', hb',
          Matrix.fromBlocks_apply₁₁, M, Matrix.one_apply, Matrix.vecMulVec_apply,
          Function.comp_apply, u₁]
        by_cases hab : a = b
        · subst hab; simp [a.isLt]
        · have hab' : (⟨a.val, a.isLt.trans_le hk⟩ : Fin n) ≠ ⟨b.val, b.isLt.trans_le hk⟩ :=
            fun h ↦ hab (Fin.ext (Fin.mk.inj h))
          simp [hab, hab']
      · have hbk : k ≤ (eFull (Sum.inr b) : ℕ) := by simp [eFull]
        have hne : eFull (Sum.inl a) ≠ eFull (Sum.inr b) := fun h ↦ by cases eFull.injective h
        simp [Matrix.submatrix_apply, P, R, hne, hsupp _ hbk]
      · have hak : k ≤ (eFull (Sum.inr a) : ℕ) := by simp [eFull]
        have hne : eFull (Sum.inr a) ≠ eFull (Sum.inl b) := fun h ↦ by cases eFull.injective h
        simp [Matrix.submatrix_apply, P, R, hne, hsupp _ hak]
      · have hak : k ≤ (eFull (Sum.inr a) : ℕ) := by simp [eFull]
        have hbk : k ≤ (eFull (Sum.inr b) : ℕ) := by simp [eFull]
        have ha' : ¬ (eFull (Sum.inr a) : ℕ) < k := not_lt.mpr hak
        simp [Matrix.submatrix_apply, P, R, ha', hsupp _ hak, hsupp _ hbk]
    have hrank_eq : (P + R).rank = M.rank := by
      have h1 : (P + R).rank = ((P + R).submatrix eFull eFull).rank :=
        (Matrix.rank_submatrix (P + R) eFull eFull).symm
      rw [h1, hblock]
      refine le_antisymm ?_ ?_
      · let L : (Fin k → E) →ₗ[E] (Fin k ⊕ Fin (n - k) → E) :=
          { toFun := fun v ↦ Sum.elim v 0
            map_add' := fun v₁ v₂ ↦ by ext (i | i) <;> simp
            map_smul' := fun c v ↦ by ext (i | i) <;> simp }
        have hsub : LinearMap.range
            (Matrix.fromBlocks M (0 : Matrix (Fin k) (Fin (n - k)) E) 0 0).mulVecLin ≤
            (LinearMap.range M.mulVecLin).map L := by
          rintro _ ⟨w, rfl⟩
          refine ⟨M *ᵥ (w ∘ Sum.inl), ⟨w ∘ Sum.inl, rfl⟩, ?_⟩
          ext (i | i) <;> simp [L, Matrix.fromBlocks_mulVec]
        rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin]
        exact (Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le L _)
      · have hsub : M = (Matrix.fromBlocks M (0 : Matrix (Fin k) (Fin (n - k)) E)
            (0 : Matrix (Fin (n - k)) (Fin k) E) 0).submatrix Sum.inl Sum.inl := by ext i j; rfl
        rw [hsub]
        exact Matrix.rank_submatrix_le _ Sum.inl Sum.inl
    have hdetM : M.det = 1 + ∑ i : Fin k, σ (u₁ i) * u₁ i := by
      have hmul : Matrix.vecMulVec u₁ (σ ∘ u₁) =
          Matrix.replicateCol Unit u₁ * Matrix.replicateRow Unit (σ ∘ u₁) := by
        ext i j; simp [Matrix.vecMulVec_apply, Matrix.mul_apply]
      have hM : M = 1 + Matrix.replicateCol Unit u₁ * Matrix.replicateRow Unit (σ ∘ u₁) := by
        rw [← hmul]
      rw [hM, Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Unit) u₁ (σ ∘ u₁)]
      rfl
    constructor
    · intro hdet0
      rw [hrank_eq]
      have hdetM0 : M.det = 0 := hdetM.trans hdet0
      have hlt : M.rank < k := by
        by_contra hge
        push Not at hge
        have hkeq : M.rank = Fintype.card (Fin k) :=
          le_antisymm (by simpa using Matrix.rank_le_width M) (by simpa using hge)
        have hinj := (Matrix.rank_eq_card_iff_mulVec_injective M).mp hkeq
        exact ((Matrix.isUnit_iff_isUnit_det M).mp
          (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero hdetM0
      omega
    · intro hdetne
      rw [hrank_eq]
      have hdetMne : M.det ≠ 0 := hdetM ▸ hdetne
      simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdetMne

/-- Unit $\sigma$-congruence reduces rank-$1$ perturbation counts at any rank-$k$ matrix $Z$
to the canonical projection $\mathrm{diag}(I_k, 0)$. -/
private lemma card_rankOne_perturbations_reduce {n k : ℕ}
    {σ : E →+* E} (hσ : FiniteField.IsQuadraticInvolution σ)
    [Fintype (Matrix.hermitianAddSubgroup σ (Fin n))]
    (Z : Matrix.hermitianAddSubgroup σ (Fin n)) (hZr : Z.val.rank = k) (r : ℕ) :
    (Finset.univ.filter fun R : Matrix.hermitianAddSubgroup σ (Fin n) ↦
        R.val.rank = 1 ∧ (Z + R).val.rank = r).card =
      (Finset.univ.filter fun R : Matrix.hermitianAddSubgroup σ (Fin n) ↦
        R.val.rank = 1 ∧
          (⟨Matrix.canonicalHermitianProj E n k,
            Matrix.isSigmaHermitian_canonicalHermitianProj σ n k⟩ + R).val.rank = r).card := by
  classical
  obtain ⟨P, hP, hcong⟩ :=
    Matrix.exists_sigmaCongruence_eq_canonicalHermitianProj hσ.involutive hσ.ne_id Z.property
  rw [hZr] at hcong
  let e := sigmaCongruenceAddEquiv hσ.involutive hP
  let Z₀ : Matrix.hermitianAddSubgroup σ (Fin n) :=
    ⟨Matrix.canonicalHermitianProj E n k, Matrix.isSigmaHermitian_canonicalHermitianProj σ n k⟩
  have heZ : e Z = Z₀ := Subtype.ext hcong
  refine Finset.card_bij (fun R _ ↦ e R) ?_ ?_ ?_
  · intro R hR
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR ⊢
    refine ⟨(Matrix.rank_sigmaCongruence_of_isUnit σ hP R.val).trans hR.1, ?_⟩
    change (Z₀ + e R).val.rank = r
    rw [← heZ, ← map_add]
    exact (Matrix.rank_sigmaCongruence_of_isUnit σ hP (Z + R).val).trans hR.2
  · intro R₁ _ R₂ _ h; exact e.injective h
  · intro R' hR'
    refine ⟨e.symm R', ?_, e.apply_symm_apply R'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR' ⊢
    have h1 := Matrix.rank_sigmaCongruence_of_isUnit σ hP (e.symm R').val
    have h2 := Matrix.rank_sigmaCongruence_of_isUnit σ hP (Z + e.symm R').val
    change (e (e.symm R')).val.rank = (e.symm R').val.rank at h1
    rw [e.apply_symm_apply] at h1
    change (e (Z + e.symm R')).val.rank = (Z + e.symm R').val.rank at h2
    rw [map_add, heZ, e.apply_symm_apply] at h2
    exact ⟨h1.symm.trans hR'.1, h2.symm.trans hR'.2⟩

/-- Each rank-$1$ matrix in $H_n(E, \sigma)$ has exactly $q + 1$ preimages under
$u \mapsto u u^*$, so filtering rank-$1$ Hermitian matrices by a predicate scales by $q + 1$
when pulled back to nonzero vectors $u \in E^n$. -/
private lemma mul_card_rankOne_filter {n : ℕ}
    {σ : E →+* E} (hσ : FiniteField.IsQuadraticInvolution σ)
    [Fintype (Matrix.hermitianAddSubgroup σ (Fin n))]
    (Pred : Matrix.hermitianAddSubgroup σ (Fin n) → Prop) [DecidablePred Pred] :
    (Matrix.fixedFieldCard σ + 1) *
        (Finset.univ.filter fun R : Matrix.hermitianAddSubgroup σ (Fin n) ↦
          R.val.rank = 1 ∧ Pred R).card =
      Nat.card {u : Fin n → E // u ≠ 0 ∧
        Pred ⟨Matrix.rankOneHermitian σ u,
          Matrix.isSigmaHermitian_rankOneHermitian hσ.involutive u⟩} := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let f : (Fin n → E) → Matrix.hermitianAddSubgroup σ (Fin n) := fun u ↦
    ⟨Matrix.rankOneHermitian σ u, Matrix.isSigmaHermitian_rankOneHermitian hσ.involutive u⟩
  have hmaps : ((Finset.univ.filter fun u : Fin n → E ↦ u ≠ 0 ∧ Pred (f u)) : Set _).MapsTo f
      (Finset.univ.filter fun R : Matrix.hermitianAddSubgroup σ (Fin n) ↦
        R.val.rank = 1 ∧ Pred R) := by
    intro u hu
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨Matrix.rank_rankOneHermitian_of_ne_zero σ hu.1, hu.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hconst : ∀ R ∈ Finset.univ.filter (fun R : Matrix.hermitianAddSubgroup σ (Fin n) ↦
      R.val.rank = 1 ∧ Pred R),
      ((Finset.univ.filter fun u : Fin n → E ↦ u ≠ 0 ∧ Pred (f u)).filter
        (fun u ↦ f u = R)).card = Matrix.fixedFieldCard σ + 1 := fun R hR ↦ by
    have hR1 : R.val.rank = 1 := (Finset.mem_filter.mp hR).2.1
    have hRP : Pred R := (Finset.mem_filter.mp hR).2.2
    have hfilt : (Finset.univ.filter fun u : Fin n → E ↦ u ≠ 0 ∧ Pred (f u)).filter
          (fun u ↦ f u = R) =
        Finset.univ.filter fun u : Fin n → E ↦ Matrix.rankOneHermitian σ u = R.val := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Subtype.ext_iff]
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨fun h0 ↦ ?_, ?_⟩, h⟩⟩
      · rw [h0, Matrix.rankOneHermitian_zero] at h
        rw [← h, Matrix.rank_zero] at hR1
        exact zero_ne_one hR1
      · convert hRP using 1
        exact Subtype.ext h
    rw [hfilt, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact card_rankOneHermitian_fiber hσ R.property hR1
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Count of rank-$1$ Hermitian perturbations raising the rank of $Z$ from $k$ to $k + 1$:
equals $b_k = (q^{2n} - q^{2k}) / (q + 1)$. -/
private lemma card_rankOne_perturbations_add_one {n k : ℕ} (hk : k ≤ n)
    {σ : E →+* E} (hσ : FiniteField.IsQuadraticInvolution σ)
    [Fintype (Matrix.hermitianAddSubgroup σ (Fin n))]
    (Z : Matrix.hermitianAddSubgroup σ (Fin n)) (hZr : Z.val.rank = k) :
    ((Finset.univ.filter fun R : Matrix.hermitianAddSubgroup σ (Fin n) ↦
        R.val.rank = 1 ∧ (Z + R).val.rank = k + 1).card : ℚ) =
      hermitianB (Matrix.fixedFieldCard σ : ℚ) n k := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  set q : ℕ := Matrix.fixedFieldCard σ
  have hq1_ne : (q : ℚ) + 1 ≠ 0 := by positivity
  have hE_card : Fintype.card E = q ^ 2 := by
    rw [← Nat.card_eq_fintype_card, hσ.natCard_eq_natCard_eqLocusField_sq]
  let Z₀ : Matrix.hermitianAddSubgroup σ (Fin n) :=
    ⟨Matrix.canonicalHermitianProj E n k, Matrix.isSigmaHermitian_canonicalHermitianProj σ n k⟩
  rw [card_rankOne_perturbations_reduce hσ Z hZr (k + 1), hermitianB_def, eq_div_iff hq1_ne,
    mul_comm]
  have hmul := mul_card_rankOne_filter hσ (fun R ↦ (Z₀ + R).val.rank = k + 1)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hmul
  have hvec_eq : (Finset.univ.filter fun u : Fin n → E ↦ u ≠ 0 ∧
        (Z₀ + ⟨Matrix.rankOneHermitian σ u,
          Matrix.isSigmaHermitian_rankOneHermitian hσ.involutive u⟩).val.rank = k + 1) =
      Finset.univ.filter fun u : Fin n → E ↦ ∃ i : Fin n, k ≤ (i : ℕ) ∧ u i ≠ 0 := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hchar := rank_canonicalHermitianProj_add_rankOneHermitian (σ := σ) hk u
    change u ≠ 0 ∧ (Matrix.canonicalHermitianProj E n k + Matrix.rankOneHermitian σ u).rank =
        k + 1 ↔ _
    constructor
    · rintro ⟨_, hr⟩
      by_contra hno
      push Not at hno
      by_cases hsum : 1 + ∑ i : Fin k,
          σ (u ⟨i.val, i.isLt.trans_le hk⟩) * u ⟨i.val, i.isLt.trans_le hk⟩ = 0
      · have h1 := (hchar.2 hno).1 hsum; omega
      · have h1 := (hchar.2 hno).2 hsum; omega
    · rintro ⟨i, hik, hine⟩
      exact ⟨fun h0 ↦ hine (congr_fun h0 i), hchar.1 ⟨i, hik, hine⟩⟩
  have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n → E)))
    (p := fun u : Fin n → E ↦ ∃ i : Fin n, k ≤ (i : ℕ) ∧ u i ≠ 0)
  have hsupp_card : (Finset.univ.filter fun u : Fin n → E ↦
      ¬ ∃ i : Fin n, k ≤ (i : ℕ) ∧ u i ≠ 0).card = q ^ (2 * k) := by
    let eSupp : {u : Fin n → E // ∀ i : Fin n, k ≤ (i : ℕ) → u i = 0} ≃ (Fin k → E) :=
      { toFun := fun ⟨u, _⟩ j ↦ u ⟨j.val, j.isLt.trans_le hk⟩
        invFun := fun v ↦ ⟨fun i ↦ if h : (i : ℕ) < k then v ⟨i.val, h⟩ else 0,
          fun i hi ↦ by simp [not_lt.mpr hi]⟩
        left_inv := fun ⟨u, hu⟩ ↦ Subtype.ext <| funext fun i ↦ by
          by_cases h : (i : ℕ) < k
          · simp [h]
          · simp [h, hu i (not_lt.mp h)]
        right_inv := fun v ↦ funext fun j ↦ by simp [j.isLt] }
    have hfilt_eq : (Finset.univ.filter fun u : Fin n → E ↦
          ¬ ∃ i : Fin n, k ≤ (i : ℕ) ∧ u i ≠ 0) =
        Finset.univ.filter fun u : Fin n → E ↦ ∀ i : Fin n, k ≤ (i : ℕ) → u i = 0 := by
      ext u; simp
    rw [hfilt_eq, ← Fintype.card_subtype, Fintype.card_congr eSupp, Fintype.card_fun,
      Fintype.card_fin, hE_card, ← pow_mul]
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hE_card, ← pow_mul,
    hsupp_card] at hcomp
  have hmul' : (q + 1) * (Finset.univ.filter fun R : Matrix.hermitianAddSubgroup σ (Fin n) ↦
        R.val.rank = 1 ∧ (Z₀ + R).val.rank = k + 1).card + q ^ (2 * k) = q ^ (2 * n) := by
    rw [hmul, hvec_eq]; exact hcomp
  have hcast : ((q : ℚ) + 1) *
        ((Finset.univ.filter fun R : Matrix.hermitianAddSubgroup σ (Fin n) ↦
          R.val.rank = 1 ∧ (Z₀ + R).val.rank = k + 1).card : ℚ) + (q : ℚ) ^ (2 * k) =
      (q : ℚ) ^ (2 * n) := by exact_mod_cast hmul'
  linarith

/-- Count of rank-$1$ Hermitian perturbations lowering the rank of $Z$ from $k$ to $k - 1$
(with $1 \le k$): equals $c_k$. -/
private lemma card_rankOne_perturbations_sub_one {n k : ℕ} (hk : k ≤ n)
    {σ : E →+* E} (hσ : FiniteField.IsQuadraticInvolution σ)
    [Fintype (Matrix.hermitianAddSubgroup σ (Fin n))]
    (Z : Matrix.hermitianAddSubgroup σ (Fin n)) (hZr : Z.val.rank = k) :
    ((Finset.univ.filter fun R : Matrix.hermitianAddSubgroup σ (Fin n) ↦
        R.val.rank = 1 ∧ (Z + R).val.rank = k - 1 ∧ 1 ≤ k).card : ℚ) =
      hermitianC (Matrix.fixedFieldCard σ : ℚ) k := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  set q : ℕ := Matrix.fixedFieldCard σ
  have hq1_ne : (q : ℚ) + 1 ≠ 0 := by positivity
  let Z₀ : Matrix.hermitianAddSubgroup σ (Fin n) :=
    ⟨Matrix.canonicalHermitianProj E n k, Matrix.isSigmaHermitian_canonicalHermitianProj σ n k⟩
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hfilt_simp : (Finset.univ.filter fun R : Matrix.hermitianAddSubgroup σ (Fin n) ↦
          R.val.rank = 1 ∧ (Z + R).val.rank = k - 1 ∧ 1 ≤ k) =
        Finset.univ.filter fun R : Matrix.hermitianAddSubgroup σ (Fin n) ↦
          R.val.rank = 1 ∧ (Z + R).val.rank = k - 1 := by
      ext R; simp [hk1]
    rw [hfilt_simp, card_rankOne_perturbations_reduce hσ Z hZr (k - 1), hermitianC_eq_pow_mul,
      eq_div_iff hq1_ne, mul_comm]
    have hmul := mul_card_rankOne_filter hσ (fun R ↦ (Z₀ + R).val.rank = k - 1)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hmul
    have hvec_eq : (Finset.univ.filter fun u : Fin n → E ↦ u ≠ 0 ∧
          (Z₀ + ⟨Matrix.rankOneHermitian σ u,
            Matrix.isSigmaHermitian_rankOneHermitian hσ.involutive u⟩).val.rank = k - 1) =
        Finset.univ.filter fun u : Fin n → E ↦
          (∀ i : Fin n, k ≤ (i : ℕ) → u i = 0) ∧
          1 + ∑ i : Fin k, σ (u ⟨i.val, i.isLt.trans_le hk⟩) *
            u ⟨i.val, i.isLt.trans_le hk⟩ = 0 := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hchar := rank_canonicalHermitianProj_add_rankOneHermitian (σ := σ) hk u
      change u ≠ 0 ∧ (Matrix.canonicalHermitianProj E n k + Matrix.rankOneHermitian σ u).rank =
          k - 1 ↔ _
      constructor
      · rintro ⟨_, hr⟩
        have hsupp : ∀ i : Fin n, k ≤ (i : ℕ) → u i = 0 := by
          by_contra hno
          push Not at hno
          have h1 := hchar.1 hno; omega
        refine ⟨hsupp, ?_⟩
        by_contra hne
        have h1 := (hchar.2 hsupp).2 hne; omega
      · rintro ⟨hsupp, hsum⟩
        have hu_ne : u ≠ 0 := fun h0 ↦ by subst h0; simp at hsum
        exact ⟨hu_ne, (hchar.2 hsupp).1 hsum⟩
    let negOneF : σ.eqLocusField (RingHom.id E) := -1
    have hnegOne_ne : negOneF ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have hvec_card : (Finset.univ.filter fun u : Fin n → E ↦
          (∀ i : Fin n, k ≤ (i : ℕ) → u i = 0) ∧
          1 + ∑ i : Fin k, σ (u ⟨i.val, i.isLt.trans_le hk⟩) *
            u ⟨i.val, i.isLt.trans_le hk⟩ = 0).card =
        Matrix.hermitianFiberCount σ (1 : Matrix (Fin k) (Fin k) E) (negOneF : E) := by
      rw [Matrix.hermitianFiberCount_eq_card_filter]
      refine Finset.card_bij
        (fun u _ j ↦ u ⟨j.val, j.isLt.trans_le hk⟩) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        have heval : Matrix.hermitianFormEval σ (1 : Matrix (Fin k) (Fin k) E)
            (fun j : Fin k ↦ u ⟨j.val, j.isLt.trans_le hk⟩) =
            ∑ i : Fin k, σ (u ⟨i.val, i.isLt.trans_le hk⟩) * u ⟨i.val, i.isLt.trans_le hk⟩ := by
          simp [Matrix.hermitianFormEval_def, dotProduct]
        rw [heval]
        change ∑ i : Fin k, σ (u ⟨i.val, i.isLt.trans_le hk⟩) * u ⟨i.val, i.isLt.trans_le hk⟩ =
          (-1 : E)
        exact eq_neg_of_add_eq_zero_right hu.2
      · intro u₁ hu₁ u₂ hu₂ heq
        have hs₁ := (Finset.mem_filter.mp hu₁).2.1
        have hs₂ := (Finset.mem_filter.mp hu₂).2.1
        ext i
        by_cases h : (i : ℕ) < k
        · exact congr_fun heq ⟨i.val, h⟩
        · rw [hs₁ i (not_lt.mp h), hs₂ i (not_lt.mp h)]
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        refine ⟨fun i ↦ if h : (i : ℕ) < k then v ⟨i.val, h⟩ else 0, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun i hi ↦ by simp [not_lt.mpr hi], ?_⟩
          have hsum : ∑ i : Fin k, σ (v i) * v i = -1 := by
            simpa [Matrix.hermitianFormEval_def, dotProduct, negOneF] using hv
          simp only [Fin.is_lt, ↓reduceDIte]
          rw [hsum, add_neg_cancel]
        · ext j; simp [j.isLt]
    have hfc := Matrix.hermitianFiberCount_of_ne_zero_int hk1 hσ
      (Matrix.isSigmaHermitian_one σ) hnegOne_ne
    rw [Matrix.rank_one, Fintype.card_fin] at hfc
    have hmul_eq : (q + 1) * (Finset.univ.filter fun R : Matrix.hermitianAddSubgroup σ (Fin n) ↦
          R.val.rank = 1 ∧ (Z₀ + R).val.rank = k - 1).card =
        Matrix.hermitianFiberCount σ (1 : Matrix (Fin k) (Fin k) E) (negOneF : E) := by
      rw [hmul, hvec_eq, hvec_card]
    have hZ : ((q : ℤ) + 1) *
          ((Finset.univ.filter fun R : Matrix.hermitianAddSubgroup σ (Fin n) ↦
            R.val.rank = 1 ∧ (Z₀ + R).val.rank = k - 1).card : ℤ) =
        (q : ℤ) ^ (k - 1) * ((q : ℤ) ^ k - (-1 : ℤ) ^ k) := by
      have hcast : ((q : ℤ) + 1) *
          ((Finset.univ.filter fun R : Matrix.hermitianAddSubgroup σ (Fin n) ↦
            R.val.rank = 1 ∧ (Z₀ + R).val.rank = k - 1).card : ℤ) =
          (Matrix.hermitianFiberCount σ (1 : Matrix (Fin k) (Fin k) E) (negOneF : E) : ℤ) := by
        exact_mod_cast hmul_eq
      rw [hcast, hfc, (by omega : 2 * k - k - 1 = k - 1)]
    exact_mod_cast hZ

/-- Count of rank-$1$ Hermitian perturbations preserving the rank $k$ of $Z$:
equals $a_k = b_0 - b_k - c_k$. -/
private lemma card_rankOne_perturbations_eq {n k : ℕ} (hk : k ≤ n)
    {σ : E →+* E} (hσ : FiniteField.IsQuadraticInvolution σ)
    [Fintype (Matrix.hermitianAddSubgroup σ (Fin n))]
    (Z : Matrix.hermitianAddSubgroup σ (Fin n)) (hZr : Z.val.rank = k) :
    ((Finset.univ.filter fun R : Matrix.hermitianAddSubgroup σ (Fin n) ↦
        R.val.rank = 1 ∧ (Z + R).val.rank = k).card : ℚ) =
      hermitianA (Matrix.fixedFieldCard σ : ℚ) n k := by
  classical
  set q : ℕ := Matrix.fixedFieldCard σ
  have hB := card_rankOne_perturbations_add_one hk hσ Z hZr
  have hC := card_rankOne_perturbations_sub_one hk hσ Z hZr
  have htotal : ((Finset.univ.filter fun R : Matrix.hermitianAddSubgroup σ (Fin n) ↦
      R.val.rank = 1).card : ℚ) = hermitianB (q : ℚ) n 0 := by
    have h0 :=
      hermitianRankCharSum_one_eq_hermitianP1 hσ (0 : Matrix.hermitianAddSubgroup σ (Fin n))
    rw [hermitianRankCharSum_eq_sum] at h0
    simp only [hermitianTraceBichar_zero_right, Finset.sum_const, nsmul_eq_mul, mul_one,
      ZeroMemClass.coe_zero, Matrix.rank_zero, hermitianP1_zero] at h0
    rw [hermitianB_zero_right]
    exact_mod_cast h0
  let S1 := Finset.univ.filter fun R : Matrix.hermitianAddSubgroup σ (Fin n) ↦ R.val.rank = 1
  let Sp := Finset.univ.filter fun R : Matrix.hermitianAddSubgroup σ (Fin n) ↦
    R.val.rank = 1 ∧ (Z + R).val.rank = k + 1
  let Sm := Finset.univ.filter fun R : Matrix.hermitianAddSubgroup σ (Fin n) ↦
    R.val.rank = 1 ∧ (Z + R).val.rank = k - 1 ∧ 1 ≤ k
  let Se := Finset.univ.filter fun R : Matrix.hermitianAddSubgroup σ (Fin n) ↦
    R.val.rank = 1 ∧ (Z + R).val.rank = k
  have hdisj_pm : Disjoint Sp Sm := by
    rw [Finset.disjoint_left]
    intro R h1 h2
    have ha := (Finset.mem_filter.mp h1).2.2
    have hb := (Finset.mem_filter.mp h2).2.2
    omega
  have hdisj_e : Disjoint (Sp ∪ Sm) Se := by
    rw [Finset.disjoint_left]
    intro R h1 h2
    have he := (Finset.mem_filter.mp h2).2.2
    rcases Finset.mem_union.mp h1 with h1 | h1
    · have ha := (Finset.mem_filter.mp h1).2.2; omega
    · have hb := (Finset.mem_filter.mp h1).2.2; omega
  have hunion : S1 = (Sp ∪ Sm) ∪ Se := by
    ext R
    simp only [S1, Sp, Sm, Se, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hR1
      have hup : (Z + R).val.rank ≤ k + 1 := by
        have h1 : (Z.val + R.val).rank ≤ Z.val.rank + R.val.rank := Matrix.rank_add_le Z.val R.val
        change (Z.val + R.val).rank ≤ k + 1; omega
      have hlo : k ≤ (Z + R).val.rank + 1 := by
        have hsub : Z.val = (Z.val + R.val) + (-R.val) := by abel
        have h1 := Matrix.rank_add_le (Z.val + R.val) (-R.val)
        rw [← hsub, Matrix.rank_neg] at h1
        change k ≤ (Z.val + R.val).rank + 1; omega
      by_cases h1 : (Z + R).val.rank = k + 1
      · exact Or.inl (Or.inl ⟨hR1, h1⟩)
      · by_cases h2 : (Z + R).val.rank = k
        · exact Or.inr ⟨hR1, h2⟩
        · exact Or.inl (Or.inr ⟨hR1, by omega, by omega⟩)
    · rintro ((h | h) | h) <;> exact h.1
  have hcard_sum : S1.card = Sp.card + Sm.card + Se.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj_e, Finset.card_union_of_disjoint hdisj_pm]
  have hQ : (S1.card : ℚ) = (Sp.card : ℚ) + (Sm.card : ℚ) + (Se.card : ℚ) := by
    exact_mod_cast hcard_sum
  rw [hermitianA_def]
  linarith [htotal, hB, hC, hQ]

/-- Exact count of rank-$1$ perturbations $R \in H_n(E, \sigma)$ raising, lowering, or preserving
the rank of a rank-$k$ Hermitian matrix $Z \in H_n(E, \sigma)$. -/
private lemma card_rankOne_perturbations {n k : ℕ} (hk : k ≤ n)
    {σ : E →+* E} (hσ : FiniteField.IsQuadraticInvolution σ)
    [Fintype (Matrix.hermitianAddSubgroup σ (Fin n))]
    (Z : Matrix.hermitianAddSubgroup σ (Fin n)) (hZr : Z.val.rank = k) :
    ((Finset.univ.filter fun R : Matrix.hermitianAddSubgroup σ (Fin n) ↦
        R.val.rank = 1 ∧ (Z + R).val.rank = k + 1).card : ℚ) =
      hermitianB (Matrix.fixedFieldCard σ : ℚ) n k ∧
    ((Finset.univ.filter fun R : Matrix.hermitianAddSubgroup σ (Fin n) ↦
        R.val.rank = 1 ∧ (Z + R).val.rank = k - 1 ∧ 1 ≤ k).card : ℚ) =
      hermitianC (Matrix.fixedFieldCard σ : ℚ) k ∧
    ((Finset.univ.filter fun R : Matrix.hermitianAddSubgroup σ (Fin n) ↦
        R.val.rank = 1 ∧ (Z + R).val.rank = k).card : ℚ) =
      hermitianA (Matrix.fixedFieldCard σ : ℚ) n k :=
  ⟨card_rankOne_perturbations_add_one hk hσ Z hZr,
    card_rankOne_perturbations_sub_one hk hσ Z hZr,
    card_rankOne_perturbations_eq hk hσ Z hZr⟩

/-- **Three-term recurrence for `hermitianRankCharSum`**: for $1 \le k$ and $k + 1 \le n$,
$P_1(Y)\, P_k(Y) = c_{k+1} P_{k+1}(Y) + a_k P_k(Y) + b_{k-1} P_{k-1}(Y)$. -/
theorem hermitianRankCharSum_three_term_recurrence {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n)
    {σ : E →+* E} (hσ : FiniteField.IsQuadraticInvolution σ)
    (Y : Matrix.hermitianAddSubgroup σ (Fin n)) :
    hermitianRankCharSum 1 Y * hermitianRankCharSum k Y =
      (hermitianC (Matrix.fixedFieldCard σ : ℚ) (k + 1) : ℂ) *
        hermitianRankCharSum (k + 1) Y +
      (hermitianA (Matrix.fixedFieldCard σ : ℚ) n k : ℂ) *
        hermitianRankCharSum k Y +
      (hermitianB (Matrix.fixedFieldCard σ : ℚ) n (k - 1) : ℂ) *
        hermitianRankCharSum (k - 1) Y := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  let H := Matrix.hermitianAddSubgroup σ (Fin n)
  let _ : Fintype H := Fintype.ofFinite H
  simp_rw [hermitianRankCharSum_eq_sum]
  let S1 := Finset.univ.filter fun R : H ↦ R.val.rank = 1
  let Sk := Finset.univ.filter fun X : H ↦ X.val.rank = k
  have hlhs : (∑ R ∈ S1, hermitianTraceBichar R Y) * (∑ X ∈ Sk, hermitianTraceBichar X Y) =
      ∑ Z : H, (((S1.filter fun R ↦ (Z - R).val.rank = k).card : ℂ) *
        hermitianTraceBichar Z Y) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← hermitianTraceBichar_add_left]
    rw [← Finset.sum_product']
    have hmaps : ((S1 ×ˢ Sk : Finset (H × H)) : Set (H × H)).MapsTo (fun p ↦ p.1 + p.2)
        (Finset.univ : Finset H) := fun _ _ ↦ Finset.mem_univ _
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun Z _ ↦ ?_
    have hterm : ∀ p ∈ (S1 ×ˢ Sk).filter (fun p : H × H ↦ p.1 + p.2 = Z),
        hermitianTraceBichar (p.1 + p.2) Y = hermitianTraceBichar Z Y := fun p hp ↦ by
      rw [(Finset.mem_filter.mp hp).2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    congr 1
    exact_mod_cast Finset.card_bij (fun (p : H × H) _ ↦ p.1)
      (fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_product, S1, Sk, Finset.mem_univ, true_and] at hp ⊢
        refine ⟨hp.1.1, ?_⟩
        have hsub : Z - p.1 = p.2 := (eq_sub_of_add_eq' hp.2).symm
        rw [hsub]; exact hp.1.2)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        have h1 : p₁.1 + p₁.2 = Z := (Finset.mem_filter.mp hp₁).2
        have h2 : p₂.1 + p₂.2 = Z := (Finset.mem_filter.mp hp₂).2
        rw [heq] at h1
        exact Prod.ext heq (add_left_cancel (h1.trans h2.symm)))
      (fun R hR ↦ by
        simp only [Finset.mem_filter, S1, Finset.mem_univ, true_and] at hR
        refine ⟨(R, Z - R), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, S1, Sk, Finset.mem_univ, true_and,
          add_sub_cancel, and_true]
        exact ⟨hR.1, hR.2⟩)
  rw [hlhs]
  have hcount : ∀ Z : H,
      ((S1.filter fun R ↦ (Z - R).val.rank = k).card : ℂ) =
        if Z.val.rank = k + 1 then (hermitianC (Matrix.fixedFieldCard σ : ℚ) (k + 1) : ℂ)
        else if Z.val.rank = k then (hermitianA (Matrix.fixedFieldCard σ : ℚ) n k : ℂ)
        else if Z.val.rank = k - 1 then (hermitianB (Matrix.fixedFieldCard σ : ℚ) n (k - 1) : ℂ)
        else 0 := fun Z ↦ by
    have hneg_bij : (S1.filter fun R ↦ (Z - R).val.rank = k).card =
        (Finset.univ.filter fun R : H ↦ R.val.rank = 1 ∧ (Z + R).val.rank = k).card := by
      refine Finset.card_bij (fun R _ ↦ -R) ?_ ?_ ?_
      · intro R hR
        simp only [Finset.mem_filter, S1, Finset.mem_univ, true_and] at hR ⊢
        exact ⟨by simpa using (Matrix.rank_neg R.val).trans hR.1,
          by simpa [sub_eq_add_neg] using hR.2⟩
      · intro R₁ _ R₂ _ h; exact neg_injective h
      · intro R hR
        refine ⟨-R, ?_, neg_neg R⟩
        simp only [Finset.mem_filter, S1, Finset.mem_univ, true_and] at hR ⊢
        exact ⟨by simpa using (Matrix.rank_neg R.val).trans hR.1,
          by simpa [sub_neg_eq_add] using hR.2⟩
    rw [hneg_bij]
    by_cases h1 : Z.val.rank = k + 1
    · rw [ite_eq_left h1]
      have hcnt := (card_rankOne_perturbations hkn hσ Z h1).2.1
      have hfilt : (Finset.univ.filter fun R : H ↦ R.val.rank = 1 ∧ (Z + R).val.rank = k) =
          Finset.univ.filter fun R : H ↦
            R.val.rank = 1 ∧ (Z + R).val.rank = (k + 1) - 1 ∧ 1 ≤ k + 1 := by
        ext R; simp
      rw [hfilt]
      exact_mod_cast hcnt
    · rw [ite_eq_right h1]
      by_cases h2 : Z.val.rank = k
      · rw [ite_eq_left h2]
        exact_mod_cast (card_rankOne_perturbations (by omega) hσ Z h2).2.2
      · rw [ite_eq_right h2]
        by_cases h3 : Z.val.rank = k - 1
        · rw [ite_eq_left h3]
          have hcnt := (card_rankOne_perturbations (by omega : k - 1 ≤ n) hσ Z h3).1
          rw [(by omega : k - 1 + 1 = k)] at hcnt
          exact_mod_cast hcnt
        · rw [ite_eq_right h3]
          have hemp : (Finset.univ.filter fun R : H ↦ R.val.rank = 1 ∧
              (Z + R).val.rank = k) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro R _ ⟨hR1, hZR⟩
            have hup : (Z.val + R.val).rank ≤ Z.val.rank + R.val.rank :=
                Matrix.rank_add_le Z.val R.val
            have hlo : Z.val.rank ≤ (Z.val + R.val).rank + R.val.rank := by
              have hsub : Z.val = (Z.val + R.val) + (-R.val) := by abel
              have hle := Matrix.rank_add_le (Z.val + R.val) (-R.val)
              rw [← hsub, Matrix.rank_neg] at hle
              exact hle
            change (Z.val + R.val).rank = k at hZR
            omega
          rw [hemp, Finset.card_empty, Nat.cast_zero]
  simp_rw [hcount]
  have hsplit : ∀ Z : H,
      (if Z.val.rank = k + 1 then (hermitianC (Matrix.fixedFieldCard σ : ℚ) (k + 1) : ℂ)
        else if Z.val.rank = k then (hermitianA (Matrix.fixedFieldCard σ : ℚ) n k : ℂ)
        else if Z.val.rank = k - 1 then (hermitianB (Matrix.fixedFieldCard σ : ℚ) n (k - 1) : ℂ)
        else 0) * hermitianTraceBichar Z Y =
      (if Z.val.rank = k + 1 then (hermitianC (Matrix.fixedFieldCard σ : ℚ) (k + 1) : ℂ) *
          hermitianTraceBichar Z Y else 0) +
      (if Z.val.rank = k then (hermitianA (Matrix.fixedFieldCard σ : ℚ) n k : ℂ) *
          hermitianTraceBichar Z Y else 0) +
      (if Z.val.rank = k - 1 then (hermitianB (Matrix.fixedFieldCard σ : ℚ) n (k - 1) : ℂ) *
          hermitianTraceBichar Z Y else 0) := fun Z ↦ by
    by_cases h1 : Z.val.rank = k + 1
    · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right (by omega : Z.val.rank ≠ k),
        ite_eq_right (by omega : Z.val.rank ≠ k - 1), add_zero, add_zero]
    · by_cases h2 : Z.val.rank = k
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2,
          ite_eq_right (by omega : Z.val.rank ≠ k - 1), zero_add, add_zero]
      · by_cases h3 : Z.val.rank = k - 1
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, ite_eq_right h1, ite_eq_right h2,
            ite_eq_left h3, zero_add, zero_add]
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h1, ite_eq_right h2,
            ite_eq_right h3, zero_mul, add_zero, add_zero]
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum]
  congr 1

/-- **Exact eigenmatrix evaluation**: for every $k \le n$ and every $Y \in H_n(E, \sigma)$,
$P_k(Y) = \mathrm{hermitianP}(q, n, k, \mathrm{rank}(Y))$. -/
theorem hermitianRankCharSum_eq_hermitianP {n k : ℕ} (hk : k ≤ n) {σ : E →+* E}
    (hσ : FiniteField.IsQuadraticInvolution σ) (Y : Matrix.hermitianAddSubgroup σ (Fin n)) :
    hermitianRankCharSum k Y = (hermitianP (Matrix.fixedFieldCard σ : ℚ) n k Y.val.rank : ℂ) := by
  have hq2 : 2 ≤ Matrix.fixedFieldCard σ :=
    FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ)
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [hermitianP_one]
    exact hermitianRankCharSum_one_eq_hermitianP1 hσ Y
  | more k ih0 ih1 =>
    have hrec1 := hermitianRankCharSum_three_term_recurrence (by omega : 1 ≤ k + 1) hk hσ Y
    simp only [Nat.add_sub_cancel] at hrec1
    rw [hermitianRankCharSum_one_eq_hermitianP1 hσ Y, ih1 (by omega), ih0 (by omega)] at hrec1
    have hrec2 := hermitianP1_mul_hermitianP (q := Matrix.fixedFieldCard σ) (n := n)
      (k := k + 1) (j := Y.val.rank) hq2 (by omega)
    have hrec2C : (hermitianP1 (Matrix.fixedFieldCard σ : ℚ) n Y.val.rank : ℂ) *
          (hermitianP (Matrix.fixedFieldCard σ : ℚ) n (k + 1) Y.val.rank : ℂ) =
        (hermitianC (Matrix.fixedFieldCard σ : ℚ) (k + 2) : ℂ) *
          (hermitianP (Matrix.fixedFieldCard σ : ℚ) n (k + 2) Y.val.rank : ℂ) +
        (hermitianA (Matrix.fixedFieldCard σ : ℚ) n (k + 1) : ℂ) *
          (hermitianP (Matrix.fixedFieldCard σ : ℚ) n (k + 1) Y.val.rank : ℂ) +
        (hermitianB (Matrix.fixedFieldCard σ : ℚ) n k : ℂ) *
          (hermitianP (Matrix.fixedFieldCard σ : ℚ) n k Y.val.rank : ℂ) := by
      exact_mod_cast hrec2
    have hc_ne : (hermitianC (Matrix.fixedFieldCard σ : ℚ) (k + 2) : ℂ) ≠ 0 := by
      exact_mod_cast (hermitianC_pos hq2 (by omega : 1 ≤ k + 2)).ne'
    apply mul_left_cancel₀ hc_ne
    linear_combination hrec2C - hrec1

/-- **Rank-class cardinality formula**: the number of rank-$k$ Hermitian matrices in
$H_n(E, \sigma)$ equals `hermitianValency (Matrix.fixedFieldCard σ) n k` for every $k \le n$. -/
theorem card_hermitianRankClass_eq_hermitianValency {n k : ℕ} (hk : k ≤ n) {σ : E →+* E}
    (hσ : FiniteField.IsQuadraticInvolution σ)
    [Fintype (Matrix.hermitianAddSubgroup σ (Fin n))]
    [DecidablePred fun X : Matrix.hermitianAddSubgroup σ (Fin n) ↦ X.val.rank = k] :
    ((Finset.univ.filter fun X : Matrix.hermitianAddSubgroup σ (Fin n) ↦ X.val.rank = k).card : ℚ) =
      hermitianValency (Matrix.fixedFieldCard σ : ℚ) n k := by
  have hq2 : 2 ≤ Matrix.fixedFieldCard σ :=
    FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ)
  have h0 := hermitianRankCharSum_eq_hermitianP hk hσ (0 : Matrix.hermitianAddSubgroup σ (Fin n))
  rw [hermitianRankCharSum_eq_sum] at h0
  simp only [hermitianTraceBichar_zero_right, Finset.sum_const, nsmul_eq_mul, mul_one,
    ZeroMemClass.coe_zero, Matrix.rank_zero, hermitianP_zero_right hq2 hk] at h0
  exact_mod_cast h0

end RankOneParamAndRecurrence

end AssociationScheme
