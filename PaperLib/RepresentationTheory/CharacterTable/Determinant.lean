module

public import PaperLib.GroupTheory.Commutator.CommutingProbability
public import TauCeti.RepresentationTheory.CharacterTable.RealClasses

import Mathlib.GroupTheory.Abelianization.Finite
import TauCeti.RepresentationTheory.LinearCharacter.Basic

/-!
# Orthogonality Inverse, Signed Determinant Square, and Commuting Probability

Let $G$ be a finite group with $r = |\mathrm{Cl}(G)|$ conjugacy classes, and let $k$ be an
algebraically closed field in which $|G| \cdot 1_k$ is invertible. Because the ordinary character
table $X_{k, G}$ (`TauCeti.characterTable k G`) has rows indexed by $\mathrm{Fin}\, r$ and columns
indexed by $\mathrm{Cl}(G)$, Schur's first and second orthogonality relations assemble into an
explicit two-sided matrix inverse $Y_{k, G}$ (`TauCeti.characterTableInv k G`), determine the
square of the determinant of $X_{k, G}$ up to a sign governed by the non-real conjugacy classes of
$G$, and combine with degree-one character enumeration to control the rational commuting probability
$\mathrm{Pr}_{\mathrm{comm}}(G)$ (`commProb G`).

Specifically, this module establishes three main results:

1. **Orthogonality inverse and unit determinant**: The matrix
   $Y_{k, G}(C, j) = |G|^{-1} |C| \cdot X_{k, G}(j, C^{-1})$ satisfies $X_{k, G} \cdot Y_{k, G} =
   I_r$ and $Y_{k, G} \cdot X_{k, G} = I_{\mathrm{Cl}(G)}$. Reindexing columns along any bijection
   $e : \mathrm{Fin}\, r \xrightarrow{\sim} \mathrm{Cl}(G)$ makes $X_{k, G}^{(e)}$ an invertible
   $r \times r$ matrix over $k$ with unit determinant.
2. **Non-real class pairs and the signed determinant-square formula**: The non-real class count
   $n_{\mathrm{nr}}(G) = |\{C \in \mathrm{Cl}(G) \mid C^{-1} \ne C\}|$
   (`TauCeti.nonRealClassCount`) is even, the class-inversion permutation $\iota(C) = C^{-1}$ has
   signature $(-1)^{s(G)}$ where $s(G) = n_{\mathrm{nr}}(G) / 2$ (`TauCeti.nonRealClassPairs`), and
   for every column enumeration $e : \mathrm{Fin}\, r \xrightarrow{\sim} \mathrm{Cl}(G)$,
   \[
     \bigl(\det X_{k, G}^{(e)}\bigr)^2
       = (-1)^{s(G)} \prod_{C \in \mathrm{Cl}(G)} \frac{|G|}{|C|}
       = (-1)^{s(G)} \prod_{C \in \mathrm{Cl}(G)} \Bigl(\frac{|G|}{|C|}\Bigr)_{\!\mathbb{N}},
   \]
   which is independent of row and column enumerations and lies in the prime subring
   $\mathbb{Z} \cdot 1_k \subseteq k$.
3. **Derived-subgroup class bound and Gustafson's $5/8$ theorem**: Splitting
   $\sum_{i=0}^{r-1} d_i^2 = |G|$ across the $[G : [G, G]]$ complex irreducible characters of
   degree $1$ and their complement yields the sharp bound $4 |\mathrm{Cl}(G)| \le |G| +
   3 [G : [G, G]]$ (with equality if and only if every irreducible complex character has degree $1$
   or $2$), the rational bound $\mathrm{Pr}_{\mathrm{comm}}(G) \le \frac{1}{4}(1 + 3 / |[G, G]|)$,
   Gustafson's upper bound $\mathrm{Pr}_{\mathrm{comm}}(G) \le 5 / 8$ for every finite non-abelian
   group, and attainment $\mathrm{Pr}_{\mathrm{comm}}(G) = 5 / 8$ whenever $[G : Z(G)] = 4$.

Concrete witnesses verify an active negative determinant square $(\det X)^2 = -27 < 0$ on the cyclic
group $\mathrm{Multiplicative}(\mathbb{Z}/3\mathbb{Z})$ ($s(G) = 1$), real-class vanishing
$s(D_3) = 0$ on $D_3$, attainment $\mathrm{Pr}_{\mathrm{comm}}(D_4) = 5 / 8$ (re-exported as
`DihedralGroup.commProb_four`), and strict inequality
$\mathrm{Pr}_{\mathrm{comm}}(D_3) = 1 / 2 < 5 / 8$.

## Main declarations

* `TauCeti.characterTableInv`: the orthogonality inverse matrix
  $Y_{k, G} \in \mathrm{Mat}_{\mathrm{Cl}(G) \times \mathrm{Fin}\, r}(k)$, with
  `TauCeti.characterTableInv_def`, `TauCeti.characterTableInv_apply`, and
  `TauCeti.characterTableInv_complex_apply`.
* `TauCeti.nonRealClassCount` and `TauCeti.nonRealClassPairs`: the count $n_{\mathrm{nr}}(G)$ of
  non-real conjugacy classes $C^{-1} \ne C$ and the count $s(G) = n_{\mathrm{nr}}(G) / 2$ of
  mutually inverse non-real class pairs, with `TauCeti.nonRealClassCount_eq_card_not_isRealClass`
  and `TauCeti.nonRealClassCount_eq_card_filter`.
* `TauCeti.characterTable_mul_characterTableInv`, `TauCeti.characterTableInv_mul_characterTable`,
  `TauCeti.isUnit_characterTable_submatrix`, `TauCeti.isUnit_det_characterTable_submatrix`, and
  `TauCeti.det_characterTable_submatrix_ne_zero`: two-sided orthogonality inversion and
  invertibility of square-reindexed character tables.
* `TauCeti.even_nonRealClassCount`, `TauCeti.two_mul_nonRealClassPairs`,
  `TauCeti.sign_inv_conjClasses`, `TauCeti.det_characterTable_submatrix_sq`,
  `TauCeti.det_characterTable_submatrix_sq_eq_nat_div`,
  `TauCeti.det_characterTable_submatrix_sq_eq`, and
  `TauCeti.exists_intCast_eq_det_characterTable_submatrix_sq`: parity of non-real classes, sign of
  class inversion, and the signed determinant-square formula.
* `TauCeti.four_mul_card_conjClasses_le`, `TauCeti.four_mul_card_conjClasses_eq_iff`,
  `TauCeti.commProb_le_one_fourth_mul_one_add_three_div`,
  `TauCeti.eight_mul_card_conjClasses_le_five_mul_card`, and
  `TauCeti.not_isMulCommutative_of_center_index_eq_four`: derived-subgroup class bounds and
  character-table commuting-probability bounds (with
  `commProb_le_five_eighths_of_not_isMulCommutative`,
  `commProb_eq_five_eighths_iff_index_center_eq_four`, and `DihedralGroup.commProb_four`
  re-exported from `PaperLib.GroupTheory.Commutator.CommutingProbability`).
* `TauCeti.nonRealClassPairs_multiplicative_zmod_three`,
  `TauCeti.det_characterTable_multiplicative_zmod_three_sq`,
  `TauCeti.nonRealClassPairs_dihedral_three`, and `TauCeti.commProb_dihedral_three`: concrete
  witnesses on $\mathrm{Multiplicative}(\mathbb{Z}/3\mathbb{Z})$ and $D_3$.
-/

public section

namespace TauCeti

open scoped Matrix

universe u v

/-! ### Orthogonality inverse matrix and non-real conjugacy-class counts -/

section OrthogonalityInverse

variable (k : Type u) (G : Type v) [Field k] [Group G] [Finite G] [IsAlgClosed k]
  [Invertible (Nat.card G : k)]

/-- The **orthogonality inverse matrix** $Y_{k, G}$ of the character table `TauCeti.characterTable`:
its $(C, j)$ entry is $|G|^{-1} |C| \cdot X_{k, G}(j, C^{-1})$, where $C \in \mathrm{Cl}(G)$ is a
conjugacy class and $j \in \mathrm{Fin}\, |\mathrm{Cl}(G)|$ indexes an irreducible character row. -/
noncomputable def characterTableInv :
    Matrix (ConjClasses G) (Fin (Nat.card (ConjClasses G))) k :=
  fun C j ↦ (Nat.card G : k)⁻¹ * (Nat.card C.carrier : k) * characterTable k G j C⁻¹

omit [Finite G] in
/-- Defining formula for `TauCeti.characterTableInv`. -/
theorem characterTableInv_def :
    characterTableInv k G =
      fun C j ↦ (Nat.card G : k)⁻¹ * (Nat.card C.carrier : k) * characterTable k G j C⁻¹ :=
  (rfl)

omit [Finite G] in
/-- Entrywise evaluation of `TauCeti.characterTableInv k G` at conjugacy class `C` and row `j`. -/
@[simp, grind =]
theorem characterTableInv_apply (C : ConjClasses G) (j : Fin (Nat.card (ConjClasses G))) :
    characterTableInv k G C j =
      (Nat.card G : k)⁻¹ * (Nat.card C.carrier : k) * characterTable k G j C⁻¹ :=
  (rfl)

end OrthogonalityInverse

section ComplexInverse

variable (G : Type v) [Group G] [Finite G]

/-- Over $\mathbb{C}$, the $(C, j)$ entry of `TauCeti.characterTableInv` is expressed in Hermitian
form via complex conjugation of $X_{\mathbb{C}, G}(j, C)$. -/
theorem characterTableInv_complex_apply (C : ConjClasses G) (j : Fin (Nat.card (ConjClasses G))) :
    characterTableInv ℂ G C j =
      (Nat.card G : ℂ)⁻¹ * (Nat.card C.carrier : ℂ) *
        (starRingEnd ℂ) (characterTable ℂ G j C) := by
  rw [characterTableInv_apply, conj_characterTable]

end ComplexInverse

section NonRealClasses

variable (G : Type v) [Group G]

/-- The **non-real class count** $n_{\mathrm{nr}}(G) = |\{C \in \mathrm{Cl}(G) \mid C^{-1} \ne C\}|$
of a group $G$, counting conjugacy classes moved by the inversion involution $C \mapsto C^{-1}$. -/
noncomputable def nonRealClassCount : ℕ :=
  Nat.card {C : ConjClasses G // C⁻¹ ≠ C}

/-- Defining formula for `TauCeti.nonRealClassCount`. -/
theorem nonRealClassCount_def :
    nonRealClassCount G = Nat.card {C : ConjClasses G // C⁻¹ ≠ C} :=
  (rfl)

/-- The non-real class count equals the cardinality of conjugacy classes that do not satisfy
`TauCeti.IsRealClass`. -/
theorem nonRealClassCount_eq_card_not_isRealClass :
    nonRealClassCount G = Nat.card {C : ConjClasses G // ¬ IsRealClass C} :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ isRealClass_iff_inv_eq.not.symm)

/-- When $\mathrm{Cl}(G)$ is finite with decidable equality, `TauCeti.nonRealClassCount` equals the
cardinality of the filtered `Finset` of classes satisfying $C^{-1} \ne C$. -/
theorem nonRealClassCount_eq_card_filter [Fintype (ConjClasses G)] [DecidableEq (ConjClasses G)] :
    nonRealClassCount G = (Finset.univ.filter fun C : ConjClasses G ↦ C⁻¹ ≠ C).card := by
  rw [nonRealClassCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The **non-real class-pair count** $s(G) = n_{\mathrm{nr}}(G) / 2$, counting unordered pairs
$\{C, C^{-1}\}$ of distinct mutually inverse non-real conjugacy classes of $G$. -/
noncomputable def nonRealClassPairs : ℕ :=
  nonRealClassCount G / 2

/-- Defining formula for `TauCeti.nonRealClassPairs`. -/
theorem nonRealClassPairs_def :
    nonRealClassPairs G = nonRealClassCount G / 2 :=
  (rfl)

/-- For any finite group $G$, the non-real class count $n_{\mathrm{nr}}(G)$ is even, being the
support cardinality of the involution $C \mapsto C^{-1}$ on $\mathrm{Cl}(G)$. -/
theorem even_nonRealClassCount [Finite G] : Even (nonRealClassCount G) := by
  classical
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  let τ : Equiv.Perm (ConjClasses G) := Equiv.inv (ConjClasses G)
  have hsq : τ ^ 2 = 1 := by
    ext C
    simp [τ, sq]
  have hsupp : nonRealClassCount G = τ.supportFinset.card := by
    rw [nonRealClassCount_eq_card_filter]
    exact congrArg Finset.card (by ext C; simp [τ])
  rw [hsupp]
  exact even_iff_two_dvd.mpr (Equiv.Perm.two_dvd_card_supportFinset hsq)

/-- Twice the number of non-real class pairs recovers the non-real class count:
$2 s(G) = n_{\mathrm{nr}}(G)$. -/
theorem two_mul_nonRealClassPairs [Finite G] :
    2 * nonRealClassPairs G = nonRealClassCount G := by
  rw [nonRealClassPairs_def]
  exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (even_nonRealClassCount G))

/-- The permutation signature of the inversion involution $\iota(C) = C^{-1}$ on the conjugacy
classes of a group with finitely many conjugacy classes equals $(-1)^{s(G)}$. -/
theorem sign_inv_conjClasses [Fintype (ConjClasses G)] [DecidableEq (ConjClasses G)] :
    Equiv.Perm.sign (Equiv.inv (ConjClasses G)) = (-1) ^ nonRealClassPairs G := by
  let τ : Equiv.Perm (ConjClasses G) := Equiv.inv (ConjClasses G)
  have hsq : τ ^ 2 = 1 := by
    ext C
    simp [τ, sq]
  have hsum : τ.cycleType.sum = 2 * τ.cycleType.card := by
    conv_lhs => rw [Equiv.Perm.cycleType_of_pow_prime_eq_one hsq]
    rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]
  have hsupp : nonRealClassCount G = τ.supportFinset.card := by
    rw [nonRealClassCount_eq_card_filter]
    exact congrArg Finset.card (by ext C; simp [τ])
  have hpairs : nonRealClassPairs G = τ.cycleType.card := by
    rw [nonRealClassPairs_def, hsupp, ← τ.sum_cycleType, hsum, Nat.mul_div_right _ zero_lt_two]
  rw [Equiv.Perm.sign_of_cycleType, hsum, hpairs]
  have heven : Even (2 * τ.cycleType.card) := ⟨τ.cycleType.card, two_mul _⟩
  rw [pow_add, heven.neg_one_pow, one_mul]

end NonRealClasses

/-! ### Two-sided invertibility and signed determinant-square formula -/

section DeterminantSquare

variable (k : Type u) (G : Type v) [Field k] [Group G] [Finite G] [IsAlgClosed k]
  [Invertible (Nat.card G : k)]

/-- **Right inverse identity for the character table**: first (row) orthogonality collected over
conjugacy classes gives $X_{k, G} \cdot Y_{k, G} = I_r$. -/
theorem characterTable_mul_characterTableInv [Fintype (ConjClasses G)] :
    characterTable k G * characterTableInv k G = 1 := by
  let _ : Fintype G := Fintype.ofFinite G
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply,
    ← card_inv_mul_sum_characterTable_mul_characterTable_inv i j]
  have hsum := ClassFunction.sum_eq_sum_conjClasses
    (ClassFunction.ofConjClasses (k := k) (G := G)
      fun C ↦ characterTable k G i C * characterTable k G j C⁻¹)
  simp only [ClassFunction.ofConjClasses_apply, ClassFunction.toConjClasses_ofConjClasses,
    ConjClasses.inv_mk] at hsum
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [characterTableInv_apply]
  ring

omit [Finite G] in
/-- **Left inverse identity for the character table**: second (column) orthogonality gives
$Y_{k, G} \cdot X_{k, G} = I_{\mathrm{Cl}(G)}$. -/
theorem characterTableInv_mul_characterTable [DecidableEq (ConjClasses G)] :
    characterTableInv k G * characterTable k G = 1 := by
  ext C D
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [characterTableInv_apply, mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  by_cases hCD : C = D
  · subst hCD
    have hcard : (Nat.card C.carrier : k) = (Nat.card (C⁻¹).carrier : k) := by
      rw [ConjClasses.card_carrier_inv]
    have hcol := card_carrier_mul_sum_characterTable_mul_characterTable_inv (k := k) C⁻¹
    rw [inv_inv] at hcol
    rw [hcard, hcol, inv_mul_cancel₀ (Invertible.ne_zero (Nat.card G : k)), ite_eq_left rfl]
  · rw [ite_eq_right hCD]
    have hne : C⁻¹ ≠ D⁻¹ := fun h ↦ hCD (inv_injective h)
    have hcol := sum_characterTable_mul_characterTable_inv_of_ne (k := k) hne
    rw [inv_inv] at hcol
    rw [hcol, mul_zero, mul_zero]

/-- For any enumeration $e : \mathrm{Fin}\, |\mathrm{Cl}(G)| \xrightarrow{\sim} \mathrm{Cl}(G)$ of
conjugacy classes, the determinant of the square character table $X_{k, G}^{(e)}$ is a unit in
$k$. -/
theorem isUnit_det_characterTable_submatrix (e : Fin (Nat.card (ConjClasses G)) ≃ ConjClasses G) :
    IsUnit (((characterTable k G).submatrix id e).det) := by
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  have hmul : (characterTable k G).submatrix id e * (characterTableInv k G).submatrix e id = 1 := by
    rw [Matrix.submatrix_mul_equiv, characterTable_mul_characterTableInv]
    rfl
  exact Matrix.isUnit_det_of_right_inverse hmul

/-- For any enumeration $e : \mathrm{Fin}\, |\mathrm{Cl}(G)| \xrightarrow{\sim} \mathrm{Cl}(G)$ of
conjugacy classes, the square character table $X_{k, G}^{(e)}$ is a unit in the matrix ring
$\mathrm{Mat}_{r \times r}(k)$. -/
theorem isUnit_characterTable_submatrix (e : Fin (Nat.card (ConjClasses G)) ≃ ConjClasses G) :
    IsUnit ((characterTable k G).submatrix id e) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_characterTable_submatrix k G e)

/-- For any enumeration $e : \mathrm{Fin}\, |\mathrm{Cl}(G)| \xrightarrow{\sim} \mathrm{Cl}(G)$ of
conjugacy classes, the determinant of the square character table $X_{k, G}^{(e)}$ is nonzero. -/
theorem det_characterTable_submatrix_ne_zero
    (e : Fin (Nat.card (ConjClasses G)) ≃ ConjClasses G) :
    ((characterTable k G).submatrix id e).det ≠ 0 :=
  (isUnit_det_characterTable_submatrix k G e).ne_zero

/-- **Signed determinant-square formula for the character table**: for any column enumeration
$e : \mathrm{Fin}\, |\mathrm{Cl}(G)| \xrightarrow{\sim} \mathrm{Cl}(G)$, the square of
$\det(X_{k, G}^{(e)})$ equals $(-1)^{s(G)} \prod_{C \in \mathrm{Cl}(G)} (|G| / |C|)$ in $k$. -/
theorem det_characterTable_submatrix_sq [Fintype (ConjClasses G)]
    (e : Fin (Nat.card (ConjClasses G)) ≃ ConjClasses G) :
    (((characterTable k G).submatrix id e).det) ^ 2 =
      (-1 : k) ^ nonRealClassPairs G *
        ∏ C : ConjClasses G, ((Nat.card G : k) / (Nat.card C.carrier : k)) := by
  classical
  set X := (characterTable k G).submatrix id e
  set Y := (characterTableInv k G).submatrix e id
  have hXY : X * Y = 1 := by
    rw [Matrix.submatrix_mul_equiv, characterTable_mul_characterTableInv]
    rfl
  let τ : Equiv.Perm (Fin (Nat.card (ConjClasses G))) :=
    (e.trans (Equiv.inv (ConjClasses G))).trans e.symm
  have hY : Y = Matrix.of fun i j ↦
      ((Nat.card (e i).carrier : k) / (Nat.card G : k)) * (Xᵀ.submatrix τ id) i j := by
    ext i j
    simp only [Y, X, τ, Matrix.submatrix_apply, id_eq, characterTableInv_apply, Matrix.of_apply,
      Matrix.transpose_apply, Equiv.trans_apply, Equiv.inv_apply, Equiv.apply_symm_apply,
      div_eq_mul_inv]
    ring
  have hdetY : Y.det =
      (∏ i : Fin (Nat.card (ConjClasses G)), ((Nat.card (e i).carrier : k) / (Nat.card G : k))) *
        ((-1 : k) ^ nonRealClassPairs G * X.det) := by
    rw [hY, Matrix.det_mul_column, Matrix.det_permute, Matrix.det_transpose]
    congr 1
    have hsign : Equiv.Perm.sign τ = (-1) ^ nonRealClassPairs G := by
      rw [Equiv.Perm.sign_trans_trans_symm, sign_inv_conjClasses]
    rw [hsign]
    push_cast
    rfl
  have hprod_e :
      (∏ i : Fin (Nat.card (ConjClasses G)), ((Nat.card (e i).carrier : k) / (Nat.card G : k))) =
        ∏ C : ConjClasses G, ((Nat.card C.carrier : k) / (Nat.card G : k)) :=
    Equiv.prod_comp e fun C ↦ (Nat.card C.carrier : k) / (Nat.card G : k)
  have hdet1 : X.det * Y.det = 1 := by
    rw [← Matrix.det_mul, hXY, Matrix.det_one]
  rw [hdetY, hprod_e] at hdet1
  have hG : (Nat.card G : k) ≠ 0 := Invertible.ne_zero _
  have hprod_inv :
      (∏ C : ConjClasses G, ((Nat.card C.carrier : k) / (Nat.card G : k))) *
        (∏ C : ConjClasses G, ((Nat.card G : k) / (Nat.card C.carrier : k))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun C _ ↦ ?_
    have hC : (Nat.card C.carrier : k) ≠ 0 := ConjClasses.card_carrier_cast_ne_zero C hG
    field_simp
  have hsign_sq : ((-1 : k) ^ nonRealClassPairs G) * ((-1 : k) ^ nonRealClassPairs G) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hstep :
      (X.det * ((∏ C : ConjClasses G, ((Nat.card C.carrier : k) / (Nat.card G : k))) *
        ((-1 : k) ^ nonRealClassPairs G * X.det))) *
      ((-1 : k) ^ nonRealClassPairs G *
        ∏ C : ConjClasses G, ((Nat.card G : k) / (Nat.card C.carrier : k))) =
      X.det ^ 2 *
        (((∏ C : ConjClasses G, ((Nat.card C.carrier : k) / (Nat.card G : k))) *
          (∏ C : ConjClasses G, ((Nat.card G : k) / (Nat.card C.carrier : k)))) *
        (((-1 : k) ^ nonRealClassPairs G) * ((-1 : k) ^ nonRealClassPairs G))) := by ring
  rw [hdet1, one_mul, hprod_inv, hsign_sq, mul_one, mul_one] at hstep
  exact hstep.symm

/-- **Division-free signed determinant-square formula**: because every conjugacy-class size $|C|$
divides $|G|$ with exact quotient $|C_G(g_C)|$, the squared determinant of $X_{k, G}^{(e)}$ equals
$(-1)^{s(G)} \prod_{C \in \mathrm{Cl}(G)} (|G| / |C|)_{\mathbb{N}}$ cast into $k$. -/
theorem det_characterTable_submatrix_sq_eq_nat_div [Fintype (ConjClasses G)]
    (e : Fin (Nat.card (ConjClasses G)) ≃ ConjClasses G) :
    (((characterTable k G).submatrix id e).det) ^ 2 =
      (-1 : k) ^ nonRealClassPairs G *
        ∏ C : ConjClasses G, ((Nat.card G / Nat.card C.carrier : ℕ) : k) := by
  rw [det_characterTable_submatrix_sq k G e]
  congr 1
  refine Finset.prod_congr rfl fun C _ ↦ ?_
  exact (Nat.cast_div (ConjClasses.card_carrier_dvd_card C)
    (ConjClasses.card_carrier_cast_ne_zero C (Invertible.ne_zero (Nat.card G : k)))).symm

/-- The square of $\det(X_{k, G}^{(e)})$ is independent of the chosen enumeration
$e : \mathrm{Fin}\, |\mathrm{Cl}(G)| \xrightarrow{\sim} \mathrm{Cl}(G)$ of conjugacy classes. -/
theorem det_characterTable_submatrix_sq_eq
    (e₁ e₂ : Fin (Nat.card (ConjClasses G)) ≃ ConjClasses G) :
    (((characterTable k G).submatrix id e₁).det) ^ 2 =
      (((characterTable k G).submatrix id e₂).det) ^ 2 := by
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  rw [det_characterTable_submatrix_sq k G e₁, det_characterTable_submatrix_sq k G e₂]

/-- The square of $\det(X_{k, G}^{(e)})$ lies in the prime subring $\mathbb{Z} \cdot 1_k \subseteq
k$. -/
theorem exists_intCast_eq_det_characterTable_submatrix_sq
    (e : Fin (Nat.card (ConjClasses G)) ≃ ConjClasses G) :
    ∃ z : ℤ, (z : k) = (((characterTable k G).submatrix id e).det) ^ 2 := by
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  refine ⟨(-1 : ℤ) ^ nonRealClassPairs G *
    ∏ C : ConjClasses G, ((Nat.card G / Nat.card C.carrier : ℕ) : ℤ), ?_⟩
  rw [det_characterTable_submatrix_sq_eq_nat_div k G e]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_prod,
    Int.cast_natCast]

end DeterminantSquare

/-! ### Derived-subgroup conjugacy-class bound and Gustafson's $5/8$ theorem -/

section Gustafson

/-- Bijection count identifying the number of degree-one complex irreducible characters of a finite
group with the cardinality of its multiplicative complex character group. -/
private lemma card_characterDegree_eq_one_eq_card_hom (G' : Type v) [Group G'] [Finite G'] :
    Nat.card {i : Fin (Nat.card (ConjClasses G')) // characterDegree ℂ (G := G') i = 1} =
      Nat.card (G' →* ℂˣ) := by
  have hmem_lin (χ : G' →* ℂˣ) :
      (Representation.ofLinearCharacter χ).character ∈ irreducibleCharacters ℂ G' :=
    character_mem_irreducibleCharacters (Representation.ofLinearCharacter χ)
  let Φ (χ : G' →* ℂˣ) : Fin (Nat.card (ConjClasses G')) :=
    (finEquivIrreducibleCharacters ℂ G').symm ⟨_, hmem_lin χ⟩
  have hΦ_char (χ : G' →* ℂˣ) :
      irreducibleCharacter ℂ (Φ χ) = (Representation.ofLinearCharacter χ).character := by
    rw [← coe_finEquivIrreducibleCharacters_apply]
    exact congrArg Subtype.val ((finEquivIrreducibleCharacters ℂ G').apply_symm_apply _)
  have hΦ_deg (χ : G' →* ℂˣ) : characterDegree ℂ (Φ χ) = 1 := by
    have h1 := congrFun (hΦ_char χ) 1
    rw [irreducibleCharacter_one, Representation.char_ofLinearCharacter, map_one, Units.val_one,
      ← Nat.cast_one] at h1
    exact Nat.cast_injective h1
  refine (Nat.card_congr (Equiv.ofBijective (fun χ ↦ ⟨Φ χ, hΦ_deg χ⟩) ⟨?_, ?_⟩)).symm
  · intro χ ψ heq
    have hΦeq : Φ χ = Φ ψ := congrArg Subtype.val heq
    have hchar : (Representation.ofLinearCharacter χ).character =
        (Representation.ofLinearCharacter ψ).character := by
      rw [← hΦ_char χ, ← hΦ_char ψ, hΦeq]
    ext g
    simpa [Representation.char_ofLinearCharacter] using congrFun hchar g
  · rintro ⟨i, hi⟩
    let ρ := irreducibleRepresentation ℂ (G := G') i
    let i₀ : Fin (characterDegree ℂ (G := G') i) := ⟨0, by omega⟩
    let v₀ : Fin (characterDegree ℂ (G := G') i) → ℂ := fun _ ↦ 1
    have hv_eq (v : Fin (characterDegree ℂ (G := G') i) → ℂ) : v = v i₀ • v₀ := by
      ext ⟨l, hl⟩
      have hl0 : l = 0 := by omega
      subst hl0
      simp [i₀, v₀]
    have hc (g : G') (v : Fin (characterDegree ℂ (G := G') i) → ℂ) :
        ρ g v = (ρ g v₀ i₀) • v := by
      conv_lhs => rw [hv_eq v]
      rw [map_smul]
      ext ⟨m, hm⟩
      have hm0 : m = 0 := by omega
      subst hm0
      simp [i₀, mul_comm]
    let χ₀ : G' →* ℂ :=
      { toFun g := ρ g v₀ i₀
        map_one' := by simp [v₀]
        map_mul' g h := by
          rw [map_mul, mul_apply_eq_comp, hc h v₀, map_smul, hc g v₀]
          simp [v₀, mul_comm] }
    let χ : G' →* ℂˣ := χ₀.toHomUnits
    refine ⟨χ, Subtype.ext (irreducibleCharacter_injective ℂ ?_)⟩
    rw [hΦ_char χ, ← character_irreducibleRepresentation ℂ i]
    ext g
    rw [Representation.char_ofLinearCharacter]
    set c : ℂ := ρ g v₀ i₀
    have hρg : ρ g = c • (1 : Module.End ℂ (Fin (characterDegree ℂ (G := G') i) → ℂ)) :=
      LinearMap.ext (hc g)
    have hval : (χ g : ℂ) = c := by simp [χ, χ₀, c]
    have hfin : Module.finrank ℂ (Fin (characterDegree ℂ (G := G') i) → ℂ) = 1 := by
      simp [hi]
    have htr : LinearMap.trace ℂ (Fin (characterDegree ℂ (G := G') i) → ℂ) (ρ g) = c := by
      rw [hρg, map_smul, LinearMap.trace_one, hfin, Nat.cast_one, smul_eq_mul, mul_one]
    rw [hval, Representation.character, htr]

/-- The number of degree-one rows of the complex character table of a finite group $G$ equals the
index $[G : [G, G]]$ of its commutator subgroup. -/
private lemma card_characterDegree_eq_one_eq_index_commutator (G : Type v) [Group G] [Finite G] :
    Nat.card {i : Fin (Nat.card (ConjClasses G)) // characterDegree ℂ (G := G) i = 1} =
      (commutator G).index := by
  have hab_deg : ∀ i : Fin (Nat.card (ConjClasses (Group.Abelianization G))),
      characterDegree ℂ (G := Group.Abelianization G) i = 1 := by
    intro i
    let ρ := irreducibleRepresentation ℂ (G := Group.Abelianization G) i
    have hρ : ρ.IsIrreducible := inferInstance
    obtain ⟨v, hv⟩ :
        ∃ v : Fin (characterDegree ℂ (G := Group.Abelianization G) i) → ℂ, v ≠ 0 :=
      @exists_ne _ hρ.nontrivial 0
    have hscalar : ∀ g : Group.Abelianization G, ∃ c : ℂ, ∀ w, ρ g w = c • w := fun g ↦
      Representation.IsIrreducible.exists_forall_apply_eq_smul (ρ := ρ) (ρ g) fun h w ↦ by
        rw [← mul_apply_eq_comp, ← map_mul, mul_comm g h, map_mul, mul_apply_eq_comp]
    choose c hc using hscalar
    let line : Subrepresentation ρ :=
      { toSubmodule := ℂ ∙ v
        apply_mem_toSubmodule g w hw := by
          obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
          rw [map_smul, hc g v, smul_smul]
          exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v) }
    have htop : line = ⊤ :=
      (IsSimpleOrder.eq_bot_or_eq_top line).resolve_left fun hbot ↦ hv <| by
      have hmem : v ∈ line.toSubmodule := Submodule.mem_span_singleton_self v
      rw [hbot] at hmem
      exact hmem
    have hfin :
        Module.finrank ℂ (Fin (characterDegree ℂ (G := Group.Abelianization G) i) → ℂ) = 1 :=
      (finrank_eq_one_iff_of_ne_zero v hv).mpr (congrArg Subrepresentation.toSubmodule htop)
    simpa using hfin
  have hab_card :
      Nat.card {i : Fin (Nat.card (ConjClasses (Group.Abelianization G))) //
        characterDegree ℂ (G :=
          Group.Abelianization G) i = 1} = Nat.card (Group.Abelianization G) := by
    have hequiv : {i : Fin (Nat.card (ConjClasses (Group.Abelianization G))) //
        characterDegree ℂ (G := Group.Abelianization G) i = 1} ≃
        Fin (Nat.card (ConjClasses (Group.Abelianization G))) :=
      Equiv.subtypeUnivEquiv hab_deg
    rw [Nat.card_congr hequiv, Nat.card_fin]
    have hsq := sum_characterDegree_sq_eq_card (k := ℂ) (G := Group.Abelianization G)
    simp only [hab_deg, one_pow, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one] at hsq
    exact hsq
  rw [card_characterDegree_eq_one_eq_card_hom G, Nat.card_congr Group.Abelianization.lift,
    ← card_characterDegree_eq_one_eq_card_hom (Group.Abelianization G), hab_card]
  rfl

/-- Partition of the complex character-degree square sum across degree-one rows and rows of degree
at least two, together with the index count of the degree-one rows and the lower bound $4 \le d_i^2$
on the complement. -/
private lemma characterDegree_sq_partition {G : Type v} [Group G] [Finite G]
    (S₂ : Finset (Fin (Nat.card (ConjClasses G))))
    (hS₂ : S₂ = Finset.univ.filter
      fun i : Fin (Nat.card (ConjClasses G)) ↦ characterDegree ℂ (G := G) i ≠ 1) :
    (commutator G).index + S₂.card = Nat.card (ConjClasses G) ∧
      (commutator G).index + ∑ i ∈ S₂, characterDegree ℂ (G := G) i ^ 2 = Nat.card G ∧
      ∀ i ∈ S₂, 4 ≤ characterDegree ℂ (G := G) i ^ 2 := by
  classical
  let S₁ := Finset.univ.filter
    fun i : Fin (Nat.card (ConjClasses G)) ↦ characterDegree ℂ (G := G) i = 1
  have hS₁ : S₁.card = (commutator G).index := by
    rw [← card_characterDegree_eq_one_eq_index_commutator G,
      Nat.card_eq_fintype_card (α := {i : Fin (Nat.card (ConjClasses G)) //
        characterDegree ℂ (G := G) i = 1}),
      Fintype.card_subtype]
  have hpart : S₁.card + S₂.card = Nat.card (ConjClasses G) := by
    rw [hS₂]
    simpa [S₁] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (Nat.card (ConjClasses G)))))
      (fun i ↦ characterDegree ℂ (G := G) i = 1)
  have hsq : ∑ i : Fin (Nat.card (ConjClasses G)),
      characterDegree ℂ (G := G) i ^ 2 = Nat.card G :=
    sum_characterDegree_sq_eq_card ℂ
  have hsplit : ∑ i : Fin (Nat.card (ConjClasses G)), characterDegree ℂ (G := G) i ^ 2 =
      ∑ i ∈ S₁, characterDegree ℂ (G := G) i ^ 2 +
        ∑ i ∈ S₂, characterDegree ℂ (G := G) i ^ 2 := by
    rw [hS₂]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin (Nat.card (ConjClasses G)) ↦ characterDegree ℂ (G := G) i = 1) _).symm
  have hsum₁ : ∑ i ∈ S₁, characterDegree ℂ (G := G) i ^ 2 = S₁.card := by
    have hcongr : ∑ i ∈ S₁, characterDegree ℂ (G := G) i ^ 2 = ∑ _i ∈ S₁, 1 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.mp hi).2, one_pow]
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one]
  refine ⟨by rw [← hS₁, hpart], ?_, fun i hi ↦ ?_⟩
  · rw [← hS₁, ← hsum₁, ← hsplit, hsq]
  · rw [hS₂] at hi
    have hne₁ : characterDegree ℂ (G := G) i ≠ 1 := (Finset.mem_filter.mp hi).2
    have hpos : 0 < characterDegree ℂ (G := G) i := characterDegree_pos ℂ i
    have hge₂ : 2 ≤ characterDegree ℂ (G := G) i := by omega
    nlinarith

/-- **Derived-subgroup conjugacy-class bound**: for every finite group $G$, the number of conjugacy
classes $r = |\mathrm{Cl}(G)|$ satisfies $4 |\mathrm{Cl}(G)| \le |G| + 3 [G : [G, G]]$. -/
theorem four_mul_card_conjClasses_le {G : Type v} [Group G] [Finite G] :
    4 * Nat.card (ConjClasses G) ≤ Nat.card G + 3 * (commutator G).index := by
  classical
  set S₂ := Finset.univ.filter
    fun i : Fin (Nat.card (ConjClasses G)) ↦ characterDegree ℂ (G := G) i ≠ 1 with hS₂
  obtain ⟨hpart, hsplit, hge₄⟩ := characterDegree_sq_partition S₂ hS₂
  have hsum₂ : 4 * S₂.card ≤ ∑ i ∈ S₂, characterDegree ℂ (G := G) i ^ 2 := by
    have hle := Finset.sum_le_sum hge₄
    rw [Finset.sum_const, smul_eq_mul, mul_comm] at hle
    exact hle
  omega

/-- **Equality criterion for the derived-subgroup class bound**: for a finite group $G$, equality
$4 |\mathrm{Cl}(G)| = |G| + 3 [G : [G, G]]$ holds if and only if every irreducible complex character
of $G$ has degree $1$ or $2$. -/
theorem four_mul_card_conjClasses_eq_iff {G : Type v} [Group G] [Finite G] :
    4 * Nat.card (ConjClasses G) = Nat.card G + 3 * (commutator G).index ↔
      ∀ i : Fin (Nat.card (ConjClasses G)),
        characterDegree ℂ (G := G) i = 1 ∨ characterDegree ℂ (G := G) i = 2 := by
  classical
  set S₂ := Finset.univ.filter
    fun i : Fin (Nat.card (ConjClasses G)) ↦ characterDegree ℂ (G := G) i ≠ 1 with hS₂
  obtain ⟨hpart, hsplit, hge₄⟩ := characterDegree_sq_partition S₂ hS₂
  constructor
  · intro heq i
    by_cases hi₁ : characterDegree ℂ (G := G) i = 1
    · exact Or.inl hi₁
    · right
      have hiS₂ : i ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi₁⟩
      have hsum₂_eq :
          ∑ j ∈ S₂, characterDegree ℂ (G := G) j ^ 2 = ∑ _j ∈ S₂, 4 := by
        rw [Finset.sum_const, smul_eq_mul]
        omega
      have hall_eq := (Finset.sum_eq_sum_iff_of_le hge₄).mp hsum₂_eq.symm i hiS₂
      nlinarith [characterDegree_pos ℂ i]
  · intro hall
    have hsum₂_eq : ∑ j ∈ S₂, characterDegree ℂ (G := G) j ^ 2 = 4 * S₂.card := by
      have hcongr : ∑ j ∈ S₂, characterDegree ℂ (G := G) j ^ 2 = ∑ _j ∈ S₂, 4 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj₂ : characterDegree ℂ (G := G) j = 2 :=
          (hall j).resolve_left (Finset.mem_filter.mp hj).2
        rw [hj₂]
        norm_num
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
    omega

/-- **Derived-subgroup upper bound on the commuting probability**: for every finite group $G$,
$\mathrm{Pr}_{\mathrm{comm}}(G) \le \frac{1}{4}(1 + 3 / |[G, G]|)$. -/
theorem commProb_le_one_fourth_mul_one_add_three_div (G : Type v) [Group G] [Finite G] :
    commProb G ≤ (1 / 4 : ℚ) * (1 + 3 / (Nat.card (commutator G) : ℚ)) := by
  have hG_pos : (0 : ℚ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
  have hC_pos : (0 : ℚ) < Nat.card (commutator G) := Nat.cast_pos.mpr Nat.card_pos
  have hidx :
      ((commutator G).index : ℚ) * (Nat.card (commutator G) : ℚ) = (Nat.card G : ℚ) := by
    exact_mod_cast Subgroup.index_mul_card (commutator G)
  have h4q : 4 * (Nat.card (ConjClasses G) : ℚ) ≤
      (Nat.card G : ℚ) + 3 * ((commutator G).index : ℚ) := by
    exact_mod_cast four_mul_card_conjClasses_le (G := G)
  rw [commProb_def']
  have hgoal : (Nat.card (ConjClasses G) : ℚ) / (Nat.card G : ℚ) ≤
      ((Nat.card G : ℚ) + 3 * ((commutator G).index : ℚ)) / (4 * (Nat.card G : ℚ)) := by
    rw [div_le_div_iff₀ hG_pos (by positivity)]
    nlinarith
  refine hgoal.trans_eq ?_
  have hdiv : ((commutator G).index : ℚ) / (Nat.card G : ℚ) =
      1 / (Nat.card (commutator G) : ℚ) := by
    rw [div_eq_div_iff hG_pos.ne' hC_pos.ne', one_mul, hidx]
  calc
    ((Nat.card G : ℚ) + 3 * ((commutator G).index : ℚ)) / (4 * (Nat.card G : ℚ))
      = (1 / 4 : ℚ) * ((Nat.card G : ℚ) / (Nat.card G : ℚ) +
          3 * (((commutator G).index : ℚ) / (Nat.card G : ℚ))) := by ring
    _ = (1 / 4 : ℚ) * (1 + 3 / (Nat.card (commutator G) : ℚ)) := by
      rw [div_self hG_pos.ne', hdiv]
      ring

/-- **Gustafson's class-number inequality**: for every finite non-abelian group $G$,
$8 |\mathrm{Cl}(G)| \le 5 |G|$. -/
theorem eight_mul_card_conjClasses_le_five_mul_card {G : Type v} [Group G] [Finite G]
    (hnc : ¬ IsMulCommutative G) :
    8 * Nat.card (ConjClasses G) ≤ 5 * Nat.card G := by
  have hne_bot : commutator G ≠ ⊥ := by
    intro hbot
    apply hnc
    have htop : Subgroup.center G = ⊤ :=
      top_unique ((Subgroup.commutator_top_left_eq_bot_iff_le_center (H := (⊤ : Subgroup G))).mp
        hbot)
    refine ⟨⟨fun a b ↦ ?_⟩⟩
    have ha : a ∈ Subgroup.center G := by rw [htop]; trivial
    exact (Subgroup.mem_center_iff.mp ha b).symm
  have hgt₁ : 1 < Nat.card (commutator G) := by
    by_contra hle₁
    have hpos : 0 < Nat.card (commutator G) := Nat.card_pos
    have heq₁ : Nat.card (commutator G) = 1 := by omega
    exact hne_bot (Subgroup.card_eq_one.mp heq₁)
  have hmul := Subgroup.index_mul_card (commutator G)
  have h2idx : 2 * (commutator G).index ≤ Nat.card G := by
    calc 2 * (commutator G).index = (commutator G).index * 2 := mul_comm _ _
      _ ≤ (commutator G).index * Nat.card (commutator G) := Nat.mul_le_mul_left _ hgt₁
      _ = Nat.card G := hmul
  have h4 := four_mul_card_conjClasses_le (G := G)
  omega

/-- Any group $G$ whose center $Z(G)$ has index $4$ is non-abelian. -/
theorem not_isMulCommutative_of_center_index_eq_four {G : Type v} [Group G]
    (hZ : (Subgroup.center G).index = 4) :
    ¬ IsMulCommutative G := by
  intro hcomm
  have htop : Subgroup.center G = ⊤ := by
    ext g
    simp [Subgroup.mem_center_iff, mul_comm']
  rw [htop, Subgroup.index_top] at hZ
  omega

end Gustafson

/-! ### Non-vacuity and concrete separation witnesses -/

section Witnesses

/-- The cyclic group $\mathrm{Multiplicative}(\mathbb{Z}/3\mathbb{Z})$ of order $3$ has exactly one
unordered pair of mutually inverse non-real conjugacy classes ($s = 1$). -/
theorem nonRealClassPairs_multiplicative_zmod_three :
    nonRealClassPairs (Multiplicative (ZMod 3)) = 1 := by
  have heq : nonRealClassCount (Multiplicative (ZMod 3)) =
      Nat.card {g : Multiplicative (ZMod 3) // g⁻¹ ≠ g} := by
    rw [nonRealClassCount_def]
    refine (Nat.card_congr (ConjClasses.mkEquiv.subtypeEquiv fun g ↦ ?_)).symm
    have hmk : (ConjClasses.mkEquiv g)⁻¹ = ConjClasses.mkEquiv g⁻¹ := by
      change (ConjClasses.mk g)⁻¹ = ConjClasses.mk g⁻¹
      exact ConjClasses.inv_mk g
    rw [hmk, ne_eq, ne_eq, ConjClasses.mkEquiv.injective.eq_iff]
  rw [nonRealClassPairs_def, heq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

/-- Active negative determinant-square witness: for every column enumeration $e$ of the conjugacy
classes of $\mathrm{Multiplicative}(\mathbb{Z}/3\mathbb{Z})$, the squared determinant of its complex
character table equals $-27$. -/
theorem det_characterTable_multiplicative_zmod_three_sq
    (e : Fin (Nat.card (ConjClasses (Multiplicative (ZMod 3)))) ≃
      ConjClasses (Multiplicative (ZMod 3))) :
    (((characterTable ℂ (Multiplicative (ZMod 3))).submatrix id e).det) ^ 2 = -27 := by
  rw [det_characterTable_submatrix_sq ℂ (Multiplicative (ZMod 3)) e,
    nonRealClassPairs_multiplicative_zmod_three]
  have hcardG : Nat.card (Multiplicative (ZMod 3)) = 3 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have hcarrier : ∀ C : ConjClasses (Multiplicative (ZMod 3)), Nat.card C.carrier = 1 := by
    intro C
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
    rw [Nat.card_coe_set_eq]
    exact ConjClasses.ncard_carrier_mk_of_mem_center
      (Submonoid.mem_center_iff.mpr fun x ↦ mul_comm x g)
  have hprod : ∏ C : ConjClasses (Multiplicative (ZMod 3)),
      ((Nat.card (Multiplicative (ZMod 3)) : ℂ) / (Nat.card C.carrier : ℂ)) =
      ∏ _C : ConjClasses (Multiplicative (ZMod 3)), (3 : ℂ) := by
    refine Finset.prod_congr rfl fun C _ ↦ ?_
    rw [hcardG, hcarrier C]
    norm_num
  have hcardCl : Fintype.card (ConjClasses (Multiplicative (ZMod 3))) = 3 := by
    rw [← Fintype.card_congr ConjClasses.mkEquiv]
    decide
  rw [hprod, Finset.prod_const, Finset.card_univ, hcardCl]
  norm_num

/-- Contrast witness for `TauCeti.nonRealClassPairs`: every conjugacy class of $D_3$ is real, so
$D_3$ has $0$ non-real class pairs. -/
theorem nonRealClassPairs_dihedral_three :
    nonRealClassPairs (DihedralGroup 3) = 0 := by
  have hall : ∀ C : ConjClasses (DihedralGroup 3), C⁻¹ = C := by
    intro C
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
    rw [ConjClasses.inv_mk, ConjClasses.mk_eq_mk_iff_isConj]
    rcases g with i | i
    · exact isConj_iff.mpr ⟨DihedralGroup.sr 0, by simp⟩
    · exact IsConj.refl _
  have hempty : IsEmpty {C : ConjClasses (DihedralGroup 3) // C⁻¹ ≠ C} :=
    ⟨fun ⟨C, hC⟩ ↦ hC (hall C)⟩
  simp [nonRealClassPairs_def, nonRealClassCount_def]

/-- Strict-inequality witness for Gustafson's bound: the non-abelian dihedral group $D_3$ of order
$6$ has commuting probability $1 / 2 < 5 / 8$. -/
theorem commProb_dihedral_three : commProb (DihedralGroup 3) = 1 / 2 := by
  rw [DihedralGroup.commProb_odd (by decide)]
  norm_num

end Witnesses

end TauCeti
