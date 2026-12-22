module

public import Mathlib.LinearAlgebra.SymplecticGroup

import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Symplectic Shears and Alternating Normal Forms

Over a commutative ring $R$ and a finite index type $l$, the upper and lower symplectic shears
$
u(B) = \begin{pmatrix} 1 & B \\ 0 & 1 \end{pmatrix}, \qquad
l(C) = \begin{pmatrix} 1 & 0 \\ C & 1 \end{pmatrix}
$
with symmetric blocks $B^T = B$ and $C^T = C$ form the two abelian unipotent radical subgroups
associated with the standard Lagrangian splitting $R^l \oplus R^l$. Because $u(B_1) u(B_2) =
u(B_1 + B_2)$ and $l(C_1) l(C_2) = l(C_1 + C_2)$, every word in symplectic shears collapses to an
alternating product of upper and lower shears without increasing word length.

This module develops the algebraic API and block-multiplication identities for upper and lower
symplectic shears, the symplectic shear predicate `Matrix.IsSymplecticShear`, bounded-length shear
factorizations `Matrix.HasSymplecticShearFactorization`, the guarded shear word length
`Matrix.symplecticShearLength`, and the alternating normal form for words of length $k \ge 1$
(with explicit unpackings at $k = 2, 3, 4, 5$). Short-word characterizations and obstructions at
lengths $2$, $3$, and $4$ are proved in
`PaperLib.Algebra.OptimalFactorizationsSymplectic.ShearObstruction`.

## Main declarations

- `Matrix.upperSymplecticShear`, `Matrix.lowerSymplecticShear`: upper and lower block-unitriangular
  shear matrices $\mathrm{fromBlocks}\, 1\, B\, 0\, 1$ and $\mathrm{fromBlocks}\, 1\, 0\, C\, 1$,
  together with left/right block-multiplication formulas
  `Matrix.upperSymplecticShear_mul_eq_fromBlocks`, `Matrix.mul_upperSymplecticShear_eq_fromBlocks`,
  `Matrix.lowerSymplecticShear_mul_eq_fromBlocks`, and
  `Matrix.mul_lowerSymplecticShear_eq_fromBlocks`.
- `Matrix.IsSymplecticShear`: predicate characterizing upper and lower symplectic shears with
  symmetric off-diagonal block, with symplectic group membership, transpose/conjugation/inverse
  closure, and `[Nontrivial]` separation witnesses.
- `Matrix.HasSymplecticShearFactorization`, `Matrix.symplecticShearLength`: bounded-length shear
  factorizations and minimum shear word length in $\mathbb{N}$.
- `Matrix.alternatingUpperShearWord`, `Matrix.alternatingLowerShearWord`,
  `Matrix.hasSymplecticShearFactorization_iff_alternating`: alternating shear words and normal-form
  equivalence for $k \ge 1$, unpacked at $k = 2, 3, 4, 5$.

## References

* Yongsheng Chen, Wei Guo, Qi Tang, Xinghui Zhong, *Reduced-order modeling of Hamiltonian
  dynamics based on symplectic neural networks*, arXiv:2508.11911 (2025) (source licensed under
  CC BY 4.0).
-/

public section

namespace Matrix

section ZeroOne

variable {l R : Type*} [DecidableEq l] [Zero R] [One R]

/-- The upper block-unitriangular shear matrix $\mathrm{fromBlocks}\, 1\, B\, 0\, 1$ on $l \oplus l$
associated with a square matrix $B : \mathrm{Matrix}\, l\, l\, R$. -/
def upperSymplecticShear (B : Matrix l l R) : Matrix (l ⊕ l) (l ⊕ l) R := fromBlocks 1 B 0 1

/-- The lower block-unitriangular shear matrix $\mathrm{fromBlocks}\, 1\, 0\, C\, 1$ on $l \oplus l$
associated with a square matrix $C : \mathrm{Matrix}\, l\, l\, R$. -/
def lowerSymplecticShear (C : Matrix l l R) : Matrix (l ⊕ l) (l ⊕ l) R := fromBlocks 1 0 C 1

/-- Definitional expansion of `Matrix.upperSymplecticShear` via `Matrix.fromBlocks`. -/
lemma upperSymplecticShear_def (B : Matrix l l R) :
    upperSymplecticShear B = fromBlocks 1 B 0 1 := by rfl

/-- Definitional expansion of `Matrix.lowerSymplecticShear` via `Matrix.fromBlocks`. -/
lemma lowerSymplecticShear_def (C : Matrix l l R) :
    lowerSymplecticShear C = fromBlocks 1 0 C 1 := by rfl

/-- The upper-left block of `Matrix.upperSymplecticShear B` is $1$. -/
@[simp, grind =]
lemma toBlocks₁₁_upperSymplecticShear (B : Matrix l l R) :
    (upperSymplecticShear B).toBlocks₁₁ = 1 := by rfl

/-- The upper-right block of `Matrix.upperSymplecticShear B` is $B$. -/
@[simp, grind =]
lemma toBlocks₁₂_upperSymplecticShear (B : Matrix l l R) :
    (upperSymplecticShear B).toBlocks₁₂ = B := by rfl

/-- The lower-left block of `Matrix.upperSymplecticShear B` is $0$. -/
@[simp, grind =]
lemma toBlocks₂₁_upperSymplecticShear (B : Matrix l l R) :
    (upperSymplecticShear B).toBlocks₂₁ = 0 := by rfl

/-- The lower-right block of `Matrix.upperSymplecticShear B` is $1$. -/
@[simp, grind =]
lemma toBlocks₂₂_upperSymplecticShear (B : Matrix l l R) :
    (upperSymplecticShear B).toBlocks₂₂ = 1 := by rfl

/-- The upper-left block of `Matrix.lowerSymplecticShear C` is $1$. -/
@[simp, grind =]
lemma toBlocks₁₁_lowerSymplecticShear (C : Matrix l l R) :
    (lowerSymplecticShear C).toBlocks₁₁ = 1 := by rfl

/-- The upper-right block of `Matrix.lowerSymplecticShear C` is $0$. -/
@[simp, grind =]
lemma toBlocks₁₂_lowerSymplecticShear (C : Matrix l l R) :
    (lowerSymplecticShear C).toBlocks₁₂ = 0 := by rfl

/-- The lower-left block of `Matrix.lowerSymplecticShear C` is $C$. -/
@[simp, grind =]
lemma toBlocks₂₁_lowerSymplecticShear (C : Matrix l l R) :
    (lowerSymplecticShear C).toBlocks₂₁ = C := by rfl

/-- The lower-right block of `Matrix.lowerSymplecticShear C` is $1$. -/
@[simp, grind =]
lemma toBlocks₂₂_lowerSymplecticShear (C : Matrix l l R) :
    (lowerSymplecticShear C).toBlocks₂₂ = 1 := by rfl

/-- The upper shear with zero off-diagonal block is the identity matrix on $l \oplus l$. -/
@[simp]
lemma upperSymplecticShear_zero : upperSymplecticShear (0 : Matrix l l R) = 1 := by
  simp [upperSymplecticShear, fromBlocks_one]

/-- The lower shear with zero off-diagonal block is the identity matrix on $l \oplus l$. -/
@[simp]
lemma lowerSymplecticShear_zero : lowerSymplecticShear (0 : Matrix l l R) = 1 := by
  simp [lowerSymplecticShear, fromBlocks_one]

/-- Transposing an upper shear produces the lower shear with transposed block. -/
@[simp]
lemma transpose_upperSymplecticShear (B : Matrix l l R) :
    (upperSymplecticShear B)ᵀ = lowerSymplecticShear Bᵀ := by
  simp [upperSymplecticShear, lowerSymplecticShear, fromBlocks_transpose]

/-- Transposing a lower shear produces the upper shear with transposed block. -/
@[simp]
lemma transpose_lowerSymplecticShear (C : Matrix l l R) :
    (lowerSymplecticShear C)ᵀ = upperSymplecticShear Cᵀ := by
  simp [upperSymplecticShear, lowerSymplecticShear, fromBlocks_transpose]

/-- Two upper shears agree if and only if their off-diagonal blocks agree. -/
@[simp]
lemma upperSymplecticShear_inj {B₁ B₂ : Matrix l l R} :
    upperSymplecticShear B₁ = upperSymplecticShear B₂ ↔ B₁ = B₂ := by simp [upperSymplecticShear]

/-- Two lower shears agree if and only if their off-diagonal blocks agree. -/
@[simp]
lemma lowerSymplecticShear_inj {C₁ C₂ : Matrix l l R} :
    lowerSymplecticShear C₁ = lowerSymplecticShear C₂ ↔ C₁ = C₂ := by simp [lowerSymplecticShear]

/-- An upper shear equals a lower shear if and only if both off-diagonal blocks vanish. -/
@[simp]
lemma upperSymplecticShear_eq_lowerSymplecticShear_iff {B C : Matrix l l R} :
    upperSymplecticShear B = lowerSymplecticShear C ↔ B = 0 ∧ C = 0 := by
  simp [upperSymplecticShear, lowerSymplecticShear, eq_comm (a := (0 : Matrix l l R))]

/-- A $(l \oplus l) \times (l \oplus l)$ matrix $M$ is a symplectic shear if it is either an upper
shear `Matrix.upperSymplecticShear B` with symmetric $B$ or a lower shear
`Matrix.lowerSymplecticShear C` with symmetric $C$. -/
def IsSymplecticShear (M : Matrix (l ⊕ l) (l ⊕ l) R) : Prop :=
  (∃ B : Matrix l l R, B.IsSymm ∧ M = upperSymplecticShear B) ∨
    (∃ C : Matrix l l R, C.IsSymm ∧ M = lowerSymplecticShear C)

/-- Definitional equality unfolding `Matrix.IsSymplecticShear`. -/
lemma isSymplecticShear_def (M : Matrix (l ⊕ l) (l ⊕ l) R) :
    IsSymplecticShear M =
      ((∃ B : Matrix l l R, B.IsSymm ∧ M = upperSymplecticShear B) ∨
        (∃ C : Matrix l l R, C.IsSymm ∧ M = lowerSymplecticShear C)) := by rfl

/-- Logical characterization of `Matrix.IsSymplecticShear` as a disjunction of symmetric upper and
lower block shears. -/
@[grind =]
lemma isSymplecticShear_iff {M : Matrix (l ⊕ l) (l ⊕ l) R} :
    IsSymplecticShear M ↔
      (∃ B : Matrix l l R, B.IsSymm ∧ M = upperSymplecticShear B) ∨
        (∃ C : Matrix l l R, C.IsSymm ∧ M = lowerSymplecticShear C) := by rfl

/-- Every upper shear with symmetric block $B$ is a symplectic shear. -/
lemma IsSymplecticShear.upper {B : Matrix l l R} (hB : B.IsSymm) :
    IsSymplecticShear (upperSymplecticShear B) := Or.inl ⟨B, hB, rfl⟩

/-- Every lower shear with symmetric block $C$ is a symplectic shear. -/
lemma IsSymplecticShear.lower {C : Matrix l l R} (hC : C.IsSymm) :
    IsSymplecticShear (lowerSymplecticShear C) := Or.inr ⟨C, hC, rfl⟩

/-- The identity matrix on $l \oplus l$ is a symplectic shear. -/
@[simp]
lemma isSymplecticShear_one : IsSymplecticShear (1 : Matrix (l ⊕ l) (l ⊕ l) R) :=
  upperSymplecticShear_zero (l := l) (R := R) ▸ IsSymplecticShear.upper isSymm_zero

/-- The transpose of a symplectic shear is a symplectic shear. -/
lemma IsSymplecticShear.transpose {M : Matrix (l ⊕ l) (l ⊕ l) R} (hM : IsSymplecticShear M) :
    IsSymplecticShear Mᵀ := by
  rcases hM with ⟨B, hB, rfl⟩ | ⟨C, hC, rfl⟩
  · rw [transpose_upperSymplecticShear, hB.eq]; exact IsSymplecticShear.lower hB
  · rw [transpose_lowerSymplecticShear, hC.eq]; exact IsSymplecticShear.upper hC

end ZeroOne

section CommRingNoFintype

variable {l R : Type*} [DecidableEq l] [CommRing R]

/-- When $l$ is nonempty and $R$ is nontrivial, `Matrix.J l R` is not a symplectic shear. -/
lemma not_isSymplecticShear_J [Nonempty l] [Nontrivial R] : ¬ IsSymplecticShear (J l R) := by
  obtain ⟨i⟩ := ‹Nonempty l›
  rintro (⟨B, -, hJ⟩ | ⟨C, -, hJ⟩) <;>
    exact zero_ne_one (α := R)
      (by simpa [J] using congrFun (congrFun (congrArg toBlocks₁₁ hJ) i) i)

end CommRingNoFintype

section FintypeSemiring

variable {l R : Type*} [DecidableEq l] [Fintype l] [Semiring R]

/-- Multiplying two upper shears adds their upper-right blocks. -/
@[simp]
lemma upperSymplecticShear_mul (B₁ B₂ : Matrix l l R) :
    upperSymplecticShear B₁ * upperSymplecticShear B₂ = upperSymplecticShear (B₁ + B₂) := by
  simp [upperSymplecticShear, fromBlocks_multiply, add_comm]

/-- Multiplying two lower shears adds their lower-left blocks. -/
@[simp]
lemma lowerSymplecticShear_mul (C₁ C₂ : Matrix l l R) :
    lowerSymplecticShear C₁ * lowerSymplecticShear C₂ = lowerSymplecticShear (C₁ + C₂) := by
  simp [lowerSymplecticShear, fromBlocks_multiply, add_comm]

/-- Block formula for left multiplication of a $(l \oplus l) \times (l \oplus l)$ matrix $M$ by
`Matrix.upperSymplecticShear B`. -/
lemma upperSymplecticShear_mul_eq_fromBlocks (B : Matrix l l R)
    (M : Matrix (l ⊕ l) (l ⊕ l) R) :
    upperSymplecticShear B * M =
      fromBlocks (M.toBlocks₁₁ + B * M.toBlocks₂₁) (M.toBlocks₁₂ + B * M.toBlocks₂₂)
        M.toBlocks₂₁ M.toBlocks₂₂ := by
  conv_lhs => rw [← M.fromBlocks_toBlocks]
  simp [upperSymplecticShear, fromBlocks_multiply]

/-- Block formula for right multiplication of a $(l \oplus l) \times (l \oplus l)$ matrix $M$ by
`Matrix.upperSymplecticShear B`. -/
lemma mul_upperSymplecticShear_eq_fromBlocks (M : Matrix (l ⊕ l) (l ⊕ l) R)
    (B : Matrix l l R) :
    M * upperSymplecticShear B =
      fromBlocks M.toBlocks₁₁ (M.toBlocks₁₁ * B + M.toBlocks₁₂)
        M.toBlocks₂₁ (M.toBlocks₂₁ * B + M.toBlocks₂₂) := by
  conv_lhs => rw [← M.fromBlocks_toBlocks]
  simp [upperSymplecticShear, fromBlocks_multiply]

/-- Block formula for left multiplication of a $(l \oplus l) \times (l \oplus l)$ matrix $M$ by
`Matrix.lowerSymplecticShear C`. -/
lemma lowerSymplecticShear_mul_eq_fromBlocks (C : Matrix l l R)
    (M : Matrix (l ⊕ l) (l ⊕ l) R) :
    lowerSymplecticShear C * M =
      fromBlocks M.toBlocks₁₁ M.toBlocks₁₂
        (C * M.toBlocks₁₁ + M.toBlocks₂₁) (C * M.toBlocks₁₂ + M.toBlocks₂₂) := by
  conv_lhs => rw [← M.fromBlocks_toBlocks]
  simp [lowerSymplecticShear, fromBlocks_multiply]

/-- Block formula for right multiplication of a $(l \oplus l) \times (l \oplus l)$ matrix $M$ by
`Matrix.lowerSymplecticShear C`. -/
lemma mul_lowerSymplecticShear_eq_fromBlocks (M : Matrix (l ⊕ l) (l ⊕ l) R)
    (C : Matrix l l R) :
    M * lowerSymplecticShear C =
      fromBlocks (M.toBlocks₁₁ + M.toBlocks₁₂ * C) M.toBlocks₁₂
        (M.toBlocks₂₁ + M.toBlocks₂₂ * C) M.toBlocks₂₂ := by
  conv_lhs => rw [← M.fromBlocks_toBlocks]
  simp [lowerSymplecticShear, fromBlocks_multiply]

/-- A matrix $M$ on $l \oplus l$ admits a symplectic shear factorization of length at most $k$ if
$M$ is the ordered product of a list of at most $k$ symplectic shears. -/
def HasSymplecticShearFactorization (k : ℕ) (M : Matrix (l ⊕ l) (l ⊕ l) R) : Prop :=
  ∃ L : List (Matrix (l ⊕ l) (l ⊕ l) R),
    L.length ≤ k ∧ (∀ S ∈ L, IsSymplecticShear S) ∧ L.prod = M

/-- Definitional expansion of `Matrix.HasSymplecticShearFactorization`. -/
lemma hasSymplecticShearFactorization_def (k : ℕ) (M : Matrix (l ⊕ l) (l ⊕ l) R) :
    HasSymplecticShearFactorization k M =
      ∃ L : List (Matrix (l ⊕ l) (l ⊕ l) R),
        L.length ≤ k ∧ (∀ S ∈ L, IsSymplecticShear S) ∧ L.prod = M := by rfl

/-- A matrix has a symplectic shear factorization of length at most $0$ if and only if it equals
the identity matrix. -/
@[simp, grind =]
lemma hasSymplecticShearFactorization_zero_iff {M : Matrix (l ⊕ l) (l ⊕ l) R} :
    HasSymplecticShearFactorization 0 M ↔ M = 1 := by
  refine ⟨?_, fun h ↦ h ▸ ⟨[], by simp, by simp, List.prod_nil⟩⟩
  rintro ⟨L, hlen, -, rfl⟩
  rw [Nat.le_zero, List.length_eq_zero_iff] at hlen
  simp [hlen]

/-- Monotonicity of `Matrix.HasSymplecticShearFactorization` in the length bound $k$. -/
lemma HasSymplecticShearFactorization.mono {k₁ k₂ : ℕ} {M : Matrix (l ⊕ l) (l ⊕ l) R}
    (h : HasSymplecticShearFactorization k₁ M) (hk : k₁ ≤ k₂) :
    HasSymplecticShearFactorization k₂ M :=
  let ⟨L, hlen, hS, hprod⟩ := h
  ⟨L, hlen.trans hk, hS, hprod⟩

/-- The identity matrix has a symplectic shear factorization of length at most $k$ for every
$k \in \mathbb{N}$. -/
lemma HasSymplecticShearFactorization.one (k : ℕ) :
    HasSymplecticShearFactorization k (1 : Matrix (l ⊕ l) (l ⊕ l) R) :=
  ⟨[], Nat.zero_le k, by simp, List.prod_nil⟩

/-- Any single symplectic shear has a symplectic shear factorization of length at most $1$. -/
lemma HasSymplecticShearFactorization.of_isSymplecticShear {M : Matrix (l ⊕ l) (l ⊕ l) R}
    (hM : IsSymplecticShear M) : HasSymplecticShearFactorization 1 M :=
  ⟨[M], le_rfl, fun _ h ↦ (List.mem_singleton.mp h) ▸ hM, List.prod_singleton⟩

/-- A matrix has a symplectic shear factorization of length at most $1$ if and only if it is a
symplectic shear. -/
@[simp, grind =]
lemma hasSymplecticShearFactorization_one_iff {M : Matrix (l ⊕ l) (l ⊕ l) R} :
    HasSymplecticShearFactorization 1 M ↔ IsSymplecticShear M := by
  refine ⟨?_, HasSymplecticShearFactorization.of_isSymplecticShear⟩
  rintro ⟨L, hlen, hS, rfl⟩
  rcases L with _ | ⟨S, _ | ⟨T, L⟩⟩
  · simp
  · simpa using hS S List.mem_cons_self
  · simp only [List.length_cons] at hlen; omega

/-- Concatenating symplectic shear factorizations of lengths $\le k_1$ and $\le k_2$ gives a
factorization of the product of length $\le k_1 + k_2$. -/
lemma HasSymplecticShearFactorization.mul {k₁ k₂ : ℕ} {M₁ M₂ : Matrix (l ⊕ l) (l ⊕ l) R}
    (h₁ : HasSymplecticShearFactorization k₁ M₁)
    (h₂ : HasSymplecticShearFactorization k₂ M₂) :
    HasSymplecticShearFactorization (k₁ + k₂) (M₁ * M₂) := by
  obtain ⟨L₁, hlen₁, hS₁, rfl⟩ := h₁
  obtain ⟨L₂, hlen₂, hS₂, rfl⟩ := h₂
  refine ⟨L₁ ++ L₂, ?_, fun S hS ↦ ?_, List.prod_append⟩
  · rw [List.length_append]; exact Nat.add_le_add hlen₁ hlen₂
  · exact (List.mem_append.mp hS).elim (hS₁ S) (hS₂ S)

/-- The minimum number of symplectic shears needed to factor $M$, defined as
$\inf \{k \in \mathbb{N} \mid \mathrm{HasSymplecticShearFactorization}\, k\, M\}$ (taking the
default value $0$ if no finite symplectic shear factorization exists). -/
noncomputable def symplecticShearLength (M : Matrix (l ⊕ l) (l ⊕ l) R) : ℕ :=
  sInf {k : ℕ | HasSymplecticShearFactorization k M}

/-- Definitional characterization of `Matrix.symplecticShearLength` via `sInf` on $\mathbb{N}$. -/
lemma symplecticShearLength_def (M : Matrix (l ⊕ l) (l ⊕ l) R) :
    symplecticShearLength M = sInf {k : ℕ | HasSymplecticShearFactorization k M} := by rfl

/-- The identity matrix has symplectic shear length $0$. -/
@[simp]
lemma symplecticShearLength_one : symplecticShearLength (1 : Matrix (l ⊕ l) (l ⊕ l) R) = 0 := by
  rw [symplecticShearLength_def, Nat.sInf_eq_zero]
  exact Or.inl (HasSymplecticShearFactorization.one 0)

/-- Any matrix admitting at least one finite symplectic shear factorization admits one of length
`Matrix.symplecticShearLength M`. -/
lemma hasSymplecticShearFactorization_symplecticShearLength
    {M : Matrix (l ⊕ l) (l ⊕ l) R} (h : ∃ k, HasSymplecticShearFactorization k M) :
    HasSymplecticShearFactorization (symplecticShearLength M) M :=
  Nat.sInf_mem (s := {k : ℕ | HasSymplecticShearFactorization k M}) h

/-- Any valid symplectic shear factorization bound $k$ for $M$ bounds
`Matrix.symplecticShearLength M` from above. -/
lemma symplecticShearLength_le {k : ℕ} {M : Matrix (l ⊕ l) (l ⊕ l) R}
    (hk : HasSymplecticShearFactorization k M) : symplecticShearLength M ≤ k :=
  Nat.sInf_le (s := {k : ℕ | HasSymplecticShearFactorization k M}) hk

/-- For a matrix admitting some finite shear factorization,
$k \le \mathrm{symplecticShearLength}\, M$ holds if and only if no factorization of length strictly
less than $k$ exists. -/
lemma le_symplecticShearLength_iff {k : ℕ} {M : Matrix (l ⊕ l) (l ⊕ l) R}
    (h : ∃ m, HasSymplecticShearFactorization m M) :
    k ≤ symplecticShearLength M ↔ ∀ m < k, ¬ HasSymplecticShearFactorization m M := by
  refine ⟨fun hk m hm hfm ↦ (hm.trans_le hk).not_ge (symplecticShearLength_le hfm), fun hk ↦ ?_⟩
  by_contra hlt
  exact hk _ (not_le.mp hlt) (hasSymplecticShearFactorization_symplecticShearLength h)

/-- Exact characterization of `Matrix.symplecticShearLength M = k` for any matrix admitting some
finite shear factorization. -/
lemma symplecticShearLength_eq_iff {k : ℕ} {M : Matrix (l ⊕ l) (l ⊕ l) R}
    (h : ∃ m, HasSymplecticShearFactorization m M) :
    symplecticShearLength M = k ↔
      HasSymplecticShearFactorization k M ∧ ∀ m < k, ¬ HasSymplecticShearFactorization m M := by
  refine ⟨?_, fun ⟨hk, hmin⟩ ↦
    le_antisymm (symplecticShearLength_le hk) ((le_symplecticShearLength_iff h).mpr hmin)⟩
  rintro rfl
  exact ⟨hasSymplecticShearFactorization_symplecticShearLength h,
    (le_symplecticShearLength_iff h).mp le_rfl⟩

/-- Guarded default value: if $M$ admits no finite symplectic shear factorization, then
`Matrix.symplecticShearLength M = 0`. -/
lemma symplecticShearLength_eq_zero_of_not_exists {M : Matrix (l ⊕ l) (l ⊕ l) R}
    (h : ¬ ∃ k, HasSymplecticShearFactorization k M) : symplecticShearLength M = 0 := by
  rw [symplecticShearLength_def, Nat.sInf_eq_zero]
  refine Or.inr (Set.eq_empty_iff_forall_notMem.mpr fun k hk ↦ h ⟨k, hk⟩)

mutual

/-- Alternating product of $k$ block shears starting with an upper shear:
$u(F_0) l(F_1) u(F_2) \cdots$. -/
def alternatingUpperShearWord : ∀ k : ℕ, (Fin k → Matrix l l R) → Matrix (l ⊕ l) (l ⊕ l) R
  | 0, _ => 1
  | k + 1, F => upperSymplecticShear (F 0) * alternatingLowerShearWord k (F ∘ Fin.succ)

/-- Alternating product of $k$ block shears starting with a lower shear:
$l(F_0) u(F_1) l(F_2) \cdots$. -/
def alternatingLowerShearWord : ∀ k : ℕ, (Fin k → Matrix l l R) → Matrix (l ⊕ l) (l ⊕ l) R
  | 0, _ => 1
  | k + 1, F => lowerSymplecticShear (F 0) * alternatingUpperShearWord k (F ∘ Fin.succ)

end

/-- The empty alternating upper shear word is the identity matrix. -/
@[simp, grind =]
lemma alternatingUpperShearWord_zero (F : Fin 0 → Matrix l l R) :
    alternatingUpperShearWord 0 F = 1 := by rfl

/-- The empty alternating lower shear word is the identity matrix. -/
@[simp, grind =]
lemma alternatingLowerShearWord_zero (F : Fin 0 → Matrix l l R) :
    alternatingLowerShearWord 0 F = 1 := by rfl

/-- Recursive step for `Matrix.alternatingUpperShearWord` at length $k + 1$. -/
@[simp, grind =]
lemma alternatingUpperShearWord_succ (k : ℕ) (F : Fin (k + 1) → Matrix l l R) :
    alternatingUpperShearWord (k + 1) F =
      upperSymplecticShear (F 0) * alternatingLowerShearWord k (F ∘ Fin.succ) := by rfl

/-- Recursive step for `Matrix.alternatingLowerShearWord` at length $k + 1$. -/
@[simp, grind =]
lemma alternatingLowerShearWord_succ (k : ℕ) (F : Fin (k + 1) → Matrix l l R) :
    alternatingLowerShearWord (k + 1) F =
      lowerSymplecticShear (F 0) * alternatingUpperShearWord k (F ∘ Fin.succ) := by rfl

private lemma hasSymplecticShearFactorization_alternating :
    ∀ (k : ℕ) {F : Fin k → Matrix l l R}, (∀ i, (F i).IsSymm) →
      HasSymplecticShearFactorization k (alternatingUpperShearWord k F) ∧
        HasSymplecticShearFactorization k (alternatingLowerShearWord k F)
  | 0, _, _ => ⟨HasSymplecticShearFactorization.one 0, HasSymplecticShearFactorization.one 0⟩
  | k + 1, F, hF => by
    have ih := hasSymplecticShearFactorization_alternating k (F := F ∘ Fin.succ) fun i ↦ hF i.succ
    exact ⟨by simpa [Nat.add_comm] using
        (HasSymplecticShearFactorization.of_isSymplecticShear
          (IsSymplecticShear.upper (hF 0))).mul ih.2,
      by simpa [Nat.add_comm] using
        (HasSymplecticShearFactorization.of_isSymplecticShear
          (IsSymplecticShear.lower (hF 0))).mul ih.1⟩

private lemma exists_alternating_succ_of_le {k : ℕ} {M : Matrix (l ⊕ l) (l ⊕ l) R}
    (h : (∃ F : Fin k → Matrix l l R, (∀ i, (F i).IsSymm) ∧ M = alternatingUpperShearWord k F) ∨
      (∃ F : Fin k → Matrix l l R, (∀ i, (F i).IsSymm) ∧ M = alternatingLowerShearWord k F)) :
    (∃ F : Fin (k + 1) → Matrix l l R,
      (∀ i, (F i).IsSymm) ∧ M = alternatingUpperShearWord (k + 1) F) ∨
    (∃ F : Fin (k + 1) → Matrix l l R,
      (∀ i, (F i).IsSymm) ∧ M = alternatingLowerShearWord (k + 1) F) := by
  rcases h with ⟨F, hF, rfl⟩ | ⟨F, hF, rfl⟩
  · exact Or.inr ⟨Fin.cons 0 F, Fin.cases isSymm_zero hF, by simp⟩
  · exact Or.inl ⟨Fin.cons 0 F, Fin.cases isSymm_zero hF, by simp⟩

private lemma exists_alternating_add {k : ℕ} {M : Matrix (l ⊕ l) (l ⊕ l) R}
    (h : (∃ F : Fin k → Matrix l l R, (∀ i, (F i).IsSymm) ∧ M = alternatingUpperShearWord k F) ∨
      (∃ F : Fin k → Matrix l l R, (∀ i, (F i).IsSymm) ∧ M = alternatingLowerShearWord k F)) :
    ∀ d : ℕ,
      (∃ F : Fin (k + d) → Matrix l l R,
        (∀ i, (F i).IsSymm) ∧ M = alternatingUpperShearWord (k + d) F) ∨
      (∃ F : Fin (k + d) → Matrix l l R,
        (∀ i, (F i).IsSymm) ∧ M = alternatingLowerShearWord (k + d) F)
  | 0 => h
  | d + 1 => exists_alternating_succ_of_le (exists_alternating_add h d)

private lemma exists_alternating_of_shear_mul (k : ℕ) {S M : Matrix (l ⊕ l) (l ⊕ l) R}
    (hS : IsSymplecticShear S)
    (hM : (∃ F : Fin (k + 1) → Matrix l l R,
        (∀ i, (F i).IsSymm) ∧ M = alternatingUpperShearWord (k + 1) F) ∨
      (∃ F : Fin (k + 1) → Matrix l l R,
        (∀ i, (F i).IsSymm) ∧ M = alternatingLowerShearWord (k + 1) F)) :
    (∃ F : Fin (k + 2) → Matrix l l R,
      (∀ i, (F i).IsSymm) ∧ S * M = alternatingUpperShearWord (k + 2) F) ∨
    (∃ F : Fin (k + 2) → Matrix l l R,
      (∀ i, (F i).IsSymm) ∧ S * M = alternatingLowerShearWord (k + 2) F) := by
  rcases hS with ⟨B, hB, rfl⟩ | ⟨C, hC, rfl⟩
  · rcases hM with ⟨F, hF, rfl⟩ | ⟨F, hF, rfl⟩
    · exact exists_alternating_succ_of_le
        (Or.inl ⟨Fin.cons (B + F 0) (F ∘ Fin.succ), Fin.cases (hB.add (hF 0)) fun i ↦ hF i.succ,
          by simp [← mul_assoc]⟩)
    · exact Or.inl ⟨Fin.cons B F, Fin.cases hB hF, by simp⟩
  · rcases hM with ⟨F, hF, rfl⟩ | ⟨F, hF, rfl⟩
    · exact Or.inr ⟨Fin.cons C F, Fin.cases hC hF, by simp⟩
    · exact exists_alternating_succ_of_le
        (Or.inr ⟨Fin.cons (C + F 0) (F ∘ Fin.succ), Fin.cases (hC.add (hF 0)) fun i ↦ hF i.succ,
          by simp [← mul_assoc]⟩)

/-- **Alternating shear normal form**: for every $k \ge 1$, a matrix $M$ admits a symplectic shear
factorization of length at most $k$ if and only if $M$ can be written as an alternating shear word
of exact length $k$ starting with either an upper or a lower shear. -/
theorem hasSymplecticShearFactorization_iff_alternating {k : ℕ} (hk : 1 ≤ k)
    {M : Matrix (l ⊕ l) (l ⊕ l) R} :
    HasSymplecticShearFactorization k M ↔
      (∃ F : Fin k → Matrix l l R, (∀ i, (F i).IsSymm) ∧ M = alternatingUpperShearWord k F) ∨
        (∃ F : Fin k → Matrix l l R, (∀ i, (F i).IsSymm) ∧ M = alternatingLowerShearWord k F) := by
  constructor
  · rintro ⟨L, hlen, hL, rfl⟩
    have hcons :
        ∀ (L : List (Matrix (l ⊕ l) (l ⊕ l) R)) (S : Matrix (l ⊕ l) (l ⊕ l) R),
          IsSymplecticShear S → (∀ T ∈ L, IsSymplecticShear T) →
          (∃ F : Fin (L.length + 1) → Matrix l l R,
            (∀ i, (F i).IsSymm) ∧ (S :: L).prod = alternatingUpperShearWord (L.length + 1) F) ∨
          (∃ F : Fin (L.length + 1) → Matrix l l R,
            (∀ i, (F i).IsSymm) ∧ (S :: L).prod = alternatingLowerShearWord (L.length + 1) F) := by
      intro L
      induction L with
      | nil =>
        rintro S (⟨B, hB, rfl⟩ | ⟨C, hC, rfl⟩) _
        · exact Or.inl ⟨fun _ ↦ B, fun _ ↦ hB, by simp⟩
        · exact Or.inr ⟨fun _ ↦ C, fun _ ↦ hC, by simp⟩
      | cons T L ih =>
        intro S hS hTL
        simpa only [List.prod_cons, List.length_cons] using
          exists_alternating_of_shear_mul L.length hS
            (ih T (hTL T List.mem_cons_self) fun U hU ↦ hTL U (List.mem_cons_of_mem T hU))
    rcases L with _ | ⟨S, L⟩
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      exact exists_alternating_add (Or.inl ⟨fun _ ↦ 0, fun _ ↦ isSymm_zero, by simp⟩) d
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlen
      exact exists_alternating_add
        (hcons L S (hL S List.mem_cons_self) fun T hT ↦ hL T (List.mem_cons_of_mem S hT)) d
  · rintro (⟨F, hF, rfl⟩ | ⟨F, hF, rfl⟩)
    · exact (hasSymplecticShearFactorization_alternating k hF).1
    · exact (hasSymplecticShearFactorization_alternating k hF).2

/-- Explicit alternating normal form for symplectic shear factorizations of length at most $2$. -/
theorem hasSymplecticShearFactorization_two_iff_exists {M : Matrix (l ⊕ l) (l ⊕ l) R} :
    HasSymplecticShearFactorization 2 M ↔
      (∃ B C : Matrix l l R, B.IsSymm ∧ C.IsSymm ∧
        M = upperSymplecticShear B * lowerSymplecticShear C) ∨
      (∃ C B : Matrix l l R, C.IsSymm ∧ B.IsSymm ∧
        M = lowerSymplecticShear C * upperSymplecticShear B) := by
  rw [hasSymplecticShearFactorization_iff_alternating (by decide)]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨F, hF, rfl⟩; exact ⟨F 0, F 1, hF 0, hF 1, by simp⟩
  · rintro ⟨B, C, hB, hC, rfl⟩; exact ⟨![B, C], Fin.forall_fin_two.mpr ⟨hB, hC⟩, by simp⟩
  · rintro ⟨F, hF, rfl⟩; exact ⟨F 0, F 1, hF 0, hF 1, by simp⟩
  · rintro ⟨C, B, hC, hB, rfl⟩; exact ⟨![C, B], Fin.forall_fin_two.mpr ⟨hC, hB⟩, by simp⟩

/-- Explicit alternating normal form for symplectic shear factorizations of length at most $3$. -/
theorem hasSymplecticShearFactorization_three_iff_exists {M : Matrix (l ⊕ l) (l ⊕ l) R} :
    HasSymplecticShearFactorization 3 M ↔
      (∃ B₁ C B₂ : Matrix l l R, B₁.IsSymm ∧ C.IsSymm ∧ B₂.IsSymm ∧
        M = upperSymplecticShear B₁ * lowerSymplecticShear C * upperSymplecticShear B₂) ∨
      (∃ C₁ B C₂ : Matrix l l R, C₁.IsSymm ∧ B.IsSymm ∧ C₂.IsSymm ∧
        M = lowerSymplecticShear C₁ * upperSymplecticShear B * lowerSymplecticShear C₂) := by
  rw [hasSymplecticShearFactorization_iff_alternating (by decide)]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨F, hF, rfl⟩; exact ⟨F 0, F 1, F 2, hF 0, hF 1, hF 2, by simp [mul_assoc]⟩
  · rintro ⟨B₁, C, B₂, hB₁, hC, hB₂, rfl⟩
    exact ⟨![B₁, C, B₂], fun i ↦ by fin_cases i <;> assumption, by simp [mul_assoc]⟩
  · rintro ⟨F, hF, rfl⟩; exact ⟨F 0, F 1, F 2, hF 0, hF 1, hF 2, by simp [mul_assoc]⟩
  · rintro ⟨C₁, B, C₂, hC₁, hB, hC₂, rfl⟩
    exact ⟨![C₁, B, C₂], fun i ↦ by fin_cases i <;> assumption, by simp [mul_assoc]⟩

/-- Explicit alternating normal form for symplectic shear factorizations of length at most $4$. -/
theorem hasSymplecticShearFactorization_four_iff_exists {M : Matrix (l ⊕ l) (l ⊕ l) R} :
    HasSymplecticShearFactorization 4 M ↔
      (∃ B₁ C₁ B₂ C₂ : Matrix l l R, B₁.IsSymm ∧ C₁.IsSymm ∧ B₂.IsSymm ∧ C₂.IsSymm ∧
        M = upperSymplecticShear B₁ * lowerSymplecticShear C₁ *
          upperSymplecticShear B₂ * lowerSymplecticShear C₂) ∨
      (∃ C₁ B₁ C₂ B₂ : Matrix l l R, C₁.IsSymm ∧ B₁.IsSymm ∧ C₂.IsSymm ∧ B₂.IsSymm ∧
        M = lowerSymplecticShear C₁ * upperSymplecticShear B₁ *
          lowerSymplecticShear C₂ * upperSymplecticShear B₂) := by
  rw [hasSymplecticShearFactorization_iff_alternating (by decide)]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨F, hF, rfl⟩; exact ⟨F 0, F 1, F 2, F 3, hF 0, hF 1, hF 2, hF 3, by simp [mul_assoc]⟩
  · rintro ⟨B₁, C₁, B₂, C₂, hB₁, hC₁, hB₂, hC₂, rfl⟩
    exact ⟨![B₁, C₁, B₂, C₂], fun i ↦ by fin_cases i <;> assumption, by simp [mul_assoc]⟩
  · rintro ⟨F, hF, rfl⟩; exact ⟨F 0, F 1, F 2, F 3, hF 0, hF 1, hF 2, hF 3, by simp [mul_assoc]⟩
  · rintro ⟨C₁, B₁, C₂, B₂, hC₁, hB₁, hC₂, hB₂, rfl⟩
    exact ⟨![C₁, B₁, C₂, B₂], fun i ↦ by fin_cases i <;> assumption, by simp [mul_assoc]⟩

/-- Explicit alternating normal form for symplectic shear factorizations of length at most $5$. -/
theorem hasSymplecticShearFactorization_five_iff_exists {M : Matrix (l ⊕ l) (l ⊕ l) R} :
    HasSymplecticShearFactorization 5 M ↔
      (∃ B₁ C₁ B₂ C₂ B₃ : Matrix l l R,
        B₁.IsSymm ∧ C₁.IsSymm ∧ B₂.IsSymm ∧ C₂.IsSymm ∧ B₃.IsSymm ∧
        M = upperSymplecticShear B₁ * lowerSymplecticShear C₁ *
          upperSymplecticShear B₂ * lowerSymplecticShear C₂ * upperSymplecticShear B₃) ∨
      (∃ C₁ B₁ C₂ B₂ C₃ : Matrix l l R,
        C₁.IsSymm ∧ B₁.IsSymm ∧ C₂.IsSymm ∧ B₂.IsSymm ∧ C₃.IsSymm ∧
        M = lowerSymplecticShear C₁ * upperSymplecticShear B₁ *
          lowerSymplecticShear C₂ * upperSymplecticShear B₂ * lowerSymplecticShear C₃) := by
  rw [hasSymplecticShearFactorization_iff_alternating (by decide)]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨F, hF, rfl⟩
    exact ⟨F 0, F 1, F 2, F 3, F 4, hF 0, hF 1, hF 2, hF 3, hF 4, by simp [mul_assoc]⟩
  · rintro ⟨B₁, C₁, B₂, C₂, B₃, hB₁, hC₁, hB₂, hC₂, hB₃, rfl⟩
    exact ⟨![B₁, C₁, B₂, C₂, B₃], fun i ↦ by fin_cases i <;> assumption, by simp [mul_assoc]⟩
  · rintro ⟨F, hF, rfl⟩
    exact ⟨F 0, F 1, F 2, F 3, F 4, hF 0, hF 1, hF 2, hF 3, hF 4, by simp [mul_assoc]⟩
  · rintro ⟨C₁, B₁, C₂, B₂, C₃, hC₁, hB₁, hC₂, hB₂, hC₃, rfl⟩
    exact ⟨![C₁, B₁, C₂, B₂, C₃], fun i ↦ by fin_cases i <;> assumption, by simp [mul_assoc]⟩

end FintypeSemiring

section FintypeCommSemiring

variable {l R : Type*} [DecidableEq l] [Fintype l] [CommSemiring R]

/-- Transposing a matrix preserves `Matrix.HasSymplecticShearFactorization` at the same length
bound $k$ by reversing the factor list and transposing each shear. -/
lemma HasSymplecticShearFactorization.transpose {k : ℕ} {M : Matrix (l ⊕ l) (l ⊕ l) R}
    (h : HasSymplecticShearFactorization k M) : HasSymplecticShearFactorization k Mᵀ := by
  obtain ⟨L, hlen, hS, rfl⟩ := h
  refine ⟨(L.map Matrix.transpose).reverse, by simpa using hlen, fun T hT ↦ ?_, ?_⟩
  · obtain ⟨S, hSL, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hT)
    exact (hS S hSL).transpose
  · clear hlen hS
    induction L with
    | nil => simp
    | cons S L ih => simp [List.prod_append, ih, transpose_mul]

end FintypeCommSemiring

section FintypeRing

variable {l R : Type*} [DecidableEq l] [Fintype l] [Ring R]

/-- Every upper block shear over a ring is a unit in the matrix ring, with explicit inverse
`Matrix.upperSymplecticShear (-B)`. -/
@[simp]
lemma isUnit_upperSymplecticShear (B : Matrix l l R) : IsUnit (upperSymplecticShear B) :=
  ⟨⟨upperSymplecticShear B, upperSymplecticShear (-B), by simp, by simp⟩, rfl⟩

/-- Every lower block shear over a ring is a unit in the matrix ring, with explicit inverse
`Matrix.lowerSymplecticShear (-C)`. -/
@[simp]
lemma isUnit_lowerSymplecticShear (C : Matrix l l R) : IsUnit (lowerSymplecticShear C) :=
  ⟨⟨lowerSymplecticShear C, lowerSymplecticShear (-C), by simp, by simp⟩, rfl⟩

end FintypeRing

section FintypeCommRing

variable {l R : Type*} [DecidableEq l] [Fintype l] [CommRing R]

/-- Every upper block shear has determinant $1$. -/
@[simp]
lemma det_upperSymplecticShear (B : Matrix l l R) : (upperSymplecticShear B).det = 1 := by
  simp [upperSymplecticShear]

/-- Every lower block shear has determinant $1$. -/
@[simp]
lemma det_lowerSymplecticShear (C : Matrix l l R) : (lowerSymplecticShear C).det = 1 := by
  simp [lowerSymplecticShear]

/-- The nonsingular inverse of `Matrix.upperSymplecticShear B` is
`Matrix.upperSymplecticShear (-B)`. -/
@[simp]
lemma inv_upperSymplecticShear (B : Matrix l l R) :
    (upperSymplecticShear B)⁻¹ = upperSymplecticShear (-B) :=
  inv_eq_right_inv (by simp)

/-- The nonsingular inverse of `Matrix.lowerSymplecticShear C` is
`Matrix.lowerSymplecticShear (-C)`. -/
@[simp]
lemma inv_lowerSymplecticShear (C : Matrix l l R) :
    (lowerSymplecticShear C)⁻¹ = lowerSymplecticShear (-C) :=
  inv_eq_right_inv (by simp)

/-- Conjugating an upper shear by `Matrix.J` produces the lower shear with negated block. -/
lemma J_mul_upperSymplecticShear_mul_neg_J (B : Matrix l l R) :
    J l R * upperSymplecticShear B * (-J l R) = lowerSymplecticShear (-B) := by
  simp [J, upperSymplecticShear, lowerSymplecticShear, fromBlocks_multiply, fromBlocks_neg]

/-- Conjugating a lower shear by `Matrix.J` produces the upper shear with negated block. -/
lemma J_mul_lowerSymplecticShear_mul_neg_J (C : Matrix l l R) :
    J l R * lowerSymplecticShear C * (-J l R) = upperSymplecticShear (-C) := by
  simp [J, upperSymplecticShear, lowerSymplecticShear, fromBlocks_multiply, fromBlocks_neg]

/-- Conjugating an upper shear by `-Matrix.J` produces the lower shear with negated block. -/
lemma neg_J_mul_upperSymplecticShear_mul_J (B : Matrix l l R) :
    (-J l R) * upperSymplecticShear B * J l R = lowerSymplecticShear (-B) := by
  simp [J, upperSymplecticShear, lowerSymplecticShear, fromBlocks_multiply, fromBlocks_neg]

/-- Conjugating a lower shear by `-Matrix.J` produces the upper shear with negated block. -/
lemma neg_J_mul_lowerSymplecticShear_mul_J (C : Matrix l l R) :
    (-J l R) * lowerSymplecticShear C * J l R = upperSymplecticShear (-C) := by
  simp [J, upperSymplecticShear, lowerSymplecticShear, fromBlocks_multiply, fromBlocks_neg]

/-- An upper block shear belongs to `Matrix.symplecticGroup l R` if and only if its upper-right
block is symmetric. -/
@[simp, grind =]
lemma upperSymplecticShear_mem_symplecticGroup_iff {B : Matrix l l R} :
    upperSymplecticShear B ∈ symplecticGroup l R ↔ B.IsSymm := by
  refine ⟨fun h ↦ ?_, fun hB ↦ SymplecticGroup.fromBlocks_upper_mem_iff.mpr hB.eq⟩
  rw [upperSymplecticShear_def, SymplecticGroup.fromBlocks_mem_iff] at h
  simpa [Matrix.IsSymm] using h.2.1

/-- A lower block shear belongs to `Matrix.symplecticGroup l R` if and only if its lower-left
block is symmetric. -/
@[simp, grind =]
lemma lowerSymplecticShear_mem_symplecticGroup_iff {C : Matrix l l R} :
    lowerSymplecticShear C ∈ symplecticGroup l R ↔ C.IsSymm := by
  refine ⟨fun h ↦ ?_, fun hC ↦ SymplecticGroup.fromBlocks_lower_mem_iff.mpr hC.eq⟩
  rw [lowerSymplecticShear_def, SymplecticGroup.fromBlocks_mem_iff] at h
  simpa [Matrix.IsSymm] using h.1.symm

/-- Every symplectic shear belongs to `Matrix.symplecticGroup l R`. -/
lemma IsSymplecticShear.mem_symplecticGroup {M : Matrix (l ⊕ l) (l ⊕ l) R}
    (hM : IsSymplecticShear M) : M ∈ symplecticGroup l R := by
  rcases hM with ⟨B, hB, rfl⟩ | ⟨C, hC, rfl⟩
  · exact upperSymplecticShear_mem_symplecticGroup_iff.mpr hB
  · exact lowerSymplecticShear_mem_symplecticGroup_iff.mpr hC

/-- Conjugating a symplectic shear by `Matrix.J` yields a symplectic shear. -/
lemma IsSymplecticShear.conj_J {M : Matrix (l ⊕ l) (l ⊕ l) R}
    (hM : IsSymplecticShear M) : IsSymplecticShear (J l R * M * (-J l R)) := by
  rcases hM with ⟨B, hB, rfl⟩ | ⟨C, hC, rfl⟩
  · rw [J_mul_upperSymplecticShear_mul_neg_J]; exact IsSymplecticShear.lower hB.neg
  · rw [J_mul_lowerSymplecticShear_mul_neg_J]; exact IsSymplecticShear.upper hC.neg

/-- Conjugating a symplectic shear by `-Matrix.J` yields a symplectic shear. -/
lemma IsSymplecticShear.conj_neg_J {M : Matrix (l ⊕ l) (l ⊕ l) R}
    (hM : IsSymplecticShear M) : IsSymplecticShear ((-J l R) * M * J l R) := by
  rcases hM with ⟨B, hB, rfl⟩ | ⟨C, hC, rfl⟩
  · rw [neg_J_mul_upperSymplecticShear_mul_J]; exact IsSymplecticShear.lower hB.neg
  · rw [neg_J_mul_lowerSymplecticShear_mul_J]; exact IsSymplecticShear.upper hC.neg

/-- The nonsingular matrix inverse of a symplectic shear is a symplectic shear. -/
lemma IsSymplecticShear.inv {M : Matrix (l ⊕ l) (l ⊕ l) R}
    (hM : IsSymplecticShear M) : IsSymplecticShear M⁻¹ := by
  rw [SymplecticGroup.inv_eq_symplectic_inv M hM.mem_symplecticGroup]
  exact hM.transpose.conj_neg_J

/-- Non-vacuity witness: when $l$ is nonempty and $R$ is nontrivial, there exists a non-identity
symplectic shear in `Matrix.symplecticGroup l R`. -/
lemma exists_mem_symplecticGroup_isSymplecticShear_ne_one [Nonempty l] [Nontrivial R] :
    ∃ M ∈ symplecticGroup l R, IsSymplecticShear M ∧ M ≠ 1 := by
  obtain ⟨i⟩ := ‹Nonempty l›
  refine ⟨upperSymplecticShear 1, upperSymplecticShear_mem_symplecticGroup_iff.mpr isSymm_one,
    IsSymplecticShear.upper isSymm_one, fun h ↦ ?_⟩
  have h10 := congrArg toBlocks₁₂ (h.trans fromBlocks_one.symm)
  rw [toBlocks₁₂_upperSymplecticShear, toBlocks_fromBlocks₁₂] at h10
  exact one_ne_zero (α := R) (by simpa using congrFun (congrFun h10 i) i)

/-- Non-tautology witness: when $l$ is nonempty and $R$ is nontrivial, `Matrix.symplecticGroup l R`
contains an element that is not a single symplectic shear. -/
lemma exists_mem_symplecticGroup_not_isSymplecticShear [Nonempty l] [Nontrivial R] :
    ∃ M ∈ symplecticGroup l R, ¬ IsSymplecticShear M :=
  ⟨J l R, SymplecticGroup.J_mem l R, not_isSymplecticShear_J⟩

private lemma prod_map_conj {u v : Matrix (l ⊕ l) (l ⊕ l) R}
    (huv : u * v = 1) (hvu : v * u = 1) :
    ∀ L : List (Matrix (l ⊕ l) (l ⊕ l) R), (L.map fun S ↦ u * S * v).prod = u * L.prod * v
  | [] => by rw [List.map_nil, List.prod_nil, mul_one, huv]
  | S :: L => by
    simp only [List.map_cons, List.prod_cons, prod_map_conj huv hvu L]
    calc
      u * S * v * (u * L.prod * v) = u * S * (v * u) * L.prod * v := by noncomm_ring
      _ = u * (S * L.prod) * v := by rw [hvu, mul_one, mul_assoc u S L.prod]

/-- Conjugating by `Matrix.J` preserves `Matrix.HasSymplecticShearFactorization` at the same
length bound $k$. -/
lemma HasSymplecticShearFactorization.conj_J {k : ℕ} {M : Matrix (l ⊕ l) (l ⊕ l) R}
    (h : HasSymplecticShearFactorization k M) :
    HasSymplecticShearFactorization k (J l R * M * (-J l R)) := by
  obtain ⟨L, hlen, hS, rfl⟩ := h
  refine ⟨L.map fun S ↦ J l R * S * (-J l R), by simpa using hlen, fun T hT ↦ ?_,
    prod_map_conj (J_mul_neg_J l R) (neg_J_mul_J l R) L⟩
  obtain ⟨S, hSL, rfl⟩ := List.mem_map.mp hT
  exact (hS S hSL).conj_J

/-- Conjugating by `-Matrix.J` preserves `Matrix.HasSymplecticShearFactorization` at the same
length bound $k$. -/
lemma HasSymplecticShearFactorization.conj_neg_J {k : ℕ} {M : Matrix (l ⊕ l) (l ⊕ l) R}
    (h : HasSymplecticShearFactorization k M) :
    HasSymplecticShearFactorization k ((-J l R) * M * J l R) := by
  obtain ⟨L, hlen, hS, rfl⟩ := h
  refine ⟨L.map fun S ↦ (-J l R) * S * J l R, by simpa using hlen, fun T hT ↦ ?_,
    prod_map_conj (neg_J_mul_J l R) (J_mul_neg_J l R) L⟩
  obtain ⟨S, hSL, rfl⟩ := List.mem_map.mp hT
  exact (hS S hSL).conj_neg_J

/-- Every matrix admitting a finite symplectic shear factorization belongs to
`Matrix.symplecticGroup l R`. -/
lemma HasSymplecticShearFactorization.mem_symplecticGroup {k : ℕ}
    {M : Matrix (l ⊕ l) (l ⊕ l) R} (h : HasSymplecticShearFactorization k M) :
    M ∈ symplecticGroup l R := by
  obtain ⟨L, -, hS, rfl⟩ := h
  induction L with
  | nil => rw [List.prod_nil]; exact (symplecticGroup l R).one_mem
  | cons S L ih =>
    rw [List.prod_cons]
    exact (symplecticGroup l R).mul_mem (hS S List.mem_cons_self).mem_symplecticGroup
      (ih fun T hT ↦ hS T (List.mem_cons_of_mem S hT))

/-- Inverting a matrix preserves `Matrix.HasSymplecticShearFactorization` at the same length bound
$k$. -/
lemma HasSymplecticShearFactorization.inv {k : ℕ} {M : Matrix (l ⊕ l) (l ⊕ l) R}
    (h : HasSymplecticShearFactorization k M) : HasSymplecticShearFactorization k M⁻¹ := by
  rw [SymplecticGroup.inv_eq_symplectic_inv M h.mem_symplecticGroup]
  exact h.transpose.conj_neg_J

end FintypeCommRing

end Matrix

end
