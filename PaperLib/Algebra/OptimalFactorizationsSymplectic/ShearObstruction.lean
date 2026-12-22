module

public import PaperLib.Algebra.OptimalFactorizationsSymplectic.SymplecticShear

import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Short Symplectic Shear Words and Obstructions at Lengths 2, 3, and 4

Building on the symplectic shear API and alternating normal forms from
`PaperLib.Algebra.OptimalFactorizationsSymplectic.SymplecticShear`, this module establishes
exact characterizations, constructive formulas, and algebraic obstructions for short symplectic
shear words of lengths $2$, $3$, and $4$ over an arbitrary commutative ring $R$ and finite index
type $l$:

- **Length $2$**: a symplectic matrix $M \in \mathrm{symplecticGroup}\, l\, R$ factors as at most
  two symplectic shears if and only if $M_{11} = 1$ or $M_{22} = 1$. Consequently, the standard
  skew-symmetric matrix $J$ has exact symplectic shear length $3$ whenever $l$ is nonempty and $R$
  is nontrivial.
- **Length $3$**: constructive `ulu` and `lul` factorizations when $M_{21}$ or $M_{12}$ is a
  symmetric unit, paired with the necessary symmetry and off-diagonal vanishing rigidity that
  obstructs every nontrivial Levi block-diagonal matrix $\mathrm{fromBlocks}\, A\, 0\, 0\, D$ with
  $A \ne 1$ from having shear length $\le 3$.
- **Length $4$**: any matrix of shear length $\le 4$ over a ring satisfies
  $(M_{21} - Y M_{11})^T = M_{21} - Y M_{11}$ for some symmetric $Y$ or
  $(M_{12} - X M_{22})^T = M_{12} - X M_{22}$ for some symmetric $X$. In particular, any
  anti-diagonal symplectic block matrix $\mathrm{fromBlocks}\, 0\, B\, C\, 0$ with $C$
  non-symmetric cannot be written as a product of at most $4$ symplectic shears, realized whenever
  $|l| \ge 2$ and $R$ is nontrivial via elementary transvections.

## Main declarations

- `SymplecticGroup.exists_upper_mul_lower_iff`, `SymplecticGroup.exists_lower_mul_upper_iff`,
  `SymplecticGroup.hasSymplecticShearFactorization_two_iff`,
  `SymplecticGroup.symplecticShearLength_J`: exact length-$2$ characterization and exact shear
  length $3$ of $J$.
- `SymplecticGroup.ulu_of_isSymm_toBlocks₂₁`, `SymplecticGroup.lul_of_isSymm_toBlocks₁₂`,
  `SymplecticGroup.exists_ulu_of_isSymm_of_isUnit_toBlocks₂₁`,
  `SymplecticGroup.exists_lul_of_isSymm_of_isUnit_toBlocks₁₂`,
  `Matrix.isSymm_or_isSymm_of_hasSymplecticShearFactorization_three`,
  `Matrix.not_hasSymplecticShearFactorization_three_fromBlocks_diagonal`,
  `SymplecticGroup.exists_mem_fromBlocks_diagonal_not_hasSymplecticShearFactorization_three`:
  constructive length-$3$ factorizations and block-diagonal Levi obstruction.
- `Matrix.exists_isSymm_sub_mul_of_hasSymplecticShearFactorization_four`,
  `SymplecticGroup.not_hasSymplecticShearFactorization_four_fromBlocks_antiDiag`,
  `SymplecticGroup.exists_mem_not_hasSymplecticShearFactorization_four_of_two_le_card`: length-$4$
  symmetry obstruction and anti-diagonal transvection witness for $|l| \ge 2$.

## References

* Yongsheng Chen, Wei Guo, Qi Tang, Xinghui Zhong, *Reduced-order modeling of Hamiltonian
  dynamics based on symplectic neural networks*, arXiv:2508.11911 (2025) (source licensed under
  CC BY 4.0).
-/

public section

namespace Matrix

section FintypeSemiring

variable {l R : Type*} [DecidableEq l] [Fintype l] [Semiring R]

/-- **Length-$3$ necessary condition**: if $M$ admits a symplectic shear factorization of length at
most $3$, then either its lower-left block $M_{21}$ is symmetric (and $M_{21} = 0$ forces
$M = u(M_{12})$) or its upper-right block $M_{12}$ is symmetric (and $M_{12} = 0$ forces
$M = l(M_{21})$). -/
theorem isSymm_or_isSymm_of_hasSymplecticShearFactorization_three
    {M : Matrix (l ⊕ l) (l ⊕ l) R} (h : HasSymplecticShearFactorization 3 M) :
    (M.toBlocks₂₁.IsSymm ∧ (M.toBlocks₂₁ = 0 → M = upperSymplecticShear M.toBlocks₁₂)) ∨
      (M.toBlocks₁₂.IsSymm ∧ (M.toBlocks₁₂ = 0 → M = lowerSymplecticShear M.toBlocks₂₁)) := by
  rw [hasSymplecticShearFactorization_three_iff_exists] at h
  rcases h with ⟨B₁, C, B₂, -, hC, -, rfl⟩ | ⟨C₁, B, C₂, -, hB, -, rfl⟩
  · left
    have hblocks :
        (upperSymplecticShear B₁ * lowerSymplecticShear C * upperSymplecticShear B₂).toBlocks₂₁ =
          C := by
      rw [mul_assoc, lowerSymplecticShear_mul_eq_fromBlocks,
        upperSymplecticShear_mul_eq_fromBlocks]; simp
    rw [hblocks]
    exact ⟨hC, fun h0 ↦ by subst h0; simp⟩
  · right
    have hblocks :
        (lowerSymplecticShear C₁ * upperSymplecticShear B * lowerSymplecticShear C₂).toBlocks₁₂ =
          B := by
      rw [mul_assoc, upperSymplecticShear_mul_eq_fromBlocks,
        lowerSymplecticShear_mul_eq_fromBlocks]; simp
    rw [hblocks]
    exact ⟨hB, fun h0 ↦ by subst h0; simp⟩

/-- **Block-diagonal Levi obstruction at length $3$**: no block-diagonal matrix
$\mathrm{fromBlocks}\, A\, 0\, 0\, D$ with $A \ne 1$ admits a symplectic shear factorization of
length at most $3$. -/
theorem not_hasSymplecticShearFactorization_three_fromBlocks_diagonal
    {A D : Matrix l l R} (hA : A ≠ 1) :
    ¬ HasSymplecticShearFactorization 3 (fromBlocks A 0 0 D) := by
  intro h
  rcases isSymm_or_isSymm_of_hasSymplecticShearFactorization_three h with ⟨-, h0⟩ | ⟨-, h0⟩ <;>
    exact hA (by simpa [← fromBlocks_one] using congrArg toBlocks₁₁ (h0 rfl))

end FintypeSemiring

section FintypeRing

variable {l R : Type*} [DecidableEq l] [Fintype l] [Ring R]

/-- **Length-$4$ symmetry obstruction**: if $M$ admits a symplectic shear factorization of length
at most $4$, then either $M_{21} - Y M_{11}$ is symmetric for some symmetric $Y$ or
$M_{12} - X M_{22}$ is symmetric for some symmetric $X$. -/
theorem exists_isSymm_sub_mul_of_hasSymplecticShearFactorization_four
    {M : Matrix (l ⊕ l) (l ⊕ l) R} (h : HasSymplecticShearFactorization 4 M) :
    (∃ Y : Matrix l l R, Y.IsSymm ∧ (M.toBlocks₂₁ - Y * M.toBlocks₁₁).IsSymm) ∨
      (∃ X : Matrix l l R, X.IsSymm ∧ (M.toBlocks₁₂ - X * M.toBlocks₂₂).IsSymm) := by
  rw [hasSymplecticShearFactorization_four_iff_exists] at h
  rcases h with ⟨B₁, C₁, B₂, C₂, hB₁, -, hB₂, -, rfl⟩ |
    ⟨C₁, B₁, C₂, B₂, hC₁, -, hC₂, -, rfl⟩
  · right
    refine ⟨B₁, hB₁, ?_⟩
    set N := lowerSymplecticShear C₁ * (upperSymplecticShear B₂ * lowerSymplecticShear C₂)
    have hM :
        upperSymplecticShear B₁ * lowerSymplecticShear C₁ *
            upperSymplecticShear B₂ * lowerSymplecticShear C₂ =
          upperSymplecticShear B₁ * N := by simp [N, mul_assoc]
    have hN : N.toBlocks₁₂ = B₂ := by
      simp [N, upperSymplecticShear_mul_eq_fromBlocks, lowerSymplecticShear_mul_eq_fromBlocks]
    rw [hM, upperSymplecticShear_mul_eq_fromBlocks]
    simpa [hN] using hB₂
  · left
    refine ⟨C₁, hC₁, ?_⟩
    set N := upperSymplecticShear B₁ * (lowerSymplecticShear C₂ * upperSymplecticShear B₂)
    have hM :
        lowerSymplecticShear C₁ * upperSymplecticShear B₁ *
            lowerSymplecticShear C₂ * upperSymplecticShear B₂ =
          lowerSymplecticShear C₁ * N := by simp [N, mul_assoc]
    have hN : N.toBlocks₂₁ = C₂ := by
      simp [N, upperSymplecticShear_mul_eq_fromBlocks, lowerSymplecticShear_mul_eq_fromBlocks]
    rw [hM, lowerSymplecticShear_mul_eq_fromBlocks]
    simpa [hN] using hC₂

end FintypeRing

end Matrix

namespace SymplecticGroup

open Matrix

section CommRing

variable {l R : Type*} [DecidableEq l] [Fintype l] [CommRing R]

/-- A symplectic matrix $M \in \mathrm{symplecticGroup}\, l\, R$ factors as an upper symplectic
shear times a lower symplectic shear if and only if its lower-right block equals $1$. -/
theorem exists_upper_mul_lower_iff {M : Matrix (l ⊕ l) (l ⊕ l) R}
    (hM : M ∈ symplecticGroup l R) :
    (∃ B C : Matrix l l R, B.IsSymm ∧ C.IsSymm ∧
      M = upperSymplecticShear B * lowerSymplecticShear C) ↔ M.toBlocks₂₂ = 1 := by
  constructor
  · rintro ⟨B, C, -, -, rfl⟩
    rw [upperSymplecticShear_mul_eq_fromBlocks]
    simp
  · intro h22
    set A := M.toBlocks₁₁; set B := M.toBlocks₁₂; set C := M.toBlocks₂₁
    have hMblocks : fromBlocks A B C 1 = M := by simpa [A, B, C, h22] using M.fromBlocks_toBlocks
    have hmem := fromBlocks_mem_iff.mp (hMblocks ▸ hM)
    have hMt : fromBlocks Aᵀ Cᵀ Bᵀ 1 ∈ symplecticGroup l R := by
      have htr := transpose_mem (hMblocks ▸ hM)
      simpa [fromBlocks_transpose] using htr
    have hB : B.IsSymm := by simpa [Matrix.IsSymm] using hmem.2.1
    have hC : C.IsSymm := by simpa [Matrix.IsSymm] using ((fromBlocks_mem_iff.mp hMt).2.1).symm
    have hAt : Aᵀ = 1 + Cᵀ * B := by simpa [sub_eq_iff_eq_add] using hmem.2.2
    have hA : A = 1 + B * C := by
      simpa [transpose_add, transpose_mul, hB.eq] using congrArg Matrix.transpose hAt
    refine ⟨B, C, hB, hC, ?_⟩
    rw [← hMblocks, hA, upperSymplecticShear_mul_eq_fromBlocks]
    simp

/-- A symplectic matrix $M \in \mathrm{symplecticGroup}\, l\, R$ factors as a lower symplectic
shear times an upper symplectic shear if and only if its upper-left block equals $1$. -/
theorem exists_lower_mul_upper_iff {M : Matrix (l ⊕ l) (l ⊕ l) R}
    (hM : M ∈ symplecticGroup l R) :
    (∃ C B : Matrix l l R, C.IsSymm ∧ B.IsSymm ∧
      M = lowerSymplecticShear C * upperSymplecticShear B) ↔ M.toBlocks₁₁ = 1 := by
  constructor
  · rintro ⟨C, B, -, -, rfl⟩
    rw [lowerSymplecticShear_mul_eq_fromBlocks]
    simp
  · intro h11
    set B := M.toBlocks₁₂; set C := M.toBlocks₂₁; set D := M.toBlocks₂₂
    have hMblocks : fromBlocks 1 B C D = M := by simpa [B, C, D, h11] using M.fromBlocks_toBlocks
    have hmem := fromBlocks_mem_iff.mp (hMblocks ▸ hM)
    have hMt : fromBlocks 1 Cᵀ Bᵀ Dᵀ ∈ symplecticGroup l R := by
      have htr := transpose_mem (hMblocks ▸ hM)
      simpa [fromBlocks_transpose] using htr
    have hC : C.IsSymm := by simpa [Matrix.IsSymm] using hmem.1.symm
    have hB : B.IsSymm := by simpa [Matrix.IsSymm] using (fromBlocks_mem_iff.mp hMt).1
    have hD : D = 1 + C * B := by simpa [hC.eq, sub_eq_iff_eq_add] using hmem.2.2
    refine ⟨C, B, hC, hB, ?_⟩
    rw [← hMblocks, hD, lowerSymplecticShear_mul_eq_fromBlocks]
    simp [add_comm]

/-- **Exact length-$2$ characterization**: a symplectic matrix
$M \in \mathrm{symplecticGroup}\, l\, R$ admits a symplectic shear factorization of length at most
$2$ if and only if $M_{11} = 1$ or $M_{22} = 1$. -/
theorem hasSymplecticShearFactorization_two_iff {M : Matrix (l ⊕ l) (l ⊕ l) R}
    (hM : M ∈ symplecticGroup l R) :
    HasSymplecticShearFactorization 2 M ↔ M.toBlocks₁₁ = 1 ∨ M.toBlocks₂₂ = 1 := by
  rw [hasSymplecticShearFactorization_two_iff_exists, exists_upper_mul_lower_iff hM,
    exists_lower_mul_upper_iff hM, or_comm]

/-- Explicit `ulu` factorization of the canonical skew-symmetric matrix: $J = u(-1) l(1) u(-1)$. -/
theorem J_eq_ulu :
    J l R = upperSymplecticShear (-1) * lowerSymplecticShear 1 * upperSymplecticShear (-1) := by
  rw [upperSymplecticShear_mul_eq_fromBlocks, mul_upperSymplecticShear_eq_fromBlocks]
  simp [J]

/-- Explicit `lul` factorization of the canonical skew-symmetric matrix: $J = l(1) u(-1) l(1)$. -/
theorem J_eq_lul :
    J l R = lowerSymplecticShear 1 * upperSymplecticShear (-1) * lowerSymplecticShear 1 := by
  rw [lowerSymplecticShear_mul_eq_fromBlocks, mul_lowerSymplecticShear_eq_fromBlocks]
  simp [J]

/-- `Matrix.J l R` admits a symplectic shear factorization of length $3$. -/
theorem hasSymplecticShearFactorization_three_J : HasSymplecticShearFactorization 3 (J l R) :=
  hasSymplecticShearFactorization_three_iff_exists.mpr <|
    Or.inl ⟨-1, 1, -1, isSymm_one.neg, isSymm_one, isSymm_one.neg, J_eq_ulu⟩

/-- When $l$ is nonempty and $R$ is nontrivial, `Matrix.J l R` does not admit a symplectic shear
factorization of length at most $2$. -/
theorem not_hasSymplecticShearFactorization_two_J [Nonempty l] [Nontrivial R] :
    ¬ HasSymplecticShearFactorization 2 (J l R) := by
  obtain ⟨i⟩ := ‹Nonempty l›
  rw [hasSymplecticShearFactorization_two_iff (J_mem l R)]
  rintro (h | h) <;> exact zero_ne_one (α := R) (by simpa [J] using congrFun (congrFun h i) i)

/-- When $l$ is nonempty and $R$ is nontrivial, the exact symplectic shear length of `Matrix.J l R`
is $3$. -/
theorem symplecticShearLength_J [Nonempty l] [Nontrivial R] :
    symplecticShearLength (J l R) = 3 := by
  rw [symplecticShearLength_eq_iff ⟨3, hasSymplecticShearFactorization_three_J⟩]
  exact ⟨hasSymplecticShearFactorization_three_J, fun m hm hfm ↦
    not_hasSymplecticShearFactorization_two_J (hfm.mono (by omega))⟩

private lemma isSymm_of_mul_eq_one {X Y : Matrix l l R} (hX : X.IsSymm) (hXY : X * Y = 1) :
    Y.IsSymm := by
  rw [Matrix.IsSymm]
  calc
    Yᵀ = Yᵀ * (X * Y) := by rw [hXY, mul_one]
    _ = (Yᵀ * Xᵀ) * Y := by rw [hX.eq, mul_assoc]
    _ = (X * Y)ᵀ * Y := by rw [transpose_mul]
    _ = Y := by rw [hXY, transpose_one, one_mul]

/-- **Explicit `ulu` factorization formula**: if $M \in \mathrm{symplecticGroup}\, l\, R$ has a
symmetric lower-left block $C = M_{21}$ with right inverse $C_{\mathrm{inv}}$
($C C_{\mathrm{inv}} = 1$), then $B_1 = (M_{11} - 1) C_{\mathrm{inv}}$ and
$B_2 = C_{\mathrm{inv}} (M_{22} - 1)$ are symmetric and $M = u(B_1) l(C) u(B_2)$. -/
theorem ulu_of_isSymm_toBlocks₂₁ {M : Matrix (l ⊕ l) (l ⊕ l) R}
    (hM : M ∈ symplecticGroup l R) (hC : M.toBlocks₂₁.IsSymm)
    {Cinv : Matrix l l R} (hCinv : M.toBlocks₂₁ * Cinv = 1) :
    ((M.toBlocks₁₁ - 1) * Cinv).IsSymm ∧
      (Cinv * (M.toBlocks₂₂ - 1)).IsSymm ∧
      M = upperSymplecticShear ((M.toBlocks₁₁ - 1) * Cinv) *
        lowerSymplecticShear M.toBlocks₂₁ *
        upperSymplecticShear (Cinv * (M.toBlocks₂₂ - 1)) := by
  set A := M.toBlocks₁₁; set B := M.toBlocks₁₂; set C := M.toBlocks₂₁; set D := M.toBlocks₂₂
  have hleft : Cinv * C = 1 := mul_eq_one_comm.mp hCinv
  have hCinv_symm : Cinv.IsSymm := isSymm_of_mul_eq_one hC hCinv
  have hMblocks : fromBlocks A B C D = M := M.fromBlocks_toBlocks
  have hmem := fromBlocks_mem_iff.mp (hMblocks ▸ hM)
  have hMt : fromBlocks Aᵀ Cᵀ Bᵀ Dᵀ ∈ symplecticGroup l R := by
    rw [← fromBlocks_transpose, hMblocks]; exact transpose_mem hM
  have hAC : Aᵀ * C = C * A := by rw [hmem.1, hC.eq]
  have hDC : C * Dᵀ = D * C := by
    have hJ : (M * J l R * Mᵀ).toBlocks₂₂ = (J l R).toBlocks₂₂ :=
      congrArg toBlocks₂₂ (mem_iff.mp hM)
    rw [← hMblocks] at hJ
    have hsub : D * Cᵀ - C * Dᵀ = 0 := by
      simpa [J, fromBlocks_multiply, fromBlocks_transpose, sub_eq_add_neg] using hJ
    rw [hC.eq] at hsub
    exact (sub_eq_zero.mp hsub).symm
  have hB₁ : ((A - 1) * Cinv).IsSymm := by
    rw [Matrix.IsSymm, transpose_mul, transpose_sub, transpose_one, hCinv_symm.eq]
    calc
      Cinv * (Aᵀ - 1) = Cinv * (Aᵀ - 1) * (C * Cinv) := by rw [hCinv, mul_one]
      _ = (Cinv * (Aᵀ * C) - Cinv * C) * Cinv := by noncomm_ring
      _ = ((Cinv * C) * A - 1) * Cinv := by rw [hAC, ← mul_assoc Cinv C A, hleft]
      _ = (A - 1) * Cinv := by rw [hleft, one_mul]
  have hB₂ : (Cinv * (D - 1)).IsSymm := by
    rw [Matrix.IsSymm, transpose_mul, transpose_sub, transpose_one, hCinv_symm.eq]
    calc
      (Dᵀ - 1) * Cinv = (Cinv * C) * ((Dᵀ - 1) * Cinv) := by rw [hleft, one_mul]
      _ = Cinv * ((C * Dᵀ) * Cinv - C * Cinv) := by noncomm_ring
      _ = Cinv * (D * (C * Cinv) - 1) := by rw [hDC, mul_assoc D C Cinv, hCinv]
      _ = Cinv * (D - 1) := by rw [hCinv, mul_one]
  have hBC : B * C = A * Dᵀ - 1 := by
    have h3 : A * Dᵀ - B * C = 1 := by simpa [hC.eq] using (fromBlocks_mem_iff.mp hMt).2.2
    calc
      B * C = A * Dᵀ - (A * Dᵀ - B * C) := by noncomm_ring
      _ = A * Dᵀ - 1 := by rw [h3]
  refine ⟨hB₁, hB₂, ?_⟩
  have hDtCinv : Dᵀ * Cinv = Cinv * D := by
    have heq := hB₂.eq
    rw [transpose_mul, transpose_sub, transpose_one, hCinv_symm.eq] at heq
    calc
      Dᵀ * Cinv = (Dᵀ - 1) * Cinv + Cinv := by noncomm_ring
      _ = Cinv * (D - 1) + Cinv := by rw [heq]
      _ = Cinv * D := by noncomm_ring
  have hB_eq : B = (A - 1) * Cinv + A * (Cinv * (D - 1)) := by
    calc
      B = (B * C) * Cinv := by rw [mul_assoc, hCinv, mul_one]
      _ = (A * Dᵀ - 1) * Cinv := by rw [hBC]
      _ = A * (Dᵀ * Cinv) - Cinv := by noncomm_ring
      _ = A * (Cinv * D) - Cinv := by rw [hDtCinv]
      _ = (A - 1) * Cinv + A * (Cinv * (D - 1)) := by noncomm_ring
  rw [← hMblocks, upperSymplecticShear_mul_eq_fromBlocks, mul_upperSymplecticShear_eq_fromBlocks]
  simp only [toBlocks₁₁_lowerSymplecticShear, toBlocks₁₂_lowerSymplecticShear,
    toBlocks₂₁_lowerSymplecticShear, toBlocks₂₂_lowerSymplecticShear, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, zero_add, mul_one]
  refine fromBlocks_inj.mpr ⟨?_, ?_, rfl, ?_⟩
  · calc
      A = 1 + (A - 1) * (Cinv * C) := by rw [hleft]; noncomm_ring
      _ = 1 + (A - 1) * Cinv * C := by noncomm_ring
  · rw [hB_eq]
    calc
      (A - 1) * Cinv + A * (Cinv * (D - 1)) =
          (A - 1) * Cinv + (1 + (A - 1) * (Cinv * C)) * (Cinv * (D - 1)) := by
            rw [hleft]; noncomm_ring
      _ = (1 + (A - 1) * Cinv * C) * (Cinv * (D - 1)) + (A - 1) * Cinv := by noncomm_ring
  · calc
      D = (C * Cinv) * (D - 1) + 1 := by rw [hCinv]; noncomm_ring
      _ = C * (Cinv * (D - 1)) + 1 := by noncomm_ring

/-- **Explicit `lul` factorization formula**: if $M \in \mathrm{symplecticGroup}\, l\, R$ has a
symmetric upper-right block $B = M_{12}$ with right inverse $B_{\mathrm{inv}}$
($B B_{\mathrm{inv}} = 1$), then $C_1 = (M_{22} - 1) B_{\mathrm{inv}}$ and
$C_2 = B_{\mathrm{inv}} (M_{11} - 1)$ are symmetric and $M = l(C_1) u(B) l(C_2)$. -/
theorem lul_of_isSymm_toBlocks₁₂ {M : Matrix (l ⊕ l) (l ⊕ l) R}
    (hM : M ∈ symplecticGroup l R) (hB : M.toBlocks₁₂.IsSymm)
    {Binv : Matrix l l R} (hBinv : M.toBlocks₁₂ * Binv = 1) :
    ((M.toBlocks₂₂ - 1) * Binv).IsSymm ∧
      (Binv * (M.toBlocks₁₁ - 1)).IsSymm ∧
      M = lowerSymplecticShear ((M.toBlocks₂₂ - 1) * Binv) *
        upperSymplecticShear M.toBlocks₁₂ *
        lowerSymplecticShear (Binv * (M.toBlocks₁₁ - 1)) := by
  have hBinv_symm : Binv.IsSymm := isSymm_of_mul_eq_one hB hBinv
  have hMt₁₁ : Mᵀ.toBlocks₁₁ = M.toBlocks₁₁ᵀ := by
    conv_lhs => rw [← M.fromBlocks_toBlocks]; simp [fromBlocks_transpose]
  have hMt₂₁ : Mᵀ.toBlocks₂₁ = M.toBlocks₁₂ := by
    conv_lhs => rw [← M.fromBlocks_toBlocks]; simp [fromBlocks_transpose, hB.eq]
  have hMt₂₂ : Mᵀ.toBlocks₂₂ = M.toBlocks₂₂ᵀ := by
    conv_lhs => rw [← M.fromBlocks_toBlocks]; simp [fromBlocks_transpose]
  obtain ⟨h₁, h₂, hfac⟩ :=
    ulu_of_isSymm_toBlocks₂₁ (transpose_mem hM) (hMt₂₁ ▸ hB) (hMt₂₁ ▸ hBinv)
  rw [hMt₁₁] at h₁; rw [hMt₂₂] at h₂; rw [hMt₁₁, hMt₂₁, hMt₂₂] at hfac
  have heq₁ : ((M.toBlocks₁₁ᵀ - 1) * Binv)ᵀ = Binv * (M.toBlocks₁₁ - 1) := by
    simp [transpose_mul, transpose_sub, hBinv_symm.eq]
  have heq₂ : (Binv * (M.toBlocks₂₂ᵀ - 1))ᵀ = (M.toBlocks₂₂ - 1) * Binv := by
    simp [transpose_mul, transpose_sub, hBinv_symm.eq]
  refine ⟨heq₂ ▸ h₂.transpose, heq₁ ▸ h₁.transpose, ?_⟩
  simpa [transpose_mul, mul_assoc, hB.eq, heq₁, heq₂] using congrArg Matrix.transpose hfac

/-- If $M \in \mathrm{symplecticGroup}\, l\, R$ has a symmetric unit lower-left block $M_{21}$,
then $M$ factors as `upperSymplecticShear B₁ * lowerSymplecticShear C * upperSymplecticShear B₂`
with $B_1, C, B_2$ symmetric. -/
theorem exists_ulu_of_isSymm_of_isUnit_toBlocks₂₁ {M : Matrix (l ⊕ l) (l ⊕ l) R}
    (hM : M ∈ symplecticGroup l R) (hC : M.toBlocks₂₁.IsSymm) (hu : IsUnit M.toBlocks₂₁) :
    ∃ B₁ C B₂ : Matrix l l R, B₁.IsSymm ∧ C.IsSymm ∧ B₂.IsSymm ∧
      M = upperSymplecticShear B₁ * lowerSymplecticShear C * upperSymplecticShear B₂ := by
  obtain ⟨u, hu_eq⟩ := hu
  obtain ⟨hB₁, hB₂, hfac⟩ := ulu_of_isSymm_toBlocks₂₁ hM hC (hu_eq ▸ u.val_inv)
  exact ⟨_, M.toBlocks₂₁, _, hB₁, hC, hB₂, hfac⟩

/-- If $M \in \mathrm{symplecticGroup}\, l\, R$ has a symmetric unit upper-right block $M_{12}$,
then $M$ factors as `lowerSymplecticShear C₁ * upperSymplecticShear B * lowerSymplecticShear C₂`
with $C_1, B, C_2$ symmetric. -/
theorem exists_lul_of_isSymm_of_isUnit_toBlocks₁₂ {M : Matrix (l ⊕ l) (l ⊕ l) R}
    (hM : M ∈ symplecticGroup l R) (hB : M.toBlocks₁₂.IsSymm) (hu : IsUnit M.toBlocks₁₂) :
    ∃ C₁ B C₂ : Matrix l l R, C₁.IsSymm ∧ B.IsSymm ∧ C₂.IsSymm ∧
      M = lowerSymplecticShear C₁ * upperSymplecticShear B * lowerSymplecticShear C₂ := by
  obtain ⟨u, hu_eq⟩ := hu
  obtain ⟨hC₁, hC₂, hfac⟩ := lul_of_isSymm_toBlocks₁₂ hM hB (hu_eq ▸ u.val_inv)
  exact ⟨_, M.toBlocks₁₂, _, hC₁, hB, hC₂, hfac⟩

/-- Symplectic witness for the Levi block-diagonal length-$3$ obstruction: whenever $|l| \ge 2$ and
$R$ is nontrivial, there exists a block-diagonal symplectic matrix in `Matrix.symplecticGroup l R`
with no symplectic shear factorization of length at most $3$. -/
theorem exists_mem_fromBlocks_diagonal_not_hasSymplecticShearFactorization_three
    [Nontrivial R] (hl : 2 ≤ Fintype.card l) :
    ∃ A D : Matrix l l R,
      fromBlocks A 0 0 D ∈ symplecticGroup l R ∧
        ¬ HasSymplecticShearFactorization 3 (fromBlocks A 0 0 D) := by
  have : Nontrivial l := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i, j, hij⟩ := exists_pair_ne l
  refine ⟨transvection i j 1, transvection j i (-1),
    SymplecticGroup.fromBlocks_diagonal_mem_iff.mpr ?_,
    not_hasSymplecticShearFactorization_three_fromBlocks_diagonal ?_⟩
  · have hAt : (transvection i j (1 : R))ᵀ = transvection j i 1 := by simp [transvection]
    rw [hAt, transvection_mul_transvection_same j i hij.symm]; simp
  · intro hA1
    have hij_eq := congrFun (congrFun hA1 i) j
    have h1 : transvection i j (1 : R) i j = 1 := by simp [transvection, hij]
    rw [h1, one_apply_ne hij] at hij_eq
    exact one_ne_zero hij_eq

/-- **Anti-diagonal length-$4$ obstruction**: if an anti-diagonal symplectic block matrix
$\mathrm{fromBlocks}\, 0\, B\, C\, 0 \in \mathrm{symplecticGroup}\, l\, R$ has a non-symmetric
lower-left block $C$, then it admits no symplectic shear factorization of length at most $4$. -/
theorem not_hasSymplecticShearFactorization_four_fromBlocks_antiDiag
    {B C : Matrix l l R} (hM : fromBlocks 0 B C 0 ∈ symplecticGroup l R) (hC : ¬ C.IsSymm) :
    ¬ HasSymplecticShearFactorization 4 (fromBlocks 0 B C 0) := by
  intro h
  rcases exists_isSymm_sub_mul_of_hasSymplecticShearFactorization_four h with
    ⟨Y, -, hCY⟩ | ⟨X, -, hBX⟩
  · simp only [toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₁₁, mul_zero, sub_zero] at hCY
    exact hC hCY
  · simp only [toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₂, mul_zero, sub_zero] at hBX
    have hCB : Cᵀ * (-B) = 1 := by simpa using (fromBlocks_mem_iff.mp hM).2.2
    have hBC : (-B) * C = 1 := by
      simpa [transpose_mul, hBX.eq] using congrArg Matrix.transpose hCB
    exact hC (isSymm_of_mul_eq_one hBX.neg hBC)

/-- **Existence of symplectic matrices requiring at least $5$ shears**: over any nontrivial
commutative ring $R$ and finite index type $l$ with $|l| \ge 2$, there exists
$M \in \mathrm{symplecticGroup}\, l\, R$ that admits no symplectic shear factorization of length
at most $4$. -/
theorem exists_mem_not_hasSymplecticShearFactorization_four_of_two_le_card
    [Nontrivial R] (hl : 2 ≤ Fintype.card l) :
    ∃ M ∈ symplecticGroup l R, ¬ HasSymplecticShearFactorization 4 M := by
  have : Nontrivial l := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i, j, hij⟩ := exists_pair_ne l
  set C : Matrix l l R := transvection i j 1
  set B : Matrix l l R := -transvection j i (-1)
  have hmem : fromBlocks 0 B C 0 ∈ symplecticGroup l R := by
    rw [fromBlocks_mem_iff]
    have hCt : Cᵀ = transvection j i 1 := by simp [C, transvection]
    refine ⟨by simp, by simp, ?_⟩
    rw [hCt]
    simp [B, transvection_mul_transvection_same j i hij.symm]
  have hC : ¬ C.IsSymm := by
    intro hCsym
    have hij_eq := hCsym.apply i j
    have h1 : C i j = 1 := by simp [C, transvection, hij]
    have h0 : C j i = 0 := by simp [C, transvection, hij.symm]
    rw [h0, h1] at hij_eq
    exact zero_ne_one hij_eq
  exact ⟨fromBlocks 0 B C 0, hmem,
    not_hasSymplecticShearFactorization_four_fromBlocks_antiDiag hmem hC⟩

end CommRing

end SymplecticGroup

end
