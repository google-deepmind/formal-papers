module

public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.LinearAlgebra.Matrix.UnitaryTransvection

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Symplectic Transvections, Rank Lower Bounds, and the Isotropic-Defect Obstruction

This module develops symplectic transvections on `l ⊕ l`, the transvection word-length filtration
and length function on `Matrix (l ⊕ l) (l ⊕ l) R`, the subadditive rank lower bound
`rank (M - 1) ≤ k`, the characteristic-free Dieudonné–Callan isotropic-defect obstruction forcing
`rank (M - 1) + 1 ≤ k` whenever `M ≠ 1` satisfies `x ⬝ᵥ (J l K *ᵥ (M *ᵥ x)) = 0` for all `x`, and
exact 3-transvection sharpness witnesses in both characteristic `≠ 2` and characteristic `2`.

## Main declarations

- `Matrix.dotProduct_J_mulVec_self`, `Matrix.dotProduct_J_mulVec_comm`: alternating and
  skew-symmetric identities for the canonical symplectic form `x ⬝ᵥ (J l R *ᵥ y)`.
- `Matrix.symplecticTransvection`: the symplectic transvection `1 + c • vecMulVec v (v ᵥ* J l R)`
  built as `(J l R).unitaryTransvection (RingHom.id R) v c`, together with its action, one-parameter
  addition, inversion, rescaling, symplectic membership, determinant, conjugation, and coordinate
  block-shear laws.
- `Matrix.IsSymplecticTransvection`, `Matrix.HasSymplecticTransvectionFactorization`,
  `Matrix.symplecticTransvectionLength`: the transvection predicate, bounded-length factorization
  filtration, and minimal transvection word length, together with nontrivial positive and negative
  separation witnesses inside `Matrix.symplecticGroup l R`.
- `Matrix.rank_sub_one_le_of_hasSymplecticTransvectionFactorization`,
  `Matrix.rank_sub_one_le_symplecticTransvectionLength`,
  `Matrix.rank_sub_one_add_one_le_of_forall_dotProduct_J_mulVec_eq_zero`,
  `Matrix.rank_sub_one_add_one_le_symplecticTransvectionLength`: the rank lower bound and the
  characteristic-free Dieudonné–Callan isotropic-defect obstruction over any field.
- `Matrix.rank_neg_one_sub_one`,
  `Matrix.two_mul_card_add_one_le_of_hasSymplecticTransvectionFactorization_neg_one`,
  `Matrix.symplecticTransvection_mul_three_eq_neg_one`,
  `Matrix.symplecticTransvectionLength_neg_one_of_unique`: central involution rank, `2n + 1`
  transvection lower bound in characteristic `≠ 2`, and exact 3-transvection sharpness at `n = 1`.
- `Matrix.symplecticTransvection_sumElim_single_add_mul`,
  `Matrix.rank_fromBlocks_one_single_add_single_sub_one`,
  `Matrix.dotProduct_J_mulVec_fromBlocks_one_single_add_single_eq_zero`,
  `Matrix.symplecticTransvectionLength_fromBlocks_one_single_add_single`: off-diagonal block-shear
  3-transvection identity and characteristic-2 isotropic-defect sharpness witness of length `3`.

## References

* Yongsheng Chen, Wei Guo, Qi Tang, Xinghui Zhong, *Reduced-order modeling of Hamiltonian
  dynamics based on symplectic neural networks*, arXiv:2508.11911 (2025) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace Matrix

section SymplecticTransvection

variable {l R : Type*} [Fintype l] [DecidableEq l] [CommRing R]

private lemma vecMul_J_inl (v : l ⊕ l → R) (i : l) :
    (v ᵥ* J l R) (Sum.inl i) = v (Sum.inr i) := by
  simp [vecMul, dotProduct, Fintype.sum_sum_type, J, Matrix.one_apply]

private lemma vecMul_J_inr (v : l ⊕ l → R) (i : l) :
    (v ᵥ* J l R) (Sum.inr i) = -v (Sum.inl i) := by
  simp [vecMul, dotProduct, Fintype.sum_sum_type, J, Matrix.one_apply]

private lemma sumElim_vecMul_J (p q : l → R) :
    Sum.elim p q ᵥ* J l R = Sum.elim q (-p) := by
  ext x
  rcases x with i | i
  · exact vecMul_J_inl (Sum.elim p q) i
  · exact vecMul_J_inr (Sum.elim p q) i

/-- The canonical symplectic bilinear form `x ⬝ᵥ (J l R *ᵥ y)` is alternating in every
characteristic: `v ⬝ᵥ (J l R *ᵥ v) = 0`. -/
@[simp]
theorem dotProduct_J_mulVec_self (v : l ⊕ l → R) : v ⬝ᵥ (J l R *ᵥ v) = 0 := by
  simp [dotProduct, Fintype.sum_sum_type, J, fromBlocks_mulVec, neg_mulVec, Function.comp_def,
    mul_comm]

/-- The canonical symplectic bilinear form `x ⬝ᵥ (J l R *ᵥ y)` is skew-symmetric:
`x ⬝ᵥ (J l R *ᵥ y) = -(y ⬝ᵥ (J l R *ᵥ x))`. -/
theorem dotProduct_J_mulVec_comm (x y : l ⊕ l → R) :
    x ⬝ᵥ (J l R *ᵥ y) = -(y ⬝ᵥ (J l R *ᵥ x)) := by
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, J_transpose, neg_mulVec,
    dotProduct_neg]

/-- The symplectic transvection `τ_{v,c} = 1 + c • vecMulVec v (v ᵥ* J l R)` along `v : l ⊕ l → R`
with scalar parameter `c : R`, defined as `(J l R).unitaryTransvection (RingHom.id R) v c`. -/
def symplecticTransvection (v : l ⊕ l → R) (c : R) : Matrix (l ⊕ l) (l ⊕ l) R :=
  (J l R).unitaryTransvection (RingHom.id R) v c

/-- Definitional unfolding of `Matrix.symplecticTransvection` in terms of
`Matrix.unitaryTransvection`. -/
theorem symplecticTransvection_def (v : l ⊕ l → R) (c : R) :
    symplecticTransvection v c = (J l R).unitaryTransvection (RingHom.id R) v c :=
  rfl

/-- Explicit rank-one perturbation formula `1 + c • vecMulVec v (v ᵥ* J l R)` for
`Matrix.symplecticTransvection`. -/
theorem symplecticTransvection_eq_one_add (v : l ⊕ l → R) (c : R) :
    symplecticTransvection v c = 1 + c • vecMulVec v (v ᵥ* J l R) := by
  rw [symplecticTransvection_def, unitaryTransvection_def, RingHom.coe_id, Function.id_comp]

/-- The symplectic transvection with zero scalar parameter is the identity matrix. -/
@[simp]
theorem symplecticTransvection_zero_right (v : l ⊕ l → R) :
    symplecticTransvection v (0 : R) = 1 := by
  rw [symplecticTransvection_def, unitaryTransvection_zero]

/-- The symplectic transvection along the zero vector is the identity matrix. -/
@[simp]
theorem symplecticTransvection_zero_left (c : R) :
    symplecticTransvection (0 : l ⊕ l → R) c = 1 := by
  simp [symplecticTransvection_eq_one_add]

/-- Matrix-vector action of a symplectic transvection:
`symplecticTransvection v c *ᵥ x = x + (c * (v ⬝ᵥ (J l R *ᵥ x))) • v`. -/
theorem symplecticTransvection_mulVec (v : l ⊕ l → R) (c : R) (x : l ⊕ l → R) :
    symplecticTransvection v c *ᵥ x = x + (c * (v ⬝ᵥ (J l R *ᵥ x))) • v := by
  rw [symplecticTransvection_def, unitaryTransvection_mulVec, RingHom.coe_id, Function.id_comp]

/-- Multiplying two symplectic transvections along the same direction adds their scalar parameters:
`symplecticTransvection v a * symplecticTransvection v b = symplecticTransvection v (a + b)`. -/
theorem symplecticTransvection_mul_same (v : l ⊕ l → R) (a b : R) :
    symplecticTransvection v a * symplecticTransvection v b = symplecticTransvection v (a + b) := by
  rw [symplecticTransvection_def, symplecticTransvection_def, symplecticTransvection_def,
    unitaryTransvection_mul_unitaryTransvection]
  rw [RingHom.coe_id, Function.id_comp, dotProduct_J_mulVec_self]

/-- The nonsingular inverse of `symplecticTransvection v c` negates its scalar parameter. -/
@[simp]
theorem symplecticTransvection_inv (v : l ⊕ l → R) (c : R) :
    (symplecticTransvection v c)⁻¹ = symplecticTransvection v (-c) := by
  refine inv_eq_right_inv ?_
  rw [symplecticTransvection_mul_same, add_neg_cancel, symplecticTransvection_zero_right]

/-- Scaling the direction vector of a symplectic transvection by `a` multiplies its parameter by
`a ^ 2`. -/
theorem symplecticTransvection_smul (a : R) (v : l ⊕ l → R) (c : R) :
    symplecticTransvection (a • v) c = symplecticTransvection v (a ^ 2 * c) := by
  rw [symplecticTransvection_def, symplecticTransvection_def, unitaryTransvection_smul,
    RingHom.id_apply]
  congr 1
  ring

/-- Every symplectic transvection belongs to `Matrix.symplecticGroup l R`. -/
theorem symplecticTransvection_mem_symplecticGroup (v : l ⊕ l → R) (c : R) :
    symplecticTransvection v c ∈ symplecticGroup l R := by
  rw [SymplecticGroup.mem_iff', symplecticTransvection_def]
  have h := transpose_map_unitaryTransvection_mul_mul_self (Q := J l R) (v := v)
    (σ := RingHom.id R) (fun _ ↦ rfl) (ε := -1)
    (by rw [RingHom.coe_id, map_id, J_transpose, neg_one_smul])
    (by rw [RingHom.coe_id, Function.id_comp, dotProduct_J_mulVec_self])
    (a := c) (by rw [RingHom.id_apply, neg_one_mul, add_neg_cancel])
  rwa [RingHom.coe_id, map_id] at h

/-- Every symplectic transvection has determinant `1`. -/
@[simp]
theorem det_symplecticTransvection (v : l ⊕ l → R) (c : R) :
    (symplecticTransvection v c).det = 1 := by
  rw [symplecticTransvection_def, det_unitaryTransvection]
  rw [RingHom.coe_id, Function.id_comp, dotProduct_J_mulVec_self]

/-- Equivariance of symplectic transvections under left multiplication by a symplectic matrix `g`:
`g * symplecticTransvection v c = symplecticTransvection (g *ᵥ v) c * g`. -/
theorem mul_symplecticTransvection_of_mem_symplecticGroup {g : Matrix (l ⊕ l) (l ⊕ l) R}
    (hg : g ∈ symplecticGroup l R) (v : l ⊕ l → R) (c : R) :
    g * symplecticTransvection v c = symplecticTransvection (g *ᵥ v) c * g := by
  have hmap : (g.map (RingHom.id R))ᵀ * J l R * g = J l R := by
    rw [RingHom.coe_id, map_id]
    exact SymplecticGroup.mem_iff'.mp hg
  rw [symplecticTransvection_def, symplecticTransvection_def, mul_unitaryTransvection hmap]

/-- Upper rank-one symmetric block shear represented as a symplectic transvection supported on the
first summand: `symplecticTransvection (Sum.elim u 0) (-c) = fromBlocks 1 (c • vecMulVec u u) 0 1`.
-/
theorem symplecticTransvection_inl (u : l → R) (c : R) :
    symplecticTransvection (Sum.elim u 0) (-c) = fromBlocks 1 (c • vecMulVec u u) 0 1 := by
  rw [symplecticTransvection_eq_one_add, sumElim_vecMul_J]
  ext a b
  rcases a with i | i <;> rcases b with j | j <;> simp [vecMulVec_apply, Matrix.one_apply]

/-- Lower rank-one symmetric block shear represented as a symplectic transvection supported on the
second summand: `symplecticTransvection (Sum.elim 0 w) c = fromBlocks 1 0 (c • vecMulVec w w) 1`. -/
theorem symplecticTransvection_inr (w : l → R) (c : R) :
    symplecticTransvection (Sum.elim 0 w) c = fromBlocks 1 0 (c • vecMulVec w w) 1 := by
  rw [symplecticTransvection_eq_one_add, sumElim_vecMul_J]
  ext a b
  rcases a with i | i <;> rcases b with j | j <;> simp [vecMulVec_apply, Matrix.one_apply]

/-! ### Symplectic transvection predicate and non-tautology witnesses -/

/-- A matrix `M : Matrix (l ⊕ l) (l ⊕ l) R` is a symplectic transvection if
`M = symplecticTransvection v c` for some vector `v : l ⊕ l → R` and scalar `c : R`. -/
def IsSymplecticTransvection (M : Matrix (l ⊕ l) (l ⊕ l) R) : Prop :=
  ∃ (v : l ⊕ l → R) (c : R), M = symplecticTransvection v c

/-- Definitional equality for `Matrix.IsSymplecticTransvection`. -/
theorem isSymplecticTransvection_def (M : Matrix (l ⊕ l) (l ⊕ l) R) :
    IsSymplecticTransvection M = ∃ (v : l ⊕ l → R) (c : R), M = symplecticTransvection v c :=
  rfl

/-- Unfolding equivalence for `Matrix.IsSymplecticTransvection`. -/
@[grind =]
theorem isSymplecticTransvection_iff {M : Matrix (l ⊕ l) (l ⊕ l) R} :
    IsSymplecticTransvection M ↔ ∃ (v : l ⊕ l → R) (c : R), M = symplecticTransvection v c :=
  Iff.rfl

/-- The identity matrix is a symplectic transvection. -/
@[simp]
theorem isSymplecticTransvection_one :
    IsSymplecticTransvection (1 : Matrix (l ⊕ l) (l ⊕ l) R) :=
  ⟨0, 0, (symplecticTransvection_zero_right 0).symm⟩

/-- Every `symplecticTransvection v c` satisfies `IsSymplecticTransvection`. -/
@[simp]
theorem isSymplecticTransvection_symplecticTransvection (v : l ⊕ l → R) (c : R) :
    IsSymplecticTransvection (symplecticTransvection v c) :=
  ⟨v, c, rfl⟩

/-- Every matrix satisfying `IsSymplecticTransvection` belongs to `Matrix.symplecticGroup l R`. -/
theorem IsSymplecticTransvection.mem_symplecticGroup {M : Matrix (l ⊕ l) (l ⊕ l) R}
    (h : IsSymplecticTransvection M) : M ∈ symplecticGroup l R := by
  obtain ⟨v, c, rfl⟩ := h
  exact symplecticTransvection_mem_symplecticGroup v c

/-- The nonsingular inverse of a symplectic transvection is again a symplectic transvection. -/
theorem IsSymplecticTransvection.inv {M : Matrix (l ⊕ l) (l ⊕ l) R}
    (h : IsSymplecticTransvection M) : IsSymplecticTransvection M⁻¹ := by
  obtain ⟨v, c, rfl⟩ := h
  exact ⟨v, -c, symplecticTransvection_inv v c⟩

/-- The block matrix `fromBlocks 0 (-1) 1 1` belongs to `Matrix.symplecticGroup l R` over any
commutative ring. -/
theorem fromBlocks_zero_neg_one_one_one_mem_symplecticGroup :
    fromBlocks (0 : Matrix l l R) (-1) 1 1 ∈ symplecticGroup l R := by
  rw [SymplecticGroup.fromBlocks_mem_iff]
  simp

/-- Non-tautology witness: on any nonempty index type `l` and nontrivial commutative ring `R`, the
symplectic matrix `fromBlocks 0 (-1) 1 1` is not a single symplectic transvection. -/
theorem not_isSymplecticTransvection_fromBlocks_zero_neg_one_one_one [Nonempty l] [Nontrivial R] :
    ¬ IsSymplecticTransvection (fromBlocks (0 : Matrix l l R) (-1) 1 1) := by
  rintro ⟨v, c, h⟩
  obtain ⟨i⟩ := ‹Nonempty l›
  rw [symplecticTransvection_eq_one_add] at h
  have h₁ := congrFun (congrFun h (Sum.inl i)) (Sum.inl i)
  have h₂ := congrFun (congrFun h (Sum.inr i)) (Sum.inr i)
  simp only [fromBlocks_apply₁₁, fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.add_apply,
    one_apply_eq, Matrix.smul_apply, vecMulVec_apply, vecMul_J_inl, vecMul_J_inr,
    smul_eq_mul] at h₁ h₂
  have h10 : (1 : R) = 0 := by
    calc
      (1 : R) = (1 + c * (v (Sum.inl i) * v (Sum.inr i))) +
          (1 + c * (v (Sum.inr i) * -v (Sum.inl i))) - (0 + 1) := by ring
      _ = 0 + 1 - (0 + 1) := by rw [← h₁, ← h₂]
      _ = 0 := by ring
  exact one_ne_zero h10

/-- Existential negative witness: on any nonempty index type `l` and nontrivial commutative ring
`R`, there exists an element of `Matrix.symplecticGroup l R` that is not a symplectic transvection.
-/
theorem exists_mem_symplecticGroup_not_isSymplecticTransvection [Nonempty l] [Nontrivial R] :
    ∃ M ∈ symplecticGroup l R, ¬ IsSymplecticTransvection M :=
  ⟨fromBlocks 0 (-1) 1 1, fromBlocks_zero_neg_one_one_one_mem_symplecticGroup,
    not_isSymplecticTransvection_fromBlocks_zero_neg_one_one_one⟩

/-- Existential positive non-identity witness: on any nonempty index type `l` and nontrivial
commutative ring `R`, there exists a non-identity symplectic transvection in
`Matrix.symplecticGroup l R`. -/
theorem exists_mem_symplecticGroup_isSymplecticTransvection_ne_one [Nonempty l] [Nontrivial R] :
    ∃ M ∈ symplecticGroup l R, IsSymplecticTransvection M ∧ M ≠ 1 := by
  obtain ⟨i⟩ := ‹Nonempty l›
  refine ⟨symplecticTransvection (Sum.elim (Pi.single i 1) 0) (-1),
    symplecticTransvection_mem_symplecticGroup _ _, ⟨_, _, rfl⟩, fun h ↦ ?_⟩
  have hij := congrFun (congrFun h (Sum.inl i)) (Sum.inr i)
  rw [symplecticTransvection_inl] at hij
  simp [vecMulVec_apply] at hij

/-! ### Bounded transvection factorizations and transvection word length -/

/-- `HasSymplecticTransvectionFactorization k M` holds when `M` is a product of at most `k`
symplectic transvections. -/
def HasSymplecticTransvectionFactorization (k : ℕ) (M : Matrix (l ⊕ l) (l ⊕ l) R) : Prop :=
  ∃ L : List (Matrix (l ⊕ l) (l ⊕ l) R),
    L.length ≤ k ∧ (∀ T ∈ L, IsSymplecticTransvection T) ∧ L.prod = M

/-- Definitional equality for `Matrix.HasSymplecticTransvectionFactorization`. -/
theorem hasSymplecticTransvectionFactorization_def (k : ℕ) (M : Matrix (l ⊕ l) (l ⊕ l) R) :
    HasSymplecticTransvectionFactorization k M =
      (∃ L : List (Matrix (l ⊕ l) (l ⊕ l) R),
        L.length ≤ k ∧ (∀ T ∈ L, IsSymplecticTransvection T) ∧ L.prod = M) :=
  rfl

/-- Unfolding equivalence for `Matrix.HasSymplecticTransvectionFactorization`. -/
@[grind =]
theorem hasSymplecticTransvectionFactorization_iff {k : ℕ} {M : Matrix (l ⊕ l) (l ⊕ l) R} :
    HasSymplecticTransvectionFactorization k M ↔
      ∃ L : List (Matrix (l ⊕ l) (l ⊕ l) R),
        L.length ≤ k ∧ (∀ T ∈ L, IsSymplecticTransvection T) ∧ L.prod = M :=
  Iff.rfl

/-- A matrix admits a symplectic transvection factorization of length at most `0` if and only if
it is the identity matrix. -/
@[simp, grind =]
theorem hasSymplecticTransvectionFactorization_zero_iff {M : Matrix (l ⊕ l) (l ⊕ l) R} :
    HasSymplecticTransvectionFactorization 0 M ↔ M = 1 := by
  constructor
  · rintro ⟨L, hlen, -, rfl⟩
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen), List.prod_nil]
  · rintro rfl
    exact ⟨[], le_rfl, by simp, List.prod_nil⟩

/-- A matrix admits a symplectic transvection factorization of length at most `1` if and only if
it is a single symplectic transvection. -/
@[simp, grind =]
theorem hasSymplecticTransvectionFactorization_one_iff {M : Matrix (l ⊕ l) (l ⊕ l) R} :
    HasSymplecticTransvectionFactorization 1 M ↔ IsSymplecticTransvection M := by
  constructor
  · rintro ⟨L, hlen, hT, rfl⟩
    rcases L with _ | ⟨T, L'⟩
    · simp
    · have hL' : L' = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
      subst hL'
      simpa using hT T List.mem_cons_self
  · intro h
    exact ⟨[M], le_rfl, by simpa only [List.mem_singleton, forall_eq] using h, List.prod_singleton⟩

/-- Monotonicity of `HasSymplecticTransvectionFactorization` in the length bound `k`. -/
theorem HasSymplecticTransvectionFactorization.mono {k₁ k₂ : ℕ} {M : Matrix (l ⊕ l) (l ⊕ l) R}
    (h : HasSymplecticTransvectionFactorization k₁ M) (hle : k₁ ≤ k₂) :
    HasSymplecticTransvectionFactorization k₂ M := by
  obtain ⟨L, hlen, hT, hprod⟩ := h
  exact ⟨L, hlen.trans hle, hT, hprod⟩

/-- The identity matrix admits a symplectic transvection factorization of length at most `k` for
every `k : ℕ`. -/
theorem HasSymplecticTransvectionFactorization.one (k : ℕ) :
    HasSymplecticTransvectionFactorization k (1 : Matrix (l ⊕ l) (l ⊕ l) R) :=
  (hasSymplecticTransvectionFactorization_zero_iff.mpr rfl).mono (Nat.zero_le k)

/-- Submultiplicativity of bounded symplectic transvection factorizations under matrix
multiplication. -/
theorem HasSymplecticTransvectionFactorization.mul {k₁ k₂ : ℕ}
    {M₁ M₂ : Matrix (l ⊕ l) (l ⊕ l) R}
    (h₁ : HasSymplecticTransvectionFactorization k₁ M₁)
    (h₂ : HasSymplecticTransvectionFactorization k₂ M₂) :
    HasSymplecticTransvectionFactorization (k₁ + k₂) (M₁ * M₂) := by
  obtain ⟨L₁, hlen₁, hT₁, rfl⟩ := h₁
  obtain ⟨L₂, hlen₂, hT₂, rfl⟩ := h₂
  refine ⟨L₁ ++ L₂, ?_, ?_, List.prod_append⟩
  · rw [List.length_append]
    exact Nat.add_le_add hlen₁ hlen₂
  · intro T hT
    rcases List.mem_append.mp hT with hL₁ | hL₂
    · exact hT₁ T hL₁
    · exact hT₂ T hL₂

/-- Every matrix admitting a finite symplectic transvection factorization belongs to
`Matrix.symplecticGroup l R`. -/
theorem HasSymplecticTransvectionFactorization.mem_symplecticGroup {k : ℕ}
    {M : Matrix (l ⊕ l) (l ⊕ l) R} (h : HasSymplecticTransvectionFactorization k M) :
    M ∈ symplecticGroup l R := by
  obtain ⟨L, -, hT, rfl⟩ := h
  induction L with
  | nil => exact (symplecticGroup l R).one_mem
  | cons T L' ih =>
    rw [List.prod_cons]
    exact (symplecticGroup l R).mul_mem (hT T List.mem_cons_self).mem_symplecticGroup
      (ih fun X hX ↦ hT X (List.mem_cons_of_mem T hX))

private lemma reverse_map_inv_prod_mul_prod :
    ∀ {L : List (Matrix (l ⊕ l) (l ⊕ l) R)},
      (∀ T ∈ L, IsSymplecticTransvection T) → (L.reverse.map (·⁻¹)).prod * L.prod = 1
  | [], _ => by simp
  | T :: L', hT => by
    obtain ⟨v, c, rfl⟩ := hT T List.mem_cons_self
    have hinv : (symplecticTransvection v c)⁻¹ * symplecticTransvection v c = 1 := by
      rw [symplecticTransvection_inv, symplecticTransvection_mul_same, neg_add_cancel,
        symplecticTransvection_zero_right]
    rw [List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, List.prod_cons, Matrix.mul_assoc,
      ← Matrix.mul_assoc (symplecticTransvection v c)⁻¹, hinv, Matrix.one_mul]
    exact reverse_map_inv_prod_mul_prod fun X hX ↦ hT X (List.mem_cons_of_mem _ hX)

/-- Closure of `HasSymplecticTransvectionFactorization k` under nonsingular matrix inversion. -/
theorem HasSymplecticTransvectionFactorization.inv {k : ℕ} {M : Matrix (l ⊕ l) (l ⊕ l) R}
    (h : HasSymplecticTransvectionFactorization k M) :
    HasSymplecticTransvectionFactorization k M⁻¹ := by
  obtain ⟨L, hlen, hT, rfl⟩ := h
  refine ⟨L.reverse.map (·⁻¹), ?_, ?_, ?_⟩
  · simpa using hlen
  · intro X hX
    obtain ⟨T, hTL, rfl⟩ := List.mem_map.mp hX
    exact (hT T (List.mem_reverse.mp hTL)).inv
  · exact (inv_eq_left_inv (reverse_map_inv_prod_mul_prod hT)).symm

/-- Minimal number of symplectic transvections whose product equals `M`, defined as
`sInf {k : ℕ | HasSymplecticTransvectionFactorization k M}` (defaulting to `0` if no finite
transvection factorization exists). -/
noncomputable def symplecticTransvectionLength (M : Matrix (l ⊕ l) (l ⊕ l) R) : ℕ :=
  sInf {k : ℕ | HasSymplecticTransvectionFactorization k M}

/-- Definitional equality for `Matrix.symplecticTransvectionLength`. -/
theorem symplecticTransvectionLength_def (M : Matrix (l ⊕ l) (l ⊕ l) R) :
    symplecticTransvectionLength M = sInf {k : ℕ | HasSymplecticTransvectionFactorization k M} :=
  rfl

/-- Any valid factorization bound `k` is an upper bound on `symplecticTransvectionLength M`. -/
theorem symplecticTransvectionLength_le {k : ℕ} {M : Matrix (l ⊕ l) (l ⊕ l) R}
    (h : HasSymplecticTransvectionFactorization k M) :
    symplecticTransvectionLength M ≤ k :=
  Nat.sInf_le h

/-- The identity matrix has symplectic transvection length `0`. -/
@[simp]
theorem symplecticTransvectionLength_one :
    symplecticTransvectionLength (1 : Matrix (l ⊕ l) (l ⊕ l) R) = 0 :=
  Nat.eq_zero_of_le_zero
    (symplecticTransvectionLength_le (HasSymplecticTransvectionFactorization.one 0))

/-- When `M` admits a finite symplectic transvection factorization, its minimal length realizes
`HasSymplecticTransvectionFactorization (symplecticTransvectionLength M) M`. -/
theorem hasSymplecticTransvectionFactorization_symplecticTransvectionLength
    {M : Matrix (l ⊕ l) (l ⊕ l) R} (h : ∃ k, HasSymplecticTransvectionFactorization k M) :
    HasSymplecticTransvectionFactorization (symplecticTransvectionLength M) M :=
  let ⟨k, hk⟩ := h
  Nat.sInf_mem (s := {n : ℕ | HasSymplecticTransvectionFactorization n M}) ⟨k, hk⟩

/-- Guarded order characterization of `symplecticTransvectionLength M ≤ k`. -/
theorem symplecticTransvectionLength_le_iff {k : ℕ} {M : Matrix (l ⊕ l) (l ⊕ l) R}
    (h : ∃ m, HasSymplecticTransvectionFactorization m M) :
    symplecticTransvectionLength M ≤ k ↔ HasSymplecticTransvectionFactorization k M :=
  ⟨(hasSymplecticTransvectionFactorization_symplecticTransvectionLength h).mono,
    symplecticTransvectionLength_le⟩

/-- Guarded exact-value characterization of `symplecticTransvectionLength M = k`. -/
theorem symplecticTransvectionLength_eq_iff {k : ℕ} {M : Matrix (l ⊕ l) (l ⊕ l) R}
    (h : ∃ m, HasSymplecticTransvectionFactorization m M) :
    symplecticTransvectionLength M = k ↔
      HasSymplecticTransvectionFactorization k M ∧
        ∀ m < k, ¬ HasSymplecticTransvectionFactorization m M := by
  constructor
  · rintro rfl
    refine ⟨hasSymplecticTransvectionFactorization_symplecticTransvectionLength h, ?_⟩
    intro m hm hfac
    exact hm.not_ge (symplecticTransvectionLength_le hfac)
  · rintro ⟨hk, hmin⟩
    refine le_antisymm (symplecticTransvectionLength_le hk) ?_
    by_contra hlt
    exact hmin (symplecticTransvectionLength M) (Nat.lt_of_not_le hlt)
      (hasSymplecticTransvectionFactorization_symplecticTransvectionLength h)

/-- Totalized-default guard: if `M` admits no finite symplectic transvection factorization, then
`symplecticTransvectionLength M = 0`. -/
theorem symplecticTransvectionLength_eq_zero_of_not_exists {M : Matrix (l ⊕ l) (l ⊕ l) R}
    (h : ¬ ∃ k, HasSymplecticTransvectionFactorization k M) :
    symplecticTransvectionLength M = 0 := by
  have hempty : {k : ℕ | HasSymplecticTransvectionFactorization k M} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun hk ↦ h ⟨k, hk⟩
  rw [symplecticTransvectionLength_def, hempty, Nat.sInf_empty]

end SymplecticTransvection

/-! ### Rank lower bound and the Dieudonné–Callan isotropic-defect obstruction -/

section RankAndIsotropicObstruction

variable {l K : Type*} [Fintype l] [DecidableEq l] [Field K]

/-- Every symplectic transvection `M` over a field satisfies `(M - 1).rank ≤ 1`. -/
theorem rank_sub_one_le_one_of_isSymplecticTransvection {M : Matrix (l ⊕ l) (l ⊕ l) K}
    (h : IsSymplecticTransvection M) : (M - 1).rank ≤ 1 := by
  obtain ⟨v, c, rfl⟩ := h
  rw [symplecticTransvection_eq_one_add, add_sub_cancel_left, ← smul_vecMulVec]
  exact rank_vecMulVec_le (c • v) (v ᵥ* J l K)

private lemma rank_prod_sub_one_le_length :
    ∀ {L : List (Matrix (l ⊕ l) (l ⊕ l) K)},
      (∀ T ∈ L, IsSymplecticTransvection T) → (L.prod - 1).rank ≤ L.length
  | [], _ => by simp
  | T :: L', hT => by
    rw [List.prod_cons, List.length_cons]
    have hdecomp : T * L'.prod - 1 = (T - 1) * L'.prod + (L'.prod - 1) := by
      rw [Matrix.sub_mul, Matrix.one_mul, sub_add_sub_cancel]
    rw [hdecomp]
    have h1 : ((T - 1) * L'.prod).rank ≤ 1 :=
      (rank_mul_le_left (T - 1) L'.prod).trans
        (rank_sub_one_le_one_of_isSymplecticTransvection (hT T List.mem_cons_self))
    have h2 : (L'.prod - 1).rank ≤ L'.length :=
      rank_prod_sub_one_le_length fun X hX ↦ hT X (List.mem_cons_of_mem T hX)
    have hadd := rank_add_le ((T - 1) * L'.prod) (L'.prod - 1)
    omega

/-- Subadditive rank lower bound: if `M` factors as a product of at most `k` symplectic
transvections over a field, then `(M - 1).rank ≤ k`. -/
theorem rank_sub_one_le_of_hasSymplecticTransvectionFactorization {k : ℕ}
    {M : Matrix (l ⊕ l) (l ⊕ l) K} (h : HasSymplecticTransvectionFactorization k M) :
    (M - 1).rank ≤ k := by
  obtain ⟨L, hlen, hT, rfl⟩ := h
  exact (rank_prod_sub_one_le_length hT).trans hlen

/-- Guarded rank lower bound on minimal transvection word length:
`(M - 1).rank ≤ symplecticTransvectionLength M`. -/
theorem rank_sub_one_le_symplecticTransvectionLength {M : Matrix (l ⊕ l) (l ⊕ l) K}
    (h : ∃ k, HasSymplecticTransvectionFactorization k M) :
    (M - 1).rank ≤ symplecticTransvectionLength M :=
  rank_sub_one_le_of_hasSymplecticTransvectionFactorization
    (hasSymplecticTransvectionFactorization_symplecticTransvectionLength h)

/-- **Dieudonné–Callan isotropic-defect obstruction** (valid in all characteristics, including
characteristic `2`): if `M ≠ 1` satisfies `x ⬝ᵥ (J l K *ᵥ (M *ᵥ x)) = 0` for every vector `x`
and admits a symplectic transvection factorization of length at most `k`, then
`(M - 1).rank + 1 ≤ k`. -/
theorem rank_sub_one_add_one_le_of_forall_dotProduct_J_mulVec_eq_zero {k : ℕ}
    {M : Matrix (l ⊕ l) (l ⊕ l) K} (hM : M ≠ 1)
    (hiso : ∀ x : l ⊕ l → K, x ⬝ᵥ (J l K *ᵥ (M *ᵥ x)) = 0)
    (hk : HasSymplecticTransvectionFactorization k M) :
    (M - 1).rank + 1 ≤ k := by
  by_contra hlt
  have hle : k ≤ (M - 1).rank := Nat.le_of_not_lt hlt
  obtain ⟨L, hlen, hT, hprod⟩ := hk
  rcases L with _ | ⟨T, L'⟩
  · exact hM hprod.symm
  · obtain ⟨v, c, rfl⟩ := hT T List.mem_cons_self
    set N := L'.prod
    have hN_fac : HasSymplecticTransvectionFactorization L'.length N :=
      ⟨L', le_rfl, fun X hX ↦ hT X (List.mem_cons_of_mem _ hX), rfl⟩
    have hN_rank : (N - 1).rank ≤ L'.length :=
      rank_sub_one_le_of_hasSymplecticTransvectionFactorization hN_fac
    have hrank_lt : (N - 1).rank < (M - 1).rank := by
      rw [List.length_cons] at hlen
      omega
    have hkerM := (M - 1).mulVecLin.finrank_range_add_finrank_ker
    have hkerN := (N - 1).mulVecLin.finrank_range_add_finrank_ker
    rw [Matrix.finrank_range_mulVecLin] at hkerM hkerN
    have hfinrank_lt :
        Module.finrank K (LinearMap.ker (M - 1).mulVecLin) <
          Module.finrank K (LinearMap.ker (N - 1).mulVecLin) := by
      omega
    have hnot_le : ¬ LinearMap.ker (N - 1).mulVecLin ≤ LinearMap.ker (M - 1).mulVecLin :=
      fun hsub ↦ hfinrank_lt.not_ge (Submodule.finrank_mono hsub)
    obtain ⟨x, hxN, hxM⟩ := not_le_iff_exists_mem_notMem.mp hnot_le
    have hxN_eq : N *ᵥ x = x := by
      simpa [LinearMap.mem_ker, sub_mulVec, sub_eq_zero] using hxN
    have hxM_ne : M *ᵥ x ≠ x := by
      simpa [LinearMap.mem_ker, sub_mulVec, sub_eq_zero] using hxM
    have hMx : M *ᵥ x = x + (c * (v ⬝ᵥ (J l K *ᵥ x))) • v := by
      rw [← hprod, List.prod_cons, ← mulVec_mulVec, hxN_eq, symplecticTransvection_mulVec]
    have hzero := hiso x
    rw [hMx, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, dotProduct_J_mulVec_self,
      dotProduct_J_mulVec_comm x v, zero_add, smul_eq_mul, mul_neg, neg_eq_zero] at hzero
    have hcoeff : c * (v ⬝ᵥ (J l K *ᵥ x)) = 0 := by
      rcases mul_eq_zero.mp hzero with hca | ha
      · exact hca
      · rw [ha, mul_zero]
    rw [hcoeff, zero_smul, add_zero] at hMx
    exact hxM_ne hMx

/-- Guarded isotropic-defect lower bound on minimal symplectic transvection length: if `M ≠ 1`
satisfies `x ⬝ᵥ (J l K *ᵥ (M *ᵥ x)) = 0` for all `x` and admits a finite transvection
factorization, then `(M - 1).rank + 1 ≤ symplecticTransvectionLength M`. -/
theorem rank_sub_one_add_one_le_symplecticTransvectionLength
    {M : Matrix (l ⊕ l) (l ⊕ l) K} (hM : M ≠ 1)
    (hiso : ∀ x : l ⊕ l → K, x ⬝ᵥ (J l K *ᵥ (M *ᵥ x)) = 0)
    (h : ∃ k, HasSymplecticTransvectionFactorization k M) :
    (M - 1).rank + 1 ≤ symplecticTransvectionLength M :=
  rank_sub_one_add_one_le_of_forall_dotProduct_J_mulVec_eq_zero hM hiso
    (hasSymplecticTransvectionFactorization_symplecticTransvectionLength h)

end RankAndIsotropicObstruction

/-! ### Sharpness of `rank (M - 1) + 1` in characteristic `≠ 2` and characteristic `2` -/

section SharpnessCharNeTwo

/-- Over a field `K` with `(2 : K) ≠ 0`, the central involution `-1` on `l ⊕ l` satisfies
`((-1 : Matrix (l ⊕ l) (l ⊕ l) K) - 1).rank = 2 * Fintype.card l`. -/
theorem rank_neg_one_sub_one {l K : Type*} [Fintype l] [DecidableEq l] [Field K]
    (h2 : (2 : K) ≠ 0) :
    ((-1 : Matrix (l ⊕ l) (l ⊕ l) K) - 1).rank = 2 * Fintype.card l := by
  have hsmul : (-1 : Matrix (l ⊕ l) (l ⊕ l) K) - 1 = (-2 : K) • 1 := by
    ext a b
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hneg2 : (-2 : K) ∈ nonZeroDivisors K :=
    mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.mpr h2)
  rw [hsmul, rank_smul_of_mem_nonZeroDivisors 1 hneg2, rank_one, Fintype.card_sum, two_mul]

/-- Over a field `K` with `(2 : K) ≠ 0` and nonempty `l`, every symplectic transvection
factorization of `-1` has length at least `2 * Fintype.card l + 1`. -/
theorem two_mul_card_add_one_le_of_hasSymplecticTransvectionFactorization_neg_one
    {l K : Type*} [Fintype l] [DecidableEq l] [Nonempty l] [Field K] {k : ℕ} (h2 : (2 : K) ≠ 0)
    (hk : HasSymplecticTransvectionFactorization k (-1 : Matrix (l ⊕ l) (l ⊕ l) K)) :
    2 * Fintype.card l + 1 ≤ k := by
  have hne : (-1 : Matrix (l ⊕ l) (l ⊕ l) K) ≠ 1 := by
    obtain ⟨i⟩ := ‹Nonempty l›
    intro h
    have hi := congrFun (congrFun h (Sum.inl i)) (Sum.inl i)
    simp only [Matrix.neg_apply, one_apply_eq] at hi
    exact h2 (by linear_combination -hi)
  have hiso : ∀ x : l ⊕ l → K, x ⬝ᵥ (J l K *ᵥ ((-1 : Matrix (l ⊕ l) (l ⊕ l) K) *ᵥ x)) = 0 := by
    intro x
    rw [neg_mulVec, one_mulVec, mulVec_neg, dotProduct_neg, dotProduct_J_mulVec_self, neg_zero]
  rw [← rank_neg_one_sub_one (l := l) h2]
  exact rank_sub_one_add_one_le_of_forall_dotProduct_J_mulVec_eq_zero hne hiso hk

/-- Over any commutative ring `R` and singleton index type `l`, `-1` is the exact product of three
symplectic transvections along `(1, 0)`, `(0, 1)`, and `(1, 1)` with parameters `-2`. -/
theorem symplecticTransvection_mul_three_eq_neg_one {l R : Type*} [Fintype l] [DecidableEq l]
    [Unique l] [CommRing R] :
    symplecticTransvection (Sum.elim (1 : l → R) 0) (-2) *
        symplecticTransvection (Sum.elim 0 (1 : l → R)) (-2) *
        symplecticTransvection (Sum.elim (1 : l → R) 1) (-2) =
      (-1 : Matrix (l ⊕ l) (l ⊕ l) R) := by
  ext a b
  simp only [symplecticTransvection_eq_one_add, sumElim_vecMul_J, Matrix.mul_apply,
    Fintype.sum_sum_type, Fintype.sum_unique, Matrix.add_apply, Matrix.smul_apply,
    vecMulVec_apply, Matrix.neg_apply, Matrix.one_apply]
  rcases a with i | i <;> rcases b with j | j <;>
    rw [Subsingleton.elim i default, Subsingleton.elim j default] <;>
    simp <;> ring

/-- Over any commutative ring `R` and singleton index type `l`, `-1` admits a symplectic
transvection factorization of length `3`. -/
theorem hasSymplecticTransvectionFactorization_three_neg_one {l R : Type*} [Fintype l]
    [DecidableEq l] [Unique l] [CommRing R] :
    HasSymplecticTransvectionFactorization 3 (-1 : Matrix (l ⊕ l) (l ⊕ l) R) := by
  refine ⟨[symplecticTransvection (Sum.elim (1 : l → R) 0) (-2),
      symplecticTransvection (Sum.elim 0 (1 : l → R)) (-2),
      symplecticTransvection (Sum.elim (1 : l → R) 1) (-2)], le_rfl, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro T (rfl | rfl | rfl) <;> exact ⟨_, _, rfl⟩
  · simp only [List.prod_cons, List.prod_nil, Matrix.mul_one, ← Matrix.mul_assoc]
    exact symplecticTransvection_mul_three_eq_neg_one

/-- Sharpness of `rank (M - 1) + 1` in characteristic `≠ 2`: over a field `K` with `(2 : K) ≠ 0`
and singleton index type `l`, the central involution `-1` has symplectic transvection length `3`.
-/
theorem symplecticTransvectionLength_neg_one_of_unique {l K : Type*} [Fintype l] [DecidableEq l]
    [Unique l] [Field K] (h2 : (2 : K) ≠ 0) :
    symplecticTransvectionLength (-1 : Matrix (l ⊕ l) (l ⊕ l) K) = 3 := by
  have hfac : HasSymplecticTransvectionFactorization 3 (-1 : Matrix (l ⊕ l) (l ⊕ l) K) :=
    hasSymplecticTransvectionFactorization_three_neg_one
  refine le_antisymm (symplecticTransvectionLength_le hfac) ?_
  have hlow := two_mul_card_add_one_le_of_hasSymplecticTransvectionFactorization_neg_one h2
    (hasSymplecticTransvectionFactorization_symplecticTransvectionLength ⟨3, hfac⟩)
  simpa [Fintype.card_unique] using hlow

end SharpnessCharNeTwo

section SharpnessCharTwo

private lemma vecMulVec_single_one {l R : Type*} [DecidableEq l] [CommRing R] (i j : l) :
    vecMulVec (Pi.single i (1 : R)) (Pi.single j 1) = single i j 1 := by
  ext a b
  rcases eq_or_ne a i with rfl | ha <;> rcases eq_or_ne b j with rfl | hb
  · simp [vecMulVec_apply]
  · simp [vecMulVec_apply, hb.symm]
  · simp [vecMulVec_apply, ha.symm]
  · simp [vecMulVec_apply, ha.symm]

private lemma fromBlocks_zero_vecMulVec {l R : Type*} [CommRing R] (u w : l → R) :
    (fromBlocks 0 (vecMulVec u w) 0 0 : Matrix (l ⊕ l) (l ⊕ l) R) =
      vecMulVec (Sum.elim u 0) (Sum.elim 0 w) := by
  ext a b
  rcases a with r | r <;> rcases b with c | c <;> simp [vecMulVec_apply]

private lemma dotProduct_single_one_mulVec {l R : Type*} [Fintype l] [DecidableEq l] [CommRing R]
    (i j : l) (q : l → R) :
    q ⬝ᵥ (single i j (1 : R) *ᵥ q) = q i * q j := by
  have hmv : single i j (1 : R) *ᵥ q = Pi.single i (q j) := by
    ext a
    rcases eq_or_ne a i with rfl | ha
    · rw [mulVec, dotProduct, Finset.sum_eq_single j]
      · simp
      · intro b _ hbj
        simp [hbj.symm]
      · simp
    · simp [mulVec, dotProduct, ha.symm]
  rw [hmv, dotProduct_single]

/-- Over any commutative ring `R` and indices `i, j : l`, the symmetric off-diagonal block shear
`fromBlocks 1 (single i j 1 + single j i 1) 0 1` factors as the product of three symplectic
transvections supported on the first summand. -/
theorem symplecticTransvection_sumElim_single_add_mul {l R : Type*} [Fintype l] [DecidableEq l]
    [CommRing R] (i j : l) :
    symplecticTransvection (Sum.elim (Pi.single i 1 + Pi.single j 1) 0) (-1) *
        symplecticTransvection (Sum.elim (Pi.single i 1) 0) 1 *
        symplecticTransvection (Sum.elim (Pi.single j 1) 0) 1 =
      fromBlocks 1 (single i j (1 : R) + single j i 1) 0 1 := by
  have h₁ := symplecticTransvection_inl (Pi.single i (1 : R) + Pi.single j 1) (1 : R)
  have h₂ := symplecticTransvection_inl (Pi.single i (1 : R)) (-1 : R)
  have h₃ := symplecticTransvection_inl (Pi.single j (1 : R)) (-1 : R)
  rw [neg_neg] at h₂ h₃
  rw [h₁, h₂, h₃, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    one_smul, neg_one_smul]
  congr 1
  rw [add_vecMulVec, vecMulVec_add, vecMulVec_add]
  simp_rw [vecMulVec_single_one]
  abel

/-- Over any commutative ring `R` and indices `i, j : l`, the block shear
`fromBlocks 1 (single i j 1 + single j i 1) 0 1` admits a symplectic transvection factorization
of length `3`. -/
theorem hasSymplecticTransvectionFactorization_three_fromBlocks_single_add_single
    {l R : Type*} [Fintype l] [DecidableEq l] [CommRing R] (i j : l) :
    HasSymplecticTransvectionFactorization 3
      (fromBlocks 1 (single i j (1 : R) + single j i 1) 0 1) := by
  refine ⟨[symplecticTransvection (Sum.elim (Pi.single i 1 + Pi.single j 1) 0) (-1),
      symplecticTransvection (Sum.elim (Pi.single i 1) 0) 1,
      symplecticTransvection (Sum.elim (Pi.single j 1) 0) 1], le_rfl, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro T (rfl | rfl | rfl) <;> exact ⟨_, _, rfl⟩
  · simp only [List.prod_cons, List.prod_nil, Matrix.mul_one, ← Matrix.mul_assoc]
    exact symplecticTransvection_sumElim_single_add_mul i j

/-- Over any field `K` and distinct indices `i ≠ j` in `l`, the off-diagonal block shear
`M = fromBlocks 1 (single i j 1 + single j i 1) 0 1` satisfies `(M - 1).rank = 2`. -/
theorem rank_fromBlocks_one_single_add_single_sub_one {l K : Type*} [Finite l] [DecidableEq l]
    [Field K] {i j : l} (hij : i ≠ j) :
    ((fromBlocks 1 (single i j (1 : K) + single j i 1) 0 1 :
        Matrix (l ⊕ l) (l ⊕ l) K) - 1).rank = 2 := by
  have := Fintype.ofFinite l
  set M : Matrix (l ⊕ l) (l ⊕ l) K := fromBlocks 1 (single i j (1 : K) + single j i 1) 0 1
  refine le_antisymm ?_ ?_
  · have hdecomp : M - 1 =
        vecMulVec (Sum.elim (Pi.single i (1 : K)) 0) (Sum.elim 0 (Pi.single j 1)) +
          vecMulVec (Sum.elim (Pi.single j 1) 0) (Sum.elim 0 (Pi.single i 1)) := by
      rw [← fromBlocks_zero_vecMulVec, ← fromBlocks_zero_vecMulVec, vecMulVec_single_one,
        vecMulVec_single_one]
      ext a b
      rcases a with r | r <;> rcases b with c | c <;> simp [M, Matrix.one_apply]
    rw [hdecomp]
    exact (rank_add_le _ _).trans
      (Nat.add_le_add (rank_vecMulVec_le _ _) (rank_vecMulVec_le _ _))
  · let r : Fin 2 → l ⊕ l := fun b ↦ if b = 0 then Sum.inl i else Sum.inl j
    let c : Fin 2 → l ⊕ l := fun b ↦ if b = 0 then Sum.inr j else Sum.inr i
    have hsub : (M - 1).submatrix r c = (1 : Matrix (Fin 2) (Fin 2) K) := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [M, r, c, hij, hij.symm]
    calc
      2 = Fintype.card (Fin 2) := (Fintype.card_fin 2).symm
      _ = (1 : Matrix (Fin 2) (Fin 2) K).rank := rank_one.symm
      _ = ((M - 1).submatrix r c).rank := by rw [hsub]
      _ ≤ (M - 1).rank := rank_submatrix_le (M - 1) r c

/-- In characteristic `2`, the off-diagonal block shear
`M = fromBlocks 1 (single i j 1 + single j i 1) 0 1` has identically zero symplectic displacement
form: `x ⬝ᵥ (J l R *ᵥ (M *ᵥ x)) = 0` for all `x`. -/
theorem dotProduct_J_mulVec_fromBlocks_one_single_add_single_eq_zero {l R : Type*} [Fintype l]
    [DecidableEq l] [CommRing R] [CharP R 2] (i j : l) (x : l ⊕ l → R) :
    x ⬝ᵥ (J l R *ᵥ (fromBlocks 1 (single i j (1 : R) + single j i 1) 0 1 *ᵥ x)) = 0 := by
  set p : l → R := x ∘ Sum.inl
  set q : l → R := x ∘ Sum.inr
  set B : Matrix l l R := single i j 1 + single j i 1
  rw [fromBlocks_mulVec, J, fromBlocks_mulVec]
  simp only [Matrix.one_mulVec, Matrix.zero_mulVec, add_zero, zero_add, Matrix.neg_mulVec,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hdot : x ⬝ᵥ Sum.elim (-q) (p + B *ᵥ q) = p ⬝ᵥ (-q) + q ⬝ᵥ (p + B *ᵥ q) := by
    simp [p, q, dotProduct, Fintype.sum_sum_type]
  have hcancel : p ⬝ᵥ (-q) + q ⬝ᵥ (p + B *ᵥ q) = q ⬝ᵥ (B *ᵥ q) := by
    rw [dotProduct_neg, dotProduct_add, dotProduct_comm q p, neg_add_cancel_left]
  have hBq : q ⬝ᵥ (B *ᵥ q) = (2 : R) * (q i * q j) := by
    rw [Matrix.add_mulVec, dotProduct_add, dotProduct_single_one_mulVec,
      dotProduct_single_one_mulVec]
    ring
  have h2 : (2 : R) = 0 := by simpa using CharP.cast_eq_zero R 2
  rw [hdot, hcancel, hBq, h2, zero_mul]

/-- Sharpness of `rank (M - 1) + 1` in characteristic `2`: over a field `K` of characteristic `2`
with distinct indices `i ≠ j` in `l`, the off-diagonal block shear
`fromBlocks 1 (single i j 1 + single j i 1) 0 1` has symplectic transvection length `3`. -/
theorem symplecticTransvectionLength_fromBlocks_one_single_add_single {l K : Type*} [Fintype l]
    [DecidableEq l] [Field K] [CharP K 2] {i j : l} (hij : i ≠ j) :
    symplecticTransvectionLength (fromBlocks 1 (single i j (1 : K) + single j i 1) 0 1) = 3 := by
  set M : Matrix (l ⊕ l) (l ⊕ l) K := fromBlocks 1 (single i j (1 : K) + single j i 1) 0 1
  have hfac : HasSymplecticTransvectionFactorization 3 M :=
    hasSymplecticTransvectionFactorization_three_fromBlocks_single_add_single i j
  have hrank : (M - 1).rank = 2 := rank_fromBlocks_one_single_add_single_sub_one hij
  have hne : M ≠ 1 := by
    intro hM1
    rw [hM1] at hrank
    simp at hrank
  refine le_antisymm (symplecticTransvectionLength_le hfac) ?_
  have hlow := rank_sub_one_add_one_le_symplecticTransvectionLength hne
    (dotProduct_J_mulVec_fromBlocks_one_single_add_single_eq_zero i j) ⟨3, hfac⟩
  omega

end SharpnessCharTwo

end Matrix
