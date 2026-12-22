module

public import PaperLib.Algebra.OptimalFactorizationsSymplectic.TransvectionLength

import TauCeti.LinearAlgebra.SymplecticGroup
import TauCeti.LinearAlgebra.SymplecticGroup.BlockSucc

/-!
# Universal Symplectic Transvection Generation and Rank-One Reflectors

Characteristic-free universal `4n` symplectic transvection generation over arbitrary fields and
sign-invariant rank-one symplectic reflectors under both `Matrix.J` and `-Matrix.J` conventions over
arbitrary commutative rings.

## Main declarations

- `SymplecticGroup.mem_iff_transpose_mul_neg_J_mul`,
  `SymplecticGroup.mem_iff_mul_neg_J_mul_transpose`,
  `Matrix.symplecticTransvection_eq_one_add_transpose_J_mulVec`,
  `Matrix.symplecticTransvection_eq_one_add_neg_J_mulVec`,
  `Matrix.one_add_smul_vecMulVec_transpose_J_mem_symplecticGroup`,
  `Matrix.one_add_smul_vecMulVec_neg_J_mem_symplecticGroup`,
  `Matrix.one_add_smul_vecMulVec_transpose_J_mul_one_sub`,
  `Matrix.one_add_smul_vecMulVec_neg_J_mul_one_sub`,
  `Matrix.transpose_one_add_smul_vecMulVec_neg_J_mul_neg_J_mul`: sign-invariance of the symplectic
  condition under `-Matrix.J l R`, rank-one symplectic reflector formulas, analytical two-sided
  inverses, and preservation of `-Matrix.J l R` over any commutative ring.
- `Matrix.exists_isSymplecticTransvection_mulVec_eq_of_dotProduct_ne_zero`,
  `Matrix.exists_hasSymplecticTransvectionFactorization_two_mulVec_eq`,
  `Matrix.exists_hasSymplecticTransvectionFactorization_four_mulVec_hyperbolic`,
  `SymplecticGroup.hasSymplecticTransvectionFactorization_four_mul`,
  `SymplecticGroup.symplecticTransvectionLength_le_four_mul`,
  `SymplecticGroup.hasSymplecticTransvectionFactorization_four_mul_card`,
  `SymplecticGroup.symplecticTransvectionLength_le_four_mul_card`,
  `SymplecticGroup.mem_symplecticGroup_iff_exists_hasSymplecticTransvectionFactorization`:
  characteristic-free two-transvection vector transitivity, four-transvection hyperbolic-pair
  transitivity, and universal `4 * card l` (and `4 * n` on `Fin n`) transvection factorizations over
  any field `K`.

## References

* Yongsheng Chen, Wei Guo, Qi Tang, Xinghui Zhong, *Reduced-order modeling of Hamiltonian
  dynamics based on symplectic neural networks*, arXiv:2508.11911 (2025) (source licensed under
  CC BY 4.0).
-/

public section

namespace SymplecticGroup

open Matrix

section SignInvariance

variable {l R : Type*} [Fintype l] [DecidableEq l] [CommRing R]

/-- Membership in `Matrix.symplecticGroup l R` is invariant under replacing `J l R` by `-J l R` in
`Mᵀ * (-J l R) * M = -J l R`. -/
theorem mem_iff_transpose_mul_neg_J_mul {M : Matrix (l ⊕ l) (l ⊕ l) R} :
    M ∈ symplecticGroup l R ↔ Mᵀ * (-J l R) * M = -J l R := by
  rw [mem_iff', Matrix.mul_neg, Matrix.neg_mul, neg_inj]

/-- Membership in `Matrix.symplecticGroup l R` is invariant under replacing `J l R` by `-J l R` in
`M * (-J l R) * Mᵀ = -J l R`. -/
theorem mem_iff_mul_neg_J_mul_transpose {M : Matrix (l ⊕ l) (l ⊕ l) R} :
    M ∈ symplecticGroup l R ↔ M * (-J l R) * Mᵀ = -J l R := by
  rw [mem_iff, Matrix.mul_neg, Matrix.neg_mul, neg_inj]

end SignInvariance

end SymplecticGroup

namespace Matrix

/-! ### Rank-one symplectic reflectors and `-J`-invariance -/

section SymplecticReflectors

variable {l R : Type*} [Fintype l] [DecidableEq l] [CommRing R]

/-- `Matrix.symplecticTransvection u c` written as the rank-one symplectic reflector
`1 + c • vecMulVec u ((J l R)ᵀ *ᵥ u)`. -/
theorem symplecticTransvection_eq_one_add_transpose_J_mulVec (u : l ⊕ l → R) (c : R) :
    symplecticTransvection u c = 1 + c • vecMulVec u ((J l R)ᵀ *ᵥ u) := by
  rw [symplecticTransvection_eq_one_add, mulVec_transpose]

/-- `Matrix.symplecticTransvection u c` written under the `-J l R` convention as
`1 + c • vecMulVec u ((-J l R) *ᵥ u)`. -/
theorem symplecticTransvection_eq_one_add_neg_J_mulVec (u : l ⊕ l → R) (c : R) :
    symplecticTransvection u c = 1 + c • vecMulVec u ((-J l R) *ᵥ u) := by
  rw [← J_transpose, symplecticTransvection_eq_one_add_transpose_J_mulVec]

/-- The rank-one symplectic reflector `1 + c • vecMulVec u (J l R *ᵥ u)` coincides with
`symplecticTransvection u (-c)`. -/
theorem one_add_smul_vecMulVec_J_mulVec_eq_symplecticTransvection (u : l ⊕ l → R) (c : R) :
    1 + c • vecMulVec u (J l R *ᵥ u) = symplecticTransvection u (-c) := by
  have hJu : J l R *ᵥ u = -(u ᵥ* J l R) := by
    rw [← mulVec_transpose, J_transpose, neg_mulVec, neg_neg]
  rw [symplecticTransvection_eq_one_add, hJu, vecMulVec_neg, smul_neg, neg_smul]

/-- Explicit rank-one subtraction formula `1 - c • vecMulVec u (u ᵥ* J l R)` for
`symplecticTransvection u (-c)`. -/
theorem symplecticTransvection_neg (u : l ⊕ l → R) (c : R) :
    symplecticTransvection u (-c) = 1 - c • vecMulVec u (u ᵥ* J l R) := by
  rw [symplecticTransvection_eq_one_add, neg_smul, sub_eq_add_neg]

/-- Right inverse identity `symplecticTransvection u c * symplecticTransvection u (-c) = 1`. -/
theorem symplecticTransvection_mul_neg (u : l ⊕ l → R) (c : R) :
    symplecticTransvection u c * symplecticTransvection u (-c) = 1 := by
  rw [symplecticTransvection_mul_same, add_neg_cancel, symplecticTransvection_zero_right]

/-- Left inverse identity `symplecticTransvection u (-c) * symplecticTransvection u c = 1`. -/
theorem neg_mul_symplecticTransvection (u : l ⊕ l → R) (c : R) :
    symplecticTransvection u (-c) * symplecticTransvection u c = 1 := by
  rw [symplecticTransvection_mul_same, neg_add_cancel, symplecticTransvection_zero_right]

/-- For every `u : l ⊕ l → R` and `c : R`, the rank-one symplectic reflector
`1 + c • vecMulVec u ((J l R)ᵀ *ᵥ u)` belongs to `Matrix.symplecticGroup l R`. -/
theorem one_add_smul_vecMulVec_transpose_J_mem_symplecticGroup (u : l ⊕ l → R) (c : R) :
    1 + c • vecMulVec u ((J l R)ᵀ *ᵥ u) ∈ symplecticGroup l R := by
  rw [← symplecticTransvection_eq_one_add_transpose_J_mulVec]
  exact symplecticTransvection_mem_symplecticGroup u c

/-- For every `u : l ⊕ l → R` and `c : R`, the rank-one symplectic reflector
`1 + c • vecMulVec u ((-J l R) *ᵥ u)` belongs to `Matrix.symplecticGroup l R`. -/
theorem one_add_smul_vecMulVec_neg_J_mem_symplecticGroup (u : l ⊕ l → R) (c : R) :
    1 + c • vecMulVec u ((-J l R) *ᵥ u) ∈ symplecticGroup l R := by
  rw [← symplecticTransvection_eq_one_add_neg_J_mulVec]
  exact symplecticTransvection_mem_symplecticGroup u c

/-- For every `u : l ⊕ l → R` and `c : R`, the rank-one symplectic reflector
`1 + c • vecMulVec u (J l R *ᵥ u)` belongs to `Matrix.symplecticGroup l R`. -/
theorem one_add_smul_vecMulVec_J_mem_symplecticGroup (u : l ⊕ l → R) (c : R) :
    1 + c • vecMulVec u (J l R *ᵥ u) ∈ symplecticGroup l R := by
  rw [one_add_smul_vecMulVec_J_mulVec_eq_symplecticTransvection]
  exact symplecticTransvection_mem_symplecticGroup u (-c)

/-- Right analytical inverse identity for `1 + c • vecMulVec u ((J l R)ᵀ *ᵥ u)`. -/
theorem one_add_smul_vecMulVec_transpose_J_mul_one_sub (u : l ⊕ l → R) (c : R) :
    (1 + c • vecMulVec u ((J l R)ᵀ *ᵥ u)) * (1 - c • vecMulVec u ((J l R)ᵀ *ᵥ u)) = 1 := by
  rw [← symplecticTransvection_eq_one_add_transpose_J_mulVec, sub_eq_add_neg, ← neg_smul,
    ← symplecticTransvection_eq_one_add_transpose_J_mulVec, symplecticTransvection_mul_neg]

/-- Left analytical inverse identity for `1 + c • vecMulVec u ((J l R)ᵀ *ᵥ u)`. -/
theorem one_sub_smul_vecMulVec_transpose_J_mul_one_add (u : l ⊕ l → R) (c : R) :
    (1 - c • vecMulVec u ((J l R)ᵀ *ᵥ u)) * (1 + c • vecMulVec u ((J l R)ᵀ *ᵥ u)) = 1 := by
  rw [← symplecticTransvection_eq_one_add_transpose_J_mulVec, sub_eq_add_neg, ← neg_smul,
    ← symplecticTransvection_eq_one_add_transpose_J_mulVec, neg_mul_symplecticTransvection]

/-- Right analytical inverse identity for `1 + c • vecMulVec u ((-J l R) *ᵥ u)`. -/
theorem one_add_smul_vecMulVec_neg_J_mul_one_sub (u : l ⊕ l → R) (c : R) :
    (1 + c • vecMulVec u ((-J l R) *ᵥ u)) * (1 - c • vecMulVec u ((-J l R) *ᵥ u)) = 1 := by
  rw [← J_transpose, one_add_smul_vecMulVec_transpose_J_mul_one_sub]

/-- Left analytical inverse identity for `1 + c • vecMulVec u ((-J l R) *ᵥ u)`. -/
theorem one_sub_smul_vecMulVec_neg_J_mul_one_add (u : l ⊕ l → R) (c : R) :
    (1 - c • vecMulVec u ((-J l R) *ᵥ u)) * (1 + c • vecMulVec u ((-J l R) *ᵥ u)) = 1 := by
  rw [← J_transpose, one_sub_smul_vecMulVec_transpose_J_mul_one_add]

/-- Explicit nonsingular inverse formula for `1 + c • vecMulVec u ((J l R)ᵀ *ᵥ u)`. -/
theorem one_add_smul_vecMulVec_transpose_J_inv (u : l ⊕ l → R) (c : R) :
    (1 + c • vecMulVec u ((J l R)ᵀ *ᵥ u))⁻¹ = 1 - c • vecMulVec u ((J l R)ᵀ *ᵥ u) :=
  inv_eq_right_inv (one_add_smul_vecMulVec_transpose_J_mul_one_sub u c)

/-- Explicit nonsingular inverse formula for `1 + c • vecMulVec u ((-J l R) *ᵥ u)`. -/
theorem one_add_smul_vecMulVec_neg_J_inv (u : l ⊕ l → R) (c : R) :
    (1 + c • vecMulVec u ((-J l R) *ᵥ u))⁻¹ = 1 - c • vecMulVec u ((-J l R) *ᵥ u) :=
  inv_eq_right_inv (one_add_smul_vecMulVec_neg_J_mul_one_sub u c)

/-- Every symplectic transvection preserves `-J l R` under congruence:
`(symplecticTransvection u c)ᵀ * (-J l R) * symplecticTransvection u c = -J l R`. -/
theorem transpose_symplecticTransvection_mul_neg_J_mul (u : l ⊕ l → R) (c : R) :
    (symplecticTransvection u c)ᵀ * (-J l R) * symplecticTransvection u c = -J l R :=
  SymplecticGroup.mem_iff_transpose_mul_neg_J_mul.mp
    (symplecticTransvection_mem_symplecticGroup u c)

/-- The rank-one symplectic reflector `1 + c • vecMulVec u ((J l R)ᵀ *ᵥ u)` preserves `-J l R`. -/
theorem transpose_one_add_smul_vecMulVec_transpose_J_mul_neg_J_mul (u : l ⊕ l → R) (c : R) :
    (1 + c • vecMulVec u ((J l R)ᵀ *ᵥ u))ᵀ * (-J l R) *
        (1 + c • vecMulVec u ((J l R)ᵀ *ᵥ u)) = -J l R :=
  SymplecticGroup.mem_iff_transpose_mul_neg_J_mul.mp
    (one_add_smul_vecMulVec_transpose_J_mem_symplecticGroup u c)

/-- The rank-one symplectic reflector `1 + c • vecMulVec u ((-J l R) *ᵥ u)` preserves `-J l R`. -/
theorem transpose_one_add_smul_vecMulVec_neg_J_mul_neg_J_mul (u : l ⊕ l → R) (c : R) :
    (1 + c • vecMulVec u ((-J l R) *ᵥ u))ᵀ * (-J l R) *
        (1 + c • vecMulVec u ((-J l R) *ᵥ u)) = -J l R :=
  SymplecticGroup.mem_iff_transpose_mul_neg_J_mul.mp
    (one_add_smul_vecMulVec_neg_J_mem_symplecticGroup u c)

end SymplecticReflectors

/-! ### Characteristic-free hyperbolic transitivity and universal `4 * card l` generation -/

section TransvectionTransport

variable {l l' R : Type*} [Fintype l] [DecidableEq l] [Fintype l'] [DecidableEq l'] [CommRing R]

private lemma dotProduct_J_mulVec_of_mem_symplecticGroup {g : Matrix (l ⊕ l) (l ⊕ l) R}
    (hg : g ∈ symplecticGroup l R) (x y : l ⊕ l → R) :
    (g *ᵥ x) ⬝ᵥ (J l R *ᵥ (g *ᵥ y)) = x ⬝ᵥ (J l R *ᵥ y) := by
  calc
    (g *ᵥ x) ⬝ᵥ (J l R *ᵥ (g *ᵥ y))
      = (J l R *ᵥ (g *ᵥ y)) ⬝ᵥ (g *ᵥ x) := dotProduct_comm _ _
    _ = ((J l R *ᵥ (g *ᵥ y)) ᵥ* g) ⬝ᵥ x := dotProduct_mulVec _ _ _
    _ = x ⬝ᵥ (gᵀ *ᵥ (J l R *ᵥ (g *ᵥ y))) := by rw [← mulVec_transpose, dotProduct_comm]
    _ = x ⬝ᵥ ((gᵀ * J l R * g) *ᵥ y) := by rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    _ = x ⬝ᵥ (J l R *ᵥ y) := by rw [SymplecticGroup.mem_iff'.mp hg]

private lemma single_inl_dotProduct_J_mulVec_single_inr (i : l) :
    (Pi.single (Sum.inl i) (1 : R) : l ⊕ l → R) ⬝ᵥ
      (J l R *ᵥ (Pi.single (Sum.inr i) 1 : l ⊕ l → R)) = -1 := by
  rw [mulVec_single_one]
  simp [J]

omit [Fintype l] [Fintype l'] in
private lemma J_submatrix_sumCongr (σ : l ≃ l') :
    (J l' R).submatrix (Equiv.sumCongr σ σ) (Equiv.sumCongr σ σ) = J l R := by
  ext (i | i) (j | j)
  · simp [J]
  · simp [J, Matrix.one_apply, σ.injective.eq_iff]
  · simp [J, Matrix.one_apply, σ.injective.eq_iff]
  · simp [J]

private lemma symplecticTransvection_submatrix_sumCongr (σ : l ≃ l') (v : l' ⊕ l' → R) (c : R) :
    (symplecticTransvection v c).submatrix (Equiv.sumCongr σ σ) (Equiv.sumCongr σ σ) =
      symplecticTransvection (v ∘ Equiv.sumCongr σ σ) c := by
  set e := Equiv.sumCongr σ σ
  have hvec : (v ∘ e) ᵥ* J l R = (v ᵥ* J l' R) ∘ e := by
    rw [← J_submatrix_sumCongr σ]
    ext x
    simp only [vecMul, dotProduct, submatrix_apply, Function.comp_apply]
    exact e.sum_comp fun y ↦ v y * J l' R y (e x)
  rw [symplecticTransvection_eq_one_add, symplecticTransvection_eq_one_add, hvec]
  ext x y
  simp [vecMulVec_apply, Matrix.one_apply, e.injective.eq_iff]

private lemma HasSymplecticTransvectionFactorization.submatrix_sumCongr (σ : l ≃ l') {k : ℕ}
    {M : Matrix (l' ⊕ l') (l' ⊕ l') R} (h : HasSymplecticTransvectionFactorization k M) :
    HasSymplecticTransvectionFactorization k
      (M.submatrix (Equiv.sumCongr σ σ) (Equiv.sumCongr σ σ)) := by
  set e := Equiv.sumCongr σ σ
  obtain ⟨L, hlen, hT, rfl⟩ := h
  refine ⟨L.map fun X ↦ X.submatrix e e, by simpa using hlen, ?_, ?_⟩
  · intro Y hY
    obtain ⟨X, hXL, rfl⟩ := List.mem_map.mp hY
    obtain ⟨v, c, rfl⟩ := hT X hXL
    exact ⟨v ∘ e, c, symplecticTransvection_submatrix_sumCongr σ v c⟩
  · clear hlen hT
    induction L with
    | nil => simp [submatrix_one_equiv]
    | cons X L' ih => rw [List.map_cons, List.prod_cons, List.prod_cons, ih, submatrix_mul_equiv]

private lemma sumBlockSucc_symplecticTransvection {n : ℕ} (v : Fin n ⊕ Fin n → R) (c : R) :
    sumBlockSucc (symplecticTransvection v c) =
      symplecticTransvection (Sum.elim v 0 ∘ TauCeti.finSuccSumFinSuccEquiv n) c := by
  set e := TauCeti.finSuccSumFinSuccEquiv n
  have hvec : (Sum.elim v 0 ∘ e) ᵥ* J (Fin (n + 1)) R = Sum.elim (v ᵥ* J (Fin n) R) 0 ∘ e := by
    rw [← TauCeti.fromBlocks_J_submatrix_finSuccSumFinSuccEquiv n R]
    ext x
    simp only [vecMul, dotProduct, submatrix_apply, Function.comp_apply]
    change ∑ i, (Sum.elim v (0 : Fin 1 ⊕ Fin 1 → R)) (e i) *
      fromBlocks (J (Fin n) R) 0 0 (J (Fin 1) R) (e i) (e x) = _
    rw [e.sum_comp fun y ↦ (Sum.elim v (0 : Fin 1 ⊕ Fin 1 → R)) y *
      fromBlocks (J (Fin n) R) 0 0 (J (Fin 1) R) y (e x)]
    rcases e x with x₁ | x₂ <;> simp [Fintype.sum_sum_type, vecMul, dotProduct]
  rw [sumBlockSucc_def, symplecticTransvection_eq_one_add, symplecticTransvection_eq_one_add, hvec]
  ext x y
  simp only [submatrix_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
    Function.comp_apply]
  rw [← submatrix_one_equiv e, submatrix_apply, ← fromBlocks_one]
  rcases e x with x₁ | x₂ <;> rcases e y with y₁ | y₂ <;>
    simp [vecMulVec_apply, Matrix.one_apply]

private lemma HasSymplecticTransvectionFactorization.sumBlockSucc {n k : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R}
    (h : HasSymplecticTransvectionFactorization k M) :
    HasSymplecticTransvectionFactorization k (Matrix.sumBlockSucc M) := by
  obtain ⟨L, hlen, hT, rfl⟩ := h
  refine ⟨L.map Matrix.sumBlockSucc, by simpa using hlen, ?_, ?_⟩
  · intro Y hY
    obtain ⟨X, hXL, rfl⟩ := List.mem_map.mp hY
    obtain ⟨v, c, rfl⟩ := hT X hXL
    exact ⟨Sum.elim v 0 ∘ TauCeti.finSuccSumFinSuccEquiv n, c,
      sumBlockSucc_symplecticTransvection v c⟩
  · clear hlen hT
    induction L with
    | nil => simp
    | cons X L' ih => rw [List.map_cons, List.prod_cons, List.prod_cons, sumBlockSucc_mul, ih]

end TransvectionTransport

section TransvectionField

variable {l K : Type*} [Fintype l] [DecidableEq l] [Field K]

/-- Over a field `K`, if `x ⬝ᵥ (J l K *ᵥ y) ≠ 0`, a single symplectic transvection along `y - x`
maps `x` to `y` while fixing every vector `z` satisfying `z ⬝ᵥ (J l K *ᵥ x) = z ⬝ᵥ (J l K *ᵥ y)`. -/
theorem exists_isSymplecticTransvection_mulVec_eq_of_dotProduct_ne_zero {x y : l ⊕ l → K}
    (hxy : x ⬝ᵥ (J l K *ᵥ y) ≠ 0) :
    ∃ T : Matrix (l ⊕ l) (l ⊕ l) K,
      IsSymplecticTransvection T ∧ T *ᵥ x = y ∧
        ∀ z : l ⊕ l → K, z ⬝ᵥ (J l K *ᵥ x) = z ⬝ᵥ (J l K *ᵥ y) → T *ᵥ z = z := by
  refine ⟨symplecticTransvection (y - x) (-(x ⬝ᵥ (J l K *ᵥ y))⁻¹),
    isSymplecticTransvection_symplecticTransvection _ _, ?_, ?_⟩
  · rw [symplecticTransvection_mulVec]
    have hyx : (y - x) ⬝ᵥ (J l K *ᵥ x) = -(x ⬝ᵥ (J l K *ᵥ y)) := by
      rw [sub_dotProduct, dotProduct_J_mulVec_self, sub_zero, dotProduct_J_mulVec_comm y x]
    rw [hyx, neg_mul_neg, inv_mul_cancel₀ hxy, one_smul, add_sub_cancel]
  · intro z hz
    rw [symplecticTransvection_mulVec]
    have horth : (y - x) ⬝ᵥ (J l K *ᵥ z) = 0 := by
      rw [dotProduct_J_mulVec_comm (y - x) z, mulVec_sub, dotProduct_sub, ← hz, sub_self, neg_zero]
    rw [horth, mul_zero, zero_smul, add_zero]

private lemma exists_dotProduct_J_mulVec_ne_zero {x : l ⊕ l → K} (hx : x ≠ 0) :
    ∃ u : l ⊕ l → K, x ⬝ᵥ (J l K *ᵥ u) ≠ 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hx
  refine ⟨(-J l K) *ᵥ Pi.single a 1, ?_⟩
  rw [mulVec_mulVec, J_mul_neg_J, one_mulVec, dotProduct_single, mul_one]
  exact ha

private lemma exists_dotProduct_J_mulVec_ne_zero_both {x y : l ⊕ l → K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ w : l ⊕ l → K, x ⬝ᵥ (J l K *ᵥ w) ≠ 0 ∧ y ⬝ᵥ (J l K *ᵥ w) ≠ 0 := by
  obtain ⟨u, hu⟩ := exists_dotProduct_J_mulVec_ne_zero hx
  obtain ⟨v, hv⟩ := exists_dotProduct_J_mulVec_ne_zero hy
  by_cases hyu : y ⬝ᵥ (J l K *ᵥ u) ≠ 0
  · exact ⟨u, hu, hyu⟩
  · push Not at hyu
    by_cases hxv : x ⬝ᵥ (J l K *ᵥ v) ≠ 0
    · exact ⟨v, hxv, hv⟩
    · push Not at hxv
      refine ⟨u + v, ?_, ?_⟩
      · rw [mulVec_add, dotProduct_add, hxv, add_zero]
        exact hu
      · rw [mulVec_add, dotProduct_add, hyu, zero_add]
        exact hv

/-- Over an arbitrary field `K` (including characteristic `2`), any nonzero vector `x : l ⊕ l → K`
can be mapped to any nonzero vector `y : l ⊕ l → K` by a product of at most `2` symplectic
transvections. -/
theorem exists_hasSymplecticTransvectionFactorization_two_mulVec_eq {x y : l ⊕ l → K}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ T : Matrix (l ⊕ l) (l ⊕ l) K,
      HasSymplecticTransvectionFactorization 2 T ∧ T *ᵥ x = y := by
  by_cases hxy : x ⬝ᵥ (J l K *ᵥ y) ≠ 0
  · obtain ⟨T, hT, hTx, -⟩ := exists_isSymplecticTransvection_mulVec_eq_of_dotProduct_ne_zero hxy
    exact ⟨T, (hasSymplecticTransvectionFactorization_one_iff.mpr hT).mono (by decide), hTx⟩
  · obtain ⟨w, hxw, hyw⟩ := exists_dotProduct_J_mulVec_ne_zero_both hx hy
    have hwy : w ⬝ᵥ (J l K *ᵥ y) ≠ 0 := by
      rw [dotProduct_J_mulVec_comm]
      exact neg_ne_zero.mpr hyw
    obtain ⟨T₁, hT₁, hT₁x, -⟩ :=
      exists_isSymplecticTransvection_mulVec_eq_of_dotProduct_ne_zero hxw
    obtain ⟨T₂, hT₂, hT₂w, -⟩ :=
      exists_isSymplecticTransvection_mulVec_eq_of_dotProduct_ne_zero hwy
    refine ⟨T₂ * T₁, (hasSymplecticTransvectionFactorization_one_iff.mpr hT₂).mul
      (hasSymplecticTransvectionFactorization_one_iff.mpr hT₁), ?_⟩
    rw [← mulVec_mulVec, hT₁x, hT₂w]

/-- Over an arbitrary field `K` (including characteristic `2`), any hyperbolic pair `u, v`
satisfying `u ⬝ᵥ (J l K *ᵥ v) = -1` can be mapped to the `i`-th standard hyperbolic basis pair
`(Pi.single (Sum.inl i) 1, Pi.single (Sum.inr i) 1)` by a product of at most `4` symplectic
transvections. -/
theorem exists_hasSymplecticTransvectionFactorization_four_mulVec_hyperbolic (i : l)
    {u v : l ⊕ l → K} (huv : u ⬝ᵥ (J l K *ᵥ v) = -1) :
    ∃ T : Matrix (l ⊕ l) (l ⊕ l) K,
      HasSymplecticTransvectionFactorization 4 T ∧
        T *ᵥ u = Pi.single (Sum.inl i) 1 ∧ T *ᵥ v = Pi.single (Sum.inr i) 1 := by
  set e : l ⊕ l → K := Pi.single (Sum.inl i) 1
  set f : l ⊕ l → K := Pi.single (Sum.inr i) 1
  have hef : e ⬝ᵥ (J l K *ᵥ f) = -1 := single_inl_dotProduct_J_mulVec_single_inr i
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, zero_dotProduct] at huv
    exact one_ne_zero (neg_eq_zero.mp huv.symm)
  have he0 : e ≠ 0 := by
    intro h0
    rw [h0, zero_dotProduct] at hef
    exact one_ne_zero (neg_eq_zero.mp hef.symm)
  obtain ⟨A₁, hA₁, hA₁u⟩ := exists_hasSymplecticTransvectionFactorization_two_mulVec_eq hu0 he0
  set v₁ := A₁ *ᵥ v
  have hev₁ : e ⬝ᵥ (J l K *ᵥ v₁) = -1 := by
    rw [← hA₁u, dotProduct_J_mulVec_of_mem_symplecticGroup hA₁.mem_symplecticGroup, huv]
  have hA₂ : ∃ A₂ : Matrix (l ⊕ l) (l ⊕ l) K,
      HasSymplecticTransvectionFactorization 2 A₂ ∧ A₂ *ᵥ v₁ = f ∧ A₂ *ᵥ e = e := by
    by_cases hv₁f : v₁ ⬝ᵥ (J l K *ᵥ f) ≠ 0
    · obtain ⟨T, hT, hTv₁, hTfix⟩ :=
        exists_isSymplecticTransvection_mulVec_eq_of_dotProduct_ne_zero hv₁f
      exact ⟨T, (hasSymplecticTransvectionFactorization_one_iff.mpr hT).mono (by decide),
        hTv₁, hTfix e (hev₁.trans hef.symm)⟩
    · push Not at hv₁f
      set w := f + e
      have hv₁w : v₁ ⬝ᵥ (J l K *ᵥ w) ≠ 0 := by
        rw [mulVec_add, dotProduct_add, hv₁f, zero_add, dotProduct_J_mulVec_comm v₁ e, hev₁,
          neg_neg]
        exact one_ne_zero
      have hwf : w ⬝ᵥ (J l K *ᵥ f) ≠ 0 := by
        rw [add_dotProduct, dotProduct_J_mulVec_self, zero_add, hef]
        exact neg_ne_zero.mpr one_ne_zero
      have hew : e ⬝ᵥ (J l K *ᵥ w) = -1 := by
        rw [mulVec_add, dotProduct_add, dotProduct_J_mulVec_self, add_zero, hef]
      obtain ⟨T₁, hT₁, hT₁v₁, hT₁e⟩ :=
        exists_isSymplecticTransvection_mulVec_eq_of_dotProduct_ne_zero hv₁w
      obtain ⟨T₂, hT₂, hT₂w, hT₂e⟩ :=
        exists_isSymplecticTransvection_mulVec_eq_of_dotProduct_ne_zero hwf
      refine ⟨T₂ * T₁, (hasSymplecticTransvectionFactorization_one_iff.mpr hT₂).mul
        (hasSymplecticTransvectionFactorization_one_iff.mpr hT₁), ?_, ?_⟩
      · rw [← mulVec_mulVec, hT₁v₁, hT₂w]
      · rw [← mulVec_mulVec, hT₁e e (hev₁.trans hew.symm), hT₂e e (hew.trans hef.symm)]
  obtain ⟨A₂, hA₂fac, hA₂v₁, hA₂e⟩ := hA₂
  refine ⟨A₂ * A₁, hA₂fac.mul hA₁, ?_, ?_⟩
  · rw [← mulVec_mulVec, hA₁u, hA₂e]
  · rw [← mulVec_mulVec, hA₂v₁]

end TransvectionField

end Matrix

namespace SymplecticGroup

open Matrix

section UniversalGeneration

variable {K : Type*} [Field K]

/-- Over an arbitrary field `K` (including characteristic `2`), every symplectic matrix
`M ∈ symplecticGroup (Fin n) K` factors as a product of at most `4 * n` symplectic transvections. -/
theorem hasSymplecticTransvectionFactorization_four_mul :
    ∀ {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K},
      M ∈ symplecticGroup (Fin n) K → HasSymplecticTransvectionFactorization (4 * n) M
  | 0, M, _ => by
    have hM1 : M = 1 := Matrix.ext fun i ↦ isEmptyElim i
    rw [hM1]
    exact HasSymplecticTransvectionFactorization.one 0
  | n + 1, M, hM => by
    set e := (Pi.single (Sum.inl (Fin.last n)) 1 : Fin (n + 1) ⊕ Fin (n + 1) → K)
    set f := (Pi.single (Sum.inr (Fin.last n)) 1 : Fin (n + 1) ⊕ Fin (n + 1) → K)
    have hMeMf : (M *ᵥ e) ⬝ᵥ (J (Fin (n + 1)) K *ᵥ (M *ᵥ f)) = -1 := by
      rw [Matrix.dotProduct_J_mulVec_of_mem_symplecticGroup hM]
      exact Matrix.single_inl_dotProduct_J_mulVec_single_inr (Fin.last n)
    obtain ⟨A, hAfac, hAe, hAf⟩ :=
      exists_hasSymplecticTransvectionFactorization_four_mulVec_hyperbolic (Fin.last n) hMeMf
    have hAM_mem : A * M ∈ symplecticGroup (Fin (n + 1)) K :=
      (symplecticGroup (Fin (n + 1)) K).mul_mem hAfac.mem_symplecticGroup hM
    have hfix : (A * M) *ᵥ e = e ∧ (A * M) *ᵥ f = f := by
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      exact ⟨hAe, hAf⟩
    obtain ⟨N, hN⟩ :=
      (TauCeti.exists_symplecticBlockSucc_eq_iff_mulVec_single (n := n) (R := K)
        ⟨A * M, hAM_mem⟩).mpr hfix
    have hAM_eq : Matrix.sumBlockSucc N.val = A * M := by
      simpa [TauCeti.coe_symplecticBlockSucc] using congrArg Subtype.val hN
    have hNfac : HasSymplecticTransvectionFactorization (4 * n) (Matrix.sumBlockSucc N.val) :=
      (hasSymplecticTransvectionFactorization_four_mul N.property).sumBlockSucc
    have hAinv_mul : A⁻¹ * A = 1 :=
      nonsing_inv_mul A (symplectic_det hAfac.mem_symplecticGroup)
    have hM_eq : M = A⁻¹ * Matrix.sumBlockSucc N.val := by
      rw [hAM_eq, ← Matrix.mul_assoc, hAinv_mul, Matrix.one_mul]
    rw [hM_eq]
    exact (hAfac.inv.mul hNfac).mono (by omega)

/-- Over an arbitrary field `K`, every symplectic matrix `M ∈ symplecticGroup (Fin n) K` has
minimal symplectic transvection word length at most `4 * n`. -/
theorem symplecticTransvectionLength_le_four_mul {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K} (hM : M ∈ symplecticGroup (Fin n) K) :
    symplecticTransvectionLength M ≤ 4 * n :=
  symplecticTransvectionLength_le (hasSymplecticTransvectionFactorization_four_mul hM)

/-- Over an arbitrary field `K` and finite index type `l`, every symplectic matrix
`M ∈ symplecticGroup l K` factors as a product of at most `4 * Fintype.card l` symplectic
transvections. -/
theorem hasSymplecticTransvectionFactorization_four_mul_card {l : Type*} [Fintype l]
    [DecidableEq l] {M : Matrix (l ⊕ l) (l ⊕ l) K} (hM : M ∈ symplecticGroup l K) :
    HasSymplecticTransvectionFactorization (4 * Fintype.card l) M := by
  set σ := Fintype.equivFin l
  have hM' : M.submatrix (Equiv.sumCongr σ.symm σ.symm) (Equiv.sumCongr σ.symm σ.symm) ∈
      symplecticGroup (Fin (Fintype.card l)) K := by
    rw [mem_iff', ← Matrix.J_submatrix_sumCongr σ.symm, transpose_submatrix, submatrix_mul_equiv,
      submatrix_mul_equiv, mem_iff'.mp hM]
  have hfac :=
    (hasSymplecticTransvectionFactorization_four_mul hM').submatrix_sumCongr σ
  have hsub : (M.submatrix (Equiv.sumCongr σ.symm σ.symm)
      (Equiv.sumCongr σ.symm σ.symm)).submatrix (Equiv.sumCongr σ σ) (Equiv.sumCongr σ σ) = M := by
    ext (i | i) (j | j) <;> simp
  rwa [hsub] at hfac

/-- Over an arbitrary field `K` and finite index type `l`, every symplectic matrix
`M ∈ symplecticGroup l K` has minimal symplectic transvection word length at most
`4 * Fintype.card l`. -/
theorem symplecticTransvectionLength_le_four_mul_card {l : Type*} [Fintype l] [DecidableEq l]
    {M : Matrix (l ⊕ l) (l ⊕ l) K} (hM : M ∈ symplecticGroup l K) :
    symplecticTransvectionLength M ≤ 4 * Fintype.card l :=
  symplecticTransvectionLength_le (hasSymplecticTransvectionFactorization_four_mul_card hM)

/-- Over an arbitrary field `K` and finite index type `l`, symplectic transvections generate
`Matrix.symplecticGroup l K`: a matrix belongs to `symplecticGroup l K` if and only if it admits a
finite symplectic transvection factorization. -/
theorem mem_symplecticGroup_iff_exists_hasSymplecticTransvectionFactorization {l : Type*}
    [Fintype l] [DecidableEq l] {M : Matrix (l ⊕ l) (l ⊕ l) K} :
    M ∈ symplecticGroup l K ↔ ∃ k, HasSymplecticTransvectionFactorization k M :=
  ⟨fun hM ↦ ⟨4 * Fintype.card l, hasSymplecticTransvectionFactorization_four_mul_card hM⟩,
    fun ⟨_, hk⟩ ↦ hk.mem_symplecticGroup⟩

end UniversalGeneration

end SymplecticGroup
