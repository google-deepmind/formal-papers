module

public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Semiring Factorization Rank and Outer-Product Decompositions

Theory of matrix factorizations of fixed inner size and semiring factorization rank
(`\mathrm{rank}_R(A)`) over an arbitrary semiring `R`, together with equivalences via transposed
factors and sums of outer products (`Matrix.vecMulVec`), structural bounds under multiplication,
submatrices, bijective reindexing, transposition, semiring homomorphisms, addition, and `2 × 2`
block matrices, and coincidence with linear-algebraic column rank (`Matrix.rank`) over any field.

## Main declarations

* `Matrix.HasFactorizationOfSize`: predicate asserting `B * C = A` for `B : Matrix m (Fin r) R`
  and `C : Matrix (Fin r) n R`.
* `Matrix.hasFactorizationOfSize_iff_transpose_mul`,
  `Matrix.hasFactorizationOfSize_iff_sum_vecMulVec`,
  `Matrix.hasFactorizationOfSize_mono`: characterizations via transposed factors `Bᵀ * C = A` and
  sums of `r` outer products `∑ k, vecMulVec (u k) (v k) = A`, and upward persistence in `r`.
* `Matrix.factorizationRank`: minimum inner size `r : ℕ` of a factorization of `A` over `R`.
* `Matrix.factorizationRank_def`, `Matrix.factorizationRank_le_iff`,
  `Matrix.le_factorizationRank_iff`, `Matrix.hasFactorizationOfSize_factorizationRank`,
  `Matrix.ne_zero_of_sum_vecMulVec_eq_of_le_factorizationRank`: `sInf` and order characterizations,
  and nonvanishing of rank-one summands in minimal outer-product decompositions.
* `Matrix.factorizationRank_zero`, `Matrix.factorizationRank_eq_zero_iff`,
  `Matrix.factorizationRank_vecMulVec_le_one`, `Matrix.factorizationRank_eq_one_iff`,
  `Matrix.factorizationRank_le_card_right`, `Matrix.factorizationRank_le_card_left`,
  `Matrix.factorizationRank_le_min_card`: zero, rank-one, and row/column cardinality bounds.
* `Matrix.factorizationRank_mul_le_left`, `Matrix.factorizationRank_mul_le_right`,
  `Matrix.factorizationRank_submatrix_le`, `Matrix.factorizationRank_submatrix`,
  `Matrix.factorizationRank_reindex`, `Matrix.factorizationRank_transpose`,
  `Matrix.factorizationRank_map_le`, `Matrix.factorizationRank_map_ringEquiv`: product, submatrix,
  reindexing, transpose, and semiring-homomorphism functoriality.
* `Matrix.factorizationRank_add_le`, `Matrix.factorizationRank_sum_le`,
  `Matrix.le_factorizationRank_fromBlocks₁₁`, `Matrix.le_factorizationRank_fromBlocks₂₂`,
  `Matrix.factorizationRank_fromBlocks_zero_le`: subadditivity and `2 × 2` block bounds.
* `Matrix.factorizationRank_eq_rank`, `Matrix.factorizationRank_one`: equality
  `A.factorizationRank = A.rank` over any field `K` and identity-matrix evaluation.

## References

* João Gouveia, Amy Wiebe, *A Yannakakis-type theorem for lifts of affine semigroups*,
  arXiv:2407.14764 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### Size-`r` factorizations and outer-product decompositions -/

section HasFactorizationOfSize

variable {m m' m₁ m₂ n n' n₁ n₂ l R S : Type*} [Semiring R]

/-- A matrix `A : Matrix m n R` over a semiring `R` admits a factorization of size `r` if
`B * C = A` for some `B : Matrix m (Fin r) R` and `C : Matrix (Fin r) n R`. -/
def HasFactorizationOfSize (A : Matrix m n R) (r : ℕ) : Prop :=
  ∃ (B : Matrix m (Fin r) R) (C : Matrix (Fin r) n R), B * C = A

theorem hasFactorizationOfSize_def (A : Matrix m n R) (r : ℕ) :
    A.HasFactorizationOfSize r ↔
      ∃ (B : Matrix m (Fin r) R) (C : Matrix (Fin r) n R), B * C = A :=
  Iff.rfl

/-- Characterization of size-`r` factorizations in transposed form `Bᵀ * C = A`. -/
theorem hasFactorizationOfSize_iff_transpose_mul (A : Matrix m n R) (r : ℕ) :
    A.HasFactorizationOfSize r ↔
      ∃ (B : Matrix (Fin r) m R) (C : Matrix (Fin r) n R), Bᵀ * C = A := by
  constructor
  · rintro ⟨B, C, rfl⟩
    exact ⟨Bᵀ, C, by simp⟩
  · rintro ⟨B, C, rfl⟩
    exact ⟨Bᵀ, C, rfl⟩

/-- Characterization of size-`r` factorizations as sums of `r` rank-one outer products
`∑ k : Fin r, vecMulVec (u k) (v k) = A`. -/
theorem hasFactorizationOfSize_iff_sum_vecMulVec (A : Matrix m n R) (r : ℕ) :
    A.HasFactorizationOfSize r ↔
      ∃ (u : Fin r → m → R) (v : Fin r → n → R), ∑ k, vecMulVec (u k) (v k) = A := by
  constructor
  · rintro ⟨B, C, rfl⟩
    refine ⟨fun k i ↦ B i k, fun k j ↦ C k j, ?_⟩
    ext i j
    simp [Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply]
  · rintro ⟨u, v, rfl⟩
    refine ⟨of fun i k ↦ u k i, of fun k j ↦ v k j, ?_⟩
    ext i j
    simp [Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply]

@[simp, grind =]
theorem hasFactorizationOfSize_zero_iff (A : Matrix m n R) :
    A.HasFactorizationOfSize 0 ↔ A = 0 := by
  rw [hasFactorizationOfSize_iff_sum_vecMulVec]
  constructor
  · rintro ⟨u, v, rfl⟩
    simp
  · rintro rfl
    exact ⟨0, 0, by simp⟩

@[simp]
theorem zero_hasFactorizationOfSize (r : ℕ) :
    (0 : Matrix m n R).HasFactorizationOfSize r :=
  ⟨0, 0, by simp⟩

theorem hasFactorizationOfSize_one_iff (A : Matrix m n R) :
    A.HasFactorizationOfSize 1 ↔ ∃ (u : m → R) (v : n → R), vecMulVec u v = A := by
  rw [hasFactorizationOfSize_iff_sum_vecMulVec]
  constructor
  · rintro ⟨u, v, rfl⟩
    exact ⟨u 0, v 0, by simp⟩
  · rintro ⟨u, v, rfl⟩
    exact ⟨fun _ ↦ u, fun _ ↦ v, by simp⟩

theorem vecMulVec_hasFactorizationOfSize_one (u : m → R) (v : n → R) :
    (vecMulVec u v).HasFactorizationOfSize 1 :=
  (hasFactorizationOfSize_one_iff (vecMulVec u v)).mpr ⟨u, v, rfl⟩

/-- Upward persistence of factorizations: if `A` admits a factorization of size `r` and `r ≤ s`,
then `A` admits a factorization of size `s`. -/
theorem hasFactorizationOfSize_mono {A : Matrix m n R} {r s : ℕ}
    (hA : A.HasFactorizationOfSize r) (hrs : r ≤ s) : A.HasFactorizationOfSize s := by
  induction hrs with
  | refl => exact hA
  | @step s _ ih =>
    rw [hasFactorizationOfSize_iff_sum_vecMulVec] at ih ⊢
    rcases ih with ⟨u, v, rfl⟩
    refine ⟨Fin.snoc u 0, Fin.snoc v 0, ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp

theorem HasFactorizationOfSize.mul_right [Fintype l] {A : Matrix m l R} {r : ℕ}
    (hA : A.HasFactorizationOfSize r) (B : Matrix l n R) :
    (A * B).HasFactorizationOfSize r := by
  rcases hA with ⟨U, V, rfl⟩
  exact ⟨U, V * B, (Matrix.mul_assoc U V B).symm⟩

theorem HasFactorizationOfSize.mul_left [Fintype l] (A : Matrix m l R) {B : Matrix l n R} {r : ℕ}
    (hB : B.HasFactorizationOfSize r) :
    (A * B).HasFactorizationOfSize r := by
  rcases hB with ⟨U, V, rfl⟩
  exact ⟨A * U, V, Matrix.mul_assoc A U V⟩

theorem HasFactorizationOfSize.submatrix {A : Matrix m n R} {r : ℕ}
    (hA : A.HasFactorizationOfSize r) (f : m' → m) (g : n' → n) :
    (A.submatrix f g).HasFactorizationOfSize r := by
  rcases hA with ⟨B, C, rfl⟩
  refine ⟨B.submatrix f id, C.submatrix id g, ?_⟩
  ext i j
  simp [Matrix.mul_apply]

theorem HasFactorizationOfSize.map [Semiring S] {A : Matrix m n R} {r : ℕ}
    (hA : A.HasFactorizationOfSize r) (f : R →+* S) :
    (A.map f).HasFactorizationOfSize r := by
  rcases hA with ⟨B, C, rfl⟩
  refine ⟨B.map f, C.map f, ?_⟩
  ext i j
  simp [Matrix.mul_apply]

theorem HasFactorizationOfSize.add {A₁ A₂ : Matrix m n R} {r₁ r₂ : ℕ}
    (h₁ : A₁.HasFactorizationOfSize r₁) (h₂ : A₂.HasFactorizationOfSize r₂) :
    (A₁ + A₂).HasFactorizationOfSize (r₁ + r₂) := by
  rw [hasFactorizationOfSize_iff_sum_vecMulVec] at h₁ h₂ ⊢
  rcases h₁ with ⟨u₁, v₁, rfl⟩
  rcases h₂ with ⟨u₂, v₂, rfl⟩
  refine ⟨Sum.elim u₁ u₂ ∘ finSumFinEquiv.symm, Sum.elim v₁ v₂ ∘ finSumFinEquiv.symm, ?_⟩
  rw [← finSumFinEquiv.sum_comp]
  simp [Fintype.sum_sum_type]

theorem HasFactorizationOfSize.fromBlocks_zero_left {A₁ : Matrix m₁ n₁ R} {r₁ : ℕ}
    (h₁ : A₁.HasFactorizationOfSize r₁) :
    (fromBlocks A₁ (0 : Matrix m₁ n₂ R) (0 : Matrix m₂ n₁ R) (0 : Matrix m₂ n₂ R))
      |>.HasFactorizationOfSize r₁ := by
  rw [hasFactorizationOfSize_iff_sum_vecMulVec] at h₁ ⊢
  rcases h₁ with ⟨u₁, v₁, rfl⟩
  refine ⟨fun k ↦ Sum.elim (u₁ k) 0, fun k ↦ Sum.elim (v₁ k) 0, ?_⟩
  ext (i | i) (j | j) <;> simp [Matrix.sum_apply, vecMulVec_apply]

theorem HasFactorizationOfSize.fromBlocks_zero_right {A₂ : Matrix m₂ n₂ R} {r₂ : ℕ}
    (h₂ : A₂.HasFactorizationOfSize r₂) :
    (fromBlocks (0 : Matrix m₁ n₁ R) (0 : Matrix m₁ n₂ R) (0 : Matrix m₂ n₁ R) A₂)
      |>.HasFactorizationOfSize r₂ := by
  rw [hasFactorizationOfSize_iff_sum_vecMulVec] at h₂ ⊢
  rcases h₂ with ⟨u₂, v₂, rfl⟩
  refine ⟨fun k ↦ Sum.elim 0 (u₂ k), fun k ↦ Sum.elim 0 (v₂ k), ?_⟩
  ext (i | i) (j | j) <;> simp [Matrix.sum_apply, vecMulVec_apply]

theorem HasFactorizationOfSize.fromBlocks_zero {A₁ : Matrix m₁ n₁ R} {A₂ : Matrix m₂ n₂ R}
    {r₁ r₂ : ℕ} (h₁ : A₁.HasFactorizationOfSize r₁) (h₂ : A₂.HasFactorizationOfSize r₂) :
    (fromBlocks A₁ (0 : Matrix m₁ n₂ R) (0 : Matrix m₂ n₁ R) A₂)
      |>.HasFactorizationOfSize (r₁ + r₂) := by
  have hsum :
      fromBlocks A₁ (0 : Matrix m₁ n₂ R) (0 : Matrix m₂ n₁ R) A₂ =
        fromBlocks A₁ 0 0 0 + fromBlocks 0 0 0 A₂ := by
    ext (i | i) (j | j) <;> simp
  rw [hsum]
  exact (h₁.fromBlocks_zero_left).add h₂.fromBlocks_zero_right

end HasFactorizationOfSize

section HasFactorizationCard

variable {m n R : Type*} [Semiring R]

theorem hasFactorizationOfSize_card_right [Fintype n] (A : Matrix m n R) :
    A.HasFactorizationOfSize (Fintype.card n) := by
  classical
  let e := Fintype.equivFin n
  refine ⟨A.submatrix id e.symm, (1 : Matrix n n R).submatrix e.symm id, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, submatrix_apply, id_eq, Matrix.one_apply, mul_boole]
  rw [← e.sum_comp]
  simp

theorem hasFactorizationOfSize_card_left [Fintype m] (A : Matrix m n R) :
    A.HasFactorizationOfSize (Fintype.card m) := by
  classical
  let e := Fintype.equivFin m
  refine ⟨(1 : Matrix m m R).submatrix id e.symm, A.submatrix e.symm id, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, submatrix_apply, id_eq, Matrix.one_apply, boole_mul]
  rw [← e.sum_comp]
  simp

/-- Every matrix `A : Matrix m n R` with finite column index type `n` admits a factorization of
some finite inner size `r : ℕ`. -/
theorem exists_hasFactorizationOfSize [Finite n] (A : Matrix m n R) :
    ∃ r, A.HasFactorizationOfSize r := by
  cases nonempty_fintype n
  exact ⟨Fintype.card n, hasFactorizationOfSize_card_right A⟩

end HasFactorizationCard

section HasFactorizationTranspose

variable {m n R : Type*} [CommSemiring R]

theorem HasFactorizationOfSize.transpose {A : Matrix m n R} {r : ℕ}
    (hA : A.HasFactorizationOfSize r) : Aᵀ.HasFactorizationOfSize r := by
  rcases hA with ⟨B, C, rfl⟩
  exact ⟨Cᵀ, Bᵀ, (transpose_mul B C).symm⟩

end HasFactorizationTranspose

/-! ### Semiring factorization rank -/

section FactorizationRank

variable {m m' m₁ m₂ n n' n₁ n₂ l R S : Type*} [Finite n] [Semiring R]

/-- The factorization rank (semiring rank) of `A : Matrix m n R` over `R`, defined as the smallest
`r : ℕ` for which `A` admits a size-`r` factorization `B * C = A`. -/
noncomputable def factorizationRank (A : Matrix m n R) : ℕ := by
  classical
  exact Nat.find (exists_hasFactorizationOfSize A)

/-- Every matrix admits a factorization of size equal to its factorization rank. -/
theorem hasFactorizationOfSize_factorizationRank (A : Matrix m n R) :
    A.HasFactorizationOfSize A.factorizationRank := by
  classical
  unfold factorizationRank
  convert Nat.find_spec (exists_hasFactorizationOfSize A)

/-- The factorization rank of `A` is at most `r` if and only if `A` admits a factorization of
size `r`. -/
theorem factorizationRank_le_iff {A : Matrix m n R} {r : ℕ} :
    A.factorizationRank ≤ r ↔ A.HasFactorizationOfSize r := by
  refine ⟨hasFactorizationOfSize_mono (hasFactorizationOfSize_factorizationRank A), fun hr ↦ ?_⟩
  classical
  unfold factorizationRank
  convert Nat.find_min' (exists_hasFactorizationOfSize A) hr

theorem factorizationRank_def (A : Matrix m n R) :
    A.factorizationRank = sInf {r : ℕ | A.HasFactorizationOfSize r} := by
  apply le_antisymm
  · exact le_csInf (exists_hasFactorizationOfSize A) fun r hr ↦ factorizationRank_le_iff.mpr hr
  · exact Nat.sInf_le (hasFactorizationOfSize_factorizationRank A)

theorem lt_factorizationRank_iff {A : Matrix m n R} {r : ℕ} :
    r < A.factorizationRank ↔ ¬ A.HasFactorizationOfSize r := by
  rw [← not_le, factorizationRank_le_iff]

/-- A natural number `r` is a lower bound on `A.factorizationRank` if and only if every size-`s`
factorization of `A` satisfies `r ≤ s`. -/
theorem le_factorizationRank_iff {A : Matrix m n R} {r : ℕ} :
    r ≤ A.factorizationRank ↔ ∀ s, A.HasFactorizationOfSize s → r ≤ s := by
  constructor
  · intro hr s hs
    exact hr.trans (factorizationRank_le_iff.mpr hs)
  · intro h
    exact h A.factorizationRank (hasFactorizationOfSize_factorizationRank A)

theorem factorizationRank_eq_iff {A : Matrix m n R} {r : ℕ} :
    A.factorizationRank = r ↔
      A.HasFactorizationOfSize r ∧ ∀ s, A.HasFactorizationOfSize s → r ≤ s := by
  rw [le_antisymm_iff, factorizationRank_le_iff, le_factorizationRank_iff]

/-- In a sum of `r` outer products equal to `A` with `r ≤ A.factorizationRank`, no outer-product
summand can vanish. -/
theorem ne_zero_of_sum_vecMulVec_eq_of_le_factorizationRank {A : Matrix m n R} {r : ℕ}
    {u : Fin r → m → R} {v : Fin r → n → R}
    (hr : r ≤ A.factorizationRank) (hsum : ∑ k, vecMulVec (u k) (v k) = A) (k₀ : Fin r) :
    vecMulVec (u k₀) (v k₀) ≠ 0 := by
  intro hk₀
  rcases Nat.exists_eq_succ_of_ne_zero (Fin.pos k₀).ne' with ⟨r', rfl⟩
  let σ : Equiv.Perm (Fin (r' + 1)) := Equiv.swap k₀ (Fin.last r')
  have hA : A.HasFactorizationOfSize r' := by
    rw [hasFactorizationOfSize_iff_sum_vecMulVec]
    refine ⟨fun j ↦ u (σ j.castSucc), fun j ↦ v (σ j.castSucc), ?_⟩
    have hswap : ∑ k, vecMulVec (u (σ k)) (v (σ k)) = A := by
      rw [Equiv.sum_comp σ fun k ↦ vecMulVec (u k) (v k), hsum]
    rw [Fin.sum_univ_castSucc] at hswap
    simpa [σ, hk₀] using hswap
  have hle : A.factorizationRank ≤ r' := factorizationRank_le_iff.mpr hA
  omega

@[simp, grind =]
theorem factorizationRank_zero : (0 : Matrix m n R).factorizationRank = 0 := by
  rw [← Nat.le_zero, factorizationRank_le_iff]
  exact zero_hasFactorizationOfSize 0

@[simp, grind =]
theorem factorizationRank_eq_zero_iff {A : Matrix m n R} :
    A.factorizationRank = 0 ↔ A = 0 := by
  rw [← Nat.le_zero, factorizationRank_le_iff, hasFactorizationOfSize_zero_iff]

theorem factorizationRank_pos_iff {A : Matrix m n R} :
    0 < A.factorizationRank ↔ A ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, factorizationRank_eq_zero_iff]

/-- Every rank-one outer product `vecMulVec u v` has factorization rank at most `1`. -/
theorem factorizationRank_vecMulVec_le_one (u : m → R) (v : n → R) :
    (vecMulVec u v).factorizationRank ≤ 1 :=
  factorizationRank_le_iff.mpr (vecMulVec_hasFactorizationOfSize_one u v)

theorem factorizationRank_vecMulVec_of_ne_zero {u : m → R} {v : n → R}
    (h : vecMulVec u v ≠ 0) : (vecMulVec u v).factorizationRank = 1 := by
  have hle := factorizationRank_vecMulVec_le_one u v
  have hpos := factorizationRank_pos_iff.mpr h
  omega

/-- A matrix `A` has factorization rank `1` if and only if `A ≠ 0` and `A = vecMulVec u v` for
some vectors `u` and `v`. -/
theorem factorizationRank_eq_one_iff {A : Matrix m n R} :
    A.factorizationRank = 1 ↔ A ≠ 0 ∧ ∃ (u : m → R) (v : n → R), vecMulVec u v = A := by
  constructor
  · intro h
    have hne : A ≠ 0 := factorizationRank_pos_iff.mp (by omega)
    have h1 : A.HasFactorizationOfSize 1 := factorizationRank_le_iff.mp (by omega)
    exact ⟨hne, (hasFactorizationOfSize_one_iff A).mp h1⟩
  · rintro ⟨hne, u, v, rfl⟩
    exact factorizationRank_vecMulVec_of_ne_zero hne

/-- The factorization rank of `A : Matrix m n R` is at most the number of rows `Fintype.card m`. -/
theorem factorizationRank_le_card_left [Fintype m] (A : Matrix m n R) :
    A.factorizationRank ≤ Fintype.card m :=
  factorizationRank_le_iff.mpr (hasFactorizationOfSize_card_left A)

/-- Factorization rank is nonincreasing under right matrix multiplication:
`(A * B).factorizationRank ≤ A.factorizationRank`. -/
theorem factorizationRank_mul_le_left [Fintype l] (A : Matrix m l R) (B : Matrix l n R) :
    (A * B).factorizationRank ≤ A.factorizationRank :=
  factorizationRank_le_iff.mpr ((hasFactorizationOfSize_factorizationRank A).mul_right B)

/-- Factorization rank is nonincreasing under left matrix multiplication:
`(A * B).factorizationRank ≤ B.factorizationRank`. -/
theorem factorizationRank_mul_le_right [Fintype l] (A : Matrix m l R) (B : Matrix l n R) :
    (A * B).factorizationRank ≤ B.factorizationRank :=
  factorizationRank_le_iff.mpr ((hasFactorizationOfSize_factorizationRank B).mul_left A)

/-- Monotonicity of factorization rank under arbitrary submatrix extraction (without any
injectivity assumption on `f` or `g`). -/
theorem factorizationRank_submatrix_le [Finite n'] (A : Matrix m n R)
    (f : m' → m) (g : n' → n) :
    (A.submatrix f g).factorizationRank ≤ A.factorizationRank :=
  factorizationRank_le_iff.mpr ((hasFactorizationOfSize_factorizationRank A).submatrix f g)

/-- Invariance of factorization rank under bijective row and column submatrix reindexing. -/
@[simp, grind =]
theorem factorizationRank_submatrix [Finite n'] (e₁ : m' ≃ m) (e₂ : n' ≃ n)
    (A : Matrix m n R) :
    (A.submatrix e₁ e₂).factorizationRank = A.factorizationRank := by
  apply le_antisymm (factorizationRank_submatrix_le A e₁ e₂)
  simpa using factorizationRank_submatrix_le (A.submatrix e₁ e₂) e₁.symm e₂.symm

/-- Invariance of factorization rank under `Matrix.reindex` along row and column equivalences. -/
theorem factorizationRank_reindex [Finite n'] (e₁ : m ≃ m') (e₂ : n ≃ n')
    (A : Matrix m n R) :
    (reindex e₁ e₂ A).factorizationRank = A.factorizationRank := by
  simp

/-- Monotonicity of factorization rank along any semiring homomorphism `f : R →+* S`. -/
theorem factorizationRank_map_le [Semiring S] (A : Matrix m n R) (f : R →+* S) :
    (A.map f).factorizationRank ≤ A.factorizationRank :=
  factorizationRank_le_iff.mpr ((hasFactorizationOfSize_factorizationRank A).map f)

/-- Invariance of factorization rank along a semiring isomorphism `e : R ≃+* S`. -/
@[simp, grind =]
theorem factorizationRank_map_ringEquiv [Semiring S] (A : Matrix m n R) (e : R ≃+* S) :
    (A.map e).factorizationRank = A.factorizationRank := by
  apply le_antisymm (factorizationRank_map_le A e.toRingHom)
  have hinv : (A.map e).map e.symm = A := by
    ext i j
    simp
  simpa [hinv] using factorizationRank_map_le (A.map e) e.symm.toRingHom

/-- Subadditivity of factorization rank: `(A₁ + A₂).factorizationRank ≤ A₁.factorizationRank +
A₂.factorizationRank`. -/
theorem factorizationRank_add_le (A₁ A₂ : Matrix m n R) :
    (A₁ + A₂).factorizationRank ≤ A₁.factorizationRank + A₂.factorizationRank :=
  factorizationRank_le_iff.mpr <|
    (hasFactorizationOfSize_factorizationRank A₁).add (hasFactorizationOfSize_factorizationRank A₂)

/-- Finite-sum subadditivity of factorization rank. -/
theorem factorizationRank_sum_le {ι : Type*} (s : Finset ι) (f : ι → Matrix m n R) :
    (∑ i ∈ s, f i).factorizationRank ≤ ∑ i ∈ s, (f i).factorizationRank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (factorizationRank_add_le (f a) _).trans (Nat.add_le_add_left ih _)

end FactorizationRank

section FactorizationRankCardRight

variable {m n R : Type*} [Fintype n] [Semiring R]

/-- The factorization rank of `A : Matrix m n R` is at most the number of columns `Fintype.card n`.
-/
theorem factorizationRank_le_card_right (A : Matrix m n R) :
    A.factorizationRank ≤ Fintype.card n :=
  factorizationRank_le_iff.mpr (hasFactorizationOfSize_card_right A)

/-- For finite row and column index types, `A.factorizationRank ≤ min (card m) (card n)`. -/
theorem factorizationRank_le_min_card [Fintype m] (A : Matrix m n R) :
    A.factorizationRank ≤ min (Fintype.card m) (Fintype.card n) :=
  le_min (factorizationRank_le_card_left A) (factorizationRank_le_card_right A)

end FactorizationRankCardRight

section FactorizationRankBlocks

variable {m₁ m₂ n₁ n₂ R : Type*} [Finite n₁] [Finite n₂] [Semiring R]

/-- The upper-left block `A₁` of a `2 × 2` block matrix has factorization rank at most that of the
ambient block matrix. -/
theorem le_factorizationRank_fromBlocks₁₁
    (A₁ : Matrix m₁ n₁ R) (B₁ : Matrix m₁ n₂ R)
    (B₂ : Matrix m₂ n₁ R) (A₂ : Matrix m₂ n₂ R) :
    A₁.factorizationRank ≤ (fromBlocks A₁ B₁ B₂ A₂).factorizationRank := by
  have hsub : (fromBlocks A₁ B₁ B₂ A₂).submatrix Sum.inl Sum.inl = A₁ := by
    ext i j
    simp
  simpa [hsub] using factorizationRank_submatrix_le (fromBlocks A₁ B₁ B₂ A₂) Sum.inl Sum.inl

/-- The lower-right block `A₂` of a `2 × 2` block matrix has factorization rank at most that of the
ambient block matrix. -/
theorem le_factorizationRank_fromBlocks₂₂
    (A₁ : Matrix m₁ n₁ R) (B₁ : Matrix m₁ n₂ R)
    (B₂ : Matrix m₂ n₁ R) (A₂ : Matrix m₂ n₂ R) :
    A₂.factorizationRank ≤ (fromBlocks A₁ B₁ B₂ A₂).factorizationRank := by
  have hsub : (fromBlocks A₁ B₁ B₂ A₂).submatrix Sum.inr Sum.inr = A₂ := by
    ext i j
    simp
  simpa [hsub] using factorizationRank_submatrix_le (fromBlocks A₁ B₁ B₂ A₂) Sum.inr Sum.inr

/-- Diagonal `2 × 2` block upper bound on factorization rank. -/
theorem factorizationRank_fromBlocks_zero_le
    (A₁ : Matrix m₁ n₁ R) (A₂ : Matrix m₂ n₂ R) :
    (fromBlocks A₁ (0 : Matrix m₁ n₂ R) (0 : Matrix m₂ n₁ R) A₂).factorizationRank ≤
      A₁.factorizationRank + A₂.factorizationRank :=
  factorizationRank_le_iff.mpr <|
    (hasFactorizationOfSize_factorizationRank A₁).fromBlocks_zero
      (hasFactorizationOfSize_factorizationRank A₂)

end FactorizationRankBlocks

section FactorizationRankTranspose

variable {m n R : Type*} [Finite m] [Finite n] [CommSemiring R]

/-- Over a commutative semiring, factorization rank is invariant under matrix transposition. -/
@[simp, grind =]
theorem factorizationRank_transpose (A : Matrix m n R) :
    Aᵀ.factorizationRank = A.factorizationRank := by
  apply le_antisymm
  · exact factorizationRank_le_iff.mpr (hasFactorizationOfSize_factorizationRank A).transpose
  · simpa using
      factorizationRank_le_iff.mpr (hasFactorizationOfSize_factorizationRank Aᵀ).transpose

end FactorizationRankTranspose

/-! ### Coincidence with column rank over a field -/

section Field

variable {m n K : Type*} [Finite n] [Field K]

/-- Over a field `K`, the factorization rank `A.factorizationRank` coincides with the
linear-algebraic rank `A.rank = Module.finrank K (LinearMap.range A.mulVecLin)`. -/
theorem factorizationRank_eq_rank (A : Matrix m n K) :
    A.factorizationRank = A.rank := by
  have : Fintype n := Fintype.ofFinite n
  apply le_antisymm
  · rw [factorizationRank_le_iff]
    let W := LinearMap.range A.mulVecLin
    have hfin : Module.Finite K W := Module.Finite.range A.mulVecLin
    let b : Module.Basis (Fin (Module.finrank K W)) K W := Module.finBasis K W
    have hcol : ∀ j : n, A.col j ∈ W := by
      intro j
      classical
      refine ⟨Pi.single j 1, ?_⟩
      ext i
      simp [mulVec]
    let B : Matrix m (Fin (Module.finrank K W)) K := of fun i k ↦ (b k : m → K) i
    let C : Matrix (Fin (Module.finrank K W)) n K :=
      of fun k j ↦ b.repr ⟨A.col j, hcol j⟩ k
    have hBC : B * C = A := by
      ext i j
      have hsum := congr_arg (fun w : W ↦ (w : m → K) i) (b.sum_repr ⟨A.col j, hcol j⟩)
      simp only [SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Submodule.coe_sum] at hsum
      simpa [B, C, Matrix.mul_apply, mul_comm] using hsum
    rw [← A.finrank_range_mulVecLin]
    exact ⟨B, C, hBC⟩
  · rcases hasFactorizationOfSize_factorizationRank A with ⟨B, C, hBC⟩
    have hmul : A.mulVecLin = B.mulVecLin.comp C.mulVecLin := by
      rw [← mulVecLin_mul, hBC]
    have hrange : LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin := by
      rw [hmul]
      exact LinearMap.range_comp_le_range C.mulVecLin B.mulVecLin
    have hle1 :
        Module.finrank K (LinearMap.range A.mulVecLin) ≤
          Module.finrank K (LinearMap.range B.mulVecLin) :=
      Submodule.finrank_mono hrange
    have hle2 :
        Module.finrank K (LinearMap.range B.mulVecLin) ≤
          Module.finrank K (Fin A.factorizationRank → K) :=
      B.mulVecLin.finrank_range_le
    rw [← A.finrank_range_mulVecLin]
    simpa using hle1.trans hle2

/-- Over any field `K`, the identity matrix on a finite index type `n` has factorization rank
`Fintype.card n`. -/
@[simp, grind =]
theorem factorizationRank_one [Fintype n] [DecidableEq n] :
    (1 : Matrix n n K).factorizationRank = Fintype.card n := by
  rw [factorizationRank_eq_rank, Matrix.rank_one]

end Field

end Matrix
