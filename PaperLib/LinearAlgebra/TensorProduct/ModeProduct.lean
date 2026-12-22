module

public import PaperLib.LinearAlgebra.TensorProduct.OuterProduct

/-!
# Matrix–Tensor Mode Products, Orthonormal Columns, and Mode Projectors

This module develops matrices with orthonormal columns (`Matrix.IsOrthonormalCols`), heterogeneous
all-mode multilinear contractions, rectangular single-mode products with sequential folding, and
grid-preserving square mode endomorphisms and prefix projectors with Pythagorean Frobenius error
decompositions inside `namespace Matrix`.

## Main declarations

* `Matrix.IsOrthonormalCols`, `Matrix.givensFinTwo`: rectangular matrices satisfying `Qᵀ * Q = 1`,
  injectivity, rank, Gram and recovery laws, and nontrivial `Fin 2` witnesses.
* `Matrix.multilinearContract`, `Matrix.multilinearContractLinearMap`,
  `Matrix.frobeniusInner_multilinearContract_left`,
  `Matrix.frobeniusNorm_multilinearContract_of_isOrthonormalCols`: all-mode multilinear
  contraction, rank-one and composition calculus, transpose adjointness, and Frobenius isometry.
* `Matrix.modeProd`, `Matrix.modeProdLinearMap`, `Matrix.seqModeProd`,
  `Matrix.seqModeProd_eq_multilinearContract`: rectangular single-mode matrix–tensor products,
  same-mode composition, distinct-mode commutativity, and sequential folding across `Fin d`.
* `Matrix.singleModeEndo`, `Matrix.modeEndo`, `Matrix.modeEndoLinearMap`,
  `Matrix.prefixProjMatrix`, `Matrix.sq_frobeniusNorm_sub_multilinearContract_proj_eq_sum`:
  square mode endomorphisms and sequential Pythagorean error decomposition for mode projectors.
-/

public section

namespace Matrix

/-! ### 1. Matrices with orthonormal columns (`Matrix.IsOrthonormalCols`) -/

section IsOrthonormalCols

/-- A rectangular matrix `Q : Matrix m n R` has *orthonormal columns* if `Qᵀ * Q = 1`. -/
def IsOrthonormalCols {m n R : Type*} [Fintype m] [DecidableEq n] [Semiring R]
    (Q : Matrix m n R) : Prop := Qᵀ * Q = 1

/-- Definitional expansion of `Matrix.IsOrthonormalCols`. -/
theorem isOrthonormalCols_def {m n R : Type*} [Fintype m] [DecidableEq n] [Semiring R]
    (Q : Matrix m n R) : Q.IsOrthonormalCols ↔ Qᵀ * Q = 1 := Iff.rfl

/-- Simplification equivalence `Q.IsOrthonormalCols ↔ Qᵀ * Q = 1`. -/
@[simp, grind =] theorem isOrthonormalCols_iff {m n R : Type*} [Fintype m] [DecidableEq n]
    [Semiring R] {Q : Matrix m n R} : Q.IsOrthonormalCols ↔ Qᵀ * Q = 1 := Iff.rfl

/-- The square identity matrix `1` has orthonormal columns. -/
theorem isOrthonormalCols_one {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R] :
    (1 : Matrix n n R).IsOrthonormalCols := by simp

/-- Over a commutative semiring, `Matrix.IsOrthonormalCols` is closed under multiplication. -/
theorem IsOrthonormalCols.mul {m n p R : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [DecidableEq p] [CommSemiring R] {Q₁ : Matrix m n R} {Q₂ : Matrix n p R}
    (h₁ : Q₁.IsOrthonormalCols) (h₂ : Q₂.IsOrthonormalCols) : (Q₁ * Q₂).IsOrthonormalCols := by
  rw [isOrthonormalCols_iff, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q₁ᵀ,
    isOrthonormalCols_iff.mp h₁, Matrix.one_mul, isOrthonormalCols_iff.mp h₂]

/-- If `Q : Matrix m n R` has orthonormal columns over a semiring `R`, `Q.mulVec` is injective. -/
theorem IsOrthonormalCols.mulVec_injective {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Semiring R] {Q : Matrix m n R} (hQ : Q.IsOrthonormalCols) : Function.Injective Q.mulVec := by
  intro x y hxy
  have hmul : (Qᵀ * Q) *ᵥ x = (Qᵀ * Q) *ᵥ y := by rw [← mulVec_mulVec, ← mulVec_mulVec, hxy]
  simpa only [isOrthonormalCols_iff.mp hQ, one_mulVec] using hmul

/-- Over a commutative semiring, `Q.IsOrthonormalCols` implies `Q.mulVecLin` is injective. -/
theorem IsOrthonormalCols.mulVecLin_injective {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [CommSemiring R] {Q : Matrix m n R} (hQ : Q.IsOrthonormalCols) :
    Function.Injective Q.mulVecLin := hQ.mulVec_injective

/-- Over any commutative semiring satisfying `StrongRankCondition` (including `ℝ` and every field),
a matrix `Q : Matrix m n R` with orthonormal columns has rank `Fintype.card n`. -/
theorem IsOrthonormalCols.rank_eq_card {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [CommSemiring R] [StrongRankCondition R] {Q : Matrix m n R} (hQ : Q.IsOrthonormalCols) :
    Q.rank = Fintype.card n := by
  rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hQ.mulVecLin_injective,
    Module.finrank_fintype_fun_eq_card]

/-- Under `StrongRankCondition`, `Q : Matrix (Fin m) (Fin r) R` with `Qᵀ * Q = 1` has rank `r`. -/
theorem IsOrthonormalCols.rank_eq {m r : ℕ} {R : Type*} [CommSemiring R] [StrongRankCondition R]
    {Q : Matrix (Fin m) (Fin r) R} (hQ : Q.IsOrthonormalCols) : Q.rank = r :=
  hQ.rank_eq_card.trans (Fintype.card_fin r)

/-- If `Q : Matrix m n R` has orthonormal columns over a commutative semiring satisfying
`StrongRankCondition`, then `Fintype.card n ≤ Fintype.card m`. -/
theorem IsOrthonormalCols.card_le {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [CommSemiring R] [StrongRankCondition R] {Q : Matrix m n R} (hQ : Q.IsOrthonormalCols) :
    Fintype.card n ≤ Fintype.card m := hQ.rank_eq_card ▸ Q.rank_le_card_height

/-- Under `StrongRankCondition`, `Q.IsOrthonormalCols` on `Fin m × Fin r` implies `r ≤ m`. -/
theorem IsOrthonormalCols.le_of_fin {m r : ℕ} {R : Type*} [CommSemiring R] [StrongRankCondition R]
    {Q : Matrix (Fin m) (Fin r) R} (hQ : Q.IsOrthonormalCols) : r ≤ m := by
  simpa only [Fintype.card_fin] using hQ.card_le

/-- Orthonormal columns preserve Gram matrices: `(Q * R₀)ᵀ * (Q * R₀) = R₀ᵀ * R₀`. -/
theorem IsOrthonormalCols.transpose_mul_self_mul {m n p R : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [CommSemiring R] {Q : Matrix m n R} (hQ : Q.IsOrthonormalCols)
    (R₀ : Matrix n p R) : (Q * R₀)ᵀ * (Q * R₀) = R₀ᵀ * R₀ := by
  calc (Q * R₀)ᵀ * (Q * R₀) = R₀ᵀ * (Qᵀ * Q) * R₀ := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = R₀ᵀ * R₀ := by rw [isOrthonormalCols_iff.mp hQ, Matrix.mul_one]

/-- Coefficient recovery under orthonormal columns: if `M = Q * R₀`, then `Qᵀ * M = R₀`. -/
theorem IsOrthonormalCols.transpose_mul_of_eq_mul {m n p R : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Semiring R] {Q : Matrix m n R} (hQ : Q.IsOrthonormalCols) {M : Matrix m p R}
    {R₀ : Matrix n p R} (hM : M = Q * R₀) : Qᵀ * M = R₀ := by
  rw [hM, ← Matrix.mul_assoc, isOrthonormalCols_iff.mp hQ, Matrix.one_mul]

/-- Symmetric orientation of coefficient recovery: `M = Q * R₀ → R₀ = Qᵀ * M`. -/
theorem IsOrthonormalCols.eq_transpose_mul_of_eq_mul {m n p R : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Semiring R] {Q : Matrix m n R} (hQ : Q.IsOrthonormalCols) {M : Matrix m p R}
    {R₀ : Matrix n p R} (hM : M = Q * R₀) : R₀ = Qᵀ * M := (hQ.transpose_mul_of_eq_mul hM).symm

/-- The `2 × 2` real Givens rotation matrix `[[3/5, -4/5], [4/5, 3/5]]` via `Matrix.of`. -/
noncomputable def givensFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then (3 : ℝ) / 5 else -((4 : ℝ) / 5))
    else (if j = 0 then (4 : ℝ) / 5 else (3 : ℝ) / 5)

/-- Definitional expansion of `Matrix.givensFinTwo`. -/
theorem givensFinTwo_def : givensFinTwo = Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (3 : ℝ) / 5 else -((4 : ℝ) / 5))
    else (if j = 0 then (4 : ℝ) / 5 else (3 : ℝ) / 5) := by rfl

/-- `Matrix.givensFinTwo` has orthonormal columns (`givensFinTwoᵀ * givensFinTwo = 1`). -/
theorem isOrthonormalCols_givensFinTwo : givensFinTwo.IsOrthonormalCols := by
  rw [isOrthonormalCols_iff]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [givensFinTwo, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- `Matrix.givensFinTwo` has nonzero off-diagonal entry `-4/5` at `(0, 1)`. -/
theorem givensFinTwo_offDiag_ne_zero : givensFinTwo 0 1 ≠ 0 := by simp [givensFinTwo]

/-- Positive non-vacuity witness on `Matrix (Fin 2) (Fin 2) ℝ` with `Q 0 1 ≠ 0`. -/
theorem exists_isOrthonormalCols_fin_two :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℝ, Q.IsOrthonormalCols ∧ Q 0 1 ≠ 0 :=
  ⟨givensFinTwo, isOrthonormalCols_givensFinTwo, givensFinTwo_offDiag_ne_zero⟩

/-- Over a nontrivial semiring and nonempty column type, `0` does not have orthonormal columns. -/
theorem not_isOrthonormalCols_zero {m n R : Type*} [Fintype m] [Nonempty n] [DecidableEq n]
    [Semiring R] [Nontrivial R] : ¬ (0 : Matrix m n R).IsOrthonormalCols := by
  obtain ⟨j⟩ := ‹Nonempty n›; rw [isOrthonormalCols_iff]
  intro h; have hj := congr_fun (congr_fun h j) j; simp at hj

/-- Negative non-tautology witness on `Matrix (Fin 2) (Fin 2) ℝ` witnessed by `0`. -/
theorem exists_not_isOrthonormalCols_fin_two :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℝ, ¬ Q.IsOrthonormalCols := ⟨0, not_isOrthonormalCols_zero⟩

end IsOrthonormalCols

/-! ### 2. All-mode multilinear contraction, single-mode products, and orthogonal mode projectors -/

section MultilinearContract

private lemma sum_ite_val_eq_mul {R : Type*} [Semiring R] {a b : ℕ} (hab : a = b) (i : Fin a)
    (f : Fin b → R) :
    ∑ x : Fin b, (if i.val = x.val then (1 : R) else 0) * f x = f (Fin.cast hab i) := by
  rw [Finset.sum_eq_single (Fin.cast hab i)
    (fun x _ hx ↦ by simp [show i.val ≠ x.val from fun heq ↦ hx (Fin.ext heq.symm)])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]; simp

private lemma sum_mul_ite_val_eq {R : Type*} [Semiring R] {a b : ℕ} (hab : a = b) (f : Fin a → R)
    (j : Fin b) :
    ∑ x : Fin a, f x * (if x.val = j.val then (1 : R) else 0) = f (Fin.cast hab.symm j) := by
  rw [Finset.sum_eq_single (Fin.cast hab.symm j)
    (fun x _ hx ↦ by simp [show x.val ≠ j.val from fun heq ↦ hx (Fin.ext heq)])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]; simp

section CommSemiring
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ Ω Φ : ι → Type*} {R : Type*} [CommSemiring R]

/-- Heterogeneous all-mode multilinear contraction
`fun ω ↦ ∑ θ, (∏ k, U k (ω k) (θ k)) * G θ` transporting coordinate arrays from `Θ` to `Ω`. -/
def multilinearContract [∀ k, Fintype (Θ k)]
    (U : (k : ι) → Matrix (Ω k) (Θ k) R) (G : ((k : ι) → Θ k) → R) : ((k : ι) → Ω k) → R :=
  fun ω ↦ ∑ θ : (k : ι) → Θ k, (∏ k : ι, U k (ω k) (θ k)) * G θ

/-- Definitional expansion of `Matrix.multilinearContract`. -/
theorem multilinearContract_def [∀ k, Fintype (Θ k)]
    (U : (k : ι) → Matrix (Ω k) (Θ k) R) (G : ((k : ι) → Θ k) → R) :
    multilinearContract U G =
      fun ω ↦ ∑ θ : (k : ι) → Θ k, (∏ k : ι, U k (ω k) (θ k)) * G θ := by rfl

/-- Coordinate evaluation of `Matrix.multilinearContract U G` at `ω`. -/
@[simp, grind =] theorem multilinearContract_apply [∀ k, Fintype (Θ k)]
    (U : (k : ι) → Matrix (Ω k) (Θ k) R) (G : ((k : ι) → Θ k) → R) (ω : (k : ι) → Ω k) :
    multilinearContract U G ω = ∑ θ : (k : ι) → Θ k, (∏ k : ι, U k (ω k) (θ k)) * G θ := by rfl

/-- `Matrix.multilinearContract U` maps the zero tensor `0` to `0`. -/
@[simp, grind =] theorem multilinearContract_zero [∀ k, Fintype (Θ k)]
    (U : (k : ι) → Matrix (Ω k) (Θ k) R) : multilinearContract U 0 = 0 := by ext ω; simp

/-- `Matrix.multilinearContract` is additive in the tensor argument `G`. -/
theorem multilinearContract_add [∀ k, Fintype (Θ k)]
    (U : (k : ι) → Matrix (Ω k) (Θ k) R) (G₁ G₂ : ((k : ι) → Θ k) → R) :
    multilinearContract U (G₁ + G₂) = multilinearContract U G₁ + multilinearContract U G₂ := by
  ext ω; simp [mul_add, Finset.sum_add_distrib]

/-- `Matrix.multilinearContract` commutes with scalar multiplication in `G`. -/
theorem multilinearContract_smul [∀ k, Fintype (Θ k)]
    (U : (k : ι) → Matrix (Ω k) (Θ k) R) (c : R) (G : ((k : ι) → Θ k) → R) :
    multilinearContract U (c • G) = c • multilinearContract U G := by
  ext ω; simp only [multilinearContract_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Bundled `R`-linear map `G ↦ multilinearContract U G` for fixed mode matrices `U`. -/
def multilinearContractLinearMap [∀ k, Fintype (Θ k)] (U : (k : ι) → Matrix (Ω k) (Θ k) R) :
    (((k : ι) → Θ k) → R) →ₗ[R] (((k : ι) → Ω k) → R) :=
  { toFun := multilinearContract U, map_add' := multilinearContract_add U
    map_smul' := multilinearContract_smul U }

/-- Definitional expansion of `Matrix.multilinearContractLinearMap`. -/
theorem multilinearContractLinearMap_def [∀ k, Fintype (Θ k)]
    (U : (k : ι) → Matrix (Ω k) (Θ k) R) : multilinearContractLinearMap U =
      { toFun := multilinearContract U, map_add' := multilinearContract_add U
        map_smul' := multilinearContract_smul U } := by rfl

/-- Evaluation of `Matrix.multilinearContractLinearMap U` on `G`. -/
@[simp, grind =] theorem multilinearContractLinearMap_apply [∀ k, Fintype (Θ k)]
    (U : (k : ι) → Matrix (Ω k) (Θ k) R) (G : ((k : ι) → Θ k) → R) :
    multilinearContractLinearMap U G = multilinearContract U G := by rfl

/-- `Matrix.multilinearContract` commutes with finite sums in the tensor argument `G`. -/
theorem multilinearContract_sum {α : Type*} [∀ k, Fintype (Θ k)] (s : Finset α)
    (U : (k : ι) → Matrix (Ω k) (Θ k) R) (G : α → ((k : ι) → Θ k) → R) :
    multilinearContract U (∑ a ∈ s, G a) = ∑ a ∈ s, multilinearContract U (G a) :=
  map_sum (multilinearContractLinearMap U) G s

/-- All-mode multilinear contraction sends `outerProd u` to `outerProd (fun k ↦ (U k) *ᵥ (u k))`. -/
theorem multilinearContract_outerProd [∀ k, Fintype (Θ k)]
    (U : (k : ι) → Matrix (Ω k) (Θ k) R) (u : (k : ι) → Θ k → R) :
    multilinearContract U (outerProd u) = outerProd (fun k ↦ (U k) *ᵥ (u k)) := by
  ext ω
  have h : multilinearContract U (outerProd u) ω =
      ∑ θ : (k : ι) → Θ k, outerProd (fun k θ_k ↦ U k (ω k) θ_k * u k θ_k) θ := by
    simp only [multilinearContract_apply, outerProd_apply, ← Finset.prod_mul_distrib]
  rw [h, sum_outerProd, outerProd_apply]; rfl

/-- Composition of `Matrix.multilinearContract` along `U` then `V` equals `fun k ↦ V k * U k`. -/
theorem multilinearContract_multilinearContract [∀ k, Fintype (Θ k)] [∀ k, Fintype (Ω k)]
    (V : (k : ι) → Matrix (Φ k) (Ω k) R) (U : (k : ι) → Matrix (Ω k) (Θ k) R)
    (G : ((k : ι) → Θ k) → R) : multilinearContract V (multilinearContract U G) =
      multilinearContract (fun k ↦ V k * U k) G := by
  ext φ; simp only [multilinearContract_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  have hfactor :
      (∑ ω : (k : ι) → Ω k, (∏ k : ι, V k (φ k) (ω k)) * ((∏ k : ι, U k (ω k) (θ k)) * G θ)) =
        (∑ ω : (k : ι) → Ω k, outerProd (fun k ω_k ↦ V k (φ k) ω_k * U k ω_k (θ k)) ω) * G θ := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun ω _ ↦ by
      simp only [outerProd_apply, Finset.prod_mul_distrib, mul_assoc]
  rw [hfactor, sum_outerProd]; rfl

/-- Contracting along identity matrices in every mode acts as the identity on coordinate arrays. -/
@[simp, grind =] theorem multilinearContract_one [∀ k, Fintype (Θ k)] [∀ k, DecidableEq (Θ k)]
    (G : ((k : ι) → Θ k) → R) :
    multilinearContract (fun k ↦ (1 : Matrix (Θ k) (Θ k) R)) G = G := by
  ext ω; rw [multilinearContract_apply,
    Finset.sum_eq_single ω (fun θ _ hne ↦ ?_) (fun h ↦ False.elim (h (Finset.mem_univ ω)))]
  · simp
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp (Ne.symm hne)
    have hzero : (∏ j : ι, (1 : Matrix (Θ j) (Θ j) R) (ω j) (θ j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.one_apply_ne hk)
    rw [hzero, zero_mul]

end CommSemiring

section CommRing
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ Ω : ι → Type*} [∀ k, Fintype (Θ k)]
  {R : Type*} [CommRing R]

/-- `Matrix.multilinearContract U` commutes with negation in `G`. -/
@[simp, grind =] theorem multilinearContract_neg (U : (k : ι) → Matrix (Ω k) (Θ k) R)
    (G : ((k : ι) → Θ k) → R) : multilinearContract U (-G) = -multilinearContract U G :=
  map_neg (multilinearContractLinearMap U) G

/-- `Matrix.multilinearContract` commutes with subtraction in the tensor argument `G`. -/
theorem multilinearContract_sub (U : (k : ι) → Matrix (Ω k) (Θ k) R) (G₁ G₂ : ((k : ι) → Θ k) → R) :
    multilinearContract U (G₁ - G₂) = multilinearContract U G₁ - multilinearContract U G₂ :=
  map_sub (multilinearContractLinearMap U) G₁ G₂

end CommRing

section RealAdjointAndIsometry
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ Ω : ι → Type*}
  [∀ k, Fintype (Θ k)] [∀ k, Fintype (Ω k)]

/-- Frobenius transpose adjointness of `Matrix.multilinearContract`:
`⟨multilinearContract U A, B⟩_F = ⟨A, multilinearContract (fun k ↦ (U k)ᵀ) B⟩_F`. -/
theorem frobeniusInner_multilinearContract_left (U : (k : ι) → Matrix (Ω k) (Θ k) ℝ)
    (A : ((k : ι) → Θ k) → ℝ) (B : ((k : ι) → Ω k) → ℝ) :
    frobeniusInner (multilinearContract U A) B =
      frobeniusInner A (multilinearContract (fun k ↦ (U k)ᵀ) B) := by
  simp only [frobeniusInner_def, multilinearContract_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun θ _ ↦ Finset.sum_congr rfl fun ω _ ↦ ?_
  simp only [transpose_apply]; ring

/-- Under `IsOrthonormalCols` on each `U k`, `multilinearContract U` preserves `frobeniusInner`. -/
theorem frobeniusInner_multilinearContract_of_isOrthonormalCols [∀ k, DecidableEq (Θ k)]
    {U : (k : ι) → Matrix (Ω k) (Θ k) ℝ} (hU : ∀ k : ι, (U k).IsOrthonormalCols)
    (A B : ((k : ι) → Θ k) → ℝ) :
    frobeniusInner (multilinearContract U A) (multilinearContract U B) = frobeniusInner A B := by
  rw [frobeniusInner_multilinearContract_left, multilinearContract_multilinearContract,
    show (fun k ↦ (U k)ᵀ * U k) = fun k ↦ 1 from funext fun k ↦ isOrthonormalCols_iff.mp (hU k),
    multilinearContract_one]

/-- Under `IsOrthonormalCols` on each `U k`, `multilinearContract U` preserves `frobeniusNorm`. -/
theorem frobeniusNorm_multilinearContract_of_isOrthonormalCols [∀ k, DecidableEq (Θ k)]
    {U : (k : ι) → Matrix (Ω k) (Θ k) ℝ} (hU : ∀ k : ι, (U k).IsOrthonormalCols)
    (A : ((k : ι) → Θ k) → ℝ) : frobeniusNorm (multilinearContract U A) = frobeniusNorm A := by
  rw [frobeniusNorm_def, frobeniusNorm_def,
    frobeniusInner_multilinearContract_of_isOrthonormalCols hU]

end RealAdjointAndIsometry

section SingleModeProduct

/-- Multi-index obtained from `i : (d : ι) → Fin (Function.update n k m d)` by replacing the
`k`-th coordinate with `j : Fin (n k)`. -/
def updateModeIndex {ι : Type*} [DecidableEq ι] {n : ι → ℕ} (k : ι) {m : ℕ}
    (i : (d : ι) → Fin (Function.update n k m d)) (j : Fin (n k)) (d : ι) : Fin (n d) :=
  if h : d = k then Fin.cast (congr_arg n h.symm) j
  else Fin.cast (Function.update_of_ne h m n) (i d)

/-- Definitional expansion of `Matrix.updateModeIndex`. -/
theorem updateModeIndex_def {ι : Type*} [DecidableEq ι] {n : ι → ℕ} (k : ι) {m : ℕ}
    (i : (d : ι) → Fin (Function.update n k m d)) (j : Fin (n k)) (d : ι) :
    updateModeIndex k i j d = if h : d = k then Fin.cast (congr_arg n h.symm) j
      else Fin.cast (Function.update_of_ne h m n) (i d) := by rfl

/-- Evaluating `Matrix.updateModeIndex k i j` at mode `k` returns `j`. -/
@[simp, grind =] theorem updateModeIndex_same {ι : Type*} [DecidableEq ι] {n : ι → ℕ} (k : ι)
    {m : ℕ} (i : (d : ι) → Fin (Function.update n k m d)) (j : Fin (n k)) :
    updateModeIndex k i j k = j := by simp [updateModeIndex]

/-- Off-mode evaluation of `Matrix.updateModeIndex` for `d ≠ k`. -/
theorem updateModeIndex_ne {ι : Type*} [DecidableEq ι] {n : ι → ℕ} {k d : ι} (h : d ≠ k) {m : ℕ}
    (i : (d : ι) → Fin (Function.update n k m d)) (j : Fin (n k)) :
    updateModeIndex k i j d = Fin.cast (Function.update_of_ne h m n) (i d) := by
  simp [updateModeIndex, h]

/-- Mode factor family replacing mode `k` of `u : (d : ι) → Fin (n d) → R` with `w : Fin m → R`. -/
def updateModeFactor {ι R : Type*} [DecidableEq ι] {n : ι → ℕ} (u : (d : ι) → Fin (n d) → R)
    (k : ι) {m : ℕ} (w : Fin m → R) (d : ι) (a : Fin (Function.update n k m d)) : R :=
  if h : d = k then
    w (Fin.cast ((congr_arg (Function.update n k m) h).trans (Function.update_self k m n)) a)
  else u d (Fin.cast (Function.update_of_ne h m n) a)

/-- Definitional expansion of `Matrix.updateModeFactor`. -/
theorem updateModeFactor_def {ι R : Type*} [DecidableEq ι] {n : ι → ℕ}
    (u : (d : ι) → Fin (n d) → R) (k : ι) {m : ℕ} (w : Fin m → R) (d : ι)
    (a : Fin (Function.update n k m d)) : updateModeFactor u k w d a = if h : d = k then
        w (Fin.cast ((congr_arg (Function.update n k m) h).trans (Function.update_self k m n)) a)
      else u d (Fin.cast (Function.update_of_ne h m n) a) := by rfl

section SemiringMatrix
variable {ι R : Type*} [DecidableEq ι] [CommSemiring R]

/-- Mode-matrix family equal to `M` on mode `k` and the Kronecker-delta matrix on modes `d ≠ k`. -/
def singleModeMatrix (n : ι → ℕ) (k : ι) {m : ℕ} (M : Matrix (Fin m) (Fin (n k)) R) (d : ι) :
    Matrix (Fin (Function.update n k m d)) (Fin (n d)) R := Matrix.of fun a b ↦
  if h : d = k then
    M (Fin.cast ((congr_arg (Function.update n k m) h).trans (Function.update_self k m n)) a)
      (Fin.cast (congr_arg n h) b) else if a.val = b.val then 1 else 0

/-- Definitional expansion of `Matrix.singleModeMatrix`. -/
theorem singleModeMatrix_def (n : ι → ℕ) (k : ι) {m : ℕ} (M : Matrix (Fin m) (Fin (n k)) R)
    (d : ι) : singleModeMatrix n k M d = Matrix.of fun a b ↦ if h : d = k then
        M (Fin.cast ((congr_arg (Function.update n k m) h).trans (Function.update_self k m n)) a)
          (Fin.cast (congr_arg n h) b) else if a.val = b.val then 1 else 0 := by rfl

@[simp] private lemma singleModeMatrix_apply_same (n : ι → ℕ) (k : ι) {m : ℕ}
    (M : Matrix (Fin m) (Fin (n k)) R) (a : Fin (Function.update n k m k)) (b : Fin (n k)) :
    singleModeMatrix n k M k a b = M (Fin.cast (Function.update_self k m n) a) b := by
  simp [singleModeMatrix]

private lemma singleModeMatrix_apply_ne (n : ι → ℕ) {k d : ι} (h : d ≠ k) {m : ℕ}
    (M : Matrix (Fin m) (Fin (n k)) R) (a : Fin (Function.update n k m d)) (b : Fin (n d)) :
    singleModeMatrix n k M d a b = if a.val = b.val then 1 else 0 := by simp [singleModeMatrix, h]

section Fintype
variable [Fintype ι]

/-- Single-mode rectangular matrix–tensor product `G ×_k M`, contracting mode `k` of `G` by
`M : Matrix (Fin m) (Fin (n k)) R` and updating dimension `n k` to `m`. -/
def modeProd {n : ι → ℕ} (k : ι) {m : ℕ} (M : Matrix (Fin m) (Fin (n k)) R)
    (G : ((d : ι) → Fin (n d)) → R) : ((d : ι) → Fin (Function.update n k m d)) → R :=
  multilinearContract (singleModeMatrix n k M) G

/-- Definitional expansion of `Matrix.modeProd`. -/
theorem modeProd_def {n : ι → ℕ} (k : ι) {m : ℕ} (M : Matrix (Fin m) (Fin (n k)) R)
    (G : ((d : ι) → Fin (n d)) → R) :
    modeProd k M G = multilinearContract (singleModeMatrix n k M) G := by rfl

/-- One-dimensional fiber contraction formula for `Matrix.modeProd`:
`(G ×_k M) i = ∑ j : Fin (n k), M (i k) j * G (updateModeIndex k i j)`. -/
theorem modeProd_apply {n : ι → ℕ} (k : ι) {m : ℕ} (M : Matrix (Fin m) (Fin (n k)) R)
    (G : ((d : ι) → Fin (n d)) → R) (i : (d : ι) → Fin (Function.update n k m d)) :
    modeProd k M G i = ∑ j : Fin (n k),
      M (Fin.cast (Function.update_self k m n) (i k)) j * G (updateModeIndex k i j) := by
  rw [modeProd_def, multilinearContract_apply]
  have hinj : Set.InjOn (updateModeIndex k i) (Finset.univ : Finset (Fin (n k))) :=
    fun j₁ _ j₂ _ h ↦ by simpa only [updateModeIndex_same] using congr_fun h k
  have himg : ∀ j : Fin (n k),
      M (Fin.cast (Function.update_self k m n) (i k)) j * G (updateModeIndex k i j) =
        (∏ d : ι, singleModeMatrix n k M d (i d) (updateModeIndex k i j d)) *
          G (updateModeIndex k i j) := fun j ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), updateModeIndex_same,
      singleModeMatrix_apply_same]
    have hrest : (∏ d ∈ Finset.univ.erase k,
        singleModeMatrix n k M d (i d) (updateModeIndex k i j d)) = 1 :=
      Finset.prod_eq_one fun d hd ↦ by
        have hdk : d ≠ k := Finset.ne_of_mem_erase hd
        rw [singleModeMatrix_apply_ne n hdk, updateModeIndex_ne hdk]; simp
    rw [hrest, mul_one]
  simp_rw [himg]; have himage := Finset.sum_image (f := fun θ : (d : ι) → Fin (n d) ↦
    (∏ d : ι, singleModeMatrix n k M d (i d) (θ d)) * G θ) hinj
  refine (Finset.sum_subset (Finset.subset_univ _) fun θ _ hnot ↦ ?_).symm.trans himage
  have hex : ∃ d ≠ k, (i d).val ≠ (θ d).val := by
    by_contra! hall; apply hnot
    refine Finset.mem_image.mpr ⟨θ k, Finset.mem_univ _, funext fun d ↦ ?_⟩
    by_cases hdk : d = k
    · subst hdk; exact updateModeIndex_same d i (θ d)
    · rw [updateModeIndex_ne hdk]; exact Fin.ext (hall d hdk)
  obtain ⟨d, hdk, hval⟩ := hex
  rw [Finset.prod_eq_zero (Finset.mem_univ d)
    (by rw [singleModeMatrix_apply_ne n hdk]; simp [hval]), zero_mul]

/-- `Matrix.modeProd k M` maps the zero tensor `0` to `0`. -/
@[simp, grind =] theorem modeProd_zero {n : ι → ℕ} (k : ι) {m : ℕ}
    (M : Matrix (Fin m) (Fin (n k)) R) : modeProd k M 0 = 0 :=
  multilinearContract_zero (singleModeMatrix n k M)

/-- `Matrix.modeProd` is additive in the tensor argument `G`. -/
theorem modeProd_add {n : ι → ℕ} (k : ι) {m : ℕ} (M : Matrix (Fin m) (Fin (n k)) R)
    (G₁ G₂ : ((d : ι) → Fin (n d)) → R) : modeProd k M (G₁ + G₂) = modeProd k M G₁ +
      modeProd k M G₂ := multilinearContract_add (singleModeMatrix n k M) G₁ G₂

/-- `Matrix.modeProd` commutes with scalar multiplication in `G`. -/
theorem modeProd_smul {n : ι → ℕ} (k : ι) {m : ℕ} (M : Matrix (Fin m) (Fin (n k)) R)
    (c : R) (G : ((d : ι) → Fin (n d)) → R) : modeProd k M (c • G) = c • modeProd k M G :=
  multilinearContract_smul (singleModeMatrix n k M) c G

/-- Bundled `R`-linear map `G ↦ modeProd k M G` along mode `k`. -/
def modeProdLinearMap {n : ι → ℕ} (k : ι) {m : ℕ} (M : Matrix (Fin m) (Fin (n k)) R) :
    (((d : ι) → Fin (n d)) → R) →ₗ[R] (((d : ι) → Fin (Function.update n k m d)) → R) :=
  multilinearContractLinearMap (singleModeMatrix n k M)

/-- Definitional expansion of `Matrix.modeProdLinearMap`. -/
theorem modeProdLinearMap_def {n : ι → ℕ} (k : ι) {m : ℕ} (M : Matrix (Fin m) (Fin (n k)) R) :
    modeProdLinearMap k M = multilinearContractLinearMap (singleModeMatrix n k M) := by rfl

/-- Evaluation of `Matrix.modeProdLinearMap k M` on `G`. -/
@[simp, grind =] theorem modeProdLinearMap_apply {n : ι → ℕ} (k : ι) {m : ℕ}
    (M : Matrix (Fin m) (Fin (n k)) R) (G : ((d : ι) → Fin (n d)) → R) :
    modeProdLinearMap k M G = modeProd k M G := by rfl

/-- `Matrix.modeProd k M` multiplies mode `k` of `outerProd u` by `M`, fixing other modes. -/
theorem modeProd_outerProd {n : ι → ℕ} (k : ι) {m : ℕ}
    (M : Matrix (Fin m) (Fin (n k)) R) (u : (d : ι) → Fin (n d) → R) :
    modeProd k M (outerProd u) = outerProd (updateModeFactor u k (M *ᵥ u k)) := by
  rw [modeProd_def, multilinearContract_outerProd]; congr 1; ext d a; by_cases h : d = k
  · subst h; simp [updateModeFactor, mulVec, dotProduct]
  · simp only [mulVec, dotProduct, singleModeMatrix_apply_ne n h, updateModeFactor, h, ↓reduceDIte]
    exact sum_ite_val_eq_mul (Function.update_of_ne h m n) a (u d)

/-- Same-mode composition `(G ×_k M₁) ×_k M₂ = G ×_k (M₂ * M₁)` up to `Function.update_idem`. -/
theorem modeProd_modeProd_same {n : ι → ℕ} (k : ι) {m₁ m₂ : ℕ}
    (M₁ : Matrix (Fin m₁) (Fin (n k)) R) (M₂ : Matrix (Fin m₂) (Fin m₁) R)
    (G : ((d : ι) → Fin (n d)) → R) : castDimTensor (Function.update_idem m₁ m₂ n)
      (modeProd k (M₂.submatrix id (Fin.cast (Function.update_self k m₁ n)))
        (modeProd k M₁ G)) = modeProd k (M₂ * M₁) G := by
  ext i; rw [castDimTensor_apply, modeProd_def, modeProd_def,
    multilinearContract_multilinearContract, modeProd_def, multilinearContract_apply,
    multilinearContract_apply]
  refine Finset.sum_congr rfl fun θ _ ↦ congr_arg (· * G θ) (Finset.prod_congr rfl fun d _ ↦ ?_)
  by_cases hdk : d = k
  · subst hdk; simp only [Matrix.mul_apply, singleModeMatrix_apply_same, submatrix_apply, id_eq]
    refine Fintype.sum_equiv (finCongr (Function.update_self d m₁ n))
      (fun x ↦ M₂ (Fin.cast _ (Fin.cast _ (i d))) (Fin.cast _ x) * M₁ (Fin.cast _ x) (θ d))
      (fun y ↦ M₂ (Fin.cast _ (i d)) y * M₁ y (θ d)) fun x ↦ by simp [finCongr]
  · simp only [Matrix.mul_apply, singleModeMatrix_apply_ne _ hdk]
    have heq : Function.update (Function.update n k m₁) k m₂ d = Function.update n k m₁ d :=
      (congr_fun (Function.update_idem m₁ m₂ n) d).trans
        ((Function.update_of_ne hdk m₂ n).trans (Function.update_of_ne hdk m₁ n).symm)
    rw [sum_ite_val_eq_mul heq]; simp

/-- Distinct-mode commutativity of `Matrix.modeProd` for `k₁ ≠ k₂` up to `Function.update_comm`. -/
theorem modeProd_modeProd_comm {n : ι → ℕ} {k₁ k₂ : ι} (hk : k₁ ≠ k₂) {m₁ m₂ : ℕ}
    (M₁ : Matrix (Fin m₁) (Fin (n k₁)) R) (M₂ : Matrix (Fin m₂) (Fin (n k₂)) R)
    (G : ((d : ι) → Fin (n d)) → R) : castDimTensor (Function.update_comm hk m₁ m₂ n)
      (modeProd k₂ (M₂.submatrix id (Fin.cast (Function.update_of_ne hk.symm m₁ n)))
        (modeProd k₁ M₁ G)) =
      modeProd k₁ (M₁.submatrix id (Fin.cast (Function.update_of_ne hk m₂ n)))
        (modeProd k₂ M₂ G) := by
  ext i; rw [castDimTensor_apply, modeProd_def, modeProd_def,
    multilinearContract_multilinearContract, modeProd_def, modeProd_def,
    multilinearContract_multilinearContract, multilinearContract_apply, multilinearContract_apply]
  refine Finset.sum_congr rfl fun θ _ ↦ congr_arg (· * G θ) (Finset.prod_congr rfl fun d _ ↦ ?_)
  by_cases hd₁ : d = k₁
  · subst hd₁
    simp only [Matrix.mul_apply, singleModeMatrix_apply_ne _ hk, singleModeMatrix_apply_same,
      submatrix_apply, id_eq]
    rw [sum_ite_val_eq_mul (Function.update_of_ne hk m₂ (Function.update n d m₁)),
      sum_mul_ite_val_eq (Function.update_of_ne hk m₂ n)]; rfl
  · by_cases hd₂ : d = k₂
    · subst hd₂; simp only [Matrix.mul_apply, singleModeMatrix_apply_same,
        singleModeMatrix_apply_ne _ hk.symm, submatrix_apply, id_eq]
      rw [sum_mul_ite_val_eq (Function.update_of_ne hk.symm m₁ n),
        sum_ite_val_eq_mul (Function.update_of_ne hk.symm m₁ (Function.update n d m₂))]; rfl
    · simp only [Matrix.mul_apply, singleModeMatrix_apply_ne _ hd₁, singleModeMatrix_apply_ne _ hd₂]
      rw [sum_ite_val_eq_mul (Function.update_of_ne hd₂ m₂ (Function.update n k₁ m₁)),
        sum_ite_val_eq_mul (Function.update_of_ne hd₁ m₁ (Function.update n k₂ m₂))]; rfl

end Fintype
end SemiringMatrix
end SingleModeProduct

section SeqModeProd

/-- Dimension profile after applying `Matrix.modeProd` along modes `0, …, r - 1` of `Fin d`. -/
def seqModeProdDim {d : ℕ} (n m : Fin d → ℕ) (r : ℕ) (k : Fin d) : ℕ :=
    if k.val < r then m k else n k

/-- Definitional expansion of `Matrix.seqModeProdDim`. -/
theorem seqModeProdDim_def {d : ℕ} (n m : Fin d → ℕ) (r : ℕ) (k : Fin d) :
    seqModeProdDim n m r k = if k.val < r then m k else n k := by rfl

/-- At step `0`, `Matrix.seqModeProdDim n m 0` equals the initial profile `n`. -/
@[simp, grind =] theorem seqModeProdDim_zero {d : ℕ} (n m : Fin d → ℕ) :
    seqModeProdDim n m 0 = n := by ext k; simp [seqModeProdDim]

/-- Updating mode `r` of `seqModeProdDim n m r` to `m ⟨r, hr⟩` advances step `r` to `r + 1`. -/
theorem seqModeProdDim_succ {d : ℕ} (n m : Fin d → ℕ) {r : ℕ} (hr : r < d) :
    Function.update (seqModeProdDim n m r) ⟨r, hr⟩ (m ⟨r, hr⟩) = seqModeProdDim n m (r + 1) := by
  ext k; by_cases hk : k = ⟨r, hr⟩
  · subst hk; simp [seqModeProdDim]
  · have hval : k.val ≠ r := fun heq ↦ hk (Fin.ext heq)
    have hlt : (k.val < r) ↔ (k.val < r + 1) :=
      ⟨Nat.lt_succ_of_lt, fun h ↦ Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hval⟩
    simp [Function.update_of_ne hk, seqModeProdDim, hlt]

/-- After all `d` steps, `Matrix.seqModeProdDim n m d` equals the target profile `m`. -/
@[simp, grind =] theorem seqModeProdDim_self {d : ℕ} (n m : Fin d → ℕ) :
    seqModeProdDim n m d = m := by ext k; simp [seqModeProdDim, k.isLt]

/-- On active prefix modes `k < r`, `Matrix.seqModeProdDim n m r k` equals `m k`. -/
theorem seqModeProdDim_apply_lt {d : ℕ} (n m : Fin d → ℕ) {r : ℕ} {k : Fin d} (hk : k.val < r) :
    seqModeProdDim n m r k = m k := by simp [seqModeProdDim, hk]

/-- On unprocessed modes `k ≥ r`, `Matrix.seqModeProdDim n m r k` equals `n k`. -/
theorem seqModeProdDim_apply_ge {d : ℕ} (n m : Fin d → ℕ) {r : ℕ} {k : Fin d} (hk : ¬ k.val < r) :
    seqModeProdDim n m r k = n k := by simp [seqModeProdDim, hk]

section CommSemiring
variable {R : Type*} [CommSemiring R]

/-- Sequential fold of `Matrix.modeProd` across modes `0, …, r - 1` of `Fin d`. -/
def seqModeProd {d : ℕ} {n m : Fin d → ℕ} (U : (k : Fin d) → Matrix (Fin (m k)) (Fin (n k)) R)
    (G : ((k : Fin d) → Fin (n k)) → R) :
    (r : ℕ) → r ≤ d → ((k : Fin d) → Fin (seqModeProdDim n m r k)) → R
  | 0, _ => castDimTensor (seqModeProdDim_zero n m).symm G
  | r + 1, hr => castDimTensor (seqModeProdDim_succ n m hr) (modeProd ⟨r, hr⟩
      ((U ⟨r, hr⟩).submatrix id (Fin.cast (seqModeProdDim_apply_ge n m (Nat.lt_irrefl r))))
      (seqModeProd U G r (Nat.le_of_succ_le hr)))

/-- Base case `r = 0` of `Matrix.seqModeProd`. -/
@[simp, grind =] theorem seqModeProd_zero {d : ℕ} {n m : Fin d → ℕ}
    (U : (k : Fin d) → Matrix (Fin (m k)) (Fin (n k)) R) (G : ((k : Fin d) → Fin (n k)) → R)
    (h₀ : 0 ≤ d) : seqModeProd U G 0 h₀ = castDimTensor (seqModeProdDim_zero n m).symm G := by rfl

/-- Step equation `r + 1` of `Matrix.seqModeProd` applying `Matrix.modeProd` on mode `r`. -/
@[simp, grind =] theorem seqModeProd_succ {d : ℕ} {n m : Fin d → ℕ}
    (U : (k : Fin d) → Matrix (Fin (m k)) (Fin (n k)) R) (G : ((k : Fin d) → Fin (n k)) → R)
    (r : ℕ) (hr : r + 1 ≤ d) :
    seqModeProd U G (r + 1) hr = castDimTensor (seqModeProdDim_succ n m hr) (modeProd ⟨r, hr⟩
      ((U ⟨r, hr⟩).submatrix id (Fin.cast (seqModeProdDim_apply_ge n m (Nat.lt_irrefl r))))
      (seqModeProd U G r (Nat.le_of_succ_le hr))) := by rfl

private def partialModeMatrix {d : ℕ} {n m : Fin d → ℕ}
    (U : (k : Fin d) → Matrix (Fin (m k)) (Fin (n k)) R) (r : ℕ) (k : Fin d) :
    Matrix (Fin (seqModeProdDim n m r k)) (Fin (n k)) R :=
  Matrix.of fun a b ↦ if hk : k.val < r then U k (Fin.cast (seqModeProdDim_apply_lt n m hk) a) b
    else if a.val = b.val then 1 else 0

/-- Sequential folding of `Matrix.modeProd` across all `d` modes `0, …, d - 1` equals the
simultaneous contraction `Matrix.multilinearContract U G`. -/
theorem seqModeProd_eq_multilinearContract {d : ℕ} {n m : Fin d → ℕ}
    (U : (k : Fin d) → Matrix (Fin (m k)) (Fin (n k)) R) (G : ((k : Fin d) → Fin (n k)) → R) :
    castDimTensor (seqModeProdDim_self n m) (seqModeProd U G d le_rfl) =
      multilinearContract U G := by
  have hinv : ∀ (r : ℕ) (hr : r ≤ d),
      seqModeProd U G r hr = multilinearContract (partialModeMatrix U r) G := by
    intro r hr; induction r with
    | zero =>
      ext i; rw [seqModeProd_zero, castDimTensor_apply]
      have hgoal : G (fun k ↦ Fin.cast (congr_fun (seqModeProdDim_zero n m) k) (i k)) =
          multilinearContract (fun k ↦ (1 : Matrix (Fin (n k)) (Fin (n k)) R)) G
            (fun k ↦ Fin.cast (congr_fun (seqModeProdDim_zero n m) k) (i k)) := by
        rw [multilinearContract_one]
      rw [hgoal, multilinearContract_apply, multilinearContract_apply]
      refine Finset.sum_congr rfl fun θ _ ↦ congr_arg (· * G θ) (Finset.prod_congr rfl fun k _ ↦ ?_)
      simp [partialModeMatrix, Matrix.one_apply, Fin.ext_iff]
    | succ r ih =>
      ext i; rw [seqModeProd_succ, castDimTensor_apply, modeProd_def, ih (Nat.le_of_succ_le hr),
        multilinearContract_multilinearContract, multilinearContract_apply,
        multilinearContract_apply]
      refine Finset.sum_congr rfl fun θ _ ↦ congr_arg (· * G θ) (Finset.prod_congr rfl fun k _ ↦ ?_)
      by_cases hkr : k = ⟨r, hr⟩
      · subst hkr; have hnotlt : ¬ ((⟨r, hr⟩ : Fin d).val < r) := Nat.lt_irrefl r
        have hlt : (⟨r, hr⟩ : Fin d).val < r + 1 := Nat.lt_succ_self r
        simp only [Matrix.mul_apply, singleModeMatrix_apply_same, submatrix_apply, id_eq,
          partialModeMatrix, of_apply, hnotlt, hlt, ↓reduceDIte]
        rw [sum_mul_ite_val_eq (seqModeProdDim_apply_ge n m hnotlt)]; rfl
      · have hval : k.val ≠ r := fun heq ↦ hkr (Fin.ext heq)
        simp only [Matrix.mul_apply, singleModeMatrix_apply_ne _ hkr]
        rw [sum_ite_val_eq_mul (Function.update_of_ne hkr (m ⟨r, hr⟩) (seqModeProdDim n m r))]
        by_cases hlt : k.val < r
        · simp [partialModeMatrix, hlt, Nat.lt_succ_of_lt hlt]
        · have hlt' : ¬ (k.val < r + 1) :=
            fun h ↦ hlt (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hval)
          simp [partialModeMatrix, hlt, hlt']
  ext i
  rw [castDimTensor_apply, hinv d le_rfl, multilinearContract_apply, multilinearContract_apply]
  refine Finset.sum_congr rfl fun θ _ ↦ congr_arg (· * G θ) (Finset.prod_congr rfl fun k _ ↦ ?_)
  simp [partialModeMatrix, k.isLt]

end CommSemiring
end SeqModeProd

section ModeEndoAndProjectors

/-- Square mode-matrix family equal to `P` on mode `k` and `1` on all inactive modes `d ≠ k`. -/
def singleModeEndo {ι : Type*} [DecidableEq ι] {Θ : ι → Type*} [∀ d, DecidableEq (Θ d)]
    {R : Type*} [Semiring R] (k : ι) (P : Matrix (Θ k) (Θ k) R) (d : ι) : Matrix (Θ d) (Θ d) R :=
  Matrix.of fun a b ↦ if h : d = k then P (h ▸ a) (h ▸ b) else if a = b then 1 else 0

/-- Definitional expansion of `Matrix.singleModeEndo`. -/
theorem singleModeEndo_def {ι : Type*} [DecidableEq ι] {Θ : ι → Type*} [∀ d, DecidableEq (Θ d)]
    {R : Type*} [Semiring R] (k : ι) (P : Matrix (Θ k) (Θ k) R) (d : ι) :
    singleModeEndo k P d = Matrix.of fun a b ↦
      if h : d = k then P (h ▸ a) (h ▸ b) else if a = b then 1 else 0 := by rfl

/-- Evaluating `Matrix.singleModeEndo k P` at mode `k` recovers `P`. -/
@[simp, grind =] theorem singleModeEndo_same {ι : Type*} [DecidableEq ι] {Θ : ι → Type*}
    [∀ d, DecidableEq (Θ d)] {R : Type*} [Semiring R] (k : ι) (P : Matrix (Θ k) (Θ k) R) :
    singleModeEndo k P k = P := by ext a b; simp [singleModeEndo]

/-- Evaluating `Matrix.singleModeEndo k P` at any inactive mode `d ≠ k` gives `1`. -/
@[simp, grind =] theorem singleModeEndo_ne {ι : Type*} [DecidableEq ι] {Θ : ι → Type*}
    [∀ d, DecidableEq (Θ d)] {R : Type*} [Semiring R] (k : ι) (P : Matrix (Θ k) (Θ k) R) {d : ι}
    (hd : d ≠ k) : singleModeEndo k P d = 1 := by
  ext a b; simp [singleModeEndo, hd, Matrix.one_apply]

section ModeEndoSemiring
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : ι → Type*}
  [∀ d, Fintype (Θ d)] [∀ d, DecidableEq (Θ d)] {R : Type*} [CommSemiring R]

/-- Grid-preserving square mode-`k` action `multilinearContract (singleModeEndo k P) X`. -/
def modeEndo (k : ι) (P : Matrix (Θ k) (Θ k) R) (X : ((d : ι) → Θ d) → R) :
    ((d : ι) → Θ d) → R := multilinearContract (singleModeEndo k P) X

/-- Definitional expansion of `Matrix.modeEndo`. -/
theorem modeEndo_def (k : ι) (P : Matrix (Θ k) (Θ k) R) (X : ((d : ι) → Θ d) → R) :
    modeEndo k P X = multilinearContract (singleModeEndo k P) X := by rfl

/-- Fiber contraction formula for `Matrix.modeEndo`:
`modeEndo k P X i = ∑ s : Θ k, P (i k) s * X (Function.update i k s)`. -/
@[simp, grind =] theorem modeEndo_apply (k : ι) (P : Matrix (Θ k) (Θ k) R)
    (X : ((d : ι) → Θ d) → R) (i : (d : ι) → Θ d) :
    modeEndo k P X i = ∑ s : Θ k, P (i k) s * X (Function.update i k s) := by
  rw [modeEndo_def, multilinearContract_apply, ← (Equiv.piSplitAt k Θ).symm.sum_comp,
    Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_eq_single (fun d : {d : ι // d ≠ k} ↦ i d.val)]
  · have hprod : (∏ d : ι,
        singleModeEndo k P d (i d) ((Equiv.piSplitAt k Θ).symm (s, fun d ↦ i d.val) d)) =
          P (i k) s := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      have hk : singleModeEndo k P k (i k) ((Equiv.piSplitAt k Θ).symm (s, fun d ↦ i d.val) k) =
          P (i k) s := by simp
      have hrest : (∏ d ∈ Finset.univ.erase k,
          singleModeEndo k P d (i d) ((Equiv.piSplitAt k Θ).symm (s, fun d ↦ i d.val) d)) = 1 :=
        Finset.prod_eq_one fun d hd ↦ by simp [Equiv.piSplitAt, Finset.ne_of_mem_erase hd]
      rw [hk, hrest, mul_one]
    rw [hprod]; refine congr_arg (P (i k) s * X ·) (funext fun d ↦ ?_)
    by_cases hdk : d = k
    · subst hdk; simp
    · simp [Equiv.piSplitAt, hdk]
  · intro rest _ hne; obtain ⟨⟨d, hd⟩, hdi⟩ := Function.ne_iff.mp hne
    rw [Finset.prod_eq_zero (Finset.mem_univ d)
      (by simp [Equiv.piSplitAt, hd, Ne.symm hdi]), zero_mul]
  · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))

/-- `Matrix.modeEndo k P` maps the zero tensor `0` to `0`. -/
@[simp, grind =] theorem modeEndo_zero (k : ι) (P : Matrix (Θ k) (Θ k) R) : modeEndo k P 0 = 0 :=
  multilinearContract_zero (singleModeEndo k P)

/-- `Matrix.modeEndo` is additive in the tensor argument `X`. -/
theorem modeEndo_add (k : ι) (P : Matrix (Θ k) (Θ k) R) (X₁ X₂ : ((d : ι) → Θ d) → R) :
    modeEndo k P (X₁ + X₂) = modeEndo k P X₁ + modeEndo k P X₂ :=
  multilinearContract_add (singleModeEndo k P) X₁ X₂

/-- `Matrix.modeEndo` commutes with scalar multiplication in `X`. -/
theorem modeEndo_smul (k : ι) (P : Matrix (Θ k) (Θ k) R) (c : R) (X : ((d : ι) → Θ d) → R) :
    modeEndo k P (c • X) = c • modeEndo k P X := multilinearContract_smul (singleModeEndo k P) c X

/-- Bundled `R`-linear endomorphism `X ↦ modeEndo k P X` on `((d : ι) → Θ d) → R`. -/
def modeEndoLinearMap (k : ι) (P : Matrix (Θ k) (Θ k) R) :
    (((d : ι) → Θ d) → R) →ₗ[R] (((d : ι) → Θ d) → R) :=
  multilinearContractLinearMap (singleModeEndo k P)

/-- Definitional expansion of `Matrix.modeEndoLinearMap`. -/
theorem modeEndoLinearMap_def (k : ι) (P : Matrix (Θ k) (Θ k) R) :
    modeEndoLinearMap k P = multilinearContractLinearMap (singleModeEndo k P) := by rfl

/-- Evaluation of `Matrix.modeEndoLinearMap k P` on `X`. -/
@[simp, grind =] theorem modeEndoLinearMap_apply (k : ι) (P : Matrix (Θ k) (Θ k) R)
    (X : ((d : ι) → Θ d) → R) : modeEndoLinearMap k P X = modeEndo k P X := by rfl

/-- Acting along mode `k` by the identity matrix `1` leaves `X` unchanged. -/
@[simp, grind =] theorem modeEndo_one (k : ι) (X : ((d : ι) → Θ d) → R) :
    modeEndo k (1 : Matrix (Θ k) (Θ k) R) X = X := by
  have h1 : singleModeEndo k (1 : Matrix (Θ k) (Θ k) R) = fun d ↦ 1 := funext fun d ↦ by
    by_cases h : d = k
    · subst h; exact singleModeEndo_same _ _
    · exact singleModeEndo_ne _ _ h
  rw [modeEndo_def, h1, multilinearContract_one]

/-- `Matrix.modeEndo k P` updates mode `k` of `outerProd u` to `P *ᵥ u k`. -/
theorem modeEndo_outerProd (k : ι) (P : Matrix (Θ k) (Θ k) R) (u : (d : ι) → Θ d → R) :
    modeEndo k P (outerProd u) = outerProd (Function.update u k (P *ᵥ u k)) := by
  rw [modeEndo_def, multilinearContract_outerProd]; congr 1; funext d; by_cases h : d = k
  · subst h; simp
  · simp [singleModeEndo_ne k P h, Function.update_of_ne h]

/-- Iterating `Matrix.modeEndo` on the same mode `k` composes the square matrices via `P * Q`. -/
theorem modeEndo_modeEndo_same (k : ι) (P Q : Matrix (Θ k) (Θ k) R) (X : ((d : ι) → Θ d) → R) :
    modeEndo k P (modeEndo k Q X) = modeEndo k (P * Q) X := by
  rw [modeEndo_def, modeEndo_def, modeEndo_def, multilinearContract_multilinearContract]
  congr 1; funext d; by_cases h : d = k
  · subst h; simp
  · simp [h]

/-- `Matrix.modeEndo` actions on distinct modes `k₁ ≠ k₂` commute without dimension casts. -/
theorem modeEndo_modeEndo_comm {k₁ k₂ : ι} (hk : k₁ ≠ k₂) (P₁ : Matrix (Θ k₁) (Θ k₁) R)
    (P₂ : Matrix (Θ k₂) (Θ k₂) R) (X : ((d : ι) → Θ d) → R) :
    modeEndo k₁ P₁ (modeEndo k₂ P₂ X) = modeEndo k₂ P₂ (modeEndo k₁ P₁ X) := by
  rw [modeEndo_def, modeEndo_def, modeEndo_def, modeEndo_def,
    multilinearContract_multilinearContract, multilinearContract_multilinearContract]
  congr 1; funext d; by_cases h₁ : d = k₁
  · subst h₁; simp [hk]
  · by_cases h₂ : d = k₂
    · subst h₂; simp [hk.symm]
    · simp [h₁, h₂]

end ModeEndoSemiring

section ModeEndoReal
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : ι → Type*}
  [∀ d, Fintype (Θ d)] [∀ d, DecidableEq (Θ d)]

/-- Frobenius adjointness of `modeEndo`: `⟨modeEndo k P X, Y⟩_F = ⟨X, modeEndo k Pᵀ Y⟩_F`. -/
theorem frobeniusInner_modeEndo_left (k : ι) (P : Matrix (Θ k) (Θ k) ℝ)
    (X Y : ((d : ι) → Θ d) → ℝ) :
    frobeniusInner (modeEndo k P X) Y = frobeniusInner X (modeEndo k Pᵀ Y) := by
  rw [modeEndo_def, modeEndo_def, frobeniusInner_multilinearContract_left]
  congr 1; congr 1; funext d; by_cases h : d = k
  · subst h; simp
  · simp [h]

/-- Orthogonal residual property for a single-mode projector `U * Uᵀ` when `U` has orthonormal
columns: `⟨modeEndo k (U * Uᵀ) X, X - modeEndo k (U * Uᵀ) X⟩_F = 0`. -/
theorem frobeniusInner_modeEndo_sub_eq_zero {α : Type*} [Fintype α] [DecidableEq α] (k : ι)
    {U : Matrix (Θ k) α ℝ} (hU : U.IsOrthonormalCols) (X : ((d : ι) → Θ d) → ℝ) :
    frobeniusInner (modeEndo k (U * Uᵀ) X) (X - modeEndo k (U * Uᵀ) X) = 0 := by
  have hidem : (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U Uᵀ, isOrthonormalCols_iff.mp hU, Matrix.one_mul]
  have hsymm : (U * Uᵀ)ᵀ = U * Uᵀ := by simp [transpose_mul]
  rw [frobeniusInner_sub_right, frobeniusInner_modeEndo_left, hsymm,
    frobeniusInner_modeEndo_left (Y := modeEndo k (U * Uᵀ) X), hsymm,
    modeEndo_modeEndo_same, hidem, sub_self]

/-- Single-mode Pythagorean decomposition for `modeEndo k (U * Uᵀ)` when `U` has orthonormal
columns: `‖X‖_F² = ‖modeEndo k (U * Uᵀ) X‖_F² + ‖X - modeEndo k (U * Uᵀ) X‖_F²`. -/
theorem sq_frobeniusNorm_eq_add_modeEndo {α : Type*} [Fintype α] [DecidableEq α] (k : ι)
    {U : Matrix (Θ k) α ℝ} (hU : U.IsOrthonormalCols) (X : ((d : ι) → Θ d) → ℝ) :
    frobeniusNorm X ^ 2 = frobeniusNorm (modeEndo k (U * Uᵀ) X) ^ 2 +
      frobeniusNorm (X - modeEndo k (U * Uᵀ) X) ^ 2 := by
  let P := modeEndo k (U * Uᵀ) X; have hsplit : X = P + (X - P) := (add_sub_cancel P X).symm
  have horth := frobeniusInner_modeEndo_sub_eq_zero k hU X
  calc frobeniusNorm X ^ 2 = frobeniusInner (P + (X - P)) (P + (X - P)) := by
        rw [← hsplit, sq_frobeniusNorm]
    _ = frobeniusInner P P + 2 * frobeniusInner P (X - P) + frobeniusInner (X - P) (X - P) := by
        rw [frobeniusInner_add_left, frobeniusInner_add_right, frobeniusInner_add_right,
          frobeniusInner_comm (X - P) P]; ring
    _ = frobeniusNorm P ^ 2 + frobeniusNorm (X - P) ^ 2 := by
        rw [horth, ← sq_frobeniusNorm, ← sq_frobeniusNorm]; ring

/-- Contraction bound in squared Frobenius norm for `modeEndo k (U * Uᵀ)` when `U` has orthonormal
columns: `‖modeEndo k (U * Uᵀ) X‖_F² ≤ ‖X‖_F²`. -/
theorem sq_frobeniusNorm_modeEndo_le {α : Type*} [Fintype α] [DecidableEq α] (k : ι)
    {U : Matrix (Θ k) α ℝ} (hU : U.IsOrthonormalCols) (X : ((d : ι) → Θ d) → ℝ) :
    frobeniusNorm (modeEndo k (U * Uᵀ) X) ^ 2 ≤ frobeniusNorm X ^ 2 := by
  rw [sq_frobeniusNorm_eq_add_modeEndo k hU X]
  linarith [sq_nonneg (frobeniusNorm (X - modeEndo k (U * Uᵀ) X))]

end ModeEndoReal

section PrefixProjectors

/-- Prefix mode-projector family equal to `U k * (U k)ᵀ` for `k < s` and `1` for `k ≥ s`. -/
def prefixProjMatrix {d : ℕ} {Θ α : Fin d → Type*} [∀ k, Fintype (α k)] [∀ k, DecidableEq (Θ k)]
    {R : Type*} [Semiring R] (U : (k : Fin d) → Matrix (Θ k) (α k) R) (s : ℕ) (k : Fin d) :
    Matrix (Θ k) (Θ k) R := if k.val < s then U k * (U k)ᵀ else 1

/-- Definitional expansion of `Matrix.prefixProjMatrix`. -/
theorem prefixProjMatrix_def {d : ℕ} {Θ α : Fin d → Type*} [∀ k, Fintype (α k)]
    [∀ k, DecidableEq (Θ k)] {R : Type*} [Semiring R] (U : (k : Fin d) → Matrix (Θ k) (α k) R)
    (s : ℕ) (k : Fin d) : prefixProjMatrix U s k = if k.val < s then U k * (U k)ᵀ else 1 := by rfl

/-- On prefix modes `k < s`, `Matrix.prefixProjMatrix U s k` equals `U k * (U k)ᵀ`. -/
@[simp, grind =] theorem prefixProjMatrix_of_lt {d : ℕ} {Θ α : Fin d → Type*} [∀ k, Fintype (α k)]
    [∀ k, DecidableEq (Θ k)] {R : Type*} [Semiring R] (U : (k : Fin d) → Matrix (Θ k) (α k) R)
    {s : ℕ} {k : Fin d} (hk : k.val < s) : prefixProjMatrix U s k = U k * (U k)ᵀ := by
  simp [prefixProjMatrix, hk]

/-- On modes `k ≥ s`, `Matrix.prefixProjMatrix U s k` equals `1`. -/
@[simp, grind =] theorem prefixProjMatrix_of_le {d : ℕ} {Θ α : Fin d → Type*} [∀ k, Fintype (α k)]
    [∀ k, DecidableEq (Θ k)] {R : Type*} [Semiring R] (U : (k : Fin d) → Matrix (Θ k) (α k) R)
    {s : ℕ} {k : Fin d} (hk : s ≤ k.val) : prefixProjMatrix U s k = 1 := by
  rw [prefixProjMatrix_def, ite_eq_right_iff.mpr fun hlt ↦ False.elim (Nat.not_lt_of_ge hk hlt)]

private lemma prefixProjMatrix_transpose {d : ℕ} {Θ α : Fin d → Type*} [∀ k, Fintype (α k)]
    [∀ k, DecidableEq (Θ k)] {R : Type*} [CommSemiring R]
    (U : (k : Fin d) → Matrix (Θ k) (α k) R) (s : ℕ) (k : Fin d) :
    (prefixProjMatrix U s k)ᵀ = prefixProjMatrix U s k := by
  by_cases hk : k.val < s
  · simp [prefixProjMatrix_of_lt U hk, transpose_mul]
  · simp [prefixProjMatrix_of_le U (Nat.le_of_not_lt hk)]

private lemma prefixProjMatrix_mul_self {d : ℕ} {Θ α : Fin d → Type*} [∀ k, Fintype (Θ k)]
    [∀ k, DecidableEq (Θ k)] [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)] {R : Type*} [Semiring R]
    {U : (k : Fin d) → Matrix (Θ k) (α k) R} (hU : ∀ k : Fin d, (U k).IsOrthonormalCols)
    (s : ℕ) (k : Fin d) :
    prefixProjMatrix U s k * prefixProjMatrix U s k = prefixProjMatrix U s k := by
  by_cases hk : k.val < s
  · rw [prefixProjMatrix_of_lt U hk, Matrix.mul_assoc, ← Matrix.mul_assoc (U k)ᵀ (U k) (U k)ᵀ,
      isOrthonormalCols_iff.mp (hU k), Matrix.one_mul]
  · simp [prefixProjMatrix_of_le U (Nat.le_of_not_lt hk)]

private lemma prefixProjMatrix_succ {d : ℕ} {Θ α : Fin d → Type*} [∀ k, Fintype (Θ k)]
    [∀ k, DecidableEq (Θ k)] [∀ k, Fintype (α k)] {R : Type*} [CommSemiring R]
    (U : (k : Fin d) → Matrix (Θ k) (α k) R) {s : ℕ} (hs : s < d) (X : ((k : Fin d) → Θ k) → R) :
    multilinearContract (prefixProjMatrix U (s + 1)) X =
      modeEndo ⟨s, hs⟩ (U ⟨s, hs⟩ * (U ⟨s, hs⟩)ᵀ)
        (multilinearContract (prefixProjMatrix U s) X) := by
  rw [modeEndo_def, multilinearContract_multilinearContract]; congr 1; funext k
  by_cases hk : k = ⟨s, hs⟩
  · subst hk; simp
  · have hval : k.val ≠ s :=
      fun heq ↦ hk (Fin.ext heq); rw [singleModeEndo_ne _ _ hk, Matrix.one_mul]
    by_cases hlt : k.val < s
    · rw [prefixProjMatrix_of_lt U hlt, prefixProjMatrix_of_lt U (Nat.lt_succ_of_lt hlt)]
    · have hge : s + 1 ≤ k.val :=
        Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hval.symm)
      rw [prefixProjMatrix_of_le U (Nat.le_of_not_lt hlt), prefixProjMatrix_of_le U hge]

/-- Sequential `d`-mode prefix-projector Pythagorean error decomposition: when every `U k` has
orthonormal columns, the squared Frobenius residual of simultaneous projection `U k * (U k)ᵀ`
equals the sum over modes `k : Fin d` of the one-step projection residuals on the prefix-projected
tensors `multilinearContract (prefixProjMatrix U k.1) X`. -/
theorem sq_frobeniusNorm_sub_multilinearContract_proj_eq_sum {d : ℕ} {Θ α : Fin d → Type*}
    [∀ k, Fintype (Θ k)] [∀ k, DecidableEq (Θ k)] [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    {U : (k : Fin d) → Matrix (Θ k) (α k) ℝ} (hU : ∀ k : Fin d, (U k).IsOrthonormalCols)
    (X : ((k : Fin d) → Θ k) → ℝ) :
    frobeniusNorm (X - multilinearContract (fun k ↦ U k * (U k)ᵀ) X) ^ 2 =
      ∑ k : Fin d, frobeniusNorm (multilinearContract (prefixProjMatrix U k.val) X -
        modeEndo k (U k * (U k)ᵀ) (multilinearContract (prefixProjMatrix U k.val) X)) ^ 2 := by
  have hrec : ∀ (s : ℕ) (hs : s ≤ d),
      frobeniusNorm (X - multilinearContract (prefixProjMatrix U s) X) ^ 2 =
        ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.val < s),
          frobeniusNorm (multilinearContract (prefixProjMatrix U k.val) X -
            modeEndo k (U k * (U k)ᵀ) (multilinearContract (prefixProjMatrix U k.val) X)) ^ 2 := by
    intro s hs; induction s with
    | zero =>
      rw [show prefixProjMatrix U 0 = fun _ ↦ 1 from
        funext fun k ↦ prefixProjMatrix_of_le U (Nat.zero_le k.val),
        multilinearContract_one, sub_self, frobeniusNorm_zero]; simp
    | succ s ih =>
      let ks : Fin d := ⟨s, hs⟩; let Ys := multilinearContract (prefixProjMatrix U s) X
      let Ys1 := modeEndo ks (U ks * (U ks)ᵀ) Ys
      have hstep : multilinearContract (prefixProjMatrix U (s + 1)) X = Ys1 :=
        prefixProjMatrix_succ U hs X
      have hM_symm : (fun k ↦ (prefixProjMatrix U s k)ᵀ) = prefixProjMatrix U s :=
        funext (prefixProjMatrix_transpose U s)
      have hM_idem : (fun k ↦ prefixProjMatrix U s k * prefixProjMatrix U s k) =
          prefixProjMatrix U s := funext (prefixProjMatrix_mul_self hU s)
      have horth_any : ∀ Z : ((k : Fin d) → Θ k) → ℝ,
          frobeniusInner (X - Ys) (multilinearContract (prefixProjMatrix U s) Z) = 0 := fun Z ↦ by
        rw [frobeniusInner_comm, frobeniusInner_multilinearContract_left, hM_symm,
          multilinearContract_sub]; dsimp only [Ys]
        rw [multilinearContract_multilinearContract, hM_idem, sub_self, frobeniusInner_zero_right]
      have hYs1_comm : Ys1 =
          multilinearContract (prefixProjMatrix U s) (modeEndo ks (U ks * (U ks)ᵀ) X) := by
        dsimp only [Ys1, Ys]
        rw [modeEndo_def, modeEndo_def, multilinearContract_multilinearContract,
          multilinearContract_multilinearContract]; congr 1; funext k; by_cases hk : k = ks
        · subst hk; simp [ks]
        · simp [hk]
      have horth_step : frobeniusInner (X - Ys) (Ys - Ys1) = 0 := by
        rw [frobeniusInner_sub_right, horth_any X, hYs1_comm, horth_any, sub_zero]
      have hsplit : X - Ys1 = (X - Ys) + (Ys - Ys1) := by abel
      have hnorm : frobeniusNorm (X - Ys1) ^ 2 =
          frobeniusNorm (X - Ys) ^ 2 + frobeniusNorm (Ys - Ys1) ^ 2 := by
        calc frobeniusNorm (X - Ys1) ^ 2 = frobeniusInner ((X - Ys) + (Ys - Ys1))
              ((X - Ys) + (Ys - Ys1)) := by rw [← hsplit, sq_frobeniusNorm]
          _ = frobeniusInner (X - Ys) (X - Ys) + 2 * frobeniusInner (X - Ys) (Ys - Ys1) +
              frobeniusInner (Ys - Ys1) (Ys - Ys1) := by
            rw [frobeniusInner_add_left, frobeniusInner_add_right, frobeniusInner_add_right,
              frobeniusInner_comm (Ys - Ys1) (X - Ys)]; ring
          _ = frobeniusNorm (X - Ys) ^ 2 + frobeniusNorm (Ys - Ys1) ^ 2 := by
            rw [horth_step, ← sq_frobeniusNorm, ← sq_frobeniusNorm]; ring
      have hfilter : Finset.univ.filter (fun k : Fin d ↦ k.val < s + 1) =
          insert ks (Finset.univ.filter (fun k : Fin d ↦ k.val < s)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, ks]; omega
      have hnotmem : ks ∉ Finset.univ.filter (fun k : Fin d ↦ k.val < s) := by simp [ks]
      rw [hstep, hnorm, ih (Nat.le_of_succ_le hs), hfilter, Finset.sum_insert hnotmem, add_comm]
  have hself : prefixProjMatrix U d = fun k ↦ U k * (U k)ᵀ :=
    funext fun k ↦ prefixProjMatrix_of_lt U k.isLt
  have hall : Finset.univ.filter (fun k : Fin d ↦ k.val < d) = Finset.univ := by ext k; simp
  simpa only [hself, hall] using hrec d le_rfl

end PrefixProjectors
end ModeEndoAndProjectors
end MultilinearContract

end Matrix
