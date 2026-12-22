module

public import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Hadamard Inequalities, Principal-Minor Series, and Second-Derivative Bounds

Finite-dimensional determinant inequalities (`Matrix.norm_det_le_prod_col_norm`,
`Matrix.norm_det_le_prod_row_norm`, `Matrix.norm_det_le_rpow_of_le`), principal-minor expansions,
and second-derivative bounds for Fredholm determinant discretizations under standard Lean axioms.

## References

* Zhongzhichao Wan, Jieao Zhu, Linglong Dai, *Can Continuous Aperture MIMO Achieve Much Better
  Performance than Discrete MIMO?*, arXiv:2301.08411 (2023) (source licensed under CC0 1.0).
-/

public section

open Filter Finset Function Topology

namespace Matrix

/-! ### Complex / RCLike Matrix Hadamard Inequalities -/

/-- **Hadamard's determinant inequality** (column form) over any `RCLike` field `𝕜`. -/
theorem norm_det_le_prod_col_norm {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    ‖A.det‖ ≤ ∏ j : Fin n, Real.sqrt (∑ i : Fin n, ‖A i j‖ ^ 2) := by
  let b := EuclideanSpace.basisFun (Fin n) 𝕜
  let v : Fin n → EuclideanSpace 𝕜 (Fin n) := fun j ↦ WithLp.toLp 2 (fun i ↦ A i j)
  have hM : b.toBasis.toMatrix v = A := by ext i j; simp [b, v, Module.Basis.toMatrix_apply]
  have hv (j : Fin n) : ‖v j‖ = Real.sqrt (∑ i : Fin n, ‖A i j‖ ^ 2) := EuclideanSpace.norm_eq _
  simpa [Module.Basis.det_apply, hM, hv] using b.norm_det_le_prod_norm v

/-- **Hadamard's determinant inequality** (row form) over any `RCLike` field `𝕜`. -/
theorem norm_det_le_prod_row_norm {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    ‖A.det‖ ≤ ∏ i : Fin n, Real.sqrt (∑ j : Fin n, ‖A i j‖ ^ 2) := by
  simpa only [det_transpose, transpose_apply] using norm_det_le_prod_col_norm Aᵀ

/-- Uniform **Hadamard bound** for an `n × n` matrix over an `RCLike` field whose entries
satisfy `‖A i j‖ ≤ M`: `‖A.det‖ ≤ n ^ (n / 2) * M ^ n` (including `n = 0`). -/
theorem norm_det_le_rpow_of_le {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} {M : ℝ} (hM : 0 ≤ M) (hA : ∀ i j, ‖A i j‖ ≤ M) :
    ‖A.det‖ ≤ (n : ℝ) ^ ((n : ℝ) / 2) * M ^ n := by
  have hrpow : (Real.sqrt n) ^ n = (n : ℝ) ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)) n,
      ← Real.rpow_mul (Nat.cast_nonneg n)]; ring_nf
  have hcol (j : Fin n) : Real.sqrt (∑ i : Fin n, ‖A i j‖ ^ 2) ≤ Real.sqrt n * M := by
    have hsum : ∑ i : Fin n, ‖A i j‖ ^ 2 ≤ (n : ℝ) * M ^ 2 := by
      simpa using sum_le_sum fun i (_ : i ∈ univ) ↦
        sq_le_sq' (by linarith [norm_nonneg (A i j)]) (hA i j)
    exact (Real.sqrt_le_sqrt hsum).trans_eq
      (by rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hM])
  calc ‖A.det‖ ≤ ∏ j : Fin n, Real.sqrt (∑ i : Fin n, ‖A i j‖ ^ 2) := norm_det_le_prod_col_norm A
    _ ≤ ∏ _j : Fin n, (Real.sqrt n * M) := by gcongr with j; exact hcol j
    _ = (n : ℝ) ^ ((n : ℝ) / 2) * M ^ n := by simp [mul_pow, hrpow]

/-! ### Principal-Minor Expansions and Multilinear Sum Pullouts -/

private lemma det_piecewise_one_eq_submatrix {α R : Type*} [Fintype α] [DecidableEq α]
    [CommRing R] (M : Matrix α α R) (S : Finset α) :
    (Matrix.of (S.piecewise M (1 : Matrix α α R))).det =
      (M.submatrix (Subtype.val : S → α) (Subtype.val : S → α)).det := by
  classical
  let e : S ⊕ { x : α // x ∉ S } ≃ α := Equiv.sumCompl (· ∈ S)
  let A : Matrix α α R := Matrix.of (S.piecewise M (1 : Matrix α α R))
  rw [← det_submatrix_equiv_self e A]
  have hblocks : A.submatrix e e = fromBlocks (M.submatrix Subtype.val Subtype.val)
      (M.submatrix Subtype.val (Subtype.val : { x : α // x ∉ S } → α)) 0 1 := by
    ext (i | i) (j | j) <;> dsimp [A, e] <;> simp only [Finset.piecewise]
    · simp [i.property]
    · simp [i.property]
    · simp only [ite_eq_right i.property]; exact one_apply_ne fun h ↦ i.property (h ▸ j.property)
    · simp [i.property, Matrix.one_apply, Subtype.ext_iff]
  rw [hblocks, det_fromBlocks_zero₂₁, det_one, mul_one]

/-- Principal-minor powerset expansion of `(1 + z • M).det` over any commutative ring `R`. -/
theorem det_one_add_smul_eq_sum_powerset {α R : Type*} [Fintype α] [DecidableEq α]
    [CommRing R] (M : Matrix α α R) (z : R) :
    (1 + z • M).det = ∑ S : Finset α, z ^ S.card *
        (M.submatrix (Subtype.val : S → α) (Subtype.val : S → α)).det := by
  let D : (α → R) [⋀^α]→ₗ[R] R := detRowAlternating
  rw [add_comm]; change D ((fun i ↦ (z • M) i) + (fun i ↦ (1 : Matrix α α R) i)) = _
  rw [D.map_add_univ]; refine sum_congr rfl fun S _ ↦ ?_
  have hsmul : S.piecewise (fun i ↦ (z • M) i) (fun i ↦ (1 : Matrix α α R) i) =
      fun i ↦ (if i ∈ S then z else 1) • S.piecewise M (1 : Matrix α α R) i := by
    funext i j; simp only [Finset.piecewise, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
  rw [hsmul, D.map_smul_univ, show (∏ i : α, if i ∈ S then z else 1) = z ^ S.card by
    simp [prod_ite_mem], smul_eq_mul]
  congr 1; exact det_piecewise_one_eq_submatrix M S

private lemma det_of_not_injective_eq_zero {α R : Type*} {n : ℕ} [CommRing R]
    (M : Matrix α α R) {f : Fin n → α} (hf : ¬ Injective f) :
    (Matrix.of fun a b ↦ M (f a) (f b)).det = 0 := by
  rw [Injective] at hf; push Not at hf; obtain ⟨a, b, hfab, hab⟩ := hf
  exact det_zero_of_row_eq hab (funext fun c ↦ by simp [hfab])

private lemma sum_det_of_injective_eq {α 𝕜 : Type*} [Fintype α] [DecidableEq α]
    [Field 𝕜] (M : Matrix α α 𝕜) (n : ℕ) :
    ∑ f : Fin n → α, (Matrix.of fun a b ↦ M (f a) (f b)).det =
      (n.factorial : 𝕜) * ∑ S ∈ univ.powersetCard n,
        (M.submatrix (Subtype.val : S → α) (Subtype.val : S → α)).det := by
  classical
  have hfilt : ∑ f : Fin n → α, (Matrix.of fun a b ↦ M (f a) (f b)).det =
      ∑ f ∈ univ.filter (Injective : (Fin n → α) → Prop),
        (Matrix.of fun a b ↦ M (f a) (f b)).det := by
    rw [← sum_filter_add_sum_filter_not univ (Injective : (Fin n → α) → Prop)]
    simp [sum_eq_zero fun f hf ↦ det_of_not_injective_eq_zero M (mem_filter.mp hf).2]
  have hmaps : ∀ f ∈ univ.filter (Injective : (Fin n → α) → Prop),
      univ.image f ∈ univ.powersetCard n := fun f hf ↦ mem_powersetCard.mpr ⟨subset_univ _, by
    rw [card_image_of_injective _ (mem_filter.mp hf).2, card_univ, Fintype.card_fin]⟩
  rw [hfilt, ← sum_fiberwise_of_maps_to hmaps, mul_sum]; refine sum_congr rfl fun S hS ↦ ?_
  let fib := (univ.filter (Injective : (Fin n → α) → Prop)).filter (univ.image · = S)
  let mkE (f : Fin n → α) (hf : Injective f) (him : univ.image f = S) : Fin n ≃ S :=
    Equiv.ofBijective (fun a ↦ ⟨f a, him ▸ mem_image_of_mem f (mem_univ a)⟩)
      ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        obtain ⟨a, _, rfl⟩ := mem_image.mp (him ▸ hy); exact ⟨a, rfl⟩⟩
  have hconst : ∀ f ∈ fib, (Matrix.of fun a b ↦ M (f a) (f b)).det =
      (M.submatrix Subtype.val Subtype.val).det := fun f hf ↦ by
    let e := mkE f (mem_filter.mp (mem_filter.mp hf).1).2 (mem_filter.mp hf).2
    rw [show Matrix.of (fun a b ↦ M (f a) (f b)) = (M.submatrix Subtype.val Subtype.val).submatrix
      e e by ext a b; rfl, det_submatrix_equiv_self]
  have hcard : (univ : Finset (Fin n ≃ S)).card = n.factorial := by
    have e1 : (Fin n ≃ S) ≃ Equiv.Perm (Fin n) := Equiv.equivCongr (Equiv.refl (Fin n))
      (Fintype.equivOfCardEq (by simp [(mem_powersetCard.mp hS).2])).symm
    rw [card_univ, Fintype.card_congr e1, Fintype.card_perm, Fintype.card_fin]
  rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
  refine congrArg (· * (M.submatrix Subtype.val Subtype.val).det) (congrArg Nat.cast ?_)
  rw [← hcard]; refine card_bij (fun f hf ↦ mkE f (mem_filter.mp (mem_filter.mp hf).1).2
    (mem_filter.mp hf).2) (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ funext fun a ↦
      congrArg (fun (e : Fin n ≃ S) ↦ (e a : α)) h) fun e _ ↦ ⟨fun a ↦ (e a : α), ?_, by
        ext a; rfl⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun _ _ h ↦ e.injective (Subtype.ext h)⟩,
    Finset.ext fun y ↦ ⟨fun hy ↦ by obtain ⟨a, _, rfl⟩ := mem_image.mp hy; exact (e a).property,
      fun hy ↦ mem_image.mpr ⟨e.symm ⟨y, hy⟩, mem_univ _, by simp⟩⟩⟩

/-- Symmetrized finite-sum principal-minor expansion of `(1 + z • M).det` over a field of
characteristic zero. -/
theorem det_one_add_smul_eq_sum_range {α 𝕜 : Type*} [Fintype α] [DecidableEq α]
    [Field 𝕜] [CharZero 𝕜] (M : Matrix α α 𝕜) (z : 𝕜) :
    (1 + z • M).det = ∑ n ∈ range (Fintype.card α + 1), (z ^ n / (n.factorial : 𝕜)) *
        ∑ f : Fin n → α, (Matrix.of fun a b ↦ M (f a) (f b)).det := by
  rw [det_one_add_smul_eq_sum_powerset, ← sum_fiberwise_of_maps_to
    (fun S (_ : S ∈ univ) ↦ mem_range.mpr (Nat.lt_succ_of_le (card_le_univ S)))]
  refine sum_congr rfl fun n _ ↦ ?_
  have hfact : (n.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [show (univ.filter fun S : Finset α ↦ S.card = n) = univ.powersetCard n by
      ext S; simp [mem_powersetCard], sum_det_of_injective_eq M n, div_eq_mul_inv, mul_assoc,
    ← mul_assoc (n.factorial : 𝕜)⁻¹, inv_mul_cancel₀ hfact, one_mul, mul_sum]
  exact sum_congr rfl fun S hS ↦ by rw [(mem_powersetCard.mp hS).2]

/-- Infinite-series principal-minor expansion of `(1 + z • M).det`. -/
theorem det_one_add_smul_eq_tsum {α 𝕜 : Type*} [Fintype α] [DecidableEq α]
    [Field 𝕜] [CharZero 𝕜] [TopologicalSpace 𝕜] (M : Matrix α α 𝕜) (z : 𝕜) :
    (1 + z • M).det = 1 + ∑' n : ℕ, (z ^ (n + 1) / ((n + 1).factorial : 𝕜)) *
        ∑ f : Fin (n + 1) → α, (Matrix.of fun a b ↦ M (f a) (f b)).det := by
  rw [det_one_add_smul_eq_sum_range, sum_range_succ',
    show (z ^ 0 / ((0 : ℕ).factorial : 𝕜)) *
      ∑ f : Fin 0 → α, (Matrix.of fun a b ↦ M (f a) (f b)).det = 1 by simp, add_comm]
  refine congrArg (1 + ·) (Eq.symm (tsum_eq_sum (s := range (Fintype.card α)) fun n hn ↦ ?_))
  rw [mem_range, not_lt] at hn
  rw [sum_eq_zero fun f _ ↦ det_of_not_injective_eq_zero M fun hinj ↦ by
    have := Fintype.card_le_of_injective f hinj; rw [Fintype.card_fin] at this; omega, mul_zero]

/-- Finite-sum principal-minor expansion for a column-weighted kernel `(i, j) ↦ w j * K i j`. -/
theorem det_one_add_smul_mul_col_eq_sum_range {α 𝕜 : Type*} [Fintype α] [DecidableEq α]
    [Field 𝕜] [CharZero 𝕜] (w : α → 𝕜) (K : α → α → 𝕜) (z : 𝕜) :
    (1 + z • Matrix.of fun i j ↦ w j * K i j).det =
      ∑ n ∈ range (Fintype.card α + 1), (z ^ n / (n.factorial : 𝕜)) *
        ∑ f : Fin n → α, (∏ b : Fin n, w (f b)) * (Matrix.of fun a b ↦ K (f a) (f b)).det := by
  rw [det_one_add_smul_eq_sum_range]; exact sum_congr rfl fun n _ ↦ congrArg _ <|
    sum_congr rfl fun f _ ↦ det_mul_row (fun b ↦ w (f b)) (Matrix.of fun a b ↦ K (f a) (f b))

/-- Infinite-series minor expansion for a column-weighted kernel `(i, j) ↦ w j * K i j`. -/
theorem det_one_add_smul_mul_col_eq_tsum {α 𝕜 : Type*} [Fintype α] [DecidableEq α]
    [Field 𝕜] [CharZero 𝕜] [TopologicalSpace 𝕜] (w : α → 𝕜) (K : α → α → 𝕜) (z : 𝕜) :
    (1 + z • Matrix.of fun i j ↦ w j * K i j).det =
      1 + ∑' n : ℕ, (z ^ (n + 1) / ((n + 1).factorial : 𝕜)) *
        ∑ f : Fin (n + 1) → α, (∏ b : Fin (n + 1), w (f b)) *
          (Matrix.of fun a b ↦ K (f a) (f b)).det := by
  rw [det_one_add_smul_eq_tsum]; exact congrArg (1 + ·) <| tsum_congr fun n ↦ congrArg _ <|
    sum_congr rfl fun f _ ↦ det_mul_row (fun b ↦ w (f b)) (Matrix.of fun a b ↦ K (f a) (f b))

/-- Multilinearity expansion of a determinant whose rows are weighted finite sums. -/
theorem det_of_sum_row_eq {m ι R : Type*} [Fintype m] [DecidableEq m] [Fintype ι]
    [CommRing R] (w : ι → R) (g : m → m → ι → R) :
    (Matrix.of fun i j ↦ ∑ a : ι, w a * g i j a).det =
      ∑ α : m → ι, (∏ i : m, w (α i)) * (Matrix.of fun i j ↦ g i j (α i)).det := by
  let D : (m → R) [⋀^m]→ₗ[R] R := detRowAlternating
  have hrow : Matrix.of (fun i j ↦ ∑ a : ι, w a * g i j a) =
      fun i ↦ ∑ a : ι, w a • (fun j ↦ g i j a) := by ext i j; simp [Finset.sum_apply, smul_eq_mul]
  change D.toMultilinearMap (Matrix.of fun i j ↦ ∑ a : ι, w a * g i j a) = _
  rw [hrow, D.toMultilinearMap.map_sum]
  exact sum_congr rfl fun α _ ↦ det_mul_column (fun i ↦ w (α i)) (Matrix.of fun i j ↦ g i j (α i))

/-- Multilinearity expansion of a determinant whose columns are weighted finite sums. -/
theorem det_of_sum_col_eq {m ι R : Type*} [Fintype m] [DecidableEq m] [Fintype ι]
    [CommRing R] (w : ι → R) (g : m → m → ι → R) :
    (Matrix.of fun i j ↦ ∑ a : ι, w a * g i j a).det =
      ∑ α : m → ι, (∏ j : m, w (α j)) * (Matrix.of fun i j ↦ g i j (α j)).det := by
  rw [← det_transpose, show (Matrix.of fun i j ↦ ∑ a : ι, w a * g i j a)ᵀ =
      Matrix.of fun i j ↦ ∑ a : ι, w a * g j i a by ext i j; rfl, det_of_sum_row_eq]
  exact sum_congr rfl fun α _ ↦ by rw [← det_transpose]; rfl

/-! ### Determinant Derivatives and Second-Derivative Hadamard Bounds -/

/-- Columnwise derivative of `t ↦ (A t).det`. -/
theorem hasDerivAt_det_col {α 𝕜 R : Type*} [Fintype α] [DecidableEq α]
    [NontriviallyNormedField 𝕜] [NormedCommRing R] [NormedAlgebra 𝕜 R]
    {A : 𝕜 → Matrix α α R} {A' : Matrix α α R} {t₀ : 𝕜}
    (hA : ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' i j) t₀) :
    HasDerivAt (fun t ↦ (A t).det)
      (∑ c : α, (Matrix.updateCol (A t₀) c (fun i ↦ A' i c)).det) t₀ := by
  have hsum : (∑ σ : Equiv.Perm α, ((Equiv.Perm.sign σ : ℤ) : R) *
      ∑ c : α, (∏ j ∈ univ.erase c, A t₀ (σ j) j) • A' (σ c) c) =
      ∑ c : α, (Matrix.updateCol (A t₀) c (fun i ↦ A' i c)).det := by
    simp_rw [mul_sum]; rw [sum_comm]; refine sum_congr rfl fun c _ ↦ ?_
    rw [det_apply']; refine sum_congr rfl fun σ _ ↦ ?_; rw [smul_eq_mul]; congr 1
    rw [mul_comm _ (A' (σ c) c), ← mul_prod_erase univ
      (fun j ↦ updateCol (A t₀) c (fun i ↦ A' i c) (σ j) j) (mem_univ c)]
    exact congrArg₂ (· * ·) (by simp [updateCol_self])
      (prod_congr rfl fun j hj ↦ by rw [updateCol_ne (ne_of_mem_erase hj)])
  exact (hsum ▸ HasDerivAt.fun_sum fun σ (_ : σ ∈ (univ : Finset (Equiv.Perm α))) ↦
    HasDerivAt.const_mul ((Equiv.Perm.sign σ : ℤ) : R) <|
      HasDerivAt.fun_finsetProd fun j (_ : j ∈ univ) ↦ hA (σ j) j).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ det_apply' (A t))

/-- Rowwise derivative of `t ↦ (A t).det`. -/
private theorem hasDerivAt_det {α 𝕜 R : Type*} [Fintype α] [DecidableEq α]
    [NontriviallyNormedField 𝕜] [NormedCommRing R] [NormedAlgebra 𝕜 R]
    {A : 𝕜 → Matrix α α R} {A' : Matrix α α R} {t₀ : 𝕜}
    (hA : ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' i j) t₀) :
    HasDerivAt (fun t ↦ (A t).det) (∑ r : α, (Matrix.updateRow (A t₀) r (A' r)).det) t₀ := by
  have hrow : (∑ r : α, (Matrix.updateCol (A t₀)ᵀ r (fun i ↦ A'ᵀ i r)).det) =
      ∑ r : α, (Matrix.updateRow (A t₀) r (A' r)).det := sum_congr rfl fun r _ ↦ by
    rw [← det_transpose]; congr 1; ext i j; by_cases hi : i = r <;> simp [hi]
  simpa only [det_transpose, hrow] using
    hasDerivAt_det_col (A := fun t ↦ (A t)ᵀ) (A' := A'ᵀ) (t₀ := t₀) fun i j ↦ hA j i

/-- Derivative of a determinant when only row `r` varies with `t`. -/
theorem hasDerivAt_det_updateRow {α 𝕜 R : Type*} [Fintype α] [DecidableEq α]
    [NontriviallyNormedField 𝕜] [NormedCommRing R] [NormedAlgebra 𝕜 R]
    (A₀ : Matrix α α R) (r : α) {v : 𝕜 → α → R} {v' : α → R} {t₀ : 𝕜}
    (hv : ∀ j, HasDerivAt (fun t ↦ v t j) (v' j) t₀) :
    HasDerivAt (fun t ↦ (A₀.updateRow r (v t)).det) (A₀.updateRow r v').det t₀ := by
  let A' : Matrix α α R := Matrix.of fun i j ↦ if i = r then v' j else 0
  have hA : ∀ i j, HasDerivAt (fun t ↦ (A₀.updateRow r (v t)) i j) (A' i j) t₀ := fun i j ↦
    if hi : i = r then by subst hi; simpa [A'] using hv j
    else by simpa [A', hi] using hasDerivAt_const t₀ (A₀ i j)
  exact (show (∑ i : α, (Matrix.updateRow (A₀.updateRow r (v t₀)) i (A' i)).det) =
      (A₀.updateRow r v').det by rw [sum_eq_single r (fun i _ hi ↦ det_eq_zero_of_row_eq_zero i
        fun j ↦ by simp [A', hi]) fun hr ↦ (hr (mem_univ r)).elim,
        show A' r = v' by ext j; simp [A'], updateRow_idem]) ▸ hasDerivAt_det hA

/-- Derivative of a determinant when only column `c` varies with `t`. -/
theorem hasDerivAt_det_updateCol {α 𝕜 R : Type*} [Fintype α] [DecidableEq α]
    [NontriviallyNormedField 𝕜] [NormedCommRing R] [NormedAlgebra 𝕜 R]
    (A₀ : Matrix α α R) (c : α) {v : 𝕜 → α → R} {v' : α → R} {t₀ : 𝕜}
    (hv : ∀ i, HasDerivAt (fun t ↦ v t i) (v' i) t₀) :
    HasDerivAt (fun t ↦ (A₀.updateCol c (v t)).det) (A₀.updateCol c v').det t₀ := by
  have hdet (u : α → R) : (A₀ᵀ.updateRow c u).det = (A₀.updateCol c u).det := by
    rw [← det_transpose]; congr 1; ext i j; by_cases hj : j = c <;> simp [hj]
  simpa only [hdet] using hasDerivAt_det_updateRow A₀ᵀ c hv

private lemma sum_updateCol_row_col_split {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (M : Matrix α α R) (r : α) (rowVec colVec : α → R) (A' : Matrix α α R)
    (hoff : ∀ i ≠ r, ∀ j ≠ r, A' i j = 0) (hrow : ∀ j ≠ r, A' r j = rowVec j)
    (hcol : ∀ i ≠ r, A' i r = colVec i) (hdiag : A' r r = rowVec r + colVec r) :
    (∑ c : α, (Matrix.updateCol M c (fun i ↦ A' i c)).det) =
      (Matrix.updateRow M r rowVec).det + (Matrix.updateCol M r colVec).det := by
  let rowSingle (c i : α) : R := if i = r then rowVec c else 0
  have hcol_sum : (∑ c : α, (Matrix.updateCol M c (rowSingle c)).det) =
      (Matrix.updateRow M r rowVec).det := by
    simp_rw [show ∀ c : α, (Matrix.updateCol M c (rowSingle c)).det = ∑ σ : Equiv.Perm α,
        if σ c = r then ((Equiv.Perm.sign σ : ℤ) : R) *
          ∏ j : α, (Matrix.updateRow M r rowVec) (σ j) j else 0 from fun c ↦ by
      rw [det_apply']; refine sum_congr rfl fun σ _ ↦ ?_
      exact if hσ : σ c = r then by
        simp only [hσ, ↓reduceIte]; refine congrArg _ <| prod_congr rfl fun j _ ↦ ?_
        exact if hj : j = c then by subst hj; simp [rowSingle, hσ]
        else by simp [hj, show σ j ≠ r from fun h ↦ hj (σ.injective (h.trans hσ.symm))]
      else by simp only [hσ, ↓reduceIte]; rw [prod_eq_zero (mem_univ c) (by simp [rowSingle, hσ]),
        mul_zero]]
    rw [sum_comm, det_apply']; refine sum_congr rfl fun σ _ ↦ ?_
    rw [sum_eq_single (σ.symm r) (fun c _ hc ↦ ite_eq_right fun h ↦ hc (σ.eq_symm_apply.mpr h))
      (fun hmem ↦ (hmem (mem_univ _)).elim)]; simp
  have hsplit_r : (Matrix.updateCol M r (fun i ↦ A' i r)).det =
      (Matrix.updateCol M r (rowSingle r)).det + (Matrix.updateCol M r colVec).det := by
    rw [show (fun i ↦ A' i r) = rowSingle r + colVec from funext fun i ↦ by
      by_cases hi : i = r <;> simp [rowSingle, hi, hdiag, hcol], det_updateCol_add]
  have hoff_term : ∀ c ∈ univ.erase r,
      (Matrix.updateCol M c (fun i ↦ A' i c)).det = (Matrix.updateCol M c (rowSingle c)).det :=
    fun c hc ↦ by rw [show (fun i ↦ A' i c) = rowSingle c from funext fun i ↦ by
      have hcr := ne_of_mem_erase hc
      by_cases hi : i = r <;> simp [rowSingle, hi, hrow c hcr, hoff _ _ c hcr]]
  rw [← add_sum_erase univ _ (mem_univ r), sum_congr rfl hoff_term, hsplit_r, add_assoc,
    add_comm (Matrix.updateCol M r colVec).det, ← add_assoc,
    add_sum_erase univ (fun c ↦ (Matrix.updateCol M c (rowSingle c)).det) (mem_univ r), hcol_sum]

/-- Derivative of a determinant when `A t` varies only in row `r` and column `r`, decomposed into
a row-updated determinant plus a column-updated determinant. -/
theorem hasDerivAt_det_of_updateRowCol {α 𝕜 R : Type*} [Fintype α] [DecidableEq α]
    [NontriviallyNormedField 𝕜] [NormedCommRing R] [NormedAlgebra 𝕜 R]
    {A : 𝕜 → Matrix α α R} {A' : Matrix α α R} (r : α) (rowVec colVec : α → R) {t₀ : 𝕜}
    (hA : ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' i j) t₀)
    (hoff : ∀ i ≠ r, ∀ j ≠ r, A' i j = 0) (hrow : ∀ j ≠ r, A' r j = rowVec j)
    (hcol : ∀ i ≠ r, A' i r = colVec i) (hdiag : A' r r = rowVec r + colVec r) :
    HasDerivAt (fun t ↦ (A t).det)
      ((Matrix.updateRow (A t₀) r rowVec).det + (Matrix.updateCol (A t₀) r colVec).det) t₀ :=
  sum_updateCol_row_col_split (A t₀) r rowVec colVec A' hoff hrow hcol hdiag ▸
    hasDerivAt_det_col hA

private lemma hasDerivAt_diag_of_partials {F F₁₀ F₀₁ : ℝ → ℝ → ℂ} {U : Set ℝ}
    (hU : IsOpen U) {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    (h₁₀ : ∀ u ∈ U, ∀ v ∈ U, HasDerivAt (fun z ↦ F z v) (F₁₀ u v) u)
    (h₀₁ : HasDerivAt (fun z ↦ F t₀ z) (F₀₁ t₀ t₀) t₀)
    (hcont : ContinuousAt (uncurry F₁₀) (t₀, t₀)) :
    HasDerivAt (fun t ↦ F t t) (F₁₀ t₀ t₀ + F₀₁ t₀ t₀) t₀ := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
  have h₀₁_ev := (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp h₀₁)) (half_pos hc)
  obtain ⟨δ₁, hδ₁, hballU⟩ := Metric.isOpen_iff.mp hU t₀ ht₀
  obtain ⟨δ₂, hδ₂, hballC⟩ := Metric.continuousAt_iff.mp hcont (c / 2) (half_pos hc)
  let δ := min δ₁ δ₂; have hδ : 0 < δ := lt_min hδ₁ hδ₂
  filter_upwards [h₀₁_ev, Metric.ball_mem_nhds t₀ hδ] with t ht₀₁ htball
  let g : ℝ → ℂ := fun u ↦ F u t - u • F₁₀ t₀ t₀
  have hmvt := (convex_ball t₀ δ).norm_image_sub_le_of_norm_hasDerivWithin_le (f := g)
    (fun u hu ↦ ((h₁₀ u (hballU (Metric.ball_subset_ball (min_le_left _ _) hu)) t
      (hballU (Metric.ball_subset_ball (min_le_left _ _) htball))).sub
      (by simpa using (hasDerivAt_id u).smul_const (F₁₀ t₀ t₀))).hasDerivWithinAt)
    (fun u hu ↦ by
      have hp : dist (u, t) (t₀, t₀) < δ₂ := max_lt
        (Metric.ball_subset_ball (min_le_right _ _) hu)
        (Metric.ball_subset_ball (min_le_right _ _) htball)
      rw [← dist_eq_norm]; exact (hballC hp).le) (Metric.mem_ball_self hδ) htball
  rw [show g t - g t₀ = F t t - F t₀ t - (t - t₀) • F₁₀ t₀ t₀ by simp only [g, sub_smul]; abel]
    at hmvt
  have hsum : F t t - F t₀ t₀ - (t - t₀) • (F₁₀ t₀ t₀ + F₀₁ t₀ t₀) =
      (F t t - F t₀ t - (t - t₀) • F₁₀ t₀ t₀) + (F t₀ t - F t₀ t₀ - (t - t₀) • F₀₁ t₀ t₀) := by
    rw [smul_add]; ring_nf
  calc ‖F t t - F t₀ t₀ - (t - t₀) • (F₁₀ t₀ t₀ + F₀₁ t₀ t₀)‖
      ≤ ‖F t t - F t₀ t - (t - t₀) • F₁₀ t₀ t₀‖ +
        ‖F t₀ t - F t₀ t₀ - (t - t₀) • F₀₁ t₀ t₀‖ := hsum ▸ norm_add_le _ _
    _ ≤ c * ‖t - t₀‖ := by linarith

private lemma hasDerivAt_diag_of_partials_snd {F F₁₀ F₀₁ : ℝ → ℝ → ℂ} {U : Set ℝ}
    (hU : IsOpen U) {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    (h₁₀ : HasDerivAt (fun z ↦ F z t₀) (F₁₀ t₀ t₀) t₀)
    (h₀₁ : ∀ u ∈ U, ∀ v ∈ U, HasDerivAt (fun z ↦ F u z) (F₀₁ u v) v)
    (hcont : ContinuousAt (uncurry F₀₁) (t₀, t₀)) :
    HasDerivAt (fun t ↦ F t t) (F₁₀ t₀ t₀ + F₀₁ t₀ t₀) t₀ := by
  have hcont_swap : ContinuousAt (uncurry F₀₁ ∘ fun p : ℝ × ℝ ↦ (p.2, p.1)) (t₀, t₀) :=
    ContinuousAt.comp (x := (t₀, t₀)) hcont (continuous_snd.prodMk continuous_fst).continuousAt
  simpa [add_comm] using hasDerivAt_diag_of_partials (F := fun u v ↦ F v u)
    (F₁₀ := fun u v ↦ F₀₁ v u) (F₀₁ := fun u v ↦ F₁₀ v u) hU ht₀
    (fun u hu v hv ↦ h₀₁ v hv u hu) h₁₀ hcont_swap

/-- First derivative of `t ↦ det (F i (update x r t i) (update x r t j))`. -/
def updateKernelRowColDeriv {n : ℕ} (F F₁₀ F₀₁ : Fin n → ℝ → ℝ → ℂ)
    (x : Fin n → ℝ) (r : Fin n) (t : ℝ) : ℂ :=
  let xt := update x r t; let M := Matrix.of fun i j ↦ F i (xt i) (xt j)
  (M.updateRow r fun j ↦ F₁₀ r t (xt j)).det + (M.updateCol r fun i ↦ F₀₁ i (xt i) t).det

/-- Definitional unfolding of `Matrix.updateKernelRowColDeriv`. -/
theorem updateKernelRowColDeriv_def {n : ℕ} (F F₁₀ F₀₁ : Fin n → ℝ → ℝ → ℂ)
    (x : Fin n → ℝ) (r : Fin n) (t : ℝ) :
    updateKernelRowColDeriv F F₁₀ F₀₁ x r t =
      ((Matrix.of fun i j ↦ F i (update x r t i) (update x r t j)).updateRow r
        (fun j ↦ F₁₀ r t (update x r t j))).det +
      ((Matrix.of fun i j ↦ F i (update x r t i) (update x r t j)).updateCol r
        (fun i ↦ F₀₁ i (update x r t i) t)).det := by rfl

/-- Second derivative of `t ↦ det (F i (update x r t i) (update x r t j))`. -/
def updateKernelRowColSecondDeriv {n : ℕ} (F F₁₀ F₀₁ F₂₀ F₁₁ F₀₂ : Fin n → ℝ → ℝ → ℂ)
    (x : Fin n → ℝ) (r : Fin n) (t : ℝ) : ℂ :=
  let xt := update x r t; let M := Matrix.of fun i j ↦ F i (xt i) (xt j)
  let M₁₁ : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ if i = r ∧ j = r then F₁₁ r t t
    else if i = r then F₁₀ r t (x j) else if j = r then F₀₁ i (x i) t else F i (x i) (x j)
  (M.updateRow r fun j ↦ F₂₀ r t (xt j)).det + 2 * M₁₁.det +
    (M.updateCol r fun i ↦ F₀₂ i (xt i) t).det

/-- Definitional unfolding of `Matrix.updateKernelRowColSecondDeriv`. -/
theorem updateKernelRowColSecondDeriv_def {n : ℕ}
    (F F₁₀ F₀₁ F₂₀ F₁₁ F₀₂ : Fin n → ℝ → ℝ → ℂ) (x : Fin n → ℝ) (r : Fin n) (t : ℝ) :
    updateKernelRowColSecondDeriv F F₁₀ F₀₁ F₂₀ F₁₁ F₀₂ x r t =
      ((Matrix.of fun i j ↦ F i (update x r t i) (update x r t j)).updateRow r
        (fun j ↦ F₂₀ r t (update x r t j))).det +
      2 * (Matrix.of fun i j ↦ if i = r ∧ j = r then F₁₁ r t t else if i = r then F₁₀ r t (x j)
        else if j = r then F₀₁ i (x i) t else F i (x i) (x j)).det +
      ((Matrix.of fun i j ↦ F i (update x r t i) (update x r t j)).updateCol r
        (fun i ↦ F₀₂ i (update x r t i) t)).det := by rfl

private lemma updateKernelRowColDeriv_eq_sum_det {n : ℕ} (F F₁₀ F₀₁ : Fin n → ℝ → ℝ → ℂ)
    (x : Fin n → ℝ) (r : Fin n) :
    updateKernelRowColDeriv F F₁₀ F₀₁ x r = fun t ↦
      (Matrix.of fun i j ↦ (if i = r then F₁₀ r else F i)
        (update x r t i) (update x r t j)).det +
      (Matrix.of fun i j ↦ (if j = r then F₀₁ i else F i)
        (update x r t i) (update x r t j)).det := by
  ext t; rw [updateKernelRowColDeriv_def]; congr 2 <;> ext i j
  · by_cases hi : i = r <;> simp [hi]
  · by_cases hj : j = r <;> simp [hj]

private lemma hasDerivAt_det_entrywise_updateRowCol {n : ℕ}
    (G G₁₀ G₀₁ : Fin n → Fin n → ℝ → ℝ → ℂ) (x : Fin n → ℝ) (r : Fin n) {t₀ : ℝ}
    (hrow : ∀ j ≠ r, HasDerivAt (fun t ↦ G r j t (x j)) (G₁₀ r j t₀ (x j)) t₀)
    (hcol : ∀ i ≠ r, HasDerivAt (fun t ↦ G i r (x i) t) (G₀₁ i r (x i) t₀) t₀)
    (hdiag : HasDerivAt (fun t ↦ G r r t t) (G₁₀ r r t₀ t₀ + G₀₁ r r t₀ t₀) t₀) :
    HasDerivAt (fun t ↦ (Matrix.of fun i j ↦ G i j (update x r t i) (update x r t j)).det)
      (((Matrix.of fun i j ↦ G i j (update x r t₀ i) (update x r t₀ j)).updateRow r
        (fun j ↦ G₁₀ r j t₀ (update x r t₀ j))).det +
      ((Matrix.of fun i j ↦ G i j (update x r t₀ i) (update x r t₀ j)).updateCol r
        (fun i ↦ G₀₁ i r (update x r t₀ i) t₀)).det) t₀ := by
  let A' : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦
    if i = r ∧ j = r then G₁₀ r r t₀ t₀ + G₀₁ r r t₀ t₀
    else if i = r then G₁₀ r j t₀ (x j) else if j = r then G₀₁ i r (x i) t₀ else 0
  have hA : ∀ i j, HasDerivAt (fun t ↦ G i j (update x r t i) (update x r t j)) (A' i j) t₀ :=
    fun i j ↦ if hi : i = r then if hj : j = r then by rw [hi, hj]; simpa [A'] using hdiag
      else by rw [hi]; simpa [A', hj] using hrow j hj
    else if hj : j = r then by rw [hj]; simpa [A', hi] using hcol i hi
    else by simpa [A', hi, hj] using hasDerivAt_const t₀ (G i j (x i) (x j))
  exact hasDerivAt_det_of_updateRowCol r (fun j ↦ G₁₀ r j t₀ (update x r t₀ j))
    (fun i ↦ G₀₁ i r (update x r t₀ i) t₀) hA (fun i hi j hj ↦ by simp [A', hi, hj])
    (fun j hj ↦ by simp [A', hj]) (fun i hi ↦ by simp [A', hi]) (by simp [A'])

private lemma hasDerivAt_updateKernelRowColDeriv_of_hasDerivAt {n : ℕ}
    (F F₁₀ F₀₁ F₂₀ F₁₁ F₀₂ : Fin n → ℝ → ℝ → ℂ) (x : Fin n → ℝ) (r : Fin n) {t₀ : ℝ}
    (hrow₁ : ∀ j ≠ r, HasDerivAt (fun t ↦ F r t (x j)) (F₁₀ r t₀ (x j)) t₀)
    (hcol₁ : ∀ i ≠ r, HasDerivAt (fun t ↦ F i (x i) t) (F₀₁ i (x i) t₀) t₀)
    (hrow₂ : ∀ j ≠ r, HasDerivAt (fun t ↦ F₁₀ r t (x j)) (F₂₀ r t₀ (x j)) t₀)
    (hcol₂ : ∀ i ≠ r, HasDerivAt (fun t ↦ F₀₁ i (x i) t) (F₀₂ i (x i) t₀) t₀)
    (hdiag₁₀ : HasDerivAt (fun t ↦ F₁₀ r t t) (F₂₀ r t₀ t₀ + F₁₁ r t₀ t₀) t₀)
    (hdiag₀₁ : HasDerivAt (fun t ↦ F₀₁ r t t) (F₁₁ r t₀ t₀ + F₀₂ r t₀ t₀) t₀) :
    HasDerivAt (updateKernelRowColDeriv F F₁₀ F₀₁ x r)
      (updateKernelRowColSecondDeriv F F₁₀ F₀₁ F₂₀ F₁₁ F₀₂ x r t₀) t₀ := by
  let xt := update x r t₀; let M := Matrix.of fun i j ↦ F i (xt i) (xt j)
  let M₁₁ : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ if i = r ∧ j = r then F₁₁ r t₀ t₀
    else if i = r then F₁₀ r t₀ (x j) else if j = r then F₀₁ i (x i) t₀ else F i (x i) (x j)
  have hd_row := (hasDerivAt_det_entrywise_updateRowCol (fun i _ ↦ if i = r then F₁₀ r else F i)
    (fun i _ ↦ if i = r then F₂₀ r else F₁₀ i) (fun i _ ↦ if i = r then F₁₁ r else F₀₁ i) x r
    (fun j hj ↦ by simpa using hrow₂ j hj) (fun i hi ↦ by simpa [hi] using hcol₁ i hi)
    (by simpa using hdiag₁₀)).congr_deriv <| show _ =
      (M.updateRow r fun j ↦ F₂₀ r t₀ (xt j)).det + M₁₁.det from congrArg₂ (· + ·)
        (congrArg det <| by ext i j; by_cases hi : i = r <;> simp [M, xt, hi])
        (congrArg det <| by
          ext i j; by_cases hi : i = r <;> by_cases hj : j = r <;> simp [M₁₁, hi, hj])
  have hd_col := (hasDerivAt_det_entrywise_updateRowCol (fun i j ↦ if j = r then F₀₁ i else F i)
    (fun i j ↦ if j = r then F₁₁ i else F₁₀ i) (fun i j ↦ if j = r then F₀₂ i else F₀₁ i) x r
    (fun j hj ↦ by simpa [hj] using hrow₁ j hj) (fun i hi ↦ by simpa using hcol₂ i hi)
    (by simpa using hdiag₀₁)).congr_deriv <| show _ =
      M₁₁.det + (M.updateCol r fun i ↦ F₀₂ i (xt i) t₀).det from congrArg₂ (· + ·)
        (congrArg det <| by
          ext i j; by_cases hi : i = r <;> by_cases hj : j = r <;> simp [M₁₁, hi, hj])
        (congrArg det <| by ext i j; by_cases hj : j = r <;> simp [M, xt, hj])
  rw [updateKernelRowColDeriv_eq_sum_det]; refine (hd_row.add hd_col).congr_deriv ?_
  rw [updateKernelRowColSecondDeriv_def]; dsimp only [M, xt]; ring

private lemma continuousOn_det_entries {n : ℕ} {S : Set ℝ} {A : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j, ContinuousOn (fun t ↦ A t i j) S) : ContinuousOn (fun t ↦ (A t).det) S := by
  simp_rw [det_apply']
  exact continuousOn_finsetSum univ fun σ _ ↦ ContinuousOn.mul continuousOn_const <|
    continuousOn_finsetProd univ fun j _ ↦ hA (σ j) j

private lemma continuousOn_det_updateKernel_gen {n : ℕ} (G : Fin n → Fin n → ℝ → ℝ → ℂ)
    {S : Set ℝ} (hG : ∀ i j, ContinuousOn (uncurry (G i j)) (S ×ˢ S))
    (r : Fin n) {x : Fin n → ℝ} (hx : ∀ i ≠ r, x i ∈ S) :
    ContinuousOn (fun t ↦ (Matrix.of fun i j ↦ G i j (update x r t i) (update x r t j)).det) S :=
  continuousOn_det_entries fun i j ↦
    if hi : i = r then if hj : j = r then by
      rw [hi, hj]; simpa [comp_def] using
        (hG r r).comp (continuousOn_id.prodMk continuousOn_id) fun t ht ↦ ⟨ht, ht⟩
    else by
      rw [hi]; simpa [comp_def, hj] using
        (hG r j).comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, hx j hj⟩
    else if hj : j = r then by
      rw [hj]; simpa [comp_def, hi] using
        (hG i r).comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨hx i hi, ht⟩
    else by simpa [hi, hj] using continuousOn_const

/-- Continuity on `S` of `updateKernelRowColDeriv F F₁₀ F₀₁ x r`. -/
theorem continuousOn_updateKernelRowColDeriv {n : ℕ} (F F₁₀ F₀₁ : Fin n → ℝ → ℝ → ℂ)
    {S : Set ℝ} (r : Fin n) (hF : ∀ i, ContinuousOn (uncurry (F i)) (S ×ˢ S))
    (hF₁₀ : ContinuousOn (uncurry (F₁₀ r)) (S ×ˢ S))
    (hF₀₁ : ∀ i, ContinuousOn (uncurry (F₀₁ i)) (S ×ˢ S))
    {x : Fin n → ℝ} (hx : ∀ i ≠ r, x i ∈ S) :
    ContinuousOn (updateKernelRowColDeriv F F₁₀ F₀₁ x r) S := by
  rw [updateKernelRowColDeriv_eq_sum_det]
  exact (continuousOn_det_updateKernel_gen (fun i _ ↦ if i = r then F₁₀ r else F i)
      (fun i _ ↦ by by_cases hi : i = r <;> simp [hi, hF₁₀, hF i]) r hx).add
    (continuousOn_det_updateKernel_gen (fun i j ↦ if j = r then F₀₁ i else F i)
      (fun i j ↦ by by_cases hj : j = r <;> simp [hj, hF₀₁ i, hF i]) r hx)

/-- First derivative of `t ↦ det (F i (update x r t i) (update x r t j))` on `U ⊆ S`. -/
theorem hasDerivAt_det_updateKernelRowCol {n : ℕ} (F F₁₀ F₀₁ : Fin n → ℝ → ℝ → ℂ)
    {U S : Set ℝ} (hU : IsOpen U) (hUS : U ⊆ S) (r : Fin n)
    (h₁₀ : ∀ u ∈ U, ∀ v ∈ S, HasDerivAt (fun z ↦ F r z v) (F₁₀ r u v) u)
    (h₀₁ : ∀ i, ∀ u ∈ S, ∀ v ∈ U, HasDerivAt (fun z ↦ F i u z) (F₀₁ i u v) v)
    (hcont₁₀ : ContinuousOn (uncurry (F₁₀ r)) (U ×ˢ U))
    {x : Fin n → ℝ} (hx : ∀ i ≠ r, x i ∈ S) {t₀ : ℝ} (ht₀ : t₀ ∈ U) :
    HasDerivAt (fun t ↦ (Matrix.of fun i j ↦ F i (update x r t i) (update x r t j)).det)
      (updateKernelRowColDeriv F F₁₀ F₀₁ x r t₀) t₀ := by
  simpa only [updateKernelRowColDeriv_def] using hasDerivAt_det_entrywise_updateRowCol
    (fun i _ ↦ F i) (fun i _ ↦ F₁₀ i) (fun i _ ↦ F₀₁ i) x r
    (fun j hj ↦ h₁₀ t₀ ht₀ (x j) (hx j hj)) (fun i hi ↦ h₀₁ i (x i) (hx i hi) t₀ ht₀)
    (hasDerivAt_diag_of_partials hU ht₀ (fun u hu v hv ↦ h₁₀ u hu v (hUS hv))
      (h₀₁ r t₀ (hUS ht₀) t₀ ht₀) (hcont₁₀.continuousAt ((hU.prod hU).mem_nhds ⟨ht₀, ht₀⟩)))

/-- Second derivative of `t ↦ updateKernelRowColDeriv F F₁₀ F₀₁ x r t` on `U ⊆ S`. -/
theorem hasDerivAt_updateKernelRowColDeriv {n : ℕ} (F F₁₀ F₀₁ F₂₀ F₁₁ F₀₂ : Fin n → ℝ → ℝ → ℂ)
    {U S : Set ℝ} (hU : IsOpen U) (hUS : U ⊆ S) (r : Fin n)
    (h₁₀ : ∀ u ∈ U, ∀ v ∈ S, HasDerivAt (fun z ↦ F r z v) (F₁₀ r u v) u)
    (h₀₁ : ∀ i, ∀ u ∈ S, ∀ v ∈ U, HasDerivAt (fun z ↦ F i u z) (F₀₁ i u v) v)
    (h₂₀ : ∀ u ∈ U, ∀ v ∈ S, HasDerivAt (fun z ↦ F₁₀ r z v) (F₂₀ r u v) u)
    (h₁₁_row : ∀ u ∈ U, ∀ v ∈ U, HasDerivAt (fun z ↦ F₁₀ r u z) (F₁₁ r u v) v)
    (h₁₁_col : ∀ u ∈ U, ∀ v ∈ U, HasDerivAt (fun z ↦ F₀₁ r z v) (F₁₁ r u v) u)
    (h₀₂ : ∀ i, ∀ u ∈ S, ∀ v ∈ U, HasDerivAt (fun z ↦ F₀₁ i u z) (F₀₂ i u v) v)
    (hcont₁₁ : ContinuousOn (uncurry (F₁₁ r)) (U ×ˢ U))
    {x : Fin n → ℝ} (hx : ∀ i ≠ r, x i ∈ S) {t₀ : ℝ} (ht₀ : t₀ ∈ U) :
    HasDerivAt (updateKernelRowColDeriv F F₁₀ F₀₁ x r)
      (updateKernelRowColSecondDeriv F F₁₀ F₀₁ F₂₀ F₁₁ F₀₂ x r t₀) t₀ := by
  have hp : U ×ˢ U ∈ 𝓝 (t₀, t₀) := (hU.prod hU).mem_nhds ⟨ht₀, ht₀⟩
  exact hasDerivAt_updateKernelRowColDeriv_of_hasDerivAt F F₁₀ F₀₁ F₂₀ F₁₁ F₀₂ x r
    (fun j hj ↦ h₁₀ t₀ ht₀ (x j) (hx j hj)) (fun i hi ↦ h₀₁ i (x i) (hx i hi) t₀ ht₀)
    (fun j hj ↦ h₂₀ t₀ ht₀ (x j) (hx j hj)) (fun i hi ↦ h₀₂ i (x i) (hx i hi) t₀ ht₀)
    (hasDerivAt_diag_of_partials_snd hU ht₀ (h₂₀ t₀ ht₀ t₀ (hUS ht₀)) h₁₁_row
      (hcont₁₁.continuousAt hp))
    (hasDerivAt_diag_of_partials hU ht₀ h₁₁_col (h₀₂ r t₀ (hUS ht₀) t₀ ht₀)
      (hcont₁₁.continuousAt hp))

/-- Uniform Hadamard bound on `updateKernelRowColSecondDeriv`. -/
theorem norm_updateKernelRowColSecondDeriv_le {n : ℕ}
    (F F₁₀ F₀₁ F₂₀ F₁₁ F₀₂ : Fin n → ℝ → ℝ → ℂ) {x : Fin n → ℝ} (r : Fin n) (t : ℝ)
    {A : ℝ} (hA : 0 ≤ A) (hF_off : ∀ i ≠ r, ∀ j ≠ r, ‖F i (x i) (x j)‖ ≤ A)
    (hF_row : ∀ j ≠ r, ‖F r t (x j)‖ ≤ A) (hF_col : ∀ i ≠ r, ‖F i (x i) t‖ ≤ A)
    (hF₁₀_off : ∀ j ≠ r, ‖F₁₀ r t (x j)‖ ≤ A) (hF₀₁_off : ∀ i ≠ r, ‖F₀₁ i (x i) t‖ ≤ A)
    (hF₂₀ : ∀ j, ‖F₂₀ r t (update x r t j)‖ ≤ A) (hF₁₁ : ‖F₁₁ r t t‖ ≤ A)
    (hF₀₂ : ∀ i, ‖F₀₂ i (update x r t i) t‖ ≤ A) :
    ‖updateKernelRowColSecondDeriv F F₁₀ F₀₁ F₂₀ F₁₁ F₀₂ x r t‖ ≤
      4 * (n : ℝ) ^ ((n : ℝ) / 2) * A ^ n := by
  let xt := update x r t; let M := Matrix.of fun i j ↦ F i (xt i) (xt j)
  let M₂₀ := M.updateRow r fun j ↦ F₂₀ r t (xt j); let M₀₂ := M.updateCol r fun i ↦ F₀₂ i (xt i) t
  let M₁₁ : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ if i = r ∧ j = r then F₁₁ r t t
    else if i = r then F₁₀ r t (x j) else if j = r then F₀₁ i (x i) t else F i (x i) (x j)
  have hM₂₀ : ‖M₂₀.det‖ ≤ (n : ℝ) ^ ((n : ℝ) / 2) * A ^ n := norm_det_le_rpow_of_le hA fun i j ↦
    if hi : i = r then by rw [hi]; simpa [M₂₀] using hF₂₀ j
    else if hj : j = r then by rw [hj]; simpa [M₂₀, M, xt, hi] using hF_col i hi
    else by simpa [M₂₀, M, xt, hi, hj] using hF_off i hi j hj
  have hM₁₁ : ‖M₁₁.det‖ ≤ (n : ℝ) ^ ((n : ℝ) / 2) * A ^ n := norm_det_le_rpow_of_le hA fun i j ↦
    if hi : i = r then if hj : j = r then by rw [hi, hj]; simpa [M₁₁] using hF₁₁
      else by rw [hi]; simpa [M₁₁, hj] using hF₁₀_off j hj
    else if hj : j = r then by rw [hj]; simpa [M₁₁, hi] using hF₀₁_off i hi
    else by simpa [M₁₁, hi, hj] using hF_off i hi j hj
  have hM₀₂ : ‖M₀₂.det‖ ≤ (n : ℝ) ^ ((n : ℝ) / 2) * A ^ n := norm_det_le_rpow_of_le hA fun i j ↦
    if hj : j = r then by rw [hj]; simpa [M₀₂] using hF₀₂ i
    else if hi : i = r then by rw [hi]; simpa [M₀₂, M, xt, hj] using hF_row j hj
    else by simpa [M₀₂, M, xt, hi, hj] using hF_off i hi j hj
  rw [updateKernelRowColSecondDeriv_def]
  have htri : ‖M₂₀.det + 2 * M₁₁.det + M₀₂.det‖ ≤ (‖M₂₀.det‖ + 2 * ‖M₁₁.det‖) + ‖M₀₂.det‖ := by
    grw [norm_add_le, norm_add_le, norm_mul, Complex.norm_ofNat]
  change ‖M₂₀.det + 2 * M₁₁.det + M₀₂.det‖ ≤ _; linarith

/-! #### Two-Variable Kernel `K (x i) (x j)` -/

/-- Continuity on `S` of `t ↦ det (K (update x r t i) (update x r t j))`. -/
theorem continuousOn_det_updateKernel {n : ℕ} {K : ℝ → ℝ → ℂ} {S : Set ℝ}
    (hK : ContinuousOn (uncurry K) (S ×ˢ S)) (r : Fin n) {x : Fin n → ℝ} (hx : ∀ i ≠ r, x i ∈ S) :
    ContinuousOn (fun t ↦ (Matrix.of fun i j ↦ K (update x r t i) (update x r t j)).det) S :=
  continuousOn_det_updateKernel_gen (fun _ _ ↦ K) (fun _ _ ↦ hK) r hx

/-- First derivative of `t ↦ det (K (update x r t i) (update x r t j))` on `U ⊆ S`. -/
theorem hasDerivAt_det_updateKernel {n : ℕ} (K K₁₀ K₀₁ : ℝ → ℝ → ℂ) {U S : Set ℝ}
    (hU : IsOpen U) (hUS : U ⊆ S) (r : Fin n)
    (h₁₀ : ∀ u ∈ U, ∀ v ∈ S, HasDerivAt (fun z ↦ K z v) (K₁₀ u v) u)
    (h₀₁ : ∀ u ∈ S, ∀ v ∈ U, HasDerivAt (fun z ↦ K u z) (K₀₁ u v) v)
    (hcont₁₀ : ContinuousOn (uncurry K₁₀) (U ×ˢ U))
    {x : Fin n → ℝ} (hx : ∀ i ≠ r, x i ∈ S) {t₀ : ℝ} (ht₀ : t₀ ∈ U) :
    HasDerivAt (fun t ↦ (Matrix.of fun i j ↦ K (update x r t i) (update x r t j)).det)
      (updateKernelRowColDeriv (fun _ ↦ K) (fun _ ↦ K₁₀) (fun _ ↦ K₀₁) x r t₀) t₀ :=
  hasDerivAt_det_updateKernelRowCol _ _ _ hU hUS r h₁₀ (fun _ ↦ h₀₁) hcont₁₀ hx ht₀

/-- Second derivative of `t ↦ det (K (update x r t i) (update x r t j))` on `U ⊆ S`. -/
theorem hasDerivAt_second_det_updateKernel {n : ℕ} (K K₁₀ K₀₁ K₂₀ K₁₁ K₀₂ : ℝ → ℝ → ℂ)
    {U S : Set ℝ} (hU : IsOpen U) (hUS : U ⊆ S) (r : Fin n)
    (h₁₀ : ∀ u ∈ U, ∀ v ∈ S, HasDerivAt (fun z ↦ K z v) (K₁₀ u v) u)
    (h₀₁ : ∀ u ∈ S, ∀ v ∈ U, HasDerivAt (fun z ↦ K u z) (K₀₁ u v) v)
    (h₂₀ : ∀ u ∈ U, ∀ v ∈ S, HasDerivAt (fun z ↦ K₁₀ z v) (K₂₀ u v) u)
    (h₁₁_row : ∀ u ∈ U, ∀ v ∈ U, HasDerivAt (fun z ↦ K₁₀ u z) (K₁₁ u v) v)
    (h₁₁_col : ∀ u ∈ U, ∀ v ∈ U, HasDerivAt (fun z ↦ K₀₁ z v) (K₁₁ u v) u)
    (h₀₂ : ∀ u ∈ S, ∀ v ∈ U, HasDerivAt (fun z ↦ K₀₁ u z) (K₀₂ u v) v)
    (hcont₁₁ : ContinuousOn (uncurry K₁₁) (U ×ˢ U))
    {x : Fin n → ℝ} (hx : ∀ i ≠ r, x i ∈ S) {t₀ : ℝ} (ht₀ : t₀ ∈ U) :
    HasDerivAt (updateKernelRowColDeriv (fun _ ↦ K) (fun _ ↦ K₁₀) (fun _ ↦ K₀₁) x r)
      (updateKernelRowColSecondDeriv (fun _ ↦ K) (fun _ ↦ K₁₀) (fun _ ↦ K₀₁)
        (fun _ ↦ K₂₀) (fun _ ↦ K₁₁) (fun _ ↦ K₀₂) x r t₀) t₀ :=
  hasDerivAt_updateKernelRowColDeriv _ _ _ _ _ _ hU hUS r h₁₀ (fun _ ↦ h₀₁)
    h₂₀ h₁₁_row h₁₁_col (fun _ ↦ h₀₂) hcont₁₁ hx ht₀

/-- **Bornemann second-derivative Hadamard bound** (`k = 2`) for `det(K (x i) (x j))`. -/
theorem norm_det_updateKernel_secondDeriv_le {n : ℕ} (K K₁₀ K₀₁ K₂₀ K₁₁ K₀₂ : ℝ → ℝ → ℂ)
    {S : Set ℝ} (r : Fin n) {x : Fin n → ℝ} (hx : ∀ i ≠ r, x i ∈ S) {t : ℝ} (ht : t ∈ S)
    {A : ℝ} (hA : 0 ≤ A) (hK : ∀ u ∈ S, ∀ v ∈ S, ‖K u v‖ ≤ A)
    (hK₁₀ : ∀ u ∈ S, ∀ v ∈ S, ‖K₁₀ u v‖ ≤ A) (hK₀₁ : ∀ u ∈ S, ∀ v ∈ S, ‖K₀₁ u v‖ ≤ A)
    (hK₂₀ : ∀ u ∈ S, ∀ v ∈ S, ‖K₂₀ u v‖ ≤ A) (hK₁₁ : ∀ u ∈ S, ∀ v ∈ S, ‖K₁₁ u v‖ ≤ A)
    (hK₀₂ : ∀ u ∈ S, ∀ v ∈ S, ‖K₀₂ u v‖ ≤ A) :
    ‖updateKernelRowColSecondDeriv (fun _ ↦ K) (fun _ ↦ K₁₀) (fun _ ↦ K₀₁) (fun _ ↦ K₂₀)
        (fun _ ↦ K₁₁) (fun _ ↦ K₀₂) x r t‖ ≤ 4 * (n : ℝ) ^ ((n : ℝ) / 2) * A ^ n :=
  norm_updateKernelRowColSecondDeriv_le _ _ _ _ _ _ r t hA
    (fun i hi j hj ↦ hK (x i) (hx i hi) (x j) (hx j hj))
    (fun j hj ↦ hK t ht (x j) (hx j hj)) (fun i hi ↦ hK (x i) (hx i hi) t ht)
    (fun j hj ↦ hK₁₀ t ht (x j) (hx j hj)) (fun i hi ↦ hK₀₁ (x i) (hx i hi) t ht)
    (fun j ↦ hK₂₀ t ht _ (by by_cases h : j = r <;> simp [h, ht, hx]))
    (hK₁₁ t ht t ht) (fun i ↦ hK₀₂ _ (by by_cases h : i = r <;> simp [h, ht, hx]) t ht)

/-! #### Bivariate Kernel `g (x i) (x j) (s i)`: `x`- and `s`-Second-Derivative Bounds -/

/-- Continuity on `S` of `t ↦ det (g (update x r t i) (update x r t j) (s i))`. -/
theorem continuousOn_det_bivarUpdateX {n : ℕ} {g : ℝ → ℝ → ℝ → ℂ} {S T : Set ℝ}
    (hg : ∀ w ∈ T, ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2 w) (S ×ˢ S))
    (r : Fin n) {x s : Fin n → ℝ} (hx : ∀ i ≠ r, x i ∈ S) (hs : ∀ i, s i ∈ T) :
    ContinuousOn (fun t ↦
      (Matrix.of fun i j ↦ g (update x r t i) (update x r t j) (s i)).det) S :=
  continuousOn_det_updateKernel_gen (fun i _ u v ↦ g u v (s i)) (fun i _ ↦ hg (s i) (hs i)) r hx

/-- First `x_r`-derivative of `det(g (x i) (x j) (s i))` on `U ⊆ S`. -/
theorem hasDerivAt_det_bivarUpdateX {n : ℕ} (g g₁₀₀ g₀₁₀ : ℝ → ℝ → ℝ → ℂ) {U S T : Set ℝ}
    (hU : IsOpen U) (hUS : U ⊆ S) (r : Fin n)
    (h₁₀₀ : ∀ u ∈ U, ∀ v ∈ S, ∀ w ∈ T, HasDerivAt (fun z ↦ g z v w) (g₁₀₀ u v w) u)
    (h₀₁₀ : ∀ u ∈ S, ∀ v ∈ U, ∀ w ∈ T, HasDerivAt (fun z ↦ g u z w) (g₀₁₀ u v w) v)
    (hcont₁₀₀ : ∀ w ∈ T, ContinuousOn (fun p : ℝ × ℝ ↦ g₁₀₀ p.1 p.2 w) (U ×ˢ U))
    {x s : Fin n → ℝ} (hx : ∀ i ≠ r, x i ∈ S) (hs : ∀ i, s i ∈ T) {t₀ : ℝ} (ht₀ : t₀ ∈ U) :
    HasDerivAt (fun t ↦ (Matrix.of fun i j ↦ g (update x r t i) (update x r t j) (s i)).det)
      (updateKernelRowColDeriv (fun i u v ↦ g u v (s i))
        (fun i u v ↦ g₁₀₀ u v (s i)) (fun i u v ↦ g₀₁₀ u v (s i)) x r t₀) t₀ :=
  hasDerivAt_det_updateKernelRowCol (fun i u v ↦ g u v (s i)) (fun i u v ↦ g₁₀₀ u v (s i))
    (fun i u v ↦ g₀₁₀ u v (s i)) hU hUS r (fun u hu v hv ↦ h₁₀₀ u hu v hv (s r) (hs r))
    (fun i u hu v hv ↦ h₀₁₀ u hu v hv (s i) (hs i)) (hcont₁₀₀ (s r) (hs r)) hx ht₀

/-- Second `x_r`-derivative of `det(g (x i) (x j) (s i))` on `U ⊆ S`. -/
theorem hasDerivAt_second_det_bivarUpdateX {n : ℕ} (g g₁₀₀ g₀₁₀ g₂₀₀ g₁₁₀ g₀₂₀ : ℝ → ℝ → ℝ → ℂ)
    {U S T : Set ℝ} (hU : IsOpen U) (hUS : U ⊆ S) (r : Fin n)
    (h₁₀₀ : ∀ u ∈ U, ∀ v ∈ S, ∀ w ∈ T, HasDerivAt (fun z ↦ g z v w) (g₁₀₀ u v w) u)
    (h₀₁₀ : ∀ u ∈ S, ∀ v ∈ U, ∀ w ∈ T, HasDerivAt (fun z ↦ g u z w) (g₀₁₀ u v w) v)
    (h₂₀₀ : ∀ u ∈ U, ∀ v ∈ S, ∀ w ∈ T, HasDerivAt (fun z ↦ g₁₀₀ z v w) (g₂₀₀ u v w) u)
    (h₁₁₀_row : ∀ u ∈ U, ∀ v ∈ U, ∀ w ∈ T, HasDerivAt (fun z ↦ g₁₀₀ u z w) (g₁₁₀ u v w) v)
    (h₁₁₀_col : ∀ u ∈ U, ∀ v ∈ U, ∀ w ∈ T, HasDerivAt (fun z ↦ g₀₁₀ z v w) (g₁₁₀ u v w) u)
    (h₀₂₀ : ∀ u ∈ S, ∀ v ∈ U, ∀ w ∈ T, HasDerivAt (fun z ↦ g₀₁₀ u z w) (g₀₂₀ u v w) v)
    (hcont₁₁₀ : ∀ w ∈ T, ContinuousOn (fun p : ℝ × ℝ ↦ g₁₁₀ p.1 p.2 w) (U ×ˢ U))
    {x s : Fin n → ℝ} (hx : ∀ i ≠ r, x i ∈ S) (hs : ∀ i, s i ∈ T) {t₀ : ℝ} (ht₀ : t₀ ∈ U) :
    HasDerivAt (updateKernelRowColDeriv (fun i u v ↦ g u v (s i)) (fun i u v ↦ g₁₀₀ u v (s i))
        (fun i u v ↦ g₀₁₀ u v (s i)) x r)
      (updateKernelRowColSecondDeriv (fun i u v ↦ g u v (s i)) (fun i u v ↦ g₁₀₀ u v (s i))
        (fun i u v ↦ g₀₁₀ u v (s i)) (fun i u v ↦ g₂₀₀ u v (s i)) (fun i u v ↦ g₁₁₀ u v (s i))
        (fun i u v ↦ g₀₂₀ u v (s i)) x r t₀) t₀ :=
  hasDerivAt_updateKernelRowColDeriv (fun i u v ↦ g u v (s i)) (fun i u v ↦ g₁₀₀ u v (s i))
    (fun i u v ↦ g₀₁₀ u v (s i)) (fun i u v ↦ g₂₀₀ u v (s i)) (fun i u v ↦ g₁₁₀ u v (s i))
    (fun i u v ↦ g₀₂₀ u v (s i)) hU hUS r (fun u hu v hv ↦ h₁₀₀ u hu v hv (s r) (hs r))
    (fun i u hu v hv ↦ h₀₁₀ u hu v hv (s i) (hs i)) (fun u hu v hv ↦ h₂₀₀ u hu v hv (s r) (hs r))
    (fun u hu v hv ↦ h₁₁₀_row u hu v hv (s r) (hs r))
    (fun u hu v hv ↦ h₁₁₀_col u hu v hv (s r) (hs r))
    (fun i u hu v hv ↦ h₀₂₀ u hu v hv (s i) (hs i)) (hcont₁₁₀ (s r) (hs r)) hx ht₀

/-- Hadamard second-derivative bound w.r.t. `x_r` for `det(g (x i) (x j) (s i))`. -/
theorem norm_det_bivarUpdateX_secondDeriv_le {n : ℕ}
    (g g₁₀₀ g₀₁₀ g₂₀₀ g₁₁₀ g₀₂₀ : ℝ → ℝ → ℝ → ℂ) {S T : Set ℝ} (r : Fin n)
    {x s : Fin n → ℝ} (hx : ∀ i ≠ r, x i ∈ S) (hs : ∀ i, s i ∈ T) {t : ℝ} (ht : t ∈ S)
    {B : ℝ} (hB : 0 ≤ B) (hg : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ T, ‖g u v w‖ ≤ B)
    (hg₁₀₀ : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ T, ‖g₁₀₀ u v w‖ ≤ B)
    (hg₀₁₀ : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ T, ‖g₀₁₀ u v w‖ ≤ B)
    (hg₂₀₀ : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ T, ‖g₂₀₀ u v w‖ ≤ B)
    (hg₁₁₀ : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ T, ‖g₁₁₀ u v w‖ ≤ B)
    (hg₀₂₀ : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ T, ‖g₀₂₀ u v w‖ ≤ B) :
    ‖updateKernelRowColSecondDeriv (fun i u v ↦ g u v (s i)) (fun i u v ↦ g₁₀₀ u v (s i))
        (fun i u v ↦ g₀₁₀ u v (s i)) (fun i u v ↦ g₂₀₀ u v (s i)) (fun i u v ↦ g₁₁₀ u v (s i))
        (fun i u v ↦ g₀₂₀ u v (s i)) x r t‖ ≤ 4 * (n : ℝ) ^ ((n : ℝ) / 2) * B ^ n :=
  norm_updateKernelRowColSecondDeriv_le _ _ _ _ _ _ r t hB
    (fun i hi j hj ↦ hg (x i) (hx i hi) (x j) (hx j hj) (s i) (hs i))
    (fun j hj ↦ hg t ht (x j) (hx j hj) (s r) (hs r))
    (fun i hi ↦ hg (x i) (hx i hi) t ht (s i) (hs i))
    (fun j hj ↦ hg₁₀₀ t ht (x j) (hx j hj) (s r) (hs r))
    (fun i hi ↦ hg₀₁₀ (x i) (hx i hi) t ht (s i) (hs i))
    (fun j ↦ hg₂₀₀ t ht _ (by by_cases h : j = r <;> simp [h, ht, hx]) (s r) (hs r))
    (hg₁₁₀ t ht t ht (s r) (hs r))
    (fun i ↦ hg₀₂₀ _ (by by_cases h : i = r <;> simp [h, ht, hx]) t ht (s i) (hs i))

/-- Continuity on `T` of `t ↦ det (g (x i) (x j) (update s r t i))`. -/
theorem continuousOn_det_bivarUpdateS {n : ℕ} {g : ℝ → ℝ → ℝ → ℂ} {S T : Set ℝ}
    (hg : ∀ u ∈ S, ∀ v ∈ S, ContinuousOn (fun w ↦ g u v w) T)
    (r : Fin n) {x s : Fin n → ℝ} (hx : ∀ i, x i ∈ S) :
    ContinuousOn (fun t ↦ (Matrix.of fun i j ↦ g (x i) (x j) (update s r t i)).det) T :=
  continuousOn_det_entries fun i j ↦
    if hi : i = r then by rw [hi]; simpa using hg (x r) (hx r) (x j) (hx j)
    else by simpa [hi] using continuousOn_const

/-- Continuity on `T` of the first `s_r`-derivative of `det(g (x i) (x j) (s i))`. -/
theorem continuousOn_det_bivarUpdateS_deriv {n : ℕ} (g g₀₀₁ : ℝ → ℝ → ℝ → ℂ) {S T : Set ℝ}
    (hg₀₀₁ : ∀ u ∈ S, ∀ v ∈ S, ContinuousOn (fun w ↦ g₀₀₁ u v w) T)
    (r : Fin n) {x s : Fin n → ℝ} (hx : ∀ i, x i ∈ S) :
    ContinuousOn (fun t ↦ ((Matrix.of fun i j ↦ g (x i) (x j) (s i)).updateRow r
      (fun j ↦ g₀₀₁ (x r) (x j) t)).det) T :=
  continuousOn_det_entries fun i j ↦
    if hi : i = r then by rw [hi]; simpa using hg₀₀₁ (x r) (hx r) (x j) (hx j)
    else by simpa [hi] using continuousOn_const

/-- First `s_r`-derivative of `det(g (x i) (x j) (s i))`: only row `r` depends on `s_r`. -/
theorem hasDerivAt_det_bivarUpdateS {n : ℕ} (g g₀₀₁ : ℝ → ℝ → ℝ → ℂ) {S U : Set ℝ} (r : Fin n)
    (h₀₀₁ : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ U, HasDerivAt (fun z ↦ g u v z) (g₀₀₁ u v w) w)
    {x s : Fin n → ℝ} (hx : ∀ i, x i ∈ S) {t₀ : ℝ} (ht₀ : t₀ ∈ U) :
    HasDerivAt (fun t ↦ (Matrix.of fun i j ↦ g (x i) (x j) (update s r t i)).det)
      (((Matrix.of fun i j ↦ g (x i) (x j) (s i)).updateRow r
        (fun j ↦ g₀₀₁ (x r) (x j) t₀)).det) t₀ := by
  let M₀ := Matrix.of fun i j ↦ g (x i) (x j) (s i)
  rw [show (fun t ↦ (Matrix.of fun i j ↦ g (x i) (x j) (update s r t i)).det) =
      fun t ↦ (M₀.updateRow r fun j ↦ g (x r) (x j) t).det from funext fun t ↦ congrArg det <|
    by ext i j; by_cases hi : i = r <;> simp [M₀, hi]]
  exact hasDerivAt_det_updateRow M₀ r fun j ↦ h₀₀₁ (x r) (hx r) (x j) (hx j) t₀ ht₀

/-- Second `s_r`-derivative of `det(g (x i) (x j) (s i))` (row `r` only). -/
theorem hasDerivAt_second_det_bivarUpdateS {n : ℕ} (g g₀₀₁ g₀₀₂ : ℝ → ℝ → ℝ → ℂ) {S U : Set ℝ}
    (r : Fin n)
    (h₀₀₂ : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ U, HasDerivAt (fun z ↦ g₀₀₁ u v z) (g₀₀₂ u v w) w)
    {x s : Fin n → ℝ} (hx : ∀ i, x i ∈ S) {t₀ : ℝ} (ht₀ : t₀ ∈ U) :
    HasDerivAt (fun t ↦ ((Matrix.of fun i j ↦ g (x i) (x j) (s i)).updateRow r
        (fun j ↦ g₀₀₁ (x r) (x j) t)).det)
      (((Matrix.of fun i j ↦ g (x i) (x j) (s i)).updateRow r
        (fun j ↦ g₀₀₂ (x r) (x j) t₀)).det) t₀ :=
  hasDerivAt_det_updateRow _ r fun j ↦ h₀₀₂ (x r) (hx r) (x j) (hx j) t₀ ht₀

/-- Hadamard second-derivative bound w.r.t. `s_r` for `det(g (x i) (x j) (s i))`. -/
theorem norm_det_bivarUpdateS_secondDeriv_le {n : ℕ} (g g₀₀₂ : ℝ → ℝ → ℝ → ℂ) {S T : Set ℝ}
    (r : Fin n) {x s : Fin n → ℝ} (hx : ∀ i, x i ∈ S) (hs : ∀ i ≠ r, s i ∈ T)
    {t : ℝ} (ht : t ∈ T) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ T, ‖g u v w‖ ≤ B)
    (hg₀₀₂ : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ T, ‖g₀₀₂ u v w‖ ≤ B) :
    ‖((Matrix.of fun i j ↦ g (x i) (x j) (s i)).updateRow r
        (fun j ↦ g₀₀₂ (x r) (x j) t)).det‖ ≤ (n : ℝ) ^ ((n : ℝ) / 2) * B ^ n :=
  norm_det_le_rpow_of_le hB fun i j ↦
    if hi : i = r then by rw [hi]; simpa using hg₀₀₂ (x r) (hx r) (x j) (hx j) t ht
    else by simpa [hi] using hg (x i) (hx i) (x j) (hx j) (s i) (hs i hi)

/-! ### Sharpness and Base-Case Witnesses -/

/-- Sharpness witness for `Matrix.norm_det_le_rpow_of_le` via the `2 × 2` Hadamard matrix. -/
theorem norm_det_le_rpow_of_le_hadamard_two :
    let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
    (∀ i j, ‖H i j‖ ≤ 1) ∧
      ‖H.det‖ = (2 : ℝ) ^ ((2 : ℝ) / 2) * (1 : ℝ) ^ 2 ∧ ‖H.det‖ = 2 := by
  intro H; have hnorm : ‖H.det‖ = 2 := by
    rw [show H.det = -2 by rw [det_fin_two]; norm_num [H], norm_neg, Complex.norm_ofNat]
  exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [H], by rw [hnorm]; norm_num, hnorm⟩

/-- Explicit `2 × 2` verification of `Matrix.det_one_add_smul_eq_sum_range`. -/
theorem det_one_add_smul_fin_two {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) (z : R) :
    (1 + z • M).det = 1 + z * (M 0 0 + M 1 1) + z ^ 2 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
  rw [det_fin_two]; simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  norm_num; ring

end Matrix
