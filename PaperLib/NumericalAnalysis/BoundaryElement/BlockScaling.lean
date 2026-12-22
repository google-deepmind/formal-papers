module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Matrix.Block

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Tactic.FinCases

/-!
# Low-Frequency Asymptotic Block-Scaling Calculus

Tropical min-plus calculus for $\mathcal{O}(\omega^{p_{ij}})$ asymptotic block bounds as
$\omega \to 0^+$ on $3 \times 3$ block matrices over $\mathbb{C}$ equipped with the $\ell^2$
operator norm.

## Main declarations

* `BoundaryElement.l2OpNorm`, `BoundaryElement.l2OpNorm_mul_le`,
  `BoundaryElement.l2OpNorm_mulVec_le`, `BoundaryElement.norm_entry_le_l2OpNorm`.
* `BoundaryElement.block300`..`BoundaryElement.block322`, `BoundaryElement.block3Norm`,
  `BoundaryElement.block3Norm_def`, `BoundaryElement.blockDiag3`.
* `BoundaryElement.block3Norm_mul_le`, `BoundaryElement.block3Norm_blockDiag3_mul`,
  `BoundaryElement.block3Norm_mul_blockDiag3`, `BoundaryElement.block3Norm_blockDiag3_of_ne`,
  `BoundaryElement.block3Norm_blockDiag3_diag_le`.
* `BoundaryElement.tropicalMul3`, `BoundaryElement.HasBlockScaling3`,
  `BoundaryElement.HasBlockScaling3.mono`, `BoundaryElement.HasBlockScaling3.const`,
  `BoundaryElement.HasBlockScaling3.zero`, `BoundaryElement.HasBlockScaling3.add`,
  `BoundaryElement.HasBlockScaling3.sub`, `BoundaryElement.HasBlockScaling3.neg`,
  `BoundaryElement.HasBlockScaling3.smul`, `BoundaryElement.HasBlockScaling3.smul_zpow`,
  `BoundaryElement.HasBlockScaling3.mul`,
  `BoundaryElement.HasBlockScaling3.const_blockLowerTri_mul`,
  `BoundaryElement.HasBlockScaling3.const_blockAntiLowerTri_mul`,
  `BoundaryElement.HasBlockScaling3.blockDiag3_mul`,
  `BoundaryElement.HasBlockScaling3.mul_blockDiag3`,
  `BoundaryElement.HasBlockScaling3.blockDiag3`,
  `BoundaryElement.HasBlockScaling3.tendsto_zero_of_pos`,
  `BoundaryElement.HasBlockScaling3.tendsto_of_pos`.

## References

* Chien V. Le, Kristof Cools, *Suppressing Low-Frequency Cancellation Errors in Far-Field
  Computation with the MFIE, Müller, and Multitrace Müller Integral Equations*, arXiv:2608.08314
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Asymptotics
open scoped Matrix

namespace BoundaryElement

/-! ### Private low-frequency power asymptotics helpers -/

private lemma eventually_mem_Ioo_zero_one :
    ∀ᶠ ω : ℝ in nhdsWithin 0 (Set.Ioi 0), ω ∈ Set.Ioo 0 1 := by
  have h1 : ∀ᶠ ω : ℝ in nhdsWithin 0 (Set.Ioi 0), ω < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  have h0 : ∀ᶠ ω : ℝ in nhdsWithin 0 (Set.Ioi 0), (0 : ℝ) < ω := self_mem_nhdsWithin
  filter_upwards [h0, h1] with ω hω0 hω1
  exact ⟨hω0, hω1⟩

private lemma isBigO_zpow_of_le {p q : ℤ} (h : q ≤ p) :
    (fun ω : ℝ ↦ ω ^ p) =O[nhdsWithin 0 (Set.Ioi 0)] (fun ω : ℝ ↦ ω ^ q) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [eventually_mem_Ioo_zero_one] with ω ⟨h0, h1⟩
  rw [one_mul, Real.norm_of_nonneg (zpow_nonneg h0.le p),
    Real.norm_of_nonneg (zpow_nonneg h0.le q)]
  exact zpow_le_zpow_right_of_le_one₀ h0 h1.le h

private lemma isBigO_zpow_add {f g : ℝ → ℝ} {a b : ℤ}
    (hf : f =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ a)
    (hg : g =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ b) :
    (fun ω ↦ f ω + g ω) =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ min a b :=
  (hf.trans (isBigO_zpow_of_le (min_le_left a b))).add
    (hg.trans (isBigO_zpow_of_le (min_le_right a b)))

private lemma isBigO_zpow_mul {E : Type*} [SeminormedAddCommGroup E]
    {f : ℝ → E} {g : ℝ → ℝ} {a b : ℤ}
    (hf : f =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ a)
    (hg : g =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ b) :
    (fun ω ↦ ‖f ω‖ * g ω) =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ (a + b) := by
  refine (hf.norm_left.mul hg).trans_eventuallyEq ?_
  filter_upwards [self_mem_nhdsWithin] with ω (hω : (0 : ℝ) < ω)
  exact (zpow_add₀ hω.ne' a b).symm

private lemma isBigO_nonneg_of_le {f g : ℝ → ℝ} {p : ℤ}
    (h0 : ∀ ω, 0 ≤ f ω) (hle : ∀ ω, f ω ≤ g ω)
    (hg : g =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ p) :
    f =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ p :=
  (Asymptotics.IsBigO.of_bound 1 <| Filter.Eventually.of_forall fun ω ↦ by
    rw [one_mul, Real.norm_of_nonneg (h0 ω), Real.norm_of_nonneg ((h0 ω).trans (hle ω))]
    exact hle ω).trans hg

private lemma tendsto_zpow_zero_of_pos {p : ℤ} (hp : 1 ≤ p) :
    Tendsto (fun ω : ℝ ↦ ω ^ p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hp0 : 0 ≤ p := by omega
  have hne : p.toNat ≠ 0 := by omega
  have hpow : Tendsto (fun ω : ℝ ↦ ω ^ p.toNat) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 : Tendsto (fun ω : ℝ ↦ ω ^ p.toNat) (nhds 0) (nhds ((0 : ℝ) ^ p.toNat)) :=
      (continuous_pow p.toNat).continuousAt.tendsto
    rw [zero_pow hne] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine hpow.congr fun ω ↦ ?_
  rw [← zpow_natCast, Int.toNat_of_nonneg hp0]

private lemma tendsto_zero_of_isBigO_zpow {f : ℝ → ℝ} {p : ℤ}
    (hf : f =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ p) (hp : 1 ≤ p) :
    Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  hf.trans_tendsto (tendsto_zpow_zero_of_pos hp)

private lemma tendsto_matrix_iff {ι m n R : Type*} [TopologicalSpace R]
    {l : Filter ι} {f : ι → Matrix m n R} {M : Matrix m n R} :
    Tendsto f l (nhds M) ↔ ∀ i j, Tendsto (fun k ↦ f k i j) l (nhds (M i j)) :=
  tendsto_pi_nhds.trans (forall_congr' fun _ ↦ tendsto_pi_nhds)

/-! ### Matrix $\ell^2$ operator norm -/

section L2OpNorm

/-- The $\ell^2$ operator norm $\|A\|_2$ of a complex matrix $A \in \mathbb{C}^{m \times n}$,
induced by the identification with continuous linear maps
$\mathrm{EuclideanSpace}\;\mathbb{C}\;n \to_L \mathrm{EuclideanSpace}\;\mathbb{C}\;m$. -/
noncomputable def l2OpNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  @Norm.norm (Matrix m n ℂ)
    (@Matrix.instL2OpNormedAddCommGroup ℂ m n _ _ _ (Classical.decEq n)).toNorm A

theorem l2OpNorm_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    l2OpNorm A = @Norm.norm (Matrix m n ℂ)
      (@Matrix.instL2OpNormedAddCommGroup ℂ m n _ _ _ (Classical.decEq n)).toNorm A := by rfl

/-- Agreement between `l2OpNorm` and the scoped `Matrix.Norms.L2Operator` norm instance. -/
theorem l2OpNorm_eq_norm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) :
    l2OpNorm A = @Norm.norm (Matrix m n ℂ)
      (@Matrix.instL2OpNormedAddCommGroup ℂ m n _ _ _ ‹DecidableEq n›).toNorm A := by
  rw [l2OpNorm_def, Subsingleton.elim (Classical.decEq n) ‹DecidableEq n›]

/-- Nonnegativity of `l2OpNorm`. -/
theorem l2OpNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ l2OpNorm A := by
  classical open Matrix.Norms.L2Operator in rw [l2OpNorm_eq_norm]; exact norm_nonneg A

@[simp, grind =]
theorem l2OpNorm_zero {m n : Type*} [Fintype m] [Fintype n] :
    l2OpNorm (0 : Matrix m n ℂ) = 0 := by
  classical open Matrix.Norms.L2Operator in rw [l2OpNorm_eq_norm, norm_zero]

@[simp, grind =]
theorem l2OpNorm_neg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    l2OpNorm (-A) = l2OpNorm A := by
  classical open Matrix.Norms.L2Operator in rw [l2OpNorm_eq_norm, l2OpNorm_eq_norm, norm_neg]

/-- Triangle inequality for `l2OpNorm`. -/
theorem l2OpNorm_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    l2OpNorm (A + B) ≤ l2OpNorm A + l2OpNorm B := by
  classical
  open Matrix.Norms.L2Operator in
  rw [l2OpNorm_eq_norm, l2OpNorm_eq_norm, l2OpNorm_eq_norm]; exact norm_add_le A B

/-- Difference triangle inequality for `l2OpNorm`. -/
theorem l2OpNorm_sub_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    l2OpNorm (A - B) ≤ l2OpNorm A + l2OpNorm B := by
  classical
  open Matrix.Norms.L2Operator in
  rw [l2OpNorm_eq_norm, l2OpNorm_eq_norm, l2OpNorm_eq_norm]; exact norm_sub_le A B

@[simp, grind =]
theorem l2OpNorm_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℂ) (A : Matrix m n ℂ) :
    l2OpNorm (c • A) = ‖c‖ * l2OpNorm A := by
  classical open Matrix.Norms.L2Operator in rw [l2OpNorm_eq_norm, l2OpNorm_eq_norm, norm_smul]

/-- Submultiplicativity of `l2OpNorm` for matrix multiplication. -/
theorem l2OpNorm_mul_le {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]
    (A : Matrix m n ℂ) (B : Matrix n l ℂ) :
    l2OpNorm (A * B) ≤ l2OpNorm A * l2OpNorm B := by
  classical
  open Matrix.Norms.L2Operator in
  rw [l2OpNorm_eq_norm, l2OpNorm_eq_norm, l2OpNorm_eq_norm]; exact Matrix.l2_opNorm_mul A B

/-- Operator-norm bound for matrix-vector multiplication on $\ell^2$. -/
theorem l2OpNorm_mulVec_le {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (v : n → ℂ) :
    ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ l2OpNorm A * ‖WithLp.toLp 2 v‖ := by
  classical
  open Matrix.Norms.L2Operator in
  rw [l2OpNorm_eq_norm]; exact Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 v)

/-- Every entry of a complex matrix is bounded in modulus by its $\ell^2$ operator norm. -/
theorem norm_entry_le_l2OpNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (i : m) (j : n) :
    ‖A i j‖ ≤ l2OpNorm A := by
  classical
  have hmul : (A *ᵥ Pi.single j (1 : ℂ)) i = A i j := by
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
  have h1 : ‖A i j‖ ≤ ‖WithLp.toLp 2 (A *ᵥ Pi.single j (1 : ℂ))‖ := by
    rw [← hmul]; exact PiLp.norm_apply_le (WithLp.toLp 2 (A *ᵥ Pi.single j (1 : ℂ))) i
  have h2 : ‖WithLp.toLp 2 (Pi.single j (1 : ℂ) : n → ℂ)‖ = 1 := by
    rw [PiLp.toLp_single, PiLp.norm_single, norm_one]
  calc ‖A i j‖
      ≤ ‖WithLp.toLp 2 (A *ᵥ Pi.single j (1 : ℂ))‖ := h1
    _ ≤ l2OpNorm A * ‖WithLp.toLp 2 (Pi.single j (1 : ℂ) : n → ℂ)‖ := l2OpNorm_mulVec_le A _
    _ = l2OpNorm A := by rw [h2, mul_one]

private lemma l2OpNorm_one_le {n : Type*} [Fintype n] [DecidableEq n] :
    l2OpNorm (1 : Matrix n n ℂ) ≤ 1 := by
  open Matrix.Norms.L2Operator in
  rw [l2OpNorm_eq_norm, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp

private lemma tendsto_entry_zero {m n : Type*} [Fintype m] [Fintype n]
    {B : ℝ → Matrix m n ℂ} {p : ℤ}
    (hB : (fun ω ↦ l2OpNorm (B ω)) =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ p)
    (hp : 1 ≤ p) (i : m) (j : n) :
    Tendsto (fun ω ↦ ‖B ω i j‖) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  squeeze_zero (fun _ ↦ norm_nonneg _) (fun ω ↦ norm_entry_le_l2OpNorm (B ω) i j)
    (tendsto_zero_of_isBigO_zpow hB hp)

end L2OpNorm

/-! ### $3 \times 3$ block extraction, norms, and diagonal rescalings -/

section Block3Defs

variable {α₁ α₂ α₃ β₁ β₂ β₃ : Type*}

/-- The $(0, 0)$ block of a $3 \times 3$ block matrix. -/
def block300 (A : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) : Matrix α₁ β₁ ℂ :=
  A.submatrix Sum.inl Sum.inl

/-- The $(0, 1)$ block of a $3 \times 3$ block matrix. -/
def block301 (A : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) : Matrix α₁ β₂ ℂ :=
  A.submatrix Sum.inl (Sum.inr ∘ Sum.inl)

/-- The $(0, 2)$ block of a $3 \times 3$ block matrix. -/
def block302 (A : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) : Matrix α₁ β₃ ℂ :=
  A.submatrix Sum.inl (Sum.inr ∘ Sum.inr)

/-- The $(1, 0)$ block of a $3 \times 3$ block matrix. -/
def block310 (A : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) : Matrix α₂ β₁ ℂ :=
  A.submatrix (Sum.inr ∘ Sum.inl) Sum.inl

/-- The $(1, 1)$ block of a $3 \times 3$ block matrix. -/
def block311 (A : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) : Matrix α₂ β₂ ℂ :=
  A.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl)

/-- The $(1, 2)$ block of a $3 \times 3$ block matrix. -/
def block312 (A : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) : Matrix α₂ β₃ ℂ :=
  A.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr)

/-- The $(2, 0)$ block of a $3 \times 3$ block matrix. -/
def block320 (A : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) : Matrix α₃ β₁ ℂ :=
  A.submatrix (Sum.inr ∘ Sum.inr) Sum.inl

/-- The $(2, 1)$ block of a $3 \times 3$ block matrix. -/
def block321 (A : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) : Matrix α₃ β₂ ℂ :=
  A.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inl)

/-- The $(2, 2)$ block of a $3 \times 3$ block matrix. -/
def block322 (A : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) : Matrix α₃ β₃ ℂ :=
  A.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inr)

@[simp, grind =]
theorem block300_apply (A : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) (i : α₁) (j : β₁) :
    block300 A i j = A (Sum.inl i) (Sum.inl j) := by rfl

@[simp, grind =]
theorem block301_apply (A : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) (i : α₁) (j : β₂) :
    block301 A i j = A (Sum.inl i) (Sum.inr (Sum.inl j)) := by rfl

@[simp, grind =]
theorem block302_apply (A : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) (i : α₁) (j : β₃) :
    block302 A i j = A (Sum.inl i) (Sum.inr (Sum.inr j)) := by rfl

@[simp, grind =]
theorem block310_apply (A : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) (i : α₂) (j : β₁) :
    block310 A i j = A (Sum.inr (Sum.inl i)) (Sum.inl j) := by rfl

@[simp, grind =]
theorem block311_apply (A : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) (i : α₂) (j : β₂) :
    block311 A i j = A (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) := by rfl

@[simp, grind =]
theorem block312_apply (A : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) (i : α₂) (j : β₃) :
    block312 A i j = A (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) := by rfl

@[simp, grind =]
theorem block320_apply (A : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) (i : α₃) (j : β₁) :
    block320 A i j = A (Sum.inr (Sum.inr i)) (Sum.inl j) := by rfl

@[simp, grind =]
theorem block321_apply (A : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) (i : α₃) (j : β₂) :
    block321 A i j = A (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j)) := by rfl

@[simp, grind =]
theorem block322_apply (A : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) (i : α₃) (j : β₃) :
    block322 A i j = A (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)) := by rfl

/-- The $\ell^2$ operator norm of the $(i, j)$ block of a $3 \times 3$ block matrix. -/
noncomputable def block3Norm
    [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype β₁] [Fintype β₂] [Fintype β₃]
    (A : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) (i j : Fin 3) : ℝ :=
  match i, j with
  | 0, 0 => l2OpNorm (block300 A) | 0, 1 => l2OpNorm (block301 A) | 0, 2 => l2OpNorm (block302 A)
  | 1, 0 => l2OpNorm (block310 A) | 1, 1 => l2OpNorm (block311 A) | 1, 2 => l2OpNorm (block312 A)
  | 2, 0 => l2OpNorm (block320 A) | 2, 1 => l2OpNorm (block321 A) | 2, 2 => l2OpNorm (block322 A)

/-- Definitional expansion of `BoundaryElement.block3Norm`. -/
theorem block3Norm_def
    [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype β₁] [Fintype β₂] [Fintype β₃]
    (A : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) (i j : Fin 3) :
    block3Norm A i j = match i, j with
      | 0, 0 => l2OpNorm (block300 A) | 0, 1 => l2OpNorm (block301 A)
      | 0, 2 => l2OpNorm (block302 A) | 1, 0 => l2OpNorm (block310 A)
      | 1, 1 => l2OpNorm (block311 A) | 1, 2 => l2OpNorm (block312 A)
      | 2, 0 => l2OpNorm (block320 A) | 2, 1 => l2OpNorm (block321 A)
      | 2, 2 => l2OpNorm (block322 A) := by rfl

/-- The $3 \times 3$ scalar block-diagonal matrix $\mathrm{diag}(s_0 I, s_1 I, s_2 I)$. -/
def blockDiag3 [DecidableEq α₁] [DecidableEq α₂] [DecidableEq α₃]
    (s₀ s₁ s₂ : ℂ) : Matrix (α₁ ⊕ α₂ ⊕ α₃) (α₁ ⊕ α₂ ⊕ α₃) ℂ :=
  Matrix.fromBlocks (s₀ • (1 : Matrix α₁ α₁ ℂ)) 0 0
    (Matrix.fromBlocks (s₁ • (1 : Matrix α₂ α₂ ℂ)) 0 0 (s₂ • (1 : Matrix α₃ α₃ ℂ)))

theorem blockDiag3_def [DecidableEq α₁] [DecidableEq α₂] [DecidableEq α₃] (s₀ s₁ s₂ : ℂ) :
    blockDiag3 (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) s₀ s₁ s₂ =
      Matrix.fromBlocks (s₀ • (1 : Matrix α₁ α₁ ℂ)) 0 0
        (Matrix.fromBlocks (s₁ • (1 : Matrix α₂ α₂ ℂ)) 0 0 (s₂ • (1 : Matrix α₃ α₃ ℂ))) := by
  rfl

private lemma submatrix_mul_sum3
    {α β γ₁ γ₂ γ₃ μ ν : Type*} [Fintype γ₁] [Fintype γ₂] [Fintype γ₃]
    (A : Matrix μ (γ₁ ⊕ γ₂ ⊕ γ₃) ℂ) (B : Matrix (γ₁ ⊕ γ₂ ⊕ γ₃) ν ℂ)
    (r : α → μ) (c : β → ν) :
    (A * B).submatrix r c =
      A.submatrix r Sum.inl * B.submatrix Sum.inl c +
      A.submatrix r (Sum.inr ∘ Sum.inl) * B.submatrix (Sum.inr ∘ Sum.inl) c +
      A.submatrix r (Sum.inr ∘ Sum.inr) * B.submatrix (Sum.inr ∘ Sum.inr) c := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.add_apply,
    Fintype.sum_sum_type, Function.comp_apply, add_assoc]

private lemma blockDiag3_mul_apply_inl [Fintype α₁] [Fintype α₂] [Fintype α₃]
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq α₃]
    (s₀ s₁ s₂ : ℂ) (A : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ)
    (i : α₁) (j : β₁ ⊕ β₂ ⊕ β₃) :
    (blockDiag3 (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) s₀ s₁ s₂ * A) (Sum.inl i) j =
      s₀ * A (Sum.inl i) j := by
  simp [blockDiag3, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

private lemma blockDiag3_mul_apply_inr_inl [Fintype α₁] [Fintype α₂] [Fintype α₃]
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq α₃]
    (s₀ s₁ s₂ : ℂ) (A : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ)
    (i : α₂) (j : β₁ ⊕ β₂ ⊕ β₃) :
    (blockDiag3 (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) s₀ s₁ s₂ * A) (Sum.inr (Sum.inl i)) j =
      s₁ * A (Sum.inr (Sum.inl i)) j := by
  simp [blockDiag3, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

private lemma blockDiag3_mul_apply_inr_inr [Fintype α₁] [Fintype α₂] [Fintype α₃]
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq α₃]
    (s₀ s₁ s₂ : ℂ) (A : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ)
    (i : α₃) (j : β₁ ⊕ β₂ ⊕ β₃) :
    (blockDiag3 (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) s₀ s₁ s₂ * A) (Sum.inr (Sum.inr i)) j =
      s₂ * A (Sum.inr (Sum.inr i)) j := by
  simp [blockDiag3, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

private lemma mul_blockDiag3_apply_inl [Fintype β₁] [Fintype β₂] [Fintype β₃]
    [DecidableEq β₁] [DecidableEq β₂] [DecidableEq β₃]
    (A : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) (t₀ t₁ t₂ : ℂ)
    (i : α₁ ⊕ α₂ ⊕ α₃) (j : β₁) :
    (A * blockDiag3 (α₁ := β₁) (α₂ := β₂) (α₃ := β₃) t₀ t₁ t₂) i (Sum.inl j) =
      t₀ * A i (Sum.inl j) := by
  simp [blockDiag3, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, mul_comm]

private lemma mul_blockDiag3_apply_inr_inl [Fintype β₁] [Fintype β₂] [Fintype β₃]
    [DecidableEq β₁] [DecidableEq β₂] [DecidableEq β₃]
    (A : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) (t₀ t₁ t₂ : ℂ)
    (i : α₁ ⊕ α₂ ⊕ α₃) (j : β₂) :
    (A * blockDiag3 (α₁ := β₁) (α₂ := β₂) (α₃ := β₃) t₀ t₁ t₂) i (Sum.inr (Sum.inl j)) =
      t₁ * A i (Sum.inr (Sum.inl j)) := by
  simp [blockDiag3, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, mul_comm]

private lemma mul_blockDiag3_apply_inr_inr [Fintype β₁] [Fintype β₂] [Fintype β₃]
    [DecidableEq β₁] [DecidableEq β₂] [DecidableEq β₃]
    (A : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) (t₀ t₁ t₂ : ℂ)
    (i : α₁ ⊕ α₂ ⊕ α₃) (j : β₃) :
    (A * blockDiag3 (α₁ := β₁) (α₂ := β₂) (α₃ := β₃) t₀ t₁ t₂) i (Sum.inr (Sum.inr j)) =
      t₂ * A i (Sum.inr (Sum.inr j)) := by
  simp [blockDiag3, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, mul_comm]

private lemma l2OpNorm_submatrix_mul_le {α β γ₁ γ₂ γ₃ : Type*}
    [Fintype α] [Fintype β] [Fintype γ₁] [Fintype γ₂] [Fintype γ₃]
    (A : Matrix (α₁ ⊕ α₂ ⊕ α₃) (γ₁ ⊕ γ₂ ⊕ γ₃) ℂ)
    (B : Matrix (γ₁ ⊕ γ₂ ⊕ γ₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ)
    (r : α → α₁ ⊕ α₂ ⊕ α₃) (c : β → β₁ ⊕ β₂ ⊕ β₃) :
    l2OpNorm ((A * B).submatrix r c) ≤
      l2OpNorm (A.submatrix r Sum.inl) * l2OpNorm (B.submatrix Sum.inl c) +
      l2OpNorm (A.submatrix r (Sum.inr ∘ Sum.inl)) *
        l2OpNorm (B.submatrix (Sum.inr ∘ Sum.inl) c) +
      l2OpNorm (A.submatrix r (Sum.inr ∘ Sum.inr)) *
        l2OpNorm (B.submatrix (Sum.inr ∘ Sum.inr) c) := by
  rw [submatrix_mul_sum3]
  have h12 : l2OpNorm (A.submatrix r Sum.inl * B.submatrix Sum.inl c +
      A.submatrix r (Sum.inr ∘ Sum.inl) * B.submatrix (Sum.inr ∘ Sum.inl) c) ≤
      l2OpNorm (A.submatrix r Sum.inl) * l2OpNorm (B.submatrix Sum.inl c) +
      l2OpNorm (A.submatrix r (Sum.inr ∘ Sum.inl)) *
        l2OpNorm (B.submatrix (Sum.inr ∘ Sum.inl) c) :=
    (l2OpNorm_add_le _ _).trans (add_le_add (l2OpNorm_mul_le _ _) (l2OpNorm_mul_le _ _))
  exact (l2OpNorm_add_le _ _).trans (add_le_add h12 (l2OpNorm_mul_le _ _))

section Block3NormLemmas

variable [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype β₁] [Fintype β₂] [Fintype β₃]

/-- Nonnegativity of `block3Norm`. -/
theorem block3Norm_nonneg (A : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) (i j : Fin 3) :
    0 ≤ block3Norm A i j := by fin_cases i <;> fin_cases j <;> exact l2OpNorm_nonneg _

@[simp, grind =]
theorem block3Norm_zero (i j : Fin 3) :
    block3Norm (0 : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) i j = 0 := by
  fin_cases i <;> fin_cases j <;> exact l2OpNorm_zero

@[simp, grind =]
theorem block3Norm_neg (A : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) (i j : Fin 3) :
    block3Norm (-A) i j = block3Norm A i j := by
  fin_cases i <;> fin_cases j <;> exact l2OpNorm_neg _

/-- Triangle inequality for `block3Norm`. -/
theorem block3Norm_add_le (A B : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) (i j : Fin 3) :
    block3Norm (A + B) i j ≤ block3Norm A i j + block3Norm B i j := by
  fin_cases i <;> fin_cases j <;> exact l2OpNorm_add_le _ _

/-- Difference triangle inequality for `block3Norm`. -/
theorem block3Norm_sub_le (A B : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) (i j : Fin 3) :
    block3Norm (A - B) i j ≤ block3Norm A i j + block3Norm B i j := by
  fin_cases i <;> fin_cases j <;> exact l2OpNorm_sub_le _ _

@[simp, grind =]
theorem block3Norm_smul (c : ℂ) (A : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) (i j : Fin 3) :
    block3Norm (c • A) i j = ‖c‖ * block3Norm A i j := by
  fin_cases i <;> fin_cases j <;> exact l2OpNorm_smul c _

/-- Blockwise submultiplicativity bound for $3 \times 3$ matrix multiplication. -/
theorem block3Norm_mul_le {γ₁ γ₂ γ₃ : Type*} [Fintype γ₁] [Fintype γ₂] [Fintype γ₃]
    (A : Matrix (α₁ ⊕ α₂ ⊕ α₃) (γ₁ ⊕ γ₂ ⊕ γ₃) ℂ)
    (B : Matrix (γ₁ ⊕ γ₂ ⊕ γ₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) (i j : Fin 3) :
    block3Norm (A * B) i j ≤
      block3Norm A i 0 * block3Norm B 0 j + block3Norm A i 1 * block3Norm B 1 j +
      block3Norm A i 2 * block3Norm B 2 j := by
  fin_cases i <;> fin_cases j <;> exact l2OpNorm_submatrix_mul_le A B _ _

/-- Exact block norm under left multiplication by `blockDiag3`. -/
theorem block3Norm_blockDiag3_mul [DecidableEq α₁] [DecidableEq α₂] [DecidableEq α₃]
    (s : Fin 3 → ℂ) (A : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) (i j : Fin 3) :
    block3Norm (blockDiag3 (s 0) (s 1) (s 2) * A) i j = ‖s i‖ * block3Norm A i j := by
  fin_cases i <;> fin_cases j <;>
  · simp only [block3Norm, ← l2OpNorm_smul]; congr 1; ext r c
    first
      | exact blockDiag3_mul_apply_inl _ _ _ A r _
      | exact blockDiag3_mul_apply_inr_inl _ _ _ A r _
      | exact blockDiag3_mul_apply_inr_inr _ _ _ A r _

/-- Exact block norm under right multiplication by `blockDiag3`. -/
theorem block3Norm_mul_blockDiag3 [DecidableEq β₁] [DecidableEq β₂] [DecidableEq β₃]
    (A : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) (t : Fin 3 → ℂ) (i j : Fin 3) :
    block3Norm (A * blockDiag3 (t 0) (t 1) (t 2)) i j = ‖t j‖ * block3Norm A i j := by
  fin_cases j <;> fin_cases i <;>
  · simp only [block3Norm, ← l2OpNorm_smul]; congr 1; ext r c
    first
      | exact mul_blockDiag3_apply_inl A _ _ _ _ c
      | exact mul_blockDiag3_apply_inr_inl A _ _ _ _ c
      | exact mul_blockDiag3_apply_inr_inr A _ _ _ _ c

/-- Off-diagonal blocks of `blockDiag3` have zero $\ell^2$ operator norm. -/
theorem block3Norm_blockDiag3_of_ne [DecidableEq α₁] [DecidableEq α₂] [DecidableEq α₃]
    (s₀ s₁ s₂ : ℂ) {i j : Fin 3} (hij : i ≠ j) :
    block3Norm (blockDiag3 (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) s₀ s₁ s₂) i j = 0 := by
  fin_cases i <;> fin_cases j <;>
  · first
      | exact absurd rfl hij
      | (simp only [block3Norm]; refine Eq.trans (congrArg l2OpNorm ?_) l2OpNorm_zero
         ext r c; simp [blockDiag3])

/-- Diagonal blocks of `blockDiag3` satisfy `block3Norm (blockDiag3 ...) i i ≤ ‖s i‖`. -/
theorem block3Norm_blockDiag3_diag_le [DecidableEq α₁] [DecidableEq α₂] [DecidableEq α₃]
    (s : Fin 3 → ℂ) (i : Fin 3) :
    block3Norm (blockDiag3 (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) (s 0) (s 1) (s 2)) i i ≤ ‖s i‖ := by
  fin_cases i
  · have h : block300 (blockDiag3 (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) (s 0) (s 1) (s 2)) =
        s 0 • (1 : Matrix α₁ α₁ ℂ) := by ext r c; simp [blockDiag3]
    simp only [block3Norm, h, l2OpNorm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) l2OpNorm_one_le
  · have h : block311 (blockDiag3 (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) (s 0) (s 1) (s 2)) =
        s 1 • (1 : Matrix α₂ α₂ ℂ) := by ext r c; simp [blockDiag3]
    simp only [block3Norm, h, l2OpNorm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) l2OpNorm_one_le
  · have h : block322 (blockDiag3 (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) (s 0) (s 1) (s 2)) =
        s 2 • (1 : Matrix α₃ α₃ ℂ) := by ext r c; simp [blockDiag3]
    simp only [block3Norm, h, l2OpNorm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) l2OpNorm_one_le

end Block3NormLemmas

end Block3Defs

/-! ### Tropical min-plus calculus for $3 \times 3$ block matrices -/

section HasBlockScaling3

variable {α₁ α₂ α₃ β₁ β₂ β₃ : Type*}

/-- Tropical min-plus product of two $3 \times 3$ integer exponent matrices:
$(p \odot q)(i, j) = \min_{k \in \{0, 1, 2\}} (p(i, k) + q(k, j))$. -/
def tropicalMul3 (p q : Fin 3 → Fin 3 → ℤ) (i j : Fin 3) : ℤ :=
  min (p i 0 + q 0 j) (min (p i 1 + q 1 j) (p i 2 + q 2 j))

theorem tropicalMul3_def (p q : Fin 3 → Fin 3 → ℤ) (i j : Fin 3) :
    tropicalMul3 p q i j = min (p i 0 + q 0 j) (min (p i 1 + q 1 j) (p i 2 + q 2 j)) := by rfl

@[simp, grind =]
theorem tropicalMul3_apply (p q : Fin 3 → Fin 3 → ℤ) (i j : Fin 3) :
    tropicalMul3 p q i j = min (p i 0 + q 0 j) (min (p i 1 + q 1 j) (p i 2 + q 2 j)) := by rfl

variable [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype β₁] [Fintype β₂] [Fintype β₃]

/-- Low-frequency asymptotic $3 \times 3$ block scaling bound:
every $(i, j)$ block of $A(\omega)$ satisfies $\|A_{ij}(\omega)\|_2 = \mathcal{O}(\omega^{p(i, j)})$
as $\omega \to 0^+$. -/
def HasBlockScaling3
    (A : ℝ → Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) (p : Fin 3 → Fin 3 → ℤ) : Prop :=
  ∀ i j : Fin 3, (fun ω ↦ block3Norm (A ω) i j) =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ p i j

theorem hasBlockScaling3_def
    (A : ℝ → Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) (p : Fin 3 → Fin 3 → ℤ) :
    HasBlockScaling3 A p ↔
      ∀ i j : Fin 3,
        (fun ω ↦ block3Norm (A ω) i j) =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ p i j := by rfl

@[simp, grind =]
theorem hasBlockScaling3_iff
    (A : ℝ → Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) (p : Fin 3 → Fin 3 → ℤ) :
    HasBlockScaling3 A p ↔
      ∀ i j : Fin 3,
        (fun ω ↦ block3Norm (A ω) i j) =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ p i j := by rfl

/-- Downward monotonicity of `HasBlockScaling3` in the exponent matrix: if $q(i, j) \le p(i, j)$
for all $i, j$, then $A(\omega) = \mathcal{O}(\omega^p)$ implies
$A(\omega) = \mathcal{O}(\omega^q)$. -/
theorem HasBlockScaling3.mono
    {A : ℝ → Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ} {p q : Fin 3 → Fin 3 → ℤ}
    (hA : HasBlockScaling3 A p) (hqp : ∀ i j, q i j ≤ p i j) :
    HasBlockScaling3 A q :=
  fun i j ↦ (hA i j).trans (isBigO_zpow_of_le (hqp i j))

/-- Every $\omega$-independent $3 \times 3$ block matrix has exponent $0$ in every block. -/
theorem HasBlockScaling3.const (A₀ : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) :
    HasBlockScaling3 (fun _ ↦ A₀) (fun _ _ ↦ 0) := by
  intro i j; rw [Asymptotics.isBigO_iff]
  refine ⟨block3Norm A₀ i j, Filter.Eventually.of_forall fun _ ↦ ?_⟩
  simp [Real.norm_of_nonneg (block3Norm_nonneg A₀ i j)]

/-- The zero $3 \times 3$ block matrix satisfies `HasBlockScaling3` for any exponent matrix. -/
theorem HasBlockScaling3.zero (p : Fin 3 → Fin 3 → ℤ) :
    HasBlockScaling3 (fun _ ↦ (0 : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ)) p := fun i j ↦ by
  simpa [block3Norm_zero] using
    (Asymptotics.isBigO_zero (fun ω : ℝ ↦ ω ^ p i j) (nhdsWithin 0 (Set.Ioi 0)))

/-- Addition law for `HasBlockScaling3`: $(A + B)(\omega) = \mathcal{O}(\omega^{\min(p, q)})$. -/
theorem HasBlockScaling3.add
    {A B : ℝ → Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ} {p q : Fin 3 → Fin 3 → ℤ}
    (hA : HasBlockScaling3 A p) (hB : HasBlockScaling3 B q) :
    HasBlockScaling3 (fun ω ↦ A ω + B ω) (fun i j ↦ min (p i j) (q i j)) := fun i j ↦
  isBigO_nonneg_of_le (fun _ ↦ block3Norm_nonneg _ i j)
    (fun ω ↦ block3Norm_add_le (A ω) (B ω) i j) (isBigO_zpow_add (hA i j) (hB i j))

/-- Subtraction law for `HasBlockScaling3`: $(A - B)(\omega) = \mathcal{O}(\omega^{\min(p, q)})$. -/
theorem HasBlockScaling3.sub
    {A B : ℝ → Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ} {p q : Fin 3 → Fin 3 → ℤ}
    (hA : HasBlockScaling3 A p) (hB : HasBlockScaling3 B q) :
    HasBlockScaling3 (fun ω ↦ A ω - B ω) (fun i j ↦ min (p i j) (q i j)) := fun i j ↦
  isBigO_nonneg_of_le (fun _ ↦ block3Norm_nonneg _ i j)
    (fun ω ↦ block3Norm_sub_le (A ω) (B ω) i j) (isBigO_zpow_add (hA i j) (hB i j))

/-- Negation invariance for `HasBlockScaling3`. -/
theorem HasBlockScaling3.neg
    {A : ℝ → Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ} {p : Fin 3 → Fin 3 → ℤ}
    (hA : HasBlockScaling3 A p) : HasBlockScaling3 (fun ω ↦ -A ω) p := fun i j ↦ by
  simpa [block3Norm_neg] using hA i j

/-- Scalar multiplication law for `HasBlockScaling3` by any $c(\omega) = \mathcal{O}(\omega^k)$. -/
theorem HasBlockScaling3.smul
    {A : ℝ → Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ} {c : ℝ → ℂ}
    {p : Fin 3 → Fin 3 → ℤ} {k : ℤ}
    (hc : c =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ k) (hA : HasBlockScaling3 A p) :
    HasBlockScaling3 (fun ω ↦ c ω • A ω) (fun i j ↦ k + p i j) := fun i j ↦ by
  simpa [block3Norm_smul] using isBigO_zpow_mul hc (hA i j)

/-- Scalar multiplication of a $3 \times 3$ block family by $\omega^k$ shifts every exponent
by $k$. -/
theorem HasBlockScaling3.smul_zpow
    {A : ℝ → Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ} {p : Fin 3 → Fin 3 → ℤ}
    (hA : HasBlockScaling3 A p) (k : ℤ) :
    HasBlockScaling3 (fun ω ↦ ((ω ^ k : ℝ) : ℂ) • A ω) (fun i j ↦ k + p i j) := by
  refine hA.smul ?_
  rw [Asymptotics.isBigO_iff]
  exact ⟨1, Filter.Eventually.of_forall fun _ ↦ by simp⟩

/-- Tropical min-plus multiplication law for `HasBlockScaling3`:
$(A B)(\omega) = \mathcal{O}(\omega^{p \odot q})$. -/
theorem HasBlockScaling3.mul {γ₁ γ₂ γ₃ : Type*} [Fintype γ₁] [Fintype γ₂] [Fintype γ₃]
    {A : ℝ → Matrix (α₁ ⊕ α₂ ⊕ α₃) (γ₁ ⊕ γ₂ ⊕ γ₃) ℂ}
    {B : ℝ → Matrix (γ₁ ⊕ γ₂ ⊕ γ₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ}
    {p q : Fin 3 → Fin 3 → ℤ}
    (hA : HasBlockScaling3 A p) (hB : HasBlockScaling3 B q) :
    HasBlockScaling3 (fun ω ↦ A ω * B ω) (tropicalMul3 p q) := by
  intro i j
  have hk (k : Fin 3) :
      (fun ω ↦ block3Norm (A ω) i k * block3Norm (B ω) k j) =O[nhdsWithin 0 (Set.Ioi 0)]
        fun ω ↦ ω ^ (p i k + q k j) := by
    simpa [Real.norm_of_nonneg (block3Norm_nonneg (A _) i k)] using
      isBigO_zpow_mul (hA i k) (hB k j)
  have hsum : (fun ω ↦
      block3Norm (A ω) i 0 * block3Norm (B ω) 0 j +
      block3Norm (A ω) i 1 * block3Norm (B ω) 1 j +
      block3Norm (A ω) i 2 * block3Norm (B ω) 2 j) =O[nhdsWithin 0 (Set.Ioi 0)]
      fun ω ↦ ω ^ tropicalMul3 p q i j := by
    simpa [tropicalMul3, add_assoc] using isBigO_zpow_add (hk 0) (isBigO_zpow_add (hk 1) (hk 2))
  exact isBigO_nonneg_of_le (fun ω ↦ block3Norm_nonneg _ i j)
    (fun ω ↦ block3Norm_mul_le (A ω) (B ω) i j) hsum

/-- Left multiplication by an $\omega$-independent block lower-triangular matrix $L$ propagates
row exponents by taking the cumulative minimum $r(i, j) = \min_{k \le i} p(k, j)$. -/
theorem HasBlockScaling3.const_blockLowerTri_mul
    {γ₁ γ₂ γ₃ : Type*} [Fintype γ₁] [Fintype γ₂] [Fintype γ₃]
    {L : Matrix (α₁ ⊕ α₂ ⊕ α₃) (γ₁ ⊕ γ₂ ⊕ γ₃) ℂ}
    (h01 : block301 L = 0) (h02 : block302 L = 0) (h12 : block312 L = 0)
    {A : ℝ → Matrix (γ₁ ⊕ γ₂ ⊕ γ₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ} {p : Fin 3 → Fin 3 → ℤ}
    (hA : HasBlockScaling3 A p) :
    HasBlockScaling3 (fun ω ↦ L * A ω)
      (fun i j ↦ match i with
        | 0 => p 0 j
        | 1 => min (p 0 j) (p 1 j)
        | 2 => min (p 0 j) (min (p 1 j) (p 2 j))) := by
  intro i j
  have hL : ∀ k : Fin 3,
      (fun ω ↦ block3Norm L i k * block3Norm (A ω) k j) =O[nhdsWithin 0 (Set.Ioi 0)]
        fun ω ↦ ω ^ p k j := fun k ↦ (hA k j).const_mul_left (block3Norm L i k)
  fin_cases i
  · exact isBigO_nonneg_of_le (fun ω ↦ block3Norm_nonneg _ 0 j) (fun ω ↦ by
      simpa [block3Norm, h01, h02] using block3Norm_mul_le L (A ω) 0 j) (hL 0)
  · exact isBigO_nonneg_of_le (fun ω ↦ block3Norm_nonneg _ 1 j) (fun ω ↦ by
      simpa [block3Norm, h12] using block3Norm_mul_le L (A ω) 1 j) (isBigO_zpow_add (hL 0) (hL 1))
  · have hsum : (fun ω ↦ block3Norm L 2 0 * block3Norm (A ω) 0 j +
        block3Norm L 2 1 * block3Norm (A ω) 1 j + block3Norm L 2 2 * block3Norm (A ω) 2 j)
        =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ min (p 0 j) (min (p 1 j) (p 2 j)) := by
      simpa [add_assoc] using isBigO_zpow_add (hL 0) (isBigO_zpow_add (hL 1) (hL 2))
    exact isBigO_nonneg_of_le (fun ω ↦ block3Norm_nonneg _ 2 j)
      (fun ω ↦ block3Norm_mul_le L (A ω) 2 j) hsum

/-- Left multiplication by an $\omega$-independent block anti-lower-triangular matrix $L$
(whose $(0, 0)$, $(0, 1)$, and $(1, 0)$ blocks vanish) propagates row exponents by taking the
suffix minimum $r(i, j) = \min_{k \ge 2 - i} p(k, j)$. -/
theorem HasBlockScaling3.const_blockAntiLowerTri_mul
    {γ₁ γ₂ γ₃ : Type*} [Fintype γ₁] [Fintype γ₂] [Fintype γ₃]
    {L : Matrix (α₁ ⊕ α₂ ⊕ α₃) (γ₁ ⊕ γ₂ ⊕ γ₃) ℂ}
    (h00 : block300 L = 0) (h01 : block301 L = 0) (h10 : block310 L = 0)
    {A : ℝ → Matrix (γ₁ ⊕ γ₂ ⊕ γ₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ} {p : Fin 3 → Fin 3 → ℤ}
    (hA : HasBlockScaling3 A p) :
    HasBlockScaling3 (fun ω ↦ L * A ω)
      (fun i j ↦ match i with
        | 0 => p 2 j
        | 1 => min (p 1 j) (p 2 j)
        | 2 => min (p 0 j) (min (p 1 j) (p 2 j))) := by
  intro i j
  have hL : ∀ k : Fin 3,
      (fun ω ↦ block3Norm L i k * block3Norm (A ω) k j) =O[nhdsWithin 0 (Set.Ioi 0)]
        fun ω ↦ ω ^ p k j := fun k ↦ (hA k j).const_mul_left (block3Norm L i k)
  fin_cases i
  · exact isBigO_nonneg_of_le (fun ω ↦ block3Norm_nonneg _ 0 j) (fun ω ↦ by
      simpa [block3Norm, h00, h01] using block3Norm_mul_le L (A ω) 0 j) (hL 2)
  · exact isBigO_nonneg_of_le (fun ω ↦ block3Norm_nonneg _ 1 j) (fun ω ↦ by
      simpa [block3Norm, h10] using block3Norm_mul_le L (A ω) 1 j) (isBigO_zpow_add (hL 1) (hL 2))
  · have hsum : (fun ω ↦ block3Norm L 2 0 * block3Norm (A ω) 0 j +
        block3Norm L 2 1 * block3Norm (A ω) 1 j + block3Norm L 2 2 * block3Norm (A ω) 2 j)
        =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ min (p 0 j) (min (p 1 j) (p 2 j)) := by
      simpa [add_assoc] using isBigO_zpow_add (hL 0) (isBigO_zpow_add (hL 1) (hL 2))
    exact isBigO_nonneg_of_le (fun ω ↦ block3Norm_nonneg _ 2 j)
      (fun ω ↦ block3Norm_mul_le L (A ω) 2 j) hsum

/-- Left diagonal block rescaling law for `HasBlockScaling3`: multiplying on the left by
$\mathrm{diag}(s_0(\omega) I, s_1(\omega) I, s_2(\omega) I)$ with
$s_i(\omega) = \mathcal{O}(\omega^{a_i})$ shifts row $i$ exponents by $a_i$. -/
theorem HasBlockScaling3.blockDiag3_mul
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq α₃]
    {A : ℝ → Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ}
    {s : Fin 3 → ℝ → ℂ} {p : Fin 3 → Fin 3 → ℤ} {a : Fin 3 → ℤ}
    (hs : ∀ i, s i =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ a i)
    (hA : HasBlockScaling3 A p) :
    HasBlockScaling3 (fun ω ↦ BoundaryElement.blockDiag3 (s 0 ω) (s 1 ω) (s 2 ω) * A ω)
      (fun i j ↦ a i + p i j) := by
  intro i j
  have heq :
      (fun ω ↦ block3Norm (BoundaryElement.blockDiag3 (s 0 ω) (s 1 ω) (s 2 ω) * A ω) i j) =
      fun ω ↦ ‖s i ω‖ * block3Norm (A ω) i j := funext fun ω ↦
    block3Norm_blockDiag3_mul (fun k ↦ s k ω) (A ω) i j
  rw [heq]
  exact isBigO_zpow_mul (hs i) (hA i j)

/-- Right diagonal block rescaling law for `HasBlockScaling3`: multiplying on the right by
$\mathrm{diag}(t_0(\omega) I, t_1(\omega) I, t_2(\omega) I)$ with
$t_j(\omega) = \mathcal{O}(\omega^{b_j})$ shifts column $j$ exponents by $b_j$. -/
theorem HasBlockScaling3.mul_blockDiag3
    [DecidableEq β₁] [DecidableEq β₂] [DecidableEq β₃]
    {A : ℝ → Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ}
    {t : Fin 3 → ℝ → ℂ} {p : Fin 3 → Fin 3 → ℤ} {b : Fin 3 → ℤ}
    (hA : HasBlockScaling3 A p)
    (ht : ∀ j, t j =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ b j) :
    HasBlockScaling3 (fun ω ↦ A ω * BoundaryElement.blockDiag3 (t 0 ω) (t 1 ω) (t 2 ω))
      (fun i j ↦ p i j + b j) := by
  intro i j
  have heq :
      (fun ω ↦ block3Norm (A ω * BoundaryElement.blockDiag3 (t 0 ω) (t 1 ω) (t 2 ω)) i j) =
      fun ω ↦ ‖t j ω‖ * block3Norm (A ω) i j := funext fun ω ↦
    block3Norm_mul_blockDiag3 (A ω) (fun k ↦ t k ω) i j
  rw [heq]; dsimp only; rw [add_comm (p i j) (b j)]
  exact isBigO_zpow_mul (ht j) (hA i j)

/-- Scaling law for a scalar block-diagonal family
$\mathrm{diag}(s_0(\omega) I, s_1(\omega) I, s_2(\omega) I)$ with arbitrary off-diagonal
exponents. -/
theorem HasBlockScaling3.blockDiag3
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq α₃]
    {s : Fin 3 → ℝ → ℂ} {a : Fin 3 → ℤ}
    (hs : ∀ i, s i =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ a i) (b : ℤ) :
    HasBlockScaling3
      (fun ω ↦
        BoundaryElement.blockDiag3 (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) (s 0 ω) (s 1 ω) (s 2 ω))
      (fun i j ↦ if i = j then a i else b) := by
  intro i j
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    exact isBigO_nonneg_of_le (fun ω ↦ block3Norm_nonneg _ i i)
      (fun ω ↦ block3Norm_blockDiag3_diag_le (fun k ↦ s k ω) i) (hs i).norm_left
  · simp only [hij, ↓reduceIte]
    have hzero : (fun ω ↦ block3Norm (BoundaryElement.blockDiag3
        (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) (s 0 ω) (s 1 ω) (s 2 ω)) i j) = fun _ ↦ 0 :=
      funext fun ω ↦ block3Norm_blockDiag3_of_ne _ _ _ hij
    rw [hzero]
    exact Asymptotics.isBigO_zero _ _

/-- Convergence to zero for a $3 \times 3$ block matrix family whose block exponents are all
at least $1$. -/
theorem HasBlockScaling3.tendsto_zero_of_pos
    {R : ℝ → Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ} {p : Fin 3 → Fin 3 → ℤ}
    (hR : HasBlockScaling3 R p) (hp : ∀ i j, 1 ≤ p i j) :
    Tendsto R (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [tendsto_matrix_iff]
  intro i j
  have hzero : (0 : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) i j = 0 := rfl
  rw [hzero, tendsto_zero_iff_norm_tendsto_zero]
  rcases i with i₁ | i₂ | i₃ <;> rcases j with j₁ | j₂ | j₃
  · exact tendsto_entry_zero (hR 0 0) (hp 0 0) i₁ j₁
  · exact tendsto_entry_zero (hR 0 1) (hp 0 1) i₁ j₂
  · exact tendsto_entry_zero (hR 0 2) (hp 0 2) i₁ j₃
  · exact tendsto_entry_zero (hR 1 0) (hp 1 0) i₂ j₁
  · exact tendsto_entry_zero (hR 1 1) (hp 1 1) i₂ j₂
  · exact tendsto_entry_zero (hR 1 2) (hp 1 2) i₂ j₃
  · exact tendsto_entry_zero (hR 2 0) (hp 2 0) i₃ j₁
  · exact tendsto_entry_zero (hR 2 1) (hp 2 1) i₃ j₂
  · exact tendsto_entry_zero (hR 2 2) (hp 2 2) i₃ j₃

/-- Static-limit convergence for $3 \times 3$ block matrices: if $A(\omega) = A_0 + R(\omega)$
with $R(\omega) = \mathcal{O}(\omega^p)$ and $p(i, j) \ge 1$ for all $i, j$, then
$A(\omega) \to A_0$ as $\omega \to 0^+$. -/
theorem HasBlockScaling3.tendsto_of_pos
    {A R : ℝ → Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ}
    {A₀ : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ} {p : Fin 3 → Fin 3 → ℤ}
    (hR : HasBlockScaling3 R p) (hp : ∀ i j, 1 ≤ p i j) (hEq : ∀ ω, A ω = A₀ + R ω) :
    Tendsto A (nhdsWithin 0 (Set.Ioi 0)) (nhds A₀) := by
  have h0 : Tendsto (fun ω ↦ A₀ + R ω) (nhdsWithin 0 (Set.Ioi 0)) (nhds (A₀ + 0)) :=
    tendsto_const_nhds.add (hR.tendsto_zero_of_pos hp)
  rw [add_zero] at h0
  exact h0.congr fun ω ↦ (hEq ω).symm

end HasBlockScaling3

end BoundaryElement
