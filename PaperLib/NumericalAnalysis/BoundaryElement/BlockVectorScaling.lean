module

public import PaperLib.NumericalAnalysis.BoundaryElement.BlockScaling

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Low-Frequency Block-Vector and $2 \times 2$ Block-Scaling Calculus

Extension of `PaperLib.NumericalAnalysis.BoundaryElement.BlockScaling` to $2 \times 2$ block
matrices of $3 \times 3$ block matrices, $3$-block complex vectors, and $2$-block vectors of
$3$-block complex vectors.

## Main declarations

* `BoundaryElement.HasBlockScaling3.const_blockAntiUpperTri_mul`.
* `BoundaryElement.block2`, `block2_def`, `block2_zero_zero`..`block2_one_one`,
  `block2_fromBlocks_mul`, `block2_mul_fromBlocks`, `blockDiag2x3`, `blockDiag2x3_def`,
  `HasBlockScaling2x3`, `hasBlockScaling2x3_def`, `hasBlockScaling2x3_iff`,
  `HasBlockScaling2x3.mono`, `.add`, `.sub`, `.const_diagBlockLowerTri_mul`, `.blockDiag2x3_mul`,
  `.mul_blockDiag2x3`, `.blockDiag2x3`, `.tendsto_of_pos`.
* `BoundaryElement.vecBlock30`..`32`, `vecBlock30_apply`..`32_apply`, `vecBlock3Norm`,
  `vecBlock3Norm_def`, `tropicalMulVec3`, `tropicalMulVec3_def`, `tropicalMulVec3_apply`,
  `vecBlock3Norm_nonneg`, `vecBlock3Norm_zero`, `vecBlock3Norm_neg`, `vecBlock3Norm_add_le`,
  `vecBlock3Norm_smul`, `vecBlock3Norm_mulVec_le`, `vecBlock3Norm_blockDiag3_mulVec`.
* `BoundaryElement.HasVecScaling3`, `hasVecScaling3_def`, `hasVecScaling3_iff`,
  `HasVecScaling3.mono`, `.const`, `.add`, `.mulVec`, `.blockDiag3_mulVec`,
  `.const_blockLowerTri_mulVec`, `.const_blockAntiLowerTri_mulVec`, `.tendsto_of_pos`.
* `BoundaryElement.vecBlock2`, `vecBlock2_def`, `vecBlock2_zero`, `vecBlock2_one`,
  `vecBlock2_fromBlocks_mulVec`, `vecBlock2_mulVec`, `HasVecScaling2x3`, `hasVecScaling2x3_def`,
  `hasVecScaling2x3_iff`, `HasVecScaling2x3.mono`, `.add`, `.mulVec`, `.blockDiag2x3_mulVec`,
  `.const_diagBlockLowerTri_mulVec`, `.tendsto_of_pos`.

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

private lemma isBigO_zpow_of_le {p q : ℤ} (h : q ≤ p) :
    (fun ω : ℝ ↦ ω ^ p) =O[nhdsWithin 0 (Set.Ioi 0)] (fun ω : ℝ ↦ ω ^ q) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with
    ω (h0 : 0 < ω) h1
  rw [one_mul, Real.norm_of_nonneg (zpow_nonneg h0.le p), Real.norm_of_nonneg (zpow_nonneg h0.le q)]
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
    (fun ω ↦ ‖f ω‖ * g ω) =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ (a + b) :=
  (hf.norm_left.mul hg).trans_eventuallyEq <| by
    filter_upwards [self_mem_nhdsWithin] with ω (hω : (0 : ℝ) < ω)
    exact (zpow_add₀ hω.ne' a b).symm

private lemma isBigO_nonneg_of_le {f g : ℝ → ℝ} {p : ℤ}
    (h0 : ∀ ω, 0 ≤ f ω) (hle : ∀ ω, f ω ≤ g ω)
    (hg : g =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ p) :
    f =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ p :=
  (Asymptotics.IsBigO.of_bound 1 <| Filter.Eventually.of_forall fun ω ↦ by
    rw [one_mul, Real.norm_of_nonneg (h0 ω), Real.norm_of_nonneg ((h0 ω).trans (hle ω))]
    exact hle ω).trans hg

private lemma tendsto_zero_of_isBigO_zpow {f : ℝ → ℝ} {p : ℤ}
    (hf : f =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ p) (hp : 1 ≤ p) :
    Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hp0 : 0 ≤ p := by omega
  have h0 : Tendsto (fun ω : ℝ ↦ ω ^ p.toNat) (nhds 0) (nhds ((0 : ℝ) ^ p.toNat)) :=
    (continuous_pow p.toNat).continuousAt.tendsto
  rw [zero_pow (by omega)] at h0
  exact hf.trans_tendsto ((h0.mono_left nhdsWithin_le_nhds).congr fun ω ↦ by
    rw [← zpow_natCast, Int.toNat_of_nonneg hp0])

private lemma tendsto_matrix_iff {ι m n R : Type*} [TopologicalSpace R]
    {l : Filter ι} {f : ι → Matrix m n R} {M : Matrix m n R} :
    Tendsto f l (nhds M) ↔ ∀ i j, Tendsto (fun k ↦ f k i j) l (nhds (M i j)) :=
  tendsto_pi_nhds.trans (forall_congr' fun _ ↦ tendsto_pi_nhds)

/-! ### Anti-upper-triangular $3 \times 3$ block propagation -/

section AntiUpperTri

/-- Left multiplication by an $\omega$-independent $3 \times 3$ block anti-upper-triangular
matrix $J$ (`block312 J = 0`, `block321 J = 0`, `block322 J = 0`) propagates row exponents by
the prefix minimum $r(i, j) = \min_{k \le 2 - i} p(k, j)$. -/
theorem HasBlockScaling3.const_blockAntiUpperTri_mul
    {α₁ α₂ α₃ β₁ β₂ β₃ γ₁ γ₂ γ₃ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype β₁] [Fintype β₂] [Fintype β₃]
    [Fintype γ₁] [Fintype γ₂] [Fintype γ₃]
    {J : Matrix (α₁ ⊕ α₂ ⊕ α₃) (γ₁ ⊕ γ₂ ⊕ γ₃) ℂ}
    (h12 : block312 J = 0) (h21 : block321 J = 0) (h22 : block322 J = 0)
    {A : ℝ → Matrix (γ₁ ⊕ γ₂ ⊕ γ₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ} {p : Fin 3 → Fin 3 → ℤ}
    (hA : HasBlockScaling3 A p) :
    HasBlockScaling3 (fun ω ↦ J * A ω)
      (fun i j ↦ match i with
        | 0 => min (p 0 j) (min (p 1 j) (p 2 j))
        | 1 => min (p 0 j) (p 1 j)
        | 2 => p 0 j) := by
  rw [hasBlockScaling3_iff]; intro i j
  have hJ (k : Fin 3) : (fun ω ↦ block3Norm J i k * block3Norm (A ω) k j)
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ p k j :=
    ((hasBlockScaling3_iff A p).mp hA k j).const_mul_left (block3Norm J i k)
  fin_cases i
  · exact isBigO_nonneg_of_le (fun _ ↦ block3Norm_nonneg _ 0 j)
      (fun ω ↦ block3Norm_mul_le J (A ω) 0 j)
      (by simpa [add_assoc] using isBigO_zpow_add (hJ 0) (isBigO_zpow_add (hJ 1) (hJ 2)))
  · exact isBigO_nonneg_of_le (fun _ ↦ block3Norm_nonneg _ 1 j) (fun ω ↦ by
      simpa [block3Norm_def, h12] using block3Norm_mul_le J (A ω) 1 j)
      (isBigO_zpow_add (hJ 0) (hJ 1))
  · exact isBigO_nonneg_of_le (fun _ ↦ block3Norm_nonneg _ 2 j) (fun ω ↦ by
      simpa [block3Norm_def, h21, h22] using block3Norm_mul_le J (A ω) 2 j) (hJ 0)

end AntiUpperTri

/-! ### $2 \times 2$ blocks of $3 \times 3$ matrices -/

section HasBlockScaling2x3

variable {α₁ α₂ α₃ β₁ β₂ β₃ : Type*}

/-- Extracts the $(r, c)$ block of a $2 \times 2$ block matrix with identical row and column
block types. -/
def block2 {μ ν : Type*} (M : Matrix (μ ⊕ μ) (ν ⊕ ν) ℂ) (r c : Fin 2) : Matrix μ ν ℂ :=
  match r, c with
  | 0, 0 => M.submatrix Sum.inl Sum.inl | 0, 1 => M.submatrix Sum.inl Sum.inr
  | 1, 0 => M.submatrix Sum.inr Sum.inl | 1, 1 => M.submatrix Sum.inr Sum.inr

theorem block2_def {μ ν : Type*} (M : Matrix (μ ⊕ μ) (ν ⊕ ν) ℂ) (r c : Fin 2) :
    block2 M r c = match r, c with
      | 0, 0 => M.submatrix Sum.inl Sum.inl | 0, 1 => M.submatrix Sum.inl Sum.inr
      | 1, 0 => M.submatrix Sum.inr Sum.inl | 1, 1 => M.submatrix Sum.inr Sum.inr := by rfl

@[simp, grind =] theorem block2_zero_zero {μ ν : Type*} (M : Matrix (μ ⊕ μ) (ν ⊕ ν) ℂ) :
    block2 M 0 0 = M.submatrix Sum.inl Sum.inl := by rfl

@[simp, grind =] theorem block2_zero_one {μ ν : Type*} (M : Matrix (μ ⊕ μ) (ν ⊕ ν) ℂ) :
    block2 M 0 1 = M.submatrix Sum.inl Sum.inr := by rfl

@[simp, grind =] theorem block2_one_zero {μ ν : Type*} (M : Matrix (μ ⊕ μ) (ν ⊕ ν) ℂ) :
    block2 M 1 0 = M.submatrix Sum.inr Sum.inl := by rfl

@[simp, grind =] theorem block2_one_one {μ ν : Type*} (M : Matrix (μ ⊕ μ) (ν ⊕ ν) ℂ) :
    block2 M 1 1 = M.submatrix Sum.inr Sum.inr := by rfl

@[simp, grind =] theorem block2_fromBlocks_mul {μ γ ν : Type*} [Fintype γ]
    (L₀ L₁ : Matrix μ γ ℂ) (A : Matrix (γ ⊕ γ) (ν ⊕ ν) ℂ) (r c : Fin 2) :
    block2 (Matrix.fromBlocks L₀ 0 0 L₁ * A) r c =
      (match r with | 0 => L₀ | 1 => L₁) * block2 A r c := by
  fin_cases r <;> fin_cases c <;>
  · ext i j; simp [block2, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks]

@[simp, grind =] theorem block2_mul_fromBlocks {μ γ ν : Type*} [Fintype γ]
    (A : Matrix (μ ⊕ μ) (γ ⊕ γ) ℂ) (R₀ R₁ : Matrix γ ν ℂ) (r c : Fin 2) :
    block2 (A * Matrix.fromBlocks R₀ 0 0 R₁) r c =
      block2 A r c * (match c with | 0 => R₀ | 1 => R₁) := by
  fin_cases r <;> fin_cases c <;>
  · ext i j; simp [block2, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks]

/-- Block-diagonal $2 \times 2$ matrix whose diagonal blocks are $3 \times 3$ scalar
block-diagonal rescalings $\mathrm{diag}(s_{r, 0} I, s_{r, 1} I, s_{r, 2} I)$. -/
def blockDiag2x3 [DecidableEq α₁] [DecidableEq α₂] [DecidableEq α₃]
    (s : Fin 2 → Fin 3 → ℂ) :
    Matrix ((α₁ ⊕ α₂ ⊕ α₃) ⊕ (α₁ ⊕ α₂ ⊕ α₃)) ((α₁ ⊕ α₂ ⊕ α₃) ⊕ (α₁ ⊕ α₂ ⊕ α₃)) ℂ :=
  Matrix.fromBlocks
    (blockDiag3 (s 0 0) (s 0 1) (s 0 2)) 0 0 (blockDiag3 (s 1 0) (s 1 1) (s 1 2))

theorem blockDiag2x3_def [DecidableEq α₁] [DecidableEq α₂] [DecidableEq α₃]
    (s : Fin 2 → Fin 3 → ℂ) :
    blockDiag2x3 (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) s =
      Matrix.fromBlocks
        (blockDiag3 (s 0 0) (s 0 1) (s 0 2)) 0 0 (blockDiag3 (s 1 0) (s 1 1) (s 1 2)) := by rfl

variable [Fintype α₁] [Fintype α₂] [Fintype α₃]
variable [Fintype β₁] [Fintype β₂] [Fintype β₃]

/-- Low-frequency asymptotic scaling bound for a $2 \times 2$ block matrix of $3 \times 3$ block
matrices: each outer $(r, c)$ block satisfies `HasBlockScaling3` with exponent matrix `p r c`. -/
def HasBlockScaling2x3
    (A : ℝ → Matrix ((α₁ ⊕ α₂ ⊕ α₃) ⊕ (α₁ ⊕ α₂ ⊕ α₃))
      ((β₁ ⊕ β₂ ⊕ β₃) ⊕ (β₁ ⊕ β₂ ⊕ β₃)) ℂ)
    (p : Fin 2 → Fin 2 → Fin 3 → Fin 3 → ℤ) : Prop :=
  ∀ r c : Fin 2, HasBlockScaling3 (fun ω ↦ block2 (A ω) r c) (p r c)

theorem hasBlockScaling2x3_def
    (A : ℝ → Matrix ((α₁ ⊕ α₂ ⊕ α₃) ⊕ (α₁ ⊕ α₂ ⊕ α₃))
      ((β₁ ⊕ β₂ ⊕ β₃) ⊕ (β₁ ⊕ β₂ ⊕ β₃)) ℂ)
    (p : Fin 2 → Fin 2 → Fin 3 → Fin 3 → ℤ) :
    HasBlockScaling2x3 A p ↔
      ∀ r c : Fin 2, HasBlockScaling3 (fun ω ↦ block2 (A ω) r c) (p r c) := by rfl

@[simp, grind =] theorem hasBlockScaling2x3_iff
    (A : ℝ → Matrix ((α₁ ⊕ α₂ ⊕ α₃) ⊕ (α₁ ⊕ α₂ ⊕ α₃))
      ((β₁ ⊕ β₂ ⊕ β₃) ⊕ (β₁ ⊕ β₂ ⊕ β₃)) ℂ)
    (p : Fin 2 → Fin 2 → Fin 3 → Fin 3 → ℤ) :
    HasBlockScaling2x3 A p ↔
      ∀ r c : Fin 2, HasBlockScaling3 (fun ω ↦ block2 (A ω) r c) (p r c) := by rfl

/-- Downward monotonicity of `HasBlockScaling2x3` in the exponent tensor. -/
theorem HasBlockScaling2x3.mono
    {A : ℝ → Matrix ((α₁ ⊕ α₂ ⊕ α₃) ⊕ (α₁ ⊕ α₂ ⊕ α₃))
      ((β₁ ⊕ β₂ ⊕ β₃) ⊕ (β₁ ⊕ β₂ ⊕ β₃)) ℂ}
    {p q : Fin 2 → Fin 2 → Fin 3 → Fin 3 → ℤ}
    (hA : HasBlockScaling2x3 A p) (hqp : ∀ r c i j, q r c i j ≤ p r c i j) :
    HasBlockScaling2x3 A q := fun r c ↦ (hA r c).mono (hqp r c)

/-- Addition law for `HasBlockScaling2x3`. -/
theorem HasBlockScaling2x3.add
    {A B : ℝ → Matrix ((α₁ ⊕ α₂ ⊕ α₃) ⊕ (α₁ ⊕ α₂ ⊕ α₃))
      ((β₁ ⊕ β₂ ⊕ β₃) ⊕ (β₁ ⊕ β₂ ⊕ β₃)) ℂ}
    {p q : Fin 2 → Fin 2 → Fin 3 → Fin 3 → ℤ}
    (hA : HasBlockScaling2x3 A p) (hB : HasBlockScaling2x3 B q) :
    HasBlockScaling2x3 (fun ω ↦ A ω + B ω) (fun r c i j ↦ min (p r c i j) (q r c i j)) := by
  intro r c
  rw [show (fun ω ↦ block2 (A ω + B ω) r c) = fun ω ↦ block2 (A ω) r c + block2 (B ω) r c from
    funext fun _ ↦ by fin_cases r <;> fin_cases c <;> rfl]
  exact (hA r c).add (hB r c)

/-- Subtraction law for `HasBlockScaling2x3`. -/
theorem HasBlockScaling2x3.sub
    {A B : ℝ → Matrix ((α₁ ⊕ α₂ ⊕ α₃) ⊕ (α₁ ⊕ α₂ ⊕ α₃))
      ((β₁ ⊕ β₂ ⊕ β₃) ⊕ (β₁ ⊕ β₂ ⊕ β₃)) ℂ}
    {p q : Fin 2 → Fin 2 → Fin 3 → Fin 3 → ℤ}
    (hA : HasBlockScaling2x3 A p) (hB : HasBlockScaling2x3 B q) :
    HasBlockScaling2x3 (fun ω ↦ A ω - B ω) (fun r c i j ↦ min (p r c i j) (q r c i j)) := by
  intro r c
  rw [show (fun ω ↦ block2 (A ω - B ω) r c) = fun ω ↦ block2 (A ω) r c - block2 (B ω) r c from
    funext fun _ ↦ by fin_cases r <;> fin_cases c <;> rfl]
  exact (hA r c).sub (hB r c)

/-- Left multiplication by an $\omega$-independent $2 \times 2$ block-diagonal matrix
$\mathrm{diag}(L_0, L_1)$ with $3 \times 3$ block lower-triangular diagonal blocks $L_0, L_1$. -/
theorem HasBlockScaling2x3.const_diagBlockLowerTri_mul
    {γ₁ γ₂ γ₃ : Type*} [Fintype γ₁] [Fintype γ₂] [Fintype γ₃]
    {L₀ L₁ : Matrix (α₁ ⊕ α₂ ⊕ α₃) (γ₁ ⊕ γ₂ ⊕ γ₃) ℂ}
    (hL₀01 : block301 L₀ = 0) (hL₀02 : block302 L₀ = 0) (hL₀12 : block312 L₀ = 0)
    (hL₁01 : block301 L₁ = 0) (hL₁02 : block302 L₁ = 0) (hL₁12 : block312 L₁ = 0)
    {A : ℝ → Matrix ((γ₁ ⊕ γ₂ ⊕ γ₃) ⊕ (γ₁ ⊕ γ₂ ⊕ γ₃))
      ((β₁ ⊕ β₂ ⊕ β₃) ⊕ (β₁ ⊕ β₂ ⊕ β₃)) ℂ}
    {p : Fin 2 → Fin 2 → Fin 3 → Fin 3 → ℤ} (hA : HasBlockScaling2x3 A p) :
    HasBlockScaling2x3 (fun ω ↦ Matrix.fromBlocks L₀ 0 0 L₁ * A ω)
      (fun r c i j ↦ match i with
        | 0 => p r c 0 j | 1 => min (p r c 0 j) (p r c 1 j)
        | 2 => min (p r c 0 j) (min (p r c 1 j) (p r c 2 j))) := by
  intro r c
  rw [show (fun ω ↦ block2 (Matrix.fromBlocks L₀ 0 0 L₁ * A ω) r c) =
      fun ω ↦ (match r with | 0 => L₀ | 1 => L₁) * block2 (A ω) r c from
    funext fun ω ↦ block2_fromBlocks_mul L₀ L₁ (A ω) r c]
  fin_cases r
  · exact (hA 0 c).const_blockLowerTri_mul hL₀01 hL₀02 hL₀12
  · exact (hA 1 c).const_blockLowerTri_mul hL₁01 hL₁02 hL₁12

/-- Left diagonal block rescaling law for `HasBlockScaling2x3`. -/
theorem HasBlockScaling2x3.blockDiag2x3_mul
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq α₃]
    {A : ℝ → Matrix ((α₁ ⊕ α₂ ⊕ α₃) ⊕ (α₁ ⊕ α₂ ⊕ α₃))
      ((β₁ ⊕ β₂ ⊕ β₃) ⊕ (β₁ ⊕ β₂ ⊕ β₃)) ℂ}
    {s : Fin 2 → Fin 3 → ℝ → ℂ}
    {p : Fin 2 → Fin 2 → Fin 3 → Fin 3 → ℤ} {a : Fin 2 → Fin 3 → ℤ}
    (hs : ∀ r i, s r i =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ a r i)
    (hA : HasBlockScaling2x3 A p) :
    HasBlockScaling2x3 (fun ω ↦ blockDiag2x3 (fun r i ↦ s r i ω) * A ω)
      (fun r c i j ↦ a r i + p r c i j) := by
  intro r c
  rw [show (fun ω ↦ block2 (blockDiag2x3 (fun r i ↦ s r i ω) * A ω) r c) =
      fun ω ↦ blockDiag3 (s r 0 ω) (s r 1 ω) (s r 2 ω) * block2 (A ω) r c from
    funext fun _ ↦ by fin_cases r <;> simp [blockDiag2x3_def, block2_fromBlocks_mul]]
  exact (hA r c).blockDiag3_mul (hs r)

/-- Right diagonal block rescaling law for `HasBlockScaling2x3`. -/
theorem HasBlockScaling2x3.mul_blockDiag2x3
    [DecidableEq β₁] [DecidableEq β₂] [DecidableEq β₃]
    {A : ℝ → Matrix ((α₁ ⊕ α₂ ⊕ α₃) ⊕ (α₁ ⊕ α₂ ⊕ α₃))
      ((β₁ ⊕ β₂ ⊕ β₃) ⊕ (β₁ ⊕ β₂ ⊕ β₃)) ℂ}
    {t : Fin 2 → Fin 3 → ℝ → ℂ}
    {p : Fin 2 → Fin 2 → Fin 3 → Fin 3 → ℤ} {b : Fin 2 → Fin 3 → ℤ}
    (hA : HasBlockScaling2x3 A p)
    (ht : ∀ c j, t c j =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ b c j) :
    HasBlockScaling2x3 (fun ω ↦ A ω * blockDiag2x3 (fun c j ↦ t c j ω))
      (fun r c i j ↦ p r c i j + b c j) := by
  intro r c
  rw [show (fun ω ↦ block2 (A ω * blockDiag2x3 (fun c j ↦ t c j ω)) r c) =
      fun ω ↦ block2 (A ω) r c * blockDiag3 (t c 0 ω) (t c 1 ω) (t c 2 ω) from
    funext fun _ ↦ by fin_cases c <;> simp [blockDiag2x3_def, block2_mul_fromBlocks]]
  exact (hA r c).mul_blockDiag3 (ht c)

/-- Scaling law for a $2 \times 2$ block-diagonal family `blockDiag2x3` with arbitrary
off-diagonal exponents. -/
theorem HasBlockScaling2x3.blockDiag2x3
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq α₃]
    {s : Fin 2 → Fin 3 → ℝ → ℂ} {a : Fin 2 → Fin 3 → ℤ}
    (hs : ∀ r i, s r i =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ a r i) (b : ℤ) :
    HasBlockScaling2x3
      (fun ω ↦ blockDiag2x3 (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) (fun r i ↦ s r i ω))
      (fun r c i j ↦ if r = c ∧ i = j then a r i else b) := by
  intro r c; fin_cases r <;> fin_cases c
  · change HasBlockScaling3 (fun ω ↦ blockDiag3 (s 0 0 ω) (s 0 1 ω) (s 0 2 ω))
      (fun i j ↦ if (0 : Fin 2) = 0 ∧ i = j then a 0 i else b)
    simpa using HasBlockScaling3.blockDiag3 (hs 0) b
  · change HasBlockScaling3 (fun _ ↦ 0) _; exact HasBlockScaling3.zero _
  · change HasBlockScaling3 (fun _ ↦ 0) _; exact HasBlockScaling3.zero _
  · change HasBlockScaling3 (fun ω ↦ blockDiag3 (s 1 0 ω) (s 1 1 ω) (s 1 2 ω))
      (fun i j ↦ if (1 : Fin 2) = 1 ∧ i = j then a 1 i else b)
    simpa using HasBlockScaling3.blockDiag3 (hs 1) b

/-- Static-limit convergence for $2 \times 2$ blocks of $3 \times 3$ matrices: if
$A(\omega) = A_0 + R(\omega)$ with $R(\omega) = \mathcal{O}(\omega^p)$ and
$p(r, c, i, j) \ge 1$ everywhere, then $A(\omega) \to A_0$ as $\omega \to 0^+$. -/
theorem HasBlockScaling2x3.tendsto_of_pos
    {A R : ℝ → Matrix ((α₁ ⊕ α₂ ⊕ α₃) ⊕ (α₁ ⊕ α₂ ⊕ α₃))
      ((β₁ ⊕ β₂ ⊕ β₃) ⊕ (β₁ ⊕ β₂ ⊕ β₃)) ℂ}
    {A₀ : Matrix ((α₁ ⊕ α₂ ⊕ α₃) ⊕ (α₁ ⊕ α₂ ⊕ α₃))
      ((β₁ ⊕ β₂ ⊕ β₃) ⊕ (β₁ ⊕ β₂ ⊕ β₃)) ℂ}
    {p : Fin 2 → Fin 2 → Fin 3 → Fin 3 → ℤ}
    (hR : HasBlockScaling2x3 R p) (hp : ∀ r c i j, 1 ≤ p r c i j)
    (hEq : ∀ ω, A ω = A₀ + R ω) :
    Tendsto A (nhdsWithin 0 (Set.Ioi 0)) (nhds A₀) := by
  have h0 : Tendsto R (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [tendsto_matrix_iff]; rintro (i₀ | i₁) (j₀ | j₁)
    · exact tendsto_matrix_iff.mp ((hR 0 0).tendsto_zero_of_pos (hp 0 0)) i₀ j₀
    · exact tendsto_matrix_iff.mp ((hR 0 1).tendsto_zero_of_pos (hp 0 1)) i₀ j₁
    · exact tendsto_matrix_iff.mp ((hR 1 0).tendsto_zero_of_pos (hp 1 0)) i₁ j₀
    · exact tendsto_matrix_iff.mp ((hR 1 1).tendsto_zero_of_pos (hp 1 1)) i₁ j₁
  simpa using ((tendsto_const_nhds (x := A₀)).add h0).congr fun ω ↦ (hEq ω).symm

end HasBlockScaling2x3

/-! ### Low-frequency scaling for $3$-block vectors -/

section HasVecScaling3

variable {α₁ α₂ α₃ β₁ β₂ β₃ : Type*}

/-- Block $0$ slice of a $3$-block vector. -/
def vecBlock30 (v : α₁ ⊕ α₂ ⊕ α₃ → ℂ) : α₁ → ℂ := v ∘ Sum.inl

/-- Block $1$ slice of a $3$-block vector. -/
def vecBlock31 (v : α₁ ⊕ α₂ ⊕ α₃ → ℂ) : α₂ → ℂ := v ∘ Sum.inr ∘ Sum.inl

/-- Block $2$ slice of a $3$-block vector. -/
def vecBlock32 (v : α₁ ⊕ α₂ ⊕ α₃ → ℂ) : α₃ → ℂ := v ∘ Sum.inr ∘ Sum.inr

@[simp, grind =] theorem vecBlock30_apply (v : α₁ ⊕ α₂ ⊕ α₃ → ℂ) (i : α₁) :
    vecBlock30 v i = v (Sum.inl i) := by rfl

@[simp, grind =] theorem vecBlock31_apply (v : α₁ ⊕ α₂ ⊕ α₃ → ℂ) (i : α₂) :
    vecBlock31 v i = v (Sum.inr (Sum.inl i)) := by rfl

@[simp, grind =] theorem vecBlock32_apply (v : α₁ ⊕ α₂ ⊕ α₃ → ℂ) (i : α₃) :
    vecBlock32 v i = v (Sum.inr (Sum.inr i)) := by rfl

/-- The Euclidean $\ell^2$ norm of block $i \in \{0, 1, 2\}$ of a $3$-block complex vector. -/
noncomputable def vecBlock3Norm [Fintype α₁] [Fintype α₂] [Fintype α₃]
    (v : α₁ ⊕ α₂ ⊕ α₃ → ℂ) (i : Fin 3) : ℝ :=
  match i with
  | 0 => ‖WithLp.toLp 2 (vecBlock30 v)‖ | 1 => ‖WithLp.toLp 2 (vecBlock31 v)‖
  | 2 => ‖WithLp.toLp 2 (vecBlock32 v)‖

/-- Definitional expansion of `BoundaryElement.vecBlock3Norm`. -/
theorem vecBlock3Norm_def [Fintype α₁] [Fintype α₂] [Fintype α₃]
    (v : α₁ ⊕ α₂ ⊕ α₃ → ℂ) (i : Fin 3) :
    vecBlock3Norm v i = match i with
      | 0 => ‖WithLp.toLp 2 (vecBlock30 v)‖ | 1 => ‖WithLp.toLp 2 (vecBlock31 v)‖
      | 2 => ‖WithLp.toLp 2 (vecBlock32 v)‖ := by rfl

/-- Tropical min-plus matrix-vector exponent propagation for $3 \times 3$ block matrices acting
on $3$-block vectors: $(p \odot q)(i) = \min_{k \in \{0, 1, 2\}} (p(i, k) + q(k))$. -/
def tropicalMulVec3 (p : Fin 3 → Fin 3 → ℤ) (q : Fin 3 → ℤ) (i : Fin 3) : ℤ :=
  min (p i 0 + q 0) (min (p i 1 + q 1) (p i 2 + q 2))

theorem tropicalMulVec3_def (p : Fin 3 → Fin 3 → ℤ) (q : Fin 3 → ℤ) (i : Fin 3) :
    tropicalMulVec3 p q i = min (p i 0 + q 0) (min (p i 1 + q 1) (p i 2 + q 2)) := by rfl

@[simp, grind =] theorem tropicalMulVec3_apply (p : Fin 3 → Fin 3 → ℤ) (q : Fin 3 → ℤ)
    (i : Fin 3) :
    tropicalMulVec3 p q i = min (p i 0 + q 0) (min (p i 1 + q 1) (p i 2 + q 2)) := by rfl

private lemma comp_mulVec_sum3
    {α γ₁ γ₂ γ₃ μ : Type*} [Fintype γ₁] [Fintype γ₂] [Fintype γ₃]
    (A : Matrix μ (γ₁ ⊕ γ₂ ⊕ γ₃) ℂ) (v : γ₁ ⊕ γ₂ ⊕ γ₃ → ℂ) (r : α → μ) :
    (A *ᵥ v) ∘ r =
      A.submatrix r Sum.inl *ᵥ vecBlock30 v +
      A.submatrix r (Sum.inr ∘ Sum.inl) *ᵥ vecBlock31 v +
      A.submatrix r (Sum.inr ∘ Sum.inr) *ᵥ vecBlock32 v := by
  ext i
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Pi.add_apply,
    Matrix.submatrix_apply, vecBlock30, vecBlock31, vecBlock32, Fintype.sum_sum_type, add_assoc]

private lemma vecBlock3Norm_row_le {α γ₁ γ₂ γ₃ : Type*}
    [Fintype α] [Fintype γ₁] [Fintype γ₂] [Fintype γ₃]
    (A : Matrix (α₁ ⊕ α₂ ⊕ α₃) (γ₁ ⊕ γ₂ ⊕ γ₃) ℂ) (v : γ₁ ⊕ γ₂ ⊕ γ₃ → ℂ)
    (r : α → α₁ ⊕ α₂ ⊕ α₃) (M₀ : Matrix α γ₁ ℂ) (M₁ : Matrix α γ₂ ℂ) (M₂ : Matrix α γ₃ ℂ)
    (h₀ : ∀ i j, M₀ i j = A (r i) (Sum.inl j))
    (h₁ : ∀ i j, M₁ i j = A (r i) (Sum.inr (Sum.inl j)))
    (h₂ : ∀ i j, M₂ i j = A (r i) (Sum.inr (Sum.inr j))) :
    ‖WithLp.toLp 2 ((A *ᵥ v) ∘ r)‖ ≤
      l2OpNorm M₀ * ‖WithLp.toLp 2 (vecBlock30 v)‖ +
      l2OpNorm M₁ * ‖WithLp.toLp 2 (vecBlock31 v)‖ +
      l2OpNorm M₂ * ‖WithLp.toLp 2 (vecBlock32 v)‖ := by
  have e₀ : M₀ = A.submatrix r Sum.inl := by ext i j; exact h₀ i j
  have e₁ : M₁ = A.submatrix r (Sum.inr ∘ Sum.inl) := by ext i j; exact h₁ i j
  have e₂ : M₂ = A.submatrix r (Sum.inr ∘ Sum.inr) := by ext i j; exact h₂ i j
  subst e₀ e₁ e₂; rw [comp_mulVec_sum3]
  have h12 := (norm_add_le (WithLp.toLp 2 (A.submatrix r Sum.inl *ᵥ vecBlock30 v))
    (WithLp.toLp 2 (A.submatrix r (Sum.inr ∘ Sum.inl) *ᵥ vecBlock31 v))).trans
      (add_le_add (l2OpNorm_mulVec_le _ _) (l2OpNorm_mulVec_le _ _))
  exact (norm_add_le (WithLp.toLp 2 _) (WithLp.toLp 2 _)).trans
    (add_le_add h12 (l2OpNorm_mulVec_le _ _))

section VecScalingLemmas

variable [Fintype α₁] [Fintype α₂] [Fintype α₃]

/-- Nonnegativity of `vecBlock3Norm`. -/
theorem vecBlock3Norm_nonneg (v : α₁ ⊕ α₂ ⊕ α₃ → ℂ) (i : Fin 3) :
    0 ≤ vecBlock3Norm v i := by fin_cases i <;> exact norm_nonneg _

@[simp, grind =] theorem vecBlock3Norm_zero (i : Fin 3) :
    vecBlock3Norm (0 : α₁ ⊕ α₂ ⊕ α₃ → ℂ) i = 0 := by
  fin_cases i <;> simp [vecBlock3Norm, vecBlock30, vecBlock31, vecBlock32]

@[simp, grind =] theorem vecBlock3Norm_neg (v : α₁ ⊕ α₂ ⊕ α₃ → ℂ) (i : Fin 3) :
    vecBlock3Norm (-v) i = vecBlock3Norm v i := by
  fin_cases i <;>
  · simp only [vecBlock3Norm]; rw [← norm_neg]; congr 1; ext k
    simp [vecBlock30, vecBlock31, vecBlock32]

/-- Triangle inequality for `vecBlock3Norm`. -/
theorem vecBlock3Norm_add_le (u v : α₁ ⊕ α₂ ⊕ α₃ → ℂ) (i : Fin 3) :
    vecBlock3Norm (u + v) i ≤ vecBlock3Norm u i + vecBlock3Norm v i := by
  fin_cases i <;> exact norm_add_le (WithLp.toLp 2 _) (WithLp.toLp 2 _)

@[simp, grind =] theorem vecBlock3Norm_smul (c : ℂ) (v : α₁ ⊕ α₂ ⊕ α₃ → ℂ) (i : Fin 3) :
    vecBlock3Norm (c • v) i = ‖c‖ * vecBlock3Norm v i := by
  fin_cases i <;> exact norm_smul c (WithLp.toLp 2 _)

/-- Blockwise $\ell^2$ norm bound for $3 \times 3$ matrix-vector multiplication. -/
theorem vecBlock3Norm_mulVec_le [Fintype β₁] [Fintype β₂] [Fintype β₃]
    (A : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) (v : β₁ ⊕ β₂ ⊕ β₃ → ℂ) (i : Fin 3) :
    vecBlock3Norm (A *ᵥ v) i ≤
      block3Norm A i 0 * vecBlock3Norm v 0 +
      block3Norm A i 1 * vecBlock3Norm v 1 +
      block3Norm A i 2 * vecBlock3Norm v 2 := by
  fin_cases i
  · simpa only [vecBlock3Norm, vecBlock30, vecBlock31, vecBlock32, block3Norm_def] using
      vecBlock3Norm_row_le A v Sum.inl (block300 A) (block301 A) (block302 A)
        (block300_apply A) (block301_apply A) (block302_apply A)
  · simpa only [vecBlock3Norm, vecBlock30, vecBlock31, vecBlock32, block3Norm_def] using
      vecBlock3Norm_row_le A v (Sum.inr ∘ Sum.inl) (block310 A) (block311 A) (block312 A)
        (block310_apply A) (block311_apply A) (block312_apply A)
  · simpa only [vecBlock3Norm, vecBlock30, vecBlock31, vecBlock32, block3Norm_def] using
      vecBlock3Norm_row_le A v (Sum.inr ∘ Sum.inr) (block320 A) (block321 A) (block322 A)
        (block320_apply A) (block321_apply A) (block322_apply A)

/-- Exact block norm under `blockDiag3` matrix-vector multiplication. -/
theorem vecBlock3Norm_blockDiag3_mulVec
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq α₃]
    (s : Fin 3 → ℂ) (v : α₁ ⊕ α₂ ⊕ α₃ → ℂ) (i : Fin 3) :
    vecBlock3Norm (blockDiag3 (s 0) (s 1) (s 2) *ᵥ v) i = ‖s i‖ * vecBlock3Norm v i := by
  fin_cases i <;>
  · simp only [vecBlock3Norm, ← norm_smul]; congr 1; ext k
    simp [blockDiag3_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks,
      Matrix.one_apply, vecBlock30, vecBlock31, vecBlock32]

/-- Low-frequency asymptotic $3$-block vector scaling bound: every block $i \in \{0, 1, 2\}$ of
$v(\omega)$ satisfies $\|v_i(\omega)\|_2 = \mathcal{O}(\omega^{p(i)})$ as $\omega \to 0^+$. -/
def HasVecScaling3 (v : ℝ → (α₁ ⊕ α₂ ⊕ α₃ → ℂ)) (p : Fin 3 → ℤ) : Prop :=
  ∀ i : Fin 3, (fun ω ↦ vecBlock3Norm (v ω) i) =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ p i

theorem hasVecScaling3_def (v : ℝ → (α₁ ⊕ α₂ ⊕ α₃ → ℂ)) (p : Fin 3 → ℤ) :
    HasVecScaling3 v p ↔
      ∀ i : Fin 3,
        (fun ω ↦ vecBlock3Norm (v ω) i) =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ p i := by rfl

@[simp, grind =] theorem hasVecScaling3_iff (v : ℝ → (α₁ ⊕ α₂ ⊕ α₃ → ℂ)) (p : Fin 3 → ℤ) :
    HasVecScaling3 v p ↔
      ∀ i : Fin 3,
        (fun ω ↦ vecBlock3Norm (v ω) i) =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ p i := by rfl

/-- Downward monotonicity of `HasVecScaling3` in the exponent vector. -/
theorem HasVecScaling3.mono {v : ℝ → (α₁ ⊕ α₂ ⊕ α₃ → ℂ)} {p q : Fin 3 → ℤ}
    (hv : HasVecScaling3 v p) (hqp : ∀ i, q i ≤ p i) : HasVecScaling3 v q :=
  fun i ↦ (hv i).trans (isBigO_zpow_of_le (hqp i))

/-- Every $\omega$-independent $3$-block vector has exponent $0$ in every block. -/
theorem HasVecScaling3.const (v₀ : α₁ ⊕ α₂ ⊕ α₃ → ℂ) :
    HasVecScaling3 (fun _ ↦ v₀) (fun _ ↦ 0) := by
  intro i; rw [Asymptotics.isBigO_iff]
  refine ⟨vecBlock3Norm v₀ i, Filter.Eventually.of_forall fun _ ↦ ?_⟩
  simp [Real.norm_of_nonneg (vecBlock3Norm_nonneg v₀ i)]

/-- Addition law for `HasVecScaling3`. -/
theorem HasVecScaling3.add {u v : ℝ → (α₁ ⊕ α₂ ⊕ α₃ → ℂ)} {p q : Fin 3 → ℤ}
    (hu : HasVecScaling3 u p) (hv : HasVecScaling3 v q) :
    HasVecScaling3 (fun ω ↦ u ω + v ω) (fun i ↦ min (p i) (q i)) := fun i ↦
  isBigO_nonneg_of_le (fun _ ↦ vecBlock3Norm_nonneg _ i)
    (fun ω ↦ vecBlock3Norm_add_le (u ω) (v ω) i) (isBigO_zpow_add (hu i) (hv i))

/-- Tropical min-plus matrix-vector multiplication law: if $A(\omega) = \mathcal{O}(\omega^p)$
and $v(\omega) = \mathcal{O}(\omega^q)$, then $(A v)(\omega) = \mathcal{O}(\omega^{p \odot q})$. -/
theorem HasVecScaling3.mulVec [Fintype β₁] [Fintype β₂] [Fintype β₃]
    {A : ℝ → Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ}
    {v : ℝ → (β₁ ⊕ β₂ ⊕ β₃ → ℂ)} {p : Fin 3 → Fin 3 → ℤ} {q : Fin 3 → ℤ}
    (hA : HasBlockScaling3 A p) (hv : HasVecScaling3 v q) :
    HasVecScaling3 (fun ω ↦ A ω *ᵥ v ω) (tropicalMulVec3 p q) := by
  intro i
  have hk (k : Fin 3) : (fun ω ↦ block3Norm (A ω) i k * vecBlock3Norm (v ω) k)
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ (p i k + q k) := by
    simpa [Real.norm_of_nonneg (block3Norm_nonneg (A _) i k)] using
      isBigO_zpow_mul ((hasBlockScaling3_iff A p).mp hA i k) (hv k)
  exact isBigO_nonneg_of_le (fun _ ↦ vecBlock3Norm_nonneg _ i)
    (fun ω ↦ vecBlock3Norm_mulVec_le (A ω) (v ω) i)
    (by simpa [tropicalMulVec3, add_assoc] using
      isBigO_zpow_add (hk 0) (isBigO_zpow_add (hk 1) (hk 2)))

/-- Diagonal block rescaling law for $3$-block vectors: multiplying $v(\omega)$ by
$\mathrm{diag}(s_0(\omega) I, s_1(\omega) I, s_2(\omega) I)$ shifts block $i$ by $a_i$. -/
theorem HasVecScaling3.blockDiag3_mulVec
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq α₃]
    {s : Fin 3 → ℝ → ℂ} {v : ℝ → (α₁ ⊕ α₂ ⊕ α₃ → ℂ)} {a p : Fin 3 → ℤ}
    (hs : ∀ i, s i =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ a i)
    (hv : HasVecScaling3 v p) :
    HasVecScaling3 (fun ω ↦ blockDiag3 (s 0 ω) (s 1 ω) (s 2 ω) *ᵥ v ω) (fun i ↦ a i + p i) := by
  intro i
  rw [show (fun ω ↦ vecBlock3Norm (blockDiag3 (s 0 ω) (s 1 ω) (s 2 ω) *ᵥ v ω) i) =
      fun ω ↦ ‖s i ω‖ * vecBlock3Norm (v ω) i from
    funext fun ω ↦ vecBlock3Norm_blockDiag3_mulVec (fun k ↦ s k ω) (v ω) i]
  exact isBigO_zpow_mul (hs i) (hv i)

/-- Left multiplication of a $3$-block vector by an $\omega$-independent block lower-triangular
matrix $L$ propagates exponents by cumulative minimum $\min_{k \le i} p(k)$. -/
theorem HasVecScaling3.const_blockLowerTri_mulVec
    [Fintype β₁] [Fintype β₂] [Fintype β₃]
    {L : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ}
    (h01 : block301 L = 0) (h02 : block302 L = 0) (h12 : block312 L = 0)
    {v : ℝ → (β₁ ⊕ β₂ ⊕ β₃ → ℂ)} {p : Fin 3 → ℤ} (hv : HasVecScaling3 v p) :
    HasVecScaling3 (fun ω ↦ L *ᵥ v ω)
      (fun i ↦ match i with
        | 0 => p 0 | 1 => min (p 0) (p 1) | 2 => min (p 0) (min (p 1) (p 2))) := by
  intro i
  have hL (k : Fin 3) : (fun ω ↦ block3Norm L i k * vecBlock3Norm (v ω) k)
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ p k := (hv k).const_mul_left (block3Norm L i k)
  fin_cases i
  · exact isBigO_nonneg_of_le (fun _ ↦ vecBlock3Norm_nonneg _ 0) (fun ω ↦ by
      simpa [block3Norm_def, h01, h02] using vecBlock3Norm_mulVec_le L (v ω) 0) (hL 0)
  · exact isBigO_nonneg_of_le (fun _ ↦ vecBlock3Norm_nonneg _ 1) (fun ω ↦ by
      simpa [block3Norm_def, h12] using vecBlock3Norm_mulVec_le L (v ω) 1)
      (isBigO_zpow_add (hL 0) (hL 1))
  · exact isBigO_nonneg_of_le (fun _ ↦ vecBlock3Norm_nonneg _ 2)
      (fun ω ↦ vecBlock3Norm_mulVec_le L (v ω) 2)
      (by simpa [add_assoc] using isBigO_zpow_add (hL 0) (isBigO_zpow_add (hL 1) (hL 2)))

/-- Left multiplication of a $3$-block vector by an $\omega$-independent block
anti-lower-triangular matrix $L$ (`block300 L = 0`, `block301 L = 0`, `block310 L = 0`)
propagates exponents by the suffix minimum $\min_{k \ge 2 - i} p(k)$. -/
theorem HasVecScaling3.const_blockAntiLowerTri_mulVec
    [Fintype β₁] [Fintype β₂] [Fintype β₃]
    {L : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ}
    (h00 : block300 L = 0) (h01 : block301 L = 0) (h10 : block310 L = 0)
    {v : ℝ → (β₁ ⊕ β₂ ⊕ β₃ → ℂ)} {p : Fin 3 → ℤ} (hv : HasVecScaling3 v p) :
    HasVecScaling3 (fun ω ↦ L *ᵥ v ω)
      (fun i ↦ match i with
        | 0 => p 2 | 1 => min (p 1) (p 2) | 2 => min (p 0) (min (p 1) (p 2))) := by
  intro i
  have hL (k : Fin 3) : (fun ω ↦ block3Norm L i k * vecBlock3Norm (v ω) k)
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ p k := (hv k).const_mul_left (block3Norm L i k)
  fin_cases i
  · exact isBigO_nonneg_of_le (fun _ ↦ vecBlock3Norm_nonneg _ 0) (fun ω ↦ by
      simpa [block3Norm_def, h00, h01] using vecBlock3Norm_mulVec_le L (v ω) 0) (hL 2)
  · exact isBigO_nonneg_of_le (fun _ ↦ vecBlock3Norm_nonneg _ 1) (fun ω ↦ by
      simpa [block3Norm_def, h10] using vecBlock3Norm_mulVec_le L (v ω) 1)
      (isBigO_zpow_add (hL 1) (hL 2))
  · exact isBigO_nonneg_of_le (fun _ ↦ vecBlock3Norm_nonneg _ 2)
      (fun ω ↦ vecBlock3Norm_mulVec_le L (v ω) 2)
      (by simpa [add_assoc] using isBigO_zpow_add (hL 0) (isBigO_zpow_add (hL 1) (hL 2)))

/-- Static-limit convergence for $3$-block vectors: if $v(\omega) = v_0 + r(\omega)$ with
$r(\omega) = \mathcal{O}(\omega^p)$ and $p(i) \ge 1$ for all $i$, then $v(\omega) \to v_0$ as
$\omega \to 0^+$. -/
theorem HasVecScaling3.tendsto_of_pos
    {v r : ℝ → (α₁ ⊕ α₂ ⊕ α₃ → ℂ)} {v₀ : α₁ ⊕ α₂ ⊕ α₃ → ℂ} {p : Fin 3 → ℤ}
    (hr : HasVecScaling3 r p) (hp : ∀ i, 1 ≤ p i) (hEq : ∀ ω, v ω = v₀ + r ω) :
    Tendsto v (nhdsWithin 0 (Set.Ioi 0)) (nhds v₀) := by
  have hr0 : Tendsto r (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [tendsto_pi_nhds]; intro i
    rw [show (0 : α₁ ⊕ α₂ ⊕ α₃ → ℂ) i = 0 from rfl, tendsto_zero_iff_norm_tendsto_zero]
    rcases i with i₁ | i₂ | i₃
    · exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun ω ↦ PiLp.norm_apply_le (WithLp.toLp 2 (vecBlock30 (r ω))) i₁)
        (tendsto_zero_of_isBigO_zpow (hr 0) (hp 0))
    · exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun ω ↦ PiLp.norm_apply_le (WithLp.toLp 2 (vecBlock31 (r ω))) i₂)
        (tendsto_zero_of_isBigO_zpow (hr 1) (hp 1))
    · exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun ω ↦ PiLp.norm_apply_le (WithLp.toLp 2 (vecBlock32 (r ω))) i₃)
        (tendsto_zero_of_isBigO_zpow (hr 2) (hp 2))
  simpa using ((tendsto_const_nhds (x := v₀)).add hr0).congr fun ω ↦ (hEq ω).symm

end VecScalingLemmas

end HasVecScaling3

/-! ### Low-frequency scaling for $2$-block vectors of $3$-block vectors -/

section HasVecScaling2x3

variable {α₁ α₂ α₃ β₁ β₂ β₃ : Type*}

/-- Extracts block $r \in \{0, 1\}$ of a $2$-block complex vector with identical block types. -/
def vecBlock2 {μ : Type*} (v : μ ⊕ μ → ℂ) (r : Fin 2) : μ → ℂ :=
  match r with | 0 => v ∘ Sum.inl | 1 => v ∘ Sum.inr

theorem vecBlock2_def {μ : Type*} (v : μ ⊕ μ → ℂ) (r : Fin 2) :
    vecBlock2 v r = match r with | 0 => v ∘ Sum.inl | 1 => v ∘ Sum.inr := by rfl

@[simp, grind =] theorem vecBlock2_zero {μ : Type*} (v : μ ⊕ μ → ℂ) :
    vecBlock2 v 0 = v ∘ Sum.inl := by rfl

@[simp, grind =] theorem vecBlock2_one {μ : Type*} (v : μ ⊕ μ → ℂ) :
    vecBlock2 v 1 = v ∘ Sum.inr := by rfl

@[simp, grind =] theorem vecBlock2_fromBlocks_mulVec {μ γ : Type*} [Fintype γ]
    (L₀ L₁ : Matrix μ γ ℂ) (v : γ ⊕ γ → ℂ) (r : Fin 2) :
    vecBlock2 (Matrix.fromBlocks L₀ 0 0 L₁ *ᵥ v) r =
      (match r with | 0 => L₀ | 1 => L₁) *ᵥ vecBlock2 v r := by
  fin_cases r <;>
  · ext i; simp [vecBlock2, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks]

/-- Blockwise matrix-vector product expansion for `vecBlock2`. -/
theorem vecBlock2_mulVec {μ ν : Type*} [Fintype ν]
    (A : Matrix (μ ⊕ μ) (ν ⊕ ν) ℂ) (v : ν ⊕ ν → ℂ) (r : Fin 2) :
    vecBlock2 (A *ᵥ v) r = block2 A r 0 *ᵥ vecBlock2 v 0 + block2 A r 1 *ᵥ vecBlock2 v 1 := by
  fin_cases r <;>
  · ext i; simp [vecBlock2, block2, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

variable [Fintype α₁] [Fintype α₂] [Fintype α₃]

/-- Low-frequency asymptotic scaling bound for a $2$-block vector of $3$-block complex vectors:
each outer block $r \in \{0, 1\}$ satisfies `HasVecScaling3` with exponent vector `p r`. -/
def HasVecScaling2x3
    (v : ℝ → ((α₁ ⊕ α₂ ⊕ α₃) ⊕ (α₁ ⊕ α₂ ⊕ α₃) → ℂ)) (p : Fin 2 → Fin 3 → ℤ) : Prop :=
  ∀ r : Fin 2, HasVecScaling3 (fun ω ↦ vecBlock2 (v ω) r) (p r)

theorem hasVecScaling2x3_def
    (v : ℝ → ((α₁ ⊕ α₂ ⊕ α₃) ⊕ (α₁ ⊕ α₂ ⊕ α₃) → ℂ)) (p : Fin 2 → Fin 3 → ℤ) :
    HasVecScaling2x3 v p ↔
      ∀ r : Fin 2, HasVecScaling3 (fun ω ↦ vecBlock2 (v ω) r) (p r) := by rfl

@[simp, grind =] theorem hasVecScaling2x3_iff
    (v : ℝ → ((α₁ ⊕ α₂ ⊕ α₃) ⊕ (α₁ ⊕ α₂ ⊕ α₃) → ℂ)) (p : Fin 2 → Fin 3 → ℤ) :
    HasVecScaling2x3 v p ↔
      ∀ r : Fin 2, HasVecScaling3 (fun ω ↦ vecBlock2 (v ω) r) (p r) := by rfl

/-- Downward monotonicity of `HasVecScaling2x3` in the exponent matrix. -/
theorem HasVecScaling2x3.mono
    {v : ℝ → ((α₁ ⊕ α₂ ⊕ α₃) ⊕ (α₁ ⊕ α₂ ⊕ α₃) → ℂ)} {p q : Fin 2 → Fin 3 → ℤ}
    (hv : HasVecScaling2x3 v p) (hqp : ∀ r i, q r i ≤ p r i) : HasVecScaling2x3 v q :=
  fun r ↦ (hv r).mono (hqp r)

/-- Addition law for `HasVecScaling2x3`. -/
theorem HasVecScaling2x3.add
    {u v : ℝ → ((α₁ ⊕ α₂ ⊕ α₃) ⊕ (α₁ ⊕ α₂ ⊕ α₃) → ℂ)} {p q : Fin 2 → Fin 3 → ℤ}
    (hu : HasVecScaling2x3 u p) (hv : HasVecScaling2x3 v q) :
    HasVecScaling2x3 (fun ω ↦ u ω + v ω) (fun r i ↦ min (p r i) (q r i)) := by
  intro r
  rw [show (fun ω ↦ vecBlock2 (u ω + v ω) r) = fun ω ↦ vecBlock2 (u ω) r + vecBlock2 (v ω) r
    from funext fun _ ↦ by fin_cases r <;> rfl]
  exact (hu r).add (hv r)

/-- Tropical min-plus matrix-vector multiplication law for `HasVecScaling2x3`. -/
theorem HasVecScaling2x3.mulVec [Fintype β₁] [Fintype β₂] [Fintype β₃]
    {A : ℝ → Matrix ((α₁ ⊕ α₂ ⊕ α₃) ⊕ (α₁ ⊕ α₂ ⊕ α₃))
      ((β₁ ⊕ β₂ ⊕ β₃) ⊕ (β₁ ⊕ β₂ ⊕ β₃)) ℂ}
    {v : ℝ → ((β₁ ⊕ β₂ ⊕ β₃) ⊕ (β₁ ⊕ β₂ ⊕ β₃) → ℂ)}
    {p : Fin 2 → Fin 2 → Fin 3 → Fin 3 → ℤ} {q : Fin 2 → Fin 3 → ℤ}
    (hA : HasBlockScaling2x3 A p) (hv : HasVecScaling2x3 v q) :
    HasVecScaling2x3 (fun ω ↦ A ω *ᵥ v ω)
      (fun r i ↦ min (tropicalMulVec3 (p r 0) (q 0) i)
        (tropicalMulVec3 (p r 1) (q 1) i)) := by
  intro r
  rw [show (fun ω ↦ vecBlock2 (A ω *ᵥ v ω) r) =
      fun ω ↦ block2 (A ω) r 0 *ᵥ vecBlock2 (v ω) 0 + block2 (A ω) r 1 *ᵥ vecBlock2 (v ω) 1
    from funext fun ω ↦ vecBlock2_mulVec (A ω) (v ω) r]
  exact (HasVecScaling3.mulVec (hA r 0) (hv 0)).add (HasVecScaling3.mulVec (hA r 1) (hv 1))

/-- Left diagonal block rescaling law for `HasVecScaling2x3`. -/
theorem HasVecScaling2x3.blockDiag2x3_mulVec
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq α₃]
    {s : Fin 2 → Fin 3 → ℝ → ℂ}
    {v : ℝ → ((α₁ ⊕ α₂ ⊕ α₃) ⊕ (α₁ ⊕ α₂ ⊕ α₃) → ℂ)}
    {a p : Fin 2 → Fin 3 → ℤ}
    (hs : ∀ r i, s r i =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ a r i)
    (hv : HasVecScaling2x3 v p) :
    HasVecScaling2x3 (fun ω ↦ blockDiag2x3 (fun r i ↦ s r i ω) *ᵥ v ω)
      (fun r i ↦ a r i + p r i) := by
  intro r
  rw [show (fun ω ↦ vecBlock2 (blockDiag2x3 (fun r i ↦ s r i ω) *ᵥ v ω) r) =
      fun ω ↦ blockDiag3 (s r 0 ω) (s r 1 ω) (s r 2 ω) *ᵥ vecBlock2 (v ω) r from
    funext fun ω ↦ by rw [blockDiag2x3_def, vecBlock2_fromBlocks_mulVec]; fin_cases r <;> rfl]
  exact (hv r).blockDiag3_mulVec (hs r)

/-- Left multiplication of a $2$-block vector by an $\omega$-independent $2 \times 2$
block-diagonal matrix $\mathrm{diag}(L_0, L_1)$ with $3 \times 3$ block lower-triangular
diagonal blocks $L_0, L_1$. -/
theorem HasVecScaling2x3.const_diagBlockLowerTri_mulVec
    {γ₁ γ₂ γ₃ : Type*} [Fintype γ₁] [Fintype γ₂] [Fintype γ₃]
    {L₀ L₁ : Matrix (α₁ ⊕ α₂ ⊕ α₃) (γ₁ ⊕ γ₂ ⊕ γ₃) ℂ}
    (hL₀01 : block301 L₀ = 0) (hL₀02 : block302 L₀ = 0) (hL₀12 : block312 L₀ = 0)
    (hL₁01 : block301 L₁ = 0) (hL₁02 : block302 L₁ = 0) (hL₁12 : block312 L₁ = 0)
    {v : ℝ → ((γ₁ ⊕ γ₂ ⊕ γ₃) ⊕ (γ₁ ⊕ γ₂ ⊕ γ₃) → ℂ)} {p : Fin 2 → Fin 3 → ℤ}
    (hv : HasVecScaling2x3 v p) :
    HasVecScaling2x3 (fun ω ↦ Matrix.fromBlocks L₀ 0 0 L₁ *ᵥ v ω)
      (fun r i ↦ match i with
        | 0 => p r 0 | 1 => min (p r 0) (p r 1) | 2 => min (p r 0) (min (p r 1) (p r 2))) := by
  intro r
  rw [show (fun ω ↦ vecBlock2 (Matrix.fromBlocks L₀ 0 0 L₁ *ᵥ v ω) r) =
      fun ω ↦ (match r with | 0 => L₀ | 1 => L₁) *ᵥ vecBlock2 (v ω) r from
    funext fun ω ↦ vecBlock2_fromBlocks_mulVec L₀ L₁ (v ω) r]
  fin_cases r
  · exact (hv 0).const_blockLowerTri_mulVec hL₀01 hL₀02 hL₀12
  · exact (hv 1).const_blockLowerTri_mulVec hL₁01 hL₁02 hL₁12

/-- Static-limit convergence for $2$-block vectors of $3$-block vectors: if
$v(\omega) = v_0 + r(\omega)$ with $r(\omega) = \mathcal{O}(\omega^p)$ and $p(r, i) \ge 1$ for
all $r, i$, then $v(\omega) \to v_0$ as $\omega \to 0^+$. -/
theorem HasVecScaling2x3.tendsto_of_pos
    {v r : ℝ → ((α₁ ⊕ α₂ ⊕ α₃) ⊕ (α₁ ⊕ α₂ ⊕ α₃) → ℂ)}
    {v₀ : (α₁ ⊕ α₂ ⊕ α₃) ⊕ (α₁ ⊕ α₂ ⊕ α₃) → ℂ} {p : Fin 2 → Fin 3 → ℤ}
    (hr : HasVecScaling2x3 r p) (hp : ∀ r i, 1 ≤ p r i) (hEq : ∀ ω, v ω = v₀ + r ω) :
    Tendsto v (nhdsWithin 0 (Set.Ioi 0)) (nhds v₀) := by
  have h0 := (hr 0).tendsto_of_pos (hp 0) fun _ ↦ (zero_add _).symm
  have h1 := (hr 1).tendsto_of_pos (hp 1) fun _ ↦ (zero_add _).symm
  have hr0 : Tendsto r (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [tendsto_pi_nhds]; rintro (i₀ | i₁)
    · exact tendsto_pi_nhds.mp h0 i₀
    · exact tendsto_pi_nhds.mp h1 i₁
  simpa using ((tendsto_const_nhds (x := v₀)).add hr0).congr fun ω ↦ (hEq ω).symm

end HasVecScaling2x3

end BoundaryElement
