/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Dynamics.LinearDynamics.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Algebra.UniformFilterBasis
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Köthe Sequence Spaces $\lambda_p(A, J)$

Index-polymorphic Köthe sequence spaces $\lambda_p(A, J)$ for $p \in \{0\} \cup [1, \infty)$ over
an arbitrary index type $J$ and scalar field `[RCLike 𝕜]`, realized directly as projective limits
of the canonical Banach step spaces $C_0(J, \mathbb{K})$ ($p = 0$) and $\ell^p(J, \mathbb{K})$
($1 \le p < \infty$).

## Main declarations

- `KotheSeqSpace.IsKotheMatrix`, `KotheSeqSpace.support`, `KotheSeqSpace.support_mono`,
  `KotheSeqSpace.iUnion_support_eq_univ`: Köthe matrices on an arbitrary index type $J$ and their
  column supports $I_k = \{j \in J \mid 0 < A_{j, k}\}$.
- `KotheSeqSpace.IsKotheSeq`, `KotheSeqSpace`, `KotheSeqSpace.ValidParams`: the Köthe sequence
  space $\lambda_p(A, J)$ as a dedicated carrier structure with canonical `UniformSpace`,
  `IsUniformAddGroup`, `T2Space`, `CompleteSpace`, and `IsFrechetSpace 𝕜` instances.
- `KotheSeqSpace.seminorm`, `KotheSeqSpace.seminorm_eq_iSup`, `KotheSeqSpace.seminorm_eq_tsum`,
  `KotheSeqSpace.monotone_seminorm`, `KotheSeqSpace.withSeminorms`,
  `KotheSeqSpace.isDirectedSeminormFamily`: the generating seminorm sequence on $\lambda_p(A, J)$.
- `KotheSeqSpace.coordCLM`, `KotheSeqSpace.norm_coord_mul_le_seminorm`,
  `KotheSeqSpace.single`, `KotheSeqSpace.seminorm_single`, `KotheSeqSpace.hasSum_single`,
  `KotheSeqSpace.restrict`: coordinate functionals, canonical unit vectors, unconditional
  coordinate expansion, and contractive coordinate cutoff projections.
- `KotheSeqSpace.constOneMatrix`, `KotheSeqSpace.natRapidlyDecreasingMatrix`,
  `KotheSeqSpace.equivC0`, `KotheSeqSpace.equivLp`, `KotheSeqSpace.rapidlyDecreasingMatrix`,
  `KotheSeqSpace.halfPlaneMatrix`, `KotheSeqSpace.negHalfPlaneMatrix`: standard Köthe matrices and
  canonical topological linear isomorphisms $\lambda_0(1, J) \simeq_L C_0(J, \mathbb{K})$ and
  $\lambda_p(1, J) \simeq_L \ell^p(J, \mathbb{K})$.

## References

* T. J. Sullivan, *Hille's theorem for Bochner integrals of functions with values in locally
  convex spaces*, arXiv:2401.01845 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped BigOperators ENNReal NNReal ZeroAtInfty

namespace KotheSeqSpace

/-! ### Köthe matrices and column supports -/

section KotheMatrix

/-- A **Köthe matrix** on an index type `J` is a family `A : J → ℕ → ℝ` of nonnegative entries
that is monotone nondecreasing in the seminorm index `k : ℕ` and strictly positive for at least
one `k` in every row `j : J`. -/
@[expose]
def IsKotheMatrix {J : Type*} (A : J → ℕ → ℝ) : Prop :=
  (∀ j k, 0 ≤ A j k) ∧ (∀ j, Monotone (A j)) ∧ (∀ j, ∃ k, 0 < A j k)

/-- Definitional unfolding of `KotheSeqSpace.IsKotheMatrix`. -/
theorem isKotheMatrix_def {J : Type*} (A : J → ℕ → ℝ) :
    IsKotheMatrix A = ((∀ j k, 0 ≤ A j k) ∧ (∀ j, Monotone (A j)) ∧ (∀ j, ∃ k, 0 < A j k)) := rfl

@[simp, grind =]
theorem isKotheMatrix_iff {J : Type*} {A : J → ℕ → ℝ} :
    IsKotheMatrix A ↔ (∀ j k, 0 ≤ A j k) ∧ (∀ j, Monotone (A j)) ∧ (∀ j, ∃ k, 0 < A j k) :=
  Iff.rfl

/-- Every entry of a Köthe matrix is nonnegative. -/
theorem IsKotheMatrix.nonneg {J : Type*} {A : J → ℕ → ℝ} (hA : IsKotheMatrix A) (j : J) (k : ℕ) :
    0 ≤ A j k := hA.1 j k

/-- Every row `A j` of a Köthe matrix is monotone nondecreasing in `k : ℕ`. -/
theorem IsKotheMatrix.monotone {J : Type*} {A : J → ℕ → ℝ} (hA : IsKotheMatrix A) (j : J) :
    Monotone (A j) := hA.2.1 j

/-- Every row `A j` of a Köthe matrix has a strictly positive entry `0 < A j k`. -/
theorem IsKotheMatrix.exists_pos {J : Type*} {A : J → ℕ → ℝ} (hA : IsKotheMatrix A) (j : J) :
    ∃ k : ℕ, 0 < A j k := hA.2.2 j

/-- The **column support** `I_k = {j : J | 0 < A j k}` of a matrix `A : J → ℕ → ℝ` at `k : ℕ`. -/
@[expose]
def support {J : Type*} (A : J → ℕ → ℝ) (k : ℕ) : Set J := {j : J | 0 < A j k}

/-- Definitional unfolding of `KotheSeqSpace.support`. -/
theorem support_def {J : Type*} (A : J → ℕ → ℝ) (k : ℕ) : support A k = {j : J | 0 < A j k} := rfl

@[simp, grind =]
theorem mem_support_iff {J : Type*} {A : J → ℕ → ℝ} {k : ℕ} {j : J} :
    j ∈ support A k ↔ 0 < A j k := Iff.rfl

/-- For a Köthe matrix `A`, `j ∈ support A k` if and only if `A j k ≠ 0`. -/
theorem mem_support_iff_ne_zero {J : Type*} {A : J → ℕ → ℝ} (hA : IsKotheMatrix A) {k : ℕ}
    {j : J} : j ∈ support A k ↔ A j k ≠ 0 :=
  ⟨fun h ↦ ne_of_gt h, fun h ↦ lt_of_le_of_ne (hA.nonneg j k) h.symm⟩

/-- For a Köthe matrix `A`, the column supports `support A k` are monotone nondecreasing in `k`. -/
theorem support_mono {J : Type*} {A : J → ℕ → ℝ} (hA : IsKotheMatrix A) : Monotone (support A) :=
  fun _ _ hkm _ hj ↦ lt_of_lt_of_le hj (hA.monotone _ hkm)

/-- For a Köthe matrix `A`, the union of all column supports covers the entire index type `J`. -/
theorem iUnion_support_eq_univ {J : Type*} {A : J → ℕ → ℝ} (hA : IsKotheMatrix A) :
    ⋃ k : ℕ, support A k = Set.univ := by
  ext j; simp only [Set.mem_iUnion, mem_support_iff, Set.mem_univ, iff_true]; exact hA.exists_pos j

end KotheMatrix

/-! ### Membership predicate and Köthe sequence space carrier -/

section Carrier

/-- Membership predicate `IsKotheSeq 𝕜 A p x` for a scalar family `x : J → 𝕜` to belong to the
Köthe sequence space $\lambda_p(A, J)$:
- when `p = 0`, `j ↦ ‖x j‖ * A j k` vanishes along `cofinite` for every `k : ℕ`;
- when `p ≠ 0` (used for `1 ≤ p`), `j ↦ (‖x j‖ * A j k) ^ p` is summable for every `k : ℕ`. -/
@[expose]
def IsKotheSeq (𝕜 : Type*) [RCLike 𝕜] {J : Type*} (A : J → ℕ → ℝ) (p : ℝ) (x : J → 𝕜) : Prop :=
  if p = 0 then ∀ k : ℕ, Tendsto (fun j : J ↦ ‖x j‖ * A j k) cofinite (𝓝 0)
  else ∀ k : ℕ, Summable (fun j : J ↦ (‖x j‖ * A j k) ^ p)

/-- Definitional unfolding of `KotheSeqSpace.IsKotheSeq`. -/
theorem isKotheSeq_def (𝕜 : Type*) [RCLike 𝕜] {J : Type*} (A : J → ℕ → ℝ) (p : ℝ) (x : J → 𝕜) :
    IsKotheSeq 𝕜 A p x =
      (if p = 0 then ∀ k : ℕ, Tendsto (fun j : J ↦ ‖x j‖ * A j k) cofinite (𝓝 0)
      else ∀ k : ℕ, Summable (fun j : J ↦ (‖x j‖ * A j k) ^ p)) := rfl

theorem isKotheSeq_zero_iff {𝕜 J : Type*} [RCLike 𝕜] {A : J → ℕ → ℝ} {x : J → 𝕜} :
    IsKotheSeq 𝕜 A 0 x ↔ ∀ k : ℕ, Tendsto (fun j : J ↦ ‖x j‖ * A j k) cofinite (𝓝 0) := by
  simp [IsKotheSeq]

theorem isKotheSeq_of_ne_zero_iff {𝕜 J : Type*} [RCLike 𝕜] {A : J → ℕ → ℝ} {p : ℝ} (hp : p ≠ 0)
    {x : J → 𝕜} : IsKotheSeq 𝕜 A p x ↔ ∀ k : ℕ, Summable (fun j : J ↦ (‖x j‖ * A j k) ^ p) := by
  simp [IsKotheSeq, hp]

theorem isKotheSeq_of_one_le_iff {𝕜 J : Type*} [RCLike 𝕜] {A : J → ℕ → ℝ} {p : ℝ} (hp : 1 ≤ p)
    {x : J → 𝕜} : IsKotheSeq 𝕜 A p x ↔ ∀ k : ℕ, Summable (fun j : J ↦ (‖x j‖ * A j k) ^ p) :=
  isKotheSeq_of_ne_zero_iff (by linarith)

/-- When `0 ≤ a`, `‖(a : 𝕜) * z‖ = ‖z‖ * a`. -/
private lemma norm_ofReal_mul_eq {𝕜 : Type*} [RCLike 𝕜] {a : ℝ} (ha : 0 ≤ a) (z : 𝕜) :
    ‖(a : 𝕜) * z‖ = ‖z‖ * a := by
  rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg ha, mul_comm]

/-- The **Köthe sequence space** $\lambda_p(A, J)$ over `[RCLike 𝕜]`, an index type `J`, a matrix
`A : J → ℕ → ℝ`, and an exponent `p : ℝ` (intended for `p = 0` or `1 ≤ p`), bundled as a dedicated
wrapper structure around `toFun : J → 𝕜` and `mem : IsKotheSeq 𝕜 A p toFun`. -/
@[ext]
structure _root_.KotheSeqSpace (𝕜 : Type*) [RCLike 𝕜] {J : Type*} (A : J → ℕ → ℝ) (p : ℝ) where
  /-- The underlying scalar family `J → 𝕜`. -/
  toFun : J → 𝕜
  /-- Proof that `toFun` satisfies the Köthe sequence membership condition. -/
  mem : IsKotheSeq 𝕜 A p toFun

/-- Coercion of a `KotheSeqSpace 𝕜 A p` element to its underlying function `J → 𝕜`. -/
instance instCoeFun {𝕜 J : Type*} [RCLike 𝕜] {A : J → ℕ → ℝ} {p : ℝ} :
    CoeFun (KotheSeqSpace 𝕜 A p) (fun _ ↦ J → 𝕜) := ⟨KotheSeqSpace.toFun⟩

@[simp]
theorem coe_mk {𝕜 J : Type*} [RCLike 𝕜] {A : J → ℕ → ℝ} {p : ℝ} (f : J → 𝕜)
    (hf : IsKotheSeq 𝕜 A p f) : ⇑(KotheSeqSpace.mk f hf : KotheSeqSpace 𝕜 A p) = f := rfl

/-- Coordinatewise extensionality for elements of `KotheSeqSpace 𝕜 A p`. -/
theorem ext_of_forall {𝕜 J : Type*} [RCLike 𝕜] {A : J → ℕ → ℝ} {p : ℝ}
    {x y : KotheSeqSpace 𝕜 A p} (h : ∀ j : J, x j = y j) : x = y :=
  KotheSeqSpace.ext (funext h)

/-- For `0 ≤ A j k`, weighted convergence in `𝕜` is equivalent to norm-weighted convergence
(`IsKotheSeq` helper). -/
theorem tendsto_weighted_of_isKotheSeq {𝕜 J : Type*} [RCLike 𝕜] {A : J → ℕ → ℝ}
    (hA : ∀ j k, 0 ≤ A j k) (k : ℕ) {x : J → 𝕜} (hx : IsKotheSeq 𝕜 A 0 x) :
    Tendsto (fun j : J ↦ (A j k : 𝕜) * x j) cofinite (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [norm_ofReal_mul_eq (hA _ k)] using isKotheSeq_zero_iff.mp hx k

/-- For `1 ≤ p` and `0 ≤ A j k`, `IsKotheSeq 𝕜 A p x` yields `Memℓp` of the `k`-th weighted
sequence. -/
theorem memℓp_weighted_of_isKotheSeq {𝕜 J : Type*} [RCLike 𝕜] {A : J → ℕ → ℝ}
    (hA : ∀ j k, 0 ≤ A j k) {p : ℝ} (hp : 1 ≤ p) (k : ℕ) {x : J → 𝕜} (hx : IsKotheSeq 𝕜 A p x) :
    Memℓp (fun j : J ↦ (A j k : 𝕜) * x j) (ENNReal.ofReal p) := by
  have hp0 : 0 < p := by linarith
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  rw [memℓp_gen_iff (by rwa [htoReal]), htoReal]
  simpa only [norm_ofReal_mul_eq (hA _ k)] using (isKotheSeq_of_one_le_iff hp).mp hx k

end Carrier

/-! ### Algebraic structure on `KotheSeqSpace` -/

section Structure

variable {𝕜 J : Type*} [RCLike 𝕜] {A : J → ℕ → ℝ} {p : ℝ}

/-- The zero sequence lies in `KotheSeqSpace 𝕜 A p` for `p = 0 ∨ 1 ≤ p`. -/
theorem isKotheSeq_zero_vec (hp : p = 0 ∨ 1 ≤ p) : IsKotheSeq 𝕜 A p (0 : J → 𝕜) := by
  rcases hp with rfl | hp1
  · rw [isKotheSeq_zero_iff]
    exact fun _ ↦ by simpa only [Pi.zero_apply, norm_zero, zero_mul] using tendsto_const_nhds
  · rw [isKotheSeq_of_one_le_iff hp1]
    have hp0 : p ≠ 0 := by linarith
    exact fun _ ↦ by
      simpa only [Pi.zero_apply, norm_zero, zero_mul, Real.zero_rpow hp0] using summable_zero

/-- `IsKotheSeq` is closed under pointwise addition when `A ≥ 0` and `p = 0 ∨ 1 ≤ p`. -/
theorem isKotheSeq_add (hA : ∀ j k, 0 ≤ A j k) (hp : p = 0 ∨ 1 ≤ p)
    {x y : J → 𝕜} (hx : IsKotheSeq 𝕜 A p x) (hy : IsKotheSeq 𝕜 A p y) :
    IsKotheSeq 𝕜 A p (x + y) := by
  rcases hp with rfl | hp1
  · rw [isKotheSeq_zero_iff]; intro k
    have hsum := (tendsto_weighted_of_isKotheSeq hA k hx).add
      (tendsto_weighted_of_isKotheSeq hA k hy)
    rw [add_zero] at hsum
    have hsum' := tendsto_zero_iff_norm_tendsto_zero.mp
      (hsum.congr fun j ↦ (mul_add (A j k : 𝕜) (x j) (y j)).symm)
    exact hsum'.congr fun j ↦ norm_ofReal_mul_eq (hA j k) _
  · rw [isKotheSeq_of_one_le_iff hp1]; intro k
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp1⟩
    have hadd := (memℓp_weighted_of_isKotheSeq hA hp1 k hx).add
      (memℓp_weighted_of_isKotheSeq hA hp1 k hy)
    have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (by linarith)
    have hsum := (memℓp_gen_iff (by rw [htoReal]; linarith)).mp hadd
    rw [htoReal] at hsum
    refine hsum.congr fun j ↦ ?_
    simp only [Pi.add_apply, ← mul_add, norm_ofReal_mul_eq (hA j k)]

/-- `IsKotheSeq` is closed under negation. -/
theorem isKotheSeq_neg {x : J → 𝕜} (hx : IsKotheSeq 𝕜 A p x) : IsKotheSeq 𝕜 A p (-x) := by
  by_cases hp0 : p = 0
  · subst hp0; rw [isKotheSeq_zero_iff] at hx ⊢; simpa only [Pi.neg_apply, norm_neg] using hx
  · rw [isKotheSeq_of_ne_zero_iff hp0] at hx ⊢; simpa only [Pi.neg_apply, norm_neg] using hx

/-- `IsKotheSeq` is closed under pointwise subtraction when `A ≥ 0` and `p = 0 ∨ 1 ≤ p`. -/
theorem isKotheSeq_sub (hA : ∀ j k, 0 ≤ A j k) (hp : p = 0 ∨ 1 ≤ p)
    {x y : J → 𝕜} (hx : IsKotheSeq 𝕜 A p x) (hy : IsKotheSeq 𝕜 A p y) :
    IsKotheSeq 𝕜 A p (x - y) := by
  rw [sub_eq_add_neg]; exact isKotheSeq_add hA hp hx (isKotheSeq_neg hy)

/-- `IsKotheSeq` is closed under scalar multiplication when `A ≥ 0` and `p = 0 ∨ 1 ≤ p`. -/
theorem isKotheSeq_smul {R : Type*} [Semiring R] [Module R 𝕜] [IsScalarTower R 𝕜 𝕜]
    (hA : ∀ j k, 0 ≤ A j k) (hp : p = 0 ∨ 1 ≤ p) (r : R) {x : J → 𝕜} (hx : IsKotheSeq 𝕜 A p x) :
    IsKotheSeq 𝕜 A p (fun j ↦ r • x j) := by
  have hsmul : ∀ j, r • x j = (r • (1 : 𝕜)) * x j := fun j ↦ by rw [smul_mul_assoc, one_mul]
  rcases hp with rfl | hp1
  · rw [isKotheSeq_zero_iff] at hx ⊢; intro k
    have h := (hx k).const_mul ‖r • (1 : 𝕜)‖; rw [mul_zero] at h
    exact h.congr fun j ↦ by rw [hsmul j, norm_mul, mul_assoc]
  · rw [isKotheSeq_of_one_le_iff hp1] at hx ⊢; intro k
    refine ((hx k).mul_left (‖r • (1 : 𝕜)‖ ^ p)).congr fun j ↦ ?_
    rw [hsmul j, norm_mul, mul_assoc,
      Real.mul_rpow (norm_nonneg _) (mul_nonneg (norm_nonneg _) (hA j k))]

/-- Typeclass recording the standard Köthe sequence space assumptions `IsKotheMatrix A` and
`p = 0 ∨ 1 ≤ p`, enabling canonical algebraic and Fréchet instances on `KotheSeqSpace 𝕜 A p`. -/
class ValidParams {J : Type*} (A : J → ℕ → ℝ) (p : ℝ) : Prop where
  /-- `A` is a Köthe matrix. -/
  isKotheMatrix : IsKotheMatrix A
  /-- `p` lies in `{0} ∪ [1, ∞)`. -/
  exponent_valid : p = 0 ∨ 1 ≤ p

/-- Construct a `ValidParams A p` instance from `IsKotheMatrix A` and `p = 0 ∨ 1 ≤ p`. -/
theorem validParams_of {J : Type*} {A : J → ℕ → ℝ} {p : ℝ} (hA : IsKotheMatrix A)
    (hp : p = 0 ∨ 1 ≤ p) : ValidParams A p := ⟨hA, hp⟩

/-- Zero vector in `KotheSeqSpace 𝕜 A p`. -/
instance instZero [h : ValidParams A p] : Zero (KotheSeqSpace 𝕜 A p) where
  zero := ⟨0, isKotheSeq_zero_vec h.exponent_valid⟩

/-- Inhabited instance for `KotheSeqSpace 𝕜 A p`. -/
instance instInhabited [ValidParams A p] : Inhabited (KotheSeqSpace 𝕜 A p) := ⟨0⟩

@[simp, grind =] theorem coe_zero [ValidParams A p] (j : J) : (0 : KotheSeqSpace 𝕜 A p) j = 0 := rfl

/-- Coordinatewise addition on `KotheSeqSpace 𝕜 A p`. -/
instance instAdd [h : ValidParams A p] : Add (KotheSeqSpace 𝕜 A p) where
  add x y := ⟨x.toFun + y.toFun, isKotheSeq_add h.isKotheMatrix.nonneg h.exponent_valid x.mem y.mem⟩

@[simp, grind =]
theorem coe_add [ValidParams A p] (x y : KotheSeqSpace 𝕜 A p) (j : J) : (x + y) j = x j + y j := rfl

/-- Coordinatewise negation on `KotheSeqSpace 𝕜 A p`. -/
instance instNeg : Neg (KotheSeqSpace 𝕜 A p) where
  neg x := ⟨-x.toFun, isKotheSeq_neg x.mem⟩

@[simp, grind =] theorem coe_neg (x : KotheSeqSpace 𝕜 A p) (j : J) : (-x) j = -x j := rfl

/-- Coordinatewise subtraction on `KotheSeqSpace 𝕜 A p`. -/
instance instSub [h : ValidParams A p] : Sub (KotheSeqSpace 𝕜 A p) where
  sub x y := ⟨x.toFun - y.toFun, isKotheSeq_sub h.isKotheMatrix.nonneg h.exponent_valid x.mem y.mem⟩

@[simp, grind =]
theorem coe_sub [ValidParams A p] (x y : KotheSeqSpace 𝕜 A p) (j : J) : (x - y) j = x j - y j := rfl

/-- Coordinatewise scalar multiplication on `KotheSeqSpace 𝕜 A p`. -/
instance instSMul {R : Type*} [Semiring R] [Module R 𝕜] [IsScalarTower R 𝕜 𝕜]
    [h : ValidParams A p] : SMul R (KotheSeqSpace 𝕜 A p) where
  smul r x := ⟨fun j ↦ r • x.toFun j,
    isKotheSeq_smul h.isKotheMatrix.nonneg h.exponent_valid r x.mem⟩

@[simp, grind =]
theorem coe_smul {R : Type*} [Semiring R] [Module R 𝕜] [IsScalarTower R 𝕜 𝕜]
    [ValidParams A p] (r : R) (x : KotheSeqSpace 𝕜 A p) (j : J) : (r • x) j = r • x j := rfl

/-- Additive commutative group structure on `KotheSeqSpace 𝕜 A p`. -/
instance instAddCommGroup [ValidParams A p] : AddCommGroup (KotheSeqSpace 𝕜 A p) :=
  Function.Injective.addCommGroup (fun x : KotheSeqSpace 𝕜 A p ↦ (x : J → 𝕜))
    (fun _ _ h ↦ KotheSeqSpace.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp, grind =]
theorem coe_sum [ValidParams A p] {ι : Type*} (s : Finset ι) (f : ι → KotheSeqSpace 𝕜 A p)
    (j : J) : (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coe_zero]
  | insert i s his ih => simp [his, coe_add, ih]

/-- Module structure on `KotheSeqSpace 𝕜 A p`. -/
instance instModule {R : Type*} [Semiring R] [Module R 𝕜] [IsScalarTower R 𝕜 𝕜]
    [ValidParams A p] : Module R (KotheSeqSpace 𝕜 A p) :=
  Function.Injective.module R
    { toFun := fun x : KotheSeqSpace 𝕜 A p ↦ (x : J → 𝕜),
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ KotheSeqSpace.ext h) (fun _ _ ↦ rfl)

/-- Scalar tower instance on `KotheSeqSpace 𝕜 A p`. -/
instance instIsScalarTower {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] [SMul R₁ R₂]
    [Module R₁ 𝕜] [Module R₂ 𝕜] [IsScalarTower R₁ 𝕜 𝕜] [IsScalarTower R₂ 𝕜 𝕜]
    [IsScalarTower R₁ R₂ 𝕜] [ValidParams A p] :
    IsScalarTower R₁ R₂ (KotheSeqSpace 𝕜 A p) where
  smul_assoc r₁ r₂ x := ext_of_forall fun j ↦ by simp [smul_assoc]

end Structure

/-! ### Step maps, seminorms, projective-limit uniformity, and Fréchet structure -/

section ProjectiveLimit

/-- The `k`-th weighted sequence in `C₀(J, 𝕜)` (with discrete topology `⊥` on `J`) for `p = 0`. -/
noncomputable def toC0 {𝕜 J : Type*} [RCLike 𝕜] {A : J → ℕ → ℝ} (hA : ∀ j k, 0 ≤ A j k) (k : ℕ)
    (x : KotheSeqSpace 𝕜 A 0) : @ZeroAtInftyContinuousMap J 𝕜 ⊥ _ _ :=
  let _ : TopologicalSpace J := ⊥
  have _ : DiscreteTopology J := ⟨rfl⟩
  ZeroAtInftyContinuousMap.mkOfDiscrete (fun j ↦ (A j k : 𝕜) * x j)
    (tendsto_weighted_of_isKotheSeq hA k x.mem)

/-- The `k`-th weighted sequence in `lp (fun _ : J ↦ 𝕜) (ENNReal.ofReal p)` for `1 ≤ p`. -/
@[expose]
noncomputable def toLp {𝕜 J : Type*} [RCLike 𝕜] {A : J → ℕ → ℝ} {p : ℝ} (hA : ∀ j k, 0 ≤ A j k)
    (hp : 1 ≤ p) (k : ℕ) (x : KotheSeqSpace 𝕜 A p) : lp (fun _ : J ↦ 𝕜) (ENNReal.ofReal p) :=
  ⟨fun j ↦ (A j k : 𝕜) * x j, memℓp_weighted_of_isKotheSeq hA hp k x.mem⟩

@[simp]
theorem toC0_apply {𝕜 J : Type*} [RCLike 𝕜] {A : J → ℕ → ℝ} (hA : ∀ j k, 0 ≤ A j k) (k : ℕ)
    (x : KotheSeqSpace 𝕜 A 0) (j : J) : toC0 hA k x j = (A j k : 𝕜) * x j :=
  let _ : TopologicalSpace J := ⊥
  have _ : DiscreteTopology J := ⟨rfl⟩
  congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete (fun i ↦ (A i k : 𝕜) * x i) _) j

@[simp]
theorem toLp_apply {𝕜 J : Type*} [RCLike 𝕜] {A : J → ℕ → ℝ} {p : ℝ} (hA : ∀ j k, 0 ≤ A j k)
    (hp : 1 ≤ p) (k : ℕ) (x : KotheSeqSpace 𝕜 A p) (j : J) :
    toLp hA hp k x j = (A j k : 𝕜) * x j := rfl

/-- The `k`-th step linear map `KotheSeqSpace 𝕜 A 0 →ₗ[𝕜] C₀(J, 𝕜)` (discrete `J`). -/
@[expose]
noncomputable def toC0LM {𝕜 J : Type*} [RCLike 𝕜] {A : J → ℕ → ℝ} [h : ValidParams A 0] (k : ℕ) :
    KotheSeqSpace 𝕜 A 0 →ₗ[𝕜] @ZeroAtInftyContinuousMap J 𝕜 ⊥ _ _ where
  toFun := toC0 h.isKotheMatrix.nonneg k
  map_add' x y := by let _ : TopologicalSpace J := ⊥; ext j; simp [toC0_apply, mul_add]
  map_smul' c x := by let _ : TopologicalSpace J := ⊥; ext j; simp [toC0_apply, mul_left_comm]

/-- The `k`-th step linear map `KotheSeqSpace 𝕜 A p →ₗ[𝕜] lp (fun _ : J ↦ 𝕜) (ENNReal.ofReal p)`
for `1 ≤ p`. -/
@[expose]
noncomputable def toLpLM {𝕜 J : Type*} [RCLike 𝕜] {A : J → ℕ → ℝ} {p : ℝ} [h : ValidParams A p]
    (hp : 1 ≤ p) (k : ℕ) :
    KotheSeqSpace 𝕜 A p →ₗ[𝕜] lp (fun _ : J ↦ 𝕜) (ENNReal.ofReal p) where
  toFun := toLp h.isKotheMatrix.nonneg hp k
  map_add' x y := by ext j; simp only [toLp_apply, coe_add, mul_add, FunLike.coe_add, Pi.add_apply]
  map_smul' c x := by
    ext j
    simp only [toLp_apply, coe_smul, smul_eq_mul, RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply,
      mul_left_comm]

/-- The canonical `k`-th seminorm on `KotheSeqSpace 𝕜 A p`, equal to `⨆ j, ‖x j‖ * A j k` when
`p = 0` and `(∑' j, (‖x j‖ * A j k) ^ p) ^ (1 / p)` when `1 ≤ p`. -/
noncomputable def seminorm (𝕜 : Type*) [RCLike 𝕜] {J : Type*} (A : J → ℕ → ℝ) (p : ℝ)
    [h : ValidParams A p] (k : ℕ) : Seminorm 𝕜 (KotheSeqSpace 𝕜 A p) :=
  if h0 : p = 0 then
    let _ : TopologicalSpace J := ⊥
    have _ : DiscreteTopology J := ⟨rfl⟩
    have _ : ValidParams A 0 := h0 ▸ h
    let e : KotheSeqSpace 𝕜 A p →ₗ[𝕜] KotheSeqSpace 𝕜 A 0 :=
      { toFun := fun x ↦ ⟨x.toFun, h0 ▸ x.mem⟩, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl }
    (normSeminorm 𝕜 (@ZeroAtInftyContinuousMap J 𝕜 ⊥ _ _)).comp ((toC0LM k).comp e)
  else
    let hp1 : 1 ≤ p := h.exponent_valid.resolve_left h0
    have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp1⟩
    (normSeminorm 𝕜 (lp (fun _ : J ↦ 𝕜) (ENNReal.ofReal p))).comp (toLpLM hp1 k)

section SeminormFormulas

variable {𝕜 J : Type*} [RCLike 𝕜] {A : J → ℕ → ℝ} {p : ℝ}

/-- Exact relation `seminorm 𝕜 A 0 k x = ‖toC0 ... k x‖`. -/
theorem seminorm_zero_eq_norm_toC0 [h : ValidParams A 0] (k : ℕ) (x : KotheSeqSpace 𝕜 A 0) :
    seminorm 𝕜 A 0 k x =
      @Norm.norm (@ZeroAtInftyContinuousMap J 𝕜 ⊥ _ _)
        (@SeminormedAddCommGroup.toNorm _
          (@NormedAddCommGroup.toSeminormedAddCommGroup _
            (@ZeroAtInftyContinuousMap.instNormedAddCommGroup J 𝕜 ⊥ _)))
        (toC0 h.isKotheMatrix.nonneg k x) := by
  let _ : TopologicalSpace J := ⊥; unfold seminorm; rw [dite_eq_left rfl]; rfl

/-- Exact formula for `seminorm` when `p = 0`: `seminorm 𝕜 A 0 k x = ⨆ j, ‖x j‖ * A j k`. -/
theorem seminorm_eq_iSup [h : ValidParams A 0] (k : ℕ) (x : KotheSeqSpace 𝕜 A 0) :
    seminorm 𝕜 A 0 k x = ⨆ j : J, ‖x j‖ * A j k := by
  let _ : TopologicalSpace J := ⊥; have _ : DiscreteTopology J := ⟨rfl⟩
  rw [seminorm_zero_eq_norm_toC0, ZeroAtInftyContinuousMap.norm_eq_iSup_norm]
  simp_rw [toC0_apply, norm_ofReal_mul_eq (h.isKotheMatrix.nonneg _ k)]

/-- Exact relation `seminorm 𝕜 A p k x = ‖toLp ... k x‖` for `1 ≤ p`. -/
theorem seminorm_eq_norm_toLp [h : ValidParams A p] (hp : 1 ≤ p) (k : ℕ)
    (x : KotheSeqSpace 𝕜 A p) :
    seminorm 𝕜 A p k x = ‖toLp h.isKotheMatrix.nonneg hp k x‖ := by
  have hp0 : p ≠ 0 := by linarith
  unfold seminorm; rw [dite_eq_right hp0]; rfl

/-- Exact formula for `seminorm` when `1 ≤ p`:
`seminorm 𝕜 A p k x = (∑' j, (‖x j‖ * A j k) ^ p) ^ (1 / p)`. -/
theorem seminorm_eq_tsum [h : ValidParams A p] (hp : 1 ≤ p) (k : ℕ) (x : KotheSeqSpace 𝕜 A p) :
    seminorm 𝕜 A p k x = (∑' j : J, (‖x j‖ * A j k) ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := by linarith
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  rw [seminorm_eq_norm_toLp hp, lp.norm_eq_tsum_rpow (by rwa [htoReal]), htoReal]
  simp_rw [toLp_apply, norm_ofReal_mul_eq (h.isKotheMatrix.nonneg _ k)]

/-- Uniform structure on `KotheSeqSpace 𝕜 A p` induced by `seminorm 𝕜 A p`. -/
noncomputable instance instUniformSpace [ValidParams A p] : UniformSpace (KotheSeqSpace 𝕜 A p) :=
  (SeminormFamily.moduleFilterBasis (seminorm 𝕜 A p)).toAddGroupFilterBasis.uniformSpace

/-- `KotheSeqSpace 𝕜 A p` is a uniform additive group. -/
instance instIsUniformAddGroup [ValidParams A p] : IsUniformAddGroup (KotheSeqSpace 𝕜 A p) :=
  (SeminormFamily.moduleFilterBasis (seminorm 𝕜 A p)).toAddGroupFilterBasis.isUniformAddGroup

end SeminormFormulas

/-- The topology of `KotheSeqSpace 𝕜 A p` is generated by `seminorm 𝕜 A p`. -/
theorem withSeminorms (𝕜 : Type*) [RCLike 𝕜] {J : Type*} (A : J → ℕ → ℝ) (p : ℝ)
    [ValidParams A p] : WithSeminorms (seminorm 𝕜 A p) := ⟨rfl⟩

section TopologyAndFrechet

variable {𝕜 J : Type*} [RCLike 𝕜] {A : J → ℕ → ℝ} {p : ℝ}

/-- Scalar multiplication by `𝕜` is continuous on `KotheSeqSpace 𝕜 A p`. -/
instance instContinuousSMul [ValidParams A p] : ContinuousSMul 𝕜 (KotheSeqSpace 𝕜 A p) :=
  (withSeminorms 𝕜 A p).continuousSMul

/-- Scalar multiplication by `ℝ` is continuous on `KotheSeqSpace 𝕜 A p`. -/
instance instContinuousSMulReal [ValidParams A p] : ContinuousSMul ℝ (KotheSeqSpace 𝕜 A p) :=
  IsScalarTower.continuousSMul 𝕜

/-- `KotheSeqSpace 𝕜 A p` is locally convex over `ℝ`. -/
instance instLocallyConvexSpace [ValidParams A p] : LocallyConvexSpace ℝ (KotheSeqSpace 𝕜 A p) :=
  (withSeminorms 𝕜 A p).toLocallyConvexSpace

/-- Coordinate domination bound `‖x j‖ * A j k ≤ seminorm 𝕜 A p k x`. -/
theorem norm_coord_mul_le_seminorm [h : ValidParams A p] (k : ℕ) (x : KotheSeqSpace 𝕜 A p)
    (j : J) : ‖x j‖ * A j k ≤ seminorm 𝕜 A p k x := by
  rcases h.exponent_valid with rfl | hp1
  · let _ : TopologicalSpace J := ⊥; have _ : DiscreteTopology J := ⟨rfl⟩
    rw [seminorm_zero_eq_norm_toC0]
    simpa only [toC0_apply, norm_ofReal_mul_eq (h.isKotheMatrix.nonneg j k)] using
      ZeroAtInftyContinuousMap.norm_coe_le_norm (toC0 h.isKotheMatrix.nonneg k x) j
  · have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp1⟩
    rw [seminorm_eq_norm_toLp hp1]
    have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    simpa only [toLp_apply, norm_ofReal_mul_eq (h.isKotheMatrix.nonneg j k)] using
      lp.norm_apply_le_norm hp_ne (toLp h.isKotheMatrix.nonneg hp1 k x) j

/-- For a Köthe matrix `A`, `seminorm 𝕜 A p` is monotone nondecreasing in `k : ℕ`. -/
theorem monotone_seminorm [h : ValidParams A p] : Monotone (seminorm 𝕜 A p) := by
  intro k m hkm x
  rcases h.exponent_valid with rfl | hp1
  · let _ : TopologicalSpace J := ⊥; have _ : DiscreteTopology J := ⟨rfl⟩
    rw [seminorm_zero_eq_norm_toC0, seminorm_zero_eq_norm_toC0]
    refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)).mpr fun j ↦ ?_
    rw [toC0_apply, norm_ofReal_mul_eq (h.isKotheMatrix.nonneg j k)]
    exact (mul_le_mul_of_nonneg_left (h.isKotheMatrix.monotone j hkm) (norm_nonneg _)).trans
      (by simpa only [seminorm_zero_eq_norm_toC0] using
        norm_coord_mul_le_seminorm (A := A) (p := 0) m x j)
  · have hp_pos : 0 < p := by linarith
    rw [seminorm_eq_tsum hp1, seminorm_eq_tsum hp1]
    refine Real.rpow_le_rpow
      (tsum_nonneg fun j ↦
        Real.rpow_nonneg (mul_nonneg (norm_nonneg _) (h.isKotheMatrix.nonneg j k)) _)
      (((isKotheSeq_of_one_le_iff hp1).mp x.mem k).tsum_le_tsum
        (fun j ↦ Real.rpow_le_rpow (mul_nonneg (norm_nonneg _) (h.isKotheMatrix.nonneg j k))
          (mul_le_mul_of_nonneg_left (h.isKotheMatrix.monotone j hkm) (norm_nonneg _)) hp_pos.le)
        ((isKotheSeq_of_one_le_iff hp1).mp x.mem m)) (by positivity)

/-- The generating seminorm family `seminorm 𝕜 A p` is upward directed. -/
theorem isDirectedSeminormFamily [ValidParams A p] :
    Dynamics.IsDirectedSeminormFamily (seminorm 𝕜 A p) :=
  monotone_seminorm.isDirectedSeminormFamily

/-- `KotheSeqSpace 𝕜 A p` is Hausdorff (`T2Space`). -/
instance instT2Space [h : ValidParams A p] : T2Space (KotheSeqSpace 𝕜 A p) := by
  have _ : T1Space (KotheSeqSpace 𝕜 A p) := (withSeminorms 𝕜 A p).T1_of_separating fun x hx ↦ by
    by_contra! hzero
    refine hx (ext_of_forall fun j ↦ ?_)
    obtain ⟨k, hk⟩ := h.isKotheMatrix.exists_pos j
    have hle := norm_coord_mul_le_seminorm k x j; rw [hzero k] at hle
    exact norm_eq_zero.mp ((mul_eq_zero.mp
      (le_antisymm hle (mul_nonneg (norm_nonneg _) hk.le))).resolve_right hk.ne')
  infer_instance

/-- Coordinate evaluation `x ↦ x j` as a continuous linear functional
`KotheSeqSpace 𝕜 A p →L[𝕜] 𝕜`. -/
@[expose]
noncomputable def coordCLM [h : ValidParams A p] (j : J) : KotheSeqSpace 𝕜 A p →L[𝕜] 𝕜 :=
  let k := (h.isKotheMatrix.exists_pos j).choose
  have hk : 0 < A j k := (h.isKotheMatrix.exists_pos j).choose_spec
  let f : KotheSeqSpace 𝕜 A p →ₗ[𝕜] 𝕜 :=
    { toFun := fun x ↦ x j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  { __ := f
    cont := (withSeminorms 𝕜 A p).continuous_normedSpace_rng 𝕜 f
      ⟨{k}, (A j k)⁻¹.toNNReal, fun x ↦ by
        simp only [Seminorm.comp_apply, coe_normSeminorm, Finset.sup_singleton,
          FunLike.coe_smul, NNReal.smul_def, f, LinearMap.coe_mk, AddHom.coe_mk]
        have hle : ‖x j‖ ≤ (A j k)⁻¹ * seminorm 𝕜 A p k x := by
          rw [inv_mul_eq_div, le_div_iff₀ hk]; exact norm_coord_mul_le_seminorm k x j
        exact hle.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _)
          (apply_nonneg _ _))⟩ }

@[simp, grind =]
theorem coordCLM_apply [ValidParams A p] (j : J) (x : KotheSeqSpace 𝕜 A p) :
    coordCLM (𝕜 := 𝕜) (A := A) (p := p) j x = x j := rfl

private lemma isUniformInducing_of_norm_apply_eq {E F : Type*} [AddCommGroup E] [Module 𝕜 E]
    [UniformSpace E] [IsUniformAddGroup E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {q : SeminormFamily 𝕜 E ℕ} (hq : WithSeminorms q) (Φ : E →ₗ[𝕜] (ℕ → F))
    (hnorm : ∀ k x, ‖Φ x k‖ = q k x) : IsUniformInducing Φ := by
  have hpi := withSeminorms_pi (𝕜 := 𝕜) (E := fun _ : ℕ ↦ F) fun _ ↦ norm_withSeminorms 𝕜 F
  have hind := Φ.withSeminorms_induced (hpi.congr_equiv (Equiv.sigmaPUnit ℕ).symm)
  have hfam :
      SeminormFamily.comp
        ((SeminormFamily.sigma
            fun i : ℕ ↦ SeminormFamily.comp (fun _ : PUnit ↦ normSeminorm 𝕜 F) (LinearMap.proj i))
          ∘ ⇑(Equiv.sigmaPUnit ℕ).symm) Φ = q := by ext k x; exact hnorm k x
  have htop : (inferInstance : TopologicalSpace E) = TopologicalSpace.induced Φ inferInstance := by
    rw [hq.topology_eq_withSeminorms]
    let _ : TopologicalSpace E := TopologicalSpace.induced Φ inferInstance
    rw [hind.topology_eq_withSeminorms, hfam]
  exact AddMonoidHom.isUniformInducing_of_isInducing (f := Φ.toAddMonoidHom) ⟨htop⟩

private lemma completeSpace_of_step_embedding [h : ValidParams A p] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] [CoeFun F (fun _ ↦ J → 𝕜)]
    (evalCont : ∀ j : J, Continuous (fun f : F ↦ f j))
    (extF : ∀ {f g : F}, (∀ j : J, f j = g j) → f = g)
    (Φ : KotheSeqSpace 𝕜 A p →ₗ[𝕜] (ℕ → F))
    (hnorm : ∀ k x, ‖Φ x k‖ = seminorm 𝕜 A p k x)
    (hcoord : ∀ x k j, Φ x k j = (A j k : 𝕜) * x j)
    (hmem : ∀ (x : J → 𝕜) (y : ℕ → F), (∀ k j, (A j k : 𝕜) * x j = y k j) →
      IsKotheSeq 𝕜 A p x) : CompleteSpace (KotheSeqSpace 𝕜 A p) := by
  have hΦ_ind := isUniformInducing_of_norm_apply_eq (withSeminorms 𝕜 A p) Φ hnorm
  have hrange : Set.range Φ =
      ⋂ (j : J) (k₁ : ℕ) (k₂ : ℕ),
        { y : ℕ → F | (A j k₂ : 𝕜) * y k₁ j = (A j k₁ : 𝕜) * y k₂ j } := by
    ext y; simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨by rintro ⟨x, rfl⟩ j k₁ k₂; rw [hcoord, hcoord]; ring, fun hy ↦ ?_⟩
    choose k₀ hk₀ using h.isKotheMatrix.exists_pos
    let x : J → 𝕜 := fun j ↦ (A j (k₀ j) : 𝕜)⁻¹ * y (k₀ j) j
    have hrec : ∀ k j, (A j k : 𝕜) * x j = y k j := fun k j ↦ by
      have hpos : (A j (k₀ j) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hk₀ j).ne'
      calc (A j k : 𝕜) * x j
          = (A j (k₀ j) : 𝕜)⁻¹ * ((A j k : 𝕜) * y (k₀ j) j) := by simp only [x]; ring
        _ = (A j (k₀ j) : 𝕜)⁻¹ * ((A j (k₀ j) : 𝕜) * y k j) := by rw [← hy j k (k₀ j)]
        _ = y k j := inv_mul_cancel_left₀ hpos _
    exact ⟨⟨x, hmem x y hrec⟩,
      funext fun k ↦ extF fun j ↦ (hcoord ⟨x, hmem x y hrec⟩ k j).trans (hrec k j)⟩
  have hclosed : IsClosed (Set.range Φ) := by
    rw [hrange]
    refine isClosed_iInter fun j ↦ isClosed_iInter fun k₁ ↦ isClosed_iInter fun k₂ ↦ ?_
    exact isClosed_eq (continuous_const.mul ((evalCont j).comp (continuous_apply k₁)))
      (continuous_const.mul ((evalCont j).comp (continuous_apply k₂)))
  exact (completeSpace_iff_isComplete_range hΦ_ind).mpr hclosed.isComplete

/-- `KotheSeqSpace 𝕜 A p` is complete (`CompleteSpace`). -/
instance instCompleteSpace [h : ValidParams A p] : CompleteSpace (KotheSeqSpace 𝕜 A p) := by
  rcases h.exponent_valid with rfl | hp1
  · let _ : TopologicalSpace J := ⊥; have _ : DiscreteTopology J := ⟨rfl⟩
    let Φ : KotheSeqSpace 𝕜 A 0 →ₗ[𝕜] (ℕ → @ZeroAtInftyContinuousMap J 𝕜 ⊥ _ _) :=
      { toFun := fun x k ↦ toC0LM k x
        map_add' := fun x y ↦ funext fun k ↦ map_add (toC0LM k) x y
        map_smul' := fun c x ↦ funext fun k ↦ map_smul (toC0LM k) c x }
    exact completeSpace_of_step_embedding (F := @ZeroAtInftyContinuousMap J 𝕜 ⊥ _ _)
      (fun j ↦ (ZeroAtInftyContinuousMap.evalCLM (β := 𝕜) 𝕜 j).continuous.congr
        fun f ↦ ZeroAtInftyContinuousMap.evalCLM_apply 𝕜 j f)
      (fun hfg ↦ DFunLike.ext _ _ hfg) Φ
      (fun k x ↦ (seminorm_zero_eq_norm_toC0 k x).symm)
      (fun x k j ↦ toC0_apply h.isKotheMatrix.nonneg k x j)
      (fun x y hrec ↦ isKotheSeq_zero_iff.mpr fun k ↦ by
        have ht := tendsto_zero_iff_norm_tendsto_zero.mp
          ((y k).tendsto_cofinite.congr fun j ↦ (hrec k j).symm)
        exact ht.congr fun j ↦ norm_ofReal_mul_eq (h.isKotheMatrix.nonneg j k) _)
  · have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp1⟩
    let Φ : KotheSeqSpace 𝕜 A p →ₗ[𝕜] (ℕ → lp (fun _ : J ↦ 𝕜) (ENNReal.ofReal p)) :=
      { toFun := fun x k ↦ toLpLM hp1 k x
        map_add' := fun x y ↦ funext fun k ↦ map_add (toLpLM hp1 k) x y
        map_smul' := fun c x ↦ funext fun k ↦ map_smul (toLpLM hp1 k) c x }
    exact completeSpace_of_step_embedding (F := lp (fun _ : J ↦ 𝕜) (ENNReal.ofReal p))
      (fun j ↦ (lp.evalCLM 𝕜 (fun _ : J ↦ 𝕜) (ENNReal.ofReal p) j).continuous)
      (fun hfg ↦ lp.ext (funext hfg)) Φ
      (fun k x ↦ (seminorm_eq_norm_toLp hp1 k x).symm)
      (fun x k j ↦ toLp_apply h.isKotheMatrix.nonneg hp1 k x j)
      (fun x y hrec ↦ (isKotheSeq_of_one_le_iff hp1).mpr fun k ↦ by
        have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (by linarith)
        have hsum := (memℓp_gen_iff (by rw [htoReal]; linarith)).mp (lp.memℓp (y k))
        rw [htoReal] at hsum
        refine hsum.congr fun j ↦ ?_
        have hj : (y k : J → 𝕜) j = (A j k : 𝕜) * x j := (hrec k j).symm
        rw [hj, norm_ofReal_mul_eq (h.isKotheMatrix.nonneg j k)])

/-- `KotheSeqSpace 𝕜 A p` is a Fréchet space over `𝕜`. -/
instance instIsFrechetSpace [ValidParams A p] : IsFrechetSpace 𝕜 (KotheSeqSpace 𝕜 A p) :=
  IsFrechetSpace.of_withSeminorms (withSeminorms 𝕜 A p)

end TopologyAndFrechet

end ProjectiveLimit

/-! ### Canonical unit vectors, unconditional basis expansion, and cutoff projections -/

section BasisAndCutoff

variable {𝕜 J : Type*} [RCLike 𝕜] {A : J → ℕ → ℝ} {p : ℝ}

/-- The coordinate vector `single j c` in `KotheSeqSpace 𝕜 A p` taking value `c` at `j` and `0`
elsewhere. -/
noncomputable def single [h : ValidParams A p] (j : J) (c : 𝕜) : KotheSeqSpace 𝕜 A p where
  toFun i := by classical exact if i = j then c else 0
  mem := by
    classical
    rcases h.exponent_valid with rfl | hp1
    · rw [isKotheSeq_zero_iff]; intro k
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_cofinite_ne j] with i hi; simp [hi]
    · rw [isKotheSeq_of_one_le_iff hp1]; intro k
      have hp0 : p ≠ 0 := by linarith
      refine summable_of_ne_finset_zero (s := {j}) fun i hi ↦ ?_
      simp [Finset.notMem_singleton.mp hi, Real.zero_rpow hp0]

@[simp, grind =]
theorem single_apply_self [ValidParams A p] (j : J) (c : 𝕜) :
    single (A := A) (p := p) j c j = c := by classical simp [single]

/-- Off-diagonal evaluation of `single j c` vanishes: `single j c i = 0` for `i ≠ j`. -/
theorem single_apply_ne [ValidParams A p] {i j : J} (hij : i ≠ j) (c : 𝕜) :
    single (A := A) (p := p) j c i = 0 := by classical simp [single, hij]

@[simp]
theorem single_apply [ValidParams A p] (j i : J) (c : 𝕜) [Decidable (i = j)] :
    single (A := A) (p := p) j c i = if i = j then c else 0 := by
  split_ifs with h
  · subst h; exact single_apply_self i c
  · exact single_apply_ne h c

/-- The coordinate vector `single j 0` equals `0`. -/
theorem single_zero [ValidParams A p] (j : J) :
    single (𝕜 := 𝕜) (A := A) (p := p) j 0 = 0 := by
  classical exact ext_of_forall fun i ↦ by simp [single_apply]

/-- Scalar multiplication acts on the value of `single j`: `c • single j d = single j (c * d)`. -/
theorem smul_single [ValidParams A p] (j : J) (c d : 𝕜) :
    c • single (A := A) (p := p) j d = single j (c * d) := by
  classical
  refine ext_of_forall fun i ↦ ?_
  rw [coe_smul, smul_eq_mul, single_apply, single_apply]; split_ifs <;> simp

/-- Scaling the unit vector `single j 1` by `c` yields `single j c`. -/
theorem smul_single_one [ValidParams A p] (j : J) (c : 𝕜) :
    c • single (A := A) (p := p) j 1 = single j c := by rw [smul_single, mul_one]

/-- Exact formula for the `k`-th seminorm of a coordinate vector:
`seminorm 𝕜 A p k (single j c) = ‖c‖ * A j k`. -/
@[simp, grind =]
theorem seminorm_single [h : ValidParams A p] (k : ℕ) (j : J) (c : 𝕜) :
    seminorm 𝕜 A p k (single (A := A) (p := p) j c) = ‖c‖ * A j k := by
  classical
  rcases h.exponent_valid with rfl | hp1
  · let _ : TopologicalSpace J := ⊥; have _ : DiscreteTopology J := ⟨rfl⟩
    rw [seminorm_zero_eq_norm_toC0]
    have hEq : toC0 h.isKotheMatrix.nonneg k (single (A := A) (p := 0) j c) =
        ZeroAtInftyContinuousMap.single j ((A j k : 𝕜) * c) := by
      ext i; rw [toC0_apply, single_apply, ZeroAtInftyContinuousMap.single_apply]
      split_ifs with hij
      · subst hij; rfl
      · simp
    rw [hEq, ZeroAtInftyContinuousMap.norm_single, norm_ofReal_mul_eq (h.isKotheMatrix.nonneg j k)]
  · have hp0 : p ≠ 0 := by linarith
    rw [seminorm_eq_tsum hp1]
    have hsum : ∑' i : J, (‖single (A := A) (p := p) j c i‖ * A i k) ^ p = (‖c‖ * A j k) ^ p := by
      rw [tsum_eq_single j]
      · simp
      · intro i hij; rw [single_apply_ne hij, norm_zero, zero_mul, Real.zero_rpow hp0]
    rw [hsum, ← Real.rpow_mul (mul_nonneg (norm_nonneg c) (h.isKotheMatrix.nonneg j k)),
      mul_one_div_cancel hp0, Real.rpow_one]

/-- **Unconditional coordinate expansion**: every `x : KotheSeqSpace 𝕜 A p` is the unconditional
sum `∑' j, single j (x j)`. -/
theorem hasSum_single [h : ValidParams A p] (x : KotheSeqSpace 𝕜 A p) :
    HasSum (fun j : J ↦ single (A := A) (p := p) j (x j)) x := by
  classical
  rw [HasSum, (withSeminorms 𝕜 A p).tendsto_nhds _ x]
  intro k ε hε
  rcases h.exponent_valid with rfl | hp1
  · let _ : TopologicalSpace J := ⊥; have _ : DiscreteTopology J := ⟨rfl⟩
    have hsum0 := ZeroAtInftyContinuousMap.hasSum_single (toC0 h.isKotheMatrix.nonneg k x)
    rw [HasSum, Metric.tendsto_nhds] at hsum0
    filter_upwards [hsum0 ε hε] with s hs
    rw [dist_eq_norm] at hs; rw [seminorm_zero_eq_norm_toC0]
    have hEq : toC0 h.isKotheMatrix.nonneg k ((∑ j ∈ s, single (A := A) (p := 0) j (x j)) - x) =
        (∑ j ∈ s, ZeroAtInftyContinuousMap.single j (toC0 h.isKotheMatrix.nonneg k x j)) -
          toC0 h.isKotheMatrix.nonneg k x := by
      ext i
      simp only [toC0_apply, coe_sub, coe_sum, FunLike.coe_sub, FunLike.coe_sum,
        Pi.sub_apply, single_apply]
      by_cases hi : i ∈ s <;> simp [hi]
    rwa [hEq]
  · have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp1⟩
    have hsum_p := lp.hasSum_single (ENNReal.ofReal_ne_top (r := p))
      (toLp h.isKotheMatrix.nonneg hp1 k x)
    rw [HasSum, Metric.tendsto_nhds] at hsum_p
    have hsum_lp : ∀ (s : Finset J) (i : J),
        (∑ j ∈ s, lp.single (E := fun _ : J ↦ 𝕜) (ENNReal.ofReal p) j ((A j k : 𝕜) * x j)) i =
        ∑ j ∈ s, (if i = j then (A j k : 𝕜) * x j else 0) := fun s i ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hjs ih =>
        rw [Finset.sum_insert hjs, Finset.sum_insert hjs, FunLike.coe_add, Pi.add_apply, ih,
          lp.single_apply, Pi.single_apply]
    filter_upwards [hsum_p ε hε] with s hs
    rw [dist_eq_norm] at hs; rw [seminorm_eq_norm_toLp hp1]
    have hEq : toLp h.isKotheMatrix.nonneg hp1 k ((∑ j ∈ s, single (A := A) (p := p) j (x j)) - x) =
        (∑ j ∈ s, lp.single (ENNReal.ofReal p) j (toLp h.isKotheMatrix.nonneg hp1 k x j)) -
          toLp h.isKotheMatrix.nonneg hp1 k x := by
      ext i
      simp only [toLp_apply, coe_sub, coe_sum, FunLike.coe_sub, Pi.sub_apply, single_apply, hsum_lp]
      by_cases hi : i ∈ s <;> simp [hi]
    rwa [hEq]

/-- Unconditional expansion in the canonical unit vectors `single j 1`. -/
theorem hasSum_smul_single_one [ValidParams A p] (x : KotheSeqSpace 𝕜 A p) :
    HasSum (fun j : J ↦ x j • single (A := A) (p := p) j 1) x := by
  simpa only [smul_single_one] using hasSum_single x

/-- Coordinatewise domination preserves membership in `KotheSeqSpace 𝕜 A p`. -/
theorem isKotheSeq_of_norm_le [h : ValidParams A p] {x : KotheSeqSpace 𝕜 A p} {y : J → 𝕜}
    (hy : ∀ j : J, ‖y j‖ ≤ ‖x j‖) : IsKotheSeq 𝕜 A p y := by
  rcases h.exponent_valid with rfl | hp1
  · rw [isKotheSeq_zero_iff]; intro k
    refine squeeze_zero_norm (fun j ↦ ?_) (isKotheSeq_zero_iff.mp x.mem k)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (h.isKotheMatrix.nonneg j k))]
    exact mul_le_mul_of_nonneg_right (hy j) (h.isKotheMatrix.nonneg j k)
  · rw [isKotheSeq_of_one_le_iff hp1]; intro k
    have hp0 : 0 ≤ p := by linarith
    refine ((isKotheSeq_of_one_le_iff hp1).mp x.mem k).of_nonneg_of_le
      (fun j ↦ Real.rpow_nonneg (mul_nonneg (norm_nonneg _) (h.isKotheMatrix.nonneg j k)) _)
      fun j ↦ Real.rpow_le_rpow (mul_nonneg (norm_nonneg _) (h.isKotheMatrix.nonneg j k))
        (mul_le_mul_of_nonneg_right (hy j) (h.isKotheMatrix.nonneg j k)) hp0

/-- Monotonicity of `seminorm 𝕜 A p k` under coordinatewise norm domination. -/
theorem seminorm_le_of_norm_le [h : ValidParams A p] {x y : KotheSeqSpace 𝕜 A p}
    (hxy : ∀ j : J, ‖y j‖ ≤ ‖x j‖) (k : ℕ) : seminorm 𝕜 A p k y ≤ seminorm 𝕜 A p k x := by
  rcases h.exponent_valid with rfl | hp1
  · let _ : TopologicalSpace J := ⊥; have _ : DiscreteTopology J := ⟨rfl⟩
    rw [seminorm_zero_eq_norm_toC0, seminorm_zero_eq_norm_toC0]
    refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)).mpr fun j ↦ ?_
    rw [toC0_apply, norm_ofReal_mul_eq (h.isKotheMatrix.nonneg j k)]
    exact (mul_le_mul_of_nonneg_right (hxy j) (h.isKotheMatrix.nonneg j k)).trans
      (by simpa only [seminorm_zero_eq_norm_toC0] using
        norm_coord_mul_le_seminorm (A := A) (p := 0) k x j)
  · have hp_pos : 0 < p := by linarith
    rw [seminorm_eq_tsum hp1, seminorm_eq_tsum hp1]
    refine Real.rpow_le_rpow
      (tsum_nonneg fun j ↦
        Real.rpow_nonneg (mul_nonneg (norm_nonneg _) (h.isKotheMatrix.nonneg j k)) _)
      (((isKotheSeq_of_one_le_iff hp1).mp y.mem k).tsum_le_tsum
        (fun j ↦ Real.rpow_le_rpow (mul_nonneg (norm_nonneg _) (h.isKotheMatrix.nonneg j k))
          (mul_le_mul_of_nonneg_right (hxy j) (h.isKotheMatrix.nonneg j k)) hp_pos.le)
        ((isKotheSeq_of_one_le_iff hp1).mp x.mem k)) (by positivity)

/-- Coordinate cutoff projection onto `S : Set J` as a continuous linear operator
`KotheSeqSpace 𝕜 A p →L[𝕜] KotheSeqSpace 𝕜 A p`. -/
noncomputable def restrict [ValidParams A p] (S : Set J) :
    KotheSeqSpace 𝕜 A p →L[𝕜] KotheSeqSpace 𝕜 A p :=
  let f : KotheSeqSpace 𝕜 A p →ₗ[𝕜] KotheSeqSpace 𝕜 A p :=
    { toFun := fun x ↦
        ⟨S.indicator x, isKotheSeq_of_norm_le fun j ↦ norm_indicator_le_norm_self (⇑x) j⟩
      map_add' := fun x y ↦ ext_of_forall fun j ↦ by
        by_cases hj : j ∈ S <;> simp [Set.indicator, hj]
      map_smul' := fun c x ↦ ext_of_forall fun j ↦ by
        by_cases hj : j ∈ S <;> simp [Set.indicator, hj] }
  { __ := f
    cont := (withSeminorms 𝕜 A p).continuous_of_isBounded (withSeminorms 𝕜 A p) f fun k ↦
      ⟨{k}, 1, fun x ↦ by
        simp only [Seminorm.comp_apply, Finset.sup_singleton, one_smul]
        exact seminorm_le_of_norm_le (fun j ↦ norm_indicator_le_norm_self (⇑x) j) k⟩ }

@[simp, grind =]
theorem restrict_apply [ValidParams A p] (S : Set J) (x : KotheSeqSpace 𝕜 A p) (j : J)
    [Decidable (j ∈ S)] :
    restrict (𝕜 := 𝕜) (A := A) (p := p) S x j = if j ∈ S then x j else 0 := by
  change S.indicator (⇑x) j = _; by_cases hj : j ∈ S <;> simp [Set.indicator, hj]

/-- The coordinate cutoff `restrict S` is contractive for every seminorm `seminorm 𝕜 A p k`. -/
theorem seminorm_restrict_le [ValidParams A p] (S : Set J) (k : ℕ) (x : KotheSeqSpace 𝕜 A p) :
    seminorm 𝕜 A p k (restrict S x) ≤ seminorm 𝕜 A p k x :=
  seminorm_le_of_norm_le (fun j ↦ norm_indicator_le_norm_self (⇑x) j) k

end BasisAndCutoff

/-! ### Standard Köthe matrices and canonical equivalences -/

section Examples

/-- The constant-one Köthe matrix `A j k = 1` on any index type `J`. -/
@[expose]
def constOneMatrix (J : Type*) : J → ℕ → ℝ := fun _ _ ↦ 1

@[simp, grind =]
theorem constOneMatrix_apply {J : Type*} (j : J) (k : ℕ) : constOneMatrix J j k = 1 := rfl

/-- `constOneMatrix J` is a Köthe matrix. -/
theorem isKotheMatrix_constOne (J : Type*) : IsKotheMatrix (constOneMatrix J) :=
  ⟨fun _ _ ↦ zero_le_one, fun _ _ _ _ ↦ le_rfl, fun _ ↦ ⟨0, zero_lt_one⟩⟩

/-- Canonical `ValidParams` instance for `constOneMatrix J` at `p = 0`. -/
instance instValidParamsConstOneZero {J : Type*} : ValidParams (constOneMatrix J) 0 :=
  ⟨isKotheMatrix_constOne J, Or.inl rfl⟩

/-- Canonical `ValidParams` theorem for `constOneMatrix J` at `1 ≤ p`. -/
theorem validParams_constOne {J : Type*} {p : ℝ} (hp : 1 ≤ p) :
    ValidParams (constOneMatrix J) p := ⟨isKotheMatrix_constOne J, Or.inr hp⟩

section CanonicalEquivs

variable {𝕜 J : Type*} [RCLike 𝕜]

/-- Canonical topological linear isomorphism `KotheSeqSpace 𝕜 (constOneMatrix J) 0 ≃L[𝕜] C₀(J, 𝕜)`
for any discrete index type `J`. -/
@[expose]
noncomputable def equivC0 [TopologicalSpace J] [DiscreteTopology J] :
    KotheSeqSpace 𝕜 (constOneMatrix J) 0 ≃L[𝕜] C₀(J, 𝕜) :=
  let toFun : KotheSeqSpace 𝕜 (constOneMatrix J) 0 →ₗ[𝕜] C₀(J, 𝕜) :=
    { toFun := fun x ↦ ZeroAtInftyContinuousMap.mkOfDiscrete (⇑x) <| by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simpa only [constOneMatrix_apply, mul_one] using isKotheSeq_zero_iff.mp x.mem 0
      map_add' := fun _ _ ↦ by ext j; simp
      map_smul' := fun _ _ ↦ by ext j; simp }
  let invFun : C₀(J, 𝕜) →ₗ[𝕜] KotheSeqSpace 𝕜 (constOneMatrix J) 0 :=
    { toFun := fun f ↦ ⟨⇑f, isKotheSeq_zero_iff.mpr fun _ ↦ by
        simpa only [constOneMatrix_apply, mul_one] using
          tendsto_zero_iff_norm_tendsto_zero.mp f.tendsto_cofinite⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hnorm : ∀ x : KotheSeqSpace 𝕜 (constOneMatrix J) 0, ∀ k,
      seminorm 𝕜 (constOneMatrix J) 0 k x = ‖toFun x‖ := fun x k ↦ by
    rw [seminorm_eq_iSup, ZeroAtInftyContinuousMap.norm_eq_iSup_norm]; simp [toFun]
  have hright : toFun.comp invFun = LinearMap.id := by
    ext f j; exact congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete (⇑f) _) j
  have hleft : invFun.comp toFun = LinearMap.id := by
    ext x j; exact congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete (⇑x) _) j
  { toLinearEquiv := LinearEquiv.ofLinearMap toFun invFun hright hleft
    continuous_toFun :=
      (withSeminorms 𝕜 (constOneMatrix J) 0).continuous_normedSpace_rng C₀(J, 𝕜) toFun
        ⟨{0}, 1, fun x ↦ by
          simp only [Seminorm.comp_apply, coe_normSeminorm, Finset.sup_singleton, one_smul,
            hnorm x 0, le_rfl]⟩
    continuous_invFun :=
      (norm_withSeminorms 𝕜 C₀(J, 𝕜)).continuous_of_isBounded
        (withSeminorms 𝕜 (constOneMatrix J) 0) invFun fun k ↦
        ⟨{()}, 1, fun f ↦ by
          simp only [Seminorm.comp_apply, Finset.sup_singleton, one_smul, coe_normSeminorm]
          have hfi : toFun (invFun f) = f := LinearMap.congr_fun hright f
          rw [hnorm (invFun f) k, hfi]⟩ }

@[simp, grind =]
theorem equivC0_apply [TopologicalSpace J] [DiscreteTopology J]
    (x : KotheSeqSpace 𝕜 (constOneMatrix J) 0) (j : J) : equivC0 (𝕜 := 𝕜) x j = x j :=
  congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete (⇑x) _) j

@[simp, grind =]
theorem equivC0_symm_apply [TopologicalSpace J] [DiscreteTopology J]
    (f : C₀(J, 𝕜)) (j : J) : (equivC0 (𝕜 := 𝕜)).symm f j = f j := rfl

/-- Every seminorm on `KotheSeqSpace 𝕜 (constOneMatrix J) 0` equals `‖equivC0 x‖`. -/
theorem seminorm_constOne_zero_eq_norm [TopologicalSpace J] [DiscreteTopology J]
    (k : ℕ) (x : KotheSeqSpace 𝕜 (constOneMatrix J) 0) :
    seminorm 𝕜 (constOneMatrix J) 0 k x = ‖equivC0 x‖ := by
  rw [seminorm_eq_iSup, ZeroAtInftyContinuousMap.norm_eq_iSup_norm]; simp

/-- Canonical topological linear isomorphism
`KotheSeqSpace 𝕜 (constOneMatrix J) p ≃L[𝕜] lp (fun _ : J ↦ 𝕜) (ENNReal.ofReal p)` for `1 ≤ p`. -/
@[expose]
noncomputable def equivLp {p : ℝ} (hp : 1 ≤ p)
    [ValidParams (constOneMatrix J) p] [Fact (1 ≤ ENNReal.ofReal p)] :
    KotheSeqSpace 𝕜 (constOneMatrix J) p ≃L[𝕜] lp (fun _ : J ↦ 𝕜) (ENNReal.ofReal p) :=
  have hp_pos : 0 < p := by linarith
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  let toFun : KotheSeqSpace 𝕜 (constOneMatrix J) p →ₗ[𝕜]
      lp (fun _ : J ↦ 𝕜) (ENNReal.ofReal p) :=
    { toFun := fun x ↦ ⟨⇑x, (memℓp_gen_iff (by rwa [htoReal])).mpr <| by
        rw [htoReal]
        simpa only [constOneMatrix_apply, mul_one] using
          (isKotheSeq_of_one_le_iff hp).mp x.mem 0⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let invFun : lp (fun _ : J ↦ 𝕜) (ENNReal.ofReal p) →ₗ[𝕜]
      KotheSeqSpace 𝕜 (constOneMatrix J) p :=
    { toFun := fun f ↦ ⟨⇑f, (isKotheSeq_of_one_le_iff hp).mpr fun _ ↦ by
        have hf := (memℓp_gen_iff (by rwa [htoReal])).mp (lp.memℓp f)
        rw [htoReal] at hf; simpa only [constOneMatrix_apply, mul_one] using hf⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hnorm : ∀ x : KotheSeqSpace 𝕜 (constOneMatrix J) p, ∀ k,
      seminorm 𝕜 (constOneMatrix J) p k x = ‖toFun x‖ := fun x k ↦ by
    rw [seminorm_eq_tsum hp, lp.norm_eq_tsum_rpow (by rwa [htoReal]), htoReal]
    simp only [constOneMatrix_apply, mul_one]; rfl
  { toLinearEquiv := LinearEquiv.ofLinearMap toFun invFun (by ext; rfl) (by ext; rfl)
    continuous_toFun :=
      (withSeminorms 𝕜 (constOneMatrix J) p).continuous_normedSpace_rng
        (lp (fun _ : J ↦ 𝕜) (ENNReal.ofReal p)) toFun
        ⟨{0}, 1, fun x ↦ by
          simp only [Seminorm.comp_apply, coe_normSeminorm, Finset.sup_singleton, one_smul,
            hnorm x 0, le_rfl]⟩
    continuous_invFun :=
      (norm_withSeminorms 𝕜 (lp (fun _ : J ↦ 𝕜) (ENNReal.ofReal p))).continuous_of_isBounded
        (withSeminorms 𝕜 (constOneMatrix J) p) invFun fun k ↦
        ⟨{()}, 1, fun f ↦ by
          simp only [Seminorm.comp_apply, Finset.sup_singleton, one_smul, coe_normSeminorm]
          rw [hnorm (invFun f) k]; exact le_rfl⟩ }

@[simp, grind =]
theorem equivLp_apply {p : ℝ} (hp : 1 ≤ p)
    [ValidParams (constOneMatrix J) p] [Fact (1 ≤ ENNReal.ofReal p)]
    (x : KotheSeqSpace 𝕜 (constOneMatrix J) p) (j : J) : equivLp (𝕜 := 𝕜) hp x j = x j := rfl

@[simp, grind =]
theorem equivLp_symm_apply {p : ℝ} (hp : 1 ≤ p)
    [ValidParams (constOneMatrix J) p] [Fact (1 ≤ ENNReal.ofReal p)]
    (f : lp (fun _ : J ↦ 𝕜) (ENNReal.ofReal p)) (j : J) :
    (equivLp (𝕜 := 𝕜) hp).symm f j = f j := rfl

/-- Every seminorm on `KotheSeqSpace 𝕜 (constOneMatrix J) p` (`1 ≤ p`) equals `‖equivLp hp x‖`. -/
theorem seminorm_constOne_eq_norm_lp {p : ℝ} (hp : 1 ≤ p)
    [ValidParams (constOneMatrix J) p] [Fact (1 ≤ ENNReal.ofReal p)]
    (k : ℕ) (x : KotheSeqSpace 𝕜 (constOneMatrix J) p) :
    seminorm 𝕜 (constOneMatrix J) p k x = ‖equivLp hp x‖ := by
  have hp_pos : 0 < p := by linarith
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  rw [seminorm_eq_tsum hp, lp.norm_eq_tsum_rpow (by rwa [htoReal]), htoReal]; simp

end CanonicalEquivs

/-- The unilateral rapidly decreasing power-series Köthe matrix `A n k = (n + 1) ^ k` on `ℕ`,
defining the unilateral Schwartz space `s(ℕ)`. -/
@[expose]
def natRapidlyDecreasingMatrix (n k : ℕ) : ℝ := ((n : ℝ) + 1) ^ k

@[simp, grind =]
theorem natRapidlyDecreasingMatrix_apply (n k : ℕ) :
    natRapidlyDecreasingMatrix n k = ((n : ℝ) + 1) ^ k := rfl

/-- Every entry of `natRapidlyDecreasingMatrix` is strictly positive. -/
theorem natRapidlyDecreasingMatrix_pos (n k : ℕ) : 0 < natRapidlyDecreasingMatrix n k := by
  rw [natRapidlyDecreasingMatrix_apply]; positivity

/-- `natRapidlyDecreasingMatrix` is a Köthe matrix on `ℕ`. -/
theorem isKotheMatrix_natRapidlyDecreasing : IsKotheMatrix natRapidlyDecreasingMatrix :=
  ⟨fun n k ↦ (natRapidlyDecreasingMatrix_pos n k).le,
    fun n _ _ hkm ↦ pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hkm,
    fun n ↦ ⟨0, natRapidlyDecreasingMatrix_pos n 0⟩⟩

/-- Canonical `ValidParams` instance for `natRapidlyDecreasingMatrix` at `p = 1`. -/
instance instValidParamsNatRapidlyDecreasingOne : ValidParams natRapidlyDecreasingMatrix 1 :=
  ⟨isKotheMatrix_natRapidlyDecreasing, Or.inr le_rfl⟩

/-- The bilateral rapidly decreasing Köthe matrix `A j k = (|j| + 1) ^ (k + 1)` on `ℤ`
(with `0`-indexed `k : ℕ` matching `1`-indexed `k ≥ 1`), defining the Fréchet space `s(ℤ)`. -/
@[expose]
def rapidlyDecreasingMatrix (j : ℤ) (k : ℕ) : ℝ := ((|j| : ℝ) + 1) ^ (k + 1)

@[simp, grind =]
theorem rapidlyDecreasingMatrix_apply (j : ℤ) (k : ℕ) :
    rapidlyDecreasingMatrix j k = ((|j| : ℝ) + 1) ^ (k + 1) := rfl

/-- `rapidlyDecreasingMatrix` is a Köthe matrix on `ℤ`. -/
theorem isKotheMatrix_rapidlyDecreasing : IsKotheMatrix rapidlyDecreasingMatrix := by
  have h0 : ∀ j : ℤ, (0 : ℝ) ≤ (|j| : ℝ) := fun j ↦ by exact_mod_cast abs_nonneg j
  refine ⟨fun j k ↦ pow_nonneg (by linarith [h0 j]) _,
    fun j k m hkm ↦ pow_le_pow_right₀ (by linarith [h0 j]) (Nat.add_le_add_right hkm 1),
    fun j ↦ ⟨0, pow_pos (by linarith [h0 j]) _⟩⟩

/-- Canonical `ValidParams` instance for `rapidlyDecreasingMatrix` at `p = 1` (the space `s(ℤ)`). -/
instance instValidParamsRapidlyDecreasingOne : ValidParams rapidlyDecreasingMatrix 1 :=
  ⟨isKotheMatrix_rapidlyDecreasing, Or.inr le_rfl⟩

/-- The positive half-line Köthe matrix on `ℤ`: `A j k = 1` if `-(k + 1 : ℤ) < j` and `0`
otherwise (`0`-indexed counterpart of `a_{j,k} = 1` for `j > -k`, `k ≥ 1`). -/
@[expose]
def halfPlaneMatrix (j : ℤ) (k : ℕ) : ℝ := if -((k + 1 : ℕ) : ℤ) < j then 1 else 0

@[simp, grind =]
theorem halfPlaneMatrix_apply (j : ℤ) (k : ℕ) :
    halfPlaneMatrix j k = if -((k + 1 : ℕ) : ℤ) < j then 1 else 0 := rfl

/-- `halfPlaneMatrix` is a Köthe matrix on `ℤ`. -/
theorem isKotheMatrix_halfPlane : IsKotheMatrix halfPlaneMatrix := by
  refine ⟨fun j k ↦ by dsimp [halfPlaneMatrix]; split_ifs <;> norm_num,
    fun j k m hkm ↦ ?_, fun j ↦ ⟨j.natAbs, by
      dsimp [halfPlaneMatrix]; rw [ite_eq_left (by omega)]; exact zero_lt_one⟩⟩
  dsimp [halfPlaneMatrix]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_le_of_lt (by omega) h1) h2
  · exact zero_le_one
  · exact le_rfl

/-- The `k`-th column support of `halfPlaneMatrix` is `Set.Ioi (-((k + 1 : ℕ) : ℤ))`. -/
theorem support_halfPlaneMatrix (k : ℕ) :
    support halfPlaneMatrix k = Set.Ioi (-((k + 1 : ℕ) : ℤ)) := by
  ext j; simp only [mem_support_iff, halfPlaneMatrix_apply, Set.mem_Ioi]
  split_ifs with h
  · exact iff_of_true zero_lt_one h
  · exact iff_of_false (lt_irrefl _) h

/-- Every column support of `halfPlaneMatrix` is a proper subset of `ℤ`. -/
theorem support_halfPlaneMatrix_ne_univ (k : ℕ) : support halfPlaneMatrix k ≠ Set.univ := by
  rw [support_halfPlaneMatrix]; intro h
  have hmem : -((k + 1 : ℕ) : ℤ) ∈ Set.Ioi (-((k + 1 : ℕ) : ℤ)) := h ▸ Set.mem_univ _
  exact lt_irrefl _ (Set.mem_Ioi.mp hmem)

/-- The negative half-line Köthe matrix on `ℤ`: `A j k = 1` if `j < (k + 1 : ℤ)` and `0`
otherwise, symmetric to `halfPlaneMatrix`. -/
@[expose]
def negHalfPlaneMatrix (j : ℤ) (k : ℕ) : ℝ := if j < ((k + 1 : ℕ) : ℤ) then 1 else 0

@[simp, grind =]
theorem negHalfPlaneMatrix_apply (j : ℤ) (k : ℕ) :
    negHalfPlaneMatrix j k = if j < ((k + 1 : ℕ) : ℤ) then 1 else 0 := rfl

/-- `negHalfPlaneMatrix` is a Köthe matrix on `ℤ`. -/
theorem isKotheMatrix_negHalfPlane : IsKotheMatrix negHalfPlaneMatrix := by
  refine ⟨fun j k ↦ by dsimp [negHalfPlaneMatrix]; split_ifs <;> norm_num,
    fun j k m hkm ↦ ?_, fun j ↦ ⟨j.natAbs, by
      dsimp [negHalfPlaneMatrix]; rw [ite_eq_left (by omega)]; exact zero_lt_one⟩⟩
  dsimp [negHalfPlaneMatrix]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h1 (by omega)) h2
  · exact zero_le_one
  · exact le_rfl

/-- The `k`-th column support of `negHalfPlaneMatrix` is `Set.Iio (((k + 1 : ℕ) : ℤ))`. -/
theorem support_negHalfPlaneMatrix (k : ℕ) :
    support negHalfPlaneMatrix k = Set.Iio (((k + 1 : ℕ) : ℤ)) := by
  ext j; simp only [mem_support_iff, negHalfPlaneMatrix_apply, Set.mem_Iio]
  split_ifs with h
  · exact iff_of_true zero_lt_one h
  · exact iff_of_false (lt_irrefl _) h

/-- Every column support of `negHalfPlaneMatrix` is a proper subset of `ℤ`. -/
theorem support_negHalfPlaneMatrix_ne_univ (k : ℕ) : support negHalfPlaneMatrix k ≠ Set.univ := by
  rw [support_negHalfPlaneMatrix]; intro h
  have hmem : ((k + 1 : ℕ) : ℤ) ∈ Set.Iio (((k + 1 : ℕ) : ℤ)) := h ▸ Set.mem_univ _
  exact lt_irrefl _ (Set.mem_Iio.mp hmem)

/-- Positive nontrivial witness: `KotheSeqSpace 𝕜 (constOneMatrix ℤ) 0` is a nontrivial Fréchet
space. -/
theorem nontrivial_and_isFrechetSpace_constOne_zero (𝕜 : Type*) [RCLike 𝕜] :
    Nontrivial (KotheSeqSpace 𝕜 (constOneMatrix ℤ) 0) ∧
      IsFrechetSpace 𝕜 (KotheSeqSpace 𝕜 (constOneMatrix ℤ) 0) := by
  refine ⟨⟨⟨single 0 1, 0, fun h ↦ ?_⟩⟩, inferInstance⟩
  have h0 := congrArg (fun x : KotheSeqSpace 𝕜 (constOneMatrix ℤ) 0 ↦ x 0) h
  simp at h0

/-- Negative witness for `IsKotheMatrix`: the zero matrix on `ℤ` is not a Köthe matrix. -/
theorem not_isKotheMatrix_zero : ¬ IsKotheMatrix (fun (_ : ℤ) (_ : ℕ) ↦ (0 : ℝ)) := by
  intro h; obtain ⟨k, hk⟩ := h.exists_pos 0; exact lt_irrefl (0 : ℝ) hk

end Examples

end KotheSeqSpace
