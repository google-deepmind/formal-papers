/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Differential Grouping, Recursive Mixing, and Logarithmic Grouping

Algebraic and analytic foundations of finite-difference differential grouping (DG), set-to-set
recursive differential grouping (RDG), and logarithmic dual differential grouping (DDG) for
separable and partially separable optimization:

1. **Coordinate perturbations and mixed second differences**: single-coordinate shift
   `PaperLib.Optimization.coordShift`, single-coordinate replacement
   `PaperLib.Optimization.coordReplace`, forward difference
   `PaperLib.Optimization.coordForwardDiff`, pairwise DG cross-interaction residual
   `PaperLib.Optimization.dgCrossResidual`, and general vector second-order mixed difference
   `PaperLib.Optimization.rdgMixedDiff` over an `AddCommMonoid` with values in an `AddCommGroup`,
   together with symmetry, linearity, cocycle splitting
   `PaperLib.Optimization.rdgMixedDiff_add_right`, and the exact bridge
   `PaperLib.Optimization.dgCrossResidual_eq_rdgMixedDiff`.
2. **Exact additive-decomposition characterization and multi-block RDG**: exact equivalence
   `PaperLib.Optimization.exists_additive_split_iff_rdgMixedDiff_eq_zero` between an additive split
   `f x = φ x + ψ x` across `(S, Sᶜ)` and vanishing of `rdgMixedDiff` on perturbations supported in
   `S` and `Sᶜ`; multi-block RDG soundness, contrapositive block-intersection detection
   `PaperLib.Optimization.exists_block_inter_nonempty_of_rdgMixedDiff_ne_zero`, pairwise DG
   specialization `PaperLib.Optimization.exists_block_mem_of_dgCrossResidual_ne_zero`,
   pairwise-disjoint block isolation, and binary-split RDG dichotomy
   `PaperLib.Optimization.rdgMixedDiff_ne_zero_left_or_right`.
3. **Logarithmic DDG**: logarithmic forward difference `PaperLib.Optimization.logForwardDiff` and
   cross-residual `PaperLib.Optimization.ddgCrossResidual`, multiplicative-block vanishing and
   detection under strict positivity.

## Main declarations

- `PaperLib.Optimization.coordShift`, `PaperLib.Optimization.coordReplace`,
  `PaperLib.Optimization.coordForwardDiff`, `PaperLib.Optimization.dgCrossResidual`,
  `PaperLib.Optimization.rdgMixedDiff`, `PaperLib.Optimization.rdgMixedDiff_comm`,
  `PaperLib.Optimization.rdgMixedDiff_add_right`,
  `PaperLib.Optimization.dgCrossResidual_eq_rdgMixedDiff`.
- `PaperLib.Optimization.exists_additive_split_iff_rdgMixedDiff_eq_zero`,
  `PaperLib.Optimization.rdgMixedDiff_eq_zero_of_forall_not_inter_nonempty`,
  `PaperLib.Optimization.exists_block_inter_nonempty_of_rdgMixedDiff_ne_zero`,
  `PaperLib.Optimization.rdgMixedDiff_eq_zero_of_pairwiseDisjoint`,
  `PaperLib.Optimization.exists_block_mem_of_dgCrossResidual_ne_zero`,
  `PaperLib.Optimization.dgCrossResidual_eq_zero_of_pairwiseDisjoint`,
  `PaperLib.Optimization.rdgMixedDiff_ne_zero_left_or_right`,
  `PaperLib.Optimization.exists_binary_split_rdgMixedDiff_ne_zero`,
  `PaperLib.Optimization.exists_block_inter_left_or_right_of_rdgMixedDiff_ne_zero`.
- `PaperLib.Optimization.logForwardDiff`, `PaperLib.Optimization.ddgCrossResidual`,
  `PaperLib.Optimization.ddgCrossResidual_eq_zero_of_forall_not_mem_both`,
  `PaperLib.Optimization.exists_block_mem_of_ddgCrossResidual_ne_zero`,
  `PaperLib.Optimization.ddgCrossResidual_eq_zero_of_pairwiseDisjoint`.

## References

* Maojiang Tian, Minyang Chen, Wei Du, Yang Tang, Yaochu Jin, et al., *A Composite Decomposition
  Method for Large-Scale Global Optimization*, arXiv:2403.01192 (2024) (source licensed under CC
  BY 4.0).
-/

public section

namespace PaperLib.Optimization

/-! ### 1. Coordinate Perturbations and Second-Order Mixed Differences -/

section CoordReplace

variable {ι : Type*} {α : ι → Type*}

/-- Replace coordinate `i` of a dependent tuple `x : ∀ i, α i` with `a : α i`, leaving all other
coordinates unchanged. Wraps `Function.update` classically to avoid threading `[DecidableEq ι]`
through downstream differential-grouping definitions and theorems. -/
noncomputable def coordReplace (x : ∀ i, α i) (i : ι) (a : α i) : ∀ j, α j := by
  classical exact Function.update x i a

lemma coordReplace_def [DecidableEq ι] (x : ∀ i, α i) (i : ι) (a : α i) :
    coordReplace x i a = Function.update x i a := by
  unfold coordReplace; congr!

@[simp, grind =] lemma coordReplace_same (x : ∀ i, α i) (i : ι) (a : α i) :
    coordReplace x i a i = a := by classical simp [coordReplace_def]

@[simp, grind =] lemma coordReplace_ne (x : ∀ i, α i) {i j : ι} (a : α i) (h : j ≠ i) :
    coordReplace x i a j = x j := by classical simp [coordReplace_def, h]

@[simp, grind =] lemma coordReplace_self (x : ∀ i, α i) (i : ι) :
    coordReplace x i (x i) = x := by classical simp [coordReplace_def]

@[simp, grind =] lemma coordReplace_idem (x : ∀ i, α i) (i : ι) (a b : α i) :
    coordReplace (coordReplace x i a) i b = coordReplace x i b := by
  classical simp [coordReplace_def]

/-- Coordinate replacements at distinct indices commute. -/
theorem coordReplace_comm (x : ∀ i, α i) {i j : ι} (h : i ≠ j) (a : α i) (b : α j) :
    coordReplace (coordReplace x i a) j b = coordReplace (coordReplace x j b) i a := by
  classical simpa [coordReplace_def] using Function.update_comm h a b x

end CoordReplace

section CoordShift

variable {ι : Type*} {α : ι → Type*}

section Add

variable [∀ i, Add (α i)]

/-- Shift coordinate `i` of `x : ∀ i, α i` by `δ : α i`, leaving all other coordinates
unchanged. -/
noncomputable def coordShift (x : ∀ i, α i) (i : ι) (δ : α i) : ∀ j, α j := by
  classical exact Function.update x i (x i + δ)

lemma coordShift_def [DecidableEq ι] (x : ∀ i, α i) (i : ι) (δ : α i) :
    coordShift x i δ = Function.update x i (x i + δ) := by
  unfold coordShift; congr!

/-- Expressing `coordShift` as `coordReplace` at coordinate `i` with `x i + δ`. -/
theorem coordShift_eq_coordReplace (x : ∀ i, α i) (i : ι) (δ : α i) :
    coordShift x i δ = coordReplace x i (x i + δ) := by
  classical simp [coordShift_def, coordReplace_def]

@[simp, grind =] lemma coordShift_same (x : ∀ i, α i) (i : ι) (δ : α i) :
    coordShift x i δ i = x i + δ := by
  rw [coordShift_eq_coordReplace, coordReplace_same]

@[simp, grind =] lemma coordShift_ne (x : ∀ i, α i) {i j : ι} (δ : α i) (h : j ≠ i) :
    coordShift x i δ j = x j := by
  rw [coordShift_eq_coordReplace, coordReplace_ne _ _ h]

@[simp, grind =] lemma coordShift_coordReplace_same (x : ∀ i, α i) (i : ι) (a δ : α i) :
    coordShift (coordReplace x i a) i δ = coordReplace x i (a + δ) := by
  rw [coordShift_eq_coordReplace, coordReplace_same, coordReplace_idem]

/-- Shifting coordinate `i` commutes with replacing a distinct coordinate `j`. -/
theorem coordShift_coordReplace_ne (x : ∀ i, α i) {i j : ι} (h : i ≠ j) (b : α j) (δ : α i) :
    coordShift (coordReplace x j b) i δ = coordReplace (coordShift x i δ) j b := by
  rw [coordShift_eq_coordReplace, coordReplace_ne _ _ h, coordShift_eq_coordReplace,
    coordReplace_comm _ h.symm]

end Add

@[simp, grind =] lemma coordShift_zero [∀ i, AddZeroClass (α i)] (x : ∀ i, α i) (i : ι) :
    coordShift x i 0 = x := by
  rw [coordShift_eq_coordReplace, add_zero, coordReplace_self]

end CoordShift

section CoordForwardDiffAndDG

variable {ι G : Type*} {α : ι → Type*} [∀ i, Add (α i)] [AddCommGroup G]

/-- Single-coordinate forward finite difference `f (coordShift x i δ) - f x`. -/
@[expose] noncomputable def coordForwardDiff (f : (∀ i, α i) → G) (i : ι) (δ : α i)
    (x : ∀ i, α i) : G :=
  f (coordShift x i δ) - f x

lemma coordForwardDiff_def (f : (∀ i, α i) → G) (i : ι) (δ : α i) (x : ∀ i, α i) :
    coordForwardDiff f i δ x = f (coordShift x i δ) - f x := by rfl

/-- Additivity of `coordForwardDiff` in the objective function. -/
theorem coordForwardDiff_add (f g : (∀ i, α i) → G) (i : ι) (δ : α i) (x : ∀ i, α i) :
    coordForwardDiff (fun z ↦ f z + g z) i δ x =
      coordForwardDiff f i δ x + coordForwardDiff g i δ x := by
  simp only [coordForwardDiff_def]; abel

/-- Finite-sum linearity of `coordForwardDiff` in the objective function. -/
theorem coordForwardDiff_sum {κ : Type*} (s : Finset κ) (fk : κ → (∀ i, α i) → G)
    (i : ι) (δ : α i) (x : ∀ i, α i) :
    coordForwardDiff (fun z ↦ ∑ k ∈ s, fk k z) i δ x =
      ∑ k ∈ s, coordForwardDiff (fk k) i δ x := by
  simp only [coordForwardDiff_def, Finset.sum_sub_distrib]

/-- Pairwise differential grouping (DG) interaction residual comparing the forward difference of `f`
in coordinate `p` (from `a` to `a + δ`) at two values `b₁` and `b₂` of coordinate `q`. -/
@[expose] noncomputable def dgCrossResidual (f : (∀ i, α i) → G) (p q : ι) (δ a : α p)
    (b₁ b₂ : α q) (x : ∀ i, α i) : G :=
  coordForwardDiff f p δ (coordReplace (coordReplace x p a) q b₁) -
    coordForwardDiff f p δ (coordReplace (coordReplace x p a) q b₂)

lemma dgCrossResidual_def (f : (∀ i, α i) → G) (p q : ι) (δ a : α p) (b₁ b₂ : α q)
    (x : ∀ i, α i) :
    dgCrossResidual f p q δ a b₁ b₂ x =
      coordForwardDiff f p δ (coordReplace (coordReplace x p a) q b₁) -
        coordForwardDiff f p δ (coordReplace (coordReplace x p a) q b₂) := by rfl

@[simp, grind =] lemma dgCrossResidual_self_right (f : (∀ i, α i) → G) (p q : ι) (δ a : α p)
    (b : α q) (x : ∀ i, α i) :
    dgCrossResidual f p q δ a b b x = 0 := by simp [dgCrossResidual_def]

/-- Antisymmetry of `dgCrossResidual` upon swapping `b₁` and `b₂`. -/
theorem dgCrossResidual_skew (f : (∀ i, α i) → G) (p q : ι) (δ a : α p) (b₁ b₂ : α q)
    (x : ∀ i, α i) :
    dgCrossResidual f p q δ a b₂ b₁ x = -dgCrossResidual f p q δ a b₁ b₂ x := by
  simp only [dgCrossResidual_def]; abel

/-- Additivity of `dgCrossResidual` in the objective function. -/
theorem dgCrossResidual_add (f g : (∀ i, α i) → G) (p q : ι) (δ a : α p) (b₁ b₂ : α q)
    (x : ∀ i, α i) :
    dgCrossResidual (fun z ↦ f z + g z) p q δ a b₁ b₂ x =
      dgCrossResidual f p q δ a b₁ b₂ x + dgCrossResidual g p q δ a b₁ b₂ x := by
  simp only [dgCrossResidual_def, coordForwardDiff_add]; abel

/-- Finite-sum linearity of `dgCrossResidual` in the objective function. -/
theorem dgCrossResidual_sum {κ : Type*} (s : Finset κ) (fk : κ → (∀ i, α i) → G)
    (p q : ι) (δ a : α p) (b₁ b₂ : α q) (x : ∀ i, α i) :
    dgCrossResidual (fun z ↦ ∑ k ∈ s, fk k z) p q δ a b₁ b₂ x =
      ∑ k ∈ s, dgCrossResidual (fk k) p q δ a b₁ b₂ x := by
  simp only [dgCrossResidual_def, coordForwardDiff_sum, Finset.sum_sub_distrib]

end CoordForwardDiffAndDG

@[simp, grind =] lemma coordForwardDiff_zero {ι G : Type*} {α : ι → Type*}
    [∀ i, AddZeroClass (α i)] [AddCommGroup G] (f : (∀ i, α i) → G) (i : ι) (x : ∀ i, α i) :
    coordForwardDiff f i 0 x = 0 := by simp [coordForwardDiff_def]

section RdgMixedDiff

variable {E G : Type*} [AddCommMonoid E] [AddCommGroup G]

/-- Second-order vector mixed finite difference
`f (x + u₁ + u₂) - f (x + u₂) - (f (x + u₁) - f x)` used in recursive differential grouping
(RDG). -/
@[expose] def rdgMixedDiff (f : E → G) (x u₁ u₂ : E) : G :=
  f (x + u₁ + u₂) - f (x + u₂) - (f (x + u₁) - f x)

lemma rdgMixedDiff_def (f : E → G) (x u₁ u₂ : E) :
    rdgMixedDiff f x u₁ u₂ = f (x + u₁ + u₂) - f (x + u₂) - (f (x + u₁) - f x) := by rfl

/-- Symmetry of `rdgMixedDiff` in the perturbation vectors `u₁` and `u₂`. -/
theorem rdgMixedDiff_comm (f : E → G) (x u₁ u₂ : E) :
    rdgMixedDiff f x u₁ u₂ = rdgMixedDiff f x u₂ u₁ := by
  simp only [rdgMixedDiff_def, add_right_comm x u₁ u₂]; abel

@[simp, grind =] lemma rdgMixedDiff_zero_left (f : E → G) (x u₂ : E) :
    rdgMixedDiff f x 0 u₂ = 0 := by simp [rdgMixedDiff_def]

@[simp, grind =] lemma rdgMixedDiff_zero_right (f : E → G) (x u₁ : E) :
    rdgMixedDiff f x u₁ 0 = 0 := by simp [rdgMixedDiff_def]

@[simp] lemma rdgMixedDiff_const (c : G) (x u₁ u₂ : E) :
    rdgMixedDiff (fun _ ↦ c) x u₁ u₂ = 0 := by simp [rdgMixedDiff_def]

/-- Additivity of `rdgMixedDiff` in the objective function. -/
theorem rdgMixedDiff_add (f g : E → G) (x u₁ u₂ : E) :
    rdgMixedDiff (fun z ↦ f z + g z) x u₁ u₂ =
      rdgMixedDiff f x u₁ u₂ + rdgMixedDiff g x u₁ u₂ := by
  simp only [rdgMixedDiff_def]; abel

/-- Negation linearity of `rdgMixedDiff` in the objective function. -/
theorem rdgMixedDiff_neg (f : E → G) (x u₁ u₂ : E) :
    rdgMixedDiff (fun z ↦ -f z) x u₁ u₂ = -rdgMixedDiff f x u₁ u₂ := by
  simp only [rdgMixedDiff_def]; abel

/-- Subtraction linearity of `rdgMixedDiff` in the objective function. -/
theorem rdgMixedDiff_sub (f g : E → G) (x u₁ u₂ : E) :
    rdgMixedDiff (fun z ↦ f z - g z) x u₁ u₂ =
      rdgMixedDiff f x u₁ u₂ - rdgMixedDiff g x u₁ u₂ := by
  simp only [rdgMixedDiff_def]; abel

/-- Scalar-multiplication linearity of `rdgMixedDiff` in the objective function. -/
theorem rdgMixedDiff_smul {R : Type*} [DistribSMul R G] (c : R) (f : E → G) (x u₁ u₂ : E) :
    rdgMixedDiff (fun z ↦ c • f z) x u₁ u₂ = c • rdgMixedDiff f x u₁ u₂ := by
  simp only [rdgMixedDiff_def, smul_sub]

/-- Finite-sum linearity of `rdgMixedDiff` in the objective function. -/
theorem rdgMixedDiff_sum {κ : Type*} (s : Finset κ) (fk : κ → E → G) (x u₁ u₂ : E) :
    rdgMixedDiff (fun z ↦ ∑ k ∈ s, fk k z) x u₁ u₂ =
      ∑ k ∈ s, rdgMixedDiff (fk k) x u₁ u₂ := by
  simp only [rdgMixedDiff_def, Finset.sum_sub_distrib]

/-- Right cocycle (binary-split) identity for `rdgMixedDiff` in the second perturbation argument:
splitting `v₁ + v₂` decomposes the mixed difference into one at anchor `x + v₁` and one at `x`. -/
theorem rdgMixedDiff_add_right (f : E → G) (x u₁ v₁ v₂ : E) :
    rdgMixedDiff f x u₁ (v₁ + v₂) =
      rdgMixedDiff f (x + v₁) u₁ v₂ + rdgMixedDiff f x u₁ v₁ := by
  simp only [rdgMixedDiff_def]
  have h1 : x + v₁ + u₁ + v₂ = x + u₁ + (v₁ + v₂) := by rw [add_right_comm x v₁ u₁, add_assoc]
  rw [h1, add_assoc x v₁ v₂, add_right_comm x v₁ u₁]
  abel

/-- Left cocycle identity for `rdgMixedDiff` in the first perturbation argument. -/
theorem rdgMixedDiff_add_left (f : E → G) (x u₁ u₂ v : E) :
    rdgMixedDiff f x (u₁ + u₂) v =
      rdgMixedDiff f (x + u₁) u₂ v + rdgMixedDiff f x u₁ v := by
  rw [rdgMixedDiff_comm f x (u₁ + u₂) v, rdgMixedDiff_add_right,
    rdgMixedDiff_comm f (x + u₁) v u₂, rdgMixedDiff_comm f x v u₁]

/-- Non-vanishing dichotomy for a sum of right perturbations `v₁ + v₂`: if
`rdgMixedDiff f x u₁ (v₁ + v₂) ≠ 0`, then at least one of `rdgMixedDiff f x u₁ v₁` or
`rdgMixedDiff f (x + v₁) u₁ v₂` is nonzero. -/
theorem rdgMixedDiff_ne_zero_left_or_right {f : E → G} {x u₁ v₁ v₂ : E}
    (hNe : rdgMixedDiff f x u₁ (v₁ + v₂) ≠ 0) :
    rdgMixedDiff f x u₁ v₁ ≠ 0 ∨ rdgMixedDiff f (x + v₁) u₁ v₂ ≠ 0 := by
  by_contra hZero
  push Not at hZero
  rw [rdgMixedDiff_add_right, hZero.2, hZero.1, add_zero] at hNe
  exact hNe rfl

end RdgMixedDiff

section BridgeDGToRDG

variable {ι G : Type*} {α : ι → Type*} [∀ i, AddCommGroup (α i)] [AddCommGroup G]

/-- Bridge between pairwise `dgCrossResidual` (for `p ≠ q`) and `rdgMixedDiff` anchored at
`coordReplace (coordReplace x p a) q b₂` along single-coordinate perturbations `coordReplace 0 p δ`
and `coordReplace 0 q (b₁ - b₂)`. -/
theorem dgCrossResidual_eq_rdgMixedDiff (f : (∀ i, α i) → G) {p q : ι} (hpq : p ≠ q)
    (δ a : α p) (b₁ b₂ : α q) (x : ∀ i, α i) :
    dgCrossResidual f p q δ a b₁ b₂ x =
      rdgMixedDiff f (coordReplace (coordReplace x p a) q b₂)
        (coordReplace 0 p δ) (coordReplace 0 q (b₁ - b₂)) := by
  let x₀ := coordReplace (coordReplace x p a) q b₂
  let u₁ : ∀ i, α i := coordReplace 0 p δ
  let u₂ : ∀ i, α i := coordReplace 0 q (b₁ - b₂)
  have hx₁ : x₀ + u₁ = coordShift x₀ p δ := by
    ext i
    by_cases hip : i = p
    · subst hip; simp [x₀, u₁, coordReplace_ne _ _ hpq]
    · simp [u₁, coordReplace_ne _ _ hip, coordShift_ne _ _ hip]
  have hx₂ : x₀ + u₂ = coordReplace (coordReplace x p a) q b₁ := by
    ext i
    by_cases hiq : i = q
    · subst hiq; simp [x₀, u₂]
    · simp [x₀, u₂, coordReplace_ne _ _ hiq]
  have hx₁₂ : x₀ + u₁ + u₂ = coordShift (coordReplace (coordReplace x p a) q b₁) p δ := by
    ext i
    by_cases hip : i = p
    · subst hip; simp [x₀, u₁, u₂, coordReplace_ne _ _ hpq]
    · by_cases hiq : i = q
      · subst hiq; simp [x₀, u₁, u₂, coordReplace_ne _ _ hpq.symm, coordShift_ne _ _ hpq.symm]
      · simp [x₀, u₁, u₂, coordReplace_ne _ _ hip, coordReplace_ne _ _ hiq, coordShift_ne _ _ hip]
  simp only [dgCrossResidual_def, coordForwardDiff_def, rdgMixedDiff_def]
  change f (coordShift (coordReplace (coordReplace x p a) q b₁) p δ) -
      f (coordReplace (coordReplace x p a) q b₁) - (f (coordShift x₀ p δ) - f x₀) =
      f (x₀ + u₁ + u₂) - f (x₀ + u₂) - (f (x₀ + u₁) - f x₀)
  rw [hx₁₂, hx₂, hx₁]

end BridgeDGToRDG

/-! ### 2. Exact Additive-Decomposition Characterization and Multi-Block RDG -/

section AdditiveCharacterizationAndRDG

section MonoidRDG

variable {ι κ G : Type*} {α : ι → Type*} [∀ i, AddCommMonoid (α i)] [AddCommGroup G]

/-- If `f` depends only on coordinates in `T` and `u₁` vanishes on `T`, then
`rdgMixedDiff f x u₁ u₂ = 0`. -/
theorem rdgMixedDiff_eq_zero_of_eq_on_left {f : (∀ i, α i) → G} {T : Set ι}
    (hDep : ∀ x y, (∀ i ∈ T, x i = y i) → f x = f y)
    {x u₁ u₂ : ∀ i, α i} (hu₁ : ∀ i ∈ T, u₁ i = 0) :
    rdgMixedDiff f x u₁ u₂ = 0 := by
  have h1 : f (x + u₁ + u₂) = f (x + u₂) := hDep _ _ fun i hi ↦ by simp [hu₁ i hi]
  have h2 : f (x + u₁) = f x := hDep _ _ fun i hi ↦ by simp [hu₁ i hi]
  simp [rdgMixedDiff_def, h1, h2]

/-- If `f` depends only on coordinates in `T` and `u₂` vanishes on `T`, then
`rdgMixedDiff f x u₁ u₂ = 0`. -/
theorem rdgMixedDiff_eq_zero_of_eq_on_right {f : (∀ i, α i) → G} {T : Set ι}
    (hDep : ∀ x y, (∀ i ∈ T, x i = y i) → f x = f y)
    {x u₁ u₂ : ∀ i, α i} (hu₂ : ∀ i ∈ T, u₂ i = 0) :
    rdgMixedDiff f x u₁ u₂ = 0 := by
  rw [rdgMixedDiff_comm]
  exact rdgMixedDiff_eq_zero_of_eq_on_left hDep hu₂

/-- Multi-block RDG soundness: if `f x = ∑ k ∈ s, fk k x` where each `fk k` depends only on block
`B k`, and no block `B k` (`k ∈ s`) intersects both `X₁` and `X₂`, then `rdgMixedDiff f x u₁ u₂ = 0`
for any perturbations `u₁` supported in `X₁` and `u₂` supported in `X₂`. -/
theorem rdgMixedDiff_eq_zero_of_forall_not_inter_nonempty
    {s : Finset κ} {B : κ → Set ι} {fk : κ → (∀ i, α i) → G} {f : (∀ i, α i) → G}
    (hf : ∀ x, f x = ∑ k ∈ s, fk k x)
    (hDep : ∀ k ∈ s, ∀ x y, (∀ i ∈ B k, x i = y i) → fk k x = fk k y)
    {X₁ X₂ : Set ι} (hNoShare : ∀ k ∈ s, ¬ ((X₁ ∩ B k).Nonempty ∧ (X₂ ∩ B k).Nonempty))
    {x u₁ u₂ : ∀ i, α i} (hu₁ : ∀ i ∉ X₁, u₁ i = 0) (hu₂ : ∀ i ∉ X₂, u₂ i = 0) :
    rdgMixedDiff f x u₁ u₂ = 0 := by
  rw [funext hf, rdgMixedDiff_sum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  by_cases h1 : (X₁ ∩ B k).Nonempty
  · have h2 : ¬ (X₂ ∩ B k).Nonempty := fun h2 ↦ hNoShare k hk ⟨h1, h2⟩
    exact rdgMixedDiff_eq_zero_of_eq_on_right (hDep k hk)
      fun i hiB ↦ hu₂ i fun hiX₂ ↦ h2 ⟨i, hiX₂, hiB⟩
  · exact rdgMixedDiff_eq_zero_of_eq_on_left (hDep k hk)
      fun i hiB ↦ hu₁ i fun hiX₁ ↦ h1 ⟨i, hiX₁, hiB⟩

/-- Unscaled contrapositive of multi-block RDG soundness: if `rdgMixedDiff f x u₁ u₂ ≠ 0` for `u₁`
supported in `X₁` and `u₂` supported in `X₂`, then some block `B k` (`k ∈ s`) intersects both `X₁`
and `X₂`. -/
theorem exists_block_inter_of_rdgMixedDiff_ne_zero
    {s : Finset κ} {B : κ → Set ι} {fk : κ → (∀ i, α i) → G} {f : (∀ i, α i) → G}
    (hf : ∀ x, f x = ∑ k ∈ s, fk k x)
    (hDep : ∀ k ∈ s, ∀ x y, (∀ i ∈ B k, x i = y i) → fk k x = fk k y)
    {X₁ X₂ : Set ι} {x u₁ u₂ : ∀ i, α i}
    (hu₁ : ∀ i ∉ X₁, u₁ i = 0) (hu₂ : ∀ i ∉ X₂, u₂ i = 0)
    (hNe : rdgMixedDiff f x u₁ u₂ ≠ 0) :
    ∃ k ∈ s, (X₁ ∩ B k).Nonempty ∧ (X₂ ∩ B k).Nonempty := by
  by_contra hNone
  exact hNe (rdgMixedDiff_eq_zero_of_forall_not_inter_nonempty hf hDep
    (fun k hk hBoth ↦ hNone ⟨k, hk, hBoth⟩) hu₁ hu₂)

/-- Multi-block RDG soundness for scaled perturbation vectors `l₁ • u₁` and `l₂ • u₂`. -/
theorem rdgMixedDiff_smul_eq_zero_of_forall_not_inter_nonempty
    {R : Type*} [Semiring R] [∀ i, Module R (α i)]
    {s : Finset κ} {B : κ → Set ι} {fk : κ → (∀ i, α i) → G} {f : (∀ i, α i) → G}
    (hf : ∀ x, f x = ∑ k ∈ s, fk k x)
    (hDep : ∀ k ∈ s, ∀ x y, (∀ i ∈ B k, x i = y i) → fk k x = fk k y)
    {X₁ X₂ : Set ι} (hNoShare : ∀ k ∈ s, ¬ ((X₁ ∩ B k).Nonempty ∧ (X₂ ∩ B k).Nonempty))
    {x u₁ u₂ : ∀ i, α i} (l₁ l₂ : R)
    (hu₁ : ∀ i ∉ X₁, u₁ i = 0) (hu₂ : ∀ i ∉ X₂, u₂ i = 0) :
    rdgMixedDiff f x (l₁ • u₁) (l₂ • u₂) = 0 :=
  rdgMixedDiff_eq_zero_of_forall_not_inter_nonempty hf hDep hNoShare
    (fun i hi ↦ by simp [hu₁ i hi]) (fun i hi ↦ by simp [hu₂ i hi])

/-- Multi-block RDG interaction detection theorem: if `rdgMixedDiff f x (l₁ • u₁) (l₂ • u₂) ≠ 0`
with `u₁` supported in `X₁` and `u₂` supported in `X₂`, then there exists `k ∈ s` whose block `B k`
intersects both `X₁` and `X₂`. -/
theorem exists_block_inter_nonempty_of_rdgMixedDiff_ne_zero
    {R : Type*} [Semiring R] [∀ i, Module R (α i)]
    {s : Finset κ} {B : κ → Set ι} {fk : κ → (∀ i, α i) → G} {f : (∀ i, α i) → G}
    (hf : ∀ x, f x = ∑ k ∈ s, fk k x)
    (hDep : ∀ k ∈ s, ∀ x y, (∀ i ∈ B k, x i = y i) → fk k x = fk k y)
    {X₁ X₂ : Set ι} {x u₁ u₂ : ∀ i, α i} {l₁ l₂ : R}
    (hu₁ : ∀ i ∉ X₁, u₁ i = 0) (hu₂ : ∀ i ∉ X₂, u₂ i = 0)
    (hNe : rdgMixedDiff f x (l₁ • u₁) (l₂ • u₂) ≠ 0) :
    ∃ k ∈ s, (X₁ ∩ B k).Nonempty ∧ (X₂ ∩ B k).Nonempty :=
  exists_block_inter_of_rdgMixedDiff_ne_zero hf hDep
    (fun i hi ↦ by simp [hu₁ i hi]) (fun i hi ↦ by simp [hu₂ i hi]) hNe

/-- Pairwise-disjoint block isolation for RDG: when `(B k)_{k ∈ s}` are pairwise disjoint, any
subset `X₁ ⊆ B k₀` (`k₀ ∈ s`) has zero mixed difference against any subset `X₂` disjoint from
`B k₀`. -/
theorem rdgMixedDiff_eq_zero_of_pairwiseDisjoint
    {s : Finset κ} {B : κ → Set ι} {fk : κ → (∀ i, α i) → G} {f : (∀ i, α i) → G}
    (hDisj : (s : Set κ).PairwiseDisjoint B)
    (hf : ∀ x, f x = ∑ k ∈ s, fk k x)
    (hDep : ∀ k ∈ s, ∀ x y, (∀ i ∈ B k, x i = y i) → fk k x = fk k y)
    {k₀ : κ} (hk₀ : k₀ ∈ s) {X₁ X₂ : Set ι}
    (hX₁ : X₁ ⊆ B k₀) (hX₂ : Disjoint X₂ (B k₀))
    {x u₁ u₂ : ∀ i, α i} (hu₁ : ∀ i ∉ X₁, u₁ i = 0) (hu₂ : ∀ i ∉ X₂, u₂ i = 0) :
    rdgMixedDiff f x u₁ u₂ = 0 := by
  refine rdgMixedDiff_eq_zero_of_forall_not_inter_nonempty hf hDep (fun k hk ⟨⟨i₁, hiX₁, hiBk⟩,
    ⟨i₂, hiX₂, hiBk₂⟩⟩ ↦ ?_) hu₁ hu₂
  have hkEq : k₀ = k := by
    by_contra hne
    exact Set.disjoint_left.mp (hDisj hk₀ hk hne) (hX₁ hiX₁) hiBk
  exact Set.disjoint_left.mp hX₂ hiX₂ (hkEq ▸ hiBk₂)

/-- Coordinate-level binary split of a non-vanishing RDG mixed difference: if `u₂` is supported in
`Y₁ ∪ Y₂` and `rdgMixedDiff f x u₁ u₂ ≠ 0`, then `u₂` decomposes into `v₁ + v₂` supported in `Y₁`
and `Y₂` respectively such that either `rdgMixedDiff f x u₁ v₁ ≠ 0` or
`rdgMixedDiff f (x + v₁) u₁ v₂ ≠ 0`. -/
theorem exists_binary_split_rdgMixedDiff_ne_zero
    {f : (∀ i, α i) → G} {Y₁ Y₂ : Set ι} {x u₁ u₂ : ∀ i, α i}
    (hu₂ : ∀ i ∉ Y₁ ∪ Y₂, u₂ i = 0) (hNe : rdgMixedDiff f x u₁ u₂ ≠ 0) :
    ∃ v₁ v₂ : ∀ i, α i, u₂ = v₁ + v₂ ∧
      (∀ i ∉ Y₁, v₁ i = 0) ∧ (∀ i ∉ Y₂, v₂ i = 0) ∧
      (rdgMixedDiff f x u₁ v₁ ≠ 0 ∨ rdgMixedDiff f (x + v₁) u₁ v₂ ≠ 0) := by
  classical
  let v₁ : ∀ i, α i := fun i ↦ if i ∈ Y₁ then u₂ i else 0
  let v₂ : ∀ i, α i := fun i ↦ if i ∈ Y₁ then 0 else u₂ i
  have hvSum : u₂ = v₁ + v₂ := by ext i; by_cases hi : i ∈ Y₁ <;> simp [v₁, v₂, hi]
  have hv₁ : ∀ i ∉ Y₁, v₁ i = 0 := fun i hi ↦ by simp [v₁, hi]
  have hv₂ : ∀ i ∉ Y₂, v₂ i = 0 := by
    intro i hiY₂
    by_cases hiY₁ : i ∈ Y₁
    · simp [v₂, hiY₁]
    · simp [v₂, hiY₁, hu₂ i fun hMem ↦ hMem.elim hiY₁ hiY₂]
  rw [hvSum] at hNe
  exact ⟨v₁, v₂, hvSum, hv₁, hv₂, rdgMixedDiff_ne_zero_left_or_right hNe⟩

/-- Set-level union dichotomy for RDG recursive search: if `rdgMixedDiff f x u₁ u₂ ≠ 0` with `u₁`
supported in `X₁` and `u₂` supported in `Y₁ ∪ Y₂`, then some block `B k` (`k ∈ s`) meeting `X₁`
also meets `Y₁` or `Y₂`. -/
theorem exists_block_inter_left_or_right_of_rdgMixedDiff_ne_zero
    {s : Finset κ} {B : κ → Set ι} {fk : κ → (∀ i, α i) → G} {f : (∀ i, α i) → G}
    (hf : ∀ x, f x = ∑ k ∈ s, fk k x)
    (hDep : ∀ k ∈ s, ∀ x y, (∀ i ∈ B k, x i = y i) → fk k x = fk k y)
    {X₁ Y₁ Y₂ : Set ι} {x u₁ u₂ : ∀ i, α i}
    (hu₁ : ∀ i ∉ X₁, u₁ i = 0) (hu₂ : ∀ i ∉ Y₁ ∪ Y₂, u₂ i = 0)
    (hNe : rdgMixedDiff f x u₁ u₂ ≠ 0) :
    (∃ k ∈ s, (X₁ ∩ B k).Nonempty ∧ (Y₁ ∩ B k).Nonempty) ∨
      (∃ k ∈ s, (X₁ ∩ B k).Nonempty ∧ (Y₂ ∩ B k).Nonempty) := by
  obtain ⟨k, hk, hX₁k, ⟨i, hiUnion, hiBk⟩⟩ :=
    exists_block_inter_of_rdgMixedDiff_ne_zero hf hDep hu₁ hu₂ hNe
  rcases hiUnion with hiY₁ | hiY₂
  · exact Or.inl ⟨k, hk, hX₁k, ⟨i, hiY₁, hiBk⟩⟩
  · exact Or.inr ⟨k, hk, hX₁k, ⟨i, hiY₂, hiBk⟩⟩

/-- Exact characterization of two-block additive separability across `(S, Sᶜ)` via second-order
mixed finite differences: `f` splits as `f x = φ x + ψ x` with `φ` depending only on `S` and `ψ`
depending only on `Sᶜ` if and only if `rdgMixedDiff f x u₁ u₂ = 0` for all anchors `x` and all
perturbations `u₁` supported in `S` and `u₂` supported in `Sᶜ`. -/
theorem exists_additive_split_iff_rdgMixedDiff_eq_zero
    (f : (∀ i, α i) → G) (S : Set ι) :
    (∃ φ ψ : (∀ i, α i) → G,
      (∀ x y, (∀ i ∈ S, x i = y i) → φ x = φ y) ∧
      (∀ x y, (∀ i ∉ S, x i = y i) → ψ x = ψ y) ∧
      ∀ x, f x = φ x + ψ x) ↔
    ∀ x u₁ u₂ : ∀ i, α i,
      (∀ i ∉ S, u₁ i = 0) → (∀ i ∈ S, u₂ i = 0) → rdgMixedDiff f x u₁ u₂ = 0 := by
  constructor
  · rintro ⟨φ, ψ, hφ, hψ, hf⟩ x u₁ u₂ hu₁ hu₂
    have hψ' : ∀ a b, (∀ i ∈ Sᶜ, a i = b i) → ψ a = ψ b :=
      fun a b hab ↦ hψ a b fun i hi ↦ hab i hi
    rw [funext hf, rdgMixedDiff_add,
      rdgMixedDiff_eq_zero_of_eq_on_right hφ hu₂,
      rdgMixedDiff_eq_zero_of_eq_on_left hψ' (fun i hi ↦ hu₁ i hi), add_zero]
  · intro hMixed
    classical
    let proj₁ : (∀ i, α i) → ∀ i, α i := fun x i ↦ if i ∈ S then x i else 0
    let proj₂ : (∀ i, α i) → ∀ i, α i := fun x i ↦ if i ∈ S then 0 else x i
    refine ⟨fun x ↦ f (proj₁ x), fun x ↦ f (proj₂ x) - f 0, ?_, ?_, ?_⟩
    · intro x y hxy
      refine congrArg f (funext fun i ↦ ?_)
      dsimp only [proj₁]; split_ifs with hi
      · exact hxy i hi
      · rfl
    · intro x y hxy
      refine congrArg (· - f 0) (congrArg f (funext fun i ↦ ?_))
      dsimp only [proj₂]; split_ifs with hi
      · rfl
      · exact hxy i hi
    · intro x
      have hZero := hMixed 0 (proj₁ x) (proj₂ x)
        (fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi)
        (fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd hi h)
      have hSum : (0 : ∀ i, α i) + proj₁ x + proj₂ x = x := by
        ext i; by_cases hi : i ∈ S <;> simp [proj₁, proj₂, hi]
      rw [rdgMixedDiff_def, hSum, zero_add, zero_add, sub_eq_zero, sub_eq_iff_eq_add] at hZero
      dsimp only; rw [hZero]; abel

end MonoidRDG

section PairwiseDG

variable {ι κ G : Type*} {α : ι → Type*} [∀ i, AddCommGroup (α i)] [AddCommGroup G]

/-- Pairwise DG interaction detection theorem: if `p ≠ q` and
`dgCrossResidual f p q δ a b₁ b₂ x ≠ 0` for `f x = ∑ k ∈ s, fk k x` where each `fk k` depends only
on `B k`, then some block `B k` (`k ∈ s`) contains both `p` and `q`. -/
theorem exists_block_mem_of_dgCrossResidual_ne_zero
    {s : Finset κ} {B : κ → Set ι} {fk : κ → (∀ i, α i) → G} {f : (∀ i, α i) → G}
    (hf : ∀ x, f x = ∑ k ∈ s, fk k x)
    (hDep : ∀ k ∈ s, ∀ x y, (∀ i ∈ B k, x i = y i) → fk k x = fk k y)
    {p q : ι} (hpq : p ≠ q) {δ a : α p} {b₁ b₂ : α q} {x : ∀ i, α i}
    (hNe : dgCrossResidual f p q δ a b₁ b₂ x ≠ 0) :
    ∃ k ∈ s, p ∈ B k ∧ q ∈ B k := by
  rw [dgCrossResidual_eq_rdgMixedDiff f hpq] at hNe
  obtain ⟨k, hk, ⟨i₁, hi₁p, hi₁B⟩, ⟨i₂, hi₂q, hi₂B⟩⟩ :=
    exists_block_inter_of_rdgMixedDiff_ne_zero (X₁ := {p}) (X₂ := {q}) hf hDep
      (fun i hi ↦ coordReplace_ne 0 δ hi) (fun i hi ↦ coordReplace_ne 0 (b₁ - b₂) hi) hNe
  rw [Set.mem_singleton_iff] at hi₁p hi₂q
  subst hi₁p hi₂q
  exact ⟨k, hk, hi₁B, hi₂B⟩

/-- Pairwise DG vanishing across distinct blocks of a pairwise-disjoint additive decomposition:
if `p ∈ B k₀` (`k₀ ∈ s`) and `q ∉ B k₀`, then `dgCrossResidual f p q δ a b₁ b₂ x = 0`. -/
theorem dgCrossResidual_eq_zero_of_pairwiseDisjoint
    {s : Finset κ} {B : κ → Set ι} {fk : κ → (∀ i, α i) → G} {f : (∀ i, α i) → G}
    (hDisj : (s : Set κ).PairwiseDisjoint B)
    (hf : ∀ x, f x = ∑ k ∈ s, fk k x)
    (hDep : ∀ k ∈ s, ∀ x y, (∀ i ∈ B k, x i = y i) → fk k x = fk k y)
    {k₀ : κ} (hk₀ : k₀ ∈ s) {p q : ι} (hp : p ∈ B k₀) (hq : q ∉ B k₀)
    (δ a : α p) (b₁ b₂ : α q) (x : ∀ i, α i) :
    dgCrossResidual f p q δ a b₁ b₂ x = 0 := by
  have hpq : p ≠ q := fun hEq ↦ hq (hEq ▸ hp)
  rw [dgCrossResidual_eq_rdgMixedDiff f hpq]
  exact rdgMixedDiff_eq_zero_of_pairwiseDisjoint (X₁ := {p}) (X₂ := {q}) hDisj hf hDep hk₀
    (Set.singleton_subset_iff.mpr hp) (Set.disjoint_singleton_left.mpr hq)
    (fun i hi ↦ coordReplace_ne 0 δ hi) (fun i hi ↦ coordReplace_ne 0 (b₁ - b₂) hi)

end PairwiseDG

end AdditiveCharacterizationAndRDG

/-! ### 3. Logarithmic Dual Differential Grouping -/

section LogarithmicDDG

section GeneralDDG

variable {ι κ : Type*} {α : ι → Type*}

section AddOnly

variable [∀ i, Add (α i)]

/-- Logarithmic single-coordinate forward finite difference
`Real.log (f (coordShift x i δ)) - Real.log (f x)`. -/
@[expose] noncomputable def logForwardDiff (f : (∀ i, α i) → ℝ) (i : ι) (δ : α i)
    (x : ∀ i, α i) : ℝ :=
  Real.log (f (coordShift x i δ)) - Real.log (f x)

lemma logForwardDiff_def (f : (∀ i, α i) → ℝ) (i : ι) (δ : α i) (x : ∀ i, α i) :
    logForwardDiff f i δ x = Real.log (f (coordShift x i δ)) - Real.log (f x) := by rfl

/-- `logForwardDiff` is `coordForwardDiff` applied to `Real.log ∘ f`. -/
theorem logForwardDiff_eq_coordForwardDiff_log (f : (∀ i, α i) → ℝ) (i : ι) (δ : α i)
    (x : ∀ i, α i) :
    logForwardDiff f i δ x = coordForwardDiff (fun z ↦ Real.log (f z)) i δ x := by rfl

/-- Logarithmic dual differential grouping (DDG) cross-interaction residual comparing
`logForwardDiff f p δ` at two values `b₁` and `b₂` of coordinate `q`. -/
@[expose] noncomputable def ddgCrossResidual (f : (∀ i, α i) → ℝ) (p q : ι) (δ a : α p)
    (b₁ b₂ : α q) (x : ∀ i, α i) : ℝ :=
  logForwardDiff f p δ (coordReplace (coordReplace x p a) q b₁) -
    logForwardDiff f p δ (coordReplace (coordReplace x p a) q b₂)

lemma ddgCrossResidual_def (f : (∀ i, α i) → ℝ) (p q : ι) (δ a : α p) (b₁ b₂ : α q)
    (x : ∀ i, α i) :
    ddgCrossResidual f p q δ a b₁ b₂ x =
      logForwardDiff f p δ (coordReplace (coordReplace x p a) q b₁) -
        logForwardDiff f p δ (coordReplace (coordReplace x p a) q b₂) := by rfl

/-- `ddgCrossResidual` is `dgCrossResidual` applied to `Real.log ∘ f`. -/
theorem ddgCrossResidual_eq_dgCrossResidual_log (f : (∀ i, α i) → ℝ) (p q : ι) (δ a : α p)
    (b₁ b₂ : α q) (x : ∀ i, α i) :
    ddgCrossResidual f p q δ a b₁ b₂ x =
      dgCrossResidual (fun z ↦ Real.log (f z)) p q δ a b₁ b₂ x := by rfl

@[simp, grind =] lemma ddgCrossResidual_self_right (f : (∀ i, α i) → ℝ) (p q : ι) (δ a : α p)
    (b : α q) (x : ∀ i, α i) :
    ddgCrossResidual f p q δ a b b x = 0 := by simp [ddgCrossResidual_def]

end AddOnly

section MultiplicativeSeparability

variable [∀ i, AddCommGroup (α i)]

/-- Multiplicative DDG interaction detection theorem: for a positive multiplicatively separable
objective `f x = ∏ k ∈ s, fk k x` (`0 < fk k x`) where each factor `fk k` depends only on `B k`,
if `p ≠ q` and `ddgCrossResidual f p q δ a b₁ b₂ x ≠ 0`, then some block `B k` (`k ∈ s`) contains
both `p` and `q`. -/
theorem exists_block_mem_of_ddgCrossResidual_ne_zero
    {s : Finset κ} {B : κ → Set ι} {fk : κ → (∀ i, α i) → ℝ} {f : (∀ i, α i) → ℝ}
    (hf : ∀ x, f x = ∏ k ∈ s, fk k x)
    (hPos : ∀ k ∈ s, ∀ x, 0 < fk k x)
    (hDep : ∀ k ∈ s, ∀ x y, (∀ i ∈ B k, x i = y i) → fk k x = fk k y)
    {p q : ι} (hpq : p ≠ q) {δ a : α p} {b₁ b₂ : α q} {x : ∀ i, α i}
    (hNe : ddgCrossResidual f p q δ a b₁ b₂ x ≠ 0) :
    ∃ k ∈ s, p ∈ B k ∧ q ∈ B k := by
  have hLogSum : ∀ z, Real.log (f z) = ∑ k ∈ s, Real.log (fk k z) := fun z ↦ by
    rw [hf z, Real.log_prod fun k hk ↦ (hPos k hk z).ne']
  have hLogDep : ∀ k ∈ s, ∀ z w, (∀ i ∈ B k, z i = w i) →
      Real.log (fk k z) = Real.log (fk k w) :=
    fun k hk z w hzw ↦ congrArg Real.log (hDep k hk z w hzw)
  rw [ddgCrossResidual_eq_dgCrossResidual_log] at hNe
  exact exists_block_mem_of_dgCrossResidual_ne_zero hLogSum hLogDep hpq hNe

/-- Multiplicative DDG vanishing when no factor block `B k` (`k ∈ s`) contains both `p` and `q`
(`p ≠ q`) and all factors are strictly positive. -/
theorem ddgCrossResidual_eq_zero_of_forall_not_mem_both
    {s : Finset κ} {B : κ → Set ι} {fk : κ → (∀ i, α i) → ℝ} {f : (∀ i, α i) → ℝ}
    (hf : ∀ x, f x = ∏ k ∈ s, fk k x)
    (hPos : ∀ k ∈ s, ∀ x, 0 < fk k x)
    (hDep : ∀ k ∈ s, ∀ x y, (∀ i ∈ B k, x i = y i) → fk k x = fk k y)
    {p q : ι} (hpq : p ≠ q) (hNoBoth : ∀ k ∈ s, ¬ (p ∈ B k ∧ q ∈ B k))
    (δ a : α p) (b₁ b₂ : α q) (x : ∀ i, α i) :
    ddgCrossResidual f p q δ a b₁ b₂ x = 0 := by
  by_contra hNe
  obtain ⟨k, hk, hpB, hqB⟩ := exists_block_mem_of_ddgCrossResidual_ne_zero hf hPos hDep hpq hNe
  exact hNoBoth k hk ⟨hpB, hqB⟩

/-- Multiplicative DDG vanishing across distinct blocks of a pairwise-disjoint positive product
decomposition `f x = ∏ k ∈ s, fk k x`. -/
theorem ddgCrossResidual_eq_zero_of_pairwiseDisjoint
    {s : Finset κ} {B : κ → Set ι} {fk : κ → (∀ i, α i) → ℝ} {f : (∀ i, α i) → ℝ}
    (hDisj : (s : Set κ).PairwiseDisjoint B)
    (hf : ∀ x, f x = ∏ k ∈ s, fk k x)
    (hPos : ∀ k ∈ s, ∀ x, 0 < fk k x)
    (hDep : ∀ k ∈ s, ∀ x y, (∀ i ∈ B k, x i = y i) → fk k x = fk k y)
    {k₀ : κ} (hk₀ : k₀ ∈ s) {p q : ι} (hp : p ∈ B k₀) (hq : q ∉ B k₀)
    (δ a : α p) (b₁ b₂ : α q) (x : ∀ i, α i) :
    ddgCrossResidual f p q δ a b₁ b₂ x = 0 := by
  have hpq : p ≠ q := fun hEq ↦ hq (hEq ▸ hp)
  refine ddgCrossResidual_eq_zero_of_forall_not_mem_both hf hPos hDep hpq
    (fun k hk ⟨hpB, hqB⟩ ↦ ?_) δ a b₁ b₂ x
  have hkEq : k₀ = k := by
    by_contra hne
    exact Set.disjoint_left.mp (hDisj hk₀ hk hne) hp hpB
  exact hq (hkEq ▸ hqB)

end MultiplicativeSeparability

end GeneralDDG

end LogarithmicDDG

end PaperLib.Optimization
