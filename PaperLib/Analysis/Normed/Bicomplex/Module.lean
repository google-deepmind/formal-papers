/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.Bicomplex.Seminorm

/-!
# Idempotent Module Splitting, Twisted Direct Sums, and Bounded Operators

This module develops the idempotent decomposition of hyperbolic normed `Bicomplex ℝ`-modules into
complex normed spaces (`idempotentSubmodule₁`, `idempotentSubmodule₂`, `IdempotentFactor`),
the twisted direct sum `TwistedDirectSum` with canonical continuous linear equivalence
`splittingCLE`, and $\mathbb{D}$-bounded `Bicomplex ℝ`-linear operators
(`BoundedBicomplexLinearMap`) with hyperbolic operator norm `hOpNorm`, exact idempotent operator
factorization `factorsIsometry`, completeness, and submultiplicativity:

1. **Idempotent submodules and `IdempotentFactor`**: closed complementary submodules
   `ePlus • X` and `eMinus • X`, orthogonal Euclidean norm identity
   `‖x‖ ^ 2 = ‖ePlus • x‖ ^ 2 + ‖eMinus • x‖ ^ 2`, complex normed space structure on
   `IdempotentFactor e X` (`‖proj₁ x‖ = (√2 / 2) * hnorm₁ x`), and seminorm assembly
   `HyperbolicSeminorm.ofIdempotentSeminorms`.
2. **Twisted direct sum (`TwistedDirectSum`)**: `E₁ ⊕_{e+, e-} E₂` carrying the `Bicomplex ℝ`
   action `(μ.peircePlus • u₁, μ.peirceMinus • u₂)` and compatible hyperbolic norm
   `‖u₁‖ • ePlus + ‖u₂‖ • eMinus`, together with `toProdCLE`, `splittingEquiv`, `splittingCLE`,
   and `completeSpace_iff_idempotentFactors`.
3. **$\mathbb{D}$-bounded operators (`BoundedBicomplexLinearMap`)**: equivalence with continuity
   `continuous_iff_isDBounded`, hyperbolic operator norm `hOpNorm`, exact cancellation identity
   `T.hOpNorm = ‖T.factor₁‖ • ePlus + ‖T.factor₂‖ • eMinus`, exact isometry `factorsIsometry`,
   completeness when the codomain is complete, and submultiplicativity `hOpNorm_comp_le`.

## Main declarations

* `PaperLib.HyperbolicNormedModule.idempotentSubmodule₁`,
  `PaperLib.HyperbolicNormedModule.idempotentSubmodule₂`,
  `PaperLib.HyperbolicNormedModule.isCompl_idempotentSubmodule`, `PaperLib.IdempotentFactor`,
  `PaperLib.HyperbolicSeminorm.ofIdempotentSeminorms`.
* `PaperLib.TwistedDirectSum`, `PaperLib.TwistedDirectSum.toProdCLE`,
  `PaperLib.HyperbolicNormedModule.splittingEquiv`,
  `PaperLib.HyperbolicNormedModule.splittingCLE`,
  `PaperLib.HyperbolicNormedModule.completeSpace_iff_idempotentFactors`.
* `PaperLib.IsDBoundedLinearMap`, `PaperLib.BoundedBicomplexLinearMap`,
  `PaperLib.BoundedBicomplexLinearMap.hOpNorm`, `PaperLib.BoundedBicomplexLinearMap.factorsEquiv`,
  `PaperLib.BoundedBicomplexLinearMap.factorsIsometry`,
  `PaperLib.BoundedBicomplexLinearMap.comp`,
  `PaperLib.BoundedBicomplexLinearMap.hOpNorm_comp_le`.

## References

* Akshay S. Rane, Mandar Thatte, *Zabreiko's Lemma with Bicomplex and hyperbolic scalars and its
  applications*, arXiv:2402.06631 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped PaperLib.SplitComplexOrder

namespace PaperLib

/-! ### 1. Idempotent submodules and canonical `IdempotentFactor` complex normed spaces -/

namespace HyperbolicNormedModule

section Submodules

variable (X : Type*) [AddCommGroup X] [Module (Bicomplex ℝ) X]

/-- First fundamental idempotent submodule $X_+ = e_+ X = \{x \in X \mid e_+ x = x\}$. -/
def idempotentSubmodule₁ : Submodule (Bicomplex ℝ) X where
  carrier := {x : X | (Bicomplex.ePlus : Bicomplex ℝ) • x = x}
  add_mem' {x y} (hx : (Bicomplex.ePlus : Bicomplex ℝ) • x = x)
      (hy : (Bicomplex.ePlus : Bicomplex ℝ) • y = y) := by
    change (Bicomplex.ePlus : Bicomplex ℝ) • (x + y) = x + y
    rw [smul_add, hx, hy]
  zero_mem' := by simp
  smul_mem' μ x (hx : (Bicomplex.ePlus : Bicomplex ℝ) • x = x) := by
    change (Bicomplex.ePlus : Bicomplex ℝ) • (μ • x) = μ • x
    rw [smul_comm, hx]

/-- Second fundamental idempotent submodule $X_- = e_- X = \{x \in X \mid e_- x = x\}$. -/
def idempotentSubmodule₂ : Submodule (Bicomplex ℝ) X where
  carrier := {x : X | (Bicomplex.eMinus : Bicomplex ℝ) • x = x}
  add_mem' {x y} (hx : (Bicomplex.eMinus : Bicomplex ℝ) • x = x)
      (hy : (Bicomplex.eMinus : Bicomplex ℝ) • y = y) := by
    change (Bicomplex.eMinus : Bicomplex ℝ) • (x + y) = x + y
    rw [smul_add, hx, hy]
  zero_mem' := by simp
  smul_mem' μ x (hx : (Bicomplex.eMinus : Bicomplex ℝ) • x = x) := by
    change (Bicomplex.eMinus : Bicomplex ℝ) • (μ • x) = μ • x
    rw [smul_comm, hx]

variable {X}

@[simp]
lemma mem_idempotentSubmodule₁_iff {x : X} :
    x ∈ idempotentSubmodule₁ X ↔ (Bicomplex.ePlus : Bicomplex ℝ) • x = x :=
  Iff.rfl

@[simp]
lemma mem_idempotentSubmodule₂_iff {x : X} :
    x ∈ idempotentSubmodule₂ X ↔ (Bicomplex.eMinus : Bicomplex ℝ) • x = x :=
  Iff.rfl

lemma ePlus_smul_mem_idempotentSubmodule₁ (x : X) :
    (Bicomplex.ePlus : Bicomplex ℝ) • x ∈ idempotentSubmodule₁ X := by
  change (Bicomplex.ePlus : Bicomplex ℝ) • ((Bicomplex.ePlus : Bicomplex ℝ) • x) =
    (Bicomplex.ePlus : Bicomplex ℝ) • x
  rw [← mul_smul, Bicomplex.isIdempotentElem_ePlus.eq]

lemma eMinus_smul_mem_idempotentSubmodule₂ (x : X) :
    (Bicomplex.eMinus : Bicomplex ℝ) • x ∈ idempotentSubmodule₂ X := by
  change (Bicomplex.eMinus : Bicomplex ℝ) • ((Bicomplex.eMinus : Bicomplex ℝ) • x) =
    (Bicomplex.eMinus : Bicomplex ℝ) • x
  rw [← mul_smul, Bicomplex.isIdempotentElem_eMinus.eq]

theorem isCompl_idempotentSubmodule :
    IsCompl (idempotentSubmodule₁ X) (idempotentSubmodule₂ X) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨?_, ?_⟩
  · rw [eq_bot_iff]
    intro x ⟨hx₁, hx₂⟩
    rw [Submodule.mem_bot, ← hx₁, ← hx₂, ← mul_smul, Bicomplex.ePlus_mul_eMinus, zero_smul]
  · rw [eq_top_iff]
    intro x _
    have hx : x = (Bicomplex.ePlus : Bicomplex ℝ) • x + (Bicomplex.eMinus : Bicomplex ℝ) • x := by
      rw [← add_smul, Bicomplex.ePlus_add_eMinus, one_smul]
    rw [hx]
    exact Submodule.add_mem_sup (ePlus_smul_mem_idempotentSubmodule₁ x)
      (eMinus_smul_mem_idempotentSubmodule₂ x)

end Submodules

section NormedSubmodules

variable {X : Type*} [NormedAddCommGroup X] [Module (Bicomplex ℝ) X] [HyperbolicNormedModule X]

theorem isClosed_idempotentSubmodule₁ : IsClosed (idempotentSubmodule₁ X : Set X) :=
  isClosed_eq (continuous_const_smul_bicomplex Bicomplex.ePlus) continuous_id

theorem isClosed_idempotentSubmodule₂ : IsClosed (idempotentSubmodule₂ X : Set X) :=
  isClosed_eq (continuous_const_smul_bicomplex Bicomplex.eMinus) continuous_id

theorem hnorm₂_eq_zero_of_mem_idempotentSubmodule₁ {x : X} (hx : x ∈ idempotentSubmodule₁ X) :
    hnorm₂ x = 0 := by
  rw [mem_idempotentSubmodule₁_iff] at hx
  rw [← hx, hnorm₂_def, hnorm_smul, Bicomplex.hmod_ePlus, SplitComplex.idempMinus_mul,
    SplitComplex.idempMinus_ePlus, zero_mul]

theorem hnorm₁_eq_zero_of_mem_idempotentSubmodule₂ {x : X} (hx : x ∈ idempotentSubmodule₂ X) :
    hnorm₁ x = 0 := by
  rw [mem_idempotentSubmodule₂_iff] at hx
  rw [← hx, hnorm₁_def, hnorm_smul, Bicomplex.hmod_eMinus, SplitComplex.idempPlus_mul,
    SplitComplex.idempPlus_eMinus, zero_mul]

@[simp]
lemma hnorm₁_ePlus_smul (x : X) : hnorm₁ ((Bicomplex.ePlus : Bicomplex ℝ) • x) = hnorm₁ x := by
  simp [hnorm₁_def, hnorm_smul]

@[simp]
lemma hnorm₂_ePlus_smul (x : X) : hnorm₂ ((Bicomplex.ePlus : Bicomplex ℝ) • x) = 0 := by
  simp [hnorm₂_def, hnorm_smul]

@[simp]
lemma hnorm₁_eMinus_smul (x : X) : hnorm₁ ((Bicomplex.eMinus : Bicomplex ℝ) • x) = 0 := by
  simp [hnorm₁_def, hnorm_smul]

@[simp]
lemma hnorm₂_eMinus_smul (x : X) : hnorm₂ ((Bicomplex.eMinus : Bicomplex ℝ) • x) = hnorm₂ x := by
  simp [hnorm₂_def, hnorm_smul]

@[simp]
theorem norm_ePlus_smul (x : X) :
    ‖(Bicomplex.ePlus : Bicomplex ℝ) • x‖ = (√2 / 2) * hnorm₁ x := by
  rw [norm_eq_norm_hnorm, ← hnormSeminorm_apply, (hnormSeminorm X).map_ePlus_smul,
    hnormSeminorm_idempPlus, norm_smul, Real.norm_of_nonneg (hnorm₁_nonneg x),
    SplitComplex.norm_ePlus, mul_comm]

@[simp]
theorem norm_eMinus_smul (x : X) :
    ‖(Bicomplex.eMinus : Bicomplex ℝ) • x‖ = (√2 / 2) * hnorm₂ x := by
  rw [norm_eq_norm_hnorm, ← hnormSeminorm_apply, (hnormSeminorm X).map_eMinus_smul,
    hnormSeminorm_idempMinus, norm_smul, Real.norm_of_nonneg (hnorm₂_nonneg x),
    SplitComplex.norm_eMinus, mul_comm]

theorem norm_sq_eq_norm_ePlus_sq_add_norm_eMinus_sq (x : X) :
    ‖x‖ ^ 2 = ‖(Bicomplex.ePlus : Bicomplex ℝ) • x‖ ^ 2 +
      ‖(Bicomplex.eMinus : Bicomplex ℝ) • x‖ ^ 2 := by
  rw [norm_sq_eq_hnorm, norm_ePlus_smul, norm_eMinus_smul, mul_pow, mul_pow, div_pow,
    Real.sq_sqrt zero_le_two]
  ring

theorem hnorm_eq_norm_ePlus_add_norm_eMinus (x : X) :
    hnorm x = (√2 * ‖(Bicomplex.ePlus : Bicomplex ℝ) • x‖) • SplitComplex.ePlus +
      (√2 * ‖(Bicomplex.eMinus : Bicomplex ℝ) • x‖) • SplitComplex.eMinus := by
  have h1 : √2 * (√2 / 2) = 1 := by
    calc
      √2 * (√2 / 2) = (√2 * √2) / 2 := by ring
      _ = 1 := by rw [Real.mul_self_sqrt zero_le_two]; norm_num
  rw [norm_ePlus_smul, norm_eMinus_smul, ← mul_assoc, ← mul_assoc, h1, one_mul, one_mul]
  exact hnorm_eq_hnorm₁_add_hnorm₂ x

end NormedSubmodules

end HyperbolicNormedModule

/-- Canonical complex subspace `{x : X | e • x = x}` of a `Bicomplex ℝ`-module $X$ associated
with an idempotent $e \in \mathbb{BC}$ (in particular `Bicomplex.ePlus` or
`Bicomplex.eMinus`). -/
@[ext]
structure IdempotentFactor (e : Bicomplex ℝ) (X : Type*) [AddCommGroup X]
    [Module (Bicomplex ℝ) X] where
  /-- Underlying element of $X$. -/
  val : X
  /-- Fixed-point property $e \cdot x = x$. -/
  smul_eq : e • val = val

namespace IdempotentFactor

section Algebra

variable {e : Bicomplex ℝ} {X : Type*} [AddCommGroup X] [Module (Bicomplex ℝ) X]

theorem val_injective : Function.Injective (IdempotentFactor.val (e := e) (X := X)) :=
  fun _ _ h ↦ IdempotentFactor.ext h

instance : Zero (IdempotentFactor e X) := ⟨⟨0, smul_zero e⟩⟩

instance : Add (IdempotentFactor e X) :=
  ⟨fun x y ↦ ⟨x.val + y.val, by rw [smul_add, x.smul_eq, y.smul_eq]⟩⟩

instance : Neg (IdempotentFactor e X) :=
  ⟨fun x ↦ ⟨-x.val, by rw [smul_neg, x.smul_eq]⟩⟩

instance : Sub (IdempotentFactor e X) :=
  ⟨fun x y ↦ ⟨x.val - y.val, by rw [smul_sub, x.smul_eq, y.smul_eq]⟩⟩

instance : SMul ℕ (IdempotentFactor e X) :=
  ⟨fun n x ↦ ⟨n • x.val, by rw [smul_comm, x.smul_eq]⟩⟩

instance : SMul ℤ (IdempotentFactor e X) :=
  ⟨fun n x ↦ ⟨n • x.val, by rw [smul_comm, x.smul_eq]⟩⟩

@[simp] lemma val_zero : (0 : IdempotentFactor e X).val = 0 := by rfl

@[simp] lemma val_add (x y : IdempotentFactor e X) : (x + y).val = x.val + y.val := by rfl

@[simp] lemma val_neg (x : IdempotentFactor e X) : (-x).val = -x.val := by rfl

@[simp] lemma val_sub (x y : IdempotentFactor e X) : (x - y).val = x.val - y.val := by rfl

instance : AddCommGroup (IdempotentFactor e X) :=
  val_injective.addCommGroup IdempotentFactor.val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : SMul ℂ (IdempotentFactor e X) :=
  ⟨fun c x ↦ ⟨Bicomplex.ofComplexIReal c • x.val, by rw [smul_comm, x.smul_eq]⟩⟩

@[simp]
lemma val_smul (c : ℂ) (x : IdempotentFactor e X) :
    (c • x).val = Bicomplex.ofComplexIReal c • x.val := by
  rfl

instance : Module ℂ (IdempotentFactor e X) where
  one_smul x := by ext; rw [val_smul, map_one, one_smul]
  mul_smul c₁ c₂ x := by ext; rw [val_smul, val_smul, val_smul, map_mul, mul_smul]
  smul_zero c := by ext; rw [val_smul, val_zero, smul_zero]
  smul_add c x y := by ext; rw [val_smul, val_add, val_add, val_smul, val_smul, smul_add]
  add_smul c₁ c₂ x := by ext; rw [val_smul, val_add, val_smul, val_smul, map_add, add_smul]
  zero_smul x := by ext; rw [val_smul, val_zero, map_zero, zero_smul]

/-- Projection $x \mapsto e_+ x$ onto `IdempotentFactor Bicomplex.ePlus X`. -/
@[expose] def proj₁ (x : X) : IdempotentFactor Bicomplex.ePlus X :=
  ⟨(Bicomplex.ePlus : Bicomplex ℝ) • x,
    by rw [← mul_smul, Bicomplex.isIdempotentElem_ePlus.eq]⟩

/-- Projection $x \mapsto e_- x$ onto `IdempotentFactor Bicomplex.eMinus X`. -/
@[expose] def proj₂ (x : X) : IdempotentFactor Bicomplex.eMinus X :=
  ⟨(Bicomplex.eMinus : Bicomplex ℝ) • x,
    by rw [← mul_smul, Bicomplex.isIdempotentElem_eMinus.eq]⟩

@[simp] lemma proj₁_val (x : X) : (proj₁ x).val = (Bicomplex.ePlus : Bicomplex ℝ) • x := by rfl

@[simp] lemma proj₂_val (x : X) : (proj₂ x).val = (Bicomplex.eMinus : Bicomplex ℝ) • x := by rfl

@[simp] lemma proj₁_zero : proj₁ (0 : X) = 0 := by ext; simp

@[simp] lemma proj₂_zero : proj₂ (0 : X) = 0 := by ext; simp

@[simp] lemma proj₁_add (x y : X) : proj₁ (x + y) = proj₁ x + proj₁ y := by ext; simp [smul_add]

@[simp] lemma proj₂_add (x y : X) : proj₂ (x + y) = proj₂ x + proj₂ y := by ext; simp [smul_add]

@[simp]
theorem proj₁_smul_bicomplex (μ : Bicomplex ℝ) (x : X) :
    proj₁ (μ • x) = μ.peircePlus • proj₁ x := by
  ext
  change (Bicomplex.ePlus : Bicomplex ℝ) • (μ • x) =
    Bicomplex.ofComplexIReal μ.peircePlus • ((Bicomplex.ePlus : Bicomplex ℝ) • x)
  rw [← mul_smul, ← mul_smul]
  congr 1
  exact Bicomplex.ext_peirce (by simp) (by simp)

@[simp]
theorem proj₂_smul_bicomplex (μ : Bicomplex ℝ) (x : X) :
    proj₂ (μ • x) = μ.peirceMinus • proj₂ x := by
  ext
  change (Bicomplex.eMinus : Bicomplex ℝ) • (μ • x) =
    Bicomplex.ofComplexIReal μ.peirceMinus • ((Bicomplex.eMinus : Bicomplex ℝ) • x)
  rw [← mul_smul, ← mul_smul]
  congr 1
  exact Bicomplex.ext_peirce (by simp) (by simp)

@[simp]
lemma proj₁_val_eq_self (u : IdempotentFactor Bicomplex.ePlus X) : proj₁ u.val = u := by
  ext; exact u.smul_eq

@[simp]
lemma proj₂_val_eq_self (u : IdempotentFactor Bicomplex.eMinus X) : proj₂ u.val = u := by
  ext; exact u.smul_eq

@[simp]
lemma proj₂_val_eq_zero (u : IdempotentFactor Bicomplex.ePlus X) : proj₂ u.val = 0 := by
  ext
  rw [proj₂_val, val_zero, ← u.smul_eq, ← mul_smul, Bicomplex.eMinus_mul_ePlus, zero_smul]

@[simp]
lemma proj₁_val_eq_zero (u : IdempotentFactor Bicomplex.eMinus X) : proj₁ u.val = 0 := by
  ext
  rw [proj₁_val, val_zero, ← u.smul_eq, ← mul_smul, Bicomplex.ePlus_mul_eMinus, zero_smul]

end Algebra

/-- Additive group embedding `IdempotentFactor e X →+ X`. -/
@[expose] def toValAddMonoidHom (e : Bicomplex ℝ) (X : Type*) [AddCommGroup X]
    [Module (Bicomplex ℝ) X] :
    IdempotentFactor e X →+ X where
  toFun := IdempotentFactor.val
  map_zero' := rfl
  map_add' _ _ := rfl

section NormedBase

variable {e : Bicomplex ℝ} {X : Type*} [NormedAddCommGroup X] [Module (Bicomplex ℝ) X]

instance : NormedAddCommGroup (IdempotentFactor e X) :=
  NormedAddCommGroup.induced (IdempotentFactor e X) X (toValAddMonoidHom e X) val_injective

lemma norm_def (x : IdempotentFactor e X) : ‖x‖ = ‖x.val‖ := by rfl

end NormedBase

/-- Canonical isometry from `IdempotentFactor e X` onto `{x : X | e • x = x}`. -/
def toSubtypeIsometry (e : Bicomplex ℝ) (X : Type*) [NormedAddCommGroup X]
    [Module (Bicomplex ℝ) X] :
    IdempotentFactor e X ≃ᵢ {x : X | e • x = x} where
  toFun x := ⟨x.val, x.smul_eq⟩
  invFun u := ⟨u.val, u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := isometry_iff_dist_eq.mpr fun _ _ ↦ rfl

section Normed

variable {e : Bicomplex ℝ} {X : Type*} [NormedAddCommGroup X] [Module (Bicomplex ℝ) X]

theorem isometry_val : Isometry (IdempotentFactor.val (e := e) (X := X)) :=
  isometry_iff_dist_eq.mpr fun _ _ ↦ rfl

@[continuity, fun_prop]
theorem continuous_val : Continuous (IdempotentFactor.val (e := e) (X := X)) :=
  isometry_val.continuous

theorem continuous_iff_val {α : Type*} [TopologicalSpace α] {f : α → IdempotentFactor e X} :
    Continuous f ↔ Continuous fun a ↦ (f a).val := by
  refine ⟨fun h ↦ continuous_val.comp h, fun h ↦ continuous_iff_continuousAt.mpr fun a ↦ ?_⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  simpa only [dist_eq_norm, norm_def, val_sub] using Metric.tendsto_nhds.mp h.continuousAt ε hε

variable [HyperbolicNormedModule X]

theorem norm_smul_complex (c : ℂ) (x : IdempotentFactor e X) : ‖c • x‖ = ‖c‖ * ‖x‖ := by
  rw [norm_def, norm_def, val_smul, HyperbolicNormedModule.norm_eq_norm_hnorm,
    HyperbolicNormedModule.hnorm_smul, Bicomplex.hmod_ofComplexIReal,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, norm_smul,
    Real.norm_of_nonneg (norm_nonneg c), ← HyperbolicNormedModule.norm_eq_norm_hnorm x.val]

instance : NormedSpace ℂ (IdempotentFactor e X) where
  norm_smul_le c x := (norm_smul_complex c x).le

instance [CompleteSpace X] : CompleteSpace (IdempotentFactor e X) :=
  have : IsClosed {x : X | e • x = x} :=
    isClosed_eq (HyperbolicNormedModule.continuous_const_smul_bicomplex e) continuous_id
  (toSubtypeIsometry e X).completeSpace_iff.mpr this.completeSpace_coe

@[simp]
theorem norm_proj₁ (x : X) : ‖proj₁ x‖ = (√2 / 2) * HyperbolicNormedModule.hnorm₁ x := by
  rw [norm_def, proj₁_val, HyperbolicNormedModule.norm_ePlus_smul]

@[simp]
theorem norm_proj₂ (x : X) : ‖proj₂ x‖ = (√2 / 2) * HyperbolicNormedModule.hnorm₂ x := by
  rw [norm_def, proj₂_val, HyperbolicNormedModule.norm_eMinus_smul]

theorem norm_eq_hnorm₁ (u : IdempotentFactor Bicomplex.ePlus X) :
    ‖u‖ = (√2 / 2) * HyperbolicNormedModule.hnorm₁ u.val := by
  rw [← norm_proj₁ u.val, proj₁_val_eq_self]

theorem norm_eq_hnorm₂ (u : IdempotentFactor Bicomplex.eMinus X) :
    ‖u‖ = (√2 / 2) * HyperbolicNormedModule.hnorm₂ u.val := by
  rw [← norm_proj₂ u.val, proj₂_val_eq_self]

end Normed

end IdempotentFactor

namespace HyperbolicSeminorm

/-- Assemble a `HyperbolicSeminorm` on $X$ from complex seminorms $q_+$ on $e_+ X$ and $q_-$ on
$e_- X$: $p_{\mathbb{D}}(x) = q_+(e_+ x)\, e_+ + q_-(e_- x)\, e_-$. -/
def ofIdempotentSeminorms {X : Type*} [AddCommGroup X] [Module (Bicomplex ℝ) X]
    (q₁ : Seminorm ℂ (IdempotentFactor Bicomplex.ePlus X))
    (q₂ : Seminorm ℂ (IdempotentFactor Bicomplex.eMinus X)) : HyperbolicSeminorm X :=
  of
    (fun x ↦
      q₁ (IdempotentFactor.proj₁ x) • SplitComplex.ePlus +
        q₂ (IdempotentFactor.proj₂ x) • SplitComplex.eMinus)
    (fun μ x ↦ by
      simp only [IdempotentFactor.proj₁_smul_bicomplex, IdempotentFactor.proj₂_smul_bicomplex,
        map_smul_eq_mul]
      exact SplitComplex.ext_idempotent (by simp) (by simp))
    (fun x y ↦ by
      simp only [IdempotentFactor.proj₁_add, IdempotentFactor.proj₂_add, SplitComplex.le_def]
      refine ⟨?_, ?_⟩
      · simpa using map_add_le_add q₁ (IdempotentFactor.proj₁ x) (IdempotentFactor.proj₁ y)
      · simpa using map_add_le_add q₂ (IdempotentFactor.proj₂ x) (IdempotentFactor.proj₂ y))

@[simp]
lemma ofIdempotentSeminorms_apply {X : Type*} [AddCommGroup X] [Module (Bicomplex ℝ) X]
    (q₁ : Seminorm ℂ (IdempotentFactor Bicomplex.ePlus X))
    (q₂ : Seminorm ℂ (IdempotentFactor Bicomplex.eMinus X)) (x : X) :
    ofIdempotentSeminorms q₁ q₂ x =
      q₁ (IdempotentFactor.proj₁ x) • SplitComplex.ePlus +
        q₂ (IdempotentFactor.proj₂ x) • SplitComplex.eMinus := by
  simp only [ofIdempotentSeminorms, HyperbolicSeminorm.of_apply]

end HyperbolicSeminorm

/-! ### 2. Twisted idempotent direct sum and canonical module splitting -/

/-- The twisted idempotent direct sum $E_1 \oplus_{e_+, e_-} E_2$ of two complex normed spaces,
where $\mu \in \mathbb{BC}$ acts by $(\mu_+ u_1, \mu_- u_2)$ and
$\|(u_1, u_2)\|_{\mathbb{D}} = \|u_1\|_{E_1} e_+ + \|u_2\|_{E_2} e_-$. -/
@[ext]
structure TwistedDirectSum (E₁ E₂ : Type*) where
  /-- First complex component (carrying the $e_+$-action). -/
  fst : E₁
  /-- Second complex component (carrying the $e_-$-action). -/
  snd : E₂

namespace TwistedDirectSum

section Algebra

variable {E₁ E₂ : Type*}

/-- Canonical bijection to `E₁ × E₂`. -/
@[expose] def toProdEquiv (E₁ E₂ : Type*) : TwistedDirectSum E₁ E₂ ≃ E₁ × E₂ where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma toProdEquiv_apply (x : TwistedDirectSum E₁ E₂) :
    toProdEquiv E₁ E₂ x = (x.fst, x.snd) := by rfl

@[simp] lemma toProdEquiv_symm_apply (p : E₁ × E₂) :
    (toProdEquiv E₁ E₂).symm p = ⟨p.1, p.2⟩ := by rfl

instance [Zero E₁] [Zero E₂] : Zero (TwistedDirectSum E₁ E₂) := ⟨⟨0, 0⟩⟩

instance [Add E₁] [Add E₂] : Add (TwistedDirectSum E₁ E₂) :=
  ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩

instance [Neg E₁] [Neg E₂] : Neg (TwistedDirectSum E₁ E₂) :=
  ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩

instance [Sub E₁] [Sub E₂] : Sub (TwistedDirectSum E₁ E₂) :=
  ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

instance [SMul ℕ E₁] [SMul ℕ E₂] : SMul ℕ (TwistedDirectSum E₁ E₂) :=
  ⟨fun n x ↦ ⟨n • x.fst, n • x.snd⟩⟩

instance [SMul ℤ E₁] [SMul ℤ E₂] : SMul ℤ (TwistedDirectSum E₁ E₂) :=
  ⟨fun n x ↦ ⟨n • x.fst, n • x.snd⟩⟩

@[simp] lemma fst_zero [Zero E₁] [Zero E₂] : (0 : TwistedDirectSum E₁ E₂).fst = 0 := by rfl

@[simp] lemma snd_zero [Zero E₁] [Zero E₂] : (0 : TwistedDirectSum E₁ E₂).snd = 0 := by rfl

@[simp] lemma fst_add [Add E₁] [Add E₂] (x y : TwistedDirectSum E₁ E₂) :
    (x + y).fst = x.fst + y.fst := by rfl

@[simp] lemma snd_add [Add E₁] [Add E₂] (x y : TwistedDirectSum E₁ E₂) :
    (x + y).snd = x.snd + y.snd := by rfl

@[simp] lemma fst_neg [Neg E₁] [Neg E₂] (x : TwistedDirectSum E₁ E₂) :
    (-x).fst = -x.fst := by rfl

@[simp] lemma snd_neg [Neg E₁] [Neg E₂] (x : TwistedDirectSum E₁ E₂) :
    (-x).snd = -x.snd := by rfl

@[simp] lemma fst_sub [Sub E₁] [Sub E₂] (x y : TwistedDirectSum E₁ E₂) :
    (x - y).fst = x.fst - y.fst := by rfl

@[simp] lemma snd_sub [Sub E₁] [Sub E₂] (x y : TwistedDirectSum E₁ E₂) :
    (x - y).snd = x.snd - y.snd := by rfl

instance [AddCommGroup E₁] [AddCommGroup E₂] :
    AddCommGroup (TwistedDirectSum E₁ E₂) :=
  (toProdEquiv E₁ E₂).injective.addCommGroup (toProdEquiv E₁ E₂) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Additive group isomorphism onto `E₁ × E₂`. -/
@[expose] def toProdAddEquiv (E₁ E₂ : Type*) [AddCommGroup E₁] [AddCommGroup E₂] :
    TwistedDirectSum E₁ E₂ ≃+ E₁ × E₂ where
  toEquiv := toProdEquiv E₁ E₂
  map_add' _ _ := rfl

instance [AddCommGroup E₁] [Module ℂ E₁] [AddCommGroup E₂] [Module ℂ E₂] :
    SMul (Bicomplex ℝ) (TwistedDirectSum E₁ E₂) :=
  ⟨fun μ x ↦ ⟨μ.peircePlus • x.fst, μ.peirceMinus • x.snd⟩⟩

instance [AddCommGroup E₁] [Module ℂ E₁] [AddCommGroup E₂] [Module ℂ E₂] :
    SMul ℂ (TwistedDirectSum E₁ E₂) :=
  ⟨fun c x ↦ ⟨c • x.fst, c • x.snd⟩⟩

@[simp]
lemma fst_smul [AddCommGroup E₁] [Module ℂ E₁] [AddCommGroup E₂] [Module ℂ E₂]
    (μ : Bicomplex ℝ) (x : TwistedDirectSum E₁ E₂) :
    (μ • x).fst = μ.peircePlus • x.fst := by
  rfl

@[simp]
lemma snd_smul [AddCommGroup E₁] [Module ℂ E₁] [AddCommGroup E₂] [Module ℂ E₂]
    (μ : Bicomplex ℝ) (x : TwistedDirectSum E₁ E₂) :
    (μ • x).snd = μ.peirceMinus • x.snd := by
  rfl

@[simp]
lemma fst_smul_complex [AddCommGroup E₁] [Module ℂ E₁] [AddCommGroup E₂] [Module ℂ E₂]
    (c : ℂ) (x : TwistedDirectSum E₁ E₂) :
    (c • x).fst = c • x.fst := by
  rfl

@[simp]
lemma snd_smul_complex [AddCommGroup E₁] [Module ℂ E₁] [AddCommGroup E₂] [Module ℂ E₂]
    (c : ℂ) (x : TwistedDirectSum E₁ E₂) :
    (c • x).snd = c • x.snd := by
  rfl

instance [AddCommGroup E₁] [Module ℂ E₁] [AddCommGroup E₂] [Module ℂ E₂] :
    Module (Bicomplex ℝ) (TwistedDirectSum E₁ E₂) where
  one_smul x := by ext <;> simp
  mul_smul μ ν x := by ext <;> simp [mul_smul]
  smul_zero μ := by ext <;> simp
  smul_add μ x y := by ext <;> simp [smul_add]
  add_smul μ ν x := by ext <;> simp [add_smul]
  zero_smul x := by ext <;> simp

instance [AddCommGroup E₁] [Module ℂ E₁] [AddCommGroup E₂] [Module ℂ E₂] :
    Module ℂ (TwistedDirectSum E₁ E₂) where
  one_smul x := by ext <;> simp
  mul_smul c₁ c₂ x := by ext <;> simp [mul_smul]
  smul_zero c := by ext <;> simp
  smul_add c x y := by ext <;> simp [smul_add]
  add_smul c₁ c₂ x := by ext <;> simp [add_smul]
  zero_smul x := by ext <;> simp

/-- Canonical `ℂ`-linear equivalence `TwistedDirectSum E₁ E₂ ≃ₗ[ℂ] E₁ × E₂`. -/
@[expose] def toProdLinearEquiv (E₁ E₂ : Type*) [AddCommGroup E₁] [Module ℂ E₁]
    [AddCommGroup E₂] [Module ℂ E₂] :
    TwistedDirectSum E₁ E₂ ≃ₗ[ℂ] E₁ × E₂ where
  toEquiv := toProdEquiv E₁ E₂
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma toProdLinearEquiv_apply [AddCommGroup E₁] [Module ℂ E₁]
    [AddCommGroup E₂] [Module ℂ E₂] (x : TwistedDirectSum E₁ E₂) :
    toProdLinearEquiv E₁ E₂ x = (x.fst, x.snd) := by rfl

end Algebra

section NormedBase

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]

instance : NormedAddCommGroup (TwistedDirectSum E₁ E₂) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun x := ‖‖x.fst‖ • (SplitComplex.ePlus : SplitComplex ℝ) +
        ‖x.snd‖ • SplitComplex.eMinus‖
      map_zero' := by simp
      add_le' x y := by
        have hnn :
            (0 : SplitComplex ℝ) ≤ ‖(x + y).fst‖ • (SplitComplex.ePlus : SplitComplex ℝ) +
              ‖(x + y).snd‖ • SplitComplex.eMinus :=
          SplitComplex.nonneg_iff.mpr ⟨by simp [norm_nonneg], by simp [norm_nonneg]⟩
        have hle :
            ‖(x + y).fst‖ • (SplitComplex.ePlus : SplitComplex ℝ) +
                ‖(x + y).snd‖ • SplitComplex.eMinus ≤
              (‖x.fst‖ • (SplitComplex.ePlus : SplitComplex ℝ) + ‖x.snd‖ • SplitComplex.eMinus) +
                (‖y.fst‖ • (SplitComplex.ePlus : SplitComplex ℝ) +
                  ‖y.snd‖ • SplitComplex.eMinus) :=
          SplitComplex.le_def.mpr
            ⟨by simpa using norm_add_le x.fst y.fst, by simpa using norm_add_le x.snd y.snd⟩
        exact (SplitComplex.norm_le_norm_of_nonneg_of_le hnn hle).trans (norm_add_le _ _)
      neg' x := by simp
      eq_zero_of_map_eq_zero' x hx := by
        have h0 : ‖x.fst‖ • (SplitComplex.ePlus : SplitComplex ℝ) +
            ‖x.snd‖ • SplitComplex.eMinus = 0 := norm_eq_zero.mp hx
        have h1 : ‖x.fst‖ = 0 := by simpa using congrArg SplitComplex.idempPlus h0
        have h2 : ‖x.snd‖ = 0 := by simpa using congrArg SplitComplex.idempMinus h0
        exact TwistedDirectSum.ext (norm_eq_zero.mp h1) (norm_eq_zero.mp h2) }

theorem norm_def (x : TwistedDirectSum E₁ E₂) :
    ‖x‖ = ‖‖x.fst‖ • (SplitComplex.ePlus : SplitComplex ℝ) +
      ‖x.snd‖ • SplitComplex.eMinus‖ :=
  rfl

theorem norm_eq_sqrt (x : TwistedDirectSum E₁ E₂) :
    ‖x‖ = √((‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2) / 2) := by
  rw [norm_def, SplitComplex.norm_eq_idemp]
  simp

theorem norm_le_max (x : TwistedDirectSum E₁ E₂) : ‖x‖ ≤ max ‖x.fst‖ ‖x.snd‖ := by
  rw [norm_def]
  refine (SplitComplex.norm_le_idempMaxNorm _).trans_eq ?_
  rw [SplitComplex.idempMaxNorm_def]
  simp [abs_of_nonneg (norm_nonneg _)]

theorem max_le_sqrt_two_mul_norm (x : TwistedDirectSum E₁ E₂) :
    max ‖x.fst‖ ‖x.snd‖ ≤ √2 * ‖x‖ := by
  rw [norm_def]
  have h := SplitComplex.idempMaxNorm_le_sqrt_two_mul_norm
    (‖x.fst‖ • (SplitComplex.ePlus : SplitComplex ℝ) + ‖x.snd‖ • SplitComplex.eMinus)
  simpa [SplitComplex.idempMaxNorm_def, abs_of_nonneg (norm_nonneg _)] using h

end NormedBase

/-- Canonical `UniformEquiv` between `TwistedDirectSum E₁ E₂` and `E₁ × E₂`. -/
def toProdUniformEquiv (E₁ E₂ : Type*) [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] :
    TwistedDirectSum E₁ E₂ ≃ᵤ E₁ × E₂ where
  toEquiv := toProdEquiv E₁ E₂
  uniformContinuous_toFun :=
    (LipschitzWith.of_dist_le_mul (K := (⟨√2, by positivity⟩ : NNReal)) fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact (max_le_sqrt_two_mul_norm (x - y)).trans_eq rfl).uniformContinuous
  uniformContinuous_invFun :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun p q ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      exact norm_le_max ((toProdEquiv E₁ E₂).symm (p - q))).uniformContinuous

/-- Canonical `ℂ`-linear topological equivalence `TwistedDirectSum E₁ E₂ ≃L[ℂ] E₁ × E₂`. -/
def toProdCLE (E₁ E₂ : Type*) [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] :
    TwistedDirectSum E₁ E₂ ≃L[ℂ] E₁ × E₂ where
  __ := toProdLinearEquiv E₁ E₂
  continuous_toFun := (toProdUniformEquiv E₁ E₂).continuous
  continuous_invFun := (toProdUniformEquiv E₁ E₂).symm.continuous

section Normed

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]

instance [CompleteSpace E₁] [CompleteSpace E₂] : CompleteSpace (TwistedDirectSum E₁ E₂) :=
  (completeSpace_congr (toProdUniformEquiv E₁ E₂).symm.isUniformEmbedding).1 inferInstance

variable [NormedSpace ℂ E₁] [NormedSpace ℂ E₂]

@[simp]
lemma toProdCLE_apply (x : TwistedDirectSum E₁ E₂) : toProdCLE E₁ E₂ x = (x.fst, x.snd) := by
  rfl

@[simp]
lemma toProdCLE_symm_apply (p : E₁ × E₂) : (toProdCLE E₁ E₂).symm p = ⟨p.1, p.2⟩ := by
  rfl

instance : NormedSpace ℂ (TwistedDirectSum E₁ E₂) where
  norm_smul_le c x := by
    rw [norm_def, norm_def, fst_smul_complex, snd_smul_complex, norm_smul, norm_smul]
    have hsmul :
        (‖c‖ * ‖x.fst‖) • (SplitComplex.ePlus : SplitComplex ℝ) +
            (‖c‖ * ‖x.snd‖) • SplitComplex.eMinus =
          ‖c‖ • (‖x.fst‖ • (SplitComplex.ePlus : SplitComplex ℝ) +
            ‖x.snd‖ • SplitComplex.eMinus) :=
      SplitComplex.ext_idempotent (by simp) (by simp)
    rw [hsmul, norm_smul, Real.norm_of_nonneg (norm_nonneg c)]

instance : HyperbolicNormedModule (TwistedDirectSum E₁ E₂) where
  hnorm x := ‖x.fst‖ • SplitComplex.ePlus + ‖x.snd‖ • SplitComplex.eMinus
  hnorm_smul μ x := by
    exact SplitComplex.ext_idempotent (by simp [norm_smul]) (by simp [norm_smul])
  hnorm_add_le x y := by
    rw [SplitComplex.le_def]
    exact ⟨by simpa using norm_add_le x.fst y.fst, by simpa using norm_add_le x.snd y.snd⟩
  norm_eq_norm_hnorm _ := rfl

theorem hnorm_def (x : TwistedDirectSum E₁ E₂) :
    HyperbolicNormedModule.hnorm x =
      ‖x.fst‖ • (SplitComplex.ePlus : SplitComplex ℝ) + ‖x.snd‖ • SplitComplex.eMinus :=
  rfl

end Normed

end TwistedDirectSum

namespace HyperbolicNormedModule

section SplittingEquiv

variable (X : Type*) [AddCommGroup X] [Module (Bicomplex ℝ) X]

/-- Canonical `Bicomplex ℝ`-linear isomorphism
$X \simeq_{\mathbb{BC}} (e_+ X) \oplus_{e_+, e_-} (e_- X)$ sending $x \mapsto (e_+ x, e_- x)$. -/
def splittingEquiv :
    X ≃ₗ[Bicomplex ℝ]
      TwistedDirectSum (IdempotentFactor Bicomplex.ePlus X)
        (IdempotentFactor Bicomplex.eMinus X) where
  toFun x := ⟨IdempotentFactor.proj₁ x, IdempotentFactor.proj₂ x⟩
  invFun p := p.fst.val + p.snd.val
  left_inv x := by simp [← add_smul, Bicomplex.ePlus_add_eMinus]
  right_inv p := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_smul' μ x := by ext <;> simp

@[simp]
lemma splittingEquiv_apply_fst (x : X) :
    (splittingEquiv X x).fst = IdempotentFactor.proj₁ x := by
  rfl

@[simp]
lemma splittingEquiv_apply_snd (x : X) :
    (splittingEquiv X x).snd = IdempotentFactor.proj₂ x := by
  rfl

@[simp]
lemma splittingEquiv_symm_apply
    (p : TwistedDirectSum (IdempotentFactor Bicomplex.ePlus X)
      (IdempotentFactor Bicomplex.eMinus X)) :
    (splittingEquiv X).symm p = p.fst.val + p.snd.val := by
  rfl

end SplittingEquiv

section NormedSplitting

variable (X : Type*) [NormedAddCommGroup X] [Module (Bicomplex ℝ) X] [HyperbolicNormedModule X]

theorem hnorm_splittingEquiv (x : X) :
    hnorm (splittingEquiv X x) = (√2 / 2) • hnorm x := by
  rw [TwistedDirectSum.hnorm_def]
  exact SplitComplex.ext_idempotent
    (by simp [← hnorm₁_def]) (by simp [← hnorm₂_def])

theorem norm_splittingEquiv (x : X) :
    ‖splittingEquiv X x‖ = (√2 / 2) * ‖x‖ := by
  rw [norm_eq_norm_hnorm (splittingEquiv X x), hnorm_splittingEquiv, norm_smul,
    Real.norm_of_nonneg (by positivity), ← norm_eq_norm_hnorm x]

theorem norm_splittingEquiv_symm
    (p : TwistedDirectSum (IdempotentFactor Bicomplex.ePlus X)
      (IdempotentFactor Bicomplex.eMinus X)) :
    ‖(splittingEquiv X).symm p‖ = √2 * ‖p‖ := by
  have h1 := norm_splittingEquiv X ((splittingEquiv X).symm p)
  rw [(splittingEquiv X).apply_symm_apply p] at h1
  calc
    ‖(splittingEquiv X).symm p‖ = √2 * ((√2 / 2) * ‖(splittingEquiv X).symm p‖) := by
      have hsq : √2 * (√2 / 2) = 1 := by
        calc
          √2 * (√2 / 2) = (√2 * √2) / 2 := by ring
          _ = 1 := by rw [Real.mul_self_sqrt zero_le_two]; norm_num
      rw [← mul_assoc, hsq, one_mul]
    _ = √2 * ‖p‖ := by rw [← h1]

/-- Canonical `UniformEquiv` between $X$ and $(e_+ X) \oplus_{e_+, e_-} (e_- X)$. -/
def splittingUniformEquiv :
    X ≃ᵤ
      TwistedDirectSum (IdempotentFactor Bicomplex.ePlus X)
        (IdempotentFactor Bicomplex.eMinus X) where
  toEquiv := (splittingEquiv X).toEquiv
  uniformContinuous_toFun :=
    (LipschitzWith.of_dist_le_mul (K := (⟨√2 / 2, by positivity⟩ : NNReal)) fun x y ↦ by
      change dist (splittingEquiv X x) (splittingEquiv X y) ≤ (√2 / 2) * dist x y
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact (norm_splittingEquiv X (x - y)).le).uniformContinuous
  uniformContinuous_invFun :=
    (LipschitzWith.of_dist_le_mul (K := (⟨√2, by positivity⟩ : NNReal)) fun p q ↦ by
      change dist ((splittingEquiv X).symm p) ((splittingEquiv X).symm q) ≤ √2 * dist p q
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact (norm_splittingEquiv_symm X (p - q)).le).uniformContinuous

/-- Continuous `Bicomplex ℝ`-linear equivalence
$X \simeq_L (e_+ X) \oplus_{e_+, e_-} (e_- X)$. -/
def splittingCLE :
    X ≃L[Bicomplex ℝ]
      TwistedDirectSum (IdempotentFactor Bicomplex.ePlus X)
        (IdempotentFactor Bicomplex.eMinus X) where
  __ := splittingEquiv X
  continuous_toFun := (splittingUniformEquiv X).continuous
  continuous_invFun := (splittingUniformEquiv X).symm.continuous

@[simp]
lemma splittingCLE_apply (x : X) : splittingCLE X x = splittingEquiv X x := by rfl

@[simp]
lemma splittingCLE_symm_apply
    (p : TwistedDirectSum (IdempotentFactor Bicomplex.ePlus X)
      (IdempotentFactor Bicomplex.eMinus X)) :
    (splittingCLE X).symm p = (splittingEquiv X).symm p := by
  rfl

/-- $X$ is complete ($\mathrm{F}$-$\mathbb{BC}$ module) iff its idempotent factors $e_+ X$ and
$e_- X$ are complex Banach spaces. -/
theorem completeSpace_iff_idempotentFactors :
    CompleteSpace X ↔
      CompleteSpace (IdempotentFactor Bicomplex.ePlus X) ∧
        CompleteSpace (IdempotentFactor Bicomplex.eMinus X) := by
  constructor
  · intro _
    exact ⟨inferInstance, inferInstance⟩
  · rintro ⟨_, _⟩
    exact (completeSpace_congr (splittingUniformEquiv X).symm.isUniformEmbedding).1 inferInstance

end NormedSplitting

end HyperbolicNormedModule

/-! ### 3. $\mathbb{D}$-bounded `Bicomplex ℝ`-linear operators and hyperbolic operator norm -/

open HyperbolicNormedModule

/-- Predicate for a `Bicomplex ℝ`-linear operator $T : X \to Y$ to be $\mathbb{D}$-bounded:
there exists $M \in \mathbb{D}^+$ such that $\|T x\|_{\mathbb{D}, Y} \le M \|x\|_{\mathbb{D}, X}$
for all $x \in X$. -/
def IsDBoundedLinearMap {X Y : Type*} [NormedAddCommGroup X] [Module (Bicomplex ℝ) X]
    [HyperbolicNormedModule X] [NormedAddCommGroup Y] [Module (Bicomplex ℝ) Y]
    [HyperbolicNormedModule Y] (T : X →ₗ[Bicomplex ℝ] Y) : Prop :=
  ∃ M : SplitComplex ℝ, 0 ≤ M ∧ ∀ x : X, hnorm (T x) ≤ M * hnorm x

lemma isDBoundedLinearMap_def {X Y : Type*} [NormedAddCommGroup X] [Module (Bicomplex ℝ) X]
    [HyperbolicNormedModule X] [NormedAddCommGroup Y] [Module (Bicomplex ℝ) Y]
    [HyperbolicNormedModule Y] (T : X →ₗ[Bicomplex ℝ] Y) :
    IsDBoundedLinearMap T ↔
      ∃ M : SplitComplex ℝ, 0 ≤ M ∧ ∀ x : X, hnorm (T x) ≤ M * hnorm x :=
  Iff.rfl

/-- Bundled $\mathbb{D}$-bounded `Bicomplex ℝ`-linear operator $T : X \to Y$. -/
structure BoundedBicomplexLinearMap (X Y : Type*) [NormedAddCommGroup X] [Module (Bicomplex ℝ) X]
    [HyperbolicNormedModule X] [NormedAddCommGroup Y] [Module (Bicomplex ℝ) Y]
    [HyperbolicNormedModule Y] where
  /-- Underlying `Bicomplex ℝ`-linear map. -/
  toLinearMap : X →ₗ[Bicomplex ℝ] Y
  /-- Proof of $\mathbb{D}$-boundedness. -/
  isDBounded' : IsDBoundedLinearMap toLinearMap

namespace BoundedBicomplexLinearMap

section Core

variable {X Y : Type*} [NormedAddCommGroup X] [Module (Bicomplex ℝ) X] [HyperbolicNormedModule X]
  [NormedAddCommGroup Y] [Module (Bicomplex ℝ) Y] [HyperbolicNormedModule Y]

instance : FunLike (BoundedBicomplexLinearMap X Y) X Y where
  coe T := T.toLinearMap
  coe_injective T S h := by cases T; cases S; congr; exact DFunLike.coe_injective h

instance : LinearMapClass (BoundedBicomplexLinearMap X Y) (Bicomplex ℝ) X Y where
  map_add T := T.toLinearMap.map_add
  map_smulₛₗ T := T.toLinearMap.map_smul

/-- Construct a `BoundedBicomplexLinearMap` from a `Bicomplex ℝ`-linear map and a
$\mathbb{D}$-bound. -/
@[expose] def mk' (T : X →ₗ[Bicomplex ℝ] Y) (hT : IsDBoundedLinearMap T) :
    BoundedBicomplexLinearMap X Y :=
  ⟨T, hT⟩

@[simp]
lemma mk'_apply (T : X →ₗ[Bicomplex ℝ] Y) (hT : IsDBoundedLinearMap T) (x : X) :
    mk' T hT x = T x := by
  rfl

@[simp]
lemma toLinearMap_apply (T : BoundedBicomplexLinearMap X Y) (x : X) :
    T.toLinearMap x = T x := by
  rfl

@[ext]
theorem ext {T S : BoundedBicomplexLinearMap X Y} (h : ∀ x : X, T x = S x) : T = S :=
  DFunLike.ext T S h

theorem isDBounded (T : BoundedBicomplexLinearMap X Y) : IsDBoundedLinearMap T.toLinearMap :=
  T.isDBounded'

theorem exists_bound (T : BoundedBicomplexLinearMap X Y) :
    ∃ M : SplitComplex ℝ, 0 ≤ M ∧ ∀ x : X, hnorm (T x) ≤ M * hnorm x :=
  T.isDBounded'

theorem continuous (T : BoundedBicomplexLinearMap X Y) : Continuous T := by
  obtain ⟨M, _, hbound⟩ := T.exists_bound
  refine LipschitzWith.continuous (K := (⟨√2 * ‖M‖, by positivity⟩ : NNReal))
    (LipschitzWith.of_dist_le_mul fun x y ↦ ?_)
  change dist (T x) (T y) ≤ (√2 * ‖M‖) * dist x y
  rw [dist_eq_norm, dist_eq_norm, ← map_sub T, norm_eq_norm_hnorm, norm_eq_norm_hnorm (x - y)]
  exact (SplitComplex.norm_le_norm_of_nonneg_of_le (hnorm_nonneg _)
    (hbound (x - y))).trans (SplitComplex.norm_mul_le M (hnorm (x - y)))

instance : ContinuousMapClass (BoundedBicomplexLinearMap X Y) X Y where
  map_continuous T := T.continuous

theorem continuous_iff_isDBounded (T : X →ₗ[Bicomplex ℝ] Y) :
    Continuous T ↔ IsDBoundedLinearMap T := by
  constructor
  · intro hT
    have hp : Continuous ((hnormSeminorm Y).compLinearMap T) :=
      (continuous_hnorm.comp hT).congr fun x ↦ by
        simp only [Function.comp_apply, HyperbolicSeminorm.compLinearMap_apply,
          hnormSeminorm_apply]
    obtain ⟨M, hM, hbound⟩ := ((hnormSeminorm Y).compLinearMap T).continuous_iff_exists_bound.mp hp
    refine (isDBoundedLinearMap_def T).mpr ⟨M, hM, fun x ↦ ?_⟩
    simpa only [HyperbolicSeminorm.compLinearMap_apply, hnormSeminorm_apply] using hbound x
  · intro hT
    exact (mk' T hT).continuous

/-- Construct a `BoundedBicomplexLinearMap` from a continuous `Bicomplex ℝ`-linear map. -/
def ofContinuous (T : X →ₗ[Bicomplex ℝ] Y) (hT : Continuous T) : BoundedBicomplexLinearMap X Y :=
  mk' T ((continuous_iff_isDBounded T).mp hT)

@[simp]
lemma ofContinuous_apply (T : X →ₗ[Bicomplex ℝ] Y) (hT : Continuous T) (x : X) :
    ofContinuous T hT x = T x := by
  rfl

/-- View a `BoundedBicomplexLinearMap` as a continuous `Bicomplex ℝ`-linear map. -/
def toContinuousLinearMap (T : BoundedBicomplexLinearMap X Y) : X →L[Bicomplex ℝ] Y :=
  ⟨T.toLinearMap, T.continuous⟩

@[simp]
lemma toContinuousLinearMap_apply (T : BoundedBicomplexLinearMap X Y) (x : X) :
    T.toContinuousLinearMap x = T x := by
  rfl

instance : Zero (BoundedBicomplexLinearMap X Y) :=
  ⟨mk' 0 ((isDBoundedLinearMap_def 0).mpr ⟨0, le_rfl, fun _ ↦ by simp⟩)⟩

instance : Add (BoundedBicomplexLinearMap X Y) :=
  ⟨fun T S ↦ mk' (T.toLinearMap + S.toLinearMap) ((isDBoundedLinearMap_def _).mpr (by
    obtain ⟨M₁, hM₁, hb₁⟩ := T.exists_bound
    obtain ⟨M₂, hM₂, hb₂⟩ := S.exists_bound
    refine ⟨M₁ + M₂, add_nonneg hM₁ hM₂, fun x ↦ ?_⟩
    simp only [LinearMap.add_apply, add_mul]
    exact (hnorm_add_le _ _).trans (add_le_add (hb₁ x) (hb₂ x))))⟩

instance : Neg (BoundedBicomplexLinearMap X Y) :=
  ⟨fun T ↦ mk' (-T.toLinearMap) ((isDBoundedLinearMap_def _).mpr (by
    obtain ⟨M, hM, hb⟩ := T.exists_bound
    exact ⟨M, hM, fun x ↦ by simpa using hb x⟩))⟩

instance : Sub (BoundedBicomplexLinearMap X Y) :=
  ⟨fun T S ↦ mk' (T.toLinearMap - S.toLinearMap) ((isDBoundedLinearMap_def _).mpr (by
    obtain ⟨M₁, hM₁, hb₁⟩ := T.exists_bound
    obtain ⟨M₂, hM₂, hb₂⟩ := S.exists_bound
    refine ⟨M₁ + M₂, add_nonneg hM₁ hM₂, fun x ↦ ?_⟩
    rw [LinearMap.sub_apply, sub_eq_add_neg, add_mul]
    exact (hnorm_add_le _ _).trans (by simpa using add_le_add (hb₁ x) (hb₂ x))))⟩

instance : SMul (Bicomplex ℝ) (BoundedBicomplexLinearMap X Y) :=
  ⟨fun μ T ↦ mk' (μ • T.toLinearMap) ((isDBoundedLinearMap_def _).mpr (by
    obtain ⟨M, hM, hb⟩ := T.exists_bound
    refine ⟨Bicomplex.hmod μ * M, mul_nonneg (Bicomplex.hmod_nonneg μ) hM, fun x ↦ ?_⟩
    simp only [LinearMap.smul_apply, hnorm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb x) (Bicomplex.hmod_nonneg μ)))⟩

@[simp] lemma zero_apply (x : X) : (0 : BoundedBicomplexLinearMap X Y) x = 0 := by rfl

@[simp] lemma add_apply (T S : BoundedBicomplexLinearMap X Y) (x : X) :
    (T + S) x = T x + S x := by rfl

@[simp] lemma neg_apply (T : BoundedBicomplexLinearMap X Y) (x : X) :
    (-T) x = -T x := by rfl

@[simp] lemma sub_apply (T S : BoundedBicomplexLinearMap X Y) (x : X) :
    (T - S) x = T x - S x := by rfl

@[simp] lemma smul_apply (μ : Bicomplex ℝ) (T : BoundedBicomplexLinearMap X Y) (x : X) :
    (μ • T) x = μ • T x := by rfl

instance : AddCommGroup (BoundedBicomplexLinearMap X Y) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := ext fun _ ↦ add_comm _ _

instance : Module (Bicomplex ℝ) (BoundedBicomplexLinearMap X Y) where
  one_smul T := ext fun x ↦ by simp only [smul_apply, one_smul]
  mul_smul μ ν T := ext fun x ↦ by simp only [smul_apply, mul_smul]
  smul_zero μ := ext fun x ↦ by simp only [smul_apply, zero_apply, smul_zero]
  smul_add μ T S := ext fun x ↦ by simp only [smul_apply, add_apply, smul_add]
  add_smul μ ν T := ext fun x ↦ by simp only [smul_apply, add_apply, add_smul]
  zero_smul T := ext fun x ↦ by simp only [smul_apply, zero_apply, zero_smul]

/-- Hyperbolic operator norm
$\|T\|_{\mathbb{D}} = \sup_{\mathbb{D}} \{\|T x\|_{\mathbb{D}, Y} \mid
\|x\|_{\mathbb{D}, X} \le 1\}$. -/
def hOpNorm (T : BoundedBicomplexLinearMap X Y) : SplitComplex ℝ :=
  SplitComplex.hSup { hnorm (T x) | (x : X) (_ : hnorm x ≤ 1) }

lemma hOpNorm_def (T : BoundedBicomplexLinearMap X Y) :
    T.hOpNorm = SplitComplex.hSup { hnorm (T x) | (x : X) (_ : hnorm x ≤ 1) } := by
  rfl

private theorem bddAbove_hOpNorm_set (T : BoundedBicomplexLinearMap X Y) :
    BddAbove { hnorm (T x) | (x : X) (_ : hnorm x ≤ 1) } := by
  obtain ⟨M, hM, hb⟩ := T.exists_bound
  refine ⟨M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (hb x).trans (by simpa using mul_le_mul_of_nonneg_left hx hM)

@[simp]
theorem hOpNorm_nonneg (T : BoundedBicomplexLinearMap X Y) : 0 ≤ T.hOpNorm :=
  SplitComplex.hSup_nonneg ⟨0, 0, hnorm_zero.le.trans zero_le_one, by simp⟩
    (bddAbove_hOpNorm_set T) (by rintro _ ⟨x, _, rfl⟩; exact hnorm_nonneg _)

/-- Exact operator-norm bound $\|T x\|_{\mathbb{D}, Y} \le \|T\|_{\mathbb{D}}
\|x\|_{\mathbb{D}, X}$ for all $x \in X$, including zero-divisor norms. -/
theorem hnorm_apply_le_hOpNorm_mul (T : BoundedBicomplexLinearMap X Y) (x : X) :
    hnorm (T x) ≤ T.hOpNorm * hnorm x := by
  let xhat : X := Bicomplex.coeHyperbolic (SplitComplex.pseudoInv (hnorm x)) • x
  have hxhat : hnorm xhat ≤ 1 := by
    dsimp only [xhat]
    rw [hnorm_smul, Bicomplex.hmod_coeHyperbolic_of_nonneg (SplitComplex.pseudoInv_nonneg _)]
    exact SplitComplex.pseudoInv_mul_le_one (hnorm_nonneg x)
  have hTxhat : hnorm (T xhat) ≤ T.hOpNorm :=
    SplitComplex.le_hSup (bddAbove_hOpNorm_set T) ⟨xhat, hxhat, rfl⟩
  have hx_eq : Bicomplex.coeHyperbolic (hnorm x) • xhat = x := by
    dsimp only [xhat]
    rw [← mul_smul, ← map_mul]
    exact coeHyperbolic_hnorm_mul_pseudoInv_smul x
  calc
    hnorm (T x) = hnorm (T (Bicomplex.coeHyperbolic (hnorm x) • xhat)) := by rw [hx_eq]
    _ = hnorm (Bicomplex.coeHyperbolic (hnorm x) • T xhat) := by rw [map_smul]
    _ = hnorm x * hnorm (T xhat) := by
      rw [hnorm_smul, Bicomplex.hmod_coeHyperbolic_of_nonneg (hnorm_nonneg x)]
    _ ≤ hnorm x * T.hOpNorm := mul_le_mul_of_nonneg_left hTxhat (hnorm_nonneg x)
    _ = T.hOpNorm * hnorm x := mul_comm _ _

theorem hOpNorm_le_iff (T : BoundedBicomplexLinearMap X Y) {M : SplitComplex ℝ} (hM : 0 ≤ M) :
    T.hOpNorm ≤ M ↔ ∀ x : X, hnorm (T x) ≤ M * hnorm x := by
  constructor
  · intro hle x
    exact (T.hnorm_apply_le_hOpNorm_mul x).trans (mul_le_mul_of_nonneg_right hle (hnorm_nonneg x))
  · intro hb
    have hne : ({ hnorm (T x) | (x : X) (_ : hnorm x ≤ 1) } : Set (SplitComplex ℝ)).Nonempty :=
      ⟨hnorm (T 0), 0, hnorm_zero.le.trans zero_le_one, rfl⟩
    refine SplitComplex.hSup_le hne ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (hb x).trans (by simpa using mul_le_mul_of_nonneg_left hx hM)

/-! #### Splitting into complex continuous linear maps on $e_+ X$ and $e_- X$ -/

private lemma smul_eq_peircePlus_smul_of_ePlus {Z : Type*} [AddCommGroup Z]
    [Module (Bicomplex ℝ) Z] (μ : Bicomplex ℝ) {z : Z}
    (hz : (Bicomplex.ePlus : Bicomplex ℝ) • z = z) :
    μ • z = Bicomplex.ofComplexIReal μ.peircePlus • z := by
  conv_lhs => rw [← hz, ← mul_smul]
  conv_rhs => rw [← hz, ← mul_smul]
  congr 1
  exact Bicomplex.ext_peirce (by simp) (by simp)

private lemma smul_eq_peirceMinus_smul_of_eMinus {Z : Type*} [AddCommGroup Z]
    [Module (Bicomplex ℝ) Z] (μ : Bicomplex ℝ) {z : Z}
    (hz : (Bicomplex.eMinus : Bicomplex ℝ) • z = z) :
    μ • z = Bicomplex.ofComplexIReal μ.peirceMinus • z := by
  conv_lhs => rw [← hz, ← mul_smul]
  conv_rhs => rw [← hz, ← mul_smul]
  congr 1
  exact Bicomplex.ext_peirce (by simp) (by simp)

/-- Restriction of a `BoundedBicomplexLinearMap` $T : X \to Y$ to the first idempotent factor
$e_+ X \to e_+ Y$. -/
def factor₁ (T : BoundedBicomplexLinearMap X Y) :
    IdempotentFactor Bicomplex.ePlus X →L[ℂ] IdempotentFactor Bicomplex.ePlus Y where
  toFun u := ⟨T u.val, by rw [← map_smul, u.smul_eq]⟩
  map_add' u v := by ext; exact map_add T u.val v.val
  map_smul' c u := by ext; exact map_smul T (Bicomplex.ofComplexIReal c) u.val
  cont :=
    IdempotentFactor.continuous_iff_val.mpr (T.continuous.comp IdempotentFactor.continuous_val)

/-- Restriction of a `BoundedBicomplexLinearMap` $T : X \to Y$ to the second idempotent factor
$e_- X \to e_- Y$. -/
def factor₂ (T : BoundedBicomplexLinearMap X Y) :
    IdempotentFactor Bicomplex.eMinus X →L[ℂ] IdempotentFactor Bicomplex.eMinus Y where
  toFun u := ⟨T u.val, by rw [← map_smul, u.smul_eq]⟩
  map_add' u v := by ext; exact map_add T u.val v.val
  map_smul' c u := by ext; exact map_smul T (Bicomplex.ofComplexIReal c) u.val
  cont :=
    IdempotentFactor.continuous_iff_val.mpr (T.continuous.comp IdempotentFactor.continuous_val)

@[simp]
lemma factor₁_apply_val (T : BoundedBicomplexLinearMap X Y)
    (u : IdempotentFactor Bicomplex.ePlus X) :
    (T.factor₁ u).val = T u.val := by
  rfl

@[simp]
lemma factor₂_apply_val (T : BoundedBicomplexLinearMap X Y)
    (u : IdempotentFactor Bicomplex.eMinus X) :
    (T.factor₂ u).val = T u.val := by
  rfl

@[simp]
theorem factor₁_proj₁ (T : BoundedBicomplexLinearMap X Y) (x : X) :
    T.factor₁ (IdempotentFactor.proj₁ x) = IdempotentFactor.proj₁ (T x) := by
  ext
  simp [← map_smul]

@[simp]
theorem factor₂_proj₂ (T : BoundedBicomplexLinearMap X Y) (x : X) :
    T.factor₂ (IdempotentFactor.proj₂ x) = IdempotentFactor.proj₂ (T x) := by
  ext
  simp [← map_smul]

private lemma factor_opNorm_bound₁
    (T₁ : IdempotentFactor Bicomplex.ePlus X →L[ℂ] IdempotentFactor Bicomplex.ePlus Y)
    (x : X) :
    hnorm₁ (T₁ (IdempotentFactor.proj₁ x)).val ≤ ‖T₁‖ * hnorm₁ x := by
  have hc : (0 : ℝ) < √2 / 2 := by positivity
  refine le_of_mul_le_mul_left ?_ hc
  calc
    (√2 / 2) * hnorm₁ (T₁ (IdempotentFactor.proj₁ x)).val
        = ‖T₁ (IdempotentFactor.proj₁ x)‖ := (IdempotentFactor.norm_eq_hnorm₁ _).symm
    _ ≤ ‖T₁‖ * ‖IdempotentFactor.proj₁ x‖ := T₁.le_opNorm _
    _ = ‖T₁‖ * ((√2 / 2) * hnorm₁ x) := by rw [IdempotentFactor.norm_proj₁]
    _ = (√2 / 2) * (‖T₁‖ * hnorm₁ x) := by ring

private lemma factor_opNorm_bound₂
    (T₂ : IdempotentFactor Bicomplex.eMinus X →L[ℂ] IdempotentFactor Bicomplex.eMinus Y)
    (x : X) :
    hnorm₂ (T₂ (IdempotentFactor.proj₂ x)).val ≤ ‖T₂‖ * hnorm₂ x := by
  have hc : (0 : ℝ) < √2 / 2 := by positivity
  refine le_of_mul_le_mul_left ?_ hc
  calc
    (√2 / 2) * hnorm₂ (T₂ (IdempotentFactor.proj₂ x)).val
        = ‖T₂ (IdempotentFactor.proj₂ x)‖ := (IdempotentFactor.norm_eq_hnorm₂ _).symm
    _ ≤ ‖T₂‖ * ‖IdempotentFactor.proj₂ x‖ := T₂.le_opNorm _
    _ = ‖T₂‖ * ((√2 / 2) * hnorm₂ x) := by rw [IdempotentFactor.norm_proj₂]
    _ = (√2 / 2) * (‖T₂‖ * hnorm₂ x) := by ring

/-- Assemble a `BoundedBicomplexLinearMap` from complex continuous linear maps on $e_+ X \to e_+ Y$
and $e_- X \to e_- Y$. -/
def ofFactors
    (T₁ : IdempotentFactor Bicomplex.ePlus X →L[ℂ] IdempotentFactor Bicomplex.ePlus Y)
    (T₂ : IdempotentFactor Bicomplex.eMinus X →L[ℂ] IdempotentFactor Bicomplex.eMinus Y) :
    BoundedBicomplexLinearMap X Y :=
  mk'
    { toFun x := (T₁ (IdempotentFactor.proj₁ x)).val + (T₂ (IdempotentFactor.proj₂ x)).val
      map_add' x y := by
        simp only [IdempotentFactor.proj₁_add, IdempotentFactor.proj₂_add, map_add,
          IdempotentFactor.val_add]
        abel
      map_smul' μ x := by
        simp only [IdempotentFactor.proj₁_smul_bicomplex, IdempotentFactor.proj₂_smul_bicomplex,
          map_smul, IdempotentFactor.val_smul, smul_add, RingHom.id_apply]
        congr 1
        · exact (smul_eq_peircePlus_smul_of_ePlus μ (T₁ (IdempotentFactor.proj₁ x)).smul_eq).symm
        · exact (smul_eq_peirceMinus_smul_of_eMinus μ
            (T₂ (IdempotentFactor.proj₂ x)).smul_eq).symm }
    ((isDBoundedLinearMap_def _).mpr
      ⟨‖T₁‖ • SplitComplex.ePlus + ‖T₂‖ • SplitComplex.eMinus,
        SplitComplex.nonneg_iff.mpr ⟨by simp, by simp⟩,
        fun x ↦ by
          have hz1 : hnorm₁ (T₂ (IdempotentFactor.proj₂ x)).val = 0 :=
            hnorm₁_eq_zero_of_mem_idempotentSubmodule₂ (T₂ _).smul_eq
          have hz2 : hnorm₂ (T₁ (IdempotentFactor.proj₁ x)).val = 0 :=
            hnorm₂_eq_zero_of_mem_idempotentSubmodule₁ (T₁ _).smul_eq
          have htri := SplitComplex.le_def.mp (hnorm_add_le
            (T₁ (IdempotentFactor.proj₁ x)).val (T₂ (IdempotentFactor.proj₂ x)).val)
          rw [SplitComplex.le_def]
          refine ⟨?_, ?_⟩
          · have htri1 := htri.1
            simp only [SplitComplex.idempPlus_add, ← hnorm₁_def, hz1, add_zero] at htri1
            simpa [← hnorm₁_def] using htri1.trans (factor_opNorm_bound₁ T₁ x)
          · have htri2 := htri.2
            simp only [SplitComplex.idempMinus_add, ← hnorm₂_def, hz2, zero_add] at htri2
            simpa [← hnorm₂_def] using htri2.trans (factor_opNorm_bound₂ T₂ x)⟩)

@[simp]
lemma ofFactors_apply
    (T₁ : IdempotentFactor Bicomplex.ePlus X →L[ℂ] IdempotentFactor Bicomplex.ePlus Y)
    (T₂ : IdempotentFactor Bicomplex.eMinus X →L[ℂ] IdempotentFactor Bicomplex.eMinus Y)
    (x : X) :
    ofFactors T₁ T₂ x =
      (T₁ (IdempotentFactor.proj₁ x)).val + (T₂ (IdempotentFactor.proj₂ x)).val := by
  rfl

theorem hOpNorm_eq_factors (T : BoundedBicomplexLinearMap X Y) :
    T.hOpNorm = ‖T.factor₁‖ • SplitComplex.ePlus + ‖T.factor₂‖ • SplitComplex.eMinus := by
  refine le_antisymm ?_ ?_
  · have hfac_nonneg :
        (0 : SplitComplex ℝ) ≤
          ‖T.factor₁‖ • (SplitComplex.ePlus : SplitComplex ℝ) +
            ‖T.factor₂‖ • SplitComplex.eMinus := by
      rw [SplitComplex.nonneg_iff]
      simp
    rw [T.hOpNorm_le_iff hfac_nonneg]
    intro x
    have hT : T x =
        (T.factor₁ (IdempotentFactor.proj₁ x)).val +
          (T.factor₂ (IdempotentFactor.proj₂ x)).val := by
      simp only [factor₁_apply_val, factor₂_apply_val, IdempotentFactor.proj₁_val,
        IdempotentFactor.proj₂_val]
      rw [← map_add T, ← add_smul, Bicomplex.ePlus_add_eMinus, one_smul]
    have htri := SplitComplex.le_def.mp (hnorm_add_le
      (T.factor₁ (IdempotentFactor.proj₁ x)).val
      (T.factor₂ (IdempotentFactor.proj₂ x)).val)
    rw [← hT] at htri
    rw [SplitComplex.le_def]
    refine ⟨?_, ?_⟩
    · have hz :=
        hnorm₁_eq_zero_of_mem_idempotentSubmodule₂ (T.factor₂ (IdempotentFactor.proj₂ x)).smul_eq
      have htri1 := htri.1
      simp only [SplitComplex.idempPlus_add, ← hnorm₁_def, hz, add_zero] at htri1
      simpa [← hnorm₁_def] using htri1.trans (factor_opNorm_bound₁ T.factor₁ x)
    · have hz :=
        hnorm₂_eq_zero_of_mem_idempotentSubmodule₁ (T.factor₁ (IdempotentFactor.proj₁ x)).smul_eq
      have htri2 := htri.2
      simp only [SplitComplex.idempMinus_add, ← hnorm₂_def, hz, zero_add] at htri2
      simpa [← hnorm₂_def] using htri2.trans (factor_opNorm_bound₂ T.factor₂ x)
  · rw [SplitComplex.le_def, SplitComplex.idempPlus_add, SplitComplex.idempMinus_add]
    simp only [SplitComplex.idempPlus_smul, SplitComplex.idempPlus_ePlus,
      SplitComplex.idempPlus_eMinus, mul_one, mul_zero, add_zero, SplitComplex.idempMinus_smul,
      SplitComplex.idempMinus_ePlus, SplitComplex.idempMinus_eMinus, zero_add]
    refine ⟨?_, ?_⟩
    · refine ContinuousLinearMap.opNorm_le_bound T.factor₁
        (SplitComplex.nonneg_iff.mp T.hOpNorm_nonneg).1 fun u ↦ ?_
      have hbd := (SplitComplex.le_def.mp (T.hnorm_apply_le_hOpNorm_mul u.val)).1
      rw [IdempotentFactor.norm_eq_hnorm₁, IdempotentFactor.norm_eq_hnorm₁, factor₁_apply_val]
      calc
        (√2 / 2) * hnorm₁ (T u.val)
            ≤ (√2 / 2) * (SplitComplex.idempPlus T.hOpNorm * hnorm₁ u.val) :=
          mul_le_mul_of_nonneg_left (by simpa [← hnorm₁_def] using hbd) (by positivity)
        _ = SplitComplex.idempPlus T.hOpNorm * ((√2 / 2) * hnorm₁ u.val) := by ring
    · refine ContinuousLinearMap.opNorm_le_bound T.factor₂
        (SplitComplex.nonneg_iff.mp T.hOpNorm_nonneg).2 fun u ↦ ?_
      have hbd := (SplitComplex.le_def.mp (T.hnorm_apply_le_hOpNorm_mul u.val)).2
      rw [IdempotentFactor.norm_eq_hnorm₂, IdempotentFactor.norm_eq_hnorm₂, factor₂_apply_val]
      calc
        (√2 / 2) * hnorm₂ (T u.val)
            ≤ (√2 / 2) * (SplitComplex.idempMinus T.hOpNorm * hnorm₂ u.val) :=
          mul_le_mul_of_nonneg_left (by simpa [← hnorm₂_def] using hbd) (by positivity)
        _ = SplitComplex.idempMinus T.hOpNorm * ((√2 / 2) * hnorm₂ u.val) := by ring

end Core

/-- Canonical `Bicomplex ℝ`-linear isomorphism between bounded `Bicomplex ℝ`-linear operators
$X \to Y$ and `TwistedDirectSum` of complex bounded linear operators on $e_+ X \to e_+ Y$ and
$e_- X \to e_- Y$. -/
def factorsEquiv (X Y : Type*) [NormedAddCommGroup X] [Module (Bicomplex ℝ) X]
    [HyperbolicNormedModule X] [NormedAddCommGroup Y] [Module (Bicomplex ℝ) Y]
    [HyperbolicNormedModule Y] :
    BoundedBicomplexLinearMap X Y ≃ₗ[Bicomplex ℝ]
      TwistedDirectSum
        (IdempotentFactor Bicomplex.ePlus X →L[ℂ] IdempotentFactor Bicomplex.ePlus Y)
        (IdempotentFactor Bicomplex.eMinus X →L[ℂ] IdempotentFactor Bicomplex.eMinus Y) where
  toFun T := ⟨T.factor₁, T.factor₂⟩
  invFun P := ofFactors P.fst P.snd
  left_inv T := by
    ext x
    simp only [ofFactors_apply, factor₁_apply_val, factor₂_apply_val, IdempotentFactor.proj₁_val,
      IdempotentFactor.proj₂_val]
    rw [← map_add T, ← add_smul, Bicomplex.ePlus_add_eMinus, one_smul]
  right_inv P := by
    rcases P with ⟨T₁, T₂⟩
    ext u
    · simp only [factor₁_apply_val, ofFactors_apply, IdempotentFactor.proj₁_val_eq_self,
        IdempotentFactor.proj₂_val_eq_zero, map_zero, IdempotentFactor.val_zero, add_zero]
    · simp only [factor₂_apply_val, ofFactors_apply, IdempotentFactor.proj₁_val_eq_zero,
        IdempotentFactor.proj₂_val_eq_self, map_zero, IdempotentFactor.val_zero, zero_add]
  map_add' _ _ := by ext <;> rfl
  map_smul' μ T := by
    ext u
    · exact smul_eq_peircePlus_smul_of_ePlus μ (T.factor₁ u).smul_eq
    · exact smul_eq_peirceMinus_smul_of_eMinus μ (T.factor₂ u).smul_eq

section FactorsNormed

variable {X Y : Type*} [NormedAddCommGroup X] [Module (Bicomplex ℝ) X] [HyperbolicNormedModule X]
  [NormedAddCommGroup Y] [Module (Bicomplex ℝ) Y] [HyperbolicNormedModule Y]

theorem hnorm_factorsEquiv (T : BoundedBicomplexLinearMap X Y) :
    hnorm (factorsEquiv X Y T) = T.hOpNorm := by
  rw [TwistedDirectSum.hnorm_def]
  exact T.hOpNorm_eq_factors.symm

instance : NormedAddCommGroup (BoundedBicomplexLinearMap X Y) :=
  NormedAddCommGroup.induced (BoundedBicomplexLinearMap X Y) _
    (factorsEquiv X Y).toAddEquiv (factorsEquiv X Y).injective

instance : HyperbolicNormedModule (BoundedBicomplexLinearMap X Y) where
  hnorm := hOpNorm
  hnorm_smul μ T := by
    rw [← hnorm_factorsEquiv (μ • T), map_smul, hnorm_smul, hnorm_factorsEquiv]
  hnorm_add_le T S := by
    rw [← hnorm_factorsEquiv (T + S), map_add, ← hnorm_factorsEquiv T, ← hnorm_factorsEquiv S]
    exact hnorm_add_le _ _
  norm_eq_norm_hnorm T := by
    change ‖factorsEquiv X Y T‖ = ‖T.hOpNorm‖
    rw [norm_eq_norm_hnorm (factorsEquiv X Y T), hnorm_factorsEquiv]

@[simp]
lemma hnorm_eq_hOpNorm (T : BoundedBicomplexLinearMap X Y) : hnorm T = T.hOpNorm := by rfl

end FactorsNormed

/-- Exact isometric equivalence between `BoundedBicomplexLinearMap X Y` and the twisted direct
sum of complex bounded operator spaces. -/
def factorsIsometry (X Y : Type*) [NormedAddCommGroup X] [Module (Bicomplex ℝ) X]
    [HyperbolicNormedModule X] [NormedAddCommGroup Y] [Module (Bicomplex ℝ) Y]
    [HyperbolicNormedModule Y] :
    BoundedBicomplexLinearMap X Y ≃ᵢ
      TwistedDirectSum
        (IdempotentFactor Bicomplex.ePlus X →L[ℂ] IdempotentFactor Bicomplex.ePlus Y)
        (IdempotentFactor Bicomplex.eMinus X →L[ℂ] IdempotentFactor Bicomplex.eMinus Y) where
  toEquiv := (factorsEquiv X Y).toEquiv
  isometry_toFun := isometry_iff_dist_eq.mpr fun _ _ ↦ rfl

/-- Identity operator on $X$ as a `BoundedBicomplexLinearMap`. -/
def id (X : Type*) [NormedAddCommGroup X] [Module (Bicomplex ℝ) X] [HyperbolicNormedModule X] :
    BoundedBicomplexLinearMap X X :=
  mk' LinearMap.id ((isDBoundedLinearMap_def _).mpr ⟨1, zero_le_one, fun x ↦ by simp⟩)

section Core

variable {X Y : Type*} [NormedAddCommGroup X] [Module (Bicomplex ℝ) X] [HyperbolicNormedModule X]
  [NormedAddCommGroup Y] [Module (Bicomplex ℝ) Y] [HyperbolicNormedModule Y]

instance [CompleteSpace Y] : CompleteSpace (BoundedBicomplexLinearMap X Y) :=
  (factorsIsometry X Y).completeSpace_iff.mpr inferInstance

@[simp] lemma id_apply (x : X) : id X x = x := by rfl

theorem hOpNorm_id_le : (id X).hOpNorm ≤ 1 :=
  ((id X).hOpNorm_le_iff zero_le_one).mpr fun x ↦ by simp

/-- Composition of two $\mathbb{D}$-bounded `Bicomplex ℝ`-linear operators. -/
def comp {Z : Type*} [NormedAddCommGroup Z] [Module (Bicomplex ℝ) Z] [HyperbolicNormedModule Z]
    (S : BoundedBicomplexLinearMap Y Z) (T : BoundedBicomplexLinearMap X Y) :
    BoundedBicomplexLinearMap X Z :=
  mk' (S.toLinearMap.comp T.toLinearMap) ((isDBoundedLinearMap_def _).mpr
    ⟨S.hOpNorm * T.hOpNorm, mul_nonneg S.hOpNorm_nonneg T.hOpNorm_nonneg, fun x ↦ by
      calc
        hnorm (S (T x)) ≤ S.hOpNorm * hnorm (T x) := S.hnorm_apply_le_hOpNorm_mul (T x)
        _ ≤ S.hOpNorm * (T.hOpNorm * hnorm x) :=
          mul_le_mul_of_nonneg_left (T.hnorm_apply_le_hOpNorm_mul x) S.hOpNorm_nonneg
        _ = (S.hOpNorm * T.hOpNorm) * hnorm x := (mul_assoc _ _ _).symm⟩)

@[simp]
lemma comp_apply {Z : Type*} [NormedAddCommGroup Z] [Module (Bicomplex ℝ) Z]
    [HyperbolicNormedModule Z] (S : BoundedBicomplexLinearMap Y Z)
    (T : BoundedBicomplexLinearMap X Y) (x : X) :
    S.comp T x = S (T x) := by
  rfl

/-- Submultiplicativity of the hyperbolic operator norm:
$\|S \circ T\|_{\mathbb{D}} \le \|S\|_{\mathbb{D}}\,\|T\|_{\mathbb{D}}$. -/
theorem hOpNorm_comp_le {Z : Type*} [NormedAddCommGroup Z] [Module (Bicomplex ℝ) Z]
    [HyperbolicNormedModule Z] (S : BoundedBicomplexLinearMap Y Z)
    (T : BoundedBicomplexLinearMap X Y) :
    (S.comp T).hOpNorm ≤ S.hOpNorm * T.hOpNorm :=
  ((S.comp T).hOpNorm_le_iff (mul_nonneg S.hOpNorm_nonneg T.hOpNorm_nonneg)).mpr fun x ↦
    (S.hnorm_apply_le_hOpNorm_mul (T x)).trans
      ((mul_le_mul_of_nonneg_left (T.hnorm_apply_le_hOpNorm_mul x) S.hOpNorm_nonneg).trans_eq
        (mul_assoc _ _ _).symm)

theorem isDBoundedLinearMap_iff_factors (T : X →ₗ[Bicomplex ℝ] Y) :
    IsDBoundedLinearMap T ↔
      ∃ (T₁ : IdempotentFactor Bicomplex.ePlus X →L[ℂ] IdempotentFactor Bicomplex.ePlus Y)
        (T₂ : IdempotentFactor Bicomplex.eMinus X →L[ℂ] IdempotentFactor Bicomplex.eMinus Y),
        ∀ x : X, T x =
          (T₁ (IdempotentFactor.proj₁ x)).val + (T₂ (IdempotentFactor.proj₂ x)).val := by
  constructor
  · intro hT
    refine ⟨(mk' T hT).factor₁, (mk' T hT).factor₂, fun x ↦ ?_⟩
    simp only [factor₁_apply_val, factor₂_apply_val, mk'_apply, IdempotentFactor.proj₁_val,
      IdempotentFactor.proj₂_val]
    rw [← map_add T, ← add_smul, Bicomplex.ePlus_add_eMinus, one_smul]
  · rintro ⟨T₁, T₂, hdecomp⟩
    have heq : T = (ofFactors T₁ T₂).toLinearMap :=
      LinearMap.ext fun x ↦ by simpa only [toLinearMap_apply, ofFactors_apply] using hdecomp x
    rw [heq]
    exact (ofFactors T₁ T₂).isDBounded

end Core

end BoundedBicomplexLinearMap

end PaperLib

end
