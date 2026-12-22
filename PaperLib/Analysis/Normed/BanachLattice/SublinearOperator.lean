module

public import PaperLib.Analysis.Normed.BanachLattice.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Sublinear, Weakly Nonlinear, and Comonotone-Additive Operators on Banach Lattices

This module develops foundational theory for sublinear, translatable, weakly nonlinear, unital,
and comonotone-additive operators between ordered real vector spaces, normed Riesz spaces, and
Banach lattices, together with their operator norm, automatic Lipschitz continuity, and
Crandall–Tartar nonexpansiveness:

1. **Operator predicates and algebraic closure**: sublinear operators (`IsSublinearOperator`),
   translatable operators (`IsTranslatable`), weakly nonlinear operators (`IsWeaklyNonlinear`),
   unital operators (`IsUnitalOperator`), and comonotonicity / comonotone additivity
   (`IsComonotone`, `IsComonotoneAdditive`), with complete `_def`/`_iff` APIs, convexity
   characterization, finite-sum and Cesàro-mean closure, and the order-Lipschitz inequality
   `|T x - T y| ≤ T |x - y|` for monotone sublinear operators between vector lattices.
2. **Sublinear operator norm and Lipschitz regularity**: `sublinearOpNorm T` defined as the
   infimum of nonnegative linear growth bounds, closed-unit-ball supremum realization, continuity
   at `0` implying global boundedness and `2 * sublinearOpNorm T`-Lipschitz continuity for
   continuous sublinear operators into normed Riesz spaces, and the nonlinear Krein automatic
   continuity theorem showing that every monotone sublinear operator from a Banach lattice into a
   normed Riesz space is automatically bounded and `sublinearOpNorm T`-Lipschitz continuous (with
   exact Lipschitz constant `sublinearOpNorm T`).
3. **Crandall–Tartar equivalence and separating examples**: equivalence between monotonicity and
   `1`-Lipschitz continuity for translatable unital operators on `α →ᵇ ℝ`, together with concrete
   positive and negative witnesses separating sublinearity, monotonicity, and translatability.

## Main declarations

- `IsSublinearOperator`, `isSublinearOperator_def`, `isSublinearOperator_iff`,
  `IsSublinearOperator.map_add_le`, `IsSublinearOperator.map_smul_of_nonneg`,
  `IsSublinearOperator.map_zero`, `IsSublinearOperator.map_nonneg_of_monotone`,
  `IsSublinearOperator.map_convex_le`, `IsSublinearOperator.convexOn`,
  `isSublinearOperator_iff_convexOn_and_posHom`, `IsSublinearOperator.sum_le`,
  `IsSublinearOperator.add`, `IsSublinearOperator.smul_of_nonneg`,
  `IsSublinearOperator.finset_sum`, `IsSublinearOperator.cesaroMean`,
  `IsSublinearOperator.abs_sub_le_of_monotone`, `IsSublinearOperator.abs_apply_le_of_monotone`:
  sublinear operator API, convexity characterization, cone/Cesàro closure, and order-Lipschitz
  inequality.
- `IsTranslatable`, `isTranslatable_def`, `isTranslatable_iff`, `IsWeaklyNonlinear`,
  `isWeaklyNonlinear_def`, `isWeaklyNonlinear_iff`, `IsWeaklyNonlinear.add`,
  `IsWeaklyNonlinear.smul_of_nonneg`, `IsWeaklyNonlinear.finset_sum`,
  `IsWeaklyNonlinear.cesaroMean`, `IsUnitalOperator`, `isUnitalOperator_def`,
  `isUnitalOperator_iff`, `IsComonotone`, `isComonotone_def`, `isComonotone_iff`,
  `isComonotone_const_right`, `isComonotone_const_left`, `IsComonotoneAdditive`,
  `isComonotoneAdditive_def`, `isComonotoneAdditive_iff`,
  `IsComonotoneAdditive.isTranslatable_one`: translatability, weak nonlinearity, unitality, and
  comonotone additivity.
- `sublinearOpNorm`, `sublinearOpNorm_def`, `sublinearOpNorm_nonneg`, `sublinearOpNorm_le_of_bound`,
  `le_sublinearOpNorm`, `sublinearOpNorm_le_iff`, `norm_apply_le_sublinearOpNorm_mul`,
  `sublinearOpNorm_eq_sSup_closedBall`: operator norm for bounded sublinear operators.
- `IsSublinearOperator.exists_norm_apply_le_of_continuousAt_zero`,
  `IsSublinearOperator.exists_norm_apply_le_of_continuous`,
  `IsSublinearOperator.norm_sub_le_two_mul_opNorm`,
  `IsSublinearOperator.lipschitzWith_two_mul_opNorm`: boundedness and `2‖T‖`-Lipschitz continuity
  of continuous sublinear operators.
- `IsSublinearOperator.exists_norm_apply_le_of_monotone`,
  `IsSublinearOperator.norm_sub_le_opNorm_mul_of_monotone`,
  `IsSublinearOperator.lipschitzWith_of_monotone`, `IsSublinearOperator.continuous_of_monotone`,
  `IsSublinearOperator.opNorm_le_of_lipschitz`,
  `IsSublinearOperator.opNorm_le_of_lipschitz_of_nontrivial`: nonlinear Krein automatic continuity
  and exact Lipschitz constant for monotone sublinear operators out of Banach lattices.
- `monotone_iff_lipschitzWith_one_of_isTranslatable_of_unital`: Crandall–Tartar equivalence on
  `α →ᵇ ℝ`.
- `isWeaklyNonlinear_max_fin2`, `monotone_max_fin2`, `isSublinearOperator_abs_real`,
  `not_monotone_abs_real`, `isSublinearOperator_posPart_real`, `monotone_posPart_real`,
  `not_isTranslatable_posPart_real`: concrete positive and negative separating examples.

## References

* Sorin G. Gal, Constantin P. Niculescu, *Korovkin type theorems for weakly nonlinear and
  monotone operators*, arXiv:2206.14102 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace BanachLattice

open Filter Set Topology
open scoped BoundedContinuousFunction NNReal

/-! ### 1. Operator Predicates: Sublinearity, Translatability, Weak Nonlinearity, Comonotonicity -/

section SublinearDef

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F] [Preorder F]

/-- An operator `T : E → F` between real vector spaces (with `F` preordered) is *sublinear* if it
is subadditive (`T (x + y) ≤ T x + T y`) and positively homogeneous
(`T (α • x) = α • T x` for `0 ≤ α`). -/
def IsSublinearOperator (T : E → F) : Prop :=
  (∀ x y : E, T (x + y) ≤ T x + T y) ∧ ∀ (α : ℝ), 0 ≤ α → ∀ x : E, T (α • x) = α • T x

/-- Definitional equality for `IsSublinearOperator`. -/
theorem isSublinearOperator_def (T : E → F) :
    IsSublinearOperator T =
      ((∀ x y : E, T (x + y) ≤ T x + T y) ∧
        ∀ (α : ℝ), 0 ≤ α → ∀ x : E, T (α • x) = α • T x) :=
  rfl

/-- Unfolding equivalence for `IsSublinearOperator`. -/
@[simp, grind =]
theorem isSublinearOperator_iff {T : E → F} :
    IsSublinearOperator T ↔
      (∀ x y : E, T (x + y) ≤ T x + T y) ∧ ∀ (α : ℝ), 0 ≤ α → ∀ x : E, T (α • x) = α • T x :=
  Iff.rfl

/-- Subadditivity projection for `IsSublinearOperator`. -/
theorem IsSublinearOperator.map_add_le {T : E → F} (hT : IsSublinearOperator T) (x y : E) :
    T (x + y) ≤ T x + T y :=
  hT.1 x y

/-- Positive homogeneity projection for `IsSublinearOperator`. -/
theorem IsSublinearOperator.map_smul_of_nonneg {T : E → F} (hT : IsSublinearOperator T)
    {α : ℝ} (hα : 0 ≤ α) (x : E) : T (α • x) = α • T x :=
  hT.2 α hα x

/-- Every sublinear operator maps `0` to `0`. -/
theorem IsSublinearOperator.map_zero {T : E → F} (hT : IsSublinearOperator T) : T 0 = 0 := by
  simpa only [zero_smul] using hT.map_smul_of_nonneg le_rfl (0 : E)

/-- Every monotone sublinear operator maps nonnegative elements to nonnegative elements. -/
theorem IsSublinearOperator.map_nonneg_of_monotone [Preorder E] {T : E → F}
    (hT : IsSublinearOperator T) (hmono : Monotone T) {x : E} (hx : 0 ≤ x) : 0 ≤ T x := by
  simpa only [hT.map_zero] using hmono hx

/-- Every sublinear operator satisfies Jensen's binary convex combination inequality. -/
theorem IsSublinearOperator.map_convex_le {T : E → F} (hT : IsSublinearOperator T)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : E) :
    T (a • x + b • y) ≤ a • T x + b • T y := by
  calc
    T (a • x + b • y) ≤ T (a • x) + T (b • y) := hT.map_add_le _ _
    _ = a • T x + b • T y := by
      rw [hT.map_smul_of_nonneg ha x, hT.map_smul_of_nonneg hb y]

/-- A nonnegative scalar multiple of a sublinear operator is sublinear. -/
theorem IsSublinearOperator.smul_of_nonneg [PosSMulMono ℝ F] {T : E → F}
    (hT : IsSublinearOperator T) {c : ℝ} (hc : 0 ≤ c) : IsSublinearOperator (c • T) :=
  ⟨fun x y ↦ by
    simp only [Pi.smul_apply, ← smul_add]
    exact smul_le_smul_of_nonneg_left (hT.map_add_le x y) hc,
    fun α hα x ↦ by
      simp only [Pi.smul_apply, hT.map_smul_of_nonneg hα x, smul_comm c α]⟩

end SublinearDef

section SublinearConvex

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
  [PartialOrder F]

/-- Every sublinear operator is convex on `Set.univ`. -/
theorem IsSublinearOperator.convexOn {T : E → F} (hT : IsSublinearOperator T) :
    ConvexOn ℝ (Set.univ : Set E) T :=
  ⟨convex_univ, fun x _ y _ _ _ ha hb _ ↦ hT.map_convex_le ha hb x y⟩

/-- An operator `T : E → F` is sublinear if and only if it is convex on `Set.univ` and positively
homogeneous. -/
theorem isSublinearOperator_iff_convexOn_and_posHom [PosSMulMono ℝ F] {T : E → F} :
    IsSublinearOperator T ↔
      ConvexOn ℝ (Set.univ : Set E) T ∧ ∀ (α : ℝ), 0 ≤ α → ∀ x : E, T (α • x) = α • T x := by
  refine ⟨fun hT ↦ ⟨hT.convexOn, hT.2⟩, fun ⟨hconv, hhom⟩ ↦ ⟨fun x y ↦ ?_, hhom⟩⟩
  have hhalf : (0 : ℝ) ≤ 2⁻¹ := by norm_num
  have h1 : T ((2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • y) ≤ (2⁻¹ : ℝ) • T x + (2⁻¹ : ℝ) • T y :=
    hconv.2 (mem_univ x) (mem_univ y) hhalf hhalf (by norm_num)
  have h2 : T (x + y) = (2 : ℝ) • T ((2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • y) := by
    rw [← hhom 2 (by norm_num), smul_add, smul_smul, smul_smul]
    norm_num
  calc
    T (x + y) = (2 : ℝ) • T ((2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • y) := h2
    _ ≤ (2 : ℝ) • ((2⁻¹ : ℝ) • T x + (2⁻¹ : ℝ) • T y) :=
      smul_le_smul_of_nonneg_left h1 (by norm_num)
    _ = T x + T y := by
      rw [smul_add, smul_smul, smul_smul]
      norm_num

end SublinearConvex

section SublinearClosure

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
  [Preorder F] [IsOrderedAddMonoid F]

/-- Finite subadditivity: a sublinear operator satisfies `T (∑ i ∈ s, x i) ≤ ∑ i ∈ s, T (x i)`. -/
theorem IsSublinearOperator.sum_le {ι : Type*} {T : E → F} (hT : IsSublinearOperator T)
    (s : Finset ι) (x : ι → E) : T (∑ i ∈ s, x i) ≤ ∑ i ∈ s, T (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hT.map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hT.map_add_le (x a) (∑ i ∈ s, x i)).trans (add_le_add_right ih (T (x a)))

/-- The pointwise sum of two sublinear operators is sublinear. -/
theorem IsSublinearOperator.add {T₁ T₂ : E → F} (hT₁ : IsSublinearOperator T₁)
    (hT₂ : IsSublinearOperator T₂) : IsSublinearOperator (T₁ + T₂) :=
  ⟨fun x y ↦ by
    simp only [Pi.add_apply]
    calc
      T₁ (x + y) + T₂ (x + y) ≤ (T₁ x + T₁ y) + (T₂ x + T₂ y) :=
        add_le_add (hT₁.map_add_le x y) (hT₂.map_add_le x y)
      _ = (T₁ x + T₂ x) + (T₁ y + T₂ y) := add_add_add_comm _ _ _ _,
    fun α hα x ↦ by
      simp only [Pi.add_apply, hT₁.map_smul_of_nonneg hα x, hT₂.map_smul_of_nonneg hα x,
        smul_add]⟩

/-- A finite pointwise sum of sublinear operators is sublinear. -/
theorem IsSublinearOperator.finset_sum {ι : Type*} (s : Finset ι) {T : ι → E → F}
    (hT : ∀ i ∈ s, IsSublinearOperator (T i)) :
    IsSublinearOperator (fun x ↦ ∑ i ∈ s, T i x) := by
  refine ⟨fun x y ↦ ?_, fun α hα x ↦ ?_⟩
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi ↦ (hT i hi).map_add_le x y
  · rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ (hT i hi).map_smul_of_nonneg hα x

/-- The Cesàro mean `x ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, T k x` of a sequence of sublinear
operators is sublinear. -/
theorem IsSublinearOperator.cesaroMean [PosSMulMono ℝ F] {T : ℕ → E → F}
    (hT : ∀ k : ℕ, IsSublinearOperator (T k)) (n : ℕ) :
    IsSublinearOperator (fun x ↦ ((n : ℝ)⁻¹) • ∑ k ∈ Finset.range n, T k x) :=
  (IsSublinearOperator.finset_sum (Finset.range n) fun k _ ↦ hT k).smul_of_nonneg
    (inv_nonneg.mpr (Nat.cast_nonneg n))

end SublinearClosure

section TranslatableAndWeaklyNonlinear

/-- An operator `T : E → F` is *translatable* along `u : E` if
`T (x + α • u) = T x + α • T u` for all `x : E` and `0 ≤ α`. -/
def IsTranslatable {E F : Type*} [Add E] [SMul ℝ E] [Add F] [SMul ℝ F] (u : E) (T : E → F) :
    Prop :=
  ∀ (x : E) (α : ℝ), 0 ≤ α → T (x + α • u) = T x + α • T u

/-- Definitional equality for `IsTranslatable`. -/
theorem isTranslatable_def {E F : Type*} [Add E] [SMul ℝ E] [Add F] [SMul ℝ F] (u : E)
    (T : E → F) :
    IsTranslatable u T = ∀ (x : E) (α : ℝ), 0 ≤ α → T (x + α • u) = T x + α • T u :=
  rfl

/-- Unfolding equivalence for `IsTranslatable`. -/
@[simp, grind =]
theorem isTranslatable_iff {E F : Type*} [Add E] [SMul ℝ E] [Add F] [SMul ℝ F] {u : E}
    {T : E → F} :
    IsTranslatable u T ↔ ∀ (x : E) (α : ℝ), 0 ≤ α → T (x + α • u) = T x + α • T u :=
  Iff.rfl

/-- An operator `T : E → F` is *weakly nonlinear* (with respect to `u : E`) if it is both
sublinear and translatable along `u`. -/
def IsWeaklyNonlinear {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    [Preorder F] (u : E) (T : E → F) : Prop :=
  IsSublinearOperator T ∧ IsTranslatable u T

/-- Definitional equality for `IsWeaklyNonlinear`. -/
theorem isWeaklyNonlinear_def {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F]
    [Module ℝ F] [Preorder F] (u : E) (T : E → F) :
    IsWeaklyNonlinear u T = (IsSublinearOperator T ∧ IsTranslatable u T) :=
  rfl

/-- Unfolding equivalence for `IsWeaklyNonlinear`. -/
@[simp, grind =]
theorem isWeaklyNonlinear_iff {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F]
    [Module ℝ F] [Preorder F] {u : E} {T : E → F} :
    IsWeaklyNonlinear u T ↔ IsSublinearOperator T ∧ IsTranslatable u T :=
  Iff.rfl

/-- An operator `T : E → F` is *unital* (with respect to units `u : E` and `v : F`) if
`T u = v`. -/
def IsUnitalOperator {E F : Type*} (u : E) (v : F) (T : E → F) : Prop :=
  T u = v

/-- Definitional equality for `IsUnitalOperator`. -/
theorem isUnitalOperator_def {E F : Type*} (u : E) (v : F) (T : E → F) :
    IsUnitalOperator u v T = (T u = v) :=
  rfl

/-- Unfolding equivalence for `IsUnitalOperator`. -/
@[simp, grind =]
theorem isUnitalOperator_iff {E F : Type*} {u : E} {v : F} {T : E → F} :
    IsUnitalOperator u v T ↔ T u = v :=
  Iff.rfl

section WeaklyNonlinearClosure

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- The pointwise sum of two translatable operators along `u` is translatable along `u`. -/
theorem IsTranslatable.add {u : E} {T₁ T₂ : E → F} (hT₁ : IsTranslatable u T₁)
    (hT₂ : IsTranslatable u T₂) : IsTranslatable u (T₁ + T₂) := fun x α hα ↦ by
  simp only [Pi.add_apply, hT₁ x α hα, hT₂ x α hα, smul_add]
  exact add_add_add_comm _ _ _ _

/-- A scalar multiple of a translatable operator along `u` is translatable along `u`. -/
theorem IsTranslatable.smul {u : E} {T : E → F} (hT : IsTranslatable u T) (c : ℝ) :
    IsTranslatable u (c • T) := fun x α hα ↦ by
  simp only [Pi.smul_apply, hT x α hα, smul_add, smul_comm c α]

/-- A finite pointwise sum of translatable operators along `u` is translatable along `u`. -/
theorem IsTranslatable.finset_sum {ι : Type*} (s : Finset ι) {u : E} {T : ι → E → F}
    (hT : ∀ i ∈ s, IsTranslatable u (T i)) :
    IsTranslatable u (fun x ↦ ∑ i ∈ s, T i x) := fun x α hα ↦ by
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi ↦ hT i hi x α hα

/-- The pointwise sum of two weakly nonlinear operators is weakly nonlinear. -/
theorem IsWeaklyNonlinear.add [Preorder F] [IsOrderedAddMonoid F] {u : E} {T₁ T₂ : E → F}
    (hT₁ : IsWeaklyNonlinear u T₁) (hT₂ : IsWeaklyNonlinear u T₂) :
    IsWeaklyNonlinear u (T₁ + T₂) :=
  ⟨hT₁.1.add hT₂.1, hT₁.2.add hT₂.2⟩

/-- A nonnegative scalar multiple of a weakly nonlinear operator is weakly nonlinear. -/
theorem IsWeaklyNonlinear.smul_of_nonneg [Preorder F] [PosSMulMono ℝ F]
    {u : E} {T : E → F} (hT : IsWeaklyNonlinear u T) {c : ℝ} (hc : 0 ≤ c) :
    IsWeaklyNonlinear u (c • T) :=
  ⟨hT.1.smul_of_nonneg hc, hT.2.smul c⟩

/-- A finite pointwise sum of weakly nonlinear operators is weakly nonlinear. -/
theorem IsWeaklyNonlinear.finset_sum [Preorder F] [IsOrderedAddMonoid F] {ι : Type*}
    (s : Finset ι) {u : E} {T : ι → E → F} (hT : ∀ i ∈ s, IsWeaklyNonlinear u (T i)) :
    IsWeaklyNonlinear u (fun x ↦ ∑ i ∈ s, T i x) :=
  ⟨IsSublinearOperator.finset_sum s fun i hi ↦ (hT i hi).1,
    IsTranslatable.finset_sum s fun i hi ↦ (hT i hi).2⟩

/-- The Cesàro mean of a sequence of weakly nonlinear operators is weakly nonlinear. -/
theorem IsWeaklyNonlinear.cesaroMean [Preorder F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F]
    {u : E} {T : ℕ → E → F} (hT : ∀ k : ℕ, IsWeaklyNonlinear u (T k)) (n : ℕ) :
    IsWeaklyNonlinear u (fun x ↦ ((n : ℝ)⁻¹) • ∑ k ∈ Finset.range n, T k x) :=
  (IsWeaklyNonlinear.finset_sum (Finset.range n) fun k _ ↦ hT k).smul_of_nonneg
    (inv_nonneg.mpr (Nat.cast_nonneg n))

end WeaklyNonlinearClosure

end TranslatableAndWeaklyNonlinear

section Comonotone

/-- Two real-valued functions `f, g : X → ℝ` are *comonotone* if
`0 ≤ (f s - f t) * (g s - g t)` for all `s, t : X`. -/
def IsComonotone {X : Type*} (f g : X → ℝ) : Prop :=
  ∀ s t : X, 0 ≤ (f s - f t) * (g s - g t)

/-- Definitional equality for `IsComonotone`. -/
theorem isComonotone_def {X : Type*} (f g : X → ℝ) :
    IsComonotone f g = ∀ s t : X, 0 ≤ (f s - f t) * (g s - g t) :=
  rfl

/-- Unfolding equivalence for `IsComonotone`. -/
@[simp, grind =]
theorem isComonotone_iff {X : Type*} {f g : X → ℝ} :
    IsComonotone f g ↔ ∀ s t : X, 0 ≤ (f s - f t) * (g s - g t) :=
  Iff.rfl

/-- Every function `f : X → ℝ` is comonotone with every constant function. -/
theorem isComonotone_const_right {X : Type*} (f : X → ℝ) (c : ℝ) :
    IsComonotone f (fun _ ↦ c) := fun _ _ ↦ by
  simp

/-- Every constant function is comonotone with every function `g : X → ℝ`. -/
theorem isComonotone_const_left {X : Type*} (c : ℝ) (g : X → ℝ) :
    IsComonotone (fun _ ↦ c) g := fun _ _ ↦ by
  simp

/-- An operator `T : (X → ℝ) → F` is *comonotone additive* if `T (f + g) = T f + T g` whenever
`f` and `g` are comonotone. -/
def IsComonotoneAdditive {X F : Type*} [Add F] (T : (X → ℝ) → F) : Prop :=
  ∀ f g : X → ℝ, IsComonotone f g → T (f + g) = T f + T g

/-- Definitional equality for `IsComonotoneAdditive`. -/
theorem isComonotoneAdditive_def {X F : Type*} [Add F] (T : (X → ℝ) → F) :
    IsComonotoneAdditive T = ∀ f g : X → ℝ, IsComonotone f g → T (f + g) = T f + T g :=
  rfl

/-- Unfolding equivalence for `IsComonotoneAdditive`. -/
@[simp, grind =]
theorem isComonotoneAdditive_iff {X F : Type*} [Add F] {T : (X → ℝ) → F} :
    IsComonotoneAdditive T ↔ ∀ f g : X → ℝ, IsComonotone f g → T (f + g) = T f + T g :=
  Iff.rfl

/-- Every comonotone-additive sublinear operator `T : (X → ℝ) → F` is translatable along the
constant-`1` function `fun _ ↦ 1`. -/
theorem IsComonotoneAdditive.isTranslatable_one {X F : Type*} [AddCommMonoid F] [Module ℝ F]
    [Preorder F] {T : (X → ℝ) → F} (hca : IsComonotoneAdditive T)
    (hsub : IsSublinearOperator T) : IsTranslatable (fun _ : X ↦ (1 : ℝ)) T := by
  intro f α hα
  have hconst : α • (fun _ : X ↦ (1 : ℝ)) = fun _ : X ↦ α := by
    ext _; simp
  have hcom : IsComonotone f (α • (fun _ : X ↦ (1 : ℝ))) := by
    rw [hconst]
    exact isComonotone_const_right f α
  rw [hca f _ hcom, hsub.map_smul_of_nonneg hα]

end Comonotone

/-! ### 2. Order-Lipschitz Inequality on Vector Lattices -/

section OrderLipschitz

variable {E F : Type*}
  [AddCommGroup E] [Module ℝ E] [Lattice E] [IsOrderedAddMonoid E]
  [AddCommGroup F] [Module ℝ F] [Lattice F] [IsOrderedAddMonoid F]

/-- Every monotone sublinear operator `T : E → F` between vector lattices satisfies the
order-Lipschitz inequality `|T x - T y| ≤ T |x - y|` for all `x, y : E`. -/
theorem IsSublinearOperator.abs_sub_le_of_monotone {T : E → F} (hT : IsSublinearOperator T)
    (hmono : Monotone T) (x y : E) : |T x - T y| ≤ T |x - y| := by
  have hstep : ∀ a b : E, T a - T b ≤ T |a - b| := fun a b ↦ by
    have hle : a ≤ b + |a - b| := by
      have h1 : a - b ≤ |a - b| := le_abs_self (a - b)
      simpa only [add_comm] using sub_le_iff_le_add.mp h1
    have hTa : T a ≤ T b + T |a - b| := (hmono hle).trans (hT.map_add_le b |a - b|)
    exact sub_le_iff_le_add'.mpr hTa
  refine sup_le (hstep x y) ?_
  rw [neg_sub, abs_sub_comm]
  exact hstep y x

/-- In particular, every monotone sublinear operator `T : E → F` between vector lattices satisfies
`|T x| ≤ T |x|` for all `x : E`. -/
theorem IsSublinearOperator.abs_apply_le_of_monotone {T : E → F} (hT : IsSublinearOperator T)
    (hmono : Monotone T) (x : E) : |T x| ≤ T |x| := by
  simpa only [hT.map_zero, sub_zero] using hT.abs_sub_le_of_monotone hmono x 0

end OrderLipschitz

/-! ### 3. Operator Norm for Sublinear Operators -/

section OpNorm

variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

/-- The operator norm of an operator `T : E → F`, defined as the infimum of all nonnegative
constants `c` such that `‖T x‖ ≤ c * ‖x‖` for all `x : E`. -/
noncomputable def sublinearOpNorm (T : E → F) : ℝ :=
  sInf {c : ℝ | 0 ≤ c ∧ ∀ x : E, ‖T x‖ ≤ c * ‖x‖}

/-- Definitional equality for `sublinearOpNorm`. -/
theorem sublinearOpNorm_def (T : E → F) :
    sublinearOpNorm T = sInf {c : ℝ | 0 ≤ c ∧ ∀ x : E, ‖T x‖ ≤ c * ‖x‖} :=
  rfl

/-- `sublinearOpNorm T` is always nonnegative. -/
theorem sublinearOpNorm_nonneg (T : E → F) : 0 ≤ sublinearOpNorm T :=
  Real.sInf_nonneg fun _ hc ↦ hc.1

/-- If `T` satisfies `‖T x‖ ≤ C * ‖x‖` for all `x` with `0 ≤ C`, then `sublinearOpNorm T ≤ C`. -/
theorem sublinearOpNorm_le_of_bound {T : E → F} {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ x : E, ‖T x‖ ≤ C * ‖x‖) : sublinearOpNorm T ≤ C :=
  csInf_le ⟨0, fun _ hc ↦ hc.1⟩ ⟨hC, hT⟩

/-- If every nonnegative global linear growth constant `c` of `T` satisfies `r ≤ c` and at least
one such constant exists, then `r ≤ sublinearOpNorm T`. -/
theorem le_sublinearOpNorm {T : E → F} {r : ℝ}
    (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖T x‖ ≤ C * ‖x‖)
    (hr : ∀ c : ℝ, 0 ≤ c → (∀ x : E, ‖T x‖ ≤ c * ‖x‖) → r ≤ c) :
    r ≤ sublinearOpNorm T :=
  le_csInf hbdd fun c ⟨hc0, hc⟩ ↦ hr c hc0 hc

/-- A bounded operator achieves its operator norm: `‖T x‖ ≤ sublinearOpNorm T * ‖x‖` for all
`x : E`. -/
theorem norm_apply_le_sublinearOpNorm_mul {T : E → F}
    (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖T x‖ ≤ C * ‖x‖) (x : E) :
    ‖T x‖ ≤ sublinearOpNorm T * ‖x‖ := by
  have hclosed : IsClosed {c : ℝ | 0 ≤ c ∧ ∀ y : E, ‖T y‖ ≤ c * ‖y‖} := by
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact isClosed_Ici.inter <| isClosed_iInter fun y ↦
      isClosed_le continuous_const (continuous_id.mul continuous_const)
  exact (hclosed.isLeast_csInf hbdd ⟨0, fun _ hc ↦ hc.1⟩).1.2 x

/-- For a bounded operator `T` and `0 ≤ C`, `sublinearOpNorm T ≤ C` iff `∀ x, ‖T x‖ ≤ C * ‖x‖`. -/
theorem sublinearOpNorm_le_iff {T : E → F}
    (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖T x‖ ≤ C * ‖x‖) {C : ℝ} (hC : 0 ≤ C) :
    sublinearOpNorm T ≤ C ↔ ∀ x : E, ‖T x‖ ≤ C * ‖x‖ :=
  ⟨fun hle x ↦ (norm_apply_le_sublinearOpNorm_mul hbdd x).trans
    (mul_le_mul_of_nonneg_right hle (norm_nonneg x)), sublinearOpNorm_le_of_bound hC⟩

end OpNorm

section OpNormClosedBall

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Preorder F]

/-- For a bounded sublinear operator `T : E → F`, `sublinearOpNorm T` equals the supremum of
`‖T x‖` over the closed unit ball `Metric.closedBall 0 1`. -/
theorem sublinearOpNorm_eq_sSup_closedBall {T : E → F} (hT : IsSublinearOperator T)
    (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖T x‖ ≤ C * ‖x‖) :
    sublinearOpNorm T = sSup ((fun x : E ↦ ‖T x‖) '' Metric.closedBall (0 : E) 1) := by
  have hne : ((fun x : E ↦ ‖T x‖) '' Metric.closedBall (0 : E) 1).Nonempty :=
    ⟨‖T 0‖, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩
  have hba : BddAbove ((fun x : E ↦ ‖T x‖) '' Metric.closedBall (0 : E) 1) := by
    refine ⟨sublinearOpNorm T, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact (norm_apply_le_sublinearOpNorm_mul hbdd x).trans
      (mul_le_of_le_one_right (sublinearOpNorm_nonneg T) hx)
  refine le_antisymm ?_ (csSup_le hne ?_)
  · refine sublinearOpNorm_le_of_bound (Real.sSup_nonneg ?_) fun x ↦ ?_
    · rintro _ ⟨y, _, rfl⟩; exact norm_nonneg (T y)
    · by_cases hx : ‖x‖ = 0
      · rw [hx, mul_zero, norm_eq_zero.mp hx, hT.map_zero, norm_zero]
      · have hxpos : 0 < ‖x‖ := (norm_nonneg x).lt_of_ne' hx
        let u : E := ‖x‖⁻¹ • x
        have hu : u ∈ Metric.closedBall (0 : E) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right]
          dsimp [u]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos), inv_mul_cancel₀ hx]
        have hle : ‖T u‖ ≤ sSup ((fun y : E ↦ ‖T y‖) '' Metric.closedBall (0 : E) 1) :=
          le_csSup hba ⟨u, hu, rfl⟩
        dsimp [u] at hle
        rw [hT.map_smul_of_nonneg (inv_nonneg.mpr hxpos.le) x, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hxpos), inv_mul_le_iff₀ hxpos, mul_comm] at hle
        exact hle
  · rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact (norm_apply_le_sublinearOpNorm_mul hbdd x).trans
      (mul_le_of_le_one_right (sublinearOpNorm_nonneg T) hx)

end OpNormClosedBall

/-! ### 4. Boundedness and `2‖T‖`-Lipschitz Continuity of Continuous Sublinear Operators -/

section ContinuousSublinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Preorder F]

/-- A sublinear operator `T : E → F` that is continuous at `0` satisfies a global linear growth
bound `‖T x‖ ≤ C * ‖x‖`. -/
theorem IsSublinearOperator.exists_norm_apply_le_of_continuousAt_zero {T : E → F}
    (hT : IsSublinearOperator T) (hcont : ContinuousAt T 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖T x‖ ≤ C * ‖x‖ := by
  have hmem : T ⁻¹' Metric.closedBall (0 : F) 1 ∈ 𝓝 (0 : E) := by
    have h0 : Metric.closedBall (0 : F) 1 ∈ 𝓝 (T 0) := by
      rw [hT.map_zero]
      exact Metric.closedBall_mem_nhds (0 : F) zero_lt_one
    exact hcont.preimage_mem_nhds h0
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨2 / δ, by positivity, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ = 0
  · rw [hx, mul_zero, norm_eq_zero.mp hx, hT.map_zero, norm_zero]
  · have hxpos : 0 < ‖x‖ := (norm_nonneg x).lt_of_ne' hx
    let α : ℝ := δ / (2 * ‖x‖)
    have hαpos : 0 < α := by positivity
    have hball : α • x ∈ Metric.ball (0 : E) δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hαpos]
      dsimp [α]
      have hcalc : δ / (2 * ‖x‖) * ‖x‖ = δ / 2 := by field_simp [hx]
      rw [hcalc]
      linarith
    have hle1 : ‖T (α • x)‖ ≤ 1 := by
      simpa only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] using hδ hball
    rw [hT.map_smul_of_nonneg hαpos.le x, norm_smul, Real.norm_eq_abs, abs_of_pos hαpos] at hle1
    have hmul : α * ‖T x‖ ≤ α * (2 / δ * ‖x‖) := by
      refine hle1.trans ?_
      dsimp [α]
      have heq : δ / (2 * ‖x‖) * (2 / δ * ‖x‖) = 1 := by field_simp [hx, hδpos.ne']
      linarith
    exact le_of_mul_le_mul_left hmul hαpos

/-- Every continuous sublinear operator `T : E → F` is globally bounded:
`∃ C ≥ 0, ∀ x, ‖T x‖ ≤ C * ‖x‖`. -/
theorem IsSublinearOperator.exists_norm_apply_le_of_continuous {T : E → F}
    (hT : IsSublinearOperator T) (hcont : Continuous T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖T x‖ ≤ C * ‖x‖ :=
  hT.exists_norm_apply_le_of_continuousAt_zero hcont.continuousAt

end ContinuousSublinear

section ContinuousSublinearLipschitz

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [HasSolidNorm F]

/-- Every continuous sublinear operator `T : E → F` into a normed Riesz space satisfies
`‖T f - T g‖ ≤ 2 * sublinearOpNorm T * ‖f - g‖` for all `f, g : E`. -/
theorem IsSublinearOperator.norm_sub_le_two_mul_opNorm {T : E → F}
    (hT : IsSublinearOperator T) (hcont : Continuous T) (f g : E) :
    ‖T f - T g‖ ≤ 2 * sublinearOpNorm T * ‖f - g‖ := by
  have hbdd := hT.exists_norm_apply_le_of_continuous hcont
  have h1 : T f - T g ≤ |T (f - g)| + |T (g - f)| := by
    have hfg : T f ≤ T g + T (f - g) := by
      simpa only [add_sub_cancel] using hT.map_add_le g (f - g)
    have hsub : T f - T g ≤ T (f - g) := sub_le_iff_le_add'.mpr hfg
    exact hsub.trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
  have h2 : -(T f - T g) ≤ |T (f - g)| + |T (g - f)| := by
    rw [neg_sub]
    have hgf : T g ≤ T f + T (g - f) := by
      simpa only [add_sub_cancel] using hT.map_add_le f (g - f)
    have hsub : T g - T f ≤ T (g - f) := sub_le_iff_le_add'.mpr hgf
    exact hsub.trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
  have habs : |T f - T g| ≤ |T (f - g)| + |T (g - f)| := sup_le h1 h2
  have hsolid : ‖T f - T g‖ ≤ ‖|T (f - g)| + |T (g - f)|‖ :=
    HasSolidNorm.solid
      (habs.trans_eq (abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))).symm)
  calc
    ‖T f - T g‖ ≤ ‖|T (f - g)| + |T (g - f)|‖ := hsolid
    _ ≤ ‖|T (f - g)|‖ + ‖|T (g - f)|‖ := norm_add_le _ _
    _ = ‖T (f - g)‖ + ‖T (g - f)‖ := by rw [norm_abs_eq_norm, norm_abs_eq_norm]
    _ ≤ sublinearOpNorm T * ‖f - g‖ + sublinearOpNorm T * ‖g - f‖ :=
      add_le_add (norm_apply_le_sublinearOpNorm_mul hbdd _)
        (norm_apply_le_sublinearOpNorm_mul hbdd _)
    _ = 2 * sublinearOpNorm T * ‖f - g‖ := by rw [norm_sub_rev]; ring

/-- Every continuous sublinear operator `T : E → F` into a normed Riesz space is Lipschitz
continuous with constant `2 * sublinearOpNorm T`. -/
theorem IsSublinearOperator.lipschitzWith_two_mul_opNorm {T : E → F}
    (hT : IsSublinearOperator T) (hcont : Continuous T) :
    LipschitzWith ⟨2 * sublinearOpNorm T, mul_nonneg zero_le_two (sublinearOpNorm_nonneg T)⟩ T :=
  LipschitzWith.of_dist_le_mul fun f g ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact hT.norm_sub_le_two_mul_opNorm hcont f g

end ContinuousSublinearLipschitz

/-! ### 5. Nonlinear Krein Automatic Continuity Theorem -/

section NonlinearKrein

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
  [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [HasSolidNorm F]

/-- **Nonlinear Krein automatic boundedness**: every monotone sublinear operator from a Banach
lattice `E` into a normed Riesz space `F` satisfies `‖T x‖ ≤ C * ‖x‖` for some `C ≥ 0`. -/
theorem IsSublinearOperator.exists_norm_apply_le_of_monotone {T : E → F}
    (hT : IsSublinearOperator T) (hmono : Monotone T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖T x‖ ≤ C * ‖x‖ := by
  suffices hball : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, 0 ≤ x → ‖x‖ ≤ 1 → ‖T x‖ ≤ C by
    obtain ⟨C, hC0, hC⟩ := hball
    refine ⟨C, hC0, fun x ↦ ?_⟩
    by_cases hx : ‖x‖ = 0
    · rw [hx, mul_zero, norm_eq_zero.mp hx, hT.map_zero, norm_zero]
    · have hxpos : 0 < ‖x‖ := (norm_nonneg x).lt_of_ne' hx
      have hunorm : ‖‖x‖⁻¹ • |x|‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos), norm_abs_eq_norm,
          inv_mul_cancel₀ hx]
      have hbound := hC _ (smul_nonneg (inv_nonneg.mpr hxpos.le) (abs_nonneg x)) hunorm
      rw [hT.map_smul_of_nonneg (inv_nonneg.mpr hxpos.le) |x|, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hxpos), inv_mul_le_iff₀ hxpos, mul_comm] at hbound
      have habs := hT.abs_apply_le_of_monotone hmono x
      have hTpos : 0 ≤ T |x| := hT.map_nonneg_of_monotone hmono (abs_nonneg x)
      exact (HasSolidNorm.solid (habs.trans_eq (abs_of_nonneg hTpos).symm)).trans hbound
  by_contra! h_unb
  choose x hx0 hxnorm hxT using fun n : ℕ ↦
    h_unb (((n : ℝ) + 1) * (2 : ℝ) ^ n) (by positivity)
  let term : ℕ → E := fun n ↦ ((2 : ℝ)⁻¹) ^ n • x n
  have hinv_nonneg : ∀ n : ℕ, 0 ≤ ((2 : ℝ)⁻¹) ^ n := fun n ↦ pow_nonneg (by norm_num) n
  have hterm_nonneg : ∀ n : ℕ, 0 ≤ term n := fun n ↦ smul_nonneg (hinv_nonneg n) (hx0 n)
  have hsummable : Summable term := by
    refine Summable.of_norm_bounded summable_geometric_two fun n ↦ ?_
    dsimp [term]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hinv_nonneg n)]
    simpa only [one_div] using mul_le_of_le_one_right (hinv_nonneg n) (hxnorm n)
  let s : E := ∑' n, term n
  have hle_s : ∀ n : ℕ, term n ≤ s := fun n ↦ by
    have hlim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + n + 1), term k - term n)
        atTop (𝓝 (s - term n)) :=
      (hsummable.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat (n + 1))).sub tendsto_const_nhds
    have hnonneg_mem : ∀ N : ℕ,
        ∑ k ∈ Finset.range (N + n + 1), term k - term n ∈ {z : E | 0 ≤ z} := fun N ↦ by
      change 0 ≤ _
      have hmem : n ∈ Finset.range (N + n + 1) := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ hmem, add_sub_cancel_left]
      exact Finset.sum_nonneg fun k _ ↦ hterm_nonneg k
    exact sub_nonneg.mp (isClosed_nonneg.mem_of_tendsto hlim (Eventually.of_forall hnonneg_mem))
  obtain ⟨N, hN⟩ := exists_nat_gt ‖T s‖
  have hle_Ts : ‖T (term N)‖ ≤ ‖T s‖ :=
    norm_le_norm_of_nonneg_of_le
      (hT.map_nonneg_of_monotone hmono (hterm_nonneg N)) (hmono (hle_s N))
  have hgt : (N : ℝ) + 1 < ‖T (term N)‖ := by
    dsimp [term]
    rw [hT.map_smul_of_nonneg (hinv_nonneg N) (x N), norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (hinv_nonneg N), inv_pow]
    exact (lt_inv_mul_iff₀' (by positivity)).mpr (hxT N)
  linarith

/-- **Nonlinear Krein Lipschitz inequality**: every monotone sublinear operator from a Banach
lattice `E` into a normed Riesz space `F` satisfies `‖T f - T g‖ ≤ sublinearOpNorm T * ‖f - g‖`
for all `f, g : E`. -/
theorem IsSublinearOperator.norm_sub_le_opNorm_mul_of_monotone {T : E → F}
    (hT : IsSublinearOperator T) (hmono : Monotone T) (f g : E) :
    ‖T f - T g‖ ≤ sublinearOpNorm T * ‖f - g‖ := by
  have hbdd := hT.exists_norm_apply_le_of_monotone hmono
  have habs := hT.abs_sub_le_of_monotone hmono f g
  have hnonneg : 0 ≤ T |f - g| := hT.map_nonneg_of_monotone hmono (abs_nonneg (f - g))
  calc
    ‖T f - T g‖ ≤ ‖T |f - g|‖ := HasSolidNorm.solid (habs.trans_eq (abs_of_nonneg hnonneg).symm)
    _ ≤ sublinearOpNorm T * ‖|f - g|‖ := norm_apply_le_sublinearOpNorm_mul hbdd |f - g|
    _ = sublinearOpNorm T * ‖f - g‖ := by rw [norm_abs_eq_norm]

/-- Every monotone sublinear operator from a Banach lattice `E` into a normed Riesz space `F` is
`sublinearOpNorm T`-Lipschitz continuous. -/
theorem IsSublinearOperator.lipschitzWith_of_monotone {T : E → F}
    (hT : IsSublinearOperator T) (hmono : Monotone T) :
    LipschitzWith ⟨sublinearOpNorm T, sublinearOpNorm_nonneg T⟩ T :=
  LipschitzWith.of_dist_le_mul fun f g ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact hT.norm_sub_le_opNorm_mul_of_monotone hmono f g

/-- **Nonlinear Krein automatic continuity**: every monotone sublinear operator from a Banach
lattice `E` into a normed Riesz space `F` is continuous. -/
theorem IsSublinearOperator.continuous_of_monotone {T : E → F}
    (hT : IsSublinearOperator T) (hmono : Monotone T) : Continuous T :=
  (hT.lipschitzWith_of_monotone hmono).continuous

end NonlinearKrein

section ExactLipschitzConstant

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F] [Preorder F]

/-- Every nonnegative Lipschitz constant `K` for a sublinear operator `T : E → F` dominates
`sublinearOpNorm T` (in particular, `sublinearOpNorm T` is the exact optimal Lipschitz constant
in the nonlinear Krein theorem). -/
theorem IsSublinearOperator.opNorm_le_of_lipschitz {T : E → F} (hT : IsSublinearOperator T)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ f g : E, ‖T f - T g‖ ≤ K * ‖f - g‖) :
    sublinearOpNorm T ≤ K :=
  sublinearOpNorm_le_of_bound hK0 fun x ↦ by
    simpa only [hT.map_zero, sub_zero] using hK x 0

/-- On a nontrivial normed space `E`, any real constant `K` satisfying
`‖T f - T g‖ ≤ K * ‖f - g‖` for all `f, g : E` is automatically nonnegative and dominates
`sublinearOpNorm T`. -/
theorem IsSublinearOperator.opNorm_le_of_lipschitz_of_nontrivial
    {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [Nontrivial E']
    [SeminormedAddCommGroup F'] [NormedSpace ℝ F'] [Preorder F']
    {T : E' → F'} (hT : IsSublinearOperator T)
    {K : ℝ} (hK : ∀ f g : E', ‖T f - T g‖ ≤ K * ‖f - g‖) : sublinearOpNorm T ≤ K := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E')
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h0 : 0 ≤ K * ‖x‖ :=
    (norm_nonneg (T x - T 0)).trans (by simpa only [sub_zero] using hK x 0)
  exact hT.opNorm_le_of_lipschitz (nonneg_of_mul_nonneg_left h0 hxpos) hK

end ExactLipschitzConstant

/-! ### 6. Crandall–Tartar Equivalence on `α →ᵇ ℝ` -/

section CrandallTartar

variable {α : Type*} [TopologicalSpace α]

/-- **Crandall–Tartar equivalence**: a translatable unital operator
`T : (α →ᵇ ℝ) → (α →ᵇ ℝ)` is monotone if and only if it is `1`-Lipschitz continuous. -/
theorem monotone_iff_lipschitzWith_one_of_isTranslatable_of_unital
    {T : (α →ᵇ ℝ) → (α →ᵇ ℝ)} (htrans : IsTranslatable (1 : α →ᵇ ℝ) T)
    (hunital : IsUnitalOperator (1 : α →ᵇ ℝ) (1 : α →ᵇ ℝ) T) :
    Monotone T ↔ LipschitzWith 1 T := by
  have hshift : ∀ (f : α →ᵇ ℝ) (c : ℝ), 0 ≤ c → T (f + c • (1 : α →ᵇ ℝ)) = T f + c • 1 :=
    fun f c hc ↦ by rw [htrans f c hc, hunital]
  have hadd_smul_one : ∀ (f : α →ᵇ ℝ) (c : ℝ) (x : α), (f + c • (1 : α →ᵇ ℝ)) x = f x + c :=
    fun f c x ↦ by
      simp only [add_apply, smul_apply, one_apply, smul_eq_mul, mul_one]
  constructor
  · intro hmono
    refine LipschitzWith.of_dist_le_mul fun f g ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    refine (BoundedContinuousFunction.norm_le (norm_nonneg (f - g))).mpr fun x ↦ ?_
    have hfg : f ≤ g + ‖f - g‖ • (1 : α →ᵇ ℝ) := fun y ↦ by
      change f y ≤ (g + ‖f - g‖ • (1 : α →ᵇ ℝ)) y
      rw [hadd_smul_one]
      have hy : f y - g y ≤ ‖f - g‖ := BoundedContinuousFunction.apply_le_norm (f - g) y
      linarith
    have hgf : g ≤ f + ‖f - g‖ • (1 : α →ᵇ ℝ) := fun y ↦ by
      change g y ≤ (f + ‖f - g‖ • (1 : α →ᵇ ℝ)) y
      rw [hadd_smul_one]
      have hy : -(‖f - g‖) ≤ f y - g y := BoundedContinuousFunction.neg_norm_le_apply (f - g) y
      linarith
    have h1 : T f x - T g x ≤ ‖f - g‖ := by
      have hle : T f x ≤ T (g + ‖f - g‖ • (1 : α →ᵇ ℝ)) x := hmono hfg x
      rw [hshift g ‖f - g‖ (norm_nonneg _), hadd_smul_one] at hle
      linarith
    have h2 : -(‖f - g‖) ≤ T f x - T g x := by
      have hle : T g x ≤ T (f + ‖f - g‖ • (1 : α →ᵇ ℝ)) x := hmono hgf x
      rw [hshift f ‖f - g‖ (norm_nonneg _), hadd_smul_one] at hle
      linarith
    rw [sub_apply, Real.norm_eq_abs]
    exact abs_le.mpr ⟨h2, h1⟩
  · intro hlip f g hfg x
    change T f x ≤ T g x
    set M : ℝ := ‖g - f‖
    have hM : 0 ≤ M := norm_nonneg (g - f)
    have hdist : ‖T (f + M • (1 : α →ᵇ ℝ)) - T g‖ ≤ M := by
      have h1 := hlip.dist_le_mul (f + M • (1 : α →ᵇ ℝ)) g
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at h1
      refine h1.trans ((BoundedContinuousFunction.norm_le hM).mpr fun y ↦ ?_)
      have h0 : 0 ≤ g y - f y := sub_nonneg.mpr (hfg y)
      have hle : g y - f y ≤ M := BoundedContinuousFunction.apply_le_norm (g - f) y
      rw [sub_apply, hadd_smul_one, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hx : (T (f + M • (1 : α →ᵇ ℝ)) - T g) x ≤ M :=
      (BoundedContinuousFunction.apply_le_norm _ x).trans hdist
    rw [hshift f M hM, sub_apply, hadd_smul_one] at hx
    linarith

end CrandallTartar

/-! ### 7. Concrete Positive and Negative Separating Examples -/

section Examples

/-- The coordinate-maximum functional `f ↦ max (f 0) (f 1)` on `Fin 2 → ℝ` is weakly nonlinear
along `fun _ ↦ 1`. -/
theorem isWeaklyNonlinear_max_fin2 :
    IsWeaklyNonlinear (fun _ : Fin 2 ↦ (1 : ℝ)) (fun f : Fin 2 → ℝ ↦ max (f 0) (f 1)) := by
  refine ⟨⟨fun f g ↦ ?_, fun α hα f ↦ ?_⟩, fun f α hα ↦ ?_⟩
  · simp only [Pi.add_apply]
    exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
      (add_le_add (le_max_right _ _) (le_max_right _ _))
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact (mul_max_of_nonneg (f 0) (f 1) hα).symm
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, max_self]
    exact max_add_add_right (f 0) (f 1) α

/-- The coordinate-maximum functional `f ↦ max (f 0) (f 1)` on `Fin 2 → ℝ` is monotone. -/
theorem monotone_max_fin2 : Monotone (fun f : Fin 2 → ℝ ↦ max (f 0) (f 1)) :=
  fun _ _ hfg ↦ max_le_max (hfg 0) (hfg 1)

/-- The absolute value `x ↦ |x|` on `ℝ` is a sublinear operator. -/
theorem isSublinearOperator_abs_real : IsSublinearOperator (fun x : ℝ ↦ |x|) :=
  ⟨abs_add_le, fun α hα x ↦ by simp only [smul_eq_mul, abs_mul, abs_of_nonneg hα]⟩

/-- The absolute value `x ↦ |x|` on `ℝ` is not monotone. -/
theorem not_monotone_abs_real : ¬ Monotone (fun x : ℝ ↦ |x|) := by
  intro hmono
  have h : |(-1 : ℝ)| ≤ |(0 : ℝ)| := hmono (by norm_num)
  norm_num at h

/-- The positive part `x ↦ max x 0` on `ℝ` is a sublinear operator. -/
theorem isSublinearOperator_posPart_real : IsSublinearOperator (fun x : ℝ ↦ max x 0) :=
  ⟨fun x y ↦ max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
      (add_nonneg (le_max_right _ _) (le_max_right _ _)),
    fun α hα x ↦ by
      simp only [smul_eq_mul]
      rw [mul_max_of_nonneg x 0 hα, mul_zero]⟩

/-- The positive part `x ↦ max x 0` on `ℝ` is monotone. -/
theorem monotone_posPart_real : Monotone (fun x : ℝ ↦ max x 0) :=
  fun _ _ hxy ↦ max_le_max hxy le_rfl

/-- The positive part `x ↦ max x 0` on `ℝ` is not translatable along `1`. -/
theorem not_isTranslatable_posPart_real :
    ¬ IsTranslatable (1 : ℝ) (fun x : ℝ ↦ max x 0) := by
  intro htrans
  have h := htrans (-1 : ℝ) 1 zero_le_one
  norm_num at h

end Examples

end BanachLattice

end
