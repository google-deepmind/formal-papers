/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import TauCeti.Analysis.Convex.Recession.Basic

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Closedness Regarding a Set and Barrier-Recession Polarity

This module develops closedness regarding a set and barrier-recession duality on general
topological spaces and locally convex real topological vector spaces, proved under standard Lean
axioms:

1. **Closedness regarding a set (`Set.IsClosedRegarding`)**: following Boț (*Conjugate Duality in
   Convex Optimization*, Springer, 2010), a subset $U \subseteq Z$ is closed regarding $V
   \subseteq Z$ when $\overline{U} \cap V = U \cap V$. We establish pointwise and singleton
   characterizations, monotonicity in the reference set, invariance under homeomorphisms,
   translations, and negation in topological additive groups, a product-ray singleton reduction
   for $M \times [0, +\infty)$, and concrete `[Nontrivial]` non-closed witnesses on $\mathbb{R}$.
2. **Barrier cones and polar-recession duality**: over a bilinear pairing $B: E \to F \to
   \mathbb{R}$, we define the barrier cone $\mathrm{barr}_B(S):= \{y \in F \mid \sigma_{B, S}(y)
   \neq +\infty\}$ (`VariationalAnalysis.barrierCone`), prove that it is a convex cone containing
   $0$, and over `(WeakDual.pairing ℝ E).flip` prove the polar-recession identity of
   Correa, Hantoute, and López (*Fundamentals of Convex Analysis and Optimization*, Springer, 2023)
   identifying the recession cone of any nonempty closed convex set $D \subseteq E$ with the
   nonpositive polar of $\mathrm{barr}(D)$.

## Main declarations

- `Set.IsClosedRegarding`, `Set.isClosedRegarding_iff_subset`, `Set.isClosedRegarding_iff`,
  `Set.isClosedRegarding_singleton_iff`, `Homeomorph.isClosedRegarding_image_iff`,
  `Set.isClosedRegarding_add_left_iff`, `Set.isClosedRegarding_prod_Ici_singleton_zero_iff`.
- `VariationalAnalysis.barrierCone`, `VariationalAnalysis.barrierCone_def`,
  `VariationalAnalysis.mem_barrierCone_iff`, `VariationalAnalysis.convex_barrierCone`.
- `VariationalAnalysis.mem_recessionCone_iff_forall_barrierCone`,
  `VariationalAnalysis.iSup_barrierCone_eq_charIndicator_recessionCone`.

Anchored to Following R. I. Boț, *Conjugate Duality in Convex
Optimization*, Lecture Notes in Economics and Mathematical Systems 637, Springer, 2010; and
R. Correa, A. Hantoute, and M. A. López, *Fundamentals of Convex Analysis and Optimization: A
Supremum Function Approach*, Springer, 2023:

- `Set.IsClosedRegarding`, `Set.isClosedRegarding_def`.
- `Set.isClosedRegarding_iff_subset`,
  `Set.isClosedRegarding_iff`, `Set.isClosedRegarding_singleton_iff`,
  `Set.isClosedRegarding_singleton_iff_or`, `Set.isClosedRegarding_iff_forall_singleton`,
  `Set.isClosed_iff_isClosedRegarding_univ`, `Set.isClosedRegarding_univ_iff`,
  `IsClosed.isClosedRegarding`, `Set.isClosedRegarding_empty_right`,
  `Set.isClosedRegarding_empty_left`, `Set.isClosedRegarding_self`,
  `Set.IsClosedRegarding.mono_right`, `Homeomorph.isClosedRegarding_image_iff`,
  `Homeomorph.isClosedRegarding_preimage_iff`, `Set.isClosedRegarding_add_left_iff`,
  `Set.isClosedRegarding_neg_singleton_add_zero_iff`, `Set.isClosedRegarding_neg_iff`,
  `Set.isClosedRegarding_prod_Ici_singleton_zero_iff`,
  `VariationalAnalysis.not_isClosed_Ioo_zero_one`,
  `VariationalAnalysis.isClosedRegarding_Ioo_zero_one_singleton_two`,
  `VariationalAnalysis.not_isClosedRegarding_Ioo_zero_one_singleton_one`,
  `VariationalAnalysis.exists_nontrivial_isClosedRegarding_not_isClosed`,
  `VariationalAnalysis.exists_nontrivial_not_isClosedRegarding`.
- `VariationalAnalysis.barrierCone`, `VariationalAnalysis.barrierCone_def`,
  `VariationalAnalysis.mem_barrierCone_iff`,
  `VariationalAnalysis.supportFun_ne_bot_of_nonempty`,
  `VariationalAnalysis.zero_mem_barrierCone`, `VariationalAnalysis.add_mem_barrierCone`,
  `VariationalAnalysis.smul_mem_barrierCone`, `VariationalAnalysis.convex_barrierCone`.
- `VariationalAnalysis.mem_recessionCone_iff_forall_barrierCone`,
  `VariationalAnalysis.iSup_barrierCone_eq_charIndicator_recessionCone`.

## References

* Nguyen Dinh, Miguel A. Goberna, Michel Volle, *Primal and Dual Characterizations for Farkas
  type Lemmas in Terms of Closedness Criteria*, arXiv:2503.04226 (2025) (source licensed under
  CC BY 4.0).
-/

public section

open scoped Pointwise

/-! ### Closedness regarding a set -/

namespace Set

section Topological

variable {Z : Type*} [TopologicalSpace Z]

/-- A subset $U \subseteq Z$ is *closed regarding* $V \subseteq Z$ if $\overline{U} \cap V =
U \cap V$, i.e., every closure point of $U$ lying in $V$ already belongs to $U$. -/
def IsClosedRegarding (U V : Set Z) : Prop :=
  closure U ∩ V = U ∩ V

/-- Definitional unfolding of `Set.IsClosedRegarding`. -/
theorem isClosedRegarding_def (U V : Set Z) :
    U.IsClosedRegarding V = (closure U ∩ V = U ∩ V) := by rfl

/-- Subset characterization of closedness regarding a set: $U$ is closed regarding $V$ if and only
if $\overline{U} \cap V \subseteq U$. -/
theorem isClosedRegarding_iff_subset {U V : Set Z} :
    U.IsClosedRegarding V ↔ closure U ∩ V ⊆ U := by
  rw [isClosedRegarding_def]
  exact ⟨fun h ↦ h ▸ inter_subset_left, fun h ↦
    Subset.antisymm (subset_inter h inter_subset_right)
      (inter_subset_inter_left V subset_closure)⟩

/-- Pointwise characterization of closedness regarding a set: $U$ is closed regarding $V$ if and
only if every $z \in V \cap \overline{U}$ belongs to $U$. -/
theorem isClosedRegarding_iff {U V : Set Z} :
    U.IsClosedRegarding V ↔ ∀ z ∈ V, z ∈ closure U → z ∈ U := by
  rw [isClosedRegarding_iff_subset]
  exact ⟨fun h z hzV hzcl ↦ h ⟨hzcl, hzV⟩, fun h z ⟨hzcl, hzV⟩ ↦ h z hzV hzcl⟩

/-- Singleton characterization of closedness regarding $\{z\}$: $z \in \overline{U} \implies
z \in U$. -/
theorem isClosedRegarding_singleton_iff {U : Set Z} {z : Z} :
    U.IsClosedRegarding {z} ↔ (z ∈ closure U → z ∈ U) := by
  simp [isClosedRegarding_iff]

/-- Disjunctive singleton characterization: $U$ is closed regarding $\{z\}$ if and only if either
$z \in U$ or $z \notin \overline{U}$. -/
theorem isClosedRegarding_singleton_iff_or {U : Set Z} {z : Z} :
    U.IsClosedRegarding {z} ↔ z ∈ U ∨ z ∉ closure U := by
  rw [isClosedRegarding_singleton_iff, imp_iff_not_or, or_comm]

/-- Closedness regarding $V$ is equivalent to closedness regarding $\{z\}$ for every $z \in V$. -/
theorem isClosedRegarding_iff_forall_singleton {U V : Set Z} :
    U.IsClosedRegarding V ↔ ∀ z ∈ V, U.IsClosedRegarding {z} := by
  simp_rw [isClosedRegarding_singleton_iff, isClosedRegarding_iff]

/-- Global closedness of $U$ is equivalent to closedness of $U$ regarding the whole space. -/
theorem isClosed_iff_isClosedRegarding_univ {U : Set Z} :
    IsClosed U ↔ U.IsClosedRegarding Set.univ := by
  rw [isClosedRegarding_iff_subset, inter_univ, closure_subset_iff_isClosed]

/-- Closedness regarding `Set.univ` reduces to `IsClosed`. -/
@[simp] theorem isClosedRegarding_univ_iff {U : Set Z} :
    U.IsClosedRegarding Set.univ ↔ IsClosed U :=
  isClosed_iff_isClosedRegarding_univ.symm

/-- Every subset is closed regarding the empty set. -/
@[simp] theorem isClosedRegarding_empty_right (U : Set Z) : U.IsClosedRegarding ∅ := by
  simp [isClosedRegarding_def]

/-- The empty set is closed regarding every subset. -/
@[simp] theorem isClosedRegarding_empty_left (V : Set Z) : (∅ : Set Z).IsClosedRegarding V := by
  simp [isClosedRegarding_def]

/-- Every subset is closed regarding itself. -/
@[simp] theorem isClosedRegarding_self (U : Set Z) : U.IsClosedRegarding U := by
  rw [isClosedRegarding_iff_subset]
  exact inter_subset_right

/-- Monotonicity of closedness regarding a set in the second argument: if $U$ is closed regarding
$V$ and $W \subseteq V$, then $U$ is closed regarding $W$. -/
theorem IsClosedRegarding.mono_right {U V W : Set Z} (h : U.IsClosedRegarding V) (hWV : W ⊆ V) :
    U.IsClosedRegarding W :=
  isClosedRegarding_iff.mpr fun z hzW hzcl ↦ isClosedRegarding_iff.mp h z (hWV hzW) hzcl

/-- Product-ray singleton reduction: $M \times [0, +\infty)$ is closed regarding $\{(z, 0)\}$ in
$Z \times \mathbb{R}$ if and only if $M$ is closed regarding $\{z\}$ in $Z$. -/
theorem isClosedRegarding_prod_Ici_singleton_zero_iff {M : Set Z} {z : Z} :
    (M ×ˢ Set.Ici (0 : ℝ)).IsClosedRegarding {(z, (0 : ℝ))} ↔ M.IsClosedRegarding {z} := by
  rw [isClosedRegarding_singleton_iff, isClosedRegarding_singleton_iff, closure_prod_eq,
    isClosed_Ici.closure_eq, mem_prod, mem_prod]
  simp

end Topological

end Set

namespace IsClosed

/-- Any closed subset $U \subseteq Z$ is closed regarding every subset $V \subseteq Z$. -/
theorem isClosedRegarding {Z : Type*} [TopologicalSpace Z] {U : Set Z} (hU : IsClosed U)
    (V : Set Z) : U.IsClosedRegarding V := by
  rw [Set.isClosedRegarding_def, hU.closure_eq]

end IsClosed

namespace Homeomorph

/-- Homeomorphisms preserve and reflect closedness regarding a set under direct images. -/
theorem isClosedRegarding_image_iff {Z Z' : Type*} [TopologicalSpace Z] [TopologicalSpace Z']
    (e : Z ≃ₜ Z') {U V : Set Z} :
    (e '' U).IsClosedRegarding (e '' V) ↔ U.IsClosedRegarding V := by
  rw [Set.isClosedRegarding_def, Set.isClosedRegarding_def, ← e.image_closure,
    ← Set.image_inter e.injective, ← Set.image_inter e.injective,
    e.injective.image_injective.eq_iff]

/-- Homeomorphisms preserve and reflect closedness regarding a set under preimages. -/
theorem isClosedRegarding_preimage_iff {Z Z' : Type*} [TopologicalSpace Z] [TopologicalSpace Z']
    (e : Z ≃ₜ Z') {U V : Set Z'} :
    (e ⁻¹' U).IsClosedRegarding (e ⁻¹' V) ↔ U.IsClosedRegarding V := by
  rw [← e.image_symm]
  exact e.symm.isClosedRegarding_image_iff

end Homeomorph

namespace Set

section TopologicalAddGroup

variable {Z : Type*} [AddGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]

/-- Left-translation invariance of closedness regarding a set in a topological additive group. -/
theorem isClosedRegarding_add_left_iff {a : Z} {U V : Set Z} :
    (({a} : Set Z) + U).IsClosedRegarding (({a} : Set Z) + V) ↔ U.IsClosedRegarding V := by
  simpa [singleton_add] using (Homeomorph.addLeft a).isClosedRegarding_image_iff (U := U) (V := V)

/-- Shifting $U$ by $-a$ reduces closedness regarding $\{a\}$ to closedness regarding $\{0\}$. -/
theorem isClosedRegarding_neg_singleton_add_zero_iff {a : Z} {U : Set Z} :
    (({-a} : Set Z) + U).IsClosedRegarding {0} ↔ U.IsClosedRegarding {a} := by
  have h := (Homeomorph.addLeft (-a)).isClosedRegarding_image_iff (U := U) (V := {a})
  simpa [singleton_add] using h

/-- Pointwise negation invariance of closedness regarding a set in a topological additive group. -/
theorem isClosedRegarding_neg_iff {U V : Set Z} :
    (-U).IsClosedRegarding (-V) ↔ U.IsClosedRegarding V := by
  simpa [image_neg_eq_neg] using (Homeomorph.neg Z).isClosedRegarding_image_iff (U := U) (V := V)

end TopologicalAddGroup

end Set

/-! ### Barrier cone and polar-recession duality -/

namespace VariationalAnalysis

section BarrierCone

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
  (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)

/-- The *barrier cone* $\mathrm{barr}_B(S) := \{y \in F \mid \sigma_{B, S}(y) \neq +\infty\}$ of a
subset $S \subseteq E$ with respect to the bilinear pairing $B$, consisting of all dual elements on
which the support function of $S$ is bounded above. -/
def barrierCone (S : Set E) : Set F :=
  {y : F | supportFun B S y ≠ ⊤}

/-- Definitional unfolding of `VariationalAnalysis.barrierCone`. -/
theorem barrierCone_def (S : Set E) :
    barrierCone B S = {y : F | supportFun B S y ≠ ⊤} := by rfl

@[simp, grind =] theorem mem_barrierCone_iff {S : Set E} {y : F} :
    y ∈ barrierCone B S ↔ supportFun B S y ≠ ⊤ := by rfl

/-- For any nonempty subset $S \subseteq E$, the support function $\sigma_{B, S}$ never takes the
value $-\infty$. -/
theorem supportFun_ne_bot_of_nonempty {S : Set E} (hS : S.Nonempty) (y : F) :
    supportFun B S y ≠ ⊥ := by
  obtain ⟨x₀, hx₀⟩ := hS
  exact ne_of_gt ((EReal.bot_lt_coe (B x₀ y)).trans_le (le_supportFun B hx₀ y))

/-- The origin always belongs to the barrier cone $\mathrm{barr}_B(S)$. -/
theorem zero_mem_barrierCone (S : Set E) : (0 : F) ∈ barrierCone B S := by
  rw [mem_barrierCone_iff]
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · rw [supportFun_zero_right B hS]
    exact EReal.coe_ne_top 0

/-- The barrier cone $\mathrm{barr}_B(S)$ is closed under addition. -/
theorem add_mem_barrierCone {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {S : Set E} {y₁ y₂ : F}
    (hy₁ : y₁ ∈ barrierCone B S) (hy₂ : y₂ ∈ barrierCone B S) :
    y₁ + y₂ ∈ barrierCone B S := by
  rw [mem_barrierCone_iff] at hy₁ hy₂ ⊢
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · have hb₁ : supportFun B S y₁ ≠ ⊥ := supportFun_ne_bot_of_nonempty B hS y₁
    have hb₂ : supportFun B S y₂ ≠ ⊥ := supportFun_ne_bot_of_nonempty B hS y₂
    have hle : supportFun B S (y₁ + y₂) ≤
        (((supportFun B S y₁).toReal + (supportFun B S y₂).toReal : ℝ) : EReal) := by
      rw [supportFun_le_iff]
      intro x hx
      have hx₁ : (B x y₁ : EReal) ≤ ((supportFun B S y₁).toReal : EReal) := by
        simpa [EReal.coe_toReal hy₁ hb₁] using le_supportFun B hx y₁
      have hx₂ : (B x y₂ : EReal) ≤ ((supportFun B S y₂).toReal : EReal) := by
        simpa [EReal.coe_toReal hy₂ hb₂] using le_supportFun B hx y₂
      rw [map_add, EReal.coe_add]
      exact add_le_add hx₁ hx₂
    exact ne_of_lt (hle.trans_lt (EReal.coe_lt_top _))

/-- The barrier cone $\mathrm{barr}_B(S)$ is closed under nonnegative scalar multiplication. -/
theorem smul_mem_barrierCone {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {S : Set E} {c : ℝ} {y : F}
    (hc : 0 ≤ c) (hy : y ∈ barrierCone B S) :
    c • y ∈ barrierCone B S := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simpa using zero_mem_barrierCone B S
  · rw [mem_barrierCone_iff] at hy ⊢
    rw [supportFun_smul_pos B hc_pos S y]
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp [EReal.coe_mul_bot_of_pos hc_pos]
    · have hb : supportFun B S y ≠ ⊥ := supportFun_ne_bot_of_nonempty B hS y
      rw [← EReal.coe_toReal hy hb, ← EReal.coe_mul]
      exact EReal.coe_ne_top _

/-- The barrier cone $\mathrm{barr}_B(S)$ is a convex subset of $F$. -/
theorem convex_barrierCone (S : Set E) : Convex ℝ (barrierCone B S) :=
  fun _ hx _ hy _ _ ha hb _ ↦
    add_mem_barrierCone (smul_mem_barrierCone ha hx) (smul_mem_barrierCone hb hy)

end BarrierCone

section PolarRecession

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
  [Module ℝ E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- **Barrier-recession polarity (Correa–Hantoute–López).** For any nonempty closed convex subset
$D \subseteq E$ of a locally convex real topological vector space, a vector $z \in E$ belongs to
the recession cone $0^+ D$ if and only if $y(z) \le 0$ for every weak$^\star$ functional $y$ in the
barrier cone of $D$. -/
theorem mem_recessionCone_iff_forall_barrierCone {D : Set E}
    (hDne : D.Nonempty) (hDconv : Convex ℝ D) (hDcl : IsClosed D) {z : E} :
    z ∈ Set.recessionCone ℝ D ↔
      ∀ y ∈ barrierCone (WeakDual.pairing ℝ E).flip D, y z ≤ 0 := by
  constructor
  · intro hz y hy
    rcases hDne with ⟨w₀, hw₀⟩
    rw [mem_barrierCone_iff] at hy
    have hbot : supportFun (WeakDual.pairing ℝ E).flip D y ≠ ⊥ :=
      supportFun_ne_bot_of_nonempty (WeakDual.pairing ℝ E).flip ⟨w₀, hw₀⟩ y
    set M : ℝ := (supportFun (WeakDual.pairing ℝ E).flip D y).toReal
    have hM_eq : supportFun (WeakDual.pairing ℝ E).flip D y = (M : EReal) :=
      (EReal.coe_toReal hy hbot).symm
    by_contra hyz_not
    have hyz : 0 < y z := lt_of_not_ge hyz_not
    set t : ℝ := max 0 ((M - y w₀) / y z + 1)
    have ht0 : 0 ≤ t := le_max_left _ _
    have hmem : w₀ + t • z ∈ D := Set.mem_recessionCone.mp hz w₀ hw₀ t ht0
    have hbd : ((y (w₀ + t • z) : ℝ) : EReal) ≤ (M : EReal) := by
      simpa [hM_eq, LinearMap.flip_apply, WeakDual.pairing_apply_apply] using
        le_supportFun (WeakDual.pairing ℝ E).flip hmem y
    have hbd_real : y w₀ + t * y z ≤ M := by
      simpa [map_add, map_smul, smul_eq_mul] using EReal.coe_le_coe_iff.mp hbd
    have ht_ge : (M - y w₀) / y z + 1 ≤ t := le_max_right _ _
    have hmul : ((M - y w₀) / y z + 1) * y z ≤ t * y z :=
      mul_le_mul_of_nonneg_right ht_ge hyz.le
    have hcalc : M - y w₀ + y z ≤ t * y z := by
      rwa [add_mul, one_mul, div_mul_cancel₀ _ hyz.ne'] at hmul
    linarith
  · intro hpol
    by_contra hz_not
    rw [Set.mem_recessionCone] at hz_not
    push Not at hz_not
    obtain ⟨w₀, hw₀, t₀, ht₀, hw_not⟩ := hz_not
    have ht₀_pos : 0 < t₀ := by
      rcases eq_or_lt_of_le ht₀ with rfl | hpos
      · simp [hw₀] at hw_not
      · exact hpos
    obtain ⟨ℓ, u, hD_lt, hu_lt⟩ := geometric_hahn_banach_closed_point hDconv hDcl hw_not
    let y : WeakDual ℝ E := StrongDual.toWeakDual ℓ
    have hy_barr : y ∈ barrierCone (WeakDual.pairing ℝ E).flip D := by
      rw [mem_barrierCone_iff]
      have hle : supportFun (WeakDual.pairing ℝ E).flip D y ≤ (u : EReal) := by
        rw [supportFun_le_iff]
        intro d hd
        rw [LinearMap.flip_apply, WeakDual.pairing_apply_apply]
        exact EReal.coe_le_coe_iff.mpr (hD_lt d hd).le
      exact ne_of_lt (hle.trans_lt (EReal.coe_lt_top u))
    have hw₀_lt : ℓ w₀ < u := hD_lt w₀ hw₀
    have hlin : ℓ (w₀ + t₀ • z) = ℓ w₀ + t₀ * ℓ z := by simp
    have hpos_prod : 0 < t₀ * ℓ z := by linarith
    have hpos_z : 0 < ℓ z := (mul_pos_iff_of_pos_left ht₀_pos).mp hpos_prod
    have hy_le : y z ≤ 0 := hpol y hy_barr
    exact not_lt_of_ge hy_le hpos_z

/-- The support function of the barrier cone $\mathrm{barr}(D)$ at $z \in E$ equals the
characteristic indicator $\delta_{0^+ D}(z)$ of the recession cone of a nonempty closed convex set
$D \subseteq E$. -/
theorem iSup_barrierCone_eq_charIndicator_recessionCone {D : Set E}
    (hDne : D.Nonempty) (hDconv : Convex ℝ D) (hDcl : IsClosed D) (z : E) :
    (⨆ y ∈ barrierCone (WeakDual.pairing ℝ E).flip D, ((y z : ℝ) : EReal)) =
      charIndicator (Set.recessionCone ℝ D : Set E) z := by
  by_cases hz : z ∈ (Set.recessionCone ℝ D : Set E)
  · rw [charIndicator_of_mem hz]
    have hz' : z ∈ Set.recessionCone ℝ D := hz
    refine le_antisymm (iSup₂_le fun y hy ↦ EReal.coe_nonpos.mpr
      ((mem_recessionCone_iff_forall_barrierCone hDne hDconv hDcl).mp hz' y hy)) ?_
    have h0 : (0 : WeakDual ℝ E) ∈ barrierCone (WeakDual.pairing ℝ E).flip D :=
      zero_mem_barrierCone (WeakDual.pairing ℝ E).flip D
    have hle : (((0 : WeakDual ℝ E) z : ℝ) : EReal) ≤
        ⨆ y ∈ barrierCone (WeakDual.pairing ℝ E).flip D, ((y z : ℝ) : EReal) :=
      le_biSup (fun y : WeakDual ℝ E ↦ ((y z : ℝ) : EReal)) h0
    have h0z : ((0 : WeakDual ℝ E) z : ℝ) = 0 := rfl
    simpa [h0z] using hle
  · rw [charIndicator_of_notMem hz]
    have hz' : z ∉ Set.recessionCone ℝ D := hz
    rw [mem_recessionCone_iff_forall_barrierCone hDne hDconv hDcl] at hz'
    push Not at hz'
    obtain ⟨y₀, hy₀, hy₀_pos⟩ := hz'
    rw [EReal.eq_top_iff_forall_lt]
    intro r
    let k : ℝ := max 0 ((r + 1) / y₀ z)
    have hk0 : 0 ≤ k := le_max_left _ _
    have hky₀ : k • y₀ ∈ barrierCone (WeakDual.pairing ℝ E).flip D :=
      smul_mem_barrierCone hk0 hy₀
    have hk_ge : (r + 1) / y₀ z ≤ k := le_max_right _ _
    have hmul : ((r + 1) / y₀ z) * y₀ z ≤ k * y₀ z :=
      mul_le_mul_of_nonneg_right hk_ge hy₀_pos.le
    have hr_lt : r < (k • y₀) z := by
      rw [div_mul_cancel₀ _ hy₀_pos.ne'] at hmul
      have hsmul : (k • y₀) z = k * y₀ z := rfl
      linarith
    exact (EReal.coe_lt_coe_iff.mpr hr_lt).trans_le
      (le_biSup (fun y : WeakDual ℝ E ↦ ((y z : ℝ) : EReal)) hky₀)

end PolarRecession

/-! ### Non-vacuity and concrete separation witnesses -/

section Witnesses

/-- The open unit interval $(0, 1) \subseteq \mathbb{R}$ is not closed in $\mathbb{R}$. -/
theorem not_isClosed_Ioo_zero_one : ¬ IsClosed (Set.Ioo (0 : ℝ) 1) := by
  intro hcl
  have h1 : (1 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨by norm_num, le_rfl⟩
  rw [hcl.closure_eq] at h1
  exact lt_irrefl (1 : ℝ) h1.2

/-- Although $(0, 1) \subseteq \mathbb{R}$ is not closed, it is closed regarding $\{2\}$. -/
theorem isClosedRegarding_Ioo_zero_one_singleton_two :
    (Set.Ioo (0 : ℝ) 1).IsClosedRegarding {(2 : ℝ)} := by
  rw [Set.isClosedRegarding_singleton_iff, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  intro h2
  norm_num at h2

/-- The open interval $(0, 1) \subseteq \mathbb{R}$ fails to be closed regarding its boundary
singleton $\{1\}$. -/
theorem not_isClosedRegarding_Ioo_zero_one_singleton_one :
    ¬ (Set.Ioo (0 : ℝ) 1).IsClosedRegarding {(1 : ℝ)} := by
  rw [Set.isClosedRegarding_singleton_iff, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  intro h
  have h1 : (1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := h ⟨by norm_num, le_rfl⟩
  exact lt_irrefl (1 : ℝ) h1.2

/-- Non-vacuity witness: on the nontrivial space $\mathbb{R}$, there exist a non-closed set $U$ and
a nonempty set $V$ such that $U$ is closed regarding $V$. -/
theorem exists_nontrivial_isClosedRegarding_not_isClosed :
    ∃ (U V : Set ℝ), Nontrivial ℝ ∧ V.Nonempty ∧ ¬ IsClosed U ∧ U.IsClosedRegarding V :=
  ⟨Set.Ioo 0 1, {2}, inferInstance, Set.singleton_nonempty 2, not_isClosed_Ioo_zero_one,
    isClosedRegarding_Ioo_zero_one_singleton_two⟩

/-- Non-vacuity witness: on the nontrivial space $\mathbb{R}$, closedness regarding a singleton can
fail at boundary points. -/
theorem exists_nontrivial_not_isClosedRegarding :
    ∃ (U : Set ℝ) (z : ℝ), Nontrivial ℝ ∧ U.Nonempty ∧ ¬ U.IsClosedRegarding {z} :=
  ⟨Set.Ioo 0 1, 1, inferInstance, ⟨1 / 2, by norm_num⟩,
    not_isClosedRegarding_Ioo_zero_one_singleton_one⟩

end Witnesses

end VariationalAnalysis
