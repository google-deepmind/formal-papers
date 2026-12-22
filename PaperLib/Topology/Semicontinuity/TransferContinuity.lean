module

public import PaperLib.Topology.FixedPoint.AbstractConvex.Regularity
public import PaperLib.Topology.Semicontinuity.Pseudocontinuity
public import Mathlib.Data.EReal.Basic

import Mathlib.Topology.Instances.Irrational

/-!
# Transfer Continuities, Transfer Closed-Valuedness, and Generalized Weierstrass Theorems

This module develops Tian--Zhou transfer upper, weakly upper, lower, and weakly lower continuous
maps (*J. Math. Econ.* **24** (1995), 281--303), superlevel characterizations via transfer
closed-valued correspondences (`TransferClosedValued`), and bridges to classical semicontinuity
and Morgan--Scalzo pseudo-continuity.

Unlike upper semicontinuity and upper pseudo-continuity, which test $f(z) < f(x)$ on a
neighborhood of $y$ at the same comparison point $x$, transfer upper continuity allows $x$ to be
transferred to another witness $x'$ in the domain, and weak transfer upper continuity relaxes
the neighborhood inequality to $f(z) \le f(x')$. Over nonempty compact sets and linearly ordered
codomains (such as `ℝ`, `WithBot ℝ`, and `EReal`), weak transfer upper continuity characterizes
global maximum attainment, while transfer continuities need not be hereditary on subsets.

## Main declarations

- `Topology.IsTransferUpperContinuousOn`, `Topology.IsTransferUpperContinuous`,
  `Topology.IsTransferWeaklyUpperContinuousOn`, `Topology.IsTransferWeaklyUpperContinuous`,
  `Topology.IsTransferLowerContinuousOn`, `Topology.IsTransferLowerContinuous`,
  `Topology.IsTransferWeaklyLowerContinuousOn`, `Topology.IsTransferWeaklyLowerContinuous`:
  relative and global transfer continuities for `f : X → β` into a preorder `β`, with `_def`,
  `_iff`, `_univ_iff`, `_domRestrict_iff`, order-dual, negation, constant, surjective continuous
  precomposition, and strictly monotone postcomposition APIs.
- `CompactSpace.nonempty_iInter_of_transferClosedValued`,
  `Topology.transferClosedValued_superlevel_iff`,
  `Topology.transferClosedValued_superlevel_domRestrict_iff`,
  `Topology.transferClosedValued_sublevel_iff`: finite-intersection compactness for
  `TransferClosedValued` correspondences and superlevel/sublevel characterizations of transfer
  continuities.
- `IsCompact.exists_isMaxOn_iff_isTransferWeaklyUpperContinuousOn`,
  `Topology.exists_isMaxOn_iff_isTransferWeaklyUpperContinuous`,
  `IsCompact.exists_isMinOn_iff_isTransferWeaklyLowerContinuousOn`,
  `Topology.exists_isMinOn_iff_isTransferWeaklyLowerContinuous`, plus `WithBot ℝ`, `EReal`, and
  `ℝ` specializations: Tian--Zhou generalized Weierstrass extreme value theorem.
- `UpperSemicontinuousOn.isTransferUpperContinuousOn`,
  `UpperSemicontinuous.isTransferUpperContinuous`,
  `IsUpperPseudocontinuousOn.isTransferUpperContinuousOn`,
  `IsUpperPseudocontinuous.isTransferUpperContinuous`,
  `Topology.isTransferUpperContinuous_of_forall_isUpperPseudocontinuousAt`: semicontinuity and
  pseudo-continuity bridges.
- `Topology.dirichletIndicator`, `Topology.isTransferWeaklyUpperContinuousOn_dirichletIndicator`,
  `Topology.not_upperSemicontinuousOn_dirichletIndicator`,
  `Topology.not_isTransferUpperContinuousOn_dirichletIndicator`,
  `Topology.transferNonHereditary`,
  `Topology.isTransferUpperContinuousOn_transferNonHereditary`,
  `Topology.isTransferUpperContinuous_transferNonHereditary`,
  `Topology.not_isTransferWeaklyUpperContinuousOn_transferNonHereditary`,
  `Topology.not_isUpperPseudocontinuous_transferNonHereditary`,
  `Topology.exists_isTransferUpperContinuous_not_isUpperPseudocontinuous`: separating and
  non-hereditariness witnesses.

## References

* Monica Patriche, *On the maximal reduction of games*, arXiv:1303.6991 (2013) (source licensed
  under CC BY 3.0).
-/

@[expose] public section

open Filter Function Set Topology
open PaperLib.Topology
  (TransferClosedValued transferClosedValued_iff transferClosedValued_iff_forall)

namespace Topology

/-! ### 1. Transfer upper and lower continuities -/

section TransferContinuityDefs
variable {X β : Type*} [TopologicalSpace X] [Preorder β]

/-- A map `f : X → β` is **transfer upper continuous on `s`** if whenever `x, y ∈ s` satisfy
`f y < f x`, there exists `x' ∈ s` such that `f z < f x'` eventually holds in `𝓝[s] y`. -/
def IsTransferUpperContinuousOn (f : X → β) (s : Set X) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, f y < f x → ∃ x' ∈ s, ∀ᶠ z in 𝓝[s] y, f z < f x'

/-- A map `f : X → β` is **globally transfer upper continuous** if whenever `f y < f x`, there
exists `x' : X` such that `f z < f x'` holds eventually in `𝓝 y`. -/
def IsTransferUpperContinuous (f : X → β) : Prop :=
  ∀ x y : X, f y < f x → ∃ x' : X, ∀ᶠ z in 𝓝 y, f z < f x'

/-- A map `f : X → β` is **weakly transfer upper continuous on `s`** if whenever `x, y ∈ s`
satisfy `f y < f x`, there exists `x' ∈ s` such that `f z ≤ f x'` eventually holds in `𝓝[s] y`. -/
def IsTransferWeaklyUpperContinuousOn (f : X → β) (s : Set X) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, f y < f x → ∃ x' ∈ s, ∀ᶠ z in 𝓝[s] y, f z ≤ f x'

/-- A map `f : X → β` is **globally weakly transfer upper continuous** if whenever `f y < f x`,
there exists `x' : X` such that `f z ≤ f x'` holds eventually in `𝓝 y`. -/
def IsTransferWeaklyUpperContinuous (f : X → β) : Prop :=
  ∀ x y : X, f y < f x → ∃ x' : X, ∀ᶠ z in 𝓝 y, f z ≤ f x'

/-- A map `f : X → β` is **transfer lower continuous on `s`** if whenever `x, y ∈ s` satisfy
`f x < f y`, there exists `x' ∈ s` such that `f x' < f z` eventually holds in `𝓝[s] y`. -/
def IsTransferLowerContinuousOn (f : X → β) (s : Set X) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, f x < f y → ∃ x' ∈ s, ∀ᶠ z in 𝓝[s] y, f x' < f z

/-- A map `f : X → β` is **globally transfer lower continuous** if whenever `f x < f y`, there
exists `x' : X` such that `f x' < f z` holds eventually in `𝓝 y`. -/
def IsTransferLowerContinuous (f : X → β) : Prop :=
  ∀ x y : X, f x < f y → ∃ x' : X, ∀ᶠ z in 𝓝 y, f x' < f z

/-- A map `f : X → β` is **weakly transfer lower continuous on `s`** if whenever `x, y ∈ s`
satisfy `f x < f y`, there exists `x' ∈ s` such that `f x' ≤ f z` eventually holds in `𝓝[s] y`. -/
def IsTransferWeaklyLowerContinuousOn (f : X → β) (s : Set X) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, f x < f y → ∃ x' ∈ s, ∀ᶠ z in 𝓝[s] y, f x' ≤ f z

/-- A map `f : X → β` is **globally weakly transfer lower continuous** if whenever `f x < f y`,
there exists `x' : X` such that `f x' ≤ f z` holds eventually in `𝓝 y`. -/
def IsTransferWeaklyLowerContinuous (f : X → β) : Prop :=
  ∀ x y : X, f x < f y → ∃ x' : X, ∀ᶠ z in 𝓝 y, f x' ≤ f z

/-- Definitional unfolding of `IsTransferUpperContinuousOn`. -/
theorem isTransferUpperContinuousOn_def (f : X → β) (s : Set X) :
    IsTransferUpperContinuousOn f s =
      (∀ x ∈ s, ∀ y ∈ s, f y < f x → ∃ x' ∈ s, ∀ᶠ z in 𝓝[s] y, f z < f x') := rfl

/-- Definitional unfolding of `IsTransferUpperContinuous`. -/
theorem isTransferUpperContinuous_def (f : X → β) :
    IsTransferUpperContinuous f =
      (∀ x y : X, f y < f x → ∃ x' : X, ∀ᶠ z in 𝓝 y, f z < f x') := rfl

/-- Definitional unfolding of `IsTransferWeaklyUpperContinuousOn`. -/
theorem isTransferWeaklyUpperContinuousOn_def (f : X → β) (s : Set X) :
    IsTransferWeaklyUpperContinuousOn f s =
      (∀ x ∈ s, ∀ y ∈ s, f y < f x → ∃ x' ∈ s, ∀ᶠ z in 𝓝[s] y, f z ≤ f x') := rfl

/-- Definitional unfolding of `IsTransferWeaklyUpperContinuous`. -/
theorem isTransferWeaklyUpperContinuous_def (f : X → β) :
    IsTransferWeaklyUpperContinuous f =
      (∀ x y : X, f y < f x → ∃ x' : X, ∀ᶠ z in 𝓝 y, f z ≤ f x') := rfl

/-- Definitional unfolding of `IsTransferLowerContinuousOn`. -/
theorem isTransferLowerContinuousOn_def (f : X → β) (s : Set X) :
    IsTransferLowerContinuousOn f s =
      (∀ x ∈ s, ∀ y ∈ s, f x < f y → ∃ x' ∈ s, ∀ᶠ z in 𝓝[s] y, f x' < f z) := rfl

/-- Definitional unfolding of `IsTransferLowerContinuous`. -/
theorem isTransferLowerContinuous_def (f : X → β) :
    IsTransferLowerContinuous f =
      (∀ x y : X, f x < f y → ∃ x' : X, ∀ᶠ z in 𝓝 y, f x' < f z) := rfl

/-- Definitional unfolding of `IsTransferWeaklyLowerContinuousOn`. -/
theorem isTransferWeaklyLowerContinuousOn_def (f : X → β) (s : Set X) :
    IsTransferWeaklyLowerContinuousOn f s =
      (∀ x ∈ s, ∀ y ∈ s, f x < f y → ∃ x' ∈ s, ∀ᶠ z in 𝓝[s] y, f x' ≤ f z) := rfl

/-- Definitional unfolding of `IsTransferWeaklyLowerContinuous`. -/
theorem isTransferWeaklyLowerContinuous_def (f : X → β) :
    IsTransferWeaklyLowerContinuous f =
      (∀ x y : X, f x < f y → ∃ x' : X, ∀ᶠ z in 𝓝 y, f x' ≤ f z) := rfl

/-- Relative neighborhood characterization of `IsTransferUpperContinuousOn`. -/
@[simp low, grind =] theorem isTransferUpperContinuousOn_iff {f : X → β} {s : Set X} :
    IsTransferUpperContinuousOn f s ↔
      ∀ x ∈ s, ∀ y ∈ s, f y < f x → ∃ x' ∈ s, ∀ᶠ z in 𝓝[s] y, f z < f x' := Iff.rfl

/-- Global neighborhood characterization of `IsTransferUpperContinuous`. -/
@[simp low, grind =] theorem isTransferUpperContinuous_iff {f : X → β} :
    IsTransferUpperContinuous f ↔
      ∀ x y : X, f y < f x → ∃ x' : X, ∀ᶠ z in 𝓝 y, f z < f x' := Iff.rfl

/-- Relative neighborhood characterization of `IsTransferWeaklyUpperContinuousOn`. -/
@[simp low, grind =] theorem isTransferWeaklyUpperContinuousOn_iff {f : X → β} {s : Set X} :
    IsTransferWeaklyUpperContinuousOn f s ↔
      ∀ x ∈ s, ∀ y ∈ s, f y < f x → ∃ x' ∈ s, ∀ᶠ z in 𝓝[s] y, f z ≤ f x' := Iff.rfl

/-- Global neighborhood characterization of `IsTransferWeaklyUpperContinuous`. -/
@[simp low, grind =] theorem isTransferWeaklyUpperContinuous_iff {f : X → β} :
    IsTransferWeaklyUpperContinuous f ↔
      ∀ x y : X, f y < f x → ∃ x' : X, ∀ᶠ z in 𝓝 y, f z ≤ f x' := Iff.rfl

/-- Relative neighborhood characterization of `IsTransferLowerContinuousOn`. -/
@[simp low, grind =] theorem isTransferLowerContinuousOn_iff {f : X → β} {s : Set X} :
    IsTransferLowerContinuousOn f s ↔
      ∀ x ∈ s, ∀ y ∈ s, f x < f y → ∃ x' ∈ s, ∀ᶠ z in 𝓝[s] y, f x' < f z := Iff.rfl

/-- Global neighborhood characterization of `IsTransferLowerContinuous`. -/
@[simp low, grind =] theorem isTransferLowerContinuous_iff {f : X → β} :
    IsTransferLowerContinuous f ↔
      ∀ x y : X, f x < f y → ∃ x' : X, ∀ᶠ z in 𝓝 y, f x' < f z := Iff.rfl

/-- Relative neighborhood characterization of `IsTransferWeaklyLowerContinuousOn`. -/
@[simp low, grind =] theorem isTransferWeaklyLowerContinuousOn_iff {f : X → β} {s : Set X} :
    IsTransferWeaklyLowerContinuousOn f s ↔
      ∀ x ∈ s, ∀ y ∈ s, f x < f y → ∃ x' ∈ s, ∀ᶠ z in 𝓝[s] y, f x' ≤ f z := Iff.rfl

/-- Global neighborhood characterization of `IsTransferWeaklyLowerContinuous`. -/
@[simp low, grind =] theorem isTransferWeaklyLowerContinuous_iff {f : X → β} :
    IsTransferWeaklyLowerContinuous f ↔
      ∀ x y : X, f x < f y → ∃ x' : X, ∀ᶠ z in 𝓝 y, f x' ≤ f z := Iff.rfl

/-- Order-dual characterization of `IsTransferLowerContinuousOn`. -/
theorem isTransferLowerContinuousOn_iff_toDual {f : X → β} {s : Set X} :
    IsTransferLowerContinuousOn f s ↔ IsTransferUpperContinuousOn (OrderDual.toDual ∘ f) s :=
  Iff.rfl

/-- Order-dual characterization of `IsTransferLowerContinuous`. -/
theorem isTransferLowerContinuous_iff_toDual {f : X → β} :
    IsTransferLowerContinuous f ↔ IsTransferUpperContinuous (OrderDual.toDual ∘ f) := Iff.rfl

/-- Order-dual characterization of `IsTransferWeaklyLowerContinuousOn`. -/
theorem isTransferWeaklyLowerContinuousOn_iff_toDual {f : X → β} {s : Set X} :
    IsTransferWeaklyLowerContinuousOn f s ↔
      IsTransferWeaklyUpperContinuousOn (OrderDual.toDual ∘ f) s := Iff.rfl

/-- Order-dual characterization of `IsTransferWeaklyLowerContinuous`. -/
theorem isTransferWeaklyLowerContinuous_iff_toDual {f : X → β} :
    IsTransferWeaklyLowerContinuous f ↔
      IsTransferWeaklyUpperContinuous (OrderDual.toDual ∘ f) := Iff.rfl

/-- Transfer upper continuity on `s` implies weak transfer upper continuity on `s`. -/
theorem IsTransferUpperContinuousOn.isTransferWeaklyUpperContinuousOn {f : X → β} {s : Set X}
    (hf : IsTransferUpperContinuousOn f s) : IsTransferWeaklyUpperContinuousOn f s :=
  fun x hx y hy hlt ↦
    let ⟨x', hx', hev⟩ := hf x hx y hy hlt
    ⟨x', hx', hev.mono fun _ h ↦ le_of_lt h⟩

/-- Global transfer upper continuity implies global weak transfer upper continuity. -/
theorem IsTransferUpperContinuous.isTransferWeaklyUpperContinuous {f : X → β}
    (hf : IsTransferUpperContinuous f) : IsTransferWeaklyUpperContinuous f :=
  fun x y hlt ↦
    let ⟨x', hev⟩ := hf x y hlt
    ⟨x', hev.mono fun _ h ↦ le_of_lt h⟩

/-- Transfer lower continuity on `s` implies weak transfer lower continuity on `s`. -/
theorem IsTransferLowerContinuousOn.isTransferWeaklyLowerContinuousOn {f : X → β} {s : Set X}
    (hf : IsTransferLowerContinuousOn f s) : IsTransferWeaklyLowerContinuousOn f s :=
  (isTransferLowerContinuousOn_iff_toDual.mp hf).isTransferWeaklyUpperContinuousOn

/-- Global transfer lower continuity implies global weak transfer lower continuity. -/
theorem IsTransferLowerContinuous.isTransferWeaklyLowerContinuous {f : X → β}
    (hf : IsTransferLowerContinuous f) : IsTransferWeaklyLowerContinuous f :=
  (isTransferLowerContinuous_iff_toDual.mp hf).isTransferWeaklyUpperContinuous

/-- Transfer upper continuity on `Set.univ` is equivalent to global transfer upper continuity. -/
@[simp] theorem isTransferUpperContinuousOn_univ_iff {f : X → β} :
    IsTransferUpperContinuousOn f Set.univ ↔ IsTransferUpperContinuous f := by
  simp only [isTransferUpperContinuousOn_iff, isTransferUpperContinuous_iff, mem_univ,
    nhdsWithin_univ, true_and, forall_const]

/-- Weak transfer upper continuity on `Set.univ` is equivalent to global weak transfer upper
continuity. -/
@[simp] theorem isTransferWeaklyUpperContinuousOn_univ_iff {f : X → β} :
    IsTransferWeaklyUpperContinuousOn f Set.univ ↔ IsTransferWeaklyUpperContinuous f := by
  simp only [isTransferWeaklyUpperContinuousOn_iff, isTransferWeaklyUpperContinuous_iff,
    mem_univ, nhdsWithin_univ, true_and, forall_const]

/-- Transfer lower continuity on `Set.univ` is equivalent to global transfer lower continuity. -/
@[simp] theorem isTransferLowerContinuousOn_univ_iff {f : X → β} :
    IsTransferLowerContinuousOn f Set.univ ↔ IsTransferLowerContinuous f := by
  simp only [isTransferLowerContinuousOn_iff_toDual, isTransferLowerContinuous_iff_toDual,
    isTransferUpperContinuousOn_univ_iff]

/-- Weak transfer lower continuity on `Set.univ` is equivalent to global weak transfer lower
continuity. -/
@[simp] theorem isTransferWeaklyLowerContinuousOn_univ_iff {f : X → β} :
    IsTransferWeaklyLowerContinuousOn f Set.univ ↔ IsTransferWeaklyLowerContinuous f := by
  simp only [isTransferWeaklyLowerContinuousOn_iff_toDual,
    isTransferWeaklyLowerContinuous_iff_toDual, isTransferWeaklyUpperContinuousOn_univ_iff]

omit [Preorder β] in
private lemma domRestrict_transfer_aux {f : X → β} {s : Set X} (r₁ r₂ : β → β → Prop) :
    (∀ x y : s, r₁ (s.domRestrict f y) (s.domRestrict f x) →
      ∃ x' : s, ∀ᶠ z in 𝓝 y, r₂ (s.domRestrict f z) (s.domRestrict f x')) ↔
      (∀ x ∈ s, ∀ y ∈ s, r₁ (f y) (f x) → ∃ x' ∈ s, ∀ᶠ z in 𝓝[s] y, r₂ (f z) (f x')) := by
  rw [SetCoe.forall]
  refine forall₂_congr fun x _ ↦ ?_
  rw [SetCoe.forall]
  refine forall₂_congr fun y hy ↦ imp_congr_right fun _ ↦ ?_
  rw [SetCoe.exists]
  refine exists_congr fun x' ↦ ⟨fun ⟨hx', h⟩ ↦ ⟨hx', ?_⟩, fun ⟨hx', h⟩ ↦ ⟨hx', ?_⟩⟩
  · simpa only [nhdsWithin_eq_map_subtypeVal hy, eventually_map, domRestrict_apply] using h
  · simpa only [nhdsWithin_eq_map_subtypeVal hy, eventually_map, domRestrict_apply] using h

/-- Global transfer upper continuity of `s.domRestrict f` on `↥s` is equivalent to
`IsTransferUpperContinuousOn f s`. -/
@[simp] theorem isTransferUpperContinuous_domRestrict_iff {f : X → β} {s : Set X} :
    IsTransferUpperContinuous (s.domRestrict f) ↔ IsTransferUpperContinuousOn f s :=
  domRestrict_transfer_aux (· < ·) (· < ·)

/-- Global weak transfer upper continuity of `s.domRestrict f` on `↥s` is equivalent to
`IsTransferWeaklyUpperContinuousOn f s`. -/
@[simp] theorem isTransferWeaklyUpperContinuous_domRestrict_iff {f : X → β} {s : Set X} :
    IsTransferWeaklyUpperContinuous (s.domRestrict f) ↔
      IsTransferWeaklyUpperContinuousOn f s :=
  domRestrict_transfer_aux (· < ·) (· ≤ ·)

/-- Global transfer lower continuity of `s.domRestrict f` on `↥s` is equivalent to
`IsTransferLowerContinuousOn f s`. -/
@[simp] theorem isTransferLowerContinuous_domRestrict_iff {f : X → β} {s : Set X} :
    IsTransferLowerContinuous (s.domRestrict f) ↔ IsTransferLowerContinuousOn f s :=
  isTransferUpperContinuous_domRestrict_iff (β := βᵒᵈ) (f := OrderDual.toDual ∘ f)

/-- Global weak transfer lower continuity of `s.domRestrict f` on `↥s` is equivalent to
`IsTransferWeaklyLowerContinuousOn f s`. -/
@[simp] theorem isTransferWeaklyLowerContinuous_domRestrict_iff {f : X → β} {s : Set X} :
    IsTransferWeaklyLowerContinuous (s.domRestrict f) ↔
      IsTransferWeaklyLowerContinuousOn f s :=
  isTransferWeaklyUpperContinuous_domRestrict_iff (β := βᵒᵈ) (f := OrderDual.toDual ∘ f)

/-- Every constant map is transfer upper continuous on `s`. -/
theorem isTransferUpperContinuousOn_const {c : β} {s : Set X} :
    IsTransferUpperContinuousOn (fun _ : X ↦ c) s := fun _ _ _ _ h ↦ (lt_irrefl c h).elim

/-- Every constant map is globally transfer upper continuous. -/
theorem isTransferUpperContinuous_const {c : β} :
    IsTransferUpperContinuous (fun _ : X ↦ c) := fun _ _ h ↦ (lt_irrefl c h).elim

/-- Every constant map is weakly transfer upper continuous on `s`. -/
theorem isTransferWeaklyUpperContinuousOn_const {c : β} {s : Set X} :
    IsTransferWeaklyUpperContinuousOn (fun _ : X ↦ c) s :=
  isTransferUpperContinuousOn_const.isTransferWeaklyUpperContinuousOn

/-- Every constant map is globally weakly transfer upper continuous. -/
theorem isTransferWeaklyUpperContinuous_const {c : β} :
    IsTransferWeaklyUpperContinuous (fun _ : X ↦ c) :=
  isTransferUpperContinuous_const.isTransferWeaklyUpperContinuous

/-- Every constant map is transfer lower continuous on `s`. -/
theorem isTransferLowerContinuousOn_const {c : β} {s : Set X} :
    IsTransferLowerContinuousOn (fun _ : X ↦ c) s := fun _ _ _ _ h ↦ (lt_irrefl c h).elim

/-- Every constant map is globally transfer lower continuous. -/
theorem isTransferLowerContinuous_const {c : β} :
    IsTransferLowerContinuous (fun _ : X ↦ c) := fun _ _ h ↦ (lt_irrefl c h).elim

/-- Every constant map is weakly transfer lower continuous on `s`. -/
theorem isTransferWeaklyLowerContinuousOn_const {c : β} {s : Set X} :
    IsTransferWeaklyLowerContinuousOn (fun _ : X ↦ c) s :=
  isTransferLowerContinuousOn_const.isTransferWeaklyLowerContinuousOn

/-- Every constant map is globally weakly transfer lower continuous. -/
theorem isTransferWeaklyLowerContinuous_const {c : β} :
    IsTransferWeaklyLowerContinuous (fun _ : X ↦ c) :=
  isTransferLowerContinuous_const.isTransferWeaklyLowerContinuous

end TransferContinuityDefs

end Topology

section TransferContinuityCalculus
variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

namespace Topology

/-- Negation exchanges transfer upper and transfer lower continuity on `s`. -/
theorem isTransferUpperContinuousOn_neg_iff {f : X → ℝ} {s : Set X} :
    IsTransferUpperContinuousOn (fun z ↦ -f z) s ↔ IsTransferLowerContinuousOn f s := by
  simp only [isTransferUpperContinuousOn_iff, isTransferLowerContinuousOn_iff, neg_lt_neg_iff]

/-- Negation exchanges global transfer upper and transfer lower continuity. -/
theorem isTransferUpperContinuous_neg_iff {f : X → ℝ} :
    IsTransferUpperContinuous (fun z ↦ -f z) ↔ IsTransferLowerContinuous f := by
  simp only [isTransferUpperContinuous_iff, isTransferLowerContinuous_iff, neg_lt_neg_iff]

/-- Negation exchanges weak transfer upper and weak transfer lower continuity on `s`. -/
theorem isTransferWeaklyUpperContinuousOn_neg_iff {f : X → ℝ} {s : Set X} :
    IsTransferWeaklyUpperContinuousOn (fun z ↦ -f z) s ↔
      IsTransferWeaklyLowerContinuousOn f s := by
  simp only [isTransferWeaklyUpperContinuousOn_iff, isTransferWeaklyLowerContinuousOn_iff,
    neg_lt_neg_iff, neg_le_neg_iff]

/-- Negation exchanges global weak transfer upper and weak transfer lower continuity. -/
theorem isTransferWeaklyUpperContinuous_neg_iff {f : X → ℝ} :
    IsTransferWeaklyUpperContinuous (fun z ↦ -f z) ↔ IsTransferWeaklyLowerContinuous f := by
  simp only [isTransferWeaklyUpperContinuous_iff, isTransferWeaklyLowerContinuous_iff,
    neg_lt_neg_iff, neg_le_neg_iff]

/-- Precomposition with a surjective continuous map preserves global transfer upper
continuity. -/
theorem IsTransferUpperContinuous.comp_continuous_of_surjective {β : Type*} [Preorder β]
    {f : X → β} {g : Z → X} (hf : IsTransferUpperContinuous f) (hg : Continuous g)
    (hsurj : Surjective g) : IsTransferUpperContinuous (f ∘ g) := by
  intro z₁ z₂ hlt
  obtain ⟨x', hev⟩ := hf (g z₁) (g z₂) hlt
  obtain ⟨z', rfl⟩ := hsurj x'
  exact ⟨z', hg.continuousAt.eventually hev⟩

/-- Precomposition with a surjective continuous map preserves global weak transfer upper
continuity. -/
theorem IsTransferWeaklyUpperContinuous.comp_continuous_of_surjective {β : Type*} [Preorder β]
    {f : X → β} {g : Z → X} (hf : IsTransferWeaklyUpperContinuous f) (hg : Continuous g)
    (hsurj : Surjective g) : IsTransferWeaklyUpperContinuous (f ∘ g) := by
  intro z₁ z₂ hlt
  obtain ⟨x', hev⟩ := hf (g z₁) (g z₂) hlt
  obtain ⟨z', rfl⟩ := hsurj x'
  exact ⟨z', hg.continuousAt.eventually hev⟩

/-- Postcomposition with a strictly increasing map out of a linear order preserves and reflects
global transfer upper continuity. -/
theorem isTransferUpperContinuous_comp_strictMono_iff {β γ : Type*} [LinearOrder β] [Preorder γ]
    {φ : β → γ} (hφ : StrictMono φ) {f : X → β} :
    IsTransferUpperContinuous (φ ∘ f) ↔ IsTransferUpperContinuous f := by
  simp only [isTransferUpperContinuous_iff, comp_apply, hφ.lt_iff_lt]

/-- Postcomposition with a strictly increasing map out of a linear order preserves and reflects
global weak transfer upper continuity. -/
theorem isTransferWeaklyUpperContinuous_comp_strictMono_iff {β γ : Type*} [LinearOrder β]
    [Preorder γ] {φ : β → γ} (hφ : StrictMono φ) {f : X → β} :
    IsTransferWeaklyUpperContinuous (φ ∘ f) ↔ IsTransferWeaklyUpperContinuous f := by
  simp only [isTransferWeaklyUpperContinuous_iff, comp_apply, hφ.lt_iff_lt, hφ.le_iff_le]
end Topology

namespace StrictMono

/-- Postcomposition with a strictly increasing map preserves global transfer upper continuity. -/
theorem comp_isTransferUpperContinuous {β γ : Type*} [LinearOrder β]
    [Preorder γ] {φ : β → γ} (hφ : StrictMono φ) {f : X → β} (hf : IsTransferUpperContinuous f) :
    IsTransferUpperContinuous (φ ∘ f) :=
  (isTransferUpperContinuous_comp_strictMono_iff hφ).mpr hf

/-- Postcomposition with a strictly increasing map preserves global weak transfer upper
continuity. -/
theorem comp_isTransferWeaklyUpperContinuous {β γ : Type*} [LinearOrder β]
    [Preorder γ] {φ : β → γ} (hφ : StrictMono φ) {f : X → β}
    (hf : IsTransferWeaklyUpperContinuous f) :
    IsTransferWeaklyUpperContinuous (φ ∘ f) :=
  (isTransferWeaklyUpperContinuous_comp_strictMono_iff hφ).mpr hf

end StrictMono

end TransferContinuityCalculus

/-! ### 2. Transfer closed-valued correspondences and superlevel characterizations -/

namespace CompactSpace

/-- On a compact space `Y`, any transfer closed-valued correspondence `F : X → Set Y` whose
closures have the finite intersection property has a nonempty common intersection `⋂ x, F x`. -/
theorem nonempty_iInter_of_transferClosedValued {X Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] {F : X → Set Y}
    (hF : TransferClosedValued F) (hfip : ∀ t : Finset X, (⋂ x ∈ t, closure (F x)).Nonempty) :
    (⋂ x, F x).Nonempty := by
  rw [← transferClosedValued_iff.mp hF]
  by_contra hemp
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subfamily_closed (fun x ↦ closure (F x))
    (fun _ ↦ isClosed_closure) (Set.disjoint_left.mpr fun y _ hy ↦ hemp ⟨y, hy⟩)
  obtain ⟨y, hy⟩ := hfip t
  exact Set.disjoint_left.mp ht (mem_univ y) hy

end CompactSpace

namespace Topology

section TransferSuperlevelClosed
variable {X β : Type*} [TopologicalSpace X] [LinearOrder β]

/-- Into a linear order `β`, a map `f : X → β` is globally transfer upper continuous if and only
if its superlevel correspondence `x ↦ {y : X | f x ≤ f y}` is transfer closed-valued. -/
theorem transferClosedValued_superlevel_iff {f : X → β} :
    TransferClosedValued (fun x ↦ {y : X | f x ≤ f y}) ↔ IsTransferUpperContinuous f := by
  rw [transferClosedValued_iff_forall, isTransferUpperContinuous_iff, forall_comm]
  simp only [mem_ofPred_eq, not_le, mem_closure_iff_frequently, not_frequently]

/-- A map `f : X → β` into a linear order `β` is transfer upper continuous on `s` if and only if
the restricted superlevel correspondence on `↥s` is transfer closed-valued. -/
theorem transferClosedValued_superlevel_domRestrict_iff {f : X → β} {s : Set X} :
    TransferClosedValued (fun x : s ↦ {y : s | s.domRestrict f x ≤ s.domRestrict f y}) ↔
      IsTransferUpperContinuousOn f s := by
  rw [transferClosedValued_superlevel_iff, isTransferUpperContinuous_domRestrict_iff]

/-- Into a linear order `β`, a map `f : X → β` is globally transfer lower continuous if and only
if its sublevel correspondence `x ↦ {y : X | f y ≤ f x}` is transfer closed-valued. -/
theorem transferClosedValued_sublevel_iff {f : X → β} :
    TransferClosedValued (fun x ↦ {y : X | f y ≤ f x}) ↔ IsTransferLowerContinuous f :=
  transferClosedValued_superlevel_iff (β := βᵒᵈ) (f := OrderDual.toDual ∘ f)

end TransferSuperlevelClosed

end Topology

/-! ### 3. Tian--Zhou generalized Weierstrass theorem -/

section TianZhouWeierstrass

namespace IsCompact

/-- **Tian--Zhou Generalized Weierstrass Theorem**: a map `f : X → β` into a linear order attains
a maximum on a nonempty compact subset `s ⊆ X` if and only if `f` is weakly transfer upper
continuous on `s`. -/
theorem exists_isMaxOn_iff_isTransferWeaklyUpperContinuousOn {X β : Type*}
    [TopologicalSpace X] [LinearOrder β] {s : Set X} (hs : IsCompact s) (hne : s.Nonempty)
    {f : X → β} :
    (∃ x ∈ s, IsMaxOn f s x) ↔ IsTransferWeaklyUpperContinuousOn f s := by
  classical
  constructor
  · rintro ⟨x₀, hx₀, hmax⟩ x _ y _ _
    exact ⟨x₀, hx₀, Filter.eventually_of_mem self_mem_nhdsWithin fun z hz ↦
      isMaxOn_iff.mp hmax z hz⟩
  · intro hf
    by_contra hnomax
    have hstep : ∀ p : s, ∃ x' ∈ s, ∃ U : Set X,
        IsOpen U ∧ p.val ∈ U ∧ ∀ z ∈ U ∩ s, f z ≤ f x' := by
      rintro ⟨y, hy⟩
      have hny : ¬ IsMaxOn f s y := fun hmax ↦ hnomax ⟨y, hy, hmax⟩
      rw [isMaxOn_iff] at hny
      push Not at hny
      obtain ⟨x, hx, hxy⟩ := hny
      obtain ⟨x', hx', hev⟩ := hf x hx y hy hxy
      obtain ⟨U, hUo, hyU, hUs⟩ := mem_nhdsWithin.mp hev
      exact ⟨x', hx', U, hUo, hyU, fun z hz ↦ hUs hz⟩
    choose x' hx's U hUo hyU hUle using hstep
    obtain ⟨t, htcov⟩ := hs.elim_finite_subcover U hUo
      (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, hyU ⟨y, hy⟩⟩)
    have htne : t.Nonempty := by
      obtain ⟨y₀, hy₀⟩ := hne
      obtain ⟨p, hp, _⟩ := mem_iUnion₂.mp (htcov hy₀)
      exact ⟨p, hp⟩
    obtain ⟨p₀, _, hp₀max⟩ := Finset.exists_max_image t (fun p ↦ f (x' p)) htne
    refine hnomax ⟨x' p₀, hx's p₀, isMaxOn_iff.mpr fun z hz ↦ ?_⟩
    obtain ⟨p, hpt, hzUp⟩ := mem_iUnion₂.mp (htcov hz)
    exact (hUle p z ⟨hzUp, hz⟩).trans (hp₀max p hpt)

end IsCompact

namespace Topology

/-- Global **Tian--Zhou Generalized Weierstrass Theorem**: on a nonempty compact space `X`, a map
`f : X → β` into a linear order attains a global maximum if and only if `f` is globally weakly
transfer upper continuous. -/
theorem exists_isMaxOn_iff_isTransferWeaklyUpperContinuous {X β : Type*} [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] [LinearOrder β] {f : X → β} :
    (∃ x : X, IsMaxOn f Set.univ x) ↔ IsTransferWeaklyUpperContinuous f := by
  simpa only [mem_univ, true_and, isTransferWeaklyUpperContinuousOn_univ_iff] using
    isCompact_univ.exists_isMaxOn_iff_isTransferWeaklyUpperContinuousOn Set.univ_nonempty (f := f)

/-- Every map weakly transfer upper continuous on a nonempty compact set `s` attains its maximum
on `s`. -/
theorem IsTransferWeaklyUpperContinuousOn.exists_isMaxOn {X β : Type*} [TopologicalSpace X]
    [LinearOrder β] {f : X → β} {s : Set X} (hf : IsTransferWeaklyUpperContinuousOn f s)
    (hs : IsCompact s) (hne : s.Nonempty) : ∃ x ∈ s, IsMaxOn f s x :=
  (hs.exists_isMaxOn_iff_isTransferWeaklyUpperContinuousOn hne).mpr hf

/-- Every globally weakly transfer upper continuous map attains its maximum on any nonempty
compact space `X`. -/
theorem IsTransferWeaklyUpperContinuous.exists_isMaxOn {X β : Type*} [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] [LinearOrder β] {f : X → β}
    (hf : IsTransferWeaklyUpperContinuous f) : ∃ x : X, IsMaxOn f Set.univ x :=
  exists_isMaxOn_iff_isTransferWeaklyUpperContinuous.mpr hf

/-- Every map transfer upper continuous on a nonempty compact set `s` attains its maximum on
`s`. -/
theorem IsTransferUpperContinuousOn.exists_isMaxOn {X β : Type*} [TopologicalSpace X]
    [LinearOrder β] {f : X → β} {s : Set X} (hf : IsTransferUpperContinuousOn f s)
    (hs : IsCompact s) (hne : s.Nonempty) : ∃ x ∈ s, IsMaxOn f s x :=
  hf.isTransferWeaklyUpperContinuousOn.exists_isMaxOn hs hne

/-- Every globally transfer upper continuous map attains its maximum on any nonempty compact
space `X`. -/
theorem IsTransferUpperContinuous.exists_isMaxOn {X β : Type*} [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] [LinearOrder β] {f : X → β}
    (hf : IsTransferUpperContinuous f) : ∃ x : X, IsMaxOn f Set.univ x :=
  hf.isTransferWeaklyUpperContinuous.exists_isMaxOn

end Topology

namespace IsCompact

/-- Dual **Tian--Zhou Generalized Weierstrass Minimum Theorem**: a map `f : X → β` into a linear
order attains a minimum on a nonempty compact subset `s ⊆ X` if and only if `f` is weakly
transfer lower continuous on `s`. -/
theorem exists_isMinOn_iff_isTransferWeaklyLowerContinuousOn {X β : Type*}
    [TopologicalSpace X] [LinearOrder β] {s : Set X} (hs : IsCompact s) (hne : s.Nonempty)
    {f : X → β} :
    (∃ x ∈ s, IsMinOn f s x) ↔ IsTransferWeaklyLowerContinuousOn f s :=
  hs.exists_isMaxOn_iff_isTransferWeaklyUpperContinuousOn (β := βᵒᵈ) hne
    (f := OrderDual.toDual ∘ f)

end IsCompact

namespace Topology

/-- Dual global **Tian--Zhou Generalized Weierstrass Minimum Theorem** on a nonempty compact
space `X`. -/
theorem exists_isMinOn_iff_isTransferWeaklyLowerContinuous {X β : Type*} [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] [LinearOrder β] {f : X → β} :
    (∃ x : X, IsMinOn f Set.univ x) ↔ IsTransferWeaklyLowerContinuous f :=
  exists_isMaxOn_iff_isTransferWeaklyUpperContinuous (β := βᵒᵈ) (f := OrderDual.toDual ∘ f)

/-- Every map weakly transfer lower continuous on a nonempty compact set `s` attains its minimum
on `s`. -/
theorem IsTransferWeaklyLowerContinuousOn.exists_isMinOn {X β : Type*} [TopologicalSpace X]
    [LinearOrder β] {f : X → β} {s : Set X} (hf : IsTransferWeaklyLowerContinuousOn f s)
    (hs : IsCompact s) (hne : s.Nonempty) : ∃ x ∈ s, IsMinOn f s x :=
  (hs.exists_isMinOn_iff_isTransferWeaklyLowerContinuousOn hne).mpr hf

/-- Every globally weakly transfer lower continuous map attains its minimum on any nonempty
compact space `X`. -/
theorem IsTransferWeaklyLowerContinuous.exists_isMinOn {X β : Type*} [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] [LinearOrder β] {f : X → β}
    (hf : IsTransferWeaklyLowerContinuous f) : ∃ x : X, IsMinOn f Set.univ x :=
  exists_isMinOn_iff_isTransferWeaklyLowerContinuous.mpr hf

/-- Every map transfer lower continuous on a nonempty compact set `s` attains its minimum on
`s`. -/
theorem IsTransferLowerContinuousOn.exists_isMinOn {X β : Type*} [TopologicalSpace X]
    [LinearOrder β] {f : X → β} {s : Set X} (hf : IsTransferLowerContinuousOn f s)
    (hs : IsCompact s) (hne : s.Nonempty) : ∃ x ∈ s, IsMinOn f s x :=
  hf.isTransferWeaklyLowerContinuousOn.exists_isMinOn hs hne

/-- Every globally transfer lower continuous map attains its minimum on any nonempty compact
space `X`. -/
theorem IsTransferLowerContinuous.exists_isMinOn {X β : Type*} [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] [LinearOrder β] {f : X → β}
    (hf : IsTransferLowerContinuous f) : ∃ x : X, IsMinOn f Set.univ x :=
  hf.isTransferWeaklyLowerContinuous.exists_isMinOn

end Topology

namespace IsCompact

/-- Specialization of the Tian--Zhou generalized Weierstrass theorem to `WithBot ℝ`-valued maps on
nonempty compact sets. -/
theorem exists_isMaxOn_iff_isTransferWeaklyUpperContinuousOn_withBot {X : Type*}
    [TopologicalSpace X] {s : Set X} (hs : IsCompact s) (hne : s.Nonempty) {f : X → WithBot ℝ} :
    (∃ x ∈ s, IsMaxOn f s x) ↔ IsTransferWeaklyUpperContinuousOn f s :=
  hs.exists_isMaxOn_iff_isTransferWeaklyUpperContinuousOn hne

end IsCompact

namespace Topology

/-- Global specialization of the Tian--Zhou generalized Weierstrass theorem to `WithBot ℝ`-valued
maps. -/
theorem exists_isMaxOn_iff_isTransferWeaklyUpperContinuous_withBot {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [Nonempty X] {f : X → WithBot ℝ} :
    (∃ x : X, IsMaxOn f Set.univ x) ↔ IsTransferWeaklyUpperContinuous f :=
  exists_isMaxOn_iff_isTransferWeaklyUpperContinuous

end Topology

namespace IsCompact

/-- Specialization of the Tian--Zhou generalized Weierstrass theorem to `EReal`-valued maps on
nonempty compact sets. -/
theorem exists_isMaxOn_iff_isTransferWeaklyUpperContinuousOn_ereal {X : Type*}
    [TopologicalSpace X] {s : Set X} (hs : IsCompact s) (hne : s.Nonempty) {f : X → EReal} :
    (∃ x ∈ s, IsMaxOn f s x) ↔ IsTransferWeaklyUpperContinuousOn f s :=
  hs.exists_isMaxOn_iff_isTransferWeaklyUpperContinuousOn hne

end IsCompact

namespace Topology

/-- Global specialization of the Tian--Zhou generalized Weierstrass theorem to `EReal`-valued
maps. -/
theorem exists_isMaxOn_iff_isTransferWeaklyUpperContinuous_ereal {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [Nonempty X] {f : X → EReal} :
    (∃ x : X, IsMaxOn f Set.univ x) ↔ IsTransferWeaklyUpperContinuous f :=
  exists_isMaxOn_iff_isTransferWeaklyUpperContinuous

end Topology

namespace IsCompact

/-- Specialization of the Tian--Zhou generalized Weierstrass theorem to real-valued maps on
nonempty compact sets. -/
theorem exists_isMaxOn_iff_isTransferWeaklyUpperContinuousOn_real {X : Type*}
    [TopologicalSpace X] {s : Set X} (hs : IsCompact s) (hne : s.Nonempty) {f : X → ℝ} :
    (∃ x ∈ s, IsMaxOn f s x) ↔ IsTransferWeaklyUpperContinuousOn f s :=
  hs.exists_isMaxOn_iff_isTransferWeaklyUpperContinuousOn hne

end IsCompact

namespace Topology

/-- Global specialization of the Tian--Zhou generalized Weierstrass theorem to real-valued maps. -/
theorem exists_isMaxOn_iff_isTransferWeaklyUpperContinuous_real {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [Nonempty X] {f : X → ℝ} :
    (∃ x : X, IsMaxOn f Set.univ x) ↔ IsTransferWeaklyUpperContinuous f :=
  exists_isMaxOn_iff_isTransferWeaklyUpperContinuous

end Topology

end TianZhouWeierstrass

/-! ### 4. Bridges from semicontinuity and pseudo-continuity -/

section SemicontinuityBridges
variable {X : Type*} [TopologicalSpace X]

namespace UpperSemicontinuousOn

/-- Every `UpperSemicontinuousOn` map into a preorder is transfer upper continuous on `s`. -/
theorem isTransferUpperContinuousOn {β : Type*} [Preorder β] {f : X → β}
    {s : Set X} (hf : UpperSemicontinuousOn f s) : IsTransferUpperContinuousOn f s :=
  fun x hx y hy hyx ↦ ⟨x, hx, hf y hy (f x) hyx⟩

end UpperSemicontinuousOn

namespace UpperSemicontinuous

/-- Every globally `UpperSemicontinuous` map into a preorder is globally transfer upper
continuous. -/
theorem isTransferUpperContinuous {β : Type*} [Preorder β] {f : X → β}
    (hf : UpperSemicontinuous f) : IsTransferUpperContinuous f :=
  fun x y hyx ↦ ⟨x, hf y (f x) hyx⟩

end UpperSemicontinuous

namespace UpperSemicontinuousOn

/-- Every `UpperSemicontinuousOn` map into a preorder is weakly transfer upper continuous on
`s`. -/
theorem isTransferWeaklyUpperContinuousOn {β : Type*} [Preorder β]
    {f : X → β} {s : Set X} (hf : UpperSemicontinuousOn f s) :
    IsTransferWeaklyUpperContinuousOn f s :=
  hf.isTransferUpperContinuousOn.isTransferWeaklyUpperContinuousOn

end UpperSemicontinuousOn

namespace UpperSemicontinuous

/-- Every globally `UpperSemicontinuous` map into a preorder is globally weakly transfer upper
continuous. -/
theorem isTransferWeaklyUpperContinuous {β : Type*} [Preorder β] {f : X → β}
    (hf : UpperSemicontinuous f) : IsTransferWeaklyUpperContinuous f :=
  hf.isTransferUpperContinuous.isTransferWeaklyUpperContinuous

end UpperSemicontinuous

namespace LowerSemicontinuousOn

/-- Every `LowerSemicontinuousOn` map into a preorder is transfer lower continuous on `s`. -/
theorem isTransferLowerContinuousOn {β : Type*} [Preorder β] {f : X → β}
    {s : Set X} (hf : LowerSemicontinuousOn f s) : IsTransferLowerContinuousOn f s :=
  fun x hx y hy hxy ↦ ⟨x, hx, hf y hy (f x) hxy⟩

end LowerSemicontinuousOn

namespace LowerSemicontinuous

/-- Every globally `LowerSemicontinuous` map into a preorder is globally transfer lower
continuous. -/
theorem isTransferLowerContinuous {β : Type*} [Preorder β] {f : X → β}
    (hf : LowerSemicontinuous f) : IsTransferLowerContinuous f :=
  fun x y hxy ↦ ⟨x, hf y (f x) hxy⟩

end LowerSemicontinuous

namespace LowerSemicontinuousOn

/-- Every `LowerSemicontinuousOn` map into a preorder is weakly transfer lower continuous on
`s`. -/
theorem isTransferWeaklyLowerContinuousOn {β : Type*} [Preorder β]
    {f : X → β} {s : Set X} (hf : LowerSemicontinuousOn f s) :
    IsTransferWeaklyLowerContinuousOn f s :=
  hf.isTransferLowerContinuousOn.isTransferWeaklyLowerContinuousOn

end LowerSemicontinuousOn

namespace LowerSemicontinuous

/-- Every globally `LowerSemicontinuous` map into a preorder is globally weakly transfer lower
continuous. -/
theorem isTransferWeaklyLowerContinuous {β : Type*} [Preorder β] {f : X → β}
    (hf : LowerSemicontinuous f) : IsTransferWeaklyLowerContinuous f :=
  hf.isTransferLowerContinuous.isTransferWeaklyLowerContinuous

end LowerSemicontinuous

namespace IsUpperPseudocontinuousOn

/-- Every real-valued function upper pseudo-continuous on `s` is transfer upper continuous on
`s`. -/
theorem isTransferUpperContinuousOn {f : X → ℝ} {s : Set X}
    (hf : IsUpperPseudocontinuousOn f s) : IsTransferUpperContinuousOn f s :=
  fun x hx y hy hyx ↦ ⟨x, hx, isUpperPseudocontinuousOn_iff.mp hf y hy x hx hyx⟩

end IsUpperPseudocontinuousOn

namespace IsUpperPseudocontinuous

/-- Every globally upper pseudo-continuous real-valued function is globally transfer upper
continuous. -/
theorem isTransferUpperContinuous {f : X → ℝ}
    (hf : IsUpperPseudocontinuous f) : IsTransferUpperContinuous f :=
  fun x y hyx ↦ ⟨x, isUpperPseudocontinuous_iff.mp hf y x hyx⟩

end IsUpperPseudocontinuous

namespace Topology

/-- Pointwise-everywhere upper pseudo-continuity implies global transfer upper continuity. -/
theorem isTransferUpperContinuous_of_forall_isUpperPseudocontinuousAt {f : X → ℝ}
    (hf : ∀ x : X, IsUpperPseudocontinuousAt f x) : IsTransferUpperContinuous f :=
  (isUpperPseudocontinuous_iff_forall.mpr hf).isTransferUpperContinuous

end Topology

namespace IsUpperPseudocontinuousOn

/-- Every function upper pseudo-continuous on `s` is weakly transfer upper continuous on `s`. -/
theorem isTransferWeaklyUpperContinuousOn {f : X → ℝ} {s : Set X}
    (hf : IsUpperPseudocontinuousOn f s) : IsTransferWeaklyUpperContinuousOn f s :=
  hf.isTransferUpperContinuousOn.isTransferWeaklyUpperContinuousOn

end IsUpperPseudocontinuousOn

namespace IsUpperPseudocontinuous

/-- Every globally upper pseudo-continuous function is globally weakly transfer upper
continuous. -/
theorem isTransferWeaklyUpperContinuous {f : X → ℝ}
    (hf : IsUpperPseudocontinuous f) : IsTransferWeaklyUpperContinuous f :=
  hf.isTransferUpperContinuous.isTransferWeaklyUpperContinuous

end IsUpperPseudocontinuous

namespace IsLowerPseudocontinuousOn

/-- Every function lower pseudo-continuous on `s` is transfer lower continuous on `s`. -/
theorem isTransferLowerContinuousOn {f : X → ℝ} {s : Set X}
    (hf : IsLowerPseudocontinuousOn f s) : IsTransferLowerContinuousOn f s :=
  isTransferUpperContinuousOn_neg_iff.mp hf.neg.isTransferUpperContinuousOn

end IsLowerPseudocontinuousOn

namespace IsLowerPseudocontinuous

/-- Every globally lower pseudo-continuous function is globally transfer lower continuous. -/
theorem isTransferLowerContinuous {f : X → ℝ}
    (hf : IsLowerPseudocontinuous f) : IsTransferLowerContinuous f :=
  isTransferUpperContinuous_neg_iff.mp hf.neg.isTransferUpperContinuous

end IsLowerPseudocontinuous

namespace IsLowerPseudocontinuousOn

/-- Every function lower pseudo-continuous on `s` is weakly transfer lower continuous on `s`. -/
theorem isTransferWeaklyLowerContinuousOn {f : X → ℝ} {s : Set X}
    (hf : IsLowerPseudocontinuousOn f s) : IsTransferWeaklyLowerContinuousOn f s :=
  hf.isTransferLowerContinuousOn.isTransferWeaklyLowerContinuousOn

end IsLowerPseudocontinuousOn

namespace IsLowerPseudocontinuous

/-- Every globally lower pseudo-continuous function is globally weakly transfer lower
continuous. -/
theorem isTransferWeaklyLowerContinuous {f : X → ℝ}
    (hf : IsLowerPseudocontinuous f) : IsTransferWeaklyLowerContinuous f :=
  hf.isTransferLowerContinuous.isTransferWeaklyLowerContinuous

end IsLowerPseudocontinuous

end SemicontinuityBridges

/-! ### 5. Concrete separating witnesses and non-hereditariness counterexample -/

namespace Topology

section ConcreteWitnesses

/-- The **Dirichlet indicator** on `ℝ`, equal to `1` on `ℚ` and `0` on `ℝ \ ℚ`. -/
noncomputable def dirichletIndicator (x : ℝ) : ℝ :=
  Set.indicator (Set.range ((↑) : ℚ → ℝ)) (fun _ ↦ 1) x

/-- Definitional unfolding of `dirichletIndicator`. -/
theorem dirichletIndicator_def (x : ℝ) :
    dirichletIndicator x = Set.indicator (Set.range ((↑) : ℚ → ℝ)) (fun _ ↦ 1) x := rfl

/-- Conditional expression for `dirichletIndicator` as an `if`-`then`-`else`. -/
theorem dirichletIndicator_eq_ite (x : ℝ) :
    dirichletIndicator x =
      @ite _ (x ∈ Set.range ((↑) : ℚ → ℝ)) (Classical.propDecidable _) 1 0 := by
  by_cases hx : x ∈ Set.range ((↑) : ℚ → ℝ) <;> simp [dirichletIndicator_def, hx]

/-- Evaluation of `dirichletIndicator` on rational points. -/
@[simp, grind =] theorem dirichletIndicator_of_mem_range {x : ℝ}
    (hx : x ∈ Set.range ((↑) : ℚ → ℝ)) : dirichletIndicator x = 1 := Set.indicator_of_mem hx _

/-- Evaluation of `dirichletIndicator` on irrational points. -/
@[simp, grind =] theorem dirichletIndicator_of_notMem_range {x : ℝ}
    (hx : x ∉ Set.range ((↑) : ℚ → ℝ)) : dirichletIndicator x = 0 := Set.indicator_of_notMem hx _

/-- `dirichletIndicator` is bounded above by `1`. -/
theorem dirichletIndicator_le_one (x : ℝ) : dirichletIndicator x ≤ 1 := by
  by_cases hx : x ∈ Set.range ((↑) : ℚ → ℝ)
  · simp only [dirichletIndicator_of_mem_range hx, le_refl]
  · simp only [dirichletIndicator_of_notMem_range hx, zero_le_one]

/-- Value of `dirichletIndicator` at `0`. -/
theorem dirichletIndicator_zero : dirichletIndicator 0 = 1 :=
  dirichletIndicator_of_mem_range ⟨0, Rat.cast_zero⟩

/-- `dirichletIndicator` is weakly transfer upper continuous on `[0, 1]`. -/
theorem isTransferWeaklyUpperContinuousOn_dirichletIndicator :
    IsTransferWeaklyUpperContinuousOn dirichletIndicator (Set.Icc (0 : ℝ) 1) := by
  intro _ _ _ _ _
  refine ⟨0, ⟨le_rfl, zero_le_one⟩, Filter.Eventually.of_forall fun z ↦ ?_⟩
  rw [dirichletIndicator_zero]
  exact dirichletIndicator_le_one z

/-- `dirichletIndicator` is globally weakly transfer upper continuous on `ℝ`. -/
theorem isTransferWeaklyUpperContinuous_dirichletIndicator :
    IsTransferWeaklyUpperContinuous dirichletIndicator := by
  intro _ _ _
  refine ⟨0, Filter.Eventually.of_forall fun z ↦ ?_⟩
  rw [dirichletIndicator_zero]
  exact dirichletIndicator_le_one z

private lemma not_eventually_nhdsWithin_Icc_dirichletIndicator_lt {r c : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hc : c ≤ 1) :
    ¬ ∀ᶠ z in 𝓝[Set.Icc (0 : ℝ) 1] r, dirichletIndicator z < c := by
  intro hev
  obtain ⟨U, hUo, hrU, hUs⟩ := mem_nhdsWithin.mp hev
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUo r hrU
  have hlt : max 0 (r - δ) < min 1 (r + δ) :=
    lt_min (max_lt zero_lt_one (by linarith)) (max_lt (by linarith) (by linarith))
  obtain ⟨q, hql, hqu⟩ := exists_rat_btwn hlt
  simp only [max_lt_iff, lt_min_iff] at hql hqu
  have hqball : (q : ℝ) ∈ Metric.ball r δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith
  have hqval : dirichletIndicator (q : ℝ) < c := hUs ⟨hball hqball, hql.1.le, hqu.1.le⟩
  rw [dirichletIndicator_of_mem_range ⟨q, rfl⟩] at hqval
  exact hqval.not_ge hc

/-- `dirichletIndicator` fails to be upper semicontinuous on `[0, 1]`. -/
theorem not_upperSemicontinuousOn_dirichletIndicator :
    ¬ UpperSemicontinuousOn dirichletIndicator (Set.Icc (0 : ℝ) 1) := by
  intro h
  obtain ⟨r, hirr, hr0, hr1⟩ := exists_irrational_btwn (zero_lt_one : (0 : ℝ) < 1)
  have hlt : dirichletIndicator r < 1 / 2 := by
    rw [dirichletIndicator_of_notMem_range hirr]
    norm_num
  exact not_eventually_nhdsWithin_Icc_dirichletIndicator_lt hr0 hr1 (by norm_num)
    (h r ⟨hr0.le, hr1.le⟩ (1 / 2) hlt)

/-- `dirichletIndicator` fails to be transfer upper continuous on `[0, 1]`. -/
theorem not_isTransferUpperContinuousOn_dirichletIndicator :
    ¬ IsTransferUpperContinuousOn dirichletIndicator (Set.Icc (0 : ℝ) 1) := by
  intro h
  obtain ⟨r, hirr, hr0, hr1⟩ := exists_irrational_btwn (zero_lt_one : (0 : ℝ) < 1)
  have hlt : dirichletIndicator r < dirichletIndicator 0 := by
    rw [dirichletIndicator_of_notMem_range hirr, dirichletIndicator_zero]
    exact zero_lt_one
  obtain ⟨x', _, hev⟩ := h 0 ⟨le_rfl, zero_le_one⟩ r ⟨hr0.le, hr1.le⟩ hlt
  exact not_eventually_nhdsWithin_Icc_dirichletIndicator_lt hr0 hr1
    (dirichletIndicator_le_one x') hev

/-- `dirichletIndicator` is not globally transfer upper continuous on `ℝ`. -/
theorem not_isTransferUpperContinuous_dirichletIndicator :
    ¬ IsTransferUpperContinuous dirichletIndicator := by
  intro h
  obtain ⟨r, hirr, hr0, hr1⟩ := exists_irrational_btwn (zero_lt_one : (0 : ℝ) < 1)
  have hlt : dirichletIndicator r < dirichletIndicator 0 := by
    rw [dirichletIndicator_of_notMem_range hirr, dirichletIndicator_zero]
    exact zero_lt_one
  obtain ⟨x', hev⟩ := h 0 r hlt
  exact not_eventually_nhdsWithin_Icc_dirichletIndicator_lt hr0 hr1
    (dirichletIndicator_le_one x') (hev.filter_mono nhdsWithin_le_nhds)

/-- Weak transfer upper continuity is strictly weaker than transfer upper continuity on `[0, 1]`. -/
theorem exists_isTransferWeaklyUpperContinuousOn_not_isTransferUpperContinuousOn :
    ∃ f : ℝ → ℝ, IsTransferWeaklyUpperContinuousOn f (Set.Icc 0 1) ∧
      ¬ IsTransferUpperContinuousOn f (Set.Icc 0 1) :=
  ⟨dirichletIndicator, isTransferWeaklyUpperContinuousOn_dirichletIndicator,
    not_isTransferUpperContinuousOn_dirichletIndicator⟩

/-- Global weak transfer upper continuity is strictly weaker than global transfer upper
continuity on `ℝ`. -/
theorem exists_isTransferWeaklyUpperContinuous_not_isTransferUpperContinuous :
    ∃ f : ℝ → ℝ, IsTransferWeaklyUpperContinuous f ∧ ¬ IsTransferUpperContinuous f :=
  ⟨dirichletIndicator, isTransferWeaklyUpperContinuous_dirichletIndicator,
    not_isTransferUpperContinuous_dirichletIndicator⟩

/-- Piecewise test function equal to `x` on `(-∞, 1)`, `0` on `[1, 2)`, and `10` on `[2, ∞)`.
On `[0, 2]` it is transfer upper continuous, yet it is not upper pseudo-continuous and fails
weak transfer upper continuity on `[0, 1]`. -/
noncomputable def transferNonHereditary (x : ℝ) : ℝ :=
  if x < 1 then x else if x < 2 then 0 else 10

/-- Definitional unfolding of `transferNonHereditary`. -/
theorem transferNonHereditary_def (x : ℝ) :
    transferNonHereditary x = if x < 1 then x else if x < 2 then 0 else 10 := rfl

/-- Evaluation of `transferNonHereditary` on `(-∞, 1)`. -/
@[simp, grind =] theorem transferNonHereditary_of_lt_one {x : ℝ} (hx : x < 1) :
    transferNonHereditary x = x := ite_eq_left hx

/-- Evaluation of `transferNonHereditary` on `[1, 2)`. -/
@[simp, grind =] theorem transferNonHereditary_of_one_le_of_lt_two {x : ℝ} (hx1 : 1 ≤ x)
    (hx2 : x < 2) : transferNonHereditary x = 0 := by
  rw [transferNonHereditary_def, ite_eq_right hx1.not_gt, ite_eq_left hx2]

/-- Evaluation of `transferNonHereditary` on `[2, ∞)`. -/
@[simp, grind =] theorem transferNonHereditary_of_two_le {x : ℝ} (hx : 2 ≤ x) :
    transferNonHereditary x = 10 := by
  rw [transferNonHereditary_def, ite_eq_right (by linarith), ite_eq_right hx.not_gt]

/-- On `(-∞, 2)`, `transferNonHereditary` takes values strictly less than `10`. -/
theorem transferNonHereditary_lt_ten_of_lt_two {x : ℝ} (hx : x < 2) :
    transferNonHereditary x < 10 := by
  by_cases hx1 : x < 1
  · rw [transferNonHereditary_of_lt_one hx1]
    linarith
  · rw [transferNonHereditary_of_one_le_of_lt_two (not_lt.mp hx1) hx]
    norm_num

/-- Everywhere on `ℝ`, `transferNonHereditary` is bounded above by `10`. -/
theorem transferNonHereditary_le_ten (x : ℝ) : transferNonHereditary x ≤ 10 := by
  by_cases hx2 : x < 2
  · exact (transferNonHereditary_lt_ten_of_lt_two hx2).le
  · rw [transferNonHereditary_of_two_le (not_lt.mp hx2)]

/-- `transferNonHereditary` is globally transfer upper continuous on `ℝ`. -/
theorem isTransferUpperContinuous_transferNonHereditary :
    IsTransferUpperContinuous transferNonHereditary := by
  intro x y hyx
  have hy2 : y < 2 := by
    by_contra hy2
    rw [transferNonHereditary_of_two_le (not_lt.mp hy2)] at hyx
    exact hyx.not_ge (transferNonHereditary_le_ten x)
  refine ⟨2, Filter.eventually_of_mem (isOpen_Iio.mem_nhds hy2) fun z hz ↦ ?_⟩
  rw [transferNonHereditary_of_two_le le_rfl]
  exact transferNonHereditary_lt_ten_of_lt_two hz

/-- `transferNonHereditary` is transfer upper continuous on `[0, 2]`. -/
theorem isTransferUpperContinuousOn_transferNonHereditary :
    IsTransferUpperContinuousOn transferNonHereditary (Set.Icc (0 : ℝ) 2) := by
  intro x _ y hy hyx
  have hy2 : y < 2 := by
    rcases lt_or_eq_of_le hy.2 with hlt | rfl
    · exact hlt
    · rw [transferNonHereditary_of_two_le le_rfl] at hyx
      exact (hyx.not_ge (transferNonHereditary_le_ten x)).elim
  refine ⟨2, ⟨by norm_num, le_rfl⟩,
    Filter.eventually_of_mem (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hy2)) fun z hz ↦ ?_⟩
  rw [transferNonHereditary_of_two_le le_rfl]
  exact transferNonHereditary_lt_ten_of_lt_two hz

/-- `transferNonHereditary` fails to be weakly transfer upper continuous on `[0, 1]`, witnessing
that transfer upper continuity and weak transfer upper continuity are not hereditary on
subsets. -/
theorem not_isTransferWeaklyUpperContinuousOn_transferNonHereditary :
    ¬ IsTransferWeaklyUpperContinuousOn transferNonHereditary (Set.Icc (0 : ℝ) 1) := by
  rw [← isCompact_Icc.exists_isMaxOn_iff_isTransferWeaklyUpperContinuousOn
    (nonempty_Icc.mpr zero_le_one)]
  rintro ⟨x, hx, hmax⟩
  by_cases hx1 : x < 1
  · have hmid_lt : (x + 1) / 2 < 1 := by linarith
    have hmid_mem : (x + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], hmid_lt.le⟩
    have hle := isMaxOn_iff.mp hmax ((x + 1) / 2) hmid_mem
    rw [transferNonHereditary_of_lt_one hmid_lt, transferNonHereditary_of_lt_one hx1] at hle
    linarith
  · have hx_eq : x = 1 := le_antisymm hx.2 (not_lt.mp hx1)
    have hle := isMaxOn_iff.mp hmax (1 / 2) (by norm_num)
    rw [hx_eq, transferNonHereditary_of_one_le_of_lt_two le_rfl (by norm_num),
      transferNonHereditary_of_lt_one (by norm_num)] at hle
    norm_num at hle

private lemma not_eventually_nhdsWithin_Icc_transferNonHereditary_lt :
    ¬ ∀ᶠ z in 𝓝[Set.Icc (0 : ℝ) 2] 1, transferNonHereditary z < transferNonHereditary (1 / 2) := by
  intro hev
  obtain ⟨U, hUo, h1U, hUs⟩ := mem_nhdsWithin.mp hev
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUo 1 h1U
  let z : ℝ := 1 - min (δ / 2) (1 / 4)
  have hmin_pos : 0 < min (δ / 2) (1 / 4) := lt_min (half_pos hδ) (by norm_num)
  have hz_dist : dist z 1 < δ := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [min_le_left (δ / 2) (1 / 4)]
  have hz_mem : z ∈ Set.Icc (0 : ℝ) 2 := by
    constructor <;> linarith [min_le_right (δ / 2) (1 / 4)]
  have hz_val : transferNonHereditary z < transferNonHereditary (1 / 2) :=
    hUs ⟨hball hz_dist, hz_mem⟩
  rw [transferNonHereditary_of_lt_one (by linarith),
    transferNonHereditary_of_lt_one (by norm_num)] at hz_val
  linarith [min_le_right (δ / 2) (1 / 4)]

/-- `transferNonHereditary` fails to be globally upper pseudo-continuous on `ℝ`. -/
theorem not_isUpperPseudocontinuous_transferNonHereditary :
    ¬ IsUpperPseudocontinuous transferNonHereditary := by
  intro h
  have hlt : transferNonHereditary 1 < transferNonHereditary (1 / 2) := by
    rw [transferNonHereditary_of_one_le_of_lt_two le_rfl (by norm_num),
      transferNonHereditary_of_lt_one (by norm_num)]
    norm_num
  exact not_eventually_nhdsWithin_Icc_transferNonHereditary_lt
    ((isUpperPseudocontinuous_iff.mp h 1 (1 / 2) hlt).filter_mono nhdsWithin_le_nhds)

/-- `transferNonHereditary` fails to be upper pseudo-continuous on `[0, 2]`. -/
theorem not_isUpperPseudocontinuousOn_transferNonHereditary :
    ¬ IsUpperPseudocontinuousOn transferNonHereditary (Set.Icc (0 : ℝ) 2) := by
  intro h
  have hlt : transferNonHereditary 1 < transferNonHereditary (1 / 2) := by
    rw [transferNonHereditary_of_one_le_of_lt_two le_rfl (by norm_num),
      transferNonHereditary_of_lt_one (by norm_num)]
    norm_num
  exact not_eventually_nhdsWithin_Icc_transferNonHereditary_lt
    (isUpperPseudocontinuousOn_iff.mp h 1 (by norm_num) (1 / 2) (by norm_num) hlt)

/-- Strict separation of global transfer upper continuity from global upper pseudo-continuity on
`ℝ`. -/
theorem exists_isTransferUpperContinuous_not_isUpperPseudocontinuous :
    ∃ f : ℝ → ℝ, IsTransferUpperContinuous f ∧ ¬ IsUpperPseudocontinuous f :=
  ⟨transferNonHereditary, isTransferUpperContinuous_transferNonHereditary,
    not_isUpperPseudocontinuous_transferNonHereditary⟩

/-- Non-hereditariness of transfer continuity: there exist sets `t ⊆ s` and `f : ℝ → ℝ` that
is transfer upper continuous on `s`, yet is not even weakly transfer upper continuous on `t`. -/
theorem exists_isTransferUpperContinuousOn_not_isTransferWeaklyUpperContinuousOn_subset :
    ∃ (f : ℝ → ℝ) (s t : Set ℝ), t ⊆ s ∧ IsTransferUpperContinuousOn f s ∧
      ¬ IsTransferWeaklyUpperContinuousOn f t :=
  ⟨transferNonHereditary, Set.Icc 0 2, Set.Icc 0 1, Set.Icc_subset_Icc_right (by norm_num),
    isTransferUpperContinuousOn_transferNonHereditary,
    not_isTransferWeaklyUpperContinuousOn_transferNonHereditary⟩

end ConcreteWitnesses

end Topology
