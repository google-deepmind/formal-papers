/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import TauCeti.Algebra.Group.Conj

import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Tactic.Group

/-!
# Real Elements, Reversing Subgroups, and Odd-Order Central Quotient Lifting

Reversing elements, real and strongly real elements, reversing subgroups (extended centralizers),
real and strongly real conjugacy classes (extending `TauCeti.Algebra.Group.Conj`), and canonical
lifting of real and strongly real elements and classes across finite central subgroups of odd order.
All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Group.IsReversingElem`, `PaperLib.Group.IsRealElem`,
  `PaperLib.Group.IsRealElem.reversingElem`, `PaperLib.Group.IsStronglyRealElem`,
  `PaperLib.Group.IsStronglyRealElem.reversingInvolution`: reversing relation $x g x^{-1} = g^{-1}$,
  reality ($g$ conjugate to $g^{-1}$), strong reality ($x^2 = 1$), and chosen witnesses.
* `PaperLib.Group.reversingSubgroup`: the reversing subgroup (extended centralizer) $R_G(g)$
  containing $C_G(\{g\})$ of index $1$ or $2$.
* `PaperLib.ConjClasses.IsStronglyReal`, `PaperLib.ConjClasses.realMapEquiv`,
  `PaperLib.ConjClasses.stronglyRealMapEquiv`: strongly real conjugacy classes and canonical
  bijections along group isomorphisms.
* `PaperLib.ConjClasses.realQuotientCenterOddEquiv`,
  `PaperLib.ConjClasses.stronglyRealQuotientCenterOddEquiv`: canonical bijections on real and
  strongly real conjugacy classes across finite odd-order central quotients $H / Z$.

## Main results

* `PaperLib.Group.isStronglyRealElem_iff_exists_mul_sq_eq_one`: an element is strongly real iff it
  is a product of two elements of square $1$.
* `PaperLib.Group.index_centralizer_subgroupOf_reversingSubgroup_dvd_two`,
  `PaperLib.Group.reversingSubgroup_eq_centralizer_iff`,
  `PaperLib.Group.card_reversingSubgroup_eq_two_mul`,
  `PaperLib.Group.isRealElem_subtype_mk_iff_of_odd_index`,
  `PaperLib.Group.isStronglyRealElem_subtype_mk_iff_of_odd_index`: index-$\le 2$ structure of
  $R_G(g)$ and descent to normal subgroups of finite odd index.
* `PaperLib.ConjClasses.isRealClass_mk_iff_isRealElem`, `PaperLib.ConjClasses.isRealClass_map`,
  `PaperLib.ConjClasses.isRealClass_conjClassesEquiv_iff`: bridge to `TauCeti.IsRealClass` and
  functoriality of real conjugacy classes.
* `PaperLib.Group.exists_isRealElem_mul_of_quotient_center_odd`,
  `PaperLib.Group.isConj_mul_of_isRealElem_of_center_odd`,
  `PaperLib.Group.pow_eq_one_iff_quotient_center_odd`,
  `PaperLib.Group.orderOf_eq_quotient_center_odd`,
  `PaperLib.Group.exists_isStronglyRealElem_mul_of_quotient_center_odd`,
  `PaperLib.Group.isStronglyRealElem_iff_quotient_center_odd`: lifting of real and strongly real
  elements across finite odd-order central subgroups.

## References

* Pham Huu Tiep and Alexandre E. Zalesski, *Real conjugacy classes in algebraic groups and finite
  groups of Lie type*, J. Group Theory **8** (2005), 291–315, `doi:10.1515/jgth.2005.8.3.291`.
* Nick Gill and Anupam Singh, *Real and strongly real classes in $SL_n(q)$*, J. Group Theory **14**
  (2010), 461–489, `doi:10.1515/jgt.2010.054`.
* I. Martin Isaacs, *Character Theory of Finite Groups*, Academic Press, 1976,
  `doi:10.1016/s0079-8169(08)x6037-4`.
* Daniel Gorenstein, *Finite Groups*, American Mathematical Society, vol. 301, 2007,
  `ISBN 978-0-8218-4342-0`.

## Tags

real element, strongly real element, reversing subgroup, conjugacy class, central quotient
-/

public section

namespace PaperLib

section ReversingAndRealElements

variable {G H : Type*} [Group G] [Group H]

namespace Group

/-- An element $x \in G$ is a *reversing element* for $g \in G$ if $x g x^{-1} = g^{-1}$. -/
@[expose]
def IsReversingElem (g x : G) : Prop := x * g * x⁻¹ = g⁻¹

/-- Definitional characterization of `PaperLib.Group.IsReversingElem g x`. -/
@[simp, grind =] theorem isReversingElem_iff {g x : G} :
    IsReversingElem g x ↔ x * g * x⁻¹ = g⁻¹ := Iff.rfl

private lemma sq_eq_one_iff_inv_eq_self {g : G} : g ^ 2 = 1 ↔ g⁻¹ = g := by
  rw [sq, mul_eq_one_iff_inv_eq]

/-- Every element $x \in G$ reverses the identity element $1 \in G$. -/
theorem IsReversingElem.one_left (x : G) : IsReversingElem (1 : G) x := by simp

/-- The identity element $1 \in G$ reverses $g \in G$ if and only if $g^2 = 1$. -/
theorem isReversingElem_one_right_iff {g : G} : IsReversingElem g 1 ↔ g ^ 2 = 1 := by
  rw [isReversingElem_iff, one_mul, inv_one, mul_one, sq_eq_one_iff_inv_eq_self, eq_comm]

/-- If $x$ reverses $g$, then $x$ reverses $g^{-1}$. -/
theorem IsReversingElem.inv_left {g x : G} (h : IsReversingElem g x) : IsReversingElem g⁻¹ x := by
  rw [isReversingElem_iff, inv_inv, ← conj_inv, isReversingElem_iff.mp h, inv_inv]

/-- If $x$ reverses $g$, then $x^{-1} g x = g^{-1}$. -/
theorem IsReversingElem.inv_mul_self {g x : G} (h : IsReversingElem g x) : x⁻¹ * g * x = g⁻¹ := by
  have h1 : g = x⁻¹ * g⁻¹ * x := by
    calc g = x⁻¹ * (x * g * x⁻¹) * x := by group
      _ = x⁻¹ * g⁻¹ * x := by rw [isReversingElem_iff.mp h]
  calc x⁻¹ * g * x = (x⁻¹ * g⁻¹ * x)⁻¹ := by group
    _ = g⁻¹ := by rw [← h1]

/-- If $x$ reverses $g$, then $x^{-1}$ also reverses $g$. -/
theorem IsReversingElem.inv_right {g x : G} (h : IsReversingElem g x) : IsReversingElem g x⁻¹ := by
  simpa [isReversingElem_iff] using h.inv_mul_self

/-- If $x$ reverses $g$, then $x$ reverses $g^n$ for every $n \in \mathbb{N}$. -/
theorem IsReversingElem.pow_left {g x : G} (h : IsReversingElem g x) (n : ℕ) :
    IsReversingElem (g ^ n) x := by
  rw [isReversingElem_iff, ← conj_pow, isReversingElem_iff.mp h, inv_pow]

/-- If $x$ reverses $g$, then $x$ reverses $g^n$ for every $n \in \mathbb{Z}$. -/
theorem IsReversingElem.zpow_left {g x : G} (h : IsReversingElem g x) (n : ℤ) :
    IsReversingElem (g ^ n) x := by
  rw [isReversingElem_iff, ← conj_zpow, isReversingElem_iff.mp h, inv_zpow]

private lemma IsReversingElem.pow_two_mul_right {g x : G} (h : IsReversingElem g x) (k : ℕ) :
    x ^ (2 * k) * g * (x ^ (2 * k))⁻¹ = g := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc x ^ (2 * (k + 1)) * g * (x ^ (2 * (k + 1)))⁻¹
        = x * (x * (x ^ (2 * k) * g * (x ^ (2 * k))⁻¹) * x⁻¹) * x⁻¹ := by
          rw [Nat.mul_succ, pow_add, sq]; group
      _ = g := by rw [ih, isReversingElem_iff.mp h, isReversingElem_iff.mp h.inv_left, inv_inv]

/-- If $x$ reverses $g$, then $x^n$ centralizes $g$ for every even $n \in \mathbb{N}$. -/
theorem IsReversingElem.even_pow_right {g x : G} (h : IsReversingElem g x) {n : ℕ} (hn : Even n) :
    x ^ n ∈ Subgroup.centralizer {g} := by
  obtain ⟨k, rfl⟩ := hn
  rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, ← mul_inv_eq_iff_eq_mul, ← two_mul]
  exact h.pow_two_mul_right k

/-- If $x$ reverses $g$, then $x^n$ reverses $g$ for every odd $n \in \mathbb{N}$. -/
theorem IsReversingElem.odd_pow_right {g x : G} (h : IsReversingElem g x) {n : ℕ} (hn : Odd n) :
    IsReversingElem g (x ^ n) := by
  obtain ⟨k, rfl⟩ := hn; rw [isReversingElem_iff]
  calc x ^ (2 * k + 1) * g * (x ^ (2 * k + 1))⁻¹
      = x * (x ^ (2 * k) * g * (x ^ (2 * k))⁻¹) * x⁻¹ := by rw [pow_succ']; group
    _ = g⁻¹ := by rw [h.pow_two_mul_right k, isReversingElem_iff.mp h]

/-- Group homomorphisms preserve the reversing relation. -/
theorem IsReversingElem.map {g x : G} (h : IsReversingElem g x) (f : G →* H) :
    IsReversingElem (f g) (f x) := by
  rw [isReversingElem_iff, ← map_inv, ← map_mul, ← map_mul, isReversingElem_iff.mp h, map_inv]

/-- An element $g \in G$ is *real* in $G$ if $x g x^{-1} = g^{-1}$ for some $x \in G$. -/
@[expose]
def IsRealElem (g : G) : Prop := ∃ x : G, x * g * x⁻¹ = g⁻¹

/-- Definitional characterization of `PaperLib.Group.IsRealElem g`. -/
theorem isRealElem_iff {g : G} :
    IsRealElem g ↔ ∃ x : G, x * g * x⁻¹ = g⁻¹ := Iff.rfl

/-- An element $g \in G$ is real in $G$ if and only if $g$ is conjugate to $g^{-1}$ in $G$. -/
theorem isRealElem_iff_isConj {g : G} : IsRealElem g ↔ IsConj g g⁻¹ := isConj_iff.symm

/-- A chosen reversing element for a real element $g \in G$. -/
@[expose]
noncomputable def IsRealElem.reversingElem {g : G} (h : IsRealElem g) : G := h.choose

/-- Definitional formula for `PaperLib.Group.IsRealElem.reversingElem`. -/
theorem IsRealElem.reversingElem_def {g : G} (h : IsRealElem g) : h.reversingElem = h.choose := rfl

/-- The chosen reversing element `h.reversingElem` conjugates $g$ to $g^{-1}$. -/
theorem IsRealElem.reversingElem_mul_inv {g : G} (h : IsRealElem g) :
    h.reversingElem * g * h.reversingElem⁻¹ = g⁻¹ := h.choose_spec

/-- An element $g \in G$ is *strongly real* if $x^2 = 1$ and $x g x^{-1} = g^{-1}$ for some $x$. -/
@[expose]
def IsStronglyRealElem (g : G) : Prop := ∃ x : G, x ^ 2 = 1 ∧ x * g * x⁻¹ = g⁻¹

/-- Definitional characterization of `PaperLib.Group.IsStronglyRealElem g`. -/
theorem isStronglyRealElem_iff {g : G} :
    IsStronglyRealElem g ↔ ∃ x : G, x ^ 2 = 1 ∧ x * g * x⁻¹ = g⁻¹ := Iff.rfl

/-- A chosen involutory reversing element for a strongly real element $g \in G$. -/
@[expose]
noncomputable def IsStronglyRealElem.reversingInvolution {g : G} (h : IsStronglyRealElem g) : G :=
  h.choose

/-- Definitional formula for `PaperLib.Group.IsStronglyRealElem.reversingInvolution`. -/
theorem IsStronglyRealElem.reversingInvolution_def {g : G} (h : IsStronglyRealElem g) :
    h.reversingInvolution = h.choose := rfl

/-- The chosen involutory reversing element `h.reversingInvolution` has square $1$. -/
theorem IsStronglyRealElem.reversingInvolution_sq {g : G} (h : IsStronglyRealElem g) :
    h.reversingInvolution ^ 2 = 1 := h.choose_spec.1

/-- The chosen involutory reversing element `h.reversingInvolution` conjugates $g$ to $g^{-1}$. -/
theorem IsStronglyRealElem.reversingInvolution_mul_inv {g : G} (h : IsStronglyRealElem g) :
    h.reversingInvolution * g * h.reversingInvolution⁻¹ = g⁻¹ := h.choose_spec.2

/-- Every strongly real element of $G$ is real in $G$. -/
theorem IsStronglyRealElem.isRealElem {g : G} (h : IsStronglyRealElem g) : IsRealElem g :=
  ⟨h.reversingInvolution, h.reversingInvolution_mul_inv⟩

/-- Every element $g \in G$ satisfying $g^2 = 1$ is strongly real in $G$. -/
theorem isStronglyRealElem_of_sq_eq_one {g : G} (hg : g ^ 2 = 1) : IsStronglyRealElem g :=
  ⟨1, one_pow 2, by simpa using (sq_eq_one_iff_inv_eq_self.mp hg).symm⟩

/-- Every element $g \in G$ satisfying $g^2 = 1$ is real in $G$. -/
theorem isRealElem_of_sq_eq_one {g : G} (hg : g ^ 2 = 1) : IsRealElem g :=
  (isStronglyRealElem_of_sq_eq_one hg).isRealElem

/-- The identity element $1 \in G$ is strongly real in $G$. -/
@[simp] theorem isStronglyRealElem_one : IsStronglyRealElem (1 : G) :=
  isStronglyRealElem_of_sq_eq_one (one_pow 2)

/-- The identity element $1 \in G$ is real in $G$. -/
@[simp] theorem isRealElem_one : IsRealElem (1 : G) := isStronglyRealElem_one.isRealElem

/-- $g \in G$ is strongly real iff $g = a b$ for some $a, b \in G$ with $a^2 = 1$ and $b^2 = 1$. -/
theorem isStronglyRealElem_iff_exists_mul_sq_eq_one {g : G} :
    IsStronglyRealElem g ↔ ∃ a b : G, a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ g = a * b := by
  refine ⟨fun ⟨x, hx2, hxg⟩ ↦ ⟨x, x * g, hx2, ?_, by rw [← mul_assoc, ← sq, hx2, one_mul]⟩,
    fun ⟨a, b, ha2, hb2, hg⟩ ↦ hg ▸ ⟨a, ha2, ?_⟩⟩
  · calc (x * g) ^ 2 = (x * g * x⁻¹) * g := by rw [sq, sq_eq_one_iff_inv_eq_self.mp hx2]; group
      _ = 1 := by rw [hxg, inv_mul_cancel]
  · calc a * (a * b) * a⁻¹ = a ^ 2 * b * a := by rw [sq_eq_one_iff_inv_eq_self.mp ha2, sq]; group
      _ = (a * b)⁻¹ := by
        rw [ha2, one_mul, mul_inv_rev, sq_eq_one_iff_inv_eq_self.mp ha2,
          sq_eq_one_iff_inv_eq_self.mp hb2]

/-- Group homomorphisms preserve real elements. -/
theorem IsRealElem.map {g : G} (h : IsRealElem g) (f : G →* H) : IsRealElem (f g) :=
  ⟨f h.reversingElem, IsReversingElem.map h.reversingElem_mul_inv f⟩

/-- Group homomorphisms preserve strongly real elements. -/
theorem IsStronglyRealElem.map {g : G} (h : IsStronglyRealElem g) (f : G →* H) :
    IsStronglyRealElem (f g) := ⟨f h.reversingInvolution,
  by rw [← map_pow, h.reversingInvolution_sq, map_one],
  IsReversingElem.map h.reversingInvolution_mul_inv f⟩

/-- Group isomorphisms preserve and reflect real elements. -/
theorem isRealElem_map_iff (e : G ≃* H) {g : G} : IsRealElem (e g) ↔ IsRealElem g :=
  ⟨fun h ↦ by simpa using h.map e.symm.toMonoidHom, (·.map e.toMonoidHom)⟩

/-- Group isomorphisms preserve and reflect strongly real elements. -/
theorem isStronglyRealElem_map_iff (e : G ≃* H) {g : G} :
    IsStronglyRealElem (e g) ↔ IsStronglyRealElem g :=
  ⟨fun h ↦ by simpa using h.map e.symm.toMonoidHom, (·.map e.toMonoidHom)⟩

/-- Reality in $G$ is invariant under conjugation by any element $y \in G$. -/
theorem isRealElem_conj_iff (y g : G) : IsRealElem (y * g * y⁻¹) ↔ IsRealElem g :=
  isRealElem_map_iff (MulAut.conj y)

/-- Strong reality in $G$ is invariant under conjugation by $y \in G$. -/
theorem isStronglyRealElem_conj_iff (y g : G) :
    IsStronglyRealElem (y * g * y⁻¹) ↔ IsStronglyRealElem g :=
  isStronglyRealElem_map_iff (MulAut.conj y)

/-- Reality in $G$ is preserved across conjugacy in $G$. -/
theorem IsRealElem.of_isConj {g₁ g₂ : G} (h : IsRealElem g₁) (hc : IsConj g₁ g₂) : IsRealElem g₂ :=
  let ⟨y, hy⟩ := isConj_iff.mp hc; hy ▸ (isRealElem_conj_iff y g₁).mpr h

/-- Strong reality in $G$ is preserved across conjugacy in $G$. -/
theorem IsStronglyRealElem.of_isConj {g₁ g₂ : G} (h : IsStronglyRealElem g₁) (hc : IsConj g₁ g₂) :
    IsStronglyRealElem g₂ :=
  let ⟨y, hy⟩ := isConj_iff.mp hc; hy ▸ (isStronglyRealElem_conj_iff y g₁).mpr h

/-- The inverse of a real element is real. -/
theorem IsRealElem.inv {g : G} (h : IsRealElem g) : IsRealElem g⁻¹ :=
  ⟨_, IsReversingElem.inv_left h.reversingElem_mul_inv⟩

/-- An element $g^{-1} \in G$ is real if and only if $g$ is real. -/
@[simp] theorem isRealElem_inv_iff {g : G} : IsRealElem g⁻¹ ↔ IsRealElem g :=
  ⟨fun h ↦ inv_inv g ▸ h.inv, IsRealElem.inv⟩

/-- The inverse of a strongly real element is strongly real. -/
theorem IsStronglyRealElem.inv {g : G} (h : IsStronglyRealElem g) : IsStronglyRealElem g⁻¹ :=
  ⟨_, h.reversingInvolution_sq, IsReversingElem.inv_left h.reversingInvolution_mul_inv⟩

/-- $g^{-1} \in G$ is strongly real if and only if $g$ is strongly real. -/
@[simp] theorem isStronglyRealElem_inv_iff {g : G} :
    IsStronglyRealElem g⁻¹ ↔ IsStronglyRealElem g :=
  ⟨fun h ↦ inv_inv g ▸ h.inv, IsStronglyRealElem.inv⟩

/-- Any natural-number power of a real element is real. -/
theorem IsRealElem.pow {g : G} (h : IsRealElem g) (n : ℕ) : IsRealElem (g ^ n) :=
  ⟨_, IsReversingElem.pow_left h.reversingElem_mul_inv n⟩

/-- Any integer power of a real element is real. -/
theorem IsRealElem.zpow {g : G} (h : IsRealElem g) (n : ℤ) : IsRealElem (g ^ n) :=
  ⟨_, IsReversingElem.zpow_left h.reversingElem_mul_inv n⟩

/-- Any natural-number power of a strongly real element is strongly real. -/
theorem IsStronglyRealElem.pow {g : G} (h : IsStronglyRealElem g) (n : ℕ) :
    IsStronglyRealElem (g ^ n) :=
  ⟨_, h.reversingInvolution_sq, IsReversingElem.pow_left h.reversingInvolution_mul_inv n⟩

/-- Any integer power of a strongly real element is strongly real. -/
theorem IsStronglyRealElem.zpow {g : G} (h : IsStronglyRealElem g) (n : ℤ) :
    IsStronglyRealElem (g ^ n) :=
  ⟨_, h.reversingInvolution_sq, IsReversingElem.zpow_left h.reversingInvolution_mul_inv n⟩

end Group

namespace Prod

/-- An element of $G \times H$ is real if and only if both coordinates are real. -/
theorem isRealElem_iff {p : G × H} :
    Group.IsRealElem p ↔ Group.IsRealElem p.1 ∧ Group.IsRealElem p.2 :=
  ⟨fun ⟨⟨x, y⟩, h⟩ ↦ ⟨⟨x, congrArg (·.1) h⟩, ⟨y, congrArg (·.2) h⟩⟩,
    fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ ⟨(x, y), congrArg₂ (·, ·) hx hy⟩⟩

/-- An element of $G \times H$ is strongly real iff both coordinates are strongly real. -/
theorem isStronglyRealElem_iff {p : G × H} :
    Group.IsStronglyRealElem p ↔ Group.IsStronglyRealElem p.1 ∧ Group.IsStronglyRealElem p.2 :=
  ⟨fun ⟨⟨x, y⟩, h2, h⟩ ↦ ⟨⟨x, congrArg (·.1) h2, congrArg (·.1) h⟩,
    ⟨y, congrArg (·.2) h2, congrArg (·.2) h⟩⟩,
    fun ⟨⟨x, hx2, hx⟩, ⟨y, hy2, hy⟩⟩ ↦
      ⟨(x, y), congrArg₂ (·, ·) hx2 hy2, congrArg₂ (·, ·) hx hy⟩⟩

end Prod

namespace Pi

/-- An element of $\prod_i K_i$ is real iff every coordinate is real. -/
theorem isRealElem_iff {ι : Type*} {K : ι → Type*} [∀ i, Group (K i)] {f : ∀ i, K i} :
    Group.IsRealElem f ↔ ∀ i, Group.IsRealElem (f i) :=
  ⟨fun ⟨x, hx⟩ i ↦ ⟨x i, congr_fun hx i⟩,
    fun h ↦ ⟨(h · |>.reversingElem), funext (h · |>.reversingElem_mul_inv)⟩⟩

/-- An element of $\prod_i K_i$ is strongly real iff every coordinate is strongly real. -/
theorem isStronglyRealElem_iff {ι : Type*} {K : ι → Type*} [∀ i, Group (K i)]
    {f : ∀ i, K i} : Group.IsStronglyRealElem f ↔ ∀ i, Group.IsStronglyRealElem (f i) :=
  ⟨fun ⟨x, hx2, hx⟩ i ↦ ⟨x i, congr_fun hx2 i, congr_fun hx i⟩, fun h ↦
    ⟨(h · |>.reversingInvolution), funext (h · |>.reversingInvolution_sq),
      funext (h · |>.reversingInvolution_mul_inv)⟩⟩

end Pi

namespace Group

private lemma pow_natCard_eq_one [Finite G] (g : G) : g ^ Nat.card G = 1 := by
  cases nonempty_fintype G; rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one

private lemma eq_one_of_sq_eq_one_of_odd_pow_eq_one {g : G} (hsq : g ^ 2 = 1) {n : ℕ} (hn : Odd n)
    (hpow : g ^ n = 1) : g = 1 := by
  obtain ⟨k, rfl⟩ := hn
  calc g = (g ^ 2) ^ k * g := by rw [hsq, one_pow, one_mul]
    _ = 1 := by rw [← pow_mul, ← pow_succ, hpow]

/-- In a finite group $G$ of odd cardinality, $g \in G$ is real iff $g = 1$. -/
theorem isRealElem_iff_eq_one_of_odd_card [Finite G] (hodd : Odd (Nat.card G)) {g : G} :
    IsRealElem g ↔ g = 1 := ⟨fun ⟨x, hx⟩ ↦ eq_one_of_sq_eq_one_of_odd_pow_eq_one
  (isReversingElem_one_right_iff.mp (pow_natCard_eq_one x ▸ IsReversingElem.odd_pow_right hx hodd))
  hodd (pow_natCard_eq_one g), fun hg ↦ hg ▸ isRealElem_one⟩

/-- In a finite group $G$ of odd cardinality, $g \in G$ is strongly real iff $g = 1$. -/
theorem isStronglyRealElem_iff_eq_one_of_odd_card [Finite G] (hodd : Odd (Nat.card G)) {g : G} :
    IsStronglyRealElem g ↔ g = 1 :=
  ⟨(isRealElem_iff_eq_one_of_odd_card hodd).mp ∘ IsStronglyRealElem.isRealElem,
    fun hg ↦ hg ▸ isStronglyRealElem_one⟩

end Group

end ReversingAndRealElements

namespace Group

section AbelianAndExamples

/-- In an abelian group $A$, an element $a \in A$ is real if and only if $a^2 = 1$. -/
theorem isRealElem_iff_sq_eq_one {A : Type*} [CommGroup A] {a : A} : IsRealElem a ↔ a ^ 2 = 1 :=
  ⟨fun ⟨_, hx⟩ ↦ sq_eq_one_iff_inv_eq_self.mpr
    (by simpa [mul_comm, mul_assoc] using hx : a = a⁻¹).symm, isRealElem_of_sq_eq_one⟩

/-- In an abelian group $A$, an element $a \in A$ is strongly real if and only if $a^2 = 1$. -/
theorem isStronglyRealElem_iff_sq_eq_one {A : Type*} [CommGroup A] {a : A} :
    IsStronglyRealElem a ↔ a ^ 2 = 1 :=
  ⟨isRealElem_iff_sq_eq_one.mp ∘ IsStronglyRealElem.isRealElem, isStronglyRealElem_of_sq_eq_one⟩

/-- In $\mathfrak{S}_3$, the $3$-cycle $(0\,1)(1\,2)$ is strongly real. -/
theorem isStronglyRealElem_perm_fin_three_cycle :
    IsStronglyRealElem (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) :=
  isStronglyRealElem_iff_exists_mul_sq_eq_one.mpr ⟨Equiv.swap 0 1, Equiv.swap 1 2,
    by rw [sq, Equiv.swap_mul_self], by rw [sq, Equiv.swap_mul_self], rfl⟩

/-- In $\mathfrak{S}_3$, the $3$-cycle $(0\,1)(1\,2)$ has order $3$. -/
theorem orderOf_perm_fin_three_cycle :
    orderOf (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 3 := by
  refine orderOf_eq_iff (by norm_num) |>.mpr ⟨by ext i; fin_cases i <;> decide, fun m hm3 hm0 ↦ ?_⟩
  interval_cases m <;> exact fun h ↦ absurd (Equiv.Perm.ext_iff.mp h 0) (by decide)

/-- Witness of a nontrivial group and distinct elements $g \ne x$ such that $x$ reverses $g$. -/
theorem exists_nontrivial_isReversingElem_ne :
    ∃ (G : Type) (instG : Group G), @Nontrivial G ∧
      ∃ g x : G, g ≠ x ∧ @IsReversingElem G instG g x :=
  ⟨Equiv.Perm (Fin 3), inferInstance, inferInstance,
    Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 0 1,
    fun h ↦ absurd (Equiv.Perm.ext_iff.mp h 2) (by decide),
    isReversingElem_iff.mpr (by ext i; fin_cases i <;> decide)⟩

/-- Witness of a nontrivial group and distinct elements $g \ne x$ where $x$ does not reverse $g$. -/
theorem exists_nontrivial_not_isReversingElem_ne :
    ∃ (G : Type) (instG : Group G), @Nontrivial G ∧
      ∃ g x : G, g ≠ x ∧ ¬ @IsReversingElem G instG g x :=
  ⟨Equiv.Perm (Fin 3), inferInstance, inferInstance, Equiv.swap 0 1 * Equiv.swap 1 2, 1,
    fun h ↦ absurd (Equiv.Perm.ext_iff.mp h 0) (by decide),
    mt isReversingElem_one_right_iff.mp fun h2 ↦ absurd (Equiv.Perm.ext_iff.mp h2 0) (by decide)⟩

/-- In $\mathrm{Multiplicative}(\mathbb{Z}/3\mathbb{Z})$, the generator of $1$ is not real. -/
theorem not_isRealElem_multiplicative_zmod_three :
    ¬ IsRealElem (Multiplicative.ofAdd (1 : ZMod 3)) := by
  rw [isRealElem_iff_eq_one_of_odd_card ⟨1, by rw [Nat.card_eq_fintype_card]; decide⟩]; decide

/-- Witness of a nontrivial group containing a non-real element. -/
theorem exists_nontrivial_not_isRealElem :
    ∃ (G : Type) (instG : Group G), @Nontrivial G ∧ ∃ g : G, ¬ @IsRealElem G instG g :=
  ⟨Multiplicative (ZMod 3), inferInstance, ⟨⟨1, Multiplicative.ofAdd 1, by decide⟩⟩,
    Multiplicative.ofAdd 1, not_isRealElem_multiplicative_zmod_three⟩

private lemma quaternionGroup_a_inv {n : ℕ} (i : ZMod (2 * n)) :
    (QuaternionGroup.a i : QuaternionGroup n)⁻¹ = QuaternionGroup.a (-i) :=
  inv_eq_of_mul_eq_one_right ((QuaternionGroup.a_mul_a i (-i)).trans
    ((congrArg QuaternionGroup.a (add_neg_cancel i)).trans QuaternionGroup.a_zero))

/-- In $Q_8$ (`QuaternionGroup` at $2$), `QuaternionGroup.a` at $1$ is real. -/
theorem isRealElem_quaternionGroup_a_one :
    IsRealElem (QuaternionGroup.a 1 : QuaternionGroup 2) := by
  refine ⟨QuaternionGroup.xa 0, ?_⟩
  have hxa_inv : (QuaternionGroup.xa 0 : QuaternionGroup 2)⁻¹ = QuaternionGroup.xa 2 :=
    inv_eq_of_mul_eq_one_right ((QuaternionGroup.xa_mul_xa 0 2).trans
      ((congrArg QuaternionGroup.a (by decide)).trans QuaternionGroup.a_zero))
  rw [quaternionGroup_a_inv, hxa_inv, QuaternionGroup.xa_mul_a, QuaternionGroup.xa_mul_xa]
  exact congrArg QuaternionGroup.a (by decide)

/-- In $Q_8$ (`QuaternionGroup` at $2$), `QuaternionGroup.a` at $1$ is not strongly real. -/
theorem not_isStronglyRealElem_quaternionGroup_a_one :
    ¬ IsStronglyRealElem (QuaternionGroup.a 1 : QuaternionGroup 2) := by
  rintro ⟨u, hu2, hur⟩
  rcases u with i | i
  · have hcomm : (QuaternionGroup.a i : QuaternionGroup 2) * QuaternionGroup.a 1 *
        (QuaternionGroup.a i)⁻¹ = QuaternionGroup.a 1 := by
      rw [quaternionGroup_a_inv, QuaternionGroup.a_mul_a, QuaternionGroup.a_mul_a]; congr 1; ring
    rw [hcomm, quaternionGroup_a_inv] at hur
    injection hur with h1; exact absurd h1 (by decide)
  · rw [QuaternionGroup.xa_sq, ← QuaternionGroup.a_zero] at hu2
    injection hu2 with h2; exact absurd h2 (by decide)

/-- Witness of a nontrivial group with a real element that is not strongly real. -/
theorem exists_nontrivial_isRealElem_not_isStronglyRealElem :
    ∃ (G : Type) (instG : Group G), @Nontrivial G ∧
      ∃ g : G, @IsRealElem G instG g ∧ ¬ @IsStronglyRealElem G instG g :=
  ⟨QuaternionGroup 2, inferInstance, inferInstance, QuaternionGroup.a 1,
    isRealElem_quaternionGroup_a_one, not_isStronglyRealElem_quaternionGroup_a_one⟩

end AbelianAndExamples

section ReversingSubgroup

variable {G : Type*} [Group G]

private lemma mem_centralizer_singleton_iff_conj_eq {g x : G} :
    x ∈ Subgroup.centralizer {g} ↔ x * g * x⁻¹ = g := by
  rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, mul_inv_eq_iff_eq_mul]

/-- The *reversing subgroup* $R_G(g) = \{x \in G \mid x g x^{-1} = g \lor x g x^{-1} = g^{-1}\}$. -/
@[expose]
def reversingSubgroup (g : G) : Subgroup G where
  carrier := {x : G | x * g * x⁻¹ = g ∨ x * g * x⁻¹ = g⁻¹}
  mul_mem' {x y} hx hy := by
    have hxy : (x * y) * g * (x * y)⁻¹ = x * (y * g * y⁻¹) * x⁻¹ := by group
    rcases hy with hy1 | hy2 <;> rcases hx with hx1 | hx2
    · exact Or.inl (by rw [hxy, hy1, hx1])
    · exact Or.inr (by rw [hxy, hy1, hx2])
    · exact Or.inr (by rw [hxy, hy2, ← conj_inv, hx1])
    · exact Or.inl (by rw [hxy, hy2, ← conj_inv, hx2, inv_inv])
  one_mem' := Or.inl (by simp)
  inv_mem' {x} hx := hx.elim (fun hx1 ↦ Or.inl <| by
      calc x⁻¹ * g * (x⁻¹)⁻¹ = x⁻¹ * (x * g * x⁻¹) * x := by rw [hx1]; group
        _ = g := by group)
    (Or.inr ∘ IsReversingElem.inv_right)

/-- Definitional carrier formula for `PaperLib.Group.reversingSubgroup g`. -/
theorem reversingSubgroup_def (g : G) :
    (reversingSubgroup g : Set G) = {x : G | x * g * x⁻¹ = g ∨ x * g * x⁻¹ = g⁻¹} := rfl

/-- Membership criterion for the reversing subgroup `PaperLib.Group.reversingSubgroup g`. -/
@[simp, grind =] theorem mem_reversingSubgroup_iff {g x : G} :
    x ∈ reversingSubgroup g ↔ x * g * x⁻¹ = g ∨ x * g * x⁻¹ = g⁻¹ := Iff.rfl

/-- The singleton centralizer $C_G(\{g\})$ is contained in the reversing subgroup $R_G(g)$. -/
theorem centralizer_singleton_le_reversingSubgroup (g : G) :
    Subgroup.centralizer {g} ≤ reversingSubgroup g :=
  fun _ hx ↦ Or.inl (mem_centralizer_singleton_iff_conj_eq.mp hx)

/-- The centralizer $C_G(\{g\})$, viewed as a subgroup of $R_G(g)$, is normal in $R_G(g)$. -/
instance normal_centralizer_subgroupOf_reversingSubgroup (g : G) :
    ((Subgroup.centralizer {g}).subgroupOf (reversingSubgroup g)).Normal where
  conj_mem c hc x := by
    rw [Subgroup.mem_subgroupOf, mem_centralizer_singleton_iff_conj_eq] at hc ⊢
    rw [show ((x * c * x⁻¹ : reversingSubgroup g) : G) * g *
        ((x * c * x⁻¹ : reversingSubgroup g) : G)⁻¹ =
        (x : G) * ((c : G) * ((x : G)⁻¹ * g * (x : G)) * (c : G)⁻¹) * (x : G)⁻¹ by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group]
    rcases x.prop with hx1 | hx2
    · rw [show (x : G)⁻¹ * g * (x : G) = g by
        calc (x : G)⁻¹ * g * (x : G) = (x : G)⁻¹ * ((x : G) * g * (x : G)⁻¹) * (x : G) := by
              rw [hx1]
          _ = g := by group, hc, hx1]
    · rw [IsReversingElem.inv_mul_self hx2, ← conj_inv, hc, ← conj_inv, hx2, inv_inv]

/-- The index $[R_G(g) : C_G(\{g\})]$ divides $2$. -/
theorem index_centralizer_subgroupOf_reversingSubgroup_dvd_two (g : G) :
    ((Subgroup.centralizer {g}).subgroupOf (reversingSubgroup g)).index ∣ 2 := by
  rw [Subgroup.index_dvd_two_iff]
  have hmem {u : reversingSubgroup g} (hu : (u : G) * g * (u : G)⁻¹ = g) :
      u ∈ (Subgroup.centralizer {g}).subgroupOf (reversingSubgroup g) :=
    Subgroup.mem_subgroupOf.mpr (mem_centralizer_singleton_iff_conj_eq.mpr hu)
  by_cases hr : IsRealElem g
  · refine ⟨⟨hr.reversingElem, Or.inr hr.reversingElem_mul_inv⟩,
      fun b ↦ b.prop.elim (Or.inr ∘ hmem) fun hb2 ↦ Or.inl (hmem ?_)⟩
    calc ((b : G) * hr.reversingElem) * g * ((b : G) * hr.reversingElem)⁻¹
        = (b : G) * (hr.reversingElem * g * hr.reversingElem⁻¹) * (b : G)⁻¹ := by group
      _ = g := by rw [hr.reversingElem_mul_inv, ← conj_inv, hb2, inv_inv]
  · exact ⟨1, fun b ↦ b.prop.elim (Or.inr ∘ hmem) fun hb2 ↦ False.elim (hr ⟨b, hb2⟩)⟩

/-- The index $[R_G(g) : C_G(\{g\})]$ is at most $2$. -/
theorem index_centralizer_subgroupOf_reversingSubgroup_le_two (g : G) :
    ((Subgroup.centralizer {g}).subgroupOf (reversingSubgroup g)).index ≤ 2 :=
  Nat.le_of_dvd (by norm_num) (index_centralizer_subgroupOf_reversingSubgroup_dvd_two g)

/-- $R_G(g) = C_G(\{g\})$ if and only if $g$ is not real in $G$ or $g^2 = 1$. -/
theorem reversingSubgroup_eq_centralizer_iff (g : G) :
    reversingSubgroup g = Subgroup.centralizer {g} ↔ ¬ IsRealElem g ∨ g ^ 2 = 1 := by
  refine ⟨fun heq ↦ ?_, fun h ↦
    le_antisymm (fun x hx ↦ ?_) (centralizer_singleton_le_reversingSubgroup g)⟩
  · by_cases hr : IsRealElem g
    · obtain ⟨x, hx⟩ := hr
      exact Or.inr (sq_eq_one_iff_inv_eq_self.mpr
        (hx.symm.trans (mem_centralizer_singleton_iff_conj_eq.mp (heq ▸ Or.inr hx))))
    · exact Or.inl hr
  · exact hx.elim mem_centralizer_singleton_iff_conj_eq.mpr fun hx2 ↦
      h.elim (fun hnr ↦ False.elim (hnr ⟨x, hx2⟩)) fun hsq ↦
        mem_centralizer_singleton_iff_conj_eq.mpr (hx2.trans (sq_eq_one_iff_inv_eq_self.mp hsq))

/-- $[R_G(g) : C_G(\{g\})] = 1$ if and only if $g$ is not real in $G$ or $g^2 = 1$. -/
theorem index_centralizer_subgroupOf_reversingSubgroup_eq_one_iff (g : G) :
    ((Subgroup.centralizer {g}).subgroupOf (reversingSubgroup g)).index = 1 ↔
      ¬ IsRealElem g ∨ g ^ 2 = 1 := by
  rw [Subgroup.index_eq_one, Subgroup.subgroupOf_eq_top, ← reversingSubgroup_eq_centralizer_iff]
  exact ⟨fun h ↦ le_antisymm h (centralizer_singleton_le_reversingSubgroup g), fun h ↦ h.le⟩

/-- $[R_G(g) : C_G(\{g\})] = 2$ if and only if $g$ is real in $G$ and $g^2 \ne 1$. -/
theorem index_centralizer_subgroupOf_reversingSubgroup_eq_two_iff (g : G) :
    ((Subgroup.centralizer {g}).subgroupOf (reversingSubgroup g)).index = 2 ↔
      IsRealElem g ∧ g ^ 2 ≠ 1 := by
  have hdvd := index_centralizer_subgroupOf_reversingSubgroup_dvd_two g
  have hle := index_centralizer_subgroupOf_reversingSubgroup_le_two g
  have hne0 : ((Subgroup.centralizer {g}).subgroupOf (reversingSubgroup g)).index ≠ 0 :=
    fun h0 ↦ by rw [h0] at hdvd; norm_num at hdvd
  rw [show ((Subgroup.centralizer {g}).subgroupOf (reversingSubgroup g)).index = 2 ↔
      ((Subgroup.centralizer {g}).subgroupOf (reversingSubgroup g)).index ≠ 1 by omega,
    Ne, index_centralizer_subgroupOf_reversingSubgroup_eq_one_iff]; tauto

/-- When $g^2 \ne 1$, $R_G(g) \setminus C_G(\{g\})$ equals the set of reversing elements for $g$. -/
theorem reversingSubgroup_sdiff_centralizer_eq {g : G} (hsq : g ^ 2 ≠ 1) :
    (reversingSubgroup g : Set G) \ (Subgroup.centralizer {g} : Set G) =
      {x : G | IsReversingElem g x} := by
  ext x; simp only [Set.mem_sdiff, SetLike.mem_coe, mem_reversingSubgroup_iff,
    mem_centralizer_singleton_iff_conj_eq, Set.mem_ofPred, isReversingElem_iff]
  exact ⟨fun ⟨h, hnot⟩ ↦ h.resolve_left hnot,
    fun hx ↦ ⟨Or.inr hx, fun hg ↦ mt sq_eq_one_iff_inv_eq_self.mpr hsq (hx.symm.trans hg)⟩⟩

/-- For any reversing element $x_0$ of $g$, reversing elements form the coset $x_0 C_G(\{g\})$. -/
theorem setOf_isReversingElem_eq_leftCoset {g x₀ : G} (hx₀ : IsReversingElem g x₀) :
    {x : G | IsReversingElem g x} = (fun c ↦ x₀ * c) '' (Subgroup.centralizer {g} : Set G) := by
  ext x
  simp only [Set.mem_ofPred, isReversingElem_iff, Set.mem_image, SetLike.mem_coe,
    mem_centralizer_singleton_iff_conj_eq]
  refine ⟨fun hx ↦ ⟨x₀⁻¹ * x, ?_, by group⟩, fun ⟨c, hc, hxc⟩ ↦ hxc ▸ ?_⟩
  · calc (x₀⁻¹ * x) * g * (x₀⁻¹ * x)⁻¹ = x₀⁻¹ * (x * g * x⁻¹) * x₀ := by group
      _ = (x₀⁻¹ * g * x₀)⁻¹ := by rw [hx]; group
      _ = g := by rw [hx₀.inv_mul_self, inv_inv]
  · calc (x₀ * c) * g * (x₀ * c)⁻¹ = x₀ * (c * g * c⁻¹) * x₀⁻¹ := by group
      _ = g⁻¹ := by rw [hc, isReversingElem_iff.mp hx₀]

/-- When $g \in G$ is real and $g^2 \ne 1$, $|R_G(g)| = 2 \, |C_G(\{g\})|$. -/
theorem card_reversingSubgroup_eq_two_mul {g : G} (hr : IsRealElem g) (hsq : g ^ 2 ≠ 1) :
    Nat.card (reversingSubgroup g) = 2 * Nat.card (Subgroup.centralizer {g}) := by
  let C := (Subgroup.centralizer {g}).subgroupOf (reversingSubgroup g)
  rw [← C.index_mul_card,
    (index_centralizer_subgroupOf_reversingSubgroup_eq_two_iff g).mpr ⟨hr, hsq⟩, Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe (centralizer_singleton_le_reversingSubgroup g)).toEquiv]

/-- For normal $N \trianglelefteq G$ of finite odd index, $h \in N$ is real in $N$ iff in $G$. -/
theorem isRealElem_subtype_mk_iff_of_odd_index {N : Subgroup G} [N.Normal] [Finite (G ⧸ N)]
    (hodd : Odd (Nat.card (G ⧸ N))) {h : G} (hh : h ∈ N) :
    IsRealElem (⟨h, hh⟩ : N) ↔ IsRealElem h := by
  refine ⟨fun hr ↦ by simpa using hr.map N.subtype, fun ⟨x, hx⟩ ↦ ⟨⟨x ^ Nat.card (G ⧸ N), ?_⟩,
    Subtype.ext (by simpa using isReversingElem_iff.mp (IsReversingElem.odd_pow_right hx hodd))⟩⟩
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
  exact pow_natCard_eq_one (QuotientGroup.mk (s := N) x)

/-- For normal $N \trianglelefteq G$ of odd index, strong reality of $h \in N$ agrees with $G$. -/
theorem isStronglyRealElem_subtype_mk_iff_of_odd_index {N : Subgroup G} [N.Normal]
    [Finite (G ⧸ N)] (hodd : Odd (Nat.card (G ⧸ N))) {h : G} (hh : h ∈ N) :
    IsStronglyRealElem (⟨h, hh⟩ : N) ↔ IsStronglyRealElem h := by
  refine ⟨fun hr ↦ by simpa using hr.map N.subtype, fun ⟨x, hx2, hx⟩ ↦ ?_⟩
  have hq1 : QuotientGroup.mk (s := N) x = 1 := eq_one_of_sq_eq_one_of_odd_pow_eq_one
    (by rw [← QuotientGroup.mk_pow, hx2, QuotientGroup.mk_one]) hodd
    (pow_natCard_eq_one (QuotientGroup.mk (s := N) x))
  exact ⟨⟨x, (QuotientGroup.eq_one_iff x).mp hq1⟩,
    Subtype.ext (by simpa using hx2), Subtype.ext (by simpa using hx)⟩

end ReversingSubgroup

end Group

section RealConjClasses

namespace ConjClasses

variable {G H : Type*} [Group G] [Group H]

/-- `ConjClasses.mk` at $g$ satisfies `TauCeti.IsRealClass` iff `PaperLib.Group.IsRealElem` holds
for $g$. -/
theorem isRealClass_mk_iff_isRealElem {g : G} :
    TauCeti.IsRealClass (ConjClasses.mk g) ↔ Group.IsRealElem g :=
  TauCeti.isRealClass_mk_iff.trans Group.isRealElem_iff_isConj.symm

/-- Group homomorphisms map real conjugacy classes to real conjugacy classes. -/
theorem isRealClass_map {c : ConjClasses G} (hc : TauCeti.IsRealClass c) (f : G →* H) :
    TauCeti.IsRealClass (ConjClasses.map f c) := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
  exact isRealClass_mk_iff_isRealElem.mpr ((isRealClass_mk_iff_isRealElem.mp hc).map f)

/-- `MulEquiv.conjClassesEquiv` preserves and reflects real conjugacy classes. -/
theorem isRealClass_conjClassesEquiv_iff (e : G ≃* H) {c : ConjClasses G} :
    TauCeti.IsRealClass (e.conjClassesEquiv c) ↔ TauCeti.IsRealClass c := by
  rw [TauCeti.isRealClass_iff_inv_eq, TauCeti.isRealClass_iff_inv_eq, ← e.conjClassesEquiv_inv,
    Equiv.apply_eq_iff_eq]

/-- A conjugacy class $c \in \mathrm{Cl}(G)$ is *strongly real* if it has a strongly real member. -/
@[expose]
def IsStronglyReal (c : ConjClasses G) : Prop :=
  ∃ g : G, ConjClasses.mk g = c ∧ Group.IsStronglyRealElem g

/-- Definitional characterization of `PaperLib.ConjClasses.IsStronglyReal`. -/
theorem isStronglyReal_iff {c : ConjClasses G} :
    IsStronglyReal c ↔ ∃ g : G, ConjClasses.mk g = c ∧ Group.IsStronglyRealElem g := Iff.rfl

/-- `ConjClasses.mk g` is strongly real if and only if $g$ is strongly real in $G$. -/
@[simp, grind =] theorem isStronglyReal_mk_iff {g : G} :
    IsStronglyReal (ConjClasses.mk g) ↔ Group.IsStronglyRealElem g :=
  ⟨fun ⟨_, hmk, hreal⟩ ↦ hreal.of_isConj (ConjClasses.mk_eq_mk_iff_isConj.mp hmk),
    fun h ↦ ⟨g, rfl, h⟩⟩

/-- Every strongly real conjugacy class is real (`TauCeti.IsRealClass`). -/
theorem IsStronglyReal.isRealClass {c : ConjClasses G} (h : IsStronglyReal c) :
    TauCeti.IsRealClass c := by
  obtain ⟨g, rfl, hg⟩ := h; exact isRealClass_mk_iff_isRealElem.mpr hg.isRealElem

/-- Group homomorphisms map strongly real conjugacy classes to strongly real conjugacy classes. -/
theorem IsStronglyReal.map {c : ConjClasses G} (hc : IsStronglyReal c) (f : G →* H) :
    IsStronglyReal (ConjClasses.map f c) := by
  obtain ⟨g, rfl, hg⟩ := hc; simp [hg.map f]

/-- `MulEquiv.conjClassesEquiv` preserves and reflects strongly real conjugacy classes. -/
theorem isStronglyReal_conjClassesEquiv_iff (e : G ≃* H) {c : ConjClasses G} :
    IsStronglyReal (e.conjClassesEquiv c) ↔ IsStronglyReal c := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c; simp [Group.isStronglyRealElem_map_iff e]

/-- Canonical bijection between real conjugacy classes induced by $e : G \simeq_* H$. -/
@[expose]
def realMapEquiv (e : G ≃* H) :
    {c : ConjClasses G // TauCeti.IsRealClass c} ≃ {c : ConjClasses H // TauCeti.IsRealClass c} :=
  e.conjClassesEquiv.subtypeEquiv fun _ ↦ (isRealClass_conjClassesEquiv_iff e).symm

/-- Definitional formula for `PaperLib.ConjClasses.realMapEquiv`. -/
theorem realMapEquiv_def (e : G ≃* H) : realMapEquiv e =
    e.conjClassesEquiv.subtypeEquiv fun _ ↦ (isRealClass_conjClassesEquiv_iff e).symm := rfl

/-- Underlying conjugacy class of `PaperLib.ConjClasses.realMapEquiv e c`. -/
@[simp, grind =] theorem realMapEquiv_apply (e : G ≃* H)
    (c : {c : ConjClasses G // TauCeti.IsRealClass c}) :
    (realMapEquiv e c : ConjClasses H) = e.conjClassesEquiv c.val := rfl

/-- Underlying conjugacy class of `(PaperLib.ConjClasses.realMapEquiv e).symm d`. -/
@[simp, grind =] theorem realMapEquiv_symm_apply (e : G ≃* H)
    (d : {c : ConjClasses H // TauCeti.IsRealClass c}) :
    ((realMapEquiv e).symm d : ConjClasses G) = e.conjClassesEquiv.symm d.val := rfl

/-- `PaperLib.ConjClasses.realMapEquiv` commutes with taking inverses of group isomorphisms. -/
@[simp, grind =] theorem realMapEquiv_symm (e : G ≃* H) :
    realMapEquiv e.symm = (realMapEquiv e).symm := by ext d; simp

/-- Canonical bijection between strongly real conjugacy classes induced by $e : G \simeq_* H$. -/
@[expose]
def stronglyRealMapEquiv (e : G ≃* H) :
    {c : ConjClasses G // IsStronglyReal c} ≃ {c : ConjClasses H // IsStronglyReal c} :=
  e.conjClassesEquiv.subtypeEquiv fun _ ↦ (isStronglyReal_conjClassesEquiv_iff e).symm

/-- Definitional formula for `PaperLib.ConjClasses.stronglyRealMapEquiv`. -/
theorem stronglyRealMapEquiv_def (e : G ≃* H) : stronglyRealMapEquiv e =
    e.conjClassesEquiv.subtypeEquiv fun _ ↦ (isStronglyReal_conjClassesEquiv_iff e).symm := rfl

/-- Underlying conjugacy class of `PaperLib.ConjClasses.stronglyRealMapEquiv e c`. -/
@[simp, grind =] theorem stronglyRealMapEquiv_apply (e : G ≃* H)
    (c : {c : ConjClasses G // IsStronglyReal c}) :
    (stronglyRealMapEquiv e c : ConjClasses H) = e.conjClassesEquiv c.val := rfl

/-- Underlying conjugacy class of `(PaperLib.ConjClasses.stronglyRealMapEquiv e).symm d`. -/
@[simp, grind =] theorem stronglyRealMapEquiv_symm_apply (e : G ≃* H)
    (d : {c : ConjClasses H // IsStronglyReal c}) :
    ((stronglyRealMapEquiv e).symm d : ConjClasses G) = e.conjClassesEquiv.symm d.val := rfl

/-- `PaperLib.ConjClasses.stronglyRealMapEquiv` commutes with taking inverses of group
isomorphisms. -/
@[simp, grind =] theorem stronglyRealMapEquiv_symm (e : G ≃* H) :
    stronglyRealMapEquiv e.symm = (stronglyRealMapEquiv e).symm := by ext d; simp

private lemma nontrivial_conjClasses_of_ne_one {g : G} (hg : g ≠ 1) :
    Nontrivial (ConjClasses G) := ⟨⟨ConjClasses.mk g, ConjClasses.mk 1,
  by rwa [Ne, ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left]⟩⟩

/-- Witness of a group with nontrivial conjugacy class set containing a strongly real class. -/
theorem exists_nontrivial_isStronglyReal :
    ∃ (G : Type) (instG : Group G), @Nontrivial (@ConjClasses G instG.toMonoid) ∧
      ∃ c : @ConjClasses G instG.toMonoid, @IsStronglyReal G instG c :=
  ⟨Equiv.Perm (Fin 3), inferInstance,
    nontrivial_conjClasses_of_ne_one (g := Equiv.swap 0 1)
      (fun h ↦ absurd (Equiv.Perm.ext_iff.mp h 0) (by decide)),
    ConjClasses.mk (Equiv.swap 0 1 * Equiv.swap 1 2),
    isStronglyReal_mk_iff.mpr Group.isStronglyRealElem_perm_fin_three_cycle⟩

/-- Witness of a group with nontrivial conjugacy class set containing a non-real class. -/
theorem exists_nontrivial_not_isRealClass :
    ∃ (G : Type) (instG : Group G), @Nontrivial (@ConjClasses G instG.toMonoid) ∧
      ∃ c : @ConjClasses G instG.toMonoid, ¬ @TauCeti.IsRealClass G instG c :=
  ⟨Multiplicative (ZMod 3), inferInstance,
    nontrivial_conjClasses_of_ne_one (g := Multiplicative.ofAdd 1) (by decide),
    ConjClasses.mk (Multiplicative.ofAdd (1 : ZMod 3)),
    mt isRealClass_mk_iff_isRealElem.mp Group.not_isRealElem_multiplicative_zmod_three⟩

/-- Witness of a nontrivial conjugacy class set with a real class that is not strongly real. -/
theorem exists_nontrivial_isRealClass_not_isStronglyReal :
    ∃ (G : Type) (instG : Group G), @Nontrivial (@ConjClasses G instG.toMonoid) ∧
      ∃ c : @ConjClasses G instG.toMonoid,
        @TauCeti.IsRealClass G instG c ∧ ¬ @IsStronglyReal G instG c :=
  ⟨QuaternionGroup 2, inferInstance,
    nontrivial_conjClasses_of_ne_one (g := QuaternionGroup.a 1)
      (fun h ↦ by
        rw [QuaternionGroup.one_def] at h; injection h with h1; exact absurd h1 (by decide)),
    ConjClasses.mk (QuaternionGroup.a 1),
    isRealClass_mk_iff_isRealElem.mpr Group.isRealElem_quaternionGroup_a_one,
    mt isStronglyReal_mk_iff.mp Group.not_isStronglyRealElem_quaternionGroup_a_one⟩

end ConjClasses

end RealConjClasses

section OddCentralQuotientLifting

variable {H : Type*} [Group H] {Z : Subgroup H}

namespace Group

private lemma conj_central_mul (hZ : Z ≤ Subgroup.center H) (f h : H) {z : H} (hz : z ∈ Z) :
    f * (h * z) * f⁻¹ = (f * h * f⁻¹) * z := by
  calc f * (h * z) * f⁻¹ = f * h * (z * f⁻¹) := by group
    _ = (f * h * f⁻¹) * z := by rw [(Subgroup.mem_center_iff.mp (hZ hz) f⁻¹).symm]; group

private lemma central_mul_inv (hZ : Z ≤ Subgroup.center H) (h : H) {z : H} (hz : z ∈ Z) :
    (h * z)⁻¹ = h⁻¹ * z⁻¹ := by rw [← (Subgroup.mem_center_iff.mp (hZ hz) h).symm, mul_inv_rev]

variable [Finite Z]

private lemma pow_natCard_eq_one_of_mem {z : H} (hz : z ∈ Z) : z ^ Nat.card Z = 1 :=
  congrArg Subtype.val (pow_natCard_eq_one (⟨z, hz⟩ : Z))

private lemma exists_mem_isReversingElem_mul_of_quotient_center_odd [Z.Normal]
    (hZ : Z ≤ Subgroup.center H) (hodd : Odd (Nat.card Z)) {h f : H}
    (hf : IsReversingElem (QuotientGroup.mk (s := Z) h) (QuotientGroup.mk (s := Z) f)) :
    ∃ z ∈ Z, IsReversingElem (h * z) f := by
  let c := h * (f * h * f⁻¹)
  have hcZ : c ∈ Z := (QuotientGroup.eq_one_iff c).mp <| by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      isReversingElem_iff.mp hf, mul_inv_cancel]
  obtain ⟨k, hk⟩ := hodd; let z := (c ^ (k + 1))⁻¹
  have hzZ : z ∈ Z := inv_mem (pow_mem hcZ (k + 1))
  have hc1 : c ^ (2 * k + 1) = 1 := hk ▸ pow_natCard_eq_one_of_mem hcZ
  have hcz : c * z = z⁻¹ := by
    have hsq : (c ^ (k + 1)) ^ 2 = c := by
      calc (c ^ (k + 1)) ^ 2 = c ^ ((2 * k + 1) + 1) := by
            rw [← pow_mul]; exact congrArg (c ^ ·) (by omega)
        _ = c := by rw [pow_succ, hc1, one_mul]
    calc c * z = (c ^ (k + 1)) ^ 2 * (c ^ (k + 1))⁻¹ := by rw [hsq]
      _ = z⁻¹ := by dsimp [z]; rw [sq]; group
  refine ⟨z, hzZ, ?_⟩
  rw [isReversingElem_iff, conj_central_mul hZ f h hzZ, central_mul_inv hZ h hzZ,
    show f * h * f⁻¹ = h⁻¹ * c by dsimp [c]; group, mul_assoc, hcz]

/-- For finite central $Z \le Z(H)$ of odd cardinality, if $h Z \in H / Z$ is real, then $h z$ is
real in $H$ for some $z \in Z$. -/
theorem exists_isRealElem_mul_of_quotient_center_odd [Z.Normal] (hZ : Z ≤ Subgroup.center H)
    (hodd : Odd (Nat.card Z)) {h : H} (hq : IsRealElem (QuotientGroup.mk (s := Z) h)) :
    ∃ z ∈ Z, IsRealElem (h * z) := by
  obtain ⟨q, hq_rev⟩ := hq; obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨z, hz, hrev⟩ := exists_mem_isReversingElem_mul_of_quotient_center_odd hZ hodd hq_rev
  exact ⟨z, hz, f, hrev⟩

/-- For finite central $Z \le Z(H)$ of odd cardinality, if $h_1$ and $h_1 z$ ($z \in Z$) are real in
$H$, then $h_1$ and $h_1 z$ are conjugate in $H$. -/
theorem isConj_mul_of_isRealElem_of_center_odd (hZ : Z ≤ Subgroup.center H)
    (hodd : Odd (Nat.card Z)) {h₁ z : H} (hh₁ : IsRealElem h₁) (hz : z ∈ Z)
    (hhz : IsRealElem (h₁ * z)) : IsConj h₁ (h₁ * z) := by
  -- Step 1: Extract reversing elements `f` for `h₁` and `s` for `h₁ * z`.
  obtain ⟨f, hf⟩ := hh₁
  obtain ⟨s, hs⟩ := hhz
  rw [conj_central_mul hZ s h₁ hz, central_mul_inv hZ h₁ hz] at hs
  let u := s⁻¹ * f
  have hu : u * h₁ * u⁻¹ = h₁ * z ^ 2 := by
    have hs2 : (s * h₁ * s⁻¹) * z ^ 2 = h₁⁻¹ := by
      calc (s * h₁ * s⁻¹) * z ^ 2 = ((s * h₁ * s⁻¹) * z) * z := by rw [sq]; group
        _ = h₁⁻¹ := by rw [hs]; group
    calc u * h₁ * u⁻¹ = s⁻¹ * (f * h₁ * f⁻¹) * (s⁻¹)⁻¹ := by dsimp [u]; group
      _ = h₁ * z ^ 2 := by
        rw [hf, ← hs2, conj_central_mul hZ s⁻¹ (s * h₁ * s⁻¹) (pow_mem hz 2)]; group
  -- Step 2: Iterate conjugation by `u` to get `u^m * h₁ * u⁻m = h₁ * z^(2m)`.
  have hum : ∀ m : ℕ, u ^ m * h₁ * (u ^ m)⁻¹ = h₁ * z ^ (2 * m) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      calc u ^ (m + 1) * h₁ * (u ^ (m + 1))⁻¹
          = (u * h₁ * u⁻¹) * z ^ (2 * m) := by
            rw [pow_succ']; calc (u * u ^ m) * h₁ * (u * u ^ m)⁻¹
                = u * (u ^ m * h₁ * (u ^ m)⁻¹) * u⁻¹ := by group
              _ = (u * h₁ * u⁻¹) * z ^ (2 * m) := by
                rw [ih]; exact conj_central_mul hZ u h₁ (pow_mem hz (2 * m))
        _ = h₁ * z ^ (2 * (m + 1)) := by
          rw [hu, mul_assoc, ← pow_add]; exact congrArg (h₁ * z ^ ·) (by omega)
  -- Step 3: Evaluate at `m = k + 1` where `|Z| = 2k + 1`, so `z^(2(k + 1)) = z`.
  obtain ⟨k, hk⟩ := hodd
  refine isConj_iff.mpr ⟨u ^ (k + 1), ?_⟩
  rw [hum (k + 1)]
  calc h₁ * z ^ (2 * (k + 1)) = h₁ * z ^ ((2 * k + 1) + 1) := congrArg (h₁ * z ^ ·) (by omega)
    _ = h₁ * z := by
      have hz1 : z ^ (2 * k + 1) = 1 := hk ▸ pow_natCard_eq_one_of_mem hz
      rw [pow_succ, hz1, one_mul]

/-- For finite central $Z \le Z(H)$ of odd order, real $h_1 \in H$, and $m \in \mathbb{N}$,
$h_1^m = 1$ iff $(h_1 Z)^m = 1$ in $H / Z$. -/
theorem pow_eq_one_iff_quotient_center_odd [Z.Normal] (hZ : Z ≤ Subgroup.center H)
    (hodd : Odd (Nat.card Z)) {h₁ : H} (hh₁ : IsRealElem h₁) (m : ℕ) :
    h₁ ^ m = 1 ↔ (QuotientGroup.mk (s := Z) h₁) ^ m = 1 := by
  refine ⟨fun hm ↦ by rw [← QuotientGroup.mk_pow, hm, QuotientGroup.mk_one], fun hm ↦ ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hm; obtain ⟨x, hx⟩ := hh₁.pow m
  exact eq_one_of_sq_eq_one_of_odd_pow_eq_one (sq_eq_one_iff_inv_eq_self.mpr (hx.symm.trans (by
    calc x * h₁ ^ m * x⁻¹ = (h₁ ^ m * x) * x⁻¹ := by rw [← Subgroup.mem_center_iff.mp (hZ hm) x]
      _ = h₁ ^ m := by group))) hodd (pow_natCard_eq_one_of_mem hm)

/-- For finite central $Z \le Z(H)$ of odd order, real $h_1 \in H$ has the same order in $H / Z$. -/
theorem orderOf_eq_quotient_center_odd [Z.Normal] (hZ : Z ≤ Subgroup.center H)
    (hodd : Odd (Nat.card Z)) {h₁ : H} (hh₁ : IsRealElem h₁) :
    orderOf h₁ = orderOf (QuotientGroup.mk (s := Z) h₁) :=
  orderOf_eq_orderOf_iff.mpr (pow_eq_one_iff_quotient_center_odd hZ hodd hh₁)

/-- For finite central $Z \le Z(H)$ of odd cardinality, if $h Z \in H / Z$ is strongly real, then
$h z$ is strongly real in $H$ for some $z \in Z$. -/
theorem exists_isStronglyRealElem_mul_of_quotient_center_odd [Z.Normal]
    (hZ : Z ≤ Subgroup.center H) (hodd : Odd (Nat.card Z)) {h : H}
    (hq : IsStronglyRealElem (QuotientGroup.mk (s := Z) h)) :
    ∃ z ∈ Z, IsStronglyRealElem (h * z) := by
  obtain ⟨q, hq2, hq_rev⟩ := hq; obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective q
  have hf2Z : f ^ 2 ∈ Z := by rwa [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hq2
  have hf'_sq : (f ^ Nat.card Z) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; exact pow_natCard_eq_one_of_mem hf2Z
  obtain ⟨z, hz, hrev⟩ := exists_mem_isReversingElem_mul_of_quotient_center_odd hZ hodd
    (h := h) (f := f ^ Nat.card Z)
    (by rw [QuotientGroup.mk_pow]; exact IsReversingElem.odd_pow_right hq_rev hodd)
  exact ⟨z, hz, f ^ Nat.card Z, hf'_sq, hrev⟩

/-- For finite odd central $Z \le Z(H)$, real $h_1 \in H$ is strongly real iff $h_1 Z$ is. -/
theorem isStronglyRealElem_iff_quotient_center_odd [Z.Normal] (hZ : Z ≤ Subgroup.center H)
    (hodd : Odd (Nat.card Z)) {h₁ : H} (hh₁ : IsRealElem h₁) :
    IsStronglyRealElem h₁ ↔ IsStronglyRealElem (QuotientGroup.mk (s := Z) h₁) := by
  refine ⟨(·.map (QuotientGroup.mk' Z)), fun hqs ↦ ?_⟩
  obtain ⟨z, hz, hsz⟩ := exists_isStronglyRealElem_mul_of_quotient_center_odd hZ hodd hqs
  exact hsz.of_isConj (isConj_mul_of_isRealElem_of_center_odd hZ hodd hh₁ hz hsz.isRealElem).symm

end Group

namespace ConjClasses

variable [Finite Z]

private lemma injective_map_quotient_center_odd_of_isRealClass [Z.Normal]
    (hZ : Z ≤ Subgroup.center H) (hodd : Odd (Nat.card Z)) {c₁ c₂ : ConjClasses H}
    (hc₁ : TauCeti.IsRealClass c₁) (hc₂ : TauCeti.IsRealClass c₂)
    (heq : ConjClasses.map (QuotientGroup.mk' Z) c₁ = ConjClasses.map (QuotientGroup.mk' Z) c₂) :
    c₁ = c₂ := by
  obtain ⟨h₁, rfl⟩ := ConjClasses.exists_rep c₁
  obtain ⟨h₂, rfl⟩ := ConjClasses.exists_rep c₂
  simp only [ConjClasses.map_mk, QuotientGroup.mk'_apply, ConjClasses.mk_eq_mk_iff_isConj,
    isConj_iff] at heq
  obtain ⟨q, hq⟩ := heq; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hz : (g * h₁ * g⁻¹)⁻¹ * h₂ ∈ Z := QuotientGroup.eq.mp
    (by simpa [QuotientGroup.mk_mul, QuotientGroup.mk_inv] using hq)
  have hh₂_eq : h₂ = (g * h₁ * g⁻¹) * ((g * h₁ * g⁻¹)⁻¹ * h₂) := by group
  have hconj₂ : IsConj (g * h₁ * g⁻¹) h₂ := hh₂_eq ▸
    Group.isConj_mul_of_isRealElem_of_center_odd hZ hodd
      ((Group.isRealElem_conj_iff g h₁).mpr (isRealClass_mk_iff_isRealElem.mp hc₁)) hz
      (hh₂_eq ▸ isRealClass_mk_iff_isRealElem.mp hc₂)
  exact ConjClasses.mk_eq_mk_iff_isConj.mpr ((isConj_iff.mpr ⟨g, rfl⟩).trans hconj₂)

/-- The map on real conjugacy classes induced by `QuotientGroup.mk' Z` is bijective. -/
theorem bijective_realQuotientCenterOdd [Z.Normal] (hZ : Z ≤ Subgroup.center H)
    (hodd : Odd (Nat.card Z)) :
    Function.Bijective (fun c : {c : ConjClasses H // TauCeti.IsRealClass c} ↦
      (⟨ConjClasses.map (QuotientGroup.mk' Z) c.val,
        isRealClass_map c.property (QuotientGroup.mk' Z)⟩ :
        {c : ConjClasses (H ⧸ Z) // TauCeti.IsRealClass c})) := by
  refine ⟨fun c₁ c₂ h ↦ Subtype.ext (injective_map_quotient_center_odd_of_isRealClass hZ hodd
    c₁.property c₂.property (congrArg Subtype.val h)), fun ⟨d, hd⟩ ↦ ?_⟩
  obtain ⟨q, rfl⟩ := ConjClasses.exists_rep d; obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨z, hz, hrz⟩ := Group.exists_isRealElem_mul_of_quotient_center_odd hZ hodd
    (isRealClass_mk_iff_isRealElem.mp hd)
  exact ⟨⟨ConjClasses.mk (h * z), isRealClass_mk_iff_isRealElem.mpr hrz⟩,
    Subtype.ext (by simp [(QuotientGroup.eq_one_iff z).mpr hz])⟩

/-- The map on strongly real conjugacy classes induced by `QuotientGroup.mk' Z` is bijective. -/
theorem bijective_stronglyRealQuotientCenterOdd [Z.Normal] (hZ : Z ≤ Subgroup.center H)
    (hodd : Odd (Nat.card Z)) :
    Function.Bijective (fun c : {c : ConjClasses H // IsStronglyReal c} ↦
      (⟨ConjClasses.map (QuotientGroup.mk' Z) c.val,
        IsStronglyReal.map c.property (QuotientGroup.mk' Z)⟩ :
        {c : ConjClasses (H ⧸ Z) // IsStronglyReal c})) := by
  refine ⟨fun c₁ c₂ h ↦ Subtype.ext (injective_map_quotient_center_odd_of_isRealClass hZ hodd
    (IsStronglyReal.isRealClass c₁.property) (IsStronglyReal.isRealClass c₂.property)
    (congrArg Subtype.val h)), fun ⟨_, q, hmk, hq⟩ ↦ ?_⟩
  subst hmk; obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨z, hz, hrz⟩ := Group.exists_isStronglyRealElem_mul_of_quotient_center_odd hZ hodd hq
  exact ⟨⟨ConjClasses.mk (h * z), isStronglyReal_mk_iff.mpr hrz⟩,
    Subtype.ext (by simp [(QuotientGroup.eq_one_iff z).mpr hz])⟩

/-- Canonical bijection between real classes of $H$ and $H / Z$ for finite odd $Z \le Z(H)$. -/
@[expose]
noncomputable def realQuotientCenterOddEquiv [Z.Normal] (hZ : Z ≤ Subgroup.center H)
    (hodd : Odd (Nat.card Z)) :
    {c : ConjClasses H // TauCeti.IsRealClass c} ≃
      {c : ConjClasses (H ⧸ Z) // TauCeti.IsRealClass c} :=
  Equiv.ofBijective _ (bijective_realQuotientCenterOdd hZ hodd)

/-- Definitional equation for `PaperLib.ConjClasses.realQuotientCenterOddEquiv`. -/
theorem realQuotientCenterOddEquiv_def [Z.Normal] (hZ : Z ≤ Subgroup.center H)
    (hodd : Odd (Nat.card Z)) : realQuotientCenterOddEquiv hZ hodd =
      Equiv.ofBijective _ (bijective_realQuotientCenterOdd hZ hodd) := rfl

/-- Underlying conjugacy class of `PaperLib.ConjClasses.realQuotientCenterOddEquiv hZ hodd c`. -/
@[simp, grind =] theorem realQuotientCenterOddEquiv_apply [Z.Normal] (hZ : Z ≤ Subgroup.center H)
    (hodd : Odd (Nat.card Z)) (c : {c : ConjClasses H // TauCeti.IsRealClass c}) :
    (realQuotientCenterOddEquiv hZ hodd c : ConjClasses (H ⧸ Z)) =
      ConjClasses.map (QuotientGroup.mk' Z) c.val := rfl

/-- `(PaperLib.ConjClasses.realQuotientCenterOddEquiv hZ hodd).symm` sends `[h Z]` to `[h]` for
real $h \in H$. -/
theorem realQuotientCenterOddEquiv_symm_mk [Z.Normal] (hZ : Z ≤ Subgroup.center H)
    (hodd : Odd (Nat.card Z)) {h : H} (hh : Group.IsRealElem h) :
    (realQuotientCenterOddEquiv hZ hodd).symm ⟨ConjClasses.mk (QuotientGroup.mk (s := Z) h),
      isRealClass_mk_iff_isRealElem.mpr (hh.map (QuotientGroup.mk' Z))⟩ =
      ⟨ConjClasses.mk h, isRealClass_mk_iff_isRealElem.mpr hh⟩ :=
  (realQuotientCenterOddEquiv hZ hodd).symm_apply_eq.mpr rfl

/-- Canonical bijection of strongly real classes of $H$ and $H / Z$ for finite odd $Z \le Z(H)$. -/
@[expose]
noncomputable def stronglyRealQuotientCenterOddEquiv [Z.Normal] (hZ : Z ≤ Subgroup.center H)
    (hodd : Odd (Nat.card Z)) :
    {c : ConjClasses H // IsStronglyReal c} ≃ {c : ConjClasses (H ⧸ Z) // IsStronglyReal c} :=
  Equiv.ofBijective _ (bijective_stronglyRealQuotientCenterOdd hZ hodd)

/-- Definitional equation for `PaperLib.ConjClasses.stronglyRealQuotientCenterOddEquiv`. -/
theorem stronglyRealQuotientCenterOddEquiv_def [Z.Normal] (hZ : Z ≤ Subgroup.center H)
    (hodd : Odd (Nat.card Z)) : stronglyRealQuotientCenterOddEquiv hZ hodd =
      Equiv.ofBijective _ (bijective_stronglyRealQuotientCenterOdd hZ hodd) := rfl

/-- Underlying conjugacy class of
`PaperLib.ConjClasses.stronglyRealQuotientCenterOddEquiv hZ hodd c`. -/
@[simp, grind =] theorem stronglyRealQuotientCenterOddEquiv_apply [Z.Normal]
    (hZ : Z ≤ Subgroup.center H) (hodd : Odd (Nat.card Z))
    (c : {c : ConjClasses H // IsStronglyReal c}) :
    (stronglyRealQuotientCenterOddEquiv hZ hodd c : ConjClasses (H ⧸ Z)) =
      ConjClasses.map (QuotientGroup.mk' Z) c.val := rfl

/-- `(PaperLib.ConjClasses.stronglyRealQuotientCenterOddEquiv hZ hodd).symm` sends `[h Z]` to
`[h]`. -/
theorem stronglyRealQuotientCenterOddEquiv_symm_mk [Z.Normal] (hZ : Z ≤ Subgroup.center H)
    (hodd : Odd (Nat.card Z)) {h : H} (hh : Group.IsStronglyRealElem h) :
    (stronglyRealQuotientCenterOddEquiv hZ hodd).symm ⟨ConjClasses.mk (QuotientGroup.mk (s := Z) h),
      isStronglyReal_mk_iff.mpr (hh.map (QuotientGroup.mk' Z))⟩ =
      ⟨ConjClasses.mk h, isStronglyReal_mk_iff.mpr hh⟩ :=
  (stronglyRealQuotientCenterOddEquiv hZ hodd).symm_apply_eq.mpr rfl

end ConjClasses

end OddCentralQuotientLifting

end PaperLib
