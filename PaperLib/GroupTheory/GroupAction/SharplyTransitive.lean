/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.LatinSquare.Basic
public import PaperLib.GroupTheory.GroupAction.DoubleOrbit.Schreier
public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Sharply Transitive Subsets of Acting Groups

This module develops the theory of sharply transitive (regular) subsets `S : Set G` of a group `G`
acting on a type `X`:

1. **Unique-transporter predicate and basic cancellation**:
   `PaperLib.MulAction.IsSharplyTransitive X S`, the equivalence
   `PaperLib.MulAction.isSharplyTransitive_iff`, existence and uniqueness of transporters,
   cancellation on `S`, and fixed-point-freeness of nontrivial elements when `(1 : G) ∈ S`.
2. **Orbit-map bijections and basepoint equivalences**: bijectivity of `fun g : S ↦ (g : G) • x`
   (`PaperLib.MulAction.isSharplyTransitive_iff_forall_bijective`), the canonical basepoint
   bijection `PaperLib.MulAction.equivOfBasepoint : S ≃ X`, nonemptiness of `S` when
   `[Nonempty X]`, and the cardinality identity `Nat.card S = Nat.card X`.
3. **Comparison with simply transitive actions and subgroups**: identification with
   `MulAction.IsSimplyTransitive G X` when `S = Set.univ` and `MulAction.IsSimplyTransitive H X`
   when `S = (H : Set G)`, the finite multiplicative-closure subgroup criterion
   `PaperLib.MulAction.exists_subgroup_eq_of_mul_closed_of_finite`, and unconditional
   multiplicative-closure subgroup characterization for sharply transitive subsets on nonempty
   types.
4. **Transformations and coset reduction**: invariance of `IsSharplyTransitive` under inversion
   `Inv.inv '' S`, left translation `(a * ·) '' S`, right translation `(· * a) '' S`, and
   conjugation `(fun g ↦ a * g * a⁻¹) '' S`, together with left- and right-coset characterizations
   and conditional reduction to cosets of simply transitive subgroups.
5. **Latin square correspondence and separation examples**: bijection between sharply transitive
   subsets of `Equiv.Perm α` and row-permutation sets of `LatinSquare α`
   (`PaperLib.LatinSquare.rowEquiv_injective`,
   `PaperLib.LatinSquare.isSharplyTransitive_range_rowEquiv`,
   `PaperLib.MulAction.IsSharplyTransitive.exists_latinSquare_range_rowEquiv`, and normalized
   uniqueness), a `Fin 3` coset example `PaperLib.MulAction.permFinThreeCosetWitness` of
   `alternatingGroup (Fin 3)`, and an explicit normalized `Fin 5` Latin square example
   `PaperLib.MulAction.permFinFiveNonSubgroupWitness` showing that `(1 : Equiv.Perm (Fin 5)) ∈ S`
   does not force `S` to be a subgroup.

## Main declarations

- `PaperLib.MulAction.IsSharplyTransitive`, `PaperLib.MulAction.isSharplyTransitive_def`,
  `PaperLib.MulAction.isSharplyTransitive_iff`,
  `PaperLib.MulAction.IsSharplyTransitive.existsUnique`,
  `PaperLib.MulAction.IsSharplyTransitive.exists_mem_smul_eq`,
  `PaperLib.MulAction.IsSharplyTransitive.eq_of_mem_of_smul_eq`,
  `PaperLib.MulAction.IsSharplyTransitive.eq_self_of_smul_eq`,
  `PaperLib.MulAction.IsSharplyTransitive.eq_one_of_mem_of_smul_eq_self`,
  `PaperLib.MulAction.IsSharplyTransitive.smul_ne_self_of_one_mem`.
- `PaperLib.MulAction.IsSharplyTransitive.smul_injective`,
  `PaperLib.MulAction.IsSharplyTransitive.smul_surjective`,
  `PaperLib.MulAction.IsSharplyTransitive.smul_bijective`,
  `PaperLib.MulAction.isSharplyTransitive_iff_forall_bijective`,
  `PaperLib.MulAction.equivOfBasepoint`, `PaperLib.MulAction.equivOfBasepoint_apply`,
  `PaperLib.MulAction.equivOfBasepoint_symm_smul`,
  `PaperLib.MulAction.equivOfBasepoint_symm_apply_smul`,
  `PaperLib.MulAction.equivOfBasepoint_symm_eq_iff`,
  `PaperLib.MulAction.IsSharplyTransitive.nonempty_of_nonempty`,
  `PaperLib.MulAction.IsSharplyTransitive.natCard_eq`.
- `PaperLib.MulAction.isSharplyTransitive_univ_iff`,
  `PaperLib.MulAction.isSharplyTransitive_coe_subgroup_iff`,
  `PaperLib.MulAction.exists_subgroup_eq_of_mul_closed_of_finite`,
  `PaperLib.MulAction.IsSharplyTransitive.exists_subgroup_eq_of_mul_closed`.
- `PaperLib.MulAction.isSharplyTransitive_inv_image_iff`,
  `PaperLib.MulAction.IsSharplyTransitive.inv_image`,
  `PaperLib.MulAction.isSharplyTransitive_image_mul_left_iff`,
  `PaperLib.MulAction.IsSharplyTransitive.image_mul_left`,
  `PaperLib.MulAction.isSharplyTransitive_image_mul_right_iff`,
  `PaperLib.MulAction.IsSharplyTransitive.image_mul_right`,
  `PaperLib.MulAction.isSharplyTransitive_image_conj_iff`,
  `PaperLib.MulAction.IsSharplyTransitive.image_conj`,
  `PaperLib.MulAction.exists_leftCoset_subgroup_iff`,
  `PaperLib.MulAction.exists_rightCoset_subgroup_iff`,
  `PaperLib.MulAction.exists_leftCoset_subgroup_of_mem`,
  `PaperLib.MulAction.exists_rightCoset_subgroup_of_mem`,
  `PaperLib.MulAction.exists_leftCoset_and_rightCoset_subgroup`.
- `PaperLib.LatinSquare.rowEquiv_injective`,
  `PaperLib.LatinSquare.isSharplyTransitive_range_rowEquiv`,
  `PaperLib.LatinSquare.one_mem_range_rowEquiv_of_isReducedAt`,
  `PaperLib.LatinSquare.eq_of_isReducedAt_of_range_rowEquiv_eq`,
  `PaperLib.MulAction.IsSharplyTransitive.latinSquareOfBasepoint`,
  `PaperLib.MulAction.IsSharplyTransitive.exists_latinSquare_range_rowEquiv`,
  `PaperLib.MulAction.IsSharplyTransitive.existsUnique_latinSquare_isReducedAt`.
- `PaperLib.MulAction.permFinThreeCosetWitness`, `PaperLib.MulAction.finFiveNonSubgroupTable`,
  `PaperLib.MulAction.isLatinRectangle_finFiveNonSubgroupTable`,
  `PaperLib.MulAction.finFiveNonSubgroupSquare`,
  `PaperLib.MulAction.permFinFiveNonSubgroupWitness`.

## References

* Sean Eberhard, *Sharply transitive sets in $\mathrm{PGL}_2(K)$*, arXiv:2105.02760 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open MulAction (IsSimplyTransitive isSimplyTransitive_iff_existsUnique)

namespace PaperLib.MulAction

/-! ### Core predicate and unique-transporter API -/

section Core

/-- A subset `S : Set G` of a group `G` acting on `X` is sharply transitive (or regular) on `X`
when every ordered pair `(x, y) : X × X` admits a unique transporter `g ∈ S` satisfying
`g • x = y`. -/
@[expose]
def IsSharplyTransitive {G : Type*} (X : Type*) [Group G] [MulAction G X] (S : Set G) : Prop :=
  ∀ x y : X, ∃! g : G, g ∈ S ∧ g • x = y

/-- Definitional unfolding of `PaperLib.MulAction.IsSharplyTransitive`. -/
lemma isSharplyTransitive_def {G : Type*} (X : Type*) [Group G] [MulAction G X] (S : Set G) :
    IsSharplyTransitive X S = (∀ x y : X, ∃! g : G, g ∈ S ∧ g • x = y) :=
  rfl

/-- Characterization of `PaperLib.MulAction.IsSharplyTransitive X S` by unique transporters in
`S`. -/
theorem isSharplyTransitive_iff {G : Type*} (X : Type*) [Group G] [MulAction G X] (S : Set G) :
    IsSharplyTransitive X S ↔ ∀ x y : X, ∃! g : G, g ∈ S ∧ g • x = y :=
  Iff.rfl

/-- Every ordered pair `(x, y) : X × X` admits a unique transporter in a sharply transitive subset
`S`. -/
theorem IsSharplyTransitive.existsUnique {G X : Type*} [Group G] [MulAction G X] {S : Set G}
    (hS : IsSharplyTransitive X S) (x y : X) :
    ∃! g : G, g ∈ S ∧ g • x = y :=
  hS x y

/-- Existence of a transporter in `S` from `x` to `y` for any sharply transitive subset `S`. -/
theorem IsSharplyTransitive.exists_mem_smul_eq {G X : Type*} [Group G] [MulAction G X] {S : Set G}
    (hS : IsSharplyTransitive X S) (x y : X) :
    ∃ g ∈ S, g • x = y :=
  (hS x y).exists

/-- Uniqueness of a transporter in `S` carrying `x` to `y`. -/
theorem IsSharplyTransitive.eq_of_mem_of_smul_eq {G X : Type*} [Group G] [MulAction G X]
    {S : Set G} (hS : IsSharplyTransitive X S) {g h : G} {x y : X} (hg : g ∈ S) (hh : h ∈ S)
    (hgx : g • x = y) (hhx : h • x = y) :
    g = h :=
  (hS x y).unique ⟨hg, hgx⟩ ⟨hh, hhx⟩

/-- Cancellation along a point `x : X` for elements of a sharply transitive subset `S`. -/
theorem IsSharplyTransitive.eq_self_of_smul_eq {G X : Type*} [Group G] [MulAction G X]
    {S : Set G} (hS : IsSharplyTransitive X S) {g h : G} {x : X} (hg : g ∈ S) (hh : h ∈ S)
    (hgh : g • x = h • x) :
    g = h :=
  hS.eq_of_mem_of_smul_eq hg hh hgh rfl

/-- If `1 ∈ S` and `S` is sharply transitive on `X`, then `1` is the only element of `S` fixing a
point `x : X`. -/
theorem IsSharplyTransitive.eq_one_of_mem_of_smul_eq_self {G X : Type*} [Group G] [MulAction G X]
    {S : Set G} (hS : IsSharplyTransitive X S) (h1 : (1 : G) ∈ S) {g : G} {x : X} (hg : g ∈ S)
    (hgx : g • x = x) :
    g = 1 :=
  hS.eq_self_of_smul_eq hg h1 (hgx.trans (one_smul G x).symm)

/-- If `1 ∈ S` and `S` is sharply transitive on `X`, then every non-identity element `g ∈ S` acts
fixed-point-freely on `X`. -/
theorem IsSharplyTransitive.smul_ne_self_of_one_mem {G X : Type*} [Group G] [MulAction G X]
    {S : Set G} (hS : IsSharplyTransitive X S) (h1 : (1 : G) ∈ S) {g : G} (hg : g ∈ S)
    (hg1 : g ≠ 1) (x : X) :
    g • x ≠ x :=
  fun hgx ↦ hg1 (hS.eq_one_of_mem_of_smul_eq_self h1 hg hgx)

end Core

/-! ### Orbit-map bijections, basepoint equivalences, and cardinality -/

section OrbitBijection

/-- For a sharply transitive subset `S` and any basepoint `x₀ : X`, the orbit map `S → X` is
injective. -/
theorem IsSharplyTransitive.smul_injective {G X : Type*} [Group G] [MulAction G X] {S : Set G}
    (hS : IsSharplyTransitive X S) (x₀ : X) :
    Function.Injective (fun g : S ↦ (g : G) • x₀) :=
  fun g h hgh ↦ Subtype.ext (hS.eq_self_of_smul_eq g.property h.property hgh)

/-- For a sharply transitive subset `S` and any basepoint `x₀ : X`, the orbit map `S → X` is
surjective. -/
theorem IsSharplyTransitive.smul_surjective {G X : Type*} [Group G] [MulAction G X] {S : Set G}
    (hS : IsSharplyTransitive X S) (x₀ : X) :
    Function.Surjective (fun g : S ↦ (g : G) • x₀) :=
  fun y ↦
    let ⟨g, hg, hgx⟩ := hS.exists_mem_smul_eq x₀ y
    ⟨⟨g, hg⟩, hgx⟩

/-- For a sharply transitive subset `S` and any basepoint `x₀ : X`, the orbit map `S → X` is
bijective. -/
theorem IsSharplyTransitive.smul_bijective {G X : Type*} [Group G] [MulAction G X] {S : Set G}
    (hS : IsSharplyTransitive X S) (x₀ : X) :
    Function.Bijective (fun g : S ↦ (g : G) • x₀) :=
  ⟨hS.smul_injective x₀, hS.smul_surjective x₀⟩

/-- A subset `S : Set G` is sharply transitive on `X` if and only if for every `x : X`, the orbit
map `fun g : S ↦ (g : G) • x` is a bijection `S → X`. -/
theorem isSharplyTransitive_iff_forall_bijective {G : Type*} (X : Type*) [Group G] [MulAction G X]
    (S : Set G) :
    IsSharplyTransitive X S ↔ ∀ x : X, Function.Bijective (fun g : S ↦ (g : G) • x) := by
  refine ⟨fun hS x ↦ hS.smul_bijective x, fun h x y ↦ ?_⟩
  obtain ⟨g, hg⟩ := (h x).surjective y
  refine ⟨g.val, ⟨g.property, hg⟩, fun g' ⟨hg', hg'x⟩ ↦ ?_⟩
  have heq : (⟨g', hg'⟩ : S) = g := (h x).injective (hg'x.trans hg.symm)
  exact congrArg Subtype.val heq

/-- Canonical bijection `S ≃ X` sending `g : S` to `(g : G) • x₀` for a basepoint `x₀ : X`. -/
@[expose]
noncomputable def equivOfBasepoint {G X : Type*} [Group G] [MulAction G X] {S : Set G}
    (hS : IsSharplyTransitive X S) (x₀ : X) : S ≃ X :=
  Equiv.ofBijective (fun g : S ↦ (g : G) • x₀) (hS.smul_bijective x₀)

/-- Definitional unfolding of `PaperLib.MulAction.equivOfBasepoint`. -/
lemma equivOfBasepoint_def {G X : Type*} [Group G] [MulAction G X] {S : Set G}
    (hS : IsSharplyTransitive X S) (x₀ : X) :
    equivOfBasepoint hS x₀ = Equiv.ofBijective (fun g : S ↦ (g : G) • x₀) (hS.smul_bijective x₀) :=
  rfl

/-- Evaluating `PaperLib.MulAction.equivOfBasepoint hS x₀` at `g : S` returns `(g : G) • x₀`. -/
@[simp, grind =]
theorem equivOfBasepoint_apply {G X : Type*} [Group G] [MulAction G X] {S : Set G}
    (hS : IsSharplyTransitive X S) (x₀ : X) (g : S) :
    equivOfBasepoint hS x₀ g = (g : G) • x₀ :=
  rfl

/-- The inverse of `PaperLib.MulAction.equivOfBasepoint hS x₀` sends `(g : G) • x₀` back to `g`. -/
@[simp, grind =]
theorem equivOfBasepoint_symm_smul {G X : Type*} [Group G] [MulAction G X] {S : Set G}
    (hS : IsSharplyTransitive X S) (x₀ : X) (g : S) :
    (equivOfBasepoint hS x₀).symm ((g : G) • x₀) = g :=
  (equivOfBasepoint hS x₀).symm_apply_apply g

/-- The transporter `(equivOfBasepoint hS x₀).symm y` carries `x₀` to `y`. -/
@[simp, grind =]
theorem equivOfBasepoint_symm_apply_smul {G X : Type*} [Group G] [MulAction G X] {S : Set G}
    (hS : IsSharplyTransitive X S) (x₀ y : X) :
    ((equivOfBasepoint hS x₀).symm y : G) • x₀ = y :=
  (equivOfBasepoint hS x₀).apply_symm_apply y

/-- Characterization of `(equivOfBasepoint hS x₀).symm y = g` as `(g : G) • x₀ = y`. -/
theorem equivOfBasepoint_symm_eq_iff {G X : Type*} [Group G] [MulAction G X] {S : Set G}
    (hS : IsSharplyTransitive X S) (x₀ y : X) (g : S) :
    (equivOfBasepoint hS x₀).symm y = g ↔ (g : G) • x₀ = y :=
  (equivOfBasepoint hS x₀).symm_apply_eq.trans eq_comm

/-- Any subset that is sharply transitive on a nonempty type `X` is nonempty. -/
theorem IsSharplyTransitive.nonempty_of_nonempty {G X : Type*} [Group G] [MulAction G X]
    {S : Set G} (hS : IsSharplyTransitive X S) [Nonempty X] :
    S.Nonempty :=
  let ⟨x₀⟩ := ‹Nonempty X›
  let ⟨g, hg, _⟩ := hS.exists_mem_smul_eq x₀ x₀
  ⟨g, hg⟩

/-- Any subset `S` that is sharply transitive on a nonempty type `X` has the same `Nat.card` as
`X`. -/
theorem IsSharplyTransitive.natCard_eq {G X : Type*} [Group G] [MulAction G X] {S : Set G}
    (hS : IsSharplyTransitive X S) [Nonempty X] :
    Nat.card S = Nat.card X :=
  let ⟨x₀⟩ := ‹Nonempty X›
  Nat.card_congr (equivOfBasepoint hS x₀)

end OrbitBijection

/-! ### Comparison with simply transitive actions and subgroup criteria -/

section SimplyTransitiveAndSubgroups

/-- The whole group `Set.univ : Set G` is sharply transitive on `X` if and only if the `G`-action
on `X` is simply transitive (`MulAction.IsSimplyTransitive G X`). -/
theorem isSharplyTransitive_univ_iff {G X : Type*} [Group G] [MulAction G X] :
    IsSharplyTransitive X (Set.univ : Set G) ↔ IsSimplyTransitive G X := by
  rw [isSimplyTransitive_iff_existsUnique, isSharplyTransitive_iff]
  simp

/-- A subgroup `H : Subgroup G` is sharply transitive on `X` if and only if its restricted action
on `X` is simply transitive (`MulAction.IsSimplyTransitive H X`). -/
theorem isSharplyTransitive_coe_subgroup_iff {G X : Type*} [Group G] [MulAction G X]
    {H : Subgroup G} :
    IsSharplyTransitive X (H : Set G) ↔ IsSimplyTransitive H X := by
  rw [isSimplyTransitive_iff_existsUnique, isSharplyTransitive_iff]
  refine forall₂_congr fun x y ↦ ⟨?_, ?_⟩
  · rintro ⟨g, ⟨hg, hgx⟩, huniq⟩
    exact ⟨⟨g, hg⟩, hgx, fun h hh ↦ Subtype.ext (huniq h.val ⟨h.property, hh⟩)⟩
  · rintro ⟨h, hhx, huniq⟩
    exact ⟨h.val, ⟨h.property, hhx⟩, fun g ⟨hg, hgx⟩ ↦ congrArg Subtype.val (huniq ⟨g, hg⟩ hgx)⟩

/-- Any finite subset `S : Set G` containing `1` and closed under multiplication is the underlying
set of a subgroup `H : Subgroup G`. -/
theorem exists_subgroup_eq_of_mul_closed_of_finite {G : Type*} [Group G] {S : Set G} [Finite S]
    (h1 : (1 : G) ∈ S) (hmul : ∀ ⦃g h : G⦄, g ∈ S → h ∈ S → g * h ∈ S) :
    ∃ H : Subgroup G, (H : Set G) = S := by
  have hinv : ∀ ⦃g : G⦄, g ∈ S → g⁻¹ ∈ S := by
    intro g hg
    let f : S → S := fun x ↦ ⟨g * x.val, hmul hg x.property⟩
    have hf : Function.Injective f := fun x y hxy ↦
      Subtype.ext (mul_left_cancel (congrArg Subtype.val hxy))
    obtain ⟨x, hx⟩ := Finite.surjective_of_injective hf ⟨1, h1⟩
    have hgx : g * x.val = 1 := congrArg Subtype.val hx
    exact (eq_inv_of_mul_eq_one_right hgx) ▸ x.property
  refine ⟨{
    carrier := S
    one_mem' := h1
    mul_mem' := fun ha hb ↦ hmul ha hb
    inv_mem' := fun hg ↦ hinv hg }, rfl⟩

/-- Any sharply transitive subset `S : Set G` on a nonempty type `X` that contains `1` and is
closed under multiplication is the underlying set of a subgroup `H : Subgroup G` (without assuming
finiteness). -/
theorem IsSharplyTransitive.exists_subgroup_eq_of_mul_closed {G X : Type*} [Group G] [MulAction G X]
    {S : Set G} (hS : IsSharplyTransitive X S) [Nonempty X] (h1 : (1 : G) ∈ S)
    (hmul : ∀ ⦃g h : G⦄, g ∈ S → h ∈ S → g * h ∈ S) :
    ∃ H : Subgroup G, (H : Set G) = S := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hinv : ∀ ⦃g : G⦄, g ∈ S → g⁻¹ ∈ S := by
    intro g hg
    obtain ⟨v, hv, hvx⟩ := hS.exists_mem_smul_eq (g • x) x
    have hvux : (v * g) • x = x := (mul_smul v g x).trans hvx
    have hvg1 : v * g = 1 := hS.eq_one_of_mem_of_smul_eq_self h1 (hmul hv hg) hvux
    exact (eq_inv_of_mul_eq_one_left hvg1) ▸ hv
  refine ⟨{
    carrier := S
    one_mem' := h1
    mul_mem' := fun ha hb ↦ hmul ha hb
    inv_mem' := fun hg ↦ hinv hg }, rfl⟩

end SimplyTransitiveAndSubgroups

/-! ### Transformations and coset reduction -/

section TransformsAndCosets

private theorem isSharplyTransitive_inv_image_of {G X : Type*} [Group G] [MulAction G X]
    {S : Set G} (hS : IsSharplyTransitive X S) :
    IsSharplyTransitive X (Inv.inv '' S) := by
  intro x y
  obtain ⟨g, ⟨hg, hgy⟩, huniq⟩ := hS y x
  refine ⟨g⁻¹, ⟨⟨g, hg, rfl⟩, inv_smul_eq_iff.mpr hgy.symm⟩, ?_⟩
  rintro u ⟨⟨v, hv, rfl⟩, hux⟩
  have hvy : v • y = x := hux ▸ smul_inv_smul v x
  exact congrArg Inv.inv (huniq v ⟨hv, hvy⟩)

/-- Inversion `Inv.inv '' S` preserves sharp transitivity on `X`. -/
theorem isSharplyTransitive_inv_image_iff {G : Type*} (X : Type*) [Group G] [MulAction G X]
    (S : Set G) :
    IsSharplyTransitive X (Inv.inv '' S) ↔ IsSharplyTransitive X S := by
  refine ⟨fun h ↦ ?_, isSharplyTransitive_inv_image_of⟩
  have hinvol : Inv.inv '' (Inv.inv '' S) = S := by
    ext g
    simp [inv_inv]
  exact hinvol ▸ isSharplyTransitive_inv_image_of h

/-- Dot-notation wrapper: if `S` is sharply transitive on `X`, then so is `Inv.inv '' S`. -/
theorem IsSharplyTransitive.inv_image {G X : Type*} [Group G] [MulAction G X] {S : Set G}
    (hS : IsSharplyTransitive X S) :
    IsSharplyTransitive X (Inv.inv '' S) :=
  (isSharplyTransitive_inv_image_iff X S).mpr hS

private theorem isSharplyTransitive_image_mul_left_of {G X : Type*} [Group G] [MulAction G X]
    {S : Set G} (hS : IsSharplyTransitive X S) (a : G) :
    IsSharplyTransitive X ((a * ·) '' S) := by
  intro x y
  obtain ⟨g, ⟨hg, hgx⟩, huniq⟩ := hS x (a⁻¹ • y)
  refine ⟨a * g, ⟨⟨g, hg, rfl⟩, ?_⟩, ?_⟩
  · rw [mul_smul, hgx, smul_inv_smul]
  · rintro u ⟨⟨v, hv, rfl⟩, huv⟩
    have hvx : v • x = a⁻¹ • y := by rw [← huv, ← mul_smul, inv_mul_cancel_left]
    exact congrArg (a * ·) (huniq v ⟨hv, hvx⟩)

/-- Left translation `(a * ·) '' S` preserves sharp transitivity on `X`. -/
theorem isSharplyTransitive_image_mul_left_iff {G : Type*} (X : Type*) [Group G] [MulAction G X]
    (S : Set G) (a : G) :
    IsSharplyTransitive X ((a * ·) '' S) ↔ IsSharplyTransitive X S := by
  refine ⟨fun h ↦ ?_, fun hS ↦ isSharplyTransitive_image_mul_left_of hS a⟩
  have hcancel : (a⁻¹ * ·) '' ((a * ·) '' S) = S := by
    ext g
    simp
  exact hcancel ▸ isSharplyTransitive_image_mul_left_of h a⁻¹

/-- Dot-notation wrapper: if `S` is sharply transitive on `X`, then so is `(a * ·) '' S`. -/
theorem IsSharplyTransitive.image_mul_left {G X : Type*} [Group G] [MulAction G X] {S : Set G}
    (hS : IsSharplyTransitive X S) (a : G) :
    IsSharplyTransitive X ((a * ·) '' S) :=
  (isSharplyTransitive_image_mul_left_iff X S a).mpr hS

private theorem isSharplyTransitive_image_mul_right_of {G X : Type*} [Group G] [MulAction G X]
    {S : Set G} (hS : IsSharplyTransitive X S) (a : G) :
    IsSharplyTransitive X ((· * a) '' S) := by
  intro x y
  obtain ⟨g, ⟨hg, hgx⟩, huniq⟩ := hS (a • x) y
  refine ⟨g * a, ⟨⟨g, hg, rfl⟩, (mul_smul g a x).trans hgx⟩, ?_⟩
  rintro u ⟨⟨v, hv, rfl⟩, huv⟩
  exact congrArg (· * a) (huniq v ⟨hv, (mul_smul v a x).symm.trans huv⟩)

/-- Right translation `(· * a) '' S` preserves sharp transitivity on `X`. -/
theorem isSharplyTransitive_image_mul_right_iff {G : Type*} (X : Type*) [Group G] [MulAction G X]
    (S : Set G) (a : G) :
    IsSharplyTransitive X ((· * a) '' S) ↔ IsSharplyTransitive X S := by
  refine ⟨fun h ↦ ?_, fun hS ↦ isSharplyTransitive_image_mul_right_of hS a⟩
  have hcancel : (· * a⁻¹) '' ((· * a) '' S) = S := by
    ext g
    simp
  exact hcancel ▸ isSharplyTransitive_image_mul_right_of h a⁻¹

/-- Dot-notation wrapper: if `S` is sharply transitive on `X`, then so is `(· * a) '' S`. -/
theorem IsSharplyTransitive.image_mul_right {G X : Type*} [Group G] [MulAction G X] {S : Set G}
    (hS : IsSharplyTransitive X S) (a : G) :
    IsSharplyTransitive X ((· * a) '' S) :=
  (isSharplyTransitive_image_mul_right_iff X S a).mpr hS

/-- Conjugation `(fun g ↦ a * g * a⁻¹) '' S` preserves sharp transitivity on `X`. -/
theorem isSharplyTransitive_image_conj_iff {G : Type*} (X : Type*) [Group G] [MulAction G X]
    (S : Set G) (a : G) :
    IsSharplyTransitive X ((fun g ↦ a * g * a⁻¹) '' S) ↔ IsSharplyTransitive X S := by
  have hcomp : (fun g ↦ a * g * a⁻¹) '' S = (· * a⁻¹) '' ((a * ·) '' S) := by
    ext x
    simp only [Set.mem_image]
    refine ⟨fun ⟨g, hg, hgx⟩ ↦ ⟨a * g, ⟨g, hg, rfl⟩, hgx⟩,
      fun ⟨y, ⟨g, hg, hgy⟩, hyx⟩ ↦ ⟨g, hg, by rw [hgy, hyx]⟩⟩
  rw [hcomp, isSharplyTransitive_image_mul_right_iff, isSharplyTransitive_image_mul_left_iff]

/-- Dot-notation wrapper: if `S` is sharply transitive on `X`, then so is
`(fun g ↦ a * g * a⁻¹) '' S`. -/
theorem IsSharplyTransitive.image_conj {G X : Type*} [Group G] [MulAction G X] {S : Set G}
    (hS : IsSharplyTransitive X S) (a : G) :
    IsSharplyTransitive X ((fun g ↦ a * g * a⁻¹) '' S) :=
  (isSharplyTransitive_image_conj_iff X S a).mpr hS

/-- For any `g₀ : G` and any sharply transitive subset `S`, `S` is a left coset `(g₀ * ·) '' H`
of a simply transitive subgroup `H : Subgroup G` if and only if `(g₀⁻¹ * ·) '' S` is the
underlying set of a subgroup of `G`. -/
theorem exists_leftCoset_subgroup_iff {G X : Type*} [Group G] [MulAction G X] {S : Set G}
    (hS : IsSharplyTransitive X S) (g₀ : G) :
    (∃ H : Subgroup G, (g₀ * ·) '' (H : Set G) = S ∧ IsSimplyTransitive H X) ↔
      ∃ H : Subgroup G, (H : Set G) = (g₀⁻¹ * ·) '' S := by
  refine ⟨fun ⟨H, hH, _⟩ ↦ ⟨H, ?_⟩, fun ⟨H, hH⟩ ↦ ⟨H, ?_, ?_⟩⟩
  · ext x
    rw [SetLike.mem_coe, ← hH]
    simp
  · ext x
    simp only [Set.mem_image, hH]
    refine ⟨fun ⟨y, ⟨z, hz, hy⟩, hyx⟩ ↦ ?_, fun hx ↦ ⟨g₀⁻¹ * x, ⟨x, hx, rfl⟩, by simp⟩⟩
    rw [← hy, mul_inv_cancel_left] at hyx
    exact hyx ▸ hz
  · exact isSharplyTransitive_coe_subgroup_iff.mp (hH ▸ hS.image_mul_left g₀⁻¹)

/-- For any `g₀ : G` and any sharply transitive subset `S`, `S` is a right coset `(· * g₀) '' H`
of a simply transitive subgroup `H : Subgroup G` if and only if `(· * g₀⁻¹) '' S` is the
underlying set of a subgroup of `G`. -/
theorem exists_rightCoset_subgroup_iff {G X : Type*} [Group G] [MulAction G X] {S : Set G}
    (hS : IsSharplyTransitive X S) (g₀ : G) :
    (∃ H : Subgroup G, (· * g₀) '' (H : Set G) = S ∧ IsSimplyTransitive H X) ↔
      ∃ H : Subgroup G, (H : Set G) = (· * g₀⁻¹) '' S := by
  refine ⟨fun ⟨H, hH, _⟩ ↦ ⟨H, ?_⟩, fun ⟨H, hH⟩ ↦ ⟨H, ?_, ?_⟩⟩
  · ext x
    rw [SetLike.mem_coe, ← hH]
    simp
  · ext x
    simp only [Set.mem_image, hH]
    refine ⟨fun ⟨y, ⟨z, hz, hy⟩, hyx⟩ ↦ ?_, fun hx ↦ ⟨x * g₀⁻¹, ⟨x, hx, rfl⟩, by simp⟩⟩
    rw [← hy, inv_mul_cancel_right] at hyx
    exact hyx ▸ hz
  · exact isSharplyTransitive_coe_subgroup_iff.mp (hH ▸ hS.image_mul_right g₀⁻¹)

/-- If every `1`-containing sharply transitive subset of `G` on `X` is a subgroup, then for any
`g₀ ∈ S` in a sharply transitive subset `S`, `S` is a left coset `(g₀ * ·) '' H` of a simply
transitive subgroup `H : Subgroup G`. -/
theorem exists_leftCoset_subgroup_of_mem {G X : Type*} [Group G] [MulAction G X] {S : Set G}
    (hS : IsSharplyTransitive X S) {g₀ : G} (hg₀ : g₀ ∈ S)
    (hsub : ∀ T : Set G, IsSharplyTransitive X T → (1 : G) ∈ T →
      ∃ H : Subgroup G, (H : Set G) = T) :
    ∃ H : Subgroup G, (g₀ * ·) '' (H : Set G) = S ∧ IsSimplyTransitive H X := by
  have h1 : (1 : G) ∈ (g₀⁻¹ * ·) '' S := ⟨g₀, hg₀, inv_mul_cancel g₀⟩
  exact (exists_leftCoset_subgroup_iff hS g₀).mpr
    (hsub ((g₀⁻¹ * ·) '' S) (hS.image_mul_left g₀⁻¹) h1)

/-- If every `1`-containing sharply transitive subset of `G` on `X` is a subgroup, then for any
`g₀ ∈ S` in a sharply transitive subset `S`, `S` is a right coset `(· * g₀) '' H` of a simply
transitive subgroup `H : Subgroup G`. -/
theorem exists_rightCoset_subgroup_of_mem {G X : Type*} [Group G] [MulAction G X] {S : Set G}
    (hS : IsSharplyTransitive X S) {g₀ : G} (hg₀ : g₀ ∈ S)
    (hsub : ∀ T : Set G, IsSharplyTransitive X T → (1 : G) ∈ T →
      ∃ H : Subgroup G, (H : Set G) = T) :
    ∃ H : Subgroup G, (· * g₀) '' (H : Set G) = S ∧ IsSimplyTransitive H X := by
  have h1 : (1 : G) ∈ (· * g₀⁻¹) '' S := ⟨g₀, hg₀, mul_inv_cancel g₀⟩
  exact (exists_rightCoset_subgroup_iff hS g₀).mpr
    (hsub ((· * g₀⁻¹) '' S) (hS.image_mul_right g₀⁻¹) h1)

/-- Whenever `X` is nonempty and every `1`-containing sharply transitive subset of `G` on `X` is a
subgroup, any sharply transitive subset `S` on `X` admits `g₀ ∈ S` and simply transitive subgroups
`H, H' : Subgroup G` with `S = (g₀ * ·) '' H` and `S = (· * g₀) '' H'`. -/
theorem exists_leftCoset_and_rightCoset_subgroup {G X : Type*} [Group G] [MulAction G X]
    {S : Set G} (hS : IsSharplyTransitive X S) [Nonempty X]
    (hsub : ∀ T : Set G, IsSharplyTransitive X T → (1 : G) ∈ T →
      ∃ H : Subgroup G, (H : Set G) = T) :
    ∃ g₀ ∈ S,
      (∃ H : Subgroup G, (g₀ * ·) '' (H : Set G) = S ∧ IsSimplyTransitive H X) ∧
      (∃ H' : Subgroup G, (· * g₀) '' (H' : Set G) = S ∧ IsSimplyTransitive H' X) :=
  let ⟨g₀, hg₀⟩ := hS.nonempty_of_nonempty
  ⟨g₀, hg₀, exists_leftCoset_subgroup_of_mem hS hg₀ hsub,
    exists_rightCoset_subgroup_of_mem hS hg₀ hsub⟩

end TransformsAndCosets

end PaperLib.MulAction

/-! ### Latin square correspondence -/

namespace PaperLib.LatinSquare

/-- The row-permutation map `L.rowEquiv : α → Equiv.Perm α` of a Latin square `L` is
injective. -/
theorem rowEquiv_injective {α : Type*} (L : LatinSquare α) :
    Function.Injective L.rowEquiv := fun i₁ i₂ h ↦
  L.col_injective i₁ (by simpa [L.rowEquiv_apply] using DFunLike.congr_fun h i₁)

/-- The set of row permutations `Set.range L.rowEquiv` of any Latin square `L : LatinSquare α` is
sharply transitive on `α`. -/
theorem isSharplyTransitive_range_rowEquiv {α : Type*} (L : LatinSquare α) :
    PaperLib.MulAction.IsSharplyTransitive α (Set.range L.rowEquiv) := by
  intro x y
  refine ⟨L.rowEquiv (L.rdiv y x), ⟨⟨L.rdiv y x, rfl⟩, ?_⟩, ?_⟩
  · simp [Equiv.Perm.smul_def, L.rowEquiv_apply, L.apply_rdiv]
  · rintro σ ⟨⟨i, rfl⟩, hσ⟩
    have hi : L i x = y := by simpa [Equiv.Perm.smul_def, L.rowEquiv_apply] using hσ
    exact congrArg L.rowEquiv (L.col_injective x (hi.trans (L.apply_rdiv y x).symm))

/-- If a Latin square `L` is reduced at `e : α`, then the identity permutation lies in
`Set.range L.rowEquiv`. -/
theorem one_mem_range_rowEquiv_of_isReducedAt {α : Type*} {L : LatinSquare α} {e : α}
    (hL : L.IsReducedAt e) :
    (1 : Equiv.Perm α) ∈ Set.range L.rowEquiv :=
  ⟨e, Equiv.ext fun j ↦ (L.rowEquiv_apply e j).trans (hL.1 j)⟩

/-- Two Latin squares reduced at the same basepoint `e : α` that share the same set of row
permutations are equal. -/
theorem eq_of_isReducedAt_of_range_rowEquiv_eq {α : Type*} {L₁ L₂ : LatinSquare α} {e : α}
    (h₁ : L₁.IsReducedAt e) (h₂ : L₂.IsReducedAt e)
    (hrange : Set.range L₁.rowEquiv = Set.range L₂.rowEquiv) :
    L₁ = L₂ := by
  ext i j
  have hmem : L₁.rowEquiv i ∈ Set.range L₂.rowEquiv := hrange ▸ ⟨i, rfl⟩
  obtain ⟨k, hk⟩ := hmem
  have hk_eq : k = i := by
    calc
      k = L₂ k e := (h₂.2 k).symm
      _ = L₂.rowEquiv k e := rfl
      _ = L₁.rowEquiv i e := congrArg (fun σ : Equiv.Perm α ↦ σ e) hk
      _ = L₁ i e := rfl
      _ = i := h₁.2 i
  have hi : L₂.rowEquiv i = L₁.rowEquiv i := hk_eq ▸ hk
  exact (DFunLike.congr_fun hi j).symm

end PaperLib.LatinSquare

namespace PaperLib.MulAction

section LatinSquareCorrespondence

/-- Construct a `LatinSquare α` from a sharply transitive subset `S : Set (Equiv.Perm α)` and a
basepoint `e : α`, whose `i`-th row is the unique permutation in `S` mapping `e` to `i`. -/
@[expose]
noncomputable def IsSharplyTransitive.latinSquareOfBasepoint {α : Type*}
    {S : Set (Equiv.Perm α)} (hS : IsSharplyTransitive α S) (e : α) : LatinSquare α where
  toFun i j := ((equivOfBasepoint hS e).symm i : Equiv.Perm α) j
  row_bijective i := ((equivOfBasepoint hS e).symm i : Equiv.Perm α).bijective
  col_bijective j := by
    rw [Function.bijective_iff_existsUnique]
    intro y
    obtain ⟨σ, ⟨hσ, hσj⟩, huniq⟩ := hS j y
    refine ⟨σ e, ?_, fun i' hi' ↦ ?_⟩
    · have hsymm : (equivOfBasepoint hS e).symm (σ e) = ⟨σ, hσ⟩ :=
        (equivOfBasepoint_symm_eq_iff hS e (σ e) ⟨σ, hσ⟩).mpr rfl
      dsimp only
      rw [hsymm]
      exact hσj
    · have hmem : ((equivOfBasepoint hS e).symm i' : Equiv.Perm α) ∈ S :=
        ((equivOfBasepoint hS e).symm i').property
      have hEq : ((equivOfBasepoint hS e).symm i' : Equiv.Perm α) = σ :=
        huniq _ ⟨hmem, hi'⟩
      have hi'_eq : (equivOfBasepoint hS e).symm i' = ⟨σ, hσ⟩ := Subtype.ext hEq
      exact ((equivOfBasepoint_symm_eq_iff hS e i' ⟨σ, hσ⟩).mp hi'_eq).symm

/-- Evaluating `hS.latinSquareOfBasepoint e` at `(i, j)` applies `(equivOfBasepoint hS e).symm i`
to `j`. -/
@[simp, grind =]
theorem IsSharplyTransitive.latinSquareOfBasepoint_apply {α : Type*} {S : Set (Equiv.Perm α)}
    (hS : IsSharplyTransitive α S) (e i j : α) :
    hS.latinSquareOfBasepoint e i j = ((equivOfBasepoint hS e).symm i : Equiv.Perm α) j :=
  rfl

/-- The `i`-th row permutation of `hS.latinSquareOfBasepoint e` equals
`(equivOfBasepoint hS e).symm i`. -/
@[simp, grind =]
theorem IsSharplyTransitive.rowEquiv_latinSquareOfBasepoint {α : Type*}
    {S : Set (Equiv.Perm α)} (hS : IsSharplyTransitive α S) (e i : α) :
    (hS.latinSquareOfBasepoint e).rowEquiv i =
      ((equivOfBasepoint hS e).symm i : Equiv.Perm α) :=
  Equiv.ext fun j ↦ (hS.latinSquareOfBasepoint e).rowEquiv_apply i j

/-- The set of row permutations of `hS.latinSquareOfBasepoint e` equals `S`. -/
theorem IsSharplyTransitive.range_rowEquiv_latinSquareOfBasepoint {α : Type*}
    {S : Set (Equiv.Perm α)} (hS : IsSharplyTransitive α S) (e : α) :
    Set.range (hS.latinSquareOfBasepoint e).rowEquiv = S := by
  ext σ
  simp only [Set.mem_range, rowEquiv_latinSquareOfBasepoint]
  refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ ((equivOfBasepoint hS e).symm i).property, fun hσ ↦ ?_⟩
  refine ⟨σ e, ?_⟩
  have hsymm : (equivOfBasepoint hS e).symm (σ e) = ⟨σ, hσ⟩ :=
    (equivOfBasepoint_symm_eq_iff hS e (σ e) ⟨σ, hσ⟩).mpr rfl
  rw [hsymm]

/-- When `(1 : Equiv.Perm α) ∈ S`, `hS.latinSquareOfBasepoint e` is reduced at `e`. -/
theorem IsSharplyTransitive.isReducedAt_latinSquareOfBasepoint {α : Type*}
    {S : Set (Equiv.Perm α)} (hS : IsSharplyTransitive α S) (h1 : (1 : Equiv.Perm α) ∈ S)
    (e : α) :
    (hS.latinSquareOfBasepoint e).IsReducedAt e := by
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · have hsymm : (equivOfBasepoint hS e).symm e = ⟨1, h1⟩ :=
      (equivOfBasepoint_symm_eq_iff hS e e ⟨1, h1⟩).mpr rfl
    rw [latinSquareOfBasepoint_apply, hsymm]
    rfl
  · exact equivOfBasepoint_symm_apply_smul hS e i

/-- Every sharply transitive subset `S : Set (Equiv.Perm α)` on a nonempty type `α` is the set of
row permutations of some `LatinSquare α`. -/
theorem IsSharplyTransitive.exists_latinSquare_range_rowEquiv {α : Type*}
    {S : Set (Equiv.Perm α)} (hS : IsSharplyTransitive α S) [Nonempty α] :
    ∃ L : LatinSquare α, Set.range L.rowEquiv = S :=
  let ⟨e⟩ := ‹Nonempty α›
  ⟨hS.latinSquareOfBasepoint e, hS.range_rowEquiv_latinSquareOfBasepoint e⟩

/-- Every sharply transitive subset `S : Set (Equiv.Perm α)` containing `1` arises as
`Set.range L.rowEquiv` for a unique `L : LatinSquare α` reduced at any chosen `e : α`. -/
theorem IsSharplyTransitive.existsUnique_latinSquare_isReducedAt {α : Type*}
    {S : Set (Equiv.Perm α)} (hS : IsSharplyTransitive α S) (h1 : (1 : Equiv.Perm α) ∈ S)
    (e : α) :
    ∃! L : LatinSquare α, L.IsReducedAt e ∧ Set.range L.rowEquiv = S :=
  ⟨hS.latinSquareOfBasepoint e,
    ⟨hS.isReducedAt_latinSquareOfBasepoint h1 e, hS.range_rowEquiv_latinSquareOfBasepoint e⟩,
    fun _ ⟨hLred, hLrange⟩ ↦
      PaperLib.LatinSquare.eq_of_isReducedAt_of_range_rowEquiv_eq hLred
        (hS.isReducedAt_latinSquareOfBasepoint h1 e)
        (hLrange.trans (hS.range_rowEquiv_latinSquareOfBasepoint e).symm)⟩

end LatinSquareCorrespondence

/-! ### Concrete separation examples on `Fin 3` and `Fin 5` -/

section Examples

private lemma finThree_eq_zero_or_one_or_two (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

private lemma finThree_perm_eq_of_values {σ τ : Equiv.Perm (Fin 3)} {a b c : Fin 3}
    (h0 : σ 0 = a) (h1 : σ 1 = b) (h2 : σ 2 = c)
    (ht0 : τ 0 = a := by decide) (ht1 : τ 1 = b := by decide) (ht2 : τ 2 = c := by decide) :
    σ = τ :=
  Equiv.ext fun x ↦ by
    fin_cases x
    · exact h0.trans ht0.symm
    · exact h1.trans ht1.symm
    · exact h2.trans ht2.symm

private lemma finThree_sign_eq_neg_one_iff (σ : Equiv.Perm (Fin 3)) :
    Equiv.Perm.sign σ = -1 ↔
      σ ∈ ({Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} : Set (Equiv.Perm (Fin 3))) := by
  refine ⟨fun hsign ↦ ?_, ?_⟩
  · rcases finThree_eq_zero_or_one_or_two (σ 0) with h0 | h0 | h0 <;>
      rcases finThree_eq_zero_or_one_or_two (σ 1) with h1 | h1 | h1 <;>
      rcases finThree_eq_zero_or_one_or_two (σ 2) with h2 | h2 | h2
    all_goals
      try (exfalso; exact absurd (σ.injective (h0.trans h1.symm)) (by decide))
      try (exfalso; exact absurd (σ.injective (h0.trans h2.symm)) (by decide))
      try (exfalso; exact absurd (σ.injective (h1.trans h2.symm)) (by decide))
    · have hId : σ = 1 := finThree_perm_eq_of_values h0 h1 h2
      rw [hId, Equiv.Perm.sign_one] at hsign
      exact absurd hsign (by decide)
    · have hSw : σ = Equiv.swap 1 2 := finThree_perm_eq_of_values h0 h1 h2
      simp [hSw]
    · have hSw : σ = Equiv.swap 0 1 := finThree_perm_eq_of_values h0 h1 h2
      simp [hSw]
    · have hEven : σ = Equiv.swap 0 1 * Equiv.swap 1 2 := finThree_perm_eq_of_values h0 h1 h2
      rw [hEven, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide),
        Equiv.Perm.sign_swap (by decide)] at hsign
      exact absurd hsign (by decide)
    · have hEven : σ = Equiv.swap 0 2 * Equiv.swap 1 2 := finThree_perm_eq_of_values h0 h1 h2
      rw [hEven, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide),
        Equiv.Perm.sign_swap (by decide)] at hsign
      exact absurd hsign (by decide)
    · have hSw : σ = Equiv.swap 0 2 := finThree_perm_eq_of_values h0 h1 h2
      simp [hSw]
  · rintro (rfl | rfl | rfl)
    · exact Equiv.Perm.sign_swap (by decide)
    · exact Equiv.Perm.sign_swap (by decide)
    · exact Equiv.Perm.sign_swap (by decide)

/-- The set `S` of the three transpositions in `Equiv.Perm (Fin 3)` is sharply transitive on
`Fin 3`, does not contain `1`, is not a subgroup, and equals the left coset
`(Equiv.swap 0 1 * ·) '' (alternatingGroup (Fin 3) : Set _)`. -/
theorem permFinThreeCosetWitness :
    let S : Set (Equiv.Perm (Fin 3)) := {Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2}
    IsSharplyTransitive (Fin 3) S ∧
      (1 : Equiv.Perm (Fin 3)) ∉ S ∧
      (¬ ∃ H : Subgroup (Equiv.Perm (Fin 3)), (H : Set (Equiv.Perm (Fin 3))) = S) ∧
      S = (Equiv.swap (0 : Fin 3) 1 * ·) ''
        (alternatingGroup (Fin 3) : Set (Equiv.Perm (Fin 3))) := by
  intro S
  have h1 : (1 : Equiv.Perm (Fin 3)) ∉ S := by
    intro hmem
    have hsign : Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) = -1 :=
      (finThree_sign_eq_neg_one_iff 1).mpr hmem
    rw [Equiv.Perm.sign_one] at hsign
    exact absurd hsign (by decide)
  have hcoset : S = (Equiv.swap (0 : Fin 3) 1 * ·) ''
      (alternatingGroup (Fin 3) : Set (Equiv.Perm (Fin 3))) := by
    ext σ
    rw [← finThree_sign_eq_neg_one_iff]
    refine ⟨fun hsign ↦ ⟨Equiv.swap 0 1 * σ, ?_, ?_⟩, ?_⟩
    · rw [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul,
        Equiv.Perm.sign_swap (by decide), hsign]
      decide
    · dsimp only
      rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
    · rintro ⟨τ, hτ, rfl⟩
      rw [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup] at hτ
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide), hτ]
      decide
  have hS : IsSharplyTransitive (Fin 3) S := by
    intro x y
    have huniq : ∀ σ₁ ∈ S, ∀ σ₂ ∈ S, σ₁ • x = y → σ₂ • x = y → σ₁ = σ₂ := by
      rintro σ₁ (rfl | rfl | rfl) σ₂ (rfl | rfl | rfl) h₁ h₂
      all_goals
        first
        | rfl
        | (exfalso
           have h₁₂ : _ = _ := h₁.trans h₂.symm
           fin_cases x <;> revert h₁₂ <;> decide)
    have hex : ∃ σ ∈ S, σ • x = y := by
      fin_cases x <;> fin_cases y
      · exact ⟨Equiv.swap 1 2, by simp [S], by decide⟩
      · exact ⟨Equiv.swap 0 1, by simp [S], by decide⟩
      · exact ⟨Equiv.swap 0 2, by simp [S], by decide⟩
      · exact ⟨Equiv.swap 0 1, by simp [S], by decide⟩
      · exact ⟨Equiv.swap 0 2, by simp [S], by decide⟩
      · exact ⟨Equiv.swap 1 2, by simp [S], by decide⟩
      · exact ⟨Equiv.swap 0 2, by simp [S], by decide⟩
      · exact ⟨Equiv.swap 1 2, by simp [S], by decide⟩
      · exact ⟨Equiv.swap 0 1, by simp [S], by decide⟩
    obtain ⟨σ, hσ, hσxy⟩ := hex
    exact ⟨σ, ⟨hσ, hσxy⟩, fun τ ⟨hτ, hτxy⟩ ↦ huniq τ hτ σ hσ hτxy hσxy⟩
  have hnotSub : ¬ ∃ H : Subgroup (Equiv.Perm (Fin 3)),
      (H : Set (Equiv.Perm (Fin 3))) = S := by
    rintro ⟨H, hH⟩
    exact h1 (hH ▸ H.one_mem)
  exact ⟨hS, h1, hnotSub, hcoset⟩

/-- Explicit normalized `5 × 5` Latin table whose rows fail to form a subgroup of
`Equiv.Perm (Fin 5)`. -/
@[expose]
def finFiveNonSubgroupTable : Fin 5 → Fin 5 → Fin 5
  | 0 => ![0, 1, 2, 3, 4]
  | 1 => ![1, 0, 3, 4, 2]
  | 2 => ![2, 3, 4, 0, 1]
  | 3 => ![3, 4, 1, 2, 0]
  | 4 => ![4, 2, 0, 1, 3]

/-- Row-`0` evaluation of `PaperLib.MulAction.finFiveNonSubgroupTable`. -/
@[simp, grind =]
lemma finFiveNonSubgroupTable_zero :
    finFiveNonSubgroupTable 0 = ![0, 1, 2, 3, 4] :=
  rfl

/-- Row-`1` evaluation of `PaperLib.MulAction.finFiveNonSubgroupTable`. -/
@[simp, grind =]
lemma finFiveNonSubgroupTable_one :
    finFiveNonSubgroupTable 1 = ![1, 0, 3, 4, 2] :=
  rfl

/-- Row-`2` evaluation of `PaperLib.MulAction.finFiveNonSubgroupTable`. -/
@[simp, grind =]
lemma finFiveNonSubgroupTable_two :
    finFiveNonSubgroupTable 2 = ![2, 3, 4, 0, 1] :=
  rfl

/-- Row-`3` evaluation of `PaperLib.MulAction.finFiveNonSubgroupTable`. -/
@[simp, grind =]
lemma finFiveNonSubgroupTable_three :
    finFiveNonSubgroupTable 3 = ![3, 4, 1, 2, 0] :=
  rfl

/-- Row-`4` evaluation of `PaperLib.MulAction.finFiveNonSubgroupTable`. -/
@[simp, grind =]
lemma finFiveNonSubgroupTable_four :
    finFiveNonSubgroupTable 4 = ![4, 2, 0, 1, 3] :=
  rfl

/-- The explicit table `PaperLib.MulAction.finFiveNonSubgroupTable` satisfies
`IsLatinRectangle`. -/
theorem isLatinRectangle_finFiveNonSubgroupTable :
    IsLatinRectangle finFiveNonSubgroupTable := by
  refine ⟨fun i a b h ↦ ?_, fun j a b h ↦ ?_⟩
  · fin_cases i <;> fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)
  · fin_cases j <;> fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

/-- The bundled `LatinSquare (Fin 5)` induced by `PaperLib.MulAction.finFiveNonSubgroupTable`. -/
@[expose]
def finFiveNonSubgroupSquare : LatinSquare (Fin 5) :=
  _root_.LatinSquare.ofIsLatinRectangle isLatinRectangle_finFiveNonSubgroupTable

/-- Definitional unfolding of `PaperLib.MulAction.finFiveNonSubgroupSquare`. -/
lemma finFiveNonSubgroupSquare_def :
    finFiveNonSubgroupSquare =
      _root_.LatinSquare.ofIsLatinRectangle isLatinRectangle_finFiveNonSubgroupTable :=
  rfl

/-- Evaluating `PaperLib.MulAction.finFiveNonSubgroupSquare` at `(i, j)` returns
`PaperLib.MulAction.finFiveNonSubgroupTable i j`. -/
@[simp, grind =]
lemma finFiveNonSubgroupSquare_apply (i j : Fin 5) :
    finFiveNonSubgroupSquare i j = finFiveNonSubgroupTable i j :=
  rfl

/-- `PaperLib.MulAction.finFiveNonSubgroupSquare` is a normalized `5 × 5` Latin square at `0` whose
row-permutation set `Set.range L.rowEquiv` is sharply transitive on `Fin 5` and contains `1`, yet
is not a subgroup of `Equiv.Perm (Fin 5)`. -/
theorem permFinFiveNonSubgroupWitness :
    finFiveNonSubgroupSquare.IsReducedAt 0 ∧
      IsSharplyTransitive (Fin 5) (Set.range finFiveNonSubgroupSquare.rowEquiv) ∧
      (1 : Equiv.Perm (Fin 5)) ∈ Set.range finFiveNonSubgroupSquare.rowEquiv ∧
      ¬ ∃ H : Subgroup (Equiv.Perm (Fin 5)),
        (H : Set (Equiv.Perm (Fin 5))) = Set.range finFiveNonSubgroupSquare.rowEquiv := by
  have hRed : finFiveNonSubgroupSquare.IsReducedAt 0 :=
    ⟨fun j ↦ by fin_cases j <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  have hSharp : IsSharplyTransitive (Fin 5) (Set.range finFiveNonSubgroupSquare.rowEquiv) :=
    PaperLib.LatinSquare.isSharplyTransitive_range_rowEquiv finFiveNonSubgroupSquare
  have hOne : (1 : Equiv.Perm (Fin 5)) ∈ Set.range finFiveNonSubgroupSquare.rowEquiv :=
    PaperLib.LatinSquare.one_mem_range_rowEquiv_of_isReducedAt hRed
  have hNotSub : ¬ ∃ H : Subgroup (Equiv.Perm (Fin 5)),
      (H : Set (Equiv.Perm (Fin 5))) = Set.range finFiveNonSubgroupSquare.rowEquiv := by
    rintro ⟨H, hH⟩
    let σ₁ : Equiv.Perm (Fin 5) := finFiveNonSubgroupSquare.rowEquiv 1
    have hσ₁ : σ₁ ∈ H := by
      rw [← SetLike.mem_coe, hH]
      exact ⟨1, rfl⟩
    have hsq : σ₁ * σ₁ ∈ Set.range finFiveNonSubgroupSquare.rowEquiv := hH ▸ H.mul_mem hσ₁ hσ₁
    obtain ⟨i, hi⟩ := hsq
    have hi0 : i = 0 := by
      calc
        i = finFiveNonSubgroupSquare i 0 := (hRed.2 i).symm
        _ = finFiveNonSubgroupSquare.rowEquiv i 0 := rfl
        _ = (σ₁ * σ₁) 0 := DFunLike.congr_fun hi 0
        _ = σ₁ (σ₁ 0) := Equiv.Perm.mul_apply σ₁ σ₁ 0
        _ = finFiveNonSubgroupSquare 1 (finFiveNonSubgroupSquare 1 0) := rfl
        _ = 0 := by decide
    have h02 : (finFiveNonSubgroupSquare.rowEquiv 0) 2 = (σ₁ * σ₁) 2 :=
      DFunLike.congr_fun (hi0 ▸ hi) 2
    have hbad : (2 : Fin 5) = 4 := by
      calc
        (2 : Fin 5) = finFiveNonSubgroupSquare.rowEquiv 0 2 := by decide
        _ = (σ₁ * σ₁) 2 := h02
        _ = finFiveNonSubgroupSquare 1 (finFiveNonSubgroupSquare 1 2) := rfl
        _ = 4 := by decide
    exact absurd hbad (by decide)
  exact ⟨hRed, hSharp, hOne, hNotSub⟩

end Examples

end PaperLib.MulAction
