module

public import Mathlib.Basic.PEquiv
public import TauCeti.Algebra.GroupAction.FiniteSupportPerm
public import TauCeti.Topology.Algebra.Group.Perm

import PaperLib.GroupTheory.Perm.FinitaryTopology

/-!
# Permutation Groups with No Algebraicity

This module formalizes the model-theoretic and infinite permutation group condition of
**no algebraicity** for subgroups of symmetric groups `Equiv.Perm X`, together with its folklore
finite partial bijection extension characterization and finitary / topological density criteria,
proved under standard Lean axioms:

1. **No algebraicity**: `PaperLib.Equiv.Perm.HasNoAlgebraicity G` asserts that for every finite
   subset `S : Set X` and every `q ∉ S`, the orbit of `q` under the pointwise stabilizer of `S`
   in `G` is infinite.
2. **Folklore finite partial bijection characterization**: `G ≤ Equiv.Perm X` has no algebraicity
   if and only if every finite partial bijection `b : X ≃. X` admitting an extension in `G` can
   be extended at any `q ∉ pEquivDom b` to infinitely many images `a ∉ pEquivImg b`.
3. **Sufficient conditions**: every subgroup containing `Equiv.Perm.finitary X` on an infinite
   type `X` has no algebraicity, and every subgroup dense in the pointwise convergence topology on
   an infinite discrete space `X` has no algebraicity.

## Main definitions

* `PaperLib.Equiv.Perm.stabilizerOrbit`: the orbit of `q : X` under the pointwise stabilizer of
  `S : Set X` inside `G : Subgroup (Equiv.Perm X)`.
* `PaperLib.Equiv.Perm.HasNoAlgebraicity`: predicate asserting that `stabilizerOrbit G S q` is
  infinite for every finite `S : Set X` and `q ∉ S`.
* `PaperLib.Equiv.Perm.pEquivDom`, `PaperLib.Equiv.Perm.pEquivImg`: domain and image of a partial
  bijection `b : X ≃. X`.
* `PaperLib.Equiv.Perm.ExtendsPEquiv`: predicate asserting that a permutation `g : Equiv.Perm X`
  extends a partial bijection `b : X ≃. X`.
* `PaperLib.Equiv.Perm.pEquivInsert`: extension of a partial bijection `b : X ≃. X` by a single
  pair `(q, a)` with `q ∉ pEquivDom b` and `a ∉ pEquivImg b`.

## Main results

* `PaperLib.Equiv.Perm.hasNoAlgebraicity_iff_forall_pEquiv`: folklore finite partial bijection
  extension characterization of `HasNoAlgebraicity`.
* `PaperLib.Equiv.Perm.hasNoAlgebraicity_of_finitary_le`: subgroups containing
  `Equiv.Perm.finitary X` on an infinite type `X` have no algebraicity.
* `PaperLib.Equiv.Perm.hasNoAlgebraicity_of_dense`: dense subgroups of `Equiv.Perm X` in the
  pointwise convergence topology on an infinite discrete space `X` have no algebraicity.

## References

* Peter J. Cameron, *Oligomorphic Permutation Groups*, London Mathematical Society Lecture Note
  Series, Vol. 152, Cambridge University Press, Cambridge, 1990, ISBN 978-0-521-38836-8.
* S. Bardyla, L. Elliott, J. D. Mitchell, Y. Péresse, *A note on intrinsic topologies of
  groups*, arXiv:2506.11500 (2025) (source licensed under CC BY 4.0).
-/

public section

open Set Topology

namespace PaperLib

namespace Equiv.Perm

section Basic

variable {X : Type*}

/-- The orbit of `q : X` under the pointwise stabilizer of `S : Set X` inside a subgroup
`G : Subgroup (Equiv.Perm X)`. -/
@[expose] def stabilizerOrbit (G : Subgroup (Equiv.Perm X)) (S : Set X) (q : X) :
    Set X :=
  {y : X | ∃ g ∈ G, (∀ x ∈ S, g x = x) ∧ g q = y}

/-- Unfolding lemma for `PaperLib.Equiv.Perm.stabilizerOrbit`. -/
theorem stabilizerOrbit_def (G : Subgroup (Equiv.Perm X)) (S : Set X) (q : X) :
    stabilizerOrbit G S q = {y : X | ∃ g ∈ G, (∀ x ∈ S, g x = x) ∧ g q = y} :=
  rfl

/-- Membership characterization for `PaperLib.Equiv.Perm.stabilizerOrbit`. -/
@[grind =]
theorem mem_stabilizerOrbit_iff {G : Subgroup (Equiv.Perm X)} {S : Set X} {q y : X} :
    y ∈ stabilizerOrbit G S q ↔ ∃ g ∈ G, (∀ x ∈ S, g x = x) ∧ g q = y :=
  Iff.rfl

/-- A subgroup `G ≤ Equiv.Perm X` has *no algebraicity* if for every finite subset `S ⊆ X` and
every `q ∉ S`, the `G`-stabilizer orbit `{g q | g ∈ G, ∀ x ∈ S, g x = x}` is infinite. -/
@[expose] def HasNoAlgebraicity (G : Subgroup (Equiv.Perm X)) : Prop :=
  ∀ S : Set X, S.Finite → ∀ q : X, q ∉ S → (stabilizerOrbit G S q).Infinite

/-- Unfolding lemma for `PaperLib.Equiv.Perm.HasNoAlgebraicity`. -/
theorem hasNoAlgebraicity_def (G : Subgroup (Equiv.Perm X)) :
    HasNoAlgebraicity G ↔
      ∀ S : Set X, S.Finite → ∀ q : X, q ∉ S → (stabilizerOrbit G S q).Infinite :=
  Iff.rfl

/-- Equivalence characterization of `PaperLib.Equiv.Perm.HasNoAlgebraicity`. -/
@[grind =]
theorem hasNoAlgebraicity_iff (G : Subgroup (Equiv.Perm X)) :
    HasNoAlgebraicity G ↔
      ∀ S : Set X, S.Finite → ∀ q : X, q ∉ S →
        {y : X | ∃ g ∈ G, (∀ x ∈ S, g x = x) ∧ g q = y}.Infinite :=
  Iff.rfl

/-- Extract the infinitude of a stabilizer orbit from `HasNoAlgebraicity`. -/
theorem HasNoAlgebraicity.infinite_stabilizerOrbit {G : Subgroup (Equiv.Perm X)}
    (hG : HasNoAlgebraicity G) {S : Set X} (hS : S.Finite) {q : X} (hq : q ∉ S) :
    (stabilizerOrbit G S q).Infinite :=
  hG S hS q hq

/-- Monotonicity of `PaperLib.Equiv.Perm.HasNoAlgebraicity` under passing to a larger subgroup. -/
theorem HasNoAlgebraicity.mono {G H : Subgroup (Equiv.Perm X)}
    (hGH : G ≤ H) (hG : HasNoAlgebraicity G) : HasNoAlgebraicity H := by
  intro S hS q hq
  refine (hG S hS q hq).mono ?_
  rintro y ⟨g, hgG, hfix, rfl⟩
  exact ⟨g, hGH hgG, hfix, rfl⟩

/-- Domain of a partial bijection `b : X ≃. X`. -/
@[expose] def pEquivDom (b : X ≃. X) : Set X :=
  {x : X | (b x).isSome}

/-- Unfolding lemma for `PaperLib.Equiv.Perm.pEquivDom`. -/
theorem pEquivDom_def (b : X ≃. X) : pEquivDom b = {x : X | (b x).isSome} :=
  rfl

/-- Membership characterization for `PaperLib.Equiv.Perm.pEquivDom`. -/
@[simp, grind =]
theorem mem_pEquivDom_iff {b : X ≃. X} {x : X} : x ∈ pEquivDom b ↔ (b x).isSome :=
  Iff.rfl

/-- Image (range) of a partial bijection `b : X ≃. X`. -/
@[expose] def pEquivImg (b : X ≃. X) : Set X :=
  {y : X | (b.symm y).isSome}

/-- Unfolding lemma for `PaperLib.Equiv.Perm.pEquivImg`. -/
theorem pEquivImg_def (b : X ≃. X) : pEquivImg b = {y : X | (b.symm y).isSome} :=
  rfl

/-- Membership characterization for `PaperLib.Equiv.Perm.pEquivImg`. -/
@[simp, grind =]
theorem mem_pEquivImg_iff {b : X ≃. X} {y : X} : y ∈ pEquivImg b ↔ (b.symm y).isSome :=
  Iff.rfl

/-- A permutation `g : Equiv.Perm X` extends a partial bijection `b : X ≃. X` when `b x = some y`
implies `g x = y`. -/
@[expose] def ExtendsPEquiv (g : Equiv.Perm X) (b : X ≃. X) : Prop :=
  ∀ x y : X, b x = some y → g x = y

/-- Equivalence characterization of `PaperLib.Equiv.Perm.ExtendsPEquiv`. -/
@[grind =]
theorem extendsPEquiv_iff (g : Equiv.Perm X) (b : X ≃. X) :
    ExtendsPEquiv g b ↔ ∀ x y : X, b x = some y → g x = y :=
  Iff.rfl

/-- Apply `ExtendsPEquiv` to a point `x` with `b x = some y`. -/
theorem ExtendsPEquiv.apply {g : Equiv.Perm X} {b : X ≃. X}
    (h : ExtendsPEquiv g b) {x y : X} (hxy : b x = some y) : g x = y :=
  h x y hxy

/-- If `b x = some y`, then `y` belongs to the image of `b`. -/
theorem mem_pEquivImg_of_eq_some {b : X ≃. X} {x y : X} (h : b x = some y) :
    y ∈ pEquivImg b := by
  rw [mem_pEquivImg_iff, Option.isSome_iff_exists]
  exact ⟨x, b.eq_some_iff.mpr h⟩

/-- If `b x = some y`, then `x` belongs to the domain of `b`. -/
theorem mem_pEquivDom_of_eq_some {b : X ≃. X} {x y : X} (h : b x = some y) :
    x ∈ pEquivDom b := by
  rw [mem_pEquivDom_iff, Option.isSome_iff_exists]
  exact ⟨y, h⟩

/-- Every element in the image of `b` has a preimage in `X` under `b`. -/
theorem eq_some_of_mem_pEquivImg {b : X ≃. X} {y : X} (hy : y ∈ pEquivImg b) :
    ∃ x : X, b x = some y := by
  rw [mem_pEquivImg_iff, Option.isSome_iff_exists] at hy
  obtain ⟨x, hx⟩ := hy
  exact ⟨x, b.eq_some_iff.mp hx⟩

/-- Extend a partial bijection `b` by a single pair `(q, a)` when `q ∉ pEquivDom b` and
`a ∉ pEquivImg b`, using `Classical.decEq` internally so no `[DecidableEq X]` is required on
the signature. -/
noncomputable def pEquivInsert (b : X ≃. X) (q a : X)
    (hq : q ∉ pEquivDom b) (ha : a ∉ pEquivImg b) : X ≃. X := by
  classical
  refine
    { toFun := fun x ↦ if x = q then some a else b x
      invFun := fun y ↦ if y = a then some q else b.symm y
      inv := fun x y ↦ ?_ }
  split_ifs with hy hx hx
  · subst hy hx
    simp
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · injection h with hxq
      exact False.elim (hx hxq.symm)
    · exfalso
      apply ha
      rw [← hy]
      exact mem_pEquivImg_of_eq_some h
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exfalso
      apply hq
      rw [← hx]
      exact mem_pEquivDom_of_eq_some (b.eq_some_iff.mp h)
    · injection h with hya
      exact False.elim (hy hya.symm)
  · exact b.eq_some_iff

/-- Applying `pEquivInsert b q a` at `q` returns `some a`. -/
@[simp]
theorem pEquivInsert_apply_self (b : X ≃. X) (q a : X)
    (hq : q ∉ pEquivDom b) (ha : a ∉ pEquivImg b) :
    pEquivInsert b q a hq ha q = some a := by
  classical
  change (if q = q then some a else b q) = some a
  simp

/-- Applying `pEquivInsert b q a` at `x ≠ q` agrees with `b x`. -/
@[simp]
theorem pEquivInsert_apply_of_ne (b : X ≃. X) {q a x : X}
    (hq : q ∉ pEquivDom b) (ha : a ∉ pEquivImg b) (hx : x ≠ q) :
    pEquivInsert b q a hq ha x = b x := by
  classical
  change (if x = q then some a else b x) = b x
  simp [hx]

/-- Extending `pEquivInsert b q a` is equivalent to extending `b` and sending `q` to `a`. -/
theorem extendsPEquiv_pEquivInsert_iff (g : Equiv.Perm X) (b : X ≃. X) {q a : X}
    (hq : q ∉ pEquivDom b) (ha : a ∉ pEquivImg b) :
    ExtendsPEquiv g (pEquivInsert b q a hq ha) ↔ ExtendsPEquiv g b ∧ g q = a := by
  constructor
  · intro hg
    refine ⟨fun x y hxy ↦ ?_, hg q a (pEquivInsert_apply_self b q a hq ha)⟩
    have hxq : x ≠ q := fun h ↦ hq (h ▸ mem_pEquivDom_of_eq_some hxy)
    exact hg x y ((pEquivInsert_apply_of_ne b hq ha hxq).trans hxy)
  · rintro ⟨hgb, hgq⟩ x y hxy
    by_cases hxq : x = q
    · subst hxq
      rw [pEquivInsert_apply_self] at hxy
      injection hxy with hya
      exact hgq.trans hya
    · rw [pEquivInsert_apply_of_ne b hq ha hxq] at hxy
      exact hgb x y hxy

/-- A partial bijection with finite domain has finite image. -/
theorem finite_pEquivImg_of_finite_pEquivDom {b : X ≃. X} (hb : (pEquivDom b).Finite) :
    (pEquivImg b).Finite := by
  have hsub : pEquivImg b ⊆ Set.range fun x : pEquivDom b ↦ (b x.val).get x.property := by
    intro y hy
    obtain ⟨x, hx⟩ := eq_some_of_mem_pEquivImg hy
    exact ⟨⟨x, mem_pEquivDom_of_eq_some hx⟩, by simp [hx]⟩
  have : Finite (pEquivDom b) := hb.to_subtype
  exact (Set.finite_range _).subset hsub

private theorem hasNoAlgebraicity_imp_forall_pEquiv {G : Subgroup (Equiv.Perm X)}
    (hG : HasNoAlgebraicity G) :
    ∀ b : X ≃. X, (pEquivDom b).Finite → (∃ g ∈ G, ExtendsPEquiv g b) →
      ∀ q : X, (hq : q ∉ pEquivDom b) →
        {a : X | ∃ (ha : a ∉ pEquivImg b) (g : Equiv.Perm X),
          g ∈ G ∧ ExtendsPEquiv g (pEquivInsert b q a hq ha)}.Infinite := by
  intro b hb ⟨gb, hgbG, hgb⟩ q hq
  let S : Set X := pEquivImg b
  have hS : S.Finite := finite_pEquivImg_of_finite_pEquivDom hb
  have hgbq : gb q ∉ S := by
    intro hy
    obtain ⟨x, hx⟩ := eq_some_of_mem_pEquivImg hy
    have hxq : x = q := gb.injective (hgb x (gb q) hx)
    exact hq (hxq ▸ mem_pEquivDom_of_eq_some hx)
  refine (hG S hS (gb q) hgbq).mono ?_
  rintro a ⟨ga, hgaG, hfix, hgaq⟩
  have haS : a ∉ S := fun ha ↦ hgbq ((ga.injective (hgaq.trans (hfix a ha).symm)).symm ▸ ha)
  refine ⟨haS, ga * gb, mul_mem hgaG hgbG, ?_⟩
  rw [extendsPEquiv_pEquivInsert_iff]
  refine ⟨fun x y hxy ↦ ?_, hgaq⟩
  change ga (gb x) = y
  rw [hgb x y hxy]
  exact hfix y (mem_pEquivImg_of_eq_some hxy)

private theorem hasNoAlgebraicity_of_forall_pEquiv {G : Subgroup (Equiv.Perm X)}
    (hExt : ∀ b : X ≃. X, (pEquivDom b).Finite → (∃ g ∈ G, ExtendsPEquiv g b) →
      ∀ q : X, (hq : q ∉ pEquivDom b) →
        {a : X | ∃ (ha : a ∉ pEquivImg b) (g : Equiv.Perm X),
          g ∈ G ∧ ExtendsPEquiv g (pEquivInsert b q a hq ha)}.Infinite) :
    HasNoAlgebraicity G := by
  classical
  intro S hS q hq
  let b : X ≃. X := PEquiv.ofSet S
  have hbdom : pEquivDom b = S := by
    ext x
    simp [b, mem_pEquivDom_iff, Option.isSome_iff_exists]
  have hbFin : (pEquivDom b).Finite := hbdom ▸ hS
  have h1G : ∃ g ∈ G, ExtendsPEquiv g b := by
    refine ⟨1, one_mem G, fun x y hxy ↦ ?_⟩
    simp only [b, PEquiv.ofSet_eq_some_iff] at hxy
    exact hxy.1.symm
  have hinf := hExt b hbFin h1G q (hbdom ▸ hq)
  refine hinf.mono ?_
  rintro a ⟨_, g, hgG, hgext⟩
  rw [extendsPEquiv_pEquivInsert_iff] at hgext
  refine ⟨g, hgG, fun x hx ↦ hgext.1 x x ?_, hgext.2⟩
  simp [b, hx]

/-- **Folklore characterization of no algebraicity**: a subgroup `G ≤ Equiv.Perm X` has no
algebraicity if and only if every finite partial bijection extending to `G` can be extended at any
point `q ∉ pEquivDom b` to infinitely many images `a` (avoiding `pEquivImg b` so `b ∪ {(q, a)}`
remains a partial bijection). -/
theorem hasNoAlgebraicity_iff_forall_pEquiv (G : Subgroup (Equiv.Perm X)) :
    HasNoAlgebraicity G ↔
      ∀ b : X ≃. X, (pEquivDom b).Finite → (∃ g ∈ G, ExtendsPEquiv g b) →
        ∀ q : X, (hq : q ∉ pEquivDom b) →
          {a : X | ∃ (ha : a ∉ pEquivImg b) (g : Equiv.Perm X),
            g ∈ G ∧ ExtendsPEquiv g (pEquivInsert b q a hq ha)}.Infinite :=
  ⟨hasNoAlgebraicity_imp_forall_pEquiv, hasNoAlgebraicity_of_forall_pEquiv⟩

/-- Every subgroup of `Equiv.Perm X` containing the finitary symmetric group `Equiv.Perm.finitary X`
on an infinite set `X` has no algebraicity. -/
theorem hasNoAlgebraicity_of_finitary_le [Infinite X] {G : Subgroup (Equiv.Perm X)}
    (hfin : Equiv.Perm.finitary X ≤ G) : HasNoAlgebraicity G := by
  classical
  intro S hS q hq
  have hcompInf : (Sᶜ : Set X).Infinite := hS.infinite_compl
  refine (hcompInf.sdiff (Set.finite_singleton q)).mono ?_
  intro y hy
  refine ⟨Equiv.swap q y, hfin (Equiv.Perm.swap_mem_finitary q y), fun x hx ↦ ?_,
    Equiv.swap_apply_left q y⟩
  exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hq (h ▸ hx)) (fun h ↦ hy.1 (h ▸ hx))

/-- Every dense subgroup of `Equiv.Perm X` (for the pointwise convergence topology on an infinite
discrete space `X`) has no algebraicity. -/
theorem hasNoAlgebraicity_of_dense [Infinite X] {G : Subgroup (Equiv.Perm X)}
    [TopologicalSpace X] [DiscreteTopology X]
    (hdense : Dense (G : Set (Equiv.Perm X))) :
    HasNoAlgebraicity G := by
  classical
  intro S hS q hq
  refine hS.infinite_compl.mono ?_
  intro y hy
  have hmem : Equiv.swap q y ∈ closure (G : Set (Equiv.Perm X)) :=
    hdense.closure_eq ▸ Set.mem_univ _
  let U : Set (Equiv.Perm X) :=
    (fixingSubgroup (Equiv.Perm X) S : Set (Equiv.Perm X)) ∩ {σ : Equiv.Perm X | σ q = y}
  have hUopen : IsOpen U :=
    (Equiv.Perm.isOpen_fixingSubgroup hS).inter
      ((isOpen_discrete ({y} : Set X)).preimage (Equiv.Perm.continuous_apply q))
  have hswap_in : Equiv.swap q y ∈ U := by
    refine ⟨?_, Equiv.swap_apply_left q y⟩
    simp only [SetLike.mem_coe, mem_fixingSubgroup_iff, Equiv.Perm.smul_def]
    intro x hx
    exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hq (h ▸ hx)) (fun h ↦ hy (h ▸ hx))
  obtain ⟨g, ⟨hgfix, hgq⟩, hgG⟩ := mem_closure_iff.mp hmem U hUopen hswap_in
  simp only [SetLike.mem_coe, mem_fixingSubgroup_iff, Equiv.Perm.smul_def] at hgfix
  exact ⟨g, hgG, hgfix, hgq⟩

example : HasNoAlgebraicity (Equiv.Perm.finitary ℕ) :=
  hasNoAlgebraicity_of_finitary_le le_rfl

example : HasNoAlgebraicity (⊤ : Subgroup (Equiv.Perm ℕ)) :=
  hasNoAlgebraicity_of_finitary_le le_top

end Basic

end Equiv.Perm

end PaperLib
