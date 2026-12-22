/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Coxeter.FullyCommutative

import TauCeti.GroupTheory.Coxeter.Geometric.Basic

/-!
# Reflection Generating Sets, Reflection Cocycles, and Dyer's Characterization

This module develops abstract reflection generating sets, reflection sets (conjugacy closures),
Dyer's twisted reflection cocycles under symmetric difference, and Dyer's theorem characterizing
subset-presented Coxeter systems via the existence and uniqueness of reflection cocycles. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `ReflectionSystem.IsReflectionGeneratingSet`: a subset `R : Set G` of non-identity involutions
  generating `G`.
* `ReflectionSystem.reflectionSet`: the conjugacy closure `⋃ g : G, g R g⁻¹` of `R : Set G`.
* `ReflectionSystem.IsReflectionCocycle`: Dyer's twisted symmetric-difference cocycle predicate
  on `N : G → Set G` for `(G, R)`.
* `ReflectionSystem.IsCoxeterGeneratingSet`, `ReflectionSystem.IsRightAngledCoxeterGeneratingSet`:
  subset-presented (right-angled) Coxeter generating sets.
* `ReflectionSystem.IsReflectionGeneratingSet.coxeterMatrix`: the `CoxeterMatrix S` with
  `(r, s)`-entry `orderOf (r * s)` attached to a reflection generating set `S`.

## Main results

* `ReflectionSystem.IsReflectionCocycle.map_one`, `ReflectionSystem.IsReflectionCocycle.map_inv`,
  `ReflectionSystem.IsReflectionCocycle.map_mul_generator`,
  `ReflectionSystem.IsReflectionCocycle.unique`: basic identities and uniqueness of reflection
  cocycles.
* `CoxeterSystem.isReflectionGeneratingSet_range_simple`,
  `CoxeterSystem.reflectionSet_range_simple`,
  `CoxeterSystem.isReflectionCocycle_leftInversions_range_simple`,
  `CoxeterSystem.isCoxeterGeneratingSet_range_simple`,
  `CoxeterSystem.isReflectionGeneratingSet_of_simple_eq`,
  `CoxeterSystem.reflectionSet_eq_of_simple_eq`,
  `CoxeterSystem.isReflectionCocycle_leftInversions_of_simple_eq`,
  `CoxeterSystem.leftInversions_eq_reflectionSet_sep_of_simple_eq`: forward identification of the
  simple reflections and left inversion map of any `CoxeterSystem` with a reflection cocycle.
* `ReflectionSystem.exists_coxeterSystem_of_isReflectionCocycle`,
  `ReflectionSystem.isCoxeterGeneratingSet_iff`,
  `ReflectionSystem.existsUnique_isReflectionCocycle_of_isCoxeterGeneratingSet`: Dyer's converse
  construction and characterization of subset-presented Coxeter systems.

## References

* M. Dyer, *Hecke algebras and reflections in Coxeter groups*, PhD thesis, University of Sydney,
  1987, Lemmas 1.2–1.3.
* M. Dyer, *Reflection subgroups of Coxeter systems*, J. Algebra **135** (1990), 57–73,
  `doi:10.1016/0021-8693(90)90149-i`, Section 1.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Springer-Verlag, 2002,
  `ISBN 3-540-42650-7`, Chapter IV, §1.4–1.7.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge University Press, 1990,
  `doi:10.1017/cbo9780511623646`, §5.6.
* Harrison Gimenez, *On the Weak Right Order of a Right-Angled Coxeter System*, arXiv:2606.21104
  (2026) (source licensed under CC BY 4.0).

## Tags

Coxeter group, Coxeter system, reflection cocycle, Dyer theorem, exchange condition
-/

public section

/-! ### Reflection generating sets and reflection cocycles -/

namespace ReflectionSystem

/-- `R : Set G` is a *reflection generating set* if every `r ∈ R` satisfies `r ≠ 1 ∧ r ^ 2 = 1`
and `Subgroup.closure R = ⊤`. -/
def IsReflectionGeneratingSet {G : Type*} [Group G] (R : Set G) : Prop :=
  (∀ r ∈ R, r ≠ 1 ∧ r ^ 2 = 1) ∧ Subgroup.closure R = ⊤

theorem isReflectionGeneratingSet_def {G : Type*} [Group G] (R : Set G) :
    IsReflectionGeneratingSet R = ((∀ r ∈ R, r ≠ 1 ∧ r ^ 2 = 1) ∧ Subgroup.closure R = ⊤) := (rfl)

@[grind =] theorem isReflectionGeneratingSet_iff {G : Type*} [Group G] {R : Set G} :
    IsReflectionGeneratingSet R ↔ (∀ r ∈ R, r ≠ 1 ∧ r ^ 2 = 1) ∧ Subgroup.closure R = ⊤ :=
  Iff.rfl

/-- The conjugacy closure `T(G, R) = ⋃ g : G, g R g⁻¹` associated to `R : Set G`. -/
def reflectionSet {G : Type*} [Group G] (R : Set G) : Set G :=
  ⋃ g : G, (fun r ↦ g * r * g⁻¹) '' R

theorem reflectionSet_def {G : Type*} [Group G] (R : Set G) :
    reflectionSet R = ⋃ g : G, (fun r ↦ g * r * g⁻¹) '' R := (rfl)

@[simp, grind =] theorem mem_reflectionSet {G : Type*} [Group G] {R : Set G} {t : G} :
    t ∈ reflectionSet R ↔ ∃ g : G, ∃ r ∈ R, g * r * g⁻¹ = t := by
  simp [reflectionSet]

/-- Every element of `R` belongs to `reflectionSet R`. -/
theorem subset_reflectionSet {G : Type*} [Group G] (R : Set G) : R ⊆ reflectionSet R :=
  fun r hr ↦ mem_reflectionSet.mpr ⟨1, r, hr, by simp⟩

/-- `N : G → Set G` is a *reflection cocycle* for `(G, R)` (Dyer 1987, 1990) if `N g ⊆
reflectionSet R`, `N r = {r}` on `R`, and `N (x * y) = symmDiff (N x) (x (N y) x⁻¹)`. -/
def IsReflectionCocycle {G : Type*} [Group G] (R : Set G) (N : G → Set G) : Prop :=
  (∀ g : G, N g ⊆ reflectionSet R) ∧ (∀ r ∈ R, N r = {r}) ∧
    ∀ x y : G, N (x * y) = symmDiff (N x) ((fun t ↦ x * t * x⁻¹) '' N y)

theorem isReflectionCocycle_def {G : Type*} [Group G] (R : Set G) (N : G → Set G) :
    IsReflectionCocycle R N =
      ((∀ g : G, N g ⊆ reflectionSet R) ∧ (∀ r ∈ R, N r = {r}) ∧
        ∀ x y : G, N (x * y) = symmDiff (N x) ((fun t ↦ x * t * x⁻¹) '' N y)) := (rfl)

@[grind =] theorem isReflectionCocycle_iff {G : Type*} [Group G] {R : Set G} {N : G → Set G} :
    IsReflectionCocycle R N ↔
      (∀ g : G, N g ⊆ reflectionSet R) ∧ (∀ r ∈ R, N r = {r}) ∧
        ∀ x y : G, N (x * y) = symmDiff (N x) ((fun t ↦ x * t * x⁻¹) '' N y) := Iff.rfl

/-- `S : Set W` is a *Coxeter generating set* if `S` indexes a `CoxeterSystem M W` with
`cs.simple s = s` for all `s : S`. -/
def IsCoxeterGeneratingSet {W : Type*} [Group W] (S : Set W) : Prop :=
  ∃ (M : CoxeterMatrix S) (cs : CoxeterSystem M W), ∀ s : S, cs.simple s = (s : W)

theorem isCoxeterGeneratingSet_def {W : Type*} [Group W] (S : Set W) :
    IsCoxeterGeneratingSet S =
      (∃ (M : CoxeterMatrix S) (cs : CoxeterSystem M W), ∀ s : S, cs.simple s = (s : W)) := (rfl)

@[grind =] theorem isCoxeterGeneratingSet_iff_exists {W : Type*} [Group W] {S : Set W} :
    IsCoxeterGeneratingSet S ↔
      ∃ (M : CoxeterMatrix S) (cs : CoxeterSystem M W), ∀ s : S, cs.simple s = (s : W) := Iff.rfl

/-- `S : Set W` is a *right-angled Coxeter generating set* if `S` indexes a right-angled
`CoxeterSystem M W` with `cs.simple s = s` for all `s : S`. -/
def IsRightAngledCoxeterGeneratingSet {W : Type*} [Group W] (S : Set W) : Prop :=
  ∃ (M : CoxeterMatrix S) (cs : CoxeterSystem M W), M.IsRightAngled ∧ ∀ s : S, cs.simple s = (s : W)

theorem isRightAngledCoxeterGeneratingSet_def {W : Type*} [Group W] (S : Set W) :
    IsRightAngledCoxeterGeneratingSet S =
      (∃ (M : CoxeterMatrix S) (cs : CoxeterSystem M W),
        M.IsRightAngled ∧ ∀ s : S, cs.simple s = (s : W)) := (rfl)

@[grind =] theorem isRightAngledCoxeterGeneratingSet_iff_exists {W : Type*} [Group W]
    {S : Set W} :
    IsRightAngledCoxeterGeneratingSet S ↔
      ∃ (M : CoxeterMatrix S) (cs : CoxeterSystem M W),
        M.IsRightAngled ∧ ∀ s : S, cs.simple s = (s : W) := Iff.rfl

/-- Every right-angled Coxeter generating set is a Coxeter generating set. -/
theorem IsRightAngledCoxeterGeneratingSet.isCoxeterGeneratingSet {W : Type*} [Group W] {S : Set W}
    (h : IsRightAngledCoxeterGeneratingSet S) : IsCoxeterGeneratingSet S :=
  let ⟨M, cs, _, hs⟩ := h
  ⟨M, cs, hs⟩

namespace IsReflectionCocycle

variable {G : Type*} [Group G] {R : Set G} {N : G → Set G}

/-- Any reflection cocycle sends `1` to `∅`. -/
theorem map_one (hN : IsReflectionCocycle R N) : N 1 = ∅ := by
  have h := hN.2.2 1 1
  rw [mul_one] at h
  have himg : (fun t : G ↦ 1 * t * 1⁻¹) '' N 1 = N 1 := by simp
  rwa [himg, symmDiff_self, Set.bot_eq_empty] at h

/-- Value of a reflection cocycle on `x⁻¹`. -/
theorem map_inv (hN : IsReflectionCocycle R N) (x : G) :
    N x⁻¹ = (fun t ↦ x⁻¹ * t * x) '' N x := by
  have h := hN.2.2 x⁻¹ x
  rw [inv_mul_cancel, hN.map_one, inv_inv] at h
  exact symmDiff_eq_bot.mp h.symm

/-- Right-multiplication step of a reflection cocycle by `r ∈ R`. -/
theorem map_mul_generator (hN : IsReflectionCocycle R N) (w : G) {r : G} (hr : r ∈ R) :
    N (w * r) = symmDiff (N w) {w * r * w⁻¹} := by
  rw [hN.2.2 w r, hN.2.1 r hr, Set.image_singleton]

/-- **Uniqueness of reflection cocycles** (Dyer 1987, 1990). -/
theorem unique (hR : IsReflectionGeneratingSet R) {N₁ N₂ : G → Set G}
    (h₁ : IsReflectionCocycle R N₁) (h₂ : IsReflectionCocycle R N₂) : N₁ = N₂ := by
  let H : Subgroup G :=
    { carrier := {w : G | N₁ w = N₂ w}
      one_mem' := by simp [h₁.map_one, h₂.map_one]
      mul_mem' := fun {x y} hx hy ↦ by
        change N₁ (x * y) = N₂ (x * y)
        rw [h₁.2.2, h₂.2.2, hx, hy]
      inv_mem' := fun {x} hx ↦ by
        change N₁ x⁻¹ = N₂ x⁻¹
        rw [h₁.map_inv, h₂.map_inv, hx] }
  have hle : (⊤ : Subgroup G) ≤ H := by
    rw [← hR.2, Subgroup.closure_le]
    intro r hr
    change N₁ r = N₂ r
    rw [h₁.2.1 r hr, h₂.2.1 r hr]
  exact funext fun w ↦ hle (Subgroup.mem_top w)

end IsReflectionCocycle

end ReflectionSystem

/-! ### Forward direction: left inversions of a Coxeter system form a reflection cocycle -/

namespace CoxeterSystem

section DyerForward

open ReflectionSystem

variable {W : Type*} [Group W]

/-- `Set.range cs.simple` is a reflection generating set of `W`. -/
theorem isReflectionGeneratingSet_range_simple {B : Type*} {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) : IsReflectionGeneratingSet (Set.range cs.simple) := by
  refine ⟨?_, cs.subgroupClosure_range_simple⟩
  rintro _ ⟨i, rfl⟩
  exact ⟨cs.simple_ne_one i, cs.simple_sq i⟩

/-- `reflectionSet (Set.range cs.simple)` equals `{t : W | cs.IsReflection t}`. -/
theorem reflectionSet_range_simple {B : Type*} {M : CoxeterMatrix B} (cs : CoxeterSystem M W) :
    reflectionSet (Set.range cs.simple) = {t : W | cs.IsReflection t} := by
  ext t
  change t ∈ reflectionSet (Set.range cs.simple) ↔ cs.IsReflection t
  rw [mem_reflectionSet, IsReflection]
  refine ⟨?_, ?_⟩
  · rintro ⟨g, _, ⟨i, rfl⟩, rfl⟩
    exact ⟨g, i, rfl⟩
  · rintro ⟨g, i, rfl⟩
    exact ⟨g, cs.simple i, ⟨i, rfl⟩, rfl⟩

/-- `cs.leftInversions` is a reflection cocycle for `(W, Set.range cs.simple)`. -/
theorem isReflectionCocycle_leftInversions_range_simple {B : Type*} {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) : IsReflectionCocycle (Set.range cs.simple) cs.leftInversions := by
  refine ⟨fun _ _ ht ↦ ?_, ?_, cs.leftInversions_mul⟩
  · rw [cs.reflectionSet_range_simple]
    exact cs.isReflection_of_mem_leftInversions ht
  · rintro _ ⟨i, rfl⟩
    exact cs.leftInversions_simple i

/-- `Set.range cs.simple` is a Coxeter generating set of `W`. -/
theorem isCoxeterGeneratingSet_range_simple {B : Type*} {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) : IsCoxeterGeneratingSet (Set.range cs.simple) := by
  let e : B ≃ Set.range cs.simple := Equiv.ofInjective cs.simple cs.simple_injective
  refine ⟨M.reindex e, cs.reindex e, fun s ↦ ?_⟩
  rw [reindex_simple]
  exact Equiv.apply_ofInjective_symm cs.simple_injective s

/-- If `cs.simple s = s` for all `s : S`, then `S` is a reflection generating set of `W`. -/
theorem isReflectionGeneratingSet_of_simple_eq {S : Set W} {M : CoxeterMatrix S}
    (cs : CoxeterSystem M W) (hs : ∀ s : S, cs.simple s = (s : W)) :
    IsReflectionGeneratingSet S := by
  have hrange : Set.range cs.simple = S := by
    ext x
    simp only [Set.mem_range, hs]
    exact ⟨fun ⟨s, hx⟩ ↦ hx ▸ s.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  exact hrange ▸ cs.isReflectionGeneratingSet_range_simple

/-- If `cs.simple s = s` for all `s : S`, then `reflectionSet S = {t : W | cs.IsReflection t}`. -/
theorem reflectionSet_eq_of_simple_eq {S : Set W} {M : CoxeterMatrix S}
    (cs : CoxeterSystem M W) (hs : ∀ s : S, cs.simple s = (s : W)) :
    reflectionSet S = {t : W | cs.IsReflection t} := by
  ext t
  change t ∈ reflectionSet S ↔ cs.IsReflection t
  rw [mem_reflectionSet, IsReflection]
  exact ⟨fun ⟨g, r, hr, heq⟩ ↦ ⟨g, ⟨r, hr⟩, by rw [hs]; exact heq.symm⟩,
    fun ⟨g, s, heq⟩ ↦ ⟨g, s.val, s.property, by rw [← hs]; exact heq.symm⟩⟩

/-- If `cs.simple s = s` for all `s : S`, then `cs.leftInversions` is a reflection cocycle for
`(W, S)`. -/
theorem isReflectionCocycle_leftInversions_of_simple_eq {S : Set W} {M : CoxeterMatrix S}
    (cs : CoxeterSystem M W) (hs : ∀ s : S, cs.simple s = (s : W)) :
    IsReflectionCocycle S cs.leftInversions := by
  refine ⟨fun _ _ ht ↦ ?_, fun r hr ↦ ?_, cs.leftInversions_mul⟩
  · rw [cs.reflectionSet_eq_of_simple_eq hs]
    exact cs.isReflection_of_mem_leftInversions ht
  · simpa [hs ⟨r, hr⟩] using cs.leftInversions_simple ⟨r, hr⟩

/-- Description `cs.leftInversions w = {t ∈ reflectionSet S | cs.length (t * w) < cs.length w}`. -/
theorem leftInversions_eq_reflectionSet_sep_of_simple_eq {S : Set W} {M : CoxeterMatrix S}
    (cs : CoxeterSystem M W) (hs : ∀ s : S, cs.simple s = (s : W)) (w : W) :
    cs.leftInversions w = {t ∈ reflectionSet S | cs.length (t * w) < cs.length w} := by
  rw [cs.reflectionSet_eq_of_simple_eq hs]
  ext t
  simp [cs.mem_leftInversions, IsLeftInversion]

end DyerForward

end CoxeterSystem

/-! ### Converse direction: Dyer's construction via the Exchange Condition -/

namespace ReflectionSystem

section DyerConverse

variable {W : Type*} [Group W] {S : Set W}

private lemma gen_mul_self (hS : IsReflectionGeneratingSet S) (s : S) : (s : W) * (s : W) = 1 := by
  simpa [pow_two] using (hS.1 s.val s.property).2

private lemma gen_inv (hS : IsReflectionGeneratingSet S) (s : S) : (s : W)⁻¹ = (s : W) :=
  inv_eq_of_mul_eq_one_right (gen_mul_self hS s)

/-- Coxeter matrix on a reflection generating set `S` with `(r, s)`-entry `orderOf (r * s)`. -/
noncomputable def IsReflectionGeneratingSet.coxeterMatrix (hS : IsReflectionGeneratingSet S) :
    CoxeterMatrix S where
  M := Matrix.of fun r s ↦ orderOf ((r : W) * (s : W))
  isSymm := Matrix.ext fun r s ↦ by
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    have hinv := orderOf_inv ((r : W) * (s : W))
    rwa [mul_inv_rev, gen_inv hS r, gen_inv hS s] at hinv
  diagonal s := by simp [gen_mul_self hS s]
  off_diagonal r s hrs hord := hrs <| Subtype.ext <|
    (eq_inv_of_mul_eq_one_left (orderOf_eq_one_iff.mp hord)).trans (gen_inv hS s)

@[simp, grind =] theorem IsReflectionGeneratingSet.coxeterMatrix_apply
    (hS : IsReflectionGeneratingSet S) (r s : S) :
    hS.coxeterMatrix r s = orderOf ((r : W) * (s : W)) := (rfl)

private noncomputable def cocycleLiftHom (hS : IsReflectionGeneratingSet S) :
    hS.coxeterMatrix.Group →* W :=
  hS.coxeterMatrix.toCoxeterSystem.lift
    ⟨fun s : S ↦ (s : W), fun r s ↦ pow_orderOf_eq_one ((r : W) * (s : W))⟩

private lemma cocycleLiftHom_simple (hS : IsReflectionGeneratingSet S) (s : S) :
    cocycleLiftHom hS (hS.coxeterMatrix.toCoxeterSystem.simple s) = (s : W) :=
  hS.coxeterMatrix.toCoxeterSystem.lift_apply_simple _ s

private lemma cocycleLiftHom_wordProd (hS : IsReflectionGeneratingSet S) (ω : List S) :
    cocycleLiftHom hS (hS.coxeterMatrix.toCoxeterSystem.wordProd ω) = (ω.map Subtype.val).prod := by
  induction ω with
  | nil => simp
  | cons s ω ih =>
    rw [hS.coxeterMatrix.toCoxeterSystem.wordProd_cons, map_mul, cocycleLiftHom_simple,
      List.map_cons, List.prod_cons, ih]

private lemma exists_word_of_isReflectionGeneratingSet (hS : IsReflectionGeneratingSet S)
    (w : W) : ∃ ω : List S, (ω.map Subtype.val).prod = w := by
  refine Subgroup.closure_induction (p := fun x _ ↦ ∃ ω : List S, (ω.map Subtype.val).prod = x)
    (fun x hx ↦ ⟨[⟨x, hx⟩], by simp⟩) ⟨[], by simp⟩
    (fun _ _ _ _ ⟨ω₁, h₁⟩ ⟨ω₂, h₂⟩ ↦
      ⟨ω₁ ++ ω₂, by rw [List.map_append, List.prod_append, h₁, h₂]⟩) ?_
    (hS.2.symm ▸ Subgroup.mem_top w)
  rintro x - ⟨ω, rfl⟩
  refine ⟨ω.reverse, ?_⟩
  induction ω with
  | nil => simp
  | cons s ω ih =>
    rw [List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, List.map_cons, List.prod_cons, mul_inv_rev, ih, gen_inv hS s]

private lemma finite_cocycle (hS : IsReflectionGeneratingSet S) {N : W → Set W}
    (hN : IsReflectionCocycle S N) (w : W) : (N w).Finite := by
  obtain ⟨ω, rfl⟩ := exists_word_of_isReflectionGeneratingSet hS w
  induction ω using List.reverseRecOn with
  | nil => simp [hN.map_one]
  | append_singleton ω s ih =>
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      hN.map_mul_generator _ s.property]
    exact (ih.union (Set.finite_singleton _)).subset
      fun _ hx ↦ hx.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)

private lemma ncard_cocycle_mul_generator (hS : IsReflectionGeneratingSet S) {N : W → Set W}
    (hN : IsReflectionCocycle S N) (w : W) (s : S) :
    (w * s.val * w⁻¹ ∈ N w ∧ (N (w * s.val)).ncard + 1 = (N w).ncard) ∨
      (w * s.val * w⁻¹ ∉ N w ∧ (N (w * s.val)).ncard = (N w).ncard + 1) := by
  have hstep := hN.map_mul_generator w s.property
  have hfin := finite_cocycle hS hN w
  by_cases hmem : w * s.val * w⁻¹ ∈ N w
  · left
    refine ⟨hmem, ?_⟩
    have hdiff : symmDiff (N w) {w * s.val * w⁻¹} = N w \ {w * s.val * w⁻¹} := by
      ext x
      simp only [Set.mem_symmDiff, Set.mem_singleton_iff, Set.mem_sdiff]
      exact ⟨fun h ↦ h.elim id fun ⟨heq, hnot⟩ ↦ absurd (heq ▸ hmem) hnot, Or.inl⟩
    rw [hstep, hdiff]
    exact Set.ncard_sdiff_singleton_add_one hmem hfin
  · right
    refine ⟨hmem, ?_⟩
    have hdisj : Disjoint (N w) {w * s.val * w⁻¹} := Set.disjoint_singleton_right.mpr hmem
    rw [hstep, hdisj.symmDiff_eq_sup, Set.union_comm, Set.singleton_union,
      Set.ncard_insert_of_notMem hmem hfin]

private lemma ncard_cocycle_prod_le (hS : IsReflectionGeneratingSet S) {N : W → Set W}
    (hN : IsReflectionCocycle S N) (ω : List S) :
    (N (ω.map Subtype.val).prod).ncard ≤ ω.length := by
  induction ω using List.reverseRecOn with
  | nil => simp [hN.map_one]
  | append_singleton ω s ih =>
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      List.length_append, List.length_singleton]
    rcases ncard_cocycle_mul_generator hS hN (ω.map Subtype.val).prod s with
      ⟨-, h⟩ | ⟨-, h⟩ <;> omega

private lemma exists_eraseIdx_of_mem_cocycle (hS : IsReflectionGeneratingSet S) {N : W → Set W}
    (hN : IsReflectionCocycle S N) (ω : List S) {t : W}
    (ht : t ∈ N (ω.map Subtype.val).prod) :
    ∃ j < ω.length, ((ω.eraseIdx j).map Subtype.val).prod = t * (ω.map Subtype.val).prod := by
  induction ω generalizing t with
  | nil => simp [hN.map_one] at ht
  | cons s ω ih =>
    have hs2 := gen_mul_self hS s
    rw [List.map_cons, List.prod_cons, hN.2.2 s.val, hN.2.1 s.val s.property, gen_inv hS s] at ht
    rcases ht with ⟨ht1, -⟩ | ⟨⟨x, hx, rfl⟩, -⟩
    · rw [Set.mem_singleton_iff] at ht1
      subst ht1
      exact ⟨0, by simp, by simp [← mul_assoc, hs2]⟩
    · obtain ⟨j, hj, heq⟩ := ih hx
      refine ⟨j + 1, Nat.succ_lt_succ hj, ?_⟩
      simp only [List.eraseIdx_cons_succ, List.map_cons, List.prod_cons, heq]
      calc
        s.val * (x * (ω.map Subtype.val).prod)
            = s.val * x * (s.val * s.val) * (ω.map Subtype.val).prod := by
                rw [hs2, mul_one, mul_assoc]
        _ = (s.val * x * s.val) * (s.val * (ω.map Subtype.val).prod) := by group

private lemma exists_reduced_word_cocycle (hS : IsReflectionGeneratingSet S) {N : W → Set W}
    (hN : IsReflectionCocycle S N) (ω : List S) :
    ∃ σ : List S, (σ.map Subtype.val).prod = (ω.map Subtype.val).prod ∧
      σ.length = (N (ω.map Subtype.val).prod).ncard := by
  induction ω using List.reverseRecOn with
  | nil => exact ⟨[], by simp, by simp [hN.map_one]⟩
  | append_singleton ω s ih =>
    obtain ⟨σ₀, hprod₀, hlen₀⟩ := ih
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    rcases ncard_cocycle_mul_generator hS hN (ω.map Subtype.val).prod s with
      ⟨hmem, hdrop⟩ | ⟨-, hinc⟩
    · obtain ⟨j, hj, heq⟩ := exists_eraseIdx_of_mem_cocycle hS hN σ₀ (by rwa [hprod₀])
      refine ⟨σ₀.eraseIdx j, ?_, by have := List.length_eraseIdx_add_one hj; omega⟩
      rw [heq, hprod₀, ← gen_inv hS s]
      group
    · refine ⟨σ₀ ++ [s], ?_, ?_⟩
      · rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, hprod₀]
      · rw [List.length_append, List.length_singleton, hlen₀, hinc]

/-- **Dyer's reflection cocycle theorem (converse construction)** (Dyer 1987, 1990). -/
theorem exists_coxeterSystem_of_isReflectionCocycle (hS : IsReflectionGeneratingSet S)
    {N : W → Set W} (hN : IsReflectionCocycle S N) :
    ∃ cs : CoxeterSystem hS.coxeterMatrix W,
      (∀ s : S, cs.simple s = (s : W)) ∧
        (∀ w : W, cs.length w = (N w).ncard) ∧
        N = cs.leftInversions := by
  let M := hS.coxeterMatrix
  let φ := cocycleLiftHom hS
  let ℓ : W → ℕ := fun w ↦ (N w).ncard
  -- Step 1: pairwise orders of generators match `M`.
  have horder : ∀ r s : S,
      orderOf (φ (M.toCoxeterSystem.simple r) * φ (M.toCoxeterSystem.simple s)) = M r s :=
    fun r s ↦ by rw [cocycleLiftHom_simple, cocycleLiftHom_simple]; rfl
  -- Step 2: `ℓ w = (N w).ncard` is the minimum word length spelling `w`.
  have hℓ : ∀ w : W,
      IsLeast {n | ∃ ω : List S, φ (M.toCoxeterSystem.wordProd ω) = w ∧ ω.length = n} (ℓ w) := by
    intro w
    refine ⟨?_, fun n ⟨ω, hprod, hlen⟩ ↦ ?_⟩
    · obtain ⟨ω, hω⟩ := exists_word_of_isReflectionGeneratingSet hS w
      obtain ⟨σ, hσ_prod, hσ_len⟩ := exists_reduced_word_cocycle hS hN ω
      exact ⟨σ, (cocycleLiftHom_wordProd hS σ).trans (hω ▸ hσ_prod), hω ▸ hσ_len⟩
    · subst hprod hlen
      rw [cocycleLiftHom_wordProd]
      exact ncard_cocycle_prod_le hS hN ω
  -- Step 3: verify Bourbaki's Exchange Condition for `(φ, ℓ)`.
  have hexch : ∀ (ω : List S) (s : S),
      ℓ (φ (M.toCoxeterSystem.wordProd ω)) = ω.length →
      ℓ (φ (M.toCoxeterSystem.wordProd ω * M.toCoxeterSystem.simple s)) ≤ ω.length →
      ∃ j < ω.length,
        φ (M.toCoxeterSystem.wordProd (ω.eraseIdx j)) =
          φ (M.toCoxeterSystem.wordProd ω * M.toCoxeterSystem.simple s) := by
    intro ω s hmin hle
    rw [map_mul, cocycleLiftHom_simple, cocycleLiftHom_wordProd] at hle
    rw [cocycleLiftHom_wordProd] at hmin
    dsimp [ℓ] at hmin hle
    rcases ncard_cocycle_mul_generator hS hN (ω.map Subtype.val).prod s with
      ⟨hmem, -⟩ | ⟨-, hinc⟩
    · obtain ⟨j, hj, heq⟩ := exists_eraseIdx_of_mem_cocycle hS hN ω hmem
      refine ⟨j, hj, ?_⟩
      rw [map_mul, cocycleLiftHom_simple, cocycleLiftHom_wordProd, cocycleLiftHom_wordProd,
        heq, ← gen_inv hS s]
      group
    · omega
  -- Step 4: transport the Coxeter system via `CoxeterSystem.ofExchange` and identify `N`.
  let cs := M.toCoxeterSystem.ofExchange φ ℓ horder hℓ hexch
  have hs : ∀ s : S, cs.simple s = (s : W) := fun s ↦ by
    dsimp [cs]
    rw [CoxeterSystem.ofExchange_simple, cocycleLiftHom_simple]
  have hlen : ∀ w : W, cs.length w = (N w).ncard := fun w ↦ by
    dsimp [cs]
    exact CoxeterSystem.length_ofExchange φ ℓ horder hℓ hexch w
  exact ⟨cs, hs, hlen, hN.unique hS (cs.isReflectionCocycle_leftInversions_of_simple_eq hs)⟩

/-- **Dyer's reflection cocycle theorem** (Dyer 1987, Lemmas 1.2–1.3; Dyer 1990, Section 1). -/
theorem isCoxeterGeneratingSet_iff :
    IsCoxeterGeneratingSet S ↔
      IsReflectionGeneratingSet S ∧ ∃ N : W → Set W, IsReflectionCocycle S N :=
  ⟨fun ⟨_, cs, hs⟩ ↦ ⟨cs.isReflectionGeneratingSet_of_simple_eq hs,
    ⟨cs.leftInversions, cs.isReflectionCocycle_leftInversions_of_simple_eq hs⟩⟩,
   fun ⟨hS, _, hN⟩ ↦ let ⟨cs, hs, _, _⟩ := exists_coxeterSystem_of_isReflectionCocycle hS hN
    ⟨hS.coxeterMatrix, cs, hs⟩⟩

/-- Every Coxeter generating set `S : Set W` admits a unique reflection cocycle `N : W → Set W`. -/
theorem existsUnique_isReflectionCocycle_of_isCoxeterGeneratingSet (h : IsCoxeterGeneratingSet S) :
    ∃! N : W → Set W, IsReflectionCocycle S N := by
  obtain ⟨hS, N, hN⟩ := isCoxeterGeneratingSet_iff.mp h
  exact ⟨N, hN, fun N' hN' ↦ hN'.unique hS hN⟩

end DyerConverse

end ReflectionSystem
