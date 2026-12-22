/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Matroid.Flat
public import PaperLib.Combinatorics.StructuralDecomposition.TutteExcludedMinor

/-!
# Parallel Elements, Simplification, Clones, and Minor-Closed Matroid Classes

General matroid-minor infrastructure for polymatroid natural matroids and excluded-minor
characterizations: parallel elements/classes, simplification and minor/binary invariance,
disjoint-sum minor distribution for connected matroids, clones and clone-set rank symmetry,
and minor-closed / dual-closed classes with the binary excluded-minor characterization.

## Main declarations

- `Matroid.Parallel`, `Matroid.parallelClass`, `Matroid.parallel_iff_rk`,
  `Matroid.simple_iff_loopless_and_forall_parallel_eq`, `Matroid.Iso.parallel_iff`: parallel
  elements, parallel classes, rank characterization, and isomorphism invariance.
- `Matroid.simplify`, `Matroid.simplifyGround`, `Matroid.simplify_simple`,
  `Matroid.simplify_eq_self_of_simple`, `Matroid.simplify_rank_eq`,
  `Matroid.simplify_isIso_of_simple_subset`, `Matroid.Iso.simplify_isIso`: canonical matroid
  simplification and its universal property.
- `Matroid.hasIsoMinor_simplify_iff_of_simple`, `Matroid.isBinary_simplify_iff`,
  `Matroid.isBinary_disjointSum_iff`, `Matroid.exists_isMinor_disjointSum_of_connected`,
  `Matroid.hasIsoMinor_disjointSum_iff_of_connected`: simple-minor and binary invariance under
  simplification and disjoint direct sums.
- `Matroid.IsClone`, `Matroid.IsCloneSet`, `Matroid.IsClone.trans`, `Matroid.Iso.isClone_iff`,
  `Matroid.IsCloneSet.mapEquiv_eq_of_support_subset`,
  `Matroid.IsCloneSet.rk_union_eq_of_ncard_eq`: clones, clone sets, and clone-set rank symmetry.
- `Matroid.IsMinorClosedClass`, `Matroid.IsDualClosedClass`, `Matroid.IsExcludedMinorOf`,
  `Matroid.IsMinorClosedClass.exists_isExcludedMinorOf_of_not`,
  `Matroid.isMinorClosedClass_isBinary`, `Matroid.isDualClosedClass_isBinary`,
  `Matroid.isExcludedMinorOf_isBinary_iff`: minor-closed and dual-closed classes and the unique
  excluded minor `unif 2 4` for binary matroids.
-/

@[expose] public section

open Set Function

namespace Matroid

section Helpers

private lemma mapEquiv_trans_eq {α β γ : Type*} (M : Matroid α) (f : α ≃ β) (g : β ≃ γ) :
    M.mapEquiv (f.trans g) = (M.mapEquiv f).mapEquiv g :=
  ext_indep (by simp [Equiv.coe_trans, Set.image_comp]) fun _ _ ↦ by
    rw [mapEquiv_indep_iff, mapEquiv_indep_iff, mapEquiv_indep_iff, ← Set.image_comp]; rfl

private lemma mapEquiv_dual_eq {α β : Type*} (M : Matroid α) (f : α ≃ β) :
    (M.mapEquiv f)✶ = M✶.mapEquiv f := by rw [mapEquiv_eq_map, mapEquiv_eq_map, map_dual]

private lemma mapEquiv_restrict_eq {α β : Type*} (M : Matroid α) (R : Set α) (f : α ≃ β) :
    (M ↾ R).mapEquiv f = (M.mapEquiv f) ↾ (f '' R) :=
  ext_indep (by simp) fun I _ ↦ by
    rw [mapEquiv_indep_iff, restrict_indep_iff, restrict_indep_iff, mapEquiv_indep_iff]
    refine and_congr_right fun _ ↦
      ⟨fun h y hy ↦ ⟨f.symm y, h (mem_image_of_mem f.symm hy), f.apply_symm_apply y⟩, fun h ↦ by
        rintro _ ⟨y, hy, rfl⟩; obtain ⟨x, hxR, hfx⟩ := h hy; rwa [← hfx, f.symm_apply_apply]⟩

private lemma mapEquiv_isMinor {α β : Type*} {M N : Matroid α} (h : N ≤m M) (f : α ≃ β) :
    N.mapEquiv f ≤m M.mapEquiv f := by
  obtain ⟨C, D, rfl⟩ := h
  have hdel : ∀ (K : Matroid α) (X : Set α), (K ＼ X).mapEquiv f = K.mapEquiv f ＼ (f '' X) :=
    fun K X ↦ by rw [delete_eq_restrict, delete_eq_restrict, mapEquiv_restrict_eq,
      mapEquiv_ground_eq, Set.image_sdiff f.injective]
  have hcon : ∀ (K : Matroid α) (X : Set α), (K ／ X).mapEquiv f = K.mapEquiv f ／ (f '' X) :=
    fun K X ↦ by rw [← dual_delete_dual, ← dual_delete_dual, mapEquiv_dual_eq, ← mapEquiv_dual_eq,
      hdel]
  rw [hdel, hcon]; exact contract_delete_isMinor _ _ _

private lemma mapEquiv_eRk_image {α β : Type*} (M : Matroid α) (f : α ≃ β) (X : Set α) :
    (M.mapEquiv f).eRk (f '' X) = M.eRk X := by
  obtain ⟨I, hI⟩ := M.exists_isBasis' X
  have hI' : (M.mapEquiv f).IsBasis' (f '' I) (f '' X) := by
    rw [isBasis'_iff_isBasis_inter_ground, mapEquiv_ground_eq, ← Set.image_inter f.injective,
      mapEquiv_isBasis_iff, Equiv.symm_image_image, Equiv.symm_image_image]
    exact hI.isBasis_inter_ground
  rw [← hI'.encard_eq_eRk, ← hI.encard_eq_eRk, f.injective.encard_image]

private lemma isRestriction_isMinor {α : Type*} {M N : Matroid α} (h : N ≤r M) : N ≤m M := by
  obtain ⟨D, -, rfl⟩ := h.exists_eq_delete; simpa using contract_delete_isMinor M ∅ D

private noncomputable def swapDisjointEquiv {α : Type*} {A B : Set α} (hAB : Disjoint A B)
    (e : A ≃ B) : Equiv.Perm α := by
  classical
  let g : α → α := fun x ↦
    if hx : x ∈ A then (e ⟨x, hx⟩).val else if hy : x ∈ B then (e.symm ⟨x, hy⟩).val else x
  have hinv : Function.Involutive g := fun x ↦ by
    dsimp only [g]
    by_cases hx : x ∈ A
    · simp [hx, hAB.notMem_of_mem_right (e ⟨x, hx⟩).property, (e ⟨x, hx⟩).property]
    · by_cases hy : x ∈ B
      · simp [hx, hy, (e.symm ⟨x, hy⟩).property]
      · simp [hx, hy]
  exact ⟨g, g, hinv, hinv⟩

private lemma swapDisjointEquiv_apply_left {α : Type*} {A B : Set α} (hAB : Disjoint A B)
    (e : A ≃ B) {x : α} (hx : x ∈ A) : swapDisjointEquiv hAB e x = (e ⟨x, hx⟩).val := by
  classical simp [swapDisjointEquiv, hx]

private lemma swapDisjointEquiv_apply_right {α : Type*} {A B : Set α} (hAB : Disjoint A B)
    (e : A ≃ B) {y : α} (hy : y ∈ B) : swapDisjointEquiv hAB e y = (e.symm ⟨y, hy⟩).val := by
  classical simp [swapDisjointEquiv, hAB.notMem_of_mem_right hy, hy]

private lemma swapDisjointEquiv_apply_of_notMem {α : Type*} {A B : Set α} (hAB : Disjoint A B)
    (e : A ≃ B) {x : α} (hxA : x ∉ A) (hxB : x ∉ B) : swapDisjointEquiv hAB e x = x := by
  classical simp [swapDisjointEquiv, hxA, hxB]

private lemma Iso.image_singleton_eq {α β : Type*} {M : Matroid α} {N : Matroid β} (e : M.Iso N)
    {x : α} (hx : x ∈ M.E) : e.image {x} = {(e.toEquiv ⟨x, hx⟩ : β)} := by
  ext y; simp only [Iso.image_def, mem_image, mem_preimage, mem_singleton_iff, Subtype.exists]
  exact ⟨fun ⟨_, _, ⟨_, _, rfl, h⟩, rfl⟩ ↦ congr_arg Subtype.val h.symm,
    fun h ↦ h ▸ ⟨_, (e.toEquiv ⟨x, hx⟩).property, ⟨x, hx, rfl, rfl⟩, rfl⟩⟩

end Helpers

/-! ### 1. Parallel Elements and Parallel Classes -/

section Parallel

variable {α β : Type*} {M : Matroid α} {N : Matroid β} {e f g : α} {R : Set α}

/-- Two elements `e` and `f` are *parallel* in `M` if both are nonloops of `M` having the same
singleton closure (`M.closure {e} = M.closure {f}`). -/
def Parallel (M : Matroid α) (e f : α) : Prop :=
  M.IsNonloop e ∧ M.IsNonloop f ∧ M.closure {e} = M.closure {f}

lemma parallel_def (M : Matroid α) (e f : α) :
    M.Parallel e f ↔ M.IsNonloop e ∧ M.IsNonloop f ∧ M.closure {e} = M.closure {f} := Iff.rfl

lemma Parallel.isNonloop_left (h : M.Parallel e f) : M.IsNonloop e := h.1

lemma Parallel.isNonloop_right (h : M.Parallel e f) : M.IsNonloop f := h.2.1

lemma Parallel.closure_eq (h : M.Parallel e f) : M.closure {e} = M.closure {f} := h.2.2

lemma Parallel.mem_ground_left (h : M.Parallel e f) : e ∈ M.E := h.1.mem_ground

lemma Parallel.mem_ground_right (h : M.Parallel e f) : f ∈ M.E := h.2.1.mem_ground

lemma IsNonloop.parallel_refl (he : M.IsNonloop e) : M.Parallel e e := ⟨he, he, rfl⟩

@[simp, grind =] lemma parallel_self_iff : M.Parallel e e ↔ M.IsNonloop e :=
  ⟨Parallel.isNonloop_left, IsNonloop.parallel_refl⟩

@[symm] lemma Parallel.symm (h : M.Parallel e f) : M.Parallel f e := ⟨h.2.1, h.1, h.2.2.symm⟩

lemma parallel_comm : M.Parallel e f ↔ M.Parallel f e := ⟨Parallel.symm, Parallel.symm⟩

@[trans] lemma Parallel.trans (h₁ : M.Parallel e f) (h₂ : M.Parallel f g) : M.Parallel e g :=
  ⟨h₁.1, h₂.2.1, h₁.2.2.trans h₂.2.2⟩

lemma parallel_iff_mem_closure :
    M.Parallel e f ↔ M.IsNonloop e ∧ M.IsNonloop f ∧ f ∈ M.closure {e} :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2 ▸ M.mem_closure_self f h.2.1.mem_ground⟩,
   fun ⟨he, hf, hm⟩ ↦ ⟨he, hf, (hf.closure_eq_of_mem_closure hm).symm⟩⟩

lemma parallel_iff_isCircuit_of_ne (hne : e ≠ f) : M.Parallel e f ↔ M.IsCircuit {e, f} := by
  refine ⟨fun h ↦ (h.1.closure_eq_closure_iff_isCircuit_of_ne hne).mp h.2.2, fun hC ↦ ?_⟩
  have hnt : ({e, f} : Set α).Nontrivial := ⟨e, mem_insert e _, f, mem_insert_of_mem e rfl, hne⟩
  have he := hC.isNonloop_of_mem hnt (mem_insert e _)
  exact ⟨he, hC.isNonloop_of_mem hnt (mem_insert_of_mem e rfl),
    (he.closure_eq_closure_iff_isCircuit_of_ne hne).mpr hC⟩

/-- Natural-number rank characterization of parallel elements (unconditional on `M`). -/
theorem parallel_iff_rk : M.Parallel e f ↔ M.rk {e} = 1 ∧ M.rk {f} = 1 ∧ M.rk {e, f} = 1 := by
  have heRk : M.Parallel e f ↔ M.eRk {e} = 1 ∧ M.eRk {f} = 1 ∧ M.eRk {e, f} = 1 := by
    rw [eRk_singleton_eq_one_iff, eRk_singleton_eq_one_iff]
    refine ⟨fun h ↦ ⟨h.1, h.2.1, le_antisymm
        ((M.eRk_mono (pair_subset (M.mem_closure_self e h.1.mem_ground)
          (h.2.2 ▸ M.mem_closure_self f h.2.1.mem_ground))).trans_eq
            (by rw [M.eRk_closure_eq, h.1.eRk_eq]))
        (h.1.eRk_eq ▸ M.eRk_mono (singleton_subset_iff.mpr (mem_insert e _)))⟩,
      fun ⟨he, hf, hef⟩ ↦ ⟨he, hf, (he.closure_eq_closure_iff_eq_or_dep hf).mpr ?_⟩⟩
    by_cases heq : e = f
    · exact Or.inl heq
    · refine Or.inr fun hind ↦ ?_
      have h2 := hind.eRk_eq_encard; rw [hef, encard_pair heq] at h2; exact absurd h2 (by decide)
  have h1 := cast_rk_eq (M.isRkFinite_of_finite (finite_singleton e))
  have h2 := cast_rk_eq (M.isRkFinite_of_finite (finite_singleton f))
  have h3 := cast_rk_eq (M.isRkFinite_of_finite ((finite_singleton f).insert e))
  rw [heRk, ← h1, ← h2, ← h3, ← Nat.cast_one (R := ℕ∞)]; simp only [Nat.cast_inj]

lemma Parallel.eq_of_simple [M.Simple] (h : M.Parallel e f) : e = f :=
  by_contra fun hne ↦ ((parallel_iff_isCircuit_of_ne hne).mp h).not_indep
    (pair_indep h.mem_ground_left h.mem_ground_right)

/-- A matroid `M` is simple iff it is loopless and has no distinct parallel elements. -/
theorem simple_iff_loopless_and_forall_parallel_eq :
    M.Simple ↔ M.Loopless ∧ ∀ ⦃e f : α⦄, M.Parallel e f → e = f := by
  rw [simple_iff_loopless_and_forall_pair_indep]
  refine and_congr_right fun hL ↦ ⟨fun hpair _ _ hef ↦ by_contra fun hne ↦
    ((parallel_iff_isCircuit_of_ne hne).mp hef).not_indep
      (hpair hef.mem_ground_left hef.mem_ground_right), fun hpar e f he hf ↦ ?_⟩
  by_cases heq : e = f
  · subst heq; rw [pair_eq_singleton]; exact (M.isNonloop_of_loopless he).indep
  · exact by_contra fun hnot ↦ heq (hpar ⟨M.isNonloop_of_loopless he, M.isNonloop_of_loopless hf,
      ((M.isNonloop_of_loopless he).closure_eq_closure_iff_eq_or_dep
        (M.isNonloop_of_loopless hf)).mpr (Or.inr hnot)⟩)

lemma restrict_parallel_iff (hR : R ⊆ M.E) :
    (M ↾ R).Parallel e f ↔ e ∈ R ∧ f ∈ R ∧ M.Parallel e f := by
  rw [parallel_iff_mem_closure, parallel_iff_mem_closure, restrict_isNonloop_iff,
    restrict_isNonloop_iff]
  refine ⟨fun ⟨⟨heN, heR⟩, ⟨hfN, hfR⟩, hm⟩ ↦
      ⟨heR, hfR, heN, hfN, (M.restrict_closure_eq (singleton_subset_iff.mpr heR) hR ▸ hm).1⟩,
    fun ⟨heR, hfR, heN, hfN, hm⟩ ↦ ⟨⟨heN, heR⟩, ⟨hfN, hfR⟩,
      by rw [M.restrict_closure_eq (singleton_subset_iff.mpr heR) hR]; exact ⟨hm, hfR⟩⟩⟩

/-- Bundled matroid isomorphisms preserve the parallel relation. -/
theorem Iso.parallel_iff (e : M.Iso N) {x y : α} (hx : x ∈ M.E) (hy : y ∈ M.E) :
    N.Parallel (e.toEquiv ⟨x, hx⟩ : β) (e.toEquiv ⟨y, hy⟩ : β) ↔ M.Parallel x y := by
  have hnl : ∀ {z : α} (hz : z ∈ M.E), N.IsNonloop (e.toEquiv ⟨z, hz⟩ : β) ↔ M.IsNonloop z :=
    fun hz ↦ by rw [← indep_singleton, ← indep_singleton, ← e.image_singleton_eq hz,
      e.indep_image_iff (singleton_subset_iff.mpr hz)]
  rw [parallel_def, parallel_def, hnl hx, hnl hy, ← e.image_singleton_eq hx,
    ← e.image_singleton_eq hy, e.closure_image (singleton_subset_iff.mpr hx),
    e.closure_image (singleton_subset_iff.mpr hy)]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have h' := congr_arg e.symm.image h
  rwa [e.symm_image_image (M.closure_subset_ground _),
    e.symm_image_image (M.closure_subset_ground _)] at h'

/-- The parallel class of an element `e` in `M`: `{f | M.Parallel e f}`. -/
def parallelClass (M : Matroid α) (e : α) : Set α := {f | M.Parallel e f}

lemma parallelClass_def (M : Matroid α) (e : α) : M.parallelClass e = {f | M.Parallel e f} := rfl

@[simp, grind =] lemma mem_parallelClass_iff : f ∈ M.parallelClass e ↔ M.Parallel e f := Iff.rfl

lemma parallelClass_subset_ground (M : Matroid α) (e : α) : M.parallelClass e ⊆ M.E :=
  fun _ hf ↦ hf.mem_ground_right

lemma parallelClass_eq_empty_of_not_isNonloop (he : ¬ M.IsNonloop e) : M.parallelClass e = ∅ :=
  eq_empty_of_forall_notMem fun _ hf ↦ he hf.isNonloop_left

lemma Parallel.parallelClass_eq (h : M.Parallel e f) : M.parallelClass e = M.parallelClass f :=
  Set.ext fun _ ↦ ⟨h.symm.trans, h.trans⟩

@[simp] lemma parallelClass_eq_singleton_of_simple [M.Simple] (he : e ∈ M.E) :
    M.parallelClass e = {e} := Set.ext fun _ ↦
  ⟨fun h ↦ h.eq_of_simple.symm, fun h ↦ h ▸ (M.isNonloop_of_loopless he).parallel_refl⟩

end Parallel

/-! ### 2. Simplification, Minor Transfer, and Disjoint Sums -/

section Simplify

variable {α β : Type*} {M : Matroid α} {N : Matroid β}

private lemma Indep.of_parallel {I J : Set α} (hI : M.Indep I)
    (hJI : ∀ y ∈ J, ∃ x ∈ I, M.Parallel x y)
    (hJsimple : ∀ ⦃y₁ y₂⦄, y₁ ∈ J → y₂ ∈ J → M.Parallel y₁ y₂ → y₁ = y₂) : M.Indep J := by
  obtain ⟨B, hB⟩ := M.exists_isBasis J (fun y hy ↦ let ⟨_, _, hp⟩ := hJI y hy; hp.mem_ground_right)
  refine hB.indep.subset fun y₀ hy₀J ↦ by_contra fun hy₀B ↦ ?_
  let K : Set α := {x ∈ I | ∃ y ∈ B, M.Parallel x y}
  have hBK : B ⊆ M.closure K := fun y hyB ↦ by
    obtain ⟨x, hxI, hxy⟩ := hJI y (hB.subset hyB)
    exact M.closure_mono (singleton_subset_iff.mpr (show x ∈ K from ⟨hxI, y, hyB, hxy⟩))
      (hxy.closure_eq ▸ M.mem_closure_self y hxy.mem_ground_right)
  obtain ⟨x₀, hx₀I, hx₀y₀⟩ := hJI y₀ hy₀J
  have hx₀_cl : x₀ ∈ M.closure K :=
    M.closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr
      ((hB.subset_closure.trans (M.closure_subset_closure_of_subset_closure hBK)) hy₀J))
      (hx₀y₀.closure_eq.symm ▸ M.mem_closure_self x₀ hx₀y₀.mem_ground_left)
  have hKsub : K ⊆ I \ {x₀} := fun x hxK ↦ ⟨hxK.1, fun h ↦ by
    obtain ⟨_, y, hyB, hxy⟩ := h ▸ hxK
    exact hy₀B (hJsimple (hB.subset hyB) hy₀J (hxy.symm.trans hx₀y₀) ▸ hyB)⟩
  exact hI.notMem_closure_sdiff_of_mem hx₀I (M.closure_mono hKsub hx₀_cl)

private lemma mapEquiv_eq_self_of_parallel {σ : Equiv.Perm α}
    (hσ : ∀ a : α, σ a = a ∨ M.Parallel a (σ a)) : M.mapEquiv σ = M := by
  have hσ_symm : ∀ a : α, σ.symm a = a ∨ M.Parallel a (σ.symm a) := fun a ↦
    (hσ (σ.symm a)).imp (fun h ↦ by simpa using h.symm) (fun h ↦ by simpa using h.symm)
  have hground : σ '' M.E = M.E := Set.ext fun y ↦
    ⟨fun ⟨x, hxE, hxy⟩ ↦ hxy ▸ (hσ x).elim (fun h ↦ by rwa [h]) Parallel.mem_ground_right,
     fun hyE ↦ ⟨σ.symm y, (hσ_symm y).elim (fun h ↦ by rwa [h]) Parallel.mem_ground_right,
       σ.apply_symm_apply y⟩⟩
  have hind : ∀ (τ : Equiv.Perm α), (∀ a, τ a = a ∨ M.Parallel a (τ a)) →
      ∀ I, M.Indep I → M.Indep (τ '' I) := fun τ hτ I hI ↦ by
    have hpar : ∀ x ∈ I, M.Parallel x (τ x) := fun x hxI ↦
      (hτ x).elim (fun h ↦ by rw [h]; exact (hI.isNonloop_of_mem hxI).parallel_refl) id
    refine hI.of_parallel (by rintro _ ⟨x, hxI, rfl⟩; exact ⟨x, hxI, hpar x hxI⟩) ?_
    rintro _ _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩ hp
    exact by_contra fun hne ↦ ((parallel_iff_isCircuit_of_ne (fun h ↦ hne (congr_arg τ h))).mp
      ((hpar x₁ hx₁).trans (hp.trans (hpar x₂ hx₂).symm))).not_indep
        (hI.subset (pair_subset hx₁ hx₂))
  refine ext_indep (by rw [mapEquiv_ground_eq, hground]) fun I _ ↦ ?_
  rw [mapEquiv_indep_iff]
  exact ⟨fun hI ↦ by simpa only [Equiv.image_symm_image] using hind σ hσ (σ.symm '' I) hI,
    hind σ.symm hσ_symm I⟩

/-- Canonical transversal of the nonloop parallel classes of `M`, choosing one element from each
point flat `M.closure {e}` (`M.IsNonloop e`). -/
noncomputable def simplifyGround (M : Matroid α) : Set α :=
  {x | ∃ (F : Set α) (h : ∃ e, M.IsNonloop e ∧ M.closure {e} = F), x = Classical.choose h}

lemma simplifyGround_def (M : Matroid α) : M.simplifyGround =
    {x | ∃ (F : Set α) (h : ∃ e, M.IsNonloop e ∧ M.closure {e} = F), x = Classical.choose h} := rfl

lemma isNonloop_of_mem_simplifyGround {x : α} (hx : x ∈ M.simplifyGround) : M.IsNonloop x := by
  obtain ⟨_, h, rfl⟩ := hx; exact (Classical.choose_spec h).1

lemma simplifyGround_subset (M : Matroid α) : M.simplifyGround ⊆ M.E :=
  fun _ hx ↦ (isNonloop_of_mem_simplifyGround hx).mem_ground

lemma eq_of_mem_simplifyGround_of_parallel {x y : α} (hx : x ∈ M.simplifyGround)
    (hy : y ∈ M.simplifyGround) (hxy : M.Parallel x y) : x = y := by
  obtain ⟨Fx, hFx, rfl⟩ := hx; obtain ⟨Fy, hFy, rfl⟩ := hy
  have hF : Fx = Fy :=
    (Classical.choose_spec hFx).2.symm.trans (hxy.closure_eq.trans (Classical.choose_spec hFy).2)
  subst hF; rfl

private noncomputable def simplifyRep (M : Matroid α) (e : α) : α := by
  classical
  exact if h : M.IsNonloop e then Classical.choose
    (show ∃ a, M.IsNonloop a ∧ M.closure {a} = M.closure {e} from ⟨e, h, rfl⟩) else e

private lemma simplifyRep_eq {e : α} (he : M.IsNonloop e) :
    M.simplifyRep e = Classical.choose
      (show ∃ a, M.IsNonloop a ∧ M.closure {a} = M.closure {e} from ⟨e, he, rfl⟩) := by
  classical simp only [simplifyRep, he, ↓reduceDIte]

private lemma simplifyRep_mem {e : α} (he : M.IsNonloop e) :
    M.simplifyRep e ∈ M.simplifyGround := ⟨M.closure {e}, ⟨e, he, rfl⟩, M.simplifyRep_eq he⟩

private lemma simplifyRep_parallel {e : α} (he : M.IsNonloop e) :
    M.Parallel e (M.simplifyRep e) :=
  let hspec := Classical.choose_spec
    (show ∃ a, M.IsNonloop a ∧ M.closure {a} = M.closure {e} from ⟨e, he, rfl⟩)
  (M.simplifyRep_eq he).symm ▸ ⟨he, hspec.1, hspec.2.symm⟩

/-- The *simplification* of a matroid `M`, obtained by restricting `M` to `M.simplifyGround`. -/
noncomputable def simplify (M : Matroid α) : Matroid α := M ↾ M.simplifyGround

lemma simplify_def (M : Matroid α) : M.simplify = M ↾ M.simplifyGround := rfl

@[simp] lemma simplify_ground (M : Matroid α) : M.simplify.E = M.simplifyGround := rfl

lemma simplify_ground_subset (M : Matroid α) : M.simplify.E ⊆ M.E := M.simplifyGround_subset

lemma simplify_isRestriction (M : Matroid α) : M.simplify ≤r M :=
  restrict_isRestriction M M.simplifyGround M.simplifyGround_subset

lemma simplify_isMinor (M : Matroid α) : M.simplify ≤m M :=
  isRestriction_isMinor M.simplify_isRestriction

/-- The simplification of any matroid `M` is simple. -/
theorem simplify_simple (M : Matroid α) : M.simplify.Simple := by
  rw [simple_iff_loopless_and_forall_parallel_eq]
  refine ⟨loopless_iff_forall_isNonloop.mpr fun x hx ↦
    restrict_isNonloop_iff.mpr ⟨isNonloop_of_mem_simplifyGround hx, hx⟩, fun x y hxy ↦ ?_⟩
  obtain ⟨hx, hy, hpar⟩ := (restrict_parallel_iff M.simplifyGround_subset).mp hxy
  exact eq_of_mem_simplifyGround_of_parallel hx hy hpar

/-- Instance form of `Matroid.simplify_simple`. -/
instance instSimpleSimplify (M : Matroid α) : M.simplify.Simple := M.simplify_simple

lemma simplify_finite (M : Matroid α) [M.Finite] : M.simplify.Finite :=
  M.simplify_isRestriction.finite

/-- Instance form of `Matroid.simplify_finite`. -/
instance instFiniteSimplify (M : Matroid α) [M.Finite] : M.simplify.Finite := M.simplify_finite

/-- Instance form of finite-rank preservation under simplification. -/
instance instRankFiniteSimplify (M : Matroid α) [RankFinite M] : RankFinite M.simplify :=
  M.simplify_isRestriction.rankFinite

/-- Simplifying an already simple matroid leaves it unchanged. -/
@[simp] theorem simplify_eq_self_of_simple (M : Matroid α) [M.Simple] : M.simplify = M := by
  have hEq : M.simplifyGround = M.E := Subset.antisymm M.simplifyGround_subset fun e he ↦ by
    have hnl := M.isNonloop_of_loopless he
    rw [(M.simplifyRep_parallel hnl).eq_of_simple]; exact M.simplifyRep_mem hnl
  rw [simplify_def, hEq, restrict_ground_eq_self]

/-- Simplification preserves natural-number matroid rank `rank` unconditionally. -/
@[simp] theorem simplify_rank_eq (M : Matroid α) : M.simplify.rank = M.rank := by
  have heRank : M.simplify.eRank = M.eRank := Spanning.eRank_restrict
    ((spanning_iff_ground_subset_closure M.simplifyGround_subset).mpr fun e he ↦ by
      by_cases hloop : M.IsLoop e
      · exact hloop.mem_closure _
      · have hnl := M.isNonloop_of_not_isLoop he hloop
        exact M.closure_mono (singleton_subset_iff.mpr (M.simplifyRep_mem hnl))
          ((M.simplifyRep_parallel hnl).closure_eq.symm ▸ M.mem_closure_self e he))
  rw [rank_def, rank_def, heRank]

/-- Any transversal `T ⊆ M.E` of the nonloop parallel classes of `M` restricts `M` to a matroid
isomorphic to `M.simplify`. -/
theorem simplify_isIso_of_simple_subset {T : Set α} (hTE : T ⊆ M.E) (hTsimple : (M ↾ T).Simple)
    (hTcover : ∀ e, M.IsNonloop e → ∃ t ∈ T, M.Parallel e t) : (M ↾ T).IsIso M.simplify := by
  classical
  have hTnl : ∀ t ∈ T, M.IsNonloop t := fun t ht ↦ ((M ↾ T).isNonloop_of_loopless ht).of_restrict
  have hTuniq : ∀ ⦃t₁ t₂⦄, t₁ ∈ T → t₂ ∈ T → M.Parallel t₁ t₂ → t₁ = t₂ := fun _ _ h₁ h₂ hp ↦
    ((restrict_parallel_iff hTE).mpr ⟨h₁, h₂, hp⟩).eq_of_simple
  let toS (t : (M ↾ T).E) : M.simplify.E :=
      ⟨M.simplifyRep t.val, M.simplifyRep_mem (hTnl t.val t.property)⟩
  let toT (s : M.simplify.E) : (M ↾ T).E :=
    ⟨(hTcover s.val (isNonloop_of_mem_simplifyGround s.property)).choose,
     (hTcover s.val (isNonloop_of_mem_simplifyGround s.property)).choose_spec.1⟩
  have htoT (s : M.simplify.E) : M.Parallel s.val (toT s).val :=
    (hTcover s.val (isNonloop_of_mem_simplifyGround s.property)).choose_spec.2
  let f : (M ↾ T).E ≃ M.simplify.E :=
    { toFun := toS, invFun := toT
      left_inv := fun t ↦ Subtype.ext (hTuniq (toT (toS t)).property t.property
        ((M.simplifyRep_parallel (hTnl t.val t.property)).trans (htoT (toS t))).symm)
      right_inv := fun s ↦ Subtype.ext (eq_of_mem_simplifyGround_of_parallel (toS
          (toT s)).property s.property
        ((htoT s).trans (M.simplifyRep_parallel (hTnl (toT s).val (toT s).property))).symm) }
  refine ⟨Iso.ofForallIndep f fun I ↦ ?_⟩
  have hIT : ((↑) '' I : Set α) ⊆ T := by rintro _ ⟨⟨_, hx⟩, _, rfl⟩; exact hx
  have hfIS : ((↑) '' (f '' I) : Set α) ⊆ M.simplify.E := by rintro _ ⟨⟨_, hx⟩, _, rfl⟩; exact hx
  rw [restrict_indep_iff, M.simplify_isRestriction.indep_iff, and_iff_left hIT, and_iff_left hfIS]
  refine ⟨fun hI ↦ hI.of_parallel
      (by rintro _ ⟨_, ⟨x, hxI, rfl⟩, rfl⟩
          exact ⟨x.val, mem_image_of_mem _ hxI, M.simplifyRep_parallel (hTnl x.val x.property)⟩)
      (fun _ _ h₁ h₂ hp ↦ eq_of_mem_simplifyGround_of_parallel (hfIS h₁) (hfIS h₂) hp),
    fun hI ↦ hI.of_parallel
      (by rintro _ ⟨x, hxI, rfl⟩
          exact ⟨(f x).val, ⟨f x, mem_image_of_mem f hxI, rfl⟩,
            (M.simplifyRep_parallel (hTnl x.val x.property)).symm⟩)
      (fun _ _ h₁ h₂ hp ↦ hTuniq (hIT h₁) (hIT h₂) hp)⟩

private lemma Iso.simple_of_iso {γ δ : Type*} {K : Matroid γ} {L : Matroid δ}
    (g : K.Iso L) [K.Simple] : L.Simple :=
  ⟨fun I hIE hI ↦ by
    rw [← g.image_symm_image hIE, g.indep_image_iff (g.symm.image_subset_ground I)]
    exact K.indep_of_encard_le_two (g.symm.image_subset_ground I)
      (by rwa [g.symm.encard_image hIE])⟩

private lemma Iso.simple_iff (e : M.Iso N) : M.Simple ↔ N.Simple :=
  ⟨fun _ ↦ e.simple_of_iso, fun _ ↦ e.symm.simple_of_iso⟩

/-- Isomorphic matroids have isomorphic simplifications. -/
theorem Iso.simplify_isIso (e : M.Iso N) : M.simplify.IsIso N.simplify := by
  have hS : M.simplifyGround ⊆ M.E := M.simplifyGround_subset
  let eR := e.restrict hS
  have hTcover : ∀ y, N.IsNonloop y → ∃ t ∈ e.image M.simplifyGround, N.Parallel y t := by
    intro y hy
    let x : M.E := e.toEquiv.symm ⟨y, hy.mem_ground⟩
    have hx_eq : (e.toEquiv x : β) = y := congr_arg Subtype.val (e.toEquiv.apply_symm_apply _)
    have hxnl : M.IsNonloop x.val := parallel_self_iff.mp
      ((e.parallel_iff x.property x.property).mp (hx_eq ▸ hy.parallel_refl))
    refine ⟨(e.toEquiv ⟨M.simplifyRep x.val, hS (M.simplifyRep_mem hxnl)⟩ : β),
      ⟨_, ⟨⟨M.simplifyRep x.val, hS
          (M.simplifyRep_mem hxnl)⟩, M.simplifyRep_mem hxnl, rfl⟩, rfl⟩, ?_⟩
    rw [← hx_eq]; exact (e.parallel_iff x.property _).mpr (M.simplifyRep_parallel hxnl)
  exact IsIso.trans ⟨eR⟩ (simplify_isIso_of_simple_subset (e.image_subset_ground _)
    (eR.simple_iff.mp M.simplify_simple) hTcover)

/-- **Simplification–Simple-Minor Equivalence** (unconditional on `M : Matroid α`): for any simple
matroid `N`, `M.simplify.HasIsoMinor N ↔ M.HasIsoMinor N`. -/
theorem hasIsoMinor_simplify_iff_of_simple [N.Simple] :
    M.simplify.HasIsoMinor N ↔ M.HasIsoMinor N := by
  classical
  refine ⟨fun h ↦ M.simplify_isMinor.hasIsoMinor.trans h, fun ⟨M', hM', hM'N⟩ ↦ ?_⟩
  have hM'simple : M'.Simple := let ⟨e⟩ := hM'N; e.simple_iff.mpr inferInstance
  have hM'nl : ∀ x ∈ M'.E, M.IsNonloop x := fun x hx ↦ (M'.isNonloop_of_loopless hx).of_isMinor hM'
  have hM'uniq : ∀ ⦃x y⦄, x ∈ M'.E → y ∈ M'.E → M.Parallel x y → x = y := fun x y hx hy hp ↦
    by_contra fun hne ↦ (((parallel_iff_isCircuit_of_ne hne).mp hp).dep.of_isMinor
      (pair_subset hx hy) hM').not_indep (pair_indep hx hy)
  let A : Set α := {x ∈ M'.E | x ∉ M.simplifyGround}
  let B : Set α := {b | ∃ x : A, M.simplifyRep x.val = b}
  have hBA : Disjoint A B :=
    disjoint_left.mpr fun _ hxA ⟨y, hEq⟩ ↦ hxA.2 (hEq ▸ M.simplifyRep_mem
        (hM'nl y.val y.property.1))
  have hBM' : Disjoint M'.E B := disjoint_left.mpr fun _ hxM' ⟨y, hEq⟩ ↦ y.property.2
    ((hM'uniq y.property.1 (hEq ▸ hxM') (M.simplifyRep_parallel (hM'nl y.val y.property.1))) ▸
      M.simplifyRep_mem (hM'nl y.val y.property.1))
  let eAB : A ≃ B := Equiv.ofBijective (fun x : A ↦ ⟨M.simplifyRep x.val, x, rfl⟩)
    ⟨fun x₁ x₂ h ↦ Subtype.ext (hM'uniq x₁.property.1 x₂.property.1
        ((M.simplifyRep_parallel (hM'nl x₁.val x₁.property.1)).trans
          ((Subtype.mk.inj h : M.simplifyRep x₁.val = M.simplifyRep x₂.val) ▸
            (M.simplifyRep_parallel (hM'nl x₂.val x₂.property.1)).symm))),
     fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  let σ : Equiv.Perm α := swapDisjointEquiv hBA eAB
  have hσ_par : ∀ a : α, σ a = a ∨ M.Parallel a (σ a) := fun a ↦ by
    by_cases haA : a ∈ A
    · exact Or.inr (by rw [swapDisjointEquiv_apply_left hBA eAB haA]
                       exact M.simplifyRep_parallel (hM'nl a haA.1))
    · by_cases haB : a ∈ B
      · obtain ⟨x, hx⟩ := haB
        have hsymm : eAB.symm ⟨a, x, hx⟩ = x :=
          eAB.injective (by rw [Equiv.apply_symm_apply]; exact Subtype.ext hx.symm)
        exact Or.inr (by rw [swapDisjointEquiv_apply_right hBA eAB ⟨x, hx⟩, hsymm]
                         exact (hx ▸ M.simplifyRep_parallel (hM'nl x.val x.property.1)).symm)
      · exact Or.inl (swapDisjointEquiv_apply_of_notMem hBA eAB haA haB)
  let M'' : Matroid α := M'.mapEquiv σ
  have hM''M : M'' ≤m M := mapEquiv_eq_self_of_parallel hσ_par ▸ mapEquiv_isMinor hM' σ
  have hM''N : M''.IsIso N :=
    IsIso.trans (IsIso.symm ⟨Iso.ofEquiv (show M'.mapEquiv σ = M'' from rfl)⟩) hM'N
  have hM''simple : M''.Simple := let ⟨e⟩ := hM''N; e.simple_iff.mpr inferInstance
  have hM''sub : M''.E ⊆ M.simplifyGround := by
    rintro _ ⟨x, hxM', rfl⟩; change σ x ∈ M.simplifyGround
    by_cases hxS : x ∈ M.simplifyGround
    · rwa [swapDisjointEquiv_apply_of_notMem hBA eAB (fun h ↦ h.2 hxS)
        (hBM'.notMem_of_mem_left hxM')]
    · rw [swapDisjointEquiv_apply_left hBA eAB ⟨hxM', hxS⟩]; exact M.simplifyRep_mem (hM'nl x hxM')
  obtain ⟨C, D, hCE, -, -, hM''eq⟩ := hM''M.exists_eq_contract_delete_disjoint
  have hM''disj : M''.E ⊆ M.E \ M.closure C := fun x hx ↦
    ⟨M.simplifyGround_subset (hM''sub hx), fun hxcl ↦ by
      have hx' : x ∈ (M ／ C ＼ D).E := hM''eq ▸ hx; rw [delete_ground, contract_ground] at hx'
      exact ((hM''eq.symm ▸ (delete_isLoop_iff.mpr
        ⟨contract_isLoop_iff_mem_closure.mpr ⟨hxcl, hx'.1.2⟩, hx'.2⟩) : M''.IsLoop x)).not_isNonloop
        (M''.isNonloop_of_loopless hx)⟩
  let C' : Set α := {r ∈ M.simplifyGround | ∃ c ∈ C, M.Parallel c r}
  have hC'S : C' ⊆ M.simplifyGround := fun _ h ↦ h.1
  have hC'E : C' ⊆ M.E := hC'S.trans M.simplifyGround_subset
  have hclEq : M.closure C = M.closure C' := Subset.antisymm
    (M.closure_subset_closure_of_subset_closure fun c hcC ↦ by
      by_cases hloop : M.IsLoop c
      · exact hloop.mem_closure C'
      · have hnl := M.isNonloop_of_not_isLoop (hCE hcC) hloop
        exact M.closure_mono (singleton_subset_iff.mpr (show M.simplifyRep c ∈ C' from
          ⟨M.simplifyRep_mem hnl, c, hcC, M.simplifyRep_parallel hnl⟩))
          ((M.simplifyRep_parallel hnl).closure_eq.symm ▸ M.mem_closure_self c (hCE hcC)))
    (M.closure_subset_closure_of_subset_closure fun r ⟨_, c, hcC, hcr⟩ ↦
      M.closure_mono (singleton_subset_iff.mpr hcC)
        (hcr.closure_eq ▸ M.mem_closure_self r hcr.mem_ground_right))
  obtain ⟨B, hB⟩ := M.exists_isBasis C; obtain ⟨B', hB'⟩ := M.exists_isBasis C'
  have hB'S : M.simplify.IsBasis B' C' := M.simplify_isRestriction.isBasis_iff.mpr ⟨hB', hC'S⟩
  have hsub : M''.E ⊆ M.simplify.E \ C' := subset_sdiff.mpr ⟨hM''sub,
    disjoint_left.mpr fun x hxM'' hxC' ↦
      (hM''disj hxM'').2 (hclEq ▸ M.subset_closure C' hC'E hxC')⟩
  have hM''_eq_simp : M'' = M.simplify ／ C' ＼ ((M.simplify.E \ C') \ M''.E) := by
    rw [delete_eq_restrict, contract_ground, sdiff_sdiff_eq_self hsub]
    refine ext_indep rfl fun I (hIM'' : I ⊆ M''.E) ↦ ?_
    have hIM''eq : M''.Indep I ↔ (M ／ C).Indep I := by
      rw [hM''eq, delete_indep_iff, and_iff_left (disjoint_left.mpr fun x hxI hxD ↦
        (by have hx' := hM''eq ▸ hIM'' hxI; rw [delete_ground] at hx'; exact hx'.2 hxD))]
    have hd1 : Disjoint C I :=
      disjoint_sdiff_right.mono (M.subset_closure C hCE) (hIM''.trans hM''disj)
    have hd2 : Disjoint C' I :=
      disjoint_sdiff_right.mono (hclEq ▸ M.subset_closure C' hC'E) (hIM''.trans hM''disj)
    have hdcl : Disjoint (M.closure C) I := disjoint_sdiff_right.mono_right (hIM''.trans hM''disj)
    rw [hIM''eq, restrict_indep_iff, and_iff_left hIM'', hB.contract_indep_iff,
      hB'S.contract_indep_iff, M.simplify_isRestriction.indep_iff, simplify_ground,
      and_iff_left (union_subset (hIM''.trans hM''sub) (hB'.subset.trans hC'S)),
      and_iff_left hd1, and_iff_left hd2]
    have h1 : (M ／ M.closure C).Indep I ↔ M.Indep (I ∪ B) := by
      rw [hB.isBasis_closure_right.contract_indep_iff, and_iff_left hdcl]
    have h2 : (M ／ M.closure C).Indep I ↔ M.Indep (I ∪ B') := by
      rw [(hclEq ▸ hB'.isBasis_closure_right : M.IsBasis B' (M.closure C)).contract_indep_iff,
        and_iff_left hdcl]
    rw [← h1, h2]
  exact ⟨M'', hM''_eq_simp ▸ contract_delete_isMinor _ _ _, hM''N⟩

/-- Every canonical uniform matroid `unif r n` with `2 ≤ r` is simple. -/
theorem unif_simple_of_two_le {r n : ℕ} (hr : 2 ≤ r) : (unif r n).Simple :=
  ⟨fun _ hIE hI ↦ unifOn_indep_iff.mpr ⟨hIE, hI.trans (by exact_mod_cast hr)⟩⟩

/-- Instance form of simplicity of `unif 2 4`. -/
instance instSimpleUnifTwoFour : (unif 2 4).Simple := unif_simple_of_two_le le_rfl

/-- The four-point line `unif 2 4` ($U_{2,4}$) is simple. -/
theorem unif_two_four_simple : (unif 2 4).Simple := inferInstance

/-- A finite matroid `M` is binary if and only if its simplification `M.simplify` is binary. -/
theorem isBinary_simplify_iff (M : Matroid α) [M.Finite] : M.simplify.IsBinary ↔ M.IsBinary := by
  rw [isBinary_iff_not_hasIsoMinor_unif_two_four, isBinary_iff_not_hasIsoMinor_unif_two_four,
    hasIsoMinor_simplify_iff_of_simple]

/-- Disjoint direct sums of binary matroids are binary. -/
theorem IsBinary.disjointSum {M₁ M₂ : Matroid α} (h : Disjoint M₁.E M₂.E)
    (h₁ : M₁.IsBinary) (h₂ : M₂.IsBinary) : (M₁.disjointSum M₂ h).IsBinary :=
  IsRepresentableOver.disjointSum h h₁ h₂

/-- A disjoint direct sum `M₁.disjointSum M₂ h` is binary iff both summands are binary. -/
theorem isBinary_disjointSum_iff {M₁ M₂ : Matroid α} (h : Disjoint M₁.E M₂.E) :
    (M₁.disjointSum M₂ h).IsBinary ↔ M₁.IsBinary ∧ M₂.IsBinary :=
  ⟨fun hsum ↦ ⟨disjointSum_restrict_left M₁ M₂ h ▸
      hsum.restrict (disjointSum_ground_eq.symm ▸ subset_union_left),
    disjointSum_restrict_right M₁ M₂ h ▸
      hsum.restrict (disjointSum_ground_eq.symm ▸ subset_union_right)⟩,
   fun ⟨h₁, h₂⟩ ↦ h₁.disjointSum h h₂⟩

private lemma disjointSum_delete (M₁ M₂ : Matroid α) (h : Disjoint M₁.E M₂.E) (D : Set α) :
    (M₁.disjointSum M₂ h) ＼ D =
      (M₁ ＼ D).disjointSum (M₂ ＼ D) (h.mono sdiff_subset sdiff_subset) := by
  refine ext_indep (by simp [union_sdiff_distrib]) fun I _ ↦ ?_
  rw [delete_indep_iff, disjointSum_indep_iff, disjointSum_indep_iff, delete_indep_iff,
    delete_indep_iff, delete_ground, delete_ground]
  have h1 : I ∩ (M₁.E \ D) = (I ∩ M₁.E) \ D := by tauto_set
  have h2 : I ∩ (M₂.E \ D) = (I ∩ M₂.E) \ D := by tauto_set
  refine ⟨fun ⟨⟨hM₁, hM₂, hIE⟩, hID⟩ ↦ ?_, fun ⟨⟨hM₁, _⟩, ⟨hM₂, _⟩, hsub⟩ ↦ ?_⟩
  · rw [h1, h2, sdiff_eq_left.mpr (hID.mono_left inter_subset_left),
      sdiff_eq_left.mpr (hID.mono_left inter_subset_left)]
    exact ⟨⟨hM₁, hID.mono_left inter_subset_left⟩, ⟨hM₂, hID.mono_left inter_subset_left⟩,
      by rw [← union_sdiff_distrib]; exact subset_sdiff.mpr ⟨hIE, hID⟩⟩
  · rw [← union_sdiff_distrib] at hsub
    have hID : Disjoint I D := disjoint_sdiff_left.mono_left hsub
    rw [h1, sdiff_eq_left.mpr (hID.mono_left inter_subset_left)] at hM₁
    rw [h2, sdiff_eq_left.mpr (hID.mono_left inter_subset_left)] at hM₂
    exact ⟨⟨hM₁, hM₂, hsub.trans sdiff_subset⟩, hID⟩

private lemma disjointSum_eq_left_of_right_empty (M₁ M₂ : Matroid α) (h : Disjoint M₁.E M₂.E)
    (hE : M₂.E = ∅) : M₁.disjointSum M₂ h = M₁ :=
  ext_indep (by simp [hE]) fun I hI ↦ by
    rw [disjointSum_ground_eq, hE, union_empty] at hI
    rw [disjointSum_indep_iff, hE, inter_empty, union_empty, inter_eq_self_of_subset_left hI]
    exact ⟨fun h' ↦ h'.1, fun h' ↦ ⟨h', M₂.empty_indep, hI⟩⟩

/-- Every connected minor of `M₁.disjointSum M₂ h` is a minor of `M₁` or a minor of `M₂`. -/
theorem exists_isMinor_disjointSum_of_connected {M₁ M₂ M' : Matroid α} (h : Disjoint M₁.E M₂.E)
    (hM' : M' ≤m M₁.disjointSum M₂ h) [M'.Connected] : M' ≤m M₁ ∨ M' ≤m M₂ := by
  obtain ⟨C, D, hEq⟩ := hM'
  have hsep : M'.IsSeparator (M₁.E ∩ M'.E) := by
    have hC : ((M₁.disjointSum M₂ h) ／ C).IsSeparator (M₁.E ∩ ((M₁.disjointSum M₂ h) ／ C).E) := by
      rw [← dual_isSeparator_iff, dual_contract, delete_eq_restrict]
      exact (disjointSum_isSeparator_left M₁ M₂ h).dual.restrict sdiff_subset
    have hCD : M'.IsSeparator ((M₁.E ∩ ((M₁.disjointSum M₂ h) ／ C).E) ∩ M'.E) := by
      rw [hEq, delete_eq_restrict]; exact hC.restrict sdiff_subset
    rwa [show (M₁.E ∩ ((M₁.disjointSum M₂ h) ／ C).E) ∩ M'.E = M₁.E ∩ M'.E by
      rw [hEq, delete_ground, contract_ground]; tauto_set] at hCD
  have hcon : (M₁.disjointSum M₂ h) ／ C =
      (M₁ ／ C).disjointSum (M₂ ／ C) (h.mono sdiff_subset sdiff_subset) := by
    have h' : Disjoint M₁✶.E M₂✶.E := by rwa [dual_ground, dual_ground]
    rw [← dual_delete_dual, disjointSum_dual, disjointSum_delete M₁✶ M₂✶ h' C, disjointSum_dual]
    rfl
  have hsum : M' = (M₁ ／ C ＼ D).disjointSum (M₂ ／ C ＼ D)
      (h.mono (sdiff_subset.trans sdiff_subset) (sdiff_subset.trans sdiff_subset)) := by
    rw [hEq, hcon, disjointSum_delete]
  rcases hsep.eq_empty_or_eq_ground with hemp | hgr
  · right
    have hE₁ : (M₁ ／ C ＼ D).E = ∅ := eq_empty_of_forall_notMem fun x hx ↦
      notMem_empty x (hemp ▸ ⟨(sdiff_subset.trans sdiff_subset) hx,
        by rw [hsum, disjointSum_ground_eq]; exact Or.inl hx⟩)
    rw [hsum, disjointSum_comm, disjointSum_eq_left_of_right_empty _ _ _ hE₁]
    exact contract_delete_isMinor M₂ C D
  · left
    have hE₂ : (M₂ ／ C ＼ D).E = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by
      have hxM' : x ∈ M'.E := by rw [hsum, disjointSum_ground_eq]; exact Or.inr hx
      exact h.notMem_of_mem_left (hgr.symm ▸ hxM').1 ((sdiff_subset.trans sdiff_subset) hx)
    rw [hsum, disjointSum_eq_left_of_right_empty _ _ _ hE₂]
    exact contract_delete_isMinor M₁ C D

/-- For any connected matroid `N`, having an isomorphic `N`-minor distributes over disjoint direct
sums. -/
theorem hasIsoMinor_disjointSum_iff_of_connected {M₁ M₂ : Matroid α} (h : Disjoint M₁.E M₂.E)
    [N.Connected] :
    (M₁.disjointSum M₂ h).HasIsoMinor N ↔ M₁.HasIsoMinor N ∨ M₂.HasIsoMinor N := by
  have hM₁ : M₁ ≤m M₁.disjointSum M₂ h := isRestriction_isMinor (by
    have hr := restrict_isRestriction (M₁.disjointSum M₂ h) M₁.E
      (disjointSum_ground_eq.symm ▸ subset_union_left)
    rwa [disjointSum_restrict_left] at hr)
  have hM₂ : M₂ ≤m M₁.disjointSum M₂ h := isRestriction_isMinor (by
    have hr := restrict_isRestriction (M₁.disjointSum M₂ h) M₂.E
      (disjointSum_ground_eq.symm ▸ subset_union_right)
    rwa [disjointSum_restrict_right] at hr)
  refine ⟨fun ⟨M', hM', hM'N⟩ ↦ ?_,
    fun hdisj ↦ hdisj.elim (hM₁.hasIsoMinor.trans ·) (hM₂.hasIsoMinor.trans ·)⟩
  have : M'.Connected := hM'N.connected_iff.mpr inferInstance
  exact (exists_isMinor_disjointSum_of_connected h hM').imp (⟨M', ·, hM'N⟩) (⟨M', ·, hM'N⟩)

end Simplify

/-! ### 3. Clones and Clone Sets -/

section Clones

variable {α β : Type*} {M : Matroid α} {N : Matroid β} {x y z : α} {S T X A B C D R : Set α}

/-- Two ground-set elements `x, y ∈ M.E` are *clones* in `M` if swapping `x` and `y` is an
automorphism of `M`. -/
def IsClone (M : Matroid α) (x y : α) : Prop :=
  x ∈ M.E ∧ y ∈ M.E ∧ @Matroid.mapEquiv _ _ M (@Equiv.swap α (Classical.decEq α) x y) = M

lemma isClone_def [DecidableEq α] (M : Matroid α) (x y : α) :
    M.IsClone x y ↔ x ∈ M.E ∧ y ∈ M.E ∧ M.mapEquiv (Equiv.swap x y) = M := by
  have hdec : Classical.decEq α = ‹DecidableEq α› := Subsingleton.elim _ _
  dsimp only [IsClone]; rw [hdec]

lemma IsClone.mem_ground_left (h : M.IsClone x y) : x ∈ M.E := h.1

lemma IsClone.mem_ground_right (h : M.IsClone x y) : y ∈ M.E := h.2.1

lemma IsClone.mapEquiv_swap [DecidableEq α] (h : M.IsClone x y) :
    M.mapEquiv (Equiv.swap x y) = M := ((isClone_def M x y).mp h).2.2

lemma isClone_refl (hx : x ∈ M.E) : M.IsClone x x := by
  classical rw [isClone_def, Equiv.swap_self]
  exact ⟨hx, hx, ext_indep (by simp) fun _ _ ↦ by simp⟩

@[simp, grind =] lemma isClone_self_iff : M.IsClone x x ↔ x ∈ M.E :=
  ⟨IsClone.mem_ground_left, isClone_refl⟩

@[symm] lemma IsClone.symm (h : M.IsClone x y) : M.IsClone y x := by
  classical rw [isClone_def, Equiv.swap_comm]; exact ⟨h.2.1, h.1, h.mapEquiv_swap⟩

lemma isClone_comm : M.IsClone x y ↔ M.IsClone y x := ⟨IsClone.symm, IsClone.symm⟩

/-- Transitivity of `Matroid.IsClone`. -/
@[trans] theorem IsClone.trans (h₁ : M.IsClone x y) (h₂ : M.IsClone y z) : M.IsClone x z := by
  classical
  by_cases hxy : x = y
  · rwa [hxy]
  by_cases hyz : y = z
  · rwa [← hyz]
  by_cases hxz : x = z
  · rw [hxz]; exact isClone_refl h₂.2.1
  rw [isClone_def]; refine ⟨h₁.1, h₂.2.1, ?_⟩
  have hcomp :
      Equiv.swap x z = (Equiv.swap x y).trans ((Equiv.swap y z).trans (Equiv.swap x y)) := by
    ext a; simp only [Equiv.trans_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all
  rw [hcomp, mapEquiv_trans_eq, mapEquiv_trans_eq, h₁.mapEquiv_swap, h₂.mapEquiv_swap,
    h₁.mapEquiv_swap]

lemma IsClone.rk_swap [DecidableEq α] (h : M.IsClone x y) (X : Set α) :
    M.rk (Equiv.swap x y '' X) = M.rk X := by
  have h1 := mapEquiv_eRk_image M (Equiv.swap x y) X; rw [h.mapEquiv_swap] at h1
  rw [rk_def, rk_def, h1]

lemma IsClone.dual (h : M.IsClone x y) : M✶.IsClone x y := by
  classical
  rw [isClone_def, dual_ground, ← mapEquiv_dual_eq, h.mapEquiv_swap]; exact ⟨h.1, h.2.1, rfl⟩

@[simp] lemma dual_isClone_iff : M✶.IsClone x y ↔ M.IsClone x y :=
  ⟨fun h ↦ by simpa using h.dual, IsClone.dual⟩

private lemma swap_image_eq_self_of_mem [DecidableEq α] {x y : α} {R : Set α}
    (hx : x ∈ R) (hy : y ∈ R) : Equiv.swap x y '' R = R := by
  have hmem : ∀ a ∈ R, Equiv.swap x y a ∈ R := fun a ha ↦ by
    rw [Equiv.swap_apply_def]; split_ifs <;> assumption
  exact Set.ext fun a ↦ ⟨fun ⟨b, hb, hab⟩ ↦ hab ▸ hmem b hb,
    fun ha ↦ ⟨Equiv.swap x y a, hmem a ha, Equiv.swap_apply_self _ _ _⟩⟩

lemma IsClone.restrict (h : M.IsClone x y) (hx : x ∈ R) (hy : y ∈ R) : (M ↾ R).IsClone x y := by
  classical
  rw [isClone_def, restrict_ground_eq, mapEquiv_restrict_eq, h.mapEquiv_swap,
    swap_image_eq_self_of_mem hx hy]
  exact ⟨hx, hy, rfl⟩

private lemma Iso.isClone_of_iso {γ δ : Type*} {K : Matroid γ} {L : Matroid δ}
    (g : K.Iso L) {a b : γ} (ha : a ∈ K.E) (hb : b ∈ K.E) (hcl : K.IsClone a b) :
    L.IsClone (g.toEquiv ⟨a, ha⟩ : δ) (g.toEquiv ⟨b, hb⟩ : δ) := by
  classical
  let a' : δ := (g.toEquiv ⟨a, ha⟩).val; let b' : δ := (g.toEquiv ⟨b, hb⟩).val
  have ha' : a' ∈ L.E := (g.toEquiv ⟨a, ha⟩).property; have hb' : b' ∈ L.E :=
      (g.toEquiv ⟨b, hb⟩).property
  have hground : (L.mapEquiv (Equiv.swap a' b')).E = L.E := by
    rw [mapEquiv_ground_eq, swap_image_eq_self_of_mem ha' hb']
  let φ : L.Iso L := g.symm.trans ((Iso.ofEquiv hcl.mapEquiv_swap).trans g)
  have hφ_val : ∀ w : L.E, (φ.toEquiv w : δ) = Equiv.swap a' b' w.val := fun w ↦ by
    change (g.toEquiv ⟨Equiv.swap a b (g.toEquiv.symm w).val, _⟩ : δ) = Equiv.swap a' b' w.val
    by_cases hw1 : w = g.toEquiv ⟨a, ha⟩
    · subst hw1; simp [a', b']
    · by_cases hw2 : w = g.toEquiv ⟨b, hb⟩
      · subst hw2; simp [a', b']
      · have hsub : (⟨Equiv.swap a b (g.toEquiv.symm w).val,
            ((Iso.ofEquiv hcl.mapEquiv_swap).toEquiv (g.symm.toEquiv w)).property⟩ : K.E) =
            g.toEquiv.symm w := Subtype.ext (Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ hw1 (by rw [← g.toEquiv.apply_symm_apply w]; exact congr_arg _ (Subtype.ext h)))
          (fun h ↦ hw2 (by rw [← g.toEquiv.apply_symm_apply w]; exact congr_arg _ (Subtype.ext h))))
        rw [hsub, Equiv.swap_apply_of_ne_of_ne (fun h ↦ hw1 (Subtype.ext h))
          (fun h ↦ hw2 (Subtype.ext h))]
        exact congr_arg Subtype.val (g.toEquiv.apply_symm_apply w)
  have hφ_img : ∀ {J : Set δ}, J ⊆ L.E → φ.image J = Equiv.swap a' b' '' J := fun {J} hJL ↦ by
    ext y; simp only [Iso.image_def, mem_image, mem_preimage, Subtype.exists]
    exact ⟨fun ⟨_, _, ⟨w, hwL, hwJ, hw⟩, hy⟩ ↦
        ⟨w, hwJ, (hφ_val ⟨w, hwL⟩).symm.trans ((congr_arg Subtype.val hw).trans hy)⟩,
      fun ⟨w, hwJ, hwy⟩ ↦ ⟨_, (φ.toEquiv ⟨w, hJL hwJ⟩).property,
        ⟨w, hJL hwJ, hwJ, rfl⟩, (hφ_val ⟨w, hJL hwJ⟩).trans hwy⟩⟩
  rw [isClone_def]
  refine ⟨ha', hb', ext_indep hground fun J hJL' ↦ ?_⟩
  have hJL : J ⊆ L.E := hground ▸ hJL'
  rw [mapEquiv_indep_iff, Equiv.symm_swap, ← hφ_img hJL, φ.indep_image_iff hJL]

/-- Bundled matroid isomorphisms preserve clones. -/
theorem Iso.isClone_iff (e : M.Iso N) (hx : x ∈ M.E) (hy : y ∈ M.E) :
    N.IsClone (e.toEquiv ⟨x, hx⟩ : β) (e.toEquiv ⟨y, hy⟩ : β) ↔ M.IsClone x y :=
  ⟨fun h ↦ by
      simpa using e.symm.isClone_of_iso (e.toEquiv ⟨x, hx⟩).property
        (e.toEquiv ⟨y, hy⟩).property h,
   e.isClone_of_iso hx hy⟩

/-- A subset `S ⊆ M.E` is a *clone set* of `M` if every pair in `S` are clones in `M`. -/
def IsCloneSet (M : Matroid α) (S : Set α) : Prop :=
  S ⊆ M.E ∧ ∀ ⦃x y⦄, x ∈ S → y ∈ S → M.IsClone x y

lemma isCloneSet_def (M : Matroid α) (S : Set α) :
    M.IsCloneSet S ↔ S ⊆ M.E ∧ ∀ ⦃x y⦄, x ∈ S → y ∈ S → M.IsClone x y := Iff.rfl

lemma IsCloneSet.subset_ground (hS : M.IsCloneSet S) : S ⊆ M.E := hS.1

lemma IsCloneSet.subset (hS : M.IsCloneSet S) (hTS : T ⊆ S) : M.IsCloneSet T :=
  ⟨hTS.trans hS.1, fun _ _ hx hy ↦ hS.2 (hTS hx) (hTS hy)⟩

@[simp] lemma isCloneSet_empty (M : Matroid α) : M.IsCloneSet ∅ :=
  ⟨empty_subset _, fun _ _ hx ↦ False.elim hx⟩

@[simp] lemma isCloneSet_singleton_iff : M.IsCloneSet {x} ↔ x ∈ M.E :=
  ⟨fun h ↦ h.1 rfl, fun hx ↦ ⟨singleton_subset_iff.mpr hx, fun _ _ ha hb ↦ by
    rw [mem_singleton_iff.mp ha, mem_singleton_iff.mp hb]; exact isClone_refl hx⟩⟩

lemma IsCloneSet.dual (hS : M.IsCloneSet S) : M✶.IsCloneSet S :=
  ⟨hS.1, fun _ _ hx hy ↦ (hS.2 hx hy).dual⟩

@[simp] lemma dual_isCloneSet_iff : M✶.IsCloneSet S ↔ M.IsCloneSet S :=
  ⟨fun h ↦ by simpa using h.dual, IsCloneSet.dual⟩

lemma IsCloneSet.restrict (hS : M.IsCloneSet S) (hSR : S ⊆ R) : (M ↾ R).IsCloneSet S :=
  ⟨hSR, fun _ _ hx hy ↦ (hS.2 hx hy).restrict (hSR hx) (hSR hy)⟩

lemma IsCloneSet.delete (hS : M.IsCloneSet S) (hdisj : Disjoint S D) : (M ＼ D).IsCloneSet S := by
  rw [delete_eq_restrict]; exact hS.restrict (subset_sdiff.mpr ⟨hS.1, hdisj⟩)

lemma IsCloneSet.contract (hS : M.IsCloneSet S) (hdisj : Disjoint S C) : (M ／ C).IsCloneSet S := by
  rw [← dual_delete_dual]; exact (hS.dual.delete hdisj).dual

/-- Bundled matroid isomorphisms map clone sets to clone sets. -/
theorem Iso.isCloneSet_image (e : M.Iso N) (hS : M.IsCloneSet S) : N.IsCloneSet (e.image S) := by
  refine ⟨e.image_subset_ground S, ?_⟩
  rintro _ _ ⟨_, ⟨⟨a, haM⟩, haS, rfl⟩, rfl⟩ ⟨_, ⟨⟨b, hbM⟩, hbS, rfl⟩, rfl⟩
  exact (e.isClone_iff haM hbM).mpr (hS.2 haS hbS)

/-- Every permutation `σ` with finite moved-point set contained in a clone set `S` is an
automorphism of `M`. -/
theorem IsCloneSet.mapEquiv_eq_of_support_subset (hS : M.IsCloneSet S) {σ : Equiv.Perm α}
    (hfin : {a | σ a ≠ a}.Finite) (hsupp : {a | σ a ≠ a} ⊆ S) : M.mapEquiv σ = M := by
  classical
  have aux : ∀ n : ℕ, ∀ τ : Equiv.Perm α,
      {a | τ a ≠ a}.Finite → {a | τ a ≠ a} ⊆ S → {a | τ a ≠ a}.ncard ≤ n → M.mapEquiv τ = M := by
    intro n; induction n with
    | zero =>
      intro τ hτfin _ hcard
      have hemp : {a | τ a ≠ a} = ∅ := (ncard_eq_zero hτfin).mp (Nat.eq_zero_of_le_zero hcard)
      rw [show τ = Equiv.refl α from Equiv.ext fun a ↦
        by_contra fun hne ↦ notMem_empty a (hemp ▸ hne)]
      exact ext_indep (by simp) fun _ _ ↦ by simp
    | succ n ih =>
      intro τ hτfin hτsupp hcard
      rcases ({a | τ a ≠ a} : Set α).eq_empty_or_nonempty with hemp | ⟨a, ha⟩
      · exact ih τ hτfin hτsupp (by rw [hemp, ncard_empty]; exact Nat.zero_le n)
      · let b : α := τ a
        have hb : b ∈ {c | τ c ≠ c} := fun h ↦ ha (τ.injective h)
        let τ' : Equiv.Perm α := τ.trans (Equiv.swap a b)
        have hsub : {c | τ' c ≠ c} ⊆ {c | τ c ≠ c} \ {a} := fun c hc ↦
          ⟨fun hτc ↦ hc (by
            have hca : c ≠ a := fun h ↦ ha (h ▸ hτc); have hcb : c ≠ b := fun h ↦ hb (h ▸ hτc)
            simp [τ', hτc, Equiv.swap_apply_of_ne_of_ne hca hcb]),
           fun hca ↦ hc (by rw [mem_singleton_iff.mp hca]; simp [τ', b])⟩
        have hlt := (ncard_le_ncard hsub hτfin.sdiff).trans_lt
          (ncard_lt_ncard (sdiff_singleton_ssubset.mpr ha) hτfin)
        have hMτ' := ih τ' (hτfin.subset (hsub.trans sdiff_subset))
          ((hsub.trans sdiff_subset).trans hτsupp) (by omega)
        rw [show τ = τ'.trans (Equiv.swap a b) from Equiv.ext fun c ↦ by simp [τ'],
          mapEquiv_trans_eq, hMτ', (hS.2 (hτsupp ha) (hτsupp hb)).mapEquiv_swap]
  exact aux {a | σ a ≠ a}.ncard σ hfin hsupp le_rfl

/-- **Clone-Set Rank Symmetry**: if `S` is a clone set of `M` disjoint from `X`, and `A, B ⊆ S` are
finite subsets of equal cardinality, then `M.rk (X ∪ A) = M.rk (X ∪ B)`. -/
theorem IsCloneSet.rk_union_eq_of_ncard_eq (hS : M.IsCloneSet S) (hXS : Disjoint X S)
    (hAS : A ⊆ S) (hBS : B ⊆ S) (hAfin : A.Finite) (hBfin : B.Finite) (hcard : A.ncard = B.ncard) :
    M.rk (X ∪ A) = M.rk (X ∪ B) := by
  classical
  have hABcard : (A \ B).ncard = (B \ A).ncard := by
    have h1 := ncard_union_eq (s := A \ B) (t := A ∩ B) disjoint_sdiff_inter hAfin.sdiff
      (hAfin.subset inter_subset_left)
    have h2 := ncard_union_eq (s := B \ A) (t := B ∩ A) disjoint_sdiff_inter hBfin.sdiff
      (hBfin.subset inter_subset_left)
    rw [sdiff_union_inter] at h1 h2; rw [inter_comm] at h2; omega
  have : Finite ↑(A \ B) := hAfin.sdiff.to_subtype; have : Finite ↑(B \ A) := hBfin.sdiff.to_subtype
  let e : ↑(A \ B) ≃ ↑(B \ A) := (Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq])).trans
    (Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, ← hABcard])).symm
  have hdisj : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  let σ : Equiv.Perm α := swapDisjointEquiv hdisj e
  have hsupp_sub : {a | σ a ≠ a} ⊆ (A \ B) ∪ (B \ A) := fun a ha ↦ by_contra fun hnot ↦ ha
    (swapDisjointEquiv_apply_of_notMem hdisj e (fun h ↦ hnot (Or.inl h)) (fun h ↦ hnot (Or.inr h)))
  have hMσ : M.mapEquiv σ = M :=
    hS.mapEquiv_eq_of_support_subset ((hAfin.sdiff.union hBfin.sdiff).subset hsupp_sub)
      (hsupp_sub.trans (union_subset (sdiff_subset.trans hAS) (sdiff_subset.trans hBS)))
  have hfixX : ∀ x ∈ X, σ x = x := fun x hxX ↦ swapDisjointEquiv_apply_of_notMem hdisj e
    (fun h ↦ hXS.notMem_of_mem_left hxX (hAS h.1)) (fun h ↦ hXS.notMem_of_mem_left hxX (hBS h.1))
  have himg : σ '' (X ∪ A) = X ∪ B := Set.ext fun y ↦ by
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx.elim (fun hxX ↦ Or.inl (by rwa [hfixX x hxX])) fun hxA ↦
      Or.inr ?_, fun hy ↦ ⟨σ y, hy.elim (fun hyX ↦ Or.inl (by rwa [hfixX y hyX])) fun hyB ↦
      Or.inr ?_, σ.symm_apply_apply y⟩⟩
    · by_cases hxB : x ∈ B
      · rwa [swapDisjointEquiv_apply_of_notMem hdisj e (fun h ↦ h.2 hxB) (fun h ↦ h.2 hxA)]
      · rw [swapDisjointEquiv_apply_left hdisj e ⟨hxA, hxB⟩]; exact (e ⟨x, hxA, hxB⟩).property.1
    · by_cases hyA : y ∈ A
      · rwa [swapDisjointEquiv_apply_of_notMem hdisj e (fun h ↦ h.2 hyB) (fun h ↦ h.2 hyA)]
      · rw [swapDisjointEquiv_apply_right hdisj e ⟨hyB, hyA⟩]; exact
          (e.symm ⟨y, hyB, hyA⟩).property.1
  have h1 := mapEquiv_eRk_image M σ (X ∪ A); rw [hMσ, himg] at h1; rw [rk_def, rk_def, h1]

end Clones

/-! ### 4. Minor-Closed Matroid Classes and Excluded Minors -/

section MinorClosed

universe u

/-- A universe-`u` class of matroids `C` is *minor-closed* if it is closed under isomorphic minors.
-/
def IsMinorClosedClass (C : ∀ {γ : Type u}, Matroid γ → Prop) : Prop :=
  ∀ {γ δ : Type u} {M : Matroid γ} {N : Matroid δ}, M.HasIsoMinor N → C M → C N

lemma isMinorClosedClass_def (C : ∀ {γ : Type u}, Matroid γ → Prop) :
    IsMinorClosedClass C ↔
      ∀ {γ δ : Type u} {M : Matroid γ} {N : Matroid δ}, M.HasIsoMinor N → C M → C N := Iff.rfl

/-- A universe-`u` class of matroids `C` is *dual-closed* on finite matroids if `C M → C M✶` for
every finite matroid `M`. -/
def IsDualClosedClass (C : ∀ {γ : Type u}, Matroid γ → Prop) : Prop :=
  ∀ {γ : Type u} {M : Matroid γ}, M.Finite → C M → C M✶

lemma isDualClosedClass_def (C : ∀ {γ : Type u}, Matroid γ → Prop) :
    IsDualClosedClass C ↔ ∀ {γ : Type u} {M : Matroid γ}, M.Finite → C M → C M✶ := Iff.rfl

/-- A matroid `N` is an *excluded minor* of a class `C` if `¬ C N` while every strict minor
`M' ≤m N` (`M' ≠ N`) belongs to `C`. -/
def IsExcludedMinorOf (C : ∀ {γ : Type u}, Matroid γ → Prop) {γ : Type u} (N : Matroid γ) : Prop :=
  ¬ C N ∧ ∀ ⦃M' : Matroid γ⦄, M' ≤m N → M' ≠ N → C M'

lemma isExcludedMinorOf_def (C : ∀ {γ : Type u}, Matroid γ → Prop) {γ : Type u} (N : Matroid γ) :
    IsExcludedMinorOf C N ↔ ¬ C N ∧ ∀ ⦃M' : Matroid γ⦄, M' ≤m N → M' ≠ N → C M' := Iff.rfl

lemma IsMinorClosedClass.iff_of_isIso {C : ∀ {γ : Type u}, Matroid γ → Prop}
    (hC : IsMinorClosedClass C) {γ δ : Type u} {M : Matroid γ} {N : Matroid δ} (h : M.IsIso N) :
    C M ↔ C N := ⟨hC h.hasIsoMinor, hC h.symm.hasIsoMinor⟩

lemma IsMinorClosedClass.of_isMinor {C : ∀ {γ : Type u}, Matroid γ → Prop}
    (hC : IsMinorClosedClass C) {γ : Type u} {M N : Matroid γ} (hNM : N ≤m M) (hM : C M) : C N :=
  hC hNM.hasIsoMinor hM

/-- **Excluded-Minor Existence for Minor-Closed Classes**: a finite matroid `M` fails to belong to
a minor-closed class `C` iff `M` contains an excluded minor of `C`. -/
theorem IsMinorClosedClass.exists_isExcludedMinorOf_of_not
    {C : ∀ {γ : Type u}, Matroid γ → Prop} (hC : IsMinorClosedClass C) {γ : Type u}
    {M : Matroid γ} [M.Finite] :
    ¬ C M ↔ ∃ N : Matroid γ, N ≤m M ∧ IsExcludedMinorOf C N := by
  refine ⟨fun hnotM ↦ ?_, fun ⟨N, hNM, hN⟩ hM ↦ hN.1 (hC.of_isMinor hNM hM)⟩
  have aux : ∀ n : ℕ, ∀ {K : Matroid γ} [K.Finite],
      K.E.ncard = n → ¬ C K → ∃ N : Matroid γ, N ≤m K ∧ IsExcludedMinorOf C N := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro K _ hcard hnotK
      by_cases hmin : ∀ ⦃K' : Matroid γ⦄, K' ≤m K → K' ≠ K → C K'
      · exact ⟨K, IsMinor.refl, hnotK, hmin⟩
      · push Not at hmin; obtain ⟨K', hK'K, hK'ne, hnotK'⟩ := hmin
        have : K'.Finite := ⟨K.ground_finite.subset hK'K.subset⟩
        have hlt : K'.E.ncard < n := hcard ▸ ncard_lt_ncard (isStrictMinor_iff_isMinor_ssubset.mp
          (isStrictMinor_iff_isMinor_ne.mpr ⟨hK'K, hK'ne⟩)).2 K.ground_finite
        obtain ⟨N, hNK', hN⟩ := ih K'.E.ncard hlt rfl hnotK'
        exact ⟨N, hNK'.trans hK'K, hN⟩
  exact aux M.E.ncard rfl hnotM

/-- Binary matroids form a minor-closed class in every universe. -/
theorem isMinorClosedClass_isBinary :
    IsMinorClosedClass (fun {γ : Type u} (M : Matroid γ) ↦ M.IsBinary) :=
  fun hMN hM ↦ hM.of_hasIsoMinor hMN

/-- Binary matroids form a dual-closed class on finite matroids in every universe. -/
theorem isDualClosedClass_isBinary :
    IsDualClosedClass (fun {γ : Type u} (M : Matroid γ) ↦ M.IsBinary) :=
  fun _ hM ↦ hM.dual

/-- **Unique Excluded Minor of Binary Matroids**: a finite matroid `M` (in any universe) is an
excluded minor for the class of binary matroids iff `M` is isomorphic to `unif 2 4`. -/
theorem isExcludedMinorOf_isBinary_iff {γ : Type u} {M : Matroid γ} [M.Finite] :
    IsExcludedMinorOf (fun {_} N ↦ N.IsBinary) M ↔ M.IsIso (unif 2 4) := by
  refine ⟨fun ⟨hnotM, hmin⟩ ↦ ?_, fun hIso ↦
    ⟨fun hM ↦ not_isBinary_unif_two_four (hIso.isBinary_iff.mp hM), fun M' hM'M hM'ne ↦ ?_⟩⟩
  · obtain ⟨M', hM'M, hM'u⟩ : M.HasIsoMinor (unif 2 4) :=
      by_contra fun hnu ↦ hnotM (isBinary_iff_not_hasIsoMinor_unif_two_four.mpr hnu)
    by_cases hEq : M' = M
    · exact hEq ▸ hM'u
    · exact False.elim (not_isBinary_unif_two_four (hM'u.isBinary_iff.mp (hmin hM'M hEq)))
  · have : M'.Finite := ⟨M.ground_finite.subset hM'M.subset⟩
    refine isBinary_iff_not_hasIsoMinor_unif_two_four.mpr fun ⟨M'', hM''M', ⟨eM''⟩⟩ ↦ ?_
    obtain ⟨eM⟩ := hIso
    have hcard : ∀ {K : Matroid γ}, K.Iso (unif 2 4) → K.E.ncard = 4 := fun e ↦ by
      have h1 := e.ncard_image Subset.rfl
      rw [e.image_ground, unif_ground, ncard_univ, Nat.card_fin] at h1; exact h1.symm
    have hlt := ncard_lt_ncard (isStrictMinor_iff_isMinor_ssubset.mp
      (isStrictMinor_iff_isMinor_ne.mpr ⟨hM'M, hM'ne⟩)).2 M.ground_finite
    have hle := ncard_le_ncard hM''M'.subset M'.ground_finite
    have := hcard eM; have := hcard eM''; omega

end MinorClosed

/-! ### 5. Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

universe u

variable (α : Type*) [Nontrivial α]

/-- Non-vacuity and non-tautology witnesses for `Matroid.Parallel` on any nontrivial carrier `α`. -/
theorem exists_ne_parallel_and_not_parallel :
    (∃ (M : Matroid α) (e f : α), e ≠ f ∧ M.Parallel e f) ∧
      (∃ (M : Matroid α) (e f : α), M.IsNonloop e ∧ M.IsNonloop f ∧ ¬ M.Parallel e f) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  refine ⟨⟨unifOn {a, b} 1, a, b, hab, (parallel_iff_isCircuit_of_ne hab).mpr ?_⟩,
    ⟨freeOn {a, b}, a, b, freeOn_isNonloop_iff.mpr (mem_insert a _),
      freeOn_isNonloop_iff.mpr (mem_insert_of_mem a rfl), fun h ↦ hab h.eq_of_simple⟩⟩
  rw [unifOn_isCircuit_iff, encard_pair hab]; exact ⟨Subset.rfl, rfl⟩

/-- Non-vacuity witness for `Matroid.IsClone` and `Matroid.IsCloneSet` on any nontrivial carrier. -/
theorem exists_nontrivial_isCloneSet :
    ∃ (M : Matroid α) (S : Set α), S.Nontrivial ∧ M.IsCloneSet S := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have himg := swap_image_eq_self_of_mem (mem_insert a {b}) (mem_insert_of_mem a rfl)
  have hcl : (freeOn {a, b}).IsClone a b :=
    (isClone_def _ a b).mpr ⟨mem_insert a _, mem_insert_of_mem a rfl,
      ext_indep (by rw [mapEquiv_ground_eq, freeOn_ground, himg]) fun I hIE ↦ by
        rw [mapEquiv_ground_eq, freeOn_ground, himg] at hIE
        rw [mapEquiv_indep_iff, freeOn_indep_iff, freeOn_indep_iff, Equiv.symm_swap]
        exact ⟨fun _ ↦ hIE, fun h ↦ (Set.image_mono h).trans_eq himg⟩⟩
  refine ⟨freeOn {a, b}, {a, b}, ⟨a, mem_insert a _, b, mem_insert_of_mem a rfl, hab⟩,
    Subset.rfl, fun _ _ hx hy ↦ ?_⟩
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  exacts [isClone_refl hcl.mem_ground_left, hcl, hcl.symm, isClone_refl hcl.mem_ground_right]

/-- Non-tautology witness for `Matroid.IsClone` and `Matroid.IsCloneSet` on any nontrivial
carrier. -/
theorem exists_mem_ground_not_isClone_and_not_isCloneSet :
    ∃ (M : Matroid α) (x y : α),
      x ∈ M.E ∧ y ∈ M.E ∧ ¬ M.IsClone x y ∧ ¬ M.IsCloneSet {x, y} := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have hnot : ¬ (freeOn {a} ↾ {a, b}).IsClone a b := fun hcl ↦ by
    have h1 := congr_arg (fun K : Matroid α ↦ K.Indep {b}) hcl.mapEquiv_swap
    rw [mapEquiv_indep_iff, Equiv.symm_swap, image_singleton, Equiv.swap_apply_right,
      restrict_indep_iff, restrict_indep_iff, freeOn_indep_iff, freeOn_indep_iff] at h1
    exact hab.symm (singleton_subset_iff.mp (h1.mp ⟨Subset.rfl, singleton_subset_iff.mpr
      (mem_insert a _)⟩).1)
  exact ⟨freeOn {a} ↾ {a, b}, a, b, mem_insert a _, mem_insert_of_mem a rfl, hnot,
    fun hS ↦ hnot (hS.2 (mem_insert a _) (mem_insert_of_mem a rfl))⟩

/-- Non-tautology witness for `Matroid.IsMinorClosedClass` on `ULift (Fin 2)`. -/
theorem exists_not_isMinorClosedClass :
    ∃ C : ∀ {γ : Type u}, Matroid γ → Prop,
      (∃ M : Matroid (ULift.{u} (Fin 2)), C M) ∧ ¬ IsMinorClosedClass C := by
  refine ⟨fun {_} M ↦ M.Nonempty,
    ⟨freeOn (univ : Set (ULift.{u} (Fin 2))), ⟨⟨ULift.up 0, trivial⟩⟩⟩, fun hC ↦ ?_⟩
  have hEq : emptyOn (ULift.{u} (Fin 2)) = (freeOn (univ : Set (ULift.{u} (Fin 2)))) ／ ∅ ＼ univ :=
    ext_indep (by simp) fun I hI ↦ by rw [emptyOn_ground, subset_empty_iff] at hI; subst hI; simp
  have hmin : emptyOn (ULift.{u} (Fin 2)) ≤m freeOn (univ : Set (ULift.{u} (Fin 2))) :=
    hEq ▸ contract_delete_isMinor _ _ _
  exact not_nonempty_empty (hC.of_isMinor hmin ⟨⟨ULift.up 0, trivial⟩⟩).ground_nonempty

/-- Non-vacuity and non-tautology witnesses for `Matroid.IsExcludedMinorOf`: `unif 2 4` is an
excluded minor of binary matroids, whereas `unif 2 5` is non-binary yet not an excluded minor. -/
theorem isExcludedMinorOf_isBinary_unif_two_four_and_not_two_five :
    IsExcludedMinorOf (fun {_} M ↦ M.IsBinary) (unif 2 4) ∧
      ¬ (unif 2 5).IsBinary ∧ ¬ IsExcludedMinorOf (fun {_} M ↦ M.IsBinary) (unif 2 5) := by
  have hmin : (unif 2 5) ＼ ({0} : Set (Fin 5)) ≤m unif 2 5 := by
    simpa using contract_delete_isMinor (unif 2 5) ∅ {0}
  have hne : (unif 2 5) ＼ ({0} : Set (Fin 5)) ≠ unif 2 5 := fun hEq ↦
    ((delete_ground _ _ ▸ (hEq.symm ▸ mem_univ 0) : (0 : Fin 5) ∈ (unif 2 5).E \ {0})).2 rfl
  have hnb : ¬ ((unif 2 5) ＼ ({0} : Set (Fin 5))).IsBinary := fun hbin ↦
    not_isBinary_unif_two_four ((unif_deleteElem_isIso 2 4 0).isBinary_iff.mp hbin)
  exact ⟨isExcludedMinorOf_isBinary_iff.mpr (isIso_refl _),
    fun hbin ↦ hnb (hbin.minor hmin), fun hEx ↦ hnb (hEx.2 hmin hne)⟩

end Witnesses

end Matroid
