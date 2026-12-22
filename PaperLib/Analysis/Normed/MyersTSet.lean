/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.Analysis.Normed.Group.Basic

import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Order.Zorn

/-!
# Myers T-Sets in Seminormed and Real Normed Spaces

This module formalizes Myers's theory of T-sets (maximal norm-additive cones) in seminormed
additive commutative groups and real normed vector spaces. A subset `U` of a seminormed
additive commutative group `A` has the *Myers T-set property* if the norm is additive on all
finite lists of elements of `U`: `‖l.sum‖ = (l.map norm).sum`. A *Myers T-set* is an
inclusion-maximal set with this property.

## Main declarations

* `Set.IsMyersTSetProperty`, `Set.isMyersTSetProperty_def`, `Set.isMyersTSetProperty_iff`,
  `Set.isMyersTSetProperty_iff_fin`: norm-additivity on finite lists and finite indexed families.
* `Set.IsMyersTSet`, `Set.isMyersTSet_def`, `Set.isMyersTSet_iff`, `Set.IsMyersTSet.property`,
  `Set.IsMyersTSet.eq_of_subset`: Myers T-sets as inclusion-maximal norm-additive subsets.
* `Set.exists_subset_isMyersTSet`, `Set.isMyersTSetProperty_singleton`,
  `Set.exists_mem_isMyersTSet`: Zorn's lemma extension of any norm-additive set to a Myers T-set
  and existence of a Myers T-set containing any vector in a real seminormed space.
* `Set.IsMyersTSet.zero_mem`, `Set.IsMyersTSet.add_mem`, `Set.IsMyersTSet.sum_mem`,
  `Set.IsMyersTSet.smul_nonneg_mem`: cone closure properties (`0 ∈ U`, closure under addition,
  finite sums, and nonnegative real scalar multiplication without completeness).
* `Set.IsMyersTSet.image_isometryEquiv`: invariance under origin-preserving surjective isometries
  between real normed spaces via the Mazur--Ulam theorem.
* `Set.isMyersTSet_Ici_zero_real`, `Set.not_isMyersTSet_univ_real`: concrete witnesses on `ℝ`.

## References

* Shiho Oi, *ISOMETRIES AND HERMITIAN OPERATORS ON SPACES OF VECTOR-VALUED LIPSCHITZ MAPS*,
  arXiv:2106.11546 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Set

section ListHelpers

private lemma norm_list_sum_le {A : Type*} [SeminormedAddCommGroup A] (l : List A) :
    ‖l.sum‖ ≤ (l.map norm).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simpa only [List.sum_cons, List.map_cons] using (norm_add_le a as.sum).trans (by gcongr)

private lemma list_sum_eq_nsmul_of_forall_eq {A : Type*} [AddCommMonoid A] (y : A) (l : List A)
    (h : ∀ x ∈ l, x = y) : l.sum = l.length • y := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have ha : a = y := h a List.mem_cons_self
    have has := ih fun b hb ↦ h b (List.mem_cons_of_mem a hb)
    rw [List.sum_cons, ha, has, List.length_cons, succ_nsmul']

private lemma list_map_norm_sum_eq_of_forall_eq {A : Type*} [SeminormedAddCommGroup A] (y : A)
    (l : List A) (h : ∀ x ∈ l, x = y) : (l.map norm).sum = (l.length : ℝ) * ‖y‖ := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have ha : a = y := h a List.mem_cons_self
    have has := ih fun b hb ↦ h b (List.mem_cons_of_mem a hb)
    rw [List.map_cons, List.sum_cons, ha, has, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm]

private lemma list_filter_sum_add {A : Type*} [AddCommMonoid A] (p : A → Bool) (l : List A) :
    (l.filter p).sum + (l.filter (fun x ↦ !p x)).sum = l.sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    by_cases hp : p a
    · simp only [List.filter_cons, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.sum_cons, add_assoc, ih]
    · have hp' : p a = false := Bool.eq_false_iff.mpr hp
      simp only [List.filter_cons, hp', Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        List.sum_cons, add_left_comm, ih]

private lemma list_map_norm_filter_add {A : Type*} [SeminormedAddCommGroup A] (p : A → Bool)
    (l : List A) :
    ((l.filter p).map norm).sum + ((l.filter (fun x ↦ !p x)).map norm).sum =
      (l.map norm).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    by_cases hp : p a
    · simp only [List.filter_cons, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.sum_cons, add_assoc, ih]
    · have hp' : p a = false := Bool.eq_false_iff.mpr hp
      simp only [List.filter_cons, hp', Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        List.map_cons, List.sum_cons]
      rw [add_left_comm, ih]

end ListHelpers

section Definitions

variable {A : Type*} [SeminormedAddCommGroup A]

/-- A subset `U` of a seminormed additive commutative group `A` has the *Myers T-set property*
if `‖l.sum‖ = (l.map norm).sum` for every finite list `l` of elements of `U`. -/
def IsMyersTSetProperty (U : Set A) : Prop :=
  ∀ l : List A, (∀ a ∈ l, a ∈ U) → ‖l.sum‖ = (l.map norm).sum

/-- Definitional unfolding of `Set.IsMyersTSetProperty`. -/
theorem isMyersTSetProperty_def (U : Set A) :
    IsMyersTSetProperty U =
      (∀ l : List A, (∀ a ∈ l, a ∈ U) → ‖l.sum‖ = (l.map norm).sum) := by
  rfl

/-- Characterization of `Set.IsMyersTSetProperty`. -/
theorem isMyersTSetProperty_iff {U : Set A} :
    IsMyersTSetProperty U ↔ ∀ l : List A, (∀ a ∈ l, a ∈ U) → ‖l.sum‖ = (l.map norm).sum :=
  Iff.rfl

/-- A subset `U` satisfies `Set.IsMyersTSetProperty` if and only if every finite family
`a : Fin n → A` taking values in `U` satisfies `‖∑ i, a i‖ = ∑ i, ‖a i‖`. -/
theorem isMyersTSetProperty_iff_fin {U : Set A} :
    IsMyersTSetProperty U ↔
      ∀ (n : ℕ) (a : Fin n → A), (∀ i, a i ∈ U) → ‖∑ i, a i‖ = ∑ i, ‖a i‖ := by
  refine ⟨fun h n a ha ↦ ?_, fun h l hl ↦ ?_⟩
  · have hmem : ∀ x ∈ List.ofFn a, x ∈ U := by
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact ha i
    have hlist := h (List.ofFn a) hmem
    rwa [List.sum_ofFn, List.map_ofFn, Function.comp_def, List.sum_ofFn] at hlist
  · have hfin := h l.length (fun i ↦ l[i.val]) (fun i ↦ hl _ (List.getElem_mem i.isLt))
    have hsum : (∑ i : Fin l.length, l[i.val]) = l.sum := by
      rw [← List.sum_ofFn]
      exact congrArg List.sum (List.ofFn_getElem (xs := l))
    have hnorm : (∑ i : Fin l.length, ‖l[i.val]‖) = (l.map norm).sum := by
      rw [← List.sum_ofFn]
      conv_rhs => rw [← List.ofFn_getElem (xs := l), List.map_ofFn]
      rfl
    rwa [hsum, hnorm] at hfin

/-- A subset `U` of a seminormed additive commutative group `A` is a *Myers T-set* if it is
inclusion-maximal among subsets satisfying `Set.IsMyersTSetProperty`. -/
def IsMyersTSet (U : Set A) : Prop :=
  Maximal IsMyersTSetProperty U

/-- Definitional unfolding of `Set.IsMyersTSet`. -/
theorem isMyersTSet_def (U : Set A) :
    IsMyersTSet U = Maximal IsMyersTSetProperty U := by
  rfl

/-- Characterization of `Set.IsMyersTSet`. -/
theorem isMyersTSet_iff {U : Set A} :
    IsMyersTSet U ↔ Maximal IsMyersTSetProperty U :=
  Iff.rfl

/-- Every Myers T-set satisfies `Set.IsMyersTSetProperty`. -/
theorem IsMyersTSet.property {U : Set A} (hU : IsMyersTSet U) : IsMyersTSetProperty U :=
  hU.prop

/-- Any subset `V` with `Set.IsMyersTSetProperty` containing a Myers T-set `U` equals `U`. -/
theorem IsMyersTSet.eq_of_subset {U V : Set A} (hU : IsMyersTSet U) (hV : IsMyersTSetProperty V)
    (hsub : U ⊆ V) : U = V :=
  le_antisymm hsub ((isMyersTSet_iff.mp hU).2 hV hsub)

end Definitions

section ZornExtension

private lemma exists_mem_chain_forall_mem {A : Type*} {c : Set (Set A)}
    (hc_ne : c.Nonempty) (hchain : IsChain (· ⊆ ·) c) :
    ∀ l : List A, (∀ a ∈ l, a ∈ ⋃₀ c) → ∃ T ∈ c, ∀ a ∈ l, a ∈ T := by
  intro l hl
  induction l with
  | nil =>
    obtain ⟨T, hT⟩ := hc_ne
    exact ⟨T, hT, fun _ h ↦ by simp at h⟩
  | cons x xs ih =>
    obtain ⟨T₁, hT₁, hxs⟩ := ih fun a ha ↦ hl a (List.mem_cons_of_mem x ha)
    obtain ⟨T₂, hT₂, hx⟩ := hl x List.mem_cons_self
    rcases hchain.total hT₁ hT₂ with h12 | h21
    · exact ⟨T₂, hT₂, fun a ha ↦ by
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact hx
        · exact h12 (hxs a ha')⟩
    · exact ⟨T₁, hT₁, fun a ha ↦ by
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact h21 hx
        · exact hxs a ha'⟩

/-- Every set satisfying `Set.IsMyersTSetProperty` is contained in a Myers T-set. -/
theorem exists_subset_isMyersTSet {A : Type*} [SeminormedAddCommGroup A] {S : Set A}
    (hS : IsMyersTSetProperty S) : ∃ U : Set A, IsMyersTSet U ∧ S ⊆ U := by
  obtain ⟨U, hSU, hmax⟩ := zorn_subset_nonempty {T : Set A | IsMyersTSetProperty T}
    (fun c hc hchain hc_ne ↦ by
      refine ⟨⋃₀ c, ?_, fun s hs ↦ subset_sUnion_of_mem hs⟩
      change IsMyersTSetProperty (⋃₀ c)
      rw [isMyersTSetProperty_iff]
      intro l hl
      obtain ⟨T, hTc, hT⟩ := exists_mem_chain_forall_mem hc_ne hchain l hl
      exact (hc hTc) l hT)
    S hS
  exact ⟨U, hmax, hSU⟩

/-- In a real seminormed space, every singleton `{x}` satisfies `Set.IsMyersTSetProperty`. -/
theorem isMyersTSetProperty_singleton {A : Type*} [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    (x : A) : IsMyersTSetProperty ({x} : Set A) := by
  rw [isMyersTSetProperty_iff]
  intro l hl
  rw [list_sum_eq_nsmul_of_forall_eq x l hl, list_map_norm_sum_eq_of_forall_eq x l hl,
    ← Nat.cast_smul_eq_nsmul ℝ l.length x, norm_smul, Real.norm_natCast]

/-- In a real seminormed space, every element lies in at least one Myers T-set. -/
theorem exists_mem_isMyersTSet {A : Type*} [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    (x : A) : ∃ U : Set A, IsMyersTSet U ∧ x ∈ U := by
  obtain ⟨U, hU, hsub⟩ := exists_subset_isMyersTSet (isMyersTSetProperty_singleton x)
  exact ⟨U, hU, hsub rfl⟩

end ZornExtension

section ConeClosure

/-- Every Myers T-set contains `0`. -/
theorem IsMyersTSet.zero_mem {A : Type*} [SeminormedAddCommGroup A] {U : Set A}
    (hU : IsMyersTSet U) : (0 : A) ∈ U := by
  classical
  have hV : IsMyersTSetProperty (insert (0 : A) U) := by
    rw [isMyersTSetProperty_iff]
    intro l hl
    let l₀ := l.filter (fun x ↦ decide (x = 0))
    let l₁ := l.filter (fun x ↦ !decide (x = 0))
    have hl₀_eq : ∀ x ∈ l₀, x = (0 : A) := by
      intro x hx
      exact of_decide_eq_true (List.mem_filter.mp hx).2
    have hl₁_mem : ∀ x ∈ l₁, x ∈ U := by
      intro x hx
      obtain ⟨hxl, hne⟩ := List.mem_filter.mp hx
      have hx_ne : x ≠ 0 := by simpa using hne
      exact (mem_insert_iff.mp (hl x hxl)).resolve_left hx_ne
    have hsum : l.sum = l₁.sum := by
      have hsplit := list_filter_sum_add (fun x ↦ decide (x = (0 : A))) l
      have h0 : l₀.sum = 0 := by rw [list_sum_eq_nsmul_of_forall_eq 0 l₀ hl₀_eq, smul_zero]
      change l₀.sum + l₁.sum = l.sum at hsplit
      rw [h0, zero_add] at hsplit
      exact hsplit.symm
    have hnorm : (l.map norm).sum = (l₁.map norm).sum := by
      have hsplit := list_map_norm_filter_add (fun x ↦ decide (x = (0 : A))) l
      have h0 : (l₀.map norm).sum = 0 := by
        rw [list_map_norm_sum_eq_of_forall_eq 0 l₀ hl₀_eq, norm_zero, mul_zero]
      change (l₀.map norm).sum + (l₁.map norm).sum = (l.map norm).sum at hsplit
      rw [h0, zero_add] at hsplit
      exact hsplit.symm
    rw [hsum, hnorm]
    exact hU.property l₁ hl₁_mem
  rw [hU.eq_of_subset hV (subset_insert 0 U)]
  exact mem_insert 0 U

/-- Every Myers T-set is closed under addition. -/
theorem IsMyersTSet.add_mem {A : Type*} [SeminormedAddCommGroup A] {U : Set A}
    (hU : IsMyersTSet U) {a b : A} (ha : a ∈ U) (hb : b ∈ U) : a + b ∈ U := by
  classical
  have hab_norm : ‖a + b‖ = ‖a‖ + ‖b‖ := by
    have h := hU.property [a, b] (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> assumption)
    simpa using h
  have hV : IsMyersTSetProperty (insert (a + b) U) := by
    rw [isMyersTSetProperty_iff]
    intro l hl
    let f : A → List A := fun x ↦ if x = a + b then [a, b] else [x]
    have hl'_mem : ∀ x ∈ l.flatMap f, x ∈ U := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.mp hx
      dsimp only [f] at hxy
      split_ifs at hxy with hy_eq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxy
        rcases hxy with rfl | rfl <;> assumption
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxy
        subst x
        exact (mem_insert_iff.mp (hl y hy)).resolve_left hy_eq
    have hl'_sum : ∀ m : List A, (m.flatMap f).sum = m.sum := by
      intro m
      induction m with
      | nil => simp
      | cons y ys ih =>
        rw [List.flatMap_cons, List.sum_append, List.sum_cons, ih]
        congr 1
        dsimp only [f]
        split_ifs with hy
        · simp [hy]
        · simp
    have hl'_norm : ∀ m : List A, ((m.flatMap f).map norm).sum = (m.map norm).sum := by
      intro m
      induction m with
      | nil => simp
      | cons y ys ih =>
        rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]
        congr 1
        dsimp only [f]
        split_ifs with hy
        · simp [hy, hab_norm]
        · simp
    rw [← hl'_sum l, ← hl'_norm l]
    exact hU.property (l.flatMap f) hl'_mem
  rw [hU.eq_of_subset hV (subset_insert (a + b) U)]
  exact mem_insert (a + b) U

/-- Every Myers T-set is closed under finite sums. -/
theorem IsMyersTSet.sum_mem {A : Type*} [SeminormedAddCommGroup A] {U : Set A}
    (hU : IsMyersTSet U) {ι : Type*} (s : Finset ι) (f : ι → A)
    (hf : ∀ i ∈ s, f i ∈ U) : ∑ i ∈ s, f i ∈ U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hU.zero_mem
  | @insert i s his ih =>
    rw [Finset.sum_insert his]
    exact hU.add_mem (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Every Myers T-set in a real seminormed space is closed under nonnegative scalar
multiplication, without requiring completeness. -/
theorem IsMyersTSet.smul_nonneg_mem {A : Type*} [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    {U : Set A} (hU : IsMyersTSet U) {r : ℝ} (hr : 0 ≤ r) {a : A} (ha : a ∈ U) :
    r • a ∈ U := by
  classical
  have hV : IsMyersTSetProperty (insert (r • a) U) := by
    rw [isMyersTSetProperty_iff]
    intro l hl
    refine le_antisymm (norm_list_sum_le l) ?_
    let l₁ := l.filter (fun x ↦ decide (x = r • a))
    let l₂ := l.filter (fun x ↦ !decide (x = r • a))
    have hl₁_eq : ∀ x ∈ l₁, x = r • a := fun x hx ↦
      of_decide_eq_true (List.mem_filter.mp hx).2
    have hl₂_mem : ∀ x ∈ l₂, x ∈ U := fun x hx ↦ by
      obtain ⟨hxl, hne⟩ := List.mem_filter.mp hx
      have hx_ne : x ≠ r • a := by simpa using hne
      exact (mem_insert_iff.mp (hl x hxl)).resolve_left hx_ne
    let t : ℝ := (l₁.length : ℝ) * r
    obtain ⟨m, hm⟩ := exists_nat_ge t
    let l' : List A := List.replicate m a ++ l₂
    have hl'_mem : ∀ x ∈ l', x ∈ U := by
      intro x hx
      rcases List.mem_append.mp hx with hxa | hxl₂
      · rw [List.eq_of_mem_replicate hxa]
        exact ha
      · exact hl₂_mem x hxl₂
    have hl'_eq := hU.property l' hl'_mem
    have hl_sum : l.sum = t • a + l₂.sum := by
      have hsplit := list_filter_sum_add (fun x ↦ decide (x = r • a)) l
      have h1 : l₁.sum = t • a := by
        rw [list_sum_eq_nsmul_of_forall_eq (r • a) l₁ hl₁_eq,
          ← Nat.cast_smul_eq_nsmul ℝ l₁.length (r • a), smul_smul]
      change l₁.sum + l₂.sum = l.sum at hsplit
      rw [h1] at hsplit
      exact hsplit.symm
    have hl_norm : (l.map norm).sum = t * ‖a‖ + (l₂.map norm).sum := by
      have hsplit := list_map_norm_filter_add (fun x ↦ decide (x = r • a)) l
      have h1 : (l₁.map norm).sum = t * ‖a‖ := by
        rw [list_map_norm_sum_eq_of_forall_eq (r • a) l₁ hl₁_eq, norm_smul,
          Real.norm_of_nonneg hr, ← mul_assoc]
      change (l₁.map norm).sum + (l₂.map norm).sum = (l.map norm).sum at hsplit
      rw [h1] at hsplit
      exact hsplit.symm
    have hl'_sum : l'.sum = l.sum + ((m : ℝ) - t) • a := by
      rw [hl_sum, List.sum_append, List.sum_replicate, ← Nat.cast_smul_eq_nsmul ℝ m a, sub_smul]
      abel
    have hl'_norm : (l'.map norm).sum = (m : ℝ) * ‖a‖ + (l₂.map norm).sum := by
      rw [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
        nsmul_eq_mul]
    have htri : ‖l'.sum‖ ≤ ‖l.sum‖ + ((m : ℝ) - t) * ‖a‖ := by
      rw [hl'_sum]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hm)]
    rw [hl'_eq, hl'_norm] at htri
    rw [hl_norm]
    linarith
  rw [hU.eq_of_subset hV (subset_insert (r • a) U)]
  exact mem_insert (r • a) U

end ConeClosure

section MazurUlamInvariance

private lemma isMyersTSetProperty_preimage_linearIsometry
    {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (f : E₁ →ₗᵢ[ℝ] E₂) {S : Set E₂} (hS : IsMyersTSetProperty S) :
    IsMyersTSetProperty (f ⁻¹' S) := by
  rw [isMyersTSetProperty_iff]
  intro l hl
  have hmap : ∀ y ∈ l.map f, y ∈ S := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact hl x hx
  have hS_eq := hS (l.map f) hmap
  have hsum : (l.map f).sum = f l.sum := by
    simpa using (map_list_sum f.toLinearMap l).symm
  have hnorm : ((l.map f).map norm).sum = (l.map norm).sum := by
    rw [List.map_map]
    congr 1
    exact List.map_congr_left fun x _ ↦ f.norm_map x
  rw [hsum, f.norm_map, hnorm] at hS_eq
  exact hS_eq

/-- Surjective isometries fixing `0` preserve Myers T-sets, via the Mazur--Ulam theorem. -/
theorem IsMyersTSet.image_isometryEquiv {N₁ N₂ : Type*}
    [NormedAddCommGroup N₁] [NormedSpace ℝ N₁]
    [NormedAddCommGroup N₂] [NormedSpace ℝ N₂]
    (e : N₁ ≃ᵢ N₂) (he0 : e 0 = 0) {U : Set N₁} (hU : IsMyersTSet U) :
    IsMyersTSet (e '' U) := by
  let T : N₁ ≃ₗᵢ[ℝ] N₂ := e.toRealLinearIsometryEquivOfMapZero he0
  have himg_eq : e '' U = (T.symm : N₂ → N₁) ⁻¹' U := by
    ext y
    simp only [mem_image, mem_preimage]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (e.symm_apply_apply x).symm ▸ hx,
      fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
  have hprop_img : IsMyersTSetProperty (e '' U) := by
    rw [himg_eq]
    exact isMyersTSetProperty_preimage_linearIsometry T.symm.toLinearIsometry hU.property
  rw [isMyersTSet_iff]
  refine ⟨hprop_img, fun V hV hsub ↦ ?_⟩
  have hpre_prop : IsMyersTSetProperty ((T : N₁ → N₂) ⁻¹' V) :=
    isMyersTSetProperty_preimage_linearIsometry T.toLinearIsometry hV
  have hU_sub_pre : U ⊆ (T : N₁ → N₂) ⁻¹' V := by
    intro x hx
    exact hsub ⟨x, hx, rfl⟩
  have hpre_eq : U = (T : N₁ → N₂) ⁻¹' V := hU.eq_of_subset hpre_prop hU_sub_pre
  intro y hy
  have hy_pre : e.symm y ∈ (T : N₁ → N₂) ⁻¹' V := by
    simpa [T, IsometryEquiv.coe_toRealLinearIsometryEquivOfMapZero] using hy
  rw [← hpre_eq] at hy_pre
  exact ⟨e.symm y, hy_pre, e.apply_symm_apply y⟩

end MazurUlamInvariance

section RealWitnesses

/-- The nonnegative half-line `[0, ∞)` is a Myers T-set in `ℝ`. -/
theorem isMyersTSet_Ici_zero_real : IsMyersTSet (Set.Ici (0 : ℝ)) := by
  have hprop : IsMyersTSetProperty (Set.Ici (0 : ℝ)) := by
    rw [isMyersTSetProperty_iff]
    intro l hl
    have hnonneg : ∀ a ∈ l, 0 ≤ a := fun a ha ↦ hl a ha
    have hsum_nonneg : 0 ≤ l.sum := List.sum_nonneg hnonneg
    have hmap : l.map norm = l := by
      have h1 : l.map norm = l.map id :=
        List.map_congr_left fun a ha ↦ Real.norm_of_nonneg (hnonneg a ha)
      simpa using h1
    rw [Real.norm_of_nonneg hsum_nonneg, hmap]
  rw [isMyersTSet_iff]
  refine ⟨hprop, fun V hV hsub x hx ↦ ?_⟩
  by_contra hx_lt
  rw [mem_Ici, not_le] at hx_lt
  have hneg : -x ∈ V := hsub (neg_nonneg.mpr hx_lt.le)
  have h2 := hV [x, -x] fun a ha ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> assumption
  simp only [List.sum_cons, List.sum_nil, add_zero, add_neg_cancel, norm_zero,
    List.map_cons, List.map_nil, norm_neg, Real.norm_eq_abs, abs_of_neg hx_lt] at h2
  linarith

/-- The whole real line `ℝ` is not a Myers T-set. -/
theorem not_isMyersTSet_univ_real : ¬ IsMyersTSet (Set.univ : Set ℝ) := by
  intro h
  have h2 := h.property [(1 : ℝ), -1] (fun _ _ ↦ mem_univ _)
  norm_num at h2

end RealWitnesses

end Set
