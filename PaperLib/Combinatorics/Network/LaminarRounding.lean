/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import TauCeti.Data.Finset.Laminar

import TauCeti.Combinatorics.Network.Rounding

/-!
# Nash-Williams' Two-Laminar-Family Rounding Lemma

Given a finite ground set `S` and two finite laminar families `𝒜` and `ℬ` of subsets of `S`,
Nash-Williams' laminar rounding principle guarantees for every positive integer divisor `n > 0` a
subset `U ⊆ S` whose intersection size `(U ∩ W).card` lies between `⌊|W| / n⌋` and `⌈|W| / n⌉` for
every `W ∈ 𝒜 ∪ ℬ`. Although `𝒜 ∪ ℬ` need not be laminar, each normalized laminar family forms a
rooted inclusion hierarchy whose parent-child and leaf-element partitions turn the uniform
fractional assignment `1 / n` into a rational circulation on `𝒜' ⊕ ℬ'`; applying integer
circulation rounding (`TauCeti.exists_integerRounding_isCirculation`) yields the desired subset `U`.

## Main declarations

* `Finset.IsLaminar`, `Finset.isLaminar_def`, `Finset.isLaminar_iff`, `Finset.IsLaminar.mono`,
  `Finset.isLaminar_empty`, `Finset.isLaminar_singleton`, `Finset.IsLaminar.insert_superset`,
  `Finset.IsLaminar.erase`:
  laminar families of finite sets and their basic closure properties.
* `Finset.exists_subset_floor_le_card_inter_le_ceil`,
  `Finset.exists_subset_approx_div_real_of_isLaminar`,
  `Finset.exists_subset_div_le_card_inter_le_ceil_nat_of_isLaminar`:
  Nash-Williams' two-laminar-family rounding theorem in rational floor-ceiling, real floor-ceiling,
  and natural integer-division forms.
* `Finset.exists_card_inter_eq_one_two_laminar_fin_four`,
  `Finset.not_exists_subset_three_laminar_fin_three`,
  `Finset.not_exists_subset_floor_ceil_three_laminar_fin_three`:
  positive `2 × 2` grid witness on `Fin 4` (where `𝒜 ∪ ℬ` is non-laminar) and sharpness witnesses
  on `Fin 3` showing that simultaneous rounding fails for three laminar families.

## References

* Amin Bahmanian, Anna Johnsen-Yu, *Embedding Equitable Rectangles*, arXiv:2606.26335 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace Finset

/-! ### 1. Laminar Families of Finite Sets -/

section IsLaminar

variable {α : Type*}

/-- A finite family `ℱ` of finite sets is *laminar* when its distinct members are pairwise nested
or disjoint (`TauCeti.NestedOrDisjoint`). -/
def IsLaminar (ℱ : Finset (Finset α)) : Prop :=
  (ℱ : Set (Finset α)).Pairwise TauCeti.NestedOrDisjoint

/-- Definitional unfolding of `Finset.IsLaminar`. -/
theorem isLaminar_def (ℱ : Finset (Finset α)) :
    ℱ.IsLaminar = (ℱ : Set (Finset α)).Pairwise TauCeti.NestedOrDisjoint := by
  rfl

/-- Pairwise characterization of `Finset.IsLaminar`. -/
theorem isLaminar_iff {ℱ : Finset (Finset α)} :
    ℱ.IsLaminar ↔ ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → TauCeti.NestedOrDisjoint A B := by
  simp [isLaminar_def, Set.Pairwise]

/-- Any subfamily of a laminar family is laminar. -/
theorem IsLaminar.mono {ℱ 𝒢 : Finset (Finset α)} (h𝒢 : 𝒢.IsLaminar) (hsub : ℱ ⊆ 𝒢) :
    ℱ.IsLaminar :=
  Set.Pairwise.mono (coe_subset.mpr hsub) h𝒢

/-- The empty family of finite sets is laminar. -/
theorem isLaminar_empty : (∅ : Finset (Finset α)).IsLaminar := by
  simp [isLaminar_iff]

/-- Every singleton family of finite sets is laminar. -/
theorem isLaminar_singleton (S : Finset α) : ({S} : Finset (Finset α)).IsLaminar := by
  simp [isLaminar_iff]

/-- Inserting a superset `S` containing every member of a laminar family `ℱ` preserves
`Finset.IsLaminar`. -/
theorem IsLaminar.insert_superset [DecidableEq α] {ℱ : Finset (Finset α)} (hℱ : ℱ.IsLaminar)
    {S : Finset α} (hS : ∀ W ∈ ℱ, W ⊆ S) : (insert S ℱ).IsLaminar := by
  rw [isLaminar_iff]
  intro A hA B hB hAB
  rcases mem_insert.mp hA with rfl | hA'
  · rcases mem_insert.mp hB with rfl | hB'
    · exact absurd rfl hAB
    · exact TauCeti.NestedOrDisjoint.of_ge (hS B hB')
  · rcases mem_insert.mp hB with rfl | hB'
    · exact TauCeti.NestedOrDisjoint.of_le (hS A hA')
    · exact isLaminar_iff.mp hℱ A hA' B hB' hAB

/-- Erasing a set from a laminar family preserves `Finset.IsLaminar`. -/
theorem IsLaminar.erase [DecidableEq α] {ℱ : Finset (Finset α)} (hℱ : ℱ.IsLaminar)
    (X : Finset α) : (ℱ.erase X).IsLaminar :=
  hℱ.mono (erase_subset X ℱ)

end IsLaminar

/-! ### 2. Laminar Hierarchy Partition and Circulation Rounding -/

section LaminarHierarchy

variable {α : Type*} [DecidableEq α]

private lemma subset_or_subset_of_nonempty_inter {ℱ : Finset (Finset α)} (hℱ : ℱ.IsLaminar)
    {A B : Finset α} (hA : A ∈ ℱ) (hB : B ∈ ℱ) (hne : (A ∩ B).Nonempty) :
    A ⊆ B ∨ B ⊆ A := by
  by_cases hAB : A = B
  · exact Or.inl hAB.subset
  · rcases TauCeti.nestedOrDisjoint_def.mp (isLaminar_iff.mp hℱ A hA B hB hAB) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (not_disjoint_iff_nonempty_inter.mpr hne h)

private noncomputable def lamParent (ℱ : Finset (Finset α)) (W : Finset α) : Finset α :=
  if h : (ℱ.filter fun T ↦ W ⊂ T).Nonempty then
    (exists_min_image (ℱ.filter fun T ↦ W ⊂ T) card h).choose
  else W

private noncomputable def lamLeaf (ℱ : Finset (Finset α)) (x : α) : Finset α :=
  if h : (ℱ.filter fun T ↦ x ∈ T).Nonempty then
    (exists_min_image (ℱ.filter fun T ↦ x ∈ T) card h).choose
  else ∅

private lemma lamParent_spec {S : Finset α} {ℱ : Finset (Finset α)}
    (hℱ : ℱ.IsLaminar) (hS : S ∈ ℱ) (hsub : ∀ W ∈ ℱ, W ⊆ S) (hne : ∀ W ∈ ℱ, W.Nonempty)
    {W : Finset α} (hW : W ∈ ℱ) (hWS : W ≠ S) :
    lamParent ℱ W ∈ ℱ ∧ W ⊂ lamParent ℱ W ∧ ∀ T ∈ ℱ, W ⊂ T → lamParent ℱ W ⊆ T := by
  have hflt : (ℱ.filter fun T ↦ W ⊂ T).Nonempty :=
    ⟨S, mem_filter.mpr ⟨hS, ssubset_iff_subset_ne.mpr ⟨hsub W hW, hWS⟩⟩⟩
  have hdef : lamParent ℱ W = (exists_min_image (ℱ.filter fun T ↦ W ⊂ T) card hflt).choose := by
    simp [lamParent, hflt]
  obtain ⟨hmem, hmin⟩ := (exists_min_image (ℱ.filter fun T ↦ W ⊂ T) card hflt).choose_spec
  rw [← hdef, mem_filter] at hmem
  refine ⟨hmem.1, hmem.2, fun T hT hWT ↦ ?_⟩
  have hTmem : T ∈ ℱ.filter fun T ↦ W ⊂ T := mem_filter.mpr ⟨hT, hWT⟩
  have hinter : (lamParent ℱ W ∩ T).Nonempty :=
    (hne W hW).mono (subset_inter hmem.2.subset hWT.subset)
  rcases subset_or_subset_of_nonempty_inter hℱ hmem.1 hT hinter with hPT | hTP
  · exact hPT
  · exact (eq_of_subset_of_card_le hTP (hdef ▸ hmin T hTmem)).symm.subset

private lemma lamLeaf_spec {S : Finset α} {ℱ : Finset (Finset α)}
    (hℱ : ℱ.IsLaminar) (hS : S ∈ ℱ) {x : α} (hx : x ∈ S) :
    lamLeaf ℱ x ∈ ℱ ∧ x ∈ lamLeaf ℱ x ∧ ∀ T ∈ ℱ, x ∈ T → lamLeaf ℱ x ⊆ T := by
  have hflt : (ℱ.filter fun T ↦ x ∈ T).Nonempty := ⟨S, mem_filter.mpr ⟨hS, hx⟩⟩
  have hdef : lamLeaf ℱ x = (exists_min_image (ℱ.filter fun T ↦ x ∈ T) card hflt).choose := by
    simp [lamLeaf, hflt]
  obtain ⟨hmem, hmin⟩ := (exists_min_image (ℱ.filter fun T ↦ x ∈ T) card hflt).choose_spec
  rw [← hdef, mem_filter] at hmem
  refine ⟨hmem.1, hmem.2, fun T hT hxT ↦ ?_⟩
  have hTmem : T ∈ ℱ.filter fun T ↦ x ∈ T := mem_filter.mpr ⟨hT, hxT⟩
  have hinter : (lamLeaf ℱ x ∩ T).Nonempty := ⟨x, mem_inter.mpr ⟨hmem.2, hxT⟩⟩
  rcases subset_or_subset_of_nonempty_inter hℱ hmem.1 hT hinter with hLT | hTL
  · exact hLT
  · exact (eq_of_subset_of_card_le hTL (hdef ▸ hmin T hTmem)).symm.subset

private lemma lamLeaf_subset_iff {S : Finset α} {ℱ : Finset (Finset α)}
    (hℱ : ℱ.IsLaminar) (hS : S ∈ ℱ) {x : α} (hx : x ∈ S) {W : Finset α} (hW : W ∈ ℱ) :
    lamLeaf ℱ x ⊆ W ↔ x ∈ W := by
  obtain ⟨_, hxL, hLsub⟩ := lamLeaf_spec hℱ hS hx
  exact ⟨fun h ↦ h hxL, hLsub W hW⟩

private lemma card_eq_sum_lamChildren_add_lamDirect {S : Finset α} {ℱ : Finset (Finset α)}
    (hℱ : ℱ.IsLaminar) (hS : S ∈ ℱ) (hsub : ∀ W ∈ ℱ, W ⊆ S) (hne : ∀ W ∈ ℱ, W.Nonempty)
    {W : Finset α} (hW : W ∈ ℱ)
    [DecidablePred fun C : Finset α ↦ C ≠ S ∧ lamParent ℱ C = W]
    [DecidablePred fun x : α ↦ lamLeaf ℱ x = W] :
    W.card =
      (∑ C ∈ ℱ.filter (fun C ↦ C ≠ S ∧ lamParent ℱ C = W), C.card) +
        (S.filter (fun x ↦ lamLeaf ℱ x = W)).card := by
  let ch : Finset (Finset α) := ℱ.filter fun C ↦ C ≠ S ∧ lamParent ℱ C = W
  let lf : Finset α := S.filter fun x ↦ lamLeaf ℱ x = W
  have hpwd : (ch : Set (Finset α)).PairwiseDisjoint id := by
    intro C₁ hC₁ C₂ hC₂ h12
    rw [mem_coe, mem_filter] at hC₁ hC₂
    obtain ⟨_, hC₁W, hC₁sub⟩ := lamParent_spec hℱ hS hsub hne hC₁.1 hC₁.2.1
    obtain ⟨_, hC₂W, hC₂sub⟩ := lamParent_spec hℱ hS hsub hne hC₂.1 hC₂.2.1
    rw [hC₁.2.2] at hC₁W hC₁sub
    rw [hC₂.2.2] at hC₂W hC₂sub
    by_contra hnd
    rcases subset_or_subset_of_nonempty_inter hℱ hC₁.1 hC₂.1
        (not_disjoint_iff_nonempty_inter.mp hnd) with h1 | h2
    · exact not_subset_of_ssubset hC₂W (hC₁sub C₂ hC₂.1 (ssubset_iff_subset_ne.mpr ⟨h1, h12⟩))
    · exact not_subset_of_ssubset hC₁W
        (hC₂sub C₁ hC₁.1 (ssubset_iff_subset_ne.mpr ⟨h2, h12.symm⟩))
  have hdisj : Disjoint (ch.biUnion id) lf := by
    rw [disjoint_left]
    intro x hxC hxlf
    obtain ⟨C, hC, hxC⟩ := mem_biUnion.mp hxC
    rw [mem_filter] at hC hxlf
    obtain ⟨_, hCW, _⟩ := lamParent_spec hℱ hS hsub hne hC.1 hC.2.1
    rw [hC.2.2] at hCW
    have hLsub := (lamLeaf_spec hℱ hS hxlf.1).2.2 C hC.1 hxC
    rw [hxlf.2] at hLsub
    exact not_subset_of_ssubset hCW hLsub
  have hunion : ch.biUnion id ∪ lf = W := by
    ext x
    simp only [mem_union, mem_biUnion, id_eq, mem_filter, ch, lf]
    constructor
    · rintro (⟨C, ⟨hCℱ, hCS, hCP⟩, hxC⟩ | ⟨hxS, hxL⟩)
      · have hCW := (lamParent_spec hℱ hS hsub hne hCℱ hCS).2.1
        rw [hCP] at hCW
        exact hCW.subset hxC
      · rw [← hxL]
        exact (lamLeaf_spec hℱ hS hxS).2.1
    · intro hxW
      have hxS : x ∈ S := hsub W hW hxW
      by_cases hex : ∃ D ∈ ℱ, D ⊂ W ∧ x ∈ D
      · refine Or.inl ?_
        have h𝒟 : (ℱ.filter fun D ↦ D ⊂ W ∧ x ∈ D).Nonempty := by
          obtain ⟨D, hDℱ, hDW, hxD⟩ := hex
          exact ⟨D, mem_filter.mpr ⟨hDℱ, hDW, hxD⟩⟩
        obtain ⟨C, hCmem, hCmax⟩ := exists_max_image (ℱ.filter fun D ↦ D ⊂ W ∧ x ∈ D) card h𝒟
        rw [mem_filter] at hCmem
        obtain ⟨hCℱ, hCW, hxC⟩ := hCmem
        have hCS : C ≠ S := (hCW.trans_le (hsub W hW)).ne
        obtain ⟨hPℱ, hCP, hPsub⟩ := lamParent_spec hℱ hS hsub hne hCℱ hCS
        have hPW : lamParent ℱ C ⊆ W := hPsub W hW hCW
        have hPeq : lamParent ℱ C = W := by
          by_contra hnePW
          have hPss : lamParent ℱ C ⊂ W := ssubset_iff_subset_ne.mpr ⟨hPW, hnePW⟩
          have hPmem : lamParent ℱ C ∈ ℱ.filter fun D ↦ D ⊂ W ∧ x ∈ D :=
            mem_filter.mpr ⟨hPℱ, hPss, hCP.subset hxC⟩
          exact (card_lt_card hCP).not_ge (hCmax (lamParent ℱ C) hPmem)
        exact ⟨C, ⟨hCℱ, hCS, hPeq⟩, hxC⟩
      · refine Or.inr ?_
        push Not at hex
        obtain ⟨hLℱ, hxL, hLsub⟩ := lamLeaf_spec hℱ hS hxS
        have hLW : lamLeaf ℱ x ⊆ W := hLsub W hW hxW
        have hLeq : lamLeaf ℱ x = W := by
          by_contra hneLW
          exact hex (lamLeaf ℱ x) hLℱ (ssubset_iff_subset_ne.mpr ⟨hLW, hneLW⟩) hxL
        exact ⟨hxS, hLeq⟩
  calc W.card
      = (ch.biUnion id ∪ lf).card := by rw [hunion]
    _ = (ch.biUnion id).card + lf.card := card_union_of_disjoint hdisj
    _ = (∑ C ∈ ch, C.card) + lf.card := by rw [card_biUnion hpwd]; rfl

private lemma rat_div_conservation {S : Finset α} {ℱ : Finset (Finset α)}
    (hℱ : ℱ.IsLaminar) (hS : S ∈ ℱ) (hsub : ∀ W ∈ ℱ, W ⊆ S) (hne : ∀ W ∈ ℱ, W.Nonempty)
    (n : ℕ) {W : Finset α} (hW : W ∈ ℱ)
    [DecidablePred fun c : {C : Finset α // C ∈ ℱ.erase S} ↦ lamParent ℱ c.val = W]
    [DecidablePred fun x : {x : α // x ∈ S} ↦ lamLeaf ℱ x.val = W] :
    (W.card : ℚ) / n =
      (∑ c : {C : Finset α // C ∈ ℱ.erase S},
          if lamParent ℱ c.val = W then (c.val.card : ℚ) / n else 0) +
        ∑ x : {x : α // x ∈ S}, if lamLeaf ℱ x.val = W then (1 : ℚ) / n else 0 := by
  have hcard := @card_eq_sum_lamChildren_add_lamDirect _ _ _ _ hℱ hS hsub hne _ hW
    (fun _ ↦ Classical.propDecidable _) (fun _ ↦ Classical.propDecidable _)
  have hch :
      (∑ c : {C : Finset α // C ∈ ℱ.erase S},
          if lamParent ℱ c.val = W then (c.val.card : ℚ) / n else 0) =
        ∑ C ∈ @Finset.filter _ (fun C ↦ C ≠ S ∧ lamParent ℱ C = W)
          (fun _ ↦ Classical.propDecidable _) ℱ, (C.card : ℚ) / n := by
    rw [← sum_filter]
    refine sum_bij (fun c _ ↦ c.val) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ (fun _ _ ↦ rfl)
    · intro c hc
      simp only [mem_filter] at hc ⊢
      obtain ⟨hcS, hcℱ⟩ := mem_erase.mp c.property
      exact ⟨hcℱ, hcS, hc.2⟩
    · intro C hC
      simp only [mem_filter] at hC ⊢
      exact ⟨⟨C, mem_erase.mpr ⟨hC.2.1, hC.1⟩⟩, ⟨mem_univ _, hC.2.2⟩, rfl⟩
  have hlf :
      (∑ x : {x : α // x ∈ S}, if lamLeaf ℱ x.val = W then (1 : ℚ) / n else 0) =
        ((@Finset.filter _ (fun x ↦ lamLeaf ℱ x = W) (fun _ ↦ Classical.propDecidable _) S).card :
          ℚ) / n := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]
    congr 2
    refine card_bij (fun x _ ↦ x.val) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · intro x hx
      simp only [mem_filter] at hx ⊢
      exact ⟨x.property, hx.2⟩
    · intro x hx
      simp only [mem_filter] at hx ⊢
      exact ⟨⟨x, hx.1⟩, ⟨mem_univ _, hx.2⟩, rfl⟩
  rw [hch, hlf]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, ← Nat.cast_sum, ← add_mul, ← Nat.cast_add, hcard]

end LaminarHierarchy

/-! ### 3. Flat-Endpoint Network Bridge and Main Rounding Theorems -/

section EndpointNetwork

private abbrev EndpointHom {V E : Type*} (src dst : E → V) (u v : V) : Type _ :=
  {e : E // src e = u ∧ dst e = v}

private instance instFintypeEndpointHom {V E : Type*} [Fintype E] [DecidableEq V]
    (src dst : E → V) (u v : V) : Fintype (EndpointHom src dst u v) :=
  _root_.Subtype.fintype fun e ↦ src e = u ∧ dst e = v

private lemma sum_endpointHom {V E K : Type*} [Fintype E] [DecidableEq V] [AddCommMonoid K]
    (src dst : E → V) (g : TauCeti.Assignment (EndpointHom src dst) K) (u v : V) :
    (∑ a : EndpointHom src dst u v, g a) =
      ∑ e ∈ univ.filter (fun e ↦ src e = u ∧ dst e = v), g ⟨e, rfl, rfl⟩ := by
  refine sum_bij (fun a _ ↦ a.val) (fun a _ ↦ by simp [a.property.1, a.property.2])
    (fun _ _ _ _ h ↦ Subtype.ext h) ?_ ?_
  · intro e he
    rw [mem_filter] at he
    exact ⟨⟨e, he.2.1, he.2.2⟩, mem_univ _, rfl⟩
  · rintro ⟨e, rfl, rfl⟩ _; rfl

private lemma arrowSum_endpointHom {V E K : Type*} [Fintype E] [DecidableEq V] [AddCommMonoid K]
    (src dst : E → V) (g : TauCeti.Assignment (EndpointHom src dst) K) (X Y : Finset V) :
    TauCeti.arrowSum g X Y =
      ∑ e : E, if src e ∈ X ∧ dst e ∈ Y then g ⟨e, rfl, rfl⟩ else 0 := by
  rw [TauCeti.arrowSum_def]
  simp_rw [sum_endpointHom, sum_filter]
  trans (∑ v ∈ X, ∑ e : E, ∑ w ∈ Y, if src e = v ∧ dst e = w then g ⟨e, rfl, rfl⟩ else 0)
  · exact sum_congr rfl fun _ _ ↦ sum_comm
  rw [sum_comm]
  refine sum_congr rfl fun e _ ↦ ?_
  by_cases h : src e ∈ X ∧ dst e ∈ Y
  · rw [sum_eq_single (src e), sum_eq_single (dst e)]
    · simp [h]
    · intro y _ hy; simp [hy.symm]
    · intro hy; exact absurd h.2 hy
    · intro x _ hx; exact sum_eq_zero fun y _ ↦ by simp [hx.symm]
    · intro hx; exact absurd h.1 hx
  · simp only [h, ↓reduceIte]
    refine sum_eq_zero fun x hx ↦ sum_eq_zero fun y hy ↦ ?_
    split_ifs with he
    · exact absurd ⟨he.1 ▸ hx, he.2 ▸ hy⟩ h
    · rfl

private lemma excessAt_endpointHom {V E K : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [AddCommGroup K] (src dst : E → V) (g : TauCeti.Assignment (EndpointHom src dst) K) (v : V) :
    TauCeti.excessAt g v =
      (∑ e : E, if dst e = v then g ⟨e, rfl, rfl⟩ else 0) -
        ∑ e : E, if src e = v then g ⟨e, rfl, rfl⟩ else 0 := by
  rw [TauCeti.excessAt_eq_arrowSum_sub, arrowSum_endpointHom, arrowSum_endpointHom]
  congr 1 <;> refine sum_congr rfl fun e _ ↦ by simp

end EndpointNetwork

section RoundingTheorems

variable {α : Type*} [DecidableEq α]

private abbrev LamVert (𝒜' ℬ' : Finset (Finset α)) : Type _ :=
  {W : Finset α // W ∈ 𝒜'} ⊕ {W : Finset α // W ∈ ℬ'}

private abbrev LamEdge (S : Finset α) (𝒜' ℬ' : Finset (Finset α)) : Type _ :=
  {W : Finset α // W ∈ 𝒜'.erase S} ⊕ Unit ⊕
    {W : Finset α // W ∈ ℬ'.erase S} ⊕ {x : α // x ∈ S}

private noncomputable def lamSrc {S : Finset α} {𝒜' ℬ' : Finset (Finset α)}
    (hℬ'lam : ℬ'.IsLaminar) (hS𝒜' : S ∈ 𝒜') (hSℬ' : S ∈ ℬ')
    (hℬ'sub : ∀ W ∈ ℬ', W ⊆ S) (hℬ'ne : ∀ W ∈ ℬ', W.Nonempty) :
    LamEdge S 𝒜' ℬ' → LamVert 𝒜' ℬ'
  | Sum.inl c => Sum.inl ⟨c.val, (mem_erase.mp c.property).2⟩
  | Sum.inr (Sum.inl ()) => Sum.inl ⟨S, hS𝒜'⟩
  | Sum.inr (Sum.inr (Sum.inl c)) =>
      Sum.inr ⟨lamParent ℬ' c.val,
        (lamParent_spec hℬ'lam hSℬ' hℬ'sub hℬ'ne
          (mem_erase.mp c.property).2 (mem_erase.mp c.property).1).1⟩
  | Sum.inr (Sum.inr (Sum.inr x)) =>
      Sum.inr ⟨lamLeaf ℬ' x.val, (lamLeaf_spec hℬ'lam hSℬ' x.property).1⟩

private noncomputable def lamDst {S : Finset α} {𝒜' ℬ' : Finset (Finset α)}
    (h𝒜'lam : 𝒜'.IsLaminar) (hS𝒜' : S ∈ 𝒜') (hSℬ' : S ∈ ℬ')
    (h𝒜'sub : ∀ W ∈ 𝒜', W ⊆ S) (h𝒜'ne : ∀ W ∈ 𝒜', W.Nonempty) :
    LamEdge S 𝒜' ℬ' → LamVert 𝒜' ℬ'
  | Sum.inl c =>
      Sum.inl ⟨lamParent 𝒜' c.val,
        (lamParent_spec h𝒜'lam hS𝒜' h𝒜'sub h𝒜'ne
          (mem_erase.mp c.property).2 (mem_erase.mp c.property).1).1⟩
  | Sum.inr (Sum.inl ()) => Sum.inr ⟨S, hSℬ'⟩
  | Sum.inr (Sum.inr (Sum.inl c)) => Sum.inr ⟨c.val, (mem_erase.mp c.property).2⟩
  | Sum.inr (Sum.inr (Sum.inr x)) =>
      Sum.inl ⟨lamLeaf 𝒜' x.val, (lamLeaf_spec h𝒜'lam hS𝒜' x.property).1⟩

private def lamFracVal (S : Finset α) (𝒜' ℬ' : Finset (Finset α)) (n : ℕ) :
    LamEdge S 𝒜' ℬ' → ℚ
  | Sum.inl c => (c.val.card : ℚ) / n
  | Sum.inr (Sum.inl ()) => (S.card : ℚ) / n
  | Sum.inr (Sum.inr (Sum.inl c)) => (c.val.card : ℚ) / n
  | Sum.inr (Sum.inr (Sum.inr _)) => (1 : ℚ) / n

private lemma exists_intCirculation_lamEdge {S : Finset α} {𝒜' ℬ' : Finset (Finset α)}
    (h𝒜'lam : 𝒜'.IsLaminar) (hℬ'lam : ℬ'.IsLaminar)
    (hS𝒜' : S ∈ 𝒜') (hSℬ' : S ∈ ℬ')
    (h𝒜'sub : ∀ W ∈ 𝒜', W ⊆ S) (hℬ'sub : ∀ W ∈ ℬ', W ⊆ S)
    (h𝒜'ne : ∀ W ∈ 𝒜', W.Nonempty) (hℬ'ne : ∀ W ∈ ℬ', W.Nonempty) (n : ℕ) :
    let src := lamSrc hℬ'lam hS𝒜' hSℬ' hℬ'sub hℬ'ne
    let dst := lamDst h𝒜'lam hS𝒜' hSℬ' h𝒜'sub h𝒜'ne
    ∃ g : TauCeti.Assignment (EndpointHom src dst) ℤ,
      TauCeti.IsCirculation g ∧
        ∀ e : LamEdge S 𝒜' ℬ',
          ⌊lamFracVal S 𝒜' ℬ' n e⌋ ≤ g ⟨e, rfl, rfl⟩ ∧
            g ⟨e, rfl, rfl⟩ ≤ ⌈lamFracVal S 𝒜' ℬ' n e⌉ := by
  classical
  let src := lamSrc hℬ'lam hS𝒜' hSℬ' hℬ'sub hℬ'ne
  let dst := lamDst h𝒜'lam hS𝒜' hSℬ' h𝒜'sub h𝒜'ne
  let f : TauCeti.Assignment (EndpointHom src dst) ℚ := fun _ _ a ↦ lamFracVal S 𝒜' ℬ' n a.val
  have hf_circ : TauCeti.IsCirculation f := by
    rw [TauCeti.isCirculation_iff]
    rintro (⟨W, hW⟩ | ⟨W, hW⟩)
    · rw [excessAt_endpointHom]
      simp only [Fintype.sum_sum_type, Fintype.sum_unique, f, src, dst, lamSrc, lamDst,
        lamFracVal, Sum.inl.injEq, Subtype.mk.injEq, reduceCtorEq, ↓reduceIte, sum_const_zero,
        add_zero, zero_add]
      have hin := rat_div_conservation h𝒜'lam hS𝒜' h𝒜'sub h𝒜'ne n hW
      have hout :
          (∑ c : {C : Finset α // C ∈ 𝒜'.erase S},
              if c.val = W then (c.val.card : ℚ) / n else 0) +
            (if S = W then (S.card : ℚ) / n else 0) = (W.card : ℚ) / n := by
        rcases eq_or_ne W S with rfl | hWS
        · rw [ite_eq_left rfl, sum_eq_zero (fun c _ ↦ ite_eq_right (mem_erase.mp c.property).1),
            zero_add]
        · rw [ite_eq_right (Ne.symm hWS), add_zero,
            Fintype.sum_eq_single ⟨W, mem_erase.mpr ⟨hWS, hW⟩⟩
              (fun c hc ↦ ite_eq_right fun h ↦ hc (Subtype.ext h)),
            ite_eq_left rfl]
      linarith
    · rw [excessAt_endpointHom]
      simp only [Fintype.sum_sum_type, Fintype.sum_unique, f, src, dst, lamSrc, lamDst,
        lamFracVal, Sum.inr.injEq, Subtype.mk.injEq, reduceCtorEq, ↓reduceIte, sum_const_zero,
        add_zero, zero_add]
      have hout := rat_div_conservation hℬ'lam hSℬ' hℬ'sub hℬ'ne n hW
      have hin :
          (if S = W then (S.card : ℚ) / n else 0) +
            (∑ c : {C : Finset α // C ∈ ℬ'.erase S},
                if c.val = W then (c.val.card : ℚ) / n else 0) = (W.card : ℚ) / n := by
        rcases eq_or_ne W S with rfl | hWS
        · rw [ite_eq_left rfl, sum_eq_zero (fun c _ ↦ ite_eq_right (mem_erase.mp c.property).1),
            add_zero]
        · rw [ite_eq_right (Ne.symm hWS), zero_add,
            Fintype.sum_eq_single ⟨W, mem_erase.mpr ⟨hWS, hW⟩⟩
              (fun c hc ↦ ite_eq_right fun h ↦ hc (Subtype.ext h)),
            ite_eq_left rfl]
      linarith
  obtain ⟨g, hg_circ, hg_lu⟩ := TauCeti.exists_integerRounding_isCirculation f hf_circ
  exact ⟨g, hg_circ, fun e ↦ hg_lu ⟨e, rfl, rfl⟩⟩

/-- **Nash-Williams' two-laminar-family rounding theorem (rational floor-ceiling form).**
For any finite ground set `S`, laminar families `𝒜` and `ℬ` of subsets of `S`, and positive
divisor `n > 0`, there exists a subset `U ⊆ S` such that `(U ∩ W).card` lies between
`⌊(W.card : ℚ) / n⌋` and `⌈(W.card : ℚ) / n⌉` for every `W ∈ 𝒜 ∪ ℬ`. -/
theorem exists_subset_floor_le_card_inter_le_ceil
    {S : Finset α} {𝒜 ℬ : Finset (Finset α)}
    (h𝒜 : 𝒜.IsLaminar) (hℬ : ℬ.IsLaminar)
    (h𝒜S : ∀ W ∈ 𝒜, W ⊆ S) (hℬS : ∀ W ∈ ℬ, W ⊆ S)
    {n : ℕ} (hn : 0 < n) :
    ∃ U ⊆ S, ∀ W ∈ 𝒜 ∪ ℬ,
      ⌊(W.card : ℚ) / n⌋ ≤ ((U ∩ W).card : ℤ) ∧
        ((U ∩ W).card : ℤ) ≤ ⌈(W.card : ℚ) / n⌉ := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · refine ⟨∅, Subset.rfl, fun W hW ↦ ?_⟩
    have hW0 : W = ∅ := subset_empty.mp <|
      (mem_union.mp hW).elim (h𝒜S W) (hℬS W)
    subst hW0
    simp
  · let 𝒜' : Finset (Finset α) := insert S (𝒜.erase ∅)
    let ℬ' : Finset (Finset α) := insert S (ℬ.erase ∅)
    have h𝒜'lam : 𝒜'.IsLaminar :=
      (h𝒜.erase ∅).insert_superset fun W hW ↦ h𝒜S W (erase_subset _ _ hW)
    have hℬ'lam : ℬ'.IsLaminar :=
      (hℬ.erase ∅).insert_superset fun W hW ↦ hℬS W (erase_subset _ _ hW)
    have hS𝒜' : S ∈ 𝒜' := mem_insert_self S _
    have hSℬ' : S ∈ ℬ' := mem_insert_self S _
    have h𝒜'sub : ∀ W ∈ 𝒜', W ⊆ S := fun W hW ↦
      (mem_insert.mp hW).elim (fun h ↦ h.subset) fun h ↦ h𝒜S W (erase_subset _ _ h)
    have hℬ'sub : ∀ W ∈ ℬ', W ⊆ S := fun W hW ↦
      (mem_insert.mp hW).elim (fun h ↦ h.subset) fun h ↦ hℬS W (erase_subset _ _ h)
    have h𝒜'ne : ∀ W ∈ 𝒜', W.Nonempty := fun W hW ↦
      (mem_insert.mp hW).elim (fun h ↦ h ▸ hSne) fun h ↦
        ne_empty_iff_nonempty.mp (mem_erase.mp h).1
    have hℬ'ne : ∀ W ∈ ℬ', W.Nonempty := fun W hW ↦
      (mem_insert.mp hW).elim (fun h ↦ h ▸ hSne) fun h ↦
        ne_empty_iff_nonempty.mp (mem_erase.mp h).1
    let src := lamSrc hℬ'lam hS𝒜' hSℬ' hℬ'sub hℬ'ne
    let dst := lamDst h𝒜'lam hS𝒜' hSℬ' h𝒜'sub h𝒜'ne
    obtain ⟨g, hg_circ, hg_bounds⟩ :=
      exists_intCirculation_lamEdge h𝒜'lam hℬ'lam hS𝒜' hSℬ' h𝒜'sub hℬ'sub h𝒜'ne hℬ'ne n
    let gVal : LamEdge S 𝒜' ℬ' → ℤ := fun e ↦ g ⟨e, rfl, rfl⟩
    let elem : {x : α // x ∈ S} → LamEdge S 𝒜' ℬ' := fun x ↦ Sum.inr (Sum.inr (Sum.inr x))
    have helem01 : ∀ x : {x : α // x ∈ S}, gVal (elem x) = 0 ∨ gVal (elem x) = 1 := fun x ↦ by
      obtain ⟨hlo, hhi⟩ := hg_bounds (elem x)
      have h0 : (0 : ℤ) ≤ ⌊(1 : ℚ) / n⌋ := Int.floor_nonneg.mpr (by positivity)
      have h1 : ⌈(1 : ℚ) / n⌉ ≤ (1 : ℤ) :=
        Int.ceil_le.mpr (div_le_one_of_le₀ (by exact_mod_cast hn) (Nat.cast_nonneg n))
      change ⌊(1 : ℚ) / n⌋ ≤ gVal (elem x) at hlo
      change gVal (elem x) ≤ ⌈(1 : ℚ) / n⌉ at hhi
      omega
    let U : Finset α := (S.attach.filter fun x ↦ gVal (elem x) = 1).image Subtype.val
    have hUS : U ⊆ S := fun _ hy ↦ let ⟨x, _, hx⟩ := mem_image.mp hy; hx ▸ x.property
    have hsum_elem : ∀ W : Finset α,
        (∑ x : {x : α // x ∈ S}, if x.val ∈ W then gVal (elem x) else 0) =
          ((U ∩ W).card : ℤ) := fun W ↦ by
      have hite : ∀ x : {x : α // x ∈ S}, (if x.val ∈ W then gVal (elem x) else 0) =
          if gVal (elem x) = 1 ∧ x.val ∈ W then (1 : ℤ) else 0 := fun x ↦ by
        rcases helem01 x with h | h <;> by_cases hxW : x.val ∈ W <;> simp [h, hxW]
      simp_rw [hite, ← sum_filter, sum_const, nsmul_one]
      refine congrArg Nat.cast (card_bij (fun x _ ↦ x.val) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_)
      · intro x hx; rw [mem_filter] at hx
        exact mem_inter.mpr ⟨mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_attach _ _, hx.2.1⟩, rfl⟩,
          hx.2.2⟩
      · intro y hy; obtain ⟨hyU, hyW⟩ := mem_inter.mp hy
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hyU; rw [mem_filter] at hx
        exact ⟨x, mem_filter.mpr ⟨mem_univ _, hx.2, hyW⟩, rfl⟩
    have hboundA : ∀ W ∈ 𝒜',
        ⌊(W.card : ℚ) / n⌋ ≤ ((U ∩ W).card : ℤ) ∧
          ((U ∩ W).card : ℤ) ≤ ⌈(W.card : ℚ) / n⌉ := by
      intro W hW
      let cutA : Finset (LamVert 𝒜' ℬ') := univ.filter fun
        | Sum.inl t => t.val ⊆ W
        | Sum.inr _ => False
      have hbal := hg_circ.arrowSum_compl_eq cutA
      rw [arrowSum_endpointHom, arrowSum_endpointHom] at hbal
      change (∑ e : LamEdge S 𝒜' ℬ', if src e ∈ cutAᶜ ∧ dst e ∈ cutA then gVal e else 0) =
        ∑ e : LamEdge S 𝒜' ℬ', if src e ∈ cutA ∧ dst e ∈ cutAᶜ then gVal e else 0 at hbal
      have hlhs :
          (∑ e : LamEdge S 𝒜' ℬ', if src e ∈ cutAᶜ ∧ dst e ∈ cutA then gVal e else 0) =
            ((U ∩ W).card : ℤ) := by
        simp only [Fintype.sum_sum_type, cutA, mem_compl, mem_filter, mem_univ, not_false_eq_true,
          true_and, and_false, ↓reduceIte, sum_const_zero, zero_add, src, dst, lamSrc, lamDst]
        rw [← zero_add ((U ∩ W).card : ℤ), ← hsum_elem W]
        refine congrArg₂ (· + ·) (sum_eq_zero fun c _ ↦ ite_eq_right fun ⟨hnsub, hpsub⟩ ↦
          hnsub <| (lamParent_spec h𝒜'lam hS𝒜' h𝒜'sub h𝒜'ne
            (mem_erase.mp c.property).2 (mem_erase.mp c.property).1).2.1.subset.trans hpsub) ?_
        refine sum_congr rfl fun x _ ↦ ?_
        simp only [lamLeaf_subset_iff h𝒜'lam hS𝒜' x.property hW, elem]
      rw [hlhs] at hbal
      by_cases hWS : W = S
      · subst W
        have hrhs :
            (∑ e : LamEdge S 𝒜' ℬ', if src e ∈ cutA ∧ dst e ∈ cutAᶜ then gVal e else 0) =
              gVal (Sum.inr (Sum.inl ())) := by
          simp only [Fintype.sum_sum_type, Fintype.sum_unique, cutA, mem_compl, mem_filter,
            mem_univ, not_false_eq_true, Subset.rfl, true_and, and_true, false_and, ↓reduceIte,
            sum_const_zero, add_zero, src, dst, lamSrc, lamDst]
          exact add_eq_right.mpr <| sum_eq_zero fun c _ ↦ ite_eq_right fun ⟨_, hn⟩ ↦ hn <|
            h𝒜'sub _ (lamParent_spec h𝒜'lam hS𝒜' h𝒜'sub h𝒜'ne
              (mem_erase.mp c.property).2 (mem_erase.mp c.property).1).1
        rw [hbal, hrhs]
        exact hg_bounds (Sum.inr (Sum.inl ()))
      · have hrhs :
            (∑ e : LamEdge S 𝒜' ℬ', if src e ∈ cutA ∧ dst e ∈ cutAᶜ then gVal e else 0) =
              gVal (Sum.inl ⟨W, mem_erase.mpr ⟨hWS, hW⟩⟩) := by
          simp only [Fintype.sum_sum_type, Fintype.sum_unique, cutA, mem_compl, mem_filter,
            mem_univ, not_false_eq_true, true_and, and_true, false_and, ↓reduceIte,
            sum_const_zero, add_zero, src, dst, lamSrc, lamDst]
          rw [ite_eq_right (fun hSW ↦ hWS (Subset.antisymm (h𝒜'sub W hW) hSW)), add_zero,
            Fintype.sum_eq_single ⟨W, mem_erase.mpr ⟨hWS, hW⟩⟩]
          · exact ite_eq_left ⟨Subset.rfl, not_subset_of_ssubset
              (lamParent_spec h𝒜'lam hS𝒜' h𝒜'sub h𝒜'ne hW hWS).2.1⟩
          · intro c hc
            refine ite_eq_right fun ⟨hcW, hnP⟩ ↦ hnP ?_
            have hneCW : c.val ≠ W := fun h ↦ hc (Subtype.ext h)
            exact (lamParent_spec h𝒜'lam hS𝒜' h𝒜'sub h𝒜'ne
              (mem_erase.mp c.property).2 (mem_erase.mp c.property).1).2.2 W hW
              (ssubset_iff_subset_ne.mpr ⟨hcW, hneCW⟩)
        rw [hbal, hrhs]
        exact hg_bounds (Sum.inl ⟨W, mem_erase.mpr ⟨hWS, hW⟩⟩)
    have hboundB : ∀ W ∈ ℬ',
        ⌊(W.card : ℚ) / n⌋ ≤ ((U ∩ W).card : ℤ) ∧
          ((U ∩ W).card : ℤ) ≤ ⌈(W.card : ℚ) / n⌉ := by
      intro W hW
      let cutB : Finset (LamVert 𝒜' ℬ') := univ.filter fun
        | Sum.inl _ => False
        | Sum.inr t => t.val ⊆ W
      have hbal := hg_circ.arrowSum_compl_eq cutB
      rw [arrowSum_endpointHom, arrowSum_endpointHom] at hbal
      change (∑ e : LamEdge S 𝒜' ℬ', if src e ∈ cutBᶜ ∧ dst e ∈ cutB then gVal e else 0) =
        ∑ e : LamEdge S 𝒜' ℬ', if src e ∈ cutB ∧ dst e ∈ cutBᶜ then gVal e else 0 at hbal
      have hrhs :
          (∑ e : LamEdge S 𝒜' ℬ', if src e ∈ cutB ∧ dst e ∈ cutBᶜ then gVal e else 0) =
            ((U ∩ W).card : ℤ) := by
        simp only [Fintype.sum_sum_type, cutB, mem_compl, mem_filter, mem_univ, not_false_eq_true,
          true_and, and_true, false_and, ↓reduceIte, sum_const_zero, zero_add, src, dst,
          lamSrc, lamDst]
        rw [← zero_add ((U ∩ W).card : ℤ), ← hsum_elem W]
        refine congrArg₂ (· + ·) (sum_eq_zero fun c _ ↦ ite_eq_right fun ⟨hpsub, hnsub⟩ ↦
          hnsub <| (lamParent_spec hℬ'lam hSℬ' hℬ'sub hℬ'ne
            (mem_erase.mp c.property).2 (mem_erase.mp c.property).1).2.1.subset.trans hpsub) ?_
        refine sum_congr rfl fun x _ ↦ ?_
        simp only [lamLeaf_subset_iff hℬ'lam hSℬ' x.property hW, elem]
      rw [hrhs] at hbal
      by_cases hWS : W = S
      · subst W
        have hlhs :
            (∑ e : LamEdge S 𝒜' ℬ', if src e ∈ cutBᶜ ∧ dst e ∈ cutB then gVal e else 0) =
              gVal (Sum.inr (Sum.inl ())) := by
          simp only [Fintype.sum_sum_type, Fintype.sum_unique, cutB, mem_compl, mem_filter,
            mem_univ, not_false_eq_true, Subset.rfl, true_and, and_false, ↓reduceIte,
            sum_const_zero, add_zero, zero_add, src, dst, lamSrc, lamDst]
          exact add_eq_left.mpr <| sum_eq_zero fun c _ ↦ ite_eq_right fun ⟨hn, _⟩ ↦ hn <|
            hℬ'sub _ (lamParent_spec hℬ'lam hSℬ' hℬ'sub hℬ'ne
              (mem_erase.mp c.property).2 (mem_erase.mp c.property).1).1
        rw [← hbal, hlhs]
        exact hg_bounds (Sum.inr (Sum.inl ()))
      · have hlhs :
            (∑ e : LamEdge S 𝒜' ℬ', if src e ∈ cutBᶜ ∧ dst e ∈ cutB then gVal e else 0) =
              gVal (Sum.inr (Sum.inr (Sum.inl ⟨W, mem_erase.mpr ⟨hWS, hW⟩⟩))) := by
          simp only [Fintype.sum_sum_type, Fintype.sum_unique, cutB, mem_compl, mem_filter,
            mem_univ, not_false_eq_true, true_and, and_false, ↓reduceIte, sum_const_zero,
            add_zero, zero_add, src, dst, lamSrc, lamDst]
          rw [ite_eq_right (fun hSW ↦ hWS (Subset.antisymm (hℬ'sub W hW) hSW)), zero_add,
            Fintype.sum_eq_single ⟨W, mem_erase.mpr ⟨hWS, hW⟩⟩]
          · exact ite_eq_left ⟨not_subset_of_ssubset
              (lamParent_spec hℬ'lam hSℬ' hℬ'sub hℬ'ne hW hWS).2.1, Subset.rfl⟩
          · intro c hc
            refine ite_eq_right fun ⟨hnP, hcW⟩ ↦ hnP ?_
            have hneCW : c.val ≠ W := fun h ↦ hc (Subtype.ext h)
            exact (lamParent_spec hℬ'lam hSℬ' hℬ'sub hℬ'ne
              (mem_erase.mp c.property).2 (mem_erase.mp c.property).1).2.2 W hW
              (ssubset_iff_subset_ne.mpr ⟨hcW, hneCW⟩)
        rw [← hbal, hlhs]
        exact hg_bounds (Sum.inr (Sum.inr (Sum.inl ⟨W, mem_erase.mpr ⟨hWS, hW⟩⟩)))
    refine ⟨U, hUS, fun W hW ↦ ?_⟩
    by_cases hW0 : W = ∅
    · subst hW0; simp
    · rcases mem_union.mp hW with hWA | hWB
      · exact hboundA W (mem_insert_of_mem (mem_erase.mpr ⟨hW0, hWA⟩))
      · exact hboundB W (mem_insert_of_mem (mem_erase.mpr ⟨hW0, hWB⟩))

/-- **Nash-Williams' two-laminar-family rounding theorem (real floor-ceiling form).**
For any finite ground set `S`, laminar families `𝒜` and `ℬ` of subsets of `S`, and positive
divisor `n > 0`, there exists `U ⊆ S` such that `((U ∩ W).card : ℝ)` lies between
`(⌊(W.card : ℝ) / n⌋ : ℝ)` and `(⌈(W.card : ℝ) / n⌉ : ℝ)` for every `W ∈ 𝒜 ∪ ℬ`. -/
theorem exists_subset_approx_div_real_of_isLaminar
    {S : Finset α} {𝒜 ℬ : Finset (Finset α)}
    (h𝒜 : 𝒜.IsLaminar) (hℬ : ℬ.IsLaminar)
    (h𝒜S : ∀ W ∈ 𝒜, W ⊆ S) (hℬS : ∀ W ∈ ℬ, W ⊆ S)
    {n : ℕ} (hn : 0 < n) :
    ∃ U ⊆ S, ∀ W ∈ 𝒜 ∪ ℬ,
      (⌊(W.card : ℝ) / n⌋ : ℝ) ≤ ((U ∩ W).card : ℝ) ∧
        ((U ∩ W).card : ℝ) ≤ (⌈(W.card : ℝ) / n⌉ : ℝ) := by
  obtain ⟨U, hUS, hUW⟩ := exists_subset_floor_le_card_inter_le_ceil h𝒜 hℬ h𝒜S hℬS hn
  refine ⟨U, hUS, fun W hW ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hUW W hW
  have hlt1 : (W.card : ℚ) / n < (((U ∩ W).card : ℤ) : ℚ) + 1 := Int.floor_le_iff.mp hlo
  have hlt2 : (((U ∩ W).card : ℤ) : ℚ) - 1 < (W.card : ℚ) / n := Int.le_ceil_iff.mp hhi
  have hR1 : (W.card : ℝ) / n < (((U ∩ W).card : ℤ) : ℝ) + 1 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hlt1
    push_cast at h
    exact h
  have hR2 : (((U ∩ W).card : ℤ) : ℝ) - 1 < (W.card : ℝ) / n := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hlt2
    push_cast at h
    exact h
  have hZ1 : ⌊(W.card : ℝ) / n⌋ ≤ ((U ∩ W).card : ℤ) := Int.floor_le_iff.mpr hR1
  have hZ2 : ((U ∩ W).card : ℤ) ≤ ⌈(W.card : ℝ) / n⌉ := Int.le_ceil_iff.mpr hR2
  exact ⟨by exact_mod_cast hZ1, by exact_mod_cast hZ2⟩

/-- **Nash-Williams' two-laminar-family rounding theorem (natural integer-division form).**
For any finite ground set `S`, laminar families `𝒜` and `ℬ` of subsets of `S`, and positive
divisor `n > 0`, there exists `U ⊆ S` such that `W.card / n ≤ (U ∩ W).card` and
`(U ∩ W).card ≤ (W.card + n - 1) / n` for every `W ∈ 𝒜 ∪ ℬ`. -/
theorem exists_subset_div_le_card_inter_le_ceil_nat_of_isLaminar
    {S : Finset α} {𝒜 ℬ : Finset (Finset α)}
    (h𝒜 : 𝒜.IsLaminar) (hℬ : ℬ.IsLaminar)
    (h𝒜S : ∀ W ∈ 𝒜, W ⊆ S) (hℬS : ∀ W ∈ ℬ, W ⊆ S)
    {n : ℕ} (hn : 0 < n) :
    ∃ U ⊆ S, ∀ W ∈ 𝒜 ∪ ℬ,
      W.card / n ≤ (U ∩ W).card ∧ (U ∩ W).card ≤ (W.card + n - 1) / n := by
  obtain ⟨U, hUS, hUW⟩ := exists_subset_floor_le_card_inter_le_ceil h𝒜 hℬ h𝒜S hℬS hn
  refine ⟨U, hUS, fun W hW ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hUW W hW
  have hposQ : (0 : ℚ) < n := by exact_mod_cast hn
  have hlt1 : (W.card : ℚ) < ((U ∩ W).card + 1 : ℚ) * n := by
    have h := (div_lt_iff₀ hposQ).mp (Int.floor_le_iff.mp hlo)
    push_cast at h ⊢
    exact h
  have hnat1 : W.card < ((U ∩ W).card + 1) * n := by exact_mod_cast hlt1
  have hdiv_lo : W.card / n ≤ (U ∩ W).card :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hn).mpr hnat1)
  have hlt2 : (((U ∩ W).card : ℤ) - 1 : ℚ) * n < W.card :=
    (lt_div_iff₀ hposQ).mp (Int.le_ceil_iff.mp hhi)
  have hint2 : ((U ∩ W).card : ℤ) * n - n < W.card := by
    have h : (((U ∩ W).card : ℤ) - 1) * n < W.card := by exact_mod_cast hlt2
    linarith
  have hdiv_hi : (U ∩ W).card ≤ (W.card + n - 1) / n := by
    by_cases hu0 : (U ∩ W).card = 0
    · rw [hu0]; exact Nat.zero_le _
    · have hmulZ : (((U ∩ W).card * n : ℕ) : ℤ) ≤ ((W.card + n - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ W.card + n), Nat.cast_add, Nat.cast_one]
        linarith
      have hmul : (U ∩ W).card * n ≤ W.card + n - 1 := Int.ofNat_le.mp hmulZ
      calc (U ∩ W).card = ((U ∩ W).card * n) / n := (Nat.mul_div_cancel _ hn).symm
        _ ≤ (W.card + n - 1) / n := Nat.div_le_div_right hmul
  exact ⟨hdiv_lo, hdiv_hi⟩

end RoundingTheorems

/-! ### 4. Concrete Positive and Sharpness Witnesses -/

section Witnesses

/-- Positive benchmark witness on `Fin 4` (`2 × 2` row and column partitions): the two disjoint
pairings `𝒜 = {{0, 1}, {2, 3}}` and `ℬ = {{0, 2}, {1, 3}}` are individually laminar while their
union `𝒜 ∪ ℬ` is not laminar, and for `n = 2` they admit a subset `U ⊆ Finset.univ` meeting all
four pairs in exactly one element. -/
theorem exists_card_inter_eq_one_two_laminar_fin_four :
    let 𝒜 : Finset (Finset (Fin 4)) := {{0, 1}, {2, 3}}
    let ℬ : Finset (Finset (Fin 4)) := {{0, 2}, {1, 3}}
    𝒜.IsLaminar ∧ ℬ.IsLaminar ∧ ¬(𝒜 ∪ ℬ).IsLaminar ∧
      ∃ U ⊆ (univ : Finset (Fin 4)), ∀ W ∈ 𝒜 ∪ ℬ, (U ∩ W).card = 1 := by
  dsimp only
  let 𝒜 : Finset (Finset (Fin 4)) := {{0, 1}, {2, 3}}
  let ℬ : Finset (Finset (Fin 4)) := {{0, 2}, {1, 3}}
  have h𝒜 : 𝒜.IsLaminar := by
    rw [isLaminar_iff]
    intro A hA B hB hAB
    simp only [𝒜, mem_insert, mem_singleton] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact absurd rfl hAB
    · exact TauCeti.NestedOrDisjoint.of_disjoint (by decide)
    · exact TauCeti.NestedOrDisjoint.of_disjoint (by decide)
    · exact absurd rfl hAB
  have hℬ : ℬ.IsLaminar := by
    rw [isLaminar_iff]
    intro A hA B hB hAB
    simp only [ℬ, mem_insert, mem_singleton] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact absurd rfl hAB
    · exact TauCeti.NestedOrDisjoint.of_disjoint (by decide)
    · exact TauCeti.NestedOrDisjoint.of_disjoint (by decide)
    · exact absurd rfl hAB
  have hnot : ¬(𝒜 ∪ ℬ).IsLaminar := by
    rw [isLaminar_iff]
    intro hall
    have hnd := hall {0, 1} (by decide) {0, 2} (by decide) (by decide)
    rw [TauCeti.nestedOrDisjoint_def] at hnd
    revert hnd; decide
  obtain ⟨U, hUS, hUW⟩ := exists_subset_div_le_card_inter_le_ceil_nat_of_isLaminar
    h𝒜 hℬ (fun W _ ↦ subset_univ W) (fun W _ ↦ subset_univ W) (by omega : 0 < 2)
  refine ⟨h𝒜, hℬ, hnot, U, hUS, fun W hW ↦ ?_⟩
  have hcard : W.card = 2 := by
    simp only [mem_union, mem_insert, mem_singleton] at hW
    rcases hW with (rfl | rfl) | (rfl | rfl) <;> decide
  obtain ⟨hlo, hhi⟩ := hUW W hW
  rw [hcard] at hlo hhi
  omega

/-- Sharpness of the two-family hypothesis on `Fin 3` (`n = 2`): the three singleton laminar
families `{{0, 1}}`, `{{0, 2}}`, and `{{1, 2}}` admit no subset `U ⊆ Finset.univ` satisfying
`1 ≤ (U ∩ W).card ∧ (U ∩ W).card ≤ 1` across all three families simultaneously. -/
theorem not_exists_subset_three_laminar_fin_three :
    let 𝒜 : Finset (Finset (Fin 3)) := {{0, 1}}
    let ℬ : Finset (Finset (Fin 3)) := {{0, 2}}
    let 𝒞 : Finset (Finset (Fin 3)) := {{1, 2}}
    𝒜.IsLaminar ∧ ℬ.IsLaminar ∧ 𝒞.IsLaminar ∧
      ¬∃ U ⊆ (univ : Finset (Fin 3)),
        ∀ W ∈ 𝒜 ∪ ℬ ∪ 𝒞, 1 ≤ (U ∩ W).card ∧ (U ∩ W).card ≤ 1 := by
  dsimp only
  refine ⟨isLaminar_singleton _, isLaminar_singleton _, isLaminar_singleton _, ?_⟩
  decide

/-- Rational floor-ceiling sharpness witness on `Fin 3` (`n = 2`): the three singleton laminar
families `{{0, 1}}`, `{{0, 2}}`, and `{{1, 2}}` admit no subset `U ⊆ Finset.univ` satisfying
`⌊(W.card : ℚ) / 2⌋ ≤ ((U ∩ W).card : ℤ) ∧ ((U ∩ W).card : ℤ) ≤ ⌈(W.card : ℚ) / 2⌉` for all
`W ∈ 𝒜 ∪ ℬ ∪ 𝒞`. -/
theorem not_exists_subset_floor_ceil_three_laminar_fin_three :
    let 𝒜 : Finset (Finset (Fin 3)) := {{0, 1}}
    let ℬ : Finset (Finset (Fin 3)) := {{0, 2}}
    let 𝒞 : Finset (Finset (Fin 3)) := {{1, 2}}
    ¬∃ U ⊆ (univ : Finset (Fin 3)),
      ∀ W ∈ 𝒜 ∪ ℬ ∪ 𝒞,
        ⌊(W.card : ℚ) / 2⌋ ≤ ((U ∩ W).card : ℤ) ∧
          ((U ∩ W).card : ℤ) ≤ ⌈(W.card : ℚ) / 2⌉ := by
  dsimp only
  rintro ⟨U, hUS, hUW⟩
  refine not_exists_subset_three_laminar_fin_three.2.2.2 ⟨U, hUS, fun W hW ↦ ?_⟩
  have hcard : W.card = 2 := by
    simp only [mem_union, mem_singleton] at hW
    rcases hW with (rfl | rfl) | rfl <;> decide
  obtain ⟨hlo, hhi⟩ := hUW W hW
  have hdiv : ((2 : ℕ) : ℚ) / 2 = 1 := by norm_num
  rw [hcard, hdiv, Int.floor_one] at hlo
  rw [hcard, hdiv, Int.ceil_one] at hhi
  omega

end Witnesses

end Finset
