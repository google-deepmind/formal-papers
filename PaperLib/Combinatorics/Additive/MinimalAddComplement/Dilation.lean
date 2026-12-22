/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Additive.MinimalAddComplement.Defs

import Mathlib.Order.Zorn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.Additive.MinimalAddComplement.Symmetry

/-!
# Nathanson's Finite-Target Theorem and Integer Dilation for Minimal Additive Complements

This module proves Nathanson's finite-target minimal complement theorem via Zorn's lemma, develops
integer block dilation `PaperLib.MinimalAddComplement.dilateAddComplement` and its exact
preservation and reflection of exact and minimal additive complements, and records periodic and
non-minimal benchmarks on `ℤ`, unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.MinimalAddComplement.dilateAddComplement`: integer block dilation
  `⋃_{r < d} (d C + {r})` of a subset `C : Set ℤ` by a natural number `d : ℕ`.

## Main results

* `PaperLib.MinimalAddComplement.IsAddComplement.exists_minimalAddComplement_subset_of_finite_right`
  (Nathanson's minimal complement theorem: in any additive group `G`, every additive complement `C`
  to a finite set `W` contains a minimal additive complement `C₀ ⊆ C` to `W`).
* `PaperLib.MinimalAddComplement.dilateAddComplement_def`,
  `PaperLib.MinimalAddComplement.mem_dilateAddComplement_iff`,
  `PaperLib.MinimalAddComplement.dilateAddComplement_eq_biUnion`,
  `PaperLib.MinimalAddComplement.dilateAddComplement_zero`,
  `PaperLib.MinimalAddComplement.dilateAddComplement_one`,
  `PaperLib.MinimalAddComplement.dilateAddComplement_empty`,
  `PaperLib.MinimalAddComplement.dilateAddComplement_mono`,
  `PaperLib.MinimalAddComplement.mem_dilateAddComplement_iff_ediv_mem`,
  `PaperLib.MinimalAddComplement.dilateAddComplement_subset_iff`,
  `PaperLib.MinimalAddComplement.dilateAddComplement_ssubset_iff`: Euclidean-quotient and order
  properties of `PaperLib.MinimalAddComplement.dilateAddComplement`.
* `PaperLib.MinimalAddComplement.isAddComplement_dilateAddComplement`,
  `PaperLib.MinimalAddComplement.isAddComplement_dilateAddComplement_iff`,
  `PaperLib.MinimalAddComplement.isMinimalAddComplement_dilateAddComplement`,
  `PaperLib.MinimalAddComplement.isMinimalAddComplement_dilateAddComplement_iff`,
  `PaperLib.MinimalAddComplement.isAddComplement_dilateAddComplement_image_natCast_iff`,
  `PaperLib.MinimalAddComplement.isMinimalAddComplement_dilateAddComplement_image_natCast_iff`,
  `PaperLib.MinimalAddComplement.exists_isMinimalAddComplement_image_mul`: exact equivalence of
  complementation and minimality under integer dilation `(C_d, d W)` for `1 ≤ d`.
* `PaperLib.MinimalAddComplement.isMinimalAddComplement_range_mul_Ico`,
  `PaperLib.MinimalAddComplement.isMinimalAddComplement_Ico_range_mul`,
  `PaperLib.MinimalAddComplement.not_isMinimalAddComplement_univ`,
  `PaperLib.MinimalAddComplement.not_isMinimalAddComplement_univ_pair`: periodic minimal complement
  witnesses (`d ℤ` and `[0, d)`) and non-minimality of `Set.univ` for nontrivial sets.

## References

* Melvyn B. Nathanson, *Problems in Additive Number Theory, IV: Nets in Groups and Shortest Length
  $g$-Adic Representations*, Int. J. Number Theory **7** (2011), no. 8, 1999–2017,
  doi:10.1142/s1793042111004940.
* Yong-Gao Chen and Quan-Hui Yang, *On a Problem of Nathanson Related to Minimal Additive
  Complements*, SIAM J. Discrete Math. **26** (2012), no. 4, 1532–1536,
  doi:10.1137/12087339x.
* Sándor Z. Kiss, Csaba Sándor, and Quan-Hui Yang, *On minimal additive complements of integers*,
  J. Combin. Theory Ser. A **162** (2018), 344–353, doi:10.1016/j.jcta.2018.11.011.
* Melvyn B. Nathanson, *Additive Number Theory: Inverse Problems and the Geometry of Sumsets*,
  Springer, 1996, doi:10.1007/978-1-4757-3845-2.
* Terence Tao and Van H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006,
  doi:10.1017/cbo9780511755149.
* Min Tang, Wenjing He, *On a problem of minimal additive complements for not eventually
  periodic $S$-difference sets*, arXiv:2607.27059 (2026) (source licensed under CC BY 4.0).

## Tags

additive combinatorics, minimal additive complement, Nathanson theorem, integer dilation
-/

public section

open scoped Pointwise

namespace PaperLib.MinimalAddComplement

/-! ### 1. Nathanson's finite-target minimal complement theorem -/

section AddGroup

variable {G : Type*} [AddGroup G]

private lemma exists_mem_forall_subset_of_isChain {α : Type*}
    {s : Finset (Set α)} (hs : s.Nonempty) (hc : IsChain (· ⊆ ·) (s : Set (Set α))) :
    ∃ A₀ ∈ s, ∀ A ∈ s, A₀ ⊆ A := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton A =>
    exact ⟨A, Finset.mem_singleton_self A, fun B hB ↦ by rw [Finset.mem_singleton.mp hB]⟩
  | cons B t _ _ ih =>
    have hct : IsChain (· ⊆ ·) (t : Set (Set α)) :=
      hc.mono (by simp only [Finset.coe_cons, Set.subset_insert])
    obtain ⟨A₀, hA₀t, hA₀sub⟩ := ih hct
    have hBA₀ : B ⊆ A₀ ∨ A₀ ⊆ B := by
      rcases eq_or_ne B A₀ with rfl | hEq
      · exact Or.inl Set.Subset.rfl
      · exact hc (by simp) (by simp [hA₀t]) hEq
    rcases hBA₀ with hBsub | hA₀B
    · refine ⟨B, Finset.mem_cons_self B t, fun A hA ↦ ?_⟩
      rcases Finset.mem_cons.mp hA with rfl | hAt
      · exact Set.Subset.rfl
      · exact hBsub.trans (hA₀sub A hAt)
    · refine ⟨A₀, Finset.mem_cons.mpr (Or.inr hA₀t), fun A hA ↦ ?_⟩
      rcases Finset.mem_cons.mp hA with rfl | hAt
      · exact hA₀B
      · exact hA₀sub A hAt

/-- Nathanson's minimal complement theorem: in any additive group `G`, if `W` is finite and `C` is
an additive complement to `W`, then `C` contains a minimal additive complement to `W`. -/
theorem IsAddComplement.exists_minimalAddComplement_subset_of_finite_right {C W : Set G}
    (hCW : IsAddComplement C W) (hW : W.Finite) :
    ∃ C₀ ⊆ C, IsMinimalAddComplement C₀ W := by
  classical
  -- Step 1: Apply Zorn's lemma to the poset `S` of sub-complements ordered by reverse inclusion.
  let S : Set (Set G) := {A : Set G | A ⊆ C ∧ IsAddComplement A W}
  have hCS : C ∈ S := ⟨Set.Subset.rfl, hCW⟩
  obtain ⟨C₀, hC₀sub, hC₀min⟩ := zorn_superset_nonempty S (fun c hcS hc_chain hc_ne ↦ by
    refine ⟨⋂₀ c, ⟨?_, ?_⟩, fun A hA ↦ Set.sInter_subset_of_mem hA⟩
    · obtain ⟨A₁, hA₁⟩ := hc_ne
      exact (Set.sInter_subset_of_mem hA₁).trans (hcS hA₁).1
    · -- Step 2: Show `⋂₀ c` remains a complement via a finite chain selector over `W`.
      rw [isAddComplement_iff]
      intro g
      by_contra! hno
      have hmiss : ∀ w ∈ W, ∃ A ∈ c, g - w ∉ A := by
        intro w hw
        have hnot : g - w ∉ ⋂₀ c := fun hmem ↦ hno (g - w) hmem w hw (sub_add_cancel g w)
        rw [Set.mem_sInter] at hnot
        push Not at hnot
        exact hnot
      let f : G → Set G := fun w ↦ if hw : w ∈ W then (hmiss w hw).choose else ∅
      have hf_mem : ∀ w ∈ W, f w ∈ c := by
        intro w hw
        simp only [f, hw, ↓reduceDIte]
        exact (hmiss w hw).choose_spec.1
      have hf_notMem : ∀ w ∈ W, g - w ∉ f w := by
        intro w hw
        simp only [f, hw, ↓reduceDIte]
        exact (hmiss w hw).choose_spec.2
      let sA : Finset (Set G) := hW.toFinset.image f
      have hsW : hW.toFinset.Nonempty := by
        rw [← Finset.coe_nonempty, Set.Finite.coe_toFinset]
        exact hCW.nonempty_right
      have hsA_ne : sA.Nonempty := hsW.image f
      have hsA_sub : (sA : Set (Set G)) ⊆ c := by
        intro A hA
        rw [Finset.mem_coe, Finset.mem_image] at hA
        obtain ⟨w, hw, rfl⟩ := hA
        exact hf_mem w ((Set.Finite.mem_toFinset hW).mp hw)
      obtain ⟨A₀, hA₀sA, hA₀sub⟩ :=
        exists_mem_forall_subset_of_isChain hsA_ne (hc_chain.mono hsA_sub)
      have hA₀c : A₀ ∈ c := hsA_sub hA₀sA
      obtain ⟨c₀, hc₀, w₀, hw₀, hsum⟩ := (hcS hA₀c).2.exists_add_eq g
      have hgw₀ : g - w₀ = c₀ := (eq_sub_of_add_eq hsum).symm
      have hfw₀ : f w₀ ∈ sA :=
        Finset.mem_image_of_mem f ((Set.Finite.mem_toFinset hW).mpr hw₀)
      exact hf_notMem w₀ hw₀ (hA₀sub (f w₀) hfw₀ (hgw₀ ▸ hc₀))) C hCS
  -- Step 3: Any Zorn-maximal element under reverse inclusion is a minimal additive complement.
  refine ⟨C₀, hC₀sub, isMinimalAddComplement_iff.mpr
    ⟨hC₀min.prop.2, fun C' hC' hC'W ↦ hC'.ne ?_⟩⟩
  exact Set.Subset.antisymm hC'.subset (hC₀min.2 ⟨hC'.subset.trans hC₀sub, hC'W⟩ hC'.subset)

end AddGroup

/-! ### 2. Integer dilation and periodic minimal complement witnesses -/

/-- For a natural number `d` and a set `C : Set ℤ`, `dilateAddComplement d C` is the dilated set
`{x : ℤ | ∃ c ∈ C, ∃ r : ℕ, r < d ∧ x = d * c + r}`, corresponding to `⋃_{r < d} (d C + r)`. -/
@[expose] def dilateAddComplement (d : ℕ) (C : Set ℤ) : Set ℤ :=
  {x : ℤ | ∃ c ∈ C, ∃ r : ℕ, r < d ∧ x = (d : ℤ) * c + (r : ℤ)}

/-- Definitional unfolding of `dilateAddComplement`. -/
theorem dilateAddComplement_def (d : ℕ) (C : Set ℤ) :
    dilateAddComplement d C =
      {x : ℤ | ∃ c ∈ C, ∃ r : ℕ, r < d ∧ x = (d : ℤ) * c + (r : ℤ)} := rfl

/-- Membership characterization for `dilateAddComplement`. -/
@[grind =]
theorem mem_dilateAddComplement_iff {d : ℕ} {C : Set ℤ} {x : ℤ} :
    x ∈ dilateAddComplement d C ↔
      ∃ c ∈ C, ∃ r : ℕ, r < d ∧ x = (d : ℤ) * c + (r : ℤ) := Iff.rfl

/-- Representation of `dilateAddComplement d C` as the union `⋃_{r < d} (d C + {r})`. -/
theorem dilateAddComplement_eq_biUnion (d : ℕ) (C : Set ℤ) :
    dilateAddComplement d C = ⋃ r < d, (((d : ℤ) * ·) '' C + {(r : ℤ)}) := by
  ext x
  simp only [mem_dilateAddComplement_iff, Set.mem_iUnion, exists_prop, Set.mem_add, Set.mem_image,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨c, hc, r, hr, rfl⟩
    exact ⟨r, hr, (d : ℤ) * c, ⟨c, hc, rfl⟩, (r : ℤ), rfl, rfl⟩
  · rintro ⟨r, hr, _, ⟨c, hc, rfl⟩, _, rfl, hsum⟩
    exact ⟨c, hc, r, hr, hsum.symm⟩

/-- Dilation by `0` produces the empty set. -/
@[simp]
theorem dilateAddComplement_zero (C : Set ℤ) : dilateAddComplement 0 C = ∅ := by
  ext x
  simp [mem_dilateAddComplement_iff]

/-- Dilation by `1` is the identity on subsets of `ℤ`. -/
@[simp]
theorem dilateAddComplement_one (C : Set ℤ) : dilateAddComplement 1 C = C := by
  ext x
  simp only [mem_dilateAddComplement_iff, Nat.lt_one_iff, Nat.cast_one, one_mul]
  refine ⟨?_, fun hx ↦ ⟨x, hx, 0, rfl, by simp⟩⟩
  rintro ⟨c, hc, r, rfl, rfl⟩
  simpa using hc

/-- Dilation of the empty set is empty. -/
@[simp]
theorem dilateAddComplement_empty (d : ℕ) : dilateAddComplement d ∅ = ∅ := by
  ext x
  simp [mem_dilateAddComplement_iff]

/-- Monotonicity of `dilateAddComplement d` in the set argument. -/
@[gcongr]
theorem dilateAddComplement_mono {d : ℕ} {C C' : Set ℤ} (h : C ⊆ C') :
    dilateAddComplement d C ⊆ dilateAddComplement d C' := by
  rintro x ⟨c, hc, r, hr, rfl⟩
  exact ⟨c, h hc, r, hr, rfl⟩

/-- Euclidean-quotient characterization of `dilateAddComplement`: for `1 ≤ d`, an integer `x`
belongs to `dilateAddComplement d C` if and only if `x / d ∈ C`. -/
theorem mem_dilateAddComplement_iff_ediv_mem {d : ℕ} (hd : 1 ≤ d) {C : Set ℤ} {x : ℤ} :
    x ∈ dilateAddComplement d C ↔ x / (d : ℤ) ∈ C := by
  rw [mem_dilateAddComplement_iff]
  have hd_pos : (0 : ℤ) < (d : ℤ) := by omega
  have hd_ne : (d : ℤ) ≠ 0 := by omega
  constructor
  · rintro ⟨c, hc, r, hr, rfl⟩
    have hr_div : (r : ℤ) / (d : ℤ) = 0 :=
      Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast hr)
    have hx_div : ((d : ℤ) * c + (r : ℤ)) / (d : ℤ) = c := by
      rw [add_comm, Int.add_mul_ediv_left (r : ℤ) c hd_ne, hr_div, zero_add]
    rwa [hx_div]
  · intro hdiv
    have hrem_nn : 0 ≤ x % (d : ℤ) := Int.emod_nonneg x hd_ne
    have hrem_lt : x % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos x hd_pos
    refine ⟨x / (d : ℤ), hdiv, (x % (d : ℤ)).toNat, ?_, ?_⟩
    · omega
    · have hcast : ((x % (d : ℤ)).toNat : ℤ) = x % (d : ℤ) := Int.toNat_of_nonneg hrem_nn
      rw [hcast]
      exact (Int.mul_ediv_add_emod x (d : ℤ)).symm

/-- For `1 ≤ d`, `dilateAddComplement d` reflects subset inclusion. -/
@[simp]
theorem dilateAddComplement_subset_iff {d : ℕ} (hd : 1 ≤ d) {C C' : Set ℤ} :
    dilateAddComplement d C ⊆ dilateAddComplement d C' ↔ C ⊆ C' := by
  refine ⟨fun h c hc ↦ ?_, dilateAddComplement_mono⟩
  have hmem : (d : ℤ) * c ∈ dilateAddComplement d C :=
    ⟨c, hc, 0, by omega, by simp⟩
  have hmem' := (mem_dilateAddComplement_iff_ediv_mem hd).mp (h hmem)
  rwa [Int.mul_ediv_cancel_left c (by omega : (d : ℤ) ≠ 0)] at hmem'

/-- For `1 ≤ d`, `dilateAddComplement d` preserves and reflects strict subset inclusion. -/
@[simp]
theorem dilateAddComplement_ssubset_iff {d : ℕ} (hd : 1 ≤ d) {C C' : Set ℤ} :
    dilateAddComplement d C ⊂ dilateAddComplement d C' ↔ C ⊂ C' := by
  simp only [Set.ssubset_def, dilateAddComplement_subset_iff hd]

/-- Forward integer dilation for additive complements: if `1 ≤ d` and `C` is an additive complement
to `W` in `ℤ`, then `dilateAddComplement d C` is an additive complement to `d W`. -/
theorem isAddComplement_dilateAddComplement {d : ℕ} (hd : 1 ≤ d) {C W : Set ℤ}
    (hCW : IsAddComplement C W) :
    IsAddComplement (dilateAddComplement d C) (((d : ℤ) * ·) '' W) := by
  rw [isAddComplement_iff]
  intro n
  have hd_pos : (0 : ℤ) < (d : ℤ) := by omega
  have hd_ne : (d : ℤ) ≠ 0 := by omega
  obtain ⟨c, hc, w, hw, hcw⟩ := hCW.exists_add_eq (n / (d : ℤ))
  have hrem_nn : 0 ≤ n % (d : ℤ) := Int.emod_nonneg n hd_ne
  have hrem_lt : n % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos n hd_pos
  refine ⟨(d : ℤ) * c + n % (d : ℤ), ?_, (d : ℤ) * w, Set.mem_image_of_mem _ hw, ?_⟩
  · refine ⟨c, hc, (n % (d : ℤ)).toNat, by omega, ?_⟩
    rw [Int.toNat_of_nonneg hrem_nn]
  · calc
      (d : ℤ) * c + n % (d : ℤ) + (d : ℤ) * w
        = (d : ℤ) * (c + w) + n % (d : ℤ) := by ring
      _ = (d : ℤ) * (n / (d : ℤ)) + n % (d : ℤ) := by rw [hcw]
      _ = n := Int.mul_ediv_add_emod n (d : ℤ)

/-- Exact integer dilation equivalence for additive complements: for `1 ≤ d`,
`dilateAddComplement d C` is an additive complement to `d W` if and only if `C` is an additive
complement to `W`. -/
theorem isAddComplement_dilateAddComplement_iff {d : ℕ} (hd : 1 ≤ d) {C W : Set ℤ} :
    IsAddComplement (dilateAddComplement d C) (((d : ℤ) * ·) '' W) ↔
      IsAddComplement C W := by
  refine ⟨fun hdil ↦ ?_, isAddComplement_dilateAddComplement hd⟩
  rw [isAddComplement_iff]
  intro q
  have hd_ne : (d : ℤ) ≠ 0 := by omega
  obtain ⟨x, hx, _, ⟨w, hw, rfl⟩, hsum⟩ := hdil.exists_add_eq ((d : ℤ) * q)
  have hx_eq : x = (d : ℤ) * (q - w) := by linarith
  have hqw_mem : q - w ∈ C := by
    have hx_div := (mem_dilateAddComplement_iff_ediv_mem hd).mp hx
    rwa [hx_eq, Int.mul_ediv_cancel_left (q - w) hd_ne] at hx_div
  exact ⟨q - w, hqw_mem, w, hw, sub_add_cancel q w⟩

/-- Forward integer dilation for minimal additive complements: if `1 ≤ d` and `C` is a minimal
additive complement to `W` in `ℤ`, then `dilateAddComplement d C` is a minimal additive
complement to `d W`. -/
theorem isMinimalAddComplement_dilateAddComplement {d : ℕ} (hd : 1 ≤ d) {C W : Set ℤ}
    (hCW : IsMinimalAddComplement C W) :
    IsMinimalAddComplement (dilateAddComplement d C) (((d : ℤ) * ·) '' W) := by
  have hd_pos : (0 : ℤ) < (d : ℤ) := by omega
  have hd_ne : (d : ℤ) ≠ 0 := by omega
  refine IsMinimalAddComplement.of_unique_sum
    (isAddComplement_dilateAddComplement hd hCW.isAddComplement) ?_
  intro x hx
  have hc₀ : x / (d : ℤ) ∈ C := (mem_dilateAddComplement_iff_ediv_mem hd).mp hx
  obtain ⟨q₀, hq₀⟩ :=
    (isMinimalAddComplement_iff_forall_unique_sum.mp hCW).2 (x / (d : ℤ)) hc₀
  refine ⟨(d : ℤ) * q₀ + x % (d : ℤ), ?_⟩
  rintro x' hx' _ ⟨w, hw, rfl⟩ hsum
  have hx'_eq : x' = x % (d : ℤ) + (q₀ - w) * (d : ℤ) := by linarith
  have hr_nn : 0 ≤ x % (d : ℤ) := Int.emod_nonneg x hd_ne
  have hr_lt : x % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos x hd_pos
  have hr_div : x % (d : ℤ) / (d : ℤ) = 0 := Int.ediv_eq_zero_of_lt hr_nn hr_lt
  have hx'_div : x' / (d : ℤ) = q₀ - w := by
    rw [hx'_eq, Int.add_mul_ediv_right (x % (d : ℤ)) (q₀ - w) hd_ne, hr_div, zero_add]
  have hc' : q₀ - w ∈ C := hx'_div ▸ (mem_dilateAddComplement_iff_ediv_mem hd).mp hx'
  have hqw_eq : q₀ - w = x / (d : ℤ) := hq₀ (q₀ - w) hc' w hw (sub_add_cancel q₀ w)
  calc
    x' = (d : ℤ) * (q₀ - w) + x % (d : ℤ) := by linarith
    _ = (d : ℤ) * (x / (d : ℤ)) + x % (d : ℤ) := by rw [hqw_eq]
    _ = x := Int.mul_ediv_add_emod x (d : ℤ)

/-- Exact integer dilation equivalence for minimal additive complements: for `1 ≤ d`,
`dilateAddComplement d C` is a minimal additive complement to `d W` if and only if `C` is a
minimal additive complement to `W`. -/
theorem isMinimalAddComplement_dilateAddComplement_iff {d : ℕ} (hd : 1 ≤ d) {C W : Set ℤ} :
    IsMinimalAddComplement (dilateAddComplement d C) (((d : ℤ) * ·) '' W) ↔
      IsMinimalAddComplement C W := by
  refine ⟨fun hdil ↦ ?_, isMinimalAddComplement_dilateAddComplement hd⟩
  refine isMinimalAddComplement_iff.mpr
    ⟨(isAddComplement_dilateAddComplement_iff hd).mp hdil.isAddComplement,
      fun C' hC' hC'W ↦ ?_⟩
  exact hdil.not_isAddComplement_of_ssubset ((dilateAddComplement_ssubset_iff hd).mpr hC')
    (isAddComplement_dilateAddComplement hd hC'W)

private lemma image_natCast_image_mul (d : ℕ) (W : Set ℕ) :
    (((↑) : ℕ → ℤ) '' ((d * ·) '' W)) = (((d : ℤ) * ·) '' (((↑) : ℕ → ℤ) '' W)) := by
  ext z
  simp only [Set.mem_image, exists_exists_and_eq_and, Nat.cast_mul]

/-- Natural-set coercion specialization of `isAddComplement_dilateAddComplement_iff`:
for `1 ≤ d` and `W : Set ℕ`, `dilateAddComplement d C` is an additive complement in `ℤ` to the
image of `(d * ·) '' W` if and only if `C` is an additive complement to `(↑) '' W`. -/
theorem isAddComplement_dilateAddComplement_image_natCast_iff {d : ℕ} (hd : 1 ≤ d)
    {C : Set ℤ} {W : Set ℕ} :
    IsAddComplement (dilateAddComplement d C)
        (((↑) : ℕ → ℤ) '' ((d * ·) '' W)) ↔
      IsAddComplement C (((↑) : ℕ → ℤ) '' W) := by
  rw [image_natCast_image_mul, isAddComplement_dilateAddComplement_iff hd]

/-- Natural-set coercion specialization of `isMinimalAddComplement_dilateAddComplement_iff`:
for `1 ≤ d` and `W : Set ℕ`, `dilateAddComplement d C` is a minimal additive complement in `ℤ`
to the image of `(d * ·) '' W` if and only if `C` is a minimal additive complement to `(↑) '' W`.
-/
theorem isMinimalAddComplement_dilateAddComplement_image_natCast_iff {d : ℕ} (hd : 1 ≤ d)
    {C : Set ℤ} {W : Set ℕ} :
    IsMinimalAddComplement (dilateAddComplement d C)
        (((↑) : ℕ → ℤ) '' ((d * ·) '' W)) ↔
      IsMinimalAddComplement C (((↑) : ℕ → ℤ) '' W) := by
  rw [image_natCast_image_mul, isMinimalAddComplement_dilateAddComplement_iff hd]

/-- Scaling existence corollary: if `1 ≤ d` and `W : Set ℤ` admits a minimal additive complement,
then `d W` also admits a minimal additive complement. -/
theorem exists_isMinimalAddComplement_image_mul {d : ℕ} (hd : 1 ≤ d) {W : Set ℤ}
    (hW : ∃ C : Set ℤ, IsMinimalAddComplement C W) :
    ∃ C_d : Set ℤ, IsMinimalAddComplement C_d (((d : ℤ) * ·) '' W) := by
  obtain ⟨C, hC⟩ := hW
  exact ⟨dilateAddComplement d C, isMinimalAddComplement_dilateAddComplement hd hC⟩

/-- For `1 ≤ d`, the lattice `d ℤ = Set.range (d * ·)` is a minimal additive complement to the
interval `Set.Ico 0 d`. -/
theorem isMinimalAddComplement_range_mul_Ico {d : ℤ} (hd : 1 ≤ d) :
    IsMinimalAddComplement (Set.range (d * ·)) (Set.Ico 0 d) := by
  have hd_pos : 0 < d := by omega
  have hd_ne : d ≠ 0 := by omega
  have hcomp : IsAddComplement (Set.range (d * ·)) (Set.Ico 0 d) := by
    rw [isAddComplement_iff]
    intro n
    exact ⟨d * (n / d), ⟨n / d, rfl⟩, n % d,
      ⟨Int.emod_nonneg n hd_ne, Int.emod_lt_of_pos n hd_pos⟩, Int.mul_ediv_add_emod n d⟩
  refine IsMinimalAddComplement.of_unique_sum hcomp ?_
  rintro _ ⟨k, rfl⟩
  refine ⟨d * k, ?_⟩
  rintro _ ⟨k', rfl⟩ w ⟨hw₀, hwd⟩ hsum
  have hw_div : w / d = 0 := Int.ediv_eq_zero_of_lt hw₀ hwd
  have hk' : k' = k := by
    have hdiv : (w + d * k') / d = d * k / d := by
      simpa only [add_comm] using congrArg (· / d) hsum
    rwa [Int.add_mul_ediv_left w k' hd_ne, hw_div, zero_add,
      Int.mul_ediv_cancel_left k hd_ne] at hdiv
  rw [hk']

/-- For `1 ≤ d`, the interval `Set.Ico 0 d` is a minimal additive complement to the lattice
`d ℤ = Set.range (d * ·)`. -/
theorem isMinimalAddComplement_Ico_range_mul {d : ℤ} (hd : 1 ≤ d) :
    IsMinimalAddComplement (Set.Ico 0 d) (Set.range (d * ·)) := by
  have hcomp : IsAddComplement (Set.Ico 0 d) (Set.range (d * ·)) :=
    (isMinimalAddComplement_range_mul_Ico hd).isAddComplement.symm
  refine IsMinimalAddComplement.of_unique_sum hcomp ?_
  rintro r ⟨hr₀, hrd⟩
  refine ⟨r, ?_⟩
  rintro r' ⟨hr'₀, hr'd⟩ _ ⟨k, rfl⟩ hsum
  have hmod : (r' + d * k) % d = r % d := congrArg (· % d) hsum
  rwa [Int.add_mul_emod_self_left r' d k, Int.emod_eq_of_lt hr'₀ hr'd,
    Int.emod_eq_of_lt hr₀ hrd] at hmod

/-- On `ℤ`, `Set.univ` is never a minimal additive complement to any set `W` containing at least two
distinct integers. -/
theorem not_isMinimalAddComplement_univ {W : Set ℤ} (hW : W.Nontrivial) :
    ¬ IsMinimalAddComplement (Set.univ : Set ℤ) W :=
  not_isMinimalAddComplement_univ_of_nontrivial hW

/-- Concrete sharpness witness: `Set.univ : Set ℤ` is an additive complement to `{0, 1}` that is not
minimal (whereas `2 ℤ` is a minimal additive complement to `{0, 1}`). -/
theorem not_isMinimalAddComplement_univ_pair :
    ¬ IsMinimalAddComplement (Set.univ : Set ℤ) {0, 1} :=
  not_isMinimalAddComplement_univ ⟨0, by simp, 1, by simp, by omega⟩

end PaperLib.MinimalAddComplement
