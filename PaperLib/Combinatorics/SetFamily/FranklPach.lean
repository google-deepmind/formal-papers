module

public import PaperLib.Combinatorics.SetFamily.ErdosKoRado
public import PaperLib.Combinatorics.SetFamily.Trace

import PaperLib.Combinatorics.SetFamily.LinearAlgebra
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Forbidden-Intersection Families, Frankl–Pach Theorem, and Multilinear Insertion Bounds

This module develops forbidden-intersection families and VC-dimension bounds for uniform finite
set systems, culminating in the Frankl–Pach upper bound, the Chao–Xu–Yip–Zhang multilinear
linear-independence insertion inequality, and the canonical open Uniform Erdős–Frankl–Pach
Conjecture:

1. **Forbidden-intersection and VC-dimension API**: `Finset.HasForbiddenSubset` and
   `Finset.HasForbiddenSubsetAt`, together with `_def` / `@[simp, grind =] _iff` lemmas,
   trace characterization (`hasForbiddenSubset_iff_notMem_trace`), equivalence with non-shattering
   (`not_shatters_iff_exists_hasForbiddenSubset`), the `s = 0` equivalence with
   `Set.Intersecting` (`hasForbiddenSubsetAt_zero_iff_intersecting`), and existence of forbidden
   subsets for `(d + 1)`-uniform families of VC-dimension at most `d`
   (`exists_hasForbiddenSubset_of_sized_vcDim_le`).
2. **Chao–Xu–Yip–Zhang multilinear insertion bound**: given a `(d + 1)`-uniform family `ℱ` with
   forbidden subsets `B F ⊂ F` and `s` extra pairs `(Y i, Z i)` outside `ℱ` satisfying the
   triangle-free insertion conditions (1)–(3), `#ℱ + s ≤ (Fintype.card α).choose d`
   (`card_add_le_choose_of_sized_hasForbiddenSubset`, plus the `1 ≤ d` intersection-size
   corollary `card_add_le_choose_of_sized_hasForbiddenSubset_of_card_inter_le`).
3. **Frankl–Pach theorem**: for every `d : ℕ`, any `(d + 1)`-uniform family `ℱ` on a finite
   ground type `α` with `ℱ.vcDim ≤ d` satisfies `#ℱ ≤ (Fintype.card α).choose d`
   (`card_le_choose_of_sized_vcDim_le`, plus `[DecidableEq α]`-free `classical` helpers).
4. **Canonical Uniform Erdős–Frankl–Pach Conjecture**: `Finset.UniformErdosFranklPachConjectureAt`
   and `Finset.UniformErdosFranklPachConjecture` as (under standard Lean axioms) `Prop` predicates,
   with `Fintype`
   equivalence, the unconditional `s = 0` base case via Erdős–Ko–Rado
   (`uniformErdosFranklPachConjectureAt_zero`), star attainment (`hasForbiddenSubsetAt_starFamily`),
   and `[Nontrivial]` concrete witnesses on `Fin 4`.

## Main declarations

* `Finset.HasForbiddenSubset`, `Finset.hasForbiddenSubset_def`, `Finset.hasForbiddenSubset_iff`,
  `Finset.hasForbiddenSubset_iff_notMem_trace`, `Finset.not_shatters_iff_exists_hasForbiddenSubset`.
* `Finset.HasForbiddenSubsetAt`, `Finset.hasForbiddenSubsetAt_def`,
  `Finset.hasForbiddenSubsetAt_iff`, `Finset.hasForbiddenSubsetAt_zero_iff_intersecting`,
  `Finset.exists_hasForbiddenSubset_of_hasForbiddenSubsetAt`,
  `Finset.exists_hasForbiddenSubset_of_sized_vcDim_le`.
* `Finset.card_add_le_choose_of_sized_hasForbiddenSubset`,
  `Finset.card_add_le_choose_of_sized_hasForbiddenSubset_of_card_inter_le`.
* `Finset.card_le_choose_of_sized_hasForbiddenSubset`,
  `Finset.card_le_choose_of_sized_hasForbiddenSubsetAt`,
  `Finset.card_le_choose_of_sized_vcDim_le`,
  `Finset.card_le_choose_of_sized_forall_exists_inter_coe_ne`.
* `Finset.UniformErdosFranklPachConjectureAt`, `Finset.uniformErdosFranklPachConjectureAt_def`,
  `Finset.uniformErdosFranklPachConjectureAt_iff`, `Finset.UniformErdosFranklPachConjecture`,
  `Finset.uniformErdosFranklPachConjecture_def`, `Finset.uniformErdosFranklPachConjecture_iff`,
  `Finset.uniformErdosFranklPachConjectureAt_iff_fintype`,
  `Finset.card_le_choose_pred_of_uniformErdosFranklPachConjectureAt`,
  `Finset.uniformErdosFranklPachConjectureAt_zero`,
  `Finset.hasForbiddenSubsetAt_starFamily`, `Finset.vcDim_starFamily_le`,
  `Finset.exists_sized_hasForbiddenSubsetAt_card_eq_choose_pred`.
* `Finset.exists_nontrivial_hasForbiddenSubset_witnesses_fin_four`,
  `Finset.exists_nontrivial_franklPach_sharpness_fin_three`,
  `Finset.exists_nontrivial_claim_li_equality_fin_four`.

## References

* Gennian Ge, Zixiang Xu, Chi Hoi Yip, Shengtong Zhang, Xiaochen Zhao, *The Frankl-Pach upper
  bound is not tight for any uniformity*, arXiv:2412.11901 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped Nat

namespace Finset

open PaperLib.Finset

/-! ### Forbidden intersections and VC-dimension -/

section ForbiddenSubset

variable {α : Type*} [DecidableEq α] {ℱ 𝒢 : Finset (Finset α)} {F B : Finset α}

/-- A subset `B` is a *forbidden subset* of `F` in `ℱ` if `B ⊂ F` and no member `F' ∈ ℱ`
satisfies `F' ∩ F = B`. -/
def HasForbiddenSubset (ℱ : Finset (Finset α)) (F B : Finset α) : Prop :=
  B ⊂ F ∧ ∀ F' ∈ ℱ, F' ∩ F ≠ B

/-- Definitional unfolding of `Finset.HasForbiddenSubset`. -/
theorem hasForbiddenSubset_def (ℱ : Finset (Finset α)) (F B : Finset α) :
    ℱ.HasForbiddenSubset F B = (B ⊂ F ∧ ∀ F' ∈ ℱ, F' ∩ F ≠ B) := rfl

/-- Characterization of `Finset.HasForbiddenSubset`. -/
@[simp, grind =]
theorem hasForbiddenSubset_iff :
    ℱ.HasForbiddenSubset F B ↔ B ⊂ F ∧ ∀ F' ∈ ℱ, F' ∩ F ≠ B := Iff.rfl

/-- `B` is a forbidden subset of `F` in `ℱ` if and only if `B ⊂ F` and `B ∉ ℱ.trace F`. -/
theorem hasForbiddenSubset_iff_notMem_trace :
    ℱ.HasForbiddenSubset F B ↔ B ⊂ F ∧ B ∉ ℱ.trace F := by
  simp only [hasForbiddenSubset_iff, mem_trace, not_exists, not_and]
  refine and_congr_right fun _ ↦ forall₂_congr fun F' _ ↦ ?_
  rw [inter_comm]

/-- A forbidden subset `B` of `F` is a strict subset of `F`. -/
theorem HasForbiddenSubset.ssubset (h : ℱ.HasForbiddenSubset F B) : B ⊂ F := h.1

/-- A forbidden subset `B` of `F` is a subset of `F`. -/
theorem HasForbiddenSubset.subset (h : ℱ.HasForbiddenSubset F B) : B ⊆ F := h.1.subset

/-- No member `F' ∈ ℱ` meets `F` in a forbidden subset `B` (`F' ∩ F ≠ B`). -/
theorem HasForbiddenSubset.inter_ne (h : ℱ.HasForbiddenSubset F B) {F' : Finset α}
    (hF' : F' ∈ ℱ) : F' ∩ F ≠ B := h.2 F' hF'

/-- Commuted intersection avoidance: `F ∩ F' ≠ B` for every `F' ∈ ℱ`. -/
theorem HasForbiddenSubset.inter_ne_right (h : ℱ.HasForbiddenSubset F B) {F' : Finset α}
    (hF' : F' ∈ ℱ) : F ∩ F' ≠ B := by
  rw [inter_comm]
  exact h.2 F' hF'

/-- A forbidden subset of `F` in `ℱ` cannot itself belong to `ℱ`. -/
theorem HasForbiddenSubset.notMem (h : ℱ.HasForbiddenSubset F B) : B ∉ ℱ := fun hB ↦
  h.2 B hB (inter_eq_left.mpr h.subset)

/-- Passing to a subfamily preserves forbidden subsets. -/
theorem HasForbiddenSubset.anti (h𝒢ℱ : 𝒢 ⊆ ℱ) (h : ℱ.HasForbiddenSubset F B) :
    𝒢.HasForbiddenSubset F B :=
  ⟨h.1, fun F' hF' ↦ h.2 F' (h𝒢ℱ hF')⟩

/-- If `F` has a forbidden subset in `ℱ`, then `ℱ` does not shatter `F`. -/
theorem HasForbiddenSubset.not_shatters (h : ℱ.HasForbiddenSubset F B) : ¬ ℱ.Shatters F :=
  fun hsh ↦ by
    obtain ⟨F', hF', hFF'⟩ := hsh h.subset
    exact h.inter_ne_right hF' hFF'

/-- For a member `F ∈ ℱ`, `ℱ` fails to shatter `F` if and only if `F` admits a forbidden
subset in `ℱ`. -/
theorem not_shatters_iff_exists_hasForbiddenSubset (hF : F ∈ ℱ) :
    ¬ ℱ.Shatters F ↔ ∃ B, ℱ.HasForbiddenSubset F B := by
  refine ⟨fun hns ↦ ?_, fun ⟨B, hB⟩ ↦ hB.not_shatters⟩
  by_contra! hno
  apply hns
  intro B hBF
  by_cases hBeq : B = F
  · subst hBeq
    exact ⟨B, hF, inter_self B⟩
  · have hssub : B ⊂ F := ssubset_iff_subset_ne.mpr ⟨hBF, hBeq⟩
    by_contra! hnone
    exact hno B ⟨hssub, fun F' hF' hF'F ↦ hnone F' hF' (by rw [inter_comm, hF'F])⟩

/-- A family `ℱ` satisfies `HasForbiddenSubsetAt s` if every `F ∈ ℱ` contains an `s`-element
subset `B ⊆ F` not realized as `F ∩ F'` for any `F' ∈ ℱ`. -/
def HasForbiddenSubsetAt (ℱ : Finset (Finset α)) (s : ℕ) : Prop :=
  ∀ F ∈ ℱ, ∃ B ⊆ F, #B = s ∧ ∀ F' ∈ ℱ, F ∩ F' ≠ B

/-- Definitional unfolding of `Finset.HasForbiddenSubsetAt`. -/
theorem hasForbiddenSubsetAt_def (ℱ : Finset (Finset α)) (s : ℕ) :
    ℱ.HasForbiddenSubsetAt s = (∀ F ∈ ℱ, ∃ B ⊆ F, #B = s ∧ ∀ F' ∈ ℱ, F ∩ F' ≠ B) := rfl

/-- Characterization of `Finset.HasForbiddenSubsetAt`. -/
@[simp, grind =]
theorem hasForbiddenSubsetAt_iff {s : ℕ} :
    ℱ.HasForbiddenSubsetAt s ↔ ∀ F ∈ ℱ, ∃ B ⊆ F, #B = s ∧ ∀ F' ∈ ℱ, F ∩ F' ≠ B := Iff.rfl

/-- The empty family vacuously satisfies `HasForbiddenSubsetAt s` for every `s : ℕ`. -/
theorem hasForbiddenSubsetAt_empty (s : ℕ) :
    (∅ : Finset (Finset α)).HasForbiddenSubsetAt s := by
  simp

/-- Passing to a subfamily preserves `HasForbiddenSubsetAt s`. -/
theorem HasForbiddenSubsetAt.anti {s : ℕ} (h𝒢ℱ : 𝒢 ⊆ ℱ) (h : ℱ.HasForbiddenSubsetAt s) :
    𝒢.HasForbiddenSubsetAt s := fun F hF ↦ by
  obtain ⟨B, hBF, hBcard, hBne⟩ := h F (h𝒢ℱ hF)
  exact ⟨B, hBF, hBcard, fun F' hF' ↦ hBne F' (h𝒢ℱ hF')⟩

/-- A family `ℱ` satisfies `HasForbiddenSubsetAt 0` if and only if
`(ℱ : Set (Finset α)).Intersecting`. -/
theorem hasForbiddenSubsetAt_zero_iff_intersecting :
    ℱ.HasForbiddenSubsetAt 0 ↔ (ℱ : Set (Finset α)).Intersecting := by
  rw [hasForbiddenSubsetAt_iff]
  refine ⟨fun h F hF F' hF' hdisj ↦ ?_, fun h F hF ↦ ⟨∅, empty_subset F, card_empty, ?_⟩⟩
  · obtain ⟨B, _, hB0, hBne⟩ := h F hF
    rw [card_eq_zero.mp hB0] at hBne
    exact hBne F' hF' (disjoint_iff_inter_eq_empty.mp hdisj)
  · intro F' hF' hFF'
    exact h hF hF' (disjoint_iff_inter_eq_empty.mpr hFF')

/-- If `ℱ` is `(d + 1)`-uniform and satisfies `HasForbiddenSubsetAt s` with `s ≤ d`, then every
member `F ∈ ℱ` admits a forbidden subset in `ℱ`. -/
theorem exists_hasForbiddenSubset_of_hasForbiddenSubsetAt {d s : ℕ}
    (hℱ : (ℱ : Set (Finset α)).Sized (d + 1)) (hs : s ≤ d) (hforb : ℱ.HasForbiddenSubsetAt s) :
    ∀ F ∈ ℱ, ∃ B, ℱ.HasForbiddenSubset F B := fun F hF ↦ by
  obtain ⟨B, hBF, hBcard, hBne⟩ := hforb F hF
  have hne : B ≠ F := fun h ↦ by
    have hcard := congrArg Finset.card h
    rw [hBcard, hℱ hF] at hcard
    omega
  refine ⟨B, ssubset_iff_subset_ne.mpr ⟨hBF, hne⟩, fun F' hF' ↦ ?_⟩
  rw [inter_comm]
  exact hBne F' hF'

/-- If `ℱ` is `(d + 1)`-uniform and satisfies `HasForbiddenSubsetAt s` with `d + 1 < s`, then `ℱ`
must be empty. -/
theorem eq_empty_of_sized_hasForbiddenSubsetAt_of_lt {d s : ℕ}
    (hℱ : (ℱ : Set (Finset α)).Sized (d + 1)) (hs : d + 1 < s)
    (hforb : ℱ.HasForbiddenSubsetAt s) : ℱ = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro F hF
  obtain ⟨B, hBF, hBcard, _⟩ := hforb F hF
  have hle : #B ≤ #F := card_le_card hBF
  rw [hBcard, hℱ hF] at hle
  omega

/-- If `ℱ` is `(d + 1)`-uniform and `ℱ.vcDim ≤ d`, then every member `F ∈ ℱ` admits a forbidden
subset in `ℱ`. -/
theorem exists_hasForbiddenSubset_of_sized_vcDim_le {d : ℕ}
    (hℱ : (ℱ : Set (Finset α)).Sized (d + 1)) (hvc : ℱ.vcDim ≤ d) :
    ∀ F ∈ ℱ, ∃ B, ℱ.HasForbiddenSubset F B := fun F hF ↦ by
  rw [← not_shatters_iff_exists_hasForbiddenSubset hF]
  intro hsh
  have hle := hsh.card_le_vcDim
  rw [hℱ hF] at hle
  omega

end ForbiddenSubset

/-! ### Chao–Xu–Yip–Zhang multilinear insertion bound and the Frankl–Pach theorem -/

section MultilinearHelpers

variable {α : Type*} [DecidableEq α]

private lemma prod_ite_mem_eq_subsetMonomial (A S : Finset α) :
    (∏ x ∈ A, if x ∈ S then (1 : ℚ) else 0) = subsetMonomial ℚ A S := by
  rw [subsetMonomial_apply]
  split_ifs with h
  · exact Finset.prod_eq_one fun x hx ↦ by simp [h hx]
  · obtain ⟨x, hxA, hxS⟩ := Finset.not_subset.mp h
    exact Finset.prod_eq_zero hxA (by simp [hxS])

private lemma prod_sub_one_ite_mem_eq {A S : Finset α} :
    (∏ x ∈ A, ((if x ∈ S then (1 : ℚ) else 0) - 1)) =
      if Disjoint A S then (-1 : ℚ) ^ #A else 0 := by
  split_ifs with h
  · have hneg : ∀ x ∈ A, ((if x ∈ S then (1 : ℚ) else 0) - 1) = -1 := fun x hx ↦ by
      simp [Finset.disjoint_left.mp h hx]
    rw [Finset.prod_congr rfl hneg, Finset.prod_const]
  · obtain ⟨x, hxA, hxS⟩ := Finset.not_disjoint_iff.mp h
    exact Finset.prod_eq_zero hxA (by simp [hxS])

private noncomputable def forbiddenPoly (F B : Finset α) : Finset α → ℚ := fun S ↦
  (∏ x ∈ B, if x ∈ S then (1 : ℚ) else 0) *
    (∏ x ∈ F \ B, ((if x ∈ S then (1 : ℚ) else 0) - 1)) - subsetMonomial ℚ F S

private lemma forbiddenPoly_apply_of_subset {F B S : Finset α} (hBF : B ⊂ F) :
    forbiddenPoly F B S =
      (if F ∩ S = B then (-1 : ℚ) ^ #(F \ B) else 0) - subsetMonomial ℚ F S := by
  have hsub : B ⊆ F := hBF.subset
  simp only [forbiddenPoly, prod_sub_one_ite_mem_eq, prod_ite_mem_eq_subsetMonomial]
  have heqv : (B ⊆ S ∧ Disjoint (F \ B) S) ↔ F ∩ S = B := by
    refine ⟨fun ⟨hBS, hdisj⟩ ↦ ?_, fun hFS ↦ ?_⟩
    · ext x
      simp only [mem_inter]
      refine ⟨fun ⟨hxF, hxS⟩ ↦ ?_, fun hxB ↦ ⟨hsub hxB, hBS hxB⟩⟩
      by_contra hxnB
      exact Finset.disjoint_left.mp hdisj (mem_sdiff.mpr ⟨hxF, hxnB⟩) hxS
    · refine ⟨hFS ▸ inter_subset_right, Finset.disjoint_left.mpr fun x hx hxS ↦ ?_⟩
      rw [mem_sdiff] at hx
      exact hx.2 (hFS ▸ mem_inter.mpr ⟨hx.1, hxS⟩)
  by_cases hBS : B ⊆ S
  · by_cases hdisj : Disjoint (F \ B) S
    · have hFS : F ∩ S = B := heqv.mp ⟨hBS, hdisj⟩
      simp [hBS, hdisj, hFS]
    · have hFS : F ∩ S ≠ B := fun h ↦ hdisj (heqv.mpr h).2
      simp [hBS, hdisj, hFS]
  · have hFS : F ∩ S ≠ B := fun h ↦ hBS (heqv.mpr h).1
    simp [hBS, hFS]

private lemma forbiddenPoly_apply_self {F B : Finset α} (hBF : B ⊂ F) :
    forbiddenPoly F B F = -1 := by
  rw [forbiddenPoly_apply_of_subset hBF, inter_self, subsetMonomial_apply]
  simp [hBF.ne.symm]

private lemma forbiddenPoly_apply_of_card_eq_of_ne {F B S : Finset α} (hBF : B ⊂ F)
    (hcard : #S = #F) (hne : S ≠ F) :
    forbiddenPoly F B S = if F ∩ S = B then (-1 : ℚ) ^ #(F \ B) else 0 := by
  rw [forbiddenPoly_apply_of_subset hBF, subsetMonomial_apply]
  have hnsub : ¬ (F ⊆ S) := fun hsub ↦ hne (eq_of_subset_of_card_le hsub hcard.le).symm
  simp [hnsub]

private noncomputable def degDropPoly (d : ℕ) (H : Finset α) : Finset α → ℚ := fun S ↦
  subsetMonomial ℚ H S * ((#S : ℚ) - (d + 1 : ℚ))

private lemma subset_iff_inter_eq_of_card {F Y Z : Finset α} {d : ℕ} (hF : #F = d + 1)
    (hY : #Y = d + 1) (hZY : Z ⊆ Y) (hZ : #Z = d) (hne : F ≠ Y) :
    Z ⊆ F ↔ F ∩ Y = Z := by
  refine ⟨fun hZF ↦ ?_, fun hFY ↦ hFY ▸ inter_subset_left⟩
  have hnsub : ¬ (Y ⊆ F) := fun hYF ↦ hne (eq_of_subset_of_card_le hYF (hF.trans hY.symm).le).symm
  have hssub : F ∩ Y ⊂ Y := ssubset_iff_subset_ne.mpr
    ⟨inter_subset_right, fun h ↦ hnsub (inter_eq_right.mp h)⟩
  have hlt : #(F ∩ Y) < #Y := card_lt_card hssub
  refine (eq_of_subset_of_card_le (subset_inter hZF hZY) ?_).symm
  omega

end MultilinearHelpers

section MultilinearInsertion

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma forbiddenPoly_mem_multilinearSubmodule {d : ℕ} {F B : Finset α}
    (hF : #F = d + 1) (hBF : B ⊂ F) :
    forbiddenPoly F B ∈ multilinearSubmodule ℚ α d := by
  have hsub : B ⊆ F := hBF.subset
  have hexpand : forbiddenPoly F B =
      ∑ T ∈ (F \ B).powerset.erase (F \ B),
        ((-1 : ℚ) ^ #((F \ B) \ T)) • subsetMonomial ℚ (B ∪ T) := by
    ext S
    simp only [forbiddenPoly, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hprod : (∏ x ∈ F \ B, ((if x ∈ S then (1 : ℚ) else 0) - 1)) =
        ∑ T ∈ (F \ B).powerset,
          (-1 : ℚ) ^ #((F \ B) \ T) * subsetMonomial ℚ T S := by
      simp_rw [sub_eq_add_neg, Finset.prod_add]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [prod_ite_mem_eq_subsetMonomial, Finset.prod_const, mul_comm]
    rw [prod_ite_mem_eq_subsetMonomial, hprod, Finset.mul_sum]
    have hterm : ∀ T ∈ (F \ B).powerset,
        subsetMonomial ℚ B S * ((-1 : ℚ) ^ #((F \ B) \ T) * subsetMonomial ℚ T S) =
          (-1 : ℚ) ^ #((F \ B) \ T) * subsetMonomial ℚ (B ∪ T) S := fun T _ ↦ by
      rw [mul_left_comm (subsetMonomial ℚ B S), ← Pi.mul_apply, subsetMonomial_mul]
    rw [Finset.sum_congr rfl hterm]
    have hmem : F \ B ∈ (F \ B).powerset := Finset.mem_powerset.mpr Subset.rfl
    rw [← Finset.add_sum_erase _ _ hmem]
    simp only [sdiff_self, bot_eq_empty, card_empty, pow_zero, one_mul,
      union_sdiff_of_subset hsub]
    ring
  rw [hexpand]
  refine Submodule.sum_mem _ fun T hT ↦ Submodule.smul_mem _ _ ?_
  refine subsetMonomial_mem_multilinearSubmodule ?_
  have hTmem : T ∈ (F \ B).powerset := Finset.mem_of_mem_erase hT
  have hTne : T ≠ F \ B := Finset.ne_of_mem_erase hT
  have hTssub : T ⊂ F \ B :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hTmem, hTne⟩
  have hTlt : #T < #(F \ B) := Finset.card_lt_card hTssub
  have hadd : #B + #(F \ B) = d + 1 := by
    rw [← hF, add_comm]
    exact Finset.card_sdiff_add_card_eq_card hsub
  have hunion : #(B ∪ T) ≤ #B + #T := Finset.card_union_le B T
  omega

private lemma degDropPoly_mem_multilinearSubmodule {d : ℕ} (hd : 1 ≤ d) {H : Finset α}
    (hH : #H ≤ d - 1) :
    degDropPoly d H ∈ multilinearSubmodule ℚ α d := by
  let g : Finset α → ℚ := fun S ↦ (#S : ℚ) - (d + 1 : ℚ)
  have hlin : g = (∑ a ∈ (univ : Finset α), subsetMonomial ℚ {a}) -
      (d + 1 : ℚ) • subsetMonomial ℚ (∅ : Finset α) := by
    ext S
    simp only [g, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      subsetMonomial_empty, Pi.one_apply, mul_one]
    rw [sum_subsetMonomial_singleton, univ_inter]
  have hg_mem : g ∈ multilinearSubmodule ℚ α 1 := by
    rw [hlin]
    refine sub_mem (sum_mem fun a _ ↦ subsetMonomial_mem_multilinearSubmodule (by simp)) ?_
    exact Submodule.smul_mem _ _ (subsetMonomial_mem_multilinearSubmodule (by simp))
  have hmul : degDropPoly d H = subsetMonomial ℚ H * g := rfl
  have hmem := mul_mem_multilinearSubmodule (subsetMonomial_mem_multilinearSubmodule hH) hg_mem
  rw [Nat.sub_add_cancel hd] at hmem
  exact hmul ▸ hmem

private lemma card_add_le_choose_zero {d s : ℕ} {ℱ : Finset (Finset α)}
    (hd0 : d = 0) (hℱ : (ℱ : Set (Finset α)).Sized (d + 1)) {B : Finset α → Finset α}
    (hB : ∀ F ∈ ℱ, ℱ.HasForbiddenSubset F (B F)) {Y Z : Fin s → Finset α}
    (hZ_card : ∀ i, #(Z i) = d) (h1 : ∀ i, ∀ F ∈ ℱ, Z i ≠ B F)
    (h2 : ∀ i j, i ≠ j → ¬ (Z i ⊆ Y j)) :
    #ℱ + s ≤ (Fintype.card α).choose d := by
  subst hd0
  rw [Nat.choose_zero_right]
  have hs_le : s ≤ 1 := by
    by_contra! hs_gt
    have h01 : (⟨0, by omega⟩ : Fin s) ≠ ⟨1, by omega⟩ := by
      simp [Fin.ext_iff]
    have hZ0 : Z ⟨0, by omega⟩ = ∅ := card_eq_zero.mp (hZ_card _)
    exact h2 ⟨0, by omega⟩ ⟨1, by omega⟩ h01 (hZ0 ▸ empty_subset _)
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · suffices #ℱ ≤ 1 by omega
    refine Finset.card_le_one.mpr fun F₁ hF₁ F₂ hF₂ ↦ ?_
    by_contra hne
    have hB2 := hB F₂ hF₂
    have hB2_empty : B F₂ = ∅ := by
      have hlt : #(B F₂) < #F₂ := card_lt_card hB2.ssubset
      rw [hℱ hF₂] at hlt
      exact card_eq_zero.mp (by omega)
    have hdisj : Disjoint F₁ F₂ := by
      rw [disjoint_left]
      intro x hx₁ hx₂
      have hF1_eq : F₁ = {x} := eq_singleton_iff_unique_mem.mpr ⟨hx₁, fun y hy ↦ by
        by_contra hyx
        have h2le : 2 ≤ #F₁ := one_lt_card.mpr ⟨x, hx₁, y, hy, Ne.symm hyx⟩
        have h1eq : #F₁ = 1 := hℱ hF₁
        omega⟩
      have hF2_eq : F₂ = {x} := eq_singleton_iff_unique_mem.mpr ⟨hx₂, fun y hy ↦ by
        by_contra hyx
        have h2le : 2 ≤ #F₂ := one_lt_card.mpr ⟨x, hx₂, y, hy, Ne.symm hyx⟩
        have h2eq : #F₂ = 1 := hℱ hF₂
        omega⟩
      exact hne (hF1_eq.trans hF2_eq.symm)
    exact hB2.inter_ne hF₁ (by rw [disjoint_iff_inter_eq_empty.mp hdisj, hB2_empty])
  · have hs1 : s = 1 := by omega
    have hℱ0 : ℱ = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro F hF
      have hBF_lt : #(B F) < #F := card_lt_card (hB F hF).ssubset
      rw [hℱ hF] at hBF_lt
      have hBF0 : B F = ∅ := card_eq_zero.mp (by omega)
      have hZ0 : Z ⟨0, hs_pos⟩ = ∅ := card_eq_zero.mp (hZ_card _)
      exact h1 ⟨0, hs_pos⟩ F hF (hZ0.trans hBF0.symm)
    rw [hℱ0, card_empty, hs1]

private lemma linearIndependent_multilinearInsertion {d s : ℕ}
    {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized (d + 1))
    {B : Finset α → Finset α} (hB : ∀ F ∈ ℱ, ℱ.HasForbiddenSubset F (B F))
    {Y Z : Fin s → Finset α} (hY_notMem : ∀ i, Y i ∉ ℱ) (hY_card : ∀ i, #(Y i) = d + 1)
    (hZ_sub : ∀ i, Z i ⊆ Y i) (hZ_card : ∀ i, #(Z i) = d)
    (h1 : ∀ i, ∀ F ∈ ℱ, Z i ≠ B F) (h2 : ∀ i j, i ≠ j → ¬ (Z i ⊆ Y j))
    (h3 : ∀ i j : Fin s, i < j → ∀ F ∈ ℱ, ¬ (F ∩ Y i = Z i ∧ F ∩ Y j = B F)) :
    LinearIndependent ℚ (Sum.elim (fun i : Fin s ↦ - subsetMonomial ℚ (Z i))
      (Sum.elim (fun F : ↥ℱ ↦ forbiddenPoly F.val (B F.val))
        (fun H : ↥({H : Finset α | #H ≤ d - 1} : Finset (Finset α)) ↦
          degDropPoly d H.val))) := by
  let ℐ : Finset (Finset α) := {H : Finset α | #H ≤ d - 1}
  let y : Fin s → Finset α → ℚ := fun i ↦ - subsetMonomial ℚ (Z i)
  let f : ↥ℱ → Finset α → ℚ := fun F ↦ forbiddenPoly F.val (B F.val)
  let h : ↥ℐ → Finset α → ℚ := fun H ↦ degDropPoly d H.val
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let αc : Fin s → ℚ := fun i ↦ c (Sum.inl i)
  let βc : ↥ℱ → ℚ := fun F ↦ c (Sum.inr (Sum.inl F))
  let γc : ↥ℐ → ℚ := fun H ↦ c (Sum.inr (Sum.inr H))
  have heval_all : ∀ S : Finset α,
      (∑ i : Fin s, αc i * y i S) + (∑ F : ↥ℱ, βc F * f F S) +
        (∑ H : ↥ℐ, γc H * h H S) = 0 := fun S ↦ by
    have hS := congr_fun hc S
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Pi.zero_apply] at hS
    rw [add_assoc]
    exact hS
  have hdeg_zero : ∀ H : ↥ℐ, ∀ S : Finset α, #S = d + 1 → h H S = 0 := fun H S hS ↦ by
    simp [h, degDropPoly, hS]
  have hβ_eq : ∀ F : ↥ℱ, βc F = ∑ i : Fin s, αc i * y i F.val := fun F ↦ by
    have hev := heval_all F.val
    have hH0 : ∑ H : ↥ℐ, γc H * h H F.val = 0 :=
      Finset.sum_eq_zero fun H _ ↦ by rw [hdeg_zero H F.val (hℱ F.property), mul_zero]
    rw [hH0, add_zero, Finset.sum_eq_single F] at hev
    · have hfFF : f F F.val = -1 := forbiddenPoly_apply_self (hB F.val F.property).ssubset
      rw [hfFF] at hev
      linarith
    · intro F' _ hne
      have hFne : F.val ≠ F'.val := fun hEq ↦ hne (Subtype.ext hEq.symm)
      have hfF'F : f F' F.val = 0 := by
        rw [show f F' F.val = forbiddenPoly F'.val (B F'.val) F.val from rfl,
          forbiddenPoly_apply_of_card_eq_of_ne (hB F'.val F'.property).ssubset
            ((hℱ F.property).trans (hℱ F'.property).symm) hFne]
        simp [(hB F'.val F'.property).inter_ne_right F.property]
      rw [hfF'F, mul_zero]
    · exact fun hm ↦ absurd (Finset.mem_univ F) hm
  have hα_rev : ∀ k : ℕ, ∀ j : Fin s, s - 1 - j.val = k → αc j = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro j hj
      have hev := heval_all (Y j)
      have hH0 : ∑ H : ↥ℐ, γc H * h H (Y j) = 0 :=
        Finset.sum_eq_zero fun H _ ↦ by rw [hdeg_zero H (Y j) (hY_card j), mul_zero]
      have hy_sum : ∑ i : Fin s, αc i * y i (Y j) = - αc j := by
        rw [Finset.sum_eq_single j]
        · simp [y, subsetMonomial_apply, hZ_sub j]
        · intro i _ hij
          simp [y, subsetMonomial_apply, h2 i j hij]
        · exact fun hm ↦ absurd (Finset.mem_univ j) hm
      rw [hH0, add_zero, hy_sum] at hev
      have hF_sum : ∑ F : ↥ℱ, βc F * f F (Y j) = 0 := by
        refine Finset.sum_eq_zero fun F _ ↦ ?_
        by_cases hf0 : f F (Y j) = 0
        · rw [hf0, mul_zero]
        · have hFYj : F.val ∩ Y j = B F.val := by
            have hne : Y j ≠ F.val := fun hEq ↦ hY_notMem j (hEq ▸ F.property)
            have hval := forbiddenPoly_apply_of_card_eq_of_ne (hB F.val F.property).ssubset
              ((hY_card j).trans (hℱ F.property).symm) hne
            rw [show f F (Y j) = forbiddenPoly F.val (B F.val) (Y j) from rfl, hval] at hf0
            split_ifs at hf0 with hEq
            · exact hEq
            · exact absurd rfl hf0
          have hβ0 : βc F = 0 := by
            rw [hβ_eq F]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            by_cases hy0 : y i F.val = 0
            · rw [hy0, mul_zero]
            · have hZF : Z i ⊆ F.val := by
                simp only [y, Pi.neg_apply, subsetMonomial_apply] at hy0
                split_ifs at hy0 with hsub
                · exact hsub
                · simp at hy0
              have hFYi : F.val ∩ Y i = Z i :=
                (subset_iff_inter_eq_of_card (hℱ F.property) (hY_card i) (hZ_sub i) (hZ_card i)
                  fun hEq ↦ hY_notMem i (hEq.symm ▸ F.property)).mp hZF
              have hgt : j < i := by
                by_contra hle
                rcases lt_or_eq_of_le (not_lt.mp hle) with hij | rfl
                · exact h3 i j hij F.val F.property ⟨hFYi, hFYj⟩
                · exact h1 i F.val F.property (hFYi.symm.trans hFYj)
              have hαi : αc i = 0 := ih (s - 1 - i.val) (by omega) i rfl
              rw [hαi, zero_mul]
          rw [hβ0, zero_mul]
      rw [hF_sum, add_zero] at hev
      linarith
  have hα_zero : ∀ j : Fin s, αc j = 0 := fun j ↦ hα_rev (s - 1 - j.val) j rfl
  have hβ_zero : ∀ F : ↥ℱ, βc F = 0 := fun F ↦ by
    rw [hβ_eq F]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hα_zero i, zero_mul]
  have hγ_zero : ∀ n : ℕ, ∀ H : ↥ℐ, #H.val = n → γc H = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro H₀ hH₀
      have hev := heval_all H₀.val
      have hα0 : ∑ i : Fin s, αc i * y i H₀.val = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hα_zero i, zero_mul]
      have hβ0 : ∑ F : ↥ℱ, βc F * f F H₀.val = 0 :=
        Finset.sum_eq_zero fun F _ ↦ by rw [hβ_zero F, zero_mul]
      rw [hα0, hβ0, zero_add, zero_add, Finset.sum_eq_single H₀] at hev
      · have hH₀_le : #H₀.val ≤ d - 1 := (mem_filter.mp H₀.property).2
        have hne : (#H₀.val : ℚ) - (d + 1 : ℚ) ≠ 0 := by
          refine sub_ne_zero.mpr ?_
          exact_mod_cast (by omega : #H₀.val ≠ d + 1)
        have hhH₀ : h H₀ H₀.val = (#H₀.val : ℚ) - (d + 1 : ℚ) := by simp [h, degDropPoly]
        exact (mul_eq_zero.mp (hhH₀ ▸ hev)).resolve_right hne
      · intro H _ hHH₀
        by_cases hsub : H.val ⊆ H₀.val
        · have hssub : H.val ⊂ H₀.val :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq ↦ hHH₀ (Subtype.ext hEq)⟩
          rw [ih #H.val (hH₀ ▸ card_lt_card hssub) H rfl, zero_mul]
        · simp [h, degDropPoly, hsub]
      · exact fun hm ↦ absurd (Finset.mem_univ H₀) hm
  rintro (i | F | H)
  · exact hα_zero i
  · exact hβ_zero F
  · exact hγ_zero #H.val H rfl

/-- **Chao–Xu–Yip–Zhang Multilinear Linear-Independence Inequality**: given a `(d + 1)`-uniform
family `ℱ` with forbidden subsets `B F ⊂ F` and `s` extra pairs `(Y i, Z i)` outside `ℱ`
satisfying `#(Y i) = d + 1`, `Z i ⊆ Y i`, `#(Z i) = d`, and conditions (1)–(3), we have
`#ℱ + s ≤ (Fintype.card α).choose d`. -/
theorem card_add_le_choose_of_sized_hasForbiddenSubset {d s : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized (d + 1)) {B : Finset α → Finset α}
    (hB : ∀ F ∈ ℱ, ℱ.HasForbiddenSubset F (B F)) {Y Z : Fin s → Finset α}
    (hY_notMem : ∀ i, Y i ∉ ℱ) (hY_card : ∀ i, #(Y i) = d + 1)
    (hZ_sub : ∀ i, Z i ⊆ Y i) (hZ_card : ∀ i, #(Z i) = d)
    (h1 : ∀ i, ∀ F ∈ ℱ, Z i ≠ B F)
    (h2 : ∀ i j, i ≠ j → ¬ (Z i ⊆ Y j))
    (h3 : ∀ i j : Fin s, i < j → ∀ F ∈ ℱ, ¬ (F ∩ Y i = Z i ∧ F ∩ Y j = B F)) :
    #ℱ + s ≤ (Fintype.card α).choose d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact card_add_le_choose_zero rfl hℱ hB hZ_card h1 h2
  let ℐ : Finset (Finset α) := {H : Finset α | #H ≤ d - 1}
  let v : Fin s ⊕ ↥ℱ ⊕ ↥ℐ → Finset α → ℚ :=
    Sum.elim (fun i ↦ - subsetMonomial ℚ (Z i))
      (Sum.elim (fun F ↦ forbiddenPoly F.val (B F.val)) (fun H ↦ degDropPoly d H.val))
  have hv_mem : ∀ x, v x ∈ multilinearSubmodule ℚ α d := by
    rintro (i | F | H)
    · exact neg_mem (subsetMonomial_mem_multilinearSubmodule (hZ_card i).le)
    · exact forbiddenPoly_mem_multilinearSubmodule (hℱ F.property) (hB F.val F.property).ssubset
    · exact degDropPoly_mem_multilinearSubmodule hd (mem_filter.mp H.property).2
  have hv_li : LinearIndependent ℚ v :=
    linearIndependent_multilinearInsertion hℱ hB hY_notMem hY_card hZ_sub hZ_card h1 h2 h3
  let g : Fin s ⊕ ↥ℱ ⊕ ↥ℐ → multilinearSubmodule ℚ α d := fun x ↦ ⟨v x, hv_mem x⟩
  have hg_li : LinearIndependent ℚ g := by
    rw [Fintype.linearIndependent_iff] at hv_li ⊢
    exact fun c hc i ↦ hv_li c (by simpa [g] using congr_arg Subtype.val hc) i
  have hcard_le := hg_li.fintype_card_le_finrank
  have hℐ : #ℐ = ∑ i ∈ range d, (Fintype.card α).choose i := by
    simpa [ℐ, Nat.sub_add_cancel hd] using card_filter_card_le_eq_sum_choose (α := α) (d - 1)
  rw [finrank_multilinearSubmodule, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_coe, Fintype.card_coe, hℐ, Finset.sum_range_succ] at hcard_le
  omega

/-- **Chao–Xu–Yip–Zhang Multilinear Insertion Corollary (`1 ≤ d`)**: replacing condition (2)
with the pairwise intersection bound `#(Y i ∩ Y j) ≤ d - 1` for `i ≠ j` gives
`#ℱ + s ≤ (Fintype.card α).choose d`. -/
theorem card_add_le_choose_of_sized_hasForbiddenSubset_of_card_inter_le {d s : ℕ} (hd : 1 ≤ d)
    {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized (d + 1))
    {B : Finset α → Finset α} (hB : ∀ F ∈ ℱ, ℱ.HasForbiddenSubset F (B F))
    {Y Z : Fin s → Finset α} (hY_notMem : ∀ i, Y i ∉ ℱ) (hY_card : ∀ i, #(Y i) = d + 1)
    (hZ_sub : ∀ i, Z i ⊆ Y i) (hZ_card : ∀ i, #(Z i) = d)
    (h1 : ∀ i, ∀ F ∈ ℱ, Z i ≠ B F)
    (h2 : ∀ i j, i ≠ j → #(Y i ∩ Y j) ≤ d - 1)
    (h3 : ∀ i j : Fin s, i < j → ∀ F ∈ ℱ, ¬ (F ∩ Y i = Z i ∧ F ∩ Y j = B F)) :
    #ℱ + s ≤ (Fintype.card α).choose d := by
  refine card_add_le_choose_of_sized_hasForbiddenSubset hℱ hB hY_notMem hY_card hZ_sub hZ_card h1
    (fun i j hij hsub ↦ ?_) h3
  have hle : #(Z i) ≤ #(Y i ∩ Y j) := card_le_card (subset_inter (hZ_sub i) hsub)
  have hinter := h2 i j hij
  rw [hZ_card i] at hle
  omega

/-- **Frankl–Pach Bound via Forbidden Subsets**: if `ℱ` is `(d + 1)`-uniform and every
`F ∈ ℱ` admits a forbidden subset in `ℱ`, then `#ℱ ≤ (Fintype.card α).choose d`. -/
theorem card_le_choose_of_sized_hasForbiddenSubset {d : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized (d + 1))
    (hforb : ∀ F ∈ ℱ, ∃ B, ℱ.HasForbiddenSubset F B) :
    #ℱ ≤ (Fintype.card α).choose d := by
  classical
  let B : Finset α → Finset α := fun F ↦ if hF : F ∈ ℱ then (hforb F hF).choose else ∅
  have hB : ∀ F ∈ ℱ, ℱ.HasForbiddenSubset F (B F) := fun F hF ↦ by
    simpa [B, hF] using (hforb F hF).choose_spec
  simpa using card_add_le_choose_of_sized_hasForbiddenSubset (s := 0) hℱ hB
    (Y := Fin.elim0) (Z := Fin.elim0)
    (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
    (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)

/-- If `ℱ` is `(d + 1)`-uniform and satisfies `HasForbiddenSubsetAt s` for some `s ≤ d`, then
`#ℱ ≤ (Fintype.card α).choose d`. -/
theorem card_le_choose_of_sized_hasForbiddenSubsetAt {d s : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized (d + 1)) (hs : s ≤ d) (hforb : ℱ.HasForbiddenSubsetAt s) :
    #ℱ ≤ (Fintype.card α).choose d :=
  card_le_choose_of_sized_hasForbiddenSubset hℱ
    (exists_hasForbiddenSubset_of_hasForbiddenSubsetAt hℱ hs hforb)

/-- **Frankl–Pach Theorem**: for every `d : ℕ`, any `(d + 1)`-uniform family `ℱ : Finset (Finset α)`
on a finite ground set `α` with `ℱ.vcDim ≤ d` satisfies `#ℱ ≤ (Fintype.card α).choose d`. -/
theorem card_le_choose_of_sized_vcDim_le {d : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized (d + 1)) (hvc : ℱ.vcDim ≤ d) :
    #ℱ ≤ (Fintype.card α).choose d :=
  card_le_choose_of_sized_hasForbiddenSubset hℱ
    (exists_hasForbiddenSubset_of_sized_vcDim_le hℱ hvc)

end MultilinearInsertion

section ClassicalHelper

/-- `[DecidableEq α]`-free Frankl–Pach forbidden-subset bound using `Set α` intersections
internally via `classical`. -/
theorem card_le_choose_of_sized_forall_exists_inter_coe_ne {α : Type*} [Fintype α] {d : ℕ}
    {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized (d + 1))
    (hforb : ∀ F ∈ ℱ, ∃ B ⊂ F, ∀ F' ∈ ℱ, (F' : Set α) ∩ (F : Set α) ≠ (B : Set α)) :
    #ℱ ≤ (Fintype.card α).choose d := by
  classical
  refine card_le_choose_of_sized_hasForbiddenSubset hℱ fun F hF ↦ ?_
  obtain ⟨B, hBF, hBne⟩ := hforb F hF
  refine ⟨B, hBF, fun F' hF' hFF' ↦ hBne F' hF' ?_⟩
  rw [← coe_inter, hFF']

end ClassicalHelper

/-! ### Uniform Erdős–Frankl–Pach conjecture, base case, and star attainment -/

section UniformErdosFranklPach

/-- The pointwise **Uniform Erdős–Frankl–Pach Conjecture** at `(n, d, s)`: whenever
`2 * (d + 1) ≤ n` and `s ≤ d`, every `(d + 1)`-uniform family `ℱ` on `Fin n` satisfying
`HasForbiddenSubsetAt s` has cardinality at most `(n - 1).choose d`. -/
def UniformErdosFranklPachConjectureAt (n d s : ℕ) : Prop :=
  2 * (d + 1) ≤ n → s ≤ d →
    ∀ ℱ : Finset (Finset (Fin n)), (ℱ : Set (Finset (Fin n))).Sized (d + 1) →
      ℱ.HasForbiddenSubsetAt s → #ℱ ≤ (n - 1).choose d

/-- Definitional unfolding of `Finset.UniformErdosFranklPachConjectureAt`. -/
theorem uniformErdosFranklPachConjectureAt_def (n d s : ℕ) :
    UniformErdosFranklPachConjectureAt n d s =
      (2 * (d + 1) ≤ n → s ≤ d →
        ∀ ℱ : Finset (Finset (Fin n)), (ℱ : Set (Finset (Fin n))).Sized (d + 1) →
          ℱ.HasForbiddenSubsetAt s → #ℱ ≤ (n - 1).choose d) := rfl

/-- Characterization of `Finset.UniformErdosFranklPachConjectureAt` with `HasForbiddenSubsetAt s`
expanded explicitly. -/
theorem uniformErdosFranklPachConjectureAt_iff (n d s : ℕ) :
    UniformErdosFranklPachConjectureAt n d s ↔
      2 * (d + 1) ≤ n → s ≤ d →
        ∀ ℱ : Finset (Finset (Fin n)), (ℱ : Set (Finset (Fin n))).Sized (d + 1) →
          (∀ F ∈ ℱ, ∃ B ⊆ F, #B = s ∧ ∀ F' ∈ ℱ, F ∩ F' ≠ B) → #ℱ ≤ (n - 1).choose d := by
  simp only [uniformErdosFranklPachConjectureAt_def, hasForbiddenSubsetAt_iff]

/-- The **Uniform Erdős–Frankl–Pach Conjecture** (Chao–Xu–Yip–Zhang, 2025):
`UniformErdosFranklPachConjectureAt n d s` holds for all `n d s : ℕ`. -/
def UniformErdosFranklPachConjecture : Prop :=
  ∀ n d s : ℕ, UniformErdosFranklPachConjectureAt n d s

/-- Definitional unfolding of `Finset.UniformErdosFranklPachConjecture`. -/
theorem uniformErdosFranklPachConjecture_def :
    UniformErdosFranklPachConjecture =
      (∀ n d s : ℕ, UniformErdosFranklPachConjectureAt n d s) := rfl

/-- Expanded characterization of `Finset.UniformErdosFranklPachConjecture`. -/
theorem uniformErdosFranklPachConjecture_iff :
    UniformErdosFranklPachConjecture ↔
      ∀ n d s : ℕ, 2 * (d + 1) ≤ n → s ≤ d →
        ∀ ℱ : Finset (Finset (Fin n)), (ℱ : Set (Finset (Fin n))).Sized (d + 1) →
          ℱ.HasForbiddenSubsetAt s → #ℱ ≤ (n - 1).choose d := Iff.rfl

private theorem hasForbiddenSubsetAt_image_equiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) {ℱ : Finset (Finset α)} {s : ℕ} (h : ℱ.HasForbiddenSubsetAt s) :
    (ℱ.image (Finset.map e.toEmbedding)).HasForbiddenSubsetAt s := by
  intro F' hF'
  obtain ⟨F, hF, rfl⟩ := mem_image.mp hF'
  obtain ⟨B, hBF, hBcard, hBne⟩ := h F hF
  refine ⟨B.map e.toEmbedding, map_subset_map.mpr hBF, ?_, ?_⟩
  · rwa [card_map]
  · intro G' hG'
    obtain ⟨G, hG, rfl⟩ := mem_image.mp hG'
    rw [← map_inter]
    intro hEq
    exact hBne G hG (map_injective e.toEmbedding hEq)

/-- Equivalence between `UniformErdosFranklPachConjectureAt n d s` on `Fin n` and the same bound
on any finite ground type `α` of cardinality `n`. -/
theorem uniformErdosFranklPachConjectureAt_iff_fintype {α : Type*} [Fintype α] [DecidableEq α]
    {n d s : ℕ} (hn : Fintype.card α = n) :
    UniformErdosFranklPachConjectureAt n d s ↔
      (2 * (d + 1) ≤ Fintype.card α → s ≤ d →
        ∀ ℱ : Finset (Finset α), (ℱ : Set (Finset α)).Sized (d + 1) →
          ℱ.HasForbiddenSubsetAt s → #ℱ ≤ (Fintype.card α - 1).choose d) := by
  let e : α ≃ Fin n := Fintype.equivFinOfCardEq hn
  refine ⟨fun h h2d hs ℱ hℱ hforb ↦ ?_, fun h h2d hs ℱ hℱ hforb ↦ ?_⟩
  · let ℱ' : Finset (Finset (Fin n)) := ℱ.image (Finset.map e.toEmbedding)
    have hcard : #ℱ' = #ℱ := card_image_of_injective ℱ (map_injective e.toEmbedding)
    have hℱ' : (ℱ' : Set (Finset (Fin n))).Sized (d + 1) := by
      intro F' hF'
      obtain ⟨F, hF, rfl⟩ := mem_image.mp hF'
      rw [card_map, hℱ hF]
    have hforb' := hasForbiddenSubsetAt_image_equiv e hforb
    simpa [← hcard, hn] using h (hn ▸ h2d) hs ℱ' hℱ' hforb'
  · let ℱ' : Finset (Finset α) := ℱ.image (Finset.map e.symm.toEmbedding)
    have hcard : #ℱ' = #ℱ := card_image_of_injective ℱ (map_injective e.symm.toEmbedding)
    have hℱ' : (ℱ' : Set (Finset α)).Sized (d + 1) := by
      intro F' hF'
      obtain ⟨F, hF, rfl⟩ := mem_image.mp hF'
      rw [card_map, hℱ hF]
    have hforb' := hasForbiddenSubsetAt_image_equiv e.symm hforb
    simpa [← hcard, hn] using h (hn ▸ h2d) hs ℱ' hℱ' hforb'

/-- Conditional transfer of `UniformErdosFranklPachConjectureAt` to any finite type `α`. -/
theorem card_le_choose_pred_of_uniformErdosFranklPachConjectureAt {α : Type*} [Fintype α]
    [DecidableEq α] {d s : ℕ}
    (hconj : UniformErdosFranklPachConjectureAt (Fintype.card α) d s)
    (h2d : 2 * (d + 1) ≤ Fintype.card α) (hs : s ≤ d) {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized (d + 1)) (hforb : ℱ.HasForbiddenSubsetAt s) :
    #ℱ ≤ (Fintype.card α - 1).choose d :=
  (uniformErdosFranklPachConjectureAt_iff_fintype rfl).mp hconj h2d hs ℱ hℱ hforb

/-- **Unconditional `s = 0` Base Case**: `UniformErdosFranklPachConjectureAt n d 0` holds
unconditionally for all `n d : ℕ` by the Erdős–Ko–Rado theorem. -/
theorem uniformErdosFranklPachConjectureAt_zero (n d : ℕ) :
    UniformErdosFranklPachConjectureAt n d 0 := by
  intro h2d _ ℱ hℱ hforb
  have hint := hasForbiddenSubsetAt_zero_iff_intersecting.mp hforb
  simpa using card_le_choose_pred_of_sized_intersecting (Nat.succ_pos d) (by simpa using h2d)
    hℱ hint

/-- Every `(d + 1)`-uniform star family `starFamily x₀ (d + 1)` satisfies
`HasForbiddenSubsetAt s` for every `s ≤ d`. -/
theorem hasForbiddenSubsetAt_starFamily {α : Type*} [Fintype α] [DecidableEq α] (x₀ : α)
    {d s : ℕ} (hs : s ≤ d) :
    (starFamily x₀ (d + 1)).HasForbiddenSubsetAt s := by
  intro F hF
  rw [mem_starFamily] at hF
  have hcard_erase : #(F.erase x₀) = d := by
    rw [card_erase_of_mem hF.2, hF.1]
    simp
  obtain ⟨B, hBsub, hBcard⟩ := exists_subset_card_eq (hcard_erase ▸ hs)
  refine ⟨B, hBsub.trans (erase_subset x₀ F), hBcard, fun F' hF' hFF' ↦ ?_⟩
  rw [mem_starFamily] at hF'
  have hx₀_inter : x₀ ∈ F ∩ F' := mem_inter.mpr ⟨hF.2, hF'.2⟩
  have hx₀_notMem : x₀ ∉ B := fun hx₀B ↦ (mem_erase.mp (hBsub hx₀B)).1 rfl
  exact hx₀_notMem (hFF' ▸ hx₀_inter)

/-- The VC-dimension of any `(d + 1)`-uniform star family `starFamily x₀ (d + 1)` is at most
`d`. -/
theorem vcDim_starFamily_le {α : Type*} [Fintype α] [DecidableEq α] (x₀ : α) (d : ℕ) :
    (starFamily x₀ (d + 1)).vcDim ≤ d := by
  rw [vcDim]
  refine Finset.sup_le fun S hS ↦ ?_
  rw [mem_shatterer] at hS
  have hx₀S : x₀ ∉ S := fun hx₀ ↦ by
    obtain ⟨F, hF, hSF⟩ := hS (empty_subset S)
    rw [mem_starFamily] at hF
    have : x₀ ∈ S ∩ F := mem_inter.mpr ⟨hx₀, hF.2⟩
    rw [hSF] at this
    exact notMem_empty x₀ this
  obtain ⟨F, hF, hSF⟩ := hS.exists_superset
  rw [mem_starFamily] at hF
  have hSub : S ⊆ F.erase x₀ := subset_erase.mpr ⟨hSF, hx₀S⟩
  have hle := card_le_card hSub
  rw [card_erase_of_mem hF.2, hF.1] at hle
  omega

/-- **Star Attainment**: on any nonempty finite type `α` and any `s ≤ d`, `starFamily x₀ (d + 1)`
is a `(d + 1)`-uniform family satisfying `HasForbiddenSubsetAt s` and `vcDim ≤ d` of exact
cardinality `(Fintype.card α - 1).choose d`. -/
theorem exists_sized_hasForbiddenSubsetAt_card_eq_choose_pred {α : Type*} [Fintype α]
    [DecidableEq α] [Nonempty α] {d s : ℕ} (hs : s ≤ d) :
    ∃ ℱ : Finset (Finset α),
      (ℱ : Set (Finset α)).Sized (d + 1) ∧
      ℱ.HasForbiddenSubsetAt s ∧
      ℱ.vcDim ≤ d ∧
      #ℱ = (Fintype.card α - 1).choose d := by
  obtain ⟨x₀⟩ := ‹Nonempty α›
  exact ⟨starFamily x₀ (d + 1), sized_starFamily x₀ (d + 1),
    hasForbiddenSubsetAt_starFamily x₀ hs, vcDim_starFamily_le x₀ d,
    by simpa using card_starFamily x₀ (Nat.succ_pos d)⟩

end UniformErdosFranklPach

/-! ### Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` positive, negative, and separation witnesses on `Fin 4` at `d = 1`:
1. `starFamily 0 2` is `2`-uniform, satisfies `HasForbiddenSubsetAt 0`, `HasForbiddenSubsetAt 1`,
   and `vcDim ≤ 1`, and has cardinality `3 = (4 - 1).choose 1`.
2. The `4`-cycle `{{0, 1}, {1, 2}, {2, 3}, {3, 0}}` is `2`-uniform of cardinality `4 = 4.choose 1`,
   shatters `{0, 1}` (hence has `vcDim = 2 > 1` and admits no forbidden subset at `{0, 1}`).
3. The triangle `{{0, 1}, {0, 2}, {1, 2}}` satisfies `vcDim ≤ 1` and `HasForbiddenSubsetAt 0`,
   yet fails `HasForbiddenSubsetAt 1`. -/
theorem exists_nontrivial_hasForbiddenSubset_witnesses_fin_four :
    let 𝒮 : Finset (Finset (Fin 4)) := starFamily 0 2
    let 𝒞 : Finset (Finset (Fin 4)) := {{0, 1}, {1, 2}, {2, 3}, {3, 0}}
    let 𝒯 : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {1, 2}}
    Nontrivial (Fin 4) ∧
      (𝒮 : Set (Finset (Fin 4))).Sized 2 ∧
      𝒮.HasForbiddenSubsetAt 0 ∧
      𝒮.HasForbiddenSubsetAt 1 ∧
      𝒮.vcDim ≤ 1 ∧
      #𝒮 = 3 ∧
      (𝒞 : Set (Finset (Fin 4))).Sized 2 ∧
      𝒞.Shatters {0, 1} ∧
      1 < 𝒞.vcDim ∧
      (¬ ∃ B, 𝒞.HasForbiddenSubset {0, 1} B) ∧
      (𝒯 : Set (Finset (Fin 4))).Sized 2 ∧
      𝒯.vcDim ≤ 1 ∧
      𝒯.HasForbiddenSubsetAt 0 ∧
      ¬ 𝒯.HasForbiddenSubsetAt 1 := by
  dsimp only
  refine ⟨inferInstance, sized_starFamily 0 2, hasForbiddenSubsetAt_starFamily 0 (by omega),
    hasForbiddenSubsetAt_starFamily 0 (by omega), vcDim_starFamily_le 0 1, by decide, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · change ∀ A ∈ ({{0, 1}, {1, 2}, {2, 3}, {3, 0}} : Finset (Finset (Fin 4))), #A = 2
    decide
  · decide
  · have hsh : ({0, 1} : Finset (Fin 4)).card ≤
        ({{0, 1}, {1, 2}, {2, 3}, {3, 0}} : Finset (Finset (Fin 4))).vcDim :=
      (by decide : ({{0, 1}, {1, 2}, {2, 3}, {3, 0}} : Finset (Finset (Fin 4))).Shatters
        {0, 1}).card_le_vcDim
    have hcard : #({0, 1} : Finset (Fin 4)) = 2 := by decide
    omega
  · rintro ⟨B, hB⟩
    exact hB.not_shatters (by decide)
  · change ∀ A ∈ ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 4))), #A = 2
    decide
  · decide
  · rw [hasForbiddenSubsetAt_zero_iff_intersecting]
    change ∀ A ∈ ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 4))),
      ∀ B ∈ ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 4))), ¬ Disjoint A B
    decide
  · rw [hasForbiddenSubsetAt_iff]
    decide

/-- Sharpness of the `2 * (d + 1) ≤ n` threshold in `UniformErdosFranklPachConjectureAt`: on the
nontrivial ground set `Fin 3` (`3 < 2 * 2`) with `d = 1`, the triangle `{{0, 1}, {0, 2}, {1, 2}}`
is `2`-uniform, satisfies `HasForbiddenSubsetAt 0` and `vcDim ≤ 1`, attains the Frankl–Pach
bound `3 = 3.choose 1`, and strictly exceeds `(3 - 1).choose 1 = 2`. -/
theorem exists_nontrivial_franklPach_sharpness_fin_three :
    let ℱ : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}, {1, 2}}
    Nontrivial (Fin 3) ∧
      (ℱ : Set (Finset (Fin 3))).Sized 2 ∧
      ℱ.HasForbiddenSubsetAt 0 ∧
      ℱ.vcDim ≤ 1 ∧
      #ℱ = (Fintype.card (Fin 3)).choose 1 ∧
      (Fintype.card (Fin 3) - 1).choose 1 < #ℱ := by
  dsimp only
  refine ⟨inferInstance, ?_, ?_, by decide, by decide, by decide⟩
  · change ∀ A ∈ ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 3))), #A = 2
    decide
  · rw [hasForbiddenSubsetAt_zero_iff_intersecting]
    change ∀ A ∈ ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 3))),
      ∀ B ∈ ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 3))), ¬ Disjoint A B
    decide

/-- Equality witness for the Chao–Xu–Yip–Zhang multilinear insertion inequality on `Fin 4` at
`d = 1`: `ℱ = starFamily 0 2` (`#ℱ = 3`) with `s = 1`, `Y 0 = {1, 2}`, and `Z 0 = {1}` attains
`#ℱ + 1 = 4 = (Fintype.card (Fin 4)).choose 1`. -/
theorem exists_nontrivial_claim_li_equality_fin_four :
    Nontrivial (Fin 4) ∧
      #((starFamily (0 : Fin 4) 2)) + 1 = (Fintype.card (Fin 4)).choose 1 ∧
      ∃ (B : Finset (Fin 4) → Finset (Fin 4)) (Y Z : Fin 1 → Finset (Fin 4)),
        (∀ F ∈ starFamily (0 : Fin 4) 2, (starFamily (0 : Fin 4) 2).HasForbiddenSubset F (B F)) ∧
        (∀ i, Y i ∉ starFamily (0 : Fin 4) 2 ∧ #(Y i) = 2 ∧ Z i ⊆ Y i ∧ #(Z i) = 1) ∧
        (∀ i, ∀ F ∈ starFamily (0 : Fin 4) 2, Z i ≠ B F) ∧
        (∀ i j, i ≠ j → #(Y i ∩ Y j) ≤ 0) ∧
        (∀ i j : Fin 1, i < j → ∀ F ∈ starFamily (0 : Fin 4) 2,
          ¬ (F ∩ Y i = Z i ∧ F ∩ Y j = B F)) := by
  refine ⟨inferInstance, by decide, fun _ ↦ ∅, fun _ ↦ {1, 2}, fun _ ↦ {1}, ?_, ?_, ?_, ?_, ?_⟩
  · intro F hF
    rw [mem_starFamily] at hF
    refine ⟨ssubset_iff_subset_ne.mpr ⟨empty_subset F, fun hEq ↦ ?_⟩, fun F' hF' hFF' ↦ ?_⟩
    · have hcard := congrArg Finset.card hEq
      rw [card_empty, hF.1] at hcard
      omega
    · rw [mem_starFamily] at hF'
      have hx₀ : (0 : Fin 4) ∈ F' ∩ F := mem_inter.mpr ⟨hF'.2, hF.2⟩
      rw [hFF'] at hx₀
      exact notMem_empty 0 hx₀
  · intro i
    fin_cases i
    refine ⟨?_, by decide, by decide, by decide⟩
    rw [mem_starFamily]
    decide
  · intro i F _ hEq
    simp at hEq
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  · intro i j hij
    exact absurd hij (by omega)

end Witnesses

end Finset
