module

public import PaperLib.Optimization.Combinatorial.Submodular
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Hereditary Independence Families, $k$-Boundedness, and Prefix Charging

This module develops the combinatorial theory of hereditary independence families on finite subsets
of an arbitrary ground type `E`, inclusion-maximal bases inside finite restrictions, $k$-bounded
independence families ($k$-systems), canonical instantiations from cardinality constraints,
matroids, and matroid intersections, sharpness on `Fin 3`, and Jenkyns' deterministic prefix-chain
charging inequality:

1. **Hereditary families and bases (`IsHereditaryFamily`, `IsBaseOf`)**: empty-set membership and
   downward closure, single-element non-extendability characterization
   (`IsBaseOf.insert_notMem`, `IsHereditaryFamily.isBaseOf_of_forall_insert_notMem`,
   `IsHereditaryFamily.isBaseOf_iff_forall_insert_notMem`), and base extension
   `IsHereditaryFamily.exists_isBaseOf_superset`.
2. **$k$-Bounded independence families (`IsKIndepFamily`)**: base-cardinality ratio bound
   `B₁.card ≤ k * B₂.card`, parameter monotonicity `IsKIndepFamily.mono`, and real-ratio
   characterization `isKIndepFamily_iff_div_le`.
3. **Canonical families and sharpness**: uniform cardinality caps (`isKIndepFamily_cardLe`),
   matroids (`isKIndepFamily_matroid`), $k$-matroid intersections (`isKIndepFamily_iInter_matroid`),
   and the star-complement witness `starTwoFamilyFinThree` on `Fin 3` separating $k = 2$ from
   $k = 1$.
4. **Jenkyns' prefix-chain charging (`IsKIndepFamily.sum_le_mul_sum_of_prefix_chain`)**: charging
   weights of an independent set `Q` blocked by `V (Fin.last m)` against an antitone nonnegative
   threshold profile `α : Fin m → ℝ` along a prefix chain `V : Fin (m + 1) → Finset E` with
   `(V t).card ≤ t.val`.

## Main declarations

* `AdaptiveSubmodular.IsHereditaryFamily`, `AdaptiveSubmodular.IsBaseOf`,
  `AdaptiveSubmodular.IsBaseOf.insert_notMem`,
  `AdaptiveSubmodular.IsHereditaryFamily.isBaseOf_of_forall_insert_notMem`,
  `AdaptiveSubmodular.IsHereditaryFamily.isBaseOf_iff_forall_insert_notMem`,
  `AdaptiveSubmodular.IsHereditaryFamily.exists_isBaseOf_superset`,
  `AdaptiveSubmodular.IsHereditaryFamily.exists_isBaseOf`.
* `AdaptiveSubmodular.IsKIndepFamily`, `AdaptiveSubmodular.IsKIndepFamily.mono`,
  `AdaptiveSubmodular.isKIndepFamily_iff_div_le`.
* `AdaptiveSubmodular.isKIndepFamily_cardLe`, `AdaptiveSubmodular.isKIndepFamily_matroid`,
  `AdaptiveSubmodular.isKIndepFamily_iInter_matroid`.
* `AdaptiveSubmodular.starTwoFamilyFinThree`,
  `AdaptiveSubmodular.isKIndepFamily_two_starTwoFamilyFinThree`,
  `AdaptiveSubmodular.not_isKIndepFamily_one_starTwoFamilyFinThree`.
* `AdaptiveSubmodular.IsKIndepFamily.sum_le_mul_sum_of_prefix_chain`.

## References

* Shaojie Tang, *Beyond Pointwise Submodularity: Non-Monotone Adaptive Submodular Maximization
  subject to Knapsack and $k$-System Constraints*, arXiv:2104.04853 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace AdaptiveSubmodular

/-! ### Hereditary independence families and bases of finite restrictions -/

section HereditaryAndBases
variable {E : Type*}

/-- A family `ℐ` of finite subsets of `E` is a *hereditary independence family* if `∅ ∈ ℐ` and `ℐ`
is downward-closed under subset inclusion (`B ⊆ A → A ∈ ℐ → B ∈ ℐ`). -/
def IsHereditaryFamily (ℐ : Set (Finset E)) : Prop :=
  ∅ ∈ ℐ ∧ ∀ ⦃A B : Finset E⦄, B ⊆ A → A ∈ ℐ → B ∈ ℐ

/-- Definitional equality for `IsHereditaryFamily`. -/
theorem isHereditaryFamily_def (ℐ : Set (Finset E)) :
    IsHereditaryFamily ℐ = (∅ ∈ ℐ ∧ ∀ ⦃A B : Finset E⦄, B ⊆ A → A ∈ ℐ → B ∈ ℐ) := rfl

@[simp, grind =]
theorem isHereditaryFamily_iff {ℐ : Set (Finset E)} :
    IsHereditaryFamily ℐ ↔ ∅ ∈ ℐ ∧ ∀ ⦃A B : Finset E⦄, B ⊆ A → A ∈ ℐ → B ∈ ℐ := Iff.rfl

/-- Every hereditary independence family contains the empty set `∅`. -/
theorem IsHereditaryFamily.empty_mem {ℐ : Set (Finset E)} (hℐ : IsHereditaryFamily ℐ) :
    ∅ ∈ ℐ := hℐ.1

/-- Downward closure of a hereditary independence family under finite-subset inclusion `B ⊆ A`. -/
theorem IsHereditaryFamily.subset {ℐ : Set (Finset E)} (hℐ : IsHereditaryFamily ℐ)
    {A B : Finset E} (hBA : B ⊆ A) (hA : A ∈ ℐ) : B ∈ ℐ :=
  hℐ.2 hBA hA

/-- A finite subset `B` is a *base* of `R` in `ℐ` if `B` is inclusion-maximal among members of `ℐ`
contained in `R`. -/
def IsBaseOf (ℐ : Set (Finset E)) (R B : Finset E) : Prop :=
  Maximal (fun A ↦ A ∈ ℐ ∧ A ⊆ R) B

/-- Definitional equality for `IsBaseOf`. -/
theorem isBaseOf_def (ℐ : Set (Finset E)) (R B : Finset E) :
    IsBaseOf ℐ R B = Maximal (fun A ↦ A ∈ ℐ ∧ A ⊆ R) B := rfl

@[simp, grind =]
theorem isBaseOf_iff {ℐ : Set (Finset E)} {R B : Finset E} :
    IsBaseOf ℐ R B ↔ B ∈ ℐ ∧ B ⊆ R ∧ ∀ A ∈ ℐ, A ⊆ R → B ⊆ A → B = A := by
  rw [isBaseOf_def, Maximal]
  exact ⟨fun ⟨⟨hB, hBR⟩, hmax⟩ ↦
      ⟨hB, hBR, fun A hA hAR hBA ↦ Finset.Subset.antisymm hBA (hmax ⟨hA, hAR⟩ hBA)⟩,
    fun ⟨hB, hBR, hmax⟩ ↦
      ⟨⟨hB, hBR⟩, fun A ⟨hA, hAR⟩ hBA ↦ (hmax A hA hAR hBA).symm.subset⟩⟩

/-- Every base `B` of `R` in `ℐ` belongs to `ℐ`. -/
theorem IsBaseOf.mem {ℐ : Set (Finset E)} {R B : Finset E} (hB : IsBaseOf ℐ R B) : B ∈ ℐ :=
  hB.prop.1

/-- Every base `B` of `R` in `ℐ` is a subset of `R`. -/
theorem IsBaseOf.subset {ℐ : Set (Finset E)} {R B : Finset E} (hB : IsBaseOf ℐ R B) : B ⊆ R :=
  hB.prop.2

/-- Maximality of a base `B` of `R` in `ℐ`: any `A ∈ ℐ` with `A ⊆ R` and `B ⊆ A` equals `B`. -/
theorem IsBaseOf.eq_of_superset {ℐ : Set (Finset E)} {R B A : Finset E} (hB : IsBaseOf ℐ R B)
    (hA : A ∈ ℐ) (hAR : A ⊆ R) (hBA : B ⊆ A) : B = A :=
  (isBaseOf_iff.mp hB).2.2 A hA hAR hBA

/-- Single-element non-extendability of a base `B` of `R` in `ℐ`: for every `x ∈ R \ B`,
`insert x B ∉ ℐ`. -/
theorem IsBaseOf.insert_notMem [DecidableEq E] {ℐ : Set (Finset E)} {R B : Finset E}
    (hB : IsBaseOf ℐ R B) {x : E} (hxR : x ∈ R) (hxB : x ∉ B) : insert x B ∉ ℐ := fun hins ↦ by
  have heq := hB.eq_of_superset hins (Finset.insert_subset hxR hB.subset)
    (Finset.subset_insert x B)
  exact hxB (heq ▸ Finset.mem_insert_self x B)

/-- Single-element non-extendability criterion for bases in a hereditary family: if `B ∈ ℐ`,
`B ⊆ R`, and adjoining any element `x ∈ R \ B` leaves `ℐ`, then `B` is a base of `R` in `ℐ`. -/
theorem IsHereditaryFamily.isBaseOf_of_forall_insert_notMem [DecidableEq E] {ℐ : Set (Finset E)}
    (hℐ : IsHereditaryFamily ℐ) {R B : Finset E} (hB : B ∈ ℐ) (hBR : B ⊆ R)
    (hins : ∀ x ∈ R, x ∉ B → insert x B ∉ ℐ) : IsBaseOf ℐ R B := by
  rw [isBaseOf_iff]
  refine ⟨hB, hBR, fun A hA hAR hBA ↦ Finset.Subset.antisymm hBA fun x hxA ↦ ?_⟩
  by_contra hxB
  exact hins x (hAR hxA) hxB (hℐ.subset (Finset.insert_subset hxA hBA) hA)

/-- Single-element non-extendability characterization of bases in a hereditary family `ℐ`: `B` is a
base of `R` in `ℐ` if and only if `B ∈ ℐ`, `B ⊆ R`, and `insert x B ∉ ℐ` for all `x ∈ R \ B`. -/
theorem IsHereditaryFamily.isBaseOf_iff_forall_insert_notMem [DecidableEq E] {ℐ : Set (Finset E)}
    (hℐ : IsHereditaryFamily ℐ) {R B : Finset E} :
    IsBaseOf ℐ R B ↔ B ∈ ℐ ∧ B ⊆ R ∧ ∀ x ∈ R, x ∉ B → insert x B ∉ ℐ :=
  ⟨fun hB ↦ ⟨hB.mem, hB.subset, fun _ hxR hxB ↦ hB.insert_notMem hxR hxB⟩,
    fun ⟨hB, hBR, hins⟩ ↦ hℐ.isBaseOf_of_forall_insert_notMem hB hBR hins⟩

/-- In a hereditary family `ℐ`, every independent subset `A ∈ ℐ` contained in `R` extends to a base
`B` of `R` in `ℐ` with `A ⊆ B`. -/
theorem IsHereditaryFamily.exists_isBaseOf_superset {ℐ : Set (Finset E)}
    (hℐ : IsHereditaryFamily ℐ) {R A : Finset E} (hA : A ∈ ℐ) (hAR : A ⊆ R) :
    ∃ B, A ⊆ B ∧ IsBaseOf ℐ R B := by
  classical
  let 𝒮 : Finset (Finset E) := R.powerset.filter (fun B ↦ B ∈ ℐ ∧ A ⊆ B)
  have hA𝒮 : A ∈ 𝒮 := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAR, hA, Finset.Subset.refl A⟩
  obtain ⟨B, hB𝒮, hmax⟩ := 𝒮.exists_max_image Finset.card ⟨A, hA𝒮⟩
  rcases Finset.mem_filter.mp hB𝒮 with ⟨hBR_pow, hB, hAB⟩
  have hBR : B ⊆ R := Finset.mem_powerset.mp hBR_pow
  refine ⟨B, hAB, hℐ.isBaseOf_of_forall_insert_notMem hB hBR fun x hxR hxB hins ↦ ?_⟩
  have hins𝒮 : insert x B ∈ 𝒮 := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset hxR hBR), hins,
      hAB.trans (Finset.subset_insert x B)⟩
  have hle := hmax (insert x B) hins𝒮
  rw [Finset.card_insert_of_notMem hxB] at hle
  omega

/-- Every finite subset `R : Finset E` admits at least one base in a hereditary family `ℐ`. -/
theorem IsHereditaryFamily.exists_isBaseOf {ℐ : Set (Finset E)} (hℐ : IsHereditaryFamily ℐ)
    (R : Finset E) : ∃ B, IsBaseOf ℐ R B := by
  obtain ⟨B, _, hB⟩ := hℐ.exists_isBaseOf_superset hℐ.empty_mem (Finset.empty_subset R)
  exact ⟨B, hB⟩

end HereditaryAndBases

/-! ### $k$-Bounded independence families (`IsKIndepFamily`) -/

section KIndepFamily
variable {E : Type*}

/-- A family `ℐ` of finite subsets of `E` is a *`k`-bounded independence family* ($k$-system) if
`1 ≤ k`, `ℐ` is hereditary, and for every finite subset `R` and any two bases `B₁, B₂` of `R` in
`ℐ`, `B₁.card ≤ k * B₂.card`. -/
def IsKIndepFamily (k : ℕ) (ℐ : Set (Finset E)) : Prop :=
  1 ≤ k ∧ IsHereditaryFamily ℐ ∧
    ∀ ⦃R B₁ B₂ : Finset E⦄, IsBaseOf ℐ R B₁ → IsBaseOf ℐ R B₂ → B₁.card ≤ k * B₂.card

/-- Definitional equality for `IsKIndepFamily`. -/
theorem isKIndepFamily_def (k : ℕ) (ℐ : Set (Finset E)) :
    IsKIndepFamily k ℐ = (1 ≤ k ∧ IsHereditaryFamily ℐ ∧
      ∀ ⦃R B₁ B₂ : Finset E⦄, IsBaseOf ℐ R B₁ → IsBaseOf ℐ R B₂ → B₁.card ≤ k * B₂.card) := rfl

@[simp, grind =]
theorem isKIndepFamily_iff {k : ℕ} {ℐ : Set (Finset E)} :
    IsKIndepFamily k ℐ ↔ 1 ≤ k ∧ IsHereditaryFamily ℐ ∧
      ∀ ⦃R B₁ B₂ : Finset E⦄, IsBaseOf ℐ R B₁ → IsBaseOf ℐ R B₂ → B₁.card ≤ k * B₂.card := Iff.rfl

/-- The parameter `k` of a `k`-bounded independence family satisfies `1 ≤ k`. -/
theorem IsKIndepFamily.one_le {k : ℕ} {ℐ : Set (Finset E)} (hk : IsKIndepFamily k ℐ) : 1 ≤ k :=
  hk.1

/-- Every `k`-bounded independence family is hereditary. -/
theorem IsKIndepFamily.isHereditaryFamily {k : ℕ} {ℐ : Set (Finset E)}
    (hk : IsKIndepFamily k ℐ) : IsHereditaryFamily ℐ :=
  hk.2.1

/-- Base-cardinality bound `B₁.card ≤ k * B₂.card` for any two bases `B₁, B₂` of `R` in a
`k`-bounded independence family `ℐ`. -/
theorem IsKIndepFamily.card_le_mul_card {k : ℕ} {ℐ : Set (Finset E)} (hk : IsKIndepFamily k ℐ)
    {R B₁ B₂ : Finset E} (hB₁ : IsBaseOf ℐ R B₁) (hB₂ : IsBaseOf ℐ R B₂) :
    B₁.card ≤ k * B₂.card :=
  hk.2.2 hB₁ hB₂

/-- Monotonicity of `IsKIndepFamily` in the bound parameter `k ≤ k'`. -/
theorem IsKIndepFamily.mono {k k' : ℕ} {ℐ : Set (Finset E)} (hkk' : k ≤ k')
    (hk : IsKIndepFamily k ℐ) : IsKIndepFamily k' ℐ :=
  ⟨hk.one_le.trans hkk', hk.isHereditaryFamily, fun _ _ _ hB₁ hB₂ ↦
    (hk.card_le_mul_card hB₁ hB₂).trans (Nat.mul_le_mul_right _ hkk')⟩

/-- Real-ratio characterization of `IsKIndepFamily`: `(B₁.card : ℝ) / (B₂.card : ℝ) ≤ (k : ℝ)`
for all bases `B₁, B₂` of `R` whenever `B₂` is nonempty. -/
theorem isKIndepFamily_iff_div_le {k : ℕ} {ℐ : Set (Finset E)} :
    IsKIndepFamily k ℐ ↔ 1 ≤ k ∧ IsHereditaryFamily ℐ ∧
      ∀ ⦃R B₁ B₂ : Finset E⦄, IsBaseOf ℐ R B₁ → IsBaseOf ℐ R B₂ → B₂.Nonempty →
        (B₁.card : ℝ) / (B₂.card : ℝ) ≤ (k : ℝ) := by
  rw [isKIndepFamily_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h R B₁ B₂ hB₁ hB₂ hne ↦ ?_,
    fun h R B₁ B₂ hB₁ hB₂ ↦ ?_⟩
  · have hpos : (0 : ℝ) < (B₂.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
    rw [div_le_iff₀ hpos]
    exact_mod_cast h hB₁ hB₂
  · by_cases hne : B₂.Nonempty
    · have hpos : (0 : ℝ) < (B₂.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
      have hmul : (B₁.card : ℝ) ≤ (k : ℝ) * (B₂.card : ℝ) :=
        (div_le_iff₀ hpos).mp (h hB₁ hB₂ hne)
      exact_mod_cast hmul
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      have hB₁_empty : ∅ = B₁ := hB₂.eq_of_superset hB₁.mem hB₁.subset (Finset.empty_subset B₁)
      simp [← hB₁_empty]

end KIndepFamily

/-! ### Canonical $k$-bounded families and `Fin 3` sharpness witness -/

section ExamplesAndSharpness

/-- Uniform cardinality constraint `{S : Finset E | S.card ≤ r}` is a `1`-bounded independence
family for every `r : ℕ`. -/
theorem isKIndepFamily_cardLe {E : Type*} (r : ℕ) :
    IsKIndepFamily 1 {S : Finset E | S.card ≤ r} := by
  refine ⟨le_rfl, ⟨by simp, fun A B hBA hA ↦ (Finset.card_le_card hBA).trans hA⟩,
    fun R B₁ B₂ hB₁ hB₂ ↦ ?_⟩
  classical
  rw [one_mul]
  by_contra! hlt
  have hnot_sub : ¬ B₁ ⊆ B₂ := fun hsub ↦ (Finset.card_le_card hsub).not_gt hlt
  obtain ⟨x, hx₁, hx₂⟩ := Finset.not_subset.mp hnot_sub
  have hins_mem : (insert x B₂).card ≤ r := by
    rw [Finset.card_insert_of_notMem hx₂]
    exact Nat.succ_le_of_lt (hlt.trans_le hB₁.mem)
  have heq := hB₂.eq_of_superset hins_mem (Finset.insert_subset (hB₁.subset hx₁) hB₂.subset)
    (Finset.subset_insert x B₂)
  exact hx₂ (heq ▸ Finset.mem_insert_self x B₂)

private lemma finsetRk_union_eq_card_of_forall_insert_not_indep {E : Type*} [DecidableEq E]
    (M : Matroid E) {B C : Finset E} (hB : M.Indep (B : Set E))
    (hC : ∀ x ∈ C, x ∉ B → ¬ M.Indep ((insert x B : Finset E) : Set E)) :
    M.finsetRk (B ∪ C) = B.card := by
  have heq : M.finsetRk B = M.finsetRk (B ∪ C) := by
    refine M.finsetRk_eq_of_forall_insert_le Finset.subset_union_left fun x hx ↦ ?_
    rcases Finset.mem_sdiff.mp hx with ⟨hxBC, hxB⟩
    have hxC : x ∈ C := (Finset.mem_union.mp hxBC).resolve_left hxB
    have hne : M.finsetRk (insert x B) ≠ (insert x B).card :=
      mt (M.indep_coe_finset_iff_finsetRk_eq_card (insert x B)).mpr (hC x hxC hxB)
    have hle : M.finsetRk (insert x B) ≤ (insert x B).card := M.finsetRk_le_card (insert x B)
    rw [Finset.card_insert_of_notMem hxB] at hne hle
    rw [hB.finsetRk_eq_card]
    omega
  exact heq.symm.trans hB.finsetRk_eq_card

/-- For `1 ≤ k` and any `k` matroids `M : Fin k → Matroid E`, the common finite independent family
`{S : Finset E | ∀ i, (M i).Indep (S : Set E)}` is a `k`-bounded independence family. -/
theorem isKIndepFamily_iInter_matroid {E : Type*} {k : ℕ} (hk : 1 ≤ k) (M : Fin k → Matroid E) :
    IsKIndepFamily k {S : Finset E | ∀ i, (M i).Indep (S : Set E)} := by
  refine ⟨hk, ⟨fun i ↦ by simp,
    fun A B hBA hA i ↦ (hA i).subset (Finset.coe_subset.mpr hBA)⟩,
    fun R B₁ B₂ hB₁ hB₂ ↦ ?_⟩
  classical
  let C : Fin k → Finset E := fun i ↦
    (B₁ \ B₂).filter (fun x ↦ ¬ (M i).Indep ((insert x B₂ : Finset E) : Set E))
  have hcov : B₁ \ B₂ ⊆ Finset.univ.biUnion C := fun x hx ↦ by
    rcases Finset.mem_sdiff.mp hx with ⟨hx₁, hx₂⟩
    have hnot_all : ¬ ∀ i, (M i).Indep ((insert x B₂ : Finset E) : Set E) := fun hall ↦ by
      have heq := hB₂.eq_of_superset hall (Finset.insert_subset (hB₁.subset hx₁) hB₂.subset)
        (Finset.subset_insert x B₂)
      exact hx₂ (heq ▸ Finset.mem_insert_self x B₂)
    push Not at hnot_all
    obtain ⟨i, hi⟩ := hnot_all
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hx, hi⟩⟩
  have hC_card : ∀ i : Fin k, (C i).card ≤ (B₂ \ B₁).card := fun i ↦ by
    have hrk : (M i).finsetRk (B₂ ∪ C i) = B₂.card :=
      finsetRk_union_eq_card_of_forall_insert_not_indep (M i) (hB₂.mem i)
        fun x hxC _ ↦ (Finset.mem_filter.mp hxC).2
    have hind : (M i).Indep (((B₁ ∩ B₂) ∪ C i : Finset E) : Set E) := by
      refine (hB₁.mem i).subset (Finset.coe_subset.mpr (Finset.union_subset
        Finset.inter_subset_left fun x hxC ↦ ?_))
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxC).1).1
    have hsub : (B₁ ∩ B₂) ∪ C i ⊆ B₂ ∪ C i :=
      Finset.union_subset_union Finset.inter_subset_right (Finset.Subset.refl _)
    have hle : ((B₁ ∩ B₂) ∪ C i).card ≤ B₂.card :=
      (hind.card_le_finsetRk_of_subset hsub).trans_eq hrk
    have hdisj : Disjoint (B₁ ∩ B₂) (C i) := by
      refine Finset.disjoint_left.mpr fun x hx_inter hxC ↦ ?_
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxC).1).2
        (Finset.mem_inter.mp hx_inter).2
    rw [Finset.card_union_of_disjoint hdisj] at hle
    have hB₂_split : (B₁ ∩ B₂).card + (B₂ \ B₁).card = B₂.card := by
      rw [Finset.inter_comm, Finset.card_inter_add_card_sdiff]
    omega
  have hsdiff_le : (B₁ \ B₂).card ≤ k * (B₂ \ B₁).card := calc
    (B₁ \ B₂).card ≤ (Finset.univ.biUnion C).card := Finset.card_le_card hcov
    _ ≤ ∑ i : Fin k, (C i).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin k, (B₂ \ B₁).card := Finset.sum_le_sum fun i _ ↦ hC_card i
    _ = k * (B₂ \ B₁).card := by simp
  have hB₁_split : B₁.card = (B₁ ∩ B₂).card + (B₁ \ B₂).card :=
    (Finset.card_inter_add_card_sdiff B₁ B₂).symm
  have hB₂_split : B₂.card = (B₁ ∩ B₂).card + (B₂ \ B₁).card := by
    rw [Finset.inter_comm, Finset.card_inter_add_card_sdiff]
  have h_inter_le : (B₁ ∩ B₂).card ≤ k * (B₁ ∩ B₂).card :=
    Nat.le_mul_of_pos_left _ hk
  rw [hB₁_split, hB₂_split, mul_add]
  exact Nat.add_le_add h_inter_le hsdiff_le

/-- For any matroid `M : Matroid E`, its family of finite independent subsets
`{S : Finset E | M.Indep (S : Set E)}` is a `1`-bounded independence family. -/
theorem isKIndepFamily_matroid {E : Type*} (M : Matroid E) :
    IsKIndepFamily 1 {S : Finset E | M.Indep (S : Set E)} := by
  convert isKIndepFamily_iInter_matroid le_rfl (fun _ : Fin 1 ↦ M) using 1
  ext S; simp

/-- Three-element sharpness family on `Fin 3` whose nonempty maximal sets are `{0}` and `{1, 2}`
(independent sets of the two-leaf star centered at `0`). -/
def starTwoFamilyFinThree : Set (Finset (Fin 3)) :=
  {S | (0 : Fin 3) ∉ S ∨ S.card ≤ 1}

/-- Definitional equality for `starTwoFamilyFinThree`. -/
theorem starTwoFamilyFinThree_def :
    starTwoFamilyFinThree = {S : Finset (Fin 3) | (0 : Fin 3) ∉ S ∨ S.card ≤ 1} := rfl

@[simp, grind =]
theorem mem_starTwoFamilyFinThree_iff {S : Finset (Fin 3)} :
    S ∈ starTwoFamilyFinThree ↔ (0 : Fin 3) ∉ S ∨ S.card ≤ 1 := Iff.rfl

/-- `starTwoFamilyFinThree` is a hereditary independence family on `Fin 3`. -/
theorem isHereditaryFamily_starTwoFamilyFinThree : IsHereditaryFamily starTwoFamilyFinThree :=
  ⟨Or.inl (Finset.notMem_empty 0), fun _ _ hBA hA ↦
    hA.imp (fun h0 h0B ↦ h0 (hBA h0B)) fun hcard ↦ (Finset.card_le_card hBA).trans hcard⟩

/-- `starTwoFamilyFinThree` is a `2`-bounded independence family. -/
theorem isKIndepFamily_two_starTwoFamilyFinThree : IsKIndepFamily 2 starTwoFamilyFinThree := by
  refine ⟨by omega, isHereditaryFamily_starTwoFamilyFinThree, fun R B₁ B₂ hB₁ hB₂ ↦ ?_⟩
  have hB₁_le : B₁.card ≤ 2 := by
    rcases mem_starTwoFamilyFinThree_iff.mp hB₁.mem with h0 | hle
    · have hsub : B₁ ⊆ ({1, 2} : Finset (Fin 3)) := fun x hx ↦ by
        fin_cases x
        · exact False.elim (h0 hx)
        · decide
        · decide
      exact (Finset.card_le_card hsub).trans (by decide)
    · omega
  by_cases hne : B₂.Nonempty
  · have hpos : 1 ≤ B₂.card := hne.card_pos
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    have hB₁_empty : ∅ = B₁ := hB₂.eq_of_superset hB₁.mem hB₁.subset (Finset.empty_subset B₁)
    simp [← hB₁_empty]

/-- `starTwoFamilyFinThree` is not a `1`-bounded independence family
(`|{1, 2}| = 2 > 1 * |{0}|`). -/
theorem not_isKIndepFamily_one_starTwoFamilyFinThree :
    ¬ IsKIndepFamily 1 starTwoFamilyFinThree := by
  intro hk
  have hB₁ : IsBaseOf starTwoFamilyFinThree Finset.univ ({1, 2} : Finset (Fin 3)) :=
    isHereditaryFamily_starTwoFamilyFinThree.isBaseOf_of_forall_insert_notMem
      (by simp only [mem_starTwoFamilyFinThree_iff]; decide) (Finset.subset_univ _)
      (by simp only [mem_starTwoFamilyFinThree_iff]; decide)
  have hB₂ : IsBaseOf starTwoFamilyFinThree Finset.univ ({0} : Finset (Fin 3)) :=
    isHereditaryFamily_starTwoFamilyFinThree.isBaseOf_of_forall_insert_notMem
      (by simp only [mem_starTwoFamilyFinThree_iff]; decide) (Finset.subset_univ _)
      (by simp only [mem_starTwoFamilyFinThree_iff]; decide)
  have hle := hk.card_le_mul_card hB₁ hB₂
  revert hle
  decide

end ExamplesAndSharpness

/-! ### Jenkyns' deterministic prefix-chain charging inequality -/

section PrefixCharging

private noncomputable def blockedPrefix {E : Type*} [DecidableEq E] {m : ℕ} (ℐ : Set (Finset E))
    (V : Fin (m + 1) → Finset E) (Q : Finset E) (t : Fin (m + 1)) : Finset E :=
  @Finset.filter E (fun q ↦ insert q (V t) ∉ ℐ) (Classical.decPred _) Q

private lemma mem_blockedPrefix_iff {E : Type*} [DecidableEq E] {m : ℕ} {ℐ : Set (Finset E)}
    {V : Fin (m + 1) → Finset E} {Q : Finset E} {t : Fin (m + 1)} {q : E} :
    q ∈ blockedPrefix ℐ V Q t ↔ q ∈ Q ∧ insert q (V t) ∉ ℐ :=
  @Finset.mem_filter E (fun q ↦ insert q (V t) ∉ ℐ) (Classical.decPred _) Q q

private lemma blockedPrefix_zero {E : Type*} [DecidableEq E] {m : ℕ} {ℐ : Set (Finset E)}
    (hℐ : IsHereditaryFamily ℐ) {V : Fin (m + 1) → Finset E} (hV0 : V 0 = ∅) {Q : Finset E}
    (hQ_mem : Q ∈ ℐ) : blockedPrefix ℐ V Q 0 = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun q hq ↦ ?_
  rcases mem_blockedPrefix_iff.mp hq with ⟨hqQ, hnot⟩
  rw [hV0] at hnot
  exact hnot (hℐ.subset (Finset.insert_subset hqQ (Finset.empty_subset Q)) hQ_mem)

private lemma blockedPrefix_last {E : Type*} [DecidableEq E] {m : ℕ} {ℐ : Set (Finset E)}
    {V : Fin (m + 1) → Finset E} {Q : Finset E}
    (hQ_blocked : ∀ q ∈ Q, insert q (V (Fin.last m)) ∉ ℐ) :
    blockedPrefix ℐ V Q (Fin.last m) = Q := by
  ext q
  simp only [mem_blockedPrefix_iff, and_iff_left_iff_imp]
  exact hQ_blocked q

private lemma blockedPrefix_mono {E : Type*} [DecidableEq E] {m : ℕ} {ℐ : Set (Finset E)}
    (hℐ : IsHereditaryFamily ℐ) {V : Fin (m + 1) → Finset E} (hV_mono : Monotone V)
    (Q : Finset E) : Monotone (blockedPrefix ℐ V Q) := fun _ _ hst _ hq ↦ by
  rcases mem_blockedPrefix_iff.mp hq with ⟨hqQ, hnot⟩
  exact mem_blockedPrefix_iff.mpr ⟨hqQ, fun hins ↦
    hnot (hℐ.subset (Finset.insert_subset_insert _ (hV_mono hst)) hins)⟩

private lemma card_blockedPrefix_le {E : Type*} [DecidableEq E] {k m : ℕ} {ℐ : Set (Finset E)}
    (hk : IsKIndepFamily k ℐ) {V : Fin (m + 1) → Finset E} (hV_mono : Monotone V)
    (hV_card : ∀ t : Fin (m + 1), (V t).card ≤ t.val) (hVm_mem : V (Fin.last m) ∈ ℐ)
    {Q : Finset E} (hQ_mem : Q ∈ ℐ) (t : Fin (m + 1)) :
    (blockedPrefix ℐ V Q t).card ≤ k * t.val := by
  set Qt := blockedPrefix ℐ V Q t
  set R := V t ∪ Qt
  have hVt_mem : V t ∈ ℐ := hk.isHereditaryFamily.subset (hV_mono (Fin.le_last t)) hVm_mem
  have hVt_base : IsBaseOf ℐ R (V t) :=
    hk.isHereditaryFamily.isBaseOf_of_forall_insert_notMem hVt_mem Finset.subset_union_left
      fun x hxR hxVt ↦ (mem_blockedPrefix_iff.mp ((Finset.mem_union.mp hxR).resolve_left hxVt)).2
  have hQt_mem : Qt ∈ ℐ :=
    hk.isHereditaryFamily.subset (fun x hx ↦ (mem_blockedPrefix_iff.mp hx).1) hQ_mem
  obtain ⟨B₁, hQtB₁, hB₁_base⟩ :=
    hk.isHereditaryFamily.exists_isBaseOf_superset hQt_mem (Finset.subset_union_right : Qt ⊆ R)
  calc
    Qt.card ≤ B₁.card := Finset.card_le_card hQtB₁
    _ ≤ k * (V t).card := hk.card_le_mul_card hB₁_base hVt_base
    _ ≤ k * t.val := Nat.mul_le_mul_left k (hV_card t)

private lemma sum_sub_castSucc_eq {m : ℕ} (g : Fin (m + 1) → ℝ) :
    ∑ i : Fin m, (g i.succ - g i.castSucc) = g (Fin.last m) - g 0 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun t : Fin (n + 1) ↦ g t.castSucc)
    simp only [Fin.succ_castSucc] at hprev ⊢
    rw [hprev, Fin.succ_last, Fin.castSucc_zero]
    ring

private lemma abel_sum_diff_eq {n : ℕ} (c : Fin (n + 2) → ℝ) (hc0 : c 0 = 0)
    (α : Fin (n + 1) → ℝ) :
    ∑ i : Fin (n + 1), (c i.succ - c i.castSucc) * α i =
      c (Fin.last (n + 1)) * α (Fin.last n) +
        ∑ j : Fin n, c j.succ.castSucc * (α j.castSucc - α j.succ) := by
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_castSucc (f := fun i : Fin (n + 1) ↦ c i.succ * α i),
    Fin.sum_univ_succ (f := fun i : Fin (n + 1) ↦ c i.castSucc * α i)]
  simp only [Fin.succ_castSucc, Fin.succ_last, Fin.castSucc_zero, hc0, zero_mul, zero_add]
  have hcomb : (∑ j : Fin n, c j.succ.castSucc * α j.castSucc) -
      (∑ j : Fin n, c j.succ.castSucc * α j.succ) =
      ∑ j : Fin n, c j.succ.castSucc * (α j.castSucc - α j.succ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (mul_sub _ _ _).symm
  linarith

private lemma abel_sum_diff_le {m : ℕ} {c b : Fin (m + 1) → ℝ} {α : Fin m → ℝ}
    (hc0 : c 0 = 0) (hb0 : b 0 = 0) (hcb : ∀ t : Fin (m + 1), c t ≤ b t)
    (hα_anti : Antitone α) (hα_nonneg : ∀ i : Fin m, 0 ≤ α i) :
    ∑ i : Fin m, (c i.succ - c i.castSucc) * α i ≤
      ∑ i : Fin m, (b i.succ - b i.castSucc) * α i := by
  cases m with
  | zero => simp
  | succ n =>
    rw [abel_sum_diff_eq c hc0 α, abel_sum_diff_eq b hb0 α]
    refine add_le_add (mul_le_mul_of_nonneg_right (hcb _) (hα_nonneg _))
      (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hcb _) ?_)
    exact sub_nonneg.mpr (hα_anti (Fin.castSucc_le_succ j))

/-- **Jenkyns' Prefix-Chain Charging Inequality**: given a `k`-bounded independence family `ℐ`, a
monotone prefix chain `V : Fin (m + 1) → Finset E` with `V 0 = ∅`, `(V t).card ≤ t.val`, and
`V (Fin.last m) ∈ ℐ`, an antitone nonnegative profile `α : Fin m → ℝ`, and an independent set
`Q ∈ ℐ` blocked at `V (Fin.last m)` whose weights satisfy `w q ≤ α i` whenever
`insert q (V i.castSucc) ∈ ℐ`, the total weight over `Q` is at most `k * ∑ i : Fin m, α i`. -/
theorem IsKIndepFamily.sum_le_mul_sum_of_prefix_chain {E : Type*} [DecidableEq E] {k m : ℕ}
    {ℐ : Set (Finset E)} (hk : IsKIndepFamily k ℐ) {V : Fin (m + 1) → Finset E} {α : Fin m → ℝ}
    {Q : Finset E} {w : E → ℝ} (hV0 : V 0 = ∅) (hV_mono : Monotone V)
    (hV_card : ∀ t : Fin (m + 1), (V t).card ≤ t.val) (hVm_mem : V (Fin.last m) ∈ ℐ)
    (hα_anti : Antitone α) (hα_nonneg : ∀ i : Fin m, 0 ≤ α i) (hQ_mem : Q ∈ ℐ)
    (hQ_blocked : ∀ q ∈ Q, insert q (V (Fin.last m)) ∉ ℐ)
    (hw_le : ∀ (i : Fin m), ∀ q ∈ Q, insert q (V i.castSucc) ∈ ℐ → w q ≤ α i) :
    ∑ q ∈ Q, w q ≤ (k : ℝ) * ∑ i : Fin m, α i := by
  let Qt : Fin (m + 1) → Finset E := blockedPrefix ℐ V Q
  have hQt0 : Qt 0 = ∅ := blockedPrefix_zero hk.isHereditaryFamily hV0 hQ_mem
  have hQtm : Qt (Fin.last m) = Q := blockedPrefix_last hQ_blocked
  have hQt_mono : Monotone Qt := blockedPrefix_mono hk.isHereditaryFamily hV_mono Q
  have htele : ∑ q ∈ Q, w q = ∑ i : Fin m, (∑ q ∈ Qt i.succ, w q - ∑ q ∈ Qt i.castSucc, w q) := by
    have h := sum_sub_castSucc_eq (fun t : Fin (m + 1) ↦ ∑ q ∈ Qt t, w q)
    rw [hQtm, hQt0, Finset.sum_empty, sub_zero] at h
    exact h.symm
  have hslice : ∀ i : Fin m, ∑ q ∈ Qt i.succ, w q - ∑ q ∈ Qt i.castSucc, w q ≤
      (((Qt i.succ).card : ℝ) - ((Qt i.castSucc).card : ℝ)) * α i := fun i ↦ by
    have hsub : Qt i.castSucc ⊆ Qt i.succ := hQt_mono (Fin.castSucc_le_succ i)
    have hdiff_sum : ∑ q ∈ Qt i.succ, w q - ∑ q ∈ Qt i.castSucc, w q =
        ∑ q ∈ Qt i.succ \ Qt i.castSucc, w q := by
      linarith [Finset.sum_sdiff hsub (f := w)]
    rw [hdiff_sum]
    have hle_sum : ∑ q ∈ Qt i.succ \ Qt i.castSucc, w q ≤
        ∑ _ ∈ Qt i.succ \ Qt i.castSucc, α i := by
      refine Finset.sum_le_sum fun q hq ↦ ?_
      rcases Finset.mem_sdiff.mp hq with ⟨hq_succ, hq_not⟩
      have hqQ : q ∈ Q := (mem_blockedPrefix_iff.mp hq_succ).1
      have hins : insert q (V i.castSucc) ∈ ℐ := by
        by_contra hnot
        exact hq_not (mem_blockedPrefix_iff.mpr ⟨hqQ, hnot⟩)
      exact hw_le i q hqQ hins
    have hcard_cast : ((Qt i.succ \ Qt i.castSucc).card : ℝ) =
        ((Qt i.succ).card : ℝ) - ((Qt i.castSucc).card : ℝ) := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
        Nat.cast_sub (Finset.card_le_card hsub)]
    simpa [Finset.sum_const, nsmul_eq_mul, hcard_cast] using hle_sum
  let c : Fin (m + 1) → ℝ := fun t ↦ ((Qt t).card : ℝ)
  let b : Fin (m + 1) → ℝ := fun t ↦ (k : ℝ) * (t.val : ℝ)
  have hc0 : c 0 = 0 := by simp [c, hQt0]
  have hb0 : b 0 = 0 := by simp [b]
  have hcb : ∀ t : Fin (m + 1), c t ≤ b t := fun t ↦ by
    simpa [c, b] using
      (Nat.cast_le (α := ℝ)).mpr (card_blockedPrefix_le hk hV_mono hV_card hVm_mem hQ_mem t)
  have hbv : ∑ i : Fin m, (b i.succ - b i.castSucc) * α i = (k : ℝ) * ∑ i : Fin m, α i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [b, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  calc
    ∑ q ∈ Q, w q = ∑ i : Fin m, (∑ q ∈ Qt i.succ, w q - ∑ q ∈ Qt i.castSucc, w q) := htele
    _ ≤ ∑ i : Fin m, (c i.succ - c i.castSucc) * α i := Finset.sum_le_sum fun i _ ↦ hslice i
    _ ≤ ∑ i : Fin m, (b i.succ - b i.castSucc) * α i :=
      abel_sum_diff_le hc0 hb0 hcb hα_anti hα_nonneg
    _ = (k : ℝ) * ∑ i : Fin m, α i := hbv

end PrefixCharging

end AdaptiveSubmodular
