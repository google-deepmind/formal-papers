module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.Additive.Dissociation
public import Mathlib.Combinatorics.Additive.SubsetSum

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Additive Dimension and the Additive Span Inequality

This module develops the additive dimension `Finset.addDim` / `Multiset.addDim`, cardinality bounds
for Mathlib's `Finset.subsetSum` and `Multiset.subsetSumSpan`, and the support-compression upper
bound relating them over arbitrary abelian groups:

1. **Coefficient characterization of dissociation**: `addDissociated_iff_forall_coeff` characterizes
   `AddDissociated (S : Set G)` by the absence of nontrivial `{-1, 0, 1}` linear relations.
2. **Additive dimension**: `Finset.addDim S` (and `Multiset.addDim Z := Z.toFinset.addDim`) is the
   maximum cardinality of an additively dissociated subset of `S`. Any maximal dissociated subset
   `D ⊆ S` of size `S.addDim` spans `S` with `{-1, 0, 1}` coefficients
   (`Finset.subset_addSpan_of_addDim`, `Multiset.subset_addSpan_of_addDim`), and any multiset with
   distinct submultiset sums has no duplicates (`Multiset.nodup_of_addDissociated`).
3. **Subset-sum span**: Mathlib's `Finset.subsetSum S` and `Multiset.subsetSumSpan Z` collect all
   sums of sub(multi)sets, satisfying `2 ^ addDim ≤ #subsetSum ≤ 2 ^ card` (and `≤ 2 ^ (card - 1)`
   when `0` belongs to the (multi)set, with equality `2 ^ card` when dissociated).
4. **Support-compression and the additive span inequality**: for any finite family `z : ι → G` and
   cap `a : ℕ`, every tuple `k : ι → ℕ` with `∑ i, k i • z i = y` and `∑ i, k i ≤ a` minimizing
   `#(Finset.univ.filter fun i ↦ k i ≠ 0)` has duplicate-free, additively dissociated support
   (`Multiset.nodup_powerset_map_sum_of_min_support`). Thus every `y ∈ Z.subsetSumSpan` admits
   `y = ∑ g ∈ Z.toFinset, k g • g` with `∑ g ∈ Z.toFinset, k g ≤ Z.card` and dissociated support
   (`Multiset.exists_addDissociated_coeff_sum_eq`), yielding the binomial bound
   `#Z.subsetSumSpan ≤ Z.card.choose Z.addDim * (Z.card + Z.addDim).choose Z.addDim`
   (`Multiset.card_subsetSumSpan_le_choose_mul_choose`), the exponential bound
   `(#Z.subsetSumSpan : ℝ) ≤ (4 * (Z.card : ℝ) / (Z.addDim : ℝ)) ^ (2 * Z.addDim)`
   (`Multiset.card_subsetSumSpan_le_pow_addDim`), and the ratio-logarithm inequality
   `(Z.addDimRatio / (2 * (2 + Real.logb 2 Z.addDimRatio))) * Real.logb 2 #Z.subsetSumSpan ≤ Z.card`
   (`Multiset.addDimRatio_mul_logb_le_card`).
5. **Sharpness and non-vacuity witnesses**: `k` copies of each standard basis vector in `Fin d → ℤ`
   have additive dimension `d` and subset-sum span of cardinality `(k + 1) ^ d`, and `{1, 2} ⊆ ℤ`
   is dissociated whereas `{1, 2, 3} ⊆ ℤ` is not.

## Main declarations

* `addDissociated_iff_forall_coeff`: characterization of `AddDissociated` via `{-1, 0, 1}` sums.
* `Finset.addDim`, `Multiset.addDim`, `Finset.subset_addSpan_of_addDim`,
  `Multiset.subset_addSpan_of_addDim`, `Multiset.nodup_of_addDissociated`: additive dimension,
  cube spanning, and no-duplicate lemma.
* `Multiset.subsetSumSpan`, `Finset.two_pow_addDim_le_card_subsetSum`,
  `Multiset.two_pow_addDim_le_card_subsetSumSpan`: subset-sum span API and cardinality bounds.
* `Multiset.nodup_powerset_map_sum_of_min_support`, `Multiset.exists_addDissociated_coeff_sum_eq`,
  `Multiset.card_subsetSumSpan_le_choose_mul_choose`: support-compression and binomial bound.
* `Finset.addDimRatio`, `Multiset.addDimRatio`, `Multiset.card_subsetSumSpan_le_pow_addDim`,
  `Multiset.card_subsetSumSpan_le_two_rpow_addDim`, `Multiset.addDimRatio_mul_logb_le_card`:
  dimension ratio and exponential/logarithm additive span inequalities.
* `Multiset.addDim_sum_replicate_single`, `Multiset.card_subsetSumSpan_sum_replicate_single`:
  sharpness witness in `Fin d → ℤ`.

## References

* Benjamin Bedert, *On unique sums in Abelian groups*, arXiv:2303.15134 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

section DissociationCoeff

/-- A finite subset `S` of an additive commutative group `G` is additively dissociated if and only
if the only `{-1, 0, 1}`-valued linear combination of elements of `S` summing to `0` is the
identically zero combination. -/
theorem addDissociated_iff_forall_coeff {G : Type*} [AddCommGroup G] {S : Finset G} :
    AddDissociated (S : Set G) ↔
      ∀ μ : G → ℤ, (∀ x ∈ S, μ x = -1 ∨ μ x = 0 ∨ μ x = 1) →
        ∑ x ∈ S, μ x • x = 0 → ∀ x ∈ S, μ x = 0 := by
  classical
  constructor
  · intro hS μ hμ hsum
    let t : Finset G := S.filter fun x ↦ μ x = 1
    let u : Finset G := S.filter fun x ↦ μ x = -1
    have htS : (t : Set G) ⊆ (S : Set G) := Finset.coe_subset.mpr (Finset.filter_subset _ _)
    have huS : (u : Set G) ⊆ (S : Set G) := Finset.coe_subset.mpr (Finset.filter_subset _ _)
    have hsplit : ∑ x ∈ S, μ x • x = ∑ x ∈ t, x - ∑ x ∈ u, x := by
      have hterm : ∀ x ∈ S, μ x • x = (if x ∈ t then x else 0) - (if x ∈ u then x else 0) := by
        intro x hx
        rcases hμ x hx with h | h | h <;> simp [t, u, h, hx]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
        ← Finset.sum_filter, ← Finset.sum_filter]
      simp [t, u, Finset.filter_and]
    have htu : ∑ x ∈ t, x = ∑ x ∈ u, x := sub_eq_zero.mp (hsplit ▸ hsum)
    have hteq : t = u := hS htS huS htu
    intro x hx
    rcases hμ x hx with h | h | h
    · have hxu : x ∈ u := Finset.mem_filter.mpr ⟨hx, h⟩
      have hxt : x ∈ t := hteq ▸ hxu
      have h1 := (Finset.mem_filter.mp hxt).2
      omega
    · exact h
    · have hxt : x ∈ t := Finset.mem_filter.mpr ⟨hx, h⟩
      have hxu : x ∈ u := hteq ▸ hxt
      have h1 := (Finset.mem_filter.mp hxu).2
      omega
  · intro h t ht u hu htu
    have htu' : ∑ x ∈ t, x = ∑ x ∈ u, x := htu
    let μ : G → ℤ := fun x ↦ (if x ∈ t then (1 : ℤ) else 0) - if x ∈ u then 1 else 0
    have hμ : ∀ x ∈ S, μ x = -1 ∨ μ x = 0 ∨ μ x = 1 := by
      intro x _hx
      by_cases hxt : x ∈ t <;> by_cases hxu : x ∈ u <;> simp [μ, hxt, hxu]
    have hsum : ∑ x ∈ S, μ x • x = 0 := by
      have hterm : ∀ x ∈ S, μ x • x = (if x ∈ t then x else 0) - if x ∈ u then x else 0 := by
        intro x _hx
        by_cases hxt : x ∈ t <;> by_cases hxu : x ∈ u <;> simp [μ, hxt, hxu]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
        ← Finset.sum_filter, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.coe_subset.mp ht),
        Finset.inter_eq_right.mpr (Finset.coe_subset.mp hu), htu', sub_self]
    have hzero := h μ hμ hsum
    ext x
    constructor
    · intro hxt
      have hxS : x ∈ S := Finset.coe_subset.mp ht hxt
      have hx0 := hzero x hxS
      by_contra hxu
      simp [μ, hxt, hxu] at hx0
    · intro hxu
      have hxS : x ∈ S := Finset.coe_subset.mp hu hxu
      have hx0 := hzero x hxS
      by_contra hxt
      simp [μ, hxt, hxu] at hx0

end DissociationCoeff

namespace Finset

section AddDim

variable {G : Type*} [AddCommGroup G]

/-- The additive dimension of a finite subset `S` of an additive commutative group `G`, defined as
the largest cardinality of an additively dissociated subset of `S`. -/
noncomputable def addDim (S : Finset G) : ℕ :=
  sSup {n : ℕ | ∃ D ⊆ S, AddDissociated (D : Set G) ∧ #D = n}

/-- Definitional unfolding of `Finset.addDim`. -/
theorem addDim_def (S : Finset G) :
    S.addDim = sSup {n : ℕ | ∃ D ⊆ S, AddDissociated (D : Set G) ∧ #D = n} :=
  rfl

private theorem addDim_set_nonempty (S : Finset G) :
    {n : ℕ | ∃ D ⊆ S, AddDissociated (D : Set G) ∧ #D = n}.Nonempty :=
  ⟨0, ∅, empty_subset S, by simp, card_empty⟩

private theorem addDim_set_bddAbove (S : Finset G) :
    BddAbove {n : ℕ | ∃ D ⊆ S, AddDissociated (D : Set G) ∧ #D = n} :=
  ⟨#S, fun _ ⟨_, hDS, _, hD⟩ ↦ hD ▸ card_le_card hDS⟩

/-- Every finite subset `S` contains an additively dissociated subset of cardinality `S.addDim`. -/
theorem exists_addDissociated_card_eq_addDim (S : Finset G) :
    ∃ D ⊆ S, AddDissociated (D : Set G) ∧ #D = S.addDim :=
  Nat.sSup_mem (addDim_set_nonempty S) (addDim_set_bddAbove S)

/-- Any additively dissociated subset `D ⊆ S` has cardinality at most `S.addDim`. -/
theorem card_le_addDim_of_addDissociated {S D : Finset G} (hDS : D ⊆ S)
    (hD : AddDissociated (D : Set G)) : #D ≤ S.addDim :=
  le_csSup (addDim_set_bddAbove S) ⟨D, hDS, hD, rfl⟩

/-- The additive dimension of a finite set is at most its cardinality. -/
theorem addDim_le_card (S : Finset G) : S.addDim ≤ #S := by
  obtain ⟨D, hDS, _, hcard⟩ := exists_addDissociated_card_eq_addDim S
  exact hcard ▸ card_le_card hDS

/-- Monotonicity of `Finset.addDim` under inclusion. -/
theorem addDim_mono {S T : Finset G} (hST : S ⊆ T) : S.addDim ≤ T.addDim := by
  obtain ⟨D, hDS, hD, hcard⟩ := exists_addDissociated_card_eq_addDim S
  exact hcard ▸ card_le_addDim_of_addDissociated (hDS.trans hST) hD

@[simp, grind =]
theorem addDim_empty : (∅ : Finset G).addDim = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using addDim_le_card (∅ : Finset G))

@[simp, grind =]
theorem addDim_singleton_zero : ({0} : Finset G).addDim = 0 := by
  obtain ⟨D, hDsub, hD, hcard⟩ := exists_addDissociated_card_eq_addDim ({0} : Finset G)
  rcases subset_singleton_iff.mp hDsub with rfl | rfl
  · exact hcard.symm
  · rw [coe_singleton] at hD
    exact absurd (addDissociated_singleton.mp hD) (by simp)

@[simp, grind =]
theorem addDim_singleton_of_ne_zero {a : G} (ha : a ≠ 0) : ({a} : Finset G).addDim = 1 :=
  le_antisymm (addDim_le_card {a})
    (by
      have hsing : AddDissociated (({a} : Finset G) : Set G) := by
        simpa using addDissociated_singleton.mpr ha
      simpa using card_le_addDim_of_addDissociated (Subset.refl {a}) hsing)

/-- A finite set has positive additive dimension if and only if it contains a nonzero element. -/
theorem addDim_pos_iff {S : Finset G} : 0 < S.addDim ↔ ∃ a ∈ S, a ≠ 0 := by
  constructor
  · intro hpos
    obtain ⟨D, hDS, hD, hcard⟩ := exists_addDissociated_card_eq_addDim S
    have hne : D.Nonempty := card_pos.mp (hcard ▸ hpos)
    obtain ⟨a, haD⟩ := hne
    have hsing : AddDissociated ({a} : Set G) :=
      hD.subset (by simpa using singleton_subset_iff.mpr haD)
    exact ⟨a, hDS haD, addDissociated_singleton.mp hsing⟩
  · rintro ⟨a, haS, hne⟩
    calc
      0 < 1 := Nat.zero_lt_one
      _ = ({a} : Finset G).addDim := (addDim_singleton_of_ne_zero hne).symm
      _ ≤ S.addDim := addDim_mono (singleton_subset_iff.mpr haS)

/-- A finite set has additive dimension zero if and only if all of its elements are `0`. -/
theorem addDim_eq_zero_iff {S : Finset G} : S.addDim = 0 ↔ ∀ a ∈ S, a = 0 := by
  rw [← not_ne_iff, ← Nat.pos_iff_ne_zero, addDim_pos_iff]
  push Not
  rfl

/-- A finite set has additive dimension equal to its cardinality if and only if it is additively
dissociated. -/
theorem addDim_eq_card_iff {S : Finset G} : S.addDim = #S ↔ AddDissociated (S : Set G) := by
  constructor
  · intro h
    obtain ⟨D, hDS, hD, hcard⟩ := exists_addDissociated_card_eq_addDim S
    have hDeq : D = S := eq_of_subset_of_card_le hDS (by omega)
    exact hDeq ▸ hD
  · intro hS
    exact le_antisymm (addDim_le_card S) (card_le_addDim_of_addDissociated (Subset.refl S) hS)

/-- If `D ⊆ S` is an additively dissociated subset of maximum cardinality `#D = S.addDim`, then
every element of `S` is a `{-1, 0, 1}`-combination of elements of `D`. -/
theorem exists_coeff_sum_eq_of_addDissociated_card_eq_addDim {S D : Finset G}
    (hDS : D ⊆ S) (hD : AddDissociated (D : Set G)) (hcard : #D = S.addDim)
    {a : G} (ha : a ∈ S) :
    ∃ μ : G → ℤ, (∀ d, μ d = -1 ∨ μ d = 0 ∨ μ d = 1) ∧ ∑ d ∈ D, μ d • d = a := by
  classical
  by_cases haD : a ∈ D
  · refine ⟨Pi.single a 1, fun d ↦ ?_, ?_⟩
    · obtain rfl | had := eq_or_ne a d <;> simp [*]
    · simp [Pi.single, Function.update, haD]
  · have hnot : ¬ AddDissociated ((insert a D : Finset G) : Set G) := by
      intro hins
      have hle := card_le_addDim_of_addDissociated (insert_subset_iff.mpr ⟨ha, hDS⟩) hins
      rw [card_insert_of_notMem haD, hcard] at hle
      omega
    obtain ⟨t, u, ht, hu, hdisj, hne, hsum⟩ := not_addDissociated_iff_exists_disjoint.mp hnot
    have ht' : (t : Set G) ⊆ (insert a D : Finset G) := ht
    have hu' : (u : Set G) ⊆ (insert a D : Finset G) := hu
    have hcoeff : ∀ {v w : Finset G}, a ∈ v → Disjoint v w →
        (v : Set G) ⊆ (insert a D : Finset G) → (w : Set G) ⊆ (insert a D : Finset G) →
        ∑ x ∈ v, x = ∑ x ∈ w, x →
        ∃ μ : G → ℤ, (∀ d, μ d = -1 ∨ μ d = 0 ∨ μ d = 1) ∧ ∑ d ∈ D, μ d • d = a := by
      intro v w hav hvw hv hw hvwsum
      have hwD : w ⊆ D := by
        intro x hxw
        have hxa : x ≠ a := fun h ↦ disjoint_left.mp hvw hav (h ▸ hxw)
        exact (mem_insert.mp (coe_subset.mp hw hxw)).resolve_left hxa
      have hvD : v.erase a ⊆ D := by
        intro x hxv
        have hne' : x ≠ a := (mem_erase.mp hxv).1
        exact (mem_insert.mp (coe_subset.mp hv (mem_erase.mp hxv).2)).resolve_left hne'
      have ha_eq : a = ∑ x ∈ w, x - ∑ x ∈ v.erase a, x := by
        have hadd : a + ∑ x ∈ v.erase a, x = ∑ x ∈ v, x := add_sum_erase v (fun x ↦ x) hav
        exact eq_sub_of_add_eq (hadd.trans hvwsum)
      refine ⟨Set.indicator w 1 - Set.indicator (v.erase a) 1, fun d ↦ ?_, ?_⟩
      · by_cases hdw : d ∈ w <;> by_cases hdv : d ∈ v.erase a <;>
          simp only [Pi.sub_apply, Set.indicator_apply, mem_coe, hdw, hdv, ite_true, ite_false] <;>
          norm_num
      · have hterm : ∀ d ∈ D, (Set.indicator (w : Set G) (1 : G → ℤ) d -
            Set.indicator ((v.erase a : Finset G) : Set G) (1 : G → ℤ) d) • d =
            (if d ∈ w then d else 0) - if d ∈ v.erase a then d else 0 := by
          intro d _hd
          by_cases hdw : d ∈ w <;> by_cases hdv : d ∈ v.erase a <;>
            simp only [Set.indicator_apply, mem_coe, hdw, hdv, ite_true, ite_false] <;> simp
        have hsum_D : ∑ d ∈ D, (Set.indicator (w : Set G) (1 : G → ℤ) d -
            Set.indicator ((v.erase a : Finset G) : Set G) (1 : G → ℤ) d) • d =
            ∑ x ∈ w, x - ∑ x ∈ v.erase a, x := by
          rw [sum_congr rfl hterm, sum_sub_distrib, ← sum_filter, ← sum_filter,
            filter_mem_eq_inter, filter_mem_eq_inter,
            inter_eq_right.mpr hwD, inter_eq_right.mpr hvD]
        exact hsum_D.trans ha_eq.symm
    by_cases hat : a ∈ t
    · exact hcoeff hat hdisj ht' hu' hsum
    · have htD : t ⊆ D := by
        intro x hxt
        have hxa : x ≠ a := fun h ↦ hat (h ▸ hxt)
        exact (mem_insert.mp (coe_subset.mp ht' hxt)).resolve_left hxa
      by_cases hau : a ∈ u
      · exact hcoeff hau hdisj.symm hu' ht' hsum.symm
      · have huD : u ⊆ D := by
          intro x hxu
          have hxa : x ≠ a := fun h ↦ hau (h ▸ hxu)
          exact (mem_insert.mp (coe_subset.mp hu' hxu)).resolve_left hxa
        exact absurd hD (not_addDissociated_iff_exists_disjoint.mpr
          ⟨t, u, coe_subset.mpr htD, coe_subset.mpr huD, hdisj, hne, hsum⟩)

/-- In a finite abelian group, any maximal additively dissociated subset `D ⊆ S` with
`#D = S.addDim` spans `S` inside the additive cube `D.addSpan`. -/
theorem subset_addSpan_of_addDim [DecidableEq G] [Fintype G] {S D : Finset G}
    (hDS : D ⊆ S) (hD : AddDissociated (D : Set G)) (hcard : #D = S.addDim) :
    S ⊆ D.addSpan :=
  fun _a ha ↦ mem_addSpan.mpr
    (exists_coeff_sum_eq_of_addDissociated_card_eq_addDim hDS hD hcard ha)

/-- Every subset `S` of a finite abelian group is spanned in `D.addSpan` by some subset `D ⊆ S`
of cardinality at most `S.addDim`. -/
theorem exists_subset_addSpan_card_le_addDim [DecidableEq G] [Fintype G] (S : Finset G) :
    ∃ D ⊆ S, #D ≤ S.addDim ∧ S ⊆ D.addSpan :=
  exists_subset_addSpan_card_le_of_forall_addDissociated fun _ hsub hD ↦
    card_le_addDim_of_addDissociated hsub hD

end AddDim

end Finset

namespace Multiset

section AddDim

variable {G : Type*} [AddCommGroup G]

/-- The additive dimension of a finite multiset `Z` of elements of an additive commutative group
`G`, defined as the additive dimension of its underlying support finset. -/
noncomputable def addDim (Z : Multiset G) : ℕ :=
  by classical exact Z.toFinset.addDim

/-- Definitional unfolding of `Multiset.addDim`. -/
theorem addDim_def [DecidableEq G] (Z : Multiset G) : Z.addDim = Z.toFinset.addDim := by
  classical
  have heq : (@Multiset.toFinset G ‹_› Z) = (@Multiset.toFinset G (Classical.decEq G) Z) :=
    Finset.ext fun _ ↦ by simp
  simp only [addDim, heq]

/-- The additive dimension of a multiset is at most its cardinality. -/
theorem addDim_le_card (Z : Multiset G) : Z.addDim ≤ Z.card := by
  classical
  rw [addDim_def]
  exact Z.toFinset.addDim_le_card.trans Z.toFinset_card_le

/-- Monotonicity of `Multiset.addDim` under multiset inclusion. -/
theorem addDim_mono {Z₁ Z₂ : Multiset G} (h : Z₁ ≤ Z₂) : Z₁.addDim ≤ Z₂.addDim := by
  classical
  rw [addDim_def, addDim_def]
  exact Finset.addDim_mono (toFinset_subset.mpr (subset_of_le h))

@[simp, grind =]
theorem addDim_zero : (0 : Multiset G).addDim = 0 := by
  classical
  rw [addDim_def, toFinset_zero, Finset.addDim_empty]

@[simp, grind =]
theorem addDim_singleton_zero : ({0} : Multiset G).addDim = 0 := by
  classical
  rw [addDim_def, show ({0} : Multiset G).toFinset = {0} from Finset.ext fun _ ↦ by simp,
    Finset.addDim_singleton_zero]

@[simp, grind =]
theorem addDim_singleton_of_ne_zero {a : G} (ha : a ≠ 0) : ({a} : Multiset G).addDim = 1 := by
  classical
  rw [addDim_def, show ({a} : Multiset G).toFinset = {a} from Finset.ext fun _ ↦ by simp,
    Finset.addDim_singleton_of_ne_zero ha]

/-- A multiset has positive additive dimension if and only if it contains a nonzero element. -/
theorem addDim_pos_iff {Z : Multiset G} : 0 < Z.addDim ↔ ∃ a ∈ Z, a ≠ 0 := by
  classical
  rw [addDim_def, Finset.addDim_pos_iff]
  simp

/-- A multiset has additive dimension zero if and only if all of its elements are `0`. -/
theorem addDim_eq_zero_iff {Z : Multiset G} : Z.addDim = 0 ↔ ∀ a ∈ Z, a = 0 := by
  classical
  rw [addDim_def, Finset.addDim_eq_zero_iff]
  simp

/-- Viewing a `Finset` as a `Multiset` preserves additive dimension. -/
theorem _root_.Finset.addDim_val (S : Finset G) : S.val.addDim = S.addDim := by
  classical
  rw [addDim_def, show S.val.toFinset = S from Finset.ext fun _ ↦ by simp]

/-- If `D` is an additively dissociated subset of elements of `Z` of maximum cardinality
`#D = Z.addDim`, then every element of `Z` is a `{-1, 0, 1}`-combination of elements of `D`. -/
theorem exists_coeff_sum_eq_of_addDissociated_card_eq_addDim {Z : Multiset G} {D : Finset G}
    (hDZ : ∀ d ∈ D, d ∈ Z) (hD : AddDissociated (D : Set G)) (hcard : #D = Z.addDim)
    {a : G} (ha : a ∈ Z) :
    ∃ μ : G → ℤ, (∀ d, μ d = -1 ∨ μ d = 0 ∨ μ d = 1) ∧ ∑ d ∈ D, μ d • d = a := by
  classical
  exact Finset.exists_coeff_sum_eq_of_addDissociated_card_eq_addDim
    (fun d hd ↦ mem_toFinset.mpr (hDZ d hd)) hD (hcard.trans (addDim_def Z)) (mem_toFinset.mpr ha)

/-- In a finite abelian group, any maximal additively dissociated subset `D` of elements of `Z`
with `#D = Z.addDim` spans every element of `Z` inside the additive cube `D.addSpan`. -/
theorem subset_addSpan_of_addDim [DecidableEq G] [Fintype G] {Z : Multiset G} {D : Finset G}
    (hDZ : ∀ d ∈ D, d ∈ Z) (hD : AddDissociated (D : Set G)) (hcard : #D = Z.addDim) :
    ∀ a ∈ Z, a ∈ D.addSpan :=
  fun _a ha ↦ Finset.mem_addSpan.mpr
    (exists_coeff_sum_eq_of_addDissociated_card_eq_addDim hDZ hD hcard ha)

/-- Any multiset whose submultisets all have distinct sums has no duplicate elements. -/
theorem nodup_of_addDissociated {M : Type*} [AddCommMonoid M] {Z : Multiset M}
    (hZ : (Z.powerset.map Multiset.sum).Nodup) : Z.Nodup :=
  nodup_powerset.mp (Nodup.of_map _ hZ)

/-- A multiset has distinct submultiset sums if and only if it has no duplicates and its support
finset is additively dissociated. -/
theorem nodup_powerset_map_sum_iff [DecidableEq G] {Z : Multiset G} :
    (Z.powerset.map Multiset.sum).Nodup ↔ Z.Nodup ∧ AddDissociated (Z.toFinset : Set G) := by
  constructor
  · intro hZ
    have hnodup : Z.Nodup := nodup_of_addDissociated hZ
    refine ⟨hnodup, fun t ht u hu htu ↦ ?_⟩
    have htZ : t.val ≤ Z := (le_iff_subset t.nodup).mpr fun x hx ↦
      mem_toFinset.mp (Finset.coe_subset.mp ht (Finset.mem_val.mp hx))
    have huZ : u.val ≤ Z := (le_iff_subset u.nodup).mpr fun x hx ↦
      mem_toFinset.mp (Finset.coe_subset.mp hu (Finset.mem_val.mp hx))
    have hinj := (nodup_map_iff_inj_on (nodup_powerset.mpr hnodup)).mp hZ
    have hsum_eq : t.val.sum = u.val.sum := by
      have ht_sum : ∑ x ∈ t, x = t.val.sum := congr_arg Multiset.sum (map_id' t.val)
      have hu_sum : ∑ x ∈ u, x = u.val.sum := congr_arg Multiset.sum (map_id' u.val)
      exact ht_sum.symm.trans (htu.trans hu_sum)
    have hval := hinj t.val (mem_powerset.mpr htZ) u.val (mem_powerset.mpr huZ) hsum_eq
    exact Finset.val_injective hval
  · rintro ⟨hnodup, hS⟩
    refine (nodup_map_iff_inj_on (nodup_powerset.mpr hnodup)).mpr ?_
    intro t ht u hu hsum
    have ht_nodup : t.Nodup := nodup_of_le (mem_powerset.mp ht) hnodup
    have hu_nodup : u.Nodup := nodup_of_le (mem_powerset.mp hu) hnodup
    have ht_sub : (t.toFinset : Set G) ⊆ (Z.toFinset : Set G) :=
      Finset.coe_subset.mpr (toFinset_subset.mpr (subset_of_le (mem_powerset.mp ht)))
    have hu_sub : (u.toFinset : Set G) ⊆ (Z.toFinset : Set G) :=
      Finset.coe_subset.mpr (toFinset_subset.mpr (subset_of_le (mem_powerset.mp hu)))
    have h1 : t.toFinset.val = t := (toFinset_val t).trans ht_nodup.dedup
    have h2 : u.toFinset.val = u := (toFinset_val u).trans hu_nodup.dedup
    have hsum' : ∑ x ∈ t.toFinset, x = ∑ x ∈ u.toFinset, x := by
      have ht_sum : ∑ x ∈ t.toFinset, x = t.toFinset.val.sum :=
        congr_arg Multiset.sum (map_id' t.toFinset.val)
      have hu_sum : ∑ x ∈ u.toFinset, x = u.toFinset.val.sum :=
        congr_arg Multiset.sum (map_id' u.toFinset.val)
      rw [ht_sum, hu_sum, h1, h2, hsum]
    have hfeq := hS ht_sub hu_sub hsum'
    rw [← h1, ← h2, hfeq]

end AddDim

end Multiset

namespace Finset

section SubsetSum

section AddCommMonoid

variable {G : Type*} [AddCommMonoid G] [DecidableEq G]

/-- Trivial upper bound `#S.subsetSum ≤ 2 ^ #S`. -/
theorem card_subsetSum_le_two_pow (S : Finset G) : #S.subsetSum ≤ 2 ^ #S := by
  have heq : S.subsetSum = S.powerset.image fun T ↦ ∑ x ∈ T, x := by
    ext y
    simp [mem_subsetSum_iff]
  rw [heq]
  exact card_image_le.trans (by rw [card_powerset])

/-- If `0 ∈ S`, then `#S.subsetSum ≤ 2 ^ (#S - 1)`. -/
theorem card_subsetSum_le_two_pow_pred_of_zero_mem {S : Finset G} (h0 : (0 : G) ∈ S) :
    #S.subsetSum ≤ 2 ^ (#S - 1) := by
  rw [← subsetSum_erase_zero, ← card_erase_of_mem h0]
  exact card_subsetSum_le_two_pow (S.erase 0)

end AddCommMonoid

section AddCommGroup

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- An additively dissociated finite set `S` has subset-sum set of cardinality `2 ^ #S`. -/
theorem card_subsetSum_eq_two_pow_of_addDissociated {S : Finset G}
    (hS : AddDissociated (S : Set G)) : #S.subsetSum = 2 ^ #S := by
  have heq : S.subsetSum = S.powerset.image fun T ↦ ∑ x ∈ T, x := by
    ext y
    simp [mem_subsetSum_iff]
  rw [heq, card_image_of_injOn, card_powerset]
  intro T hT U hU hsum
  exact hS (coe_subset.mpr (mem_powerset.mp hT)) (coe_subset.mpr (mem_powerset.mp hU)) hsum

/-- Lower bound `2 ^ S.addDim ≤ #S.subsetSum` for any finite subset `S` of an abelian group. -/
theorem two_pow_addDim_le_card_subsetSum (S : Finset G) :
    2 ^ S.addDim ≤ #S.subsetSum := by
  obtain ⟨D, hDS, hD, hcard⟩ := exists_addDissociated_card_eq_addDim S
  rw [← hcard, ← card_subsetSum_eq_two_pow_of_addDissociated hD]
  exact card_le_card (subsetSum_mono hDS)

end AddCommGroup

end SubsetSum

end Finset

namespace Multiset

section SubsetSumSpan

section AddCommMonoid

variable {G : Type*} [AddCommMonoid G] [DecidableEq G]

/-- The additive (subset-sum) span `Σ(Z)` of a finite multiset `Z`, consisting of all sums of
submultisets of `Z`. -/
def subsetSumSpan (Z : Multiset G) : Finset G :=
  (Z.powerset.map Multiset.sum).toFinset

/-- Definitional unfolding of `Multiset.subsetSumSpan`. -/
theorem subsetSumSpan_def (Z : Multiset G) :
    Z.subsetSumSpan = (Z.powerset.map Multiset.sum).toFinset :=
  rfl

@[simp, grind =]
theorem mem_subsetSumSpan_iff {Z : Multiset G} {y : G} :
    y ∈ Z.subsetSumSpan ↔ ∃ T : Multiset G, T ≤ Z ∧ T.sum = y := by
  simp [subsetSumSpan_def, mem_powerset]

/-- The empty submultiset sum `0` always belongs to `Z.subsetSumSpan`. -/
theorem zero_mem_subsetSumSpan (Z : Multiset G) : (0 : G) ∈ Z.subsetSumSpan :=
  mem_subsetSumSpan_iff.mpr ⟨0, Z.zero_le, sum_zero⟩

/-- Every element of `Z` lies in `Z.subsetSumSpan`. -/
theorem subset_subsetSumSpan {Z : Multiset G} {x : G} (hx : x ∈ Z) : x ∈ Z.subsetSumSpan :=
  mem_subsetSumSpan_iff.mpr ⟨{x}, singleton_le.mpr hx, sum_singleton x⟩

/-- Monotonicity of `Multiset.subsetSumSpan` under multiset inclusion. -/
theorem subsetSumSpan_mono {Z₁ Z₂ : Multiset G} (h : Z₁ ≤ Z₂) :
    Z₁.subsetSumSpan ⊆ Z₂.subsetSumSpan := by
  intro y hy
  obtain ⟨T, hT, hsum⟩ := mem_subsetSumSpan_iff.mp hy
  exact mem_subsetSumSpan_iff.mpr ⟨T, hT.trans h, hsum⟩

/-- Viewing a `Finset` as a `Multiset` identifies `Multiset.subsetSumSpan` with
`Finset.subsetSum`. -/
theorem _root_.Finset.subsetSumSpan_val (S : Finset G) :
    S.val.subsetSumSpan = S.subsetSum := by
  ext y
  simp only [mem_subsetSumSpan_iff, Finset.mem_subsetSum_iff]
  constructor
  · rintro ⟨T, hTS, hsum⟩
    have hnodup : T.Nodup := nodup_of_le hTS S.nodup
    refine ⟨T.toFinset, fun x hx ↦ subset_of_le hTS (mem_toFinset.mp hx), ?_⟩
    have hval : T.toFinset.val = T := (toFinset_val T).trans hnodup.dedup
    have ht_sum : ∑ x ∈ T.toFinset, x = T.toFinset.val.sum :=
      congr_arg Multiset.sum (map_id' T.toFinset.val)
    rw [ht_sum, hval, hsum]
  · rintro ⟨T, hTS, hsum⟩
    refine ⟨T.val, (le_iff_subset T.nodup).mpr fun x hx ↦ hTS (Finset.mem_val.mp hx), ?_⟩
    have ht_sum : ∑ x ∈ T, x = T.val.sum := congr_arg Multiset.sum (map_id' T.val)
    exact ht_sum.symm.trans hsum

/-- Trivial upper bound `#Z.subsetSumSpan ≤ 2 ^ Z.card`. -/
theorem card_subsetSumSpan_le_two_pow (Z : Multiset G) : #Z.subsetSumSpan ≤ 2 ^ Z.card := by
  rw [subsetSumSpan_def]
  exact (toFinset_card_le _).trans (by simp [card_powerset])

/-- If `0 ∈ Z`, then `#Z.subsetSumSpan ≤ 2 ^ (Z.card - 1)`. -/
theorem card_subsetSumSpan_le_two_pow_pred_of_zero_mem {Z : Multiset G} (h0 : (0 : G) ∈ Z) :
    #Z.subsetSumSpan ≤ 2 ^ (Z.card - 1) := by
  have heq : Z.subsetSumSpan = (Z.erase 0).subsetSumSpan := by
    refine Finset.Subset.antisymm ?_ (subsetSumSpan_mono (erase_le 0 Z))
    intro y hy
    obtain ⟨T, hTZ, hsum⟩ := mem_subsetSumSpan_iff.mp hy
    refine mem_subsetSumSpan_iff.mpr ⟨T.erase 0, ?_, ?_⟩
    · by_cases h0T : (0 : G) ∈ T
      · exact erase_le_erase _ hTZ
      · have hT' : T.erase 0 = T := erase_of_notMem h0T
        rw [hT', le_iff_count]
        intro x
        obtain rfl | hx0 := eq_or_ne x 0
        · simp [count_eq_zero.mpr h0T]
        · rw [count_erase_of_ne hx0]
          exact (le_iff_count.mp hTZ) x
    · by_cases h0T : (0 : G) ∈ T
      · rw [← cons_erase h0T, sum_cons, zero_add] at hsum
        exact hsum
      · rw [erase_of_notMem h0T, hsum]
  rw [heq, ← Nat.pred_eq_sub_one, ← card_erase_of_mem h0]
  exact card_subsetSumSpan_le_two_pow (Z.erase 0)

/-- If all submultisets of `Z` have distinct sums, then `#Z.subsetSumSpan = 2 ^ Z.card`. -/
theorem card_subsetSumSpan_eq_two_pow_of_addDissociated {Z : Multiset G}
    (hZ : (Z.powerset.map Multiset.sum).Nodup) : #Z.subsetSumSpan = 2 ^ Z.card := by
  rw [subsetSumSpan_def, toFinset_card_of_nodup hZ, card_map, card_powerset]

end AddCommMonoid

section AddCommGroup

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Lower bound `2 ^ Z.addDim ≤ #Z.subsetSumSpan` for any finite multiset `Z` of an abelian
group. -/
theorem two_pow_addDim_le_card_subsetSumSpan (Z : Multiset G) :
    2 ^ Z.addDim ≤ #Z.subsetSumSpan := by
  rw [addDim_def]
  have hsub : Z.toFinset.subsetSum ⊆ Z.subsetSumSpan := by
    intro y hy
    obtain ⟨T, hTZ, hsum⟩ := Finset.mem_subsetSum_iff.mp hy
    refine mem_subsetSumSpan_iff.mpr
      ⟨T.val, (le_iff_subset T.nodup).mpr fun x hx ↦ mem_toFinset.mp (hTZ (Finset.mem_val.mp hx)),
        ?_⟩
    have ht_sum : ∑ x ∈ T, x = T.val.sum := congr_arg Multiset.sum (map_id' T.val)
    exact ht_sum.symm.trans hsum
  exact Z.toFinset.two_pow_addDim_le_card_subsetSum.trans (Finset.card_le_card hsub)

end AddCommGroup

end SubsetSumSpan

section AdditiveSpanInequality

private lemma sum_toFinset_count_nsmul {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (T : Multiset G) : ∑ x ∈ T.toFinset, T.count x • x = T.sum := by
  induction T using Multiset.induction with
  | empty => simp
  | @cons a T ih =>
    by_cases ha : a ∈ T
    · have hfin : (a ::ₘ T).toFinset = T.toFinset := by
        ext x
        simp [ha]
      rw [hfin, sum_cons]
      have hterm : ∑ x ∈ T.toFinset, (a ::ₘ T).count x • x =
          ∑ x ∈ T.toFinset, (T.count x • x + if x = a then a else 0) := by
        refine Finset.sum_congr rfl fun x _hx ↦ ?_
        by_cases hxa : x = a
        · subst hxa
          simp [add_nsmul]
        · simp [count_cons_of_ne hxa, hxa]
      rw [hterm, Finset.sum_add_distrib, ih, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr (fun h ↦ absurd (mem_toFinset.mpr ha) h), add_comm]
    · have ha' : a ∉ T.toFinset := mt mem_toFinset.mp ha
      rw [toFinset_cons, Finset.sum_insert ha', sum_cons, count_cons_self,
        count_eq_zero.mpr ha, zero_add, one_nsmul]
      have hsum : ∑ x ∈ T.toFinset, (a ::ₘ T).count x • x = ∑ x ∈ T.toFinset, T.count x • x := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxa : x ≠ a := fun h ↦ ha' (h ▸ hx)
        rw [count_cons_of_ne hxa]
      rw [hsum, ih]

private lemma sum_toFinset_count {G : Type*} [DecidableEq G] (T : Multiset G) :
    ∑ x ∈ T.toFinset, T.count x = T.card := by
  induction T using Multiset.induction with
  | empty => simp
  | @cons a T ih =>
    by_cases ha : a ∈ T
    · have hfin : (a ::ₘ T).toFinset = T.toFinset := by
        ext x
        simp [ha]
      rw [hfin, card_cons]
      have hterm : ∑ x ∈ T.toFinset, (a ::ₘ T).count x =
          ∑ x ∈ T.toFinset, (T.count x + if x = a then 1 else 0) := by
        refine Finset.sum_congr rfl fun x _hx ↦ ?_
        by_cases hxa : x = a
        · subst hxa
          simp
        · simp [count_cons_of_ne hxa, hxa]
      rw [hterm, Finset.sum_add_distrib, ih, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr (fun h ↦ absurd (mem_toFinset.mpr ha) h), add_comm]
    · have ha' : a ∉ T.toFinset := mt mem_toFinset.mp ha
      rw [toFinset_cons, Finset.sum_insert ha', card_cons, count_cons_self,
        count_eq_zero.mpr ha, zero_add]
      have hsum : ∑ x ∈ T.toFinset, (a ::ₘ T).count x = ∑ x ∈ T.toFinset, T.count x := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxa : x ≠ a := fun h ↦ ha' (h ▸ hx)
        rw [count_cons_of_ne hxa]
      rw [hsum, ih, add_comm]

private lemma min_support_disjoint_sum_false {ι G : Type*} [Fintype ι]
    [AddCommGroup G] {z : ι → G} {y : G} {a : ℕ} {k : ι → ℕ}
    (hk_sum : ∑ i, k i • z i = y) (hk_le : ∑ i, k i ≤ a)
    (hk_min : ∀ n : ι → ℕ, ∑ i, n i • z i = y → ∑ i, n i ≤ a →
      #(Finset.univ.filter fun i ↦ k i ≠ 0) ≤ #(Finset.univ.filter fun i ↦ n i ≠ 0))
    {I₁ I₂ : Finset ι}
    (hI₁ : I₁ ⊆ Finset.univ.filter fun i ↦ k i ≠ 0)
    (hI₂ : I₂ ⊆ Finset.univ.filter fun i ↦ k i ≠ 0)
    (hdisj : Disjoint I₁ I₂) (hcard : #I₂ ≤ #I₁) (hI₁ne : I₁.Nonempty)
    (hsum : ∑ i ∈ I₁, z i = ∑ i ∈ I₂, z i) : False := by
  classical
  obtain ⟨i₀, hi₀I₁, hi₀min⟩ := I₁.exists_min_image k hI₁ne
  let kmin := k i₀
  let k' : ι → ℕ := fun i ↦
    if i ∈ I₁ then k i - kmin else if i ∈ I₂ then k i + kmin else k i
  have hk'_card_eq : ∑ i, k' i + #I₁ * kmin = ∑ i, k i + #I₂ * kmin := by
    have hL : ∀ i ∈ (Finset.univ : Finset ι), k' i + (if i ∈ I₁ then kmin else 0) =
        k i + (if i ∈ I₂ then kmin else 0) := by
      intro i _hi
      by_cases hi1 : i ∈ I₁
      · have hi2 : i ∉ I₂ := Finset.disjoint_left.mp hdisj hi1
        have hle : kmin ≤ k i := hi₀min i hi1
        simp only [k', hi1, ↓reduceIte, hi2]
        omega
      · by_cases hi2 : i ∈ I₂ <;> simp [k', hi1, hi2]
    have hsumL := Finset.sum_congr rfl hL
    simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_const, smul_eq_mul] at hsumL
    exact hsumL
  have hk'_le : ∑ i, k' i ≤ a := by
    have hmul : #I₂ * kmin ≤ #I₁ * kmin := Nat.mul_le_mul_right kmin hcard
    omega
  have hk'_sum : ∑ i, k' i • z i = y := by
    have hL : ∀ i ∈ (Finset.univ : Finset ι),
        k' i • z i + (if i ∈ I₁ then kmin • z i else 0) =
        k i • z i + (if i ∈ I₂ then kmin • z i else 0) := by
      intro i _hi
      by_cases hi1 : i ∈ I₁
      · have hi2 : i ∉ I₂ := Finset.disjoint_left.mp hdisj hi1
        have hle : kmin ≤ k i := hi₀min i hi1
        simp only [k', hi1, ↓reduceIte, hi2]
        rw [← add_nsmul, Nat.sub_add_cancel hle, add_zero]
      · by_cases hi2 : i ∈ I₂
        · simp [k', hi1, hi2, add_nsmul]
        · simp [k', hi1, hi2]
    have hsumL := Finset.sum_congr rfl hL
    simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter] at hsumL
    have hsmul_eq : ∑ i ∈ I₁, kmin • z i = ∑ i ∈ I₂, kmin • z i := by
      rw [← Finset.smul_sum, ← Finset.smul_sum, hsum]
    rw [hsmul_eq] at hsumL
    exact (add_right_cancel hsumL).trans hk_sum
  have hsub_supp : (Finset.univ.filter fun i ↦ k' i ≠ 0) ⊂
      Finset.univ.filter fun i ↦ k i ≠ 0 := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i₀, hI₁ hi₀I₁, ?_⟩
      simp [k', hi₀I₁, kmin]
    · intro i hi
      obtain ⟨_, hik'⟩ := Finset.mem_filter.mp hi
      by_cases hi1 : i ∈ I₁
      · exact hI₁ hi1
      · by_cases hi2 : i ∈ I₂
        · exact hI₂ hi2
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simpa [k', hi1, hi2] using hik'⟩
  exact not_lt_of_ge (hk_min k' hk'_sum hk'_le) (Finset.card_lt_card hsub_supp)

/-- **Universal support-compression lemma**: for any finite family `z : ι → G` in an abelian
group `G` (indexing the elements of a finite multiset with multiplicity), any target `y : G`, and
any coefficient bound `a : ℕ`, every tuple `k : ι → ℕ` with `∑ i, k i • z i = y` and
`∑ i, k i ≤ a` that minimizes the active support cardinality
`#(Finset.univ.filter fun i ↦ k i ≠ 0)` satisfies:
1. the active multiset `(Finset.univ.filter fun i ↦ k i ≠ 0).val.map z` has distinct submultiset
   sums;
2. `z` is injective on `{i : ι | k i ≠ 0}` (no duplicate active elements); and
3. the active element set `z '' {i : ι | k i ≠ 0}` is additively dissociated. -/
theorem nodup_powerset_map_sum_of_min_support {ι G : Type*} [Fintype ι] [AddCommGroup G]
    (z : ι → G) {y : G} {a : ℕ} {k : ι → ℕ}
    (hk_sum : ∑ i, k i • z i = y) (hk_le : ∑ i, k i ≤ a)
    (hk_min : ∀ n : ι → ℕ, ∑ i, n i • z i = y → ∑ i, n i ≤ a →
      #(Finset.univ.filter fun i ↦ k i ≠ 0) ≤ #(Finset.univ.filter fun i ↦ n i ≠ 0)) :
    (((Finset.univ.filter fun i ↦ k i ≠ 0).val.map z).powerset.map Multiset.sum).Nodup ∧
      Set.InjOn z {i : ι | k i ≠ 0} ∧
      AddDissociated (z '' {i : ι | k i ≠ 0}) := by
  classical
  set supp : Finset ι := Finset.univ.filter fun i ↦ k i ≠ 0
  have hinj : Set.InjOn z {i : ι | k i ≠ 0} := by
    intro i₁ hi₁ i₂ hi₂ hzi
    by_contra hne
    have hi₁s : i₁ ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hi₁⟩
    have hi₂s : i₂ ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ i₂, hi₂⟩
    exact min_support_disjoint_sum_false hk_sum hk_le hk_min
      (Finset.singleton_subset_iff.mpr hi₁s) (Finset.singleton_subset_iff.mpr hi₂s)
      (Finset.disjoint_singleton.mpr hne) (by simp) (Finset.singleton_nonempty i₁)
      (by simp [hzi])
  have hinj_supp : Set.InjOn z (supp : Set ι) := fun i₁ hi₁ i₂ hi₂ h ↦
    hinj (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂).2 h
  have himg_eq : ((supp.image z : Finset G) : Set G) = z '' {i : ι | k i ≠ 0} := by
    ext g
    simp [supp]
  have hdiss : AddDissociated (z '' {i : ι | k i ≠ 0}) := by
    rw [← himg_eq]
    by_contra hnot
    obtain ⟨A₁, A₂, hA₁, hA₂, hdisj, hne, hAsum⟩ :=
      not_addDissociated_iff_exists_disjoint.mp hnot
    let I₁ : Finset ι := supp.filter fun i ↦ z i ∈ A₁
    let I₂ : Finset ι := supp.filter fun i ↦ z i ∈ A₂
    have hI_img : ∀ {A : Finset G}, (A : Set G) ⊆ ((supp.image z : Finset G) : Set G) →
        (supp.filter fun i ↦ z i ∈ A).image z = A := by
      intro A hA
      ext g
      simp only [Finset.mem_image, Finset.mem_filter]
      refine ⟨by rintro ⟨i, ⟨_, hg⟩, rfl⟩; exact hg, fun hg ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.coe_subset.mp hA hg)
      exact ⟨i, ⟨hi, hg⟩, rfl⟩
    have hI₁_img : I₁.image z = A₁ := hI_img hA₁
    have hI₂_img : I₂.image z = A₂ := hI_img hA₂
    have hIdisj : Disjoint I₁ I₂ := Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
      Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂).2
    have hIne : I₁ ≠ I₂ := fun h ↦ hne (hI₁_img.symm.trans ((congr_arg _ h).trans hI₂_img))
    have hIsum : ∑ i ∈ I₁, z i = ∑ i ∈ I₂, z i := by
      have hs1 : ∑ g ∈ A₁, g = ∑ i ∈ I₁, z i := by
        rw [← hI₁_img, Finset.sum_image (hinj_supp.mono (Finset.filter_subset _ _))]
      have hs2 : ∑ g ∈ A₂, g = ∑ i ∈ I₂, z i := by
        rw [← hI₂_img, Finset.sum_image (hinj_supp.mono (Finset.filter_subset _ _))]
      exact hs1.symm.trans (hAsum.trans hs2)
    have hswap : ∀ {J₁ J₂ : Finset ι}, J₁ ⊆ supp → J₂ ⊆ supp → Disjoint J₁ J₂ → J₁ ≠ J₂ →
        #J₂ ≤ #J₁ → ∑ i ∈ J₁, z i = ∑ i ∈ J₂, z i → False := by
      intro J₁ J₂ hJ₁ hJ₂ hJd hJn hJc hJs
      have hJ₁ne : J₁.Nonempty := by
        by_contra hJ₁e
        rw [Finset.not_nonempty_iff_eq_empty] at hJ₁e
        have hJ₂e : J₂ = ∅ := Finset.card_eq_zero.mp (by rw [hJ₁e] at hJc; simpa using hJc)
        exact hJn (hJ₁e.trans hJ₂e.symm)
      exact min_support_disjoint_sum_false hk_sum hk_le hk_min hJ₁ hJ₂ hJd hJc hJ₁ne hJs
    by_cases hle : #I₂ ≤ #I₁
    · exact hswap (Finset.filter_subset _ _) (Finset.filter_subset _ _) hIdisj hIne hle hIsum
    · exact hswap (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        hIdisj.symm hIne.symm (Nat.le_of_not_ge hle) hIsum.symm
  refine ⟨nodup_powerset_map_sum_iff.mpr ⟨?_, ?_⟩, hinj, hdiss⟩
  · exact (nodup_map_iff_inj_on supp.nodup).mpr fun i₁ hi₁ i₂ hi₂ h ↦ hinj_supp hi₁ hi₂ h
  · have hto : ((supp.val.map z).toFinset : Set G) = z '' {i : ι | k i ≠ 0} := by
      ext g
      simp [supp]
    rw [hto]
    exact hdiss

/-- Support-compression lemma: every element `y ∈ Z.subsetSumSpan` can be written as a
nonnegative integer combination `y = ∑ g ∈ Z.toFinset, k g • g` with
`∑ g ∈ Z.toFinset, k g ≤ Z.card` such that `{g ∈ Z.toFinset | k g ≠ 0}` is dissociated. -/
theorem exists_addDissociated_coeff_sum_eq {G : Type*} [AddCommGroup G] [DecidableEq G]
    {Z : Multiset G} {y : G} (hy : y ∈ Z.subsetSumSpan) :
    ∃ k : G → ℕ, (∀ g ∉ Z.toFinset, k g = 0) ∧
      ∑ g ∈ Z.toFinset, k g • g = y ∧
      ∑ g ∈ Z.toFinset, k g ≤ Z.card ∧
      AddDissociated ((Z.toFinset.filter fun g ↦ k g ≠ 0 : Finset G) : Set G) := by
  let S : Finset G := Z.toFinset
  let HasSize (m : ℕ) : Prop :=
    ∃ f : S → ℕ, ∑ i : S, f i • (i : G) = y ∧ ∑ i : S, f i ≤ Z.card ∧
      #(Finset.univ.filter fun i : S ↦ f i ≠ 0) = m
  have hex : ∃ m, HasSize m := by
    obtain ⟨T, hTZ, hsum⟩ := mem_subsetSumSpan_iff.mp hy
    let f : S → ℕ := fun i ↦ T.count (i : G)
    have hTS : T.toFinset ⊆ S := toFinset_subset.mpr (subset_of_le hTZ)
    have hf_sum : ∑ i : S, f i • (i : G) = y := by
      change ∑ i : S, T.count (i : G) • (i : G) = y
      rw [Finset.univ_eq_attach, S.sum_attach (fun g ↦ T.count g • g),
        ← Finset.sum_subset hTS fun g _ hg ↦ by
          simp [count_eq_zero.mpr (mt mem_toFinset.mpr hg)]]
      exact (sum_toFinset_count_nsmul T).trans hsum
    have hf_card : ∑ i : S, f i ≤ Z.card := by
      change ∑ i : S, T.count (i : G) ≤ Z.card
      rw [Finset.univ_eq_attach, S.sum_attach (fun g ↦ T.count g),
        ← Finset.sum_subset hTS fun g _ hg ↦ by
          simp [count_eq_zero.mpr (mt mem_toFinset.mpr hg)],
        sum_toFinset_count T]
      exact card_le_card hTZ
    exact ⟨#(Finset.univ.filter fun i : S ↦ f i ≠ 0), f, hf_sum, hf_card, rfl⟩
  classical
  obtain ⟨f, hf_sum, hf_le, hf_size⟩ := Nat.find_spec hex
  have hf_min : ∀ n : S → ℕ, ∑ i : S, n i • (i : G) = y → ∑ i : S, n i ≤ Z.card →
      #(Finset.univ.filter fun i : S ↦ f i ≠ 0) ≤
        #(Finset.univ.filter fun i : S ↦ n i ≠ 0) := by
    intro n hn_sum hn_le
    rw [hf_size]
    exact Nat.find_min' hex ⟨n, hn_sum, hn_le, rfl⟩
  have hdiss : AddDissociated (Subtype.val '' {i : S | f i ≠ 0}) :=
    (nodup_powerset_map_sum_of_min_support Subtype.val hf_sum hf_le hf_min).2.2
  let k : G → ℕ := fun g ↦ if hg : g ∈ S then f ⟨g, hg⟩ else 0
  have hk_sum : ∑ g ∈ S, k g • g = y := by
    rw [← S.sum_attach (fun g ↦ k g • g), ← Finset.univ_eq_attach]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hf_sum
    simp [k, i.property]
  have hk_le : ∑ g ∈ S, k g ≤ Z.card := by
    have heq : ∑ g ∈ S, k g = ∑ i : S, f i := by
      rw [← S.sum_attach k, ← Finset.univ_eq_attach]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [k, i.property]
    exact heq.trans_le hf_le
  have hsupp_eq : ((S.filter fun g ↦ k g ≠ 0 : Finset G) : Set G) =
      Subtype.val '' {i : S | f i ≠ 0} := by
    ext g
    simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
    refine ⟨fun ⟨hg, hkg⟩ ↦ ⟨g, hg, by simpa [k, hg] using hkg, rfl⟩, ?_⟩
    rintro ⟨_, hg, hfg, rfl⟩
    exact ⟨hg, by simpa [k, hg] using hfg⟩
  exact ⟨k, fun g hg ↦ dite_eq_right_iff.mpr (fun h ↦ absurd h hg), hk_sum, hk_le,
    hsupp_eq ▸ hdiss⟩

private def boundedTuples (d n : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (n + 1)).filter fun m ↦ ∑ i, m i ≤ n

private lemma mem_boundedTuples_iff {d n : ℕ} {m : Fin d → ℕ} :
    m ∈ boundedTuples d n ↔ ∑ i, m i ≤ n := by
  simp only [boundedTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum i
  exact Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hsum)

private lemma card_boundedTuples : ∀ d n : ℕ, #(boundedTuples d n) = (n + d).choose d
  | 0, n => by
    have heq : boundedTuples 0 n = {0} := by
      ext m
      simp only [mem_boundedTuples_iff, Fin.sum_univ_zero, Nat.zero_le, Finset.mem_singleton,
        true_iff]
      exact Subsingleton.elim m 0
    rw [heq, Finset.card_singleton, add_zero, Nat.choose_zero_right]
  | d + 1, 0 => by
    have heq : boundedTuples (d + 1) 0 = {0} := by
      ext m
      simp only [mem_boundedTuples_iff, Nat.le_zero, Finset.sum_eq_zero_iff,
        Finset.mem_univ, forall_true_left, Finset.mem_singleton]
      exact funext_iff.symm
    rw [heq, Finset.card_singleton, zero_add, Nat.choose_self]
  | d + 1, n + 1 => by
    let S0 := (boundedTuples (d + 1) (n + 1)).filter fun m ↦ m 0 = 0
    let S1 := (boundedTuples (d + 1) (n + 1)).filter fun m ↦ 0 < m 0
    have hsplit : #(boundedTuples (d + 1) (n + 1)) = #S0 + #S1 := by
      rw [← Finset.card_filter_add_card_filter_not (fun m ↦ m 0 = 0)]
      congr 2
      ext m
      simp [S1, Nat.pos_iff_ne_zero]
    have hS0 : #S0 = #(boundedTuples d (n + 1)) := by
      refine Finset.card_bij (fun m _ ↦ m ∘ Fin.succ) ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_filter, mem_boundedTuples_iff] at hm
        rw [mem_boundedTuples_iff]
        have := hm.1
        rw [Fin.sum_univ_succ, hm.2, zero_add] at this
        exact this
      · intro m₁ hm₁ m₂ hm₂ h
        rw [Finset.mem_filter] at hm₁ hm₂
        ext i
        refine Fin.cases ?_ (fun j ↦ congr_fun h j) i
        exact hm₁.2.trans hm₂.2.symm
      · intro m hm
        refine ⟨Fin.cons 0 m, Finset.mem_filter.mpr ⟨?_, rfl⟩, ?_⟩
        · rw [mem_boundedTuples_iff, Fin.sum_univ_succ, Fin.cons_zero, zero_add]
          simpa [Fin.cons_succ] using mem_boundedTuples_iff.mp hm
        · ext j
          simp
    have hS1 : #S1 = #(boundedTuples (d + 1) n) := by
      refine Finset.card_bij (fun m _ ↦ Fin.cons (α := fun _ ↦ ℕ) (m 0 - 1) (m ∘ Fin.succ))
          ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_filter, mem_boundedTuples_iff] at hm
        rw [mem_boundedTuples_iff, Fin.sum_univ_succ, Fin.cons_zero]
        have hsum : ∑ j : Fin d, Fin.cons (α := fun _ ↦ ℕ) (m 0 - 1) (m ∘ Fin.succ) j.succ =
            ∑ j : Fin d, m j.succ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp
        rw [hsum]
        have hfull := hm.1
        rw [Fin.sum_univ_succ] at hfull
        have hm0 := hm.2
        omega
      · intro m₁ hm₁ m₂ hm₂ h
        rw [Finset.mem_filter] at hm₁ hm₂
        ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · have h0 := congr_fun h 0
          simp only [Fin.cons_zero] at h0
          have h1 := hm₁.2
          have h2 := hm₂.2
          omega
        · have hj := congr_fun h j.succ
          simpa using hj
      · intro m hm
        refine ⟨Fin.cons (α := fun _ ↦ ℕ) (m 0 + 1) (m ∘ Fin.succ),
          Finset.mem_filter.mpr ⟨?_, by simp⟩, ?_⟩
        · rw [mem_boundedTuples_iff, Fin.sum_univ_succ, Fin.cons_zero]
          have hsum : ∑ j : Fin d, Fin.cons (α := fun _ ↦ ℕ) (m 0 + 1) (m ∘ Fin.succ) j.succ =
              ∑ j : Fin d, m j.succ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp
          rw [hsum]
          have hfull := mem_boundedTuples_iff.mp hm
          rw [Fin.sum_univ_succ] at hfull
          omega
        · ext i
          refine Fin.cases ?_ (fun j ↦ by simp) i
          simp
    rw [hsplit, hS0, hS1, card_boundedTuples d (n + 1), card_boundedTuples (d + 1) n,
      show n + 1 + d = n + d + 1 by omega, show n + (d + 1) = n + d + 1 by omega,
      show n + 1 + (d + 1) = n + d + 1 + 1 by omega, Nat.choose_succ_succ (n + d + 1) d,
      add_comm]

private lemma exists_subset_superset_card_eq {α : Type*}
    {K S : Finset α} {d : ℕ} (hKS : K ⊆ S) (hKd : #K ≤ d) (hdS : d ≤ #S) :
    ∃ N', K ⊆ N' ∧ N' ⊆ S ∧ #N' = d := by
  classical
  have hdiff : d - #K ≤ #(S \ K) := by
    rw [Finset.card_sdiff_of_subset hKS]
    omega
  obtain ⟨T, hTSK, hTcard⟩ := Finset.exists_subset_card_eq hdiff
  refine ⟨K ∪ T, Finset.subset_union_left,
    Finset.union_subset hKS (hTSK.trans Finset.sdiff_subset), ?_⟩
  have hdisj : Disjoint K T := Finset.disjoint_right.mpr fun _ hxT hxK ↦
    (Finset.mem_sdiff.mp (hTSK hxT)).2 hxK
  rw [Finset.card_union_of_disjoint hdisj, hTcard]
  omega

/-- The additive span inequality (binomial form): for any finite multiset `Z` of an abelian group,
`#Z.subsetSumSpan ≤ Z.card.choose Z.addDim * (Z.card + Z.addDim).choose Z.addDim`. -/
theorem card_subsetSumSpan_le_choose_mul_choose {G : Type*} [AddCommGroup G] [DecidableEq G]
    (Z : Multiset G) :
    #Z.subsetSumSpan ≤ Z.card.choose Z.addDim * (Z.card + Z.addDim).choose Z.addDim := by
  let S : Finset G := Z.toFinset
  let d : ℕ := Z.addDim
  let n : ℕ := Z.card
  have hdS : d ≤ #S := by
    rw [show d = Z.addDim from rfl, addDim_def]
    exact Finset.addDim_le_card S
  let X : Finset (Finset G × (Fin d → ℕ)) := S.powersetCard d ×ˢ boundedTuples d n
  have hXcard : #X ≤ n.choose d * (n + d).choose d := by
    rw [Finset.card_product, Finset.card_powersetCard, card_boundedTuples]
    exact Nat.mul_le_mul_right _ (Nat.choose_le_choose d Z.toFinset_card_le)
  let eqv : ∀ N' : Finset G, #N' = d → (N' ≃ Fin d) := fun N' hN' ↦
    Fintype.equivFinOfCardEq (by simpa using hN')
  have hmem : ∀ y ∈ Z.subsetSumSpan, ∃ p ∈ X,
      ∀ (hN' : #p.1 = d), ∑ i : Fin d, p.2 i • ((eqv p.1 hN').symm i : G) = y := by
    intro y hy
    obtain ⟨k, _hk_out, hk_sum, hk_card, hK⟩ := exists_addDissociated_coeff_sum_eq hy
    let K : Finset G := S.filter fun g ↦ k g ≠ 0
    have hKS : K ⊆ S := Finset.filter_subset _ _
    have hKd : #K ≤ d := by
      rw [show d = Z.addDim from rfl, addDim_def]
      exact Finset.card_le_addDim_of_addDissociated hKS hK
    obtain ⟨N', hKN', hN'S, hN'card⟩ := exists_subset_superset_card_eq hKS hKd hdS
    let e : N' ≃ Fin d := eqv N' hN'card
    let m : Fin d → ℕ := fun i ↦ k (e.symm i : G)
    have hsum_N' : ∑ x ∈ N', k x = ∑ x ∈ S, k x := by
      refine Finset.sum_subset hN'S fun x hxS hxN' ↦ ?_
      by_contra hkx
      exact hxN' (hKN' (Finset.mem_filter.mpr ⟨hxS, hkx⟩))
    have hsum_m : ∑ i : Fin d, m i = ∑ x ∈ N', k x := by
      rw [← Finset.sum_coe_sort N']
      exact Fintype.sum_equiv e.symm _ (fun x : N' ↦ k x.val) fun _ ↦ rfl
    have hm_mem : m ∈ boundedTuples d n := by
      rw [mem_boundedTuples_iff, hsum_m, hsum_N']
      exact hk_card
    refine ⟨(N', m), Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨hN'S, hN'card⟩, hm_mem⟩,
      ?_⟩
    intro hN'
    have hsum_smul : ∑ i : Fin d, m i • ((eqv N' hN').symm i : G) = ∑ x ∈ N', k x • x := by
      rw [← Finset.sum_coe_sort N']
      exact Fintype.sum_equiv (eqv N' hN').symm _ (fun x : N' ↦ k x.val • x.val) fun i ↦ rfl
    rw [hsum_smul]
    have hsum_S : ∑ x ∈ N', k x • x = ∑ x ∈ S, k x • x := by
      refine Finset.sum_subset hN'S fun x hxS hxN' ↦ ?_
      have hkx : k x = 0 := by
        by_contra hne
        exact hxN' (hKN' (Finset.mem_filter.mpr ⟨hxS, hne⟩))
      simp [hkx]
    exact hsum_S.trans hk_sum
  classical
  choose f hfX hfsum using fun y (hy : y ∈ Z.subsetSumSpan) ↦ hmem y hy
  let g : G → Finset G × (Fin d → ℕ) := fun y ↦
    if hy : y ∈ Z.subsetSumSpan then f y hy else (∅, 0)
  have hg_eq : ∀ y (hy : y ∈ Z.subsetSumSpan), g y = f y hy := fun y hy ↦ by
    dsimp only [g]
    split_ifs
    rfl
  have hle : #Z.subsetSumSpan ≤ #X := by
    refine Finset.card_le_card_of_injOn g
      (fun y hy ↦ by rw [hg_eq y (Finset.mem_coe.mp hy)]; exact hfX y _) ?_
    intro y₁ hy₁ y₂ hy₂ hEq
    have hy₁' : y₁ ∈ Z.subsetSumSpan := Finset.mem_coe.mp hy₁
    have hy₂' : y₂ ∈ Z.subsetSumSpan := Finset.mem_coe.mp hy₂
    rw [hg_eq y₁ hy₁', hg_eq y₂ hy₂'] at hEq
    have hN₁ : #(f y₁ hy₁').1 = d :=
      (Finset.mem_powersetCard.mp (Finset.mem_product.mp (hfX y₁ hy₁')).1).2
    have hN₂ : #(f y₂ hy₂').1 = d :=
      (Finset.mem_powersetCard.mp (Finset.mem_product.mp (hfX y₂ hy₂')).1).2
    have hcongr : ∀ {p₁ p₂ : Finset G × (Fin d → ℕ)} (h₁ : #p₁.1 = d) (h₂ : #p₂.1 = d),
        p₁ = p₂ → ∑ i : Fin d, p₁.2 i • ((eqv p₁.1 h₁).symm i : G) =
          ∑ i : Fin d, p₂.2 i • ((eqv p₂.1 h₂).symm i : G) := by
      rintro p₁ p₂ h₁ h₂ rfl
      rfl
    rw [← hfsum y₁ hy₁' hN₁, ← hfsum y₂ hy₂' hN₂]
    exact hcongr hN₁ hN₂ hEq
  exact hle.trans hXcard

end AdditiveSpanInequality

end Multiset

namespace Finset

section AddDimRatio

variable {G : Type*} [AddCommGroup G]

/-- The additive dimension ratio `|S| / dim(S)` of a finite subset `S` of an abelian group. -/
noncomputable def addDimRatio (S : Finset G) : ℝ :=
  (#S : ℝ) / (S.addDim : ℝ)

/-- Definitional unfolding of `Finset.addDimRatio`. -/
theorem addDimRatio_def (S : Finset G) : S.addDimRatio = (#S : ℝ) / (S.addDim : ℝ) :=
  rfl

/-- Nonnegativity of `Finset.addDimRatio`. -/
theorem addDimRatio_nonneg (S : Finset G) : 0 ≤ S.addDimRatio :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

end AddDimRatio

end Finset

namespace Multiset

section AddDimRatio

variable {G : Type*} [AddCommGroup G]

/-- The additive dimension ratio `|Z| / dim(Z)` of a finite multiset `Z` of an abelian group. -/
noncomputable def addDimRatio (Z : Multiset G) : ℝ :=
  (Z.card : ℝ) / (Z.addDim : ℝ)

/-- Definitional unfolding of `Multiset.addDimRatio`. -/
theorem addDimRatio_def (Z : Multiset G) : Z.addDimRatio = (Z.card : ℝ) / (Z.addDim : ℝ) :=
  rfl

/-- Nonnegativity of `Multiset.addDimRatio`. -/
theorem addDimRatio_nonneg (Z : Multiset G) : 0 ≤ Z.addDimRatio :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- When `0 < Z.addDim`, `1 ≤ Z.addDimRatio`. -/
theorem one_le_addDimRatio {Z : Multiset G} (hZ : 0 < Z.addDim) : 1 ≤ Z.addDimRatio := by
  rw [addDimRatio_def, one_le_div (Nat.cast_pos.mpr hZ)]
  exact Nat.cast_le.mpr Z.addDim_le_card

/-- Viewing a `Finset` as a `Multiset` preserves `addDimRatio`. -/
theorem _root_.Finset.addDimRatio_val (S : Finset G) : S.val.addDimRatio = S.addDimRatio := by
  rw [addDimRatio_def, Finset.addDimRatio_def, Finset.card_val, Finset.addDim_val]

end AddDimRatio

section ExponentialBounds

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- When `Z.addDim = 0`, all elements of `Z` are `0` and `#Z.subsetSumSpan = 1`. -/
theorem card_subsetSumSpan_eq_one_of_addDim_eq_zero {Z : Multiset G} (hZ : Z.addDim = 0) :
    #Z.subsetSumSpan = 1 := by
  have h0 : ∀ a ∈ Z, a = 0 := addDim_eq_zero_iff.mp hZ
  have heq : Z.subsetSumSpan = {0} := by
    ext y
    simp only [mem_subsetSumSpan_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨T, hTZ, rfl⟩
      exact sum_eq_zero fun a ha ↦ h0 a (subset_of_le hTZ ha)
    · rintro rfl
      exact ⟨0, Z.zero_le, sum_zero⟩
  rw [heq, Finset.card_singleton]

private lemma choose_le_exp_div_pow (m d : ℕ) (hd : 0 < d) :
    (m.choose d : ℝ) ≤ (Real.exp 1 * (m : ℝ) / (d : ℝ)) ^ d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1 : (m.choose d : ℝ) ≤ (m : ℝ) ^ d / (d.factorial : ℝ) := Nat.choose_le_pow_div d m
  have h2 : (d : ℝ) ^ d / (d.factorial : ℝ) ≤ Real.exp (d : ℝ) :=
    Real.pow_div_factorial_le_exp (d : ℝ) hd_pos.le d
  have h3 : Real.exp (d : ℝ) = (Real.exp 1) ^ d := by
    rw [← Nat.cast_one (R := ℝ), ← Real.exp_natCast_mul]
    simp
  have h4 : (1 : ℝ) / (d.factorial : ℝ) ≤ (Real.exp 1 / (d : ℝ)) ^ d := by
    rw [div_pow, le_div_iff₀ (pow_pos hd_pos d), ← h3]
    calc
      (1 : ℝ) / (d.factorial : ℝ) * (d : ℝ) ^ d = (d : ℝ) ^ d / (d.factorial : ℝ) := by ring
      _ ≤ Real.exp (d : ℝ) := h2
  calc
    (m.choose d : ℝ) ≤ (m : ℝ) ^ d / (d.factorial : ℝ) := h1
    _ = (m : ℝ) ^ d * (1 / (d.factorial : ℝ)) := by ring
    _ ≤ (m : ℝ) ^ d * (Real.exp 1 / (d : ℝ)) ^ d :=
      mul_le_mul_of_nonneg_left h4 (pow_nonneg (Nat.cast_nonneg m) d)
    _ = (Real.exp 1 * (m : ℝ) / (d : ℝ)) ^ d := by
      rw [← mul_pow]
      congr 1
      ring

/-- The additive span inequality (exponential form): when `0 < Z.addDim`,
`(#Z.subsetSumSpan : ℝ) ≤ (4 * (Z.card : ℝ) / (Z.addDim : ℝ)) ^ (2 * Z.addDim)`. -/
theorem card_subsetSumSpan_le_pow_addDim {Z : Multiset G} (hZ : 0 < Z.addDim) :
    (#Z.subsetSumSpan : ℝ) ≤ (4 * (Z.card : ℝ) / (Z.addDim : ℝ)) ^ (2 * Z.addDim) := by
  let n := Z.card
  let d := Z.addDim
  have hdn : d ≤ n := Z.addDim_le_card
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hZ
  have hbinom : (#Z.subsetSumSpan : ℝ) ≤ (n.choose d : ℝ) * ((n + d).choose d : ℝ) := by
    exact_mod_cast Z.card_subsetSumSpan_le_choose_mul_choose
  have hle2n : (n + d).choose d ≤ (2 * n).choose d := Nat.choose_le_choose d (by omega)
  have hA : (n.choose d : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d :=
    choose_le_exp_div_pow n d hZ
  have hB : ((n + d).choose d : ℝ) ≤ (Real.exp 1 * (2 * (n : ℝ)) / (d : ℝ)) ^ d := by
    have := (Nat.cast_le (α := ℝ)).mpr hle2n
    refine this.trans ?_
    simpa [Nat.cast_mul, Nat.cast_ofNat] using choose_le_exp_div_pow (2 * n) d hZ
  have hexp_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hbase : 2 * (Real.exp 1) ^ 2 ≤ 16 := by nlinarith [Real.exp_pos 1]
  have hmain : (Real.exp 1 * (n : ℝ) / (d : ℝ)) * (Real.exp 1 * (2 * (n : ℝ)) / (d : ℝ)) ≤
      (4 * (n : ℝ) / (d : ℝ)) ^ 2 := by
    have hr : (Real.exp 1 * (n : ℝ) / (d : ℝ)) * (Real.exp 1 * (2 * (n : ℝ)) / (d : ℝ)) =
        (2 * (Real.exp 1) ^ 2) * ((n : ℝ) / (d : ℝ)) ^ 2 := by ring
    have hr2 : (4 * (n : ℝ) / (d : ℝ)) ^ 2 = 16 * ((n : ℝ) / (d : ℝ)) ^ 2 := by ring
    rw [hr, hr2]
    exact mul_le_mul_of_nonneg_right hbase (sq_nonneg _)
  calc
    (#Z.subsetSumSpan : ℝ) ≤ (n.choose d : ℝ) * ((n + d).choose d : ℝ) := hbinom
    _ ≤ (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d * (Real.exp 1 * (2 * (n : ℝ)) / (d : ℝ)) ^ d :=
      mul_le_mul hA hB (Nat.cast_nonneg _) (pow_nonneg (by positivity) d)
    _ = ((Real.exp 1 * (n : ℝ) / (d : ℝ)) * (Real.exp 1 * (2 * (n : ℝ)) / (d : ℝ))) ^ d := by
      rw [← mul_pow]
    _ ≤ ((4 * (n : ℝ) / (d : ℝ)) ^ 2) ^ d :=
      pow_le_pow_left₀ (by positivity) hmain d
    _ = (4 * (n : ℝ) / (d : ℝ)) ^ (2 * d) := by
      rw [← pow_mul]

/-- Base-`2` exponential form of the additive span inequality: when `0 < Z.addDim`,
`(#Z.subsetSumSpan : ℝ) ≤ (2 : ℝ) ^ (2 * (Z.addDim : ℝ) * (Real.logb 2 Z.addDimRatio + 2))`. -/
theorem card_subsetSumSpan_le_two_rpow_addDim {Z : Multiset G} (hZ : 0 < Z.addDim) :
    (#Z.subsetSumSpan : ℝ) ≤
      (2 : ℝ) ^ (2 * (Z.addDim : ℝ) * (Real.logb 2 Z.addDimRatio + 2)) := by
  have hK_pos : 0 < Z.addDimRatio := lt_of_lt_of_le zero_lt_one (one_le_addDimRatio hZ)
  have hbase : 4 * (Z.card : ℝ) / (Z.addDim : ℝ) = (2 : ℝ) ^ (Real.logb 2 Z.addDimRatio + 2) := by
    rw [Real.rpow_add zero_lt_two, Real.rpow_logb zero_lt_two (by norm_num) hK_pos]
    norm_num [addDimRatio_def]
    ring
  calc
    (#Z.subsetSumSpan : ℝ) ≤ (4 * (Z.card : ℝ) / (Z.addDim : ℝ)) ^ (2 * Z.addDim) :=
      card_subsetSumSpan_le_pow_addDim hZ
    _ = ((2 : ℝ) ^ (Real.logb 2 Z.addDimRatio + 2)) ^ (2 * Z.addDim : ℕ) := by rw [hbase]
    _ = ((2 : ℝ) ^ (Real.logb 2 Z.addDimRatio + 2)) ^ ((2 * Z.addDim : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
    _ = (2 : ℝ) ^ (2 * (Z.addDim : ℝ) * (Real.logb 2 Z.addDimRatio + 2)) := by
      rw [← Real.rpow_mul (by positivity)]
      congr 1
      push_cast
      ring

/-- Ratio-logarithm form of the additive span inequality: when `0 < Z.addDim`,
`(Z.addDimRatio / (2 * (2 + Real.logb 2 Z.addDimRatio))) * Real.logb 2 #Z.subsetSumSpan ≤ Z.card`.
-/
theorem addDimRatio_mul_logb_le_card {Z : Multiset G} (hZ : 0 < Z.addDim) :
    (Z.addDimRatio / (2 * (2 + Real.logb 2 Z.addDimRatio))) *
        Real.logb 2 (#Z.subsetSumSpan : ℝ) ≤ (Z.card : ℝ) := by
  have hK_ge : 1 ≤ Z.addDimRatio := one_le_addDimRatio hZ
  have hK_pos : 0 < Z.addDimRatio := lt_of_lt_of_le zero_lt_one hK_ge
  have hlogK_nonneg : 0 ≤ Real.logb 2 Z.addDimRatio :=
    Real.logb_nonneg one_lt_two hK_ge
  have hden_pos : 0 < 2 * (2 + Real.logb 2 Z.addDimRatio) := by linarith
  have hspan_pos : (0 : ℝ) < #Z.subsetSumSpan := by
    have h1 : 1 ≤ #Z.subsetSumSpan := Finset.card_pos.mpr ⟨0, zero_mem_subsetSumSpan Z⟩
    exact_mod_cast h1
  have hlog_bound : Real.logb 2 (#Z.subsetSumSpan : ℝ) ≤
      2 * (Z.addDim : ℝ) * (Real.logb 2 Z.addDimRatio + 2) := by
    have hpow := card_subsetSumSpan_le_two_rpow_addDim hZ
    have hlog := Real.logb_le_logb_of_le one_lt_two hspan_pos hpow
    rwa [Real.logb_rpow zero_lt_two (by norm_num)] at hlog
  have hd_pos : (0 : ℝ) < Z.addDim := Nat.cast_pos.mpr hZ
  have hKd : Z.addDimRatio * (Z.addDim : ℝ) = (Z.card : ℝ) := by
    rw [addDimRatio_def, div_mul_cancel₀ _ hd_pos.ne']
  calc
    (Z.addDimRatio / (2 * (2 + Real.logb 2 Z.addDimRatio))) *
        Real.logb 2 (#Z.subsetSumSpan : ℝ)
      ≤ (Z.addDimRatio / (2 * (2 + Real.logb 2 Z.addDimRatio))) *
          (2 * (Z.addDim : ℝ) * (Real.logb 2 Z.addDimRatio + 2)) := by
        exact mul_le_mul_of_nonneg_left hlog_bound (div_nonneg hK_pos.le hden_pos.le)
    _ = Z.addDimRatio * (Z.addDim : ℝ) := by
        field_simp [hden_pos.ne']
        ring
    _ = (Z.card : ℝ) := hKd

end ExponentialBounds

end Multiset

section Witnesses

private lemma pi_single_one_inj {d : ℕ} :
    Function.Injective (fun i : Fin d ↦ (Pi.single i 1 : Fin d → ℤ)) := by
  intro i j hij
  have h := congr_fun hij i
  by_contra hne
  simp [hne] at h

private lemma count_sum_replicate_single {d k : ℕ} (i : Fin d) :
    (∑ j : Fin d, Multiset.replicate k (Pi.single j 1 : Fin d → ℤ)).count
        (Pi.single i 1 : Fin d → ℤ) = k := by
  rw [Multiset.count_sum']
  have hterm : ∀ j : Fin d,
      (Multiset.replicate k (Pi.single j 1 : Fin d → ℤ)).count
          (Pi.single i 1 : Fin d → ℤ) = if j = i then k else 0 := by
    intro j
    by_cases hji : j = i
    · subst hji
      simp
    · have hne : (Pi.single j 1 : Fin d → ℤ) ≠ (Pi.single i 1 : Fin d → ℤ) :=
        fun h ↦ hji (pi_single_one_inj h)
      simp [Multiset.count_replicate, hne, hji]
  simp [hterm]

/-- Sharpness witness for the additive dimension: the multiset `Z` consisting of `k > 0` copies
of each standard basis vector `Pi.single i 1` in `Fin d → ℤ` has `Z.addDim = d` (and
`Z.card = k * d`). -/
theorem Multiset.addDim_sum_replicate_single {d k : ℕ} (hk : 0 < k) :
    (∑ i : Fin d, Multiset.replicate k (Pi.single i 1 : Fin d → ℤ)).addDim = d := by
  let Z : Multiset (Fin d → ℤ) :=
    ∑ i : Fin d, Multiset.replicate k (Pi.single i 1 : Fin d → ℤ)
  have hfin : Z.toFinset = Finset.univ.image (fun i : Fin d ↦ (Pi.single i 1 : Fin d → ℤ)) := by
    ext x
    simp only [Z, Multiset.mem_toFinset, Multiset.mem_sum, Finset.mem_univ,
      Multiset.mem_replicate, hk.ne', ne_eq, not_false_eq_true, true_and, Finset.mem_image,
      eq_comm]
  have hcard : #Z.toFinset = d := by
    rw [hfin, Finset.card_image_of_injective _ pi_single_one_inj, Finset.card_fin]
  have hdiss : AddDissociated (Z.toFinset : Set (Fin d → ℤ)) := by
    rw [addDissociated_iff_forall_coeff]
    intro μ _hμ hsum x hx
    rw [hfin, Finset.mem_image] at hx
    obtain ⟨i, _, rfl⟩ := hx
    rw [hfin, Finset.sum_image (fun a _ b _ h ↦ pi_single_one_inj h)] at hsum
    have hev := congr_fun hsum i
    simpa [Finset.sum_apply, Pi.single_apply] using hev
  rw [Multiset.addDim_def, Finset.addDim_eq_card_iff.mpr hdiss, hcard]

/-- Sharpness witness for the subset-sum span cardinality: the multiset `Z` consisting of `k`
copies of each standard basis vector `Pi.single i 1` in `Fin d → ℤ` satisfies
`#Z.subsetSumSpan = (k + 1) ^ d`. -/
theorem Multiset.card_subsetSumSpan_sum_replicate_single (d k : ℕ) :
    #(∑ i : Fin d, Multiset.replicate k (Pi.single i 1 : Fin d → ℤ)).subsetSumSpan =
      (k + 1) ^ d := by
  let Z : Multiset (Fin d → ℤ) :=
    ∑ i : Fin d, Multiset.replicate k (Pi.single i 1 : Fin d → ℤ)
  have hspan : Z.subsetSumSpan = Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (0 : ℤ) k := by
    ext y
    simp only [Multiset.mem_subsetSumSpan_iff, Fintype.mem_piFinset, Finset.mem_Icc]
    constructor
    · rintro ⟨T, hTZ, rfl⟩ i
      have hTi : T.count (Pi.single i 1 : Fin d → ℤ) ≤ k := by
        have hle := (Multiset.le_iff_count.mp hTZ) (Pi.single i 1 : Fin d → ℤ)
        rwa [count_sum_replicate_single] at hle
      have hsum_i : T.sum i = (T.count (Pi.single i 1 : Fin d → ℤ) : ℤ) := by
        have hsub : T.toFinset ⊆
            Finset.univ.image (fun j : Fin d ↦ (Pi.single j 1 : Fin d → ℤ)) := by
          intro x hx
          have hxZ : x ∈ Z := Multiset.subset_of_le hTZ (Multiset.mem_toFinset.mp hx)
          obtain ⟨j, _, hj⟩ := Multiset.mem_sum.mp hxZ
          exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, (Multiset.mem_replicate.mp hj).2.symm⟩
        rw [← Multiset.sum_toFinset_count_nsmul T]
        have hsum_eq : (∑ x ∈ T.toFinset, T.count x • x) i =
            ∑ x ∈ T.toFinset, (T.count x : ℤ) * x i := by
          simp [Finset.sum_apply, nsmul_eq_mul]
        have hsum_img : ∑ x ∈ T.toFinset, (T.count x : ℤ) * x i =
            ∑ x ∈ Finset.univ.image (fun j : Fin d ↦ (Pi.single j 1 : Fin d → ℤ)),
              (T.count x : ℤ) * x i :=
          Finset.sum_subset hsub fun x _ hx ↦ by
            simp [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hx)]
        rw [hsum_eq, hsum_img, Finset.sum_image (fun a _ b _ h ↦ pi_single_one_inj h)]
        simp [Pi.single_apply]
      rw [hsum_i]
      exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr hTi⟩
    · intro hy
      let T : Multiset (Fin d → ℤ) :=
        ∑ i : Fin d, Multiset.replicate (y i).toNat (Pi.single i 1 : Fin d → ℤ)
      refine ⟨T, ?_, ?_⟩
      · refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Multiset.le_iff_count]
        intro x
        by_cases hx : x = (Pi.single i 1 : Fin d → ℤ)
        · subst hx
          simp [Int.toNat_le.mpr (hy i).2]
        · simp [Multiset.count_replicate, Ne.symm hx]
      · have hTsum : ∀ s : Finset (Fin d),
            (∑ i ∈ s, Multiset.replicate (y i).toNat (Pi.single i 1 : Fin d → ℤ)).sum =
              ∑ i ∈ s, (y i).toNat • (Pi.single i 1 : Fin d → ℤ) := by
          intro s
          induction s using Finset.induction with
          | empty => simp
          | @insert j s hj ih => simp [Finset.sum_insert hj, ih]
        rw [show T.sum = ∑ i : Fin d, (y i).toNat • (Pi.single i 1 : Fin d → ℤ) from
          hTsum Finset.univ]
        ext i
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, nsmul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single i
          (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hj)
          (fun h ↦ absurd (Finset.mem_univ i) h),
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        exact Int.toNat_of_nonneg (hy i).1
  rw [hspan, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hIcc : #(Finset.Icc (0 : ℤ) k) = k + 1 := by
    rw [Int.card_Icc]
    omega
  rw [hIcc]

/-- Non-vacuity witness in `ℤ`: `{1, 2}` is additively dissociated with additive dimension `2`,
whereas `{1, 2, 3}` is not additively dissociated and has additive dimension `2`. -/
theorem Finset.addDim_witness_int :
    AddDissociated (({1, 2} : Finset ℤ) : Set ℤ) ∧ ({1, 2} : Finset ℤ).addDim = 2 ∧
      ¬ AddDissociated (({1, 2, 3} : Finset ℤ) : Set ℤ) ∧ ({1, 2, 3} : Finset ℤ).addDim = 2 := by
  have hd12 : AddDissociated (({1, 2} : Finset ℤ) : Set ℤ) := by
    rw [addDissociated_iff_forall_coeff]
    intro μ hμ hsum x hx
    have h1 := hμ 1 (by simp); have h2 := hμ 2 (by simp)
    simp only [Finset.sum_pair (by norm_num : (1 : ℤ) ≠ 2), smul_eq_mul] at hsum
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · rcases h1 with h | h | h <;> rcases h2 with g | g | g <;> omega
    · rw [Finset.mem_singleton.mp hx2]
      rcases h1 with h | h | h <;> rcases h2 with g | g | g <;> omega
  have hdim12 : ({1, 2} : Finset ℤ).addDim = 2 := by
    rw [Finset.addDim_eq_card_iff.mpr hd12]; decide
  have hnd123 : ¬ AddDissociated (({1, 2, 3} : Finset ℤ) : Set ℤ) := by
    rw [not_addDissociated]
    exact ⟨{1, 2}, by norm_num [Finset.coe_subset], {3}, by norm_num [Finset.coe_subset],
      by decide, by decide⟩
  have hdim123 : ({1, 2, 3} : Finset ℤ).addDim = 2 := by
    refine le_antisymm ?_ (hdim12 ▸ Finset.addDim_mono (by decide))
    by_contra hgt
    obtain ⟨D, hDS, hD, hcard⟩ := Finset.exists_addDissociated_card_eq_addDim ({1, 2, 3} : Finset ℤ)
    have hle3 : #D ≤ 3 := (Finset.card_le_card hDS).trans (by decide)
    have hD3 : #D = 3 := by omega
    exact hnd123 (Finset.eq_of_subset_of_card_le hDS (by rw [hD3]; decide) ▸ hD)
  exact ⟨hd12, hdim12, hnd123, hdim123⟩

end Witnesses
