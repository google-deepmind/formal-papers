module

public import PaperLib.GroupTheory.Coset.Cover

import TauCeti.GroupTheory.Coset.Basic

/-!
# Multiple Left-Coset Coverings and Sun's Theorem

Finite `k`-fold left-coset coverings of arbitrary groups (`Subgroup`) and additive groups
(`AddSubgroup`) without unnecessary finiteness, commutativity, or decidability hypotheses:

1. **Multi-cover predicate and basic API**: `Subgroup.IsLeftCosetMultiCover` (via `Set.ncard`,
   requiring no `[DecidableEq]` or `[DecidablePred]`), `_def`, `_iff`, `Finset.filter`
   characterization, `0`-fold and `1`-fold equivalences, monotonicity in multiplicity, index set,
   and subgroups, cardinality and nonemptiness bounds, reindexing along embeddings and
   equivalences, left translation, and normal-quotient descent.
2. **Sun's infinite-index omission theorem**: `Subgroup.IsLeftCosetMultiCover.filter_finiteIndex`,
   proved via B. H. Neumann's `Subgroup.exists_finiteIndex_of_leftCoset_cover`.
3. **Sun's index-reciprocal bound and exactness criteria**:
   `Subgroup.IsLeftCosetMultiCover.le_sum_inv_index`, exact multiplicity characterization
   `Subgroup.IsLeftCosetMultiCover.sum_inv_index_eq_iff`, and the Neumann–Sun index bound
   `Subgroup.IsLeftCosetMultiCover.exists_finiteIndex_and_mul_index_le_card`.
4. **Concrete examples and sharpness witnesses**: positive `k = 2` witness on `ℤ`
   (`2ℤ, 1 + 2ℤ, 2ℤ, 1 + 2ℤ`), negative sharpness witness on `ZMod 2 × ZMod 2` via
   `AddSubgroup.kleinFourCoverSubgroup` (reciprocal sum `3 / 2 < 2` and failure at `(1, 0)`), and
   a non-coset sharpness witness (`AddSubgroup.puncturedTwoZCoverSet`) showing omission of
   infinite-index-like subsets fails if non-cosets are permitted.

## Main declarations

- `Subgroup.IsLeftCosetMultiCover`, `AddSubgroup.IsLeftCosetMultiCover`,
  `Subgroup.isLeftCosetMultiCover_iff`, `Subgroup.isLeftCosetMultiCover_iff_card_filter`,
  `Subgroup.isLeftCosetMultiCover_one_iff`, `Subgroup.IsLeftCosetMultiCover.mono_left`,
  `Subgroup.IsLeftCosetMultiCover.mono_subset`, `Subgroup.isLeftCosetMultiCover_map`,
  `Subgroup.isLeftCosetMultiCover_mul_left`, `Subgroup.isLeftCosetMultiCover_map_mk'_iff`.
- `Subgroup.IsLeftCosetMultiCover.filter_finiteIndex`,
  `AddSubgroup.IsLeftCosetMultiCover.filter_finiteIndex`.
- `Subgroup.IsLeftCosetMultiCover.le_sum_inv_index`,
  `AddSubgroup.IsLeftCosetMultiCover.le_sum_inv_index`,
  `Subgroup.IsLeftCosetMultiCover.sum_inv_index_eq_iff`,
  `Subgroup.IsLeftCosetMultiCover.exists_finiteIndex_and_mul_index_le_card`.
- `AddSubgroup.twoZMultiCoverSubgroup`, `AddSubgroup.twoZMultiCoverRep`,
  `AddSubgroup.isLeftCosetMultiCover_twoZMultiCover`,
  `AddSubgroup.sum_inv_index_twoZMultiCover`, `AddSubgroup.ncard_kleinFour_one_zero`,
  `AddSubgroup.not_isLeftCosetMultiCover_kleinFour`, `AddSubgroup.puncturedTwoZCoverSet`,
  `AddSubgroup.two_le_ncard_puncturedTwoZCoverSet`,
  `AddSubgroup.not_isAddCoset_puncturedTwoZCoverSet_two`,
  `AddSubgroup.ncard_puncturedTwoZCoverSet_erase_four_zero`.

## References

* Anton A. Klyachko, Mikhail S. Terekhov, *Invariant systems of weighted representatives*,
  arXiv:2306.11883 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise BigOperators

namespace Subgroup

/-! ### 1. Multiple left-coset coverings and basic API -/

section Defs

variable {G ι κ : Type*} [Group G]

/-- A finite left-coset family `(g i • H i)_{i ∈ s}` is a *`k`-fold left-coset covering* of `G`
if every element `x : G` belongs to at least `k` left cosets in the family (indexed by `i ∈ s`). -/
@[to_additive /-- A finite left-coset family `(g i +ᵥ H i)_{i ∈ s}` is a *`k`-fold left-coset
covering* of `G` if every element `x : G` belongs to at least `k` left cosets in the family
(indexed by `i ∈ s`). -/]
def IsLeftCosetMultiCover (k : ℕ) (s : Finset ι) (H : ι → Subgroup G) (g : ι → G) : Prop :=
  ∀ x : G, k ≤ ({i : ι | i ∈ s ∧ x ∈ g i • (H i : Set G)} : Set ι).ncard

/-- Definitional equality for `Subgroup.IsLeftCosetMultiCover`. -/
@[to_additive /-- Definitional equality for `AddSubgroup.IsLeftCosetMultiCover`. -/]
theorem isLeftCosetMultiCover_def (k : ℕ) (s : Finset ι) (H : ι → Subgroup G) (g : ι → G) :
    IsLeftCosetMultiCover k s H g =
      (∀ x : G, k ≤ ({i : ι | i ∈ s ∧ x ∈ g i • (H i : Set G)} : Set ι).ncard) :=
  (rfl)

/-- Pointwise `Set.ncard` characterization of `Subgroup.IsLeftCosetMultiCover`. -/
@[to_additive /-- Pointwise `Set.ncard` characterization of
`AddSubgroup.IsLeftCosetMultiCover`. -/]
theorem isLeftCosetMultiCover_iff {k : ℕ} {s : Finset ι} {H : ι → Subgroup G} {g : ι → G} :
    IsLeftCosetMultiCover k s H g ↔
      ∀ x : G, k ≤ ({i : ι | i ∈ s ∧ x ∈ g i • (H i : Set G)} : Set ι).ncard :=
  Iff.rfl

@[to_additive]
private lemma finite_mem_coset_set (s : Finset ι) (H : ι → Subgroup G) (g : ι → G) (x : G) :
    ({i : ι | i ∈ s ∧ x ∈ g i • (H i : Set G)} : Set ι).Finite :=
  s.finite_toSet.subset fun _ hi ↦ hi.1

/-- Characterization of `Subgroup.IsLeftCosetMultiCover` via `Finset.filter` and `Finset.card`. -/
@[to_additive /-- Characterization of `AddSubgroup.IsLeftCosetMultiCover` via `Finset.filter` and
`Finset.card`. -/]
theorem isLeftCosetMultiCover_iff_card_filter {H : ι → Subgroup G} {g : ι → G}
    [∀ x : G, DecidablePred fun i ↦ x ∈ g i • (H i : Set G)] {k : ℕ} {s : Finset ι} :
    IsLeftCosetMultiCover k s H g ↔
      ∀ x : G, k ≤ (s.filter fun i ↦ x ∈ g i • (H i : Set G)).card := by
  refine forall_congr' fun x ↦ ?_
  have hset : ({i : ι | i ∈ s ∧ x ∈ g i • (H i : Set G)} : Set ι) =
      ((s.filter fun i ↦ x ∈ g i • (H i : Set G) : Finset ι) : Set ι) := by
    ext i; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter]
  rw [hset, Set.ncard_coe_finset]

/-- Every finite left-coset family forms a `0`-fold left-coset covering of `G`. -/
@[to_additive /-- Every finite left-coset family forms a `0`-fold left-coset covering of `G`. -/]
theorem isLeftCosetMultiCover_zero (s : Finset ι) (H : ι → Subgroup G) (g : ι → G) :
    IsLeftCosetMultiCover 0 s H g :=
  fun _ ↦ Nat.zero_le _

/-- A finite left-coset family forms a `1`-fold left-coset covering of `G` iff its union equals
`G`. -/
@[to_additive isLeftCosetMultiCover_one_iff /-- A finite left-coset family forms a `1`-fold
left-coset covering of `G` iff its union equals `G`. -/]
theorem isLeftCosetMultiCover_one_iff {s : Finset ι} {H : ι → Subgroup G} {g : ι → G} :
    IsLeftCosetMultiCover 1 s H g ↔ ⋃ i ∈ s, g i • (H i : Set G) = Set.univ := by
  rw [isLeftCosetMultiCover_iff, Set.eq_univ_iff_forall]
  refine forall_congr' fun x ↦ ?_
  rw [Nat.succ_le_iff, Set.ncard_pos (finite_mem_coset_set s H g x)]
  simp only [Set.Nonempty, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]

/-- Lowering the multiplicity `k₁ ≤ k₂` preserves `Subgroup.IsLeftCosetMultiCover`. -/
@[to_additive]
theorem IsLeftCosetMultiCover.mono_left {k₁ k₂ : ℕ} {s : Finset ι} {H : ι → Subgroup G}
    {g : ι → G} (h : IsLeftCosetMultiCover k₂ s H g) (hk : k₁ ≤ k₂) :
    IsLeftCosetMultiCover k₁ s H g :=
  fun x ↦ hk.trans (h x)

/-- Enlarging the index finset `s ⊆ t` preserves `Subgroup.IsLeftCosetMultiCover`. -/
@[to_additive]
theorem IsLeftCosetMultiCover.mono_subset {k : ℕ} {s t : Finset ι} {H : ι → Subgroup G}
    {g : ι → G} (h : IsLeftCosetMultiCover k s H g) (hst : s ⊆ t) :
    IsLeftCosetMultiCover k t H g := by
  intro x
  exact (h x).trans (Set.ncard_le_ncard (fun _ hi ↦ ⟨hst hi.1, hi.2⟩)
    (finite_mem_coset_set t H g x))

/-- Enlarging each subgroup `H i ≤ K i` on `s` preserves `Subgroup.IsLeftCosetMultiCover`. -/
@[to_additive]
theorem IsLeftCosetMultiCover.mono_subgroup {k : ℕ} {s : Finset ι} {H K : ι → Subgroup G}
    {g : ι → G} (h : IsLeftCosetMultiCover k s H g) (hHK : ∀ i ∈ s, H i ≤ K i) :
    IsLeftCosetMultiCover k s K g := by
  intro x
  refine (h x).trans (Set.ncard_le_ncard (fun i hi ↦ ⟨hi.1, ?_⟩)
    (finite_mem_coset_set s K g x))
  have hi2 := hi.2
  rw [mem_leftCoset_iff, SetLike.mem_coe] at hi2 ⊢
  exact hHK i hi.1 hi2

/-- In any `k`-fold left-coset covering indexed by `s`, the multiplicity satisfies `k ≤ s.card`. -/
@[to_additive]
theorem IsLeftCosetMultiCover.le_card {k : ℕ} {s : Finset ι} {H : ι → Subgroup G} {g : ι → G}
    (h : IsLeftCosetMultiCover k s H g) : k ≤ s.card := by
  calc k ≤ ({i : ι | i ∈ s ∧ (1 : G) ∈ g i • (H i : Set G)} : Set ι).ncard := h 1
    _ ≤ (s : Set ι).ncard := Set.ncard_le_ncard (fun _ hi ↦ hi.1) s.finite_toSet
    _ = s.card := Set.ncard_coe_finset s

/-- Every `k`-fold left-coset covering with `0 < k` is indexed by a nonempty `Finset`. -/
@[to_additive]
theorem IsLeftCosetMultiCover.nonempty {k : ℕ} {s : Finset ι} {H : ι → Subgroup G} {g : ι → G}
    (h : IsLeftCosetMultiCover k s H g) (hk : 0 < k) : s.Nonempty :=
  Finset.card_pos.mp (hk.trans_le h.le_card)

/-- Reindexing along `e : κ ↪ ι` preserves `k`-fold left-coset coverings. -/
@[to_additive]
theorem isLeftCosetMultiCover_map (e : κ ↪ ι) {k : ℕ} {s : Finset κ} {H : ι → Subgroup G}
    {g : ι → G} :
    IsLeftCosetMultiCover k (s.map e) H g ↔ IsLeftCosetMultiCover k s (H ∘ e) (g ∘ e) := by
  simp only [isLeftCosetMultiCover_iff]
  refine forall_congr' fun x ↦ ?_
  have himg : ({i : ι | i ∈ s.map e ∧ x ∈ g i • (H i : Set G)} : Set ι) =
      e '' ({a : κ | a ∈ s ∧ x ∈ g (e a) • (H (e a) : Set G)} : Set κ) := by
    ext i
    simp only [Set.mem_ofPred_eq, Finset.mem_map, Set.mem_image]
    exact ⟨fun ⟨⟨a, ha, hai⟩, hx⟩ ↦ ⟨a, ⟨ha, hai ▸ hx⟩, hai⟩,
      fun ⟨a, ⟨ha, hx⟩, hai⟩ ↦ ⟨⟨a, ha, hai⟩, hai ▸ hx⟩⟩
  rw [himg, Set.ncard_image_of_injective _ e.injective]
  rfl

/-- Reindexing along an equivalence `e : κ ≃ ι` preserves `k`-fold left-coset coverings. -/
@[to_additive]
theorem isLeftCosetMultiCover_equiv (e : κ ≃ ι) {k : ℕ} {s : Finset κ} {H : ι → Subgroup G}
    {g : ι → G} :
    IsLeftCosetMultiCover k (s.map e.toEmbedding) H g ↔
      IsLeftCosetMultiCover k s (H ∘ e) (g ∘ e) :=
  isLeftCosetMultiCover_map e.toEmbedding

/-- Left translation of coset representatives by `x : G` preserves `k`-fold coverings. -/
@[to_additive]
theorem isLeftCosetMultiCover_mul_left (x : G) {k : ℕ} {s : Finset ι} {H : ι → Subgroup G}
    {g : ι → G} :
    IsLeftCosetMultiCover k s H (fun i ↦ x * g i) ↔ IsLeftCosetMultiCover k s H g := by
  have hmem : ∀ (i : ι) (y : G),
      x * y ∈ (x * g i) • (H i : Set G) ↔ y ∈ g i • (H i : Set G) := fun i y ↦ by
    rw [mem_leftCoset_iff, mem_leftCoset_iff, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  simp only [isLeftCosetMultiCover_iff]
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · simpa only [hmem] using h (x * y)
  · have hset : ({i : ι | i ∈ s ∧ y ∈ (x * g i) • (H i : Set G)} : Set ι) =
        {i : ι | i ∈ s ∧ x⁻¹ * y ∈ g i • (H i : Set G)} := by
      ext i
      simp only [Set.mem_ofPred_eq, and_congr_right_iff]
      intro _
      have hy := hmem i (x⁻¹ * y)
      rwa [mul_inv_cancel_left] at hy
    rw [hset]
    exact h (x⁻¹ * y)

@[to_additive]
private lemma preimage_mk'_smul_map_multi {N H : Subgroup G} [N.Normal] (hNH : N ≤ H) (a : G) :
    QuotientGroup.mk' N ⁻¹'
      (QuotientGroup.mk' N a • ((H.map (QuotientGroup.mk' N) : Subgroup (G ⧸ N)) : Set (G ⧸ N))) =
      a • (H : Set G) := by
  ext x
  simp only [Set.mem_preimage, mem_leftCoset_iff, SetLike.mem_coe, ← map_inv, ← map_mul, mem_map]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hax ↦ ⟨a⁻¹ * x, hax, rfl⟩⟩
  have hker : y⁻¹ * (a⁻¹ * x) ∈ (QuotientGroup.mk' N).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hyx, inv_mul_cancel]
  rw [QuotientGroup.ker_mk'] at hker
  have hmul := H.mul_mem hy (hNH hker)
  rwa [mul_inv_cancel_left] at hmul

/-- **Normal-quotient descent for `k`-fold coverings**: when `N` is normal and `N ≤ H i` on `s`,
`k`-fold left-coset coverings are preserved and reflected along `QuotientGroup.mk' N`. -/
@[to_additive /-- **Normal-quotient descent for `k`-fold coverings**: when `N` is normal and
`N ≤ H i` on `s`, `k`-fold left-coset coverings are preserved and reflected along
`QuotientAddGroup.mk' N`. -/]
theorem isLeftCosetMultiCover_map_mk'_iff {N : Subgroup G} [N.Normal] {k : ℕ} {s : Finset ι}
    {H : ι → Subgroup G} {g : ι → G} (hNH : ∀ i ∈ s, N ≤ H i) :
    IsLeftCosetMultiCover k s (fun i ↦ (H i).map (QuotientGroup.mk' N))
      (fun i ↦ QuotientGroup.mk' N (g i)) ↔ IsLeftCosetMultiCover k s H g := by
  have hsurj := QuotientGroup.mk'_surjective N
  simp only [isLeftCosetMultiCover_iff]
  have hcongr : ∀ x : G,
      ({i : ι | i ∈ s ∧ QuotientGroup.mk' N x ∈ QuotientGroup.mk' N (g i) •
        (((H i).map (QuotientGroup.mk' N) : Subgroup (G ⧸ N)) : Set (G ⧸ N))} : Set ι) =
      {i : ι | i ∈ s ∧ x ∈ g i • (H i : Set G)} := fun x ↦ by
    ext i
    simp only [Set.mem_ofPred_eq, and_congr_right_iff]
    intro hi
    rw [← Set.mem_preimage, preimage_mk'_smul_map_multi (hNH i hi) (g i)]
  refine ⟨fun h x ↦ hcongr x ▸ h (QuotientGroup.mk' N x), fun h q ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hsurj q
  rw [hcongr x]
  exact h x

end Defs

/-! ### 2. Sun's infinite-index omission theorem -/

section SunOmission

variable {G ι : Type*} [Group G]

/-- **Sun's infinite-index omission theorem**: in any finite `k`-fold left-coset covering of `G`,
omitting all cosets of infinite-index subgroups still leaves a `k`-fold left-coset covering of
`G`. -/
@[to_additive /-- **Sun's infinite-index omission theorem**: in any finite `k`-fold left-coset
covering of `G`, omitting all cosets of infinite-index additive subgroups still leaves a `k`-fold
left-coset covering of `G`. -/]
theorem IsLeftCosetMultiCover.filter_finiteIndex
    [DecidablePred (FiniteIndex : Subgroup G → Prop)] {k : ℕ} {s : Finset ι}
    {H : ι → Subgroup G} {g : ι → G} (h : IsLeftCosetMultiCover k s H g) :
    IsLeftCosetMultiCover k (s.filter fun i ↦ (H i).FiniteIndex) H g := by
  classical
  by_contra hnot
  rw [isLeftCosetMultiCover_iff] at hnot
  push Not at hnot
  obtain ⟨x₀, hx₀⟩ := hnot
  set sFin : Finset ι := s.filter fun i ↦ (H i).FiniteIndex
  set sInf : Finset ι := s.filter fun i ↦ ¬ (H i).FiniteIndex
  set D : Subgroup G := ⨅ i ∈ sFin, H i
  have hD : D.FiniteIndex := finiteIndex_iInf' _ fun i hi ↦ (Finset.mem_filter.mp hi).2
  let _ : Fintype (G ⧸ D) := fintypeQuotientOfFiniteIndex
  have hcoset_eq : ∀ y ∈ x₀ • (D : Set G),
      ({i : ι | i ∈ sFin ∧ y ∈ g i • (H i : Set G)} : Set ι) =
      {i : ι | i ∈ sFin ∧ x₀ ∈ g i • (H i : Set G)} := fun y hy ↦ by
    ext i
    simp only [Set.mem_ofPred_eq, and_congr_right_iff]
    intro hi
    rw [mem_leftCoset_iff, SetLike.mem_coe] at hy
    have hyH : x₀⁻¹ * y ∈ H i := (iInf₂_le i hi : D ≤ H i) hy
    rw [mem_leftCoset_iff, SetLike.mem_coe, mem_leftCoset_iff, SetLike.mem_coe]
    refine ⟨fun hyi ↦ ?_, fun hx0i ↦ ?_⟩
    · have hmul := (H i).mul_mem hyi ((H i).inv_mem hyH)
      rwa [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at hmul
    · have hmul := (H i).mul_mem hx0i hyH
      rwa [mul_assoc, mul_inv_cancel_left] at hmul
  have hsub_inf : x₀ • (D : Set G) ⊆ ⋃ j ∈ sInf, g j • (H j : Set G) := by
    intro y hy
    let AFin : Set ι := {i : ι | i ∈ sFin ∧ y ∈ g i • (H i : Set G)}
    let AInf : Set ι := {i : ι | i ∈ sInf ∧ y ∈ g i • (H i : Set G)}
    have hunion : ({i : ι | i ∈ s ∧ y ∈ g i • (H i : Set G)} : Set ι) = AFin ∪ AInf := by
      ext i
      simp only [AFin, AInf, sFin, sInf, Set.mem_union, Set.mem_ofPred_eq, Finset.mem_filter]
      tauto
    have hdisj : Disjoint AFin AInf := Set.disjoint_left.mpr fun i hi1 hi2 ↦
      (Finset.mem_filter.mp hi2.1).2 (Finset.mem_filter.mp hi1.1).2
    have hsum_ncard :
        ({i : ι | i ∈ s ∧ y ∈ g i • (H i : Set G)} : Set ι).ncard =
        AFin.ncard + AInf.ncard := by
      rw [hunion, Set.ncard_union_eq hdisj (finite_mem_coset_set sFin H g y)
        (finite_mem_coset_set sInf H g y)]
    have hFin_lt : AFin.ncard < k := by
      simpa only [AFin, hcoset_eq y hy] using hx₀
    have hk_le : k ≤ AFin.ncard + AInf.ncard := hsum_ncard ▸ h y
    have hInf_pos : 0 < AInf.ncard := by omega
    obtain ⟨j, hj⟩ := (Set.ncard_pos (finite_mem_coset_set sInf H g y)).mp hInf_pos
    exact Set.mem_iUnion₂.mpr ⟨j, hj.1, hj.2⟩
  let t : Finset ((G ⧸ D) × ι) := Finset.univ ×ˢ sInf
  let H' : (G ⧸ D) × ι → Subgroup G := fun p ↦ H p.2
  let g' : (G ⧸ D) × ι → G := fun p ↦ p.1.out * x₀⁻¹ * g p.2
  have hcovers : ⋃ p ∈ t, g' p • (H' p : Set G) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro z
    set q : G ⧸ D := (z : G ⧸ D)
    have hqz : q.out⁻¹ * z ∈ D :=
      QuotientGroup.leftRel_apply.mp (Quotient.exact' (QuotientGroup.out_eq' q))
    have hy_mem : x₀ * (q.out⁻¹ * z) ∈ x₀ • (D : Set G) := by
      rw [mem_leftCoset_iff, SetLike.mem_coe, inv_mul_cancel_left]
      exact hqz
    obtain ⟨j, hj_sInf, hj_mem⟩ := Set.mem_iUnion₂.mp (hsub_inf hy_mem)
    refine Set.mem_iUnion₂.mpr ⟨(q, j), Finset.mem_product.mpr ⟨Finset.mem_univ q, hj_sInf⟩, ?_⟩
    rw [mem_leftCoset_iff, SetLike.mem_coe] at hj_mem ⊢
    simpa only [g', H', mul_inv_rev, inv_inv, mul_assoc] using hj_mem
  obtain ⟨p, hp_mem, hp_fin⟩ := exists_finiteIndex_of_leftCoset_cover hcovers
  exact (Finset.mem_filter.mp (Finset.mem_product.mp hp_mem).2).2 hp_fin

end SunOmission

/-! ### 3. Sun's index-reciprocal bound and exactness criteria -/

section SunBound

variable {G ι : Type*} [Group G]

@[to_additive]
private lemma sum_inv_index_mul_index_biInf_eq_sum_card {t : Finset ι} {H : ι → Subgroup G}
    (g : ι → G) (hfin : ∀ i ∈ t, (H i).FiniteIndex) :
    let _ : (⨅ i ∈ t, H i).FiniteIndex := finiteIndex_iInf' _ hfin
    let _ : Fintype (G ⧸ ⨅ i ∈ t, H i) := fintypeQuotientOfFiniteIndex
    (∑ i ∈ t, ((H i).index : ℚ)⁻¹) * (((⨅ i ∈ t, H i).index : ℕ) : ℚ) =
      ∑ q : G ⧸ ⨅ i ∈ t, H i,
        ((({i : ι | i ∈ t ∧ q.out ∈ g i • (H i : Set G)} : Set ι).ncard : ℕ) : ℚ) := by
  classical
  set D : Subgroup G := ⨅ i ∈ t, H i
  have hD : D.FiniteIndex := finiteIndex_iInf' _ hfin
  let _ : Fintype (G ⧸ D) := fintypeQuotientOfFiniteIndex
  have hrel_card : ∀ i (hi : i ∈ t),
      (Finset.univ.filter fun q : G ⧸ D ↦ q.out ∈ g i • (H i : Set G)).card =
        D.relIndex (H i) := fun i hi ↦ by
    have hDK : D ≤ H i := iInf₂_le i hi
    have hfilt : (Finset.univ.filter fun q : G ⧸ D ↦ q.out ∈ g i • (H i : Set G)) =
        Finset.univ.filter fun q : G ⧸ D ↦ quotientMapOfLE hDK q = (g i : G ⧸ H i) := by
      refine Finset.filter_congr fun q _ ↦ ?_
      conv_rhs => rw [← QuotientGroup.out_eq' q]
      rw [quotientMapOfLE_apply_mk, eq_comm, QuotientGroup.eq, mem_leftCoset_iff, SetLike.mem_coe]
    rw [hfilt, ← card_fiber_quotientMapOfLE hDK (g i : G ⧸ H i), Nat.card_eq_fintype_card,
      Fintype.card_of_subtype]
    intro q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hsum_nat :
      (∑ i ∈ t, D.relIndex (H i)) =
        ∑ q : G ⧸ D, ({i : ι | i ∈ t ∧ q.out ∈ g i • (H i : Set G)} : Set ι).ncard := by
    calc (∑ i ∈ t, D.relIndex (H i))
        = ∑ i ∈ t, (Finset.univ.filter fun q : G ⧸ D ↦ q.out ∈ g i • (H i : Set G)).card :=
            Finset.sum_congr rfl fun i hi ↦ (hrel_card i hi).symm
      _ = ∑ i ∈ t, ∑ q : G ⧸ D, if q.out ∈ g i • (H i : Set G) then 1 else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.card_filter]
      _ = ∑ q : G ⧸ D, ∑ i ∈ t, if q.out ∈ g i • (H i : Set G) then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ q : G ⧸ D, ({i : ι | i ∈ t ∧ q.out ∈ g i • (H i : Set G)} : Set ι).ncard := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            have hset : ({i : ι | i ∈ t ∧ q.out ∈ g i • (H i : Set G)} : Set ι) =
                ((t.filter fun i ↦ q.out ∈ g i • (H i : Set G) : Finset ι) : Set ι) := by
              ext i; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter]
            rw [hset, Set.ncard_coe_finset, Finset.card_filter]
  calc (∑ i ∈ t, ((H i).index : ℚ)⁻¹) * (D.index : ℚ)
      = ∑ i ∈ t, ((H i).index : ℚ)⁻¹ * (D.index : ℚ) := Finset.sum_mul _ _ _
    _ = ∑ i ∈ t, (D.relIndex (H i) : ℚ) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_fin : (H i).FiniteIndex := hfin i hi
        rw [← relIndex_mul_index (iInf₂_le i hi : D ≤ H i), Nat.cast_mul,
          mul_comm (D.relIndex (H i) : ℚ),
          inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hi_fin.index_ne_zero)]
    _ = ((∑ i ∈ t, D.relIndex (H i) : ℕ) : ℚ) := by rw [Nat.cast_sum]
    _ = ∑ q : G ⧸ D,
          ((({i : ι | i ∈ t ∧ q.out ∈ g i • (H i : Set G)} : Set ι).ncard : ℕ) : ℚ) := by
        rw [hsum_nat, Nat.cast_sum]

@[to_additive]
private lemma sum_inv_index_filter_finiteIndex_eq {s : Finset ι} {H : ι → Subgroup G}
    [DecidablePred (FiniteIndex : Subgroup G → Prop)] :
    (∑ i ∈ s.filter fun i ↦ (H i).FiniteIndex, ((H i).index : ℚ)⁻¹) =
      ∑ i ∈ s, ((H i).index : ℚ)⁻¹ := by
  rw [← Finset.sum_filter_add_sum_filter_not s fun i ↦ (H i).FiniteIndex]
  have hzero : (∑ i ∈ s.filter fun i ↦ ¬ (H i).FiniteIndex, ((H i).index : ℚ)⁻¹) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [not_finiteIndex_iff.mp (Finset.mem_filter.mp hi).2, Nat.cast_zero, inv_zero]
  rw [hzero, add_zero]

/-- **Sun's index-reciprocal bound**: in any finite `k`-fold left-coset covering
`(g i • H i)_{i ∈ s}` of `G`, `(k : ℚ) ≤ ∑ i ∈ s, ((H i).index : ℚ)⁻¹`, where infinite-index
subgroups automatically contribute `0⁻¹ = 0`. -/
@[to_additive le_sum_inv_index /-- **Sun's index-reciprocal bound**: in any finite `k`-fold
left-coset covering `(g i +ᵥ H i)_{i ∈ s}` of `G`, `(k : ℚ) ≤ ∑ i ∈ s, ((H i).index : ℚ)⁻¹`,
where infinite-index additive subgroups automatically contribute `0⁻¹ = 0`. -/]
theorem IsLeftCosetMultiCover.le_sum_inv_index {k : ℕ} {s : Finset ι} {H : ι → Subgroup G}
    {g : ι → G} (h : IsLeftCosetMultiCover k s H g) :
    (k : ℚ) ≤ ∑ i ∈ s, ((H i).index : ℚ)⁻¹ := by
  classical
  set t : Finset ι := s.filter fun i ↦ (H i).FiniteIndex
  have ht : IsLeftCosetMultiCover k t H g := h.filter_finiteIndex
  have hfin : ∀ i ∈ t, (H i).FiniteIndex := fun _ hi ↦ (Finset.mem_filter.mp hi).2
  set D : Subgroup G := ⨅ i ∈ t, H i
  have hD : D.FiniteIndex := finiteIndex_iInf' _ hfin
  let _ : Fintype (G ⧸ D) := fintypeQuotientOfFiniteIndex
  have hD_card : D.index = Fintype.card (G ⧸ D) := by
    rw [index_eq_card, Nat.card_eq_fintype_card]
  have hD_pos : (0 : ℚ) < (D.index : ℚ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD.index_ne_zero)
  refine le_of_mul_le_mul_right ?_ hD_pos
  rw [← sum_inv_index_filter_finiteIndex_eq, sum_inv_index_mul_index_biInf_eq_sum_card g hfin]
  calc (k : ℚ) * (D.index : ℚ)
      = ∑ _q : G ⧸ D, (k : ℚ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, hD_card]
    _ ≤ ∑ q : G ⧸ D,
          ((({i : ι | i ∈ t ∧ q.out ∈ g i • (H i : Set G)} : Set ι).ncard : ℕ) : ℚ) :=
          Finset.sum_le_sum fun q _ ↦ Nat.cast_le.mpr (ht q.out)

/-- **Sun's exactness criterion for `k`-fold coverings**: for a finite `k`-fold left-coset covering
`(g i • H i)_{i ∈ s}` of `G`, equality `∑ i ∈ s, ((H i).index : ℚ)⁻¹ = k` holds iff every element
`x : G` belongs to exactly `k` finite-index cosets in the family. -/
@[to_additive sum_inv_index_eq_iff /-- **Sun's exactness criterion for `k`-fold coverings**: for a
finite `k`-fold left-coset covering `(g i +ᵥ H i)_{i ∈ s}` of `G`, equality
`∑ i ∈ s, ((H i).index : ℚ)⁻¹ = k` holds iff every element `x : G` belongs to exactly `k`
finite-index cosets in the family. -/]
theorem IsLeftCosetMultiCover.sum_inv_index_eq_iff {k : ℕ} {s : Finset ι} {H : ι → Subgroup G}
    {g : ι → G} (h : IsLeftCosetMultiCover k s H g) :
    (∑ i ∈ s, ((H i).index : ℚ)⁻¹) = (k : ℚ) ↔
      ∀ x : G, ({i : ι | i ∈ s ∧ (H i).FiniteIndex ∧ x ∈ g i • (H i : Set G)} : Set ι).ncard =
        k := by
  classical
  set t : Finset ι := s.filter fun i ↦ (H i).FiniteIndex
  have ht : IsLeftCosetMultiCover k t H g := h.filter_finiteIndex
  have hfin : ∀ i ∈ t, (H i).FiniteIndex := fun _ hi ↦ (Finset.mem_filter.mp hi).2
  set D : Subgroup G := ⨅ i ∈ t, H i
  have hD : D.FiniteIndex := finiteIndex_iInf' _ hfin
  let _ : Fintype (G ⧸ D) := fintypeQuotientOfFiniteIndex
  have hD_card : D.index = Fintype.card (G ⧸ D) := by
    rw [index_eq_card, Nat.card_eq_fintype_card]
  have hD_ne : (D.index : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.index_ne_zero
  have hset_congr : ∀ x : G,
      ({i : ι | i ∈ s ∧ (H i).FiniteIndex ∧ x ∈ g i • (H i : Set G)} : Set ι) =
      {i : ι | i ∈ t ∧ x ∈ g i • (H i : Set G)} := fun x ↦ by
    ext i; simp only [t, Set.mem_ofPred_eq, Finset.mem_filter, and_assoc]
  have hout_eq : ∀ x : G,
      ({i : ι | i ∈ t ∧ x ∈ g i • (H i : Set G)} : Set ι) =
      {i : ι | i ∈ t ∧ (x : G ⧸ D).out ∈ g i • (H i : Set G)} := fun x ↦ by
    ext i
    simp only [Set.mem_ofPred_eq, and_congr_right_iff]
    intro hi
    have hDx : ((x : G ⧸ D).out)⁻¹ * x ∈ D :=
      QuotientGroup.leftRel_apply.mp (Quotient.exact' (QuotientGroup.out_eq' (x : G ⧸ D)))
    have hxH : ((x : G ⧸ D).out)⁻¹ * x ∈ H i := (iInf₂_le i hi : D ≤ H i) hDx
    rw [mem_leftCoset_iff, SetLike.mem_coe, mem_leftCoset_iff, SetLike.mem_coe]
    refine ⟨fun hx ↦ ?_, fun hout ↦ ?_⟩
    · have hmul := (H i).mul_mem hx ((H i).inv_mem hxH)
      rwa [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at hmul
    · have hmul := (H i).mul_mem hout hxH
      rwa [mul_assoc, mul_inv_cancel_left] at hmul
  rw [← mul_left_inj' hD_ne, ← sum_inv_index_filter_finiteIndex_eq,
    sum_inv_index_mul_index_biInf_eq_sum_card g hfin]
  have hsum_k : (k : ℚ) * (D.index : ℚ) = ∑ _q : G ⧸ D, (k : ℚ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, hD_card]
  rw [hsum_k]
  constructor
  · intro heq x
    have hq_all := (Finset.sum_eq_sum_iff_of_le (fun q _ ↦ Nat.cast_le.mpr (ht q.out))).mp heq.symm
    have hx_q := hq_all (x : G ⧸ D) (Finset.mem_univ _)
    rw [hset_congr x, hout_eq x]
    exact (Nat.cast_inj (R := ℚ)).mp hx_q.symm
  · intro hall
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hq := hall q.out
    rw [hset_congr q.out] at hq
    exact congrArg (Nat.cast (R := ℚ)) hq

/-- **Neumann–Sun index bound for `k`-fold coverings**: in any finite `k`-fold left-coset covering
`(g i • H i)_{i ∈ s}` with `0 < k`, at least one `H i` (`i ∈ s`) has finite index satisfying
`k * (H i).index ≤ s.card`. -/
@[to_additive exists_finiteIndex_and_mul_index_le_card /-- **Neumann–Sun index bound for `k`-fold
coverings**: in any finite `k`-fold left-coset covering `(g i +ᵥ H i)_{i ∈ s}` with `0 < k`, at
least one `H i` (`i ∈ s`) has finite index satisfying `k * (H i).index ≤ s.card`. -/]
theorem IsLeftCosetMultiCover.exists_finiteIndex_and_mul_index_le_card {k : ℕ} {s : Finset ι}
    {H : ι → Subgroup G} {g : ι → G} (h : IsLeftCosetMultiCover k s H g) (hk : 0 < k) :
    ∃ i ∈ s, (H i).FiniteIndex ∧ k * (H i).index ≤ s.card := by
  classical
  by_contra hno
  push Not at hno
  set t : Finset ι := s.filter fun i ↦ (H i).FiniteIndex
  have hs_pos : 0 < s.card := hk.trans_le h.le_card
  have hle_sum : (k : ℚ) ≤ ∑ i ∈ t, ((H i).index : ℚ)⁻¹ := by
    rw [sum_inv_index_filter_finiteIndex_eq]
    exact h.le_sum_inv_index
  rcases t.eq_empty_or_nonempty with ht_empty | ht_nonempty
  · rw [ht_empty, Finset.sum_empty] at hle_sum
    have hk_q : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
    exact hk_q.not_ge hle_sum
  · have hlt_i : ∀ i ∈ t, ((H i).index : ℚ)⁻¹ < (k : ℚ) / (s.card : ℚ) := fun i hi ↦ by
      obtain ⟨hi_s, hi_fin⟩ := Finset.mem_filter.mp hi
      have hidx_pos : (0 : ℚ) < ((H i).index : ℚ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi_fin.index_ne_zero)
      have hs_pos_q : (0 : ℚ) < (s.card : ℚ) := Nat.cast_pos.mpr hs_pos
      have hlt_q : (s.card : ℚ) < (k : ℚ) * ((H i).index : ℚ) := by
        exact_mod_cast hno i hi_s hi_fin
      rw [inv_eq_one_div, div_lt_div_iff₀ hidx_pos hs_pos_q, one_mul]
      simpa only [mul_comm] using hlt_q
    have hsum_lt :
        (∑ i ∈ t, ((H i).index : ℚ)⁻¹) < ∑ _i ∈ t, (k : ℚ) / (s.card : ℚ) :=
      Finset.sum_lt_sum_of_nonempty ht_nonempty hlt_i
    have ht_le_s : (t.card : ℚ) ≤ (s.card : ℚ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
    have hbound : (∑ _i ∈ t, (k : ℚ) / (s.card : ℚ)) ≤ (k : ℚ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc']
      exact div_le_of_le_mul₀ (Nat.cast_nonneg s.card) (Nat.cast_nonneg k)
        (by rw [mul_comm (k : ℚ)]; exact mul_le_mul_of_nonneg_right ht_le_s (Nat.cast_nonneg k))
    exact (hle_sum.trans_lt (hsum_lt.trans_le hbound)).false

end SunBound

end Subgroup

/-! ### 4. Concrete examples and sharpness witnesses on `ℤ` and `ZMod 2 × ZMod 2` -/

namespace AddSubgroup

section MultiCoverWitnesses

/-- Positive `2`-fold coset covering subgroups on `ℤ`, repeating `2ℤ` four times. -/
def twoZMultiCoverSubgroup : Fin 4 → AddSubgroup ℤ :=
  fun _ ↦ zmultiples 2

/-- Coset representatives `(0, 1, 0, 1)` for `AddSubgroup.twoZMultiCoverSubgroup` on `ℤ`. -/
def twoZMultiCoverRep : Fin 4 → ℤ
  | 0 | 2 => 0
  | 1 | 3 => 1

/-- Each subgroup in `AddSubgroup.twoZMultiCoverSubgroup` has index `2` in `ℤ`. -/
theorem index_twoZMultiCoverSubgroup (i : Fin 4) : (twoZMultiCoverSubgroup i).index = 2 := by
  simp only [twoZMultiCoverSubgroup, Int.index_zmultiples]
  decide

/-- Positive `k = 2` witness on `ℤ`: `(2ℤ, 1 + 2ℤ, 2ℤ, 1 + 2ℤ)` is a `2`-fold left-coset covering
of `ℤ`. -/
theorem isLeftCosetMultiCover_twoZMultiCover :
    IsLeftCosetMultiCover 2 Finset.univ twoZMultiCoverSubgroup twoZMultiCoverRep := by
  rw [isLeftCosetMultiCover_iff]
  intro x
  have hmem : ∀ i : Fin 4, x ∈ twoZMultiCoverRep i +ᵥ (twoZMultiCoverSubgroup i : Set ℤ) ↔
      match i with | 0 | 2 => x % 2 = 0 | 1 | 3 => x % 2 = 1 := fun i ↦ by
    rw [mem_leftAddCoset_iff, SetLike.mem_coe]
    match i with
    | 0 | 2 => simp only [twoZMultiCoverRep, twoZMultiCoverSubgroup, neg_zero, zero_add,
        Int.mem_zmultiples_iff]; omega
    | 1 | 3 => simp only [twoZMultiCoverRep, twoZMultiCoverSubgroup,
        Int.mem_zmultiples_iff]; omega
  rcases Int.emod_two_eq_zero_or_one x with h0 | h1
  · have hset : ({i : Fin 4 | i ∈ (Finset.univ : Finset (Fin 4)) ∧
        x ∈ twoZMultiCoverRep i +ᵥ (twoZMultiCoverSubgroup i : Set ℤ)} : Set (Fin 4)) =
        {0, 2} := by
      ext i; fin_cases i <;> simp [hmem, h0]
    rw [hset, Set.ncard_pair (by decide)]
  · have hset : ({i : Fin 4 | i ∈ (Finset.univ : Finset (Fin 4)) ∧
        x ∈ twoZMultiCoverRep i +ᵥ (twoZMultiCoverSubgroup i : Set ℤ)} : Set (Fin 4)) =
        {1, 3} := by
      ext i; fin_cases i <;> simp [hmem, h1]
    rw [hset, Set.ncard_pair (by decide)]

/-- The index-reciprocal sum of `AddSubgroup.twoZMultiCoverSubgroup` equals `2`, witnessing equality
in Sun's index-reciprocal bound at `k = 2`. -/
theorem sum_inv_index_twoZMultiCover :
    (∑ i : Fin 4, ((twoZMultiCoverSubgroup i).index : ℚ)⁻¹) = 2 := by
  simp only [index_twoZMultiCoverSubgroup]
  norm_num [Fin.sum_univ_four]

/-- The Klein four-group covering `AddSubgroup.kleinFourCoverSubgroup` is a `1`-fold covering of
`ZMod 2 × ZMod 2`. -/
theorem isLeftCosetMultiCover_one_kleinFour :
    IsLeftCosetMultiCover 1 Finset.univ kleinFourCoverSubgroup (fun _ ↦ 0) :=
  isLeftCosetMultiCover_one_iff.mpr (isIrredundantLeftCosetCover_iff.mp
    isIrredundantLeftCosetCover_kleinFour).1

/-- On `ZMod 2 × ZMod 2`, the element `(1, 0)` lies in exactly `1` coset of
`AddSubgroup.kleinFourCoverSubgroup`. -/
theorem ncard_kleinFour_one_zero :
    ({i : Fin 3 | i ∈ (Finset.univ : Finset (Fin 3)) ∧
      ((1, 0) : ZMod 2 × ZMod 2) ∈
        (0 : ZMod 2 × ZMod 2) +ᵥ (kleinFourCoverSubgroup i : Set (ZMod 2 × ZMod 2))} :
      Set (Fin 3)).ncard = 1 := by
  classical
  let A : Set (Fin 3) := {i : Fin 3 | i ∈ (Finset.univ : Finset (Fin 3)) ∧
    ((1, 0) : ZMod 2 × ZMod 2) ∈
      (0 : ZMod 2 × ZMod 2) +ᵥ (kleinFourCoverSubgroup i : Set (ZMod 2 × ZMod 2))}
  have h1 : 1 ≤ A.ncard := isLeftCosetMultiCover_one_kleinFour (1, 0)
  have hle1 : A.ncard ≤ 1 := by
    by_contra hgt
    have h2 : 1 < A.ncard := by omega
    obtain ⟨i₁, hi₁, i₂, hi₂, hij⟩ := (Set.one_lt_ncard (Set.toFinite A)).mp h2
    have hx_ne : ((1, 0) : ZMod 2 × ZMod 2) ≠ (0, 0) := by decide
    have hmem_pair : ∀ k ∈ A,
        ({((0, 0) : ZMod 2 × ZMod 2), (1, 0)} : Set (ZMod 2 × ZMod 2)) =
        (kleinFourCoverSubgroup k : Set (ZMod 2 × ZMod 2)) := fun k hk ↦ by
      have hsub : ({((0, 0) : ZMod 2 × ZMod 2), (1, 0)} : Set (ZMod 2 × ZMod 2)) ⊆
          (kleinFourCoverSubgroup k : Set (ZMod 2 × ZMod 2)) := by
        rintro y (rfl | rfl)
        · exact (kleinFourCoverSubgroup k).zero_mem
        · simpa only [zero_vadd] using hk.2
      have hcard_k : (kleinFourCoverSubgroup k : Set (ZMod 2 × ZMod 2)).ncard = 2 := by
        have hmul := (kleinFourCoverSubgroup k).index_mul_card
        have h4 : Nat.card (ZMod 2 × ZMod 2) = 4 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card]
        rw [index_kleinFourCoverSubgroup k, h4] at hmul
        rw [← Nat.card_coe_set_eq, SetLike.coe_sort_coe]
        omega
      exact Set.eq_of_subset_of_ncard_le hsub
        (by rw [hcard_k, Set.ncard_pair hx_ne.symm]) (Set.toFinite _)
    have heq_sub : (kleinFourCoverSubgroup i₁ : Set (ZMod 2 × ZMod 2)) =
        (kleinFourCoverSubgroup i₂ : Set (ZMod 2 × ZMod 2)) :=
      (hmem_pair i₁ hi₁).symm.trans (hmem_pair i₂ hi₂)
    have hcov := isIrredundantLeftCosetCover_iff.mp isIrredundantLeftCosetCover_kleinFour
    refine hcov.2 i₁ (Finset.mem_univ i₁) ?_
    rw [Set.eq_univ_iff_forall]
    intro y
    obtain ⟨j, _, hyj⟩ := Set.mem_iUnion₂.mp (hcov.1 ▸ Set.mem_univ y)
    by_cases hji₁ : j = i₁
    · subst hji₁
      refine Set.mem_iUnion₂.mpr ⟨i₂, Finset.mem_univ i₂, Set.mem_iUnion.mpr ⟨hij.symm, ?_⟩⟩
      simpa only [zero_vadd, SetLike.mem_coe, ← heq_sub] using hyj
    · exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, Set.mem_iUnion.mpr ⟨hji₁, hyj⟩⟩
  exact le_antisymm hle1 h1

/-- Negative sharpness witness on `ZMod 2 × ZMod 2`: `AddSubgroup.kleinFourCoverSubgroup` fails
`2`-fold coverage at `(1, 0)`. -/
theorem not_isLeftCosetMultiCover_kleinFour :
    ¬ IsLeftCosetMultiCover 2 Finset.univ kleinFourCoverSubgroup (fun _ ↦ 0) := by
  intro h2
  have h1 := h2 (1, 0)
  rw [ncard_kleinFour_one_zero] at h1
  omega

/-- The reciprocal-index sum `3 / 2` of `AddSubgroup.kleinFourCoverSubgroup` is strictly below
`2`, matching the failure of `2`-fold coverage. -/
theorem sum_inv_index_kleinFourCoverSubgroup_lt_two :
    (∑ i : Fin 3, ((kleinFourCoverSubgroup i).index : ℚ)⁻¹) < 2 := by
  rw [sum_inv_index_kleinFourCoverSubgroup]
  norm_num

/-- Non-coset sharpness family on `ℤ`: `(2ℤ, 1 + 2ℤ, 2ℤ \ {0}, 1 + 2ℤ, {0})`. -/
def puncturedTwoZCoverSet : Fin 5 → Set ℤ
  | 0 => (zmultiples (2 : ℤ) : Set ℤ)
  | 1 => (1 : ℤ) +ᵥ (zmultiples (2 : ℤ) : Set ℤ)
  | 2 => (zmultiples (2 : ℤ) : Set ℤ) \ {0}
  | 3 => (1 : ℤ) +ᵥ (zmultiples (2 : ℤ) : Set ℤ)
  | 4 => {0}

/-- Every integer belongs to at least `2` sets in `AddSubgroup.puncturedTwoZCoverSet`. -/
theorem two_le_ncard_puncturedTwoZCoverSet (x : ℤ) :
    2 ≤ ({i : Fin 5 | x ∈ puncturedTwoZCoverSet i} : Set (Fin 5)).ncard := by
  have hmem : ∀ i : Fin 5, x ∈ puncturedTwoZCoverSet i ↔
      match i with
      | 0 => x % 2 = 0
      | 1 | 3 => x % 2 = 1
      | 2 => x % 2 = 0 ∧ x ≠ 0
      | 4 => x = 0 := fun i ↦ by
    match i with
    | 0 =>
      simp only [puncturedTwoZCoverSet, SetLike.mem_coe, Int.mem_zmultiples_iff]
      omega
    | 1 | 3 =>
      rw [puncturedTwoZCoverSet, mem_leftAddCoset_iff, SetLike.mem_coe, Int.mem_zmultiples_iff]
      omega
    | 2 =>
      simp only [puncturedTwoZCoverSet, Set.mem_sdiff, SetLike.mem_coe, Int.mem_zmultiples_iff,
        Set.mem_singleton_iff]
      omega
    | 4 => simp only [puncturedTwoZCoverSet, Set.mem_singleton_iff]
  by_cases hx0 : x = 0
  · subst hx0
    have hset : ({i : Fin 5 | (0 : ℤ) ∈ puncturedTwoZCoverSet i} : Set (Fin 5)) = {0, 4} := by
      ext i; fin_cases i <;> simp [hmem]
    rw [hset, Set.ncard_pair (by decide)]
  · rcases Int.emod_two_eq_zero_or_one x with heven | hodd
    · have hset : ({i : Fin 5 | x ∈ puncturedTwoZCoverSet i} : Set (Fin 5)) = {0, 2} := by
        ext i; fin_cases i <;> simp [hmem, heven, hx0]
      rw [hset, Set.ncard_pair (by decide)]
    · have hset : ({i : Fin 5 | x ∈ puncturedTwoZCoverSet i} : Set (Fin 5)) = {1, 3} := by
        ext i; fin_cases i <;> simp [hmem, hodd, hx0]
      rw [hset, Set.ncard_pair (by decide)]

/-- The singleton `puncturedTwoZCoverSet 4 = {0}` equals the coset `0 +ᵥ ⊥` of the infinite-index
additive subgroup `⊥ ≤ ℤ`. -/
theorem puncturedTwoZCoverSet_four_eq_coset_bot :
    puncturedTwoZCoverSet 4 = (0 : ℤ) +ᵥ ((⊥ : AddSubgroup ℤ) : Set ℤ) ∧
      ¬ (⊥ : AddSubgroup ℤ).FiniteIndex := by
  refine ⟨?_, ?_⟩
  · ext x; simp [puncturedTwoZCoverSet, zero_vadd]
  · rw [not_finiteIndex_iff, index_bot, Nat.card_eq_zero_of_infinite]

/-- The singleton `puncturedTwoZCoverSet 4 = {0}` is finite. -/
theorem finite_puncturedTwoZCoverSet_four : (puncturedTwoZCoverSet 4).Finite := by
  rw [puncturedTwoZCoverSet_four_eq_coset_bot.1]
  simpa only [zero_vadd, coe_bot] using Set.finite_singleton (0 : ℤ)

/-- Every set `puncturedTwoZCoverSet i` for `i ≠ 4` is infinite. -/
theorem infinite_puncturedTwoZCoverSet_of_ne_four {i : Fin 5} (hi : i ≠ 4) :
    (puncturedTwoZCoverSet i).Infinite := by
  have h2z_inf : ((zmultiples (2 : ℤ) : AddSubgroup ℤ) : Set ℤ).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ 2 * (n : ℤ))
      (fun a b hab ↦ by dsimp only at hab; omega) fun n ↦ ?_
    exact ⟨(n : ℤ), by simp [mul_comm]⟩
  have h1_inf : ((1 : ℤ) +ᵥ (zmultiples (2 : ℤ) : Set ℤ)).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ 1 + 2 * (n : ℤ))
      (fun a b hab ↦ by dsimp only at hab; omega) fun n ↦ ?_
    rw [mem_leftAddCoset_iff, SetLike.mem_coe, Int.mem_zmultiples_iff]
    exact ⟨(n : ℤ), by ring⟩
  fin_cases i
  · exact h2z_inf
  · exact h1_inf
  · exact h2z_inf.sdiff (Set.finite_singleton 0)
  · exact h1_inf
  · exact absurd rfl hi

/-- The punctured set `puncturedTwoZCoverSet 2 = 2ℤ \ {0}` is not a left coset of any additive
subgroup of `ℤ`. -/
theorem not_isAddCoset_puncturedTwoZCoverSet_two :
    ¬ ∃ (a : ℤ) (H : AddSubgroup ℤ), a +ᵥ (H : Set ℤ) = puncturedTwoZCoverSet 2 := by
  rintro ⟨a, H, hEq⟩
  have h2 : (2 : ℤ) ∈ a +ᵥ (H : Set ℤ) := by
    rw [hEq]
    exact ⟨⟨1, by simp⟩, by decide⟩
  have h4 : (4 : ℤ) ∈ a +ᵥ (H : Set ℤ) := by
    rw [hEq]
    exact ⟨⟨2, by simp⟩, by decide⟩
  rw [mem_leftAddCoset_iff, SetLike.mem_coe] at h2 h4
  have h0 : (0 : ℤ) ∈ a +ᵥ (H : Set ℤ) := by
    rw [mem_leftAddCoset_iff, SetLike.mem_coe]
    convert H.add_mem h2 (H.sub_mem h2 h4) using 1
    ring
  rw [hEq] at h0
  exact h0.2 rfl

/-- Omitting `puncturedTwoZCoverSet 4 = {0}` (keeping only the infinite sets `{0, 1, 2, 3}`) breaks
`2`-fold coverage at `0`, leaving only `1` covering set containing `0`. -/
theorem ncard_puncturedTwoZCoverSet_erase_four_zero :
    ({i : Fin 5 | i ≠ 4 ∧ (0 : ℤ) ∈ puncturedTwoZCoverSet i} : Set (Fin 5)).ncard = 1 := by
  have hset : ({i : Fin 5 | i ≠ 4 ∧ (0 : ℤ) ∈ puncturedTwoZCoverSet i} : Set (Fin 5)) = {0} := by
    ext i
    fin_cases i <;>
      simp [puncturedTwoZCoverSet, mem_leftAddCoset_iff, Int.mem_zmultiples_iff]
  rw [hset, Set.ncard_singleton]

end MultiCoverWitnesses

end AddSubgroup
