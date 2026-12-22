module

public import PaperLib.Combinatorics.SetFamily.Sunflower
public import Mathlib.Data.Finset.Card

/-!
# Moonflowers, Moonflower Families, and the Moonflower Number

This module develops the theory of *moonflowers* (families of finite sets in which every member
contains a private element absent from all other members), the *moonflower number*
`Finset.moonflowerNum`, and the structural bridge from proper sunflowers
(`Sunflower.IsProperSunflower`) and sunflower numbers (`Finset.sunflowerNum`):

1. **Unique elements and indexed moonflowers**: for an indexed family `A : ι → Finset α`,
   `Finset.IsUniqueElement A h x` asserts that `x ∈ A h` and `x ∉ A t` for every `t ≠ h`, and
   `Finset.IsMoonflower A` asserts that every index `h : ι` admits such a unique element. We prove
   nonemptiness of every member, injectivity of `A`, closure under injective reindexing,
   vacuity on empty index types, realization from pairwise disjoint nonempty families, and
   embedding invariance.
2. **Moonflower families**: for a finite family `ℱ : Finset (Finset α)`,
   `Finset.IsMoonflowerFamily ℱ` asserts that every `A ∈ ℱ` contains an element `x ∈ A` belonging
   to no other `B ∈ ℱ`. We establish empty and singleton characterizations, exclusion of `∅`,
   downward monotonicity, equivalence with `IsMoonflower` on the subtype `↥ℱ`, finite-ordinal
   indexing `Fin #ℱ → Finset α`, incremental extension by a nonempty set disjoint from
   `ℱ.biUnion id`, and injective embedding invariance.
3. **Bridge to proper sunflowers and `Finset.moonflowerNum`**: every proper sunflower
   (`PaperLib.Sunflower.IsProperSunflower`) is a moonflower family
   (`Finset.isMoonflowerFamily_of_isProperSunflower`,
   `PaperLib.Sunflower.IsProperSunflower.isMoonflowerFamily`, and
   `Set.IsProperSunflower.isMoonflowerFamily`).
   Consequently, the moonflower number `Finset.moonflowerNum ℱ`—the maximum cardinality of a
   moonflower subfamily `𝒮 ⊆ ℱ`—satisfies `Finset.sunflowerNum ℱ ≤ Finset.moonflowerNum ℱ` as
   well as `Finset.setMatchingNum ℱ ≤ Finset.moonflowerNum ℱ` whenever `∅ ∉ ℱ` (or for
   `k`-uniform families with `1 ≤ k`).
4. **Separation and negative witnesses on `ℕ`**: concrete finite families on `ℕ` show that
   `{{0, 1, 3}, {0, 2, 4}, {1, 2, 5}}` is a moonflower family (`moonflowerNum = 3`) that is not a
   proper sunflower (`sunflowerNum = 2`), and that the `2`-uniform triangle
   `{{0, 1}, {0, 2}, {1, 2}}` is not a moonflower family (`moonflowerNum = 2`).

## Main declarations

- `Finset.IsUniqueElement`, `Finset.isUniqueElement_def`, `Finset.isUniqueElement_iff`,
  `Finset.IsMoonflower`, `Finset.isMoonflower_def`, `Finset.isMoonflower_iff`,
  `Finset.IsMoonflower.nonempty_of_mem`, `Finset.IsMoonflower.injective`,
  `Finset.IsMoonflower.comp_injective`, `Finset.isMoonflower_empty`,
  `Finset.isMoonflower_of_pairwiseDisjoint_nonempty`, `Finset.IsMoonflower.map_embedding`,
  `Finset.isMoonflower_map_embedding_iff`: unique elements and indexed moonflowers.
- `Finset.IsMoonflowerFamily`, `Finset.isMoonflowerFamily_def`, `Finset.isMoonflowerFamily_iff`,
  `Finset.isMoonflowerFamily_empty`, `Finset.isMoonflowerFamily_singleton`,
  `Finset.IsMoonflowerFamily.empty_notMem`, `Finset.IsMoonflowerFamily.mono`,
  `Finset.isMoonflowerFamily_iff_isMoonflower_subtype`,
  `Finset.IsMoonflowerFamily.exists_fin_indexing`, `Finset.IsMoonflower.isMoonflowerFamily_image`,
  `Finset.IsMoonflowerFamily.insert_of_disjoint_biUnion`,
  `Finset.isMoonflowerFamily_of_pairwiseDisjoint_nonempty`,
  `Finset.IsMoonflowerFamily.image_map_embedding`,
  `Finset.isMoonflowerFamily_image_map_embedding_iff`: finite moonflower families and operations.
- `Finset.isMoonflowerFamily_of_isProperSunflower`,
  `PaperLib.Sunflower.IsProperSunflower.isMoonflowerFamily`,
  `Set.IsProperSunflower.isMoonflowerFamily`,
  `Finset.moonflowerNum`, `Finset.moonflowerNum_def`, `Finset.le_moonflowerNum`,
  `Finset.moonflowerNum_le_iff`, `Finset.exists_isMoonflowerFamily_card_eq_moonflowerNum`,
  `Finset.moonflowerNum_le_card`, `Finset.IsMoonflowerFamily.moonflowerNum_eq_card`,
  `Finset.moonflowerNum_eq_card_iff`, `Finset.moonflowerNum_empty`,
  `Finset.moonflowerNum_singleton_empty`, `Finset.moonflowerNum_singleton_of_nonempty`,
  `Finset.moonflowerNum_mono`, `Finset.moonflowerNum_image_embedding`,
  `Finset.moonflowerNum_image_equiv`, `Finset.sunflowerNum_le_moonflowerNum`,
  `Finset.setMatchingNum_le_moonflowerNum`, `Finset.setMatchingNum_le_moonflowerNum_of_sized`:
  sunflower bridge, moonflower number API, and matching lower bound.
- `Finset.exists_isMoonflowerFamily_not_isProperSunflower`,
  `Finset.exists_not_isMoonflowerFamily`: concrete separation and non-moonflower witnesses on `ℕ`.

## References

* Sidhant Saraogi, *Improved Subexponential Upper Bounds for $3$-Restricted Matching Vector
  Families*, arXiv:2608.27859 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Finset

open PaperLib PaperLib.Finset

/-! ### 1. Unique Elements and Indexed Moonflowers -/

section IndexedMoonflower

/-- An element `x : α` is a *unique element* of `A h` in an indexed family `A : ι → Finset α` if
`x ∈ A h` and `x ∉ A t` for every `t ≠ h`. -/
def IsUniqueElement {ι α : Type*} (A : ι → Finset α) (h : ι) (x : α) : Prop :=
  x ∈ A h ∧ ∀ t : ι, t ≠ h → x ∉ A t

/-- Definitional equality unfolding `Finset.IsUniqueElement`. -/
theorem isUniqueElement_def {ι α : Type*} (A : ι → Finset α) (h : ι) (x : α) :
    IsUniqueElement A h x = (x ∈ A h ∧ ∀ t : ι, t ≠ h → x ∉ A t) := by
  rfl

/-- Characterization of `Finset.IsUniqueElement`. -/
theorem isUniqueElement_iff {ι α : Type*} (A : ι → Finset α) (h : ι) (x : α) :
    IsUniqueElement A h x ↔ x ∈ A h ∧ ∀ t : ι, t ≠ h → x ∉ A t :=
  Iff.rfl

/-- An indexed family `A : ι → Finset α` is a *moonflower* if every member `A h` contains at least
one unique element `x` belonging to no other `A t` (`t ≠ h`). -/
def IsMoonflower {ι α : Type*} (A : ι → Finset α) : Prop :=
  ∀ h : ι, ∃ x : α, IsUniqueElement A h x

/-- Definitional equality unfolding `Finset.IsMoonflower`. -/
theorem isMoonflower_def {ι α : Type*} (A : ι → Finset α) :
    IsMoonflower A = ∀ h : ι, ∃ x : α, IsUniqueElement A h x := by
  rfl

/-- Elementwise characterization of `Finset.IsMoonflower`. -/
theorem isMoonflower_iff {ι α : Type*} (A : ι → Finset α) :
    IsMoonflower A ↔ ∀ h : ι, ∃ x : α, x ∈ A h ∧ ∀ t : ι, t ≠ h → x ∉ A t :=
  Iff.rfl

/-- Every member `A h` of an indexed moonflower is nonempty. -/
theorem IsMoonflower.nonempty_of_mem {ι α : Type*} {A : ι → Finset α} (hA : IsMoonflower A)
    (h : ι) : (A h).Nonempty := by
  obtain ⟨x, hx, -⟩ := hA h
  exact ⟨x, hx⟩

/-- An indexed moonflower `A : ι → Finset α` is injective. -/
theorem IsMoonflower.injective {ι α : Type*} {A : ι → Finset α} (hA : IsMoonflower A) :
    Function.Injective A := by
  intro h t hht
  by_contra hne
  obtain ⟨x, hx_mem, hx_not⟩ := hA h
  exact hx_not t (fun hth ↦ hne hth.symm) (hht ▸ hx_mem)

/-- Precomposing an indexed moonflower with an injective map yields an indexed moonflower. -/
theorem IsMoonflower.comp_injective {ι' ι α : Type*} {A : ι → Finset α} (hA : IsMoonflower A)
    {f : ι' → ι} (hf : Function.Injective f) :
    IsMoonflower (A ∘ f) := by
  intro h
  obtain ⟨x, hx_mem, hx_not⟩ := hA (f h)
  exact ⟨x, hx_mem, fun t ht ↦ hx_not (f t) (fun heq ↦ ht (hf heq))⟩

/-- Every family indexed by an empty type is vacuously a moonflower. -/
theorem isMoonflower_empty {ι α : Type*} [IsEmpty ι] (A : ι → Finset α) : IsMoonflower A :=
  fun h ↦ isEmptyElim h

/-- Any pairwise disjoint family of nonempty finite sets is an indexed moonflower. -/
theorem isMoonflower_of_pairwiseDisjoint_nonempty {ι α : Type*} {A : ι → Finset α}
    (hdisj : Pairwise (Function.onFun Disjoint A)) (hne : ∀ h : ι, (A h).Nonempty) :
    IsMoonflower A := by
  intro h
  obtain ⟨x, hx⟩ := hne h
  exact ⟨x, hx, fun t hth hxAt ↦ Finset.disjoint_left.mp (hdisj hth) hxAt hx⟩

/-- Mapping every set in an indexed moonflower along an injective embedding `f : α ↪ β` yields
an indexed moonflower. -/
theorem IsMoonflower.map_embedding {ι α β : Type*} {A : ι → Finset α} (hA : IsMoonflower A)
    (f : α ↪ β) :
    IsMoonflower (fun h ↦ (A h).map f) := by
  intro h
  obtain ⟨x, hx_mem, hx_not⟩ := hA h
  refine ⟨f x, Finset.mem_map_of_mem f hx_mem, fun t ht hmem ↦ ?_⟩
  obtain ⟨y, hy_mem, hy_eq⟩ := Finset.mem_map.mp hmem
  exact hx_not t ht (f.injective hy_eq ▸ hy_mem)

/-- Mapping every set in an indexed family along an injective embedding `f : α ↪ β` preserves and
reflects the indexed moonflower property. -/
theorem isMoonflower_map_embedding_iff {ι α β : Type*} (A : ι → Finset α) (f : α ↪ β) :
    IsMoonflower (fun h ↦ (A h).map f) ↔ IsMoonflower A := by
  refine ⟨fun hmap h ↦ ?_, fun hA ↦ hA.map_embedding f⟩
  obtain ⟨y, hy_mem, hy_not⟩ := hmap h
  obtain ⟨x, hx_mem, rfl⟩ := Finset.mem_map.mp hy_mem
  exact ⟨x, hx_mem, fun t ht hxAt ↦ hy_not t ht (Finset.mem_map_of_mem f hxAt)⟩

end IndexedMoonflower

/-! ### 2. Moonflower Families -/

section MoonflowerFamily

/-- A finite set family `ℱ : Finset (Finset α)` is a *moonflower family* if every `A ∈ ℱ` contains
an element `x ∈ A` belonging to no other `B ∈ ℱ`. -/
def IsMoonflowerFamily {α : Type*} (ℱ : Finset (Finset α)) : Prop :=
  ∀ A ∈ ℱ, ∃ x ∈ A, ∀ B ∈ ℱ, B ≠ A → x ∉ B

/-- Definitional equality unfolding `Finset.IsMoonflowerFamily`. -/
theorem isMoonflowerFamily_def {α : Type*} (ℱ : Finset (Finset α)) :
    IsMoonflowerFamily ℱ = ∀ A ∈ ℱ, ∃ x ∈ A, ∀ B ∈ ℱ, B ≠ A → x ∉ B := by
  rfl

/-- Elementwise characterization of `Finset.IsMoonflowerFamily`. -/
theorem isMoonflowerFamily_iff {α : Type*} (ℱ : Finset (Finset α)) :
    IsMoonflowerFamily ℱ ↔ ∀ A ∈ ℱ, ∃ x ∈ A, ∀ B ∈ ℱ, B ≠ A → x ∉ B :=
  Iff.rfl

/-- The empty family is vacuously a moonflower family. -/
@[simp]
theorem isMoonflowerFamily_empty {α : Type*} :
    IsMoonflowerFamily (∅ : Finset (Finset α)) :=
  fun _ hA ↦ False.elim (Finset.notMem_empty _ hA)

/-- A singleton family `{A}` is a moonflower family if and only if `A` is nonempty. -/
@[simp]
theorem isMoonflowerFamily_singleton {α : Type*} (A : Finset α) :
    IsMoonflowerFamily ({A} : Finset (Finset α)) ↔ A.Nonempty := by
  refine ⟨fun h ↦ ?_, fun h S hS ↦ ?_⟩
  · obtain ⟨x, hx, -⟩ := h A (Finset.mem_singleton_self A)
    exact ⟨x, hx⟩
  · rw [Finset.mem_singleton.mp hS]
    obtain ⟨x, hx⟩ := h
    exact ⟨x, hx, fun B hB hBA ↦ False.elim (hBA (Finset.mem_singleton.mp hB))⟩

/-- No moonflower family contains the empty set `∅`. -/
theorem IsMoonflowerFamily.empty_notMem {α : Type*} {ℱ : Finset (Finset α)}
    (hℱ : IsMoonflowerFamily ℱ) : (∅ : Finset α) ∉ ℱ := by
  intro h0
  obtain ⟨x, hx, -⟩ := hℱ ∅ h0
  exact Finset.notMem_empty x hx

/-- Being a moonflower family is downward closed under inclusion. -/
@[gcongr]
theorem IsMoonflowerFamily.mono {α : Type*} {𝒮 ℱ : Finset (Finset α)} (h𝒮ℱ : 𝒮 ⊆ ℱ)
    (hℱ : IsMoonflowerFamily ℱ) : IsMoonflowerFamily 𝒮 := by
  intro A hA
  obtain ⟨x, hxA, hx_not⟩ := hℱ A (h𝒮ℱ hA)
  exact ⟨x, hxA, fun B hB hBA ↦ hx_not B (h𝒮ℱ hB) hBA⟩

/-- A finite family `ℱ : Finset (Finset α)` is a moonflower family if and only if the subtype
inclusion `Subtype.val : ↥ℱ → Finset α` is an indexed moonflower. -/
theorem isMoonflowerFamily_iff_isMoonflower_subtype {α : Type*} (ℱ : Finset (Finset α)) :
    IsMoonflowerFamily ℱ ↔ IsMoonflower (Subtype.val : ↥ℱ → Finset α) := by
  refine ⟨fun hℱ ⟨A, hA⟩ ↦ ?_, fun hA A hAℱ ↦ ?_⟩
  · obtain ⟨x, hxA, hx_not⟩ := hℱ A hA
    exact ⟨x, hxA, fun ⟨B, hB⟩ hBA ↦ hx_not B hB (fun heq ↦ hBA (Subtype.ext heq))⟩
  · obtain ⟨x, hxA, hx_not⟩ := hA ⟨A, hAℱ⟩
    exact ⟨x, hxA, fun B hB hBA ↦ hx_not ⟨B, hB⟩ (fun heq ↦ hBA (congrArg Subtype.val heq))⟩

/-- Every moonflower family `ℱ` admits an injective indexing `A : Fin #ℱ → Finset α` ranging over
`ℱ` that is an indexed moonflower. -/
theorem IsMoonflowerFamily.exists_fin_indexing {α : Type*} {ℱ : Finset (Finset α)}
    (hℱ : IsMoonflowerFamily ℱ) :
    ∃ A : Fin #ℱ → Finset α,
      Function.Injective A ∧ (∀ h : Fin #ℱ, A h ∈ ℱ) ∧ IsMoonflower A := by
  let e : Fin #ℱ ≃ ↥ℱ := ℱ.equivFin.symm
  refine ⟨fun h ↦ (e h).val, fun h₁ h₂ heq ↦ e.injective (Subtype.ext heq),
    fun h ↦ (e h).property, ?_⟩
  exact ((isMoonflowerFamily_iff_isMoonflower_subtype ℱ).mp hℱ).comp_injective e.injective

/-- The image of a finite index set `s` under an indexed moonflower `A` is a moonflower family. -/
theorem IsMoonflower.isMoonflowerFamily_image {ι α : Type*} [DecidableEq α] {A : ι → Finset α}
    (hA : IsMoonflower A) (s : Finset ι) :
    IsMoonflowerFamily (s.image A) := by
  intro B hB
  obtain ⟨h, -, rfl⟩ := Finset.mem_image.mp hB
  obtain ⟨x, hx_mem, hx_not⟩ := hA h
  refine ⟨x, hx_mem, fun C hC hCB ↦ ?_⟩
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hC
  exact hx_not t (fun heq ↦ hCB (congrArg A heq))

/-- Adjoining a nonempty set `T` disjoint from `ℱ.biUnion id` to a moonflower family `ℱ`
strictly enlarges `ℱ` and preserves the moonflower family property. -/
theorem IsMoonflowerFamily.insert_of_disjoint_biUnion {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} (hℱ : IsMoonflowerFamily ℱ) {T : Finset α}
    (hT_nonempty : T.Nonempty) (hdisj : Disjoint T (ℱ.biUnion id)) :
    T ∉ ℱ ∧ IsMoonflowerFamily (insert T ℱ) := by
  have hT_notMem : T ∉ ℱ := by
    intro hT
    obtain ⟨x, hx⟩ := hT_nonempty
    exact Finset.disjoint_left.mp hdisj hx (Finset.mem_biUnion.mpr ⟨T, hT, hx⟩)
  refine ⟨hT_notMem, fun A hA ↦ ?_⟩
  rw [Finset.mem_insert] at hA
  rcases hA with rfl | hA
  · obtain ⟨x, hx⟩ := hT_nonempty
    refine ⟨x, hx, fun B hB hBA ↦ ?_⟩
    rw [Finset.mem_insert] at hB
    rcases hB with rfl | hB
    · exact False.elim (hBA rfl)
    · intro hxB
      exact Finset.disjoint_left.mp hdisj hx (Finset.mem_biUnion.mpr ⟨B, hB, hxB⟩)
  · obtain ⟨x, hxA, hx_not⟩ := hℱ A hA
    refine ⟨x, hxA, fun B hB hBA ↦ ?_⟩
    rw [Finset.mem_insert] at hB
    rcases hB with rfl | hB
    · intro hxT
      exact Finset.disjoint_left.mp hdisj hxT (Finset.mem_biUnion.mpr ⟨A, hA, hxA⟩)
    · exact hx_not B hB hBA

/-- Any pairwise disjoint finite set family `𝒮` with `∅ ∉ 𝒮` is a moonflower family. -/
theorem isMoonflowerFamily_of_pairwiseDisjoint_nonempty {α : Type*} {𝒮 : Finset (Finset α)}
    (hdisj : (𝒮 : Set (Finset α)).PairwiseDisjoint id) (h0 : (∅ : Finset α) ∉ 𝒮) :
    IsMoonflowerFamily 𝒮 := by
  intro A hA
  have hAne : A.Nonempty := Finset.ne_empty_iff_nonempty.mp fun hAe ↦ h0 (hAe ▸ hA)
  obtain ⟨x, hx⟩ := hAne
  refine ⟨x, hx, fun B hB hBA hxB ↦ ?_⟩
  exact Finset.disjoint_left.mp (hdisj hB hA hBA) hxB hx

/-- Mapping a moonflower family along an injective embedding `f : α ↪ β` yields a moonflower
family. -/
theorem IsMoonflowerFamily.image_map_embedding {α β : Type*} [DecidableEq β]
    {ℱ : Finset (Finset α)} (hℱ : IsMoonflowerFamily ℱ) (f : α ↪ β) :
    IsMoonflowerFamily (ℱ.image (Finset.map f)) := by
  intro B' hB'
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB'
  obtain ⟨x, hxA, hx_not⟩ := hℱ A hA
  refine ⟨f x, Finset.mem_map_of_mem f hxA, fun C' hC' hCB hmem ↦ ?_⟩
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC'
  have hBA : B ≠ A := fun h ↦ hCB (congrArg (Finset.map f) h)
  obtain ⟨y, hyB, hy_eq⟩ := Finset.mem_map.mp hmem
  exact hx_not B hB hBA (f.injective hy_eq ▸ hyB)

/-- Mapping a finite set family along an injective embedding `f : α ↪ β` preserves and reflects
the moonflower family property. -/
theorem isMoonflowerFamily_image_map_embedding_iff {α β : Type*} [DecidableEq β]
    (ℱ : Finset (Finset α)) (f : α ↪ β) :
    IsMoonflowerFamily (ℱ.image (Finset.map f)) ↔ IsMoonflowerFamily ℱ := by
  refine ⟨fun hmap A hA ↦ ?_, fun hℱ ↦ hℱ.image_map_embedding f⟩
  obtain ⟨y, hy_mem, hy_not⟩ := hmap (A.map f) (Finset.mem_image_of_mem _ hA)
  obtain ⟨x, hxA, rfl⟩ := Finset.mem_map.mp hy_mem
  refine ⟨x, hxA, fun B hB hBA hxB ↦ ?_⟩
  exact hy_not (B.map f) (Finset.mem_image_of_mem _ hB)
    (fun heq ↦ hBA (Finset.map_injective f heq)) (Finset.mem_map_of_mem f hxB)

end MoonflowerFamily

/-! ### 3. Bridge to Proper Sunflowers and the Moonflower Number -/

section MoonflowerNum

/-- Every proper sunflower `𝒮 : Finset (Finset α)` is a moonflower family. -/
theorem isMoonflowerFamily_of_isProperSunflower {α : Type*} [DecidableEq α]
    {𝒮 : Finset (Finset α)} (h𝒮 : Sunflower.IsProperSunflower (𝒮 : Set (Finset α))) :
    IsMoonflowerFamily 𝒮 := by
  rw [Sunflower.isProperSunflower_def] at h𝒮
  obtain ⟨C, hC⟩ := h𝒮
  obtain ⟨hCsun, hpetals⟩ := isProperSunflowerWithCore_iff_sdiff_nonempty.mp hC
  intro A hA
  obtain ⟨x, hx⟩ := hpetals A hA
  rw [Finset.mem_sdiff] at hx
  refine ⟨x, hx.1, fun B hB hBA hxB ↦ ?_⟩
  have hcap : A ∩ B = C := Sunflower.isSunflowerWithCore_iff.mp hCsun hA hB hBA.symm
  exact hx.2 (hcap ▸ Finset.mem_inter.mpr ⟨hx.1, hxB⟩)

/-- The moonflower number `mf(ℱ)` of a finite set family `ℱ`: the maximum cardinality of a
moonflower subfamily `𝒮 ⊆ ℱ`. -/
noncomputable def moonflowerNum {α : Type*} (ℱ : Finset (Finset α)) : ℕ :=
  sSup {m : ℕ | ∃ 𝒮 ⊆ ℱ, IsMoonflowerFamily 𝒮 ∧ #𝒮 = m}

/-- Definitional equality unfolding `Finset.moonflowerNum`. -/
theorem moonflowerNum_def {α : Type*} (ℱ : Finset (Finset α)) :
    moonflowerNum ℱ =
      sSup {m : ℕ | ∃ 𝒮 ⊆ ℱ, IsMoonflowerFamily 𝒮 ∧ #𝒮 = m} := by
  rfl

private lemma moonflowerNum_set_bddAbove {α : Type*} (ℱ : Finset (Finset α)) :
    BddAbove {m : ℕ | ∃ 𝒮 ⊆ ℱ, IsMoonflowerFamily 𝒮 ∧ #𝒮 = m} :=
  ⟨#ℱ, by rintro _ ⟨_, h𝒮ℱ, _, rfl⟩; exact Finset.card_le_card h𝒮ℱ⟩

private lemma moonflowerNum_set_nonempty {α : Type*} (ℱ : Finset (Finset α)) :
    {m : ℕ | ∃ 𝒮 ⊆ ℱ, IsMoonflowerFamily 𝒮 ∧ #𝒮 = m}.Nonempty :=
  ⟨0, ∅, Finset.empty_subset ℱ, isMoonflowerFamily_empty, Finset.card_empty⟩

/-- Every moonflower subfamily `𝒮 ⊆ ℱ` has cardinality at most `moonflowerNum ℱ`. -/
theorem le_moonflowerNum {α : Type*} {𝒮 ℱ : Finset (Finset α)} (h𝒮ℱ : 𝒮 ⊆ ℱ)
    (h𝒮 : IsMoonflowerFamily 𝒮) : #𝒮 ≤ moonflowerNum ℱ :=
  le_csSup (moonflowerNum_set_bddAbove ℱ) ⟨𝒮, h𝒮ℱ, h𝒮, rfl⟩

/-- Characterization of `moonflowerNum ℱ ≤ m`: every moonflower subfamily `𝒮 ⊆ ℱ` has
cardinality at most `m`. -/
theorem moonflowerNum_le_iff {α : Type*} {ℱ : Finset (Finset α)} {m : ℕ} :
    moonflowerNum ℱ ≤ m ↔ ∀ 𝒮 ⊆ ℱ, IsMoonflowerFamily 𝒮 → #𝒮 ≤ m := by
  refine ⟨fun h 𝒮 h𝒮ℱ h𝒮 ↦ (le_moonflowerNum h𝒮ℱ h𝒮).trans h, fun h ↦ ?_⟩
  refine csSup_le (moonflowerNum_set_nonempty ℱ) ?_
  rintro k ⟨𝒮, h𝒮ℱ, h𝒮, rfl⟩
  exact h 𝒮 h𝒮ℱ h𝒮

/-- There exists a moonflower subfamily `𝒮 ⊆ ℱ` attaining `#𝒮 = moonflowerNum ℱ`. -/
theorem exists_isMoonflowerFamily_card_eq_moonflowerNum {α : Type*} (ℱ : Finset (Finset α)) :
    ∃ 𝒮 ⊆ ℱ, IsMoonflowerFamily 𝒮 ∧ #𝒮 = moonflowerNum ℱ :=
  Nat.sSup_mem (moonflowerNum_set_nonempty ℱ) (moonflowerNum_set_bddAbove ℱ)

/-- The moonflower number of `ℱ` is at most `#ℱ`. -/
theorem moonflowerNum_le_card {α : Type*} (ℱ : Finset (Finset α)) : moonflowerNum ℱ ≤ #ℱ :=
  moonflowerNum_le_iff.mpr fun _ h𝒮ℱ _ ↦ Finset.card_le_card h𝒮ℱ

/-- Every moonflower family `ℱ` attains `moonflowerNum ℱ = #ℱ`. -/
theorem IsMoonflowerFamily.moonflowerNum_eq_card {α : Type*} {ℱ : Finset (Finset α)}
    (hℱ : IsMoonflowerFamily ℱ) : moonflowerNum ℱ = #ℱ :=
  le_antisymm (moonflowerNum_le_card ℱ) (le_moonflowerNum Finset.Subset.rfl hℱ)

/-- A finite family `ℱ` attains `moonflowerNum ℱ = #ℱ` if and only if `ℱ` is a moonflower
family. -/
theorem moonflowerNum_eq_card_iff {α : Type*} {ℱ : Finset (Finset α)} :
    moonflowerNum ℱ = #ℱ ↔ IsMoonflowerFamily ℱ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.moonflowerNum_eq_card⟩
  obtain ⟨𝒮, h𝒮ℱ, h𝒮, hcard⟩ := exists_isMoonflowerFamily_card_eq_moonflowerNum ℱ
  have h𝒮_eq : 𝒮 = ℱ := Finset.eq_of_subset_of_card_le h𝒮ℱ (by omega)
  exact h𝒮_eq ▸ h𝒮

/-- The moonflower number of the empty family is `0`. -/
@[simp]
theorem moonflowerNum_empty {α : Type*} : moonflowerNum (∅ : Finset (Finset α)) = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using moonflowerNum_le_card (∅ : Finset (Finset α)))

/-- The moonflower number of `{∅}` is `0` because `∅` cannot belong to any moonflower family. -/
@[simp]
theorem moonflowerNum_singleton_empty {α : Type*} :
    moonflowerNum ({∅} : Finset (Finset α)) = 0 := by
  refine Nat.eq_zero_of_le_zero (moonflowerNum_le_iff.mpr fun 𝒮 h𝒮sub h𝒮 ↦ ?_)
  have hemp : 𝒮 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun A hA ↦ by
    have hA0 : A = ∅ := Finset.mem_singleton.mp (h𝒮sub hA)
    exact h𝒮.empty_notMem (hA0 ▸ hA)
  simp [hemp]

/-- The moonflower number of a singleton family `{A}` with `A.Nonempty` is `1`. -/
theorem moonflowerNum_singleton_of_nonempty {α : Type*} {A : Finset α} (hA : A.Nonempty) :
    moonflowerNum ({A} : Finset (Finset α)) = 1 := by
  refine le_antisymm ((moonflowerNum_le_card {A}).trans_eq (Finset.card_singleton A)) ?_
  have hmf : IsMoonflowerFamily ({A} : Finset (Finset α)) :=
    (isMoonflowerFamily_singleton A).mpr hA
  simpa using le_moonflowerNum Finset.Subset.rfl hmf

/-- Monotonicity of `Finset.moonflowerNum` under family inclusion. -/
theorem moonflowerNum_mono {α : Type*} {ℱ 𝒢 : Finset (Finset α)} (hℱ𝒢 : ℱ ⊆ 𝒢) :
    moonflowerNum ℱ ≤ moonflowerNum 𝒢 :=
  moonflowerNum_le_iff.mpr fun _ h𝒮ℱ h𝒮 ↦ le_moonflowerNum (h𝒮ℱ.trans hℱ𝒢) h𝒮

/-- Mapping a family along an injective embedding `f : α ↪ β` preserves `Finset.moonflowerNum`. -/
theorem moonflowerNum_image_embedding {α β : Type*} [DecidableEq β] (f : α ↪ β)
    (ℱ : Finset (Finset α)) :
    moonflowerNum (ℱ.image (Finset.map f)) = moonflowerNum ℱ := by
  classical
  refine le_antisymm ?_ ?_
  · rw [moonflowerNum_le_iff]
    intro 𝒮' h𝒮'sub h𝒮'
    let 𝒮 : Finset (Finset α) := ℱ.filter fun A ↦ A.map f ∈ 𝒮'
    have h𝒮_img : 𝒮.image (Finset.map f) = 𝒮' := by
      ext B
      simp only [𝒮, Finset.mem_image, Finset.mem_filter]
      refine ⟨fun ⟨_, ⟨_, hB⟩, hEq⟩ ↦ hEq ▸ hB, fun hB ↦ ?_⟩
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp (h𝒮'sub hB)
      exact ⟨A, ⟨hA, hB⟩, rfl⟩
    have h𝒮_mf : IsMoonflowerFamily 𝒮 :=
      (isMoonflowerFamily_image_map_embedding_iff 𝒮 f).mp (h𝒮_img.symm ▸ h𝒮')
    calc #𝒮' = #(𝒮.image (Finset.map f)) := by rw [h𝒮_img]
      _ = #𝒮 := Finset.card_image_of_injective 𝒮 (Finset.map_injective f)
      _ ≤ moonflowerNum ℱ := le_moonflowerNum (Finset.filter_subset _ ℱ) h𝒮_mf
  · rw [moonflowerNum_le_iff]
    intro 𝒮 h𝒮ℱ h𝒮
    calc #𝒮 = #(𝒮.image (Finset.map f)) :=
          (Finset.card_image_of_injective 𝒮 (Finset.map_injective f)).symm
      _ ≤ moonflowerNum (ℱ.image (Finset.map f)) :=
        le_moonflowerNum (Finset.image_subset_image h𝒮ℱ) (h𝒮.image_map_embedding f)

/-- Equivalence invariance of `Finset.moonflowerNum`. -/
theorem moonflowerNum_image_equiv {α β : Type*} [DecidableEq β] (e : α ≃ β)
    (ℱ : Finset (Finset α)) :
    moonflowerNum (ℱ.image (Finset.map e.toEmbedding)) = moonflowerNum ℱ :=
  moonflowerNum_image_embedding e.toEmbedding ℱ

/-- The sunflower number of any finite set family `ℱ` is at most its moonflower number:
`sunflowerNum ℱ ≤ moonflowerNum ℱ`. -/
theorem sunflowerNum_le_moonflowerNum {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) :
    sunflowerNum ℱ ≤ moonflowerNum ℱ := by
  obtain ⟨𝒮, h𝒮ℱ, h𝒮prop, hcard⟩ := exists_isProperSunflower_card_eq_sunflowerNum ℱ
  exact hcard ▸ le_moonflowerNum h𝒮ℱ (isMoonflowerFamily_of_isProperSunflower h𝒮prop)

/-- When `∅ ∉ ℱ`, the matching number `setMatchingNum ℱ` is at most `moonflowerNum ℱ`. -/
theorem setMatchingNum_le_moonflowerNum {α : Type*} {ℱ : Finset (Finset α)}
    (h0 : (∅ : Finset α) ∉ ℱ) : setMatchingNum ℱ ≤ moonflowerNum ℱ := by
  obtain ⟨M, hM, hcard⟩ := exists_isSetMatching_card_eq_setMatchingNum ℱ
  have hM0 : (∅ : Finset α) ∉ M := fun h ↦ h0 (hM.1 h)
  exact hcard ▸ le_moonflowerNum hM.1 (isMoonflowerFamily_of_pairwiseDisjoint_nonempty hM.2 hM0)

/-- For any `k`-uniform family `ℱ` with `1 ≤ k`, `setMatchingNum ℱ ≤ moonflowerNum ℱ`. -/
theorem setMatchingNum_le_moonflowerNum_of_sized {α : Type*} {k : ℕ} (hk : 1 ≤ k)
    {ℱ : Finset (Finset α)} (hsz : (ℱ : Set (Finset α)).Sized k) :
    setMatchingNum ℱ ≤ moonflowerNum ℱ := by
  refine setMatchingNum_le_moonflowerNum fun h0 ↦ ?_
  have hc := hsz h0
  rw [Finset.card_empty] at hc
  omega

end MoonflowerNum

/-! ### 4. Separation and Negative Witnesses on `ℕ` -/

section Witnesses

/-- Separation witness on `ℕ`: the family `ℱ = {{0, 1, 3}, {0, 2, 4}, {1, 2, 5}}` is a
moonflower family (`moonflowerNum ℱ = 3`) that is not a proper sunflower (`sunflowerNum ℱ = 2`),
strictly separating `IsMoonflowerFamily` from `Sunflower.IsProperSunflower` and `sunflowerNum` from
`moonflowerNum`. -/
theorem exists_isMoonflowerFamily_not_isProperSunflower :
    ∃ ℱ : Finset (Finset ℕ),
      IsMoonflowerFamily ℱ ∧
      ¬ Sunflower.IsProperSunflower (ℱ : Set (Finset ℕ)) ∧
      sunflowerNum ℱ = 2 ∧
      moonflowerNum ℱ = 3 := by
  let ℱ : Finset (Finset ℕ) := {{0, 1, 3}, {0, 2, 4}, {1, 2, 5}}
  have hℱ_mf : IsMoonflowerFamily ℱ := by
    intro A hA
    simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · refine ⟨3, by decide, fun B hB hBA ↦ ?_⟩
      simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl | rfl
      · exact absurd rfl hBA
      · decide
      · decide
    · refine ⟨4, by decide, fun B hB hBA ↦ ?_⟩
      simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl | rfl
      · decide
      · exact absurd rfl hBA
      · decide
    · refine ⟨5, by decide, fun B hB hBA ↦ ?_⟩
      simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl | rfl
      · decide
      · decide
      · exact absurd rfl hBA
  have hℱ_not_psf : ¬ Sunflower.IsProperSunflower (ℱ : Set (Finset ℕ)) := by
    rw [Sunflower.isProperSunflower_def]
    rintro ⟨C, hC⟩
    have h013 : ({0, 1, 3} : Finset ℕ) ∈ ℱ := by simp [ℱ]
    have h024 : ({0, 2, 4} : Finset ℕ) ∈ ℱ := by simp [ℱ]
    have h125 : ({1, 2, 5} : Finset ℕ) ∈ ℱ := by simp [ℱ]
    have hcap1 : ({0, 1, 3} : Finset ℕ) ∩ {0, 2, 4} = C :=
      Sunflower.isSunflowerWithCore_iff.mp hC.isSunflowerWithCore h013 h024 (by decide)
    have hcap2 : ({0, 1, 3} : Finset ℕ) ∩ {1, 2, 5} = C :=
      Sunflower.isSunflowerWithCore_iff.mp hC.isSunflowerWithCore h013 h125 (by decide)
    have hneq : ({0, 1, 3} : Finset ℕ) ∩ {0, 2, 4} ≠ ({0, 1, 3} : Finset ℕ) ∩ {1, 2, 5} := by
      decide
    exact hneq (hcap1.trans hcap2.symm)
  have hℱ_snum : sunflowerNum ℱ = 2 := by
    refine le_antisymm ?_ ?_
    · rw [sunflowerNum_le_iff]
      intro 𝒮 h𝒮ℱ h𝒮
      have hssub : 𝒮 ⊂ ℱ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨h𝒮ℱ, fun heq ↦ hℱ_not_psf (heq ▸ h𝒮)⟩
      have hcard_lt : #𝒮 < #ℱ := Finset.card_lt_card hssub
      have hℱcard : #ℱ = 3 := by decide
      omega
    · let 𝒮₀ : Finset (Finset ℕ) := {{0, 1, 3}, {0, 2, 4}}
      have h𝒮₀_sub : 𝒮₀ ⊆ ℱ := by decide
      have h𝒮₀_prop : Sunflower.IsProperSunflower (𝒮₀ : Set (Finset ℕ)) := by
        rw [Sunflower.isProperSunflower_def]
        refine ⟨{0}, isProperSunflowerWithCore_iff_sdiff_nonempty.mpr
          ⟨Sunflower.isSunflowerWithCore_iff.mpr ?_, ?_⟩⟩
        · intro X hX Y hY hXY
          rw [Finset.mem_coe] at hX hY
          revert X Y hX hY hXY
          decide
        · decide
      have hle := le_sunflowerNum_of_isProperSunflower h𝒮₀_sub h𝒮₀_prop
      have h𝒮₀_card : #𝒮₀ = 2 := by decide
      omega
  have hℱ_mnum : moonflowerNum ℱ = 3 := by
    refine le_antisymm ((moonflowerNum_le_card ℱ).trans (by decide)) ?_
    have hle := le_moonflowerNum Finset.Subset.rfl hℱ_mf
    have hℱcard : #ℱ = 3 := by decide
    omega
  exact ⟨ℱ, hℱ_mf, hℱ_not_psf, hℱ_snum, hℱ_mnum⟩

/-- Negative witness on `ℕ`: the `2`-uniform triangle `ℱ = {{0, 1}, {0, 2}, {1, 2}}` is not a
moonflower family and has `moonflowerNum ℱ = 2`. -/
theorem exists_not_isMoonflowerFamily :
    ∃ ℱ : Finset (Finset ℕ),
      (ℱ : Set (Finset ℕ)).Sized 2 ∧
      #ℱ = 3 ∧
      ¬ IsMoonflowerFamily ℱ ∧
      moonflowerNum ℱ = 2 := by
  let ℱ : Finset (Finset ℕ) := {{0, 1}, {0, 2}, {1, 2}}
  have hℱ_sz : (ℱ : Set (Finset ℕ)).Sized 2 := by
    intro A hA
    rw [Finset.mem_coe] at hA
    revert A hA
    decide
  have hℱ_card : #ℱ = 3 := by decide
  have hℱ_not_mf : ¬ IsMoonflowerFamily ℱ := by
    intro hmf
    obtain ⟨x, hx01, hx_not⟩ := hmf {0, 1} (by simp [ℱ])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx01
    rcases hx01 with rfl | rfl
    · exact hx_not {0, 2} (by simp [ℱ]) (by decide) (by decide)
    · exact hx_not {1, 2} (by simp [ℱ]) (by decide) (by decide)
  have hℱ_mnum : moonflowerNum ℱ = 2 := by
    refine le_antisymm ?_ ?_
    · rw [moonflowerNum_le_iff]
      intro 𝒮 h𝒮ℱ h𝒮
      have hssub : 𝒮 ⊂ ℱ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨h𝒮ℱ, fun heq ↦ hℱ_not_mf (heq ▸ h𝒮)⟩
      have hcard_lt : #𝒮 < #ℱ := Finset.card_lt_card hssub
      omega
    · let 𝒮₀ : Finset (Finset ℕ) := {{0, 1}, {0, 2}}
      have h𝒮₀_sub : 𝒮₀ ⊆ ℱ := by decide
      have h𝒮₀_mf : IsMoonflowerFamily 𝒮₀ := by
        intro A hA
        simp only [𝒮₀, Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl
        · refine ⟨1, by decide, fun B hB hBA ↦ ?_⟩
          simp only [𝒮₀, Finset.mem_insert, Finset.mem_singleton] at hB
          rcases hB with rfl | rfl
          · exact absurd rfl hBA
          · decide
        · refine ⟨2, by decide, fun B hB hBA ↦ ?_⟩
          simp only [𝒮₀, Finset.mem_insert, Finset.mem_singleton] at hB
          rcases hB with rfl | rfl
          · decide
          · exact absurd rfl hBA
      have hle := le_moonflowerNum h𝒮₀_sub h𝒮₀_mf
      have h𝒮₀_card : #𝒮₀ = 2 := by decide
      omega
  exact ⟨ℱ, hℱ_sz, hℱ_card, hℱ_not_mf, hℱ_mnum⟩

end Witnesses

end Finset

namespace Set

/-- Every proper sunflower `𝒮 : Finset (Finset α)` is a moonflower family. -/
theorem IsProperSunflower.isMoonflowerFamily {α : Type*} [DecidableEq α]
    {𝒮 : Finset (Finset α)} (h𝒮 : PaperLib.Sunflower.IsProperSunflower (𝒮 : Set (Finset α))) :
    Finset.IsMoonflowerFamily 𝒮 :=
  Finset.isMoonflowerFamily_of_isProperSunflower h𝒮

end Set

/-- Every proper sunflower `𝒮 : Finset (Finset α)` is a moonflower family. -/
theorem PaperLib.Sunflower.IsProperSunflower.isMoonflowerFamily {α : Type*} [DecidableEq α]
    {𝒮 : Finset (Finset α)} (h𝒮 : PaperLib.Sunflower.IsProperSunflower (𝒮 : Set (Finset α))) :
    Finset.IsMoonflowerFamily 𝒮 :=
  Finset.isMoonflowerFamily_of_isProperSunflower h𝒮

end
