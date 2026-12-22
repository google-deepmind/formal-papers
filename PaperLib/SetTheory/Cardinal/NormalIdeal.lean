module

public import PaperLib.SetTheory.Cardinal.ClubFilter
public import Mathlib.Order.Ideal

/-!
# Normal Ideals, Ideal Restrictions, and the Nonstationary Ideal

This module develops the theory of ideals on power sets `Order.Ideal (Set α)`, their dual filters
and positive restrictions, diagonal unions `Set.diagUnion`, countable completeness
`Order.Ideal.IsCountablyComplete`, normal and fine normal ideals (`Order.Ideal.IsNormal`,
`Order.Ideal.IsFineNormal`), Fodor's pressing-down theorem for normal ideals, and the nonstationary
ideal `Order.nonstationaryIdeal`:

1. **Dual filter, quantifiers, and ideal restrictions**: for `J : Order.Ideal (Set α)`, the dual
   filter `Order.Ideal.dualFilter J : Filter α` consists of all `S : Set α` with `Sᶜ ∈ J`, matching
   Mathlib's `Filter.Eventually` (`(∀ᶠ x in J.dualFilter, p x) ↔ {x | p x}ᶜ ∈ J`) and
   `Filter.Frequently` (`(∃ᶠ x in J.dualFilter, p x) ↔ {x | p x} ∉ J`). The restriction
   `Order.Ideal.restrict J A` of `J` to `A : Set α` has carrier `{B : Set α | A ∩ B ∈ J}` and dual
   filter `Filter.principal A ⊓ J.dualFilter`, and is proper (`J.restrict A ≠ ⊤`) if and only if
   `A` is `J`-positive (`A ∉ J`).
2. **Diagonal union, countable completeness, and normal ideals**: `Set.diagUnion f =
   {a : α | ∃ b < a, a ∈ f b}` is De Morgan dual to `Set.diagInter`. Countably complete ideals
   (`Order.Ideal.IsCountablyComplete`) correspond under `dualFilter` to `CountableInterFilter` and
   are closed under `Order.Ideal.restrict`. Normal ideals (`Order.Ideal.IsNormal`) correspond under
   `dualFilter` to `Filter.IsNormal` and satisfy Fodor's pressing-down theorem
   (`Order.Ideal.IsNormal.exists_notMem_fiber_of_isRegressiveOn`): any function regressive on a
   `J`-positive set has a `J`-positive fiber.
3. **Fine normal ideals and cofinality completeness**: `Order.Ideal.IsFineNormal` requires
   `J.IsNormal` together with `(Set.Ici a)ᶜ ∈ J` for all `a : α`. It is preserved under
   `J`-positive restrictions (`Order.Ideal.IsFineNormal.restrict`) and implies
   `CardinalInterFilter J.dualFilter (Order.cof α)` on linear orders (hence countable completeness
   whenever `ℵ₀ < Order.cof α`, and in particular on `(ℵ₁ : Cardinal.{u}).ord.ToType`), as well as
   unboundedness of every `J`-positive set when `[NoMaxOrder α]`.
4. **Canonical witnesses**: `Order.nonstationaryIdeal α hα` (dual to `Order.clubFilter α hα`, whose
   positive sets are precisely the stationary sets `IsStationary`) is a fine normal ideal on any
   nonempty well-founded regular cardinal order with `Order.cof α ≠ ℵ₀` (in particular on `ω₁`),
   and `Order.Ideal.principal ({(⊤ : WithTop ℕ)}ᶜ)` is a fine normal ideal on `WithTop ℕ`, whereas
   no fine normal ideal exists on `ℕ` (`Order.Ideal.not_isFineNormal_nat`).

## Main declarations

- `Order.Ideal.dualFilter`, `Order.Ideal.mem_dualFilter_iff`, `Order.Ideal.eventually_dualFilter`,
  `Order.Ideal.frequently_dualFilter`, `Order.Ideal.dualFilter_neBot_iff`
- `Order.Ideal.restrict`, `Order.Ideal.mem_restrict_iff`, `Order.Ideal.le_restrict`,
  `Order.Ideal.compl_mem_restrict`, `Order.Ideal.restrict_ne_top_iff`,
  `Order.Ideal.dualFilter_restrict`
- `Set.diagUnion`, `Set.mem_diagUnion_iff`, `Set.compl_diagUnion`, `Set.diagUnion_compl`,
  `Set.diagUnion_mono`, `Set.diagUnion_subset_iUnion`
- `Order.Ideal.IsCountablyComplete`,
  `Order.Ideal.isCountablyComplete_iff_countableInterFilter_dualFilter`,
  `Order.Ideal.IsCountablyComplete.restrict`
- `Order.Ideal.IsNormal`, `Order.Ideal.isNormal_iff_isNormal_dualFilter`,
  `Order.Ideal.IsNormal.exists_notMem_fiber_of_isRegressiveOn`
- `Order.Ideal.IsFineNormal`, `Order.Ideal.isFineNormal_iff_isFineNormal_dualFilter`,
  `Order.Ideal.IsFineNormal.restrict`, `Order.Ideal.IsFineNormal.cardinalInterFilter_dualFilter`,
  `Order.Ideal.IsFineNormal.isCountablyComplete_of_aleph0_lt_cof`,
  `Order.Ideal.IsFineNormal.singleton_mem_of_not_isTop`,
  `Order.Ideal.IsFineNormal.exists_gt_mem_of_notMem`,
  `Order.Ideal.isCountablyComplete_of_isFineNormal_aleph_one`
- `Order.nonstationaryIdeal`, `Order.mem_nonstationaryIdeal_iff`,
  `Order.notMem_nonstationaryIdeal_iff_isStationary`, `Order.dualFilter_nonstationaryIdeal`,
  `Order.isFineNormal_nonstationaryIdeal`, `Order.isFineNormal_nonstationaryIdeal_aleph_one`,
  `Order.Ideal.isFineNormal_principal_compl_singleton_top`,
  `Order.Ideal.not_isFineNormal_nat`, `Order.Ideal.not_isFineNormal_principal_empty_nat`

## References

* Todd Eisworth, *Galvin's Conjecture and Weakly Precipitous Ideals*, arXiv:2307.07369 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Cardinal Ordinal Set

namespace Set

section DiagUnion

variable {α : Type*} [LT α]

/-- Diagonal union $\nabla_{b < a} f(b) = \{a \in \alpha \mid \exists b < a,\; a \in f(b)\}$ on a
type equipped with `<`, De Morgan dual to `Set.diagInter`. -/
def diagUnion (f : α → Set α) : Set α := {a : α | ∃ b < a, a ∈ f b}

/-- Unfolding equation for `Set.diagUnion`. -/
theorem diagUnion_def (f : α → Set α) : diagUnion f = {a : α | ∃ b < a, a ∈ f b} := rfl

/-- Membership characterization of `Set.diagUnion`. -/
@[simp, grind =]
theorem mem_diagUnion_iff {f : α → Set α} {a : α} :
    a ∈ diagUnion f ↔ ∃ b < a, a ∈ f b := Iff.rfl

/-- The complement of `Set.diagUnion f` equals the diagonal intersection of `(f b)ᶜ`. -/
theorem compl_diagUnion (f : α → Set α) :
    (diagUnion f)ᶜ = diagInter (fun b ↦ (f b)ᶜ) := by
  ext a
  simp only [mem_compl_iff, mem_diagUnion_iff, mem_diagInter_iff, not_exists, not_and]

/-- The diagonal union of `(f b)ᶜ` equals the complement of `Set.diagInter f`. -/
theorem diagUnion_compl (f : α → Set α) :
    diagUnion (fun b ↦ (f b)ᶜ) = (diagInter f)ᶜ := by
  ext a
  simp only [mem_diagUnion_iff, mem_compl_iff, mem_diagInter_iff, not_forall, exists_prop]

/-- The complement of `Set.diagInter f` equals `Set.diagUnion (fun b ↦ (f b)ᶜ)`. -/
theorem compl_diagInter (f : α → Set α) :
    (diagInter f)ᶜ = diagUnion (fun b ↦ (f b)ᶜ) :=
  (diagUnion_compl f).symm

/-- Pointwise monotonicity of `Set.diagUnion`. -/
@[gcongr]
theorem diagUnion_mono {f g : α → Set α} (h : ∀ b, f b ⊆ g b) :
    diagUnion f ⊆ diagUnion g :=
  fun _ ⟨b, hba, hab⟩ ↦ ⟨b, hba, h b hab⟩

/-- The diagonal union of the constant empty family is empty. -/
@[simp, grind =]
theorem diagUnion_empty : diagUnion (fun _ : α ↦ (∅ : Set α)) = ∅ := by
  ext a
  simp only [mem_diagUnion_iff, mem_empty_iff_false, and_false, exists_false]

/-- Every diagonal union `Set.diagUnion f` is contained in the full union `⋃ b, f b`. -/
theorem diagUnion_subset_iUnion (f : α → Set α) : diagUnion f ⊆ ⋃ b, f b :=
  fun _ ⟨b, _, hab⟩ ↦ mem_iUnion_of_mem b hab

/-- Diagonal union commutes with pointwise binary unions. -/
theorem diagUnion_union (f g : α → Set α) :
    diagUnion (fun b ↦ f b ∪ g b) = diagUnion f ∪ diagUnion g := by
  ext a
  simp only [mem_diagUnion_iff, mem_union]
  exact ⟨fun ⟨b, hba, hfg⟩ ↦ hfg.elim (fun hf ↦ Or.inl ⟨b, hba, hf⟩)
    (fun hg ↦ Or.inr ⟨b, hba, hg⟩),
    fun h ↦ h.elim (fun ⟨b, hba, hf⟩ ↦ ⟨b, hba, Or.inl hf⟩)
      (fun ⟨b, hba, hg⟩ ↦ ⟨b, hba, Or.inr hg⟩)⟩

end DiagUnion

end Set

namespace Order.Ideal

section DualFilterAndRestrict

variable {α : Type*}

/-- The dual filter $J^* = \{S \subseteq \alpha \mid S^c \in J\}$ associated to an order ideal
`J : Order.Ideal (Set α)` on the power set of `α`. -/
def dualFilter (J : Order.Ideal (Set α)) : Filter α where
  sets := {s : Set α | sᶜ ∈ J}
  univ_sets := by
    change (Set.univ : Set α)ᶜ ∈ J
    rw [compl_univ]
    exact J.bot_mem
  sets_of_superset {s t} hs hst := J.lower (compl_subset_compl.mpr hst) hs
  inter_sets {s t} hs ht := by
    change (s ∩ t)ᶜ ∈ J
    rw [compl_inter]
    exact J.sup_mem hs ht

/-- Underlying set family of `Order.Ideal.dualFilter J`. -/
theorem dualFilter_sets (J : Order.Ideal (Set α)) :
    J.dualFilter.sets = {s : Set α | sᶜ ∈ J} := rfl

/-- Membership characterization of `Order.Ideal.dualFilter`. -/
@[simp, grind =]
theorem mem_dualFilter_iff {J : Order.Ideal (Set α)} {s : Set α} :
    s ∈ J.dualFilter ↔ sᶜ ∈ J := Iff.rfl

/-- Complement membership characterization of `Order.Ideal.dualFilter`. -/
@[grind =]
theorem compl_mem_dualFilter_iff {J : Order.Ideal (Set α)} {s : Set α} :
    sᶜ ∈ J.dualFilter ↔ s ∈ J := by
  rw [mem_dualFilter_iff, compl_compl]

/-- `J`-almost-everywhere quantification `(∀ᶠ x in J.dualFilter, p x)` holds iff
`{x | p x}ᶜ ∈ J`. -/
@[simp, grind =]
theorem eventually_dualFilter {J : Order.Ideal (Set α)} {p : α → Prop} :
    (∀ᶠ x in J.dualFilter, p x) ↔ {x : α | p x}ᶜ ∈ J := Iff.rfl

/-- `J`-positive quantification `(∃ᶠ x in J.dualFilter, p x)` holds iff `{x | p x} ∉ J`. -/
@[simp, grind =]
theorem frequently_dualFilter {J : Order.Ideal (Set α)} {p : α → Prop} :
    (∃ᶠ x in J.dualFilter, p x) ↔ {x : α | p x} ∉ J := by
  rw [Filter.Frequently, eventually_dualFilter]
  have hset : {x : α | ¬ p x}ᶜ = {x : α | p x} := by ext x; simp
  rw [hset]

/-- Order-reversing monotonicity of `Order.Ideal.dualFilter`:
`I ≤ J ↔ J.dualFilter ≤ I.dualFilter`. -/
@[simp, grind =]
theorem dualFilter_le_dualFilter_iff {I J : Order.Ideal (Set α)} :
    J.dualFilter ≤ I.dualFilter ↔ I ≤ J := by
  constructor
  · intro h s hs
    have hmem : sᶜ ∈ I.dualFilter := compl_mem_dualFilter_iff.mpr hs
    exact compl_mem_dualFilter_iff.mp (h hmem)
  · intro h s hs
    exact h hs

/-- Injectivity of `Order.Ideal.dualFilter`. -/
theorem dualFilter_injective : Function.Injective (dualFilter (α := α)) :=
  fun _ _ h ↦ le_antisymm (dualFilter_le_dualFilter_iff.mp h.ge)
    (dualFilter_le_dualFilter_iff.mp h.le)

/-- `J.dualFilter` equals `⊥` if and only if `J = ⊤`. -/
@[simp, grind =]
theorem dualFilter_eq_bot_iff {J : Order.Ideal (Set α)} :
    J.dualFilter = ⊥ ↔ J = ⊤ := by
  rw [← Filter.empty_mem_iff_bot, mem_dualFilter_iff, compl_empty]
  exact top_mem_iff_eq_top

/-- `J.dualFilter` is proper (`Filter.NeBot`) if and only if `Set.univ ∉ J`. -/
theorem dualFilter_neBot_iff_univ_notMem {J : Order.Ideal (Set α)} :
    J.dualFilter.NeBot ↔ (Set.univ : Set α) ∉ J := by
  rw [Filter.neBot_iff, ne_eq, dualFilter_eq_bot_iff]
  exact top_notMem_iff_ne_top.symm

/-- `J.dualFilter` is proper (`Filter.NeBot`) if and only if `J ≠ ⊤`. -/
@[simp, grind =]
theorem dualFilter_neBot_iff {J : Order.Ideal (Set α)} :
    J.dualFilter.NeBot ↔ J ≠ ⊤ := by
  rw [Filter.neBot_iff, ne_eq, dualFilter_eq_bot_iff]

/-- The restriction $J \upharpoonright A = \{B \subseteq \alpha \mid A \cap B \in J\}$ of an ideal
`J : Order.Ideal (Set α)` to a subset `A : Set α`. -/
def restrict (J : Order.Ideal (Set α)) (A : Set α) : Order.Ideal (Set α) where
  carrier := {B : Set α | A ∩ B ∈ J}
  lower' {B₁ B₂} hB hmem := J.lower (inter_subset_inter_right A hB) hmem
  nonempty' := ⟨∅, by change A ∩ ∅ ∈ J; rw [inter_empty]; exact J.bot_mem⟩
  directed' B₁ h₁ B₂ h₂ := ⟨B₁ ∪ B₂, by
    change A ∩ (B₁ ∪ B₂) ∈ J
    rw [inter_union_distrib_left]
    exact J.sup_mem h₁ h₂, subset_union_left, subset_union_right⟩

/-- Underlying carrier of `Order.Ideal.restrict J A`. -/
theorem coe_restrict (J : Order.Ideal (Set α)) (A : Set α) :
    (J.restrict A : Set (Set α)) = {B : Set α | A ∩ B ∈ J} := rfl

/-- Membership characterization of `Order.Ideal.restrict`. -/
@[simp, grind =]
theorem mem_restrict_iff {J : Order.Ideal (Set α)} {A B : Set α} :
    B ∈ J.restrict A ↔ A ∩ B ∈ J := Iff.rfl

/-- Every ideal `J` is contained in its restriction `J.restrict A`. -/
theorem le_restrict (J : Order.Ideal (Set α)) (A : Set α) : J ≤ J.restrict A :=
  fun _ hB ↦ J.lower inter_subset_right hB

/-- The complement `Aᶜ` belongs to `J.restrict A`, so `A ∈ (J.restrict A).dualFilter`. -/
theorem compl_mem_restrict (J : Order.Ideal (Set α)) (A : Set α) :
    Aᶜ ∈ J.restrict A := by
  rw [mem_restrict_iff, inter_compl_self]
  exact J.bot_mem

/-- The restricting set `A` always belongs to the dual filter `(J.restrict A).dualFilter`. -/
theorem self_mem_dualFilter_restrict (J : Order.Ideal (Set α)) (A : Set α) :
    A ∈ (J.restrict A).dualFilter := by
  rw [mem_dualFilter_iff]
  exact J.compl_mem_restrict A

/-- Minimality of `J.restrict A`: an ideal `I` contains `J.restrict A` iff `J ≤ I` and `Aᶜ ∈ I`. -/
theorem restrict_le_iff {J I : Order.Ideal (Set α)} {A : Set α} :
    J.restrict A ≤ I ↔ J ≤ I ∧ Aᶜ ∈ I := by
  classical
  refine ⟨fun h ↦ ⟨(J.le_restrict A).trans h, h (J.compl_mem_restrict A)⟩,
    fun ⟨hJI, hAc⟩ B hB ↦ ?_⟩
  have hsub : B ⊆ (A ∩ B) ∪ Aᶜ := fun x hx ↦
    if hxA : x ∈ A then Or.inl ⟨hxA, hx⟩ else Or.inr hxA
  exact I.lower hsub (I.sup_mem (hJI hB) hAc)

/-- Iterated restriction `(J.restrict A).restrict B` equals `J.restrict (A ∩ B)`. -/
@[simp, grind =]
theorem restrict_restrict (J : Order.Ideal (Set α)) (A B : Set α) :
    (J.restrict A).restrict B = J.restrict (A ∩ B) := by
  ext C
  simp only [SetLike.mem_coe, mem_restrict_iff, inter_assoc]

/-- Restricting `J` to `Set.univ` recovers `J`. -/
@[simp, grind =]
theorem restrict_univ (J : Order.Ideal (Set α)) : J.restrict Set.univ = J := by
  ext B
  simp only [SetLike.mem_coe, mem_restrict_iff, univ_inter]

/-- `J.restrict A = ⊤` if and only if `A ∈ J`. -/
@[simp, grind =]
theorem restrict_eq_top_iff {J : Order.Ideal (Set α)} {A : Set α} :
    J.restrict A = ⊤ ↔ A ∈ J := by
  rw [← top_mem_iff_eq_top]
  change Set.univ ∈ J.restrict A ↔ A ∈ J
  rw [mem_restrict_iff, inter_univ]

/-- `J.restrict A` is proper (`≠ ⊤`) if and only if `A` is `J`-positive (`A ∉ J`). -/
theorem restrict_ne_top_iff {J : Order.Ideal (Set α)} {A : Set α} :
    J.restrict A ≠ ⊤ ↔ A ∉ J :=
  restrict_eq_top_iff.not

/-- The dual filter of `J.restrict A` is `Filter.principal A ⊓ J.dualFilter`. -/
theorem dualFilter_restrict (J : Order.Ideal (Set α)) (A : Set α) :
    (J.restrict A).dualFilter = Filter.principal A ⊓ J.dualFilter := by
  rw [inf_comm]
  ext S
  rw [mem_dualFilter_iff, mem_restrict_iff, Filter.mem_inf_principal]
  have hset : {x : α | x ∈ A → x ∈ S}ᶜ = A ∩ Sᶜ := by
    ext x
    simp only [mem_compl_iff, mem_ofPred_eq, not_imp, mem_inter_iff]
  rw [mem_dualFilter_iff, hset]

/-- Monotonicity of `Order.Ideal.restrict`: if `A ⊆ B`, then `J.restrict B ≤ J.restrict A`. -/
theorem restrict_anti {J : Order.Ideal (Set α)} {A B : Set α} (hAB : A ⊆ B) :
    J.restrict B ≤ J.restrict A :=
  fun C hC ↦ J.lower (inter_subset_inter_left C hAB) hC

end DualFilterAndRestrict

section CountablyComplete

variable {α : Type*}

/-- An ideal `J : Order.Ideal (Set α)` is countably complete ($\sigma$-complete) if it is closed
under countable unions (`⋃ n : ℕ, f n ∈ J` whenever `∀ n, f n ∈ J`). -/
def IsCountablyComplete (J : Order.Ideal (Set α)) : Prop :=
  ∀ f : ℕ → Set α, (∀ n, f n ∈ J) → (⋃ n, f n) ∈ J

/-- Unfolding equation for `Order.Ideal.IsCountablyComplete`. -/
theorem isCountablyComplete_def (J : Order.Ideal (Set α)) :
    J.IsCountablyComplete = (∀ f : ℕ → Set α, (∀ n, f n ∈ J) → (⋃ n, f n) ∈ J) := rfl

/-- Characterization of `Order.Ideal.IsCountablyComplete`. -/
@[simp, grind =]
theorem isCountablyComplete_iff {J : Order.Ideal (Set α)} :
    J.IsCountablyComplete ↔ ∀ f : ℕ → Set α, (∀ n, f n ∈ J) → (⋃ n, f n) ∈ J := Iff.rfl

/-- An ideal `J` is countably complete iff `J.dualFilter` is a `CountableInterFilter`. -/
theorem isCountablyComplete_iff_countableInterFilter_dualFilter {J : Order.Ideal (Set α)} :
    J.IsCountablyComplete ↔ CountableInterFilter J.dualFilter := by
  constructor
  · intro hJ
    refine ⟨fun S hSc hSmem ↦ ?_⟩
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp only [sInter_empty, Filter.univ_mem]
    · obtain ⟨g, rfl⟩ := hSc.exists_eq_range hSne
      rw [sInter_range, mem_dualFilter_iff, compl_iInter]
      exact hJ (fun n ↦ (g n)ᶜ) fun n ↦ mem_dualFilter_iff.mp (hSmem (g n) ⟨n, rfl⟩)
  · intro hF f hf
    rw [← compl_mem_dualFilter_iff, compl_iUnion]
    exact (@countable_iInter_mem _ _ J.dualFilter hF _ _).mpr fun n ↦
      compl_mem_dualFilter_iff.mpr (hf n)

/-- Every countably complete ideal is closed under countable `sUnion`. -/
theorem IsCountablyComplete.sUnion_mem {J : Order.Ideal (Set α)} (hJ : J.IsCountablyComplete)
    {𝒮 : Set (Set α)} (h𝒮 : 𝒮.Countable) (hmem : ∀ s ∈ 𝒮, s ∈ J) : ⋃₀ 𝒮 ∈ J := by
  have hF : CountableInterFilter J.dualFilter :=
    isCountablyComplete_iff_countableInterFilter_dualFilter.mp hJ
  rw [← compl_mem_dualFilter_iff, compl_sUnion]
  have hcompl_cnt : (compl '' 𝒮).Countable := h𝒮.image compl
  refine (@countable_sInter_mem _ _ hF _ hcompl_cnt).mpr ?_
  rintro _ ⟨s, hs𝒮, rfl⟩
  exact compl_mem_dualFilter_iff.mpr (hmem s hs𝒮)

/-- Every countably complete ideal is closed under countable indexed unions. -/
theorem IsCountablyComplete.iUnion_mem {J : Order.Ideal (Set α)} (hJ : J.IsCountablyComplete)
    {ι : Type*} [Countable ι] {f : ι → Set α} (hf : ∀ i, f i ∈ J) : (⋃ i, f i) ∈ J := by
  rw [← sUnion_range]
  refine hJ.sUnion_mem (countable_range f) ?_
  rintro _ ⟨i, rfl⟩
  exact hf i

/-- Countable pigeonhole principle for `J`-positive sets: if a countable union `⋃ i, f i` is
`J`-positive for a countably complete ideal `J`, then some piece `f i` is `J`-positive. -/
theorem IsCountablyComplete.exists_notMem_of_iUnion_notMem {J : Order.Ideal (Set α)}
    (hJ : J.IsCountablyComplete) {ι : Type*} [Countable ι] {f : ι → Set α}
    (hpos : (⋃ i, f i) ∉ J) : ∃ i : ι, f i ∉ J := by
  by_contra! hall
  exact hpos (hJ.iUnion_mem hall)

/-- Restricting a countably complete ideal `J` to any set `A` yields a countably complete ideal. -/
theorem IsCountablyComplete.restrict {J : Order.Ideal (Set α)} (hJ : J.IsCountablyComplete)
    (A : Set α) : (J.restrict A).IsCountablyComplete := by
  intro f hf
  rw [mem_restrict_iff, inter_iUnion]
  exact hJ (fun n ↦ A ∩ f n) hf

end CountablyComplete

section NormalLT

variable {α : Type*} [LT α]

/-- An ideal `J : Order.Ideal (Set α)` on `(α, <)` is normal if `J` is proper (`Set.univ ∉ J`)
and closed under diagonal unions (`Set.diagUnion f ∈ J` whenever `∀ b, f b ∈ J`). -/
def IsNormal (J : Order.Ideal (Set α)) : Prop :=
  (Set.univ : Set α) ∉ J ∧ ∀ f : α → Set α, (∀ b, f b ∈ J) → Set.diagUnion f ∈ J

/-- Unfolding equation for `Order.Ideal.IsNormal`. -/
theorem isNormal_def (J : Order.Ideal (Set α)) :
    J.IsNormal =
      ((Set.univ : Set α) ∉ J ∧ ∀ f : α → Set α, (∀ b, f b ∈ J) → Set.diagUnion f ∈ J) := rfl

/-- Characterization of `Order.Ideal.IsNormal`. -/
@[simp, grind =]
theorem isNormal_iff {J : Order.Ideal (Set α)} :
    J.IsNormal ↔
      (Set.univ : Set α) ∉ J ∧ ∀ f : α → Set α, (∀ b, f b ∈ J) → Set.diagUnion f ∈ J := Iff.rfl

/-- `Set.univ` does not belong to any normal ideal. -/
theorem IsNormal.univ_notMem {J : Order.Ideal (Set α)} (hJ : J.IsNormal) :
    (Set.univ : Set α) ∉ J := hJ.1

/-- Every normal ideal is proper (`J ≠ ⊤`). -/
theorem IsNormal.ne_top {J : Order.Ideal (Set α)} (hJ : J.IsNormal) : J ≠ ⊤ :=
  top_notMem_iff_ne_top.mp hJ.1

/-- Every normal ideal satisfies `Order.Ideal.IsProper`. -/
theorem IsNormal.isProper {J : Order.Ideal (Set α)} (hJ : J.IsNormal) : J.IsProper :=
  isProper_of_ne_top hJ.ne_top

/-- Every normal ideal is closed under diagonal unions `Set.diagUnion`. -/
theorem IsNormal.diagUnion_mem {J : Order.Ideal (Set α)} (hJ : J.IsNormal) {f : α → Set α}
    (hf : ∀ b, f b ∈ J) : Set.diagUnion f ∈ J := hJ.2 f hf

/-- An ideal `J` is normal if and only if its dual filter `J.dualFilter` is normal. -/
theorem isNormal_iff_isNormal_dualFilter {J : Order.Ideal (Set α)} :
    J.IsNormal ↔ J.dualFilter.IsNormal := by
  rw [isNormal_iff, Filter.isNormal_iff, dualFilter_neBot_iff_univ_notMem]
  refine and_congr_right fun _ ↦ ⟨fun hJ f hf ↦ ?_, fun hF f hf ↦ ?_⟩
  · rw [mem_dualFilter_iff, Set.compl_diagInter]
    exact hJ (fun b ↦ (f b)ᶜ) fun b ↦ mem_dualFilter_iff.mp (hf b)
  · rw [← compl_mem_dualFilter_iff, Set.compl_diagUnion]
    exact hF (fun b ↦ (f b)ᶜ) fun b ↦ compl_mem_dualFilter_iff.mpr (hf b)

/-- If `J` is normal and `f b ∈ J.dualFilter` for all `b`, then `Set.diagInter f ∈ J.dualFilter`. -/
theorem IsNormal.diagInter_mem_dualFilter {J : Order.Ideal (Set α)} (hJ : J.IsNormal)
    {f : α → Set α} (hf : ∀ b, f b ∈ J.dualFilter) : Set.diagInter f ∈ J.dualFilter :=
  (isNormal_iff_isNormal_dualFilter.mp hJ).diagInter_mem hf

/-- Fodor's pressing-down theorem for normal ideals: if `J` is a normal ideal on `(α, <)`,
`S ∉ J` is `J`-positive, and `g : α → α` is regressive on `S`, then some fiber
`{x ∈ S | g x = y}` is `J`-positive (`∉ J`). -/
theorem IsNormal.exists_notMem_fiber_of_isRegressiveOn {J : Order.Ideal (Set α)} (hJ : J.IsNormal)
    {S : Set α} (hS : S ∉ J) {g : α → α} (hg : Set.IsRegressiveOn g S) :
    ∃ y : α, {x ∈ S | g x = y} ∉ J := by
  by_contra! hall
  have hsub : S ⊆ Set.diagUnion (fun y ↦ {x ∈ S | g x = y}) := fun x hx ↦
    ⟨g x, hg x hx, hx, rfl⟩
  exact hS (J.lower hsub (hJ.diagUnion_mem hall))

/-- Fodor's pressing-down characterization of normal ideals on `(α, <)`. -/
theorem isNormal_iff_fodor {J : Order.Ideal (Set α)} :
    J.IsNormal ↔ (Set.univ : Set α) ∉ J ∧
      ∀ S : Set α, S ∉ J → ∀ g : α → α, Set.IsRegressiveOn g S →
        ∃ y : α, {x ∈ S | g x = y} ∉ J := by
  refine ⟨fun hJ ↦ ⟨hJ.univ_notMem, fun _ hS _ hg ↦
    hJ.exists_notMem_fiber_of_isRegressiveOn hS hg⟩,
    fun ⟨huniv, hfodor⟩ ↦ ⟨huniv, fun f hf ↦ ?_⟩⟩
  by_contra hnot
  classical
  let g : α → α := fun x ↦ if hx : x ∈ Set.diagUnion f then hx.choose else x
  have hg : Set.IsRegressiveOn g (Set.diagUnion f) := fun x hx ↦ by
    simpa only [g, hx, ↓reduceDIte] using hx.choose_spec.1
  obtain ⟨y, hy⟩ := hfodor (Set.diagUnion f) hnot g hg
  have hsub : {x ∈ Set.diagUnion f | g x = y} ⊆ f y := by
    rintro x ⟨hx, rfl⟩
    simpa only [g, hx, ↓reduceDIte] using hx.choose_spec.2
  exact hy (J.lower hsub (hf y))

/-- Restricting a normal ideal `J` to a `J`-positive set `A ∉ J` yields a normal ideal. -/
theorem IsNormal.restrict {J : Order.Ideal (Set α)} (hJ : J.IsNormal) {A : Set α} (hA : A ∉ J) :
    (J.restrict A).IsNormal := by
  refine ⟨?_, fun f hf ↦ ?_⟩
  · rw [mem_restrict_iff, inter_univ]
    exact hA
  · rw [mem_restrict_iff]
    have heq : A ∩ Set.diagUnion f = Set.diagUnion (fun b ↦ A ∩ f b) := by
      ext x
      simp only [mem_inter_iff, mem_diagUnion_iff]
      exact ⟨fun ⟨hxA, b, hbx, hxf⟩ ↦ ⟨b, hbx, hxA, hxf⟩,
        fun ⟨b, hbx, hxA, hxf⟩ ↦ ⟨hxA, b, hbx, hxf⟩⟩
    rw [heq]
    exact hJ.diagUnion_mem hf

end NormalLT

section FineNormalPreorder

variable {α : Type*} [Preorder α]

/-- An ideal `J : Order.Ideal (Set α)` on a preorder `α` is a fine normal ideal if `J` is normal
and `(Set.Ici a)ᶜ ∈ J` for every `a : α`. -/
def IsFineNormal (J : Order.Ideal (Set α)) : Prop :=
  J.IsNormal ∧ ∀ a : α, (Set.Ici a)ᶜ ∈ J

/-- Unfolding equation for `Order.Ideal.IsFineNormal`. -/
theorem isFineNormal_def (J : Order.Ideal (Set α)) :
    J.IsFineNormal = (J.IsNormal ∧ ∀ a : α, (Set.Ici a)ᶜ ∈ J) := rfl

/-- Characterization of `Order.Ideal.IsFineNormal`. -/
@[simp, grind =]
theorem isFineNormal_iff {J : Order.Ideal (Set α)} :
    J.IsFineNormal ↔ J.IsNormal ∧ ∀ a : α, (Set.Ici a)ᶜ ∈ J := Iff.rfl

/-- Every fine normal ideal is normal. -/
theorem IsFineNormal.isNormal {J : Order.Ideal (Set α)} (hJ : J.IsFineNormal) : J.IsNormal := hJ.1

/-- Every fine normal ideal is proper (`J ≠ ⊤`). -/
theorem IsFineNormal.ne_top {J : Order.Ideal (Set α)} (hJ : J.IsFineNormal) : J ≠ ⊤ := hJ.1.ne_top

/-- Every fine normal ideal omits `Set.univ`. -/
theorem IsFineNormal.univ_notMem {J : Order.Ideal (Set α)} (hJ : J.IsFineNormal) :
    (Set.univ : Set α) ∉ J := hJ.1.univ_notMem

/-- Every fine normal ideal contains `(Set.Ici a)ᶜ` for every `a : α`. -/
theorem IsFineNormal.compl_Ici_mem {J : Order.Ideal (Set α)} (hJ : J.IsFineNormal) (a : α) :
    (Set.Ici a)ᶜ ∈ J := hJ.2 a

/-- For a fine normal ideal `J`, every terminal ray `Set.Ici a` belongs to `J.dualFilter`. -/
theorem IsFineNormal.Ici_mem_dualFilter {J : Order.Ideal (Set α)} (hJ : J.IsFineNormal) (a : α) :
    Set.Ici a ∈ J.dualFilter :=
  mem_dualFilter_iff.mpr (hJ.compl_Ici_mem a)

/-- An ideal `J` is fine normal if and only if its dual filter `J.dualFilter` is fine normal. -/
theorem isFineNormal_iff_isFineNormal_dualFilter {J : Order.Ideal (Set α)} :
    J.IsFineNormal ↔ J.dualFilter.IsFineNormal := by
  rw [isFineNormal_iff, Filter.isFineNormal_iff, isNormal_iff_isNormal_dualFilter]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ mem_dualFilter_iff.symm

/-- Restricting a fine normal ideal `J` to a `J`-positive set `A ∉ J` yields a fine normal ideal. -/
theorem IsFineNormal.restrict {J : Order.Ideal (Set α)} (hJ : J.IsFineNormal) {A : Set α}
    (hA : A ∉ J) : (J.restrict A).IsFineNormal :=
  ⟨hJ.isNormal.restrict hA, fun a ↦ J.le_restrict A (hJ.compl_Ici_mem a)⟩

/-- Any element `a : α` that is not a top element (`¬ IsTop a`) has `{a} ∈ J` for every fine
normal ideal `J`. -/
theorem IsFineNormal.singleton_mem_of_not_isTop {J : Order.Ideal (Set α)} (hJ : J.IsFineNormal)
    {a : α} (ha : ¬ IsTop a) : ({a} : Set α) ∈ J := by
  rw [IsTop] at ha
  push Not at ha
  obtain ⟨b, hba⟩ := ha
  refine J.lower ?_ (hJ.compl_Ici_mem b)
  rw [singleton_subset_iff, mem_compl_iff, mem_Ici]
  exact hba

/-- On any preorder with a top element `⊤`, `Order.Ideal.principal ({(⊤ : α)}ᶜ)` is a fine normal
ideal, dual to `pure ⊤`. -/
theorem isFineNormal_principal_compl_singleton_top [OrderTop α] :
    (Order.Ideal.principal ({(⊤ : α)}ᶜ : Set α)).IsFineNormal := by
  rw [isFineNormal_iff_isFineNormal_dualFilter]
  have heq : (Order.Ideal.principal ({(⊤ : α)}ᶜ : Set α)).dualFilter = pure (⊤ : α) := by
    ext S
    simp only [mem_dualFilter_iff, mem_principal, subset_compl_singleton_iff, mem_compl_iff,
      not_not, Filter.mem_pure]
  rw [heq]
  exact Filter.isFineNormal_pure_top

end FineNormalPreorder

section FineNormalLinearOrder

variable {α : Type*} [LinearOrder α]

/-- On any linear order `α`, every initial segment `Set.Iio a` belongs to any fine normal ideal. -/
theorem IsFineNormal.Iio_mem {J : Order.Ideal (Set α)} (hJ : J.IsFineNormal) (a : α) :
    Set.Iio a ∈ J := by
  simpa only [compl_Ici] using hJ.compl_Ici_mem a

/-- On a linear order without a maximum element (`[NoMaxOrder α]`), every singleton belongs to any
fine normal ideal. -/
theorem IsFineNormal.singleton_mem [NoMaxOrder α] {J : Order.Ideal (Set α)} (hJ : J.IsFineNormal)
    (a : α) : ({a} : Set α) ∈ J := by
  obtain ⟨b, hab⟩ := exists_gt a
  exact hJ.singleton_mem_of_not_isTop fun htop ↦ hab.not_ge (htop b)

/-- On a linear order without a maximum element (`[NoMaxOrder α]`), every closed initial segment
`Set.Iic a` belongs to any fine normal ideal. -/
theorem IsFineNormal.Iic_mem [NoMaxOrder α] {J : Order.Ideal (Set α)} (hJ : J.IsFineNormal)
    (a : α) : Set.Iic a ∈ J := by
  obtain ⟨b, hab⟩ := exists_gt a
  exact J.lower (fun _ hx ↦ hx.trans_lt hab) (hJ.Iio_mem b)

/-- On a linear order without a maximum element (`[NoMaxOrder α]`), every `J`-positive set `A ∉ J`
for a fine normal ideal `J` is unbounded above: for every `a : α`, there exists `b ∈ A` with
`a < b`. -/
theorem IsFineNormal.exists_gt_mem_of_notMem [NoMaxOrder α] {J : Order.Ideal (Set α)}
    (hJ : J.IsFineNormal) {A : Set α} (hA : A ∉ J) (a : α) : ∃ b ∈ A, a < b := by
  by_contra! hbdd
  exact hA (J.lower (fun b hb ↦ hbdd b hb) (hJ.Iic_mem a))

/-- On a linear order `α`, the dual filter of any fine normal ideal `J` satisfies
`CardinalInterFilter J.dualFilter (Order.cof α)`. -/
theorem IsFineNormal.cardinalInterFilter_dualFilter {J : Order.Ideal (Set α)}
    (hJ : J.IsFineNormal) : CardinalInterFilter J.dualFilter (Order.cof α) :=
  (isFineNormal_iff_isFineNormal_dualFilter.mp hJ).cardinalInterFilter

/-- Every fine normal ideal `J` on a linear order `α` is `< Order.cof α`-complete: any family
`𝒮` of `< Order.cof α` sets in `J` has `⋃₀ 𝒮 ∈ J`. -/
theorem IsFineNormal.sUnion_mem {J : Order.Ideal (Set α)} (hJ : J.IsFineNormal)
    {𝒮 : Set (Set α)} (h𝒮 : #𝒮 < Order.cof α) (hmem : ∀ s ∈ 𝒮, s ∈ J) : ⋃₀ 𝒮 ∈ J := by
  rw [← compl_mem_dualFilter_iff, compl_sUnion]
  have hcard : #(compl '' 𝒮) < Order.cof α := mk_image_le.trans_lt h𝒮
  refine (isFineNormal_iff_isFineNormal_dualFilter.mp hJ).sInter_mem hcard ?_
  rintro _ ⟨s, hs, rfl⟩
  exact compl_mem_dualFilter_iff.mpr (hmem s hs)

/-- Every fine normal ideal `J` on a linear order `α` with `ℵ₀ < Order.cof α` is countably
complete. -/
theorem IsFineNormal.isCountablyComplete_of_aleph0_lt_cof {J : Order.Ideal (Set α)}
    (hJ : J.IsFineNormal) (hcof : ℵ₀ < Order.cof α) : J.IsCountablyComplete := by
  rw [isCountablyComplete_iff_countableInterFilter_dualFilter]
  have : CardinalInterFilter J.dualFilter (Order.cof α) := hJ.cardinalInterFilter_dualFilter
  exact CardinalInterFilter.toCountableInterFilter J.dualFilter hcof

end FineNormalLinearOrder

/-- Every fine normal ideal on `(ℵ₁ : Cardinal.{u}).ord.ToType` is countably complete. -/
theorem isCountablyComplete_of_isFineNormal_aleph_one.{u}
    {J : Order.Ideal (Set (ℵ₁ : Cardinal.{u}).ord.ToType)} (hJ : J.IsFineNormal) :
    J.IsCountablyComplete := by
  refine hJ.isCountablyComplete_of_aleph0_lt_cof ?_
  have hcof : Order.cof (ℵ₁ : Cardinal.{u}).ord.ToType = ℵ₁ := by
    rw [← Ordinal.cof_type (ℵ₁ : Cardinal.{u}).ord.ToType, Ordinal.type_toType,
      isRegular_aleph_one.cof_ord]
  rw [hcof]
  exact aleph0_lt_aleph_one

/-- Concrete `[Nontrivial]` positive witness: `Order.Ideal.principal ({(⊤ : WithTop ℕ)}ᶜ)` on
`WithTop ℕ` is a fine normal ideal. -/
theorem isFineNormal_principal_compl_singleton_top_withTop_nat :
    (Order.Ideal.principal ({(⊤ : WithTop ℕ)}ᶜ : Set (WithTop ℕ))).IsFineNormal :=
  isFineNormal_principal_compl_singleton_top

/-- No fine normal ideal exists on `ℕ`. -/
theorem not_isFineNormal_nat (J : Order.Ideal (Set ℕ)) : ¬ J.IsFineNormal := by
  intro hJ
  have hsingle : ∀ n : ℕ, ({n} : Set ℕ) ∈ J := fun n ↦ hJ.singleton_mem n
  have hsub : (Set.univ : Set ℕ) ⊆ ({0} : Set ℕ) ∪ Set.diagUnion (fun n : ℕ ↦ ({n + 1} : Set ℕ)) :=
    fun n _ ↦ by
      rcases n with _ | m
      · exact Or.inl rfl
      · exact Or.inr ⟨m, Nat.lt_succ_self m, rfl⟩
  exact hJ.univ_notMem (J.lower hsub (J.sup_mem (hsingle 0)
    (hJ.isNormal.diagUnion_mem fun n ↦ hsingle (n + 1))))

/-- Concrete `[Nontrivial]` negative witness: `Order.Ideal.principal ∅` on `ℕ` is not a fine normal
ideal. -/
theorem not_isFineNormal_principal_empty_nat :
    ¬ (Order.Ideal.principal (∅ : Set ℕ)).IsFineNormal :=
  not_isFineNormal_nat _

end Order.Ideal

namespace Order

section NonstationaryIdeal

variable {α : Type*} [LinearOrder α] [WellFoundedLT α]

variable (α) in
/-- The nonstationary ideal $\mathrm{NS}_\alpha$ on a well-founded linear order `α` with
`Order.cof α ≠ ℵ₀`, consisting of all subsets `S ⊆ α` whose complement contains a club subset of `α`
(equivalently, all nonstationary subsets of `α`). -/
def nonstationaryIdeal (hα : Order.cof α ≠ ℵ₀) : Order.Ideal (Set α) where
  carrier := {S : Set α | Sᶜ ∈ clubFilter α hα}
  lower' {S T} hST hT := (clubFilter α hα).sets_of_superset hT (compl_subset_compl.mpr hST)
  nonempty' := ⟨∅, by
    change (∅ : Set α)ᶜ ∈ clubFilter α hα
    rw [compl_empty]
    exact Filter.univ_mem⟩
  directed' S hS T hT := ⟨S ∪ T, by
    change (S ∪ T)ᶜ ∈ clubFilter α hα
    rw [compl_union]
    exact Filter.inter_mem hS hT, subset_union_left, subset_union_right⟩

/-- Underlying carrier of `Order.nonstationaryIdeal α hα`. -/
theorem coe_nonstationaryIdeal (hα : Order.cof α ≠ ℵ₀) :
    (nonstationaryIdeal α hα : Set (Set α)) = {S : Set α | Sᶜ ∈ clubFilter α hα} := rfl

/-- Membership characterization of `Order.nonstationaryIdeal`: `S ∈ nonstationaryIdeal α hα` iff
`Sᶜ ∈ clubFilter α hα`. -/
@[simp, grind =]
theorem mem_nonstationaryIdeal_iff {hα : Order.cof α ≠ ℵ₀} {S : Set α} :
    S ∈ nonstationaryIdeal α hα ↔ Sᶜ ∈ clubFilter α hα := Iff.rfl

/-- Stationary sets are precisely the `nonstationaryIdeal`-positive sets:
`S ∉ nonstationaryIdeal α hα` if and only if `IsStationary S`. -/
theorem notMem_nonstationaryIdeal_iff_isStationary (hα : Order.cof α ≠ ℵ₀) {S : Set α} :
    S ∉ nonstationaryIdeal α hα ↔ IsStationary S :=
  (isStationary_iff_compl_notMem_clubFilter hα).symm

/-- Nonstationary duality: `S ∈ nonstationaryIdeal α hα` if and only if `¬ IsStationary S`. -/
theorem mem_nonstationaryIdeal_iff_not_isStationary (hα : Order.cof α ≠ ℵ₀) {S : Set α} :
    S ∈ nonstationaryIdeal α hα ↔ ¬ IsStationary S :=
  not_iff_comm.mp (notMem_nonstationaryIdeal_iff_isStationary hα) |>.symm

/-- The dual filter of `Order.nonstationaryIdeal α hα` is `Order.clubFilter α hα`. -/
@[simp, grind =]
theorem dualFilter_nonstationaryIdeal (hα : Order.cof α ≠ ℵ₀) :
    (nonstationaryIdeal α hα).dualFilter = clubFilter α hα := by
  ext S
  rw [Order.Ideal.mem_dualFilter_iff, mem_nonstationaryIdeal_iff, compl_compl]

/-- On a nonempty well-founded regular cardinal order `α` with `Order.cof α ≠ ℵ₀`,
`Order.nonstationaryIdeal α hα` is a fine normal ideal. -/
theorem isFineNormal_nonstationaryIdeal [Nonempty α] [IsRegularCardinalOrder α]
    (hα : Order.cof α ≠ ℵ₀) : (nonstationaryIdeal α hα).IsFineNormal := by
  rw [Order.Ideal.isFineNormal_iff_isFineNormal_dualFilter, dualFilter_nonstationaryIdeal]
  exact isFineNormal_clubFilter hα

/-- Minimality of `Order.nonstationaryIdeal α hα` among fine normal ideals on a well-founded linear
order `α` with `Order.cof α ≠ ℵ₀`: every fine normal ideal `J` on `α` satisfies
`nonstationaryIdeal α hα ≤ J`. -/
theorem nonstationaryIdeal_le_of_isFineNormal (hα : Order.cof α ≠ ℵ₀)
    {J : Order.Ideal (Set α)} (hJ : J.IsFineNormal) : nonstationaryIdeal α hα ≤ J := by
  have : Nonempty α := by
    by_contra! hemp
    have huniv : (Set.univ : Set α) = ∅ := Set.eq_empty_of_isEmpty Set.univ
    exact hJ.univ_notMem (huniv ▸ J.bot_mem)
  rw [← Order.Ideal.dualFilter_le_dualFilter_iff, dualFilter_nonstationaryIdeal,
    clubFilter_eq_generate, Filter.le_generate_iff]
  intro C hC
  change C ∈ J.dualFilter
  have hJF : J.dualFilter.IsFineNormal :=
    Order.Ideal.isFineNormal_iff_isFineNormal_dualFilter.mp hJ
  by_cases htop : ∃ m : α, IsTop m
  · obtain ⟨m, hm⟩ := htop
    obtain ⟨c, hcC, hmc⟩ := hC.isCofinal m
    have hcm : c = m := le_antisymm (hm c) hmc
    subst hcm
    refine Filter.mem_of_superset (hJF.Ici_mem c) fun x hx ↦ ?_
    have hxc : x = c := le_antisymm (hm x) hx
    exact hxc ▸ hcC
  · push Not at htop
    have : NoMaxOrder α := ⟨fun a ↦ by
      have ha : ¬ IsTop a := htop a
      rw [IsTop] at ha
      push Not at ha
      exact ha⟩
    by_contra hnot
    have hcompl_pos : Cᶜ ∉ J := by rwa [Order.Ideal.mem_dualFilter_iff] at hnot
    obtain ⟨c₀, hc₀⟩ := hC.nonempty
    have hnext : ∀ b : α, ∃ c ∈ C, b < c := fun b ↦ by
      obtain ⟨b', hbb'⟩ := exists_gt b
      obtain ⟨c, hcC, hb'c⟩ := hC.isCofinal b'
      exact ⟨c, hcC, hbb'.trans_le hb'c⟩
    choose next hnextC hnext_gt using hnext
    let f : α → Set α := fun b ↦ Set.Ioi (next b)
    have hf : ∀ b, f b ∈ J.dualFilter := fun b ↦ by
      obtain ⟨w, hw⟩ := exists_gt (next b)
      exact Filter.mem_of_superset (hJF.Ici_mem w) fun _ hx ↦ hw.trans_le hx
    have hgood : Set.Ioi c₀ ∩ Set.diagInter f ∈ J.dualFilter :=
      Filter.inter_mem (by
        obtain ⟨w, hw⟩ := exists_gt c₀
        exact Filter.mem_of_superset (hJF.Ici_mem w) fun _ hx ↦ hw.trans_le hx)
        (hJF.diagInter_mem hf)
    have hbad : Cᶜ ∩ (Set.Ioi c₀ ∩ Set.diagInter f)ᶜ ∈ J :=
      J.lower inter_subset_right (Order.Ideal.mem_dualFilter_iff.mp hgood)
    have hS_pos : Cᶜ ∩ (Set.Ioi c₀ ∩ Set.diagInter f) ∉ J := by
      intro hmem
      have hunion :
          (Cᶜ ∩ (Set.Ioi c₀ ∩ Set.diagInter f)) ∪ (Cᶜ ∩ (Set.Ioi c₀ ∩ Set.diagInter f)ᶜ) = Cᶜ :=
        inter_union_compl Cᶜ (Set.Ioi c₀ ∩ Set.diagInter f)
      exact hcompl_pos (hunion ▸ J.sup_mem hmem hbad)
    have hSne : (Cᶜ ∩ (Set.Ioi c₀ ∩ Set.diagInter f)).Nonempty :=
      Set.ne_empty_iff_nonempty.mp fun hemp ↦ hS_pos (by rw [hemp]; exact J.bot_mem)
    obtain ⟨a, haC, hac₀, had⟩ := hSne
    let D : Set α := {c ∈ C | c < a}
    have hDne : D.Nonempty := ⟨c₀, hc₀, hac₀⟩
    have hDsub : D ⊆ C := fun _ hc ↦ hc.1
    have hlub : IsLUB D a := by
      refine ⟨fun _ hc ↦ hc.2.le, fun u hu ↦ ?_⟩
      by_contra! hua
      have hnext_lt_a : next u < a := had u hua
      exact (hnext_gt u).not_ge (hu ⟨hnextC u, hnext_lt_a⟩)
    exact haC (hC.isLUB_mem hDsub hDne hlub)

end NonstationaryIdeal

/-- Concrete uncountable regular cardinal witness: `Order.nonstationaryIdeal` on
`(ℵ₁ : Cardinal.{u}).ord.ToType` is a fine normal ideal. -/
theorem isFineNormal_nonstationaryIdeal_aleph_one.{u} :
    (nonstationaryIdeal (ℵ₁ : Cardinal.{u}).ord.ToType
      cof_aleph_one_ord_toType_ne_aleph0).IsFineNormal := by
  rw [Order.Ideal.isFineNormal_iff_isFineNormal_dualFilter, dualFilter_nonstationaryIdeal]
  exact isFineNormal_clubFilter_aleph_one

/-- Every fine normal ideal on `(ℵ₁ : Cardinal.{u}).ord.ToType` contains the nonstationary ideal. -/
theorem nonstationaryIdeal_aleph_one_le_of_isFineNormal.{u}
    {J : Order.Ideal (Set (ℵ₁ : Cardinal.{u}).ord.ToType)} (hJ : J.IsFineNormal) :
    nonstationaryIdeal (ℵ₁ : Cardinal.{u}).ord.ToType cof_aleph_one_ord_toType_ne_aleph0 ≤ J :=
  nonstationaryIdeal_le_of_isFineNormal cof_aleph_one_ord_toType_ne_aleph0 hJ

end Order
