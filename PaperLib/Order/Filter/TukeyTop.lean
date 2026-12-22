module

public import PaperLib.Order.Filter.IndependentFamily
public import PaperLib.Order.Filter.Tukey.DedekindComplete

import TauCeti.Order.Filter.Basic

/-!
# Filter Inclusion Posets, Isbell's Criterion, and Tukey-Top Ultrafilters

This module develops the Tukey theory of filters and ultrafilters ordered by reverse inclusion
($\supseteq$) and reverse mod-finite inclusion ($\supseteq^*$), bridges reverse inclusion with the
order dual `{s : Set α // s ∈ F}ᵒᵈ` of `TauCeti`'s codirected filter-member subtype, establishes
Isbell's combinatorial criterion for Tukey dominance over finite-subset posets $[I]^{<\omega}$, and
proves Isbell's characterization and $\mathrm{ZFC}$ existence theorem for Tukey-top ultrafilters.

## Main declarations

- `Filter.RevInclusionPoset`, `Filter.RevInclusionPoset.orderIsoOrderDualSubtype`,
  `Filter.ModFiniteInclusionPoset`, `Filter.RevInclusionPoset.toModFinite`: upward-directed posets
  of filter members under $\supseteq$ and $\supseteq^*$, the order isomorphism with
  `{s : Set α // s ∈ F}ᵒᵈ`, and the monotone Tukey quotient $(F, \supseteq) \to (F, \supseteq^*)$.
- `Order.tukeyGe_finset_self`, `Order.tukeyGe_finset_iff_exists_finite_setOf_le`,
  `Order.tukeyGe_finset_iff_exists_infinite_unbounded`,
  `Order.tukeyGe_finset_iff_exists_countable_infinite_unbounded`, `Order.tukeyGe_finset_tfae`,
  `Filter.tukeyGe_revInclusionPoset_finset_iff`,
  `Filter.tukeyGe_modFiniteInclusionPoset_finset_iff`: maximality of $[P]^{<\omega}$ over a
  nonempty upward-directed preorder $P$ and Isbell's characterizations of $P \ge_T [I]^{<\omega}$.
- `Filter.IsTukeyTop`, `Ultrafilter.IsTukeyTop`, `Ultrafilter.isTukeyTop_tfae`,
  `Ultrafilter.isTukeyTop_nat_tfae`, `Ultrafilter.isTukeyTop_nat_three_tfae`,
  `Ultrafilter.exists_isTukeyTop_and_le_cofinite`: Tukey-top filters and ultrafilters under
  $\supseteq$, Isbell's $5$-way and $3$-way equivalences, and unconditional $\mathrm{ZFC}$
  existence via Isbell filters over Hausdorff's independent family.
-/

@[expose] public section

section FilterDirectedPosets

open Cardinal PaperLib.Order

/-- Carrier of members of a filter $F$ on $\alpha$ ordered by reverse inclusion
($A \le B \iff B \subseteq A$), forming a join-semilattice with binary intersection as join and
`Set.univ` as bottom. -/
structure Filter.RevInclusionPoset {α : Type*} (F : Filter α) where
  /-- The underlying filter member bundled as an element of `↥F.sets`. -/
  elem : ↥F.sets

namespace Filter.RevInclusionPoset

variable {α : Type*} {F : Filter α}

/-- Extensionality for `Filter.RevInclusionPoset F` by underlying sets. -/
@[ext]
theorem ext {A B : F.RevInclusionPoset} (h : A.elem.val = B.elem.val) : A = B := by
  cases A; cases B; congr; exact Subtype.ext h

/-- Construct an element of `Filter.RevInclusionPoset F` from $s \subseteq \alpha$ and $s \in F$. -/
def ofMem (s : Set α) (hs : s ∈ F) : F.RevInclusionPoset := ⟨⟨s, hs⟩⟩

/-- Definitional unfolding of `Filter.RevInclusionPoset.ofMem`. -/
lemma ofMem_def (s : Set α) (hs : s ∈ F) : ofMem s hs = ⟨⟨s, hs⟩⟩ := rfl

/-- The underlying subtype element of `ofMem s hs` is `⟨s, hs⟩`. -/
@[simp, grind =]
lemma elem_ofMem (s : Set α) (hs : s ∈ F) : (ofMem s hs).elem = ⟨s, hs⟩ := rfl

/-- The underlying set of `ofMem s hs` is `s`. -/
@[simp, grind =]
lemma elem_val_ofMem (s : Set α) (hs : s ∈ F) : (ofMem s hs).elem.val = s := rfl

/-- Reconstructing an element of `Filter.RevInclusionPoset F` from its underlying set and
membership proof recovers the element. -/
@[simp]
lemma ofMem_elem (A : F.RevInclusionPoset) : ofMem A.elem.val A.elem.property = A := by cases A; rfl

grind_pattern ofMem_elem => ofMem A.elem.val _, A.elem

/-- Equality of `ofMem` constructors reduces to equality of their underlying sets. -/
@[simp, grind =]
lemma ofMem_inj {s t : Set α} {hs : s ∈ F} {ht : t ∈ F} : ofMem s hs = ofMem t ht ↔ s = t :=
  ⟨fun h ↦ congrArg (fun x ↦ x.elem.val) h, fun h ↦ ext h⟩

/-- The underlying set `A.elem.1` of any `A : F.RevInclusionPoset` belongs to `F`. -/
lemma elem_mem (A : F.RevInclusionPoset) : A.elem.val ∈ F := A.elem.property

/-- Canonical bijection between `Filter.RevInclusionPoset F` and `↥F.sets`. -/
def equivSets (F : Filter α) : F.RevInclusionPoset ≃ ↥F.sets where
  toFun A := A.elem
  invFun s := ⟨s⟩
  left_inv A := by cases A; rfl
  right_inv _ := rfl

/-- Definitional unfolding of `Filter.RevInclusionPoset.equivSets`. -/
lemma equivSets_def (F : Filter α) :
    equivSets F = ⟨fun A ↦ A.elem, fun s ↦ ⟨s⟩, fun A ↦ by cases A; rfl, fun _ ↦ rfl⟩ := rfl

/-- Evaluation of `Filter.RevInclusionPoset.equivSets`. -/
@[simp, grind =]
lemma equivSets_apply (A : F.RevInclusionPoset) : equivSets F A = A.elem := rfl

/-- Evaluation of `(Filter.RevInclusionPoset.equivSets F).symm`. -/
@[simp, grind =]
lemma equivSets_symm_apply (s : ↥F.sets) : (equivSets F).symm s = ⟨s⟩ := rfl

/-- Cardinality of `Filter.RevInclusionPoset F` equals `#↥F.sets`. -/
lemma cardinal_mk_eq {α : Type*} (F : Filter α) : #F.RevInclusionPoset = #↥F.sets :=
  Cardinal.mk_congr (equivSets F)

/-- Cardinality bound `#F.RevInclusionPoset ≤ #(Set α)`. -/
lemma cardinal_mk_le {α : Type*} (F : Filter α) : #F.RevInclusionPoset ≤ #(Set α) :=
  (cardinal_mk_eq F).trans_le (Cardinal.mk_set_le F.sets)

/-- Partial order on `Filter.RevInclusionPoset F` by reverse set inclusion ($B \subseteq A$). -/
instance instPartialOrderRevInclusionPoset (F : Filter α) :
    PartialOrder F.RevInclusionPoset where
  le A B := B.elem.val ⊆ A.elem.val
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ hAB hBC := Set.Subset.trans hBC hAB
  le_antisymm _ _ hAB hBA := ext (Set.Subset.antisymm hBA hAB)

/-- Order characterization on `Filter.RevInclusionPoset F`: $A \le B \iff B \subseteq A$. -/
@[simp, grind =]
lemma le_iff {A B : F.RevInclusionPoset} : A ≤ B ↔ B.elem.val ⊆ A.elem.val := Iff.rfl

/-- Strict order characterization on `Filter.RevInclusionPoset F`: $A < B \iff B \subset A$. -/
@[simp, grind =]
lemma lt_iff {A B : F.RevInclusionPoset} : A < B ↔ B.elem.val ⊂ A.elem.val := by
  rw [Preorder.lt_iff_le_not_ge, Set.ssubset_def, le_iff, le_iff]

/-- Canonical order isomorphism identifying `Filter.RevInclusionPoset F` with the order dual
`{s : Set α // s ∈ F}ᵒᵈ` of `TauCeti`'s codirected subtype (`Filter.isCodirectedOrder_mem`). -/
def orderIsoOrderDualSubtype (F : Filter α) :
    F.RevInclusionPoset ≃o {s : Set α // s ∈ F}ᵒᵈ where
  toFun A := OrderDual.toDual ⟨A.elem.val, A.elem.property⟩
  invFun s := ofMem (OrderDual.ofDual s).val (OrderDual.ofDual s).property
  left_inv A := by cases A; rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Definitional unfolding of `Filter.RevInclusionPoset.orderIsoOrderDualSubtype`. -/
lemma orderIsoOrderDualSubtype_def (F : Filter α) :
    orderIsoOrderDualSubtype F =
      ⟨⟨fun A ↦ OrderDual.toDual ⟨A.elem.val, A.elem.property⟩,
        fun s ↦ ofMem (OrderDual.ofDual s).val (OrderDual.ofDual s).property,
        fun A ↦ by cases A; rfl, fun _ ↦ rfl⟩, Iff.rfl⟩ := rfl

/-- Evaluation of `Filter.RevInclusionPoset.orderIsoOrderDualSubtype`. -/
@[simp, grind =]
lemma orderIsoOrderDualSubtype_apply (A : F.RevInclusionPoset) :
    orderIsoOrderDualSubtype F A = OrderDual.toDual ⟨A.elem.val, A.elem.property⟩ := rfl

/-- Evaluation of `(Filter.RevInclusionPoset.orderIsoOrderDualSubtype F).symm`. -/
@[simp, grind =]
lemma orderIsoOrderDualSubtype_symm_apply (s : {s : Set α // s ∈ F}ᵒᵈ) :
    (orderIsoOrderDualSubtype F).symm s =
        ofMem (OrderDual.ofDual s).val (OrderDual.ofDual s).property := rfl

/-- Join-semilattice structure on `Filter.RevInclusionPoset F` with join $A \cap B \in F$. -/
instance instSemilatticeSupRevInclusionPoset (F : Filter α) :
    SemilatticeSup F.RevInclusionPoset where
  sup A B := ofMem (A.elem.val ∩ B.elem.val) (Filter.inter_mem A.elem.property B.elem.property)
  le_sup_left _ _ := Set.inter_subset_left
  le_sup_right _ _ := Set.inter_subset_right
  sup_le _ _ _ hAC hBC := Set.subset_inter hAC hBC

/-- The underlying set of `A ⊔ B` in `Filter.RevInclusionPoset F` is `A.elem.1 ∩ B.elem.1`. -/
@[simp, grind =]
lemma elem_val_sup (A B : F.RevInclusionPoset) : (A ⊔ B).elem.val = A.elem.val ∩ B.elem.val := rfl

/-- Bottom element `Set.univ` of `Filter.RevInclusionPoset F`. -/
instance instOrderBotRevInclusionPoset (F : Filter α) :
    OrderBot F.RevInclusionPoset where
  bot := ofMem Set.univ Filter.univ_mem
  bot_le A := Set.subset_univ A.elem.val

/-- The underlying set of `⊥ : F.RevInclusionPoset` is `Set.univ`. -/
@[simp, grind =]
lemma elem_val_bot : (⊥ : F.RevInclusionPoset).elem.val = Set.univ := rfl

/-- `Filter.RevInclusionPoset F` is inhabited by `⊥`. -/
instance instInhabitedRevInclusionPoset (F : Filter α) : Inhabited F.RevInclusionPoset := ⟨⊥⟩

/-- The default element of `Filter.RevInclusionPoset F` is `⊥`. -/
@[simp, grind =]
lemma default_eq_bot : (default : F.RevInclusionPoset) = ⊥ := rfl

/-- Non-degeneracy witness: `(Filter.cofinite : Filter ℕ).RevInclusionPoset` is nontrivial. -/
theorem nontrivial_cofinite_nat : Nontrivial (Filter.cofinite : Filter ℕ).RevInclusionPoset := by
  refine ⟨⊥, ofMem ({0}ᶜ : Set ℕ) (by simp), fun h ↦ ?_⟩
  have heq : (⊥ : (Filter.cofinite : Filter ℕ).RevInclusionPoset).elem.val = ({0}ᶜ : Set ℕ) :=
    congrArg (fun x ↦ x.elem.val) h
  have hmem : (0 : ℕ) ∈ ({0}ᶜ : Set ℕ) := heq ▸ Set.mem_univ 0
  exact hmem (Set.mem_singleton 0)

end Filter.RevInclusionPoset

/-- Carrier of members of a filter $F$ on $\alpha$ preordered by reverse mod-finite inclusion
($A \le B \iff B \setminus A$ is finite, i.e., $B \subseteq^* A$). -/
structure Filter.ModFiniteInclusionPoset {α : Type*} (F : Filter α) where
  /-- The underlying filter member bundled as an element of `↥F.sets`. -/
  elem : ↥F.sets

namespace Filter.ModFiniteInclusionPoset

variable {α : Type*} {F : Filter α}

/-- Extensionality for `Filter.ModFiniteInclusionPoset F` by underlying sets. -/
@[ext]
theorem ext {A B : F.ModFiniteInclusionPoset} (h : A.elem.val = B.elem.val) : A = B := by
  cases A; cases B; congr; exact Subtype.ext h

/-- Construct an element of `Filter.ModFiniteInclusionPoset F` from $s \in F$. -/
def ofMem (s : Set α) (hs : s ∈ F) : F.ModFiniteInclusionPoset := ⟨⟨s, hs⟩⟩

/-- Definitional unfolding of `Filter.ModFiniteInclusionPoset.ofMem`. -/
lemma ofMem_def (s : Set α) (hs : s ∈ F) : ofMem s hs = ⟨⟨s, hs⟩⟩ := rfl

/-- The underlying subtype element of `ofMem s hs` is `⟨s, hs⟩`. -/
@[simp, grind =]
lemma elem_ofMem (s : Set α) (hs : s ∈ F) : (ofMem s hs).elem = ⟨s, hs⟩ := rfl

/-- The underlying set of `ofMem s hs` is `s`. -/
@[simp, grind =]
lemma elem_val_ofMem (s : Set α) (hs : s ∈ F) : (ofMem s hs).elem.val = s := rfl

/-- Reconstructing an element of `Filter.ModFiniteInclusionPoset F` from its underlying set and
membership proof recovers the element. -/
@[simp]
lemma ofMem_elem (A : F.ModFiniteInclusionPoset) : ofMem A.elem.val A.elem.property = A := by
    cases A; rfl

grind_pattern ofMem_elem => ofMem A.elem.val _, A.elem

/-- Equality of `ofMem` constructors reduces to equality of their underlying sets. -/
@[simp, grind =]
lemma ofMem_inj {s t : Set α} {hs : s ∈ F} {ht : t ∈ F} : ofMem s hs = ofMem t ht ↔ s = t :=
  ⟨fun h ↦ congrArg (fun x ↦ x.elem.val) h, fun h ↦ ext h⟩

/-- The underlying set `A.elem.1` of any `A : F.ModFiniteInclusionPoset` belongs to `F`. -/
lemma elem_mem (A : F.ModFiniteInclusionPoset) : A.elem.val ∈ F := A.elem.property

/-- Canonical bijection between `Filter.ModFiniteInclusionPoset F` and `↥F.sets`. -/
def equivSets (F : Filter α) : F.ModFiniteInclusionPoset ≃ ↥F.sets where
  toFun A := A.elem
  invFun s := ⟨s⟩
  left_inv A := by cases A; rfl
  right_inv _ := rfl

/-- Definitional unfolding of `Filter.ModFiniteInclusionPoset.equivSets`. -/
lemma equivSets_def (F : Filter α) :
    equivSets F = ⟨fun A ↦ A.elem, fun s ↦ ⟨s⟩, fun A ↦ by cases A; rfl, fun _ ↦ rfl⟩ := rfl

/-- Evaluation of `Filter.ModFiniteInclusionPoset.equivSets`. -/
@[simp, grind =]
lemma equivSets_apply (A : F.ModFiniteInclusionPoset) : equivSets F A = A.elem := rfl

/-- Evaluation of `(Filter.ModFiniteInclusionPoset.equivSets F).symm`. -/
@[simp, grind =]
lemma equivSets_symm_apply (s : ↥F.sets) : (equivSets F).symm s = ⟨s⟩ := rfl

/-- Cardinality of `Filter.ModFiniteInclusionPoset F` equals `#↥F.sets`. -/
lemma cardinal_mk_eq {α : Type*} (F : Filter α) : #F.ModFiniteInclusionPoset = #↥F.sets :=
  Cardinal.mk_congr (equivSets F)

/-- Cardinality bound `#F.ModFiniteInclusionPoset ≤ #(Set α)`. -/
lemma cardinal_mk_le {α : Type*} (F : Filter α) : #F.ModFiniteInclusionPoset ≤ #(Set α) :=
  (cardinal_mk_eq F).trans_le (Cardinal.mk_set_le F.sets)

/-- Preorder on `Filter.ModFiniteInclusionPoset F` by reverse mod-finite inclusion
($A \le B \iff B \setminus A$ is finite). -/
instance instPreorderModFiniteInclusionPoset (F : Filter α) :
    Preorder F.ModFiniteInclusionPoset where
  le A B := (B.elem.val \ A.elem.val).Finite
  le_refl _ := by simp
  le_trans A B C hAB hBC :=
    (hBC.union hAB).subset fun x hx ↦ by
      by_cases hxB : x ∈ B.elem.val
      · exact Or.inr ⟨hxB, hx.2⟩
      · exact Or.inl ⟨hx.1, hxB⟩

/-- Preorder characterization on `Filter.ModFiniteInclusionPoset F`:
$A \le B \iff (B \setminus A).\mathrm{Finite}$. -/
@[simp, grind =]
lemma le_iff {A B : F.ModFiniteInclusionPoset} : A ≤ B ↔ (B.elem.val \ A.elem.val).Finite := Iff.rfl

/-- `Filter.ModFiniteInclusionPoset F` is inhabited by `Set.univ`. -/
instance instInhabitedModFiniteInclusionPoset (F : Filter α) :
    Inhabited F.ModFiniteInclusionPoset := ⟨ofMem Set.univ Filter.univ_mem⟩

/-- The underlying set of `default : F.ModFiniteInclusionPoset` is `Set.univ`. -/
@[simp, grind =]
lemma elem_val_default : (default : F.ModFiniteInclusionPoset).elem.val = Set.univ := rfl

/-- Upward directedness of `Filter.ModFiniteInclusionPoset F`, derived from `TauCeti`'s
`Filter.isCodirectedOrder_mem` on `{s : Set α // s ∈ F}ᵒᵈ`. -/
instance instIsDirectedOrderModFiniteInclusionPoset (F : Filter α) :
    IsDirectedOrder F.ModFiniteInclusionPoset where
  directed A B := by
    rcases IsDirected.directed (r := (· ≥ ·))
      (⟨A.elem.val, A.elem.property⟩ : {s : Set α // s ∈ F}) ⟨B.elem.val, B.elem.property⟩ with
          ⟨c, hca, hcb⟩
    exact ⟨ofMem c.val c.property, by simp [Set.sdiff_eq_empty.mpr hca],
      by simp [Set.sdiff_eq_empty.mpr hcb]⟩

/-- Non-degeneracy witness: `(Filter.cofinite : Filter ℕ).ModFiniteInclusionPoset` is
nontrivial. -/
theorem nontrivial_cofinite_nat :
    Nontrivial (Filter.cofinite : Filter ℕ).ModFiniteInclusionPoset := by
  refine ⟨ofMem Set.univ Filter.univ_mem, ofMem ({0}ᶜ : Set ℕ) (by simp), fun h ↦ ?_⟩
  have heq : (Set.univ : Set ℕ) = ({0}ᶜ : Set ℕ) := congrArg (fun x ↦ x.elem.val) h
  have hmem : (0 : ℕ) ∈ ({0}ᶜ : Set ℕ) := heq ▸ Set.mem_univ 0
  exact hmem (Set.mem_singleton 0)

end Filter.ModFiniteInclusionPoset

/-- Identity-carrier map sending an element of `Filter.RevInclusionPoset F` to the same filter
member in `Filter.ModFiniteInclusionPoset F`. -/
def Filter.RevInclusionPoset.toModFinite {α : Type*} (F : Filter α)
    (A : F.RevInclusionPoset) : F.ModFiniteInclusionPoset := ⟨A.elem⟩

/-- Definitional unfolding of `Filter.RevInclusionPoset.toModFinite`. -/
lemma Filter.RevInclusionPoset.toModFinite_def {α : Type*} (F : Filter α)
    (A : F.RevInclusionPoset) : A.toModFinite = ⟨A.elem⟩ := rfl

/-- `Filter.RevInclusionPoset.toModFinite` preserves the underlying filter member `elem`. -/
@[simp, grind =]
lemma Filter.RevInclusionPoset.toModFinite_elem {α : Type*} (F : Filter α)
    (A : F.RevInclusionPoset) : A.toModFinite.elem = A.elem := rfl

/-- Action of `Filter.RevInclusionPoset.toModFinite` on `RevInclusionPoset.ofMem`. -/
@[simp, grind =]
lemma Filter.RevInclusionPoset.toModFinite_ofMem {α : Type*} {F : Filter α}
    (s : Set α) (hs : s ∈ F) :
    (RevInclusionPoset.ofMem s hs).toModFinite = ModFiniteInclusionPoset.ofMem s hs := rfl

/-- The canonical carrier-identity map `toModFinite` is monotone. -/
lemma Filter.RevInclusionPoset.monotone_toModFinite {α : Type*} (F : Filter α) :
    Monotone (RevInclusionPoset.toModFinite F) :=
  fun _ _ h ↦ by
    rw [ModFiniteInclusionPoset.le_iff]; rw [RevInclusionPoset.le_iff] at h
    simp [Set.sdiff_eq_empty.mpr h]

/-- The canonical carrier-identity map `toModFinite` is surjective. -/
lemma Filter.RevInclusionPoset.surjective_toModFinite {α : Type*} (F : Filter α) :
    Function.Surjective (RevInclusionPoset.toModFinite F) :=
  fun B ↦ ⟨⟨B.elem⟩, by cases B; rfl⟩

/-- The canonical map $(F, \supseteq) \to (F, \supseteq^*)$ is a monotone Tukey quotient. -/
theorem Filter.isMonotoneTukeyQuotient_toModFinite {α : Type*} (F : Filter α) :
    IsMonotoneTukeyQuotient (RevInclusionPoset.toModFinite F) := by
  rw [isMonotoneTukeyQuotient_iff]
  refine ⟨RevInclusionPoset.monotone_toModFinite F, fun B ↦ ?_⟩
  rcases RevInclusionPoset.surjective_toModFinite F B with ⟨A, rfl⟩
  exact ⟨A.toModFinite, Set.mem_range_self A, le_rfl⟩

/-- The canonical map $(F, \supseteq) \to (F, \supseteq^*)$ is a monotone relative Tukey quotient
on universal subsets. -/
theorem Filter.isMonotoneRelativeTukeyQuotient_toModFinite {α : Type*} (F : Filter α) :
    IsMonotoneRelativeTukeyQuotient (Set.univ : Set F.RevInclusionPoset)
      (Set.univ : Set F.ModFiniteInclusionPoset) (RevInclusionPoset.toModFinite F) :=
  isMonotoneTukeyQuotient_iff_isMonotoneRelativeTukeyQuotient_univ.mp
    (Filter.isMonotoneTukeyQuotient_toModFinite F)

/-- For every filter $F$, $(F, \supseteq) \ge_T (F, \supseteq^*)$. -/
theorem Filter.tukeyGe_revInclusionPoset_modFiniteInclusionPoset {α : Type*} (F : Filter α) :
    TukeyGe F.RevInclusionPoset F.ModFiniteInclusionPoset :=
  (Filter.isMonotoneTukeyQuotient_toModFinite F).tukeyGe

/-- Pushforward monotonicity of $(F, \supseteq)$: if $\mathrm{Filter.map}\ \pi\ G = F$, then
$(G, \supseteq) \ge_T (F, \supseteq)$. -/
theorem Filter.tukeyGe_revInclusionPoset_of_map_eq {α β : Type*} {G : Filter β} {F : Filter α}
    {π : β → α} (h : Filter.map π G = F) :
    TukeyGe G.RevInclusionPoset F.RevInclusionPoset := by
  rw [tukeyGe_iff_exists_isGaloisTukeyConnection]
  refine ⟨fun A ↦ RevInclusionPoset.ofMem (π ⁻¹' A.elem.val) (Filter.mem_map.mp
      (h ▸ A.elem.property)),
    fun B ↦ RevInclusionPoset.ofMem (π '' B.elem.val)
      (h ▸ Filter.mem_map.mpr (Filter.mem_of_superset B.elem.property
          (Set.subset_preimage_image π _))),
    ?_⟩
  rw [isGaloisTukeyConnection_iff]
  intro A B hle
  rw [RevInclusionPoset.le_iff] at hle ⊢
  exact Set.image_subset_iff.mpr hle

/-- Pushforward monotonicity of $(F, \supseteq^*)$: if $\mathrm{Filter.map}\ \pi\ G = F$, then
$(G, \supseteq^*) \ge_T (F, \supseteq^*)$. -/
theorem Filter.tukeyGe_modFiniteInclusionPoset_of_map_eq {α β : Type*} {G : Filter β}
    {F : Filter α} {π : β → α} (h : Filter.map π G = F) :
    TukeyGe G.ModFiniteInclusionPoset F.ModFiniteInclusionPoset := by
  rw [tukeyGe_iff_exists_isGaloisTukeyConnection]
  refine ⟨fun A ↦ ModFiniteInclusionPoset.ofMem (π ⁻¹' A.elem.val)
      (Filter.mem_map.mp (h ▸ A.elem.property)),
    fun B ↦ ModFiniteInclusionPoset.ofMem (π '' B.elem.val)
      (h ▸ Filter.mem_map.mpr (Filter.mem_of_superset B.elem.property
          (Set.subset_preimage_image π _))),
    ?_⟩
  rw [isGaloisTukeyConnection_iff]
  intro A B hle
  rw [ModFiniteInclusionPoset.le_iff] at hle ⊢
  refine (hle.image π).subset ?_
  rintro _ ⟨⟨x, hxB, rfl⟩, hxA⟩
  exact ⟨x, ⟨hxB, hxA⟩, rfl⟩

/-- Ultrafilter pushforward monotonicity under $(U, \supseteq)$: if
$\mathrm{Ultrafilter.map}\ \pi\ V = U$, then $(V, \supseteq) \ge_T (U, \supseteq)$. -/
theorem Ultrafilter.tukeyGe_revInclusionPoset_of_map_eq {α β : Type*} {V : Ultrafilter β}
    {U : Ultrafilter α} {π : β → α} (h : Ultrafilter.map π V = U) :
    TukeyGe (V : Filter β).RevInclusionPoset (U : Filter α).RevInclusionPoset :=
  Filter.tukeyGe_revInclusionPoset_of_map_eq (congrArg Ultrafilter.toFilter h)

/-- Ultrafilter pushforward monotonicity under $(U, \supseteq^*)$: if
$\mathrm{Ultrafilter.map}\ \pi\ V = U$, then $(V, \supseteq^*) \ge_T (U, \supseteq^*)$. -/
theorem Ultrafilter.tukeyGe_modFiniteInclusionPoset_of_map_eq {α β : Type*} {V : Ultrafilter β}
    {U : Ultrafilter α} {π : β → α} (h : Ultrafilter.map π V = U) :
    TukeyGe (V : Filter β).ModFiniteInclusionPoset (U : Filter α).ModFiniteInclusionPoset :=
  Filter.tukeyGe_modFiniteInclusionPoset_of_map_eq (congrArg Ultrafilter.toFilter h)

/-- Bijection invariance of $(F, \supseteq)$: for any bijection $e : \alpha \simeq \beta$,
$(F, \supseteq) \equiv_T (\mathrm{Filter.map}\ e\ F, \supseteq)$. -/
theorem Filter.tukeyEquiv_revInclusionPoset_of_equiv {α β : Type*} (e : α ≃ β) (F : Filter α) :
    TukeyEquiv F.RevInclusionPoset (Filter.map e F).RevInclusionPoset := by
  rw [tukeyEquiv_iff_tukeyGe]
  refine ⟨Filter.tukeyGe_revInclusionPoset_of_map_eq rfl, ?_⟩
  have hsymm : Filter.map e.symm (Filter.map e F) = F := by
    rw [Filter.map_map, e.symm_comp_self, Filter.map_id]
  exact Filter.tukeyGe_revInclusionPoset_of_map_eq hsymm

/-- Bijection invariance of $(F, \supseteq^*)$: for any bijection $e : \alpha \simeq \beta$,
$(F, \supseteq^*) \equiv_T (\mathrm{Filter.map}\ e\ F, \supseteq^*)$. -/
theorem Filter.tukeyEquiv_modFiniteInclusionPoset_of_equiv {α β : Type*} (e : α ≃ β)
    (F : Filter α) :
    TukeyEquiv F.ModFiniteInclusionPoset (Filter.map e F).ModFiniteInclusionPoset := by
  rw [tukeyEquiv_iff_tukeyGe]
  refine ⟨Filter.tukeyGe_modFiniteInclusionPoset_of_map_eq rfl, ?_⟩
  have hsymm : Filter.map e.symm (Filter.map e F) = F := by
    rw [Filter.map_map, e.symm_comp_self, Filter.map_id]
  exact Filter.tukeyGe_modFiniteInclusionPoset_of_map_eq hsymm

end FilterDirectedPosets

namespace Order

section FinsetTukeyCriterion

open Cardinal PaperLib.Order

/-- Every nonempty upward-directed preorder $P$ is Tukey reducible to its finite-subset poset
`Finset P` ordered by inclusion: $\mathrm{Finset}\ P \ge_T P$. -/
theorem tukeyGe_finset_self (P : Type*) [Preorder P] [Nonempty P] [IsDirected P (· ≤ ·)] :
    TukeyGe (Finset P) P := by
  have : IsDirectedOrder P := ‹IsDirected P (· ≤ ·)›
  rw [tukeyGe_iff_exists_isGaloisTukeyConnection]
  choose φ hφ using fun F : Finset P ↦ F.finite_toSet.bddAbove
  refine ⟨fun q ↦ {q}, φ, ?_⟩
  rw [isGaloisTukeyConnection_iff]
  exact fun q F hsub ↦ hφ F (Finset.singleton_subset_iff.mp hsub)

/-- An injective map $e : I \to J$ induces $\mathrm{Finset}\ J \ge_T \mathrm{Finset}\ I$. -/
theorem tukeyGe_finset_of_injective {I J : Type*} {e : I → J} (he : Function.Injective e) :
    TukeyGe (Finset J) (Finset I) := by
  rw [tukeyGe_iff_exists_isGaloisTukeyConnection]
  classical
  let inv : J → Finset I := fun y ↦ if h : ∃ i : I, e i = y then {h.choose} else ∅
  refine ⟨fun F ↦ F.map ⟨e, he⟩, fun G ↦ G.biUnion inv, ?_⟩
  rw [isGaloisTukeyConnection_iff]
  intro F G hFG i hi
  have hei : e i ∈ G := hFG (Finset.mem_map_of_mem ⟨e, he⟩ hi)
  have hex : ∃ i' : I, e i' = e i := ⟨i, rfl⟩
  refine Finset.mem_biUnion.mpr ⟨e i, hei, ?_⟩
  simp [inv, hex, he hex.choose_spec]

/-- An embedding $I \hookrightarrow J$ induces $\mathrm{Finset}\ J \ge_T \mathrm{Finset}\ I$. -/
theorem tukeyGe_finset_of_embedding {I J : Type*} (e : I ↪ J) : TukeyGe (Finset J) (Finset I) :=
  tukeyGe_finset_of_injective e.injective

/-- A bijection $I \simeq J$ induces $\mathrm{Finset}\ I \equiv_T \mathrm{Finset}\ J$. -/
theorem tukeyEquiv_finset_of_equiv {I J : Type*} (e : I ≃ J) : TukeyEquiv (Finset I) (Finset J) :=
  tukeyEquiv_iff_tukeyGe.mpr
    ⟨tukeyGe_finset_of_injective e.symm.injective, tukeyGe_finset_of_injective e.injective⟩

/-- Cardinal monotonicity of finite-subset posets: `#I ≤ #J → TukeyGe (Finset J) (Finset I)`. -/
theorem tukeyGe_finset_of_cardinal_le.{u} {I J : Type u} (h : #I ≤ #J) :
    TukeyGe (Finset J) (Finset I) :=
  let ⟨e⟩ := (Cardinal.le_def I J).mp h; tukeyGe_finset_of_embedding e

/-- Cardinal invariance of finite-subset posets: `#I = #J → TukeyEquiv (Finset I) (Finset J)`. -/
theorem tukeyEquiv_finset_of_cardinal_eq.{u} {I J : Type u} (h : #I = #J) :
    TukeyEquiv (Finset I) (Finset J) :=
  let ⟨e⟩ := Cardinal.eq.mp h; tukeyEquiv_finset_of_equiv e

/-- If a nonempty upward-directed preorder $Q$ injects into $I$, $\mathrm{Finset}\ I \ge_T Q$. -/
theorem tukeyGe_finset_of_injective_of_isDirected {I Q : Type*} [Preorder Q] [Nonempty Q]
    [IsDirected Q (· ≤ ·)] {e : Q → I} (he : Function.Injective e) :
    TukeyGe (Finset I) Q :=
  (tukeyGe_finset_of_injective he).trans (tukeyGe_finset_self Q)

/-- Maximality of $[I]^{<\omega}$ among upward-directed preorders of cardinality at most $\#I$: for
any nonempty upward-directed preorder $Q$ with $\#Q \le \#I$, $\mathrm{Finset}\ I \ge_T Q$. -/
theorem tukeyGe_finset_of_isDirected_of_cardinal_le.{u} {I Q : Type u} [Preorder Q] [Nonempty Q]
    [IsDirected Q (· ≤ ·)] (h : #Q ≤ #I) :
    TukeyGe (Finset I) Q :=
  (tukeyGe_finset_of_cardinal_le h).trans (tukeyGe_finset_self Q)

/-- Forward implication of Isbell's criterion (for any preorder $P$): if
$P \ge_T \mathrm{Finset}\ I$, there exists $p : I \to P$ such that $\{i \in I \mid p(i) \le b\}$ is
finite for every $b \in P$. -/
theorem exists_finite_setOf_le_of_tukeyGe_finset {P I : Type*} [Preorder P]
    (h : TukeyGe P (Finset I)) :
    ∃ p : I → P, ∀ b : P, {i : I | p i ≤ b}.Finite := by
  rcases tukeyGe_iff_exists_isGaloisTukeyConnection.mp h with ⟨ψ, φ, hconn⟩
  rw [isGaloisTukeyConnection_iff] at hconn
  exact ⟨fun i ↦ ψ {i}, fun b ↦ (φ b).finite_toSet.subset
    fun i hi ↦ Finset.singleton_subset_iff.mp (hconn {i} b hi)⟩

/-- Converse of Isbell's criterion for nonempty upward-directed preorders: if $p : I \to P$ has
finite fibers $\{i \in I \mid p(i) \le b\}$ for all $b \in P$, then $P \ge_T \mathrm{Finset}\ I$. -/
theorem tukeyGe_finset_of_forall_finite_setOf_le {P I : Type*} [Preorder P] [Nonempty P]
    [IsDirected P (· ≤ ·)] {p : I → P} (hp : ∀ b : P, {i : I | p i ≤ b}.Finite) :
    TukeyGe P (Finset I) := by
  have : IsDirectedOrder P := ‹IsDirected P (· ≤ ·)›
  rw [tukeyGe_iff_exists_isGaloisTukeyConnection]
  choose ψ hψ using fun F : Finset I ↦ (F.finite_toSet.image p).bddAbove
  refine ⟨ψ, fun b ↦ (hp b).toFinset, ?_⟩
  rw [isGaloisTukeyConnection_iff]
  intro F b hle i hi
  rw [Set.Finite.mem_toFinset]
  exact (hψ F (Set.mem_image_of_mem p hi)).trans hle

/-- On an arbitrary preorder $P$ (without nonemptiness or directedness), existence of $p : I \to P$
with finite bounded-coordinate fibers is equivalent to unboundedness on all infinite subsets and to
unboundedness on all countably infinite subsets of $I$. -/
theorem exists_finite_setOf_le_tfae (P I : Type*) [Preorder P] :
    [∃ p : I → P, ∀ b : P, {i : I | p i ≤ b}.Finite,
      ∃ p : I → P, ∀ S : Set I, S.Infinite → ¬ ∃ b : P, ∀ i ∈ S, p i ≤ b,
      ∃ p : I → P, ∀ J : Set I, J.Countable → J.Infinite → ¬ ∃ b : P, ∀ i ∈ J, p i ≤ b].TFAE := by
  tfae_have 1 ↔ 2 := by
    refine exists_congr fun p ↦ ⟨fun hfin S hS ⟨b, hb⟩ ↦ hS ((hfin b).subset hb), fun hunb b ↦ ?_⟩
    by_contra hinf
    exact hunb {i : I | p i ≤ b} hinf ⟨b, fun _ hi ↦ hi⟩
  tfae_have 2 ↔ 3 := by
    refine exists_congr fun p ↦ ⟨fun h J _ hJ ↦ h J hJ, fun h S hS ⟨b, hb⟩ ↦ ?_⟩
    let e : ℕ ↪ S := hS.natEmbedding
    let J : Set I := Set.range fun n : ℕ ↦ (e n).val
    have hJ_inf : J.Infinite :=
      Set.infinite_range_of_injective fun _ _ hmn ↦ e.injective (Subtype.ext hmn)
    exact h J (Set.countable_range _) hJ_inf ⟨b, by rintro _ ⟨n, rfl⟩; exact hb _ (e n).property⟩
  tfae_finish

/-- Isbell's finite-fiber characterization of $P \ge_T \mathrm{Finset}\ I$ for a nonempty
upward-directed preorder $P$. -/
theorem tukeyGe_finset_iff_exists_finite_setOf_le {P I : Type*} [Preorder P] [Nonempty P]
    [IsDirected P (· ≤ ·)] :
    TukeyGe P (Finset I) ↔ ∃ p : I → P, ∀ b : P, {i : I | p i ≤ b}.Finite :=
  ⟨exists_finite_setOf_le_of_tukeyGe_finset,
    fun ⟨_, hp⟩ ↦ tukeyGe_finset_of_forall_finite_setOf_le hp⟩

/-- Isbell's unbounded-infinite-subfamily characterization of $P \ge_T \mathrm{Finset}\ I$ for a
nonempty upward-directed preorder $P$. -/
theorem tukeyGe_finset_iff_exists_infinite_unbounded {P I : Type*} [Preorder P] [Nonempty P]
    [IsDirected P (· ≤ ·)] :
    TukeyGe P (Finset I) ↔
      ∃ p : I → P, ∀ S : Set I, S.Infinite → ¬ ∃ b : P, ∀ i ∈ S, p i ≤ b :=
  tukeyGe_finset_iff_exists_finite_setOf_le.trans ((exists_finite_setOf_le_tfae P I).out 1 2)

/-- Countably-infinite-subfamily refinement of Isbell's criterion for a nonempty upward-directed
preorder $P$. -/
theorem tukeyGe_finset_iff_exists_countable_infinite_unbounded {P I : Type*} [Preorder P]
    [Nonempty P] [IsDirected P (· ≤ ·)] :
    TukeyGe P (Finset I) ↔
      ∃ p : I → P, ∀ J : Set I, J.Countable → J.Infinite → ¬ ∃ b : P, ∀ i ∈ J, p i ≤ b :=
  tukeyGe_finset_iff_exists_finite_setOf_le.trans ((exists_finite_setOf_le_tfae P I).out 1 3)

/-- Four-way `List.TFAE` formulation of Isbell's criterion for a nonempty upward-directed preorder
$P$ and index type $I$. -/
theorem tukeyGe_finset_tfae {P I : Type*} [Preorder P] [Nonempty P] [IsDirected P (· ≤ ·)] :
    [TukeyGe P (Finset I),
      ∃ p : I → P, ∀ b : P, {i : I | p i ≤ b}.Finite,
      ∃ p : I → P, ∀ S : Set I, S.Infinite → ¬ ∃ b : P, ∀ i ∈ S, p i ≤ b,
      ∃ p : I → P, ∀ J : Set I, J.Countable → J.Infinite → ¬ ∃ b : P, ∀ i ∈ J, p i ≤ b].TFAE := by
  tfae_have 1 ↔ 2 := tukeyGe_finset_iff_exists_finite_setOf_le
  tfae_have 1 ↔ 3 := tukeyGe_finset_iff_exists_infinite_unbounded
  tfae_have 1 ↔ 4 := tukeyGe_finset_iff_exists_countable_infinite_unbounded
  tfae_finish

end FinsetTukeyCriterion

end Order

section FilterIsbellCriterion

open Cardinal Order PaperLib.Order

/-- Filter specialization of Isbell's criterion for $(F, \supseteq)$: $(F, \supseteq) \ge_T
\mathrm{Finset}\ I$ iff there exists $A : I \to \mathcal{P}(\alpha)$ in $F$ whose infinite
subintersections all lie outside $F$. -/
theorem Filter.tukeyGe_revInclusionPoset_finset_iff {α I : Type*} {F : Filter α} :
    TukeyGe F.RevInclusionPoset (Finset I) ↔
      ∃ A : I → Set α, (∀ i, A i ∈ F) ∧ ∀ S : Set I, S.Infinite → (⋂ i ∈ S, A i) ∉ F := by
  rw [tukeyGe_finset_iff_exists_infinite_unbounded]
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨fun i ↦ (p i).elem.val, fun i ↦ (p i).elem.property, fun S hS hmem ↦ ?_⟩,
    fun ⟨A, hAF, hinf⟩ ↦ ⟨fun i ↦ RevInclusionPoset.ofMem (A i) (hAF i), fun S hS ⟨B, hB⟩ ↦ ?_⟩⟩
  · refine hp S hS ⟨RevInclusionPoset.ofMem (⋂ i ∈ S, (p i).elem.val) hmem, fun i hi ↦ ?_⟩
    rw [RevInclusionPoset.le_iff, RevInclusionPoset.elem_val_ofMem]
    exact Set.biInter_subset_of_mem hi
  · exact hinf S hS (Filter.mem_of_superset B.elem.property
      (Set.subset_iInter₂ fun i hi ↦ by simpa using hB i hi))

/-- Finite-fiber form of Isbell's criterion for $(F, \supseteq)$. -/
theorem Filter.tukeyGe_revInclusionPoset_finset_iff_finite {α I : Type*} {F : Filter α} :
    TukeyGe F.RevInclusionPoset (Finset I) ↔
      ∃ A : I → Set α, (∀ i, A i ∈ F) ∧ ∀ B ∈ F, {i : I | B ⊆ A i}.Finite := by
  rw [tukeyGe_finset_iff_exists_finite_setOf_le]
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨fun i ↦ (p i).elem.val, fun i ↦ (p i).elem.property,
      fun B hB ↦ by simpa using hp (RevInclusionPoset.ofMem B hB)⟩,
    fun ⟨A, hAF, hfin⟩ ↦ ⟨fun i ↦ RevInclusionPoset.ofMem (A i) (hAF i),
      fun B ↦ by simpa using hfin B.elem.val B.elem.property⟩⟩

/-- Countably-infinite-subfamily form of Isbell's criterion for $(F, \supseteq)$. -/
theorem Filter.tukeyGe_revInclusionPoset_finset_iff_countable {α I : Type*} {F : Filter α} :
    TukeyGe F.RevInclusionPoset (Finset I) ↔
      ∃ A : I → Set α, (∀ i, A i ∈ F) ∧
        ∀ J : Set I, J.Countable → J.Infinite → (⋂ i ∈ J, A i) ∉ F := by
  rw [tukeyGe_finset_iff_exists_countable_infinite_unbounded]
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨fun i ↦ (p i).elem.val, fun i ↦
      (p i).elem.property, fun J hJc hJi hmem ↦ ?_⟩,
    fun ⟨A, hAF, hinf⟩ ↦ ⟨fun i ↦ RevInclusionPoset.ofMem (A i) (hAF i),
      fun J hJc hJi ⟨B, hB⟩ ↦ ?_⟩⟩
  · refine hp J hJc hJi ⟨RevInclusionPoset.ofMem (⋂ i ∈ J, (p i).elem.val) hmem, fun i hi ↦ ?_⟩
    rw [RevInclusionPoset.le_iff, RevInclusionPoset.elem_val_ofMem]
    exact Set.biInter_subset_of_mem hi
  · exact hinf J hJc hJi (Filter.mem_of_superset B.elem.property
      (Set.subset_iInter₂ fun i hi ↦ by simpa using hB i hi))

/-- Sequentially-distinct form of Isbell's criterion for $(F, \supseteq)$ via injective sequences
$g : \mathbb{N} \to I$. -/
theorem Filter.tukeyGe_revInclusionPoset_finset_iff_injective_nat {α I : Type*} {F : Filter α} :
    TukeyGe F.RevInclusionPoset (Finset I) ↔
      ∃ A : I → Set α, (∀ i, A i ∈ F) ∧
        ∀ g : ℕ → I, Function.Injective g → (⋂ n : ℕ, A (g n)) ∉ F := by
  rw [Filter.tukeyGe_revInclusionPoset_finset_iff_countable]
  refine exists_congr fun A ↦ and_congr_right fun _ ↦ ⟨fun h g hg ↦ ?_, fun h J _ hJi ↦ ?_⟩
  · rw [← Set.biInter_range]
    exact h (Set.range g) (Set.countable_range g) (Set.infinite_range_of_injective hg)
  · let e : ℕ ↪ J := hJi.natEmbedding
    have hg : Function.Injective fun n ↦ (e n).val := fun _ _ hmn ↦ e.injective (Subtype.ext hmn)
    exact fun hmem ↦ h _ hg
      (Filter.mem_of_superset hmem (Set.subset_iInter fun n ↦ Set.biInter_subset_of_mem
          (e n).property))

/-- Filter specialization of Isbell's criterion for $(F, \supseteq^*)$: $(F, \supseteq^*) \ge_T
\mathrm{Finset}\ I$ iff there exists $A : I \to \mathcal{P}(\alpha)$ in $F$ such that no infinite
subfamily admits a pseudo-intersection in $F$. -/
theorem Filter.tukeyGe_modFiniteInclusionPoset_finset_iff {α I : Type*} {F : Filter α} :
    TukeyGe F.ModFiniteInclusionPoset (Finset I) ↔
      ∃ A : I → Set α, (∀ i, A i ∈ F) ∧
        ∀ S : Set I, S.Infinite → ¬ ∃ B ∈ F, ∀ i ∈ S, (B \ A i).Finite := by
  rw [tukeyGe_finset_iff_exists_infinite_unbounded]
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨fun i ↦ (p i).elem.val, fun i ↦ (p i).elem.property,
      fun S hS ⟨B, hBF, hB⟩ ↦
        hp S hS ⟨ModFiniteInclusionPoset.ofMem B hBF, fun i hi ↦ by simpa using hB i hi⟩⟩,
    fun ⟨A, hAF, hinf⟩ ↦ ⟨fun i ↦ ModFiniteInclusionPoset.ofMem (A i) (hAF i),
      fun S hS ⟨B, hB⟩ ↦
        hinf S hS ⟨B.elem.val, B.elem.property, fun i hi ↦ by simpa using hB i hi⟩⟩⟩

/-- Finite-fiber form of Isbell's criterion for $(F, \supseteq^*)$. -/
theorem Filter.tukeyGe_modFiniteInclusionPoset_finset_iff_finite {α I : Type*} {F : Filter α} :
    TukeyGe F.ModFiniteInclusionPoset (Finset I) ↔
      ∃ A : I → Set α, (∀ i, A i ∈ F) ∧ ∀ B ∈ F, {i : I | (B \ A i).Finite}.Finite := by
  rw [tukeyGe_finset_iff_exists_finite_setOf_le]
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨fun i ↦ (p i).elem.val, fun i ↦ (p i).elem.property,
      fun B hB ↦ by simpa using hp (ModFiniteInclusionPoset.ofMem B hB)⟩,
    fun ⟨A, hAF, hfin⟩ ↦ ⟨fun i ↦ ModFiniteInclusionPoset.ofMem (A i) (hAF i),
      fun B ↦ by simpa using hfin B.elem.val B.elem.property⟩⟩

/-- Countably-infinite-subfamily form of Isbell's criterion for $(F, \supseteq^*)$. -/
theorem Filter.tukeyGe_modFiniteInclusionPoset_finset_iff_countable {α I : Type*} {F : Filter α} :
    TukeyGe F.ModFiniteInclusionPoset (Finset I) ↔
      ∃ A : I → Set α, (∀ i, A i ∈ F) ∧
        ∀ J : Set I, J.Countable → J.Infinite → ¬ ∃ B ∈ F, ∀ i ∈ J, (B \ A i).Finite := by
  rw [tukeyGe_finset_iff_exists_countable_infinite_unbounded]
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨fun i ↦ (p i).elem.val, fun i ↦ (p i).elem.property,
      fun J hJc hJi ⟨B, hBF, hB⟩ ↦
        hp J hJc hJi ⟨ModFiniteInclusionPoset.ofMem B hBF, fun i hi ↦ by simpa using hB i hi⟩⟩,
    fun ⟨A, hAF, hinf⟩ ↦ ⟨fun i ↦ ModFiniteInclusionPoset.ofMem (A i) (hAF i),
      fun J hJc hJi ⟨B, hB⟩ ↦
        hinf J hJc hJi ⟨B.elem.val, B.elem.property, fun i hi ↦ by simpa using hB i hi⟩⟩⟩

/-- Sequentially-distinct form of Isbell's criterion for $(F, \supseteq^*)$ via injective sequences
$g : \mathbb{N} \to I$. -/
theorem Filter.tukeyGe_modFiniteInclusionPoset_finset_iff_injective_nat {α I : Type*}
    {F : Filter α} :
    TukeyGe F.ModFiniteInclusionPoset (Finset I) ↔
      ∃ A : I → Set α, (∀ i, A i ∈ F) ∧
        ∀ g : ℕ → I, Function.Injective g → ¬ ∃ B ∈ F, ∀ n : ℕ, (B \ A (g n)).Finite := by
  rw [Filter.tukeyGe_modFiniteInclusionPoset_finset_iff_countable]
  refine exists_congr fun A ↦ and_congr_right fun _ ↦ ⟨fun h g hg ⟨B, hBF, hB⟩ ↦ ?_,
    fun h J _ hJi ⟨B, hBF, hB⟩ ↦ ?_⟩
  · refine h (Set.range g) (Set.countable_range g) (Set.infinite_range_of_injective hg)
      ⟨B, hBF, ?_⟩
    rintro _ ⟨n, rfl⟩; exact hB n
  · let e : ℕ ↪ J := hJi.natEmbedding
    have hg : Function.Injective fun n ↦ (e n).val := fun _ _ hmn ↦ e.injective (Subtype.ext hmn)
    exact h _ hg ⟨B, hBF, fun n ↦ hB _ (e n).property⟩

/-- Cardinal-indexed form of Isbell's criterion for $(F, \supseteq)$ against
`Finset κ.ord.ToType`. -/
theorem Filter.tukeyGe_revInclusionPoset_finset_ord_iff.{u} {α : Type*} {F : Filter α}
    (κ : Cardinal.{u}) :
    TukeyGe F.RevInclusionPoset (Finset κ.ord.ToType) ↔
      ∃ (I : Type u) (A : I → Set α),
        #I = κ ∧ (∀ i, A i ∈ F) ∧ ∀ S : Set I, S.Infinite → (⋂ i ∈ S, A i) ∉ F := by
  refine ⟨fun h ↦ let ⟨A, hAF, hinf⟩ := Filter.tukeyGe_revInclusionPoset_finset_iff.mp h
      ⟨κ.ord.ToType, A, Cardinal.mk_ord_toType κ, hAF, hinf⟩,
    fun ⟨I, A, hI, hAF, hinf⟩ ↦ ?_⟩
  have hcard : #κ.ord.ToType ≤ #I := by rw [Cardinal.mk_ord_toType, hI]
  exact (Filter.tukeyGe_revInclusionPoset_finset_iff.mpr ⟨A, hAF, hinf⟩).trans
    (tukeyGe_finset_of_cardinal_le hcard)

/-- Cardinal-indexed form of Isbell's criterion for $(F, \supseteq^*)$ against
`Finset κ.ord.ToType`. -/
theorem Filter.tukeyGe_modFiniteInclusionPoset_finset_ord_iff.{u} {α : Type*} {F : Filter α}
    (κ : Cardinal.{u}) :
    TukeyGe F.ModFiniteInclusionPoset (Finset κ.ord.ToType) ↔
      ∃ (I : Type u) (A : I → Set α),
        #I = κ ∧ (∀ i, A i ∈ F) ∧
          ∀ S : Set I, S.Infinite → ¬ ∃ B ∈ F, ∀ i ∈ S, (B \ A i).Finite := by
  refine ⟨fun h ↦ let ⟨A, hAF, hinf⟩ := Filter.tukeyGe_modFiniteInclusionPoset_finset_iff.mp h
      ⟨κ.ord.ToType, A, Cardinal.mk_ord_toType κ, hAF, hinf⟩,
    fun ⟨I, A, hI, hAF, hinf⟩ ↦ ?_⟩
  have hcard : #κ.ord.ToType ≤ #I := by rw [Cardinal.mk_ord_toType, hI]
  exact (Filter.tukeyGe_modFiniteInclusionPoset_finset_iff.mpr ⟨A, hAF, hinf⟩).trans
    (tukeyGe_finset_of_cardinal_le hcard)

/-- Tukey dominance of $(F, \supseteq^*)$ over `Finset I` implies Tukey dominance of
$(F, \supseteq)$ over `Finset I`. -/
theorem Filter.tukeyGe_revInclusionPoset_finset_of_modFinite {α I : Type*} {F : Filter α}
    (h : TukeyGe F.ModFiniteInclusionPoset (Finset I)) :
    TukeyGe F.RevInclusionPoset (Finset I) :=
  (Filter.tukeyGe_revInclusionPoset_modFiniteInclusionPoset F).trans h

end FilterIsbellCriterion

section TukeyTopFiltersAndUltrafilters

open Cardinal Order PaperLib.Order

/-- For every filter $F$ on $\alpha$, `Finset (Set α)` Tukey dominates $(F, \supseteq)$. -/
theorem Filter.tukeyGe_finset_set_revInclusionPoset {α : Type*} (F : Filter α) :
    TukeyGe (Finset (Set α)) F.RevInclusionPoset :=
  tukeyGe_finset_of_injective_of_isDirected (e := fun A : F.RevInclusionPoset ↦ A.elem.val)
    fun _ _ h ↦ RevInclusionPoset.ext h

/-- For every filter $F$ on $\alpha$, `Finset (Set α)` Tukey dominates $(F, \supseteq^*)$. -/
theorem Filter.tukeyGe_finset_set_modFiniteInclusionPoset {α : Type*} (F : Filter α) :
    TukeyGe (Finset (Set α)) F.ModFiniteInclusionPoset :=
  tukeyGe_finset_of_injective_of_isDirected (e := fun A : F.ModFiniteInclusionPoset ↦ A.elem.val)
    fun _ _ h ↦ ModFiniteInclusionPoset.ext h

/-- A filter $F$ on $\alpha$ is *Tukey-top* if $(F, \supseteq)$ is Tukey equivalent to
`Finset (Set α)` ($[\mathcal{P}(\alpha)]^{<\omega}$). -/
def Filter.IsTukeyTop {α : Type*} (F : Filter α) : Prop :=
  TukeyEquiv F.RevInclusionPoset (Finset (Set α))

/-- Definitional unfolding of `Filter.IsTukeyTop`. -/
lemma Filter.isTukeyTop_def {α : Type*} (F : Filter α) :
    F.IsTukeyTop = TukeyEquiv F.RevInclusionPoset (Finset (Set α)) := rfl

/-- Logical equivalence unfolding `Filter.IsTukeyTop`. -/
@[simp, grind =]
lemma Filter.isTukeyTop_iff {α : Type*} {F : Filter α} :
    F.IsTukeyTop ↔ TukeyEquiv F.RevInclusionPoset (Finset (Set α)) := Iff.rfl

/-- `F.IsTukeyTop` holds iff $(F, \supseteq) \ge_T \mathrm{Finset}\ (\mathrm{Set}\ \alpha)$. -/
theorem Filter.isTukeyTop_iff_tukeyGe_finset_set {α : Type*} {F : Filter α} :
    F.IsTukeyTop ↔ TukeyGe F.RevInclusionPoset (Finset (Set α)) := by
  rw [Filter.isTukeyTop_iff, tukeyEquiv_iff_tukeyGe]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Filter.tukeyGe_finset_set_revInclusionPoset F⟩⟩

/-- An ultrafilter $U$ on $\alpha$ is *Tukey-top* if $(U, \supseteq) \ge_T (V, \supseteq)$ for
every ultrafilter $V$ on $\alpha$. -/
def Ultrafilter.IsTukeyTop {α : Type*} (U : Ultrafilter α) : Prop :=
  ∀ V : Ultrafilter α, TukeyGe (U : Filter α).RevInclusionPoset (V : Filter α).RevInclusionPoset

/-- Definitional unfolding of `Ultrafilter.IsTukeyTop`. -/
lemma Ultrafilter.isTukeyTop_def {α : Type*} (U : Ultrafilter α) :
    U.IsTukeyTop = ∀ V : Ultrafilter α,
      TukeyGe (U : Filter α).RevInclusionPoset (V : Filter α).RevInclusionPoset := rfl

/-- Logical equivalence unfolding `Ultrafilter.IsTukeyTop`. -/
@[simp, grind =]
lemma Ultrafilter.isTukeyTop_iff {α : Type*} {U : Ultrafilter α} :
    U.IsTukeyTop ↔ ∀ V : Ultrafilter α,
      TukeyGe (U : Filter α).RevInclusionPoset (V : Filter α).RevInclusionPoset := Iff.rfl

/-- Every proper filter $F \le \mathrm{Filter.isbellFilter}\ E$ over $E : I \to \mathcal{P}(\alpha)$
satisfies $(F, \supseteq) \ge_T \mathrm{Finset}\ I$. -/
theorem Filter.tukeyGe_revInclusionPoset_finset_of_le_isbellFilter {α I : Type*}
    {E : I → Set α} {F : Filter α} [F.NeBot] (hF : F ≤ Filter.isbellFilter E) :
    TukeyGe F.RevInclusionPoset (Finset I) := by
  rw [Filter.tukeyGe_revInclusionPoset_finset_iff]
  exact ⟨E, fun i ↦ hF (Filter.mem_isbellFilter_self E i),
    fun S hS ↦ Filter.notMem_of_le_isbellFilter_biInter hF hS⟩

/-- **Isbell's Lemma on Isbell Filters**: for any set family $E : \mathcal{P}(\alpha) \to
\mathcal{P}(\alpha)$, every ultrafilter $U$ refining `Filter.isbellFilter E` is Tukey-top. -/
theorem Ultrafilter.isTukeyTop_of_le_isbellFilter {α : Type*} {E : Set α → Set α}
    {U : Ultrafilter α} (hU : (U : Filter α) ≤ Filter.isbellFilter E) :
    U.IsTukeyTop :=
  fun V ↦ (Filter.tukeyGe_revInclusionPoset_finset_of_le_isbellFilter hU).trans
    (Filter.tukeyGe_finset_set_revInclusionPoset (V : Filter α))

/-- **Isbell's $\mathrm{ZFC}$ Existence Theorem for Tukey-Top Ultrafilters**: on every infinite
type $\alpha$, there exists a free ultrafilter $U$ refining `Filter.cofinite` such that both $U$
and $(U : \mathrm{Filter}\ \alpha)$ are Tukey-top. -/
theorem Ultrafilter.exists_isTukeyTop_and_le_cofinite (α : Type*) [Infinite α] :
    ∃ U : Ultrafilter α,
      (U : Filter α) ≤ Filter.cofinite ∧ (U : Filter α).IsTukeyTop ∧ U.IsTukeyTop := by
  rcases Filter.exists_ultrafilter_le_isbellFilter_and_cofinite
      (Filter.isIndependentSetFamily_hausdorffSetFamily α) with ⟨U, hU_isb, hU_cof⟩
  have hge : TukeyGe (U : Filter α).RevInclusionPoset (Finset (Set α)) :=
    Filter.tukeyGe_revInclusionPoset_finset_of_le_isbellFilter hU_isb
  exact ⟨U, hU_cof, Filter.isTukeyTop_iff_tukeyGe_finset_set.mpr hge,
    Ultrafilter.isTukeyTop_of_le_isbellFilter hU_isb⟩

/-- On any infinite type $\alpha$, `U.IsTukeyTop` holds iff `(U : Filter α).IsTukeyTop` holds. -/
theorem Ultrafilter.isTukeyTop_iff_filter_isTukeyTop {α : Type*} [Infinite α] {U : Ultrafilter α} :
    U.IsTukeyTop ↔ (U : Filter α).IsTukeyTop := by
  rw [Filter.isTukeyTop_iff_tukeyGe_finset_set]
  refine ⟨fun htop ↦ ?_, fun hge V ↦
    hge.trans (Filter.tukeyGe_finset_set_revInclusionPoset (V : Filter α))⟩
  rcases Ultrafilter.exists_isTukeyTop_and_le_cofinite α with ⟨W, _, hW_filt, _⟩
  exact (htop W).trans (Filter.isTukeyTop_iff_tukeyGe_finset_set.mp hW_filt)

/-- **Isbell's Characterization Theorem** ($5$-way `List.TFAE` in universe `u`) for ultrafilters on
an infinite type $\alpha : \mathrm{Type}\ u$. -/
theorem Ultrafilter.isTukeyTop_tfae.{u} {α : Type u} [Infinite α] (U : Ultrafilter α) :
    [U.IsTukeyTop,
      TukeyEquiv (U : Filter α).RevInclusionPoset (Finset (Set α)),
      TukeyGe (U : Filter α).RevInclusionPoset (Finset (Set α)),
      ∀ (D : Type u) [Preorder D] [Nonempty D] [IsDirected D (· ≤ ·)],
        #D ≤ #(Set α) → TukeyGe (U : Filter α).RevInclusionPoset D,
      ∃ (I : Type u) (A : I → Set α), #I = #(Set α) ∧ (∀ i, A i ∈ U) ∧
        ∀ J : Set I, J.Countable → J.Infinite → (⋂ i ∈ J, A i) ∉ U].TFAE := by
  tfae_have 1 ↔ 2 := Ultrafilter.isTukeyTop_iff_filter_isTukeyTop
  tfae_have 2 ↔ 3 := Filter.isTukeyTop_iff_tukeyGe_finset_set
  tfae_have 3 → 4 := fun hge D _ _ _ hD ↦
    hge.trans (tukeyGe_finset_of_isDirected_of_cardinal_le hD)
  tfae_have 4 → 3 := fun hall ↦
    hall (Finset (Set α)) (le_of_eq (Cardinal.mk_finset_of_infinite (Set α)))
  tfae_have 3 → 5 := fun hge ↦
    let ⟨A, hAU, hinf⟩ := Filter.tukeyGe_revInclusionPoset_finset_iff_countable.mp hge
    ⟨Set α, A, rfl, hAU, hinf⟩
  tfae_have 5 → 3 := fun ⟨I, A, hI, hAU, hinf⟩ ↦
    (Filter.tukeyGe_revInclusionPoset_finset_iff_countable.mpr ⟨A, hAU, hinf⟩).trans
      (tukeyGe_finset_of_cardinal_le (le_of_eq hI.symm))
  tfae_finish

/-- **Isbell's Characterization Theorem on $\mathbb{N}$** ($5$-way `List.TFAE` over `ℕ` and `𝔠`). -/
theorem Ultrafilter.isTukeyTop_nat_tfae (U : Ultrafilter ℕ) :
    [U.IsTukeyTop,
      TukeyEquiv (U : Filter ℕ).RevInclusionPoset (Finset (Set ℕ)),
      TukeyGe (U : Filter ℕ).RevInclusionPoset (Finset (Set ℕ)),
      ∀ (D : Type) [Preorder D] [Nonempty D] [IsDirected D (· ≤ ·)],
        #D ≤ 𝔠 → TukeyGe (U : Filter ℕ).RevInclusionPoset D,
      ∃ (I : Type) (A : I → Set ℕ), #I = 𝔠 ∧ (∀ i, A i ∈ U) ∧
        ∀ J : Set I, J.Countable → J.Infinite → (⋂ i ∈ J, A i) ∉ U].TFAE := by
  have hcard : #(Set ℕ) = 𝔠 := by simp
  simpa only [hcard] using Ultrafilter.isTukeyTop_tfae U

/-- $3$-way `List.TFAE` specialization of Isbell's characterization on $\mathbb{N}$. -/
theorem Ultrafilter.isTukeyTop_nat_three_tfae (U : Ultrafilter ℕ) :
    [U.IsTukeyTop,
      TukeyGe (U : Filter ℕ).RevInclusionPoset (Finset (Set ℕ)),
      ∃ (I : Type) (A : I → Set ℕ), #I = 𝔠 ∧ (∀ i, A i ∈ U) ∧
        ∀ J : Set I, J.Countable → J.Infinite → (⋂ i ∈ J, A i) ∉ U].TFAE := by
  have h5 := Ultrafilter.isTukeyTop_nat_tfae U
  tfae_have 1 ↔ 2 := h5.out 1 3
  tfae_have 2 ↔ 3 := h5.out 3 5
  tfae_finish

/-- No principal ultrafilter `pure a` on an infinite type $\alpha$ is Tukey-top. -/
theorem Ultrafilter.not_isTukeyTop_pure {α : Type*} [Infinite α] (a : α) :
    ¬ (pure a : Ultrafilter α).IsTukeyTop := by
  rw [Ultrafilter.isTukeyTop_iff_filter_isTukeyTop, Filter.isTukeyTop_iff_tukeyGe_finset_set,
    Filter.tukeyGe_revInclusionPoset_finset_iff]
  rintro ⟨A, hA, hinf⟩
  have hmem : (⋂ X ∈ (Set.univ : Set (Set α)), A X) ∈ (pure a : Filter α) :=
    Filter.mem_pure.mpr (Set.mem_iInter₂.mpr fun X _ ↦ Filter.mem_pure.mp (hA X))
  exact hinf Set.univ Set.infinite_univ hmem

/-- Bijective pushforward downward invariance of `Filter.IsTukeyTop`. -/
theorem Filter.IsTukeyTop.of_map_eq_of_equiv {α β : Type*} (e : β ≃ α) {G : Filter β}
    {F : Filter α} (hmap : Filter.map e G = F) (hF : F.IsTukeyTop) :
    G.IsTukeyTop := by
  rw [Filter.isTukeyTop_iff_tukeyGe_finset_set] at hF ⊢
  exact (Filter.tukeyGe_revInclusionPoset_of_map_eq hmap).trans
    (hF.trans (tukeyGe_finset_of_injective (Set.preimage_injective.mpr e.symm.surjective)))

/-- Bijective pushforward invariance of `Ultrafilter.IsTukeyTop` on infinite carriers. -/
theorem Ultrafilter.IsTukeyTop.of_map_eq_of_equiv {α β : Type*} [Infinite α]
    (e : β ≃ α) {V : Ultrafilter β} {U : Ultrafilter α}
    (hmap : Ultrafilter.map e V = U) (hU : U.IsTukeyTop) :
    V.IsTukeyTop := by
  have : Infinite β := e.infinite_iff.mpr ‹Infinite α›
  rw [Ultrafilter.isTukeyTop_iff_filter_isTukeyTop] at hU ⊢
  exact hU.of_map_eq_of_equiv e (congrArg Ultrafilter.toFilter hmap)

/-- Positive non-vacuity witness: `Ultrafilter.IsTukeyTop` holds on `ℕ`. -/
theorem Ultrafilter.exists_isTukeyTop_nontrivial :
    ∃ α : Type, Nontrivial α ∧ ∃ U : Ultrafilter α, U.IsTukeyTop := by
  rcases Ultrafilter.exists_isTukeyTop_and_le_cofinite ℕ with ⟨U, _, _, hU⟩
  exact ⟨ℕ, inferInstance, U, hU⟩

/-- Negative non-tautology witness: `Ultrafilter.IsTukeyTop` fails for `pure 0` on `ℕ`. -/
theorem Ultrafilter.exists_not_isTukeyTop_nontrivial :
    ∃ α : Type, Nontrivial α ∧ ∃ U : Ultrafilter α, ¬ U.IsTukeyTop :=
  ⟨ℕ, inferInstance, pure 0, Ultrafilter.not_isTukeyTop_pure 0⟩

/-- Positive non-vacuity witness: `Filter.IsTukeyTop` holds on `ℕ`. -/
theorem Filter.exists_isTukeyTop_nontrivial :
    ∃ α : Type, Nontrivial α ∧ ∃ F : Filter α, F.IsTukeyTop := by
  rcases Ultrafilter.exists_isTukeyTop_and_le_cofinite ℕ with ⟨U, _, hF, _⟩
  exact ⟨ℕ, inferInstance, (U : Filter ℕ), hF⟩

/-- Negative non-tautology witness: `Filter.IsTukeyTop` fails for `(⊤ : Filter ℕ)`. -/
theorem Filter.exists_not_isTukeyTop_nontrivial :
    ∃ α : Type, Nontrivial α ∧ ∃ F : Filter α, ¬ F.IsTukeyTop := by
  refine ⟨ℕ, inferInstance, ⊤, ?_⟩
  rw [Filter.isTukeyTop_iff_tukeyGe_finset_set, Filter.tukeyGe_revInclusionPoset_finset_iff]
  rintro ⟨A, hA, hinf⟩
  have hEq : ∀ X : Set ℕ, A X = Set.univ := fun X ↦ Filter.mem_top.mp (hA X)
  have hInter : (⋂ X ∈ (Set.univ : Set (Set ℕ)), A X) = Set.univ := by ext n; simp [hEq]
  exact hinf Set.univ Set.infinite_univ (hInter ▸ Filter.univ_mem)

end TukeyTopFiltersAndUltrafilters
