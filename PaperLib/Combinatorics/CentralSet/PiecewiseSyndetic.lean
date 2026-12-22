module

public import PaperLib.Algebra.Group.Pointwise.Set.SyndeticThickSet
public import PaperLib.Combinatorics.Ramsey.RationalPartition
public import PaperLib.Combinatorics.Ramsey.Syndetic
public import Mathlib.Data.PNat.Basic

/-!
# Piecewise Syndetic Subsets in Semigroups, Minimal Left Ideals, and Progression Abundance

This module formalizes piecewise syndetic subsets in arbitrary semigroups and groups (together with
their `@[to_additive]` additive counterparts), proves the semigroup intersection characterization
`A = Y ∩ T` (syndetic intersected with thick) and group left-translation invariance, establishes
exact equivalences on `ℕ` with `PaperLib.Combinatorics.Ramsey.Syndetic` and on `ℕ+` via `PNat.val`,
develops the Hindman--Strauss minimal-left-ideal and closure characterizations in `Ultrafilter α`,
proves the Furstenberg--Glasner progression abundance theorem in additive commutative monoids and
`ℤ`, and supplies nontrivial positive and negative witnesses on `ℕ+`, `ℕ`, and `ℤ`.

## Main definitions

- `Set.IsPiecewiseSyndeticSet`, `Set.IsAddPiecewiseSyndeticSet`: piecewise syndetic subsets in
  semigroups and additive semigroups.
- `Ultrafilter.minimalAddUnion`: the union `K(β α)` of all minimal closed left ideals of
  `Ultrafilter α` under `Ultrafilter.ultraAdd`.

## Main results

- `Set.isPiecewiseSyndeticSet_def`, `Set.isAddPiecewiseSyndeticSet_def`,
  `Set.isPiecewiseSyndeticSet_iff`, `Set.isAddPiecewiseSyndeticSet_iff`,
  `Set.IsPiecewiseSyndeticSet.mono`, `Set.IsAddPiecewiseSyndeticSet.mono`,
  `Set.isPiecewiseSyndeticSet_univ`, `Set.isAddPiecewiseSyndeticSet_univ`,
  `Set.not_isPiecewiseSyndeticSet_empty`, `Set.not_isAddPiecewiseSyndeticSet_empty`,
  `Set.IsSyndeticSet.isPiecewiseSyndeticSet`, `Set.IsAddSyndeticSet.isAddPiecewiseSyndeticSet`,
  `Set.IsThickSet.isPiecewiseSyndeticSet`, `Set.IsAddThickSet.isAddPiecewiseSyndeticSet`,
  `Set.IsSyndeticSet.inter_isThickSet`, `Set.IsAddSyndeticSet.inter_isAddThickSet`,
  `Set.isPiecewiseSyndeticSet_iff_exists_isSyndeticSet_inter_isThickSet`,
  `Set.isAddPiecewiseSyndeticSet_iff_exists_isAddSyndeticSet_inter_isAddThickSet`: upward closure,
  boundary cases, inclusions from syndetic/thick sets, and the syndetic-intersection-thick
  equivalence in arbitrary semigroups.
- `Set.IsPiecewiseSyndeticSet.preimage_mul_left`,
  `Set.IsAddPiecewiseSyndeticSet.preimage_add_left`,
  `Set.isPiecewiseSyndeticSet_leftPreimageSet_iff`,
  `Set.isAddPiecewiseSyndeticSet_leftAddPreimageSet_iff`: left-translation invariance in groups.
- `Set.isAddSyndeticSet_nat_iff_isSyndetic`, `Set.isAddThickSet_nat_iff_isThick`,
  `Set.isAddPiecewiseSyndeticSet_nat_iff_isPiecewiseSyndetic`,
  `Set.isAddThickSet_preimage_pnatVal_iff`, `Set.isAddSyndeticSet_preimage_pnatVal_iff`,
  `Set.isAddPiecewiseSyndeticSet_preimage_pnatVal_iff`, `Set.isAddThickSet_pnat_iff`,
  `Set.isAddSyndeticSet_pnat_iff`, `Set.isAddPiecewiseSyndeticSet_pnat_iff`: exact equivalences on
  `ℕ` and `ℕ+`.
- `Ultrafilter.minimalAddUnion_def`, `Ultrafilter.mem_minimalAddUnion_iff`,
  `Ultrafilter.minimalAddUnion_nonempty`, `Ultrafilter.ultraAdd_mem_minimalAddUnion_left`,
  `Ultrafilter.ultraAdd_mem_minimalAddUnion_right`, `Ultrafilter.closure_minimalAddUnion_nonempty`,
  `Ultrafilter.ultraAdd_mem_closure_minimalAddUnion_left`,
  `Ultrafilter.ultraAdd_mem_closure_minimalAddUnion_right`,
  `Set.isAddPiecewiseSyndeticSet_iff_exists_minimal_closedLeftIdeal`,
  `Set.isAddPiecewiseSyndeticSet_iff_closure_minimalAddUnion`: two-sided `Ultrafilter.ultraAdd`
  invariance of `K(β α)` and its closure, and the Hindman--Strauss minimal-left-ideal
  characterizations of additive piecewise syndeticity.
- `Set.IsAddPiecewiseSyndeticSet.arithProgProd`, `Int.isAddPiecewiseSyndeticSet_arithProg`,
  `Int.isAddPiecewiseSyndeticSet_arithProg_subset`: the Furstenberg--Glasner progression abundance
  theorem in commutative additive monoids and specializations to `ℤ`.
- `Set.isAddThickSet_twoPowIntervalUnion_pnat`, `Set.isAddSyndeticSet_even_pnat`,
  `Set.isAddSyndeticSet_odd_pnat`,
  `Set.isAddPiecewiseSyndeticSet_even_inter_twoPowIntervalUnion_pnat`,
  `Set.not_isAddThickSet_singleton_pnat`, `Set.not_isAddSyndeticSet_singleton_pnat`,
  `Set.not_isAddPiecewiseSyndeticSet_singleton_pnat`, their `ℕ` counterparts, and
  `Int.isAddSyndeticSet_even`, `Int.isAddPiecewiseSyndeticSet_even`, `Int.not_isAddThickSet_even`,
  `Int.isAddPiecewiseSyndeticSet_arithProg_even`,
  `Int.exists_proper_isAddPiecewiseSyndeticSet_not_isAddThickSet`,
  `Int.not_isAddPiecewiseSyndeticSet_singleton_zero`: concrete nontrivial positive and negative
  witnesses on `ℕ+`, `ℕ`, and `ℤ`.

## References

- T. C. Brown, *An interesting combinatorial method in the theory of locally finite semigroups*,
  Pacific J. Math. 36 (1971), 285--289, DOI `10.2140/pjm.1971.36.285`.
- H. Furstenberg, *Recurrence in Ergodic Theory and Combinatorial Number Theory*, Princeton
  University Press, 1981, DOI `10.1515/9781400855162`.
- V. Bergelson and N. Hindman, *Nonmetrizable topological dynamics and Ramsey theory*, Trans. Amer.
  Math. Soc. 320 (1990), 293--320, DOI `10.1090/s0002-9947-1990-0982232-5`.
- H. Furstenberg and E. Glasner, *Subset dynamics and van der Waerden's theorem*, Contemp. Math.
  215 (1998).
- M. Beiglböck, V. Bergelson, N. Hindman, and D. Strauss, *Multiplicative structures in additively
  large sets*, J. Combin. Theory Ser. A 113 (2006), 1219--1242,
  DOI `10.1016/j.jcta.2005.11.003`.
- N. Hindman and D. Strauss, *Algebra in the Stone--Čech Compactification*, De Gruyter, 2011,
  DOI `10.1515/9783110258356`.
* Sayan Goswami, *An infinitary Zero sum theorem*, arXiv:2202.01070 (2022) (source licensed
  under CC BY 4.0).
-/

public section

namespace Set

/-! ### 1. Piecewise syndetic subsets in semigroups and groups -/

section Semigroup

variable {S : Type*} [Semigroup S]

/-- A subset $A \subseteq S$ of a semigroup $S$ is piecewise syndetic if there exists a nonempty
finite subset $G \subseteq S$ such that $\bigcup_{t \in G} t^{-1} A$ is thick. -/
@[to_additive IsAddPiecewiseSyndeticSet
  /-- A subset $A \subseteq S$ of an additive semigroup $S$ is additively piecewise syndetic if
  there exists a nonempty finite subset $G \subseteq S$ such that $\bigcup_{t \in G} (-t + A)$
  is additively thick. -/]
def IsPiecewiseSyndeticSet (A : Set S) : Prop :=
  ∃ G : Finset S, G.Nonempty ∧ IsThickSet (⋃ t ∈ G, leftPreimageSet t A)

/-- Definitional unfolding of `Set.IsPiecewiseSyndeticSet`. -/
@[to_additive isAddPiecewiseSyndeticSet_def
  /-- Definitional unfolding of `Set.IsAddPiecewiseSyndeticSet`. -/]
lemma isPiecewiseSyndeticSet_def (A : Set S) :
    IsPiecewiseSyndeticSet A =
      (∃ G : Finset S, G.Nonempty ∧ IsThickSet (⋃ t ∈ G, leftPreimageSet t A)) := by rfl

/-- A subset $A \subseteq S$ of a semigroup $S$ satisfies `Set.IsPiecewiseSyndeticSet` if and only
if there exists a nonempty finite subset $G \subseteq S$ such that $\bigcup_{t \in G} t^{-1} A$ is
thick. -/
@[to_additive (attr := grind =) isAddPiecewiseSyndeticSet_iff
  /-- A subset $A \subseteq S$ of an additive semigroup $S$ satisfies
  `Set.IsAddPiecewiseSyndeticSet` if and only if there exists a nonempty finite subset
  $G \subseteq S$ such that $\bigcup_{t \in G} (-t + A)$ is additively thick. -/]
lemma isPiecewiseSyndeticSet_iff {A : Set S} :
    IsPiecewiseSyndeticSet A ↔
      ∃ G : Finset S, G.Nonempty ∧ IsThickSet (⋃ t ∈ G, leftPreimageSet t A) := Iff.rfl

/-- Any superset of a piecewise syndetic subset in $S$ is piecewise syndetic. -/
@[to_additive
  /-- Any superset of an additively piecewise syndetic subset in $S$ is additively piecewise
  syndetic. -/]
theorem IsPiecewiseSyndeticSet.mono {A B : Set S} (hA : IsPiecewiseSyndeticSet A) (hAB : A ⊆ B) :
    IsPiecewiseSyndeticSet B := by
  rw [isPiecewiseSyndeticSet_iff] at hA ⊢
  obtain ⟨G, hG, hT⟩ := hA
  refine ⟨G, hG, hT.mono fun s hs ↦ ?_⟩
  rw [Set.mem_iUnion₂] at hs ⊢
  obtain ⟨t, htG, hts⟩ := hs
  rw [mem_leftPreimageSet_iff] at hts
  exact ⟨t, htG, mem_leftPreimageSet_iff.mpr (hAB hts)⟩

/-- The intersection of a syndetic subset and a thick subset in $S$ is piecewise syndetic. -/
@[to_additive IsAddSyndeticSet.inter_isAddThickSet
  /-- The intersection of an additively syndetic subset and an additively thick subset in $S$ is
  additively piecewise syndetic. -/]
theorem IsSyndeticSet.inter_isThickSet {Y T : Set S}
    (hY : IsSyndeticSet Y) (hT : IsThickSet T) : IsPiecewiseSyndeticSet (Y ∩ T) := by
  classical
  rw [isSyndeticSet_iff] at hY
  obtain ⟨G, hG⟩ := hY
  obtain ⟨s₀, _⟩ := hT ∅
  obtain ⟨t₀, ht₀G, _⟩ := hG s₀
  refine isPiecewiseSyndeticSet_iff.mpr ⟨G, ⟨t₀, ht₀G⟩, ?_⟩
  rw [isThickSet_iff]
  intro F
  let K : Finset S := G.biUnion fun t ↦ F.image fun u ↦ t * u
  obtain ⟨s, hs⟩ := hT K
  refine ⟨s, fun u huF ↦ ?_⟩
  obtain ⟨t, htG, htuY⟩ := hG (u * s)
  have htuK : t * u ∈ K :=
    Finset.mem_biUnion.mpr ⟨t, htG, Finset.mem_image.mpr ⟨u, huF, rfl⟩⟩
  have htuT : t * (u * s) ∈ T := by
    rw [← mul_assoc]
    exact hs (t * u) htuK
  exact Set.mem_iUnion₂.mpr ⟨t, htG, mem_leftPreimageSet_iff.mpr ⟨htuY, htuT⟩⟩

/-- A subset $A \subseteq S$ of a semigroup $S$ is piecewise syndetic if and only if $A = Y \cap T$
for some syndetic subset $Y \subseteq S$ and thick subset $T \subseteq S$. -/
@[to_additive isAddPiecewiseSyndeticSet_iff_exists_isAddSyndeticSet_inter_isAddThickSet
  /-- A subset $A \subseteq S$ of an additive semigroup $S$ is additively piecewise syndetic if and
  only if $A = Y \cap T$ for some additively syndetic subset $Y \subseteq S$ and additively thick
  subset $T \subseteq S$. -/]
theorem isPiecewiseSyndeticSet_iff_exists_isSyndeticSet_inter_isThickSet {A : Set S} :
    IsPiecewiseSyndeticSet A ↔ ∃ Y T : Set S, IsSyndeticSet Y ∧ IsThickSet T ∧ A = Y ∩ T := by
  classical
  refine ⟨fun hA ↦ ?_, fun ⟨Y, T, hY, hT, hEq⟩ ↦ hEq ▸ hY.inter_isThickSet hT⟩
  rw [isPiecewiseSyndeticSet_iff] at hA
  obtain ⟨G, hGne, hT₀⟩ := hA
  let T₀ : Set S := ⋃ t ∈ G, leftPreimageSet t A
  let T : Set S := A ∪ T₀
  let Y : Set S := A ∪ Tᶜ
  let H : Finset S := G ∪ G.biUnion fun g₁ ↦ G.image fun g₀ ↦ g₁ * g₀
  have hT_thick : IsThickSet T := hT₀.mono Set.subset_union_right
  have hY_syn : IsSyndeticSet Y := by
    rw [isSyndeticSet_iff]
    refine ⟨H, fun s ↦ ?_⟩
    obtain ⟨g₀, hg₀G⟩ := hGne
    by_cases hsT : g₀ * s ∈ T
    · rcases hsT with hsA | hsT₀
      · exact ⟨g₀, Finset.mem_union_left _ hg₀G, Or.inl hsA⟩
      · rw [Set.mem_iUnion₂] at hsT₀
        obtain ⟨g₁, hg₁G, hg₁A⟩ := hsT₀
        rw [mem_leftPreimageSet_iff] at hg₁A
        have hmemH : g₁ * g₀ ∈ H := Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨g₁, hg₁G, Finset.mem_image.mpr ⟨g₀, hg₀G, rfl⟩⟩)
        refine ⟨g₁ * g₀, hmemH, Or.inl ?_⟩
        rwa [mul_assoc]
    · exact ⟨g₀, Finset.mem_union_left _ hg₀G, Or.inr hsT⟩
  refine ⟨Y, T, hY_syn, hT_thick, ?_⟩
  ext x
  constructor
  · intro hx
    exact ⟨Or.inl hx, Or.inl hx⟩
  · rintro ⟨hxA | hxTc, hxT⟩
    · exact hxA
    · exact False.elim (hxTc hxT)

/-- In any semigroup $S$, every thick subset is piecewise syndetic. -/
@[to_additive IsAddThickSet.isAddPiecewiseSyndeticSet
  /-- In any additive semigroup $S$, every additively thick subset is additively piecewise
  syndetic. -/]
theorem IsThickSet.isPiecewiseSyndeticSet {T : Set S} (hT : IsThickSet T) :
    IsPiecewiseSyndeticSet T := by
  obtain ⟨s₀, _⟩ := isThickSet_iff.mp hT ∅
  exact isPiecewiseSyndeticSet_iff.mpr ⟨{s₀}, Finset.singleton_nonempty s₀,
    (hT.preimage_mul_left s₀).mono fun _ hx ↦ Set.mem_biUnion (Finset.mem_singleton_self s₀) hx⟩

/-- In any semigroup $S$, the empty set is not piecewise syndetic. -/
@[to_additive not_isAddPiecewiseSyndeticSet_empty
  /-- In any additive semigroup $S$, the empty set is not additively piecewise syndetic. -/]
theorem not_isPiecewiseSyndeticSet_empty : ¬ IsPiecewiseSyndeticSet (∅ : Set S) := by
  rw [isPiecewiseSyndeticSet_iff]
  rintro ⟨G, ⟨s₀, _⟩, hT⟩
  have : Nonempty S := ⟨s₀⟩
  have hsub : (⋃ t ∈ G, leftPreimageSet t (∅ : Set S)) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun s hs ↦ ?_
    rw [Set.mem_iUnion₂] at hs
    obtain ⟨t, _, hts⟩ := hs
    exact mem_leftPreimageSet_iff.mp hts
  rw [hsub] at hT
  exact not_isThickSet_empty hT

section Nonempty

variable [Nonempty S]

/-- In a nonempty semigroup $S$, every syndetic subset is piecewise syndetic. -/
@[to_additive IsAddSyndeticSet.isAddPiecewiseSyndeticSet
  /-- In a nonempty additive semigroup $S$, every additively syndetic subset is additively
  piecewise syndetic. -/]
theorem IsSyndeticSet.isPiecewiseSyndeticSet {A : Set S} (hA : IsSyndeticSet A) :
    IsPiecewiseSyndeticSet A := by
  have h := hA.inter_isThickSet (isThickSet_univ (S := S))
  rwa [Set.inter_univ] at h

/-- In a nonempty semigroup $S$, the universal set `Set.univ` is piecewise syndetic. -/
@[to_additive isAddPiecewiseSyndeticSet_univ
  /-- In a nonempty additive semigroup $S$, the universal set `Set.univ` is additively piecewise
  syndetic. -/]
theorem isPiecewiseSyndeticSet_univ : IsPiecewiseSyndeticSet (Set.univ : Set S) :=
  (isThickSet_univ (S := S)).isPiecewiseSyndeticSet

end Nonempty

end Semigroup

section Group

variable {G : Type*} [Group G]

/-- Left-translation invariance of piecewise syndetic subsets in a group $G$: if $A \subseteq G$
is piecewise syndetic, then $g^{-1} A = \{x \in G \mid g \cdot x \in A\}$ is piecewise syndetic for
every $g \in G$. -/
@[to_additive
  /-- Additive left-translation invariance of piecewise syndetic subsets in an additive group $G$:
  if $A \subseteq G$ is additively piecewise syndetic, then $-g + A = \{x \in G \mid g + x \in A\}$
  is additively piecewise syndetic for every $g \in G$. -/]
theorem IsPiecewiseSyndeticSet.preimage_mul_left {A : Set G}
    (hA : IsPiecewiseSyndeticSet A) (g : G) : IsPiecewiseSyndeticSet (leftPreimageSet g A) := by
  obtain ⟨Y, Z, hY, hZ, rfl⟩ :=
    isPiecewiseSyndeticSet_iff_exists_isSyndeticSet_inter_isThickSet.mp hA
  refine ((hY.preimage_mul_left g).inter_isThickSet (hZ.preimage_mul_left g)).mono fun x hx ↦ ?_
  exact mem_leftPreimageSet_iff.mpr ⟨mem_leftPreimageSet_iff.mp hx.1,
    mem_leftPreimageSet_iff.mp hx.2⟩

/-- In a group $G$, $g^{-1} A$ is piecewise syndetic if and only if $A$ is piecewise syndetic. -/
@[to_additive isAddPiecewiseSyndeticSet_leftAddPreimageSet_iff
  /-- In an additive group $G$, $-g + A$ is additively piecewise syndetic if and only if $A$ is
  additively piecewise syndetic. -/]
theorem isPiecewiseSyndeticSet_leftPreimageSet_iff {A : Set G} (g : G) :
    IsPiecewiseSyndeticSet (leftPreimageSet g A) ↔ IsPiecewiseSyndeticSet A := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.preimage_mul_left g⟩
  refine (h.preimage_mul_left g⁻¹).mono fun x hx ↦ ?_
  simpa only [mem_leftPreimageSet_iff, mul_inv_cancel_left] using hx

end Group

/-! ### 2. Exact equivalences on `ℕ` and `ℕ+` -/

section NatAndPNatBridge

/-- On `ℕ`, additive semigroup syndeticity (`Set.IsAddSyndeticSet`) coincides with
`Set.IsSyndetic`. -/
theorem isAddSyndeticSet_nat_iff_isSyndetic {A : Set ℕ} :
    IsAddSyndeticSet A ↔ A.IsSyndetic := by
  rw [isAddSyndeticSet_iff, isSyndetic_iff_exists_forall_mem_Ico]
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨F.sup id + 1, Nat.succ_pos _, fun a ↦ ?_⟩
    obtain ⟨t, htF, hta⟩ := hF a
    have hle : t ≤ F.sup id := Finset.le_sup (f := id) htF
    exact ⟨t + a, hta, Nat.le_add_left a t, by omega⟩
  · rintro ⟨d, _, hwin⟩
    refine ⟨Finset.range d, fun s ↦ ?_⟩
    obtain ⟨y, hyA, hsy, hlt⟩ := hwin s
    exact ⟨y - s, Finset.mem_range.mpr (by omega), by rwa [Nat.sub_add_cancel hsy]⟩

/-- On `ℕ`, additive semigroup thickness (`Set.IsAddThickSet`) coincides with `Set.IsThick`. -/
theorem isAddThickSet_nat_iff_isThick {A : Set ℕ} :
    IsAddThickSet A ↔ A.IsThick := by
  rw [isAddThickSet_iff, isThick_iff]
  constructor
  · intro hA n
    obtain ⟨s, hs⟩ := hA (Finset.range n)
    refine ⟨s, fun i hi ↦ ?_⟩
    rw [Nat.add_comm]
    exact hs i (Finset.mem_range.mpr hi)
  · intro hA F
    obtain ⟨a, ha⟩ := hA (F.sup id + 1)
    refine ⟨a, fun t htF ↦ ?_⟩
    have hlt : t < F.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) htF)
    rw [Nat.add_comm]
    exact ha t hlt

/-- On `ℕ`, additive semigroup piecewise syndeticity (`Set.IsAddPiecewiseSyndeticSet`) coincides
with `Set.IsPiecewiseSyndetic`. -/
theorem isAddPiecewiseSyndeticSet_nat_iff_isPiecewiseSyndetic {A : Set ℕ} :
    IsAddPiecewiseSyndeticSet A ↔ A.IsPiecewiseSyndetic := by
  rw [isAddPiecewiseSyndeticSet_iff_exists_isAddSyndeticSet_inter_isAddThickSet,
    isPiecewiseSyndetic_iff_exists_syndetic_inter_thick]
  simp only [isAddSyndeticSet_nat_iff_isSyndetic, isAddThickSet_nat_iff_isThick]

/-- A preimage `PNat.val ⁻¹' B` is additively thick in `ℕ+` if and only if `B` is additively
thick in `ℕ`. -/
theorem isAddThickSet_preimage_pnatVal_iff {B : Set ℕ} :
    IsAddThickSet (PNat.val ⁻¹' B) ↔ IsAddThickSet B := by
  rw [isAddThickSet_iff, isAddThickSet_iff]
  constructor
  · intro h F
    obtain ⟨s, hs⟩ := h (F.image Nat.succPNat)
    refine ⟨(s : ℕ) + 1, fun t htF ↦ ?_⟩
    have hmem := hs (Nat.succPNat t) (Finset.mem_image_of_mem Nat.succPNat htF)
    rw [Set.mem_preimage, PNat.add_coe, Nat.succPNat_coe] at hmem
    rwa [show t + ((s : ℕ) + 1) = t + 1 + (s : ℕ) by omega]
  · intro h F
    obtain ⟨a, ha⟩ := h ((F.image PNat.val).image (· + 1))
    refine ⟨Nat.succPNat a, fun t htF ↦ ?_⟩
    have hmem := ha ((t : ℕ) + 1)
      (Finset.mem_image.mpr ⟨(t : ℕ), Finset.mem_image_of_mem PNat.val htF, rfl⟩)
    rw [Set.mem_preimage, PNat.add_coe, Nat.succPNat_coe]
    rwa [show (t : ℕ) + (a + 1) = (t : ℕ) + 1 + a by omega]

/-- A preimage `PNat.val ⁻¹' B` is additively syndetic in `ℕ+` if and only if `B` is additively
syndetic in `ℕ`. -/
theorem isAddSyndeticSet_preimage_pnatVal_iff {B : Set ℕ} :
    IsAddSyndeticSet (PNat.val ⁻¹' B) ↔ IsAddSyndeticSet B := by
  rw [isAddSyndeticSet_iff, isAddSyndeticSet_iff]
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨F.image (fun t : ℕ+ ↦ (t : ℕ) + 1), fun s ↦ ?_⟩
    obtain ⟨t, htF, hts⟩ := hF (Nat.succPNat s)
    rw [Set.mem_preimage, PNat.add_coe, Nat.succPNat_coe] at hts
    refine ⟨(t : ℕ) + 1, Finset.mem_image_of_mem _ htF, ?_⟩
    rwa [show (t : ℕ) + 1 + s = (t : ℕ) + (s + 1) by omega]
  · rintro ⟨F, hF⟩
    refine ⟨F.image Nat.succPNat, fun s ↦ ?_⟩
    obtain ⟨t, htF, hts⟩ := hF ((s : ℕ) + 1)
    refine ⟨Nat.succPNat t, Finset.mem_image_of_mem Nat.succPNat htF, ?_⟩
    rw [Set.mem_preimage, PNat.add_coe, Nat.succPNat_coe]
    rwa [show t + 1 + (s : ℕ) = t + ((s : ℕ) + 1) by omega]

/-- A preimage `PNat.val ⁻¹' B` is additively piecewise syndetic in `ℕ+` if and only if `B` is
additively piecewise syndetic in `ℕ`. -/
theorem isAddPiecewiseSyndeticSet_preimage_pnatVal_iff {B : Set ℕ} :
    IsAddPiecewiseSyndeticSet (PNat.val ⁻¹' B) ↔ IsAddPiecewiseSyndeticSet B := by
  constructor
  · rw [isAddPiecewiseSyndeticSet_iff]
    rintro ⟨G, hGne, hT⟩
    refine isAddPiecewiseSyndeticSet_iff.mpr ⟨G.image PNat.val, hGne.image PNat.val, ?_⟩
    rw [← isAddThickSet_preimage_pnatVal_iff]
    refine hT.mono fun s hs ↦ ?_
    rw [Set.mem_iUnion₂] at hs
    obtain ⟨t, htG, hts⟩ := hs
    rw [mem_leftAddPreimageSet_iff, Set.mem_preimage, PNat.add_coe] at hts
    exact Set.mem_preimage.mpr (Set.mem_iUnion₂.mpr ⟨(t : ℕ), Finset.mem_image_of_mem _ htG,
      mem_leftAddPreimageSet_iff.mpr hts⟩)
  · intro hB
    rw [isAddPiecewiseSyndeticSet_iff_exists_isAddSyndeticSet_inter_isAddThickSet] at hB ⊢
    obtain ⟨Y, T, hY, hT, rfl⟩ := hB
    exact ⟨PNat.val ⁻¹' Y, PNat.val ⁻¹' T,
      isAddSyndeticSet_preimage_pnatVal_iff.mpr hY,
      isAddThickSet_preimage_pnatVal_iff.mpr hT, rfl⟩

/-- A subset $A \subseteq \mathbb{N}_+$ is additively thick in `ℕ+` if and only if its image
`PNat.val '' A` is additively thick in `ℕ`. -/
theorem isAddThickSet_pnat_iff {A : Set ℕ+} :
    IsAddThickSet A ↔ IsAddThickSet (PNat.val '' A) := by
  have h := isAddThickSet_preimage_pnatVal_iff (B := PNat.val '' A)
  rwa [Set.preimage_image_eq A PNat.coe_injective] at h

/-- A subset $A \subseteq \mathbb{N}_+$ is additively syndetic in `ℕ+` if and only if its image
`PNat.val '' A` is additively syndetic in `ℕ`. -/
theorem isAddSyndeticSet_pnat_iff {A : Set ℕ+} :
    IsAddSyndeticSet A ↔ IsAddSyndeticSet (PNat.val '' A) := by
  have h := isAddSyndeticSet_preimage_pnatVal_iff (B := PNat.val '' A)
  rwa [Set.preimage_image_eq A PNat.coe_injective] at h

/-- A subset $A \subseteq \mathbb{N}_+$ is additively piecewise syndetic in `ℕ+` if and only if
its image `PNat.val '' A` is additively piecewise syndetic in `ℕ`. -/
theorem isAddPiecewiseSyndeticSet_pnat_iff {A : Set ℕ+} :
    IsAddPiecewiseSyndeticSet A ↔ IsAddPiecewiseSyndeticSet (PNat.val '' A) := by
  have h := isAddPiecewiseSyndeticSet_preimage_pnatVal_iff (B := PNat.val '' A)
  rwa [Set.preimage_image_eq A PNat.coe_injective] at h

end NatAndPNatBridge

end Set

/-! ### 3. Minimal left ideals in `Ultrafilter α` and Hindman--Strauss Theorem 4.40 -/

section MinimalAddUnionAndHindmanStrauss

namespace Ultrafilter

/-- Union $K(\beta\alpha) = \bigcup \{L \subseteq \beta\alpha \mid L \text{ minimal closed left
ideal}\}$ of all minimal closed left ideals of `Ultrafilter α` under `Ultrafilter.ultraAdd`. -/
def minimalAddUnion (α : Type*) [AddSemigroup α] : Set (Ultrafilter α) :=
  ⋃₀ {L : Set (Ultrafilter α) | Minimal (IsClosedLeftIdeal Set.univ) L}

/-- Definitional unfolding of `Ultrafilter.minimalAddUnion`. -/
lemma minimalAddUnion_def (α : Type*) [AddSemigroup α] :
    minimalAddUnion α = ⋃₀ {L : Set (Ultrafilter α) | Minimal (IsClosedLeftIdeal Set.univ) L} := by
  rfl

/-- An ultrafilter $p \in \beta\alpha$ lies in `Ultrafilter.minimalAddUnion α` if and only if $p$
belongs to some minimal closed left ideal of `Ultrafilter α`. -/
@[grind =] theorem mem_minimalAddUnion_iff {α : Type*} [AddSemigroup α] {p : Ultrafilter α} :
    p ∈ minimalAddUnion α ↔
      ∃ L : Set (Ultrafilter α), Minimal (IsClosedLeftIdeal Set.univ) L ∧ p ∈ L := by
  simp only [minimalAddUnion_def, Set.mem_sUnion, Set.mem_ofPred_eq]

/-- For every nonempty additive semigroup $\alpha$, `Ultrafilter.minimalAddUnion α` is nonempty. -/
theorem minimalAddUnion_nonempty {α : Type*} [AddSemigroup α] [Nonempty α] :
    (minimalAddUnion α).Nonempty := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  obtain ⟨L, hL, e, heL, _⟩ := exists_minimal_closedLeftIdeal_and_idempotent
    (Set.univ : Set (Ultrafilter α)) isClosed_univ ⟨pure a₀, Set.mem_univ _⟩
    fun _ _ _ _ ↦ Set.mem_univ _
  exact ⟨e, mem_minimalAddUnion_iff.mpr ⟨L, hL, heL⟩⟩

/-- Left ideal invariance of `Ultrafilter.minimalAddUnion`: if $q \in K(\beta\alpha)$, then
`ultraAdd p q` belongs to $K(\beta\alpha)$ for every $p \in \beta\alpha$. -/
theorem ultraAdd_mem_minimalAddUnion_left {α : Type*} [AddSemigroup α]
    (p : Ultrafilter α) {q : Ultrafilter α} (hq : q ∈ minimalAddUnion α) :
    ultraAdd p q ∈ minimalAddUnion α := by
  obtain ⟨L, hL, hqL⟩ := mem_minimalAddUnion_iff.mp hq
  obtain ⟨_, _, _, hL_ideal⟩ := isClosedLeftIdeal_iff.mp hL.prop
  exact mem_minimalAddUnion_iff.mpr ⟨L, hL, hL_ideal p (Set.mem_univ p) q hqL⟩

private lemma minimal_isClosedLeftIdeal_image_ultraAdd_right {α : Type*} [AddSemigroup α]
    {L : Set (Ultrafilter α)} (hL : Minimal (IsClosedLeftIdeal Set.univ) L) (q : Ultrafilter α) :
    Minimal (IsClosedLeftIdeal Set.univ) ((fun x ↦ ultraAdd x q) '' L) := by
  obtain ⟨hL_closed, hL_ne, _, hL_ideal⟩ := isClosedLeftIdeal_iff.mp hL.prop
  have hR_ideal : IsClosedLeftIdeal Set.univ ((fun x ↦ ultraAdd x q) '' L) := by
    rw [isClosedLeftIdeal_iff]
    refine ⟨(hL_closed.isCompact.image (continuous_ultraAdd_left q)).isClosed, hL_ne.image _,
      Set.subset_univ _, ?_⟩
    rintro z _ _ ⟨x, hxL, rfl⟩
    exact ⟨ultraAdd z x, hL_ideal z (Set.mem_univ z) x hxL, ultraAdd_assoc z x q⟩
  refine ⟨hR_ideal, fun M hM hMR ↦ ?_⟩
  obtain ⟨hM_closed, ⟨m, hmM⟩, _, hM_ideal⟩ := isClosedLeftIdeal_iff.mp hM
  rcases hMR hmM with ⟨x₀, hx₀L, hx₀q⟩
  dsimp only at hx₀q
  let L' : Set (Ultrafilter α) := L ∩ (fun x ↦ ultraAdd x q) ⁻¹' M
  have hL'_ideal : IsClosedLeftIdeal Set.univ L' := by
    rw [isClosedLeftIdeal_iff]
    refine ⟨hL_closed.inter (hM_closed.preimage (continuous_ultraAdd_left q)),
      ⟨x₀, hx₀L, Set.mem_preimage.mpr (hx₀q.symm ▸ hmM)⟩, Set.subset_univ _, ?_⟩
    rintro z _ x ⟨hxL, hxqM⟩
    refine ⟨hL_ideal z (Set.mem_univ z) x hxL, ?_⟩
    change ultraAdd (ultraAdd z x) q ∈ M
    rw [ultraAdd_assoc]
    exact hM_ideal z (Set.mem_univ z) (ultraAdd x q) hxqM
  have hL'_eq : L' = L := hL.eq_of_subset hL'_ideal Set.inter_subset_left
  rintro _ ⟨x, hxL, rfl⟩
  have hxL' : x ∈ L' := hL'_eq.symm ▸ hxL
  exact hxL'.2

/-- Right ideal invariance of `Ultrafilter.minimalAddUnion`: if $p \in K(\beta\alpha)$, then
`ultraAdd p q` belongs to $K(\beta\alpha)$ for every $q \in \beta\alpha$. -/
theorem ultraAdd_mem_minimalAddUnion_right {α : Type*} [AddSemigroup α]
    {p : Ultrafilter α} (hp : p ∈ minimalAddUnion α) (q : Ultrafilter α) :
    ultraAdd p q ∈ minimalAddUnion α := by
  obtain ⟨L, hL, hpL⟩ := mem_minimalAddUnion_iff.mp hp
  exact mem_minimalAddUnion_iff.mpr
    ⟨(fun x ↦ ultraAdd x q) '' L, minimal_isClosedLeftIdeal_image_ultraAdd_right hL q,
      ⟨p, hpL, rfl⟩⟩

/-- For every nonempty additive semigroup $\alpha$, the closure of
`Ultrafilter.minimalAddUnion α` is nonempty. -/
theorem closure_minimalAddUnion_nonempty {α : Type*} [AddSemigroup α] [Nonempty α] :
    (closure (minimalAddUnion α)).Nonempty :=
  minimalAddUnion_nonempty.closure

/-- Left ideal invariance of `closure (Ultrafilter.minimalAddUnion α)` under
`Ultrafilter.ultraAdd`. -/
theorem ultraAdd_mem_closure_minimalAddUnion_left {α : Type*} [AddSemigroup α]
    (p : Ultrafilter α) {q : Ultrafilter α} (hq : q ∈ closure (minimalAddUnion α)) :
    ultraAdd p q ∈ closure (minimalAddUnion α) := by
  have hpure : ∀ a : α, ultraAdd (pure a) q ∈ closure (minimalAddUnion α) := fun a ↦ by
    have hsub : minimalAddUnion α ⊆
        (fun y ↦ ultraAdd (pure a) y) ⁻¹' closure (minimalAddUnion α) :=
      fun y hy ↦ subset_closure (ultraAdd_mem_minimalAddUnion_left (pure a) hy)
    exact closure_minimal hsub (isClosed_closure.preimage (continuous_ultraAdd_pure a)) hq
  have hclosed : IsClosed ((fun x ↦ ultraAdd x q) ⁻¹' closure (minimalAddUnion α)) :=
    isClosed_closure.preimage (continuous_ultraAdd_left q)
  have hd : DenseRange (pure : α → Ultrafilter α) := denseRange_pure
  have huniv : (fun x ↦ ultraAdd x q) ⁻¹' closure (minimalAddUnion α) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ closure_minimal
      (by rintro _ ⟨a, rfl⟩; exact hpure a) hclosed (hd x)
  change p ∈ (fun x ↦ ultraAdd x q) ⁻¹' closure (minimalAddUnion α)
  rw [huniv]
  exact Set.mem_univ p

/-- Right ideal invariance of `closure (Ultrafilter.minimalAddUnion α)` under
`Ultrafilter.ultraAdd`. -/
theorem ultraAdd_mem_closure_minimalAddUnion_right {α : Type*} [AddSemigroup α]
    {p : Ultrafilter α} (hp : p ∈ closure (minimalAddUnion α)) (q : Ultrafilter α) :
    ultraAdd p q ∈ closure (minimalAddUnion α) := by
  have hsub : minimalAddUnion α ⊆ (fun x ↦ ultraAdd x q) ⁻¹' closure (minimalAddUnion α) :=
    fun x hx ↦ subset_closure (ultraAdd_mem_minimalAddUnion_right hx q)
  exact closure_minimal hsub (isClosed_closure.preimage (continuous_ultraAdd_left q)) hp

end Ultrafilter

namespace Set

private lemma isClosed_basic_ultrafilter {α : Type*} (s : Set α) :
    IsClosed {q : Ultrafilter α | s ∈ q} := by
  have heq : {q : Ultrafilter α | s ∈ q} = {q : Ultrafilter α | sᶜ ∈ q}ᶜ := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Ultrafilter.compl_mem_iff_notMem, not_not]
  rw [heq]
  exact (ultrafilter_isOpen_basic sᶜ).isClosed_compl

private lemma mem_finset_of_biUnion_mem_ultrafilter {α β : Type*} {F : Finset β}
    {f : β → Set α} {q : Ultrafilter α} (h : (⋃ t ∈ F, f t) ∈ q) :
    ∃ t ∈ F, f t ∈ q := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty] at h
    exact False.elim (q.empty_notMem h)
  | @insert a s _ ih =>
    rw [Finset.set_biUnion_insert, Ultrafilter.union_mem_iff] at h
    rcases h with ha | hs
    · exact ⟨a, Finset.mem_insert_self a s, ha⟩
    · obtain ⟨t, hts, htq⟩ := ih hs
      exact ⟨t, Finset.mem_insert_of_mem hts, htq⟩

private lemma image_ultraAdd_univ_eq_of_minimal {α : Type*} [AddSemigroup α]
    {L : Set (Ultrafilter α)} (hL : Minimal (Ultrafilter.IsClosedLeftIdeal Set.univ) L)
    {q : Ultrafilter α} (hqL : q ∈ L) :
    (fun r ↦ Ultrafilter.ultraAdd r q) '' Set.univ = L := by
  obtain ⟨_, _, _, hL_ideal⟩ := Ultrafilter.isClosedLeftIdeal_iff.mp hL.prop
  refine hL.eq_of_subset ?_ ?_
  · rw [Ultrafilter.isClosedLeftIdeal_iff]
    refine ⟨(isCompact_univ.image (Ultrafilter.continuous_ultraAdd_left q)).isClosed,
      ⟨Ultrafilter.ultraAdd q q, q, Set.mem_univ q, rfl⟩, Set.subset_univ _, ?_⟩
    rintro z _ _ ⟨r, _, rfl⟩
    exact ⟨Ultrafilter.ultraAdd z r, Set.mem_univ _, Ultrafilter.ultraAdd_assoc z r q⟩
  · rintro _ ⟨r, _, rfl⟩
    exact hL_ideal r (Set.mem_univ r) q hqL

/-- **Hindman--Strauss minimal-left-ideal characterization**: in a nonempty additive semigroup
$\alpha$, a subset $A \subseteq \alpha$ is additively piecewise syndetic if and only if $A \in p$
for some ultrafilter $p$ belonging to a minimal closed left ideal $L$ of `Ultrafilter α`. -/
theorem isAddPiecewiseSyndeticSet_iff_exists_minimal_closedLeftIdeal
    {α : Type*} [AddSemigroup α] [Nonempty α] {A : Set α} :
    IsAddPiecewiseSyndeticSet A ↔
      ∃ (L : Set (Ultrafilter α)) (p : Ultrafilter α),
        Minimal (Ultrafilter.IsClosedLeftIdeal Set.univ) L ∧ p ∈ L ∧ A ∈ p := by
  refine ⟨fun hA ↦ ?_, ?_⟩
  · classical
    obtain ⟨a₀⟩ := ‹Nonempty α›
    obtain ⟨F, _, hW⟩ := isAddPiecewiseSyndeticSet_iff.mp hA
    let W : Set α := ⋃ t ∈ F, leftAddPreimageSet t A
    let C : Set (Ultrafilter α) := ⋂ x : α, {q : Ultrafilter α | leftAddPreimageSet x W ∈ q}
    have hC_closed : IsClosed C := isClosed_iInter fun x ↦ isClosed_basic_ultrafilter _
    have hC_ne : C.Nonempty := by
      let S_gen : Set (Set α) := Set.range fun x : α ↦ leftAddPreimageSet x W
      have hneBot : (Filter.generate S_gen).NeBot := by
        rw [Filter.generate_neBot_iff]
        intro t htS ht_fin
        have hchoose : ∀ b ∈ ht_fin.toFinset, ∃ x : α, leftAddPreimageSet x W = b := fun b hb ↦
          htS (ht_fin.mem_toFinset.mp hb)
        choose g hg using hchoose
        let K : Finset α := ht_fin.toFinset.attach.image fun b ↦ g b.val b.property
        obtain ⟨y, hy⟩ := isAddThickSet_iff_iInter_nonempty.mp hW K
        refine ⟨y, Set.mem_sInter.mpr fun b hb ↦ ?_⟩
        have hb' : b ∈ ht_fin.toFinset := ht_fin.mem_toFinset.mpr hb
        have hgK : g b hb' ∈ K :=
          Finset.mem_image.mpr ⟨⟨b, hb'⟩, Finset.mem_attach _ _, rfl⟩
        rw [← hg b hb']
        exact Set.mem_iInter₂.mp hy (g b hb') hgK
      let q₀ : Ultrafilter α := Ultrafilter.of (Filter.generate S_gen)
      refine ⟨q₀, Set.mem_iInter.mpr fun x ↦ ?_⟩
      exact Ultrafilter.of_le (Filter.generate S_gen)
        (Filter.mem_generate_of_mem ⟨x, rfl⟩)
    have hC_left : ∀ r : Ultrafilter α, ∀ q ∈ C, Ultrafilter.ultraAdd r q ∈ C := by
      intro r q hq
      refine Set.mem_iInter.mpr fun x ↦ ?_
      rw [Set.mem_ofPred_eq, Ultrafilter.mem_ultraAdd]
      have huniv : {u : α | {v : α | u + v ∈ leftAddPreimageSet x W} ∈ q} = Set.univ := by
        ext u
        simp only [Set.mem_ofPred_eq, mem_leftAddPreimageSet_iff, ← add_assoc, Set.mem_univ,
          iff_true]
        exact Set.mem_iInter.mp hq (x + u)
      rw [huniv]
      exact Filter.univ_mem
    obtain ⟨L, hL_C, e, heL, _⟩ := Ultrafilter.exists_minimal_closedLeftIdeal_and_idempotent
      C hC_closed hC_ne fun x _ y hy ↦ hC_left x y hy
    obtain ⟨hL_closed, hL_ne, hL_sub_C, hL_ideal_C⟩ :=
      Ultrafilter.isClosedLeftIdeal_iff.mp hL_C.prop
    have hCe_eq : (fun z ↦ Ultrafilter.ultraAdd z e) '' C = L := by
      refine hL_C.eq_of_subset ?_ ?_
      · rw [Ultrafilter.isClosedLeftIdeal_iff]
        refine ⟨(hC_closed.isCompact.image (Ultrafilter.continuous_ultraAdd_left e)).isClosed,
          ⟨Ultrafilter.ultraAdd e e, e, hL_sub_C heL, rfl⟩, ?_, ?_⟩
        · rintro _ ⟨z, hzC, rfl⟩; exact hL_sub_C (hL_ideal_C z hzC e heL)
        · rintro w _ _ ⟨z, hzC, rfl⟩
          exact ⟨Ultrafilter.ultraAdd w z, hC_left w z hzC, Ultrafilter.ultraAdd_assoc w z e⟩
      · rintro _ ⟨z, hzC, rfl⟩; exact hL_ideal_C z hzC e heL
    have hL_univ : Ultrafilter.IsClosedLeftIdeal Set.univ L := by
      rw [Ultrafilter.isClosedLeftIdeal_iff]
      refine ⟨hL_closed, hL_ne, Set.subset_univ _, fun x _ y hyL ↦ ?_⟩
      rcases hCe_eq.symm ▸ hyL with ⟨z, hzC, rfl⟩
      rw [← hCe_eq]
      exact ⟨Ultrafilter.ultraAdd x z, hC_left x z hzC, Ultrafilter.ultraAdd_assoc x z e⟩
    have hL_min : Minimal (Ultrafilter.IsClosedLeftIdeal Set.univ) L := by
      refine ⟨hL_univ, fun M hM hML ↦ ?_⟩
      obtain ⟨hM_closed, hM_ne, _, hM_ideal⟩ := Ultrafilter.isClosedLeftIdeal_iff.mp hM
      exact hL_C.le_of_le (Ultrafilter.isClosedLeftIdeal_iff.mpr
        ⟨hM_closed, hM_ne, hML.trans hL_sub_C, fun x _ y hyM ↦
          hM_ideal x (Set.mem_univ x) y hyM⟩) hML
    let q' : Ultrafilter α := Ultrafilter.ultraAdd (pure a₀) e
    have hq'L : q' ∈ L :=
      (Ultrafilter.isClosedLeftIdeal_iff.mp hL_univ).2.2.2 (pure a₀) (Set.mem_univ _) e heL
    have hWq' : W ∈ q' := by
      change W ∈ Ultrafilter.ultraAdd (pure a₀) e
      rw [Ultrafilter.ultraAdd_pure_left, Ultrafilter.mem_map, ← leftAddPreimageSet_eq_preimage]
      exact Set.mem_iInter.mp (hL_sub_C heL) a₀
    obtain ⟨t, _, htq'⟩ := mem_finset_of_biUnion_mem_ultrafilter hWq'
    let p : Ultrafilter α := Ultrafilter.ultraAdd (pure t) q'
    have hpL : p ∈ L :=
      (Ultrafilter.isClosedLeftIdeal_iff.mp hL_univ).2.2.2 (pure t) (Set.mem_univ _) q' hq'L
    have hAp : A ∈ p := by
      change A ∈ Ultrafilter.ultraAdd (pure t) q'
      rw [Ultrafilter.ultraAdd_pure_left, Ultrafilter.mem_map, ← leftAddPreimageSet_eq_preimage]
      exact htq'
    exact ⟨L, p, hL_min, hpL, hAp⟩
  · rintro ⟨L, p, hL, hpL, hAp⟩
    obtain ⟨hL_closed, hL_ne, _, hL_ideal⟩ := Ultrafilter.isClosedLeftIdeal_iff.mp hL.prop
    have hcov : L ⊆ ⋃ t : α, {q : Ultrafilter α | leftAddPreimageSet t A ∈ q} := by
      intro q hqL
      rcases (image_ultraAdd_univ_eq_of_minimal hL hqL).symm ▸ hpL with ⟨r, _, hrq⟩
      dsimp only at hrq
      have hmem : A ∈ Ultrafilter.ultraAdd r q := hrq.symm ▸ hAp
      rw [Ultrafilter.mem_ultraAdd] at hmem
      obtain ⟨t, ht⟩ := Filter.nonempty_of_mem hmem
      refine Set.mem_iUnion.mpr ⟨t, ?_⟩
      simpa only [Set.mem_ofPred_eq, leftAddPreimageSet_def] using ht
    obtain ⟨F, hFL⟩ := hL_closed.isCompact.elim_finite_subcover
      (fun t : α ↦ {q : Ultrafilter α | leftAddPreimageSet t A ∈ q})
      (fun t ↦ ultrafilter_isOpen_basic (leftAddPreimageSet t A)) hcov
    let W : Set α := ⋃ t ∈ F, leftAddPreimageSet t A
    have hW_mem : ∀ q ∈ L, W ∈ q := fun q hqL ↦ by
      rcases Set.mem_iUnion₂.mp (hFL hqL) with ⟨t, htF, htq⟩
      exact Filter.mem_of_superset htq fun _ hy ↦ Set.mem_biUnion htF hy
    obtain ⟨q₀, hq₀L⟩ := hL_ne
    obtain ⟨t₀, ht₀F, _⟩ := Set.mem_iUnion₂.mp (hFL hq₀L)
    refine isAddPiecewiseSyndeticSet_iff.mpr ⟨F, ⟨t₀, ht₀F⟩, isAddThickSet_iff.mpr fun K ↦ ?_⟩
    have hK_mem : (⋂ k ∈ K, leftAddPreimageSet k W) ∈ (p : Filter α) := by
      rw [Filter.biInter_finset_mem]
      intro k _
      have hkpL : Ultrafilter.ultraAdd (pure k) p ∈ L :=
        hL_ideal (pure k) (Set.mem_univ _) p hpL
      have hWkp : W ∈ Ultrafilter.ultraAdd (pure k) p := hW_mem _ hkpL
      rwa [Ultrafilter.ultraAdd_pure_left, Ultrafilter.mem_map,
        ← leftAddPreimageSet_eq_preimage] at hWkp
    obtain ⟨s, hs⟩ := Filter.nonempty_of_mem hK_mem
    exact ⟨s, fun k hk ↦ mem_leftAddPreimageSet_iff.mp (Set.mem_iInter₂.mp hs k hk)⟩

/-- Closure characterization of additive piecewise syndeticity: in a nonempty additive semigroup
$\alpha$, a subset $A \subseteq \alpha$ is additively piecewise syndetic if and only if the basic
open set $\{p \in \beta\alpha \mid A \in p\}$ meets `closure (Ultrafilter.minimalAddUnion α)`. -/
theorem isAddPiecewiseSyndeticSet_iff_closure_minimalAddUnion
    {α : Type*} [AddSemigroup α] [Nonempty α] {A : Set α} :
    IsAddPiecewiseSyndeticSet A ↔
      ({p : Ultrafilter α | A ∈ p} ∩ closure (Ultrafilter.minimalAddUnion α)).Nonempty := by
  rw [isAddPiecewiseSyndeticSet_iff_exists_minimal_closedLeftIdeal]
  refine ⟨?_, ?_⟩
  · rintro ⟨L, p, hL, hpL, hAp⟩
    exact ⟨p, hAp, subset_closure (Ultrafilter.mem_minimalAddUnion_iff.mpr ⟨L, hL, hpL⟩)⟩
  · rintro ⟨q, hAq, hq_cl⟩
    obtain ⟨p, hAp, hp_min⟩ :=
      mem_closure_iff.mp hq_cl {r : Ultrafilter α | A ∈ r} (ultrafilter_isOpen_basic A) hAq
    obtain ⟨L, hL, hpL⟩ := Ultrafilter.mem_minimalAddUnion_iff.mp hp_min
    exact ⟨L, p, hL, hpL, hAp⟩

end Set

end MinimalAddUnionAndHindmanStrauss

/-! ### 4. The Furstenberg--Glasner progression abundance theorem -/

section FurstenbergGlasner

private lemma continuous_ultrafilter_map {α β : Type*} (f : α → β) :
    Continuous (fun q : Ultrafilter α ↦ q.map f) :=
  continuous_generateFrom_iff.mpr fun _ ⟨s, hs⟩ ↦ hs ▸ ultrafilter_isOpen_basic (f ⁻¹' s)

private lemma map_ultraAdd_of_map_add {α β : Type*} [Add α] [Add β] {f : α → β}
    (hf : ∀ x y : α, f (x + y) = f x + f y) (q₁ q₂ : Ultrafilter α) :
    (Ultrafilter.ultraAdd q₁ q₂).map f = Ultrafilter.ultraAdd (q₁.map f) (q₂.map f) := by
  ext s
  simp only [Ultrafilter.mem_map, Ultrafilter.mem_ultraAdd, Set.mem_preimage, hf]
  rfl

namespace Set

/-- **Furstenberg--Glasner progression abundance theorem**: if $S \subseteq G$ is an additively
piecewise syndetic subset of a commutative additive monoid $G$, then for every $k \in \mathbb{N}$
the progression parameter set $\{(a, d) \in G \times G \mid \forall j \le k,\, a + j \cdot d \in
S\}$ is additively piecewise syndetic in $G \times G$. -/
theorem IsAddPiecewiseSyndeticSet.arithProgProd {G : Type*} [AddCommMonoid G] {S : Set G}
    (hS : IsAddPiecewiseSyndeticSet S) (k : ℕ) :
    IsAddPiecewiseSyndeticSet {p : G × G | ∀ j ≤ k, p.1 + j • p.2 ∈ S} := by
  obtain ⟨L₀, p₀, hL₀, hp₀L, hSp₀⟩ :=
    isAddPiecewiseSyndeticSet_iff_exists_minimal_closedLeftIdeal.mp hS
  obtain ⟨hL₀_closed, hL₀_ne, _, hL₀_ideal⟩ := Ultrafilter.isClosedLeftIdeal_iff.mp hL₀.prop
  obtain ⟨L', hL'_sub, e₀, he₀L', he₀_idem⟩ :=
    Ultrafilter.exists_minimal_closedLeftIdeal_and_idempotent L₀ hL₀_closed hL₀_ne
      fun x _ y hy ↦ hL₀_ideal x (Set.mem_univ x) y hy
  have he₀L₀ : e₀ ∈ L₀ := (Ultrafilter.isClosedLeftIdeal_iff.mp hL'_sub.prop).2.2.1 he₀L'
  have hp₀_e₀ : Ultrafilter.ultraAdd p₀ e₀ = p₀ := by
    rcases (image_ultraAdd_univ_eq_of_minimal hL₀ he₀L₀).symm ▸ hp₀L with ⟨x, _, hxp⟩
    dsimp only at hxp
    calc Ultrafilter.ultraAdd p₀ e₀
        = Ultrafilter.ultraAdd (Ultrafilter.ultraAdd x e₀) e₀ := by rw [← hxp]
      _ = Ultrafilter.ultraAdd x (Ultrafilter.ultraAdd e₀ e₀) :=
        Ultrafilter.ultraAdd_assoc x e₀ e₀
      _ = p₀ := by rw [he₀_idem, hxp]
  let Φ : Ultrafilter (G × G) → (Fin (k + 1) → Ultrafilter G) :=
    fun q i ↦ q.map (fun x : G × G ↦ x.1 + (i : ℕ) • x.2)
  have hΦ_cont : Continuous Φ :=
    continuous_pi fun i ↦ continuous_ultrafilter_map fun x : G × G ↦ x.1 + (i : ℕ) • x.2
  have hΦ_add : ∀ q₁ q₂ : Ultrafilter (G × G),
      Φ (Ultrafilter.ultraAdd q₁ q₂) = fun i ↦ Ultrafilter.ultraAdd (Φ q₁ i) (Φ q₂ i) := by
    intro q₁ q₂
    ext i s
    have hlin : ∀ x y : G × G,
        (x + y).1 + (i : ℕ) • (x + y).2 =
          (x.1 + (i : ℕ) • x.2) + (y.1 + (i : ℕ) • y.2) := fun x y ↦ by
      simp only [Prod.fst_add, Prod.snd_add, nsmul_add, add_add_add_comm]
    exact Ultrafilter.ext_iff.mp (map_ultraAdd_of_map_add hlin q₁ q₂) s
  have hconst_mem : ∀ u : Ultrafilter G, (fun _ : Fin (k + 1) ↦ u) ∈ Set.range Φ := fun u ↦ by
    refine ⟨u.map (fun g : G ↦ (g, (0 : G))), funext fun i ↦ ?_⟩
    change (u.map (fun g : G ↦ (g, (0 : G)))).map (fun x : G × G ↦ x.1 + (i : ℕ) • x.2) = u
    rw [Ultrafilter.map_map]
    have hid : ((fun x : G × G ↦ x.1 + (i : ℕ) • x.2) ∘ fun g : G ↦ (g, (0 : G))) = id := by
      ext g; simp
    rw [hid, Ultrafilter.map_id]
  let Y : Set (Fin (k + 1) → Ultrafilter G) := Set.range Φ
  let Cmin : Set (Ultrafilter (G × G)) := closure (Ultrafilter.minimalAddUnion (G × G))
  let I : Set (Fin (k + 1) → Ultrafilter G) := Φ '' Cmin
  have hY_closed : IsClosed Y := (isCompact_range hΦ_cont).isClosed
  have hI_closed : IsClosed I := (isClosed_closure.isCompact.image hΦ_cont).isClosed
  have hI_left : ∀ f ∈ Y, ∀ g ∈ I, (fun i ↦ Ultrafilter.ultraAdd (f i) (g i)) ∈ I := by
    rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩
    exact ⟨Ultrafilter.ultraAdd q₁ q₂,
      Ultrafilter.ultraAdd_mem_closure_minimalAddUnion_left q₁ hq₂, hΦ_add q₁ q₂⟩
  have hI_right : ∀ f ∈ I, ∀ g ∈ Y, (fun i ↦ Ultrafilter.ultraAdd (f i) (g i)) ∈ I := by
    rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, rfl⟩
    exact ⟨Ultrafilter.ultraAdd q₁ q₂,
      Ultrafilter.ultraAdd_mem_closure_minimalAddUnion_right hq₁ q₂, hΦ_add q₁ q₂⟩
  have he₀_diag : (fun _ : Fin (k + 1) ↦ e₀) ∈ I :=
    Ultrafilter.diag_mem_ideal_of_minimal_idempotent isClosed_univ
      (fun _ _ _ _ ↦ Set.mem_univ _) hL₀ he₀L₀ he₀_idem hY_closed
      (fun _ _ _ ↦ Set.mem_univ _)
      (by rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩; exact ⟨Ultrafilter.ultraAdd q₁ q₂, hΦ_add q₁ q₂⟩)
      (hconst_mem e₀) hI_closed (Ultrafilter.closure_minimalAddUnion_nonempty.image Φ)
      (Set.image_subset_range Φ Cmin) hI_left hI_right
  have hp₀_diag : (fun _ : Fin (k + 1) ↦ p₀) ∈ I := by
    have hmul := hI_left _ (hconst_mem p₀) _ he₀_diag
    simpa only [hp₀_e₀] using hmul
  rcases hp₀_diag with ⟨q, hqCmin, hΦq⟩
  rw [isAddPiecewiseSyndeticSet_iff_closure_minimalAddUnion]
  refine ⟨q, ?_, hqCmin⟩
  have hfin : (⋂ i ∈ (Finset.univ : Finset (Fin (k + 1))),
      {x : G × G | x.1 + (i : ℕ) • x.2 ∈ S}) ∈ (q : Filter (G × G)) := by
    rw [Filter.biInter_finset_mem]
    intro i _
    have hi : Φ q i = p₀ := congrFun hΦq i
    have hSi : S ∈ Φ q i := hi.symm ▸ hSp₀
    exact Ultrafilter.mem_map.mp hSi
  refine Filter.mem_of_superset hfin fun x hx j hj ↦ ?_
  let i : Fin (k + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  exact Set.mem_iInter₂.mp hx i (Finset.mem_univ i)

end Set

namespace Int

/-- Specialization of the Furstenberg--Glasner theorem to $\mathbb{Z}$: if $S \subseteq \mathbb{Z}$
is additively piecewise syndetic, then for every $k \in \mathbb{N}$ the progression parameter set
$\{(a, d) \in \mathbb{Z} \times \mathbb{Z} \mid \forall j \le k,\, a + j d \in S\}$ is additively
piecewise syndetic in $\mathbb{Z} \times \mathbb{Z}$. -/
theorem isAddPiecewiseSyndeticSet_arithProg {S : Set ℤ}
    (hS : Set.IsAddPiecewiseSyndeticSet S) (k : ℕ) :
    Set.IsAddPiecewiseSyndeticSet
      {p : ℤ × ℤ | ∀ j : ℕ, j ≤ k → p.1 + (j : ℤ) * p.2 ∈ S} := by
  simpa only [nsmul_eq_mul] using hS.arithProgProd k

/-- Set-inclusion form of the Furstenberg--Glasner theorem on $\mathbb{Z}$: if
$S \subseteq \mathbb{Z}$ is additively piecewise syndetic, then for every $k \in \mathbb{N}$ the
set of pairs $(a, d) \in \mathbb{Z} \times \mathbb{Z}$ with $\{a, a + d, \dots, a + k d\} \subseteq
S$ is additively piecewise syndetic in $\mathbb{Z} \times \mathbb{Z}$. -/
theorem isAddPiecewiseSyndeticSet_arithProg_subset {S : Set ℤ}
    (hS : Set.IsAddPiecewiseSyndeticSet S) (k : ℕ) :
    Set.IsAddPiecewiseSyndeticSet
      {p : ℤ × ℤ | {x : ℤ | ∃ j : ℕ, j ≤ k ∧ x = p.1 + (j : ℤ) * p.2} ⊆ S} := by
  refine (isAddPiecewiseSyndeticSet_arithProg hS k).mono fun p hp x hx ↦ ?_
  rcases hx with ⟨j, hj, rfl⟩
  exact hp j hj

end Int

end FurstenbergGlasner

/-! ### 5. Concrete nontrivial positive and negative witnesses on `ℕ+`, `ℕ`, and `ℤ` -/

section ConcreteWitnesses

namespace Set

/-- The union of intervals $\bigcup_{n \in \mathbb{N}_+} [2^n, 2^n + n]$ in `ℕ` is additively
thick and distinct from `Set.univ`. -/
theorem isAddThickSet_twoPowIntervalUnion_nat :
    IsAddThickSet {x : ℕ | ∃ n : ℕ+, 2 ^ (n : ℕ) ≤ x ∧ x ≤ 2 ^ (n : ℕ) + (n : ℕ)} ∧
      {x : ℕ | ∃ n : ℕ+, 2 ^ (n : ℕ) ≤ x ∧ x ≤ 2 ^ (n : ℕ) + (n : ℕ)} ≠ Set.univ := by
  refine ⟨isAddThickSet_nat_iff_isThick.mpr fun k ↦ ?_, ?_⟩
  · refine ⟨2 ^ (k + 1), fun i hi ↦ ⟨Nat.succPNat k, Nat.le_add_right _ _, ?_⟩⟩
    rw [Nat.succPNat_coe]
    omega
  · intro huniv
    have h1 : (1 : ℕ) ∈ {x : ℕ | ∃ n : ℕ+, 2 ^ (n : ℕ) ≤ x ∧ x ≤ 2 ^ (n : ℕ) + (n : ℕ)} := by
      rw [huniv]; trivial
    rcases h1 with ⟨n, hle, _⟩
    have hpow : 2 ^ 1 ≤ 2 ^ (n : ℕ) := Nat.pow_le_pow_right (by omega) n.pos
    omega

/-- The union of intervals $\bigcup_{n \in \mathbb{N}_+} [2^n, 2^n + n]$ in `ℕ+` is additively
thick and distinct from `Set.univ` (since `1` is not in it). -/
theorem isAddThickSet_twoPowIntervalUnion_pnat :
    IsAddThickSet {x : ℕ+ | ∃ n : ℕ+, 2 ^ (n : ℕ) ≤ (x : ℕ) ∧ (x : ℕ) ≤ 2 ^ (n : ℕ) + (n : ℕ)} ∧
      {x : ℕ+ | ∃ n : ℕ+, 2 ^ (n : ℕ) ≤ (x : ℕ) ∧ (x : ℕ) ≤ 2 ^ (n : ℕ) + (n : ℕ)} ≠ Set.univ := by
  refine ⟨isAddThickSet_preimage_pnatVal_iff.mpr isAddThickSet_twoPowIntervalUnion_nat.1, ?_⟩
  intro huniv
  have h1 : (1 : ℕ+) ∈
      {x : ℕ+ | ∃ n : ℕ+, 2 ^ (n : ℕ) ≤ (x : ℕ) ∧ (x : ℕ) ≤ 2 ^ (n : ℕ) + (n : ℕ)} := by
    rw [huniv]; trivial
  rcases h1 with ⟨n, hle, _⟩
  have hpow : 2 ^ 1 ≤ 2 ^ (n : ℕ) := Nat.pow_le_pow_right (by omega) n.pos
  rw [PNat.one_coe] at hle
  omega

/-- The set of even natural numbers is additively syndetic in `ℕ` and distinct from `Set.univ`. -/
theorem isAddSyndeticSet_even_nat :
    IsAddSyndeticSet {x : ℕ | Even x} ∧ {x : ℕ | Even x} ≠ Set.univ := by
  refine ⟨isAddSyndeticSet_iff.mpr ⟨{0, 1}, fun s ↦ ?_⟩, ?_⟩
  · rcases Nat.even_or_odd s with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨0, by simp, ⟨k, by omega⟩⟩
    · exact ⟨1, by simp, ⟨k + 1, by omega⟩⟩
  · intro huniv
    have h1 : (1 : ℕ) ∈ {x : ℕ | Even x} := by rw [huniv]; trivial
    rcases h1 with ⟨k, hk⟩
    omega

/-- The set of even positive integers is additively syndetic in `ℕ+` and distinct from
`Set.univ`. -/
theorem isAddSyndeticSet_even_pnat :
    IsAddSyndeticSet {x : ℕ+ | Even (x : ℕ)} ∧ {x : ℕ+ | Even (x : ℕ)} ≠ Set.univ := by
  refine ⟨isAddSyndeticSet_preimage_pnatVal_iff.mpr isAddSyndeticSet_even_nat.1, ?_⟩
  intro huniv
  have h1 : (1 : ℕ+) ∈ {x : ℕ+ | Even (x : ℕ)} := by rw [huniv]; trivial
  rcases h1 with ⟨k, hk⟩
  rw [PNat.one_coe] at hk
  omega

/-- The set of odd natural numbers is additively syndetic in `ℕ` and distinct from `Set.univ`. -/
theorem isAddSyndeticSet_odd_nat :
    IsAddSyndeticSet {x : ℕ | Odd x} ∧ {x : ℕ | Odd x} ≠ Set.univ := by
  refine ⟨isAddSyndeticSet_iff.mpr ⟨{0, 1}, fun s ↦ ?_⟩, ?_⟩
  · rcases Nat.even_or_odd s with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨1, by simp, ⟨k, by omega⟩⟩
    · exact ⟨0, by simp, ⟨k, by omega⟩⟩
  · intro huniv
    have h0 : (0 : ℕ) ∈ {x : ℕ | Odd x} := by rw [huniv]; trivial
    rcases h0 with ⟨k, hk⟩
    omega

/-- The set of odd positive integers is additively syndetic in `ℕ+` and distinct from
`Set.univ`. -/
theorem isAddSyndeticSet_odd_pnat :
    IsAddSyndeticSet {x : ℕ+ | Odd (x : ℕ)} ∧ {x : ℕ+ | Odd (x : ℕ)} ≠ Set.univ := by
  refine ⟨isAddSyndeticSet_preimage_pnatVal_iff.mpr isAddSyndeticSet_odd_nat.1, ?_⟩
  intro huniv
  have h2 : (2 : ℕ+) ∈ {x : ℕ+ | Odd (x : ℕ)} := by rw [huniv]; trivial
  rcases h2 with ⟨k, hk⟩
  rw [PNat.val_ofNat] at hk
  omega

/-- The intersection of even positive integers with
$\bigcup_{n \in \mathbb{N}_+} [2^n, 2^n + n]$ in `ℕ+` is additively piecewise syndetic,
nonempty, and distinct from `Set.univ`. -/
theorem isAddPiecewiseSyndeticSet_even_inter_twoPowIntervalUnion_pnat :
    IsAddPiecewiseSyndeticSet ({x : ℕ+ | Even (x : ℕ)} ∩
      {x : ℕ+ | ∃ n : ℕ+, 2 ^ (n : ℕ) ≤ (x : ℕ) ∧ (x : ℕ) ≤ 2 ^ (n : ℕ) + (n : ℕ)}) ∧
      ({x : ℕ+ | Even (x : ℕ)} ∩
        {x : ℕ+ | ∃ n : ℕ+, 2 ^ (n : ℕ) ≤ (x : ℕ) ∧ (x : ℕ) ≤ 2 ^ (n : ℕ) + (n : ℕ)}).Nonempty ∧
      ({x : ℕ+ | Even (x : ℕ)} ∩
        {x : ℕ+ | ∃ n : ℕ+, 2 ^ (n : ℕ) ≤ (x : ℕ) ∧ (x : ℕ) ≤ 2 ^ (n : ℕ) + (n : ℕ)}) ≠
        Set.univ := by
  refine ⟨isAddSyndeticSet_even_pnat.1.inter_isAddThickSet
      isAddThickSet_twoPowIntervalUnion_pnat.1, ⟨2, ⟨1, rfl⟩, ⟨1, by decide⟩⟩, ?_⟩
  intro huniv
  have h1 : (1 : ℕ+) ∈ ({x : ℕ+ | Even (x : ℕ)} ∩
      {x : ℕ+ | ∃ n : ℕ+, 2 ^ (n : ℕ) ≤ (x : ℕ) ∧ (x : ℕ) ≤ 2 ^ (n : ℕ) + (n : ℕ)}) := by
    rw [huniv]; trivial
  rcases h1.1 with ⟨k, hk⟩
  rw [PNat.one_coe] at hk
  omega

/-- The intersection of even natural numbers with
$\bigcup_{n \in \mathbb{N}_+} [2^n, 2^n + n]$ in `ℕ` is additively piecewise syndetic, nonempty,
and distinct from `Set.univ`. -/
theorem isAddPiecewiseSyndeticSet_even_inter_twoPowIntervalUnion_nat :
    IsAddPiecewiseSyndeticSet ({x : ℕ | Even x} ∩
      {x : ℕ | ∃ n : ℕ+, 2 ^ (n : ℕ) ≤ x ∧ x ≤ 2 ^ (n : ℕ) + (n : ℕ)}) ∧
      ({x : ℕ | Even x} ∩
        {x : ℕ | ∃ n : ℕ+, 2 ^ (n : ℕ) ≤ x ∧ x ≤ 2 ^ (n : ℕ) + (n : ℕ)}).Nonempty ∧
      ({x : ℕ | Even x} ∩
        {x : ℕ | ∃ n : ℕ+, 2 ^ (n : ℕ) ≤ x ∧ x ≤ 2 ^ (n : ℕ) + (n : ℕ)}) ≠ Set.univ := by
  refine ⟨isAddSyndeticSet_even_nat.1.inter_isAddThickSet
      isAddThickSet_twoPowIntervalUnion_nat.1, ⟨2, ⟨1, by omega⟩, ⟨1, by decide⟩⟩, ?_⟩
  intro huniv
  have h1 : (1 : ℕ) ∈ ({x : ℕ | Even x} ∩
      {x : ℕ | ∃ n : ℕ+, 2 ^ (n : ℕ) ≤ x ∧ x ≤ 2 ^ (n : ℕ) + (n : ℕ)}) := by
    rw [huniv]; trivial
  rcases h1.1 with ⟨k, hk⟩
  omega

/-- No singleton `{a}` in `ℕ+` is additively piecewise syndetic. -/
theorem not_isAddPiecewiseSyndeticSet_singleton_pnat (a : ℕ+) :
    ¬ IsAddPiecewiseSyndeticSet ({a} : Set ℕ+) := by
  rw [isAddPiecewiseSyndeticSet_iff]
  rintro ⟨G, _, hT⟩
  obtain ⟨s, hs⟩ := hT {a}
  have ha := hs a (Finset.mem_singleton_self a)
  rw [Set.mem_iUnion₂] at ha
  obtain ⟨t, _, hta⟩ := ha
  rw [mem_leftAddPreimageSet_iff, Set.mem_singleton_iff] at hta
  have hval : (t : ℕ) + ((a : ℕ) + (s : ℕ)) = (a : ℕ) := congrArg PNat.val hta
  have htpos := t.pos
  omega

/-- No singleton `{a}` in `ℕ+` is additively thick. -/
theorem not_isAddThickSet_singleton_pnat (a : ℕ+) : ¬ IsAddThickSet ({a} : Set ℕ+) :=
  fun h ↦ not_isAddPiecewiseSyndeticSet_singleton_pnat a h.isAddPiecewiseSyndeticSet

/-- No singleton `{a}` in `ℕ+` is additively syndetic. -/
theorem not_isAddSyndeticSet_singleton_pnat (a : ℕ+) : ¬ IsAddSyndeticSet ({a} : Set ℕ+) :=
  fun h ↦ not_isAddPiecewiseSyndeticSet_singleton_pnat a h.isAddPiecewiseSyndeticSet

/-- No singleton `{a}` in `ℕ` is additively piecewise syndetic. -/
theorem not_isAddPiecewiseSyndeticSet_singleton_nat (a : ℕ) :
    ¬ IsAddPiecewiseSyndeticSet ({a} : Set ℕ) := by
  rw [isAddPiecewiseSyndeticSet_nat_iff_isPiecewiseSyndetic]
  intro h
  exact h.infinite (Set.finite_singleton a)

/-- No singleton `{a}` in `ℕ` is additively thick. -/
theorem not_isAddThickSet_singleton_nat (a : ℕ) : ¬ IsAddThickSet ({a} : Set ℕ) :=
  fun h ↦ not_isAddPiecewiseSyndeticSet_singleton_nat a h.isAddPiecewiseSyndeticSet

/-- No singleton `{a}` in `ℕ` is additively syndetic. -/
theorem not_isAddSyndeticSet_singleton_nat (a : ℕ) : ¬ IsAddSyndeticSet ({a} : Set ℕ) :=
  fun h ↦ not_isAddPiecewiseSyndeticSet_singleton_nat a h.isAddPiecewiseSyndeticSet

end Set

namespace Int

/-- The subset $2\mathbb{Z} = \{x \in \mathbb{Z} \mid x \bmod 2 = 0\}$ of even integers is
additively syndetic in $\mathbb{Z}$. -/
theorem isAddSyndeticSet_even : Set.IsAddSyndeticSet {x : ℤ | x % 2 = 0} := by
  rw [Set.isAddSyndeticSet_iff]
  refine ⟨{0, 1}, fun s ↦ ?_⟩
  by_cases h : s % 2 = 0
  · exact ⟨0, by simp, by simpa using h⟩
  · refine ⟨1, by simp, ?_⟩
    simp only [Set.mem_ofPred_eq]
    omega

/-- The subset $2\mathbb{Z} = \{x \in \mathbb{Z} \mid x \bmod 2 = 0\}$ of even integers is
additively piecewise syndetic in $\mathbb{Z}$. -/
theorem isAddPiecewiseSyndeticSet_even : Set.IsAddPiecewiseSyndeticSet {x : ℤ | x % 2 = 0} :=
  isAddSyndeticSet_even.isAddPiecewiseSyndeticSet

/-- The subset $2\mathbb{Z} = \{x \in \mathbb{Z} \mid x \bmod 2 = 0\}$ is not additively thick in
$\mathbb{Z}$. -/
theorem not_isAddThickSet_even : ¬ Set.IsAddThickSet {x : ℤ | x % 2 = 0} := by
  intro h
  obtain ⟨s, hs⟩ := Set.isAddThickSet_iff.mp h {0, 1}
  have h0 : (0 + s) % 2 = 0 := hs 0 (by simp)
  have h1 : (1 + s) % 2 = 0 := hs 1 (by simp)
  omega

/-- For every $k \in \mathbb{N}$, the arithmetic-progression parameter set of even integers
$\{(a, d) \in \mathbb{Z} \times \mathbb{Z} \mid \forall j \le k,\, (a + j d) \bmod 2 = 0\}$ is
additively piecewise syndetic in $\mathbb{Z} \times \mathbb{Z}$. -/
theorem isAddPiecewiseSyndeticSet_arithProg_even (k : ℕ) :
    Set.IsAddPiecewiseSyndeticSet
      {p : ℤ × ℤ | ∀ j : ℕ, j ≤ k → (p.1 + (j : ℤ) * p.2) % 2 = 0} :=
  isAddPiecewiseSyndeticSet_arithProg isAddPiecewiseSyndeticSet_even k

/-- Concrete non-vacuity witness for the Furstenberg--Glasner theorem on $\mathbb{Z}$: $2\mathbb{Z}$
is a proper, non-thick additively piecewise syndetic subset of $\mathbb{Z}$ whose $(k + 1)$-term
progression parameter set is additively piecewise syndetic in $\mathbb{Z} \times \mathbb{Z}$ for
every $k \in \mathbb{N}$. -/
theorem exists_proper_isAddPiecewiseSyndeticSet_not_isAddThickSet :
    ∃ S : Set ℤ, Set.IsAddPiecewiseSyndeticSet S ∧ S ≠ Set.univ ∧ ¬ Set.IsAddThickSet S ∧
      ∀ k : ℕ, Set.IsAddPiecewiseSyndeticSet
        {p : ℤ × ℤ | ∀ j : ℕ, j ≤ k → p.1 + (j : ℤ) * p.2 ∈ S} := by
  refine ⟨{x : ℤ | x % 2 = 0}, isAddPiecewiseSyndeticSet_even, ?_, not_isAddThickSet_even,
    fun k ↦ isAddPiecewiseSyndeticSet_arithProg isAddPiecewiseSyndeticSet_even k⟩
  intro huniv
  have h1 : (1 : ℤ) ∈ {x : ℤ | x % 2 = 0} := huniv ▸ Set.mem_univ 1
  simp only [Set.mem_ofPred_eq] at h1
  omega

/-- Hypothesis-sharpness witness on $\mathbb{Z}$: the singleton $\{0\} \subseteq \mathbb{Z}$ is not
additively piecewise syndetic in $\mathbb{Z}$. -/
theorem not_isAddPiecewiseSyndeticSet_singleton_zero :
    ¬ Set.IsAddPiecewiseSyndeticSet ({0} : Set ℤ) := by
  intro h
  obtain ⟨F, hF, hW⟩ := Set.isAddPiecewiseSyndeticSet_iff.mp h
  let lo : ℤ := F.min' hF
  let hi : ℤ := F.max' hF
  obtain ⟨s, hs⟩ := Set.isAddThickSet_iff.mp hW {0, hi - lo + 1}
  have hs0 := hs 0 (by simp)
  have hs1 := hs (hi - lo + 1) (by simp)
  rcases Set.mem_iUnion₂.mp hs0 with ⟨t₁, ht₁F, ht₁⟩
  rcases Set.mem_iUnion₂.mp hs1 with ⟨t₂, ht₂F, ht₂⟩
  have heq1 : t₁ + (0 + s) = 0 :=
    Set.mem_singleton_iff.mp (Set.mem_leftAddPreimageSet_iff.mp ht₁)
  have heq2 : t₂ + (hi - lo + 1 + s) = 0 :=
    Set.mem_singleton_iff.mp (Set.mem_leftAddPreimageSet_iff.mp ht₂)
  have hhi1 : t₁ ≤ hi := F.le_max' t₁ ht₁F
  have hlo2 : lo ≤ t₂ := F.min'_le t₂ ht₂F
  omega

end Int

end ConcreteWitnesses
