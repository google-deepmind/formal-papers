module

public import PaperLib.Order.BooleanAlgebra.FreeProduct
public import Mathlib.SetTheory.Cardinal.Aleph

import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Boolean Cardinal Invariants, Rothberger Gaps, and Standard Lean axioms Relations

This module develops the cardinal invariants of infinite Boolean algebras — the partition number
`BooleanAlgebra.partitionNumber` ($\mathfrak{a}(B)$), pseudointersection number
`BooleanAlgebra.pseudointersectionNumber` ($\mathfrak{p}(B)$), splitting number
`BooleanAlgebra.splittingNumber` ($\mathfrak{s}(B)$), and Rothberger gap number
`BooleanAlgebra.rothbergerGapNumber` ($\mathfrak{b}(B)$) — together with Monk's Problem 8,
finite/degenerate zero characterizations, order-isomorphism invariance, inequalities (under standard
Lean axioms),
countable atomless evaluations, and Rothberger-gap separation witnesses.

Free-product identities and Jardón's lower bound for $\mathfrak{a}(A \oplus B)$ are developed on top
of this module in `PaperLib.Order.BooleanAlgebra.ProductInvariants`.

## Main declarations

- `BooleanAlgebra.IsDisjointFamily`, `BooleanAlgebra.IsPartition`,
  `BooleanAlgebra.IsCenteredFamily`, `BooleanAlgebra.IsPseudointersection`,
  `BooleanAlgebra.HasPseudointersection`, `BooleanAlgebra.IsSplittingFamily`,
  `BooleanAlgebra.IsRothbergerGap`, `BooleanAlgebra.HasRothbergerGap`: core combinatorial
  families and Rothberger gaps on Boolean algebras.
- `BooleanAlgebra.partitionNumber`, `BooleanAlgebra.pseudointersectionNumber`,
  `BooleanAlgebra.splittingNumber`, `BooleanAlgebra.rothbergerGapNumber`,
  `BooleanAlgebra.MonkFreeProductPartitionProblem`: Boolean cardinal invariants and Monk's
  Problem 8.
- `OrderIso.lift_partitionNumber_eq`, `OrderIso.lift_pseudointersectionNumber_eq`,
  `OrderIso.lift_splittingNumber_eq`, `OrderIso.lift_rothbergerGapNumber_eq`: cross-universe
  order-isomorphism invariance of all four invariants.
- `BooleanAlgebra.aleph0_le_pseudointersectionNumber`,
  `BooleanAlgebra.pseudointersectionNumber_le_partitionNumber`,
  `BooleanAlgebra.partitionNumber_eq_aleph0_iff_pseudointersectionNumber_eq_aleph0`,
  `BooleanAlgebra.pseudointersectionNumber_le_splittingNumber`,
  `BooleanAlgebra.hasRothbergerGap_of_aleph_one_le_partitionNumber`,
  `BooleanAlgebra.rothbergerGapNumber_le_partitionNumber`: inequalities (under standard Lean axioms)
  and Rothberger gap
  bounds.
- `BooleanAlgebra.pseudointersectionNumber_freeBooleanAlgebra_nat`,
  `BooleanAlgebra.partitionNumber_freeBooleanAlgebra_nat`,
  `BooleanAlgebra.splittingNumber_freeBooleanAlgebra_nat`,
  `BooleanAlgebra.not_hasRothbergerGap_of_complete`,
  `BooleanAlgebra.splittingNumber_set_nat_eq_zero`: countable atomless evaluations and
  separation witnesses.

## References

* Mario Jardón Santos, *A note on infinite partitions of free products of Boolean algebras*,
  arXiv:2202.13451 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

open scoped Cardinal

namespace BooleanAlgebra

/-! ### Core combinatorial predicates -/

section CorePredicates

variable {B : Type*} [BooleanAlgebra B]

/-- A subset `P : Set B` is a **disjoint family** if `⊥ ∉ P` and distinct elements of `P` are
disjoint. -/
def IsDisjointFamily (P : Set B) : Prop := (⊥ ∉ P) ∧ P.Pairwise Disjoint

lemma isDisjointFamily_def (P : Set B) :
    IsDisjointFamily P ↔ (⊥ ∉ P) ∧ P.Pairwise Disjoint := Iff.rfl

@[grind =] theorem isDisjointFamily_iff (P : Set B) :
    IsDisjointFamily P ↔ (⊥ ∉ P) ∧ P.Pairwise Disjoint := Iff.rfl

/-- Any subset of a disjoint family is a disjoint family. -/
theorem IsDisjointFamily.mono {P Q : Set B} (hQ : IsDisjointFamily Q) (hPQ : P ⊆ Q) :
    IsDisjointFamily P :=
  ⟨fun hbot ↦ hQ.1 (hPQ hbot), hQ.2.mono hPQ⟩

/-- A subset `P : Set B` is a **partition** of `B` if it is a disjoint family and every nonzero
element of `B` meets some member of `P`. -/
def IsPartition (P : Set B) : Prop :=
  IsDisjointFamily P ∧ ∀ x : B, x ≠ ⊥ → ∃ a ∈ P, ¬ Disjoint a x

lemma isPartition_def (P : Set B) :
    IsPartition P ↔ IsDisjointFamily P ∧ ∀ x : B, x ≠ ⊥ → ∃ a ∈ P, ¬ Disjoint a x := Iff.rfl

@[grind =] theorem isPartition_iff (P : Set B) :
    IsPartition P ↔ IsDisjointFamily P ∧ ∀ x : B, x ≠ ⊥ → ∃ a ∈ P, ¬ Disjoint a x := Iff.rfl

/-- A disjoint family is a partition if and only if it is maximal among disjoint families in `B`. -/
theorem isPartition_iff_maximal_disjoint {P : Set B} :
    IsPartition P ↔ IsDisjointFamily P ∧ ∀ Q : Set B, IsDisjointFamily Q → P ⊆ Q → Q = P := by
  refine ⟨fun hP ↦ ⟨hP.1, fun Q hQ hPQ ↦ Set.Subset.antisymm (fun x hxQ ↦ ?_) hPQ⟩,
    fun ⟨hP, hmax⟩ ↦ ⟨hP, fun x hx ↦ ?_⟩⟩
  · by_contra hxP
    have hxbot : x ≠ ⊥ := fun hbot ↦ hQ.1 (hbot ▸ hxQ)
    obtain ⟨a, haP, hax⟩ := hP.2 x hxbot
    exact hax (hQ.2 (hPQ haP) hxQ (fun heq ↦ hxP (heq ▸ haP)))
  · by_contra hdisj
    push Not at hdisj
    have hins : IsDisjointFamily (insert x P) := by
      refine ⟨?_, ?_⟩
      · simp only [Set.mem_insert_iff, not_or]
        exact ⟨hx.symm, hP.1⟩
      · rw [Set.pairwise_insert_of_symm]
        exact ⟨hP.2, fun a ha _ ↦ (hdisj a ha).symm⟩
    have heq := hmax (insert x P) hins (Set.subset_insert x P)
    have hxP : x ∈ P := heq ▸ Set.mem_insert x P
    exact hx (disjoint_self.mp (hdisj x hxP))

/-- A subset `F : Set B` is a **centered family** if `⊥ ∉ F` and every nonempty finite subset of
`F` has nonzero meet. -/
def IsCenteredFamily (F : Set B) : Prop :=
  (⊥ ∉ F) ∧ ∀ G : Finset B, (G : Set B) ⊆ F → G.Nonempty → G.inf id ≠ ⊥

lemma isCenteredFamily_def (F : Set B) : IsCenteredFamily F ↔
    (⊥ ∉ F) ∧ ∀ G : Finset B, (G : Set B) ⊆ F → G.Nonempty → G.inf id ≠ ⊥ := Iff.rfl

@[grind =] theorem isCenteredFamily_iff (F : Set B) : IsCenteredFamily F ↔
    (⊥ ∉ F) ∧ ∀ G : Finset B, (G : Set B) ⊆ F → G.Nonempty → G.inf id ≠ ⊥ := Iff.rfl

/-- In a nontrivial Boolean algebra, `F` is centered if and only if every finite subset of `F`
(including `∅`) has nonzero meet. -/
theorem isCenteredFamily_iff_forall_finset [Nontrivial B] {F : Set B} :
    IsCenteredFamily F ↔ ∀ G : Finset B, (G : Set B) ⊆ F → G.inf id ≠ ⊥ := by
  refine ⟨fun hF G hGF ↦ ?_, fun h ↦ ⟨fun hbot ↦ ?_, fun G hGF _ ↦ h G hGF⟩⟩
  · rcases G.eq_empty_or_nonempty with rfl | hG
    · simp [top_ne_bot]
    · exact hF.2 G hGF hG
  · have hbot' : ({⊥} : Set B) ⊆ F := Set.singleton_subset_iff.mpr hbot
    exact h {⊥} (by simpa using hbot') (by simp)

/-- Any subset of a centered family is a centered family. -/
theorem IsCenteredFamily.mono {F₁ F₂ : Set B} (hF₂ : IsCenteredFamily F₂) (hsub : F₁ ⊆ F₂) :
    IsCenteredFamily F₁ :=
  ⟨fun hbot ↦ hF₂.1 (hsub hbot), fun G hGF hG ↦ hF₂.2 G (hGF.trans hsub) hG⟩

/-- Every subset of a proper order filter is a centered family. -/
theorem IsCenteredFamily.of_mem_filter {P : Order.PFilter B} (hP : P.IsProper)
    {F : Set B} (hFP : F ⊆ P) : IsCenteredFamily F := by
  have hbotP : (⊥ : B) ∉ P := Order.PFilter.isProper_iff_bot_notMem.mp hP
  refine ⟨fun hbot ↦ hbotP (hFP hbot), fun G hGF hG hinf ↦ hbotP ?_⟩
  have hmem : ∀ G : Finset B, (G : Set B) ⊆ P → G.Nonempty → G.inf id ∈ P := by
    intro G hGP hGn; classical
    induction G using Finset.induction_on with
    | empty => exact False.elim (Finset.not_nonempty_empty hGn)
    | @insert a s _ ih =>
      rcases s.eq_empty_or_nonempty with rfl | hs
      · simpa using hGP (Finset.mem_coe.mpr (Finset.mem_singleton_self a))
      · rw [Finset.inf_insert]
        exact P.inf_mem (hGP (Finset.mem_coe.mpr (Finset.mem_insert_self a s)))
          (ih (fun x hx ↦ hGP (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx))) hs)
  rw [← hinf]; exact hmem G (hGF.trans hFP) hG

/-- An element `x : B` is a **pseudointersection** of `F : Set B` if `x ≠ ⊥` and `x ≤ a` for all
`a ∈ F`. -/
def IsPseudointersection (F : Set B) (x : B) : Prop := x ≠ ⊥ ∧ ∀ a ∈ F, x ≤ a

lemma isPseudointersection_def (F : Set B) (x : B) :
    IsPseudointersection F x ↔ x ≠ ⊥ ∧ ∀ a ∈ F, x ≤ a := Iff.rfl

@[grind =] theorem isPseudointersection_iff (F : Set B) (x : B) :
    IsPseudointersection F x ↔ x ≠ ⊥ ∧ ∀ a ∈ F, x ≤ a := Iff.rfl

/-- A family `F : Set B` **has a pseudointersection** if some nonzero element lies below every
member of `F`. -/
def HasPseudointersection (F : Set B) : Prop := ∃ x : B, IsPseudointersection F x

lemma hasPseudointersection_def (F : Set B) :
    HasPseudointersection F ↔ ∃ x : B, IsPseudointersection F x := Iff.rfl

@[grind =] theorem hasPseudointersection_iff (F : Set B) :
    HasPseudointersection F ↔ ∃ x : B, IsPseudointersection F x := Iff.rfl

/-- A subset `S : Set B` is a **splitting family** if `⊥ ∉ S` and every nonzero `x : B` is split
by some `y ∈ S` (`x ⊓ y ≠ ⊥` and `x ⊓ yᶜ ≠ ⊥`). -/
def IsSplittingFamily (S : Set B) : Prop :=
  (⊥ ∉ S) ∧ ∀ x : B, x ≠ ⊥ → ∃ y ∈ S, x ⊓ y ≠ ⊥ ∧ x ⊓ yᶜ ≠ ⊥

lemma isSplittingFamily_def (S : Set B) :
    IsSplittingFamily S ↔
      (⊥ ∉ S) ∧ ∀ x : B, x ≠ ⊥ → ∃ y ∈ S, x ⊓ y ≠ ⊥ ∧ x ⊓ yᶜ ≠ ⊥ := Iff.rfl

@[grind =] theorem isSplittingFamily_iff (S : Set B) :
    IsSplittingFamily S ↔
      (⊥ ∉ S) ∧ ∀ x : B, x ≠ ⊥ → ∃ y ∈ S, x ⊓ y ≠ ⊥ ∧ x ⊓ yᶜ ≠ ⊥ := Iff.rfl

end CorePredicates

section GapPredicates

variable {B : Type u} [BooleanAlgebra B]

/-- A pair `(𝒜, ℬ)` of subsets of `B \ {⊥}` is a **Rothberger gap** in `B` if `#𝒜 = ℵ₀`,
`ℬ` is nonempty, `a` and `b` are disjoint for all `a ∈ 𝒜` and `b ∈ ℬ`, and no nonzero `c : B`
simultaneously lies above all of `ℬ` and is disjoint from all of `𝒜`. -/
def IsRothbergerGap (𝒜 ℬ : Set B) : Prop :=
  (⊥ ∉ 𝒜) ∧ (⊥ ∉ ℬ) ∧ #𝒜 = ℵ₀ ∧ ℬ.Nonempty ∧
    (∀ a ∈ 𝒜, ∀ b ∈ ℬ, Disjoint a b) ∧
    ¬ ∃ c : B, c ≠ ⊥ ∧ (∀ a ∈ 𝒜, Disjoint a c) ∧ ∀ b ∈ ℬ, b ≤ c

lemma isRothbergerGap_def (𝒜 ℬ : Set B) : IsRothbergerGap 𝒜 ℬ ↔
    (⊥ ∉ 𝒜) ∧ (⊥ ∉ ℬ) ∧ #𝒜 = ℵ₀ ∧ ℬ.Nonempty ∧ (∀ a ∈ 𝒜, ∀ b ∈ ℬ, Disjoint a b) ∧
      ¬ ∃ c : B, c ≠ ⊥ ∧ (∀ a ∈ 𝒜, Disjoint a c) ∧ ∀ b ∈ ℬ, b ≤ c := Iff.rfl

@[grind =] theorem isRothbergerGap_iff (𝒜 ℬ : Set B) : IsRothbergerGap 𝒜 ℬ ↔
    (⊥ ∉ 𝒜) ∧ (⊥ ∉ ℬ) ∧ #𝒜 = ℵ₀ ∧ ℬ.Nonempty ∧ (∀ a ∈ 𝒜, ∀ b ∈ ℬ, Disjoint a b) ∧
      ¬ ∃ c : B, c ≠ ⊥ ∧ (∀ a ∈ 𝒜, Disjoint a c) ∧ ∀ b ∈ ℬ, b ≤ c := Iff.rfl

/-- In any Rothberger gap `(𝒜, ℬ)`, the right side `ℬ` is necessarily infinite. -/
theorem IsRothbergerGap.infinite_right {𝒜 ℬ : Set B} (hgap : IsRothbergerGap 𝒜 ℬ) :
    ℬ.Infinite := by
  intro hfin
  classical
  let G : Finset B := hfin.toFinset
  let c : B := G.sup id
  obtain ⟨b₀, hb₀⟩ := hgap.2.2.2.1
  have hc0 : c ≠ ⊥ := by
    intro hc
    have hle : b₀ ≤ c := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hb₀)
    rw [hc, le_bot_iff] at hle
    exact hgap.2.1 (hle ▸ hb₀)
  have hdisj : ∀ a ∈ 𝒜, Disjoint a c := fun a ha ↦
    Finset.disjoint_sup_right.mpr fun b hb ↦ hgap.2.2.2.2.1 a ha b (hfin.mem_toFinset.mp hb)
  have hle : ∀ b ∈ ℬ, b ≤ c := fun b hb ↦
    Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hb)
  exact hgap.2.2.2.2.2 ⟨c, hc0, hdisj, hle⟩

variable (B) in
/-- A Boolean algebra `B` **has a Rothberger gap** if there exist subsets `𝒜, ℬ : Set B` forming a
Rothberger gap in `B`. -/
def HasRothbergerGap : Prop := ∃ 𝒜 ℬ : Set B, IsRothbergerGap 𝒜 ℬ

lemma hasRothbergerGap_def :
    HasRothbergerGap B ↔ ∃ 𝒜 ℬ : Set B, IsRothbergerGap 𝒜 ℬ := Iff.rfl

@[grind =] theorem hasRothbergerGap_iff :
    HasRothbergerGap B ↔ ∃ 𝒜 ℬ : Set B, IsRothbergerGap 𝒜 ℬ := Iff.rfl

end GapPredicates

/-! ### Cardinal invariants and Monk's Problem 8 -/

section InvariantDefinitions

variable (B : Type u) [BooleanAlgebra B]

/-- The **partition number** $\mathfrak{a}(B)$: the minimum cardinality of an infinite partition
of `B` (defaulting to `0` if `B` is finite). -/
noncomputable def partitionNumber : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∃ P : Set B, IsPartition P ∧ P.Infinite ∧ #P = κ}

lemma partitionNumber_def :
    partitionNumber B =
      sInf {κ : Cardinal.{u} | ∃ P : Set B, IsPartition P ∧ P.Infinite ∧ #P = κ} := rfl

/-- The **pseudointersection number** $\mathfrak{p}(B)$: the minimum cardinality of a centered
family in `B` having no pseudointersection (defaulting to `0` if `B` is finite). -/
noncomputable def pseudointersectionNumber : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∃ F : Set B, IsCenteredFamily F ∧ ¬ HasPseudointersection F ∧ #F = κ}

lemma pseudointersectionNumber_def :
    pseudointersectionNumber B =
      sInf {κ : Cardinal.{u} |
        ∃ F : Set B, IsCenteredFamily F ∧ ¬ HasPseudointersection F ∧ #F = κ} := rfl

/-- The **splitting number** $\mathfrak{s}(B)$: the minimum cardinality of a splitting family in
`B` (defaulting to `0` if `B` admits no splitting family, e.g. when `B` is not atomless). -/
noncomputable def splittingNumber : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∃ S : Set B, IsSplittingFamily S ∧ #S = κ}

lemma splittingNumber_def :
    splittingNumber B = sInf {κ : Cardinal.{u} | ∃ S : Set B, IsSplittingFamily S ∧ #S = κ} := rfl

/-- The **Rothberger gap number** $\mathfrak{b}(B)$: the minimum right-side cardinality `#ℬ` of
a Rothberger gap `(𝒜, ℬ)` in `B` (defaulting to `0` if `¬ HasRothbergerGap B`). -/
noncomputable def rothbergerGapNumber : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∃ 𝒜 ℬ : Set B, IsRothbergerGap 𝒜 ℬ ∧ #ℬ = κ}

lemma rothbergerGapNumber_def :
    rothbergerGapNumber B =
      sInf {κ : Cardinal.{u} | ∃ 𝒜 ℬ : Set B, IsRothbergerGap 𝒜 ℬ ∧ #ℬ = κ} := rfl

end InvariantDefinitions

/-- **Monk's Problem 8**: asks whether $\mathfrak{a}(A \oplus B) = \min(\mathfrak{a}(A),
\mathfrak{a}(B))$ holds for every pair of infinite Boolean algebras `A` and `B`. -/
def MonkFreeProductPartitionProblem : Prop :=
  ∀ (A B : Type u) [BooleanAlgebra A] [BooleanAlgebra B] [Infinite A] [Infinite B],
    partitionNumber (FreeProduct A B) = min (partitionNumber A) (partitionNumber B)

lemma monkFreeProductPartitionProblem_def :
    MonkFreeProductPartitionProblem.{u} ↔
      ∀ (A B : Type u) [BooleanAlgebra A] [BooleanAlgebra B] [Infinite A] [Infinite B],
        partitionNumber (FreeProduct A B) = min (partitionNumber A) (partitionNumber B) := Iff.rfl

/-! ### Witness upper bounds and degenerate zero guards -/

section WitnessUpperBoundsAndGuards

variable {B : Type u} [BooleanAlgebra B]

/-- Any infinite partition `P` of `B` bounds `partitionNumber B ≤ #P`. -/
theorem partitionNumber_le_of_isPartition {P : Set B} (hP : IsPartition P) (hinf : P.Infinite) :
    partitionNumber B ≤ #P := by rw [partitionNumber_def]; exact csInf_le' ⟨P, hP, hinf, rfl⟩

/-- Any centered family `F` without a pseudointersection bounds
`pseudointersectionNumber B ≤ #F`. -/
theorem pseudointersectionNumber_le_of_isCenteredFamily {F : Set B} (hF : IsCenteredFamily F)
    (hno : ¬ HasPseudointersection F) : pseudointersectionNumber B ≤ #F := by
  rw [pseudointersectionNumber_def]; exact csInf_le' ⟨F, hF, hno, rfl⟩

/-- Any centered family strictly smaller than `pseudointersectionNumber B` admits a
pseudointersection. -/
theorem hasPseudointersection_of_card_lt {F : Set B} (hF : IsCenteredFamily F)
    (hcard : #F < pseudointersectionNumber B) : HasPseudointersection F := by
  by_contra hno; exact hcard.not_ge (pseudointersectionNumber_le_of_isCenteredFamily hF hno)

/-- Any splitting family `S` in `B` bounds `splittingNumber B ≤ #S`. -/
theorem splittingNumber_le_of_isSplittingFamily {S : Set B} (hS : IsSplittingFamily S) :
    splittingNumber B ≤ #S := by rw [splittingNumber_def]; exact csInf_le' ⟨S, hS, rfl⟩

/-- Any Rothberger gap `(𝒜, ℬ)` in `B` bounds `rothbergerGapNumber B ≤ #ℬ`. -/
theorem rothbergerGapNumber_le_of_isRothbergerGap {𝒜 ℬ : Set B} (hgap : IsRothbergerGap 𝒜 ℬ) :
    rothbergerGapNumber B ≤ #ℬ := by rw [rothbergerGapNumber_def]; exact csInf_le' ⟨𝒜, ℬ, hgap, rfl⟩

/-- On any finite Boolean algebra, `partitionNumber B = 0`. -/
theorem partitionNumber_eq_zero_of_finite [Finite B] : partitionNumber B = 0 := by
  have hemp : {κ : Cardinal.{u} | ∃ P : Set B, IsPartition P ∧ P.Infinite ∧ #P = κ} = ∅ := by
    ext κ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    exact fun _ _ hPinf _ ↦ hPinf (Set.toFinite _)
  rw [partitionNumber_def, hemp, Cardinal.sInf_empty]

/-- Positive `partitionNumber B` implies `Infinite B`. -/
theorem infinite_of_zero_lt_partitionNumber (h : 0 < partitionNumber B) : Infinite B := by
  by_contra hfin; rw [not_infinite_iff_finite] at hfin
  rw [partitionNumber_eq_zero_of_finite] at h; exact (lt_irrefl (0 : Cardinal.{u})) h

/-- On any finite Boolean algebra, `pseudointersectionNumber B = 0`. -/
theorem pseudointersectionNumber_eq_zero_of_finite [Finite B] :
    pseudointersectionNumber B = 0 := by
  rcases subsingleton_or_nontrivial B with hsub | hnontriv
  · have hmem : (0 : Cardinal.{u}) ∈
        {κ : Cardinal.{u} |
          ∃ F : Set B, IsCenteredFamily F ∧ ¬ HasPseudointersection F ∧ #F = κ} := by
      refine ⟨∅, ⟨Set.notMem_empty ⊥, fun G hG hGn ↦ ?_⟩, ?_, Cardinal.mk_eq_zero _⟩
      · obtain ⟨a, ha⟩ := hGn; exact False.elim (hG (Finset.mem_coe.mpr ha))
      · rintro ⟨x, hx0, -⟩; exact hx0 (Subsingleton.elim x ⊥)
    rw [pseudointersectionNumber_def]; exact le_bot_iff.mp (csInf_le' hmem)
  · have hemp : {κ : Cardinal.{u} |
        ∃ F : Set B, IsCenteredFamily F ∧ ¬ HasPseudointersection F ∧ #F = κ} = ∅ := by
      ext κ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro F hF hno _; apply hno
      rcases F.eq_empty_or_nonempty with rfl | hFne
      · exact ⟨⊤, top_ne_bot, fun _ h ↦ False.elim h⟩
      · have hfin : F.Finite := Set.toFinite F; classical
        let G : Finset B := hfin.toFinset
        have hGn : G.Nonempty := by obtain ⟨a, ha⟩ := hFne; exact ⟨a, hfin.mem_toFinset.mpr ha⟩
        exact ⟨G.inf id, hF.2 G (fun x hx ↦ hfin.mem_toFinset.mp (Finset.mem_coe.mp hx)) hGn,
          fun a ha ↦ Finset.inf_le (hfin.mem_toFinset.mpr ha)⟩
    rw [pseudointersectionNumber_def, hemp, Cardinal.sInf_empty]

/-- Positive `pseudointersectionNumber B` implies `Infinite B`. -/
theorem infinite_of_zero_lt_pseudointersectionNumber (h : 0 < pseudointersectionNumber B) :
    Infinite B := by
  by_contra hfin; rw [not_infinite_iff_finite] at hfin
  rw [pseudointersectionNumber_eq_zero_of_finite] at h; exact (lt_irrefl (0 : Cardinal.{u})) h

/-- Any non-atomless Boolean algebra has `splittingNumber B = 0`. -/
theorem splittingNumber_eq_zero_of_not_isAtomless (hnot : ¬ IsAtomless B) :
    splittingNumber B = 0 := by
  have hatom : ∃ a : B, IsAtom a := by
    by_contra hno; apply hnot; refine ⟨fun a ha ↦ ?_⟩; by_contra hlt
    exact hno ⟨a, ha.ne', fun b hba ↦ by_contra fun hb0 ↦ hlt ⟨b, bot_lt_iff_ne_bot.mpr hb0, hba⟩⟩
  obtain ⟨a, ha⟩ := hatom
  have hemp : {κ : Cardinal.{u} | ∃ S : Set B, IsSplittingFamily S ∧ #S = κ} = ∅ := by
    ext κ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro S hS _; obtain ⟨y, -, h1, h2⟩ := hS.2 a ha.ne_bot
    rcases (isAtom_iff_le_or_disjoint.mp ha).2 y with hay | hdisj
    · exact h2 (disjoint_iff.mp (disjoint_compl_right.mono_left hay))
    · exact h1 (disjoint_iff.mp hdisj)
  rw [splittingNumber_def, hemp, Cardinal.sInf_empty]

/-- Positive `splittingNumber B` implies `IsAtomless B`. -/
theorem isAtomless_of_zero_lt_splittingNumber (h : 0 < splittingNumber B) : IsAtomless B := by
  by_contra hnot; rw [splittingNumber_eq_zero_of_not_isAtomless hnot] at h
  exact (lt_irrefl (0 : Cardinal.{u})) h

/-- When `B` has no Rothberger gap, `rothbergerGapNumber B = 0`. -/
theorem rothbergerGapNumber_eq_zero_of_not_hasRothbergerGap (hnot : ¬ HasRothbergerGap B) :
    rothbergerGapNumber B = 0 := by
  have hemp : {κ : Cardinal.{u} | ∃ 𝒜 ℬ : Set B, IsRothbergerGap 𝒜 ℬ ∧ #ℬ = κ} = ∅ := by
    ext κ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    exact fun 𝒜 ℬ h _ ↦ hnot ⟨𝒜, ℬ, h⟩
  rw [rothbergerGapNumber_def, hemp, Cardinal.sInf_empty]

/-- Positive `rothbergerGapNumber B` implies `HasRothbergerGap B`. -/
theorem hasRothbergerGap_of_zero_lt_rothbergerGapNumber (h : 0 < rothbergerGapNumber B) :
    HasRothbergerGap B := by
  by_contra hnot; rw [rothbergerGapNumber_eq_zero_of_not_hasRothbergerGap hnot] at h
  exact (lt_irrefl (0 : Cardinal.{u})) h

end WitnessUpperBoundsAndGuards

end BooleanAlgebra

/-! ### Order-isomorphism invariance -/

namespace OrderIso

section CrossUniverse

variable {A : Type u} {B : Type v} [BooleanAlgebra A] [BooleanAlgebra B]

private lemma map_eq_bot_iff (e : A ≃o B) {a : A} : e a = ⊥ ↔ a = ⊥ :=
  ⟨fun h ↦ e.injective (h.trans (map_bot e).symm), fun h ↦ h ▸ map_bot e⟩

private lemma disjoint_map_iff (e : A ≃o B) {a₁ a₂ : A} :
    Disjoint (e a₁) (e a₂) ↔ Disjoint a₁ a₂ := by
  rw [disjoint_iff, disjoint_iff, ← map_inf, map_eq_bot_iff]

/-- An order isomorphism preserves `IsDisjointFamily` under set image. -/
@[simp, grind =] theorem isDisjointFamily_image (e : A ≃o B) {P : Set A} :
    BooleanAlgebra.IsDisjointFamily (e '' P) ↔ BooleanAlgebra.IsDisjointFamily P := by
  rw [BooleanAlgebra.isDisjointFamily_iff, BooleanAlgebra.isDisjointFamily_iff]
  refine and_congr ?_ ?_
  · exact ⟨fun h hbot ↦ h ⟨⊥, hbot, map_bot e⟩,
      by rintro h ⟨a, ha, ha0⟩; exact h ((map_eq_bot_iff e).mp ha0 ▸ ha)⟩
  · constructor
    · intro h a ha b hb hab
      exact (disjoint_map_iff e).mp (h ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (fun heq ↦ hab (e.injective heq)))
    · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      exact (disjoint_map_iff e).mpr (h ha hb (fun heq ↦ hab (congrArg e heq)))

/-- An order isomorphism preserves `IsPartition` under set image. -/
@[simp, grind =] theorem isPartition_image (e : A ≃o B) {P : Set A} :
    BooleanAlgebra.IsPartition (e '' P) ↔ BooleanAlgebra.IsPartition P := by
  rw [BooleanAlgebra.isPartition_iff, BooleanAlgebra.isPartition_iff, isDisjointFamily_image]
  refine and_congr_right fun _ ↦ ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
  · obtain ⟨_, ⟨a, haP, rfl⟩, hdisj⟩ := h (e x) (mt (map_eq_bot_iff e).mp hx)
    exact ⟨a, haP, fun hd ↦ hdisj ((disjoint_map_iff e).mpr hd)⟩
  · obtain ⟨a, haP, hdisj⟩ := h (e.symm y) (fun h0 ↦ hy (by simpa using congrArg e h0))
    refine ⟨e a, ⟨a, haP, rfl⟩, fun hd ↦ hdisj ?_⟩
    rw [← e.symm_apply_apply a]
    exact (disjoint_map_iff e.symm).mpr (by simpa using hd)

/-- An order isomorphism preserves `IsCenteredFamily` under set image. -/
@[simp, grind =] theorem isCenteredFamily_image (e : A ≃o B) {F : Set A} :
    BooleanAlgebra.IsCenteredFamily (e '' F) ↔ BooleanAlgebra.IsCenteredFamily F := by
  rw [BooleanAlgebra.isCenteredFamily_iff, BooleanAlgebra.isCenteredFamily_iff]
  refine ⟨fun ⟨hbot, hfin⟩ ↦ ⟨fun h0 ↦ hbot ⟨⊥, h0, map_bot e⟩, fun G hGF hG hinf ↦ ?_⟩,
    fun ⟨hbot, hfin⟩ ↦ ⟨by rintro ⟨a, ha, ha0⟩; exact hbot ((map_eq_bot_iff e).mp ha0 ▸ ha),
      fun G hGF hG hinf ↦ ?_⟩⟩
  · let G' : Finset B := G.map e.toEquiv.toEmbedding
    have hG'F : (G' : Set B) ⊆ e '' F := by
      intro b hb
      obtain ⟨a, haG, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
      exact ⟨a, hGF haG, rfl⟩
    have hG'n : G'.Nonempty := by
      obtain ⟨a, ha⟩ := hG
      exact ⟨e a, Finset.mem_map.mpr ⟨a, ha, rfl⟩⟩
    apply hfin G' hG'F hG'n
    have hinf_eq : G'.inf id = e (G.inf id) := by
      change (G.map e.toEquiv.toEmbedding).inf id = e (G.inf id)
      rw [Finset.inf_map, map_finset_inf]
      rfl
    rw [hinf_eq, hinf, map_bot]
  · classical
    choose pre hpreF hpreEq using fun b : G ↦ hGF b.property
    let G' : Finset A := G.attach.image pre
    have hG'F : (G' : Set A) ⊆ F := by
      intro a ha
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
      exact hpreF b
    have hG'n : G'.Nonempty := by
      obtain ⟨b, hb⟩ := hG
      exact ⟨pre ⟨b, hb⟩, Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_attach G _, rfl⟩⟩
    apply hfin G' hG'F hG'n
    apply (map_eq_bot_iff e).mp
    rw [map_finset_inf]
    have hinf' : G'.inf (fun a ↦ e a) = G.inf id := by
      change (G.attach.image pre).inf (fun a ↦ e a) = G.inf id
      rw [Finset.inf_image]
      refine le_antisymm (Finset.le_inf fun b hb ↦ ?_) (Finset.le_inf fun b _ ↦ ?_)
      · have hle := Finset.inf_le (f := (fun a ↦ e a) ∘ pre) (Finset.mem_attach G ⟨b, hb⟩)
        simpa [Function.comp_def, hpreEq ⟨b, hb⟩] using hle
      · have hle := Finset.inf_le (f := id) b.property
        simpa [Function.comp_def, hpreEq b] using hle
    exact hinf'.trans hinf

/-- An order isomorphism preserves `HasPseudointersection` under set image. -/
@[simp, grind =] theorem hasPseudointersection_image (e : A ≃o B) {F : Set A} :
    BooleanAlgebra.HasPseudointersection (e '' F) ↔ BooleanAlgebra.HasPseudointersection F := by
  simp only [BooleanAlgebra.hasPseudointersection_iff, BooleanAlgebra.isPseudointersection_iff]
  refine ⟨fun ⟨y, hy0, hy⟩ ↦ ⟨e.symm y, fun h0 ↦ hy0 (by simpa using congrArg e h0),
    fun a ha ↦ e.symm_apply_le.mpr (hy (e a) ⟨a, ha, rfl⟩)⟩,
    fun ⟨x, hx0, hx⟩ ↦ ⟨e x, mt (map_eq_bot_iff e).mp hx0, ?_⟩⟩
  rintro _ ⟨a, ha, rfl⟩
  exact e.monotone (hx a ha)

/-- An order isomorphism preserves `IsSplittingFamily` under set image. -/
@[simp, grind =] theorem isSplittingFamily_image (e : A ≃o B) {S : Set A} :
    BooleanAlgebra.IsSplittingFamily (e '' S) ↔ BooleanAlgebra.IsSplittingFamily S := by
  rw [BooleanAlgebra.isSplittingFamily_iff, BooleanAlgebra.isSplittingFamily_iff]
  refine and_congr
    ⟨fun h h0 ↦ h ⟨⊥, h0, map_bot e⟩,
      by rintro h ⟨a, ha, ha0⟩; exact h ((map_eq_bot_iff e).mp ha0 ▸ ha)⟩
    ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
  · obtain ⟨_, ⟨s, hs, rfl⟩, h1, h2⟩ := h (e x) (mt (map_eq_bot_iff e).mp hx)
    refine ⟨s, hs, fun hc ↦ h1 ?_, fun hc ↦ h2 ?_⟩
    · rw [← map_inf, hc, map_bot]
    · rw [← map_compl', ← map_inf, hc, map_bot]
  · obtain ⟨s, hs, h1, h2⟩ := h (e.symm y) (fun h0 ↦ hy (by simpa using congrArg e h0))
    refine ⟨e s, ⟨s, hs, rfl⟩, fun hc ↦ h1 ?_, fun hc ↦ h2 ?_⟩
    · have := congrArg e.symm hc
      rwa [map_inf, e.symm_apply_apply, map_bot] at this
    · have := congrArg e.symm hc
      rwa [map_inf, map_compl', e.symm_apply_apply, map_bot] at this

/-- An order isomorphism preserves `IsRothbergerGap` under set images. -/
@[simp, grind =] theorem isRothbergerGap_image (e : A ≃o B) {𝒜 ℬ : Set A} :
    BooleanAlgebra.IsRothbergerGap (e '' 𝒜) (e '' ℬ) ↔ BooleanAlgebra.IsRothbergerGap 𝒜 ℬ := by
  rw [BooleanAlgebra.isRothbergerGap_iff, BooleanAlgebra.isRothbergerGap_iff]
  have h𝒜 : #(e '' 𝒜) = ℵ₀ ↔ #𝒜 = ℵ₀ := by
    have hcard := Cardinal.mk_image_eq_lift e 𝒜 e.injective
    have hiff : Cardinal.lift.{u} #(e '' 𝒜) = ℵ₀ ↔ Cardinal.lift.{v} #𝒜 = ℵ₀ := by rw [hcard]
    simpa only [Cardinal.lift_eq_aleph0] using hiff
  have hbotA : (⊥ : B) ∉ e '' 𝒜 ↔ (⊥ : A) ∉ 𝒜 :=
    ⟨fun h h0 ↦ h ⟨⊥, h0, map_bot e⟩,
      by rintro h ⟨a, ha, ha0⟩; exact h ((map_eq_bot_iff e).mp ha0 ▸ ha)⟩
  have hbotB : (⊥ : B) ∉ e '' ℬ ↔ (⊥ : A) ∉ ℬ :=
    ⟨fun h h0 ↦ h ⟨⊥, h0, map_bot e⟩,
      by rintro h ⟨b, hb, hb0⟩; exact h ((map_eq_bot_iff e).mp hb0 ▸ hb)⟩
  have hℬ : (e '' ℬ).Nonempty ↔ ℬ.Nonempty := Set.image_nonempty
  have hdisj : (∀ a' ∈ e '' 𝒜, ∀ b' ∈ e '' ℬ, Disjoint a' b') ↔
      (∀ a ∈ 𝒜, ∀ b ∈ ℬ, Disjoint a b) := by
    constructor
    · intro h a ha b hb
      exact (disjoint_map_iff e).mp (h (e a) ⟨a, ha, rfl⟩ (e b) ⟨b, hb, rfl⟩)
    · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact (disjoint_map_iff e).mpr (h a ha b hb)
  have hnosep : (∃ c : B, c ≠ ⊥ ∧ (∀ a' ∈ e '' 𝒜, Disjoint a' c) ∧ ∀ b' ∈ e '' ℬ, b' ≤ c) ↔
      (∃ c : A, c ≠ ⊥ ∧ (∀ a ∈ 𝒜, Disjoint a c) ∧ ∀ b ∈ ℬ, b ≤ c) := by
    constructor
    · rintro ⟨c, hc0, hca, hcb⟩
      refine ⟨e.symm c, fun h0 ↦ hc0 (by simpa using congrArg e h0), fun a ha ↦ ?_,
        fun b hb ↦ e.le_symm_apply.mpr (hcb (e b) ⟨b, hb, rfl⟩)⟩
      have hd := hca (e a) ⟨a, ha, rfl⟩
      rw [← e.symm_apply_apply a]
      exact (disjoint_map_iff e.symm).mpr (by simpa using hd)
    · rintro ⟨c, hc0, hca, hcb⟩
      refine ⟨e c, mt (map_eq_bot_iff e).mp hc0, ?_, ?_⟩
      · rintro _ ⟨a, ha, rfl⟩
        exact (disjoint_map_iff e).mpr (hca a ha)
      · rintro _ ⟨b, hb, rfl⟩
        exact e.monotone (hcb b hb)
  rw [hbotA, hbotB, h𝒜, hℬ, hdisj, not_congr hnosep]

/-- Existence of a Rothberger gap is invariant under order isomorphisms. -/
theorem hasRothbergerGap_iff (e : A ≃o B) :
    BooleanAlgebra.HasRothbergerGap A ↔ BooleanAlgebra.HasRothbergerGap B := by
  constructor
  · rintro ⟨𝒜, ℬ, h⟩
    exact ⟨e '' 𝒜, e '' ℬ, (isRothbergerGap_image e).mpr h⟩
  · rintro ⟨𝒜, ℬ, h⟩
    exact ⟨e.symm '' 𝒜, e.symm '' ℬ, (isRothbergerGap_image e.symm).mpr h⟩

private lemma lift_sInf_eq_lift_sInf {SA : Set Cardinal.{u}} {SB : Set Cardinal.{v}}
    (h1 : ∀ κ ∈ SA, ∃ μ ∈ SB, Cardinal.lift.{v} κ = Cardinal.lift.{u} μ)
    (h2 : ∀ μ ∈ SB, ∃ κ ∈ SA, Cardinal.lift.{u} μ = Cardinal.lift.{v} κ) :
    Cardinal.lift.{v} (sInf SA) = Cardinal.lift.{u} (sInf SB) := by
  rw [Cardinal.lift_sInf, Cardinal.lift_sInf]
  congr 1
  ext x
  constructor
  · rintro ⟨κ, hκ, rfl⟩
    obtain ⟨μ, hμ, heq⟩ := h1 κ hκ
    exact ⟨μ, hμ, heq.symm⟩
  · rintro ⟨μ, hμ, rfl⟩
    obtain ⟨κ, hκ, heq⟩ := h2 μ hμ
    exact ⟨κ, hκ, heq.symm⟩

/-- Cross-universe order-isomorphism invariance of `BooleanAlgebra.partitionNumber`. -/
theorem lift_partitionNumber_eq (e : A ≃o B) :
    Cardinal.lift.{v} (BooleanAlgebra.partitionNumber A) =
      Cardinal.lift.{u} (BooleanAlgebra.partitionNumber B) := by
  rw [BooleanAlgebra.partitionNumber_def, BooleanAlgebra.partitionNumber_def]
  refine lift_sInf_eq_lift_sInf ?_ ?_
  · rintro _ ⟨P, hP, hPinf, rfl⟩
    exact ⟨#(e '' P), ⟨e '' P, (isPartition_image e).mpr hP,
      hPinf.image e.injective.injOn, rfl⟩, (Cardinal.mk_image_eq_lift e P e.injective).symm⟩
  · rintro _ ⟨Q, hQ, hQinf, rfl⟩
    exact ⟨#(e.symm '' Q), ⟨e.symm '' Q, (isPartition_image e.symm).mpr hQ,
      hQinf.image e.symm.injective.injOn, rfl⟩,
      (Cardinal.mk_image_eq_lift e.symm Q e.symm.injective).symm⟩

/-- Cross-universe order-isomorphism invariance of `BooleanAlgebra.pseudointersectionNumber`. -/
theorem lift_pseudointersectionNumber_eq (e : A ≃o B) :
    Cardinal.lift.{v} (BooleanAlgebra.pseudointersectionNumber A) =
      Cardinal.lift.{u} (BooleanAlgebra.pseudointersectionNumber B) := by
  rw [BooleanAlgebra.pseudointersectionNumber_def, BooleanAlgebra.pseudointersectionNumber_def]
  refine lift_sInf_eq_lift_sInf ?_ ?_
  · rintro _ ⟨F, hF, hno, rfl⟩
    exact ⟨#(e '' F), ⟨e '' F, (isCenteredFamily_image e).mpr hF,
      mt (hasPseudointersection_image e).mp hno, rfl⟩,
      (Cardinal.mk_image_eq_lift e F e.injective).symm⟩
  · rintro _ ⟨F, hF, hno, rfl⟩
    exact ⟨#(e.symm '' F), ⟨e.symm '' F, (isCenteredFamily_image e.symm).mpr hF,
      mt (hasPseudointersection_image e.symm).mp hno, rfl⟩,
      (Cardinal.mk_image_eq_lift e.symm F e.symm.injective).symm⟩

/-- Cross-universe order-isomorphism invariance of `BooleanAlgebra.splittingNumber`. -/
theorem lift_splittingNumber_eq (e : A ≃o B) :
    Cardinal.lift.{v} (BooleanAlgebra.splittingNumber A) =
      Cardinal.lift.{u} (BooleanAlgebra.splittingNumber B) := by
  rw [BooleanAlgebra.splittingNumber_def, BooleanAlgebra.splittingNumber_def]
  refine lift_sInf_eq_lift_sInf ?_ ?_
  · rintro _ ⟨S, hS, rfl⟩
    exact ⟨#(e '' S), ⟨e '' S, (isSplittingFamily_image e).mpr hS, rfl⟩,
      (Cardinal.mk_image_eq_lift e S e.injective).symm⟩
  · rintro _ ⟨S, hS, rfl⟩
    exact ⟨#(e.symm '' S), ⟨e.symm '' S, (isSplittingFamily_image e.symm).mpr hS, rfl⟩,
      (Cardinal.mk_image_eq_lift e.symm S e.symm.injective).symm⟩

/-- Cross-universe order-isomorphism invariance of `BooleanAlgebra.rothbergerGapNumber`. -/
theorem lift_rothbergerGapNumber_eq (e : A ≃o B) :
    Cardinal.lift.{v} (BooleanAlgebra.rothbergerGapNumber A) =
      Cardinal.lift.{u} (BooleanAlgebra.rothbergerGapNumber B) := by
  rw [BooleanAlgebra.rothbergerGapNumber_def, BooleanAlgebra.rothbergerGapNumber_def]
  refine lift_sInf_eq_lift_sInf ?_ ?_
  · rintro _ ⟨𝒜, ℬ, h, rfl⟩
    exact ⟨#(e '' ℬ), ⟨e '' 𝒜, e '' ℬ, (isRothbergerGap_image e).mpr h, rfl⟩,
      (Cardinal.mk_image_eq_lift e ℬ e.injective).symm⟩
  · rintro _ ⟨𝒜, ℬ, h, rfl⟩
    exact ⟨#(e.symm '' ℬ), ⟨e.symm '' 𝒜, e.symm '' ℬ,
      (isRothbergerGap_image e.symm).mpr h, rfl⟩,
      (Cardinal.mk_image_eq_lift e.symm ℬ e.symm.injective).symm⟩

end CrossUniverse

section SameUniverse

variable {A B : Type u} [BooleanAlgebra A] [BooleanAlgebra B]

/-- Same-universe order-isomorphism invariance of `BooleanAlgebra.partitionNumber`. -/
theorem partitionNumber_eq (e : A ≃o B) :
    BooleanAlgebra.partitionNumber A = BooleanAlgebra.partitionNumber B := by
  simpa using e.lift_partitionNumber_eq

/-- Same-universe order-isomorphism invariance of `BooleanAlgebra.pseudointersectionNumber`. -/
theorem pseudointersectionNumber_eq (e : A ≃o B) :
    BooleanAlgebra.pseudointersectionNumber A = BooleanAlgebra.pseudointersectionNumber B := by
  simpa using e.lift_pseudointersectionNumber_eq

/-- Same-universe order-isomorphism invariance of `BooleanAlgebra.splittingNumber`. -/
theorem splittingNumber_eq (e : A ≃o B) :
    BooleanAlgebra.splittingNumber A = BooleanAlgebra.splittingNumber B := by
  simpa using e.lift_splittingNumber_eq

/-- Same-universe order-isomorphism invariance of `BooleanAlgebra.rothbergerGapNumber`. -/
theorem rothbergerGapNumber_eq (e : A ≃o B) :
    BooleanAlgebra.rothbergerGapNumber A = BooleanAlgebra.rothbergerGapNumber B := by
  simpa using e.lift_rothbergerGapNumber_eq

end SameUniverse

end OrderIso

namespace BooleanAlgebra

/-! ### Existence of witnesses, attainment, and inequalities (under standard Lean axioms) -/

section ExistenceAndAttainment

variable {B : Type u} [BooleanAlgebra B]

/-- Every infinite Boolean algebra admits an infinite disjoint family. -/
theorem exists_infinite_isDisjointFamily [Infinite B] :
    ∃ D : Set B, IsDisjointFamily D ∧ D.Infinite := by
  classical
  by_cases hat : ({a : B | IsAtom a} : Set B).Infinite
  · refine ⟨{a : B | IsAtom a}, ⟨fun ha ↦ ha.ne_bot rfl, ?_⟩, hat⟩
    intro a ha b hb hab
    exact ha.disjoint_of_ne hb hab
  · rw [Set.not_infinite] at hat
    let atFin : Finset B := hat.toFinset
    let u : B := atFin.sup id
    let v : B := uᶜ
    have hv : v ≠ ⊥ := by
      intro hv0
      have hu : u = ⊤ := compl_eq_bot.mp hv0
      let f : B → atFin.powerset := fun x ↦
        ⟨atFin.filter (· ≤ x), Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
      have hfilt : ∀ s : Finset B, ∀ x : B,
          (s.filter (· ≤ x)).sup id = s.sup (fun a ↦ if a ≤ x then a else ⊥) := by
        intro s x
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s has ih =>
          by_cases hax : a ≤ x
          · simp [Finset.filter_insert, hax, ih]
          · simp [Finset.filter_insert, hax, ih]
      have hrec : ∀ x : B, (f x).val.sup id = x := fun x ↦ by
        change (atFin.filter (· ≤ x)).sup id = x
        calc
          (atFin.filter (· ≤ x)).sup id
              = atFin.sup (fun a ↦ if a ≤ x then a else ⊥) := hfilt atFin x
          _ = atFin.sup (fun a ↦ x ⊓ a) := by
                refine Finset.sup_congr rfl fun a ha ↦ ?_
                have hat_a : IsAtom a := hat.mem_toFinset.mp ha
                rcases isAtom_iff_le_or_disjoint.mp hat_a with ⟨-, hle_or_disj⟩
                rcases hle_or_disj x with hax | hdisj
                · simp [hax]
                · have hnot : ¬ a ≤ x := fun hax ↦
                    hat_a.ne_bot (le_bot_iff.mp ((le_inf le_rfl hax).trans hdisj.le_bot))
                  simp [hnot, hdisj.symm.eq_bot]
          _ = x ⊓ atFin.sup id := (Finset.sup_inf_distrib_left atFin id x).symm
          _ = x := by rw [show atFin.sup id = u from rfl, hu, inf_top_eq]
      have hinj : Function.Injective f := fun x y hxy ↦ by
        rw [← hrec x, ← hrec y, hxy]
      let _ : Finite B := Finite.of_injective f hinj
      exact not_finite B
    have hno_atom : ∀ w : B, w ≠ ⊥ → w ≤ v → ¬ IsAtom w := fun w hw0 hwv hwat ↦ by
      have hw_mem : w ∈ atFin := hat.mem_toFinset.mpr hwat
      have hwu : w ≤ u := Finset.le_sup (f := id) hw_mem
      have hwbot : w ≤ ⊥ := (le_inf hwu hwv).trans inf_compl_eq_bot.le
      exact hw0 (le_bot_iff.mp hwbot)
    have hsplit : ∀ w : B, w ≠ ⊥ → w ≤ v →
        ∃ d w' : B, d ≠ ⊥ ∧ w' ≠ ⊥ ∧ w' ≤ v ∧ w' ≤ w ∧ d ≤ w ∧ Disjoint d w' :=
      fun w hw0 hwv ↦ by
        have hnot := hno_atom w hw0 hwv
        have hex : ∃ d : B, ⊥ < d ∧ d < w := by
          by_contra hno
          push Not at hno
          exact hnot ⟨hw0, fun b hbw ↦ by_contra fun hb0 ↦ (hno b (bot_lt_iff_ne_bot.mpr hb0) hbw)⟩
        obtain ⟨d, hd0, hdw⟩ := hex
        refine ⟨d, w \ d, hd0.ne', ?_, sdiff_le.trans hwv, sdiff_le, hdw.le,
          disjoint_sdiff_self_right⟩
        intro hbot
        exact hdw.not_ge (sdiff_eq_bot_iff.mp hbot)
    choose d_fn w_fn hd_ne hw_ne hw_le hw_le_w hd_le hdw_disj using hsplit
    let stepSt : {w : B // w ≠ ⊥ ∧ w ≤ v} → {w : B // w ≠ ⊥ ∧ w ≤ v} := fun w ↦
      ⟨w_fn w.val w.property.1 w.property.2, hw_ne _ w.property.1 w.property.2, hw_le _
          w.property.1 w.property.2⟩
    let state : ℕ → {w : B // w ≠ ⊥ ∧ w ≤ v} := fun n ↦ stepSt^[n] ⟨v, hv, le_rfl⟩
    let elem : ℕ → B := fun n ↦ d_fn (state n).val (state n).property.1 (state n).property.2
    have helem_ne : ∀ n, elem n ≠ ⊥ := fun n ↦ hd_ne _ (state n).property.1 (state n).property.2
    have helem_le : ∀ n, elem n ≤ (state n).val :=
        fun n ↦ hd_le _ (state n).property.1 (state n).property.2
    have hstate_succ_le : ∀ n, (state (n + 1)).val ≤ (state n).val := fun n ↦ by
      change (stepSt^[n + 1] ⟨v, hv, le_rfl⟩).val ≤ (state n).val
      rw [Function.iterate_succ_apply']
      exact hw_le_w _ (state n).property.1 (state n).property.2
    have hstate_le : ∀ {m n : ℕ}, m ≤ n → (state n).val ≤ (state m).val := by
      intro m n hmn
      induction hmn with
      | refl => exact le_rfl
      | @step k _ ih => exact (hstate_succ_le k).trans ih
    have helem_disj_succ : ∀ n, Disjoint (elem n) (state (n + 1)).val := fun n ↦ by
      change Disjoint (elem n) (stepSt^[n + 1] ⟨v, hv, le_rfl⟩).val
      rw [Function.iterate_succ_apply']
      exact hdw_disj _ (state n).property.1 (state n).property.2
    have hdisj : Pairwise fun m n ↦ Disjoint (elem m) (elem n) := by
      have hlt : ∀ {m n : ℕ}, m < n → Disjoint (elem m) (elem n) := fun {m n} hmn ↦
        (helem_disj_succ m).mono_right ((helem_le n).trans (hstate_le hmn))
      intro m n hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hlt h
      · exact (hlt h).symm
    have hinj : Function.Injective elem := fun m n hmn ↦ by
      by_contra hne
      have hd : Disjoint (elem m) (elem n) := hdisj hne
      rw [hmn, disjoint_self] at hd
      exact helem_ne n hd
    refine ⟨Set.range elem, ⟨?_, ?_⟩, Set.infinite_range_of_injective hinj⟩
    · rintro ⟨n, hn⟩
      exact helem_ne n hn
    · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
      exact hdisj (fun h ↦ hne (congrArg elem h))

/-- Every disjoint family in `B` extends to a partition of `B`. -/
theorem exists_isPartition_superset {D : Set B} (hD : IsDisjointFamily D) :
    ∃ P : Set B, D ⊆ P ∧ IsPartition P := by
  let S : Set (Set B) := {Q : Set B | IsDisjointFamily Q ∧ D ⊆ Q}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    rintro c hcS hc ⟨Q₀, hQ₀⟩
    refine ⟨⋃₀ c, ⟨⟨?_, ?_⟩, Set.subset_sUnion_of_subset c Q₀ (hcS hQ₀).2 hQ₀⟩,
      fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · rintro ⟨Q, hQc, hbot⟩
      exact (hcS hQc).1.1 hbot
    · rintro x ⟨Q₁, hQ₁, hx⟩ y ⟨Q₂, hQ₂, hy⟩ hne
      rcases hc.total hQ₁ hQ₂ with h12 | h21
      · exact (hcS hQ₂).1.2 (h12 hx) hy hne
      · exact (hcS hQ₁).1.2 hx (h21 hy) hne
  obtain ⟨P, hDP, hmax⟩ := zorn_subset_nonempty S hchain D ⟨hD, Set.Subset.rfl⟩
  refine ⟨P, hDP, isPartition_iff_maximal_disjoint.mpr ⟨hmax.prop.1, fun Q hQ hPQ ↦ ?_⟩⟩
  exact (hmax.eq_of_le ⟨hQ, hDP.trans hPQ⟩ hPQ).symm

/-- Every infinite Boolean algebra admits an infinite partition. -/
theorem exists_infinite_isPartition [Infinite B] :
    ∃ P : Set B, IsPartition P ∧ P.Infinite := by
  obtain ⟨D, hD, hDinf⟩ := exists_infinite_isDisjointFamily (B := B)
  obtain ⟨P, hDP, hP⟩ := exists_isPartition_superset hD
  exact ⟨P, hP, hDinf.mono hDP⟩

private lemma centered_compl_of_infinite_isPartition {P : Set B} (hP : IsPartition P)
    (hPinf : P.Infinite) :
    IsCenteredFamily (compl '' P) ∧ ¬ HasPseudointersection (compl '' P) ∧
      #(compl '' P) = #P := by
  refine ⟨⟨?_, ?_⟩, ?_, Cardinal.mk_image_eq compl_injective⟩
  · rintro ⟨a, haP, ha0⟩
    have hat : a = ⊤ := compl_eq_bot.mp ha0
    obtain ⟨b, hbP, hba⟩ := (hPinf.sdiff (Set.finite_singleton a)).nonempty
    have hdisj : Disjoint a b := hP.1.2 haP hbP (fun heq ↦ hba (heq ▸ Set.mem_singleton a))
    rw [hat, top_disjoint] at hdisj
    exact hP.1.1 (hdisj ▸ hbP)
  · intro G hGF _ hinf
    classical
    choose pre hpreP hpreEq using fun x : G ↦ hGF x.property
    have hfin_pre : (Set.range pre).Finite := Set.finite_range pre
    obtain ⟨p, hpP, hp_not⟩ := (hPinf.sdiff hfin_pre).nonempty
    have hp_le : p ≤ G.inf id := Finset.le_inf fun x hx ↦ by
      have hne : p ≠ pre ⟨x, hx⟩ := fun heq ↦ hp_not ⟨⟨x, hx⟩, heq.symm⟩
      have hdisj : Disjoint p (pre ⟨x, hx⟩) := hP.1.2 hpP (hpreP ⟨x, hx⟩) hne
      have hx' : (pre ⟨x, hx⟩)ᶜ = x := hpreEq ⟨x, hx⟩
      change p ≤ x
      rw [← hx', le_compl_iff_disjoint_right]
      exact hdisj
    rw [hinf, le_bot_iff] at hp_le
    exact hP.1.1 (hp_le ▸ hpP)
  · rintro ⟨x, hx0, hx⟩
    obtain ⟨p, hpP, hdisj⟩ := hP.2 x hx0
    exact hdisj (le_compl_iff_disjoint_left.mp (hx pᶜ ⟨p, hpP, rfl⟩))

/-- Every infinite Boolean algebra admits a centered family with no pseudointersection. -/
theorem exists_isCenteredFamily_not_hasPseudointersection [Infinite B] :
    ∃ F : Set B, IsCenteredFamily F ∧ ¬ HasPseudointersection F := by
  obtain ⟨P, hP, hPinf⟩ := exists_infinite_isPartition (B := B)
  obtain ⟨hF, hno, -⟩ := centered_compl_of_infinite_isPartition hP hPinf
  exact ⟨compl '' P, hF, hno⟩

/-- In an atomless Boolean algebra, `{x : B | x ≠ ⊥}` is a splitting family. -/
theorem isSplittingFamily_ne_bot [IsAtomless B] :
    IsSplittingFamily ({x : B | x ≠ ⊥} : Set B) := by
  refine ⟨fun h ↦ h rfl, fun x hx ↦ ?_⟩
  obtain ⟨y, hy0, hyx⟩ := IsAtomless.exists_lt_lt x (bot_lt_iff_ne_bot.mpr hx)
  refine ⟨y, hy0.ne', ?_, ?_⟩
  · rw [inf_eq_right.mpr hyx.le]
    exact hy0.ne'
  · intro hbot
    exact hyx.not_ge (sdiff_eq_bot_iff.mp (by simpa [sdiff_eq] using hbot))

/-- Every splitting family in a nontrivial Boolean algebra is infinite. -/
theorem infinite_of_isSplittingFamily [Nontrivial B] {S : Set B} (hS : IsSplittingFamily S) :
    S.Infinite := by
  intro hfin
  classical
  let F : Finset B := hfin.toFinset
  let e : Fin F.card ≃ F := F.equivFin.symm
  let x : Fin F.card → B := fun i ↦ (e i).val
  have hσ : ∃ σ : Fin F.card → Bool, minterm x σ ≠ ⊥ := by
    by_contra hall
    push Not at hall
    have htop : (⊤ : B) = ⊥ := by
      rw [← sup_univ_minterm x]
      exact le_bot_iff.mp (Finset.sup_le fun σ _ ↦ (hall σ).le)
    exact top_ne_bot htop
  obtain ⟨σ, hne⟩ := hσ
  obtain ⟨y, hyS, hxy, hxyc⟩ := hS.2 (minterm x σ) hne
  let i : Fin F.card := e.symm ⟨y, hfin.mem_toFinset.mpr hyS⟩
  have hxi : x i = y :=
    congrArg Subtype.val (e.apply_symm_apply ⟨y, hfin.mem_toFinset.mpr hyS⟩)
  cases hσi : σ i
  · have hle : minterm x σ ≤ yᶜ := hxi ▸ minterm_le_compl_of_eq_false x hσi
    exact hxy (disjoint_iff.mp (disjoint_compl_left.mono_left hle))
  · have hle : minterm x σ ≤ y := hxi ▸ minterm_le_of_eq_true x hσi
    exact hxyc (disjoint_iff.mp (disjoint_compl_right.mono_left hle))

/-- Any infinite Boolean algebra admits an infinite partition of cardinality `partitionNumber B`. -/
theorem exists_isPartition_card_eq [Infinite B] :
    ∃ P : Set B, IsPartition P ∧ P.Infinite ∧ #P = partitionNumber B := by
  have hne : {κ : Cardinal.{u} | ∃ P : Set B, IsPartition P ∧ P.Infinite ∧ #P = κ}.Nonempty := by
    obtain ⟨P, hP, hinf⟩ := exists_infinite_isPartition (B := B)
    exact ⟨#P, P, hP, hinf, rfl⟩
  rw [partitionNumber_def]
  exact csInf_mem hne

/-- Characterization of lower bounds on `partitionNumber B`. -/
theorem le_partitionNumber_iff [Infinite B] {κ : Cardinal.{u}} :
    κ ≤ partitionNumber B ↔ ∀ P : Set B, IsPartition P → P.Infinite → κ ≤ #P := by
  refine ⟨fun h P hP hinf ↦ h.trans (partitionNumber_le_of_isPartition hP hinf), fun h ↦ ?_⟩
  obtain ⟨P, hP, hinf, hcard⟩ := exists_isPartition_card_eq (B := B)
  exact hcard ▸ h P hP hinf

/-- Any infinite Boolean algebra admits a centered family without pseudointersection of cardinality
`pseudointersectionNumber B`. -/
theorem exists_isCenteredFamily_card_eq [Infinite B] :
    ∃ F : Set B, IsCenteredFamily F ∧ ¬ HasPseudointersection F ∧
      #F = pseudointersectionNumber B := by
  have hne : {κ : Cardinal.{u} |
      ∃ F : Set B, IsCenteredFamily F ∧ ¬ HasPseudointersection F ∧ #F = κ}.Nonempty := by
    obtain ⟨F, hF, hno⟩ := exists_isCenteredFamily_not_hasPseudointersection (B := B)
    exact ⟨#F, F, hF, hno, rfl⟩
  rw [pseudointersectionNumber_def]
  exact csInf_mem hne

/-- Characterization of lower bounds on `pseudointersectionNumber B`. -/
theorem le_pseudointersectionNumber_iff [Infinite B] {κ : Cardinal.{u}} :
    κ ≤ pseudointersectionNumber B ↔
      ∀ F : Set B, IsCenteredFamily F → ¬ HasPseudointersection F → κ ≤ #F := by
  refine ⟨fun h F hF hno ↦ h.trans (pseudointersectionNumber_le_of_isCenteredFamily hF hno),
    fun h ↦ ?_⟩
  obtain ⟨F, hF, hno, hcard⟩ := exists_isCenteredFamily_card_eq (B := B)
  exact hcard ▸ h F hF hno

/-- Any atomless Boolean algebra admits a splitting family of cardinality `splittingNumber B`. -/
theorem exists_isSplittingFamily_card_eq [IsAtomless B] :
    ∃ S : Set B, IsSplittingFamily S ∧ #S = splittingNumber B := by
  have hne : {κ : Cardinal.{u} | ∃ S : Set B, IsSplittingFamily S ∧ #S = κ}.Nonempty :=
    ⟨#{x : B | x ≠ ⊥}, {x : B | x ≠ ⊥}, isSplittingFamily_ne_bot, rfl⟩
  rw [splittingNumber_def]
  exact csInf_mem hne

/-- Characterization of lower bounds on `splittingNumber B`. -/
theorem le_splittingNumber_iff [IsAtomless B] {κ : Cardinal.{u}} :
    κ ≤ splittingNumber B ↔ ∀ S : Set B, IsSplittingFamily S → κ ≤ #S := by
  refine ⟨fun h S hS ↦ h.trans (splittingNumber_le_of_isSplittingFamily hS), fun h ↦ ?_⟩
  obtain ⟨S, hS, hcard⟩ := exists_isSplittingFamily_card_eq (B := B)
  exact hcard ▸ h S hS

/-- Any Boolean algebra admitting a Rothberger gap admits one with right cardinality
`rothbergerGapNumber B`. -/
theorem exists_isRothbergerGap_card_eq (hgap : HasRothbergerGap B) :
    ∃ 𝒜 ℬ : Set B, IsRothbergerGap 𝒜 ℬ ∧ #ℬ = rothbergerGapNumber B := by
  obtain ⟨𝒜, ℬ, h⟩ := hgap
  have hne : {κ : Cardinal.{u} | ∃ 𝒜 ℬ : Set B, IsRothbergerGap 𝒜 ℬ ∧ #ℬ = κ}.Nonempty :=
    ⟨#ℬ, 𝒜, ℬ, h, rfl⟩
  rw [rothbergerGapNumber_def]
  exact csInf_mem hne

/-- Characterization of lower bounds on `rothbergerGapNumber B`. -/
theorem le_rothbergerGapNumber_iff (hgap : HasRothbergerGap B) {κ : Cardinal.{u}} :
    κ ≤ rothbergerGapNumber B ↔ ∀ 𝒜 ℬ : Set B, IsRothbergerGap 𝒜 ℬ → κ ≤ #ℬ := by
  refine ⟨fun h 𝒜 ℬ hAB ↦ h.trans (rothbergerGapNumber_le_of_isRothbergerGap hAB), fun h ↦ ?_⟩
  obtain ⟨𝒜, ℬ, hAB, hcard⟩ := exists_isRothbergerGap_card_eq hgap
  exact hcard ▸ h 𝒜 ℬ hAB

end ExistenceAndAttainment

/-! ### cardinal inequalities and Rothberger gap bounds (under standard Lean axioms) -/

section ZFCInvariants

variable {B : Type u} [BooleanAlgebra B]

/-- For every infinite Boolean algebra `B`, `ℵ₀ ≤ pseudointersectionNumber B`. -/
theorem aleph0_le_pseudointersectionNumber [Infinite B] :
    ℵ₀ ≤ pseudointersectionNumber B := by
  rw [le_pseudointersectionNumber_iff]
  intro F hF hno
  by_contra hfin
  rw [not_le, Cardinal.mk_set_lt_aleph0_iff] at hfin
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · exact hno ⟨⊤, top_ne_bot, fun _ h ↦ False.elim h⟩
  · classical
    let G : Finset B := hfin.toFinset
    have hGn : G.Nonempty := by
      obtain ⟨a, ha⟩ := hFne
      exact ⟨a, hfin.mem_toFinset.mpr ha⟩
    have hGinf : G.inf id ≠ ⊥ :=
      hF.2 G (fun x hx ↦ hfin.mem_toFinset.mp (Finset.mem_coe.mp hx)) hGn
    exact hno ⟨G.inf id, hGinf, fun a ha ↦ Finset.inf_le (hfin.mem_toFinset.mpr ha)⟩

/-- For every infinite Boolean algebra `B`, `pseudointersectionNumber B ≤ partitionNumber B`. -/
theorem pseudointersectionNumber_le_partitionNumber [Infinite B] :
    pseudointersectionNumber B ≤ partitionNumber B := by
  obtain ⟨P, hP, hPinf, hcard⟩ := exists_isPartition_card_eq (B := B)
  obtain ⟨hF, hno, hFcard⟩ := centered_compl_of_infinite_isPartition hP hPinf
  rw [← hcard, ← hFcard]
  exact pseudointersectionNumber_le_of_isCenteredFamily hF hno

/-- For every infinite Boolean algebra `B`, `ℵ₀ ≤ partitionNumber B`. -/
theorem aleph0_le_partitionNumber [Infinite B] : ℵ₀ ≤ partitionNumber B :=
  aleph0_le_pseudointersectionNumber.trans pseudointersectionNumber_le_partitionNumber

/-- For every infinite Boolean algebra `B`, `partitionNumber B ≤ #B`. -/
theorem partitionNumber_le_mk [Infinite B] : partitionNumber B ≤ #B := by
  obtain ⟨P, -, -, hcard⟩ := exists_isPartition_card_eq (B := B)
  exact hcard ▸ Cardinal.mk_set_le P

/-- For every infinite Boolean algebra `B`, `partitionNumber B = ℵ₀ ↔
pseudointersectionNumber B = ℵ₀`. -/
theorem partitionNumber_eq_aleph0_iff_pseudointersectionNumber_eq_aleph0 [Infinite B] :
    partitionNumber B = ℵ₀ ↔ pseudointersectionNumber B = ℵ₀ := by
  refine ⟨fun ha ↦ le_antisymm ?_ aleph0_le_pseudointersectionNumber, fun hp ↦ ?_⟩
  · exact ha ▸ pseudointersectionNumber_le_partitionNumber
  · refine le_antisymm ?_ aleph0_le_partitionNumber
    obtain ⟨F, hF, hno, hFcard⟩ := exists_isCenteredFamily_card_eq (B := B)
    rw [hp] at hFcard
    have hF_ne : F.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Cardinal.mk_eq_zero] at hFcard
      exact Cardinal.aleph0_ne_zero hFcard.symm
    have hF_count : F.Countable := Cardinal.le_aleph0_iff_set_countable.mp hFcard.le
    obtain ⟨f, hf⟩ := hF_count.exists_surjective hF_ne
    let x : ℕ → B := fun n ↦ (f n).val
    have hx_mem : ∀ n, x n ∈ F := fun n ↦ (f n).property
    have hx_range : ∀ a ∈ F, ∃ n, x n = a := fun a ha ↦ by
      obtain ⟨n, hn⟩ := hf ⟨a, ha⟩
      exact ⟨n, congrArg Subtype.val hn⟩
    let y : ℕ → B := fun n ↦ (Finset.range (n + 1)).inf x
    have hy_antitone : Antitone y := antitone_nat_of_succ_le fun n ↦
      Finset.inf_mono (Finset.range_mono (Nat.le_succ (n + 1)))
    have hy_ne : ∀ n, y n ≠ ⊥ := fun n ↦ by
      classical
      let G : Finset B := (Finset.range (n + 1)).image x
      have hGF : (G : Set B) ⊆ F := by
        rintro b hb
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
        exact hx_mem k
      have hGn : G.Nonempty :=
        ⟨x 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n), rfl⟩⟩
      have hGinf : G.inf id = y n := by
        change ((Finset.range (n + 1)).image x).inf id = (Finset.range (n + 1)).inf x
        rw [Finset.inf_image]
        rfl
      exact hGinf ▸ hF.2 G hGF hGn
    have hy_le : ∀ n, y n ≤ x n := fun n ↦
      Finset.inf_le (Finset.mem_range.mpr (Nat.lt_succ_self n))
    have hy_drop : ∀ n, ∃ m > n, y m < y n := fun n ↦ by
      by_contra hno_drop
      push Not at hno_drop
      have hconst : ∀ m ≥ n, y m = y n := fun m hm ↦ by
        rcases hm.eq_or_lt with rfl | hgt
        · rfl
        · exact eq_of_le_of_not_lt (hy_antitone hm) (hno_drop m hgt)
      apply hno
      refine ⟨y n, hy_ne n, fun a ha ↦ ?_⟩
      obtain ⟨k, rfl⟩ := hx_range a ha
      have hmax : y (max n k) = y n := hconst (max n k) (le_max_left n k)
      exact hmax ▸ (hy_antitone (le_max_right n k)).trans (hy_le k)
    let step : ℕ → ℕ := fun n ↦ Classical.choose (hy_drop n)
    have hstep_gt : ∀ n, n < step n := fun n ↦ (Classical.choose_spec (hy_drop n)).1
    have hstep_lt : ∀ n, y (step n) < y n := fun n ↦ (Classical.choose_spec (hy_drop n)).2
    let seq : ℕ → ℕ := fun k ↦ step^[k] 0
    have hseq_ge : ∀ k, k ≤ seq k := fun k ↦ by
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        change k + 1 ≤ step^[k + 1] 0
        rw [Function.iterate_succ_apply']
        exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hstep_gt (seq k)))
    let z : ℕ → B := fun k ↦ y (seq k)
    have hz_succ_lt : ∀ k, z (k + 1) < z k := fun k ↦ by
      change y (step^[k + 1] 0) < y (step^[k] 0)
      rw [Function.iterate_succ_apply']
      exact hstep_lt (step^[k] 0)
    have hz_anti : Antitone z := antitone_nat_of_succ_le fun k ↦ (hz_succ_lt k).le
    have hz_no : ¬ HasPseudointersection (Set.range z) := by
      rintro ⟨w, hw0, hw⟩
      apply hno
      refine ⟨w, hw0, fun a ha ↦ ?_⟩
      obtain ⟨k, rfl⟩ := hx_range a ha
      exact (hw (z k) ⟨k, rfl⟩).trans ((hy_antitone (hseq_ge k)).trans (hy_le k))
    let d : ℕ → B := fun k ↦ z k \ z (k + 1)
    have hd_ne : ∀ k, d k ≠ ⊥ := fun k hbot ↦
      (hz_succ_lt k).not_ge (sdiff_eq_bot_iff.mp hbot)
    have hd_disj : Pairwise fun j k ↦ Disjoint (d j) (d k) := by
      have hlt : ∀ {j k : ℕ}, j < k → Disjoint (d j) (d k) := fun {j k} hjk ↦
        disjoint_sdiff_self_left.mono_right (le_trans sdiff_le (hz_anti (Nat.succ_le_of_lt hjk)))
      intro j k hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hlt h
      · exact (hlt h).symm
    have hd_inj : Function.Injective d := fun j k hjk ↦ by
      by_contra hne
      have hd : Disjoint (d j) (d k) := hd_disj hne
      rw [hjk, disjoint_self] at hd
      exact hd_ne k hd
    let 𝒟₀ : Set B := Set.range d
    have h𝒟₀_disj : IsDisjointFamily 𝒟₀ := by
      refine ⟨?_, ?_⟩
      · rintro ⟨k, hk⟩
        exact hd_ne k hk
      · rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hne
        exact hd_disj (fun h ↦ hne (congrArg d h))
    have h𝒟₀_inf : 𝒟₀.Infinite := Set.infinite_range_of_injective hd_inj
    have h𝒟₀_card : #𝒟₀ = ℵ₀ := by
      have hlift := Cardinal.mk_range_eq_of_injective hd_inj
      simpa only [Cardinal.mk_denumerable ℕ, Cardinal.lift_aleph0, Cardinal.lift_eq_aleph0] using
        hlift
    have hmeet : ∀ w : B, w ≠ ⊥ → (∀ k, Disjoint (d k) w) → w ≤ (z 0)ᶜ := by
      intro w _ hw_disj
      have hle_z : ∀ k, w ⊓ z 0 ≤ z k := fun k ↦ by
        induction k with
        | zero => exact inf_le_right
        | succ k ih =>
          have hle : w ⊓ z 0 ≤ w ⊓ z k := le_inf inf_le_left ih
          have hzk : z k = z (k + 1) ⊔ d k :=
            (sup_sdiff_cancel_right (hz_anti (Nat.le_succ k))).symm
          rw [hzk, inf_sup_left, (hw_disj k).symm.eq_bot, sup_bot_eq] at hle
          exact hle.trans inf_le_right
      have hbot : w ⊓ z 0 = ⊥ := by
        by_contra hne
        exact hz_no ⟨w ⊓ z 0, hne, by rintro _ ⟨k, rfl⟩; exact hle_z k⟩
      exact le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr hbot)
    by_cases hz0 : z 0 = ⊤
    · have hpart : IsPartition 𝒟₀ := by
        refine ⟨h𝒟₀_disj, fun w hw0 ↦ ?_⟩
        by_contra hno_meet
        push Not at hno_meet
        have hle := hmeet w hw0 fun k ↦ (hno_meet (d k) ⟨k, rfl⟩)
        rw [hz0, compl_top, le_bot_iff] at hle
        exact hw0 hle
      exact (partitionNumber_le_of_isPartition hpart h𝒟₀_inf).trans h𝒟₀_card.le
    · let P : Set B := insert (z 0)ᶜ 𝒟₀
      have hzc0 : (z 0)ᶜ ≠ ⊥ := mt compl_eq_bot.mp hz0
      have hP_disj : IsDisjointFamily P := by
        refine ⟨?_, ?_⟩
        · change ⊥ ∉ insert (z 0)ᶜ 𝒟₀
          rw [Set.mem_insert_iff, not_or]
          exact ⟨hzc0.symm, h𝒟₀_disj.1⟩
        · rw [Set.pairwise_insert_of_symm]
          refine ⟨h𝒟₀_disj.2, ?_⟩
          rintro _ ⟨k, rfl⟩ _
          exact disjoint_compl_left.mono_right (le_trans sdiff_le (hz_anti (Nat.zero_le k)))
      have hP_part : IsPartition P := by
        refine ⟨hP_disj, fun w hw0 ↦ ?_⟩
        by_cases hall : ∀ k, Disjoint (d k) w
        · refine ⟨(z 0)ᶜ, Set.mem_insert _ _, fun hdisj ↦ hw0 (le_bot_iff.mp ?_)⟩
          exact (le_inf (hmeet w hw0 hall) le_rfl).trans hdisj.le_bot
        · push Not at hall
          obtain ⟨k, hk⟩ := hall
          exact ⟨d k, Set.mem_insert_of_mem _ ⟨k, rfl⟩, hk⟩
      have hP_inf : P.Infinite := h𝒟₀_inf.mono (Set.subset_insert _ _)
      have hP_card : #P ≤ ℵ₀ := by
        calc
          #P ≤ #𝒟₀ + 1 := Cardinal.mk_insert_le
          _ = ℵ₀ + 1 := by rw [h𝒟₀_card]
          _ = ℵ₀ := Cardinal.add_one_eq le_rfl
      exact (partitionNumber_le_of_isPartition hP_part hP_inf).trans hP_card

/-- For every atomless Boolean algebra `B`, `pseudointersectionNumber B ≤ splittingNumber B`. -/
theorem pseudointersectionNumber_le_splittingNumber [IsAtomless B] :
    pseudointersectionNumber B ≤ splittingNumber B := by
  obtain ⟨S, hS, hScard⟩ := exists_isSplittingFamily_card_eq (B := B)
  let Coll : Set (Set B) := {F : Set B | F ⊆ S ∧ IsCenteredFamily F}
  have hchain : ∀ c ⊆ Coll, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ Coll, ∀ s ∈ c, s ⊆ ub := by
    rintro c hcColl hc ⟨F₀, hF₀⟩
    refine ⟨⋃₀ c, ⟨Set.sUnion_subset fun F hFc ↦ (hcColl hFc).1, ⟨?_, ?_⟩⟩,
      fun F hFc ↦ Set.subset_sUnion_of_mem hFc⟩
    · rintro ⟨F, hFc, hbot⟩
      exact (hcColl hFc).2.1 hbot
    · intro G hGU hGn
      classical
      have hexF : ∀ G₀ : Finset B, (G₀ : Set B) ⊆ ⋃₀ c → ∃ F ∈ c, (G₀ : Set B) ⊆ F := by
        intro G₀ hG₀U
        induction G₀ using Finset.induction_on with
        | empty => exact ⟨F₀, hF₀, by simp⟩
        | @insert a G' _ ih =>
          have hG'U : (G' : Set B) ⊆ ⋃₀ c := fun y hy ↦ hG₀U (by simp [hy])
          obtain ⟨F₁, hF₁c, hG'F₁⟩ := ih hG'U
          obtain ⟨F₂, hF₂c, haF₂⟩ := hG₀U (Finset.mem_coe.mpr (Finset.mem_insert_self a G'))
          rcases hc.total hF₁c hF₂c with h12 | h21
          · refine ⟨F₂, hF₂c, ?_⟩
            simpa [Set.insert_subset_iff] using ⟨haF₂, hG'F₁.trans h12⟩
          · refine ⟨F₁, hF₁c, ?_⟩
            simpa [Set.insert_subset_iff] using ⟨h21 haF₂, hG'F₁⟩
      obtain ⟨F, hFc, hGF⟩ := hexF G hGU
      exact (hcColl hFc).2.2 G hGF hGn
  have hempty : (∅ : Set B) ∈ Coll :=
    ⟨Set.empty_subset S, ⟨Set.notMem_empty ⊥, fun G hG hGn ↦ by
      obtain ⟨a, ha⟩ := hGn
      exact False.elim (hG (Finset.mem_coe.mpr ha))⟩⟩
  obtain ⟨M, -, hMmax⟩ := zorn_subset_nonempty Coll hchain ∅ hempty
  have hMno : ¬ HasPseudointersection M := by
    rintro ⟨x, hx0, hx⟩
    obtain ⟨y, hyS, hxy, hxyc⟩ := hS.2 x hx0
    have hybot : y ≠ ⊥ := fun hbot ↦ hS.1 (hbot ▸ hyS)
    have hMc : IsCenteredFamily (insert y M) := by
      refine ⟨?_, ?_⟩
      · simp only [Set.mem_insert_iff, not_or]
        exact ⟨hybot.symm, hMmax.prop.2.1⟩
      · intro G hGM hGn hinf
        classical
        by_cases hyG : y ∈ G
        · have hle_erase : x ≤ (G.erase y).inf id := Finset.le_inf fun m hm ↦ by
            have hmM : m ∈ M := by
              have hmem := hGM (Finset.mem_coe.mpr (Finset.erase_subset y G hm))
              exact (Set.mem_insert_iff.mp hmem).resolve_left (Finset.ne_of_mem_erase hm)
            exact hx m hmM
          have hGeq : G.inf id = y ⊓ (G.erase y).inf id := by
            conv_lhs => rw [← Finset.insert_erase hyG, Finset.inf_insert]
            rfl
          have hle : x ⊓ y ≤ G.inf id := by
            rw [hGeq]
            exact (inf_le_inf_right y hle_erase).trans (by rw [inf_comm])
          rw [hinf, le_bot_iff] at hle
          exact hxy hle
        · have hGM' : (G : Set B) ⊆ M := fun m hm ↦
            (Set.mem_insert_iff.mp (hGM hm)).resolve_left (fun heq ↦ hyG (heq ▸ hm))
          have hle : x ≤ G.inf id := Finset.le_inf fun m hm ↦ hx m (hGM' hm)
          rw [hinf, le_bot_iff] at hle
          exact hx0 hle
    have hins_eq : insert y M = M :=
      (hMmax.eq_of_le ⟨Set.insert_subset_iff.mpr ⟨hyS, hMmax.prop.1⟩, hMc⟩
        (Set.subset_insert y M)).symm
    have hyM : y ∈ M := hins_eq ▸ Set.mem_insert y M
    exact hxyc (disjoint_iff.mp (disjoint_compl_right.mono_left (hx y hyM)))
  calc
    pseudointersectionNumber B ≤ #M :=
      pseudointersectionNumber_le_of_isCenteredFamily hMmax.prop.2 hMno
    _ ≤ #S := Cardinal.mk_le_mk_of_subset hMmax.prop.1
    _ = splittingNumber B := hScard

/-- For every nontrivial atomless Boolean algebra `B`, `ℵ₀ ≤ splittingNumber B`. -/
theorem aleph0_le_splittingNumber [IsAtomless B] [Nontrivial B] : ℵ₀ ≤ splittingNumber B :=
  aleph0_le_pseudointersectionNumber.trans pseudointersectionNumber_le_splittingNumber

/-- For every atomless Boolean algebra `B`, `splittingNumber B ≤ #B`. -/
theorem splittingNumber_le_mk [IsAtomless B] : splittingNumber B ≤ #B :=
  (splittingNumber_le_of_isSplittingFamily (isSplittingFamily_ne_bot (B := B))).trans
    (Cardinal.mk_subtype_le _)

/-- Whenever `B` admits a Rothberger gap, `ℵ₀ ≤ rothbergerGapNumber B`. -/
theorem aleph0_le_rothbergerGapNumber (hgap : HasRothbergerGap B) :
    ℵ₀ ≤ rothbergerGapNumber B := by
  rw [le_rothbergerGapNumber_iff hgap]
  intro _ _ hAB
  exact Cardinal.aleph0_le_mk_set.mpr hAB.infinite_right

/-- Any Boolean algebra satisfying `ℵ₁ ≤ partitionNumber B` is infinite. -/
theorem infinite_of_aleph_one_le_partitionNumber (h : ℵ₁ ≤ partitionNumber B) :
    Infinite B :=
  infinite_of_zero_lt_partitionNumber ((Cardinal.aleph_pos 1).trans_le h)

private lemma exists_isRothbergerGap_of_isPartition (h : ℵ₁ ≤ partitionNumber B)
    {P : Set B} (hP : IsPartition P) (hPinf : P.Infinite) :
    ∃ 𝒜 ℬ : Set B, IsRothbergerGap 𝒜 ℬ ∧ #ℬ ≤ #P := by
  have f := hPinf.natEmbedding
  let 𝒜 : Set B := Set.range (fun n : ℕ ↦ (f n).val)
  let ℬ : Set B := P \ 𝒜
  have h𝒜_sub : 𝒜 ⊆ P := by rintro _ ⟨n, rfl⟩; exact (f n).property
  have h𝒜_inj : Function.Injective (fun n : ℕ ↦ (f n).val) :=
    Subtype.val_injective.comp f.injective
  have h𝒜_card : #𝒜 = ℵ₀ := by
    have hlift := Cardinal.mk_range_eq_of_injective h𝒜_inj
    have h1 : Cardinal.lift.{0} #𝒜 = ℵ₀ := by
      simpa only [Cardinal.mk_denumerable ℕ, Cardinal.lift_aleph0] using hlift
    simpa only [Cardinal.lift_eq_aleph0] using h1
  have hℬ_ne : ℬ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hPcard : #P = ℵ₀ := le_antisymm ((Cardinal.mk_le_mk_of_subset hemp).trans h𝒜_card.le)
      (Cardinal.aleph0_le_mk_set.mpr hPinf)
    have hlt : partitionNumber B < ℵ₁ := by
      rw [Cardinal.lt_aleph_one_iff, ← hPcard]
      exact partitionNumber_le_of_isPartition hP hPinf
    exact hlt.not_ge h
  refine ⟨𝒜, ℬ, ⟨fun h0 ↦ hP.1.1 (h𝒜_sub h0), fun h0 ↦ hP.1.1 h0.1, h𝒜_card, hℬ_ne, ?_, ?_⟩,
    Cardinal.mk_le_mk_of_subset Set.sdiff_subset⟩
  · intro a ha b hb
    exact hP.1.2 (h𝒜_sub ha) hb.1 (fun heq ↦ hb.2 (heq ▸ ha))
  · rintro ⟨c, hc0, hca, hcb⟩
    let Q : Set B := insert c 𝒜
    have hQ_disj : IsDisjointFamily Q := by
      refine ⟨?_, ?_⟩
      · change ⊥ ∉ insert c 𝒜
        rw [Set.mem_insert_iff, not_or]
        exact ⟨hc0.symm, fun h0 ↦ hP.1.1 (h𝒜_sub h0)⟩
      · rw [Set.pairwise_insert_of_symm]
        exact ⟨hP.1.2.mono h𝒜_sub, fun a ha _ ↦ (hca a ha).symm⟩
    have hQ_part : IsPartition Q := by
      refine ⟨hQ_disj, fun x hx0 ↦ ?_⟩
      obtain ⟨p, hpP, hpx⟩ := hP.2 x hx0
      by_cases hp𝒜 : p ∈ 𝒜
      · exact ⟨p, Set.mem_insert_of_mem _ hp𝒜, hpx⟩
      · exact ⟨c, Set.mem_insert _ _, fun hdisj ↦ hpx (hdisj.mono_left (hcb p ⟨hpP, hp𝒜⟩))⟩
    have hQ_inf : Q.Infinite :=
      (Cardinal.aleph0_le_mk_set.mp h𝒜_card.ge).mono (Set.subset_insert _ _)
    have hQ_card : #Q ≤ ℵ₀ := by
      calc
        #Q ≤ #𝒜 + 1 := Cardinal.mk_insert_le
        _ = ℵ₀ + 1 := by rw [h𝒜_card]
        _ = ℵ₀ := Cardinal.add_one_eq le_rfl
    have hlt : partitionNumber B < ℵ₁ :=
      Cardinal.lt_aleph_one_iff.mpr
        ((partitionNumber_le_of_isPartition hQ_part hQ_inf).trans hQ_card)
    exact hlt.not_ge h

/-- Whenever `ℵ₁ ≤ partitionNumber B`, `B` admits a Rothberger gap. -/
theorem hasRothbergerGap_of_aleph_one_le_partitionNumber (h : ℵ₁ ≤ partitionNumber B) :
    HasRothbergerGap B := by
  have _ : Infinite B := infinite_of_aleph_one_le_partitionNumber h
  obtain ⟨P, hP, hPinf, -⟩ := exists_isPartition_card_eq (B := B)
  obtain ⟨𝒜, ℬ, hgap, -⟩ := exists_isRothbergerGap_of_isPartition h hP hPinf
  exact ⟨𝒜, ℬ, hgap⟩

/-- Whenever `ℵ₁ ≤ partitionNumber B`, `rothbergerGapNumber B ≤ partitionNumber B`. -/
theorem rothbergerGapNumber_le_partitionNumber (h : ℵ₁ ≤ partitionNumber B) :
    rothbergerGapNumber B ≤ partitionNumber B := by
  have _ : Infinite B := infinite_of_aleph_one_le_partitionNumber h
  obtain ⟨P, hP, hPinf, hcard⟩ := exists_isPartition_card_eq (B := B)
  obtain ⟨𝒜, ℬ, hgap, hle⟩ := exists_isRothbergerGap_of_isPartition h hP hPinf
  exact (rothbergerGapNumber_le_of_isRothbergerGap hgap).trans (hle.trans_eq hcard)

end ZFCInvariants

/-! ### Countable atomless evaluations and separation witnesses -/

section Witnesses

/-- On `FreeBooleanAlgebra ℕ`, `pseudointersectionNumber (FreeBooleanAlgebra ℕ) = ℵ₀`. -/
theorem pseudointersectionNumber_freeBooleanAlgebra_nat :
    pseudointersectionNumber (FreeBooleanAlgebra ℕ) = ℵ₀ := by
  have _ : Infinite (FreeBooleanAlgebra ℕ) := inferInstance
  have hmk : #(FreeBooleanAlgebra ℕ) = ℵ₀ := Cardinal.mk_eq_aleph0 (FreeBooleanAlgebra ℕ)
  exact le_antisymm
    (pseudointersectionNumber_le_partitionNumber.trans (partitionNumber_le_mk.trans hmk.le))
    aleph0_le_pseudointersectionNumber

/-- On `FreeBooleanAlgebra ℕ`, `partitionNumber (FreeBooleanAlgebra ℕ) = ℵ₀`. -/
theorem partitionNumber_freeBooleanAlgebra_nat :
    partitionNumber (FreeBooleanAlgebra ℕ) = ℵ₀ :=
  partitionNumber_eq_aleph0_iff_pseudointersectionNumber_eq_aleph0.mpr
    pseudointersectionNumber_freeBooleanAlgebra_nat

/-- On `FreeBooleanAlgebra ℕ`, `splittingNumber (FreeBooleanAlgebra ℕ) = ℵ₀`. -/
theorem splittingNumber_freeBooleanAlgebra_nat :
    splittingNumber (FreeBooleanAlgebra ℕ) = ℵ₀ := by
  have hmk : #(FreeBooleanAlgebra ℕ) = ℵ₀ := Cardinal.mk_eq_aleph0 (FreeBooleanAlgebra ℕ)
  exact le_antisymm (splittingNumber_le_mk.trans hmk.le) aleph0_le_splittingNumber

/-- Every countable nontrivial atomless Boolean algebra has `pseudointersectionNumber B = ℵ₀`. -/
theorem pseudointersectionNumber_eq_aleph0_of_countable_isAtomless (B : Type u) [BooleanAlgebra B]
    [Countable B] [Nontrivial B] [IsAtomless B] :
    pseudointersectionNumber B = ℵ₀ := by
  have h := (OrderIso.lift_pseudointersectionNumber_eq (orderIsoFreeNat B)).trans
    (by rw [pseudointersectionNumber_freeBooleanAlgebra_nat, Cardinal.lift_aleph0])
  simpa only [Cardinal.lift_eq_aleph0] using h

/-- Every countable nontrivial atomless Boolean algebra has `partitionNumber B = ℵ₀`. -/
theorem partitionNumber_eq_aleph0_of_countable_isAtomless (B : Type u) [BooleanAlgebra B]
    [Countable B] [Nontrivial B] [IsAtomless B] :
    partitionNumber B = ℵ₀ := by
  have h := (OrderIso.lift_partitionNumber_eq (orderIsoFreeNat B)).trans
    (by rw [partitionNumber_freeBooleanAlgebra_nat, Cardinal.lift_aleph0])
  simpa only [Cardinal.lift_eq_aleph0] using h

/-- Every countable nontrivial atomless Boolean algebra has `splittingNumber B = ℵ₀`. -/
theorem splittingNumber_eq_aleph0_of_countable_isAtomless (B : Type u) [BooleanAlgebra B]
    [Countable B] [Nontrivial B] [IsAtomless B] :
    splittingNumber B = ℵ₀ := by
  have h := (OrderIso.lift_splittingNumber_eq (orderIsoFreeNat B)).trans
    (by rw [splittingNumber_freeBooleanAlgebra_nat, Cardinal.lift_aleph0])
  simpa only [Cardinal.lift_eq_aleph0] using h

/-- Every complete Boolean algebra admits no Rothberger gap. -/
theorem not_hasRothbergerGap_of_complete {B : Type u} [CompleteBooleanAlgebra B] :
    ¬ HasRothbergerGap B := by
  rintro ⟨𝒜, ℬ, _, hℬ0, -, hℬne, hdisj, hnosep⟩
  apply hnosep
  refine ⟨sSup ℬ, ?_, fun a ha ↦ ?_, fun b hb ↦ le_sSup hb⟩
  · obtain ⟨b₀, hb₀⟩ := hℬne
    intro hbot
    exact hℬ0 ((le_sSup hb₀ |>.trans_eq hbot |> le_bot_iff.mp) ▸ hb₀)
  · exact le_compl_iff_disjoint_left.mp (sSup_le fun b hb ↦
      le_compl_iff_disjoint_left.mpr (hdisj a ha b hb))

/-- Negative separation witness: `Set ℕ` is an infinite complete Boolean algebra with no
Rothberger gap. -/
theorem not_hasRothbergerGap_set_nat : ¬ HasRothbergerGap (Set ℕ) :=
  not_hasRothbergerGap_of_complete

/-- Negative witness showing `[IsAtomless B]` is genuinely needed for `splittingNumber`: `Set ℕ`
is infinite and nontrivial yet has `splittingNumber (Set ℕ) = 0`. -/
theorem splittingNumber_set_nat_eq_zero : splittingNumber (Set ℕ) = 0 :=
  splittingNumber_eq_zero_of_not_isAtomless fun h ↦ by
    obtain ⟨b, hb0, hbt⟩ := h.exists_lt_lt ({0} : Set ℕ) (Set.singleton_nonempty 0).ne_empty.bot_lt
    have hmem : b = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hxb ↦ by
      have hx0 : x = 0 := Set.mem_singleton_iff.mp (hbt.1 hxb)
      subst hx0
      exact hbt.2 (Set.singleton_subset_iff.mpr hxb)
    exact hb0.ne' hmem

end Witnesses

end BooleanAlgebra
