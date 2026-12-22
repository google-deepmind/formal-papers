module

public import PaperLib.Order.Filter.Tukey.Basic

/-!
# Monotone Tukey Quotients and Dedekind Complete Posets

This module develops monotone relative and absolute Tukey quotients, Dedekind complete partially
ordered sets (`PaperLib.Order.IsDedekindCompletePoset`), directed-completeness, lattice, and
conditionally complete partial order criteria for Dedekind completeness, structural properties
(least elements of nonempty Dedekind complete posets and stability under binary Cartesian
products), nontrivial positive and negative witnesses, and the Gartside–Mamatelashvili monotone
quotient theorem characterizing relative and absolute Tukey dominance into Dedekind complete
posets via monotone maps with cofinal images.

## Main declarations

- `PaperLib.Order.IsMonotoneRelativeTukeyQuotient`, `PaperLib.Order.IsMonotoneTukeyQuotient`:
  monotone relative and absolute Tukey quotients and their closure and quotient-implication laws.
- `PaperLib.Order.IsDedekindCompletePoset`,
  `PaperLib.Order.IsDedekindCompletePoset.exists_isLUB`: Dedekind complete partially ordered sets
  in which every bounded-above subset admits a least upper bound.
- `PaperLib.Order.IsDedekindCompletePoset.of_completeLattice`,
  `PaperLib.Order.instIsDedekindCompletePosetOfCompleteLattice`,
  `PaperLib.Order.IsDedekindCompletePoset.of_conditionallyCompleteLattice`,
  `PaperLib.Order.instIsDedekindCompletePosetOfConditionallyCompleteLattice`,
  `PaperLib.Order.IsDedekindCompletePoset.of_directedOn_isLUB`,
  `PaperLib.Order.IsDedekindCompletePoset.of_conditionallyCompletePartialOrderSup`,
  `PaperLib.Order.IsDedekindCompletePoset.of_conditionallyCompletePartialOrder`: Dedekind
  completeness from complete lattices, conditionally complete lattices with bottom,
  bounded-directed-complete partial orders with bottom and bounded binary suprema, and
  conditionally complete partial orders with bottom and bounded binary suprema.
- `PaperLib.Order.exists_isLeast_univ_of_isDedekindCompletePoset`,
  `PaperLib.Order.instIsDedekindCompletePosetProd`: existence of least elements in nonempty
  Dedekind complete posets and product stability.
- `PaperLib.Order.relTukeyGe_iff_exists_isMonotoneRelativeTukeyQuotient`,
  `PaperLib.Order.relTukeyGe_iff_exists_monotone_of_isDedekindCompletePoset`,
  `PaperLib.Order.tukeyGe_iff_exists_isMonotoneTukeyQuotient`,
  `PaperLib.Order.tukeyGe_iff_exists_monotone_of_isDedekindCompletePoset`: the
  Gartside–Mamatelashvili monotone quotient theorem for relative and absolute Tukey dominance.

## Source correspondence

-
  `PaperLib.Order.IsMonotoneRelativeTukeyQuotient`, `PaperLib.Order.IsMonotoneTukeyQuotient`,
  `PaperLib.Order.isMonotoneTukeyQuotient_iff_isMonotoneRelativeTukeyQuotient_univ`,
  `PaperLib.Order.IsDedekindCompletePoset`,
  `PaperLib.Order.IsDedekindCompletePoset.exists_isLUB`.
-
  `PaperLib.Order.IsDedekindCompletePoset.of_completeLattice`,
  `PaperLib.Order.instIsDedekindCompletePosetOfCompleteLattice`,
  `PaperLib.Order.IsDedekindCompletePoset.of_conditionallyCompleteLattice`,
  `PaperLib.Order.instIsDedekindCompletePosetOfConditionallyCompleteLattice`,
  `PaperLib.Order.IsDedekindCompletePoset.of_directedOn_isLUB`,
  `PaperLib.Order.IsDedekindCompletePoset.of_conditionallyCompletePartialOrderSup`,
  `PaperLib.Order.IsDedekindCompletePoset.of_conditionallyCompletePartialOrder`,
  `PaperLib.Order.exists_isLeast_univ_of_isDedekindCompletePoset`,
  `PaperLib.Order.instIsDedekindCompletePosetProd`,
  `PaperLib.Order.exists_isDedekindCompletePoset_nontrivial`,
  `PaperLib.Order.not_isDedekindCompletePoset_int`,
  `PaperLib.Order.not_isDedekindCompletePoset_subtype_ne_pair`,
  `PaperLib.Order.exists_not_isDedekindCompletePoset_orderBot_orderTop`,
  `PaperLib.Order.exists_not_isDedekindCompletePoset_nontrivial`.
-
  `PaperLib.Order.IsMonotoneRelativeTukeyQuotient.isRelativeTukeyQuotient`,
  `PaperLib.Order.IsMonotoneRelativeTukeyQuotient.relTukeyGe`,
  `PaperLib.Order.RelTukeyGe.of_monotone_isCofinalFor`,
  `PaperLib.Order.IsMonotoneTukeyQuotient.isTukeyQuotient`,
  `PaperLib.Order.IsMonotoneTukeyQuotient.tukeyGe`,
  `PaperLib.Order.TukeyGe.of_monotone_isCofinal`,
  `PaperLib.Order.IsMonotoneRelativeTukeyQuotient.id`,
  `PaperLib.Order.IsMonotoneRelativeTukeyQuotient.comp`,
  `PaperLib.Order.IsMonotoneRelativeTukeyQuotient.mono_left`,
  `PaperLib.Order.IsMonotoneRelativeTukeyQuotient.mono_right`,
  `PaperLib.Order.IsMonotoneTukeyQuotient.id`, `PaperLib.Order.IsMonotoneTukeyQuotient.comp`,
  `PaperLib.Order.relTukeyGe_iff_exists_isMonotoneRelativeTukeyQuotient`,
  `PaperLib.Order.relTukeyGe_iff_exists_monotone_of_isDedekindCompletePoset`,
  `PaperLib.Order.tukeyGe_iff_exists_isMonotoneTukeyQuotient`,
  `PaperLib.Order.tukeyGe_iff_exists_monotone_of_isDedekindCompletePoset`.
-/

public section

namespace PaperLib.Order

private lemma isCofinalFor_univ_iff {Q : Type*} [LE Q] {C : Set Q} :
    IsCofinalFor (Set.univ : Set Q) C ↔ IsCofinal C :=
  ⟨fun h q ↦ h (Set.mem_univ q), fun h q _ ↦ h q⟩

section MonotoneTukeyQuotients

variable {P Q R : Type*} [Preorder P] [Preorder Q] [Preorder R]

/-- Let $(P, \le)$ and $(Q, \le)$ be preorders with $P' \subseteq P$ and $Q' \subseteq Q$. A map
$\varphi : P \to Q$ is a *monotone relative Tukey quotient* from $(P', P)$ to $(Q', Q)$ if
$\varphi$ is order-preserving (`Monotone`) and $\varphi '' P'$ is cofinal for $Q'$ in $Q$. -/
@[expose] def IsMonotoneRelativeTukeyQuotient (P' : Set P) (Q' : Set Q) (φ : P → Q) : Prop :=
  Monotone φ ∧ IsCofinalFor Q' (φ '' P')

/-- Definitional unfolding of `IsMonotoneRelativeTukeyQuotient`. -/
lemma isMonotoneRelativeTukeyQuotient_def (P' : Set P) (Q' : Set Q) (φ : P → Q) :
    IsMonotoneRelativeTukeyQuotient P' Q' φ = (Monotone φ ∧ IsCofinalFor Q' (φ '' P')) := rfl

/-- Characterization of `IsMonotoneRelativeTukeyQuotient`. -/
@[simp, grind =]
lemma isMonotoneRelativeTukeyQuotient_iff {P' : Set P} {Q' : Set Q} {φ : P → Q} :
    IsMonotoneRelativeTukeyQuotient P' Q' φ ↔ Monotone φ ∧ IsCofinalFor Q' (φ '' P') := Iff.rfl

/-- A map $\varphi : P \to Q$ between preorders is a *monotone Tukey quotient* if $\varphi$ is
order-preserving (`Monotone`) and its range $\mathrm{range}(\varphi)$ is cofinal in $Q$. -/
@[expose] def IsMonotoneTukeyQuotient (φ : P → Q) : Prop :=
  Monotone φ ∧ IsCofinal (Set.range φ)

/-- Definitional unfolding of `IsMonotoneTukeyQuotient`. -/
lemma isMonotoneTukeyQuotient_def (φ : P → Q) :
    IsMonotoneTukeyQuotient φ = (Monotone φ ∧ IsCofinal (Set.range φ)) := rfl

/-- Characterization of `IsMonotoneTukeyQuotient`. -/
@[simp, grind =]
lemma isMonotoneTukeyQuotient_iff {φ : P → Q} :
    IsMonotoneTukeyQuotient φ ↔ Monotone φ ∧ IsCofinal (Set.range φ) := Iff.rfl

/-- A map $\varphi : P \to Q$ is an absolute monotone Tukey quotient if and only if it is a
monotone relative Tukey quotient from $(\mathrm{univ}, P)$ to $(\mathrm{univ}, Q)$. -/
lemma isMonotoneTukeyQuotient_iff_isMonotoneRelativeTukeyQuotient_univ {φ : P → Q} :
    IsMonotoneTukeyQuotient φ ↔
      IsMonotoneRelativeTukeyQuotient (Set.univ : Set P) (Set.univ : Set Q) φ := by
  simp only [isMonotoneTukeyQuotient_iff, isMonotoneRelativeTukeyQuotient_iff, Set.image_univ,
    isCofinalFor_univ_iff]

/-- Every monotone relative Tukey quotient from $(P', P)$ to $(Q', Q)$ is a relative Tukey
quotient. -/
theorem IsMonotoneRelativeTukeyQuotient.isRelativeTukeyQuotient
    {P' : Set P} {Q' : Set Q} {φ : P → Q}
    (h : IsMonotoneRelativeTukeyQuotient P' Q' φ) :
    IsRelativeTukeyQuotient P' Q' φ := by
  rw [isRelativeTukeyQuotient_iff_forall_exists_le]
  intro q' hq'
  rcases h.2 hq' with ⟨_, ⟨p', hp', rfl⟩, hle⟩
  exact ⟨p', hp', fun p hp ↦ hle.trans (h.1 hp)⟩

/-- Every monotone relative Tukey quotient from $(P', P)$ to $(Q', Q)$ witnesses
`RelTukeyGe P' Q'`. -/
theorem IsMonotoneRelativeTukeyQuotient.relTukeyGe
    {P' : Set P} {Q' : Set Q} {φ : P → Q}
    (h : IsMonotoneRelativeTukeyQuotient P' Q' φ) :
    RelTukeyGe P' Q' :=
  relTukeyGe_iff.mpr ⟨φ, h.isRelativeTukeyQuotient⟩

/-- A monotone map $\varphi : P \to Q$ whose image on $P'$ is cofinal for $Q'$ in $Q$ witnesses
`RelTukeyGe P' Q'`. -/
theorem RelTukeyGe.of_monotone_isCofinalFor
    {P' : Set P} {Q' : Set Q} {φ : P → Q}
    (hmono : Monotone φ) (hcof : IsCofinalFor Q' (φ '' P')) :
    RelTukeyGe P' Q' :=
  IsMonotoneRelativeTukeyQuotient.relTukeyGe ⟨hmono, hcof⟩

/-- Every monotone Tukey quotient $\varphi : P \to Q$ is an absolute Tukey quotient. -/
theorem IsMonotoneTukeyQuotient.isTukeyQuotient {φ : P → Q}
    (h : IsMonotoneTukeyQuotient φ) :
    IsTukeyQuotient φ := by
  rw [isTukeyQuotient_iff_isRelativeTukeyQuotient_univ]
  exact (isMonotoneTukeyQuotient_iff_isMonotoneRelativeTukeyQuotient_univ.mp
    h).isRelativeTukeyQuotient

/-- Every monotone Tukey quotient $\varphi : P \to Q$ witnesses `TukeyGe P Q`. -/
theorem IsMonotoneTukeyQuotient.tukeyGe {φ : P → Q}
    (h : IsMonotoneTukeyQuotient φ) :
    TukeyGe P Q :=
  tukeyGe_iff_exists_isTukeyQuotient.mpr ⟨φ, h.isTukeyQuotient⟩

/-- A monotone map $\varphi : P \to Q$ with cofinal range in $Q$ witnesses `TukeyGe P Q`. -/
theorem TukeyGe.of_monotone_isCofinal {φ : P → Q}
    (hmono : Monotone φ) (hcof : IsCofinal (Set.range φ)) :
    TukeyGe P Q :=
  IsMonotoneTukeyQuotient.tukeyGe ⟨hmono, hcof⟩

/-- The identity map on $P$ is a monotone relative Tukey quotient on $(P', P)$. -/
theorem IsMonotoneRelativeTukeyQuotient.id (P' : Set P) :
    IsMonotoneRelativeTukeyQuotient P' P' id :=
  ⟨monotone_id, fun p' hp' ↦ ⟨p', ⟨p', hp', rfl⟩, le_rfl⟩⟩

/-- Composition of monotone relative Tukey quotients is a monotone relative Tukey quotient. -/
theorem IsMonotoneRelativeTukeyQuotient.comp {P' : Set P} {Q' : Set Q} {R' : Set R}
    {φ : P → Q} {χ : Q → R}
    (hχ : IsMonotoneRelativeTukeyQuotient Q' R' χ)
    (hφ : IsMonotoneRelativeTukeyQuotient P' Q' φ) :
    IsMonotoneRelativeTukeyQuotient P' R' (χ ∘ φ) := by
  refine ⟨hχ.1.comp hφ.1, fun r' hr' ↦ ?_⟩
  rcases hχ.2 hr' with ⟨_, ⟨q', hq', rfl⟩, hrq⟩
  rcases hφ.2 hq' with ⟨_, ⟨p', hp', rfl⟩, hqp⟩
  exact ⟨χ (φ p'), Set.mem_image_of_mem (χ ∘ φ) hp', hrq.trans (hχ.1 hqp)⟩

/-- Upward monotonicity of `IsMonotoneRelativeTukeyQuotient` in the source subset $P'$. -/
theorem IsMonotoneRelativeTukeyQuotient.mono_left {P₁' P₂' : Set P} {Q' : Set Q} {φ : P → Q}
    (h : P₁' ⊆ P₂') (hφ : IsMonotoneRelativeTukeyQuotient P₁' Q' φ) :
    IsMonotoneRelativeTukeyQuotient P₂' Q' φ :=
  ⟨hφ.1, hφ.2.mono_right (Set.image_mono h)⟩

/-- Downward monotonicity of `IsMonotoneRelativeTukeyQuotient` in the target subset $Q'$. -/
theorem IsMonotoneRelativeTukeyQuotient.mono_right {P' : Set P} {Q₁' Q₂' : Set Q} {φ : P → Q}
    (h : Q₂' ⊆ Q₁') (hφ : IsMonotoneRelativeTukeyQuotient P' Q₁' φ) :
    IsMonotoneRelativeTukeyQuotient P' Q₂' φ :=
  ⟨hφ.1, hφ.2.mono_left h⟩

/-- The identity map on $P$ is a monotone Tukey quotient. -/
theorem IsMonotoneTukeyQuotient.id : IsMonotoneTukeyQuotient (id : P → P) :=
  ⟨monotone_id, fun p ↦ ⟨p, ⟨p, rfl⟩, le_rfl⟩⟩

/-- Composition of monotone Tukey quotients is a monotone Tukey quotient. -/
theorem IsMonotoneTukeyQuotient.comp {φ : P → Q} {χ : Q → R}
    (hχ : IsMonotoneTukeyQuotient χ) (hφ : IsMonotoneTukeyQuotient φ) :
    IsMonotoneTukeyQuotient (χ ∘ φ) := by
  refine ⟨hχ.1.comp hφ.1, fun r ↦ ?_⟩
  rcases hχ.2 r with ⟨_, ⟨q, rfl⟩, hrq⟩
  rcases hφ.2 q with ⟨_, ⟨p, rfl⟩, hqp⟩
  exact ⟨χ (φ p), ⟨p, rfl⟩, hrq.trans (hχ.1 hqp)⟩

end MonotoneTukeyQuotients

section DedekindCompletePosets

/-- A partially ordered set $(Q, \le)$ is *Dedekind complete* if every bounded-above subset
$A \subseteq Q$ admits a least upper bound in $Q$. -/
class IsDedekindCompletePoset (Q : Type*) [PartialOrder Q] : Prop where
  /-- Every bounded-above subset of `Q` admits a least upper bound in `Q`. -/
  exists_isLUB_of_bddAbove : ∀ ⦃A : Set Q⦄, BddAbove A → ∃ s : Q, IsLUB A s

/-- Characterization of `IsDedekindCompletePoset` via least upper bounds of bounded-above
subsets. -/
@[grind =]
theorem isDedekindCompletePoset_iff {Q : Type*} [PartialOrder Q] :
    IsDedekindCompletePoset Q ↔ ∀ A : Set Q, BddAbove A → ∃ s : Q, IsLUB A s :=
  ⟨fun h _ hA ↦ h.exists_isLUB_of_bddAbove hA, fun h ↦ ⟨fun _ hA ↦ h _ hA⟩⟩

/-- In a Dedekind complete poset $Q$, every bounded-above subset $A \subseteq Q$ admits a least
upper bound in $Q$. -/
theorem IsDedekindCompletePoset.exists_isLUB {Q : Type*} [PartialOrder Q]
    [IsDedekindCompletePoset Q] {A : Set Q} (hA : BddAbove A) :
    ∃ s : Q, IsLUB A s :=
  IsDedekindCompletePoset.exists_isLUB_of_bddAbove hA

/-- Every complete lattice is a Dedekind complete poset. -/
theorem IsDedekindCompletePoset.of_completeLattice (Q : Type*) [CompleteLattice Q] :
    IsDedekindCompletePoset Q :=
  ⟨fun A _ ↦ ⟨sSup A, isLUB_sSup A⟩⟩

/-- Low-priority instance equipping every complete lattice with `IsDedekindCompletePoset`. -/
instance (priority := 100) instIsDedekindCompletePosetOfCompleteLattice
    (Q : Type*) [CompleteLattice Q] :
    IsDedekindCompletePoset Q :=
  IsDedekindCompletePoset.of_completeLattice Q

/-- Every conditionally complete lattice possessing a bottom element is a Dedekind complete
poset. -/
theorem IsDedekindCompletePoset.of_conditionallyCompleteLattice (Q : Type*)
    [ConditionallyCompleteLattice Q] [OrderBot Q] :
    IsDedekindCompletePoset Q :=
  ⟨fun A hA ↦ by
    rcases A.eq_empty_or_nonempty with rfl | hne
    · exact ⟨⊥, isLUB_empty⟩
    · exact ⟨sSup A, isLUB_csSup hne hA⟩⟩

/-- Low-priority instance equipping every conditionally complete lattice with `OrderBot` with
`IsDedekindCompletePoset`. -/
instance (priority := 100) instIsDedekindCompletePosetOfConditionallyCompleteLattice
    (Q : Type*) [ConditionallyCompleteLattice Q] [OrderBot Q] :
    IsDedekindCompletePoset Q :=
  IsDedekindCompletePoset.of_conditionallyCompleteLattice Q

/-- Every partial order with a bottom element in which every nonempty upward-directed
bounded-above subset admits a least upper bound and every bounded-above pair admits a least
upper bound is a Dedekind complete poset. -/
theorem IsDedekindCompletePoset.of_directedOn_isLUB (Q : Type*)
    [PartialOrder Q] [OrderBot Q]
    (hdir : ∀ D : Set Q, D.Nonempty → DirectedOn (· ≤ ·) D → BddAbove D → ∃ s : Q, IsLUB D s)
    (hsup : ∀ a b : Q, BddAbove ({a, b} : Set Q) → ∃ c : Q, IsLUB ({a, b} : Set Q) c) :
    IsDedekindCompletePoset Q := by
  refine ⟨fun A ⟨u, hu⟩ ↦ ?_⟩
  let S : Set Q := {x : Q | ∃ F : Finset Q, (↑F : Set Q) ⊆ A ∧ IsLUB (↑F : Set Q) x}
  have hbot : ⊥ ∈ S := ⟨∅, by simp, by simp⟩
  have hSdir : DirectedOn (· ≤ ·) S := by
    rintro x ⟨F₁, hF₁, hx⟩ y ⟨F₂, hF₂, hy⟩
    have hxy_bdd : BddAbove ({x, y} : Set Q) := by
      refine ⟨u, ?_⟩
      rintro z (rfl | rfl)
      · exact hx.2 fun a ha ↦ hu (hF₁ ha)
      · exact hy.2 fun a ha ↦ hu (hF₂ ha)
    rcases hsup x y hxy_bdd with ⟨z, hz⟩
    classical
    have hz_x : x ≤ z := hz.1 (Set.mem_insert x {y})
    have hz_y : y ≤ z := hz.1 (Set.mem_insert_of_mem x (Set.mem_singleton y))
    refine ⟨z, ⟨F₁ ∪ F₂, ?_, ?_⟩, hz_x, hz_y⟩
    · rw [Finset.coe_union]
      exact Set.union_subset hF₁ hF₂
    · refine ⟨fun a ha ↦ ?_, fun w hw ↦ ?_⟩
      · rw [Finset.coe_union] at ha
        rcases ha with ha | ha
        · exact (hx.1 ha).trans hz_x
        · exact (hy.1 ha).trans hz_y
      · refine hz.2 ?_
        rintro t (rfl | rfl)
        · exact hx.2 fun a ha ↦ hw (Finset.coe_union F₁ F₂ ▸ Set.mem_union_left _ ha)
        · exact hy.2 fun a ha ↦ hw (Finset.coe_union F₁ F₂ ▸ Set.mem_union_right _ ha)
  have hSbdd : BddAbove S := ⟨u, fun _ ⟨_, hF, hx⟩ ↦ hx.2 fun _ ha ↦ hu (hF ha)⟩
  rcases hdir S ⟨⊥, hbot⟩ hSdir hSbdd with ⟨s, hs⟩
  refine ⟨s, fun a ha ↦ ?_, fun w hw ↦ ?_⟩
  · have haS : a ∈ S := ⟨{a}, by simpa using ha, by simp⟩
    exact hs.1 haS
  · exact hs.2 fun _ ⟨_, hF, hx⟩ ↦ hx.2 fun _ ha ↦ hw (hF ha)

/-- Every conditionally complete partial order with suprema
(`ConditionallyCompletePartialOrderSup`) and a bottom element in which every bounded-above pair
admits a least upper bound is a Dedekind complete poset. -/
theorem IsDedekindCompletePoset.of_conditionallyCompletePartialOrderSup (Q : Type*)
    [ConditionallyCompletePartialOrderSup Q] [OrderBot Q]
    (hsup : ∀ a b : Q, BddAbove ({a, b} : Set Q) → ∃ c : Q, IsLUB ({a, b} : Set Q) c) :
    IsDedekindCompletePoset Q :=
  IsDedekindCompletePoset.of_directedOn_isLUB Q
    (fun D hne hd hbdd ↦ ⟨sSup D, hd.isLUB_csSup hne hbdd⟩) hsup

/-- Every conditionally complete partial order (`ConditionallyCompletePartialOrder`) with a bottom
element in which every bounded-above pair admits a least upper bound is a Dedekind complete
poset. -/
theorem IsDedekindCompletePoset.of_conditionallyCompletePartialOrder (Q : Type*)
    [ConditionallyCompletePartialOrder Q] [OrderBot Q]
    (hsup : ∀ a b : Q, BddAbove ({a, b} : Set Q) → ∃ c : Q, IsLUB ({a, b} : Set Q) c) :
    IsDedekindCompletePoset Q :=
  IsDedekindCompletePoset.of_conditionallyCompletePartialOrderSup Q hsup

/-- Every nonempty Dedekind complete poset possesses a least element (the least upper bound of the
empty subset). -/
theorem exists_isLeast_univ_of_isDedekindCompletePoset (Q : Type*)
    [PartialOrder Q] [Nonempty Q] [IsDedekindCompletePoset Q] :
    ∃ b : Q, ∀ q : Q, b ≤ q := by
  rcases ‹Nonempty Q› with ⟨q₀⟩
  rcases IsDedekindCompletePoset.exists_isLUB (A := (∅ : Set Q)) ⟨q₀, fun _ h ↦ h.elim⟩ with
    ⟨b, hb⟩
  exact ⟨b, fun _ ↦ hb.2 fun _ h ↦ h.elim⟩

/-- The binary product of two Dedekind complete posets equipped with the coordinatewise partial
order is Dedekind complete. -/
instance instIsDedekindCompletePosetProd (Q₁ Q₂ : Type*)
    [PartialOrder Q₁] [PartialOrder Q₂]
    [IsDedekindCompletePoset Q₁] [IsDedekindCompletePoset Q₂] :
    IsDedekindCompletePoset (Q₁ × Q₂) := by
  refine ⟨fun A ⟨u, hu⟩ ↦ ?_⟩
  have hA₁ : BddAbove (Prod.fst '' A) := by
    refine ⟨u.1, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact (hu hp).1
  have hA₂ : BddAbove (Prod.snd '' A) := by
    refine ⟨u.2, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact (hu hp).2
  rcases IsDedekindCompletePoset.exists_isLUB hA₁ with ⟨s₁, hs₁⟩
  rcases IsDedekindCompletePoset.exists_isLUB hA₂ with ⟨s₂, hs₂⟩
  refine ⟨(s₁, s₂), ⟨fun p hp ↦ ⟨hs₁.1 (Set.mem_image_of_mem Prod.fst hp),
    hs₂.1 (Set.mem_image_of_mem Prod.snd hp)⟩, fun w hw ↦ ⟨hs₁.2 ?_, hs₂.2 ?_⟩⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (hw hp).1
  · rintro _ ⟨p, hp, rfl⟩
    exact (hw hp).2

end DedekindCompletePosets

section MonotoneQuotientTheorem

/-- Gartside–Mamatelashvili monotone quotient theorem (relative form): if $(Q, \le)$ is a Dedekind
complete partial order, then $(P', P) \ge_T (Q', Q)$ holds if and only if there exists a monotone
relative Tukey quotient $\varphi : P \to Q$ from $(P', P)$ to $(Q', Q)$. -/
theorem relTukeyGe_iff_exists_isMonotoneRelativeTukeyQuotient
    {P Q : Type*} [Preorder P] [PartialOrder Q] [IsDedekindCompletePoset Q]
    {P' : Set P} {Q' : Set Q} :
    RelTukeyGe P' Q' ↔ ∃ φ : P → Q, IsMonotoneRelativeTukeyQuotient P' Q' φ := by
  refine ⟨fun hrel ↦ ?_, fun ⟨φ, hφ⟩ ↦ hφ.relTukeyGe⟩
  rw [relTukeyGe_iff_exists_forall_exists_le] at hrel
  rcases hrel with ⟨χ, hχ⟩
  let B : P → Set Q := fun p ↦
    {q' ∈ Q' | ∃ p' ∈ P', p' ≤ p ∧ ∀ r : P, p' ≤ r → q' ≤ χ r}
  have hB_bdd : ∀ p : P, BddAbove (B p) :=
    fun p ↦ ⟨χ p, fun _ ⟨_, _, _, hp'p, hr⟩ ↦ hr p hp'p⟩
  choose φ hφ using fun p ↦ IsDedekindCompletePoset.exists_isLUB (hB_bdd p)
  refine ⟨φ, fun p₁ p₂ hp₁₂ ↦ ?_, fun q' hq' ↦ ?_⟩
  · have hsub : B p₁ ⊆ B p₂ :=
      fun _ ⟨hq', p', hp', hp'₁, hr⟩ ↦ ⟨hq', p', hp', hp'₁.trans hp₁₂, hr⟩
    exact (hφ p₁).2 (upperBounds_mono_set hsub (hφ p₂).1)
  · rcases hχ q' hq' with ⟨p', hp', hr⟩
    exact ⟨φ p', Set.mem_image_of_mem φ hp', (hφ p').1 ⟨hq', p', hp', le_rfl, hr⟩⟩

/-- Explicit-hypothesis relative Gartside–Mamatelashvili monotone quotient theorem: if $(Q, \le)$
satisfies `IsDedekindCompletePoset Q`, then $(P', P) \ge_T (Q', Q)$ if and only if there exists a
monotone map $\varphi : P \to Q$ whose image on $P'$ is cofinal for $Q'$ in $Q$. -/
theorem relTukeyGe_iff_exists_monotone_of_isDedekindCompletePoset
    {P Q : Type*} [Preorder P] [PartialOrder Q] (hQ : IsDedekindCompletePoset Q)
    {P' : Set P} {Q' : Set Q} :
    RelTukeyGe P' Q' ↔ ∃ φ : P → Q, Monotone φ ∧ IsCofinalFor Q' (φ '' P') := by
  simpa only [isMonotoneRelativeTukeyQuotient_iff] using
    (@relTukeyGe_iff_exists_isMonotoneRelativeTukeyQuotient P Q _ _ hQ P' Q')

/-- Gartside–Mamatelashvili monotone quotient theorem (absolute form): if $(Q, \le)$ is a Dedekind
complete partial order, then $P \ge_T Q$ holds if and only if there exists a monotone Tukey
quotient $\varphi : P \to Q$. -/
theorem tukeyGe_iff_exists_isMonotoneTukeyQuotient
    {P Q : Type*} [Preorder P] [PartialOrder Q] [IsDedekindCompletePoset Q] :
    TukeyGe P Q ↔ ∃ φ : P → Q, IsMonotoneTukeyQuotient φ := by
  rw [tukeyGe_iff, relTukeyGe_iff_exists_isMonotoneRelativeTukeyQuotient]
  exact exists_congr fun _ ↦
    isMonotoneTukeyQuotient_iff_isMonotoneRelativeTukeyQuotient_univ.symm

/-- Explicit-hypothesis absolute Gartside–Mamatelashvili monotone quotient theorem: if $(Q, \le)$
satisfies `IsDedekindCompletePoset Q`, then $P \ge_T Q$ if and only if there exists a monotone map
$\varphi : P \to Q$ with cofinal range in $Q$. -/
theorem tukeyGe_iff_exists_monotone_of_isDedekindCompletePoset
    {P Q : Type*} [Preorder P] [PartialOrder Q] (hQ : IsDedekindCompletePoset Q) :
    TukeyGe P Q ↔ ∃ φ : P → Q, Monotone φ ∧ IsCofinal (Set.range φ) := by
  simpa only [isMonotoneTukeyQuotient_iff] using
    (@tukeyGe_iff_exists_isMonotoneTukeyQuotient P Q _ _ hQ)

end MonotoneQuotientTheorem

section NontrivialWitnesses

/-- Non-vacuity witness: `IsDedekindCompletePoset` holds on the nontrivial power-set poset
`Set ℕ`. -/
theorem exists_isDedekindCompletePoset_nontrivial :
    ∃ (Q : Type) (_ : PartialOrder Q) (_ : Nontrivial Q), IsDedekindCompletePoset Q :=
  ⟨Set ℕ, inferInstance, inferInstance, inferInstance⟩

/-- The linearly ordered poset `ℤ` is not Dedekind complete since `ℤ` is nonempty without a least
element. -/
theorem not_isDedekindCompletePoset_int : ¬ IsDedekindCompletePoset ℤ := by
  intro h
  rcases exists_isLeast_univ_of_isDedekindCompletePoset ℤ with ⟨b, hb⟩
  have hle : b ≤ b - 1 := hb (b - 1)
  omega

/-- The poset `{S : Set ℕ // S ≠ {0, 1}}` ordered by inclusion is not Dedekind complete: the pair
`{{0}, {1}}` is bounded above by `{0, 1, 2}` and `{0, 1, 3}` yet admits no least upper bound. -/
theorem not_isDedekindCompletePoset_subtype_ne_pair :
    ¬ IsDedekindCompletePoset {S : Set ℕ // S ≠ ({0, 1} : Set ℕ)} := by
  intro h
  let Q := {S : Set ℕ // S ≠ ({0, 1} : Set ℕ)}
  have h0 : ({0} : Set ℕ) ≠ {0, 1} := fun heq ↦ by
    have hmem : (1 : ℕ) ∈ ({0} : Set ℕ) := heq ▸ Set.mem_insert_of_mem 0 (Set.mem_singleton 1)
    simp at hmem
  have h1 : ({1} : Set ℕ) ≠ {0, 1} := fun heq ↦ by
    have hmem : (0 : ℕ) ∈ ({1} : Set ℕ) := heq ▸ Set.mem_insert 0 {1}
    simp at hmem
  have h012 : ({0, 1, 2} : Set ℕ) ≠ {0, 1} := fun heq ↦ by
    have hmem : (2 : ℕ) ∈ ({0, 1} : Set ℕ) :=
      heq ▸ Set.mem_insert_of_mem 0 (Set.mem_insert_of_mem 1 (Set.mem_singleton 2))
    simp at hmem
  have h013 : ({0, 1, 3} : Set ℕ) ≠ {0, 1} := fun heq ↦ by
    have hmem : (3 : ℕ) ∈ ({0, 1} : Set ℕ) :=
      heq ▸ Set.mem_insert_of_mem 0 (Set.mem_insert_of_mem 1 (Set.mem_singleton 3))
    simp at hmem
  let q₀ : Q := ⟨{0}, h0⟩
  let q₁ : Q := ⟨{1}, h1⟩
  let u₂ : Q := ⟨{0, 1, 2}, h012⟩
  let u₃ : Q := ⟨{0, 1, 3}, h013⟩
  have hbdd2 : u₂ ∈ upperBounds ({q₀, q₁} : Set Q) := by
    rintro q (rfl | rfl) x hx <;> simp_all [q₀, q₁, u₂]
  have hbdd3 : u₃ ∈ upperBounds ({q₀, q₁} : Set Q) := by
    rintro q (rfl | rfl) x hx <;> simp_all [q₀, q₁, u₃]
  rcases h.exists_isLUB ⟨u₂, hbdd2⟩ with ⟨s, hs⟩
  have hs0 : (0 : ℕ) ∈ s.val := hs.1 (Set.mem_insert q₀ {q₁}) (Set.mem_singleton 0)
  have hs1 : (1 : ℕ) ∈ s.val :=
    hs.1 (Set.mem_insert_of_mem q₀ (Set.mem_singleton q₁)) (Set.mem_singleton 1)
  have hsu2 : s.val ⊆ {0, 1, 2} := hs.2 hbdd2
  have hsu3 : s.val ⊆ {0, 1, 3} := hs.2 hbdd3
  apply s.property
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rcases hx with rfl | rfl <;> assumption⟩
  have hx2 : x = 0 ∨ x = 1 ∨ x = 2 := by simpa using hsu2 hx
  have hx3 : x = 0 ∨ x = 1 ∨ x = 3 := by simpa using hsu3 hx
  omega

/-- Non-tautology witness with both `OrderBot` and `OrderTop`: a nontrivial bounded poset need not
be Dedekind complete. -/
theorem exists_not_isDedekindCompletePoset_orderBot_orderTop :
    ∃ (Q : Type) (_ : PartialOrder Q) (_ : OrderBot Q) (_ : OrderTop Q) (_ : Nontrivial Q),
      ¬ IsDedekindCompletePoset Q := by
  let Q := {S : Set ℕ // S ≠ ({0, 1} : Set ℕ)}
  have hempty : (∅ : Set ℕ) ≠ {0, 1} := fun heq ↦ by
    have hmem : (0 : ℕ) ∈ (∅ : Set ℕ) := heq ▸ Set.mem_insert 0 {1}
    exact Set.notMem_empty 0 hmem
  have huniv : (Set.univ : Set ℕ) ≠ {0, 1} := fun heq ↦ by
    have hmem : (2 : ℕ) ∈ ({0, 1} : Set ℕ) := heq ▸ Set.mem_univ 2
    simp at hmem
  let instBot : OrderBot Q :=
    { bot := ⟨∅, hempty⟩
      bot_le := fun s ↦ Set.empty_subset s.val }
  let instTop : OrderTop Q :=
    { top := ⟨Set.univ, huniv⟩
      le_top := fun s ↦ Set.subset_univ s.val }
  have hnt : Nontrivial Q :=
    ⟨⟨∅, hempty⟩, ⟨Set.univ, huniv⟩, fun h ↦ by
      have hval : (∅ : Set ℕ) = Set.univ := congrArg Subtype.val h
      have hmem : (0 : ℕ) ∈ (∅ : Set ℕ) := hval ▸ Set.mem_univ 0
      exact Set.notMem_empty 0 hmem⟩
  exact ⟨Q, inferInstance, instBot, instTop, hnt, not_isDedekindCompletePoset_subtype_ne_pair⟩

/-- Non-tautology witness: `IsDedekindCompletePoset` fails on a nontrivial partial order. -/
theorem exists_not_isDedekindCompletePoset_nontrivial :
    ∃ (Q : Type) (_ : PartialOrder Q) (_ : Nontrivial Q), ¬ IsDedekindCompletePoset Q :=
  ⟨ℤ, inferInstance, inferInstance, not_isDedekindCompletePoset_int⟩

/-- Non-vacuity witness: `IsMonotoneRelativeTukeyQuotient` holds for `fun n ↦ n + 1` on
`(univ, ℕ)`. -/
theorem exists_isMonotoneRelativeTukeyQuotient_nontrivial :
    ∃ (P : Type) (_ : Preorder P) (_ : Nontrivial P) (P' : Set P) (φ : P → P),
      P'.Nonempty ∧ IsMonotoneRelativeTukeyQuotient P' P' φ :=
  ⟨ℕ, inferInstance, inferInstance, Set.univ, fun n ↦ n + 1, Set.univ_nonempty,
    fun _ _ h ↦ Nat.add_le_add_right h 1,
    fun q _ ↦ ⟨q + 1, Set.mem_image_of_mem _ (Set.mem_univ q), Nat.le_succ q⟩⟩

/-- Non-tautology witness: `IsMonotoneRelativeTukeyQuotient` fails for `fun _ ↦ 0` on
`(univ, ℕ)`. -/
theorem exists_not_isMonotoneRelativeTukeyQuotient_nontrivial :
    ∃ (P : Type) (_ : Preorder P) (_ : Nontrivial P) (P' : Set P) (φ : P → P),
      ¬ IsMonotoneRelativeTukeyQuotient P' P' φ := by
  refine ⟨ℕ, inferInstance, inferInstance, Set.univ, fun _ ↦ 0, ?_⟩
  rw [isMonotoneRelativeTukeyQuotient_iff]
  rintro ⟨_, hcof⟩
  rcases hcof (Set.mem_univ 1) with ⟨_, ⟨_, _, rfl⟩, hle⟩
  exact Nat.not_succ_le_zero 0 hle

/-- Non-vacuity witness: `IsMonotoneTukeyQuotient` holds for `fun n ↦ n + 1` on `ℕ`. -/
theorem exists_isMonotoneTukeyQuotient_nontrivial :
    ∃ (P : Type) (_ : Preorder P) (_ : Nontrivial P) (φ : P → P),
      IsMonotoneTukeyQuotient φ :=
  ⟨ℕ, inferInstance, inferInstance, fun n ↦ n + 1,
    fun _ _ h ↦ Nat.add_le_add_right h 1,
    fun q ↦ ⟨q + 1, ⟨q, rfl⟩, Nat.le_succ q⟩⟩

/-- Non-tautology witness: `IsMonotoneTukeyQuotient` fails for `fun _ ↦ 0` on `ℕ`. -/
theorem exists_not_isMonotoneTukeyQuotient_nontrivial :
    ∃ (P : Type) (_ : Preorder P) (_ : Nontrivial P) (φ : P → P),
      ¬ IsMonotoneTukeyQuotient φ := by
  refine ⟨ℕ, inferInstance, inferInstance, fun _ ↦ 0, ?_⟩
  rw [isMonotoneTukeyQuotient_iff]
  rintro ⟨_, hcof⟩
  rcases hcof 1 with ⟨_, ⟨_, rfl⟩, hle⟩
  exact Nat.not_succ_le_zero 0 hle

/-- Separation witness: an absolute Tukey quotient on `ℕ` need not be monotone. -/
theorem exists_isTukeyQuotient_not_monotone_nontrivial :
    ∃ (P : Type) (_ : Preorder P) (_ : Nontrivial P) (φ : P → P),
      IsTukeyQuotient φ ∧ ¬ Monotone φ := by
  refine ⟨ℕ, inferInstance, inferInstance, fun n ↦ if n = 0 then 2 else n, ?_, ?_⟩
  · rw [isTukeyQuotient_iff_forall_exists_le]
    refine fun q ↦ ⟨q + 1, fun p hp ↦ ?_⟩
    have hp0 : p ≠ 0 := by omega
    simp only [hp0, ↓reduceIte]
    omega
  · intro hmono
    have hle := hmono (Nat.zero_le 1)
    simp at hle

end NontrivialWitnesses

end PaperLib.Order
