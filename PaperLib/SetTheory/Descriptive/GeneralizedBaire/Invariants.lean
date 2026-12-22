/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Descriptive.GeneralizedBaire.Combinatorics

/-!
# Generalized Cardinal Invariants, Towers, and Scales on Regular Cardinals

This module develops generalized cardinal characteristics of `κ.ord.ToType` for regular cardinals
`κ : Cardinal.{u}`, including equivalent characterizations across $\kappa^\kappa$,
$\kappa^{\uparrow\kappa}$, and $[\kappa]^\kappa$, existence of $\kappa$-towers of cardinality at
most $2^\kappa$ for uncountable regular $\kappa$, regularity of $\mathfrak{b}_\kappa$, existence
and $\mathfrak{b}_\kappa$-unboundedness of $\mathfrak{b}_\kappa$-scales, and the cardinal
inequality chain
$\kappa^+ \le \mathfrak{p}_\kappa \le \mathfrak{t}_\kappa \le \mathfrak{b}_\kappa \le
\mathfrak{d}_\kappa \le 2^\kappa$. All results are proved under standard Lean axioms.

## Main definitions

* `Cardinal.kappaBoundingNumber`: the generalized bounding number $\mathfrak{b}_\kappa$.
* `Cardinal.kappaDominatingNumber`: the generalized dominating number $\mathfrak{d}_\kappa$.
* `Cardinal.kappaPseudoIntersectionNumber`: the generalized pseudointersection number
  $\mathfrak{p}_\kappa$.
* `Cardinal.IsKappaTowerSeq`, `Cardinal.IsKappaTower`, `Cardinal.IsUnboundedKappaTower`,
  `Cardinal.kappaTowerNumber`: $\kappa$-towers, unbounded $\kappa$-towers, and the generalized
  tower number $\mathfrak{t}_\kappa$.
* `Cardinal.IsBoundingScaleSeq`, `Cardinal.IsBoundingScale`: $\mathfrak{b}_\kappa$-scale sequences
  and $\mathfrak{b}_\kappa$-scales in $[\kappa]^\kappa$.
* `Cardinal.IsLambdaUnbounded`, `Cardinal.IsLambdaUnboundedLarge`: $\lambda$-unbounded families in
  $\kappa^\kappa$ and $[\kappa]^\kappa$.

## Main results

* `Cardinal.not_isBoundedModSmall_strictMonoFuns`,
  `Cardinal.isDominatingModSmall_strictMonoFuns`,
  `Cardinal.kappaBoundingNumber_eq_sInf_strictMono`,
  `Cardinal.kappaBoundingNumber_eq_sInf_largeSubsets`,
  `Cardinal.kappaDominatingNumber_eq_sInf_strictMono`,
  `Cardinal.kappaDominatingNumber_eq_sInf_largeSubsets`: equivalent formulations of
  $\mathfrak{b}_\kappa$ and $\mathfrak{d}_\kappa$ across $\kappa^\kappa$,
  $\kappa^{\uparrow\kappa}$, and $[\kappa]^\kappa$.
* `Cardinal.isBoundedModSmall_of_card_lt_kappaBoundingNumber`,
  `Cardinal.not_isDominatingModSmall_of_card_lt_kappaDominatingNumber`,
  `Cardinal.hasKappaPseudoIntersection_of_card_lt_kappaPseudoIntersectionNumber`: threshold
  properties below $\mathfrak{b}_\kappa$, $\mathfrak{d}_\kappa$, and $\mathfrak{p}_\kappa$.
* `Cardinal.kappa_lt_kappaBoundingNumber`, `Cardinal.isRegular_kappaBoundingNumber`,
  `Cardinal.exists_isBoundingScale`, `Cardinal.exists_isDominatingLargeSubsets_card_eq`,
  `Cardinal.isLambdaUnbounded_of_isBoundingScaleSeq`,
  `Cardinal.isLambdaUnbounded_of_isBoundingScale`: regularity of $\mathfrak{b}_\kappa$, existence
  and $\mathfrak{b}_\kappa$-unboundedness of $\mathfrak{b}_\kappa$-scales, and minimal dominating
  families in $[\kappa]^\kappa$.
* `Cardinal.exists_isKappaTower_of_isRegular`,
  `Cardinal.succ_le_kappaPseudoIntersectionNumber`,
  `Cardinal.kappaPseudoIntersectionNumber_le_kappaTowerNumber`,
  `Cardinal.kappaTowerNumber_le_kappaBoundingNumber`,
  `Cardinal.kappaBoundingNumber_le_kappaDominatingNumber`,
  `Cardinal.kappaDominatingNumber_le_two_power`: existence of $\kappa$-towers of size
  $\le 2^\kappa$ for uncountable regular $\kappa$ and the inequality chain
  $\kappa^+ \le \mathfrak{p}_\kappa \le \mathfrak{t}_\kappa \le \mathfrak{b}_\kappa \le
  \mathfrak{d}_\kappa \le 2^\kappa$.
* `Cardinal.not_isBoundedModSmall_strictMonoFuns_aleph0`,
  `Cardinal.isDominatingModSmall_strictMonoFuns_aleph0`: benchmark instances at $\kappa = \aleph_0$.

## References

* J. Cummings and S. Shelah, *Cardinal invariants above the continuum*, Ann. Pure Appl. Logic
  **75** (1995), 251–268, `doi:10.1016/0168-0072(95)00003-y`.
* T. Bartoszyński and H. Judah, *Set Theory: On the Structure of the Real Line*, A K Peters,
  Wellesley, MA, 1995, ISBN 1-56881-044-X, `doi:10.1201/9781439863466`.
* T. Jech, *Set Theory*, 3rd millennium ed., Springer-Verlag, Berlin, 2003,
  ISBN 978-3-540-44085-7, `doi:10.1007/3-540-44761-x`.
* Ayelet Amsalem, Adi Jarden, Michał Pawlikowski, Piotr Szewczak, Boaz Tsaban, et al.,
  *Combinatorial covering properties in an uncountable setting: canonical examples*,
  arXiv:2606.16937 (2026) (source licensed under CC BY 4.0).
-/

public section

open Function Order Ordinal Set
open scoped Cardinal Ordinal

universe u

namespace Cardinal

variable {κ : Cardinal.{u}}

/-! ### 1. Generalized cardinal invariants, towers, scales, and `lam`-unboundedness -/

section InvariantsAndStructures

variable (κ) in
/-- The generalized bounding number $\mathfrak{b}_\kappa$. -/
@[expose] noncomputable def kappaBoundingNumber : Cardinal.{u} :=
  sInf {μ : Cardinal.{u} |
    ∃ A : Set (κ.ord.ToType → κ.ord.ToType), #A = μ ∧ ¬ IsBoundedModSmall κ A}

/-- Definitional unfolding of `kappaBoundingNumber`. -/
theorem kappaBoundingNumber_def (κ : Cardinal.{u}) :
    kappaBoundingNumber κ = sInf {μ : Cardinal.{u} | ∃ A : Set (κ.ord.ToType → κ.ord.ToType),
      #A = μ ∧ ¬ IsBoundedModSmall κ A} := rfl

variable (κ) in
/-- The generalized dominating number $\mathfrak{d}_\kappa$. -/
@[expose] noncomputable def kappaDominatingNumber : Cardinal.{u} :=
  sInf {μ : Cardinal.{u} |
    ∃ A : Set (κ.ord.ToType → κ.ord.ToType), #A = μ ∧ IsDominatingModSmall κ A}

/-- Definitional unfolding of `kappaDominatingNumber`. -/
theorem kappaDominatingNumber_def (κ : Cardinal.{u}) :
    kappaDominatingNumber κ = sInf {μ : Cardinal.{u} | ∃ A : Set (κ.ord.ToType → κ.ord.ToType),
      #A = μ ∧ IsDominatingModSmall κ A} := rfl

variable (κ) in
/-- The generalized pseudointersection number $\mathfrak{p}_\kappa$. -/
@[expose] noncomputable def kappaPseudoIntersectionNumber : Cardinal.{u} :=
  sInf {μ : Cardinal.{u} | ∃ A : Set (Set κ.ord.ToType),
    #A = μ ∧ IsKappaCentered κ A ∧ ¬ HasKappaPseudoIntersection κ A}

/-- Definitional unfolding of `kappaPseudoIntersectionNumber`. -/
theorem kappaPseudoIntersectionNumber_def (κ : Cardinal.{u}) :
    kappaPseudoIntersectionNumber κ = sInf {μ : Cardinal.{u} | ∃ A : Set (Set κ.ord.ToType),
      #A = μ ∧ IsKappaCentered κ A ∧ ¬ HasKappaPseudoIntersection κ A} := rfl

/-- A `lam`-indexed sequence `x` is a `κ`-tower sequence. -/
@[expose] def IsKappaTowerSeq (κ : Cardinal.{u}) {lam : Ordinal.{u}}
    (x : lam.ToType → Set κ.ord.ToType) : Prop :=
  (∀ α, x α ∈ largeSubsets κ) ∧ (∀ α β, α < β → SubsetModSmall κ (x β) (x α)) ∧
    IsKappaCentered κ (Set.range x) ∧ ¬ HasKappaPseudoIntersection κ (Set.range x)

/-- Definitional unfolding of `IsKappaTowerSeq`. -/
theorem isKappaTowerSeq_def (κ : Cardinal.{u}) {lam : Ordinal.{u}}
    (x : lam.ToType → Set κ.ord.ToType) :
    IsKappaTowerSeq κ x = ((∀ α, x α ∈ largeSubsets κ) ∧
      (∀ α β, α < β → SubsetModSmall κ (x β) (x α)) ∧
      IsKappaCentered κ (Set.range x) ∧ ¬ HasKappaPseudoIntersection κ (Set.range x)) := rfl

/-- Characterization of `IsKappaTowerSeq`. -/
@[simp, grind =] theorem isKappaTowerSeq_iff {lam : Ordinal.{u}}
    {x : lam.ToType → Set κ.ord.ToType} :
    IsKappaTowerSeq κ x ↔ (∀ α, x α ∈ largeSubsets κ) ∧
      (∀ α β, α < β → SubsetModSmall κ (x β) (x α)) ∧
      IsKappaCentered κ (Set.range x) ∧ ¬ HasKappaPseudoIntersection κ (Set.range x) := Iff.rfl

/-- A family `X ⊆ Set κ.ord.ToType` is a `κ`-tower if it is the range of some `IsKappaTowerSeq`. -/
@[expose] def IsKappaTower (κ : Cardinal.{u}) (X : Set (Set κ.ord.ToType)) : Prop :=
  ∃ (lam : Ordinal.{u}) (x : lam.ToType → Set κ.ord.ToType), Set.range x = X ∧ IsKappaTowerSeq κ x

/-- Definitional unfolding of `IsKappaTower`. -/
theorem isKappaTower_def (κ : Cardinal.{u}) (X : Set (Set κ.ord.ToType)) :
    IsKappaTower κ X = (∃ (lam : Ordinal.{u}) (x : lam.ToType → Set κ.ord.ToType),
      Set.range x = X ∧ IsKappaTowerSeq κ x) := rfl

/-- Characterization of `IsKappaTower`. -/
@[simp, grind =] theorem isKappaTower_iff {X : Set (Set κ.ord.ToType)} :
    IsKappaTower κ X ↔ ∃ (lam : Ordinal.{u}) (x : lam.ToType → Set κ.ord.ToType),
      Set.range x = X ∧ IsKappaTowerSeq κ x := Iff.rfl

/-- Every `κ`-tower is `κ`-centered. -/
theorem IsKappaTower.isKappaCentered {X : Set (Set κ.ord.ToType)} (hX : IsKappaTower κ X) :
    IsKappaCentered κ X := by
  obtain ⟨_, x, rfl, hx⟩ := hX
  exact hx.2.2.1

/-- No `κ`-tower has a `κ`-pseudointersection. -/
theorem IsKappaTower.not_hasKappaPseudoIntersection {X : Set (Set κ.ord.ToType)}
    (hX : IsKappaTower κ X) : ¬ HasKappaPseudoIntersection κ X := by
  obtain ⟨_, x, rfl, hx⟩ := hX
  exact hx.2.2.2

variable (κ) in
/-- The generalized tower number $\mathfrak{t}_\kappa$. -/
@[expose] noncomputable def kappaTowerNumber : Cardinal.{u} :=
  sInf {μ : Cardinal.{u} | ∃ X : Set (Set κ.ord.ToType), #X = μ ∧ IsKappaTower κ X}

/-- Definitional unfolding of `kappaTowerNumber`. -/
theorem kappaTowerNumber_def (κ : Cardinal.{u}) :
    kappaTowerNumber κ =
      sInf {μ : Cardinal.{u} | ∃ X : Set (Set κ.ord.ToType), #X = μ ∧ IsKappaTower κ X} := rfl

/-- A `κ`-tower `X` that is not bounded modulo `< κ` in `largeSubsets κ`. -/
@[expose] def IsUnboundedKappaTower (κ : Cardinal.{u}) (X : Set (Set κ.ord.ToType)) : Prop :=
  IsKappaTower κ X ∧ ¬ IsBoundedLargeSubsets κ X

/-- Definitional unfolding of `IsUnboundedKappaTower`. -/
theorem isUnboundedKappaTower_def (κ : Cardinal.{u}) (X : Set (Set κ.ord.ToType)) :
    IsUnboundedKappaTower κ X = (IsKappaTower κ X ∧ ¬ IsBoundedLargeSubsets κ X) := rfl

/-- Characterization of `IsUnboundedKappaTower`. -/
@[simp, grind =] theorem isUnboundedKappaTower_iff {X : Set (Set κ.ord.ToType)} :
    IsUnboundedKappaTower κ X ↔ IsKappaTower κ X ∧ ¬ IsBoundedLargeSubsets κ X := Iff.rfl

/-- A `kappaBoundingNumber κ`-sequence `x` of strictly monotone functions that is unbounded and
`LeModSmall`-increasing. -/
@[expose] def IsBoundingScaleSeq (κ : Cardinal.{u})
    (x : (kappaBoundingNumber κ).ord.ToType → κ.ord.ToType → κ.ord.ToType) : Prop :=
  (∀ α, StrictMono (x α)) ∧ ¬ IsBoundedModSmall κ (Set.range x) ∧
    ∀ α β, α < β → LeModSmall κ (x α) (x β)

/-- Definitional unfolding of `IsBoundingScaleSeq`. -/
theorem isBoundingScaleSeq_def (κ : Cardinal.{u})
    (x : (kappaBoundingNumber κ).ord.ToType → κ.ord.ToType → κ.ord.ToType) :
    IsBoundingScaleSeq κ x = ((∀ α, StrictMono (x α)) ∧ ¬ IsBoundedModSmall κ (Set.range x) ∧
      ∀ α β, α < β → LeModSmall κ (x α) (x β)) := rfl

/-- Characterization of `IsBoundingScaleSeq`. -/
@[simp, grind =] theorem isBoundingScaleSeq_iff
    {x : (kappaBoundingNumber κ).ord.ToType → κ.ord.ToType → κ.ord.ToType} :
    IsBoundingScaleSeq κ x ↔ (∀ α, StrictMono (x α)) ∧ ¬ IsBoundedModSmall κ (Set.range x) ∧
      ∀ α β, α < β → LeModSmall κ (x α) (x β) := Iff.rfl

/-- A subset `X ⊆ Set κ.ord.ToType` consisting of the ranges of an `IsBoundingScaleSeq κ`. -/
@[expose] def IsBoundingScale (κ : Cardinal.{u}) (X : Set (Set κ.ord.ToType)) : Prop :=
  ∃ x : (kappaBoundingNumber κ).ord.ToType → κ.ord.ToType → κ.ord.ToType,
    IsBoundingScaleSeq κ x ∧ X = Set.range (fun α ↦ Set.range (x α))

/-- Definitional unfolding of `IsBoundingScale`. -/
theorem isBoundingScale_def (κ : Cardinal.{u}) (X : Set (Set κ.ord.ToType)) :
    IsBoundingScale κ X = (∃ x : (kappaBoundingNumber κ).ord.ToType → κ.ord.ToType → κ.ord.ToType,
      IsBoundingScaleSeq κ x ∧ X = Set.range (fun α ↦ Set.range (x α))) := rfl

/-- Characterization of `IsBoundingScale`. -/
@[simp, grind =] theorem isBoundingScale_iff {X : Set (Set κ.ord.ToType)} :
    IsBoundingScale κ X ↔
      ∃ x : (kappaBoundingNumber κ).ord.ToType → κ.ord.ToType → κ.ord.ToType,
        IsBoundingScaleSeq κ x ∧ X = Set.range (fun α ↦ Set.range (x α)) := Iff.rfl

/-- A family `X` of functions is `lam`-unbounded. -/
@[expose] def IsLambdaUnbounded (κ lam : Cardinal.{u})
    (X : Set (κ.ord.ToType → κ.ord.ToType)) : Prop :=
  lam ≤ #X ∧ ∀ g : κ.ord.ToType → κ.ord.ToType, #{x ∈ X | LeModSmall κ x g} < lam

/-- Definitional unfolding of `IsLambdaUnbounded`. -/
theorem isLambdaUnbounded_def (κ lam : Cardinal.{u}) (X : Set (κ.ord.ToType → κ.ord.ToType)) :
    IsLambdaUnbounded κ lam X =
      (lam ≤ #X ∧ ∀ g : κ.ord.ToType → κ.ord.ToType, #{x ∈ X | LeModSmall κ x g} < lam) := rfl

/-- Characterization of `IsLambdaUnbounded`. -/
@[simp, grind =] theorem isLambdaUnbounded_iff {lam : Cardinal.{u}}
    {X : Set (κ.ord.ToType → κ.ord.ToType)} :
    IsLambdaUnbounded κ lam X ↔
      lam ≤ #X ∧ ∀ g : κ.ord.ToType → κ.ord.ToType, #{x ∈ X | LeModSmall κ x g} < lam := Iff.rfl

/-- A family `X ⊆ largeSubsets κ` is `lam`-unbounded. -/
@[expose] def IsLambdaUnboundedLarge (κ lam : Cardinal.{u}) (X : Set (Set κ.ord.ToType)) : Prop :=
  X ⊆ largeSubsets κ ∧ lam ≤ #X ∧ ∀ g : κ.ord.ToType → κ.ord.ToType,
    #{x ∈ X | ∀ f : κ.ord.ToType → κ.ord.ToType,
      StrictMono f → Set.range f = x → LeModSmall κ f g} < lam

/-- Definitional unfolding of `IsLambdaUnboundedLarge`. -/
theorem isLambdaUnboundedLarge_def (κ lam : Cardinal.{u}) (X : Set (Set κ.ord.ToType)) :
    IsLambdaUnboundedLarge κ lam X = (X ⊆ largeSubsets κ ∧ lam ≤ #X ∧
      ∀ g : κ.ord.ToType → κ.ord.ToType, #{x ∈ X | ∀ f : κ.ord.ToType → κ.ord.ToType,
        StrictMono f → Set.range f = x → LeModSmall κ f g} < lam) := rfl

/-- Characterization of `IsLambdaUnboundedLarge`. -/
@[simp, grind =] theorem isLambdaUnboundedLarge_iff {lam : Cardinal.{u}}
    {X : Set (Set κ.ord.ToType)} :
    IsLambdaUnboundedLarge κ lam X ↔ X ⊆ largeSubsets κ ∧ lam ≤ #X ∧
      ∀ g : κ.ord.ToType → κ.ord.ToType, #{x ∈ X | ∀ f : κ.ord.ToType → κ.ord.ToType,
        StrictMono f → Set.range f = x → LeModSmall κ f g} < lam := Iff.rfl

end InvariantsAndStructures

/-! ### 2. Existence theorems, characterizations, regularity, and cardinal inequalities -/

section MainTheorems

private lemma noMaxOrder_ord_toType_of_aleph0_le (hκ : ℵ₀ ≤ κ) : NoMaxOrder κ.ord.ToType := by
  rw [← Ordinal.isSuccPrelimit_type_lt_iff, Ordinal.type_toType]
  exact (isSuccLimit_ord hκ).isSuccPrelimit

private noncomputable def equivOrdToTypeOfCardEq {α : Type u} {A : Set α} {μ : Cardinal.{u}}
    (hA : #A = μ) : μ.ord.ToType ≃ A :=
  Classical.choice (Cardinal.eq.mp (by rw [mk_ord_toType, hA]))

private lemma not_leModSmall_of_forall_lt {f b : κ.ord.ToType → κ.ord.ToType}
    (hlt : ∀ α, b α < f α) : ¬ LeModSmall κ f b := by
  intro hle
  have huniv : {α : κ.ord.ToType | b α < f α} = Set.univ := Set.eq_univ_of_forall hlt
  rw [leModSmall_iff, huniv, mk_univ, mk_ord_toType] at hle
  exact hle.false

private lemma exists_strictMono_mem_of_isCofinal (hκ : κ.IsRegular)
    (C : κ.ord.ToType → Set κ.ord.ToType) (hC : ∀ α, IsCofinal (C α)) :
    ∃ g : κ.ord.ToType → κ.ord.ToType, StrictMono g ∧ ∀ α, g α ∈ C α := by
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType hκ
  have hstep : ∀ (α : κ.ord.ToType) (ih : ∀ β < α, κ.ord.ToType),
      ∃ z ∈ C α, ∀ β (hβ : β < α), ih β hβ < z := fun α ih ↦ by
    have hS : #(Set.range (fun β : Set.Iio α ↦ ih β.val β.property)) < κ :=
      mk_range_le.trans_lt (mk_Iio_lt_ord_toType α)
    obtain ⟨u, hu⟩ := (bddAbove_iff_mk_lt_of_isRegular hκ).mpr hS
    obtain ⟨u', hu'⟩ := exists_gt u
    obtain ⟨z, hzC, huz⟩ := hC α u'
    refine ⟨z, hzC, fun β hβ ↦ ?_⟩
    exact ((hu (Set.mem_range_self (⟨β, hβ⟩ : Set.Iio α))).trans_lt hu').trans_le huz
  let g : κ.ord.ToType → κ.ord.ToType := WellFoundedLT.fix fun α ih ↦ (hstep α ih).choose
  refine ⟨g, fun β α hβα ↦ ?_, fun α ↦ ?_⟩
  · rw [show g α = (hstep α (fun γ _ ↦ g γ)).choose from WellFoundedLT.fix_eq _ α]
    exact (hstep α (fun γ _ ↦ g γ)).choose_spec.2 β hβα
  · rw [show g α = (hstep α (fun γ _ ↦ g γ)).choose from WellFoundedLT.fix_eq _ α]
    exact (hstep α (fun γ _ ↦ g γ)).choose_spec.1

private lemma range_image_subset_largeSubsets {A : Set (κ.ord.ToType → κ.ord.ToType)}
    (hA : A ⊆ strictMonoFuns κ) : Set.range '' A ⊆ largeSubsets κ := by
  rintro _ ⟨f, hf, rfl⟩
  exact range_mem_largeSubsets_of_strictMono (hA hf)

/-- For a regular cardinal `κ`, `strictMonoFuns κ` is not bounded modulo `< κ`. -/
theorem not_isBoundedModSmall_strictMonoFuns (hκ : κ.IsRegular) :
    ¬ IsBoundedModSmall κ (strictMonoFuns κ) := by
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType hκ
  rintro ⟨b, hb⟩
  obtain ⟨f, hfmono, hfge⟩ := exists_strictMono_ge hκ fun α ↦ Order.succ (b α)
  exact not_leModSmall_of_forall_lt
    (fun α ↦ (Order.lt_succ_of_not_isMax (not_isMax (b α))).trans_le (hfge α)) (hb f hfmono)

/-- For a regular cardinal `κ`, `strictMonoFuns κ` is dominating modulo `< κ`. -/
theorem isDominatingModSmall_strictMonoFuns (hκ : κ.IsRegular) :
    IsDominatingModSmall κ (strictMonoFuns κ) := fun f ↦
  let ⟨g, hgmono, hgle⟩ := exists_strictMono_ge hκ f
  ⟨g, hgmono, leModSmall_of_le hκ.pos hgle⟩

private lemma isClub_setOf_isSuccLimit (hκ : κ.IsRegular) (hκ0 : ℵ₀ < κ) :
    IsClub {γ : κ.ord.ToType | Order.IsSuccLimit γ} := by
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType hκ
  have : Nonempty κ.ord.ToType := nonempty_ord_toType_of_isRegular hκ
  let := WellFoundedLT.toOrderBot κ.ord.ToType
  let := WellFoundedLT.conditionallyCompleteLinearOrderBot κ.ord.ToType
  refine ⟨?_, fun a ↦ ?_⟩
  · rw [dirSupClosed_iff_of_linearOrder]
    intro s hs hsne x hxlub
    obtain ⟨y₀, hy₀⟩ := hsne
    obtain ⟨w, hw⟩ := not_isMin_iff.mp (hs hy₀).not_isMin
    refine ⟨not_isMin_iff.mpr ⟨w, hw.trans_le (hxlub.1 hy₀)⟩, fun b hba ↦ ?_⟩
    obtain ⟨y, hys, hby, _⟩ := hxlub.exists_between hba.lt
    exact (hs hys).succ_lt hby |>.trans_le (hxlub.1 hys) |>.ne hba.succ_eq
  · let g : ℕ → κ.ord.ToType := fun n ↦ Order.succ^[n] a
    have hgmono : StrictMono g := strictMono_nat_of_lt_succ fun n ↦ by
      dsimp only [g]
      rw [Function.iterate_succ_apply']
      exact Order.lt_succ_of_not_isMax (not_isMax _)
    have hrg : #(Set.range g) ≤ ℵ₀ := by
      simpa only [lift_uzero, mk_denumerable, lift_aleph0] using mk_range_le_lift (f := g)
    have hlub : IsLUB (Set.range g) (sSup (Set.range g)) := isLUB_csSup (Set.range_nonempty g)
      ((bddAbove_iff_mk_lt_of_isRegular hκ).mpr (hrg.trans_lt hκ0))
    refine ⟨sSup (Set.range g), ⟨not_isMin_iff.mpr ⟨g 0, (hgmono Nat.zero_lt_one).trans_le
      (hlub.1 ⟨1, rfl⟩)⟩, fun b hb ↦ ?_⟩, hlub.1 ⟨0, rfl⟩⟩
    obtain ⟨_, ⟨n, rfl⟩, hbn, _⟩ := hlub.exists_between hb.lt
    exact (Order.succ_le_of_lt hbn).trans_lt
      ((hgmono (Nat.lt_succ_self n)).trans_le (hlub.1 ⟨n + 1, rfl⟩)) |>.ne hb.succ_eq

private lemma exists_shrinkClub (hκ : κ.IsRegular) (hκ0 : ℵ₀ < κ) {b : Set κ.ord.ToType}
    (hb : IsClub b) : ∃ c ⊆ b, IsClub c ∧ ¬ SubsetModSmall κ b c := by
  have hb_large : b ∈ largeSubsets κ := (isCofinal_iff_mk_eq_of_isRegular hκ).mp hb.isCofinal
  let e := enumLarge hκ hb_large
  have he_mono := strictMono_enumLarge hκ hb_large
  let L : Set κ.ord.ToType := {γ : κ.ord.ToType | Order.IsSuccLimit γ}
  have hL : IsClub L := isClub_setOf_isSuccLimit hκ hκ0
  refine ⟨e '' L, fun _ ⟨γ, _, hγ⟩ ↦ hγ ▸ enumLarge_mem hκ hb_large γ, ⟨?_, fun a ↦ ?_⟩, ?_⟩
  · rw [dirSupClosed_iff_of_linearOrder]
    intro t ht htne y hylub
    have hyb : y ∈ b := hb.isLUB_mem
      (ht.trans fun _ ⟨γ, _, hγ⟩ ↦ hγ ▸ enumLarge_mem hκ hb_large γ) htne hylub
    obtain ⟨δ, hδ⟩ := (range_enumLarge hκ hb_large) ▸ hyb
    subst hδ
    obtain ⟨_, hzt⟩ := htne
    obtain ⟨γ₀, _, heγ₀⟩ := ht hzt
    have ht'lub : IsLUB (e ⁻¹' t) δ := ⟨fun γ hγ ↦ he_mono.le_iff_le.mp (hylub.1 hγ),
      fun u hu ↦ he_mono.le_iff_le.mp (hylub.2 fun z hz ↦ by
        obtain ⟨γ, _, rfl⟩ := ht hz
        exact he_mono.monotone (hu hz))⟩
    exact ⟨δ, hL.isLUB_mem (fun γ hγ ↦ by
      obtain ⟨γ', hγ'L, heq⟩ := ht hγ
      rwa [← he_mono.injective heq])
      ⟨γ₀, by rwa [Set.mem_preimage, heγ₀]⟩ ht'lub, rfl⟩
  · obtain ⟨γ, hγL, haγ⟩ := hL.isCofinal a
    exact ⟨e γ, ⟨γ, hγL, rfl⟩, haγ.trans (id_le_enumLarge hκ hb_large γ)⟩
  · have hsub : e '' succOrdSet κ ⊆ b \ (e '' L) := by
      rintro _ ⟨α, hα, rfl⟩
      refine ⟨enumLarge_mem hκ hb_large α, ?_⟩
      rintro ⟨γ, hγL, heq⟩
      rw [he_mono.injective heq] at hγL
      exact hα hγL.isSuccPrelimit
    have hcard : #(e '' succOrdSet κ) = κ := by
      rw [mk_image_eq he_mono.injective, mk_succOrdSet_eq hκ]
    intro hsm
    rw [subsetModSmall_iff] at hsm
    exact hsm.not_ge (hcard.symm.trans_le (mk_le_mk_of_subset hsub))

private lemma hasKappaPseudoIntersection_of_club_prefix (hκ : κ.IsRegular) (hκ0 : ℵ₀ < κ)
    {ι : Type u} [LinearOrder ι] [WellFoundedLT ι]
    (hno : ∀ X : Set (Set κ.ord.ToType), IsKappaTower κ X → #ι < #X)
    (s : ι → Set κ.ord.ToType) (hs_club : ∀ i, IsClub (s i))
    (hs_dec : ∀ i j, i < j → SubsetModSmall κ (s j) (s i)) :
    HasKappaPseudoIntersection κ (Set.range s) := by
  by_contra hpi
  let lam : Ordinal.{u} := typeLT ι
  let iso : lam.ToType ≃o ι :=
    OrderIso.ofRelIsoLT (Ordinal.type_eq.mp (Ordinal.type_toType lam)).some
  let seq : lam.ToType → Set κ.ord.ToType := fun a ↦ s (iso a)
  have hrange : Set.range seq = Set.range s := by
    ext t
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨iso a, ha⟩, fun ⟨i, hi⟩ ↦ ⟨iso.symm i, by simp [seq, hi]⟩⟩
  have hseq : IsKappaTowerSeq κ seq :=
    ⟨fun a ↦ (isCofinal_iff_mk_eq_of_isRegular hκ).mp (hs_club (iso a)).isCofinal,
     fun a b hab ↦ hs_dec (iso a) (iso b) (iso.strictMono hab),
     isKappaCentered_of_forall_isClub hκ hκ0 fun _ ⟨a, ha⟩ ↦ ha ▸ hs_club (iso a), hrange ▸ hpi⟩
  exact (hno (Set.range s) ⟨lam, seq, hrange, hseq⟩).not_ge mk_range_le

/-- For uncountable regular `κ`, there exists a `κ`-tower of cardinality `≤ 2 ^ κ`. -/
theorem exists_isKappaTower_of_isRegular (hκ : κ.IsRegular) (hκ0 : ℵ₀ < κ) :
    ∃ X : Set (Set κ.ord.ToType), IsKappaTower κ X ∧ #X ≤ (2 : Cardinal.{u}) ^ κ := by
  classical
  -- Step 1: Assume every `κ`-tower has size `> 2 ^ κ` and build a strictly `⊆*`-decreasing
  -- sequence of clubs of length `Θ = (2 ^ κ)⁺` by transfinite recursion.
  by_contra! hno
  let Θ : Cardinal.{u} := Order.succ ((2 : Cardinal.{u}) ^ κ)
  let Good := fun (α : Θ.ord.ToType) (ih : ∀ β, β < α → Set κ.ord.ToType) ↦
    (∀ β : Set.Iio α, IsClub (ih β.val β.property)) ∧ (∀ β γ : Set.Iio α, β < γ →
      SubsetModSmall κ (ih γ.val γ.property) (ih β.val β.property) ∧
          ¬ SubsetModSmall κ (ih β.val β.property) (ih γ.val γ.property))
  let step : ∀ (α : Θ.ord.ToType) (ih : ∀ β, β < α → Set κ.ord.ToType), Set κ.ord.ToType :=
    fun α ih ↦ if h : Good α ih then
      let hpi := hasKappaPseudoIntersection_of_club_prefix hκ hκ0
        (fun X hX ↦ (Order.lt_succ_iff.mp (mk_Iio_lt_ord_toType α)).trans_lt (hno X hX))
        (fun β : Set.Iio α ↦ ih β.val β.property) h.1 (fun _ _ hlt ↦ (h.2 _ _ hlt).1)
      let hcl := isKappaPseudoIntersection_dirSupClosure hκ
        (by rintro _ ⟨β, rfl⟩; exact h.1 β) hpi.choose_spec
      (exists_shrinkClub hκ hκ0 hcl.1).choose
    else Set.univ
  let x : Θ.ord.ToType → Set κ.ord.ToType := WellFoundedLT.fix step
  -- Step 2: Verify by transfinite induction that `x` is a strictly decreasing sequence of clubs.
  have hx_prop : ∀ α, IsClub (x α) ∧ ∀ β < α,
      SubsetModSmall κ (x α) (x β) ∧ ¬ SubsetModSmall κ (x β) (x α) := fun α ↦ by
    induction α using WellFoundedLT.induction with | ind α IH =>
    have hgood : Good α (fun β _ ↦ x β) :=
      ⟨fun β ↦ (IH β.val β.property).1, fun β γ hβγ ↦ (IH γ.val γ.property).2 β.val hβγ⟩
    rw [show x α = step α (fun β _ ↦ x β) from WellFoundedLT.fix_eq step α]
    simp only [step, hgood, ↓reduceDIte]
    set hpi := hasKappaPseudoIntersection_of_club_prefix hκ hκ0
      (fun X hX ↦ (Order.lt_succ_iff.mp (mk_Iio_lt_ord_toType α)).trans_lt (hno X hX))
      (fun β : Set.Iio α ↦ x β.val) hgood.1 (fun _ _ hlt ↦ (hgood.2 _ _ hlt).1)
    set hcl := isKappaPseudoIntersection_dirSupClosure hκ
      (by rintro _ ⟨β, rfl⟩; exact hgood.1 β) hpi.choose_spec
    set c_spec := (exists_shrinkClub hκ hκ0 hcl.1).choose_spec
    exact ⟨c_spec.2.1, fun β hβα ↦ ⟨subsetModSmall_trans hκ.aleph0_le
      (subsetModSmall_of_subset hκ.pos c_spec.1) (hcl.2.2 _ ⟨⟨β, hβα⟩, rfl⟩), fun hbc ↦
      c_spec.2.2 (subsetModSmall_trans hκ.aleph0_le (hcl.2.2 _ ⟨⟨β, hβα⟩, rfl⟩) hbc)⟩⟩
  -- Step 3: Injectivity of `x` yields `(2 ^ κ)⁺ ≤ 2 ^ κ`, a contradiction.
  have hinj : Injective x := fun α β heq ↦ by
    rcases lt_trichotomy α β with hlt | rfl | hgt
    · exact False.elim (((hx_prop β).2 α hlt).2 (heq ▸ subsetModSmall_refl hκ.pos (x β)))
    · rfl
    · exact False.elim (((hx_prop α).2 β hgt).2 (heq ▸ subsetModSmall_refl hκ.pos (x α)))
  have hle : Θ ≤ (2 : Cardinal.{u}) ^ κ := (mk_ord_toType Θ).symm.trans_le
    ((mk_le_of_injective hinj).trans (by rw [mk_set, mk_ord_toType]))
  exact (Order.lt_succ ((2 : Cardinal.{u}) ^ κ)).not_ge hle

private lemma mk_strictMonoFuns_inter_eq (hκ : κ.IsRegular) {X : Set (Set κ.ord.ToType)}
    (hX : X ⊆ largeSubsets κ) : #{f ∈ strictMonoFuns κ | Set.range f ∈ X} = #X := by
  let φ : {f ∈ strictMonoFuns κ | Set.range f ∈ X} → X := fun f ↦ ⟨Set.range f.val, f.property.2⟩
  have hbij : Bijective φ := ⟨fun f g hfg ↦ Subtype.ext
    ((StrictMono.range_inj_of_wellFoundedLT f.property.1 g.property.1).mp
        (congrArg Subtype.val hfg)),
    fun x ↦ ⟨⟨enumLarge hκ (hX x.property), strictMono_enumLarge hκ (hX x.property),
      by rw [range_enumLarge]; exact x.property⟩, Subtype.ext (range_enumLarge hκ (hX x.property))⟩⟩
  exact mk_congr (Equiv.ofBijective φ hbij)

private lemma mk_range_image_eq {A : Set (κ.ord.ToType → κ.ord.ToType)}
    (hA : A ⊆ strictMonoFuns κ) : #(Set.range '' A) = #A :=
  mk_image_eq_of_injOn _ _ fun _ hf _ hg hrg ↦
    (StrictMono.range_inj_of_wellFoundedLT (hA hf) (hA hg)).mp hrg

private lemma isDominatingLargeSubsets_largeSubsets (hκ : κ.IsRegular) :
    IsDominatingLargeSubsets κ (largeSubsets κ) := by
  refine ⟨Subset.rfl, fun f ↦ ?_⟩
  obtain ⟨g, hgmono, hfg⟩ := isDominatingModSmall_strictMonoFuns hκ f
  exact ⟨Set.range g, range_mem_largeSubsets_of_strictMono hgmono, fun _ hg'mono hrg' ↦
    (StrictMono.range_inj_of_wellFoundedLT hg'mono hgmono).mp hrg' ▸ hfg⟩

private lemma exists_strictMono_lift_family (hκ : κ.IsRegular)
    (A : Set (κ.ord.ToType → κ.ord.ToType)) :
    ∃ A' ⊆ strictMonoFuns κ, #A' ≤ #A ∧ ∀ f ∈ A, ∃ f' ∈ A', ∀ α, f α ≤ f' α := by
  choose g hgmono hgle using fun f : A ↦ exists_strictMono_ge hκ f.val
  exact ⟨Set.range g, by rintro _ ⟨f, rfl⟩; exact hgmono f, mk_range_le,
    fun f hf ↦ ⟨g ⟨f, hf⟩, Set.mem_range_self _, hgle ⟨f, hf⟩⟩⟩

private lemma kappaBoundingNumber_set_nonempty (hκ : κ.IsRegular) :
    {μ : Cardinal.{u} |
      ∃ A : Set (κ.ord.ToType → κ.ord.ToType), #A = μ ∧ ¬ IsBoundedModSmall κ A}.Nonempty :=
  ⟨#(strictMonoFuns κ), strictMonoFuns κ, rfl, not_isBoundedModSmall_strictMonoFuns hκ⟩

private lemma kappaBoundingNumber_strictMono_nonempty (hκ : κ.IsRegular) :
    {μ : Cardinal.{u} | ∃ A ⊆ strictMonoFuns κ, #A = μ ∧ ¬ IsBoundedModSmall κ A}.Nonempty :=
  ⟨#(strictMonoFuns κ), strictMonoFuns κ, Subset.rfl, rfl, not_isBoundedModSmall_strictMonoFuns hκ⟩

/-- For regular `κ`, `kappaBoundingNumber κ` equals the `sInf` of sizes of unbounded subsets of
`strictMonoFuns κ`. -/
theorem kappaBoundingNumber_eq_sInf_strictMono (hκ : κ.IsRegular) :
    kappaBoundingNumber κ = sInf {μ : Cardinal.{u} | ∃ A ⊆ strictMonoFuns κ,
      #A = μ ∧ ¬ IsBoundedModSmall κ A} := by
  refine le_antisymm (le_csInf (kappaBoundingNumber_strictMono_nonempty hκ) ?_)
    (le_csInf (kappaBoundingNumber_set_nonempty hκ) ?_)
  · rintro μ ⟨A, _, rfl, hnb⟩
    exact csInf_le' ⟨A, rfl, hnb⟩
  · rintro μ ⟨A, rfl, hnb⟩
    obtain ⟨A', hA'sub, hA'le, hlift⟩ := exists_strictMono_lift_family hκ A
    have hA'nb : ¬ IsBoundedModSmall κ A' := fun ⟨b, hb⟩ ↦ hnb ⟨b, fun f hf ↦
      let ⟨f', hf', hle⟩ := hlift f hf
      leModSmall_trans hκ.aleph0_le (leModSmall_of_le hκ.pos hle) (hb f' hf')⟩
    have hle : sInf {μ : Cardinal.{u} |
        ∃ A ⊆ strictMonoFuns κ, #A = μ ∧ ¬ IsBoundedModSmall κ A} ≤ #A' :=
      csInf_le' ⟨A', hA'sub, rfl, hA'nb⟩
    exact hle.trans hA'le

/-- For regular `κ`, `kappaBoundingNumber κ` equals the `sInf` of sizes of unbounded families in
`largeSubsets κ`. -/
theorem kappaBoundingNumber_eq_sInf_largeSubsets (hκ : κ.IsRegular) :
    kappaBoundingNumber κ = sInf {μ : Cardinal.{u} | ∃ X ⊆ largeSubsets κ,
      #X = μ ∧ ¬ IsBoundedLargeSubsets κ X} := by
  rw [kappaBoundingNumber_eq_sInf_strictMono hκ]
  apply le_antisymm
  · have hne_large : ¬ IsBoundedLargeSubsets κ (largeSubsets κ) := by
      intro hb
      rw [isBoundedLarge_iff] at hb
      exact not_isBoundedModSmall_strictMonoFuns hκ ⟨hb.2.choose, fun f hf ↦
        hb.2.choose_spec f ⟨hf, range_mem_largeSubsets_of_strictMono hf⟩⟩
    refine le_csInf ⟨#(largeSubsets κ), largeSubsets κ, Subset.rfl, rfl, hne_large⟩ ?_
    rintro μ ⟨X, hX, rfl, hnb⟩
    exact (mk_strictMonoFuns_inter_eq hκ hX) ▸ csInf_le'
      ⟨{f ∈ strictMonoFuns κ | Set.range f ∈ X}, fun _ h ↦ h.1, rfl,
        fun hb ↦ hnb (isBoundedLarge_iff.mpr ⟨hX, hb⟩)⟩
  · refine le_csInf (kappaBoundingNumber_strictMono_nonempty hκ) ?_
    rintro μ ⟨A, hA, rfl, hnb⟩
    exact (mk_range_image_eq hA) ▸ csInf_le' ⟨Set.range '' A, range_image_subset_largeSubsets hA,
      rfl, fun hb ↦ hnb ((isBoundedLargeSubsets_range_iff hA).mp hb)⟩

private lemma kappaDominatingNumber_strictMono_nonempty (hκ : κ.IsRegular) :
    {μ : Cardinal.{u} | ∃ A ⊆ strictMonoFuns κ, #A = μ ∧ IsDominatingModSmall κ A}.Nonempty :=
  ⟨#(strictMonoFuns κ), strictMonoFuns κ, Subset.rfl, rfl, isDominatingModSmall_strictMonoFuns hκ⟩

/-- For regular `κ`, `kappaDominatingNumber κ` equals the `sInf` of sizes of dominating subsets of
`strictMonoFuns κ`. -/
theorem kappaDominatingNumber_eq_sInf_strictMono (hκ : κ.IsRegular) :
    kappaDominatingNumber κ = sInf {μ : Cardinal.{u} | ∃ A ⊆ strictMonoFuns κ,
      #A = μ ∧ IsDominatingModSmall κ A} := by
  refine le_antisymm (le_csInf (kappaDominatingNumber_strictMono_nonempty hκ) ?_)
    (le_csInf ⟨#(strictMonoFuns κ), strictMonoFuns κ, rfl,
      isDominatingModSmall_strictMonoFuns hκ⟩ ?_)
  · rintro μ ⟨A, _, rfl, hdom⟩
    exact csInf_le' ⟨A, rfl, hdom⟩
  · rintro μ ⟨A, rfl, hdom⟩
    obtain ⟨A', hA'sub, hA'le, hlift⟩ := exists_strictMono_lift_family hκ A
    have hA'dom : IsDominatingModSmall κ A' := fun f ↦
      let ⟨a, haA, hfa⟩ := hdom f
      let ⟨a', ha', hle⟩ := hlift a haA
      ⟨a', ha', leModSmall_trans hκ.aleph0_le hfa (leModSmall_of_le hκ.pos hle)⟩
    have hle : sInf {μ : Cardinal.{u} |
        ∃ A ⊆ strictMonoFuns κ, #A = μ ∧ IsDominatingModSmall κ A} ≤ #A' :=
      csInf_le' ⟨A', hA'sub, rfl, hA'dom⟩
    exact hle.trans hA'le

/-- For regular `κ`, `kappaDominatingNumber κ` equals the `sInf` of sizes of dominating families
in `largeSubsets κ`. -/
theorem kappaDominatingNumber_eq_sInf_largeSubsets (hκ : κ.IsRegular) :
    kappaDominatingNumber κ = sInf {μ : Cardinal.{u} | ∃ X ⊆ largeSubsets κ,
      #X = μ ∧ IsDominatingLargeSubsets κ X} := by
  rw [kappaDominatingNumber_eq_sInf_strictMono hκ]
  apply le_antisymm
  · refine le_csInf ⟨#(largeSubsets κ), largeSubsets κ, Subset.rfl, rfl,
      isDominatingLargeSubsets_largeSubsets hκ⟩ ?_
    rintro μ ⟨X, hX, rfl, hdom⟩
    exact (mk_strictMonoFuns_inter_eq hκ hX) ▸ csInf_le'
      ⟨{f ∈ strictMonoFuns κ | Set.range f ∈ X}, fun _ h ↦ h.1, rfl,
        ((isDominatingLarge_iff hκ).mp hdom).2⟩
  · refine le_csInf (kappaDominatingNumber_strictMono_nonempty hκ) ?_
    rintro μ ⟨A, hA, rfl, hdom⟩
    exact (mk_range_image_eq hA) ▸ csInf_le' ⟨Set.range '' A, range_image_subset_largeSubsets hA,
      rfl, (isDominatingLargeSubsets_range_iff hκ hA).mpr hdom⟩

/-- Every family of functions of cardinality `< kappaBoundingNumber κ` is bounded modulo `< κ`. -/
theorem isBoundedModSmall_of_card_lt_kappaBoundingNumber {A : Set (κ.ord.ToType → κ.ord.ToType)}
    (hA : #A < kappaBoundingNumber κ) : IsBoundedModSmall κ A := by
  by_contra hnb
  exact hA.not_ge (csInf_le' ⟨A, rfl, hnb⟩)

/-- No family of functions of cardinality `< kappaDominatingNumber κ` is dominating modulo
`< κ`. -/
theorem not_isDominatingModSmall_of_card_lt_kappaDominatingNumber
    {A : Set (κ.ord.ToType → κ.ord.ToType)} (hA : #A < kappaDominatingNumber κ) :
    ¬ IsDominatingModSmall κ A := fun hdom ↦ hA.not_ge (csInf_le' ⟨A, rfl, hdom⟩)

/-- Every `κ`-centered family of cardinality `< kappaPseudoIntersectionNumber κ` has a
`κ`-pseudointersection. -/
theorem hasKappaPseudoIntersection_of_card_lt_kappaPseudoIntersectionNumber
    {A : Set (Set κ.ord.ToType)} (hc : IsKappaCentered κ A)
    (hA : #A < kappaPseudoIntersectionNumber κ) : HasKappaPseudoIntersection κ A := by
  by_contra hno
  exact hA.not_ge (csInf_le' ⟨A, rfl, hc, hno⟩)

private lemma exists_surjective_ord_toType {α : Type u} {A : Set α} (hAne : A.Nonempty)
    (hle : #A ≤ κ) : ∃ f : κ.ord.ToType → A, Surjective f := by
  rw [← mk_ord_toType κ, Cardinal.le_def] at hle
  obtain ⟨e⟩ := hle
  have : Nonempty A := hAne.to_subtype
  exact ⟨Function.invFun e, Function.invFun_surjective e.injective⟩

/-- For a regular cardinal `κ`, `κ < kappaBoundingNumber κ`. -/
theorem kappa_lt_kappaBoundingNumber (hκ : κ.IsRegular) : κ < kappaBoundingNumber κ := by
  have hsucc : Order.succ κ ≤ kappaBoundingNumber κ := by
    refine le_csInf (kappaBoundingNumber_set_nonempty hκ) ?_
    rintro μ ⟨A, rfl, hnb⟩
    rw [Order.succ_le_iff]
    by_contra! hle
    apply hnb
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · exact ⟨id, fun _ hf ↦ False.elim hf⟩
    · obtain ⟨f, hf⟩ := exists_surjective_ord_toType hAne hle
      have hpt : ∀ α : κ.ord.ToType, ∃ y : κ.ord.ToType, ∀ β ≤ α, (f β).val α < y := fun α ↦ by
        have hS : #((fun β : Set.Iic α ↦ (f β.val).val α) '' Set.univ) < κ :=
          mk_image_le.trans_lt (mk_univ.symm ▸ mk_Iic_lt_of_isRegular hκ α)
        obtain ⟨u, hu⟩ := (bddAbove_iff_mk_lt_of_isRegular hκ).mpr hS
        have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType hκ
        obtain ⟨y, huy⟩ := exists_gt u
        exact ⟨y, fun β hβα ↦ (hu ⟨⟨β, hβα⟩, Set.mem_univ _, rfl⟩).trans_lt huy⟩
      choose b hb using hpt
      refine ⟨b, fun a ha ↦ ?_⟩
      obtain ⟨β, hβ⟩ := hf ⟨a, ha⟩
      have hsub : {α : κ.ord.ToType | b α < a α} ⊆ Set.Iio β := fun α hlt ↦ by
        by_contra hmem
        have h1 : (f β).val α < b α := hb α β (not_lt.mp (mt Set.mem_Iio.mpr hmem))
        rw [Subtype.ext_iff.mp hβ] at h1
        exact hlt.not_gt h1
      exact (mk_le_mk_of_subset hsub).trans_lt (mk_Iio_lt_ord_toType β)
  exact (Order.lt_succ κ).trans_le hsucc

/-- For regular `κ`, `kappaBoundingNumber κ` is regular and strictly greater than `κ`. -/
theorem isRegular_kappaBoundingNumber (hκ : κ.IsRegular) :
    (kappaBoundingNumber κ).IsRegular ∧ κ < kappaBoundingNumber κ := by
  have hlt := kappa_lt_kappaBoundingNumber hκ
  have hinf : ℵ₀ ≤ kappaBoundingNumber κ := hκ.aleph0_le.trans hlt.le
  refine ⟨⟨hinf, ?_⟩, hlt⟩
  -- Step 1: Assume `cf(b_κ) < b_κ`, fix an unbounded family `A` of size `b_κ` and a cofinal
  -- subset `C ⊆ b_κ.ord.ToType` of size `cf(b_κ)`.
  by_contra! hcof
  obtain ⟨A, hAcard, hAnb⟩ := csInf_mem (kappaBoundingNumber_set_nonempty hκ)
  let lam := kappaBoundingNumber κ
  change #A = lam at hAcard
  have : NoMaxOrder lam.ord.ToType := noMaxOrder_ord_toType_of_aleph0_le hinf
  obtain ⟨C, hCcof, hCtype⟩ := Ordinal.exists_ord_cof_eq lam.ord.ToType
  have hCcard : #C = lam.ord.cof := by
    rw [← Ordinal.card_type (· < · : C → C → Prop), hCtype, Ordinal.cof_toType, card_ord]
  let e : lam.ord.ToType ≃ A := equivOrdToTypeOfCardEq hAcard
  -- Step 2: Bound each initial segment `< c` (`c ∈ C`), then bound the `|C| < b_κ` resulting
  -- bounds to contradict unboundedness of `A`.
  have hpiece : ∀ c : C,
      ∃ b : κ.ord.ToType → κ.ord.ToType, ∀ α < c.val, LeModSmall κ (e α).val b := by
    intro c
    have hAc : #((fun α : Set.Iio c.val ↦ (e α.val).val) '' Set.univ) < lam :=
      mk_image_le.trans_lt (mk_univ.symm ▸ mk_Iio_lt_ord_toType c.val)
    obtain ⟨b, hb⟩ := isBoundedModSmall_of_card_lt_kappaBoundingNumber hAc
    exact ⟨b, fun α hα ↦ hb _ ⟨⟨α, hα⟩, Set.mem_univ _, rfl⟩⟩
  choose bc hbc using hpiece
  obtain ⟨b, hb⟩ := isBoundedModSmall_of_card_lt_kappaBoundingNumber
    (mk_range_le.trans_lt (hCcard ▸ hcof))
  apply hAnb
  refine ⟨b, fun a ha ↦ ?_⟩
  obtain ⟨α, hα⟩ := e.surjective ⟨a, ha⟩
  have hmem : α ∈ ⋃ c ∈ C, Set.Iio c :=
    (isCofinal_iff_iUnion_Iio_eq_univ.mp hCcof).symm ▸ Set.mem_univ α
  obtain ⟨c, hcC, hαc⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hmem
  have h1 := hbc ⟨c, hcC⟩ α hαc
  rw [Subtype.ext_iff.mp hα] at h1
  exact leModSmall_trans hκ.aleph0_le h1 (hb (bc ⟨c, hcC⟩) (Set.mem_range_self _))

/-- For a regular cardinal `κ`, there exists a $\mathfrak{b}_\kappa$-scale. -/
theorem exists_isBoundingScale (hκ : κ.IsRegular) :
    ∃ X : Set (Set κ.ord.ToType), IsBoundingScale κ X := by
  classical
  -- Step 1: Enumerate an unbounded subfamily `A ⊆ strictMonoFuns κ` of size `b_κ` and define
  -- `x α` recursively to dominate `(e α).1` and all previous `x β` (`β < α`).
  obtain ⟨hreg, _⟩ := isRegular_kappaBoundingNumber hκ
  obtain ⟨A, _, hAcard, hAnb⟩ := (kappaBoundingNumber_eq_sInf_strictMono hκ).symm ▸
    csInf_mem (kappaBoundingNumber_strictMono_nonempty hκ)
  let e : (kappaBoundingNumber κ).ord.ToType ≃ A := equivOrdToTypeOfCardEq hAcard
  have hstep : ∀ (α : (kappaBoundingNumber κ).ord.ToType)
      (ih : ∀ β < α, κ.ord.ToType → κ.ord.ToType),
      ∃ g : κ.ord.ToType → κ.ord.ToType, StrictMono g ∧ LeModSmall κ (e α).val g ∧
        ∀ β (hβ : β < α), LeModSmall κ (ih β hβ) g := fun α ih ↦ by
    have h1 : #({(e α).val} : Set (κ.ord.ToType → κ.ord.ToType)) < kappaBoundingNumber κ := by
      rw [mk_singleton]
      exact one_lt_aleph0.trans_le hreg.aleph0_le
    have h2 : #(Set.range (fun β : Set.Iio α ↦ ih β.val β.property)) < kappaBoundingNumber κ :=
      mk_range_le.trans_lt (mk_Iio_lt_ord_toType α)
    have hS : #(({(e α).val} : Set (κ.ord.ToType → κ.ord.ToType)) ∪
        Set.range (fun β : Set.Iio α ↦ ih β.val β.property) : Set (κ.ord.ToType → κ.ord.ToType)) <
        kappaBoundingNumber κ :=
      (mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hreg.aleph0_le h1 h2)
    obtain ⟨g, hgmono, hg⟩ := (isBoundedModSmall_iff_exists_strictMono hκ).mp
      (isBoundedModSmall_of_card_lt_kappaBoundingNumber hS)
    exact ⟨g, hgmono, hg _ (Set.mem_union_left _ rfl),
      fun β hβ ↦ hg _ (Set.mem_union_right _ ⟨⟨β, hβ⟩, rfl⟩)⟩
  let x : (kappaBoundingNumber κ).ord.ToType → κ.ord.ToType → κ.ord.ToType :=
    WellFoundedLT.fix fun α ih ↦ (hstep α ih).choose
  -- Step 2: Unpack the recursion specification and verify `x` is unbounded.
  have hx_spec : ∀ α, StrictMono (x α) ∧ LeModSmall κ (e α).val (x α) ∧
      ∀ β < α, LeModSmall κ (x β) (x α) := fun α ↦ by
    rw [show x α = (hstep α (fun β _ ↦ x β)).choose from WellFoundedLT.fix_eq _ α]
    exact (hstep α (fun β _ ↦ x β)).choose_spec
  have hnb : ¬ IsBoundedModSmall κ (Set.range x) := fun ⟨b, hb⟩ ↦ hAnb ⟨b, fun a ha ↦ by
    obtain ⟨α, hα⟩ := e.surjective ⟨a, ha⟩
    have h1 := (hx_spec α).2.1
    rw [Subtype.ext_iff.mp hα] at h1
    exact leModSmall_trans hκ.aleph0_le h1 (hb (x α) (Set.mem_range_self α))⟩
  exact ⟨_, x, ⟨fun α ↦ (hx_spec α).1, hnb, fun α β hαβ ↦ (hx_spec β).2.2 α hαβ⟩, rfl⟩

/-- For regular `κ`, there exists a dominating `D ⊆ largeSubsets κ` of size
`kappaDominatingNumber κ`. -/
theorem exists_isDominatingLargeSubsets_card_eq (hκ : κ.IsRegular) :
    ∃ D : Set (Set κ.ord.ToType), IsDominatingLargeSubsets κ D ∧ #D = kappaDominatingNumber κ := by
  have hne : {μ : Cardinal.{u} |
      ∃ X ⊆ largeSubsets κ, #X = μ ∧ IsDominatingLargeSubsets κ X}.Nonempty :=
    ⟨#(largeSubsets κ), largeSubsets κ, Subset.rfl, rfl, isDominatingLargeSubsets_largeSubsets hκ⟩
  obtain ⟨D, _, hDcard, hDdom⟩ :=
    (kappaDominatingNumber_eq_sInf_largeSubsets hκ).symm ▸ csInf_mem hne
  exact ⟨D, hDdom, hDcard⟩

/-- Every $\mathfrak{b}_\kappa$-scale sequence is $\mathfrak{b}_\kappa$-unbounded and has range
of cardinality `kappaBoundingNumber κ`. -/
theorem isLambdaUnbounded_of_isBoundingScaleSeq (hκ : κ.IsRegular)
    {x : (kappaBoundingNumber κ).ord.ToType → κ.ord.ToType → κ.ord.ToType}
    (hx : IsBoundingScaleSeq κ x) :
    IsLambdaUnbounded κ (kappaBoundingNumber κ) (Set.range x) ∧
      #(Set.range x) = kappaBoundingNumber κ := by
  have hcard : #(Set.range x) = kappaBoundingNumber κ :=
    le_antisymm (mk_range_le.trans_eq (mk_ord_toType _)) (csInf_le' ⟨Set.range x, rfl, hx.2.1⟩)
  refine ⟨⟨hcard.ge, fun g ↦ ?_⟩, hcard⟩
  have hnotall : ∃ α, ¬ LeModSmall κ (x α) g := by
    by_contra! hall
    exact hx.2.1 ⟨g, by rintro _ ⟨α, rfl⟩; exact hall α⟩
  obtain ⟨α, hα⟩ := hnotall
  have hsub : {y ∈ Set.range x | LeModSmall κ y g} ⊆ x '' Set.Iio α := by
    rintro y ⟨⟨β, rfl⟩, hy⟩
    by_cases hβα : β < α
    · exact ⟨β, hβα, rfl⟩
    · have hle : LeModSmall κ (x α) (x β) := by
        rcases eq_or_lt_of_le (not_lt.mp hβα) with rfl | hlt
        · exact leModSmall_refl hκ.pos _
        · exact hx.2.2 α β hlt
      exact (hα (leModSmall_trans hκ.aleph0_le hle hy)).elim
  exact (mk_le_mk_of_subset hsub).trans_lt (mk_image_le.trans_lt (mk_Iio_lt_ord_toType α))

/-- Every $\mathfrak{b}_\kappa$-scale is $\mathfrak{b}_\kappa$-unbounded in `largeSubsets κ`
and has cardinality `kappaBoundingNumber κ`. -/
theorem isLambdaUnbounded_of_isBoundingScale (hκ : κ.IsRegular)
    {X : Set (Set κ.ord.ToType)} (hX : IsBoundingScale κ X) :
    IsLambdaUnboundedLarge κ (kappaBoundingNumber κ) X ∧ #X = kappaBoundingNumber κ := by
  obtain ⟨x, hx, rfl⟩ := hX
  obtain ⟨⟨_, hunb⟩, hcard⟩ := isLambdaUnbounded_of_isBoundingScaleSeq hκ hx
  let φ : Set.range x → Set.range (fun α ↦ Set.range (x α)) :=
    fun f ↦ ⟨Set.range f.val, by obtain ⟨α, hα⟩ := f.property; exact ⟨α, hα ▸ rfl⟩⟩
  have hbij : Bijective φ := ⟨fun f g hfg ↦ Subtype.ext (by
    obtain ⟨α, hα⟩ := f.property
    obtain ⟨β, hβ⟩ := g.property
    exact (StrictMono.range_inj_of_wellFoundedLT (hα ▸ hx.1 α) (hβ ▸ hx.1 β)).mp
      (congrArg Subtype.val hfg)), fun s ↦ by
    obtain ⟨α, hα⟩ := s.property
    exact ⟨⟨x α, Set.mem_range_self α⟩, Subtype.ext hα⟩⟩
  have hcardX : #(Set.range (fun α ↦ Set.range (x α))) = kappaBoundingNumber κ := by
    rw [← mk_congr (Equiv.ofBijective φ hbij), hcard]
  have hlarge : ∀ s ∈ Set.range (fun α ↦ Set.range (x α)), s ∈ largeSubsets κ := by
    rintro _ ⟨α, rfl⟩
    exact range_mem_largeSubsets_of_strictMono (hx.1 α)
  refine ⟨⟨hlarge, hcardX.ge, fun g ↦ ?_⟩, hcardX⟩
  let ψ : {s ∈ Set.range (fun α ↦ Set.range (x α)) | ∀ f, StrictMono f → Set.range f = s →
      LeModSmall κ f g} → {y ∈ Set.range x | LeModSmall κ y g} := fun s ↦
    ⟨enumLarge hκ (hlarge s.val s.property.1), by
      obtain ⟨α, hα⟩ := s.property.1
      have heq : enumLarge hκ (hlarge s.val s.property.1) = x α :=
        (enumLarge_eq_iff hκ (hlarge s.val s.property.1)).mpr ⟨hx.1 α, hα⟩
      exact ⟨⟨α, heq.symm⟩, s.property.2 _ (strictMono_enumLarge hκ _) (range_enumLarge hκ _)⟩⟩
  have hinj : Injective ψ := fun _ _ hst ↦ Subtype.ext <| by
    have hrg := congrArg Set.range (congrArg Subtype.val hst)
    simpa only [ψ, range_enumLarge] using hrg
  exact (mk_le_of_injective hinj).trans_lt (hunb g)

/-- For uncountable regular `κ`, `Order.succ κ ≤ kappaPseudoIntersectionNumber κ`. -/
theorem succ_le_kappaPseudoIntersectionNumber (hκ : κ.IsRegular) (hκ0 : ℵ₀ < κ) :
    Order.succ κ ≤ kappaPseudoIntersectionNumber κ := by
  obtain ⟨X₀, hX₀, _⟩ := exists_isKappaTower_of_isRegular hκ hκ0
  have hne : {μ : Cardinal.{u} | ∃ A : Set (Set κ.ord.ToType),
      #A = μ ∧ IsKappaCentered κ A ∧ ¬ HasKappaPseudoIntersection κ A}.Nonempty :=
    ⟨#X₀, X₀, rfl, hX₀.isKappaCentered, hX₀.not_hasKappaPseudoIntersection⟩
  refine le_csInf hne ?_
  rintro μ ⟨A, rfl, hc, hno⟩
  rw [Order.succ_le_iff]
  by_contra! hle
  apply hno
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact ⟨Set.univ, by rw [mem_largeSubsets_iff, mk_univ, mk_ord_toType], fun _ h ↦ False.elim h⟩
  · obtain ⟨f, hf⟩ := exists_surjective_ord_toType hAne hle
    have hB_cof : ∀ α : κ.ord.ToType,
        IsCofinal (⋂₀ ((fun β ↦ (f β).val) '' Set.Iic α)) := fun α ↦ by
      let B : Set (Set κ.ord.ToType) := (fun β ↦ (f β).val) '' Set.Iic α
      have hBne : B.Nonempty := ⟨(f α).val, α, Set.mem_Iic.mpr le_rfl, rfl⟩
      exact (isCofinal_iff_mk_eq_of_isRegular hκ).mpr
        (hc.2 B (by rintro _ ⟨β, _, rfl⟩; exact (f β).property) hBne
          (mk_image_le.trans_lt (mk_Iic_lt_of_isRegular hκ α)))
    obtain ⟨g, hg_strict, hg_mem⟩ := exists_strictMono_mem_of_isCofinal hκ _ hB_cof
    refine ⟨Set.range g, range_mem_largeSubsets_of_strictMono hg_strict, fun a ha ↦ ?_⟩
    obtain ⟨ξ, hξ⟩ := hf ⟨a, ha⟩
    have hsub : Set.range g \ a ⊆ g '' Set.Iio ξ := by
      rintro _ ⟨⟨α, rfl⟩, hna⟩
      refine ⟨α, ?_, rfl⟩
      by_contra hmem
      exact hna (hg_mem α a ⟨ξ, Set.mem_Iic.mpr (not_lt.mp (mt Set.mem_Iio.mpr hmem)),
        congrArg Subtype.val hξ⟩)
    rw [subsetModSmall_iff]
    exact (mk_le_mk_of_subset hsub).trans_lt (mk_image_le.trans_lt (mk_Iio_lt_ord_toType ξ))

/-- For uncountable regular `κ`, `kappaPseudoIntersectionNumber κ ≤ kappaTowerNumber κ`. -/
theorem kappaPseudoIntersectionNumber_le_kappaTowerNumber (hκ : κ.IsRegular) (hκ0 : ℵ₀ < κ) :
    kappaPseudoIntersectionNumber κ ≤ kappaTowerNumber κ := by
  obtain ⟨X₀, hX₀, _⟩ := exists_isKappaTower_of_isRegular hκ hκ0
  obtain ⟨X, hXcard, hX⟩ := csInf_mem (⟨#X₀, X₀, rfl, hX₀⟩ :
    {μ : Cardinal.{u} | ∃ X : Set (Set κ.ord.ToType), #X = μ ∧ IsKappaTower κ X}.Nonempty)
  change #X = kappaTowerNumber κ at hXcard
  exact hXcard ▸ csInf_le' ⟨X, rfl, hX.isKappaCentered, hX.not_hasKappaPseudoIntersection⟩

private noncomputable def ordAddToType (hκ : ℵ₀ ≤ κ) (α β : κ.ord.ToType) : κ.ord.ToType :=
  have ho : (Ordinal.ToType.mk.symm α).val + (Ordinal.ToType.mk.symm β).val < κ.ord := by
    rw [Cardinal.lt_ord, Ordinal.card_add]
    exact Cardinal.add_lt_of_lt hκ (Cardinal.lt_ord.mp (Ordinal.ToType.mk.symm α).property)
      (Cardinal.lt_ord.mp (Ordinal.ToType.mk.symm β).property)
  Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm α).val + (Ordinal.ToType.mk.symm β).val, ho⟩

private lemma ordAddToType_le_left (hκ : ℵ₀ ≤ κ) {α₁ α₂ β : κ.ord.ToType} (h : α₁ ≤ α₂) :
    ordAddToType hκ α₁ β ≤ ordAddToType hκ α₂ β := by
  simp only [ordAddToType, OrderIso.le_iff_le]
  have h' : (Ordinal.ToType.mk.symm α₁).val ≤ (Ordinal.ToType.mk.symm α₂).val :=
    Subtype.coe_le_coe.mpr (Ordinal.ToType.mk.symm.monotone h)
  exact Subtype.mk_le_mk.mpr (by gcongr)

private lemma ordAddToType_lt_right (hκ : ℵ₀ ≤ κ) {α β₁ β₂ : κ.ord.ToType} (h : β₁ < β₂) :
    ordAddToType hκ α β₁ < ordAddToType hκ α β₂ := by
  simp only [ordAddToType, OrderIso.lt_iff_lt]
  exact Subtype.mk_lt_mk.mpr ((Ordinal.isNormal_add_right _).strictMono
    (Subtype.coe_lt_coe.mpr (Ordinal.ToType.mk.symm.strictMono h)))

private lemma self_le_ordAddToType (hκ : ℵ₀ ≤ κ) (α β : κ.ord.ToType) :
    α ≤ ordAddToType hκ α β := by
  simp only [ordAddToType, ← OrderIso.symm_apply_le]
  exact Subtype.mk_le_mk.mpr le_self_add

private lemma not_hasKappaPseudoIntersection_of_succ_unbounded (hκ : κ.IsRegular)
    {ι : Type u} (x : ι → Set κ.ord.ToType) (hx_large : ∀ i, x i ∈ largeSubsets κ)
    (h_unb : ¬ IsBoundedModSmall κ (Set.range fun i ↦ enumLarge hκ (hx_large i) ∘ Order.succ)) :
    ¬ HasKappaPseudoIntersection κ (Set.range x) := by
  -- Step 1: Suppose `b ∈ [κ]^κ` is a pseudointersection and show `α ↦ eb ((α + 1) ⊕ (α + 1))`
  -- bounds every `enumLarge (x i) ∘ Order.succ` modulo `< κ`.
  rintro ⟨b, hb_large, hb_pi⟩
  let eb := enumLarge hκ hb_large
  apply h_unb
  refine ⟨fun α ↦ eb (ordAddToType hκ.aleph0_le (Order.succ α) (Order.succ α)), ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨ξ, hξ⟩ := (subsetModSmall_iff_exists_sdiff_Iio hκ).mp
    (hb_pi (x i) (Set.mem_range_self i))
  refine (leModSmall_iff_exists_forall_le hκ).mpr ⟨ξ, fun β hξβ ↦ ?_⟩
  let α := Order.succ β
  have hξα : ξ ≤ α := hξβ.trans (Order.le_succ β)
  let ea := enumLarge hκ (hx_large i)
  change ea α ≤ eb (ordAddToType hκ.aleph0_le α α)
  -- Step 2: Map each `eb (ξ ⊕ δ)` into `x i = range ea` and use `StrictMono.id_le` to obtain
  -- `α ≤ γ` where `ea γ = eb (ξ ⊕ α)`.
  have hpre : ∀ δ : κ.ord.ToType, ∃ γ, ea γ = eb (ordAddToType hκ.aleph0_le ξ δ) := fun δ ↦ by
    have hmem : eb (ordAddToType hκ.aleph0_le ξ δ) ∈ x i := hξ ⟨enumLarge_mem hκ hb_large _, by
      rw [Set.mem_Iio, not_lt]
      exact (self_le_ordAddToType hκ.aleph0_le ξ δ).trans (id_le_enumLarge hκ hb_large _)⟩
    rwa [← range_enumLarge hκ (hx_large i)] at hmem
  let γ := (hpre α).choose
  have hγ : ea γ = eb (ordAddToType hκ.aleph0_le ξ α) := (hpre α).choose_spec
  have he_lt : ∀ {a b}, ea a < ea b → a < b := (strictMono_enumLarge hκ (hx_large i)).lt_iff_lt.mp
  have hadd_lt : ∀ {δ₁ δ₂}, δ₁ < δ₂ →
      eb (ordAddToType hκ.aleph0_le ξ δ₁) < eb (ordAddToType hκ.aleph0_le ξ δ₂) :=
    fun h ↦ (strictMono_enumLarge hκ hb_large) (ordAddToType_lt_right hκ.aleph0_le h)
  have hαγ : α ≤ γ := by
    by_contra! hγα
    let η : Set.Iio α → Set.Iio α := fun δ ↦
      ⟨(hpre δ.val).choose,
        (he_lt (by rw [(hpre δ.val).choose_spec, hγ]; exact hadd_lt δ.property)).trans hγα⟩
    have hη_strict : StrictMono η := fun δ₁ δ₂ hδ ↦ he_lt (by
      change ea (hpre δ₁.val).choose < ea (hpre δ₂.val).choose
      rw [(hpre δ₁.val).choose_spec, (hpre δ₂.val).choose_spec]
      exact hadd_lt hδ)
    have hlt' : (η ⟨γ, hγα⟩).val < γ := he_lt (by
      change ea (hpre γ).choose < ea γ
      rw [(hpre γ).choose_spec, hγ]
      exact hadd_lt hγα)
    exact hlt'.not_ge (hη_strict.id_le ⟨γ, hγα⟩)
  calc ea α ≤ ea γ := (strictMono_enumLarge hκ (hx_large i)).monotone hαγ
    _ = eb (ordAddToType hκ.aleph0_le ξ α) := hγ
    _ ≤ eb (ordAddToType hκ.aleph0_le α α) :=
        (strictMono_enumLarge hκ hb_large).monotone (ordAddToType_le_left hκ.aleph0_le hξα)

/-- For an uncountable regular cardinal `κ`, `kappaTowerNumber κ ≤ kappaBoundingNumber κ`. -/
theorem kappaTowerNumber_le_kappaBoundingNumber (hκ : κ.IsRegular) (hκ0 : ℵ₀ < κ) :
    kappaTowerNumber κ ≤ kappaBoundingNumber κ := by
  classical
  -- Step 1: Assume `b_κ < t_κ` and enumerate an unbounded family `A ⊆ strictMonoFuns κ` of size
  -- `lam = b_κ`. Recursively build clubs `x α` whose enumerations majorize `y α` on `succOrdSet κ`.
  by_contra! hlt
  obtain ⟨A, hAsub, hAcard, hAnb⟩ := (kappaBoundingNumber_eq_sInf_strictMono hκ).symm ▸
    csInf_mem (kappaBoundingNumber_strictMono_nonempty hκ)
  let lam := kappaBoundingNumber κ
  let e : lam.ord.ToType ≃ A := equivOrdToTypeOfCardEq hAcard
  let y : lam.ord.ToType → κ.ord.ToType → κ.ord.ToType := fun α ↦ (e α).val
  let Good := fun (α : lam.ord.ToType) (ih : ∀ β, β < α → Set κ.ord.ToType) ↦
    (∀ β : Set.Iio α, IsClub (ih β.val β.property)) ∧
    (∀ β γ : Set.Iio α, β < γ → SubsetModSmall κ (ih γ.val γ.property) (ih β.val β.property))
  let clubPi := fun (α : lam.ord.ToType) (ih : ∀ β, β < α → Set κ.ord.ToType) (h : Good α ih) ↦
    hasKappaPseudoIntersection_of_club_prefix hκ hκ0
      (fun X hX ↦ ((mk_Iio_lt_ord_toType α).trans hlt).trans_le (csInf_le' ⟨X, rfl, hX⟩))
      (fun β : Set.Iio α ↦ ih β.val β.property) h.1 h.2
  let step : ∀ (α : lam.ord.ToType) (ih : ∀ β, β < α → Set κ.ord.ToType), Set κ.ord.ToType :=
    fun α ih ↦ if h : Good α ih then
      Set.range (exists_isNormal_le_on_succ hκ (y α)).choose ∩
        Order.dirSupClosure (clubPi α ih h).choose
    else Set.univ
  let x : lam.ord.ToType → Set κ.ord.ToType := WellFoundedLT.fix step
  -- Step 2: Verify by transfinite induction that each `x α` is a club `⊆*`-below prior stages
  -- and dominates `y α` on successor ordinals.
  have hx_prop : ∀ α, IsClub (x α) ∧ (∀ β < α, SubsetModSmall κ (x α) (x β)) ∧
      ∃ hx_large : x α ∈ largeSubsets κ,
        ∀ ξ ∈ succOrdSet κ, y α ξ ≤ enumLarge hκ hx_large ξ := fun α ↦ by
    induction α using WellFoundedLT.induction with | ind α IH =>
    have hgood : Good α (fun β _ ↦ x β) :=
      ⟨fun β ↦ (IH β.val β.property).1, fun β γ hβγ ↦ (IH γ.val γ.property).2.1 β.val hβγ⟩
    rw [show x α = step α (fun β _ ↦ x β) from WellFoundedLT.fix_eq step α]
    simp only [step, hgood, ↓reduceDIte]
    set g_pair := exists_isNormal_le_on_succ hκ (y α)
    set g := g_pair.choose
    have hcl := isKappaPseudoIntersection_dirSupClosure hκ
      (by rintro _ ⟨β, rfl⟩; exact hgood.1 β) (clubPi α (fun β _ ↦ x β) hgood).choose_spec
    have hclub_inter : IsClub (Set.range g ∩ _) :=
      isClub_inter_of_isRegular hκ hκ0 g_pair.choose_spec.1.isClub_range hcl.1
    have hx_large : (Set.range g ∩ _) ∈ largeSubsets κ :=
      (isCofinal_iff_mk_eq_of_isRegular hκ).mp hclub_inter.isCofinal
    refine ⟨hclub_inter, fun β hβα ↦ subsetModSmall_trans hκ.aleph0_le
      (subsetModSmall_of_subset hκ.pos Set.inter_subset_right) (hcl.2.2 _ ⟨⟨β, hβα⟩, rfl⟩),
      hx_large, fun ξ hξ ↦ ?_⟩
    have hc₁_large := range_mem_largeSubsets_of_strictMono g_pair.choose_spec.1.strictMono
    have hge_g : g ξ = enumLarge hκ hc₁_large ξ :=
      congrFun (enumLarge_range hκ g_pair.choose_spec.1.strictMono).symm ξ
    calc y α ξ ≤ g ξ := g_pair.choose_spec.2 ξ hξ
      _ = enumLarge hκ hc₁_large ξ := hge_g
      _ ≤ enumLarge hκ hx_large ξ := enumLarge_anti hκ hx_large hc₁_large Set.inter_subset_left ξ
  -- Step 3: Deduce that `Set.range x` is a `κ`-tower of cardinality `≤ b_κ`,
  -- contradicting `b_κ < t_κ`.
  have hx_large : ∀ α, x α ∈ largeSubsets κ := fun α ↦ (hx_prop α).2.2.choose
  have h_unb : ¬ IsBoundedModSmall κ
      (Set.range fun α ↦ enumLarge hκ (hx_large α) ∘ Order.succ) := by
    rintro ⟨b, hb⟩
    apply hAnb
    refine ⟨b, fun a ha ↦ ?_⟩
    obtain ⟨α, hα⟩ := e.surjective ⟨a, ha⟩
    have hle_pt : ∀ β, y α β ≤ (enumLarge hκ (hx_large α) ∘ Order.succ) β := fun β ↦ by
      have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType hκ
      exact ((hAsub (e α).property).monotone (Order.le_succ β)).trans
        ((hx_prop α).2.2.choose_spec _ (Order.not_isSuccPrelimit_succ β))
    have h1 := leModSmall_trans hκ.aleph0_le (leModSmall_of_le hκ.pos hle_pt)
      (hb _ (Set.mem_range_self α))
    dsimp only [y] at h1
    rwa [hα] at h1
  have h_tower : IsKappaTower κ (Set.range x) := ⟨lam.ord, x, rfl, hx_large,
    fun β α hβα ↦ (hx_prop α).2.1 β hβα,
    isKappaCentered_of_forall_isClub hκ hκ0 fun _ ⟨α, hα⟩ ↦ hα ▸ (hx_prop α).1,
    not_hasKappaPseudoIntersection_of_succ_unbounded hκ x hx_large h_unb⟩
  have hle : kappaTowerNumber κ ≤ #(Set.range x) := csInf_le' ⟨Set.range x, rfl, h_tower⟩
  exact hlt.not_ge (hle.trans (mk_range_le.trans_eq (mk_ord_toType lam)))

/-- For a regular cardinal `κ`, `kappaBoundingNumber κ ≤ kappaDominatingNumber κ`. -/
theorem kappaBoundingNumber_le_kappaDominatingNumber (hκ : κ.IsRegular) :
    kappaBoundingNumber κ ≤ kappaDominatingNumber κ := by
  have hne : {μ : Cardinal.{u} |
      ∃ A : Set (κ.ord.ToType → κ.ord.ToType), #A = μ ∧ IsDominatingModSmall κ A}.Nonempty :=
    ⟨#(strictMonoFuns κ), strictMonoFuns κ, rfl, isDominatingModSmall_strictMonoFuns hκ⟩
  obtain ⟨D, hDcard, hDdom⟩ := csInf_mem hne
  change #D = kappaDominatingNumber κ at hDcard
  rw [← hDcard]
  refine csInf_le' ⟨D, rfl, fun ⟨b, hb⟩ ↦ ?_⟩
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType hκ
  obtain ⟨d, hdD, hfd⟩ := hDdom fun α ↦ Order.succ (b α)
  exact not_leModSmall_of_forall_lt (fun α ↦ Order.lt_succ_of_not_isMax (not_isMax (b α)))
    (leModSmall_trans hκ.aleph0_le hfd (hb d hdD))

/-- For a regular cardinal `κ`, `kappaDominatingNumber κ ≤ 2 ^ κ`. -/
theorem kappaDominatingNumber_le_two_power (hκ : κ.IsRegular) :
    kappaDominatingNumber κ ≤ (2 : Cardinal.{u}) ^ κ := by
  have h1 : kappaDominatingNumber κ ≤ #(strictMonoFuns κ) :=
    csInf_le' ⟨strictMonoFuns κ, rfl, isDominatingModSmall_strictMonoFuns hκ⟩
  have h2 : #(strictMonoFuns κ) ≤ (2 : Cardinal.{u}) ^ κ :=
    calc #(strictMonoFuns κ) ≤ #(κ.ord.ToType → κ.ord.ToType) :=
          mk_le_of_injective Subtype.val_injective
      _ = κ ^ κ := by rw [← power_def, mk_ord_toType]
      _ = (2 : Cardinal.{u}) ^ κ := power_self_eq hκ.aleph0_le
  exact h1.trans h2

end MainTheorems

/-! ### 3. Positive and negative benchmark witnesses at `ℵ₀` -/

section Witnesses

/-- Negative witness: `strictMonoFuns ℵ₀` is not bounded modulo `< ℵ₀`. -/
theorem not_isBoundedModSmall_strictMonoFuns_aleph0 :
    ¬ IsBoundedModSmall (ℵ₀ : Cardinal.{u}) (strictMonoFuns (ℵ₀ : Cardinal.{u})) :=
  not_isBoundedModSmall_strictMonoFuns isRegular_aleph0

/-- Positive witness: `strictMonoFuns ℵ₀` is dominating modulo `< ℵ₀`. -/
theorem isDominatingModSmall_strictMonoFuns_aleph0 :
    IsDominatingModSmall (ℵ₀ : Cardinal.{u}) (strictMonoFuns (ℵ₀ : Cardinal.{u})) :=
  isDominatingModSmall_strictMonoFuns isRegular_aleph0

end Witnesses

end Cardinal
