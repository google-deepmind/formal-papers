module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# Inferential Model Focal Maps, $a$-Events, and Predictive Random Sets

This module develops the foundational set-theoretic and measure-theoretic components of Inferential
Models (IMs) following Martin and Liu: association and pivotal parameter focal maps, combined focal
sets, $a$-events and their Boolean set algebra, nested (consonant) families bridged to
`IsChain (· ⊆ ·)`, predictive random sets and their admissibility capacity law, belief and
plausibility capacities (including disjoint superadditivity of belief and union subadditivity of
plausibility), and canonical real sublevel predictive random sets together with their unconditional
admissibility and closed-form atom-free belief evaluations.

## Main declarations

- `ProbabilityTheory.assocFocalSet`, `ProbabilityTheory.pivotalFocalSet`,
  `ProbabilityTheory.combinedFocalSet`, `ProbabilityTheory.aEvent`,
  `ProbabilityTheory.IsSubsingletonFocal`, `ProbabilityTheory.IsNonemptyFocal`: focal maps,
  combined focal sets, $a$-events, and subsingleton/nonempty focal predicates.
- `ProbabilityTheory.PredictiveRandomSet`, `ProbabilityTheory.IsNestedFamily`,
  `ProbabilityTheory.isNestedFamily_iff_isChain`: predictive random sets and nested support
  families bridged to subset chains.
- `ProbabilityTheory.belief`, `ProbabilityTheory.plausibility`,
  `ProbabilityTheory.IsAdmissiblePRS`, `ProbabilityTheory.bddAbove_measureReal_image_subset`,
  `ProbabilityTheory.IsAdmissiblePRS.belief_le_measureReal_aEvent`: belief and plausibility
  functions, admissible predictive random sets, and the universal belief upper bound.
- `ProbabilityTheory.belief_superadditive_disjoint`,
  `ProbabilityTheory.plausibility_subadditive_union`: superadditivity of belief on disjoint
  assertions and subadditivity of plausibility on binary unions.
- `ProbabilityTheory.sublevelSet`, `ProbabilityTheory.sublevelSupport`,
  `ProbabilityTheory.sublevelPRS`, `ProbabilityTheory.isAdmissiblePRS_sublevelPRS`,
  `ProbabilityTheory.belief_sublevelPRS_eq_measureReal_lt`,
  `ProbabilityTheory.belief_sublevelPRS_eq_measureReal_le`: canonical sublevel predictive random
  sets, unconditional admissibility, and closed-form belief evaluations.

## Source correspondence

- — `ProbabilityTheory.assocFocalSet`,
  `ProbabilityTheory.pivotalFocalSet`, `ProbabilityTheory.combinedFocalSet`,
  `ProbabilityTheory.aEvent`, `ProbabilityTheory.IsSubsingletonFocal`,
  `ProbabilityTheory.IsNonemptyFocal`
- — `ProbabilityTheory.combinedFocalSet_subset_iff`,
  `ProbabilityTheory.nonempty_combinedFocalSet_inter_iff`, `ProbabilityTheory.aEvent_mono`,
  `ProbabilityTheory.aEvent_univ`, `ProbabilityTheory.aEvent_empty_of_isNonemptyFocal`,
  `ProbabilityTheory.aEvent_inter`, `ProbabilityTheory.aEvent_iInter`,
  `ProbabilityTheory.aEvent_union_of_isSubsingletonFocal`,
  `ProbabilityTheory.aEvent_iUnion_of_isSubsingletonFocal`,
  `ProbabilityTheory.disjoint_aEvent_of_disjoint`, `ProbabilityTheory.aEvent_compl_eq_compl`
- — `ProbabilityTheory.PredictiveRandomSet`,
  `ProbabilityTheory.IsNestedFamily`, `ProbabilityTheory.isNestedFamily_iff_isChain`,
  `ProbabilityTheory.belief`, `ProbabilityTheory.plausibility`,
  `ProbabilityTheory.IsAdmissiblePRS`, `ProbabilityTheory.bddAbove_measureReal_image_subset`,
  `ProbabilityTheory.IsAdmissiblePRS.belief_eq_sSup`,
  `ProbabilityTheory.IsAdmissiblePRS.belief_le_measureReal_aEvent`
- — `ProbabilityTheory.belief_nonneg`,
  `ProbabilityTheory.belief_le_one`, `ProbabilityTheory.belief_univ`,
  `ProbabilityTheory.belief_empty_of_isNonemptyFocal`, `ProbabilityTheory.belief_mono`,
  `ProbabilityTheory.plausibility_nonneg`, `ProbabilityTheory.plausibility_le_one`,
  `ProbabilityTheory.plausibility_empty`,
  `ProbabilityTheory.plausibility_univ_of_isNonemptyFocal`, `ProbabilityTheory.plausibility_mono`,
  `ProbabilityTheory.plausibility_eq_measureReal_inter`,
  `ProbabilityTheory.belief_le_plausibility`, `ProbabilityTheory.belief_superadditive_disjoint`,
  `ProbabilityTheory.plausibility_subadditive_union`
- — `ProbabilityTheory.sublevelSet`,
  `ProbabilityTheory.sublevelSupport`, `ProbabilityTheory.sublevelPRS`,
  `ProbabilityTheory.isAdmissiblePRS_sublevelPRS`,
  `ProbabilityTheory.isClosed_of_mem_sublevelSupport`,
  `ProbabilityTheory.measurableSet_nonempty_sublevelPRS_inter`,
  `ProbabilityTheory.belief_sublevelPRS_eq_measureReal_lt_of_not_mem`,
  `ProbabilityTheory.belief_sublevelPRS_eq_measureReal_lt`,
  `ProbabilityTheory.belief_sublevelPRS_eq_measureReal_le`

## References

* Leonardo Cella, Ryan Martin, *Validity, consonant plausibility measures, and conformal
  prediction*, arXiv:2001.09225 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

section FocalMapsAndAEvents

open Set

variable {Sample Param Aux : Type*}

/-- The parameter focal set $\{\theta \mid a(\theta, u) = x\}$ induced by a functional association
$a : \mathrm{Param} \to \mathrm{Aux} \to \mathrm{Sample}$. -/
def assocFocalSet (a : Param → Aux → Sample) (x : Sample) (u : Aux) : Set Param :=
  {θ : Param | a θ u = x}

/-- Definitional unfolding of `ProbabilityTheory.assocFocalSet`. -/
lemma assocFocalSet_def (a : Param → Aux → Sample) (x : Sample) (u : Aux) :
    assocFocalSet a x u = {θ : Param | a θ u = x} := rfl

/-- Membership characterization for `ProbabilityTheory.assocFocalSet`. -/
@[simp, grind =] lemma mem_assocFocalSet_iff {a : Param → Aux → Sample} {x : Sample} {u : Aux}
    {θ : Param} : θ ∈ assocFocalSet a x u ↔ a θ u = x := Iff.rfl

/-- Subset characterization for `ProbabilityTheory.assocFocalSet`. -/
@[simp, grind =] lemma assocFocalSet_subset_iff {a : Param → Aux → Sample} {x : Sample} {u : Aux}
    {A : Set Param} : assocFocalSet a x u ⊆ A ↔ ∀ θ, a θ u = x → θ ∈ A := Iff.rfl

/-- The singleton parameter focal set $\{\mathrm{piv}(x, u)\}$ induced by an inversion-pivotal map
$\mathrm{piv} : \mathrm{Sample} \to \mathrm{Aux} \to \mathrm{Param}$. -/
def pivotalFocalSet (piv : Sample → Aux → Param) (x : Sample) (u : Aux) : Set Param := {piv x u}

/-- Definitional unfolding of `ProbabilityTheory.pivotalFocalSet`. -/
lemma pivotalFocalSet_def (piv : Sample → Aux → Param) (x : Sample) (u : Aux) :
    pivotalFocalSet piv x u = {piv x u} := rfl

/-- Membership characterization for `ProbabilityTheory.pivotalFocalSet`. -/
@[simp, grind =] lemma mem_pivotalFocalSet_iff {piv : Sample → Aux → Param} {x : Sample} {u : Aux}
    {θ : Param} : θ ∈ pivotalFocalSet piv x u ↔ θ = piv x u := Iff.rfl

/-- Subset characterization for `ProbabilityTheory.pivotalFocalSet`. -/
@[simp, grind =] lemma pivotalFocalSet_subset_iff {piv : Sample → Aux → Param} {x : Sample}
    {u : Aux} {A : Set Param} : pivotalFocalSet piv x u ⊆ A ↔ piv x u ∈ A :=
  singleton_subset_iff

/-- The combined parameter focal set $\bigcup_{u \in S} \Theta_x(u)$ formed by taking the union of
the point focal sets $\Theta_x(u)$ over an auxiliary subset $S \subseteq \mathrm{Aux}$. -/
def combinedFocalSet (Θ : Sample → Aux → Set Param) (x : Sample) (S : Set Aux) : Set Param :=
  ⋃ u ∈ S, Θ x u

/-- Definitional unfolding of `ProbabilityTheory.combinedFocalSet`. -/
lemma combinedFocalSet_def (Θ : Sample → Aux → Set Param) (x : Sample) (S : Set Aux) :
    combinedFocalSet Θ x S = ⋃ u ∈ S, Θ x u := rfl

/-- Membership characterization for `ProbabilityTheory.combinedFocalSet`. -/
@[simp, grind =] lemma mem_combinedFocalSet_iff {Θ : Sample → Aux → Set Param} {x : Sample}
    {S : Set Aux} {θ : Param} : θ ∈ combinedFocalSet Θ x S ↔ ∃ u ∈ S, θ ∈ Θ x u := by
  simp [combinedFocalSet_def]

/-- The combined focal set over the empty auxiliary subset is empty. -/
@[simp, grind =] lemma combinedFocalSet_empty (Θ : Sample → Aux → Set Param) (x : Sample) :
    combinedFocalSet Θ x ∅ = ∅ := by simp [combinedFocalSet_def]

/-- The combined focal set over a singleton auxiliary subset `{u}` equals `Θ x u`. -/
@[simp, grind =] lemma combinedFocalSet_singleton (Θ : Sample → Aux → Set Param) (x : Sample)
    (u : Aux) : combinedFocalSet Θ x {u} = Θ x u := by simp [combinedFocalSet_def]

/-- The combined focal set distributes over binary unions of auxiliary subsets. -/
@[simp, grind =] lemma combinedFocalSet_union (Θ : Sample → Aux → Set Param) (x : Sample)
    (S₁ S₂ : Set Aux) :
    combinedFocalSet Θ x (S₁ ∪ S₂) = combinedFocalSet Θ x S₁ ∪ combinedFocalSet Θ x S₂ :=
  biUnion_union S₁ S₂ (Θ x)

/-- For a pivotal focal map, the combined focal set over $S$ is the image $\mathrm{piv}_x(S)$. -/
lemma combinedFocalSet_pivotalFocalSet (piv : Sample → Aux → Param) (x : Sample) (S : Set Aux) :
    combinedFocalSet (pivotalFocalSet piv) x S = piv x '' S := by
  ext θ; simp [eq_comm]

/-- Monotonicity of the combined focal set with respect to the auxiliary set $S$. -/
lemma combinedFocalSet_mono {Θ : Sample → Aux → Set Param} {x : Sample} {S₁ S₂ : Set Aux}
    (h : S₁ ⊆ S₂) : combinedFocalSet Θ x S₁ ⊆ combinedFocalSet Θ x S₂ :=
  biUnion_mono h fun _ _ ↦ Subset.rfl

/-- The $a$-event $\{u \in \mathrm{Aux} \mid \Theta_x(u) \subseteq A\}$ associated with a focal map
$\Theta$, a parameter assertion $A \subseteq \mathrm{Param}$, and an observation
$x \in \mathrm{Sample}$. -/
def aEvent (Θ : Sample → Aux → Set Param) (A : Set Param) (x : Sample) : Set Aux :=
  {u : Aux | Θ x u ⊆ A}

/-- Definitional unfolding of `ProbabilityTheory.aEvent`. -/
lemma aEvent_def (Θ : Sample → Aux → Set Param) (A : Set Param) (x : Sample) :
    aEvent Θ A x = {u : Aux | Θ x u ⊆ A} := rfl

/-- Membership characterization for `ProbabilityTheory.aEvent`. -/
@[simp, grind =] lemma mem_aEvent_iff {Θ : Sample → Aux → Set Param} {A : Set Param} {x : Sample}
    {u : Aux} : u ∈ aEvent Θ A x ↔ Θ x u ⊆ A := Iff.rfl

/-- Explicit description of the $a$-event associated with a pivotal focal map. -/
@[simp, grind =] lemma aEvent_pivotalFocalSet (piv : Sample → Aux → Param) (A : Set Param)
    (x : Sample) : aEvent (pivotalFocalSet piv) A x = {u : Aux | piv x u ∈ A} := by
  ext u; simp

/-- Explicit fiber description of the $a$-event associated with a functional association $a$. -/
lemma aEvent_assocFocalSet (a : Param → Aux → Sample) (A : Set Param) (x : Sample) :
    aEvent (assocFocalSet a) A x = {u : Aux | ∀ θ, a θ u = x → θ ∈ A} := by
  ext u; simp

/-- A set-valued focal map
$\Theta : \mathrm{Sample} \to \mathrm{Aux} \to \mathcal{P}(\mathrm{Param})$
is subsingleton-valued if $\Theta_x(u)$ has at most one element for every $x$ and $u$. -/
def IsSubsingletonFocal (Θ : Sample → Aux → Set Param) : Prop := ∀ x u, (Θ x u).Subsingleton

/-- Pointwise characterization of `ProbabilityTheory.IsSubsingletonFocal`. -/
@[simp, grind =] lemma isSubsingletonFocal_iff {Θ : Sample → Aux → Set Param} :
    IsSubsingletonFocal Θ ↔ ∀ x u, (Θ x u).Subsingleton := Iff.rfl

/-- A set-valued focal map
$\Theta : \mathrm{Sample} \to \mathrm{Aux} \to \mathcal{P}(\mathrm{Param})$
is nonempty-valued if $\Theta_x(u)$ is nonempty for every $x$ and $u$. -/
def IsNonemptyFocal (Θ : Sample → Aux → Set Param) : Prop := ∀ x u, (Θ x u).Nonempty

/-- Pointwise characterization of `ProbabilityTheory.IsNonemptyFocal`. -/
@[simp, grind =] lemma isNonemptyFocal_iff {Θ : Sample → Aux → Set Param} :
    IsNonemptyFocal Θ ↔ ∀ x u, (Θ x u).Nonempty := Iff.rfl

/-- Every pivotal focal map is subsingleton-valued. -/
lemma isSubsingletonFocal_pivotalFocalSet (piv : Sample → Aux → Param) :
    IsSubsingletonFocal (pivotalFocalSet piv) := fun _ _ ↦ subsingleton_singleton

/-- Every pivotal focal map is nonempty-valued. -/
lemma isNonemptyFocal_pivotalFocalSet (piv : Sample → Aux → Param) :
    IsNonemptyFocal (pivotalFocalSet piv) := fun x u ↦ singleton_nonempty (piv x u)

/-- An association focal map is subsingleton-valued when $\theta \mapsto a(\theta, u)$ is injective
for every $u$. -/
lemma isSubsingletonFocal_assocFocalSet {a : Param → Aux → Sample}
    (ha : ∀ u, Function.Injective (fun θ ↦ a θ u)) : IsSubsingletonFocal (assocFocalSet a) :=
  fun _ u _ h₁ _ h₂ ↦ ha u (h₁.trans h₂.symm)

/-- An association focal map is nonempty-valued when $\theta \mapsto a(\theta, u)$ is surjective
for every $u$. -/
lemma isNonemptyFocal_assocFocalSet {a : Param → Aux → Sample}
    (ha : ∀ u, Function.Surjective (fun θ ↦ a θ u)) : IsNonemptyFocal (assocFocalSet a) :=
  fun x u ↦ ha u x

/-- There exists a subsingleton-valued focal map on `Fin 2`. -/
theorem exists_isSubsingletonFocal : ∃ Θ : Fin 2 → Fin 2 → Set (Fin 2), IsSubsingletonFocal Θ :=
  ⟨pivotalFocalSet fun x u ↦ x + u, isSubsingletonFocal_pivotalFocalSet _⟩

/-- There exists a focal map on `Fin 2` that is not subsingleton-valued. -/
theorem exists_not_isSubsingletonFocal :
    ∃ Θ : Fin 2 → Fin 2 → Set (Fin 2), ¬ IsSubsingletonFocal Θ :=
  ⟨fun _ _ ↦ univ, fun h ↦ zero_ne_one (h 0 0 (mem_univ 0) (mem_univ 1))⟩

/-- There exists a nonempty-valued focal map on `Fin 2`. -/
theorem exists_isNonemptyFocal : ∃ Θ : Fin 2 → Fin 2 → Set (Fin 2), IsNonemptyFocal Θ :=
  ⟨pivotalFocalSet fun x u ↦ x + u, isNonemptyFocal_pivotalFocalSet _⟩

/-- There exists a focal map on `Fin 2` that is not nonempty-valued. -/
theorem exists_not_isNonemptyFocal : ∃ Θ : Fin 2 → Fin 2 → Set (Fin 2), ¬ IsNonemptyFocal Θ :=
  ⟨fun _ _ ↦ ∅, fun h ↦ (h 0 0).ne_empty rfl⟩

/-- The combined focal set $\Theta_x(S)$ is contained in an assertion $A$ if and only if $S$ is
contained in the $a$-event $U_A(x)$. -/
@[simp, grind =] theorem combinedFocalSet_subset_iff {Θ : Sample → Aux → Set Param} {x : Sample}
    {S : Set Aux} {A : Set Param} : combinedFocalSet Θ x S ⊆ A ↔ S ⊆ aEvent Θ A x :=
  iUnion₂_subset_iff

/-- The combined focal set $\Theta_x(S)$ intersects an assertion $A$ nontrivially if and only if
$S$ is not contained in the complementary $a$-event $U_{A^c}(x)$. -/
theorem nonempty_combinedFocalSet_inter_iff {Θ : Sample → Aux → Set Param} {x : Sample}
    {S : Set Aux} {A : Set Param} :
    (combinedFocalSet Θ x S ∩ A).Nonempty ↔ ¬ S ⊆ aEvent Θ Aᶜ x := by
  rw [← combinedFocalSet_subset_iff, subset_compl_iff_disjoint_right,
    not_disjoint_iff_nonempty_inter]

/-- Monotonicity of $a$-events $U_A(x)$ with respect to the assertion $A$. -/
theorem aEvent_mono {Θ : Sample → Aux → Set Param} {A₁ A₂ : Set Param} (h : A₁ ⊆ A₂)
    (x : Sample) : aEvent Θ A₁ x ⊆ aEvent Θ A₂ x := fun _ hu ↦ hu.trans h

/-- The $a$-event of the full parameter space is the entire auxiliary space. -/
@[simp, grind =] theorem aEvent_univ (Θ : Sample → Aux → Set Param) (x : Sample) :
    aEvent Θ univ x = univ := eq_univ_of_forall fun _ ↦ subset_univ _

/-- Under a nonempty-valued focal map, the $a$-event of the empty assertion is empty. -/
theorem aEvent_empty_of_isNonemptyFocal {Θ : Sample → Aux → Set Param}
    (hΘ : IsNonemptyFocal Θ) (x : Sample) : aEvent Θ ∅ x = ∅ :=
  eq_empty_of_forall_notMem fun u hu ↦ (hΘ x u).ne_empty (eq_empty_of_subset hu rfl)

/-- The $a$-event construction preserves binary intersections of assertions. -/
@[simp, grind =] theorem aEvent_inter (Θ : Sample → Aux → Set Param) (A₁ A₂ : Set Param)
    (x : Sample) : aEvent Θ (A₁ ∩ A₂) x = aEvent Θ A₁ x ∩ aEvent Θ A₂ x := by
  ext u; exact subset_inter_iff

/-- The $a$-event construction preserves arbitrary indexed intersections of assertions. -/
theorem aEvent_iInter {ι : Type*} (Θ : Sample → Aux → Set Param) (A : ι → Set Param)
    (x : Sample) : aEvent Θ (⋂ i, A i) x = ⋂ i, aEvent Θ (A i) x := by
  ext u; simp only [mem_aEvent_iff, subset_iInter_iff, mem_iInter]

/-- Under a subsingleton-valued focal map, the $a$-event of a binary union equals the union of the
$a$-events. -/
theorem aEvent_union_of_isSubsingletonFocal {Θ : Sample → Aux → Set Param}
    (hΘ : IsSubsingletonFocal Θ) (A₁ A₂ : Set Param) (x : Sample) :
    aEvent Θ (A₁ ∪ A₂) x = aEvent Θ A₁ x ∪ aEvent Θ A₂ x := by
  ext u; simp only [mem_aEvent_iff, mem_union]
  refine ⟨fun hu ↦ ?_, fun hu ↦ hu.elim (fun h ↦ h.trans subset_union_left)
    (fun h ↦ h.trans subset_union_right)⟩
  rcases (Θ x u).eq_empty_or_nonempty with hempty | ⟨θ, hθ⟩
  · left; simp [hempty]
  · exact (hu hθ).imp (fun h₁ θ' hθ' ↦ (hΘ x u hθ' hθ).symm ▸ h₁)
      (fun h₂ θ' hθ' ↦ (hΘ x u hθ' hθ).symm ▸ h₂)

/-- Under a subsingleton-valued focal map, the $a$-event of an indexed union over a nonempty index
type equals the union of the $a$-events. -/
theorem aEvent_iUnion_of_isSubsingletonFocal {ι : Type*} [Nonempty ι]
    {Θ : Sample → Aux → Set Param} (hΘ : IsSubsingletonFocal Θ) (A : ι → Set Param)
    (x : Sample) : aEvent Θ (⋃ i, A i) x = ⋃ i, aEvent Θ (A i) x := by
  ext u; simp only [mem_aEvent_iff, mem_iUnion]
  refine ⟨fun hu ↦ ?_, fun ⟨i, hi⟩ ↦ hi.trans (subset_iUnion A i)⟩
  rcases (Θ x u).eq_empty_or_nonempty with hempty | ⟨θ, hθ⟩
  · exact ⟨Classical.arbitrary ι, by simp [hempty]⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.mp (hu hθ)
    exact ⟨i, fun θ' hθ' ↦ (hΘ x u hθ' hθ).symm ▸ hi⟩

/-- Under a nonempty-valued focal map, disjoint assertions induce disjoint $a$-events. -/
theorem disjoint_aEvent_of_disjoint {Θ : Sample → Aux → Set Param} (hΘ : IsNonemptyFocal Θ)
    {A₁ A₂ : Set Param} (hdisj : Disjoint A₁ A₂) (x : Sample) :
    Disjoint (aEvent Θ A₁ x) (aEvent Θ A₂ x) := by
  rw [disjoint_iff_inter_eq_empty, ← aEvent_inter, hdisj.inter_eq]
  exact aEvent_empty_of_isNonemptyFocal hΘ x

/-- Under a singleton-valued (subsingleton and nonempty) focal map, the $a$-event commutes with set
complementation: $U_{A^c}(x) = (U_A(x))^c$. -/
theorem aEvent_compl_eq_compl {Θ : Sample → Aux → Set Param} (hsub : IsSubsingletonFocal Θ)
    (hne : IsNonemptyFocal Θ) (A : Set Param) (x : Sample) :
    aEvent Θ Aᶜ x = (aEvent Θ A x)ᶜ := by
  refine Subset.antisymm (subset_compl_iff_disjoint_right.mpr
    (disjoint_aEvent_of_disjoint hne disjoint_compl_left x)) fun u hu ↦ ?_
  have hunion : u ∈ aEvent Θ (A ∪ Aᶜ) x := by rw [union_compl_self, aEvent_univ]; exact mem_univ u
  exact (aEvent_union_of_isSubsingletonFocal hsub A Aᶜ x ▸ hunion).resolve_left hu

end FocalMapsAndAEvents

section NestedFamiliesAndSublevel

open Set

/-- A predictive random set on a sample space $\Omega$ and an auxiliary space $\mathrm{Aux}$
consists of a set-valued realization map $\mathrm{carrier} : \Omega \to \mathcal{P}(\mathrm{Aux})$
together with a candidate focal-element support family
$\mathrm{support} \subseteq \mathcal{P}(\mathrm{Aux})$. -/
@[ext] structure PredictiveRandomSet (Ω Aux : Type*) where
  /-- The set-valued realization $\omega \mapsto \mathcal{S}(\omega) \subseteq \mathrm{Aux}$. -/
  carrier : Ω → Set Aux
  /-- The candidate support family $\mathbb{S} \subseteq \mathcal{P}(\mathrm{Aux})$ of focal
  elements. -/
  support : Set (Set Aux)

/-- Carrier projection of a `PredictiveRandomSet.mk` value. -/
@[simp] lemma PredictiveRandomSet.mk_carrier {Ω Aux : Type*} (c : Ω → Set Aux)
    (s : Set (Set Aux)) (ω : Ω) : (PredictiveRandomSet.mk c s).carrier ω = c ω := rfl

/-- Support projection of a `PredictiveRandomSet.mk` value. -/
@[simp] lemma PredictiveRandomSet.mk_support {Ω Aux : Type*} (c : Ω → Set Aux)
    (s : Set (Set Aux)) : (PredictiveRandomSet.mk c s).support = s := rfl

/-- A family $\mathbb{S}$ of subsets of $\mathrm{Aux}$ is nested (consonant) if for every pair
$S_1, S_2 \in \mathbb{S}$, either $S_1 \subseteq S_2$ or $S_2 \subseteq S_1$. -/
def IsNestedFamily {Aux : Type*} (𝕊 : Set (Set Aux)) : Prop :=
  ∀ S₁ ∈ 𝕊, ∀ S₂ ∈ 𝕊, S₁ ⊆ S₂ ∨ S₂ ⊆ S₁

/-- Pairwise inclusion-comparability characterization of `ProbabilityTheory.IsNestedFamily`. -/
@[simp, grind =] lemma isNestedFamily_iff {Aux : Type*} {𝕊 : Set (Set Aux)} :
    IsNestedFamily 𝕊 ↔ ∀ S₁ ∈ 𝕊, ∀ S₂ ∈ 𝕊, S₁ ⊆ S₂ ∨ S₂ ⊆ S₁ := Iff.rfl

/-- A family of subsets $\mathbb{S}$ is nested if and only if it forms a chain under set
inclusion. -/
theorem isNestedFamily_iff_isChain {Aux : Type*} {𝕊 : Set (Set Aux)} :
    IsNestedFamily 𝕊 ↔ IsChain (· ⊆ ·) 𝕊 := by
  refine ⟨fun h S₁ h₁ S₂ h₂ _ ↦ h S₁ h₁ S₂ h₂, fun h S₁ h₁ S₂ h₂ ↦ ?_⟩
  by_cases hne : S₁ = S₂
  · exact Or.inl hne.subset
  · exact h h₁ h₂ hne

/-- Any subfamily of a nested family of subsets is nested. -/
lemma IsNestedFamily.mono {Aux : Type*} {𝕊₁ 𝕊₂ : Set (Set Aux)} (h : 𝕊₁ ⊆ 𝕊₂)
    (h₂ : IsNestedFamily 𝕊₂) : IsNestedFamily 𝕊₁ :=
  fun S₁ h₁ S₂ h₂' ↦ h₂ S₁ (h h₁) S₂ (h h₂')

/-- The image of a nested family under an inclusion-monotone map is nested. -/
lemma IsNestedFamily.image_of_monotone {Aux₁ Aux₂ : Type*} {𝕊 : Set (Set Aux₁)}
    (h𝕊 : IsNestedFamily 𝕊) {f : Set Aux₁ → Set Aux₂}
    (hf : ∀ ⦃S₁ S₂⦄, S₁ ⊆ S₂ → f S₁ ⊆ f S₂) : IsNestedFamily (f '' 𝕊) := by
  rintro _ ⟨S₁, h₁, rfl⟩ _ ⟨S₂, h₂, rfl⟩
  exact (h𝕊 S₁ h₁ S₂ h₂).imp (fun h ↦ hf h) (fun h ↦ hf h)

/-- There exists a nonempty nested family of subsets of `Fin 2`. -/
theorem exists_isNestedFamily : ∃ 𝕊 : Set (Set (Fin 2)), 𝕊.Nonempty ∧ IsNestedFamily 𝕊 := by
  refine ⟨{∅, {0}, univ}, ⟨∅, by simp⟩, fun S₁ h₁ S₂ h₂ ↦ ?_⟩
  rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;> simp

/-- There exists a family of subsets of `Fin 2` that is not nested. -/
theorem exists_not_isNestedFamily : ∃ 𝕊 : Set (Set (Fin 2)), ¬ IsNestedFamily 𝕊 := by
  refine ⟨{{0}, {1}}, fun h ↦ ?_⟩
  rcases h {0} (by simp) {1} (by simp) with h01 | h10
  · exact zero_ne_one (mem_singleton_iff.mp (h01 (mem_singleton 0)))
  · exact one_ne_zero (mem_singleton_iff.mp (h10 (mem_singleton 1)))

/-- The closed sublevel set $\{u \in \mathrm{Aux} \mid h(u) \le r\}$ of a real-valued function
$h : \mathrm{Aux} \to \mathbb{R}$ at threshold $r \in \mathbb{R}$. -/
def sublevelSet {Aux : Type*} (h : Aux → ℝ) (r : ℝ) : Set Aux := {u : Aux | h u ≤ r}

/-- Definitional unfolding of `ProbabilityTheory.sublevelSet`. -/
lemma sublevelSet_def {Aux : Type*} (h : Aux → ℝ) (r : ℝ) :
    sublevelSet h r = {u : Aux | h u ≤ r} := rfl

/-- Membership characterization for `ProbabilityTheory.sublevelSet`. -/
@[simp, grind =] lemma mem_sublevelSet_iff {Aux : Type*} {h : Aux → ℝ} {r : ℝ} {u : Aux} :
    u ∈ sublevelSet h r ↔ h u ≤ r := Iff.rfl

/-- Preimage characterization of `sublevelSet h r` as $h^{-1}((-\infty, r])$. -/
lemma sublevelSet_eq_preimage {Aux : Type*} (h : Aux → ℝ) (r : ℝ) :
    sublevelSet h r = h ⁻¹' Iic r := rfl

/-- Monotonicity of `sublevelSet h r` in the threshold $r$. -/
lemma sublevelSet_mono {Aux : Type*} (h : Aux → ℝ) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    sublevelSet h r₁ ⊆ sublevelSet h r₂ :=
  fun _ hu ↦ hu.trans hr

/-- For measurable $h : \mathrm{Aux} \to \mathbb{R}$, every sublevel set is measurable. -/
lemma measurableSet_sublevelSet {Aux : Type*} [MeasurableSpace Aux] {h : Aux → ℝ}
    (hh : Measurable h) (r : ℝ) : MeasurableSet (sublevelSet h r) :=
  hh measurableSet_Iic

/-- For continuous $h : \mathrm{Aux} \to \mathbb{R}$, every sublevel set is closed. -/
lemma isClosed_sublevelSet {Aux : Type*} [TopologicalSpace Aux] {h : Aux → ℝ}
    (hh : Continuous h) (r : ℝ) : IsClosed (sublevelSet h r) :=
  isClosed_Iic.preimage hh

/-- The canonical nested focal support $\{\emptyset, \mathrm{Aux}\} \cup \{ \{u \mid h(u) \le r\}
\mid r \in \mathbb{R}\}$ generated by the sublevel sets of $h : \mathrm{Aux} \to \mathbb{R}$. -/
def sublevelSupport {Aux : Type*} (h : Aux → ℝ) : Set (Set Aux) :=
  {∅, univ} ∪ range (sublevelSet h)

/-- Definitional unfolding of `ProbabilityTheory.sublevelSupport`. -/
lemma sublevelSupport_def {Aux : Type*} (h : Aux → ℝ) :
    sublevelSupport h = {∅, univ} ∪ range (sublevelSet h) := rfl

/-- Membership characterization for `ProbabilityTheory.sublevelSupport`. -/
@[simp, grind =] lemma mem_sublevelSupport_iff {Aux : Type*} {h : Aux → ℝ} {F : Set Aux} :
    F ∈ sublevelSupport h ↔ F = ∅ ∨ F = univ ∨ ∃ r : ℝ, sublevelSet h r = F := by
  simp [sublevelSupport_def, or_assoc]

/-- The canonical sublevel support family `sublevelSupport h` is nested for any
$h : \mathrm{Aux} \to \mathbb{R}$. -/
lemma isNestedFamily_sublevelSupport {Aux : Type*} (h : Aux → ℝ) :
    IsNestedFamily (sublevelSupport h) := by
  intro F₁ h₁ F₂ h₂
  rw [mem_sublevelSupport_iff] at h₁ h₂
  rcases h₁ with rfl | rfl | ⟨r₁, rfl⟩
  · exact Or.inl (empty_subset _)
  · exact Or.inr (subset_univ _)
  · rcases h₂ with rfl | rfl | ⟨r₂, rfl⟩
    · exact Or.inr (empty_subset _)
    · exact Or.inl (subset_univ _)
    · exact (le_total r₁ r₂).imp (sublevelSet_mono h) (sublevelSet_mono h)

/-- When $h : \mathrm{Aux} \to \mathbb{R}$ is continuous, every focal element in
`sublevelSupport h` is closed. -/
theorem isClosed_of_mem_sublevelSupport {Aux : Type*} [TopologicalSpace Aux] {h : Aux → ℝ}
    (hh : Continuous h) {F : Set Aux} (hF : F ∈ sublevelSupport h) : IsClosed F := by
  rcases mem_sublevelSupport_iff.mp hF with rfl | rfl | ⟨r, rfl⟩
  exacts [isClosed_empty, isClosed_univ, isClosed_sublevelSet hh r]

/-- The canonical sublevel predictive random set $\mathcal{S}_h(u) = \{u' \mid h(u') \le h(u)\}$
defined directly on the auxiliary space $\mathrm{Aux}$ with support `sublevelSupport h`. -/
def sublevelPRS {Aux : Type*} (h : Aux → ℝ) : PredictiveRandomSet Aux Aux where
  carrier u := sublevelSet h (h u)
  support := sublevelSupport h

/-- Definitional unfolding of `ProbabilityTheory.sublevelPRS`. -/
lemma sublevelPRS_def {Aux : Type*} (h : Aux → ℝ) :
    sublevelPRS h = ⟨fun u ↦ sublevelSet h (h u), sublevelSupport h⟩ := rfl

/-- Carrier evaluation of `ProbabilityTheory.sublevelPRS`. -/
@[simp, grind =] lemma sublevelPRS_carrier {Aux : Type*} (h : Aux → ℝ) (u : Aux) :
    (sublevelPRS h).carrier u = sublevelSet h (h u) := rfl

/-- Support family of `ProbabilityTheory.sublevelPRS`. -/
@[simp, grind =] lemma sublevelPRS_support {Aux : Type*} (h : Aux → ℝ) :
    (sublevelPRS h).support = sublevelSupport h := rfl

end NestedFamiliesAndSublevel

section BeliefAdmissibilityAndSublevel

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- The Inferential Model belief function
$\mathrm{bel}_x(A; \mathcal{S}) = P_\Omega(\{\omega \mid \mathcal{S}(\omega) \subseteq U_A(x)\})$
measuring the probability that the combined random focal set $\Theta_x(\mathcal{S}(\omega))$ is
completely contained in $A$. -/
noncomputable def belief {Ω Sample Param Aux : Type*} [MeasurableSpace Ω] (P_Ω : Measure Ω)
    (Θ : Sample → Aux → Set Param) (S : PredictiveRandomSet Ω Aux) (A : Set Param)
    (x : Sample) : ℝ :=
  P_Ω.real {ω : Ω | S.carrier ω ⊆ aEvent Θ A x}

/-- Functional definitional unfolding of `ProbabilityTheory.belief`. -/
lemma belief_def {Ω Sample Param Aux : Type*} [MeasurableSpace Ω] (P_Ω : Measure Ω)
    (Θ : Sample → Aux → Set Param) (S : PredictiveRandomSet Ω Aux) :
    belief P_Ω Θ S = fun A x ↦ P_Ω.real {ω : Ω | S.carrier ω ⊆ aEvent Θ A x} := rfl

/-- Pointwise evaluation of `ProbabilityTheory.belief`. -/
@[simp, grind =] lemma belief_apply {Ω Sample Param Aux : Type*} [MeasurableSpace Ω]
    (P_Ω : Measure Ω) (Θ : Sample → Aux → Set Param) (S : PredictiveRandomSet Ω Aux)
    (A : Set Param) (x : Sample) :
    belief P_Ω Θ S A x = P_Ω.real {ω : Ω | S.carrier ω ⊆ aEvent Θ A x} := rfl

/-- Characterization of belief via containment of the combined random focal set in $A$. -/
lemma belief_eq_measureReal_combinedFocalSet {Ω Sample Param Aux : Type*} [MeasurableSpace Ω]
    (P_Ω : Measure Ω) (Θ : Sample → Aux → Set Param) (S : PredictiveRandomSet Ω Aux)
    (A : Set Param) (x : Sample) :
    belief P_Ω Θ S A x = P_Ω.real {ω : Ω | combinedFocalSet Θ x (S.carrier ω) ⊆ A} := by
  simp only [belief_apply, combinedFocalSet_subset_iff]

/-- The Inferential Model plausibility function
$\mathrm{pl}_x(A; \mathcal{S}) = 1 - \mathrm{bel}_x(A^c; \mathcal{S})$. -/
noncomputable def plausibility {Ω Sample Param Aux : Type*} [MeasurableSpace Ω] (P_Ω : Measure Ω)
    (Θ : Sample → Aux → Set Param) (S : PredictiveRandomSet Ω Aux) (A : Set Param)
    (x : Sample) : ℝ :=
  1 - belief P_Ω Θ S Aᶜ x

/-- Definitional unfolding of `ProbabilityTheory.plausibility`. -/
lemma plausibility_def {Ω Sample Param Aux : Type*} [MeasurableSpace Ω] (P_Ω : Measure Ω)
    (Θ : Sample → Aux → Set Param) (S : PredictiveRandomSet Ω Aux) (A : Set Param) (x : Sample) :
    plausibility P_Ω Θ S A x = 1 - belief P_Ω Θ S Aᶜ x := rfl

/-- Pointwise evaluation of `ProbabilityTheory.plausibility` in terms of `P_Ω.real`. -/
@[simp, grind =] lemma plausibility_apply {Ω Sample Param Aux : Type*} [MeasurableSpace Ω]
    (P_Ω : Measure Ω) (Θ : Sample → Aux → Set Param) (S : PredictiveRandomSet Ω Aux)
    (A : Set Param) (x : Sample) :
    plausibility P_Ω Θ S A x = 1 - P_Ω.real {ω : Ω | S.carrier ω ⊆ aEvent Θ Aᶜ x} := rfl

/-- Duality between plausibility of $A^c$ and belief in $A$. -/
lemma plausibility_compl {Ω Sample Param Aux : Type*} [MeasurableSpace Ω] (P_Ω : Measure Ω)
    (Θ : Sample → Aux → Set Param) (S : PredictiveRandomSet Ω Aux) (A : Set Param) (x : Sample) :
    plausibility P_Ω Θ S Aᶜ x = 1 - belief P_Ω Θ S A x := by simp

/-- Nonnegativity of belief for any measure $P_\Omega$. -/
lemma belief_nonneg {Ω Sample Param Aux : Type*} [MeasurableSpace Ω] (P_Ω : Measure Ω)
    (Θ : Sample → Aux → Set Param) (S : PredictiveRandomSet Ω Aux) (A : Set Param) (x : Sample) :
    0 ≤ belief P_Ω Θ S A x := measureReal_nonneg

/-- Under a probability measure $P_\Omega$, belief never exceeds $1$. -/
lemma belief_le_one {Ω Sample Param Aux : Type*} [MeasurableSpace Ω] (P_Ω : Measure Ω)
    [IsProbabilityMeasure P_Ω] (Θ : Sample → Aux → Set Param) (S : PredictiveRandomSet Ω Aux)
    (A : Set Param) (x : Sample) : belief P_Ω Θ S A x ≤ 1 :=
  measureReal_le_one

/-- Under a probability measure $P_\Omega$, the belief in the full parameter space equals $1$. -/
lemma belief_univ {Ω Sample Param Aux : Type*} [MeasurableSpace Ω]
    (P_Ω : Measure Ω) [IsProbabilityMeasure P_Ω] (Θ : Sample → Aux → Set Param)
    (S : PredictiveRandomSet Ω Aux) (x : Sample) : belief P_Ω Θ S univ x = 1 := by
  simp [belief_apply]

/-- When $\Theta$ is nonempty-valued and $\mathcal{S}(\omega)$ is nonempty almost surely under
$P_\Omega$, the belief in the empty assertion vanishes. -/
theorem belief_empty_of_isNonemptyFocal {Ω Sample Param Aux : Type*} [MeasurableSpace Ω]
    (P_Ω : Measure Ω) {Θ : Sample → Aux → Set Param} (hΘ : IsNonemptyFocal Θ)
    {S : PredictiveRandomSet Ω Aux} (hS : ∀ᵐ ω ∂P_Ω, (S.carrier ω).Nonempty) (x : Sample) :
    belief P_Ω Θ S ∅ x = 0 := by
  rw [belief_apply, aEvent_empty_of_isNonemptyFocal hΘ x]
  have hsub : {ω : Ω | S.carrier ω ⊆ ∅} ⊆ {ω : Ω | (S.carrier ω).Nonempty}ᶜ :=
    fun ω hω hne ↦ hne.ne_empty (eq_empty_of_subset hω rfl)
  have hnull : P_Ω {ω : Ω | S.carrier ω ⊆ ∅} = 0 :=
    measure_mono_null hsub (mem_ae_iff.mp hS)
  rw [measureReal_def, hnull, ENNReal.toReal_zero]

/-- Monotonicity of belief with respect to the assertion $A$ under a finite measure $P_\Omega$. -/
lemma belief_mono {Ω Sample Param Aux : Type*} [MeasurableSpace Ω] (P_Ω : Measure Ω)
    [IsFiniteMeasure P_Ω] (Θ : Sample → Aux → Set Param) (S : PredictiveRandomSet Ω Aux)
    {A₁ A₂ : Set Param} (hA : A₁ ⊆ A₂) (x : Sample) :
    belief P_Ω Θ S A₁ x ≤ belief P_Ω Θ S A₂ x :=
  measureReal_mono (fun _ hω ↦ hω.trans (aEvent_mono hA x)) (measure_ne_top P_Ω _)

/-- Under a probability measure $P_\Omega$, plausibility is nonnegative. -/
lemma plausibility_nonneg {Ω Sample Param Aux : Type*} [MeasurableSpace Ω] (P_Ω : Measure Ω)
    [IsProbabilityMeasure P_Ω] (Θ : Sample → Aux → Set Param) (S : PredictiveRandomSet Ω Aux)
    (A : Set Param) (x : Sample) : 0 ≤ plausibility P_Ω Θ S A x :=
  sub_nonneg.mpr (belief_le_one P_Ω Θ S Aᶜ x)

/-- Plausibility never exceeds $1$ for any measure $P_\Omega$. -/
lemma plausibility_le_one {Ω Sample Param Aux : Type*} [MeasurableSpace Ω] (P_Ω : Measure Ω)
    (Θ : Sample → Aux → Set Param) (S : PredictiveRandomSet Ω Aux) (A : Set Param) (x : Sample) :
    plausibility P_Ω Θ S A x ≤ 1 := by
  rw [plausibility_def]; linarith [belief_nonneg P_Ω Θ S Aᶜ x]

/-- Under a probability measure $P_\Omega$, the plausibility of the empty assertion vanishes. -/
lemma plausibility_empty {Ω Sample Param Aux : Type*} [MeasurableSpace Ω]
    (P_Ω : Measure Ω) [IsProbabilityMeasure P_Ω] (Θ : Sample → Aux → Set Param)
    (S : PredictiveRandomSet Ω Aux) (x : Sample) : plausibility P_Ω Θ S ∅ x = 0 := by
  simp

/-- When $\Theta$ is nonempty-valued and $\mathcal{S}(\omega)$ is nonempty almost surely under
$P_\Omega$, the plausibility of the full parameter space equals $1$. -/
theorem plausibility_univ_of_isNonemptyFocal {Ω Sample Param Aux : Type*} [MeasurableSpace Ω]
    (P_Ω : Measure Ω) {Θ : Sample → Aux → Set Param} (hΘ : IsNonemptyFocal Θ)
    {S : PredictiveRandomSet Ω Aux} (hS : ∀ᵐ ω ∂P_Ω, (S.carrier ω).Nonempty) (x : Sample) :
    plausibility P_Ω Θ S univ x = 1 := by
  rw [plausibility_def, compl_univ, belief_empty_of_isNonemptyFocal P_Ω hΘ hS x, sub_zero]

/-- Monotonicity of plausibility with respect to the assertion $A$ under a finite measure
$P_\Omega$. -/
lemma plausibility_mono {Ω Sample Param Aux : Type*} [MeasurableSpace Ω] (P_Ω : Measure Ω)
    [IsFiniteMeasure P_Ω] (Θ : Sample → Aux → Set Param) (S : PredictiveRandomSet Ω Aux)
    {A₁ A₂ : Set Param} (hA : A₁ ⊆ A₂) (x : Sample) :
    plausibility P_Ω Θ S A₁ x ≤ plausibility P_Ω Θ S A₂ x :=
  sub_le_sub_left (belief_mono P_Ω Θ S (compl_subset_compl.mpr hA) x) 1

/-- When the containment event $\{\omega \mid \mathcal{S}(\omega) \subseteq U_{A^c}(x)\}$ is
measurable, plausibility equals the probability that the combined random focal set intersects
$A$. -/
theorem plausibility_eq_measureReal_inter {Ω Sample Param Aux : Type*} [MeasurableSpace Ω]
    (P_Ω : Measure Ω) [IsProbabilityMeasure P_Ω] (Θ : Sample → Aux → Set Param)
    (S : PredictiveRandomSet Ω Aux) (A : Set Param) (x : Sample)
    (hm : MeasurableSet {ω : Ω | S.carrier ω ⊆ aEvent Θ Aᶜ x}) :
    plausibility P_Ω Θ S A x =
      P_Ω.real {ω : Ω | (combinedFocalSet Θ x (S.carrier ω) ∩ A).Nonempty} := by
  have heq : {ω : Ω | (combinedFocalSet Θ x (S.carrier ω) ∩ A).Nonempty} =
      {ω : Ω | S.carrier ω ⊆ aEvent Θ Aᶜ x}ᶜ := by
    ext ω; simp only [mem_ofPred_eq, nonempty_combinedFocalSet_inter_iff, mem_compl_iff]
  rw [heq, probReal_compl_eq_one_sub hm, plausibility_apply]

/-- When $\Theta$ is nonempty-valued, $\mathcal{S}(\omega)$ is nonempty almost surely, and the
complementary containment event is measurable, belief never exceeds plausibility. -/
theorem belief_le_plausibility {Ω Sample Param Aux : Type*} [MeasurableSpace Ω]
    (P_Ω : Measure Ω) [IsProbabilityMeasure P_Ω] {Θ : Sample → Aux → Set Param}
    (hΘ : IsNonemptyFocal Θ) {S : PredictiveRandomSet Ω Aux}
    (hS : ∀ᵐ ω ∂P_Ω, (S.carrier ω).Nonempty) (A : Set Param) (x : Sample)
    (hm : MeasurableSet {ω : Ω | S.carrier ω ⊆ aEvent Θ Aᶜ x}) :
    belief P_Ω Θ S A x ≤ plausibility P_Ω Θ S A x := by
  rw [plausibility_eq_measureReal_inter P_Ω Θ S A x hm, belief_apply]
  have hae : ({ω : Ω | S.carrier ω ⊆ aEvent Θ A x} : Set Ω) ≤ᵐ[P_Ω]
      {ω : Ω | (combinedFocalSet Θ x (S.carrier ω) ∩ A).Nonempty} := by
    filter_upwards [hS] with ω ⟨u, hu⟩ hsubA
    obtain ⟨θ, hθ⟩ := hΘ x u
    exact ⟨θ, mem_combinedFocalSet_iff.mpr ⟨u, hu, hθ⟩, hsubA hu hθ⟩
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae)

/-- For disjoint assertions $A_1, A_2 \subseteq \mathrm{Param}$ under a finite measure $P_\Omega$,
a nonempty-valued focal map $\Theta$, an almost surely nonempty random set $\mathcal{S}$, and a
measurable containment event for $A_2$, belief is superadditive:
$\mathrm{bel}_x(A_1; \mathcal{S}) + \mathrm{bel}_x(A_2; \mathcal{S}) \le
\mathrm{bel}_x(A_1 \cup A_2; \mathcal{S})$. -/
theorem belief_superadditive_disjoint {Ω Sample Param Aux : Type*} [MeasurableSpace Ω]
    (P_Ω : Measure Ω) [IsFiniteMeasure P_Ω] {Θ : Sample → Aux → Set Param}
    (hΘ : IsNonemptyFocal Θ) {S : PredictiveRandomSet Ω Aux}
    (hS : ∀ᵐ ω ∂P_Ω, (S.carrier ω).Nonempty) {A₁ A₂ : Set Param} (hdisj : Disjoint A₁ A₂)
    (x : Sample) (hm₂ : MeasurableSet {ω : Ω | S.carrier ω ⊆ aEvent Θ A₂ x}) :
    belief P_Ω Θ S A₁ x + belief P_Ω Θ S A₂ x ≤ belief P_Ω Θ S (A₁ ∪ A₂) x := by
  simp only [belief_apply]
  have hsub : {ω : Ω | S.carrier ω ⊆ aEvent Θ A₁ x} ∩ {ω : Ω | S.carrier ω ⊆ aEvent Θ A₂ x} ⊆
      {ω : Ω | (S.carrier ω).Nonempty}ᶜ := fun ω hω ⟨u, hu⟩ ↦
    disjoint_left.mp (disjoint_aEvent_of_disjoint hΘ hdisj x) (hω.1 hu) (hω.2 hu)
  have hd : AEDisjoint P_Ω {ω : Ω | S.carrier ω ⊆ aEvent Θ A₁ x}
      {ω : Ω | S.carrier ω ⊆ aEvent Θ A₂ x} :=
    measure_mono_null hsub (mem_ae_iff.mp hS)
  rw [← measureReal_union₀ hm₂.nullMeasurableSet hd]
  exact measureReal_mono fun ω hω ↦ hω.elim
    (fun h₁ ↦ h₁.trans (aEvent_mono subset_union_left x))
    (fun h₂ ↦ h₂.trans (aEvent_mono subset_union_right x))

/-- For assertions $A_1, A_2 \subseteq \mathrm{Param}$ under a probability measure $P_\Omega$ with
measurable complementary containment events for $A_1$ and $A_2$, plausibility is subadditive:
$\mathrm{pl}_x(A_1 \cup A_2; \mathcal{S}) \le
\mathrm{pl}_x(A_1; \mathcal{S}) + \mathrm{pl}_x(A_2; \mathcal{S})$. -/
theorem plausibility_subadditive_union {Ω Sample Param Aux : Type*} [MeasurableSpace Ω]
    (P_Ω : Measure Ω) [IsProbabilityMeasure P_Ω] (Θ : Sample → Aux → Set Param)
    (S : PredictiveRandomSet Ω Aux) {A₁ A₂ : Set Param} (x : Sample)
    (hm₁ : MeasurableSet {ω : Ω | S.carrier ω ⊆ aEvent Θ A₁ᶜ x})
    (hm₂ : MeasurableSet {ω : Ω | S.carrier ω ⊆ aEvent Θ A₂ᶜ x}) :
    plausibility P_Ω Θ S (A₁ ∪ A₂) x ≤
      plausibility P_Ω Θ S A₁ x + plausibility P_Ω Θ S A₂ x := by
  have hm₁₂ : MeasurableSet {ω : Ω | S.carrier ω ⊆ aEvent Θ (A₁ ∪ A₂)ᶜ x} := by
    have heq : {ω : Ω | S.carrier ω ⊆ aEvent Θ (A₁ ∪ A₂)ᶜ x} =
        {ω : Ω | S.carrier ω ⊆ aEvent Θ A₁ᶜ x} ∩ {ω : Ω | S.carrier ω ⊆ aEvent Θ A₂ᶜ x} := by
      ext ω
      simp only [compl_union, aEvent_inter, mem_ofPred_eq, subset_inter_iff, mem_inter_iff]
    rw [heq]
    exact hm₁.inter hm₂
  rw [plausibility_eq_measureReal_inter P_Ω Θ S (A₁ ∪ A₂) x hm₁₂,
    plausibility_eq_measureReal_inter P_Ω Θ S A₁ x hm₁,
    plausibility_eq_measureReal_inter P_Ω Θ S A₂ x hm₂]
  have hunion : {ω : Ω | (combinedFocalSet Θ x (S.carrier ω) ∩ (A₁ ∪ A₂)).Nonempty} ⊆
      {ω : Ω | (combinedFocalSet Θ x (S.carrier ω) ∩ A₁).Nonempty} ∪
        {ω : Ω | (combinedFocalSet Θ x (S.carrier ω) ∩ A₂).Nonempty} := by
    intro ω ⟨θ, hθS, hθA⟩
    exact hθA.imp (fun h₁ ↦ ⟨θ, hθS, h₁⟩) (fun h₂ ↦ ⟨θ, hθS, h₂⟩)
  exact (measureReal_mono hunion).trans (measureReal_union_le _ _)

/-- A predictive random set $\mathcal{S}$ on $(\Omega, P_\Omega)$ for an auxiliary law
$(\mathrm{Aux}, P_U)$ is admissible if its support $\mathbb{S}$ contains $\emptyset$ and
$\mathrm{Aux}$, is nested, consists of measurable sets, contains every realization
$\mathcal{S}(\omega)$, and satisfies the natural capacity law
$P_\Omega(\mathcal{S} \subseteq K) = \sup \{P_U(F) \mid F \in \mathbb{S}, F \subseteq K\}$ with
measurable containment events for every subset $K \subseteq \mathrm{Aux}$. -/
def IsAdmissiblePRS {Ω Aux : Type*} [MeasurableSpace Ω] [MeasurableSpace Aux]
    (P_Ω : Measure Ω) (P_U : Measure Aux) (S : PredictiveRandomSet Ω Aux) : Prop :=
  ∅ ∈ S.support ∧ univ ∈ S.support ∧ IsNestedFamily S.support ∧
    (∀ F ∈ S.support, MeasurableSet F) ∧ (∀ ω, S.carrier ω ∈ S.support) ∧
    (∀ K : Set Aux, MeasurableSet {ω : Ω | S.carrier ω ⊆ K}) ∧
    ∀ K : Set Aux, P_Ω.real {ω : Ω | S.carrier ω ⊆ K} =
      sSup ((fun F : Set Aux ↦ P_U.real F) '' {F : Set Aux | F ∈ S.support ∧ F ⊆ K})

/-- Characterization of `ProbabilityTheory.IsAdmissiblePRS` by support nestedness, measurability,
and the capacity supremum law. -/
@[simp, grind =] lemma isAdmissiblePRS_iff {Ω Aux : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Aux] {P_Ω : Measure Ω} {P_U : Measure Aux} {S : PredictiveRandomSet Ω Aux} :
    IsAdmissiblePRS P_Ω P_U S ↔
      ∅ ∈ S.support ∧ univ ∈ S.support ∧ IsNestedFamily S.support ∧
        (∀ F ∈ S.support, MeasurableSet F) ∧ (∀ ω, S.carrier ω ∈ S.support) ∧
        (∀ K : Set Aux, MeasurableSet {ω : Ω | S.carrier ω ⊆ K}) ∧
        ∀ K : Set Aux, P_Ω.real {ω : Ω | S.carrier ω ⊆ K} =
          sSup ((fun F : Set Aux ↦ P_U.real F) '' {F : Set Aux | F ∈ S.support ∧ F ⊆ K}) :=
  Iff.rfl

/-- The support of an admissible predictive random set contains the empty set. -/
lemma IsAdmissiblePRS.empty_mem_support {Ω Aux : Type*} [MeasurableSpace Ω] [MeasurableSpace Aux]
    {P_Ω : Measure Ω} {P_U : Measure Aux} {S : PredictiveRandomSet Ω Aux}
    (h : IsAdmissiblePRS P_Ω P_U S) : ∅ ∈ S.support := h.1

/-- The support of an admissible predictive random set contains the full auxiliary space. -/
lemma IsAdmissiblePRS.univ_mem_support {Ω Aux : Type*} [MeasurableSpace Ω] [MeasurableSpace Aux]
    {P_Ω : Measure Ω} {P_U : Measure Aux} {S : PredictiveRandomSet Ω Aux}
    (h : IsAdmissiblePRS P_Ω P_U S) : univ ∈ S.support := h.2.1

/-- The support of an admissible predictive random set is a nested family. -/
lemma IsAdmissiblePRS.isNestedFamily_support {Ω Aux : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Aux] {P_Ω : Measure Ω} {P_U : Measure Aux} {S : PredictiveRandomSet Ω Aux}
    (h : IsAdmissiblePRS P_Ω P_U S) : IsNestedFamily S.support := h.2.2.1

/-- Every focal element in the support of an admissible predictive random set is measurable. -/
lemma IsAdmissiblePRS.measurableSet_of_mem_support {Ω Aux : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Aux] {P_Ω : Measure Ω} {P_U : Measure Aux} {S : PredictiveRandomSet Ω Aux}
    (h : IsAdmissiblePRS P_Ω P_U S) {F : Set Aux} (hF : F ∈ S.support) : MeasurableSet F :=
  h.2.2.2.1 F hF

/-- Every realization `S.carrier ω` of an admissible predictive random set lies in `S.support`. -/
lemma IsAdmissiblePRS.carrier_mem_support {Ω Aux : Type*} [MeasurableSpace Ω] [MeasurableSpace Aux]
    {P_Ω : Measure Ω} {P_U : Measure Aux} {S : PredictiveRandomSet Ω Aux}
    (h : IsAdmissiblePRS P_Ω P_U S) (ω : Ω) : S.carrier ω ∈ S.support := h.2.2.2.2.1 ω

/-- For any auxiliary subset `K`, the containment event `{ω | S.carrier ω ⊆ K}` of an admissible
predictive random set is measurable. -/
lemma IsAdmissiblePRS.measurableSet_subset {Ω Aux : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Aux] {P_Ω : Measure Ω} {P_U : Measure Aux} {S : PredictiveRandomSet Ω Aux}
    (h : IsAdmissiblePRS P_Ω P_U S) (K : Set Aux) : MeasurableSet {ω : Ω | S.carrier ω ⊆ K} :=
  h.2.2.2.2.2.1 K

/-- Capacity supremum law for an admissible predictive random set evaluated on an auxiliary subset
`K`. -/
lemma IsAdmissiblePRS.measureReal_subset {Ω Aux : Type*} [MeasurableSpace Ω] [MeasurableSpace Aux]
    {P_Ω : Measure Ω} {P_U : Measure Aux} {S : PredictiveRandomSet Ω Aux}
    (h : IsAdmissiblePRS P_Ω P_U S) (K : Set Aux) :
    P_Ω.real {ω : Ω | S.carrier ω ⊆ K} =
      sSup ((fun F : Set Aux ↦ P_U.real F) '' {F : Set Aux | F ∈ S.support ∧ F ⊆ K}) :=
  h.2.2.2.2.2.2 K

/-- For any auxiliary subset `K`, the image of `P_U.real` over support elements contained in `K` is
nonempty (witnessed by `∅ ∈ S.support`). -/
lemma IsAdmissiblePRS.nonempty_image_subset {Ω Aux : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Aux] {P_Ω : Measure Ω} {P_U : Measure Aux} {S : PredictiveRandomSet Ω Aux}
    (h : IsAdmissiblePRS P_Ω P_U S) (K : Set Aux) :
    ((fun F : Set Aux ↦ P_U.real F) '' {F : Set Aux | F ∈ S.support ∧ F ⊆ K}).Nonempty :=
  ⟨P_U.real ∅, ∅, ⟨h.empty_mem_support, empty_subset K⟩, rfl⟩

/-- Under any finite auxiliary measure $P_U$, the set of real measures of support subsets contained
in $K$ is bounded above by $P_U(\mathrm{Aux})$. -/
lemma bddAbove_measureReal_image_subset {Aux : Type*} [MeasurableSpace Aux] (P_U : Measure Aux)
    [IsFiniteMeasure P_U] (𝕊 : Set (Set Aux)) (K : Set Aux) :
    BddAbove ((fun F : Set Aux ↦ P_U.real F) '' {F : Set Aux | F ∈ 𝕊 ∧ F ⊆ K}) :=
  ⟨P_U.real univ, by rintro _ ⟨F, _, rfl⟩; exact measureReal_mono (subset_univ F)⟩

/-- Supremum representation of belief for an admissible predictive random set. -/
lemma IsAdmissiblePRS.belief_eq_sSup {Ω Sample Param Aux : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Aux] {P_Ω : Measure Ω} {P_U : Measure Aux} {S : PredictiveRandomSet Ω Aux}
    (h : IsAdmissiblePRS P_Ω P_U S) (Θ : Sample → Aux → Set Param) (A : Set Param) (x : Sample) :
    belief P_Ω Θ S A x =
      sSup ((fun F : Set Aux ↦ P_U.real F) ''
        {F : Set Aux | F ∈ S.support ∧ F ⊆ aEvent Θ A x}) :=
  h.measureReal_subset (aEvent Θ A x)

/-- **Universal Belief Upper Bound**: for any admissible predictive random set $\mathcal{S}$ under
a finite auxiliary measure $P_U$, the belief in $A$ at sample $x$ never exceeds the auxiliary
measure $P_U(U_A(x))$ of the $a$-event. -/
theorem IsAdmissiblePRS.belief_le_measureReal_aEvent {Ω Sample Param Aux : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Aux] {P_Ω : Measure Ω} {P_U : Measure Aux}
    [IsFiniteMeasure P_U] {S : PredictiveRandomSet Ω Aux} (hS : IsAdmissiblePRS P_Ω P_U S)
    (Θ : Sample → Aux → Set Param) (A : Set Param) (x : Sample) :
    belief P_Ω Θ S A x ≤ P_U.real (aEvent Θ A x) := by
  rw [hS.belief_eq_sSup]
  refine csSup_le (hS.nonempty_image_subset _) ?_
  rintro _ ⟨F, ⟨_, hFA⟩, rfl⟩
  exact measureReal_mono hFA

private lemma measurableSet_isLowerSet_real {L : Set ℝ} (hL : IsLowerSet L) : MeasurableSet L := by
  rcases L.eq_empty_or_nonempty with rfl | hne
  · exact MeasurableSet.empty
  · by_cases hbdd : BddAbove L
    · let a := sSup L
      by_cases ha : a ∈ L
      · have h_eq : L = Iic a :=
          Subset.antisymm (fun x hx ↦ le_csSup hbdd hx) (fun x (hx : x ≤ a) ↦ hL hx ha)
        rw [h_eq]
        exact measurableSet_Iic
      · have h_eq : L = Iio a := by
          ext x; simp only [mem_Iio]
          refine ⟨fun hx ↦ lt_of_le_of_ne (le_csSup hbdd hx) (fun heq ↦ ha (heq ▸ hx)),
            fun hxa ↦ ?_⟩
          obtain ⟨y, hyL, hxy⟩ := (lt_csSup_iff hbdd hne).mp hxa
          exact hL hxy.le hyL
        rw [h_eq]; exact measurableSet_Iio
    · have h_univ : L = univ := eq_univ_of_forall fun x ↦ by
        obtain ⟨y, hyL, hxy⟩ := not_bddAbove_iff.mp hbdd x
        exact hL hxy.le hyL
      rw [h_univ]; exact MeasurableSet.univ

private lemma tendsto_measureReal_iUnion_atTop {Aux : Type*} [MeasurableSpace Aux]
    (P_U : Measure Aux) [IsFiniteMeasure P_U] {s : ℕ → Set Aux} (hs : Monotone s) :
    Tendsto (fun n ↦ P_U.real (s n)) atTop (𝓝 (P_U.real (⋃ n, s n))) := by
  simp only [measureReal_def]
  exact (ENNReal.tendsto_toReal (measure_ne_top P_U _)).comp (tendsto_measure_iUnion_atTop hs)

/-- **Canonical Sublevel Admissibility Theorem**: for any measurable function
$h : \mathrm{Aux} \to \mathbb{R}$ and finite measure $P_U$ on $\mathrm{Aux}$, the canonical
sublevel predictive random set `sublevelPRS h` is admissible (`IsAdmissiblePRS P_U P_U`). -/
theorem isAdmissiblePRS_sublevelPRS {Aux : Type*} [MeasurableSpace Aux] (P_U : Measure Aux)
    [IsFiniteMeasure P_U] {h : Aux → ℝ} (hh : Measurable h) :
    IsAdmissiblePRS P_U P_U (sublevelPRS h) := by
  have hF_meas : ∀ F ∈ sublevelSupport h, MeasurableSet F := fun F hF ↦ by
    rcases mem_sublevelSupport_iff.mp hF with rfl | rfl | ⟨r, rfl⟩
    exacts [MeasurableSet.empty, MeasurableSet.univ, measurableSet_sublevelSet hh r]
  have hL_lower : ∀ K : Set Aux, IsLowerSet {t : ℝ | sublevelSet h t ⊆ K} :=
    fun K _ _ hle ht ↦ (sublevelSet_mono h hle).trans ht
  have hpre : ∀ K : Set Aux,
      {u : Aux | (sublevelPRS h).carrier u ⊆ K} = h ⁻¹' {t : ℝ | sublevelSet h t ⊆ K} :=
    fun _ ↦ rfl
  refine ⟨by simp, by simp, isNestedFamily_sublevelSupport h, hF_meas,
    fun u ↦ mem_sublevelSupport_iff.mpr (Or.inr (Or.inr ⟨h u, rfl⟩)),
    fun K ↦ hpre K ▸ hh (measurableSet_isLowerSet_real (hL_lower K)), fun K ↦ ?_⟩
  let S_K : Set (Set Aux) := {F : Set Aux | F ∈ sublevelSupport h ∧ F ⊆ K}
  have hne : ((fun F : Set Aux ↦ P_U.real F) '' S_K).Nonempty :=
    ⟨P_U.real ∅, ∅, ⟨by simp, empty_subset K⟩, rfl⟩
  have hbdd : BddAbove ((fun F : Set Aux ↦ P_U.real F) '' S_K) :=
    bddAbove_measureReal_image_subset P_U (sublevelSupport h) K
  apply le_antisymm
  · let L : Set ℝ := {t : ℝ | sublevelSet h t ⊆ K}
    rcases L.eq_empty_or_nonempty with hL_empty | hL_ne
    · have hE_empty : {u : Aux | (sublevelPRS h).carrier u ⊆ K} = ∅ := by
        have hL_empty' : {t : ℝ | sublevelSet h t ⊆ K} = ∅ := hL_empty
        rw [hpre K, hL_empty', preimage_empty]
      rw [hE_empty, measureReal_empty]
      exact le_csSup_of_le hbdd ⟨∅, ⟨by simp, empty_subset K⟩, rfl⟩ (by simp)
    · by_cases hL_bdd : BddAbove L
      · let a := sSup L
        by_cases ha : a ∈ L
        · have hsub_a : {u : Aux | (sublevelPRS h).carrier u ⊆ K} ⊆ sublevelSet h a :=
            fun _ hu ↦ le_csSup hL_bdd hu
          exact (measureReal_mono hsub_a).trans
            (le_csSup hbdd ⟨sublevelSet h a, ⟨by simp, ha⟩, rfl⟩)
        · have hL_eq : L = Iio a := by
            ext t; simp only [mem_Iio]
            refine ⟨fun ht ↦ lt_of_le_of_ne (le_csSup hL_bdd ht) (fun heq ↦ ha (heq ▸ ht)),
              fun hta ↦ ?_⟩
            obtain ⟨y, hyL, hty⟩ := (lt_csSup_iff hL_bdd hL_ne).mp hta
            exact hL_lower K hty.le hyL
          have hE_eq : {u : Aux | (sublevelPRS h).carrier u ⊆ K} =
              ⋃ n : ℕ, sublevelSet h (a - 1 / ((n : ℝ) + 1)) := by
            have hL_eq' : {t : ℝ | sublevelSet h t ⊆ K} = Iio a := hL_eq
            rw [hpre K, hL_eq']; ext u
            simp only [mem_preimage, mem_Iio, mem_iUnion, mem_sublevelSet_iff]
            refine ⟨fun hu ↦ ?_, fun ⟨n, hn⟩ ↦ lt_of_le_of_lt hn (sub_lt_self a (by positivity))⟩
            obtain ⟨n, hn⟩ := exists_nat_gt (1 / (a - h u))
            have hlt : 1 / ((n : ℝ) + 1) < a - h u :=
              (one_div_lt (by positivity) (sub_pos.mpr hu)).mpr (hn.trans (lt_add_one (n : ℝ)))
            exact ⟨n, by linarith⟩
          have hmono : Monotone (fun n : ℕ ↦ sublevelSet h (a - 1 / ((n : ℝ) + 1))) :=
            fun _ _ hmn ↦ sublevelSet_mono h
              (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by gcongr)) a)
          rw [hE_eq]
          refine le_of_tendsto (tendsto_measureReal_iUnion_atTop P_U hmono)
            (Eventually.of_forall fun n ↦ ?_)
          have hmem_L : a - 1 / ((n : ℝ) + 1) ∈ L := by
            rw [hL_eq, mem_Iio]; exact sub_lt_self a (by positivity)
          exact le_csSup hbdd ⟨sublevelSet h (a - 1 / ((n : ℝ) + 1)), ⟨by simp, hmem_L⟩, rfl⟩
      · have hL_univ : L = univ := eq_univ_of_forall fun t ↦ by
          obtain ⟨y, hyL, hty⟩ := not_bddAbove_iff.mp hL_bdd t; exact hL_lower K hty.le hyL
        have hE_eq : {u : Aux | (sublevelPRS h).carrier u ⊆ K} =
            ⋃ n : ℕ, sublevelSet h (n : ℝ) := by
          have hL_univ' : {t : ℝ | sublevelSet h t ⊆ K} = univ := hL_univ
          rw [hpre K, hL_univ', preimage_univ]
          exact (eq_univ_of_forall fun u ↦ mem_iUnion.mpr ⟨⌈h u⌉₊, Nat.le_ceil (h u)⟩).symm
        have hmono : Monotone (fun n : ℕ ↦ sublevelSet h (n : ℝ)) :=
          fun _ _ hmn ↦ sublevelSet_mono h (by exact_mod_cast hmn)
        rw [hE_eq]
        refine le_of_tendsto (tendsto_measureReal_iUnion_atTop P_U hmono)
          (Eventually.of_forall fun n ↦ ?_)
        have hmem_L : (n : ℝ) ∈ L := by rw [hL_univ]; exact mem_univ _
        exact le_csSup hbdd ⟨sublevelSet h (n : ℝ), ⟨by simp, hmem_L⟩, rfl⟩
  · refine csSup_le hne ?_
    rintro _ ⟨F, ⟨hF_supp, hFK⟩, rfl⟩
    refine measureReal_mono ?_
    rcases mem_sublevelSupport_iff.mp hF_supp with rfl | rfl | ⟨r, rfl⟩
    · exact empty_subset _
    · exact fun _ _ ↦ (subset_univ _).trans (univ_subset_iff.mp hFK ▸ Subset.rfl)
    · exact fun _ hu ↦ (sublevelSet_mono h hu).trans hFK

/-- There exists a probability measure on `ℝ` and an admissible predictive random set on `ℝ`. -/
theorem exists_isAdmissiblePRS :
    ∃ (P_U : Measure ℝ) (S : PredictiveRandomSet ℝ ℝ),
      IsProbabilityMeasure P_U ∧ IsAdmissiblePRS P_U P_U S :=
  ⟨Measure.dirac 0, sublevelPRS id, inferInstance, isAdmissiblePRS_sublevelPRS _ measurable_id⟩

/-- There exists a probability measure on `Fin 2` and a predictive random set that is not
admissible. -/
theorem exists_not_isAdmissiblePRS :
    ∃ (P_U : Measure (Fin 2)) (S : PredictiveRandomSet (Fin 2) (Fin 2)),
      IsProbabilityMeasure P_U ∧ ¬ IsAdmissiblePRS P_U P_U S :=
  ⟨Measure.dirac 0, ⟨fun _ ↦ ∅, ∅⟩, inferInstance, fun h ↦ h.empty_mem_support⟩

/-- Molchanov hit-measurability for the canonical sublevel random set: for measurable
$h : \mathrm{Aux} \to \mathbb{R}$, the hitting event
$\{u \mid (\mathcal{S}_h(u) \cap K).\mathrm{Nonempty}\}$ is measurable for every subset
$K \subseteq \mathrm{Aux}$. -/
theorem measurableSet_nonempty_sublevelPRS_inter {Aux : Type*} [MeasurableSpace Aux]
    {h : Aux → ℝ} (hh : Measurable h) (K : Set Aux) :
    MeasurableSet {u : Aux | ((sublevelPRS h).carrier u ∩ K).Nonempty} := by
  have heq : {u : Aux | ((sublevelPRS h).carrier u ∩ K).Nonempty} =
      {u : Aux | (sublevelPRS h).carrier u ⊆ Kᶜ}ᶜ := by
    ext u
    simp only [mem_ofPred_eq, mem_compl_iff, subset_compl_iff_disjoint_right,
      not_disjoint_iff_nonempty_inter]
  rw [heq]
  have hL : IsLowerSet {t : ℝ | sublevelSet h t ⊆ Kᶜ} :=
    fun _ _ hle ht ↦ (sublevelSet_mono h hle).trans ht
  exact (hh (measurableSet_isLowerSet_real hL)).compl

/-- Closed-form belief evaluation for `sublevelPRS h` when $c$ is attained outside $U_A(x)$ and
$\{u \mid h(u) < c\} \subseteq U_A(x)$. -/
theorem belief_sublevelPRS_eq_measureReal_lt_of_not_mem {Aux Sample Param : Type*}
    [MeasurableSpace Aux] (P_U : Measure Aux) (Θ : Sample → Aux → Set Param) {h : Aux → ℝ}
    {A : Set Param} {x : Sample} {c : ℝ} (h_lt : {u : Aux | h u < c} ⊆ aEvent Θ A x)
    (h_not : ∃ u₀, h u₀ = c ∧ u₀ ∉ aEvent Θ A x) :
    belief P_U Θ (sublevelPRS h) A x = P_U.real {u : Aux | h u < c} := by
  rw [belief_apply]; congr 1; ext u; simp only [mem_ofPred_eq, sublevelPRS_carrier]
  refine ⟨fun hu ↦ lt_of_not_ge fun hcu ↦ ?_,
    fun huc u' hu' ↦ h_lt (mem_ofPred_eq.mpr (lt_of_le_of_lt (mem_sublevelSet_iff.mp hu') huc))⟩
  obtain ⟨u₀, hu₀c, hu₀A⟩ := h_not
  exact hu₀A (hu (mem_sublevelSet_iff.mpr (hu₀c.trans_le hcu)))

private lemma measureReal_sublevel_le_eq_lt {Aux : Type*} [MeasurableSpace Aux]
    (P_U : Measure Aux) [IsFiniteMeasure P_U] {h : Aux → ℝ} {c : ℝ}
    (hatom : P_U {u : Aux | h u = c} = 0) :
    P_U.real {u : Aux | h u ≤ c} = P_U.real {u : Aux | h u < c} := by
  have hunion : {u : Aux | h u ≤ c} = {u : Aux | h u = c} ∪ {u : Aux | h u < c} := by
    ext u; simp [le_iff_eq_or_lt]
  have hreal0 : P_U.real {u : Aux | h u = c} = 0 := by simp [measureReal_def, hatom]
  refine le_antisymm ?_
    (measureReal_mono fun _ hu ↦ le_of_lt (mem_ofPred_eq.mp hu))
  rw [hunion]; exact (measureReal_union_le _ _).trans (by rw [hreal0, zero_add])

/-- Closed-form belief evaluation for `sublevelPRS h` at an atom-free threshold
$P_U(\{u \mid h(u) = c\}) = 0$: whenever
$\{u \mid h(u) < c\} \subseteq U_A(x) \subseteq \{u \mid h(u) \le c\}$,
$\mathrm{bel}_x(A; \mathcal{S}_h) = P_U(h < c)$. -/
theorem belief_sublevelPRS_eq_measureReal_lt {Aux Sample Param : Type*} [MeasurableSpace Aux]
    (P_U : Measure Aux) [IsFiniteMeasure P_U] (Θ : Sample → Aux → Set Param) {h : Aux → ℝ}
    {A : Set Param} {x : Sample} {c : ℝ} (h_lt : {u : Aux | h u < c} ⊆ aEvent Θ A x)
    (h_le : aEvent Θ A x ⊆ {u : Aux | h u ≤ c}) (hatom : P_U {u : Aux | h u = c} = 0) :
    belief P_U Θ (sublevelPRS h) A x = P_U.real {u : Aux | h u < c} := by
  have h1 : {u : Aux | h u < c} ⊆ {u : Aux | (sublevelPRS h).carrier u ⊆ aEvent Θ A x} :=
    fun u huc u' hu' ↦
      h_lt (mem_ofPred_eq.mpr (lt_of_le_of_lt (mem_sublevelSet_iff.mp hu') (mem_ofPred_eq.mp huc)))
  have h2 : {u : Aux | (sublevelPRS h).carrier u ⊆ aEvent Θ A x} ⊆ {u : Aux | h u ≤ c} :=
    fun u hu ↦ h_le (hu (mem_sublevelSet_iff.mpr le_rfl))
  rw [belief_apply]
  exact le_antisymm
    ((measureReal_mono h2).trans (measureReal_sublevel_le_eq_lt P_U hatom).le)
    (measureReal_mono h1)

/-- Closed-form closed-sublevel belief evaluation for `sublevelPRS h` at an atom-free threshold
$P_U(\{u \mid h(u) = c\}) = 0$. -/
theorem belief_sublevelPRS_eq_measureReal_le {Aux Sample Param : Type*} [MeasurableSpace Aux]
    (P_U : Measure Aux) [IsFiniteMeasure P_U] (Θ : Sample → Aux → Set Param) {h : Aux → ℝ}
    {A : Set Param} {x : Sample} {c : ℝ} (h_lt : {u : Aux | h u < c} ⊆ aEvent Θ A x)
    (h_le : aEvent Θ A x ⊆ {u : Aux | h u ≤ c}) (hatom : P_U {u : Aux | h u = c} = 0) :
    belief P_U Θ (sublevelPRS h) A x = P_U.real {u : Aux | h u ≤ c} := by
  rw [belief_sublevelPRS_eq_measureReal_lt P_U Θ h_lt h_le hatom,
    measureReal_sublevel_le_eq_lt P_U hatom]

end BeliefAdmissibilityAndSublevel

end ProbabilityTheory
