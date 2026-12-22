module

public import PaperLib.ModelTheory.Saturation.Defs
public import PaperLib.ModelTheory.Saturation.InternalSet

import PaperLib.ModelTheory.Saturation.Basic
import PaperLib.ModelTheory.Saturation.UltrapowerEquivalence
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Internal Saturation, Directed Ultrafilters, and First-Order Ultrapower Saturation Bridges

Building on `Ultrafilter.InternalSet`, `Ultrafilter.InternalMem`, and `Ultrafilter.HyperfiniteSet`,
this module formalizes internal intersection and saturation properties of ultraproduct nonstandard
extensions in `Ultrafilter` and bridges them to standard-family ultrapower saturation and
model-theoretic $\lambda$-saturation of first-order ultrapowers:

- The internal finite intersection property (`Ultrafilter.HasInternalFIP`), directed saturation
  (`Ultrafilter.IsDirectedSaturated`), cardinal $\kappa$-saturation
  (`Ultrafilter.IsKappaSaturated`), and internal filter bases (`Ultrafilter.IsInternalFilterBase`).
- Directed saturation for finite index types, $\aleph_0$-saturation of every ultraproduct, the
  equivalence between $\kappa$-saturation and realization of internal filter bases of cardinality
  $< \kappa$, countable ($\aleph_1$) saturation over cofinite ultrafilters on $\mathbb{N}$, and
  principal-ultrafilter counterexamples.
- Hyperfinite interpolants sandwiching standard subsets $S \subseteq \gamma$ inside
  `Ultrafilter.HyperfiniteSet`, stage-dependent saturation over directed ultrafilters on
  $\mathrm{Finset}\,\gamma$, and the canonical diagonal hyperfinite sets
  `Ultrafilter.diagonalHyperfiniteSet` and `Ultrafilter.diagonalHyperfiniteSubset`.
- Bridges from `Ultrafilter.IsDirectedSaturated` and `Ultrafilter.IsKappaSaturated` to
  `Ultrafilter.IsSaturatedUltrapower` and to `FirstOrder.Language.IsLambdaSaturated` on
  `FirstOrder.Language.Ultrapower` (yielding $\aleph_1$- and $\aleph_0$-saturation of countable
  ultrapowers over cofinite ultrafilters on $\mathbb{N}$ when the language has countably many
  symbols).

## Main declarations

- `Ultrafilter.HasInternalFIP`, `Ultrafilter.IsDirectedSaturated`, `Ultrafilter.IsKappaSaturated`,
  `Ultrafilter.IsInternalFilterBase`: internal finite intersection property, directed saturation,
  $\kappa$-saturation, and internal filter bases.
- `Ultrafilter.isKappaSaturated_aleph0`,
  `Ultrafilter.isKappaSaturated_iff_forall_isInternalFilterBase`,
  `Ultrafilter.isDirectedSaturated_nat_of_le_cofinite`,
  `Ultrafilter.isKappaSaturated_aleph_one_of_le_cofinite`: $\aleph_0$-saturation, filter-base
  characterization, and countable saturation over `Filter.cofinite`.
- `Ultrafilter.HyperfiniteSet.exists_subset_of_isDirectedSaturated`,
  `Ultrafilter.exists_common_internalMem_of_stage_nonempty`,
  `Ultrafilter.diagonalHyperfiniteSet`, `Ultrafilter.diagonalHyperfiniteSubset`: hyperfinite
  interpolants from directed saturation and diagonal hyperfinite sets over directed ultrafilters.
- `Ultrafilter.isSaturatedUltrapower_of_forall_isDirectedSaturated`,
  `Ultrafilter.IsKappaSaturated.isSaturatedUltrapower`,
  `Ultrafilter.realize_formula_ultrapower_iff`,
  `Ultrafilter.isLambdaSaturated_ultrapower_of_isKappaSaturated`,
  `Ultrafilter.isLambdaSaturated_ultrapower_aleph_one_of_le_cofinite`,
  `Ultrafilter.isLambdaSaturated_ultrapower_aleph0_of_le_cofinite`: bridges to standard-family
  ultrapower saturation and model-theoretic $\lambda$-saturation of ultrapowers.
-/

@[expose] public section

section Saturation

namespace Ultrafilter

open Filter Cardinal

universe u v w

variable {I : Type u} (U : Ultrafilter I)

/-- A family of internal sets $(A_c)_{c \in \gamma}$ in `Ultrafilter.InternalSet` has the internal
finite intersection property if every finite subcollection has a common internal element. -/
def HasInternalFIP {γ : Type w} {α : Type v} (A : γ → InternalSet U α) : Prop :=
  ∀ F : Finset γ, ∃ x : Germ U.toFilter α, ∀ c ∈ F, InternalMem U x (A c)

/-- Definitional equality for `Ultrafilter.HasInternalFIP`. -/
lemma hasInternalFIP_def {γ : Type w} {α : Type v} (A : γ → InternalSet U α) :
    HasInternalFIP U A =
      (∀ F : Finset γ, ∃ x : Germ U.toFilter α, ∀ c ∈ F, InternalMem U x (A c)) := rfl

/-- The ultraproduct over $\mathcal{U}$ is directed-saturated for $(\gamma, \alpha)$ if every
$\gamma$-indexed family of internal subsets of $\alpha^I / \mathcal{U}$ with the internal finite
intersection property has a common internal element. -/
def IsDirectedSaturated (γ : Type w) (α : Type v) : Prop :=
  ∀ A : γ → InternalSet U α, HasInternalFIP U A →
    ∃ x : Germ U.toFilter α, ∀ c : γ, InternalMem U x (A c)

/-- Definitional equality for `Ultrafilter.IsDirectedSaturated`. -/
lemma isDirectedSaturated_def (γ : Type w) (α : Type v) :
    IsDirectedSaturated U γ α =
      (∀ A : γ → InternalSet U α, HasInternalFIP U A →
        ∃ x : Germ U.toFilter α, ∀ c : γ, InternalMem U x (A c)) := rfl

/- `κ : Cardinal.{w}` constrains the index universe `δ : Type w` via `#δ < κ`. -/
/-- The ultraproduct over $\mathcal{U}$ is $\kappa$-saturated on $\alpha$ if it is
directed-saturated for $(\delta, \alpha)$ for every index type $\delta$ with $\#\delta < \kappa$. -/
def IsKappaSaturated (κ : Cardinal.{w}) (α : Type v) : Prop :=
  ∀ (δ : Type w), #δ < κ → IsDirectedSaturated U δ α

/-- Definitional equality for `Ultrafilter.IsKappaSaturated`. -/
lemma isKappaSaturated_def (κ : Cardinal.{w}) (α : Type v) :
    IsKappaSaturated U κ α = (∀ (δ : Type w), #δ < κ → IsDirectedSaturated U δ α) := rfl

/-- A collection $\mathcal{F}$ of internal sets in `Ultrafilter.InternalSet` is an internal filter
base if $\mathcal{F}$ is nonempty, every $A \in \mathcal{F}$ is internally nonempty, and any two
members of $\mathcal{F}$ bound some member of $\mathcal{F}$ from above. -/
def IsInternalFilterBase {α : Type v} (F : Set (InternalSet U α)) : Prop :=
  F.Nonempty ∧
    (∀ A ∈ F, ∃ x : Germ U.toFilter α, InternalMem U x A) ∧
    ∀ A ∈ F, ∀ B ∈ F, ∃ C ∈ F, C ≤ A ⊓ B

/-- Definitional equality for `Ultrafilter.IsInternalFilterBase`. -/
lemma isInternalFilterBase_def {α : Type v} (F : Set (InternalSet U α)) :
    IsInternalFilterBase U F =
      (F.Nonempty ∧
        (∀ A ∈ F, ∃ x : Germ U.toFilter α, InternalMem U x A) ∧
        ∀ A ∈ F, ∀ B ∈ F, ∃ C ∈ F, C ≤ A ⊓ B) := rfl

variable {U}

/-- Unfolding characterization of `Ultrafilter.HasInternalFIP`. -/
@[grind =] theorem hasInternalFIP_iff {γ : Type w} {α : Type v} {A : γ → InternalSet U α} :
    HasInternalFIP U A ↔
      ∀ F : Finset γ, ∃ x : Germ U.toFilter α, ∀ c ∈ F, InternalMem U x (A c) := Iff.rfl

/-- Unfolding characterization of `Ultrafilter.IsDirectedSaturated`. -/
@[grind =] theorem isDirectedSaturated_iff {γ : Type w} {α : Type v} :
    IsDirectedSaturated U γ α ↔ ∀ A : γ → InternalSet U α, HasInternalFIP U A →
      ∃ x : Germ U.toFilter α, ∀ c : γ, InternalMem U x (A c) := Iff.rfl

/-- Unfolding characterization of `Ultrafilter.IsKappaSaturated`. -/
@[grind =] theorem isKappaSaturated_iff {κ : Cardinal.{w}} {α : Type v} :
    IsKappaSaturated U κ α ↔ ∀ (δ : Type w), #δ < κ → IsDirectedSaturated U δ α := Iff.rfl

/-- Unfolding characterization of `Ultrafilter.IsInternalFilterBase`. -/
@[grind =] theorem isInternalFilterBase_iff {α : Type v} {F : Set (InternalSet U α)} :
    IsInternalFilterBase U F ↔
      F.Nonempty ∧ (∀ A ∈ F, ∃ x : Germ U.toFilter α, InternalMem U x A) ∧
        ∀ A ∈ F, ∀ B ∈ F, ∃ C ∈ F, C ≤ A ⊓ B := Iff.rfl

/-- Directed saturation pulls back along any surjective reindexing map $e : \gamma_1 \to
\gamma_2$. -/
theorem IsDirectedSaturated.of_surjective {γ₁ : Type*} {γ₂ : Type w} {α : Type v}
    (h : IsDirectedSaturated U γ₁ α) {e : γ₁ → γ₂} (he : Function.Surjective e) :
    IsDirectedSaturated U γ₂ α := by
  classical
  intro A hA
  have hAe : HasInternalFIP U (A ∘ e) := fun F ↦ by
    obtain ⟨x, hx⟩ := hA (F.image e)
    exact ⟨x, fun i hi ↦ hx (e i) (Finset.mem_image_of_mem e hi)⟩
  obtain ⟨x, hx⟩ := h (A ∘ e) hAe
  refine ⟨x, fun c ↦ ?_⟩
  obtain ⟨i, rfl⟩ := he c
  exact hx i

/-- Every internal filter base has the internal finite intersection property when indexed by its
carrier subtype. -/
theorem IsInternalFilterBase.hasInternalFIP {α : Type v} {F : Set (InternalSet U α)}
    (hF : IsInternalFilterBase U F) :
    HasInternalFIP U (fun A : F ↦ A.val) := by
  classical
  intro s
  have hex : ∃ C ∈ F, ∀ A ∈ s, C ≤ A.val := by
    induction s using Finset.induction_on with
    | empty =>
      rcases hF.1 with ⟨C, hCF⟩
      exact ⟨C, hCF, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    | insert a s _ ih =>
      rcases ih with ⟨C₁, hC₁F, hC₁s⟩
      rcases hF.2.2 a.val a.property C₁ hC₁F with ⟨C, hCF, hC_le⟩
      refine ⟨C, hCF, fun B hB ↦ ?_⟩
      rcases Finset.mem_insert.mp hB with rfl | hBs
      · exact hC_le.trans inf_le_left
      · exact hC_le.trans (inf_le_right.trans (hC₁s B hBs))
  rcases hex with ⟨C, hCF, hCs⟩
  rcases hF.2.1 C hCF with ⟨x, hxC⟩
  exact ⟨x, fun A hA ↦ le_iff_forall_internalMem.mp (hCs A hA) x hxC⟩

variable (U) in
/-- Every ultraproduct is directed-saturated for finite index types. -/
theorem isDirectedSaturated_of_finite (γ : Type w) [Finite γ] (α : Type v) :
    IsDirectedSaturated U γ α := by
  cases nonempty_fintype γ
  intro A hA
  rcases hA Finset.univ with ⟨x, hx⟩
  exact ⟨x, fun c ↦ hx c (Finset.mem_univ c)⟩

variable (U) in
/-- Every ultraproduct is $\aleph_0$-saturated on any carrier $\alpha$. -/
theorem isKappaSaturated_aleph0 (α : Type v) :
    IsKappaSaturated U ℵ₀ α := by
  intro δ hδ
  have : Finite δ := mk_lt_aleph0_iff.mp hδ
  exact isDirectedSaturated_of_finite U δ α

/- `InternalSet U α` lives in `Type (max u v)`, so `#F` for `F : Set (InternalSet U α)` has type
`Cardinal.{max u v}`. -/
/-- An ultraproduct over $\mathcal{U}$ is $\kappa$-saturated on $\alpha$ if and only if every
internal filter base $\mathcal{F} \subseteq \mathcal{I}_{\mathcal{U}}(\alpha)$ with
$\#\mathcal{F} < \kappa$ has a common internal element. -/
theorem isKappaSaturated_iff_forall_isInternalFilterBase
    {κ : Cardinal.{max u v}} {α : Type v} :
    IsKappaSaturated U κ α ↔
      ∀ F : Set (InternalSet U α), #F < κ → IsInternalFilterBase U F →
        ∃ x : Germ U.toFilter α, ∀ A ∈ F, InternalMem U x A := by
  refine ⟨fun hsat F hcard hbase ↦ ?_, fun hbase_sat δ hδ A hA ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hsat F hcard (fun A : F ↦ A.val) hbase.hasInternalFIP
    exact ⟨x, fun A hAF ↦ hx ⟨A, hAF⟩⟩
  · by_cases hfin : Finite δ
    · exact isDirectedSaturated_of_finite U δ α A hA
    · classical
      have : Infinite δ := not_finite_iff_infinite.mp hfin
      let B : Finset δ → InternalSet U α := fun G ↦ G.inf A
      have hB_mem : ∀ (G : Finset δ) (x : Germ U.toFilter α),
          (∀ c ∈ G, InternalMem U x (A c)) → InternalMem U x (G.inf A) := by
        intro G x hx
        induction G using Finset.induction_on with
        | empty => exact internalMem_top x
        | insert c G _ ih =>
          rw [Finset.inf_insert, internalMem_inf_iff]
          exact ⟨hx c (Finset.mem_insert_self c G),
            ih fun d hd ↦ hx d (Finset.mem_insert_of_mem hd)⟩
      have hbase : IsInternalFilterBase U (Set.range B) := by
        refine ⟨⟨B ∅, ∅, rfl⟩, ?_, ?_⟩
        · rintro _ ⟨G, rfl⟩
          obtain ⟨x, hx⟩ := hA G
          exact ⟨x, hB_mem G x hx⟩
        · rintro _ ⟨G₁, rfl⟩ _ ⟨G₂, rfl⟩
          exact ⟨B (G₁ ∪ G₂), ⟨G₁ ∪ G₂, rfl⟩, le_of_eq (Finset.inf_union (f := A))⟩
      have hcard : #(Set.range B) < κ :=
        (mk_range_le.trans_eq (mk_finset_of_infinite δ)).trans_lt hδ
      obtain ⟨x, hx⟩ := hbase_sat (Set.range B) hcard hbase
      refine ⟨x, fun c ↦ ?_⟩
      have hxc : InternalMem U x (({c} : Finset δ).inf A) := hx (B {c}) ⟨{c}, rfl⟩
      rwa [Finset.inf_singleton] at hxc

/-- If $\mathcal{U}$ is directed-saturated for $(\gamma, \mathrm{Finset}\,\gamma)$, then every
standard subset $S \subseteq \gamma$ admits a hyperfinite subset $\tilde{S}$ containing all
standard elements of $S$ internally and internally bounded by ^*S$. -/
theorem HyperfiniteSet.exists_subset_of_isDirectedSaturated {γ : Type v}
    (hsat : IsDirectedSaturated U γ (Finset γ)) (S : Set γ) :
    ∃ (S_tilde : HyperfiniteSet U γ)
      (_ : ∀ c ∈ S, InternalMem U (c : Germ U.toFilter γ) S_tilde.toInternalSet),
      S_tilde.toInternalSet ≤ S := by
  classical
  let E : γ → Set (Finset γ) := fun c ↦ {F : Finset γ | (F : Set γ) ⊆ S ∧ (c ∈ S → c ∈ F)}
  let B : γ → InternalSet U (Finset γ) := fun c ↦ (E c : InternalSet U (Finset γ))
  have hB : HasInternalFIP U B := by
    intro F₀
    let F₁ : Finset γ := F₀.filter (· ∈ S)
    refine ⟨(F₁ : Germ U.toFilter (Finset γ)), fun c hc ↦ const_internalMem_const_iff.mpr ?_⟩
    exact ⟨fun _ hx ↦ (Finset.mem_filter.mp hx).2, fun hcS ↦ Finset.mem_filter.mpr ⟨hc, hcS⟩⟩
  obtain ⟨S₀, hS₀⟩ := hsat B hB
  refine Germ.inductionOn S₀ (fun s hs ↦ ?_) hS₀
  let s' : I → Finset γ := fun i ↦ (s i).filter (· ∈ S)
  refine ⟨Germ.ofFun s', fun c hcS ↦ ?_, ?_⟩
  · rw [HyperfiniteSet.toInternalSet_coe]
    have hcs : ∀ᶠ i in U.toFilter, s i ∈ E c := internalMem_coe.mp (hs c)
    exact internalMem_coe.mpr (hcs.mono fun _ hi ↦ Finset.mem_filter.mpr ⟨hi.2 hcS, hcS⟩)
  · rw [HyperfiniteSet.toInternalSet_coe, le_iff_forall_internalMem]
    intro x hx
    revert hx
    refine Germ.inductionOn x fun f hf ↦ ?_
    exact internalMem_coe.mpr ((internalMem_coe.mp hf).mono fun _ hi ↦ (Finset.mem_filter.mp hi).2)

end Ultrafilter

end Saturation

section DirectedHyperfiniteSandwich

namespace Ultrafilter

open Filter

universe u v

/-- For any type $\gamma$, there exists an ultrafilter on $\mathrm{Finset}\,\gamma$ extending the
cofinal filter `Filter.atTop`. -/
theorem exists_ultrafilter_finset_le_atTop (γ : Type u) :
    ∃ U : Ultrafilter (Finset γ), U.toFilter ≤ Filter.atTop :=
  ⟨directedUltrafilter γ, directedUltrafilter_le_atTop γ⟩

/-- Over any ultrafilter $\mathcal{U}$ on $\mathrm{Finset}\,\gamma$ extending `Filter.atTop`, any
stage-dependent family $A_c(F) \subseteq \alpha$ with $\bigcap_{c \in F} A_c(F) \neq \emptyset$ at
every finite stage $F$ has a common internal element in $[F \mapsto A_c(F)]_{\mathcal{U}}$. -/
theorem exists_common_internalMem_of_stage_nonempty {γ : Type u} {α : Type v}
    {U : Ultrafilter (Finset γ)} (hU : U.toFilter ≤ Filter.atTop)
    (A : γ → Finset γ → Set α) (hstage : ∀ F : Finset γ, (⋂ c ∈ F, A c F).Nonempty) :
    ∃ x : Germ U.toFilter α, ∀ c : γ, InternalMem U x (Germ.ofFun (A c)) := by
  choose f hf using hstage
  refine ⟨Germ.ofFun f, fun c ↦ ?_⟩
  rw [internalMem_coe]
  exact ((eventually_atTop.mpr ⟨{c}, fun _ ↦ Finset.singleton_subset_iff.mp⟩).filter_mono hU).mono
    fun F hcF ↦ Set.mem_iInter₂.mp (hf F) c hcF

/-- Over any ultrafilter $\mathcal{U}$ on $\mathrm{Finset}\,\gamma$ extending `Filter.atTop`,
every $\gamma$-indexed family of standard subsets $(A_c)_{c \in \gamma}$ of $\alpha$ with the
finite intersection property has a common internal member in $({}^*A_c)_{c \in \gamma}$. -/
theorem exists_common_internalMem_const {γ : Type u} {α : Type v}
    {U : Ultrafilter (Finset γ)} (hU : U.toFilter ≤ Filter.atTop)
    (A : γ → Set α) (hA : ∀ F : Finset γ, (⋂ c ∈ F, A c).Nonempty) :
    ∃ x : Germ U.toFilter α, ∀ c : γ, InternalMem U x (A c : InternalSet U α) :=
  exists_common_internalMem_of_stage_nonempty hU (fun c _ ↦ A c) hA

/-- For any ultrafilter $\mathcal{U}$ on $\mathrm{Finset}\,\gamma$, the canonical diagonal
hyperfinite set $[F \mapsto F]_{\mathcal{U}}$ on $\gamma$. -/
def diagonalHyperfiniteSet {γ : Type u} (U : Ultrafilter (Finset γ)) : HyperfiniteSet U γ :=
  Germ.ofFun id

/-- Definitional unfolding of `Ultrafilter.diagonalHyperfiniteSet`. -/
theorem diagonalHyperfiniteSet_def {γ : Type u} (U : Ultrafilter (Finset γ)) :
    diagonalHyperfiniteSet U = (Germ.ofFun id : HyperfiniteSet U γ) := rfl

/-- The underlying internal set of `Ultrafilter.diagonalHyperfiniteSet` is represented stagewise by
$F \mapsto (F : \mathrm{Set}\,\gamma)$. -/
@[simp, grind =] theorem toInternalSet_diagonalHyperfiniteSet {γ : Type u}
    (U : Ultrafilter (Finset γ)) :
    (diagonalHyperfiniteSet U).toInternalSet = Germ.ofFun (fun F : Finset γ ↦ (F : Set γ)) := by
  rw [diagonalHyperfiniteSet_def, HyperfiniteSet.toInternalSet_coe]
  rfl

/-- The internal cardinality of `Ultrafilter.diagonalHyperfiniteSet` is represented stagewise by
`Finset.card`. -/
@[simp, grind =] theorem card_diagonalHyperfiniteSet {γ : Type u} (U : Ultrafilter (Finset γ)) :
    (diagonalHyperfiniteSet U).card = Germ.ofFun Finset.card := by
  rw [diagonalHyperfiniteSet_def, HyperfiniteSet.card_coe]
  rfl

/-- Over any ultrafilter $\mathcal{U}$ on $\mathrm{Finset}\,\gamma$ extending `Filter.atTop`,
every constant standard element ^*c$ belongs internally to
`Ultrafilter.diagonalHyperfiniteSet`. -/
theorem internalMem_const_diagonalHyperfiniteSet {γ : Type u} {U : Ultrafilter (Finset γ)}
    (hU : U.toFilter ≤ Filter.atTop) (c : γ) :
    InternalMem U (c : Germ U.toFilter γ)
      (diagonalHyperfiniteSet U).toInternalSet := by
  rw [toInternalSet_diagonalHyperfiniteSet]
  exact internalMem_coe.mpr
    (((eventually_atTop.mpr ⟨{c}, fun _ ↦ Finset.singleton_subset_iff.mp⟩).filter_mono hU).mono
      fun _ hcF ↦ Finset.mem_coe.mpr hcF)

/-- Over any ultrafilter $\mathcal{U}$ on $\mathrm{Finset}\,\gamma$ extending `Filter.atTop`, the
standard copy of $\gamma$ is externally contained in `Ultrafilter.diagonalHyperfiniteSet`. -/
theorem range_const_subset_diagonalHyperfiniteSet {γ : Type u} {U : Ultrafilter (Finset γ)}
    (hU : U.toFilter ≤ Filter.atTop) :
    Set.range (fun c : γ ↦ (c : Germ U.toFilter γ)) ⊆
      InternalSet.toSet U (diagonalHyperfiniteSet U).toInternalSet := by
  rintro _ ⟨c, rfl⟩
  exact InternalSet.mem_toSet_iff.mpr (internalMem_const_diagonalHyperfiniteSet hU c)

/-- For any standard subset $S \subseteq \gamma$ and ultrafilter $\mathcal{U}$ on
$\mathrm{Finset}\,\gamma$, the filtered diagonal hyperfinite subset
$[F \mapsto F \cap S]_{\mathcal{U}}$. -/
noncomputable def diagonalHyperfiniteSubset {γ : Type u} (U : Ultrafilter (Finset γ))
    (S : Set γ) : HyperfiniteSet U γ :=
  Germ.ofFun fun F ↦ @Finset.filter γ (· ∈ S) (Classical.decPred (· ∈ S)) F

/-- Definitional unfolding of `Ultrafilter.diagonalHyperfiniteSubset`. -/
theorem diagonalHyperfiniteSubset_def {γ : Type u} (U : Ultrafilter (Finset γ)) (S : Set γ) :
    diagonalHyperfiniteSubset U S =
      Germ.ofFun (fun F ↦ @Finset.filter γ (· ∈ S) (Classical.decPred (· ∈ S)) F) := rfl

/-- The underlying internal set of `Ultrafilter.diagonalHyperfiniteSubset` is represented stagewise
by $F \mapsto (F : \mathrm{Set}\,\gamma) \cap S$. -/
@[simp, grind =] theorem toInternalSet_diagonalHyperfiniteSubset {γ : Type u}
    (U : Ultrafilter (Finset γ)) (S : Set γ) :
    (diagonalHyperfiniteSubset U S).toInternalSet =
      Germ.ofFun (fun F : Finset γ ↦ (F : Set γ) ∩ S) := by
  rw [diagonalHyperfiniteSubset_def, HyperfiniteSet.toInternalSet_coe]
  refine Germ.coe_eq.mpr (Eventually.of_forall fun F ↦ ?_)
  ext x
  simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_inter_iff]

/-- Over any ultrafilter $\mathcal{U}$ on $\mathrm{Finset}\,\gamma$ extending `Filter.atTop`,
every element $c \in S$ belongs internally as ^*c$ to
`Ultrafilter.diagonalHyperfiniteSubset`. -/
theorem internalMem_const_diagonalHyperfiniteSubset {γ : Type u} {U : Ultrafilter (Finset γ)}
    (hU : U.toFilter ≤ Filter.atTop) {S : Set γ} {c : γ} (hc : c ∈ S) :
    InternalMem U (c : Germ U.toFilter γ)
      (diagonalHyperfiniteSubset U S).toInternalSet := by
  rw [toInternalSet_diagonalHyperfiniteSubset]
  exact internalMem_coe.mpr
    (((eventually_atTop.mpr ⟨{c}, fun _ ↦ Finset.singleton_subset_iff.mp⟩).filter_mono hU).mono
      fun _ hcF ↦ ⟨Finset.mem_coe.mpr hcF, hc⟩)

/-- Over any ultrafilter $\mathcal{U}$ on $\mathrm{Finset}\,\gamma$ extending `Filter.atTop`, the
diagonal image of $S \subseteq \gamma$ is contained in the external view of
`Ultrafilter.diagonalHyperfiniteSubset`. -/
theorem image_const_subset_diagonalHyperfiniteSubset {γ : Type u} {U : Ultrafilter (Finset γ)}
    (hU : U.toFilter ≤ Filter.atTop) (S : Set γ) :
    (fun c : γ ↦ (c : Germ U.toFilter γ)) '' S ⊆
      InternalSet.toSet U (diagonalHyperfiniteSubset U S).toInternalSet := by
  rintro _ ⟨c, hc, rfl⟩
  exact InternalSet.mem_toSet_iff.mpr (internalMem_const_diagonalHyperfiniteSubset hU hc)

/-- Over any ultrafilter $\mathcal{U}$ on $\mathrm{Finset}\,\gamma$ and any standard subset
$S \subseteq \gamma$, `Ultrafilter.diagonalHyperfiniteSubset` is internally bounded above by the
constant internal extension ^*S$. -/
theorem diagonalHyperfiniteSubset_le_const {γ : Type u} (U : Ultrafilter (Finset γ)) (S : Set γ) :
    (diagonalHyperfiniteSubset U S).toInternalSet ≤ S := by
  rw [toInternalSet_diagonalHyperfiniteSubset, le_iff_forall_internalMem]
  intro x hx
  revert hx
  refine Germ.inductionOn x fun f hf ↦ ?_
  exact internalMem_coe.mpr ((internalMem_coe.mp hf).mono fun _ hi ↦ hi.2)

end Ultrafilter

end DirectedHyperfiniteSandwich

section CountableSaturation

namespace Ultrafilter

open Filter Cardinal

universe u v w

/-- Along any ultrafilter $\mathcal{U}$, finitely many eventual membership conditions for
$n < m$ combine into a single eventual bounded quantifier. -/
theorem eventually_forall_lt_mem_of_forall_mem {I : Type u} (U : Ultrafilter I) {α : Type v}
    (S : ℕ → I → Set α) (g : I → α) (m : ℕ)
    (hg : ∀ n < m, ∀ᶠ i in U.toFilter, g i ∈ S n i) :
    ∀ᶠ i in U.toFilter, ∀ n < m, g i ∈ S n i := by
  induction m with
  | zero => exact Eventually.of_forall fun _ _ hn ↦ (Nat.not_lt_zero _ hn).elim
  | succ m ih =>
    refine ((ih fun n hn ↦ hg n (Nat.lt_succ_of_lt hn)).and (hg m (Nat.lt_succ_self m))).mono
      fun i ⟨hlt, hm⟩ n hn ↦ ?_
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hnm | rfl
    · exact hlt n hnm
    · exact hm

/-- Over any ultrafilter on $\mathbb{N}$ extending `Filter.cofinite`, the ultraproduct is
directed-saturated for $(\mathbb{N}, \alpha)$ for any carrier $\alpha$. -/
theorem isDirectedSaturated_nat_of_le_cofinite {U : Ultrafilter ℕ}
    (hU : U.toFilter ≤ Filter.cofinite) (α : Type v) :
    IsDirectedSaturated U ℕ α := by
  classical
  intro A hA
  obtain ⟨x₀, -⟩ := hA ∅
  obtain ⟨f₀⟩ : Nonempty (ℕ → α) := Germ.inductionOn x₀ fun f ↦ ⟨f⟩
  let S : ℕ → ℕ → Set α := fun n ↦ Quotient.out (A n)
  have hS_eq : ∀ n, (Germ.ofFun (S n) : InternalSet U α) = A n := fun n ↦ Quotient.out_eq (A n)
  let P : ℕ → ℕ → Prop := fun k i ↦ ∃ a : α, ∀ n ≤ k, a ∈ S n i
  let K : ℕ → Finset ℕ := fun i ↦ (Finset.range (i + 1)).filter fun k ↦ P k i
  have hU' : U.toFilter ≤ atTop := Nat.cofinite_eq_atTop ▸ hU
  have hK_mem : ∀ k : ℕ, ∀ᶠ i in U.toFilter, k ∈ K i := by
    intro k
    obtain ⟨xk, hxk⟩ := hA (Finset.range (k + 1))
    obtain ⟨g, rfl⟩ : ∃ g : ℕ → α, (Germ.ofFun g : Germ U.toFilter α) = xk :=
      Germ.inductionOn xk fun g ↦ ⟨g, rfl⟩
    have hgS : ∀ᶠ i in U.toFilter, ∀ n < k + 1, g i ∈ S n i :=
      eventually_forall_lt_mem_of_forall_mem U S g (k + 1) fun n hn ↦ by
        have hmem := hxk n (Finset.mem_range.mpr hn)
        rw [← hS_eq n] at hmem
        exact internalMem_coe.mp hmem
    have hki : ∀ᶠ i in U.toFilter, k ≤ i :=
      Eventually.filter_mono hU' (eventually_atTop.mpr ⟨k, fun _ h ↦ h⟩)
    refine (hki.and hgS).mono fun i ⟨hle, hgi⟩ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), g i, fun n hn ↦ hgi n (Nat.lt_succ_of_le hn)⟩
  have hch : ∀ i : ℕ, ∃ a : α, ∀ hne : (K i).Nonempty, ∀ n ≤ (K i).max' hne, a ∈ S n i := by
    intro i
    by_cases hne : (K i).Nonempty
    · obtain ⟨a, ha⟩ := (Finset.mem_filter.mp (Finset.max'_mem (K i) hne)).2
      exact ⟨a, fun _ ↦ ha⟩
    · exact ⟨f₀ i, fun h' ↦ (hne h').elim⟩
  choose f hf using hch
  refine ⟨Germ.ofFun f, fun m ↦ ?_⟩
  rw [← hS_eq m, internalMem_coe]
  refine (hK_mem m).mono fun i hmi ↦ ?_
  have hne : (K i).Nonempty := ⟨m, hmi⟩
  exact hf i hne m (Finset.le_max' (K i) m hmi)

/-- Over any ultrafilter on $\mathbb{N}$ extending `Filter.cofinite`, the ultraproduct is
$\aleph_1$-saturated on any carrier $\alpha$. -/
theorem isKappaSaturated_aleph_one_of_le_cofinite {U : Ultrafilter ℕ}
    (hU : U.toFilter ≤ Filter.cofinite) (α : Type v) :
    IsKappaSaturated U (ℵ_ 1 : Cardinal.{w}) α := by
  intro δ hδ
  have hcnt : Countable δ := mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp hδ)
  by_cases hne : Nonempty δ
  · obtain ⟨e, he⟩ := countable_iff_exists_surjective.mp hcnt
    exact (isDirectedSaturated_nat_of_le_cofinite hU α).of_surjective he
  · rw [not_nonempty_iff] at hne
    exact isDirectedSaturated_of_finite U δ α

/-- Non-vacuity witness for `Ultrafilter.IsDirectedSaturated` on an infinite index set. -/
theorem exists_nontrivial_isDirectedSaturated :
    ∃ (α : Type) (_ : Nontrivial α) (γ : Type) (_ : Infinite γ)
      (I : Type) (U : Ultrafilter I), IsDirectedSaturated U γ α :=
  ⟨ℕ, inferInstance, ℕ, inferInstance, ℕ, hyperfilter ℕ,
    isDirectedSaturated_nat_of_le_cofinite hyperfilter_le_cofinite ℕ⟩

/-- The principal ultrafilter at $0 \in \mathbb{N}$ is not directed-saturated for
$(\mathbb{N}, \mathbb{N})$. -/
theorem not_isDirectedSaturated_pure : ¬ IsDirectedSaturated (pure 0) ℕ ℕ := by
  intro hsat
  let A : ℕ → InternalSet (pure 0) ℕ := fun n ↦ (Set.Ici n : InternalSet (pure 0) ℕ)
  have hFIP : HasInternalFIP (pure 0) A := fun F ↦
    ⟨((F.sup id : ℕ) : Germ ((pure 0 : Ultrafilter ℕ) : Filter ℕ) ℕ), fun n hn ↦
      const_internalMem_const_iff.mpr (Finset.le_sup (f := id) hn)⟩
  obtain ⟨x, hx⟩ := hsat A hFIP
  revert hx
  refine Germ.inductionOn x fun f hf ↦ ?_
  have hall := eventually_forall_lt_mem_of_forall_mem (pure 0) (fun n _ ↦ Set.Ici n) f
    (f 0 + 2) fun n _ ↦ internalMem_coe.mp (hf n)
  exact Nat.not_succ_le_self (f 0) ((eventually_pure.mp hall) (f 0 + 1) (Nat.lt_succ_self _))

/-- Non-tautology witness for `Ultrafilter.IsDirectedSaturated` on a nontrivial type. -/
theorem exists_nontrivial_not_isDirectedSaturated :
    ∃ (α : Type) (_ : Nontrivial α) (γ : Type) (I : Type) (U : Ultrafilter I),
      ¬ IsDirectedSaturated U γ α :=
  ⟨ℕ, inferInstance, ℕ, ℕ, pure 0, not_isDirectedSaturated_pure⟩

/-- Non-vacuity witness for `Ultrafilter.IsKappaSaturated` with $\aleph_0 < \kappa$. -/
theorem exists_nontrivial_isKappaSaturated :
    ∃ (α : Type) (_ : Nontrivial α) (κ : Cardinal.{0}) (_ : ℵ₀ < κ)
      (I : Type) (U : Ultrafilter I), IsKappaSaturated U κ α :=
  ⟨ℕ, inferInstance, ℵ_ 1, aleph0_lt_aleph_one, ℕ, hyperfilter ℕ,
    isKappaSaturated_aleph_one_of_le_cofinite hyperfilter_le_cofinite ℕ⟩

/-- The principal ultrafilter at $0 \in \mathbb{N}$ is not $\aleph_1$-saturated on $\mathbb{N}$. -/
theorem not_isKappaSaturated_pure_aleph_one :
    ¬ IsKappaSaturated (pure 0) (ℵ_ 1 : Cardinal.{0}) ℕ :=
  fun h ↦ not_isDirectedSaturated_pure (h ℕ (mk_nat.trans_lt aleph0_lt_aleph_one))

/-- Non-tautology witness for `Ultrafilter.IsKappaSaturated` on a nontrivial carrier. -/
theorem exists_nontrivial_not_isKappaSaturated :
    ∃ (α : Type) (_ : Nontrivial α) (κ : Cardinal.{0}) (I : Type) (U : Ultrafilter I),
      ¬ IsKappaSaturated U κ α :=
  ⟨ℕ, inferInstance, ℵ_ 1, ℕ, pure 0, not_isKappaSaturated_pure_aleph_one⟩

/-- Over any ultrafilter, the internal tail rays $\{{}^*[n, \infty) \mid n \in \mathbb{N}\}$ form
an infinite internal filter base on $\mathbb{N}$. -/
theorem exists_isInternalFilterBase {I : Type u} (U : Ultrafilter I) :
    ∃ (F : Set (InternalSet U ℕ)) (_ : F.Infinite), IsInternalFilterBase U F := by
  have hg_inj : Function.Injective (fun n : ℕ ↦ (Set.Ici n : InternalSet U ℕ)) := fun m n hmn ↦ by
    have hset := congrArg (InternalSet.toSet U) hmn
    rw [InternalSet.toSet_const, InternalSet.toSet_const, U.starSet_inj] at hset
    exact Set.Ici_inj.mp hset
  refine ⟨Set.range (fun n : ℕ ↦ (Set.Ici n : InternalSet U ℕ)),
    Set.infinite_range_of_injective hg_inj, ⟨(Set.Ici 0 : InternalSet U ℕ), 0, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨(n : Germ U.toFilter ℕ), const_internalMem_const_iff.mpr (le_refl n)⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    refine ⟨(Set.Ici (max m n) : InternalSet U ℕ), ⟨max m n, rfl⟩,
      le_iff_forall_internalMem.mpr fun x hx ↦ internalMem_inf_iff.mpr ?_⟩
    revert hx
    refine Germ.inductionOn x fun f hf ↦ ?_
    have hf' := internalMem_coe.mp hf
    exact ⟨internalMem_coe.mpr (hf'.mono fun _ hi ↦ (le_max_left m n).trans hi),
      internalMem_coe.mpr (hf'.mono fun _ hi ↦ (le_max_right m n).trans hi)⟩

/-- Non-vacuity witness for `Ultrafilter.IsInternalFilterBase` on a nontrivial type. -/
theorem exists_nontrivial_isInternalFilterBase :
    ∃ (α : Type) (_ : Nontrivial α) (I : Type) (U : Ultrafilter I)
      (F : Set (InternalSet U α)) (_ : F.Infinite), IsInternalFilterBase U F := by
  obtain ⟨F, hFinf, hF⟩ := exists_isInternalFilterBase (hyperfilter ℕ)
  exact ⟨ℕ, inferInstance, ℕ, hyperfilter ℕ, F, hFinf, hF⟩

/-- Non-vacuity witness for `Ultrafilter.HasInternalFIP` on an infinite index set. -/
theorem exists_nontrivial_hasInternalFIP :
    ∃ (α : Type) (_ : Nontrivial α) (γ : Type) (_ : Infinite γ)
      (I : Type) (U : Ultrafilter I) (A : γ → InternalSet U α), HasInternalFIP U A :=
  ⟨ℕ, inferInstance, ℕ, inferInstance, ℕ, hyperfilter ℕ,
    fun n ↦ (Set.Ici n : InternalSet (hyperfilter ℕ) ℕ),
    fun F ↦ ⟨((F.sup id : ℕ) : Germ (hyperfilter ℕ : Filter ℕ) ℕ), fun _ hn ↦
      const_internalMem_const_iff.mpr (Finset.le_sup (f := id) hn)⟩⟩

/-- Over a nonempty index type $\gamma$, $c \mapsto \bot$ fails `Ultrafilter.HasInternalFIP`. -/
theorem exists_not_hasInternalFIP {I : Type u} (U : Ultrafilter I) (γ : Type w) [Nonempty γ]
    (α : Type v) : ∃ A : γ → InternalSet U α, ¬ HasInternalFIP U A := by
  obtain ⟨c₀⟩ := ‹Nonempty γ›
  exact ⟨fun _ ↦ ⊥, fun h ↦ let ⟨x, hx⟩ := h {c₀};
    not_internalMem_bot x (hx c₀ (Finset.mem_singleton_self c₀))⟩

/-- Non-tautology witness for `Ultrafilter.HasInternalFIP` on a nontrivial carrier. -/
theorem exists_nontrivial_not_hasInternalFIP :
    ∃ (α : Type) (_ : Nontrivial α) (γ : Type) (_ : Nonempty γ)
      (I : Type) (U : Ultrafilter I) (A : γ → InternalSet U α), ¬ HasInternalFIP U A :=
  let ⟨A, hA⟩ := exists_not_hasInternalFIP (hyperfilter ℕ) ℕ ℕ
  ⟨ℕ, inferInstance, ℕ, inferInstance, ℕ, hyperfilter ℕ, A, hA⟩

/-- The nonempty singleton $\{\bot\}$ is not an internal filter base. -/
theorem exists_not_isInternalFilterBase {I : Type u} (U : Ultrafilter I) (α : Type v) :
    ∃ (F : Set (InternalSet U α)) (_ : F.Nonempty), ¬ IsInternalFilterBase U F :=
  ⟨{⊥}, Set.singleton_nonempty ⊥, fun h ↦
    let ⟨x, hx⟩ := h.2.1 ⊥ (Set.mem_singleton ⊥); not_internalMem_bot x hx⟩

/-- Non-tautology witness for `Ultrafilter.IsInternalFilterBase` on a nontrivial type. -/
theorem exists_nontrivial_not_isInternalFilterBase :
    ∃ (α : Type) (_ : Nontrivial α) (I : Type) (U : Ultrafilter I)
      (F : Set (InternalSet U α)) (_ : F.Nonempty), ¬ IsInternalFilterBase U F :=
  let ⟨F, hne, hF⟩ := exists_not_isInternalFilterBase (hyperfilter ℕ) ℕ
  ⟨ℕ, inferInstance, ℕ, hyperfilter ℕ, F, hne, hF⟩

end Ultrafilter

end CountableSaturation

section UltrapowerAndModelTheoryBridges

namespace Ultrafilter

open Filter Cardinal FirstOrder FirstOrder.Language

universe u v w u₁ u₂

/-- Directed saturation for $(\gamma, \alpha)$ implies that any $\gamma$-indexed family of standard
subsets $(A_c)_{c \in \gamma}$ with the finite intersection property has nonempty intersection of
`Ultrafilter.starSet` extensions. -/
theorem IsDirectedSaturated.iInter_starSet_nonempty {I : Type u} {U : Ultrafilter I}
    {γ : Type w} {α : Type v} (h : IsDirectedSaturated U γ α)
    {A : γ → Set α} (hA : ∀ F : Finset γ, (⋂ c ∈ F, A c).Nonempty) :
    (⋂ c : γ, U.starSet (A c)).Nonempty := by
  have hFIP : HasInternalFIP U (fun c ↦ (A c : InternalSet U α)) := fun F ↦ by
    obtain ⟨a, ha⟩ := hA F
    exact ⟨(a : Germ U.toFilter α), fun c hc ↦
      const_internalMem_const_iff.mpr (Set.mem_iInter₂.mp ha c hc)⟩
  obtain ⟨x, hx⟩ := h _ hFIP
  refine ⟨x, Set.mem_iInter.mpr fun c ↦ ?_⟩
  rw [← InternalSet.toSet_const, InternalSet.mem_toSet_iff]
  exact hx c

/-- If $\mathcal{U}$ is directed-saturated for $(\mathcal{P}(\alpha^n), \alpha^n)$ for every
$n \in \mathbb{N}$, then the ultrapower $\alpha^I / \mathcal{U}$ satisfies
`Ultrafilter.IsSaturatedUltrapower`. -/
theorem isSaturatedUltrapower_of_forall_isDirectedSaturated {I : Type u} {U : Ultrafilter I}
    {α : Type v}
    (h : ∀ n : ℕ, IsDirectedSaturated U (Set (Fin n → α)) (Fin n → α)) :
    U.IsSaturatedUltrapower α := by
  classical
  rw [isSaturatedUltrapower_iff]
  intro n F hF
  rw [hasFiniteIntersectionProperty_iff] at hF
  by_cases hne : F.Nonempty
  · obtain ⟨A₀, hA₀⟩ := hne
    let e : Set (Fin n → α) → F := fun B ↦ if hB : B ∈ F then ⟨B, hB⟩ else ⟨A₀, hA₀⟩
    have he : Function.Surjective e := fun ⟨B, hB⟩ ↦ ⟨B, dite_eq_left hB⟩
    have hF_fin : ∀ s : Finset F, (⋂ B ∈ s, B.val).Nonempty := fun s ↦ by
      obtain ⟨x, hx⟩ := hF (s.image Subtype.val) (fun _ hB ↦ by
        rcases Finset.mem_image.mp hB with ⟨B', -, rfl⟩; exact B'.property)
      exact ⟨x, Set.mem_iInter₂.mpr fun B hBs ↦
        Set.mem_iInter₂.mp hx B.val (Finset.mem_image_of_mem Subtype.val hBs)⟩
    obtain ⟨y, hy⟩ := ((h n).of_surjective he).iInter_starSet_nonempty hF_fin
    refine ⟨Germ.piEquiv.symm y, Set.mem_iInter₂.mpr fun B hBF ↦ ?_⟩
    rw [U.mem_starTupleSet_iff, Equiv.apply_symm_apply]
    exact Set.mem_iInter.mp hy ⟨B, hBF⟩
  · have hF_empty : F = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    obtain ⟨g₀, -⟩ := hF ∅ (by simp)
    rw [hF_empty]
    exact ⟨fun k ↦ (g₀ k : Germ U.toFilter α), by simp⟩

/-- Internal $\kappa$-saturation on $\alpha^n$ with $\#\mathcal{P}(\alpha^n) < \kappa$ for all
$n \in \mathbb{N}$ implies `Ultrafilter.IsSaturatedUltrapower` for $\alpha$. -/
theorem IsKappaSaturated.isSaturatedUltrapower {I : Type u} {U : Ultrafilter I} {α : Type v}
    {κ : Cardinal.{v}}
    (hsat : ∀ n : ℕ, IsKappaSaturated U κ (Fin n → α))
    (hcard : ∀ n : ℕ, #(Set (Fin n → α)) < κ) :
    U.IsSaturatedUltrapower α :=
  isSaturatedUltrapower_of_forall_isDirectedSaturated fun n ↦ hsat n _ (hcard n)

/-- Łoś bridge between realization of a $1$-variable formula over parameters in a first-order
ultrapower and internal membership in the fiberwise realization internal set. -/
theorem realize_formula_ultrapower_iff {L : Language.{u₁, u₂}} {M : Type v} [L.Structure M]
    [Nonempty M] {I : Type u} (U : Ultrafilter I) {J : Type*}
    (φ : L.Formula (J ⊕ Unit)) (f : J → I → M) (g : I → M) :
    φ.Realize (Sum.elim (fun j ↦ (f j : Ultrapower U M))
        (fun _ : Unit ↦ (g : Ultrapower U M))) ↔
      InternalMem U (Germ.ofFun g)
        (Germ.ofFun fun i ↦ {m : M | φ.Realize (Sum.elim (fun j ↦ f j i) (fun _ : Unit ↦ m))}) := by
  let x : J ⊕ Unit → I → M := fun s i ↦ Sum.elim (fun j ↦ f j i) (fun _ : Unit ↦ g i) s
  have hv : Sum.elim (fun j ↦ (f j : Ultrapower U M)) (fun _ : Unit ↦ (g : Ultrapower U M)) =
      fun s ↦ (x s : Ultrapower U M) := by ext (j | _) <;> rfl
  rw [hv, Ultraproduct.realize_formula_cast (L := L) (M := fun _ : I ↦ M) (u := U) φ x,
    internalMem_coe]
  refine eventually_congr (Eventually.of_forall fun i ↦ ?_)
  have hv_i : (fun s ↦ x s i) = Sum.elim (fun j ↦ f j i) (fun _ : Unit ↦ g i) := by
    ext (j | _) <;> rfl
  rw [hv_i]
  rfl

/- `Ultrapower U M` has type `Type (max u v)`, so `lam : Cardinal.{max u v}` indexes parameter sets
`J : Type (max u v)`, while `L.Formula (J ⊕ Unit)` inhabits `Type (max u₁ u₂ u v)`. -/
/-- If $\mathcal{U}$ is internally $\kappa$-saturated on $M$ and every parameter set $J$ with
$\#J < \lambda$ satisfies $\#\mathrm{Form}_{\mathcal{L}}(J \oplus \mathrm{Unit}) < \kappa$, then
the first-order ultrapower $M^{\mathcal{U}}$ is $\lambda$-saturated. -/
theorem isLambdaSaturated_ultrapower_of_isKappaSaturated
    {L : Language.{u₁, u₂}} {M : Type v} [L.Structure M]
    {I : Type u} {U : Ultrafilter I} {lam : Cardinal.{max u v}}
    {κ : Cardinal.{max u₁ u₂ u v}}
    (hU : IsKappaSaturated U κ M)
    (hcard : ∀ ⦃J : Type (max u v)⦄, #J < lam → #(L.Formula (J ⊕ Unit)) < κ) :
    L.IsLambdaSaturated (Ultrapower U M) lam := by
  by_cases hM : IsEmpty M
  · have : IsEmpty (Ultrapower U M) := (Ultrapower.isEmpty_iff M U).mpr hM
    exact IsLambdaSaturated.of_finite lam
  · rw [not_isEmpty_iff] at hM
    rw [isLambdaSaturated_iff_forall_directed_one_type]
    intro J hJ a p h_top h_inf h_sat
    classical
    let f : J → I → M := fun j ↦ Quotient.out (a j)
    have ha_eq : (fun j ↦ (f j : Ultrapower U M)) = a := funext fun j ↦ Quotient.out_eq (a j)
    let A : p → InternalSet U M := fun φ ↦
      Germ.ofFun fun i ↦ {m : M | φ.val.Realize (Sum.elim (fun j ↦ f j i) (fun _ : Unit ↦ m))}
    have hFIP : HasInternalFIP U A := by
      intro s
      have hconj : ∃ ψ ∈ p, ∀ φ ∈ s, ∀ v : J ⊕ Unit → M, ψ.Realize v → φ.val.Realize v := by
        induction s using Finset.induction_on with
        | empty => exact ⟨⊤, h_top, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
        | insert φ s _ ih =>
          obtain ⟨ψ, hψp, hψs⟩ := ih
          refine ⟨φ.val ⊓ ψ, h_inf φ.val φ.property ψ hψp, fun χ hχ v hv ↦ ?_⟩
          rcases Finset.mem_insert.mp hχ with rfl | hχs
          · exact (Formula.realize_inf.mp hv).1
          · exact hψs χ hχs v (Formula.realize_inf.mp hv).2
      obtain ⟨ψ, hψp, hψs⟩ := hconj
      obtain ⟨x, hx⟩ := h_sat ψ hψp
      obtain ⟨g, rfl⟩ : ∃ g : I → M, (g : Ultrapower U M) = x :=
        ⟨Quotient.out x, Quotient.out_eq x⟩
      have hx' := internalMem_coe.mp ((realize_formula_ultrapower_iff U ψ f g).mp (ha_eq.symm ▸ hx))
      exact ⟨Germ.ofFun g, fun φ hφs ↦ internalMem_coe.mpr (hx'.mono fun _ hi ↦ hψs φ hφs _ hi)⟩
    obtain ⟨c, hc⟩ := hU p ((mk_subtype_le (· ∈ p)).trans_lt (hcard hJ)) A hFIP
    obtain ⟨g, rfl⟩ : ∃ g : I → M, Germ.ofFun g = c := Germ.inductionOn c fun g ↦ ⟨g, rfl⟩
    exact ⟨(g : Ultrapower U M), fun φ hφp ↦
      ha_eq ▸ (realize_formula_ultrapower_iff U φ f g).mpr (hc ⟨φ, hφp⟩)⟩

/-- For any first-order language with countably many symbols and any ultrafilter $\mathcal{U}$ on
$\mathbb{N}$ extending `Filter.cofinite`, the ultrapower $M^{\mathcal{U}}$ of any
$\mathcal{L}$-structure $M$ is $\aleph_1$-saturated. -/
theorem isLambdaSaturated_ultrapower_aleph_one_of_le_cofinite
    {L : Language.{u₁, u₂}} [Countable L.Symbols] {U : Ultrafilter ℕ}
    (hU : U.toFilter ≤ Filter.cofinite) (M : Type v) [L.Structure M] :
    L.IsLambdaSaturated (Ultrapower U M) (ℵ_ 1) := by
  refine isLambdaSaturated_ultrapower_of_isKappaSaturated
    (isKappaSaturated_aleph_one_of_le_cofinite hU M) fun J hJ ↦ ?_
  have : Countable J := mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp hJ)
  exact (mk_le_aleph0_iff.mpr inferInstance).trans_lt aleph0_lt_aleph_one

/-- For any first-order language with countably many symbols and any ultrafilter $\mathcal{U}$ on
$\mathbb{N}$ extending `Filter.cofinite`, the ultrapower $M^{\mathcal{U}}$ of any
$\mathcal{L}$-structure $M$ is $\aleph_0$-saturated. -/
theorem isLambdaSaturated_ultrapower_aleph0_of_le_cofinite
    {L : Language.{u₁, u₂}} [Countable L.Symbols] {U : Ultrafilter ℕ}
    (hU : U.toFilter ≤ Filter.cofinite) (M : Type v) [L.Structure M] :
    L.IsLambdaSaturated (Ultrapower U M) ℵ₀ :=
  (isLambdaSaturated_ultrapower_aleph_one_of_le_cofinite hU M).mono aleph0_lt_aleph_one.le

end Ultrafilter

end UltrapowerAndModelTheoryBridges
