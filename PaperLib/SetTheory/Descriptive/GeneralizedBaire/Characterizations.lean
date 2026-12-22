module

public import PaperLib.SetTheory.Descriptive.GeneralizedBaire.Invariants
public import PaperLib.SetTheory.Descriptive.GeneralizedBaire.Selections

import PaperLib.SetTheory.Cardinal.WeakPower

/-!
# Combinatorial Characterizations of $\kappa$-Selection Properties

This module develops (under standard Lean axioms) combinatorial characterizations, union closure,
Korch--Weiss selection equivalence, and uniformity cardinal invariants $\mathrm{non}_\kappa(\cdot)$
for generalized covering and selection properties at a regular or strongly inaccessible cardinal
$\kappa : \mathrm{Cardinal}.\{u\}$:

1. **Clopen refinements and strictly increasing majorization**:
   `Topology.exists_pairwise_disjoint_clopen_refinement` on zero-dimensional $\kappa$-Lindelöf
   $P_\kappa$-spaces (`TopologicalSpace.IsPKappaSpace`), and `Topology.makeStrictMono` with
   continuity `Topology.continuous_makeStrictMono`.
2. **$\kappa$-Hurewicz characterization** (Hurewicz; Just--Miller--Scheepers--Szeptycki):
   `Topology.isKappaHurewicz_iff_isKappaLindelof_and_bounded` (and Baire counterpart
   `Topology.isKappaHurewicz_iff_isKappaLindelof_and_bounded_baire`), $\kappa$-union closure
   `Topology.isKappaHurewicz_iUnion`, and
   `Topology.nonKappaProp_isKappaHurewicz_eq_kappaBoundingNumber`.
3. **$\mathsf{S}_1^\kappa(\Gamma_\kappa, \Gamma_\kappa)$ below $\mathfrak{b}_\kappa$**:
   `Topology.exists_bound_gammaKappa_seq_of_card_lt_kappaBoundingNumber`,
   `Topology.hasKappaSingleSelection_gamma_of_card_lt_kappaBoundingNumber`,
   `Topology.hasKappaSingleSelection_gamma_implies_isKappaHurewicz`, and
   `Topology.nonKappaProp_gammaSingleSelection_eq_kappaBoundingNumber`.
4. **$\kappa$-Menger characterization** (Hurewicz; Just--Miller--Scheepers--Szeptycki):
   `Topology.isKappaMenger_iff_isKappaLindelof_and_not_dominating` (and Baire counterpart
   `Topology.isKappaMenger_iff_isKappaLindelof_and_not_dominating_baire`), and
   `Topology.nonKappaProp_isKappaMenger_eq_kappaDominatingNumber`.
5. **Korch--Weiss theorem and $\gamma_\kappa$-spaces**:
   `Topology.exists_clopen_omegaKappaCover_refinement`,
   `Topology.isGammaKappaSpace_iff_omegaKappaCovers`,
   `Topology.isGammaKappaSpace_iff_hasKappaSingleSelection_omega_gamma`,
   `Topology.isGammaKappaSpace_iff_forall_continuous_centered`, and
   `Topology.nonKappaProp_isGammaKappaSpace_eq_kappaPseudoIntersectionNumber`.

## Main declarations

- `Topology.exists_pairwise_disjoint_clopen_refinement`,
  `Topology.exists_pairwise_disjoint_clopen_refinement_of_nonempty`,
  `Topology.makeStrictMono`, `Topology.strictMono_makeStrictMono`,
  `Topology.le_makeStrictMono`, `Topology.continuous_makeStrictMono`.
- `Topology.isKappaHurewicz_iff_isKappaLindelof_and_bounded_baire`,
  `Topology.isKappaHurewicz_iff_isKappaLindelof_and_bounded`,
  `Topology.isKappaHurewicz_iUnion`,
  `Topology.nonKappaProp_isKappaHurewicz_eq_kappaBoundingNumber`.
- `Topology.exists_bound_gammaKappa_seq_of_card_lt_kappaBoundingNumber`,
  `Topology.hasKappaSingleSelection_gamma_of_card_lt_kappaBoundingNumber`,
  `Topology.hasKappaSingleSelection_gamma_implies_isKappaHurewicz`,
  `Topology.nonKappaProp_gammaSingleSelection_eq_kappaBoundingNumber`.
- `Topology.isKappaMenger_iff_isKappaLindelof_and_not_dominating_baire`,
  `Topology.isKappaMenger_iff_isKappaLindelof_and_not_dominating`,
  `Topology.nonKappaProp_isKappaMenger_eq_kappaDominatingNumber`.
- `Topology.exists_clopen_omegaKappaCover_refinement`,
  `Topology.isGammaKappaSpace_iff_omegaKappaCovers`,
  `Topology.isGammaKappaSpace_iff_hasKappaSingleSelection_omega_gamma`,
  `Topology.isGammaKappaSpace_iff_forall_continuous_centered`,
  `Topology.nonKappaProp_isGammaKappaSpace_eq_kappaPseudoIntersectionNumber`.

## References

* Ayelet Amsalem, Adi Jarden, Michał Pawlikowski, Piotr Szewczak, Boaz Tsaban, et al.,
  *Combinatorial covering properties in an uncountable setting: canonical examples*,
  arXiv:2606.16937 (2026) (source licensed under CC BY 4.0).
-/

open Cardinal Function Order Ordinal Set
open scoped Topology

universe u

namespace Topology

section Helpers

private lemma exists_surjective_ord_toType {κ : Cardinal.{u}} {α : Type u} {A : Set α}
    (hAne : A.Nonempty) (hle : #A ≤ κ) : ∃ f : κ.ord.ToType → A, Surjective f := by
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp (by rwa [Cardinal.mk_ord_toType] : #A ≤ #κ.ord.ToType)
  have : Nonempty A := hAne.to_subtype
  exact ⟨Function.invFun e, Function.invFun_surjective e.injective⟩

private lemma nonKappaProp_eq_of_witness {κ : Cardinal.{u}}
    {P : Set (KappaPowerset κ) → Prop} {μ : Cardinal.{u}}
    (h_lt : ∀ S : Set (KappaPowerset κ), #S < μ → P S)
    (h_wit : ∃ S : Set (KappaPowerset κ), #S = μ ∧ ¬ P S) : nonKappaProp κ P = μ := by
  obtain ⟨S₀, hS₀_card, hS₀_not⟩ := h_wit
  refine le_antisymm (hS₀_card ▸ nonKappaProp_le_of_not P hS₀_not) ?_
  obtain ⟨S₁, hS₁_card, hS₁_not⟩ := exists_mk_eq_nonKappaProp_of_exists_not P ⟨S₀, hS₀_not⟩
  exact hS₁_card ▸ not_lt.mp fun hlt ↦ hS₁_not (h_lt S₁ hlt)

private lemma eval_le_isOpenCover {κ : Cardinal.{u}} (hκ : κ.IsRegular) {X : Type u}
    [TopologicalSpace X] {f : X → {g : KappaBaire κ | StrictMono g}} (hf : Continuous f)
    (α : κ.ord.ToType) :
    (Set.range fun β : κ.ord.ToType ↦ {x : X | (f x).val α ≤ β}).IsOpenCover := by
  refine Set.isOpenCover_iff.mpr ⟨?_, Set.eq_univ_iff_forall.mpr fun x ↦
    Set.mem_sUnion.mpr ⟨_, ⟨(f x).val α, rfl⟩, show (f x).val α ≤ (f x).val α from le_rfl⟩⟩
  rintro _ ⟨β, rfl⟩
  have hbox : IsOpen {g : KappaBaire κ | ∀ γ ∈ ({α} : Set κ.ord.ToType), g γ ∈ Set.Iic β} :=
    KappaBaire.isOpen_box (by simpa using one_lt_aleph0.trans_le hκ.aleph0_le)
  have hpre : {x : X | (f x).val α ≤ β} = (Subtype.val ∘ f) ⁻¹'
      {g : KappaBaire κ | ∀ γ ∈ ({α} : Set κ.ord.ToType), g γ ∈ Set.Iic β} := by ext x; simp
  change IsOpen {x : X | (f x).val α ≤ β}
  rw [hpre]; exact hbox.preimage (continuous_subtypeVal.comp hf)

private lemma largePowerset_range_eq_baire_range {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {X : Type u} (f : X → {x : KappaPowerset κ | #x.toSet = κ}) :
    let e := largePowersetHomeomorphStrictMonoBaire hκ
    (fun y : {x : KappaPowerset κ | #x.toSet = κ} ↦ y.val.toSet) '' Set.range f =
      Set.range '' Set.range (fun x ↦ (e (f x)).val.toFun) := by
  intro e; ext s; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, (range_largePowersetHomeomorphStrictMonoBaire hκ (f x)).trans hx⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, (range_largePowersetHomeomorphStrictMonoBaire hκ (f x)).symm.trans hx⟩⟩

private lemma baire_range_eq_largePowerset_range {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {X : Type u} (f : X → {g : KappaBaire κ | StrictMono g}) :
    let e := largePowersetHomeomorphStrictMonoBaire hκ
    (fun y : {x : KappaPowerset κ | #x.toSet =
        κ} ↦ y.val.toSet) '' Set.range (fun x ↦ e.symm (f x)) =
      Set.range '' Set.range (fun x ↦ (f x).val.toFun) := by
  intro e; ext s; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, by simpa [e] using hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, by simpa [e] using hx⟩⟩

private lemma exists_continuous_range_eq_of_subset_largeSubsets {κ : Cardinal.{u}}
    {A : Set (Set κ.ord.ToType)} (hA : A ⊆ Cardinal.largeSubsets κ) :
    #(KappaPowerset.ofSet '' A) = #A ∧
      ∃ f : (KappaPowerset.ofSet '' A : Set (KappaPowerset κ)) →
        {y : KappaPowerset κ | #y.toSet = κ},
      Continuous f ∧ (fun y ↦ y.val.toSet) '' Set.range f = A := by
  let f : (KappaPowerset.ofSet '' A : Set (KappaPowerset κ)) →
      {y : KappaPowerset κ | #y.toSet = κ} := fun s ↦
    ⟨s.val, by obtain ⟨a, ha, heq⟩ :=
        s.property; exact heq ▸ Cardinal.mem_largeSubsets_iff.mp (hA ha)⟩
  refine ⟨Cardinal.mk_image_eq fun _ _ h ↦ congrArg KappaPowerset.toSet h, f,
    continuous_subtypeVal.subtype_mk _, Set.ext fun a ↦
      ⟨by rintro ⟨_, ⟨⟨_, ⟨a', ha', rfl⟩⟩, rfl⟩, rfl⟩; exact ha',
       fun ha ↦ ⟨f ⟨KappaPowerset.ofSet a, a, ha, rfl⟩, Set.mem_range_self _, rfl⟩⟩⟩

private lemma mk_sdiff_nonempty_of_lt {α : Type u} {A B : Set α} {κ : Cardinal.{u}}
    (hA : #A = κ) (hB : #B < κ) : (A \ B).Nonempty := by_contra fun hemp ↦ by
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
  exact hB.not_ge (hA.symm.trans_le (Cardinal.mk_le_mk_of_subset hemp))

private lemma card_subtype_notMem_eq {α : Type u} {S : Set (Set α)} (x : α) :
    #{V : S | x ∉ V.val} = #{W ∈ S | x ∉ W} :=
  Cardinal.mk_congr
    { toFun := fun V ↦ ⟨V.val.val, V.val.property, V.property⟩, invFun :=
        fun W ↦ ⟨⟨W.val, W.property.1⟩, W.property.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private lemma exists_cofinal_fiber_of_card_lt {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {α : Type u} {g : κ.ord.ToType → α} (hlt : #(Set.range g) < κ) :
    ∃ α₀ : κ.ord.ToType, IsCofinal {β : κ.ord.ToType | g β = g α₀} := by
  obtain ⟨W₀, hW₀⟩ := isCofinal_of_isCofinal_iUnion (s := fun W : Set.range g ↦ {β | g β = W.val})
    (by rw [show (⋃ W : Set.range g, {β | g β = W.val}) = Set.univ by
          ext β; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          exact ⟨⟨g β, β, rfl⟩, rfl⟩]; exact IsCofinal.univ)
    (by rw [Ordinal.cof_toType, hκ.cof_ord]; exact hlt)
  obtain ⟨α₀, hα₀⟩ := W₀.property; exact ⟨α₀, hα₀ ▸ hW₀⟩

private lemma exists_bound_sUnion_of_subset_eval_le {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {X : Type u} {f : X → {g : KappaBaire κ | StrictMono g}} {α : κ.ord.ToType}
    {𝒱 : Set (Set X)} (h𝒱sub : 𝒱 ⊆ Set.range fun β ↦ {x : X | (f x).val α ≤ β})
    (h𝒱card : #𝒱 < κ) : ∃ c : κ.ord.ToType, ∀ V ∈ 𝒱, ∀ x ∈ V, (f x).val α ≤ c := by
  classical
  choose β_ hβ_ using fun V : 𝒱 ↦ h𝒱sub V.property
  obtain ⟨c, hc⟩ := (Cardinal.bddAbove_iff_mk_lt_of_isRegular hκ).mpr
    (Cardinal.mk_range_le.trans_lt h𝒱card : #(Set.range β_) < κ)
  refine ⟨c, fun V hV x hxV ↦ ?_⟩
  have hsub : {y : X | (f y).val α ≤ β_ ⟨V, hV⟩} = V := hβ_ ⟨V, hV⟩
  exact (by rw [← hsub] at hxV; exact hxV : (f x).val α ≤ β_ ⟨V, hV⟩).trans
    (hc (Set.mem_range_self (⟨V, hV⟩ : 𝒱)))

private lemma card_range_eq_of_fibers_lt {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {α β : Type u} (hα : #α = κ) {f : α → β} (hfib : ∀ y ∈ Set.range f, #{a : α | f a = y} < κ) :
    #(Set.range f) = κ := by
  refine le_antisymm (Cardinal.mk_range_le.trans_eq hα) (not_lt.mp fun hlt ↦ ?_)
  have huniv : (⋃ y : Set.range f, {a : α | f a = y.val}) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun a ↦ Set.mem_iUnion.mpr ⟨⟨f a, Set.mem_range_self a⟩, rfl⟩
  have hlt' : #(Set.univ : Set α) < κ :=
    huniv ▸ (Cardinal.card_iUnion_lt_iff_forall_of_isRegular hκ hlt).mpr fun y ↦ hfib y.val
        y.property
  rw [Cardinal.mk_univ, hα] at hlt'; exact hlt'.false

private noncomputable def makeStrictMonoStep {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (f : KappaBaire κ) (α : κ.ord.ToType) (ih : ∀ β < α, κ.ord.ToType) : κ.ord.ToType := by
  classical
  have : Nonempty κ.ord.ToType := Cardinal.nonempty_ord_toType_of_isRegular hκ
  let := WellFoundedLT.toOrderBot κ.ord.ToType
  let := WellFoundedLT.conditionallyCompleteLinearOrderBot κ.ord.ToType
  exact if IsMin α then f α
  else if hsucc : ¬ Order.IsSuccPrelimit α then
    let β := (Order.mem_range_succ_of_not_isSuccPrelimit hsucc).choose
    have hβα : β < α := by
      have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder_ord_toType hκ
      calc β < Order.succ β := Order.lt_succ_of_not_isMax (not_isMax β)
        _ = α := (Order.mem_range_succ_of_not_isSuccPrelimit hsucc).choose_spec
    max (Order.succ (ih β hβα)) (f α)
  else
    max (sSup (Set.range fun β : Set.Iio α ↦ ih β.val β.property)) (f α)

end Helpers

end Topology

public section

namespace Topology

/-! ### 1. Clopen Disjointification and Continuous Strictly-Increasing Majorization -/

section ClopenRefinementAndMajorization

/-- Every open cover of a zero-dimensional $\kappa$-Lindelöf $P_\kappa$-space admits a pairwise
disjoint clopen refinement indexed by `κ.ord.ToType` (whose nonempty pieces refine the cover). -/
theorem exists_pairwise_disjoint_clopen_refinement {κ : Cardinal.{u}}
    {X : Type u} [TopologicalSpace X] [ZeroDimensionalSpace X] [TopologicalSpace.IsPKappaSpace κ X]
    (hL : IsKappaLindelof κ X) {𝒰 : Set (Set X)} (h𝒰 : 𝒰.IsOpenCover) :
    ∃ D : κ.ord.ToType → Set X,
      (∀ ξ, IsClopen (D ξ)) ∧ Pairwise (Disjoint on D) ∧ (⋃ ξ, D ξ = Set.univ) ∧
        (∀ ξ, (D ξ).Nonempty → ∃ U ∈ 𝒰, D ξ ⊆ U) := by
  classical
  have h𝒰' := Set.isOpenCover_iff.mp h𝒰
  let ℬ₀ : Set (Set X) := {V : Set X | IsClopen V ∧ ∃ U ∈ 𝒰, V ⊆ U}
  have hℬ₀_cov : ⋃₀ ℬ₀ = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
    obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp (h𝒰'.2.symm ▸ Set.mem_univ x)
    obtain ⟨V, hVcl, hxV, hVU⟩ := exists_isClopen_mem_of_isOpen (h𝒰'.1 U hU) hxU
    exact Set.mem_sUnion.mpr ⟨V, ⟨hVcl, U, hU, hVU⟩, hxV⟩
  obtain ⟨𝒱, h𝒱sub, h𝒱card, h𝒱cov⟩ :=
    (isKappaLindelof_iff.mp hL) ℬ₀ (fun _ hV ↦ hV.1.isOpen) hℬ₀_cov
  rcases 𝒱.eq_empty_or_nonempty with rfl | h𝒱ne
  · have hemp : (∅ : Set X) = Set.univ := by simpa using h𝒱cov
    exact ⟨fun _ ↦ ∅, fun _ ↦ isClopen_empty, fun _ _ _ ↦ disjoint_empty _,
      by rw [Set.iUnion_empty, hemp], fun _ hne ↦ False.elim (Set.not_nonempty_empty hne)⟩
  · obtain ⟨φ, hφ_surj⟩ := exists_surjective_ord_toType h𝒱ne h𝒱card
    let W : κ.ord.ToType → Set X := fun ξ ↦ (φ ξ).val
    have hW_clopen : ∀ ξ, IsClopen (W ξ) := fun ξ ↦ (h𝒱sub (φ ξ).property).1
    have hW_cov : ⋃ ξ, W ξ = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
      obtain ⟨V, hV, hxV⟩ := Set.mem_sUnion.mp (h𝒱cov.symm ▸ Set.mem_univ x)
      obtain ⟨ξ, hξ⟩ := hφ_surj ⟨V, hV⟩
      have hWξ : W ξ = V := congrArg Subtype.val hξ
      exact Set.mem_iUnion.mpr ⟨ξ, hWξ.symm ▸ hxV⟩
    let D : κ.ord.ToType → Set X := fun ξ ↦ W ξ \ ⋃ η : Set.Iio ξ, W η.val
    refine ⟨D, fun ξ ↦ ?_, fun ξ₁ ξ₂ hne ↦ ?_, Set.eq_univ_iff_forall.mpr fun x ↦ ?_,
      fun ξ _ ↦ let ⟨U, hU, hWU⟩ := (h𝒱sub (φ ξ).property).2; ⟨U, hU, Set.sdiff_subset.trans hWU⟩⟩
    · refine ⟨(hW_clopen ξ).isClosed.sdiff (isOpen_iUnion fun η ↦ (hW_clopen η.val).isOpen), ?_⟩
      change IsOpen (W ξ \ ⋃ η : Set.Iio ξ, W η.val); rw [Set.sdiff_eq, Set.compl_iUnion]
      exact (hW_clopen ξ).isOpen.inter (TopologicalSpace.IsPKappaSpace.isOpen_iInter_of_card_lt
        (Cardinal.mk_Iio_lt_ord_toType ξ) fun η ↦ (hW_clopen η.val).isClosed.isOpen_compl)
    · rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hx₂.2 (Set.mem_iUnion.mpr ⟨⟨ξ₁, hlt⟩, hx₁.1⟩)
      · exact hx₁.2 (Set.mem_iUnion.mpr ⟨⟨ξ₂, hgt⟩, hx₂.1⟩)
    · have hne : {ξ : κ.ord.ToType | x ∈ W ξ}.Nonempty :=
        Set.mem_iUnion.mp (hW_cov.symm ▸ Set.mem_univ x)
      refine Set.mem_iUnion.mpr ⟨WellFounded.min wellFounded_lt _ hne,
        WellFounded.min_mem wellFounded_lt _ hne, fun hmem ↦ ?_⟩
      obtain ⟨η, hη⟩ := Set.mem_iUnion.mp hmem
      exact WellFounded.not_lt_min wellFounded_lt {ξ : κ.ord.ToType | x ∈ W ξ} hη η.property

/-- On a nonempty zero-dimensional $\kappa$-Lindelöf $P_\kappa$-space, every open cover admits a
pairwise disjoint clopen refinement `{D ξ}` with every `D ξ` contained in some member of `𝒰`. -/
theorem exists_pairwise_disjoint_clopen_refinement_of_nonempty {κ : Cardinal.{u}}
    {X : Type u} [TopologicalSpace X] [ZeroDimensionalSpace X] [Nonempty X]
    [TopologicalSpace.IsPKappaSpace κ X] (hL : IsKappaLindelof κ X) {𝒰 : Set (Set X)}
    (h𝒰 : 𝒰.IsOpenCover) :
    ∃ D : κ.ord.ToType → Set X,
      (∀ ξ, IsClopen (D ξ)) ∧ Pairwise (Disjoint on D) ∧ (⋃ ξ, D ξ = Set.univ) ∧
        (∀ ξ, ∃ U ∈ 𝒰, D ξ ⊆ U) := by
  classical
  obtain ⟨D, hD_cl, hD_disj, hD_cov, hD_ref⟩ := exists_pairwise_disjoint_clopen_refinement hL h𝒰
  obtain ⟨U₀, hU₀, _⟩ := Set.mem_sUnion.mp ((Set.isOpenCover_iff.mp h𝒰).2.symm ▸
    Set.mem_univ (Classical.arbitrary X))
  refine ⟨D, hD_cl, hD_disj, hD_cov, fun ξ ↦ ?_⟩
  by_cases hne : (D ξ).Nonempty
  · exact hD_ref ξ hne
  · rw [Set.not_nonempty_iff_eq_empty] at hne; exact ⟨U₀, hU₀, hne ▸ Set.empty_subset U₀⟩

/-- Given `f : KappaBaire κ` and regular `κ`, `makeStrictMono hκ f` is the canonical strictly
increasing majorant defined by `g(⊥) = f(⊥)`, `g(succ β) = max (Order.succ (g β)) (f (succ β))`,
and `g(α) = max (sup_{β < α} g β) (f α)` at limit ordinals `α`. -/
noncomputable def makeStrictMono {κ : Cardinal.{u}} (hκ : κ.IsRegular) (f : KappaBaire κ) :
    KappaBaire κ :=
  KappaBaire.ofFun (WellFoundedLT.fix (makeStrictMonoStep hκ f))

/-- At a minimal element `α` of `κ.ord.ToType`, `makeStrictMono hκ f α = f α`. -/
theorem makeStrictMono_of_isMin {κ : Cardinal.{u}} (hκ : κ.IsRegular) (f : KappaBaire κ)
    {α : κ.ord.ToType} (hα : IsMin α) : makeStrictMono hκ f α = f α := by
  change WellFoundedLT.fix (makeStrictMonoStep hκ f) α = f α
  rw [WellFoundedLT.fix_eq]; simp only [makeStrictMonoStep, hα, ↓reduceIte]

/-- At a successor element `Order.succ β`, `makeStrictMono hκ f (Order.succ β)` equals
`max (Order.succ (makeStrictMono hκ f β)) (f (Order.succ β))`. -/
theorem makeStrictMono_succ {κ : Cardinal.{u}} (hκ : κ.IsRegular) (f : KappaBaire κ)
    (β : κ.ord.ToType) :
    makeStrictMono hκ f (Order.succ β) =
      max (Order.succ (makeStrictMono hκ f β)) (f (Order.succ β)) := by
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder_ord_toType hκ
  have hnmin : ¬ IsMin (Order.succ β) :=
    not_isMin_iff.mpr ⟨β, Order.lt_succ_of_not_isMax (not_isMax β)⟩
  have hnsucc : ¬ Order.IsSuccPrelimit (Order.succ β) := Order.not_isSuccPrelimit_succ β
  change WellFoundedLT.fix (makeStrictMonoStep hκ f) (Order.succ β) = _
  rw [WellFoundedLT.fix_eq]; simp only [makeStrictMonoStep, hnmin, ↓reduceIte, hnsucc]
  have hchoose : (Order.mem_range_succ_of_not_isSuccPrelimit hnsucc).choose = β :=
    (Cardinal.strictMono_succ_ord_toType hκ.aleph0_le).injective
      (Order.mem_range_succ_of_not_isSuccPrelimit hnsucc).choose_spec
  change max (Order.succ (WellFoundedLT.fix (makeStrictMonoStep hκ f)
      (Order.mem_range_succ_of_not_isSuccPrelimit hnsucc).choose)) (f (Order.succ β)) =
    max (Order.succ (WellFoundedLT.fix (makeStrictMonoStep hκ f) β)) (f (Order.succ β))
  rw [hchoose]

/-- At a limit element `α`, `makeStrictMono hκ f α` equals `max s (f α)` where `s` is the least
upper bound of `(makeStrictMono hκ f) '' Set.Iio α`. -/
theorem makeStrictMono_isSuccLimit {κ : Cardinal.{u}} (hκ : κ.IsRegular) (f : KappaBaire κ)
    {α : κ.ord.ToType} (hα : Order.IsSuccLimit α) :
    ∃ s : κ.ord.ToType,
      IsLUB ((makeStrictMono hκ f : κ.ord.ToType → κ.ord.ToType) '' Set.Iio α) s ∧
        makeStrictMono hκ f α = max s (f α) := by
  have : Nonempty κ.ord.ToType := Cardinal.nonempty_ord_toType_of_isRegular hκ
  let := WellFoundedLT.toOrderBot κ.ord.ToType
  let := WellFoundedLT.conditionallyCompleteLinearOrderBot κ.ord.ToType
  let S : Set κ.ord.ToType := Set.range fun β : Set.Iio α ↦ makeStrictMono hκ f β.val
  have hS_eq : S = (makeStrictMono hκ f : κ.ord.ToType → κ.ord.ToType) '' Set.Iio α := by
    ext y; simp [S]
  have hS_ne : S.Nonempty := let ⟨β, hβ⟩ := hα.nonempty_Iio; ⟨makeStrictMono hκ f β, ⟨β, hβ⟩, rfl⟩
  have hS_bdd : BddAbove S := (Cardinal.bddAbove_iff_mk_lt_of_isRegular hκ).mpr
    (Cardinal.mk_range_le.trans_lt (Cardinal.mk_Iio_lt_ord_toType α))
  refine ⟨sSup S, hS_eq ▸ isLUB_csSup hS_ne hS_bdd, ?_⟩
  have h1 : ¬ IsMin α := hα.not_isMin
  have h2 : ¬ ¬ Order.IsSuccPrelimit α := not_not.mpr hα.isSuccPrelimit
  change WellFoundedLT.fix (makeStrictMonoStep hκ f) α = _
  rw [WellFoundedLT.fix_eq]
  simp only [makeStrictMonoStep, h1, ↓reduceIte, h2, ↓reduceDIte]
  rfl

/-- `makeStrictMono hκ f` pointwise dominates `f`. -/
theorem le_makeStrictMono {κ : Cardinal.{u}} (hκ : κ.IsRegular) (f : KappaBaire κ)
    (α : κ.ord.ToType) : f α ≤ makeStrictMono hκ f α := by
  by_cases hmin : IsMin α
  · rw [makeStrictMono_of_isMin hκ f hmin]
  · by_cases hsucc : Order.IsSuccPrelimit α
    · obtain ⟨_, _, heq⟩ := makeStrictMono_isSuccLimit hκ f ⟨hmin, hsucc⟩
      rw [heq]; exact le_max_right _ _
    · obtain ⟨β, rfl⟩ := Order.mem_range_succ_of_not_isSuccPrelimit hsucc
      rw [makeStrictMono_succ]; exact le_max_right _ _

/-- `makeStrictMono hκ f` is strictly increasing on `κ.ord.ToType`. -/
theorem strictMono_makeStrictMono {κ : Cardinal.{u}} (hκ : κ.IsRegular) (f : KappaBaire κ) :
    StrictMono (makeStrictMono hκ f) := by
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder_ord_toType hκ
  intro γ α hγα
  induction α using WellFoundedLT.induction generalizing γ with | ind α IH =>
  have hnmin : ¬ IsMin α := not_isMin_iff.mpr ⟨γ, hγα⟩
  by_cases hsucc : Order.IsSuccPrelimit α
  · have hlim : Order.IsSuccLimit α := ⟨hnmin, hsucc⟩
    obtain ⟨s, hs_lub, heq⟩ := makeStrictMono_isSuccLimit hκ f hlim
    have hsucc_lt : Order.succ γ < α := hlim.succ_lt hγα
    rw [heq]; exact (IH _ hsucc_lt (Order.lt_succ_of_not_isMax (not_isMax γ))).trans_le
      ((hs_lub.1 ⟨Order.succ γ, hsucc_lt, rfl⟩).trans (le_max_left _ _))
  · obtain ⟨β, rfl⟩ := Order.mem_range_succ_of_not_isSuccPrelimit hsucc
    have hlt_succ := Order.lt_succ_of_not_isMax (not_isMax (makeStrictMono hκ f β))
    rw [makeStrictMono_succ]
    rcases eq_or_lt_of_le (Order.lt_succ_iff.mp hγα) with rfl | hlt
    · exact hlt_succ.trans_le (le_max_left _ _)
    · exact ((IH β (Order.lt_succ_of_not_isMax (not_isMax β)) hlt).trans hlt_succ).trans_le
        (le_max_left _ _)

private lemma makeStrictMono_eq_of_eqOn_Iic {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {f₁ f₂ : KappaBaire κ} {α : κ.ord.ToType} (heq : ∀ β ≤ α, f₁ β = f₂ β) :
    makeStrictMono hκ f₁ α = makeStrictMono hκ f₂ α := by
  induction α using WellFoundedLT.induction with | ind α IH =>
  by_cases hmin : IsMin α
  · rw [makeStrictMono_of_isMin hκ f₁ hmin, makeStrictMono_of_isMin hκ f₂ hmin, heq α le_rfl]
  · by_cases hsucc : Order.IsSuccPrelimit α
    · obtain ⟨s₁, hs₁, heq₁⟩ := makeStrictMono_isSuccLimit hκ f₁ ⟨hmin, hsucc⟩
      obtain ⟨s₂, hs₂, heq₂⟩ := makeStrictMono_isSuccLimit hκ f₂ ⟨hmin, hsucc⟩
      have himg : (makeStrictMono hκ f₁ : κ.ord.ToType → κ.ord.ToType) '' Set.Iio α =
          (makeStrictMono hκ f₂ : κ.ord.ToType → κ.ord.ToType) '' Set.Iio α :=
        Set.image_congr fun β hβα ↦ IH β hβα fun γ hγ ↦ heq γ (hγ.trans (Set.mem_Iio.mp hβα).le)
      rw [himg] at hs₁; rw [heq₁, heq₂, hs₁.unique hs₂, heq α le_rfl]
    · obtain ⟨β, rfl⟩ := Order.mem_range_succ_of_not_isSuccPrelimit hsucc
      have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder_ord_toType hκ
      have hβα : β < Order.succ β := Order.lt_succ_of_not_isMax (not_isMax β)
      rw [makeStrictMono_succ, makeStrictMono_succ,
        IH β hβα (fun γ hγ ↦ heq γ (hγ.trans hβα.le)), heq (Order.succ β) le_rfl]

/-- `makeStrictMono hκ : KappaBaire κ → KappaBaire κ` is continuous for regular `κ`. -/
theorem continuous_makeStrictMono {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    Continuous (makeStrictMono hκ) := by
  rw [(KappaBaire.isTopologicalBasis_boxes hκ).continuous_iff]
  rintro _ ⟨S, V, hS, rfl⟩
  rw [isOpen_iff_mem_nhds]; intro f hf
  obtain ⟨α₀, hα₀⟩ := (Cardinal.bddAbove_iff_mk_lt_of_isRegular hκ).mpr hS
  have hUo : IsOpen {g : KappaBaire κ | ∀ β ∈ Set.Iic α₀, g β ∈ ({f β} : Set κ.ord.ToType)} :=
    KappaBaire.isOpen_box (Cardinal.mk_Iic_lt_of_isRegular hκ α₀)
  refine Filter.mem_of_superset (hUo.mem_nhds fun _ _ ↦ rfl) fun g hg α hαS ↦ ?_
  have heq : makeStrictMono hκ g α = makeStrictMono hκ f α :=
    makeStrictMono_eq_of_eqOn_Iic hκ fun β hβα ↦ hg β (Set.mem_Iic.mpr (hβα.trans (hα₀ hαS)))
  change makeStrictMono hκ g α ∈ V α; rw [heq]; exact hf α hαS

private lemma exists_refining_continuous_strictMonoBaire {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {X : Type u} [TopologicalSpace X] [ZeroDimensionalSpace X] [Nonempty X]
    [TopologicalSpace.IsPKappaSpace κ X] (hL : IsKappaLindelof κ X)
    (𝒰 : κ.ord.ToType → Set (Set X)) (h𝒰 : ∀ α, (𝒰 α).IsOpenCover) :
    ∃ (U : κ.ord.ToType → κ.ord.ToType → Set X)
      (ψ : X → {g : KappaBaire κ | StrictMono g}),
      (∀ α ξ, U α ξ ∈ 𝒰 α) ∧ Continuous ψ ∧
        (∀ x α, ∃ ξ ≤ (ψ x).val α, x ∈ U α ξ) := by
  classical
  choose D hD_cl hD_disj hD_cov hD_ref using fun α ↦
    exists_pairwise_disjoint_clopen_refinement_of_nonempty hL (h𝒰 α)
  choose U hU_mem hU_sub using hD_ref
  choose φ hφ using fun (x : X) (α : κ.ord.ToType) ↦
    Set.mem_iUnion.mp ((hD_cov α).symm ▸ Set.mem_univ x)
  let φ_baire : X → KappaBaire κ := fun x ↦ KappaBaire.ofFun (φ x)
  have hφ_cont : Continuous φ_baire := by
    rw [(KappaBaire.isTopologicalBasis_boxes hκ).continuous_iff]; rintro _ ⟨S, V, hS, rfl⟩
    have hpre : φ_baire ⁻¹' {g : KappaBaire κ | ∀ α ∈ S, g α ∈ V α} =
        ⋂ α : S, ⋃ ξ ∈ V α.val, D α.val ξ := by
      ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iInter,
        Set.mem_iUnion, exists_prop, Subtype.forall, φ_baire, KappaBaire.toFun_ofFun]
      refine ⟨fun h α hα ↦ ⟨φ x α, h α hα, hφ x α⟩, fun h α hα ↦ ?_⟩
      obtain ⟨ξ, hξV, hxD⟩ := h α hα
      have heq : φ x α = ξ := by_contra fun hne ↦ Set.disjoint_left.mp (hD_disj α hne) (hφ x α) hxD
      rwa [heq]
    exact hpre ▸ TopologicalSpace.IsPKappaSpace.isOpen_iInter_of_card_lt hS
      fun α ↦ isOpen_biUnion fun ξ _ ↦ (hD_cl α.val ξ).isOpen
  exact ⟨U, fun x ↦ ⟨makeStrictMono hκ (φ_baire x), strictMono_makeStrictMono hκ (φ_baire x)⟩,
    hU_mem, ((continuous_makeStrictMono hκ).comp hφ_cont).subtype_mk _,
    fun x α ↦ ⟨φ x α, le_makeStrictMono hκ (φ_baire x) α, hU_sub α (φ x α) (hφ x α)⟩⟩

end ClopenRefinementAndMajorization

/-! ### 2. Combinatorial Characterization of $\kappa$-Hurewicz Spaces -/

section HurewiczCharacterization

private lemma isBoundedModSmall_of_isKappaHurewicz_aux {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {X : Type u} [TopologicalSpace X] (hH : IsKappaHurewicz κ X)
    {f : X → {g : KappaBaire κ | StrictMono g}} (hf : Continuous f) :
    Cardinal.IsBoundedModSmall κ (Set.range fun x ↦ (f x).val.toFun) := by
  classical
  let U : κ.ord.ToType → κ.ord.ToType → Set X := fun α β ↦ {x : X | (f x).val α ≤ β}
  let 𝒰 : κ.ord.ToType → Set (Set X) := fun α ↦ Set.range (U α)
  have h𝒰 : ∀ α, (𝒰 α).IsOpenCover := fun α ↦ eval_le_isOpenCover hκ hf α
  let I : Set κ.ord.ToType := {α | ∃ 𝒱₀ ⊆ 𝒰 α, #𝒱₀ < κ ∧ ⋃₀ 𝒱₀ = Set.univ}
  let J : Set κ.ord.ToType := Iᶜ
  rcases J.eq_empty_or_nonempty with hJe | ⟨α₀, hα₀J⟩
  · have hpt : ∀ α : κ.ord.ToType, ∃ bα : κ.ord.ToType, ∀ x : X, (f x).val α ≤ bα := fun α ↦ by
      have hαI : α ∈ I := by by_contra hnot; have hm : α ∈ J := hnot; rw [hJe] at hm; exact hm
      obtain ⟨𝒱₀, h𝒱₀sub, h𝒱₀card, h𝒱₀cov⟩ := hαI
      obtain ⟨bα, hbα⟩ := exists_bound_sUnion_of_subset_eval_le hκ h𝒱₀sub h𝒱₀card
      refine ⟨bα, fun x ↦ ?_⟩
      obtain ⟨V, hV, hxV⟩ := Set.mem_sUnion.mp (h𝒱₀cov.symm ▸ Set.mem_univ x)
      exact hbα V hV x hxV
    choose b hb using hpt
    exact ⟨b, fun _ ⟨x, hx⟩ ↦ hx ▸ Cardinal.leModSmall_of_le hκ.pos (hb · x)⟩
  · have hI_lower : ∀ ⦃γ α : κ.ord.ToType⦄, γ ≤ α → α ∈ I → γ ∈ I := by
      intro γ α hγα ⟨𝒱₀, h𝒱₀sub, h𝒱₀card, h𝒱₀cov⟩
      obtain ⟨bα, hbα⟩ := exists_bound_sUnion_of_subset_eval_le hκ h𝒱₀sub h𝒱₀card
      refine ⟨{U γ bα}, Set.singleton_subset_iff.mpr (Set.mem_range_self bα),
        by simpa using one_lt_aleph0.trans_le hκ.aleph0_le, Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
      obtain ⟨V, hV, hxV⟩ := Set.mem_sUnion.mp (h𝒱₀cov.symm ▸ Set.mem_univ x)
      exact Set.mem_sUnion.mpr ⟨U γ bα, Set.mem_singleton _,
        ((f x).property.monotone hγα).trans (hbα V hV x hxV)⟩
    have hI_lt : #I < κ := (Cardinal.mk_le_mk_of_subset fun α hα ↦ by
      by_contra hle; exact hα₀J (hI_lower (not_lt.mp hle) hα)).trans_lt
      (Cardinal.mk_Iio_lt_ord_toType α₀)
    have hJ_cof : IsCofinal J := fun γ ↦
      ⟨max γ α₀, fun hmem ↦ hα₀J (hI_lower (le_max_right γ α₀) hmem), le_max_left γ α₀⟩
    have : IsRegularCardinalOrder κ.ord.ToType := Cardinal.isRegularCardinalOrder_ord_toType hκ
    let j_iso : κ.ord.ToType ≃o J := Order.enum J hJ_cof
    let j : κ.ord.ToType → κ.ord.ToType := fun ξ ↦ (j_iso ξ).val
    obtain ⟨𝒱, h𝒱, hres⟩ := (isKappaHurewicz_iff.mp hH) (fun ξ ↦ 𝒰 (j ξ)) fun ξ ↦ h𝒰 (j ξ)
    have hgam := hres.resolve_right fun ⟨ξ, hξ⟩ ↦ (j_iso ξ).property ⟨𝒱 ξ, (h𝒱 ξ).1, (h𝒱 ξ).2, hξ⟩
    let R : Set (Set X) := Set.range fun ξ ↦ ⋃₀ 𝒱 ξ
    have hR_gam : IsGammaKappaCover κ R := (mem_gammaKappaCovers_iff.mp hgam).2
    choose ψ hψ using fun W : R ↦ W.property
    have hψ_inj : Injective ψ := fun W₁ W₂ heq ↦
      Subtype.ext ((hψ W₁).symm.trans (by rw [heq]; exact hψ W₂))
    let A : Set κ.ord.ToType := Set.range ψ
    have hA_cof : IsCofinal A := (Cardinal.isCofinal_iff_mk_eq_of_isRegular hκ).mpr
      (by rw [Cardinal.mk_range_eq ψ hψ_inj, (isGammaKappaCover_iff.mp hR_gam).1])
    let φ : κ.ord.ToType → κ.ord.ToType := Subtype.val ∘ Order.enum A hA_cof
    have hφ_mono : StrictMono φ := (Subtype.val_strictMono _).comp (Order.enum A hA_cof).strictMono
    have hW_inj : Injective (fun η ↦ ⋃₀ 𝒱 (φ η)) := fun η₁ η₂ heq ↦ by
      obtain ⟨W₁, hW₁⟩ := (Order.enum A hA_cof η₁).property
      obtain ⟨W₂, hW₂⟩ := (Order.enum A hA_cof η₂).property
      have h1 : ⋃₀ 𝒱 (φ η₁) = W₁.val := by
        change ⋃₀ 𝒱 (Order.enum A hA_cof η₁).val = W₁.val; rw [← hW₁]; exact hψ W₁
      have h2 : ⋃₀ 𝒱 (φ η₂) = W₂.val := by
        change ⋃₀ 𝒱 (Order.enum A hA_cof η₂).val = W₂.val; rw [← hW₂]; exact hψ W₂
      exact hφ_mono.injective (hW₁.symm.trans
        (congrArg ψ (Subtype.ext (h1.symm.trans (heq.trans h2))) |>.trans hW₂))
    choose c hc using fun ξ ↦ exists_bound_sUnion_of_subset_eval_le hκ (h𝒱 ξ).1 (h𝒱 ξ).2
    let b : κ.ord.ToType → κ.ord.ToType := fun α ↦
      if h : α ∈ J then c (φ (j_iso.symm ⟨α, h⟩)) else α
    refine ⟨b, fun _ ⟨x, hx⟩ ↦ hx ▸ (Cardinal.leModSmall_iff).mpr ?_⟩
    have hnot_lt : #{η : κ.ord.ToType | x ∉ ⋃₀ 𝒱 (φ η)} < κ := by
      let g : {η : κ.ord.ToType | x ∉ ⋃₀ 𝒱 (φ η)} → {W ∈ R | x ∉ W} :=
        fun η ↦ ⟨⋃₀ 𝒱 (φ η.val), Set.mem_range_self _, η.property⟩
      have hg_inj : Injective g := fun _ _ heq ↦ Subtype.ext (hW_inj (congrArg Subtype.val heq))
      exact (Cardinal.mk_le_of_injective hg_inj).trans_lt ((isGammaKappaCover_iff.mp hR_gam).2 x)
    have hJ_lt : #{α : κ.ord.ToType | α ∈ J ∧ b α < (f x).val α} < κ := by
      let g : {α : κ.ord.ToType | α ∈ J ∧ b α < (f x).val α} →
          {η : κ.ord.ToType | x ∉ ⋃₀ 𝒱 (φ η)} := fun α ↦
        ⟨j_iso.symm ⟨α.val, α.property.1⟩, fun hx ↦ by
          let η := j_iso.symm ⟨α.val, α.property.1⟩
          obtain ⟨V, hV, hxV⟩ := Set.mem_sUnion.mp hx
          have h1 := hc (φ η) V hV x hxV
          have h2 : (f x).val (j η) ≤ (f x).val (j (φ η)) :=
            (f x).property.monotone (j_iso.monotone (hφ_mono.id_le η))
          have hjη : j η = α.val :=
              congrArg Subtype.val (j_iso.apply_symm_apply ⟨α.val, α.property.1⟩)
          have hbα : b α.val = c (φ η) := by simp [b, α.property.1, η]
          exact (hbα ▸ α.property.2).not_ge ((hjη ▸ h2).trans h1)⟩
      have hg_inj : Injective g := fun α₁ α₂ heq ↦ Subtype.ext <|
        congrArg (fun p : J ↦ p.val) (j_iso.symm.injective (congrArg Subtype.val heq))
      exact (Cardinal.mk_le_of_injective hg_inj).trans_lt hnot_lt
    have hsub : {α : κ.ord.ToType | b α < (f x).val α} ⊆
        I ∪ {α : κ.ord.ToType | α ∈ J ∧ b α < (f x).val α} := fun α hlt ↦
      if hα : α ∈ J then Or.inr ⟨hα, hlt⟩ else Or.inl (not_not.mp hα)
    exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt
      ((Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ.aleph0_le hI_lt hJ_lt))

/-- Combinatorial characterization of $\kappa$-Hurewicz spaces in terms of `KappaBaire κ`:
a zero-dimensional $P_\kappa$-space `X` is $\kappa$-Hurewicz iff it is $\kappa$-Lindelöf and
every continuous image of `X` in `{g : KappaBaire κ | StrictMono g}` is bounded modulo `< κ`. -/
theorem isKappaHurewicz_iff_isKappaLindelof_and_bounded_baire {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) {X : Type u} [TopologicalSpace X] [ZeroDimensionalSpace X]
    [TopologicalSpace.IsPKappaSpace κ X] :
    IsKappaHurewicz κ X ↔
      IsKappaLindelof κ X ∧ ∀ f : X → {g : KappaBaire κ | StrictMono g},
        Continuous f → Cardinal.IsBoundedModSmall κ (Set.range fun x ↦ (f x).val.toFun) := by
  refine ⟨fun hH ↦ ⟨hH.isKappaMenger.isKappaLindelof hκ,
    fun f hf ↦ isBoundedModSmall_of_isKappaHurewicz_aux hκ hH hf⟩, fun ⟨hL, hbdd⟩ ↦ ?_⟩
  rcases isEmpty_or_nonempty X with hXe | hXne
  · rw [isKappaHurewicz_iff, hasKappaUnionSmallSelection_iff]; intro 𝒰 _
    have hα : Nonempty κ.ord.ToType := Cardinal.nonempty_ord_toType_of_isRegular hκ
    exact ⟨fun _ ↦ ∅, fun _ ↦ ⟨Set.empty_subset _, by simpa using hκ.pos⟩,
      Or.inr ⟨hα.some, by ext x; exact hXe.elim x⟩⟩
  · rw [isKappaHurewicz_iff, hasKappaUnionSmallSelection_iff]; intro 𝒰 h𝒰
    obtain ⟨U, ψ, hU_mem, hψ_cont, hU_cov⟩ :=
      exists_refining_continuous_strictMonoBaire hκ hL 𝒰 h𝒰
    obtain ⟨b, hb⟩ := hbdd ψ hψ_cont
    let 𝒱 : κ.ord.ToType → Set (Set X) := fun α ↦ (U α) '' Set.Iic (b α)
    have h𝒱_sub : ∀ α, 𝒱 α ⊆ 𝒰 α ∧ #(𝒱 α) < κ := fun α ↦
      ⟨by rintro _ ⟨ξ, _, rfl⟩; exact hU_mem α ξ,
       Cardinal.mk_image_le.trans_lt (Cardinal.mk_Iic_lt_of_isRegular hκ (b α))⟩
    let g : κ.ord.ToType → Set X := fun α ↦ ⋃₀ 𝒱 α
    have hx_lt : ∀ x : X, #{α : κ.ord.ToType | x ∉ g α} < κ := fun x ↦ by
      have hsub : {α : κ.ord.ToType | x ∉ g α} ⊆ {α : κ.ord.ToType | b α < (ψ x).val α} := by
        intro α hx; by_contra hle; obtain ⟨ξ, hξψ, hxU⟩ := hU_cov x α
        exact hx (Set.mem_sUnion.mpr ⟨U α ξ, ⟨ξ, hξψ.trans (not_lt.mp hle), rfl⟩, hxU⟩)
      exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt
        (Cardinal.leModSmall_iff.mp (hb _ (Set.mem_range_self x)))
    refine ⟨𝒱, h𝒱_sub, ?_⟩
    by_cases hcard : #(Set.range g) = κ
    · refine Or.inl ((mem_gammaKappaCovers_iff).mpr
        ⟨fun _ ⟨α, hEq⟩ ↦ hEq ▸ isOpen_sUnion fun W hW ↦ (h𝒰 α).1 W ((h𝒱_sub α).1 hW),
          (isGammaKappaCover_iff).mpr ⟨hcard, fun x ↦ ?_⟩⟩)
      have hsub : {W ∈ Set.range g | x ∉ W} ⊆ g '' {α : κ.ord.ToType | x ∉ g α} := by
        rintro _ ⟨⟨α, rfl⟩, hx⟩; exact ⟨α, hx, rfl⟩
      exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt (Cardinal.mk_image_le.trans_lt (hx_lt x))
    · refine Or.inr ?_
      have hlt : #(Set.range g) < κ :=
        lt_of_le_of_ne (Cardinal.mk_range_le.trans_eq (Cardinal.mk_ord_toType κ)) hcard
      obtain ⟨α₀, hα₀⟩ := exists_cofinal_fiber_of_card_lt hκ hlt
      refine ⟨α₀, Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
      obtain ⟨γ, hγ⟩ := (Cardinal.bddAbove_iff_mk_lt_of_isRegular hκ).mpr (hx_lt x)
      have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder_ord_toType hκ
      obtain ⟨γ', hγγ'⟩ := exists_gt γ
      obtain ⟨β, hβg, hγ'β⟩ := hα₀ γ'
      have hxβ : x ∈ g β := by by_contra hnot; exact (hγγ'.trans_le hγ'β).not_ge (hγ hnot)
      rwa [hβg] at hxβ

/-- Combinatorial characterization of $\kappa$-Hurewicz spaces (Hurewicz;
Just--Miller--Scheepers--Szeptycki): a zero-dimensional $P_\kappa$-space `X` is $\kappa$-Hurewicz
iff it is $\kappa$-Lindelöf and every continuous image of `X` into
`{x : KappaPowerset κ | #x.toSet = κ}` is bounded modulo `< κ`. -/
theorem isKappaHurewicz_iff_isKappaLindelof_and_bounded {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {X : Type u} [TopologicalSpace X] [ZeroDimensionalSpace X]
    [TopologicalSpace.IsPKappaSpace κ X] :
    IsKappaHurewicz κ X ↔
      IsKappaLindelof κ X ∧ ∀ f : X → {x : KappaPowerset κ | #x.toSet = κ},
        Continuous f →
        Cardinal.IsBoundedLargeSubsets κ ((fun y ↦ y.val.toSet) '' Set.range f) := by
  rw [isKappaHurewicz_iff_isKappaLindelof_and_bounded_baire hκ]
  let e := largePowersetHomeomorphStrictMonoBaire hκ
  refine and_congr_right fun _ ↦ ⟨fun h f hf ↦ ?_, fun h f hf ↦ ?_⟩
  · rw [largePowerset_range_eq_baire_range hκ f,
      Cardinal.isBoundedLargeSubsets_range_iff (by rintro _ ⟨x, rfl⟩; exact (e (f x)).property)]
    exact h (fun x ↦ e (f x)) (e.continuous.comp hf)
  · rw [← Cardinal.isBoundedLargeSubsets_range_iff (by rintro _ ⟨x, rfl⟩; exact (f x).property),
      ← baire_range_eq_largePowerset_range hκ f]
    exact h (fun x ↦ e.symm (f x)) (e.symm.continuous.comp hf)

/-- A union of `κ` many $\kappa$-Hurewicz subspaces whose ambient space is a zero-dimensional
$P_\kappa$-space is $\kappa$-Hurewicz. -/
theorem isKappaHurewicz_iUnion {κ : Cardinal.{u}} (hκ : κ.IsRegular) {X : Type u}
    [TopologicalSpace X] [ZeroDimensionalSpace X] [TopologicalSpace.IsPKappaSpace κ X]
    {S : κ.ord.ToType → Set X} (hcov : ⋃ ξ, S ξ = Set.univ)
    (hS : ∀ ξ, IsKappaHurewicz κ (S ξ)) : IsKappaHurewicz κ X := by
  classical
  rw [isKappaHurewicz_iff_isKappaLindelof_and_bounded_baire hκ]
  refine ⟨?_, fun f hf ↦ ?_⟩
  · rw [isKappaLindelof_iff]; intro 𝒰 hUo h𝒰cov
    choose 𝒱 h𝒱sub h𝒱card h𝒱cov using fun ξ ↦
      isKappaLindelof_subtype_iff.mp ((hS ξ).isKappaMenger.isKappaLindelof hκ)
        𝒰 hUo (h𝒰cov ▸ Set.subset_univ _)
    refine ⟨⋃ ξ, 𝒱 ξ, Set.iUnion_subset h𝒱sub, ?_, Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    · calc #(⋃ ξ, 𝒱 ξ) ≤ Cardinal.sum (fun ξ ↦ #(𝒱 ξ)) := Cardinal.mk_iUnion_le_sum_mk
        _ ≤ #κ.ord.ToType * ⨆ ξ, #(𝒱 ξ) := Cardinal.sum_le_mk_mul_iSup _
        _ ≤ κ * κ := by rw [Cardinal.mk_ord_toType]; exact mul_le_mul' le_rfl (ciSup_le' h𝒱card)
        _ = κ := Cardinal.mul_eq_self hκ.aleph0_le
    · obtain ⟨ξ, hxξ⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x)
      obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp (h𝒱cov ξ hxξ)
      exact Set.mem_sUnion.mpr ⟨U, Set.mem_iUnion.mpr ⟨ξ, hU⟩, hxU⟩
  · choose b hb using fun ξ ↦
      isBoundedModSmall_of_isKappaHurewicz_aux hκ (hS ξ) (hf.comp continuous_subtypeVal)
    obtain ⟨B, hB⟩ := Cardinal.isBoundedModSmall_of_card_lt_kappaBoundingNumber
      ((Cardinal.mk_range_le.trans_eq (Cardinal.mk_ord_toType κ)).trans_lt
        (Cardinal.kappa_lt_kappaBoundingNumber hκ))
    refine ⟨B, fun _ ⟨x, hx⟩ ↦ ?_⟩
    obtain ⟨ξ, hxξ⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x)
    exact hx ▸ Cardinal.leModSmall_trans hκ.aleph0_le
      (hb ξ _ ⟨⟨x, hxξ⟩, rfl⟩) (hB _ (Set.mem_range_self ξ))

private lemma exists_not_isKappaHurewicz_card_eq_kappaBoundingNumber {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) :
    ∃ S : Set (KappaPowerset κ), #S = Cardinal.kappaBoundingNumber κ ∧ ¬ IsKappaHurewicz κ S := by
  obtain ⟨X, hX_scale⟩ := Cardinal.exists_isBoundingScale hκ
  have hX_card := (Cardinal.isLambdaUnbounded_of_isBoundingScale hκ hX_scale).2
  obtain ⟨x, hx_seq, rfl⟩ := Cardinal.isBoundingScale_iff.mp hX_scale
  have hx_sub : Set.range x ⊆ Cardinal.strictMonoFuns κ :=
    fun _ ⟨α, hα⟩ ↦ hα ▸ (Cardinal.isBoundingScaleSeq_iff.mp hx_seq).1 α
  have hX_eq : Set.range (fun α ↦ Set.range (x α)) = Set.range '' Set.range x := by ext s; simp
  obtain ⟨hS_card, f, hf_cont, hf_img⟩ := exists_continuous_range_eq_of_subset_largeSubsets
    (A := Set.range fun α ↦ Set.range (x α)) fun _ ⟨α, hα⟩ ↦
      hα ▸ Cardinal.range_mem_largeSubsets_of_strictMono
        ((Cardinal.isBoundingScaleSeq_iff.mp hx_seq).1 α)
  refine ⟨KappaPowerset.ofSet '' Set.range (fun α ↦ Set.range (x α)), hS_card.trans hX_card,
    fun hH ↦ ?_⟩
  have := KappaPowerset.subtype_zeroDimensionalSpace hκ
    (KappaPowerset.ofSet '' Set.range (fun α ↦ Set.range (x α)))
  have := KappaPowerset.subtype_isPKappaSpace hκ
    (KappaPowerset.ofSet '' Set.range (fun α ↦ Set.range (x α)))
  have hbdd := ((isKappaHurewicz_iff_isKappaLindelof_and_bounded hκ).mp hH).2 f hf_cont
  rw [hf_img, hX_eq, Cardinal.isBoundedLargeSubsets_range_iff hx_sub] at hbdd
  exact (Cardinal.isBoundingScaleSeq_iff.mp hx_seq).2.1 hbdd

/-- For strongly inaccessible `κ`, `nonKappaProp κ (fun S ↦ IsKappaHurewicz κ S)` equals
`Cardinal.kappaBoundingNumber κ`. -/
theorem nonKappaProp_isKappaHurewicz_eq_kappaBoundingNumber {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) :
    nonKappaProp κ (fun S ↦ IsKappaHurewicz κ S) = Cardinal.kappaBoundingNumber κ := by
  refine nonKappaProp_eq_of_witness (fun S hS ↦ ?_)
    (exists_not_isKappaHurewicz_card_eq_kappaBoundingNumber hκ.isRegular)
  have := KappaPowerset.subtype_zeroDimensionalSpace hκ.isRegular S
  have := KappaPowerset.subtype_isPKappaSpace hκ.isRegular S
  exact (isKappaHurewicz_iff_isKappaLindelof_and_bounded_baire hκ.isRegular).mpr
    ⟨KappaPowerset.subtype_isKappaLindelof hκ S, fun _ _ ↦
      Cardinal.isBoundedModSmall_of_card_lt_kappaBoundingNumber (Cardinal.mk_range_le.trans_lt hS)⟩

end HurewiczCharacterization

/-! ### 3. $\mathsf{S}_1^\kappa(\Gamma_\kappa, \Gamma_\kappa)$ Below $\mathfrak{b}_\kappa$ -/

section GammaSingleSelection

/-- For regular `κ` and `#X < Cardinal.kappaBoundingNumber κ`, any sequence of injectively
enumerated $\gamma_\kappa$-covers `U α` of `X` admits a bound `b : κ.ord.ToType → κ.ord.ToType`
such that for every `c` with `Cardinal.LeModSmall κ b c`, each `x : X` misses fewer than `κ` sets
`U α (c α)` (and if `α ↦ U α (c α)` is injective, its range is a $\gamma_\kappa$-cover). -/
theorem exists_bound_gammaKappa_seq_of_card_lt_kappaBoundingNumber {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) {X : Type u} (hX : #X < Cardinal.kappaBoundingNumber κ)
    (U : κ.ord.ToType → κ.ord.ToType → Set X) (hU_inj : ∀ α, Function.Injective (U α))
    (hU_gam : ∀ α, IsGammaKappaCover κ (Set.range (U α))) :
    ∃ b : κ.ord.ToType → κ.ord.ToType, ∀ c : κ.ord.ToType → κ.ord.ToType,
      Cardinal.LeModSmall κ b c →
      (∀ x : X, #{α : κ.ord.ToType | x ∉ U α (c α)} < κ) ∧
        (Function.Injective (fun α ↦ U α (c α)) →
          IsGammaKappaCover κ (Set.range fun α ↦ U α (c α))) := by
  classical
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder_ord_toType hκ
  have hpt : ∀ (x : X) (α : κ.ord.ToType), ∃ ξ₀ : κ.ord.ToType, ∀ ξ, ξ₀ ≤ ξ → x ∈ U α ξ := by
    intro x α
    let g : {ξ : κ.ord.ToType | x ∉ U α ξ} → {V ∈ Set.range (U α) | x ∉ V} :=
      fun ξ ↦ ⟨U α ξ.val, Set.mem_range_self ξ.val, ξ.property⟩
    have hg_inj : Injective g := fun _ _ heq ↦ Subtype.ext (hU_inj α (congrArg Subtype.val heq))
    obtain ⟨γ, hγ⟩ := (Cardinal.bddAbove_iff_mk_lt_of_isRegular hκ).mpr
      ((Cardinal.mk_le_of_injective hg_inj).trans_lt ((isGammaKappaCover_iff.mp (hU_gam α)).2 x))
    obtain ⟨ξ₀, hγξ₀⟩ := exists_gt γ
    exact ⟨ξ₀, fun ξ hξ ↦ by_contra fun hnot ↦ (hγξ₀.trans_le hξ).not_ge (hγ hnot)⟩
  choose φ hφ using hpt
  obtain ⟨b, hb⟩ := Cardinal.isBoundedModSmall_of_card_lt_kappaBoundingNumber
    (Cardinal.mk_range_le.trans_lt hX : #(Set.range φ) < Cardinal.kappaBoundingNumber κ)
  refine ⟨b, fun c hbc ↦ ?_⟩
  have hmiss : ∀ x : X, #{α : κ.ord.ToType | x ∉ U α (c α)} < κ := fun x ↦ by
    have hsub : {α : κ.ord.ToType | x ∉ U α (c α)} ⊆ {α : κ.ord.ToType | c α < φ x α} :=
      fun α hnot ↦ by_contra fun hle ↦ hnot (hφ x α (c α) (not_lt.mp hle))
    exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt (Cardinal.leModSmall_iff.mp
      (Cardinal.leModSmall_trans hκ.aleph0_le (hb _ (Set.mem_range_self x)) hbc))
  refine ⟨hmiss, fun hc_inj ↦ (isGammaKappaCover_iff).mpr
    ⟨by rw [Cardinal.mk_range_eq _ hc_inj, Cardinal.mk_ord_toType], fun x ↦ ?_⟩⟩
  have hsub : {V ∈ Set.range (fun α ↦ U α (c α)) | x ∉ V} ⊆
      (fun α ↦ U α (c α)) '' {α : κ.ord.ToType | x ∉ U α (c α)} := by
    rintro _ ⟨⟨α, rfl⟩, hx⟩; exact ⟨α, hx, rfl⟩
  exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt (Cardinal.mk_image_le.trans_lt (hmiss x))

/-- Every space of cardinality `< Cardinal.kappaBoundingNumber κ` satisfies
$\mathsf{S}_1^\kappa(\Gamma_\kappa, \Gamma_\kappa)$ for regular `κ`. -/
theorem hasKappaSingleSelection_gamma_of_card_lt_kappaBoundingNumber {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) {X : Type u} [TopologicalSpace X]
    (hX : #X < Cardinal.kappaBoundingNumber κ) :
    HasKappaSingleSelection κ (gammaKappaCovers κ X) (gammaKappaCovers κ X) := by
  classical
  rw [hasKappaSingleSelection_iff]; intro 𝒰 h𝒰
  let e : ∀ α : κ.ord.ToType, κ.ord.ToType ≃ 𝒰 α := fun α ↦
    Classical.choice (Cardinal.eq.mp ((Cardinal.mk_ord_toType κ).trans
      (isGammaKappaCover_iff.mp (mem_gammaKappaCovers_iff.mp (h𝒰 α)).2).1.symm))
  let U : κ.ord.ToType → κ.ord.ToType → Set X := fun α ξ ↦ (e α ξ).val
  have hU_inj : ∀ α, Injective (U α) := fun α ↦ Subtype.val_injective.comp (e α).injective
  have hU_range : ∀ α, Set.range (U α) = 𝒰 α := fun α ↦ by
    ext V; exact ⟨fun ⟨ξ, hξ⟩ ↦ hξ ▸ (e α ξ).property, fun hV ↦ ⟨(e α).symm ⟨V, hV⟩, by simp [U]⟩⟩
  obtain ⟨b, hb⟩ := exists_bound_gammaKappa_seq_of_card_lt_kappaBoundingNumber hκ hX U hU_inj
    fun α ↦ by rw [hU_range α]; exact (mem_gammaKappaCovers_iff.mp (h𝒰 α)).2
  have hstep : ∀ (α : κ.ord.ToType) (ih : ∀ β < α, κ.ord.ToType),
      ∃ ξ : κ.ord.ToType, b α ≤ ξ ∧ ∀ β (hβ : β < α), U α ξ ≠ U β (ih β hβ) := fun α ih ↦ by
    let F : Set (Set X) := Set.range fun β : Set.Iio α ↦ U β.val (ih β.val β.property)
    have hIci_card : #(Set.Ici (b α)) = κ := (Cardinal.isCofinal_iff_mk_eq_of_isRegular hκ).mp
      fun γ ↦ ⟨max γ (b α), Set.mem_Ici.mpr (le_max_right _ _), le_max_left _ _⟩
    have himg_card : #(U α '' Set.Ici (b α)) = κ := by
      rw [Cardinal.mk_image_eq (hU_inj α), hIci_card]
    obtain ⟨_, ⟨ξ, hξb, rfl⟩, hnotF⟩ := mk_sdiff_nonempty_of_lt himg_card
      (Cardinal.mk_range_le.trans_lt (Cardinal.mk_Iio_lt_ord_toType α) : #F < κ)
    exact ⟨ξ, hξb, fun β hβ heq ↦ hnotF ⟨⟨β, hβ⟩, heq.symm⟩⟩
  let c : κ.ord.ToType → κ.ord.ToType := WellFoundedLT.fix fun α ih ↦ (hstep α ih).choose
  have hc_spec : ∀ α, b α ≤ c α ∧ ∀ β < α, U α (c α) ≠ U β (c β) := fun α ↦ by
    rw [show c α = (hstep α (fun β _ ↦ c β)).choose from WellFoundedLT.fix_eq _ α]
    exact (hstep α (fun β _ ↦ c β)).choose_spec
  have hc_inj : Injective (fun α ↦ U α (c α)) := fun α₁ α₂ heq ↦ by
    rcases lt_trichotomy α₁ α₂ with hlt | rfl | hgt
    · exact ((hc_spec α₂).2 α₁ hlt heq.symm).elim
    · rfl
    · exact ((hc_spec α₁).2 α₂ hgt heq).elim
  refine ⟨fun α ↦ U α (c α), fun α ↦ (e α (c α)).property, (mem_gammaKappaCovers_iff).mpr
    ⟨fun _ ⟨α, hα⟩ ↦ hα ▸ (mem_gammaKappaCovers_iff.mp (h𝒰 α)).1 _ (e α (c α)).property,
      (hb c (Cardinal.leModSmall_of_le hκ.pos fun α ↦ (hc_spec α).1)).2 hc_inj⟩⟩

/-- For regular `κ`, every $\kappa$-Lindelöf space satisfying
$\mathsf{S}_1^\kappa(\Gamma_\kappa, \Gamma_\kappa)$ is $\kappa$-Hurewicz. -/
theorem hasKappaSingleSelection_gamma_implies_isKappaHurewicz {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) {X : Type u} [TopologicalSpace X] (hL : IsKappaLindelof κ X)
    (hS1 : HasKappaSingleSelection κ (gammaKappaCovers κ X) (gammaKappaCovers κ X)) :
    IsKappaHurewicz κ X := by
  classical
  rw [isKappaHurewicz_iff, hasKappaUnionSmallSelection_iff]; intro 𝒰 h𝒰
  by_cases hex : ∃ α₀ : κ.ord.ToType, ∃ 𝒱₀ ⊆ 𝒰 α₀, #𝒱₀ < κ ∧ ⋃₀ 𝒱₀ = Set.univ
  · obtain ⟨α₀, 𝒱₀, h𝒱₀sub, h𝒱₀card, h𝒱₀cov⟩ := hex
    refine ⟨fun α ↦ if α = α₀ then 𝒱₀ else ∅, fun α ↦ ?_, Or.inr ⟨α₀, by simp [h𝒱₀cov]⟩⟩
    dsimp only; split_ifs with hα
    · subst hα; exact ⟨h𝒱₀sub, h𝒱₀card⟩
    · exact ⟨Set.empty_subset _, by simpa using hκ.pos⟩
  · choose 𝒰' h𝒰'sub h𝒰'le h𝒰'cov using fun α ↦
      (isKappaLindelof_iff.mp hL) (𝒰 α) (Set.isOpenCover_iff.mp (h𝒰 α)).1
        (Set.isOpenCover_iff.mp (h𝒰 α)).2
    have h𝒰'card : ∀ α, #(𝒰' α) = κ := fun α ↦ le_antisymm (h𝒰'le α) <| by
      by_contra! hlt; exact hex ⟨α, 𝒰' α, h𝒰'sub α, hlt, h𝒰'cov α⟩
    let e : ∀ α : κ.ord.ToType, κ.ord.ToType ≃ 𝒰' α := fun α ↦
      Classical.choice (Cardinal.eq.mp ((Cardinal.mk_ord_toType κ).trans (h𝒰'card α).symm))
    let W : κ.ord.ToType → κ.ord.ToType → Set X := fun α ξ ↦ (e α ξ).val
    let G : κ.ord.ToType → κ.ord.ToType → Set X := fun α β ↦ ⋃ ξ ∈ Set.Iio β, W α ξ
    have hG_gam : ∀ α, Set.range (G α) ∈ gammaKappaCovers κ X := fun α ↦ by
      refine (mem_gammaKappaCovers_iff).mpr ⟨?_, (isGammaKappaCover_iff).mpr ⟨?_, fun x ↦ ?_⟩⟩
      · rintro _ ⟨β, rfl⟩
        exact isOpen_biUnion fun ξ _ ↦ (Set.isOpenCover_iff.mp (h𝒰 α)).1 _ (h𝒰'sub α
            (e α ξ).property)
      · refine le_antisymm (Cardinal.mk_range_le.trans_eq (Cardinal.mk_ord_toType κ)) ?_
        by_contra! hlt
        obtain ⟨β₀, hβ₀⟩ := exists_cofinal_fiber_of_card_lt hκ hlt
        have hV₀_univ : G α β₀ = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
          obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp ((h𝒰'cov α).symm ▸ Set.mem_univ x)
          let ξ := (e α).symm ⟨U, hU⟩
          have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder_ord_toType hκ
          obtain ⟨β₁, hξβ₁⟩ := exists_gt ξ
          obtain ⟨β, hβeq, hβ₁β⟩ := hβ₀ β₁
          have hxG : x ∈ G α β := Set.mem_iUnion₂.mpr
            ⟨ξ, Set.mem_Iio.mpr (hξβ₁.trans_le hβ₁β), by simpa [W, ξ] using hxU⟩
          rwa [hβeq] at hxG
        exact hex ⟨α, (W α) '' Set.Iio β₀,
          by rintro _ ⟨ξ, _, rfl⟩; exact h𝒰'sub α (e α ξ).property,
          Cardinal.mk_image_le.trans_lt (Cardinal.mk_Iio_lt_ord_toType β₀),
          by rw [Set.sUnion_image]; exact hV₀_univ⟩
      · obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp ((h𝒰'cov α).symm ▸ Set.mem_univ x)
        let ξ₀ := (e α).symm ⟨U, hU⟩
        have hxW : x ∈ W α ξ₀ := by simpa [W, ξ₀] using hxU
        have hsub : {V ∈ Set.range (G α) | x ∉ V} ⊆ (G α) '' Set.Iic ξ₀ := by
          rintro _ ⟨⟨β, rfl⟩, hx⟩; refine ⟨β, ?_, rfl⟩
          by_contra hle; exact hx (Set.mem_iUnion₂.mpr ⟨ξ₀, Set.mem_Iio.mpr (not_le.mp hle), hxW⟩)
        exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt
          (Cardinal.mk_image_le.trans_lt (Cardinal.mk_Iic_lt_of_isRegular hκ ξ₀))
    obtain ⟨u, hu_mem, hu_gam⟩ := (hasKappaSingleSelection_iff.mp hS1) (fun α ↦ Set.range (G α))
      hG_gam
    choose β hβ using hu_mem
    refine ⟨fun α ↦ (W α) '' Set.Iio (β α), fun α ↦
      ⟨by rintro _ ⟨ξ, _, rfl⟩; exact h𝒰'sub α (e α ξ).property,
       Cardinal.mk_image_le.trans_lt (Cardinal.mk_Iio_lt_ord_toType (β α))⟩, Or.inl ?_⟩
    have heq : (fun α ↦ ⋃₀ ((W α) '' Set.Iio (β α))) = u := funext fun α ↦ by
      rw [Set.sUnion_image]; exact hβ α
    rwa [heq]

/-- For strongly inaccessible `κ`,
`nonKappaProp κ (fun S ↦ HasKappaSingleSelection κ (gammaKappaCovers κ S) (gammaKappaCovers κ S))`
equals `Cardinal.kappaBoundingNumber κ`. -/
theorem nonKappaProp_gammaSingleSelection_eq_kappaBoundingNumber {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) :
    nonKappaProp κ (fun S ↦
      HasKappaSingleSelection κ (gammaKappaCovers κ S) (gammaKappaCovers κ S)) =
      Cardinal.kappaBoundingNumber κ := by
  refine nonKappaProp_eq_of_witness
    (fun S hS ↦ hasKappaSingleSelection_gamma_of_card_lt_kappaBoundingNumber hκ.isRegular hS) ?_
  obtain ⟨S, hS_card, hS_notH⟩ :=
    exists_not_isKappaHurewicz_card_eq_kappaBoundingNumber hκ.isRegular
  exact ⟨S, hS_card, fun hS1 ↦ hS_notH (hasKappaSingleSelection_gamma_implies_isKappaHurewicz
    hκ.isRegular (KappaPowerset.subtype_isKappaLindelof hκ S) hS1)⟩

end GammaSingleSelection

/-! ### 4. Combinatorial Characterization of $\kappa$-Menger Spaces -/

section MengerCharacterization

private lemma not_isDominatingModSmall_of_isKappaMenger_aux {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {X : Type u} [TopologicalSpace X] (hM : IsKappaMenger κ X)
    {f : X → {g : KappaBaire κ | StrictMono g}} (hf : Continuous f) :
    ¬ Cardinal.IsDominatingModSmall κ (Set.range fun x ↦ (f x).val.toFun) := by
  classical
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder_ord_toType hκ
  let 𝒰 : κ.ord.ToType → Set (Set X) := fun α ↦ Set.range fun β ↦ {x : X | (f x).val α ≤ β}
  have h𝒰 : ∀ α, (𝒰 α).IsOpenCover := fun α ↦ eval_le_isOpenCover hκ hf α
  let e : κ.ord.ToType × κ.ord.ToType ≃ κ.ord.ToType := Classical.choice (Cardinal.eq.mp
    (by rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_ord_toType,
      Cardinal.mul_eq_self hκ.aleph0_le]))
  choose 𝒱 h𝒱_sub h𝒱_cov using fun η : κ.ord.ToType ↦
    (isKappaMenger_iff.mp hM) (fun ξ ↦ 𝒰 (e (η, ξ))) fun ξ ↦ h𝒰 (e (η, ξ))
  have hb_ex : ∀ α : κ.ord.ToType, ∃ bα : κ.ord.ToType,
      ∀ V ∈ 𝒱 (e.symm α).1 (e.symm α).2, ∀ x ∈ V, (f x).val α < bα := fun α ↦ by
    let p := e.symm α
    obtain ⟨u, hu⟩ := exists_bound_sUnion_of_subset_eval_le hκ (h𝒱_sub p.1 p.2).1 (h𝒱_sub p.1 p.2).2
    obtain ⟨bα, hub⟩ := exists_gt u
    exact ⟨bα, fun V hV x hxV ↦ (e.apply_symm_apply α ▸ hu V hV x hxV).trans_lt hub⟩
  choose b hb using hb_ex
  intro hdom; obtain ⟨_, ⟨x, rfl⟩, hbx⟩ := (Cardinal.isDominatingModSmall_iff.mp hdom) b
  have hex_ξ : ∀ η : κ.ord.ToType, ∃ ξ : κ.ord.ToType, (f x).val (e (η, ξ)) < b (e (η, ξ)) := by
    intro η
    obtain ⟨V, hV, hxV⟩ := Set.mem_sUnion.mp ((Set.isOpenCover_iff.mp (h𝒱_cov η)).2.symm ▸
      Set.mem_univ x)
    obtain ⟨ξ, hVξ⟩ := Set.mem_iUnion.mp hV
    exact ⟨ξ, hb (e (η, ξ)) V (by simpa only [Equiv.symm_apply_apply] using hVξ) x hxV⟩
  choose ξ hξ using hex_ξ
  let ι : κ.ord.ToType → {α : κ.ord.ToType | (f x).val α < b α} := fun η ↦ ⟨e (η, ξ η), hξ η⟩
  exact (Cardinal.leModSmall_iff.mp hbx).not_ge ((Cardinal.mk_ord_toType κ).symm.trans_le
    (Cardinal.mk_le_of_injective (f := ι) fun _ _ heq ↦
      congrArg Prod.fst (e.injective (congrArg Subtype.val heq))))

/-- Combinatorial characterization of $\kappa$-Menger spaces in terms of `KappaBaire κ`:
a zero-dimensional $P_\kappa$-space `X` is $\kappa$-Menger iff it is $\kappa$-Lindelöf and no
continuous image of `X` in `{g : KappaBaire κ | StrictMono g}` is dominating modulo `< κ`. -/
theorem isKappaMenger_iff_isKappaLindelof_and_not_dominating_baire {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) {X : Type u} [TopologicalSpace X] [ZeroDimensionalSpace X]
    [TopologicalSpace.IsPKappaSpace κ X] :
    IsKappaMenger κ X ↔
      IsKappaLindelof κ X ∧ ∀ f : X → {g : KappaBaire κ | StrictMono g},
        Continuous f → ¬ Cardinal.IsDominatingModSmall κ (Set.range fun x ↦ (f x).val.toFun) := by
  refine ⟨fun hM ↦ ⟨hM.isKappaLindelof hκ,
    fun f hf ↦ not_isDominatingModSmall_of_isKappaMenger_aux hκ hM hf⟩, fun ⟨hL, hndom⟩ ↦ ?_⟩
  rcases isEmpty_or_nonempty X with hXe | hXne
  · rw [isKappaMenger_iff, hasKappaSmallSelection_iff]; intro 𝒰 _
    exact ⟨fun _ ↦ ∅, fun _ ↦ ⟨Set.empty_subset _, by simpa using hκ.pos⟩,
      Set.isOpenCover_iff.mpr ⟨by simp, by ext x; exact hXe.elim x⟩⟩
  · rw [isKappaMenger_iff, hasKappaSmallSelection_iff]; intro 𝒰 h𝒰
    obtain ⟨U, ψ, hU_mem, hψ_cont, hU_cov⟩ :=
      exists_refining_continuous_strictMonoBaire hκ hL 𝒰 h𝒰
    have hnot := hndom ψ hψ_cont; rw [Cardinal.isDominatingModSmall_iff] at hnot; push Not at hnot
    obtain ⟨b, hb⟩ := hnot
    refine ⟨fun α ↦ (U α) '' Set.Iio (b α), fun α ↦
      ⟨fun _ ⟨ξ, _, hξ⟩ ↦ hξ ▸ hU_mem α ξ,
       Cardinal.mk_image_le.trans_lt (Cardinal.mk_Iio_lt_ord_toType (b α))⟩,
      Set.isOpenCover_iff.mpr ⟨fun W hW ↦ ?_, Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩⟩
    · obtain ⟨α, hWα⟩ := Set.mem_iUnion.mp hW; obtain ⟨ξ, _, rfl⟩ := hWα
      exact (Set.isOpenCover_iff.mp (h𝒰 α)).1 _ (hU_mem α ξ)
    · have hcard := Cardinal.not_leModSmall_iff_ltFreqLarge.mp (hb _ (Set.mem_range_self x))
      have hne : {α : κ.ord.ToType | (ψ x).val α < b α}.Nonempty := by_contra fun hemp ↦ by
        rw [Set.not_nonempty_iff_eq_empty] at hemp; rw [hemp, Cardinal.mk_eq_zero] at hcard
        exact hκ.ne_zero hcard.symm
      obtain ⟨α, hα⟩ := hne; obtain ⟨ξ, hξψ, hxU⟩ := hU_cov x α
      exact Set.mem_sUnion.mpr ⟨U α ξ, Set.mem_iUnion.mpr ⟨α, ⟨ξ, hξψ.trans_lt hα, rfl⟩⟩, hxU⟩

/-- Combinatorial characterization of $\kappa$-Menger spaces (Hurewicz;
Just--Miller--Scheepers--Szeptycki): a zero-dimensional $P_\kappa$-space `X` is $\kappa$-Menger
iff it is $\kappa$-Lindelöf and no continuous image of `X` into
`{x : KappaPowerset κ | #x.toSet = κ}` is dominating modulo `< κ`. -/
theorem isKappaMenger_iff_isKappaLindelof_and_not_dominating {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {X : Type u} [TopologicalSpace X] [ZeroDimensionalSpace X]
    [TopologicalSpace.IsPKappaSpace κ X] :
    IsKappaMenger κ X ↔
      IsKappaLindelof κ X ∧ ∀ f : X → {x : KappaPowerset κ | #x.toSet = κ},
        Continuous f →
        ¬ Cardinal.IsDominatingLargeSubsets κ ((fun y ↦ y.val.toSet) '' Set.range f) := by
  rw [isKappaMenger_iff_isKappaLindelof_and_not_dominating_baire hκ]
  let e := largePowersetHomeomorphStrictMonoBaire hκ
  refine and_congr_right fun _ ↦ ⟨fun h f hf ↦ ?_, fun h f hf ↦ ?_⟩
  · rw [largePowerset_range_eq_baire_range hκ f,
      Cardinal.isDominatingLargeSubsets_range_iff hκ (by rintro _ ⟨x, rfl⟩; exact (e
          (f x)).property)]
    exact h (fun x ↦ e (f x)) (e.continuous.comp hf)
  · rw [← Cardinal.isDominatingLargeSubsets_range_iff hκ (by rintro _ ⟨x, rfl⟩; exact
      (f x).property),
      ← baire_range_eq_largePowerset_range hκ f]
    exact h (fun x ↦ e.symm (f x)) (e.symm.continuous.comp hf)

/-- For strongly inaccessible `κ`, `nonKappaProp κ (fun S ↦ IsKappaMenger κ S)` equals
`Cardinal.kappaDominatingNumber κ`. -/
theorem nonKappaProp_isKappaMenger_eq_kappaDominatingNumber {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) :
    nonKappaProp κ (fun S ↦ IsKappaMenger κ S) = Cardinal.kappaDominatingNumber κ := by
  refine nonKappaProp_eq_of_witness (fun S hS ↦ ?_) ?_
  · have := KappaPowerset.subtype_zeroDimensionalSpace hκ.isRegular S
    have := KappaPowerset.subtype_isPKappaSpace hκ.isRegular S
    rw [isKappaMenger_iff_isKappaLindelof_and_not_dominating_baire hκ.isRegular]
    exact ⟨KappaPowerset.subtype_isKappaLindelof hκ S,
      fun f _ ↦ Cardinal.not_isDominatingModSmall_of_card_lt_kappaDominatingNumber
        (Cardinal.mk_range_le.trans_lt hS)⟩
  · obtain ⟨D, hD_dom, hD_card⟩ := Cardinal.exists_isDominatingLargeSubsets_card_eq hκ.isRegular
    obtain ⟨hS_card, f, hf_cont, hf_img⟩ := exists_continuous_range_eq_of_subset_largeSubsets
      (Cardinal.isDominatingLargeSubsets_iff.mp hD_dom).1
    refine ⟨KappaPowerset.ofSet '' D, hS_card.trans hD_card, fun hM ↦ ?_⟩
    have := KappaPowerset.subtype_zeroDimensionalSpace hκ.isRegular (KappaPowerset.ofSet '' D)
    have := KappaPowerset.subtype_isPKappaSpace hκ.isRegular (KappaPowerset.ofSet '' D)
    have hnd := ((isKappaMenger_iff_isKappaLindelof_and_not_dominating hκ.isRegular).mp hM).2
      f hf_cont
    exact hnd (hf_img.symm ▸ hD_dom)

end MengerCharacterization

/-! ### 5. Korch--Weiss Theorem and Combinatorial Characterization of $\gamma_\kappa$-Spaces -/

section GammaCharacterization

private lemma gammaKappaCover_of_refines {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {X : Type u} [TopologicalSpace X] {𝒰 𝒱' : Set (Set X)}
    (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_univ : Set.univ ∉ 𝒰)
    (h𝒱' : 𝒱' ∈ gammaKappaCovers κ X) (href : ∀ V ∈ 𝒱', ∃ U ∈ 𝒰, V ⊆ U) :
    ∃ 𝒱 ⊆ 𝒰, 𝒱 ∈ gammaKappaCovers κ X := by
  classical
  have h𝒱'g := (mem_gammaKappaCovers_iff.mp h𝒱').2
  choose φ hφU hφsub using fun V : 𝒱' ↦ href V.val V.property
  have hfiber_lt : ∀ U ∈ Set.range φ, #{V : 𝒱' | φ V = U} < κ := fun U ⟨V₀, hV₀⟩ ↦ by
    subst hV₀
    have hex : ∃ x : X, x ∉ φ V₀ :=
      by_contra fun h ↦ h𝒰_univ (Set.eq_univ_iff_forall.mpr (not_exists_not.mp h) ▸ hφU V₀)
    obtain ⟨x, hx⟩ := hex
    let g : {V : 𝒱' | φ V = φ V₀} → {W ∈ 𝒱' | x ∉ W} :=
      fun V ↦ ⟨V.val.val, V.val.property, fun hxV ↦ hx (V.property ▸ hφsub V.val hxV)⟩
    have hg_inj : Injective g := fun _ _ heq ↦
      Subtype.ext (Subtype.ext (congrArg (fun p : {W ∈ 𝒱' | x ∉ W} ↦ p.val) heq))
    exact (Cardinal.mk_le_of_injective hg_inj).trans_lt ((isGammaKappaCover_iff.mp h𝒱'g).2 x)
  refine ⟨Set.range φ, Set.range_subset_iff.mpr hφU, (mem_gammaKappaCovers_iff).mpr
    ⟨fun _ ⟨V, hV⟩ ↦ hV ▸ h𝒰_open _ (hφU V), (isGammaKappaCover_iff).mpr
      ⟨card_range_eq_of_fibers_lt hκ (isGammaKappaCover_iff.mp h𝒱'g).1 hfiber_lt, fun x ↦ ?_⟩⟩⟩
  have hsub : {U ∈ Set.range φ | x ∉ U} ⊆ φ '' {V : 𝒱' | x ∉ V.val} := by
    rintro _ ⟨⟨V, rfl⟩, hx⟩; exact ⟨V, fun hxV ↦ hx (hφsub V hxV), rfl⟩
  exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt (Cardinal.mk_image_le.trans_lt
    ((card_subtype_notMem_eq x).trans_lt ((isGammaKappaCover_iff.mp h𝒱'g).2 x)))

/-- For strongly inaccessible `κ` and `S : Set (KappaPowerset κ)`, every open $\kappa$-cover
`𝒰 ∈ omegaKappaCoversAll κ S` admits a clopen refinement `𝒲 ∈ omegaKappaCovers κ S`. -/
theorem exists_clopen_omegaKappaCover_refinement {κ : Cardinal.{u}} (hκ : κ.IsInaccessible)
    (S : Set (KappaPowerset κ)) {𝒰 : Set (Set S)} (h𝒰 : 𝒰 ∈ omegaKappaCoversAll κ S) :
    ∃ 𝒲 ∈ omegaKappaCovers κ S, (∀ W ∈ 𝒲, IsClopen W) ∧ (∀ W ∈ 𝒲, ∃ U ∈ 𝒰, W ⊆ U) := by
  classical
  let ℬ₀ : Set (Set (KappaPowerset κ)) :=
    {B | ∃ (α : κ.ord.ToType) (s : Set κ.ord.ToType), s ⊆ Set.Iio α ∧ B = powersetCyl s α}
  let ℬ : Set (Set S) := (fun B ↦ Subtype.val ⁻¹' B) '' ℬ₀
  have hℬ_basis : TopologicalSpace.IsTopologicalBasis ℬ :=
    isTopologicalBasis_subtype (isTopologicalBasis_powersetCyl hκ.isRegular) (· ∈ S)
  have hℬ_clopen : ∀ B ∈ ℬ, IsClopen B := by
    rintro _ ⟨_, ⟨α, s, _, rfl⟩, rfl⟩
    exact (isClopen_powersetCyl s α).preimage continuous_subtypeVal
  have hℬ_card : #ℬ ≤ κ := Cardinal.mk_image_le.trans (mk_powersetCylBasis_le hκ)
  let 𝒲 : Set (Set S) := {W | ∃ 𝒜 ⊆ ℬ, #𝒜 < κ ∧ W = ⋃₀ 𝒜 ∧ ∃ U ∈ 𝒰, W ⊆ U}
  have := KappaPowerset.subtype_isPKappaSpace hκ.isRegular S
  have h𝒲_clopen : ∀ W ∈ 𝒲, IsClopen W := by
    rintro _ ⟨𝒜, h𝒜sub, h𝒜card, rfl, _⟩
    refine ⟨?_, isOpen_sUnion fun B hB ↦ (hℬ_clopen B (h𝒜sub hB)).isOpen⟩
    rw [Set.sUnion_eq_iUnion]
    exact TopologicalSpace.IsPKappaSpace.isClosed_iUnion_of_card_lt h𝒜card
      fun B ↦ (hℬ_clopen B.val (h𝒜sub B.property)).isClosed
  have h𝒲_cov : IsKappaCover κ 𝒲 := by
    refine (isKappaCover_iff).mpr ⟨?_, fun F hF ↦ ?_⟩
    · rintro ⟨_, _, _, hEq, U, hU, hsub⟩
      have huniv : Set.univ ⊆ U := hEq.symm ▸ hsub
      exact (isKappaCover_iff.mp (mem_omegaKappaCoversAll_iff.mp h𝒰).2).1
        (Set.eq_univ_of_univ_subset huniv ▸ hU)
    · obtain ⟨U, hU, hFU⟩ := (isKappaCover_iff.mp (mem_omegaKappaCoversAll_iff.mp h𝒰).2).2 F hF
      choose B hB_mem hxB hBU using fun x : F ↦
        hℬ_basis.exists_subset_of_mem_open (hFU x.property)
            ((mem_omegaKappaCoversAll_iff.mp h𝒰).1 U hU)
      refine ⟨⋃₀ Set.range B, ⟨Set.range B, Set.range_subset_iff.mpr hB_mem,
        Cardinal.mk_range_le.trans_lt hF, rfl, U, hU,
        Set.sUnion_subset (Set.forall_mem_range.mpr hBU)⟩,
        fun x hx ↦ Set.mem_sUnion.mpr ⟨B ⟨x, hx⟩, Set.mem_range_self _, hxB ⟨x, hx⟩⟩⟩
  have h𝒲_le : #𝒲 ≤ κ := by
    let Φ : {𝒜 : Set ℬ | #𝒜 < κ} → Set S := fun 𝒜 ↦ ⋃₀ (Subtype.val '' 𝒜.val)
    have hsub : 𝒲 ⊆ Set.range Φ := by
      rintro _ ⟨𝒜, h𝒜sub, h𝒜card, rfl, _⟩
      let 𝒜' : Set ℬ := Subtype.val ⁻¹' 𝒜
      have himg : Subtype.val '' 𝒜' = 𝒜 := by
        ext B; simp only [𝒜', Set.mem_image, Set.mem_preimage, Subtype.exists]
        exact ⟨fun ⟨_, _, hB, rfl⟩ ↦ hB, fun hB ↦ ⟨B, h𝒜sub hB, hB, rfl⟩⟩
      let g : 𝒜' → 𝒜 := fun B ↦ ⟨B.val.val, B.property⟩
      have hg_inj : Injective g := fun _ _ h ↦
        Subtype.ext (Subtype.ext (congrArg (fun p : 𝒜 ↦ p.val) h))
      exact ⟨⟨𝒜', (Cardinal.mk_le_of_injective hg_inj).trans_lt h𝒜card⟩,
        show ⋃₀ (Subtype.val '' 𝒜') = ⋃₀ 𝒜 by rw [himg]⟩
    have hdom_le : #{𝒜 : Set ℬ | #𝒜 < κ} ≤ κ := by
      rcases lt_or_ge #ℬ ℵ₀ with hfin | hinf
      · exact ((Cardinal.mk_le_of_injective Subtype.val_injective).trans_eq Cardinal.mk_set).trans
          (hκ.isStrongLimit.isStrongPrelimit (hfin.trans hκ.aleph0_lt)).le
      · exact ((Cardinal.mk_setOf_card_lt_le hinf κ).trans
          (Cardinal.powerlt_le_powerlt_right hℬ_card)).trans_eq hκ.powerlt_self_eq
    exact (Cardinal.mk_le_mk_of_subset hsub).trans (Cardinal.mk_range_le.trans hdom_le)
  have h𝒲_ge : κ ≤ #𝒲 := by
    simpa only [Set.empty_subset, and_true, Set.ofPred_mem_eq] using
      h𝒲_cov.card_containing_ge hκ.isRegular (A := (∅ : Set S)) (by simpa using hκ.pos)
  refine ⟨𝒲, (mem_omegaKappaCovers_iff).mpr
    ⟨(mem_omegaKappaCoversAll_iff).mpr ⟨fun W hW ↦ (h𝒲_clopen W hW).isOpen, h𝒲_cov⟩,
      le_antisymm h𝒲_le h𝒲_ge⟩, h𝒲_clopen, fun _ ⟨_, _, _, hEq, U, hU, hsub⟩ ↦ ⟨U, hU, hEq ▸ hsub⟩⟩

/-- For strongly inaccessible `κ` and `S : Set (KappaPowerset κ)`, `S` is a $\gamma_\kappa$-space
iff every open $\kappa$-cover of `S` of cardinality `κ` has an open $\gamma_\kappa$-subcover. -/
theorem isGammaKappaSpace_iff_omegaKappaCovers {κ : Cardinal.{u}} (hκ : κ.IsInaccessible)
    (S : Set (KappaPowerset κ)) :
    IsGammaKappaSpace κ S ↔ ∀ 𝒰 ∈ omegaKappaCovers κ S, ∃ 𝒱 ⊆ 𝒰, 𝒱 ∈ gammaKappaCovers κ S := by
  refine ⟨fun hG 𝒰 h𝒰 ↦ (isGammaKappaSpace_iff.mp hG) 𝒰 (mem_omegaKappaCovers_iff.mp h𝒰).1,
    fun h ↦ (isGammaKappaSpace_iff).mpr fun 𝒰 h𝒰 ↦ ?_⟩
  obtain ⟨𝒲, h𝒲, _, href⟩ := exists_clopen_omegaKappaCover_refinement hκ S h𝒰
  obtain ⟨𝒱', h𝒱'sub, h𝒱'gam⟩ := h 𝒲 h𝒲
  exact gammaKappaCover_of_refines hκ.isRegular (mem_omegaKappaCoversAll_iff.mp h𝒰).1
    (isKappaCover_iff.mp (mem_omegaKappaCoversAll_iff.mp h𝒰).2).1 h𝒱'gam
    fun V hV ↦ href V (h𝒱'sub hV)

/-- **Korch--Weiss Theorem**: for strongly inaccessible `κ` and `S : Set (KappaPowerset κ)` with
`κ ≤ #S`, `S` is a $\gamma_\kappa$-space iff `S` satisfies
$\mathsf{S}_1^\kappa(\Omega_\kappa, \Gamma_\kappa)$. -/
theorem isGammaKappaSpace_iff_hasKappaSingleSelection_omega_gamma {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) {S : Set (KappaPowerset κ)} (hS : κ ≤ #S) :
    IsGammaKappaSpace κ S ↔
      HasKappaSingleSelection κ (omegaKappaCovers κ S) (gammaKappaCovers κ S) := by
  classical
  refine ⟨fun hG ↦ (hasKappaSingleSelection_iff).mpr fun 𝒰 h𝒰 ↦ ?_, fun hS1 ↦ ?_⟩
  · have := KappaPowerset.subtype_isPKappaSpace hκ.isRegular S
    have : T2Space S := by
      have := KappaPowerset.t2Space (one_lt_aleph0.trans hκ.aleph0_lt); infer_instance
    obtain ⟨x_emb⟩ := (Cardinal.le_def _ _).mp
      (by rwa [Cardinal.mk_ord_toType] : #κ.ord.ToType ≤ #S)
    let x : κ.ord.ToType → S := x_emb
    let 𝒰' : κ.ord.ToType → Set (Set S) := fun α ↦
      {W | ∃ U : Set.Iic α → Set S, (∀ β, U β ∈ 𝒰 β.val) ∧ W = ⋂ β : Set.Iic α, U β}
    let 𝒲 : Set (Set S) := {V | ∃ α : κ.ord.ToType, ∃ W ∈ 𝒰' α, V = W \ {x α}}
    have h𝒲_open : ∀ V ∈ 𝒲, IsOpen V := by
      rintro _ ⟨α, _, ⟨U, hU, rfl⟩, rfl⟩
      exact (TopologicalSpace.IsPKappaSpace.isOpen_iInter_of_card_lt
        (Cardinal.mk_Iic_lt_of_isRegular hκ.isRegular α) fun β ↦
          (mem_omegaKappaCoversAll_iff.mp (mem_omegaKappaCovers_iff.mp (h𝒰 β.val)).1).1 _
            (hU β)).sdiff isClosed_singleton
    have h𝒲_cov : IsKappaCover κ 𝒲 := by
      refine (isKappaCover_iff).mpr ⟨?_, fun F hF ↦ ?_⟩
      · rintro ⟨α, W, _, hEq⟩; exact ((hEq ▸ Set.mem_univ (x α)) : x α ∈ W \ {x α}).2 rfl
      · have hpre_lt : #(x ⁻¹' F) < κ := by
          let g : (x ⁻¹' F : Set κ.ord.ToType) → F := fun γ ↦ ⟨x γ.val, γ.property⟩
          have hg_inj : Injective g := fun γ₁ γ₂ h ↦
            Subtype.ext (x_emb.injective (congrArg Subtype.val h))
          exact (Cardinal.mk_le_of_injective hg_inj).trans_lt hF
        obtain ⟨α₀, hα₀⟩ := (Cardinal.bddAbove_iff_mk_lt_of_isRegular hκ.isRegular).mpr hpre_lt
        have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder_ord_toType hκ.isRegular
        obtain ⟨α, hα₀α⟩ := exists_gt α₀
        have hxα_not : x α ∉ F := fun hmem ↦ hα₀α.not_ge (hα₀ hmem)
        choose U hU_mem hFU using fun β : Set.Iic α ↦
          (isKappaCover_iff.mp (mem_omegaKappaCoversAll_iff.mp
            (mem_omegaKappaCovers_iff.mp (h𝒰 β.val)).1).2).2 F hF
        refine ⟨(⋂ β : Set.Iic α, U β) \ {x α}, ⟨α, ⋂ β : Set.Iic α, U β, ⟨U, hU_mem, rfl⟩, rfl⟩,
          fun y hyF ↦ ⟨Set.mem_iInter.mpr fun β ↦ hFU β hyF, fun heq ↦ hxα_not (heq ▸ hyF)⟩⟩
    obtain ⟨𝒱, h𝒱sub, h𝒱gam⟩ := (isGammaKappaSpace_iff.mp hG) 𝒲
      ((mem_omegaKappaCoversAll_iff).mpr ⟨h𝒲_open, h𝒲_cov⟩)
    have h𝒱g := (mem_gammaKappaCovers_iff.mp h𝒱gam).2
    choose αV WV hWV_mem hV_eq using fun V : 𝒱 ↦ h𝒱sub V.property
    have hα_fiber : ∀ γ : κ.ord.ToType, #{V : 𝒱 | αV V = γ} < κ := fun γ ↦ by
      let g : {V : 𝒱 | αV V = γ} → {W ∈ 𝒱 | x γ ∉ W} := fun V ↦
        ⟨V.val.val, V.val.property, fun hxV ↦ by
          have hmem : x γ ∈ WV V.val \ {x (αV V.val)} := (hV_eq V.val) ▸ hxV
          exact hmem.2 (congrArg x V.property.symm)⟩
      have hg_inj : Injective g := fun V₁ V₂ h ↦
        Subtype.ext (Subtype.ext (congrArg (fun p : {W ∈ 𝒱 | x γ ∉ W} ↦ p.val) h))
      exact (Cardinal.mk_le_of_injective hg_inj).trans_lt ((isGammaKappaCover_iff.mp h𝒱g).2 (x γ))
    have hstep : ∀ (β : κ.ord.ToType) (ih : ∀ γ < β, 𝒱),
        ∃ V : 𝒱, β ≤ αV V ∧ ∀ γ (hγ : γ < β), V ≠ ih γ hγ := fun β ih ↦ by
      let B₁ : Set 𝒱 := {V : 𝒱 | αV V < β}
      have hB₁_lt : #B₁ < κ :=
        (show B₁ = ⋃ γ : Set.Iio β, {V : 𝒱 | αV V = γ.val} by ext V; simp [B₁]) ▸
        (Cardinal.card_iUnion_lt_iff_forall_of_isRegular hκ.isRegular
          (Cardinal.mk_Iio_lt_ord_toType β)).mpr fun γ ↦ hα_fiber γ.val
      let B₂ : Set 𝒱 := Set.range fun γ : Set.Iio β ↦ ih γ.val γ.property
      have hB_lt : #((B₁ ∪ B₂ : Set 𝒱)) < κ := (Cardinal.mk_union_le B₁ B₂).trans_lt
        (Cardinal.add_lt_of_lt hκ.aleph0_lt.le hB₁_lt
          (Cardinal.mk_range_le.trans_lt (Cardinal.mk_Iio_lt_ord_toType β)))
      obtain ⟨V, _, hVnot⟩ := mk_sdiff_nonempty_of_lt
        (by rw [Cardinal.mk_univ, (isGammaKappaCover_iff.mp h𝒱g).1] : #(Set.univ : Set 𝒱) = κ)
        hB_lt
      exact ⟨V, not_lt.mp fun hlt ↦ hVnot (Or.inl hlt),
        fun γ hγ heq ↦ hVnot (Or.inr ⟨⟨γ, hγ⟩, heq.symm⟩)⟩
    let Vsel : κ.ord.ToType → 𝒱 := WellFoundedLT.fix fun β ih ↦ (hstep β ih).choose
    have hVsel_spec : ∀ β, β ≤ αV (Vsel β) ∧ ∀ γ < β, Vsel β ≠ Vsel γ := fun β ↦ by
      rw [show Vsel β = (hstep β (fun γ _ ↦ Vsel γ)).choose from WellFoundedLT.fix_eq _ β]
      exact (hstep β (fun γ _ ↦ Vsel γ)).choose_spec
    have hVsel_inj : Injective Vsel := fun β₁ β₂ heq ↦ by
      rcases lt_trichotomy β₁ β₂ with hlt | rfl | hgt
      · exact False.elim ((hVsel_spec β₂).2 β₁ hlt heq.symm)
      · rfl
      · exact False.elim ((hVsel_spec β₁).2 β₂ hgt heq)
    choose Ufam hUfam_mem hUfam_eq using fun β : κ.ord.ToType ↦ hWV_mem (Vsel β)
    let u : κ.ord.ToType → Set S := fun β ↦ Ufam β ⟨β, (hVsel_spec β).1⟩
    have hu_mem : ∀ β, u β ∈ 𝒰 β := fun β ↦ hUfam_mem β ⟨β, (hVsel_spec β).1⟩
    have hV_sub_u : ∀ β, (Vsel β).val ⊆ u β := fun β y hy ↦ by
      have h1 : y ∈ WV (Vsel β) := ((hV_eq (Vsel β)) ▸ hy).1
      rw [hUfam_eq β] at h1; exact Set.mem_iInter.mp h1 ⟨β, (hVsel_spec β).1⟩
    have hmiss_lt : ∀ y : S, #{β : κ.ord.ToType | y ∉ u β} < κ := fun y ↦ by
      let g : {β : κ.ord.ToType | y ∉ u β} → {W ∈ 𝒱 | y ∉ W} :=
        fun β ↦ ⟨(Vsel β.val).val, (Vsel β.val).property, fun hyV ↦ β.property (hV_sub_u β.val hyV)⟩
      have hg_inj : Injective g := fun _ _ h ↦
        Subtype.ext (hVsel_inj (Subtype.ext (congrArg (fun p : {W ∈ 𝒱 | y ∉ W} ↦ p.val) h)))
      exact (Cardinal.mk_le_of_injective hg_inj).trans_lt ((isGammaKappaCover_iff.mp h𝒱g).2 y)
    have hu_card : #(Set.range u) = κ :=
      card_range_eq_of_fibers_lt hκ.isRegular (Cardinal.mk_ord_toType κ) fun U ⟨β₀, hβ₀⟩ ↦ by
        have hex : ∃ y : S, y ∉ U := by
          by_contra! hall
          exact (isKappaCover_iff.mp (mem_omegaKappaCoversAll_iff.mp
            (mem_omegaKappaCovers_iff.mp (h𝒰 β₀)).1).2).1
            (Set.eq_univ_iff_forall.mpr hall ▸ hβ₀ ▸ hu_mem β₀)
        obtain ⟨y, hy⟩ := hex
        have hsub : {β : κ.ord.ToType | u β = U} ⊆ {β : κ.ord.ToType | y ∉ u β} :=
          fun β hβ ↦ by rw [Set.mem_ofPred_eq] at hβ ⊢; rwa [hβ]
        exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt (hmiss_lt y)
    refine ⟨u, hu_mem, (mem_gammaKappaCovers_iff).mpr
      ⟨fun _ ⟨β, hβ⟩ ↦ hβ ▸ (mem_omegaKappaCoversAll_iff.mp
          (mem_omegaKappaCovers_iff.mp (h𝒰 β)).1).1 _ (hu_mem β),
        (isGammaKappaCover_iff).mpr ⟨hu_card, fun y ↦ ?_⟩⟩⟩
    have hsub : {U ∈ Set.range u | y ∉ U} ⊆ u '' {β : κ.ord.ToType | y ∉ u β} := by
      rintro _ ⟨⟨β, rfl⟩, hy⟩; exact ⟨β, hy, rfl⟩
    exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt (Cardinal.mk_image_le.trans_lt (hmiss_lt y))
  · rw [isGammaKappaSpace_iff_omegaKappaCovers hκ S]; intro 𝒰 h𝒰
    obtain ⟨u, hu_mem, hu_gam⟩ := (hasKappaSingleSelection_iff.mp hS1) (fun _ ↦ 𝒰) fun _ ↦ h𝒰
    exact ⟨Set.range u, Set.range_subset_iff.mpr hu_mem, hu_gam⟩

private lemma hasKappaPseudoIntersection_of_isGammaKappaSpace {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) {S : Set (KappaPowerset κ)} (hG : IsGammaKappaSpace κ S)
    {f : S → {x : KappaPowerset κ | #x.toSet = κ}} (hf : Continuous f)
    (hc : Cardinal.IsKappaCentered κ ((fun y ↦ y.val.toSet) '' Set.range f)) :
    Cardinal.HasKappaPseudoIntersection κ ((fun y ↦ y.val.toSet) '' Set.range f) := by
  classical
  let A : Set (Set κ.ord.ToType) := (fun y ↦ y.val.toSet) '' Set.range f
  by_cases hA_lt : #A < κ
  · exact Cardinal.hasKappaPseudoIntersection_of_card_lt_kappaPseudoIntersectionNumber hc
      (hA_lt.trans ((Order.lt_succ κ).trans_le
        (Cardinal.succ_le_kappaPseudoIntersectionNumber hκ.isRegular hκ.aleph0_lt)))
  · have hA_ge : κ ≤ #A := not_lt.mp hA_lt
    have hSne : S.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hAe : A = ∅ := by
        ext a; simp only [A, Set.mem_image, Set.mem_range, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, ⟨⟨s, hs⟩, _⟩, _⟩; rw [hemp] at hs; exact hs
      rw [hAe, Cardinal.mk_eq_zero] at hA_ge; exact hκ.pos.not_ge hA_ge
    let U : κ.ord.ToType → Set S := fun α ↦ {s : S | α ∈ (f s).val}
    have hU_open : ∀ α, IsOpen (U α) := fun α ↦ by
      let e := kappaPowersetHomeomorphKappaCantor κ
      have hbox := KappaCantor.isOpen_box (S := {α}) (U := fun _ ↦ {true})
        (by simpa using one_lt_aleph0.trans hκ.aleph0_lt)
      have hpre : U α = (e ∘ Subtype.val ∘ f) ⁻¹'
          {g : KappaCantor κ | ∀ β ∈ ({α} : Set κ.ord.ToType), g β ∈ ({true} : Set Bool)} := by
        ext s; simp only [U, Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply,
          Set.mem_singleton_iff, forall_eq, e, kappaPowersetHomeomorphKappaCantor_apply,
          KappaCantor.equivSet_symm_eq_true_iff]; rfl
      exact hpre ▸ hbox.preimage (e.continuous.comp (continuous_subtypeVal.comp hf))
    let C : Set κ.ord.ToType := {α | U α = Set.univ}
    by_cases hC_card : #C = κ
    · exact ⟨C, Cardinal.mem_largeSubsets_iff.mpr hC_card, fun _ ⟨_, ⟨s, rfl⟩, hEq⟩ ↦
        hEq ▸ Cardinal.subsetModSmall_of_subset hκ.pos fun α hαC ↦ Set.eq_univ_iff_forall.mp hαC s⟩
    · have hC_lt : #C < κ :=
        lt_of_le_of_ne ((Cardinal.mk_set_le C).trans_eq (Cardinal.mk_ord_toType κ)) hC_card
      let 𝒰 : Set (Set S) := Set.range U \ {Set.univ}
      have h𝒰_mem : 𝒰 ∈ omegaKappaCoversAll κ S := by
        refine (mem_omegaKappaCoversAll_iff).mpr
          ⟨fun _ ⟨⟨α, hα⟩, _⟩ ↦ hα ▸ hU_open α, (isKappaCover_iff).mpr ⟨fun h ↦ h.2 rfl, ?_⟩⟩
        intro F hF; rcases F.eq_empty_or_nonempty with rfl | hFne
        · obtain ⟨s₀, hs₀⟩ := hSne
          obtain ⟨α, _, hαnotC⟩ := mk_sdiff_nonempty_of_lt (f ⟨s₀, hs₀⟩).property hC_lt
          exact ⟨U α, ⟨Set.mem_range_self α, hαnotC⟩, Set.empty_subset _⟩
        · let B : Set (Set κ.ord.ToType) := (fun y ↦ y.val.toSet) '' (f '' F)
          have hInter_card : #(⋂₀ B) = κ := (Cardinal.isKappaCentered_iff.mp hc).2 B
            (Set.image_mono (Set.image_subset_range f F)) ((hFne.image f).image _)
            ((Cardinal.mk_image_le.trans Cardinal.mk_image_le).trans_lt hF)
          obtain ⟨α, hαB, hαnotC⟩ := mk_sdiff_nonempty_of_lt hInter_card hC_lt
          exact ⟨U α, ⟨Set.mem_range_self α, hαnotC⟩,
            fun s hsF ↦ hαB (f s).val.toSet ⟨f s, ⟨s, hsF, rfl⟩, rfl⟩⟩
      obtain ⟨𝒱, h𝒱sub, h𝒱gam⟩ := (isGammaKappaSpace_iff.mp hG) 𝒰 h𝒰_mem
      have h𝒱g := (mem_gammaKappaCovers_iff.mp h𝒱gam).2
      choose α_ hα_ using fun V : 𝒱 ↦ (h𝒱sub V.property).1
      have hα_inj : Injective α_ := fun V₁ V₂ heq ↦
        Subtype.ext ((hα_ V₁).symm.trans (by rw [heq]; exact hα_ V₂))
      refine ⟨Set.range α_, by
        rw [Cardinal.mem_largeSubsets_iff, Cardinal.mk_range_eq α_ hα_inj,
          (isGammaKappaCover_iff.mp h𝒱g).1], fun _ ⟨_, ⟨s, rfl⟩, hEq⟩ ↦ ?_⟩
      rw [← hEq, Cardinal.subsetModSmall_iff]
      have hsub : Set.range α_ \ (f s).val.toSet ⊆ α_ '' {V : 𝒱 | s ∉ V.val} := by
        rintro _ ⟨⟨V, rfl⟩, hnot⟩
        exact ⟨V, fun hsV ↦ hnot (by rw [← hα_ V] at hsV; exact hsV), rfl⟩
      exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt (Cardinal.mk_image_le.trans_lt
        ((card_subtype_notMem_eq s).trans_lt ((isGammaKappaCover_iff.mp h𝒱g).2 s)))

private lemma continuous_indicator_largePowerset {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {X : Type u} [TopologicalSpace X] [TopologicalSpace.IsPKappaSpace κ X]
    {W : κ.ord.ToType → Set X} (hW_cl : ∀ α, IsClopen (W α))
    (hcard : ∀ x : X, #{α : κ.ord.ToType | x ∈ W α} = κ) :
    Continuous (fun x : X ↦ (⟨KappaPowerset.ofSet {α | x ∈ W α}, hcard x⟩ :
      {y : KappaPowerset κ | #y.toSet = κ})) := by
  classical
  refine Continuous.subtype_mk ?_ _
  let eC := kappaPowersetHomeomorphKappaCantor κ
  rw [eC.isInducing.continuous_iff, (KappaCantor.isTopologicalBasis_boxes hκ).continuous_iff]
  rintro _ ⟨T, V, hT, rfl⟩
  have hpre : (eC ∘ fun x : X ↦ KappaPowerset.ofSet {α : κ.ord.ToType | x ∈ W α}) ⁻¹'
      {g : KappaCantor κ | ∀ α ∈ T, g α ∈ V α} =
      ⋂ α : T, {x : X | decide (x ∈ W α.val) ∈ V α.val} := by
    ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall,
      Function.comp_apply, eC, kappaPowersetHomeomorphKappaCantor_apply, KappaPowerset.toSet_ofSet]
    refine forall₂_congr fun α _ ↦ ?_
    have heq : ((KappaCantor.equivSet κ).symm {β : κ.ord.ToType | x ∈ W β}) α =
        decide (x ∈ W α) := by
      cases h : decide (x ∈ W α)
      · rw [Bool.eq_false_iff, ne_eq, KappaCantor.equivSet_symm_eq_true_iff]
        exact decide_eq_false_iff_not.mp h
      · rw [KappaCantor.equivSet_symm_eq_true_iff]; exact of_decide_eq_true h
    rw [heq]
  rw [hpre]
  refine TopologicalSpace.IsPKappaSpace.isOpen_iInter_of_card_lt hT
    fun α ↦ ?_
  by_cases ht : true ∈ V α.val <;> by_cases hf_b : false ∈ V α.val
  · convert isOpen_univ using 1; ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    cases decide (x ∈ W α.val) <;> assumption
  · convert (hW_cl α.val).isOpen using 1; ext x; simp only [Set.mem_ofPred_eq]
    by_cases hx : x ∈ W α.val <;> simp [hx, ht, hf_b]
  · convert (hW_cl α.val).isClosed.isOpen_compl using 1; ext x
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    by_cases hx : x ∈ W α.val <;> simp [hx, ht, hf_b]
  · convert isOpen_empty using 1; ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    cases decide (x ∈ W α.val) <;> assumption

private lemma isGammaKappaSpace_of_forall_continuous_centered {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) {S : Set (KappaPowerset κ)}
    (hcent : ∀ f : S → {x : KappaPowerset κ | #x.toSet = κ},
      Continuous f → Cardinal.IsKappaCentered κ ((fun y ↦ y.val.toSet) '' Set.range f) →
      Cardinal.HasKappaPseudoIntersection κ ((fun y ↦ y.val.toSet) '' Set.range f)) :
    IsGammaKappaSpace κ S := by
  classical
  rw [isGammaKappaSpace_iff]; intro 𝒰 h𝒰
  obtain ⟨𝒲, h𝒲, h𝒲_cl, href⟩ := exists_clopen_omegaKappaCover_refinement hκ S h𝒰
  have h𝒲_cov : IsKappaCover κ 𝒲 :=
    (mem_omegaKappaCoversAll_iff.mp (mem_omegaKappaCovers_iff.mp h𝒲).1).2
  let e : κ.ord.ToType ≃ 𝒲 := Classical.choice
    (Cardinal.eq.mp ((Cardinal.mk_ord_toType κ).trans (mem_omegaKappaCovers_iff.mp h𝒲).2.symm))
  let W : κ.ord.ToType → Set S := fun α ↦ (e α).val
  have hW_inj : Injective W := Subtype.val_injective.comp e.injective
  have hcard_s : ∀ s : S, #{α : κ.ord.ToType | s ∈ W α} = κ := fun s ↦ by
    refine le_antisymm ((Cardinal.mk_set_le _).trans_eq (Cardinal.mk_ord_toType κ)) ?_
    have hge := h𝒲_cov.card_containing_ge hκ.isRegular (A := {s})
      (by simpa using one_lt_aleph0.trans hκ.aleph0_lt)
    let g : {V ∈ 𝒲 | ({s} : Set S) ⊆ V} → {α : κ.ord.ToType | s ∈ W α} :=
      fun V ↦ ⟨e.symm ⟨V.val, V.property.1⟩, by simpa [W] using V.property.2 (Set.mem_singleton s)⟩
    have hg_inj : Injective g := fun V₁ V₂ h ↦ Subtype.ext <|
      congrArg (fun p : 𝒲 ↦ p.val) (e.symm.injective (congrArg Subtype.val h))
    exact hge.trans (Cardinal.mk_le_of_injective hg_inj)
  let f : S → {x : KappaPowerset κ | #x.toSet = κ} := fun s ↦
    ⟨KappaPowerset.ofSet {α : κ.ord.ToType | s ∈ W α}, hcard_s s⟩
  have := KappaPowerset.subtype_isPKappaSpace hκ.isRegular S
  have hf_cont : Continuous f :=
    continuous_indicator_largePowerset hκ.isRegular (fun α ↦ h𝒲_cl _ (e α).property) hcard_s
  have hA_cent : Cardinal.IsKappaCentered κ ((fun y ↦ y.val.toSet) '' Set.range f) := by
    refine (Cardinal.isKappaCentered_iff).mpr ⟨fun _ ⟨y, _, hEq⟩ ↦ hEq ▸
      Cardinal.mem_largeSubsets_iff.mpr y.property, fun B hBsub _ hBcard ↦
        le_antisymm ((Cardinal.mk_set_le _).trans_eq (Cardinal.mk_ord_toType κ)) ?_⟩
    choose sB hsB using (fun a : B ↦ let ⟨_, ⟨s, rfl⟩, hy⟩ := hBsub a.property; ⟨s, hy⟩ :
      ∀ a : B, ∃ s : S, (f s).val.toSet = a.val)
    let F : Set S := Set.range sB
    have hF_lt : #F < κ := Cardinal.mk_range_le.trans_lt hBcard
    have hge := h𝒲_cov.card_containing_ge hκ.isRegular hF_lt
    let g : {V ∈ 𝒲 | F ⊆ V} → ⋂₀ B := fun V ↦ ⟨e.symm ⟨V.val, V.property.1⟩, fun a haB ↦ by
      have h1 : sB ⟨a, haB⟩ ∈ W (e.symm ⟨V.val, V.property.1⟩) := by
        simpa [W] using V.property.2 (Set.mem_range_self ⟨a, haB⟩)
      have heq : (f (sB ⟨a, haB⟩)).val.toSet = a := hsB ⟨a, haB⟩
      rw [← heq]; exact h1⟩
    have hg_inj : Injective g := fun _ _ h ↦ Subtype.ext <|
      congrArg (fun p : 𝒲 ↦ p.val) (e.symm.injective (congrArg Subtype.val h))
    exact hge.trans (Cardinal.mk_le_of_injective hg_inj)
  obtain ⟨b, hb_large, hb_pi⟩ := hcent f hf_cont hA_cent
  let 𝒱' : Set (Set S) := W '' b
  have h𝒱'_sub : 𝒱' ⊆ 𝒲 := fun _ ⟨α, _, hα⟩ ↦ hα ▸ (e α).property
  have h𝒱'_gam : 𝒱' ∈ gammaKappaCovers κ S := by
    refine (mem_gammaKappaCovers_iff).mpr ⟨fun V hV ↦ (h𝒲_cl V (h𝒱'_sub hV)).isOpen,
      (isGammaKappaCover_iff).mpr ⟨by
        rw [Cardinal.mk_image_eq hW_inj, Cardinal.mem_largeSubsets_iff.mp hb_large], fun s ↦ ?_⟩⟩
    have hsub : {V ∈ 𝒱' | s ∉ V} ⊆ W '' (b \ (f s).val.toSet) := by
      rintro _ ⟨⟨α, hαb, rfl⟩, hs⟩; exact ⟨α, ⟨hαb, hs⟩, rfl⟩
    exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt (Cardinal.mk_image_le.trans_lt
      (Cardinal.subsetModSmall_iff.mp (hb_pi (f s).val.toSet ⟨f s, Set.mem_range_self s, rfl⟩)))
  exact gammaKappaCover_of_refines hκ.isRegular (mem_omegaKappaCoversAll_iff.mp h𝒰).1
    (isKappaCover_iff.mp (mem_omegaKappaCoversAll_iff.mp h𝒰).2).1 h𝒱'_gam
    fun V hV ↦ href V (h𝒱'_sub hV)

/-- Combinatorial characterization of $\gamma_\kappa$-spaces: for strongly inaccessible `κ`,
a subspace `S : Set (KappaPowerset κ)` is a $\gamma_\kappa$-space iff every continuous
`κ`-centered image of `S` in `{x : KappaPowerset κ | #x.toSet = κ}` has a `κ`-pseudointersection. -/
theorem isGammaKappaSpace_iff_forall_continuous_centered {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (S : Set (KappaPowerset κ)) :
    IsGammaKappaSpace κ S ↔
      ∀ f : S → {x : KappaPowerset κ | #x.toSet = κ},
        Continuous f →
        Cardinal.IsKappaCentered κ ((fun y ↦ y.val.toSet) '' Set.range f) →
        Cardinal.HasKappaPseudoIntersection κ ((fun y ↦ y.val.toSet) '' Set.range f) :=
  ⟨fun hG _ hf hc ↦ hasKappaPseudoIntersection_of_isGammaKappaSpace hκ hG hf hc,
    isGammaKappaSpace_of_forall_continuous_centered hκ⟩

/-- For strongly inaccessible `κ`, `nonKappaProp κ (fun S ↦ IsGammaKappaSpace κ S)` equals
`Cardinal.kappaPseudoIntersectionNumber κ`. -/
theorem nonKappaProp_isGammaKappaSpace_eq_kappaPseudoIntersectionNumber {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) :
    nonKappaProp κ (fun S ↦ IsGammaKappaSpace κ S) =
      Cardinal.kappaPseudoIntersectionNumber κ := by
  refine nonKappaProp_eq_of_witness (fun S hS ↦
    (isGammaKappaSpace_iff_forall_continuous_centered hκ S).mpr fun _ _ hc ↦
      Cardinal.hasKappaPseudoIntersection_of_card_lt_kappaPseudoIntersectionNumber hc
        ((Cardinal.mk_image_le.trans Cardinal.mk_range_le).trans_lt hS)) ?_
  obtain ⟨X₀, hX₀, _⟩ := Cardinal.exists_isKappaTower_of_isRegular hκ.isRegular hκ.aleph0_lt
  obtain ⟨A, hA_card, hA_cent, hA_npi⟩ := csInf_mem
    (⟨#X₀, X₀, rfl, hX₀.isKappaCentered, hX₀.not_hasKappaPseudoIntersection⟩ :
      {μ : Cardinal.{u} | ∃ A : Set (Set κ.ord.ToType), #A = μ ∧
        Cardinal.IsKappaCentered κ A ∧ ¬ Cardinal.HasKappaPseudoIntersection κ A}.Nonempty)
  obtain ⟨hS_card, f, hf_cont, hf_img⟩ :=
    exists_continuous_range_eq_of_subset_largeSubsets (Cardinal.isKappaCentered_iff.mp hA_cent).1
  refine ⟨KappaPowerset.ofSet '' A, hS_card.trans hA_card, fun hG ↦ hA_npi ?_⟩
  exact hf_img ▸ (isGammaKappaSpace_iff_forall_continuous_centered hκ _).mp hG f hf_cont
    (hf_img.symm ▸ hA_cent)

end GammaCharacterization

end Topology
