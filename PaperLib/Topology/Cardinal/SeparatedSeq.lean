module

public import PaperLib.Topology.Cardinal.Spread
public import PaperLib.Topology.Cardinal.Tightness
public import Mathlib.SetTheory.Cardinal.Regular

import Mathlib.Analysis.Real.Cardinality

/-!
# Hereditary Cardinal Invariants, Separated Sequences, and Erdős–Rado

This module develops embedding and homeomorphism monotonicity for $hd(X)$, $l(X)$, $hl(X)$, and
$nw(X)$; the Hajnal–Juhász separated-sequence characterizations of $hd(X)$ and $hl(X)$ together with
the separation-free bounds $s(X) \le hd(X)$ and $s(X) \le hl(X)$; union subadditivity of $s$, $hd$,
and $hl$ and the countable-power formula
$hd(\mathbb{N} \to Z) = \sup_{n \in \mathbb{N}} hd(\mathrm{Fin}\,n \to Z)$ for nonempty $T_1$
spaces; the two-color Erdős–Rado pair partition theorem `Cardinal.erdos_rado_pair_two`; and
concrete evaluations and counterexamples on $\mathbb{R}$.

## Main declarations

- `TopologicalSpace.hereditaryDensity_le_iff`, `TopologicalSpace.hereditaryLindelofDegree_le_iff`,
  `Topology.IsEmbedding.hereditaryDensity_le`, `Topology.IsEmbedding.hereditaryLindelofDegree_le`,
  `Homeomorph.lindelofDegree_eq`, `Homeomorph.hereditaryDensity_eq`,
  `Homeomorph.hereditaryLindelofDegree_eq`, `Homeomorph.networkWeight_eq`: embedding,
  homeomorphism, subspace, and weight APIs for $hd$, $l$, $hl$, and $nw$.
- `TopologicalSpace.topologicalSpread_le_hereditaryDensity`,
  `TopologicalSpace.topologicalSpread_le_hereditaryLindelofDegree`,
  `TopologicalSpace.card_le_hereditaryDensity_of_isLeftSeparatedSeq`,
  `TopologicalSpace.card_le_hereditaryLindelofDegree_of_isRightSeparatedSeq`,
  `TopologicalSpace.card_le_hereditaryLindelofDegree_of_isRightSeparatedSpace`,
  `TopologicalSpace.hereditaryDensity_eq_sSup_leftSeparatedSeq`,
  `TopologicalSpace.hereditaryLindelofDegree_eq_sSup_rightSeparatedSeq`: Hajnal–Juhász
  separated-sequence characterizations of $hd$ and $hl$ and spread bounds.
- `TopologicalSpace.topologicalSpread_iUnion_le`, `TopologicalSpace.hereditaryDensity_iUnion_le`,
  `TopologicalSpace.hereditaryLindelofDegree_iUnion_le`,
  `TopologicalSpace.hereditaryDensity_fun_nat_eq_iSup_fin`: union subadditivity and countable-power
  hereditary density.
- `Cardinal.erdos_rado_pair_two`, `TopologicalSpace.hereditaryDensity_real`,
  `TopologicalSpace.hereditaryLindelofDegree_real`,
  `TopologicalSpace.not_isRightSeparatedSpace_real`: Erdős–Rado pair partition theorem and
  concrete witnesses on $\mathbb{R}$.
-/

@[expose] public section

namespace TopologicalSpace

open PaperLib.TopologicalSpace

section HereditaryApi

open Cardinal Set Topology

universe u

/-- For any subspace $S \subseteq X$ of a topological space $X$, $d(S) \le hd(X)$. -/
theorem topologicalDensity_subtype_le_hereditaryDensity {X : Type u} [TopologicalSpace X]
    (S : Set X) : topologicalDensity ↥S ≤ hereditaryDensity X :=
  le_csSup (bddAbove_hereditaryDensity_range X) ⟨S, rfl⟩

/-- Threshold: $hd(X) \le \kappa$ iff every subspace $S \subseteq X$ has $d(S) \le \kappa$. -/
theorem hereditaryDensity_le_iff {X : Type u} [TopologicalSpace X] {κ : Cardinal.{u}} :
    hereditaryDensity X ≤ κ ↔ ∀ S : Set X, topologicalDensity ↥S ≤ κ := by
  rw [hereditaryDensity_def,
    csSup_le_iff (bddAbove_hereditaryDensity_range X) (Set.range_nonempty _)]
  exact ⟨fun h S ↦ h _ ⟨S, rfl⟩, by rintro h _ ⟨S, rfl⟩; exact h S⟩

/-- For any subspace $S \subseteq X$ of a topological space $X$, $l(S) \le hl(X)$. -/
theorem lindelofDegree_subtype_le_hereditaryLindelofDegree {X : Type u} [TopologicalSpace X]
    (S : Set X) : lindelofDegree ↥S ≤ hereditaryLindelofDegree X :=
  le_csSup (bddAbove_hereditaryLindelofDegree_range X) ⟨S, rfl⟩

/-- Threshold: $hl(X) \le \kappa$ iff every subspace $S \subseteq X$ has $l(S) \le \kappa$. -/
theorem hereditaryLindelofDegree_le_iff {X : Type u} [TopologicalSpace X] {κ : Cardinal.{u}} :
    hereditaryLindelofDegree X ≤ κ ↔ ∀ S : Set X, lindelofDegree ↥S ≤ κ := by
  rw [hereditaryLindelofDegree_def,
    csSup_le_iff (bddAbove_hereditaryLindelofDegree_range X) (Set.range_nonempty _)]
  exact ⟨fun h S ↦ h _ ⟨S, rfl⟩, by rintro h _ ⟨S, rfl⟩; exact h S⟩

private lemma lindelofDegree_le_of_homeomorph {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : lindelofDegree X ≤ lindelofDegree Y := by
  rw [lindelofDegree_le_iff]
  intro 𝒰 h𝒰
  obtain ⟨𝒱', h𝒱'sub, h𝒱'card, h𝒱'univ⟩ := lindelofDegree_spec (h𝒰.preimage e.symm.continuous)
  choose f hf𝒰 hfeq using fun V : 𝒱' ↦ h𝒱'sub V.property
  refine ⟨Set.range f, by rintro _ ⟨V, rfl⟩; exact hf𝒰 V,
    Cardinal.mk_range_le.trans h𝒱'card, ?_⟩
  ext x; simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
  obtain ⟨V, hV, hxV⟩ := Set.mem_sUnion.mp (h𝒱'univ.symm ▸ Set.mem_univ (e x))
  have hVeq : e.symm ⁻¹' f ⟨V, hV⟩ = V := hfeq ⟨V, hV⟩
  rw [← hVeq] at hxV
  exact ⟨f ⟨V, hV⟩, ⟨⟨V, hV⟩, rfl⟩, by simpa using hxV⟩

/-- Homeomorphic topological spaces in the same universe have equal Lindelöf degree. -/
theorem _root_.Homeomorph.lindelofDegree_eq {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : lindelofDegree X = lindelofDegree Y :=
  le_antisymm (lindelofDegree_le_of_homeomorph e) (lindelofDegree_le_of_homeomorph e.symm)

private noncomputable def isEmbeddingSubtypeHomeomorph {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsEmbedding f) (S : Set X) : ↥S ≃ₜ ↥(f '' S) :=
  (hf.comp IsEmbedding.subtypeVal).toHomeomorph.trans (Homeomorph.setCongr (by ext y; simp))

/-- Embedding monotonicity: $hd(X) \le hd(Y)$ for any topological embedding $f : X \to Y$. -/
theorem _root_.Topology.IsEmbedding.hereditaryDensity_le {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsEmbedding f) :
    hereditaryDensity X ≤ hereditaryDensity Y :=
  hereditaryDensity_le_iff.mpr fun S ↦
    (isEmbeddingSubtypeHomeomorph hf S).topologicalDensity_eq.trans_le
      (topologicalDensity_subtype_le_hereditaryDensity (f '' S))

/-- Embedding monotonicity: $hl(X) \le hl(Y)$ for any topological embedding $f : X \to Y$. -/
theorem _root_.Topology.IsEmbedding.hereditaryLindelofDegree_le {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsEmbedding f) :
    hereditaryLindelofDegree X ≤ hereditaryLindelofDegree Y :=
  hereditaryLindelofDegree_le_iff.mpr fun S ↦
    (isEmbeddingSubtypeHomeomorph hf S).lindelofDegree_eq.trans_le
      (lindelofDegree_subtype_le_hereditaryLindelofDegree (f '' S))

/-- Homeomorphic topological spaces in the same universe have equal hereditary Lindelöf degree. -/
theorem _root_.Homeomorph.hereditaryLindelofDegree_eq {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    hereditaryLindelofDegree X = hereditaryLindelofDegree Y :=
  le_antisymm e.isEmbedding.hereditaryLindelofDegree_le
    e.symm.isEmbedding.hereditaryLindelofDegree_le

/-- Homeomorphic topological spaces in the same universe have equal hereditary density. -/
theorem _root_.Homeomorph.hereditaryDensity_eq {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : hereditaryDensity X = hereditaryDensity Y :=
  le_antisymm e.isEmbedding.hereditaryDensity_le e.symm.isEmbedding.hereditaryDensity_le

private lemma networkWeight_le_of_homeomorph {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : networkWeight X ≤ networkWeight Y := by
  obtain ⟨𝒩, h𝒩, hcard⟩ := exists_isTopologicalNetwork_card_le Y
  exact (networkWeight_le_of_isTopologicalNetwork (e.symm.isTopologicalNetwork_image h𝒩)).trans
    (Cardinal.mk_image_le.trans hcard)

/-- Homeomorphic topological spaces in the same universe have equal network weight. -/
theorem _root_.Homeomorph.networkWeight_eq {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : networkWeight X = networkWeight Y :=
  le_antisymm (networkWeight_le_of_homeomorph e) (networkWeight_le_of_homeomorph e.symm)

/-- Subspace monotonicity of hereditary density: $hd(S) \le hd(X)$ for $S \subseteq X$. -/
theorem hereditaryDensity_subtype_le (X : Type u) [TopologicalSpace X] (S : Set X) :
    hereditaryDensity ↥S ≤ hereditaryDensity X :=
  IsEmbedding.subtypeVal.hereditaryDensity_le

/-- Subspace monotonicity of hereditary Lindelöf degree: $hl(S) \le hl(X)$ for $S \subseteq X$. -/
theorem hereditaryLindelofDegree_subtype_le (X : Type u) [TopologicalSpace X] (S : Set X) :
    hereditaryLindelofDegree ↥S ≤ hereditaryLindelofDegree X :=
  IsEmbedding.subtypeVal.hereditaryLindelofDegree_le

/-- For any topological space $X$, $hd(X) \le w(X)$. -/
theorem hereditaryDensity_le_topologicalWeight (X : Type u) [TopologicalSpace X] :
    hereditaryDensity X ≤ topologicalWeight X :=
  (hereditaryDensity_le_networkWeight X).trans (networkWeight_le_topologicalWeight X)

/-- For any topological space $X$, $hl(X) \le w(X)$. -/
theorem hereditaryLindelofDegree_le_topologicalWeight (X : Type u) [TopologicalSpace X] :
    hereditaryLindelofDegree X ≤ topologicalWeight X :=
  (hereditaryLindelofDegree_le_networkWeight X).trans (networkWeight_le_topologicalWeight X)

end HereditaryApi

section HajnalJuhasz

open Cardinal Ordinal Set Topology

universe u

/-- For any topological space $X$ without separation axioms, $s(X) \le hd(X)$. -/
theorem topologicalSpread_le_hereditaryDensity (X : Type u) [TopologicalSpace X] :
    topologicalSpread X ≤ hereditaryDensity X := topologicalSpread_le_iff.mpr fun S hS ↦ by
  obtain ⟨D, hDdense, hDcard⟩ := exists_dense_card_eq_topologicalDensity ↥S
  have hDuniv : D = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦
    let ⟨_, hyx, hyD⟩ := hDdense.inter_open_nonempty {x} (isOpen_discrete _) ⟨x, rfl⟩
    (Set.mem_singleton_iff.mp hyx) ▸ hyD
  exact (show #S ≤ topologicalDensity ↥S by rw [← hDcard, hDuniv, Cardinal.mk_univ]).trans
    (topologicalDensity_subtype_le_hereditaryDensity S)

/-- For any topological space $X$ without separation axioms, $s(X) \le hl(X)$. -/
theorem topologicalSpread_le_hereditaryLindelofDegree (X : Type u) [TopologicalSpace X] :
    topologicalSpread X ≤ hereditaryLindelofDegree X := topologicalSpread_le_iff.mpr fun S hS ↦ by
  let 𝒰 : Set (Set ↥S) := Set.range fun x : ↥S ↦ ({x} : Set ↥S)
  have h𝒰 : 𝒰.IsOpenCover := ⟨by rintro _ ⟨x, rfl⟩; exact isOpen_discrete _,
    by ext x; simp only [Set.mem_sUnion, Set.mem_univ, iff_true]; exact ⟨{x}, ⟨x, rfl⟩, rfl⟩⟩
  obtain ⟨𝒱, h𝒱sub, h𝒱card, h𝒱univ⟩ := lindelofDegree_spec h𝒰
  have hmem : ∀ x : ↥S, ({x} : Set ↥S) ∈ 𝒱 := fun x ↦ by
    obtain ⟨V, hV, hxV⟩ := Set.mem_sUnion.mp (h𝒱univ.symm ▸ Set.mem_univ x)
    obtain ⟨y, rfl⟩ := h𝒱sub hV
    exact (Set.mem_singleton_iff.mp hxV) ▸ hV
  exact ((Cardinal.mk_le_of_injective (f := fun x : ↥S ↦ (⟨{x}, hmem x⟩ : ↥𝒱))
    fun _ _ h ↦ Set.singleton_injective (congrArg Subtype.val h)).trans h𝒱card).trans
    (lindelofDegree_subtype_le_hereditaryLindelofDegree S)

/-- For any regular cardinal $\mu$ and arbitrary space $X$, if $X$ admits a left-separated sequence
indexed by $[0, \mathrm{ord}(\mu))$, then $\mu \le hd(X)$. -/
theorem le_hereditaryDensity_of_isLeftSeparatedSeq_Iio {X : Type u} [TopologicalSpace X]
    {μ : Cardinal.{u}} (hμ : μ.IsRegular) {x : Set.Iio μ.ord → X} (hx : IsLeftSeparatedSeq x) :
    μ ≤ hereditaryDensity X := by
  refine le_trans ?_ (topologicalDensity_subtype_le_hereditaryDensity (Set.range x))
  by_contra hlt; push Not at hlt
  obtain ⟨U, hU, hsep⟩ := hx
  obtain ⟨D, hDdense, hDcard⟩ := exists_dense_card_eq_topologicalDensity ↥(Set.range x)
  choose α hα using fun d : D ↦ d.val.property
  have hDlt : #D < μ.ord.cof := by rw [hDcard, hμ.cof_ord]; exact hlt
  let γ : Set.Iio μ.ord :=
    ⟨⨆ d : D, (α d).val + 1, Ordinal.iSup_add_one_lt_of_lt_cof hDlt fun d ↦ (α d).property⟩
  obtain ⟨y, hyU, hyD⟩ := hDdense.inter_open_nonempty (Subtype.val ⁻¹' U γ)
    ((hU γ).1.preimage continuous_subtypeVal) ⟨⟨x γ, ⟨γ, rfl⟩⟩, (hU γ).2⟩
  have hαlt : α ⟨y, hyD⟩ < γ := Ordinal.lt_iSup_add_one (fun d : D ↦ (α d).val) ⟨y, hyD⟩
  exact hsep hαlt ((hα ⟨y, hyD⟩).symm ▸ (hyU : y.val ∈ U γ))

/-- For any regular cardinal $\mu$ and arbitrary space $X$, if $X$ admits a right-separated sequence
indexed by $[0, \mathrm{ord}(\mu))$, then $\mu \le hl(X)$. -/
theorem le_hereditaryLindelofDegree_of_isRightSeparatedSeq_Iio {X : Type u} [TopologicalSpace X]
    {μ : Cardinal.{u}} (hμ : μ.IsRegular) {x : Set.Iio μ.ord → X} (hx : IsRightSeparatedSeq x) :
    μ ≤ hereditaryLindelofDegree X := by
  refine le_trans ?_ (lindelofDegree_subtype_le_hereditaryLindelofDegree (Set.range x))
  by_contra hlt; push Not at hlt
  obtain ⟨U, hU, hsep⟩ := hx
  let 𝒰 : Set (Set ↥(Set.range x)) := Set.range fun α : Set.Iio μ.ord ↦ Subtype.val ⁻¹' U α
  have h𝒰 : 𝒰.IsOpenCover := ⟨by rintro _ ⟨α, rfl⟩; exact (hU α).1.preimage continuous_subtypeVal,
    by ext ⟨_, α, rfl⟩; simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
       exact ⟨Subtype.val ⁻¹' U α, ⟨α, rfl⟩, (hU α).2⟩⟩
  obtain ⟨𝒱, h𝒱sub, h𝒱card, h𝒱univ⟩ := lindelofDegree_spec h𝒰
  choose α hα using fun V : 𝒱 ↦ h𝒱sub V.property
  have h𝒱lt : #𝒱 < μ.ord.cof := by rw [hμ.cof_ord]; exact h𝒱card.trans_lt hlt
  let γ : Set.Iio μ.ord :=
    ⟨⨆ V : 𝒱, (α V).val + 1, Ordinal.iSup_add_one_lt_of_lt_cof h𝒱lt fun V ↦ (α V).property⟩
  obtain ⟨V, hV, hxV⟩ := Set.mem_sUnion.mp
    (h𝒱univ.symm ▸ Set.mem_univ (⟨x γ, ⟨γ, rfl⟩⟩ : ↥(Set.range x)))
  have hVeq : (Subtype.val ⁻¹' U (α ⟨V, hV⟩) : Set ↥(Set.range x)) = V := hα ⟨V, hV⟩
  rw [← hVeq] at hxV
  exact hsep (Ordinal.lt_iSup_add_one (fun W : 𝒱 ↦ (α W).val) ⟨V, hV⟩) hxV

private lemma exists_strictMono_Iio_ord_of_le_card {ι : Type u} [LinearOrder ι] [WellFoundedLT ι]
    {μ : Cardinal.{u}} (hμ : μ ≤ #ι) : ∃ g : Set.Iio μ.ord → ι, StrictMono g := by
  have hord : μ.ord ≤ Ordinal.type ((· < ·) : ι → ι → Prop) :=
    (Cardinal.ord_le_ord.mpr hμ).trans
      ((Ordinal.card_type ((· < ·) : ι → ι → Prop)).symm ▸ Cardinal.ord_card_le _)
  let e := Ordinal.enum ((· < ·) : ι → ι → Prop)
  exact ⟨fun α ↦ e ⟨α.val, lt_of_lt_of_le α.property hord⟩, fun _ _ hlt ↦ e.map_rel_iff.mpr hlt⟩

private lemma card_le_of_regular_le {ι : Type u} {κ : Cardinal.{u}}
    (hinf : Cardinal.aleph0 ≤ #ι) (hreg : ∀ μ : Cardinal.{u}, μ.IsRegular → μ ≤ #ι → μ ≤ κ) :
    #ι ≤ κ := by
  by_contra hlt; push Not at hlt
  by_cases hκ : κ < Cardinal.aleph0
  · exact not_le_of_gt hκ (hreg Cardinal.aleph0 Cardinal.isRegular_aleph0 hinf)
  · push Not at hκ
    exact not_le_of_gt (Order.lt_succ κ)
      (hreg (Order.succ κ) (Cardinal.isRegular_succ hκ) (Order.succ_le_of_lt hlt))

private lemma card_le_hereditaryLindelofDegree_of_isRightSeparatedSeq_of_aleph0_le {ι X : Type u}
    [LinearOrder ι] [WellFoundedLT ι] [TopologicalSpace X] {x : ι → X}
    (hx : IsRightSeparatedSeq x) (hinf : Cardinal.aleph0 ≤ #ι) :
    #ι ≤ hereditaryLindelofDegree X :=
  card_le_of_regular_le hinf fun _ hμ hle ↦
    let ⟨_, hg⟩ := exists_strictMono_Iio_ord_of_le_card hle
    le_hereditaryLindelofDegree_of_isRightSeparatedSeq_Iio hμ (hx.comp_strictMono hg)

private lemma card_le_topologicalSpread_of_finite_injective {ι X : Type u} [TopologicalSpace X]
    [T1Space X] {x : ι → X} (hfin : ¬ Cardinal.aleph0 ≤ #ι) (hinj : Function.Injective x) :
    #ι ≤ topologicalSpread X := by
  have : Finite ι := mk_lt_aleph0_iff.mp (lt_of_not_ge hfin)
  have hRfin : Finite ↥(Set.range x) := (Set.finite_range x).to_subtype
  rw [← Cardinal.mk_range_eq x hinj]
  exact card_le_topologicalSpread_of_discreteTopology (@Finite.instDiscreteTopology _ _ _ hRfin)

/-- In a $T_1$ topological space $X$, every well-ordered left-separated sequence
$(x_i)_{i \in \iota}$ satisfies $\#\iota \le hd(X)$. -/
theorem card_le_hereditaryDensity_of_isLeftSeparatedSeq {ι X : Type u} [LinearOrder ι]
    [WellFoundedLT ι] [TopologicalSpace X] [T1Space X] {x : ι → X} (hx : IsLeftSeparatedSeq x) :
    #ι ≤ hereditaryDensity X := by
  by_cases hinf : Cardinal.aleph0 ≤ #ι
  · exact card_le_of_regular_le hinf fun _ hμ hle ↦
      let ⟨_, hg⟩ := exists_strictMono_Iio_ord_of_le_card hle
      le_hereditaryDensity_of_isLeftSeparatedSeq_Iio hμ (hx.comp_strictMono hg)
  · exact (card_le_topologicalSpread_of_finite_injective hinf hx.injective).trans
      (topologicalSpread_le_hereditaryDensity X)

/-- In a $T_1$ topological space $X$, every well-ordered right-separated sequence
$(x_i)_{i \in \iota}$ satisfies $\#\iota \le hl(X)$. -/
theorem card_le_hereditaryLindelofDegree_of_isRightSeparatedSeq {ι X : Type u} [LinearOrder ι]
    [WellFoundedLT ι] [TopologicalSpace X] [T1Space X] {x : ι → X} (hx : IsRightSeparatedSeq x) :
    #ι ≤ hereditaryLindelofDegree X := by
  by_cases hinf : Cardinal.aleph0 ≤ #ι
  · exact card_le_hereditaryLindelofDegree_of_isRightSeparatedSeq_of_aleph0_le hx hinf
  · exact (card_le_topologicalSpread_of_finite_injective hinf hx.injective).trans
      (topologicalSpread_le_hereditaryLindelofDegree X)

/-- Every $T_1$ right-separated topological space $X$ satisfies $\#X \le hl(X)$. -/
theorem card_le_hereditaryLindelofDegree_of_isRightSeparatedSpace {X : Type u} [TopologicalSpace X]
    [T1Space X] (h : IsRightSeparatedSpace X) : #X ≤ hereditaryLindelofDegree X := by
  obtain ⟨α, e, ho⟩ := h
  have hseq : IsRightSeparatedSeq e :=
    ⟨fun b ↦ e '' Set.Iic b, fun b ↦ ⟨ho b, ⟨b, Set.mem_Iic.mpr le_rfl, rfl⟩⟩,
      fun _ _ hab ⟨_, hca, heq⟩ ↦ not_lt_of_ge hca (e.injective heq ▸ hab)⟩
  rw [← Cardinal.mk_congr e]
  exact card_le_hereditaryLindelofDegree_of_isRightSeparatedSeq hseq

private lemma mk_range_lt_succ_ord_le {κ : Cardinal.{u}} {S : Type u}
    (α : Set.Iio (Order.succ κ).ord) (f : ∀ β : Set.Iio (Order.succ κ).ord, β < α → S) :
    #(Set.range fun p : {β : Set.Iio (Order.succ κ).ord // β < α} ↦ f p.val p.property) ≤ κ := by
  have hinj : Function.Injective (fun p : {β : Set.Iio (Order.succ κ).ord // β < α} ↦
      (⟨p.val.val, p.property⟩ : Set.Iio α.val)) :=
    fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun q : Set.Iio α.val ↦ q.val) h))
  have hdom : #{β : Set.Iio (Order.succ κ).ord // β < α} ≤ Cardinal.lift.{u + 1} κ :=
    (Cardinal.mk_le_of_injective hinj).trans <| (Ordinal.cardinalMk_Iio α.val).trans_le <|
      Cardinal.lift_le.mpr (Order.lt_succ_iff.mp (Cardinal.lt_ord.mp α.property))
  have hrng := Cardinal.mk_range_le_lift
    (f := fun p : {β : Set.Iio (Order.succ κ).ord // β < α} ↦ f p.val p.property)
  exact Cardinal.lift_le.mp (hrng.trans
    ((Cardinal.lift_le.{u}.mpr hdom).trans_eq (Cardinal.lift_lift κ)))

/-- If $\kappa < hd(X)$ in a topological space $X$, then $X$ admits a left-separated sequence
indexed by $[0, \mathrm{ord}(\kappa^+))$. -/
theorem exists_isLeftSeparatedSeq_succ_of_lt_hereditaryDensity {X : Type u} [TopologicalSpace X]
    {κ : Cardinal.{u}} (hκ : κ < hereditaryDensity X) :
    ∃ x : Set.Iio (Order.succ κ).ord → X, IsLeftSeparatedSeq x := by
  have hnotle : ¬ hereditaryDensity X ≤ κ := not_le_of_gt hκ
  rw [hereditaryDensity_le_iff] at hnotle; push Not at hnotle
  obtain ⟨S, hS⟩ := hnotle
  classical
  have hstep : ∀ (α : Set.Iio (Order.succ κ).ord)
      (f : ∀ β : Set.Iio (Order.succ κ).ord, β < α → ↥S),
      ∃ y : ↥S, y ∉ closure (Set.range fun p : {β : Set.Iio (Order.succ κ).ord // β < α} ↦
        f p.val p.property) := fun α f ↦ by
    by_contra hall; push Not at hall
    exact not_le_of_gt hS
      ((topologicalDensity_le_card_of_dense hall).trans (mk_range_lt_succ_ord_le α f))
  let g : Set.Iio (Order.succ κ).ord → ↥S := wellFounded_lt.fix fun α f ↦ (hstep α f).choose
  have hg : IsLeftSeparatedSeq g := isLeftSeparatedSeq_iff_notMem_closure_Iio.mpr fun α ↦ by
    have hmem : g α ∉ closure (Set.range fun p : {β : Set.Iio (Order.succ κ).ord // β < α} ↦
        g p.val) := by
      rw [show g α = (hstep α fun β _ ↦ g β).choose from WellFounded.fix_eq _ _ α]
      exact (hstep α fun β _ ↦ g β).choose_spec
    have heq : g '' Set.Iio α =
        Set.range fun p : {β : Set.Iio (Order.succ κ).ord // β < α} ↦ g p.val := by
      ext y; simp only [Set.mem_image, Set.mem_Iio, Set.mem_range, Subtype.exists, exists_prop]
    exact heq ▸ hmem
  exact ⟨Subtype.val ∘ g, hg.comp_subtypeVal⟩

/-- If $\kappa < hl(X)$ in a topological space $X$, then $X$ admits a right-separated sequence
indexed by $[0, \mathrm{ord}(\kappa^+))$. -/
theorem exists_isRightSeparatedSeq_succ_of_lt_hereditaryLindelofDegree {X : Type u}
    [TopologicalSpace X] {κ : Cardinal.{u}} (hκ : κ < hereditaryLindelofDegree X) :
    ∃ x : Set.Iio (Order.succ κ).ord → X, IsRightSeparatedSeq x := by
  have hnotle : ¬ hereditaryLindelofDegree X ≤ κ := not_le_of_gt hκ
  rw [hereditaryLindelofDegree_le_iff] at hnotle; push Not at hnotle
  obtain ⟨S, hS⟩ := hnotle
  have hS' : ¬ lindelofDegree ↥S ≤ κ := not_le_of_gt hS
  rw [lindelofDegree_le_iff] at hS'; push Not at hS'
  obtain ⟨𝒰, h𝒰, hno⟩ := hS'
  classical
  have hstep : ∀ (α : Set.Iio (Order.succ κ).ord)
      (f : ∀ β : Set.Iio (Order.succ κ).ord, β < α → ↥S × ↥𝒰),
      ∃ p : ↥S × ↥𝒰, p.1 ∈ p.2.val ∧ ∀ (β : Set.Iio (Order.succ κ).ord) (h : β < α),
        p.1 ∉ (f β h).2.val := fun α f ↦ by
    let 𝒱 : Set (Set ↥S) :=
      Set.range fun p : {β : Set.Iio (Order.succ κ).ord // β < α} ↦ (f p.val p.property).2.val
    have hne : ⋃₀ 𝒱 ≠ Set.univ :=
        hno 𝒱 (by rintro _ ⟨p, rfl⟩; exact (f p.val p.property).2.property)
      (mk_range_lt_succ_ord_le α fun β h ↦ (f β h).2.val)
    have hy : ∃ y : ↥S, y ∉ ⋃₀ 𝒱 := by
      by_contra hall; push Not at hall; exact hne (Set.eq_univ_iff_forall.mpr hall)
    obtain ⟨y, hy⟩ := hy
    obtain ⟨U, hU, hyU⟩ := h𝒰.exists_mem y
    exact ⟨(y, ⟨U, hU⟩), hyU, fun β hβ hyβ ↦ hy ⟨(f β hβ).2.val, ⟨⟨β, hβ⟩, rfl⟩, hyβ⟩⟩
  let p : Set.Iio (Order.succ κ).ord → ↥S × ↥𝒰 := wellFounded_lt.fix fun α f ↦ (hstep α f).choose
  have hp : ∀ α, (p α).1 ∈ (p α).2.val ∧ ∀ β < α, (p α).1 ∉ (p β).2.val := fun α ↦ by
    rw [show p α = (hstep α fun β _ ↦ p β).choose from WellFounded.fix_eq _ _ α]
    exact (hstep α fun β _ ↦ p β).choose_spec
  exact ⟨Subtype.val ∘ fun α ↦ (p α).1,
    IsRightSeparatedSeq.comp_subtypeVal
      ⟨fun α ↦ (p α).2.val, fun α ↦ ⟨h𝒰.isOpen (p α).2.property, (hp α).1⟩, fun β α hlt ↦
          (hp α).2 β hlt⟩⟩

private lemma eq_sSup_of_le_and_succ_mem {c : Cardinal.{u}} {S : Set Cardinal.{u}}
    (hne : S.Nonempty) (hle : ∀ μ ∈ S, μ ≤ c) (hsucc : ∀ κ < c, Order.succ κ ∈ S) :
    c = sSup S := by
  refine le_antisymm ?_ (csSup_le hne hle)
  by_contra hlt; push Not at hlt
  exact not_le_of_gt (Order.lt_succ (sSup S)) (le_csSup ⟨c, hle⟩ (hsucc (sSup S) hlt))

private lemma isEmpty_Iio_zero_ord : IsEmpty (Set.Iio (0 : Cardinal.{u}).ord) :=
  ⟨fun α ↦ by simpa using α.property⟩

/-- In a $T_1$ topological space $X$, the hereditary density $hd(X)$ equals the supremum of
$\#\iota$ over all well-ordered left-separated sequences $(x_i)_{i \in \iota}$ in $X$. -/
theorem hereditaryDensity_eq_sSup_leftSeparatedSeq (X : Type u) [TopologicalSpace X] [T1Space X] :
    hereditaryDensity X = sSup {#ι | (ι : Type u) (_ : LinearOrder ι) (_ : WellFoundedLT ι)
      (_ : ∃ x : ι → X, IsLeftSeparatedSeq x)} := by
  refine eq_sSup_of_le_and_succ_mem
    ⟨#PEmpty.{u + 1}, PEmpty.{u + 1}, inferInstance, inferInstance,
      ⟨PEmpty.elim, ⟨PEmpty.elim, fun i ↦ PEmpty.elim i, fun i ↦ PEmpty.elim i⟩⟩, rfl⟩
    (by rintro _ ⟨ι, _, _, ⟨x, hx⟩, rfl⟩; exact card_le_hereditaryDensity_of_isLeftSeparatedSeq hx)
    fun κ hκ ↦ ?_
  obtain ⟨x, hx⟩ := exists_isLeftSeparatedSeq_succ_of_lt_hereditaryDensity hκ
  let e := (Ordinal.ToType.mk (o := (Order.succ κ).ord)).symm
  exact ⟨(Order.succ κ).ord.ToType, inferInstance, inferInstance,
    ⟨x ∘ e, hx.comp_strictMono e.strictMono⟩, Cardinal.mk_ord_toType _⟩

/-- In a $T_1$ topological space $X$, the hereditary density $hd(X)$ equals the supremum of
cardinals $\mu$ for which $X$ admits a left-separated sequence indexed by
$[0, \mathrm{ord}(\mu))$. -/
theorem hereditaryDensity_eq_sSup_leftSeparatedSeq_ord (X : Type u) [TopologicalSpace X]
    [T1Space X] :
    hereditaryDensity X = sSup {μ : Cardinal.{u} |
      ∃ x : Set.Iio μ.ord → X, IsLeftSeparatedSeq x} := by
  have := isEmpty_Iio_zero_ord.{u}
  refine eq_sSup_of_le_and_succ_mem
    ⟨0, ⟨isEmptyElim, ⟨isEmptyElim, isEmptyElim, fun i ↦ isEmptyElim i⟩⟩⟩
    ?_ fun κ hκ ↦ exists_isLeftSeparatedSeq_succ_of_lt_hereditaryDensity hκ
  rintro μ ⟨x, hx⟩
  let e := (Ordinal.ToType.mk (o := μ.ord)).symm
  simpa [Cardinal.mk_ord_toType] using
    card_le_hereditaryDensity_of_isLeftSeparatedSeq (hx.comp_strictMono e.strictMono)

/-- In a $T_1$ topological space $X$, the hereditary Lindelöf degree $hl(X)$ equals the supremum
of $\#\iota$ over all well-ordered right-separated sequences $(x_i)_{i \in \iota}$ in $X$. -/
theorem hereditaryLindelofDegree_eq_sSup_rightSeparatedSeq (X : Type u) [TopologicalSpace X]
    [T1Space X] :
    hereditaryLindelofDegree X = sSup {#ι | (ι : Type u) (_ : LinearOrder ι) (_ : WellFoundedLT ι)
      (_ : ∃ x : ι → X, IsRightSeparatedSeq x)} := by
  refine eq_sSup_of_le_and_succ_mem
    ⟨#PEmpty.{u + 1}, PEmpty.{u + 1}, inferInstance, inferInstance,
      ⟨PEmpty.elim, ⟨PEmpty.elim, fun i ↦ PEmpty.elim i, fun i ↦ PEmpty.elim i⟩⟩, rfl⟩
    (by rintro _ ⟨ι, _, _, ⟨x, hx⟩, rfl⟩
        exact card_le_hereditaryLindelofDegree_of_isRightSeparatedSeq hx)
    fun κ hκ ↦ ?_
  obtain ⟨x, hx⟩ := exists_isRightSeparatedSeq_succ_of_lt_hereditaryLindelofDegree hκ
  let e := (Ordinal.ToType.mk (o := (Order.succ κ).ord)).symm
  exact ⟨(Order.succ κ).ord.ToType, inferInstance, inferInstance,
    ⟨x ∘ e, hx.comp_strictMono e.strictMono⟩, Cardinal.mk_ord_toType _⟩

/-- In a $T_1$ topological space $X$, the hereditary Lindelöf degree $hl(X)$ equals the supremum
of cardinals $\mu$ for which $X$ admits a right-separated sequence indexed by
$[0, \mathrm{ord}(\mu))$. -/
theorem hereditaryLindelofDegree_eq_sSup_rightSeparatedSeq_ord (X : Type u) [TopologicalSpace X]
    [T1Space X] :
    hereditaryLindelofDegree X = sSup {μ : Cardinal.{u} |
      ∃ x : Set.Iio μ.ord → X, IsRightSeparatedSeq x} := by
  have := isEmpty_Iio_zero_ord.{u}
  refine eq_sSup_of_le_and_succ_mem
    ⟨0, ⟨isEmptyElim, ⟨isEmptyElim, isEmptyElim, fun i ↦ isEmptyElim i⟩⟩⟩
    ?_ fun κ hκ ↦ exists_isRightSeparatedSeq_succ_of_lt_hereditaryLindelofDegree hκ
  rintro μ ⟨x, hx⟩
  let e := (Ordinal.ToType.mk (o := μ.ord)).symm
  simpa [Cardinal.mk_ord_toType] using
    card_le_hereditaryLindelofDegree_of_isRightSeparatedSeq (hx.comp_strictMono e.strictMono)

end HajnalJuhasz

section UnionsAndCountablePowers

open Cardinal Ordinal Set Topology

universe u v

private lemma lift_card_le_mul_iSup_of_sum_le {ι : Type v} {c : Cardinal.{u}}
    {f g : ι → Cardinal.{u}} (hsum : Cardinal.lift.{v} c ≤ Cardinal.sum f)
    (hfg : ∀ i, f i ≤ g i) (hbdd : BddAbove (Set.range g)) :
    Cardinal.lift.{v} c ≤ Cardinal.lift.{u} #ι * Cardinal.lift.{v} (⨆ i, g i) := by
  have h1 : Cardinal.sum f ≤ Cardinal.lift.{u} #ι * ⨆ i : ι, Cardinal.lift.{v} (f i) := by
    simpa [Cardinal.lift_umax] using Cardinal.sum_le_lift_mk_mul_iSup_lift f
  have h2 : ⨆ i : ι, Cardinal.lift.{v} (f i) ≤ Cardinal.lift.{v} (⨆ i, g i) :=
    ciSup_le' fun i ↦ Cardinal.lift_le.mpr ((hfg i).trans (le_ciSup hbdd i))
  exact hsum.trans (h1.trans (mul_le_mul_right h2 _))

private def iUnionSlice {ι : Type v} {X : Type u} (A : ι → Set X) (S : Set ↥(⋃ i, A i))
    (i : ι) : Set ↥(A i) :=
  {y : ↥(A i) | (⟨y.val, Set.mem_iUnion.mpr ⟨i, y.property⟩⟩ : ↥(⋃ j, A j)) ∈ S}

private def iUnionSliceIncl {ι : Type v} {X : Type u} {A : ι → Set X} {S : Set ↥(⋃ i, A i)}
    (i : ι) : ↥(iUnionSlice A S i) → ↥S :=
  fun y ↦ ⟨⟨y.val.val, Set.mem_iUnion.mpr ⟨i, y.val.property⟩⟩, y.property⟩

private lemma isEmbedding_iUnionSliceIncl {ι : Type v} {X : Type u} [TopologicalSpace X]
    {A : ι → Set X} {S : Set ↥(⋃ i, A i)} (i : ι) :
    IsEmbedding (iUnionSliceIncl (A := A) (S := S) i) := by
  have hcont : Continuous (iUnionSliceIncl (A := A) (S := S) i) :=
    ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _).subtype_mk _
  have hind : IsInducing (iUnionSliceIncl (A := A) (S := S) i) :=
    IsInducing.of_comp hcont (continuous_subtypeVal.comp continuous_subtypeVal)
      (show IsInducing ((Subtype.val : ↥(A i) → X) ∘ Subtype.val : ↥(iUnionSlice A S i) → X) from
        IsInducing.subtypeVal.comp IsInducing.subtypeVal)
  exact ⟨hind, fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : ↥S ↦ z.val.val) h))⟩

private lemma topologicalSpread_iUnion_bound {ι : Type v} {X : Type u} [TopologicalSpace X]
    (A : ι → Set X) (S : Set ↥(⋃ i, A i)) (hS : DiscreteTopology ↥S) :
    Cardinal.lift.{v} #S ≤
      Cardinal.lift.{u} #ι * Cardinal.lift.{v} (⨆ i, topologicalSpread ↥(A i)) := by
  choose idx hidx using fun s : ↥S ↦ Set.mem_iUnion.mp s.val.property
  let φ : ↥S → Σ i : ι, ↥(iUnionSlice A S i) := fun s ↦ ⟨idx s, ⟨⟨s.val.val, hidx s⟩, s.property⟩⟩
  have hφinj : Function.Injective φ := fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun p : Σ i : ι, ↥(iUnionSlice A S i) ↦ p.2.val.val) h))
  have hcard : Cardinal.lift.{v} #S ≤ Cardinal.sum (fun i : ι ↦ #(iUnionSlice A S i)) := by
    rw [← Cardinal.mk_sigma]
    exact Cardinal.mk_le_of_injective (f := fun s : ULift.{v} ↥S ↦ φ s.down)
      (fun _ _ h ↦ ULift.ext (hφinj h))
  exact lift_card_le_mul_iSup_of_sum_le hcard
    (fun i ↦ card_le_topologicalSpread_of_discreteTopology
      (isEmbedding_iUnionSliceIncl i).discreteTopology)
    ⟨topologicalSpread X, by rintro _ ⟨i, rfl⟩; exact topologicalSpread_subtype_le X (A i)⟩

/-- Union subadditivity of spread: for any family $(A_i)_{i \in \iota}$ of subsets of a topological
space $X$, $s(\bigcup_{i \in \iota} A_i) \le \#\iota \cdot \sup_{i \in \iota} s(A_i)$. -/
theorem topologicalSpread_iUnion_le {ι X : Type u} [TopologicalSpace X] (A : ι → Set X) :
    topologicalSpread ↥(⋃ i, A i) ≤ #ι * ⨆ i, topologicalSpread ↥(A i) :=
  topologicalSpread_le_iff.mpr fun S hS ↦ by simpa using topologicalSpread_iUnion_bound A S hS

/-- Countable union subadditivity of spread: for any sequence $(A_n)_{n \in \mathbb{N}}$ of subsets
of $X$, $s(\bigcup_{n \in \mathbb{N}} A_n) \le \aleph_0 \cdot \sup_{n \in \mathbb{N}} s(A_n)$. -/
theorem topologicalSpread_iUnion_nat_le {X : Type u} [TopologicalSpace X] (A : ℕ → Set X) :
    topologicalSpread ↥(⋃ n, A n) ≤ Cardinal.aleph0 * ⨆ n, topologicalSpread ↥(A n) :=
  topologicalSpread_le_iff.mpr fun S hS ↦ by simpa using topologicalSpread_iUnion_bound A S hS

private lemma lift_card_iUnion_range_le_sum {ι : Type v} {α : Type u} {β : ι → Type u}
    (f : ∀ i : ι, β i → α) :
    Cardinal.lift.{v} #(⋃ i : ι, Set.range (f i) : Set α) ≤ Cardinal.sum (fun i : ι ↦ #(β i)) := by
  rw [← Cardinal.mk_sigma]
  refine Cardinal.mk_le_of_surjective
    (f := fun p : Σ i : ι, β i ↦ ULift.up.{v} (⟨f p.1 p.2, Set.mem_iUnion.mpr ⟨p.1, ⟨p.2, rfl⟩⟩⟩ :
      ↥(⋃ i : ι, Set.range (f i)))) ?_
  rintro ⟨⟨a, ha⟩⟩
  obtain ⟨i, b, rfl⟩ := Set.mem_iUnion.mp ha
  exact ⟨⟨i, b⟩, rfl⟩

private lemma hereditaryDensity_iUnion_bound {ι : Type v} {X : Type u} [TopologicalSpace X]
    (A : ι → Set X) (S : Set ↥(⋃ i, A i)) :
    Cardinal.lift.{v} (topologicalDensity ↥S) ≤
      Cardinal.lift.{u} #ι * Cardinal.lift.{v} (⨆ i, hereditaryDensity ↥(A i)) := by
  choose D hDdense hDcard using fun i : ι ↦
    exists_dense_card_eq_topologicalDensity ↥(iUnionSlice A S i)
  let f : ∀ i : ι, ↥(D i) → ↥S := fun i z ↦ iUnionSliceIncl i z.val
  have hDtot : Dense (⋃ i : ι, Set.range (f i)) := dense_iff_inter_open.mpr fun U hUo ⟨s, hsU⟩ ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp s.val.property
    obtain ⟨z, hzU, hzD⟩ := (hDdense i).inter_open_nonempty (iUnionSliceIncl i ⁻¹' U)
      (hUo.preimage (isEmbedding_iUnionSliceIncl i).continuous) ⟨⟨⟨s.val.val, hi⟩, s.property⟩, hsU⟩
    exact ⟨f i ⟨z, hzD⟩, hzU, Set.mem_iUnion.mpr ⟨i, ⟨⟨z, hzD⟩, rfl⟩⟩⟩
  exact (Cardinal.lift_le.mpr (topologicalDensity_le_card_of_dense hDtot)).trans <|
    lift_card_le_mul_iSup_of_sum_le (lift_card_iUnion_range_le_sum f)
      (fun i ↦ hDcard i ▸ topologicalDensity_subtype_le_hereditaryDensity (iUnionSlice A S i))
      ⟨hereditaryDensity X, by rintro _ ⟨i, rfl⟩; exact hereditaryDensity_subtype_le X (A i)⟩

/-- Union subadditivity of hereditary density:
$hd(\bigcup_{i \in \iota} A_i) \le \#\iota \cdot \sup_{i \in \iota} hd(A_i)$. -/
theorem hereditaryDensity_iUnion_le {ι X : Type u} [TopologicalSpace X] (A : ι → Set X) :
    hereditaryDensity ↥(⋃ i, A i) ≤ #ι * ⨆ i, hereditaryDensity ↥(A i) :=
  hereditaryDensity_le_iff.mpr fun S ↦ by simpa using hereditaryDensity_iUnion_bound A S

/-- Countable union subadditivity of hereditary density:
$hd(\bigcup_{n \in \mathbb{N}} A_n) \le \aleph_0 \cdot \sup_{n \in \mathbb{N}} hd(A_n)$. -/
theorem hereditaryDensity_iUnion_nat_le {X : Type u} [TopologicalSpace X] (A : ℕ → Set X) :
    hereditaryDensity ↥(⋃ n, A n) ≤ Cardinal.aleph0 * ⨆ n, hereditaryDensity ↥(A n) :=
  hereditaryDensity_le_iff.mpr fun S ↦ by simpa using hereditaryDensity_iUnion_bound A S

private lemma hereditaryLindelofDegree_iUnion_bound {ι : Type v} {X : Type u} [TopologicalSpace X]
    (A : ι → Set X) (S : Set ↥(⋃ i, A i)) {𝒰 : Set (Set ↥S)} (h𝒰 : 𝒰.IsOpenCover) :
    ∃ 𝒱 : Set (Set ↥S), 𝒱 ⊆ 𝒰 ∧
      Cardinal.lift.{v} #𝒱 ≤
        Cardinal.lift.{u} #ι * Cardinal.lift.{v} (⨆ i, hereditaryLindelofDegree ↥(A i)) ∧
      ⋃₀ 𝒱 = Set.univ := by
  choose 𝒱 h𝒱sub h𝒱card h𝒱univ using fun i : ι ↦
    lindelofDegree_spec (h𝒰.preimage (isEmbedding_iUnionSliceIncl (A := A) (S := S) i).continuous)
  choose φ hφ𝒰 hφeq using fun (i : ι) (V : ↥(𝒱 i)) ↦ h𝒱sub i V.property
  refine ⟨⋃ i : ι, Set.range (φ i),
    by rintro U hU; obtain ⟨i, V, rfl⟩ := Set.mem_iUnion.mp hU; exact hφ𝒰 i V,
    lift_card_le_mul_iSup_of_sum_le (lift_card_iUnion_range_le_sum φ)
      (fun i ↦ (h𝒱card i).trans
        (lindelofDegree_subtype_le_hereditaryLindelofDegree (iUnionSlice A S i)))
      ⟨hereditaryLindelofDegree X,
        by rintro _ ⟨i, rfl⟩; exact hereditaryLindelofDegree_subtype_le X (A i)⟩, ?_⟩
  ext s; simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp s.val.property
  obtain ⟨V, hV, hyV⟩ := Set.mem_sUnion.mp
    ((h𝒱univ i).symm ▸ Set.mem_univ (⟨⟨s.val.val, hi⟩, s.property⟩ : ↥(iUnionSlice A S i)))
  have hVeq : iUnionSliceIncl (A := A) (S := S) i ⁻¹' φ i ⟨V, hV⟩ = V := hφeq i ⟨V, hV⟩
  rw [← hVeq] at hyV
  exact ⟨φ i ⟨V, hV⟩, Set.mem_iUnion.mpr ⟨i, ⟨⟨V, hV⟩, rfl⟩⟩, hyV⟩

/-- Union subadditivity of hereditary Lindelöf degree:
$hl(\bigcup_{i \in \iota} A_i) \le \#\iota \cdot \sup_{i \in \iota} hl(A_i)$. -/
theorem hereditaryLindelofDegree_iUnion_le {ι X : Type u} [TopologicalSpace X] (A : ι → Set X) :
    hereditaryLindelofDegree ↥(⋃ i, A i) ≤ #ι * ⨆ i, hereditaryLindelofDegree ↥(A i) :=
  hereditaryLindelofDegree_le_iff.mpr fun S ↦ lindelofDegree_le_iff.mpr fun _ h𝒰 ↦
    let ⟨𝒱, hsub, hcard, huniv⟩ := hereditaryLindelofDegree_iUnion_bound A S h𝒰
    ⟨𝒱, hsub, by simpa using hcard, huniv⟩

/-- Countable union subadditivity of hereditary Lindelöf degree:
$hl(\bigcup_{n \in \mathbb{N}} A_n) \le \aleph_0 \cdot \sup_{n \in \mathbb{N}} hl(A_n)$. -/
theorem hereditaryLindelofDegree_iUnion_nat_le {X : Type u} [TopologicalSpace X] (A : ℕ → Set X) :
    hereditaryLindelofDegree ↥(⋃ n, A n) ≤
      Cardinal.aleph0 * ⨆ n, hereditaryLindelofDegree ↥(A n) :=
  hereditaryLindelofDegree_le_iff.mpr fun S ↦ lindelofDegree_le_iff.mpr fun _ h𝒰 ↦
    let ⟨𝒱, hsub, hcard, huniv⟩ := hereditaryLindelofDegree_iUnion_bound A S h𝒰
    ⟨𝒱, hsub, by simpa using hcard, huniv⟩

private lemma isEmbedding_fin_to_nat_pi {Z : Type u} [TopologicalSpace Z] (z₀ : Z) (n : ℕ) :
    IsEmbedding (fun (f : Fin n → Z) (k : ℕ) ↦ if h : k < n then f ⟨k, h⟩ else z₀) := by
  let emb : (Fin n → Z) → (ℕ → Z) := fun f k ↦ if h : k < n then f ⟨k, h⟩ else z₀
  let proj : (ℕ → Z) → (Fin n → Z) := fun g i ↦ g i.val
  have hleft : Function.LeftInverse proj emb := fun f ↦ by ext i; simp [proj, emb, i.isLt]
  have hemb_cont : Continuous emb := continuous_pi fun k ↦ by
    by_cases h : k < n
    · simpa [emb, h] using continuous_apply (⟨k, h⟩ : Fin n)
    · simpa [emb, h] using continuous_const
  have hcomp : IsInducing (proj ∘ emb) := by rw [hleft.comp_eq_id]; exact IsInducing.id
  exact ⟨IsInducing.of_comp hemb_cont (continuous_pi fun i : Fin n ↦ continuous_apply i.val) hcomp,
    hleft.injective⟩

/-- For every nonempty $T_1$ topological space $Z$,
$hd(\mathbb{N} \to Z) = \sup_{n \in \mathbb{N}} hd(\mathrm{Fin}\,n \to Z)$. -/
theorem hereditaryDensity_fun_nat_eq_iSup_fin (Z : Type u) [TopologicalSpace Z] [Nonempty Z]
    [T1Space Z] :
    hereditaryDensity (ℕ → Z) = ⨆ n : ℕ, hereditaryDensity (Fin n → Z) := by
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  have hle_fin : ∀ n : ℕ, hereditaryDensity (Fin n → Z) ≤ hereditaryDensity (ℕ → Z) := fun n ↦
    (isEmbedding_fin_to_nat_pi z₀ n).hereditaryDensity_le
  have hbdd : BddAbove (Set.range fun n : ℕ ↦ hereditaryDensity (Fin n → Z)) :=
    ⟨hereditaryDensity (ℕ → Z), by rintro _ ⟨n, rfl⟩; exact hle_fin n⟩
  refine le_antisymm ?_ (ciSup_le' hle_fin)
  by_cases hsub : Subsingleton Z
  · let e : (ℕ → Z) ≃ₜ (Fin 0 → Z) :=
      { toFun := fun _ i ↦ Fin.elim0 i, invFun := fun _ _ ↦ z₀,
        left_inv := fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _,
        right_inv := fun _ ↦ funext fun i ↦ Fin.elim0 i,
        continuous_toFun := continuous_pi fun i ↦ Fin.elim0 i,
        continuous_invFun := continuous_const }
    exact e.hereditaryDensity_eq ▸ le_ciSup hbdd 0
  · let σ : Cardinal.{u} := ⨆ n : ℕ, hereditaryDensity (Fin n → Z)
    obtain ⟨a, b, hab⟩ := not_subsingleton_iff_nontrivial.mp hsub
    have hσ_inf : Cardinal.aleph0 ≤ σ := Cardinal.aleph0_le.mpr fun n ↦ by
      classical
      let e : Fin n → (Fin n → Z) := fun k i ↦ if i = k then a else b
      have heinj : Function.Injective e := fun k₁ k₂ heq ↦ by
        by_contra hne
        have h1 := congrFun heq k₁
        simp only [e, ↓reduceIte, hne] at h1; exact hab h1
      have hRfin : Finite ↥(Set.range e) := (Set.finite_range e).to_subtype
      have hcard : (n : Cardinal.{u}) = #(Set.range e) := by
        simpa [Cardinal.mk_fintype, Fintype.card_fin] using
          Cardinal.lift_mk_eq.{0, u, u}.mpr ⟨Equiv.ofInjective e heinj⟩
      exact (hcard ▸ (card_le_topologicalSpread_of_discreteTopology
        (@Finite.instDiscreteTopology _ _ _ hRfin)).trans
        (topologicalSpread_le_hereditaryDensity (Fin n → Z))).trans (le_ciSup hbdd n)
    by_contra hgt; push Not at hgt
    obtain ⟨x₀, hx₀⟩ := exists_isLeftSeparatedSeq_succ_of_lt_hereditaryDensity hgt
    let κ : Cardinal.{u} := Order.succ σ
    let x : κ.ord.ToType → (ℕ → Z) := x₀ ∘ (Ordinal.ToType.mk (o := κ.ord)).symm
    obtain ⟨U, hU, hsep⟩ := hx₀.comp_strictMono (Ordinal.ToType.mk (o := κ.ord)).symm.strictMono
    have hcyl : ∀ α : κ.ord.ToType, ∃ (N : ℕ) (W : Set (Fin N → Z)),
        IsOpen W ∧ (fun i : Fin N ↦ x α i.val) ∈ W ∧
        ∀ g : ℕ → Z, (fun i : Fin N ↦ g i.val) ∈ W → g ∈ U α := fun α ↦ by
      obtain ⟨I, V, hV, hsubU⟩ := isOpen_pi_iff.mp (hU α).1 (x α) (hU α).2
      classical
      let N : ℕ := I.sup id + 1
      let W : Set (Fin N → Z) :=
        Set.pi Set.univ fun i : Fin N ↦ if i.val ∈ I then V i.val else Set.univ
      refine ⟨N, W, isOpen_set_pi Set.finite_univ fun i _ ↦
          if hi : i.val ∈ I then by simpa [hi] using (hV i.val hi).1 else by simp [hi, isOpen_univ],
        fun i _ ↦ if hi : i.val ∈ I then by simpa [hi] using (hV i.val hi).2 else by simp [hi],
        fun g hgW ↦ hsubU fun k hk ↦ ?_⟩
      have hmem := hgW ⟨k, Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)⟩ (Set.mem_univ _)
      exact (by simpa using hmem : k ∈ I → g k ∈ V k) hk
    choose N W hWo hxW hWU using hcyl
    let F : ℕ → Set κ.ord.ToType := fun m ↦ {α : κ.ord.ToType | N α = m}
    have hF_le : ∀ m : ℕ, #(F m) ≤ σ := fun m ↦ by
      let y : ↥(F m) → (Fin m → Z) := fun α i ↦ x α.val i.val
      have hy : IsLeftSeparatedSeq y :=
        ⟨fun α ↦ (fun f : Fin m →
            Z ↦ fun i : Fin (N α.val) ↦ f (Fin.cast α.property i)) ⁻¹' W α.val,
          fun α ↦ ⟨(hWo α.val).preimage (continuous_pi fun i ↦ continuous_apply _), hxW α.val⟩,
          fun β α hlt hmem ↦ hsep hlt (hWU α.val (x β.val) hmem)⟩
      exact (card_le_hereditaryDensity_of_isLeftSeparatedSeq hy).trans (le_ciSup hbdd m)
    have hκ_le : κ ≤ Cardinal.aleph0 * σ := by
      let φ : (Σ m : ℕ, ↥(F m)) → κ.ord.ToType := fun p ↦ p.2.val
      have h1 : κ ≤ Cardinal.sum (fun m : ℕ ↦ #(F m)) :=
        calc κ = #κ.ord.ToType := (Cardinal.mk_ord_toType κ).symm
          _ ≤ #(Σ m : ℕ, ↥(F m)) :=
              Cardinal.mk_le_of_surjective (f := φ) fun α ↦ ⟨⟨N α, ⟨α, rfl⟩⟩, rfl⟩
          _ = Cardinal.sum (fun m : ℕ ↦ #(F m)) := Cardinal.mk_sigma _
      have h2 : Cardinal.sum (fun m : ℕ ↦ #(F m)) ≤ Cardinal.aleph0 * ⨆ m : ℕ, #(F m) := by
        simpa [Cardinal.lift_umax] using Cardinal.sum_le_lift_mk_mul_iSup (fun m : ℕ ↦ #(F m))
      exact h1.trans (h2.trans (mul_le_mul_right (ciSup_le' hF_le) _))
    exact not_le_of_gt (Order.lt_succ σ)
      (hκ_le.trans_eq (Cardinal.mul_eq_right hσ_inf hσ_inf Cardinal.aleph0_ne_zero))

end UnionsAndCountablePowers

end TopologicalSpace

namespace Cardinal

section ErdosRado

open Ordinal Set

universe u

/-- The two-color Erdős–Rado pair partition theorem $(2^\kappa)^+ \to (\kappa^+)^2_2$ on a
well-ordered set: for any infinite cardinal $\kappa \ge \aleph_0$, any well-ordered type $T$ with
$(2^\kappa)^+ \le \#T$, and any 2-coloring $c : T \to T \to \mathrm{Bool}$, there exist a color
$b : \mathrm{Bool}$ and a strictly monotone map $f : [0, \mathrm{ord}(\kappa^+)) \to T$ such that
$c(f(\xi), f(\eta)) = b$ whenever $\xi < \eta$. -/
theorem erdos_rado_pair_two {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    {T : Type u} [LinearOrder T] [WellFoundedLT T] (hT : Order.succ (2 ^ κ) ≤ #T)
    (c : T → T → Bool) :
    ∃ (b : Bool) (f : Set.Iio (Order.succ κ).ord → T),
      StrictMono f ∧ ∀ ξ η, ξ < η → c (f ξ) (f η) = b := by
  classical
  let μ : Cardinal.{u} := Order.succ κ
  let I : Type u := μ.ord.ToType
  let restrict : ∀ {γ δ : I}, (Set.Iio γ → Bool) → δ < γ → (Set.Iio δ → Bool) :=
    fun t h ε ↦ t ⟨ε.val, ε.property.trans h⟩
  let step : ∀ γ : I, (∀ δ : I, δ < γ → (Set.Iio δ → Bool) → Option T) →
      (Set.Iio γ → Bool) → Option T := fun γ rec t ↦
    let S : Set T := {x : T | ∀ (δ : I) (h : δ < γ),
      ∃ y : T, rec δ h (restrict t h) = some y ∧ y < x ∧ c y x = t ⟨δ, h⟩}
    if hS : S.Nonempty then some (wellFounded_lt.min S hS) else none
  let v : ∀ γ : I, (Set.Iio γ → Bool) → Option T := wellFounded_lt.fix step
  let cand : ∀ γ : I, (Set.Iio γ → Bool) → Set T := fun γ t ↦
    {x : T | ∀ (δ : I) (h : δ < γ),
      ∃ y : T, v δ (restrict t h) = some y ∧ y < x ∧ c y x = t ⟨δ, h⟩}
  have hv_eq : ∀ γ (t : Set.Iio γ → Bool),
      v γ t = if hS : (cand γ t).Nonempty then some (wellFounded_lt.min (cand γ t) hS) else none :=
    fun γ t ↦ congrFun (WellFounded.fix_eq wellFounded_lt step γ) t
  let V : Set T := {x : T | ∃ (γ : I) (t : Set.Iio γ → Bool), v γ t = some x}
  have hIio_le : ∀ γ : I, #(Set.Iio γ) ≤ κ := fun γ ↦ by
    let e := (Ordinal.ToType.mk (o := μ.ord)).symm
    have hinj : Function.Injective (fun p : ULift.{u + 1} (Set.Iio γ) ↦
        (⟨(e p.down.val).val, e.strictMono p.down.property⟩ : Set.Iio (e γ).val)) := fun _ _ h ↦
      ULift.ext (Subtype.ext (e.injective (Subtype.ext
        (congrArg (fun q : Set.Iio (e γ).val ↦ q.val) h))))
    exact Cardinal.lift_le.mp <| (Cardinal.mk_le_of_injective hinj).trans <|
      (Ordinal.cardinalMk_Iio (e γ).val).trans_le <|
        Cardinal.lift_le.mpr (Order.lt_succ_iff.mp (Cardinal.lt_ord.mp (e γ).property))
  have hV_le : #V ≤ 2 ^ κ := by
    let nodes : Set (Σ γ : I, Set.Iio γ → Bool) := {p | (v p.1 p.2).isSome}
    let proj : ↥nodes → ↥V := fun p ↦
      ⟨Option.get (v p.val.1 p.val.2) p.property, p.val.1, p.val.2,
          (Option.some_get p.property).symm⟩
    have hprojsurj : Function.Surjective proj := by
      rintro ⟨x, γ, t, hvt⟩
      have hsome : (v γ t).isSome := by simp [hvt]
      exact ⟨⟨⟨γ, t⟩, hsome⟩, Subtype.ext
        (by simpa [proj] using Option.some_injective _ ((Option.some_get hsome).trans hvt))⟩
    have hpow : ∀ γ : I, #(Set.Iio γ → Bool) ≤ 2 ^ κ := fun γ ↦ by
      simp only [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.lift_ofNat, Cardinal.lift_id']
      exact Cardinal.power_le_power_left two_ne_zero (hIio_le γ)
    have hsum := Cardinal.sum_le_lift_mk_mul_iSup (fun γ : I ↦ #(Set.Iio γ → Bool))
    rw [Cardinal.lift_id] at hsum
    have h2 : #(Σ γ : I, Set.Iio γ → Bool) ≤ μ * 2 ^ κ :=
      (Cardinal.mk_sigma _).trans_le <| hsum.trans <|
        (by rw [Cardinal.mk_ord_toType] : #I * ⨆ γ : I, #(Set.Iio γ → Bool) =
          μ * ⨆ γ : I, #(Set.Iio γ → Bool)).trans_le (mul_le_mul_right (ciSup_le' hpow) _)
    exact (((Cardinal.mk_le_of_surjective hprojsurj).trans (Cardinal.mk_set_le nodes)).trans
      h2).trans ((mul_le_mul_left (Order.succ_le_of_lt (Cardinal.cantor κ)) _).trans_eq
        (Cardinal.mul_eq_self (hκ.trans (Cardinal.cantor κ).le)))
  have hxstar : ∃ x : T, x ∉ V := by
    by_contra hall; push Not at hall
    exact not_le_of_gt (Order.lt_succ (2 ^ κ))
      (hT.trans (by simpa [Set.eq_univ_iff_forall.mpr hall] using hV_le))
  obtain ⟨xstar, hxstar⟩ := hxstar
  let tstar : I → Bool := wellFounded_lt.fix fun γ rec ↦
    match v γ (fun δ ↦ rec δ.val δ.property) with | some y => c y xstar | none => false
  have htstar_eq : ∀ γ : I, tstar γ = match v γ (fun δ ↦ tstar δ.val) with
      | some y => c y xstar | none => false := fun γ ↦ WellFounded.fix_eq _ _ γ
  have hbranch : ∀ γ : I,
      ∃ y : T, v γ (fun δ ↦ tstar δ.val) = some y ∧ y < xstar ∧ tstar γ = c y xstar := fun γ ↦
    wellFounded_lt.induction
      (C := fun γ ↦ ∃ y : T, v γ (fun δ ↦ tstar δ.val) = some y ∧ y < xstar ∧ tstar γ = c y xstar)
      γ fun γ ih ↦ by
      let t : Set.Iio γ → Bool := fun δ ↦ tstar δ.val
      have hcand : xstar ∈ cand γ t := fun δ hδ ↦
        let ⟨y, hvy, hylt, hty⟩ := ih δ hδ; ⟨y, hvy, hylt, hty.symm⟩
      have hne : (cand γ t).Nonempty := ⟨xstar, hcand⟩
      let y₀ : T := wellFounded_lt.min (cand γ t) hne
      have hvy₀ : v γ t = some y₀ := by rw [hv_eq]; simp only [hne, ↓reduceDIte, y₀]
      exact ⟨y₀, hvy₀, lt_of_le_of_ne (not_lt.mp (wellFounded_lt.not_lt_min (cand γ t) hcand))
        (fun heq ↦ hxstar ⟨γ, t, heq ▸ hvy₀⟩), by rw [htstar_eq, hvy₀]⟩
  choose y hvy _ _ using hbranch
  have hy_prop : ∀ {δ γ : I}, δ < γ → y δ < y γ ∧ c (y δ) (y γ) = tstar δ := fun {δ γ} hlt ↦ by
    let t : Set.Iio γ → Bool := fun ε ↦ tstar ε.val
    have hne : (cand γ t).Nonempty := by
      by_contra h
      have hcontra : (none : Option T) = some (y γ) :=
        (by rw [hv_eq]; simp only [h, ↓reduceDIte] : v γ t = none).symm.trans (hvy γ)
      cases hcontra
    have hvy_min : v γ t = some (wellFounded_lt.min (cand γ t) hne) := by
      rw [hv_eq]; simp only [hne, ↓reduceDIte]
    have hy_eq : y γ = wellFounded_lt.min (cand γ t) hne :=
      Option.some_injective _ ((hvy γ).symm.trans hvy_min)
    obtain ⟨y', hvy', hy'lt, hc'⟩ := (hy_eq ▸ wellFounded_lt.min_mem (cand γ t) hne) δ hlt
    have hy'eq : y' = y δ := Option.some_injective _ (hvy'.symm.trans (hvy δ))
    exact ⟨hy'eq ▸ hy'lt, hy'eq ▸ hc'⟩
  have hcol : ∃ b : Bool, μ ≤ #{δ : I | tstar δ = b} := by
    by_contra hno; push Not at hno
    have hle : μ ≤ #{δ : I | tstar δ = false} + #{δ : I | tstar δ = true} :=
      calc μ = #(Set.univ : Set I) := by rw [Cardinal.mk_univ, Cardinal.mk_ord_toType]
        _ ≤ #({δ : I | tstar δ = false} ∪ {δ : I | tstar δ = true} : Set I) :=
            Cardinal.mk_le_mk_of_subset fun δ _ ↦ by cases h : tstar δ <;> simp [h]
        _ ≤ #{δ : I | tstar δ = false} + #{δ : I | tstar δ = true} := Cardinal.mk_union_le _ _
    exact not_le_of_gt (Cardinal.add_lt_of_lt (hκ.trans (Order.le_succ κ)) (hno false) (hno true))
      hle
  obtain ⟨b, hb⟩ := hcol
  let B : Set I := {δ : I | tstar δ = b}
  have hord : μ.ord ≤ Ordinal.type ((· < ·) : ↥B → ↥B → Prop) :=
    (Cardinal.ord_le_ord.mpr hb).trans
      ((Ordinal.card_type ((· < ·) : ↥B → ↥B → Prop)).symm ▸ Cardinal.ord_card_le _)
  let eB := Ordinal.enum ((· < ·) : ↥B → ↥B → Prop)
  let g : Set.Iio μ.ord → ↥B := fun ξ ↦ eB ⟨ξ.val, lt_of_lt_of_le ξ.property hord⟩
  have hg : StrictMono g := fun _ _ hlt ↦ eB.map_rel_iff.mpr hlt
  exact ⟨b, fun ξ ↦ y (g ξ).val, fun _ _ hlt ↦ (hy_prop (hg hlt)).1,
    fun ξ _ hlt ↦ (hy_prop (hg hlt)).2.trans (g ξ).property⟩

end ErdosRado

end Cardinal

namespace TopologicalSpace

open PaperLib.TopologicalSpace

section RealWitnesses

open Cardinal

private lemma topologicalWeight_real_le_aleph0 : topologicalWeight ℝ ≤ Cardinal.aleph0 := by
  obtain ⟨B, hBcnt, -, hBbasis⟩ := exists_countable_basis ℝ
  have : Countable ↥B := hBcnt.to_subtype
  exact (topologicalWeight_le_card_of_isTopologicalBasis hBbasis).trans Cardinal.mk_le_aleph0

/-- Concrete witness: the hereditary density of $\mathbb{R}$ equals $\aleph_0$. -/
theorem hereditaryDensity_real : hereditaryDensity ℝ = Cardinal.aleph0 :=
  le_antisymm ((hereditaryDensity_le_topologicalWeight ℝ).trans topologicalWeight_real_le_aleph0)
    ((aleph0_le_topologicalSpread ℝ).trans (topologicalSpread_le_hereditaryDensity ℝ))

/-- Concrete witness: the hereditary Lindelöf degree of $\mathbb{R}$ equals $\aleph_0$. -/
theorem hereditaryLindelofDegree_real : hereditaryLindelofDegree ℝ = Cardinal.aleph0 :=
  le_antisymm
    ((hereditaryLindelofDegree_le_topologicalWeight ℝ).trans topologicalWeight_real_le_aleph0)
    ((aleph0_le_topologicalSpread ℝ).trans (topologicalSpread_le_hereditaryLindelofDegree ℝ))

/-- Concrete witness: $\mathbb{R}$ is not right-separated, since
$\#\mathbb{R} = 2^{\aleph_0} > \aleph_0 = hl(\mathbb{R})$. -/
theorem not_isRightSeparatedSpace_real : ¬ IsRightSeparatedSpace ℝ := fun h ↦ by
  have hle := card_le_hereditaryLindelofDegree_of_isRightSeparatedSpace h
  rw [Cardinal.mk_real, hereditaryLindelofDegree_real] at hle
  exact not_le_of_gt Cardinal.aleph0_lt_continuum hle

end RealWitnesses

end TopologicalSpace
