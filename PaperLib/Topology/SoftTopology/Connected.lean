module

public import PaperLib.Topology.TopologicalSpace.SimpleExtension.MaximalConnected
public import PaperLib.Topology.SoftTopology.PointSeparation

/-!
# Soft Connectedness and Maximal Connected Soft Topologies

Soft connectedness (`SoftTopology.IsConnected`, `SoftSubtopology.IsConnected`,
`SoftTopology.IsConnectedSet`) and maximal connected soft topologies
(`SoftTopology.IsMaximalConnected`, `SoftSubtopology.IsMaximalConnected`) over an arbitrary base
type `Z : Type u` and parameter type `E : Type v`.

Under `SoftTopology.toTopologicalSpace` and `SoftSubtopology.toTopologicalSpace`, soft connectedness
and maximal connectedness coincide with `ConnectedSpace`, `IsConnected`, and
`PaperLib.TopologicalSpace.IsMaximalConnected` on `SoftPoint Z E`
(or `{p : SoftPoint Z E // p ∈ Y}`),
yielding antitonicity under refinement, connectedness of indiscrete soft topologies, closure
preservation, preservation under dense simple extensions, soft submaximality, soft $T_0$
separation, open/closed splitting of connected partitions, hereditary maximal connectedness on
connected subspaces, and concrete witnesses via particular point, excluded point, and finite
chain soft topologies.

## Main declarations

- `SoftTopology.IsConnected`, `SoftTopology.isConnected_def`, `SoftTopology.isConnected_iff`,
  `SoftTopology.isConnected_iff_connectedSpace`, `SoftTopology.IsConnected.anti`,
  `SoftTopology.isConnected_indiscrete`, `SoftMap.IsHomeomorph.isConnected_iff`: soft
  connectedness and its crisp topology bridge.
- `SoftTopology.IsConnectedSet`, `SoftTopology.isConnectedSet_def`,
  `SoftTopology.isConnectedSet_iff`, `SoftTopology.isConnectedSet_iff_isConnected_toPointSet`,
  `SoftTopology.IsConnectedSet.closure`, `SoftTopology.simpleExtension_isConnected_of_isDense`:
  soft connected subsets, closure preservation, and dense simple extensions.
- `SoftTopology.IsMaximalConnected`, `SoftTopology.isMaximalConnected_def`,
  `SoftTopology.isMaximalConnected_iff`, `SoftTopology.isMaximalConnected_iff_toTopologicalSpace`,
  `SoftTopology.IsMaximalConnected.isSubmaximal`, `SoftTopology.IsMaximalConnected.isT0`,
  `SoftTopology.IsMaximalConnected.isOpen_or_isOpen_compl_of_isConnectedSet`,
  `SoftTopology.IsMaximalConnected.subspace_of_isOpen`,
  `SoftTopology.IsMaximalConnected.subspace_of_isClosed`,
  `SoftTopology.IsMaximalConnected.subspace`: maximal connected soft topologies and subspaces.
- `SoftTopology.particularPoint`, `SoftTopology.isOpen_particularPoint_iff`,
  `SoftTopology.isMaximalConnected_particularPoint`, `SoftTopology.excludedPoint`,
  `SoftTopology.isOpen_excludedPoint_iff`, `SoftTopology.isMaximalConnected_excludedPoint`,
  `SoftTopology.not_isMaximalConnected_fin3_unit`: concrete maximal connected soft topologies and
  sharpness counterexample on `(Fin 3, Unit)`.
- `SoftSubtopology.IsConnected`, `SoftSubtopology.isConnected_def`,
  `SoftSubtopology.isConnected_iff`, `SoftSubtopology.isConnected_iff_connectedSpace`,
  `SoftSubtopology.simpleExtension_isConnected_of_isDense`, `SoftSubtopology.IsMaximalConnected`,
  `SoftSubtopology.isMaximalConnected_def`, `SoftSubtopology.isMaximalConnected_iff`,
  `SoftSubtopology.isMaximalConnected_iff_toTopologicalSpace`,
  `SoftSubtopology.IsMaximalConnected.isSubmaximal`: soft connectedness and maximal connectedness
  for soft subtopologies.

## References

* Samer Al Ghour, Zanyar A. Ameen, *Soft Maximal Topologies*, arXiv:2208.07691 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Set Topology

universe u v u₁ u₂ v₁ v₂

namespace SoftTopology

/-! ### Soft connectedness of ambient soft topologies -/

section Connected

variable {Z : Type u} {E : Type v}

/-- A soft topology `τ` is **soft connected** if `(⊤ : SoftSet Z E) ≠ ⊥` and `⊤` cannot be
expressed as the join of two disjoint non-null `τ`-open soft sets. -/
def IsConnected (τ : SoftTopology Z E) : Prop :=
  (⊤ : SoftSet Z E) ≠ ⊥ ∧
    ∀ U V, τ.IsOpen U → τ.IsOpen V → Disjoint U V → U ⊔ V = ⊤ → U = ⊥ ∨ V = ⊥

/-- Definitional unfolding of `SoftTopology.IsConnected`. -/
theorem isConnected_def (τ : SoftTopology Z E) :
    τ.IsConnected =
      ((⊤ : SoftSet Z E) ≠ ⊥ ∧
        ∀ U V, τ.IsOpen U → τ.IsOpen V → Disjoint U V → U ⊔ V = ⊤ → U = ⊥ ∨ V = ⊥) := rfl

/-- Characterization of `SoftTopology.IsConnected`. -/
@[grind =]
theorem isConnected_iff {τ : SoftTopology Z E} :
    τ.IsConnected ↔
      (⊤ : SoftSet Z E) ≠ ⊥ ∧
        ∀ U V, τ.IsOpen U → τ.IsOpen V → Disjoint U V → U ⊔ V = ⊤ → U = ⊥ ∨ V = ⊥ := Iff.rfl

/-- In a soft connected topology, the absolute soft set `⊤` is non-null. -/
theorem IsConnected.ne_bot {τ : SoftTopology Z E} (h : τ.IsConnected) : (⊤ : SoftSet Z E) ≠ ⊥ := h.1

/-- A soft connected topology has a nonempty base type `Z`. -/
theorem IsConnected.nonempty_base {τ : SoftTopology Z E} (h : τ.IsConnected) : Nonempty Z := by
  obtain ⟨p, _⟩ := SoftSet.ne_bot_iff_exists_mem.mp h.ne_bot
  exact ⟨p.point⟩

/-- A soft connected topology has a nonempty parameter type `E`. -/
theorem IsConnected.nonempty_param {τ : SoftTopology Z E} (h : τ.IsConnected) : Nonempty E := by
  obtain ⟨p, _⟩ := SoftSet.ne_bot_iff_exists_mem.mp h.ne_bot
  exact ⟨p.param⟩

/-- `τ` is soft connected if and only if the crisp topology `τ.toTopologicalSpace` on
`SoftPoint Z E` is connected (`ConnectedSpace`). -/
@[simp]
theorem isConnected_iff_connectedSpace (τ : SoftTopology Z E) :
    τ.IsConnected ↔ @ConnectedSpace (SoftPoint Z E) τ.toTopologicalSpace := by
  let _ := τ.toTopologicalSpace
  rw [isConnected_iff, connectedSpace_iff_univ]
  have hne : (⊤ : SoftSet Z E) ≠ ⊥ ↔ (Set.univ : Set (SoftPoint Z E)).Nonempty := by
    rw [SoftSet.ne_bot_iff_exists_mem]
    exact ⟨fun ⟨p, _⟩ ↦ ⟨p, trivial⟩, fun ⟨p, _⟩ ↦ ⟨p, SoftSet.mem_top p⟩⟩
  refine and_congr hne ⟨fun h S T hS hT huniv hSne hTne ↦ ?_, fun h U V hU hV hdisj hcov ↦ ?_⟩
  · by_contra hnot
    have hdisj : Disjoint (SoftSet.ofPointSet S) (SoftSet.ofPointSet T) := by
      rw [SoftSet.disjoint_iff_inf_eq_bot, ← SoftSet.ofPointSet_inter,
        ← SoftSet.toPointSet_injective.eq_iff, SoftSet.toPointSet_ofPointSet,
        SoftSet.toPointSet_bot]
      ext p; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hpS, hpT⟩; exact hnot ⟨p, trivial, hpS, hpT⟩
    have hcov : SoftSet.ofPointSet S ⊔ SoftSet.ofPointSet T = ⊤ := by
      apply SoftSet.toPointSet_injective; simp [Set.eq_univ_of_univ_subset huniv]
    rcases h _ _ ((isOpen_toTopologicalSpace_iff τ).mp hS) ((isOpen_toTopologicalSpace_iff τ).mp hT)
        hdisj hcov with hSbot | hTbot
    · rcases hSne with ⟨p, -, hpS⟩
      have hp : p ∈ (⊥ : SoftSet Z E) := hSbot ▸ SoftSet.mem_ofPointSet_iff.mpr hpS; exact hp
    · rcases hTne with ⟨p, -, hpT⟩
      have hp : p ∈ (⊥ : SoftSet Z E) := hTbot ▸ SoftSet.mem_ofPointSet_iff.mpr hpT; exact hp
  · by_cases hUbot : U = ⊥
    · exact Or.inl hUbot
    · by_cases hVbot : V = ⊥
      · exact Or.inr hVbot
      · exfalso
        obtain ⟨pu, hpu⟩ := SoftSet.ne_bot_iff_exists_mem.mp hUbot
        obtain ⟨pv, hpv⟩ := SoftSet.ne_bot_iff_exists_mem.mp hVbot
        have huniv : (Set.univ : Set (SoftPoint Z E)) ⊆ U.toPointSet ∪ V.toPointSet := by
          rw [← SoftSet.toPointSet_sup, hcov, SoftSet.toPointSet_top]
        obtain ⟨p, -, hpU, hpV⟩ := h U.toPointSet V.toPointSet
          ((isOpen_toTopologicalSpace_toPointSet_iff τ).mpr hU)
          ((isOpen_toTopologicalSpace_toPointSet_iff τ).mpr hV)
          huniv ⟨pu, trivial, hpu⟩ ⟨pv, trivial, hpv⟩
        have hpbot : p ∈ (⊥ : SoftSet Z E) := by
          rw [← SoftSet.disjoint_iff_inf_eq_bot.mp hdisj]; exact ⟨hpU, hpV⟩
        exact hpbot

/-- Coarsening a soft connected topology preserves soft connectedness. -/
theorem IsConnected.anti {τ₁ τ₂ : SoftTopology Z E} (h : τ₁ ≤ τ₂) (hc : τ₂.IsConnected) :
    τ₁.IsConnected :=
  ⟨hc.1, fun U V hU hV hdisj hcov ↦ hc.2 U V (hU.mono h) (hV.mono h) hdisj hcov⟩

/-- The indiscrete soft topology `⊥` over nonempty base and parameter types is soft connected. -/
theorem isConnected_bot [Nonempty Z] [Nonempty E] : (⊥ : SoftTopology Z E).IsConnected := by
  refine ⟨top_ne_bot, fun U V hU hV hdisj _ ↦ ?_⟩
  rcases bot_isOpen_iff.mp hU with rfl | rfl
  · exact Or.inl rfl
  · rcases bot_isOpen_iff.mp hV with rfl | rfl
    · exact Or.inr rfl
    · exact False.elim (top_ne_bot ((top_inf_eq ⊤).symm.trans
        (SoftSet.disjoint_iff_inf_eq_bot.mp hdisj)))

/-- The indiscrete soft topology over nonempty base and parameter types is soft connected. -/
theorem isConnected_indiscrete [Nonempty Z] [Nonempty E] :
    (indiscrete : SoftTopology Z E).IsConnected := isConnected_bot

/-- The discrete soft topology `⊤` is not soft connected whenever `SoftPoint Z E` is nontrivial. -/
theorem not_isConnected_discrete (Z : Type u) (E : Type v) [Nontrivial (SoftPoint Z E)] :
    ¬ (discrete : SoftTopology Z E).IsConnected := by
  intro hc
  obtain ⟨p, q, hpq⟩ := exists_pair_ne (SoftPoint Z E)
  let U := SoftSet.singlePoint p.point p.param
  rcases hc.2 U Uᶜ (top_isOpen U) (top_isOpen Uᶜ) disjoint_compl_right sup_compl_eq_top with
    hU | hUc
  · exact SoftSet.singlePoint_ne_bot p.point p.param hU
  · have hq : q ∈ Uᶜ := fun hqp ↦ hpq (SoftSet.mem_singlePoint_iff.mp hqp).symm
    rw [hUc] at hq; exact hq

/-- Pushforward along a bijective soft function preserves soft connectedness. -/
theorem isConnected_coinduced_iff {Z : Type u₁} {E : Type v₁} {Y : Type u₂} {E' : Type v₂}
    {f : SoftMap Y E' Z E} (hf : f.Bijective) (τ' : SoftTopology Y E') :
    (coinduced f τ').IsConnected ↔ τ'.IsConnected := by
  rw [isConnected_iff_connectedSpace, isConnected_iff_connectedSpace, toTopologicalSpace_coinduced]
  let e0 := Equiv.ofBijective f.toPointMap hf.toPointMap
  let e : @Homeomorph (SoftPoint Y E') (SoftPoint Z E)
      τ'.toTopologicalSpace (τ'.toTopologicalSpace.coinduced f.toPointMap) :=
    let _ := τ'.toTopologicalSpace; let _ := τ'.toTopologicalSpace.coinduced f.toPointMap
    { toEquiv := e0, continuous_toFun := continuous_coinduced_rng
      continuous_invFun := continuous_def.mpr fun S hS ↦ by
        rw [isOpen_coinduced]
        have hpre : f.toPointMap ⁻¹' (e0.invFun ⁻¹' S) = S := by
          ext p; change e0.symm (e0 p) ∈ S ↔ p ∈ S; rw [e0.symm_apply_apply]
        rwa [hpre] }
  exact (@Homeomorph.connectedSpace_iff (SoftPoint Y E') (SoftPoint Z E)
    τ'.toTopologicalSpace (τ'.toTopologicalSpace.coinduced f.toPointMap) e).symm

/-- Soft connectedness is preserved by soft homeomorphisms. -/
theorem _root_.SoftMap.IsHomeomorph.isConnected_iff {Z : Type u₁} {E : Type v₁} {Y : Type u₂}
    {E' : Type v₂} {τ : SoftTopology Z E} {σ : SoftTopology Y E'} {f : SoftMap Z E Y E'}
    (hf : f.IsHomeomorph τ σ) : τ.IsConnected ↔ σ.IsConnected := by
  rw [← hf.coinduced_eq]; exact (isConnected_coinduced_iff hf.bijective τ).symm

end Connected

end SoftTopology

/-! ### Soft subtopology connectedness and maximal connectedness -/

namespace SoftSubtopology

section ConnectedAndMaximal

variable {Z : Type u} {E : Type v} {Y : SoftSet Z E}

/-- A soft subtopology `σ` on `Y` is **soft connected** if `Y ≠ ⊥` and `Y` cannot be expressed as
the join of two disjoint non-null `σ`-open soft sets. -/
def IsConnected (σ : SoftSubtopology Y) : Prop :=
  Y ≠ ⊥ ∧ ∀ U V, σ.IsOpen U → σ.IsOpen V → Disjoint U V → U ⊔ V = Y → U = ⊥ ∨ V = ⊥

/-- Definitional unfolding of `SoftSubtopology.IsConnected`. -/
theorem isConnected_def (σ : SoftSubtopology Y) :
    σ.IsConnected =
      (Y ≠ ⊥ ∧ ∀ U V, σ.IsOpen U → σ.IsOpen V → Disjoint U V → U ⊔ V = Y → U = ⊥ ∨ V = ⊥) := rfl

/-- Characterization of `SoftSubtopology.IsConnected`. -/
@[grind =]
theorem isConnected_iff {σ : SoftSubtopology Y} :
    σ.IsConnected ↔
      Y ≠ ⊥ ∧ ∀ U V, σ.IsOpen U → σ.IsOpen V → Disjoint U V → U ⊔ V = Y → U = ⊥ ∨ V = ⊥ := Iff.rfl

/-- If `σ : SoftSubtopology Y` is soft connected, then `Y` is non-null. -/
theorem IsConnected.ne_bot {σ : SoftSubtopology Y} (h : σ.IsConnected) : Y ≠ ⊥ := h.1

/-- `σ : SoftSubtopology Y` is soft connected if and only if the crisp topology
`σ.toTopologicalSpace` on `{p : SoftPoint Z E // p ∈ Y}` is connected (`ConnectedSpace`). -/
@[simp]
theorem isConnected_iff_connectedSpace (σ : SoftSubtopology Y) :
    σ.IsConnected ↔ @ConnectedSpace {p : SoftPoint Z E // p ∈ Y} σ.toTopologicalSpace := by
  let _ := σ.toTopologicalSpace
  rw [isConnected_iff, connectedSpace_iff_univ]
  have hne : Y ≠ ⊥ ↔ (Set.univ : Set {p : SoftPoint Z E // p ∈ Y}).Nonempty := by
    rw [SoftSet.ne_bot_iff_exists_mem]
    exact ⟨fun ⟨p, hp⟩ ↦ ⟨⟨p, hp⟩, trivial⟩, fun ⟨p, _⟩ ↦ ⟨p.val, p.property⟩⟩
  refine and_congr hne ⟨fun h S T hS hT huniv hSne hTne ↦ ?_, fun h U V hU hV hdisj hcov ↦ ?_⟩
  · by_contra hnot
    let U := SoftSet.ofPointSet (Subtype.val '' S)
    let V := SoftSet.ofPointSet (Subtype.val '' T)
    have hdisj : Disjoint U V := by
      rw [SoftSet.disjoint_iff_inf_eq_bot, ← SoftSet.ofPointSet_inter,
        ← SoftSet.toPointSet_injective.eq_iff, SoftSet.toPointSet_ofPointSet,
        SoftSet.toPointSet_bot]
      ext p; simp only [Set.mem_inter_iff, Set.mem_image, Subtype.exists,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨q, hqY, hqS, hqp⟩, ⟨r, hrY, hrT, hrp⟩⟩
      exact hnot ⟨⟨q, hqY⟩, trivial, hqS,
        (Subtype.ext (hqp.trans hrp.symm) : (⟨q, hqY⟩ : {p // p ∈ Y}) = ⟨r, hrY⟩) ▸ hrT⟩
    have hcov : U ⊔ V = Y := SoftSet.ext_iff_mem.mpr fun p ↦ by
      simp only [SoftSet.mem_sup, SoftSet.mem_ofPointSet_iff, Set.mem_image, Subtype.exists, U, V]
      refine ⟨?_, fun hpY ↦ ?_⟩
      · rintro (⟨_, hqY, _, rfl⟩ | ⟨_, hqY, _, rfl⟩) <;> exact hqY
      · rcases huniv (trivial : (⟨p, hpY⟩ : {q : SoftPoint Z E // q ∈ Y}) ∈ Set.univ) with hpS | hpT
        · exact Or.inl ⟨p, hpY, hpS, rfl⟩
        · exact Or.inr ⟨p, hpY, hpT, rfl⟩
    rcases h U V ((isOpen_toTopologicalSpace_iff σ).mp hS) ((isOpen_toTopologicalSpace_iff σ).mp hT)
        hdisj hcov with hUbot | hVbot
    · rcases hSne with ⟨q, -, hqS⟩
      have hq : q.val ∈ (⊥ : SoftSet Z E) :=
        hUbot ▸ SoftSet.mem_ofPointSet_iff.mpr ⟨q, hqS, rfl⟩
      exact hq
    · rcases hTne with ⟨q, -, hqT⟩
      have hq : q.val ∈ (⊥ : SoftSet Z E) :=
        hVbot ▸ SoftSet.mem_ofPointSet_iff.mpr ⟨q, hqT, rfl⟩
      exact hq
  · by_cases hUbot : U = ⊥
    · exact Or.inl hUbot
    · by_cases hVbot : V = ⊥
      · exact Or.inr hVbot
      · exfalso
        obtain ⟨pu, hpu⟩ := SoftSet.ne_bot_iff_exists_mem.mp hUbot
        obtain ⟨pv, hpv⟩ := SoftSet.ne_bot_iff_exists_mem.mp hVbot
        have hSU : IsOpen[σ.toTopologicalSpace] (Subtype.val ⁻¹' U.toPointSet) := by
          rw [isOpen_toTopologicalSpace_preimage_iff, inf_eq_left.mpr (σ.subset_ambient hU)]
          exact hU
        have hSV : IsOpen[σ.toTopologicalSpace] (Subtype.val ⁻¹' V.toPointSet) := by
          rw [isOpen_toTopologicalSpace_preimage_iff, inf_eq_left.mpr (σ.subset_ambient hV)]
          exact hV
        obtain ⟨q, -, hqU, hqV⟩ := h (Subtype.val ⁻¹' U.toPointSet) (Subtype.val ⁻¹' V.toPointSet)
          hSU hSV (fun q _ ↦ hcov.symm ▸ q.property)
          ⟨⟨pu, SoftSet.le_iff_mem.mp (σ.subset_ambient hU) pu hpu⟩, trivial, hpu⟩
          ⟨⟨pv, SoftSet.le_iff_mem.mp (σ.subset_ambient hV) pv hpv⟩, trivial, hpv⟩
        have hqbot : q.val ∈ (⊥ : SoftSet Z E) := by
          rw [← SoftSet.disjoint_iff_inf_eq_bot.mp hdisj]; exact ⟨hqU, hqV⟩
        exact hqbot

/-- Coarsening a soft connected subtopology preserves soft connectedness. -/
theorem IsConnected.anti {σ₁ σ₂ : SoftSubtopology Y} (h : σ₁ ≤ σ₂) (hc : σ₂.IsConnected) :
    σ₁.IsConnected :=
  ⟨hc.1, fun U V hU hV hdisj hcov ↦ hc.2 U V (hU.mono h) (hV.mono h) hdisj hcov⟩

/-- Extending a soft connected subtopology `σ` by a relatively `σ`-dense soft set `D` preserves
soft connectedness. -/
theorem simpleExtension_isConnected_of_isDense {σ : SoftSubtopology Y} (hc : σ.IsConnected)
    {D : SoftSet Z E} (hD : σ.IsDense D) : (σ.simpleExtension D).IsConnected := by
  rw [isConnected_iff_connectedSpace, toTopologicalSpace_simpleExtension]
  exact @PaperLib.TopologicalSpace.simpleExtension_connectedSpace_of_dense
    {p : SoftPoint Z E // p ∈ Y} σ.toTopologicalSpace ((isConnected_iff_connectedSpace σ).mp hc)
    (Subtype.val ⁻¹' D.toPointSet) ((isDense_iff_dense_toPointSet σ).mp hD).2

/-- A soft subtopology `σ` on `Y` is **maximal connected** if `σ` is soft connected and no
strictly finer soft subtopology `σ < σ'` is soft connected. -/
def IsMaximalConnected (σ : SoftSubtopology Y) : Prop :=
  σ.IsMaximalWith SoftSubtopology.IsConnected

/-- Definitional unfolding of `SoftSubtopology.IsMaximalConnected`. -/
theorem isMaximalConnected_def (σ : SoftSubtopology Y) :
    σ.IsMaximalConnected = σ.IsMaximalWith SoftSubtopology.IsConnected := rfl

/-- Characterization of `SoftSubtopology.IsMaximalConnected`. -/
@[grind =]
theorem isMaximalConnected_iff {σ : SoftSubtopology Y} :
    σ.IsMaximalConnected ↔ σ.IsConnected ∧ ∀ σ', σ < σ' → ¬ σ'.IsConnected := Iff.rfl

/-- Every maximal connected soft subtopology is soft connected. -/
theorem IsMaximalConnected.isConnected {σ : SoftSubtopology Y} (h : σ.IsMaximalConnected) :
    σ.IsConnected := h.prop

/-- Any soft subtopology strictly finer than a maximal connected soft subtopology is not soft
connected. -/
theorem IsMaximalConnected.not_isConnected_of_lt {σ σ' : SoftSubtopology Y}
    (h : σ.IsMaximalConnected) (hlt : σ < σ') : ¬ σ'.IsConnected := h.not_prop_of_lt hlt

/-- Any soft connected subtopology `σ'` finer than a maximal connected soft subtopology `σ`
equals `σ`. -/
theorem IsMaximalConnected.eq_of_le {σ σ' : SoftSubtopology Y} (h : σ.IsMaximalConnected)
    (hle : σ ≤ σ') (hc : σ'.IsConnected) : σ = σ' := IsMaximalWith.eq_of_le h hle hc

/-- `σ` is maximal connected as a soft subtopology on `Y` if and only if `σ.toTopologicalSpace`
is maximal connected as a crisp topology on `{p : SoftPoint Z E // p ∈ Y}`. -/
@[simp]
theorem isMaximalConnected_iff_toTopologicalSpace (σ : SoftSubtopology Y) :
    σ.IsMaximalConnected ↔
      @PaperLib.TopologicalSpace.IsMaximalConnected {p : SoftPoint Z E // p ∈ Y}
        σ.toTopologicalSpace := by
  rw [isMaximalConnected_def, PaperLib.TopologicalSpace.isMaximalConnected_def]
  exact isMaximalWith_iff_toTopologicalSpace_of isConnected_iff_connectedSpace σ

/-- Every maximal connected soft subtopology is soft submaximal. -/
theorem IsMaximalConnected.isSubmaximal {σ : SoftSubtopology Y} (h : σ.IsMaximalConnected) :
    σ.IsSubmaximal := by
  rw [isSubmaximal_iff_isSubmaximalSpace]
  exact @PaperLib.TopologicalSpace.IsMaximalConnected.isSubmaximalSpace
    {p : SoftPoint Z E // p ∈ Y} σ.toTopologicalSpace
    ((isMaximalConnected_iff_toTopologicalSpace σ).mp h)

end ConnectedAndMaximal

end SoftSubtopology

/-! ### Soft connected subsets, maximal connectedness, and subspace theorems -/

namespace SoftTopology

section ConnectedSetAndMaximal

variable {Z : Type u} {E : Type v}

/-- A soft set `Y : SoftSet Z E` is **soft connected** in `τ` if the subspace soft topology
`τ.subspace Y` is soft connected. -/
def IsConnectedSet (τ : SoftTopology Z E) (Y : SoftSet Z E) : Prop := (τ.subspace Y).IsConnected

/-- Definitional unfolding of `SoftTopology.IsConnectedSet`. -/
theorem isConnectedSet_def (τ : SoftTopology Z E) (Y : SoftSet Z E) :
    τ.IsConnectedSet Y = (τ.subspace Y).IsConnected := rfl

/-- Characterization of `SoftTopology.IsConnectedSet`. -/
@[grind =]
theorem isConnectedSet_iff {τ : SoftTopology Z E} {Y : SoftSet Z E} :
    τ.IsConnectedSet Y ↔ (τ.subspace Y).IsConnected := Iff.rfl

/-- Every soft connected subset is non-null. -/
theorem IsConnectedSet.ne_bot {τ : SoftTopology Z E} {Y : SoftSet Z E}
    (hY : τ.IsConnectedSet Y) : Y ≠ ⊥ := hY.1

/-- `Y` is a soft connected subset in `τ` if and only if `Y.toPointSet` is connected in
`τ.toTopologicalSpace`. -/
@[simp]
theorem isConnectedSet_iff_isConnected_toPointSet (τ : SoftTopology Z E) (Y : SoftSet Z E) :
    τ.IsConnectedSet Y ↔ @_root_.IsConnected (SoftPoint Z E) τ.toTopologicalSpace Y.toPointSet := by
  let _ := τ.toTopologicalSpace
  rw [isConnectedSet_iff, SoftSubtopology.isConnected_iff_connectedSpace,
    toTopologicalSpace_subspace]
  exact (@_root_.isConnected_iff_connectedSpace (SoftPoint Z E) τ.toTopologicalSpace
    Y.toPointSet).symm

/-- The absolute soft set `⊤` is a soft connected subset in `τ` if and only if `τ` is soft
connected. -/
theorem isConnectedSet_top_iff (τ : SoftTopology Z E) : τ.IsConnectedSet ⊤ ↔ τ.IsConnected := by
  rw [isConnectedSet_iff_isConnected_toPointSet, SoftSet.toPointSet_top,
    isConnected_iff_connectedSpace, ← @connectedSpace_iff_univ (SoftPoint Z E) τ.toTopologicalSpace]

/-- Every singleton soft point `SoftSet.singlePoint z e` is soft connected in any soft topology. -/
theorem isConnectedSet_point (τ : SoftTopology Z E) (z : Z) (e : E) :
    τ.IsConnectedSet (SoftSet.singlePoint z e) := by
  rw [isConnectedSet_iff_isConnected_toPointSet, SoftSet.toPointSet_singlePoint]
  exact @isConnected_singleton (SoftPoint Z E) τ.toTopologicalSpace ⟨z, e⟩

/-- Coarsening the ambient soft topology preserves soft connectedness of subsets. -/
theorem IsConnectedSet.anti {τ₁ τ₂ : SoftTopology Z E} (h : τ₁ ≤ τ₂) {Y : SoftSet Z E}
    (hY : τ₂.IsConnectedSet Y) : τ₁.IsConnectedSet Y :=
  ⟨hY.1, fun U V hU hV hdisj hcov ↦
    hY.2 U V (hU.mono (subspace_mono h)) (hV.mono (subspace_mono h)) hdisj hcov⟩

/-- The soft closure of a soft connected subset is soft connected. -/
theorem IsConnectedSet.closure {τ : SoftTopology Z E} {Y : SoftSet Z E}
    (hY : τ.IsConnectedSet Y) : τ.IsConnectedSet (τ.closure Y) := by
  rw [isConnectedSet_iff_isConnected_toPointSet] at hY ⊢; rw [toPointSet_closure]
  exact @_root_.IsConnected.closure (SoftPoint Z E) τ.toTopologicalSpace Y.toPointSet hY

/-- Extending a soft connected topology `τ` by a `τ`-dense soft set `D` preserves soft
connectedness. -/
theorem simpleExtension_isConnected_of_isDense {τ : SoftTopology Z E} (hc : τ.IsConnected)
    {D : SoftSet Z E} (hD : τ.IsDense D) : (τ.simpleExtension D).IsConnected := by
  rw [isConnected_iff_connectedSpace, toTopologicalSpace_simpleExtension,
    ← PaperLib.TopologicalSpace.simpleExtension_def]
  exact @PaperLib.TopologicalSpace.simpleExtension_connectedSpace_of_dense (SoftPoint Z E)
    τ.toTopologicalSpace ((isConnected_iff_connectedSpace τ).mp hc)
    D.toPointSet ((isDense_iff_dense_toPointSet τ).mp hD)

/-- A soft topology `τ` is **maximal connected** if `τ` is soft connected and no strictly finer
soft topology `τ < τ'` is soft connected. -/
def IsMaximalConnected (τ : SoftTopology Z E) : Prop := τ.IsMaximalWith IsConnected

/-- Definitional unfolding of `SoftTopology.IsMaximalConnected`. -/
theorem isMaximalConnected_def (τ : SoftTopology Z E) :
    τ.IsMaximalConnected = τ.IsMaximalWith IsConnected := rfl

/-- Characterization of `SoftTopology.IsMaximalConnected`. -/
@[grind =]
theorem isMaximalConnected_iff {τ : SoftTopology Z E} :
    τ.IsMaximalConnected ↔ τ.IsConnected ∧ ∀ τ', τ < τ' → ¬ τ'.IsConnected := Iff.rfl

/-- Every maximal connected soft topology is soft connected. -/
theorem IsMaximalConnected.isConnected {τ : SoftTopology Z E} (h : τ.IsMaximalConnected) :
    τ.IsConnected := h.prop

/-- Any soft topology strictly finer than a maximal connected soft topology is not soft
connected. -/
theorem IsMaximalConnected.not_isConnected_of_lt {τ τ' : SoftTopology Z E}
    (h : τ.IsMaximalConnected) (hlt : τ < τ') : ¬ τ'.IsConnected := h.not_prop_of_lt hlt

/-- Any soft connected topology `τ'` finer than a maximal connected soft topology `τ` equals
`τ`. -/
theorem IsMaximalConnected.eq_of_le {τ τ' : SoftTopology Z E} (h : τ.IsMaximalConnected)
    (hle : τ ≤ τ') (hc : τ'.IsConnected) : τ = τ' := IsMaximalWith.eq_of_le h hle hc

/-- `τ` is maximal connected as a soft topology if and only if `τ.toTopologicalSpace` is maximal
connected as a crisp topology on `SoftPoint Z E`. -/
@[simp]
theorem isMaximalConnected_iff_toTopologicalSpace (τ : SoftTopology Z E) :
    τ.IsMaximalConnected ↔
      @PaperLib.TopologicalSpace.IsMaximalConnected (SoftPoint Z E) τ.toTopologicalSpace := by
  rw [isMaximalConnected_def, PaperLib.TopologicalSpace.isMaximalConnected_def]
  exact isMaximalWith_iff_toTopologicalSpace_of isConnected_iff_connectedSpace τ

/-- Pushforward along a bijective soft function preserves maximal connectedness. -/
theorem isMaximalConnected_coinduced_iff {Z : Type u₁} {E : Type v₁} {Y : Type u₂} {E' : Type v₂}
    {f : SoftMap Y E' Z E} (hf : f.Bijective) (τ' : SoftTopology Y E') :
    (coinduced f τ').IsMaximalConnected ↔ τ'.IsMaximalConnected :=
  (isMaximalWith_coinduced_iff_of hf (fun σ ↦ (isConnected_coinduced_iff hf σ).symm) τ').symm

/-- Maximal connectedness is preserved by soft homeomorphisms. -/
theorem _root_.SoftMap.IsHomeomorph.isMaximalConnected_iff {Z : Type u₁} {E : Type v₁} {Y : Type u₂}
    {E' : Type v₂} {τ : SoftTopology Z E} {σ : SoftTopology Y E'} {f : SoftMap Z E Y E'}
    (hf : f.IsHomeomorph τ σ) : τ.IsMaximalConnected ↔ σ.IsMaximalConnected :=
  hf.isMaximalWith_iff fun σ' ↦ (isConnected_coinduced_iff hf.bijective σ').symm

/-- Every maximal connected soft topology is soft submaximal (every soft dense set is soft
open). -/
theorem IsMaximalConnected.isSubmaximal {τ : SoftTopology Z E} (h : τ.IsMaximalConnected) :
    τ.IsSubmaximal := by
  rw [isSubmaximal_iff_isSubmaximalSpace]
  exact @PaperLib.TopologicalSpace.IsMaximalConnected.isSubmaximalSpace (SoftPoint Z E)
    τ.toTopologicalSpace ((isMaximalConnected_iff_toTopologicalSpace τ).mp h)

/-- Every maximal connected soft topology is soft $T_0$. -/
theorem IsMaximalConnected.isT0 {τ : SoftTopology Z E} (h : τ.IsMaximalConnected) : τ.IsT0 := by
  rw [isT0_iff_t0Space]
  exact @PaperLib.TopologicalSpace.IsMaximalConnected.t0Space (SoftPoint Z E) τ.toTopologicalSpace
    ((isMaximalConnected_iff_toTopologicalSpace τ).mp h)

/-- In a maximal connected soft topology `τ`, if `Y` and `Yᶜ` are both soft connected subsets,
then at least one of `Y` or `Yᶜ` is `τ`-open. -/
theorem IsMaximalConnected.isOpen_or_isOpen_compl_of_isConnectedSet {τ : SoftTopology Z E}
    (h : τ.IsMaximalConnected) {Y : SoftSet Z E} (hY : τ.IsConnectedSet Y)
    (hYc : τ.IsConnectedSet Yᶜ) : τ.IsOpen Y ∨ τ.IsOpen Yᶜ := by
  have hYc' : @_root_.IsConnected (SoftPoint Z E) τ.toTopologicalSpace Y.toPointSetᶜ := by
    rw [← SoftSet.toPointSet_compl]; exact (isConnectedSet_iff_isConnected_toPointSet τ Yᶜ).mp hYc
  rcases @PaperLib.TopologicalSpace.IsMaximalConnected.isOpen_or_isOpen_compl_of_isConnected
      (SoftPoint Z E) τ.toTopologicalSpace ((isMaximalConnected_iff_toTopologicalSpace τ).mp h)
      Y.toPointSet ((isConnectedSet_iff_isConnected_toPointSet τ Y).mp hY) hYc' with hYo | hYco
  · exact Or.inl ((isOpen_toTopologicalSpace_toPointSet_iff τ).mp hYo)
  · rw [← SoftSet.toPointSet_compl] at hYco
    exact Or.inr ((isOpen_toTopologicalSpace_toPointSet_iff τ).mp hYco)

/-- Every soft open, soft connected subset of a maximal connected soft topology is maximal
connected in the induced soft subtopology. -/
theorem IsMaximalConnected.subspace_of_isOpen {τ : SoftTopology Z E}
    (h : τ.IsMaximalConnected) {Y : SoftSet Z E} (hYo : τ.IsOpen Y)
    (hYc : τ.IsConnectedSet Y) : (τ.subspace Y).IsMaximalConnected := by
  rw [SoftSubtopology.isMaximalConnected_iff_toTopologicalSpace, toTopologicalSpace_subspace]
  exact @PaperLib.TopologicalSpace.IsMaximalConnected.subtype_of_isOpen
    (SoftPoint Z E) τ.toTopologicalSpace ((isMaximalConnected_iff_toTopologicalSpace τ).mp h)
    Y.toPointSet ((isOpen_toTopologicalSpace_toPointSet_iff τ).mpr hYo)
    ((isConnectedSet_iff_isConnected_toPointSet τ Y).mp hYc)

/-- Every soft closed, soft connected subset of a maximal connected soft topology is maximal
connected in the induced soft subtopology. -/
theorem IsMaximalConnected.subspace_of_isClosed {τ : SoftTopology Z E}
    (h : τ.IsMaximalConnected) {Y : SoftSet Z E} (hYcl : τ.IsClosed Y)
    (hYc : τ.IsConnectedSet Y) : (τ.subspace Y).IsMaximalConnected := by
  have hYcl' : IsClosed[τ.toTopologicalSpace] Y.toPointSet := by
    rw [isClosed_toTopologicalSpace_iff, SoftSet.ofPointSet_toPointSet]; exact hYcl
  rw [SoftSubtopology.isMaximalConnected_iff_toTopologicalSpace, toTopologicalSpace_subspace]
  exact @PaperLib.TopologicalSpace.IsMaximalConnected.subtype_of_isClosed
    (SoftPoint Z E) τ.toTopologicalSpace ((isMaximalConnected_iff_toTopologicalSpace τ).mp h)
    Y.toPointSet hYcl' ((isConnectedSet_iff_isConnected_toPointSet τ Y).mp hYc)

/-- Every soft connected subset of a maximal connected soft topology is maximal connected in the
induced soft subtopology. -/
theorem IsMaximalConnected.subspace {τ : SoftTopology Z E}
    (h : τ.IsMaximalConnected) {Y : SoftSet Z E} (hYc : τ.IsConnectedSet Y) :
    (τ.subspace Y).IsMaximalConnected := by
  rw [SoftSubtopology.isMaximalConnected_iff_toTopologicalSpace, toTopologicalSpace_subspace]
  exact @PaperLib.TopologicalSpace.IsMaximalConnected.subtype
    (SoftPoint Z E) τ.toTopologicalSpace ((isMaximalConnected_iff_toTopologicalSpace τ).mp h)
    Y.toPointSet ((isConnectedSet_iff_isConnected_toPointSet τ Y).mp hYc)

end ConnectedSetAndMaximal

/-! ### Concrete maximal connected soft topologies and sharpness counterexample -/

section ConcreteWitnesses

variable {Z : Type u} {E : Type v}

/-- The **particular point soft topology** on `(Z, E)` at `p₀ : SoftPoint Z E`: a soft set `U`
is open if and only if `U = ⊥` or `p₀ ∈ U`. -/
def particularPoint (p₀ : SoftPoint Z E) : SoftTopology Z E where
  IsOpen U := U = ⊥ ∨ p₀ ∈ U
  isOpen_bot := Or.inl rfl
  isOpen_top := Or.inr (SoftSet.mem_top p₀)
  isOpen_inter {U V} hU hV := by
    rcases hU with rfl | hU
    · exact Or.inl (bot_inf_eq V)
    · rcases hV with rfl | hV
      · exact Or.inl (inf_bot_eq U)
      · exact Or.inr ⟨hU, hV⟩
  isOpen_sSup {S} hS := by
    by_cases hne : ∃ U ∈ S, U ≠ ⊥
    · rcases hne with ⟨U, hUS, hUne⟩
      exact Or.inr (SoftSet.mem_sSup.mpr ⟨U, hUS, (hS U hUS).resolve_left hUne⟩)
    · push Not at hne; exact Or.inl (sSup_eq_bot.mpr hne)

/-- Definitional unfolding of `SoftTopology.particularPoint`. -/
theorem particularPoint_def (p₀ : SoftPoint Z E) :
    (particularPoint p₀).IsOpen = fun U ↦ U = ⊥ ∨ p₀ ∈ U := rfl

/-- Characterization of soft open sets in `SoftTopology.particularPoint`. -/
@[simp]
theorem isOpen_particularPoint_iff {p₀ : SoftPoint Z E} {U : SoftSet Z E} :
    (particularPoint p₀).IsOpen U ↔ U = ⊥ ∨ p₀ ∈ U := Iff.rfl

/-- Characterization of soft closed sets in `SoftTopology.particularPoint`. -/
theorem isClosed_particularPoint_iff {p₀ : SoftPoint Z E} {F : SoftSet Z E} :
    (particularPoint p₀).IsClosed F ↔ F = ⊤ ∨ p₀ ∉ F := by
  rw [← isOpen_compl_iff, isOpen_particularPoint_iff, compl_eq_bot, SoftSet.mem_compl]

/-- The crisp topology associated with `SoftTopology.particularPoint p₀` is the crisp particular
point topology at `p₀`. -/
theorem toTopologicalSpace_particularPoint (p₀ : SoftPoint Z E) :
    (particularPoint p₀).toTopologicalSpace =
      PaperLib.TopologicalSpace.particularPoint (SoftPoint Z E) p₀ := by
  ext S; rw [isOpen_toTopologicalSpace_iff, isOpen_particularPoint_iff,
    PaperLib.TopologicalSpace.isOpen_particularPoint_iff, SoftSet.mem_ofPointSet_iff,
    ← SoftSet.toPointSet_injective.eq_iff, SoftSet.toPointSet_ofPointSet, SoftSet.toPointSet_bot]

/-- The particular point soft topology `SoftTopology.particularPoint p₀` is maximal connected. -/
theorem isMaximalConnected_particularPoint (p₀ : SoftPoint Z E) :
    (particularPoint p₀).IsMaximalConnected := by
  rw [isMaximalConnected_iff_toTopologicalSpace, toTopologicalSpace_particularPoint]
  exact @PaperLib.TopologicalSpace.isMaximalConnected_particularPoint (SoftPoint Z E) ⟨p₀⟩ p₀

/-- The **excluded point soft topology** on `(Z, E)` at `p₀ : SoftPoint Z E`: a soft set `U` is
open if and only if `p₀ ∉ U` or `U = ⊤`. -/
def excludedPoint (p₀ : SoftPoint Z E) : SoftTopology Z E where
  IsOpen U := p₀ ∉ U ∨ U = ⊤
  isOpen_bot := Or.inl SoftSet.mem_bot.mp
  isOpen_top := Or.inr rfl
  isOpen_inter {U V} hU hV := by
    rcases hU with hU | rfl
    · exact Or.inl fun h ↦ hU h.1
    · rcases hV with hV | rfl
      · exact Or.inl fun h ↦ hV h.2
      · exact Or.inr (top_inf_eq ⊤)
  isOpen_sSup {S} hS := by
    by_cases htop : (⊤ : SoftSet Z E) ∈ S
    · exact Or.inr (top_le_iff.mp (le_sSup htop))
    · left; intro hp; rcases SoftSet.mem_sSup.mp hp with ⟨U, hUS, hpU⟩
      rcases hS U hUS with hnot | rfl
      · exact hnot hpU
      · exact htop hUS

/-- Definitional unfolding of `SoftTopology.excludedPoint`. -/
theorem excludedPoint_def (p₀ : SoftPoint Z E) :
    (excludedPoint p₀).IsOpen = fun U ↦ p₀ ∉ U ∨ U = ⊤ := rfl

/-- Characterization of soft open sets in `SoftTopology.excludedPoint`. -/
@[simp]
theorem isOpen_excludedPoint_iff {p₀ : SoftPoint Z E} {U : SoftSet Z E} :
    (excludedPoint p₀).IsOpen U ↔ p₀ ∉ U ∨ U = ⊤ := Iff.rfl

/-- Characterization of soft closed sets in `SoftTopology.excludedPoint`. -/
theorem isClosed_excludedPoint_iff {p₀ : SoftPoint Z E} {F : SoftSet Z E} :
    (excludedPoint p₀).IsClosed F ↔ p₀ ∈ F ∨ F = ⊥ := by
  rw [← isOpen_compl_iff, isOpen_excludedPoint_iff, SoftSet.mem_compl, not_not, compl_eq_top]

/-- The crisp topology associated with `SoftTopology.excludedPoint p₀` is the crisp excluded
point topology at `p₀`. -/
theorem toTopologicalSpace_excludedPoint (p₀ : SoftPoint Z E) :
    (excludedPoint p₀).toTopologicalSpace =
      PaperLib.TopologicalSpace.excludedPoint (SoftPoint Z E) p₀ := by
  ext S; rw [isOpen_toTopologicalSpace_iff, isOpen_excludedPoint_iff,
    PaperLib.TopologicalSpace.isOpen_excludedPoint_iff, SoftSet.mem_ofPointSet_iff,
    ← SoftSet.toPointSet_injective.eq_iff, SoftSet.toPointSet_ofPointSet, SoftSet.toPointSet_top]

/-- The excluded point soft topology `SoftTopology.excludedPoint p₀` is maximal connected. -/
theorem isMaximalConnected_excludedPoint (p₀ : SoftPoint Z E) :
    (excludedPoint p₀).IsMaximalConnected := by
  rw [isMaximalConnected_iff_toTopologicalSpace, toTopologicalSpace_excludedPoint]
  exact @PaperLib.TopologicalSpace.isMaximalConnected_excludedPoint (SoftPoint Z E) ⟨p₀⟩ p₀

/-- On `(Fin 3, Unit)`, extending the indiscrete soft topology by `Y = SoftSet.const {0, 1}` yields
a soft topology in which `Y` is soft open and both `Y` and `Yᶜ` are soft connected subsets, yet
the soft topology is not maximal connected. -/
theorem not_isMaximalConnected_fin3_unit :
    ((⊥ : SoftTopology (Fin 3) Unit).simpleExtension
      (SoftSet.const ({0, 1} : Set (Fin 3)))).IsOpen (SoftSet.const ({0, 1} : Set (Fin 3))) ∧
    ((⊥ : SoftTopology (Fin 3) Unit).simpleExtension
      (SoftSet.const ({0, 1} : Set (Fin 3)))).IsConnectedSet
        (SoftSet.const ({0, 1} : Set (Fin 3))) ∧
    ((⊥ : SoftTopology (Fin 3) Unit).simpleExtension
      (SoftSet.const ({0, 1} : Set (Fin 3)))).IsConnectedSet
        (SoftSet.const ({0, 1} : Set (Fin 3)))ᶜ ∧
    ¬ ((⊥ : SoftTopology (Fin 3) Unit).simpleExtension
      (SoftSet.const ({0, 1} : Set (Fin 3)))).IsMaximalConnected := by
  let Y : SoftSet (Fin 3) Unit := SoftSet.const ({0, 1} : Set (Fin 3))
  let τ : SoftTopology (Fin 3) Unit := (⊥ : SoftTopology (Fin 3) Unit).simpleExtension Y
  let t₃ : TopologicalSpace (Fin 3) :=
    PaperLib.TopologicalSpace.simpleExtension (⊤ : TopologicalSpace (Fin 3)) ({0, 1} : Set (Fin 3))
  let e : SoftPoint (Fin 3) Unit ≃ Fin 3 :=
    { toFun := SoftPoint.point, invFun := fun z ↦ ⟨z, ()⟩
      left_inv := fun ⟨_, ()⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hpre01 : e ⁻¹' ({0, 1} : Set (Fin 3)) = Y.toPointSet := by ext p; rfl
  have hfin : ∀ z : Fin 3, z = 2 ↔ ¬ z = 0 ∧ ¬ z = 1 := by decide
  have hpre2 : e ⁻¹' ({2} : Set (Fin 3)) = Yᶜ.toPointSet := by
    ext p; change p.point = 2 ↔ p ∈ Yᶜ
    simpa only [SoftSet.mem_compl, SoftSet.softPoint_mem_const_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or, Y] using hfin p.point
  have hind : t₃.induced e = τ.toTopologicalSpace := by
    rw [toTopologicalSpace_simpleExtension, toTopologicalSpace_bot,
      ← PaperLib.TopologicalSpace.simpleExtension_def,
      PaperLib.TopologicalSpace.simpleExtension_induced, induced_top, hpre01]
  let he : @Homeomorph (SoftPoint (Fin 3) Unit) (Fin 3) τ.toTopologicalSpace t₃ :=
    let _ := τ.toTopologicalSpace; let _ := t₃
    { toEquiv := e, continuous_toFun := continuous_iff_le_induced.mpr hind.ge
      continuous_invFun := continuous_iff_le_induced.mpr (by
        have hind' : τ.toTopologicalSpace.induced e.symm = t₃ := by
          rw [← hind, induced_compose, show e ∘ e.symm = _root_.id from funext e.apply_symm_apply,
            @induced_id (Fin 3) t₃]
        exact hind'.ge) }
  obtain ⟨_, h01_conn, h2_conn, hnot_mc⟩ :=
    PaperLib.TopologicalSpace.not_isMaximalConnected_fin3_chain
  let _ := τ.toTopologicalSpace; let _ := t₃
  have himg_pre : ∀ S : Set (Fin 3),
      (he.symm : Fin 3 → SoftPoint (Fin 3) Unit) '' S = e ⁻¹' S := fun S ↦ by
    ext p; refine ⟨?_, fun hp ↦ ⟨e p, hp, e.symm_apply_apply p⟩⟩
    rintro ⟨z, hz, rfl⟩; change e (e.symm z) ∈ S; rwa [e.apply_symm_apply]
  refine ⟨isOpen_simpleExtension_self _ _, ?_, ?_, ?_⟩
  · rw [isConnectedSet_iff_isConnected_toPointSet, ← hpre01, ← himg_pre]
    exact h01_conn.image he.symm he.continuous_symm.continuousOn
  · rw [isConnectedSet_iff_isConnected_toPointSet, ← hpre2, ← himg_pre]
    exact h2_conn.image he.symm he.continuous_symm.continuousOn
  · rw [isMaximalConnected_iff_toTopologicalSpace]
    exact fun hmc ↦ hnot_mc
      ((@PaperLib.TopologicalSpace.Homeomorph.isMaximalConnected_iff (SoftPoint (Fin 3) Unit)
        (Fin 3) τ.toTopologicalSpace t₃ he).mp hmc)

end ConcreteWitnesses

end SoftTopology
