module

public import PaperLib.Topology.TopologicalSpace.SimpleExtension.MaximalCompact
public import PaperLib.Topology.SoftTopology.PointSeparation

/-!
# Soft Compactness and Maximal Soft Compact Topologies

This module develops soft compactness (`SoftTopology.IsCompactSet`, `SoftTopology.IsCompact`) and
maximal compact soft topologies (`SoftTopology.IsMaximalCompact`) over arbitrary base and
parameter types `Z : Type u` and `E : Type v`, proved entirely under standard Lean axioms.

Under the canonical point-set correspondence `SoftTopology.toTopologicalSpace` on `SoftPoint Z E`,
soft compactness of a soft set `K` coincides with crisp compactness of `K.toPointSet`, global
soft compactness coincides with `CompactSpace (SoftPoint Z E)`, and maximal soft compactness
coincides with `PaperLib.TopologicalSpace.IsMaximalCompact` on
`(SoftPoint Z E, τ.toTopologicalSpace)`.
Using soft simple extensions (`SoftTopology.simpleExtension`), we show that `τ.simpleExtension Y`
preserves compactness of `τ` if and only if `Yᶜ` is `τ`-compact. Consequently, maximal compact
soft topologies are characterized among compact soft topologies by the coincidence of soft compact
and soft closed sets, and equally by the property that every continuous soft bijection from a
compact soft space is a soft open map (and hence a soft homeomorphism). Every maximal compact
soft topology is soft $T_1$, and every compact soft $T_2$ topology (in particular, every stable
compact soft $T_2$ topology) is maximal compact. Concrete constructions including the soft
Alexandroff topology `SoftTopology.alexandroff`, the soft cofinite topology
`SoftTopology.cofinite`, and the discrete soft topology on `(ℕ, Unit)` witness the sharpness of
these implications.

## Main declarations

- `SoftTopology.IsCompactSet`, `SoftTopology.IsCompact`, `SoftTopology.IsMaximalCompact`,
  `SoftTopology.isCompactSet_iff_isCompact_toPointSet`, `SoftTopology.isCompact_iff_compactSpace`,
  `SoftTopology.isMaximalCompact_iff_toTopologicalSpace`, `SoftMap.IsHomeomorph.isCompact_iff`,
  `SoftMap.IsHomeomorph.isMaximalCompact_iff`: soft compactness, maximal soft compactness, crisp
  equivalences on `SoftPoint Z E`, and homeomorphism invariance.
- `SoftTopology.IsCompactSet.anti`, `SoftTopology.IsCompact.anti`, `SoftTopology.isCompactSet_bot`,
  `SoftTopology.isCompactSet_point`, `SoftTopology.IsCompactSet.sup`,
  `SoftTopology.IsCompact.isCompactSet_of_isClosed`, `SoftTopology.isCompact_indiscrete`,
  `SoftTopology.isCompact_discrete_iff`, `SoftTopology.IsCompactSet.image`,
  `SoftTopology.simpleExtension_isCompact_iff`: permanence properties and simple-extension
  compactness criterion.
- `SoftTopology.IsMaximalCompact.isClosed_of_isCompactSet`,
  `SoftTopology.IsMaximalCompact.isCompactSet_iff_isClosed`,
  `SoftTopology.isMaximalCompact_iff_isCompactSet_iff_isClosed`,
  `SoftTopology.IsMaximalCompact.isT1`,
  `SoftTopology.IsMaximalCompact.isOpenMap_of_isContinuous_bijective`,
  `SoftTopology.IsMaximalCompact.isHomeomorph_of_isContinuous_bijective`,
  `SoftTopology.isMaximalCompact_iff_isContinuous_bijective_isOpenMap`,
  `SoftTopology.isMaximalCompact_iff_isContinuous_bijective_isHomeomorph`,
  `SoftTopology.isMaximalCompact_tfae`, `SoftTopology.IsT2.isClosed_of_isCompactSet`,
  `SoftTopology.IsStable.isClosed_of_isCompactSet_of_isT2`,
  `SoftTopology.isMaximalCompact_of_isCompact_isT2`,
  `SoftTopology.isMaximalCompact_of_isStable_isCompact_isT2`: characterizations and separation
  properties of maximal compact soft topologies.
- `SoftTopology.alexandroff`, `SoftTopology.isOpen_alexandroff_iff`,
  `SoftTopology.isCompact_alexandroff`, `SoftTopology.isT2_alexandroff`,
  `SoftTopology.isMaximalCompact_alexandroff`, `SoftTopology.cofinite`,
  `SoftTopology.isCompact_cofinite`, `SoftTopology.isT1_cofinite`,
  `SoftTopology.not_isMaximalCompact_cofinite_nat_unit`,
  `SoftTopology.not_isCompact_discrete_nat_unit`,
  `SoftTopology.vacuous_continuous_bijective_discrete_nat_unit`: Alexandroff and cofinite soft
  topologies and sharpness counterexamples.

## References

* Samer Al Ghour, Zanyar A. Ameen, *Soft Maximal Topologies*, arXiv:2208.07691 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Set Topology

universe u v u₁ u₂ v₁ v₂

namespace SoftTopology

/-! ### Soft compactness and crisp topological bridges -/

section SoftCompactness

variable {Z : Type u} {E : Type v}

/-- A soft set `K : SoftSet Z E` is **soft compact** in `τ` if every `τ`-open cover `S` of `K`
admits a finite subcollection `F : Finset (SoftSet Z E)` with `(F : Set (SoftSet Z E)) ⊆ S` and
`K ≤ sSup (F : Set (SoftSet Z E))`. -/
@[expose]
def IsCompactSet (τ : SoftTopology Z E) (K : SoftSet Z E) : Prop :=
  ∀ S : Set (SoftSet Z E), (∀ U ∈ S, τ.IsOpen U) → K ≤ sSup S →
    ∃ F : Finset (SoftSet Z E), (F : Set (SoftSet Z E)) ⊆ S ∧
      K ≤ sSup (F : Set (SoftSet Z E))

/-- Definitional unfolding of `SoftTopology.IsCompactSet`. -/
theorem isCompactSet_def (τ : SoftTopology Z E) (K : SoftSet Z E) :
    τ.IsCompactSet K =
      ∀ S : Set (SoftSet Z E), (∀ U ∈ S, τ.IsOpen U) → K ≤ sSup S →
        ∃ F : Finset (SoftSet Z E), (F : Set (SoftSet Z E)) ⊆ S ∧
          K ≤ sSup (F : Set (SoftSet Z E)) :=
  rfl

/-- Characterization of `SoftTopology.IsCompactSet`. -/
theorem isCompactSet_iff {τ : SoftTopology Z E} {K : SoftSet Z E} :
    τ.IsCompactSet K ↔
      ∀ S : Set (SoftSet Z E), (∀ U ∈ S, τ.IsOpen U) → K ≤ sSup S →
        ∃ F : Finset (SoftSet Z E), (F : Set (SoftSet Z E)) ⊆ S ∧
          K ≤ sSup (F : Set (SoftSet Z E)) :=
  Iff.rfl

/-- A soft topology `τ` is **soft compact** if the absolute soft set `⊤` is `τ`-compact. -/
@[expose]
def IsCompact (τ : SoftTopology Z E) : Prop :=
  τ.IsCompactSet ⊤

/-- Definitional unfolding of `SoftTopology.IsCompact`. -/
theorem isCompact_def (τ : SoftTopology Z E) :
    τ.IsCompact = τ.IsCompactSet ⊤ :=
  rfl

/-- Characterization of `SoftTopology.IsCompact`. -/
@[grind =]
theorem isCompact_iff {τ : SoftTopology Z E} :
    τ.IsCompact ↔ τ.IsCompactSet ⊤ :=
  Iff.rfl

/-- A soft topology `τ` is **maximal compact** (`τ.IsMaximalCompact`) if `τ` is soft compact and
no strictly finer soft topology `τ < τ'` is soft compact. -/
@[expose]
def IsMaximalCompact (τ : SoftTopology Z E) : Prop :=
  τ.IsMaximalWith IsCompact

/-- Definitional unfolding of `SoftTopology.IsMaximalCompact`. -/
theorem isMaximalCompact_def (τ : SoftTopology Z E) :
    τ.IsMaximalCompact = τ.IsMaximalWith IsCompact :=
  rfl

/-- Characterization of `SoftTopology.IsMaximalCompact`. -/
theorem isMaximalCompact_iff {τ : SoftTopology Z E} :
    τ.IsMaximalCompact ↔ τ.IsCompact ∧ ∀ τ', τ < τ' → ¬ τ'.IsCompact :=
  Iff.rfl

/-- Every maximal compact soft topology is soft compact. -/
theorem IsMaximalCompact.isCompact {τ : SoftTopology Z E} (h : τ.IsMaximalCompact) :
    τ.IsCompact :=
  h.prop

/-- Any soft topology strictly finer than a maximal compact soft topology is not soft compact. -/
theorem IsMaximalCompact.not_isCompact_of_lt {τ τ' : SoftTopology Z E}
    (h : τ.IsMaximalCompact) (hlt : τ < τ') : ¬ τ'.IsCompact :=
  h.not_prop_of_lt hlt

/-- Any soft compact topology `τ'` finer than a maximal compact soft topology `τ` equals `τ`. -/
theorem IsMaximalCompact.eq_of_le {τ τ' : SoftTopology Z E}
    (h : τ.IsMaximalCompact) (hle : τ ≤ τ') (hτ' : τ'.IsCompact) : τ = τ' :=
  IsMaximalWith.eq_of_le h hle hτ'

/-- A soft set `K` is `τ`-compact if and only if `K.toPointSet` is compact in
`τ.toTopologicalSpace`. -/
@[simp]
theorem isCompactSet_iff_isCompact_toPointSet (τ : SoftTopology Z E) (K : SoftSet Z E) :
    τ.IsCompactSet K ↔ @_root_.IsCompact (SoftPoint Z E) τ.toTopologicalSpace K.toPointSet := by
  let := τ.toTopologicalSpace
  constructor
  · intro hK
    refine isCompact_iff_finite_subcover.mpr fun {ι} U hUo hcov ↦ ?_
    let S : Set (SoftSet Z E) := Set.range fun i ↦ SoftSet.ofPointSet (U i)
    have hSo : ∀ W ∈ S, τ.IsOpen W := by
      rintro _ ⟨i, rfl⟩
      exact (isOpen_toTopologicalSpace_iff τ).mp (hUo i)
    have hKcov : K ≤ sSup S := by
      refine SoftSet.le_iff_mem.mpr fun p hp ↦ ?_
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (SoftSet.mem_toPointSet_iff.mpr hp))
      exact SoftSet.mem_sSup.mpr
        ⟨SoftSet.ofPointSet (U i), ⟨i, rfl⟩, SoftSet.mem_ofPointSet_iff.mpr hi⟩
    obtain ⟨F, hFS, hKF⟩ := hK S hSo hKcov
    classical
    choose idx hidx using fun W : F ↦ hFS W.property
    refine ⟨F.attach.image idx, fun p hp ↦ ?_⟩
    obtain ⟨W, hWF, hpW⟩ := SoftSet.mem_sSup.mp (SoftSet.le_iff_mem.mp hKF p hp)
    refine Set.mem_iUnion.mpr ⟨idx ⟨W, hWF⟩, Set.mem_iUnion.mpr
      ⟨Finset.mem_image.mpr ⟨⟨W, hWF⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩⟩
    have hWeq : SoftSet.ofPointSet (U (idx ⟨W, hWF⟩)) = W := hidx ⟨W, hWF⟩
    exact SoftSet.mem_ofPointSet_iff.mp (hWeq.symm ▸ hpW)
  · intro hK S hSo hKcov
    classical
    have hcov : K.toPointSet ⊆ ⋃ U : S, U.val.toPointSet := by
      intro p hp
      obtain ⟨U, hUS, hpU⟩ := SoftSet.mem_sSup.mp
        (SoftSet.le_iff_mem.mp hKcov p (SoftSet.mem_toPointSet_iff.mp hp))
      exact Set.mem_iUnion.mpr ⟨⟨U, hUS⟩, SoftSet.mem_toPointSet_iff.mpr hpU⟩
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun U : S ↦ U.val.toPointSet)
      (fun U ↦ (isOpen_toTopologicalSpace_toPointSet_iff τ).mpr (hSo U.val U.property)) hcov
    refine ⟨t.image Subtype.val, ?_, ?_⟩
    · intro U hU
      rcases Finset.mem_image.mp hU with ⟨V, _, rfl⟩
      exact V.property
    · refine SoftSet.le_iff_mem.mpr fun p hp ↦ ?_
      have hp' := ht (SoftSet.mem_toPointSet_iff.mpr hp)
      simp only [Set.mem_iUnion, exists_prop] at hp'
      rcases hp' with ⟨V, hVt, hpV⟩
      exact SoftSet.mem_sSup.mpr
        ⟨V.val, Finset.mem_image.mpr ⟨V, hVt, rfl⟩, SoftSet.mem_toPointSet_iff.mp hpV⟩

/-- `τ` is soft compact if and only if `(SoftPoint Z E, τ.toTopologicalSpace)` is a compact
topological space. -/
@[simp]
theorem isCompact_iff_compactSpace (τ : SoftTopology Z E) :
    τ.IsCompact ↔ @CompactSpace (SoftPoint Z E) τ.toTopologicalSpace := by
  rw [isCompact_iff, isCompactSet_iff_isCompact_toPointSet, SoftSet.toPointSet_top,
    @isCompact_univ_iff _ τ.toTopologicalSpace]

/-- `τ` is maximal compact as a soft topology if and only if `τ.toTopologicalSpace` is maximal
compact on `SoftPoint Z E`. -/
@[simp]
theorem isMaximalCompact_iff_toTopologicalSpace (τ : SoftTopology Z E) :
    τ.IsMaximalCompact ↔
      @PaperLib.TopologicalSpace.IsMaximalCompact (SoftPoint Z E) τ.toTopologicalSpace := by
  rw [PaperLib.TopologicalSpace.isMaximalCompact_def]
  exact isMaximalWith_iff_toTopologicalSpace_of isCompact_iff_compactSpace τ

/-- Soft compactness is preserved by soft homeomorphisms. -/
theorem _root_.SoftMap.IsHomeomorph.isCompact_iff {Z : Type u₁} {E : Type v₁} {Y : Type u₂}
    {E' : Type v₂} {τ : SoftTopology Z E} {σ : SoftTopology Y E'} {f : SoftMap Z E Y E'}
    (hf : f.IsHomeomorph τ σ) : τ.IsCompact ↔ σ.IsCompact := by
  let := τ.toTopologicalSpace
  let := σ.toTopologicalSpace
  let e := hf.toPointMap.homeomorph
  rw [isCompact_iff_compactSpace, isCompact_iff_compactSpace]
  exact ⟨fun hc ↦ e.surjective.compactSpace e.continuous,
    fun hc ↦ e.symm.surjective.compactSpace e.symm.continuous⟩

/-- Maximal soft compactness is preserved by soft homeomorphisms. -/
theorem _root_.SoftMap.IsHomeomorph.isMaximalCompact_iff {Z : Type u₁} {E : Type v₁} {Y : Type u₂}
    {E' : Type v₂} {τ : SoftTopology Z E} {σ : SoftTopology Y E'} {f : SoftMap Z E Y E'}
    (hf : f.IsHomeomorph τ σ) : τ.IsMaximalCompact ↔ σ.IsMaximalCompact := by
  let := τ.toTopologicalSpace
  let := σ.toTopologicalSpace
  rw [isMaximalCompact_iff_toTopologicalSpace, isMaximalCompact_iff_toTopologicalSpace]
  exact PaperLib.TopologicalSpace.Homeomorph.isMaximalCompact_iff (hf.toPointMap.homeomorph)

end SoftCompactness

/-! ### Basic permanence and simple-extension compactness -/

section BasicCompact

variable {Z : Type u} {E : Type v}

/-- Soft compactness of a soft set is downward monotone in the soft topology (`τ₁ ≤ τ₂`). -/
theorem IsCompactSet.anti {τ₁ τ₂ : SoftTopology Z E} (h : τ₁ ≤ τ₂) {K : SoftSet Z E}
    (hK : τ₂.IsCompactSet K) : τ₁.IsCompactSet K :=
  fun S hS hcov ↦ hK S (fun U hU ↦ h U (hS U hU)) hcov

/-- Soft compactness of a soft topology is downward monotone (`τ₁ ≤ τ₂`). -/
theorem IsCompact.anti {τ₁ τ₂ : SoftTopology Z E} (h : τ₁ ≤ τ₂) (hτ₂ : τ₂.IsCompact) :
    τ₁.IsCompact :=
  IsCompactSet.anti h hτ₂

/-- The null soft set `⊥` is soft compact in every soft topology. -/
theorem isCompactSet_bot (τ : SoftTopology Z E) : τ.IsCompactSet ⊥ :=
  fun _ _ _ ↦ ⟨∅, by simp, bot_le⟩

/-- Every singleton soft point `SoftSet.singlePoint z e` is soft compact in every soft topology. -/
theorem isCompactSet_point (τ : SoftTopology Z E) (z : Z) (e : E) :
    τ.IsCompactSet (SoftSet.singlePoint z e) := by
  let := τ.toTopologicalSpace
  rw [isCompactSet_iff_isCompact_toPointSet, SoftSet.toPointSet_singlePoint]
  exact _root_.isCompact_singleton

/-- The binary join `K₁ ⊔ K₂` of two `τ`-compact soft sets is `τ`-compact. -/
theorem IsCompactSet.sup {τ : SoftTopology Z E} {K₁ K₂ : SoftSet Z E}
    (h₁ : τ.IsCompactSet K₁) (h₂ : τ.IsCompactSet K₂) : τ.IsCompactSet (K₁ ⊔ K₂) := by
  let := τ.toTopologicalSpace
  rw [isCompactSet_iff_isCompact_toPointSet, SoftSet.toPointSet_sup]
  exact _root_.IsCompact.union ((isCompactSet_iff_isCompact_toPointSet τ K₁).mp h₁)
    ((isCompactSet_iff_isCompact_toPointSet τ K₂).mp h₂)

/-- Every `τ`-closed soft set in a compact soft topology `τ` is `τ`-compact. -/
theorem IsCompact.isCompactSet_of_isClosed {τ : SoftTopology Z E} (hτ : τ.IsCompact)
    {F : SoftSet Z E} (hF : τ.IsClosed F) : τ.IsCompactSet F := by
  let := τ.toTopologicalSpace
  have hcs : CompactSpace (SoftPoint Z E) := (isCompact_iff_compactSpace τ).mp hτ
  rw [isCompactSet_iff_isCompact_toPointSet]
  have hFc : _root_.IsClosed F.toPointSet := by
    rw [isClosed_toTopologicalSpace_iff, SoftSet.ofPointSet_toPointSet]
    exact hF
  exact hFc.isCompact

/-- The indiscrete soft topology `⊥` is always soft compact. -/
theorem isCompact_indiscrete : (⊥ : SoftTopology Z E).IsCompact := by
  intro S hS htop
  by_cases hmem : (⊤ : SoftSet Z E) ∈ S
  · refine ⟨{⊤}, ?_, ?_⟩
    · simp [hmem]
    · simp
  · have hbot : sSup S = (⊥ : SoftSet Z E) := by
      refine sSup_eq_bot.mpr fun U hU ↦ ?_
      rcases bot_isOpen_iff.mp (hS U hU) with rfl | rfl
      · rfl
      · exact False.elim (hmem hU)
    refine ⟨∅, by simp, ?_⟩
    simpa only [Finset.coe_empty, sSup_empty, hbot] using htop

/-- The discrete soft topology `⊤` is soft compact if and only if `SoftPoint Z E` is finite. -/
theorem isCompact_discrete_iff : (⊤ : SoftTopology Z E).IsCompact ↔ Finite (SoftPoint Z E) := by
  rw [isCompact_iff_compactSpace, toTopologicalSpace_top]
  let _ : TopologicalSpace (SoftPoint Z E) := ⊥
  let _ : DiscreteTopology (SoftPoint Z E) := discreteTopology_bot (SoftPoint Z E)
  refine ⟨fun h ↦ finite_univ_iff.mp h.isCompact_univ.finite_of_discrete, fun _ ↦ inferInstance⟩

/-- The soft image `f.image K` of a `τ`-compact soft set `K` under a soft continuous map
`f : SoftMap Z E Y E'` is `σ`-compact. -/
theorem IsCompactSet.image {Y : Type u₂} {E' : Type v₂} {τ : SoftTopology Z E}
    {σ : SoftTopology Y E'} {f : SoftMap Z E Y E'} (hf : f.IsContinuous τ σ)
    {K : SoftSet Z E} (hK : τ.IsCompactSet K) : σ.IsCompactSet (f.image K) := by
  let := τ.toTopologicalSpace
  let := σ.toTopologicalSpace
  rw [isCompactSet_iff_isCompact_toPointSet, SoftMap.toPointSet_image]
  exact @_root_.IsCompact.image _ _ τ.toTopologicalSpace σ.toTopologicalSpace K.toPointSet
    f.toPointMap ((isCompactSet_iff_isCompact_toPointSet τ K).mp hK)
    (SoftMap.isContinuous_iff_continuous_toPointMap.mp hf)

/-- Extending a compact soft topology `τ` by a soft set `Y` preserves soft compactness if and
only if the complement `Yᶜ` is `τ`-compact. -/
theorem simpleExtension_isCompact_iff {τ : SoftTopology Z E} (hτ : τ.IsCompact)
    (Y : SoftSet Z E) : (τ.simpleExtension Y).IsCompact ↔ τ.IsCompactSet Yᶜ := by
  let := τ.toTopologicalSpace
  have hcs : CompactSpace (SoftPoint Z E) := (isCompact_iff_compactSpace τ).mp hτ
  rw [isCompact_iff_compactSpace, isCompactSet_iff_isCompact_toPointSet,
    toTopologicalSpace_simpleExtension, ← PaperLib.TopologicalSpace.simpleExtension_def,
    SoftSet.toPointSet_compl]
  exact @PaperLib.TopologicalSpace.simpleExtension_compactSpace_iff (SoftPoint Z E)
    τ.toTopologicalSpace hcs Y.toPointSet

end BasicCompact

/-! ### Characterizations and separation of maximal compact soft topologies -/

section MaximalCompactChar

variable {Z : Type u} {E : Type v}

/-- In a maximal compact soft topology, every soft compact set is soft closed. -/
theorem IsMaximalCompact.isClosed_of_isCompactSet {τ : SoftTopology Z E}
    (h : τ.IsMaximalCompact) {K : SoftSet Z E} (hK : τ.IsCompactSet K) : τ.IsClosed K := by
  let := τ.toTopologicalSpace
  have hmax : @PaperLib.TopologicalSpace.IsMaximalCompact (SoftPoint Z E) τ.toTopologicalSpace :=
    (isMaximalCompact_iff_toTopologicalSpace τ).mp h
  rw [← SoftSet.ofPointSet_toPointSet K, ← isClosed_toTopologicalSpace_iff]
  exact hmax.isClosed_of_isCompact ((isCompactSet_iff_isCompact_toPointSet τ K).mp hK)

/-- In a maximal compact soft topology, a soft set is soft compact if and only if it is soft
closed. -/
theorem IsMaximalCompact.isCompactSet_iff_isClosed {τ : SoftTopology Z E}
    (h : τ.IsMaximalCompact) {K : SoftSet Z E} : τ.IsCompactSet K ↔ τ.IsClosed K :=
  ⟨h.isClosed_of_isCompactSet, h.isCompact.isCompactSet_of_isClosed⟩

/-- A soft topology `τ` is maximal compact if and only if its soft compact sets coincide with
its soft closed sets. -/
theorem isMaximalCompact_iff_isCompactSet_iff_isClosed (τ : SoftTopology Z E) :
    τ.IsMaximalCompact ↔ ∀ K : SoftSet Z E, τ.IsCompactSet K ↔ τ.IsClosed K := by
  let := τ.toTopologicalSpace
  rw [isMaximalCompact_iff_toTopologicalSpace,
    @PaperLib.TopologicalSpace.isMaximalCompact_iff_isCompact_iff_isClosed (SoftPoint Z E)
      τ.toTopologicalSpace]
  refine ⟨fun h K ↦ ?_, fun h S ↦ ?_⟩
  · rw [isCompactSet_iff_isCompact_toPointSet, ← SoftSet.ofPointSet_toPointSet K,
      ← isClosed_toTopologicalSpace_iff]
    exact h K.toPointSet
  · have hK := h (SoftSet.ofPointSet S)
    rw [isCompactSet_iff_isCompact_toPointSet, SoftSet.toPointSet_ofPointSet,
      ← isClosed_toTopologicalSpace_iff] at hK
    exact hK

/-- Every maximal compact soft topology is soft $T_1$. -/
theorem IsMaximalCompact.isT1 {τ : SoftTopology Z E} (h : τ.IsMaximalCompact) : τ.IsT1 :=
  isT1_of_isClosed_point fun z e ↦ h.isClosed_of_isCompactSet (isCompactSet_point τ z e)

/-- Every soft continuous map from a compact soft topology into a maximal compact soft topology
sends soft closed sets to soft closed sets. -/
theorem IsMaximalCompact.isClosedMap_of_isContinuous {Y : Type u₂} {E' : Type v₂}
    {τ : SoftTopology Z E} {σ : SoftTopology Y E'} (hσ : σ.IsMaximalCompact) (hτ : τ.IsCompact)
    {f : SoftMap Z E Y E'} (hf : f.IsContinuous τ σ) :
    ∀ F, τ.IsClosed F → σ.IsClosed (f.image F) :=
  fun _ hF ↦ hσ.isClosed_of_isCompactSet ((hτ.isCompactSet_of_isClosed hF).image hf)

/-- Every continuous bijective soft function from a compact soft topology onto a maximal compact
soft topology is a soft open map. -/
theorem IsMaximalCompact.isOpenMap_of_isContinuous_bijective {Y : Type u₂} {E' : Type v₂}
    {τ : SoftTopology Z E} {σ : SoftTopology Y E'} (hσ : σ.IsMaximalCompact) (hτ : τ.IsCompact)
    {f : SoftMap Z E Y E'} (hf : f.IsContinuous τ σ) (hbij : f.Bijective) :
    f.IsOpenMap τ σ :=
  (SoftMap.isOpenMap_iff_isClosedMap_of_bijective hbij).mpr
    (hσ.isClosedMap_of_isContinuous hτ hf)

/-- Every continuous bijective soft function from a compact soft topology onto a maximal compact
soft topology is a soft homeomorphism. -/
theorem IsMaximalCompact.isHomeomorph_of_isContinuous_bijective {Y : Type u₂} {E' : Type v₂}
    {τ : SoftTopology Z E} {σ : SoftTopology Y E'} (hσ : σ.IsMaximalCompact) (hτ : τ.IsCompact)
    {f : SoftMap Z E Y E'} (hf : f.IsContinuous τ σ) (hbij : f.Bijective) :
    f.IsHomeomorph τ σ :=
  ⟨hf, hσ.isOpenMap_of_isContinuous_bijective hτ hf hbij, hbij⟩

/-- A compact soft topology `τ` over `(Z : Type u)` and `(E : Type v)` is maximal compact if
and only if every continuous bijective soft function onto `τ` from any compact soft topology
`σ` over types in universes `u, v` is a soft open map. The `hτ : τ.IsCompact` hypothesis is
sharp: see `SoftTopology.vacuous_continuous_bijective_discrete_nat_unit`. -/
theorem isMaximalCompact_iff_isContinuous_bijective_isOpenMap {Z : Type u} {E : Type v}
    {τ : SoftTopology Z E} (hτ : τ.IsCompact) :
    τ.IsMaximalCompact ↔
      ∀ {Y : Type u} {E' : Type v} {σ : SoftTopology Y E'}, σ.IsCompact →
        ∀ (f : SoftMap Y E' Z E), f.IsContinuous σ τ → f.Bijective → f.IsOpenMap σ τ := by
  constructor
  · intro hmax _ _ _ hσ f hf hbij
    exact hmax.isOpenMap_of_isContinuous_bijective hσ hf hbij
  · intro hopen
    rw [isMaximalCompact_iff]
    refine ⟨hτ, fun τ' hlt hτ' ↦ ?_⟩
    have hid_cont : (SoftMap.id Z E).IsContinuous τ' τ :=
      SoftMap.isContinuous_id_iff_le.mpr hlt.le
    have hid_open : (SoftMap.id Z E).IsOpenMap τ' τ :=
      hopen hτ' (SoftMap.id Z E) hid_cont SoftMap.bijective_id
    exact hlt.not_ge (SoftMap.isOpenMap_id_iff_le.mp hid_open)

/-- A compact soft topology `τ` over `(Z : Type u)` and `(E : Type v)` is maximal compact if
and only if every continuous bijective soft function onto `τ` from any compact soft topology
`σ` over types in universes `u, v` is a soft homeomorphism. -/
theorem isMaximalCompact_iff_isContinuous_bijective_isHomeomorph {Z : Type u} {E : Type v}
    {τ : SoftTopology Z E} (hτ : τ.IsCompact) :
    τ.IsMaximalCompact ↔
      ∀ {Y : Type u} {E' : Type v} {σ : SoftTopology Y E'}, σ.IsCompact →
        ∀ (f : SoftMap Y E' Z E), f.IsContinuous σ τ → f.Bijective → f.IsHomeomorph σ τ := by
  rw [isMaximalCompact_iff_isContinuous_bijective_isOpenMap hτ]
  exact ⟨fun h _ _ _ hσ f hf hbij ↦ ⟨hf, h hσ f hf hbij, hbij⟩,
    fun h _ _ _ hσ f hf hbij ↦ (h hσ f hf hbij).isOpenMap⟩

/-- Four-way `List.TFAE` equivalence for a compact soft topology `τ`: maximal compactness,
coincidence of soft compact and soft closed sets, openness of every continuous soft bijection
onto `τ` from a compact soft space, and homeomorphism of every continuous soft bijection onto `τ`
from a compact soft space. -/
theorem isMaximalCompact_tfae {Z : Type u} {E : Type v} {τ : SoftTopology Z E}
    (hτ : τ.IsCompact) :
    List.TFAE
      [τ.IsMaximalCompact,
        ∀ K : SoftSet Z E, τ.IsCompactSet K ↔ τ.IsClosed K,
        ∀ {Y : Type u} {E' : Type v} {σ : SoftTopology Y E'}, σ.IsCompact →
          ∀ (f : SoftMap Y E' Z E), f.IsContinuous σ τ → f.Bijective → f.IsOpenMap σ τ,
        ∀ {Y : Type u} {E' : Type v} {σ : SoftTopology Y E'}, σ.IsCompact →
          ∀ (f : SoftMap Y E' Z E), f.IsContinuous σ τ → f.Bijective → f.IsHomeomorph σ τ] := by
  refine List.tfae_of_forall (b := τ.IsMaximalCompact) fun P hP ↦ ?_
  rcases List.mem_cons.mp hP with rfl | hP
  · exact Iff.rfl
  rcases List.mem_cons.mp hP with rfl | hP
  · exact (isMaximalCompact_iff_isCompactSet_iff_isClosed τ).symm
  rcases List.mem_cons.mp hP with rfl | hP
  · exact (isMaximalCompact_iff_isContinuous_bijective_isOpenMap hτ).symm
  rcases List.mem_singleton.mp hP with rfl
  exact (isMaximalCompact_iff_isContinuous_bijective_isHomeomorph hτ).symm

/-- In any soft $T_2$ topology, every soft compact set is soft closed. -/
theorem IsT2.isClosed_of_isCompactSet {τ : SoftTopology Z E} (ht2 : τ.IsT2)
    {K : SoftSet Z E} (hK : τ.IsCompactSet K) : τ.IsClosed K := by
  let := τ.toTopologicalSpace
  have hhaus : T2Space (SoftPoint Z E) := (isT2_iff_t2Space τ).mp ht2
  rw [← SoftSet.ofPointSet_toPointSet K, ← isClosed_toTopologicalSpace_iff]
  exact @_root_.IsCompact.isClosed (SoftPoint Z E) τ.toTopologicalSpace hhaus K.toPointSet
    ((isCompactSet_iff_isCompact_toPointSet τ K).mp hK)

/-- In a stable soft $T_2$ topology, every soft compact set is soft closed.
(Stability is redundant; see `SoftTopology.IsT2.isClosed_of_isCompactSet`.) -/
theorem IsStable.isClosed_of_isCompactSet_of_isT2 {τ : SoftTopology Z E}
    (_hs : τ.IsStable) (ht2 : τ.IsT2) {K : SoftSet Z E} (hK : τ.IsCompactSet K) :
    τ.IsClosed K :=
  ht2.isClosed_of_isCompactSet hK

/-- Every compact soft $T_2$ topology is maximal compact. -/
theorem isMaximalCompact_of_isCompact_isT2 {τ : SoftTopology Z E}
    (hc : τ.IsCompact) (ht2 : τ.IsT2) : τ.IsMaximalCompact :=
  (isMaximalCompact_iff_isCompactSet_iff_isClosed τ).mpr fun _ ↦
    ⟨ht2.isClosed_of_isCompactSet, hc.isCompactSet_of_isClosed⟩

/-- Every stable compact soft $T_2$ topology is maximal compact.
(Stability is redundant; see `SoftTopology.isMaximalCompact_of_isCompact_isT2`.) -/
theorem isMaximalCompact_of_isStable_isCompact_isT2 {τ : SoftTopology Z E}
    (_hs : τ.IsStable) (hc : τ.IsCompact) (ht2 : τ.IsT2) : τ.IsMaximalCompact :=
  isMaximalCompact_of_isCompact_isT2 hc ht2

end MaximalCompactChar

/-! ### Alexandroff and cofinite soft topologies and sharpness witnesses -/

section Witnesses

variable {Z : Type u} {E : Type v}

/-- The **Alexandroff soft topology** `alexandroff a` on `(Z, E)` with distinguished soft point
`a : SoftPoint Z E`: a soft set `U` is open if and only if `a ∉ U` or `Uᶜ.toPointSet` is
finite. -/
@[expose]
def alexandroff (a : SoftPoint Z E) : SoftTopology Z E :=
  ofTopologicalSpace (PaperLib.TopologicalSpace.alexandroffTopology a)

/-- Definitional unfolding of `SoftTopology.alexandroff`. -/
theorem alexandroff_def (a : SoftPoint Z E) :
    alexandroff a = ofTopologicalSpace (PaperLib.TopologicalSpace.alexandroffTopology a) :=
  rfl

/-- The crisp topology associated with `SoftTopology.alexandroff a` is
`PaperLib.TopologicalSpace.alexandroffTopology a`. -/
@[simp]
theorem toTopologicalSpace_alexandroff (a : SoftPoint Z E) :
    (alexandroff a).toTopologicalSpace = PaperLib.TopologicalSpace.alexandroffTopology a :=
  toTopologicalSpace_ofTopologicalSpace _

/-- A soft set `U` is open in `SoftTopology.alexandroff a` if and only if `a ∉ U` or
`Uᶜ.toPointSet` is finite. -/
@[simp]
theorem isOpen_alexandroff_iff (a : SoftPoint Z E) (U : SoftSet Z E) :
    (alexandroff a).IsOpen U ↔ a ∉ U ∨ Uᶜ.toPointSet.Finite := by
  rw [alexandroff_def, isOpen_ofTopologicalSpace_iff,
    PaperLib.TopologicalSpace.isOpen_alexandroffTopology_iff, SoftSet.mem_toPointSet_iff,
    SoftSet.toPointSet_compl]

/-- A soft set `F` is closed in `SoftTopology.alexandroff a` if and only if `a ∈ F` or
`F.toPointSet` is finite. -/
@[simp]
theorem isClosed_alexandroff_iff (a : SoftPoint Z E) (F : SoftSet Z E) :
    (alexandroff a).IsClosed F ↔ a ∈ F ∨ F.toPointSet.Finite := by
  rw [← isOpen_compl_iff, isOpen_alexandroff_iff, SoftSet.mem_compl, not_not, compl_compl]

/-- For every soft point `a : SoftPoint Z E`, `SoftTopology.alexandroff a` is soft compact. -/
theorem isCompact_alexandroff (a : SoftPoint Z E) : (alexandroff a).IsCompact := by
  rw [isCompact_iff_compactSpace, toTopologicalSpace_alexandroff]
  exact PaperLib.TopologicalSpace.compactSpace_alexandroffTopology a

/-- For every soft point `a : SoftPoint Z E`, `SoftTopology.alexandroff a` is soft $T_2$. -/
theorem isT2_alexandroff (a : SoftPoint Z E) : (alexandroff a).IsT2 := by
  rw [isT2_iff_t2Space, toTopologicalSpace_alexandroff]
  exact PaperLib.TopologicalSpace.t2Space_alexandroffTopology a

/-- For every soft point `a : SoftPoint Z E`, `SoftTopology.alexandroff a` is soft $T_1$. -/
theorem isT1_alexandroff (a : SoftPoint Z E) : (alexandroff a).IsT1 :=
  (isT2_alexandroff a).isT1

/-- For every soft point `a : SoftPoint Z E`, `SoftTopology.alexandroff a` is maximal compact. -/
theorem isMaximalCompact_alexandroff (a : SoftPoint Z E) : (alexandroff a).IsMaximalCompact :=
  isMaximalCompact_of_isCompact_isT2 (isCompact_alexandroff a) (isT2_alexandroff a)

/-- The **cofinite soft topology** `cofinite Z E` on `(Z, E)`: a soft set `U` is open if and
only if `U = ⊥` or `Uᶜ.toPointSet` is finite. -/
@[expose]
def cofinite (Z : Type u) (E : Type v) : SoftTopology Z E :=
  ofTopologicalSpace (@TopologicalSpace.cofinite (SoftPoint Z E))

/-- Definitional unfolding of `SoftTopology.cofinite`. -/
theorem cofinite_def (Z : Type u) (E : Type v) :
    cofinite Z E = ofTopologicalSpace (@TopologicalSpace.cofinite (SoftPoint Z E)) :=
  rfl

/-- The crisp topology associated with `SoftTopology.cofinite Z E` is
`TopologicalSpace.cofinite` on `SoftPoint Z E`. -/
@[simp]
theorem toTopologicalSpace_cofinite (Z : Type u) (E : Type v) :
    (cofinite Z E).toTopologicalSpace = @TopologicalSpace.cofinite (SoftPoint Z E) :=
  toTopologicalSpace_ofTopologicalSpace _

/-- A soft set `U` is open in `SoftTopology.cofinite Z E` if and only if `U = ⊥` or
`Uᶜ.toPointSet` is finite. -/
@[simp]
theorem isOpen_cofinite_iff (U : SoftSet Z E) :
    (cofinite Z E).IsOpen U ↔ U = ⊥ ∨ Uᶜ.toPointSet.Finite := by
  rw [cofinite_def, isOpen_ofTopologicalSpace_iff]
  change (U.toPointSet.Nonempty → (U.toPointSet)ᶜ.Finite) ↔ U = ⊥ ∨ Uᶜ.toPointSet.Finite
  rw [imp_iff_not_or, Set.not_nonempty_iff_eq_empty, ← SoftSet.toPointSet_bot,
    SoftSet.toPointSet_injective.eq_iff, SoftSet.toPointSet_compl]

/-- The cofinite soft topology `SoftTopology.cofinite Z E` is always soft compact. -/
theorem isCompact_cofinite (Z : Type u) (E : Type v) : (cofinite Z E).IsCompact := by
  by_cases hP : Nonempty (SoftPoint Z E)
  · obtain ⟨a⟩ := hP
    have hle : cofinite Z E ≤ alexandroff a := by
      intro U hU
      rw [isOpen_alexandroff_iff]
      rcases (isOpen_cofinite_iff U).mp hU with rfl | hfin
      · exact Or.inl (SoftSet.mem_bot.not.mpr id)
      · exact Or.inr hfin
    exact (isCompact_alexandroff a).anti hle
  · have : IsEmpty (SoftPoint Z E) := not_nonempty_iff.mp hP
    let := (cofinite Z E).toTopologicalSpace
    rw [isCompact_iff_compactSpace]
    exact @Finite.compactSpace (SoftPoint Z E) _ inferInstance

/-- The cofinite soft topology `SoftTopology.cofinite Z E` is always soft $T_1$. -/
theorem isT1_cofinite (Z : Type u) (E : Type v) : (cofinite Z E).IsT1 := by
  intro p q hpq
  refine ⟨(SoftSet.singlePoint q.point q.param)ᶜ, ?_, ?_, ?_⟩
  · rw [isOpen_cofinite_iff]
    refine Or.inr ?_
    rw [compl_compl, SoftSet.toPointSet_singlePoint]
    exact Set.finite_singleton (⟨q.point, q.param⟩ : SoftPoint Z E)
  · rw [SoftSet.mem_compl, SoftSet.mem_singlePoint_iff]
    exact hpq
  · rw [SoftSet.mem_compl, SoftSet.mem_singlePoint_iff, not_not]

/-- Over `(ℕ, Unit)`, the discrete soft topology `⊤` is not soft compact. -/
theorem not_isCompact_discrete_nat_unit : ¬ (⊤ : SoftTopology ℕ Unit).IsCompact := by
  rw [isCompact_discrete_iff]
  intro hfin
  have hinj : Function.Injective (fun n : ℕ ↦ (⟨n, ()⟩ : SoftPoint ℕ Unit)) :=
    fun _ _ h ↦ (SoftPoint.ext_iff.mp h).1
  have hnat : Finite ℕ := Finite.of_injective _ hinj
  exact Set.infinite_univ (Set.finite_univ_iff.mpr hnat)

/-- Over `(ℕ, Unit)`, the discrete soft topology `⊤` is not maximal compact. -/
theorem not_isMaximalCompact_discrete_nat_unit :
    ¬ (⊤ : SoftTopology ℕ Unit).IsMaximalCompact :=
  fun h ↦ not_isCompact_discrete_nat_unit h.isCompact

/-- Over `(ℕ, Unit)`, the cofinite soft topology `SoftTopology.cofinite ℕ Unit` is compact and
soft $T_1$, yet fails to be maximal compact because `SoftTopology.alexandroff ⟨0, ()⟩` is a
strictly finer compact soft topology. -/
theorem not_isMaximalCompact_cofinite_nat_unit : ¬ (cofinite ℕ Unit).IsMaximalCompact := by
  intro hmax
  let a : SoftPoint ℕ Unit := ⟨0, ()⟩
  have hle : cofinite ℕ Unit ≤ alexandroff a := by
    intro U hU
    rw [isOpen_alexandroff_iff]
    rcases (isOpen_cofinite_iff U).mp hU with rfl | hfin
    · exact Or.inl (SoftSet.mem_bot.not.mpr id)
    · exact Or.inr hfin
  have hnotle : ¬ alexandroff a ≤ cofinite ℕ Unit := by
    intro hle'
    have hopen : (cofinite ℕ Unit).IsOpen (SoftSet.singlePoint 1 ()) :=
      hle' (SoftSet.singlePoint 1 ()) ((isOpen_alexandroff_iff a (SoftSet.singlePoint 1 ())).mpr
        (Or.inl fun h ↦ Nat.zero_ne_add_one 0
          (SoftPoint.ext_iff.mp (SoftSet.mem_singlePoint_iff.mp h)).1))
    rcases (isOpen_cofinite_iff (SoftSet.singlePoint 1 ())).mp hopen with hbot | hfin
    · exact SoftSet.singlePoint_ne_bot 1 () hbot
    · have huniv : (Set.univ : Set (SoftPoint ℕ Unit)).Finite := by
        have heq : (Set.univ : Set (SoftPoint ℕ Unit)) =
            insert ⟨1, ()⟩ (SoftSet.singlePoint 1 ())ᶜ.toPointSet := by
          ext p
          simp [em]
        rw [heq]
        exact hfin.insert ⟨1, ()⟩
      exact not_isCompact_discrete_nat_unit
        (isCompact_discrete_iff.mpr (Set.finite_univ_iff.mp huniv))
  have hlt : cofinite ℕ Unit < alexandroff a := lt_of_le_not_ge hle hnotle
  exact hmax.not_isCompact_of_lt hlt (isCompact_alexandroff a)

/-- Every continuous bijective soft function from any compact soft topology `σ` onto
`(⊤ : SoftTopology ℕ Unit)` is vacuously a soft open map, demonstrating that `hτ : τ.IsCompact`
is sharp in `SoftTopology.isMaximalCompact_iff_isContinuous_bijective_isOpenMap` and
`SoftTopology.isMaximalCompact_tfae`. -/
theorem vacuous_continuous_bijective_discrete_nat_unit :
    ∀ {Y : Type*} {E' : Type*} {σ : SoftTopology Y E'}, σ.IsCompact →
      ∀ (f : SoftMap Y E' ℕ Unit),
        f.IsContinuous σ (⊤ : SoftTopology ℕ Unit) → f.Bijective →
          f.IsOpenMap σ (⊤ : SoftTopology ℕ Unit) := by
  intro Y E' σ hσ f hf hbij
  exfalso
  have htop : f.image ⊤ = (⊤ : SoftSet ℕ Unit) :=
    SoftSet.toPointSet_injective (by simp [hbij.toPointMap.surjective.range_eq])
  have hc : (⊤ : SoftTopology ℕ Unit).IsCompact := by
    rw [isCompact_iff, ← htop]
    exact hσ.image hf
  exact not_isCompact_discrete_nat_unit hc

end Witnesses

end SoftTopology
