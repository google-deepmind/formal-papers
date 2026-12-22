module

public import PaperLib.Topology.Connected.Dendroid
public import PaperLib.Topology.Connected.PeanoContinuumExt
public import PaperLib.Topology.Connected.RegularCurve
public import PaperLib.Topology.Path.ArcConnected

/-!
# Dendrites: Unique Arcs, Intersection Connectedness, Regularity, and Finite-Boundary Bases

This module develops the structural theory of topological dendrites (`TopologicalSpace.IsDendrite`):
nontrivial Peano continua containing no simple closed curves (`TauCeti.IsJordanCurve`).

## Main declarations

- `TopologicalSpace.IsDendrite`, `TopologicalSpace.isDendrite_def`,
  `TopologicalSpace.isDendrite_iff`, `TopologicalSpace.IsDendrite.of_homeomorph`,
  `Homeomorph.isDendrite_iff`: dendrite predicate, accessor projections, and homeomorphism
  invariance.
- `TopologicalSpace.IsDendrite.existsUnique_isArcBetween`,
  `TopologicalSpace.IsDendrite.eq_of_isArcBetween`, `TopologicalSpace.dendriteArc`,
  `TopologicalSpace.IsDendrite.isArcBetween_dendriteArc`,
  `TopologicalSpace.IsDendrite.dendriteArc_symm`: unique embedded arcs `[a, b]` between distinct
  points in a dendrite.
- `TopologicalSpace.IsDendrite.subset_of_isArcBetween_of_isPreconnected`,
  `TopologicalSpace.IsDendrite.isPathConnected_of_isConnected`,
  `TopologicalSpace.IsDendrite.isPreconnected_inter`,
  `TopologicalSpace.IsDendrite.isConnected_inter`,
  `TopologicalSpace.IsDendrite.isContinuum_inter`,
  `TopologicalSpace.IsDendrite.isHereditarilyUnicoherent`,
  `TopologicalSpace.IsDendrite.isDendroid`,
  `TopologicalSpace.IsDendrite.locallyConnectedSpace_of_isConnected`,
  `TopologicalSpace.IsDendrite.of_isContinuum`,
  `TopologicalSpace.IsDendrite.of_isContinuum_nontrivial`: arc-convexity of preconnected sets,
  arcwise connectedness of connected subsets (Nadler Prop. 10.9), intersection connectedness
  (Nadler Thm. 10.10), hereditary unicoherence, and subdendrite inheritance.
- `TopologicalSpace.IsDendrite.frontier_connectedComponentIn_compl_subsingleton`,
  `TopologicalSpace.IsDendrite.existsUnique_mem_frontier_connectedComponentIn_compl`,
  `TopologicalSpace.IsDendrite.isRegularCurve`,
  `TopologicalSpace.IsDendrite.exists_isOpen_isConnected_frontier_finite`,
  `TopologicalSpace.IsDendrite.exists_isOpen_isConnected_closure_subset_frontier_finite`:
  single-boundary-point property of complementary components of continua, regularity of dendrites,
  and existence of a basis of connected open sets with finite boundary.
- `TopologicalSpace.isDendrite_unitInterval`, `TopologicalSpace.not_isDendrite_circle`:
  positive and negative witnesses.

## References

* Jorge M. Martínez-Montejano, Héctor Méndez, Yajaida N. Velázquez-Inzunza, *The hyperspace ω(f)
  when f is a transitive dendrite mapping*, arXiv:2502.02778 (2025) (source licensed under CC BY
  4.0).
-/

public section

namespace TopologicalSpace

section DefinitionAndAccessors

open Function Set Topology

/-- A topological space `X` is a *dendrite* if it is a nontrivial Peano continuum containing no
simple closed curves (`TauCeti.IsJordanCurve`). -/
def IsDendrite (X : Type*) [TopologicalSpace X] : Prop :=
  IsPeanoContinuum X ∧ Nontrivial X ∧ ∀ C : Set X, ¬ TauCeti.IsJordanCurve C

lemma isDendrite_def (X : Type*) [TopologicalSpace X] :
    IsDendrite X = (IsPeanoContinuum X ∧ Nontrivial X ∧ ∀ C : Set X, ¬ TauCeti.IsJordanCurve C) :=
  (rfl)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

@[simp, grind =]
lemma isDendrite_iff :
    IsDendrite X ↔ IsPeanoContinuum X ∧ Nontrivial X ∧ ∀ C : Set X, ¬ TauCeti.IsJordanCurve C :=
  Iff.rfl

lemma IsDendrite.isPeanoContinuum (hX : IsDendrite X) : IsPeanoContinuum X := hX.1

lemma IsDendrite.compactSpace (hX : IsDendrite X) : CompactSpace X := hX.1.compactSpace

lemma IsDendrite.connectedSpace (hX : IsDendrite X) : ConnectedSpace X := hX.1.connectedSpace

lemma IsDendrite.locallyConnectedSpace (hX : IsDendrite X) : LocallyConnectedSpace X :=
  hX.1.locallyConnectedSpace

lemma IsDendrite.metrizableSpace (hX : IsDendrite X) : TopologicalSpace.MetrizableSpace X :=
  hX.1.metrizableSpace

lemma IsDendrite.nontrivial (hX : IsDendrite X) : Nontrivial X := hX.2.1

lemma IsDendrite.t2Space (hX : IsDendrite X) : T2Space X := by
  have := hX.metrizableSpace
  infer_instance

lemma IsDendrite.secondCountableTopology (hX : IsDendrite X) : SecondCountableTopology X := by
  have := hX.compactSpace
  have := hX.metrizableSpace
  let := TopologicalSpace.metrizableSpaceMetric X
  infer_instance

lemma IsDendrite.pathConnectedSpace (hX : IsDendrite X) : PathConnectedSpace X :=
  hX.1.pathConnectedSpace

lemma IsDendrite.no_isJordanCurve (hX : IsDendrite X) :
    ∀ C : Set X, ¬ TauCeti.IsJordanCurve C := hX.2.2

/-- Being a dendrite is preserved under homeomorphisms. -/
theorem IsDendrite.of_homeomorph (hX : IsDendrite X) (e : X ≃ₜ Y) : IsDendrite Y := by
  have := hX.nontrivial
  refine ⟨(e.isPeanoContinuum_iff).mp hX.isPeanoContinuum, e.injective.nontrivial,
    fun C hC ↦ ?_⟩
  exact hX.no_isJordanCurve (e.symm '' C)
    ((TauCeti.isJordanCurve_image_homeomorph_iff e.symm).mpr hC)

/-- Homeomorphic topological spaces are dendrites simultaneously. -/
theorem _root_.Homeomorph.isDendrite_iff (e : X ≃ₜ Y) : IsDendrite X ↔ IsDendrite Y :=
  ⟨fun h ↦ h.of_homeomorph e, fun h ↦ h.of_homeomorph e.symm⟩

end DefinitionAndAccessors

section UniqueArcs

open Set

variable {X : Type*} [TopologicalSpace X]

/-- In a dendrite, any two distinct points are joined by a unique embedded arc. -/
theorem IsDendrite.existsUnique_isArcBetween (hX : IsDendrite X) {x y : X} (hxy : x ≠ y) :
    ∃! A : Set X, IsArcBetween A x y := by
  have := hX.t2Space
  obtain ⟨A, hA⟩ := hX.isPeanoContinuum.exists_isArcBetween hxy
  refine ⟨A, hA, fun B hB ↦ ?_⟩
  obtain ⟨f₁, hf₁, rfl, h₁0, h₁1⟩ := isArcBetween_iff.mp hB
  obtain ⟨f₂, hf₂, rfl, h₂0, h₂1⟩ := isArcBetween_iff.mp hA
  let α₁ : Path x y := ⟨⟨f₁, hf₁.continuous⟩, h₁0, h₁1⟩
  let α₂ : Path x y := ⟨⟨f₂, hf₂.continuous⟩, h₂0, h₂1⟩
  exact Path.range_eq_of_no_isJordanCurve (α₁ := α₁) (α₂ := α₂)
    (fun C _ ↦ hX.no_isJordanCurve C) hf₁.injective hf₂.injective (subset_univ _) (subset_univ _)

/-- In a dendrite, any two embedded arcs sharing the same endpoints coincide. -/
theorem IsDendrite.eq_of_isArcBetween (hX : IsDendrite X) {A₁ A₂ : Set X} {x y : X}
    (h₁ : IsArcBetween A₁ x y) (h₂ : IsArcBetween A₂ x y) : A₁ = A₂ :=
  (hX.existsUnique_isArcBetween h₁.ne).unique h₁ h₂

/-- The canonical arc `[a, b]` between `a` and `b` (`{a}` when `a = b`, and the embedded arc when
one exists, which is unique in any dendrite). -/
noncomputable def dendriteArc (a b : X) : Set X :=
  @dite _ (∃ A : Set X, IsArcBetween A a b) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ {a})

lemma dendriteArc_def (a b : X) :
    dendriteArc a b =
      @dite _ (∃ A : Set X, IsArcBetween A a b) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ {a}) :=
  (rfl)

@[simp, grind =]
lemma dendriteArc_self (a : X) : dendriteArc a a = {a} := by
  have hno : ¬ ∃ A : Set X, IsArcBetween A a a := fun ⟨_, h⟩ ↦ h.ne rfl
  rw [dendriteArc_def]
  exact dite_eq_right hno

/-- In a dendrite `X`, for `a ≠ b`, `dendriteArc a b` is an arc between `a` and `b`. -/
theorem IsDendrite.isArcBetween_dendriteArc (hX : IsDendrite X) {a b : X} (hab : a ≠ b) :
    IsArcBetween (dendriteArc a b) a b := by
  obtain ⟨A, hA, -⟩ := hX.existsUnique_isArcBetween hab
  have hex : ∃ A : Set X, IsArcBetween A a b := ⟨A, hA⟩
  rw [dendriteArc_def, dite_eq_left hex]
  exact Classical.choose_spec hex

/-- In a dendrite `X`, any arc `A` between `a` and `b` equals `dendriteArc a b`. -/
theorem IsDendrite.dendriteArc_eq_of_isArcBetween (hX : IsDendrite X) {A : Set X} {a b : X}
    (hA : IsArcBetween A a b) : dendriteArc a b = A :=
  hX.eq_of_isArcBetween (hX.isArcBetween_dendriteArc hA.ne) hA

/-- In a dendrite `X`, `dendriteArc a b = dendriteArc b a`. -/
theorem IsDendrite.dendriteArc_symm (hX : IsDendrite X) (a b : X) :
    dendriteArc a b = dendriteArc b a := by
  by_cases hab : a = b
  · subst hab; rfl
  · exact hX.dendriteArc_eq_of_isArcBetween (hX.isArcBetween_dendriteArc (Ne.symm hab)).symm

lemma IsDendrite.fst_mem_dendriteArc (hX : IsDendrite X) (a b : X) : a ∈ dendriteArc a b := by
  by_cases hab : a = b
  · subst hab; simp
  · exact (hX.isArcBetween_dendriteArc hab).fst_mem

lemma IsDendrite.snd_mem_dendriteArc (hX : IsDendrite X) (a b : X) : b ∈ dendriteArc a b := by
  by_cases hab : a = b
  · subst hab; simp
  · exact (hX.isArcBetween_dendriteArc hab).snd_mem

/-- In a dendrite `X`, `dendriteArc a b` is always a continuum. -/
theorem IsDendrite.isContinuum_dendriteArc (hX : IsDendrite X) (a b : X) :
    IsContinuum (dendriteArc a b) := by
  by_cases hab : a = b
  · subst hab
    rw [dendriteArc_self]
    exact isContinuum_iff.mpr ⟨singleton_nonempty a, isCompact_singleton, isConnected_singleton⟩
  · exact (hX.isArcBetween_dendriteArc hab).isContinuum

end UniqueArcs

section ArcConvexityAndIntersections

open Set

variable {X : Type*} [TopologicalSpace X]

/-- **Arc-convexity in dendrites**: every preconnected subset `K ⊆ X` of a dendrite contains any
embedded arc between any two points of `K`. -/
theorem IsDendrite.subset_of_isArcBetween_of_isPreconnected (hX : IsDendrite X) {K A : Set X}
    {x y : X} (hK : IsPreconnected K) (hxK : x ∈ K) (hyK : y ∈ K)
    (hA : IsArcBetween A x y) : A ⊆ K := by
  have := hX.t2Space
  have := hX.locallyConnectedSpace
  intro z hzA
  by_contra hz_not_K
  have hzx : z ≠ x := fun h ↦ hz_not_K (h ▸ hxK)
  have hzy : z ≠ y := fun h ↦ hz_not_K (h ▸ hyK)
  have hzc_open : IsOpen ({z}ᶜ : Set X) := isClosed_singleton.isOpen_compl
  let Ω : Set X := connectedComponentIn ({z}ᶜ) x
  have hΩ_open : IsOpen Ω := hzc_open.connectedComponentIn
  have hΩ_conn : IsConnected Ω := isConnected_connectedComponentIn_iff.mpr hzx.symm
  have hΩ'_eq : ({z}ᶜ : Set X) \ Ω =
      ⋃ w ∈ ({z}ᶜ : Set X) \ Ω, connectedComponentIn ({z}ᶜ) w := by
    ext u; simp only [mem_sdiff, mem_iUnion, exists_prop]
    refine ⟨fun hu ↦ ⟨u, hu, mem_connectedComponentIn hu.1⟩, ?_⟩
    rintro ⟨w, hw, huw⟩
    refine ⟨connectedComponentIn_subset ({z}ᶜ) w huw, fun huΩ ↦ hw.2 ?_⟩
    dsimp only [Ω] at huΩ ⊢
    rw [connectedComponentIn_eq huΩ, ← connectedComponentIn_eq huw]
    exact mem_connectedComponentIn hw.1
  have hΩ'_open : IsOpen (({z}ᶜ : Set X) \ Ω) :=
    hΩ'_eq ▸ isOpen_biUnion fun _ _ ↦ hzc_open.connectedComponentIn
  have hy_not_Ω : y ∉ Ω := fun hyΩ ↦ by
    obtain ⟨B, hBΩ, hB⟩ :=
      hX.isPeanoContinuum.exists_isArcBetween_of_isOpen_isConnected hΩ_open hΩ_conn
        (mem_connectedComponentIn hzx.symm) hyΩ hA.ne
    have hBA : B = A := hX.eq_of_isArcBetween hB hA
    exact connectedComponentIn_subset ({z}ᶜ) x (hBΩ (hBA.symm ▸ hzA)) rfl
  have hK_sub : K ⊆ Ω ∪ (({z}ᶜ : Set X) \ Ω) := fun w hwK ↦ by
    have hwz : w ∈ ({z}ᶜ : Set X) := fun h ↦ hz_not_K ((mem_singleton_iff.mp h) ▸ hwK)
    exact by_cases (fun hwΩ : w ∈ Ω ↦ Or.inl hwΩ) fun hwΩ ↦ Or.inr ⟨hwz, hwΩ⟩
  obtain ⟨w, -, hwΩ, hw_notΩ⟩ := hK Ω (({z}ᶜ : Set X) \ Ω) hΩ_open hΩ'_open hK_sub
    ⟨x, hxK, mem_connectedComponentIn hzx.symm⟩ ⟨y, hyK, hzy.symm, hy_not_Ω⟩
  exact hw_notΩ.2 hwΩ

/-- Every preconnected subset `K` of a dendrite contains `dendriteArc x y` for all `x, y ∈ K`. -/
theorem IsDendrite.dendriteArc_subset_of_isPreconnected (hX : IsDendrite X) {K : Set X}
    (hK : IsPreconnected K) {x y : X} (hxK : x ∈ K) (hyK : y ∈ K) : dendriteArc x y ⊆ K := by
  by_cases hxy : x = y
  · subst hxy; simpa using hxK
  · exact hX.subset_of_isArcBetween_of_isPreconnected hK hxK hyK
      (hX.isArcBetween_dendriteArc hxy)

/-- **Nadler Proposition 10.9**: every connected subset of a dendrite is path-connected (and
arcwise connected). -/
theorem IsDendrite.isPathConnected_of_isConnected (hX : IsDendrite X) {K : Set X}
    (hK : IsConnected K) : IsPathConnected K := by
  obtain ⟨x₀, hx₀⟩ := hK.nonempty
  refine ⟨x₀, hx₀, fun y hy ↦ ?_⟩
  by_cases hyx : y = x₀
  · subst hyx; exact JoinedIn.refl hx₀
  · have harc := hX.isArcBetween_dendriteArc (Ne.symm hyx)
    have hsub := hX.subset_of_isArcBetween_of_isPreconnected hK.isPreconnected hx₀ hy harc
    obtain ⟨f, hf, hrng, h0, h1⟩ := isArcBetween_iff.mp harc
    refine ⟨⟨⟨f, hf.continuous⟩, h0, h1⟩, fun t ↦ hsub (hrng ▸ mem_range_self t)⟩

/-- **Nadler Theorem 10.10**: the intersection of any two preconnected subsets of a dendrite is
preconnected. -/
theorem IsDendrite.isPreconnected_inter (hX : IsDendrite X) {A B : Set X}
    (hA : IsPreconnected A) (hB : IsPreconnected B) : IsPreconnected (A ∩ B) := by
  rcases (A ∩ B).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · rw [hemp]; exact isPreconnected_empty
  · refine IsPathConnected.isConnected ⟨x₀, hx₀, fun y hy ↦ ?_⟩ |>.isPreconnected
    by_cases hyx : y = x₀
    · subst hyx; exact JoinedIn.refl hx₀
    · have harc := hX.isArcBetween_dendriteArc (Ne.symm hyx)
      have hsubA := hX.subset_of_isArcBetween_of_isPreconnected hA hx₀.1 hy.1 harc
      have hsubB := hX.subset_of_isArcBetween_of_isPreconnected hB hx₀.2 hy.2 harc
      obtain ⟨f, hf, hrng, h0, h1⟩ := isArcBetween_iff.mp harc
      refine ⟨⟨⟨f, hf.continuous⟩, h0, h1⟩, fun t ↦ ?_⟩
      have hft := hrng ▸ mem_range_self t
      exact ⟨hsubA hft, hsubB hft⟩

/-- The intersection of two connected subsets of a dendrite is connected whenever it is nonempty. -/
theorem IsDendrite.isConnected_inter (hX : IsDendrite X) {A B : Set X}
    (hA : IsConnected A) (hB : IsConnected B) (hne : (A ∩ B).Nonempty) :
    IsConnected (A ∩ B) :=
  ⟨hne, hX.isPreconnected_inter hA.isPreconnected hB.isPreconnected⟩

/-- The intersection of two continua in a dendrite is a continuum whenever it is nonempty. -/
theorem IsDendrite.isContinuum_inter (hX : IsDendrite X) {A B : Set X}
    (hA : IsContinuum A) (hB : IsContinuum B) (hne : (A ∩ B).Nonempty) :
    IsContinuum (A ∩ B) := by
  have := hX.t2Space
  exact ⟨hne, hA.isCompact.inter_right hB.isClosed,
    hX.isConnected_inter hA.isConnected hB.isConnected hne⟩

/-- Every dendrite is hereditarily unicoherent. -/
theorem IsDendrite.isHereditarilyUnicoherent (hX : IsDendrite X) :
    IsHereditarilyUnicoherent X := by
  intro A B hA hB
  rcases (A ∩ B).eq_empty_or_nonempty with hemp | hne
  · exact Or.inl hemp
  · exact Or.inr (hX.isContinuum_inter hA hB hne)

/-- Every dendrite is a dendroid. -/
theorem IsDendrite.isDendroid (hX : IsDendrite X) : IsDendroid X :=
  ⟨⟨hX.compactSpace, hX.connectedSpace, hX.metrizableSpace⟩,
    hX.pathConnectedSpace, hX.isHereditarilyUnicoherent⟩

/-- Every connected subset of a dendrite is locally connected in the subspace topology. -/
theorem IsDendrite.locallyConnectedSpace_of_isConnected (hX : IsDendrite X) {K : Set X}
    (hK : IsConnected K) : LocallyConnectedSpace K := by
  have := hX.locallyConnectedSpace
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro x U hU
  obtain ⟨W, hW_nhds, hW_sub⟩ := mem_nhds_induced Subtype.val x U |>.mp hU
  obtain ⟨V, hV_nhds, hVc, hVW⟩ :=
    locallyConnectedSpace_iff_connected_subsets.mp ‹LocallyConnectedSpace X› (x : X) W hW_nhds
  refine ⟨Subtype.val ⁻¹' V, continuous_subtypeVal.continuousAt hV_nhds, ?_, ?_⟩
  · have himg : (Subtype.val : K → X) '' ((Subtype.val : K → X) ⁻¹' V) = K ∩ V := by
      rw [Subtype.image_preimage_coe, inter_comm]
    have hV_conn : IsConnected V := ⟨⟨(x : X), mem_of_mem_nhds hV_nhds⟩, hVc⟩
    have hKV : IsConnected (K ∩ V) :=
      hX.isConnected_inter hK hV_conn ⟨(x : X), x.property, mem_of_mem_nhds hV_nhds⟩
    exact Topology.IsInducing.subtypeVal.isPreconnected_image.mp (himg ▸ hKV).isPreconnected
  · exact (preimage_mono hVW).trans hW_sub

/-- Every nontrivial continuum `K` in a dendrite is itself a dendrite under the subspace topology.
-/
theorem IsDendrite.of_isContinuum (hX : IsDendrite X) {K : Set X}
    (hK : IsContinuum K) [Nontrivial K] : IsDendrite K := by
  have := hX.metrizableSpace
  have hK_comp : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  have hK_conn : ConnectedSpace K := isConnected_iff_connectedSpace.mp hK.isConnected
  have hK_loc : LocallyConnectedSpace K := hX.locallyConnectedSpace_of_isConnected hK.isConnected
  have hK_met : TopologicalSpace.MetrizableSpace K :=
    Topology.IsEmbedding.subtypeVal.metrizableSpace
  refine ⟨⟨hK_comp, hK_conn, hK_loc, hK_met⟩, ‹Nontrivial K›, fun C hC ↦ ?_⟩
  have := hX.t2Space
  exact hX.no_isJordanCurve (Subtype.val '' C)
    (hC.image continuous_subtypeVal.continuousOn Subtype.val_injective.injOn)

/-- Variant of `IsDendrite.of_isContinuum` taking `K.Nontrivial` as an explicit hypothesis. -/
theorem IsDendrite.of_isContinuum_nontrivial (hX : IsDendrite X) {K : Set X}
    (hK : IsContinuum K) (hnt : K.Nontrivial) : IsDendrite K := by
  have : Nontrivial K := nontrivial_coe_sort.mpr hnt
  exact hX.of_isContinuum hK

end ArcConvexityAndIntersections

section RegularBasis

open Set

variable {X : Type*} [TopologicalSpace X]

/-- In a dendrite `X`, if `A` is closed, `q ∈ Aᶜ`, and `a ∈ frontier (connectedComponentIn Aᶜ q)`,
then `dendriteArc q a ∩ A = {a}`. -/
theorem IsDendrite.first_hit_mem_frontier_connectedComponentIn_compl (hX : IsDendrite X)
    {A : Set X} (hA_closed : IsClosed A) {q a : X} (hq : q ∈ Aᶜ)
    (ha : a ∈ frontier (connectedComponentIn (Aᶜ) q)) : dendriteArc q a ∩ A = {a} := by
  have := hX.t2Space
  have := hX.locallyConnectedSpace
  let M : Set X := connectedComponentIn (Aᶜ) q
  have hAc_open : IsOpen (Aᶜ) := hA_closed.isOpen_compl
  have hM_open : IsOpen M := hAc_open.connectedComponentIn
  have hM_conn : IsConnected M := isConnected_connectedComponentIn_iff.mpr hq
  have ha_cl : a ∈ closure M := ha.1
  have ha_not_M : a ∉ M := by rw [hM_open.frontier_eq] at ha; exact ha.2
  have ha_A : a ∈ A := by
    by_contra ha_Ac
    have hcomp_open : IsOpen (connectedComponentIn (Aᶜ) a) := hAc_open.connectedComponentIn
    obtain ⟨p, hp_comp, hp_M⟩ :=
      mem_closure_iff.mp ha_cl _ hcomp_open (mem_connectedComponentIn ha_Ac)
    have hMeq : connectedComponentIn (Aᶜ) a = M :=
      (connectedComponentIn_eq hp_comp).trans (connectedComponentIn_eq hp_M).symm
    exact ha_not_M (hMeq ▸ mem_connectedComponentIn ha_Ac)
  have hqa : q ≠ a := fun h ↦ hq (h ▸ ha_A)
  have harc := hX.isArcBetween_dendriteArc hqa
  obtain ⟨w, ⟨hw_arc, hw_A⟩, B, hB_sub, hB_arc, hB_inter⟩ :=
    harc.exists_subarc_inter_eq_singleton hA_closed hq ha_A
  have hwa : w = a := by
    by_contra hne
    have hO_nhds : ({w}ᶜ : Set X) ∈ nhds a :=
      isClosed_singleton.isOpen_compl.mem_nhds (Ne.symm hne)
    obtain ⟨O, hO_sub, hO_open, haO⟩ := mem_nhds_iff.mp hO_nhds
    let O₀ : Set X := connectedComponentIn O a
    have hO₀_open : IsOpen O₀ := hO_open.connectedComponentIn
    have hO₀_conn : IsConnected O₀ := isConnected_connectedComponentIn_iff.mpr haO
    have haO₀ : a ∈ O₀ := mem_connectedComponentIn haO
    have hw_not_O₀ : w ∉ O₀ := fun hwO₀ ↦
      hO_sub (connectedComponentIn_subset O a hwO₀) rfl
    obtain ⟨q', hq'O₀, hq'M⟩ := mem_closure_iff.mp ha_cl O₀ hO₀_open haO₀
    have hqq'_sub : dendriteArc q q' ⊆ M :=
      hX.dendriteArc_subset_of_isPreconnected hM_conn.isPreconnected (mem_connectedComponentIn hq)
        hq'M
    have hq'a_sub : dendriteArc q' a ⊆ O₀ :=
      hX.dendriteArc_subset_of_isPreconnected hO₀_conn.isPreconnected hq'O₀ haO₀
    have hU_pre : IsPreconnected (dendriteArc q q' ∪ dendriteArc q' a) :=
      (hX.isContinuum_dendriteArc q q').isPreconnected.union q'
        (hX.snd_mem_dendriteArc q q') (hX.fst_mem_dendriteArc q' a)
        (hX.isContinuum_dendriteArc q' a).isPreconnected
    have hqa_sub : dendriteArc q a ⊆ dendriteArc q q' ∪ dendriteArc q' a :=
      hX.dendriteArc_subset_of_isPreconnected hU_pre
        (Or.inl (hX.fst_mem_dendriteArc q q')) (Or.inr (hX.snd_mem_dendriteArc q' a))
    rcases hqa_sub hw_arc with hw_M | hw_O₀
    · exact connectedComponentIn_subset (Aᶜ) q (hqq'_sub hw_M) hw_A
    · exact hw_not_O₀ (hq'a_sub hw_O₀)
  subst hwa
  rwa [← hX.eq_of_isArcBetween hB_arc harc]

/-- In a dendrite `X`, for any closed preconnected subset `A` and `q : X`, the frontier of the
component `connectedComponentIn Aᶜ q` has at most one point. -/
theorem IsDendrite.frontier_connectedComponentIn_compl_subsingleton (hX : IsDendrite X)
    {A : Set X} (hA_closed : IsClosed A) (hA_pre : IsPreconnected A) (q : X) :
    (frontier (connectedComponentIn (Aᶜ) q)).Subsingleton := by
  by_cases hq : q ∈ Aᶜ
  · intro a ha b hb
    by_contra hab
    have hqa_inter := hX.first_hit_mem_frontier_connectedComponentIn_compl hA_closed hq ha
    have hqb_inter := hX.first_hit_mem_frontier_connectedComponentIn_compl hA_closed hq hb
    have hqa_A : a ∈ A := (hqa_inter.symm.subset (mem_singleton a)).2
    have hqb_A : b ∈ A := (hqb_inter.symm.subset (mem_singleton b)).2
    obtain ⟨f, hf, hrng, h0, h1⟩ := isArcBetween_iff.mp (hX.isArcBetween_dendriteArc hab)
    let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let c : X := f half
    have hc_arc : c ∈ dendriteArc a b := hrng ▸ mem_range_self half
    have hca : c ≠ a := fun h ↦ by
      have : half = 0 := hf.injective (h.trans h0.symm)
      have := congrArg (Subtype.val : unitInterval → ℝ) this; norm_num [half] at this
    have hcb : c ≠ b := fun h ↦ by
      have : half = 1 := hf.injective (h.trans h1.symm)
      have := congrArg (Subtype.val : unitInterval → ℝ) this; norm_num [half] at this
    have hc_A : c ∈ A :=
      hX.dendriteArc_subset_of_isPreconnected hA_pre hqa_A hqb_A hc_arc
    have hU_pre : IsPreconnected (dendriteArc q a ∪ dendriteArc q b) :=
      (hX.isContinuum_dendriteArc q a).isPreconnected.union q
        (hX.fst_mem_dendriteArc q a) (hX.fst_mem_dendriteArc q b)
        (hX.isContinuum_dendriteArc q b).isPreconnected
    have hab_sub : dendriteArc a b ⊆ dendriteArc q a ∪ dendriteArc q b :=
      hX.dendriteArc_subset_of_isPreconnected hU_pre
        (Or.inl (hX.snd_mem_dendriteArc q a)) (Or.inr (hX.snd_mem_dendriteArc q b))
    rcases hab_sub hc_arc with hc_qa | hc_qb
    · exact hca (mem_singleton_iff.mp (hqa_inter.subset ⟨hc_qa, hc_A⟩))
    · exact hcb (mem_singleton_iff.mp (hqb_inter.subset ⟨hc_qb, hc_A⟩))
  · have hM_empty : connectedComponentIn (Aᶜ) q = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun z hz ↦
        hq (connectedComponentIn_nonempty_iff.mp ⟨z, hz⟩)
    rw [hM_empty, frontier_empty]
    exact subsingleton_empty

/-- If `A` is closed, preconnected, and nonempty in a dendrite `X` and `q ∈ Aᶜ`, then the frontier
of `connectedComponentIn Aᶜ q` is a unique singleton `{a}`. -/
theorem IsDendrite.existsUnique_mem_frontier_connectedComponentIn_compl (hX : IsDendrite X)
    {A : Set X} (hA_closed : IsClosed A) (hA_ne : A.Nonempty) (hA_pre : IsPreconnected A)
    {q : X} (hq : q ∈ Aᶜ) :
    ∃! a : X, frontier (connectedComponentIn (Aᶜ) q) = {a} := by
  have := hX.connectedSpace
  let M : Set X := connectedComponentIn (Aᶜ) q
  have hM_ne : M.Nonempty := ⟨q, mem_connectedComponentIn hq⟩
  have hM_ne_univ : M ≠ univ := fun h_eq ↦ by
    obtain ⟨y, hyA⟩ := hA_ne
    have hyM : y ∈ M := h_eq ▸ mem_univ y
    exact connectedComponentIn_subset (Aᶜ) q hyM hyA
  obtain ⟨a, ha_fr⟩ := nonempty_frontier_iff.mpr ⟨hM_ne, hM_ne_univ⟩
  have hsub := hX.frontier_connectedComponentIn_compl_subsingleton hA_closed hA_pre q
  refine ⟨a, hsub.eq_singleton_of_mem ha_fr, fun b hb ↦ ?_⟩
  have hb_mem : b ∈ frontier M := hb.symm ▸ mem_singleton b
  exact hsub hb_mem ha_fr

private lemma frontier_connectedComponentIn_subset_of_isOpen
    [LocallyConnectedSpace X] {W : Set X} (hW : IsOpen W) (x : X) :
    frontier (connectedComponentIn W x) ⊆ frontier W := by
  let V : Set X := connectedComponentIn W x
  have hV_open : IsOpen V := hW.connectedComponentIn
  intro z hz
  rw [hV_open.frontier_eq] at hz
  rw [hW.frontier_eq]
  refine ⟨closure_mono (connectedComponentIn_subset W x) hz.1, fun hzW ↦ ?_⟩
  let V' : Set X := connectedComponentIn W z
  have hV'_open : IsOpen V' := hW.connectedComponentIn
  obtain ⟨w, hwV', hwV⟩ := mem_closure_iff.mp hz.1 V' hV'_open (mem_connectedComponentIn hzW)
  have hcomp_eq : connectedComponentIn W z = connectedComponentIn W x :=
    (connectedComponentIn_eq hwV').trans (connectedComponentIn_eq hwV).symm
  refine hz.2 ?_
  change z ∈ connectedComponentIn W x
  rw [← hcomp_eq]
  exact mem_connectedComponentIn hzW

/-- **Lemma 2.3 (Connected open finite-boundary basis)**: every open neighborhood `U` of `x` in a
dendrite `X` contains a connected open neighborhood `V` of `x` with finite boundary and
`closure V ⊆ U`. -/
theorem IsDendrite.exists_isOpen_isConnected_closure_subset_frontier_finite (hX : IsDendrite X)
    {x : X} {U : Set X} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ V : Set X, IsOpen V ∧ IsConnected V ∧ x ∈ V ∧ closure V ⊆ U ∧ (frontier V).Finite := by
  have := hX.compactSpace
  have := hX.connectedSpace
  have := hX.t2Space
  have := hX.locallyConnectedSpace
  by_cases hU_univ : U = univ
  · subst hU_univ
    exact ⟨univ, isOpen_univ, isConnected_univ, mem_univ x, subset_univ _, by simp⟩
  · obtain ⟨U₀, W₀, hU₀_open, hW₀_open, hxU₀, hUcW₀, hdisj₀⟩ :=
      normal_separation isClosed_singleton hU.isClosed_compl
        (disjoint_singleton_left.mpr (notMem_compl_iff.mpr hxU))
    have hU₀_cl : closure U₀ ⊆ U := by
      have hdisj_cl : Disjoint (closure U₀) W₀ := hdisj₀.closure_left hW₀_open
      exact fun z hz ↦ by_contra fun hzU ↦ disjoint_left.mp hdisj_cl hz (hUcW₀ hzU)
    let V₀ : Set X := connectedComponentIn U₀ x
    have hV₀_open : IsOpen V₀ := hU₀_open.connectedComponentIn
    have hV₀_conn : IsConnected V₀ := isConnected_connectedComponentIn_iff.mpr (hxU₀ rfl)
    have hV₀_cl : closure V₀ ⊆ U :=
      (closure_mono (connectedComponentIn_subset U₀ x)).trans hU₀_cl
    let A : Set X := closure V₀
    have hA_closed : IsClosed A := isClosed_closure
    have hA_pre : IsPreconnected A := hV₀_conn.isPreconnected.closure
    let K : Set X := Uᶜ
    have hK_comp : IsCompact K := hU.isClosed_compl.isCompact
    have hK_sub : K ⊆ ⋃ y ∈ K, connectedComponentIn (Aᶜ) y := fun y hyK ↦ by
      have hyAc : y ∈ Aᶜ := fun hyA ↦ hyK (hV₀_cl hyA)
      exact mem_iUnion₂.mpr ⟨y, hyK, mem_connectedComponentIn hyAc⟩
    obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hK_comp.elim_finite_subcover_image
      (fun y _ ↦ hA_closed.isOpen_compl.connectedComponentIn) hK_sub
    let W : Set X := (⋃ y ∈ t, closure (connectedComponentIn (Aᶜ) y))ᶜ
    have hW_open : IsOpen W :=
      (ht_fin.isClosed_biUnion fun _ _ ↦ isClosed_closure).isOpen_compl
    have hxW : x ∈ W := by
      simp only [W, mem_compl_iff, mem_iUnion, exists_prop, not_exists, not_and]
      intro y hy_t hx_cl
      have hyAc : y ∈ Aᶜ := fun hyA ↦ (ht_sub hy_t) (hV₀_cl hyA)
      obtain ⟨w, hwV₀, hwM⟩ :=
        mem_closure_iff.mp hx_cl V₀ hV₀_open (mem_connectedComponentIn (hxU₀ rfl))
      exact (connectedComponentIn_subset (Aᶜ) y hwM) (subset_closure hwV₀)
    have hWU : W ⊆ U := fun z hzW ↦ by_contra fun hzK ↦ by
      obtain ⟨y, hy_t, hyz⟩ := mem_iUnion₂.mp (ht_cov hzK)
      exact hzW (mem_iUnion₂.mpr ⟨y, hy_t, subset_closure hyz⟩)
    have hfrW_sub : frontier W ⊆ ⋃ y ∈ t, frontier (connectedComponentIn (Aᶜ) y) := by
      intro z hz
      rw [hW_open.frontier_eq] at hz
      have hz_clW : z ∈ closure W := hz.1
      have hz_notW : z ∈ ⋃ y ∈ t, closure (connectedComponentIn (Aᶜ) y) := by
        simpa [W] using hz.2
      obtain ⟨y, hy_t, hzy_cl⟩ := mem_iUnion₂.mp hz_notW
      refine mem_iUnion₂.mpr ⟨y, hy_t, ?_⟩
      have hMy_open : IsOpen (connectedComponentIn (Aᶜ) y) :=
        hA_closed.isOpen_compl.connectedComponentIn
      rw [hMy_open.frontier_eq]
      refine ⟨hzy_cl, fun hzy_M ↦ ?_⟩
      have hW_sub_Mc : W ⊆ (connectedComponentIn (Aᶜ) y)ᶜ := fun w hwW hwM ↦
        hwW (mem_iUnion₂.mpr ⟨y, hy_t, subset_closure hwM⟩)
      exact (hMy_open.isClosed_compl.closure_subset_iff.mpr hW_sub_Mc) hz_clW hzy_M
    have hfrW_fin : (frontier W).Finite :=
      (ht_fin.biUnion fun y _ ↦
        (hX.frontier_connectedComponentIn_compl_subsingleton hA_closed hA_pre y).finite).subset
        hfrW_sub
    let V : Set X := connectedComponentIn W x
    have hV_open : IsOpen V := hW_open.connectedComponentIn
    have hV_conn : IsConnected V := isConnected_connectedComponentIn_iff.mpr hxW
    have hV_sub_W : V ⊆ W := connectedComponentIn_subset W x
    have hV_cl : closure V ⊆ U := by
      have hW_cl : closure W ⊆ U := by
        intro z hz_cl
        by_contra hzK
        obtain ⟨y, hy_t, hzy⟩ := mem_iUnion₂.mp (ht_cov hzK)
        have hMy_open : IsOpen (connectedComponentIn (Aᶜ) y) :=
          hA_closed.isOpen_compl.connectedComponentIn
        have hW_sub_Mc : W ⊆ (connectedComponentIn (Aᶜ) y)ᶜ := fun w hwW hwM ↦
          hwW (mem_iUnion₂.mpr ⟨y, hy_t, subset_closure hwM⟩)
        exact (hMy_open.isClosed_compl.closure_subset_iff.mpr hW_sub_Mc) hz_cl hzy
      exact (closure_mono hV_sub_W).trans hW_cl
    exact ⟨V, hV_open, hV_conn, mem_connectedComponentIn hxW, hV_cl,
      hfrW_fin.subset (frontier_connectedComponentIn_subset_of_isOpen hW_open x)⟩

/-- **Lemma 2.3 (open neighborhood form)**: every open neighborhood `U` of `x` in a dendrite `X`
contains a connected open neighborhood `V` of `x` with finite boundary. -/
theorem IsDendrite.exists_isOpen_isConnected_frontier_finite (hX : IsDendrite X)
    {x : X} {U : Set X} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ V : Set X, IsOpen V ∧ IsConnected V ∧ x ∈ V ∧ V ⊆ U ∧ (frontier V).Finite := by
  obtain ⟨V, hVo, hVc, hxV, hVcl, hfr⟩ :=
    hX.exists_isOpen_isConnected_closure_subset_frontier_finite hU hxU
  exact ⟨V, hVo, hVc, hxV, subset_closure.trans hVcl, hfr⟩

/-- Every dendrite is a regular curve in the Menger–Urysohn sense. -/
theorem IsDendrite.isRegularCurve (hX : IsDendrite X) : IsRegularCurve X := by
  intro x U hU hxU
  obtain ⟨V, hVo, _, hxV, hVU, hfr⟩ := hX.exists_isOpen_isConnected_frontier_finite hU hxU
  exact ⟨V, hVo, hxV, hVU, hfr⟩

end RegularBasis

section Witnesses

open Set

/-- Positive witness: the closed unit interval `[0, 1]` is a dendrite. -/
theorem isDendrite_unitInterval : IsDendrite unitInterval := by
  refine ⟨isPeanoContinuum_unitInterval, inferInstance, fun C hC ↦ ?_⟩
  have himg := hC.image continuous_subtypeVal.continuousOn Subtype.val_injective.injOn
  refine (Path.no_isJordanCurve_Icc_and_unique_arc_real.1 (Subtype.val '' C) ?_) himg
  rintro _ ⟨x, _, rfl⟩
  exact x.property

/-- Negative witness: the unit circle `Circle` is not a dendrite. -/
theorem not_isDendrite_circle : ¬ IsDendrite Circle := fun h ↦
  h.no_isJordanCurve Set.univ (TauCeti.isJordanCurve_iff.mpr ⟨Homeomorph.Set.univ Circle⟩)

end Witnesses

end TopologicalSpace
