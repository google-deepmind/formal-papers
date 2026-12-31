module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Topology.Connected.Continuum
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Connected.LocallyConnected

/-!
# Terminal Decomposition Maps and the Bing–Jones Circle of Pseudo-Arcs

This module formalizes terminal monotone open decomposition maps between topological spaces and
establishes the canonical Bing–Jones existence pillar for the circle of pseudo-arcs, together with
unmarked characterizations, base cases, and product-bundle hypothesis-sharpness counterexamples
proved under standard Lean axioms.

## Main declarations

- `TopologicalSpace.IsTerminalDecompositionMap`: predicate on `f : X → Y` asserting that `f` is a
  monotone surjection, an open map, and every continuum `K ⊆ X` either has subsingleton image
  `f '' K` or is saturated (`K = f ⁻¹' (f '' K)`).
- `TopologicalSpace.IsTerminalDecompositionMap.fiber_subset_of_nontrivial_image`,
  `TopologicalSpace.IsTerminalDecompositionMap.interior_fiber_eq_empty`: fiber absorption by
  continua of nontrivial image and emptiness of fiber interiors over connected nontrivial `T₁`
  bases under standard Lean axioms.
- `TopologicalSpace.isTerminalDecompositionMap_of_hereditarily_nested_fibers`,
  `TopologicalSpace.isTerminalDecompositionMap_iff_hereditarily_nested_fibers`: equivalence with
  hereditarily nested fibers under standard Lean axioms.
- `TopologicalSpace.isTerminalDecompositionMap_homeomorph`,
  `TopologicalSpace.isTerminalDecompositionMap_refl_circle`,
  `TopologicalSpace.not_isTerminalDecompositionMap_prod_snd`,
  `TopologicalSpace.monotone_open_not_isTerminalDecompositionMap_prod_snd`: unmarked base cases
  and product-bundle sharpness counterexamples under standard Lean axioms.
- `TopologicalSpace.exists_circleOfPseudoArcs_one_nontrivial_fiber`: Bing–Jones (1959) existence
  pillar. Only one fiber is assumed nondegenerate; homogeneity and terminality give the original
  all-fiber conclusion `TopologicalSpace.exists_circleOfPseudoArcs`. These declarations do not
  identify the fibers up to homeomorphism.
- `TopologicalSpace.circleOfPseudoArcsSet`, `TopologicalSpace.CircleOfPseudoArcs`,
  `TopologicalSpace.circleOfPseudoArcsProj`: extracted carrier, subtype, projection, and
  `@[megatheorem_corollary]` specification theorems.

## References

* Mauricio Chacón-Tirado, César Piceno, *Connectivity degrees of complements of closed sets in
  continua*, arXiv:2403.15595 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace TopologicalSpace

open scoped Topology

section TerminalDecompositionMaps

open Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A map `f : X → Y` between topological spaces is a *terminal decomposition map* if `f` is a
monotone surjection, an open map, and every continuum `K ⊆ X` either projects to a subsingleton in
`Y` or is saturated (`K = f ⁻¹' (f '' K)`). -/
def IsTerminalDecompositionMap (f : X → Y) : Prop :=
  IsMonotoneSurjection f ∧ IsOpenMap f ∧
    ∀ K : Set X, IsContinuum K → (f '' K).Subsingleton ∨ K = f ⁻¹' (f '' K)

lemma isTerminalDecompositionMap_def (f : X → Y) :
    IsTerminalDecompositionMap f =
      (IsMonotoneSurjection f ∧ IsOpenMap f ∧
        ∀ K : Set X, IsContinuum K → (f '' K).Subsingleton ∨ K = f ⁻¹' (f '' K)) :=
  Eq.refl _

@[simp, grind =]
lemma isTerminalDecompositionMap_iff {f : X → Y} :
    IsTerminalDecompositionMap f ↔
      IsMonotoneSurjection f ∧ IsOpenMap f ∧
        ∀ K : Set X, IsContinuum K → (f '' K).Subsingleton ∨ K = f ⁻¹' (f '' K) := Iff.rfl

/-- Every terminal decomposition map is a monotone surjection. -/
lemma IsTerminalDecompositionMap.isMonotoneSurjection {f : X → Y}
    (hf : IsTerminalDecompositionMap f) : IsMonotoneSurjection f := hf.1

/-- Every terminal decomposition map is continuous. -/
lemma IsTerminalDecompositionMap.continuous {f : X → Y}
    (hf : IsTerminalDecompositionMap f) : Continuous f :=
  hf.isMonotoneSurjection.continuous

/-- Every terminal decomposition map is surjective. -/
lemma IsTerminalDecompositionMap.surjective {f : X → Y}
    (hf : IsTerminalDecompositionMap f) : Function.Surjective f :=
  hf.isMonotoneSurjection.surjective

/-- Every terminal decomposition map is an open map. -/
lemma IsTerminalDecompositionMap.isOpenMap {f : X → Y}
    (hf : IsTerminalDecompositionMap f) : IsOpenMap f := hf.2.1

/-- Under a terminal decomposition map `f : X → Y`, every continuum `K ⊆ X` either has
subsingleton image or equals `f ⁻¹' (f '' K)`. -/
lemma IsTerminalDecompositionMap.subsingleton_image_or_eq_preimage {f : X → Y}
    (hf : IsTerminalDecompositionMap f) {K : Set X} (hK : IsContinuum K) :
    (f '' K).Subsingleton ∨ K = f ⁻¹' (f '' K) :=
  hf.2.2 K hK

/-- Every point fiber of a monotone surjection from a compact space to a `T₁` space is a
continuum. -/
theorem IsMonotoneSurjection.isContinuum_preimage_singleton [CompactSpace X] [T1Space Y]
    {f : X → Y} (hf : IsMonotoneSurjection f) (y : Y) : IsContinuum (f ⁻¹' {y}) := by
  have hconn : IsConnected (f ⁻¹' {y}) := hf.isConnected_preimage_singleton y
  exact ⟨hconn.nonempty, (isClosed_singleton.preimage hf.continuous).isCompact, hconn⟩

/-- Every point fiber of a terminal decomposition map from a compact space to a `T₁` space is a
continuum. -/
theorem IsTerminalDecompositionMap.isContinuum_preimage_singleton [CompactSpace X] [T1Space Y]
    {f : X → Y} (hf : IsTerminalDecompositionMap f) (y : Y) : IsContinuum (f ⁻¹' {y}) :=
  hf.isMonotoneSurjection.isContinuum_preimage_singleton y

/-- If `f : X → Y` is a terminal decomposition map and `K ⊆ X` is a continuum whose image `f '' K`
is nontrivial, then `K` is saturated (`K = f ⁻¹' (f '' K)`). -/
theorem IsTerminalDecompositionMap.eq_preimage_image_of_nontrivial {f : X → Y}
    (hf : IsTerminalDecompositionMap f) {K : Set X} (hK : IsContinuum K)
    (hnt : (f '' K).Nontrivial) : K = f ⁻¹' (f '' K) :=
  (hf.subsingleton_image_or_eq_preimage hK).resolve_left hnt.not_subsingleton

/-- If `f : X → Y` is a terminal decomposition map and `K ⊆ X` is a continuum whose image contains
both `y` and a point `z ≠ y`, then the entire fiber `f ⁻¹' {y}` is contained in `K`. -/
theorem IsTerminalDecompositionMap.fiber_subset_of_nontrivial_image {f : X → Y}
    (hf : IsTerminalDecompositionMap f) {K : Set X} (hK : IsContinuum K) {y : Y}
    (hy : y ∈ f '' K) (hz : ∃ z ∈ f '' K, z ≠ y) : f ⁻¹' {y} ⊆ K := by
  obtain ⟨z, hzK, hzy⟩ := hz
  have hsat : K = f ⁻¹' (f '' K) :=
    hf.eq_preimage_image_of_nontrivial hK ⟨z, hzK, y, hy, hzy⟩
  rw [hsat]
  exact preimage_mono (singleton_subset_iff.mpr hy)

/-- Over a connected nontrivial `T₁` space `Y`, every point fiber `f ⁻¹' {y}` of a terminal
decomposition map `f : X → Y` has empty interior. -/
theorem IsTerminalDecompositionMap.interior_fiber_eq_empty [T1Space Y] [ConnectedSpace Y]
    [Nontrivial Y] {f : X → Y} (hf : IsTerminalDecompositionMap f) (y : Y) :
    interior (f ⁻¹' {y}) = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  have himg_eq : f '' interior (f ⁻¹' {y}) = {y} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨x, hx, interior_subset hx⟩)
    rintro _ ⟨x', hx', rfl⟩
    exact (interior_subset hx' : x' ∈ f ⁻¹' {y})
  have hclopen : IsClopen ({y} : Set Y) :=
    ⟨isClosed_singleton, himg_eq ▸ hf.isOpenMap _ isOpen_interior⟩
  have huniv : ({y} : Set Y) = univ := hclopen.eq_univ ⟨y, mem_singleton y⟩
  obtain ⟨z, hzy⟩ := exists_ne y
  exact hzy (mem_singleton_iff.mp (huniv.symm ▸ mem_univ z))

/-- Under a terminal decomposition map `f : X → Y`, every continuum `K ⊆ X` is nested with every
fiber `f ⁻¹' {y}` that it meets: either `K ⊆ f ⁻¹' {y}` or `f ⁻¹' {y} ⊆ K`. -/
theorem IsTerminalDecompositionMap.subset_fiber_or_fiber_subset {f : X → Y}
    (hf : IsTerminalDecompositionMap f) {K : Set X} (hK : IsContinuum K) {y : Y}
    (hy : y ∈ f '' K) : K ⊆ f ⁻¹' {y} ∨ f ⁻¹' {y} ⊆ K := by
  rcases hf.subsingleton_image_or_eq_preimage hK with hsub | hsat
  · exact Or.inl fun x hx ↦ hsub (mem_image_of_mem f hx) hy
  · rw [hsat]
    exact Or.inr (preimage_mono (singleton_subset_iff.mpr hy))

/-- A monotone open surjection `f : X → Y` whose fibers are hereditarily nested with respect to
all continua in `X` (`K ⊆ f ⁻¹' {y} ∨ f ⁻¹' {y} ⊆ K` whenever `y ∈ f '' K`) is a terminal
decomposition map. -/
theorem isTerminalDecompositionMap_of_hereditarily_nested_fibers {f : X → Y}
    (hf_mono : IsMonotoneSurjection f) (hf_open : IsOpenMap f)
    (hnest : ∀ K : Set X, IsContinuum K → ∀ y ∈ f '' K, K ⊆ f ⁻¹' {y} ∨ f ⁻¹' {y} ⊆ K) :
    IsTerminalDecompositionMap f := by
  refine ⟨hf_mono, hf_open, fun K hK ↦ ?_⟩
  by_cases hsub : (f '' K).Subsingleton
  · exact Or.inl hsub
  · obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := not_subsingleton_iff.mp hsub
    refine Or.inr (Subset.antisymm (subset_preimage_image f K) fun x hx ↦ ?_)
    rcases hnest K hK (f x) hx with hK_sub | hfib_sub
    · obtain ⟨k₁, hk₁, rfl⟩ := hy₁
      obtain ⟨k₂, hk₂, rfl⟩ := hy₂
      exact False.elim (hne ((mem_singleton_iff.mp (hK_sub hk₁)).trans
        (mem_singleton_iff.mp (hK_sub hk₂)).symm))
    · exact hfib_sub rfl

/-- Characterization of terminal decomposition maps by monotone surjectivity, openness, and
hereditary nesting of fibers against continua. -/
theorem isTerminalDecompositionMap_iff_hereditarily_nested_fibers {f : X → Y} :
    IsTerminalDecompositionMap f ↔
      IsMonotoneSurjection f ∧ IsOpenMap f ∧
        ∀ K : Set X, IsContinuum K → ∀ y ∈ f '' K, K ⊆ f ⁻¹' {y} ∨ f ⁻¹' {y} ⊆ K :=
  ⟨fun hf ↦ ⟨hf.isMonotoneSurjection, hf.isOpenMap,
      fun _ hK _ hy ↦ hf.subset_fiber_or_fiber_subset hK hy⟩,
    fun ⟨hf_mono, hf_open, hnest⟩ ↦
      isTerminalDecompositionMap_of_hereditarily_nested_fibers hf_mono hf_open hnest⟩

/-- Every homeomorphism `e : X ≃ₜ Y` is a terminal decomposition map. -/
theorem isTerminalDecompositionMap_homeomorph (e : X ≃ₜ Y) :
    IsTerminalDecompositionMap e := by
  refine ⟨⟨e.continuous, e.surjective, fun y ↦ ?_⟩, e.isOpenMap,
    fun K _ ↦ Or.inr (preimage_image_eq K e.injective).symm⟩
  have hfib : (e : X → Y) ⁻¹' {y} = {e.symm y} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun h ↦ h ▸ (e.symm_apply_apply x).symm, fun h ↦ h ▸ e.apply_symm_apply y⟩
  rw [hfib]
  exact isConnected_singleton

/-- The identity homeomorphism on `Circle` is a terminal decomposition map. -/
theorem isTerminalDecompositionMap_refl_circle :
    IsTerminalDecompositionMap (Homeomorph.refl Circle) :=
  isTerminalDecompositionMap_homeomorph (Homeomorph.refl Circle)

/-- At a singleton fiber of a closed monotone map to a locally connected space, the source point
has a basis of connected open neighborhoods. -/
private theorem connected_open_of_singleton_fiber [CompactSpace X] [T2Space Y]
    [LocallyConnectedSpace Y] {f : X → Y} (hf : IsMonotoneSurjection f) {x : X}
    (hs : (f ⁻¹' {f x}).Subsingleton) {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ V : Set X, V ⊆ U ∧ IsOpen V ∧ x ∈ V ∧ IsConnected V := by
  obtain ⟨O, hOU, hO, hxO⟩ := mem_nhds_iff.mp hU
  have hclosed : IsClosedMap f := hf.continuous.isClosedMap
  have hxW : f x ∈ (f '' Oᶜ)ᶜ := by
    rintro ⟨x', hx', he⟩
    have heq : x' = x := hs (show x' ∈ f ⁻¹' {f x} from he) (show x ∈ f ⁻¹' {f x} from rfl)
    exact hx' (heq.symm ▸ hxO)
  obtain ⟨T, hTW, hT, hxT, hTc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
    ‹LocallyConnectedSpace Y› (f x) _ ((hclosed _ hO.isClosed_compl).isOpen_compl.mem_nhds hxW)
  refine ⟨f ⁻¹' T, ?_, hT.preimage hf.continuous, hxT,
    isConnected_preimage_of_isMonotoneSurjection hf hclosed hTc⟩
  intro v hv
  apply hOU
  by_contra hvO
  exact hTW hv ⟨v, hvO, rfl⟩

/-- A terminal decomposition from a locally connected compact Hausdorff space onto a nontrivial
connected T₁ space has only singleton fibers. Small connected neighborhoods in the source
cannot meet two points of a fiber: their closures would have to absorb the whole fiber. -/
theorem IsTerminalDecompositionMap.injective_of_locallyConnected [CompactSpace X] [T2Space X]
    [LocallyConnectedSpace X] [T1Space Y] [ConnectedSpace Y] [Nontrivial Y]
    {f : X → Y} (hf : IsTerminalDecompositionMap f) : Function.Injective f := by
  intro x x' hxx'
  by_contra hne
  have hx : x ∈ ({x'} : Set X)ᶜ := hne
  obtain ⟨C, hCn, hC, hCx'⟩ := exists_mem_nhds_isClosed_subset
    (isClosed_singleton.isOpen_compl.mem_nhds hx)
  obtain ⟨V, hVC, hV, hxV, hVc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
    ‹LocallyConnectedSpace X› x C hCn
  have hfK : ¬ (f '' closure V).Subsingleton := by
    intro hs
    have hVF : V ⊆ f ⁻¹' {f x} := fun v hv ↦
      hs (mem_image_of_mem f (subset_closure hv)) (mem_image_of_mem f (subset_closure hxV))
    have hint := interior_maximal hVF hV hxV
    rw [hf.interior_fiber_eq_empty] at hint
    exact hint
  have hsat := hf.eq_preimage_image_of_nontrivial (IsContinuum.of_closure hVc)
    (not_subsingleton_iff.mp hfK)
  have hx'V : x' ∈ closure V := by
    rw [hsat]
    exact ⟨x, subset_closure hxV, hxx'⟩
  exact hCx' (closure_minimal hVC hC hx'V) rfl

/-- A homogeneous compact Hausdorff space terminally decomposed over a nontrivial connected
locally connected Hausdorff base has either no nondegenerate fibers or only nondegenerate fibers.
No existence theorem for a particular continuum is used. -/
theorem IsTerminalDecompositionMap.exists_nontrivial_fiber_iff_forall [CompactSpace X] [T2Space X]
    [T2Space Y] [LocallyConnectedSpace Y] [ConnectedSpace Y] [Nontrivial Y]
    {f : X → Y} (hf : IsTerminalDecompositionMap f) (hh : ∀ x y : X, ∃ e : X ≃ₜ X, e x = y) :
    (∃ y : Y, (f ⁻¹' {y}).Nontrivial) ↔ ∀ y : Y, (f ⁻¹' {y}).Nontrivial := by
  constructor
  · rintro ⟨y, a, ha, b, hb, hab⟩ z
    by_contra hbad
    obtain ⟨u, rfl⟩ := hf.surjective z
    have hs := Set.not_nontrivial_iff.mp hbad
    have : LocallyConnectedSpace X := by
      apply locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr
      intro x U hU
      obtain ⟨e, he⟩ := hh u x
      have hpre : (e : X → X) ⁻¹' U ∈ 𝓝 u := e.continuous.continuousAt.preimage_mem_nhds
        (he.symm ▸ hU)
      -- Only the neighborhood basis is transported; the homeomorphism need not preserve `f`.
      obtain ⟨V, hVU, hV, hu, hc⟩ :=
        connected_open_of_singleton_fiber hf.isMonotoneSurjection hs hpre
      exact ⟨e '' V, image_subset_iff.mpr hVU, e.isOpenMap _ hV, he ▸ mem_image_of_mem e hu,
        hc.image e e.continuous.continuousOn⟩
    exact hab (hf.injective_of_locallyConnected ((mem_singleton_iff.mp ha).trans
      (mem_singleton_iff.mp hb).symm))
  · exact fun h ↦ ⟨Classical.arbitrary Y, h _⟩

end TerminalDecompositionMaps

section ProductSharpness

open Set

variable {F Y : Type*} [TopologicalSpace F] [TopologicalSpace Y]

/-- If `F` is a connected topological space, the second projection `F × Y → Y` is a monotone
surjection. -/
theorem isMonotoneSurjection_snd [ConnectedSpace F] :
    IsMonotoneSurjection (Prod.snd : F × Y → Y) := by
  refine ⟨continuous_snd, Prod.snd_surjective, fun y ↦ ?_⟩
  have heq : (Prod.snd : F × Y → Y) ⁻¹' {y} = (fun p : F ↦ (p, y)) '' univ := by
    ext ⟨a, b⟩
    simp [eq_comm]
  rw [heq]
  exact isConnected_univ.image _ (continuous_id.prodMk continuous_const).continuousOn

/-- Sharpness of terminality: for any nontrivial fiber `F` and any nontrivial compact connected
base `Y`, the trivial bundle projection `Prod.snd : F × Y → Y` is never a terminal decomposition
map, because a horizontal slice `{p₀} ×ˢ univ` is a continuum projecting onto `univ` while missing
points in `{p₁} ×ˢ univ` for `p₁ ≠ p₀`. -/
theorem not_isTerminalDecompositionMap_prod_snd [Nontrivial F] [CompactSpace Y]
    [ConnectedSpace Y] [Nontrivial Y] :
    ¬ IsTerminalDecompositionMap (Prod.snd : F × Y → Y) := by
  intro hf
  obtain ⟨p₀, p₁, hp⟩ := exists_pair_ne F
  obtain ⟨y₀, y₁, hy⟩ := exists_pair_ne Y
  let K : Set (F × Y) := (fun y : Y ↦ (p₀, y)) '' univ
  have hK : IsContinuum K :=
    isContinuum_univ.image (continuous_const.prodMk continuous_id).continuousOn
  have himg : (Prod.snd : F × Y → Y) '' K = univ := by
    ext y
    simp [K]
  have hsat : K = (Prod.snd : F × Y → Y) ⁻¹' ((Prod.snd : F × Y → Y) '' K) :=
    hf.eq_preimage_image_of_nontrivial hK (himg ▸ ⟨y₀, mem_univ y₀, y₁, mem_univ y₁, hy⟩)
  rw [himg, preimage_univ] at hsat
  have hmem : (p₁, y₀) ∈ K := hsat.symm ▸ mem_univ (p₁, y₀)
  rcases hmem with ⟨_, -, hpair⟩
  exact hp (Prod.mk.inj hpair).1

/-- Independence of the terminal saturation condition: when `F` is connected and nontrivial and
`Y` is compact, connected, and nontrivial, `Prod.snd : F × Y → Y` is both a monotone surjection
and an open map yet fails to be a terminal decomposition map. -/
theorem monotone_open_not_isTerminalDecompositionMap_prod_snd [ConnectedSpace F] [Nontrivial F]
    [CompactSpace Y] [ConnectedSpace Y] [Nontrivial Y] :
    IsMonotoneSurjection (Prod.snd : F × Y → Y) ∧
      IsOpenMap (Prod.snd : F × Y → Y) ∧
      ¬ IsTerminalDecompositionMap (Prod.snd : F × Y → Y) :=
  ⟨isMonotoneSurjection_snd, isOpenMap_snd, not_isTerminalDecompositionMap_prod_snd⟩

end ProductSharpness

section BingJonesCircleOfPseudoArcs

/-- **Bing–Jones Existence of the Circle of Pseudo-Arcs** (R. H. Bing and F. Burton Jones,
*"Another homogeneous plane continuum"*, Transactions of the American Mathematical Society
**90**(1) (1959), 171–192, Theorem 1 and Section 4): there exists a plane continuum
`P ⊆ ℝ × ℝ` admitting a terminal decomposition map `f : P → Circle` onto the unit circle such
that `P` is homogeneous under self-homeomorphisms and at least one fiber is nondegenerate. -/
megatheorem exists_circleOfPseudoArcs_one_nontrivial_fiber :
    ∃ (P : Set (ℝ × ℝ)) (f : P → Circle),
      IsContinuum P ∧
      IsTerminalDecompositionMap f ∧
      (∀ x y : P, ∃ h : P ≃ₜ P, h x = y) ∧
      ∃ z : Circle, (f ⁻¹' {z}).Nontrivial

/-- **Bing–Jones Existence of the Circle of Pseudo-Arcs** (R. H. Bing and F. Burton Jones,
*"Another homogeneous plane continuum"*, Transactions of the American Mathematical Society
**90**(1) (1959), 171–192, Theorem 1 and Section 4): there exists a plane continuum
`P ⊆ ℝ × ℝ` admitting a terminal decomposition map `f : P → Circle` onto the unit circle such
that `P` is homogeneous under self-homeomorphisms and every fiber `f ⁻¹' {z}` is nondegenerate. -/
@[megatheorem_corollary]
theorem exists_circleOfPseudoArcs :
    ∃ (P : Set (ℝ × ℝ)) (f : P → Circle),
      IsContinuum P ∧
      IsTerminalDecompositionMap f ∧
      (∀ x y : P, ∃ h : P ≃ₜ P, h x = y) ∧
      ∀ z : Circle, (f ⁻¹' {z}).Nontrivial := by
  obtain ⟨P, f, hP, hf, hh, hne⟩ := exists_circleOfPseudoArcs_one_nontrivial_fiber
  have : CompactSpace P := isCompact_iff_compactSpace.mp hP.isCompact
  have : Nontrivial Circle := ⟨⟨1, -1, fun h ↦ by
    have he := congrArg (fun z : Circle ↦ (z : ℂ)) h
    norm_num at he⟩⟩
  have q := Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective
  have : LocallyConnectedSpace ℝ := by
    apply locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr
    intro x U hU
    obtain ⟨a, b, hx, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
    exact ⟨Set.Ioo a b, hsub, isOpen_Ioo, hx, isConnected_Ioo (hx.1.trans hx.2)⟩
  have : LocallyConnectedSpace Circle := q.isCoinducing.locallyConnectedSpace
  exact ⟨P, f, hP, hf, hh, (hf.exists_nontrivial_fiber_iff_forall hh).mp hne⟩

/-- Underlying planar subset of the Bing–Jones circle of pseudo-arcs in `ℝ × ℝ`. -/
@[megatheorem_corollary]
noncomputable def circleOfPseudoArcsSet : Set (ℝ × ℝ) :=
  exists_circleOfPseudoArcs.choose

/-- The Bing–Jones circle of pseudo-arcs as a topological space (`↥circleOfPseudoArcsSet`). -/
@[megatheorem_corollary]
abbrev CircleOfPseudoArcs : Type := ↥circleOfPseudoArcsSet

/-- Canonical terminal decomposition projection from `CircleOfPseudoArcs` onto `Circle`. -/
@[megatheorem_corollary]
noncomputable def circleOfPseudoArcsProj : CircleOfPseudoArcs → Circle :=
  exists_circleOfPseudoArcs.choose_spec.choose

/-- The planar carrier `circleOfPseudoArcsSet` is a continuum in `ℝ × ℝ`. -/
@[megatheorem_corollary]
theorem isContinuum_circleOfPseudoArcsSet : IsContinuum circleOfPseudoArcsSet :=
  exists_circleOfPseudoArcs.choose_spec.choose_spec.1

/-- The Bing–Jones circle of pseudo-arcs `CircleOfPseudoArcs` is compact. -/
@[megatheorem_corollary]
theorem compactSpace_circleOfPseudoArcs : CompactSpace CircleOfPseudoArcs :=
  isCompact_iff_compactSpace.mp isContinuum_circleOfPseudoArcsSet.isCompact

/-- The Bing–Jones circle of pseudo-arcs `CircleOfPseudoArcs` is connected. -/
@[megatheorem_corollary]
theorem connectedSpace_circleOfPseudoArcs : ConnectedSpace CircleOfPseudoArcs :=
  isConnected_iff_connectedSpace.mp isContinuum_circleOfPseudoArcsSet.isConnected

/-- The canonical projection `circleOfPseudoArcsProj : CircleOfPseudoArcs → Circle` is a terminal
decomposition map. -/
@[megatheorem_corollary]
theorem isTerminalDecompositionMap_circleOfPseudoArcsProj :
    IsTerminalDecompositionMap circleOfPseudoArcsProj :=
  exists_circleOfPseudoArcs.choose_spec.choose_spec.2.1

/-- The Bing–Jones circle of pseudo-arcs is homogeneous: for any two points `x, y`, some
self-homeomorphism sends `x` to `y`. -/
@[megatheorem_corollary]
theorem exists_homeomorph_circleOfPseudoArcs_apply_eq (x y : CircleOfPseudoArcs) :
    ∃ h : CircleOfPseudoArcs ≃ₜ CircleOfPseudoArcs, h x = y :=
  exists_circleOfPseudoArcs.choose_spec.choose_spec.2.2.1 x y

/-- Every point fiber `circleOfPseudoArcsProj ⁻¹' {z}` over `z : Circle` is nontrivial. -/
@[megatheorem_corollary]
theorem nontrivial_fiber_circleOfPseudoArcsProj (z : Circle) :
    (circleOfPseudoArcsProj ⁻¹' {z}).Nontrivial :=
  exists_circleOfPseudoArcs.choose_spec.choose_spec.2.2.2 z

/-- The Bing–Jones circle of pseudo-arcs has at least two distinct points. -/
@[megatheorem_corollary]
theorem nontrivial_circleOfPseudoArcs : Nontrivial CircleOfPseudoArcs := by
  obtain ⟨x, _, y, _, hxy⟩ := nontrivial_fiber_circleOfPseudoArcsProj 1
  exact ⟨⟨x, y, hxy⟩⟩

/-- Every point fiber `circleOfPseudoArcsProj ⁻¹' {z}` is a continuum in `CircleOfPseudoArcs`. -/
@[megatheorem_corollary]
theorem isContinuum_fiber_circleOfPseudoArcsProj (z : Circle) :
    IsContinuum (circleOfPseudoArcsProj ⁻¹' {z}) := by
  have : CompactSpace CircleOfPseudoArcs := compactSpace_circleOfPseudoArcs
  exact isTerminalDecompositionMap_circleOfPseudoArcsProj.isContinuum_preimage_singleton z

/-- Every point fiber `circleOfPseudoArcsProj ⁻¹' {z}` has empty interior in
`CircleOfPseudoArcs`. -/
@[megatheorem_corollary]
theorem interior_fiber_circleOfPseudoArcsProj_eq_empty (z : Circle) :
    interior (circleOfPseudoArcsProj ⁻¹' {z}) = ∅ := by
  have : Nontrivial Circle := ⟨⟨1, -1, fun h ↦ by
    have h1 := congr_arg (fun w : Circle ↦ (w : ℂ)) h
    norm_num at h1⟩⟩
  exact isTerminalDecompositionMap_circleOfPseudoArcsProj.interior_fiber_eq_empty z

end BingJonesCircleOfPseudoArcs

end TopologicalSpace
