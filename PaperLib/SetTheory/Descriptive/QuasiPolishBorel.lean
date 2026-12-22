module

public import PaperLib.SetTheory.Descriptive.SelivanovHierarchy
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

import Mathlib.SetTheory.Ordinal.Family
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Topology.MetricSpace.Polish.Pi

/-!
# Quasi-Polish Subspaces, Polish Refinements, Standard Borel Spaces, and Open Quotients

This module develops de Brecht's structure theory of quasi-Polish spaces
(`TopologicalSpace.IsQuasiPolishSpace`) over Selivanov's transfinite Borel hierarchy:
$\boldsymbol{\Pi}^0_2$ embeddings and subspaces, $\boldsymbol{\Delta}^0_2$ refinements, countable
joins, open covers, coproducts, equivalence of `PolishSpace` with regular ($T_3$) quasi-Polish
spaces, $\boldsymbol{\Sigma}^0_\alpha$ / $\boldsymbol{\Delta}^0_\alpha$ / Borel and zero-dimensional
Polish refinements, `StandardBorelSpace`, open quotients, dense $\boldsymbol{\Pi}^0_2$ meets,
and continuous sections onto clopen-based spaces.

## Main declarations

- `Topology.IsEmbedding.isSelivanovPi0_two_range`, `TopologicalSpace.IsQuasiPolishSpace.iInf`,
  `Descriptive.isSelivanovPi0_two_iff_isQuasiPolishSpace`, `PolishSpace.isQuasiPolishSpace`,
  `TopologicalSpace.IsQuasiPolishSpace.polishSpace_of_regularSpace`,
  `Descriptive.isQuasiPolishSpace_and_regularSpace_iff_polishSpace`.
- `Descriptive.exists_le_isQuasiPolishSpace_isOpen_of_isSelivanovSigma0`,
  `Descriptive.measurableSet_iff_exists_isSelivanovSigma0`,
  `TopologicalSpace.IsQuasiPolishSpace.exists_zeroDimensional_polishSpace_adjoin_isClosed`,
  `TopologicalSpace.IsQuasiPolishSpace.standardBorelSpace`.
- `TopologicalSpace.IsQuasiPolishSpace.exists_zeroDimensional_polishSpace_open_surjective`,
  `TopologicalSpace.IsQuasiPolishSpace.of_isOpenMap_surjective`,
  `Descriptive.exists_continuous_section_of_isOpenMap_surjective`.
-/

@[expose] public section

open Set Function Filter TopologicalSpace Topology

namespace Descriptive
/-! ### $\boldsymbol{\Pi}^0_2$ subspaces and embeddings of quasi-Polish spaces -/
/-- **Lavrentiev–Scott range theorem**: if `X` is quasi-Polish and `f : X → Y` embeds into a
second-countable $T_0$ space `Y`, then `range f` satisfies `IsSelivanovPi0 2`. -/
theorem _root_.Topology.IsEmbedding.isSelivanovPi0_two_range {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [IsQuasiPolishSpace X] [T0Space Y] [SecondCountableTopology Y] {f : X → Y}
    (hf : IsEmbedding f) : IsSelivanovPi0 2 (range f) := by
  obtain ⟨g, hg, hg_range⟩ := (isQuasiPolishSpace_iff_exists_isSelivanovPi0_two X).mp inferInstance
  obtain ⟨gY, hgY_cont, hgY_comp⟩ :=
    exists_continuous_comp_eq_of_isInducing hf.isInducing hg.continuous
  let B := countableBasis Y; have hB : IsTopologicalBasis B := isBasis_countableBasis Y
  have _ : Countable B := (countable_countableBasis Y).to_subtype
  choose O hO_open hO_eq using fun W : B ↦
    hg.isInducing.isOpen_iff.mp ((hB.isOpen W.property).preimage hf.continuous)
  have h_range : range f =
      gY ⁻¹' range g ∩ ⋂ W : B, ((W.val ⇨ gY ⁻¹' O W) ∩ (gY ⁻¹' O W ⇨ W.val)) := by
    ext y; simp only [mem_range, mem_inter_iff, mem_preimage, mem_iInter, mem_himp_iff]
    refine ⟨?_, fun ⟨⟨x, hx⟩, hW⟩ ↦ ⟨x, hB.eq_iff_forall_mem_iff.mpr fun U hUB ↦ ?_⟩⟩
    · rintro ⟨x, rfl⟩; have hgx : gY (f x) = g x := congr_fun hgY_comp x
      refine ⟨⟨x, hgx.symm⟩, fun W ↦ ?_⟩
      have hWx : f x ∈ W.val ↔ g x ∈ O W := by rw [← mem_preimage, ← hO_eq W, mem_preimage]
      rw [hgx]; exact ⟨hWx.mp, hWx.mpr⟩
    · let W : B := ⟨U, hUB⟩
      have hWx : f x ∈ W.val ↔ g x ∈ O W := by rw [← mem_preimage, ← hO_eq W, mem_preimage]
      rw [hWx, hx]; exact ⟨(hW W).2, (hW W).1⟩
  rw [h_range]
  exact (hg_range.preimage hgY_cont).inter (IsSelivanovPi0.iInter (by norm_num) fun W ↦
    ((hB.isOpen W.property).isSelivanovPi0_two_himp ((hO_open W).preimage hgY_cont)).inter
      (((hO_open W).preimage hgY_cont).isSelivanovPi0_two_himp (hB.isOpen W.property)))

/-- `TopologicalSpace.IsPi0Two` form of `Topology.IsEmbedding.isSelivanovPi0_two_range`. -/
theorem _root_.Topology.IsEmbedding.isPi0Two_range {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [IsQuasiPolishSpace X] [T0Space Y] [SecondCountableTopology Y] {f : X → Y}
    (hf : IsEmbedding f) : IsPi0Two (range f) :=
  isSelivanovPi0_two_iff_isPi0Two.mp hf.isSelivanovPi0_two_range

/-- Every `IsSelivanovPi0 2` subspace of a quasi-Polish space is quasi-Polish. -/
theorem IsSelivanovPi0.isQuasiPolishSpace {X : Type*} [TopologicalSpace X] [IsQuasiPolishSpace X]
    {s : Set X} (hs : IsSelivanovPi0 2 s) : IsQuasiPolishSpace s :=
  IsQuasiPolishSpace.of_isEmbedding .subtypeVal
    (Subtype.range_coe ▸ isSelivanovPi0_two_iff_isPi0Two.mp hs)

/-- Subspace characterization: `IsSelivanovPi0 2 s ↔ IsQuasiPolishSpace s` on quasi-Polish `X`. -/
theorem isSelivanovPi0_two_iff_isQuasiPolishSpace {X : Type*} [TopologicalSpace X]
    [IsQuasiPolishSpace X] {s : Set X} : IsSelivanovPi0 2 s ↔ IsQuasiPolishSpace s :=
  ⟨IsSelivanovPi0.isQuasiPolishSpace, fun _ ↦ by
    simpa [Subtype.range_coe] using IsEmbedding.subtypeVal.isSelivanovPi0_two_range (X := s)⟩

/-- `IsPi0Two` form of `isSelivanovPi0_two_iff_isQuasiPolishSpace`. -/
theorem _root_.TopologicalSpace.isPi0Two_iff_isQuasiPolishSpace {X : Type*} [TopologicalSpace X]
    [IsQuasiPolishSpace X] {s : Set X} : IsPi0Two s ↔ IsQuasiPolishSpace s :=
  isSelivanovPi0_two_iff_isPi0Two.symm.trans isSelivanovPi0_two_iff_isQuasiPolishSpace

/-- Every `IsSelivanovPi0 2` subspace of a Polish space is Polish. -/
theorem IsSelivanovPi0.polishSpace {X : Type*} [TopologicalSpace X] [PolishSpace X] {s : Set X}
    (hs : IsSelivanovPi0 2 s) : PolishSpace s := (isSelivanovPi0_two_iff_isGδ.mp hs).polishSpace

/-! ### Adjoining $\boldsymbol{\Delta}^0_2$ sets, countable joins, open covers, and coproducts -/

/-- Adjoining a single `IsSelivanovDelta0 2` set `s` as open to a quasi-Polish topology `t` yields
a finer quasi-Polish topology `t ⊓ generateFrom {s}`. -/
theorem _root_.TopologicalSpace.IsQuasiPolishSpace.adjoin_isSelivanovDelta0_two {X : Type*} [t :
    TopologicalSpace X] [IsQuasiPolishSpace X] {s : Set X} (hs : IsSelivanovDelta0 2 s) :
    @IsQuasiPolishSpace X (t ⊓ generateFrom {s}) := by
  let f : X → X × Prop := fun x ↦ (x, x ∈ s)
  have hf_ind : @IsInducing X (X × Prop) (t ⊓ generateFrom {s}) inferInstance f := by
    rw [@isInducing_iff X (X × Prop) (t ⊓ generateFrom {s}) inferInstance f]
    have h_prod : (inferInstance : TopologicalSpace (X × Prop)) =
      TopologicalSpace.induced Prod.fst t ⊓ TopologicalSpace.induced Prod.snd sierpinskiSpace := rfl
    rw [h_prod, induced_inf, induced_compose, induced_compose]
    exact congrArg₂ (· ⊓ ·) induced_id.symm (induced_mem_eq_generateFrom s).symm
  have hf_emb : @IsEmbedding X (X × Prop) (t ⊓ generateFrom {s}) inferInstance f :=
    @IsEmbedding.mk X (X × Prop) (t ⊓ generateFrom {s}) inferInstance f hf_ind
      fun _ _ hxy ↦ congr_arg Prod.fst hxy
  refine @IsQuasiPolishSpace.of_isEmbedding X (X × Prop) (t ⊓ generateFrom {s})
    inferInstance inferInstance f hf_emb (isSelivanovPi0_two_iff_isPi0Two.mp ?_)
  have h_range : range f =
      (Prod.fst ⁻¹' sᶜ ∪ {p : X × Prop | p.2}) ∩ ({p : X × Prop | ¬ p.2} ∪ Prod.fst ⁻¹' s) := by
    ext ⟨x, b⟩; simp only [f, mem_range, Prod.mk.injEq, mem_inter_iff, mem_union, mem_preimage,
      mem_compl_iff, mem_ofPred_eq]
    refine ⟨by rintro ⟨y, rfl, rfl⟩; by_cases hy : y ∈ s <;> simp [hy], fun ⟨h1, h2⟩ ↦ ⟨x, rfl, ?_⟩⟩
    by_cases hb : b
    · exact (propext ⟨fun _ ↦ trivial, fun _ ↦ h2.resolve_left (not_not.mpr hb)⟩).trans
        (eq_true hb).symm
    · exact (eq_false (h1.resolve_right hb)).trans (eq_false hb).symm
  rw [h_range]; have hp_open : IsOpen {p : X × Prop | p.2} := continuous_Prop.mp continuous_snd
  exact ((((isSelivanovDelta0_iff.mp hs.compl).2).preimage continuous_fst).union
    hp_open.isSelivanovPi0_two).inter (hp_open.isClosed_compl.isSelivanovPi0_two.union
      (((isSelivanovDelta0_iff.mp hs).2).preimage continuous_fst))

/-- **Countable join closure**: if `τ : ι → TopologicalSpace X` (`[Countable ι] [Nonempty ι]`) is a
family of quasi-Polish topologies each `≤ t₀` (`T0Space`, `SecondCountableTopology`), then
`⨅ i, τ i` is quasi-Polish. -/
theorem _root_.TopologicalSpace.IsQuasiPolishSpace.iInf {X : Type*} [t₀ : TopologicalSpace X]
    [T0Space X] [SecondCountableTopology X] {ι : Type*} [Countable ι] [Nonempty ι] (τ : ι →
    TopologicalSpace X) (hτ_le : ∀ i, τ i ≤ t₀) (hτ_qp : ∀ i, @IsQuasiPolishSpace X (τ i)) :
    @IsQuasiPolishSpace X (⨅ i, τ i) := by
  let d : X → (∀ _ : ι, X) := fun x _ ↦ x
  let tPi : TopologicalSpace (∀ _ : ι, X) := @Pi.topologicalSpace ι (fun _ ↦ X) τ
  have hd_ind : @IsInducing X (∀ _ : ι, X) (⨅ i, τ i) tPi d := by
    rw [@isInducing_iff X (∀ _ : ι, X) (⨅ i, τ i) tPi d]
    have h_pi : tPi = ⨅ i, TopologicalSpace.induced (fun g : ι → X ↦ g i) (τ i) := rfl
    rw [h_pi, induced_iInf]
    exact (iInf_congr fun i ↦ by rw [induced_compose]; exact @induced_id X (τ i)).symm
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hPi_qp : @IsQuasiPolishSpace (∀ _ : ι, X) tPi :=
    @instIsQuasiPolishSpacePi ι _ (fun _ ↦ X) τ hτ_qp
  have hd_emb : @IsEmbedding X (∀ _ : ι, X) (⨅ i, τ i) tPi d :=
    @IsEmbedding.mk X _ (⨅ i, τ i) tPi d hd_ind fun _ _ hxy ↦ congr_fun hxy i₀
  refine @IsQuasiPolishSpace.of_isEmbedding X (∀ _ : ι, X) (⨅ i, τ i) tPi hPi_qp d hd_emb
    (@isSelivanovPi0_two_iff_isPi0Two _ tPi _ |>.mp ?_)
  have h_range : range d = ⋂ i : ι, (fun g : ∀ _ : ι, X ↦ (g i₀, g i)) ⁻¹' diagonal X := by
    ext g; simp only [d, mem_range, mem_iInter, mem_preimage, mem_diagonal_iff, funext_iff]
    exact ⟨fun ⟨_, hx⟩ i ↦ (hx i₀).symm.trans (hx i), fun h ↦ ⟨g i₀, h⟩⟩
  have h_cont (i : ι) : @Continuous (∀ _ : ι, X) X tPi t₀ (fun g ↦ g i) :=
    @Continuous.comp _ X X tPi (τ i) t₀ _ _
      (@continuous_id_of_le X (τ i) t₀ (hτ_le i)) (@continuous_apply ι _ τ i)
  exact h_range ▸ @IsSelivanovPi0.iInter _ tPi ι _ 2 (by norm_num) _ fun i ↦
    @IsSelivanovPi0.preimage _ (X × X) tPi instTopologicalSpaceProd (fun g ↦ (g i₀, g i))
      (@Continuous.prodMk X X _ t₀ t₀ tPi _ _ (h_cont i₀) (h_cont i)) 2 _
      isSelivanovPi0_two_diagonal

private def extendOpenToCube {X : Type*} (s : Set X) (f : s → ℕ → Prop) (x : X) (k : ℕ) : Prop :=
  ∃ hx : x ∈ s, f ⟨x, hx⟩ k

private lemma continuous_extendOpenToCube {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsOpen
    s) {f : s → ℕ → Prop} (hf : Continuous f) : Continuous (extendOpenToCube s f) := by
  refine continuous_pi fun k ↦ continuous_Prop.mpr ?_
  exact (show {x : X | extendOpenToCube s f x k} = Subtype.val '' {u : s | f u k} by
    ext x; simp [extendOpenToCube]) ▸
      hs.isOpenMap_subtypeVal _ (continuous_Prop.mp ((continuous_apply k).comp hf))

/-- **Countable open cover theorem**: any topological space covered by countably many open
quasi-Polish subspaces is quasi-Polish. -/
theorem _root_.TopologicalSpace.IsQuasiPolishSpace.of_open_cover {X : Type*} [TopologicalSpace X]
    {ι : Type*} [Countable ι] (U : ι → Set X) (hU_open : ∀ i, IsOpen (U i)) (hU_cov : ⋃ i, U i =
    univ) (hU_qp : ∀ i, IsQuasiPolishSpace (U i)) : IsQuasiPolishSpace X := by
  choose f hf_emb _ using fun i ↦ (isQuasiPolishSpace_iff (U i)).mp (hU_qp i)
  let G : X → ∀ _ : ι, Prop × (ℕ → Prop) := fun x i ↦ (x ∈ U i, extendOpenToCube (U i) (f i) x)
  have hG_cont : Continuous G := continuous_pi fun i ↦ (continuous_Prop.mpr (hU_open i)).prodMk
    (continuous_extendOpenToCube (hU_open i) (hf_emb i).continuous)
  have h_ext (i : ι) {x : X} (hxi : x ∈ U i) : extendOpenToCube (U i) (f i) x = f i ⟨x, hxi⟩ :=
    funext fun k ↦ propext ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hxi, h⟩⟩
  have hG_ind : IsInducing G := by
    rw [isInducing_iff, TopologicalSpace.ext_iff]; intro V; rw [isOpen_induced_iff]
    refine ⟨fun hV ↦ ?_, fun ⟨W, hW, hWV⟩ ↦ hWV ▸ hW.preimage hG_cont⟩
    choose O hO_open hO_eq using fun i ↦
      (hf_emb i).isInducing.isOpen_iff.mp (hV.preimage (continuous_subtypeVal (p := (· ∈ U i))))
    refine ⟨⋃ i : ι, (fun z : ∀ _ : ι, Prop × (ℕ → Prop) ↦ z i) ⁻¹' ({True} ×ˢ O i),
      isOpen_iUnion fun i ↦ (isOpen_singleton_true.prod (hO_open i)).preimage (continuous_apply i),
      ?_⟩
    ext x; simp only [G, mem_preimage, mem_iUnion, mem_prod, mem_singleton_iff, eq_iff_iff,
      iff_true]
    refine ⟨fun ⟨i, hxi, hxO⟩ ↦ ?_, fun hxV ↦ ?_⟩
    · rw [h_ext i hxi] at hxO; exact (Set.ext_iff.mp (hO_eq i) ⟨x, hxi⟩).mp hxO
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp (hU_cov.symm ▸ mem_univ x)
      exact ⟨i, hxi, by rw [h_ext i hxi, ← mem_preimage, hO_eq i]; exact hxV⟩
  have hG_emb : IsEmbedding G := ⟨hG_ind, fun x y hxy ↦ by
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hU_cov.symm ▸ mem_univ x)
    have hi := congr_fun hxy i; have hyi : y ∈ U i := (congr_arg Prod.fst hi).mp hxi
    have hfi : f i ⟨x, hxi⟩ = f i ⟨y, hyi⟩ := by
      rw [← h_ext i hxi, ← h_ext i hyi]; exact congr_arg Prod.snd hi
    exact congr_arg Subtype.val ((hf_emb i).injective hfi)⟩
  refine IsQuasiPolishSpace.of_isEmbedding hG_emb (isSelivanovPi0_two_iff_isPi0Two.mp ?_)
  let W : ι → Set (∀ _ : ι, Prop × (ℕ → Prop)) := fun i ↦ {z | (z i).1}
  have hW_open (i : ι) : IsOpen (W i) :=
    continuous_Prop.mp (continuous_fst.comp (continuous_apply i))
  have hGU_pi02 (i : ι) : IsSelivanovPi0 2 (G '' U i) := by
    have _ : IsQuasiPolishSpace (U i) := hU_qp i
    rw [← Subtype.range_coe (s := U i), ← range_comp]
    exact (hG_emb.comp .subtypeVal).isSelivanovPi0_two_range
  have h_range : range G = (⋃ i, W i) ∩ ⋂ i, ((W i)ᶜ ∪ G '' U i) := by
    ext z; simp only [mem_range, mem_inter_iff, mem_iUnion, mem_iInter, mem_union, mem_compl_iff]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨⟨i₀, hzi₀⟩, hz⟩ ↦
      (hz i₀).elim (False.elim ∘ (· hzi₀)) fun ⟨x, _, hx⟩ ↦ ⟨x, hx⟩⟩
    subst hx; obtain ⟨i₀, hxi₀⟩ := mem_iUnion.mp (hU_cov.symm ▸ mem_univ x)
    exact ⟨⟨i₀, hxi₀⟩, fun i ↦ by
      by_cases hxi : x ∈ U i <;> [exact Or.inr (mem_image_of_mem G hxi); exact Or.inl hxi]⟩
  exact h_range ▸ (isOpen_iUnion hW_open).isSelivanovPi0_two.inter
    (IsSelivanovPi0.iInter (by norm_num) fun i ↦
      (hW_open i).isClosed_compl.isSelivanovPi0_two.union (hGU_pi02 i))

/-- Countable disjoint unions `Σ i : ι, Y i` of quasi-Polish spaces are quasi-Polish. -/
instance _root_.TopologicalSpace.instIsQuasiPolishSpaceSigma {ι : Type*} [Countable ι] {Y : ι →
    Type*} [∀ i, TopologicalSpace (Y i)] [∀ i, IsQuasiPolishSpace (Y i)] : IsQuasiPolishSpace (Σ i,
    Y i) :=
  IsQuasiPolishSpace.of_open_cover (fun i ↦ range (Sigma.mk i))
    (fun i ↦ (IsOpenEmbedding.sigmaMk (σ := Y) (i := i)).isOpen_range)
    (eq_univ_of_forall fun ⟨i, y⟩ ↦ mem_iUnion.mpr ⟨i, y, rfl⟩) fun i ↦
      (IsOpenEmbedding.sigmaMk (σ := Y) (i := i)).toIsEmbedding.toHomeomorph.isQuasiPolishSpace

/-- Binary disjoint unions `X ⊕ Y` of quasi-Polish spaces are quasi-Polish. -/
instance _root_.TopologicalSpace.instIsQuasiPolishSpaceSum {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [IsQuasiPolishSpace X] [IsQuasiPolishSpace Y] : IsQuasiPolishSpace (X ⊕ Y)
    := by
  refine IsQuasiPolishSpace.of_open_cover (fun b : Bool ↦ cond b (range Sum.inl) (range Sum.inr))
    (fun b ↦ by cases b <;> [exact isOpen_range_inr; exact isOpen_range_inl])
    (eq_univ_of_forall fun z ↦ ?_) fun b ↦ ?_
  · rcases z with x | y <;> [exact mem_iUnion.mpr ⟨true, x, rfl⟩;
      exact mem_iUnion.mpr ⟨false, y, rfl⟩]
  · cases b <;> [exact IsOpenEmbedding.inr.toIsEmbedding.toHomeomorph.isQuasiPolishSpace;
      exact IsOpenEmbedding.inl.toIsEmbedding.toHomeomorph.isQuasiPolishSpace]

/-! ### Open quotients of Polish spaces and Polish-regular equivalence -/

/-- Every continuous open $T_0$ surjection image of a Polish space is quasi-Polish. -/
theorem _root_.PolishSpace.isQuasiPolishSpace_of_isOpenMap_surjective {P Y : Type*}
    [TopologicalSpace P] [TopologicalSpace Y] [PolishSpace P] [T0Space Y] {p : P → Y} (hp_cont :
    Continuous p) (hp_open : IsOpenMap p) (hp_surj : Surjective p) : IsQuasiPolishSpace Y := by
  let _ : UpgradedIsCompletelyMetrizableSpace P := upgradeIsCompletelyMetrizable P
  obtain ⟨U, hU0, hU_open, hU_basis⟩ := exists_nat_open_basis_zero_univ P
  let V : ℕ → Set Y := fun n ↦ p '' U n
  have hV_open : ∀ n, IsOpen (V n) := fun n ↦ hp_open (U n) (hU_open n)
  have hV_basis : IsTopologicalBasis (range V) := by
    refine isTopologicalBasis_of_isOpen_of_nhds (by rintro _ ⟨n, rfl⟩; exact hV_open n)
      fun y W hyW hW ↦ ?_
    obtain ⟨x, rfl⟩ := hp_surj y
    obtain ⟨_, ⟨n, rfl⟩, hxn, hnW⟩ := hU_basis.exists_subset_of_mem_open hyW (hW.preimage hp_cont)
    exact ⟨V n, ⟨n, rfl⟩, mem_image_of_mem p hxn, image_subset_iff.mpr hnW⟩
  refine IsQuasiPolishSpace.of_isEmbedding (isEmbedding_sierpinskiEval hV_basis)
    (isSelivanovPi0_two_iff_isPi0Two.mp ?_)
  let topAt (n : ℕ) : Set (ℕ → Prop) := {z | z n}
  have h_open_topAt (n : ℕ) : IsOpen (topAt n) := continuous_Prop.mp (continuous_apply n)
  let S0 : Set (ℕ → Prop) := topAt 0
  let S1 : Set (ℕ → Prop) := ⋂ n : ℕ, @ite _ (U n = ∅) (Classical.propDecidable _) (topAt n)ᶜ univ
  let S3 : Set (ℕ → Prop) := ⋂ (n₁ : ℕ) (n₂ : ℕ) (k : ℕ), (topAt n₁ ∩ topAt n₂) ⇨
    ⋃ (n₃ : ℕ) (_ : (∃ c : P, U n₃ ⊆ Metric.ball c (1 / ((k : ℝ) + 1))) ∧
      closure (U n₃) ⊆ U n₁ ∩ p ⁻¹' V n₂), topAt n₃
  let S4 : Set (ℕ → Prop) := ⋂ (n₁ : ℕ) (n₂ : ℕ),
    @ite _ (V n₁ ⊆ V n₂) (Classical.propDecidable _) (topAt n₁ ⇨ topAt n₂) univ
  have h_range : range (sierpinskiEval V) = S0 ∩ (S1 ∩ (S3 ∩ S4)) := by
    ext z; simp only [mem_range, mem_inter_iff]; constructor
    · rintro ⟨y, rfl⟩; obtain ⟨x, rfl⟩ := hp_surj y
      refine ⟨by simp [S0, topAt, V, hU0, sierpinskiEval_apply], ?_, ?_, ?_⟩
      · simp only [S1, mem_iInter]; intro n
        split_ifs with hn <;> [simp [topAt, V, hn, sierpinskiEval_apply]; trivial]
      · simp only [S3, mem_iInter, mem_himp_iff, mem_inter_iff, mem_iUnion, exists_prop]
        rintro n₁ n₂ k ⟨h1, h2⟩
        simp only [topAt, mem_ofPred_eq, sierpinskiEval_apply] at h1 h2
        rcases h1 with ⟨x₁, hx₁, hpx₁⟩
        have h_nhds : (U n₁ ∩ p ⁻¹' V n₂) ∩ Metric.ball x₁ (1 / ((k : ℝ) + 1)) ∈ 𝓝 x₁ :=
          (((hU_open n₁).inter ((hV_open n₂).preimage hp_cont)).inter Metric.isOpen_ball).mem_nhds
            ⟨⟨hx₁, by rw [mem_preimage, hpx₁]; exact h2⟩, Metric.mem_ball_self (by positivity)⟩
        obtain ⟨_, ⟨n₃, rfl⟩, hx₁_n₃, hn₃_cl⟩ := hU_basis.exists_closure_subset h_nhds
        refine ⟨n₃, ⟨⟨x₁, (subset_closure.trans hn₃_cl).trans inter_subset_right⟩,
          hn₃_cl.trans inter_subset_left⟩, ?_⟩
        simp only [topAt, mem_ofPred_eq, sierpinskiEval_apply]
        exact hpx₁ ▸ mem_image_of_mem p hx₁_n₃
      · simp only [S4, mem_iInter]; intro n₁ n₂; split_ifs with hsub
        · simp only [mem_himp_iff, topAt, mem_ofPred_eq, sierpinskiEval_apply]
          exact fun h1 ↦ hsub h1
        · trivial
    · rintro ⟨hz0, hz1, hz3, hz4⟩
      simp only [S1, S4, mem_iInter] at hz1 hz4
      simp only [S3, mem_iInter, mem_himp_iff, mem_inter_iff, mem_iUnion, exists_prop] at hz3
      let m : ℕ → ℕ := fun k ↦ @ite _ (z ∈ topAt k) (Classical.propDecidable _) k 0
      have hzm (k : ℕ) : z ∈ topAt (m k) := by
        dsimp [m]; split_ifs with hk <;> [exact hk; exact hz0]
      let seq : ℕ → {n : ℕ // z ∈ topAt n} := fun k ↦ Nat.recOn k
        ⟨(hz3 0 0 0 ⟨hz0, hz0⟩).choose, (hz3 0 0 0 ⟨hz0, hz0⟩).choose_spec.2⟩ fun j prev ↦
          ⟨(hz3 prev.val (m j) (j + 1) ⟨prev.property, hzm j⟩).choose,
            (hz3 prev.val (m j) (j + 1) ⟨prev.property, hzm j⟩).choose_spec.2⟩
      have hseq_succ (k : ℕ) :=
          (hz3 (seq k).val (m k) (k + 1) ⟨(seq k).property, hzm k⟩).choose_spec.1
      have hseq_sub (k j : ℕ) (hkj : k ≤ j) : U (seq j).val ⊆ U (seq k).val := by
        induction hkj with
        | refl => exact Subset.rfl
        | step _ ih =>
          exact (subset_closure.trans (hseq_succ _).2).trans (inter_subset_left.trans ih)
      have hseq_ne (k : ℕ) : (U (seq k).val).Nonempty := ne_empty_iff_nonempty.mp fun hemp ↦ by
        have h1 := hz1 (seq k).val; simp only [hemp, ↓reduceIte, mem_compl_iff] at h1
        exact h1 (seq k).property
      choose xk hxk using hseq_ne; choose ck hck using fun k ↦ (hseq_succ k).1
      have h_tend_inv : Tendsto (fun k : ℕ ↦ 1 / (((k + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      have hcauchy : CauchySeq xk := Metric.cauchySeq_iff'.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := eventually_atTop.mp (h_tend_inv.eventually (gt_mem_nhds (half_pos hε)))
        refine ⟨N + 1, fun j hj ↦ ?_⟩
        have hdj := Metric.mem_ball.mp (hck N (hseq_sub (N + 1) j hj (hxk j)))
        have hdN := Metric.mem_ball.mp (hck N (hxk (N + 1)))
        have h_lt : 1 / (((N + 1 : ℕ) : ℝ) + 1) < ε / 2 := hN N le_rfl
        linarith [dist_triangle_right (xk j) (xk (N + 1)) (ck N)]
      obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
      have hx_cl (k : ℕ) : x ∈ closure (U (seq (k + 1)).val) := mem_closure_of_tendsto hx
        (eventually_atTop.mpr ⟨k + 1, fun j hj ↦ hseq_sub (k + 1) j hj (hxk j)⟩)
      refine ⟨p x, funext fun n ↦ propext ?_⟩
      rw [sierpinskiEval_apply]; refine ⟨fun hpx ↦ ?_, fun hzn ↦ ?_⟩
      · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ((hV_open n).preimage hp_cont) x hpx
        obtain ⟨k, hk⟩ := (h_tend_inv.eventually (gt_mem_nhds (half_pos hε))).exists
        have h_sub : U (seq (k + 1)).val ⊆ p ⁻¹' V n :=
            fun w hw ↦ hball <| Metric.mem_ball.mpr <| by
          have hwc := Metric.mem_ball.mp (hck k hw)
          have hxc := Metric.mem_ball.mp (hck k ((hseq_succ (k + 1)).2 (hx_cl (k + 1))).1)
          have hk_lt : 1 / (((k + 1 : ℕ) : ℝ) + 1) < ε / 2 := hk
          linarith [dist_triangle_right w x (ck k)]
        have h4 := hz4 (seq (k + 1)).val n
        have hVsub : V (seq (k + 1)).val ⊆ V n := image_subset_iff.mpr h_sub
        simp only [hVsub, ↓reduceIte, mem_himp_iff] at h4; exact h4 (seq (k + 1)).property
      · have hmn : m n = n := by dsimp [m]; have : z ∈ topAt n := hzn; split_ifs; rfl
        exact hmn ▸ ((hseq_succ n).2 (hx_cl n)).2
  rw [h_range]
  refine (h_open_topAt 0).isSelivanovPi0_two.inter (IsSelivanovPi0.inter
    (IsSelivanovPi0.iInter_nat fun n ↦ by
      split_ifs <;> [exact (h_open_topAt n).isClosed_compl.isSelivanovPi0_two;
        exact IsSelivanovPi0.univ (by norm_num)])
    (IsSelivanovPi0.inter
      (IsSelivanovPi0.iInter_nat fun n₁ ↦ IsSelivanovPi0.iInter_nat fun n₂ ↦
        IsSelivanovPi0.iInter_nat fun _ ↦
          ((h_open_topAt n₁).inter (h_open_topAt n₂)).isSelivanovPi0_two_himp
            (isOpen_iUnion fun n₃ ↦ isOpen_iUnion fun _ ↦ h_open_topAt n₃))
      (IsSelivanovPi0.iInter_nat fun n₁ ↦ IsSelivanovPi0.iInter_nat fun n₂ ↦ by
        split_ifs <;> [exact (h_open_topAt n₁).isSelivanovPi0_two_himp (h_open_topAt n₂);
          exact IsSelivanovPi0.univ (by norm_num)])))

/-- Every Polish space is quasi-Polish. -/
instance (priority := 100) _root_.PolishSpace.isQuasiPolishSpace {X : Type*} [TopologicalSpace X]
    [PolishSpace X] : IsQuasiPolishSpace X :=
  PolishSpace.isQuasiPolishSpace_of_isOpenMap_surjective continuous_id IsOpenMap.id surjective_id

/-- Urysohn embedding: every second-countable regular $T_0$ space embeds into `ℕ → ℝ`. -/
theorem exists_isEmbedding_nat_real (X : Type*) [TopologicalSpace X] [RegularSpace X] [T0Space X]
    [SecondCountableTopology X] : ∃ f : X → (ℕ → ℝ), IsEmbedding f := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨U, _, hU_open, hU_basis⟩ := exists_nat_open_basis_zero_univ X
  let f : X → (ℕ → ℝ) := fun x n ↦ Metric.infDist x (U n)ᶜ
  have hf_cont : Continuous f := continuous_pi fun n ↦ Metric.continuous_infDist_pt (U n)ᶜ
  have hU_pre (n : ℕ) : U n = f ⁻¹' (@ite _ ((U n)ᶜ.Nonempty) (Classical.propDecidable _)
      ((fun g : ℕ → ℝ ↦ g n) ⁻¹' Ioi 0) univ) := by
    ext x; by_cases hne : (U n)ᶜ.Nonempty
    · simp only [hne, ↓reduceIte, mem_preimage, mem_Ioi, f]
      rw [← (hU_open n).isClosed_compl.notMem_iff_infDist_pos hne, notMem_compl_iff]
    · rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hne; simp [hne]
  have hf_ind : IsInducing f := by
    rw [isInducing_iff, TopologicalSpace.ext_iff]; intro V; rw [isOpen_induced_iff]
    refine ⟨fun hV ↦ ⟨⋃ (n : ℕ) (_ : U n ⊆ V), @ite _ ((U n)ᶜ.Nonempty) (Classical.propDecidable _)
        ((fun g : ℕ → ℝ ↦ g n) ⁻¹' Ioi 0) univ, isOpen_iUnion fun n ↦ isOpen_iUnion fun _ ↦ by
        split_ifs <;> [exact isOpen_Ioi.preimage (continuous_apply n); exact isOpen_univ], ?_⟩,
      fun ⟨W, hW, hWV⟩ ↦ hWV ▸ hW.preimage hf_cont⟩
    ext x; simp only [preimage_iUnion₂, mem_iUnion, exists_prop]
    exact ⟨fun ⟨n, hUV, hx⟩ ↦ hUV ((hU_pre n).symm ▸ hx), fun hxV ↦
      let ⟨_, ⟨n, rfl⟩, hxn, hUV⟩ := hU_basis.exists_subset_of_mem_open hxV hV
      ⟨n, hUV, hU_pre n ▸ hxn⟩⟩
  exact ⟨f, hf_ind, hf_ind.injective⟩

/-- Every regular quasi-Polish space is a Polish space. -/
theorem _root_.TopologicalSpace.IsQuasiPolishSpace.polishSpace_of_regularSpace {X : Type*}
    [TopologicalSpace X] [IsQuasiPolishSpace X] [RegularSpace X] : PolishSpace X :=
  let ⟨f, hf⟩ := exists_isEmbedding_nat_real X
  have _ : PolishSpace (range f) := hf.isSelivanovPi0_two_range.polishSpace
  hf.toHomeomorph.isClosedEmbedding.polishSpace

/-- **Polish characterization**: `IsQuasiPolishSpace X ∧ RegularSpace X ↔ PolishSpace X`. -/
theorem isQuasiPolishSpace_and_regularSpace_iff_polishSpace (X : Type*) [TopologicalSpace X] :
    IsQuasiPolishSpace X ∧ RegularSpace X ↔ PolishSpace X :=
  ⟨fun ⟨_, _⟩ ↦ IsQuasiPolishSpace.polishSpace_of_regularSpace,
    fun _ ↦ ⟨inferInstance, inferInstance⟩⟩

/-- $T_3$ form of `isQuasiPolishSpace_and_regularSpace_iff_polishSpace`. -/
theorem isQuasiPolishSpace_and_t3Space_iff_polishSpace (X : Type*) [TopologicalSpace X] :
    IsQuasiPolishSpace X ∧ T3Space X ↔ PolishSpace X :=
  ⟨fun ⟨_, _⟩ ↦ IsQuasiPolishSpace.polishSpace_of_regularSpace,
    fun _ ↦ ⟨inferInstance, inferInstance⟩⟩

/-- `TFAE` between `PolishSpace X`, `IsQuasiPolishSpace X ∧ RegularSpace X`, and `T3Space X`. -/
theorem polishSpace_tfae (X : Type*) [TopologicalSpace X] : List.TFAE [PolishSpace X,
    IsQuasiPolishSpace X ∧ RegularSpace X, IsQuasiPolishSpace X ∧ T3Space X] := by
  tfae_have 1 ↔ 2 := (isQuasiPolishSpace_and_regularSpace_iff_polishSpace X).symm
  tfae_have 1 ↔ 3 := (isQuasiPolishSpace_and_t3Space_iff_polishSpace X).symm
  tfae_finish

/-! ### Borel-preserving refinements, clopen bases, and standard Borel structure -/

/-- Closure of `IsSelivanovSigma0 α` (`1 ≤ α`) under finite set intersections `⋂₀ S`. -/
theorem IsSelivanovSigma0.sInter_of_finite {X : Type*} [TopologicalSpace X] {α : Ordinal.{0}} (hα :
    1 ≤ α) {S : Set (Set X)} (hS_fin : S.Finite) (hS : ∀ s ∈ S, IsSelivanovSigma0 α s) :
    IsSelivanovSigma0 α (⋂₀ S) := by
  induction S, hS_fin using Set.Finite.induction_on with
  | empty => rw [sInter_empty]; exact IsSelivanovSigma0.univ hα
  | insert _ _ ih =>
    rw [sInter_insert]
    exact (hS _ (mem_insert _ _)).inter (ih fun b hb ↦ hS b (mem_insert_of_mem _ hb))

/-- If `generateFrom G` is second-countable and `G ⊆ IsSelivanovSigma0 α` in `t₀` (`1 ≤ α`), then
every `(generateFrom G)`-open set belongs to `IsSelivanovSigma0 α` in `t₀`. -/
theorem isSelivanovSigma0_of_isOpen_generateFrom {X : Type*} [t₀ : TopologicalSpace X] {α :
    Ordinal.{0}} (hα : 1 ≤ α) {G : Set (Set X)} (hG : ∀ g ∈ G, @IsSelivanovSigma0 X t₀ α g) (h2 :
    @SecondCountableTopology X (generateFrom G)) {u : Set X} (hu : @IsOpen X (generateFrom G) u) :
    @IsSelivanovSigma0 X t₀ α u := by
  let t := generateFrom G
  have hB : @IsTopologicalBasis X t ((fun f ↦ ⋂₀ f) '' {f | f.Finite ∧ f ⊆ G}) :=
    @isTopologicalBasis_of_subbasis X t G rfl
  obtain ⟨β, f, rfl, hfB⟩ := @IsTopologicalBasis.open_eq_iUnion X t _ hB u hu
  obtain ⟨T, hT_count, hT_eq⟩ := @isOpen_iUnion_countable X t h2 β f fun i ↦ hB.isOpen (hfB i)
  rw [← hT_eq, biUnion_eq_iUnion]; have hTc : Countable T := hT_count.to_subtype
  refine @IsSelivanovSigma0.iUnion X t₀ _ hTc α hα (fun i : T ↦ f i.val) fun i ↦ ?_
  rcases hfB i.val with ⟨F, ⟨hF_fin, hFG⟩, hFi⟩; rw [← hFi]
  exact @IsSelivanovSigma0.sInter_of_finite X t₀ α hα F hF_fin fun s hs ↦ hG s (hFG hs)

private lemma iInf_eq_generateFrom_iUnion_isOpen {X ι : Type*} (τ : ι → TopologicalSpace X) : (⨅ i,
    τ i) = generateFrom (⋃ i, {u | @IsOpen X (τ i) u}) :=
  le_antisymm (le_generateFrom_iff_subset_isOpen.mpr fun u hu ↦
    let ⟨i, hi⟩ := mem_iUnion.mp hu; @iInf_le (TopologicalSpace X) ι _ τ i u hi)
    (le_iInf fun i u hu ↦ .basic u (mem_iUnion.mpr ⟨i, hu⟩))

private lemma inf_generateFrom_eq {X : Type*} (τ : TopologicalSpace X) (G : Set (Set X)) : τ ⊓
    generateFrom G = generateFrom ({u | @IsOpen X τ u} ∪ G) := by
  refine le_antisymm ?_ (le_inf (fun _ hu ↦ .basic _ (Or.inl hu))
    (le_generateFrom_iff_subset_isOpen.mpr fun _ hu ↦ .basic _ (Or.inr hu)))
  rw [le_generateFrom_iff_subset_isOpen]; rintro u (hu | hu)
  · exact @inf_le_left _ _ τ _ u hu
  · exact @inf_le_right _ _ τ _ u (.basic u hu)

/-- Making a single `IsSelivanovSigma0 α` set open in a finer quasi-Polish topology `τ ≤ t₀`. -/
theorem exists_le_isQuasiPolishSpace_isOpen_of_isSelivanovSigma0_single {X : Type*} [t₀ :
    TopologicalSpace X] [IsQuasiPolishSpace X] {α : Ordinal.{0}} {A : Set X} (hA :
    IsSelivanovSigma0 α A) : ∃ τ : TopologicalSpace X, τ ≤ t₀ ∧ @IsQuasiPolishSpace X τ ∧ @IsOpen X
    τ A ∧ ∀ U : Set X, @IsOpen X τ U → @IsSelivanovSigma0 X t₀ α U := by
  induction hA with
  | one hA_open => exact ⟨t₀, le_rfl, inferInstance, hA_open, fun _ hU ↦ hU.isSelivanovSigma0_one⟩
  | @supDiff α hα β B C hβ _ hC _ hA_eq ihB ihC =>
    have hα1 : (1 : Ordinal.{0}) ≤ α := le_trans (by norm_num) hα
    choose τB hτB_le hτB_qp hB_open hτB_sigma using ihB
    choose τC hτC_le hτC_qp hC_open hτC_sigma using ihC
    let τC' : ℕ → TopologicalSpace X := fun i ↦ τC i ⊓ generateFrom {(C i)ᶜ}
    have hτC'_le : ∀ i, τC' i ≤ t₀ := fun i ↦ inf_le_of_left_le (hτC_le i)
    have hτC'_qp : ∀ i, @IsQuasiPolishSpace X (τC' i) := fun i ↦
      @IsQuasiPolishSpace.adjoin_isSelivanovDelta0_two X (τC i) (hτC_qp i) (C i)ᶜ
        (@IsClosed.isSelivanovDelta0_two X (τC i) _
          ((@isClosed_compl_iff X (τC i) (C i)).mpr (hC_open i)))
    have hτC'_sigma : ∀ i U, @IsOpen X (τC' i) U → @IsSelivanovSigma0 X t₀ α U := fun i U hU ↦ by
      have h_eq := inf_generateFrom_eq (τC i) {(C i)ᶜ}
      have h_sc : @SecondCountableTopology X
          (generateFrom ({u | @IsOpen X (τC i) u} ∪ {(C i)ᶜ})) :=
        h_eq ▸ @IsQuasiPolishSpace.secondCountableTopology X (τC' i) (hτC'_qp i)
      refine @isSelivanovSigma0_of_isOpen_generateFrom X t₀ α hα1 _ ?_ h_sc U (h_eq ▸ hU)
      rintro g (hg | hg)
      · exact (hτC_sigma i g hg).mono (hβ i).le
      · exact mem_singleton_iff.mp hg ▸
          (isSelivanovPi0_compl_iff.mpr (hC i)).isSelivanovSigma0_of_lt (hβ i)
    let fam : ℕ × Bool → TopologicalSpace X := fun p ↦ cond p.2 (τB p.1) (τC' p.1)
    have hτ_qp : @IsQuasiPolishSpace X (⨅ p, fam p) :=
      @IsQuasiPolishSpace.iInf X t₀ inferInstance inferInstance (ℕ × Bool) inferInstance
        inferInstance fam (fun ⟨i, b⟩ ↦ by cases b <;> [exact hτC'_le i; exact hτB_le i])
        fun ⟨i, b⟩ ↦ by cases b <;> [exact hτC'_qp i; exact hτB_qp i]
    refine ⟨⨅ p, fam p, iInf_le_of_le (0, true) (hτB_le 0), hτ_qp, ?_, fun U hU ↦ ?_⟩
    · rw [hA_eq]; refine @isOpen_iUnion X _ (⨅ p, fam p) (fun i ↦ B i \ C i) fun i ↦
        @IsOpen.inter X (⨅ p, fam p) (B i) (C i)ᶜ (iInf_le fam (i, true) (B i) (hB_open i)) ?_
      exact iInf_le fam (i, false) (C i)ᶜ
        (@inf_le_right _ _ (τC i) (generateFrom {(C i)ᶜ}) (C i)ᶜ (.basic (C i)ᶜ (mem_singleton _)))
    · have h_eq := iInf_eq_generateFrom_iUnion_isOpen fam
      have h_sc : @SecondCountableTopology X (generateFrom (⋃ p, {u | @IsOpen X (fam p) u})) :=
        h_eq ▸ @IsQuasiPolishSpace.secondCountableTopology X (⨅ p, fam p) hτ_qp
      refine @isSelivanovSigma0_of_isOpen_generateFrom X t₀ α hα1 _ ?_ h_sc U (h_eq ▸ hU)
      intro g hg; obtain ⟨⟨i, b⟩, hg_open⟩ := mem_iUnion.mp hg
      cases b <;> [exact hτC'_sigma i g hg_open; exact (hτB_sigma i g hg_open).mono (hβ i).le]

/-- **Making countably many $\boldsymbol{\Sigma}^0_\alpha$ sets open**: refines `(X, t₀)` to a
quasi-Polish `τ ≤ t₀` making all `A i` open with all `τ`-open sets in `IsSelivanovSigma0 α`. -/
theorem exists_le_isQuasiPolishSpace_isOpen_of_isSelivanovSigma0 {X : Type*} [t₀ : TopologicalSpace
    X] [hX_qp : IsQuasiPolishSpace X] {ι : Type*} [Countable ι] {α : Ordinal.{0}} (hα : 1 ≤ α) (A :
    ι → Set X) (hA : ∀ i, IsSelivanovSigma0 α (A i)) : ∃ τ : TopologicalSpace X, τ ≤ t₀ ∧
    @IsQuasiPolishSpace X τ ∧ (∀ i, @IsOpen X τ (A i)) ∧ ∀ U : Set X, @IsOpen X τ U →
    @IsSelivanovSigma0 X t₀ α U := by
  choose τi hτi_le hτi_qp hAi_open hτi_sigma using fun i ↦
    exists_le_isQuasiPolishSpace_isOpen_of_isSelivanovSigma0_single (hA i)
  let fam : Option ι → TopologicalSpace X := fun o ↦ o.elim t₀ τi
  have hτ_qp : @IsQuasiPolishSpace X (⨅ o : Option ι, fam o) :=
    @IsQuasiPolishSpace.iInf X t₀ inferInstance inferInstance (Option ι) inferInstance inferInstance
      fam (by rintro (_ | i) <;> [exact le_rfl; exact hτi_le i])
      (by rintro (_ | i) <;> [exact hX_qp; exact hτi_qp i])
  refine ⟨⨅ o : Option ι, fam o, iInf_le fam none, hτ_qp,
    fun i ↦ iInf_le fam (some i) (A i) (hAi_open i), fun U hU ↦ ?_⟩
  have h_eq := iInf_eq_generateFrom_iUnion_isOpen fam
  have h_sc : @SecondCountableTopology X
      (generateFrom (⋃ o : Option ι, {u | @IsOpen X (fam o) u})) :=
    h_eq ▸ @IsQuasiPolishSpace.secondCountableTopology X (⨅ o : Option ι, fam o) hτ_qp
  refine @isSelivanovSigma0_of_isOpen_generateFrom X t₀ α hα _ ?_ h_sc U (h_eq ▸ hU)
  intro g hg; obtain ⟨o, hg_open⟩ := mem_iUnion.mp hg
  rcases o with _ | i <;> [exact (@IsOpen.isSelivanovSigma0_one X t₀ g hg_open).mono hα;
    exact hτi_sigma i g hg_open]

private lemma borel_le_of_isSelivanovSigma0 {X : Type*} (τ t₀ : TopologicalSpace X)
    {α : Ordinal.{0}} (h : ∀ u, @IsOpen X τ u → @IsSelivanovSigma0 X t₀ α u) :
    @borel X τ ≤ @borel X t₀ := fun u hu ↦ by
  induction hu with
  | basic v hv =>
    exact @IsSelivanovSigma0.measurableSet X t₀ (@borel X t₀)
      (@BorelSpace.opensMeasurable X t₀ (@borel X t₀) (@BorelSpace.mk X t₀ (@borel X t₀) rfl))
      α v (h v hv)
  | empty => exact @MeasurableSet.empty X (@borel X t₀)
  | compl _ _ ih => exact ih.compl
  | iUnion _ _ ih => exact @MeasurableSet.iUnion X _ (@borel X t₀) _ _ ih

/-- Making countably many $\boldsymbol{\Delta}^0_\alpha$ sets clopen while preserving `borel X`. -/
theorem exists_le_isQuasiPolishSpace_isClopen_of_isSelivanovDelta0 {X : Type*} [t₀ :
    TopologicalSpace X] [IsQuasiPolishSpace X] {ι : Type*} [Countable ι] {α : Ordinal.{0}} (hα : 1
    ≤ α) (A : ι → Set X) (hA : ∀ i, IsSelivanovDelta0 α (A i)) : ∃ τ : TopologicalSpace X, τ ≤ t₀ ∧
    @IsQuasiPolishSpace X τ ∧ (∀ i, @IsClopen X τ (A i)) ∧ (∀ U : Set X, @IsOpen X τ U →
    @IsSelivanovSigma0 X t₀ α U) ∧ @borel X τ = @borel X t₀ := by
  let B : ι ⊕ ι → Set X := Sum.elim A fun i ↦ (A i)ᶜ
  have hB : ∀ s : ι ⊕ ι, IsSelivanovSigma0 α (B s) := by
    rintro (i | i) <;> [exact (isSelivanovDelta0_iff.mp (hA i)).1;
      exact isSelivanovPi0_iff.mp (isSelivanovDelta0_iff.mp (hA i)).2]
  obtain ⟨τ, hτ_le, hτ_qp, hB_open, hτ_sigma⟩ :=
    exists_le_isQuasiPolishSpace_isOpen_of_isSelivanovSigma0 hα B hB
  have hb_le := borel_le_of_isSelivanovSigma0 τ t₀ hτ_sigma
  exact ⟨τ, hτ_le, hτ_qp, fun i ↦ ⟨(@isOpen_compl_iff X (A i) τ).mp (hB_open (Sum.inr i)),
    hB_open (Sum.inl i)⟩, hτ_sigma, le_antisymm hb_le (@borel_anti X τ t₀ hτ_le)⟩

/-- On any topological Borel space `X`, `MeasurableSet B ↔ ∃ α, 1 ≤ α ∧ IsSelivanovSigma0 α B`. -/
theorem measurableSet_iff_exists_isSelivanovSigma0 {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {B : Set X} : MeasurableSet B ↔ ∃ α : Ordinal.{0}, 1 ≤ α ∧
    IsSelivanovSigma0 α B := by
  refine ⟨fun hB ↦ ?_, fun ⟨_, _, h⟩ ↦ h.measurableSet⟩
  rw [BorelSpace.measurable_eq (α := X)] at hB
  let m : MeasurableSpace X :=
    { MeasurableSet' S := ∃ α : Ordinal.{0}, 1 ≤ α ∧ IsSelivanovSigma0 α S
      measurableSet_empty := ⟨1, le_rfl, IsSelivanovSigma0.empty le_rfl⟩
      measurableSet_compl := fun S ⟨α, _, hS⟩ ↦ ⟨α + 1, le_trans hS.one_le (Order.le_succ α),
        (isSelivanovPi0_compl_iff.mpr hS).isSelivanovSigma0_of_lt (Order.lt_succ α)⟩
      measurableSet_iUnion := fun f hf ↦ by
        choose α _ hα using hf
        exact ⟨max 1 (⨆ i : ℕ, α i), le_max_left 1 _, IsSelivanovSigma0.iUnion_nat fun i ↦
          (hα i).mono ((Ordinal.le_iSup α i).trans (le_max_right 1 _))⟩ }
  exact MeasurableSpace.generateFrom_le (m := m)
    (fun U hU ↦ ⟨1, le_rfl, IsSelivanovSigma0.one hU⟩) B hB

/-- Given countably many Borel sets `A i` in `(X, t₀)`, some finer quasi-Polish `τ ≤ t₀` with
`@borel X τ = @borel X t₀` makes every `A i` open. -/
theorem exists_le_isQuasiPolishSpace_isOpen_of_measurableSet {X : Type*} [t₀ : TopologicalSpace X]
    [IsQuasiPolishSpace X] {ι : Type*} [Countable ι] (A : ι → Set X) (hA : ∀ i, @MeasurableSet X
    (borel X) (A i)) : ∃ τ : TopologicalSpace X, τ ≤ t₀ ∧ @IsQuasiPolishSpace X τ ∧ (∀ i, @IsOpen X
    τ (A i)) ∧ @borel X τ = @borel X t₀ := by
  rcases isEmpty_or_nonempty ι with hI | hI
  · exact ⟨t₀, le_rfl, inferInstance, fun i ↦ hI.elim i, rfl⟩
  · let _ : MeasurableSpace X := borel X; have _ : BorelSpace X := ⟨rfl⟩
    obtain ⟨e, he⟩ := exists_surjective_nat ι
    choose α _ hA_α using fun i ↦ measurableSet_iff_exists_isSelivanovSigma0.mp (hA i)
    let α₀ : Ordinal.{0} := max 1 (⨆ n : ℕ, α (e n))
    obtain ⟨τ, hτ_le, hτ_qp, hA_open, hτ_sigma⟩ :=
      exists_le_isQuasiPolishSpace_isOpen_of_isSelivanovSigma0 (α := α₀) (le_max_left 1 _) A
        fun i ↦ (hA_α i).mono (let ⟨n, hn⟩ := he i
          hn ▸ (Ordinal.le_iSup (fun k : ℕ ↦ α (e k)) n).trans (le_max_right 1 _))
    have hb_le := borel_le_of_isSelivanovSigma0 τ t₀ hτ_sigma
    exact ⟨τ, hτ_le, hτ_qp, hA_open, le_antisymm hb_le (@borel_anti X τ t₀ hτ_le)⟩

/-- Every discrete topological space has a topological basis of clopen sets. -/
theorem isTopologicalBasis_isClopen_of_discreteTopology (X : Type*) [TopologicalSpace X]
    [DiscreteTopology X] : IsTopologicalBasis {W : Set X | IsClopen W} :=
  isTopologicalBasis_of_isOpen_of_nhds (fun _ hW ↦ hW.2) fun x _ hxU _ ↦
    ⟨{x}, ⟨isClosed_discrete _, isOpen_discrete _⟩, mem_singleton x, singleton_subset_iff.mpr hxU⟩

/-- Clopen topological bases are preserved by binary products. -/
theorem isTopologicalBasis_isClopen_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsTopologicalBasis {U : Set X | IsClopen U}) (hY : IsTopologicalBasis {V : Set Y |
    IsClopen V}) : IsTopologicalBasis {W : Set (X × Y) | IsClopen W} :=
  isTopologicalBasis_of_isOpen_of_nhds (fun _ hW ↦ hW.2) fun _ _ hpO hO ↦
    let ⟨_, ⟨U, hU, V, hV, rfl⟩, hpW, hWO⟩ := (hX.prod hY).exists_subset_of_mem_open hpO hO
    ⟨U ×ˢ V, hU.prod hV, hpW, hWO⟩

/-- Clopen topological bases are preserved by arbitrary indexed products. -/
theorem isTopologicalBasis_isClopen_pi {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    (hX : ∀ i, IsTopologicalBasis {U : Set (X i) | IsClopen U}) : IsTopologicalBasis {W : Set (∀ i,
    X i) | IsClopen W} := by
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ hW ↦ hW.2) fun x O hxO hO ↦ ?_
  obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hO x hxO
  choose v hv_cl hx_v hv_u using fun i : I ↦
    (hX i.val).exists_subset_of_mem_open (hu i.val i.property).2 (hu i.val i.property).1
  have _ : Finite I := Finset.finite_toSet I
  exact ⟨⋂ i : I, (fun y : ∀ j, X j ↦ y i.val) ⁻¹' v i,
    isClopen_iInter_of_finite fun i ↦ (hv_cl i).preimage (continuous_apply i.val),
    mem_iInter.mpr fun i ↦ hx_v i,
    fun y hy ↦ hIu fun i hi ↦ hv_u ⟨i, hi⟩ (mem_iInter.mp hy ⟨i, hi⟩)⟩

/-- Clopen topological bases are preserved by `Sigma` disjoint unions. -/
theorem isTopologicalBasis_isClopen_sigma {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    (hX : ∀ i, IsTopologicalBasis {U : Set (X i) | IsClopen U}) : IsTopologicalBasis {W : Set (Σ i,
    X i) | IsClopen W} := by
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ hW ↦ hW.2) fun ⟨i, x⟩ O hxO hO ↦ ?_
  obtain ⟨U, hU_cl, hxU, hUO⟩ := (hX i).exists_subset_of_mem_open hxO (isOpen_sigma_iff.mp hO i)
  refine ⟨Sigma.mk i '' U, ⟨isClosed_sigma_iff.mpr fun j ↦ ?_, isOpenMap_sigmaMk _ hU_cl.2⟩,
    ⟨x, hxU, rfl⟩, image_subset_iff.mpr hUO⟩
  by_cases hij : i = j
  · subst hij; rw [preimage_image_eq _ sigma_mk_injective]; exact hU_cl.1
  · exact (show Sigma.mk j ⁻¹' (Sigma.mk i '' U) = ∅ by ext; simp [hij]) ▸ isClosed_empty

/-- Clopen topological bases pull back along `Topology.IsInducing` maps. -/
theorem _root_.Topology.IsInducing.isTopologicalBasis_isClopen {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsInducing f) (hY : IsTopologicalBasis {W : Set Y |
    IsClopen W}) : IsTopologicalBasis {U : Set X | IsClopen U} := by
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ hU ↦ hU.2) fun x O hxO hO ↦ ?_
  obtain ⟨V, hV, rfl⟩ := hf.isOpen_iff.mp hO
  obtain ⟨W, hW_cl, hxW, hWV⟩ := hY.exists_subset_of_mem_open hxO hV
  exact ⟨f ⁻¹' W, hW_cl.preimage hf.continuous, hxW, preimage_mono hWV⟩

/-- Clopen topological bases pass to arbitrary subspaces. -/
theorem isTopologicalBasis_isClopen_subtype {X : Type*} [TopologicalSpace X] (hX :
    IsTopologicalBasis {W : Set X | IsClopen W}) (S : Set X) : IsTopologicalBasis {U : Set S |
    IsClopen U} :=
  IsInducing.subtypeVal.isTopologicalBasis_isClopen hX

/-- Every $T_0$ space with a clopen topological basis is `TotallyDisconnectedSpace`. -/
theorem totallyDisconnectedSpace_of_isTopologicalBasis_isClopen {X : Type*} [TopologicalSpace X]
    [T0Space X] (hX : IsTopologicalBasis {W : Set X | IsClopen W}) : TotallyDisconnectedSpace X :=
    by
  refine ⟨fun S _ hS x hx y hy ↦ ?_⟩
  by_contra hxy; obtain ⟨U, hU, ⟨hxU, hyU⟩ | ⟨hyU, hxU⟩⟩ := exists_isOpen_xor_mem hxy
  · obtain ⟨W, hW_cl, hxW, hWU⟩ := hX.exists_subset_of_mem_open hxU hU
    exact hyU (hWU (IsPreconnected.subset_isClopen hS hW_cl ⟨x, hx, hxW⟩ hy))
  · obtain ⟨W, hW_cl, hyW, hWU⟩ := hX.exists_subset_of_mem_open hyU hU
    exact hxU (hWU (IsPreconnected.subset_isClopen hS hW_cl ⟨y, hy, hyW⟩ hx))

/-- **Zero-dimensional Polish refinement**: adjoining countably many `t₀`-closed sets refines any
quasi-Polish space `(X, t₀)` to a zero-dimensional Polish topology preserving `borel X`. -/
theorem
    _root_.TopologicalSpace.IsQuasiPolishSpace.exists_zeroDimensional_polishSpace_adjoin_isClosed
    {X : Type*} [t₀ : TopologicalSpace X] [IsQuasiPolishSpace X] :
    ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ @PolishSpace X (t₀ ⊓ generateFrom (range F)) ∧
      @TotallyDisconnectedSpace X (t₀ ⊓ generateFrom (range F)) ∧
      @IsTopologicalBasis X (t₀ ⊓ generateFrom (range F))
        {U : Set X | @IsClopen X (t₀ ⊓ generateFrom (range F)) U} ∧
      @IsQuasiPolishSpace X (t₀ ⊓ generateFrom (range F)) ∧
      @borel X (t₀ ⊓ generateFrom (range F)) = @borel X t₀ := by
  obtain ⟨f, hf_emb, hf_range⟩ :=
    (isQuasiPolishSpace_iff_exists_isSelivanovPi0_two X).mp inferInstance
  let F : ℕ → Set X := fun n ↦ {x : X | ¬ f x n}
  have hF_open_compl (n : ℕ) : IsOpen {x : X | f x n} :=
    continuous_Prop.mp ((continuous_apply n).comp hf_emb.continuous)
  have hF_closed : ∀ n, IsClosed (F n) := fun n ↦ (hF_open_compl n).isClosed_compl
  refine ⟨F, hF_closed, ?_⟩
  let g : X → (ℕ → Bool) := fun x n ↦ @ite _ (f x n) (Classical.propDecidable _) true false
  let p : (ℕ → Bool) → (ℕ → Prop) := fun α n ↦ α n = true
  have hp_cont : Continuous p := continuous_pi fun n ↦ continuous_Prop.mpr <| by
    convert (isOpen_discrete ({true} : Set Bool)).preimage
      (@continuous_apply ℕ (fun _ ↦ Bool) _ n) using 1; ext α; simp [p]
  have hg_true (x : X) (n : ℕ) : g x n = true ↔ f x n := by simp [g]
  have hg_false (x : X) (n : ℕ) : g x n = false ↔ x ∈ F n := by simp [g, F]
  have hfg : p ∘ g = f := funext fun x ↦ funext fun n ↦ propext (hg_true x n)
  have ht'_eq : t₀ ⊓ generateFrom (range F) = TopologicalSpace.induced g inferInstance := by
    refine le_antisymm ?_ (le_inf ?_ ?_)
    · rw [Pi.topologicalSpace, induced_iInf]; refine le_iInf fun n ↦ ?_
      rw [induced_compose]; rintro _ ⟨u, _, rfl⟩
      rw [(show u = ⋃ b ∈ u, ({b} : Set Bool) by ext; simp), preimage_iUnion₂]
      refine @isOpen_biUnion X Bool (t₀ ⊓ generateFrom (range F)) u _ fun b _ ↦ ?_
      cases b
      · exact (Set.ext fun x ↦ hg_false x n : ((fun α : ℕ → Bool ↦ α n) ∘ g) ⁻¹' {false} = F n) ▸
          @inf_le_right _ _ t₀ (generateFrom (range F)) (F n) (GenerateOpen.basic (F n) ⟨n, rfl⟩)
      · exact (Set.ext fun x ↦ hg_true x n :
            ((fun α : ℕ → Bool ↦ α n) ∘ g) ⁻¹' {true} = {x : X | f x n}) ▸
          @inf_le_left _ _ t₀ (generateFrom (range F)) _ (hF_open_compl n)
    · rw [hf_emb.isInducing.eq_induced, ← hfg, ← induced_compose]
      exact induced_mono hp_cont.le_induced
    · rw [le_generateFrom_iff_subset_isOpen]; rintro _ ⟨n, rfl⟩
      exact ⟨(fun α : ℕ → Bool ↦ α n) ⁻¹' {false},
        (isOpen_discrete ({false} : Set Bool)).preimage (continuous_apply n),
        Set.ext fun x ↦ hg_false x n⟩
  have hg_ind : @IsInducing X (ℕ → Bool) (t₀ ⊓ generateFrom (range F)) inferInstance g :=
    @isInducing_iff X (ℕ → Bool) (t₀ ⊓ generateFrom (range F)) inferInstance g |>.mpr ht'_eq
  have hg_emb : @IsEmbedding X (ℕ → Bool) (t₀ ⊓ generateFrom (range F)) inferInstance g :=
    @IsEmbedding.mk X (ℕ → Bool) (t₀ ⊓ generateFrom (range F)) inferInstance g hg_ind
      fun _ _ hxy ↦ hf_emb.injective (by simpa [← hfg] using congr_arg p hxy)
  have hg_range : range g = p ⁻¹' range f := by
    ext α; simp only [mem_range, mem_preimage]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx ▸ congr_fun hfg.symm x⟩, fun ⟨x, hx⟩ ↦ ⟨x, funext fun n ↦ ?_⟩⟩
    rw [Bool.eq_iff_iff, hg_true, hx]
  have _ : PolishSpace (range g) := (hg_range ▸ hf_range.preimage hp_cont).polishSpace
  let e_hom :=
    @IsEmbedding.toHomeomorph X (ℕ → Bool) (t₀ ⊓ generateFrom (range F)) inferInstance g hg_emb
  have h_pol : @PolishSpace X (t₀ ⊓ generateFrom (range F)) :=
    @IsClosedEmbedding.polishSpace X (range g) (t₀ ⊓ generateFrom (range F)) inferInstance
      inferInstance e_hom (@Homeomorph.isClosedEmbedding X (range g)
        (t₀ ⊓ generateFrom (range F)) inferInstance e_hom)
  have h_clopen : @IsTopologicalBasis X (t₀ ⊓ generateFrom (range F))
      {U : Set X | @IsClopen X (t₀ ⊓ generateFrom (range F)) U} :=
    @IsInducing.isTopologicalBasis_isClopen X (ℕ → Bool) (t₀ ⊓ generateFrom (range F))
      inferInstance g hg_ind
      (isTopologicalBasis_isClopen_pi fun _ ↦ isTopologicalBasis_isClopen_of_discreteTopology Bool)
  have h_qp : @IsQuasiPolishSpace X (t₀ ⊓ generateFrom (range F)) :=
    @PolishSpace.isQuasiPolishSpace X (t₀ ⊓ generateFrom (range F)) h_pol
  have h_td : @TotallyDisconnectedSpace X (t₀ ⊓ generateFrom (range F)) :=
    @totallyDisconnectedSpace_of_isTopologicalBasis_isClopen X (t₀ ⊓ generateFrom (range F))
      (@IsQuasiPolishSpace.t0Space X (t₀ ⊓ generateFrom (range F)) h_qp) h_clopen
  have ht'_gen := inf_generateFrom_eq t₀ (range F)
  have h_sc : @SecondCountableTopology X (generateFrom ({v | @IsOpen X t₀ v} ∪ range F)) :=
    ht'_gen ▸ @IsQuasiPolishSpace.secondCountableTopology X (t₀ ⊓ generateFrom (range F)) h_qp
  have hb_le := borel_le_of_isSelivanovSigma0 (t₀ ⊓ generateFrom (range F)) t₀ (α := 2) fun w hw ↦
    @isSelivanovSigma0_of_isOpen_generateFrom X t₀ 2 (by norm_num) _
      (by rintro v (hv | ⟨n, rfl⟩) <;> [exact hv.isSelivanovSigma0_one.mono (by norm_num);
        exact (hF_closed n).isSelivanovSigma0_two]) h_sc w (ht'_gen ▸ hw)
  exact ⟨h_pol, h_td, h_clopen, h_qp,
    le_antisymm hb_le (@borel_anti X (t₀ ⊓ generateFrom (range F)) t₀ inf_le_left)⟩

/-- Every quasi-Polish topology `t₁` admits a finer clopen-based quasi-Polish topology `τ₂ ≤ t₁`
preserving `borel X`. -/
theorem exists_le_isQuasiPolishSpace_isTopologicalBasis_isClopen (X : Type*) [t₁ : TopologicalSpace
    X] [IsQuasiPolishSpace X] : ∃ τ₂ : TopologicalSpace X, τ₂ ≤ t₁ ∧ @IsQuasiPolishSpace X τ₂ ∧
    @IsTopologicalBasis X τ₂ {W : Set X | @IsClopen X τ₂ W} ∧ @borel X τ₂ = @borel X t₁ :=
  let ⟨F, _, _, _, h_clopen, h_qp, h_borel⟩ :=
    IsQuasiPolishSpace.exists_zeroDimensional_polishSpace_adjoin_isClosed (X := X)
  ⟨t₁ ⊓ generateFrom (range F), inf_le_left, h_qp, h_clopen, h_borel⟩

/-- **Standard Borel theorem**: every quasi-Polish Borel space is `StandardBorelSpace`. -/
instance (priority := 100) _root_.TopologicalSpace.IsQuasiPolishSpace.standardBorelSpace
    {X : Type*} [TopologicalSpace X] [IsQuasiPolishSpace X] [MeasurableSpace X] [BorelSpace X] :
    StandardBorelSpace X :=
  let ⟨F, _, hPol, _, _, _, hBorel⟩ :=
    IsQuasiPolishSpace.exists_zeroDimensional_polishSpace_adjoin_isClosed (X := X)
  ⟨⟨_, @BorelSpace.mk X (_ ⊓ generateFrom (range F)) _
    ((BorelSpace.measurable_eq (α := X)).trans hBorel.symm), hPol⟩⟩

/-! ### Open quotients, Baire category, and continuous sections -/

private def baireToSierpinskiCube (α : ℕ → ℕ) (m : ℕ) : Prop := m ∈ range α

private lemma continuous_baireToSierpinskiCube : Continuous baireToSierpinskiCube := by
  refine continuous_pi fun m ↦ continuous_Prop.mpr ?_
  exact (show {α : ℕ → ℕ | baireToSierpinskiCube α m} = ⋃ k : ℕ, (fun α : ℕ → ℕ ↦ α k) ⁻¹' {m} by
    ext α; simp [baireToSierpinskiCube]) ▸
      isOpen_iUnion fun k ↦ (isOpen_discrete ({m} : Set ℕ)).preimage (continuous_apply k)

/-- Every quasi-Polish space `X` is a continuous open surjection image of a zero-dimensional Polish
space `Z`. -/
theorem
    _root_.TopologicalSpace.IsQuasiPolishSpace.exists_zeroDimensional_polishSpace_open_surjective
    (X : Type*) [TopologicalSpace X] [IsQuasiPolishSpace X] :
    ∃ (Z : Type) (_ : TopologicalSpace Z), PolishSpace Z ∧ TotallyDisconnectedSpace Z ∧
      IsTopologicalBasis {U : Set Z | IsClopen U} ∧ ∃ q : Z → X, Continuous q ∧
      IsOpenMap q ∧ Surjective q := by
  obtain ⟨U, hU0, hU_open, hU_basis⟩ := exists_nat_open_basis_zero_univ X
  have hE_emb : IsEmbedding (sierpinskiEval U) := isEmbedding_sierpinskiEval hU_basis
  let S : Set (ℕ → ℕ) := baireToSierpinskiCube ⁻¹' range (sierpinskiEval U)
  have _ : PolishSpace S := IsSelivanovPi0.polishSpace
    (hE_emb.isSelivanovPi0_two_range.preimage continuous_baireToSierpinskiCube)
  have hS_clopen : IsTopologicalBasis {W : Set S | IsClopen W} :=
    isTopologicalBasis_isClopen_subtype (isTopologicalBasis_isClopen_pi
      fun _ : ℕ ↦ isTopologicalBasis_isClopen_of_discreteTopology ℕ) S
  have _ : TotallyDisconnectedSpace S :=
    totallyDisconnectedSpace_of_isTopologicalBasis_isClopen hS_clopen
  choose q hq using fun z : S ↦ z.property
  have hq_mem : ∀ (z : S) (n : ℕ), q z ∈ U n ↔ ∃ k : ℕ, z.val k = n := fun z n ↦ by
    have hz := congr_fun (hq z) n; rw [sierpinskiEval_apply] at hz; exact iff_of_eq hz
  have hq_cont : Continuous q := by
    rw [hU_basis.continuous_iff]; rintro _ ⟨n, rfl⟩
    exact (show q ⁻¹' U n = ⋃ k : ℕ, (fun z : S ↦ z.val k) ⁻¹' {n} by ext z; simp [hq_mem]) ▸
      isOpen_iUnion fun k ↦
        (isOpen_discrete ({n} : Set ℕ)).preimage ((continuous_apply k).comp continuous_subtypeVal)
  have hq_surj : Surjective q := fun x ↦ by
    let α : ℕ → ℕ := fun k ↦ @ite _ (x ∈ U k) (Classical.propDecidable _) k 0
    have hα : baireToSierpinskiCube α = sierpinskiEval U x := funext fun n ↦ propext <| by
      rw [sierpinskiEval_apply]; change (∃ k, α k = n) ↔ x ∈ U n
      refine ⟨?_, fun hxn ↦ ⟨n, by dsimp [α]; split_ifs; rfl⟩⟩
      rintro ⟨k, rfl⟩; dsimp [α]; split_ifs with hxk <;> [exact hxk; simp [hU0]]
    exact ⟨⟨α, ⟨x, hα.symm⟩⟩, hE_emb.injective ((hq ⟨α, ⟨x, hα.symm⟩⟩).trans hα)⟩
  have hq_open : IsOpenMap q := by
    intro W hW; rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨z, hzW, rfl⟩; obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.mp hW
    obtain ⟨I, u, hu, hzu⟩ := isOpen_pi_iff.mp hV_open z.val hzW
    refine ⟨⋂ i ∈ I, U (z.val i), ?_, isOpen_biInter_finset fun i _ ↦ hU_open (z.val i),
      mem_iInter₂.mpr fun i _ ↦ (hq_mem z (z.val i)).mpr ⟨i, rfl⟩⟩
    intro x hx; rw [mem_iInter₂] at hx; let N := I.sup id + 1
    let α : ℕ → ℕ := fun k ↦ if k ∈ I then z.val k else if k < N then 0 else
      @ite _ (x ∈ U (k - N)) (Classical.propDecidable _) (k - N) 0
    have hαI : ∀ i ∈ I, α i = z.val i := fun i hi ↦ by simp [α, hi]
    have hα_eval : baireToSierpinskiCube α = sierpinskiEval U x := funext fun n ↦ propext <| by
      rw [sierpinskiEval_apply]; change (∃ k, α k = n) ↔ x ∈ U n
      refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hxn ↦ ⟨n + N, ?_⟩⟩
      · subst hk; dsimp [α]
        split_ifs with hkI _ hxk <;> [exact hx k hkI; simp [hU0]; exact hxk; simp [hU0]]
      · have h_not_I : n + N ∉ I := fun hm ↦ by
          have hle : n + N ≤ I.sup id := Finset.le_sup (f := id) hm; omega
        have h_not_lt : ¬ n + N < N := by omega
        simp [α, h_not_I, h_not_lt, hxn]
    let w : S := ⟨α, ⟨x, hα_eval.symm⟩⟩
    have hwV : w ∈ Subtype.val ⁻¹' V := hzu fun i hi ↦ by
      rw [show w.val i = z.val i from hαI i hi]; exact (hu i hi).2
    exact ⟨w, hwV, hE_emb.injective ((hq w).trans hα_eval)⟩
  exact ⟨S, inferInstance, inferInstance, inferInstance, hS_clopen, q, hq_cont, hq_open, hq_surj⟩

/-- **Open quotient theorem**: every continuous open $T_0$ quotient of a quasi-Polish space is
quasi-Polish. -/
theorem _root_.TopologicalSpace.IsQuasiPolishSpace.of_isOpenMap_surjective {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [IsQuasiPolishSpace X] [T0Space Y] {f : X → Y}
    (hf_cont : Continuous f) (hf_open : IsOpenMap f) (hf_surj : Surjective f) : IsQuasiPolishSpace
    Y := by
  obtain ⟨Z, _, _, _, _, q, hq_cont, hq_open, hq_surj⟩ :=
    IsQuasiPolishSpace.exists_zeroDimensional_polishSpace_open_surjective X
  exact PolishSpace.isQuasiPolishSpace_of_isOpenMap_surjective
    (hf_cont.comp hq_cont) (hf_open.comp hq_open) (hf_surj.comp hq_surj)

/-- In any quasi-Polish space `X`, every countable intersection of dense `IsSelivanovPi0 2` subsets
is dense. -/
theorem dense_iInter_of_isSelivanovPi0_two {X : Type*} [TopologicalSpace X] [IsQuasiPolishSpace X]
    {ι : Type*} [Countable ι] {A : ι → Set X} (hA : ∀ i, IsSelivanovPi0 2 (A i)) (hd : ∀ i, Dense
    (A i)) : Dense (⋂ i, A i) := by
  obtain ⟨Z, _, _, _, _, q, hq_cont, hq_open, hq_surj⟩ :=
    IsQuasiPolishSpace.exists_zeroDimensional_polishSpace_open_surjective X
  choose O hO_open hO_eq using fun i ↦
    isGδ_iff_eq_iInter_nat.mp (isSelivanovPi0_two_iff_isGδ.mp ((hA i).preimage hq_cont))
  have hO_dense : ∀ p : ι × ℕ, Dense (O p.1 p.2) := fun ⟨i, n⟩ ↦
    ((hd i).preimage hq_open).mono (hO_eq i ▸ iInter_subset (O i) n)
  have h_inter_dense : Dense (⋂ i, q ⁻¹' A i) :=
    (show (⋂ i, q ⁻¹' A i) = ⋂ p : ι × ℕ, O p.1 p.2 by ext z; simp [hO_eq]) ▸
      dense_iInter_of_isOpen (fun p : ι × ℕ ↦ hO_open p.1 p.2) hO_dense
  rw [← preimage_iInter] at h_inter_dense
  intro x; rw [mem_closure_iff]; intro U hU hxU; obtain ⟨z, rfl⟩ := hq_surj x
  obtain ⟨w, hwU, hwA⟩ := mem_closure_iff.mp (h_inter_dense z) (q ⁻¹' U) (hU.preimage hq_cont) hxU
  exact ⟨q w, hwU, hwA⟩

/-- Binary intersection of dense `IsSelivanovPi0 2` sets in a quasi-Polish space is dense. -/
theorem IsSelivanovPi0.dense_inter {X : Type*} [TopologicalSpace X] [IsQuasiPolishSpace X] {A B :
    Set X} (hA : IsSelivanovPi0 2 A) (hB : IsSelivanovPi0 2 B) (hdA : Dense A) (hdB : Dense B) :
    Dense (A ∩ B) :=
  (show A ∩ B = ⋂ b : Bool, cond b A B by ext; simp [Bool.forall_bool, and_comm]) ▸
    dense_iInter_of_isSelivanovPi0_two (fun b ↦ by cases b <;> assumption)
      fun b ↦ by cases b <;> assumption

/-- `ℚ` with its standard order topology is not quasi-Polish. -/
theorem not_isQuasiPolishSpace_rat : ¬ IsQuasiPolishSpace ℚ := fun h ↦ by
  have _ : BaireSpace ℚ := @IsQuasiPolishSpace.baireSpace ℚ _ h
  have hd : Dense (⋂ q : ℚ, ({q}ᶜ : Set ℚ)) := dense_iInter_of_isOpen
    (fun _ ↦ isClosed_singleton.isOpen_compl)
    fun q ↦ dense_compl_singleton_iff_not_open.mpr (not_isOpen_singleton q)
  exact ((show (⋂ q : ℚ, ({q}ᶜ : Set ℚ)) = ∅ by ext; simp) ▸ hd).nonempty.elim fun _ hx ↦ hx

private lemma exists_countable_clopen_basis {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] (hB : IsTopologicalBasis {U : Set X | IsClopen U}) : ∃ C : ℕ → Set
    X, (∀ k, IsClopen (C k)) ∧ IsTopologicalBasis (range C) := by
  let B₀ := countableBasis X; have hB₀ : IsTopologicalBasis B₀ := isBasis_countableBasis X
  have _ : Countable B₀ := (countable_countableBasis X).to_subtype
  have h_cov : ∀ b : B₀, ∃ T : Set (Set X), T.Countable ∧
      (∀ u ∈ T, IsClopen u ∧ u ⊆ b.val) ∧ ⋃₀ T = b.val := fun b ↦ by
    let S := {u : Set X | IsClopen u ∧ u ⊆ b.val}
    have h_eq : ⋃₀ S = b.val := Subset.antisymm (fun _ ⟨_, ⟨_, hub⟩, hxu⟩ ↦ hub hxu) fun _ hxb ↦
      let ⟨u, hu_cl, hxu, hub⟩ := hB.exists_subset_of_mem_open hxb (hB₀.isOpen b.property)
      ⟨u, ⟨hu_cl, hub⟩, hxu⟩
    obtain ⟨T, hT_count, hTS, hT_union⟩ := isOpen_sUnion_countable S fun _ hu ↦ hu.1.isOpen
    exact ⟨T, hT_count, fun u hu ↦ hTS hu, hT_union.trans h_eq⟩
  choose T hT_count hT_cl hT_eq using h_cov
  let U_all : Set (Set X) := insert univ (⋃ b : B₀, T b)
  have _ : Countable U_all := ((countable_iUnion hT_count).insert univ).to_subtype
  have _ : Nonempty U_all := ⟨⟨univ, mem_insert univ _⟩⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat U_all
  have hfk_clopen : ∀ k, IsClopen (f k).val := fun k ↦
    (f k).property.elim (fun h ↦ h ▸ isClopen_univ) fun hm ↦
      let ⟨b, hb⟩ := mem_iUnion.mp hm; (hT_cl b (f k).val hb).1
  refine ⟨fun k ↦ (f k).val, hfk_clopen, isTopologicalBasis_of_isOpen_of_nhds
    (by rintro _ ⟨k, rfl⟩; exact (hfk_clopen k).isOpen) fun x V hxV hV ↦ ?_⟩
  obtain ⟨b, hbB₀, hxb, hbV⟩ := hB₀.exists_subset_of_mem_open hxV hV
  have hxb' : x ∈ ⋃₀ T ⟨b, hbB₀⟩ := (hT_eq ⟨b, hbB₀⟩).symm ▸ hxb
  obtain ⟨u, huT, hxu⟩ := mem_sUnion.mp hxb'
  obtain ⟨k, hk⟩ := hf ⟨u, mem_insert_of_mem univ (mem_iUnion.mpr ⟨⟨b, hbB₀⟩, huT⟩)⟩
  have hfk : (f k).val = u := congr_arg Subtype.val hk
  exact ⟨(f k).val, ⟨k, rfl⟩, hfk.symm ▸ hxu, hfk.symm ▸ (hT_cl ⟨b, hbB₀⟩ u huT).2.trans hbV⟩

private structure ClopenLevel {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    (p : P → X) where
  (W : ℕ → Set X) (O : ℕ → Set P)
  isClopen_W : ∀ j, IsClopen (W j)
  pairwise_disjoint_W : Pairwise (Function.onFun Disjoint W)
  iUnion_W : (⋃ j, W j) = univ
  isOpen_O : ∀ j, IsOpen (O j)
  subset_image_O : ∀ j, W j ⊆ p '' O j
  subset_preimage_W : ∀ j, O j ⊆ p ⁻¹' W j

private lemma exists_next_clopenLevel {P X : Type*} [MetricSpace P] [TopologicalSpace X] {U : ℕ →
    Set P} (hU_open : ∀ n, IsOpen (U n)) (hU_basis : IsTopologicalBasis (range U)) {C : ℕ → Set X}
    (hC_clopen : ∀ k, IsClopen (C k)) (hC_basis : IsTopologicalBasis (range C)) {p : P → X}
    (hp_cont : Continuous p) (hp_open : IsOpenMap p) (k : ℕ) (L : ClopenLevel p) : ∃ L' :
    ClopenLevel p, (∀ idx, L'.W idx ⊆ L.W (Nat.unpair idx).1) ∧ (∀ idx, L'.W idx ⊆ C k ∨ L'.W idx ⊆
    (C k)ᶜ) ∧ ∀ idx, (L'.W idx).Nonempty → (∃ c : P, L'.O idx ⊆ Metric.ball c (1 / ((k : ℝ) + 1)))
    ∧ closure (L'.O idx) ⊆ L.O (Nat.unpair idx).1 := by
  have hstep : ∀ j : ℕ, ∃ (D : ℕ → Set X) (O' : ℕ → Set P), (∀ m, IsClopen (D m)) ∧
      Pairwise (Function.onFun Disjoint D) ∧ (⋃ m, D m) = L.W j ∧ (∀ m, IsOpen (O' m)) ∧
      (∀ m, D m ⊆ p '' O' m) ∧ (∀ m, O' m ⊆ p ⁻¹' D m) ∧ (∀ m, D m ⊆ C k ∨ D m ⊆ (C k)ᶜ) ∧
      ∀ m, (D m).Nonempty → (∃ c : P, O' m ⊆ Metric.ball c (1 / ((k : ℝ) + 1))) ∧
        closure (O' m) ⊆ L.O j := fun j ↦ by
    let G : ℕ → Set P := fun n ↦
      @ite _ ((∃ c : P, U n ⊆ Metric.ball c (1 / ((k : ℝ) + 1))) ∧ closure (U n) ⊆ L.O j)
        (Classical.propDecidable _) (U n) ∅
    have hG_open : ∀ n, IsOpen (G n) := fun n ↦ by
      dsimp [G]; split_ifs <;> [exact hU_open n; exact isOpen_empty]
    have hG_union : (⋃ n, G n) = L.O j := by
      ext z; simp only [mem_iUnion]; constructor
      · rintro ⟨n, hzn⟩; dsimp [G] at hzn
        split_ifs at hzn with hcond <;> [exact hcond.2 (subset_closure hzn); exact False.elim hzn]
      · intro hzO
        have h_nhds : L.O j ∩ Metric.ball z (1 / ((k : ℝ) + 1)) ∈ 𝓝 z :=
          ((L.isOpen_O j).inter Metric.isOpen_ball).mem_nhds
            ⟨hzO, Metric.mem_ball_self (by positivity)⟩
        obtain ⟨_, ⟨n, rfl⟩, hzn, hn_cl⟩ := hU_basis.exists_closure_subset h_nhds
        have hcond :
            (∃ c : P, U n ⊆ Metric.ball c (1 / ((k : ℝ) + 1))) ∧ closure (U n) ⊆ L.O j :=
          ⟨⟨z, (subset_closure.trans hn_cl).trans inter_subset_right⟩,
            hn_cl.trans inter_subset_left⟩
        exact ⟨n, by simp only [G, hcond, and_self, ↓reduceIte]; exact hzn⟩
    have hW_cov : L.W j ⊆ ⋃ n, p '' G n := by
      rw [← image_iUnion, hG_union]; exact L.subset_image_O j
    obtain ⟨e, he⟩ := exists_surjective_nat ((ℕ × ℕ) × Bool)
    let R : ℕ → Set X := fun m ↦
      @ite _ (C (e m).1.1 ⊆ p '' G (e m).1.2) (Classical.propDecidable _)
        (L.W j ∩ C (e m).1.1 ∩ cond (e m).2 (C k) (C k)ᶜ) ∅
    have hR_clopen (m : ℕ) : IsClopen (R m) := by
      dsimp [R]; split_ifs
      · exact ((L.isClopen_W j).inter (hC_clopen (e m).1.1)).inter
          (by cases (e m).2 <;> [exact (hC_clopen k).compl; exact hC_clopen k])
      · exact isClopen_empty
    have hR_sub_V (m : ℕ) : R m ⊆ p '' G (e m).1.2 := by
      dsimp [R]; split_ifs with hsub
      · exact inter_subset_left.trans (inter_subset_right.trans hsub)
      · exact empty_subset _
    have hR_sub_K (m : ℕ) : R m ⊆ C k ∨ R m ⊆ (C k)ᶜ := by
      dsimp [R]; split_ifs
      · cases (e m).2 <;> [exact Or.inr inter_subset_right; exact Or.inl inter_subset_right]
      · exact Or.inl (empty_subset _)
    have hR_union : (⋃ m, R m) = L.W j := by
      ext x; simp only [mem_iUnion]; refine ⟨fun ⟨m, hxm⟩ ↦ ?_, fun hxW ↦ ?_⟩
      · dsimp [R] at hxm; split_ifs at hxm <;> [exact hxm.1.1; exact False.elim hxm]
      · obtain ⟨n, hxn⟩ := mem_iUnion.mp (hW_cov hxW)
        obtain ⟨_, ⟨i, rfl⟩, hxi, hiV⟩ :=
          hC_basis.exists_subset_of_mem_open hxn (hp_open (G n) (hG_open n))
        by_cases hxK : x ∈ C k
        · obtain ⟨m, hm⟩ := he ((i, n), true); exact ⟨m, by simp [R, hm, hiV, hxW, hxi, hxK]⟩
        · obtain ⟨m, hm⟩ := he ((i, n), false); exact ⟨m, by simp [R, hm, hiV, hxW, hxi, hxK]⟩
    let D : ℕ → Set X := disjointed R
    have hD_clopen (m : ℕ) : IsClopen (D m) := by
      dsimp [D]; rw [disjointed_eq_inter_compl]
      have h_eq : (⋂ i < m, (R i)ᶜ) = ⋂ i ∈ Finset.range m, (R i)ᶜ := by ext; simp
      exact (hR_clopen m).inter (h_eq ▸ isClopen_biInter_finset fun i _ ↦ (hR_clopen i).compl)
    have hD_sub (m : ℕ) : D m ⊆ p '' G (e m).1.2 := (disjointed_subset R m).trans (hR_sub_V m)
    let O' : ℕ → Set P := fun m ↦ G (e m).1.2 ∩ p ⁻¹' D m
    refine ⟨D, O', hD_clopen, disjoint_disjointed R, iUnion_disjointed.trans hR_union,
      fun m ↦ (hG_open (e m).1.2).inter ((hD_clopen m).isOpen.preimage hp_cont),
      fun m x hx ↦ let ⟨z, hzG, hzx⟩ := hD_sub m hx; ⟨z, ⟨hzG, by simpa [hzx] using hx⟩, hzx⟩,
      fun _ ↦ inter_subset_right,
      fun m ↦ (hR_sub_K m).imp (Subset.trans (disjointed_subset R m))
        (Subset.trans (disjointed_subset R m)), fun m ⟨x, hxD⟩ ↦ ?_⟩
    obtain ⟨z, hzG, _⟩ := hD_sub m hxD; dsimp [G] at hzG; split_ifs at hzG with hcond
    · have hG_eq : G (e m).1.2 = U (e m).1.2 := by simp only [G, hcond, and_self, ↓reduceIte]
      have hO'_sub : O' m ⊆ U (e m).1.2 := hG_eq ▸ inter_subset_left
      obtain ⟨c, hc⟩ := hcond.1
      exact ⟨⟨c, hO'_sub.trans hc⟩, (closure_mono hO'_sub).trans hcond.2⟩
    · exact False.elim hzG
  choose D O' hD_clopen hD_disj hD_union hO'_open hD_img hO'_pre hD_C hD_ball using hstep
  let W' : ℕ → Set X := fun idx ↦ D (Nat.unpair idx).1 (Nat.unpair idx).2
  let O_next : ℕ → Set P := fun idx ↦ O' (Nat.unpair idx).1 (Nat.unpair idx).2
  have hW'_sub : ∀ idx, W' idx ⊆ L.W (Nat.unpair idx).1 := fun idx ↦
    (hD_union (Nat.unpair idx).1).symm ▸ subset_iUnion (D (Nat.unpair idx).1) (Nat.unpair idx).2
  have hW'_disj : Pairwise (Function.onFun Disjoint W') := fun idx₁ idx₂ hne ↦ by
    by_cases hj : (Nat.unpair idx₁).1 = (Nat.unpair idx₂).1
    · have hm : (Nat.unpair idx₁).2 ≠ (Nat.unpair idx₂).2 := fun hm_eq ↦
        hne (Nat.pairEquiv.symm.injective (Prod.ext hj hm_eq))
      dsimp [Function.onFun, W']; rw [hj]; exact hD_disj (Nat.unpair idx₂).1 hm
    · exact (L.pairwise_disjoint_W hj).mono (hW'_sub idx₁) (hW'_sub idx₂)
  have hW'_union : (⋃ idx, W' idx) = univ := eq_univ_of_forall fun x ↦ by
    obtain ⟨j, hxj⟩ := mem_iUnion.mp (L.iUnion_W.symm ▸ mem_univ x)
    obtain ⟨m, hxjm⟩ := mem_iUnion.mp ((hD_union j).symm ▸ hxj)
    exact mem_iUnion.mpr ⟨Nat.pair j m, by dsimp [W']; rwa [Nat.unpair_pair]⟩
  exact ⟨⟨W', O_next, fun _ ↦ hD_clopen _ _, hW'_disj, hW'_union, fun _ ↦ hO'_open _ _,
    fun _ ↦ hD_img _ _, fun _ ↦ hO'_pre _ _⟩, hW'_sub, fun _ ↦ hD_C _ _,
    fun _ hne ↦ hD_ball _ _ hne⟩

/-- Every continuous open surjection `p : P → X` from a Polish space `P` onto a second-countable
$T_0$ space `X` with a clopen basis admits a continuous section `s : X → P`. -/
theorem _root_.PolishSpace.exists_continuous_section_of_isOpenMap_surjective {P X : Type*}
    [TopologicalSpace P] [TopologicalSpace X] [PolishSpace P] [T0Space X] [SecondCountableTopology
    X] (hB_clopen : IsTopologicalBasis {U : Set X | IsClopen U}) {p : P → X} (hp_cont : Continuous
    p) (hp_open : IsOpenMap p) (hp_surj : Surjective p) : ∃ s : X → P, Continuous s ∧ RightInverse
    s p := by
  let _ : UpgradedIsCompletelyMetrizableSpace P := upgradeIsCompletelyMetrizable P
  obtain ⟨U, _, hU_open, hU_basis⟩ := exists_nat_open_basis_zero_univ P
  obtain ⟨C, hC_clopen, hC_basis⟩ := exists_countable_clopen_basis hB_clopen
  let base : ClopenLevel p :=
    { W := fun j ↦ if j = 0 then univ else ∅, O := fun j ↦ if j = 0 then univ else ∅
      isClopen_W := fun _ ↦ by split_ifs <;> [exact isClopen_univ; exact isClopen_empty]
      pairwise_disjoint_W := fun _ _ hij ↦ disjoint_left.mpr fun _ hxi hxj ↦ by
        dsimp at hxi hxj; split_ifs at hxi hxj <;> simp_all
      iUnion_W := eq_univ_of_forall fun _ ↦ mem_iUnion.mpr ⟨0, by simp⟩
      isOpen_O := fun _ ↦ by split_ifs <;> [exact isOpen_univ; exact isOpen_empty]
      subset_image_O := fun _ ↦ by
        split_ifs <;> [rw [image_univ, hp_surj.range_eq]; exact empty_subset _]
      subset_preimage_W := fun _ ↦ by split_ifs <;> simp }
  let step (k : ℕ) (L : ClopenLevel p) :=
    exists_next_clopenLevel hU_open hU_basis hC_clopen hC_basis hp_cont hp_open k L
  let L : ℕ → ClopenLevel p := fun k ↦ Nat.recOn k base fun j prev ↦ (step j prev).choose
  have hL_succ (k : ℕ) := (step k (L k)).choose_spec
  choose idx hidx using fun (k : ℕ) (x : X) ↦ mem_iUnion.mp ((L k).iUnion_W.symm ▸ mem_univ x)
  have hidx_eq (k : ℕ) (x : X) (j : ℕ) (hxj : x ∈ (L k).W j) : j = idx k x := by
    by_contra hne; exact Disjoint.ne_of_mem ((L k).pairwise_disjoint_W hne) hxj (hidx k x) rfl
  have hO_cl (k : ℕ) (x : X) : closure ((L (k + 1)).O (idx (k + 1) x)) ⊆ (L k).O (idx k x) := by
    rw [← hidx_eq k x _ ((hL_succ k).1 (idx (k + 1) x) (hidx (k + 1) x))]
    exact ((hL_succ k).2.2 (idx (k + 1) x) ⟨x, hidx (k + 1) x⟩).2
  have hO_sub (k j : ℕ) (x : X) (hkj : k ≤ j) : (L j).O (idx j x) ⊆ (L k).O (idx k x) := by
    induction hkj with
    | refl => exact Subset.rfl
    | step _ ih => exact (subset_closure.trans (hO_cl _ x)).trans ih
  choose ck hck using fun (k : ℕ) (x : X) ↦
    ((hL_succ k).2.2 (idx (k + 1) x) ⟨x, hidx (k + 1) x⟩).1
  choose zk hzk using fun (k : ℕ) (x : X) ↦
    let ⟨z, hz, _⟩ := (L k).subset_image_O (idx k x) (hidx k x); (⟨z, hz⟩ : ((L k).O _).Nonempty)
  have hcauchy (x : X) : CauchySeq (fun k ↦ zk k x) := Metric.cauchySeq_iff'.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hε))).exists
    refine ⟨N + 1, fun j hj ↦ ?_⟩
    have hdj := Metric.mem_ball.mp (hck N x (hO_sub (N + 1) j x hj (hzk j x)))
    have hdN := Metric.mem_ball.mp (hck N x (hzk (N + 1) x))
    have h_lt : 1 / ((N : ℝ) + 1) < ε / 2 := hN
    linarith [dist_triangle_right (zk j x) (zk (N + 1) x) (ck N x)]
  choose s hs using fun x : X ↦ cauchySeq_tendsto_of_complete (hcauchy x)
  have hs_mem (k : ℕ) (x : X) : s x ∈ (L k).O (idx k x) := hO_cl k x (mem_closure_of_tendsto (hs x)
    (eventually_atTop.mpr ⟨k + 1, fun j hj ↦ hO_sub (k + 1) j x hj (hzk j x)⟩))
  refine ⟨s, continuous_iff_continuousAt.mpr fun x ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_,
    fun x ↦ hC_basis.eq_iff_forall_mem_iff.mpr ?_⟩
  · obtain ⟨k, hk⟩ :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hε))).exists
    refine eventually_of_mem
      (((L (k + 1)).isClopen_W (idx (k + 1) x)).isOpen.mem_nhds (hidx (k + 1) x)) fun y hy ↦ ?_
    have h_eq : idx (k + 1) y = idx (k + 1) x := (hidx_eq (k + 1) y (idx (k + 1) x) hy).symm
    have hdy := Metric.mem_ball.mp (hck k x (h_eq ▸ hs_mem (k + 1) y))
    have hdx := Metric.mem_ball.mp (hck k x (hs_mem (k + 1) x))
    have hk_lt : 1 / ((k : ℝ) + 1) < ε / 2 := hk
    linarith [dist_triangle_right (s y) (s x) (ck k x)]
  · rintro _ ⟨k, rfl⟩
    have hps := (L (k + 1)).subset_preimage_W (idx (k + 1) x) (hs_mem (k + 1) x)
    rcases (hL_succ k).2.1 (idx (k + 1) x) with hsub | hsub <;>
      [exact iff_of_true (hsub hps) (hsub (hidx (k + 1) x));
        exact iff_of_false (hsub hps) (hsub (hidx (k + 1) x))]

/-- **Continuous section theorem**: every continuous open surjection `p : E → X` from a
quasi-Polish space `E` onto a second-countable $T_0$ space `X` with a clopen basis admits a
continuous section `s : X → E`. -/
theorem exists_continuous_section_of_isOpenMap_surjective {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [IsQuasiPolishSpace E] [T0Space X] [SecondCountableTopology X] (hB_clopen
    : IsTopologicalBasis {U : Set X | IsClopen U}) {p : E → X} (hp_cont : Continuous p) (hp_open :
    IsOpenMap p) (hp_surj : Surjective p) : ∃ s : X → E, Continuous s ∧ RightInverse s p := by
  obtain ⟨Z, _, _, _, _, q, hq_cont, hq_open, hq_surj⟩ :=
    IsQuasiPolishSpace.exists_zeroDimensional_polishSpace_open_surjective E
  obtain ⟨s₀, hs₀_cont, hs₀_right⟩ :=
    PolishSpace.exists_continuous_section_of_isOpenMap_surjective hB_clopen
      (hp_cont.comp hq_cont) (hp_open.comp hq_open) (hp_surj.comp hq_surj)
  exact ⟨q ∘ s₀, hq_cont.comp hs₀_cont, fun x ↦ hs₀_right x⟩

/-! ### Non-vacuity and separation witnesses -/

/-- Strict separation witness on `[Nontrivial]` `Prop` (`sierpinskiSpace`): `Prop` is quasi-Polish
(`IsQuasiPolishSpace Prop`), yet fails `RegularSpace Prop` and `PolishSpace Prop`. -/
theorem isQuasiPolishSpace_and_not_polishSpace_prop : IsQuasiPolishSpace Prop ∧ ¬ RegularSpace Prop
    ∧ ¬ PolishSpace Prop := by
  have hnot_reg : ¬ RegularSpace Prop := fun hreg ↦ by
    have _ : RegularSpace Prop := hreg; have _ : T1Space Prop := inferInstance
    have hcl : IsClosed ({True} : Set Prop) := isClosed_singleton
    have ht : True ∈ ({True} : Set Prop)ᶜ :=
      (IsUpperSet.isOpen_iff_isUpperSet.mp hcl.isOpen_compl) False.elim (by simp)
    simp at ht
  exact ⟨inferInstance, hnot_reg, fun hpol ↦ hnot_reg
    ((isQuasiPolishSpace_and_regularSpace_iff_polishSpace Prop).mpr hpol).2⟩

/-- Non-vacuity witness on Baire space `ℕ → ℕ`: `Prod.fst : ((ℕ → ℕ) × Prop) → (ℕ → ℕ)` from the
non-Polish quasi-Polish space `(ℕ → ℕ) × Prop` admits a continuous section. -/
theorem exists_continuous_section_fst_baire : ∃ s : (ℕ → ℕ) → (ℕ → ℕ) × Prop, Continuous s ∧
    RightInverse s (Prod.fst : (ℕ → ℕ) × Prop → (ℕ → ℕ)) :=
  exists_continuous_section_of_isOpenMap_surjective
    (isTopologicalBasis_isClopen_pi fun _ ↦ isTopologicalBasis_isClopen_of_discreteTopology ℕ)
    continuous_fst isOpenMap_fst Prod.fst_surjective

end Descriptive
