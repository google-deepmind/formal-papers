module

public import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe

/-!
# Structural Transfer Lemmas and Extended Corollaries of the Gleason–Yamabe Theorem

This module builds two cleanly separated layers on top of
`PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe`:

1. **Under standard Lean axioms, structural and transfer lemmas**: Van Dantzig discreteness for
   totally disconnected
   locally compact Hausdorff groups without small subgroups, product stability of
   `TopologicalGroup.HasNoSmallSubgroups`, transport of `Subgroup.IsLieQuotientKernel` and
   `TopologicalGroup.AdmitsLieApproximation` along topological group isomorphisms, and extension of
   finite-dimensional smooth real Lie group structures from open subgroups to ambient commutative
   topological groups via coset-translated smooth atlases.
2. **Extended `@[megatheorem_corollary]` corollaries of Gleason–Yamabe**: compact and connected
   projective Lie approximations, explicit topological projective-limit isomorphisms
   $G \simeq_{t*} \varprojlim_{j \in J} G / N_j$, Hilbert's fifth problem for compact, connected,
   and arbitrary locally compact Hausdorff abelian groups (without almost-connectedness), Yamabe's
   compact, connected, and general local approximation theorems, Montgomery–Zippin open Lie subgroup
   covers containing arbitrary compact subgroups, and openness, Lie structure, local connectedness,
   and component-quotient discreteness for arbitrary locally compact Hausdorff groups without small
   subgroups.

## Main declarations

- `TopologicalGroup.discreteTopology_of_hasNoSmallSubgroups_of_totallyDisconnectedSpace`,
  `TopologicalGroup.HasNoSmallSubgroups.prod`,
  `Subgroup.IsLieQuotientKernel.of_continuousMulEquiv`,
  `TopologicalGroup.AdmitsLieApproximation.of_continuousMulEquiv`,
  `TopologicalGroup.admitsLieApproximation_congr`,
  `TopologicalGroup.HasSmoothRealLieStructure.of_openSubgroup_commGroup`,
  `TopologicalGroup.IsFiniteDimRealLieGroup.of_openSubgroup_commGroup`: proved in Lean with standard
  axioms, structural, isomorphism-invariance, and abelian open-subgroup Lie extension theorems.
- `TopologicalGroup.admitsLieApproximation_of_compactSpace`,
  `TopologicalGroup.admitsLieApproximation_of_connectedSpace`,
  `TopologicalGroup.exists_continuousMulEquiv_projectiveLimit_of_isAlmostConnected`,
  `TopologicalGroup.exists_continuousMulEquiv_projectiveLimit_of_compactSpace`,
  `TopologicalGroup.exists_continuousMulEquiv_projectiveLimit_of_connectedSpace`,
  `TopologicalGroup.isFiniteDimRealLieGroup_iff_hasNoSmallSubgroups_of_compactSpace`,
  `TopologicalGroup.isFiniteDimRealLieGroup_iff_hasNoSmallSubgroups_of_connectedSpace`,
  `TopologicalGroup.isFiniteDimRealLieGroup_iff_hasNoSmallSubgroups_of_commGroup`,
  `TopologicalGroup.exists_isLieQuotientKernel_subset_nhds_of_compactSpace`,
  `TopologicalGroup.exists_isLieQuotientKernel_subset_nhds_of_connectedSpace`,
  `TopologicalGroup.exists_openSubgroup_forall_nhds_isLieQuotientKernel`,
  `TopologicalGroup.exists_open_isFiniteDimRealLieGroup_superset_compact_of_hasNoSmallSubgroups`,
  `TopologicalGroup.isOpen_connectedComponentOfOne_of_hasNoSmallSubgroups`,
  `TopologicalGroup.isFiniteDimRealLieGroup_connectedComponentOfOne_of_hasNoSmallSubgroups`,
  `TopologicalGroup.locallyConnectedSpace_of_hasNoSmallSubgroups`,
  `TopologicalGroup.discreteTopology_quotient_connectedComponentOfOne_of_hasNoSmallSubgroups`:
  extended Gleason–Yamabe, Hilbert's fifth problem, Yamabe local approximation, and
  Montgomery–Zippin corollaries.
-/

@[expose] public section

open Filter Set TopologicalSpace
open scoped ContDiff Manifold Pointwise Topology

section StandardAxiomsTransferAndExtension

namespace TopologicalGroup

/-- Every locally compact Hausdorff totally disconnected topological group with no small subgroups
carries the discrete topology (by Van Dantzig's theorem). -/
theorem discreteTopology_of_hasNoSmallSubgroups_of_totallyDisconnectedSpace {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] (hNSS : HasNoSmallSubgroups G) :
    DiscreteTopology G := by
  obtain ⟨U, hU, htriv⟩ := (hasNoSmallSubgroups_iff G).mp hNSS
  obtain ⟨K, _, hKU⟩ := exists_compact_openSubgroup_subset_of_totallyDisconnectedSpace hU
  have hKbot : K.toSubgroup = ⊥ := htriv K.toSubgroup hKU
  have h1open : IsOpen ({(1 : G)} : Set G) := by
    have heq : (K : Set G) = {1} := by
      ext x
      change x ∈ K.toSubgroup ↔ x = 1
      rw [hKbot, Subgroup.mem_bot]
    exact heq ▸ K.isOpen
  rw [discreteTopology_iff_isOpen_singleton]
  intro g
  have hg : ({g} : Set G) = (Homeomorph.mulLeft g) '' ({(1 : G)} : Set G) := by simp
  rw [hg]
  exact (Homeomorph.mulLeft g).isOpenMap _ h1open

/-- The product of two groups with no small subgroups has no small subgroups. -/
theorem HasNoSmallSubgroups.prod {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H]
    (hG : HasNoSmallSubgroups G) (hH : HasNoSmallSubgroups H) :
    HasNoSmallSubgroups (G × H) := by
  obtain ⟨U, hU, hU_triv⟩ := (hasNoSmallSubgroups_iff G).mp hG
  obtain ⟨V, hV, hV_triv⟩ := (hasNoSmallSubgroups_iff H).mp hH
  refine ⟨U ×ˢ V, prod_mem_nhds hU hV, fun K hK ↦ eq_bot_iff.mpr fun x hx ↦ ?_⟩
  have hfst : K.map (MonoidHom.fst G H) = ⊥ :=
    hU_triv _ (by rintro _ ⟨y, hy, rfl⟩; exact (hK hy).1)
  have hsnd : K.map (MonoidHom.snd G H) = ⊥ :=
    hV_triv _ (by rintro _ ⟨y, hy, rfl⟩; exact (hK hy).2)
  have hx1 : x.1 = 1 :=
    Subgroup.mem_bot.mp (hfst ▸ Subgroup.mem_map_of_mem (MonoidHom.fst G H) hx)
  have hx2 : x.2 = 1 :=
    Subgroup.mem_bot.mp (hsnd ▸ Subgroup.mem_map_of_mem (MonoidHom.snd G H) hx)
  exact Prod.ext hx1 hx2

end TopologicalGroup

namespace Subgroup

/-- Transporting `Subgroup.IsLieQuotientKernel` backwards along a continuous multiplicative
equivalence `e : H ≃ₜ* G`. -/
theorem IsLieQuotientKernel.of_continuousMulEquiv {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] {N : Subgroup G} (hN : N.IsLieQuotientKernel)
    (e : H ≃ₜ* G) :
    (N.comap e.toMulEquiv.toMonoidHom).IsLieQuotientKernel := by
  let N' : Subgroup H := N.comap e.toMulEquiv.toMonoidHom
  have hN_comp : CompactSpace N := hN.compactSpace
  let hSub : N' ≃ₜ N :=
    { toFun := fun x ↦ ⟨e x.val, x.property⟩
      invFun := fun y ↦ ⟨e.symm y.val, by
        change e (e.symm y.val) ∈ N
        rw [e.apply_symm_apply]
        exact y.property⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val)
      continuous_toFun := Continuous.subtype_mk (e.continuous.comp continuous_subtypeVal) _
      continuous_invFun := Continuous.subtype_mk (e.symm.continuous.comp continuous_subtypeVal)
        (fun y ↦ by
          change e (e.symm y.val) ∈ N
          rw [e.apply_symm_apply]
          exact y.property) }
  have hN'_comp : CompactSpace N' := hSub.symm.compactSpace
  let _ : N.Normal := hN.normal
  have hN'_norm : N'.Normal := Subgroup.Normal.comap hN.normal e.toMulEquiv.toMonoidHom
  have hmap : N'.map e.toMulEquiv.toMonoidHom = N := by
    ext g
    simp only [N', Subgroup.mem_map, Subgroup.mem_comap]
    refine ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hg ↦ ⟨e.symm g, ?_, ?_⟩⟩
    · change e (e.symm g) ∈ N
      rw [e.apply_symm_apply]
      exact hg
    · change e (e.symm g) = g
      exact e.apply_symm_apply g
  let qMul := QuotientGroup.congr N' N e.toMulEquiv hmap
  let qEquiv : (H ⧸ N') ≃ₜ* (G ⧸ N) :=
    { toEquiv := qMul.toEquiv
      map_mul' := qMul.map_mul
      continuous_toFun :=
        (QuotientGroup.isQuotientMap_mk N').continuous_iff.mpr
          (QuotientGroup.continuous_mk.comp e.continuous)
      continuous_invFun :=
        (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr
          (QuotientGroup.continuous_mk.comp e.symm.continuous) }
  exact ⟨hN'_comp, hN'_norm, hN.isFiniteDimRealLieGroup.of_continuousMulEquiv qEquiv⟩

end Subgroup

namespace TopologicalGroup

universe u v

/-- Transporting `TopologicalGroup.AdmitsLieApproximation` backwards along a continuous
multiplicative equivalence `e : H ≃ₜ* G` (across arbitrary universe levels). -/
theorem AdmitsLieApproximation.of_continuousMulEquiv {G : Type u} {H : Type v} [Group G]
    [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (hG : AdmitsLieApproximation G) (e : H ≃ₜ* G) :
    AdmitsLieApproximation H := by
  obtain ⟨J, _, _, _, N, hN⟩ := hG
  let N' : J → Subgroup H := fun j ↦ (N j).comap e.toMulEquiv.toMonoidHom
  let S : Set (Subgroup H) := Set.range N'
  let instDir : IsDirected Sᵒᵈ (· ≤ ·) :=
    ⟨fun a b ↦ by
      obtain ⟨i, hi⟩ := (OrderDual.ofDual a).property
      obtain ⟨j, hj⟩ := (OrderDual.ofDual b).property
      obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
      refine ⟨OrderDual.toDual ⟨N' k, k, rfl⟩, ?_, ?_⟩
      · change N' k ≤ (OrderDual.ofDual a).val
        rw [← hi]
        exact Subgroup.comap_mono (hN.antitone hik)
      · change N' k ≤ (OrderDual.ofDual b).val
        rw [← hj]
        exact Subgroup.comap_mono (hN.antitone hjk)⟩
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hSne : Nonempty Sᵒᵈ := ⟨OrderDual.toDual ⟨N' j₀, j₀, rfl⟩⟩
  refine ⟨Sᵒᵈ, inferInstance, instDir, hSne, fun s ↦ (OrderDual.ofDual s).val,
    ?_, fun _ _ hab ↦ hab, ?_, ?_⟩
  · intro s
    dsimp only
    obtain ⟨j, hj⟩ := (OrderDual.ofDual s).property
    rw [← hj]
    exact (hN.isLieQuotientKernel j).of_continuousMulEquiv e
  · rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    have hmem : e x ∈ ⨅ j : J, N j :=
      Subgroup.mem_iInf.mpr fun j ↦
        (Subgroup.mem_iInf.mp hx) (OrderDual.toDual ⟨N' j, j, rfl⟩)
    rw [hN.iInf_eq_bot, Subgroup.mem_bot] at hmem
    exact e.injective (hmem.trans (map_one e).symm)
  · intro U hU
    have hU' : e.symm ⁻¹' U ∈ 𝓝 (1 : G) :=
      e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa [map_one] using hU)
    obtain ⟨j, hj⟩ := hN.exists_subset_nhds hU'
    refine ⟨OrderDual.toDual ⟨N' j, j, rfl⟩, fun x hx ↦ ?_⟩
    have hex : e.symm (e x) ∈ U := hj hx
    simpa using hex

/-- Invariance of `TopologicalGroup.AdmitsLieApproximation` under continuous multiplicative
equivalences. -/
theorem admitsLieApproximation_congr {G : Type u} {H : Type v} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (e : H ≃ₜ* G) :
    AdmitsLieApproximation H ↔ AdmitsLieApproximation G :=
  ⟨fun h ↦ h.of_continuousMulEquiv e.symm, fun h ↦ h.of_continuousMulEquiv e⟩

section AbelianOpenSubgroupLieExtension

private noncomputable def cosetRep {G : Type*} [Group G] [TopologicalSpace G]
    (U : OpenSubgroup G) (x : G) : G :=
  Quotient.out (QuotientGroup.mk (s := U.toSubgroup) x)

private lemma cosetRep_mk {G : Type*} [Group G] [TopologicalSpace G]
    (U : OpenSubgroup G) (x : G) :
    QuotientGroup.mk (s := U.toSubgroup) (cosetRep U x) = QuotientGroup.mk x :=
  Quotient.out_eq _

private lemma cosetRep_inv_mul_mem {G : Type*} [Group G] [TopologicalSpace G]
    (U : OpenSubgroup G) (x : G) :
    (cosetRep U x)⁻¹ * x ∈ U :=
  QuotientGroup.eq.mp (cosetRep_mk U x)

private lemma cosetRep_out_mul {G : Type*} [Group G] [TopologicalSpace G]
    (U : OpenSubgroup G) (q : G ⧸ U.toSubgroup) (u : U) :
    cosetRep U (Quotient.out q * u.val) = Quotient.out q := by
  have hmk : QuotientGroup.mk (s := U.toSubgroup) (Quotient.out q * u.val) = q := by
    have h1 : (Quotient.out q)⁻¹ * (Quotient.out q * u.val) ∈ U := by simp [u.property]
    exact (QuotientGroup.eq.mpr h1).symm.trans (Quotient.out_eq q)
  simp [cosetRep, hmk]

private noncomputable def cosetToOpenSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (U : OpenSubgroup G) (a : G) : OpenPartialHomeomorph G U := by
  classical
  exact
    { toFun := fun g ↦ if h : a⁻¹ * g ∈ U then ⟨a⁻¹ * g, h⟩ else 1
      invFun := fun u ↦ a * u.val
      source := a • (U : Set G)
      target := Set.univ
      map_source' := fun _ _ ↦ Set.mem_univ _
      map_target' := fun u _ ↦ ⟨u.val, u.property, rfl⟩
      left_inv' := fun g hg ↦ by
        have hmem : a⁻¹ * g ∈ U := (mem_leftCoset_iff a).mp hg
        simp [hmem]
      right_inv' := fun u _ ↦ by
        simp [u.property]
      open_source := (Homeomorph.mulLeft a).isOpenMap _ U.isOpen
      open_target := isOpen_univ
      continuousOn_toFun := by
        rw [continuousOn_iff_continuous_domRestrict, continuous_induced_rng]
        have heq : (Subtype.val ∘ (a • (U : Set G)).domRestrict
            (fun g : G ↦ if h : a⁻¹ * g ∈ U then (⟨a⁻¹ * g, h⟩ : U) else 1)) =
            fun x : ↥(a • (U : Set G)) ↦ a⁻¹ * x.val := by
          ext ⟨g, hg⟩
          have hmem : a⁻¹ * g ∈ U := (mem_leftCoset_iff a).mp hg
          change Subtype.val (if h : a⁻¹ * g ∈ U then (⟨a⁻¹ * g, h⟩ : U) else 1) = a⁻¹ * g
          rw [dite_eq_left hmem]
        rw [heq]
        exact (continuous_const_mul a⁻¹).comp continuous_subtypeVal
      continuousOn_invFun := ((continuous_const_mul a).comp continuous_subtypeVal).continuousOn }

private lemma cosetToOpenSubgroup_apply_mul {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (U : OpenSubgroup G) (a : G) (u : U) :
    cosetToOpenSubgroup U a (a * u.val) = u :=
  (cosetToOpenSubgroup U a).right_inv (Set.mem_univ u)

private lemma cosetToOpenSubgroup_apply_of_mem {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (U : OpenSubgroup G) {a g : G} (hg : a⁻¹ * g ∈ U) :
    cosetToOpenSubgroup U a g = ⟨a⁻¹ * g, hg⟩ := by
  simpa [mul_inv_cancel_left] using cosetToOpenSubgroup_apply_mul U a ⟨a⁻¹ * g, hg⟩

private lemma cosetToOpenSubgroup_symm_apply {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (U : OpenSubgroup G) (a : G) (u : U) :
    (cosetToOpenSubgroup U a).symm u = a * u.val :=
  rfl

@[instance_reducible]
private noncomputable def cosetChartedSpace {H G : Type*} [TopologicalSpace H] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (U : OpenSubgroup G)
    (csU : ChartedSpace H U) : ChartedSpace H G where
  atlas := {φ | ∃ q : G ⧸ U.toSubgroup, ∃ e ∈ csU.atlas,
    φ = (cosetToOpenSubgroup U (Quotient.out q)).trans e}
  chartAt x :=
    (cosetToOpenSubgroup U (cosetRep U x)).trans
      (csU.chartAt ⟨(cosetRep U x)⁻¹ * x, cosetRep_inv_mul_mem U x⟩)
  mem_chart_source x := by
    refine ⟨(mem_leftCoset_iff (cosetRep U x)).mpr (cosetRep_inv_mul_mem U x), ?_⟩
    change cosetToOpenSubgroup U (cosetRep U x) x ∈
      (csU.chartAt ⟨(cosetRep U x)⁻¹ * x, cosetRep_inv_mul_mem U x⟩).source
    rw [cosetToOpenSubgroup_apply_of_mem U (cosetRep_inv_mul_mem U x)]
    exact csU.mem_chart_source _
  chart_mem_atlas x :=
    ⟨QuotientGroup.mk x, csU.chartAt _, csU.chart_mem_atlas _, rfl⟩

private lemma isManifold_cosetChartedSpace {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {U : OpenSubgroup G} [csU : ChartedSpace (EuclideanSpace ℝ (Fin d)) U]
    (hU : HasSmoothRealLieStructure d U csU) :
    (let _ := cosetChartedSpace U csU; IsManifold (𝓡 d) ∞ G) := by
  have _ : LieGroup (𝓡 d) ∞ U := hU
  let _ := cosetChartedSpace U csU
  refine isManifold_of_contDiffOn (𝓡 d) ∞ G fun φ₁ φ₂ hφ₁ hφ₂ ↦ ?_
  rcases hφ₁ with ⟨q₁, e₁, he₁, rfl⟩
  rcases hφ₂ with ⟨q₂, e₂, he₂, rfl⟩
  by_cases hq : q₁ = q₂
  · subst hq
    let a : G := Quotient.out q₁
    have hcomp := (HasGroupoid.compatible (G := contDiffGroupoid ∞ (𝓡 d)) he₁ he₂).1
    have hsub : (((cosetToOpenSubgroup U a).trans e₁).symm.trans
        ((cosetToOpenSubgroup U a).trans e₂)).source ⊆ (e₁.symm.trans e₂).source := by
      rintro y ⟨hy1, hy2⟩
      exact ⟨hy1.1, by simpa [cosetToOpenSubgroup_symm_apply, cosetToOpenSubgroup_apply_mul]
        using hy2.2⟩
    refine (hcomp.mono (Set.inter_subset_inter_left _ (Set.preimage_mono hsub))).congr fun y _ ↦ ?_
    change e₂ (cosetToOpenSubgroup U a (a * (e₁.symm y).val)) = e₂ (e₁.symm y)
    rw [cosetToOpenSubgroup_apply_mul]
  · have hemp : (((cosetToOpenSubgroup U (Quotient.out q₁)).trans e₁).symm.trans
        ((cosetToOpenSubgroup U (Quotient.out q₂)).trans e₂)).source = ∅ := by
      ext y
      simp only [mem_empty_iff_false, iff_false]
      rintro ⟨_, hy2⟩
      have hmem : (Quotient.out q₂)⁻¹ * (Quotient.out q₁ * (e₁.symm y).val) ∈ U :=
        (mem_leftCoset_iff (Quotient.out q₂)).mp hy2.1
      have hmem' : (Quotient.out q₂)⁻¹ * Quotient.out q₁ ∈ U := by
        have hmul := U.mul_mem hmem (U.inv_mem (e₁.symm y).property)
        simpa [mul_assoc] using hmul
      have hmk : QuotientGroup.mk (s := U.toSubgroup) (Quotient.out q₂) =
          QuotientGroup.mk (Quotient.out q₁) := QuotientGroup.eq.mpr hmem'
      have hq₂ : QuotientGroup.mk (s := U.toSubgroup) (Quotient.out q₂) = q₂ := Quotient.out_eq q₂
      have hq₁ : QuotientGroup.mk (s := U.toSubgroup) (Quotient.out q₁) = q₁ := Quotient.out_eq q₁
      exact hq (hq₁.symm.trans (hmk.symm.trans hq₂))
    rw [hemp, Set.preimage_empty, Set.empty_inter]
    exact contDiffOn_empty

private lemma contMDiff_cosetMulLeft {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {U : OpenSubgroup G} [csU : ChartedSpace (EuclideanSpace ℝ (Fin d)) U]
    (q : G ⧸ U.toSubgroup) :
    (let _ := cosetChartedSpace U csU
     ContMDiff (𝓡 d) (𝓡 d) ∞ (fun u : U ↦ Quotient.out q * u.val)) := by
  let _ := cosetChartedSpace U csU
  let a : G := Quotient.out q
  change ContMDiff (𝓡 d) (𝓡 d) ∞ (fun u : U ↦ a * u.val)
  intro u₀
  rw [contMDiffAt_iff]
  refine ⟨((continuous_const_mul a).comp continuous_subtypeVal).continuousAt, ?_⟩
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ]
  have hr : cosetRep U (a * u₀.val) = a := cosetRep_out_mul U q u₀
  have hu₀ : (⟨(cosetRep U (a * u₀.val))⁻¹ * (a * u₀.val),
      cosetRep_inv_mul_mem U (a * u₀.val)⟩ : U) = u₀ := Subtype.ext (by simp [hr])
  refine contDiffAt_id.congr_of_eventuallyEq ?_
  filter_upwards [(csU.chartAt u₀).open_target.mem_nhds
    ((csU.chartAt u₀).map_source (csU.mem_chart_source u₀))] with y hy
  change ((cosetToOpenSubgroup U (cosetRep U (a * u₀.val))).trans
    (csU.chartAt ⟨(cosetRep U (a * u₀.val))⁻¹ * (a * u₀.val),
      cosetRep_inv_mul_mem U (a * u₀.val)⟩)) (a * ((csU.chartAt u₀).symm y).val) = y
  rw [hu₀, hr]
  change (csU.chartAt u₀) (cosetToOpenSubgroup U a (a * ((csU.chartAt u₀).symm y).val)) = y
  rw [cosetToOpenSubgroup_apply_mul, (csU.chartAt u₀).right_inv hy]

private lemma contMDiffAt_cosetToOpenSubgroup {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {U : OpenSubgroup G} [csU : ChartedSpace (EuclideanSpace ℝ (Fin d)) U]
    (x₀ : G) :
    (let _ := cosetChartedSpace U csU
     ContMDiffAt (𝓡 d) (𝓡 d) ∞ (cosetToOpenSubgroup U (cosetRep U x₀)) x₀) := by
  let _ := cosetChartedSpace U csU
  let a : G := cosetRep U x₀
  let u₀ : U := ⟨a⁻¹ * x₀, cosetRep_inv_mul_mem U x₀⟩
  have hx₀_src : x₀ ∈ (cosetToOpenSubgroup U a).source :=
    (mem_leftCoset_iff a).mpr (cosetRep_inv_mul_mem U x₀)
  change ContMDiffAt (𝓡 d) (𝓡 d) ∞ (cosetToOpenSubgroup U a) x₀
  rw [contMDiffAt_iff]
  refine ⟨(cosetToOpenSubgroup U a).continuousAt hx₀_src, ?_⟩
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ]
  have hval : cosetToOpenSubgroup U a x₀ = u₀ :=
    cosetToOpenSubgroup_apply_of_mem U (cosetRep_inv_mul_mem U x₀)
  have hchart_val : chartAt (EuclideanSpace ℝ (Fin d)) (cosetToOpenSubgroup U a x₀) =
      csU.chartAt u₀ := by rw [hval]
  refine contDiffAt_id.congr_of_eventuallyEq ?_
  have hy₀ : extChartAt (𝓡 d) x₀ x₀ ∈ (csU.chartAt u₀).target := by
    change (csU.chartAt u₀) (cosetToOpenSubgroup U a x₀) ∈ (csU.chartAt u₀).target
    rw [hval]
    exact (csU.chartAt u₀).map_source (csU.mem_chart_source u₀)
  filter_upwards [(csU.chartAt u₀).open_target.mem_nhds hy₀] with y hy
  change (chartAt (EuclideanSpace ℝ (Fin d)) (cosetToOpenSubgroup U a x₀))
    (cosetToOpenSubgroup U a (a * ((csU.chartAt u₀).symm y).val)) = y
  rw [hchart_val, cosetToOpenSubgroup_apply_mul, (csU.chartAt u₀).right_inv hy]

/-- In any commutative topological group $G$, if an open subgroup $U \le G$ carries a
$d$-dimensional smooth real Lie group structure, then $G$ itself carries a $d$-dimensional smooth
real Lie group structure (obtained by translating the smooth atlas of $U$ along cosets). -/
theorem HasSmoothRealLieStructure.of_openSubgroup_commGroup {d : ℕ} {G : Type*} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] {U : OpenSubgroup G}
    {csU : ChartedSpace (EuclideanSpace ℝ (Fin d)) U}
    (hU : HasSmoothRealLieStructure d U csU) :
    ∃ csG : ChartedSpace (EuclideanSpace ℝ (Fin d)) G, HasSmoothRealLieStructure d G csG := by
  let _ := csU
  have _ : LieGroup (𝓡 d) ∞ U := hU
  let csG : ChartedSpace (EuclideanSpace ℝ (Fin d)) G := cosetChartedSpace U csU
  let _ := csG
  have hman : IsManifold (𝓡 d) ∞ G := isManifold_cosetChartedSpace hU
  have hmul : ContMDiff ((𝓡 d).prod (𝓡 d)) (𝓡 d) ∞ (fun p : G × G ↦ p.1 * p.2) := by
    rintro ⟨x₀, y₀⟩
    let a : G := cosetRep U x₀
    let b : G := cosetRep U y₀
    let c : G := cosetRep U (x₀ * y₀)
    have hcab : c⁻¹ * (a * b) ∈ U := by
      have h1 : QuotientGroup.mk (s := U.toSubgroup) (a * b) = QuotientGroup.mk (x₀ * y₀) := by
        change QuotientGroup.mk (s := U.toSubgroup) a * QuotientGroup.mk (s := U.toSubgroup) b =
          QuotientGroup.mk (s := U.toSubgroup) x₀ * QuotientGroup.mk (s := U.toSubgroup) y₀
        rw [cosetRep_mk, cosetRep_mk]
      exact QuotientGroup.eq.mp ((cosetRep_mk U (x₀ * y₀)).trans h1.symm)
    let w : U := ⟨c⁻¹ * (a * b), hcab⟩
    have hloc : ContMDiffAt ((𝓡 d).prod (𝓡 d)) (𝓡 d) ∞
        (fun p : G × G ↦ c * (w * (cosetToOpenSubgroup U a p.1 *
          cosetToOpenSubgroup U b p.2)).val) (x₀, y₀) := by
      have h1 : ContMDiffAt ((𝓡 d).prod (𝓡 d)) (𝓡 d) ∞
          (fun p : G × G ↦ cosetToOpenSubgroup U a p.1) (x₀, y₀) :=
        (contMDiffAt_cosetToOpenSubgroup (csU := csU) x₀).comp (x₀, y₀) contMDiffAt_fst
      have h2 : ContMDiffAt ((𝓡 d).prod (𝓡 d)) (𝓡 d) ∞
          (fun p : G × G ↦ cosetToOpenSubgroup U b p.2) (x₀, y₀) :=
        (contMDiffAt_cosetToOpenSubgroup (csU := csU) y₀).comp (x₀, y₀) contMDiffAt_snd
      have hprod : ContMDiffAt ((𝓡 d).prod (𝓡 d)) (𝓡 d) ∞
          (fun p : G × G ↦ cosetToOpenSubgroup U a p.1 * cosetToOpenSubgroup U b p.2) (x₀, y₀) :=
        ((contMDiff_mul (𝓡 d) ∞) _).comp (x₀, y₀) (h1.prodMk h2)
      have hwmul : ContMDiffAt ((𝓡 d).prod (𝓡 d)) (𝓡 d) ∞
          (fun p : G × G ↦ w * (cosetToOpenSubgroup U a p.1 *
            cosetToOpenSubgroup U b p.2)) (x₀, y₀) :=
        ((contMDiff_mul (𝓡 d) ∞) _).comp (x₀, y₀) (contMDiffAt_const.prodMk hprod)
      exact ((contMDiff_cosetMulLeft (csU := csU)
        (QuotientGroup.mk (s := U.toSubgroup) (x₀ * y₀))) _).comp (x₀, y₀) hwmul
    refine hloc.congr_of_eventuallyEq ?_
    have hnhds : (a • (U : Set G)) ×ˢ (b • (U : Set G)) ∈ 𝓝 (x₀, y₀) :=
      prod_mem_nhds
        (((Homeomorph.mulLeft a).isOpenMap _ U.isOpen).mem_nhds
          ((mem_leftCoset_iff a).mpr (cosetRep_inv_mul_mem U x₀)))
        (((Homeomorph.mulLeft b).isOpenMap _ U.isOpen).mem_nhds
          ((mem_leftCoset_iff b).mpr (cosetRep_inv_mul_mem U y₀)))
    filter_upwards [hnhds] with ⟨x, y⟩ ⟨hx, hy⟩
    have hxu : a⁻¹ * x ∈ U := (mem_leftCoset_iff a).mp hx
    have hyv : b⁻¹ * y ∈ U := (mem_leftCoset_iff b).mp hy
    rw [cosetToOpenSubgroup_apply_of_mem U hxu, cosetToOpenSubgroup_apply_of_mem U hyv]
    change x * y = c * (c⁻¹ * (a * b) * ((a⁻¹ * x) * (b⁻¹ * y)))
    calc
      x * y = (a * (a⁻¹ * x)) * (b * (b⁻¹ * y)) := by simp
      _ = (a * b) * ((a⁻¹ * x) * (b⁻¹ * y)) := by ac_rfl
      _ = c * (c⁻¹ * (a * b) * ((a⁻¹ * x) * (b⁻¹ * y))) := by simp [mul_assoc]
  have hinv : ContMDiff (𝓡 d) (𝓡 d) ∞ (fun x : G ↦ x⁻¹) := by
    intro x₀
    let a : G := cosetRep U x₀
    let c : G := cosetRep U x₀⁻¹
    have hca : c⁻¹ * a⁻¹ ∈ U := by
      have h1 : QuotientGroup.mk (s := U.toSubgroup) a⁻¹ = QuotientGroup.mk x₀⁻¹ := by
        change (QuotientGroup.mk (s := U.toSubgroup) a)⁻¹ =
          (QuotientGroup.mk (s := U.toSubgroup) x₀)⁻¹
        rw [cosetRep_mk]
      exact QuotientGroup.eq.mp ((cosetRep_mk U x₀⁻¹).trans h1.symm)
    let w : U := ⟨c⁻¹ * a⁻¹, hca⟩
    have hloc : ContMDiffAt (𝓡 d) (𝓡 d) ∞
        (fun x : G ↦ c * (w * (cosetToOpenSubgroup U a x)⁻¹).val) x₀ := by
      have h1 : ContMDiffAt (𝓡 d) (𝓡 d) ∞ (fun x : G ↦ (cosetToOpenSubgroup U a x)⁻¹) x₀ :=
        ((contMDiff_inv (𝓡 d) ∞) _).comp x₀ (contMDiffAt_cosetToOpenSubgroup (csU := csU) x₀)
      have h2 : ContMDiffAt (𝓡 d) (𝓡 d) ∞ (fun x : G ↦ w * (cosetToOpenSubgroup U a x)⁻¹) x₀ :=
        ((contMDiff_mul (𝓡 d) ∞) _).comp x₀ (contMDiffAt_const.prodMk h1)
      exact ((contMDiff_cosetMulLeft (csU := csU)
        (QuotientGroup.mk (s := U.toSubgroup) x₀⁻¹)) _).comp x₀ h2
    refine hloc.congr_of_eventuallyEq ?_
    have hnhds : a • (U : Set G) ∈ 𝓝 x₀ :=
      ((Homeomorph.mulLeft a).isOpenMap _ U.isOpen).mem_nhds
        ((mem_leftCoset_iff a).mpr (cosetRep_inv_mul_mem U x₀))
    filter_upwards [hnhds] with x hx
    have hxu : a⁻¹ * x ∈ U := (mem_leftCoset_iff a).mp hx
    rw [cosetToOpenSubgroup_apply_of_mem U hxu]
    change x⁻¹ = c * (c⁻¹ * a⁻¹ * (a⁻¹ * x)⁻¹)
    calc
      x⁻¹ = (a * (a⁻¹ * x))⁻¹ := by simp
      _ = a⁻¹ * (a⁻¹ * x)⁻¹ := by rw [mul_inv_rev, mul_comm]
      _ = c * (c⁻¹ * a⁻¹ * (a⁻¹ * x)⁻¹) := by simp [mul_assoc]
  exact ⟨csG, { hman with contMDiff_mul := hmul, contMDiff_inv := hinv }⟩

/-- In any commutative topological group $G$, if an open subgroup $U \le G$ is a Hausdorff
finite-dimensional smooth real Lie group, then $G$ itself is a Hausdorff finite-dimensional smooth
real Lie group. -/
theorem IsFiniteDimRealLieGroup.of_openSubgroup_commGroup {G : Type*} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] {U : OpenSubgroup G}
    (hU : IsFiniteDimRealLieGroup U) :
    IsFiniteDimRealLieGroup G := by
  obtain ⟨ht2U, d, csU, hlieU⟩ := hU
  have _ : T2Space U := ht2U
  have h1closed : IsClosed ({(1 : G)} : Set G) := by
    have heq : (Subtype.val : U → G) '' ({(1 : U)} : Set U) = {(1 : G)} := by simp
    exact heq ▸ U.isClosed.isClosedMap_subtypeVal _ isClosed_singleton
  have ht2G : T2Space G := IsTopologicalGroup.t2Space_iff_one_closed.mpr h1closed
  obtain ⟨csG, hlieG⟩ := hlieU.of_openSubgroup_commGroup
  exact ⟨ht2G, d, csG, hlieG⟩

end AbelianOpenSubgroupLieExtension

end TopologicalGroup

end StandardAxiomsTransferAndExtension

section GleasonYamabeExtendedCorollaries

namespace TopologicalGroup

universe u

/-- Every compact Hausdorff topological group admits projective Lie approximation. -/
theorem admitsLieApproximation_of_compactSpace (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] :
    AdmitsLieApproximation G :=
  gleason_yamabe_admitsLieApproximation (isAlmostConnected_of_compactSpace G)

/-- Every connected locally compact Hausdorff topological group admits projective Lie
approximation. -/
theorem admitsLieApproximation_of_connectedSpace (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [ConnectedSpace G] :
    AdmitsLieApproximation G :=
  gleason_yamabe_admitsLieApproximation (isAlmostConnected_of_preconnectedSpace G)

/-- **Projective-limit realization for almost-connected groups**: every almost-connected locally
compact Hausdorff topological group $G$ admits a projective Lie approximation tower
$(N_j)_{j \in J}$ together with a topological group isomorphism
$G \simeq_{t*} \varprojlim_{j \in J} G / N_j$. -/
theorem exists_continuousMulEquiv_projectiveLimit_of_isAlmostConnected {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (hAC : IsAlmostConnected G) :
    ∃ (J : Type u) (_ : Preorder J) (_ : IsDirected J (· ≤ ·)) (_ : Nonempty J)
      (N : J → Subgroup G) (_ : ∀ j : J, (N j).Normal) (hN : Subgroup.IsLieApproximationTower N),
      Nonempty (G ≃ₜ* Subgroup.ProjectiveLimit N hN.antitone) := by
  obtain ⟨J, _, _, _, N, hN⟩ := gleason_yamabe_admitsLieApproximation hAC
  let _ : ∀ j : J, (N j).Normal := fun j ↦ (hN.isLieQuotientKernel j).normal
  have _ : ∀ j : J, T2Space (G ⧸ N j) := fun j ↦
    (hN.isLieQuotientKernel j).isFiniteDimRealLieGroup.t2Space
  exact ⟨J, inferInstance, inferInstance, inferInstance, N, inferInstance, hN,
    ⟨Subgroup.continuousMulEquivProjectiveLimit N hN.antitone
      (fun j ↦ (hN.isLieQuotientKernel j).compactSpace) hN.iInf_eq_bot
      (fun _ hU ↦ hN.exists_subset_nhds hU)⟩⟩

/-- **Projective-limit realization for compact groups**: every compact Hausdorff topological group
$G$ is topologically isomorphic to the projective limit $\varprojlim_{j \in J} G / N_j$ of a
projective Lie approximation tower. -/
theorem exists_continuousMulEquiv_projectiveLimit_of_compactSpace (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] :
    ∃ (J : Type u) (_ : Preorder J) (_ : IsDirected J (· ≤ ·)) (_ : Nonempty J)
      (N : J → Subgroup G) (_ : ∀ j : J, (N j).Normal) (hN : Subgroup.IsLieApproximationTower N),
      Nonempty (G ≃ₜ* Subgroup.ProjectiveLimit N hN.antitone) :=
  exists_continuousMulEquiv_projectiveLimit_of_isAlmostConnected
    (isAlmostConnected_of_compactSpace G)

/-- **Projective-limit realization for connected groups**: every connected locally compact
Hausdorff topological group $G$ is topologically isomorphic to the projective limit
$\varprojlim_{j \in J} G / N_j$ of a projective Lie approximation tower. -/
theorem exists_continuousMulEquiv_projectiveLimit_of_connectedSpace (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [ConnectedSpace G] :
    ∃ (J : Type u) (_ : Preorder J) (_ : IsDirected J (· ≤ ·)) (_ : Nonempty J)
      (N : J → Subgroup G) (_ : ∀ j : J, (N j).Normal) (hN : Subgroup.IsLieApproximationTower N),
      Nonempty (G ≃ₜ* Subgroup.ProjectiveLimit N hN.antitone) :=
  exists_continuousMulEquiv_projectiveLimit_of_isAlmostConnected
    (isAlmostConnected_of_preconnectedSpace G)

/-- **Hilbert's fifth problem for compact groups**: a compact Hausdorff topological group $G$ is a
Hausdorff finite-dimensional smooth real Lie group if and only if $G$ has no small subgroups. -/
theorem isFiniteDimRealLieGroup_iff_hasNoSmallSubgroups_of_compactSpace (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] :
    IsFiniteDimRealLieGroup G ↔ HasNoSmallSubgroups G :=
  isFiniteDimRealLieGroup_iff_hasNoSmallSubgroups (isAlmostConnected_of_compactSpace G)

/-- **Hilbert's fifth problem for connected groups**: a connected locally compact Hausdorff
topological group $G$ is a Hausdorff finite-dimensional smooth real Lie group if and only if $G$
has no small subgroups. -/
theorem isFiniteDimRealLieGroup_iff_hasNoSmallSubgroups_of_connectedSpace (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [ConnectedSpace G] :
    IsFiniteDimRealLieGroup G ↔ HasNoSmallSubgroups G :=
  isFiniteDimRealLieGroup_iff_hasNoSmallSubgroups (isAlmostConnected_of_preconnectedSpace G)

/-- **Hilbert's fifth problem for locally compact abelian groups**: any locally compact Hausdorff
abelian topological group $G$ (without assuming almost-connectedness) is a Hausdorff
finite-dimensional smooth real Lie group if and only if $G$ has no small subgroups. -/
theorem isFiniteDimRealLieGroup_iff_hasNoSmallSubgroups_of_commGroup (G : Type u) [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] :
    IsFiniteDimRealLieGroup G ↔ HasNoSmallSubgroups G := by
  refine ⟨fun hG ↦ hG.hasNoSmallSubgroups, fun hNSS ↦ ?_⟩
  obtain ⟨_, _, _, hU_lie⟩ :=
    exists_openSubgroup_isFiniteDimRealLieGroup_of_hasNoSmallSubgroups hNSS
  exact hU_lie.of_openSubgroup_commGroup

/-- **Yamabe's approximation theorem for compact groups**: in every compact Hausdorff topological
group $G$, every identity neighborhood $U \in \mathcal{N}(1)$ contains a compact-kernel Lie
quotient subgroup $N \trianglelefteq G$. -/
theorem exists_isLieQuotientKernel_subset_nhds_of_compactSpace {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ N : Subgroup G, N.IsLieQuotientKernel ∧ (N : Set G) ⊆ U :=
  exists_isLieQuotientKernel_subset_nhds (isAlmostConnected_of_compactSpace G) hU

/-- **Yamabe's approximation theorem for connected groups**: in every connected locally compact
Hausdorff topological group $G$, every identity neighborhood $U \in \mathcal{N}(1)$ contains a
compact-kernel Lie quotient subgroup $N \trianglelefteq G$. -/
theorem exists_isLieQuotientKernel_subset_nhds_of_connectedSpace {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [ConnectedSpace G] {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ N : Subgroup G, N.IsLieQuotientKernel ∧ (N : Set G) ⊆ U :=
  exists_isLieQuotientKernel_subset_nhds (isAlmostConnected_of_preconnectedSpace G) hU

/-- **Yamabe's general local approximation theorem**: every locally compact Hausdorff topological
group $G$ (without assuming almost-connectedness) contains an open almost-connected subgroup
$U \le G$ with $G^\circ \le U$ such that every identity neighborhood $W \in \mathcal{N}(1_U)$
contains a compact-kernel Lie quotient subgroup $N \trianglelefteq U$. -/
theorem exists_openSubgroup_forall_nhds_isLieQuotientKernel (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] :
    ∃ U : OpenSubgroup G,
      Subgroup.connectedComponentOfOne G ≤ U.toSubgroup ∧ IsAlmostConnected U ∧
      ∀ W ∈ 𝓝 (1 : U), ∃ N : Subgroup U, N.IsLieQuotientKernel ∧ (N : Set U) ⊆ W := by
  obtain ⟨U, _, hG0U, hAC, hApprox⟩ :=
    exists_open_almostConnected_admitsLieApproximation (⊥ : Subgroup G) inferInstance
  obtain ⟨_, _, _, _, N, hN⟩ := hApprox
  exact ⟨U, hG0U, hAC, fun W hW ↦ by
    obtain ⟨j, hj⟩ := hN.exists_subset_nhds hW
    exact ⟨N j, hN.isLieQuotientKernel j, hj⟩⟩

/-- **Montgomery–Zippin open Lie subgroup containing a compact subgroup**: in every locally compact
Hausdorff topological group $G$ with no small subgroups, every compact subgroup $K \le G$ is
contained in an open almost-connected subgroup $U \le G$ containing $G^\circ$ that is a Hausdorff
finite-dimensional smooth real Lie group. -/
theorem exists_open_isFiniteDimRealLieGroup_superset_compact_of_hasNoSmallSubgroups
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] (K : Subgroup G) (hK : CompactSpace K) (hNSS : HasNoSmallSubgroups G) :
    ∃ U : OpenSubgroup G,
      K ≤ U.toSubgroup ∧ Subgroup.connectedComponentOfOne G ≤ U.toSubgroup ∧
      IsAlmostConnected U ∧ IsFiniteDimRealLieGroup U := by
  obtain ⟨U, hKU, hG0U, hAC, hApprox⟩ :=
    exists_open_almostConnected_admitsLieApproximation K hK
  exact ⟨U, hKU, hG0U, hAC,
    (isFiniteDimRealLieGroup_iff_hasNoSmallSubgroups_of_admitsLieApproximation hApprox).mpr
      (hNSS.openSubgroup U)⟩

/-- In every locally compact Hausdorff topological group $G$ with no small subgroups, the identity
connected component $G^\circ$ is open in $G$. -/
theorem isOpen_connectedComponentOfOne_of_hasNoSmallSubgroups {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (hNSS : HasNoSmallSubgroups G) :
    IsOpen (Subgroup.connectedComponentOfOne G : Set G) := by
  obtain ⟨U, _, _, hU_lie⟩ :=
    exists_openSubgroup_isFiniteDimRealLieGroup_of_hasNoSmallSubgroups hNSS
  have hclopen : IsClopen (U : Set G) := ⟨U.isClosed, U.isOpen⟩
  have heq : (Subtype.val : U → G) '' connectedComponent (1 : U) =
      (Subgroup.connectedComponentOfOne G : Set G) :=
    (connectedComponentIn_eq_image (F := (U : Set G)) U.one_mem).symm.trans
      (hclopen.connectedComponentIn_eq U.one_mem)
  exact heq ▸ U.isOpen.isOpenMap_subtypeVal _ (hU_lie.isOpen_connectedComponent (1 : U))

/-- In every locally compact Hausdorff topological group $G$ with no small subgroups, the identity
connected component $G^\circ$ is a Hausdorff finite-dimensional smooth real Lie group. -/
theorem isFiniteDimRealLieGroup_connectedComponentOfOne_of_hasNoSmallSubgroups {G : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (hNSS : HasNoSmallSubgroups G) :
    IsFiniteDimRealLieGroup (Subgroup.connectedComponentOfOne G) := by
  have hopen : IsOpen (Subgroup.connectedComponentOfOne G : Set G) :=
    isOpen_connectedComponentOfOne_of_hasNoSmallSubgroups hNSS
  have _ : LocallyCompactSpace (Subgroup.connectedComponentOfOne G) := hopen.locallyCompactSpace
  have _ : PreconnectedSpace (Subgroup.connectedComponentOfOne G) :=
    Subtype.preconnectedSpace (s := (Subgroup.connectedComponentOfOne G : Set G))
      isPreconnected_connectedComponent
  exact (isFiniteDimRealLieGroup_iff_hasNoSmallSubgroups
    (isAlmostConnected_of_preconnectedSpace _)).mpr
    (hNSS.subgroup (Subgroup.connectedComponentOfOne G))

/-- Every locally compact Hausdorff topological group $G$ with no small subgroups is locally
connected. -/
theorem locallyConnectedSpace_of_hasNoSmallSubgroups {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] (hNSS : HasNoSmallSubgroups G) :
    LocallyConnectedSpace G := by
  obtain ⟨U, _, _, hU_lie⟩ :=
    exists_openSubgroup_isFiniteDimRealLieGroup_of_hasNoSmallSubgroups hNSS
  have _ : LocallyConnectedSpace U := hU_lie.locallyConnectedSpace
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro x s hs
  have hs1 : (fun u : U ↦ x * u.val) ⁻¹' s ∈ 𝓝 (1 : U) :=
    ((continuous_const_mul x).comp continuous_subtypeVal).continuousAt.preimage_mem_nhds
      (by simpa using hs)
  obtain ⟨W, hW_nhds, hW_conn, hWs⟩ :=
    (locallyConnectedSpace_iff_connected_subsets.mp inferInstance) (1 : U) _ hs1
  obtain ⟨V, hVW, hVo, h1V⟩ := mem_nhds_iff.mp hW_nhds
  refine ⟨(fun u : U ↦ x * u.val) '' W, ?_,
    hW_conn.image _ ((continuous_const_mul x).comp continuous_subtypeVal).continuousOn,
    image_subset_iff.mpr hWs⟩
  have hV_open_G : IsOpen ((Homeomorph.mulLeft x) '' ((Subtype.val : U → G) '' V)) :=
    (Homeomorph.mulLeft x).isOpenMap _ (U.isOpen.isOpenMap_subtypeVal _ hVo)
  refine Filter.mem_of_superset
    (hV_open_G.mem_nhds ⟨1, ⟨1, h1V, rfl⟩, mul_one x⟩) ?_
  rintro _ ⟨_, ⟨u, huV, rfl⟩, rfl⟩
  exact ⟨u, hVW huV, rfl⟩

/-- In every locally compact Hausdorff topological group $G$ with no small subgroups, the
component quotient $G / G^\circ$ carries the discrete topology. -/
theorem discreteTopology_quotient_connectedComponentOfOne_of_hasNoSmallSubgroups {G : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (hNSS : HasNoSmallSubgroups G) :
    DiscreteTopology (G ⧸ Subgroup.connectedComponentOfOne G) :=
  discreteTopology_quotient_openNormalSubgroup
    { toSubgroup := Subgroup.connectedComponentOfOne G
      isOpen' := isOpen_connectedComponentOfOne_of_hasNoSmallSubgroups hNSS
      isNormal' := inferInstance }

end TopologicalGroup

end GleasonYamabeExtendedCorollaries
