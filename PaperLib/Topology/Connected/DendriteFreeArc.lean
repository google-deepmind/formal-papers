module

public import PaperLib.Topology.Connected.DendriteOrder
public import PaperLib.Topology.Connected.TopologicalTriod

import TauCeti.Topology.Frontier

/-!
# Free Arcs on Dendrites and Discreteness of Branch Points for Closed Endpoint Sets

This module develops the theory of free arcs (`TopologicalSpace.IsFreeArc`) on dendrites,
characterizes free arcs by disjointness from `TopologicalSpace.branchPoints`, proves Corollary 3.6
of Arévalo–Charatonik–Pellicer-Covarrubias–Simón Romero (2001) (`branchPoints X` is discrete
whenever `endPoints X` is closed), and deduces that every nondegenerate arc in a dendrite with a
closed set of endpoints contains a free subarc.

## Main declarations

- `TopologicalSpace.IsFreeArc`, `TopologicalSpace.isFreeArc_def`,
  `TopologicalSpace.isFreeArc_iff`, `TopologicalSpace.IsFreeArc.isArcSubset`,
  `TopologicalSpace.IsFreeArc.isOpen_arcOpenInterior`: free arcs and accessor API.
- `Homeomorph.image_subEndPoints`, `Homeomorph.image_arcOpenInterior`,
  `Homeomorph.isFreeArc_image_iff`: homeomorphism preservation of subset endpoints, open arc
  interiors, and free arcs.
- `TopologicalSpace.IsDendrite.isOpen_arcOpenInterior_iff_disjoint_branchPoints`,
  `TopologicalSpace.IsDendrite.isFreeArc_iff_disjoint_branchPoints`: an arc on a dendrite is free
  if and only if its open interior misses `branchPoints X`.
- `TopologicalSpace.IsDendrite.mem_closure_endPoints_of_not_isolated_branchPoints`,
  `TopologicalSpace.IsDendrite.discreteTopology_branchPoints_of_isClosed_endPoints`,
  `TopologicalSpace.IsDendrite.exists_isOpen_isConnected_inter_branchPoints_eq_singleton`,
  `TopologicalSpace.IsDendrite.exists_isFreeArc_subset_of_isClosed_endPoints`: discreteness of
  `branchPoints X` when `endPoints X` is closed and existence of free subarcs.
- `TopologicalSpace.isFreeArc_Icc_unitInterval`,
  `TopologicalSpace.exists_isFreeArc_subset_unitInterval`,
  `TopologicalSpace.isDendrite_topologicalTriod`,
  `TopologicalSpace.exists_isDendrite_isClosed_endPoints_branchPoints_nonempty`: interval and triod
  witnesses.

## References

* Jorge M. Martínez-Montejano, Héctor Méndez, Yajaida N. Velázquez-Inzunza, *The hyperspace ω(f)
  when f is a transitive dendrite mapping*, arXiv:2502.02778 (2025) (source licensed under CC BY
  4.0).
-/

public section

namespace TopologicalSpace

open Function Set Topology

section FreeArcDefinition

/-- A subset `A ⊆ X` is a *free arc* if `A` is an embedded arc whose open arc interior
`arcOpenInterior A` is open in `X`. -/
def IsFreeArc {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  IsArcSubset A ∧ IsOpen (arcOpenInterior A)

lemma isFreeArc_def {X : Type*} [TopologicalSpace X] (A : Set X) :
    IsFreeArc A = (IsArcSubset A ∧ IsOpen (arcOpenInterior A)) :=
  (rfl)

variable {X : Type*} [TopologicalSpace X]

@[simp, grind =]
lemma isFreeArc_iff {A : Set X} :
    IsFreeArc A ↔ IsArcSubset A ∧ IsOpen (arcOpenInterior A) :=
  Iff.rfl

lemma IsFreeArc.isArcSubset {A : Set X} (hA : IsFreeArc A) : IsArcSubset A := hA.1

lemma IsFreeArc.isOpen_arcOpenInterior {A : Set X} (hA : IsFreeArc A) :
    IsOpen (arcOpenInterior A) :=
  hA.2

end FreeArcDefinition

end TopologicalSpace

namespace Homeomorph

open _root_.Set TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Homeomorphisms map `subEndPoints A` onto `subEndPoints (e '' A)`. -/
theorem image_subEndPoints (e : X ≃ₜ Y) (A : Set X) :
    e '' subEndPoints A = subEndPoints (e '' A) := by
  have hmem : ∀ y : ↥(e '' A), e.symm y.val ∈ A := fun y ↦ by
    obtain ⟨x, hx, hxy⟩ := y.property
    rwa [← hxy, e.symm_apply_apply]
  let eA : A ≃ₜ ↥(e '' A) :=
    { toFun := fun x ↦ ⟨e x, mem_image_of_mem e x.property⟩
      invFun := fun y ↦ ⟨e.symm y.val, hmem y⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val)
      continuous_toFun := (e.continuous.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp continuous_subtypeVal).subtype_mk hmem }
  ext y
  simp only [mem_image, mem_subEndPoints_iff]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨eA a, eA.mem_endPoints_iff.mpr ha, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    refine ⟨(eA.symm b : X), ⟨eA.symm b, (eA.symm.mem_endPoints_iff).mpr hb, rfl⟩, ?_⟩
    exact e.apply_symm_apply b.val

/-- Homeomorphisms map `arcOpenInterior A` onto `arcOpenInterior (e '' A)`. -/
theorem image_arcOpenInterior (e : X ≃ₜ Y) (A : Set X) :
    e '' arcOpenInterior A = arcOpenInterior (e '' A) := by
  rw [arcOpenInterior_def, arcOpenInterior_def, Set.image_sdiff e.injective, e.image_subEndPoints]

/-- Homeomorphisms preserve free arcs. -/
theorem isFreeArc_image_iff (e : X ≃ₜ Y) (A : Set X) :
    IsFreeArc (e '' A) ↔ IsFreeArc A := by
  constructor
  · intro ⟨hA, hopen⟩
    have hpre : e.symm '' (e '' A) = A := by
      ext x; simp [e.symm_apply_apply]
    refine ⟨hpre ▸ hA.image_of_isEmbedding e.symm.isEmbedding, ?_⟩
    have hopen' : IsOpen (e.symm '' arcOpenInterior (e '' A)) := e.symm.isOpenMap _ hopen
    rwa [e.symm.image_arcOpenInterior, hpre] at hopen'
  · intro ⟨hA, hopen⟩
    refine ⟨hA.image_of_isEmbedding e.isEmbedding, ?_⟩
    rw [← e.image_arcOpenInterior]
    exact e.isOpenMap _ hopen

end Homeomorph

namespace TopologicalSpace

open Function Set Topology

section FreeArcsAndClosedEndPoints

variable {X : Type*} [TopologicalSpace X]

/-- In a dendrite `X`, an arc `A` has open interior `arcOpenInterior A` if and only if
`arcOpenInterior A` contains no branch points of `X`. -/
theorem IsDendrite.isOpen_arcOpenInterior_iff_disjoint_branchPoints (hX : IsDendrite X)
    {A : Set X} (hA : IsArcSubset A) :
    IsOpen (arcOpenInterior A) ↔ Disjoint (arcOpenInterior A) (branchPoints X) := by
  have := hX.t2Space
  have := hX.locallyConnectedSpace
  constructor
  · intro hopen
    rw [disjoint_left]
    intro c hc hcR
    obtain ⟨a, b, hab, harc, hsub_end⟩ := hA.exists_isArcBetween
    obtain ⟨f, hf, hrng, h0, h1⟩ := isArcBetween_iff.mp harc
    obtain ⟨t, rfl⟩ := hrng ▸ hc.1
    have ht0 : (0 : unitInterval) < t := unitInterval.pos_iff_ne_zero.mpr fun h ↦
      hc.2 (hsub_end ▸ (h ▸ h0) ▸ Or.inl rfl)
    have ht1 : t < (1 : unitInterval) := unitInterval.lt_one_iff_ne_one.mpr fun h ↦
      hc.2 (hsub_end ▸ (h ▸ h1) ▸ Or.inr rfl)
    refine hcR fun V hV ↦ ?_
    have hV' : V ∩ arcOpenInterior A ∈ 𝓝 (f t) := Filter.inter_mem hV (hopen.mem_nhds hc)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hf.continuous.continuousAt hV')
    let s₁ : unitInterval := ⟨max ((t : ℝ) / 2) ((t : ℝ) - ε / 2),
      le_max_of_le_left (div_nonneg t.property.1 zero_le_two),
      max_le (by linarith [t.property.2]) (by linarith [t.property.2, hε])⟩
    let s₂ : unitInterval := ⟨min (((t : ℝ) + 1) / 2) ((t : ℝ) + ε / 2),
      le_min (by linarith [t.property.1]) (by linarith [t.property.1, hε]),
      min_le_of_left_le (by linarith [t.property.2])⟩
    have hs₁_pos : (0 : unitInterval) < s₁ := by
      rw [← Subtype.coe_lt_coe]
      exact lt_max_of_lt_left (half_pos ht0)
    have hs₁t : s₁ < t := by
      rw [← Subtype.coe_lt_coe]
      exact max_lt (half_lt_self ht0) (by linarith)
    have hts₂ : t < s₂ := by
      rw [← Subtype.coe_lt_coe]
      exact lt_min (by linarith [show (t : ℝ) < 1 from ht1]) (by linarith)
    have hs₂_lt : s₂ < 1 := by
      rw [← Subtype.coe_lt_coe, Set.Icc.coe_one]
      have ht1' : (t : ℝ) < 1 := ht1
      exact (min_le_left _ _).trans_lt (by linarith)
    let W : Set X := f '' Ioo s₁ s₂
    have hW_open_A : IsOpen (Subtype.val ⁻¹' W : Set A) := by
      let g := (hf.toHomeomorph.trans (Homeomorph.setCongr hrng))
      have himg : (Subtype.val ⁻¹' W : Set A) = g '' Ioo s₁ s₂ := by
        ext ⟨y, hyA⟩
        simp only [mem_preimage, W, mem_image, mem_Ioo, Subtype.ext_iff, g]
        exact ⟨fun ⟨u, hu, hu_eq⟩ ↦ ⟨u, hu, hu_eq⟩, fun ⟨u, hu, hu_eq⟩ ↦ ⟨u, hu, hu_eq⟩⟩
      rw [himg]
      exact g.isOpenMap _ isOpen_Ioo
    obtain ⟨U₀, hU₀_open, hU₀_eq⟩ := isOpen_induced_iff.mp hW_open_A
    have hW_eq : W = U₀ ∩ arcOpenInterior A := by
      ext y
      simp only [mem_inter_iff]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have huA : f u ∈ A := hrng ▸ mem_range_self u
        have hu_int : f u ∈ arcOpenInterior A := by
          refine ⟨huA, fun h_end ↦ ?_⟩
          rw [hsub_end] at h_end
          rcases h_end with hfa | hfb
          · exact (hs₁_pos.trans hu.1).ne' (hf.injective (hfa.trans h0.symm))
          · exact (hu.2.trans hs₂_lt).ne (hf.injective (hfb.trans h1.symm))
        have hmem : (⟨f u, huA⟩ : A) ∈ Subtype.val ⁻¹' U₀ := by
          rw [hU₀_eq]; exact ⟨u, hu, rfl⟩
        exact ⟨hmem, hu_int⟩
      · rintro ⟨hyU₀, hyA⟩
        have hmem : (⟨y, hyA.1⟩ : A) ∈ Subtype.val ⁻¹' U₀ := hyU₀
        rw [hU₀_eq] at hmem
        exact hmem
    have hWo : IsOpen W := hW_eq ▸ hU₀_open.inter hopen
    have htW : f t ∈ W := ⟨t, ⟨hs₁t, hts₂⟩, rfl⟩
    have hWV : W ⊆ V := by
      rintro _ ⟨u, hu, rfl⟩
      refine (hball ?_).1
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      have hu1 : (s₁ : ℝ) < u := hu.1
      have hu2 : u < (s₂ : ℝ) := hu.2
      constructor <;> linarith [le_max_right ((t : ℝ) / 2) ((t : ℝ) - ε / 2),
        min_le_right (((t : ℝ) + 1) / 2) ((t : ℝ) + ε / 2)]
    have hcl_W : closure W ⊆ f '' Icc s₁ s₂ :=
      closure_minimal (image_mono Ioo_subset_Icc_self) (isCompact_Icc.image hf.continuous).isClosed
    have hfrW_sub : frontier W ⊆ {f s₁, f s₂} := by
      intro z hz
      rw [hWo.frontier_eq] at hz
      obtain ⟨u, hu, rfl⟩ := hcl_W hz.1
      rcases eq_or_lt_of_le hu.1 with rfl | h1u
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le hu.2 with rfl | hu2
        · exact Or.inr rfl
        · exact absurd ⟨u, ⟨h1u, hu2⟩, rfl⟩ hz.2
    exact ⟨W, hWo, htW, hWV, (encard_mono hfrW_sub).trans
      ((encard_insert_le {f s₂} (f s₁)).trans (by rw [encard_singleton]; norm_num))⟩
  · intro hdisj
    obtain ⟨a, b, hab, harc, hsub_end⟩ := hA.exists_isArcBetween
    obtain ⟨e⟩ := hA.nonempty_homeomorph_Ioo
    let half : Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    let c : X := (e.symm half).val
    have hc_int : c ∈ arcOpenInterior A := (e.symm half).property
    let U : Set X := connectedComponentIn (({a, b} : Set X)ᶜ) c
    have h_ab_closed : IsClosed ({a, b} : Set X) := isClosed_singleton.union isClosed_singleton
    have hUo : IsOpen U := h_ab_closed.isOpen_compl.connectedComponentIn
    have hc_compl : c ∈ ({a, b} : Set X)ᶜ := fun h ↦ hc_int.2 (hsub_end ▸ h)
    have hU_eq : arcOpenInterior A = U := by
      refine Subset.antisymm ?_ ?_
      · have hint_conn : IsConnected (arcOpenInterior A) := by
          have : ConnectedSpace (Ioo (0 : ℝ) 1) :=
            isConnected_iff_connectedSpace.mp (isConnected_Ioo zero_lt_one)
          have : ConnectedSpace (arcOpenInterior A) :=
            e.symm.surjective.connectedSpace e.symm.continuous
          have himg := (isConnected_univ (α := arcOpenInterior A)).image Subtype.val
            continuous_subtypeVal.continuousOn
          rwa [Set.image_univ, Subtype.range_coe] at himg
        have hint_sub : arcOpenInterior A ⊆ ({a, b} : Set X)ᶜ := fun z hz hzab ↦
          hz.2 (hsub_end ▸ hzab)
        exact hint_conn.isPreconnected.subset_connectedComponentIn hc_int hint_sub
      · intro z hzU
        have hz_ab : z ∉ ({a, b} : Set X) := fun h ↦
          connectedComponentIn_subset ({a, b} : Set X)ᶜ c hzU h
        by_cases hzA : z ∈ A
        · exact ⟨hzA, fun h ↦ hz_ab (hsub_end ▸ h)⟩
        · have hA_closed : IsClosed A := hA.isContinuum.isClosed
          obtain ⟨p, hp_fr⟩ := hX.existsUnique_mem_frontier_connectedComponentIn_compl
            hA_closed hA.isContinuum.nonempty hA.isContinuum.isPreconnected (q := z) hzA
          have hp_mem : p ∈ frontier (connectedComponentIn (Aᶜ) z) := hp_fr.1 ▸ mem_singleton p
          have hzp_inter := hX.first_hit_mem_frontier_connectedComponentIn_compl
            hA_closed (q := z) hzA hp_mem
          have hpA : p ∈ A := (hzp_inter.symm.subset (mem_singleton p)).2
          have hzp : z ≠ p := fun h ↦ hzA (h ▸ hpA)
          by_cases hp_ab : p ∈ ({a, b} : Set X)
          · have hpc_arc : dendriteArc p c ⊆ A :=
              hX.dendriteArc_subset_of_isPreconnected hA.isContinuum.isPreconnected hpA hc_int.1
            have h_inter : dendriteArc z p ∩ dendriteArc p c = {p} := by
              refine Subset.antisymm ?_ (singleton_subset_iff.mpr
                ⟨hX.snd_mem_dendriteArc z p, hX.fst_mem_dendriteArc p c⟩)
              intro w hw
              exact hzp_inter.subset ⟨hw.1, hpc_arc hw.2⟩
            have hp_ne_c : p ≠ c := fun h ↦ hc_compl (h ▸ hp_ab)
            have hzc_arc : dendriteArc z c = dendriteArc z p ∪ dendriteArc p c :=
              hX.dendriteArc_eq_of_isArcBetween
                ((hX.isArcBetween_dendriteArc hzp).union (hX.isArcBetween_dendriteArc hp_ne_c)
                  h_inter)
            have hU_conn : IsConnected U := isConnected_connectedComponentIn_iff.mpr hc_compl
            have hzc_sub_U : dendriteArc z c ⊆ U :=
              hX.dendriteArc_subset_of_isPreconnected hU_conn.isPreconnected hzU
                (mem_connectedComponentIn hc_compl)
            have hpU : p ∈ U := hzc_sub_U (hzc_arc ▸ Or.inl (hX.snd_mem_dendriteArc z p))
            exact False.elim (connectedComponentIn_subset ({a, b} : Set X)ᶜ c hpU hp_ab)
          · have hp_int : p ∈ arcOpenInterior A := ⟨hpA, fun h ↦ hp_ab (hsub_end ▸ h)⟩
            have hp_not_R : p ∉ branchPoints X := disjoint_left.mp hdisj hp_int
            have h_le2 : (complComponents ({p} : Set X)).encard ≤ 2 := by
              have hm : mengerOrderLe X p ((2 : ℕ) : ℕ∞) := by
                simpa using mem_branchPoints_iff_not_mengerOrderLe_two.not.mp hp_not_R
              simpa using (hX.mengerOrderLe_iff_complComponents_encard_le p 2).mp hm
            have hpa : p ≠ a := fun h ↦ hp_ab (Or.inl h)
            have hpb : p ≠ b := fun h ↦ hp_ab (Or.inr h)
            have hp_in_ab : p ∈ dendriteArc a b :=
              hX.dendriteArc_eq_of_isArcBetween harc ▸ hpA
            have hab_not : b ∉ connectedComponentIn ({p}ᶜ : Set X) a :=
              (hX.mem_connectedComponentIn_compl_singleton_iff hpa.symm).not.mpr
                (not_not.mpr hp_in_ab)
            have hpa_arc : dendriteArc a p ⊆ A :=
              hX.dendriteArc_subset_of_isPreconnected hA.isContinuum.isPreconnected
                harc.fst_mem hpA
            have hpb_arc : dendriteArc b p ⊆ A :=
              hX.dendriteArc_subset_of_isPreconnected hA.isContinuum.isPreconnected
                harc.snd_mem hpA
            have haz_p : p ∈ dendriteArc a z := by
              have h_inter : dendriteArc a p ∩ dendriteArc p z = {p} := by
                refine Subset.antisymm ?_ (singleton_subset_iff.mpr
                  ⟨hX.snd_mem_dendriteArc a p, hX.fst_mem_dendriteArc p z⟩)
                intro w hw
                rw [hX.dendriteArc_symm p z] at hw
                exact hzp_inter.subset ⟨hw.2, hpa_arc hw.1⟩
              rw [hX.dendriteArc_eq_of_isArcBetween
                ((hX.isArcBetween_dendriteArc hpa.symm).union
                  (hX.isArcBetween_dendriteArc hzp.symm) h_inter)]
              exact Or.inl (hX.snd_mem_dendriteArc a p)
            have hbz_p : p ∈ dendriteArc b z := by
              have h_inter : dendriteArc b p ∩ dendriteArc p z = {p} := by
                refine Subset.antisymm ?_ (singleton_subset_iff.mpr
                  ⟨hX.snd_mem_dendriteArc b p, hX.fst_mem_dendriteArc p z⟩)
                intro w hw
                rw [hX.dendriteArc_symm p z] at hw
                exact hzp_inter.subset ⟨hw.2, hpb_arc hw.1⟩
              rw [hX.dendriteArc_eq_of_isArcBetween
                ((hX.isArcBetween_dendriteArc hpb.symm).union
                  (hX.isArcBetween_dendriteArc hzp.symm) h_inter)]
              exact Or.inl (hX.snd_mem_dendriteArc b p)
            have haz_not : z ∉ connectedComponentIn ({p}ᶜ : Set X) a :=
              (hX.mem_connectedComponentIn_compl_singleton_iff hpa.symm).not.mpr
                (not_not.mpr haz_p)
            have hbz_not : z ∉ connectedComponentIn ({p}ᶜ : Set X) b :=
              (hX.mem_connectedComponentIn_compl_singleton_iff hpb.symm).not.mpr
                (not_not.mpr hbz_p)
            let C_a := connectedComponentIn ({p}ᶜ : Set X) a
            let C_b := connectedComponentIn ({p}ᶜ : Set X) b
            let C_z := connectedComponentIn ({p}ᶜ : Set X) z
            have hCa_ne_Cb : C_a ≠ C_b := fun h ↦
              hab_not (by change b ∈ C_a; rw [h]; exact mem_connectedComponentIn hpb.symm)
            have hCa_ne_Cz : C_a ≠ C_z := fun h ↦
              haz_not (by change z ∈ C_a; rw [h]; exact mem_connectedComponentIn hzp)
            have hCb_ne_Cz : C_b ≠ C_z := fun h ↦
              hbz_not (by change z ∈ C_b; rw [h]; exact mem_connectedComponentIn hzp)
            have h3_le : (3 : ℕ∞) ≤ (complComponents ({p} : Set X)).encard := by
              have hT_sub : ({C_a, C_b, C_z} : Set (Set X)) ⊆ complComponents ({p} : Set X) := by
                rintro C (rfl | rfl | rfl)
                · exact mem_complComponents_iff.mpr ⟨a, hpa.symm, rfl⟩
                · exact mem_complComponents_iff.mpr ⟨b, hpb.symm, rfl⟩
                · exact mem_complComponents_iff.mpr ⟨z, hzp, rfl⟩
              have hcard_T : ({C_a, C_b, C_z} : Set (Set X)).encard = 3 := by
                rw [encard_insert_of_notMem, encard_pair hCb_ne_Cz]
                · norm_num
                · rintro (h | h) <;> [exact hCa_ne_Cb h; exact hCa_ne_Cz h]
              exact hcard_T ▸ encard_mono hT_sub
            exact False.elim (by
              have : (3 : ℕ∞) ≤ 2 := h3_le.trans h_le2
              norm_num at this)
    rwa [hU_eq]

/-- In a dendrite `X`, `A` is a free arc if and only if `A` is an arc subset whose open interior
contains no branch points of `X`. -/
theorem IsDendrite.isFreeArc_iff_disjoint_branchPoints (hX : IsDendrite X) {A : Set X} :
    IsFreeArc A ↔ IsArcSubset A ∧ Disjoint (arcOpenInterior A) (branchPoints X) :=
  ⟨fun ⟨hA, ho⟩ ↦ ⟨hA, (hX.isOpen_arcOpenInterior_iff_disjoint_branchPoints hA).mp ho⟩,
    fun ⟨hA, hd⟩ ↦ ⟨hA, (hX.isOpen_arcOpenInterior_iff_disjoint_branchPoints hA).mpr hd⟩⟩

private lemma IsDendrite.mem_complComponent_and_mem_arc_of_inter_frontier (hX : IsDendrite X)
    {V C : Set X} {r y x a : X} (hVc : IsConnected V) (hrV : r ∈ V) (hyV : y ∈ V)
    (hyr : y ≠ r) (hC_mem : C ∈ complComponents ({y} : Set X)) (hxC : x ∈ C)
    (ha_arc : a ∈ dendriteArc r x) (ha_not_V : a ∉ V) (hy_in_rx : y ∈ dendriteArc r x) :
    a ∈ C ∧ y ∈ dendriteArc r a := by
  have := hX.t2Space
  obtain ⟨q, hqy, hC_eq⟩ := mem_complComponents_iff.mp hC_mem
  have hC_conn : IsConnected C := hC_eq ▸ isConnected_connectedComponentIn_iff.mpr hqy
  have hxy : x ≠ y := connectedComponentIn_subset ({y}ᶜ : Set X) q (hC_eq ▸ hxC)
  have hrx : r ≠ x := fun h ↦ by
    subst h
    rw [dendriteArc_self] at ha_arc
    exact ha_not_V ((mem_singleton_iff.mp ha_arc) ▸ hrV)
  have hry_sub_V : dendriteArc r y ⊆ V :=
    hX.dendriteArc_subset_of_isPreconnected hVc.isPreconnected hrV hyV
  obtain ⟨f, hf, hrng, h0, h1⟩ := isArcBetween_iff.mp (hX.isArcBetween_dendriteArc hrx)
  obtain ⟨t_y, hty⟩ := hrng ▸ hy_in_rx
  obtain ⟨t_a, hta⟩ := hrng ▸ ha_arc
  have hty_lt_ta : t_y < t_a := by
    by_contra hle
    rw [not_lt] at hle
    have h0y : (0 : unitInterval) < t_y :=
      unitInterval.pos_iff_ne_zero.mpr fun h ↦ hyr (by rw [h, h0] at hty; exact hty.symm)
    have hry_eq : dendriteArc r y = f '' Icc 0 t_y :=
      hX.dendriteArc_eq_of_isArcBetween (by rw [← h0, ← hty]; exact IsArcBetween.subarc hf h0y)
    have ha_in_ry : a ∈ dendriteArc r y := by
      rw [hry_eq]; exact ⟨t_a, ⟨unitInterval.nonneg', hle⟩, hta⟩
    exact ha_not_V (hry_sub_V ha_in_ry)
  have haC : a ∈ C := by
    have harc_yx : dendriteArc y x ⊆ C ∪ {y} := by
      rw [← hX.closure_complComponent_eq hC_mem]
      exact hX.dendriteArc_subset_of_isPreconnected hC_conn.isPreconnected.closure
        (hX.mem_closure_complComponent hC_mem) (subset_closure hxC)
    have hty_lt_1 : t_y < 1 :=
      unitInterval.lt_one_iff_ne_one.mpr fun h ↦ hxy.symm (by rw [h, h1] at hty; exact hty.symm)
    have hyx_eq : dendriteArc y x = f '' Icc t_y 1 :=
      hX.dendriteArc_eq_of_isArcBetween (by rw [← h1, ← hty]; exact IsArcBetween.subarc hf hty_lt_1)
    have ha_in_yx : a ∈ dendriteArc y x := by
      rw [hyx_eq]; exact ⟨t_a, ⟨hty_lt_ta.le, unitInterval.le_one'⟩, hta⟩
    have hay : a ≠ y := fun h ↦ ha_not_V (h ▸ hyV)
    exact (harc_yx ha_in_yx).elim id fun h ↦ absurd h hay
  have hy_ra : y ∈ dendriteArc r a := by
    have h0a : (0 : unitInterval) < t_a := unitInterval.nonneg'.trans_lt hty_lt_ta
    have hra_eq : dendriteArc r a = f '' Icc 0 t_a :=
      hX.dendriteArc_eq_of_isArcBetween (by rw [← h0, ← hta]; exact IsArcBetween.subarc hf h0a)
    rw [hra_eq]
    exact ⟨t_y, ⟨unitInterval.nonneg', hty_lt_ta.le⟩, hty⟩
  exact ⟨haC, hy_ra⟩

/-- In any dendrite `X`, every accumulation point of `branchPoints X` (in particular, every
non-isolated point of `branchPoints X`) belongs to `closure (endPoints X)`. -/
theorem IsDendrite.mem_closure_endPoints_of_not_isolated_branchPoints (hX : IsDendrite X)
    {r : X} (hacc : ∀ W : Set X, IsOpen W → r ∈ W → (W ∩ (branchPoints X \ {r})).Nonempty) :
    r ∈ closure (endPoints X) := by
  classical
  have := hX.t2Space
  rw [mem_closure_iff]
  intro U hUo hrU
  obtain ⟨V, hVo, hVc, hrV, hVU, hfr_fin⟩ :=
    hX.exists_isOpen_isConnected_frontier_finite hUo hrU
  let F : Set X := ⋃ a ∈ frontier V, ⋃ b ∈ frontier V,
    if r ∈ dendriteArc a b then (∅ : Set X) else dendriteArc a b
  have hF_closed : IsClosed F := hfr_fin.isClosed_biUnion fun a _ ↦
    hfr_fin.isClosed_biUnion fun b _ ↦ by
      split_ifs
      · exact isClosed_empty
      · exact (hX.isContinuum_dendriteArc a b).isClosed
  have hr_not_F : r ∉ F := by
    simp only [F, mem_iUnion, exists_prop]
    rintro ⟨a, _, b, _, hmem⟩
    split_ifs at hmem with hrab
    · exact hmem
    · exact hrab hmem
  let W : Set X := V \ F
  have hWo : IsOpen W := hVo.sdiff hF_closed
  have hrW : r ∈ W := ⟨hrV, hr_not_F⟩
  obtain ⟨y, hyW, hyR, hyr⟩ := hacc W hWo hrW
  have hyV : y ∈ V := hyW.1
  have h3 : (3 : ℕ∞) ≤ (complComponents ({y} : Set X)).encard :=
    (hX.mem_branchPoints_iff_three_le_complComponents_encard y).mp hyR
  obtain ⟨T, hT_sub, hT_card⟩ := Set.exists_subset_encard_eq h3
  have hT_fin : T.Finite := Set.finite_of_encard_le_coe hT_card.le
  have hy_in_comp_rx : ∀ {C : Set X} {x : X}, C ∈ T → x ∈ C → r ∉ C → y ∈ dendriteArc r x := by
    intro C x hCT hxC hr_not_C
    by_contra hy_not
    obtain ⟨q, _, hC_eq⟩ := mem_complComponents_iff.mp (hT_sub hCT)
    have h_sub : dendriteArc r x ⊆ ({y}ᶜ : Set X) := fun z hz hzy ↦ hy_not (hzy ▸ hz)
    have h_comp : dendriteArc r x ⊆ connectedComponentIn ({y}ᶜ : Set X) x :=
      (hX.isContinuum_dendriteArc r x).isPreconnected.subset_connectedComponentIn
        (hX.snd_mem_dendriteArc r x) h_sub
    have hr_comp : r ∈ C := by
      rw [← hC_eq, connectedComponentIn_eq (hC_eq.symm ▸ hxC)]
      exact h_comp (hX.fst_mem_dendriteArc r x)
    exact hr_not_C hr_comp
  have h_escape : ∀ C₁ ∈ T, ∀ C₂ ∈ T, C₁ ≠ C₂ → r ∉ C₁ → r ∉ C₂ →
      ¬ ((C₁ \ V).Nonempty ∧ (C₂ \ V).Nonempty) := by
    intro C₁ hC₁ C₂ hC₂ hC_ne hr₁ hr₂ ⟨⟨x₁, hx₁C, hx₁V⟩, ⟨x₂, hx₂C, hx₂V⟩⟩
    obtain ⟨q₁, _, hC₁_eq⟩ := mem_complComponents_iff.mp (hT_sub hC₁)
    obtain ⟨q₂, _, hC₂_eq⟩ := mem_complComponents_iff.mp (hT_sub hC₂)
    obtain ⟨a₁, ha₁_arc, ha₁_fr⟩ :=
      (hX.isContinuum_dendriteArc r x₁).isPreconnected.inter_frontier_nonempty
        ⟨r, hX.fst_mem_dendriteArc r x₁, hrV⟩ ⟨x₁, hX.snd_mem_dendriteArc r x₁, hx₁V⟩
    obtain ⟨a₂, ha₂_arc, ha₂_fr⟩ :=
      (hX.isContinuum_dendriteArc r x₂).isPreconnected.inter_frontier_nonempty
        ⟨r, hX.fst_mem_dendriteArc r x₂, hrV⟩ ⟨x₂, hX.snd_mem_dendriteArc r x₂, hx₂V⟩
    have ha₁_not_V : a₁ ∉ V := by rw [hVo.frontier_eq] at ha₁_fr; exact ha₁_fr.2
    have ha₂_not_V : a₂ ∉ V := by rw [hVo.frontier_eq] at ha₂_fr; exact ha₂_fr.2
    obtain ⟨ha₁_in_C₁, hy_in_ra₁⟩ :=
      hX.mem_complComponent_and_mem_arc_of_inter_frontier hVc hrV hyV hyr (hT_sub hC₁) hx₁C
        ha₁_arc ha₁_not_V (hy_in_comp_rx hC₁ hx₁C hr₁)
    obtain ⟨ha₂_in_C₂, hy_in_ra₂⟩ :=
      hX.mem_complComponent_and_mem_arc_of_inter_frontier hVc hrV hyV hyr (hT_sub hC₂) hx₂C
        ha₂_arc ha₂_not_V (hy_in_comp_rx hC₂ hx₂C hr₂)
    have ha₁_ne_a₂ : a₁ ≠ a₂ := fun h_eq ↦ by
      have hinter : (C₁ ∩ C₂).Nonempty := ⟨a₁, ha₁_in_C₁, h_eq ▸ ha₂_in_C₂⟩
      rw [← hC₁_eq, ← hC₂_eq] at hinter
      obtain ⟨w, hw₁, hw₂⟩ := hinter
      exact hC_ne (hC₁_eq.symm.trans ((connectedComponentIn_eq hw₁).trans
        ((connectedComponentIn_eq hw₂).symm.trans hC₂_eq)))
    have hy_in_a₁a₂ : y ∈ dendriteArc a₁ a₂ := by
      by_contra hy_not
      have h_sub : dendriteArc a₁ a₂ ⊆ ({y}ᶜ : Set X) := fun z hz hzy ↦ hy_not (hzy ▸ hz)
      have h_comp : dendriteArc a₁ a₂ ⊆ C₁ := by
        rw [← hC₁_eq, connectedComponentIn_eq (hC₁_eq.symm ▸ ha₁_in_C₁)]
        exact (hX.isContinuum_dendriteArc a₁ a₂).isPreconnected.subset_connectedComponentIn
          (hX.fst_mem_dendriteArc a₁ a₂) h_sub
      have ha₂_C₁ : a₂ ∈ C₁ := h_comp (hX.snd_mem_dendriteArc a₁ a₂)
      rw [← hC₁_eq] at ha₂_C₁
      rw [← hC₂_eq] at ha₂_in_C₂
      exact hC_ne (hC₁_eq.symm.trans ((connectedComponentIn_eq ha₂_C₁).trans
        ((connectedComponentIn_eq ha₂_in_C₂).symm.trans hC₂_eq)))
    by_cases hr_in : r ∈ dendriteArc a₁ a₂
    · have hra₁ : r ≠ a₁ := fun h ↦ ha₁_not_V (h ▸ hrV)
      have hra₂ : r ≠ a₂ := fun h ↦ ha₂_not_V (h ▸ hrV)
      obtain ⟨A₁, A₂, hA₁, hA₂, _, hinter⟩ :=
        (hX.isArcBetween_dendriteArc ha₁_ne_a₂).exists_split hr_in hra₁ hra₂
      have hA₁_eq : A₁ = dendriteArc a₁ r := (hX.dendriteArc_eq_of_isArcBetween hA₁).symm
      have hA₂_eq : A₂ = dendriteArc r a₂ := (hX.dendriteArc_eq_of_isArcBetween hA₂).symm
      rw [hA₁_eq, hA₂_eq, hX.dendriteArc_symm a₁ r] at hinter
      exact hyr (mem_singleton_iff.mp (hinter.subset ⟨hy_in_ra₁, hy_in_ra₂⟩))
    · refine hyW.2 ?_
      simp only [F, mem_iUnion, exists_prop]
      refine ⟨a₁, ha₁_fr, a₂, ha₂_fr, ?_⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr_in]
      exact hy_in_a₁a₂
  have hT_list : ∃ C₁ C₂ C₃ : Set X, C₁ ∈ T ∧ C₂ ∈ T ∧ C₃ ∈ T ∧
      C₁ ≠ C₂ ∧ C₁ ≠ C₃ ∧ C₂ ≠ C₃ := by
    have hT_card_nat : hT_fin.toFinset.card = 3 := by
      have : ((hT_fin.toFinset.card : ℕ) : ℕ∞) = 3 := by
        rw [← hT_fin.encard_eq_coe_toFinset_card, hT_card]
      exact_mod_cast this
    obtain ⟨C₁, C₂, C₃, h12, h13, h23, h_eq⟩ := Finset.card_eq_three.mp hT_card_nat
    refine ⟨C₁, C₂, C₃, ?_, ?_, ?_, h12, h13, h23⟩
    · exact hT_fin.mem_toFinset.mp (h_eq ▸ Finset.mem_insert_self _ _)
    · exact hT_fin.mem_toFinset.mp (h_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    · exact hT_fin.mem_toFinset.mp
        (h_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  obtain ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, h12, h13, h23⟩ := hT_list
  have hdisj : ∀ A B : Set X, A ∈ T → B ∈ T → A ≠ B → Disjoint A B := fun A B hA hB hAB ↦ by
    rw [disjoint_left]
    intro z hzA hzB
    obtain ⟨_, _, hA_eq⟩ := mem_complComponents_iff.mp (hT_sub hA)
    obtain ⟨_, _, hB_eq⟩ := mem_complComponents_iff.mp (hT_sub hB)
    rw [← hA_eq] at hzA; rw [← hB_eq] at hzB
    exact hAB (hA_eq.symm.trans ((connectedComponentIn_eq hzA).trans
      ((connectedComponentIn_eq hzB).symm.trans hB_eq)))
  have hex_good : ∃ C ∈ T, r ∉ C ∧ C ⊆ V := by
    by_cases hr₁ : r ∈ C₁
    · have hr₂ : r ∉ C₂ := disjoint_left.mp (hdisj C₁ C₂ hC₁ hC₂ h12) hr₁
      have hr₃ : r ∉ C₃ := disjoint_left.mp (hdisj C₁ C₃ hC₁ hC₃ h13) hr₁
      by_cases h2V : C₂ ⊆ V
      · exact ⟨C₂, hC₂, hr₂, h2V⟩
      · have h3V : C₃ ⊆ V := by_contra fun h3n ↦
          h_escape C₂ hC₂ C₃ hC₃ h23 hr₂ hr₃ ⟨not_subset.mp h2V, not_subset.mp h3n⟩
        exact ⟨C₃, hC₃, hr₃, h3V⟩
    · by_cases hr₂ : r ∈ C₂
      · have hr₃ : r ∉ C₃ := disjoint_left.mp (hdisj C₂ C₃ hC₂ hC₃ h23) hr₂
        by_cases h1V : C₁ ⊆ V
        · exact ⟨C₁, hC₁, hr₁, h1V⟩
        · have h3V : C₃ ⊆ V := by_contra fun h3n ↦
            h_escape C₁ hC₁ C₃ hC₃ h13 hr₁ hr₃ ⟨not_subset.mp h1V, not_subset.mp h3n⟩
          exact ⟨C₃, hC₃, hr₃, h3V⟩
      · by_cases h1V : C₁ ⊆ V
        · exact ⟨C₁, hC₁, hr₁, h1V⟩
        · have h2V : C₂ ⊆ V := by_contra fun h2n ↦
            h_escape C₁ hC₁ C₂ hC₂ h12 hr₁ hr₂ ⟨not_subset.mp h1V, not_subset.mp h2n⟩
          exact ⟨C₂, hC₂, hr₂, h2V⟩
  obtain ⟨C, hCT, -, hCV⟩ := hex_good
  obtain ⟨q, hqy, rfl⟩ := mem_complComponents_iff.mp (hT_sub hCT)
  obtain ⟨e, heC, he_end⟩ := hX.nonempty_inter_endPoints_compl_singleton hqy
  exact ⟨e, hVU (hCV heC), he_end⟩

/-- **Arévalo–Charatonik–Pellicer-Covarrubias–Simón Romero (2001), Corollary 3.6**:
in any dendrite `X` whose set of endpoints `endPoints X` is closed, `branchPoints X` has the
discrete subspace topology. -/
theorem IsDendrite.discreteTopology_branchPoints_of_isClosed_endPoints
    (hX : IsDendrite X) (hclosed : IsClosed (endPoints X)) :
    DiscreteTopology (branchPoints X) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro ⟨r, hr⟩
  have hr_not_cl : r ∉ closure (endPoints X) := by
    rw [hclosed.closure_eq]
    exact disjoint_right.mp endPoints_disjoint_branchPoints hr
  have hex_W : ∃ W : Set X, IsOpen W ∧ r ∈ W ∧ ¬ (W ∩ (branchPoints X \ {r})).Nonempty := by
    by_contra hall
    push Not at hall
    exact hr_not_cl (hX.mem_closure_endPoints_of_not_isolated_branchPoints hall)
  obtain ⟨W, hWo, hrW, hno⟩ := hex_W
  have hpre : (Subtype.val : branchPoints X → X) ⁻¹' W = {⟨r, hr⟩} := by
    ext ⟨z, hz⟩
    simp only [mem_preimage, mem_singleton_iff, Subtype.mk.injEq]
    exact ⟨fun hzW ↦ by_contra fun hzr ↦ hno ⟨z, hzW, hz, hzr⟩, by rintro rfl; exact hrW⟩
  rw [← hpre]
  exact hWo.preimage continuous_subtypeVal

/-- When `endPoints X` is closed in a dendrite `X`, every branch point `r` admits a connected open
neighborhood `V` such that `V ∩ branchPoints X = {r}`. -/
theorem IsDendrite.exists_isOpen_isConnected_inter_branchPoints_eq_singleton
    (hX : IsDendrite X) (hclosed : IsClosed (endPoints X))
    {r : X} (hr : r ∈ branchPoints X) :
    ∃ V : Set X, IsOpen V ∧ IsConnected V ∧ r ∈ V ∧ V ∩ branchPoints X = {r} := by
  have := hX.discreteTopology_branchPoints_of_isClosed_endPoints hclosed
  have h_open_sing : IsOpen ({⟨r, hr⟩} : Set (branchPoints X)) := isOpen_discrete _
  obtain ⟨W, hWo, hW_eq⟩ := isOpen_induced_iff.mp h_open_sing
  have hrW : r ∈ W := by
    have : (⟨r, hr⟩ : branchPoints X) ∈ Subtype.val ⁻¹' W := by rw [hW_eq]; rfl
    exact this
  obtain ⟨V, hVo, hVc, hrV, hVW, -⟩ := hX.exists_isOpen_isConnected_frontier_finite hWo hrW
  refine ⟨V, hVo, hVc, hrV, Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hrV, hr⟩)⟩
  intro z ⟨hzV, hzR⟩
  have hmem : (⟨z, hzR⟩ : branchPoints X) ∈ Subtype.val ⁻¹' W := hVW hzV
  rw [hW_eq, mem_singleton_iff] at hmem
  exact congrArg Subtype.val hmem

/-- In a dendrite `X` with closed endpoint set `endPoints X`, every arc `[a, b]` (`a ≠ b`)
contains a free subarc `[u, v]` (`u ≠ v`). -/
theorem IsDendrite.exists_isFreeArc_subset_of_isClosed_endPoints (hX : IsDendrite X)
    (hclosed : IsClosed (endPoints X)) {a b : X} (hab : a ≠ b) :
    ∃ u v : X, u ≠ v ∧ dendriteArc u v ⊆ dendriteArc a b ∧ IsFreeArc (dendriteArc u v) := by
  have harc := hX.isArcBetween_dendriteArc hab
  by_cases hdisj : Disjoint (arcOpenInterior (dendriteArc a b)) (branchPoints X)
  · exact ⟨a, b, hab, Subset.rfl,
      (hX.isFreeArc_iff_disjoint_branchPoints).mpr ⟨harc.isArcSubset, hdisj⟩⟩
  · rw [not_disjoint_iff] at hdisj
    obtain ⟨x, hx_int, hxR⟩ := hdisj
    obtain ⟨V, hVo, _, hxV, hVR⟩ :=
      hX.exists_isOpen_isConnected_inter_branchPoints_eq_singleton hclosed hxR
    obtain ⟨f, hf, hrng, h0, h1⟩ := isArcBetween_iff.mp harc
    obtain ⟨t, rfl⟩ := hrng ▸ hx_int.1
    have ht1 : t < (1 : unitInterval) := unitInterval.lt_one_iff_ne_one.mpr fun h ↦
      hx_int.2 (harc.subEndPoints_eq ▸ (h ▸ h1) ▸ Or.inr rfl)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
      ((hVo.preimage hf.continuous).mem_nhds hxV)
    let s : unitInterval := ⟨min (((t : ℝ) + 1) / 2) ((t : ℝ) + ε / 2),
      le_min (by linarith [t.property.1]) (by linarith [t.property.1, hε]),
      min_le_of_left_le (by linarith [t.property.2])⟩
    have hts : t < s := by
      rw [← Subtype.coe_lt_coe]
      exact lt_min (by linarith [show (t : ℝ) < 1 from ht1]) (by linarith)
    have huv : f t ≠ f s := hf.injective.ne hts.ne
    have hsub_arc : IsArcBetween (f '' Icc t s) (f t) (f s) := IsArcBetween.subarc hf hts
    have huv_eq : dendriteArc (f t) (f s) = f '' Icc t s :=
      hX.dendriteArc_eq_of_isArcBetween hsub_arc
    refine ⟨f t, f s, huv, huv_eq ▸ hrng ▸ image_subset_range f _,
      (hX.isFreeArc_iff_disjoint_branchPoints).mpr ⟨huv_eq ▸ hsub_arc.isArcSubset, ?_⟩⟩
    rw [disjoint_left]
    intro z hz_int hzR
    have hz_in : z ∈ f '' Icc t s := huv_eq ▸ hz_int.1
    obtain ⟨w, hw, rfl⟩ := hz_in
    have hwt : w ≠ t := fun h ↦ hz_int.2 (by
      rw [huv_eq, hsub_arc.subEndPoints_eq, h]
      exact Or.inl rfl)
    have hfwV : f w ∈ V := by
      refine hball ?_
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hw.1))]
      have hws : (w : ℝ) ≤ s := hw.2
      linarith [min_le_right (((t : ℝ) + 1) / 2) ((t : ℝ) + ε / 2)]
    have hfw_eq : f w = f t := mem_singleton_iff.mp (hVR.subset ⟨hfwV, hzR⟩)
    exact hwt (hf.injective hfw_eq)

end FreeArcsAndClosedEndPoints

section Witnesses

/-- Every nontrivial subinterval `[a, b]` (`a < b`) in `unitInterval` is a free arc. -/
theorem isFreeArc_Icc_unitInterval {a b : unitInterval} (hab : a < b) :
    IsFreeArc (Set.Icc a b) := by
  have harc : IsArcSubset (Set.Icc a b) := by
    have hsub : IsArcSubset (Set.Icc (a : ℝ) b) := isArcSubset_Icc (Subtype.coe_lt_coe.mpr hab)
    obtain ⟨e⟩ := hsub
    let eI : ↥(Set.Icc a b) ≃ₜ ↥(Set.Icc (a : ℝ) b) :=
      { toFun := fun u ↦ ⟨u.val, u.property⟩
        invFun := fun v ↦ ⟨⟨v.val, a.property.1.trans v.property.1,
          v.property.2.trans b.property.2⟩, v.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
        continuous_invFun := ((continuous_subtypeVal.subtype_mk _).subtype_mk _) }
    exact ⟨eI.trans e⟩
  exact (isDendrite_unitInterval.isFreeArc_iff_disjoint_branchPoints).mpr
    ⟨harc, by simp [branchPoints_unitInterval]⟩

/-- Every arc `[a, b]` (`a ≠ b`) in `unitInterval` contains (in fact, is) a free arc. -/
theorem exists_isFreeArc_subset_unitInterval {a b : unitInterval} (hab : a ≠ b) :
    ∃ u v : unitInterval, u ≠ v ∧
      dendriteArc u v ⊆ dendriteArc a b ∧ IsFreeArc (dendriteArc u v) :=
  isDendrite_unitInterval.exists_isFreeArc_subset_of_isClosed_endPoints
    (by rw [endPoints_unitInterval]; exact (finite_singleton _).insert _ |>.isClosed) hab

/-- Positive witness: `TopologicalTriod` is a dendrite. -/
theorem isDendrite_topologicalTriod : IsDendrite TopologicalTriod :=
  isTopologicalTree_topologicalTriod.isDendrite

/-- Positive witness of a dendrite (`TopologicalTriod`) with closed endpoint set, nonempty branch
locus, and discrete branch-point set. -/
theorem exists_isDendrite_isClosed_endPoints_branchPoints_nonempty :
    ∃ (X : Type) (_ : TopologicalSpace X),
      IsDendrite X ∧ IsClosed (endPoints X) ∧ (branchPoints X).Nonempty ∧
        DiscreteTopology (branchPoints X) := by
  have hD : IsDendrite TopologicalTriod := isDendrite_topologicalTriod
  have := hD.t2Space
  have hclosed : IsClosed (endPoints TopologicalTriod) :=
    isTopologicalTree_topologicalTriod.endPoints_finite.isClosed
  refine ⟨TopologicalTriod, inferInstance, hD, hclosed,
    ⟨⟨(0, 0), zero_mem_topologicalTriodSet⟩, zero_mem_branchPoints_topologicalTriod⟩,
    hD.discreteTopology_branchPoints_of_isClosed_endPoints hclosed⟩

end Witnesses

end TopologicalSpace
