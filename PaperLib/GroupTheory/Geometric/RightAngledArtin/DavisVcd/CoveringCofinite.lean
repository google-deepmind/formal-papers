module

public import Mathlib.Topology.Covering.Quotient
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Basic
public import TauCeti.AlgebraicTopology.Cellular.Covering
public import TauCeti.Topology.CWComplex.Classical.Subcomplex

import TauCeti.Topology.CWComplex.Classical.CompactSupport

/-!
# Cofinite Subcomplexes of a Free Covering CW Complex

For a finite CW complex `B` with a regular covering `p : E → B` of a group `G`
(`IsQuotientCoveringMap p G`) and any commutative ring `R`, this module constructs the cofinite
subcomplexes of the lifted CW structure `p ⁻¹' univ` and shows that compactly supported singular
cohomology agrees with the directed colimit of relative singular cohomologies over cofinite
subcomplexes:

`H^i_c(E; R) ≅ colim_Y H^i(E, Y; R)`.

## Main definitions and results

- `IsQuotientCoveringMap.CofiniteSubcomplex`: cofinite subcomplexes of `p ⁻¹' univ`.
- `IsQuotientCoveringMap.cofiniteSubcomplexPair`: the functor `Y ↦ (E, Y)`.
- `IsQuotientCoveringMap.cofiniteCohomologyDiagram`: the diagram `Y ↦ H^i(E, Y; R)`.
- `IsQuotientCoveringMap.compactSupportCohomologyIsoColimitCofinite`:
  `H^i_c(E; R) ≅ colim_Y H^i(E, Y; R)`.
-/

public section

noncomputable section

open CategoryTheory Limits Metric Opposite Set Topology Topology.RelCWComplex TauCeti

universe w

namespace IsQuotientCoveringMap

/-! ### 1. Proper-action finiteness and cofinite subcomplexes -/

section CofiniteSubcomplex

variable {E B : Type w} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
  {G : Type w} [Group G] [MulAction G E] (hG : IsQuotientCoveringMap p G)

include hG in
/-- For compact sets `L, K ⊆ E` under a quotient covering map `p : E → B` onto a T2 space `B`,
only finitely many `g : G` satisfy `(K ∩ (g • ·) '' L).Nonempty`. -/
lemma finite_setOf_inter_smul_nonempty [T2Space B] {L K : Set E} (hL : IsCompact L)
    (hK : IsCompact K) :
    {g : G | (K ∩ (g • ·) '' L).Nonempty}.Finite := by
  classical
  have : ContinuousConstSMul G E := hG.toContinuousConstSMul
  have hloc : ∀ x ∈ L ×ˢ K, ∃ (U V : Set E), IsOpen U ∧ IsOpen V ∧ x.1 ∈ U ∧ x.2 ∈ V ∧
      {g : G | (V ∩ (g • ·) '' U).Nonempty}.Finite := by
    rintro ⟨e, k⟩ _
    by_cases hpek : p e = p k
    · obtain ⟨g₀, hg₀⟩ := hG.apply_eq_iff_mem_orbit.mp hpek.symm
      obtain ⟨W, hW_nhds, hW_disj⟩ := hG.disjoint e
      obtain ⟨U, hU_sub, hU_open, heU⟩ := mem_nhds_iff.mp hW_nhds
      let V : Set E := (g₀ • ·) '' U
      have hV_open : IsOpen V := (Homeomorph.smul g₀).isOpenMap U hU_open
      have hkV : k ∈ V := ⟨e, heU, hg₀⟩
      refine ⟨U, V, hU_open, hV_open, heU, hkV, (Set.finite_singleton g₀).subset ?_⟩
      rintro g ⟨y, ⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, hy₂⟩⟩
      have hmem : u₁ ∈ ((g₀⁻¹ * g) • ·) '' W ∩ W := by
        refine ⟨⟨u₂, hU_sub hu₂, ?_⟩, hU_sub hu₁⟩
        have hy₂' : g • u₂ = g₀ • u₁ := hy₂
        change (g₀⁻¹ * g) • u₂ = u₁
        rw [mul_smul, hy₂', inv_smul_smul]
      have h1 : g₀⁻¹ * g = 1 := hW_disj (g₀⁻¹ * g) ⟨u₁, hmem⟩
      exact Set.mem_singleton_iff.mpr (eq_of_inv_mul_eq_one h1).symm
    · obtain ⟨U_B, V_B, hUB_open, hVB_open, heUB, hkVB, hdisj⟩ := t2_separation hpek
      refine ⟨p ⁻¹' U_B, p ⁻¹' V_B, hUB_open.preimage hG.continuous,
        hVB_open.preimage hG.continuous, heUB, hkVB, Set.finite_empty.subset ?_⟩
      rintro g ⟨y, hyV, ⟨u, huU, hye⟩⟩
      rw [← hye] at hyV
      have hpu : p (g • u) ∈ U_B := by simpa [hG.map_smul g] using huU
      exact Set.disjoint_left.mp hdisj hpu hyV
  choose U V hUo hVo heU hkV hfin using fun x : L ×ˢ K ↦ hloc x.val x.property
  have hLK : IsCompact (L ×ˢ K) := hL.prod hK
  have hcov : L ×ˢ K ⊆ ⋃ x : L ×ˢ K, U x ×ˢ V x := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, heU ⟨x, hx⟩, hkV ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := hLK.elim_finite_subcover (fun x : L ×ˢ K ↦ U x ×ˢ V x)
    (fun x ↦ (hUo x).prod (hVo x)) hcov
  refine (t.finite_toSet.biUnion fun x _ ↦ hfin x).subset ?_
  rintro g ⟨y, hyK, ⟨e, heL, hye⟩⟩
  have hyK' : (g • ·) e ∈ K := hye ▸ hyK
  have hmem : (e, (g • ·) e) ∈ L ×ˢ K := ⟨heL, hyK'⟩
  obtain ⟨x, hxt, heUx, hgeVx⟩ := Set.mem_iUnion₂.mp (ht hmem)
  exact Set.mem_iUnion₂.mpr ⟨x, hxt, ⟨(g • ·) e, hgeVx, ⟨e, heUx, rfl⟩⟩⟩

variable [T2Space B] [CWComplex (@Set.univ B)]

private lemma closedCell_preimage_smul (g : G) {m : ℕ}
    (c : let : CWComplex (p ⁻¹' (univ : Set B)) := cwComplexPreimage (univ : Set B) hG.isCoveringMap
      cell (p ⁻¹' (univ : Set B)) m) :
    let : CWComplex (p ⁻¹' (univ : Set B)) := cwComplexPreimage (univ : Set B) hG.isCoveringMap
    let : MulAction G (cell (p ⁻¹' (univ : Set B)) m) := cellPreimageMulAction (univ : Set B) hG m
    closedCell (C := p ⁻¹' (univ : Set B)) m (g • c) =
      (g • ·) '' closedCell (C := p ⁻¹' (univ : Set B)) m c := by
  let : CWComplex (p ⁻¹' (univ : Set B)) := cwComplexPreimage (univ : Set B) hG.isCoveringMap
  let : MulAction G (cell (p ⁻¹' (univ : Set B)) m) := cellPreimageMulAction (univ : Set B) hG m
  ext y
  simp only [closedCell, Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨map m c x, ⟨x, hx, rfl⟩, (map_smul_cellPreimage (univ : Set B) hG g c x).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, map_smul_cellPreimage (univ : Set B) hG g c x⟩

/-- A cofinite subcomplex of the lifted CW complex `p ⁻¹' univ`: a subcomplex omitting only
finitely many cells in each dimension. Ordered by reverse inclusion so that shrinking the
subcomplex increases the relative cohomology. -/
structure CofiniteSubcomplex where
  /-- The underlying CW subcomplex of `p ⁻¹' univ`. -/
  sub : @RelCWComplex.Subcomplex E _ (p ⁻¹' (univ : Set B)) ∅
    (@CWComplex.instRelCWComplex E _ (p ⁻¹' (univ : Set B))
      (cwComplexPreimage (univ : Set B) hG.isCoveringMap))
  /-- Only finitely many cells in each dimension lie outside `sub`. -/
  finite_compl : ∀ m : ℕ, (@RelCWComplex.Subcomplex.I E _ (p ⁻¹' (univ : Set B)) ∅
    (@CWComplex.instRelCWComplex E _ (p ⁻¹' (univ : Set B))
      (cwComplexPreimage (univ : Set B) hG.isCoveringMap)) sub m)ᶜ.Finite

attribute [local instance] Classical.decPred

/-- The intersection of two cofinite subcomplexes is a cofinite subcomplex. -/
def cofiniteInter (Y₁ Y₂ : hG.CofiniteSubcomplex) : hG.CofiniteSubcomplex :=
  let : CWComplex (p ⁻¹' (univ : Set B)) := cwComplexPreimage (univ : Set B) hG.isCoveringMap
  have := hG.isCoveringMap.t2Space
  { sub :=
      { carrier := (Y₁.sub : Set E) ∩ (Y₂.sub : Set E)
        I := fun m ↦ Y₁.sub.I m ∩ Y₂.sub.I m
        closed' := Y₁.sub.closed.inter Y₂.sub.closed
        union' := by
          rw [empty_union]
          refine Set.Subset.antisymm ?_ ?_
          · refine Set.iUnion₂_subset fun m j ↦ Set.subset_inter ?_ ?_
            · exact Y₁.sub.openCell_subset_of_mem j.property.1
            · exact Y₂.sub.openCell_subset_of_mem j.property.2
          · rintro x ⟨hx₁, hx₂⟩
            have hx₁' : x ∈ ⋃ (m : ℕ) (j : Y₁.sub.I m), openCell m j.val := by
              have h := Y₁.sub.union
              rw [empty_union] at h
              rwa [h]
            have hx₂' : x ∈ ⋃ (m : ℕ) (j : Y₂.sub.I m), openCell m j.val := by
              have h := Y₂.sub.union
              rw [empty_union] at h
              rwa [h]
            obtain ⟨m₁, j₁, hj₁⟩ := Set.mem_iUnion₂.mp hx₁'
            obtain ⟨m₂, j₂, hj₂⟩ := Set.mem_iUnion₂.mp hx₂'
            have hcell : (⟨m₁, j₁.val⟩ : Σ m, cell (p ⁻¹' (univ : Set B)) m) = ⟨m₂, j₂.val⟩ := by
              by_contra hne
              exact Set.disjoint_left.mp (disjoint_openCell_of_ne hne) hj₁ hj₂
            obtain ⟨rfl, hj_eq⟩ := Sigma.mk.inj_iff.mp hcell
            have hj_eq' : j₁.val = j₂.val := eq_of_heq hj_eq
            exact Set.mem_iUnion₂.mpr ⟨m₁, ⟨j₁.val, j₁.property, hj_eq' ▸ j₂.property⟩, hj₁⟩ }
    finite_compl := fun m ↦ by
      rw [Set.compl_inter]
      exact (Y₁.finite_compl m).union (Y₂.finite_compl m) }

instance : PartialOrder (hG.CofiniteSubcomplex) where
  le Y₁ Y₂ := (Y₂.sub : Set E) ⊆ (Y₁.sub : Set E)
  le_refl _ := Subset.rfl
  le_trans _ _ _ h₁₂ h₂₃ := h₂₃.trans h₁₂
  le_antisymm Y₁ Y₂ h₁₂ h₂₁ := by
    cases Y₁
    cases Y₂
    congr 1
    exact SetLike.coe_injective (Subset.antisymm h₂₁ h₁₂)

/-- `Y₁ ≤ hG.cofiniteInter Y₁ Y₂` in the cofinite subcomplex order (reverse inclusion). -/
lemma left_le_cofiniteInter (Y₁ Y₂ : hG.CofiniteSubcomplex) :
    Y₁ ≤ hG.cofiniteInter Y₁ Y₂ :=
  Set.inter_subset_left

/-- `Y₂ ≤ hG.cofiniteInter Y₁ Y₂` in the cofinite subcomplex order (reverse inclusion). -/
lemma right_le_cofiniteInter (Y₁ Y₂ : hG.CofiniteSubcomplex) :
    Y₂ ≤ hG.cofiniteInter Y₁ Y₂ :=
  Set.inter_subset_right

instance : Nonempty (hG.CofiniteSubcomplex) := by
  let : CWComplex (p ⁻¹' (univ : Set B)) := cwComplexPreimage (univ : Set B) hG.isCoveringMap
  have := hG.isCoveringMap.t2Space
  refine ⟨⟨{
    carrier := p ⁻¹' (univ : Set B)
    I := fun _ ↦ Set.univ
    closed' := by simp [isClosed_univ]
    union' := by
      rw [empty_union]
      ext x
      simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
      have hx : x ∈ p ⁻¹' (univ : Set B) := trivial
      rw [← union_iUnion_openCell_eq_complex (C := p ⁻¹' (univ : Set B)), empty_union] at hx
      obtain ⟨m, j, hxj⟩ := Set.mem_iUnion₂.mp hx
      exact ⟨m, ⟨j, trivial⟩, hxj⟩ }, fun _ ↦ by simp⟩⟩

instance : IsFiltered (hG.CofiniteSubcomplex) where
  cocone_objs Y₁ Y₂ := ⟨hG.cofiniteInter Y₁ Y₂, homOfLE Set.inter_subset_left,
    homOfLE Set.inter_subset_right, trivial⟩
  cocone_maps {_ _} _ _ := ⟨_, 𝟙 _, Subsingleton.elim _ _⟩

section FiniteBase

variable [RelCWComplex.Finite (@Set.univ B)]

include hG in
/-- A compact subset of `E` meets only finitely many closed cells of the lifted CW structure on
`p ⁻¹' univ`. -/
lemma finite_setOf_inter_closedCell_nonempty {K : Set E} (hK : IsCompact K) :
    let : CWComplex (p ⁻¹' (univ : Set B)) := cwComplexPreimage (univ : Set B) hG.isCoveringMap
    {c : Σ m, cell (p ⁻¹' (univ : Set B)) m |
      (K ∩ closedCell (C := p ⁻¹' (univ : Set B)) c.1 c.2).Nonempty}.Finite := by
  classical
  let : CWComplex (p ⁻¹' (univ : Set B)) := cwComplexPreimage (univ : Set B) hG.isCoveringMap
  have := hG.isCoveringMap.t2Space
  let : _root_.Finite (Σ m, cell (univ : Set B) m) :=
    RelCWComplex.finite_cells_of_finite (C := (univ : Set B)) (D := ∅)
  let : Fintype (Σ m, cell (univ : Set B) m) := Fintype.ofFinite _
  choose s hs using fun (mi : Σ m, cell (univ : Set B) m) ↦
    exists_cellPreimageEquiv_fst_eq (univ : Set B) hG.isCoveringMap hG.surjective (n := mi.1) mi.2
  have hfin_mi : ∀ mi : Σ m, cell (univ : Set B) m,
      {g : G | (K ∩ (g • ·) ''
        closedCell (C := p ⁻¹' (univ : Set B)) mi.1 (s mi)).Nonempty}.Finite :=
    fun mi ↦ hG.finite_setOf_inter_smul_nonempty isCompact_closedCell hK
  let S_pairs : Set (Σ mi : Σ m, cell (univ : Set B) m, G) :=
    Set.univ.sigma fun mi ↦
      {g : G | (K ∩ (g • ·) '' closedCell (C := p ⁻¹' (univ : Set B)) mi.1 (s mi)).Nonempty}
  have hS_fin : S_pairs.Finite := Set.Finite.sigma Set.finite_univ fun mi _ ↦ hfin_mi mi
  let φ : (Σ mi : Σ m, cell (univ : Set B) m, G) → Σ m, cell (p ⁻¹' (univ : Set B)) m :=
    fun x ↦ ⟨x.1.1, let : MulAction G (cell (p ⁻¹' (univ : Set B)) x.1.1) :=
      cellPreimageMulAction (univ : Set B) hG x.1.1; x.2 • s x.1⟩
  refine (hS_fin.image φ).subset ?_
  rintro ⟨m, c⟩ hc
  obtain ⟨g, hg⟩ := (exists_smul_eq_iff_cellPreimageEquiv_fst_eq (univ : Set B) hG
    (s ⟨m, (cellPreimageEquiv (univ : Set B) hG.isCoveringMap m c).1⟩) c).2 (hs ⟨m, _⟩)
  refine ⟨⟨⟨m, (cellPreimageEquiv (univ : Set B) hG.isCoveringMap m c).1⟩, g⟩, ?_, ?_⟩
  · refine Set.mem_sigma_iff.mpr ⟨Set.mem_univ _, ?_⟩
    change (K ∩ (g • ·) '' closedCell (C := p ⁻¹' (univ : Set B)) m _).Nonempty
    rw [← closedCell_preimage_smul hG g (s ⟨m, _⟩)]
    simpa only [Set.mem_ofPred_eq, hg] using hc
  · simp [φ, hg]

include hG in
private def avoidedCellsAux (K : Set E) (hK : IsCompact K) (d : ℕ) :
    { S : Set (@cell E _ (p ⁻¹' (univ : Set B)) ∅
      (@CWComplex.instRelCWComplex E _ (p ⁻¹' (univ : Set B))
        (cwComplexPreimage (univ : Set B) hG.isCoveringMap)) d) // S.Finite } :=
  let : CWComplex (p ⁻¹' (univ : Set B)) := cwComplexPreimage (univ : Set B) hG.isCoveringMap
  let L_d : Set E := K ∪ ⋃ k : Fin d,
    ⋃ c ∈ (avoidedCellsAux K hK k.val).val,
      closedCell (C := p ⁻¹' (univ : Set B)) k.val c
  have hLd_comp : IsCompact L_d := by
    refine hK.union (isCompact_iUnion fun k ↦ ?_)
    exact (avoidedCellsAux K hK k.val).property.isCompact_biUnion fun c _ ↦ isCompact_closedCell
  ⟨{c | (L_d ∩ closedCell (C := p ⁻¹' (univ : Set B)) d c).Nonempty}, by
    have hfin := hG.finite_setOf_inter_closedCell_nonempty hLd_comp
    let : _root_.Finite {c : Σ m, cell (p ⁻¹' (univ : Set B)) m //
        (L_d ∩ closedCell (C := p ⁻¹' (univ : Set B)) c.1 c.2).Nonempty} :=
      hfin.to_subtype
    let f : {c : cell (p ⁻¹' (univ : Set B)) d //
        (L_d ∩ closedCell (C := p ⁻¹' (univ : Set B)) d c).Nonempty} →
        {c : Σ m, cell (p ⁻¹' (univ : Set B)) m //
          (L_d ∩ closedCell (C := p ⁻¹' (univ : Set B)) c.1 c.2).Nonempty} :=
      fun c ↦ ⟨⟨d, c.val⟩, c.property⟩
    have hf : Function.Injective f := fun a b hab ↦ Subtype.ext <| by
      exact eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val hab)).2
    let : _root_.Finite {c : cell (p ⁻¹' (univ : Set B)) d //
        (L_d ∩ closedCell (C := p ⁻¹' (univ : Set B)) d c).Nonempty} :=
      _root_.Finite.of_injective f hf
    exact Set.toFinite _⟩
termination_by d
decreasing_by all_goals exact k.isLt

include hG in
private lemma mem_avoidedCellsAux_iff {K : Set E} {hK : IsCompact K} {d : ℕ}
    (c : @cell E _ (p ⁻¹' (univ : Set B)) ∅
      (@CWComplex.instRelCWComplex E _ (p ⁻¹' (univ : Set B))
        (cwComplexPreimage (univ : Set B) hG.isCoveringMap)) d) :
    c ∈ (hG.avoidedCellsAux K hK d).val ↔
      let : CWComplex (p ⁻¹' (univ : Set B)) := cwComplexPreimage (univ : Set B) hG.isCoveringMap
      ((K ∪ ⋃ k : Fin d, ⋃ c' ∈ (hG.avoidedCellsAux K hK k.val).val,
        closedCell (C := p ⁻¹' (univ : Set B)) k.val c') ∩
        closedCell (C := p ⁻¹' (univ : Set B)) d c).Nonempty := by
  rw [avoidedCellsAux]
  rfl

/-- Construct a cofinite subcomplex disjoint from a given compact set `K ⊆ E`. -/
def cofiniteSubcomplexOfCompact (K : TopologicalSpace.Compacts E) : hG.CofiniteSubcomplex :=
  let : CWComplex (p ⁻¹' (univ : Set B)) := cwComplexPreimage (univ : Set B) hG.isCoveringMap
  have := hG.isCoveringMap.t2Space
  let S := hG.avoidedCellsAux K.carrier K.isCompact'
  let I : Π m, Set (cell (p ⁻¹' (univ : Set B)) m) := fun m ↦ (S m).valᶜ
  let E_Y : Set E := ⋃ (m : ℕ) (j : I m), openCell (C := p ⁻¹' (univ : Set B)) m j.val
  { sub := RelCWComplex.Subcomplex.mk' (p ⁻¹' (univ : Set B)) E_Y I (fun n i ↦ by
      rw [← cellFrontier_union_openCell_eq_closedCell]
      refine Set.union_subset ?_ (fun x hx ↦ Set.mem_iUnion₂.mpr ⟨n, i, hx⟩)
      intro x hx
      obtain ⟨J, hJ⟩ := CWComplex.cellFrontier_subset_finite_openCell
        (C := p ⁻¹' (univ : Set B)) n i.val
      obtain ⟨k, hkn, hxj₁⟩ := Set.mem_iUnion₂.mp (hJ hx)
      obtain ⟨j, _, hxj⟩ := Set.mem_iUnion₂.mp hxj₁
      have hj_not : j ∉ (S k).val := by
        intro hjS
        apply i.property
        rw [hG.mem_avoidedCellsAux_iff]
        refine ⟨x, Set.mem_union_right _ ?_, cellFrontier_subset_closedCell n i.val hx⟩
        exact Set.mem_iUnion.mpr ⟨⟨k, hkn⟩, Set.mem_iUnion₂.mpr ⟨j, hjS,
          openCell_subset_closedCell k j hxj⟩⟩
      exact Set.mem_iUnion₂.mpr ⟨k, ⟨j, hj_not⟩, hxj⟩) (empty_union E_Y)
    finite_compl := fun m ↦ by
      change ((S m).valᶜ)ᶜ.Finite
      simpa [I] using (S m).property }

lemma cofiniteSubcomplexOfCompact_subset_compl (K : TopologicalSpace.Compacts E) :
    ((hG.cofiniteSubcomplexOfCompact K).sub : Set E) ⊆ (K : Set E)ᶜ := by
  let : CWComplex (p ⁻¹' (univ : Set B)) := cwComplexPreimage (univ : Set B) hG.isCoveringMap
  have := hG.isCoveringMap.t2Space
  intro x hx hxK
  have hx_mem : x ∈ ⋃ (m : ℕ) (j : (hG.cofiniteSubcomplexOfCompact K).sub.I m),
      openCell (C := p ⁻¹' (univ : Set B)) m j.val := by
    have h := (hG.cofiniteSubcomplexOfCompact K).sub.union
    rw [empty_union] at h
    rwa [h]
  obtain ⟨m, j, hxj⟩ := Set.mem_iUnion₂.mp hx_mem
  have hj_not : j.val ∈ (hG.avoidedCellsAux K.carrier K.isCompact' m).valᶜ := j.property
  apply hj_not
  rw [hG.mem_avoidedCellsAux_iff]
  exact ⟨x, Set.mem_union_left _ hxK, openCell_subset_closedCell m j.val hxj⟩

/-- The compact complement of a cofinite subcomplex: union of the closed cells omitted from `Y`. -/
def compactOfCofiniteSubcomplex (Y : hG.CofiniteSubcomplex) : TopologicalSpace.Compacts E :=
  let : CWComplex (p ⁻¹' (univ : Set B)) := cwComplexPreimage (univ : Set B) hG.isCoveringMap
  have := hG.isCoveringMap.t2Space
  have hfin_dim : ∀ᶠ m in Filter.atTop, IsEmpty (cell (p ⁻¹' (univ : Set B)) m) := by
    filter_upwards [FiniteDimensional.eventually_isEmpty_cell (C := (univ : Set B)) (D := ∅)]
      with m hm
    exact (cellPreimageEquiv (univ : Set B) hG.isCoveringMap m).isEmpty_congr.2 inferInstance
  let N := (Filter.eventually_atTop.mp hfin_dim).choose
  ⟨⋃ m ∈ Finset.range N, ⋃ c ∈ (Y.sub.I m)ᶜ, closedCell (C := p ⁻¹' (univ : Set B)) m c,
    (Finset.range N).finite_toSet.isCompact_biUnion fun m _ ↦
      (Y.finite_compl m).isCompact_biUnion fun c _ ↦ isCompact_closedCell⟩

lemma compl_compactOfCofiniteSubcomplex_subset (Y : hG.CofiniteSubcomplex) :
    ((hG.compactOfCofiniteSubcomplex Y : Set E)ᶜ) ⊆ (Y.sub : Set E) := by
  let : CWComplex (p ⁻¹' (univ : Set B)) := cwComplexPreimage (univ : Set B) hG.isCoveringMap
  have := hG.isCoveringMap.t2Space
  have hfin_dim : ∀ᶠ m in Filter.atTop, IsEmpty (cell (p ⁻¹' (univ : Set B)) m) := by
    filter_upwards [FiniteDimensional.eventually_isEmpty_cell (C := (univ : Set B)) (D := ∅)]
      with m hm
    exact (cellPreimageEquiv (univ : Set B) hG.isCoveringMap m).isEmpty_congr.2 inferInstance
  have hN := (Filter.eventually_atTop.mp hfin_dim).choose_spec
  intro x hx
  have hx_univ : x ∈ ⋃ (m : ℕ) (c : cell (p ⁻¹' (univ : Set B)) m), openCell m c := by
    have : x ∈ p ⁻¹' (univ : Set B) := trivial
    rwa [← union_iUnion_openCell_eq_complex (C := p ⁻¹' (univ : Set B)), empty_union] at this
  obtain ⟨m, c, hxc⟩ := Set.mem_iUnion₂.mp hx_univ
  have hm_lt : m < (Filter.eventually_atTop.mp hfin_dim).choose := by
    by_contra hge
    exact (hN m (not_lt.mp hge)).false c
  have hcY : c ∈ Y.sub.I m := by
    by_contra hnc
    apply hx
    exact Set.mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr hm_lt,
      Set.mem_iUnion₂.mpr ⟨c, hnc, openCell_subset_closedCell m c hxc⟩⟩
  exact Y.sub.openCell_subset_of_mem hcY hxc

lemma subset_compactOfCofiniteSubcomplex_ofCompact (K : TopologicalSpace.Compacts E) :
    K ≤ hG.compactOfCofiniteSubcomplex (hG.cofiniteSubcomplexOfCompact K) := by
  let : CWComplex (p ⁻¹' (univ : Set B)) := cwComplexPreimage (univ : Set B) hG.isCoveringMap
  have := hG.isCoveringMap.t2Space
  have hfin_dim : ∀ᶠ m in Filter.atTop, IsEmpty (cell (p ⁻¹' (univ : Set B)) m) := by
    filter_upwards [FiniteDimensional.eventually_isEmpty_cell (C := (univ : Set B)) (D := ∅)]
      with m hm
    exact (cellPreimageEquiv (univ : Set B) hG.isCoveringMap m).isEmpty_congr.2 inferInstance
  have hN := (Filter.eventually_atTop.mp hfin_dim).choose_spec
  intro x hxK
  have hx_univ : x ∈ ⋃ (m : ℕ) (c : cell (p ⁻¹' (univ : Set B)) m), openCell m c := by
    have : x ∈ p ⁻¹' (univ : Set B) := trivial
    rwa [← union_iUnion_openCell_eq_complex (C := p ⁻¹' (univ : Set B)), empty_union] at this
  obtain ⟨m, c, hxc⟩ := Set.mem_iUnion₂.mp hx_univ
  have hm_lt : m < (Filter.eventually_atTop.mp hfin_dim).choose := by
    by_contra hge
    exact (hN m (not_lt.mp hge)).false c
  have hc_not : c ∉ (hG.cofiniteSubcomplexOfCompact K).sub.I m := by
    intro hcY
    exact hG.cofiniteSubcomplexOfCompact_subset_compl K
      ((hG.cofiniteSubcomplexOfCompact K).sub.openCell_subset_of_mem hcY hxc) hxK
  exact Set.mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr hm_lt,
    Set.mem_iUnion₂.mpr ⟨c, hc_not, openCell_subset_closedCell m c hxc⟩⟩

lemma le_cofiniteSubcomplexOfCompact_compactOfCofiniteSubcomplex (Y : hG.CofiniteSubcomplex) :
    Y ≤ hG.cofiniteSubcomplexOfCompact (hG.compactOfCofiniteSubcomplex Y) :=
  (hG.cofiniteSubcomplexOfCompact_subset_compl (hG.compactOfCofiniteSubcomplex Y)).trans
    (hG.compl_compactOfCofiniteSubcomplex_subset Y)

end FiniteBase

variable (R : Type w) [CommRing R]

private lemma singularCohomologyMap_ofSubset_trans {X : TopCat.{w}} {S₁ S₂ S₃ : Set X}
    (h₁₂ : Set.MapsTo (𝟙 X) S₂ S₁) (h₂₃ : Set.MapsTo (𝟙 X) S₃ S₂) (i : ℕ) :
    TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
        (TopPair.ofSubsetMap (𝟙 X) h₁₂) i ≫
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X) h₂₃) i =
      TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (𝟙 X) (fun _ hx ↦ h₁₂ (h₂₃ hx))) i :=
  (TopPair.singularCohomologyMap_comp (TopPair.ofSubsetMap (𝟙 X) h₂₃)
    (TopPair.ofSubsetMap (𝟙 X) h₁₂) i).symm.trans
    (congrArg (TopPair.singularCohomologyMap · i)
      (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.id_comp _)))

lemma mapsTo_id_cofiniteSubcomplex {Y₁ Y₂ : hG.CofiniteSubcomplex} (h : Y₁ ≤ Y₂) :
    Set.MapsTo (𝟙 (TopCat.of E)) (Y₂.sub : Set E) (Y₁.sub : Set E) :=
  fun _ hx ↦ h hx

/-- The pairs `(E, Y)` for cofinite subcomplexes `Y` of `E`, as a functor into `TopPairᵒᵖ`. -/
@[expose, simps]
def cofiniteSubcomplexPair : hG.CofiniteSubcomplex ⥤ TopPair.{w}ᵒᵖ where
  obj Y := op (TopPair.ofSubset (X := TopCat.of E) (Y.sub : Set E))
  map h := (TopPair.ofSubsetMap (𝟙 (TopCat.of E)) (mapsTo_id_cofiniteSubcomplex hG h.le)).op
  map_id _ := Quiver.Hom.unop_inj (TopPair.ofSubsetMap_id _)
  map_comp _ _ := Quiver.Hom.unop_inj
    (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.id_comp _)).symm

/-- The diagram `Y ↦ H^i(E, Y; R)` over cofinite subcomplexes `Y`. -/
abbrev cofiniteCohomologyDiagram (i : ℕ) : hG.CofiniteSubcomplex ⥤ ModuleCat.{w} R :=
  hG.cofiniteSubcomplexPair ⋙ TopPair.singularCohomologyFunctor (ModuleCat.of R R) R
    (ModuleCat.of R R) i

private def cofiniteι (i : ℕ) (Y : hG.CofiniteSubcomplex) :
    (TopPair.ofSubset (X := TopCat.of E) (Y.sub : Set E)).singularCohomology
        (ModuleCat.of R R) R (ModuleCat.of R R) i ⟶
      colimit (hG.cofiniteCohomologyDiagram R i) :=
  colimit.ι (hG.cofiniteCohomologyDiagram R i) Y

private lemma singularCohomologyMap_comp_cofiniteι (i : ℕ) {Y₁ Y₂ : hG.CofiniteSubcomplex}
    (h : Y₁ ≤ Y₂) :
    TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
        (TopPair.ofSubsetMap (𝟙 (TopCat.of E)) (mapsTo_id_cofiniteSubcomplex hG h)) i ≫
      cofiniteι hG R i Y₂ = cofiniteι hG R i Y₁ :=
  colimit.w (hG.cofiniteCohomologyDiagram R i) (homOfLE h)

section FiniteBaseCohom

variable [RelCWComplex.Finite (@Set.univ B)]

private lemma mapsTo_cofiniteSubcomplexOfCompact_subset_compl
    (K : TopologicalSpace.Compacts (TopCat.of E)) :
    Set.MapsTo (𝟙 (TopCat.of E)) (hG.cofiniteSubcomplexOfCompact K).sub (K : Set E)ᶜ :=
  fun _ hx ↦ hG.cofiniteSubcomplexOfCompact_subset_compl K hx

private lemma mapsTo_compl_compactOfCofiniteSubcomplex_subset (Y : hG.CofiniteSubcomplex) :
    Set.MapsTo (𝟙 (TopCat.of E)) (hG.compactOfCofiniteSubcomplex Y : Set E)ᶜ Y.sub :=
  fun _ hx ↦ hG.compl_compactOfCofiniteSubcomplex_subset Y hx

private lemma compactSupportToColimitCofinite_compat (i : ℕ)
    (K L : TopologicalSpace.Compacts (TopCat.of E)) (hKL : K ≤ L) :
    TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
        (TopPair.ofSubsetMap (𝟙 (TopCat.of E)) (TopCat.mapsTo_id_compl_compacts hKL)) i ≫
      (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
        (TopPair.ofSubsetMap (𝟙 (TopCat.of E))
          (mapsTo_cofiniteSubcomplexOfCompact_subset_compl hG L)) i ≫
        cofiniteι hG R i (hG.cofiniteSubcomplexOfCompact L)) =
      TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
        (TopPair.ofSubsetMap (𝟙 (TopCat.of E))
          (mapsTo_cofiniteSubcomplexOfCompact_subset_compl hG K)) i ≫
        cofiniteι hG R i (hG.cofiniteSubcomplexOfCompact K) := by
  let YKL := hG.cofiniteInter (hG.cofiniteSubcomplexOfCompact K)
    (hG.cofiniteSubcomplexOfCompact L)
  have hK_le : hG.cofiniteSubcomplexOfCompact K ≤ YKL := Set.inter_subset_left
  have hL_le : hG.cofiniteSubcomplexOfCompact L ≤ YKL := Set.inter_subset_right
  rw [← singularCohomologyMap_comp_cofiniteι hG R i hL_le,
    ← singularCohomologyMap_comp_cofiniteι hG R i hK_le,
    ← Category.assoc, ← Category.assoc, ← Category.assoc]
  congr 1
  have h1 := singularCohomologyMap_ofSubset_trans R (TopCat.mapsTo_id_compl_compacts hKL)
    (mapsTo_cofiniteSubcomplexOfCompact_subset_compl hG L) i
  have h2 := singularCohomologyMap_ofSubset_trans R
    (fun _ hx ↦ TopCat.mapsTo_id_compl_compacts hKL
      (mapsTo_cofiniteSubcomplexOfCompact_subset_compl hG L hx))
    (mapsTo_id_cofiniteSubcomplex hG hL_le) i
  have h3 := singularCohomologyMap_ofSubset_trans R
    (mapsTo_cofiniteSubcomplexOfCompact_subset_compl hG K)
    (mapsTo_id_cofiniteSubcomplex hG hK_le) i
  rw [h1, h2, h3]

private def compactSupportToColimitCofinite (i : ℕ) :
    (TopCat.of E).compactSupportCohomology (ModuleCat.of R R) R (ModuleCat.of R R) i ⟶
      colimit (hG.cofiniteCohomologyDiagram R i) :=
  TopCat.compactSupportCohomologyDesc
    (fun K ↦
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of E))
        (mapsTo_cofiniteSubcomplexOfCompact_subset_compl hG K)) i ≫
        cofiniteι hG R i (hG.cofiniteSubcomplexOfCompact K))
    (fun K L hKL ↦ compactSupportToColimitCofinite_compat hG R i K L hKL)

private lemma colimitCofiniteToCompactSupport_naturality (i : ℕ)
    {Y₁ Y₂ : hG.CofiniteSubcomplex} (h : Y₁ ⟶ Y₂) :
    (hG.cofiniteCohomologyDiagram R i).map h ≫
      (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
        (TopPair.ofSubsetMap (𝟙 (TopCat.of E))
          (mapsTo_compl_compactOfCofiniteSubcomplex_subset hG Y₂)) i ≫
        TopCat.compactSupportCohomologyι (X := TopCat.of E) i
          (hG.compactOfCofiniteSubcomplex Y₂)) =
      (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
        (TopPair.ofSubsetMap (𝟙 (TopCat.of E))
          (mapsTo_compl_compactOfCofiniteSubcomplex_subset hG Y₁)) i ≫
        TopCat.compactSupportCohomologyι (X := TopCat.of E) i
          (hG.compactOfCofiniteSubcomplex Y₁)) ≫
      𝟙 ((TopCat.of E).compactSupportCohomology (ModuleCat.of R R) R (ModuleCat.of R R) i) := by
  let K := hG.compactOfCofiniteSubcomplex Y₁ ⊔ hG.compactOfCofiniteSubcomplex Y₂
  have hK1 : hG.compactOfCofiniteSubcomplex Y₁ ≤ K := le_sup_left
  have hK2 : hG.compactOfCofiniteSubcomplex Y₂ ≤ K := le_sup_right
  have h1 := singularCohomologyMap_ofSubset_trans R
    (mapsTo_compl_compactOfCofiniteSubcomplex_subset hG Y₂)
    (TopCat.mapsTo_id_compl_compacts hK2) i
  have h2 := singularCohomologyMap_ofSubset_trans R
    (mapsTo_id_cofiniteSubcomplex hG h.le)
    (fun _ hx ↦ mapsTo_compl_compactOfCofiniteSubcomplex_subset hG Y₂
      (TopCat.mapsTo_id_compl_compacts hK2 hx)) i
  have h3 := singularCohomologyMap_ofSubset_trans R
    (mapsTo_compl_compactOfCofiniteSubcomplex_subset hG Y₁)
    (TopCat.mapsTo_id_compl_compacts hK1) i
  have hmaps :
      TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
          (TopPair.ofSubsetMap (𝟙 (TopCat.of E)) (mapsTo_id_cofiniteSubcomplex hG h.le)) i ≫
        (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
          (TopPair.ofSubsetMap (𝟙 (TopCat.of E))
            (mapsTo_compl_compactOfCofiniteSubcomplex_subset hG Y₂)) i ≫
          TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
            (TopPair.ofSubsetMap (𝟙 (TopCat.of E)) (TopCat.mapsTo_id_compl_compacts hK2)) i) =
      TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
          (TopPair.ofSubsetMap (𝟙 (TopCat.of E))
            (mapsTo_compl_compactOfCofiniteSubcomplex_subset hG Y₁)) i ≫
        TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
          (TopPair.ofSubsetMap (𝟙 (TopCat.of E)) (TopCat.mapsTo_id_compl_compacts hK1)) i := by
    rw [h1, h2, h3]
  have hfull :
      TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
          (TopPair.ofSubsetMap (𝟙 (TopCat.of E)) (mapsTo_id_cofiniteSubcomplex hG h.le)) i ≫
        (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
          (TopPair.ofSubsetMap (𝟙 (TopCat.of E))
            (mapsTo_compl_compactOfCofiniteSubcomplex_subset hG Y₂)) i ≫
          TopCat.compactSupportCohomologyι (X := TopCat.of E) i
            (hG.compactOfCofiniteSubcomplex Y₂)) =
      (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
          (TopPair.ofSubsetMap (𝟙 (TopCat.of E))
            (mapsTo_compl_compactOfCofiniteSubcomplex_subset hG Y₁)) i ≫
          TopCat.compactSupportCohomologyι (X := TopCat.of E) i
            (hG.compactOfCofiniteSubcomplex Y₁)) ≫
        𝟙 ((TopCat.of E).compactSupportCohomology (ModuleCat.of R R) R (ModuleCat.of R R) i) := by
    rw [Category.comp_id,
      ← TopCat.singularCohomologyMap_comp_compactSupportCohomologyι (X := TopCat.of E) i hK1,
      ← TopCat.singularCohomologyMap_comp_compactSupportCohomologyι (X := TopCat.of E) i hK2]
    simp only [← Category.assoc] at hmaps ⊢
    rw [hmaps]
  exact hfull

private def colimitCofiniteToCompactSupport (i : ℕ) :
    colimit (hG.cofiniteCohomologyDiagram R i) ⟶
      (TopCat.of E).compactSupportCohomology (ModuleCat.of R R) R (ModuleCat.of R R) i :=
  colimit.desc (hG.cofiniteCohomologyDiagram R i)
    { pt := (TopCat.of E).compactSupportCohomology (ModuleCat.of R R) R (ModuleCat.of R R) i
      ι :=
        { app := fun Y ↦
            TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of E))
              (mapsTo_compl_compactOfCofiniteSubcomplex_subset hG Y)) i ≫
              TopCat.compactSupportCohomologyι (X := TopCat.of E) i
                (hG.compactOfCofiniteSubcomplex Y)
          naturality := fun _ _ h ↦ colimitCofiniteToCompactSupport_naturality hG R i h } }

private lemma compactSupportToColimitCofinite_comp_inv (i : ℕ) :
    compactSupportToColimitCofinite hG R i ≫ colimitCofiniteToCompactSupport hG R i = 𝟙 _ := by
  apply TopCat.compactSupportCohomology_hom_ext
  intro K
  rw [Category.comp_id]
  unfold compactSupportToColimitCofinite colimitCofiniteToCompactSupport
  rw [TopCat.compactSupportCohomologyι_desc_assoc, Category.assoc]
  have hdesc :
      cofiniteι hG R i (hG.cofiniteSubcomplexOfCompact K) ≫
        colimit.desc (hG.cofiniteCohomologyDiagram R i)
          { pt := (TopCat.of E).compactSupportCohomology (ModuleCat.of R R) R (ModuleCat.of R R) i
            ι :=
              { app := fun Y ↦
                  TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of E))
                    (mapsTo_compl_compactOfCofiniteSubcomplex_subset hG Y)) i ≫
                    TopCat.compactSupportCohomologyι (X := TopCat.of E) i
                      (hG.compactOfCofiniteSubcomplex Y)
                naturality := fun _ _ h ↦ colimitCofiniteToCompactSupport_naturality hG R i h } } =
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of E))
        (mapsTo_compl_compactOfCofiniteSubcomplex_subset hG
          (hG.cofiniteSubcomplexOfCompact K))) i ≫
        TopCat.compactSupportCohomologyι (X := TopCat.of E) i
          (hG.compactOfCofiniteSubcomplex (hG.cofiniteSubcomplexOfCompact K)) :=
    colimit.ι_desc _ _
  rw [hdesc, ← Category.assoc]
  have h1 := singularCohomologyMap_ofSubset_trans R
    (mapsTo_cofiniteSubcomplexOfCompact_subset_compl hG K)
    (mapsTo_compl_compactOfCofiniteSubcomplex_subset hG (hG.cofiniteSubcomplexOfCompact K)) i
  rw [h1]
  exact TopCat.singularCohomologyMap_comp_compactSupportCohomologyι (X := TopCat.of E)
    i (hG.subset_compactOfCofiniteSubcomplex_ofCompact K)

private lemma colimitCofiniteToCompactSupport_comp_hom (i : ℕ) :
    colimitCofiniteToCompactSupport hG R i ≫ compactSupportToColimitCofinite hG R i = 𝟙 _ := by
  apply colimit.hom_ext
  intro Y
  rw [Category.comp_id]
  unfold colimitCofiniteToCompactSupport compactSupportToColimitCofinite
  rw [colimit.ι_desc_assoc]
  dsimp only [colimitCofiniteToCompactSupport]
  have hdesc :
      TopCat.compactSupportCohomologyι (X := TopCat.of E) i (hG.compactOfCofiniteSubcomplex Y) ≫
        TopCat.compactSupportCohomologyDesc
          (fun K ↦
            TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of E))
              (mapsTo_cofiniteSubcomplexOfCompact_subset_compl hG K)) i ≫
              cofiniteι hG R i (hG.cofiniteSubcomplexOfCompact K))
          (fun K L hKL ↦ compactSupportToColimitCofinite_compat hG R i K L hKL) =
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of E))
        (mapsTo_cofiniteSubcomplexOfCompact_subset_compl hG
          (hG.compactOfCofiniteSubcomplex Y))) i ≫
        cofiniteι hG R i
          (hG.cofiniteSubcomplexOfCompact (hG.compactOfCofiniteSubcomplex Y)) :=
    TopCat.compactSupportCohomologyι_desc _ _ _
  have h1 := singularCohomologyMap_ofSubset_trans R
    (mapsTo_compl_compactOfCofiniteSubcomplex_subset hG Y)
    (mapsTo_cofiniteSubcomplexOfCompact_subset_compl hG (hG.compactOfCofiniteSubcomplex Y)) i
  have hgoal :
      (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
          (TopPair.ofSubsetMap (𝟙 (TopCat.of E))
            (mapsTo_compl_compactOfCofiniteSubcomplex_subset hG Y)) i ≫
        TopCat.compactSupportCohomologyι (X := TopCat.of E) i
          (hG.compactOfCofiniteSubcomplex Y)) ≫
      TopCat.compactSupportCohomologyDesc
        (fun K ↦
          TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of E))
            (mapsTo_cofiniteSubcomplexOfCompact_subset_compl hG K)) i ≫
            cofiniteι hG R i (hG.cofiniteSubcomplexOfCompact K))
        (fun K L hKL ↦ compactSupportToColimitCofinite_compat hG R i K L hKL) =
      cofiniteι hG R i Y := by
    rw [Category.assoc, hdesc, ← Category.assoc, h1]
    exact singularCohomologyMap_comp_cofiniteι hG R i
      (hG.le_cofiniteSubcomplexOfCompact_compactOfCofiniteSubcomplex Y)
  exact hgoal

/-- `H^i_c(E; R)` is canonically isomorphic to the colimit `colim_Y H^i(E, Y; R)` over cofinite
subcomplexes `Y`. -/
def compactSupportCohomologyIsoColimitCofinite (i : ℕ) :
    (TopCat.of E).compactSupportCohomology (ModuleCat.of R R) R (ModuleCat.of R R) i ≅
      colimit (hG.cofiniteCohomologyDiagram R i) where
  hom := compactSupportToColimitCofinite hG R i
  inv := colimitCofiniteToCompactSupport hG R i
  hom_inv_id := compactSupportToColimitCofinite_comp_inv hG R i
  inv_hom_id := colimitCofiniteToCompactSupport_comp_hom hG R i

end FiniteBaseCohom

end CofiniteSubcomplex

end IsQuotientCoveringMap
