module

public import PaperLib.Dynamics.SymbolicDynamics.Subshift
public import PaperLib.Dynamics.Topological.SubsystemGenericity
public import PaperLib.Dynamics.TopologicalAnosovRigidity.Shadowing.Basic

import Mathlib.Topology.Order
import Mathlib.Topology.Separation.Regular

/-!
# Expansivity, Symbolic Realization, and Zero-Dimensionality

This module develops the interaction between two-sided expansivity, total disconnectedness,
symbolic shift realizations, and continua on compact metric spaces:

1. **Symbolic realization of zero-dimensional expansive homeomorphisms**:
   `Dynamics.exists_homeomorph_subshift_of_totallyDisconnected_isTwoSidedExpansive` proves that
   every two-sided expansive homeomorphism on a compact metric totally disconnected space is
   topologically conjugate to a two-sided subshift over a finite alphabet.
2. **Finite-fiber criterion for total disconnectedness**:
   `Dynamics.isTotallyDisconnected_of_continuous_finite_fibers` proves that any $T_1$ space
   admitting a continuous finite-to-one map into a totally disconnected space is totally
   disconnected.
3. **Boundary bumping, Vietoris closedness of continua, and Mañé's expansive-continuum lemma**:
   `Dynamics.isClosed_setOf_isConnected_nonemptyCompacts` and
   `Dynamics.exists_mem_sdiff_connectedComponentIn` provide the compact-Hausdorff Vietoris and
   boundary-bumping infrastructure used to show
   `Dynamics.isMinimalSubset_univ_symm_iff` and
   `Dynamics.isTotallyDisconnected_of_isMinimal_isTwoSidedExpansive_exists_finite_fiber`: a
   minimal two-sided expansive homeomorphism on a compact metric space admitting a continuous map
   to a totally disconnected space with at least one nonempty finite fiber must act on a totally
   disconnected space.

## Main declarations

- `Dynamics.exists_homeomorph_subshift_of_totallyDisconnected_isTwoSidedExpansive`: topological
  conjugacy of any compact metric totally disconnected two-sided expansive homeomorphism to a
  finite-alphabet two-sided subshift.
- `Dynamics.isTotallyDisconnected_of_continuous_finite_fibers`: total disconnectedness of a $T_1$
  space with a continuous finite-to-one map into a totally disconnected space.
- `Dynamics.isClosed_setOf_isConnected_nonemptyCompacts`: closedness of the locus of connected
  compacta in `TopologicalSpace.NonemptyCompacts Y`.
- `Dynamics.exists_mem_sdiff_connectedComponentIn`: boundary-bumping theorem in compact Hausdorff
  spaces.
- `Dynamics.isMinimalSubset_univ_symm_iff`: equivalence of global minimality of `f` and `f.symm` on
  compact Hausdorff spaces.
- `Dynamics.isTotallyDisconnected_of_isMinimal_isTwoSidedExpansive_exists_finite_fiber`: minimal
  two-sided expansive homeomorphisms with a continuous map to a totally disconnected space having
  a nonempty finite fiber are totally disconnected.
-/

@[expose] public section

namespace Dynamics

open Set Function Filter TopologicalSpace SymbolicDynamics.FullShift
open scoped Topology

/-! ### 1. Symbolic realization of zero-dimensional two-sided expansive homeomorphisms -/

section SymbolicRealization

/-- Every two-sided expansive homeomorphism on a compact metric totally disconnected space is
topologically conjugate to a two-sided subshift `(Z, Z.restrictShift 1)` over a finite alphabet
`Fin k`. -/
theorem exists_homeomorph_subshift_of_totallyDisconnected_isTwoSidedExpansive
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [TotallyDisconnectedSpace Y]
    {f : Y ≃ₜ Y} (hf : IsTwoSidedExpansive f) :
    ∃ (k : ℕ) (Z : Subshift (Fin k) ℤ) (φ : Y ≃ₜ Z),
      Function.Semiconj φ f (Z.restrictShift 1) := by
  classical
  obtain ⟨c, hfc⟩ := hf
  obtain ⟨k, C, hC_clopen, hC_disj, hC_cover, hC_diam⟩ :=
    exists_clopen_partition_diam_lt (Y := Y) hfc.1
  have hex : ∀ (y : Y) (n : ℤ), ∃ i : Fin k, (f ^ n) y ∈ C i := fun y n ↦
    mem_iUnion.mp (hC_cover.symm ▸ mem_univ ((f ^ n) y))
  let code : Y → (ℤ → Fin k) := fun y n ↦ (hex y n).choose
  have hcode_mem : ∀ (y : Y) (n : ℤ), (f ^ n) y ∈ C (code y n) := fun y n ↦
    (hex y n).choose_spec
  have hcode_eq_iff : ∀ (y : Y) (n : ℤ) (i : Fin k), code y n = i ↔ (f ^ n) y ∈ C i :=
    fun y n i ↦ by
      constructor
      · rintro rfl
        exact hcode_mem y n
      · intro hi
        by_contra hne
        exact (hC_disj hne).le_bot ⟨hcode_mem y n, hi⟩
  have hcode_cont : Continuous code := by
    refine continuous_pi fun n ↦ continuous_discrete_rng.mpr fun i ↦ ?_
    have hpre : (fun y : Y ↦ code y n) ⁻¹' {i} = ⇑(f ^ n) ⁻¹' C i := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, hcode_eq_iff]
    rw [hpre]
    exact (hC_clopen i).isOpen.preimage (f ^ n).continuous
  have hcode_inj : Injective code := fun x y hxy ↦
    hfc.2 fun n ↦ by
      have hxn : (f ^ n) x ∈ C (code x n) := hcode_mem x n
      have hyn : (f ^ n) y ∈ C (code x n) := by
        rw [hxy]
        exact hcode_mem y n
      exact (hC_diam (code x n) _ hxn _ hyn).le
  have hcode_shift : ∀ (m : ℤ) (y : Y), shift m (code y) = code ((f ^ m) y) := fun m y ↦ by
    funext n
    change code y (m + n) = code ((f ^ m) y) n
    rw [hcode_eq_iff, add_comm m n, homeomorph_zpow_add_apply]
    exact hcode_mem ((f ^ m) y) n
  let Z : Subshift (Fin k) ℤ :=
    { carrier := Set.range code
      isClosed := (isCompact_range hcode_cont).isClosed
      mapsTo := fun m _ ⟨y, hy⟩ ↦ by
        refine ⟨(f ^ m) y, ?_⟩
        rw [← hy, hcode_shift] }
  let toZ : Y → Z := fun y ↦ ⟨code y, mem_range_self y⟩
  have htoZ_cont : Continuous toZ := hcode_cont.subtype_mk _
  have htoZ_bij : Bijective toZ := by
    refine ⟨fun x y hxy ↦ hcode_inj (congrArg Subtype.val hxy), fun ⟨z, y, hy⟩ ↦ ?_⟩
    exact ⟨y, Subtype.ext hy⟩
  let φ : Y ≃ₜ Z := htoZ_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective toZ htoZ_bij)
  refine ⟨k, Z, φ, fun y ↦ Subtype.ext ?_⟩
  change code (f y) = shift (1 : ℤ) (code y)
  simpa only [zpow_one] using (hcode_shift 1 y).symm

end SymbolicRealization

/-! ### 2. Finite-fiber criterion for total disconnectedness -/

section FiniteFibers

private lemma isPreconnected_subsingleton_of_finite {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    {C : Set Y} (hC : IsPreconnected C) (hfin : C.Finite) : C.Subsingleton := by
  intro x hx y hy
  by_contra hne
  have hcl_x : IsClosed ({x} : Set Y) := isClosed_singleton
  have hcl_rest : IsClosed (C \ {x}) := (hfin.subset sdiff_subset).isClosed
  have hcov : C ⊆ {x} ∪ (C \ {x}) := fun z hz ↦ by
    by_cases hzx : z = x
    · exact Or.inl hzx
    · exact Or.inr ⟨hz, hzx⟩
  have hdisj : C ∩ ({x} ∩ (C \ {x})) = ∅ := by
    ext z
    simp only [mem_inter_iff, mem_singleton_iff, Set.mem_sdiff, mem_empty_iff_false, iff_false,
      not_and]
    intro _ hzx _ hzx'
    exact hzx' hzx
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hC {x} (C \ {x}) hcl_x hcl_rest hcov
    hdisj with hsub1 | hsub2
  · exact hne (mem_singleton_iff.mp (hsub1 hy)).symm
  · exact (hsub2 hx).2 rfl

/-- Any $T_1$ space admitting a continuous finite-to-one map into a totally disconnected space is
totally disconnected. -/
theorem isTotallyDisconnected_of_continuous_finite_fibers
    {Y Z : Type*} [TopologicalSpace Y] [T1Space Y]
    [TopologicalSpace Z] [TotallyDisconnectedSpace Z]
    {π : Y → Z} (hπ : Continuous π) (hfin : ∀ z : Z, (π ⁻¹' {z}).Finite) :
    TotallyDisconnectedSpace Y := by
  refine ⟨fun C _ hC ↦ ?_⟩
  rcases C.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact subsingleton_empty
  · have himg_sub : (π '' C).Subsingleton :=
      TotallyDisconnectedSpace.isTotallyDisconnected_univ (π '' C) (subset_univ _)
        (hC.image π hπ.continuousOn)
    have hC_sub : C ⊆ π ⁻¹' {π x} := fun y hy ↦
      mem_singleton_iff.mpr (himg_sub (mem_image_of_mem π hy) (mem_image_of_mem π hx))
    exact isPreconnected_subsingleton_of_finite hC ((hfin (π x)).subset hC_sub)

end FiniteFibers

/-! ### 3. Vietoris closedness of continua, boundary bumping, and Mañé's lemma -/

section ContinuaAndMane

/-- In a compact Hausdorff space, the locus of connected compacta is closed in the Vietoris
hyperspace `NonemptyCompacts Y`. -/
theorem isClosed_setOf_isConnected_nonemptyCompacts {Y : Type*}
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] :
    IsClosed {K : NonemptyCompacts Y | IsConnected (K : Set Y)} := by
  rw [← isOpen_compl_iff]
  refine isOpen_iff_forall_mem_open.mpr fun K hK ↦ ?_
  have hnot_pre : ¬ IsPreconnected (K : Set Y) := fun hpre ↦ hK ⟨K.nonempty, hpre⟩
  rw [isPreconnected_iff_subset_of_disjoint_closed] at hnot_pre
  push Not at hnot_pre
  obtain ⟨A, B, hA, hB, hKAB, hdisj, hnotA, hnotB⟩ := hnot_pre
  have hK1_cl : IsClosed ((K : Set Y) ∩ A) := K.isCompact.isClosed.inter hA
  have hK2_cl : IsClosed ((K : Set Y) ∩ B) := K.isCompact.isClosed.inter hB
  have hK12_disj : Disjoint ((K : Set Y) ∩ A) ((K : Set Y) ∩ B) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact (Set.not_nonempty_iff_eq_empty.mpr hdisj) ⟨x, hx1.1, hx1.2, hx2.2⟩
  obtain ⟨U, V, hUo, hVo, hK1U, hK2V, hUV⟩ := normal_separation hK1_cl hK2_cl hK12_disj
  let W : Set (NonemptyCompacts Y) :=
    {L | (L : Set Y) ⊆ U ∪ V} ∩
      {L | ((L : Set Y) ∩ U).Nonempty} ∩
      {L | ((L : Set Y) ∩ V).Nonempty}
  refine ⟨W, fun L hLW hLconn ↦ ?_, ?_, ?_⟩
  · have hhit := hLconn.isPreconnected U V hUo hVo hLW.1.1 hLW.1.2 hLW.2
    rcases hhit with ⟨x, _, hxU, hxV⟩
    exact hUV.le_bot ⟨hxU, hxV⟩
  · exact ((NonemptyCompacts.isOpen_subsets_of_isOpen (hUo.union hVo)).inter
      (NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hUo)).inter
      (NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hVo)
  · refine ⟨⟨fun x hx ↦ ?_, ?_⟩, ?_⟩
    · rcases hKAB hx with hxA | hxB
      · exact Or.inl (hK1U ⟨hx, hxA⟩)
      · exact Or.inr (hK2V ⟨hx, hxB⟩)
    · obtain ⟨x, hxK, hxB⟩ := Set.not_subset.mp hnotB
      have hxA : x ∈ A := (hKAB hxK).resolve_right hxB
      exact ⟨x, hxK, hK1U ⟨hxK, hxA⟩⟩
    · obtain ⟨x, hxK, hxA⟩ := Set.not_subset.mp hnotA
      have hxB : x ∈ B := (hKAB hxK).resolve_left hxA
      exact ⟨x, hxK, hK2V ⟨hxK, hxB⟩⟩

private lemma isClosed_connectedComponentIn_of_isClosed {Y : Type*} [TopologicalSpace Y]
    {F : Set Y} (hF : IsClosed F) (x : Y) : IsClosed (connectedComponentIn F x) := by
  by_cases hx : x ∈ F
  · rw [connectedComponentIn_eq_image hx]
    exact (hF.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed).mp
      isClosed_connectedComponent
  · rw [connectedComponentIn_eq_empty hx]
    exact isClosed_empty

/-- Boundary-bumping theorem in compact Hausdorff spaces: if `K` is a closed connected set,
`U ⊆ F` with `U` open and `F` closed, `x₀ ∈ K ∩ U`, and `¬ (K ⊆ U)`, then the connected component
of `x₀` in `K ∩ F` meets `F \ U`. -/
theorem exists_mem_sdiff_connectedComponentIn {Y : Type*}
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {K U F : Set Y} (hK_cl : IsClosed K) (hK_conn : IsConnected K)
    (hU : IsOpen U) (hF : IsClosed F) (hUF : U ⊆ F)
    {x₀ : Y} (hx₀ : x₀ ∈ K ∩ U) (hnot : ¬ K ⊆ U) :
    (connectedComponentIn (K ∩ F) x₀ ∩ (F \ U)).Nonempty := by
  by_contra hcontra
  have hcomp_sub_U : connectedComponentIn (K ∩ F) x₀ ⊆ U := fun z hz ↦ by
    by_contra hzU
    exact hcontra ⟨z, hz, (connectedComponentIn_subset _ _ hz).2, hzU⟩
  let S : Set Y := K ∩ F
  have hS_cl : IsClosed S := hK_cl.inter hF
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS_cl.isCompact
  let x : S := ⟨x₀, hx₀.1, hUF hx₀.2⟩
  let U_S : Set S := Subtype.val ⁻¹' U
  have hUS_open : IsOpen U_S := hU.preimage continuous_subtypeVal
  have hcc_sub : connectedComponent x ⊆ U_S := fun z hz ↦ by
    have hz' : z.val ∈ connectedComponentIn S x₀ := by
      rw [connectedComponentIn_eq_image (show x₀ ∈ S from ⟨hx₀.1, hUF hx₀.2⟩)]
      exact ⟨z, hz, rfl⟩
    exact hcomp_sub_U hz'
  have hdisj : Disjoint U_Sᶜ (⋂ (W : {W : Set S // IsClopen W ∧ x ∈ W}), (W : Set S)) := by
    rw [← connectedComponent_eq_iInter_isClopen x, Set.disjoint_compl_left_iff_subset]
    exact hcc_sub
  obtain ⟨t, ht⟩ := hUS_open.isClosed_compl.isCompact.elim_finite_subfamily_closed
    (fun W : {W : Set S // IsClopen W ∧ x ∈ W} ↦ (W : Set S)) (fun W ↦ W.property.1.isClosed) hdisj
  let V : Set S := ⋂ W ∈ t, (W : Set S)
  have hV_clopen : IsClopen V := isClopen_biInter_finset fun W _ ↦ W.property.1
  have hxV : x ∈ V := mem_iInter₂.mpr fun W _ ↦ W.property.2
  have hV_sub_US : V ⊆ U_S := fun z hz ↦ by
    by_contra hz'
    exact ht.le_bot ⟨hz', hz⟩
  let A : Set Y := Subtype.val '' V
  have hA_cl : IsClosed A :=
    (hS_cl.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed).mp hV_clopen.isClosed
  have hA_sub_U : A ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact hV_sub_US hz
  obtain ⟨O, hOo, hOV⟩ := isOpen_induced_iff.mp hV_clopen.isOpen
  have hA_eq : A = K ∩ (O ∩ U) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzO : z.val ∈ O := by rwa [← mem_preimage, hOV]
      exact ⟨z.property.1, hzO, hV_sub_US hz⟩
    · rintro ⟨hyK, hyO, hyU⟩
      have hyS : y ∈ S := ⟨hyK, hUF hyU⟩
      have hyV : (⟨y, hyS⟩ : S) ∈ V := by
        rw [← hOV]
        exact hyO
      exact ⟨⟨y, hyS⟩, hyV, rfl⟩
  have hcov : K ⊆ (O ∩ U) ∪ Aᶜ := fun y hy ↦ by
    by_cases hyA : y ∈ A
    · rw [hA_eq] at hyA
      exact Or.inl hyA.2
    · exact Or.inr hyA
  have hhit1 : (K ∩ (O ∩ U)).Nonempty := by
    rw [← hA_eq]
    exact ⟨x₀, ⟨x, hxV, rfl⟩⟩
  have hhit2 : (K ∩ Aᶜ).Nonempty := by
    obtain ⟨y, hyK, hyU⟩ := Set.not_subset.mp hnot
    exact ⟨y, hyK, fun hyA ↦ hyU (hA_sub_U hyA)⟩
  obtain ⟨y, hyK, hyOU, hyAc⟩ :=
    hK_conn.isPreconnected (O ∩ U) Aᶜ (hOo.inter hU) hA_cl.isOpen_compl hcov hhit1 hhit2
  exact hyAc (hA_eq.symm ▸ ⟨hyK, hyOU⟩)

private lemma mem_of_tendsto_nonemptyCompacts {Y : Type*}
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {K : ℕ → NonemptyCompacts Y} {L : NonemptyCompacts Y} {x : ℕ → Y} {x₀ : Y}
    (hK : Tendsto K atTop (𝓝 L)) (hx : Tendsto x atTop (𝓝 x₀))
    (hmem : ∀ n, x n ∈ (K n : Set Y)) : x₀ ∈ (L : Set Y) := by
  by_contra hx₀
  obtain ⟨U, V, hUo, hVo, hx₀U, hLV, hUV⟩ :=
    normal_separation isClosed_singleton L.isCompact.isClosed
      (Set.disjoint_singleton_left.mpr hx₀)
  have h1 : ∀ᶠ n in atTop, x n ∈ U := hx.eventually (hUo.mem_nhds (hx₀U rfl))
  have h2 : ∀ᶠ n in atTop, (K n : Set Y) ⊆ V :=
    hK.eventually ((NonemptyCompacts.isOpen_subsets_of_isOpen hVo).mem_nhds hLV)
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  exact hUV.le_bot ⟨hn1, hn2 (hmem n)⟩

/-- On a compact Hausdorff space, global minimality of a self-homeomorphism `f` is equivalent to
global minimality of its inverse `f.symm`. -/
theorem isMinimalSubset_univ_symm_iff {Y : Type*}
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (f : Y ≃ₜ Y) :
    IsMinimalSubset (⇑f.symm) Set.univ ↔ IsMinimalSubset (⇑f) Set.univ := by
  have hdir : ∀ g : Y ≃ₜ Y, IsMinimalSubset (⇑g) Set.univ →
      IsMinimalSubset (⇑g.symm) Set.univ := fun g hg ↦ by
    refine ⟨hg.nonempty, isClosed_univ, mapsTo_univ _ _, fun K hKsub hKne hKcl hKinv ↦ ?_⟩
    obtain ⟨M, hMK, hMmin⟩ := exists_isMinimalSubset_of_isCompact_isClosed
      hKcl.isCompact hKcl hKne hKinv
    have hMimg : g.symm '' M = M :=
      hMmin.image_eq_of_isCompact g.symm.continuous hMmin.isClosed.isCompact
    have hMinv : MapsTo (⇑g) M M := fun y hy ↦ by
      rw [← hMimg] at hy
      rcases hy with ⟨z, hzM, rfl⟩
      simpa only [Homeomorph.apply_symm_apply] using hzM
    have hMuniv : M = Set.univ :=
      hg.eq_of_subset (subset_univ _) hMmin.nonempty hMmin.isClosed hMinv
    exact Set.eq_univ_of_univ_subset (hMuniv ▸ hMK)
  exact ⟨fun h ↦ by simpa only [Homeomorph.symm_symm] using hdir f.symm h, hdir f⟩

private lemma exists_nontrivial_local_plaque_continuum {Y : Type*}
    [MetricSpace Y] [CompactSpace Y] {c : ℝ} {f : Y ≃ₜ Y}
    (hf : IsTwoSidedExpansiveWith c f) (hnot : ¬ TotallyDisconnectedSpace Y) :
    ∃ (ε : ℝ) (x y : Y) (L : Set Y),
      0 < ε ∧ ε ≤ c ∧ IsClosed L ∧ IsConnected L ∧ x ∈ L ∧ y ∈ L ∧ dist y x = ε ∧
      (L ⊆ localStableSet f ε x ∨ L ⊆ localUnstableSet f ε x) := by
  have hex_pair : ∃ a b : Y, a ≠ b ∧ b ∈ connectedComponent a := by
    by_contra hcontra
    push Not at hcontra
    refine hnot ⟨fun S _ hS a ha b hb ↦ ?_⟩
    by_contra hne
    exact hcontra a b hne (hS.subset_connectedComponent ha hb)
  obtain ⟨a, b, hab, hb_cc⟩ := hex_pair
  let L₀ : Set Y := connectedComponent a
  have hL₀_cl : IsClosed L₀ := isClosed_connectedComponent
  have hL₀_conn : IsConnected L₀ := isConnected_connectedComponent
  have haL₀ : a ∈ L₀ := mem_connectedComponent
  let ε : ℝ := min (c / 2) (dist b a / 2)
  have hba_pos : 0 < dist b a := dist_pos.mpr hab.symm
  have hε_pos : 0 < ε := lt_min (half_pos hf.1) (half_pos hba_pos)
  have hε_le : ε ≤ c := (min_le_left _ _).trans (by linarith [hf.1])
  have hε_lt_ba : ε < dist b a := (min_le_right _ _).trans_lt (half_lt_self hba_pos)
  let F : ℕ → Set Y := fun n ↦
    ⋂ j ∈ Finset.range (n + 1), ⇑(f ^ (j : ℤ)) ⁻¹' Metric.closedBall ((f ^ (j : ℤ)) a) ε
  let U : ℕ → Set Y := fun n ↦
    ⋂ j ∈ Finset.range (n + 1), ⇑(f ^ (j : ℤ)) ⁻¹' Metric.ball ((f ^ (j : ℤ)) a) ε
  let D : ℕ → Set Y := fun n ↦ connectedComponentIn (L₀ ∩ F n) a
  have hD_props : ∀ n : ℕ, IsClosed (D n) ∧ IsConnected (D n) ∧ a ∈ D n ∧ D n ⊆ F n ∧
      ∃ z ∈ D n, ∃ j ≤ n, dist ((f ^ (j : ℤ)) z) ((f ^ (j : ℤ)) a) = ε := fun n ↦ by
    have hF_cl : IsClosed (F n) :=
      isClosed_biInter fun j _ ↦ Metric.isClosed_closedBall.preimage (f ^ (j : ℤ)).continuous
    have hU_op : IsOpen (U n) :=
      isOpen_biInter_finset fun j _ ↦ Metric.isOpen_ball.preimage (f ^ (j : ℤ)).continuous
    have hUF : U n ⊆ F n :=
      iInter₂_mono fun j _ ↦ preimage_mono Metric.ball_subset_closedBall
    have haU : a ∈ U n := mem_iInter₂.mpr fun j _ ↦ Metric.mem_ball_self hε_pos
    have hnot_sub : ¬ L₀ ⊆ U n := fun hsub ↦ by
      have hb0 := mem_iInter₂.mp (hsub hb_cc) 0 (Finset.mem_range.mpr (Nat.succ_pos n))
      simp only [Nat.cast_zero, zpow_zero, Homeomorph.one_apply, mem_preimage,
        Metric.mem_ball] at hb0
      linarith
    obtain ⟨z, hzD, hzF, hzU⟩ :=
      exists_mem_sdiff_connectedComponentIn hL₀_cl hL₀_conn hU_op hF_cl hUF ⟨haL₀, haU⟩ hnot_sub
    have hD_cl : IsClosed (D n) := isClosed_connectedComponentIn_of_isClosed (hL₀_cl.inter hF_cl) a
    have haD : a ∈ D n := mem_connectedComponentIn ⟨haL₀, hUF haU⟩
    have hD_conn : IsConnected (D n) :=
      isConnected_connectedComponentIn_iff.mpr ⟨haL₀, hUF haU⟩
    have hD_sub : D n ⊆ F n := (connectedComponentIn_subset _ _).trans inter_subset_right
    have hex_j : ∃ j ≤ n, dist ((f ^ (j : ℤ)) z) ((f ^ (j : ℤ)) a) = ε := by
      simp only [U, mem_iInter, Finset.mem_range, mem_preimage, Metric.mem_ball,
        not_forall, not_lt] at hzU
      obtain ⟨j, hjn, hge⟩ := hzU
      have hle : dist ((f ^ (j : ℤ)) z) ((f ^ (j : ℤ)) a) ≤ ε :=
        mem_iInter₂.mp hzF j (Finset.mem_range.mpr hjn)
      exact ⟨j, Nat.lt_succ_iff.mp hjn, le_antisymm hle hge⟩
    exact ⟨hD_cl, hD_conn, haD, hD_sub, z, hzD, hex_j⟩
  choose zSeq hzSeq_mem jSeq hjSeq_le hjSeq_dist using fun n ↦ (hD_props n).2.2.2.2
  let M : ℕ → NonemptyCompacts Y := fun n ↦
    ⟨⟨⇑(f ^ (jSeq n : ℤ)) '' D n,
        (hD_props n).1.isCompact.image (f ^ (jSeq n : ℤ)).continuous⟩,
      ⟨(f ^ (jSeq n : ℤ)) a, mem_image_of_mem _ (hD_props n).2.2.1⟩⟩
  have hM_conn : ∀ n, IsConnected (M n : Set Y) := fun n ↦
    (hD_props n).2.1.image _ (f ^ (jSeq n : ℤ)).continuous.continuousOn
  let xSeq : ℕ → Y := fun n ↦ (f ^ (jSeq n : ℤ)) a
  let ySeq : ℕ → Y := fun n ↦ (f ^ (jSeq n : ℤ)) (zSeq n)
  have hM_win : ∀ (n : ℕ) (w : Y), w ∈ (M n : Set Y) → ∀ k : ℤ,
      -(jSeq n : ℤ) ≤ k → k ≤ (n : ℤ) - (jSeq n : ℤ) →
      dist ((f ^ k) w) ((f ^ k) (xSeq n)) ≤ ε := fun n w hw k hk1 hk2 ↦ by
    change w ∈ ⇑(f ^ (jSeq n : ℤ)) '' D n at hw
    rcases hw with ⟨u, huD, rfl⟩
    rw [← homeomorph_zpow_add_apply, ← homeomorph_zpow_add_apply]
    let m : ℕ := (k + (jSeq n : ℤ)).toNat
    have hm_cast : (m : ℤ) = k + (jSeq n : ℤ) := Int.toNat_of_nonneg (by omega)
    have hm_lt : m < n + 1 := by omega
    rw [← hm_cast]
    exact mem_iInter₂.mp ((hD_props n).2.2.2.1 huD) m (Finset.mem_range.mpr hm_lt)
  obtain ⟨N, hN⟩ := hf.exists_dist_lt_of_forall_abs_le hε_le hε_pos
  have hsplit : ∀ n : ℕ, jSeq n < N ∨ n - jSeq n < N := fun n ↦ by
    by_contra hboth
    push Not at hboth
    have hlt : dist (ySeq n) (xSeq n) < ε := hN (ySeq n) (xSeq n) fun k hk ↦ by
      have habs := abs_le.mp hk
      have h1 : -(jSeq n : ℤ) ≤ k := by omega
      have h2 : k ≤ (n : ℤ) - (jSeq n : ℤ) := by have := hjSeq_le n; omega
      exact hM_win n (ySeq n) (mem_image_of_mem _ (hzSeq_mem n)) k h1 h2
    linarith [hjSeq_dist n]
  by_cases hcase : ∀ m : ℕ, ∃ n ≥ m, jSeq n < N
  · choose nSeq hnSeq_ge hnSeq_lt using hcase
    obtain ⟨⟨L, x, y⟩, -, φ, hφ_mono, hφ_tend⟩ := isCompact_univ.tendsto_subseq
      (x := fun m : ℕ ↦ (M (nSeq m), xSeq (nSeq m), ySeq (nSeq m))) (fun _ ↦ mem_univ _)
    have hL_tend : Tendsto (fun m ↦ M (nSeq (φ m))) atTop (𝓝 L) :=
      continuous_fst.continuousAt.tendsto.comp hφ_tend
    have hx_tend : Tendsto (fun m ↦ xSeq (nSeq (φ m))) atTop (𝓝 x) :=
      (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hφ_tend
    have hy_tend : Tendsto (fun m ↦ ySeq (nSeq (φ m))) atTop (𝓝 y) :=
      (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hφ_tend
    have hL_conn : IsConnected (L : Set Y) :=
      isClosed_setOf_isConnected_nonemptyCompacts.mem_of_tendsto hL_tend
        (Eventually.of_forall fun m ↦ hM_conn (nSeq (φ m)))
    have hxL : x ∈ (L : Set Y) :=
      mem_of_tendsto_nonemptyCompacts hL_tend hx_tend fun m ↦
        show xSeq (nSeq (φ m)) ∈ ⇑(f ^ (jSeq (nSeq (φ m)) : ℤ)) '' D (nSeq (φ m)) from
          mem_image_of_mem _ (hD_props (nSeq (φ m))).2.2.1
    have hyL : y ∈ (L : Set Y) :=
      mem_of_tendsto_nonemptyCompacts hL_tend hy_tend fun m ↦
        show ySeq (nSeq (φ m)) ∈ ⇑(f ^ (jSeq (nSeq (φ m)) : ℤ)) '' D (nSeq (φ m)) from
          mem_image_of_mem _ (hzSeq_mem (nSeq (φ m)))
    have hdist_yx : dist y x = ε :=
      tendsto_nhds_unique (hy_tend.dist hx_tend)
        (tendsto_const_nhds.congr fun m ↦ (hjSeq_dist (nSeq (φ m))).symm)
    refine ⟨ε, x, y, (L : Set Y), hε_pos, hε_le, L.isCompact.isClosed, hL_conn, hxL, hyL,
      hdist_yx, Or.inl fun w hw k ↦ ?_⟩
    by_contra hgt
    push Not at hgt
    let r : ℝ := (dist ((f ^ (k : ℤ)) x) ((f ^ (k : ℤ)) w) - ε) / 2
    have hr_pos : 0 < r := by
      dsimp [r]
      linarith
    let W : Set Y := ⇑(f ^ (k : ℤ)) ⁻¹' Metric.ball ((f ^ (k : ℤ)) w) r
    let V : Set Y := ⇑(f ^ (k : ℤ)) ⁻¹' Metric.ball ((f ^ (k : ℤ)) x) r
    have hWo : IsOpen W := Metric.isOpen_ball.preimage (f ^ (k : ℤ)).continuous
    have hVo : IsOpen V := Metric.isOpen_ball.preimage (f ^ (k : ℤ)).continuous
    have h1 : ∀ᶠ m in atTop, ((M (nSeq (φ m)) : Set Y) ∩ W).Nonempty :=
      hL_tend.eventually ((NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hWo).mem_nhds
        ⟨w, hw, Metric.mem_ball_self hr_pos⟩)
    have h2 : ∀ᶠ m in atTop, xSeq (nSeq (φ m)) ∈ V :=
      hx_tend.eventually (hVo.mem_nhds (Metric.mem_ball_self hr_pos))
    have h3 : ∀ᶠ m in atTop, k + N ≤ m := eventually_ge_atTop (k + N)
    obtain ⟨m, ⟨u, huM, huW⟩, hxmV, hm_ge⟩ := (h1.and (h2.and h3)).exists
    have hnm_ge : k + N ≤ nSeq (φ m) := hm_ge.trans ((hφ_mono.id_le m).trans (hnSeq_ge (φ m)))
    have hjm_lt : jSeq (nSeq (φ m)) < N := hnSeq_lt (φ m)
    have hwin := hM_win (nSeq (φ m)) u huM (k : ℤ) (by omega) (by omega)
    have hdu : dist ((f ^ (k : ℤ)) u) ((f ^ (k : ℤ)) w) < r := huW
    have hdx : dist ((f ^ (k : ℤ)) (xSeq (nSeq (φ m)))) ((f ^ (k : ℤ)) x) < r := hxmV
    rw [dist_comm] at hdx
    have htri := dist_triangle4 ((f ^ (k : ℤ)) x) ((f ^ (k : ℤ)) (xSeq (nSeq (φ m))))
      ((f ^ (k : ℤ)) u) ((f ^ (k : ℤ)) w)
    rw [dist_comm ((f ^ (k : ℤ)) (xSeq (nSeq (φ m)))) ((f ^ (k : ℤ)) u)] at htri
    dsimp [r] at hdu hdx
    linarith
  · push Not at hcase
    obtain ⟨M₀, hM₀⟩ := hcase
    let nSeq : ℕ → ℕ := fun m ↦ m + M₀
    have hnSeq_sub : ∀ m : ℕ, nSeq m - jSeq (nSeq m) < N := fun m ↦
      (hsplit (nSeq m)).resolve_left (not_lt.mpr (hM₀ (nSeq m) (Nat.le_add_left M₀ m)))
    obtain ⟨⟨L, x, y⟩, -, φ, hφ_mono, hφ_tend⟩ := isCompact_univ.tendsto_subseq
      (x := fun m : ℕ ↦ (M (nSeq m), xSeq (nSeq m), ySeq (nSeq m))) (fun _ ↦ mem_univ _)
    have hL_tend : Tendsto (fun m ↦ M (nSeq (φ m))) atTop (𝓝 L) :=
      continuous_fst.continuousAt.tendsto.comp hφ_tend
    have hx_tend : Tendsto (fun m ↦ xSeq (nSeq (φ m))) atTop (𝓝 x) :=
      (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hφ_tend
    have hy_tend : Tendsto (fun m ↦ ySeq (nSeq (φ m))) atTop (𝓝 y) :=
      (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hφ_tend
    have hL_conn : IsConnected (L : Set Y) :=
      isClosed_setOf_isConnected_nonemptyCompacts.mem_of_tendsto hL_tend
        (Eventually.of_forall fun m ↦ hM_conn (nSeq (φ m)))
    have hxL : x ∈ (L : Set Y) :=
      mem_of_tendsto_nonemptyCompacts hL_tend hx_tend fun m ↦
        show xSeq (nSeq (φ m)) ∈ ⇑(f ^ (jSeq (nSeq (φ m)) : ℤ)) '' D (nSeq (φ m)) from
          mem_image_of_mem _ (hD_props (nSeq (φ m))).2.2.1
    have hyL : y ∈ (L : Set Y) :=
      mem_of_tendsto_nonemptyCompacts hL_tend hy_tend fun m ↦
        show ySeq (nSeq (φ m)) ∈ ⇑(f ^ (jSeq (nSeq (φ m)) : ℤ)) '' D (nSeq (φ m)) from
          mem_image_of_mem _ (hzSeq_mem (nSeq (φ m)))
    have hdist_yx : dist y x = ε :=
      tendsto_nhds_unique (hy_tend.dist hx_tend)
        (tendsto_const_nhds.congr fun m ↦ (hjSeq_dist (nSeq (φ m))).symm)
    refine ⟨ε, x, y, (L : Set Y), hε_pos, hε_le, L.isCompact.isClosed, hL_conn, hxL, hyL,
      hdist_yx, Or.inr fun w hw k ↦ ?_⟩
    by_contra hgt
    push Not at hgt
    let r : ℝ := (dist ((f ^ (-(k : ℤ))) x) ((f ^ (-(k : ℤ))) w) - ε) / 2
    have hr_pos : 0 < r := by
      dsimp [r]
      linarith
    let W : Set Y := ⇑(f ^ (-(k : ℤ))) ⁻¹' Metric.ball ((f ^ (-(k : ℤ))) w) r
    let V : Set Y := ⇑(f ^ (-(k : ℤ))) ⁻¹' Metric.ball ((f ^ (-(k : ℤ))) x) r
    have hWo : IsOpen W := Metric.isOpen_ball.preimage (f ^ (-(k : ℤ))).continuous
    have hVo : IsOpen V := Metric.isOpen_ball.preimage (f ^ (-(k : ℤ))).continuous
    have h1 : ∀ᶠ m in atTop, ((M (nSeq (φ m)) : Set Y) ∩ W).Nonempty :=
      hL_tend.eventually ((NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hWo).mem_nhds
        ⟨w, hw, Metric.mem_ball_self hr_pos⟩)
    have h2 : ∀ᶠ m in atTop, xSeq (nSeq (φ m)) ∈ V :=
      hx_tend.eventually (hVo.mem_nhds (Metric.mem_ball_self hr_pos))
    have h3 : ∀ᶠ m in atTop, k + N ≤ m := eventually_ge_atTop (k + N)
    obtain ⟨m, ⟨u, huM, huW⟩, hxmV, hm_ge⟩ := (h1.and (h2.and h3)).exists
    have hsub_lt : nSeq (φ m) - jSeq (nSeq (φ m)) < N := hnSeq_sub (φ m)
    have hj_ge : k ≤ jSeq (nSeq (φ m)) := by
      have h1' : k + N ≤ φ m := hm_ge.trans (hφ_mono.id_le m)
      have h2' : φ m ≤ nSeq (φ m) := Nat.le_add_right (φ m) M₀
      omega
    have hwin := hM_win (nSeq (φ m)) u huM (-(k : ℤ)) (by omega)
      (by have := hjSeq_le (nSeq (φ m)); omega)
    have hdu : dist ((f ^ (-(k : ℤ))) u) ((f ^ (-(k : ℤ))) w) < r := huW
    have hdx : dist ((f ^ (-(k : ℤ))) (xSeq (nSeq (φ m)))) ((f ^ (-(k : ℤ))) x) < r := hxmV
    rw [dist_comm] at hdx
    have htri := dist_triangle4 ((f ^ (-(k : ℤ))) x) ((f ^ (-(k : ℤ))) (xSeq (nSeq (φ m))))
      ((f ^ (-(k : ℤ))) u) ((f ^ (-(k : ℤ))) w)
    rw [dist_comm ((f ^ (-(k : ℤ))) (xSeq (nSeq (φ m)))) ((f ^ (-(k : ℤ))) u)] at htri
    dsimp [r] at hdu hdx
    linarith

private lemma false_of_minimal_expansive_localStable_continuum_finite_fiber
    {Y G : Type*} [MetricSpace Y] [CompactSpace Y]
    [TopologicalSpace G] [TotallyDisconnectedSpace G]
    {c ε : ℝ} {f : Y ≃ₜ Y} (hmin : IsMinimalSubset (⇑f) Set.univ)
    (hf : IsTwoSidedExpansiveWith c f) (hε_pos : 0 < ε) (hε_le : ε ≤ c)
    {x y : Y} {L : Set Y} (hL_cl : IsClosed L) (hL_conn : IsConnected L)
    (hxL : x ∈ L) (hyL : y ∈ L) (hyx : dist y x = ε) (hL_stab : L ⊆ localStableSet f ε x)
    {p : Y → G} (hp : Continuous p) {g : G}
    (hfin : (p ⁻¹' {g}).Finite) (hne : (p ⁻¹' {g}).Nonempty) : False := by
  let xSeq : ℕ → Y := fun k ↦ (f ^ (-(k : ℤ))) x
  have hxSeq_zero : xSeq 0 = x := by
    change (f ^ (-(0 : ℤ))) x = x
    simp
  have hxSeq_succ : ∀ k : ℕ, xSeq (k + 1) = f.symm (xSeq k) := fun k ↦ by
    dsimp [xSeq]
    have hexp : (-((k + 1 : ℕ) : ℤ)) = (-1 : ℤ) + -(k : ℤ) := by omega
    change (f ^ (-((k + 1 : ℕ) : ℤ))) x = f.symm ((f ^ (-(k : ℤ))) x)
    rw [hexp, homeomorph_zpow_add_apply, zpow_neg_one]
    rfl
  have hxSeq_iter : ∀ k : ℕ, xSeq k = (⇑f.symm)^[k] x := fun k ↦ by
    dsimp [xSeq]
    rw [← homeomorph_symm_zpow_apply, homeomorph_zpow_natCast_eq_iterate]
  let C : ℕ → Set Y := Nat.rec L fun k Ck ↦
    connectedComponentIn (⇑f.symm '' Ck ∩ Metric.closedBall (xSeq (k + 1)) ε) (xSeq (k + 1))
  have hC_props : ∀ k : ℕ, IsClosed (C k) ∧ IsConnected (C k) ∧ xSeq k ∈ C k ∧
      C k ⊆ localStableSet f ε (xSeq k) := fun k ↦ by
    induction k with
    | zero =>
      change IsClosed L ∧ IsConnected L ∧ xSeq 0 ∈ L ∧ L ⊆ localStableSet f ε (xSeq 0)
      rw [hxSeq_zero]
      exact ⟨hL_cl, hL_conn, hxL, hL_stab⟩
    | succ k ih =>
      rcases ih with ⟨hcl, hconn, hxmem, hstab⟩
      have himg_cl : IsClosed (⇑f.symm '' C k) :=
        (hcl.isCompact.image f.symm.continuous).isClosed
      have hmem_inter : xSeq (k + 1) ∈ ⇑f.symm '' C k ∩ Metric.closedBall (xSeq (k + 1)) ε :=
        ⟨⟨xSeq k, hxmem, (hxSeq_succ k).symm⟩, Metric.mem_closedBall_self hε_pos.le⟩
      have hsub_inter : C (k + 1) ⊆ ⇑f.symm '' C k ∩ Metric.closedBall (xSeq (k + 1)) ε :=
        connectedComponentIn_subset _ _
      refine ⟨isClosed_connectedComponentIn_of_isClosed
          (himg_cl.inter Metric.isClosed_closedBall) _,
        isConnected_connectedComponentIn_iff.mpr hmem_inter,
        mem_connectedComponentIn hmem_inter, fun w hw m ↦ ?_⟩
      cases m with
      | zero =>
        simp only [Nat.cast_zero, zpow_zero, Homeomorph.one_apply]
        rw [dist_comm]
        exact (hsub_inter hw).2
      | succ j =>
        rcases (hsub_inter hw).1 with ⟨u, huCk, rfl⟩
        have hstep : ∀ z : Y, (f ^ ((j + 1 : ℕ) : ℤ)) (f.symm z) = (f ^ (j : ℤ)) z := fun z ↦ by
          rw [Nat.cast_add, Nat.cast_one, homeomorph_zpow_add_apply, zpow_one,
            Homeomorph.apply_symm_apply]
        rw [hxSeq_succ k, hstep (xSeq k), hstep u]
        exact hstab huCk j
  have hC_step_sub : ∀ k : ℕ, ⇑f '' C (k + 1) ⊆ C k := by
    rintro k _ ⟨w, hw, rfl⟩
    rcases ((connectedComponentIn_subset _ _) hw).1 with ⟨u, huCk, rfl⟩
    simpa only [Homeomorph.apply_symm_apply] using huCk
  have hC_zpow_sub : ∀ k i : ℕ, ⇑(f ^ (i : ℤ)) '' C (k + i) ⊆ C k := fun k i ↦ by
    induction i with
    | zero =>
      rintro _ ⟨w, hw, rfl⟩
      simpa only [Nat.cast_zero, zpow_zero, Homeomorph.one_apply, Nat.add_zero] using hw
    | succ i ih =>
      rintro _ ⟨w, hw, rfl⟩
      have hstep : (f ^ ((i + 1 : ℕ) : ℤ)) w = (f ^ (i : ℤ)) (f w) := by
        rw [Nat.cast_add, Nat.cast_one, homeomorph_zpow_add_apply, zpow_one]
      rw [hstep]
      exact ih (mem_image_of_mem _ (hC_step_sub (k + i) (mem_image_of_mem _ hw)))
  have hC_dich : ∀ k : ℕ,
      (∃ z ∈ C (k + 1), dist z (xSeq (k + 1)) = ε) ∨ C (k + 1) = ⇑f.symm '' C k := fun k ↦ by
    by_cases hsub : ⇑f.symm '' C k ⊆ Metric.ball (xSeq (k + 1)) ε
    · right
      have hinter : ⇑f.symm '' C k ∩ Metric.closedBall (xSeq (k + 1)) ε = ⇑f.symm '' C k :=
        inter_eq_left.mpr (hsub.trans Metric.ball_subset_closedBall)
      change connectedComponentIn (⇑f.symm '' C k ∩ Metric.closedBall (xSeq (k + 1)) ε)
        (xSeq (k + 1)) = ⇑f.symm '' C k
      rw [hinter]
      have himg_conn : IsConnected (⇑f.symm '' C k) :=
        (hC_props k).2.1.image _ f.symm.continuous.continuousOn
      have hmem : xSeq (k + 1) ∈ ⇑f.symm '' C k := ⟨xSeq k, (hC_props k).2.2.1, (hxSeq_succ k).symm⟩
      exact (connectedComponentIn_subset _ _).antisymm
        (himg_conn.isPreconnected.subset_connectedComponentIn hmem subset_rfl)
    · left
      have himg_cl : IsClosed (⇑f.symm '' C k) :=
        ((hC_props k).1.isCompact.image f.symm.continuous).isClosed
      have himg_conn : IsConnected (⇑f.symm '' C k) :=
        (hC_props k).2.1.image _ f.symm.continuous.continuousOn
      have hx_mem : xSeq (k + 1) ∈ ⇑f.symm '' C k ∩ Metric.ball (xSeq (k + 1)) ε :=
        ⟨⟨xSeq k, (hC_props k).2.2.1, (hxSeq_succ k).symm⟩, Metric.mem_ball_self hε_pos⟩
      obtain ⟨z, hzC, hzCB, hzB⟩ := exists_mem_sdiff_connectedComponentIn himg_cl himg_conn
        Metric.isOpen_ball Metric.isClosed_closedBall Metric.ball_subset_closedBall hx_mem hsub
      exact ⟨z, hzC, le_antisymm hzCB (not_lt.mp hzB)⟩
  obtain ⟨N, hN⟩ := hf.exists_uniform_plaque_contraction hε_le hε_pos
  have hhit_gap : ∀ j : ℕ, (∃ z ∈ C j, dist z (xSeq j) = ε) →
      ∃ i, 1 ≤ i ∧ i ≤ N ∧ ∃ z ∈ C (j + i), dist z (xSeq (j + i)) = ε := fun j ⟨z, hzCj, hz_d⟩ ↦ by
    by_contra hno
    push Not at hno
    have hpull : ∀ r ≤ N, C (j + r) = ⇑(f ^ (-(r : ℤ))) '' C j := fun r hr ↦ by
      induction r with
      | zero =>
        ext u
        simp only [Nat.add_zero, Nat.cast_zero, neg_zero, zpow_zero, Homeomorph.one_apply,
          mem_image, exists_eq_right]
      | succ r ih =>
        have hstep : C (j + r + 1) = ⇑f.symm '' C (j + r) :=
          (hC_dich (j + r)).resolve_left fun ⟨w, hw, hwd⟩ ↦
            hno (r + 1) (Nat.succ_le_succ (Nat.zero_le r)) hr w hw hwd
        rw [show j + (r + 1) = j + r + 1 from rfl, hstep, ih (Nat.le_of_succ_le hr),
          ← Set.image_comp]
        congr 1
        funext u
        change f.symm ((f ^ (-(r : ℤ))) u) = (f ^ (-((r + 1 : ℕ) : ℤ))) u
        rw [show (-((r + 1 : ℕ) : ℤ)) = (-1 : ℤ) + -(r : ℤ) by omega,
          homeomorph_zpow_add_apply, zpow_neg_one]
        rfl
    have hz_in : (f ^ (-(N : ℤ))) z ∈ C (j + N) := by
      rw [hpull N le_rfl]
      exact mem_image_of_mem _ hzCj
    have hlt := (hN N le_rfl (xSeq (j + N))).1 ((f ^ (-(N : ℤ))) z) ((hC_props (j + N)).2.2.2 hz_in)
    have h1 : (f ^ (N : ℤ)) ((f ^ (-(N : ℤ))) z) = z := by
      rw [← homeomorph_zpow_add_apply, add_neg_cancel, zpow_zero, Homeomorph.one_apply]
    have h2 : (f ^ (N : ℤ)) (xSeq (j + N)) = xSeq j := by
      dsimp [xSeq]
      rw [← homeomorph_zpow_add_apply]
      congr 2
      omega
    rw [h1, h2] at hlt
    linarith
  have hhit_every : ∀ k : ℕ, ∃ j, k ≤ j ∧ j ≤ k + N ∧ ∃ z ∈ C j, dist z (xSeq j) = ε := fun k ↦ by
    induction k with
    | zero =>
      refine ⟨0, le_rfl, Nat.zero_le (0 + N), y, ?_, ?_⟩
      · change y ∈ L
        exact hyL
      · rwa [hxSeq_zero]
    | succ k ih =>
      obtain ⟨j, hkj, hj_le, hj_hit⟩ := ih
      by_cases hjk : k + 1 ≤ j
      · exact ⟨j, hjk, hj_le.trans (Nat.add_le_add_right (Nat.le_succ k) N), hj_hit⟩
      · have hjeq : j = k := by omega
        subst hjeq
        obtain ⟨i, hi1, hiN, hi_hit⟩ := hhit_gap j hj_hit
        exact ⟨j + i, by omega, by omega, hi_hit⟩
  have huc : ∀ i : ℕ, ∃ δ > 0, ∀ u v : Y, dist u v < δ →
      dist ((f ^ (-(i : ℤ))) u) ((f ^ (-(i : ℤ))) v) < ε := fun i ↦
    Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (f ^ (-(i : ℤ))).continuous) ε hε_pos
  choose δSeq hδSeq_pos hδSeq using huc
  let δ₀ : ℝ := (Finset.range (N + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ δSeq
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hδSeq_pos i
  have hδ₀_le : ∀ i ≤ N, δ₀ ≤ δSeq i := fun i hi ↦
    Finset.inf'_le δSeq (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hwide : ∀ k : ℕ, ∃ w ∈ C k, δ₀ ≤ dist w (xSeq k) := fun k ↦ by
    obtain ⟨j, hkj, hj_le, z, hzCj, hz_dist⟩ := hhit_every k
    let i : ℕ := j - k
    have hi_le : i ≤ N := by omega
    have hki : k + i = j := by omega
    let w : Y := (f ^ (i : ℤ)) z
    have hwCk : w ∈ C k := hC_zpow_sub k i (mem_image_of_mem _ (hki.symm ▸ hzCj))
    refine ⟨w, hwCk, ?_⟩
    by_contra hlt
    push Not at hlt
    have h1 : (f ^ (-(i : ℤ))) w = z := by
      dsimp [w]
      rw [← homeomorph_zpow_add_apply, neg_add_cancel, zpow_zero, Homeomorph.one_apply]
    have h2 : (f ^ (-(i : ℤ))) (xSeq k) = xSeq j := by
      dsimp [xSeq]
      rw [← homeomorph_zpow_add_apply]
      congr 2
      omega
    have hbad := hδSeq i w (xSeq k) (hlt.trans_le (hδ₀_le i hi_le))
    rw [h1, h2, hz_dist] at hbad
    exact lt_irrefl ε hbad
  choose wSeq hwSeq_mem hwSeq_dist using hwide
  obtain ⟨y₀, hy₀_fib⟩ := hne
  have hmin_symm : IsMinimalSubset (⇑f.symm) Set.univ := (isMinimalSubset_univ_symm_iff f).mpr hmin
  have hdense : closure (Set.range xSeq) = Set.univ := by
    have h := ((Dynamics.isMinimalSubset_univ_iff f.symm.continuous).mp hmin_symm).2 x
    rw [dense_iff_closure_eq] at h
    have hseq : (fun n : ℕ ↦ (⇑f.symm)^[n] x) = xSeq := funext fun n ↦ (hxSeq_iter n).symm
    rwa [hseq] at h
  have hex_k : ∀ m : ℕ, ∃ k : ℕ, dist (xSeq k) y₀ < 1 / ((m : ℝ) + 1) := fun m ↦ by
    have hy₀_cl : y₀ ∈ closure (Set.range xSeq) := hdense.symm ▸ mem_univ y₀
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Metric.mem_closure_iff.mp hy₀_cl (1 / ((m : ℝ) + 1)) (by positivity)
    exact ⟨k, by rwa [dist_comm]⟩
  choose kSeq hkSeq using hex_k
  have hx_tend_y₀ : Tendsto (fun m ↦ xSeq (kSeq m)) atTop (𝓝 y₀) := by
    rw [Metric.tendsto_atTop]
    intro r hr
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hr
    refine ⟨M, fun m hm ↦ (hkSeq m).trans_le ?_⟩
    have hle : (M : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hm 1
    exact (one_div_le_one_div_of_le (by positivity) hle).trans hM.le
  let C_comp : ℕ → NonemptyCompacts Y := fun k ↦
    ⟨⟨C k, (hC_props k).1.isCompact⟩, ⟨xSeq k, (hC_props k).2.2.1⟩⟩
  obtain ⟨⟨C_inf, y₀', w_inf⟩, -, φ, hφ_mono, hφ_tend⟩ := isCompact_univ.tendsto_subseq
    (x := fun m ↦ (C_comp (kSeq m), xSeq (kSeq m), wSeq (kSeq m))) (fun _ ↦ mem_univ _)
  have hC_tend : Tendsto (fun m ↦ C_comp (kSeq (φ m))) atTop (𝓝 C_inf) :=
    continuous_fst.continuousAt.tendsto.comp hφ_tend
  have hy₀'_tend : Tendsto (fun m ↦ xSeq (kSeq (φ m))) atTop (𝓝 y₀') :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hφ_tend
  have hw_tend : Tendsto (fun m ↦ wSeq (kSeq (φ m))) atTop (𝓝 w_inf) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hφ_tend
  have hy₀_eq : y₀' = y₀ :=
    tendsto_nhds_unique hy₀'_tend (hx_tend_y₀.comp hφ_mono.tendsto_atTop)
  rw [hy₀_eq] at hy₀'_tend
  have hC_inf_conn : IsConnected (C_inf : Set Y) :=
    isClosed_setOf_isConnected_nonemptyCompacts.mem_of_tendsto hC_tend
      (Eventually.of_forall fun m ↦ (hC_props (kSeq (φ m))).2.1)
  have hy₀_mem : y₀ ∈ (C_inf : Set Y) :=
    mem_of_tendsto_nonemptyCompacts hC_tend hy₀'_tend fun m ↦ (hC_props (kSeq (φ m))).2.2.1
  have hw_mem : w_inf ∈ (C_inf : Set Y) :=
    mem_of_tendsto_nonemptyCompacts hC_tend hw_tend fun m ↦ hwSeq_mem (kSeq (φ m))
  have hw_dist : δ₀ ≤ dist w_inf y₀ :=
    ge_of_tendsto (hw_tend.dist hy₀'_tend) (Eventually.of_forall fun m ↦ hwSeq_dist (kSeq (φ m)))
  have himg_sub : (p '' (C_inf : Set Y)).Subsingleton :=
    TotallyDisconnectedSpace.isTotallyDisconnected_univ (p '' (C_inf : Set Y)) (subset_univ _)
      (hC_inf_conn.isPreconnected.image p hp.continuousOn)
  have hC_sub_fib : (C_inf : Set Y) ⊆ p ⁻¹' {g} := fun z hz ↦ by
    have hpz : p z = p y₀ := himg_sub (mem_image_of_mem p hz) (mem_image_of_mem p hy₀_mem)
    rw [mem_preimage, mem_singleton_iff, hpz]
    exact mem_singleton_iff.mp hy₀_fib
  have hsub : (C_inf : Set Y).Subsingleton :=
    isPreconnected_subsingleton_of_finite hC_inf_conn.isPreconnected (hfin.subset hC_sub_fib)
  have heq : w_inf = y₀ := hsub hw_mem hy₀_mem
  rw [heq, dist_self] at hw_dist
  linarith

/-- If `(Y, f)` is a minimal two-sided expansive homeomorphism on a compact metric space `Y`, and
`p : Y → G` is a continuous map into a totally disconnected space `G` with at least one nonempty
finite fiber, then `Y` is totally disconnected. -/
theorem isTotallyDisconnected_of_isMinimal_isTwoSidedExpansive_exists_finite_fiber
    {Y G : Type*} [MetricSpace Y] [CompactSpace Y]
    [TopologicalSpace G] [TotallyDisconnectedSpace G]
    {f : Y ≃ₜ Y} (hmin : IsMinimalSubset (⇑f) Set.univ) (hf : IsTwoSidedExpansive f)
    {p : Y → G} (hp : Continuous p)
    (hfib : ∃ g : G, (p ⁻¹' {g}).Finite ∧ (p ⁻¹' {g}).Nonempty) :
    TotallyDisconnectedSpace Y := by
  by_contra hnot
  obtain ⟨c, hfc⟩ := hf
  obtain ⟨ε, x, y, L, hε_pos, hε_le, hL_cl, hL_conn, hxL, hyL, hyx, hstab | hunstab⟩ :=
    exists_nontrivial_local_plaque_continuum hfc hnot
  · obtain ⟨g, hfin, hne⟩ := hfib
    exact false_of_minimal_expansive_localStable_continuum_finite_fiber
      hmin hfc hε_pos hε_le hL_cl hL_conn hxL hyL hyx hstab hp hfin hne
  · obtain ⟨g, hfin, hne⟩ := hfib
    rw [localUnstableSet_eq_localStableSet_symm] at hunstab
    exact false_of_minimal_expansive_localStable_continuum_finite_fiber
      ((isMinimalSubset_univ_symm_iff f).mpr hmin) (isTwoSidedExpansiveWith_symm_iff.mpr hfc)
      hε_pos hε_le hL_cl hL_conn hxL hyL hyx hunstab hp hfin hne

end ContinuaAndMane

end Dynamics
