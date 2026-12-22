module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.GlobalProduct.Basic
public import PaperLib.Dynamics.TopologicalAnosovRigidity.MonotoneCellUnion

import Mathlib.Analysis.Convex.Contractible
import TauCeti.Topology.Covering.Proper

/-!
# Euclidean Leaf Exhaustion, Franks Periodic-Point Uniqueness, and Covering Quotients

This module establishes no-homoclinic open plaque cutouts and Euclidean leaf and ambient
homeomorphisms `W^s(f, p₀) ≃ₜ E_r`, `W^u(f, p₀) ≃ₜ E_u`, and `X ≃ₜ E_{r + u}` via Morton Brown's
monotone open-cell union theorem, deduces contractibility and simple connectivity of `X`, and
proves Franks periodic-point uniqueness, deck centralizer triviality, universal-cover promotion,
infinite deck and fundamental groups, and non-simple-connectivity on compact quotients.

## Main declarations

- `Dynamics.HasGlobalProductSplit.stableSet_inter_range_chart`,
  `Dynamics.HasGlobalProductSplit.unstableSet_inter_range_chart`,
  `Dynamics.HasGlobalProductSplit.stableChartSliceHomeomorph`,
  `Dynamics.HasGlobalProductSplit.unstableChartSliceHomeomorph`: no-homoclinic open plaque cutouts
  and chart-slice Euclidean homeomorphisms.
- `Dynamics.HasGlobalProductSplit.nonempty_stableSet_homeomorph`,
  `Dynamics.HasGlobalProductSplit.nonempty_unstableSet_homeomorph`,
  `Dynamics.HasGlobalProductSplit.homeomorphEuclideanSpace`,
  `Dynamics.HasGlobalProductSplit.nonempty_homeomorph_euclideanSpace`,
  `Dynamics.HasGlobalProductSplit.contractibleSpace`,
  `Dynamics.HasGlobalProductSplit.simplyConnectedSpace`: Euclidean leaf and ambient homeomorphisms
  and homotopy invariants.
- `Dynamics.HasGlobalProductSplit.eq_of_mem_periodicPts`,
  `Dynamics.HasGlobalProductSplit.subsingleton_periodicPts`,
  `Dynamics.HasGlobalProductSplit.subsingleton_fixedPoints`,
  `Dynamics.HasGlobalProductSplit.deck_eq_one_of_commute`: Franks periodic-point uniqueness and
  deck centralizer triviality.
- `Dynamics.HasGlobalProductSplit.isUniversalCoveringMap`,
  `Dynamics.HasGlobalProductSplit.admitsEuclideanUniversalCover`,
  `Dynamics.HasGlobalProductSplit.admitsContractibleUniversalCover`,
  `Dynamics.HasGlobalProductSplit.infinite_deck_of_compactSpace`,
  `Dynamics.HasGlobalProductSplit.infinite_fundamentalGroup_of_compactSpace`,
  `Dynamics.HasGlobalProductSplit.not_simplyConnectedSpace_of_compactSpace`: universal-cover
  promotion and infinite `π₁` on compact quotients.
-/

@[expose] public section

namespace Dynamics

open Filter Function Metric Set Topology

/-! ### 1. No-homoclinic plaque cutout and Euclidean leaf homeomorphisms -/

section LeafExhaustion

variable {X : Type*} [MetricSpace X] {r u : ℕ} {f : X ≃ₜ X}

/-- **No-homoclinic open stable plaque cutout**: for any centered local product chart `h` at scale
`ε` whose `ε`-local plaques lie in the corresponding global leaves, `W^s(f, q) ∩ range(h)` equals
the horizontal slice `h(E_r × {0})`. -/
theorem HasGlobalProductSplit.stableSet_inter_range_chart (hf : HasGlobalProductSplit r u f)
    {ε : ℝ} {q : X} {h : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) → X}
    (hh : IsLocalProductChart r u f ε h) (hq : h (0, 0) = q)
    (hs_sub : ∀ x : X, localStableSet f ε x ⊆ stableSet f x)
    (hu_sub : ∀ x : X, localUnstableSet f ε x ⊆ unstableSet f x) :
    stableSet f q ∩ Set.range h = h '' (Set.univ ×ˢ {0}) := by
  have hslice0 : h '' (Set.univ ×ˢ {0}) = localStableSet f ε q ∩ Set.range h := by
    simpa only [hq] using (hh.2 0 0).1
  refine Subset.antisymm (fun z ⟨hzs, ⟨⟨a, b⟩, hzab⟩⟩ ↦ ?_)
    (hslice0 ▸ inter_subset_inter_left _ (hs_sub q))
  subst hzab
  have ha0_img : h (a, 0) ∈ h '' (Set.univ ×ˢ {0}) := ⟨(a, 0), ⟨mem_univ a, rfl⟩, rfl⟩
  rw [hslice0] at ha0_img
  have hab_s : h (a, b) ∈ stableSet f (h (a, 0)) :=
    mem_stableSet_trans (mem_stableSet_comm.mp (hs_sub q ha0_img.1)) hzs
  have hab_img : h (a, b) ∈ h '' ({a} ×ˢ Set.univ) := ⟨(a, b), ⟨rfl, mem_univ b⟩, rfl⟩
  rw [(hh.2 a 0).2] at hab_img
  have heq : h (a, b) = h (a, 0) :=
    ((hf.eq_globalBracket_iff).mpr ⟨hab_s, hu_sub (h (a, 0)) hab_img.1⟩).trans
      (hf.globalBracket_self (h (a, 0)))
  exact heq ▸ ⟨(a, 0), ⟨mem_univ a, rfl⟩, rfl⟩

/-- **No-homoclinic open unstable plaque cutout**: for any centered local product chart `h` at scale
`ε` whose `ε`-local plaques lie in the corresponding global leaves, `W^u(f, q) ∩ range(h)` equals
the vertical slice `h({0} × E_u)`. -/
theorem HasGlobalProductSplit.unstableSet_inter_range_chart (hf : HasGlobalProductSplit r u f)
    {ε : ℝ} {q : X} {h : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) → X}
    (hh : IsLocalProductChart r u f ε h) (hq : h (0, 0) = q)
    (hs_sub : ∀ x : X, localStableSet f ε x ⊆ stableSet f x)
    (hu_sub : ∀ x : X, localUnstableSet f ε x ⊆ unstableSet f x) :
    unstableSet f q ∩ Set.range h = h '' ({0} ×ˢ Set.univ) := by
  have hs_symm : ∀ x : X, localStableSet f.symm ε x ⊆ stableSet f.symm x := fun x ↦ by
    rw [← localUnstableSet_eq_localStableSet_symm, ← unstableSet_eq_stableSet_symm]; exact hu_sub x
  have hu_symm : ∀ x : X, localUnstableSet f.symm ε x ⊆ unstableSet f.symm x := fun x ↦ by
    rw [localUnstableSet_eq_localStableSet_symm, unstableSet_eq_stableSet_symm,
      Homeomorph.symm_symm]; exact hs_sub x
  have hcut := hf.symm.stableSet_inter_range_chart hh.symm (by simpa using hq) hs_symm hu_symm
  rw [unstableSet_eq_stableSet_symm, ← Prod.swap_bijective.surjective.range_comp h, hcut,
    Set.image_comp]
  congr 1; ext ⟨a, b⟩; simp

/-- Homeomorphism `(W^s(f, q) ∩ range(h)) ≃ₜ E_r` induced by a centered local product chart. -/
noncomputable def HasGlobalProductSplit.stableChartSliceHomeomorph
    (hf : HasGlobalProductSplit r u f) {ε : ℝ} {q : X}
    {h : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) → X}
    (hh : IsLocalProductChart r u f ε h) (hq : h (0, 0) = q)
    (hs_sub : ∀ x : X, localStableSet f ε x ⊆ stableSet f x)
    (hu_sub : ∀ x : X, localUnstableSet f ε x ⊆ unstableSet f x) :
    ↥(stableSet f q ∩ Set.range h) ≃ₜ EuclideanSpace ℝ (Fin r) := by
  have hinl : Topology.IsEmbedding
      (fun a : EuclideanSpace ℝ (Fin r) ↦ (a, (0 : EuclideanSpace ℝ (Fin u)))) :=
    Function.LeftInverse.isEmbedding (f := Prod.fst) (fun _ ↦ rfl) continuous_fst
      (continuous_id.prodMk continuous_const)
  have hrange : Set.range (fun a : EuclideanSpace ℝ (Fin r) ↦ h (a, 0)) =
      stableSet f q ∩ Set.range h := by
    rw [hf.stableSet_inter_range_chart hh hq hs_sub hu_sub]; ext z; simp
  exact ((hh.1.isEmbedding.comp hinl).toHomeomorph.trans (Homeomorph.setCongr hrange)).symm

/-- The inverse of `HasGlobalProductSplit.stableChartSliceHomeomorph` sends `a ∈ E_r` to `h (a, 0)`
in the ambient space `X`. -/
@[simp]
lemma HasGlobalProductSplit.coe_stableChartSliceHomeomorph_symm_apply
    (hf : HasGlobalProductSplit r u f) {ε : ℝ} {q : X}
    {h : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) → X}
    (hh : IsLocalProductChart r u f ε h) (hq : h (0, 0) = q)
    (hs_sub : ∀ x : X, localStableSet f ε x ⊆ stableSet f x)
    (hu_sub : ∀ x : X, localUnstableSet f ε x ⊆ unstableSet f x)
    (a : EuclideanSpace ℝ (Fin r)) :
    ((hf.stableChartSliceHomeomorph hh hq hs_sub hu_sub).symm a : X) = h (a, 0) := rfl

/-- Homeomorphism `(W^u(f, q) ∩ range(h)) ≃ₜ E_u` induced by a centered local product chart. -/
noncomputable def HasGlobalProductSplit.unstableChartSliceHomeomorph
    (hf : HasGlobalProductSplit r u f) {ε : ℝ} {q : X}
    {h : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) → X}
    (hh : IsLocalProductChart r u f ε h) (hq : h (0, 0) = q)
    (hs_sub : ∀ x : X, localStableSet f ε x ⊆ stableSet f x)
    (hu_sub : ∀ x : X, localUnstableSet f ε x ⊆ unstableSet f x) :
    ↥(unstableSet f q ∩ Set.range h) ≃ₜ EuclideanSpace ℝ (Fin u) := by
  have hinr : Topology.IsEmbedding
      (fun b : EuclideanSpace ℝ (Fin u) ↦ ((0 : EuclideanSpace ℝ (Fin r)), b)) :=
    Function.LeftInverse.isEmbedding (f := Prod.snd) (fun _ ↦ rfl) continuous_snd
      (continuous_const.prodMk continuous_id)
  have hrange : Set.range (fun b : EuclideanSpace ℝ (Fin u) ↦ h (0, b)) =
      unstableSet f q ∩ Set.range h := by
    rw [hf.unstableSet_inter_range_chart hh hq hs_sub hu_sub]; ext z; simp
  exact ((hh.1.isEmbedding.comp hinr).toHomeomorph.trans (Homeomorph.setCongr hrange)).symm

/-- The inverse of `HasGlobalProductSplit.unstableChartSliceHomeomorph` sends `b ∈ E_u` to
`h (0, b)` in the ambient space `X`. -/
@[simp]
lemma HasGlobalProductSplit.coe_unstableChartSliceHomeomorph_symm_apply
    (hf : HasGlobalProductSplit r u f) {ε : ℝ} {q : X}
    {h : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) → X}
    (hh : IsLocalProductChart r u f ε h) (hq : h (0, 0) = q)
    (hs_sub : ∀ x : X, localStableSet f ε x ⊆ stableSet f x)
    (hu_sub : ∀ x : X, localUnstableSet f ε x ⊆ unstableSet f x)
    (b : EuclideanSpace ℝ (Fin u)) :
    ((hf.unstableChartSliceHomeomorph hh hq hs_sub hu_sub).symm b : X) = h (0, b) := rfl

/-- **Euclidean global stable leaf theorem**: every global stable leaf `W^s(f, p₀)` of a
homeomorphism with global product structure of split `(r, u)` is homeomorphic to `E_r`. -/
theorem HasGlobalProductSplit.nonempty_stableSet_homeomorph (hf : HasGlobalProductSplit r u f)
    (p₀ : X) : Nonempty (↥(stableSet f p₀) ≃ₜ EuclideanSpace ℝ (Fin r)) := by
  obtain ⟨ε, hε, r₀, hr₀, hcharts, hcon⟩ := hf.exists_uniform_charts_and_contraction
  have hs_sub := HasGlobalProductSplit.localStableSet_subset_stableSet_of_contraction hcon
  have hu_sub := HasGlobalProductSplit.localUnstableSet_subset_unstableSet_of_contraction hcon
  choose hchart hhchart hchart0 hchart_ball using hcharts
  let δ : ℝ := min ε (r₀ / 2)
  have hδ_pos : 0 < δ := lt_min hε (half_pos hr₀)
  obtain ⟨N₀, hN₀⟩ := hcon δ hδ_pos
  let M₀ : ℕ := N₀ + 1
  let q : ℕ → X := fun n ↦ (f ^ (n : ℤ)) p₀
  let P : ℕ → Set X := fun n ↦ stableSet f p₀ ∩ ⇑(f ^ (n : ℤ)) ⁻¹' Set.range (hchart (q n))
  have hP_pre (n : ℕ) :
      P n = ⇑(f ^ (n : ℤ)) ⁻¹' (stableSet f (q n) ∩ Set.range (hchart (q n))) := by
    ext z; simp only [P, q, mem_inter_iff, mem_preimage, zpow_mem_stableSet_zpow_iff]
  have hδ_in_cut (x : X) : localStableSet f δ x ⊆ stableSet f x ∩ Set.range (hchart x) := by
    intro w hw; refine ⟨hs_sub x (localStableSet_mono (min_le_left _ _) x hw), hchart_ball x ?_⟩
    have hw0 := hw 0; simp only [Nat.cast_zero, zpow_zero, Homeomorph.one_apply] at hw0
    rw [Metric.mem_ball, dist_comm]
    exact hw0.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₀))
  have hP_step (n : ℕ) : P n ⊆ P (n + M₀) := by
    intro z hz; rw [hP_pre] at hz ⊢
    have hcut := hf.stableSet_inter_range_chart (hhchart (q n)) (hchart0 (q n)) hs_sub hu_sub
    have hslice0 : hchart (q n) '' (Set.univ ×ˢ {0}) =
        localStableSet f ε (q n) ∩ Set.range (hchart (q n)) := by
      simpa only [hchart0 (q n)] using ((hhchart (q n)).2 0 0).1
    have hmem_z := mem_preimage.mp hz; rw [hcut, hslice0] at hmem_z
    refine hδ_in_cut (q (n + M₀)) fun k ↦ ?_
    have hk_add (w : X) : (f ^ (k : ℤ)) ((f ^ ((n + M₀ : ℕ) : ℤ)) w) =
        (f ^ ((M₀ + k : ℕ) : ℤ)) ((f ^ (n : ℤ)) w) := by
      rw [← Homeomorph.mul_apply, ← Homeomorph.mul_apply, ← zpow_add, ← zpow_add]
      exact congrArg (fun m : ℤ ↦ (f ^ m) w) (by push_cast; ring)
    dsimp only [q]; rw [hk_add p₀, hk_add z, dist_comm]
    exact (hN₀ (M₀ + k) (by dsimp only [M₀]; omega) ((f ^ (n : ℤ)) p₀)).1 ((f ^ (n : ℤ)) z)
      hmem_z.1
  let V : ℕ → Set X := fun k ↦ P (k * M₀)
  have hV_mono : Monotone V := monotone_nat_of_le_succ fun k ↦ by
    simpa only [V, Nat.succ_mul] using hP_step (k * M₀)
  have hV_cov : (⋃ k, V k) = stableSet f p₀ := by
    refine Subset.antisymm (iUnion_subset fun k _ hz ↦ hz.1) fun y hy ↦ ?_
    obtain ⟨L, hL⟩ := Metric.tendsto_atTop.mp (mem_stableSet_iff.mp hy) δ hδ_pos
    let k : ℕ := L + 1
    refine mem_iUnion.mpr ⟨k, ?_⟩
    change y ∈ P (k * M₀); rw [hP_pre]; refine hδ_in_cut (q (k * M₀)) fun j ↦ ?_
    have hge : L ≤ k * M₀ + j := by
      have h1 : k * 1 ≤ k * M₀ := Nat.mul_le_mul_left k (Nat.le_add_left 1 N₀)
      dsimp only [k] at h1 ⊢; omega
    have hj := hL (k * M₀ + j) hge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hj
    have hsplit (w : X) :
        (f ^ (j : ℤ)) ((f ^ ((k * M₀ : ℕ) : ℤ)) w) = (f ^ ((k * M₀ + j : ℕ) : ℤ)) w := by
      rw [Nat.cast_add, add_comm, zpow_add, Homeomorph.mul_apply]
    dsimp only [q]; rw [hsplit p₀, hsplit y]; exact hj.le
  have hV_open (k : ℕ) : IsOpen ((Subtype.val : ↥(stableSet f p₀) → X) ⁻¹' V k) := by
    have heq : (Subtype.val : ↥(stableSet f p₀) → X) ⁻¹' V k =
        (Subtype.val : ↥(stableSet f p₀) → X) ⁻¹'
          (⇑(f ^ ((k * M₀ : ℕ) : ℤ)) ⁻¹' Set.range (hchart (q (k * M₀)))) := by
      ext ⟨z, hz⟩; simp only [V, P, mem_preimage, mem_inter_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hz, h⟩⟩
    rw [heq]
    exact (((hhchart (q (k * M₀))).1.isOpen_range).preimage
      (f ^ ((k * M₀ : ℕ) : ℤ)).continuous).preimage continuous_subtypeVal
  have hV_cell (k : ℕ) : Nonempty (↥(V k) ≃ₜ EuclideanSpace ℝ (Fin r)) := by
    let n := k * M₀; let fn : X ≃ₜ X := f ^ (n : ℤ); have hpre := hP_pre n
    have hfn_fwd (z : ↥(P n)) : fn z.val ∈ stableSet f (q n) ∩ Set.range (hchart (q n)) :=
      mem_preimage.mp (hpre ▸ z.property)
    have hfn_bwd (w : ↥(stableSet f (q n) ∩ Set.range (hchart (q n)))) : fn.symm w.val ∈ P n := by
      rw [hpre]; change fn (fn.symm w.val) ∈ stableSet f (q n) ∩ Set.range (hchart (q n))
      rw [fn.apply_symm_apply]; exact w.property
    let e_pre : ↥(P n) ≃ₜ ↥(stableSet f (q n) ∩ Set.range (hchart (q n))) :=
      { toFun := fun z ↦ ⟨fn z.val, hfn_fwd z⟩
        invFun := fun w ↦ ⟨fn.symm w.val, hfn_bwd w⟩
        left_inv := fun z ↦ Subtype.ext (fn.symm_apply_apply z.val)
        right_inv := fun w ↦ Subtype.ext (fn.apply_symm_apply w.val)
        continuous_toFun :=
          Continuous.subtype_mk (fn.continuous.comp continuous_subtypeVal) hfn_fwd
        continuous_invFun :=
          Continuous.subtype_mk (fn.symm.continuous.comp continuous_subtypeVal) hfn_bwd }
    exact ⟨e_pre.trans
      (hf.stableChartSliceHomeomorph (hhchart (q n)) (hchart0 (q n)) hs_sub hu_sub)⟩
  exact TopologicalSpace.nonempty_homeomorph_euclideanSpace_of_monotone_subspace_iUnion
    hV_mono hV_cov hV_open hV_cell

/-- **Euclidean global unstable leaf theorem**: every global unstable leaf `W^u(f, p₀)` of a
homeomorphism with global product structure of split `(r, u)` is homeomorphic to `E_u`. -/
theorem HasGlobalProductSplit.nonempty_unstableSet_homeomorph (hf : HasGlobalProductSplit r u f)
    (p₀ : X) : Nonempty (↥(unstableSet f p₀) ≃ₜ EuclideanSpace ℝ (Fin u)) := by
  obtain ⟨e⟩ := hf.symm.nonempty_stableSet_homeomorph p₀
  exact ⟨(Homeomorph.setCongr (unstableSet_eq_stableSet_symm f p₀)).trans e⟩

/-- **Ambient Euclidean homeomorphism**: given any basepoint `p₀ : X`, a metric space `X` carrying
a homeomorphism with global product structure of split `(r, u)` is homeomorphic to `E_{r + u}`. -/
noncomputable def HasGlobalProductSplit.homeomorphEuclideanSpace
    (hf : HasGlobalProductSplit r u f) (p₀ : X) :
    X ≃ₜ EuclideanSpace ℝ (Fin (r + u)) :=
  (hf.leafProdHomeomorph p₀).symm.trans <|
    ((hf.nonempty_stableSet_homeomorph p₀).some.prodCongr
      (hf.nonempty_unstableSet_homeomorph p₀).some).trans
      EuclideanSpace.finAddEquivProd.symm.toHomeomorph

/-- Explicit formula for `HasGlobalProductSplit.homeomorphEuclideanSpace` in terms of global
brackets and the Euclidean leaf homeomorphisms at `p₀`. -/
@[simp]
lemma HasGlobalProductSplit.homeomorphEuclideanSpace_apply
    (hf : HasGlobalProductSplit r u f) (p₀ x : X) :
    hf.homeomorphEuclideanSpace p₀ x =
      EuclideanSpace.finAddEquivProd.symm
        ((hf.nonempty_stableSet_homeomorph p₀).some
            ⟨globalBracket f p₀ x, hf.mem_stableSet_globalBracket p₀ x⟩,
          (hf.nonempty_unstableSet_homeomorph p₀).some
            ⟨globalBracket f x p₀, hf.mem_unstableSet_globalBracket x p₀⟩) := rfl

/-- Nonempty metric spaces carrying a homeomorphism with global product structure of split `(r, u)`
are homeomorphic to `E_{r + u}`. -/
theorem HasGlobalProductSplit.nonempty_homeomorph_euclideanSpace [Nonempty X]
    (hf : HasGlobalProductSplit r u f) :
    Nonempty (X ≃ₜ EuclideanSpace ℝ (Fin (r + u))) :=
  let ⟨p₀⟩ := ‹Nonempty X›; ⟨hf.homeomorphEuclideanSpace p₀⟩

/-- Every nonempty metric space carrying a homeomorphism with global product structure of split
`(r, u)` is contractible. -/
theorem HasGlobalProductSplit.contractibleSpace [Nonempty X]
    (hf : HasGlobalProductSplit r u f) : ContractibleSpace X :=
  let ⟨e⟩ := hf.nonempty_homeomorph_euclideanSpace; e.contractibleSpace

/-- Every nonempty metric space carrying a homeomorphism with global product structure of split
`(r, u)` is simply connected. -/
theorem HasGlobalProductSplit.simplyConnectedSpace [Nonempty X]
    (hf : HasGlobalProductSplit r u f) : SimplyConnectedSpace X := by
  have := hf.contractibleSpace; infer_instance

/-- Every nonempty metric space carrying a homeomorphism with global product structure of split
`(r, u)` is path-connected. -/
theorem HasGlobalProductSplit.pathConnectedSpace [Nonempty X]
    (hf : HasGlobalProductSplit r u f) : PathConnectedSpace X := by
  have := hf.simplyConnectedSpace; infer_instance

/-- Every metric space carrying a homeomorphism with global product structure of split `(r, u)` is
locally path-connected. -/
theorem HasGlobalProductSplit.locallyPathConnectedSpace
    (hf : HasGlobalProductSplit r u f) : LocallyPathConnectedSpace X := by
  by_cases hne : Nonempty X
  · obtain ⟨e⟩ := hf.nonempty_homeomorph_euclideanSpace; exact e.symm.locallyPathConnectedSpace
  · have : IsEmpty X := not_nonempty_iff.mp hne
    exact LocallyPathConnectedSpace.of_bases (p := fun _ (_ : Unit) ↦ True)
      (s := fun _ _ ↦ ∅) (fun x ↦ (IsEmpty.false x).elim) (fun x ↦ (IsEmpty.false x).elim)

end LeafExhaustion

/-! ### 2. Franks periodic-point uniqueness, universal covers, and compact quotients -/

section FranksPeriodicAndCovers

variable {X : Type*} [MetricSpace X] {r u : ℕ} {f : X ≃ₜ X}

/-- **Franks periodic-point uniqueness**: under global product structure, any two periodic points
`p, q ∈ Per(f)` coincide. -/
theorem HasGlobalProductSplit.eq_of_mem_periodicPts (hf : HasGlobalProductSplit r u f)
    {p q : X} (hp : p ∈ Function.periodicPts ⇑f) (hq : q ∈ Function.periodicPts ⇑f) :
    p = q := by
  obtain ⟨m, hm_pos, hpm⟩ := hp; obtain ⟨k, hk_pos, hqk⟩ := hq
  let N : ℕ := m * k
  have hpN_iter : (⇑f)^[N] p = p := hpm.mul_const k
  have hqN_iter : (⇑f)^[N] q = q := by simpa only [N, Nat.mul_comm] using (hqk.mul_const m).eq
  let z : X := globalBracket f p q
  have hpow_z (ℓ : ℕ) : (f ^ ((ℓ * N : ℕ) : ℤ)) p = p ∧ (f ^ ((ℓ * N : ℕ) : ℤ)) q = q := by
    induction ℓ with
    | zero => simp
    | succ ℓ ih =>
      have hstep (w : X) :
          (f ^ (((ℓ + 1) * N : ℕ) : ℤ)) w = (⇑f)^[N] ((f ^ ((ℓ * N : ℕ) : ℤ)) w) := by
        rw [Nat.succ_mul, Nat.cast_add, add_comm, zpow_add, Homeomorph.mul_apply,
          homeomorph_zpow_natCast_eq_iterate]
      rw [hstep p, hstep q, ih.1, ih.2, hpN_iter, hqN_iter]; exact ⟨rfl, rfl⟩
  have hz_pos (ℓ : ℕ) : (f ^ ((ℓ * N : ℕ) : ℤ)) z = z := by
    dsimp only [z]; rw [hf.zpow_globalBracket, (hpow_z ℓ).1, (hpow_z ℓ).2]
  have hz_neg (ℓ : ℕ) : (f ^ (-((ℓ * N : ℕ) : ℤ))) z = z :=
    (f ^ ((ℓ * N : ℕ) : ℤ)).injective <| by
      rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Homeomorph.one_apply,
        hz_pos ℓ]
  have hq_neg (ℓ : ℕ) : (f ^ (-((ℓ * N : ℕ) : ℤ))) q = q :=
    (f ^ ((ℓ * N : ℕ) : ℤ)).injective <| by
      rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Homeomorph.one_apply,
        (hpow_z ℓ).2]
  have hsubseq : Tendsto (fun ℓ : ℕ ↦ ℓ * N) atTop atTop :=
    StrictMono.tendsto_atTop fun _ _ hab ↦
      Nat.mul_lt_mul_of_pos_right hab (Nat.mul_pos hm_pos hk_pos)
  have hpz : p = z := by
    have htend := (mem_stableSet_iff.mp (hf.mem_stableSet_globalBracket p q)).comp hsubseq
    have hconst : (fun ℓ : ℕ ↦ dist ((f ^ ((ℓ * N : ℕ) : ℤ)) p) ((f ^ ((ℓ * N : ℕ) : ℤ)) z)) =
        fun _ : ℕ ↦ dist p z := funext fun ℓ ↦ by rw [(hpow_z ℓ).1, hz_pos ℓ]
    rw [Function.comp_def, hconst] at htend
    exact dist_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds htend)
  have hqz : q = z := by
    have htend := (mem_unstableSet_iff.mp (hf.mem_unstableSet_globalBracket p q)).comp hsubseq
    have hconst : (fun ℓ : ℕ ↦ dist ((f ^ (-((ℓ * N : ℕ) : ℤ))) q) ((f ^ (-((ℓ * N : ℕ) : ℤ))) z)) =
        fun _ : ℕ ↦ dist q z := funext fun ℓ ↦ by rw [hq_neg ℓ, hz_neg ℓ]
    rw [Function.comp_def, hconst] at htend
    exact dist_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds htend)
  exact hpz.trans hqz.symm

/-- Under global product structure, `Function.periodicPts ⇑f` has at most one element. -/
theorem HasGlobalProductSplit.subsingleton_periodicPts (hf : HasGlobalProductSplit r u f) :
    (Function.periodicPts ⇑f).Subsingleton := fun _ hp _ hq ↦ hf.eq_of_mem_periodicPts hp hq

/-- Under global product structure, `Function.fixedPoints ⇑f` has at most one element. -/
theorem HasGlobalProductSplit.subsingleton_fixedPoints (hf : HasGlobalProductSplit r u f) :
    (Function.fixedPoints ⇑f).Subsingleton :=
  hf.subsingleton_periodicPts.anti fun _ hx ↦ ⟨1, Nat.one_pos, hx⟩

/-- **Deck centralizer triviality**: if `P : X → M` is a covering map, `p₀ : X` is fixed by `f^k`
(`k ≥ 1`), and `γ ∈ deck(P)` commutes with `f^k`, then `γ = 1`. -/
theorem HasGlobalProductSplit.deck_eq_one_of_commute (hf : HasGlobalProductSplit r u f)
    {M : Type*} [TopologicalSpace M] {P : X → M} (hP : IsCoveringMap P) {p₀ : X} {k : ℕ}
    (hk : 0 < k) (hp₀ : (f ^ k) p₀ = p₀) (γ : deck P)
    (hcomm : ∀ x : X, γ.val ((f ^ k) x) = (f ^ k) (γ.val x)) : γ = 1 := by
  have : Nonempty X := ⟨p₀⟩; have : PathConnectedSpace X := hf.pathConnectedSpace
  have hp₀_per : p₀ ∈ Function.periodicPts ⇑f :=
    ⟨k, hk, (homeomorph_pow_eq_iterate f k p₀).symm.trans hp₀⟩
  have hγp₀_per : γ.val p₀ ∈ Function.periodicPts ⇑f :=
    ⟨k, hk, (homeomorph_pow_eq_iterate f k (γ.val p₀)).symm.trans
      ((hcomm p₀).symm.trans (congrArg γ.val hp₀))⟩
  exact TauCeti.Deck.eq_of_apply_eq hP γ 1 (hf.eq_of_mem_periodicPts hγp₀_per hp₀_per)

/-- **Universal-cover promotion**: if `X` is nonempty, `f : X ≃ₜ X` has global product structure
of split `(r, u)`, and `P : X → M` is a surjective covering map, then `P` is a universal covering
map. -/
theorem HasGlobalProductSplit.isUniversalCoveringMap [Nonempty X]
    (hf : HasGlobalProductSplit r u f) {M : Type*} [TopologicalSpace M] {P : X → M}
    (hP : IsCoveringMap P) (hsurj : Function.Surjective P) :
    TopologicalSpace.IsUniversalCoveringMap P := by
  have := hf.simplyConnectedSpace; have := hf.locallyPathConnectedSpace
  have := hf.pathConnectedSpace; have := hsurj.pathConnectedSpace hP.continuous
  exact TopologicalSpace.isUniversalCoveringMap_iff.mpr
    ⟨hP, inferInstance, inferInstance, inferInstance⟩

/-- Under global product structure of split `(r, u)` on nonempty `X`, any target `M` of a
surjective covering map `P : X → M` admits an `(r + u)`-dimensional Euclidean universal cover. -/
theorem HasGlobalProductSplit.admitsEuclideanUniversalCover [Nonempty X]
    (hf : HasGlobalProductSplit r u f) {M : Type*} [TopologicalSpace M] {P : X → M}
    (hP : IsCoveringMap P) (hsurj : Function.Surjective P) :
    TopologicalSpace.AdmitsEuclideanUniversalCover (r + u) M :=
  TopologicalSpace.admitsEuclideanUniversalCover_of_isUniversalCoveringMap
    (hf.isUniversalCoveringMap hP hsurj) hf.nonempty_homeomorph_euclideanSpace

/-- Under global product structure of split `(r, u)` on nonempty `X`, any target `M` of a
surjective covering map `P : X → M` admits a contractible universal cover. -/
theorem HasGlobalProductSplit.admitsContractibleUniversalCover [Nonempty X]
    (hf : HasGlobalProductSplit r u f) {M : Type*} [TopologicalSpace M] {P : X → M}
    (hP : IsCoveringMap P) (hsurj : Function.Surjective P) :
    TopologicalSpace.AdmitsContractibleUniversalCover M :=
  (hf.admitsEuclideanUniversalCover hP hsurj).admitsContractibleUniversalCover

/-- **Infinite deck group on compact quotients**: if `X` is nonempty, `f` has global product
structure of split `(r, u)` with `1 ≤ r + u`, and `P : X → M` is a surjective covering map onto a
compact space `M`, then `deck P` is infinite. -/
theorem HasGlobalProductSplit.infinite_deck_of_compactSpace [Nonempty X]
    (hf : HasGlobalProductSplit r u f) (hdim : 1 ≤ r + u) {M : Type*} [TopologicalSpace M]
    [CompactSpace M] {P : X → M} (hP : IsCoveringMap P) (hsurj : Function.Surjective P) :
    Infinite (deck P) := by
  rw [← not_finite_iff_infinite]; intro _
  have hU := hf.isUniversalCoveringMap hP hsurj
  have := hf.pathConnectedSpace
  have hfin_fibers : ∀ z : M, Finite ↥(P ⁻¹' {z}) := fun z ↦ by
    obtain ⟨x, rfl⟩ := hsurj z
    exact Finite.of_equiv (deck P) (TauCeti.Deck.deckEquivFiber hP hU.isRegular ⟨x, rfl⟩)
  have : CompactSpace X := isCompact_univ_iff.mp
    (by simpa using (hP.isProperMap hfin_fibers).isCompact_preimage isCompact_univ)
  obtain ⟨e⟩ := hf.nonempty_homeomorph_euclideanSpace
  have : NeZero (r + u) := ⟨by omega⟩
  exact not_compactSpace_iff.mpr inferInstance e.compactSpace

/-- **Infinite fundamental group on compact quotients**: if `X` is nonempty, `f` has global product
structure of split `(r, u)` with `1 ≤ r + u`, and `P : X → M` is a surjective covering map onto a
compact space `M`, then `π₁(M, x₀)` is infinite for every `x₀ : M`. -/
theorem HasGlobalProductSplit.infinite_fundamentalGroup_of_compactSpace [Nonempty X]
    (hf : HasGlobalProductSplit r u f) (hdim : 1 ≤ r + u) {M : Type*} [TopologicalSpace M]
    [CompactSpace M] {P : X → M} (hP : IsCoveringMap P) (hsurj : Function.Surjective P)
    (x₀ : M) : Infinite (FundamentalGroup M x₀) := by
  have hU := hf.isUniversalCoveringMap hP hsurj
  have := hf.infinite_deck_of_compactSpace hdim hP hsurj
  obtain ⟨e₀, rfl⟩ := hsurj x₀
  exact Infinite.of_injective _ (hU.deckMulEquivFundamentalGroup e₀).injective

/-- **Non-simple-connectivity of compact quotients**: if `X` is nonempty, `f` has global product
structure of split `(r, u)` with `1 ≤ r + u`, and `P : X → M` is a surjective covering map onto a
compact space `M`, then `M` is not simply connected. -/
theorem HasGlobalProductSplit.not_simplyConnectedSpace_of_compactSpace [Nonempty X]
    (hf : HasGlobalProductSplit r u f) (hdim : 1 ≤ r + u) {M : Type*} [TopologicalSpace M]
    [CompactSpace M] {P : X → M} (hP : IsCoveringMap P) (hsurj : Function.Surjective P) :
    ¬ SimplyConnectedSpace M := by
  intro _
  obtain ⟨e₀⟩ := ‹Nonempty X›
  have := hf.infinite_fundamentalGroup_of_compactSpace hdim hP hsurj (P e₀)
  exact not_subsingleton (FundamentalGroup M (P e₀)) inferInstance

end FranksPeriodicAndCovers

end Dynamics
