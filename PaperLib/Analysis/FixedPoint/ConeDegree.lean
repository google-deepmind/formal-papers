module

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiCone
public import PaperLib.Analysis.FixedPoint.KrasnoselskiiOpen

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Geometry.Manifold.HasGroupoid
import Mathlib.Topology.TietzeExtension
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.OpenEmbedding
import TauCeti.Analysis.Convex.PartitionOfUnity

/-!
# Cone Degree Theory and the Guo–Lakshmikantham Shell Fixed-Point Theorem

This module establishes the finite-dimensional local-degree excision, compact-zero homotopy, and
Hilbert convex-projection extension machinery needed to prove the Guo–Lakshmikantham cone shell
fixed-point theorem for completely continuous operators on proper closed convex cones in real normed
vector spaces.

## Main declarations

- `FixedPoint.isCompletelyContinuousOn_id_Icc`, `FixedPoint.not_isCompletelyContinuousOn_inv_Ioc`:
  elementary 1D examples and non-examples of `IsCompletelyContinuousOn`.
- `FixedPoint.exists_fixedPoint_coneShell_of_ray`,
  `FixedPoint.exists_fixedPoint_coneShell_of_ray_of_isCompletelyContinuousOn`,
  `FixedPoint.exists_fixedPoint_coneAnnulus_of_ray_norm_le`,
  `FixedPoint.exists_fixedPoint_coneAnnulus_of_ray_norm_le_of_isCompletelyContinuousOn`: the
  Guo–Lakshmikantham / O'Regan fixed-point theorem for cone shells $K \cap (\overline{\Lambda}_2
  \setminus \Lambda_1)$ with bounded outer open set $\Lambda_2$ and annular shells
  $K \cap (\overline{B}_R(0) \setminus B_r(0))$.
- `FixedPoint.exists_counterexample_coneShell_without_isBounded`: sharpness counterexample showing
  the boundedness hypothesis on $\Lambda_2$ cannot be omitted.

## References

* Xiaoxiao Cui, Yonghui Xia, *Second-order differential equation with indefinite and repulsive
  singularities*, arXiv:2204.03908 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory Filter Function Metric Module Set Topology
open scoped NNReal

namespace FixedPoint

section CompletelyContinuousOn

export _root_ (IsCompletelyContinuousOn isCompletelyContinuousOn_def
  isCompletelyContinuousOn_iff isCompletelyContinuousOn_const)

namespace IsCompletelyContinuousOn
export _root_.IsCompletelyContinuousOn (continuousOn isCompact_closure_image mono)
end IsCompletelyContinuousOn

/-- Non-vacuity witness: `id` is completely continuous on `[0, 1] ⊆ ℝ`. -/
lemma isCompletelyContinuousOn_id_Icc :
    IsCompletelyContinuousOn (id : ℝ → ℝ) (Icc 0 1) := by
  refine ⟨continuousOn_id, fun b hb _ ↦ ?_⟩
  rw [image_id]
  exact isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hb isClosed_Icc)

/-- Non-tautology witness: `x ↦ x⁻¹` is not completely continuous on `(0, 1] ⊆ ℝ`. -/
lemma not_isCompletelyContinuousOn_inv_Ioc :
    ¬ IsCompletelyContinuousOn (fun x : ℝ ↦ x⁻¹) (Ioc 0 1) := by
  intro h
  have hcomp := h.isCompact_closure_image Subset.rfl (isBounded_Ioc (0 : ℝ) 1)
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : ℝ)
  set n : ℕ := Nat.floor (max R 0) + 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_inv : (n : ℝ)⁻¹ ∈ Ioc (0 : ℝ) 1 := by
    refine ⟨inv_pos.mpr hn_pos, inv_le_one_of_one_le₀ ?_⟩
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    exact this
  have himg : ((n : ℝ)⁻¹)⁻¹ ∈ closure ((fun x : ℝ ↦ x⁻¹) '' Ioc (0 : ℝ) 1) :=
    subset_closure ⟨(n : ℝ)⁻¹, hn_inv, rfl⟩
  have hmem := hR himg
  rw [inv_inv, mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg hn_pos.le] at hmem
  have hfloor : max R 0 < (n : ℝ) := by
    dsimp [n]
    push_cast
    linarith [Nat.lt_floor_add_one (max R 0)]
  linarith [le_max_left R 0]

end CompletelyContinuousOn

section FiniteDimDegreeHelpers

private def metricProjConvex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {C : Set H} (hC_ne : C.Nonempty) (hC_comp : IsComplete C) (hC_conv : Convex ℝ C)
    (u : H) : H :=
  (exists_norm_eq_iInf_of_complete_convex hC_ne hC_comp hC_conv u).choose

private lemma metricProjConvex_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {C : Set H} (hC_ne : C.Nonempty) (hC_comp : IsComplete C) (hC_conv : Convex ℝ C)
    (u : H) : metricProjConvex hC_ne hC_comp hC_conv u ∈ C :=
  (exists_norm_eq_iInf_of_complete_convex hC_ne hC_comp hC_conv u).choose_spec.1

private lemma inner_sub_metricProjConvex_le_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {C : Set H} (hC_ne : C.Nonempty) (hC_comp : IsComplete C)
    (hC_conv : Convex ℝ C) (u : H) {w : H} (hw : w ∈ C) :
    inner ℝ (u - metricProjConvex hC_ne hC_comp hC_conv u)
      (w - metricProjConvex hC_ne hC_comp hC_conv u) ≤ 0 := by
  have heq := (exists_norm_eq_iInf_of_complete_convex hC_ne hC_comp hC_conv u).choose_spec.2
  have hmem := metricProjConvex_mem hC_ne hC_comp hC_conv u
  exact (norm_eq_iInf_iff_real_inner_le_zero hC_conv hmem).mp heq w hw

private lemma metricProjConvex_eq_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {C : Set H} (hC_ne : C.Nonempty) (hC_comp : IsComplete C) (hC_conv : Convex ℝ C)
    {u : H} (hu : u ∈ C) : metricProjConvex hC_ne hC_comp hC_conv u = u := by
  have hle := inner_sub_metricProjConvex_le_zero hC_ne hC_comp hC_conv u hu
  have hsq : ‖u - metricProjConvex hC_ne hC_comp hC_conv u‖ ^ 2 ≤ 0 := by
    rwa [real_inner_self_eq_norm_sq] at hle
  have hnorm0 : ‖u - metricProjConvex hC_ne hC_comp hC_conv u‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (u - metricProjConvex hC_ne hC_comp hC_conv u)])
      (norm_nonneg _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm

private lemma lipschitzWith_metricProjConvex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {C : Set H} (hC_ne : C.Nonempty) (hC_comp : IsComplete C)
    (hC_conv : Convex ℝ C) :
    LipschitzWith 1 (metricProjConvex hC_ne hC_comp hC_conv) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  set P := metricProjConvex hC_ne hC_comp hC_conv
  have hPu : inner ℝ (u - P u) (P v - P u) ≤ 0 :=
    inner_sub_metricProjConvex_le_zero hC_ne hC_comp hC_conv u
      (metricProjConvex_mem hC_ne hC_comp hC_conv v)
  have hPv : inner ℝ (v - P v) (P u - P v) ≤ 0 :=
    inner_sub_metricProjConvex_le_zero hC_ne hC_comp hC_conv v
      (metricProjConvex_mem hC_ne hC_comp hC_conv u)
  have hsub : inner ℝ (P u - P v) (P u - P v) ≤ inner ℝ (u - v) (P u - P v) := by
    have hid : inner ℝ (u - v) (P u - P v) - inner ℝ (P u - P v) (P u - P v) =
        -(inner ℝ (u - P u) (P v - P u) + inner ℝ (v - P v) (P u - P v)) := by
      have h1 : inner ℝ (u - P u) (P v - P u) = -inner ℝ (u - P u) (P u - P v) := by
        rw [← neg_sub (P u) (P v), inner_neg_right]
      have h2 : inner ℝ (v - P v) (P u - P v) = -inner ℝ (-(v - P v)) (P u - P v) := by
        rw [inner_neg_left, neg_neg]
      rw [h1, h2]
      have hsum : (u - v) - (P u - P v) = (u - P u) - (v - P v) := by abel
      rw [← inner_sub_left, hsum, sub_eq_add_neg, inner_add_left]
      ring
    linarith
  have hsq : ‖P u - P v‖ ^ 2 ≤ ‖u - v‖ * ‖P u - P v‖ := by
    calc ‖P u - P v‖ ^ 2 = inner ℝ (P u - P v) (P u - P v) :=
          (real_inner_self_eq_norm_sq _).symm
      _ ≤ inner ℝ (u - v) (P u - P v) := hsub
      _ ≤ ‖u - v‖ * ‖P u - P v‖ := real_inner_le_norm _ _
  by_cases hzero : ‖P u - P v‖ = 0
  · rw [hzero]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by simpa [sq] using hsq)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero))

private lemma continuous_metricProjConvex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {C : Set H} (hC_ne : C.Nonempty) (hC_comp : IsComplete C)
    (hC_conv : Convex ℝ C) :
    Continuous (metricProjConvex hC_ne hC_comp hC_conv) :=
  (lipschitzWith_metricProjConvex hC_ne hC_comp hC_conv).continuous

private lemma euclideanSpace_tietzeExtension (d : ℕ) :
    TietzeExtension (EuclideanSpace ℝ (Fin d)) :=
  TietzeExtension.of_homeo (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph

private lemma exists_continuous_extension_mapsTo_convexHull {d : ℕ}
    {S D : Set (EuclideanSpace ℝ (Fin d))} (hS_fin : S.Finite) (hS_ne : S.Nonempty)
    (hD_closed : IsClosed D) {g : D → EuclideanSpace ℝ (Fin d)} (hg_cont : Continuous g)
    (hg_mem : ∀ x : D, g x ∈ convexHull ℝ S) :
    ∃ F : C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d)),
      (∀ x, F x ∈ convexHull ℝ S) ∧ (∀ x : D, F x = g x) := by
  have : TietzeExtension (EuclideanSpace ℝ (Fin d)) := euclideanSpace_tietzeExtension d
  let gC : C(D, EuclideanSpace ℝ (Fin d)) := ⟨g, hg_cont⟩
  obtain ⟨gExt, hgExt⟩ := ContinuousMap.exists_restrict_eq hD_closed gC
  let C : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ S
  have hC_comp : IsCompact C := hS_fin.isCompact_convexHull (𝕜 := ℝ)
  have hC_compl : IsComplete C := hC_comp.isClosed.isComplete
  have hC_conv : Convex ℝ C := convex_convexHull ℝ S
  have hC_ne : C.Nonempty := hS_ne.mono (subset_convexHull ℝ S)
  let π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    metricProjConvex hC_ne hC_compl hC_conv
  refine ⟨⟨fun x ↦ π (gExt x),
    (continuous_metricProjConvex hC_ne hC_compl hC_conv).comp gExt.continuous⟩, ?_, ?_⟩
  · intro x
    exact metricProjConvex_mem hC_ne hC_compl hC_conv (gExt x)
  · intro x
    have hx : gExt x = g x := congrArg (fun f : C(D, EuclideanSpace ℝ (Fin d)) ↦ f x) hgExt
    dsimp [π]
    rw [hx]
    exact metricProjConvex_eq_self hC_ne hC_compl hC_conv (hg_mem x)

private lemma localDegree_eq_of_homotopy_of_isCompact_snd
    {M N E F : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
    {n : ℕ} (o : TauCeti.HomologicalOrientation M E n)
    (o' : TauCeti.HomologicalOrientation N F n)
    (hE : Module.finrank ℝ E = n) (hF : Module.finrank ℝ F = n)
    {f₀ f₁ : C(M, N)} (H : f₀.Homotopy f₁) {y : N}
    (hA : IsCompact (Prod.snd '' (H ⁻¹' {y}))) :
    o.localDegree o' hE f₀ y = o.localDegree o' hE f₁ y := by
  set A : Set M := Prod.snd '' (H ⁻¹' {y})
  have h₀ : f₀ ⁻¹' {y} ⊆ A := fun x hx ↦ ⟨(0, x), by simpa using hx, rfl⟩
  have h₁ : f₁ ⁻¹' {y} ⊆ A := fun x hx ↦ ⟨(1, x), by simpa using hx, rfl⟩
  have hdeg (g : C(M, N)) (hg : g ⁻¹' {y} ⊆ A) :
      TauCeti.localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) g hg n
          (o.fundamentalClassOn hE hA) =
        o.localDegree o' hE g y • (o' y).val := by
    have hc : IsCompact (g ⁻¹' {y}) :=
      hA.of_isClosed_subset (isClosed_singleton.preimage g.continuous) hg
    rw [← o.localHomologyMap_fundamentalClassOn_preimage_singleton o' hE g hc,
      ← o.localHomologyRestriction_fundamentalClassOn_of_subset hE hA hc hg,
      ← ModuleCat.comp_apply, TauCeti.localHomologyRestriction_comp_localHomologyMap]
  have hmap : TauCeti.localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f₀ h₀ n =
      TauCeti.localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f₁ h₁ n :=
    TauCeti.localHomologyMap_eq_of_homotopy (ModuleCat.of ℤ (ULift.{0} ℤ)) H
      (S := A) (T := {y}) (fun t x hx hHx ↦ hx ⟨(t, x), hHx, rfl⟩) h₀ h₁ n
  have h := hdeg f₀ h₀
  rw [hmap, hdeg f₁ h₁] at h
  exact o'.zsmul_left_injective hF y h.symm

private lemma localDegree_subtypeVal_of_mem {d : ℕ}
    (oF : TauCeti.HomologicalOrientation (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ U) :
    let : Nonempty U := ⟨⟨z, hz⟩⟩
    let : ChartedSpace (EuclideanSpace ℝ (Fin d)) U :=
      hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    (oF.comap hU.isOpenEmbedding_subtypeVal).localDegree oF finrank_euclideanSpace_fin
      ⟨Subtype.val, continuous_subtypeVal⟩ z = 1 := by
  intro _ _
  let oU := oF.comap hU.isOpenEmbedding_subtypeVal
  let j : C(U, EuclideanSpace ℝ (Fin d)) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hpre : j ⁻¹' {z} = {⟨z, hz⟩} := by
    ext x
    simp [j, Subtype.ext_iff]
  have hcomp : IsCompact (j ⁻¹' {z}) := by
    rw [hpre]
    exact isCompact_singleton
  rw [TauCeti.HomologicalOrientation.localDegree_eq_iff oU oF finrank_euclideanSpace_fin
    finrank_euclideanSpace_fin j hcomp, one_smul]
  rw [← oU.localHomologyRestriction_fundamentalClassOn_of_subset finrank_euclideanSpace_fin
      (isCompact_singleton (x := (⟨z, hz⟩ : U))) hcomp hpre.subset,
    ← ModuleCat.comp_apply,
    TauCeti.localHomologyRestriction_comp_localHomologyMap _ j hpre.subset (subset_refl _) d,
    oU.fundamentalClassOn_singleton finrank_euclideanSpace_fin ⟨z, hz⟩ isCompact_singleton,
    TauCeti.HomologicalOrientation.comap_apply]
  exact hU.isOpenEmbedding_subtypeVal.localHomologyMap_localOrientationEquiv_symm ⟨z, hz⟩
    (oF z) _

private lemma localDegree_restrict_open_subset {d : ℕ}
    (oF : TauCeti.HomologicalOrientation (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) d)
    {U₁ U₂ : Set (EuclideanSpace ℝ (Fin d))} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (h12 : U₁ ⊆ U₂) [Nonempty U₁]
    (f₂ : C(U₂, EuclideanSpace ℝ (Fin d))) {y : EuclideanSpace ℝ (Fin d)}
    (hK₂ : IsCompact (f₂ ⁻¹' {y}))
    (hsub : ∀ x : U₂, f₂ x = y → (x : EuclideanSpace ℝ (Fin d)) ∈ U₁) :
    let : Nonempty U₂ := ⟨⟨(Classical.arbitrary U₁).val, h12 (Classical.arbitrary U₁).property⟩⟩
    let : ChartedSpace (EuclideanSpace ℝ (Fin d)) U₁ :=
      hU₁.isOpenEmbedding_subtypeVal.singletonChartedSpace
    let : ChartedSpace (EuclideanSpace ℝ (Fin d)) U₂ :=
      hU₂.isOpenEmbedding_subtypeVal.singletonChartedSpace
    (oF.comap hU₁.isOpenEmbedding_subtypeVal).localDegree oF finrank_euclideanSpace_fin
        (f₂.comp (ContinuousMap.inclusion h12)) y =
      (oF.comap hU₂.isOpenEmbedding_subtypeVal).localDegree oF finrank_euclideanSpace_fin f₂ y := by
  intro _ _ _
  let o₁ := oF.comap hU₁.isOpenEmbedding_subtypeVal
  let o₂ := oF.comap hU₂.isOpenEmbedding_subtypeVal
  let j : C(U₁, U₂) := ContinuousMap.inclusion h12
  let f₁ : C(U₁, EuclideanSpace ℝ (Fin d)) := f₂.comp j
  have hj_emb : Topology.IsEmbedding j := Topology.IsEmbedding.inclusion h12
  have hj_inj : Function.Injective j := hj_emb.injective
  have hj_range : f₂ ⁻¹' {y} ⊆ range j := fun x hx ↦
    ⟨⟨x.val, hsub x (by simpa using hx)⟩, Subtype.ext rfl⟩
  have hpre12 : j ⁻¹' (f₂ ⁻¹' {y}) = f₁ ⁻¹' {y} := rfl
  have hK₁ : IsCompact (f₁ ⁻¹' {y}) := by
    rw [← hpre12]
    exact (hj_emb.isInducing.isCompact_preimage_iff hj_range).mpr hK₂
  let R := ModuleCat.of ℤ (ULift.{0} ℤ)
  have hfund : TauCeti.localHomologyMap R j hpre12.subset d
      (o₁.fundamentalClassOn finrank_euclideanSpace_fin hK₁) =
      o₂.fundamentalClassOn finrank_euclideanSpace_fin hK₂ := by
    refine o₂.eq_fundamentalClassOn finrank_euclideanSpace_fin hK₂ fun x₂ hx₂ ↦ ?_
    obtain ⟨x₁, rfl⟩ := hj_range hx₂
    have hjx : j ⁻¹' {j x₁} ⊆ {x₁} := fun z hz ↦
      hj_inj (mem_singleton_iff.mp hz)
    have hx₁ : x₁ ∈ f₁ ⁻¹' {y} := hx₂
    have hnat1 := TauCeti.localHomologyMap_comp_localHomologyRestriction R j
      (singleton_subset_iff.mpr hx₂) hpre12.subset d
    rw [← ModuleCat.comp_apply, hnat1]
    have hnat2 := TauCeti.localHomologyRestriction_comp_localHomologyMap R j
      (singleton_subset_iff.mpr hx₁) hjx d
    rw [← hnat2, ModuleCat.comp_apply,
      o₁.localHomologyRestriction_fundamentalClassOn finrank_euclideanSpace_fin hK₁ hx₁]
    simp only [o₁, o₂, TauCeti.HomologicalOrientation.comap_apply]
    exact hU₂.localHomologyMap_inclusion_localOrientationEquiv_symm hU₁ h12 x₁.property
        (oF x₁.val) hjx
  refine (TauCeti.HomologicalOrientation.localDegree_eq_iff o₁ oF finrank_euclideanSpace_fin
    finrank_euclideanSpace_fin f₁ hK₁).mpr ?_
  rw [← TauCeti.HomologicalOrientation.localHomologyMap_fundamentalClassOn_preimage_singleton
      o₂ oF finrank_euclideanSpace_fin f₂ hK₂, ← hfund, ← ModuleCat.comp_apply,
    TauCeti.localHomologyMap_comp]

private lemma isCompact_snd_homotopy_preimage_of_frontier {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hU_comp : IsCompact (closure U))
    {H : C(unitInterval × EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d))}
    {y : EuclideanSpace ℝ (Fin d)}
    (hfront : ∀ (t : unitInterval) (x : EuclideanSpace ℝ (Fin d)),
      x ∈ frontier U → H (t, x) ≠ y) :
    let Hsub : C(unitInterval × U, EuclideanSpace ℝ (Fin d)) :=
      H.comp ⟨fun p ↦ (p.1, p.2.val),
        continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)⟩
    IsCompact (Prod.snd '' (Hsub ⁻¹' {y})) := by
  intro Hsub
  let Z : Set (unitInterval × EuclideanSpace ℝ (Fin d)) :=
    {p | p.2 ∈ closure U ∧ H p = y}
  have hZ_closed : IsClosed Z :=
    (isClosed_closure.preimage continuous_snd).inter (isClosed_singleton.preimage H.continuous)
  have hZ_sub : Z ⊆ (univ : Set unitInterval) ×ˢ closure U := fun p hp ↦ ⟨mem_univ p.1, hp.1⟩
  have hZ_comp : IsCompact Z :=
    (isCompact_univ.prod hU_comp).of_isClosed_subset hZ_closed hZ_sub
  let ZF : Set (EuclideanSpace ℝ (Fin d)) := Prod.snd '' Z
  have hZF_comp : IsCompact ZF := hZ_comp.image continuous_snd
  have hZF_sub : ZF ⊆ U := by
    rintro x ⟨⟨t, z⟩, ⟨hz_cl, hHz⟩, rfl⟩
    by_contra hnot
    exact hfront t z ⟨hz_cl, by simpa [hU.interior_eq] using hnot⟩ hHz
  have hpre : Prod.snd '' (Hsub ⁻¹' {y}) = (Subtype.val : U → EuclideanSpace ℝ (Fin d)) ⁻¹' ZF := by
    ext z
    constructor
    · rintro ⟨⟨t, u⟩, hz, rfl⟩
      exact ⟨(t, u.val), ⟨subset_closure u.property, by simpa [Hsub] using hz⟩, rfl⟩
    · rintro ⟨⟨t, w⟩, ⟨_, hHz⟩, hwz⟩
      refine ⟨(t, z), ?_, rfl⟩
      simpa [Hsub, ← hwz] using hHz
  rw [hpre]
  have hZF_range : ZF ⊆ range (Subtype.val : U → EuclideanSpace ℝ (Fin d)) := by
    simpa only [Subtype.range_coe] using hZF_sub
  exact (Topology.IsInducing.subtypeVal.isCompact_preimage_iff hZF_range).mpr hZF_comp

private lemma finiteDim_coneShell_contradiction {d : ℕ}
    {K U₁ U₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsProperConvexCone K) (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ U₁) (h12 : closure U₁ ⊆ U₂)
    (hU₂_bdd : Bornology.IsBounded U₂)
    {F : C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d))}
    (hF_K : ∀ x, F x ∈ K)
    (hF_nofp : ∀ x ∈ closure U₂ \ U₁, F x ≠ x)
    (h_front₂ : ∀ x ∈ K ∩ frontier U₂, ∀ θ ∈ Icc (0 : ℝ) 1, x ≠ θ • F x)
    {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀K : y₀ ∈ K) (hy₀_ne : y₀ ≠ 0)
    (h_front₁ : ∀ x ∈ K ∩ frontier U₁, ∀ c : ℝ, 0 ≤ c → x ≠ F x + c • y₀) :
    False := by
  have : Nonempty U₁ := ⟨⟨0, h0⟩⟩
  have : Nonempty U₂ := ⟨⟨0, h12 (subset_closure h0)⟩⟩
  let : ChartedSpace (EuclideanSpace ℝ (Fin d)) U₁ :=
    hU₁.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin d)) U₂ :=
    hU₂.isOpenEmbedding_subtypeVal.singletonChartedSpace
  have hcl₂_comp : IsCompact (closure U₂) := hU₂_bdd.isCompact_closure
  have hcl₁_comp : IsCompact (closure U₁) :=
    hcl₂_comp.of_isClosed_subset isClosed_closure (closure_mono (subset_closure.trans h12))
  obtain ⟨oF⟩ := TauCeti.HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := EuclideanSpace ℝ (Fin d)) (E := EuclideanSpace ℝ (Fin d)) finrank_euclideanSpace_fin
  let o₁ := oF.comap hU₁.isOpenEmbedding_subtypeVal
  let o₂ := oF.comap hU₂.isOpenEmbedding_subtypeVal
  -- Step 1: Homotopy `H₂(t, x) = x - t • F x` on `U₂` from `id` to `id - F`.
  let gId₂ : C(U₂, EuclideanSpace ℝ (Fin d)) := ⟨Subtype.val, continuous_subtypeVal⟩
  let gSubF₂ : C(U₂, EuclideanSpace ℝ (Fin d)) :=
    ⟨fun x ↦ x.val - F x.val, continuous_subtypeVal.sub (F.continuous.comp continuous_subtypeVal)⟩
  let H₂Amb : C(unitInterval × EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d)) :=
    ⟨fun p ↦ p.2 - (p.1 : ℝ) • F p.2,
      continuous_snd.sub ((continuous_subtypeVal.comp continuous_fst).smul
        (F.continuous.comp continuous_snd))⟩
  let H₂Hom : gId₂.Homotopy gSubF₂ :=
    { toFun := fun p ↦ H₂Amb (p.1, p.2.val)
      continuous_toFun := H₂Amb.continuous.comp
        (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
      map_zero_left := fun x ↦ by simp [H₂Amb, gId₂]
      map_one_left := fun x ↦ by simp [H₂Amb, gSubF₂] }
  have hH₂_front : ∀ (t : unitInterval) (x : EuclideanSpace ℝ (Fin d)),
      x ∈ frontier U₂ → H₂Amb (t, x) ≠ 0 := by
    intro t x hx hzero
    have hxeq : x = (t : ℝ) • F x := sub_eq_zero.mp hzero
    have hxK : x ∈ K := hxeq ▸ hK.smul_mem t.property.1 (hF_K x)
    exact h_front₂ x ⟨hxK, hx⟩ (t : ℝ) t.property hxeq
  have hH₂_comp : IsCompact (Prod.snd '' (H₂Hom ⁻¹' {0})) := by
    have hc := isCompact_snd_homotopy_preimage_of_frontier hU₂ hcl₂_comp hH₂_front
    exact hc
  have hdeg₂_eq : o₂.localDegree oF finrank_euclideanSpace_fin gId₂ 0 =
      o₂.localDegree oF finrank_euclideanSpace_fin gSubF₂ 0 :=
    localDegree_eq_of_homotopy_of_isCompact_snd o₂ oF finrank_euclideanSpace_fin
      finrank_euclideanSpace_fin H₂Hom hH₂_comp
  have hdeg₂_id : o₂.localDegree oF finrank_euclideanSpace_fin gId₂ 0 = 1 :=
    localDegree_subtypeVal_of_mem oF hU₂ (h12 (subset_closure h0))
  -- Step 2: Open-set excision from `U₂` down to `U₁`.
  have hgSubF₂_comp : IsCompact (gSubF₂ ⁻¹' {(0 : EuclideanSpace ℝ (Fin d))}) := by
    have h1 : gSubF₂ ⁻¹' {(0 : EuclideanSpace ℝ (Fin d))} ⊆
        Prod.snd '' (H₂Hom ⁻¹' {0}) := fun x hx ↦ ⟨(1, x), by simpa using hx, rfl⟩
    exact hH₂_comp.of_isClosed_subset (isClosed_singleton.preimage gSubF₂.continuous) h1
  have hgSubF₂_sub : ∀ x : U₂, gSubF₂ x = 0 → (x : EuclideanSpace ℝ (Fin d)) ∈ U₁ := by
    intro x hx
    by_contra hnot
    have hmem : (x : EuclideanSpace ℝ (Fin d)) ∈ closure U₂ \ U₁ :=
        ⟨subset_closure x.property, hnot⟩
    exact hF_nofp x.val hmem (sub_eq_zero.mp hx).symm
  have hdeg_exc : o₁.localDegree oF finrank_euclideanSpace_fin
        (gSubF₂.comp (ContinuousMap.inclusion (subset_closure.trans h12))) 0 =
      o₂.localDegree oF finrank_euclideanSpace_fin gSubF₂ 0 :=
    localDegree_restrict_open_subset oF hU₁ hU₂ (subset_closure.trans h12) gSubF₂
      hgSubF₂_comp hgSubF₂_sub
  -- Step 3: Homotopy `H₁(t, x) = x - F x - (t * M) • y₀` on `U₁`.
  obtain ⟨R₁, hR₁⟩ := (hU₂_bdd.subset (subset_closure.trans h12)).subset_closedBall 0
  have hF_img_comp : IsCompact (F '' closure U₁) := hcl₁_comp.image F.continuous
  obtain ⟨RF, hRF⟩ := hF_img_comp.isBounded.subset_closedBall 0
  have hy₀_norm : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀_ne
  let M : ℝ := (max R₁ 0 + max RF 0 + 1) / ‖y₀‖
  have hM_nonneg : 0 ≤ M := by positivity
  let gSubF₁ : C(U₁, EuclideanSpace ℝ (Fin d)) :=
    gSubF₂.comp (ContinuousMap.inclusion (subset_closure.trans h12))
  let gShift₁ : C(U₁, EuclideanSpace ℝ (Fin d)) :=
    ⟨fun x ↦ x.val - F x.val - M • y₀,
      (continuous_subtypeVal.sub (F.continuous.comp continuous_subtypeVal)).sub continuous_const⟩
  let H₁Amb : C(unitInterval × EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d)) :=
    ⟨fun p ↦ p.2 - F p.2 - ((p.1 : ℝ) * M) • y₀,
      (continuous_snd.sub (F.continuous.comp continuous_snd)).sub
        (((continuous_subtypeVal.comp continuous_fst).mul continuous_const).smul continuous_const)⟩
  let H₁Hom : gSubF₁.Homotopy gShift₁ :=
    { toFun := fun p ↦ H₁Amb (p.1, p.2.val)
      continuous_toFun := H₁Amb.continuous.comp
        (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
      map_zero_left := fun x ↦ by simp [H₁Amb, gSubF₁, gSubF₂]
      map_one_left := fun x ↦ by simp [H₁Amb, gShift₁] }
  have hH₁_front : ∀ (t : unitInterval) (x : EuclideanSpace ℝ (Fin d)),
      x ∈ frontier U₁ → H₁Amb (t, x) ≠ 0 := by
    intro t x hx hzero
    have hxeq : x = F x + ((t : ℝ) * M) • y₀ := by
      have : x - (F x + ((t : ℝ) * M) • y₀) = 0 := by simpa [H₁Amb, sub_sub] using hzero
      exact sub_eq_zero.mp this
    have hxK : x ∈ K :=
        hxeq ▸ hK.add_mem (hF_K x) (hK.smul_mem (mul_nonneg t.property.1 hM_nonneg) hy₀K)
    exact h_front₁ x ⟨hxK, hx⟩ ((t : ℝ) * M) (mul_nonneg t.property.1 hM_nonneg) hxeq
  have hH₁_comp : IsCompact (Prod.snd '' (H₁Hom ⁻¹' {0})) := by
    have hc := isCompact_snd_homotopy_preimage_of_frontier hU₁ hcl₁_comp hH₁_front
    exact hc
  have hdeg₁_eq : o₁.localDegree oF finrank_euclideanSpace_fin gSubF₁ 0 =
      o₁.localDegree oF finrank_euclideanSpace_fin gShift₁ 0 :=
    localDegree_eq_of_homotopy_of_isCompact_snd o₁ oF finrank_euclideanSpace_fin
      finrank_euclideanSpace_fin H₁Hom hH₁_comp
  have hnot_range : (0 : EuclideanSpace ℝ (Fin d)) ∉ range gShift₁ := by
    rintro ⟨x, hx⟩
    have hx_eq : x.val = F x.val + M • y₀ := by
      have : x.val - (F x.val + M • y₀) = 0 := by simpa [gShift₁, sub_sub] using hx
      exact sub_eq_zero.mp this
    have hx_norm : ‖x.val‖ ≤ max R₁ 0 :=
      (mem_closedBall_zero_iff.mp (hR₁ x.property)).trans (le_max_left _ _)
    have hFx_norm : ‖F x.val‖ ≤ max RF 0 :=
      (mem_closedBall_zero_iff.mp (hRF ⟨x.val, subset_closure x.property, rfl⟩)).trans
          (le_max_left _ _)
    have hM_norm : ‖M • y₀‖ = max R₁ 0 + max RF 0 + 1 := by
      rw [norm_smul, Real.norm_of_nonneg hM_nonneg]
      dsimp [M]
      exact div_mul_cancel₀ _ hy₀_norm.ne'
    have hlow : ‖M • y₀‖ - ‖F x.val‖ ≤ ‖x.val‖ := by
      calc ‖M • y₀‖ - ‖F x.val‖ = ‖F x.val + M • y₀ - F x.val‖ - ‖F x.val‖ := by
            rw [add_sub_cancel_left]
        _ ≤ ‖F x.val + M • y₀‖ := sub_le_iff_le_add.mpr (norm_sub_le _ _)
        _ = ‖x.val‖ := by rw [← hx_eq]
    linarith
  have hdeg₁_zero : o₁.localDegree oF finrank_euclideanSpace_fin gShift₁ 0 = 0 :=
    o₁.localDegree_eq_zero_of_notMem_range oF finrank_euclideanSpace_fin
      finrank_euclideanSpace_fin gShift₁ hnot_range
  have hcontra : (1 : ℤ) = 0 := by
    calc (1 : ℤ) = o₂.localDegree oF finrank_euclideanSpace_fin gId₂ 0 := hdeg₂_id.symm
      _ = o₂.localDegree oF finrank_euclideanSpace_fin gSubF₂ 0 := hdeg₂_eq
      _ = o₁.localDegree oF finrank_euclideanSpace_fin gSubF₁ 0 := hdeg_exc.symm
      _ = o₁.localDegree oF finrank_euclideanSpace_fin gShift₁ 0 := hdeg₁_eq
      _ = 0 := hdeg₁_zero
  exact one_ne_zero hcontra

end FiniteDimDegreeHelpers

section GuoLakshmikantham

private lemma isProperConvexCone_preimage_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set F} (hK : IsProperConvexCone K)
    {ι : E →L[ℝ] F} (hι : Function.Injective ι) :
    IsProperConvexCone (ι ⁻¹' K) := by
  refine ⟨hK.isClosed.preimage ι.continuous, hK.convex.linear_preimage ι.toLinearMap,
    by simpa using hK.zero_mem, fun c hc x hx ↦ ?_, fun x hx hnx ↦ ?_⟩
  · change ι (c • x) ∈ K
    rw [map_smul]
    exact hK.smul_mem hc hx
  · rw [mem_preimage, map_neg] at hnx
    exact hι (hK.eq_zero_of_neg_mem hx hnx |>.trans (map_zero ι).symm)

private lemma exists_gap_fixedPoint {E : Type*} [NormedAddCommGroup E]
    {D : Set E} (hD_closed : IsClosed D) {T : E → E} (hT_cont : ContinuousOn T D)
    (hC₀_comp : IsCompact (closure (T '' D))) (hnofp : ∀ y ∈ D, T y ≠ y) :
    ∃ δ > 0, ∀ y ∈ D, δ ≤ dist (T y) y := by
  by_contra h
  push Not at h
  choose y hyD hy_dist using fun n : ℕ ↦ h (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, -, φ, hφ, hz_lim⟩ := hC₀_comp.tendsto_subseq
    fun n ↦ subset_closure (mem_image_of_mem T (hyD n))
  have hdist0 : Tendsto (fun n ↦ dist (y (φ n)) (T (y (φ n)))) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    rw [dist_comm]
    exact (hy_dist (φ n)).le
  have hy_lim : Tendsto (y ∘ φ) atTop (𝓝 z) := by
    rw [tendsto_iff_dist_tendsto_zero] at hz_lim ⊢
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) (by simpa using hdist0.add hz_lim)
    simpa [Function.comp_def] using dist_triangle (y (φ n)) (T (y (φ n))) z
  have hzD : z ∈ D := hD_closed.mem_of_tendsto hy_lim (Eventually.of_forall fun n ↦ hyD (φ n))
  have hTy_lim : Tendsto (T ∘ y ∘ φ) atTop (𝓝 (T z)) := (hT_cont z hzD).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hy_lim, Eventually.of_forall fun n ↦ hyD (φ n)⟩)
  exact hnofp z hzD (tendsto_nhds_unique hTy_lim hz_lim)

private lemma exists_gap_boundary_outer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K Λ₁ Λ₂ : Set E} (hK : IsProperConvexCone K) (hΛ₂ : IsOpen Λ₂)
    (h0₂ : (0 : E) ∈ Λ₂) (hsub : closure Λ₁ ⊆ Λ₂)
    {T : E → E} (hT_cont : ContinuousOn T (K ∩ (closure Λ₂ \ Λ₁)))
    (hC₀_comp : IsCompact (closure (T '' (K ∩ (closure Λ₂ \ Λ₁)))))
    (h_le : ∀ y ∈ K ∩ frontier Λ₂, ‖T y‖ ≤ ‖y‖)
    (hnofp : ∀ y ∈ K ∩ (closure Λ₂ \ Λ₁), T y ≠ y) :
    ∃ ε > 0, ∀ y ∈ K ∩ frontier Λ₂, ∀ θ ∈ Icc (0 : ℝ) 1,
      ∀ z : E, dist z (T y) ≤ ε → y ≠ θ • z := by
  by_contra h
  push Not at h
  choose y hy_mem θ hθ z hz_dist hy_eq using fun n : ℕ ↦ h (1 / ((n : ℝ) + 1)) (by positivity)
  have hyD : ∀ n, y n ∈ K ∩ (closure Λ₂ \ Λ₁) := fun n ↦
    ⟨(hy_mem n).1, (hy_mem n).2.1, fun hy1 ↦
      (hy_mem n).2.2 (by rw [hΛ₂.interior_eq]; exact hsub (subset_closure hy1))⟩
  obtain ⟨w, -, φ, hφ, hw_lim⟩ := hC₀_comp.tendsto_subseq
    fun n ↦ subset_closure (mem_image_of_mem T (hyD n))
  obtain ⟨θ₀, hθ₀, ψ, hψ, hθ_lim⟩ := isCompact_Icc.tendsto_subseq fun n ↦ hθ (φ n)
  let σ : ℕ → ℕ := φ ∘ ψ
  have hσ : StrictMono σ := hφ.comp hψ
  have hw_lim' : Tendsto (fun n ↦ T (y (σ n))) atTop (𝓝 w) := hw_lim.comp hψ.tendsto_atTop
  have hdz : Tendsto (fun n ↦ dist (z (σ n)) (T (y (σ n)))) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ hz_dist (σ n))
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop)
  have hz_lim : Tendsto (fun n ↦ z (σ n)) atTop (𝓝 w) := by
    rw [tendsto_iff_dist_tendsto_zero] at hw_lim' ⊢
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) (by simpa using hdz.add hw_lim')
    simpa using dist_triangle (z (σ n)) (T (y (σ n))) w
  have hy_lim : Tendsto (fun n ↦ y (σ n)) atTop (𝓝 (θ₀ • w)) := by
    have h_eq : (fun n ↦ y (σ n)) = fun n ↦ θ (φ (ψ n)) • z (σ n) := funext fun n ↦ hy_eq (σ n)
    rw [h_eq]
    exact hθ_lim.smul hz_lim
  have hKF_closed : IsClosed (K ∩ frontier Λ₂) := hK.isClosed.inter isClosed_frontier
  have hy_lim_mem : θ₀ • w ∈ K ∩ frontier Λ₂ :=
    hKF_closed.mem_of_tendsto hy_lim (Eventually.of_forall fun n ↦ hy_mem (σ n))
  have hy_lim_D : θ₀ • w ∈ K ∩ (closure Λ₂ \ Λ₁) :=
    ⟨hy_lim_mem.1, hy_lim_mem.2.1, fun hy1 ↦
      hy_lim_mem.2.2 (by rw [hΛ₂.interior_eq]; exact hsub (subset_closure hy1))⟩
  have hTy_lim : Tendsto (fun n ↦ T (y (σ n))) atTop (𝓝 (T (θ₀ • w))) :=
    (hT_cont (θ₀ • w) hy_lim_D).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hy_lim, Eventually.of_forall fun n ↦ hyD (σ n)⟩)
  have hw_eq : w = T (θ₀ • w) := tendsto_nhds_unique hw_lim' hTy_lim
  have hy_eq_lim : θ₀ • w = θ₀ • T (θ₀ • w) := by rw [← hw_eq]
  have hne0 : θ₀ • w ≠ 0 := fun h0 ↦ hy_lim_mem.2.2 (by rw [hΛ₂.interior_eq, h0]; exact h0₂)
  have hnorm_pos : 0 < ‖θ₀ • w‖ := norm_pos_iff.mpr hne0
  have hle_norm : ‖θ₀ • w‖ ≤ θ₀ * ‖θ₀ • w‖ := by
    calc ‖θ₀ • w‖ = ‖θ₀ • T (θ₀ • w)‖ := congrArg norm hy_eq_lim
      _ = θ₀ * ‖T (θ₀ • w)‖ := by rw [norm_smul, Real.norm_of_nonneg hθ₀.1]
      _ ≤ θ₀ * ‖θ₀ • w‖ := mul_le_mul_of_nonneg_left (h_le (θ₀ • w) hy_lim_mem) hθ₀.1
  have hθ_ge1 : 1 ≤ θ₀ := (le_mul_iff_one_le_left hnorm_pos).mp hle_norm
  have hθ_eq1 : θ₀ = 1 := le_antisymm hθ₀.2 hθ_ge1
  have hfp : T (θ₀ • w) = θ₀ • w := by
    calc T (θ₀ • w) = w := hw_eq.symm
      _ = 1 • w := (one_smul ℝ w).symm
      _ = θ₀ • w := by rw [hθ_eq1]
  exact hnofp (θ₀ • w) hy_lim_D hfp

private lemma exists_gap_boundary_inner {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K Λ₁ Λ₂ : Set E} (hK : IsProperConvexCone K) (hΛ₁ : IsOpen Λ₁)
    (hsub : closure Λ₁ ⊆ Λ₂) (hΛ₂_bdd : Bornology.IsBounded Λ₂)
    {T : E → E} (hT_cont : ContinuousOn T (K ∩ (closure Λ₂ \ Λ₁)))
    (hC₀_comp : IsCompact (closure (T '' (K ∩ (closure Λ₂ \ Λ₁)))))
    {y₀ : E} (hy₀_ne : y₀ ≠ 0)
    (h_ray : ∀ y ∈ K ∩ frontier Λ₁, ∀ c : ℝ, 0 < c → y ≠ T y + c • y₀)
    (hnofp : ∀ y ∈ K ∩ (closure Λ₂ \ Λ₁), T y ≠ y) :
    ∃ ε > 0, ∀ y ∈ K ∩ frontier Λ₁, ∀ c : ℝ, 0 ≤ c →
      ∀ z : E, dist z (T y) ≤ ε → y ≠ z + c • y₀ := by
  by_contra h
  push Not at h
  choose y hy_mem c hc z hz_dist hy_eq using fun n : ℕ ↦ h (1 / ((n : ℝ) + 1)) (by positivity)
  have hyD : ∀ n, y n ∈ K ∩ (closure Λ₂ \ Λ₁) := fun n ↦
    ⟨(hy_mem n).1, subset_closure (hsub (hy_mem n).2.1),
      by simpa [hΛ₁.interior_eq] using (hy_mem n).2.2⟩
  obtain ⟨R₂, hR₂⟩ := hΛ₂_bdd.subset_closedBall 0
  obtain ⟨MT, hMT⟩ := hC₀_comp.isBounded.subset_closedBall 0
  have hy₀_norm : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀_ne
  let Cbound : ℝ := (max R₂ 0 + max MT 0 + 1) / ‖y₀‖
  have hc_bound : ∀ n, c n ∈ Icc 0 Cbound := fun n ↦ by
    refine ⟨hc n, (le_div_iff₀ hy₀_norm).mpr ?_⟩
    have hyn_norm : ‖y n‖ ≤ max R₂ 0 :=
      (mem_closedBall_zero_iff.mp (hR₂ (hsub (hy_mem n).2.1))).trans (le_max_left _ _)
    have hTyn_norm : ‖T (y n)‖ ≤ max MT 0 :=
      (mem_closedBall_zero_iff.mp (hMT (subset_closure (mem_image_of_mem T (hyD n))))).trans
        (le_max_left _ _)
    have hzn_norm : ‖z n‖ ≤ max MT 0 + 1 := by
      have h1 : dist (z n) (T (y n)) ≤ 1 :=
        (hz_dist n).trans (div_le_one_of_le₀
          (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]) (by positivity))
      calc ‖z n‖ ≤ ‖T (y n)‖ + dist (z n) (T (y n)) := by
            simpa [dist_eq_norm] using norm_le_norm_add_norm_sub' (z n) (T (y n))
        _ ≤ max MT 0 + 1 := add_le_add hTyn_norm h1
    calc c n * ‖y₀‖ = ‖c n • y₀‖ := by rw [norm_smul, Real.norm_of_nonneg (hc n)]
      _ = ‖y n - z n‖ := by rw [hy_eq n, add_sub_cancel_left]
      _ ≤ ‖y n‖ + ‖z n‖ := norm_sub_le _ _
      _ ≤ max R₂ 0 + max MT 0 + 1 := by linarith
  obtain ⟨w, -, φ, hφ, hw_lim⟩ := hC₀_comp.tendsto_subseq
    fun n ↦ subset_closure (mem_image_of_mem T (hyD n))
  obtain ⟨c₀, hc₀, ψ, hψ, hc_lim⟩ := isCompact_Icc.tendsto_subseq fun n ↦ hc_bound (φ n)
  let σ : ℕ → ℕ := φ ∘ ψ
  have hσ : StrictMono σ := hφ.comp hψ
  have hw_lim' : Tendsto (fun n ↦ T (y (σ n))) atTop (𝓝 w) := hw_lim.comp hψ.tendsto_atTop
  have hdz : Tendsto (fun n ↦ dist (z (σ n)) (T (y (σ n)))) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ hz_dist (σ n))
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop)
  have hz_lim : Tendsto (fun n ↦ z (σ n)) atTop (𝓝 w) := by
    rw [tendsto_iff_dist_tendsto_zero] at hw_lim' ⊢
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) (by simpa using hdz.add hw_lim')
    simpa using dist_triangle (z (σ n)) (T (y (σ n))) w
  have hy_lim : Tendsto (fun n ↦ y (σ n)) atTop (𝓝 (w + c₀ • y₀)) := by
    have h_eq : (fun n ↦ y (σ n)) = fun n ↦ z (σ n) + c (φ (ψ n)) • y₀ := funext fun n ↦ hy_eq (σ n)
    rw [h_eq]
    exact hz_lim.add (hc_lim.smul tendsto_const_nhds)
  have hKF_closed : IsClosed (K ∩ frontier Λ₁) := hK.isClosed.inter isClosed_frontier
  have hy_lim_mem : w + c₀ • y₀ ∈ K ∩ frontier Λ₁ :=
    hKF_closed.mem_of_tendsto hy_lim (Eventually.of_forall fun n ↦ hy_mem (σ n))
  have hy_lim_D : w + c₀ • y₀ ∈ K ∩ (closure Λ₂ \ Λ₁) :=
    ⟨hy_lim_mem.1, subset_closure (hsub hy_lim_mem.2.1),
      by simpa [hΛ₁.interior_eq] using hy_lim_mem.2.2⟩
  have hTy_lim : Tendsto (fun n ↦ T (y (σ n))) atTop (𝓝 (T (w + c₀ • y₀))) :=
    (hT_cont (w + c₀ • y₀) hy_lim_D).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hy_lim, Eventually.of_forall fun n ↦ hyD (σ n)⟩)
  have hw_eq : w = T (w + c₀ • y₀) := tendsto_nhds_unique hw_lim' hTy_lim
  have hy_eq_lim : w + c₀ • y₀ = T (w + c₀ • y₀) + c₀ • y₀ := by rw [← hw_eq]
  rcases eq_or_lt_of_le hc₀.1 with hcz | hcpos
  · have hc₀_zero : c₀ = 0 := hcz.symm
    have hfp : T (w + c₀ • y₀) = w + c₀ • y₀ := by
      calc T (w + c₀ • y₀) = w := hw_eq.symm
        _ = w + (0 : ℝ) • y₀ := by simp
        _ = w + c₀ • y₀ := by rw [hc₀_zero]
    exact hnofp (w + c₀ • y₀) hy_lim_D hfp
  · exact h_ray (w + c₀ • y₀) hy_lim_mem c₀ hcpos hy_eq_lim

private lemma exists_ray_mem_frontier_of_bounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Λ : Set E} (h0 : (0 : E) ∈ Λ) (hΛ_bdd : Bornology.IsBounded Λ)
    {y₀ : E} (hy₀ : y₀ ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ t • y₀ ∈ frontier Λ := by
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ ∀ s ∈ Icc 0 t, s • y₀ ∈ Λ}
  have hS_ne : S.Nonempty := ⟨0, le_rfl, fun s hs ↦ by
    have : s = 0 := le_antisymm hs.2 hs.1
    simpa [this] using h0⟩
  obtain ⟨R, hR⟩ := hΛ_bdd.subset_closedBall 0
  have hy₀_norm : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀
  have hS_bdd : BddAbove S := by
    refine ⟨max R 0 / ‖y₀‖, fun t ht ↦ ?_⟩
    refine (le_div_iff₀ hy₀_norm).mpr ?_
    have hmem : t • y₀ ∈ Λ := ht.2 t ⟨ht.1, le_rfl⟩
    have hn : ‖t • y₀‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp (hR hmem)).trans (le_max_left _ _)
    simpa [norm_smul, Real.norm_of_nonneg ht.1] using hn
  set t₀ : ℝ := sSup S
  have ht₀_nonneg : 0 ≤ t₀ := le_csSup hS_bdd ⟨le_rfl, fun s hs ↦ by
    have : s = 0 := le_antisymm hs.2 hs.1
    simpa [this] using h0⟩
  have hcl : t₀ • y₀ ∈ closure Λ := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨t, htS, htl⟩ := exists_lt_of_lt_csSup hS_ne
      (sub_lt_self t₀ (div_pos hε (mul_pos zero_lt_two hy₀_norm)))
    refine ⟨t • y₀, htS.2 t ⟨htS.1, le_rfl⟩, ?_⟩
    have htle : t ≤ t₀ := le_csSup hS_bdd htS
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr htle)]
    have h1 : t₀ - t < ε / (2 * ‖y₀‖) := by linarith
    have h2 : (t₀ - t) * ‖y₀‖ < ε / 2 := by
      rw [← lt_div_iff₀ hy₀_norm]
      linarith [show ε / (2 * ‖y₀‖) = ε / 2 / ‖y₀‖ by ring]
    linarith
  have hnot_int : t₀ • y₀ ∉ interior Λ := by
    intro hint
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_interior (t₀ • y₀) hint
    have hsmall : ∀ t ∈ Icc 0 (t₀ + δ / (2 * ‖y₀‖)), t • y₀ ∈ Λ := by
      intro t ht
      by_cases hlt : t < t₀
      · obtain ⟨s, hsS, hts⟩ := exists_lt_of_lt_csSup hS_ne hlt
        exact hsS.2 t ⟨ht.1, hts.le⟩
      · have hle : t₀ ≤ t := not_lt.mp hlt
        have hdist : dist (t • y₀) (t₀ • y₀) < δ := by
          rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hle)]
          have h1 : t - t₀ ≤ δ / (2 * ‖y₀‖) := by linarith [ht.2]
          have h2 : (t - t₀) * ‖y₀‖ ≤ δ / 2 := by
            rw [← le_div_iff₀ hy₀_norm]
            linarith [show δ / (2 * ‖y₀‖) = δ / 2 / ‖y₀‖ by ring]
          linarith
        exact interior_subset (hδ_sub hdist)
    have hmemS : t₀ + δ / (2 * ‖y₀‖) ∈ S := ⟨by positivity, hsmall⟩
    have hle : t₀ + δ / (2 * ‖y₀‖) ≤ t₀ := le_csSup hS_bdd hmemS
    have hpos : 0 < δ / (2 * ‖y₀‖) := div_pos hδ (by positivity)
    linarith
  exact ⟨t₀, ht₀_nonneg, hcl, hnot_int⟩

/-- **Guo–Lakshmikantham / O'Regan cone shell fixed-point theorem**: if $K$ is a proper closed
convex cone in a real normed space $E$, $\Lambda_1, \Lambda_2$ are bounded open sets with
$0 \in \Lambda_1$ and $\overline{\Lambda}_1 \subseteq \Lambda_2$, and
$T : K \cap (\overline{\Lambda}_2 \setminus \Lambda_1) \to K$ is continuous with compact image
closure satisfying the outer norm bound $\|T y\| \le \|y\|$ on $K \cap \partial \Lambda_2$ and the
inner ray-avoidance condition $y \neq T y + c y_0$ on $K \cap \partial \Lambda_1$ for some
$y_0 \in K \setminus \{0\}$ and all $c > 0$, then $T$ has a fixed point in
$K \cap (\overline{\Lambda}_2 \setminus \Lambda_1)$. -/
theorem exists_fixedPoint_coneShell_of_ray
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K Λ₁ Λ₂ : Set E} (hK : IsProperConvexCone K)
    (hΛ₁ : IsOpen Λ₁) (hΛ₂ : IsOpen Λ₂) (h0 : (0 : E) ∈ Λ₁)
    (hsub : closure Λ₁ ⊆ Λ₂) (hΛ₂_bdd : Bornology.IsBounded Λ₂)
    {T : E → E} (hT_cont : ContinuousOn T (K ∩ (closure Λ₂ \ Λ₁)))
    (hT_maps : MapsTo T (K ∩ (closure Λ₂ \ Λ₁)) K)
    (hT_comp : IsCompact (closure (T '' (K ∩ (closure Λ₂ \ Λ₁)))))
    (h_le : ∀ y ∈ K ∩ frontier Λ₂, ‖T y‖ ≤ ‖y‖)
    {y₀ : E} (hy₀K : y₀ ∈ K) (hy₀_ne : y₀ ≠ 0)
    (h_ray : ∀ y ∈ K ∩ frontier Λ₁, ∀ c : ℝ, 0 < c → y ≠ T y + c • y₀) :
    ∃ y ∈ K ∩ (closure Λ₂ \ Λ₁), T y = y := by
  by_contra hnofp
  push Not at hnofp
  set D : Set E := K ∩ (closure Λ₂ \ Λ₁)
  set C₀ : Set E := closure (T '' D)
  have hD_closed : IsClosed D := hK.isClosed.inter (isClosed_closure.sdiff hΛ₁)
  have h0₂ : (0 : E) ∈ Λ₂ := hsub (subset_closure h0)
  have hC₀_sub_K : C₀ ⊆ K := closure_minimal (image_subset_iff.mpr hT_maps) hK.isClosed
  obtain ⟨δ, hδ, hgap_fp⟩ := exists_gap_fixedPoint hD_closed hT_cont hT_comp hnofp
  obtain ⟨ε₂, hε₂, hgap_out⟩ :=
    exists_gap_boundary_outer hK hΛ₂ h0₂ hsub hT_cont hT_comp h_le hnofp
  obtain ⟨ε₃, hε₃, hgap_in⟩ :=
    exists_gap_boundary_inner hK hΛ₁ hsub hΛ₂_bdd hT_cont hT_comp hy₀_ne h_ray hnofp
  set ε : ℝ := min (min (δ / 2) ε₂) ε₃
  have hε : 0 < ε := lt_min (lt_min (half_pos hδ) hε₂) hε₃
  have : CompactSpace C₀ := isCompact_iff_compactSpace.mp hT_comp
  obtain ⟨t₁, ht₁_nn, ht₁_front⟩ :=
    exists_ray_mem_frontier_of_bounded h0 (hΛ₂_bdd.subset (subset_closure.trans hsub)) hy₀_ne
  have hy₁_D : t₁ • y₀ ∈ D :=
    ⟨hK.smul_mem ht₁_nn hy₀K, subset_closure (hsub ht₁_front.1),
      by simpa [hΛ₁.interior_eq] using ht₁_front.2⟩
  have hC₀_ne : C₀.Nonempty := ⟨T (t₁ • y₀), subset_closure ⟨_, hy₁_D, rfl⟩⟩
  obtain ⟨s, ρ, hρ⟩ := ContinuousMap.exists_partitionOfUnity_dist_finsum_smul_le
    ⟨((↑) : C₀ → E), continuous_subtypeVal⟩ hε
  let sE : Set E := (↑) '' (s : Set C₀)
  let V : Submodule ℝ E := Submodule.span ℝ (insert y₀ sE)
  have : FiniteDimensional ℝ V :=
    FiniteDimensional.span_of_finite ℝ ((s.finite_toSet.image _).insert y₀)
  let d : ℕ := Module.finrank ℝ V
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] V :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin
  let ι : EuclideanSpace ℝ (Fin d) →L[ℝ] E := V.subtypeL.comp e.toContinuousLinearMap
  have hι_inj : Function.Injective ι :=
    fun a b hab ↦ e.injective (V.subtype_injective hab)
  have hι_range : range ι = (V : Set E) := by
    ext z
    simp only [ι, ContinuousLinearMap.coe_comp, Submodule.coe_subtypeL,
      Submodule.coe_subtype, Function.comp_apply, mem_range, ContinuousLinearEquiv.coe_coe,
      SetLike.mem_coe]
    exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ (e a).property,
      fun hz ↦ ⟨e.symm ⟨z, hz⟩, by simp⟩⟩
  let KV : Set (EuclideanSpace ℝ (Fin d)) := ι ⁻¹' K
  let U₁ : Set (EuclideanSpace ℝ (Fin d)) := ι ⁻¹' Λ₁
  let U₂ : Set (EuclideanSpace ℝ (Fin d)) := ι ⁻¹' Λ₂
  have hKV : IsProperConvexCone KV := isProperConvexCone_preimage_clm hK hι_inj
  have hU₁ : IsOpen U₁ := hΛ₁.preimage ι.continuous
  have hU₂ : IsOpen U₂ := hΛ₂.preimage ι.continuous
  have h0U₁ : (0 : EuclideanSpace ℝ (Fin d)) ∈ U₁ := by simpa [U₁] using h0
  have h12 : closure U₁ ⊆ U₂ :=
    (ι.continuous.closure_preimage_subset Λ₁).trans (preimage_mono hsub)
  have hU₂_bdd : Bornology.IsBounded U₂ := by
    obtain ⟨R₂, hR₂⟩ := hΛ₂_bdd.subset_closedBall 0
    refine isBounded_iff_forall_norm_le.mpr
      ⟨‖e.symm.toContinuousLinearMap‖ * max R₂ 0, fun x hx ↦ ?_⟩
    have hx_le : ‖e x‖ ≤ max R₂ 0 :=
      (mem_closedBall_zero_iff.mp (hR₂ hx)).trans (le_max_left _ _)
    calc ‖x‖ = ‖e.symm (e x)‖ := by rw [e.symm_apply_apply]
      _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e x‖ := e.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖e.symm.toContinuousLinearMap‖ * max R₂ 0 :=
          mul_le_mul_of_nonneg_left hx_le (norm_nonneg _)
  let DV : Set (EuclideanSpace ℝ (Fin d)) := KV ∩ (closure U₂ \ U₁)
  have hDV_closed : IsClosed DV := hKV.isClosed.inter (isClosed_closure.sdiff hU₁)
  have hDV_sub : ∀ x ∈ DV, ι x ∈ D := fun x hx ↦
    ⟨hx.1, ι.continuous.closure_preimage_subset Λ₂ hx.2.1, hx.2.2⟩
  let SV : Set (EuclideanSpace ℝ (Fin d)) :=
    range fun k : s ↦ e.symm ⟨(k : E), Submodule.subset_span (Or.inr ⟨k, k.property, rfl⟩)⟩
  have hSV_fin : SV.Finite := Set.finite_range _
  have hSV_ne : SV.Nonempty := by
    obtain ⟨z₀, hz₀⟩ := hC₀_ne
    have hsum : ∑ᶠ k : s, ρ k ⟨z₀, hz₀⟩ = 1 := ρ.sum_eq_one (mem_univ _)
    by_contra hsempty
    have hs_empty : (s : Set C₀) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro k hk
      exact hsempty ⟨_, ⟨⟨k, hk⟩, rfl⟩⟩
    have hisEmpty : IsEmpty s := ⟨fun k ↦ by
      have : (k : C₀) ∈ (∅ : Set C₀) := hs_empty ▸ k.property
      exact this⟩
    simp [finsum_of_isEmpty] at hsum
  have hSV_sub_KV : SV ⊆ KV := by
    rintro _ ⟨k, rfl⟩
    change ι (e.symm _) ∈ K
    have : ι (e.symm ⟨(k : E), Submodule.subset_span (Or.inr ⟨k, k.property, rfl⟩)⟩) = (k : E) := by
      simp [ι]
    rw [this]
    exact hC₀_sub_K k.val.property
  let gV : DV → EuclideanSpace ℝ (Fin d) := fun x ↦
    ∑ᶠ k : s, ρ k ⟨T (ι x.val), subset_closure (mem_image_of_mem T (hDV_sub x.val x.property))⟩ •
      e.symm ⟨(k : E), Submodule.subset_span (Or.inr ⟨k, k.property, rfl⟩)⟩
  have hgV_cont : Continuous gV := by
    rw [show gV = fun x : DV ↦ ∑ k : s,
        ρ k ⟨T (ι x.val), subset_closure (mem_image_of_mem T (hDV_sub x.val x.property))⟩ •
          e.symm ⟨(k : E), Submodule.subset_span (Or.inr ⟨k, k.property, rfl⟩)⟩ from
      funext fun x ↦ finsum_eq_sum_of_fintype _]
    refine continuous_finsetSum Finset.univ fun k _ ↦ ?_
    have hT_D : Continuous fun x : DV ↦ (⟨T (ι x.val),
        subset_closure (mem_image_of_mem T (hDV_sub x.val x.property))⟩ : C₀) :=
      Continuous.subtype_mk
        ((hT_cont.comp_continuous (ι.continuous.comp continuous_subtypeVal)
          fun x ↦ hDV_sub x.val x.property)) _
    exact ((ρ k).continuous.comp hT_D).smul continuous_const
  have hgV_mem : ∀ x : DV, gV x ∈ convexHull ℝ SV := fun x ↦
    ρ.finsum_smul_mem_convex
      (g := fun k _ ↦ e.symm ⟨(k : E), Submodule.subset_span (Or.inr ⟨k, k.property, rfl⟩)⟩)
      (mem_univ (⟨T (ι x.val), subset_closure (mem_image_of_mem T
          (hDV_sub x.val x.property))⟩ : C₀))
      (fun k _ ↦ subset_convexHull ℝ SV ⟨k, rfl⟩) (convex_convexHull ℝ SV)
  obtain ⟨F, hF_hull, hF_eq⟩ := exists_continuous_extension_mapsTo_convexHull
    hSV_fin hSV_ne hDV_closed hgV_cont hgV_mem
  have hF_KV : ∀ x, F x ∈ KV := fun x ↦
    convexHull_min hSV_sub_KV hKV.convex (hF_hull x)
  have hιF_eq : ∀ (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ DV),
      ι (F x) = ∑ᶠ k : s, ρ k ⟨T (ι x), subset_closure (mem_image_of_mem T (hDV_sub x hx))⟩ •
        (k : E) := by
    intro x hx
    rw [hF_eq ⟨x, hx⟩]
    simp only [gV, finsum_eq_sum_of_fintype, map_sum, map_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    simp [ι]
  have hdist_F : ∀ (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ DV),
      dist (ι (F x)) (T (ι x)) ≤ ε := fun x hx ↦ by
    rw [hιF_eq x hx]
    exact hρ ⟨T (ι x), subset_closure (mem_image_of_mem T (hDV_sub x hx))⟩
  have hF_nofp : ∀ x ∈ closure U₂ \ U₁, F x ≠ x := by
    intro x hx hFx
    have hxK : x ∈ KV := hFx ▸ hF_KV x
    have hxD : x ∈ DV := ⟨hxK, hx⟩
    have hd1 : dist (T (ι x)) (ι x) ≥ δ := hgap_fp (ι x) (hDV_sub x hxD)
    have hd2 : dist (ι (F x)) (T (ι x)) ≤ δ / 2 :=
      (hdist_F x hxD).trans (min_le_of_left_le (min_le_left _ _))
    have hd3 : ι (F x) = ι x := congrArg ι hFx
    rw [hd3, dist_comm] at hd2
    linarith
  have h_front₂ : ∀ x ∈ KV ∩ frontier U₂, ∀ θ ∈ Icc (0 : ℝ) 1, x ≠ θ • F x := by
    intro x hx θ hθ hxeq
    have hx_front : ι x ∈ K ∩ frontier Λ₂ :=
      ⟨hx.1, ι.continuous.closure_preimage_subset Λ₂ hx.2.1,
        fun hint ↦ hx.2.2 (by rw [hU₂.interior_eq]; change ι x ∈ Λ₂; rwa [hΛ₂.interior_eq] at hint)⟩
    have hxD : x ∈ DV :=
      ⟨hx.1, hx.2.1, fun hx1 ↦ hx.2.2 (by rw [hU₂.interior_eq]; exact h12 (subset_closure hx1))⟩
    have hd2 : dist (ι (F x)) (T (ι x)) ≤ ε₂ :=
      (hdist_F x hxD).trans ((min_le_left _ _).trans (min_le_right _ _))
    exact hgap_out (ι x) hx_front θ hθ (ι (F x)) hd2 (by simpa [map_smul] using congrArg ι hxeq)
  let y₀V : EuclideanSpace ℝ (Fin d) := e.symm ⟨y₀, Submodule.subset_span (Or.inl rfl)⟩
  have hy₀V_K : y₀V ∈ KV := by
    change ι y₀V ∈ K
    simpa [ι, y₀V] using hy₀K
  have hy₀V_ne : y₀V ≠ 0 := fun h0 ↦ hy₀_ne <| by
    have : ι y₀V = ι 0 := congrArg ι h0
    simpa [ι, y₀V] using this
  have h_front₁ : ∀ x ∈ KV ∩ frontier U₁, ∀ c : ℝ, 0 ≤ c → x ≠ F x + c • y₀V := by
    intro x hx c hc hxeq
    have hx_front : ι x ∈ K ∩ frontier Λ₁ :=
      ⟨hx.1, ι.continuous.closure_preimage_subset Λ₁ hx.2.1,
        fun hint ↦ hx.2.2 (by rw [hU₁.interior_eq]; change ι x ∈ Λ₁; rwa [hΛ₁.interior_eq] at hint)⟩
    have hxD : x ∈ DV :=
      ⟨hx.1, subset_closure (h12 hx.2.1), by simpa [hU₁.interior_eq] using hx.2.2⟩
    have hd3 : dist (ι (F x)) (T (ι x)) ≤ ε₃ :=
      (hdist_F x hxD).trans (min_le_right _ _)
    have hι_eq : ι x = ι (F x) + c • y₀ := by
      have h1 := congrArg ι hxeq
      simpa [map_add, map_smul, ι, y₀V] using h1
    exact hgap_in (ι x) hx_front c hc (ι (F x)) hd3 hι_eq
  exact finiteDim_coneShell_contradiction hKV hU₁ hU₂ h0U₁ h12 hU₂_bdd hF_KV hF_nofp
    h_front₂ hy₀V_K hy₀V_ne h_front₁

/-- Specialization of `exists_fixedPoint_coneShell_of_ray` for an `IsCompletelyContinuousOn`
operator `T` on the bounded shell `K ∩ (closure Λ₂ \ Λ₁)`. -/
theorem exists_fixedPoint_coneShell_of_ray_of_isCompletelyContinuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K Λ₁ Λ₂ : Set E} (hK : IsProperConvexCone K)
    (hΛ₁ : IsOpen Λ₁) (hΛ₂ : IsOpen Λ₂) (h0 : (0 : E) ∈ Λ₁)
    (hsub : closure Λ₁ ⊆ Λ₂) (hΛ₂_bdd : Bornology.IsBounded Λ₂)
    {T : E → E} (hT_cc : IsCompletelyContinuousOn T (K ∩ (closure Λ₂ \ Λ₁)))
    (hT_maps : MapsTo T (K ∩ (closure Λ₂ \ Λ₁)) K)
    (h_le : ∀ y ∈ K ∩ frontier Λ₂, ‖T y‖ ≤ ‖y‖)
    {y₀ : E} (hy₀K : y₀ ∈ K) (hy₀_ne : y₀ ≠ 0)
    (h_ray : ∀ y ∈ K ∩ frontier Λ₁, ∀ c : ℝ, 0 < c → y ≠ T y + c • y₀) :
    ∃ y ∈ K ∩ (closure Λ₂ \ Λ₁), T y = y :=
  exists_fixedPoint_coneShell_of_ray hK hΛ₁ hΛ₂ h0 hsub hΛ₂_bdd hT_cc.continuousOn hT_maps
    (hT_cc.isCompact_closure_image Subset.rfl (hΛ₂_bdd.closure.subset (inter_subset_right.trans
      sdiff_subset)))
    h_le hy₀K hy₀_ne h_ray

/-- Annular specialization of `exists_fixedPoint_coneShell_of_ray` on `coneAnnulus K r R` for
$0 < r < R$. -/
theorem exists_fixedPoint_coneAnnulus_of_ray_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsProperConvexCone K)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {T : E → E} (hT_cont : ContinuousOn T (coneAnnulus K r R))
    (hT_maps : MapsTo T (coneAnnulus K r R) K)
    (hT_comp : IsCompact (closure (T '' coneAnnulus K r R)))
    (h_le : ∀ y ∈ K, ‖y‖ = R → ‖T y‖ ≤ ‖y‖)
    {y₀ : E} (hy₀K : y₀ ∈ K) (hy₀_ne : y₀ ≠ 0)
    (h_ray : ∀ y ∈ K, ‖y‖ = r → ∀ c : ℝ, 0 < c → y ≠ T y + c • y₀) :
    ∃ y ∈ coneAnnulus K r R, T y = y := by
  have hR : 0 < R := hr.trans hrR
  have hshell : K ∩ (closure (ball (0 : E) R) \ ball (0 : E) r) = coneAnnulus K r R := by
    rw [closure_ball (0 : E) hR.ne']
    ext y
    simp only [mem_coneAnnulus_iff, mem_inter_iff, Set.mem_sdiff, mem_closedBall_zero_iff,
      mem_ball_zero_iff, not_lt]
    tauto
  have hT_shell := exists_fixedPoint_coneShell_of_ray hK isOpen_ball isOpen_ball
    (mem_ball_self hr) (by rw [closure_ball (0 : E) hr.ne']; exact closedBall_subset_ball hrR)
    isBounded_ball (hshell ▸ hT_cont) (hshell ▸ hT_maps) (hshell ▸ hT_comp)
    (fun y ⟨hyK, hyf⟩ ↦ h_le y hyK (by
      have := frontier_ball_subset_sphere hyf
      simpa using this))
    hy₀K hy₀_ne
    (fun y ⟨hyK, hyf⟩ ↦ h_ray y hyK (by
      have := frontier_ball_subset_sphere hyf
      simpa using this))
  rwa [hshell] at hT_shell

/-- Annular specialization for `IsCompletelyContinuousOn` operators on `coneAnnulus K r R` with
$0 < r < R$. -/
theorem exists_fixedPoint_coneAnnulus_of_ray_norm_le_of_isCompletelyContinuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsProperConvexCone K)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {T : E → E} (hT_cc : IsCompletelyContinuousOn T (coneAnnulus K r R))
    (hT_maps : MapsTo T (coneAnnulus K r R) K)
    (h_le : ∀ y ∈ K, ‖y‖ = R → ‖T y‖ ≤ ‖y‖)
    {y₀ : E} (hy₀K : y₀ ∈ K) (hy₀_ne : y₀ ≠ 0)
    (h_ray : ∀ y ∈ K, ‖y‖ = r → ∀ c : ℝ, 0 < c → y ≠ T y + c • y₀) :
    ∃ y ∈ coneAnnulus K r R, T y = y :=
  exists_fixedPoint_coneAnnulus_of_ray_norm_le hK hr hrR hT_cc.continuousOn hT_maps
    (hT_cc.isCompact_closure_image Subset.rfl
      (isBounded_closedBall.subset (fun _ hx ↦ mem_closedBall_zero_iff.mpr hx.2.2)))
    h_le hy₀K hy₀_ne h_ray

end GuoLakshmikantham

section WitnessesAndSharpness

/-- One-dimensional non-vacuity witness for `exists_fixedPoint_coneAnnulus_of_ray_norm_le`. -/
private theorem exists_witness_coneShell_Ici :
    ∃ y ∈ coneAnnulus (Ici (0 : ℝ)) 1 4, (y + 3) / 2 = y := by
  refine exists_fixedPoint_coneAnnulus_of_ray_norm_le_of_isCompletelyContinuousOn
    isProperConvexCone_Ici zero_lt_one (by norm_num)
    ⟨(continuous_id.add continuous_const).div_const 2 |>.continuousOn,
      fun b hb _ ↦ ?_⟩
    (fun y hy ↦ by have : 0 ≤ y := hy.1; simp only [mem_Ici]; linarith)
    (fun y hy hy4 ↦ ?_) (y₀ := (1 : ℝ)) (by norm_num) one_ne_zero
    (fun y hy hy1 c hc h ↦ ?_)
  · have hb_sub : b ⊆ Icc (1 : ℝ) 4 := fun y hyb ↦ by
      have := hb hyb
      rw [coneAnnulus_Ici_eq_Icc zero_le_one] at this
      exact this
    have himg : (fun y : ℝ ↦ (y + 3) / 2) '' b ⊆ Icc (2 : ℝ) (7 / 2) := by
      rintro _ ⟨y, hyb, rfl⟩
      have hyI := hb_sub hyb
      exact ⟨by linarith [hyI.1], by linarith [hyI.2]⟩
    exact isCompact_Icc.of_isClosed_subset isClosed_closure
      (closure_minimal himg isClosed_Icc)
  · have hy_nn : 0 ≤ y := hy
    rw [Real.norm_eq_abs, abs_of_nonneg hy_nn] at hy4
    rw [hy4, Real.norm_eq_abs]
    norm_num
  · have hy_nn : 0 ≤ y := hy
    rw [Real.norm_eq_abs, abs_of_nonneg hy_nn] at hy1
    rw [hy1, smul_eq_mul, mul_one] at h
    linarith

/-- Two-dimensional non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` verifying every hypothesis of
`exists_fixedPoint_coneAnnulus_of_ray_norm_le_of_isCompletelyContinuousOn`. -/
private theorem exists_witness_coneShell_euclideanTwo :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}
    let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ WithLp.toLp 2 ![2, 1]
    IsProperConvexCone K ∧
      ∃ y ∈ coneAnnulus K 1 4, T y = y := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
  let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ p
  have hK : IsProperConvexCone K := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change IsClosed ({x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} ∩ {x | 0 ≤ x 1})
      exact (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
        (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
    · intro x hx y hy a b ha hb _
      refine ⟨?_, ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)
    · simp [K]
    · intro c hc x hx
      exact ⟨mul_nonneg hc hx.1, mul_nonneg hc hx.2⟩
    · intro x hx hnx
      ext i
      fin_cases i
      · exact le_antisymm (neg_nonneg.mp hnx.1) hx.1
      · exact le_antisymm (neg_nonneg.mp hnx.2) hx.2
  refine ⟨hK, exists_fixedPoint_coneAnnulus_of_ray_norm_le_of_isCompletelyContinuousOn
    (r := 1) (R := 4) hK zero_lt_one (by norm_num) (isCompletelyContinuousOn_const p _)
    (fun _ _ ↦ ⟨by simp, by simp⟩)
    (fun y _ hy4 ↦ ?_)
    (y₀ := WithLp.toLp 2 ![1, 1]) ⟨by simp, by simp⟩
    (fun h ↦ by have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp at this)
    (fun y hx hy1 c hc h ↦ ?_)⟩
  · have hp_sq : ‖p‖ ^ 2 = 5 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [p, Fin.sum_univ_two]
      norm_num
    have hp_le : ‖p‖ ≤ 4 := by nlinarith [norm_nonneg p]
    simpa [T, hy4] using hp_le
  · have hc0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    have hy_sq : ‖y‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [Fin.sum_univ_two]
    have hx0_le : y 0 ≤ ‖y‖ := by nlinarith [sq_nonneg (y 1), norm_nonneg y]
    have hy0_eq : y 0 = 2 + c := by simpa [T, p] using hc0
    linarith

/-- Sharpness counterexample: dropping `Bornology.IsBounded Λ₂` breaks the cone-shell fixed-point
theorem even for completely continuous operators on `ℝ`, `K = [0, ∞)`, `Λ₁ = (-1, 1)`,
`Λ₂ = univ`, `T y = y + 1`, `y₀ = 1`. -/
theorem exists_counterexample_coneShell_without_isBounded :
    let K : Set ℝ := Ici 0
    let Λ₁ : Set ℝ := ball 0 1
    let Λ₂ : Set ℝ := univ
    let T : ℝ → ℝ := fun y ↦ y + 1
    let y₀ : ℝ := 1
    IsProperConvexCone K ∧ IsOpen Λ₁ ∧ IsOpen Λ₂ ∧ (0 : ℝ) ∈ Λ₁ ∧ closure Λ₁ ⊆ Λ₂ ∧
      IsCompletelyContinuousOn T (K ∩ (closure Λ₂ \ Λ₁)) ∧
      MapsTo T (K ∩ (closure Λ₂ \ Λ₁)) K ∧
      (∀ y ∈ K ∩ frontier Λ₂, ‖T y‖ ≤ ‖y‖) ∧
      y₀ ∈ K ∧ y₀ ≠ 0 ∧
      (∀ y ∈ K ∩ frontier Λ₁, ∀ c : ℝ, 0 < c → y ≠ T y + c • y₀) ∧
      (∀ y ∈ K ∩ (closure Λ₂ \ Λ₁), T y ≠ y) := by
  refine ⟨isProperConvexCone_Ici, isOpen_ball, isOpen_univ, mem_ball_self zero_lt_one,
    subset_univ _, ?_, ?_, ?_, by norm_num, one_ne_zero, ?_, ?_⟩
  · refine ⟨(continuous_id.add continuous_const).continuousOn, fun b _ hb_bdd ↦ ?_⟩
    obtain ⟨R, hR⟩ := hb_bdd.subset_closedBall 0
    refine isCompact_closedBall (1 : ℝ) R |>.of_isClosed_subset isClosed_closure ?_
    refine closure_minimal ?_ isClosed_closedBall
    rintro _ ⟨y, hyb, rfl⟩
    simpa [dist_eq_norm, add_sub_cancel_left] using hR hyb
  · intro y hy
    change 0 ≤ y + 1
    linarith [show 0 ≤ y from hy.1]
  · intro y hy
    simp at hy
  · intro y hy c hc h
    have hy_nn : 0 ≤ y := hy.1
    have hy_sp : ‖y‖ = 1 := by
      have := frontier_ball_subset_sphere hy.2
      simpa using this
    rw [Real.norm_eq_abs, abs_of_nonneg hy_nn] at hy_sp
    rw [smul_eq_mul, mul_one] at h
    linarith
  · intro y _ h
    linarith

end WitnessesAndSharpness

end FixedPoint

end
