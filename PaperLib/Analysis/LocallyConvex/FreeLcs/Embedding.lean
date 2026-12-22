module

public import PaperLib.Analysis.LocallyConvex.FreeLcs.Completeness
public import TauCeti.Topology.MetricSpace.Kuratowski

import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.TietzeExtension

/-!
# Subspace Embeddings of $L(Y) \hookrightarrow L(X)$ and $A(Y) \hookrightarrow A(X)$

This module establishes the continuous pseudometric extension theorems ($P$-embedding criteria),
Arens's Banach-valued extension theorem for paracompact Hausdorff spaces, and the resulting
topological subspace embeddings and binary coproduct decompositions of `FreeLocallyConvexSpace X`
($L(X)$) and `FreeAbelianTopologicalGroup X` ($A(X)$) (Arens 1952, Pestov 1988, Uspenskij 1991):

1. **General $P$-embedding criterion (`isEmbedding_map_of_pseudoMetric_ext`)**:
   Whenever $j : C(Y, X)$ is injective and every continuous pseudometric on $Y$ extends along $j$
   to a continuous pseudometric on $X$, both `FreeLocallyConvexSpace.map j` and
   `FreeAbelianTopologicalGroup.map j` are topological embeddings.
2. **Arens's Banach-valued extension and closed-subset embeddings in paracompact spaces**:
   Every continuous map from a closed subset of a paracompact Hausdorff space into a real Banach
   space extends continuously to the ambient space
   (`exists_continuous_extension_banach_of_isClosed_paracompact`, proved via paracompact
   partitions of unity and geometric-series iteration in `X →ᵇ E`). Combining this with
   `TauCeti.kuratowskiEmbedding` yields continuous pseudometric extension from closed subsets of
   paracompact Hausdorff spaces (`exists_extension_pseudoMetric_of_isClosed_paracompact`) and hence
   `FreeLocallyConvexSpace.isEmbedding_map_subtype_of_isClosed_paracompact` and
   `FreeAbelianTopologicalGroup.isEmbedding_map_subtype_of_isClosed_paracompact` (Uspenskij 1991;
   Chasco et al. 2007).
3. **Compact subspace embeddings in arbitrary Tychonoff spaces**:
   For any compact subset $K$ of a Tychonoff (`T35Space`) space $X$, every continuous pseudometric
   on $K$ extends first to the compact (hence paracompact) Hausdorff space $\beta X$ and then
   restricts to $X$ (`exists_extension_pseudoMetric_of_isCompact`), giving
   `FreeLocallyConvexSpace.isEmbedding_map_subtype_of_isCompact` and
   `FreeAbelianTopologicalGroup.isEmbedding_map_subtype_of_isCompact`.
4. **Retract closed embeddings and binary coproduct / clopen decompositions**:
   - `FreeLocallyConvexSpace.isClosedEmbedding_map_of_retract` and
     `FreeAbelianTopologicalGroup.isClosedEmbedding_map_of_retract`.
   - `FreeLocallyConvexSpace.sumEquiv` and `FreeAbelianTopologicalGroup.sumEquiv`, identifying
     $L(X_1 \oplus X_2) \simeq L(X_1) \times L(X_2)$ and
     $A(X_1 \oplus X_2) \simeq A(X_1) \times A(X_2)$, together with clopen binary splitting
     `FreeAbelianTopologicalGroup.clopenEquivProd`.

## Main declarations

- `FreeLocallyConvexSpace.isEmbedding_map_of_pseudoMetric_ext`
- `FreeAbelianTopologicalGroup.isEmbedding_map_of_pseudoMetric_ext`
- `FreeLocallyConvexSpace.exists_continuous_extension_banach_of_isClosed_paracompact`
- `FreeLocallyConvexSpace.exists_extension_pseudoMetric_of_isClosed_paracompact`
- `FreeLocallyConvexSpace.isEmbedding_map_subtype_of_isClosed_paracompact`
- `FreeAbelianTopologicalGroup.isEmbedding_map_subtype_of_isClosed_paracompact`
- `FreeLocallyConvexSpace.exists_extension_pseudoMetric_of_isCompact`
- `FreeLocallyConvexSpace.isEmbedding_map_subtype_of_isCompact`
- `FreeAbelianTopologicalGroup.isEmbedding_map_subtype_of_isCompact`
- `FreeLocallyConvexSpace.isClosedEmbedding_map_of_retract`
- `FreeAbelianTopologicalGroup.isClosedEmbedding_map_of_retract`
- `FreeLocallyConvexSpace.sumEquiv`
- `FreeAbelianTopologicalGroup.sumEquiv`
- `FreeAbelianTopologicalGroup.clopenEquivProd`

## References

* Arkady Leiderman, Vladimir Uspenskij, *Is the free locally convex space $L(X)$ nuclear?*,
  arXiv:2106.13413 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

universe u v

open Filter Function Set Topology
open scoped BoundedContinuousFunction NNReal Pointwise

namespace FreeLocallyConvexSpace

/-! ### 1. General $P$-embedding criterion for `L(Y) → L(X)` and `A(Y) → A(X)` -/

section PEmbedding

private lemma arensEellsSeminorm_map_eq_of_ext {Y : Type u} {X : Type v}
    [TopologicalSpace Y] [TopologicalSpace X] {j : C(Y, X)}
    {dY : Y → Y → ℝ} (hdY : IsPseudoMetric dY) {dX : X → X → ℝ} (hdX : IsPseudoMetric dX)
    (hext : ∀ y₁ y₂ : Y, dX (j y₁) (j y₂) = dY y₁ y₂) (v : zeroSubspace Y) :
    arensEellsSeminorm dX hdX
        ⟨map j v.val, by
          rw [mem_zeroSubspace_iff]
          have hhom : (augmentation X).comp (map j) = augmentation Y :=
            hom_ext fun y ↦ by simp
          exact (DFunLike.congr_fun hhom v.val).trans v.property⟩ =
      arensEellsSeminorm dY hdY v := by
  let vX : zeroSubspace X := ⟨map j v.val, by
    rw [mem_zeroSubspace_iff]
    have hhom : (augmentation X).comp (map j) = augmentation Y :=
      hom_ext fun y ↦ by simp
    exact (DFunLike.congr_fun hhom v.val).trans v.property⟩
  rw [arensEellsSeminorm_eq_sSup_lipschitz hdX vX, arensEellsSeminorm_eq_sSup_lipschitz hdY v]
  have heval_comp : ∀ fX : X → ℝ,
      evalFun fX (vX : FreeLocallyConvexSpace X) =
        evalFun (fX ∘ j) (v : FreeLocallyConvexSpace Y) := fun fX ↦ by
    change evalFun fX (map j v.val) = evalFun (fX ∘ j) v.val
    conv_lhs => rw [eq_sum_of v.val]
    rw [map_sum, map_sum, evalFun_eq_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [map_smul, map_smul, map_of, evalFun_of, smul_eq_mul, smul_eq_mul, Function.comp_apply]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, fun _ ↦ 0, fun _ _ ↦ by simpa using hdX.nonneg _ _,
        by simp [evalFun_eq_sum]⟩ ?_
    rintro _ ⟨fX, hfX, rfl⟩
    refine le_csSup ⟨arensEellsSeminorm dY hdY v, by
      rintro _ ⟨f, hf, rfl⟩
      exact abs_evalFun_le_arensEellsSeminorm hdY hf v⟩ ⟨fX ∘ j, fun y₁ y₂ ↦ ?_, ?_⟩
    · simpa only [Function.comp_apply, hext] using hfX (j y₁) (j y₂)
    · rw [heval_comp]
  · by_cases hsupp : (toFinsupp (v : FreeLocallyConvexSpace Y)).support.Nonempty
    · refine csSup_le ⟨0, fun _ ↦ 0, fun _ _ ↦ by simpa using hdY.nonneg _ _,
          by simp [evalFun_eq_sum]⟩ ?_
      rintro _ ⟨f, hf, rfl⟩
      let Sy := (toFinsupp (v : FreeLocallyConvexSpace Y)).support
      let fX : X → ℝ := fun x ↦ Sy.sup' hsupp fun y ↦ f y - dX (j y) x
      have hfX_lip : ∀ x₁ x₂ : X, |fX x₁ - fX x₂| ≤ dX x₁ x₂ := fun x₁ x₂ ↦ by
        have h12 : ∀ a b : X, fX a ≤ fX b + dX a b := fun a b ↦
          Finset.sup'_le hsupp _ fun y hy ↦ by
            have hle_b : f y - dX (j y) b ≤ fX b :=
              Finset.le_sup' (fun z ↦ f z - dX (j z) b) hy
            linarith [hdX.triangle (j y) a b]
        exact abs_sub_le_iff.mpr ⟨by linarith [h12 x₁ x₂], by linarith [h12 x₂ x₁, hdX.symm x₁ x₂]⟩
      have hfX_eq_on : ∀ y ∈ Sy, fX (j y) = f y := fun y hy ↦ by
        refine le_antisymm ?_ ?_
        · refine Finset.sup'_le hsupp _ fun z _ ↦ ?_
          rw [hext]
          have hzy := (abs_le.mp (hf z y)).2
          linarith [hdY.symm z y]
        · have h := Finset.le_sup' (fun z ↦ f z - dX (j z) (j y)) hy
          simpa [hdX.self] using h
      have heval_eq : evalFun fX (vX : FreeLocallyConvexSpace X) =
          evalFun f (v : FreeLocallyConvexSpace Y) := by
        rw [heval_comp, evalFun_eq_sum, evalFun_eq_sum]
        exact Finset.sum_congr rfl fun y hy ↦ by rw [Function.comp_apply, hfX_eq_on y hy]
      refine le_csSup ⟨arensEellsSeminorm dX hdX vX, by
        rintro _ ⟨g, hg, rfl⟩
        exact abs_evalFun_le_arensEellsSeminorm hdX hg vX⟩ ⟨fX, hfX_lip, ?_⟩
      rw [heval_eq]
    · rw [Finset.not_nonempty_iff_eq_empty] at hsupp
      have hv0 : v = 0 := by
        apply Subtype.ext; apply toFinsupp.injective; ext y
        have hnot : y ∉ (toFinsupp (v : FreeLocallyConvexSpace Y)).support := by simp [hsupp]
        simpa using Finsupp.notMem_support_iff.mp hnot
      have hvX0 : vX = 0 := by
        apply Subtype.ext; change map j v.val = 0; rw [hv0, Submodule.coe_zero, map_zero]
      rw [← arensEellsSeminorm_eq_sSup_lipschitz hdY v,
        ← arensEellsSeminorm_eq_sSup_lipschitz hdX vX, hv0, hvX0, map_zero, map_zero]

/-- If `j : C(Y, X)` is injective, then `map j` is injective. -/
theorem map_injective_of_injective {Y : Type u} {X : Type v}
    [TopologicalSpace Y] [TopologicalSpace X] {j : C(Y, X)} (hj : Function.Injective j) :
    Function.Injective (map j) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro u hu
  apply toFinsupp.injective
  ext y
  rw [map_zero, FunLike.coe_zero, Pi.zero_apply]
  have h0 := congrArg (fun z ↦ toFinsupp z (j y)) hu
  have hsum_u : map j u = ∑ z ∈ (toFinsupp u).support, (toFinsupp u z) • of (j z) := by
    conv_lhs => rw [eq_sum_of u]
    rw [map_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [map_smul, map_of]
  have hsum_app : ∀ (s : Finset Y) (g : Y → X →₀ ℝ) (x : X),
      (∑ z ∈ s, g z) x = ∑ z ∈ s, g z x := fun s g x ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
  rw [hsum_u, map_sum, hsum_app, map_zero, FunLike.coe_zero, Pi.zero_apply] at h0
  by_cases hy : y ∈ (toFinsupp u).support
  · rw [Finset.sum_eq_single y] at h0
    · simpa [toFinsupp_of] using h0
    · intro z _ hz
      have hne : j z ≠ j y := fun h ↦ hz (hj h)
      simp [toFinsupp_of, Finsupp.single_eq_of_ne (Ne.symm hne)]
    · intro hnot; exact absurd hy hnot
  · exact Finsupp.notMem_support_iff.mp hy

/-- **$P$-embedding theorem for `FreeLocallyConvexSpace`**: if `j : C(Y, X)` is injective and every
continuous pseudometric on `Y` extends along `j` to a continuous pseudometric on `X`, then
`map j : FreeLocallyConvexSpace Y →L[ℝ] FreeLocallyConvexSpace X` is a topological embedding. -/
theorem isEmbedding_map_of_pseudoMetric_ext {Y : Type u} {X : Type v}
    [TopologicalSpace Y] [TopologicalSpace X] {j : C(Y, X)} (hj : Function.Injective j)
    (hext : ∀ dY : PaperLib.TopologicalSpace.ContinuousPseudometric Y,
      ∃ dX : PaperLib.TopologicalSpace.ContinuousPseudometric X,
        ∀ y₁ y₂ : Y, dX.dist (j y₁) (j y₂) = dY.dist y₁ y₂) :
    IsEmbedding (map j) := by
  by_cases hY : Nonempty Y
  · obtain ⟨y₀⟩ := hY
    refine ⟨?_, map_injective_of_injective hj⟩
    rw [isInducing_iff_nhds]
    intro u₀
    refine le_antisymm (map_le_iff_le_comap.mp (map j).continuous.continuousAt) ?_
    have haug_comp : (augmentation X).comp (map j) = augmentation Y :=
      hom_ext fun y ↦ by simp
    have h0 : ∀ U ∈ 𝓝 (0 : FreeLocallyConvexSpace Y), U ∈ Filter.comap (map j) (𝓝 0) := by
      intro U hU
      have hpre_split : (equivZeroSubspaceProdReal y₀).symm ⁻¹' U ∈
          𝓝 ((0 : zeroSubspace Y), (0 : ℝ)) :=
        (equivZeroSubspaceProdReal y₀).symm.continuous.continuousAt (by simpa using hU)
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre_split
      rcases hpre_split with ⟨U₁, hU₁, U₂, hU₂, hU₁₂⟩
      obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.mp hU₂
      obtain ⟨⟨s, r₁⟩, hr₁_pos, hsr₁⟩ :=
        (withSeminorms_arensEellsSeminorm (X := Y)).hasBasis_zero_ball.mem_iff.mp hU₁
      classical
      choose dX hdX_ext using hext
      let pX_fam : PaperLib.TopologicalSpace.ContinuousPseudometric X →
          Seminorm ℝ (zeroSubspace X) :=
        fun D ↦ arensEellsSeminorm D.dist D.isContinuousPseudoMetric.toIsPseudoMetric
      let sX : Finset (PaperLib.TopologicalSpace.ContinuousPseudometric X) := s.image dX
      have hball_X : (sX.sup pX_fam).ball 0 r₁ ∈ 𝓝 (0 : zeroSubspace X) :=
        (withSeminorms_arensEellsSeminorm (X := X)).hasBasis_zero_ball.mem_of_mem
          (i := (sX, r₁)) hr₁_pos
      let W : Set (FreeLocallyConvexSpace X) :=
        projZeroSubspace (j y₀) ⁻¹' ((sX.sup pX_fam).ball 0 r₁) ∩
          { z | |augmentation X z| < r₂ }
      have hW_nhds : W ∈ 𝓝 (0 : FreeLocallyConvexSpace X) := by
        refine Filter.inter_mem ?_ ?_
        · exact (projZeroSubspace (j y₀)).continuous.continuousAt (by simpa using hball_X)
        · exact (isOpen_Iio.preimage (augmentation X).continuous.abs).mem_nhds (by simp [hr₂_pos])
      refine Filter.mem_of_superset (Filter.preimage_mem_comap hW_nhds) ?_
      rintro u ⟨hu₁, hu₂⟩
      have haug_u : augmentation X (map j u) = augmentation Y u := DFunLike.congr_fun haug_comp u
      have hproj_eq : (projZeroSubspace (j y₀) (map j u) : FreeLocallyConvexSpace X) =
          map j (projZeroSubspace y₀ u).val := by
        simp [projZeroSubspace_apply, map_sub, map_smul, map_of, haug_u]
      have hmem_U₁ : projZeroSubspace y₀ u ∈ U₁ := by
        refine hsr₁ ?_
        change projZeroSubspace (j y₀) (map j u) ∈ (sX.sup pX_fam).ball 0 r₁ at hu₁
        rw [Seminorm.mem_ball_zero] at hu₁ ⊢
        refine Seminorm.finset_sup_apply_lt hr₁_pos fun d hd_mem ↦ ?_
        have hdX_mem : dX d ∈ sX := Finset.mem_image_of_mem dX hd_mem
        have hle_sup : pX_fam (dX d) (projZeroSubspace (j y₀) (map j u)) ≤
            (sX.sup pX_fam) (projZeroSubspace (j y₀) (map j u)) :=
          (Finset.le_sup (f := pX_fam) hdX_mem) _
        have heq_ae : pX_fam (dX d) (projZeroSubspace (j y₀) (map j u)) =
            arensEellsSeminorm d.dist d.isContinuousPseudoMetric.toIsPseudoMetric
              (projZeroSubspace y₀ u) := by
          have hsub_eq : projZeroSubspace (j y₀) (map j u) =
              ⟨map j (projZeroSubspace y₀ u).val, by
                rw [mem_zeroSubspace_iff]
                exact (DFunLike.congr_fun haug_comp _).trans (projZeroSubspace y₀ u).property⟩ :=
            Subtype.ext hproj_eq
          rw [hsub_eq]
          exact arensEellsSeminorm_map_eq_of_ext d.isContinuousPseudoMetric.toIsPseudoMetric
            (dX d).isContinuousPseudoMetric.toIsPseudoMetric (hdX_ext d) (projZeroSubspace y₀ u)
        exact heq_ae ▸ hle_sup.trans_lt hu₁
      have hmem_U₂ : augmentation Y u ∈ U₂ := by
        refine hr₂_sub ?_
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, ← haug_u]
        exact hu₂
      have hpair : (projZeroSubspace y₀ u, augmentation Y u) ∈ U₁ ×ˢ U₂ := ⟨hmem_U₁, hmem_U₂⟩
      have h_equiv : (equivZeroSubspaceProdReal y₀).symm
          (projZeroSubspace y₀ u, augmentation Y u) = u :=
        (equivZeroSubspaceProdReal y₀).left_inv u
      simpa [h_equiv] using hU₁₂ hpair
    intro U hU
    have hU0 : (fun z ↦ u₀ + z) ⁻¹' U ∈ 𝓝 (0 : FreeLocallyConvexSpace Y) :=
      (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hU)
    rcases Filter.mem_comap.mp (h0 _ hU0) with ⟨W, hW0, hWU⟩
    let W' := (fun x ↦ x - map j u₀) ⁻¹' W
    have hW'_nhds : W' ∈ 𝓝 (map j u₀) :=
      (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds (by simpa using hW0)
    refine Filter.mem_of_superset (Filter.preimage_mem_comap hW'_nhds) fun z hz ↦ ?_
    have hz_diff : map j (z - u₀) ∈ W := by simpa [W', map_sub] using hz
    have hmem : u₀ + (z - u₀) ∈ U := hWU hz_diff
    simpa using hmem
  · have : IsEmpty Y := not_nonempty_iff.mp hY
    have : Subsingleton (FreeLocallyConvexSpace Y) := inferInstance
    refine ⟨isInducing_iff_nhds.mpr fun u ↦ le_antisymm
      (map_le_iff_le_comap.mp (map j).continuous.continuousAt) ?_,
      Function.injective_of_subsingleton _⟩
    intro U hU
    refine Filter.mem_of_superset (Filter.preimage_mem_comap Filter.univ_mem) fun b _ ↦ ?_
    rw [Subsingleton.elim b u]
    exact mem_of_mem_nhds hU

end PEmbedding

end FreeLocallyConvexSpace

namespace FreeAbelianTopologicalGroup

/-- **$P$-embedding theorem for `FreeAbelianTopologicalGroup`**: if `j : C(Y, X)` is injective and
every continuous pseudometric on `Y` extends along `j` to a continuous pseudometric on `X`, then
`FreeAbelianTopologicalGroup.map j` is a topological embedding. -/
theorem isEmbedding_map_of_pseudoMetric_ext {Y : Type u} {X : Type v}
    [TopologicalSpace Y] [TopologicalSpace X] {j : C(Y, X)} (hj : Function.Injective j)
    (hext : ∀ dY : PaperLib.TopologicalSpace.ContinuousPseudometric Y,
      ∃ dX : PaperLib.TopologicalSpace.ContinuousPseudometric X,
        ∀ y₁ y₂ : Y, dX.dist (j y₁) (j y₂) = dY.dist y₁ y₂) :
    IsEmbedding (map j) := by
  have hcomm : (FreeLocallyConvexSpace.toFreeLcs X ∘ map j :
      FreeAbelianTopologicalGroup Y → FreeLocallyConvexSpace X) =
      FreeLocallyConvexSpace.map j ∘ FreeLocallyConvexSpace.toFreeLcs Y := by
    let lhsHom : FreeAbelianTopologicalGroup Y →ₜ+ FreeLocallyConvexSpace X :=
      (FreeLocallyConvexSpace.toFreeLcs X).comp (map j)
    let rhsHom : FreeAbelianTopologicalGroup Y →ₜ+ FreeLocallyConvexSpace X :=
      { toAddMonoidHom :=
          (FreeLocallyConvexSpace.map j).toAddMonoidHom.comp
            (FreeLocallyConvexSpace.toFreeLcs Y).toAddMonoidHom
        continuous_toFun :=
          (FreeLocallyConvexSpace.map j).continuous.comp
            (FreeLocallyConvexSpace.toFreeLcs Y).continuous }
    have heq : lhsHom = rhsHom := hom_ext fun y ↦ by
      change FreeLocallyConvexSpace.toFreeLcs X (map j (of y)) =
        FreeLocallyConvexSpace.map j (FreeLocallyConvexSpace.toFreeLcs Y (of y))
      simp
    exact funext (DFunLike.congr_fun heq)
  have hemb_comp : IsEmbedding (FreeLocallyConvexSpace.toFreeLcs X ∘ map j) := by
    rw [hcomm]
    exact (FreeLocallyConvexSpace.isEmbedding_map_of_pseudoMetric_ext hj hext).comp
      (FreeLocallyConvexSpace.isEmbedding_toFreeLcs Y)
  exact IsEmbedding.of_comp (map j).continuous (FreeLocallyConvexSpace.toFreeLcs X).continuous
    hemb_comp

end FreeAbelianTopologicalGroup

namespace FreeLocallyConvexSpace

/-! ### 2. Arens's Banach-valued extension and closed/compact subspace embeddings -/

section ClosedAndCompactEmbeddings

private lemma arens_approx_step {X : Type u} [TopologicalSpace X] [NormalSpace X]
    [ParacompactSpace X] {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set X} (hs : IsClosed s) {h : C(s, E)} {M : ℝ} (hM_pos : 0 < M)
    (hh_le : ∀ y : s, ‖h y‖ ≤ M) :
    ∃ φ : X →ᵇ E, ‖φ‖ ≤ M ∧ ∀ y : s, ‖h y - φ y.val‖ ≤ M / 2 := by
  classical
  let t : X → Set E := fun x ↦
    if hxs : x ∈ s then Metric.closedBall 0 M ∩ Metric.ball (h ⟨x, hxs⟩) (M / 2)
    else Metric.closedBall 0 M
  have ht_conv : ∀ x : X, Convex ℝ (t x) := fun x ↦ by
    dsimp only [t]
    split_ifs with hxs
    · exact (convex_closedBall (0 : E) M).inter (convex_ball (h ⟨x, hxs⟩) (M / 2))
    · exact convex_closedBall (0 : E) M
  have hlocal : ∀ x : X, ∃ c : E, ∀ᶠ z in 𝓝 x, c ∈ t z := fun x ↦ by
    by_cases hxs : x ∈ s
    · refine ⟨h ⟨x, hxs⟩, ?_⟩
      have hopen_s : IsOpen { y : s | dist (h ⟨x, hxs⟩) (h y) < M / 2 } :=
        isOpen_lt (continuous_const.dist h.continuous) continuous_const
      obtain ⟨O, hOo, hOs⟩ := isOpen_induced_iff.mp hopen_s
      have hxO : x ∈ O := by
        have hmem : (⟨x, hxs⟩ : s) ∈ Subtype.val ⁻¹' O := by
          rw [hOs]
          simp [half_pos hM_pos]
        exact hmem
      filter_upwards [hOo.mem_nhds hxO] with z hzO
      dsimp only [t]
      split_ifs with hzs
      · refine ⟨by simpa [Metric.mem_closedBall] using hh_le ⟨x, hxs⟩, ?_⟩
        have hz_pre : (⟨z, hzs⟩ : s) ∈ Subtype.val ⁻¹' O := hzO
        rw [hOs] at hz_pre
        exact hz_pre
      · simpa [Metric.mem_closedBall] using hh_le ⟨x, hxs⟩
    · refine ⟨0, ?_⟩
      filter_upwards [hs.isOpen_compl.mem_nhds hxs] with z hz_not
      have hnot : z ∉ s := hz_not
      simp [t, hnot, Metric.mem_closedBall, hM_pos.le]
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const ht_conv hlocal
  let φ : X →ᵇ E := BoundedContinuousFunction.ofNormedAddCommGroup g g.continuous M fun x ↦ by
    have hgx := hg x
    dsimp only [t] at hgx
    split_ifs at hgx with hxs
    · simpa [Metric.mem_closedBall] using hgx.1
    · simpa [Metric.mem_closedBall] using hgx
  refine ⟨φ, BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hM_pos.le _, fun y ↦ ?_⟩
  have hgy := hg y.val
  have hys : y.val ∈ s := y.property
  simp only [t, hys, ↓reduceDIte] at hgy
  have hball : g y.val ∈ Metric.ball (h y) (M / 2) := hgy.2
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hball
  exact hball.le

private lemma exists_bounded_banach_extension_of_isClosed_paracompact {X : Type u}
    [TopologicalSpace X] [NormalSpace X] [ParacompactSpace X] {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {s : Set X} (hs : IsClosed s)
    (h : C(s, E)) (hh_bdd : ∀ y : s, ‖h y‖ ≤ 1) :
    ∃ H : X →ᵇ E, ∀ y : s, H y.val = h y := by
  let step : ∀ (n : ℕ) (r : C(s, E)), (∀ y : s, ‖r y‖ ≤ (1 / 2 : ℝ) ^ n) →
      { φ : X →ᵇ E // ‖φ‖ ≤ (1 / 2 : ℝ) ^ n ∧ ∀ y : s, ‖r y - φ y.val‖ ≤ (1 / 2 : ℝ) ^ (n + 1) } :=
    fun n r hr ↦ by
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
      have hex := arens_approx_step hs hpos hr
      refine ⟨Classical.choose hex, (Classical.choose_spec hex).1, fun y ↦ ?_⟩
      have hle := (Classical.choose_spec hex).2 y
      rwa [pow_succ, mul_one_div]
  let recSeq : ∀ n : ℕ, { p : C(s, E) × (X →ᵇ E) //
      (∀ y : s, ‖p.1 y‖ ≤ (1 / 2 : ℝ) ^ n) ∧ ‖p.2‖ ≤ (1 / 2 : ℝ) ^ n ∧
      (∀ y : s, ‖p.1 y - p.2 y.val‖ ≤ (1 / 2 : ℝ) ^ (n + 1)) } :=
    Nat.rec
      (let hv := step 0 h (by simpa using hh_bdd)
       ⟨(h, hv.val), by simpa using hh_bdd, hv.property.1, hv.property.2⟩)
      fun n prev ↦
        let r_next : C(s, E) :=
          ⟨fun y ↦ prev.val.1 y - prev.val.2 y.val,
            prev.val.1.continuous.sub (prev.val.2.continuous.comp continuous_subtypeVal)⟩
        let hv := step (n + 1) r_next prev.property.2.2
        ⟨(r_next, hv.val), prev.property.2.2, hv.property.1, hv.property.2⟩
  let φ : ℕ → (X →ᵇ E) := fun n ↦ (recSeq n).val.2
  have hφ_norm : ∀ n : ℕ, ‖φ n‖ ≤ (1 / 2 : ℝ) ^ n := fun n ↦ (recSeq n).property.2.1
  have hrem_eq : ∀ (n : ℕ) (y : s),
      (recSeq n).val.1 y = h y - ∑ k ∈ Finset.range n, φ k y.val := by
    intro n y
    induction n with
    | zero => simp [recSeq]
    | succ m ih =>
      have hrec : (recSeq (m + 1)).val.1 y = (recSeq m).val.1 y - φ m y.val := rfl
      rw [hrec, ih, Finset.sum_range_succ, sub_sub]
  have hsummable : Summable φ :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num) (by norm_num)) hφ_norm
  let H : X →ᵇ E := ∑' n : ℕ, φ n
  refine ⟨H, fun y ↦ ?_⟩
  have hhasSum_eval : HasSum (fun n ↦ φ n y.val) (H y.val) := by
    let hclm : (X →ᵇ E) →L[ℝ] E := BoundedContinuousFunction.evalCLM ℝ y.val
    simpa [H, hclm] using hclm.hasSum hsummable.hasSum
  have htendsto_hy : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, φ k y.val) atTop (𝓝 (h y)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    have hrem : h y - ∑ k ∈ Finset.range n, φ k y.val = (recSeq n).val.1 y := (hrem_eq n y).symm
    rw [hrem]
    have hle : ‖(recSeq n).val.1 y‖ ≤ (1 / 2 : ℝ) ^ n := (recSeq n).property.1 y
    have hpow_le : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    exact (hle.trans hpow_le).trans_lt hN
  exact tendsto_nhds_unique hhasSum_eval.tendsto_sum_nat htendsto_hy

/-- **Arens's Banach-valued Tietze extension theorem (1952)**: for any paracompact Hausdorff space
`X`, closed subset `s ⊆ X`, real Banach space `E`, and continuous map `f : C(s, E)`, there exists
a continuous extension `F : C(X, E)` satisfying `∀ y : s, F y.val = f y`. -/
theorem exists_continuous_extension_banach_of_isClosed_paracompact {X : Type u}
    [TopologicalSpace X] [ParacompactSpace X] [T2Space X] {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {s : Set X} (hs : IsClosed s)
    (f : C(s, E)) :
    ∃ F : C(X, E), ∀ y : s, F y.val = f y := by
  have : NormalSpace X := NormalSpace.of_paracompactSpace_r1Space
  let normMap : C(s, ℝ) := ⟨fun y ↦ ‖f y‖ + 1, f.continuous.norm.add continuous_const⟩
  obtain ⟨rExt, hrExt⟩ := ContinuousMap.exists_restrict_eq hs normMap
  let R : C(X, ℝ) := ⟨fun x ↦ max 1 (rExt x), continuous_const.max rExt.continuous⟩
  have hR_pos : ∀ x : X, 0 < R x := fun x ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR_on_s : ∀ y : s, R y.val = ‖f y‖ + 1 := fun y ↦ by
    have hry : rExt y.val = ‖f y‖ + 1 := congrFun (congrArg DFunLike.coe hrExt) y
    change max 1 (rExt y.val) = ‖f y‖ + 1
    rw [hry]
    exact max_eq_right (by linarith [norm_nonneg (f y)])
  let h : C(s, E) :=
    ⟨fun y ↦ (R y.val)⁻¹ • f y,
      ((R.continuous.comp continuous_subtypeVal).inv₀
        fun y ↦ (hR_pos y.val).ne').smul f.continuous⟩
  have hh_bdd : ∀ y : s, ‖h y‖ ≤ 1 := fun y ↦ by
    change ‖(R y.val)⁻¹ • f y‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hR_pos y.val), hR_on_s y,
      inv_mul_le_iff₀]
    · linarith
    · positivity
  obtain ⟨H, hH⟩ := exists_bounded_banach_extension_of_isClosed_paracompact hs h hh_bdd
  refine ⟨⟨fun x ↦ R x • H x, R.continuous.smul H.continuous⟩, fun y ↦ ?_⟩
  change R y.val • H y.val = f y
  rw [hH y]
  change R y.val • ((R y.val)⁻¹ • f y) = f y
  rw [smul_smul, mul_inv_cancel₀ (hR_pos y.val).ne', one_smul]

private structure PseudoMetricCarrier {Y : Type u} [TopologicalSpace Y]
    (_d : PaperLib.TopologicalSpace.ContinuousPseudometric Y) where
  val : Y

/-- **Arens--Uspenskij continuous pseudometric extension theorem**: for any closed subset
`s ⊆ X` of a paracompact Hausdorff space `X`, every continuous pseudometric on `s` extends to a
continuous pseudometric on `X`. -/
theorem exists_extension_pseudoMetric_of_isClosed_paracompact {X : Type u} [TopologicalSpace X]
    [ParacompactSpace X] [T2Space X] {s : Set X} (hs : IsClosed s)
    (d : PaperLib.TopologicalSpace.ContinuousPseudometric s) :
    ∃ D : PaperLib.TopologicalSpace.ContinuousPseudometric X,
      ∀ x y : s, D.dist x.val y.val = d.dist x y := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · refine ⟨⟨fun _ _ ↦ 0, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ by norm_num,
      continuous_const⟩, fun x _ ↦ ?_⟩
    exact False.elim x.property
  · let y₀ : PseudoMetricCarrier d := ⟨⟨x₀, hx₀⟩⟩
    let _ : PseudoMetricSpace (PseudoMetricCarrier d) :=
      { dist := fun a b ↦ d.dist a.val b.val
        dist_self := fun a ↦ d.dist_self a.val
        dist_comm := fun a b ↦ d.dist_comm a.val b.val
        dist_triangle := fun a b c ↦ d.dist_triangle a.val b.val c.val }
    let toCarrier : s → PseudoMetricCarrier d := fun y ↦ ⟨y⟩
    have hto_cont : Continuous toCarrier := by
      rw [continuous_iff_continuousAt]
      intro z₀
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hcont : Continuous fun z : s ↦ d.dist z z₀ :=
        d.continuous_dist.comp (continuous_id.prodMk continuous_const)
      exact (isOpen_Iio.preimage hcont).mem_nhds (by simp [hε])
    let f : C(s, PseudoMetricCarrier d →ᵇ ℝ) :=
      ⟨fun y ↦ TauCeti.kuratowskiEmbedding y₀ (toCarrier y),
        (TauCeti.isometry_kuratowskiEmbedding y₀).continuous.comp hto_cont⟩
    obtain ⟨F, hF⟩ := exists_continuous_extension_banach_of_isClosed_paracompact hs f
    refine ⟨(IsContinuousPseudoMetric.dist.comp F).toContinuousPseudometric, fun x y ↦ ?_⟩
    rw [IsContinuousPseudoMetric.toContinuousPseudometric_dist]
    change dist (F x.val) (F y.val) = d.dist x y
    rw [hF x, hF y]
    exact (TauCeti.isometry_kuratowskiEmbedding y₀).dist_eq (toCarrier x) (toCarrier y)

/-- **Uspenskij's closed-subspace embedding theorem for $L(X)$**: for any closed subset `s ⊆ X` of
a paracompact Hausdorff space `X`, the canonical continuous linear map
`map ⟨Subtype.val, continuous_subtypeVal⟩ : FreeLocallyConvexSpace s →L[ℝ]
FreeLocallyConvexSpace X` is a topological embedding. -/
theorem isEmbedding_map_subtype_of_isClosed_paracompact {X : Type u} [TopologicalSpace X]
    [ParacompactSpace X] [T2Space X] {s : Set X} (hs : IsClosed s) :
    IsEmbedding (map ⟨(Subtype.val : s → X), continuous_subtypeVal⟩) :=
  isEmbedding_map_of_pseudoMetric_ext Subtype.val_injective
    (exists_extension_pseudoMetric_of_isClosed_paracompact hs)

/-- **Compact-subspace continuous pseudometric extension**: for any compact subset `K` of a
Tychonoff (`T35Space`) space `X`, every continuous pseudometric on `K` extends to a continuous
pseudometric on `X`. -/
theorem exists_extension_pseudoMetric_of_isCompact {X : Type u} [TopologicalSpace X] [T35Space X]
    {K : Set X} (hK : IsCompact K) (d : PaperLib.TopologicalSpace.ContinuousPseudometric K) :
    ∃ D : PaperLib.TopologicalSpace.ContinuousPseudometric X,
      ∀ x y : K, D.dist x.val y.val = d.dist x y := by
  let j : K → StoneCech X := stoneCechUnit ∘ Subtype.val
  have hj_emb : IsEmbedding j := isEmbedding_stoneCechUnit.comp IsEmbedding.subtypeVal
  have hj_comp : IsCompact (Set.range j) := by
    rw [← Set.image_univ]
    exact isCompact_iff_isCompact_univ.mp hK |>.image hj_emb.continuous
  have hj_closed : IsClosed (Set.range j) := hj_comp.isClosed
  let e : K ≃ₜ Set.range j := hj_emb.toHomeomorph
  let d_img : PaperLib.TopologicalSpace.ContinuousPseudometric (Set.range j) :=
    (d.isContinuousPseudoMetric.comp ⟨e.symm, e.symm.continuous⟩).toContinuousPseudometric
  obtain ⟨Dβ, hDβ⟩ := exists_extension_pseudoMetric_of_isClosed_paracompact hj_closed d_img
  refine ⟨(Dβ.isContinuousPseudoMetric.comp
      ⟨stoneCechUnit, continuous_stoneCechUnit⟩).toContinuousPseudometric, fun x y ↦ ?_⟩
  rw [IsContinuousPseudoMetric.toContinuousPseudometric_dist]
  change Dβ.dist (e x).val (e y).val = d.dist x y
  rw [hDβ (e x) (e y)]
  simp [d_img]

/-- **Compact-subspace embedding theorem for $L(X)$**: for any compact subset `K` of a Tychonoff
(`T35Space`) space `X`, `map ⟨Subtype.val, continuous_subtypeVal⟩ :
FreeLocallyConvexSpace K →L[ℝ] FreeLocallyConvexSpace X` is a topological embedding. -/
theorem isEmbedding_map_subtype_of_isCompact {X : Type u} [TopologicalSpace X] [T35Space X]
    {K : Set X} (hK : IsCompact K) :
    IsEmbedding (map ⟨(Subtype.val : K → X), continuous_subtypeVal⟩) :=
  isEmbedding_map_of_pseudoMetric_ext Subtype.val_injective
    (exists_extension_pseudoMetric_of_isCompact hK)

end ClosedAndCompactEmbeddings

end FreeLocallyConvexSpace

namespace FreeAbelianTopologicalGroup

/-- **Uspenskij's closed-subspace embedding theorem for $A(X)$**: for any closed subset `s ⊆ X` of
a paracompact Hausdorff space `X`, `FreeAbelianTopologicalGroup.map ⟨Subtype.val,
continuous_subtypeVal⟩` is a topological embedding. -/
theorem isEmbedding_map_subtype_of_isClosed_paracompact {X : Type u} [TopologicalSpace X]
    [ParacompactSpace X] [T2Space X] {s : Set X} (hs : IsClosed s) :
    IsEmbedding (map ⟨(Subtype.val : s → X), continuous_subtypeVal⟩) :=
  isEmbedding_map_of_pseudoMetric_ext Subtype.val_injective
    (FreeLocallyConvexSpace.exists_extension_pseudoMetric_of_isClosed_paracompact hs)

/-- **Compact-subspace embedding theorem for $A(X)$**: for any compact subset `K` of a Tychonoff
(`T35Space`) space `X`, `FreeAbelianTopologicalGroup.map ⟨Subtype.val, continuous_subtypeVal⟩` is
a topological embedding. -/
theorem isEmbedding_map_subtype_of_isCompact {X : Type u} [TopologicalSpace X] [T35Space X]
    {K : Set X} (hK : IsCompact K) :
    IsEmbedding (map ⟨(Subtype.val : K → X), continuous_subtypeVal⟩) :=
  isEmbedding_map_of_pseudoMetric_ext Subtype.val_injective
    (FreeLocallyConvexSpace.exists_extension_pseudoMetric_of_isCompact hK)

end FreeAbelianTopologicalGroup

/-! ### 3. Retract closed embeddings and binary coproduct / clopen decompositions -/

namespace FreeLocallyConvexSpace

section RetractAndSum

/-- If `j : C(Y, X)` admits a continuous left inverse `r : C(X, Y)` (`r.comp j = .id Y`) into a
Tychonoff space `X`, then `map j` is a closed topological embedding. -/
theorem isClosedEmbedding_map_of_retract {Y : Type u} {X : Type v}
    [TopologicalSpace Y] [TopologicalSpace X] [T35Space X] {j : C(Y, X)} {r : C(X, Y)}
    (hrj : r.comp j = ContinuousMap.id Y) :
    IsClosedEmbedding (map j) := by
  have hcomp : (map r).comp (map j) = ContinuousLinearMap.id ℝ (FreeLocallyConvexSpace Y) := by
    rw [← map_comp, hrj, map_id]
  have hleft : LeftInverse (map r) (map j) := fun u ↦ DFunLike.congr_fun hcomp u
  have hemb : IsEmbedding (map j) := hleft.isEmbedding (map r).continuous (map j).continuous
  have hrange : Set.range (map j) = { w : FreeLocallyConvexSpace X | map j (map r w) = w } := by
    ext w
    refine ⟨?_, fun hw ↦ ⟨map r w, hw⟩⟩
    rintro ⟨u, rfl⟩
    exact congrArg (map j) (hleft u)
  refine ⟨hemb, ?_⟩
  rw [hrange]
  exact isClosed_eq ((map j).continuous.comp (map r).continuous) continuous_id

/-- Binary coproduct topological linear isomorphism
`FreeLocallyConvexSpace (X₁ ⊕ X₂) ≃L[ℝ] FreeLocallyConvexSpace X₁ × FreeLocallyConvexSpace X₂`. -/
@[expose] def sumEquiv (X₁ : Type u) (X₂ : Type v) [TopologicalSpace X₁] [TopologicalSpace X₂] :
    FreeLocallyConvexSpace (X₁ ⊕ X₂) ≃L[ℝ]
      FreeLocallyConvexSpace X₁ × FreeLocallyConvexSpace X₂ :=
  let fwd : FreeLocallyConvexSpace (X₁ ⊕ X₂) →L[ℝ]
      FreeLocallyConvexSpace X₁ × FreeLocallyConvexSpace X₂ :=
    lift ⟨fun s ↦ Sum.elim (fun x₁ ↦ (of x₁, 0)) (fun x₂ ↦ (0, of x₂)) s,
      continuous_sum_dom.mpr
        ⟨continuous_of.prodMk continuous_const, continuous_const.prodMk continuous_of⟩⟩
  let bwd : FreeLocallyConvexSpace X₁ × FreeLocallyConvexSpace X₂ →L[ℝ]
      FreeLocallyConvexSpace (X₁ ⊕ X₂) :=
    (map ⟨Sum.inl, continuous_inl⟩).coprod (map ⟨Sum.inr, continuous_inr⟩)
  ContinuousLinearEquiv.ofContinuousLinearMap fwd bwd
    (ContinuousLinearMap.ext fun p ↦ by
      rcases p with ⟨u₁, u₂⟩
      have h1 : (fwd.comp (map ⟨Sum.inl, continuous_inl⟩)) u₁ = (u₁, 0) := by
        have hh : fwd.comp (map ⟨Sum.inl, continuous_inl⟩) =
            ContinuousLinearMap.inl ℝ (FreeLocallyConvexSpace X₁) (FreeLocallyConvexSpace X₂) :=
          hom_ext fun x₁ ↦ by simp [fwd]
        exact DFunLike.congr_fun hh u₁
      have h2 : (fwd.comp (map ⟨Sum.inr, continuous_inr⟩)) u₂ = (0, u₂) := by
        have hh : fwd.comp (map ⟨Sum.inr, continuous_inr⟩) =
            ContinuousLinearMap.inr ℝ (FreeLocallyConvexSpace X₁) (FreeLocallyConvexSpace X₂) :=
          hom_ext fun x₂ ↦ by simp [fwd]
        exact DFunLike.congr_fun hh u₂
      change fwd (map ⟨Sum.inl, continuous_inl⟩ u₁ + map ⟨Sum.inr, continuous_inr⟩ u₂) = (u₁, u₂)
      rw [map_add, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, h1, h2]
      simp)
    (hom_ext fun s ↦ by cases s <;> simp [fwd, bwd])

@[simp]
theorem sumEquiv_of_inl {X₁ : Type u} {X₂ : Type v} [TopologicalSpace X₁] [TopologicalSpace X₂]
    (x₁ : X₁) :
    sumEquiv X₁ X₂ (of (Sum.inl x₁)) = (of x₁, 0) :=
  lift_of _ (Sum.inl x₁)

@[simp]
theorem sumEquiv_of_inr {X₁ : Type u} {X₂ : Type v} [TopologicalSpace X₁] [TopologicalSpace X₂]
    (x₂ : X₂) :
    sumEquiv X₁ X₂ (of (Sum.inr x₂)) = (0, of x₂) :=
  lift_of _ (Sum.inr x₂)

end RetractAndSum

end FreeLocallyConvexSpace

namespace FreeAbelianTopologicalGroup

section RetractAndSum

/-- If `j : C(Y, X)` admits a continuous left inverse `r : C(X, Y)` (`r.comp j = .id Y`) into a
Tychonoff space `X`, then `FreeAbelianTopologicalGroup.map j` is a closed topological embedding. -/
theorem isClosedEmbedding_map_of_retract {Y : Type u} {X : Type v}
    [TopologicalSpace Y] [TopologicalSpace X] [T35Space X] {j : C(Y, X)} {r : C(X, Y)}
    (hrj : r.comp j = ContinuousMap.id Y) :
    IsClosedEmbedding (map j) := by
  have hcomp : (map r).comp (map j) =
      ContinuousAddMonoidHom.id (FreeAbelianTopologicalGroup Y) := by
    rw [← map_comp, hrj, map_id]
  have hleft : LeftInverse (map r) (map j) := fun u ↦ DFunLike.congr_fun hcomp u
  have hemb : IsEmbedding (map j) := hleft.isEmbedding (map r).continuous (map j).continuous
  have hrange : Set.range (map j) =
      { w : FreeAbelianTopologicalGroup X | map j (map r w) = w } := by
    ext w
    refine ⟨?_, fun hw ↦ ⟨map r w, hw⟩⟩
    rintro ⟨u, rfl⟩
    exact congrArg (map j) (hleft u)
  refine ⟨hemb, ?_⟩
  rw [hrange]
  exact isClosed_eq ((map j).continuous.comp (map r).continuous) continuous_id

/-- Binary coproduct topological additive group isomorphism
`FreeAbelianTopologicalGroup (X₁ ⊕ X₂) ≃ₜ+
FreeAbelianTopologicalGroup X₁ × FreeAbelianTopologicalGroup X₂`. -/
@[expose] def sumEquiv (X₁ : Type u) (X₂ : Type v) [TopologicalSpace X₁] [TopologicalSpace X₂] :
    FreeAbelianTopologicalGroup (X₁ ⊕ X₂) ≃ₜ+
      FreeAbelianTopologicalGroup X₁ × FreeAbelianTopologicalGroup X₂ :=
  let fwd : FreeAbelianTopologicalGroup (X₁ ⊕ X₂) →ₜ+
      FreeAbelianTopologicalGroup X₁ × FreeAbelianTopologicalGroup X₂ :=
    lift ⟨fun s ↦ Sum.elim (fun x₁ ↦ (of x₁, 0)) (fun x₂ ↦ (0, of x₂)) s,
      continuous_sum_dom.mpr
        ⟨continuous_of.prodMk continuous_const, continuous_const.prodMk continuous_of⟩⟩
  let bwd : FreeAbelianTopologicalGroup X₁ × FreeAbelianTopologicalGroup X₂ →ₜ+
      FreeAbelianTopologicalGroup (X₁ ⊕ X₂) :=
    { toFun := fun p ↦ map ⟨Sum.inl, continuous_inl⟩ p.1 + map ⟨Sum.inr, continuous_inr⟩ p.2
      map_zero' := by simp
      map_add' := fun p q ↦ by simp [add_add_add_comm]
      continuous_toFun := ((map ⟨Sum.inl, continuous_inl⟩).continuous.comp continuous_fst).add
        ((map ⟨Sum.inr, continuous_inr⟩).continuous.comp continuous_snd) }
  { toAddEquiv :=
      { toFun := fwd
        invFun := bwd
        left_inv := fun w ↦ by
          have hh : bwd.comp fwd = ContinuousAddMonoidHom.id _ :=
            hom_ext fun s ↦ by
              cases s with
              | inl x₁ =>
                change map ⟨Sum.inl, continuous_inl⟩ (of x₁) +
                  map ⟨Sum.inr, continuous_inr⟩ 0 = of (Sum.inl x₁)
                simp
              | inr x₂ =>
                change map ⟨Sum.inl, continuous_inl⟩ 0 +
                  map ⟨Sum.inr, continuous_inr⟩ (of x₂) = of (Sum.inr x₂)
                simp
          exact DFunLike.congr_fun hh w
        right_inv := fun ⟨u₁, u₂⟩ ↦ by
          have h1 : (fwd.comp (map ⟨Sum.inl, continuous_inl⟩)) u₁ = (u₁, 0) := by
            let inlHom : FreeAbelianTopologicalGroup X₁ →ₜ+
                FreeAbelianTopologicalGroup X₁ × FreeAbelianTopologicalGroup X₂ :=
              { toFun := fun a ↦ (a, 0)
                map_zero' := rfl
                map_add' := fun _ _ ↦ by simp
                continuous_toFun := continuous_id.prodMk continuous_const }
            have hh : fwd.comp (map ⟨Sum.inl, continuous_inl⟩) = inlHom :=
              hom_ext fun x₁ ↦ by
                change fwd (map ⟨Sum.inl, continuous_inl⟩ (of x₁)) = (of x₁, 0)
                simp [fwd]
            exact DFunLike.congr_fun hh u₁
          have h2 : (fwd.comp (map ⟨Sum.inr, continuous_inr⟩)) u₂ = (0, u₂) := by
            let inrHom : FreeAbelianTopologicalGroup X₂ →ₜ+
                FreeAbelianTopologicalGroup X₁ × FreeAbelianTopologicalGroup X₂ :=
              { toFun := fun b ↦ (0, b)
                map_zero' := rfl
                map_add' := fun _ _ ↦ by simp
                continuous_toFun := continuous_const.prodMk continuous_id }
            have hh : fwd.comp (map ⟨Sum.inr, continuous_inr⟩) = inrHom :=
              hom_ext fun x₂ ↦ by
                change fwd (map ⟨Sum.inr, continuous_inr⟩ (of x₂)) = (0, of x₂)
                simp [fwd]
            exact DFunLike.congr_fun hh u₂
          change fwd (map ⟨Sum.inl, continuous_inl⟩ u₁ + map ⟨Sum.inr, continuous_inr⟩ u₂) =
            (u₁, u₂)
          rw [map_add]
          change (fwd.comp (map ⟨Sum.inl, continuous_inl⟩)) u₁ +
            (fwd.comp (map ⟨Sum.inr, continuous_inr⟩)) u₂ = (u₁, u₂)
          rw [h1, h2]
          simp
        map_add' := map_add fwd }
    continuous_toFun := fwd.continuous
    continuous_invFun := bwd.continuous }

/-- If `X` decomposes into two disjoint clopen subsets `D` and `Y` covering `X`, then
`FreeAbelianTopologicalGroup X` is topologically isomorphic to
`FreeAbelianTopologicalGroup D × FreeAbelianTopologicalGroup Y`. -/
@[expose] def clopenEquivProd {X : Type u} [TopologicalSpace X] {D Y : Set X}
    (hdisj : Disjoint D Y) (huniv : D ∪ Y = Set.univ) (hD : IsClopen D) (hY : IsClopen Y) :
    FreeAbelianTopologicalGroup X ≃ₜ+
      FreeAbelianTopologicalGroup D × FreeAbelianTopologicalGroup Y := by
  classical
  have hmem : ∀ x : X, x ∈ D ∨ x ∈ Y := fun x ↦ by
    have hx : x ∈ D ∪ Y := by rw [huniv]; trivial
    exact hx
  let e : (D ⊕ Y) ≃ₜ X :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun x ↦ if hxD : x ∈ D then Sum.inl ⟨x, hxD⟩
        else Sum.inr ⟨x, (hmem x).resolve_left hxD⟩
      left_inv := fun s ↦ by
        rcases s with ⟨x, hxD⟩ | ⟨y, hyY⟩
        · simp [hxD]
        · have hyD : y ∉ D := disjoint_right.mp hdisj hyY
          simp [hyD]
      right_inv := fun x ↦ by
        by_cases hxD : x ∈ D <;> simp [hxD]
      continuous_toFun := continuous_sum_dom.mpr ⟨continuous_subtypeVal, continuous_subtypeVal⟩
      continuous_invFun := by
        rw [continuous_iff_continuousAt]
        intro x
        by_cases hxD : x ∈ D
        · rw [ContinuousAt, tendsto_def]
          intro U hU
          obtain ⟨O, hOU, hOo, hxO⟩ := mem_nhds_iff.mp hU
          rw [isOpen_sum_iff] at hOo
          obtain ⟨V₁, hV₁o, hV₁⟩ := isOpen_induced_iff.mp hOo.1
          refine Filter.mem_of_superset ((hV₁o.inter hD.isOpen).mem_nhds ⟨?_, hxD⟩) ?_
          · have hmem_inl : (⟨x, hxD⟩ : D) ∈ Sum.inl ⁻¹' O := by simpa [hxD] using hxO
            rw [← hV₁] at hmem_inl
            exact hmem_inl
          · rintro z ⟨hzV₁, hzD⟩
            change (if hz : z ∈ D then Sum.inl ⟨z, hz⟩ else Sum.inr _) ∈ U
            apply hOU
            simp only [hzD, ↓reduceDIte]
            have hz_in : (⟨z, hzD⟩ : D) ∈ Subtype.val ⁻¹' V₁ := hzV₁
            rw [hV₁] at hz_in
            exact hz_in
        · have hxY : x ∈ Y := (hmem x).resolve_left hxD
          rw [ContinuousAt, tendsto_def]
          intro U hU
          obtain ⟨O, hOU, hOo, hxO⟩ := mem_nhds_iff.mp hU
          rw [isOpen_sum_iff] at hOo
          obtain ⟨V₂, hV₂o, hV₂⟩ := isOpen_induced_iff.mp hOo.2
          refine Filter.mem_of_superset ((hV₂o.inter hY.isOpen).mem_nhds ⟨?_, hxY⟩) ?_
          · have hmem_inr : (⟨x, hxY⟩ : Y) ∈ Sum.inr ⁻¹' O := by simpa [hxD] using hxO
            rw [← hV₂] at hmem_inr
            exact hmem_inr
          · rintro z ⟨hzV₂, hzY⟩
            have hzD : z ∉ D := disjoint_right.mp hdisj hzY
            change (if hz : z ∈ D then Sum.inl ⟨z, hz⟩ else Sum.inr _) ∈ U
            apply hOU
            simp only [hzD, ↓reduceDIte]
            have hz_in : (⟨z, hzY⟩ : Y) ∈ Subtype.val ⁻¹' V₂ := hzV₂
            rw [hV₂] at hz_in
            exact hz_in }
  exact (congr e.symm).trans (sumEquiv D Y)

end RetractAndSum

end FreeAbelianTopologicalGroup
