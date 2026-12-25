/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import PaperLib.Analysis.Holder.PlanarBiLipschitz.KovalevLine.SideExtension
public import PaperLib.Analysis.Holder.PlanarBiLipschitz.KovalevLine.GlobalGlue
public import PaperLib.Analysis.PlanarBiLipschitz.LineSeparation
public import TauCeti.Topology.JordanCurve.OnePoint

/-!
# Kovalev's line-extension theorem

Combine the two quantitative half-plane extensions. The resulting global homeomorphism
extends the prescribed parametrized line and has symmetric bi-Lipschitz constant 2000 L.

This is a supporting module for L. V. Kovalev, *Sharp distortion growth for bilipschitz
extension of planar maps*, Conform. Geom. Dyn. **16** (2012), 124–131, Theorem 1.2
(doi:10.1090/s1088-4173-2012-00243-3).
-/

public section

open Set Filter Topology Metric Complex
open scoped NNReal OnePoint
open TauCeti

namespace PaperLib.EuclideanSpace.KovalevLine

/-- A bijective extension of the parametrized line with symmetric bi-Lipschitz constant 2000 L. -/
theorem exists_kovalev_line_extension_core {L : ℝ}
    (hL : 1 ≤ L) {ξ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hξ : SymmBiLipschitzWith L ξ) :
    ∃ Δ, Function.Bijective Δ ∧ SymmBiLipschitzWith (2000 * L) Δ ∧
      ∀ t, Δ !₂[t, 0] = ξ t := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let ec : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ := e.toHomeomorph
  let ξc := e ∘ ξ
  have hξc : Metric.SymmBiLipschitzWith L ξc := by
    refine Metric.symmBiLipschitzWith_iff.mpr ⟨hξ.pos, ?_⟩
    intro s t
    simpa [ξc, e.isometry.dist_eq] using (Metric.symmBiLipschitzWith_iff.mp hξ).2 s t
  obtain ⟨_, _, W₁, W₂, _, _, hW₁o, hW₂o, hW₁c, hW₂c, _, _, _, _, hWdis, hWcover, hW₁fr, hW₂fr⟩ :=
    _root_.EuclideanSpace.exists_compl_components_of_symmBiLipschitzWith hξ
  let U := ec '' W₁
  let V := ec '' W₂
  have hUo : IsOpen U := ec.isOpenMap _ hW₁o
  have hVo : IsOpen V := ec.isOpenMap _ hW₂o
  have hUc : IsConnected U := hW₁c.image _ ec.continuous.continuousOn
  have hVc : IsConnected V := hW₂c.image _ ec.continuous.continuousOn
  have hrange : range ξc = ec '' range ξ := by rw [← range_comp]; rfl
  have hUfr : frontier U = range ξc := by rw [hrange, ← ec.image_frontier, hW₁fr]
  have hVfr : frontier V = range ξc := by rw [hrange, ← ec.image_frontier, hW₂fr]
  have hUV : Disjoint U V := by
    rw [Set.disjoint_left]
    rintro w ⟨a, ha, rfl⟩ ⟨b, hb, heq⟩
    have hab : b = a := ec.injective heq
    subst b
    exact Set.disjoint_left.mp hWdis ha hb
  have hcover : U ∪ V = (range ξc)ᶜ := by
    rw [← image_union, hWcover, hrange, ec.image_compl]
  have hξe : IsClosedEmbedding ξc :=
    hξc.antilipschitzWith.isClosedEmbedding hξc.lipschitzWith.uniformContinuous
  have hJ : IsJordanCurve (insert ∞ (((↑) : ℂ → OnePoint ℂ) '' range ξc)) :=
    TauCeti.isJordanCurve_insert_infty_range_of_isProperMap hξe.isProperMap hξc.injective
  obtain ⟨S⟩ := exists_kovalev_side hL hξc hUo hUc hUfr (by rwa [hUfr])
  obtain ⟨T⟩ := exists_kovalev_side hL hξc hVo hVc hVfr (by rwa [hVfr])
  obtain ⟨F, hFb, hFL, hFξ⟩ := glue_kovalev_sides hL hξc hUo hVo hUV hcover hUfr hVfr S T
  let Δ := e.symm ∘ F ∘ e
  refine ⟨Δ, e.symm.bijective.comp (hFb.comp e.bijective), ?_, ?_⟩
  · refine Metric.symmBiLipschitzWith_iff.mpr ⟨hFL.pos, ?_⟩
    intro x y
    simpa [Δ, e.isometry.dist_eq, e.symm.isometry.dist_eq] using
      (Metric.symmBiLipschitzWith_iff.mp hFL).2 (e x) (e y)
  · intro t
    have ht : e !₂[t, 0] = (t : ℂ) := by simp [e, Complex.orthonormalBasisOneI_repr_symm_apply]
    change e.symm (F (e !₂[t, 0])) = ξ t
    rw [ht, hFξ]
    exact e.symm_apply_apply (ξ t)

end PaperLib.EuclideanSpace.KovalevLine
