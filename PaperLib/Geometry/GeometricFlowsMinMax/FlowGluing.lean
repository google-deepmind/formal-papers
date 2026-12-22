/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.GeometricFlowsMinMax.CoordinateLimits
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet

import Mathlib.Analysis.Calculus.FDeriv.Extend
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Calculus.FDeriv.Hyperplane
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.SpatialJets

/-!
# Hyperplane `C^∞` Gluing and Coordinate Ricci-Flow Spatial-Jet Bootstrap

Provides the Euclidean analytic engine for gluing two smooth Ricci flows across a time slice
`t = b` (Morgan–Tian, Proposition 3.12):

1. `hasDerivAt_of_continuousOn_off_point`: 1D derivative extension across a single point `t = b`
   within an open domain `J ⊆ ℝ`.
2. `continuousOn_iteratedFDeriv_slice_Ico` and `continuousOn_glue_of_tendstoUniformlyOn`:
   continuity of spatial jets across `t = b` from compact-uniform convergence as `t → b⁻` and
   one-sided smoothness on `[b, c)`.
3. `coordGram`, `coordRicciJet`, `nondegJetSet`, `contDiffOn_coordRicciJet`: smoothness (`C^∞`) of
   the coordinate Ricci-flow RHS `-2 Ric` on the open set of invertible 2-jets of bilinear forms.
4. `contDiffOn_glued_chartMetric_bootstrap`: inductive spatial-jet bootstrap using
   `TauCeti.Analysis.Calculus.IteratedFDeriv.SpatialJets` and
   `TauCeti.Analysis.Calculus.FDeriv.Hyperplane` proving joint `C^∞` smoothness across
   `Ioo a c ×ˢ U` from continuous spatial jets and the coordinate Ricci-flow PDE off `{t = b}`.
-/

open Filter Metric Module Set
open scoped ContDiff Topology

public noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Hyperplane MVT Gluing and Slice-Derivative Continuity -/

section HyperplaneGluing

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Postcomposition of `q`-multilinear maps by a fixed continuous linear map `L : F →L[ℝ] G` as a
continuous linear map. -/
def postCompMultilinearL (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D]
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (q : ℕ) (L : F →L[ℝ] G) :
    (D [×q]→L[ℝ] F) →L[ℝ] (D [×q]→L[ℝ] G) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ L.compContinuousMultilinearMap f
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
    ‖L‖ (fun f ↦ L.norm_compContinuousMultilinearMap_le f)

@[simp]
theorem postCompMultilinearL_apply (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D]
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (q : ℕ) (L : F →L[ℝ] G) (f : D [×q]→L[ℝ] F) :
    postCompMultilinearL D q L f = L.compContinuousMultilinearMap f :=
  LinearMap.mkContinuous_apply _ _ _ _

/-- 1D derivative extension across a single point: if `f, f'` are continuous on open `J ⊆ ℝ`
and `HasDerivAt f (f' t) t` holds on `J \ {b}`, then `HasDerivAt f (f' b) b`. -/
theorem hasDerivAt_of_continuousOn_off_point
    {J : Set ℝ} (hJ : IsOpen J) {b : ℝ} (hb : b ∈ J)
    {f f' : ℝ → W} (hf : ContinuousOn f J) (hf' : ContinuousOn f' J)
    (hdiff : ∀ t ∈ J, t ≠ b → HasDerivAt f (f' t) t) :
    HasDerivAt f (f' b) b := by
  have hJ_mem : J ∈ 𝓝 b := hJ.mem_nhds hb
  have hA : HasDerivWithinAt f (f' b) (Ici b) b := by
    refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := J ∩ Ioi b)
      (fun t ht ↦ (hdiff t ht.1 ht.2.ne').differentiableAt.differentiableWithinAt)
      (hf.continuousAt hJ_mem).continuousWithinAt
      (Filter.inter_mem (nhdsWithin_le_nhds hJ_mem) self_mem_nhdsWithin) ?_
    refine ((hf'.continuousAt hJ_mem).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds hJ_mem, self_mem_nhdsWithin] with t ht htb
    exact (hdiff t ht htb.ne').deriv.symm
  have hB : HasDerivWithinAt f (f' b) (Iic b) b := by
    refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := J ∩ Iio b)
      (fun t ht ↦ (hdiff t ht.1 ht.2.ne).differentiableAt.differentiableWithinAt)
      (hf.continuousAt hJ_mem).continuousWithinAt
      (Filter.inter_mem (nhdsWithin_le_nhds hJ_mem) self_mem_nhdsWithin) ?_
    refine ((hf'.continuousAt hJ_mem).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds hJ_mem, self_mem_nhdsWithin] with t ht htb
    exact (hdiff t ht htb.ne).deriv.symm
  simpa using hB.union hA

/-- For `ContDiffOn ℝ ∞ F (Ico b c ×ˢ U)` (`U` open), every spatial iterated derivative
`(t, z) ↦ iteratedFDeriv ℝ q (fun w ↦ F (t, w)) z` is continuous on `Ico b c ×ˢ U`. -/
theorem continuousOn_iteratedFDeriv_slice_Ico
    {b c : ℝ} {U : Set E} (hU : IsOpen U)
    {F : ℝ × E → W} (hF : ContDiffOn ℝ ∞ F (Ico b c ×ˢ U)) (q : ℕ) :
    ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ q (fun w ↦ F (p.1, w)) p.2) (Ico b c ×ˢ U) := by
  have huniq : UniqueDiffOn ℝ (Ico b c ×ˢ U) := (uniqueDiffOn_Ico b c).prod hU.uniqueDiffOn
  exact (hF.continuousOn_iteratedFDerivWithin_prod_right huniq q (by simp)).congr fun p hp ↦
    (iteratedFDerivWithin_of_isOpen q hU hp.2).symm

omit [NormedSpace ℝ E] [NormedSpace ℝ W] in
/-- Gluing continuity across `t = b`: if `F₁` is continuous on `Ioo a b ×ˢ U`, `F₂` is continuous
on `Ico b c ×ˢ U`, and `F₁(t, ·) → F₂(b, ·)` uniformly on compact balls inside `U` as `t → b⁻`,
then the piecewise function `if t < b then F₁ else F₂` is continuous on `Ioo a c ×ˢ U`. -/
theorem continuousOn_glue_of_tendstoUniformlyOn
    {a b c : ℝ} (hab : a < b) (hbc : b < c) {U : Set E} (hU : IsOpen U)
    {F₁ F₂ : ℝ × E → W}
    (hF₁ : ContinuousOn F₁ (Ioo a b ×ˢ U))
    (hF₂ : ContinuousOn F₂ (Ico b c ×ˢ U))
    (hlim : ∀ z ∈ U, ∃ r > 0, Metric.closedBall z r ⊆ U ∧
      TendstoUniformlyOn (fun t w ↦ F₁ (t, w)) (fun w ↦ F₂ (b, w)) (𝓝[<] b)
        (Metric.closedBall z r)) :
    ContinuousOn (fun p : ℝ × E ↦ if p.1 < b then F₁ p else F₂ p) (Ioo a c ×ˢ U) := by
  intro ⟨t₀, z₀⟩ ⟨ht₀, hz₀⟩
  rcases lt_trichotomy t₀ b with hlt | heq | hgt
  · have hmem : Ioo a b ×ˢ U ∈ 𝓝 (t₀, z₀) := (isOpen_Ioo.prod hU).mem_nhds ⟨⟨ht₀.1, hlt⟩, hz₀⟩
    have hev : (fun p : ℝ × E ↦ if p.1 < b then F₁ p else F₂ p) =ᶠ[𝓝 (t₀, z₀)] F₁ := by
      filter_upwards [hmem] with p hp; simp [hp.1.2]
    exact ((hF₁.continuousAt hmem).congr hev.symm).continuousWithinAt
  · subst heq
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨r₁, hr₁, _, hunif⟩ := hlim z₀ hz₀
    have hF₂_at := Metric.continuousWithinAt_iff.mp (hF₂ (t₀, z₀) ⟨left_mem_Ico.mpr hbc, hz₀⟩)
      (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hF₂_bd⟩ := hF₂_at
    have hlim_ev := (Metric.tendstoUniformlyOn_iff.mp hunif) (ε / 2) (half_pos hε)
    obtain ⟨δ₁, hδ₁, hF₁_bd⟩ := Metric.mem_nhdsWithin_iff.mp hlim_ev
    let δ : ℝ := min (min δ₁ δ₂) (min r₁ (min (t₀ - a) (c - t₀)))
    have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hr₁ (lt_min (sub_pos.mpr hab)
      (sub_pos.mpr hbc)))
    refine ⟨δ, hδ, fun ⟨t, z⟩ ⟨ht, hz⟩ hdist ↦ ?_⟩
    have hdt : dist t t₀ < δ := lt_of_le_of_lt (le_max_left (dist t t₀) (dist z z₀)) hdist
    have hdz : dist z z₀ < δ := lt_of_le_of_lt (le_max_right (dist t t₀) (dist z z₀)) hdist
    have hval_b : (if t₀ < t₀ then F₁ (t₀, z₀) else F₂ (t₀, z₀)) = F₂ (t₀, z₀) := by simp
    rw [hval_b]
    by_cases hlt : t < t₀
    · simp only [hlt, ↓reduceIte]
      have hzK : z ∈ Metric.closedBall z₀ r₁ :=
        le_of_lt (lt_of_lt_of_le hdz (le_trans (min_le_right _ _) (min_le_left _ _)))
      have ht_ball : t ∈ Metric.ball t₀ δ₁ ∩ Iio t₀ :=
        ⟨lt_of_lt_of_le hdt (le_trans (min_le_left _ _) (min_le_left _ _)), hlt⟩
      have h1 : dist (F₂ (t₀, z)) (F₁ (t, z)) < ε / 2 := hF₁_bd ht_ball z hzK
      have h2 : dist (F₂ (t₀, z)) (F₂ (t₀, z₀)) < ε / 2 :=
        hF₂_bd ⟨left_mem_Ico.mpr hbc, hz⟩ (by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
          exact lt_of_lt_of_le hdz (le_trans (min_le_left _ _) (min_le_right _ _)))
      calc dist (F₁ (t, z)) (F₂ (t₀, z₀))
          ≤ dist (F₁ (t, z)) (F₂ (t₀, z)) + dist (F₂ (t₀, z)) (F₂ (t₀, z₀)) := dist_triangle _ _ _
        _ = dist (F₂ (t₀, z)) (F₁ (t, z)) + dist (F₂ (t₀, z)) (F₂ (t₀, z₀)) := by rw [dist_comm]
        _ < ε / 2 + ε / 2 := add_lt_add h1 h2
        _ = ε := add_halves ε
    · simp only [hlt, ↓reduceIte]
      have ht_ge : t₀ ≤ t := not_lt.mp hlt
      exact lt_trans (hF₂_bd ⟨⟨ht_ge, ht.2⟩, hz⟩
        (lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_right _ _))))
        (half_lt_self hε)
  · have hmem : Ioo b c ×ˢ U ∈ 𝓝 (t₀, z₀) := (isOpen_Ioo.prod hU).mem_nhds ⟨⟨hgt, ht₀.2⟩, hz₀⟩
    have hev : (fun p : ℝ × E ↦ if p.1 < b then F₁ p else F₂ p) =ᶠ[𝓝 (t₀, z₀)] F₂ := by
      filter_upwards [hmem] with p hp; simp [not_lt.mpr hp.1.1.le]
    have hF₂_open : ContinuousOn F₂ (Ioo b c ×ˢ U) :=
      hF₂.mono (prod_mono Ioo_subset_Ico_self subset_rfl)
    exact ((hF₂_open.continuousAt hmem).congr hev.symm).continuousWithinAt

end HyperplaneGluing

/-! ### 2. Coordinate Ricci Jet Operator and Spatial-Jet Gluing Bootstrap -/

section CoordRicciBootstrap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Gram matrix of a continuous bilinear form `B : E →L[ℝ] E →L[ℝ] ℝ` in a finite basis `b`. -/
def coordGram {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ B (b i) (b j)

omit [FiniteDimensional ℝ E] in
@[simp]
theorem coordGram_apply {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (i j : Fin n) : coordGram b B i j = B (b i) (b j) :=
  Matrix.of_apply _ i j

/-- Universal coordinate Ricci-flow RHS `-2 Ric` as a map on 2-jets of bilinear forms in a basis
`b : Module.Basis (Fin n) ℝ E`. Every input and output lives in the same universe as `E`, enabling
direct application of `TauCeti.contDiffOn_spatial_jets_comp`. -/
def coordRicciJet {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
      (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  ∑ j : Fin n, ∑ k : Fin n,
    (-2 * ∑ i : Fin n, riemannOfJet (coordGram b J.1)
      (fun q u v ↦ J.2.1 (b q) (b u) (b v))
      (fun r q u v ↦ J.2.2 (b r) (b q) (b u) (b v)) i j k i) •
    ((b.coord j).toContinuousLinearMap.smulRight (b.coord k).toContinuousLinearMap)

@[simp]
theorem coordRicciJet_apply_basis {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
      (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))) (j₀ k₀ : Fin n) :
    coordRicciJet b J (b j₀) (b k₀) =
      -2 * ∑ i : Fin n, riemannOfJet (coordGram b J.1)
        (fun q u v ↦ J.2.1 (b q) (b u) (b v))
        (fun r q u v ↦ J.2.2 (b r) (b q) (b u) (b v)) i j₀ k₀ i := by
  simp only [coordRicciJet, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap',
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j₀, Finset.sum_eq_single k₀]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ k₀) h
  · intro j _ hj
    exact Finset.sum_eq_zero fun k _ ↦ by simp [hj]
  · intro h; exact absurd (Finset.mem_univ j₀) h

/-- The open set of nondegenerate 2-jets of bilinear forms in a basis `b`. -/
def nondegJetSet {n : ℕ} (b : Module.Basis (Fin n) ℝ E) :
    Set ((E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
      (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))) :=
  {J | (coordGram b J.1).det ≠ 0}

omit [FiniteDimensional ℝ E] in
@[simp]
theorem mem_nondegJetSet {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
      (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))) :
    J ∈ nondegJetSet b ↔ (coordGram b J.1).det ≠ 0 := Iff.rfl

omit [FiniteDimensional ℝ E] in
theorem isOpen_nondegJetSet {n : ℕ} (b : Module.Basis (Fin n) ℝ E) :
    IsOpen (nondegJetSet b) := by
  have hdet : Continuous (fun J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
      (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ↦ (coordGram b J.1).det) := by
    refine (ContDiff.matrix_det (𝕜 := ℝ) (n := ∞)
      (M := fun J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
        (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ↦ coordGram b J.1) fun i j ↦ ?_).continuous
    have heq : (fun J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
        (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ↦ coordGram b J.1 i j) =
        fun J ↦ (ContinuousLinearMap.apply ℝ ℝ (b j))
          ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (b i)) J.1) :=
      funext fun J ↦ coordGram_apply b J.1 i j
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ (b j)).contDiff.comp
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (b i)).contDiff.comp contDiff_fst)
  exact isOpen_ne.preimage hdet

/-- Smoothness (`C^∞`) of the coordinate Ricci-flow operator `coordRicciJet b` on the open set
of invertible 2-jets `nondegJetSet b`. -/
theorem contDiffOn_coordRicciJet {n : ℕ} (b : Module.Basis (Fin n) ℝ E) :
    ContDiffOn ℝ ∞ (coordRicciJet b) (nondegJetSet b) := by
  have hg_cd (i j : Fin n) :
      ContDiff ℝ ∞ (fun J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
        (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ↦ coordGram b J.1 i j) := by
    have heq : (fun J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
        (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ↦ coordGram b J.1 i j) =
        fun J ↦ (ContinuousLinearMap.apply ℝ ℝ (b j))
          ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (b i)) J.1) :=
      funext fun J ↦ coordGram_apply b J.1 i j
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ (b j)).contDiff.comp
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (b i)).contDiff.comp contDiff_fst)
  have hdg_cd (q u v : Fin n) :
      ContDiff ℝ ∞ (fun J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
        (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ↦ J.2.1 (b q) (b u) (b v)) :=
    (ContinuousLinearMap.apply ℝ ℝ (b v)).contDiff.comp
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (b u)).contDiff.comp
        ((ContinuousLinearMap.apply ℝ (E →L[ℝ] E →L[ℝ] ℝ) (b q)).contDiff.comp
          (contDiff_fst.comp contDiff_snd)))
  have hddg_cd (r q u v : Fin n) :
      ContDiff ℝ ∞ (fun J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
        (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ↦ J.2.2 (b r) (b q) (b u) (b v)) := by
    have h0 : ContDiff ℝ ∞ (fun J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
        (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ↦ J.2.2) := contDiff_snd.comp contDiff_snd
    have h1 : ContDiff ℝ ∞ (fun J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
        (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ↦ J.2.2 (b r)) := h0.clm_apply contDiff_const
    have h2 : ContDiff ℝ ∞ (fun J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
        (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ↦ J.2.2 (b r) (b q)) := h1.clm_apply contDiff_const
    have h3 : ContDiff ℝ ∞ (fun J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
        (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ↦ J.2.2 (b r) (b q) (b u)) :=
      h2.clm_apply contDiff_const
    exact h3.clm_apply contDiff_const
  have hdet_cd : ContDiff ℝ ∞ (fun J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
      (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ↦ (coordGram b J.1).det) :=
    ContDiff.matrix_det (𝕜 := ℝ) (n := ∞) hg_cd
  have hinv_cd (k l : Fin n) :
      ContDiffOn ℝ ∞ (fun J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
        (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ↦ (coordGram b J.1)⁻¹ k l) (nondegJetSet b) := by
    have hadj : ContDiff ℝ ∞ (fun J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
        (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ↦ (coordGram b J.1).adjugate k l) := by
      have hupd : ∀ i j : Fin n,
          ContDiff ℝ ∞ (fun J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
            (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ↦
            ((coordGram b J.1).updateRow l (Pi.single k 1)) i j) := by
        intro i j
        by_cases hil : i = l
        · subst hil; simp only [Matrix.updateRow_self]; exact contDiff_const
        · simp only [Matrix.updateRow_ne hil]; exact hg_cd i j
      have heq : (fun J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
          (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ↦ (coordGram b J.1).adjugate k l) =
          fun J ↦ ((coordGram b J.1).updateRow l (Pi.single k 1)).det :=
        funext fun J ↦ Matrix.adjugate_apply _ k l
      rw [heq]
      exact ContDiff.matrix_det (𝕜 := ℝ) (n := ∞) hupd
    have hmul := (hdet_cd.contDiffOn.inv (fun J (hJ : J ∈ nondegJetSet b) ↦ hJ)).mul
      hadj.contDiffOn
    refine hmul.congr fun J _ ↦ ?_
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, Pi.inv_apply]
  have hchr_cd (i j k : Fin n) :
      ContDiffOn ℝ ∞ (fun J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
        (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ↦ christoffelOfJet (coordGram b J.1)
        (fun q u v ↦ J.2.1 (b q) (b u) (b v)) i j k) (nondegJetSet b) := by
    simp only [christoffelOfJet_def]
    refine contDiffOn_const.mul (ContDiffOn.sum fun l _ ↦ (hinv_cd k l).mul ?_)
    exact (((hdg_cd i j l).add (hdg_cd j i l)).sub (hdg_cd l i j)).contDiffOn
  have hdchr_cd (m i j k : Fin n) :
      ContDiffOn ℝ ∞ (fun J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
        (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ↦ christoffelDerivOfJet (coordGram b J.1)
        (fun q u v ↦ J.2.1 (b q) (b u) (b v))
        (fun r q u v ↦ J.2.2 (b r) (b q) (b u) (b v)) m i j k) (nondegJetSet b) := by
    simp only [christoffelDerivOfJet_def]
    refine ContDiffOn.sum fun l _ ↦ (hinv_cd k l).mul ?_
    refine (contDiffOn_const.mul (((hddg_cd m i j l).add (hddg_cd m j i l)).sub
      (hddg_cd m l i j)).contDiffOn).sub ?_
    exact ContDiffOn.sum fun q _ ↦ (hdg_cd m q l).contDiffOn.mul (hchr_cd i j q)
  have hriem_cd (i j k l : Fin n) :
      ContDiffOn ℝ ∞ (fun J : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ×
        (E →L[ℝ] E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ↦ riemannOfJet (coordGram b J.1)
        (fun q u v ↦ J.2.1 (b q) (b u) (b v))
        (fun r q u v ↦ J.2.2 (b r) (b q) (b u) (b v)) i j k l) (nondegJetSet b) := by
    simp only [riemannOfJet_def]
    exact ((hdchr_cd i j k l).sub (hdchr_cd j i k l)).add
      (ContDiffOn.sum fun m _ ↦ ((hchr_cd j k m).mul (hchr_cd i m l)).sub
        ((hchr_cd i k m).mul (hchr_cd j m l)))
  refine ContDiffOn.sum fun j _ ↦ ContDiffOn.sum fun k _ ↦ ?_
  exact (contDiffOn_const.mul (ContDiffOn.sum fun i _ ↦ hriem_cd i j k i)).smul contDiffOn_const

private theorem bilin_basis_decomp {n : ℕ} (b_E : Module.Basis (Fin n) ℝ E)
    (B : E →L[ℝ] E →L[ℝ] ℝ) :
    B = ∑ i : Fin n, ∑ j : Fin n, B (b_E i) (b_E j) •
      ((b_E.coord i).toContinuousLinearMap.smulRight (b_E.coord j).toContinuousLinearMap) := by
  let e_ij (i j : Fin n) : E →L[ℝ] E →L[ℝ] ℝ :=
    (b_E.coord i).toContinuousLinearMap.smulRight (b_E.coord j).toContinuousLinearMap
  apply ContinuousLinearMap.ext; intro u
  apply ContinuousLinearMap.ext; intro v
  have hev (i₀ j₀ : Fin n) :
      (∑ i : Fin n, ∑ j : Fin n, B (b_E i) (b_E j) • e_ij i j) (b_E i₀) (b_E j₀) =
      B (b_E i₀) (b_E j₀) := by
    simp only [e_ij, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap',
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i₀, Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ j₀) h
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  let S : E →L[ℝ] E →L[ℝ] ℝ := ∑ i : Fin n, ∑ j : Fin n, B (b_E i) (b_E j) • e_ij i j
  change B u v = S u v
  rw [← b_E.sum_repr u, ← b_E.sum_repr v]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
  rw [hev i₀ j₀]

private theorem iteratedFDeriv_bilin_sum_basis {n : ℕ} (b_E : Module.Basis (Fin n) ℝ E)
    {U : Set E} (hU : IsOpen U) {f : E → E →L[ℝ] E →L[ℝ] ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (q : ℕ) {z : E} (hz : z ∈ U) :
    iteratedFDeriv ℝ q f z = ∑ i : Fin n, ∑ j : Fin n,
      ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin q ↦ E) ℝ
        (E →L[ℝ] E →L[ℝ] ℝ)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight
          ((b_E.coord i).toContinuousLinearMap.smulRight (b_E.coord j).toContinuousLinearMap))
        (iteratedFDeriv ℝ q (fun w ↦ f w (b_E i) (b_E j)) z) := by
  let e_ij (i j : Fin n) : E →L[ℝ] E →L[ℝ] ℝ :=
    (b_E.coord i).toContinuousLinearMap.smulRight (b_E.coord j).toContinuousLinearMap
  have hf_fun : f = fun w ↦ ∑ i : Fin n, ∑ j : Fin n,
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (e_ij i j)) (f w (b_E i) (b_E j)) :=
    funext fun w ↦ by simpa only [ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply] using bilin_basis_decomp b_E (f w)
  have hcomp_cd (i j : Fin n) : ContDiffAt ℝ q (fun w ↦ f w (b_E i) (b_E j)) z := by
    let ev : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ (b_E j)).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (b_E i))
    exact ((ev.contDiff.comp_contDiffOn hf).contDiffAt (hU.mem_nhds hz)).of_le (by simp)
  have hterm_cd (i j : Fin n) :
      ContDiffAt ℝ q (fun w ↦ ((ContinuousLinearMap.id ℝ ℝ).smulRight (e_ij i j))
        (f w (b_E i) (b_E j))) z :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (e_ij i j)).contDiff.contDiffAt.comp z (hcomp_cd i j)
  conv_lhs => rw [hf_fun]
  rw [← iteratedFDerivWithin_univ,
    iteratedFDerivWithin_fun_sum_apply uniqueDiffOn_univ (mem_univ z)
      (fun i _ ↦ (ContDiffAt.sum fun j _ ↦ hterm_cd i j).contDiffWithinAt)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedFDerivWithin_fun_sum_apply uniqueDiffOn_univ (mem_univ z)
    (fun j _ ↦ (hterm_cd i j).contDiffWithinAt)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedFDerivWithin_univ, ContinuousLinearMap.compContinuousMultilinearMapL_apply]
  exact ContinuousLinearMap.iteratedFDeriv_comp_left _ (hcomp_cd i j) le_rfl

private theorem hasDerivAt_iteratedFDeriv_bilin_off {n : ℕ} (b_E : Module.Basis (Fin n) ℝ E)
    {a b c : ℝ} (hab : a < b) (hbc : b < c) {U : Set E} (hU : IsOpen U)
    {G : ℝ → E → (E →L[ℝ] E →L[ℝ] ℝ)}
    (hG_left : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ G p.1 p.2) (Ioo a b ×ˢ U))
    (hG_right : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ G p.1 p.2) (Ioo b c ×ˢ U))
    (hG_slice : ∀ t ∈ Ioo a c, ContDiffOn ℝ ∞ (G t) U)
    (hdet : ∀ t ∈ Ioo a c, ∀ z ∈ U, (coordGram b_E (G t z)).det ≠ 0)
    (hG_pde : ∀ t ∈ Ioo a c, t ≠ b → ∀ z ∈ U,
      HasDerivAt (fun s ↦ G s z)
        (coordRicciJet b_E (G t z, fderiv ℝ (G t) z, fderiv ℝ (fderiv ℝ (G t)) z)) t)
    (q : ℕ) {t : ℝ} (ht : t ∈ Ioo a c) (hne : t ≠ b) {z : E} (hz : z ∈ U) :
    HasDerivAt (fun s ↦ iteratedFDeriv ℝ q (G s) z)
      (iteratedFDeriv ℝ q
        (fun w ↦ coordRicciJet b_E (G t w, fderiv ℝ (G t) w, fderiv ℝ (fderiv ℝ (G t)) w)) z)
      t := by
  let R (s : ℝ) (w : E) : E →L[ℝ] E →L[ℝ] ℝ :=
    coordRicciJet b_E (G s w, fderiv ℝ (G s) w, fderiv ℝ (fderiv ℝ (G s)) w)
  let S : Set ℝ := if t < b then Ioo a b else Ioo b c
  have hS_open : IsOpen S := by dsimp only [S]; split_ifs <;> exact isOpen_Ioo
  have htS : t ∈ S := by
    dsimp only [S]
    by_cases hlt : t < b
    · simp only [hlt, ↓reduceIte]; exact ⟨ht.1, hlt⟩
    · simp only [hlt, ↓reduceIte]; exact ⟨lt_of_le_of_ne (not_lt.mp hlt) hne.symm, ht.2⟩
  have hS_sub : S ⊆ Ioo a c := by
    dsimp only [S]; split_ifs
    · exact fun s hs ↦ ⟨hs.1, lt_trans hs.2 hbc⟩
    · exact fun s hs ↦ ⟨lt_trans hab hs.1, hs.2⟩
  have hS_ne : ∀ s ∈ S, s ≠ b := by
    dsimp only [S]; split_ifs
    · exact fun s hs ↦ hs.2.ne
    · exact fun s hs ↦ hs.1.ne'
  have hG_S : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ G p.1 p.2) (S ×ˢ U) := by
    dsimp only [S]; split_ifs
    · exact hG_left
    · exact hG_right
  have hcomp_deriv (i j : Fin n) :
      HasDerivAt (fun s ↦ iteratedFDeriv ℝ q (fun w ↦ G s w (b_E i) (b_E j)) z)
        (iteratedFDeriv ℝ q (fun w ↦ R t w (b_E i) (b_E j)) z) t := by
    let ev : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (b_E j)).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (b_E i))
    exact hasDerivAt_iteratedFDeriv_prod_right hS_open hU (ev.contDiff.comp_contDiffOn hG_S)
      (H := fun p ↦ R p.1 p.2 (b_E i) (b_E j))
      (fun s hs w hw ↦ ev.hasFDerivAt.comp_hasDerivAt s (hG_pde s (hS_sub hs) (hS_ne s hs) w hw))
      q htS hz
  let L_ij (i j : Fin n) : (E [×q]→L[ℝ] ℝ) →L[ℝ] (E [×q]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) :=
    ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin q ↦ E) ℝ
      (E →L[ℝ] E →L[ℝ] ℝ)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight
        ((b_E.coord i).toContinuousLinearMap.smulRight (b_E.coord j).toContinuousLinearMap))
  have hsum_d : HasDerivAt
      (fun s ↦ ∑ i : Fin n, ∑ j : Fin n,
        L_ij i j (iteratedFDeriv ℝ q (fun w ↦ G s w (b_E i) (b_E j)) z))
      (∑ i : Fin n, ∑ j : Fin n,
        L_ij i j (iteratedFDeriv ℝ q (fun w ↦ R t w (b_E i) (b_E j)) z)) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (L_ij i j).hasFDerivAt.comp_hasDerivAt t (hcomp_deriv i j)
  have hR_sl : ContDiffOn ℝ ∞ (R t) U := by
    have hd1 : ContDiffOn ℝ ∞ (fderiv ℝ (G t)) U := (hG_slice t ht).fderiv_of_isOpen hU (by simp)
    have hd2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ (G t))) U := hd1.fderiv_of_isOpen hU (by simp)
    exact (contDiffOn_coordRicciJet b_E).comp ((hG_slice t ht).prodMk (hd1.prodMk hd2))
      (fun w hw ↦ hdet t ht w hw)
  rw [iteratedFDeriv_bilin_sum_basis b_E hU hR_sl q hz]
  refine hsum_d.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact iteratedFDeriv_bilin_sum_basis b_E hU (hG_slice s hs) q hz

omit [FiniteDimensional ℝ E] in
private theorem differentiableAt_spatial_jet_off {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a b c : ℝ} {U : Set E} (hU : IsOpen U) {G : ℝ → E → W}
    (hG_left : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ G p.1 p.2) (Ioo a b ×ˢ U))
    (hG_right : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ G p.1 p.2) (Ioo b c ×ˢ U))
    (q : ℕ) {t : ℝ} (ht : t ∈ Ioo a c) (hne : t ≠ b) {z : E} (hz : z ∈ U) :
    DifferentiableAt ℝ (fun p : ℝ × E ↦ iteratedFDeriv ℝ q (G p.1) p.2) (t, z) := by
  let S : Set ℝ := if t < b then Ioo a b else Ioo b c
  have hS_open : IsOpen S := by dsimp only [S]; split_ifs <;> exact isOpen_Ioo
  have htS : t ∈ S := by
    dsimp only [S]; by_cases hlt : t < b
    · simp only [hlt, ↓reduceIte]; exact ⟨ht.1, hlt⟩
    · simp only [hlt, ↓reduceIte]; exact ⟨lt_of_le_of_ne (not_lt.mp hlt) hne.symm, ht.2⟩
  have hG_S : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ G p.1 p.2) (S ×ˢ U) := by
    dsimp only [S]; split_ifs <;> assumption
  let L_inr : ((ℝ × E) [×q]→L[ℝ] W) →L[ℝ] (E [×q]→L[ℝ] W) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin q ↦
      ContinuousLinearMap.inr ℝ ℝ E)
  have hcd : ContDiffAt ℝ ∞ (fun p : ℝ × E ↦
      L_inr (iteratedFDeriv ℝ q (fun r : ℝ × E ↦ G r.1 r.2) p)) (t, z) :=
    L_inr.contDiff.contDiffAt.comp (t, z)
      ((hG_S.contDiffAt ((hS_open.prod hU).mem_nhds ⟨htS, hz⟩)).iteratedFDeriv_right
        (m := ∞) (by simp))
  have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × E ↦ iteratedFDeriv ℝ q (G p.1) p.2) (t, z) := by
    refine hcd.congr_of_eventuallyEq ?_
    filter_upwards [(hS_open.prod hU).mem_nhds ⟨htS, hz⟩] with ⟨s, w⟩ ⟨hs, hw⟩
    exact (hG_S.contDiffAt ((hS_open.prod hU).mem_nhds ⟨hs, hw⟩)).iteratedFDeriv_prod_right q
      (by simp)
  exact h1.differentiableAt (by simp)

omit [FiniteDimensional ℝ E] in
/-- One inductive step of spatial-jet bootstrap over an abstract Banach target `W`: upgrades joint
`C^k` smoothness of all spatial jets of `G` and `R = ∂_t G` (off `{t = b}`) to joint `C^{k+1}`
smoothness of all spatial jets of `G` across `Ioo a c ×ˢ U`. -/
private theorem contDiffOn_spatial_jet_step {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a b c : ℝ} {U : Set E} (hU : IsOpen U) {G R : ℝ → E → W} {k : ℕ}
    (hG_slice : ∀ t ∈ Ioo a c, ContDiffOn ℝ ∞ (G t) U)
    (hG_jets : ∀ q : ℕ,
      ContDiffOn ℝ k (fun p : ℝ × E ↦ iteratedFDeriv ℝ q (G p.1) p.2) (Ioo a c ×ˢ U))
    (hR_jets : ∀ q : ℕ,
      ContDiffOn ℝ k (fun p : ℝ × E ↦ iteratedFDeriv ℝ q (R p.1) p.2) (Ioo a c ×ˢ U))
    (hdiff_off : ∀ (q : ℕ) (t : ℝ), t ∈ Ioo a c → t ≠ b → ∀ (z : E), z ∈ U →
      DifferentiableAt ℝ (fun p : ℝ × E ↦ iteratedFDeriv ℝ q (G p.1) p.2) (t, z))
    (hderiv_t : ∀ (q : ℕ) (t : ℝ), t ∈ Ioo a c → t ≠ b → ∀ (z : E), z ∈ U →
      HasDerivAt (fun s ↦ iteratedFDeriv ℝ q (G s) z) (iteratedFDeriv ℝ q (R t) z) t)
    (q : ℕ) :
    ContDiffOn ℝ (k + 1 : ℕ) (fun p : ℝ × E ↦ iteratedFDeriv ℝ q (G p.1) p.2) (Ioo a c ×ˢ U) := by
  let Fq (p : ℝ × E) : E [×q]→L[ℝ] W := iteratedFDeriv ℝ q (G p.1) p.2
  let L_dt : (E [×q]→L[ℝ] W) →L[ℝ] (ℝ × E →L[ℝ] E [×q]→L[ℝ] W) :=
    StrongDual.smulRightL ℝ (ℝ × E) (E [×q]→L[ℝ] W) (ContinuousLinearMap.fst ℝ ℝ E)
  let L_snd : (E →L[ℝ] E [×q]→L[ℝ] W) →L[ℝ] (ℝ × E →L[ℝ] E [×q]→L[ℝ] W) :=
    (ContinuousLinearMap.snd ℝ ℝ E).precomp (E [×q]→L[ℝ] W)
  let L_dz : (E [×(q + 1)]→L[ℝ] W) →L[ℝ] (ℝ × E →L[ℝ] E [×q]→L[ℝ] W) :=
    L_snd.comp (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (q + 1) ↦ E) W
      ).toContinuousLinearEquiv.toContinuousLinearMap
  let Dq (p : ℝ × E) : ℝ × E →L[ℝ] E [×q]→L[ℝ] W :=
    L_dt (iteratedFDeriv ℝ q (R p.1) p.2) + L_dz (iteratedFDeriv ℝ (q + 1) (G p.1) p.2)
  have hDq_cd : ContDiffOn ℝ k Dq (Ioo a c ×ˢ U) :=
    (L_dt.contDiff.comp_contDiffOn (hR_jets q)).add
      (L_dz.contDiff.comp_contDiffOn (hG_jets (q + 1)))
  have hFq_diff_off : ∀ q' ∈ Ioo a c ×ˢ U, q'.1 ≠ b → HasFDerivAt Fq (Dq q') q' := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩ hne
    have hFq_S_diff : DifferentiableAt ℝ Fq (t, z) := hdiff_off q t ht hne z hz
    have hfd_t : fderiv ℝ Fq (t, z) (1, 0) = iteratedFDeriv ℝ q (R t) z := by
      have hpath_fd : HasFDerivAt (fun s : ℝ ↦ (s, z))
          ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E)) t :=
        (hasFDerivAt_id t).prodMk (hasFDerivAt_const z t)
      have h1 : HasDerivAt (fun s : ℝ ↦ Fq (s, z)) (fderiv ℝ Fq (t, z) (1, 0)) t := by
        simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply] using
          (hFq_S_diff.hasFDerivAt.comp t hpath_fd).hasDerivAt
      exact h1.unique (hderiv_t q t ht hne z hz)
    have hfd_z (dz : E) :
        fderiv ℝ Fq (t, z) (0, dz) = (iteratedFDeriv ℝ (q + 1) (G t) z).curryLeft dz := by
      have h1 : HasFDerivAt (fun w ↦ Fq (t, w))
          ((fderiv ℝ Fq (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ E)) z :=
        hFq_S_diff.hasFDerivAt.comp z ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z))
      have h2 : HasFDerivAt (fun w ↦ iteratedFDeriv ℝ q (G t) w)
          (iteratedFDeriv ℝ (q + 1) (G t) z).curryLeft z := by
        have hFt := (hG_slice t ht).ftaylorSeriesWithin hU.uniqueDiffOn
        have hdw := hFt.fderivWithin q (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top q)) z hz
        have hev : iteratedFDerivWithin ℝ q (G t) U =ᶠ[𝓝 z] iteratedFDeriv ℝ q (G t) := by
          filter_upwards [hU.mem_nhds hz] with w hw
          exact iteratedFDerivWithin_of_isOpen q hU hw
        have heq1 : iteratedFDerivWithin ℝ (q + 1) (G t) U z =
            iteratedFDeriv ℝ (q + 1) (G t) z :=
          iteratedFDerivWithin_of_isOpen (q + 1) hU hz
        have hda := (hdw.hasFDerivAt (hU.mem_nhds hz)).congr_of_eventuallyEq hev.symm
        simpa only [ftaylorSeriesWithin, heq1] using hda
      exact congrArg (fun L : E →L[ℝ] E [×q]→L[ℝ] W ↦ L dz) (h1.unique h2)
    refine hFq_S_diff.hasFDerivAt.congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨dt, dz⟩
    have hsplit : (dt, dz) = dt • (1, (0 : E)) + (0, dz) := by ext <;> simp
    rw [hsplit, map_add, map_smul, hfd_t, hfd_z]
    ext v
    simp [Dq, L_dt, L_dz, L_snd]
  have hFq_diff (p : ℝ × E) (hp : p ∈ Ioo a c ×ˢ U) : HasFDerivAt Fq (Dq p) p := by
    let shift : ℝ × E → ℝ × E := fun r ↦ r + (b, 0)
    have hshift_cont : Continuous shift := continuous_id.add continuous_const
    have hℓ : ContinuousLinearMap.fst ℝ ℝ E ≠ 0 := fun h ↦
      one_ne_zero (congrArg (fun L : ℝ × E →L[ℝ] ℝ ↦ L (1, 0)) h)
    have hB : IsOpen (shift ⁻¹' (Ioo a c ×ˢ U)) := (isOpen_Ioo.prod hU).preimage hshift_cont
    have hshifted := TauCeti.hasFDerivAt_of_forall_ne_zero_hasFDerivAt hℓ hB
      ((hG_jets q).continuousOn.comp hshift_cont.continuousOn fun _ hr ↦ hr)
      (hDq_cd.continuousOn.comp hshift_cont.continuousOn fun _ hr ↦ hr)
      (fun r hr hne ↦ by
        have hr_ne : (shift r).1 ≠ b := fun heq ↦ hne (by simpa [shift] using heq)
        have hcomp := (hFq_diff_off (shift r) hr hr_ne).comp r
          ((hasFDerivAt_id r).add_const (b, (0 : E)))
        simpa [shift] using hcomp)
      (x := p - (b, 0)) (by simpa [shift] using hp)
    have hback := hshifted.comp p ((hasFDerivAt_id p).sub_const (b, (0 : E)))
    exact (hback.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
      change Fq x = Fq (shift (x - (b, 0))); simp [shift])).congr_fderiv (by simp [shift])
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_Ioo.prod hU)]
  refine ⟨fun p hp ↦ (hFq_diff p hp).differentiableAt.differentiableWithinAt,
    fun h ↦ by simp at h, ?_⟩
  exact hDq_cd.congr fun p hp ↦ (hFq_diff p hp).fderiv

/-- **Coordinate Ricci-Flow Gluing Bootstrap (Morgan–Tian Prop. 3.12)**:
if a family of bilinear-form fields `G : ℝ → E → (E →L[ℝ] E →L[ℝ] ℝ)` is jointly `C^∞` on
`Ioo a b ×ˢ U` and on `Ioo b c ×ˢ U`, smooth in space at every `t ∈ Ioo a c`, nondegenerate,
satisfies the coordinate Ricci-flow PDE `∂_t G = coordRicciJet b (G, ∂G, ∂²G)` off `{t = b}`,
and has continuous spatial jets `(t, z) ↦ iteratedFDeriv ℝ q (G t) z` across `Ioo a c ×ˢ U` for
every `q : ℕ`, then `G` is jointly `C^∞` on the entire open slab `Ioo a c ×ˢ U`. -/
theorem contDiffOn_glued_chartMetric_bootstrap {n : ℕ} (b_E : Module.Basis (Fin n) ℝ E)
    {a b c : ℝ} (hab : a < b) (hbc : b < c) {U : Set E} (hU : IsOpen U)
    {G : ℝ → E → (E →L[ℝ] E →L[ℝ] ℝ)}
    (hG_left : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ G p.1 p.2) (Ioo a b ×ˢ U))
    (hG_right : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ G p.1 p.2) (Ioo b c ×ˢ U))
    (hG_slice : ∀ t ∈ Ioo a c, ContDiffOn ℝ ∞ (G t) U)
    (hdet : ∀ t ∈ Ioo a c, ∀ z ∈ U, (coordGram b_E (G t z)).det ≠ 0)
    (hG_pde : ∀ t ∈ Ioo a c, t ≠ b → ∀ z ∈ U,
      HasDerivAt (fun s ↦ G s z)
        (coordRicciJet b_E (G t z, fderiv ℝ (G t) z, fderiv ℝ (fderiv ℝ (G t)) z)) t)
    (hG_cont_jets : ∀ q : ℕ,
      ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ q (G p.1) p.2) (Ioo a c ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ G p.1 p.2) (Ioo a c ×ˢ U) := by
  let R (t : ℝ) (z : E) : E →L[ℝ] E →L[ℝ] ℝ :=
    coordRicciJet b_E (G t z, fderiv ℝ (G t) z, fderiv ℝ (fderiv ℝ (G t)) z)
  have hboot : ∀ k : ℕ, ∀ q : ℕ,
      ContDiffOn ℝ k (fun p : ℝ × E ↦ iteratedFDeriv ℝ q (G p.1) p.2) (Ioo a c ×ˢ U) := by
    intro k
    induction k with
    | zero =>
        intro q
        exact contDiffOn_zero.mpr (hG_cont_jets q)
    | succ k ih =>
        have hG1_slice (t : ℝ) (ht : t ∈ Ioo a c) : ContDiffOn ℝ ∞ (fderiv ℝ (G t)) U :=
          (hG_slice t ht).fderiv_of_isOpen hU (by simp)
        have hG2_slice (t : ℝ) (ht : t ∈ Ioo a c) :
            ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ (G t))) U :=
          (hG1_slice t ht).fderiv_of_isOpen hU (by simp)
        have hG1_jets := TauCeti.contDiffOn_spatial_jets_fderiv (k : ℕ∞) G ih
        have hG2_jets := TauCeti.contDiffOn_spatial_jets_fderiv (k : ℕ∞) (fun t ↦ fderiv ℝ (G t))
          hG1_jets
        have hpair2_jets := TauCeti.contDiffOn_spatial_jets_prodMk hU (k : ℕ∞)
          (fun t ↦ fderiv ℝ (G t)) (fun t ↦ fderiv ℝ (fderiv ℝ (G t)))
          hG1_slice hG2_slice hG1_jets hG2_jets
        have hjet2_jets := TauCeti.contDiffOn_spatial_jets_prodMk hU (k : ℕ∞) G
          (fun t z ↦ (fderiv ℝ (G t) z, fderiv ℝ (fderiv ℝ (G t)) z))
          hG_slice (fun t ht ↦ (hG1_slice t ht).prodMk (hG2_slice t ht)) ih hpair2_jets
        have hR_jets : ∀ q : ℕ, ContDiffOn ℝ k
            (fun p : ℝ × E ↦ iteratedFDeriv ℝ q (R p.1) p.2) (Ioo a c ×ˢ U) :=
          TauCeti.contDiffOn_spatial_jets_comp hU (isOpen_nondegJetSet b_E) (k : ℕ∞)
            (fun t z ↦ (G t z, fderiv ℝ (G t) z, fderiv ℝ (fderiv ℝ (G t)) z))
            (coordRicciJet b_E)
            (fun t ht ↦ (hG_slice t ht).prodMk ((hG1_slice t ht).prodMk (hG2_slice t ht)))
            (contDiffOn_coordRicciJet b_E)
            (fun t ht z hz ↦ hdet t ht z hz) hjet2_jets
        exact contDiffOn_spatial_jet_step hU hG_slice ih hR_jets
          (fun q _ ht hne _ hz ↦ differentiableAt_spatial_jet_off hU hG_left hG_right q ht hne hz)
          (fun q _ ht hne _ hz ↦ hasDerivAt_iteratedFDeriv_bilin_off b_E hab hbc hU hG_left
            hG_right hG_slice hdet hG_pde q ht hne hz)
  rw [contDiffOn_infty]
  intro k
  let L0 : (E [×0]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
    (continuousMultilinearCurryFin0 ℝ E (E →L[ℝ] E →L[ℝ] ℝ)
      ).toContinuousLinearEquiv.toContinuousLinearMap
  exact ((L0.contDiff (n := k)).comp_contDiffOn (hboot k 0)).congr fun p _ ↦ by simp [L0]

end CoordRicciBootstrap

end TauCeti.Manifold
