/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.SubRiemannian.HorizontalConnectivity.HormanderFiltration
public import PaperLib.Geometry.SubRiemannian.HorizontalConnectivity.PiecewiseCurves
public import PaperLib.Geometry.SubRiemannian.HorizontalConnectivity.Submanifold

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import PaperLib.Geometry.SubRiemannian.HorizontalConnectivity.FoliatedStep
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Teleman's Local Connectivity Theorem, Chow–Rashevskii Connectivity, and Sharpness Witnesses

Teleman's local horizontal connectivity theorem (both in the sharp codimension-one
nowhere-involutive regime and in the general-rank Hörmander bracket-generating regime),
Chow–Rashevskii global horizontal connectivity on open preconnected domains, positive Heisenberg
and generalized $m$-step Grushin witnesses, and sharpness counterexamples in dimensions three and
four, proved under standard Lean axioms.

## Main definitions

* `Manifold.grushinStepEuclideanFrame`: the generalized $m$-step Grushin frame
  `∂_x`, `x ^ m ∂_y` on `EuclideanSpace ℝ (Fin 2)`.
* `Manifold.grushinStepDistribution`: the span distribution of
  `Manifold.grushinStepEuclideanFrame`.

## Main results

* `Manifold.teleman_local_horizontal_connectivity_codimOne`: Teleman's local horizontal
  connectivity theorem for `C^(r+1)` (`1 ≤ r`) codimension-one nowhere-involutive distributions.
* `Manifold.chow_rashevskii_global_horizontal_connectivity`,
  `Manifold.chow_rashevskii_carnotCaratheodoryEDist_lt_top`, and
  `Manifold.teleman_local_horizontal_connectivity_bracketGenerating`: global and local horizontal
  connectivity and finite Carnot–Carathéodory distance for Hörmander bracket-generating
  distributions.
* `Manifold.isBracketGeneratingOn_heisenbergDistribution`,
  `Manifold.isBracketGeneratingOn_grushinStepDistribution`, and
  `Manifold.grushinStep_global_horizontal_connectivity`: positive bracket-generating and global
  connectivity results for the 3D Heisenberg distribution and the generalized $m$-step Grushin
  distribution on `EuclideanSpace ℝ (Fin 2)`.
* `Manifold.not_teleman_codimOne_globalNotLocal_witness`,
  `Manifold.not_teleman_codimTwo_everywhereNonInvolutive_witness`, and
  `Manifold.prop_stepSucc_degeneracyLocus_witness`: sharpness counterexamples demonstrating the
  necessity of nowhere non-involutivity, codimension one (without higher brackets), and leaf
  shifting away from degeneracy loci.

## References

* W.-L. Chow, *Über Systeme von linearen partiellen Differentialgleichungen erster Ordnung*,
  Math. Ann. 117 (1940), 98–105, doi:10.1007/bf01450011.
* H. J. Sussmann, *Orbits of Families of Vector Fields and Integrability of Distributions*,
  Trans. Amer. Math. Soc. 180 (1973), 171–188, doi:10.1090/s0002-9947-1973-0321133-2.
* R. Montgomery, *A Tour of Subriemannian Geometries, Their Geodesics and Applications*,
  Mathematical Surveys and Monographs 91, AMS, 2006, doi:10.1090/surv/091.
* A. Agrachev, D. Barilari, and U. Boscain, *A Comprehensive Introduction to Sub-Riemannian
  Geometry*, Cambridge Studies in Advanced Mathematics 181, Cambridge University Press, 2019,
  doi:10.1017/9781108677325.
* Der-Chen Chang, Ophir Frieder, Chi-Feng Hung, Hao-Ren Yao, *The Analysis from Nonlinear
  Distance Metric to Kernel-based Drug Prescription Prediction System*, arXiv:2102.02446 (2021)
  (source licensed under CC BY 4.0).

## Tags

sub-Riemannian geometry, Chow-Rashevskii, Teleman connectivity, Heisenberg, Grushin
-/

public section

open Filter Set TopologicalSpace Topology
open scoped Bundle ContDiff ENNReal Manifold NNReal Nat TauCeti

namespace Manifold

/-! ### 1. Teleman local horizontal connectivity and Chow–Rashevskii global connectivity -/

section TelemanAndChowRashevskii

private lemma contDiffOn_coe_top_add_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} {Z : E → E} (hZ : ContDiffOn ℝ ∞ Z W) :
    ContDiffOn ℝ (((⊤ : ℕ∞) : ℕ∞ω) + 1) Z W := by
  have htop1 : ((⊤ : ℕ∞) : ℕ∞ω) + 1 = ((⊤ : ℕ∞) : ℕ∞ω) := by
    change ((⊤ : ℕ∞) : ℕ∞ω) + ((1 : ℕ∞) : ℕ∞ω) = ((⊤ : ℕ∞) : ℕ∞ω)
    rw [← WithTop.coe_add, top_add]
  exact htop1.symm ▸ hZ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem isPreconnected_piecewiseHorizontalJoinedIn_of_nhds
    {U₀ : Set E} (hconn : IsPreconnected U₀) {D : E → Submodule ℝ E}
    (hnhds : ∀ x ∈ U₀, ∃ O ⊆ U₀, IsOpen O ∧ x ∈ O ∧
      ∀ z ∈ O, PiecewiseHorizontalJoinedIn U₀ D x z) :
    ∀ p ∈ U₀, ∀ q ∈ U₀, PiecewiseHorizontalJoinedIn U₀ D p q := by
  intro p hp q hq
  let A : Set E := {z ∈ U₀ | PiecewiseHorizontalJoinedIn U₀ D p z}
  let B : Set E := {z ∈ U₀ | ¬ PiecewiseHorizontalJoinedIn U₀ D p z}
  have hA_open : IsOpen A := isOpen_iff_mem_nhds.mpr fun x ⟨hxU₀, hpx⟩ ↦ by
    obtain ⟨O, hOU₀, hO, hxO, hOx⟩ := hnhds x hxU₀
    exact mem_of_superset (hO.mem_nhds hxO) fun z hz ↦ ⟨hOU₀ hz, hpx.trans (hOx z hz)⟩
  have hB_open : IsOpen B := isOpen_iff_mem_nhds.mpr fun y ⟨hyU₀, hpy⟩ ↦ by
    obtain ⟨O, hOU₀, hO, hyO, hOy⟩ := hnhds y hyU₀
    exact mem_of_superset (hO.mem_nhds hyO) fun z hz ↦
      ⟨hOU₀ hz, fun hpz ↦ hpy (hpz.trans (hOy z hz).symm)⟩
  have hcov : U₀ ⊆ A ∪ B := fun z hz ↦ by
    by_cases hpz : PiecewiseHorizontalJoinedIn U₀ D p z
    · exact Or.inl ⟨hz, hpz⟩
    · exact Or.inr ⟨hz, hpz⟩
  have hdisj : Disjoint A B :=
    Set.disjoint_left.mpr fun _ hzA hzB ↦ hzB.2 hzA.2
  rcases hconn.subset_or_subset hA_open hB_open hdisj hcov with hUA | hUB
  · exact (hUA hq).2
  · exact False.elim ((hUB hp).2 (PiecewiseHorizontalJoinedIn.refl hp))

/-- **Teleman's local horizontal connectivity theorem (codimension one)**: if `2 ≤ finrank ℝ E`,
`1 ≤ r`, and `D` is a `C^(r+1)` distribution of rank `finrank ℝ E - 1` that is nowhere involutive
on `U`, then every nonempty open subset `U₁ ⊆ U` contains a nonempty open subset `U₂ ⊆ U₁` on
which any two points are piecewise-`C¹` horizontally joined inside `U₂`. -/
theorem teleman_local_horizontal_connectivity_codimOne
    (hdim : 2 ≤ Module.finrank ℝ E) {r : ℕ∞} (hr : 1 ≤ r)
    {U : Set E} {D : E → Submodule ℝ E}
    (hD : TauCeti.IsContMDiffDistribution 𝓘(ℝ, E) ((r : ℕ∞ω) + 1) (Module.finrank ℝ E - 1) D)
    (hni : IsNowhereInvolutiveOn U D)
    {U₁ : Set E} (hU₁ : IsOpen U₁) (hU₁U : U₁ ⊆ U) (hU₁_ne : U₁.Nonempty) :
    ∃ U₂ ⊆ U₁, U₂.Nonempty ∧ IsOpen U₂ ∧
      ∀ p ∈ U₂, ∀ q ∈ U₂, PiecewiseHorizontalJoinedIn U₂ D p q := by
  set N := Module.finrank ℝ E
  have hN1 : 1 ≤ N := le_trans (by decide) hdim
  obtain ⟨p₁, hp₁⟩ := hU₁_ne
  obtain ⟨W₀, hW₀, hp₁W₀, X, hX⟩ := TauCeti.isContMDiffDistribution_iff.mp hD p₁
  let W₁ := U₁ ∩ W₀
  have hW₁_open : IsOpen W₁ := hU₁.inter hW₀
  have hp₁W₁ : p₁ ∈ W₁ := ⟨hp₁, hp₁W₀⟩
  have hXW₁ := hX.mono (inter_subset_right : W₁ ⊆ W₀)
  let X₀ : Fin (N - 1) → E → E := fun l y ↦ (X l y : E)
  have hX_cd : ∀ l : Fin (N - 1), ContDiffOn ℝ ((r : ℕ∞ω) + 1) (X₀ l) W₁ :=
    fun l ↦ contMDiffOn_vectorSpace_iff_contDiffOn.mp (hXW₁.contMDiffOn l)
  have hpair_ex : ∃ pstar ∈ W₁, ∃ i j : Fin (N - 1),
      VectorField.lieBracket ℝ (X₀ i) (X₀ j) pstar ∉ D pstar := by
    by_contra! hclosed
    exact hni W₁ (inter_subset_left.trans hU₁U) ⟨p₁, hp₁W₁⟩ hW₁_open
      (isInvolutiveDistributionOn_of_local_frame (r := r) (k := N - 1) fun x hxW₁ ↦
        ⟨W₁, X, hW₁_open, hxW₁, subset_rfl, hXW₁, hclosed x hxW₁⟩)
  obtain ⟨pstar, hpstar, i, j, hY_not⟩ := hpair_ex
  let Y : E → E := VectorField.lieBracket ℝ (X₀ i) (X₀ j)
  have hY_contAt : ContinuousAt Y pstar := by
    have hXi_at := (hX_cd i).contDiffAt (hW₁_open.mem_nhds hpstar)
    have hXj_at := (hX_cd j).contDiffAt (hW₁_open.mem_nhds hpstar)
    exact (((hXj_at.fderiv_right (m := (r : ℕ∞ω)) le_rfl).clm_apply
      (hXi_at.of_le le_self_add)).sub
      ((hXi_at.fderiv_right (m := (r : ℕ∞ω)) le_rfl).clm_apply
        (hXj_at.of_le le_self_add))).continuousAt
  let G := (Fin (N - 1) → ℝ) × ℝ
  let L : E → G →L[ℝ] E := fun y ↦
    (∑ l : Fin (N - 1),
      ((ContinuousLinearMap.proj l : (Fin (N - 1) → ℝ) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.fst ℝ (Fin (N - 1) → ℝ) ℝ)).smulRight (X₀ l y)) +
      (ContinuousLinearMap.snd ℝ (Fin (N - 1) → ℝ) ℝ).smulRight (Y y)
  have hL_eval : ∀ (y : E) (c : Fin (N - 1) → ℝ) (t : ℝ),
      L y (c, t) = ∑ l : Fin (N - 1), c l • X₀ l y + t • Y y := fun y c t ↦ by
    simp only [L, add_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    rfl
  have hL_contAt : ContinuousAt L pstar := by
    refine ContinuousAt.add ?_ ?_
    · have hterm : ∀ l : Fin (N - 1), ContinuousAt (fun y ↦
          ((ContinuousLinearMap.proj l : (Fin (N - 1) → ℝ) →L[ℝ] ℝ).comp
            (ContinuousLinearMap.fst ℝ (Fin (N - 1) → ℝ) ℝ)).smulRight (X₀ l y)) pstar :=
        fun l ↦ (ContinuousLinearMap.smulRightL ℝ ℝ ℝ G E
          ((ContinuousLinearMap.proj l : (Fin (N - 1) → ℝ) →L[ℝ] ℝ).comp
            (ContinuousLinearMap.fst ℝ _ _))).continuous.continuousAt.comp
          ((hX_cd l).continuousOn.continuousAt (hW₁_open.mem_nhds hpstar))
      fun_prop
    · exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ G E
        (ContinuousLinearMap.snd ℝ _ _)).continuous.continuousAt.comp hY_contAt
  -- Step 1: Invertibility of `L` at `pstar` persists on an open ball `U₂ ⊆ W₁`, so `Y ∉ D` on `U₂`.
  have hLp_inj : Function.Injective (L pstar) := by
    intro u v huv
    rw [← sub_eq_zero, ← map_sub] at huv
    rcases huv_d : u - v with ⟨c, t⟩
    have hct : ∑ l : Fin (N - 1), c l • X₀ l pstar + t • Y pstar = 0 := by
      rwa [huv_d, hL_eval] at huv
    have ht0 : t = 0 := by
      by_contra ht
      apply hY_not
      have hYeq : Y pstar = (-t⁻¹) • ∑ l : Fin (N - 1), c l • X₀ l pstar := by
        calc Y pstar = t⁻¹ • (t • Y pstar) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
          _ = (-t⁻¹) • ∑ l : Fin (N - 1), c l • X₀ l pstar := by
            rw [eq_neg_of_add_eq_zero_right hct, smul_neg, neg_smul]
      change Y pstar ∈ D pstar
      rw [hYeq]
      exact (D pstar).smul_mem _ ((D pstar).sum_mem fun l _ ↦
        (D pstar).smul_mem _ (hXW₁.isSubbundleFrameOn.apply_mem l hpstar))
    rw [ht0, zero_smul, add_zero] at hct
    have hli : LinearIndependent ℝ (fun l ↦ X₀ l pstar) := hXW₁.linearIndependent hpstar
    exact sub_eq_zero.mp (huv_d.trans (Prod.ext
      (funext (Fintype.linearIndependent_iff.mp hli c hct)) ht0))
  have hG_dim : Module.finrank ℝ G = Module.finrank ℝ E := by
    change Module.finrank ℝ ((Fin (N - 1) → ℝ) × ℝ) = N
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]
    omega
  let eL : G ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (L pstar).toLinearMap
      ⟨hLp_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hG_dim).mp hLp_inj⟩
      ).toContinuousLinearEquiv
  have heL : (eL : G →L[ℝ] E) = L pstar := ContinuousLinearMap.ext fun _ ↦ rfl
  have hE_nontriv : Nontrivial E := Module.nontrivial_of_finrank_pos hN1
  have hsymm_ne : (eL.symm : E →L[ℝ] G) ≠ 0 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    exact fun h0 ↦ hv (eL.symm.injective (by simpa using congr($h0 v)))
  have hrad_pos : (0 : ℝ) < ‖(eL.symm : E →L[ℝ] G)‖⁻¹ / 2 :=
    half_pos (inv_pos.mpr (norm_pos_iff.mpr hsymm_ne))
  have hev_inv : ∀ᶠ y in 𝓝 pstar, (L y).IsInvertible := by
    have hclose : ∀ᶠ y in 𝓝 pstar, ‖L y - (eL : G →L[ℝ] E)‖ < ‖(eL.symm : E →L[ℝ] G)‖⁻¹ / 2 := by
      simpa [dist_eq_norm, heL] using Metric.tendsto_nhds.mp hL_contAt.tendsto _ hrad_pos
    refine hclose.mono fun y hy ↦ ContinuousLinearMap.isInvertible_of_norm_sub_le_half eL ?_
    rw [← NNReal.coe_le_coe]
    exact hy.le
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem (hW₁_open.mem_nhds hpstar) hev_inv)
  let U₂ := Metric.ball pstar δ
  have hU₂W₁ : U₂ ⊆ W₁ := fun y hy ↦ (hball hy).1
  have hspan_X₀ : ∀ y ∈ W₁, Submodule.span ℝ (Set.range (X₀ · y)) = D y :=
    fun y hy ↦ hXW₁.span_eq hy
  have hY_not_U₂ : ∀ y ∈ U₂, Y y ∉ D y := by
    intro y hy hYD
    obtain ⟨e_y, he_y⟩ := (hball hy).2
    rw [← hspan_X₀ y (hU₂W₁ hy)] at hYD
    obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hYD
    have hzero : L y (c, -1) = 0 := by rw [hL_eval, hc]; module
    have hne : ((c, (-1 : ℝ)) : G) ≠ 0 := fun h ↦ by
      have := congrArg Prod.snd h; norm_num at this
    exact hne (e_y.injective (by rw [← ContinuousLinearEquiv.coe_coe, he_y, hzero, map_zero]))
  -- Step 2: By convexity of `U₂`, reduce to showing every `x ∈ U₂` has a joined neighborhood.
  refine ⟨U₂, hU₂W₁.trans inter_subset_left, ⟨pstar, Metric.mem_ball_self hδ⟩,
    Metric.isOpen_ball, ?_⟩
  refine isPreconnected_piecewiseHorizontalJoinedIn_of_nhds
    (convex_ball pstar δ).isPreconnected ?_
  intro x hxU₂
  have hcoe : ((r + 1 : ℕ∞) : ℕ∞ω) = (r : ℕ∞ω) + 1 := WithTop.coe_add r 1
  have hX_U₂ : ∀ l : Fin (N - 1), ContDiffOn ℝ (r + 1) (X₀ l) U₂ :=
    fun l ↦ hcoe.symm ▸ (hX_cd l).mono hU₂W₁
  have hli_x : LinearIndependent ℝ (fun l ↦ X₀ l x) := hXW₁.linearIndependent (hU₂W₁ hxU₂)
  obtain ⟨Φ₀, hΦ₀_base⟩ :=
    exists_foliatedHorizontalChart r Metric.isOpen_ball hxU₂ X₀ hX_U₂ hli_x
  let Φ : FoliatedHorizontalChart E r U₂ D (N - 1) :=
    { Φ₀ with
      horizontalJoined := fun c hc ξ₁ hξ₁ ξ₂ hξ₂ ↦
        (Φ₀.horizontalJoined c hc ξ₁ hξ₁ ξ₂ hξ₂).mono subset_rfl
          fun y hy ↦ (hspan_X₀ y (hU₂W₁ hy)).le }
  have hΦ_base : Φ.basePoint = x := hΦ₀_base
  -- Step 3: Non-involutivity yields a transversal frame field along the base leaf, enabling a slide
  -- to a full-rank `N`-dimensional horizontal chart.
  have hnot_all : ∃ ξ₁ ∈ Φ.leafOpen,
      ¬ (D (Φ.toFun (Φ.baseParam, ξ₁)) ≤ Φ.leafTangentSubspace (Φ.toFun (Φ.baseParam, ξ₁))) := by
    by_contra! htan_all
    obtain ⟨hφ_cd, hφ_maps, hφ_inj, hφ_range⟩ := Φ.leafSlice_props Φ.baseParam_mem
    have hr2 : (2 : ℕ∞) ≤ r + 1 :=
      le_trans (by norm_num : (2 : ℕ∞) ≤ 1 + 1) (add_le_add hr le_rfl)
    have hmem := contDiffOn_lieBracket_mem_range_fderiv hr2 Φ.isOpen_leafOpen
      (hcoe.symm ▸ hφ_cd) hφ_inj Metric.isOpen_ball (hcoe.symm ▸ hX_U₂ i) (hcoe.symm ▸ hX_U₂ j)
      (fun z hz _ ↦ by
        rw [hφ_range z hz]
        exact htan_all z hz (hXW₁.isSubbundleFrameOn.apply_mem i
          (hU₂W₁ (Φ.mem_domain_of_mem_targetOpen (hφ_maps hz)))))
      (fun z hz _ ↦ by
        rw [hφ_range z hz]
        exact htan_all z hz (hXW₁.isSubbundleFrameOn.apply_mem j
          (hU₂W₁ (Φ.mem_domain_of_mem_targetOpen (hφ_maps hz)))))
      Φ.baseLeaf_mem ((FoliatedHorizontalChart.basePoint_def Φ) ▸ (hΦ_base ▸ hxU₂))
    rw [hφ_range Φ.baseLeaf Φ.baseLeaf_mem] at hmem
    change Y Φ.basePoint ∈ Φ.leafTangentSubspace Φ.basePoint at hmem
    have hDeq : D x = Φ.leafTangentSubspace x :=
      Submodule.eq_of_le_of_finrank_eq
        (hΦ_base ▸ htan_all Φ.baseLeaf Φ.baseLeaf_mem)
        ((hD.finrank_eq x).trans
          (hΦ_base ▸ Φ.finrank_leafTangentSubspace Φ.basePoint_mem_targetOpen).symm)
    rw [hΦ_base, ← hDeq] at hmem
    exact hY_not_U₂ x hxU₂ hmem
  obtain ⟨ξ₁, hξ₁, hnot_le⟩ := hnot_all
  let p₀ := Φ.toFun (Φ.baseParam, ξ₁)
  have hp₀U₂ : p₀ ∈ U₂ := Φ.mapsTo_toFun ⟨Φ.baseParam_mem, hξ₁⟩
  have hl_ex : ∃ l : Fin (N - 1), X₀ l p₀ ∉ Φ.leafTangentSubspace p₀ := by
    by_contra! hall
    apply hnot_le
    rw [← hspan_X₀ p₀ (hU₂W₁ hp₀U₂), Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact hall l
  obtain ⟨l, hl_not⟩ := hl_ex
  have hk_lt : N - 1 < Module.finrank ℝ E := by omega
  obtain ⟨Φ', S, σ, hS_open, hxS, hST, _, hσ_maps, _, hσ_join⟩ :=
    Φ.exists_leafSlide_stepSucc hk_lt hξ₁ Metric.isOpen_ball hp₀U₂ subset_rfl
      (X₀ l) (hX_U₂ l) (fun y hy ↦ hXW₁.isSubbundleFrameOn.apply_mem l (hU₂W₁ hy)) hl_not
  refine ⟨S, fun _ hy ↦ Φ.mem_domain_of_mem_targetOpen (hST hy), hS_open, hΦ_base ▸ hxS, ?_⟩
  intro z hzS
  exact ((hσ_join x (hΦ_base ▸ hxS)).trans
    (Φ'.joined_of_finrank_eq (by omega) (hσ_maps (hΦ_base ▸ hxS))
      (hσ_maps hzS))).trans (hσ_join z hzS).symm

private theorem exists_nhds_joined_of_isBracketGenerating
    {U₁ : Set E} (hU₁ : IsOpen U₁) {D : E → Submodule ℝ E}
    (hD : IsBracketGeneratingOn U₁ D) {p : E} (hp : p ∈ U₁) :
    ∃ O ⊆ U₁, IsOpen O ∧ p ∈ O ∧ ∀ x ∈ O, PiecewiseHorizontalJoinedIn U₁ D p x := by
  have hind : ∀ k ≤ Module.finrank ℝ E,
      ∃ (Φ : FoliatedHorizontalChart E ⊤ U₁ D k) (O : Set E) (ψ : E → E),
        IsOpen O ∧ p ∈ O ∧ O ⊆ U₁ ∧ ContinuousOn ψ O ∧
        MapsTo ψ O Φ.targetOpen ∧ ψ p = Φ.basePoint ∧
        ∀ x ∈ O, PiecewiseHorizontalJoinedIn U₁ D x (ψ x) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨FoliatedHorizontalChart.zeroDim ⊤ hU₁ D hp, U₁, id, hU₁, hp, subset_rfl,
        continuousOn_id, fun _ hx ↦ hx,
        (FoliatedHorizontalChart.zeroDim_basePoint ⊤ hU₁ D hp).symm,
        fun _ hx ↦ PiecewiseHorizontalJoinedIn.refl hx⟩
    | succ k ih =>
      have hk_lt : k < Module.finrank ℝ E := Nat.lt_of_succ_le hk
      obtain ⟨Φ, O, ψ, hO, hpO, hOU₁, hψ_cont, hψ_maps, hψ_p, hψ_join⟩ := ih hk_lt.le
      obtain ⟨ξ₁, hξ₁, W, hW, hp₀W, hWU₁, Z, hZ, hZD, htrans⟩ :=
        Φ.exists_transversal_on_leaf_of_bracketGenerating hk_lt
          Φ.baseParam_mem Φ.baseLeaf_mem (hD Φ.basePoint Φ.basePoint_mem_U)
      have hZ' : ContDiffOn ℝ ((⊤ : ℕ∞) + 1) Z W := contDiffOn_coe_top_add_one hZ
      obtain ⟨Φ', S, σ, hS_open, hbaseS, _, hσ_cont, hσ_maps, hσ_base, hσ_join⟩ :=
        Φ.exists_leafSlide_stepSucc hk_lt hξ₁ hW hp₀W hWU₁ Z hZ' hZD htrans
      let O' := O ∩ ψ ⁻¹' S
      have hO'_open : IsOpen O' := hψ_cont.isOpen_inter_preimage hO hS_open
      have hpO' : p ∈ O' := ⟨hpO, show ψ p ∈ S by rw [hψ_p]; exact hbaseS⟩
      refine ⟨Φ', O', σ ∘ ψ, hO'_open, hpO', inter_subset_left.trans hOU₁,
        hσ_cont.comp (hψ_cont.mono inter_subset_left) (fun _ hx ↦ hx.2),
        fun _ hx ↦ hσ_maps hx.2, by simp [hψ_p, hσ_base], fun x hx ↦ ?_⟩
      exact (hψ_join x hx.1).trans (hσ_join (ψ x) hx.2)
  obtain ⟨Φ, O, ψ, hO, hpO, hOU₁, _, hψ_maps, _, hψ_join⟩ := hind (Module.finrank ℝ E) le_rfl
  exact ⟨O, hOU₁, hO, hpO, fun x hx ↦
    ((hψ_join p hpO).trans (Φ.joined_of_finrank_eq rfl (hψ_maps hpO) (hψ_maps hx))).trans
      (hψ_join x hx).symm⟩

/-- **Chow–Rashevskii global horizontal connectivity theorem**: if `D` is Hörmander
bracket-generating on `U`, then on any open preconnected subset `U₁ ⊆ U`, every pair of points
`p, q ∈ U₁` is piecewise-`C¹` horizontally joined inside `U₁`. -/
theorem chow_rashevskii_global_horizontal_connectivity
    {U U₁ : Set E} (hU₁ : IsOpen U₁) (hconn : IsPreconnected U₁) (hsub : U₁ ⊆ U)
    {D : E → Submodule ℝ E} (hD : IsBracketGeneratingOn U D) :
    ∀ p ∈ U₁, ∀ q ∈ U₁, PiecewiseHorizontalJoinedIn U₁ D p q :=
  isPreconnected_piecewiseHorizontalJoinedIn_of_nhds hconn fun _ hx ↦
    exists_nhds_joined_of_isBracketGenerating hU₁ (hD.mono hU₁ hsub) hx

/-- **Chow–Rashevskii finite Carnot–Carathéodory distance**: on any open preconnected
inner-product domain `U₁ ⊆ U` carrying a Hörmander bracket-generating distribution `D`, every
pair of points has strictly finite Carnot–Carathéodory extended distance on
`TopologicalSpace.Opens.mk U₁ hU₁`. -/
theorem chow_rashevskii_carnotCaratheodoryEDist_lt_top
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {U U₁ : Set F} (hU₁ : IsOpen U₁) (hconn : IsPreconnected U₁) (hsub : U₁ ⊆ U)
    {D : F → Submodule ℝ F} (hD : IsBracketGeneratingOn U D)
    (p q : TopologicalSpace.Opens.mk U₁ hU₁) :
    (let _ : Bundle.RiemannianBundle
        (fun z : TopologicalSpace.Opens.mk U₁ hU₁ ↦ TangentSpace 𝓘(ℝ, F) z) :=
      TauCeti.Manifold.instRiemannianBundleOpen ⟨U₁, hU₁⟩;
    carnotCaratheodoryEDist 𝓘(ℝ, F) (openSubmanifoldDistribution hU₁ D) p q) < ⊤ :=
  carnotCaratheodoryEDist_lt_top_of_piecewiseHorizontalJoinedIn hU₁
    (chow_rashevskii_global_horizontal_connectivity hU₁ hconn hsub hD
      p.val p.property q.val q.property)

/-- **Teleman's local horizontal connectivity theorem (bracket-generating regime)**: if `D` is
Hörmander bracket-generating on `U`, then every nonempty open subset `U₁ ⊆ U` contains a nonempty
open subset `U₂ ⊆ U₁` on which any two points are piecewise-`C¹` horizontally joined in `U₂`. -/
theorem teleman_local_horizontal_connectivity_bracketGenerating
    {U : Set E} {D : E → Submodule ℝ E} (hD : IsBracketGeneratingOn U D)
    {U₁ : Set E} (hU₁ : IsOpen U₁) (hU₁U : U₁ ⊆ U) (hU₁_ne : U₁.Nonempty) :
    ∃ U₂ ⊆ U₁, U₂.Nonempty ∧ IsOpen U₂ ∧
      ∀ p ∈ U₂, ∀ q ∈ U₂, PiecewiseHorizontalJoinedIn U₂ D p q := by
  obtain ⟨p, hp⟩ := hU₁_ne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU₁ p hp
  exact ⟨Metric.ball p δ, hball, ⟨p, Metric.mem_ball_self hδ⟩, Metric.isOpen_ball,
    chow_rashevskii_global_horizontal_connectivity Metric.isOpen_ball
      (convex_ball p δ).isPreconnected (hball.trans hU₁U) hD⟩

end TelemanAndChowRashevskii

/-! ### 2. Heisenberg and generalized $m$-step Grushin witnesses and sharpness counterexamples -/

section PositiveAndSharpnessWitnesses

private noncomputable def euclideanCoordCLM {n : ℕ} (i : Fin n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap

private lemma euclideanCoordCLM_apply {n : ℕ} (i : Fin n) (p : EuclideanSpace ℝ (Fin n)) :
    euclideanCoordCLM i p = p i := rfl

private lemma euclidean_coord_contDiff {n : ℕ} (i : Fin n) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin n) ↦ p i) :=
  (show (fun p : EuclideanSpace ℝ (Fin n) ↦ p i) = euclideanCoordCLM i from
    funext fun p ↦ (euclideanCoordCLM_apply i p).symm) ▸
    (euclideanCoordCLM i).contDiff

private lemma euclidean_coord_hasFDerivAt {n : ℕ} (i : Fin n) (p : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin n) ↦ q i) (euclideanCoordCLM i) p :=
  (show (fun q : EuclideanSpace ℝ (Fin n) ↦ q i) = euclideanCoordCLM i from
    funext fun q ↦ (euclideanCoordCLM_apply i q).symm) ▸
    (euclideanCoordCLM i).hasFDerivAt

private lemma coord_eq_of_piecewiseHorizontalJoinedIn {n : ℕ} (i : Fin n)
    {V : Set (EuclideanSpace ℝ (Fin n))}
    {D : EuclideanSpace ℝ (Fin n) → Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hzero : ∀ x ∈ V, ∀ v ∈ D x, v i = 0)
    {p q : EuclideanSpace ℝ (Fin n)} (hpq : PiecewiseHorizontalJoinedIn V D p q) :
    p i = q i := by
  obtain ⟨_, hchain⟩ := hpq
  induction hchain with
  | refl => rfl
  | @tail b c _ hstep ih =>
    refine ih.trans ?_
    obtain ⟨γ, hγ, h0, h1, hmaps, hhor⟩ := horizontalCurveStepIn_iff.mp hstep
    let τ : ℝ → ℝ := fun t ↦ Real.smoothTransition (3 * t - 1)
    have hτ : ContDiff ℝ 1 τ := (Real.smoothTransition.contDiff (n := 1)).comp (by fun_prop)
    have hτ_mem : ∀ t : ℝ, τ t ∈ Icc (0 : ℝ) 1 := fun t ↦
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    let L := euclideanCoordCLM i
    let h : ℝ → ℝ := L ∘ γ ∘ τ
    have hh_diff : Differentiable ℝ h :=
      (L.contDiff.comp (hγ.comp hτ)).differentiable one_ne_zero
    have hh_deriv : ∀ t : ℝ, deriv h t = 0 := fun t ↦ by
      have hd1 : HasDerivAt (γ ∘ τ) (deriv τ t • deriv γ (τ t)) t :=
        (hγ.differentiable one_ne_zero (τ t)).hasDerivAt.scomp t
          (hτ.differentiable one_ne_zero t).hasDerivAt
      have hd2 : HasDerivAt h (L (deriv τ t • deriv γ (τ t))) t :=
        L.hasFDerivAt.comp_hasDerivAt t hd1
      rw [hd2.deriv, map_smul, smul_eq_mul]
      have hz : L (deriv γ (τ t)) = 0 :=
        (euclideanCoordCLM_apply i (deriv γ (τ t))).trans
          (hzero (γ (τ t)) (hmaps (hτ_mem t)) _ (hhor (τ t) (hτ_mem t)))
      rw [hz, mul_zero]
    have hconst := is_const_of_deriv_eq_zero hh_diff hh_deriv 0 1
    have hτ0 : τ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have hτ1 : τ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    simpa [h, L, euclideanCoordCLM_apply, hτ0, hτ1, h0, h1] using hconst

private noncomputable def shearFrame {n : ℕ} (i₀ i₁ i₂ : Fin n)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    Fin 2 → ∀ p : EuclideanSpace ℝ (Fin n), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p :=
  ![fun _ ↦ EuclideanSpace.single i₀ (1 : ℝ),
    fun p ↦ EuclideanSpace.single i₁ (1 : ℝ) + g p • EuclideanSpace.single i₂ (1 : ℝ)]

private lemma shearFrame_zero_apply {n : ℕ} (i₀ i₁ i₂ : Fin n)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    (shearFrame i₀ i₁ i₂ g 0 p : EuclideanSpace ℝ (Fin n)) = EuclideanSpace.single i₀ (1 : ℝ) :=
  rfl

private lemma shearFrame_one_apply {n : ℕ} (i₀ i₁ i₂ : Fin n)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    (shearFrame i₀ i₁ i₂ g 1 p : EuclideanSpace ℝ (Fin n)) =
      EuclideanSpace.single i₁ (1 : ℝ) + g p • EuclideanSpace.single i₂ (1 : ℝ) :=
  rfl

private lemma isContMDiffDistribution_shearFrame {n : ℕ}
    (i₀ i₁ i₂ : Fin n) (hi₀₁ : i₀ ≠ i₁) (hi₀₂ : i₀ ≠ i₂) (hi₁₂ : i₁ ≠ i₂)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ ∞ g) :
    TauCeti.IsContMDiffDistribution 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ 2
      (fun p ↦ Submodule.span ℝ (Set.range (shearFrame i₀ i₁ i₂ g · p))) := by
  refine TauCeti.IsDistributionFrameOn.isContMDiffDistribution
    ⟨fun j ↦ contMDiffOn_vectorSpace_iff_contDiffOn.mpr ?_, fun {p} _ ↦ ?_, fun _ ↦ rfl⟩
  · fin_cases j
    · exact contDiffOn_const
    · exact (contDiff_const.add (hg.smul contDiff_const)).contDiffOn
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : c 0 • EuclideanSpace.single i₀ (1 : ℝ) +
        c 1 • (EuclideanSpace.single i₁ (1 : ℝ) + g p • EuclideanSpace.single i₂ (1 : ℝ)) = 0 := by
      rw [Fin.sum_univ_two] at hc
      exact hc
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i₀) hc'
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i₁) hc'
    simp only [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply,
      smul_eq_mul, mul_one, mul_zero, hi₀₁, hi₀₂, hi₀₁.symm, hi₁₂,
      ↓reduceIte, add_zero, zero_add] at h0 h1
    change c 0 = 0 at h0
    change c 1 = 0 at h1
    intro j
    fin_cases j
    · exact h0
    · exact h1

private lemma not_isInvolutiveDistributionOn_shearFrame {n : ℕ}
    (i₀ i₁ i₂ : Fin n) (hi₀₁ : i₀ ≠ i₁) (hi₀₂ : i₀ ≠ i₂) (hi₁₂ : i₁ ≠ i₂)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ ∞ g)
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ V)
    {Lg : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} (hLg : HasFDerivAt g Lg q)
    (hne : Lg (EuclideanSpace.single i₀ (1 : ℝ)) ≠ 0) :
    ¬ TauCeti.IsInvolutiveDistributionOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (fun p ↦ Submodule.span ℝ (Set.range (shearFrame i₀ i₁ i₂ g · p))) V := by
  intro hinv
  let X := shearFrame i₀ i₁ i₂ g
  have hX0_md : MDiff[V] (T% (X 0)) :=
    (contMDiffOn_vectorSpace_iff_contDiffOn.mpr
      (contDiffOn_const : ContDiffOn ℝ (1 : ℕ∞ω) _ V)).mdifferentiableOn one_ne_zero
  have hX1_md : MDiff[V] (T% (X 1)) :=
    (contMDiffOn_vectorSpace_iff_contDiffOn.mpr
      (((contDiff_const.add (hg.smul contDiff_const)).of_le
        (WithTop.coe_le_coe.mpr le_top)).contDiffOn)).mdifferentiableOn one_ne_zero
  have hmem := hinv.mlieBracket_mem hV subset_rfl hX0_md hX1_md
    (fun y _ ↦ Submodule.subset_span ⟨0, rfl⟩)
    (fun y _ ↦ Submodule.subset_span ⟨1, rfl⟩) hq
  have hmlie : (VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (X 0) (X 1) q :
      EuclideanSpace ℝ (Fin n)) =
      VectorField.lieBracket ℝ (fun p ↦ (X 0 p : EuclideanSpace ℝ (Fin n)))
        (fun p ↦ (X 1 p : EuclideanSpace ℝ (Fin n))) q :=
    congrFun (VectorField.mlieBracket_eq_lieBracket (V := X 0) (W := X 1)) q
  have hbr : VectorField.lieBracket ℝ (fun p ↦ (X 0 p : EuclideanSpace ℝ (Fin n)))
      (fun p ↦ (X 1 p : EuclideanSpace ℝ (Fin n))) q =
      Lg (EuclideanSpace.single i₀ (1 : ℝ)) • EuclideanSpace.single i₂ (1 : ℝ) := by
    have h0fun : (fun p ↦ (X 0 p : EuclideanSpace ℝ (Fin n))) =
        fun _ ↦ EuclideanSpace.single i₀ (1 : ℝ) :=
      funext fun p ↦ shearFrame_zero_apply i₀ i₁ i₂ g p
    have h1fun : (fun p ↦ (X 1 p : EuclideanSpace ℝ (Fin n))) =
        fun p ↦ EuclideanSpace.single i₁ (1 : ℝ) + g p • EuclideanSpace.single i₂ (1 : ℝ) :=
      funext fun p ↦ shearFrame_one_apply i₀ i₁ i₂ g p
    have hd1 : HasFDerivAt
        (fun p ↦ EuclideanSpace.single i₁ (1 : ℝ) + g p • EuclideanSpace.single i₂ (1 : ℝ))
        (Lg.smulRight (EuclideanSpace.single i₂ (1 : ℝ))) q :=
      (hLg.smul_const (EuclideanSpace.single i₂ (1 : ℝ))).const_add
        (EuclideanSpace.single i₁ (1 : ℝ))
    rw [h0fun, h1fun, VectorField.lieBracket, hd1.fderiv, fderiv_const_apply]
    simp [zero_apply]
  obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hmem
  rw [Fin.sum_univ_two] at hc
  have hc' : c 0 • EuclideanSpace.single i₀ (1 : ℝ) +
      c 1 • (EuclideanSpace.single i₁ (1 : ℝ) + g q • EuclideanSpace.single i₂ (1 : ℝ)) =
      Lg (EuclideanSpace.single i₀ (1 : ℝ)) • EuclideanSpace.single i₂ (1 : ℝ) :=
    hc.trans (hmlie.trans hbr)
  have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i₁) hc'
  have hc2 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i₂) hc'
  simp only [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply,
    smul_eq_mul, mul_one, mul_zero, hi₀₁.symm, hi₀₂.symm, hi₁₂, hi₁₂.symm,
    ↓reduceIte, zero_add, add_zero] at hc1 hc2
  have hc10 : c 1 = 0 := hc1
  rw [hc10, zero_mul] at hc2
  exact hne hc2.symm

/-- The standard 3D Heisenberg / contact distribution `span {∂_x, ∂_y + x ∂_z}` on
`EuclideanSpace ℝ (Fin 3)` is Hörmander bracket-generating on `Set.univ`. -/
theorem isBracketGeneratingOn_heisenbergDistribution :
    IsBracketGeneratingOn Set.univ heisenbergDistribution := by
  intro p _
  rw [eq_top_iff]
  intro v _
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 (1 : ℝ)
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (1 : ℝ)
  have h0_eq : heisenbergFrame 0 = fun _ ↦ e₀ := rfl
  have h1_eq : heisenbergFrame 1 = fun q ↦ e₁ + q 0 • e₂ := rfl
  have hX_mem : ∀ j : Fin 2,
      IsHormanderLocalSection Set.univ heisenbergDistribution Set.univ (heisenbergFrame j) :=
    fun j ↦ .base isOpen_univ subset_rfl (heisenbergFrame j)
      ((heisenbergFrame_contDiff j).of_le le_top).contDiffOn fun y _ ↦ by
        rw [heisenbergDistribution_def]
        exact Submodule.subset_span ⟨j, rfl⟩
  have he₀_mem : e₀ ∈ bracketGeneratedSubmodule Set.univ heisenbergDistribution p := by
    have h := (hX_mem 0).mem_bracketGeneratedSubmodule (mem_univ p)
    rwa [h0_eq] at h
  have hX₁_mem : e₁ + p 0 • e₂ ∈ bracketGeneratedSubmodule Set.univ heisenbergDistribution p := by
    have h := (hX_mem 1).mem_bracketGeneratedSubmodule (mem_univ p)
    rwa [h1_eq] at h
  have hbr_eq : VectorField.lieBracket ℝ (heisenbergFrame 0) (heisenbergFrame 1) p = e₂ := by
    have hd1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ e₁ + q 0 • e₂)
        ((euclideanCoordCLM 0).smulRight e₂) p :=
      ((euclidean_coord_hasFDerivAt 0 p).smul_const e₂).const_add e₁
    rw [h0_eq, h1_eq]
    simp [VectorField.lieBracket, hd1.fderiv, euclideanCoordCLM_apply, e₀, e₂,
      EuclideanSpace.single]
  have he₂_mem : e₂ ∈ bracketGeneratedSubmodule Set.univ heisenbergDistribution p :=
    hbr_eq ▸ lieBracket_mem_bracketGeneratedSubmodule (hX_mem 0) (hX_mem 1) (mem_univ p)
  have he₁_mem : e₁ ∈ bracketGeneratedSubmodule Set.univ heisenbergDistribution p := by
    simpa using Submodule.sub_mem _ hX₁_mem (Submodule.smul_mem _ (p 0) he₂_mem)
  have hv_decomp : v = v 0 • e₀ + v 1 • e₁ + v 2 • e₂ := by
    ext i; fin_cases i <;> simp [e₀, e₁, e₂, PiLp.add_apply, PiLp.smul_apply,
      EuclideanSpace.single]
  rw [hv_decomp]
  exact Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.smul_mem _ _ he₀_mem) (Submodule.smul_mem _ _ he₁_mem))
    (Submodule.smul_mem _ _ he₂_mem)

/-- **Generalized $m$-step Grushin frame** on `EuclideanSpace ℝ (Fin 2)`:
`X₀(x, y) = ∂_x` and `X₁(x, y) = x^m ∂_y`. -/
@[expose] noncomputable def grushinStepEuclideanFrame (m : ℕ) :
    Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | 0 => fun _ ↦ EuclideanSpace.single 0 1
  | 1 => fun p ↦ (p 0 ^ m) • EuclideanSpace.single 1 1

/-- Definitional branching formula for `Manifold.grushinStepEuclideanFrame`. -/
theorem grushinStepEuclideanFrame_def (m : ℕ) (i : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    grushinStepEuclideanFrame m i p =
      if i = 0 then EuclideanSpace.single 0 1 else (p 0 ^ m) • EuclideanSpace.single 1 1 := by
  fin_cases i <;> rfl

/-- First $m$-step Grushin vector field on `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem grushinStepEuclideanFrame_zero (m : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    grushinStepEuclideanFrame m 0 p = EuclideanSpace.single 0 1 := rfl

/-- Second $m$-step Grushin vector field on `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem grushinStepEuclideanFrame_one (m : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    grushinStepEuclideanFrame m 1 p = (p 0 ^ m) • EuclideanSpace.single 1 1 := rfl

/-- **Generalized $m$-step Grushin distribution** `span {∂_x, x^m ∂_y}` on
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def grushinStepDistribution (m : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℝ (Set.range (grushinStepEuclideanFrame m · p))

/-- Definitional unfolding of `Manifold.grushinStepDistribution`. -/
lemma grushinStepDistribution_def (m : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    grushinStepDistribution m p =
      Submodule.span ℝ (Set.range (grushinStepEuclideanFrame m · p)) :=
  rfl

private lemma lieBracket_grushinStepEuclidean_pow (c : ℝ) (r : ℕ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    VectorField.lieBracket ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ EuclideanSpace.single 0 (1 : ℝ))
      (fun q : EuclideanSpace ℝ (Fin 2) ↦ (c * q 0 ^ r) • EuclideanSpace.single 1 (1 : ℝ)) p =
      (c * (r : ℝ) * p 0 ^ (r - 1)) • EuclideanSpace.single 1 (1 : ℝ) := by
  have hscal : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ c * q 0 ^ r)
      ((c * ((r : ℝ) * p 0 ^ (r - 1))) • euclideanCoordCLM 0) p := by
    simpa [smul_smul, nsmul_eq_mul, mul_assoc] using
      ((euclidean_coord_hasFDerivAt 0 p).pow r).const_mul c
  have hvec : HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin 2) ↦ (c * q 0 ^ r) • EuclideanSpace.single 1 (1 : ℝ))
      (((c * ((r : ℝ) * p 0 ^ (r - 1))) • euclideanCoordCLM 0).smulRight
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) p :=
    hscal.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  rw [VectorField.lieBracket, hvec.fderiv, fderiv_const_apply, zero_apply, sub_zero]
  simp [euclideanCoordCLM_apply, EuclideanSpace.single, mul_assoc]

/-- For every `m : ℕ`, the generalized $m$-step Grushin distribution on
`EuclideanSpace ℝ (Fin 2)` is Hörmander bracket-generating on `Set.univ`. -/
theorem isBracketGeneratingOn_grushinStepDistribution (m : ℕ) :
    IsBracketGeneratingOn Set.univ (grushinStepDistribution m) := by
  have hX₀ : IsHormanderLocalSection Set.univ (grushinStepDistribution m) Set.univ
      (grushinStepEuclideanFrame m 0) :=
    .base isOpen_univ subset_rfl _ contDiffOn_const fun y _ ↦ Submodule.subset_span ⟨0, rfl⟩
  have hX₁ : IsHormanderLocalSection Set.univ (grushinStepDistribution m) Set.univ
      (grushinStepEuclideanFrame m 1) :=
    .base isOpen_univ subset_rfl _
      (((euclidean_coord_contDiff 0).pow m).smul contDiff_const).contDiffOn
      fun y _ ↦ Submodule.subset_span ⟨1, rfl⟩
  have hind : ∀ k ≤ m, IsHormanderLocalSection Set.univ (grushinStepDistribution m) Set.univ
      (fun q : EuclideanSpace ℝ (Fin 2) ↦
        ((Nat.descFactorial m k : ℝ) * q 0 ^ (m - k)) • EuclideanSpace.single 1 (1 : ℝ)) := by
    intro k hk
    induction k with
    | zero =>
      have heq : (fun q : EuclideanSpace ℝ (Fin 2) ↦
          ((Nat.descFactorial m 0 : ℝ) * q 0 ^ (m - 0)) • EuclideanSpace.single 1 (1 : ℝ)) =
          grushinStepEuclideanFrame m 1 := by
        funext q; simp [Nat.descFactorial_zero, grushinStepEuclideanFrame_one]
      exact heq ▸ hX₁
    | succ k ih =>
      have hbr_eq : VectorField.lieBracket ℝ (grushinStepEuclideanFrame m 0)
          (fun q : EuclideanSpace ℝ (Fin 2) ↦
            ((Nat.descFactorial m k : ℝ) * q 0 ^ (m - k)) • EuclideanSpace.single 1 (1 : ℝ)) =
          fun q : EuclideanSpace ℝ (Fin 2) ↦
            ((Nat.descFactorial m (k + 1) : ℝ) * q 0 ^ (m - (k + 1))) •
              EuclideanSpace.single 1 (1 : ℝ) := by
        funext q
        change VectorField.lieBracket ℝ (fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)) _ q = _
        rw [lieBracket_grushinStepEuclidean_pow, Nat.sub_sub m k 1]
        have hdesc : (Nat.descFactorial m k : ℝ) * ((m - k : ℕ) : ℝ) =
            (Nat.descFactorial m (k + 1) : ℝ) := by
          exact_mod_cast (mul_comm (Nat.descFactorial m k) (m - k)).trans
            (Nat.descFactorial_succ m k).symm
        rw [hdesc]
      exact hbr_eq ▸ hX₀.lieBracket (ih (Nat.le_of_succ_le hk))
  intro p _
  rw [eq_top_iff]
  intro v _
  have he₀ : EuclideanSpace.single 0 (1 : ℝ) ∈
      bracketGeneratedSubmodule Set.univ (grushinStepDistribution m) p :=
    hX₀.mem_bracketGeneratedSubmodule (mem_univ p)
  have hm_mem : ((m ! : ℝ) • EuclideanSpace.single 1 (1 : ℝ)) ∈
      bracketGeneratedSubmodule Set.univ (grushinStepDistribution m) p := by
    simpa [Nat.descFactorial_self] using (hind m le_rfl).mem_bracketGeneratedSubmodule (mem_univ p)
  have hfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have he₁ : EuclideanSpace.single 1 (1 : ℝ) ∈
      bracketGeneratedSubmodule Set.univ (grushinStepDistribution m) p := by
    simpa [smul_smul, inv_mul_cancel₀ hfac] using Submodule.smul_mem _ (m ! : ℝ)⁻¹ hm_mem
  have hv_decomp :
      v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext i; fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single]
  rw [hv_decomp]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ he₀) (Submodule.smul_mem _ _ he₁)

/-- **Global horizontal connectivity of the generalized $m$-step Grushin distribution**: any two
points `p, q : EuclideanSpace ℝ (Fin 2)` are piecewise-`C¹` horizontally joined in `Set.univ` for
`grushinStepDistribution m`. -/
theorem grushinStep_global_horizontal_connectivity (m : ℕ)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    PiecewiseHorizontalJoinedIn Set.univ (grushinStepDistribution m) p q :=
  chow_rashevskii_global_horizontal_connectivity isOpen_univ convex_univ.isPreconnected subset_rfl
    (isBracketGeneratingOn_grushinStepDistribution m) p (mem_univ p) q (mem_univ q)

private lemma add_half_smul_single_mem_ball {n : ℕ} (p : EuclideanSpace ℝ (Fin n))
    (k : Fin n) {ε : ℝ} (hε : 0 < ε) :
    p + (ε / 2) • EuclideanSpace.single k (1 : ℝ) ∈ Metric.ball p ε := by
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  simp [half_lt_self hε]

/-- **Codimension-one sharpness (global vs. nowhere non-involutivity)**: there exists a smooth
rank-2 distribution `D` on `EuclideanSpace ℝ (Fin 3)` that is non-involutive on `Set.univ` yet
involutive on `{p | p 0 < 0}`, so that `{p | p 0 < 0}` contains no nonempty open subset on which
all pairs of points are horizontally joined in `{p | p 0 < 0}`. -/
theorem not_teleman_codimOne_globalNotLocal_witness :
    ∃ D : EuclideanSpace ℝ (Fin 3) → Submodule ℝ (EuclideanSpace ℝ (Fin 3)),
      TauCeti.IsContMDiffDistribution 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ 2 D ∧
      ¬ TauCeti.IsInvolutiveDistributionOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) D Set.univ ∧
      ∀ U₂ ⊆ {p : EuclideanSpace ℝ (Fin 3) | p 0 < 0}, U₂.Nonempty → IsOpen U₂ →
        ¬ ∀ p ∈ U₂, ∀ q ∈ U₂,
          PiecewiseHorizontalJoinedIn {x : EuclideanSpace ℝ (Fin 3) | x 0 < 0} D p q := by
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun p ↦ p 0 * Real.smoothTransition (p 0)
  have hg : ContDiff ℝ ∞ g :=
    (euclidean_coord_contDiff 0).mul
      ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (euclidean_coord_contDiff 0))
  let D : EuclideanSpace ℝ (Fin 3) → Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    fun p ↦ Submodule.span ℝ (Set.range (shearFrame 0 1 2 g · p))
  refine ⟨D, isContMDiffDistribution_shearFrame 0 1 2 (by decide) (by decide) (by decide) hg,
    ?_, ?_⟩
  · let p₂ : EuclideanSpace ℝ (Fin 3) := (2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
    have heq : g =ᶠ[𝓝 p₂] fun q : EuclideanSpace ℝ (Fin 3) ↦ q 0 := by
      have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 3) | 1 < q 0} :=
        isOpen_lt continuous_const (euclidean_coord_contDiff 0).continuous
      have hp₂_mem : (1 : ℝ) < p₂ 0 := by
        simp [p₂, PiLp.smul_apply, EuclideanSpace.single]
      filter_upwards [hopen.mem_nhds hp₂_mem] with q (hq : 1 < q 0)
      simp [g, Real.smoothTransition.one_of_one_le hq.le]
    exact not_isInvolutiveDistributionOn_shearFrame 0 1 2 (by decide) (by decide) (by decide) hg
      isOpen_univ (mem_univ p₂) ((euclidean_coord_hasFDerivAt 0 p₂).congr_of_eventuallyEq heq)
      (by simp [euclideanCoordCLM_apply, EuclideanSpace.single])
  · intro U₂ _ ⟨p, hp⟩ hU₂_open hconn
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU₂_open p hp
    let q := p + (ε / 2) • EuclideanSpace.single 2 (1 : ℝ)
    have hq : q ∈ U₂ := hball (add_half_smul_single_mem_ball p 2 hε)
    have hzero : ∀ x ∈ {x : EuclideanSpace ℝ (Fin 3) | x 0 < 0}, ∀ v ∈ D x, v 2 = 0 := by
      intro x hx v hv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hv
      have hgx : g x = 0 := by simp [g, Real.smoothTransition.zero_of_nonpos (le_of_lt hx)]
      rw [Fin.sum_univ_two]
      simp [shearFrame_zero_apply, shearFrame_one_apply, hgx, PiLp.add_apply, PiLp.smul_apply,
        EuclideanSpace.single]
    have hpq2 := coord_eq_of_piecewiseHorizontalJoinedIn 2 hzero (hconn p hp q hq)
    simp [q, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single] at hpq2
    linarith

/-- **Codimension-two sharpness (everywhere non-involutive without bracket generation)**: the
smooth rank-2 distribution `span {∂_{x₀}, ∂_{x₁} + x₀ ∂_{x₂}}` on `EuclideanSpace ℝ (Fin 4)` is
nowhere involutive on `Set.univ` yet preserves the `x₃` coordinate along every horizontal curve,
so no nonempty open subset is horizontally connected. -/
theorem not_teleman_codimTwo_everywhereNonInvolutive_witness :
    ∃ D : EuclideanSpace ℝ (Fin 4) → Submodule ℝ (EuclideanSpace ℝ (Fin 4)),
      TauCeti.IsContMDiffDistribution 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ 2 D ∧
      IsNowhereInvolutiveOn Set.univ D ∧
      (∀ p q : EuclideanSpace ℝ (Fin 4), PiecewiseHorizontalJoinedIn Set.univ D p q → p 3 = q 3) ∧
      ∀ U₂ : Set (EuclideanSpace ℝ (Fin 4)), U₂.Nonempty → IsOpen U₂ →
        ¬ ∀ p ∈ U₂, ∀ q ∈ U₂, PiecewiseHorizontalJoinedIn Set.univ D p q := by
  let g : EuclideanSpace ℝ (Fin 4) → ℝ := fun p ↦ p 0
  let D : EuclideanSpace ℝ (Fin 4) → Submodule ℝ (EuclideanSpace ℝ (Fin 4)) :=
    fun p ↦ Submodule.span ℝ (Set.range (shearFrame 0 1 2 g · p))
  have hpres : ∀ p q : EuclideanSpace ℝ (Fin 4),
      PiecewiseHorizontalJoinedIn Set.univ D p q → p 3 = q 3 := by
    refine fun p q hpq ↦ coord_eq_of_piecewiseHorizontalJoinedIn 3 ?_ hpq
    intro x _ v hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hv
    rw [Fin.sum_univ_two]
    simp [shearFrame_zero_apply, shearFrame_one_apply, PiLp.add_apply, PiLp.smul_apply,
      EuclideanSpace.single]
  refine ⟨D, isContMDiffDistribution_shearFrame 0 1 2 (by decide) (by decide) (by decide)
    (euclidean_coord_contDiff 0), ?_, hpres, ?_⟩
  · intro V _ ⟨p, hpV⟩ hV_open
    exact not_isInvolutiveDistributionOn_shearFrame 0 1 2 (by decide) (by decide) (by decide)
      (euclidean_coord_contDiff 0) hV_open hpV (euclidean_coord_hasFDerivAt 0 p)
      (by simp [euclideanCoordCLM_apply, EuclideanSpace.single])
  · intro U₂ ⟨p, hp⟩ hU₂_open hconn
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU₂_open p hp
    let q := p + (ε / 2) • EuclideanSpace.single 3 (1 : ℝ)
    have hq : q ∈ U₂ := hball (add_half_smul_single_mem_ball p 3 hε)
    have hpq3 := hpres p q (hconn p hp q hq)
    simp [q, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single] at hpq3
    linarith

/-- **Leaf-transversality degeneracy locus witness**: the smooth rank-2 distribution
`span {∂_x, ∂_y + x z ∂_z}` on `EuclideanSpace ℝ (Fin 3)` is nowhere involutive on `Set.univ`,
yet coincides with `span {∂_x, ∂_y}` along `{z = 0}` and fails to be Hörmander bracket-generating
at the origin. -/
theorem prop_stepSucc_degeneracyLocus_witness :
    ∃ D : EuclideanSpace ℝ (Fin 3) → Submodule ℝ (EuclideanSpace ℝ (Fin 3)),
      TauCeti.IsContMDiffDistribution 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ 2 D ∧
      IsNowhereInvolutiveOn Set.univ D ∧
      (∀ p : EuclideanSpace ℝ (Fin 3), p 2 = 0 →
        D p = Submodule.span ℝ
          {EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 1 (1 : ℝ)}) ∧
      ¬ IsBracketGeneratingOn Set.univ D := by
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun p ↦ p 0 * p 2
  have hg : ContDiff ℝ ∞ g := (euclidean_coord_contDiff 0).mul (euclidean_coord_contDiff 2)
  let D : EuclideanSpace ℝ (Fin 3) → Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    fun p ↦ Submodule.span ℝ (Set.range (shearFrame 0 1 2 g · p))
  have hz0_eq : ∀ p : EuclideanSpace ℝ (Fin 3), p 2 = 0 →
      D p = Submodule.span ℝ
        {EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 1 (1 : ℝ)} := by
    intro p hp2
    have hgp : g p = 0 := by simp [g, hp2]
    refine congrArg (Submodule.span ℝ) (Set.ext fun v ↦ ?_)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j
      · exact Or.inl (shearFrame_zero_apply 0 1 2 g p).symm
      · exact Or.inr (by simp [shearFrame_one_apply, hgp])
    · rintro (rfl | rfl)
      · exact ⟨0, shearFrame_zero_apply 0 1 2 g p⟩
      · exact ⟨1, by simp [shearFrame_one_apply, hgp]⟩
  refine ⟨D, isContMDiffDistribution_shearFrame 0 1 2 (by decide) (by decide) (by decide) hg,
    ?_, hz0_eq, ?_⟩
  · intro V _ ⟨p, hpV⟩ hV_open
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open p hpV
    let q : EuclideanSpace ℝ (Fin 3) :=
      if p 2 = 0 then p + (ε / 2) • EuclideanSpace.single 2 (1 : ℝ) else p
    have hqV : q ∈ V := by
      dsimp only [q]
      split_ifs with hp2
      · exact hball (add_half_smul_single_mem_ball p 2 hε)
      · exact hpV
    have hq2_ne : q 2 ≠ 0 := by
      dsimp only [q]
      split_ifs with hp2
      · simp [hp2, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single]
        linarith
      · exact hp2
    exact not_isInvolutiveDistributionOn_shearFrame 0 1 2 (by decide) (by decide) (by decide) hg
      hV_open hqV ((euclidean_coord_hasFDerivAt 0 q).mul (euclidean_coord_hasFDerivAt 2 q))
      (by simpa [euclideanCoordCLM_apply, EuclideanSpace.single] using hq2_ne)
  · intro hbg
    let L : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ).smulRight
        (EuclideanSpace.single 0 (1 : ℝ)) +
      (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ).smulRight
        (EuclideanSpace.single 1 (1 : ℝ))
    have hL_inj : Function.Injective L := by
      intro a b hab
      have h0 : a 0 = b 0 := by
        simpa [L, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single] using
          congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hab
      have h1 : a 1 = b 1 := by
        simpa [L, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single] using
          congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hab
      ext j
      fin_cases j
      · exact h0
      · exact h1
    have hle := bracketGeneratedSubmodule_le_range_fderiv (U := Set.univ) isOpen_univ
      (D := D) isOpen_univ L.contDiff.contDiffOn (mapsTo_univ L _)
      (fun z _ ↦ by rw [L.fderiv]; exact hL_inj)
      (fun W _ _ Z _ hZD z _ hzW ↦ by
        rw [L.fderiv]
        have hz2 : (L z) 2 = 0 := by
          simp [L, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single]
        have hmem := hZD (L z) hzW
        rw [hz0_eq (L z) hz2] at hmem
        obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hmem
        exact ⟨![a, b], by simpa [L] using hab⟩)
      (mem_univ (0 : Fin 2 → ℝ))
    have htop := hbg 0 (mem_univ 0)
    simp only [map_zero, htop, L.fderiv] at hle
    have hmem2 : EuclideanSpace.single 2 (1 : ℝ) ∈ LinearMap.range L.toLinearMap :=
      hle Submodule.mem_top
    obtain ⟨ξ, hξ⟩ := hmem2
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hξ
    simp [L, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single] at h2

end PositiveAndSharpnessWitnesses

end Manifold

end
