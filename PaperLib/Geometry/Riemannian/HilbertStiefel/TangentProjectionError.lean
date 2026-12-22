/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Riemannian.HilbertStiefel.InjectivityRadius
public import PaperLib.Geometry.Riemannian.HilbertStiefel.GramSchmidtRetraction

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Calculus.SecondOrderExpansion

/-!
# Harms–Mennucci Injectivity Radius Reduction and Cubic Tangent-Projection Error on $S_K(E)$

Harms–Mennucci infinite-to-finite injectivity radius reduction and the uniform cubic
tangent-projection error bound on the $K$-frame Hilbert–Stiefel manifold $S_K(E)$, proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Finite-Dimensional Euclidean Stiefel Injectivity Radius Hypothesis**:
   `FiniteDimStiefelInjectivityRadiusHypothesis K` ($r_{\mathrm{inj}}(S_K(\mathbb{R}^m)) = \pi$
   for all $m \ge K + 1$, formulated by Stoye and Zimmermann, 2024, and verified unconditionally
   at $K = 1$ in `finiteDimStiefelInjectivityRadiusHypothesis_one`).
2. **Harms–Mennucci Infinite-to-Finite Injectivity Radius Reduction**:
   `isInjectivityRadius_hilbertStiefel_pi_of_hypothesis` proves $r_{\mathrm{inj}}(S_K(E)) = \pi$
   whenever $K \ge 1$ and $(2K : \mathrm{Cardinal}) \le \mathrm{Module.rank}\ \mathbb{R}\ E$ by
   finite-dimensional subspace projection and smooth Gram–Schmidt re-orthonormalization of $C^1$
   curves, together with open-ball injectivity `exp_injOn_ball_pi_of_hypothesis` and midpoint
   reflection non-looping `hilbertStiefelExp_ne_self_of_pos_of_le_pi_of_hypothesis`.
3. **Uniform Cubic Tangent-Projection Error**:
   `cubic_tangentProj_error_of_hypothesis` (and `cubic_tangentProj_error_one` unconditionally at
   $K = 1$) proves that for every $\Phi \in S_K(E)$ there exists $C > 0$ such that
   $$\|v - P_\Phi(\exp_\Phi(v) - \Phi)\|_{E^K} \le C \, \|\exp_\Phi(v) - \Phi\|_{E^K}^3$$
   for all $v \in T_\Phi S_K(E)$ with $\|v\|_{E^K} < \pi$.

## Main declarations

* `HilbertStiefel.FiniteDimStiefelInjectivityRadiusHypothesis`,
  `HilbertStiefel.finiteDimStiefelInjectivityRadiusHypothesis_def`,
  `HilbertStiefel.finiteDimStiefelInjectivityRadiusHypothesis_iff`,
  `HilbertStiefel.finiteDimStiefelInjectivityRadiusHypothesis_one`.
* `HilbertStiefel.exp_injOn_ball_pi_of_hypothesis`,
  `HilbertStiefel.isInjectivityRadius_hilbertStiefel_pi_of_hypothesis`,
  `HilbertStiefel.hilbertStiefelExp_ne_self_of_pos_of_le_pi_of_hypothesis`.
* `HilbertStiefel.cubic_tangentProj_error_of_hypothesis`,
  `HilbertStiefel.cubic_tangentProj_error_one`.

## References

* Harshwardhan Praveen, Jacob Brown, Christopher Earls, *chebgreen: Learning and Interpolating
  Continuous Empirical Green's Functions from Data*, arXiv:2501.18715 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace HilbertStiefel

open scoped ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Finite-Dimensional Stiefel Injectivity Radius Hypothesis -/

section FiniteDimHypothesis

/-- **Finite-Dimensional Euclidean Stiefel Injectivity Radius Hypothesis**: For every dimension
$m \ge K + 1$, the finite-dimensional Euclidean Stiefel manifold
$S_K(\mathbb{R}^m) = \{\Phi \in (\mathbb{R}^m)^K \mid \Phi^* \Phi = I_K\}$ endowed with the
induced ambient Frobenius metric has intrinsic Riemannian injectivity radius $\pi$.

Formulated in J. Stoye and R. Zimmermann, *"On the injectivity radius of the Stiefel manifold:
Numerical investigations and an explicit construction of a cut point at short distance"*,
`arXiv:2403.03782` (2024) (and established unconditionally for $K = 1$ in
`HilbertStiefel.finiteDimStiefelInjectivityRadiusHypothesis_one`). -/
def FiniteDimStiefelInjectivityRadiusHypothesis (K : ℕ) : Prop :=
  ∀ m : ℕ, K + 1 ≤ m → IsInjectivityRadius (EuclideanSpace ℝ (Fin m)) K Real.pi

/-- Definitional expansion of `HilbertStiefel.FiniteDimStiefelInjectivityRadiusHypothesis`. -/
theorem finiteDimStiefelInjectivityRadiusHypothesis_def (K : ℕ) :
    FiniteDimStiefelInjectivityRadiusHypothesis K ↔
      ∀ m : ℕ, K + 1 ≤ m → IsInjectivityRadius (EuclideanSpace ℝ (Fin m)) K Real.pi := Iff.rfl

@[simp, grind =]
theorem finiteDimStiefelInjectivityRadiusHypothesis_iff (K : ℕ) :
    FiniteDimStiefelInjectivityRadiusHypothesis K ↔
      ∀ m : ℕ, K + 1 ≤ m → IsInjectivityRadius (EuclideanSpace ℝ (Fin m)) K Real.pi := Iff.rfl

/-- Unconditional verification of `FiniteDimStiefelInjectivityRadiusHypothesis` at rank $K = 1$:
for every $m \ge 2$, $r_{\mathrm{inj}}(S_1(\mathbb{R}^m)) = \pi$. -/
theorem finiteDimStiefelInjectivityRadiusHypothesis_one :
    FiniteDimStiefelInjectivityRadiusHypothesis 1 := fun m hm ↦ by
  refine isInjectivityRadius_hilbertStiefel_one_pi (EuclideanSpace ℝ (Fin m)) ?_
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast hm

end FiniteDimHypothesis

/-! ### 2. Harms–Mennucci Infinite-to-Finite Injectivity Radius Reduction -/

section HarmsMennucciReduction

private lemma eq_of_sq_eq_sq_nonneg {a b : ℝ} (h : a ^ 2 = b ^ 2) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a = b :=
  le_antisymm (le_of_sq_le_sq h.le hb) (le_of_sq_le_sq h.symm.le ha)

private noncomputable def mapQuasimatrixLI {E E' : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] {K : ℕ}
    (T : E →ₗᵢ[ℝ] E') :
    PiLp 2 (fun _ : Fin K ↦ E) →ₗᵢ[ℝ] PiLp 2 (fun _ : Fin K ↦ E') where
  toFun := mapQuasimatrix T
  map_add' x y := by ext k; simp [mapQuasimatrix_apply]
  map_smul' c x := by ext k; simp [mapQuasimatrix_apply]
  norm_map' := norm_mapQuasimatrix T

private lemma mapQuasimatrix_zero {E E' : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] {K : ℕ}
    (T : E →ₗᵢ[ℝ] E') :
    mapQuasimatrix (K := K) T 0 = 0 := by
  ext k; simp [mapQuasimatrix_apply]

private lemma fderiv_hilbertStiefelExp_mapQuasimatrix {E E' : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] {K : ℕ}
    (T : E →ₗᵢ[ℝ] E') (Φ Ψ v : PiLp 2 (fun _ : Fin K ↦ E)) :
    fderiv ℝ (hilbertStiefelExp (mapQuasimatrix T Φ)) (mapQuasimatrix T Ψ)
        (mapQuasimatrix T v) =
      mapQuasimatrix T (fderiv ℝ (hilbertStiefelExp Φ) Ψ v) := by
  let L := (mapQuasimatrixLI (K := K) T).toContinuousLinearMap
  have hline : HasDerivAt (fun t : ℝ ↦ Ψ + t • v) v 0 := by
    have h2 := (hasDerivAt_id (0 : ℝ)).smul_const v; rw [one_smul] at h2
    exact ((hasDerivAt_const 0 Ψ).add h2).congr_deriv (zero_add v)
  have hexp₁ :=
    ((contDiff_hilbertStiefelExp_right (n := ∞) Φ).differentiable (by simp) Ψ).hasFDerivAt
  have h0pt : Ψ = ((fun _ : ℝ ↦ Ψ) + fun t : ℝ ↦ t • v) 0 := by simp
  rw [h0pt] at hexp₁
  have hd₁_raw := L.hasFDerivAt.comp_hasDerivAt 0 (hexp₁.comp_hasDerivAt 0 hline)
  have hd₁ : HasDerivAt (fun t : ℝ ↦ mapQuasimatrix T (hilbertStiefelExp Φ (Ψ + t • v)))
      (mapQuasimatrix T (fderiv ℝ (hilbertStiefelExp Φ) Ψ v)) 0 :=
    hd₁_raw.congr_deriv (by simp [L, mapQuasimatrixLI, h0pt.symm])
  have hlineT : HasDerivAt
      (fun t : ℝ ↦ mapQuasimatrix T Ψ + t • mapQuasimatrix T v) (mapQuasimatrix T v) 0 := by
    have h2 := (hasDerivAt_id (0 : ℝ)).smul_const (mapQuasimatrix T v); rw [one_smul] at h2
    exact ((hasDerivAt_const 0 (mapQuasimatrix T Ψ)).add h2).congr_deriv (zero_add _)
  have hexp₂ := ((contDiff_hilbertStiefelExp_right (n := ∞) (mapQuasimatrix T Φ)).differentiable
    (by simp) (mapQuasimatrix T Ψ)).hasFDerivAt
  have h0ptT : mapQuasimatrix T Ψ =
      ((fun _ : ℝ ↦ mapQuasimatrix T Ψ) + fun t : ℝ ↦ t • mapQuasimatrix T v) 0 := by simp
  rw [h0ptT] at hexp₂
  have hd₂_raw := hexp₂.comp_hasDerivAt 0 hlineT
  have hd₂ : HasDerivAt
      (fun t : ℝ ↦ hilbertStiefelExp (mapQuasimatrix T Φ)
        (mapQuasimatrix T Ψ + t • mapQuasimatrix T v))
      (fderiv ℝ (hilbertStiefelExp (mapQuasimatrix T Φ)) (mapQuasimatrix T Ψ)
        (mapQuasimatrix T v)) 0 :=
    hd₂_raw.congr_deriv (by simp [h0ptT.symm])
  have heq_fn : (fun t : ℝ ↦ mapQuasimatrix T (hilbertStiefelExp Φ (Ψ + t • v))) =
      fun t : ℝ ↦ hilbertStiefelExp (mapQuasimatrix T Φ)
        (mapQuasimatrix T Ψ + t • mapQuasimatrix T v) := funext fun t ↦ by
    have hadd : mapQuasimatrix T (Ψ + t • v) = mapQuasimatrix T Ψ + t • mapQuasimatrix T v := by
      ext k; simp [mapQuasimatrix_apply]
    rw [← hadd, hilbertStiefelExp_mapQuasimatrix]
  rw [heq_fn] at hd₁
  exact hd₂.unique hd₁

private lemma qfMap_mapQuasimatrix {E E' : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] {K : ℕ}
    (T : E →ₗᵢ[ℝ] E') (Y : PiLp 2 (fun _ : Fin K ↦ E)) :
    qfMap (mapQuasimatrix T Y) = mapQuasimatrix T (qfMap Y) := by
  have hgs : ∀ j : Fin K,
      InnerProductSpace.gramSchmidt ℝ (⇑(mapQuasimatrix T Y)) j =
        T (InnerProductSpace.gramSchmidt ℝ (⇑Y) j) := fun j ↦ by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      have hgram1 := InnerProductSpace.gramSchmidt_def'' (𝕜 := ℝ) (⇑(mapQuasimatrix T Y)) j
      have lhs_eq : InnerProductSpace.gramSchmidt ℝ (⇑(mapQuasimatrix T Y)) j =
          (mapQuasimatrix T Y) j - ∑ i ∈ Finset.Iio j,
            (⟪InnerProductSpace.gramSchmidt ℝ (⇑(mapQuasimatrix T Y)) i,
              (mapQuasimatrix T Y) j⟫_ℝ /
              ‖InnerProductSpace.gramSchmidt ℝ (⇑(mapQuasimatrix T Y)) i‖ ^ 2) •
              InnerProductSpace.gramSchmidt ℝ (⇑(mapQuasimatrix T Y)) i :=
        eq_sub_of_add_eq hgram1.symm
      have hgram2 := InnerProductSpace.gramSchmidt_def'' (𝕜 := ℝ) (⇑Y) j
      have rhs_eq : InnerProductSpace.gramSchmidt ℝ (⇑Y) j =
          Y j - ∑ i ∈ Finset.Iio j,
            (⟪InnerProductSpace.gramSchmidt ℝ (⇑Y) i, Y j⟫_ℝ /
              ‖InnerProductSpace.gramSchmidt ℝ (⇑Y) i‖ ^ 2) •
              InnerProductSpace.gramSchmidt ℝ (⇑Y) i :=
        eq_sub_of_add_eq hgram2.symm
      rw [lhs_eq, rhs_eq, map_sub, map_sum]; simp only [mapQuasimatrix_apply]
      refine congrArg (T (Y j) - ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
      have hi' := Finset.mem_Iio.mp hi
      rw [ih i hi', T.inner_map_map, T.norm_map, map_smul]
  ext k
  simp only [qfMap_apply, mapQuasimatrix_apply, InnerProductSpace.gramSchmidtNormed, hgs k,
    T.norm_map, map_smul]

private lemma fullRankSet_mapQuasimatrix {E E' : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] {K : ℕ}
    (T : E →ₗᵢ[ℝ] E') (Y : PiLp 2 (fun _ : Fin K ↦ E)) :
    mapQuasimatrix T Y ∈ fullRankSet E' K ↔ Y ∈ fullRankSet E K := by
  simp only [mem_fullRankSet_iff, Fintype.linearIndependent_iff, mapQuasimatrix_apply]
  constructor
  · intro h g hg
    refine h g ?_
    have hmap : ∑ i : Fin K, g i • T (Y i) = T (∑ i : Fin K, g i • Y i) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ (T.map_smul (g i) (Y i)).symm
    rw [hmap, hg, map_zero]
  · intro h g hg
    refine h g ?_
    have hmap : T (∑ i : Fin K, g i • Y i) = ∑ i : Fin K, g i • T (Y i) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ T.map_smul (g i) (Y i)
    exact T.injective (hmap.trans (hg.trans (map_zero T).symm))

private lemma exists_uniform_fderiv_qfMap_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} {γ : ℝ → PiLp 2 (fun _ : Fin K ↦ E)}
    (hsm : ContDiff ℝ 1 γ) (hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ stiefelSet E K)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ Y : PiLp 2 (fun _ : Fin K ↦ E),
      dist Y (γ t) < δ → Y ∈ fullRankSet E K ∧
        ‖fderiv ℝ (qfMap (E := E) (K := K)) Y -
          fderiv ℝ (qfMap (E := E) (K := K)) (γ t)‖ < η := by
  let H := PiLp 2 (fun _ : Fin K ↦ E)
  let U := fullRankSet E K
  have hU_open : IsOpen U := isOpen_fullRankSet (E := E) (K := K)
  have hD_cont : ContinuousOn (fderiv ℝ (qfMap (E := E) (K := K))) U :=
    (contDiffOn_qfMap (n := 1)).continuousOn_fderiv_of_isOpen hU_open le_rfl
  have hγ_U : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U := fun t ht ↦
    stiefelSet_subset_fullRankSet (hmem t ht)
  have hpt : ∀ s : ℝ, ∃ δs > 0, s ∈ Set.Icc (0 : ℝ) 1 → ∀ Y : H,
      dist Y (γ s) < δs → Y ∈ U ∧ ‖fderiv ℝ (qfMap (E := E) (K := K)) Y -
        fderiv ℝ (qfMap (E := E) (K := K)) (γ s)‖ < η / 2 := fun s ↦ by
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · have hnhds1 : U ∈ 𝓝 (γ s) := hU_open.mem_nhds (hγ_U s hs)
      have hD_at : ContinuousAt (fderiv ℝ (qfMap (E := E) (K := K))) (γ s) :=
        (hD_cont (γ s) (hγ_U s hs)).continuousAt (hU_open.mem_nhds (hγ_U s hs))
      have hnhds2 : {Y : H | dist (fderiv ℝ (qfMap (E := E) (K := K)) Y)
          (fderiv ℝ (qfMap (E := E) (K := K)) (γ s)) < η / 2} ∈ 𝓝 (γ s) :=
        hD_at.eventually (Metric.ball_mem_nhds _ (half_pos hη))
      obtain ⟨δs, hδs_pos, hball⟩ :=
        Metric.eventually_nhds_iff.mp (Filter.inter_mem hnhds1 hnhds2)
      refine ⟨δs, hδs_pos, fun _ Y hY ↦ ?_⟩
      obtain ⟨h1', h2'⟩ := hball hY
      rw [Set.mem_ofPred_eq, dist_eq_norm] at h2'
      exact ⟨h1', h2'⟩
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hs⟩
  choose δs hδs_pos hδs_ball using hpt
  have hcov : ∀ s : ℝ, ∃ rs > 0,
      (∀ t : ℝ, |t - s| < rs → dist (γ t) (γ s) < δs s / 2) ∧
      (s ∉ Set.Icc (0 : ℝ) 1 → ∀ t ∈ Set.Icc (0 : ℝ) 1, ¬ |t - s| < rs) := fun s ↦ by
    obtain ⟨rs₀, hrs₀_pos, hball⟩ := Metric.eventually_nhds_iff.mp
      ((hsm.continuous.continuousAt (x := s)).eventually
        (Metric.ball_mem_nhds _ (half_pos (hδs_pos s))))
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · exact ⟨rs₀, hrs₀_pos, fun t ht ↦ hball (by simpa [Real.dist_eq] using ht),
        fun h ↦ absurd hs h⟩
    · have hs_out : s < 0 ∨ 1 < s := by
        by_contra h_in; push Not at h_in; exact hs ⟨h_in.1, h_in.2⟩
      rcases hs_out with hs_lt | hs_gt
      · refine ⟨min rs₀ (-s), lt_min hrs₀_pos (neg_pos.mpr hs_lt),
          fun t ht ↦ hball (by simpa [Real.dist_eq] using lt_of_lt_of_le ht (min_le_left _ _)),
          fun _ t ht hts ↦ ?_⟩
        have hlt := (abs_lt.mp (lt_of_lt_of_le hts (min_le_right _ _))).2
        linarith [ht.1]
      · refine ⟨min rs₀ (s - 1), lt_min hrs₀_pos (sub_pos.mpr hs_gt),
          fun t ht ↦ hball (by simpa [Real.dist_eq] using lt_of_lt_of_le ht (min_le_left _ _)),
          fun _ t ht hts ↦ ?_⟩
        have hlt := (abs_lt.mp (lt_of_lt_of_le hts (min_le_right _ _))).1
        linarith [ht.2]
  choose rs hrs_pos hrs_ball hrs_out using hcov
  obtain ⟨F, hF⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).elim_finite_subcover
    (fun s : ℝ ↦ Metric.ball s (rs s)) (fun _ ↦ Metric.isOpen_ball)
    (fun t _ ↦ Set.mem_iUnion.mpr ⟨t, Metric.mem_ball_self (hrs_pos t)⟩)
  have hF_ne : F.Nonempty := by
    obtain ⟨s, hsF, _⟩ := Set.mem_iUnion₂.mp (hF (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1))
    exact ⟨s, hsF⟩
  let δ := (F.image fun s ↦ δs s / 2).min' (hF_ne.image _)
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro y hy
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hy
    exact half_pos (hδs_pos s)
  refine ⟨δ, hδ_pos, fun t ht Y hY ↦ ?_⟩
  obtain ⟨s, hsF, hts⟩ := Set.mem_iUnion₂.mp (hF ht)
  have hts' : |t - s| < rs s := by simpa [Real.dist_eq] using hts
  have hs : s ∈ Set.Icc (0 : ℝ) 1 := by
    by_contra hns; exact hrs_out s hns t ht hts'
  have hδ_le : δ ≤ δs s / 2 := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hsF)
  have hYs : dist Y (γ s) < δs s := by
    calc dist Y (γ s) ≤ dist Y (γ t) + dist (γ t) (γ s) := dist_triangle _ _ _
      _ < δ + δs s / 2 := add_lt_add hY (hrs_ball s t hts')
      _ ≤ δs s / 2 + δs s / 2 := add_le_add_left hδ_le _
      _ = δs s := add_halves _
  obtain ⟨hYU, hDYs⟩ := hδs_ball s hs Y hYs
  obtain ⟨_, hDts⟩ := hδs_ball s hs (γ t)
    ((hrs_ball s t hts').trans (half_lt_self (hδs_pos s)))
  refine ⟨hYU, ?_⟩
  calc ‖fderiv ℝ (qfMap (E := E) (K := K)) Y - fderiv ℝ (qfMap (E := E) (K := K)) (γ t)‖
      ≤ ‖fderiv ℝ (qfMap (E := E) (K := K)) Y - fderiv ℝ (qfMap (E := E) (K := K)) (γ s)‖ +
        ‖fderiv ℝ (qfMap (E := E) (K := K)) (γ t) - fderiv ℝ (qfMap (E := E) (K := K)) (γ s)‖ := by
        simpa only [dist_eq_norm] using
          dist_triangle_right (fderiv ℝ (qfMap (E := E) (K := K)) Y)
            (fderiv ℝ (qfMap (E := E) (K := K)) (γ t)) (fderiv ℝ (qfMap (E := E) (K := K)) (γ s))
    _ < η / 2 + η / 2 := add_lt_add hDYs hDts
    _ = η := add_halves _

private lemma exists_grid_approx_Icc {M_grid : ℕ} (hM_grid_pos : 0 < M_grid) {η : ℝ}
    (hstep_lt : 1 / (M_grid : ℝ) < η) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ j : Fin (M_grid + 1), |t - (j : ℝ) / (M_grid : ℝ)| < η := by
  have hM_grid_r : (0 : ℝ) < M_grid := Nat.cast_pos.mpr hM_grid_pos
  let idx := min M_grid (Nat.floor (t * M_grid))
  refine ⟨⟨idx, Nat.lt_succ_of_le (min_le_left _ _)⟩, ?_⟩
  have hfl_le : (Nat.floor (t * M_grid) : ℝ) ≤ t * M_grid :=
    Nat.floor_le (mul_nonneg ht.1 hM_grid_r.le)
  have hlt_fl : t * M_grid < (Nat.floor (t * M_grid) : ℝ) + 1 := Nat.lt_floor_add_one _
  have habs : |t - (idx : ℝ) / (M_grid : ℝ)| ≤ 1 / (M_grid : ℝ) := by
    rw [abs_le]
    by_cases hmin : M_grid ≤ Nat.floor (t * M_grid)
    · have hidx : idx = M_grid := min_eq_left hmin
      rw [hidx, div_self hM_grid_r.ne']
      have hM_le : (M_grid : ℝ) ≤ t * M_grid := (Nat.cast_le.mpr hmin).trans hfl_le
      have ht1 : 1 ≤ t := by nlinarith
      constructor
      · linarith [neg_nonpos.mpr (div_nonneg zero_le_one hM_grid_r.le)]
      · linarith [ht.2, div_pos zero_lt_one hM_grid_r]
    · push Not at hmin
      have hidx : idx = Nat.floor (t * M_grid) := min_eq_right hmin.le
      rw [hidx]
      constructor
      · have hdiv_le : (Nat.floor (t * M_grid) : ℝ) / M_grid ≤ t :=
          (div_le_iff₀ hM_grid_r).mpr hfl_le
        have hpos_div : 0 ≤ 1 / (M_grid : ℝ) := by positivity
        linarith
      · have hlt_div : t ≤ ((Nat.floor (t * M_grid) : ℝ) + 1) / M_grid :=
          (le_div_iff₀ hM_grid_r).mpr hlt_fl.le
        have hsplit : ((Nat.floor (t * M_grid) : ℝ) + 1) / M_grid =
            (Nat.floor (t * M_grid) : ℝ) / M_grid + 1 / M_grid := add_div _ _ _
        linarith
  exact lt_of_le_of_lt habs hstep_lt

private lemma finiteDim_projH_contract {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (V : Submodule ℝ E) [FiniteDimensional ℝ V] :
    ∃ projH : PiLp 2 (fun _ : Fin K ↦ E) →L[ℝ] PiLp 2 (fun _ : Fin K ↦ V),
      (∀ X : PiLp 2 (fun _ : Fin K ↦ E), ‖projH X‖ ≤ ‖X‖) ∧
      (∀ X : PiLp 2 (fun _ : Fin K ↦ E), (∀ k : Fin K, X k ∈ V) →
        mapQuasimatrix V.subtypeₗᵢ (projH X) = X) := by
  let H := PiLp 2 (fun _ : Fin K ↦ E)
  let d := Module.finrank ℝ V
  let ob := stdOrthonormalBasis ℝ V
  let projE : E →L[ℝ] V := ∑ i : Fin d, (innerSL ℝ (ob i : E)).smulRight (ob i)
  have hprojE_self : ∀ v : V, projE (v : E) = v := fun v ↦ by
    simp only [projE, sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    have hrepr := ob.sum_repr v
    simp_rw [OrthonormalBasis.repr_apply_apply] at hrepr
    exact hrepr
  have hprojE_orth : ∀ (w : V) (x : E), ⟪(w : E), x - (projE x : E)⟫_ℝ = 0 := fun w x ↦ by
    have h1 : ⟪w, projE x⟫_ℝ = ⟪(w : E), x⟫_ℝ := by
      have hrepr := ob.sum_repr w
      simp_rw [OrthonormalBasis.repr_apply_apply] at hrepr
      have hwE : (w : E) = ∑ i : Fin d, ⟪ob i, w⟫_ℝ • (ob i : E) := by
        have hv := congrArg (fun v : V ↦ (v : E)) hrepr
        simpa only [Submodule.coe_sum, SetLike.val_smul] using hv.symm
      have hpE : (projE x : E) = ∑ i : Fin d, ⟪(ob i : E), x⟫_ℝ • (ob i : E) := by
        simp only [projE, sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
          Submodule.coe_sum, SetLike.val_smul]
      have hcoef : ∀ i : Fin d, ⟪(ob i : E), (projE x : E)⟫_ℝ = ⟪(ob i : E), x⟫_ℝ := fun i ↦ by
        rw [hpE, inner_sum, Finset.sum_eq_single i]
        · have horth_ii : ⟪(ob i : E), (ob i : E)⟫_ℝ = 1 :=
            ob.orthonormal.norm_eq_one i |> fun h ↦ by
              change ⟪ob i, ob i⟫_ℝ = 1
              rw [real_inner_self_eq_norm_sq, h, one_pow]
          rw [real_inner_smul_right, horth_ii, mul_one]
        · intro j _ hji
          have horth_ij : ⟪(ob i : E), (ob j : E)⟫_ℝ = 0 := ob.orthonormal.2 (Ne.symm hji)
          rw [real_inner_smul_right, horth_ij, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [show ⟪w, projE x⟫_ℝ = ⟪(w : E), (projE x : E)⟫_ℝ from rfl]
      conv_lhs => rw [hwE]
      conv_rhs => rw [hwE]
      simp_rw [sum_inner, real_inner_smul_left]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hcoef i]
    rw [inner_sub_right, show ⟪(w : E), (projE x : E)⟫_ℝ = ⟪w, projE x⟫_ℝ from rfl, h1, sub_self]
  let eH := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin K ↦ E)
  let eV := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin K ↦ V)
  let projH : H →L[ℝ] PiLp 2 (fun _ : Fin K ↦ V) :=
    eV.symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun k : Fin K ↦
        projE.comp ((ContinuousLinearMap.proj k).comp eH.toContinuousLinearMap))
  refine ⟨projH, fun X ↦ ?_, fun X hX ↦ ?_⟩
  · have hsq : ‖projH X‖ ^ 2 ≤ ‖X‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have horth_sub : ⟪(projE (X k) : E), X k - (projE (X k) : E)⟫_ℝ = 0 :=
        hprojE_orth (projE (X k)) (X k)
      have hpyth := norm_add_sq_real (projE (X k) : E) (X k - (projE (X k) : E))
      rw [add_sub_cancel, horth_sub, mul_zero, add_zero] at hpyth
      change ‖projE (X k)‖ ^ 2 ≤ ‖X k‖ ^ 2
      have hnorm_v : ‖(projE (X k) : E)‖ = ‖projE (X k)‖ := rfl
      rw [← hnorm_v]; nlinarith [sq_nonneg ‖X k - (projE (X k) : E)‖]
    exact le_of_sq_le_sq hsq (norm_nonneg X)
  · ext k
    change ((projE (X k) : V) : E) = X k
    rw [hprojE_self ⟨X k, hX k⟩]

private lemma norm_sub_proj_lt_of_fixed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} {V : Submodule ℝ E}
    (projH : PiLp 2 (fun _ : Fin K ↦ E) →L[ℝ] PiLp 2 (fun _ : Fin K ↦ V))
    (hprojH_norm : ∀ X : PiLp 2 (fun _ : Fin K ↦ E), ‖projH X‖ ≤ ‖X‖)
    {x y : PiLp 2 (fun _ : Fin K ↦ E)}
    (hy : mapQuasimatrix V.subtypeₗᵢ (projH y) = y)
    {r : ℝ} (hr : ‖x - y‖ < r / 2) :
    ‖mapQuasimatrix V.subtypeₗᵢ (projH x) - x‖ < r := by
  have hP_sub : mapQuasimatrix V.subtypeₗᵢ (projH x) - x =
      mapQuasimatrix V.subtypeₗᵢ (projH (x - y)) - (x - y) := by
    rw [map_sub, mapQuasimatrix_sub, hy]; abel
  have hP_le : ‖mapQuasimatrix V.subtypeₗᵢ (projH (x - y))‖ ≤ ‖x - y‖ := by
    rw [norm_mapQuasimatrix]; exact hprojH_norm (x - y)
  rw [hP_sub]
  calc ‖mapQuasimatrix V.subtypeₗᵢ (projH (x - y)) - (x - y)‖
      ≤ ‖mapQuasimatrix V.subtypeₗᵢ (projH (x - y))‖ + ‖x - y‖ := norm_sub_le _ _
    _ ≤ ‖x - y‖ + ‖x - y‖ := add_le_add_left hP_le _
    _ < r / 2 + r / 2 := add_lt_add hr hr
    _ = r := add_halves r

private lemma exists_subspace_proj_curve_approx {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E))
    {γ : ℝ → PiLp 2 (fun _ : Fin K ↦ E)} (hsm : ContDiff ℝ 1 γ)
    {δ ηd : ℝ} (hδ : 0 < δ) (hηd : 0 < ηd) :
    ∃ (V : Submodule ℝ E) (_ : FiniteDimensional ℝ V)
      (projH : PiLp 2 (fun _ : Fin K ↦ E) →L[ℝ] PiLp 2 (fun _ : Fin K ↦ V)),
      (∀ X : PiLp 2 (fun _ : Fin K ↦ E), ‖projH X‖ ≤ ‖X‖) ∧
      (∀ X : PiLp 2 (fun _ : Fin K ↦ E), (∀ k : Fin K, X k ∈ V) →
        mapQuasimatrix V.subtypeₗᵢ (projH X) = X) ∧
      (∀ k : Fin K, Φ k ∈ V) ∧ (∀ k : Fin K, Ψ k ∈ V) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        dist (mapQuasimatrix V.subtypeₗᵢ (projH (γ t))) (γ t) < δ) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖mapQuasimatrix V.subtypeₗᵢ (projH (deriv γ t)) - deriv γ t‖ < ηd) := by
  have hunif₁ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
    hsm.continuous.continuousOn
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.uniformContinuousOn_iff.mp hunif₁ (δ / 2) (by positivity)
  have hunif₂ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
    (hsm.continuous_deriv (by norm_num : (1 : ℕ∞ω) ≤ 1)).continuousOn
  obtain ⟨η₂, hη₂_pos, hη₂⟩ := Metric.uniformContinuousOn_iff.mp hunif₂ (ηd / 2) (by positivity)
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt (1 / min η₁ η₂)
  let M_grid : ℕ := max M₁ 1
  have hM_grid_pos : 0 < M_grid := by positivity
  have hM_grid_r : (0 : ℝ) < M_grid := Nat.cast_pos.mpr hM_grid_pos
  have hstep_lt : 1 / (M_grid : ℝ) < min η₁ η₂ := by
    have hmin_pos : 0 < min η₁ η₂ := lt_min hη₁_pos hη₂_pos
    have hlt1 : 1 / min η₁ η₂ < (M_grid : ℝ) :=
      lt_of_lt_of_le hM₁ (Nat.cast_le.mpr (le_max_left M₁ 1))
    rw [div_lt_iff₀ hM_grid_r]
    have h1 := (div_lt_iff₀ hmin_pos).mp hlt1
    linarith [mul_comm (M_grid : ℝ) (min η₁ η₂)]
  let S_gen : Set E :=
    Set.range (⇑Φ) ∪ Set.range (⇑Ψ) ∪
      (⋃ j : Fin (M_grid + 1), Set.range (⇑(γ ((j : ℝ) / (M_grid : ℝ))))) ∪
      (⋃ j : Fin (M_grid + 1), Set.range (⇑(deriv γ ((j : ℝ) / (M_grid : ℝ)))))
  have hS_fin : S_gen.Finite :=
    (((Set.finite_range _).union (Set.finite_range _)).union
      (Set.finite_iUnion fun _ ↦ Set.finite_range _)).union
      (Set.finite_iUnion fun _ ↦ Set.finite_range _)
  let V : Submodule ℝ E := Submodule.span ℝ S_gen
  have hfinV : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ hS_fin
  obtain ⟨projH, hprojH_norm, hP_V_self⟩ := finiteDim_projH_contract (E := E) (K := K) V
  refine ⟨V, hfinV, projH, hprojH_norm, hP_V_self,
    fun k ↦ Submodule.subset_span (Or.inl (Or.inl (Or.inl ⟨k, rfl⟩))),
    fun k ↦ Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨k, rfl⟩))), ?_, ?_⟩
  · intro t ht
    obtain ⟨j, hj⟩ := exists_grid_approx_Icc hM_grid_pos hstep_lt ht
    let tj : ℝ := (j : ℝ) / (M_grid : ℝ)
    have htj_mem : tj ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hM_grid_r).mpr
      (by exact_mod_cast Nat.le_of_lt_succ j.isLt)⟩
    have htj_fix := hP_V_self (γ tj) fun k ↦
      Submodule.subset_span (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j, ⟨k, rfl⟩⟩)))
    have hdist_γ : ‖γ t - γ tj‖ < δ / 2 := by
      have h := hη₁ t ht tj htj_mem (lt_of_lt_of_le hj (min_le_left _ _))
      simpa [dist_eq_norm] using h
    rw [dist_eq_norm]
    exact norm_sub_proj_lt_of_fixed projH hprojH_norm htj_fix hdist_γ
  · intro t ht
    obtain ⟨j, hj⟩ := exists_grid_approx_Icc hM_grid_pos hstep_lt ht
    let tj : ℝ := (j : ℝ) / (M_grid : ℝ)
    have htj_mem : tj ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hM_grid_r).mpr
      (by exact_mod_cast Nat.le_of_lt_succ j.isLt)⟩
    have htj_fix := hP_V_self (deriv γ tj) fun k ↦
      Submodule.subset_span (Or.inr (Set.mem_iUnion.mpr ⟨j, ⟨k, rfl⟩⟩))
    have hdist_dγ : ‖deriv γ t - deriv γ tj‖ < ηd / 2 := by
      have h := hη₂ t ht tj htj_mem (lt_of_lt_of_le hj (min_le_right _ _))
      simpa [dist_eq_norm] using h
    exact norm_sub_proj_lt_of_fixed projH hprojH_norm htj_fix hdist_dγ

private lemma exists_finite_dim_curve_approx {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} {Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ stiefelSet E K) (hΨ : Ψ ∈ tangentSubmodule E K Φ)
    {γ : ℝ → PiLp 2 (fun _ : Fin K ↦ E)} (hsm : ContDiff ℝ 1 γ)
    (hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ stiefelSet E K)
    (h0 : γ 0 = Φ) (h1 : γ 1 = hilbertStiefelExp Φ Ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (Φm Ψm : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin m)))
      (η : ℝ → PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin m))),
      K + 1 ≤ m ∧ Φm ∈ stiefelSet (EuclideanSpace ℝ (Fin m)) K ∧
      Ψm ∈ tangentSubmodule (EuclideanSpace ℝ (Fin m)) K Φm ∧ ‖Ψm‖ = ‖Ψ‖ ∧
      ContDiff ℝ 1 η ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, η t ∈ stiefelSet (EuclideanSpace ℝ (Fin m)) K) ∧
      η 0 = Φm ∧ η 1 = hilbertStiefelExp Φm Ψm ∧
      (∫ t in (0 : ℝ)..1, ‖deriv η t‖) ≤ (∫ u in (0 : ℝ)..1, ‖deriv γ u‖) + ε := by
  let H := PiLp 2 (fun _ : Fin K ↦ E)
  have hγ_tan : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv γ t ∈ tangentSubmodule E K (γ t) := fun t ht ↦ by
    rw [mem_tangentSubmodule_iff]
    have hdγ := ((hsm.differentiable one_ne_zero).differentiableAt (x := t)).hasDerivAt
    have hdγ_col : ∀ k : Fin K, HasDerivAt (fun s : ℝ ↦ γ s k) (deriv γ t k) t := fun k ↦ by
      let ev : H →L[ℝ] E :=
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin K) (φ := fun _ ↦ E) k).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin K ↦ E)).toContinuousLinearMap
      exact ev.hasFDerivAt.comp_hasDerivAt t hdγ
    ext i j
    have hd_ij : HasDerivAt (fun s : ℝ ↦ ⟪γ s i, γ s j⟫_ℝ)
        (⟪deriv γ t i, γ t j⟫_ℝ + ⟪γ t i, deriv γ t j⟫_ℝ) t :=
      (HasDerivAt.inner ℝ (hdγ_col i) (hdγ_col j)).congr_deriv (add_comm _ _)
    have hconst_ij : Set.EqOn (fun s : ℝ ↦ ⟪γ s i, γ s j⟫_ℝ)
        (fun _ ↦ (1 : Matrix (Fin K) (Fin K) ℝ) i j) (Set.Icc (0 : ℝ) 1) := fun s hs ↦
      congrFun (congrFun (mem_stiefelSet_iff.mp (hmem s hs)) i) j
    have huniq := (uniqueDiffOn_Icc (zero_lt_one' ℝ) t ht).eq_deriv _
      hd_ij.hasDerivWithinAt ((hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1)
        ((1 : Matrix (Fin K) (Fin K) ℝ) i j)).congr hconst_ij (hconst_ij ht))
    simpa only [outerProd_apply, Matrix.add_apply, Matrix.neg_apply] using
      eq_neg_of_add_eq_zero_left huniq
  let ε₀ : ℝ := min ε 1
  have hε₀ : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀_le : ε₀ ≤ ε := min_le_left ε 1
  have hε₀_le1 : ε₀ ≤ 1 := min_le_right ε 1
  let U := fullRankSet E K
  have hU_open : IsOpen U := isOpen_fullRankSet (E := E) (K := K)
  have hD_cont : ContinuousOn (fderiv ℝ (qfMap (E := E) (K := K))) U :=
    (contDiffOn_qfMap (n := 1)).continuousOn_fderiv_of_isOpen hU_open le_rfl
  have hγ_U : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U := fun t ht ↦
    stiefelSet_subset_fullRankSet (hmem t ht)
  have hD_γ_cont : ContinuousOn (fun t : ℝ ↦ fderiv ℝ (qfMap (E := E) (K := K)) (γ t))
      (Set.Icc (0 : ℝ) 1) := hD_cont.comp hsm.continuous.continuousOn hγ_U
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image hD_γ_cont.norm
  let B₀ : ℝ := max B 1
  have hB₀ : 0 < B₀ := by positivity
  have hB₀_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (qfMap (E := E) (K := K)) (γ t)‖ ≤ B₀ := fun t ht ↦
    (hB ⟨t, ht, rfl⟩).trans (le_max_left B 1)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image
    (hsm.continuous_deriv (by norm_num : (1 : ℕ∞ω) ≤ 1)).norm.continuousOn
  let M₀ : ℝ := max M 1
  have hM₀ : 0 < M₀ := by positivity
  have hM₀_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv γ t‖ ≤ M₀ := fun t ht ↦
    (hM ⟨t, ht, rfl⟩).trans (le_max_left M 1)
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    exists_uniform_fderiv_qfMap_ball hsm hmem (div_pos hε₀ (by positivity : 0 < 4 * M₀))
  obtain ⟨V, hfinV, projH, _, hP_V_self, hΦV_mem, hΨV_mem, hP_γ, hP_dγ⟩ :=
    exists_subspace_proj_curve_approx Φ Ψ hsm hδ_pos (div_pos hε₀ (by positivity : 0 < 4 * B₀))
  let P_V : H →L[ℝ] H :=
    (mapQuasimatrixLI (K := K) V.subtypeₗᵢ).toContinuousLinearMap.comp projH
  let τ : ℝ → ℝ := fun t ↦ Real.sin (Real.pi / 2 * t) ^ 2
  have hτ_sm : ContDiff ℝ 1 τ :=
    ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).pow 2).of_le le_top
  have hτ_mem : ∀ t : ℝ, τ t ∈ Set.Icc (0 : ℝ) 1 := fun t ↦
    ⟨sq_nonneg _, Real.sin_sq_le_one _⟩
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hτ1 : τ 1 = 1 := by simp [τ]
  have hτ_deriv : ∀ t : ℝ, HasDerivAt τ (Real.pi * Real.sin (Real.pi / 2 * t) *
      Real.cos (Real.pi / 2 * t)) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi / 2 * s) (Real.pi / 2) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.pi / 2)
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (Real.pi / 2 * s))
        (Real.cos (Real.pi / 2 * t) * (Real.pi / 2)) t :=
      (Real.hasDerivAt_sin _).comp t hlin
    refine (hsin.pow 2).congr_deriv ?_; norm_num; ring
  have hτ_deriv_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ deriv τ t := fun t ht ↦ by
    rw [(hτ_deriv t).deriv]
    have harg1 : 0 ≤ Real.pi / 2 * t := mul_nonneg (half_pos Real.pi_pos).le ht.1
    have harg2 : Real.pi / 2 * t ≤ Real.pi / 2 := by nlinarith [ht.2, Real.pi_pos]
    have hs : 0 ≤ Real.sin (Real.pi / 2 * t) :=
      Real.sin_nonneg_of_mem_Icc ⟨harg1, harg2.trans (half_le_self Real.pi_pos.le)⟩
    have hc : 0 ≤ Real.cos (Real.pi / 2 * t) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], harg2⟩
    exact mul_nonneg (mul_nonneg Real.pi_pos.le hs) hc
  let d := Module.finrank ℝ V
  let ob := stdOrthonormalBasis ℝ V
  let m : ℕ := max (K + 1) d
  have hm_ge : K + 1 ≤ m := le_max_left _ _
  have hd_le : d ≤ m := le_max_right _ _
  let T : V →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (euclideanCastLE hd_le).comp ob.repr.toLinearIsometry
  let ΦV : PiLp 2 (fun _ : Fin K ↦ V) := WithLp.toLp 2 fun k ↦ ⟨Φ k, hΦV_mem k⟩
  let ΨV : PiLp 2 (fun _ : Fin K ↦ V) := WithLp.toLp 2 fun k ↦ ⟨Ψ k, hΨV_mem k⟩
  have hΦV_eq : mapQuasimatrix V.subtypeₗᵢ ΦV = Φ := by ext k; rfl
  have hΨV_eq : mapQuasimatrix V.subtypeₗᵢ ΨV = Ψ := by ext k; rfl
  let TΦ := mapQuasimatrix T ΦV
  let TΨ := mapQuasimatrix T ΨV
  have hTΦ : TΦ ∈ stiefelSet (EuclideanSpace ℝ (Fin m)) K := by
    rw [mapQuasimatrix_mem_stiefelSet, ← mapQuasimatrix_mem_stiefelSet V.subtypeₗᵢ, hΦV_eq]
    exact hΦ
  have hTΨ : TΨ ∈ tangentSubmodule (EuclideanSpace ℝ (Fin m)) K TΦ := by
    rw [mapQuasimatrix_mem_tangentSubmodule, ← mapQuasimatrix_mem_tangentSubmodule V.subtypeₗᵢ,
      hΦV_eq, hΨV_eq]
    exact hΨ
  have hTΨ_norm : ‖TΨ‖ = ‖Ψ‖ := by
    rw [norm_mapQuasimatrix, ← hΨV_eq, norm_mapQuasimatrix]
  let η : ℝ → PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin m)) :=
    fun t ↦ qfMap (mapQuasimatrix T (projH (γ (τ t))))
  have hP_near : ∀ s ∈ Set.Icc (0 : ℝ) 1, P_V (γ s) ∈ U := fun s hs ↦
    (hδ s hs (P_V (γ s)) (hP_γ s hs)).1
  have hT_near : ∀ t : ℝ,
      mapQuasimatrix T (projH (γ (τ t))) ∈ fullRankSet (EuclideanSpace ℝ (Fin m)) K := fun t ↦ by
    rw [fullRankSet_mapQuasimatrix, ← fullRankSet_mapQuasimatrix V.subtypeₗᵢ]
    exact hP_near (τ t) (hτ_mem t)
  have hη_smooth : ContDiff ℝ 1 η := by
    have hproj_sm : ContDiff ℝ 1 (fun t : ℝ ↦ mapQuasimatrix T (projH (γ (τ t)))) :=
      ((mapQuasimatrixLI (K := K) T).toContinuousLinearMap.comp projH).contDiff.comp
        (hsm.comp hτ_sm)
    exact (contDiffOn_qfMap (n := 1)).comp_contDiff hproj_sm hT_near
  have hη_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      η t ∈ stiefelSet (EuclideanSpace ℝ (Fin m)) K := fun t _ ↦
    qfMap_mem_stiefelSet (hT_near t)
  have hη0 : η 0 = TΦ := by
    dsimp [η]; rw [hτ0, h0]
    have hproj0 : projH Φ = ΦV := by
      apply (mapQuasimatrixLI (K := K) V.subtypeₗᵢ).injective
      change mapQuasimatrix V.subtypeₗᵢ (projH Φ) = mapQuasimatrix V.subtypeₗᵢ ΦV
      rw [hΦV_eq]; exact hP_V_self Φ hΦV_mem
    rw [hproj0, qfMap_eq_self_of_mem_stiefelSet hTΦ]
  have hη1 : η 1 = hilbertStiefelExp TΦ TΨ := by
    dsimp [η]; rw [hτ1, h1]
    have hexp_V : mapQuasimatrix V.subtypeₗᵢ (hilbertStiefelExp ΦV ΨV) =
        hilbertStiefelExp Φ Ψ := by
      have h1_eq := hilbertStiefelExp_mapQuasimatrix V.subtypeₗᵢ ΦV ΨV
      rw [hΦV_eq, hΨV_eq] at h1_eq
      exact h1_eq.symm
    have hproj1 : projH (hilbertStiefelExp Φ Ψ) = hilbertStiefelExp ΦV ΨV := by
      apply (mapQuasimatrixLI (K := K) V.subtypeₗᵢ).injective
      change mapQuasimatrix V.subtypeₗᵢ (projH (hilbertStiefelExp Φ Ψ)) =
        mapQuasimatrix V.subtypeₗᵢ (hilbertStiefelExp ΦV ΨV)
      rw [hexp_V]
      exact hP_V_self _ fun k ↦ by
        rw [← hexp_V]
        exact (hilbertStiefelExp ΦV ΨV k).property
    have hTexp_mem : hilbertStiefelExp TΦ TΨ ∈ stiefelSet (EuclideanSpace ℝ (Fin m)) K :=
      hilbertStiefelExp_mem hTΦ hTΨ
    rw [hproj1, ← hilbertStiefelExp_mapQuasimatrix, qfMap_eq_self_of_mem_stiefelSet hTexp_mem]
  have hη_deriv_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖deriv η t‖ ≤ (‖deriv γ (τ t)‖ + ε₀) * deriv τ t := fun t ht ↦ by
    have hqf_eq : ∀ s : ℝ, mapQuasimatrix V.subtypeₗᵢ (qfMap (projH (γ (τ s)))) =
        qfMap (P_V (γ (τ s))) := fun s ↦ (qfMap_mapQuasimatrix V.subtypeₗᵢ (projH (γ (τ s)))).symm
    have hnorm_eq : ‖deriv η t‖ = ‖deriv (fun s : ℝ ↦ qfMap (P_V (γ (τ s)))) t‖ := by
      have hcurve_eq : η = fun s : ℝ ↦
          mapQuasimatrix T (qfMap (projH (γ (τ s)))) := funext fun s ↦ qfMap_mapQuasimatrix T _
      have hsm1 : DifferentiableAt ℝ (fun s : ℝ ↦ qfMap (projH (γ (τ s)))) t := by
        have hproj_in : ContDiff ℝ 1 (fun s : ℝ ↦ projH (γ (τ s))) :=
          projH.contDiff.comp (hsm.comp hτ_sm)
        have hnear_in : projH (γ (τ t)) ∈ fullRankSet V K :=
          (fullRankSet_mapQuasimatrix T _).mp (hT_near t)
        exact ((contDiffOn_qfMap (n := 1)).contDiffAt
          ((isOpen_fullRankSet (E := ↥V) (K := K)).mem_nhds hnear_in)).differentiableAt
            one_ne_zero |>.comp t (hproj_in.differentiable one_ne_zero).differentiableAt
      have hdT : HasDerivAt η
          (mapQuasimatrix T (deriv (fun s ↦ qfMap (projH (γ (τ s)))) t)) t := by
        rw [hcurve_eq]
        exact (mapQuasimatrixLI (K := K) T).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
          t hsm1.hasDerivAt
      have hdV : HasDerivAt (fun s : ℝ ↦ qfMap (P_V (γ (τ s))))
          (mapQuasimatrix V.subtypeₗᵢ (deriv (fun s ↦ qfMap (projH (γ (τ s)))) t)) t := by
        have heq_fn : (fun s : ℝ ↦ qfMap (P_V (γ (τ s)))) =
            fun s : ℝ ↦ mapQuasimatrix V.subtypeₗᵢ (qfMap (projH (γ (τ s)))) :=
          funext fun s ↦ (hqf_eq s).symm
        rw [heq_fn]
        exact
          (mapQuasimatrixLI (K := K) V.subtypeₗᵢ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
            t hsm1.hasDerivAt
      rw [hdT.deriv, hdV.deriv, norm_mapQuasimatrix, norm_mapQuasimatrix]
    rw [hnorm_eq]
    have hdγ_comp : HasDerivAt (fun s : ℝ ↦ γ (τ s)) (deriv τ t • deriv γ (τ t)) t := by
      have h1_deriv : HasDerivAt γ (deriv γ (τ t)) (τ t) :=
        ((hsm.differentiable one_ne_zero).differentiableAt (x := τ t)).hasDerivAt
      have h2_deriv : HasDerivAt τ (deriv τ t) t := (hτ_deriv t).deriv ▸ hτ_deriv t
      exact h1_deriv.scomp t h2_deriv
    have hdP : HasDerivAt (fun s : ℝ ↦ P_V (γ (τ s))) (deriv τ t • P_V (deriv γ (τ t))) t :=
      (P_V.hasFDerivAt.comp_hasDerivAt t hdγ_comp).congr_deriv (map_smul _ _ _)
    have hqf_diff : DifferentiableAt ℝ (qfMap (E := E) (K := K)) (P_V (γ (τ t))) :=
      ((contDiffOn_qfMap (n := 1)).differentiableOn one_ne_zero _
        (hP_near (τ t) (hτ_mem t))).differentiableAt
        (hU_open.mem_nhds (hP_near (τ t) (hτ_mem t)))
    have hd_all : HasDerivAt (fun s : ℝ ↦ qfMap (P_V (γ (τ s))))
        (fderiv ℝ (qfMap (E := E) (K := K)) (P_V (γ (τ t)))
          (deriv τ t • P_V (deriv γ (τ t)))) t :=
      hqf_diff.hasFDerivAt.comp_hasDerivAt t hdP
    rw [hd_all.deriv, ContinuousLinearMap.map_smul, norm_smul,
      Real.norm_of_nonneg (hτ_deriv_nonneg t ht), mul_comm (deriv τ t)]
    refine mul_le_mul_of_nonneg_right ?_ (hτ_deriv_nonneg t ht)
    let DP := fderiv ℝ (qfMap (E := E) (K := K)) (P_V (γ (τ t)))
    let Dγ := fderiv ℝ (qfMap (E := E) (K := K)) (γ (τ t))
    have hDγ_fix : Dγ (deriv γ (τ t)) = deriv γ (τ t) :=
      fderiv_qfMap_apply_of_mem_tangentSubmodule (hmem (τ t) (hτ_mem t)) (hγ_tan (τ t) (hτ_mem t))
    have hDP_le : ‖DP‖ ≤ B₀ + ε₀ / (4 * M₀) := by
      have hdiff_D := (hδ (τ t) (hτ_mem t) (P_V (γ (τ t))) (hP_γ (τ t) (hτ_mem t))).2
      calc ‖DP‖ = ‖(DP - Dγ) + Dγ‖ := by rw [sub_add_cancel]
        _ ≤ ‖DP - Dγ‖ + ‖Dγ‖ := norm_add_le _ _
        _ ≤ ε₀ / (4 * M₀) + B₀ := add_le_add hdiff_D.le (hB₀_ge (τ t) (hτ_mem t))
        _ = B₀ + ε₀ / (4 * M₀) := add_comm _ _
    have hsplit : DP (P_V (deriv γ (τ t))) =
        DP (P_V (deriv γ (τ t)) - deriv γ (τ t)) + (DP - Dγ) (deriv γ (τ t)) +
          Dγ (deriv γ (τ t)) := by
      simp only [DP, Dγ, sub_apply, map_sub]
      abel
    rw [hsplit, hDγ_fix]
    have hterm1 : ‖DP (P_V (deriv γ (τ t)) - deriv γ (τ t))‖ ≤
        (B₀ + ε₀ / (4 * M₀)) * (ε₀ / (4 * B₀)) :=
      (DP.le_opNorm _).trans
        (mul_le_mul hDP_le (hP_dγ (τ t) (hτ_mem t)).le (norm_nonneg _) (by positivity))
    have hterm2 : ‖(DP - Dγ) (deriv γ (τ t))‖ ≤ (ε₀ / (4 * M₀)) * M₀ :=
      ((DP - Dγ).le_opNorm _).trans (mul_le_mul
        (hδ (τ t) (hτ_mem t) (P_V (γ (τ t))) (hP_γ (τ t) (hτ_mem t))).2.le
        (hM₀_ge (τ t) (hτ_mem t)) (norm_nonneg _) (by positivity))
    have h1_simp : (B₀ + ε₀ / (4 * M₀)) * (ε₀ / (4 * B₀)) ≤ ε₀ / 2 := by
      have hbm : (1 : ℝ) ≤ B₀ * M₀ := by nlinarith [le_max_right B 1, le_max_right M 1]
      have hsq : ε₀ ^ 2 ≤ ε₀ := by nlinarith
      have h1 : (B₀ + ε₀ / (4 * M₀)) * (ε₀ / (4 * B₀)) =
          ε₀ / 4 + ε₀ ^ 2 / (16 * B₀ * M₀) := by field_simp [hB₀.ne', hM₀.ne']; ring
      have h2 : ε₀ ^ 2 / (16 * B₀ * M₀) ≤ ε₀ / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    have h2_simp : (ε₀ / (4 * M₀)) * M₀ = ε₀ / 4 := by field_simp [hM₀.ne']
    have hsum_terms :
        ‖DP (P_V (deriv γ (τ t)) - deriv γ (τ t)) + (DP - Dγ) (deriv γ (τ t))‖ ≤
          (B₀ + ε₀ / (4 * M₀)) * (ε₀ / (4 * B₀)) + (ε₀ / (4 * M₀)) * M₀ :=
      (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
    calc ‖DP (P_V (deriv γ (τ t)) - deriv γ (τ t)) + (DP - Dγ) (deriv γ (τ t)) +
          deriv γ (τ t)‖
        ≤ ‖DP (P_V (deriv γ (τ t)) - deriv γ (τ t)) + (DP - Dγ) (deriv γ (τ t))‖ +
            ‖deriv γ (τ t)‖ := norm_add_le _ _
      _ ≤ (ε₀ / 2 + ε₀ / 4) + ‖deriv γ (τ t)‖ := by linarith
      _ ≤ ‖deriv γ (τ t)‖ + ε₀ := by linarith
  have hint_lhs : IntervalIntegrable (fun t : ℝ ↦ ‖deriv η t‖) MeasureTheory.volume 0 1 :=
    (hη_smooth.continuous_deriv (by norm_num : (1 : ℕ∞ω) ≤ 1)).norm.intervalIntegrable 0 1
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ (‖deriv γ (τ t)‖ + ε₀) * deriv τ t)
      MeasureTheory.volume 0 1 := by
    have hc1 : Continuous fun t : ℝ ↦ ‖deriv γ (τ t)‖ + ε₀ :=
      ((hsm.continuous_deriv (by norm_num : (1 : ℕ∞ω) ≤ 1)).norm.comp
        hτ_sm.continuous).add continuous_const
    have hc2 : Continuous (deriv τ) := hτ_sm.continuous_deriv (by norm_num : (1 : ℕ∞ω) ≤ 1)
    exact (hc1.mul hc2).intervalIntegrable 0 1
  have hmono : ∫ t in (0 : ℝ)..1, ‖deriv η t‖ ≤
      ∫ t in (0 : ℝ)..1, (‖deriv γ (τ t)‖ + ε₀) * deriv τ t :=
    intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs hη_deriv_bound
  have hchg : ∫ t in (0 : ℝ)..1, (‖deriv γ (τ t)‖ + ε₀) * deriv τ t =
      ∫ u in (0 : ℝ)..1, (‖deriv γ u‖ + ε₀) := by
    simpa only [Function.comp_def, hτ0, hτ1] using intervalIntegral.integral_comp_mul_deriv'
      (a := 0) (b := 1) (f := τ) (f' := deriv τ)
      (g := fun u : ℝ ↦ ‖deriv γ u‖ + ε₀)
      (fun t _ ↦ (hτ_deriv t).deriv ▸ hτ_deriv t)
      (hτ_sm.continuous_deriv (by norm_num : (1 : ℕ∞ω) ≤ 1)).continuousOn
      (((hsm.continuous_deriv (by norm_num : (1 : ℕ∞ω) ≤ 1)).norm.add
        continuous_const).continuousOn)
  have hconst_int : ∫ u in (0 : ℝ)..1, (‖deriv γ u‖ + ε₀) =
      (∫ u in (0 : ℝ)..1, ‖deriv γ u‖) + ε₀ := by
    rw [intervalIntegral.integral_add
      ((hsm.continuous_deriv (by norm_num : (1 : ℕ∞ω) ≤ 1)).norm.intervalIntegrable 0 1)
      intervalIntegrable_const]
    simp
  refine ⟨m, TΦ, TΨ, η, hm_ge, hTΦ, hTΨ, hTΨ_norm, hη_smooth, hη_mem, hη0, hη1, ?_⟩
  linarith [hmono, hchg, hconst_int, hε₀_le]

private lemma norm_le_stiefelDist_exp_of_hypothesis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (hfin : FiniteDimStiefelInjectivityRadiusHypothesis K)
    {Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)} (hΦ : Φ ∈ stiefelSet E K)
    (hΨ : Ψ ∈ tangentSubmodule E K Φ) (hn : ‖Ψ‖ < Real.pi) :
    ENNReal.ofReal ‖Ψ‖ ≤ stiefelDist E K Φ (hilbertStiefelExp Φ Ψ) := by
  by_cases hK0 : K = 0
  · subst hK0
    have hΨ0 : Ψ = 0 := by ext k; exact Fin.elim0 k
    simp [hΨ0]
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK0
  refine le_sInf ?_
  rintro _ ⟨γ, hsm, hmem, h0, h1, rfl⟩
  refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨m, Φm, Ψm, η, hm_ge, hΦm, hΨm, hΨm_norm, hη_sm, hη_mem, hη0, hη1, hint⟩ :=
    exists_finite_dim_curve_approx hΦ hΨ hsm hmem h0 h1 hε
  have hfin_dist : ENNReal.ofReal ‖Ψ‖ ≤ ENNReal.ofReal (∫ t in (0 : ℝ)..1, ‖deriv η t‖) := by
    have hnorm := ((hfin m hm_ge).1.2 Φm hΦm |>.2.1 Ψm hΨm (hΨm_norm.symm ▸ hn))
    rw [hΨm_norm] at hnorm
    rw [← hnorm]
    exact sInf_le ⟨η, hη_sm, hη_mem, hη0, hη1, rfl⟩
  have h_len_pos : 0 ≤ ∫ t in (0 : ℝ)..1, ‖deriv η t‖ :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _
  linarith [(ENNReal.ofReal_le_ofReal_iff h_len_pos).mp hfin_dist, hint]

/-- **Open-Ball Injectivity of $\exp_\Phi$ on $\{v \in T_\Phi S_K(E) \mid \|v\|_{E^K} < \pi\}$**:
For every real inner product space $E$ (with no completeness or dimension assumption) and every
rank $K$ satisfying `FiniteDimStiefelInjectivityRadiusHypothesis K`, $\exp_\Phi$ is injective on
the open tangent ball of radius $\pi$. -/
theorem exp_injOn_ball_pi_of_hypothesis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (hfin : FiniteDimStiefelInjectivityRadiusHypothesis K)
    {Φ v₁ v₂ : PiLp 2 (fun _ : Fin K ↦ E)} (hΦ : Φ ∈ stiefelSet E K)
    (hv₁ : v₁ ∈ tangentSubmodule E K Φ) (hv₂ : v₂ ∈ tangentSubmodule E K Φ)
    (hn₁ : ‖v₁‖ < Real.pi) (hn₂ : ‖v₂‖ < Real.pi)
    (hexp : hilbertStiefelExp Φ v₁ = hilbertStiefelExp Φ v₂) :
    v₁ = v₂ := by
  by_cases hK : K = 0
  · subst hK; ext k; exact Fin.elim0 k
  · have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK
    let V : Submodule ℝ E := Submodule.span ℝ (Set.range (⇑Φ) ∪ Set.range (⇑v₁) ∪ Set.range (⇑v₂))
    have hfinV : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ
      (((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _))
    have hrankV : Module.finrank ℝ V ≤ 3 * K := by
      have hfin_set : (Set.range (⇑Φ) ∪ Set.range (⇑v₁) ∪ Set.range (⇑v₂)).Finite :=
        ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)
      have hrange_le : ∀ w : PiLp 2 (fun _ : Fin K ↦ E), (Set.range (⇑w)).ncard ≤ K := fun w ↦ by
        rw [← Set.image_univ]
        simpa only [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] using
          Set.ncard_image_le (f := (⇑w)) Set.finite_univ
      have hfin_le : Module.finrank ℝ V ≤
          (Set.range (⇑Φ) ∪ Set.range (⇑v₁) ∪ Set.range (⇑v₂)).ncard :=
        finrank_span_le_ncard (R := ℝ) _ hfin_set
      have := Set.ncard_union_le (Set.range (⇑Φ) ∪ Set.range (⇑v₁)) (Set.range (⇑v₂))
      have := Set.ncard_union_le (Set.range (⇑Φ)) (Set.range (⇑v₁))
      have := hrange_le Φ; have := hrange_le v₁; have := hrange_le v₂; omega
    let T : V →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (3 * K)) :=
      (euclideanCastLE hrankV).comp (stdOrthonormalBasis ℝ V).repr.toLinearIsometry
    let ΦV : PiLp 2 (fun _ : Fin K ↦ V) := WithLp.toLp 2 fun k ↦
      ⟨Φ k, Submodule.subset_span (Or.inl (Or.inl ⟨k, rfl⟩))⟩
    let v₁V : PiLp 2 (fun _ : Fin K ↦ V) := WithLp.toLp 2 fun k ↦
      ⟨v₁ k, Submodule.subset_span (Or.inl (Or.inr ⟨k, rfl⟩))⟩
    let v₂V : PiLp 2 (fun _ : Fin K ↦ V) := WithLp.toLp 2 fun k ↦
      ⟨v₂ k, Submodule.subset_span (Or.inr ⟨k, rfl⟩)⟩
    have hΦeq : mapQuasimatrix V.subtypeₗᵢ ΦV = Φ := by ext k; rfl
    have hv₁eq : mapQuasimatrix V.subtypeₗᵢ v₁V = v₁ := by ext k; rfl
    have hv₂eq : mapQuasimatrix V.subtypeₗᵢ v₂V = v₂ := by ext k; rfl
    have hTΦ' : mapQuasimatrix T ΦV ∈ stiefelSet (EuclideanSpace ℝ (Fin (3 * K))) K := by
      rw [mapQuasimatrix_mem_stiefelSet, ← mapQuasimatrix_mem_stiefelSet V.subtypeₗᵢ, hΦeq]
      exact hΦ
    have hTv₁' : mapQuasimatrix T v₁V ∈
        tangentSubmodule (EuclideanSpace ℝ (Fin (3 * K))) K (mapQuasimatrix T ΦV) := by
      rw [mapQuasimatrix_mem_tangentSubmodule, ← mapQuasimatrix_mem_tangentSubmodule V.subtypeₗᵢ,
        hΦeq, hv₁eq]
      exact hv₁
    have hTv₂' : mapQuasimatrix T v₂V ∈
        tangentSubmodule (EuclideanSpace ℝ (Fin (3 * K))) K (mapQuasimatrix T ΦV) := by
      rw [mapQuasimatrix_mem_tangentSubmodule, ← mapQuasimatrix_mem_tangentSubmodule V.subtypeₗᵢ,
        hΦeq, hv₂eq]
      exact hv₂
    have hn₁T : ‖mapQuasimatrix T v₁V‖ < Real.pi := by
      rw [norm_mapQuasimatrix, ← norm_mapQuasimatrix V.subtypeₗᵢ v₁V, hv₁eq]; exact hn₁
    have hn₂T : ‖mapQuasimatrix T v₂V‖ < Real.pi := by
      rw [norm_mapQuasimatrix, ← norm_mapQuasimatrix V.subtypeₗᵢ v₂V, hv₂eq]; exact hn₂
    have hexpT : hilbertStiefelExp (mapQuasimatrix T ΦV) (mapQuasimatrix T v₁V) =
        hilbertStiefelExp (mapQuasimatrix T ΦV) (mapQuasimatrix T v₂V) := by
      rw [hilbertStiefelExp_mapQuasimatrix, hilbertStiefelExp_mapQuasimatrix]
      have hVexp : hilbertStiefelExp ΦV v₁V = hilbertStiefelExp ΦV v₂V :=
        (mapQuasimatrixLI (K := K) V.subtypeₗᵢ).injective (by
          change mapQuasimatrix V.subtypeₗᵢ (hilbertStiefelExp ΦV v₁V) =
            mapQuasimatrix V.subtypeₗᵢ (hilbertStiefelExp ΦV v₂V)
          rw [← hilbertStiefelExp_mapQuasimatrix, ← hilbertStiefelExp_mapQuasimatrix,
            hΦeq, hv₁eq, hv₂eq, hexp])
      rw [hVexp]
    have hTv_eq' := ((hfin (3 * K) (by omega)).1.2 _ hTΦ').1 _ hTv₁' _ hTv₂' hn₁T hn₂T hexpT
    have hvV_eq : v₁V = v₂V := (mapQuasimatrixLI (K := K) T).injective hTv_eq'
    rw [← hv₁eq, ← hv₂eq, hvV_eq]

/-- **Harms–Mennucci Infinite-to-Finite Injectivity Radius Theorem**: For every real inner product
space $E$ and every positive frame rank $K \ge 1$ with
$(2K : \mathrm{Cardinal}) \le \mathrm{Module.rank}\ \mathbb{R}\ E$, if
`FiniteDimStiefelInjectivityRadiusHypothesis K` holds, then the intrinsic Riemannian injectivity
radius of $S_K(E)$ equals $\pi$. -/
theorem isInjectivityRadius_hilbertStiefel_pi_of_hypothesis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (hK : 1 ≤ K)
    (hrank : (2 * K : Cardinal) ≤ Module.rank ℝ E)
    (hfin : FiniteDimStiefelInjectivityRadiusHypothesis K) :
    IsInjectivityRadius E K Real.pi := by
  have : NeZero K := ⟨by omega⟩
  refine ⟨⟨Real.pi_pos.le, fun Φ hΦ ↦ ⟨fun v₁ hv₁ v₂ hv₂ hn₁ hn₂ hexp ↦
    exp_injOn_ball_pi_of_hypothesis hfin hΦ hv₁ hv₂ hn₁ hn₂ hexp,
    fun Ψ hΨ hn ↦ le_antisymm (stiefelDist_exp_le hΦ hΨ)
      (norm_le_stiefelDist_exp_of_hypothesis hfin hΦ hΨ hn),
    fun Ψ hΨ hn v hv_tan hfd ↦ ?_⟩⟩, fun R hR ↦ ?_⟩
  · let V : Submodule ℝ E := Submodule.span ℝ (Set.range (⇑Φ) ∪ Set.range (⇑Ψ) ∪ Set.range (⇑v))
    have hfinV : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ
      (((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _))
    have hrankV : Module.finrank ℝ V ≤ 3 * K := by
      have hfin_set : (Set.range (⇑Φ) ∪ Set.range (⇑Ψ) ∪ Set.range (⇑v)).Finite :=
        ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)
      have hrange_le : ∀ w : PiLp 2 (fun _ : Fin K ↦ E), (Set.range (⇑w)).ncard ≤ K := fun w ↦ by
        rw [← Set.image_univ]
        simpa only [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] using
          Set.ncard_image_le (f := (⇑w)) Set.finite_univ
      have hfin_le : Module.finrank ℝ V ≤
          (Set.range (⇑Φ) ∪ Set.range (⇑Ψ) ∪ Set.range (⇑v)).ncard :=
        finrank_span_le_ncard (R := ℝ) _ hfin_set
      have := Set.ncard_union_le (Set.range (⇑Φ) ∪ Set.range (⇑Ψ)) (Set.range (⇑v))
      have := Set.ncard_union_le (Set.range (⇑Φ)) (Set.range (⇑Ψ))
      have := hrange_le Φ; have := hrange_le Ψ; have := hrange_le v; omega
    let T : V →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (3 * K)) :=
      (euclideanCastLE hrankV).comp (stdOrthonormalBasis ℝ V).repr.toLinearIsometry
    let ΦV : PiLp 2 (fun _ : Fin K ↦ V) := WithLp.toLp 2 fun k ↦
      ⟨Φ k, Submodule.subset_span (Or.inl (Or.inl ⟨k, rfl⟩))⟩
    let ΨV : PiLp 2 (fun _ : Fin K ↦ V) := WithLp.toLp 2 fun k ↦
      ⟨Ψ k, Submodule.subset_span (Or.inl (Or.inr ⟨k, rfl⟩))⟩
    let vV : PiLp 2 (fun _ : Fin K ↦ V) := WithLp.toLp 2 fun k ↦
      ⟨v k, Submodule.subset_span (Or.inr ⟨k, rfl⟩)⟩
    have hΦeq : mapQuasimatrix V.subtypeₗᵢ ΦV = Φ := by ext k; rfl
    have hΨeq : mapQuasimatrix V.subtypeₗᵢ ΨV = Ψ := by ext k; rfl
    have hveq : mapQuasimatrix V.subtypeₗᵢ vV = v := by ext k; rfl
    have hTΦ : mapQuasimatrix T ΦV ∈ stiefelSet (EuclideanSpace ℝ (Fin (3 * K))) K := by
      rw [mapQuasimatrix_mem_stiefelSet, ← mapQuasimatrix_mem_stiefelSet V.subtypeₗᵢ, hΦeq]
      exact hΦ
    have hTΨ : mapQuasimatrix T ΨV ∈
        tangentSubmodule (EuclideanSpace ℝ (Fin (3 * K))) K (mapQuasimatrix T ΦV) := by
      rw [mapQuasimatrix_mem_tangentSubmodule, ← mapQuasimatrix_mem_tangentSubmodule V.subtypeₗᵢ,
        hΦeq, hΨeq]
      exact hΨ
    have hTv : mapQuasimatrix T vV ∈
        tangentSubmodule (EuclideanSpace ℝ (Fin (3 * K))) K (mapQuasimatrix T ΦV) := by
      rw [mapQuasimatrix_mem_tangentSubmodule, ← mapQuasimatrix_mem_tangentSubmodule V.subtypeₗᵢ,
        hΦeq, hveq]
      exact hv_tan
    have hnT : ‖mapQuasimatrix T ΨV‖ < Real.pi := by
      rw [norm_mapQuasimatrix, ← norm_mapQuasimatrix V.subtypeₗᵢ ΨV, hΨeq]; exact hn
    have hfdT : fderiv ℝ (hilbertStiefelExp (mapQuasimatrix T ΦV))
        (mapQuasimatrix T ΨV) (mapQuasimatrix T vV) = 0 := by
      rw [fderiv_hilbertStiefelExp_mapQuasimatrix]
      have hfdV : fderiv ℝ (hilbertStiefelExp ΦV) ΨV vV = 0 :=
        (mapQuasimatrixLI (K := K) V.subtypeₗᵢ).injective (by
          change mapQuasimatrix V.subtypeₗᵢ (fderiv ℝ (hilbertStiefelExp ΦV) ΨV vV) =
            mapQuasimatrix V.subtypeₗᵢ 0
          rw [← fderiv_hilbertStiefelExp_mapQuasimatrix, mapQuasimatrix_zero,
            hΦeq, hΨeq, hveq, hfd])
      rw [hfdV, mapQuasimatrix_zero]
    have hTv0 := ((hfin (3 * K) (by omega)).1.2 _ hTΦ).2.2 _ hTΨ hnT _ hTv hfdT
    have hvV0 : vV = 0 :=
      (mapQuasimatrixLI (K := K) T).injective (hTv0.trans (mapQuasimatrix_zero T).symm)
    rw [← hveq, hvV0, mapQuasimatrix_zero]
  · refine not_lt.mp fun hpi_lt ↦
      not_isNormalBallRadius_of_pi_lt K ?_ hpi_lt hR
    have hle : ((K + 1 : ℕ) : Cardinal) ≤ (2 * K : Cardinal) := by
      exact_mod_cast (by omega : K + 1 ≤ 2 * K)
    simpa only [Nat.cast_add, Nat.cast_one] using hle.trans hrank

/-- **Geodesic Midpoint Reflection Non-Loop Lemma**: On $S_K(E)$, a non-trivial geodesic starting
at $\Phi \in S_K(E)$ with initial velocity $v \in T_\Phi S_K(E)$ and $0 < \|v\|_{E^K} \le \pi$
cannot return to $\Phi$ at time $t = 1$ ($\exp_\Phi(v) \ne \Phi$). -/
theorem hilbertStiefelExp_ne_self_of_pos_of_le_pi_of_hypothesis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (hfin : FiniteDimStiefelInjectivityRadiusHypothesis K)
    {Φ v : PiLp 2 (fun _ : Fin K ↦ E)} (hΦ : Φ ∈ stiefelSet E K)
    (hv : v ∈ tangentSubmodule E K Φ) (hpos : 0 < ‖v‖) (hle : ‖v‖ ≤ Real.pi)
    (hexp : hilbertStiefelExp Φ v = Φ) :
    False := by
  let γ := hilbertStiefelExpCurve Φ v
  let v₁ := -hilbertStiefelExpVel Φ v 1
  have hγ1 : γ 1 = Φ := (hilbertStiefelExp_def Φ v).symm.trans hexp
  have hv₁_mem : v₁ ∈ tangentSubmodule E K Φ := by
    rw [← hγ1]
    exact (tangentSubmodule E K (γ 1)).neg_mem (hilbertStiefelExpVel_mem_tangent hΦ hv 1)
  have hv₁_norm : ‖v₁‖ = ‖v‖ := by
    rw [norm_neg]; exact norm_hilbertStiefelExpVel hΦ hv 1
  have hrev : ∀ s : ℝ, hilbertStiefelExpCurve Φ v₁ s = γ (1 - s) := fun s ↦ by
    have h1 := hilbertStiefelExpCurve_neg_vel Φ (hilbertStiefelExpVel Φ v 1) s
    have h2 := hilbertStiefelExpCurve_add hΦ hv 1 (-s)
    rw [hilbertStiefelExp_def] at hexp
    change hilbertStiefelExpCurve Φ v 1 = Φ at hexp
    rw [hexp] at h2
    have h3 : hilbertStiefelExpCurve Φ (-hilbertStiefelExpVel Φ v 1) s =
        hilbertStiefelExpCurve Φ v (1 + -s) := h1.trans h2
    simpa only [v₁, γ, sub_eq_add_neg] using h3
  have hmid_exp : hilbertStiefelExp Φ ((2⁻¹ : ℝ) • v) =
      hilbertStiefelExp Φ ((2⁻¹ : ℝ) • v₁) := by
    rw [hilbertStiefelExp_smul_eq_curve, hilbertStiefelExp_smul_eq_curve, hrev]
    congr 1; norm_num
  have hhalf_norm1 : ‖(2⁻¹ : ℝ) • v‖ < Real.pi := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [Real.pi_pos]
  have hhalf_norm2 : ‖(2⁻¹ : ℝ) • v₁‖ < Real.pi := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hv₁_norm]; linarith [Real.pi_pos]
  have hveq : v = v₁ := by
    have h := exp_injOn_ball_pi_of_hypothesis hfin hΦ ((tangentSubmodule E K Φ).smul_mem 2⁻¹ hv)
      ((tangentSubmodule E K Φ).smul_mem 2⁻¹ hv₁_mem) hhalf_norm1 hhalf_norm2 hmid_exp
    have h2 := congrArg ((2 : ℝ) • ·) h
    simpa only [smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul] using h2
  have hsym_curve : ∀ s : ℝ, γ s = γ (1 - s) := fun s ↦ by
    calc γ s = hilbertStiefelExpCurve Φ v s := rfl
      _ = hilbertStiefelExpCurve Φ v₁ s := by rw [hveq]
      _ = γ (1 - s) := hrev s
  have hd1 : HasDerivAt γ (hilbertStiefelExpVel Φ v (2⁻¹ : ℝ)) (2⁻¹ : ℝ) :=
    hasDerivAt_hilbertStiefelExpCurve Φ v (2⁻¹ : ℝ)
  have hd2 : HasDerivAt (fun s : ℝ ↦ γ (1 - s))
      (-hilbertStiefelExpVel Φ v (1 - (2⁻¹ : ℝ))) (2⁻¹ : ℝ) := by
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1 : ℝ) (2⁻¹ : ℝ) :=
      (hasDerivAt_id (2⁻¹ : ℝ)).const_sub (1 : ℝ)
    have hd : HasDerivAt (fun s : ℝ ↦ γ (1 - s))
        ((-1 : ℝ) • hilbertStiefelExpVel Φ v (1 - (2⁻¹ : ℝ))) (2⁻¹ : ℝ) :=
      (hasDerivAt_hilbertStiefelExpCurve Φ v (1 - (2⁻¹ : ℝ))).scomp (2⁻¹ : ℝ) hsub
    simpa only [neg_one_smul] using hd
  have heq_curve : γ = fun s : ℝ ↦ γ (1 - s) := funext hsym_curve
  have hvel_neg : hilbertStiefelExpVel Φ v (2⁻¹ : ℝ) =
      -hilbertStiefelExpVel Φ v (2⁻¹ : ℝ) := by
    have hnorm_half : (1 : ℝ) - 2⁻¹ = 2⁻¹ := by norm_num
    rw [hnorm_half] at hd2; rw [← heq_curve] at hd2; exact hd1.unique hd2
  have hvel_zero : hilbertStiefelExpVel Φ v (2⁻¹ : ℝ) = 0 := by
    have h2 : (2 : ℝ) • hilbertStiefelExpVel Φ v (2⁻¹ : ℝ) = 0 := by
      calc (2 : ℝ) • hilbertStiefelExpVel Φ v (2⁻¹ : ℝ)
          = hilbertStiefelExpVel Φ v (2⁻¹ : ℝ) + hilbertStiefelExpVel Φ v (2⁻¹ : ℝ) := two_smul _ _
        _ = hilbertStiefelExpVel Φ v (2⁻¹ : ℝ) + -hilbertStiefelExpVel Φ v (2⁻¹ : ℝ) := by
            rw [← hvel_neg]
        _ = 0 := add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hnorm0 : ‖v‖ = 0 := by
    rw [← norm_hilbertStiefelExpVel hΦ hv (2⁻¹ : ℝ), hvel_zero, norm_zero]
  linarith

end HarmsMennucciReduction

/-! ### 3. Uniform Cubic Tangent-Projection Error on Normal Balls of Radius $\pi$ -/

section CubicTangentProjectionError

private lemma cubic_tangentProj_small (E₀ : Type) [NormedAddCommGroup E₀]
    [InnerProductSpace ℝ E₀] {K : ℕ} (Φ₀ : PiLp 2 (fun _ : Fin K ↦ E₀))
    (hΦ₀ : Φ₀ ∈ stiefelSet E₀ K) :
    ∃ δ > 0, ∃ C₂ > 0, ∀ w ∈ tangentSubmodule E₀ K Φ₀, ‖w‖ < δ →
      ‖w - tangentProjCLM Φ₀ (hilbertStiefelExp Φ₀ w - Φ₀)‖ ≤
        (8 * C₂) * ‖hilbertStiefelExp Φ₀ w - Φ₀‖ ^ 3 := by
  let f : PiLp 2 (fun _ : Fin K ↦ E₀) → PiLp 2 (fun _ : Fin K ↦ E₀) :=
    fun w ↦ hilbertStiefelExp Φ₀ w - Φ₀
  let rem : PiLp 2 (fun _ : Fin K ↦ E₀) → PiLp 2 (fun _ : Fin K ↦ E₀) := fun w ↦
    f w - f 0 - fderiv ℝ f 0 (w - 0) -
      (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ f) 0 (w - 0) (w - 0)
  have hf_sm : ContDiffAt ℝ 3 f 0 :=
    ((contDiff_hilbertStiefelExp_right Φ₀).sub contDiff_const).contDiffAt
  have hT : rem =O[𝓝 (0 : PiLp 2 (fun _ : Fin K ↦ E₀))] fun w ↦ ‖w‖ ^ 3 := by
    simpa only [rem, sub_zero] using hf_sm.isBigO_sub_taylor_two
  have hf0 : f 0 = 0 := by simp [f]
  have hfd0 : fderiv ℝ f 0 = ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin K ↦ E₀)) :=
    ((hasFDerivAt_hilbertStiefelExp_zero Φ₀).sub_const Φ₀).fderiv
  have hfd_eq : fderiv ℝ f = fderiv ℝ (hilbertStiefelExp Φ₀) :=
    funext fun y ↦
      (((contDiff_hilbertStiefelExp_right (n := ∞) Φ₀).differentiable
        (by simp) y).hasFDerivAt.sub_const Φ₀).fderiv
  have hrem_eq : ∀ w : PiLp 2 (fun _ : Fin K ↦ E₀),
      rem w = f w - w - (2⁻¹ : ℝ) • (-rightMatMul Φ₀ (outerProd w w)) := fun w ↦ by
    simp only [rem, hf0, sub_zero, hfd0, ContinuousLinearMap.id_apply, hfd_eq]
    rw [secondDeriv_hilbertStiefelExp_zero Φ₀ w]
  have hproj_rem : ∀ w ∈ tangentSubmodule E₀ K Φ₀,
      tangentProjCLM Φ₀ (rem w) = tangentProjCLM Φ₀ (f w) - w := fun w hw ↦ by
    rw [hrem_eq w, map_sub, map_sub, map_smul, tangentProjCLM_eq_self_of_mem hw,
      ← secondDeriv_hilbertStiefelExp_zero, tangentProjCLM_secondDeriv_hilbertStiefelExp_zero hΦ₀,
      smul_zero, sub_zero]
  obtain ⟨C₁, hbig_ev⟩ := Asymptotics.isBigO_iff.mp hT
  obtain ⟨s, hbig, hopen_s, hs⟩ := eventually_nhds_iff.mp hbig_ev
  let C₂ : ℝ := max C₁ 1
  have hC₂ : 0 < C₂ := by positivity
  obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.mp hopen_s 0 hs
  let δ : ℝ := min (min r₁ (2⁻¹ : ℝ)) (4⁻¹ / C₂)
  have hδ_pos : 0 < δ := lt_min (lt_min hr₁ (by norm_num)) (div_pos (by norm_num) hC₂)
  refine ⟨δ, hδ_pos, C₂, hC₂, fun w hw hw_lt ↦ ?_⟩
  have hw_r₁ : ‖w‖ < r₁ := lt_of_lt_of_le hw_lt ((min_le_left _ _).trans (min_le_left _ _))
  have hw_half : ‖w‖ ≤ (2⁻¹ : ℝ) :=
    le_of_lt (lt_of_lt_of_le hw_lt ((min_le_left _ _).trans (min_le_right _ _)))
  have hw_inv : C₂ * ‖w‖ ≤ (4⁻¹ : ℝ) := by
    have hlt : ‖w‖ < 4⁻¹ / C₂ := lt_of_lt_of_le hw_lt (min_le_right _ _)
    exact (lt_div_iff₀' hC₂).mp hlt |>.le
  have hrem_w : ‖rem w‖ ≤ C₂ * ‖w‖ ^ 3 := by
    have hm : w ∈ s := hball (by simpa [Metric.mem_ball] using hw_r₁)
    have hbw := hbig w hm
    have hnn : ‖‖w‖ ^ 3‖ = ‖w‖ ^ 3 := Real.norm_of_nonneg (by positivity)
    rw [hnn] at hbw
    exact hbw.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hquad_w : ‖(2⁻¹ : ℝ) • (-rightMatMul Φ₀ (outerProd w w))‖ ≤ (4⁻¹ : ℝ) * ‖w‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_neg,
      norm_rightMatMul_eq_frobenius_of_mem hΦ₀]
    calc (2⁻¹ : ℝ) * ‖outerProd w w‖
        ≤ (2⁻¹ : ℝ) * (‖w‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left (norm_outerProd_le w w) (by norm_num)
      _ = ((2⁻¹ : ℝ) * ‖w‖) * ‖w‖ := by ring
      _ ≤ ((2⁻¹ : ℝ) * (2⁻¹ : ℝ)) * ‖w‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hw_half (by norm_num)) (norm_nonneg w)
      _ = (4⁻¹ : ℝ) * ‖w‖ := by norm_num
  have hrem_lin : ‖rem w‖ ≤ (4⁻¹ : ℝ) * ‖w‖ := by
    have hw_le_one : ‖w‖ ≤ 1 := hw_half.trans (by norm_num)
    calc ‖rem w‖ ≤ C₂ * ‖w‖ ^ 3 := hrem_w
      _ = (C₂ * ‖w‖) * (‖w‖ * ‖w‖) := by ring
      _ ≤ (4⁻¹ : ℝ) * (1 * ‖w‖) := by
          refine mul_le_mul hw_inv ?_ (by positivity) (by norm_num)
          exact mul_le_mul_of_nonneg_right hw_le_one (norm_nonneg w)
      _ = (4⁻¹ : ℝ) * ‖w‖ := by ring
  have hw_eq : w = f w - (rem w + (2⁻¹ : ℝ) • (-rightMatMul Φ₀ (outerProd w w))) := by
    rw [hrem_eq w]; abel
  have hnorm_w_le : ‖w‖ ≤ ‖f w‖ + (4⁻¹ : ℝ) * ‖w‖ + (4⁻¹ : ℝ) * ‖w‖ := by
    have h1 : ‖w‖ ≤ ‖f w‖ + ‖rem w + (2⁻¹ : ℝ) • (-rightMatMul Φ₀ (outerProd w w))‖ := by
      conv_lhs => rw [hw_eq]
      exact norm_sub_le _ _
    have h2 : ‖rem w + (2⁻¹ : ℝ) • (-rightMatMul Φ₀ (outerProd w w))‖ ≤
        (4⁻¹ : ℝ) * ‖w‖ + (4⁻¹ : ℝ) * ‖w‖ :=
      (norm_add_le _ _).trans (add_le_add hrem_lin hquad_w)
    linarith only [h1, h2]
  have hw_le_two_f : ‖w‖ ≤ 2 * ‖f w‖ := by linarith only [hnorm_w_le]
  have herr_le : ‖w - tangentProjCLM Φ₀ (f w)‖ ≤ ‖rem w‖ := by
    rw [← norm_neg, neg_sub, ← hproj_rem w hw]
    exact norm_tangentProjCLM_le hΦ₀ (rem w)
  calc ‖w - tangentProjCLM Φ₀ (f w)‖ ≤ ‖rem w‖ := herr_le
    _ ≤ C₂ * ‖w‖ ^ 3 := hrem_w
    _ ≤ C₂ * (2 * ‖f w‖) ^ 3 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg w) hw_le_two_f 3) hC₂.le
    _ = (8 * C₂) * ‖f w‖ ^ 3 := by ring

private lemma cubic_tangentProj_error_ref (E₀ : Type) [NormedAddCommGroup E₀]
    [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    {K : ℕ} (hfin : FiniteDimStiefelInjectivityRadiusHypothesis K)
    (Φ₀ : PiLp 2 (fun _ : Fin K ↦ E₀)) (hΦ₀ : Φ₀ ∈ stiefelSet E₀ K) :
    ∃ C > 0, ∀ w ∈ tangentSubmodule E₀ K Φ₀, ‖w‖ ≤ Real.pi →
      ‖w - tangentProjCLM Φ₀ (hilbertStiefelExp Φ₀ w - Φ₀)‖ ≤
        C * ‖hilbertStiefelExp Φ₀ w - Φ₀‖ ^ 3 := by
  obtain ⟨δ, hδ_pos, C₂, hC₂, hsmall⟩ := cubic_tangentProj_small E₀ Φ₀ hΦ₀
  let f : PiLp 2 (fun _ : Fin K ↦ E₀) → PiLp 2 (fun _ : Fin K ↦ E₀) :=
    fun w ↦ hilbertStiefelExp Φ₀ w - Φ₀
  let A : Set (PiLp 2 (fun _ : Fin K ↦ E₀)) :=
    Metric.closedBall 0 Real.pi ∩
      ((tangentSubmodule E₀ K Φ₀ : Set _) ∩ {w | δ ≤ ‖w‖})
  by_cases hA : A.Nonempty
  · have hA_compact : IsCompact A := by
      refine IsCompact.of_isClosed_subset (isCompact_closedBall _ Real.pi) ?_
        Set.inter_subset_left
      exact Metric.isClosed_closedBall.inter
        ((isClosed_tangentSubmodule Φ₀).inter (isClosed_Ici.preimage continuous_norm))
    have hf_norm_cont : Continuous (fun w : PiLp 2 (fun _ : Fin K ↦ E₀) ↦ ‖f w‖) :=
      ((contDiff_hilbertStiefelExp_right (n := 1) Φ₀).continuous.sub continuous_const).norm
    obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := hA_compact.exists_isMinOn hA hf_norm_cont.continuousOn
    have hm_pos : 0 < ‖f w₀‖ := by
      by_contra hm_le; push Not at hm_le
      have hm0 : ‖f w₀‖ = 0 := le_antisymm hm_le (norm_nonneg _)
      have hexp0 : hilbertStiefelExp Φ₀ w₀ = Φ₀ := sub_eq_zero.mp (norm_eq_zero.mp hm0)
      rcases hw₀_mem with ⟨hw₀_ball, hw₀_tan, hw₀_ge⟩
      have hw₀_pi : ‖w₀‖ ≤ Real.pi := by simpa [Metric.mem_closedBall] using hw₀_ball
      exact hilbertStiefelExp_ne_self_of_pos_of_le_pi_of_hypothesis hfin hΦ₀ hw₀_tan
        (lt_of_lt_of_le hδ_pos hw₀_ge) hw₀_pi hexp0
    let C₃ : ℝ := (Real.pi + 2 * Real.sqrt K) / ‖f w₀‖ ^ 3 + 1
    have hC₃ : 0 < C₃ := by positivity
    refine ⟨max (8 * C₂) C₃, lt_max_of_lt_right hC₃, fun w hw hw_le ↦ ?_⟩
    by_cases hlt : ‖w‖ < δ
    · exact (hsmall w hw hlt).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · push Not at hlt
      have hwA : w ∈ A := ⟨by simpa [Metric.mem_closedBall] using hw_le, hw, hlt⟩
      have hmin_w : ‖f w₀‖ ≤ ‖f w‖ := hw₀_min hwA
      have hf_le : ‖f w‖ ≤ 2 * Real.sqrt K := by
        have hexp_mem := hilbertStiefelExp_mem hΦ₀ hw
        calc ‖hilbertStiefelExp Φ₀ w - Φ₀‖
            ≤ ‖hilbertStiefelExp Φ₀ w‖ + ‖Φ₀‖ := norm_sub_le _ _
          _ = Real.sqrt K + Real.sqrt K := by
              rw [norm_of_mem_stiefelSet hexp_mem, norm_of_mem_stiefelSet hΦ₀]
          _ = 2 * Real.sqrt K := by ring
      have herr_w : ‖w - tangentProjCLM Φ₀ (f w)‖ ≤ Real.pi + 2 * Real.sqrt K := by
        calc ‖w - tangentProjCLM Φ₀ (f w)‖
            ≤ ‖w‖ + ‖tangentProjCLM Φ₀ (f w)‖ := norm_sub_le _ _
          _ ≤ ‖w‖ + ‖f w‖ := add_le_add_right (norm_tangentProjCLM_le hΦ₀ (f w)) _
          _ ≤ Real.pi + 2 * Real.sqrt K := add_le_add hw_le hf_le
      have hpow_pos : 0 < ‖f w₀‖ ^ 3 := pow_pos hm_pos 3
      have hpow_le : ‖f w₀‖ ^ 3 ≤ ‖f w‖ ^ 3 := pow_le_pow_left₀ hm_pos.le hmin_w 3
      have hfrac : Real.pi + 2 * Real.sqrt K ≤
          (Real.pi + 2 * Real.sqrt K) / ‖f w₀‖ ^ 3 * ‖f w‖ ^ 3 := by
        have hratio : 1 ≤ ‖f w‖ ^ 3 / ‖f w₀‖ ^ 3 := (one_le_div hpow_pos).mpr hpow_le
        calc Real.pi + 2 * Real.sqrt K
            = (Real.pi + 2 * Real.sqrt K) * 1 := (mul_one _).symm
          _ ≤ (Real.pi + 2 * Real.sqrt K) * (‖f w‖ ^ 3 / ‖f w₀‖ ^ 3) :=
              mul_le_mul_of_nonneg_left hratio (by positivity)
          _ = (Real.pi + 2 * Real.sqrt K) / ‖f w₀‖ ^ 3 * ‖f w‖ ^ 3 := by ring
      have hC₃_le : Real.pi + 2 * Real.sqrt K ≤ C₃ * ‖f w‖ ^ 3 :=
        hfrac.trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right zero_le_one) (by positivity))
      exact herr_w.trans (hC₃_le.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  · refine ⟨8 * C₂, by positivity, fun w hw hw_le ↦ ?_⟩
    have hlt : ‖w‖ < δ := by
      by_contra hge
      push Not at hge
      exact hA ⟨w, by simpa [Metric.mem_closedBall] using hw_le, hw, hge⟩
    exact hsmall w hw hlt

/-- **Uniform Cubic Tangent-Projection Error on Normal Balls of Radius $\pi$**: For every real
inner product space $E$, every rank $K$ satisfying `FiniteDimStiefelInjectivityRadiusHypothesis K`,
and every basepoint $\Phi \in S_K(E)$, there exists a constant $C > 0$ such that for all tangent
vectors $v \in T_\Phi S_K(E)$ with $\|v\|_{E^K} < \pi$,
$$\|v - P_\Phi(\exp_\Phi(v) - \Phi)\|_{E^K} \le C \, \|\exp_\Phi(v) - \Phi\|_{E^K}^3.$$ -/
theorem cubic_tangentProj_error_of_hypothesis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (hfin : FiniteDimStiefelInjectivityRadiusHypothesis K)
    {Φ : PiLp 2 (fun _ : Fin K ↦ E)} (hΦ : Φ ∈ stiefelSet E K) :
    ∃ C > 0, ∀ v ∈ tangentSubmodule E K Φ, ‖v‖ < Real.pi →
      ‖v - tangentProjCLM Φ (hilbertStiefelExp Φ v - Φ)‖ ≤
        C * ‖hilbertStiefelExp Φ v - Φ‖ ^ 3 := by
  by_cases hK : K = 0
  · subst hK
    refine ⟨1, one_pos, fun v _ _ ↦ ?_⟩
    have hv0 : v = 0 := by ext k; exact Fin.elim0 k
    simp [hv0]
  · let E₀ := EuclideanSpace ℝ (Fin (2 * K))
    let Φ₀ : PiLp 2 (fun _ : Fin K ↦ E₀) :=
      WithLp.toLp 2 fun j : Fin K ↦ EuclideanSpace.basisFun (Fin (2 * K)) ℝ ⟨j.val, by omega⟩
    have hΦ₀ : Φ₀ ∈ stiefelSet E₀ K := by
      rw [mem_stiefelSet_iff]
      ext i j
      simp only [outerProd_apply, Φ₀]
      rw [orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin (2 * K)) ℝ).orthonormal]
      simp [Fin.ext_iff, Matrix.one_apply]
    obtain ⟨C, hC, hbound⟩ := cubic_tangentProj_error_ref E₀ hfin Φ₀ hΦ₀
    refine ⟨C, hC, fun v hv hv_lt ↦ ?_⟩
    obtain ⟨Φ₁, v₁, hOO₁, hOO₂, _, hnorm_v, hnorm_f, hnorm_err⟩ :=
      exists_subspace_isometry_to_euclidean Φ v
    have hΦ₁ : Φ₁ ∈ stiefelSet E₀ K := by
      rw [mem_stiefelSet_iff, hOO₁]; exact mem_stiefelSet_iff.mp hΦ
    have hv₁ : v₁ ∈ tangentSubmodule E₀ K Φ₁ := by
      rw [mem_tangentSubmodule_iff, ← transpose_outerProd, hOO₂, transpose_outerProd]
      exact (mem_tangentSubmodule_iff (Φ := Φ) (Ψ := v)).mp hv
    let u : Fin (2 * K) → E₀ := fun i ↦ if hi : i.val < K then Φ₁ ⟨i.val, hi⟩ else 0
    let s : Set (Fin (2 * K)) := {i : Fin (2 * K) | i.val < K}
    have hu_orth : Orthonormal ℝ (s.domRestrict u) := by
      have horth₁ := mem_stiefelSet_iff.mp hΦ₁
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      have hi' : i.val < K := hi
      have hj' : j.val < K := hj
      have hij := congrFun (congrFun horth₁ ⟨i.val, hi'⟩) ⟨j.val, hj'⟩
      simpa [u, dite_eq_left hi', dite_eq_left hj', outerProd_apply, Fin.ext_iff,
        Matrix.one_apply] using hij
    have hcard : Module.finrank ℝ E₀ = Fintype.card (Fin (2 * K)) := by simp [E₀]
    obtain ⟨b, hb⟩ := hu_orth.exists_orthonormalBasis_extension_of_card_eq hcard
    let U : E₀ →ₗᵢ[ℝ] E₀ :=
      (b.equiv (EuclideanSpace.basisFun (Fin (2 * K)) ℝ) (Equiv.refl _)).toLinearIsometry
    have hUΦ : mapQuasimatrix U Φ₁ = Φ₀ := by
      ext j : 1
      let idx : Fin (2 * K) := ⟨j.val, by omega⟩
      have hj_mem : idx ∈ s := by simp [s, idx]
      have hbj : b idx = Φ₁ j := by simpa [u, idx] using hb idx hj_mem
      simp only [mapQuasimatrix_apply, Φ₀, U, LinearIsometryEquiv.coe_toLinearIsometry]
      rw [← hbj]
      exact b.equiv_apply_basis (EuclideanSpace.basisFun (Fin (2 * K)) ℝ) (Equiv.refl _) idx
    let w := mapQuasimatrix U v₁
    have hw_tan : w ∈ tangentSubmodule E₀ K Φ₀ := by
      rw [← hUΦ]; exact (mapQuasimatrix_mem_tangentSubmodule U Φ₁ v₁).mpr hv₁
    have hw_norm : ‖w‖ = ‖v‖ := by rw [norm_mapQuasimatrix, hnorm_v]
    have hexp_U : mapQuasimatrix U (hilbertStiefelExp Φ₁ v₁) = hilbertStiefelExp Φ₀ w := by
      rw [← hUΦ, ← hilbertStiefelExp_mapQuasimatrix]
    have hf_norm : ‖hilbertStiefelExp Φ₀ w - Φ₀‖ = ‖hilbertStiefelExp Φ v - Φ‖ := by
      rw [← hexp_U, ← hUΦ, ← hnorm_f,
        ← norm_mapQuasimatrix U (hilbertStiefelExp Φ₁ v₁ - Φ₁)]
      congr 1; ext k; simp [mapQuasimatrix_apply]
    have herr_norm : ‖w - tangentProjCLM Φ₀ (hilbertStiefelExp Φ₀ w - Φ₀)‖ =
        ‖v - tangentProjCLM Φ (hilbertStiefelExp Φ v - Φ)‖ := by
      rw [← hexp_U, ← hUΦ, ← hnorm_err]
      have hsub1 : mapQuasimatrix U (hilbertStiefelExp Φ₁ v₁) - mapQuasimatrix U Φ₁ =
          mapQuasimatrix U (hilbertStiefelExp Φ₁ v₁ - Φ₁) := by
        ext k; simp [mapQuasimatrix_apply]
      rw [hsub1, tangentProjCLM_mapQuasimatrix]
      have hsub2 : mapQuasimatrix U v₁ -
          mapQuasimatrix U (tangentProjCLM Φ₁ (hilbertStiefelExp Φ₁ v₁ - Φ₁)) =
          mapQuasimatrix U (v₁ - tangentProjCLM Φ₁ (hilbertStiefelExp Φ₁ v₁ - Φ₁)) := by
        ext k; simp [mapQuasimatrix_apply]
      rw [hsub2, norm_mapQuasimatrix]
    rw [← herr_norm, ← hf_norm]
    exact hbound w hw_tan (hw_norm.symm ▸ hv_lt).le

/-- **Unconditional Rank-1 Cubic Tangent-Projection Error**: For every real inner product space
$E$ and every unit vector $\Phi \in S_1(E)$, there exists $C > 0$ such that
$$\|v - P_\Phi(\exp_\Phi(v) - \Phi)\|_{E^1} \le C \, \|\exp_\Phi(v) - \Phi\|_{E^1}^3$$
for all $v \in T_\Phi S_1(E)$ with $\|v\|_{E^1} < \pi$. -/
theorem cubic_tangentProj_error_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Φ : PiLp 2 (fun _ : Fin 1 ↦ E)} (hΦ : Φ ∈ stiefelSet E 1) :
    ∃ C > 0, ∀ v ∈ tangentSubmodule E 1 Φ, ‖v‖ < Real.pi →
      ‖v - tangentProjCLM Φ (hilbertStiefelExp Φ v - Φ)‖ ≤
        C * ‖hilbertStiefelExp Φ v - Φ‖ ^ 3 :=
  cubic_tangentProj_error_of_hypothesis finiteDimStiefelInjectivityRadiusHypothesis_one hΦ

end CubicTangentProjectionError

end HilbertStiefel
