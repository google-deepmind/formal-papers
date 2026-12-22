/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.NearestPoint
public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import PaperLib.Optimization.VariationalAnalysis.ProxRegularity
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Geometry.Euclidean.FedererReach
import PaperLib.Optimization.VariationalAnalysis.LimitingSumRule
import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Embedded Submanifolds and Prox-Regular Sets

Embedded $C^m$ submanifolds via local submersion charts, bilateral normal-space representations,
and prox-regular sets in real inner product spaces, including the quadratic normal-inequality
characterization, $C^2$-submanifold prox-regularity, the Poliquin–Rockafellar–Thibault /
Hare–Lewis local single-valuedness characterization of metric projections, and planar witnesses:

1. **Proximal-to-Fréchet normal inclusion**: `u - p ∈ innerFrechetNormalCone S p` whenever
   `p ∈ nearestPts S u`.
2. **Embedded $C^m$ submanifolds (`IsSubmanifoldAround`)**: local submersion charts, order
   monotonicity, `WithLp 2` products, and bilateral normal-space identity
   `innerFrechetNormalCone M z = innerLimitingNormalCone M z = range (fderiv ℝ Ψ z)†` on complete
   real inner product spaces for `1 ≤ m`.
3. **Prox-regular sets (`IsProxRegularSetAt`)**: local closedness, equivalence with the uniform
   quadratic limiting-normal inequality on locally closed and closed sets, and prox-regularity of
   embedded $C^2$ submanifolds.
4. **Single-valued metric projections**: local Lipschitz metric projection and proximal-normal
   characterization `IsProxRegularSetAt.exists_proxNormal_nhds` (without global closedness),
   closed-set equivalence `isProxRegularSetAt_iff_eventually_subsingleton_nearestPts`, and
   concrete positive (unit circle) and negative (union of coordinate axes) planar witnesses.

## Main declarations

- `VariationalAnalysis.sub_mem_innerFrechetNormalCone_of_mem_nearestPts`.
- `VariationalAnalysis.IsSubmanifoldAround`, `VariationalAnalysis.IsSubmanifoldAround.mono`,
  `VariationalAnalysis.IsSubmanifoldAround.prod`,
  `VariationalAnalysis.innerLimitingNormalCone_eq_range_adjoint_of_isOpen`,
  `VariationalAnalysis.IsSubmanifoldAround.innerFrechetNormalCone_eq_innerLimitingNormalCone`,
  `VariationalAnalysis.IsSubmanifoldAround.innerLimitingNormalCone_eq_range_adjoint`.
- `VariationalAnalysis.IsProxRegularSetAt`,
  `VariationalAnalysis.IsProxRegularSetAt.isLocallyClosed`,
  `VariationalAnalysis.isProxRegularSetAt_iff_normal_ineq_of_isLocallyClosed`,
  `VariationalAnalysis.isProxRegularSetAt_iff_normal_ineq`,
  `VariationalAnalysis.IsSubmanifoldAround.isProxRegularSetAt`.
- `VariationalAnalysis.IsProxRegularSetAt.exists_proxNormal_nhds`,
  `VariationalAnalysis.isProxRegularSetAt_iff_eventually_subsingleton_nearestPts`.
- `VariationalAnalysis.isProxRegularSetAt_unitCircle_e0`,
  `VariationalAnalysis.not_isProxRegularSetAt_nonconvexCorner_zero`.

## Source correspondence

- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer, 1998.
- R. A. Poliquin, R. T. Rockafellar, and L. Thibault, *Local differentiability of distance
  functions*, Trans. Amer. Math. Soc. 352(11) (2000), 5231–5249.
- W. L. Hare and A. S. Lewis, *Identifying active constraints via partial smoothness and
  prox-regularity*, J. Convex Anal. 11(2) (2004), 251–266.

## References

* Min Tao, Xiao-Ping Zhang, Zi-Hao Xia, *On Partly Smoothness, Activity Identification and
  Faster Algorithms of $L_1$ over $L_2$ Minimization*, arXiv:2401.15405 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set
open scoped Topology NNReal Pointwise InnerProductSpace ContDiff

namespace VariationalAnalysis

/-! ### Private Helpers -/

private lemma toDual_eq_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (g : H) : InnerProductSpace.toDual ℝ H g = innerSL ℝ g := by
  ext v; rfl

private lemma innerSL_toDual_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (ξ : H →L[ℝ] ℝ) :
    innerSL ℝ ((InnerProductSpace.toDual ℝ H).symm ξ) = ξ := by
  rw [← toDual_eq_innerSL, LinearIsometryEquiv.apply_symm_apply]

private lemma norm_sub_sub_fderiv_le_of_lipschitzOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} {S : Set E}
    (hS : Convex ℝ S) {L : ℝ} (hdiff : ∀ z ∈ S, HasFDerivAt G (fderiv ℝ G z) z)
    (hlip : ∀ y ∈ S, ∀ z ∈ S, ‖fderiv ℝ G y - fderiv ℝ G z‖ ≤ L * ‖y - z‖)
    {x x' : E} (hx : x ∈ S) (hx' : x' ∈ S) :
    ‖G x' - G x - (fderiv ℝ G x) (x' - x)‖ ≤ (L / 2) * ‖x' - x‖ ^ 2 := by
  let γ := AffineMap.lineMap (k := ℝ) x x'
  let f : ℝ → F := fun t ↦ G (γ t) - G x - t • (fderiv ℝ G x) (x' - x)
  let f' : ℝ → F := fun t ↦ (fderiv ℝ G (γ t) - fderiv ℝ G x) (x' - x)
  let B : ℝ → ℝ := fun t ↦ L * ‖x' - x‖ ^ 2 * (t * t / 2)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S := fun t ht ↦ by
    rw [AffineMap.lineMap_apply_module]
    exact hS hx hx' (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel _ _)
  have hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t := fun t ht ↦ by
    have h1 :=
      HasFDerivAt.comp_hasDerivAt t (hdiff (γ t) (hγ_mem t ht)) AffineMap.hasDerivAt_lineMap
    have h2 := (hasDerivAt_id' t).smul_const ((fderiv ℝ G x) (x' - x))
    simpa [f, f', Function.comp_def, one_smul, sub_apply] using (h1.sub_const (G x)).fun_sub h2
  have hB : ∀ t : ℝ, HasDerivAt B (L * ‖x' - x‖ ^ 2 * t) t := fun t ↦ by
    have hss : HasDerivAt (fun s : ℝ ↦ s * s) (1 * t + t * 1) t :=
      (hasDerivAt_id' t).mul (hasDerivAt_id' t)
    simpa [B, show L * ‖x' - x‖ ^ 2 * ((1 * t + t * 1) / 2) = L * ‖x' - x‖ ^ 2 * t by ring]
      using (hss.div_const (2 : ℝ)).const_mul (L * ‖x' - x‖ ^ 2)
  have hbd : ∀ t ∈ Ico (0 : ℝ) 1, ‖f' t‖ ≤ L * ‖x' - x‖ ^ 2 * t := fun t ht ↦ by
    have hlip_t := hlip (γ t) (hγ_mem t ⟨ht.1, ht.2.le⟩) x hx
    rw [show γ t - x = t • (x' - x) by simp [γ, AffineMap.lineMap_apply_module'],
      norm_smul, Real.norm_of_nonneg ht.1] at hlip_t
    exact (ContinuousLinearMap.le_opNorm _ _).trans <|
      (mul_le_mul_of_nonneg_right hlip_t (norm_nonneg _)).trans_eq (by ring)
  have hle := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hf t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (by simp [f, γ, B]) hB hbd
    (right_mem_Icc.2 zero_le_one)
  simpa [f, γ, B, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hle

/-! ### 1. Proximal Normals & Embedded Submanifolds (`IsSubmanifoldAround`) -/

/-- Proximal-to-Fréchet normal inclusion: if `p ∈ nearestPts S u`, then
`u - p ∈ innerFrechetNormalCone S p`. -/
theorem sub_mem_innerFrechetNormalCone_of_mem_nearestPts {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S : Set H} {u p : H} (hp : p ∈ nearestPts S u) :
    u - p ∈ innerFrechetNormalCone S p := by
  have hp' : p ∈ Metric.metricProjSet S u :=
    Metric.mem_metricProjSet_iff.2 (mem_nearestPts_iff.1 hp)
  obtain ⟨hpS, hquad⟩ := Metric.mem_metricProjSet_iff_inner_le_norm_sq.1 hp'
  rw [mem_innerFrechetNormalCone_iff_exists_pos]
  refine ⟨hpS, fun ε hε ↦ ⟨2 * ε, by positivity, fun y hy hnorm ↦ ?_⟩⟩
  have h2 : ‖y - p‖ ^ 2 ≤ (2 * ε) * ‖y - p‖ := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hnorm.le (norm_nonneg _)
  linarith [hquad y hy]

section Submanifolds

/-- Embedded $C^m$ submanifold predicate around `x : E` via a local submersion chart: `x ∈ M` and
there exist `k : ℕ`, an open neighborhood `V` of `x`, and a $C^m$ map
`Ψ : E → EuclideanSpace ℝ (Fin k)` on `V` cutting out `M ∩ V = {z ∈ V | Ψ z = 0}` with surjective
Fréchet derivative throughout `V`. -/
def IsSubmanifoldAround {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : WithTop ℕ∞) (M : Set E) (x : E) : Prop :=
  x ∈ M ∧ ∃ (k : ℕ) (V : Set E) (Ψ : E → EuclideanSpace ℝ (Fin k)),
    IsOpen V ∧ x ∈ V ∧ ContDiffOn ℝ m Ψ V ∧
      M ∩ V = {z ∈ V | Ψ z = 0} ∧ ∀ z ∈ V, Function.Surjective (fderiv ℝ Ψ z)

/-- Definitional unfolding of `VariationalAnalysis.IsSubmanifoldAround`. -/
theorem isSubmanifoldAround_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : WithTop ℕ∞) (M : Set E) (x : E) :
    IsSubmanifoldAround m M x =
      (x ∈ M ∧ ∃ (k : ℕ) (V : Set E) (Ψ : E → EuclideanSpace ℝ (Fin k)),
        IsOpen V ∧ x ∈ V ∧ ContDiffOn ℝ m Ψ V ∧
          M ∩ V = {z ∈ V | Ψ z = 0} ∧ ∀ z ∈ V, Function.Surjective (fderiv ℝ Ψ z)) := rfl

/-- Logical characterization of `VariationalAnalysis.IsSubmanifoldAround`. -/
@[simp, grind =]
theorem isSubmanifoldAround_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : WithTop ℕ∞} {M : Set E} {x : E} :
    IsSubmanifoldAround m M x ↔
      x ∈ M ∧ ∃ (k : ℕ) (V : Set E) (Ψ : E → EuclideanSpace ℝ (Fin k)),
        IsOpen V ∧ x ∈ V ∧ ContDiffOn ℝ m Ψ V ∧
          M ∩ V = {z ∈ V | Ψ z = 0} ∧ ∀ z ∈ V, Function.Surjective (fderiv ℝ Ψ z) := Iff.rfl

/-- Basepoint membership extracted from `IsSubmanifoldAround`. -/
theorem IsSubmanifoldAround.mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : WithTop ℕ∞} {M : Set E} {x : E} (h : IsSubmanifoldAround m M x) : x ∈ M := h.1

/-- Order monotonicity of `IsSubmanifoldAround` for `m₁ ≤ m₂`. -/
theorem IsSubmanifoldAround.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m₁ m₂ : WithTop ℕ∞} {M : Set E} {x : E}
    (h : IsSubmanifoldAround m₂ M x) (hm : m₁ ≤ m₂) : IsSubmanifoldAround m₁ M x := by
  rcases h with ⟨hx, k, V, Ψ, hV, hxV, hΨ, hMV, hsurj⟩
  exact ⟨hx, k, V, Ψ, hV, hxV, hΨ.of_le hm, hMV, hsurj⟩

private noncomputable def euclideanProdEquiv (k₁ k₂ : ℕ) :
    (EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (k₁ + k₂)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ WithLp.toLp 2 (Fin.addCases (fun i ↦ p.1 i) (fun j ↦ p.2 j))
      map_add' := fun p q ↦ by ext r; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) r <;> simp
      map_smul' := fun c p ↦ by ext r; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) r <;> simp
      invFun := fun w ↦ (WithLp.toLp 2 (fun i ↦ w (Fin.castAdd k₂ i)),
        WithLp.toLp 2 (fun j ↦ w (Fin.natAdd k₁ j)))
      left_inv := fun p ↦ by ext i <;> simp
      right_inv := fun w ↦ by ext r; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) r <;> simp }

private lemma differentiableAt_of_surjective_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} {Ψ : E → EuclideanSpace ℝ (Fin k)} {z : E}
    (hsurj : Function.Surjective (fderiv ℝ Ψ z)) : DifferentiableAt ℝ Ψ z := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [show Ψ = fun _ ↦ 0 from funext fun _ ↦ Subsingleton.elim _ _]
    exact differentiableAt_const 0
  · by_contra hnd; rw [fderiv_zero_of_not_differentiableAt hnd] at hsurj
    obtain ⟨v, hv⟩ := hsurj (EuclideanSpace.single ⟨0, hk⟩ (1 : ℝ))
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin k) ↦ u ⟨0, hk⟩) hv; simp at h0

/-- Product of embedded $C^m$ submanifolds in the $\ell_2$-product `WithLp 2 (E₁ × E₂)`. -/
theorem IsSubmanifoldAround.prod {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {m : WithTop ℕ∞} {M₁ : Set E₁} {M₂ : Set E₂}
    {x₁ : E₁} {x₂ : E₂}
    (h₁ : IsSubmanifoldAround m M₁ x₁) (h₂ : IsSubmanifoldAround m M₂ x₂) :
    IsSubmanifoldAround m (WithLp.ofLp ⁻¹' (M₁ ×ˢ M₂)) (WithLp.toLp 2 (x₁, x₂)) := by
  rcases h₁ with ⟨hx₁, k₁, V₁, Ψ₁, hV₁, hxV₁, hΨ₁, hMV₁, hsurj₁⟩
  rcases h₂ with ⟨hx₂, k₂, V₂, Ψ₂, hV₂, hxV₂, hΨ₂, hMV₂, hsurj₂⟩
  let eDom : WithLp 2 (E₁ × E₂) ≃L[ℝ] (E₁ × E₂) := WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂
  let eCod := euclideanProdEquiv k₁ k₂
  let V : Set (WithLp 2 (E₁ × E₂)) := eDom ⁻¹' (V₁ ×ˢ V₂)
  let Ψ : WithLp 2 (E₁ × E₂) → EuclideanSpace ℝ (Fin (k₁ + k₂)) :=
    fun z ↦ eCod (Prod.map Ψ₁ Ψ₂ (eDom z))
  refine ⟨⟨hx₁, hx₂⟩, k₁ + k₂, V, Ψ, (hV₁.prod hV₂).preimage eDom.continuous, ⟨hxV₁, hxV₂⟩,
    eCod.contDiff.comp_contDiffOn
      ((hΨ₁.prodMap hΨ₂).comp eDom.contDiff.contDiffOn fun _ hz ↦ hz), ?_, fun z hz ↦ ?_⟩
  · ext z; simp only [V, Ψ, mem_inter_iff, mem_preimage, mem_prod, mem_ofPred_eq]
    have hzero : eCod (Prod.map Ψ₁ Ψ₂ (eDom z)) = 0 ↔
        Ψ₁ (eDom z).1 = 0 ∧ Ψ₂ (eDom z).2 = 0 := by
      change eCod (Ψ₁ (eDom z).1, Ψ₂ (eDom z).2) = 0 ↔ _
      rw [← map_zero eCod, eCod.injective.eq_iff, Prod.mk_eq_zero]
    rw [hzero]
    have h1 := Set.ext_iff.1 hMV₁ (eDom z).1; have h2 := Set.ext_iff.1 hMV₂ (eDom z).2
    simp only [mem_inter_iff, mem_ofPred_eq] at h1 h2
    change (z.ofLp.1 ∈ M₁ ∧ z.ofLp.2 ∈ M₂) ∧ (eDom z).1 ∈ V₁ ∧ (eDom z).2 ∈ V₂ ↔ _
    have heq1 : z.ofLp.1 = (eDom z).1 := rfl; have heq2 : z.ofLp.2 = (eDom z).2 := rfl
    rw [heq1, heq2]; tauto
  · have hd₁ := differentiableAt_of_surjective_fderiv (hsurj₁ (eDom z).1 hz.1)
    have hd₂ := differentiableAt_of_surjective_fderiv (hsurj₂ (eDom z).2 hz.2)
    have hfd_Ψ : HasFDerivAt Ψ ((eCod : _ →L[ℝ] _).comp
        (((fderiv ℝ Ψ₁ (eDom z).1).prodMap (fderiv ℝ Ψ₂ (eDom z).2)).comp
          (eDom : _ →L[ℝ] _))) z :=
      eCod.hasFDerivAt.comp z ((hd₁.hasFDerivAt.prodMap (eDom z) hd₂.hasFDerivAt).comp z
        eDom.hasFDerivAt)
    rw [hfd_Ψ.fderiv]
    exact eCod.surjective.comp (((hsurj₁ _ hz.1).prodMap (hsurj₂ _ hz.2)).comp eDom.surjective)

section SubmanifoldNormals

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma range_adjoint_eq_ker_orthogonal {k : ℕ} (A : H →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    Set.range (ContinuousLinearMap.adjoint A) = (A.kerᗮ : Set H) := by
  have hfin : FiniteDimensional ℝ (LinearMap.range (ContinuousLinearMap.adjoint A).toLinearMap) :=
    LinearMap.finiteDimensional_range (ContinuousLinearMap.adjoint A).toLinearMap
  have hcl : IsClosed ((ContinuousLinearMap.adjoint A).range : Set H) :=
    Submodule.isClosed_of_finiteDimensional (ContinuousLinearMap.adjoint A).range
  rw [A.orthogonal_ker, Submodule.topologicalClosure_coe, hcl.closure_eq]; rfl

private lemma exists_nhds_adjoint_norm_lower_bound {k : ℕ} {V : Set H} {m : WithTop ℕ∞}
    {Ψ : H → EuclideanSpace ℝ (Fin k)} {x : H} (hV : IsOpen V) (hxV : x ∈ V)
    (hΨ : ContDiffOn ℝ m Ψ V) (hm : 1 ≤ m) (hsurj : Function.Surjective (fderiv ℝ Ψ x)) :
    ∃ r > (0 : ℝ), ∃ c > (0 : ℝ), ∀ z ∈ Metric.ball x r,
      ∀ u : EuclideanSpace ℝ (Fin k),
        c * ‖u‖ ≤ ‖ContinuousLinearMap.adjoint (fderiv ℝ Ψ z) u‖ := by
  let A := fderiv ℝ Ψ x; let B := ContinuousLinearMap.adjoint A
  have hB_inj : Function.Injective B := fun u₁ u₂ h ↦ by
    have h0 : B (u₁ - u₂) = 0 := by rw [map_sub, h, sub_self]
    obtain ⟨w, hw⟩ := hsurj (u₁ - u₂)
    have hi : ⟪u₁ - u₂, u₁ - u₂⟫_ℝ = 0 := by
      calc ⟪u₁ - u₂, u₁ - u₂⟫_ℝ = ⟪u₁ - u₂, A w⟫_ℝ := by rw [← hw]
        _ = ⟪B (u₁ - u₂), w⟫_ℝ := (ContinuousLinearMap.adjoint_inner_left A w (u₁ - u₂)).symm
        _ = 0 := by rw [h0, inner_zero_left]
    exact sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 hi)
  obtain ⟨c₀, hc₀, hA_low⟩ :
      ∃ c₀ > (0 : ℝ), ∀ u : EuclideanSpace ℝ (Fin k), c₀ * ‖u‖ ≤ ‖B u‖ := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨1, zero_lt_one, fun u ↦ by rw [Subsingleton.elim u 0]; simp⟩
    · obtain ⟨u₀, hu₀_sph, hu₀_min⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin k)) 1
        ).exists_isMinOn ⟨EuclideanSpace.single ⟨0, hk⟩ 1, by simp [PiLp.norm_single]⟩
        B.continuous.norm.continuousOn
      have hu₀_ne : u₀ ≠ 0 := fun h ↦ by simp [h] at hu₀_sph
      refine ⟨‖B u₀‖, norm_pos_iff.2 fun h ↦ hu₀_ne (hB_inj (by simp [h])), fun u ↦ ?_⟩
      by_cases hu : u = 0
      · simp [hu]
      · have hpos : 0 < ‖u‖ := norm_pos_iff.2 hu
        have hmin : ‖B u₀‖ ≤ ‖B (‖u‖⁻¹ • u)‖ := hu₀_min (show ‖u‖⁻¹ • u ∈ Metric.sphere 0 1 by
          simp [norm_smul, inv_mul_cancel₀ hpos.ne'])
        rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
          le_inv_mul_iff₀ hpos, mul_comm] at hmin
        exact hmin
  have hcont : ContinuousAt (fderiv ℝ Ψ) x :=
    ((hΨ.contDiffAt (hV.mem_nhds hxV)).of_le hm).continuousAt_fderiv one_ne_zero
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (hcont.eventually (Metric.ball_mem_nhds A (half_pos hc₀)))
  refine ⟨r, hr, c₀ / 2, half_pos hc₀, fun z hz u ↦ ?_⟩
  have hdiff_lt : ‖fderiv ℝ Ψ z - A‖ ≤ c₀ / 2 := by
    simpa [dist_eq_norm] using (Metric.mem_ball.1 (hball hz)).le
  have hadj_diff : ‖ContinuousLinearMap.adjoint (fderiv ℝ Ψ z) u - B u‖ ≤ (c₀ / 2) * ‖u‖ := by
    have hsub : ContinuousLinearMap.adjoint (fderiv ℝ Ψ z) u - B u =
        ContinuousLinearMap.adjoint (fderiv ℝ Ψ z - A) u := by
      dsimp [B]; rw [map_sub, sub_apply]
    rw [hsub]
    exact ((ContinuousLinearMap.adjoint (fderiv ℝ Ψ z - A)).le_opNorm u).trans <|
      (LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint (fderiv ℝ Ψ z - A) ▸
        mul_le_mul_of_nonneg_right hdiff_lt (norm_nonneg u))
  have htri : ‖B u‖ ≤ ‖ContinuousLinearMap.adjoint (fderiv ℝ Ψ z) u‖ +
      ‖ContinuousLinearMap.adjoint (fderiv ℝ Ψ z) u - B u‖ := by
    simpa [norm_sub_rev] using
      norm_le_norm_add_norm_sub' (B u) (ContinuousLinearMap.adjoint (fderiv ℝ Ψ z) u)
  linarith [hA_low u]

/-- Explicit normal-space formula for a $C^m$ submersion chart (`1 ≤ m`) on a complete real inner
product space: at every `z ∈ M ∩ V`, both `innerFrechetNormalCone M z` and
`innerLimitingNormalCone M z` coincide with `range (fderiv ℝ Ψ z)† = (ker (fderiv ℝ Ψ z))ᗮ`. -/
theorem innerLimitingNormalCone_eq_range_adjoint_of_isOpen {k : ℕ} {m : WithTop ℕ∞} {M V : Set H}
    {Ψ : H → EuclideanSpace ℝ (Fin k)} (hV : IsOpen V) (hΨ : ContDiffOn ℝ m Ψ V) (hm : 1 ≤ m)
    (hMV : M ∩ V = {z ∈ V | Ψ z = 0})
    (hsurj : ∀ z ∈ V, Function.Surjective (fderiv ℝ Ψ z)) {z : H} (hz : z ∈ M ∩ V) :
    innerFrechetNormalCone M z = Set.range (ContinuousLinearMap.adjoint (fderiv ℝ Ψ z)) ∧
      innerLimitingNormalCone M z = Set.range (ContinuousLinearMap.adjoint (fderiv ℝ Ψ z)) ∧
      Set.range (ContinuousLinearMap.adjoint (fderiv ℝ Ψ z)) =
        ((fderiv ℝ Ψ z).kerᗮ : Set H) := by
  have hfre : ∀ y ∈ M ∩ V,
      innerFrechetNormalCone M y = Set.range (ContinuousLinearMap.adjoint (fderiv ℝ Ψ y)) := by
    intro y hy
    let A : H →L[ℝ] EuclideanSpace ℝ (Fin k) := fderiv ℝ Ψ y
    have hy_zero : Ψ y = 0 := ((Set.ext_iff.1 hMV y).1 hy).2
    have hcd_y : ContDiffAt ℝ 1 Ψ y := (hΨ.contDiffAt (hV.mem_nhds hy.2)).of_le hm
    have hstrict : HasStrictFDerivAt Ψ A y :=
      hcd_y.hasStrictFDerivAt (hcd_y.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
    have hrange_top : A.range = ⊤ :=
      LinearMap.range_eq_top (f := A.toLinearMap) |>.2 (hsurj y hy.2)
    have hker_tan : (A.ker : Set H) ⊆ posTangentConeAt M y := by
      let g : A.ker → H := hstrict.implicitFunction Ψ A hrange_top (Ψ y)
      have hg_fd : HasFDerivAt g A.ker.subtypeL 0 :=
        (hstrict.to_implicitFunction hrange_top).hasFDerivAt
      have hg0 : g 0 = y := hstrict.implicitFunction_apply_image hrange_top
      have hΨ_ev : ∀ᶠ u : A.ker in 𝓝 0, Ψ (g u) = 0 :=
        (((continuous_const.prodMk continuous_id).tendsto (0 : A.ker)).eventually
          (hstrict.map_implicitFunction_eq hrange_top)).mono fun u hu ↦ hu.trans hy_zero
      have hV_ev : ∀ᶠ u : A.ker in 𝓝 0, g u ∈ V :=
        hg_fd.continuousAt.tendsto.eventually (hg0.symm ▸ hV.mem_nhds hy.2)
      have hM_ev : ∀ᶠ u : A.ker in 𝓝 0, g u ∈ M :=
        (hV_ev.and hΨ_ev).mono fun u ⟨huV, huΨ⟩ ↦ ((Set.ext_iff.1 hMV (g u)).2 ⟨huV, huΨ⟩).1
      exact fun w hw ↦ Metric.range_fderiv_subset_posTangentConeAt hg_fd hg0 hM_ev ⟨⟨w, hw⟩, rfl⟩
    rw [range_adjoint_eq_ker_orthogonal A]
    refine Subset.antisymm (fun v hv ↦ ?_) (fun v hv ↦ ?_)
    · rw [SetLike.mem_coe, Submodule.mem_orthogonal]; intro w hw
      have hpos := apply_nonpos_of_mem_frechetNormalCone_of_mem_tangentConeAt hv (hker_tan hw)
      have hneg := apply_nonpos_of_mem_frechetNormalCone_of_mem_tangentConeAt hv
        (hker_tan (A.ker.neg_mem hw))
      simp only [innerSL_apply_apply, inner_neg_right] at hpos hneg
      rw [real_inner_comm]; linarith
    · rw [← range_adjoint_eq_ker_orthogonal A] at hv; rcases hv with ⟨u, rfl⟩
      rw [mem_innerFrechetNormalCone_iff]; refine ⟨hy.1, fun ε hε ↦ ?_⟩
      have hη : 0 < ε / (‖u‖ + 1) := div_pos hε (by positivity)
      filter_upwards [nhdsWithin_le_nhds (hV.mem_nhds hy.2),
        nhdsWithin_le_nhds (hstrict.hasFDerivAt.isLittleO.bound hη),
        self_mem_nhdsWithin] with w hwV hw_err hwM
      have hw_zero : Ψ w = 0 := ((Set.ext_iff.1 hMV w).1 ⟨hwM, hwV⟩).2
      change ⟪ContinuousLinearMap.adjoint A u, w - y⟫_ℝ ≤ ε * ‖w - y‖
      rw [ContinuousLinearMap.adjoint_inner_left,
        show ⟪u, A (w - y)⟫_ℝ = -⟪u, Ψ w - Ψ y - A (w - y)⟫_ℝ by
          rw [hw_zero, hy_zero, sub_self, zero_sub, inner_neg_right, neg_neg]]
      calc -⟪u, Ψ w - Ψ y - A (w - y)⟫_ℝ
          ≤ ‖u‖ * ‖Ψ w - Ψ y - A (w - y)‖ := by
            linarith [neg_abs_le ⟪u, Ψ w - Ψ y - A (w - y)⟫_ℝ,
              abs_real_inner_le_norm u (Ψ w - Ψ y - A (w - y))]
        _ ≤ (‖u‖ + 1) * ((ε / (‖u‖ + 1)) * ‖w - y‖) :=
            (mul_le_mul_of_nonneg_left hw_err (norm_nonneg u)).trans
              (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        _ = ε * ‖w - y‖ := by field_simp [show ‖u‖ + 1 ≠ 0 by positivity]
  have hlim_sub : innerLimitingNormalCone M z ⊆
      Set.range (ContinuousLinearMap.adjoint (fderiv ℝ Ψ z)) := by
    rintro v ⟨yseq, ηseq, hmem, hy_lim, hη_lim⟩
    obtain ⟨r, hr, c, hc, hlow⟩ :=
      exists_nhds_adjoint_norm_lower_bound hV hz.2 hΨ hm (hsurj z hz.2)
    have hcont_fd : ContinuousAt (fderiv ℝ Ψ) z :=
      ((hΨ.contDiffAt (hV.mem_nhds hz.2)).of_le hm).continuousAt_fderiv one_ne_zero
    let vseq : ℕ → H := fun n ↦ (InnerProductSpace.toDual ℝ H).symm (ηseq n)
    have hv_lim : Tendsto vseq atTop (𝓝 v) := by
      have h :=
        ((InnerProductSpace.toDual ℝ H).symm.continuous.tendsto (innerSL ℝ v)).comp hη_lim
      rwa [show (InnerProductSpace.toDual ℝ H).symm (innerSL ℝ v) = v from by
        rw [← toDual_eq_innerSL, LinearIsometryEquiv.symm_apply_apply]] at h
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((hy_lim.eventually (Filter.inter_mem (hV.mem_nhds hz.2) (Metric.ball_mem_nhds z hr))).and
        (hv_lim.eventually (Metric.ball_mem_nhds v zero_lt_one)))
    have hrange_n : ∀ j, ∃ u : EuclideanSpace ℝ (Fin k),
        ContinuousLinearMap.adjoint (fderiv ℝ Ψ (yseq (j + N))) u = vseq (j + N) := fun j ↦ by
      obtain ⟨⟨hyV, _⟩, _⟩ := hN (j + N) (Nat.le_add_left N j)
      have hv_fn : vseq (j + N) ∈ innerFrechetNormalCone M (yseq (j + N)) := by
        rw [mem_innerFrechetNormalCone_iff, innerSL_toDual_symm]; exact hmem (j + N)
      rwa [hfre (yseq (j + N)) ⟨(hmem (j + N)).1, hyV⟩] at hv_fn
    choose useq huseq using hrange_n
    let R : ℝ := (‖v‖ + 1) / c
    have huseq_bd :
        ∀ j, useq j ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R := fun j ↦ by
      obtain ⟨⟨_, hyB⟩, hvB⟩ := hN (j + N) (Nat.le_add_left N j)
      have h1 := hlow (yseq (j + N)) hyB (useq j); rw [huseq j] at h1
      have hd : ‖vseq (j + N) - v‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.1 hvB
      rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hc, mul_comm]
      exact h1.trans (by linarith [norm_sub_norm_le (vseq (j + N)) v])
    obtain ⟨u₀, _, φ, hφ, hu_lim⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) R).tendsto_subseq huseq_bd
    have hA_lim : Tendsto (fun j ↦ ContinuousLinearMap.adjoint (fderiv ℝ Ψ (yseq (φ j + N))))
        atTop (𝓝 (ContinuousLinearMap.adjoint (fderiv ℝ Ψ z))) :=
      (ContinuousLinearMap.adjoint : (H →L[ℝ] EuclideanSpace ℝ (Fin k)) ≃ₗᵢ⋆[ℝ] _
        ).continuous.tendsto _ |>.comp
        (hcont_fd.tendsto.comp ((hy_lim.comp (tendsto_add_atTop_nat N)).comp hφ.tendsto_atTop))
    have hadj_lim := (isBoundedBilinearMap_apply.continuous.tendsto _).comp
      (hA_lim.prodMk_nhds hu_lim)
    have hv_sub_lim := (hv_lim.comp (tendsto_add_atTop_nat N)).comp hφ.tendsto_atTop
    exact ⟨u₀, (tendsto_nhds_unique hv_sub_lim (hadj_lim.congr fun j ↦ huseq (φ j))).symm⟩
  refine ⟨hfre z hz, Subset.antisymm hlim_sub ?_, range_adjoint_eq_ker_orthogonal (fderiv ℝ Ψ z)⟩
  rw [← hfre z hz]; exact innerFrechetNormalCone_subset_innerLimitingNormalCone M z

/-- Normal regularity of an embedded $C^m$ submanifold (`1 ≤ m`) in a complete real inner product
space: `innerFrechetNormalCone M x = innerLimitingNormalCone M x`. -/
theorem IsSubmanifoldAround.innerFrechetNormalCone_eq_innerLimitingNormalCone
    {m : WithTop ℕ∞} {M : Set H} {x : H} (hM : IsSubmanifoldAround m M x) (hm : 1 ≤ m) :
    innerFrechetNormalCone M x = innerLimitingNormalCone M x := by
  rcases hM with ⟨hx, k, V, Ψ, hV, hxV, hΨ, hMV, hsurj⟩
  obtain ⟨h1, h2, _⟩ := innerLimitingNormalCone_eq_range_adjoint_of_isOpen hV hΨ hm hMV hsurj
    ⟨hx, hxV⟩
  exact h1.trans h2.symm

/-- Submersion-adjoint representation of `innerLimitingNormalCone` around a point of an embedded
$C^m$ submanifold (`1 ≤ m`). -/
theorem IsSubmanifoldAround.innerLimitingNormalCone_eq_range_adjoint
    {m : WithTop ℕ∞} {M : Set H} {x : H} (hM : IsSubmanifoldAround m M x) (hm : 1 ≤ m) :
    ∃ (k : ℕ) (V : Set H) (Ψ : H → EuclideanSpace ℝ (Fin k)),
      IsOpen V ∧ x ∈ V ∧ ContDiffOn ℝ m Ψ V ∧ M ∩ V = {z ∈ V | Ψ z = 0} ∧
        (∀ z ∈ V, Function.Surjective (fderiv ℝ Ψ z)) ∧
        ∀ z ∈ M ∩ V,
          innerLimitingNormalCone M z = Set.range (ContinuousLinearMap.adjoint (fderiv ℝ Ψ z)) ∧
            innerLimitingNormalCone M z = ((fderiv ℝ Ψ z).kerᗮ : Set H) := by
  rcases hM with ⟨_, k, V, Ψ, hV, hxV, hΨ, hMV, hsurj⟩
  refine ⟨k, V, Ψ, hV, hxV, hΨ, hMV, hsurj, fun z hz ↦ ?_⟩
  obtain ⟨_, h2, h3⟩ := innerLimitingNormalCone_eq_range_adjoint_of_isOpen hV hΨ hm hMV hsurj hz
  exact ⟨h2, h2.trans h3⟩

end SubmanifoldNormals

end Submanifolds

/-! ### 2. Prox-Regular Sets & Metric Projections (`IsProxRegularSetAt`) -/

section ProxRegularSets

/-- A subset `S : Set H` is *prox-regular at `xBar`* if `xBar ∈ S` and `charIndicator S` is
prox-regular at `xBar`. -/
def IsProxRegularSetAt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : Set H) (xBar : H) : Prop := xBar ∈ S ∧ IsProxRegularAt (charIndicator S) xBar

/-- Definitional unfolding of `VariationalAnalysis.IsProxRegularSetAt`. -/
theorem isProxRegularSetAt_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : Set H) (xBar : H) :
    IsProxRegularSetAt S xBar = (xBar ∈ S ∧ IsProxRegularAt (charIndicator S) xBar) := rfl

/-- Logical characterization of `VariationalAnalysis.IsProxRegularSetAt`. -/
@[simp, grind =]
theorem isProxRegularSetAt_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S : Set H} {xBar : H} :
    IsProxRegularSetAt S xBar ↔ xBar ∈ S ∧ IsProxRegularAt (charIndicator S) xBar := Iff.rfl

/-- Basepoint membership extracted from `IsProxRegularSetAt`. -/
theorem IsProxRegularSetAt.mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S : Set H} {xBar : H} (h : IsProxRegularSetAt S xBar) : xBar ∈ S := h.1

/-- Indicator prox-regularity extracted from `IsProxRegularSetAt`. -/
theorem IsProxRegularSetAt.isProxRegularAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S : Set H} {xBar : H} (h : IsProxRegularSetAt S xBar) :
    IsProxRegularAt (charIndicator S) xBar := h.2

/-- Every set prox-regular at `xBar` is locally closed at `xBar`. -/
theorem IsProxRegularSetAt.isLocallyClosed {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S : Set H} {xBar : H} (h : IsProxRegularSetAt S xBar) :
    ∃ r > (0 : ℝ), IsClosed (S ∩ Metric.closedBall xBar r) := by
  obtain ⟨_, _, r, hr, hcl⟩ := isLocallyLowerSemicontinuousAt_iff.1
    h.2.isLocallyLowerSemicontinuousAt
  refine ⟨r, hr, ?_⟩
  have h0_le : (0 : ℝ) ≤ (charIndicator S xBar).toReal + r := by
    rw [charIndicator_of_mem h.1, EReal.toReal_zero, zero_add]; exact hr.le
  rw [show S ∩ Metric.closedBall xBar r =
      {v : H | ‖v - xBar‖ ≤ r ∧ charIndicator S v ≤ ((0 : ℝ) : EReal)} by
    ext v; simp only [mem_inter_iff, Metric.mem_closedBall, dist_eq_norm, mem_ofPred_eq]
    by_cases hv : v ∈ S <;> simp [hv]]
  exact hcl 0 h0_le

/-- Equivalence between `IsProxRegularSetAt S xBar` and the uniform quadratic limiting-normal
inequality for locally closed sets `S` around `xBar ∈ S`. -/
theorem isProxRegularSetAt_iff_normal_ineq_of_isLocallyClosed {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S : Set H} {xBar : H} (hxBar : xBar ∈ S)
    (hS : ∃ r₀ > (0 : ℝ), IsClosed (S ∩ Metric.closedBall xBar r₀)) :
    IsProxRegularSetAt S xBar ↔
      ∃ ε > (0 : ℝ), ∃ ρ ≥ (0 : ℝ),
        ∀ x ∈ S ∩ Metric.closedBall xBar ε, ∀ x' ∈ S ∩ Metric.closedBall xBar ε,
          ∀ v ∈ innerLimitingNormalCone S x,
            ⟪v, x' - x⟫_ℝ ≤ (ρ / 2) * ‖v‖ * ‖x' - x‖ ^ 2 := by
  refine ⟨fun hprox ↦ ?_, fun ⟨ε, hε, ρ, hρ, hineq⟩ ↦ ?_⟩
  · have h0_mem : (0 : H) ∈ innerLimitingSubdiff (charIndicator S) xBar := by
      rw [mem_innerLimitingSubdiff_iff,
        mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone hxBar]
      exact frechetNormalCone_subset_limitingNormalCone S xBar
        (by simpa using zero_mem_frechetNormalCone_iff.2 hxBar)
    obtain ⟨_, _, ε, hε, r, hr, hquad⟩ := hprox.2.for_mem h0_mem
    refine ⟨ε, hε, r / ε, div_nonneg hr hε.le, fun x hx x' hx' v hv ↦ ?_⟩
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv0
      let w : H := (ε / ‖v‖) • v
      have hw_mem : w ∈ innerLimitingSubdiff (charIndicator S) x ∩ Metric.closedBall 0 ε := by
        refine ⟨?_, ?_⟩
        · rw [mem_innerLimitingSubdiff_iff,
            mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone hx.1,
            ← mem_innerLimitingNormalCone_iff]
          exact smul_mem_innerLimitingNormalCone (div_nonneg hε.le hv_pos.le) hv
        · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (div_nonneg hε.le hv_pos.le), div_mul_cancel₀ _ hv_pos.ne']
      have hx_le : charIndicator S x ≤ (((charIndicator S xBar).toReal + ε : ℝ) : EReal) := by
        rw [charIndicator_of_mem hx.1, charIndicator_of_mem hxBar, EReal.toReal_zero, zero_add]
        exact EReal.coe_nonneg.2 hε.le
      have hq := hquad x hx.2 x' hx'.2 hx_le w hw_mem
      rw [charIndicator_of_mem hx.1, charIndicator_of_mem hx'.1, EReal.toReal_zero, zero_add,
        ← EReal.coe_zero, EReal.coe_le_coe_iff, sub_nonpos, real_inner_smul_left] at hq
      have hm := mul_le_mul_of_nonneg_left hq (div_nonneg hv_pos.le hε.le)
      have heq_l : (‖v‖ / ε) * ((ε / ‖v‖) * ⟪v, x' - x⟫_ℝ) = ⟪v, x' - x⟫_ℝ := by
        field_simp [hε.ne', hv_pos.ne']
      have heq_r : (‖v‖ / ε) * ((r / 2) * ‖x' - x‖ ^ 2) =
          ((r / ε) / 2) * ‖v‖ * ‖x' - x‖ ^ 2 := by field_simp [hε.ne']
      linarith
  · have hlsc := isLocallyLowerSemicontinuousAt_charIndicator hxBar hS
    refine ⟨hxBar, hlsc, fun vBar hvBar ↦ ⟨hlsc, hvBar, ε, hε, ρ * (‖vBar‖ + ε),
      mul_nonneg hρ (by positivity), fun x hxB x' hx'B hx_val v ⟨hv_sub, hvB⟩ ↦ ?_⟩⟩
    have hxS : x ∈ S := by
      by_contra hnot; rw [charIndicator_of_notMem hnot] at hx_val
      exact EReal.coe_ne_top _ (top_le_iff.1 hx_val)
    by_cases hx'S : x' ∈ S
    · have hv_norm : v ∈ innerLimitingNormalCone S x := by
        rwa [mem_innerLimitingNormalCone_iff,
          ← mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone hxS]
      have hv_le : ‖v‖ ≤ ‖vBar‖ + ε := by
        have hd : ‖v - vBar‖ ≤ ε := by simpa [dist_eq_norm] using Metric.mem_closedBall.1 hvB
        linarith [norm_sub_norm_le v vBar]
      have h1 := hineq x ⟨hxS, hxB⟩ x' ⟨hx'S, hx'B⟩ v hv_norm
      have h2 : (ρ / 2) * ‖v‖ * ‖x' - x‖ ^ 2 ≤ ((ρ * (‖vBar‖ + ε)) / 2) * ‖x' - x‖ ^ 2 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv_le (div_nonneg hρ zero_le_two))
          (sq_nonneg _)).trans_eq (by ring)
      rw [charIndicator_of_mem hxS, charIndicator_of_mem hx'S, EReal.toReal_zero, zero_add,
        ← EReal.coe_zero, EReal.coe_le_coe_iff]
      linarith
    · rw [charIndicator_of_notMem hx'S]; exact le_top

/-- Equivalence between `IsProxRegularSetAt S xBar` and the uniform quadratic limiting-normal
inequality for a closed set `S` and `xBar ∈ S`. -/
theorem isProxRegularSetAt_iff_normal_ineq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S : Set H} (hS : IsClosed S) {xBar : H} (hxBar : xBar ∈ S) :
    IsProxRegularSetAt S xBar ↔
      ∃ ε > (0 : ℝ), ∃ ρ ≥ (0 : ℝ),
        ∀ x ∈ S ∩ Metric.closedBall xBar ε, ∀ x' ∈ S ∩ Metric.closedBall xBar ε,
          ∀ v ∈ innerLimitingNormalCone S x,
            ⟪v, x' - x⟫_ℝ ≤ (ρ / 2) * ‖v‖ * ‖x' - x‖ ^ 2 :=
  isProxRegularSetAt_iff_normal_ineq_of_isLocallyClosed hxBar
    ⟨1, zero_lt_one, hS.inter Metric.isClosed_closedBall⟩

/-- Every embedded $C^2$ submanifold around `x` in a complete real inner product space is
prox-regular at `x`. -/
theorem IsSubmanifoldAround.isProxRegularSetAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {M : Set H} {x : H}
    (hM : IsSubmanifoldAround 2 M x) : IsProxRegularSetAt M x := by
  rcases hM with ⟨hx, k, V, Ψ, hV, hxV, hΨ, hMV, hsurj⟩
  obtain ⟨r₁, hr₁, hcb₁⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hV.mem_nhds hxV)
  have hcl₁ : IsClosed (M ∩ Metric.closedBall x r₁) := by
    rw [show M ∩ Metric.closedBall x r₁ = Metric.closedBall x r₁ ∩ Ψ ⁻¹' {0} by
      ext z; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
      exact ⟨fun ⟨hzM, hzB⟩ ↦ ⟨hzB, ((Set.ext_iff.1 hMV z).1 ⟨hzM, hcb₁ hzB⟩).2⟩,
        fun ⟨hzB, hzΨ⟩ ↦ ⟨((Set.ext_iff.1 hMV z).2 ⟨hcb₁ hzB, hzΨ⟩).1, hzB⟩⟩]
    exact (hΨ.continuousOn.mono hcb₁).preimage_isClosed_of_isClosed
      Metric.isClosed_closedBall isClosed_singleton
  obtain ⟨K, U₂, hU₂, hlip_fd⟩ := ((hΨ.contDiffAt (hV.mem_nhds hxV)).fderiv_right
    (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).exists_lipschitzOnWith
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (hV.mem_nhds hxV) hU₂)
  obtain ⟨r₃, hr₃, c, hc, hlow⟩ :=
    exists_nhds_adjoint_norm_lower_bound hV hxV hΨ (by norm_num) (hsurj x hxV)
  let ε : ℝ := min (r₁ / 2) (min (r₂ / 2) (r₃ / 2))
  have hε : 0 < ε := lt_min (half_pos hr₁) (lt_min (half_pos hr₂) (half_pos hr₃))
  refine (isProxRegularSetAt_iff_normal_ineq_of_isLocallyClosed hx ⟨r₁, hr₁, hcl₁⟩).2
    ⟨ε, hε, c⁻¹ * (K : ℝ), by positivity, fun z hz z' hz' v hv ↦ ?_⟩
  have hz_r₂ : z ∈ Metric.ball x r₂ :=
    Metric.mem_ball.2 <| (Metric.mem_closedBall.1 hz.2).trans_lt
      (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr₂))
  have hz'_r₂ : z' ∈ Metric.ball x r₂ :=
    Metric.mem_ball.2 <| (Metric.mem_closedBall.1 hz'.2).trans_lt
      (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr₂))
  have hz_r₃ : z ∈ Metric.ball x r₃ :=
    Metric.mem_ball.2 <| (Metric.mem_closedBall.1 hz.2).trans_lt
      (((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr₃))
  have hzΨ : Ψ z = 0 := ((Set.ext_iff.1 hMV z).1 ⟨hz.1, (hball₂ hz_r₂).1⟩).2
  have hz'Ψ : Ψ z' = 0 := ((Set.ext_iff.1 hMV z').1 ⟨hz'.1, (hball₂ hz'_r₂).1⟩).2
  have htaylor := norm_sub_sub_fderiv_le_of_lipschitzOn (convex_ball x r₂)
    (fun w hw ↦ ((hΨ.contDiffAt (hV.mem_nhds (hball₂ hw).1)).differentiableAt
      (by norm_num)).hasFDerivAt)
    (fun w₁ hw₁ w₂ hw₂ ↦ by
      simpa [dist_eq_norm] using hlip_fd.dist_le_mul w₁ (hball₂ hw₁).2 w₂ (hball₂ hw₂).2)
    hz_r₂ hz'_r₂
  obtain ⟨_, hlim_adj, _⟩ := innerLimitingNormalCone_eq_range_adjoint_of_isOpen
    hV hΨ (by norm_num) hMV hsurj ⟨hz.1, (hball₂ hz_r₂).1⟩
  rw [hlim_adj] at hv; rcases hv with ⟨u, rfl⟩
  have hu_le : ‖u‖ ≤ c⁻¹ * ‖ContinuousLinearMap.adjoint (fderiv ℝ Ψ z) u‖ := by
    rw [le_inv_mul_iff₀ hc]; exact hlow z hz_r₃ u
  rw [ContinuousLinearMap.adjoint_inner_left,
    show ⟪u, (fderiv ℝ Ψ z) (z' - z)⟫_ℝ = -⟪u, Ψ z' - Ψ z - (fderiv ℝ Ψ z) (z' - z)⟫_ℝ by
      rw [hz'Ψ, hzΨ, sub_self, zero_sub, inner_neg_right, neg_neg]]
  calc -⟪u, Ψ z' - Ψ z - (fderiv ℝ Ψ z) (z' - z)⟫_ℝ
      ≤ ‖u‖ * ‖Ψ z' - Ψ z - (fderiv ℝ Ψ z) (z' - z)‖ := by
        linarith [neg_abs_le ⟪u, Ψ z' - Ψ z - (fderiv ℝ Ψ z) (z' - z)⟫_ℝ,
          abs_real_inner_le_norm u (Ψ z' - Ψ z - (fderiv ℝ Ψ z) (z' - z))]
    _ ≤ ((c⁻¹ * (K : ℝ)) / 2) *
          ‖ContinuousLinearMap.adjoint (fderiv ℝ Ψ z) u‖ * ‖z' - z‖ ^ 2 :=
        (mul_le_mul hu_le htaylor (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- **Local Lipschitz single-valued metric projection and proximal-normal characterization** for a
prox-regular set `S` (without requiring `S` to be globally closed) in a finite-dimensional real
inner product space: on an open neighborhood `V` of `xBar`, `nearestPts S u = {P u}` for an
`L`-Lipschitz map `P` mapping `V` into `S ∩ V` such that
`v - x ∈ innerLimitingNormalCone S x ↔ x = P v`. -/
theorem IsProxRegularSetAt.exists_proxNormal_nhds {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {S : Set H} {xBar : H}
    (hS : IsProxRegularSetAt S xBar) :
    ∃ (V : Set H) (L : ℝ≥0) (P : H → H),
      IsOpen V ∧ xBar ∈ V ∧
        (∀ u ∈ V, nearestPts S u = {P u}) ∧
        LipschitzOnWith L P V ∧
        (∀ u ∈ V, P u ∈ S ∩ V) ∧
        (∀ x ∈ S ∩ V, ∀ v ∈ V, v - x ∈ innerLimitingNormalCone S x ↔ x = P v) := by
  obtain ⟨r₀, hr₀, hcl₀⟩ := hS.isLocallyClosed
  obtain ⟨ε₁, hε₁, ρ₀, hρ₀, hineq₀⟩ :=
    (isProxRegularSetAt_iff_normal_ineq_of_isLocallyClosed hS.1 ⟨r₀, hr₀, hcl₀⟩).1 hS
  let ρ : ℝ := ρ₀ + 1; have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  let R : ℝ := min r₀ ε₁; have hR_pos : 0 < R := lt_min hr₀ hε₁
  let S₀ : Set H := S ∩ Metric.closedBall xBar R
  have hS₀_cl : IsClosed S₀ := by
    rw [show S₀ = (S ∩ Metric.closedBall xBar r₀) ∩ Metric.closedBall xBar R by
      ext z; simp only [S₀, mem_inter_iff, Metric.mem_closedBall]
      exact ⟨fun ⟨hzS, hzR⟩ ↦ ⟨⟨hzS, hzR.trans (min_le_left _ _)⟩, hzR⟩,
        fun ⟨⟨hzS, _⟩, hzR⟩ ↦ ⟨hzS, hzR⟩⟩]
    exact hcl₀.inter Metric.isClosed_closedBall
  have hS₀_ne : S₀.Nonempty := ⟨xBar, hS.1, Metric.mem_closedBall_self hR_pos.le⟩
  have hineq : ∀ x ∈ S₀, ∀ x' ∈ S₀, ∀ w ∈ innerLimitingNormalCone S x,
      ⟪w, x' - x⟫_ℝ ≤ (ρ / 2) * ‖w‖ * ‖x' - x‖ ^ 2 := fun x hx x' hx' w hw ↦
    (hineq₀ x ⟨hx.1, (Metric.mem_closedBall.1 hx.2).trans (min_le_right _ _)⟩
      x' ⟨hx'.1, (Metric.mem_closedBall.1 hx'.2).trans (min_le_right _ _)⟩ w hw).trans
      (by dsimp [ρ]; nlinarith [norm_nonneg w, sq_nonneg ‖x' - x‖])
  let δ : ℝ := min (R / 3) (1 / (4 * ρ))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  let W : Set H := Metric.ball xBar δ
  have hnearest_eq : ∀ u ∈ W, nearestPts S u = nearestPts S₀ u := fun u hu ↦ by
    have hu_lt : dist u xBar < R / 3 := (Metric.mem_ball.1 hu).trans_le (min_le_left _ _)
    ext p; simp only [mem_nearestPts_iff]
    refine ⟨fun ⟨hpS, hmin⟩ ↦ ⟨⟨hpS, ?_⟩, fun z hz ↦ hmin z hz.1⟩,
      fun ⟨⟨hpS, _⟩, hmin⟩ ↦ ⟨hpS, fun z hzS ↦ ?_⟩⟩
    · rw [Metric.mem_closedBall]
      exact ((dist_triangle p u xBar).trans_lt (by
        rw [dist_comm p u]; linarith [hmin xBar hS.1])).le
    · by_cases hzR : z ∈ Metric.closedBall xBar R
      · exact hmin z ⟨hzS, hzR⟩
      · have hz_gt : R < dist z xBar := not_le.1 (Metric.mem_closedBall.not.1 hzR)
        have hpx := hmin xBar ⟨hS.1, Metric.mem_closedBall_self hR_pos.le⟩
        have htri := dist_triangle z u xBar; rw [dist_comm z u] at htri; linarith
  have hcoerc : ∀ {x₁ x₂ u₁ u₂ : H}, x₁ ∈ S₀ → x₂ ∈ S₀ →
      u₁ - x₁ ∈ innerLimitingNormalCone S x₁ → ‖u₁ - x₁‖ ≤ 2 * δ →
      u₂ - x₂ ∈ innerLimitingNormalCone S x₂ → ‖u₂ - x₂‖ ≤ 2 * δ →
      ‖x₁ - x₂‖ ≤ 2 * ‖u₁ - u₂‖ := by
    intro x₁ x₂ u₁ u₂ hx₁ hx₂ hn₁ hbd₁ hn₂ hbd₂
    by_cases hxeq : x₁ = x₂
    · simp [hxeq]
    · have hx_pos : 0 < ‖x₁ - x₂‖ := norm_pos_iff.2 (sub_ne_zero.2 hxeq)
      have hδ_ρ : ρ * δ ≤ 1 / 4 := (mul_le_mul_of_nonneg_left (min_le_right _ _)
        hρ_pos.le).trans_eq (by field_simp [hρ_pos.ne'])
      have h1 : ⟪u₁ - x₁, x₂ - x₁⟫_ℝ ≤ (1 / 4) * ‖x₁ - x₂‖ ^ 2 := by
        calc ⟪u₁ - x₁, x₂ - x₁⟫_ℝ ≤ (ρ / 2) * (2 * δ) * ‖x₂ - x₁‖ ^ 2 :=
              (hineq x₁ hx₁ x₂ hx₂ _ hn₁).trans (by gcongr)
          _ = (ρ * δ) * ‖x₁ - x₂‖ ^ 2 := by rw [norm_sub_rev x₂ x₁]; ring
          _ ≤ (1 / 4) * ‖x₁ - x₂‖ ^ 2 := mul_le_mul_of_nonneg_right hδ_ρ (sq_nonneg _)
      have h2 : -⟪u₂ - x₂, x₂ - x₁⟫_ℝ ≤ (1 / 4) * ‖x₁ - x₂‖ ^ 2 := by
        rw [← inner_neg_right, neg_sub]
        calc ⟪u₂ - x₂, x₁ - x₂⟫_ℝ ≤ (ρ / 2) * (2 * δ) * ‖x₁ - x₂‖ ^ 2 :=
              (hineq x₂ hx₂ x₁ hx₁ _ hn₂).trans (by gcongr)
          _ = (ρ * δ) * ‖x₁ - x₂‖ ^ 2 := by ring
          _ ≤ (1 / 4) * ‖x₁ - x₂‖ ^ 2 := mul_le_mul_of_nonneg_right hδ_ρ (sq_nonneg _)
      have hsum : ⟪(u₁ - x₁) - (u₂ - x₂), x₂ - x₁⟫_ℝ ≤ (1 / 2) * ‖x₁ - x₂‖ ^ 2 := by
        rw [inner_sub_left]; linarith
      have hexp : ⟪(u₁ - x₁) - (u₂ - x₂), x₂ - x₁⟫_ℝ =
          -⟪u₁ - u₂, x₁ - x₂⟫_ℝ + ‖x₁ - x₂‖ ^ 2 := by
        rw [show (u₁ - x₁) - (u₂ - x₂) = (u₁ - u₂) - (x₁ - x₂) by abel,
          show x₂ - x₁ = -(x₁ - x₂) by abel, inner_neg_right, inner_sub_left,
          real_inner_self_eq_norm_sq]; ring
      have hsq : (1 / 2) * ‖x₁ - x₂‖ ^ 2 ≤ ‖u₁ - u₂‖ * ‖x₁ - x₂‖ := by
        linarith [real_inner_le_norm (u₁ - u₂) (x₁ - x₂)]
      rw [sq, ← mul_assoc] at hsq; linarith [le_of_mul_le_mul_right hsq hx_pos]
  let P : H → H := Metric.nearestPointProj S
  have hP_W : ∀ u ∈ W, nearestPts S u = {P u} ∧ P u ∈ S₀ ∧ ‖u - P u‖ ≤ 2 * δ := fun u hu ↦ by
    obtain ⟨q₀, hq₀⟩ := nonempty_nearestPts_of_isClosed hS₀_ne hS₀_cl u
    have hq₀_S : q₀ ∈ nearestPts S u := (hnearest_eq u hu).symm ▸ hq₀
    have hbd_pt : ∀ p ∈ nearestPts S u, ‖u - p‖ ≤ 2 * δ := fun p hp ↦ by
      have := hp.2 xBar hS.1; have hu_δ := Metric.mem_ball.1 hu; rw [← dist_eq_norm]; linarith
    have hsub_u : (nearestPts S u).Subsingleton := fun p₁ hp₁ p₂ hp₂ ↦ by
      have h0 := hcoerc (((hnearest_eq u hu) ▸ hp₁).1) (((hnearest_eq u hu) ▸ hp₂).1)
        (innerFrechetNormalCone_subset_innerLimitingNormalCone S p₁
          (sub_mem_innerFrechetNormalCone_of_mem_nearestPts hp₁)) (hbd_pt p₁ hp₁)
        (innerFrechetNormalCone_subset_innerLimitingNormalCone S p₂
          (sub_mem_innerFrechetNormalCone_of_mem_nearestPts hp₂)) (hbd_pt p₂ hp₂)
      rw [sub_self, norm_zero, mul_zero] at h0; exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)
    have hPu_mem : P u ∈ nearestPts S u := mem_nearestPts_iff.2 (Metric.mem_metricProjSet_iff.1
      (Metric.nearestPointProj_mem_metricProjSet
        ⟨q₀, Metric.mem_metricProjSet_iff.2 (mem_nearestPts_iff.1 hq₀_S)⟩))
    exact ⟨Subset.antisymm (fun y hy ↦ mem_singleton_iff.2 (hsub_u hy hPu_mem))
      (singleton_subset_iff.2 hPu_mem), ((hnearest_eq u hu) ▸ hPu_mem).1, hbd_pt _ hPu_mem⟩
  have hP_lip_W : LipschitzOnWith 2 P W :=
    LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ ↦ by
      obtain ⟨hs₁, hS₀₁, hbd₁⟩ := hP_W u₁ hu₁; obtain ⟨hs₂, hS₀₂, hbd₂⟩ := hP_W u₂ hu₂
      rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm]
      exact hcoerc hS₀₁ hS₀₂
        (innerFrechetNormalCone_subset_innerLimitingNormalCone S _
          (sub_mem_innerFrechetNormalCone_of_mem_nearestPts (hs₁ ▸ mem_singleton _))) hbd₁
        (innerFrechetNormalCone_subset_innerLimitingNormalCone S _
          (sub_mem_innerFrechetNormalCone_of_mem_nearestPts (hs₂ ▸ mem_singleton _))) hbd₂
  let V : Set H := W ∩ P ⁻¹' W
  have hV_open : IsOpen V :=
    hP_lip_W.continuousOn.isOpen_inter_preimage Metric.isOpen_ball Metric.isOpen_ball
  have hxBar_W : xBar ∈ W := Metric.mem_ball_self hδ_pos
  have hPxBar : P xBar = xBar := (singleton_eq_singleton_iff.1
    ((nearestPts_eq_singleton_of_mem hS.1).symm.trans (hP_W xBar hxBar_W).1)).symm
  refine ⟨V, 2, P, hV_open, ⟨hxBar_W, by simp [hPxBar, hxBar_W]⟩, fun u hu ↦ (hP_W u hu.1).1,
    hP_lip_W.mono inter_subset_left, fun u hu ↦ ?_, fun x hx v hv ↦ ?_⟩
  · have hPu_S : P u ∈ S := ((hP_W u hu.1).2.1).1
    have hPPu : P (P u) = P u := (singleton_eq_singleton_iff.1
      ((nearestPts_eq_singleton_of_mem hPu_S).symm.trans (hP_W (P u) hu.2).1)).symm
    exact ⟨hPu_S, hu.2, by change P (P u) ∈ W; rw [hPPu]; exact hu.2⟩
  · refine ⟨fun hnorm ↦ ?_, fun heq ↦ ?_⟩
    · obtain ⟨hs_v, hS₀_v, hbd_v⟩ := hP_W v hv.1
      have hx_S₀ : x ∈ S₀ := ⟨hx.1, Metric.mem_closedBall.2 <|
        (Metric.mem_ball.1 hx.2.1).le.trans ((min_le_left _ _).trans (by linarith))⟩
      have hvx_bd : ‖v - x‖ ≤ 2 * δ := (norm_sub_le_norm_sub_add_norm_sub v xBar x).trans <| by
        have h1 : ‖v - xBar‖ ≤ δ := by simpa [dist_eq_norm] using (Metric.mem_ball.1 hv.1).le
        have h2 : ‖xBar - x‖ ≤ δ := by
          rw [norm_sub_rev]; simpa [dist_eq_norm] using (Metric.mem_ball.1 hx.2.1).le
        linarith
      have h0 := hcoerc hx_S₀ hS₀_v hnorm hvx_bd
        (innerFrechetNormalCone_subset_innerLimitingNormalCone S _
          (sub_mem_innerFrechetNormalCone_of_mem_nearestPts (hs_v ▸ mem_singleton _))) hbd_v
      rw [sub_self, norm_zero, mul_zero] at h0; exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)
    · rw [heq]
      exact innerFrechetNormalCone_subset_innerLimitingNormalCone S _
        (sub_mem_innerFrechetNormalCone_of_mem_nearestPts ((hP_W v hv.1).1 ▸ mem_singleton _))

private lemma ray_extension_nearestPointProj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {S : Set H} (hS : IsClosed S) {xBar p v : H}
    {r s₀ : ℝ} (hxBar : xBar ∈ S)
    (hunp : Metric.closedBall xBar (3 * r) ⊆ Metric.unpSet S)
    (hp_ball : p ∈ Metric.closedBall xBar r) (hv_unit : ‖v‖ = 1)
    (hs₀_pos : 0 < s₀) (hs₀_lt : s₀ < r)
    (hp_proj₀ : Metric.nearestPointProj S (p + s₀ • v) = p) :
    Metric.nearestPointProj S (p + r • v) = p := by
  let π := Metric.nearestPointProj S; have hS_ne : S.Nonempty := ⟨xBar, hxBar⟩
  have hπ_cont : ContinuousOn π (Metric.closedBall xBar (3 * r)) := fun y hy ↦
    (Metric.continuousAt_nearestPointProj hS_ne hS (hunp hy)).continuousWithinAt
  let I : Set ℝ := {s ∈ Icc (0 : ℝ) r | π (p + s • v) = p}
  have hs₀_I : s₀ ∈ I := ⟨⟨hs₀_pos.le, hs₀_lt.le⟩, hp_proj₀⟩
  have hI_bdd : BddAbove I := ⟨r, fun _ hs ↦ hs.1.2⟩
  let sStar : ℝ := sSup I
  have hsStar_pos : 0 < sStar := hs₀_pos.trans_le (le_csSup hI_bdd hs₀_I)
  have hsStar_le : sStar ≤ r := csSup_le ⟨s₀, hs₀_I⟩ fun _ hs ↦ hs.1.2
  have hray_in :
      ∀ s ∈ Icc (0 : ℝ) r, p + s • v ∈ Metric.closedBall xBar (3 * r) := fun s hs ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hp_d : ‖p - xBar‖ ≤ r := by simpa [dist_eq_norm] using Metric.mem_closedBall.1 hp_ball
    calc ‖p + s • v - xBar‖ ≤ ‖p - xBar‖ + ‖s • v‖ := by
          rw [show p + s • v - xBar = (p - xBar) + s • v by abel]; exact norm_add_le _ _
      _ = ‖p - xBar‖ + s := by rw [norm_smul, Real.norm_of_nonneg hs.1, hv_unit, mul_one]
      _ ≤ 3 * r := by linarith [hs.2]
  have hI_cl : IsClosed I :=
    (hπ_cont.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      hray_in).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hsStar_I : sStar ∈ I := hI_cl.csSup_mem ⟨s₀, hs₀_I⟩ hI_bdd
  by_contra hne_r
  have hsStar_lt : sStar < r := lt_of_le_of_ne hsStar_le (fun h ↦ hne_r (h ▸ hsStar_I.2))
  let c : H := p + sStar • v; let δ : ℝ := (r - sStar) / 2
  have hδ_pos : 0 < δ := half_pos (sub_pos.2 hsStar_lt)
  have hB_sub : Metric.closedBall c δ ⊆ Metric.closedBall xBar (3 * r) := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hyc : ‖y - c‖ ≤ δ := by simpa [dist_eq_norm] using Metric.mem_closedBall.1 hy
    have hp_d : ‖p - xBar‖ ≤ r := by simpa [dist_eq_norm] using Metric.mem_closedBall.1 hp_ball
    calc ‖y - xBar‖ ≤ ‖(y - c) + (p - xBar)‖ + ‖sStar • v‖ := by
          rw [show y - xBar = (y - c) + (p - xBar) + sStar • v by dsimp [c]; abel]
          exact norm_add_le _ _
      _ ≤ ‖y - c‖ + ‖p - xBar‖ + sStar := by
          rw [norm_smul, Real.norm_of_nonneg hsStar_pos.le, hv_unit, mul_one]
          linarith [norm_add_le (y - c) (p - xBar)]
      _ ≤ 3 * r := by linarith [show δ = (r - sStar) / 2 from rfl]
  have hc_proj : Metric.nearestPointProj S c = p := hsStar_I.2
  have hp_c := Metric.mem_metricProjSet_iff.1 (hc_proj ▸
    Metric.nearestPointProj_mem_metricProjSet (Metric.metricProjSet_nonempty hS_ne hS c))
  have hc_dist : ∀ q ∈ S, sStar ≤ ‖c - q‖ := fun q hq ↦ by
    have h1 := hp_c.2 q hq
    have hcp : dist c p = sStar := by
      dsimp [c]; rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hsStar_pos.le, hv_unit, mul_one]
    rwa [hcp, dist_eq_norm] at h1
  let G : H → H := fun y ↦ c + δ • (‖c - π y‖⁻¹ • (c - π y))
  have hc_ne : ∀ y : H, ‖c - π y‖ ≠ 0 := fun y ↦ (hsStar_pos.trans_le
    (hc_dist (π y) (Metric.nearestPointProj_mem (Metric.metricProjSet_nonempty hS_ne hS y)))).ne'
  have hG_maps : MapsTo G (Metric.closedBall c δ) (Metric.closedBall c δ) := fun y _ ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]; dsimp [G]
    rw [add_sub_cancel_left, norm_smul, norm_smul, Real.norm_of_nonneg hδ_pos.le,
      Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)), inv_mul_cancel₀ (hc_ne y), mul_one]
  have hsub_c : ContinuousOn (fun y ↦ c - π y) (Metric.closedBall c δ) :=
    continuousOn_const.sub (hπ_cont.mono hB_sub)
  have hG_cont : ContinuousOn G (Metric.closedBall c δ) :=
    continuousOn_const.add
      (continuousOn_const.smul ((hsub_c.norm.inv₀ fun y _ ↦ hc_ne y).smul hsub_c))
  obtain ⟨⟨y₀, _⟩, hfix⟩ := TauCeti.brouwerFixedPoint_closedBall c hδ_pos.le
    ⟨hG_maps.restrict G _ _, hG_cont.mapsToRestrict hG_maps⟩
  have hy₀_eq : G y₀ = y₀ := congrArg Subtype.val hfix
  let q := π y₀
  have hq_mp : q ∈ Metric.metricProjSet S y₀ :=
    Metric.nearestPointProj_mem_metricProjSet (Metric.metricProjSet_nonempty hS_ne hS y₀)
  let L : ℝ := ‖c - q‖
  have hL_pos : 0 < L := hsStar_pos.trans_le
    (hc_dist q (Metric.nearestPointProj_mem (Metric.metricProjSet_nonempty hS_ne hS y₀)))
  let t : ℝ := L / (L + δ)
  have ht_Ico : t ∈ Ico (0 : ℝ) 1 :=
    ⟨div_nonneg hL_pos.le (by positivity), (div_lt_one (by positivity)).2 (by linarith)⟩
  have hcombo : (1 - t) • q + t • y₀ = c := by
    have hyq : y₀ - q = ((L + δ) / L) • (c - q) := by
      have h1 : y₀ = c + (δ / L) • (c - q) := by
        simpa [G, q, L, smul_smul, div_eq_mul_inv] using hy₀_eq.symm
      rw [h1, show c + (δ / L) • (c - q) - q = (1 : ℝ) • (c - q) + (δ / L) • (c - q) by
        rw [one_smul]; abel, ← add_smul, show 1 + δ / L = (L + δ) / L by field_simp [hL_pos.ne']]
    rw [show (1 - t) • q + t • y₀ = q + t • (y₀ - q) by
          rw [sub_smul, one_smul, smul_sub]; abel,
      hyq, smul_smul, show t * ((L + δ) / L) = 1 by dsimp [t]; field_simp [hL_pos.ne'],
      one_smul, add_sub_cancel]
  have hqp : π y₀ = p := by
    have h1 := Metric.nearestPointProj_combo_eq hq_mp ht_Ico
    rw [hcombo] at h1; exact h1.symm.trans hc_proj
  have hy₀_ray : y₀ = p + (sStar + δ) • v := by
    have hcq : c - q = sStar • v := by change c - π y₀ = sStar • v; dsimp [c]; rw [hqp]; abel
    have hL_eq : L = sStar := by
      dsimp [L]; rw [hcq, norm_smul, Real.norm_of_nonneg hsStar_pos.le, hv_unit, mul_one]
    have h1 : y₀ = c + δ • (L⁻¹ • (c - q)) := by simpa [G, q, L] using hy₀_eq.symm
    rw [h1, hcq, hL_eq, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hsStar_pos.ne', mul_one]
    dsimp [c]; rw [add_smul]; abel
  have hnew_I : sStar + δ ∈ I :=
    ⟨⟨by positivity, by dsimp [δ]; linarith⟩, by rw [← hy₀_ray]; exact hqp⟩
  exact (not_lt_of_ge (le_csSup hI_bdd hnew_I)) (by linarith)

/-- **Poliquin–Rockafellar–Thibault single-valued projection characterization**: in a
finite-dimensional real inner product space `H`, a closed subset `S` containing `xBar` is
prox-regular at `xBar` if and only if `nearestPts S u` has at most one element for all `u` in a
neighborhood of `xBar`. -/
theorem isProxRegularSetAt_iff_eventually_subsingleton_nearestPts {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {S : Set H} (hS : IsClosed S) {xBar : H} (hxBar : xBar ∈ S) :
    IsProxRegularSetAt S xBar ↔ ∀ᶠ u in 𝓝 xBar, (nearestPts S u).Subsingleton := by
  refine ⟨fun hprox ↦ ?_, fun hsub ↦ ?_⟩
  · obtain ⟨V, _, P, hV, hxV, hsing, _, _, _⟩ := hprox.exists_proxNormal_nhds
    filter_upwards [hV.mem_nhds hxV] with u hu; rw [hsing u hu]; exact subsingleton_singleton
  · obtain ⟨R₀, hR₀, hball₀⟩ := Metric.mem_nhds_iff.1 hsub
    let r : ℝ := R₀ / 4; have hr : 0 < r := by dsimp [r]; positivity
    have hS_ne : S.Nonempty := ⟨xBar, hxBar⟩
    have hunp : Metric.closedBall xBar (3 * r) ⊆ Metric.unpSet S := fun u hu ↦ by
      obtain ⟨p, hp⟩ := nonempty_nearestPts_of_isClosed hS_ne hS u
      have hsub_u := hball₀ (Metric.mem_ball.2
        ((Metric.mem_closedBall.1 hu).trans_lt (by dsimp [r]; linarith)))
      rw [Metric.mem_unpSet_iff, Metric.hasUniqueNearestPoint_iff]
      exact ⟨p, Metric.mem_metricProjSet_iff.2 (mem_nearestPts_iff.1 hp), fun q hq ↦
        hsub_u (mem_nearestPts_iff.2 (Metric.mem_metricProjSet_iff.1 hq)) hp⟩
    have hfre_ineq : ∀ x ∈ S ∩ Metric.closedBall xBar (r / 2), ∀ x' ∈ S,
        ∀ u ∈ innerFrechetNormalCone S x,
          ⟪u, x' - x⟫_ℝ ≤ ((1 / r) / 2) * ‖u‖ * ‖x' - x‖ ^ 2 := by
      intro x hx x' hx' u₀ hu₀
      by_cases hu₀_zero : u₀ = 0
      · simp [hu₀_zero]
      · have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.2 hu₀_zero
        let u : H := ‖u₀‖⁻¹ • u₀
        have hu_unit : ‖u‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hu₀_pos.le),
            inv_mul_cancel₀ hu₀_pos.ne']
        have hu_fn : u ∈ innerFrechetNormalCone S x :=
          smul_mem_innerFrechetNormalCone (inv_nonneg.2 hu₀_pos.le) hu₀
        let π := Metric.nearestPointProj S
        let t : ℕ → ℝ := fun k ↦ min (r / 4) (((k : ℝ) + 1)⁻¹)
        have ht_pos : ∀ k, 0 < t k := fun k ↦ lt_min (by positivity) (by positivity)
        have ht_le : ∀ k, t k ≤ r / 4 := fun _ ↦ min_le_left _ _
        have ht0 : Tendsto t atTop (𝓝 0) :=
          squeeze_zero (fun k ↦ (ht_pos k).le) (fun _ ↦ min_le_right _ _)
            (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        let y : ℕ → H := fun k ↦ x + t k • u; let p : ℕ → H := fun k ↦ π (y k)
        have hp_k : ∀ k, p k ∈ S ∧ ∀ z ∈ S, dist (y k) (p k) ≤ dist (y k) z := fun k ↦
          Metric.mem_metricProjSet_iff.1
            (Metric.nearestPointProj_mem_metricProjSet
              (Metric.metricProjSet_nonempty hS_ne hS _))
        have hyp_le : ∀ k, ‖y k - p k‖ ≤ t k := fun k ↦ by
          have h1 := (hp_k k).2 x hx.1
          rwa [show dist (y k) x = t k by
            dsimp [y]; rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (ht_pos k).le, hu_unit, mul_one], dist_eq_norm] at h1
        have hpx_le : ∀ k, ‖p k - x‖ ≤ 2 * t k := fun k ↦ by
          calc ‖p k - x‖ ≤ ‖y k - x‖ + ‖y k - p k‖ := by
                rw [show p k - x = (y k - x) - (y k - p k) by abel]; exact norm_sub_le _ _
            _ ≤ 2 * t k := by
                have hyx : ‖y k - x‖ = t k := by
                  dsimp [y]; rw [add_sub_cancel_left, norm_smul,
                    Real.norm_of_nonneg (ht_pos k).le, hu_unit, mul_one]
                linarith [hyp_le k]
        have hp_lim : Tendsto p atTop (𝓝 x) := tendsto_iff_norm_sub_tendsto_zero.2 <|
          squeeze_zero (fun _ ↦ norm_nonneg _) hpx_le (by simpa using ht0.const_mul 2)
        have hpx_o : Tendsto (fun k ↦ (t k)⁻¹ * ‖p k - x‖) atTop (𝓝 0) := by
          rw [Metric.tendsto_atTop]; intro ε hε
          obtain ⟨δ, hδ, hfn_ball⟩ := (mem_innerFrechetNormalCone_iff_exists_pos.1 hu_fn).2
            (ε / 4) (by positivity)
          obtain ⟨N, hN⟩ := eventually_atTop.1 (hp_lim.eventually (Metric.ball_mem_nhds x hδ))
          refine ⟨N, fun k hk ↦ ?_⟩
          rw [Real.dist_eq, sub_zero, abs_of_nonneg
            (mul_nonneg (inv_nonneg.2 (ht_pos k).le) (norm_nonneg _))]
          by_cases hpk_eq : p k = x
          · simp [hpk_eq, hε]
          · have hpk_pos : 0 < ‖p k - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hpk_eq)
            have hexp : ‖y k - p k‖ ^ 2 =
                (t k) ^ 2 - 2 * t k * ⟪u, p k - x⟫_ℝ + ‖p k - x‖ ^ 2 := by
              rw [show y k - p k = t k • u - (p k - x) by dsimp [y]; abel, norm_sub_sq_real,
                norm_smul, Real.norm_of_nonneg (ht_pos k).le, hu_unit, mul_one,
                real_inner_smul_left]; ring
            have hinner_le : ⟪u, p k - x⟫_ℝ ≤ (ε / 4) * ‖p k - x‖ :=
              hfn_ball (p k) (hp_k k).1
                (by simpa [dist_eq_norm] using Metric.mem_ball.1 (hN k hk))
            have hquad_pk : ‖p k - x‖ ^ 2 ≤ t k * (ε / 2) * ‖p k - x‖ := by
              nlinarith [ht_pos k, hyp_le k, norm_nonneg (y k - p k)]
            have hlin_pk : ‖p k - x‖ ≤ t k * (ε / 2) := by
              rw [sq] at hquad_pk; exact le_of_mul_le_mul_right hquad_pk hpk_pos
            exact ((mul_le_mul_of_nonneg_left hlin_pk (inv_nonneg.2 (ht_pos k).le)).trans_eq
              (inv_mul_cancel_left₀ (ht_pos k).ne' (ε / 2))).trans_lt (half_lt_self hε)
        let w : ℕ → H := fun k ↦ (t k)⁻¹ • (y k - p k)
        have hw_lim : Tendsto w atTop (𝓝 u) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]; refine hpx_o.congr fun k ↦ ?_
          have hvec : w k - u = -((t k)⁻¹ • (p k - x)) := by
            dsimp [w, y]; rw [smul_sub, smul_add, inv_smul_smul₀ (ht_pos k).ne', smul_sub]; abel
          rw [hvec, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (ht_pos k).le)]
        have hw_norm : Tendsto (fun k ↦ ‖w k‖) atTop (𝓝 1) := by simpa [hu_unit] using hw_lim.norm
        let v : ℕ → H := fun k ↦ ‖y k - p k‖⁻¹ • (y k - p k)
        have hv_eq : ∀ k, v k = ‖w k‖⁻¹ • w k := fun k ↦ by
          dsimp [v, w]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (ht_pos k).le),
            mul_inv_rev, inv_inv, smul_smul, mul_assoc, mul_inv_cancel₀ (ht_pos k).ne', mul_one]
        have hv_lim : Tendsto v atTop (𝓝 u) := by
          simpa [← hv_eq] using (hw_norm.inv₀ one_ne_zero).smul hw_lim
        have hev_ineq : ∀ᶠ k in atTop,
            ⟪v k, x' - p k⟫_ℝ ≤ ((1 / r) / 2) * ‖x' - p k‖ ^ 2 := by
          filter_upwards [hw_norm.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
            with k hk_gt
          have hyp_pos : 0 < ‖y k - p k‖ := by
            by_contra h0
            have hz : ‖y k - p k‖ = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg _)
            have hw0 : ‖w k‖ = 0 := by dsimp [w]; rw [norm_smul, hz, mul_zero]
            linarith [show (1 / 2 : ℝ) < ‖w k‖ from hk_gt]
          have hv_unit : ‖v k‖ = 1 := by
            dsimp [v]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hyp_pos.le),
              inv_mul_cancel₀ hyp_pos.ne']
          have hp_ball : p k ∈ Metric.closedBall xBar r := by
            rw [Metric.mem_closedBall, dist_eq_norm]
            have hx_d : ‖x - xBar‖ ≤ r / 2 := by
              simpa [dist_eq_norm] using Metric.mem_closedBall.1 hx.2
            exact (norm_sub_le_norm_sub_add_norm_sub (p k) x xBar).trans
              (by linarith [hpx_le k, ht_le k])
          have hp_proj0 : π (p k + ‖y k - p k‖ • v k) = p k := by
            rw [show p k + ‖y k - p k‖ • v k = y k by
              dsimp [v]; rw [smul_inv_smul₀ hyp_pos.ne', add_sub_cancel]]
          have hp_ray := ray_extension_nearestPointProj hS hxBar hunp hp_ball
            hv_unit hyp_pos ((hyp_le k).trans_lt (by linarith [ht_le k])) hp_proj0
          have hp_mp_r : p k ∈ Metric.metricProjSet S (p k + r • v k) := by
            have hm := Metric.nearestPointProj_mem_metricProjSet
              (Metric.metricProjSet_nonempty hS_ne hS (p k + r • v k))
            rwa [hp_ray] at hm
          have hq := (Metric.mem_metricProjSet_iff_inner_le_norm_sq.1 hp_mp_r).2 x' hx'
          rw [add_sub_cancel_left, real_inner_smul_left] at hq
          have hm := mul_le_mul_of_nonneg_left hq (inv_nonneg.2 (by positivity : 0 ≤ 2 * r))
          have hl : (2 * r)⁻¹ * (2 * (r * ⟪v k, x' - p k⟫_ℝ)) = ⟪v k, x' - p k⟫_ℝ := by
            field_simp [hr.ne']
          have hr' : (2 * r)⁻¹ * ‖x' - p k‖ ^ 2 = ((1 / r) / 2) * ‖x' - p k‖ ^ 2 := by
            field_simp [hr.ne']
          linarith
        have hu_ineq : ⟪u, x' - x⟫_ℝ ≤ ((1 / r) / 2) * ‖x' - x‖ ^ 2 :=
          le_of_tendsto_of_tendsto (hv_lim.inner (tendsto_const_nhds.sub hp_lim))
            (tendsto_const_nhds.mul (((tendsto_const_nhds.sub hp_lim).norm).pow 2)) hev_ineq
        have hm := mul_le_mul_of_nonneg_left hu_ineq hu₀_pos.le
        have hl : ‖u₀‖ * ⟪u, x' - x⟫_ℝ = ⟪u₀, x' - x⟫_ℝ := by
          dsimp [u]; rw [real_inner_smul_left, mul_inv_cancel_left₀ hu₀_pos.ne']
        linarith [show ‖u₀‖ * (((1 / r) / 2) * ‖x' - x‖ ^ 2) =
          ((1 / r) / 2) * ‖u₀‖ * ‖x' - x‖ ^ 2 by ring]
    refine (isProxRegularSetAt_iff_normal_ineq hS hxBar).2
      ⟨r / 4, by positivity, 1 / r, by positivity, fun x hx x' hx' v hv ↦ ?_⟩
    obtain ⟨xseq, vseq, hxS_seq, hx_lim, hv_lim, hv_fn⟩ :=
      mem_innerLimitingNormalCone_iff_exists_seq.1 hv
    have hx_ball : x ∈ Metric.ball xBar (r / 2) :=
      Metric.mem_ball.2 <| (Metric.mem_closedBall.1 hx.2).trans_lt (by linarith)
    have hev : ∀ᶠ n in atTop,
        ⟪vseq n, x' - xseq n⟫_ℝ ≤ ((1 / r) / 2) * ‖vseq n‖ * ‖x' - xseq n‖ ^ 2 := by
      filter_upwards [hx_lim.eventually (Metric.isOpen_ball.mem_nhds hx_ball)] with n hn
      exact hfre_ineq (xseq n) ⟨hxS_seq n, Metric.ball_subset_closedBall hn⟩ x' hx'.1
        (vseq n) (hv_fn n)
    exact le_of_tendsto_of_tendsto (hv_lim.inner (tendsto_const_nhds.sub hx_lim))
      ((tendsto_const_nhds.mul hv_lim.norm).mul
        (((tendsto_const_nhds.sub hx_lim).norm).pow 2)) hev

/-! ### 3. Concrete Planar Prox-Regularity Witnesses -/

/-- Concrete positive witness: the unit circle `{z : EuclideanSpace ℝ (Fin 2) | ‖z‖ ^ 2 - 1 = 0}`
is prox-regular at `EuclideanSpace.single 0 1`. -/
theorem isProxRegularSetAt_unitCircle_e0 :
    IsProxRegularSetAt {z : EuclideanSpace ℝ (Fin 2) | ‖z‖ ^ 2 - 1 = 0}
      (EuclideanSpace.single 0 1) := by
  let E2 := EuclideanSpace ℝ (Fin 2); let E1 := EuclideanSpace ℝ (Fin 1)
  let e₀ : E2 := EuclideanSpace.single 0 1
  let C : Set E2 := {z : E2 | ‖z‖ ^ 2 - 1 = 0}
  let V : Set E2 := {0}ᶜ
  let ι1 : ℝ →L[ℝ] E1 :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (EuclideanSpace.single 0 (1 : ℝ))
  let φ : E2 → ℝ := fun z ↦ ‖z‖ ^ 2 - 1
  let Ψ : E2 → E1 := fun z ↦ ι1 (φ z)
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [show e₀ = PiLp.single 2 (0 : Fin 2) (1 : ℝ) from rfl, PiLp.norm_single, norm_one]
  have he₀_C : e₀ ∈ C := by simp [C, he₀_norm]
  have he₀_V : e₀ ∈ V := by
    rw [mem_compl_iff, mem_singleton_iff]
    intro h0; rw [h0, norm_zero] at he₀_norm; exact zero_ne_one he₀_norm
  have hι1_zero : ∀ r : ℝ, ι1 r = 0 ↔ r = 0 := fun r ↦ by
    rw [show ι1 r = r • PiLp.single 2 (0 : Fin 1) (1 : ℝ) from rfl, smul_eq_zero,
      PiLp.single_eq_zero_iff]
    simp
  have hφ_cd : ContDiff ℝ 2 φ := (contDiff_norm_sq ℝ).sub contDiff_const
  have hΨ_cd : ContDiffOn ℝ 2 Ψ V := (ι1.contDiff.comp hφ_cd).contDiffOn
  have hCV : C ∩ V = {z ∈ V | Ψ z = 0} := by
    ext z; simp only [C, Ψ, φ, mem_inter_iff, mem_ofPred_eq, hι1_zero]; tauto
  have hsurj : ∀ z ∈ V, Function.Surjective (fderiv ℝ Ψ z) := fun z hz y ↦ by
    have hz_ne : z ≠ 0 := mem_compl_singleton_iff.1 hz
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 hz_ne
    have hfd : HasFDerivAt Ψ (ι1.comp ((2 : ℕ) • innerSL ℝ z)) z :=
      ι1.hasFDerivAt.comp z ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.sub_const 1)
    rw [hfd.fderiv]
    refine ⟨(y 0 / (2 * ‖z‖ ^ 2)) • z, ?_⟩
    have hval : ((2 : ℕ) • innerSL ℝ z) ((y 0 / (2 * ‖z‖ ^ 2)) • z) = y 0 := by
      simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
        real_inner_smul_right, real_inner_self_eq_norm_sq, nsmul_eq_mul, Nat.cast_ofNat]
      field_simp [hz_pos.ne']
    rw [ContinuousLinearMap.comp_apply, hval]
    ext i; fin_cases i
    simp only [ι1, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
    rw [Fin.zero_eta, WithLp.ofLp_smul, Pi.smul_apply,
      show EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = PiLp.single 2 0 1 from rfl,
      PiLp.ofLp_single, Pi.single_eq_same, smul_eq_mul, mul_one]
  have hsub : IsSubmanifoldAround 2 C e₀ :=
    ⟨he₀_C, 1, V, Ψ, isClosed_singleton.isOpen_compl, he₀_V, hΨ_cd, hCV, hsurj⟩
  exact hsub.isProxRegularSetAt

/-- Concrete negative witness: the closed nonconvex union of coordinate axes
`{z : EuclideanSpace ℝ (Fin 2) | z 0 = 0 ∨ z 1 = 0}` is *not* prox-regular at `0`. -/
theorem not_isProxRegularSetAt_nonconvexCorner_zero :
    ¬ IsProxRegularSetAt {z : EuclideanSpace ℝ (Fin 2) | z 0 = 0 ∨ z 1 = 0} 0 := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let S : Set E2 := {z : E2 | z 0 = 0 ∨ z 1 = 0}
  have hS_cl : IsClosed S := by
    have heq : S = {z : E2 | z 0 = 0} ∪ {z : E2 | z 1 = 0} := rfl
    rw [heq]
    exact (isClosed_eq (PiLp.continuous_apply 2 _ 0) continuous_const).union
      (isClosed_eq (PiLp.continuous_apply 2 _ 1) continuous_const)
  have h0_S : (0 : E2) ∈ S := Or.inl rfl
  intro hprox
  have hev := (isProxRegularSetAt_iff_eventually_subsingleton_nearestPts hS_cl h0_S).1 hprox
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hev
  let t : ℝ := r / 4
  have ht : 0 < t := by dsimp [t]; positivity
  let p₀ : E2 := EuclideanSpace.single 0 t
  let p₁ : E2 := EuclideanSpace.single 1 t
  let u : E2 := p₀ + p₁
  have hp₀_norm : ‖p₀‖ = t := by rw [PiLp.norm_single, Real.norm_of_nonneg ht.le]
  have hp₁_norm : ‖p₁‖ = t := by rw [PiLp.norm_single, Real.norm_of_nonneg ht.le]
  have hu_ball : u ∈ Metric.ball (0 : E2) r := by
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖p₀ + p₁‖ ≤ ‖p₀‖ + ‖p₁‖ := norm_add_le _ _
      _ = 2 * t := by linarith [hp₀_norm, hp₁_norm]
      _ < r := by dsimp [t]; linarith
  have hdist_lb : ∀ z ∈ S, t ≤ dist u z := fun z hz ↦ by
    rw [dist_eq_norm]
    rcases hz with hz0 | hz1
    · have hu0 : (u - z) 0 = t := by
        change p₀ 0 + p₁ 0 - z 0 = t; simp [p₀, p₁, hz0]
      have hle := PiLp.norm_apply_le (u - z) 0
      rwa [hu0, Real.norm_of_nonneg ht.le] at hle
    · have hu1 : (u - z) 1 = t := by
        change p₀ 1 + p₁ 1 - z 1 = t; simp [p₀, p₁, hz1]
      have hle := PiLp.norm_apply_le (u - z) 1
      rwa [hu1, Real.norm_of_nonneg ht.le] at hle
  have hp₀_near : p₀ ∈ nearestPts S u := by
    rw [mem_nearestPts_iff]
    refine ⟨Or.inr (by simp [p₀]), fun z hz ↦ ?_⟩
    have hd : dist u p₀ = t := by
      dsimp [u]; rw [dist_eq_norm, add_sub_cancel_left, hp₁_norm]
    rw [hd]; exact hdist_lb z hz
  have hp₁_near : p₁ ∈ nearestPts S u := by
    rw [mem_nearestPts_iff]
    refine ⟨Or.inl (by simp [p₁]), fun z hz ↦ ?_⟩
    have hd : dist u p₁ = t := by
      dsimp [u]; rw [dist_eq_norm, add_sub_cancel_right, hp₀_norm]
    rw [hd]; exact hdist_lb z hz
  have heq : p₀ = p₁ := (hball hu_ball) hp₀_near hp₁_near
  have h01 : p₀ 0 = p₁ 0 := congrArg (fun w : E2 ↦ w 0) heq
  exact ht.ne' (by simpa [p₀, p₁] using h01)

end ProxRegularSets

end VariationalAnalysis
