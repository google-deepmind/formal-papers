module

public import PaperLib.Analysis.Matrix.SparsityNorm
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Subspace-Constrained Proximal-Linearized Minimization and Matrix $\ell_1$ Subdifferentials

This module develops two general pieces of first-order nonsmooth optimization infrastructure on real
Hilbert spaces and finite real matrix spaces equipped with the Frobenius inner product:

1. **Subspace-constrained proximal-linearized minimization** (`namespace Optimization`):
   given a linear slope `g : H`, stepsize `η : ℝ`, convex regularizer `r : H → ℝ`, base point
   `x : H`, and linear subspace `S : Submodule ℝ H`, we analyze the proximal-linearized objective
   `d ↦ ⟪g, d⟫_ℝ + (1 / (2 * η)) * ‖d‖ ^ 2 + r (x + d)` on `S`: `η⁻¹`-strong convexity, quadratic
   growth and zero-step sufficient decrease, uniqueness of minimizers, finite-dimensional existence
   and uniqueness, the normal cone identity `N_S(d) = Sᗮ`, and exact first-order optimality via the
   orthogonal projection `S.starProjection` and `VariationalAnalysis.clarkeGradSubdiff`.
2. **Entrywise matrix $\ell_1$ subdifferential and soft-thresholding** (`namespace Matrix`):
   entrywise matrix soft-thresholding `Matrix.entrySoftThreshold`, exact unconstrained proximal
   minimization for `μ * X.entryL1Norm` in both standard and displaced linear-quadratic forms,
   convexity and local Lipschitzness of `X ↦ μ * X.entryL1Norm`, exact characterization of
   `VariationalAnalysis.clarkeGradSubdiff (fun X ↦ μ * X.entryL1Norm) Z` in both
   `V i j * Z i j = μ * |Z i j|` and signed forms, and the Frobenius norm bound
   `‖V‖ ≤ μ * √(|m| * |n|)`.
3. **Nontrivial witnesses**: concrete `Matrix (Fin 2) (Fin 1) ℝ` witnesses exhibiting a unique
   nonzero subspace proximal step, exact entrywise soft-thresholding across active and deadzone
   coordinates, and separation between elements inside and outside `clarkeGradSubdiff`.

## Main declarations

- `Optimization.subspaceProxLinearObj`, `Optimization.subspaceProxLinearObj_def`,
  `Optimization.subspaceProxLinearObj_zero`, `Optimization.continuous_subspaceProxLinearObj`:
  the subspace proximal-linearized objective and its basic properties.
- `Optimization.strongConvexOn_subspaceProxLinearObj`,
  `Optimization.subspaceProxLinearObj_add_half_inv_norm_sub_sq_le`,
  `Optimization.half_inv_norm_sq_le_subspaceProxLinearObj_zero_sub`,
  `Optimization.eq_of_isMinOn_subspaceProxLinearObj`,
  `Optimization.existsUnique_isMinOn_subspaceProxLinearObj`:
  strong convexity, quadratic growth, zero-step decrease, uniqueness, and finite-dimensional
  existence and uniqueness.
- `Optimization.convexNormalCone_submodule_eq_orthogonal`,
  `Optimization.isMinOn_subspaceProxLinearObj_iff_exists_mem_clarkeGradSubdiff`,
  `Optimization.isMinOn_subspaceProxLinearObj_zero_iff`:
  normal cone of a submodule and exact projected Clarke first-order optimality conditions.
- `Matrix.entrySoftThreshold`, `Matrix.entrySoftThreshold_def`, `Matrix.entrySoftThreshold_apply`,
  `Matrix.entrySoftThreshold_zero_left`, `Matrix.entrySoftThreshold_neg`,
  `Matrix.entrySoftThreshold_zero_right_of_nonneg`:
  entrywise matrix soft-thresholding and its algebraic API.
- `Matrix.prox_gap_entrySoftThreshold`,
  `Matrix.isMinOn_prox_entryL1Norm_iff_eq_entrySoftThreshold`,
  `Matrix.isMinOn_proxLinear_entryL1Norm_iff`:
  exact proximal strong-convexity gap and unconstrained proximal minimization for
  `μ * X.entryL1Norm`.
- `Matrix.convexOn_mul_entryL1Norm`, `Matrix.isLocallyLipschitzAt_mul_entryL1Norm`,
  `Matrix.mem_clarkeGradSubdiff_mul_entryL1Norm_iff`,
  `Matrix.mem_clarkeGradSubdiff_mul_entryL1Norm_iff_sign`,
  `Matrix.norm_le_of_mem_clarkeGradSubdiff_mul_entryL1Norm`:
  exact Clarke generalized gradient characterization and Frobenius norm bound for
  `X ↦ μ * X.entryL1Norm`.
- `Matrix.exists_subspaceProxLinearObj_and_entrySoftThreshold_witness`,
  `Matrix.exists_notMem_clarkeGradSubdiff_mul_entryL1Norm`:
  concrete `Matrix (Fin 2) (Fin 1) ℝ` positive and negative witnesses.

## References

* Kaizhao Sun, X. Andy Sun, *A two-level distributed algorithm for nonconvex constrained
  optimization*, arXiv:1902.07654 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace Topology

/-! ### 1. Subspace-constrained proximal-linearized minimization -/

namespace Optimization

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The proximal-linearized objective
`d ↦ ⟪g, d⟫_ℝ + (1 / (2 * η)) * ‖d‖ ^ 2 + r (x + d)` on a real inner product space `H`. -/
noncomputable def subspaceProxLinearObj (g : H) (η : ℝ) (r : H → ℝ) (x d : H) : ℝ :=
  ⟪g, d⟫_ℝ + (1 / (2 * η)) * ‖d‖ ^ 2 + r (x + d)

/-- Definitional unfolding of `Optimization.subspaceProxLinearObj`. -/
theorem subspaceProxLinearObj_def (g : H) (η : ℝ) (r : H → ℝ) (x d : H) :
    subspaceProxLinearObj g η r x d = ⟪g, d⟫_ℝ + (1 / (2 * η)) * ‖d‖ ^ 2 + r (x + d) :=
  rfl

/-- At `d = 0`, `Optimization.subspaceProxLinearObj` evaluates to `r x`. -/
@[simp, grind =]
theorem subspaceProxLinearObj_zero (g : H) (η : ℝ) (r : H → ℝ) (x : H) :
    subspaceProxLinearObj g η r x 0 = r x := by
  simp [subspaceProxLinearObj_def]

/-- Continuity of `subspaceProxLinearObj g η r x` from continuity of `r`. -/
theorem continuous_subspaceProxLinearObj (g : H) (η : ℝ) {r : H → ℝ} (x : H)
    (hr : Continuous r) : Continuous (subspaceProxLinearObj g η r x) := by
  unfold subspaceProxLinearObj
  fun_prop

private lemma one_div_two_mul_eq_inv_div_two (η : ℝ) : 1 / (2 * η) = η⁻¹ / 2 := by
  rw [one_div, mul_inv, mul_comm, ← div_eq_mul_inv]

private lemma convexOn_comp_add_left {r : H → ℝ} (x : H) (hr : ConvexOn ℝ Set.univ r) :
    ConvexOn ℝ Set.univ (fun d : H ↦ r (x + d)) := by
  refine ⟨convex_univ, fun d₁ _ d₂ _ a b ha hb hab ↦ ?_⟩
  dsimp only
  have hcomb : x + (a • d₁ + b • d₂) = a • (x + d₁) + b • (x + d₂) := by
    have hx : x = (a + b) • x := by rw [hab, one_smul]
    calc
      x + (a • d₁ + b • d₂) = (a + b) • x + (a • d₁ + b • d₂) := by rw [← hx]
      _ = a • (x + d₁) + b • (x + d₂) := by rw [add_smul, smul_add, smul_add]; abel
  rw [hcomb]
  exact hr.2 trivial trivial ha hb hab

/-- If `0 < η` and `r : H → ℝ` is convex on `Set.univ`, then `subspaceProxLinearObj g η r x` is
`η⁻¹`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_subspaceProxLinearObj (g : H) {η : ℝ} (hη : 0 < η) {r : H → ℝ} (x : H)
    (hr : ConvexOn ℝ Set.univ r) :
    StrongConvexOn Set.univ η⁻¹ (subspaceProxLinearObj g η r x) := by
  rw [strongConvexOn_iff_convex]
  have hhalf : 1 / (2 * η) = η⁻¹ / 2 := by
    have h2η : 2 * η ≠ 0 := mul_ne_zero two_ne_zero hη.ne'
    field_simp [hη.ne', h2η]
  have hsub : (fun d : H ↦ subspaceProxLinearObj g η r x d - η⁻¹ / 2 * ‖d‖ ^ 2) =
      fun d : H ↦ ⟪g, d⟫_ℝ + r (x + d) := by
    ext d
    rw [subspaceProxLinearObj_def, hhalf]
    ring
  rw [hsub]
  have hlin : ConvexOn ℝ Set.univ (fun d : H ↦ ⟪g, d⟫_ℝ) :=
    (innerSL ℝ g).toLinearMap.convexOn convex_univ
  exact hlin.add (convexOn_comp_add_left x hr)

private lemma add_half_mul_norm_sub_sq_le_of_isMinOn {C : Set H} {m : ℝ} {F : H → ℝ} {dStar d : H}
    (hF : StrongConvexOn C m F) (hdStar : dStar ∈ C) (hmin : IsMinOn F C dStar) (hd : d ∈ C) :
    F dStar + (m / 2) * ‖d - dStar‖ ^ 2 ≤ F d := by
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      F dStar + (1 - t) * (m / 2 * ‖d - dStar‖ ^ 2) ≤ F d := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    have hmem : (1 - t) • dStar + t • d ∈ C :=
      hF.1 hdStar hd (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    have hle : F dStar ≤ F ((1 - t) • dStar + t • d) := hmin hmem
    have hsc := hF.2 hdStar hd (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul, norm_sub_rev dStar d] at hsc
    have hmul : t * (F dStar + (1 - t) * (m / 2 * ‖d - dStar‖ ^ 2)) ≤ t * F d := by linarith
    exact le_of_mul_le_mul_left hmul ht0
  have htend : Tendsto (fun t : ℝ ↦ F dStar + (1 - t) * (m / 2 * ‖d - dStar‖ ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (F dStar + (1 - 0) * (m / 2 * ‖d - dStar‖ ^ 2))) :=
    (by fun_prop : Continuous _).continuousWithinAt
  have hlim := le_of_tendsto htend hev
  simpa using hlim

/-- **Quadratic growth of subspace proximal minimizers**: if `0 < η`, `r : H → ℝ` is convex on
`Set.univ`, and `dStar ∈ S` minimizes `subspaceProxLinearObj g η r x` over a submodule
`S : Submodule ℝ H`, then for every `d ∈ S`,
`subspaceProxLinearObj g η r x dStar + (1 / (2 * η)) * ‖d - dStar‖ ^ 2 ≤
subspaceProxLinearObj g η r x d`. -/
theorem subspaceProxLinearObj_add_half_inv_norm_sub_sq_le {g : H} {η : ℝ} {r : H → ℝ} {x : H}
    {S : Submodule ℝ H} {dStar d : H} (hη : 0 < η) (hr : ConvexOn ℝ Set.univ r)
    (hdStar : dStar ∈ S) (hmin : IsMinOn (subspaceProxLinearObj g η r x) (S : Set H) dStar)
    (hd : d ∈ S) :
    subspaceProxLinearObj g η r x dStar + (1 / (2 * η)) * ‖d - dStar‖ ^ 2 ≤
      subspaceProxLinearObj g η r x d := by
  have hsc : StrongConvexOn (S : Set H) η⁻¹ (subspaceProxLinearObj g η r x) :=
    ⟨S.convex, fun a _ b _ s t hs ht hst ↦
      (strongConvexOn_subspaceProxLinearObj g hη x hr).2 trivial trivial hs ht hst⟩
  have hq := add_half_mul_norm_sub_sq_le_of_isMinOn hsc hdStar hmin hd
  rwa [one_div_two_mul_eq_inv_div_two]

/-- **Zero-step sufficient decrease**: if `0 < η`, `r : H → ℝ` is convex on `Set.univ`, and
`dStar ∈ S` minimizes `subspaceProxLinearObj g η r x` over a submodule `S : Submodule ℝ H`, then
`(1 / (2 * η)) * ‖dStar‖ ^ 2 ≤
subspaceProxLinearObj g η r x 0 - subspaceProxLinearObj g η r x dStar`. -/
theorem half_inv_norm_sq_le_subspaceProxLinearObj_zero_sub {g : H} {η : ℝ} {r : H → ℝ} {x : H}
    {S : Submodule ℝ H} {dStar : H} (hη : 0 < η) (hr : ConvexOn ℝ Set.univ r)
    (hdStar : dStar ∈ S) (hmin : IsMinOn (subspaceProxLinearObj g η r x) (S : Set H) dStar) :
    (1 / (2 * η)) * ‖dStar‖ ^ 2 ≤
      subspaceProxLinearObj g η r x 0 - subspaceProxLinearObj g η r x dStar := by
  have hq := subspaceProxLinearObj_add_half_inv_norm_sub_sq_le hη hr hdStar hmin S.zero_mem
  rw [zero_sub, norm_neg] at hq
  linarith

/-- **Uniqueness of subspace proximal minimizers**: for `0 < η` and convex `r : H → ℝ`, any two
minimizers `d₁, d₂ ∈ S` of `subspaceProxLinearObj g η r x` on `S` coincide. -/
theorem eq_of_isMinOn_subspaceProxLinearObj {g : H} {η : ℝ} {r : H → ℝ} {x : H}
    {S : Submodule ℝ H} {d₁ d₂ : H} (hη : 0 < η) (hr : ConvexOn ℝ Set.univ r)
    (hd₁ : d₁ ∈ S) (hd₂ : d₂ ∈ S)
    (hmin₁ : IsMinOn (subspaceProxLinearObj g η r x) (S : Set H) d₁)
    (hmin₂ : IsMinOn (subspaceProxLinearObj g η r x) (S : Set H) d₂) :
    d₁ = d₂ := by
  have hq := subspaceProxLinearObj_add_half_inv_norm_sub_sq_le hη hr hd₁ hmin₁ hd₂
  have hle : subspaceProxLinearObj g η r x d₂ ≤ subspaceProxLinearObj g η r x d₁ := hmin₂ hd₁
  have hpos : 0 < 1 / (2 * η) := by positivity
  have hsq : ‖d₂ - d₁‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) hpos
  have hnorm : ‖d₂ - d₁‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm)).symm

/-- **Convex normal cone of a submodule**: at every point `d ∈ S` of a submodule
`S : Submodule ℝ H`, `VariationalAnalysis.convexNormalCone (S : Set H) d = (Sᗮ : Set H)`. -/
theorem convexNormalCone_submodule_eq_orthogonal (S : Submodule ℝ H) {d : H} (hd : d ∈ S) :
    VariationalAnalysis.convexNormalCone (S : Set H) d = (Sᗮ : Set H) := by
  ext v
  rw [VariationalAnalysis.mem_convexNormalCone_iff, SetLike.mem_coe, SetLike.mem_coe,
    Submodule.mem_orthogonal]
  refine ⟨fun ⟨_, hv⟩ u hu ↦ ?_, fun hv ↦ ⟨hd, fun y hy ↦ ?_⟩⟩
  · have hpos : ⟪v, u⟫_ℝ ≤ 0 := by
      simpa [add_sub_cancel_left] using hv (d + u) (S.add_mem hd hu)
    have hneg : -⟪v, u⟫_ℝ ≤ 0 := by
      simpa [sub_sub_cancel_left, inner_neg_right] using hv (d - u) (S.sub_mem hd hu)
    rw [real_inner_comm]
    linarith
  · rw [real_inner_comm, hv (y - d) (S.sub_mem hy hd)]

private lemma hasStrictFDerivAt_quad_linear (g : H) (η : ℝ) (dStar : H) :
    HasStrictFDerivAt (fun d : H ↦ ⟪g, d⟫_ℝ + (1 / (2 * η)) * ‖d‖ ^ 2)
      (innerSL ℝ (g + η⁻¹ • dStar)) dStar := by
  have h1 : HasStrictFDerivAt (fun d : H ↦ ⟪g, d⟫_ℝ) (innerSL ℝ g) dStar :=
    (innerSL ℝ g).hasStrictFDerivAt
  have h2 : HasStrictFDerivAt (fun d : H ↦ (1 / (2 * η)) * ‖d‖ ^ 2)
      ((1 / (2 * η)) • (2 • innerSL ℝ dStar)) dStar :=
    (hasStrictFDerivAt_norm_sq dStar).const_mul (1 / (2 * η))
  convert h1.add h2 using 1
  ext v
  simp only [add_apply, smul_apply, innerSL_apply_apply, inner_add_left, real_inner_smul_left,
    smul_eq_mul]
  rw [one_div_two_mul_eq_inv_div_two]
  ring

private lemma clarkeGradSubdiff_comp_add_left {r : H → ℝ} {x dStar : H}
    (hr : ConvexOn ℝ Set.univ r) (hcont : ContinuousAt r (x + dStar)) :
    VariationalAnalysis.clarkeGradSubdiff (fun d : H ↦ r (x + d)) dStar =
      VariationalAnalysis.clarkeGradSubdiff r (x + dStar) := by
  have hcont_shift : ContinuousAt (fun d : H ↦ r (x + d)) dStar :=
    hcont.comp (continuous_const.add continuous_id).continuousAt
  rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn
      (convexOn_comp_add_left x hr) hcont_shift,
    VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hr hcont]
  ext v
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun h y ↦ ?_, fun h d ↦ ?_⟩
  · have hy := h (y - x)
    have hsub : y - x - dStar = y - (x + dStar) := by abel
    rwa [add_sub_cancel, hsub] at hy
  · have hd := h (x + d)
    have hsub : x + d - (x + dStar) = d - dStar := by abel
    rwa [hsub] at hd

end InnerProduct

section HilbertOptimality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **First-order optimality characterization on a subspace with orthogonal projection**:
for `0 < η`, convex `r : H → ℝ` continuous at `x + dStar`, and `dStar ∈ S`, `dStar` minimizes
`subspaceProxLinearObj g η r x` on `S` if and only if there exists
`v ∈ VariationalAnalysis.clarkeGradSubdiff r (x + dStar)` with
`S.starProjection (g + η⁻¹ • dStar + v) = 0`. -/
theorem isMinOn_subspaceProxLinearObj_iff_exists_mem_clarkeGradSubdiff {g : H} {η : ℝ}
    {r : H → ℝ} {x dStar : H} {S : Submodule ℝ H} [S.HasOrthogonalProjection]
    (hη : 0 < η) (hr : ConvexOn ℝ Set.univ r) (hcont : ContinuousAt r (x + dStar))
    (hdStar : dStar ∈ S) :
    IsMinOn (subspaceProxLinearObj g η r x) (S : Set H) dStar ↔
      ∃ v ∈ VariationalAnalysis.clarkeGradSubdiff r (x + dStar),
        S.starProjection (g + η⁻¹ • dStar + v) = 0 := by
  have hconv : ConvexOn ℝ Set.univ (subspaceProxLinearObj g η r x) :=
    strongConvexOn_zero.mp
      ((strongConvexOn_subspaceProxLinearObj g hη x hr).mono (inv_pos.mpr hη).le)
  have hcont_obj : ContinuousAt (subspaceProxLinearObj g η r x) dStar := by
    have hq : ContinuousAt (fun d : H ↦ ⟪g, d⟫_ℝ + (1 / (2 * η)) * ‖d‖ ^ 2) dStar :=
      (by fun_prop : Continuous _).continuousAt
    have hr' : ContinuousAt (fun d : H ↦ r (x + d)) dStar :=
      hcont.comp (continuous_const.add continuous_id).continuousAt
    exact hq.add hr'
  have hsplit : subspaceProxLinearObj g η r x =
      (fun d : H ↦ r (x + d)) + (fun d : H ↦ ⟪g, d⟫_ℝ + (1 / (2 * η)) * ‖d‖ ^ 2) := by
    ext d
    change ⟪g, d⟫_ℝ + (1 / (2 * η)) * ‖d‖ ^ 2 + r (x + d) =
      r (x + d) + (⟪g, d⟫_ℝ + (1 / (2 * η)) * ‖d‖ ^ 2)
    ring
  rw [VariationalAnalysis.isMinOn_iff_exists_neg_mem_convexNormalCone S.convex hconv hcont_obj
      hdStar,
    convexNormalCone_submodule_eq_orthogonal S hdStar, hsplit,
    VariationalAnalysis.clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt
      (hasStrictFDerivAt_quad_linear g η dStar),
    clarkeGradSubdiff_comp_add_left hr hcont]
  constructor
  · rintro ⟨w, hw, hneg⟩
    obtain ⟨v, hv, _, rfl, rfl⟩ := Set.mem_add.mp hw
    refine ⟨v, hv, ?_⟩
    have horth : g + η⁻¹ • dStar + v ∈ Sᗮ := by
      have hmem : v + (g + η⁻¹ • dStar) ∈ Sᗮ := neg_mem_iff.mp hneg
      simpa [add_comm, add_left_comm, add_assoc] using hmem
    rw [← Submodule.ker_starProjection S] at horth
    exact horth
  · rintro ⟨v, hv, hproj⟩
    refine ⟨v + (g + η⁻¹ • dStar), Set.add_mem_add hv rfl, ?_⟩
    have horth : g + η⁻¹ • dStar + v ∈ Sᗮ := by
      rw [← Submodule.ker_starProjection S]
      exact hproj
    have hmem : v + (g + η⁻¹ • dStar) ∈ Sᗮ := by
      simpa [add_comm, add_left_comm, add_assoc] using horth
    exact Sᗮ.neg_mem hmem

/-- **Zero-step optimality characterization**: for `0 < η`, convex `r : H → ℝ` continuous at `x`,
and any subspace `S : Submodule ℝ H` with orthogonal projection, `0` minimizes
`subspaceProxLinearObj g η r x` on `S` if and only if there exists
`v ∈ VariationalAnalysis.clarkeGradSubdiff r x` with `S.starProjection (g + v) = 0`. -/
theorem isMinOn_subspaceProxLinearObj_zero_iff {g : H} {η : ℝ} {r : H → ℝ} {x : H}
    {S : Submodule ℝ H} [S.HasOrthogonalProjection] (hη : 0 < η) (hr : ConvexOn ℝ Set.univ r)
    (hcont : ContinuousAt r x) :
    IsMinOn (subspaceProxLinearObj g η r x) (S : Set H) 0 ↔
      ∃ v ∈ VariationalAnalysis.clarkeGradSubdiff r x, S.starProjection (g + v) = 0 := by
  have h := isMinOn_subspaceProxLinearObj_iff_exists_mem_clarkeGradSubdiff (g := g) (S := S)
    hη hr (by simpa only [add_zero] using hcont) S.zero_mem
  simpa only [add_zero, smul_zero] using h

end HilbertOptimality

section FiniteDimExistence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Existence and uniqueness of subspace proximal minimizers in finite dimensions**: for `0 < η`,
convex continuous `r : H → ℝ`, and any submodule `S : Submodule ℝ H`,
`subspaceProxLinearObj g η r x` admits a unique minimizer `dStar ∈ S`. -/
theorem existsUnique_isMinOn_subspaceProxLinearObj {g : H} {η : ℝ} {r : H → ℝ} {x : H}
    (S : Submodule ℝ H) (hη : 0 < η) (hr : ConvexOn ℝ Set.univ r) (hr_cont : Continuous r) :
    ∃! dStar : H, dStar ∈ S ∧ IsMinOn (subspaceProxLinearObj g η r x) (S : Set H) dStar := by
  have hlip : VariationalAnalysis.IsLocallyLipschitzAt r x :=
    VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt hr hr_cont.continuousAt
  obtain ⟨v₀, hv₀⟩ := hlip.nonempty_clarkeGradSubdiff
  rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hr
    hr_cont.continuousAt] at hv₀
  let R : ℝ := 2 * η * ‖g + v₀‖ + 1
  have hR_pos : 0 < R := by positivity
  let K : Set H := (S : Set H) ∩ Metric.closedBall (0 : H) R
  have hK_ne : K.Nonempty := ⟨0, S.zero_mem, by simp [Metric.mem_closedBall, hR_pos.le]⟩
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : H) R).inter_left (Submodule.isClosed_of_finiteDimensional S)
  obtain ⟨dStar, hdStarK, hminK⟩ :=
    hK_comp.exists_isMinOn hK_ne (continuous_subspaceProxLinearObj g η x hr_cont).continuousOn
  have hminS : IsMinOn (subspaceProxLinearObj g η r x) (S : Set H) dStar := fun d hd ↦ by
    by_cases hball : d ∈ Metric.closedBall (0 : H) R
    · exact hminK ⟨hd, hball⟩
    · change subspaceProxLinearObj g η r x dStar ≤ subspaceProxLinearObj g η r x d
      have hgt : R < ‖d‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hball
      have hle0 : subspaceProxLinearObj g η r x dStar ≤ r x := by
        have h0 : subspaceProxLinearObj g η r x dStar ≤ subspaceProxLinearObj g η r x 0 :=
          hminK ⟨S.zero_mem, by simp [Metric.mem_closedBall, hR_pos.le]⟩
        rwa [subspaceProxLinearObj_zero] at h0
      have hr_lb : r x + ⟪v₀, d⟫_ℝ ≤ r (x + d) := by
        simpa only [add_sub_cancel_left] using hv₀ (x + d)
      have hcs : -(‖g + v₀‖ * ‖d‖) ≤ ⟪g + v₀, d⟫_ℝ := by
        have h := real_inner_le_norm (-(g + v₀)) d; rw [inner_neg_left, norm_neg] at h; linarith
      have hquad : ‖g + v₀‖ * ‖d‖ ≤ (1 / (2 * η)) * ‖d‖ ^ 2 := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity : 0 < 2 * η)]
        nlinarith [norm_nonneg d, norm_nonneg (g + v₀)]
      have hobj_ge : r x ≤ subspaceProxLinearObj g η r x d := by
        rw [subspaceProxLinearObj_def]
        have hinner : ⟪g, d⟫_ℝ + ⟪v₀, d⟫_ℝ = ⟪g + v₀, d⟫_ℝ := (inner_add_left g v₀ d).symm
        linarith
      exact hle0.trans hobj_ge
  exact ⟨dStar, ⟨hdStarK.1, hminS⟩, fun d ⟨hdS, hmind⟩ ↦
    eq_of_isMinOn_subspaceProxLinearObj hη hr hdS hdStarK.1 hmind hminS⟩

end FiniteDimExistence

end Optimization

/-! ### 2. Entrywise matrix $\ell_1$ subdifferential and soft-thresholding -/

namespace Matrix

section EntrySoftThreshold

variable {m n : Type*}

/-- Entrywise matrix soft-thresholding operator
`(entrySoftThreshold lam A) i j = Real.softThreshold lam (A i j)`. -/
def entrySoftThreshold (lam : ℝ) (A : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ Real.softThreshold lam (A i j)

/-- Definitional unfolding of `Matrix.entrySoftThreshold`. -/
theorem entrySoftThreshold_def (lam : ℝ) (A : Matrix m n ℝ) :
    entrySoftThreshold lam A = Matrix.of fun i j ↦ Real.softThreshold lam (A i j) := rfl

/-- Entry evaluation of `Matrix.entrySoftThreshold`. -/
@[simp, grind =]
theorem entrySoftThreshold_apply (lam : ℝ) (A : Matrix m n ℝ) (i : m) (j : n) :
    entrySoftThreshold lam A i j = Real.softThreshold lam (A i j) := rfl

/-- At threshold `0`, `Matrix.entrySoftThreshold` is the identity map. -/
@[simp, grind =]
theorem entrySoftThreshold_zero_left (A : Matrix m n ℝ) : entrySoftThreshold 0 A = A := by
  ext i j; simp

/-- `Matrix.entrySoftThreshold` is odd in its matrix argument. -/
@[simp, grind =]
theorem entrySoftThreshold_neg (lam : ℝ) (A : Matrix m n ℝ) :
    entrySoftThreshold lam (-A) = -entrySoftThreshold lam A := by
  ext i j; simp

/-- For nonnegative threshold `0 ≤ lam`, `Matrix.entrySoftThreshold lam 0 = 0`. -/
@[simp]
theorem entrySoftThreshold_zero_right_of_nonneg {lam : ℝ} (hlam : 0 ≤ lam) :
    entrySoftThreshold lam (0 : Matrix m n ℝ) = 0 := by
  ext i j; simp [Real.softThreshold_zero_right_of_nonneg hlam]

end EntrySoftThreshold

section FrobeniusProxAndSubdiff

open scoped Matrix.Norms.Frobenius

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma frobenius_norm_sq_eq_sum_sq (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma smul_eq_of_inner_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (sm : ℝ → H → H) (hsm : ∀ (r : ℝ) (x y : H), ⟪sm r x, y⟫_ℝ = r * ⟪x, y⟫_ℝ)
    (r : ℝ) (x : H) : r • x = sm r x := by
  have h0 : ⟪r • x - sm r x, r • x - sm r x⟫_ℝ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, hsm, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

private lemma convexOn_of_smul_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → ℝ} (sm : ℝ → H → H) (hsm : ∀ (r : ℝ) (x y : H), ⟪sm r x, y⟫_ℝ = r * ⟪x, y⟫_ℝ)
    (hf : ∀ x y : H, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (sm a x + sm b y) ≤ a * f x + b * f y) :
    ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [smul_eq_of_inner_smul sm hsm, smul_eq_of_inner_smul sm hsm]
  simpa only [smul_eq_mul] using hf x y a b ha hb hab

private lemma entryL1Norm_le_sqrt_card_mul_norm (A : Matrix m n ℝ) :
    A.entryL1Norm ≤ Real.sqrt ((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) * ‖A‖ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (m × n))
    (fun _ ↦ (1 : ℝ)) (fun p ↦ |A p.1 p.2|)
  have hlhs : (∑ p : m × n, (1 : ℝ) * |A p.1 p.2|) = A.entryL1Norm := by
    simp only [one_mul, entryL1Norm_def, Fintype.sum_prod_type]
  have hcard : (∑ _p : m × n, (1 : ℝ) ^ 2) = (Fintype.card m : ℝ) * (Fintype.card n : ℝ) := by
    simp [Fintype.card_prod]
  have hnorm : (∑ p : m × n, |A p.1 p.2| ^ 2) = ‖A‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ sq_abs (A i j)
  rw [hlhs, hcard, hnorm] at hcs
  have hnn : 0 ≤ (Fintype.card m : ℝ) * (Fintype.card n : ℝ) := by positivity
  have hsq : A.entryL1Norm ^ 2 ≤
      (Real.sqrt ((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) * ‖A‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hnn]
    exact hcs
  exact (sq_le_sq₀ A.entryL1Norm_nonneg (by positivity)).mp hsq

private lemma sum_single_entry {α : Type*} [AddCommMonoid α]
    (i : m) (j : n) (f : m → n → α) (hf : ∀ i' j', ¬ (i' = i ∧ j' = j) → f i' j' = 0) :
    ∑ i' : m, ∑ j' : n, f i' j' = f i j := by
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · intro j' _ hj'; exact hf i j' fun h ↦ hj' h.2
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  · intro i' _ hi'; exact Finset.sum_eq_zero fun j' _ ↦ hf i' j' fun h ↦ hi' h.1
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- **Matrix $\ell_1$ proximal strong-convexity gap**: for `0 < η`, `0 ≤ μ`, and matrices
`A, X : Matrix m n ℝ`, with `S := Matrix.entrySoftThreshold (η * μ) A`,
`(1 / (2 * η)) * ‖S - A‖ ^ 2 + μ * S.entryL1Norm + (1 / (2 * η)) * ‖X - S‖ ^ 2 ≤
(1 / (2 * η)) * ‖X - A‖ ^ 2 + μ * X.entryL1Norm`. -/
theorem prox_gap_entrySoftThreshold {η μ : ℝ} (hη : 0 < η) (hμ : 0 ≤ μ) (A X : Matrix m n ℝ) :
    (1 / (2 * η)) * ‖Matrix.entrySoftThreshold (η * μ) A - A‖ ^ 2 +
        μ * (Matrix.entrySoftThreshold (η * μ) A).entryL1Norm +
        (1 / (2 * η)) * ‖X - Matrix.entrySoftThreshold (η * μ) A‖ ^ 2 ≤
      (1 / (2 * η)) * ‖X - A‖ ^ 2 + μ * X.entryL1Norm := by
  set S : Matrix m n ℝ := Matrix.entrySoftThreshold (η * μ) A
  have hsum :
      ∑ i : m, ∑ j : n,
          ((1 / 2 : ℝ) * (A i j - S i j) ^ 2 + (η * μ) * |S i j| +
            (1 / 2 : ℝ) * (X i j - S i j) ^ 2) ≤
        ∑ i : m, ∑ j : n, ((1 / 2 : ℝ) * (A i j - X i j) ^ 2 + (η * μ) * |X i j|) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      Real.proximal_gap_softThreshold (mul_nonneg hη.le hμ) (A i j) (X i j)
  have hscaled := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hη.le)
  have hne : η ≠ 0 := hη.ne'
  have hlhs :
      η⁻¹ * ∑ i : m, ∑ j : n,
          ((1 / 2 : ℝ) * (A i j - S i j) ^ 2 + (η * μ) * |S i j| +
            (1 / 2 : ℝ) * (X i j - S i j) ^ 2) =
        (1 / (2 * η)) * ‖S - A‖ ^ 2 + μ * S.entryL1Norm + (1 / (2 * η)) * ‖X - S‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, entryL1Norm_def]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change η⁻¹ * _ = (1 / (2 * η)) * (S i j - A i j) ^ 2 + μ * |S i j| +
      (1 / (2 * η)) * (X i j - S i j) ^ 2
    field_simp [hne]; ring
  have hrhs :
      η⁻¹ * ∑ i : m, ∑ j : n, ((1 / 2 : ℝ) * (A i j - X i j) ^ 2 + (η * μ) * |X i j|) =
        (1 / (2 * η)) * ‖X - A‖ ^ 2 + μ * X.entryL1Norm := by
    rw [frobenius_norm_sq_eq_sum_sq, entryL1Norm_def]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change η⁻¹ * _ = (1 / (2 * η)) * (X i j - A i j) ^ 2 + μ * |X i j|
    field_simp [hne]; ring
  linarith

/-- **Exact unconstrained proximal minimization for `μ * X.entryL1Norm`**: for `0 < η`, `0 ≤ μ`,
and `A, B : Matrix m n ℝ`, `B` minimizes `X ↦ (1 / (2 * η)) * ‖X - A‖ ^ 2 + μ * X.entryL1Norm`
on `Set.univ` if and only if `B = Matrix.entrySoftThreshold (η * μ) A`. -/
theorem isMinOn_prox_entryL1Norm_iff_eq_entrySoftThreshold {η μ : ℝ} (hη : 0 < η) (hμ : 0 ≤ μ)
    (A B : Matrix m n ℝ) :
    IsMinOn (fun X : Matrix m n ℝ ↦ (1 / (2 * η)) * ‖X - A‖ ^ 2 + μ * X.entryL1Norm) Set.univ B ↔
      B = Matrix.entrySoftThreshold (η * μ) A := by
  constructor
  · intro hmin
    have hgap := prox_gap_entrySoftThreshold hη hμ A B
    have hle : (1 / (2 * η)) * ‖B - A‖ ^ 2 + μ * B.entryL1Norm ≤
        (1 / (2 * η)) * ‖Matrix.entrySoftThreshold (η * μ) A - A‖ ^ 2 +
          μ * (Matrix.entrySoftThreshold (η * μ) A).entryL1Norm :=
      hmin (Set.mem_univ _)
    have hsq : ‖B - Matrix.entrySoftThreshold (η * μ) A‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith) (by positivity : 0 < 1 / (2 * η))
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))
  · rintro rfl X _
    change (1 / (2 * η)) * ‖Matrix.entrySoftThreshold (η * μ) A - A‖ ^ 2 +
        μ * (Matrix.entrySoftThreshold (η * μ) A).entryL1Norm ≤
      (1 / (2 * η)) * ‖X - A‖ ^ 2 + μ * X.entryL1Norm
    have hgap := prox_gap_entrySoftThreshold hη hμ A X
    have hnn : 0 ≤ (1 / (2 * η)) * ‖X - Matrix.entrySoftThreshold (η * μ) A‖ ^ 2 := by positivity
    linarith

/-- **Displaced linear-quadratic $\ell_1$ proximal minimization**: for `0 < η`, `0 ≤ μ`, and
`C, Z, DStar : Matrix m n ℝ`, `DStar` minimizes
`D ↦ ⟪C, D⟫_ℝ + (1 / (2 * η)) * ‖D‖ ^ 2 + μ * (Z + D).entryL1Norm` over `Set.univ` if and only if
`DStar = Matrix.entrySoftThreshold (η * μ) (Z - η • C) - Z`. -/
theorem isMinOn_proxLinear_entryL1Norm_iff {η μ : ℝ} (hη : 0 < η) (hμ : 0 ≤ μ)
    (C Z DStar : Matrix m n ℝ) :
    IsMinOn (fun D : Matrix m n ℝ ↦ ⟪C, D⟫_ℝ + (1 / (2 * η)) * ‖D‖ ^ 2 + μ * (Z + D).entryL1Norm)
        Set.univ DStar ↔
      DStar = Matrix.entrySoftThreshold (η * μ) (Z - η • C) - Z := by
  have hcomplete : ∀ D : Matrix m n ℝ,
      (⟪C, D⟫_ℝ + (1 / (2 * η)) * ‖D‖ ^ 2 + μ * (Z + D).entryL1Norm) + (η / 2) * ‖C‖ ^ 2 =
        (1 / (2 * η)) * ‖(Z + D) - (Z - η • C)‖ ^ 2 + μ * (Z + D).entryL1Norm := fun D ↦ by
    rw [show (Z + D) - (Z - η • C) = D + η • C by abel, norm_add_sq_real, norm_smul,
      Real.norm_of_nonneg hη.le, mul_pow, real_inner_comm (η • C) D, frobenius_inner_smul_left,
      conj_trivial]
    have hne : η ≠ 0 := hη.ne'
    field_simp [hne]; ring
  have hiff :
      IsMinOn (fun D : Matrix m n ℝ ↦
          ⟪C, D⟫_ℝ + (1 / (2 * η)) * ‖D‖ ^ 2 + μ * (Z + D).entryL1Norm) Set.univ DStar ↔
        IsMinOn (fun X : Matrix m n ℝ ↦
            (1 / (2 * η)) * ‖X - (Z - η • C)‖ ^ 2 + μ * X.entryL1Norm) Set.univ (Z + DStar) := by
    refine ⟨fun hmin X _ ↦ ?_, fun hmin D _ ↦ ?_⟩
    · have h : ⟪C, DStar⟫_ℝ + (1 / (2 * η)) * ‖DStar‖ ^ 2 + μ * (Z + DStar).entryL1Norm ≤
          ⟪C, X - Z⟫_ℝ + (1 / (2 * η)) * ‖X - Z‖ ^ 2 + μ * (Z + (X - Z)).entryL1Norm :=
        hmin (Set.mem_univ (X - Z))
      have h1 := hcomplete DStar; have h2 := hcomplete (X - Z)
      rw [add_sub_cancel] at h h2
      change (1 / (2 * η)) * ‖(Z + DStar) - (Z - η • C)‖ ^ 2 + μ * (Z + DStar).entryL1Norm ≤
        (1 / (2 * η)) * ‖X - (Z - η • C)‖ ^ 2 + μ * X.entryL1Norm
      linarith
    · have h : (1 / (2 * η)) * ‖(Z + DStar) - (Z - η • C)‖ ^ 2 + μ * (Z + DStar).entryL1Norm ≤
          (1 / (2 * η)) * ‖(Z + D) - (Z - η • C)‖ ^ 2 + μ * (Z + D).entryL1Norm :=
        hmin (Set.mem_univ (Z + D))
      have h1 := hcomplete DStar; have h2 := hcomplete D
      change ⟪C, DStar⟫_ℝ + (1 / (2 * η)) * ‖DStar‖ ^ 2 + μ * (Z + DStar).entryL1Norm ≤
        ⟪C, D⟫_ℝ + (1 / (2 * η)) * ‖D‖ ^ 2 + μ * (Z + D).entryL1Norm
      linarith
  rw [hiff, isMinOn_prox_entryL1Norm_iff_eq_entrySoftThreshold hη hμ (Z - η • C) (Z + DStar),
    eq_sub_iff_add_eq']

/-- For `0 ≤ μ`, `X ↦ μ * X.entryL1Norm` is convex on `Set.univ`. -/
theorem convexOn_mul_entryL1Norm {μ : ℝ} (hμ : 0 ≤ μ) :
    ConvexOn ℝ Set.univ (fun X : Matrix m n ℝ ↦ μ * X.entryL1Norm) := by
  refine ⟨convex_univ, fun X _ Y _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul]
  have htri : (a • X + b • Y).entryL1Norm ≤ a * X.entryL1Norm + b * Y.entryL1Norm := by
    refine (entryL1Norm_add_le (a • X) (b • Y)).trans_eq ?_
    rw [entryL1Norm_smul, entryL1Norm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  linarith [mul_le_mul_of_nonneg_left htri hμ]

/-- For every `μ : ℝ` and `Z : Matrix m n ℝ`, `X ↦ μ * X.entryL1Norm` is locally Lipschitz at `Z`
with respect to the Frobenius norm. -/
theorem isLocallyLipschitzAt_mul_entryL1Norm (μ : ℝ) (Z : Matrix m n ℝ) :
    VariationalAnalysis.IsLocallyLipschitzAt (fun X : Matrix m n ℝ ↦ μ * X.entryL1Norm) Z := by
  refine ⟨|μ| * Real.sqrt ((Fintype.card m : ℝ) * (Fintype.card n : ℝ)), by positivity,
    Set.univ, univ_mem, fun X _ Y _ ↦ ?_⟩
  have hdiff : |X.entryL1Norm - Y.entryL1Norm| ≤ (X - Y).entryL1Norm := by
    have h1 : X.entryL1Norm ≤ (X - Y).entryL1Norm + Y.entryL1Norm := by
      simpa only [sub_add_cancel] using entryL1Norm_add_le (X - Y) Y
    have h2 : Y.entryL1Norm ≤ (X - Y).entryL1Norm + X.entryL1Norm := by
      have h := entryL1Norm_add_le (Y - X) X
      rwa [sub_add_cancel, show Y - X = -(X - Y) by abel, entryL1Norm_neg] at h
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    |μ * X.entryL1Norm - μ * Y.entryL1Norm| = |μ| * |X.entryL1Norm - Y.entryL1Norm| := by
      rw [← mul_sub, abs_mul]
    _ ≤ |μ| * (X - Y).entryL1Norm := mul_le_mul_of_nonneg_left hdiff (abs_nonneg μ)
    _ ≤ |μ| * (Real.sqrt ((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) * ‖X - Y‖) :=
      mul_le_mul_of_nonneg_left (entryL1Norm_le_sqrt_card_mul_norm (X - Y)) (abs_nonneg μ)
    _ = |μ| * Real.sqrt ((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) * ‖X - Y‖ := by ring

/-- **Exact Clarke generalized gradient of `μ * X.entryL1Norm`** (dual-norm / complementarity form):
for `0 ≤ μ`, `V ∈ VariationalAnalysis.clarkeGradSubdiff (fun X ↦ μ * X.entryL1Norm) Z` if and only
if every entry satisfies `|V i j| ≤ μ` and `V i j * Z i j = μ * |Z i j|`. -/
theorem mem_clarkeGradSubdiff_mul_entryL1Norm_iff {μ : ℝ} (hμ : 0 ≤ μ) (Z V : Matrix m n ℝ) :
    V ∈ VariationalAnalysis.clarkeGradSubdiff (fun X : Matrix m n ℝ ↦ μ * X.entryL1Norm) Z ↔
      ∀ i j, |V i j| ≤ μ ∧ V i j * Z i j = μ * |Z i j| := by
  have hcont : ContinuousAt (fun X : Matrix m n ℝ ↦ μ * X.entryL1Norm) Z :=
    (continuous_const.mul continuous_entryL1Norm).continuousAt
  have hconv := convexOn_of_smul_eq (H := Matrix m n ℝ)
    (f := fun X : Matrix m n ℝ ↦ μ * X.entryL1Norm)
    (fun (r : ℝ) (A : Matrix m n ℝ) ↦ r • A)
    (fun r A B ↦ by simpa only [conj_trivial] using frobenius_inner_smul_left r A B)
    (fun X Y a b ha hb hab ↦ by
      simpa only [smul_eq_mul] using (convexOn_mul_entryL1Norm hμ).2 trivial trivial ha hb hab)
  rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hconv hcont]
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h i j
    classical
    have hscalar : ∀ t : ℝ, μ * |Z i j| + V i j * (t - Z i j) ≤ μ * |t| := fun t ↦ by
      let Y : Matrix m n ℝ := Matrix.of fun i' j' ↦ if i' = i ∧ j' = j then t else Z i' j'
      have hY := h Y
      have hdiff_l1 : Y.entryL1Norm - Z.entryL1Norm = |t| - |Z i j| := by
        rw [entryL1Norm_def, entryL1Norm_def, ← Finset.sum_sub_distrib]
        simp_rw [← Finset.sum_sub_distrib]
        simpa [Y] using sum_single_entry i j (fun i' j' ↦ |Y i' j'| - |Z i' j'|)
          fun i' j' hne ↦ by simp [Y, hne]
      have hinner : ⟪V, Y - Z⟫_ℝ = V i j * (t - Z i j) := by
        rw [frobenius_real_inner_eq_sum_mul]
        simpa [Y] using sum_single_entry i j (fun i' j' ↦ V i' j' * (Y - Z) i' j')
          fun i' j' hne ↦ by simp [Y, hne]
      rw [hinner] at hY; nlinarith
    have hle : V i j ≤ μ := by
      have h1 := hscalar (Z i j + 1)
      have habs : |Z i j + 1| ≤ |Z i j| + 1 := by
        simpa only [abs_one] using abs_add_le (Z i j) 1
      linarith [mul_le_mul_of_nonneg_left habs hμ]
    have hge : -μ ≤ V i j := by
      have h1 := hscalar (Z i j - 1)
      have habs : |Z i j - 1| ≤ |Z i j| + 1 := by
        rw [sub_eq_add_neg]; simpa only [abs_neg, abs_one] using abs_add_le (Z i j) (-1)
      linarith [mul_le_mul_of_nonneg_left habs hμ]
    have habs : |V i j| ≤ μ := abs_le.mpr ⟨hge, hle⟩
    have hge_prod : μ * |Z i j| ≤ V i j * Z i j := by
      have h0 := hscalar 0; rw [abs_zero, mul_zero, zero_sub] at h0; linarith
    have hle_prod : V i j * Z i j ≤ μ * |Z i j| :=
      (le_abs_self _).trans <| (abs_mul (V i j) (Z i j)).le.trans <|
        mul_le_mul_of_nonneg_right habs (abs_nonneg _)
    exact ⟨habs, le_antisymm hle_prod hge_prod⟩
  · intro h Y
    rw [entryL1Norm_def, entryL1Norm_def, frobenius_real_inner_eq_sum_mul, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    obtain ⟨habs, heq⟩ := h i j
    change μ * |Z i j| + V i j * (Y i j - Z i j) ≤ μ * |Y i j|
    have hlin : μ * |Z i j| + V i j * (Y i j - Z i j) = V i j * Y i j := by linarith
    rw [hlin]
    exact (le_abs_self _).trans <| (abs_mul (V i j) (Y i j)).le.trans <|
      mul_le_mul_of_nonneg_right habs (abs_nonneg _)

/-- **Exact Clarke generalized gradient of `μ * X.entryL1Norm`** (signed characterization):
for `0 ≤ μ`, `V ∈ VariationalAnalysis.clarkeGradSubdiff (fun X ↦ μ * X.entryL1Norm) Z` if and only
if every entry satisfies `|V i j| ≤ μ`, `0 < Z i j → V i j = μ`, and `Z i j < 0 → V i j = -μ`. -/
theorem mem_clarkeGradSubdiff_mul_entryL1Norm_iff_sign {μ : ℝ} (hμ : 0 ≤ μ) (Z V : Matrix m n ℝ) :
    V ∈ VariationalAnalysis.clarkeGradSubdiff (fun X : Matrix m n ℝ ↦ μ * X.entryL1Norm) Z ↔
      ∀ i j, |V i j| ≤ μ ∧ (0 < Z i j → V i j = μ) ∧ (Z i j < 0 → V i j = -μ) := by
  rw [mem_clarkeGradSubdiff_mul_entryL1Norm_iff hμ Z V]
  refine forall₂_congr fun i j ↦ and_congr_right fun _ ↦ ⟨fun heq ↦ ?_, fun ⟨hp, hn⟩ ↦ ?_⟩
  · refine ⟨fun hpos ↦ mul_right_cancel₀ hpos.ne' (by rwa [abs_of_pos hpos] at heq),
      fun hneg ↦ mul_right_cancel₀ hneg.ne (by rw [abs_of_neg hneg] at heq; linarith)⟩
  · rcases lt_trichotomy (Z i j) 0 with hlt | h0 | hgt
    · rw [hn hlt, abs_of_neg hlt]; ring
    · rw [h0, mul_zero, abs_zero, mul_zero]
    · rw [hp hgt, abs_of_pos hgt]

/-- **Frobenius norm bound on entrywise $\ell_1$ Clarke subgradients**: for `0 ≤ μ`, every
`V ∈ VariationalAnalysis.clarkeGradSubdiff (fun X ↦ μ * X.entryL1Norm) Z` satisfies
`‖V‖ ≤ μ * Real.sqrt ((Fintype.card m : ℝ) * (Fintype.card n : ℝ))`. -/
theorem norm_le_of_mem_clarkeGradSubdiff_mul_entryL1Norm {μ : ℝ} (hμ : 0 ≤ μ)
    {Z V : Matrix m n ℝ}
    (hV : V ∈ VariationalAnalysis.clarkeGradSubdiff (fun X : Matrix m n ℝ ↦ μ * X.entryL1Norm) Z) :
    ‖V‖ ≤ μ * Real.sqrt ((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) := by
  have hent := (mem_clarkeGradSubdiff_mul_entryL1Norm_iff hμ Z V).mp hV
  have hsq : ‖V‖ ^ 2 ≤ (μ * Real.sqrt ((Fintype.card m : ℝ) * (Fintype.card n : ℝ))) ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq, mul_pow, Real.sq_sqrt (by positivity)]
    calc
      ∑ i : m, ∑ j : n, V i j ^ 2 ≤ ∑ _i : m, ∑ _j : n, μ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          rw [← sq_abs (V i j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hent i j).1 2
      _ = μ ^ 2 * ((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  exact (sq_le_sq₀ (norm_nonneg V) (by positivity)).mp hsq

end FrobeniusProxAndSubdiff

/-! ### 3. Nontrivial positive and negative witnesses on `Matrix (Fin 2) (Fin 1) ℝ` -/

section Witnesses

open scoped Matrix.Norms.Frobenius

/-- Concrete witness on `Matrix (Fin 2) (Fin 1) ℝ` exhibiting a unique nonzero subspace proximal
minimizer on a proper nontrivial subspace `S`, non-optimality of `0`, and exact entrywise
soft-thresholding across both active (`3 ↦ 2`) and deadzone (`-1 / 2 ↦ 0`) coordinates. -/
theorem exists_subspaceProxLinearObj_and_entrySoftThreshold_witness :
    ∃ (S : Submodule ℝ (Matrix (Fin 2) (Fin 1) ℝ))
      (g dStar A : Matrix (Fin 2) (Fin 1) ℝ),
      dStar ∈ S ∧ dStar ≠ 0 ∧
      IsMinOn (Optimization.subspaceProxLinearObj g 1 (fun X ↦ 1 * X.entryL1Norm) 0)
        (S : Set _) dStar ∧
      (∀ d ∈ S,
        IsMinOn (Optimization.subspaceProxLinearObj g 1 (fun X ↦ 1 * X.entryL1Norm) 0)
          (S : Set _) d → d = dStar) ∧
      ¬ IsMinOn (Optimization.subspaceProxLinearObj g 1 (fun X ↦ 1 * X.entryL1Norm) 0)
        (S : Set _) 0 ∧
      Matrix.entrySoftThreshold 1 A = dStar ∧
      IsMinOn (fun X : Matrix (Fin 2) (Fin 1) ℝ ↦
        (1 / (2 * (1 : ℝ))) * ‖X - A‖ ^ 2 + 1 * X.entryL1Norm) Set.univ dStar := by
  let S : Submodule ℝ (Matrix (Fin 2) (Fin 1) ℝ) :=
    { carrier := {D | D 1 0 = 0}
      add_mem' := fun {a b} ha hb ↦ by
        change a 1 0 + b 1 0 = 0; rw [show a 1 0 = 0 from ha, show b 1 0 = 0 from hb, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c {a} ha ↦ by
        change c * a 1 0 = 0; rw [show a 1 0 = 0 from ha, mul_zero] }
  let g : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (-3 : ℝ) else 5
  let dStar : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (2 : ℝ) else 0
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (3 : ℝ) else (-1 / 2 : ℝ)
  have hdStar_mem : dStar ∈ S := by change dStar 1 0 = 0; simp [dStar]
  have hdStar_ne : dStar ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0; norm_num [dStar] at h00
  have heval : ∀ D ∈ S,
      Optimization.subspaceProxLinearObj g 1 (fun X ↦ 1 * X.entryL1Norm) 0 D =
        (-3 : ℝ) * D 0 0 + (1 / 2 : ℝ) * D 0 0 ^ 2 + |D 0 0| := fun D hD ↦ by
    have hD1 : D 1 0 = 0 := hD
    rw [Optimization.subspaceProxLinearObj_def, frobenius_real_inner_eq_sum_mul,
      frobenius_norm_sq_eq_sum_sq, zero_add, entryL1Norm_def, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [Fin.sum_univ_one, g, of_apply, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      hD1, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, abs_zero,
      one_mul]
    ring
  have hval : Optimization.subspaceProxLinearObj g 1 (fun X ↦ 1 * X.entryL1Norm) 0 dStar = -2 := by
    rw [heval dStar hdStar_mem]; norm_num [dStar]
  have hmin :
      IsMinOn (Optimization.subspaceProxLinearObj g 1 (fun X ↦ 1 * X.entryL1Norm) 0)
        (S : Set _) dStar := fun D hD ↦ by
    change Optimization.subspaceProxLinearObj g 1 (fun X ↦ 1 * X.entryL1Norm) 0 dStar ≤
      Optimization.subspaceProxLinearObj g 1 (fun X ↦ 1 * X.entryL1Norm) 0 D
    rw [hval, heval D hD]; nlinarith [le_abs_self (D 0 0), sq_nonneg (D 0 0 - 2)]
  have huniq : ∀ d ∈ S,
      IsMinOn (Optimization.subspaceProxLinearObj g 1 (fun X ↦ 1 * X.entryL1Norm) 0)
        (S : Set _) d → d = dStar := fun d hd hmd ↦ by
    have hle : Optimization.subspaceProxLinearObj g 1 (fun X ↦ 1 * X.entryL1Norm) 0 d ≤ -2 := by
      have h : Optimization.subspaceProxLinearObj g 1 (fun X ↦ 1 * X.entryL1Norm) 0 d ≤
          Optimization.subspaceProxLinearObj g 1 (fun X ↦ 1 * X.entryL1Norm) 0 dStar :=
        hmd hdStar_mem
      rwa [hval] at h
    rw [heval d hd] at hle
    have hsq : (d 0 0 - 2) ^ 2 ≤ 0 := by nlinarith [le_abs_self (d 0 0)]
    have hd0 : d 0 0 = 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
    have hd1 : d 1 0 = 0 := hd
    ext i j; fin_cases i <;> fin_cases j <;> simp [dStar, hd0, hd1]
  have hsoft : Matrix.entrySoftThreshold 1 A = dStar := by
    ext i j; fin_cases i <;> fin_cases j
    · change Real.softThreshold 1 3 = 2
      rw [Real.softThreshold_of_ge (by norm_num) (by norm_num)]; norm_num
    · change Real.softThreshold 1 (-1 / 2) = 0
      exact Real.softThreshold_of_abs_le (by norm_num)
  refine ⟨S, g, dStar, A, hdStar_mem, hdStar_ne, hmin, huniq,
    fun h0 ↦ hdStar_ne (huniq 0 S.zero_mem h0).symm, hsoft,
    (isMinOn_prox_entryL1Norm_iff_eq_entrySoftThreshold (by norm_num) (by norm_num) A dStar).mpr
      (by simpa only [one_mul] using hsoft.symm)⟩

/-- Negative witness on `Matrix (Fin 2) (Fin 1) ℝ` separating a valid Clarke subgradient `V` of
`X ↦ 1 * X.entryL1Norm` at `Z` from a matrix `W` outside the subdifferential. -/
theorem exists_notMem_clarkeGradSubdiff_mul_entryL1Norm :
    ∃ (Z V W : Matrix (Fin 2) (Fin 1) ℝ),
      V ∈ VariationalAnalysis.clarkeGradSubdiff
        (fun X : Matrix (Fin 2) (Fin 1) ℝ ↦ 1 * X.entryL1Norm) Z ∧
      W ∉ VariationalAnalysis.clarkeGradSubdiff
        (fun X : Matrix (Fin 2) (Fin 1) ℝ ↦ 1 * X.entryL1Norm) Z := by
  let Z : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (2 : ℝ) else 0
  let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
  let W : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 2
  refine ⟨Z, V, W, ?_, ?_⟩
  · rw [mem_clarkeGradSubdiff_mul_entryL1Norm_iff (by norm_num)]
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [Z, V]
  · rw [mem_clarkeGradSubdiff_mul_entryL1Norm_iff (by norm_num)]
    intro h; have h10 := (h 1 0).1; norm_num [W] at h10

end Witnesses

end Matrix
