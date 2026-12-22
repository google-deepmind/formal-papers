module

public import PaperLib.Geometry.HypersurfaceRigidity.EuclideanDomains

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Outward Unit Normals, Euclidean Mean Curvature, and Enclosing-Sphere Positivity

Intrinsic uniqueness, existence, and continuity of outward unit normals and unnormalized/normalized
mean curvature on `C^2` bounded open sets in `ℝ^{n+1}`, together with the sharp enclosing-sphere
lower bound `H(x₀) ≥ n / R > 0` at every boundary point maximizing distance to an interior point.

## Main declarations

* `HypersurfaceRigidity.IsOutwardUnitNormal`, `HypersurfaceRigidity.HasMeanCurvature`,
  `HypersurfaceRigidity.HasNormalizedMeanCurvature`:
  outward unit normals and unnormalized/normalized Euclidean mean curvature.
* `HypersurfaceRigidity.IsOutwardUnitNormal.eqOn_frontier`,
  `HypersurfaceRigidity.HasMeanCurvature.eqOn_frontier`,
  `HypersurfaceRigidity.IsC2BoundedOpen.exists_hasMeanCurvature`,
  `HypersurfaceRigidity.HasMeanCurvature.continuousOn_frontier`:
  intrinsic uniqueness, existence, and boundary continuity of `(ν, H)`.
* `HypersurfaceRigidity.IsC2BoundedOpen.enclosing_sphere_meanCurvature_ge`,
  `HypersurfaceRigidity.IsC2BoundedOpen.exists_pos_meanCurvature`:
  sharp enclosing-sphere bound `ν(x₀) = R⁻¹ • (x₀ - c)` and `n / R ≤ H(x₀)`, yielding
  `∃ x₀ ∈ frontier Ω, 0 < H x₀` for `n ≥ 1`.
-/

@[expose] public section

namespace HypersurfaceRigidity

open MeasureTheory Metric Set
open scoped Pointwise Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "e[" i "]" => EuclideanSpace.single i (1 : ℝ)

private lemma norm_inv_norm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E}
    (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']

private lemma mem_orth_sub_inner_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} (hu : ‖u‖ = 1) (y : E) : y - inner ℝ u y • u ∈ (ℝ ∙ u)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hu, one_pow, mul_one, real_inner_comm, sub_self]

private lemma contDiffOn_gradient_of_isOpen {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {U : Set E} {φ : E → ℝ}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U) : ContDiffOn ℝ 1 (gradient φ) U :=
  (InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn
    (hφ.fderiv_of_isOpen hU (by norm_num))

private lemma finrank_orth_unit {n : ℕ} {u : Euc[n + 1]} (hu : ‖u‖ = 1) :
    Module.finrank ℝ (ℝ ∙ u)ᗮ = n := by
  have h := (ℝ ∙ u).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton (fun h0 : u = 0 ↦ by simp [h0] at hu), finrank_euclideanSpace_fin] at h
  omega

/-! ### Outward unit normals, mean curvature, continuity, and enclosing-sphere positivity -/

/-- Outward unit normal `ν` to `Ω` as normalized gradient of a local `C^2` defining function. -/
def IsOutwardUnitNormal {n : ℕ} (Ω : Set Euc[n + 1]) (ν : Euc[n + 1] → Euc[n + 1]) : Prop :=
  ∀ x ∈ frontier Ω, ‖ν x‖ = 1 ∧ ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ φ : Euc[n + 1] → ℝ,
    ContDiffOn ℝ 2 φ U ∧ (∀ y ∈ U, y ∈ Ω ↔ φ y < 0) ∧ (∀ y ∈ U, y ∈ frontier Ω ↔ φ y = 0) ∧
    gradient φ x ≠ 0 ∧ ν x = ‖gradient φ x‖⁻¹ • gradient φ x

lemma isOutwardUnitNormal_iff {n : ℕ} (Ω : Set Euc[n + 1]) (ν : Euc[n + 1] → Euc[n + 1]) :
    IsOutwardUnitNormal Ω ν ↔ ∀ x ∈ frontier Ω, ‖ν x‖ = 1 ∧ ∃ U, IsOpen U ∧ x ∈ U ∧
      ∃ φ : Euc[n + 1] → ℝ, ContDiffOn ℝ 2 φ U ∧ (∀ y ∈ U, y ∈ Ω ↔ φ y < 0) ∧
        (∀ y ∈ U, y ∈ frontier Ω ↔ φ y = 0) ∧
        gradient φ x ≠ 0 ∧ ν x = ‖gradient φ x‖⁻¹ • gradient φ x := Iff.rfl

/-- On `Metric.ball c r` with `r > 0`, `x ↦ r⁻¹ • (x - c)` is the outward unit normal. -/
theorem isOutwardUnitNormal_ball (n : ℕ) (c : Euc[n + 1]) {r : ℝ} (hr : 0 < r) :
    IsOutwardUnitNormal (ball c r) (fun x ↦ r⁻¹ • (x - c)) := fun x hx ↦ by
  have hnorm : ‖x - c‖ = r := by rwa [frontier_ball c hr.ne', mem_sphere_iff_norm] at hx
  rcases ball_defining_fn c hr hx with ⟨hcd, hΩ, hfr, hgrad⟩
  refine ⟨by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), hnorm,
      inv_mul_cancel₀ hr.ne'], univ, isOpen_univ, mem_univ x, fun y ↦ ‖y - c‖ ^ 2 - r ^ 2,
    hcd, hΩ, hfr, hgrad, by
      rw [(hasGradientAt_norm_sub_sq_sub c r x).gradient, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), hnorm, smul_smul]; field_simp [hr.ne']⟩

/-- The zero vector field is not an outward unit normal to any ball of positive radius. -/
theorem not_isOutwardUnitNormal_zero (n : ℕ) (c : Euc[n + 1]) {r : ℝ} (hr : 0 < r) :
    ¬ IsOutwardUnitNormal (ball c r) 0 := fun h ↦ by
  have h1 := (h _ (show c + r • e[(0 : Fin (n + 1))] ∈ frontier (ball c r) by
    rw [frontier_ball c hr.ne', mem_sphere_iff_norm]; simp [norm_smul, abs_of_pos hr])).1
  simp at h1

/-- Existence of a differentiable curve in `frontier Ω` through `x` with prescribed tangent vector
`v ⊥ ∇φ(x)`. -/
theorem exists_frontier_curve_tangent {n : ℕ} {Ω U : Set Euc[n + 1]} {x v : Euc[n + 1]}
    {φ : Euc[n + 1] → ℝ} (hxfr : x ∈ frontier Ω) (hU : IsOpen U) (hxU : x ∈ U)
    (hφcd : ContDiffOn ℝ 2 φ U) (hφfr : ∀ y ∈ U, y ∈ frontier Ω ↔ φ y = 0)
    (hg_ne : gradient φ x ≠ 0) (horth : inner ℝ (gradient φ x) v = 0) :
    ∃ γ : ℝ → Euc[n + 1], γ 0 = x ∧ (∀ᶠ t in 𝓝 0, γ t ∈ frontier Ω) ∧ HasDerivAt γ v 0 := by
  let g := gradient φ x; have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
  let u := ‖g‖⁻¹ • g; have hu_norm : ‖u‖ = 1 := norm_inv_norm_smul hg_ne
  have hgu : inner ℝ g u = ‖g‖ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hg_pos.ne']
  have hφx : φ x = 0 := (hφfr x hxU).mp hxfr
  have hlo := hasGradientAt_iff_isLittleO_nhds_zero.mp
    (((hφcd.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by norm_num)).hasGradientAt)
  let c₀ : ℝ := (‖v‖ + 1) / 2; have hc₀_pos : 0 < c₀ := by positivity
  have hvc_pos : 0 < ‖v‖ + c₀ := by positivity
  rcases Metric.isOpen_iff.mp hU x hxU with ⟨δU, hδU, hballU⟩
  rcases Metric.mem_nhds_iff.mp (hlo.def (by positivity : 0 < ‖g‖ / 4)) with ⟨δ₀, hδ₀, hδ₀_lo⟩
  let r₀ : ℝ := min δU δ₀ / (‖v‖ + c₀); have hr₀ : 0 < r₀ := div_pos (lt_min hδU hδ₀) hvc_pos
  have hnorm_le : ∀ t s : ℝ, |s| ≤ c₀ * |t| → ‖t • v + s • u‖ ≤ (‖v‖ + c₀) * |t| := fun t s hs ↦
    (norm_add_le _ _).trans (by simp only [norm_smul, Real.norm_eq_abs, hu_norm, mul_one]; linarith)
  have hrem_of : ∀ {ε δ : ℝ}, 0 ≤ ε →
      ball 0 δ ⊆ {h | ‖φ (x + h) - φ x - inner ℝ g h‖ ≤ ε * ‖h‖} →
      ∀ {t s : ℝ}, |s| ≤ c₀ * |t| → (‖v‖ + c₀) * |t| < δ →
      |φ (x + (t • v + s • u)) - s * ‖g‖| ≤ ε * ((‖v‖ + c₀) * |t|) :=
    fun {ε δ} hε hδ_lo {t s} hs htδ ↦ by
      have hh : t • v + s • u ∈ ball 0 δ := by
        rw [mem_ball, dist_zero_right]; exact (hnorm_le t s hs).trans_lt htδ
      have hb : ‖φ (x + (t • v + s • u)) - φ x - inner ℝ g (t • v + s • u)‖ ≤
        ε * ‖t • v + s • u‖ := hδ_lo hh
      rw [hφx, sub_zero, inner_add_right, real_inner_smul_right, horth, mul_zero, zero_add,
        real_inner_smul_right, hgu, Real.norm_eq_abs] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left (hnorm_le t s hs) hε)
  have hex : ∀ t : ℝ, 0 < |t| ∧ |t| < r₀ →
      ∃ s ∈ Icc (-(c₀ * |t|)) (c₀ * |t|), φ (x + (t • v + s • u)) = 0 := fun t ⟨ht0, htr⟩ ↦ by
    have hlt_min : (‖v‖ + c₀) * |t| < min δU δ₀ := by rwa [lt_div_iff₀' hvc_pos] at htr
    have hmemU : ∀ s ∈ Icc (-(c₀ * |t|)) (c₀ * |t|), x + (t • v + s • u) ∈ U := fun s hs ↦
      hballU (by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact (hnorm_le t s (abs_le.mpr hs)).trans_lt (hlt_min.trans_le (min_le_left _ _)))
    let ψ : ℝ → ℝ := fun s ↦ φ (x + (t • v + s • u))
    have hrem : ∀ s : ℝ, |s| ≤ c₀ * |t| → |ψ s - s * ‖g‖| ≤ (‖g‖ / 4) * ((‖v‖ + c₀) * |t|) :=
      fun _ hs ↦ hrem_of (by positivity) hδ₀_lo hs (hlt_min.trans_le (min_le_right _ _))
    have hgap : (‖g‖ / 4) * ((‖v‖ + c₀) * |t|) < c₀ * |t| * ‖g‖ := by
      have h1 : (‖v‖ + c₀) / 4 < c₀ := by dsimp [c₀]; linarith [norm_nonneg v]
      linarith [mul_lt_mul_of_pos_right h1 (mul_pos ht0 hg_pos)]
    have hle_l : ψ (-(c₀ * |t|)) ≤ 0 := by
      have h := (abs_le.mp (hrem (-(c₀ * |t|))
        (by rw [abs_neg, abs_of_pos (mul_pos hc₀_pos ht0)]))).2
      rw [neg_mul, sub_neg_eq_add] at h; linarith
    have hle_r : 0 ≤ ψ (c₀ * |t|) := by
      have h := (abs_le.mp (hrem (c₀ * |t|) (by rw [abs_of_pos (mul_pos hc₀_pos ht0)]))).1
      linarith
    exact intermediate_value_Icc (by linarith [mul_pos hc₀_pos ht0])
      (hφcd.continuousOn.comp (continuous_const.add
        (continuous_const.add (continuous_id.smul continuous_const))).continuousOn hmemU)
      ⟨hle_l, hle_r⟩
  classical
  let σ : ℝ → ℝ := fun t ↦ if ht : 0 < |t| ∧ |t| < r₀ then Classical.choose (hex t ht) else 0
  let γ : ℝ → Euc[n + 1] := fun t ↦ x + (t • v + σ t • u)
  have hσ0 : σ 0 = 0 := by simp [σ]
  have hγ0 : γ 0 = x := by simp [γ, hσ0]
  have hσ_le : ∀ t, |t| < r₀ → |σ t| ≤ c₀ * |t| := fun t htr ↦ by
    by_cases ht0 : t = 0
    · simp [ht0, hσ0]
    · have ht : 0 < |t| ∧ |t| < r₀ := ⟨abs_pos.mpr ht0, htr⟩
      simp only [σ, ht]; exact abs_le.mpr (Classical.choose_spec (hex t ht)).1
  have hγ_fr : ∀ t, |t| < r₀ → γ t ∈ U ∧ γ t ∈ frontier Ω := fun t htr ↦ by
    by_cases ht0 : t = 0
    · simpa [ht0, hγ0] using ⟨hxU, hxfr⟩
    · have ht : 0 < |t| ∧ |t| < r₀ := ⟨abs_pos.mpr ht0, htr⟩
      have hlt_min : (‖v‖ + c₀) * |t| < min δU δ₀ := by rwa [lt_div_iff₀' hvc_pos] at htr
      have hU_t : γ t ∈ U := hballU (by
        rw [mem_ball, dist_eq_norm]; simpa [γ] using
          (hnorm_le t (σ t) (hσ_le t htr)).trans_lt (hlt_min.trans_le (min_le_left _ _)))
      have hφ0 : φ (γ t) = 0 := by simp only [γ, σ, ht]; exact (Classical.choose_spec (hex t ht)).2
      exact ⟨hU_t, (hφfr (γ t) hU_t).mpr hφ0⟩
  have hσ_d : HasDerivAt σ 0 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]; refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
    let η : ℝ := ε * ‖g‖ / (‖v‖ + c₀)
    rcases Metric.mem_nhds_iff.mp (hlo.def (by positivity : 0 < η)) with ⟨δ₁, hδ₁, hδ₁_lo⟩
    filter_upwards [ball_mem_nhds (0 : ℝ) (lt_min hr₀ (div_pos hδ₁ hvc_pos))] with t ht
    rw [mem_ball, Real.dist_eq, sub_zero] at ht
    have htr : |t| < r₀ := ht.trans_le (min_le_left _ _)
    have htδ₁ : (‖v‖ + c₀) * |t| < δ₁ := (lt_div_iff₀' hvc_pos).mp (ht.trans_le (min_le_right _ _))
    have hb := hrem_of (by positivity) hδ₁_lo (hσ_le t htr) htδ₁
    rw [(hφfr (γ t) (hγ_fr t htr).1).mp (hγ_fr t htr).2, zero_sub, abs_neg, abs_mul,
      abs_of_pos hg_pos] at hb
    simp only [zero_add, hσ0, sub_zero, smul_zero, Real.norm_eq_abs]
    have hb' : |σ t| * ‖g‖ ≤ (ε * ‖g‖) * |t| :=
      hb.trans_eq (by dsimp [η]; field_simp [hvc_pos.ne'])
    exact le_of_mul_le_mul_right (by linarith) hg_pos
  refine ⟨γ, hγ0, ?_, ((((hasDerivAt_id (0 : ℝ)).smul_const v).fun_add
    (hσ_d.smul_const u)).const_add x).congr_deriv (by simp)⟩
  filter_upwards [ball_mem_nhds (0 : ℝ) hr₀] with t ht
  rw [mem_ball, Real.dist_eq, sub_zero] at ht; exact (hγ_fr t ht).2

private lemma unitGrad_eq_of_nonpos {n : ℕ} {Ω U₁ U₂ : Set Euc[n + 1]} {x g₂ : Euc[n + 1]}
    {φ₁ φ₂ : Euc[n + 1] → ℝ} (hx : x ∈ frontier Ω) (hU₁ : IsOpen U₁) (hxU₁ : x ∈ U₁)
    (hφ₁cd : ContDiffOn ℝ 2 φ₁ U₁) (hφ₁Ω : ∀ y ∈ U₁, y ∈ Ω ↔ φ₁ y < 0)
    (hφ₁fr : ∀ y ∈ U₁, y ∈ frontier Ω ↔ φ₁ y = 0) (hg₁ : gradient φ₁ x ≠ 0)
    (hU₂ : IsOpen U₂) (hxU₂ : x ∈ U₂) (hfd₂ : HasGradientAt φ₂ g₂ x)
    (hg₂ : g₂ ≠ 0) (hφ₂x : φ₂ x = 0) (hφ₂le : ∀ y ∈ U₂, y ∈ closure Ω → φ₂ y ≤ 0) :
    ‖gradient φ₁ x‖⁻¹ • gradient φ₁ x = ‖g₂‖⁻¹ • g₂ := by
  have hg₁_pos : 0 < ‖gradient φ₁ x‖ := norm_pos_iff.mpr hg₁
  let u₁ := ‖gradient φ₁ x‖⁻¹ • gradient φ₁ x; have hu₁_norm : ‖u₁‖ = 1 := norm_inv_norm_smul hg₁
  have hfd₁ : HasGradientAt φ₁ (gradient φ₁ x) x :=
    ((hφ₁cd.contDiffAt (hU₁.mem_nhds hxU₁)).differentiableAt (by norm_num)).hasGradientAt
  have horth : ∀ v, inner ℝ (gradient φ₁ x) v = 0 → inner ℝ g₂ v = 0 := fun v hv ↦ by
    rcases exists_frontier_curve_tangent hx hU₁ hxU₁ hφ₁cd hφ₁fr hg₁ hv with ⟨γ, hγ0, hγfr, hγd⟩
    have hfd₂' : HasFDerivAt φ₂ (InnerProductSpace.toDual ℝ _ g₂) (γ 0) := by
      rw [hγ0]; exact hasGradientAt_iff_hasFDerivAt.mp hfd₂
    have hmax : IsLocalMax (φ₂ ∘ γ) 0 := by
      filter_upwards [hγfr, hγd.continuousAt.preimage_mem_nhds (hγ0.symm ▸ hU₂.mem_nhds hxU₂)]
        with t htfr htU₂
      simpa [Function.comp_apply, hγ0, hφ₂x] using hφ₂le (γ t) htU₂ (frontier_subset_closure htfr)
    exact hmax.hasDerivAt_eq_zero
      ((hfd₂'.comp_hasDerivAt 0 hγd).congr_deriv InnerProductSpace.toDual_apply_apply)
  let α : ℝ := inner ℝ g₂ u₁
  have hg₂_eq : g₂ = α • u₁ := by
    let w := g₂ - α • u₁
    have huw : inner ℝ u₁ w = 0 := by
      simp [w, α, inner_sub_right, real_inner_smul_right, hu₁_norm, real_inner_comm]
    have hgw := horth w ((mul_eq_zero.mp
      (real_inner_smul_left (gradient φ₁ x) w ‖gradient φ₁ x‖⁻¹ ▸ huw)).resolve_left
        (inv_ne_zero hg₁_pos.ne'))
    exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp
      (by rw [inner_sub_left, hgw, real_inner_smul_left, huw]; simp))
  have hα_nonneg : 0 ≤ α := by
    let σ : ℝ → Euc[n + 1] := fun t ↦ x - t • u₁
    have hσ0 : σ 0 = x := by simp [σ]
    have hσd : HasDerivAt σ (-u₁) 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const u₁).const_sub x).congr_deriv (by simp)
    have hlim : ∀ {ψ : Euc[n + 1] → ℝ} {w : Euc[n + 1]}, HasGradientAt ψ w x →
        Filter.Tendsto (slope (ψ ∘ σ) 0) (𝓝[>] 0) (𝓝 (-inner ℝ w u₁)) := fun {ψ w} hw ↦ by
      have hfd : HasFDerivAt ψ (InnerProductSpace.toDual ℝ _ _) (σ 0) :=
        hσ0.symm ▸ hasGradientAt_iff_hasFDerivAt.mp hw
      exact (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
        ((hfd.comp_hasDerivAt 0 hσd).congr_deriv
          (by rw [InnerProductSpace.toDual_apply_apply, inner_neg_right])).hasDerivWithinAt
    have htend₁ := hlim hfd₁
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hg₁_pos.ne']
      at htend₁
    have hφ₁0 : φ₁ (σ 0) = 0 := hσ0.symm ▸ (hφ₁fr x hxU₁).mp hx
    have hφ₂0 : φ₂ (σ 0) = 0 := hσ0.symm ▸ hφ₂x
    have hev₂ : ∀ᶠ t in 𝓝[>] 0, slope (φ₂ ∘ σ) 0 t ≤ 0 := by
      filter_upwards [htend₁.eventually (gt_mem_nhds (neg_lt_zero.mpr hg₁_pos)),
        self_mem_nhdsWithin,
        nhdsWithin_le_nhds (hσd.continuousAt.preimage_mem_nhds (hσ0.symm ▸ hU₁.mem_nhds hxU₁)),
        nhdsWithin_le_nhds (hσd.continuousAt.preimage_mem_nhds (hσ0.symm ▸ hU₂.mem_nhds hxU₂))]
        with t hlt₁ htpos htU₁ htU₂
      rw [slope_def_field, Function.comp_apply, Function.comp_apply, hφ₁0, sub_zero, sub_zero,
        div_lt_iff₀ htpos, zero_mul] at hlt₁
      rw [slope_def_field, Function.comp_apply, Function.comp_apply, hφ₂0, sub_zero, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg
        (hφ₂le (σ t) htU₂ (subset_closure ((hφ₁Ω (σ t) htU₁).mpr hlt₁))) htpos.le
    linarith [le_of_tendsto (hlim hfd₂) hev₂]
  have hα_pos : 0 < α := lt_of_le_of_ne hα_nonneg fun h0 ↦ hg₂ (by simp [hg₂_eq, ← h0])
  rw [hg₂_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, hu₁_norm, mul_one,
    smul_smul, inv_mul_cancel₀ hα_pos.ne', one_smul]

private lemma unitGrad_unique_at_frontier {n : ℕ} {Ω U₁ U₂ : Set Euc[n + 1]} {x : Euc[n + 1]}
    {φ₁ φ₂ : Euc[n + 1] → ℝ} (hx : x ∈ frontier Ω) (hU₁ : IsOpen U₁) (hxU₁ : x ∈ U₁)
    (hφ₁cd : ContDiffOn ℝ 2 φ₁ U₁) (hφ₁Ω : ∀ y ∈ U₁, y ∈ Ω ↔ φ₁ y < 0)
    (hφ₁fr : ∀ y ∈ U₁, y ∈ frontier Ω ↔ φ₁ y = 0) (hg₁ : gradient φ₁ x ≠ 0)
    (hU₂ : IsOpen U₂) (hxU₂ : x ∈ U₂) (hφ₂cd : ContDiffOn ℝ 2 φ₂ U₂)
    (hφ₂Ω : ∀ y ∈ U₂, y ∈ Ω ↔ φ₂ y < 0) (hφ₂fr : ∀ y ∈ U₂, y ∈ frontier Ω ↔ φ₂ y = 0)
    (hg₂ : gradient φ₂ x ≠ 0) :
    ‖gradient φ₁ x‖⁻¹ • gradient φ₁ x = ‖gradient φ₂ x‖⁻¹ • gradient φ₂ x :=
  unitGrad_eq_of_nonpos hx hU₁ hxU₁ hφ₁cd hφ₁Ω hφ₁fr hg₁ hU₂ hxU₂
    (((hφ₂cd.contDiffAt (hU₂.mem_nhds hxU₂)).differentiableAt (by norm_num)).hasGradientAt)
    hg₂ ((hφ₂fr x hxU₂).mp hx) fun y hyU₂ hycl ↦ by
      by_cases hyi : y ∈ interior Ω
      · exact ((hφ₂Ω y hyU₂).mp (interior_subset hyi)).le
      · exact ((hφ₂fr y hyU₂).mp ⟨hycl, hyi⟩).le

/-- Any two outward unit normals to `Ω` agree everywhere on `frontier Ω`. -/
theorem IsOutwardUnitNormal.eqOn_frontier {n : ℕ} {Ω : Set Euc[n + 1]}
    {ν₁ ν₂ : Euc[n + 1] → Euc[n + 1]} (hν₁ : IsOutwardUnitNormal Ω ν₁)
    (hν₂ : IsOutwardUnitNormal Ω ν₂) : EqOn ν₁ ν₂ (frontier Ω) := fun x hx ↦ by
  rcases hν₁ x hx with ⟨-, U₁, hU₁, hxU₁, φ₁, hφ₁cd, hφ₁Ω, hφ₁fr, hg₁, hν₁eq⟩
  rcases hν₂ x hx with ⟨-, U₂, hU₂, hxU₂, φ₂, hφ₂cd, hφ₂Ω, hφ₂fr, hg₂, hν₂eq⟩
  exact (hν₁eq.trans (unitGrad_unique_at_frontier hx hU₁ hxU₁ hφ₁cd hφ₁Ω hφ₁fr hg₁
    hU₂ hxU₂ hφ₂cd hφ₂Ω hφ₂fr hg₂)).trans hν₂eq.symm

/-- The outward unit normal to `Metric.ball c r` (`r > 0`) equals `x ↦ r⁻¹ • (x - c)` on `∂B`. -/
theorem isOutwardUnitNormal_ball_unique (n : ℕ) (c : Euc[n + 1]) {r : ℝ} (hr : 0 < r)
    {ν : Euc[n + 1] → Euc[n + 1]} (hν : IsOutwardUnitNormal (ball c r) ν) :
    ∀ x ∈ frontier (ball c r), ν x = r⁻¹ • (x - c) :=
  hν.eqOn_frontier (isOutwardUnitNormal_ball n c hr)

/-- Unnormalized mean curvature `H = k_1 + ⋯ + k_n` via tangential divergence of a local `C^1`
extension of `ν`. -/
def HasMeanCurvature {n : ℕ} (Ω : Set Euc[n + 1]) (ν : Euc[n + 1] → Euc[n + 1])
    (H : Euc[n + 1] → ℝ) : Prop :=
  IsOutwardUnitNormal Ω ν ∧ ∀ x ∈ frontier Ω, ∃ U, IsOpen U ∧ x ∈ U ∧
    ∃ νExt : Euc[n + 1] → Euc[n + 1], ContDiffOn ℝ 1 νExt U ∧ (∀ y ∈ U ∩ frontier Ω, νExt y = ν y) ∧
      H x = (∑ i : Fin (n + 1), inner ℝ (fderiv ℝ νExt x e[i]) e[i]) -
        inner ℝ (fderiv ℝ νExt x (ν x)) (ν x)

lemma hasMeanCurvature_iff {n : ℕ} (Ω : Set Euc[n + 1]) (ν : Euc[n + 1] → Euc[n + 1])
    (H : Euc[n + 1] → ℝ) :
    HasMeanCurvature Ω ν H ↔ IsOutwardUnitNormal Ω ν ∧ ∀ x ∈ frontier Ω, ∃ U, IsOpen U ∧ x ∈ U ∧
      ∃ νExt : Euc[n + 1] → Euc[n + 1], ContDiffOn ℝ 1 νExt U ∧
        (∀ y ∈ U ∩ frontier Ω, νExt y = ν y) ∧
        H x = (∑ i : Fin (n + 1), inner ℝ (fderiv ℝ νExt x e[i]) e[i]) -
          inner ℝ (fderiv ℝ νExt x (ν x)) (ν x) := Iff.rfl

private noncomputable def tangentialTrace {n : ℕ} (L : Euc[n + 1] →L[ℝ] Euc[n + 1])
    (u : Euc[n + 1]) : ℝ :=
  (∑ i : Fin (n + 1), inner ℝ (L e[i]) e[i]) - inner ℝ (L u) u

private lemma tangentialTrace_eq_sum_stdOrthonormalBasis {n : ℕ}
    (L : Euc[n + 1] →L[ℝ] Euc[n + 1]) {u : Euc[n + 1]} (hu : ‖u‖ = 1) :
    tangentialTrace L u = ∑ j : Fin (Module.finrank ℝ (ℝ ∙ u)ᗮ),
      inner ℝ (L (stdOrthonormalBasis ℝ (ℝ ∙ u)ᗮ j)) (stdOrthonormalBasis ℝ (ℝ ∙ u)ᗮ j) := by
  let K : Submodule ℝ Euc[n + 1] := (ℝ ∙ u)ᗮ; let b := stdOrthonormalBasis ℝ K
  have hsum_e : ∀ w : Euc[n + 1], ∑ i : Fin (n + 1), inner ℝ w e[i] • e[i] = w := fun w ↦ by
    ext k; simp [EuclideanSpace.inner_single_right, Pi.single_apply]
  have hdecomp : ∀ x : Euc[n + 1],
      x = inner ℝ u x • u + ∑ j, inner ℝ (b j : Euc[n + 1]) x • (b j : Euc[n + 1]) := fun x ↦ by
    let p : K := ⟨x - inner ℝ u x • u, mem_orth_sub_inner_smul hu x⟩
    have hrep := congrArg K.subtype (b.sum_repr' p)
    simp only [map_sum, map_smul, Submodule.subtype_apply] at hrep; dsimp [p] at hrep
    have hrep' : (∑ j, inner ℝ (b j : Euc[n + 1]) x • (b j : Euc[n + 1])) =
        x - inner ℝ u x • u := by
      rw [← hrep]; refine Finset.sum_congr rfl fun j _ ↦ congrArg (· • (b j : Euc[n + 1])) ?_
      rw [inner_sub_right, real_inner_smul_right,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b j).property, mul_zero, sub_zero]
    rw [hrep', add_sub_cancel]
  have hterm : ∀ i : Fin (n + 1), inner ℝ (L e[i]) e[i] = inner ℝ (L (inner ℝ u e[i] • e[i])) u +
      ∑ j, inner ℝ (L (inner ℝ (b j : Euc[n + 1]) e[i] • e[i])) (b j) := fun i ↦ by
    calc inner ℝ (L e[i]) e[i]
        = inner ℝ (L e[i]) (inner ℝ u e[i] • u +
            ∑ j, inner ℝ (b j : Euc[n + 1]) e[i] • (b j : Euc[n + 1])) := by rw [← hdecomp e[i]]
      _ = _ := by
          rw [inner_add_right, inner_sum, real_inner_smul_right, map_smul, real_inner_smul_left]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [real_inner_smul_right, map_smul, real_inner_smul_left]
  have hsum_all : ∑ i : Fin (n + 1), inner ℝ (L e[i]) e[i] =
      inner ℝ (L u) u + ∑ j, inner ℝ (L (b j)) (b j) := by
    simp_rw [hterm, Finset.sum_add_distrib]; congr 1
    · rw [← sum_inner, ← map_sum, hsum_e u]
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← sum_inner, ← map_sum, hsum_e (b j)]
  dsimp [tangentialTrace]; linarith [hsum_all]

private lemma tangentialTrace_congr_orth {n : ℕ} {L₁ L₂ : Euc[n + 1] →L[ℝ] Euc[n + 1]}
    {u : Euc[n + 1]} (hu : ‖u‖ = 1) (horth : ∀ v : Euc[n + 1], inner ℝ u v = 0 → L₁ v = L₂ v) :
    tangentialTrace L₁ u = tangentialTrace L₂ u := by
  rw [tangentialTrace_eq_sum_stdOrthonormalBasis L₁ hu,
    tangentialTrace_eq_sum_stdOrthonormalBasis L₂ hu]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [horth _ (real_inner_comm _ u ▸
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (stdOrthonormalBasis ℝ
          (ℝ ∙ u)ᗮ j).property)]

private lemma fderiv_ext_eq_on_orth {n : ℕ} {Ω W₁ W₂ : Set Euc[n + 1]} {x : Euc[n + 1]}
    {ν νExt₁ νExt₂ : Euc[n + 1] → Euc[n + 1]} (hν : IsOutwardUnitNormal Ω ν) (hx : x ∈ frontier Ω)
    (hW₁ : IsOpen W₁) (hxW₁ : x ∈ W₁) (hcd₁ : ContDiffOn ℝ 1 νExt₁ W₁)
    (hag₁ : ∀ y ∈ W₁ ∩ frontier Ω, νExt₁ y = ν y)
    (hW₂ : IsOpen W₂) (hxW₂ : x ∈ W₂) (hcd₂ : ContDiffOn ℝ 1 νExt₂ W₂)
    (hag₂ : ∀ y ∈ W₂ ∩ frontier Ω, νExt₂ y = ν y) :
    tangentialTrace (fderiv ℝ νExt₁ x) (ν x) = tangentialTrace (fderiv ℝ νExt₂ x) (ν x) := by
  rcases hν x hx with ⟨hν1, U, hU, hxU, φ, hφcd, -, hφfr, hg, hνeq⟩
  refine tangentialTrace_congr_orth hν1 fun v hv ↦ ?_
  have hv_g : inner ℝ (gradient φ x) v = 0 :=
    (mul_eq_zero.mp (by rwa [hνeq, real_inner_smul_left] at hv)).resolve_left
      (inv_ne_zero (norm_pos_iff.mpr hg).ne')
  rcases exists_frontier_curve_tangent hx hU hxU hφcd hφfr hg hv_g with ⟨γ, hγ0, hγfr, hγd⟩
  have hd₁ : HasFDerivAt νExt₁ (fderiv ℝ νExt₁ x) (γ 0) :=
    hγ0.symm ▸ ((hcd₁.contDiffAt (hW₁.mem_nhds hxW₁)).differentiableAt one_ne_zero).hasFDerivAt
  have hd₂ : HasFDerivAt νExt₂ (fderiv ℝ νExt₂ x) (γ 0) :=
    hγ0.symm ▸ ((hcd₂.contDiffAt (hW₂.mem_nhds hxW₂)).differentiableAt one_ne_zero).hasFDerivAt
  have hev : (νExt₁ ∘ γ) =ᶠ[𝓝 0] (νExt₂ ∘ γ) := by
    filter_upwards [hγfr, hγd.continuousAt.preimage_mem_nhds (hγ0.symm ▸ hW₁.mem_nhds hxW₁),
      hγd.continuousAt.preimage_mem_nhds (hγ0.symm ▸ hW₂.mem_nhds hxW₂)] with t htfr htW₁ htW₂
    exact (hag₁ (γ t) ⟨htW₁, htfr⟩).trans (hag₂ (γ t) ⟨htW₂, htfr⟩).symm
  exact (hd₁.comp_hasDerivAt 0 hγd).unique ((hd₂.comp_hasDerivAt 0 hγd).congr_of_eventuallyEq hev)

private lemma contDiffOn_unitGrad_of_isOpen {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {U : Set E} {φ : E → ℝ}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U) :
    IsOpen {y ∈ U | gradient φ y ≠ 0} ∧
      ContDiffOn ℝ 1 (fun y ↦ ‖gradient φ y‖⁻¹ • gradient φ y) {y ∈ U | gradient φ y ≠ 0} := by
  have hg : ContDiffOn ℝ 1 (gradient φ) U := contDiffOn_gradient_of_isOpen hU hφ
  have hgW : ContDiffOn ℝ 1 (gradient φ) {y ∈ U | gradient φ y ≠ 0} := hg.mono fun _ h ↦ h.1
  exact ⟨hg.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton,
    ((hgW.norm ℝ fun _ hy ↦ hy.2).inv fun _ hy ↦ norm_ne_zero_iff.mpr hy.2).smul hgW⟩

private lemma meanCurvature_eq_tangentialTrace_unitGrad {n : ℕ} {Ω U : Set Euc[n + 1]}
    {ν : Euc[n + 1] → Euc[n + 1]} {H φ : Euc[n + 1] → ℝ}
    (hH : HasMeanCurvature Ω ν H) (hU : IsOpen U) (hφcd : ContDiffOn ℝ 2 φ U)
    (hφΩ : ∀ y ∈ U, y ∈ Ω ↔ φ y < 0) (hφfr : ∀ y ∈ U, y ∈ frontier Ω ↔ φ y = 0) :
    let W := {y ∈ U | gradient φ y ≠ 0}
    let ν₀ := fun y ↦ ‖gradient φ y‖⁻¹ • gradient φ y
    ∀ y ∈ W ∩ frontier Ω, ν₀ y = ν y ∧ H y = tangentialTrace (fderiv ℝ ν₀ y) (ν₀ y) := by
  intro W ν₀; rcases contDiffOn_unitGrad_of_isOpen hU hφcd with ⟨hWopen, hν₀cd⟩
  have hag : ∀ y ∈ W ∩ frontier Ω, ν₀ y = ν y := fun y ⟨hyW, hyfr⟩ ↦ by
    rcases hH.1 y hyfr with ⟨-, U₂, hU₂, hyU₂, φ₂, hφ₂cd, hφ₂Ω, hφ₂fr, hg₂, hνy⟩
    exact (unitGrad_unique_at_frontier hyfr hU hyW.1 hφcd hφΩ hφfr hyW.2
      hU₂ hyU₂ hφ₂cd hφ₂Ω hφ₂fr hg₂).trans hνy.symm
  refine fun y hy ↦ ⟨hag y hy, ?_⟩
  rcases hH.2 y hy.2 with ⟨W₂, hW₂, hyW₂, νExt, hcd₂, hag₂, hHy⟩
  have htr := fderiv_ext_eq_on_orth hH.1 hy.2 hW₂ hyW₂ hcd₂ hag₂ hWopen hy.1 hν₀cd hag
  rw [hHy]; exact htr.trans (by rw [hag y hy])

/-- Any two mean curvature functions associated with `Ω` agree everywhere on `frontier Ω`. -/
theorem HasMeanCurvature.eqOn_frontier {n : ℕ} {Ω : Set Euc[n + 1]}
    {ν₁ ν₂ : Euc[n + 1] → Euc[n + 1]} {H₁ H₂ : Euc[n + 1] → ℝ}
    (hH₁ : HasMeanCurvature Ω ν₁ H₁) (hH₂ : HasMeanCurvature Ω ν₂ H₂) :
    EqOn H₁ H₂ (frontier Ω) := fun x hx ↦ by
  have hνeq : EqOn ν₁ ν₂ (frontier Ω) := hH₁.1.eqOn_frontier hH₂.1
  rcases hH₁.2 x hx with ⟨W₁, hW₁, hxW₁, νExt₁, hcd₁, hag₁, hH₁x⟩
  rcases hH₂.2 x hx with ⟨W₂, hW₂, hxW₂, νExt₂, hcd₂, hag₂, hH₂x⟩
  change H₁ x = H₂ x; rw [hH₁x, hH₂x, ← hνeq hx]
  exact fderiv_ext_eq_on_orth hH₁.1 hx hW₁ hxW₁ hcd₁ hag₁ hW₂ hxW₂ hcd₂
    (fun y hy ↦ (hag₂ y hy).trans (hνeq hy.2).symm)

/-- Every `C^2` bounded open set in `ℝ^{n+1}` admits `ν` and `H` with `HasMeanCurvature Ω ν H`. -/
theorem IsC2BoundedOpen.exists_hasMeanCurvature {n : ℕ} {Ω : Set Euc[n + 1]}
    (hΩ : IsC2BoundedOpen n Ω) : ∃ ν H, HasMeanCurvature Ω ν H := by
  classical
  choose U hU hxU φ hφcd hφΩ hφfr hg using hΩ.2.2.2
  let ν : Euc[n + 1] → Euc[n + 1] :=
    fun x ↦ if hx : x ∈ frontier Ω then ‖gradient (φ x hx) x‖⁻¹ • gradient (φ x hx) x else 0
  have hν : IsOutwardUnitNormal Ω ν := fun x hx ↦
    ⟨by simp only [ν, hx, ↓reduceDIte]; exact norm_inv_norm_smul (hg x hx),
      U x hx, hU x hx, hxU x hx, φ x hx, hφcd x hx, hφΩ x hx, hφfr x hx, hg x hx, by simp [ν, hx]⟩
  let ν₀ := fun x (hx : x ∈ frontier Ω) y ↦ ‖gradient (φ x hx) y‖⁻¹ • gradient (φ x hx) y
  let H : Euc[n + 1] → ℝ :=
    fun x ↦ if hx : x ∈ frontier Ω then tangentialTrace (fderiv ℝ (ν₀ x hx) x) (ν x) else 0
  refine ⟨ν, H, hν, fun x hx ↦ ?_⟩
  rcases contDiffOn_unitGrad_of_isOpen (hU x hx) (hφcd x hx) with ⟨hWopen, hν₀cd⟩
  refine ⟨{y ∈ U x hx | gradient (φ x hx) y ≠ 0}, hWopen, ⟨hxU x hx, hg x hx⟩, ν₀ x hx, hν₀cd,
    fun y ⟨hyW, hyfr⟩ ↦ ?_, by simp [H, hx, tangentialTrace]⟩
  simp only [ν, hyfr, ↓reduceDIte, ν₀]
  exact unitGrad_unique_at_frontier hyfr (hU x hx) hyW.1 (hφcd x hx) (hφΩ x hx) (hφfr x hx)
    hyW.2 (hU y hyfr) (hxU y hyfr) (hφcd y hyfr) (hφΩ y hyfr) (hφfr y hyfr) (hg y hyfr)

/-- On a `C^2` bounded open set `Ω`, any `H` with `HasMeanCurvature Ω ν H` is continuous on `∂Ω`. -/
theorem HasMeanCurvature.continuousOn_frontier {n : ℕ} {Ω : Set Euc[n + 1]}
    {ν : Euc[n + 1] → Euc[n + 1]} {H : Euc[n + 1] → ℝ}
    (hΩ : IsC2BoundedOpen n Ω) (hH : HasMeanCurvature Ω ν H) : ContinuousOn H (frontier Ω) := by
  intro x hx; rcases hΩ.2.2.2 x hx with ⟨U, hU, hxU, φ, hφcd, hφΩ, hφfr, hg⟩
  let W : Set Euc[n + 1] := {y ∈ U | gradient φ y ≠ 0}
  let ν₀ : Euc[n + 1] → Euc[n + 1] := fun y ↦ ‖gradient φ y‖⁻¹ • gradient φ y
  rcases contDiffOn_unitGrad_of_isOpen hU hφcd with ⟨hWopen, hν₀cd⟩
  have hloc := meanCurvature_eq_tangentialTrace_unitGrad hH hU hφcd hφΩ hφfr
  have hf_cont : ContinuousOn (fderiv ℝ ν₀) W := hν₀cd.continuousOn_fderiv_of_isOpen hWopen le_rfl
  have hsum_cont : ContinuousOn (fun y ↦ ∑ i : Fin (n + 1), inner ℝ (fderiv ℝ ν₀ y e[i]) e[i]) W :=
    Finset.univ.induction_on continuousOn_const fun i _ hi ih ↦ by
      simp_rw [Finset.sum_insert hi]
      exact (((ContinuousLinearMap.apply ℝ _ e[i]).continuous.comp_continuousOn hf_cont).inner
        continuousOn_const).add ih
  have htr_cont : ContinuousOn (fun y ↦ tangentialTrace (fderiv ℝ ν₀ y) (ν₀ y)) W :=
    hsum_cont.sub ((isBoundedBilinearMap_apply.continuous.comp_continuousOn
      (hf_cont.prodMk hν₀cd.continuousOn)).inner hν₀cd.continuousOn)
  have hmem : W ∩ frontier Ω ∈ 𝓝[frontier Ω] x :=
    Filter.inter_mem (nhdsWithin_le_nhds (hWopen.mem_nhds ⟨hxU, hg⟩)) self_mem_nhdsWithin
  exact (htr_cont.continuousAt (hWopen.mem_nhds ⟨hxU, hg⟩)).continuousWithinAt.congr_of_eventuallyEq
    (Filter.eventually_of_mem hmem fun y hy ↦ (hloc y hy).2) (hloc x ⟨⟨hxU, hg⟩, hx⟩).2

private lemma parabolic_hessian_lower_bound {n : ℕ} {U : Set Euc[n + 1]} {c x₀ u₀ : Euc[n + 1]}
    {R : ℝ} {φ : Euc[n + 1] → ℝ} (hR_pos : 0 < R) (hu₀_norm : ‖u₀‖ = 1) (hx₀c : x₀ - c = R • u₀)
    (hU : IsOpen U) (hx₀U : x₀ ∈ U) (hφcd : ContDiffOn ℝ 2 φ U) (hφ0 : φ x₀ = 0)
    (hφ_nonneg : ∀ y ∈ U, R ≤ ‖y - c‖ → 0 ≤ φ y)
    (hg_diff : DifferentiableAt ℝ (gradient φ) x₀)
    (hg_eq : gradient φ x₀ = ‖gradient φ x₀‖ • u₀) {w : Euc[n + 1]} (hw : ‖w‖ = 1)
    (huw : inner ℝ u₀ w = 0) :
    R⁻¹ * ‖gradient φ x₀‖ ≤ inner ℝ (fderiv ℝ (gradient φ) x₀ w) w := by
  have hgu₀ : inner ℝ (gradient φ x₀) u₀ = ‖gradient φ x₀‖ := by
    conv_lhs => rw [hg_eq]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu₀_norm, one_pow, mul_one]
  let γ : ℝ → Euc[n + 1] := fun t ↦ x₀ + t • w - ((2 * R)⁻¹ * t ^ 2) • u₀
  have hγ0 : γ 0 = x₀ := by simp [γ]
  have hγR : ∀ t : ℝ, R ≤ ‖γ t - c‖ := fun t ↦ by
    have hsub : γ t - c = (R - (2 * R)⁻¹ * t ^ 2) • u₀ + t • w := by
      dsimp [γ]; rw [sub_right_comm, add_sub_right_comm, hx₀c, sub_eq_add_neg, add_right_comm,
        ← sub_eq_add_neg, ← sub_smul]
    have hsq : ‖γ t - c‖ ^ 2 = R ^ 2 + ((2 * R)⁻¹ * t ^ 2) ^ 2 := by
      rw [hsub, norm_add_sq_real, norm_smul, hu₀_norm, mul_one, norm_smul, hw, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
        real_inner_smul_right, huw, mul_zero, mul_zero, mul_zero, add_zero]
      have hR2 : 2 * R * (2 * R)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
      linear_combination -t ^ 2 * hR2
    have hge : R ^ 2 ≤ ‖γ t - c‖ ^ 2 := by
      rw [hsq]; nlinarith [sq_nonneg ((2 * R)⁻¹ * t ^ 2)]
    nlinarith [norm_nonneg (γ t - c)]
  let γ' : ℝ → Euc[n + 1] := fun t ↦ w - (R⁻¹ * t) • u₀
  have hγd : ∀ t : ℝ, HasDerivAt γ (γ' t) t := fun t ↦
    ((((hasDerivAt_id t).smul_const w).const_add x₀).congr_deriv (one_smul ℝ w)).fun_sub
      ((((hasDerivAt_pow 2 t).const_mul (2 * R)⁻¹).smul_const u₀).congr_deriv
        (by congr 1; field_simp [hR_pos.ne']; ring))
  have hγ'0 : γ' 0 = w := by simp [γ']
  let h₁ : ℝ → ℝ := fun t ↦ inner ℝ (((gradient φ) ∘ γ) t) (γ' t)
  have hh_d : ∀ t : ℝ, γ t ∈ U → HasDerivAt (φ ∘ γ) (h₁ t) t := fun t htU ↦
    ((((hφcd.contDiffAt (hU.mem_nhds htU)).differentiableAt
      (by norm_num)).hasGradientAt.hasFDerivAt).comp_hasDerivAt t (hγd t)).congr_deriv
        InnerProductSpace.toDual_apply_apply
  have hh₁0 : h₁ 0 = 0 := by dsimp [h₁]; rw [hγ0, hγ'0, hg_eq, real_inner_smul_left, huw, mul_zero]
  have hh₁_d0 : HasDerivAt h₁
      (inner ℝ (fderiv ℝ (gradient φ) x₀ w) w - R⁻¹ * ‖gradient φ x₀‖) 0 := by
    have hfd_g : HasFDerivAt (gradient φ) (fderiv ℝ (gradient φ) x₀) (γ 0) :=
      hγ0.symm ▸ hg_diff.hasFDerivAt
    have hd_g : HasDerivAt ((gradient φ) ∘ γ) (fderiv ℝ (gradient φ) x₀ w) 0 :=
      (hfd_g.comp_hasDerivAt 0 (hγd 0)).congr_deriv (by rw [hγ'0])
    have hd_γ' : HasDerivAt γ' (-(R⁻¹ • u₀)) 0 :=
      ((hasDerivAt_const (0 : ℝ) w).fun_sub
        ((((hasDerivAt_id (0 : ℝ)).const_mul R⁻¹).smul_const u₀).congr_deriv
          (by rw [mul_one]))).congr_deriv (zero_sub _)
    refine (hd_g.inner ℝ hd_γ').congr_deriv ?_; dsimp only [Function.comp_apply]
    rw [hγ0, hγ'0, inner_neg_right, real_inner_smul_right, hgu₀]; ring
  by_contra hlt; push Not at hlt
  have htend := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hh₁_d0.hasDerivWithinAt
  have hev_neg : ∀ᶠ t in 𝓝[>] 0, h₁ t < 0 ∧ γ t ∈ U := by
    filter_upwards [htend.eventually (gt_mem_nhds (sub_neg.mpr hlt)), self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((hγd 0).continuousAt.preimage_mem_nhds
        (hγ0.symm ▸ hU.mem_nhds hx₀U))] with t hsl htpos htU
    rw [slope_def_field, hh₁0, sub_zero, sub_zero, div_lt_iff₀ htpos, zero_mul] at hsl
    exact ⟨hsl, htU⟩
  rcases Metric.mem_nhdsWithin_iff.mp hev_neg with ⟨δ, hδ, hδ_prop⟩
  let t₁ := δ / 2; have ht₁_pos : 0 < t₁ := half_pos hδ
  have ht₁_sub : ∀ s ∈ Icc (0 : ℝ) t₁, s > 0 → h₁ s < 0 ∧ γ s ∈ U := fun s hs hspos ↦
    hδ_prop ⟨by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hspos]
      linarith [hs.2, show t₁ = δ / 2 from rfl], hspos⟩
  have hγU_Icc : ∀ s ∈ Icc (0 : ℝ) t₁, γ s ∈ U := fun s hs ↦
    if hs0 : s = 0 then by simpa [hs0, hγ0] using hx₀U
    else (ht₁_sub s hs (lt_of_le_of_ne hs.1 (Ne.symm hs0))).2
  rcases exists_hasDerivAt_eq_slope (φ ∘ γ) h₁ ht₁_pos
      (fun s hs ↦ (hh_d s (hγU_Icc s hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ hh_d s (hγU_Icc s ⟨hs.1.le, hs.2.le⟩)) with ⟨ξ, hξ, hslope⟩
  have hξ_neg : h₁ ξ < 0 := (ht₁_sub ξ ⟨hξ.1.le, hξ.2.le⟩ hξ.1).1
  rw [Function.comp_apply, Function.comp_apply, hγ0, hφ0, sub_zero, sub_zero,
    eq_div_iff ht₁_pos.ne'] at hslope
  linarith [hφ_nonneg (γ t₁) (hγU_Icc t₁ ⟨ht₁_pos.le, le_rfl⟩) (hγR t₁),
    show φ (γ t₁) < 0 by nlinarith]

/-- Sharp enclosing-sphere curvature bound: for any interior point `c ∈ Ω` of a `C^2` bounded open
set `Ω ⊆ ℝ^{n+1}`, any point `x₀ ∈ closure Ω` maximizing `x ↦ ‖x - c‖` lies on `frontier Ω` with
`R := ‖x₀ - c‖ > 0`, `ν x₀ = R⁻¹ • (x₀ - c)`, and `(n : ℝ) / R ≤ H x₀`. -/
theorem IsC2BoundedOpen.enclosing_sphere_meanCurvature_ge {n : ℕ} {Ω : Set Euc[n + 1]}
    {ν : Euc[n + 1] → Euc[n + 1]} {H : Euc[n + 1] → ℝ} {c x₀ : Euc[n + 1]}
    (hΩ : IsC2BoundedOpen n Ω) (hH : HasMeanCurvature Ω ν H) (hc : c ∈ Ω)
    (hx₀_cl : x₀ ∈ closure Ω) (hx₀_max : ∀ y ∈ closure Ω, ‖y - c‖ ≤ ‖x₀ - c‖) :
    x₀ ∈ frontier Ω ∧ 0 < ‖x₀ - c‖ ∧ ν x₀ = ‖x₀ - c‖⁻¹ • (x₀ - c) ∧
      (n : ℝ) / ‖x₀ - c‖ ≤ H x₀ := by
  rcases Metric.isOpen_iff.mp hΩ.1 c hc with ⟨r₀, hr₀, hball_c⟩
  let R : ℝ := ‖x₀ - c‖
  have hR_pos : 0 < R := by
    let p := c + (r₀ / 2) • e[(0 : Fin (n + 1))]
    have hp_norm : ‖p - c‖ = r₀ / 2 := by
      rw [show p - c = (r₀ / 2) • e[(0 : Fin (n + 1))] by simp [p], norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hr₀)]; simp [PiLp.norm_single]
    have hle : ‖p - c‖ ≤ R := hx₀_max _ (subset_closure (hball_c (by
      rw [mem_ball, dist_eq_norm, hp_norm]; linarith)))
    linarith
  have hout : ∀ y : Euc[n + 1], R ≤ ‖y - c‖ → y ∉ Ω := fun y hy hyΩ ↦ by
    rcases Metric.isOpen_iff.mp hΩ.1 y hyΩ with ⟨ε, hε, hball_y⟩
    have hy_pos : 0 < ‖y - c‖ := lt_of_lt_of_le hR_pos hy; let v := ‖y - c‖⁻¹ • (y - c)
    have hv : ‖v‖ = 1 := norm_inv_norm_smul (norm_pos_iff.mp hy_pos); let z := y + (ε / 2) • v
    have hz_le : ‖z - c‖ ≤ R := hx₀_max _ (subset_closure (hball_y (by
      rw [mem_ball, dist_eq_norm, show z - y = (ε / 2) • v by simp [z],
        norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hε), hv, mul_one]; linarith)))
    have hzc : z - c = (‖y - c‖ + ε / 2) • v := by
      dsimp [z]; rw [add_sub_right_comm, add_smul]; simp [v, smul_smul, hy_pos.ne']
    rw [hzc, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hv, mul_one] at hz_le
    linarith
  have hx₀_fr : x₀ ∈ frontier Ω := ⟨hx₀_cl, fun h ↦ hout x₀ le_rfl (interior_subset h)⟩
  let u₀ : Euc[n + 1] := R⁻¹ • (x₀ - c)
  have hu₀_norm : ‖u₀‖ = 1 := norm_inv_norm_smul (norm_pos_iff.mp hR_pos)
  have hx₀c : x₀ - c = R • u₀ := by simp [u₀, smul_smul, hR_pos.ne']
  rcases hΩ.2.2.2 x₀ hx₀_fr with ⟨U, hU, hx₀U, φ, hφcd, hφΩ, hφfr, hg⟩
  have hg_pos : 0 < ‖gradient φ x₀‖ := norm_pos_iff.mpr hg
  have hg_diff : DifferentiableAt ℝ (gradient φ) x₀ :=
    ((contDiffOn_gradient_of_isOpen hU hφcd).contDiffAt (hU.mem_nhds hx₀U)).differentiableAt
      one_ne_zero
  have hunit : ‖gradient φ x₀‖⁻¹ • gradient φ x₀ = u₀ := by
    have hg₂_ne : (2 : ℝ) • (x₀ - c) ≠ 0 := fun h0 ↦ hR_pos.ne' (by
      have hxc : x₀ - c = 0 := (smul_eq_zero.mp h0).resolve_left two_ne_zero; simp [R, hxc])
    have h := unitGrad_eq_of_nonpos hx₀_fr hU hx₀U hφcd hφΩ hφfr hg isOpen_univ (mem_univ x₀)
      (hasGradientAt_norm_sub_sq_sub c R x₀) hg₂_ne (sub_self (R ^ 2)) fun y _ hycl ↦
        sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) (hx₀_max y hycl) 2)
    rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      show ‖x₀ - c‖ = R from rfl, smul_smul]; dsimp [u₀]; congr 1; field_simp [hR_pos.ne']
  have hg_eq : gradient φ x₀ = ‖gradient φ x₀‖ • u₀ := by
    symm; calc ‖gradient φ x₀‖ • u₀
        = ‖gradient φ x₀‖ • (‖gradient φ x₀‖⁻¹ • gradient φ x₀) := by rw [hunit]
      _ = gradient φ x₀ := smul_inv_smul₀ hg_pos.ne' _
  let ν₀ : Euc[n + 1] → Euc[n + 1] := fun y ↦ ‖gradient φ y‖⁻¹ • gradient φ y
  have hloc := meanCurvature_eq_tangentialTrace_unitGrad hH hU hφcd hφΩ hφfr x₀ ⟨⟨hx₀U, hg⟩, hx₀_fr⟩
  have hHx₀ : H x₀ = tangentialTrace (fderiv ℝ ν₀ x₀) u₀ :=
    hloc.2.trans (congrArg (tangentialTrace (fderiv ℝ ν₀ x₀)) hunit)
  have hinv_diff : DifferentiableAt ℝ (fun y ↦ ‖gradient φ y‖⁻¹) x₀ :=
    (hg_diff.norm ℝ hg).inv (norm_ne_zero_iff.mpr hg)
  have hfderiv_ν₀ : ∀ w : Euc[n + 1], ‖w‖ = 1 → inner ℝ u₀ w = 0 →
      R⁻¹ ≤ inner ℝ (fderiv ℝ ν₀ x₀ w) w := fun w hw huw ↦ by
    have hfd_ν₀ : HasFDerivAt ν₀
        ((fderiv ℝ (fun y ↦ ‖gradient φ y‖⁻¹) x₀).smulRight (gradient φ x₀) +
          ‖gradient φ x₀‖⁻¹ • fderiv ℝ (gradient φ) x₀) x₀ :=
      (hinv_diff.hasFDerivAt.smul hg_diff.hasFDerivAt).congr_fderiv (add_comm _ _)
    have hgw0 : inner ℝ (gradient φ x₀) w = 0 := by rw [hg_eq, real_inner_smul_left, huw, mul_zero]
    rw [hfd_ν₀.fderiv]; simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      inner_add_left, real_inner_smul_left, hgw0, mul_zero, zero_add]
    have hpar := parabolic_hessian_lower_bound hR_pos hu₀_norm hx₀c hU hx₀U hφcd
      ((hφfr x₀ hx₀U).mp hx₀_fr) (fun y hyU hyR ↦ le_of_not_gt fun hlt ↦
        hout y hyR ((hφΩ y hyU).mpr hlt)) hg_diff hg_eq hw huw
    calc R⁻¹ = ‖gradient φ x₀‖⁻¹ * (R⁻¹ * ‖gradient φ x₀‖) := by field_simp [hg_pos.ne']
      _ ≤ ‖gradient φ x₀‖⁻¹ * inner ℝ (fderiv ℝ (gradient φ) x₀ w) w :=
          mul_le_mul_of_nonneg_left hpar (inv_nonneg.mpr hg_pos.le)
  refine ⟨hx₀_fr, hR_pos, hloc.1.symm.trans hunit, ?_⟩
  rw [hHx₀, tangentialTrace_eq_sum_stdOrthonormalBasis _ hu₀_norm, div_eq_mul_inv]
  let b := stdOrthonormalBasis ℝ (ℝ ∙ u₀)ᗮ
  calc (n : ℝ) * R⁻¹ = ∑ _j : Fin (Module.finrank ℝ (ℝ ∙ u₀)ᗮ), R⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, finrank_orth_unit hu₀_norm,
          nsmul_eq_mul]
    _ ≤ ∑ j, inner ℝ (fderiv ℝ ν₀ x₀ (b j)) (b j) := Finset.sum_le_sum fun j _ ↦
        hfderiv_ν₀ (b j) ((Submodule.norm_coe (b j)).trans (b.orthonormal.1 j))
          (real_inner_comm _ u₀ ▸ Submodule.mem_orthogonal_singleton_iff_inner_left.mp
              (b j).property)

/-- Every `C^2` bounded nonempty open set `Ω ⊆ ℝ^{n+1}` (`n ≥ 1`) has `x ∈ ∂Ω` with `H x > 0`. -/
theorem IsC2BoundedOpen.exists_pos_meanCurvature {n : ℕ} (hn : 1 ≤ n) {Ω : Set Euc[n + 1]}
    {ν : Euc[n + 1] → Euc[n + 1]} {H : Euc[n + 1] → ℝ}
    (hΩ : IsC2BoundedOpen n Ω) (hH : HasMeanCurvature Ω ν H) : ∃ x ∈ frontier Ω, 0 < H x := by
  rcases hΩ.2.2.1 with ⟨c, hc⟩
  rcases (isCompact_of_isClosed_isBounded isClosed_closure hΩ.2.1.closure).exists_isMaxOn
    ⟨c, subset_closure hc⟩ (continuous_id.sub (continuous_const (y := c))).norm.continuousOn
      with ⟨x₀, hx₀_cl, hx₀_max⟩
  rcases hΩ.enclosing_sphere_meanCurvature_ge hH hc hx₀_cl (fun y hy ↦ hx₀_max hy) with
    ⟨hx₀_fr, hR_pos, -, hge⟩
  exact ⟨x₀, hx₀_fr, lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hn) hR_pos) hge⟩

/-- An open Euclidean ball `Metric.ball c r` (`r > 0`) has constant mean curvature `n / r`. -/
theorem hasMeanCurvature_ball (n : ℕ) (c : Euc[n + 1]) {r : ℝ} (hr : 0 < r) :
    HasMeanCurvature (ball c r) (fun x ↦ r⁻¹ • (x - c)) (fun _ ↦ (n : ℝ) / r) := by
  have hν := isOutwardUnitNormal_ball n c hr
  refine ⟨hν, fun x hx ↦ ⟨univ, isOpen_univ, mem_univ x, fun y ↦ r⁻¹ • (y - c),
    ((contDiff_id.sub contDiff_const).const_smul r⁻¹).contDiffOn, fun _ _ ↦ rfl, ?_⟩⟩
  have hfd : fderiv ℝ (fun y : Euc[n + 1] ↦ r⁻¹ • (y - c)) x =
      r⁻¹ • ContinuousLinearMap.id ℝ Euc[n + 1] :=
    (((hasFDerivAt_id x).sub_const c).const_smul r⁻¹).fderiv
  rw [hfd]; simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
    real_inner_self_eq_norm_sq, (hν x hx).1, PiLp.norm_single, norm_one, one_pow, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hr.ne']; push_cast; ring

/-- Positive dilation `Ω ↦ r • Ω` scales the mean curvature to `y ↦ r⁻¹ * H (r⁻¹ • y)`. -/
theorem hasMeanCurvature_smul {n : ℕ} {Ω : Set Euc[n + 1]} {ν : Euc[n + 1] → Euc[n + 1]}
    {H : Euc[n + 1] → ℝ} {r : ℝ} (hr : 0 < r) (hH : HasMeanCurvature Ω ν H) :
    HasMeanCurvature (r • Ω) (fun y ↦ ν (r⁻¹ • y)) (fun y ↦ r⁻¹ * H (r⁻¹ • y)) := by
  have hmem_fr : ∀ y, y ∈ frontier (r • Ω) ↔ r⁻¹ • y ∈ frontier Ω := fun y ↦ by
    rw [frontier_smul_of_pos hr, mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  let L : Euc[n + 1] →L[ℝ] Euc[n + 1] := r⁻¹ • ContinuousLinearMap.id ℝ Euc[n + 1]
  have hmaps : ∀ U : Set Euc[n + 1], MapsTo L (r • U) U :=
    fun _ _ hz ↦ (mem_smul_set_iff_inv_smul_mem₀ hr.ne' _ _).mp hz
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rcases hH.1 (r⁻¹ • y) ((hmem_fr y).mp hy) with
      ⟨hν1, U, hUopen, hxU, φ, hφcd, hφΩ, hφfr, hgrad_ne, hνeq⟩
    have hgrad_eq : gradient (fun z ↦ φ (r⁻¹ • z)) y = r⁻¹ • gradient φ (r⁻¹ • y) := by
      have hfd : HasFDerivAt (fun z ↦ φ (r⁻¹ • z)) (fderiv ℝ φ (r⁻¹ • y) ∘L L) y :=
        ((hφcd.contDiffAt (hUopen.mem_nhds hxU)).differentiableAt
          (by norm_num)).hasFDerivAt.comp y L.hasFDerivAt
      apply (InnerProductSpace.toDual ℝ Euc[n + 1]).injective
      rw [toDual_gradient, hfd.fderiv, map_smul, toDual_gradient]; ext v; simp [L]
    refine ⟨hν1, r • U, hUopen.smul₀ hr.ne', (mem_smul_set_iff_inv_smul_mem₀ hr.ne' _ _).mpr hxU,
      fun z ↦ φ (r⁻¹ • z), hφcd.comp L.contDiff.contDiffOn (hmaps U),
      fun _ hz ↦ (mem_smul_set_iff_inv_smul_mem₀ hr.ne' _ _).trans (hφΩ _ (hmaps U hz)),
      fun _ hz ↦ (hmem_fr _).trans (hφfr _ (hmaps U hz)),
      by rw [hgrad_eq]; exact smul_ne_zero (inv_ne_zero hr.ne') hgrad_ne, ?_⟩
    dsimp only; rw [hgrad_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), mul_inv,
      inv_inv, smul_smul, show r * ‖gradient φ (r⁻¹ • y)‖⁻¹ * r⁻¹ = ‖gradient φ (r⁻¹ • y)‖⁻¹ by
        field_simp [hr.ne'], hνeq]
  · rcases hH.2 (r⁻¹ • y) ((hmem_fr y).mp hy) with ⟨U, hUopen, hxU, νExt, hνcd, hνagree, hHeq⟩
    have hfderiv : fderiv ℝ (fun z ↦ νExt (r⁻¹ • z)) y = r⁻¹ • fderiv ℝ νExt (r⁻¹ • y) := by
      have hfd : HasFDerivAt (fun z ↦ νExt (r⁻¹ • z)) (fderiv ℝ νExt (r⁻¹ • y) ∘L L) y :=
        ((hνcd.contDiffAt (hUopen.mem_nhds hxU)).differentiableAt
          one_ne_zero).hasFDerivAt.comp y L.hasFDerivAt
      rw [hfd.fderiv]; ext v; simp [L]
    refine ⟨r • U, hUopen.smul₀ hr.ne', (mem_smul_set_iff_inv_smul_mem₀ hr.ne' _ _).mpr hxU,
      fun z ↦ νExt (r⁻¹ • z), hνcd.comp L.contDiff.contDiffOn (hmaps U),
      fun z hz ↦ hνagree _ ⟨hmaps U hz.1, (hmem_fr z).mp hz.2⟩, ?_⟩
    dsimp only; rw [hfderiv, hHeq]
    simp only [FunLike.coe_smul, Pi.smul_apply, real_inner_smul_left, ← Finset.mul_sum, mul_sub]

/-- A ball of positive radius does not admit the zero vector field in `HasMeanCurvature`. -/
theorem not_hasMeanCurvature_zero_normal (n : ℕ) (c : Euc[n + 1]) {r : ℝ} (hr : 0 < r)
    (H : Euc[n + 1] → ℝ) : ¬ HasMeanCurvature (ball c r) 0 H :=
  fun h ↦ not_isOutwardUnitNormal_zero n c hr h.1

/-- Any `H` satisfying `HasMeanCurvature (Metric.ball c r) ν H` (`r > 0`) equals `n / r` on `∂B`. -/
theorem hasMeanCurvature_ball_unique (n : ℕ) (c : Euc[n + 1]) {r : ℝ} (hr : 0 < r)
    {ν : Euc[n + 1] → Euc[n + 1]} {H : Euc[n + 1] → ℝ} (hH : HasMeanCurvature (ball c r) ν H) :
    ∀ x ∈ frontier (ball c r), H x = (n : ℝ) / r := hH.eqOn_frontier (hasMeanCurvature_ball n c hr)

/-- Every open Euclidean ball is a `C^2` bounded domain with spherical constant-`H` boundary. -/
theorem exists_const_hasMeanCurvature_of_isOpenBall {n : ℕ} {Ω : Set Euc[n + 1]}
    (hΩ : IsOpenBall Ω) : IsC2BoundedDomain n Ω ∧ IsSphere (frontier Ω) ∧
      ∃ ν H, HasMeanCurvature Ω ν H ∧ ∃ c : ℝ, ∀ x ∈ frontier Ω, H x = c := by
  rcases hΩ with ⟨c, r, hr, rfl⟩
  exact ⟨isC2BoundedDomain_ball n c hr, ⟨c, r, hr, frontier_ball c hr.ne'⟩,
    fun x ↦ r⁻¹ • (x - c), fun _ ↦ (n : ℝ) / r, hasMeanCurvature_ball n c hr,
    (n : ℝ) / r, fun _ _ ↦ rfl⟩

/-- Normalized Euclidean mean curvature `H = (k_1 + ⋯ + k_n) / n`, defined via `n · H`. -/
def HasNormalizedMeanCurvature (n : ℕ) (Ω : Set Euc[n + 1]) (ν : Euc[n + 1] → Euc[n + 1])
    (H : Euc[n + 1] → ℝ) : Prop := HasMeanCurvature Ω ν (fun x ↦ (n : ℝ) * H x)

@[simp] theorem hasNormalizedMeanCurvature_iff (n : ℕ) (Ω : Set Euc[n + 1])
    (ν : Euc[n + 1] → Euc[n + 1]) (H : Euc[n + 1] → ℝ) :
    HasNormalizedMeanCurvature n Ω ν H ↔ HasMeanCurvature Ω ν (fun x ↦ (n : ℝ) * H x) := Iff.rfl

/-- An open ball `Metric.ball c r` (`r > 0`) has constant normalized mean curvature `r⁻¹`. -/
theorem hasNormalizedMeanCurvature_ball (n : ℕ) (c : Euc[n + 1]) {r : ℝ} (hr : 0 < r) :
    HasNormalizedMeanCurvature n (ball c r) (fun x ↦ r⁻¹ • (x - c)) (fun _ ↦ r⁻¹) := by
  rw [hasNormalizedMeanCurvature_iff]; simpa [div_eq_mul_inv] using hasMeanCurvature_ball n c hr

/-- Every unit ball `Metric.ball c 1` has constant normalized mean curvature `1`. -/
theorem hasNormalizedMeanCurvature_unitBall (n : ℕ) (c : Euc[n + 1]) :
    HasNormalizedMeanCurvature n (ball c 1) (fun x ↦ x - c) (fun _ ↦ 1) := by
  simpa using hasNormalizedMeanCurvature_ball n c one_pos

/-- Positive dilation `Ω ↦ r • Ω` scales normalized mean curvature to `y ↦ r⁻¹ * H (r⁻¹ • y)`. -/
theorem hasNormalizedMeanCurvature_smul {n : ℕ} {Ω : Set Euc[n + 1]} {ν : Euc[n + 1] → Euc[n + 1]}
    {H : Euc[n + 1] → ℝ} {r : ℝ} (hr : 0 < r) (hH : HasNormalizedMeanCurvature n Ω ν H) :
    HasNormalizedMeanCurvature n (r • Ω) (fun y ↦ ν (r⁻¹ • y)) (fun y ↦ r⁻¹ * H (r⁻¹ • y)) := by
  rw [hasNormalizedMeanCurvature_iff] at hH ⊢
  convert hasMeanCurvature_smul hr hH using 1; ext y; ring

/-- The zero vector field fails `HasNormalizedMeanCurvature` on any ball of positive radius. -/
theorem not_hasNormalizedMeanCurvature_zero_normal (n : ℕ) (c : Euc[n + 1]) {r : ℝ} (hr : 0 < r)
    (H : Euc[n + 1] → ℝ) : ¬ HasNormalizedMeanCurvature n (ball c r) 0 H := by
  rw [hasNormalizedMeanCurvature_iff]; exact not_hasMeanCurvature_zero_normal n c hr _

end HypersurfaceRigidity
