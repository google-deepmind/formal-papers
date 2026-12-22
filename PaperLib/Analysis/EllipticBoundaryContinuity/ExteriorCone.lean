module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Angular-Exponential Conical Barriers and Non-Convex Corner Separation

This module develops the local exterior cone condition (`TauCeti.PDE.HasExteriorConeAt`), its
geometric relations with exterior spheres, punctured balls, and the non-convex planar L-shaped
disk (`TauCeti.PDE.planarLShapedDisk`), and the Miller–Lieberman universal angular-exponential
conical barrier (`TauCeti.PDE.coneBarrier`) for second-order uniformly elliptic operators in
non-divergence form in dimension `n ≥ 2`.

## Main declarations

* `TauCeti.PDE.HasExteriorConeAt`: local exterior cone condition at `ξ` with unit axis `ν`,
  cosine bound `κ < 1`, and radius `ρ > 0`.
* `TauCeti.PDE.hasExteriorConeAt_of_exterior_sphere`: an exterior ball of radius `R` implies an
  exterior cone with cosine bound `1 / 2` and radius `R`.
* `TauCeti.PDE.not_hasExteriorConeAt_punctured_ball`: punctured balls in `ℝⁿ` fail the exterior
  cone condition at their puncture.
* `TauCeti.PDE.planarLShapedDisk`: the non-convex three-quadrant planar L-shaped disk, satisfying
  the exterior cone condition at every frontier point while failing any local exterior sphere
  condition at the re-entrant origin.
* `TauCeti.PDE.coneBarrier`: Miller–Lieberman angular-exponential conical profile
  `Ψ(x) = ‖x - ξ‖^p (K - exp(γ ⟪x - ξ, ν⟫ / ‖x - ξ‖))`.
* `TauCeti.PDE.exists_angular_profile_hessian_le`: uniform principal-part concavity bound
  `∑ᵢ ∑ⱼ Aᵢⱼ D²ψ_γ(z)(eᵢ, eⱼ) ≤ -c₁ ‖z‖⁻²` for the zero-homogeneous angular profile on cones.
* `TauCeti.PDE.exists_coneBarrier_strong_supersolution`: Miller–Lieberman universal conical
  barrier theorem yielding `(ℒ_{a,b,0} Ψ)(x) ≤ -c₀ ‖x - ξ‖^(p - 2) ≤ -c₀ ρ₁^(p - 2) < 0`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Matrix Metric Set Topology
open scoped ContDiff InnerProductSpace

/-! ### Local exterior cone condition -/

section ExteriorCone

variable {n : ℕ}

/-- Local exterior cone condition for `Ω ⊆ ℝⁿ` at `ξ` with unit axis `ν`, cosine bound `κ < 1`,
and radius `ρ > 0`: every `x ∈ closure Ω ∩ closedBall ξ ρ` satisfies `⟪x - ξ, ν⟫_ℝ ≤ κ ‖x - ξ‖`. -/
def HasExteriorConeAt (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ξ ν : EuclideanSpace ℝ (Fin n)) (κ ρ : ℝ) : Prop :=
  ‖ν‖ = 1 ∧ κ < 1 ∧ 0 < ρ ∧
    ∀ x ∈ closure Ω ∩ Metric.closedBall ξ ρ, ⟪x - ξ, ν⟫_ℝ ≤ κ * ‖x - ξ‖

/-- Unfolding equation for `TauCeti.PDE.HasExteriorConeAt`. -/
theorem hasExteriorConeAt_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ξ ν : EuclideanSpace ℝ (Fin n)) (κ ρ : ℝ) :
    HasExteriorConeAt Ω ξ ν κ ρ = (‖ν‖ = 1 ∧ κ < 1 ∧ 0 < ρ ∧
      ∀ x ∈ closure Ω ∩ Metric.closedBall ξ ρ, ⟪x - ξ, ν⟫_ℝ ≤ κ * ‖x - ξ‖) := by rfl

/-- Characterization of `TauCeti.PDE.HasExteriorConeAt` by unit axis, cosine bound `< 1`, positive
radius, and pointwise conical inner-product inequality. -/
@[simp, grind =]
theorem hasExteriorConeAt_iff {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ξ ν : EuclideanSpace ℝ (Fin n)} {κ ρ : ℝ} :
    HasExteriorConeAt Ω ξ ν κ ρ ↔ ‖ν‖ = 1 ∧ κ < 1 ∧ 0 < ρ ∧
      ∀ x ∈ closure Ω ∩ Metric.closedBall ξ ρ, ⟪x - ξ, ν⟫_ℝ ≤ κ * ‖x - ξ‖ := Iff.rfl

/-- The axis vector in `HasExteriorConeAt` has unit Euclidean norm. -/
theorem HasExteriorConeAt.norm_eq_one {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ξ ν : EuclideanSpace ℝ (Fin n)} {κ ρ : ℝ} (h : HasExteriorConeAt Ω ξ ν κ ρ) : ‖ν‖ = 1 := h.1

/-- The cosine bound in `HasExteriorConeAt` is strictly less than `1`. -/
theorem HasExteriorConeAt.lt_one {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ξ ν : EuclideanSpace ℝ (Fin n)} {κ ρ : ℝ} (h : HasExteriorConeAt Ω ξ ν κ ρ) : κ < 1 := h.2.1

/-- The localization radius in `HasExteriorConeAt` is strictly positive. -/
theorem HasExteriorConeAt.pos {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ξ ν : EuclideanSpace ℝ (Fin n)} {κ ρ : ℝ} (h : HasExteriorConeAt Ω ξ ν κ ρ) : 0 < ρ := h.2.2.1

/-- Pointwise conical angle bound on `closure Ω ∩ closedBall ξ ρ`. -/
theorem HasExteriorConeAt.inner_le {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ξ ν : EuclideanSpace ℝ (Fin n)} {κ ρ : ℝ} (h : HasExteriorConeAt Ω ξ ν κ ρ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Ω ∩ Metric.closedBall ξ ρ) :
    ⟪x - ξ, ν⟫_ℝ ≤ κ * ‖x - ξ‖ := h.2.2.2 x hx

/-- Shrinking the domain preserves `HasExteriorConeAt` with the same parameters. -/
theorem HasExteriorConeAt.mono_set {Ω Ω' : Set (EuclideanSpace ℝ (Fin n))}
    {ξ ν : EuclideanSpace ℝ (Fin n)} {κ ρ : ℝ} (h : HasExteriorConeAt Ω ξ ν κ ρ) (hsub : Ω' ⊆ Ω) :
    HasExteriorConeAt Ω' ξ ν κ ρ :=
  ⟨h.norm_eq_one, h.lt_one, h.pos, fun _ hx ↦ h.inner_le ⟨closure_mono hsub hx.1, hx.2⟩⟩

/-- Decreasing the positive localization radius preserves `HasExteriorConeAt`. -/
theorem HasExteriorConeAt.mono_radius {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ξ ν : EuclideanSpace ℝ (Fin n)} {κ ρ ρ' : ℝ} (h : HasExteriorConeAt Ω ξ ν κ ρ)
    (hρ'_pos : 0 < ρ') (hρ' : ρ' ≤ ρ) : HasExteriorConeAt Ω ξ ν κ ρ' :=
  ⟨h.norm_eq_one, h.lt_one, hρ'_pos, fun _ hx ↦
    h.inner_le ⟨hx.1, Metric.closedBall_subset_closedBall hρ' hx.2⟩⟩

/-- Relaxing the cosine bound while keeping it below `1` preserves `HasExteriorConeAt`. -/
theorem HasExteriorConeAt.mono_kappa {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ξ ν : EuclideanSpace ℝ (Fin n)} {κ κ' ρ : ℝ} (h : HasExteriorConeAt Ω ξ ν κ ρ)
    (hκ : κ ≤ κ') (hκ' : κ' < 1) : HasExteriorConeAt Ω ξ ν κ' ρ :=
  ⟨h.norm_eq_one, hκ', h.pos, fun x hx ↦
    (h.inner_le hx).trans (mul_le_mul_of_nonneg_right hκ (norm_nonneg (x - ξ)))⟩

/-- An exterior sphere of radius `R > 0` centered at `y` touching `ξ` and omitting `ball y R` from
`closure Ω` implies `HasExteriorConeAt` with axis `R⁻¹ • (y - ξ)`, cosine bound `1 / 2`, and
radius `R`. -/
theorem hasExteriorConeAt_of_exterior_sphere {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ξ y : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R) (hξy : ‖ξ - y‖ = R)
    (hext : ∀ x ∈ closure Ω, R ≤ ‖x - y‖) :
    HasExteriorConeAt Ω ξ (R⁻¹ • (y - ξ)) (1 / 2) R := by
  have hyξ : ‖y - ξ‖ = R := by rwa [norm_sub_rev]
  have hν : ‖R⁻¹ • (y - ξ)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hyξ, inv_mul_cancel₀ hR.ne']
  refine ⟨hν, by norm_num, hR, fun x hx ↦ ?_⟩
  have hball : ‖x - ξ‖ ≤ R := by simpa [dist_eq_norm] using hx.2
  have hR_le : R ^ 2 ≤ ‖x - y‖ ^ 2 := pow_le_pow_left₀ hR.le (hext x hx.1) 2
  rw [show x - y = (x - ξ) - (y - ξ) by abel, norm_sub_sq_real, hyξ] at hR_le
  have hinR : 2 * R * ⟪x - ξ, R⁻¹ • (y - ξ)⟫_ℝ = 2 * ⟪x - ξ, y - ξ⟫_ℝ := by
    rw [inner_smul_right]; field_simp [hR.ne']
  have hsq : ‖x - ξ‖ ^ 2 ≤ R * ‖x - ξ‖ :=
    sq ‖x - ξ‖ ▸ mul_le_mul_of_nonneg_right hball (norm_nonneg _)
  nlinarith

/-- In any dimension `n`, the punctured ball `ball x₀ R \ {x₀}` (`R > 0`) satisfies the exterior
cone condition at `x₀` for no choice of `(ν, κ, ρ)`. -/
theorem not_hasExteriorConeAt_punctured_ball {n : ℕ}
    {x₀ ν : EuclideanSpace ℝ (Fin n)} {R κ ρ : ℝ} (hR : 0 < R) :
    ¬ HasExteriorConeAt (Metric.ball x₀ R \ {x₀}) x₀ ν κ ρ := by
  intro h
  have hν_ne : ν ≠ 0 := fun h0 ↦ by
    have h1 : ‖ν‖ = 0 := by rw [h0, norm_zero]
    linarith [h.norm_eq_one]
  set r : ℝ := min (R / 2) ρ
  have hr_pos : 0 < r := lt_min (half_pos hR) h.pos
  let x : EuclideanSpace ℝ (Fin n) := x₀ + r • ν
  have hx_sub : x - x₀ = r • ν := add_sub_cancel_left x₀ (r • ν)
  have hx_norm : ‖x - x₀‖ = r := by
    rw [hx_sub, norm_smul, Real.norm_of_nonneg hr_pos.le, h.norm_eq_one, mul_one]
  have hx_mem_Ω : x ∈ Metric.ball x₀ R \ {x₀} := by
    refine ⟨by rw [Metric.mem_ball, dist_eq_norm, hx_norm]
               exact (min_le_left _ _).trans_lt (half_lt_self hR), fun hxeq ↦ hν_ne ?_⟩
    exact (smul_eq_zero.mp (by rw [← hx_sub, Set.mem_singleton_iff.mp hxeq, sub_self])).resolve_left
      hr_pos.ne'
  have hle := h.inner_le ⟨subset_closure hx_mem_Ω,
    by rw [Metric.mem_closedBall, dist_eq_norm, hx_norm]; exact min_le_right _ _⟩
  rw [hx_norm, hx_sub, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, h.norm_eq_one, one_pow, mul_one] at hle
  nlinarith [h.lt_one]

end ExteriorCone

/-! ### Planar L-shaped disk and separation from exterior spheres -/

section PlanarLShapedDisk

/-- The non-convex planar three-quadrant L-shaped disk
`Ω_L = {x ∈ ball 0 1 ⊂ ℝ² | x 0 < 0 ∨ x 1 < 0}`. -/
def planarLShapedDisk : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ Metric.ball 0 1 | x 0 < 0 ∨ x 1 < 0}

/-- Unfolding equation for `TauCeti.PDE.planarLShapedDisk`. -/
theorem planarLShapedDisk_def :
    planarLShapedDisk = {x ∈ Metric.ball 0 1 | x 0 < 0 ∨ x 1 < 0} := by rfl

/-- Membership characterization for the non-convex planar L-shaped disk
`TauCeti.PDE.planarLShapedDisk`. -/
@[simp, grind =]
theorem mem_planarLShapedDisk_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarLShapedDisk ↔ ‖x‖ < 1 ∧ (x 0 < 0 ∨ x 1 < 0) := by simp [planarLShapedDisk]

/-- `planarLShapedDisk` is an open subset of `ℝ²`. -/
theorem isOpen_planarLShapedDisk : IsOpen planarLShapedDisk := by
  have hc (i : Fin 2) : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x i :=
    PiLp.continuous_apply 2 _ i
  change IsOpen (Metric.ball 0 1 ∩ ({x : EuclideanSpace ℝ (Fin 2) | x 0 < 0} ∪ {x | x 1 < 0}))
  exact isOpen_ball.inter
    ((isOpen_lt (hc 0) continuous_const).union (isOpen_lt (hc 1) continuous_const))

/-- `planarLShapedDisk` is bounded in `ℝ²`. -/
theorem isBounded_planarLShapedDisk : Bornology.IsBounded planarLShapedDisk :=
  Metric.isBounded_ball.subset fun _ hx ↦ hx.1

private lemma closure_planarLShapedDisk_subset :
    closure planarLShapedDisk ⊆ {x ∈ Metric.closedBall 0 1 | x 0 ≤ 0 ∨ x 1 ≤ 0} := by
  have hc (i : Fin 2) : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x i :=
    PiLp.continuous_apply 2 _ i
  exact closure_minimal
    (fun _ hx ↦ ⟨Metric.ball_subset_closedBall hx.1, hx.2.imp le_of_lt le_of_lt⟩)
    (isClosed_closedBall.inter ((isClosed_le (hc 0) continuous_const).union
      (isClosed_le (hc 1) continuous_const)))

private lemma norm_pair_eq (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ = √(a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, sq_abs]

private lemma pair_mem_planarLShapedDisk {a b : ℝ} (hnorm : a ^ 2 + b ^ 2 < 1)
    (hor : a < 0 ∨ b < 0) :
    WithLp.toLp 2 ![a, b] ∈ planarLShapedDisk := by
  rw [mem_planarLShapedDisk_iff, norm_pair_eq]
  exact ⟨(Real.sqrt_lt' zero_lt_one).mpr (by linarith), by simpa using hor⟩

private lemma mem_closure_planarLShapedDisk_of_lt_one {a b : ℝ}
    (hnorm : a ^ 2 + b ^ 2 < 1) (hor : a ≤ 0 ∨ b ≤ 0) :
    WithLp.toLp 2 ![a, b] ∈ closure planarLShapedDisk := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  set δ : ℝ := min (min (ε / 2) (1 / 4)) ((1 - (a ^ 2 + b ^ 2)) / (4 * (|a| + |b| + 1)))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (half_pos hε) (by norm_num)) (div_pos (sub_pos.mpr hnorm) (by positivity))
  have hδ_lt_ε : δ < ε := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hε)
  have hmul : δ * (4 * (|a| + |b| + 1)) ≤ 1 - (a ^ 2 + b ^ 2) :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hδ_le_q : δ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_sq : δ ^ 2 ≤ δ := by nlinarith [hδ_pos, hδ_le_q]
  have hsq_pert (u v : ℝ) (hu : |u| + |v| = |a| + |b|) (husq : u ^ 2 + v ^ 2 = a ^ 2 + b ^ 2) :
      (u - δ) ^ 2 + v ^ 2 < 1 := by
    have h2u : -2 * u * δ ≤ 2 * |u| * δ := by nlinarith [neg_le_abs u, hδ_pos]
    have hexp : (u - δ) ^ 2 + v ^ 2 = u ^ 2 + v ^ 2 - 2 * u * δ + δ ^ 2 := by ring
    have hmul' : 4 * |u| * δ + 4 * |v| * δ + 4 * δ ≤ 1 - (u ^ 2 + v ^ 2) := by
      have hmul_u : δ * (4 * (|u| + |v| + 1)) ≤ 1 - (u ^ 2 + v ^ 2) := by rwa [hu, husq]
      linarith
    linarith [mul_nonneg (abs_nonneg u) hδ_pos.le, mul_nonneg (abs_nonneg v) hδ_pos.le]
  rcases hor with ha | hb
  · refine ⟨WithLp.toLp 2 ![a - δ, b],
      pair_mem_planarLShapedDisk (hsq_pert a b rfl rfl) (Or.inl (by linarith)), ?_⟩
    have hsub : (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) -
        WithLp.toLp 2 ![a - δ, b] = WithLp.toLp 2 ![δ, 0] := by ext i; fin_cases i <;> simp
    rw [dist_eq_norm, hsub, norm_pair_eq]; simpa [Real.sqrt_sq hδ_pos.le] using hδ_lt_ε
  · refine ⟨WithLp.toLp 2 ![a, b - δ], pair_mem_planarLShapedDisk
      (by simpa [add_comm] using hsq_pert b a (add_comm _ _) (add_comm _ _))
      (Or.inr (by linarith)), ?_⟩
    have hsub : (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) -
        WithLp.toLp 2 ![a, b - δ] = WithLp.toLp 2 ![0, δ] := by ext i; fin_cases i <;> simp
    rw [dist_eq_norm, hsub, norm_pair_eq]; simpa [Real.sqrt_sq hδ_pos.le] using hδ_lt_ε

/-- The re-entrant corner `0` belongs to the topological frontier of `planarLShapedDisk`. -/
theorem zero_mem_frontier_planarLShapedDisk :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ frontier planarLShapedDisk := by
  rw [isOpen_planarLShapedDisk.frontier_eq]
  refine ⟨?_, by simp [mem_planarLShapedDisk_iff]⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![0, 0] := by
    ext i; fin_cases i <;> simp
  exact h0 ▸
    mem_closure_planarLShapedDisk_of_lt_one (by norm_num) (Or.inl le_rfl)

/-- At the re-entrant corner `0`, `planarLShapedDisk` satisfies the exterior cone condition with
unit axis `(1 / √2, 1 / √2)`, cosine bound `1 / √2`, and radius `1`. -/
theorem hasExteriorConeAt_planarLShapedDisk_zero :
    HasExteriorConeAt planarLShapedDisk 0 (WithLp.toLp 2 ![1 / √2, 1 / √2]) (1 / √2) 1 := by
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr two_pos
  have hν : ‖(WithLp.toLp 2 ![1 / √2, 1 / √2] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [norm_pair_eq, show (1 / √2) ^ 2 + (1 / √2) ^ 2 = 1 by
      rw [div_pow, one_pow, Real.sq_sqrt two_pos.le]; norm_num, Real.sqrt_one]
  refine ⟨hν, (div_lt_one h2).mpr ((Real.lt_sqrt zero_le_one).mpr (by norm_num)),
    zero_lt_one, fun x hx ↦ ?_⟩
  have hcl := closure_planarLShapedDisk_subset hx.1
  rw [sub_zero, PiLp.inner_apply]
  simp only [Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have hx0_le : x 0 ≤ ‖x‖ := (le_abs_self _).trans (by simpa using PiLp.norm_apply_le x 0)
  have hx1_le : x 1 ≤ ‖x‖ := (le_abs_self _).trans (by simpa using PiLp.norm_apply_le x 1)
  have hsum_le : x 0 + x 1 ≤ ‖x‖ := by rcases hcl.2 with h0 | h1 <;> linarith
  exact (by ring_nf : 1 / √2 * x 0 + 1 / √2 * x 1 = (x 0 + x 1) / √2).trans_le
    ((div_le_div_of_nonneg_right hsum_le h2.le).trans_eq (by ring))

private lemma hasExteriorConeAt_planarLShapedDisk_axis (i j : Fin 2) (hij : i ≠ j)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξi : ξ i = 0) (hξj : 0 < ξ j) :
    HasExteriorConeAt planarLShapedDisk ξ (EuclideanSpace.single i 1) 0 (ξ j / 2) := by
  refine ⟨by simp, zero_lt_one, half_pos hξj, fun x hx ↦ ?_⟩
  have hdist : |x j - ξ j| ≤ ξ j / 2 :=
    (by simp [Real.norm_eq_abs] : |x j - ξ j| = ‖(x - ξ) j‖).trans_le
      ((PiLp.norm_apply_le (x - ξ) j).trans (by simpa [dist_eq_norm] using hx.2))
  have hxj_pos : 0 < x j := by linarith [(abs_le.mp hdist).1]
  have hxi_nonpos : x i ≤ 0 := by
    have hor := (closure_planarLShapedDisk_subset hx.1).2
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change 0 < x 1 at hxj_pos; change x 0 ≤ 0; rcases hor with h0 | h1 <;> linarith
    · change 0 < x 0 at hxj_pos; change x 1 ≤ 0; rcases hor with h0 | h1 <;> linarith
    · exact absurd rfl hij
  simpa [EuclideanSpace.inner_single_right, hξi] using hxi_nonpos

/-- Every frontier point of `planarLShapedDisk` satisfies the local exterior cone condition. -/
theorem forall_mem_frontier_exists_hasExteriorConeAt_planarLShapedDisk :
    ∀ ξ ∈ frontier planarLShapedDisk,
      ∃ ν κ ρ, HasExteriorConeAt planarLShapedDisk ξ ν κ ρ := by
  intro ξ hξ
  rw [isOpen_planarLShapedDisk.frontier_eq] at hξ
  obtain ⟨hξ_cl, hξ_not⟩ := hξ
  have hcl := closure_planarLShapedDisk_subset hξ_cl
  rcases eq_or_lt_of_le (by simpa using hcl.1 : ‖ξ‖ ≤ 1) with hnorm1 | hnorm_lt
  · refine ⟨(1 : ℝ)⁻¹ • ((2 : ℝ) • ξ - ξ), 1 / 2, 1,
      hasExteriorConeAt_of_exterior_sphere zero_lt_one
        (by rw [show ξ - (2 : ℝ) • ξ = -ξ by module, norm_neg, hnorm1]) fun x hx ↦ ?_⟩
    have hx_le : ‖x‖ ≤ 1 := by simpa using (closure_planarLShapedDisk_subset hx).1
    have htri : ‖(2 : ℝ) • ξ‖ - ‖x‖ ≤ ‖x - (2 : ℝ) • ξ‖ :=
      norm_sub_rev x ((2 : ℝ) • ξ) ▸ norm_sub_norm_le ((2 : ℝ) • ξ) x
    have h2ξ : ‖(2 : ℝ) • ξ‖ = 2 := by
      rw [norm_smul, Real.norm_of_nonneg zero_le_two, hnorm1, mul_one]
    linarith
  · rw [mem_planarLShapedDisk_iff, not_and_or, not_or] at hξ_not
    rcases hξ_not with hbad | ⟨hξ0_raw, hξ1_raw⟩
    · exact False.elim (hbad hnorm_lt)
    rcases eq_or_lt_of_le (not_lt.mp hξ0_raw) with hξ0 | hξ0_pos
    · rcases eq_or_lt_of_le (not_lt.mp hξ1_raw) with hξ1 | hξ1_pos
      · have hξ_eq : ξ = 0 := by ext i; fin_cases i <;> [exact hξ0.symm; exact hξ1.symm]
        exact hξ_eq ▸ ⟨_, _, _, hasExteriorConeAt_planarLShapedDisk_zero⟩
      · exact ⟨_, _, _, hasExteriorConeAt_planarLShapedDisk_axis 0 1 (by decide) hξ0.symm hξ1_pos⟩
    · have hξ1 : ξ 1 = 0 := by have := not_lt.mp hξ1_raw; rcases hcl.2 with h0 | h1 <;> linarith
      exact ⟨_, _, _, hasExteriorConeAt_planarLShapedDisk_axis 1 0 (by decide) hξ1 hξ0_pos⟩

/-- At the re-entrant corner `0`, `planarLShapedDisk` admits **no** local exterior sphere: for
every `δ > 0` and every `y ≠ 0` in `ℝ²`, some nonzero point `x ∈ closure planarLShapedDisk ∩
ball 0 δ` lies strictly closer to `y` than `0` does (`‖x - y‖ < ‖y‖`). -/
theorem not_exists_local_exterior_sphere_planarLShapedDisk_zero :
    ∀ δ > 0, ∀ y : EuclideanSpace ℝ (Fin 2), y ≠ 0 →
      ∃ x ∈ (closure planarLShapedDisk ∩ Metric.ball 0 δ) \ {0}, ‖x - y‖ < ‖y‖ := by
  intro δ hδ y hy
  have hy_coord : y 0 ≠ 0 ∨ y 1 ≠ 0 := by
    by_contra h; push Not at h; apply hy; ext i; fin_cases i <;> [exact h.1; exact h.2]
  have ray_step (e : EuclideanSpace ℝ (Fin 2)) (he : ‖e‖ = 1)
      (hray : ∀ s : ℝ, 0 < s → s < 1 / 2 → s • e ∈ closure planarLShapedDisk) (hey : 0 < ⟪e, y⟫_ℝ) :
      ∃ x ∈ (closure planarLShapedDisk ∩ Metric.ball 0 δ) \ {0}, ‖x - y‖ < ‖y‖ := by
    set s : ℝ := min (min (δ / 2) (1 / 4)) ⟪e, y⟫_ℝ
    have hs_pos : 0 < s := lt_min (lt_min (half_pos hδ) (by norm_num)) hey
    have hs_le_m : s ≤ min (δ / 2) (1 / 4) := min_le_left _ _
    refine ⟨s • e, ⟨⟨hray s hs_pos ((hs_le_m.trans (min_le_right _ _)).trans_lt (by norm_num)), ?_⟩,
      fun h0 ↦ ?_⟩, lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs_pos.le, he, mul_one]
      exact (hs_le_m.trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
    · have hn : ‖s • e‖ = 0 := by rw [Set.mem_singleton_iff.mp h0, norm_zero]
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le, he, mul_one] at hn; linarith
    · rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hs_pos.le, he, mul_one,
        inner_smul_left, RCLike.conj_to_real]
      nlinarith [min_le_right (min (δ / 2) (1 / 4)) ⟪e, y⟫_ℝ]
  rcases hy_coord with hy0 | hy1
  · rcases lt_or_gt_of_ne hy0 with hy0_neg | hy0_pos
    · refine ray_step (-EuclideanSpace.single 0 1) (by simp)
        (fun s hs0 hs1 ↦ ?_) (by simp [inner_neg_left, EuclideanSpace.inner_single_left, hy0_neg])
      exact (show s • (-EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) =
        WithLp.toLp 2 ![-s, 0] by ext i; fin_cases i <;> simp) ▸
        mem_closure_planarLShapedDisk_of_lt_one (by nlinarith) (Or.inl (by linarith))
    · refine ray_step (EuclideanSpace.single 0 1) (by simp)
        (fun s hs0 hs1 ↦ ?_) (by simp [EuclideanSpace.inner_single_left, hy0_pos])
      exact (show s • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) =
        WithLp.toLp 2 ![s, 0] by ext i; fin_cases i <;> simp) ▸
        mem_closure_planarLShapedDisk_of_lt_one (by nlinarith) (Or.inr le_rfl)
  · rcases lt_or_gt_of_ne hy1 with hy1_neg | hy1_pos
    · refine ray_step (-EuclideanSpace.single 1 1) (by simp)
        (fun s hs0 hs1 ↦ ?_) (by simp [inner_neg_left, EuclideanSpace.inner_single_left, hy1_neg])
      exact (show s • (-EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) =
        WithLp.toLp 2 ![0, -s] by ext i; fin_cases i <;> simp) ▸
        mem_closure_planarLShapedDisk_of_lt_one (by nlinarith) (Or.inr (by linarith))
    · refine ray_step (EuclideanSpace.single 1 1) (by simp)
        (fun s hs0 hs1 ↦ ?_) (by simp [EuclideanSpace.inner_single_left, hy1_pos])
      exact (show s • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) =
        WithLp.toLp 2 ![0, s] by ext i; fin_cases i <;> simp) ▸
        mem_closure_planarLShapedDisk_of_lt_one (by nlinarith) (Or.inl le_rfl)

end PlanarLShapedDisk

/-! ### Miller–Lieberman angular-exponential conical profile and Hessian concavity -/

section ConeBarrier

/-- Miller–Lieberman angular-exponential conical barrier profile
`Ψ_{ν,γ,K,p,ξ}(x) = ‖x - ξ‖^p (K - exp(γ ⟪x - ξ, ν⟫_ℝ / ‖x - ξ‖))`. -/
def coneBarrier {n : ℕ} (ν : EuclideanSpace ℝ (Fin n)) (γ K p : ℝ)
    (ξ x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x - ξ‖ ^ p * (K - Real.exp (γ * (⟪x - ξ, ν⟫_ℝ / ‖x - ξ‖)))

/-- Function-level unfolding equation for `TauCeti.PDE.coneBarrier`. -/
theorem coneBarrier_def {n : ℕ} (ν : EuclideanSpace ℝ (Fin n)) (γ K p : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    coneBarrier ν γ K p ξ = fun x ↦
      ‖x - ξ‖ ^ p * (K - Real.exp (γ * (⟪x - ξ, ν⟫_ℝ / ‖x - ξ‖))) := by ext x; rw [coneBarrier]

/-- Pointwise evaluation of the Miller--Lieberman conical barrier `TauCeti.PDE.coneBarrier`. -/
@[simp, grind =]
theorem coneBarrier_apply {n : ℕ} (ν : EuclideanSpace ℝ (Fin n)) (γ K p : ℝ)
    (ξ x : EuclideanSpace ℝ (Fin n)) :
    coneBarrier ν γ K p ξ x =
      ‖x - ξ‖ ^ p * (K - Real.exp (γ * (⟪x - ξ, ν⟫_ℝ / ‖x - ξ‖))) := by rw [coneBarrier]

/-- When `p > 0`, `coneBarrier` vanishes at its vertex `ξ`. -/
theorem coneBarrier_self {n : ℕ} (ν : EuclideanSpace ℝ (Fin n)) (γ K : ℝ) {p : ℝ} (hp : 0 < p)
    (ξ : EuclideanSpace ℝ (Fin n)) : coneBarrier ν γ K p ξ ξ = 0 := by
  rw [coneBarrier_apply, sub_self, norm_zero, Real.zero_rpow hp.ne', zero_mul]

private def angularRatio {n : ℕ} (ν z : EuclideanSpace ℝ (Fin n)) : ℝ := ⟪z, ν⟫_ℝ / ‖z‖

private lemma abs_angularRatio_le_one {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1)
    (z : EuclideanSpace ℝ (Fin n)) : |angularRatio ν z| ≤ 1 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [angularRatio]
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [angularRatio, abs_div, abs_of_pos hpos, div_le_one hpos]
    simpa [hν] using abs_real_inner_le_norm z ν

/-- Lower global comparison `‖x - ξ‖^p ≤ coneBarrier ν γ K p ξ x` when `‖ν‖ = 1`, `γ > 0`,
`exp γ + 1 ≤ K`, and `p > 0`. -/
theorem norm_rpow_le_coneBarrier {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)} {γ K p : ℝ}
    (hν : ‖ν‖ = 1) (hγ : 0 < γ) (hK : Real.exp γ + 1 ≤ K) (hp : 0 < p)
    (ξ x : EuclideanSpace ℝ (Fin n)) : ‖x - ξ‖ ^ p ≤ coneBarrier ν γ K p ξ x := by
  rcases eq_or_ne x ξ with rfl | hx
  · rw [coneBarrier_self ν γ K hp x, sub_self, norm_zero, Real.zero_rpow hp.ne']
  · rw [coneBarrier_apply]
    have hexp : Real.exp (γ * (⟪x - ξ, ν⟫_ℝ / ‖x - ξ‖)) ≤ Real.exp γ :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_right hγ.le
        ((le_abs_self _).trans (abs_angularRatio_le_one hν (x - ξ))))
    exact le_mul_of_one_le_right (Real.rpow_nonneg (norm_nonneg _) p) (by linarith)

/-- Upper global comparison `coneBarrier ν γ K p ξ x ≤ K * ‖x - ξ‖^p` for all `x`. -/
theorem coneBarrier_le_mul_norm_rpow {n : ℕ} (ν : EuclideanSpace ℝ (Fin n)) (γ K p : ℝ)
    (ξ x : EuclideanSpace ℝ (Fin n)) : coneBarrier ν γ K p ξ x ≤ K * ‖x - ξ‖ ^ p := by
  rw [coneBarrier_apply, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (by linarith [Real.exp_pos (γ * (⟪x - ξ, ν⟫_ℝ / ‖x - ξ‖))])
    (Real.rpow_nonneg (norm_nonneg _) p)

/-- Strict positivity of `coneBarrier` away from the vertex `ξ`. -/
theorem coneBarrier_pos_of_ne {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)} {γ K p : ℝ}
    (hν : ‖ν‖ = 1) (hγ : 0 < γ) (hK : Real.exp γ + 1 ≤ K) (hp : 0 < p)
    {ξ x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ ξ) : 0 < coneBarrier ν γ K p ξ x :=
  (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx)) p).trans_le
    (norm_rpow_le_coneBarrier hν hγ hK hp ξ x)

private lemma contDiffAt_angularRatio {n : ℕ} (ν : EuclideanSpace ℝ (Fin n)) {k : WithTop ℕ∞}
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) : ContDiffAt ℝ k (angularRatio ν) z := by
  have hl : ContDiff ℝ k (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪y, ν⟫_ℝ) :=
    (funext fun y ↦ (real_inner_comm ν y).trans (innerSL_apply_apply ℝ ν y).symm) ▸
      (innerSL ℝ ν).contDiff
  exact hl.contDiffAt.div (contDiffAt_norm ℝ hz) (norm_ne_zero_iff.mpr hz)

/-- Away from its vertex `ξ`, `coneBarrier ν γ K p ξ` is smooth (`C^k` for any `k`, in particular
`C²`). -/
theorem contDiffAt_coneBarrier {n : ℕ} (ν : EuclideanSpace ℝ (Fin n)) (γ K p : ℝ)
    {k : WithTop ℕ∞} {ξ x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ ξ) :
    ContDiffAt ℝ k (coneBarrier ν γ K p ξ) x := by
  have hz : x - ξ ≠ 0 := sub_ne_zero.mpr hx
  have hsub : ContDiffAt ℝ k (fun y : EuclideanSpace ℝ (Fin n) ↦ y - ξ) x :=
    contDiffAt_id.sub contDiffAt_const
  have hrpow : ContDiffAt ℝ k (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - ξ‖ ^ p) x := by
    have h1 : ContDiffAt ℝ k (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ p) (x - ξ) :=
      (contDiffAt_norm ℝ hz).rpow_const_of_ne (norm_ne_zero_iff.mpr hz)
    exact h1.comp x hsub
  have h2 : ContDiffAt ℝ k (fun y ↦ angularRatio ν (y - ξ)) x :=
    ContDiffAt.comp (g := angularRatio ν) (f := fun y ↦ y - ξ) x (contDiffAt_angularRatio ν hz) hsub
  exact hrpow.mul
    (contDiffAt_const.sub (Real.contDiff_exp.contDiffAt.comp x (contDiffAt_const.mul h2)))

/-- `coneBarrier ν γ K p ξ` is `C^k` (for any `k : WithTop ℕ∞`, in particular `C^∞` and `C²`) on
`{ξ}ᶜ`. -/
theorem contDiffOn_coneBarrier_compl_singleton {n : ℕ} (ν : EuclideanSpace ℝ (Fin n))
    (γ K p : ℝ) {k : WithTop ℕ∞} (ξ : EuclideanSpace ℝ (Fin n)) :
    ContDiffOn ℝ k (coneBarrier ν γ K p ξ) ({ξ}ᶜ) := fun _ hx ↦
  (contDiffAt_coneBarrier ν γ K p hx).contDiffWithinAt

/-- Global continuity of `coneBarrier ν γ K p ξ` on `ℝⁿ` when `‖ν‖ = 1` and `p > 0`. -/
theorem continuous_coneBarrier {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1)
    (γ K : ℝ) {p : ℝ} (hp : 0 < p) (ξ : EuclideanSpace ℝ (Fin n)) :
    Continuous (coneBarrier ν γ K p ξ) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x ξ with rfl | hx
  · rw [ContinuousAt, coneBarrier_self ν γ K hp x]
    set M : ℝ := |K| + Real.exp |γ|
    have hbound (y : EuclideanSpace ℝ (Fin n)) : |coneBarrier ν γ K p x y| ≤ M * ‖y - x‖ ^ p := by
      rw [coneBarrier_apply, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) p)
      have h1 := (abs_sub K (Real.exp (γ * (⟪y - x, ν⟫_ℝ / ‖y - x‖)))).trans_eq
        (by rw [abs_of_pos (Real.exp_pos _)])
      have h2 : γ * (⟪y - x, ν⟫_ℝ / ‖y - x‖) ≤ |γ| :=
        (le_abs_self _).trans ((abs_mul _ _).trans_le ((mul_le_mul_of_nonneg_left
          (abs_angularRatio_le_one hν (y - x)) (abs_nonneg γ)).trans_eq (mul_one _)))
      exact h1.trans (add_le_add_right (Real.exp_le_exp.mpr h2) |K|)
    have hnorm_c : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - x‖ :=
      (continuous_id.sub continuous_const).norm
    have hc : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ M * ‖y - x‖ ^ p) x :=
      (continuous_const.mul (hnorm_c.rpow_const fun _ ↦ Or.inr hp.le)).continuousAt
    have hval : M * ‖x - x‖ ^ p = 0 := by rw [sub_self, norm_zero, Real.zero_rpow hp.ne', mul_zero]
    exact squeeze_zero_norm (fun y ↦ by simpa [Real.norm_eq_abs] using hbound y) (hval ▸ hc.tendsto)
  · exact (contDiffAt_coneBarrier (k := 2) ν γ K p hx).continuousAt

/-! ### Angular-profile Hessian bound -/

private lemma exists_orthonormalBasis_trace_sub {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (i₀ : Fin n) :
    ∃ b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      b i₀ = u ∧ A.trace - A.toQuadraticForm' u =
        ∑ k ∈ Finset.univ.erase i₀, A.toQuadraticForm' (b k) := by
  have hortho : Orthonormal ℝ (({i₀} : Set (Fin n)).domRestrict (fun _ : Fin n ↦ u)) := by
    rw [orthonormal_iff_ite]; intro x y
    have hxy : x = y := Subtype.ext (x.property.trans y.property.symm)
    subst hxy; simp [Set.domRestrict, hu]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) (ι := Fin n) (by simp) hortho
  have hparseval (i j : Fin n) : ∑ k : Fin n, (b k).ofLp i * (b k).ofLp j =
      if j = i then 1 else 0 := by
    simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, mul_comm] using
      b.sum_inner_mul_inner (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hsum : ∑ k : Fin n, A.toQuadraticForm' (b k) = A.trace := by
    simp only [Matrix.toQuadraticForm'_apply, dotProduct, mulVec]
    calc
      ∑ k : Fin n, ∑ i : Fin n, (b k).ofLp i * ∑ j : Fin n, A i j * (b k).ofLp j
          = ∑ i : Fin n, ∑ j : Fin n, A i j * ∑ k : Fin n, (b k).ofLp i * (b k).ofLp j := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      _ = A.trace := by simp [hparseval, Matrix.trace]
  refine ⟨b, hb i₀ rfl, ?_⟩
  rw [← hsum, ← hb i₀ rfl]
  exact (Finset.sum_erase_eq_sub (f := fun k ↦ A.toQuadraticForm' (b k)) (Finset.mem_univ i₀)).symm

private lemma trace_sub_toQuadraticForm'_ge {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ η : EuclideanSpace ℝ (Fin n), lam * ‖η‖ ^ 2 ≤ A.toQuadraticForm' η)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) : lam ≤ A.trace - A.toQuadraticForm' u := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  obtain ⟨b, _, hsub⟩ := exists_orthonormalBasis_trace_sub A hu i₀
  rw [hsub]
  have h2 : lam ≤ A.toQuadraticForm' (b i₁) := by
    simpa [b.orthonormal.norm_eq_one i₁] using hA (b i₁)
  exact h2.trans
    (Finset.single_le_sum (fun k _ ↦ (mul_nonneg hlam.le (sq_nonneg _)).trans (hA (b k)))
      (Finset.mem_erase.mpr ⟨by simp [i₀, i₁, Fin.ext_iff], Finset.mem_univ i₁⟩))

private lemma abs_trace_sub_toQuadraticForm'_le {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {Lam : ℝ} (hLam : 0 ≤ Lam)
    (hupper : ∀ ζ η : EuclideanSpace ℝ (Fin n), |ζ ⬝ᵥ (A *ᵥ η)| ≤ Lam * ‖ζ‖ * ‖η‖)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) : |A.trace - A.toQuadraticForm' u| ≤ n * Lam := by
  have hn1 : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0
    have hu0 : u = 0 := Subsingleton.elim u 0
    simp [hu0] at hu
  obtain ⟨b, _, hsub⟩ := exists_orthonormalBasis_trace_sub A hu ⟨0, hn1⟩
  rw [hsub]
  have hterm (k : Fin n) : |A.toQuadraticForm' (b k)| ≤ Lam := by
    rw [Matrix.toQuadraticForm'_apply]; simpa [b.orthonormal.norm_eq_one k] using hupper (b k) (b k)
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ hterm k).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ hLam).trans_eq
      (by simp)))

private lemma norm_sq_angularPerp {n : ℕ} {ν z : EuclideanSpace ℝ (Fin n)}
    (hν : ‖ν‖ = 1) (hz : z ≠ 0) :
    ‖ν - angularRatio ν z • (‖z‖⁻¹ • z)‖ ^ 2 = 1 - angularRatio ν z ^ 2 := by
  have hu : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hin : ⟪ν, ‖z‖⁻¹ • z⟫_ℝ = angularRatio ν z := by
    rw [inner_smul_right, real_inner_comm z ν]; simp [angularRatio, div_eq_inv_mul]
  rw [norm_sub_sq_real, hν, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs, inner_smul_right, hin]
  ring

private lemma hasFDerivAt_angularRatio {n : ℕ} (ν : EuclideanSpace ℝ (Fin n))
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    HasFDerivAt (angularRatio ν) (‖z‖⁻¹ • innerSL ℝ (ν - angularRatio ν z • (‖z‖⁻¹ • z))) z := by
  have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hl : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪y, ν⟫_ℝ) (innerSL ℝ ν) z := by
    simpa [real_inner_comm] using (innerSL ℝ ν).hasFDerivAt (x := z)
  have hn : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖⁻¹)
      ((-1 * ‖z‖ ^ (-1 - 2 : ℝ)) • innerSL ℝ z) z := by
    simpa [Real.rpow_neg_one] using TauCeti.hasFDerivAt_norm_rpow_of_ne (-1) hz
  have hmul := hl.mul hn
  rw [show ((fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪y, ν⟫_ℝ) * fun y ↦ ‖y‖⁻¹) = angularRatio ν by
    ext y; simp [angularRatio, div_eq_mul_inv]] at hmul
  refine hmul.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, angularRatio,
    inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  have hp3 : ‖z‖ ^ (-1 - 2 : ℝ) = (‖z‖ ^ 3)⁻¹ := by
    rw [show (-1 - 2 : ℝ) = -(3 : ℝ) by norm_num, Real.rpow_neg hr_pos.le]; norm_cast
  rw [hp3]; field_simp [hr_pos.ne']; ring

private lemma fderiv_fderiv_angularRatio_apply {n : ℕ} (ν : EuclideanSpace ℝ (Fin n))
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) (v w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (angularRatio ν)) z v w =
      (‖z‖ ^ 2)⁻¹ * (-angularRatio ν z * (⟪v, w⟫_ℝ - ⟪‖z‖⁻¹ • z, v⟫_ℝ * ⟪‖z‖⁻¹ • z, w⟫_ℝ) -
        ⟪‖z‖⁻¹ • z, v⟫_ℝ * ⟪ν - angularRatio ν z • (‖z‖⁻¹ • z), w⟫_ℝ -
        ⟪ν - angularRatio ν z • (‖z‖⁻¹ • z), v⟫_ℝ * ⟪‖z‖⁻¹ • z, w⟫_ℝ) := by
  have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hl_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪y, ν⟫_ℝ) z :=
    (funext fun y ↦ (real_inner_comm ν y).trans (innerSL_apply_apply ℝ ν y).symm) ▸
      (innerSL ℝ ν).contDiff.contDiffAt
  have hn_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (-1 : ℝ)) z :=
    (contDiffAt_norm ℝ hz).rpow_const_of_ne hr_pos.ne'
  have hl_fd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪y, ν⟫_ℝ) = fun _ ↦ innerSL ℝ ν :=
    funext fun y ↦ by simpa [real_inner_comm] using ((innerSL ℝ ν).hasFDerivAt (x := y)).fderiv
  have hl_fd2 : fderiv ℝ (fderiv ℝ fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪y, ν⟫_ℝ) z = 0 :=
    hl_fd ▸ fderiv_const_apply (innerSL ℝ ν)
  have hn_fd2 : fderiv ℝ (fderiv ℝ fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (-1 : ℝ)) z v w =
      3 * (‖z‖ ^ 5)⁻¹ * ⟪z, v⟫_ℝ * ⟪z, w⟫_ℝ - (‖z‖ ^ 3)⁻¹ * ⟪v, w⟫_ℝ := by
    have h := TauCeti.iteratedFDeriv_two_norm_rpow_apply (-1) hz v w
    rw [iteratedFDeriv_two_apply] at h; norm_num at h; linarith
  have hp3 : ‖z‖ ^ (-1 - 2 : ℝ) = (‖z‖ ^ 3)⁻¹ := by
    rw [show (-1 - 2 : ℝ) = -(3 : ℝ) by norm_num, Real.rpow_neg hr_pos.le]; norm_cast
  have hLHS := TauCeti.fderiv_fderiv_mul_apply hl_cd hn_cd v w
  rw [← show angularRatio ν =
      (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪y, ν⟫_ℝ) * fun y ↦ ‖y‖ ^ (-1 : ℝ) by
    ext y; simp [angularRatio, Real.rpow_neg_one, div_eq_mul_inv]] at hLHS
  rw [hLHS, hl_fd2, hn_fd2, hl_fd, TauCeti.fderiv_norm_rpow_of_ne (-1) hz]
  simp only [zero_apply, mul_zero, add_zero, smul_apply, innerSL_apply_apply, smul_eq_mul,
    angularRatio, Real.rpow_neg_one, hp3, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  field_simp [hr_pos.ne']; ring

private lemma sum_mul_coord_prod_eq_matrixBilinearForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ∑ i, ∑ j, A i j * (x i * y j) = matrixBilinearForm A x y := by
  rw [matrixBilinearForm_apply]; simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_mul_inner_single_eq_trace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i, ∑ j, A i j *
      ⟪(EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single j 1⟫_ℝ =
      A.trace := by
  have hdelta (i j : Fin n) :
      ⟪(EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single j 1⟫_ℝ =
        if i = j then 1 else 0 := by
    rw [← EuclideanSpace.basisFun_apply, ← EuclideanSpace.basisFun_apply]
    exact (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal) i j
  simp [hdelta, Matrix.trace]

private lemma sum_mul_fderiv_fderiv_angularRatio {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ν : EuclideanSpace ℝ (Fin n)) {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ (angularRatio ν)) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      (‖z‖ ^ 2)⁻¹ * (-angularRatio ν z * (A.trace - A.toQuadraticForm' (‖z‖⁻¹ • z).ofLp) -
        matrixBilinearForm A (‖z‖⁻¹ • z) (ν - angularRatio ν z • (‖z‖⁻¹ • z)) -
        matrixBilinearForm A (ν - angularRatio ν z • (‖z‖⁻¹ • z)) (‖z‖⁻¹ • z)) := by
  let u : EuclideanSpace ℝ (Fin n) := ‖z‖⁻¹ • z
  let q : EuclideanSpace ℝ (Fin n) := ν - angularRatio ν z • u
  have hentry (i j : Fin n) : A i j * fderiv ℝ (fderiv ℝ (angularRatio ν)) z
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      (‖z‖ ^ 2)⁻¹ * (-angularRatio ν z * (A i j *
        ⟪(EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single j 1⟫_ℝ -
        A i j * (u i * u j)) - A i j * (u i * q j) - A i j * (q i * u j)) := by
    rw [fderiv_fderiv_angularRatio_apply ν hz]
    change A i j * ((‖z‖ ^ 2)⁻¹ * (-angularRatio ν z *
        (⟪(EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single j 1⟫_ℝ -
          ⟪u, EuclideanSpace.single i 1⟫_ℝ * ⟪u, EuclideanSpace.single j 1⟫_ℝ) -
        ⟪u, EuclideanSpace.single i 1⟫_ℝ * ⟪q, EuclideanSpace.single j 1⟫_ℝ -
        ⟪q, EuclideanSpace.single i 1⟫_ℝ * ⟪u, EuclideanSpace.single j 1⟫_ℝ)) = _
    simp only [EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real]; ring
  calc
    ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ (angularRatio ν)) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      = (‖z‖ ^ 2)⁻¹ * (-angularRatio ν z *
          ((∑ i, ∑ j, A i j * ⟪(EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin n)),
            EuclideanSpace.single j 1⟫_ℝ) - ∑ i, ∑ j, A i j * (u i * u j)) -
          (∑ i, ∑ j, A i j * (u i * q j)) - ∑ i, ∑ j, A i j * (q i * u j)) := by
        rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hentry i j]
        simp only [← Finset.mul_sum, Finset.sum_sub_distrib]
    _ = (‖z‖ ^ 2)⁻¹ * (-angularRatio ν z * (A.trace - A.toQuadraticForm' u.ofLp) -
          matrixBilinearForm A u q - matrixBilinearForm A q u) := by
        rw [sum_mul_inner_single_eq_trace, sum_mul_coord_prod_eq_matrixBilinearForm A u u,
          matrixBilinearForm_self, sum_mul_coord_prod_eq_matrixBilinearForm A u q,
          sum_mul_coord_prod_eq_matrixBilinearForm A q u]

private lemma sum_mul_fderiv_fderiv_neg_exp_angularRatio {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ν : EuclideanSpace ℝ (Fin n)) (γ : ℝ) {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦
        -Real.exp (γ * (⟪y, ν⟫_ℝ / ‖y‖)))) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      -γ * Real.exp (γ * angularRatio ν z) *
        (γ * (‖z‖ ^ 2)⁻¹ * A.toQuadraticForm' (ν - angularRatio ν z • (‖z‖⁻¹ • z)).ofLp +
          ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ (angularRatio ν)) z
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
  set φ : ℝ → ℝ := fun s ↦ -Real.exp (γ * s)
  have hφ_cd : ContDiff ℝ 2 φ := (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).neg
  have hd_exp (s : ℝ) : deriv (fun r : ℝ ↦ Real.exp (γ * r)) s = γ * Real.exp (γ * s) := by
    have hd := (((hasDerivAt_id s).const_mul γ).exp).deriv
    simp only [id_eq, mul_one] at hd; linarith
  have hd1 (s : ℝ) : deriv φ s = -γ * Real.exp (γ * s) := by
    rw [show φ = -fun r : ℝ ↦ Real.exp (γ * r) from rfl, deriv.neg, hd_exp]; ring
  have hd2 (s : ℝ) : iteratedDeriv 2 φ s = -(γ ^ 2) * Real.exp (γ * s) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd1, deriv_const_mul_field, hd_exp]; ring
  let q : EuclideanSpace ℝ (Fin n) := ν - angularRatio ν z • (‖z‖⁻¹ • z)
  have hentry (i j : Fin n) :
      fderiv ℝ (fderiv ℝ (φ ∘ angularRatio ν)) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      -γ * Real.exp (γ * angularRatio ν z) *
        (γ * (‖z‖ ^ 2)⁻¹ * (q i * q j) + fderiv ℝ (fderiv ℝ (angularRatio ν)) z
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
    rw [TauCeti.fderiv_fderiv_scalar_comp_apply hφ_cd.contDiffAt (contDiffAt_angularRatio ν hz),
      hd1, hd2, (hasFDerivAt_angularRatio ν hz).fderiv]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    have hq (k : Fin n) : ⟪q, EuclideanSpace.single k 1⟫_ℝ = q k := by
      simp [EuclideanSpace.inner_single_right]
    rw [hq i, hq j]; ring
  change ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ (φ ∘ angularRatio ν)) z
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = _
  calc
    ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ (φ ∘ angularRatio ν)) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      = ∑ i, ∑ j, (-γ * Real.exp (γ * angularRatio ν z)) *
          (γ * (‖z‖ ^ 2)⁻¹ * (A i j * (q i * q j)) +
            A i j * fderiv ℝ (fderiv ℝ (angularRatio ν)) z
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hentry i j]; ring
    _ = -γ * Real.exp (γ * angularRatio ν z) *
          (γ * (‖z‖ ^ 2)⁻¹ * (∑ i, ∑ j, A i j * (q i * q j)) +
            ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ (angularRatio ν)) z
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = -γ * Real.exp (γ * angularRatio ν z) *
          (γ * (‖z‖ ^ 2)⁻¹ * A.toQuadraticForm' q.ofLp +
            ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ (angularRatio ν)) z
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
        rw [sum_mul_coord_prod_eq_matrixBilinearForm, matrixBilinearForm_self]

/-- Uniform principal-part concavity of the zero-homogeneous angular profile
`ψ_γ(z) = -exp(γ ⟪z, ν⟫_ℝ / ‖z‖)` on any cone `⟪z, ν⟫_ℝ ≤ κ ‖z‖` (`κ < 1`) in dimension `n ≥ 2`. -/
theorem exists_angular_profile_hessian_le {n : ℕ} (hn : 2 ≤ n)
    {lam Lam κ : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hκ : κ < 1) :
    ∃ γ > 0, ∃ c₁ > 0,
      ∀ {ν : EuclideanSpace ℝ (Fin n)}, ‖ν‖ = 1 →
      ∀ {A : Matrix (Fin n) (Fin n) ℝ},
        (∀ η : EuclideanSpace ℝ (Fin n), lam * ‖η‖ ^ 2 ≤ A.toQuadraticForm' η) →
        (∀ ζ η : EuclideanSpace ℝ (Fin n), |ζ ⬝ᵥ (A *ᵥ η)| ≤ Lam * ‖ζ‖ * ‖η‖) →
      ∀ {z : EuclideanSpace ℝ (Fin n)}, z ≠ 0 → ⟪z, ν⟫_ℝ ≤ κ * ‖z‖ →
        ∑ i, ∑ j, A i j *
            fderiv ℝ (fderiv ℝ fun y : EuclideanSpace ℝ (Fin n) ↦
              -Real.exp (γ * (⟪y, ν⟫_ℝ / ‖y‖))) z
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤
          -c₁ * ‖z‖ ^ (-2 : ℝ) := by
  have hLam_pos : 0 < Lam := hlam.trans_le hlamLam
  let α : ℝ := lam / (4 * Lam)
  have hα_pos : 0 < α := by positivity
  let s₀ : ℝ := 1 + α ^ 2
  have hs₀_gt : 1 < s₀ := by linarith [sq_pos_of_pos hα_pos]
  have hs₀_pos : 0 < s₀ := zero_lt_one.trans hs₀_gt
  let t₀ : ℝ := 1 / √s₀
  have hsqrt_gt : 1 < √s₀ := (Real.lt_sqrt zero_le_one).mpr (by linarith)
  have hsqrt_pos : 0 < √s₀ := zero_lt_one.trans hsqrt_gt
  have ht₀_pos : 0 < t₀ := div_pos zero_lt_one hsqrt_pos
  have ht₀_lt_one : t₀ < 1 := (div_lt_one hsqrt_pos).mpr hsqrt_gt
  have h1_sub_t₀ : 1 - t₀ ^ 2 = (t₀ * α) ^ 2 := by
    rw [mul_pow, show t₀ ^ 2 = 1 / s₀ by rw [div_pow, one_pow, Real.sq_sqrt hs₀_pos.le]]
    have hdef : s₀ = 1 + α ^ 2 := rfl; field_simp [hs₀_pos.ne']; linarith
  let κp : ℝ := max t₀ (max 0 κ)
  have hκp_pos : 0 < κp := ht₀_pos.trans_le (le_max_left _ _)
  have hκp_lt_one : κp < 1 := max_lt ht₀_lt_one (max_lt zero_lt_one hκ)
  let δ₀ : ℝ := 1 - κp ^ 2
  have hδ₀_pos : 0 < δ₀ := by nlinarith [hκp_pos, hκp_lt_one]
  let M : ℝ := ((n : ℝ) + 2) * Lam
  have hM_pos : 0 < M := mul_pos (by positivity) hLam_pos
  let γ : ℝ := 2 * M / (lam * δ₀) + 1
  have hγ_pos : 0 < γ := by positivity
  let c₁ : ℝ := γ * Real.exp (-γ) * min (t₀ * lam / 2) M
  have hc₁_pos : 0 < c₁ := by have := lt_min (by positivity : 0 < t₀ * lam / 2) hM_pos; positivity
  refine ⟨γ, hγ_pos, c₁, hc₁_pos, fun {ν} hν {A} hA_lo hA_hi {z} hz hz_cone ↦ ?_⟩
  have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let u : EuclideanSpace ℝ (Fin n) := ‖z‖⁻¹ • z
  have hu : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr_pos.ne']
  let t : ℝ := angularRatio ν z
  let q : EuclideanSpace ℝ (Fin n) := ν - t • u
  have ht_abs_one : |t| ≤ 1 := abs_angularRatio_le_one hν z
  have ht_lo : -1 ≤ t := (abs_le.mp ht_abs_one).1
  have ht_hi : t ≤ κ := (div_le_iff₀ hr_pos).mpr hz_cone
  have hq_sq : ‖q‖ ^ 2 = 1 - t ^ 2 := norm_sq_angularPerp hν hz
  have hq_norm : ‖q‖ = √(1 - t ^ 2) := by rw [← hq_sq, Real.sqrt_sq (norm_nonneg q)]
  have hTQ_ge : lam ≤ A.trace - A.toQuadraticForm' u.ofLp :=
    trace_sub_toQuadraticForm'_ge hn hlam hA_lo hu
  have hTQ_abs : |A.trace - A.toQuadraticForm' u.ofLp| ≤ (n : ℝ) * Lam :=
    abs_trace_sub_toQuadraticForm'_le hLam_pos.le hA_hi hu
  have hB_bound (x y : EuclideanSpace ℝ (Fin n)) (hxy : ‖x‖ * ‖y‖ = √(1 - t ^ 2)) :
      matrixBilinearForm A x y ≤ Lam * √(1 - t ^ 2) := by
    have h := (le_abs_self _).trans (hA_hi x y)
    rwa [← matrixBilinearForm_apply, mul_assoc, hxy] at h
  have hB₁ := hB_bound u q (by rw [hu, one_mul, hq_norm])
  have hB₂ := hB_bound q u (by rw [hu, mul_one, hq_norm])
  have hQq : lam * (1 - t ^ 2) ≤ A.toQuadraticForm' q.ofLp := hq_sq ▸ hA_lo q
  have hbr : min (t₀ * lam / 2) M ≤ γ * A.toQuadraticForm' q.ofLp +
      (-t * (A.trace - A.toQuadraticForm' u.ofLp) -
        matrixBilinearForm A u q - matrixBilinearForm A q u) := by
    rcases le_or_gt t (-t₀) with ht_case | ht_case
    · have hQq_nn : 0 ≤ A.toQuadraticForm' q.ofLp :=
        (mul_nonneg hlam.le (hq_sq ▸ sq_nonneg ‖q‖)).trans hQq
      have hsqrt_le : √(1 - t ^ 2) ≤ t₀ * α :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by rw [← h1_sub_t₀]; nlinarith [ht₀_pos, ht_case]⟩
      have hLam_sqrt : 2 * (Lam * √(1 - t ^ 2)) ≤ t₀ * lam / 2 :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_le hLam_pos.le)
          zero_le_two).trans_eq
          (by change 2 * (Lam * (t₀ * (lam / (4 * Lam)))) = _; field_simp [hLam_pos.ne']; ring)
      have hnt : t₀ ≤ -t := by linarith
      have hmain : t₀ * lam ≤ -t * (A.trace - A.toQuadraticForm' u.ofLp) :=
        (mul_le_mul_of_nonneg_right hnt hlam.le).trans
          (mul_le_mul_of_nonneg_left hTQ_ge (ht₀_pos.le.trans hnt))
      linarith [add_le_add hB₁ hB₂, mul_nonneg hγ_pos.le hQq_nn, min_le_left (t₀ * lam / 2) M]
    · have ht_abs : |t| ≤ κp := abs_le.mpr ⟨by linarith [le_max_left t₀ (max 0 κ)],
        ht_hi.trans ((le_max_right 0 κ).trans (le_max_right t₀ _))⟩
      have h1_ge_δ₀ : δ₀ ≤ 1 - t ^ 2 := by
        have := sq_abs t ▸ pow_le_pow_left₀ (abs_nonneg t) ht_abs 2
        change 1 - κp ^ 2 ≤ 1 - t ^ 2; linarith
      have hQq_ge : lam * δ₀ ≤ A.toQuadraticForm' q.ofLp :=
        (mul_le_mul_of_nonneg_left h1_ge_δ₀ hlam.le).trans hQq
      have hγQq_ge : 2 * M ≤ γ * A.toQuadraticForm' q.ofLp := by
        have h1 : 2 * M = (2 * M / (lam * δ₀)) * (lam * δ₀) :=
          (div_mul_cancel₀ _ (mul_pos hlam hδ₀_pos).ne').symm
        exact h1.trans_le ((mul_le_mul_of_nonneg_right (by change _ ≤ _ + 1; linarith)
          (mul_pos hlam hδ₀_pos).le).trans (mul_le_mul_of_nonneg_left hQq_ge hγ_pos.le))
      have hsqrt_1 : √(1 - t ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg t])
      have htTQ_ge : -((n : ℝ) * Lam) ≤ -t * (A.trace - A.toQuadraticForm' u.ofLp) := by
        have habs : |-t * (A.trace - A.toQuadraticForm' u.ofLp)| ≤ (n : ℝ) * Lam := by
          rw [abs_mul, abs_neg]
          exact (mul_le_mul ht_abs_one hTQ_abs (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        exact (neg_le_neg habs).trans (neg_abs_le _)
      have hB1_le := hB₁.trans (mul_le_of_le_one_right hLam_pos.le hsqrt_1)
      have hB2_le := hB₂.trans (mul_le_of_le_one_right hLam_pos.le hsqrt_1)
      have hM_def : M = (n : ℝ) * Lam + Lam + Lam := by change ((n : ℝ) + 2) * Lam = _; ring
      linarith [min_le_right (t₀ * lam / 2) M]
  have hexp_ge : Real.exp (-γ) ≤ Real.exp (γ * t) :=
    Real.exp_le_exp.mpr (by nlinarith [ht_lo, hγ_pos])
  have hrpow_neg2 : (‖z‖ ^ 2)⁻¹ = ‖z‖ ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr_pos.le, Real.rpow_natCast]
  rw [sum_mul_fderiv_fderiv_neg_exp_angularRatio A ν γ hz,
    sum_mul_fderiv_fderiv_angularRatio A ν hz]
  have hfactor : -γ * Real.exp (γ * t) * (γ * (‖z‖ ^ 2)⁻¹ * A.toQuadraticForm' q.ofLp +
        (‖z‖ ^ 2)⁻¹ * (-t * (A.trace - A.toQuadraticForm' u.ofLp) -
          matrixBilinearForm A u q - matrixBilinearForm A q u)) =
      -(γ * Real.exp (γ * t) * (γ * A.toQuadraticForm' q.ofLp +
        (-t * (A.trace - A.toQuadraticForm' u.ofLp) -
          matrixBilinearForm A u q - matrixBilinearForm A q u))) * (‖z‖ ^ 2)⁻¹ := by ring
  change -γ * Real.exp (γ * t) * (γ * (‖z‖ ^ 2)⁻¹ * A.toQuadraticForm' q.ofLp +
      (‖z‖ ^ 2)⁻¹ * (-t * (A.trace - A.toQuadraticForm' u.ofLp) -
        matrixBilinearForm A u q - matrixBilinearForm A q u)) ≤ -c₁ * ‖z‖ ^ (-2 : ℝ)
  rw [hfactor, hrpow_neg2]
  have hprod_ge : c₁ ≤ γ * Real.exp (γ * t) * (γ * A.toQuadraticForm' q.ofLp +
      (-t * (A.trace - A.toQuadraticForm' u.ofLp) -
        matrixBilinearForm A u q - matrixBilinearForm A q u)) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_ge hγ_pos.le)
      (le_min (by positivity) hM_pos.le)).trans
      (mul_le_mul_of_nonneg_left hbr (mul_pos hγ_pos (Real.exp_pos _)).le)
  exact mul_le_mul_of_nonneg_right (neg_le_neg hprod_ge) (Real.rpow_nonneg hr_pos.le _)

/-! ### Miller–Lieberman universal conical barrier theorem -/

private lemma norm_fderiv_neg_exp_angularRatio_le {n : ℕ} {ν z : EuclideanSpace ℝ (Fin n)}
    (hν : ‖ν‖ = 1) {γ : ℝ} (hγ : 0 < γ) (hz : z ≠ 0) :
    ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ -Real.exp (γ * (⟪y, ν⟫_ℝ / ‖y‖))) z‖ ≤
      γ * Real.exp γ * ‖z‖⁻¹ := by
  let q : EuclideanSpace ℝ (Fin n) := ν - angularRatio ν z • (‖z‖⁻¹ • z)
  have hq_sq : ‖q‖ ^ 2 ≤ 1 := by
    change ‖ν - angularRatio ν z • (‖z‖⁻¹ • z)‖ ^ 2 ≤ 1
    rw [norm_sq_angularPerp hν hz]; linarith [sq_nonneg (angularRatio ν z)]
  have hq_le : ‖q‖ ≤ 1 := Real.sqrt_sq (norm_nonneg q) ▸ Real.sqrt_le_one.mpr hq_sq
  have hd_pos := (((hasFDerivAt_angularRatio ν hz).const_mul γ).exp).fderiv
  rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ -Real.exp (γ * (⟪y, ν⟫_ℝ / ‖y‖))) =
      -fun y ↦ Real.exp (γ * angularRatio ν y) from rfl,
    fderiv_neg, norm_neg, hd_pos, norm_smul, norm_smul, norm_smul, innerSL_apply_norm,
    Real.norm_eq_abs, Real.norm_eq_abs, norm_inv, norm_norm,
    abs_of_pos (Real.exp_pos _), abs_of_pos hγ]
  have hexp_le : Real.exp (γ * angularRatio ν z) ≤ Real.exp γ :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_right hγ.le
      ((le_abs_self _).trans (abs_angularRatio_le_one hν z)))
  have hinv_nn : 0 ≤ ‖z‖⁻¹ := inv_nonneg.mpr (norm_nonneg z)
  exact (mul_le_mul hexp_le (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hinv_nn hq_le) hγ.le)
    (mul_nonneg hγ.le (mul_nonneg hinv_nn (norm_nonneg q))) (Real.exp_pos γ).le).trans_eq (by ring)

private lemma abs_sum_mul_fderiv_mul_fderiv_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {Lam : ℝ}
    (hA : ∀ η ξ : EuclideanSpace ℝ (Fin n), |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖)
    (L₁ L₂ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    |∑ i, ∑ j, A i j * (L₁ (EuclideanSpace.single i 1) * L₂ (EuclideanSpace.single j 1))| ≤
      Lam * ‖L₁‖ * ‖L₂‖ := by
  let v₁ : EuclideanSpace ℝ (Fin n) := (InnerProductSpace.toDual ℝ _).symm L₁
  let v₂ : EuclideanSpace ℝ (Fin n) := (InnerProductSpace.toDual ℝ _).symm L₂
  have hv (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (i : Fin n) :
      L (EuclideanSpace.single i 1) = ((InnerProductSpace.toDual ℝ _).symm L) i := by
    have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
      (x := EuclideanSpace.single i 1) (y := L)
    rw [EuclideanSpace.inner_single_right] at h; simpa using h.symm
  have hsum : ∑ i, ∑ j, A i j * (L₁ (EuclideanSpace.single i 1) * L₂ (EuclideanSpace.single j 1)) =
      v₁ ⬝ᵥ (A *ᵥ v₂) := by
    simp only [hv L₁, hv L₂, dotProduct, mulVec, Finset.mul_sum, v₁, v₂]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; simpa [v₁, v₂, LinearIsometryEquiv.norm_map] using hA v₁ v₂

private lemma abs_sum_mul_iteratedFDeriv_two_norm_rpow_le {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {Lam p : ℝ} (hLam : 0 ≤ Lam) (hp0 : 0 < p) (hp1 : p < 1)
    (hA : ∀ η ξ : EuclideanSpace ℝ (Fin n), |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    |∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ p) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
      3 * (n : ℝ) ^ 2 * Lam * p * ‖z‖ ^ (p - 2) := by
  have hnorm_H : ‖iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ p) z‖ ≤
      3 * p * ‖z‖ ^ (p - 2) := by
    have h1 := TauCeti.norm_iteratedFDeriv_two_norm_rpow_le p hz
    rw [abs_of_pos hp0, abs_of_neg (by linarith : p - 2 < 0)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg (norm_nonneg z) _))
  have hentry (i j : Fin n) :
      |A i j * fderiv ℝ (fderiv ℝ fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ p) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ 3 * Lam * p * ‖z‖ ^ (p - 2) := by
    have hAij : |A i j| ≤ Lam := by
      simpa [dotProduct, mulVec] using hA (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    have hHij : |fderiv ℝ (fderiv ℝ fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ p) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ 3 * p * ‖z‖ ^ (p - 2) := by
      have hle := (iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ p) z).le_opNorm
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
      rw [iteratedFDeriv_two_apply, Fin.prod_univ_two, Real.norm_eq_abs] at hle
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, EuclideanSpace.single,
        PiLp.norm_single, norm_one, mul_one] at hle
      exact hle.trans hnorm_H
    rw [abs_mul]; exact (mul_le_mul hAij hHij (abs_nonneg _) hLam).trans_eq (by ring)
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hentry i j)).trans_eq
    (by simp; ring))

private lemma nonDivergenceOp_coneBarrier_le {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1)
    {γ K p Lam β c₁ : ℝ} (hγ : 0 < γ) (hK : Real.exp γ + 1 ≤ K) (hp0 : 0 < p) (hp1 : p < 1)
    (hLam : 0 ≤ Lam) {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ξ x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ ξ)
    (ha_hi : ∀ ζ η : EuclideanSpace ℝ (Fin n), |ζ ⬝ᵥ (a x *ᵥ η)| ≤ Lam * ‖ζ‖ * ‖η‖)
    (hb_x : ‖b x‖ ≤ β)
    (h_hess : ∑ i, ∑ j, a x i j *
        fderiv ℝ (fderiv ℝ fun y : EuclideanSpace ℝ (Fin n) ↦
          -Real.exp (γ * (⟪y, ν⟫_ℝ / ‖y‖))) (x - ξ)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤
      -c₁ * ‖x - ξ‖ ^ (-2 : ℝ)) :
    nonDivergenceOp a b 0 (coneBarrier ν γ K p ξ) x ≤
      (-c₁ + p * (2 * Lam * γ * Real.exp γ + 3 * (n : ℝ) ^ 2 * Lam * K) +
        β * ‖x - ξ‖ * (p * K + γ * Real.exp γ)) * ‖x - ξ‖ ^ (p - 2) := by
  set z : EuclideanSpace ℝ (Fin n) := x - ξ
  have hz : z ≠ 0 := sub_ne_zero.mpr hx
  have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hK_pos : 0 < K := (by positivity : 0 < Real.exp γ + 1).trans_le hK
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ ^ p
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ -Real.exp (γ * (⟪y, ν⟫_ℝ / ‖y‖))
  let h : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ K + ψ y
  have hcone_eq : coneBarrier ν γ K p ξ = fun y ↦ (g * h) (y - ξ) := by
    ext y; simp [coneBarrier_apply, g, h, ψ, sub_eq_add_neg]
  have hg_cd : ContDiffAt ℝ 2 g z := (contDiffAt_norm ℝ hz).rpow_const_of_ne hr_pos.ne'
  have hψ_cd : ContDiffAt ℝ 2 ψ z :=
    (Real.contDiff_exp.contDiffAt.comp z (contDiffAt_const.mul (contDiffAt_angularRatio ν hz))).neg
  have hh_cd : ContDiffAt ℝ 2 h z := contDiffAt_const.add hψ_cd
  have hh_nonneg : 0 ≤ h z := by
    have hexp : Real.exp (γ * (⟪z, ν⟫_ℝ / ‖z‖)) ≤ Real.exp γ :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_right hγ.le
        ((le_abs_self _).trans (abs_angularRatio_le_one hν z)))
    change 0 ≤ K + -Real.exp (γ * (⟪z, ν⟫_ℝ / ‖z‖)); linarith
  have hh_le_K : h z ≤ K := by
    change K + -Real.exp (γ * (⟪z, ν⟫_ℝ / ‖z‖)) ≤ K; linarith [Real.exp_pos (γ * (⟪z, ν⟫_ℝ / ‖z‖))]
  have hfd_h : fderiv ℝ h z = fderiv ℝ ψ z := fderiv_const_add K
  have hnorm_fd_g : ‖fderiv ℝ g z‖ ≤ p * ‖z‖ ^ (p - 1) := by
    change ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ p) z‖ ≤ _
    rw [TauCeti.fderiv_norm_rpow_of_ne p hz, norm_smul, innerSL_apply_norm, Real.norm_eq_abs,
      abs_mul, abs_of_pos hp0, abs_of_pos (Real.rpow_pos_of_pos hr_pos _), mul_assoc,
      ← Real.rpow_add_one hr_pos.ne']
    ring_nf; rfl
  have hnorm_fd_ψ : ‖fderiv ℝ ψ z‖ ≤ γ * Real.exp γ * ‖z‖⁻¹ :=
    norm_fderiv_neg_exp_angularRatio_le hν hγ hz
  have hfd_w : fderiv ℝ (coneBarrier ν γ K p ξ) x = g z • fderiv ℝ ψ z + h z • fderiv ℝ g z := by
    rw [hcone_eq, fderiv_comp_sub ξ,
      fderiv_mul (hg_cd.differentiableAt two_ne_zero) (hh_cd.differentiableAt two_ne_zero), hfd_h]
  have hfd2_w (i j : Fin n) :
      fderiv ℝ (fderiv ℝ (coneBarrier ν γ K p ξ)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      g z * fderiv ℝ (fderiv ℝ ψ) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        h z * fderiv ℝ (fderiv ℝ g) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ g z (EuclideanSpace.single i 1) * fderiv ℝ ψ z (EuclideanSpace.single j 1) +
        fderiv ℝ ψ z (EuclideanSpace.single i 1) * fderiv ℝ g z (EuclideanSpace.single j 1) := by
    rw [hcone_eq, show fderiv ℝ (fun y ↦ (g * h) (y - ξ)) = fun y ↦ fderiv ℝ (g * h) (y - ξ) from
        funext fun _ ↦ fderiv_comp_sub ξ, fderiv_comp_sub ξ,
      TauCeti.fderiv_fderiv_mul_apply hg_cd hh_cd,
      show fderiv ℝ h = fderiv ℝ ψ from funext fun _ ↦ fderiv_const_add K]
  have hprin_eq :
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ (coneBarrier ν γ K p ξ)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      g z * (∑ i, ∑ j, a x i j *
          fderiv ℝ (fderiv ℝ ψ) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        h z * (∑ i, ∑ j, a x i j *
          fderiv ℝ (fderiv ℝ g) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        (∑ i, ∑ j, a x i j *
          (fderiv ℝ g z (EuclideanSpace.single i 1) * fderiv ℝ ψ z (EuclideanSpace.single j 1))) +
        ∑ i, ∑ j, a x i j *
          (fderiv ℝ ψ z (EuclideanSpace.single i 1) *
            fderiv ℝ g z (EuclideanSpace.single j 1)) := by
    simp_rw [hfd2_w]; simp only [mul_add, Finset.sum_add_distrib]
    have h1 (c : ℝ) (f : Fin n → Fin n → ℝ) :
        (∑ i, ∑ j, a x i j * (c * f i j)) = c * ∑ i, ∑ j, a x i j * f i j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1 (g z), h1 (h z)]
  have hterm1 : g z * (∑ i, ∑ j, a x i j *
      fderiv ℝ (fderiv ℝ ψ) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ≤
      -c₁ * ‖z‖ ^ (p - 2) :=
    (mul_le_mul_of_nonneg_left h_hess (Real.rpow_nonneg hr_pos.le p)).trans_eq
      (by calc
        ‖z‖ ^ p * (-c₁ * ‖z‖ ^ (-2 : ℝ)) = -c₁ * (‖z‖ ^ p * ‖z‖ ^ (-2 : ℝ)) := by ring
        _ = -c₁ * ‖z‖ ^ (p + (-2 : ℝ)) := by rw [← Real.rpow_add hr_pos]
        _ = -c₁ * ‖z‖ ^ (p - 2) := by ring_nf)
  have hterm2 : h z * (∑ i, ∑ j, a x i j *
      fderiv ℝ (fderiv ℝ g) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ≤
      3 * (n : ℝ) ^ 2 * Lam * K * p * ‖z‖ ^ (p - 2) :=
    ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      (abs_sum_mul_iteratedFDeriv_two_norm_rpow_le hLam hp0 hp1 ha_hi hz)) hh_nonneg).trans
      (mul_le_mul_of_nonneg_right hh_le_K (by positivity))).trans_eq (by ring)
  have hprod_norms : ‖fderiv ℝ g z‖ * ‖fderiv ℝ ψ z‖ ≤ p * γ * Real.exp γ * ‖z‖ ^ (p - 2) := by
    have hr1 : ‖z‖ ^ (p - 1) * ‖z‖⁻¹ = ‖z‖ ^ (p - 2) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hr_pos]; ring_nf
    exact (mul_le_mul hnorm_fd_g hnorm_fd_ψ (norm_nonneg _) (by positivity)).trans_eq
      (by rw [← hr1]; ring)
  have hcross (L₁ L₂ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (hL : ‖L₁‖ * ‖L₂‖ ≤ p * γ * Real.exp γ * ‖z‖ ^ (p - 2)) :
      ∑ i, ∑ j, a x i j * (L₁ (EuclideanSpace.single i 1) * L₂ (EuclideanSpace.single j 1)) ≤
        Lam * p * γ * Real.exp γ * ‖z‖ ^ (p - 2) :=
    ((le_abs_self _).trans (abs_sum_mul_fderiv_mul_fderiv_le ha_hi L₁ L₂)).trans
      ((by ring_nf : Lam * ‖L₁‖ * ‖L₂‖ = Lam * (‖L₁‖ * ‖L₂‖)).trans_le
        ((mul_le_mul_of_nonneg_left hL hLam).trans_eq (by ring)))
  have hterm3 := hcross (fderiv ℝ g z) (fderiv ℝ ψ z) hprod_norms
  have hterm4 := hcross (fderiv ℝ ψ z) (fderiv ℝ g z) (mul_comm ‖fderiv ℝ ψ z‖ _ ▸ hprod_norms)
  have hnorm_fd_w : ‖fderiv ℝ (coneBarrier ν γ K p ξ) x‖ ≤
      (p * K + γ * Real.exp γ) * ‖z‖ ^ (p - 1) := by
    rw [hfd_w]
    have hrp : ‖z‖ ^ p * ‖z‖⁻¹ = ‖z‖ ^ (p - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hr_pos]; ring_nf
    have h1 : ‖g z • fderiv ℝ ψ z‖ ≤ γ * Real.exp γ * ‖z‖ ^ (p - 1) := by
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le p)]
      exact (mul_le_mul_of_nonneg_left hnorm_fd_ψ (Real.rpow_nonneg hr_pos.le p)).trans_eq
        (by rw [← hrp]; ring)
    have h2 : ‖h z • fderiv ℝ g z‖ ≤ p * K * ‖z‖ ^ (p - 1) := by
      rw [norm_smul, Real.norm_of_nonneg hh_nonneg]
      exact (mul_le_mul hh_le_K hnorm_fd_g (norm_nonneg _) hK_pos.le).trans_eq (by ring)
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hdrift : fderiv ℝ (coneBarrier ν γ K p ξ) x (b x) ≤
      β * ‖z‖ * (p * K + γ * Real.exp γ) * ‖z‖ ^ (p - 2) := by
    have hr12 : ‖z‖ ^ (p - 1) = ‖z‖ * ‖z‖ ^ (p - 2) := by
      rw [mul_comm, ← Real.rpow_add_one hr_pos.ne']; ring_nf
    exact (Real.le_norm_self _).trans ((ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul hnorm_fd_w hb_x (norm_nonneg _) (by positivity)).trans_eq (by rw [hr12]; ring)))
  rw [nonDivergenceOp_apply, Pi.zero_apply, zero_mul, add_zero, hprin_eq]
  linarith [hterm1, hterm2, hterm3, hterm4, hdrift]

/-- **Miller–Lieberman universal conical barrier theorem**: given `n ≥ 2`, `0 < lam ≤ Lam`,
`0 ≤ β`, `κ < 1`, and `0 < ρ`, there exist universal constants `γ > 0`, `K ≥ exp γ + 1`,
`p ∈ (0, 1)`, `ρ₁ ∈ (0, ρ]`, and `c₀ > 0` such that on any domain `Ω` satisfying
`HasExteriorConeAt Ω ξ ν κ ρ` and for any `(a, b)` uniformly elliptic with `(lam, Lam)` and drift
bounded by `β` on `Ω ∩ ball ξ ρ₁`, `coneBarrier ν γ K p ξ` satisfies
`nonDivergenceOp a b 0 (coneBarrier ν γ K p ξ) x ≤ -c₀ ‖x - ξ‖^(p - 2) ≤ -c₀ ρ₁^(p - 2)` on
`(Ω ∩ ball ξ ρ₁) \ {ξ}`. -/
theorem exists_coneBarrier_strong_supersolution {n : ℕ} (hn : 2 ≤ n)
    {lam Lam β κ ρ : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hβ : 0 ≤ β)
    (hκ : κ < 1) (hρ : 0 < ρ) :
    ∃ γ > 0, ∃ K ≥ Real.exp γ + 1, ∃ p ∈ Set.Ioo (0 : ℝ) 1,
      ∃ ρ₁ ∈ Set.Ioc (0 : ℝ) ρ, ∃ c₀ > 0,
        ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))} {ξ ν : EuclideanSpace ℝ (Fin n)}
          {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
          {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)},
          HasExteriorConeAt Ω ξ ν κ ρ →
          UniformlyEllipticOn (Ω ∩ Metric.ball ξ ρ₁) a lam Lam →
          (∀ x ∈ Ω ∩ Metric.ball ξ ρ₁, ‖b x‖ ≤ β) →
          ∀ x ∈ (Ω ∩ Metric.ball ξ ρ₁) \ {ξ},
            nonDivergenceOp a b 0 (coneBarrier ν γ K p ξ) x ≤ -c₀ * ‖x - ξ‖ ^ (p - 2) ∧
              -c₀ * ‖x - ξ‖ ^ (p - 2) ≤ -c₀ * ρ₁ ^ (p - 2) := by
  obtain ⟨γ, hγ, c₁, hc₁, hang_hess⟩ := exists_angular_profile_hessian_le hn hlam hlamLam hκ
  have hLam_pos : 0 < Lam := hlam.trans_le hlamLam
  let K : ℝ := Real.exp γ + 1
  have hK_ge : Real.exp γ + 1 ≤ K := le_rfl
  have hK_pos : 0 < K := by positivity
  let C_p : ℝ := 2 * Lam * γ * Real.exp γ + 3 * (n : ℝ) ^ 2 * Lam * K
  have hCp_pos : 0 < C_p :=
    add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  let p : ℝ := min (1 / 2) (c₁ / (4 * C_p))
  have hp_pos : 0 < p := lt_min (by norm_num) (by positivity)
  have hp_lt_one : p < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hp_Cp : p * C_p ≤ c₁ / 4 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hCp_pos.le).trans_eq
      (by field_simp [hCp_pos.ne'])
  let C_b : ℝ := (β + 1) * (K + γ * Real.exp γ)
  have hCb_pos : 0 < C_b := by positivity
  let ρ₁ : ℝ := min ρ (c₁ / (4 * C_b))
  have hρ₁_pos : 0 < ρ₁ := lt_min hρ (by positivity)
  have hρ₁_le : ρ₁ ≤ ρ := min_le_left _ _
  have hρ₁_Cb : β * ρ₁ * (p * K + γ * Real.exp γ) ≤ c₁ / 4 := by
    have h_left : β * ρ₁ ≤ (β + 1) * (c₁ / (4 * C_b)) :=
      mul_le_mul (by linarith) (min_le_right _ _) hρ₁_pos.le (by positivity)
    have h_right : p * K + γ * Real.exp γ ≤ K + γ * Real.exp γ := by nlinarith [hp_lt_one, hK_pos]
    calc
      β * ρ₁ * (p * K + γ * Real.exp γ)
        ≤ (β + 1) * (c₁ / (4 * C_b)) * (K + γ * Real.exp γ) :=
          mul_le_mul h_left h_right (by positivity) (by positivity)
      _ = (c₁ / (4 * C_b)) * C_b := by change _ = _ * ((β + 1) * (K + γ * Real.exp γ)); ring
      _ = c₁ / 4 := by field_simp [hCb_pos.ne']
  refine ⟨γ, hγ, K, hK_ge, p, ⟨hp_pos, hp_lt_one⟩, ρ₁, ⟨hρ₁_pos, hρ₁_le⟩, c₁ / 2, half_pos hc₁,
    fun {Ω ξ ν a b} hcone hell hb x hx ↦ ?_⟩
  obtain ⟨hx_dom, hx_ne⟩ := hx
  have hx_ne' : x ≠ ξ := hx_ne
  have hz : x - ξ ≠ 0 := sub_ne_zero.mpr hx_ne'
  have hr_pos : 0 < ‖x - ξ‖ := norm_pos_iff.mpr hz
  have hr_lt_ρ₁ : ‖x - ξ‖ < ρ₁ := by simpa [dist_eq_norm] using hx_dom.2
  have hz_cone : ⟪x - ξ, ν⟫_ℝ ≤ κ * ‖x - ξ‖ :=
    hcone.inner_le ⟨subset_closure hx_dom.1,
      Metric.closedBall_subset_closedBall hρ₁_le (Metric.ball_subset_closedBall hx_dom.2)⟩
  have hrpow_ge : ρ₁ ^ (p - 2) ≤ ‖x - ξ‖ ^ (p - 2) :=
    Real.rpow_le_rpow_of_nonpos hr_pos hr_lt_ρ₁.le (by linarith)
  refine ⟨?_, by nlinarith [hc₁, hrpow_ge]⟩
  have hmain := nonDivergenceOp_coneBarrier_le hcone.norm_eq_one hγ hK_ge hp_pos hp_lt_one
    hell.upper_nonneg hx_ne' (hell.upper_bound hx_dom) (hb x hx_dom)
    (hang_hess hcone.norm_eq_one (hell.lower_bound hx_dom) (hell.upper_bound hx_dom) hz hz_cone)
  have hcoeff : -c₁ + p * C_p + β * ‖x - ξ‖ * (p * K + γ * Real.exp γ) ≤ -(c₁ / 2) := by
    have hdr : β * ‖x - ξ‖ * (p * K + γ * Real.exp γ) ≤ β * ρ₁ * (p * K + γ * Real.exp γ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_lt_ρ₁.le hβ) (by positivity)
    linarith [hp_Cp, hρ₁_Cb]
  exact hmain.trans (mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hr_pos.le _))

end ConeBarrier

end TauCeti.PDE

end
