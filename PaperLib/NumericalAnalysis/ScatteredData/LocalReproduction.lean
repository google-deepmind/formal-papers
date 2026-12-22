module

public import PaperLib.NumericalAnalysis.Approximation.Shepard.MeshPacking

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Norming Sets, Interior Cone Domains, and Local Polynomial Reproduction

This module develops the functional-analytic and geometric foundations of local multivariate
polynomial reproduction on scattered data sets in Euclidean domains:

1. **Hahn–Banach norming-set reproduction (`Submodule`)**: the discrete norming-family predicate
   `Submodule.IsNormingOn` bounding `Shepard.supNormOn K p` by `c * sSup (range fun j ↦ |p (x j)|)`
   and the Hahn–Banach duality theorem `Submodule.exists_reproducing_weights_of_isNormingOn`
   producing reproducing weights `u : ι → ℝ` with `∑ j, u j * p (x j) = p z` and `∑ j, |u j| ≤ c`.
2. **Euclidean cones and interior-cone domains (`Metric`, `Convex`, `ContinuousLinearEquiv`)**:
   closed Euclidean cones `Metric.euclideanCone`, compactness, convexity, inscribed balls and
   nonempty interior, Householder orthogonal similarity `Metric.coneAxisIsometry` to the standard
   reference cone, the interior cone condition `Metric.HasInteriorConeCondition`, automatic
   satisfaction on bounded convex domains with nonempty interior and on the unit hypercube
   `[0, 1]^d`, preservation under invertible continuous linear maps, failure on nonempty finite
   sets, and automatic positivity of the fill distance for finite node sets.
3. **Local polynomial reproduction (`RadialBasis`)**: Markov-type reference cone polynomial gradient
   bounds via the analytic identity principle and uniform local polynomial reproduction on bounded
   interior-cone domains at fill-distance scale with `ℓ¹` weight bound `2` and active support inside
   `Metric.ball z (C₂ * Metric.fillDistance (Set.range x) Ω)`.

## Main declarations

* `Submodule.IsNormingOn`, `Submodule.isNormingOn_def`, `Submodule.isNormingOn_iff`,
  `Submodule.exists_reproducing_weights_of_isNormingOn`: discrete norming sets and Hahn–Banach
  reproducing weights.
* `Metric.euclideanCone`, `Metric.mem_euclideanCone_iff`, `Metric.self_mem_euclideanCone`,
  `Metric.euclideanCone_mono_radius`, `Metric.isCompact_euclideanCone`,
  `Metric.convex_euclideanCone`, `Metric.closedBall_subset_euclideanCone`,
  `Metric.nonempty_interior_euclideanCone`: closed Euclidean cones and interior geometry.
* `Metric.coneAxisIsometry`, `Metric.coneAxisIsometry_single`,
  `Metric.image_euclideanCone_linearIsometryEquiv`,
  `Metric.image_euclideanCone_coneAxisIsometry`: Householder orthogonal cone equivalence.
* `Metric.HasInteriorConeCondition`, `Metric.hasInteriorConeCondition_iff`,
  `Convex.exists_hasInteriorConeCondition`, `Metric.isCompact_Icc_pi`, `Metric.convex_Icc_pi`,
  `Metric.nonempty_interior_Icc_pi`, `Metric.exists_hasInteriorConeCondition_Icc_pi`,
  `ContinuousLinearEquiv.exists_hasInteriorConeCondition_image`,
  `Metric.not_hasInteriorConeCondition_of_finite`, `Metric.not_hasInteriorConeCondition_pair`,
  `Metric.fillDistance_pos_of_hasInteriorConeCondition`: interior-cone domain theory and witnesses.
* `RadialBasis.exists_fderiv_norm_le_supNormOn_referenceCone`,
  `RadialBasis.exists_localPolyReproduction_uniform_of_interiorCone`,
  `RadialBasis.exists_localPolyReproduction_of_interiorCone`: reference cone polynomial gradient
  bound and local polynomial reproduction on bounded interior-cone domains.

## References

* Fabiana Camattari, Sabrina Guastavino, Francesco Marchetti, Emma Perracchione, *Feature
  Understanding and Sparsity Enhancement via 2-Layered kernel machines (2L-FUSE)*,
  arXiv:2509.07806 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Function Filter
open scoped InnerProductSpace Topology ContDiff ENNReal

/-! ### 1. Hahn–Banach Norming-Set Reproduction -/

namespace Submodule

/-- A point family `x : ι → Ω` is a norming family on `K ⊆ Ω` with constant `c` for a linear
subspace `V ≤ (Ω → ℝ)` if `0 < c` and every `p ∈ V` is bounded in absolute value on `K` with
`Shepard.supNormOn K p ≤ c * sSup (Set.range fun j ↦ |p (x j)|)`. -/
def IsNormingOn {Ω ι : Type*} (V : Submodule ℝ (Ω → ℝ)) (K : Set Ω) (x : ι → Ω) (c : ℝ) :
    Prop :=
  0 < c ∧ ∀ p ∈ V, BddAbove ((fun y ↦ |p y|) '' K) ∧
    Shepard.supNormOn K p ≤ c * sSup (Set.range fun j ↦ |p (x j)|)

/-- Definitional unfolding of `Submodule.IsNormingOn`. -/
theorem isNormingOn_def {Ω ι : Type*} (V : Submodule ℝ (Ω → ℝ)) (K : Set Ω) (x : ι → Ω)
    (c : ℝ) :
    V.IsNormingOn K x c ↔
      0 < c ∧ ∀ p ∈ V, BddAbove ((fun y ↦ |p y|) '' K) ∧
        Shepard.supNormOn K p ≤ c * sSup (Set.range fun j ↦ |p (x j)|) :=
  Iff.rfl

@[simp, grind =]
theorem isNormingOn_iff {Ω ι : Type*} {V : Submodule ℝ (Ω → ℝ)} {K : Set Ω} {x : ι → Ω}
    {c : ℝ} :
    V.IsNormingOn K x c ↔
      0 < c ∧ ∀ p ∈ V, BddAbove ((fun y ↦ |p y|) '' K) ∧
        Shepard.supNormOn K p ≤ c * sSup (Set.range fun j ↦ |p (x j)|) :=
  Iff.rfl

/-- **Hahn–Banach Norming-Set Reproduction**: if a finite nonempty node family `x : ι → Ω` is a
norming family for `V` on `K` with constant `c`, then for every `z ∈ K` there exist weights
`u : ι → ℝ` reproducing point evaluation at `z` on `V` with `∑ j, |u j| ≤ c`. -/
theorem exists_reproducing_weights_of_isNormingOn {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    {V : Submodule ℝ (Ω → ℝ)} {K : Set Ω} {x : ι → Ω} {c : ℝ}
    (hnorm : V.IsNormingOn K x c) {z : Ω} (hz : z ∈ K) :
    ∃ u : ι → ℝ, (∀ p ∈ V, ∑ j, u j * p (x j) = p z) ∧ ∑ j, |u j| ≤ c := by
  classical
  let E := PiLp ⊤ (fun _ : ι ↦ ℝ)
  let T : V →ₗ[ℝ] E :=
    { toFun := fun p ↦ WithLp.toLp ⊤ (fun j ↦ p.val (x j))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hpz_le : ∀ p : V, |p.val z| ≤ c * ‖T p‖ := fun p ↦ by
    have hsup_le : sSup (Set.range fun j ↦ |p.val (x j)|) ≤ ‖T p‖ := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨j, rfl⟩
      have hj := PiLp.norm_apply_le (T p) j
      rwa [PiLp.toLp_apply, Real.norm_eq_abs] at hj
    calc |p.val z|
        ≤ Shepard.supNormOn K p.val := Shepard.abs_le_supNormOn (hnorm.2 p.val p.property).1 hz
      _ ≤ c * sSup (Set.range fun j ↦ |p.val (x j)|) := (hnorm.2 p.val p.property).2
      _ ≤ c * ‖T p‖ := mul_le_mul_of_nonneg_left hsup_le hnorm.1.le
  have hwell : ∀ (p : V) (y : LinearMap.range T), T p = y.val →
      p.val z = (y.property.choose : Ω → ℝ) z := by
    intro p y hTp
    have hsub : T (p - y.property.choose) = 0 := by
        rw [map_sub, hTp, y.property.choose_spec, sub_self]
    have habs : |(p - y.property.choose : V).val z| ≤ 0 := by
        simpa [hsub] using hpz_le (p - y.property.choose)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp habs)
  let φ₀ : LinearMap.range T →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ (y.property.choose : Ω → ℝ) z
      map_add' := fun y₁ y₂ ↦ by
        have hadd : T (y₁.property.choose + y₂.property.choose) = (y₁ + y₂).val := by
          rw [map_add, y₁.property.choose_spec, y₂.property.choose_spec]; rfl
        exact (hwell (y₁.property.choose + y₂.property.choose) (y₁ + y₂) hadd).symm
      map_smul' := fun r y ↦ by
        have hsmul : T (r • y.property.choose) = (r • y).val := by
            rw [map_smul, y.property.choose_spec]; rfl
        simpa using (hwell (r • y.property.choose) (r • y) hsmul).symm }
  let φ : StrongDual ℝ (LinearMap.range T) :=
    φ₀.mkContinuous c fun y ↦ by
      have hy : ‖T y.property.choose‖ = ‖y‖ := by rw [y.property.choose_spec]; rfl
      simpa [φ₀, Real.norm_eq_abs, hy] using hpz_le y.property.choose
  obtain ⟨Λ, hΛ_ext, hΛ_norm_eq⟩ := exists_extension_norm_eq (LinearMap.range T) φ
  have hΛ_norm : ‖Λ‖ ≤ c := hΛ_norm_eq.trans_le (φ₀.mkContinuous_norm_le hnorm.1.le _)
  let e : ι → E := fun j ↦ WithLp.toLp ⊤ (Pi.single j 1)
  let u : ι → ℝ := fun j ↦ Λ (e j)
  have hdecomp : ∀ v : ι → ℝ, WithLp.toLp ⊤ v = ∑ j : ι, v j • e j := fun v ↦ by
    apply (WithLp.linearEquiv ⊤ ℝ (ι → ℝ)).injective
    ext j; simp [e, Pi.single_apply]
  refine ⟨u, fun p hp ↦ ?_, ?_⟩
  · let pv : V := ⟨p, hp⟩
    have hTpv : T pv = ∑ j : ι, p (x j) • e j := hdecomp fun j ↦ p (x j)
    have hext : Λ (T pv) = p z := by
      rw [hΛ_ext ⟨T pv, ⟨pv, rfl⟩⟩]; exact (hwell pv ⟨T pv, ⟨pv, rfl⟩⟩ rfl).symm
    calc ∑ j : ι, u j * p (x j)
        = ∑ j : ι, p (x j) * Λ (e j) := Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      _ = Λ (∑ j : ι, p (x j) • e j) := by simp [map_sum, map_smul]
      _ = p z := by rw [← hTpv, hext]
  · let σf : ι → ℝ := fun j ↦ if 0 ≤ u j then 1 else -1
    let σ : E := WithLp.toLp ⊤ σf
    have hσ_norm : ‖σ‖ ≤ 1 := by
      rw [PiLp.norm_eq_ciSup]; refine ciSup_le fun j ↦ ?_
      change |σf j| ≤ 1; dsimp only [σf]; split_ifs <;> norm_num
    have hΛσ : Λ σ = ∑ j : ι, |u j| := by
      rw [show σ = ∑ j : ι, σf j • e j from hdecomp σf, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul]; change σf j * u j = |u j|; dsimp only [σf]
      split_ifs with hu
      · rw [one_mul, abs_of_nonneg hu]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hu)]
    calc ∑ j : ι, |u j| = Λ σ := hΛσ.symm
      _ ≤ ‖Λ σ‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      _ ≤ ‖Λ‖ * ‖σ‖ := Λ.le_opNorm σ
      _ ≤ c := by simpa using mul_le_mul hΛ_norm hσ_norm (norm_nonneg σ) hnorm.1.le

end Submodule

/-! ### 2. Euclidean Cones, Householder Similarity, and Interior Cone Domains -/

namespace Metric

/-- The closed Euclidean cone $C(x, \xi, \theta, R)$ in `EuclideanSpace ℝ (Fin d)` with apex `x`,
axis vector `ξ`, half-aperture angle `θ`, and radius `R`. -/
noncomputable def euclideanCone {d : ℕ} (x ξ : EuclideanSpace ℝ (Fin d)) (θ R : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ‖y - x‖ ≤ R ∧ ‖y - x‖ * Real.cos θ ≤ ⟪y - x, ξ⟫_ℝ}

/-- Definitional unfolding of `Metric.euclideanCone`. -/
theorem euclideanCone_def {d : ℕ} (x ξ : EuclideanSpace ℝ (Fin d)) (θ R : ℝ) :
    euclideanCone x ξ θ R = {y | ‖y - x‖ ≤ R ∧ ‖y - x‖ * Real.cos θ ≤ ⟪y - x, ξ⟫_ℝ} :=
  rfl

@[simp, grind =]
theorem mem_euclideanCone_iff {d : ℕ} {x ξ y : EuclideanSpace ℝ (Fin d)} {θ R : ℝ} :
    y ∈ euclideanCone x ξ θ R ↔ ‖y - x‖ ≤ R ∧ ‖y - x‖ * Real.cos θ ≤ ⟪y - x, ξ⟫_ℝ :=
  Iff.rfl

/-- Every Euclidean cone of radius `R` is contained in `Metric.closedBall x R`. -/
theorem euclideanCone_subset_closedBall {d : ℕ} (x ξ : EuclideanSpace ℝ (Fin d)) (θ R : ℝ) :
    euclideanCone x ξ θ R ⊆ Metric.closedBall x R :=
  fun _ hy ↦ Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hy.1)

/-- For nonnegative radius `0 ≤ R`, the apex `x` belongs to `euclideanCone x ξ θ R`. -/
theorem self_mem_euclideanCone {d : ℕ} (x ξ : EuclideanSpace ℝ (Fin d)) (θ : ℝ) {R : ℝ}
    (hR : 0 ≤ R) :
    x ∈ euclideanCone x ξ θ R := by
  simp [hR]

/-- Monotonicity of `Metric.euclideanCone` with respect to the radius `R`. -/
theorem euclideanCone_mono_radius {d : ℕ} (x ξ : EuclideanSpace ℝ (Fin d)) (θ : ℝ) {R₁ R₂ : ℝ}
    (hR : R₁ ≤ R₂) :
    euclideanCone x ξ θ R₁ ⊆ euclideanCone x ξ θ R₂ :=
  fun _ hy ↦ ⟨hy.1.trans hR, hy.2⟩

/-- Every Euclidean cone `euclideanCone x ξ θ R` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_euclideanCone {d : ℕ} (x ξ : EuclideanSpace ℝ (Fin d)) (θ R : ℝ) :
    IsCompact (euclideanCone x ξ θ R) := by
  have heq : euclideanCone x ξ θ R =
      Metric.closedBall x R ∩ {y | ‖y - x‖ * Real.cos θ ≤ ⟪y - x, ξ⟫_ℝ} := by
    ext y; simp [mem_euclideanCone_iff, Metric.mem_closedBall, dist_eq_norm]
  rw [heq]
  exact (isCompact_closedBall x R).inter_right
    (isClosed_le (((continuous_id.sub continuous_const).norm).mul continuous_const)
      (Continuous.inner (continuous_id.sub continuous_const) continuous_const))

/-- For `θ ∈ (0, π / 2)`, the Euclidean cone `euclideanCone x ξ θ R` is convex. -/
theorem convex_euclideanCone {d : ℕ} (x ξ : EuclideanSpace ℝ (Fin d)) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (R : ℝ) :
    Convex ℝ (euclideanCone x ξ θ R) := by
  have hcos : 0 ≤ Real.cos θ :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩).le
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  have hsub : (a • y₁ + b • y₂) - x = a • (y₁ - x) + b • (y₂ - x) := by
    calc (a • y₁ + b • y₂) - x
        = (a • y₁ + b • y₂) - (a + b) • x := by rw [hab, one_smul]
      _ = a • (y₁ - x) + b • (y₂ - x) := by simp only [add_smul, smul_sub]; abel
  have hnorm : ‖(a • y₁ + b • y₂) - x‖ ≤ a * ‖y₁ - x‖ + b * ‖y₂ - x‖ := by
    rw [hsub]
    exact (norm_add_le _ _).trans_eq
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  refine ⟨?_, ?_⟩
  · calc ‖(a • y₁ + b • y₂) - x‖
        ≤ a * ‖y₁ - x‖ + b * ‖y₂ - x‖ := hnorm
      _ ≤ a * R + b * R := add_le_add (mul_le_mul_of_nonneg_left hy₁.1 ha)
          (mul_le_mul_of_nonneg_left hy₂.1 hb)
      _ = R := by rw [← add_mul, hab, one_mul]
  · calc ‖(a • y₁ + b • y₂) - x‖ * Real.cos θ
        ≤ (a * ‖y₁ - x‖ + b * ‖y₂ - x‖) * Real.cos θ := mul_le_mul_of_nonneg_right hnorm hcos
      _ = a * (‖y₁ - x‖ * Real.cos θ) + b * (‖y₂ - x‖ * Real.cos θ) := by ring
      _ ≤ a * ⟪y₁ - x, ξ⟫_ℝ + b * ⟪y₂ - x, ξ⟫_ℝ :=
          add_le_add (mul_le_mul_of_nonneg_left hy₁.2 ha) (mul_le_mul_of_nonneg_left hy₂.2 hb)
      _ = ⟪(a • y₁ + b • y₂) - x, ξ⟫_ℝ := by
          rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left]

/-- Explicit inscribed closed ball inside `euclideanCone x ξ θ R` centered at `x + (R / 2) • ξ`
with positive radius `(R / 4) * (1 - Real.cos θ)`. -/
theorem closedBall_subset_euclideanCone {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    {ξ : EuclideanSpace ℝ (Fin d)} {θ R : ℝ} (hR : 0 < R) (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    (hξ : ‖ξ‖ = 1) :
    Metric.closedBall (x + (R / 2) • ξ) ((R / 4) * (1 - Real.cos θ)) ⊆
      euclideanCone x ξ θ R := by
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hcos_lt : Real.cos θ < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [hθ.2, Real.pi_pos]) hθ.1
  set ρ := (R / 4) * (1 - Real.cos θ)
  intro w hw
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  set v := w - (x + (R / 2) • ξ)
  have hwx : w - x = (R / 2) • ξ + v := by dsimp [v]; abel
  have hnorm_wx : ‖w - x‖ ≤ R / 2 + ρ := by
    rw [hwx]
    exact (norm_add_le _ _).trans
      (by rw [norm_smul, Real.norm_of_nonneg (by positivity), hξ, mul_one]
          exact add_le_add_right hw _)
  have hinner_wx : R / 2 - ρ ≤ ⟪w - x, ξ⟫_ℝ := by
    have hcs : -‖v‖ ≤ ⟪v, ξ⟫_ℝ :=
      neg_le_of_abs_le (by simpa [hξ] using abs_real_inner_le_norm v ξ)
    have hξ2 : ⟪ξ, ξ⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hξ, one_pow]
    rw [hwx, inner_add_left, real_inner_smul_left, hξ2, mul_one]; linarith
  refine ⟨by have : ρ ≤ R / 2 := by dsimp [ρ]; nlinarith
             linarith, ?_⟩
  have hdiff : (R / 2 - ρ) - (R / 2 + ρ) * Real.cos θ = (R / 4) * (1 - Real.cos θ) ^ 2 := by
    dsimp [ρ]; ring
  have hnonneg : 0 ≤ (R / 4) * (1 - Real.cos θ) ^ 2 := by positivity
  exact (mul_le_mul_of_nonneg_right hnorm_wx hcos_pos.le).trans (by linarith)

/-- Any Euclidean cone with `0 < R`, `θ ∈ (0, π / 2)`, and unit axis `‖ξ‖ = 1` has nonempty
interior. -/
theorem nonempty_interior_euclideanCone {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    {ξ : EuclideanSpace ℝ (Fin d)} {θ R : ℝ} (hR : 0 < R) (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    (hξ : ‖ξ‖ = 1) :
    (interior (euclideanCone x ξ θ R)).Nonempty := by
  have hcos_lt : Real.cos θ < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [hθ.2, Real.pi_pos]) hθ.1
  have hρ_pos : 0 < (R / 4) * (1 - Real.cos θ) := by positivity
  exact ⟨x + (R / 2) • ξ, interior_maximal
    (Metric.ball_subset_closedBall.trans (closedBall_subset_euclideanCone x hR hθ hξ))
    Metric.isOpen_ball (Metric.mem_ball_self hρ_pos)⟩

/-- Householder orthogonal linear isometry equivalence on `EuclideanSpace ℝ (Fin d)` reflecting
across `(ℝ ∙ (EuclideanSpace.single i₀ 1 - ξ))ᗮ`, sending `EuclideanSpace.single i₀ 1` to any unit
vector `ξ` (`‖ξ‖ = 1`). -/
noncomputable def coneAxisIsometry {d : ℕ} (i₀ : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  (ℝ ∙ (EuclideanSpace.single i₀ (1 : ℝ) - ξ))ᗮ.reflection

/-- Definitional unfolding of `Metric.coneAxisIsometry`. -/
theorem coneAxisIsometry_def {d : ℕ} (i₀ : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) :
    coneAxisIsometry i₀ ξ = (ℝ ∙ (EuclideanSpace.single i₀ (1 : ℝ) - ξ))ᗮ.reflection :=
  rfl

@[simp]
theorem coneAxisIsometry_symm {d : ℕ} (i₀ : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) :
    (coneAxisIsometry i₀ ξ).symm = coneAxisIsometry i₀ ξ :=
  rfl

/-- `Metric.coneAxisIsometry i₀ ξ` maps `EuclideanSpace.single i₀ 1` to `ξ` whenever `‖ξ‖ = 1`. -/
@[simp, grind =]
theorem coneAxisIsometry_single {d : ℕ} (i₀ : Fin d) {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : ‖ξ‖ = 1) :
    coneAxisIsometry i₀ ξ (EuclideanSpace.single i₀ 1) = ξ := by
  rw [coneAxisIsometry_def]
  exact Submodule.reflection_sub (by simp [hξ])

/-- Any orthogonal linear isometry `Q` maps the scaled and translated reference cone
`euclideanCone 0 (EuclideanSpace.single i₀ 1) θ 1` onto
`euclideanCone x (Q (EuclideanSpace.single i₀ 1)) θ r` for `0 < r`. -/
theorem image_euclideanCone_linearIsometryEquiv {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (i₀ : Fin d) (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (θ : ℝ) {r : ℝ} (hr : 0 < r) :
    (fun u ↦ x + r • Q u) '' euclideanCone 0 (EuclideanSpace.single i₀ 1) θ 1 =
      euclideanCone x (Q (EuclideanSpace.single i₀ 1)) θ r := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_euclideanCone_iff, sub_zero] at hu
    rw [mem_euclideanCone_iff, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le,
      Q.norm_map, real_inner_smul_left, Q.inner_map_map]
    exact ⟨by simpa using mul_le_mul_of_nonneg_left hu.1 hr.le,
      by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hu.2 hr.le⟩
  · intro hy
    rw [mem_euclideanCone_iff] at hy
    refine ⟨r⁻¹ • Q.symm (y - x), ?_, ?_⟩
    · rw [mem_euclideanCone_iff, sub_zero, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hr.le), Q.symm.norm_map, real_inner_smul_left]
      have hinner : ⟪Q.symm (y - x), EuclideanSpace.single i₀ 1⟫_ℝ =
          ⟪y - x, Q (EuclideanSpace.single i₀ 1)⟫_ℝ := by
        simpa using (Q.symm.inner_map_map (y - x) (Q (EuclideanSpace.single i₀ 1)))
      rw [hinner]
      exact ⟨(mul_le_mul_of_nonneg_left hy.1 (inv_nonneg.mpr hr.le)).trans_eq
          (inv_mul_cancel₀ hr.ne'),
        by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hy.2 (inv_nonneg.mpr hr.le)⟩
    · dsimp only
      rw [map_smul, Q.apply_symm_apply, smul_smul, mul_inv_cancel₀ hr.ne', one_smul,
        add_sub_cancel]

/-- Rigid-motion and scaling equivalence between the unit reference cone along `i₀` and any
cone `euclideanCone x ξ θ r` with unit axis `‖ξ‖ = 1` and radius `0 < r`. -/
theorem image_euclideanCone_coneAxisIsometry {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (i₀ : Fin d) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ = 1) (θ : ℝ) {r : ℝ} (hr : 0 < r) :
    (fun u ↦ x + r • coneAxisIsometry i₀ ξ u) ''
        euclideanCone 0 (EuclideanSpace.single i₀ 1) θ 1 =
      euclideanCone x ξ θ r := by
  simpa [coneAxisIsometry_single i₀ hξ] using
    image_euclideanCone_linearIsometryEquiv x i₀ (coneAxisIsometry i₀ ξ) θ hr

/-- A subset `Ω ⊆ EuclideanSpace ℝ (Fin d)` satisfies the interior cone condition with radius `R`
and half-aperture angle `θ` if `0 < R`, `θ ∈ (0, π / 2)`, and every `x ∈ Ω` admits a unit vector
`ξ` such that `euclideanCone x ξ θ R ⊆ Ω`. -/
def HasInteriorConeCondition {d : ℕ} (R θ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  0 < R ∧ θ ∈ Set.Ioo 0 (Real.pi / 2) ∧
    ∀ x ∈ Ω, ∃ ξ : EuclideanSpace ℝ (Fin d), ‖ξ‖ = 1 ∧ euclideanCone x ξ θ R ⊆ Ω

/-- Definitional unfolding of `Metric.HasInteriorConeCondition`. -/
theorem hasInteriorConeCondition_def {d : ℕ} (R θ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    HasInteriorConeCondition R θ Ω ↔
      0 < R ∧ θ ∈ Set.Ioo 0 (Real.pi / 2) ∧
        ∀ x ∈ Ω, ∃ ξ : EuclideanSpace ℝ (Fin d), ‖ξ‖ = 1 ∧ euclideanCone x ξ θ R ⊆ Ω :=
  Iff.rfl

@[simp, grind =]
theorem hasInteriorConeCondition_iff {d : ℕ} {R θ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    HasInteriorConeCondition R θ Ω ↔
      0 < R ∧ θ ∈ Set.Ioo 0 (Real.pi / 2) ∧
        ∀ x ∈ Ω, ∃ ξ : EuclideanSpace ℝ (Fin d), ‖ξ‖ = 1 ∧ euclideanCone x ξ θ R ⊆ Ω :=
  Iff.rfl

/-- Convex ball-to-cone inclusion: if a convex set `S` contains `x` and `Metric.closedBall q r`
with `0 < r < ‖q - x‖ ≤ M`, then `S` contains the cone at `x` directed toward `q` with radius `r`
and half-aperture `Real.arctan (r / M)`. -/
private lemma euclideanCone_subset_of_convex_closedBall {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hconv : Convex ℝ S)
    {x q : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) {r M : ℝ}
    (hball : Metric.closedBall q r ⊆ S) (hr : 0 < r) (hrq : r < ‖q - x‖) (hqM : ‖q - x‖ ≤ M) :
    ‖(‖q - x‖)⁻¹ • (q - x)‖ = 1 ∧
      euclideanCone x ((‖q - x‖)⁻¹ • (q - x)) (Real.arctan (r / M)) r ⊆ S := by
  set L := ‖q - x‖
  have hL_pos : 0 < L := hr.trans hrq
  have hM_pos : 0 < M := hL_pos.trans_le hqM
  set ξ := L⁻¹ • (q - x)
  have hξ : ‖ξ‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le), inv_mul_cancel₀ hL_pos.ne']
  set θ := Real.arctan (r / M)
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  have htan : Real.tan θ = r / M := Real.tan_arctan (r / M)
  refine ⟨hξ, fun y hy ↦ ?_⟩
  by_cases hyx : y = x
  · exact hyx ▸ hx
  · rw [mem_euclideanCone_iff] at hy
    have hyx_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
    set s := ⟪y - x, ξ⟫_ℝ
    have hs_pos : 0 < s := (mul_pos hyx_pos hcos_pos).trans_le hy.2
    have hs_lt_L : s < L := by
      have hcs := real_inner_le_norm (y - x) ξ; rw [hξ, mul_one] at hcs
      exact (hcs.trans hy.1).trans_lt hrq
    set t := s / L
    have ht_pos : 0 < t := div_pos hs_pos hL_pos
    have ht_lt : t < 1 := (div_lt_one hL_pos).mpr hs_lt_L
    set z := x + (L / s) • (y - x)
    have hcomb : (1 - t) • x + t • z = y := by
      have hts : t * (L / s) = 1 := by dsimp [t]; field_simp [hs_pos.ne', hL_pos.ne']
      dsimp [z]; rw [smul_add, smul_smul, hts, one_smul, ← add_assoc, ← add_smul]; simp
    have hzq_eq : z - q = (L / s) • ((y - x) - s • ξ) := by
      have hqx : q - x = (L / s) • (s • ξ) := by
        dsimp [ξ]
        rw [smul_smul, smul_smul, show L / s * s * L⁻¹ = 1 by field_simp [hs_pos.ne', hL_pos.ne'],
          one_smul]
      calc z - q = (L / s) • (y - x) - (q - x) := by dsimp [z]; abel
        _ = (L / s) • ((y - x) - s • ξ) := by rw [hqx, ← smul_sub]
    have horth_sq : ‖(y - x) - s • ξ‖ ^ 2 = ‖y - x‖ ^ 2 - s ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hs_pos.le, hξ, mul_one,
        real_inner_smul_right]
      change ‖y - x‖ ^ 2 - 2 * (s * s) + s ^ 2 = ‖y - x‖ ^ 2 - s ^ 2; ring
    have hperp_le : ‖(y - x) - s • ξ‖ ≤ s * Real.tan θ := by
      refine (sq_le_sq₀ (norm_nonneg _) (by rw [htan]; positivity)).mp ?_
      rw [horth_sq, mul_pow, Real.tan_eq_sin_div_cos, div_pow,
        show Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ]]
      have hsq_cos : ‖y - x‖ ^ 2 ≤ s ^ 2 / Real.cos θ ^ 2 := by
        rw [le_div_iff₀ (pow_pos hcos_pos 2), ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hy.2 2
      have hcos_ne : Real.cos θ ^ 2 ≠ 0 := pow_ne_zero 2 hcos_pos.ne'
      calc ‖y - x‖ ^ 2 - s ^ 2 ≤ s ^ 2 / Real.cos θ ^ 2 - s ^ 2 := by linarith
        _ = s ^ 2 * ((1 - Real.cos θ ^ 2) / Real.cos θ ^ 2) := by field_simp [hcos_ne]
    have hz_mem : z ∈ S := by
      refine hball (Metric.mem_closedBall.mpr ?_)
      rw [dist_eq_norm, hzq_eq, norm_smul, Real.norm_of_nonneg (div_pos hL_pos hs_pos).le]
      calc (L / s) * ‖(y - x) - s • ξ‖
          ≤ (L / s) * (s * Real.tan θ) :=
            mul_le_mul_of_nonneg_left hperp_le (div_pos hL_pos hs_pos).le
        _ = L * (r / M) := by rw [htan]; field_simp [hs_pos.ne']
        _ ≤ M * (r / M) := mul_le_mul_of_nonneg_right hqM (by positivity)
        _ = r := by field_simp [hM_pos.ne']
    exact hcomb ▸ hconv hx hz_mem (by linarith) ht_pos.le (by ring)

end Metric

/-- Every bounded convex subset `Ω ⊆ EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) with nonempty interior
satisfies the interior cone condition. -/
theorem Convex.exists_hasInteriorConeCondition {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hconv : Convex ℝ Ω) (hbdd : Bornology.IsBounded Ω)
    (hint : (interior Ω).Nonempty) :
    ∃ R > 0, ∃ θ ∈ Set.Ioo 0 (Real.pi / 2), Metric.HasInteriorConeCondition R θ Ω := by
  obtain ⟨x₀, hx₀⟩ := hint
  obtain ⟨ε, hε, hball_ε⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  set ρ₀ := ε / 3
  have hρ₀ : 0 < ρ₀ := by positivity
  have hball_2ρ : Metric.closedBall x₀ (2 * ρ₀) ⊆ Ω := fun y hy ↦
    hball_ε (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hy).trans_lt (by dsimp [ρ₀]; linarith)))
  have hball_ρ : Metric.closedBall x₀ ρ₀ ⊆ Ω :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hball_2ρ
  have hx₀_mem : x₀ ∈ Ω := hball_ρ (Metric.mem_closedBall_self hρ₀.le)
  set D := max (Metric.diam Ω + ρ₀) (4 * ρ₀)
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  set θ := Real.arctan (ρ₀ / D)
  have hθ : θ ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨Real.arctan_pos.mpr (div_pos hρ₀ hD_pos), Real.arctan_lt_pi_div_two _⟩
  refine ⟨ρ₀, hρ₀, θ, hθ, hρ₀, hθ, fun x hx ↦ ?_⟩
  by_cases hclose : ‖x₀ - x‖ ≤ ρ₀
  · refine ⟨EuclideanSpace.single 0 1, by simp, fun y hy ↦ hball_2ρ ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖y - x₀‖
        = ‖(y - x) - (x₀ - x)‖ := by congr 1; abel
      _ ≤ ‖y - x‖ + ‖x₀ - x‖ := norm_sub_le _ _
      _ ≤ ρ₀ + ρ₀ := add_le_add hy.1 hclose
      _ = 2 * ρ₀ := (two_mul ρ₀).symm
  · have hgt : ρ₀ < ‖x₀ - x‖ := lt_of_not_ge hclose
    have hle_D : ‖x₀ - x‖ ≤ D := by
      rw [← dist_eq_norm]
      exact (Metric.dist_le_diam_of_mem hbdd hx₀_mem hx).trans
        ((le_add_of_nonneg_right hρ₀.le).trans (le_max_left _ _))
    obtain ⟨hξ, hcone⟩ :=
      Metric.euclideanCone_subset_of_convex_closedBall hconv hx hball_ρ hρ₀ hgt hle_D
    exact ⟨(‖x₀ - x‖)⁻¹ • (x₀ - x), hξ, hcone⟩

namespace Metric

/-- The unit hypercube `{x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc 0 1}` is compact. -/
theorem isCompact_Icc_pi (d : ℕ) :
    IsCompact {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1} := by
  have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := by
    rw [show {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} =
        ⋂ i : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Set.Icc (0 : ℝ) 1 by ext x; simp]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨Real.sqrt d, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun i _ ↦ (?_ : ‖x i‖ ^ 2 ≤ (1 : ℝ))).trans_eq
    (by simp))
  have hi := hx i; rw [Real.norm_of_nonneg hi.1]; nlinarith [hi.1, hi.2]

/-- The unit hypercube `{x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc 0 1}` is convex. -/
theorem convex_Icc_pi (d : ℕ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1} :=
  fun _ hx _ hy _ _ ha hb hab i ↦ convex_Icc (0 : ℝ) 1 (hx i) (hy i) ha hb hab

/-- The unit hypercube `{x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc 0 1}` has nonempty
interior. -/
theorem nonempty_interior_Icc_pi (d : ℕ) :
    (interior {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1}).Nonempty := by
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋂ i : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Set.Ioo (0 : ℝ) 1
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦
    isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hU_sub : U ⊆ {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} :=
    fun x hx i ↦ Set.Ioo_subset_Icc_self (by simpa using Set.mem_iInter.mp hx i)
  refine ⟨WithLp.toLp 2 (fun _ : Fin d ↦ (1 / 2 : ℝ)), interior_maximal hU_sub hU_open ?_⟩
  simp only [U, mem_iInter, mem_preimage]; intro i
  change (1 / 2 : ℝ) ∈ Set.Ioo 0 1; constructor <;> norm_num

/-- For `d ≥ 1`, the unit hypercube `[0, 1]^d` in `EuclideanSpace ℝ (Fin d)` satisfies the
interior cone condition. -/
theorem exists_hasInteriorConeCondition_Icc_pi (d : ℕ) [NeZero d] :
    ∃ R > 0, ∃ θ ∈ Set.Ioo 0 (Real.pi / 2),
      HasInteriorConeCondition R θ
        {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1} :=
  (convex_Icc_pi d).exists_hasInteriorConeCondition (isCompact_Icc_pi d).isBounded
    (nonempty_interior_Icc_pi d)

end Metric

/-- Invertible continuous linear equivalences on `EuclideanSpace ℝ (Fin d)` preserve existence of
an interior cone condition. -/
theorem ContinuousLinearEquiv.exists_hasInteriorConeCondition_image {d : ℕ} {R θ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Metric.HasInteriorConeCondition R θ Ω)
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ∃ R' > 0, ∃ θ' ∈ Set.Ioo 0 (Real.pi / 2), Metric.HasInteriorConeCondition R' θ' (L '' Ω) := by
  obtain ⟨hR, hθ, hcones⟩ := hΩ
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨x₁, hx₁⟩
  · exact ⟨R, hR, θ, hθ, hR, hθ, by simp⟩
  · obtain ⟨ξ₁, hξ₁, -⟩ := hcones x₁ hx₁
    let Lc : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := L
    let Lsymm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := L.symm
    have hL_pos : 0 < ‖Lc‖ := by
      have hne : L ξ₁ ≠ 0 := fun h0 ↦ by
        have : ξ₁ = 0 := L.injective (by simpa using h0); simp [this] at hξ₁
      have hle := Lc.le_opNorm ξ₁; rw [hξ₁, mul_one] at hle
      exact (norm_pos_iff.mpr hne).trans_le hle
    have hLsymm_pos : 0 < ‖Lsymm‖ := pos_of_mul_pos_left
      (zero_lt_one.trans_le (by simpa [Lsymm, hξ₁] using Lsymm.le_opNorm (L ξ₁))) (norm_nonneg _)
    have hcos_lt : Real.cos θ < 1 := by
      simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [hθ.2, Real.pi_pos]) hθ.1
    set ρ := (R / 4) * (1 - Real.cos θ); have hρ_pos : 0 < ρ := by positivity
    set R' := ρ / ‖Lsymm‖; have hR'_pos : 0 < R' := div_pos hρ_pos hLsymm_pos
    set M := (R / 2) * ‖Lc‖; have hM_pos : 0 < M := by positivity
    set θ' := Real.arctan (R' / M)
    have hθ' : θ' ∈ Set.Ioo 0 (Real.pi / 2) :=
      ⟨Real.arctan_pos.mpr (div_pos hR'_pos hM_pos), Real.arctan_lt_pi_div_two _⟩
    refine ⟨R', hR'_pos, θ', hθ', hR'_pos, hθ', ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨ξ, hξ, hcone_sub⟩ := hcones x hx
    let C := Metric.euclideanCone x ξ θ R
    have hS_conv : Convex ℝ (L '' C) :=
      (Metric.convex_euclideanCone x ξ hθ R).linear_image L.toLinearEquiv.toLinearMap
    have hLx_mem : L x ∈ L '' C := ⟨x, Metric.self_mem_euclideanCone x ξ θ hR.le, rfl⟩
    let p := x + (R / 2) • ξ
    have hball_S : Metric.closedBall (L p) R' ⊆ L '' C := fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      refine ⟨L.symm z, Metric.closedBall_subset_euclideanCone x hR hθ hξ ?_, L.apply_symm_apply z⟩
      rw [Metric.mem_closedBall, dist_eq_norm, show L.symm z - p = Lsymm (z - L p) by simp [Lsymm]]
      exact (Lsymm.le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans_eq (mul_div_cancel₀ ρ hLsymm_pos.ne'))
    have hLp_sub : L p - L x = (R / 2) • L ξ := by simp [p]
    have hR'_lt : R' < ‖L p - L x‖ := by
      have hLξ_ge : ‖Lsymm‖⁻¹ ≤ ‖L ξ‖ := (inv_le_iff_one_le_mul₀' hLsymm_pos).mpr
        (by simpa [Lsymm, hξ] using Lsymm.le_opNorm (L ξ))
      have hρ_lt : ρ < R / 2 := by
        have := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
        dsimp [ρ]; nlinarith
      rw [hLp_sub, norm_smul, Real.norm_of_nonneg (by positivity), show R' = ρ * ‖Lsymm‖⁻¹ from
        div_eq_mul_inv _ _]
      exact (mul_lt_mul_of_pos_right hρ_lt (inv_pos.mpr hLsymm_pos)).trans_le
        (mul_le_mul_of_nonneg_left hLξ_ge (by positivity))
    have hLp_le : ‖L p - L x‖ ≤ M := by
      rw [hLp_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hle := Lc.le_opNorm ξ; rw [hξ, mul_one] at hle
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    obtain ⟨hξ', hcone'⟩ :=
      Metric.euclideanCone_subset_of_convex_closedBall hS_conv hLx_mem hball_S hR'_pos hR'_lt hLp_le
    exact ⟨(‖L p - L x‖)⁻¹ • (L p - L x), hξ', hcone'.trans (Set.image_mono hcone_sub)⟩

namespace Metric

private lemma infinite_of_hasInteriorConeCondition {d : ℕ} [NeZero d] {R θ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasInteriorConeCondition R θ Ω)
    (hne : Ω.Nonempty) :
    Ω.Infinite := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ξ, hξ, hcone⟩ := hΩ.2.2 x hx
  obtain ⟨y₀, hy₀⟩ := nonempty_interior_euclideanCone x hΩ.1 hΩ.2.1 hξ
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy₀)
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
  let f : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦ y₀ + (ε / ((n : ℝ) + 2)) • e₀
  have hf_inj : Function.Injective f := fun n m hnm ↦ by
    have hcoord : f n 0 = f m 0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v 0) hnm
    have heval : ∀ k : ℕ, f k 0 = y₀ 0 + ε / ((k : ℝ) + 2) := fun k ↦ by simp [f, e₀]
    rw [heval n, heval m, add_left_cancel_iff] at hcoord
    have hpos_n : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hpos_m : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have := (div_eq_div_iff hpos_n.ne' hpos_m.ne').mp hcoord
    exact Nat.cast_injective (by nlinarith [hε] : (n : ℝ) = (m : ℝ))
  refine Set.infinite_of_injective_forall_mem hf_inj fun n ↦ hcone (hball ?_)
  rw [Metric.mem_ball, dist_eq_norm, show f n - y₀ = (ε / ((n : ℝ) + 2)) • e₀ by simp [f],
    norm_smul, Real.norm_of_nonneg (by positivity), show ‖e₀‖ = 1 by simp [e₀], mul_one]
  exact div_lt_self hε (by linarith : (1 : ℝ) < (n : ℝ) + 2)

/-- No nonempty finite subset of `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) satisfies the interior cone
condition. -/
theorem not_hasInteriorConeCondition_of_finite {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hne : Ω.Nonempty) (hfin : Ω.Finite) (R θ : ℝ) :
    ¬ HasInteriorConeCondition R θ Ω :=
  fun h ↦ infinite_of_hasInteriorConeCondition h hne hfin

/-- Negative witness: the two-point discrete set `{0, EuclideanSpace.single 0 1}` in
`EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) fails `HasInteriorConeCondition` for all `R, θ`. -/
theorem not_hasInteriorConeCondition_pair (d : ℕ) [NeZero d] (R θ : ℝ) :
    ¬ HasInteriorConeCondition R θ
        ({0, EuclideanSpace.single 0 1} : Set (EuclideanSpace ℝ (Fin d))) :=
  not_hasInteriorConeCondition_of_finite (Set.insert_nonempty _ _)
    ((Set.finite_singleton _).insert _) R θ

/-- On any nonempty bounded domain `Ω ⊆ EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) satisfying the
interior cone condition, every finite nonempty node family `x : ι → EuclideanSpace ℝ (Fin d)` has
strictly positive fill distance `0 < fillDistance (Set.range x) Ω`. -/
theorem fillDistance_pos_of_hasInteriorConeCondition {d : ℕ} [NeZero d] {R θ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasInteriorConeCondition R θ Ω)
    (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty) {ι : Type*} [Finite ι] [Nonempty ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    0 < fillDistance (Set.range x) Ω := by
  obtain ⟨y, hyΩ, hyX⟩ :=
    (infinite_of_hasInteriorConeCondition hΩ hne).exists_notMem_finite (Set.finite_range x)
  exact (((Set.finite_range x).isClosed.notMem_iff_infDist_pos (Set.range_nonempty x)).mp
    hyX).trans_le (le_fillDistance_of_mem hbdd hyΩ)

end Metric

/-! ### 3. Reference Cone Polynomial Gradient Bound and Local Polynomial Reproduction -/

namespace RadialBasis

private lemma analyticOnNhd_of_mem_euclideanPolySubspace {d deg : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ euclideanPolySubspace d deg) :
    AnalyticOnNhd ℝ p Set.univ := by
  rw [euclideanPolySubspace_def] at hp
  induction hp using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨α, rfl⟩ := hu
    dsimp only
    rw [show euclideanMonomial d α.val =
        fun x : EuclideanSpace ℝ (Fin d) ↦
          ∏ j ∈ Finset.univ, (EuclideanSpace.proj (𝕜 := ℝ) j x) ^ (α.val j) by
      ext x; rw [euclideanMonomial_def]; rfl]
    exact Finset.analyticOnNhd_fun_prod Finset.univ fun j _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) j).analyticOnNhd Set.univ).pow (α.val j)
  | zero => exact analyticOnNhd_const
  | add u v _ _ hu hv => exact hu.add hv
  | smul c u _ hu => exact analyticOnNhd_const.mul hu

private lemma eq_zero_of_eqOn_zero_euclideanPolySubspace {d deg : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : (interior K).Nonempty)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ euclideanPolySubspace d deg)
    (hzero : ∀ x ∈ K, p x = 0) :
    p = 0 := by
  obtain ⟨x₀, hx₀⟩ := hK
  exact (analyticOnNhd_of_mem_euclideanPolySubspace hp).eq_of_eventuallyEq analyticOnNhd_const
    (Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hx₀) fun x hx ↦ hzero x hx)

private lemma supNormOn_eq_norm_continuousMap_compact {E : Type*} [TopologicalSpace E]
    {K : Set E} [CompactSpace K] (hK : K.Nonempty) {g : E → ℝ} (f : C(K, ℝ))
    (hg : ∀ x : K, g x.val = f x) :
    Shepard.supNormOn K g = ‖f‖ := by
  have : Nonempty K := hK.to_subtype
  refine le_antisymm ?_ ?_
  · rw [Shepard.supNormOn_def]
    refine csSup_le (hK.image _) ?_
    rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [hg ⟨x, hx⟩]
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f ⟨x, hx⟩
  · refine (ContinuousMap.norm_le f (Shepard.supNormOn_nonneg K g)).mpr fun x ↦ ?_
    have hbdd : BddAbove ((fun y ↦ |g y|) '' K) := by
      refine ⟨‖f‖, ?_⟩
      rintro _ ⟨y, hy, rfl⟩; dsimp only; rw [hg ⟨y, hy⟩]
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f ⟨y, hy⟩
    simpa [hg x, Real.norm_eq_abs] using Shepard.abs_le_supNormOn hbdd x.property

/-- **Reference cone polynomial gradient bound**: for `d ≥ 1`, `deg : ℕ`, and `θ ∈ (0, π / 2)`,
there exists `M > 0` such that every `q ∈ euclideanPolySubspace d deg` satisfies
`‖fderiv ℝ q u‖ ≤ M * Shepard.supNormOn (Metric.euclideanCone 0 (EuclideanSpace.single 0 1) θ 1) q`
for all `u ∈ Metric.closedBall 0 2`. -/
theorem exists_fderiv_norm_le_supNormOn_referenceCone (d : ℕ) [NeZero d] (deg : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    ∃ M > 0, ∀ q ∈ euclideanPolySubspace d deg,
      ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2,
        ‖fderiv ℝ q u‖ ≤
          M * Shepard.supNormOn (Metric.euclideanCone 0 (EuclideanSpace.single 0 1) θ 1) q := by
  let CHat : Set (EuclideanSpace ℝ (Fin d)) :=
    Metric.euclideanCone 0 (EuclideanSpace.single 0 1) θ 1
  let B2 : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 2
  have _ : CompactSpace CHat :=
    isCompact_iff_compactSpace.mp (Metric.isCompact_euclideanCone 0 _ θ 1)
  have _ : CompactSpace B2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hCHat_ne : CHat.Nonempty := ⟨0, Metric.self_mem_euclideanCone 0 _ θ zero_le_one⟩
  have hCHat_int : (interior CHat).Nonempty :=
    Metric.nonempty_interior_euclideanCone 0 zero_lt_one hθ (by simp)
  let P := euclideanPolySubspace d deg
  let e : (MvPolynomial.PrincipalLattice d deg → ℝ) ≃ₗ[ℝ] P :=
    (euclideanPolyBasis d deg).equivFun.symm
  have hdiff : ∀ p : P, Differentiable ℝ p.val ∧ Continuous (fun x ↦ fderiv ℝ p.val x) := fun p ↦ by
    have hcd : ContDiff ℝ (1 : ℕ∞) p.val :=
        contDiff_of_mem_euclideanPolySubspace p.property (1 : ℕ∞)
    exact ⟨hcd.differentiable (by decide), hcd.continuous_fderiv (by decide)⟩
  let ιVal : (MvPolynomial.PrincipalLattice d deg → ℝ) →ₗ[ℝ] C(CHat, ℝ) :=
    { toFun := fun v ↦ ⟨fun x ↦ (e v).val x.val, (hdiff
        (e v)).1.continuous.comp continuous_subtypeVal⟩
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  let ιGrad :
      (MvPolynomial.PrincipalLattice d deg → ℝ) →ₗ[ℝ]
        C(B2, EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    { toFun := fun v ↦
        ⟨fun x ↦ fderiv ℝ (e v).val x.val, (hdiff (e v)).2.comp continuous_subtypeVal⟩
      map_add' := fun v₁ v₂ ↦ by
        ext x w
        simp only [ContinuousMap.coe_mk, add_apply, add_apply, map_add,
          Submodule.coe_add]
        rw [fderiv_add ((hdiff (e v₁)).1 x.val) ((hdiff (e v₂)).1 x.val), add_apply]
      map_smul' := fun c v ↦ by
        ext x w
        simp only [ContinuousMap.coe_mk, smul_apply, smul_apply, map_smul,
          Submodule.coe_smul, RingHom.id_apply]
        rw [fderiv_const_smul ((hdiff (e v)).1 x.val), smul_apply] }
  have hιVal_inj : Function.Injective ιVal := fun v₁ v₂ hv ↦ e.injective <| sub_eq_zero.mp <|
    Subtype.ext <| eq_zero_of_eqOn_zero_euclideanPolySubspace hCHat_int (e v₁ -
        e v₂).property fun x hx ↦
      sub_eq_zero.mpr (DFunLike.congr_fun hv ⟨x, hx⟩)
  obtain ⟨c, _, hc_anti⟩ := ιVal.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hιVal_inj)
  obtain ⟨M₀, hM₀_pos, hM₀_bound⟩ := ιGrad.toContinuousLinearMap.bound
  let M : ℝ := max (M₀ * (c : ℝ)) 1
  refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun q hq u hu ↦ ?_⟩
  let v := e.symm ⟨q, hq⟩
  have hev : e v = ⟨q, hq⟩ := e.apply_symm_apply ⟨q, hq⟩
  have hgrad_le : ‖fderiv ℝ q u‖ ≤ ‖ιGrad v‖ := by
    simpa [ιGrad, hev] using ContinuousMap.norm_coe_le_norm (ιGrad v) ⟨u, hu⟩
  have hval_ge : ‖v‖ ≤ (c : ℝ) * ‖ιVal v‖ := by
    simpa [dist_zero_right, map_zero] using hc_anti.le_mul_dist v 0
  have hval_eq : ‖ιVal v‖ = Shepard.supNormOn CHat q :=
    (supNormOn_eq_norm_continuousMap_compact hCHat_ne (ιVal v) fun x ↦ by simp [ιVal, hev]).symm
  calc ‖fderiv ℝ q u‖
      ≤ ‖ιGrad v‖ := hgrad_le
    _ ≤ M₀ * ‖v‖ := hM₀_bound v
    _ ≤ M₀ * ((c : ℝ) * ‖ιVal v‖) := mul_le_mul_of_nonneg_left hval_ge hM₀_pos.le
    _ = (M₀ * (c : ℝ)) * Shepard.supNormOn CHat q := by rw [hval_eq]; ring
    _ ≤ M * Shepard.supNormOn CHat q :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Shepard.supNormOn_nonneg _ _)

private lemma fderiv_norm_le_supNormOn_euclideanCone {d deg : ℕ} [NeZero d] {θ M : ℝ}
    (hM_nonneg : 0 ≤ M)
    (hM_ref : ∀ q ∈ euclideanPolySubspace d deg,
      ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2,
        ‖fderiv ℝ q u‖ ≤
          M * Shepard.supNormOn (Metric.euclideanCone 0 (EuclideanSpace.single 0 1) θ 1) q)
    (z : EuclideanSpace ℝ (Fin d)) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ = 1)
    {r : ℝ} (hr : 0 < r) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ euclideanPolySubspace d deg)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ Metric.closedBall z (2 * r)) :
    ‖fderiv ℝ p w‖ ≤ (M / r) * Shepard.supNormOn (Metric.euclideanCone z ξ θ r) p := by
  let Q := Metric.coneAxisIsometry 0 ξ
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ p (r • Q u + z)
  have hq_mem : q ∈ euclideanPolySubspace d deg :=
    comp_linearMap_add_mem_euclideanPolySubspace hp (r • Q.toLinearEquiv.toLinearMap) z
  let A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    r⁻¹ • Q.symm.toLinearIsometry.toContinuousLinearMap
  have hA_norm : ‖A‖ ≤ r⁻¹ :=
    A.opNorm_le_bound (inv_nonneg.mpr hr.le) fun v ↦ by
      simp [A, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ A y - A z
  have hgy : ∀ y, g y = r⁻¹ • Q.symm (y - z) := fun y ↦ by simp [g, A, map_sub, smul_sub]
  have hp_eq : p = q ∘ g := by
    ext y
    simp only [Function.comp_apply, q, hgy y, map_smul, Q.apply_symm_apply, smul_smul,
      mul_inv_cancel₀ hr.ne', one_smul, sub_add_cancel]
  have hq_diff : DifferentiableAt ℝ q (g w) :=
    ((contDiff_of_mem_euclideanPolySubspace hq_mem (1 : ℕ∞)).differentiable (by decide)) (g w)
  have hfderiv : fderiv ℝ p w = (fderiv ℝ q (g w)).comp A := by
    conv_lhs => rw [hp_eq]
    exact (hq_diff.hasFDerivAt.comp w ((A.hasFDerivAt (x := w)).sub_const (A z))).fderiv
  have hgw_mem : g w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right, hgy w, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le), Q.symm.norm_map]
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    exact (mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hr.le)).trans_eq (by field_simp [hr.ne'])
  have hsup_eq : Shepard.supNormOn (Metric.euclideanCone 0 (EuclideanSpace.single 0 1) θ 1) q =
      Shepard.supNormOn (Metric.euclideanCone z ξ θ r) p := by
    rw [← Metric.image_euclideanCone_coneAxisIsometry z 0 hξ θ hr, Shepard.supNormOn_def,
      Shepard.supNormOn_def, Set.image_image]
    congr 1; ext u; dsimp only [Q, q]; simp [add_comm]
  calc ‖fderiv ℝ p w‖
      = ‖(fderiv ℝ q (g w)).comp A‖ := by rw [hfderiv]
    _ ≤ ‖fderiv ℝ q (g w)‖ * ‖A‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (M * Shepard.supNormOn (Metric.euclideanCone 0 (EuclideanSpace.single 0 1) θ 1) q) *
          r⁻¹ :=
        mul_le_mul (hM_ref q hq_mem (g w) hgw_mem) hA_norm (norm_nonneg _)
          (mul_nonneg hM_nonneg (Shepard.supNormOn_nonneg _ _))
    _ = (M / r) * Shepard.supNormOn (Metric.euclideanCone z ξ θ r) p := by
        rw [hsup_eq, div_eq_mul_inv]; ring

/-- **Domain-Uniform Local Polynomial Reproduction on Bounded Interior-Cone Domains**: for `d ≥ 1`,
`deg : ℕ`, `0 < R`, and `θ ∈ (0, π / 2)`, there exist constants `h₀ > 0` and `C₂ > 0` depending
only on `(d, deg, R, θ)` such that for every bounded domain `Ω ⊆ EuclideanSpace ℝ (Fin d)`
satisfying `Metric.HasInteriorConeCondition R θ Ω`, every finite nonempty node family `x` with
`Metric.fillDistance (Set.range x) Ω ≤ h₀`, and every `z ∈ Ω`, there exist weights `u : ι → ℝ`
reproducing `euclideanPolySubspace d deg` at `z` with `∑ j, |u j| ≤ 2` and active nodes in
`Metric.ball z (C₂ * Metric.fillDistance (Set.range x) Ω)`. -/
theorem exists_localPolyReproduction_uniform_of_interiorCone (d : ℕ) [NeZero d] (deg : ℕ)
    {R θ : ℝ} (hR : 0 < R) (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    ∃ h₀ > 0, ∃ C₂ > 0,
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin d))},
        Metric.HasInteriorConeCondition R θ Ω →
        Bornology.IsBounded Ω →
        ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → EuclideanSpace ℝ (Fin d)),
          Metric.fillDistance (Set.range x) Ω ≤ h₀ →
          ∀ z ∈ Ω, ∃ u : ι → ℝ,
            (∀ p ∈ euclideanPolySubspace d deg, ∑ j, u j * p (x j) = p z) ∧
            (∑ j, |u j| ≤ 2) ∧
            (∀ j, u j ≠ 0 → x j ∈ Metric.ball z (C₂ * Metric.fillDistance (Set.range x) Ω)) := by
  obtain ⟨M, hM_pos, hM_ref⟩ := exists_fderiv_norm_le_supNormOn_referenceCone d deg hθ
  let C₀ : ℝ := max (2 * M) 1
  have hC₀_ge_one : 1 ≤ C₀ := le_max_right _ _
  have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le hC₀_ge_one
  have hMC₀ : M / C₀ ≤ 1 / 2 := by
    rw [div_le_iff₀ hC₀_pos]; linarith [le_max_left (2 * M) 1]
  let h₀ : ℝ := R / C₀
  let C₂ : ℝ := 2 * C₀ + 1
  refine ⟨h₀, div_pos hR hC₀_pos, C₂, by positivity, ?_⟩
  intro Ω hΩ hbdd ι _ _ x hh_le z hz
  classical
  set h := Metric.fillDistance (Set.range x) Ω
  have hh_pos : 0 < h := Metric.fillDistance_pos_of_hasInteriorConeCondition hΩ hbdd ⟨z, hz⟩ x
  set r := C₀ * h
  have hr_pos : 0 < r := mul_pos hC₀_pos hh_pos
  have hr_le_R : r ≤ R :=
    (mul_le_mul_of_nonneg_left hh_le hC₀_pos.le).trans_eq (mul_div_cancel₀ R hC₀_pos.ne')
  have hh_le_r : h ≤ r := by
    simpa using mul_le_mul_of_nonneg_right hC₀_ge_one hh_pos.le
  obtain ⟨ξ, hξ, hcone_R⟩ := hΩ.2.2 z hz
  let K := Metric.euclideanCone z ξ θ r
  have hK_sub_Ω : K ⊆ Ω := (Metric.euclideanCone_mono_radius z ξ θ hr_le_R).trans hcone_R
  have hz_mem_K : z ∈ K := Metric.self_mem_euclideanCone z ξ θ hr_pos.le
  have hK_ne : K.Nonempty := ⟨z, hz_mem_K⟩
  have hK_comp : IsCompact K := Metric.isCompact_euclideanCone z ξ θ r
  have hexists_near : ∀ w ∈ Ω, ∃ j : ι, ‖x j - w‖ ≤ h := fun w hw ↦ by
    obtain ⟨_, ⟨j, rfl⟩, hy_dist⟩ :=
      (Set.finite_range x).isCompact.exists_infDist_eq_dist (Set.range_nonempty x) w
    refine ⟨j, ?_⟩
    rw [norm_sub_rev, ← dist_eq_norm, ← hy_dist]
    exact Metric.le_fillDistance_of_mem hbdd hw
  let S : Finset ι := Finset.univ.filter fun j : ι ↦ ‖x j - z‖ ≤ 2 * r
  have hS_ne : S.Nonempty := by
    obtain ⟨j₀, hj₀⟩ := hexists_near z hz
    exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, by linarith⟩⟩
  have _ : Nonempty S := hS_ne.to_subtype
  have hnorm_K : (euclideanPolySubspace d deg).IsNormingOn K (fun j : S ↦ x j.val) 2 := by
    refine ⟨by norm_num, fun p hp ↦ ?_⟩
    have hp_cont : Continuous p := continuous_of_mem_euclideanPolySubspace hp
    have hbdd_K : BddAbove ((fun y ↦ |p y|) '' K) := (hK_comp.image hp_cont.abs).bddAbove
    refine ⟨hbdd_K, ?_⟩
    obtain ⟨wstar, hwstar_K, hwstar_max⟩ :=
      hK_comp.exists_isMaxOn hK_ne hp_cont.abs.continuousOn
    have hsup_eq : Shepard.supNormOn K p = |p wstar| := by
      refine le_antisymm ?_ (Shepard.abs_le_supNormOn hbdd_K hwstar_K)
      rw [Shepard.supNormOn_def]
      refine csSup_le (hK_ne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩; exact hwstar_max hy
    obtain ⟨jstar, hjstar_dist⟩ := hexists_near wstar (hK_sub_Ω hwstar_K)
    have hwstar_ball : wstar ∈ Metric.closedBall z (2 * r) := by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hwstar_K.1.trans (by linarith)
    have hjstar_norm : ‖x jstar - z‖ ≤ 2 * r := by
      calc ‖x jstar - z‖
          = ‖(x jstar - wstar) + (wstar - z)‖ := by congr 1; abel
        _ ≤ ‖x jstar - wstar‖ + ‖wstar - z‖ := norm_add_le _ _
        _ ≤ h + r := add_le_add hjstar_dist hwstar_K.1
        _ ≤ 2 * r := by linarith
    let jS : S := ⟨jstar, Finset.mem_filter.mpr ⟨Finset.mem_univ jstar, hjstar_norm⟩⟩
    have hjstar_ball : x jstar ∈ Metric.closedBall z (2 * r) := by
      rwa [Metric.mem_closedBall, dist_eq_norm]
    have hp_diff : ∀ y ∈ Metric.closedBall z (2 * r), DifferentiableAt ℝ p y := fun y _ ↦
      ((contDiff_of_mem_euclideanPolySubspace hp (1 : ℕ∞)).differentiable (by decide)) y
    have hmvt : ‖p wstar - p (x jstar)‖ ≤
        ((M / r) * Shepard.supNormOn K p) * ‖wstar - x jstar‖ :=
      (convex_closedBall z (2 * r)).norm_image_sub_le_of_norm_fderiv_le hp_diff
        (fun w hw ↦ fderiv_norm_le_supNormOn_euclideanCone hM_pos.le hM_ref z hξ hr_pos hp hw)
        hjstar_ball hwstar_ball
    rw [Real.norm_eq_abs, norm_sub_rev] at hmvt
    have hdiff_le : |p wstar - p (x jstar)| ≤ (1 / 2) * Shepard.supNormOn K p := by
      calc |p wstar - p (x jstar)|
          ≤ ((M / r) * Shepard.supNormOn K p) * ‖x jstar - wstar‖ := hmvt
        _ ≤ ((M / r) * Shepard.supNormOn K p) * h :=
            mul_le_mul_of_nonneg_left hjstar_dist
              (mul_nonneg (div_nonneg hM_pos.le hr_pos.le) (Shepard.supNormOn_nonneg _ _))
        _ = (M / C₀) * Shepard.supNormOn K p := by dsimp [r]; field_simp [hC₀_pos.ne', hh_pos.ne']
        _ ≤ (1 / 2) * Shepard.supNormOn K p :=
            mul_le_mul_of_nonneg_right hMC₀ (Shepard.supNormOn_nonneg _ _)
    have hsup_le_node : Shepard.supNormOn K p ≤ 2 * |p (x jstar)| := by
      have htri : |p wstar| ≤ |p (x jstar)| + |p wstar - p (x jstar)| := by
        simpa using abs_add_le (p (x jstar)) (p wstar - p (x jstar))
      rw [← hsup_eq] at htri; linarith
    have hnode_le : |p (x jstar)| ≤ sSup (Set.range fun j : S ↦ |p (x j.val)|) :=
      le_csSup (Set.finite_range _).bddAbove ⟨jS, rfl⟩
    exact hsup_le_node.trans (mul_le_mul_of_nonneg_left hnode_le (by norm_num))
  obtain ⟨uS, huS_repro, huS_l1⟩ :=
    Submodule.exists_reproducing_weights_of_isNormingOn hnorm_K hz_mem_K
  let u : ι → ℝ := fun j ↦ if hj : j ∈ S then uS ⟨j, hj⟩ else 0
  have hsum_S : ∀ F : S → ℝ,
      (∑ j : ι, if hj : j ∈ S then F ⟨j, hj⟩ else 0) = ∑ j : S, F j := fun F ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
    have h2 : ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ S),
        (if hj : j ∈ S then F ⟨j, hj⟩ else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
    rw [h2, add_zero]
    refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun j _ ↦ ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.property⟩, Subtype.ext rfl⟩)
      (fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2])
  refine ⟨u, fun p hp ↦ ?_, ?_, fun j huj ↦ ?_⟩
  · calc ∑ j : ι, u j * p (x j)
        = ∑ j : ι, if hj : j ∈ S then uS ⟨j, hj⟩ * p (x j) else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by dsimp [u]; split_ifs <;> simp
      _ = ∑ j : S, uS j * p (x j.val) := hsum_S fun j ↦ uS j * p (x j.val)
      _ = p z := huS_repro p hp
  · have hl1 : (∑ j : ι, |u j|) = ∑ j : S, |uS j| := by
      calc ∑ j : ι, |u j|
          = ∑ j : ι, if hj : j ∈ S then |uS ⟨j, hj⟩| else 0 :=
            Finset.sum_congr rfl fun j _ ↦ by dsimp [u]; split_ifs <;> simp
        _ = ∑ j : S, |uS j| := hsum_S fun j ↦ |uS j|
    exact hl1.trans_le huS_l1
  · have hjS : j ∈ S := by by_contra hnot; exact huj (by simp [u, hnot])
    have hj_le : ‖x j - z‖ ≤ 2 * r := (Finset.mem_filter.mp hjS).2
    rw [Metric.mem_ball, dist_eq_norm]; dsimp [C₂, r]; linarith

/-- **Local Polynomial Reproduction on Bounded Interior-Cone Domains**: for `d ≥ 1`, `deg : ℕ`,
and any bounded domain `Ω ⊆ EuclideanSpace ℝ (Fin d)` satisfying
`Metric.HasInteriorConeCondition R θ Ω`, there exist `h₀ > 0`, `C₁ > 0` (with `C₁ = 2`), and
`C₂ > 0` depending only on `(d, deg, R, θ)` such that for every finite nonempty node family
`x : ι → EuclideanSpace ℝ (Fin d)` with `Metric.fillDistance (Set.range x) Ω ≤ h₀` and every
`z ∈ Ω`, there exists `u : ι → ℝ` reproducing `euclideanPolySubspace d deg` at `z` with
`∑ j, |u j| ≤ C₁` and `x j ∈ Metric.ball z (C₂ * Metric.fillDistance (Set.range x) Ω)` whenever
`u j ≠ 0`. -/
theorem exists_localPolyReproduction_of_interiorCone {d : ℕ} [NeZero d] (deg : ℕ) {R θ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Metric.HasInteriorConeCondition R θ Ω)
    (hbdd : Bornology.IsBounded Ω) :
    ∃ h₀ > 0, ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → EuclideanSpace ℝ (Fin d)),
        Metric.fillDistance (Set.range x) Ω ≤ h₀ →
        ∀ z ∈ Ω, ∃ u : ι → ℝ,
          (∀ p ∈ euclideanPolySubspace d deg, ∑ j, u j * p (x j) = p z) ∧
          (∑ j, |u j| ≤ C₁) ∧
          (∀ j, u j ≠ 0 → x j ∈ Metric.ball z (C₂ * Metric.fillDistance (Set.range x) Ω)) := by
  obtain ⟨h₀, hh₀, C₂, hC₂, huni⟩ :=
    exists_localPolyReproduction_uniform_of_interiorCone d deg hΩ.1 hΩ.2.1
  exact ⟨h₀, hh₀, 2, by norm_num, C₂, hC₂, fun x hh z hz ↦ huni hΩ hbdd x hh z hz⟩

end RadialBasis
