/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannCollision

import PaperLib.Analysis.Real.CauchyFunctional
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear

/-!
# Pointwise and Almost-Everywhere Elastic Collision Invariants (Arkeryd–Cercignani)

This module develops pointwise and almost-everywhere elastic collision invariants on velocity space
$\mathbb{R}^d$, their identification with the $(d + 2)$-dimensional subspace of mass-momentum-energy
quadratics $v \mapsto a + \langle b, v \rangle + c \lVert v \rVert^2$, low-dimensional degeneracy
for $d \le 1$, separation witnesses, and the Arkeryd–Cercignani classification theorem in both the
measurable pointwise setting and the locally integrable almost-everywhere setting for $d \ge 2$.

## Main declarations

* `PaperLib.Analysis.PDE.IsCollisionInvariant`,
  `PaperLib.Analysis.PDE.isCollisionInvariant_iff`: pointwise elastic collision invariance
  $\varphi(v') + \varphi(v_*') = \varphi(v) + \varphi(v_*)$ for all $v, v_* \in \mathbb{R}^d$ and
  unit deflection vectors $\omega \in \mathbb{S}^{d-1}$.
* `PaperLib.Analysis.PDE.IsAeCollisionInvariant`,
  `PaperLib.Analysis.PDE.isAeCollisionInvariant_iff`: almost-everywhere elastic collision
  invariance with respect to
  $(\mathrm{vol} \otimes \mathrm{vol}) \otimes \sigma_{\mathbb{S}^{d-1}}$.
* `PaperLib.Analysis.PDE.InCollisionInvariantSpan`,
  `PaperLib.Analysis.PDE.inCollisionInvariantSpan_iff`,
  `PaperLib.Analysis.PDE.inCollisionInvariantSpan_iff_mem_span`: membership in the
  $(d + 2)$-dimensional span of $1$, the coordinate functionals $v \mapsto v_i$, and kinetic energy
  $\lVert v \rVert^2$.
* `PaperLib.Analysis.PDE.isCollisionInvariant_of_le_one`,
  `PaperLib.Analysis.PDE.isCollisionInvariant_one_add_norm_sq`,
  `PaperLib.Analysis.PDE.not_isCollisionInvariant_norm_pow_four`: low-dimensional universality for
  $d \le 1$, non-vacuity, and quartic separation for $d \ge 2$.
* `PaperLib.Analysis.PDE.isCollisionInvariant_iff_exists_quadratic`,
  `PaperLib.Analysis.PDE.isCollisionInvariant_iff_exists_quadratic_of_continuous`: pointwise
  Arkeryd–Cercignani classification for measurable (and continuous) collision invariants in
  dimension $d \ge 2$.
* `PaperLib.Analysis.PDE.isAeCollisionInvariant_iff_ae_eq_quadratic`: almost-everywhere
  Arkeryd–Cercignani classification for locally integrable functions in dimension $d \ge 2$ via
  smooth mollification and closedness of the finite-dimensional quadratic subspace in
  $L^1_{\mathrm{loc}}$.
-/

public section

open Filter MeasureTheory Metric Set
open scoped Convolution ENNReal RealInnerProductSpace Topology

namespace PaperLib.Analysis.PDE

/-! ### Section 1: Collision Invariants, Linear Span, and Witnesses -/

section Definitions

variable {d : ℕ}

/-- A velocity observable $\varphi : \mathbb{R}^d \to \mathbb{R}$ is a pointwise elastic collision
invariant if $\varphi(v') + \varphi(v_*') = \varphi(v) + \varphi(v_*)$ for all pre-collisional
velocities $v, v_* \in \mathbb{R}^d$ and every unit deflection vector $\omega \in \mathbb{R}^d$
with $\lVert \omega \rVert = 1$. -/
def IsCollisionInvariant (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ v vStar ω : EuclideanSpace ℝ (Fin d), ‖ω‖ = 1 →
    φ (elasticPostVel v vStar ω) + φ (elasticPostVelStar v vStar ω) = φ v + φ vStar

/-- Unfolding lemma for `IsCollisionInvariant`. -/
@[grind =]
lemma isCollisionInvariant_iff {φ : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsCollisionInvariant φ ↔
      ∀ v vStar ω : EuclideanSpace ℝ (Fin d), ‖ω‖ = 1 →
        φ (elasticPostVel v vStar ω) + φ (elasticPostVelStar v vStar ω) = φ v + φ vStar :=
  Iff.rfl

/-- Applying pointwise collision invariance to a concrete triple $(v, v_*, \omega)$ with
$\lVert \omega \rVert = 1$. -/
lemma IsCollisionInvariant.apply {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsCollisionInvariant φ) (v vStar : EuclideanSpace ℝ (Fin d))
    {ω : EuclideanSpace ℝ (Fin d)} (hω : ‖ω‖ = 1) :
    φ (elasticPostVel v vStar ω) + φ (elasticPostVelStar v vStar ω) = φ v + φ vStar :=
  hφ v vStar ω hω

/-- A velocity observable $\varphi : \mathbb{R}^d \to \mathbb{R}$ is an almost-everywhere elastic
collision invariant if $\varphi(v') + \varphi(v_*') = \varphi(v) + \varphi(v_*)$ holds almost
everywhere with respect to $(\mathrm{vol} \otimes \mathrm{vol}) \otimes \sigma_{\mathbb{S}^{d-1}}$.
-/
def IsAeCollisionInvariant (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
    φ (elasticPostVel q.1.1 q.1.2 q.2) + φ (elasticPostVelStar q.1.1 q.1.2 q.2) =
      φ q.1.1 + φ q.1.2

/-- Unfolding lemma for `IsAeCollisionInvariant`. -/
@[grind =]
lemma isAeCollisionInvariant_iff {φ : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsAeCollisionInvariant φ ↔
      ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
        φ (elasticPostVel q.1.1 q.1.2 q.2) + φ (elasticPostVelStar q.1.1 q.1.2 q.2) =
          φ q.1.1 + φ q.1.2 :=
  Iff.rfl

/-- A function $\varphi : \mathbb{R}^d \to \mathbb{R}$ lies in the collision-invariant quadratic
span if $\varphi(v) = a + \langle b, v \rangle + c \lVert v \rVert^2$ for some $a, c \in \mathbb{R}$
and $b \in \mathbb{R}^d$. -/
def InCollisionInvariantSpan (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ (a : ℝ) (b : EuclideanSpace ℝ (Fin d)) (c : ℝ),
    φ = fun v ↦ a + inner ℝ b v + c * ‖v‖ ^ 2

/-- Unfolding lemma for `InCollisionInvariantSpan`. -/
@[grind =]
lemma inCollisionInvariantSpan_iff {φ : EuclideanSpace ℝ (Fin d) → ℝ} :
    InCollisionInvariantSpan φ ↔
      ∃ (a : ℝ) (b : EuclideanSpace ℝ (Fin d)) (c : ℝ),
        φ = fun v ↦ a + inner ℝ b v + c * ‖v‖ ^ 2 :=
  Iff.rfl

end Definitions

section Helpers

private lemma inner_eq_sum_mul {d : ℕ} (b v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ b v = ∑ i : Fin d, b i * v i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]

private lemma continuous_elasticPostVel {α : Type*} [TopologicalSpace α] {d : ℕ}
    {f₁ f₂ f₃ : α → EuclideanSpace ℝ (Fin d)} (h₁ : Continuous f₁) (h₂ : Continuous f₂)
    (h₃ : Continuous f₃) : Continuous (fun a ↦ elasticPostVel (f₁ a) (f₂ a) (f₃ a)) :=
  h₁.sub ((Continuous.inner (𝕜 := ℝ) (h₁.sub h₂) h₃).smul h₃)

private lemma continuous_elasticPostVelStar {α : Type*} [TopologicalSpace α] {d : ℕ}
    {f₁ f₂ f₃ : α → EuclideanSpace ℝ (Fin d)} (h₁ : Continuous f₁) (h₂ : Continuous f₂)
    (h₃ : Continuous f₃) : Continuous (fun a ↦ elasticPostVelStar (f₁ a) (f₂ a) (f₃ a)) :=
  h₂.add ((Continuous.inner (𝕜 := ℝ) (h₁.sub h₂) h₃).smul h₃)

private lemma norm_inv_smul_eq_one {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma ae_prod_sphere_norm_eq_one (d : ℕ) :
    ∀ᵐ q ∂(((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
      (volume : Measure (EuclideanSpace ℝ (Fin d)))).prod (sphereSurfaceMeasure d)), ‖q.2‖ = 1 := by
  rw [ae_iff, show {q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) | ¬‖q.2‖ = 1} =
      Set.univ ×ˢ {ω : EuclideanSpace ℝ (Fin d) | ‖ω‖ ≠ 1} by ext q; simp,
    Measure.prod_prod, show (sphereSurfaceMeasure d) {ω | ‖ω‖ ≠ 1} = 0 from
      ae_iff.mp (ae_norm_eq_one_sphereSurfaceMeasure (d := d)), mul_zero]

private lemma measurableSet_collision_ne {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : Measurable ψ) :
    MeasurableSet {q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) |
      ψ (elasticPostVel q.1.1 q.1.2 q.2) + ψ (elasticPostVelStar q.1.1 q.1.2 q.2) ≠
        ψ q.1.1 + ψ q.1.2} := by
  let Q₀ := (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)
  have h1 : Continuous (fun q : Q₀ ↦ q.1.1) := continuous_fst.fst
  have h2 : Continuous (fun q : Q₀ ↦ q.1.2) := continuous_fst.snd
  have h3 : Continuous (fun q : Q₀ ↦ q.2) := continuous_snd
  exact (measurableSet_eq_fun
    ((hψ.comp (continuous_elasticPostVel h1 h2 h3).measurable).add
      (hψ.comp (continuous_elasticPostVelStar h1 h2 h3).measurable))
    ((hψ.comp h1.measurable).add (hψ.comp h2.measurable))).compl

end Helpers

section BasicClosure

variable {d : ℕ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Pointwise equality preserves `IsCollisionInvariant`. -/
lemma IsCollisionInvariant.congr (hφ : IsCollisionInvariant φ) (h : ∀ v, φ v = ψ v) :
    IsCollisionInvariant ψ := fun v vStar ω hω ↦ by simp only [← h]; exact hφ v vStar ω hω

/-- Constant functions are pointwise collision invariants. -/
lemma isCollisionInvariant_const (a : ℝ) :
    IsCollisionInvariant (fun _ : EuclideanSpace ℝ (Fin d) ↦ a) := fun _ _ _ _ ↦ rfl

/-- Linear momentum functionals $v \mapsto \langle b, v \rangle$ are pointwise collision
invariants. -/
lemma isCollisionInvariant_inner (b : EuclideanSpace ℝ (Fin d)) :
    IsCollisionInvariant (fun v ↦ inner ℝ b v) := fun v vStar _ _ ↦ by
  rw [← inner_add_right, ← inner_add_right, elasticPostVel_add_elasticPostVelStar]

/-- Coordinate projections $v \mapsto v_i$ are pointwise collision invariants. -/
lemma isCollisionInvariant_coord (i : Fin d) :
    IsCollisionInvariant (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) := by
  rw [show (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) =
    fun v ↦ inner ℝ (EuclideanSpace.single i (1 : ℝ)) v from
    funext fun v ↦ by simp [EuclideanSpace.inner_single_left]]
  exact isCollisionInvariant_inner _

/-- Kinetic energy $v \mapsto \lVert v \rVert^2$ is a pointwise collision invariant. -/
lemma isCollisionInvariant_norm_sq :
    IsCollisionInvariant (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2) := fun v vStar _ hω ↦
  norm_sq_elasticPostVel_add_norm_sq v vStar hω

/-- Pointwise collision invariants are closed under scalar multiplication. -/
lemma IsCollisionInvariant.const_smul (hφ : IsCollisionInvariant φ) (c : ℝ) :
    IsCollisionInvariant (fun v ↦ c * φ v) :=
  fun v vStar ω hω ↦ by linear_combination c * hφ v vStar ω hω

/-- Pointwise collision invariants are closed under negation. -/
lemma IsCollisionInvariant.neg (hφ : IsCollisionInvariant φ) :
    IsCollisionInvariant (fun v ↦ -φ v) :=
  fun v vStar ω hω ↦ by linear_combination -hφ v vStar ω hω

/-- Pointwise collision invariants are closed under addition. -/
lemma IsCollisionInvariant.add (hφ : IsCollisionInvariant φ) (hψ : IsCollisionInvariant ψ) :
    IsCollisionInvariant (fun v ↦ φ v + ψ v) :=
  fun v vStar ω hω ↦ by linear_combination hφ v vStar ω hω + hψ v vStar ω hω

/-- Pointwise collision invariants are closed under subtraction. -/
lemma IsCollisionInvariant.sub (hφ : IsCollisionInvariant φ) (hψ : IsCollisionInvariant ψ) :
    IsCollisionInvariant (fun v ↦ φ v - ψ v) :=
  fun v vStar ω hω ↦ by linear_combination hφ v vStar ω hω - hψ v vStar ω hω

/-- Every quadratic mass-momentum-energy combination $v \mapsto a + \langle b, v \rangle +
c \lVert v \rVert^2$ is a pointwise collision invariant. -/
lemma isCollisionInvariant_quadratic (a : ℝ) (b : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    IsCollisionInvariant (fun v ↦ a + inner ℝ b v + c * ‖v‖ ^ 2) :=
  ((isCollisionInvariant_const a).add (isCollisionInvariant_inner b)).add
    (isCollisionInvariant_norm_sq.const_smul c)

/-- Every function in `InCollisionInvariantSpan` is a pointwise collision invariant. -/
lemma InCollisionInvariantSpan.isCollisionInvariant (hφ : InCollisionInvariantSpan φ) :
    IsCollisionInvariant φ := by
  rcases hφ with ⟨a, b, c, rfl⟩; exact isCollisionInvariant_quadratic a b c

/-- Every function in `InCollisionInvariantSpan` is continuous. -/
lemma InCollisionInvariantSpan.continuous (hφ : InCollisionInvariantSpan φ) : Continuous φ := by
  rcases hφ with ⟨a, b, c, rfl⟩
  exact (continuous_const.add (continuous_const.inner continuous_id)).add
    (continuous_const.mul (continuous_norm.pow 2))

/-- Every function in `InCollisionInvariantSpan` is Borel measurable. -/
lemma InCollisionInvariantSpan.measurable (hφ : InCollisionInvariantSpan φ) : Measurable φ :=
  hφ.continuous.measurable

/-- Every function in `InCollisionInvariantSpan` is locally integrable with respect to Lebesgue
measure. -/
lemma InCollisionInvariantSpan.locallyIntegrable (hφ : InCollisionInvariantSpan φ) :
    LocallyIntegrable φ volume := hφ.continuous.locallyIntegrable

/-- Membership in `InCollisionInvariantSpan` coincides with membership in the $\mathbb{R}$-linear
span of the constant function $1$, the kinetic energy $\lVert v \rVert^2$, and the coordinate
functionals $v \mapsto v_i$. -/
theorem inCollisionInvariantSpan_iff_mem_span (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    InCollisionInvariantSpan φ ↔
      φ ∈ Submodule.span ℝ
        (Set.insert (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
          (Set.insert (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2)
            (Set.range fun i (v : EuclideanSpace ℝ (Fin d)) ↦ v i))) := by
  let S : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
    Set.insert (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
      (Set.insert (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2)
        (Set.range fun i (v : EuclideanSpace ℝ (Fin d)) ↦ v i))
  change InCollisionInvariantSpan φ ↔ φ ∈ Submodule.span ℝ S
  constructor
  · rintro ⟨a, b, c, rfl⟩
    have h1 : (fun _ : EuclideanSpace ℝ (Fin d) ↦ a) ∈ Submodule.span ℝ S := by
      rw [show (fun _ : EuclideanSpace ℝ (Fin d) ↦ a) =
          a • (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) from funext fun _ ↦ by simp]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
    have h2 : (fun v : EuclideanSpace ℝ (Fin d) ↦ inner ℝ b v) ∈ Submodule.span ℝ S := by
      rw [show (fun v : EuclideanSpace ℝ (Fin d) ↦ inner ℝ b v) =
          ∑ i : Fin d, b i • (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) from
          funext fun v ↦ by simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            inner_eq_sum_mul]]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))
    have h3 : (fun v : EuclideanSpace ℝ (Fin d) ↦ c * ‖v‖ ^ 2) ∈ Submodule.span ℝ S := by
      rw [show (fun v : EuclideanSpace ℝ (Fin d) ↦ c * ‖v‖ ^ 2) =
          c • (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2) from funext fun _ ↦ by simp]
      exact Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    exact Submodule.add_mem _ (Submodule.add_mem _ h1 h2) h3
  · intro hφ
    let Q : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) :=
      { carrier := {g | InCollisionInvariantSpan g}
        add_mem' := by
          rintro f g ⟨a₁, b₁, c₁, rfl⟩ ⟨a₂, b₂, c₂, rfl⟩
          exact ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂,
            funext fun v ↦ by rw [Pi.add_apply, inner_add_left]; ring⟩
        zero_mem' := ⟨0, 0, 0, funext fun _ ↦ by simp⟩
        smul_mem' := by
          rintro r f ⟨a, b, c, rfl⟩
          exact ⟨r * a, r • b, r * c, funext fun v ↦ by
            rw [Pi.smul_apply, smul_eq_mul, inner_smul_left, conj_trivial]; ring⟩ }
    have hle : Submodule.span ℝ S ≤ Q := Submodule.span_le.mpr (by
      rintro g (rfl | rfl | ⟨i, rfl⟩)
      · exact ⟨1, 0, 0, funext fun _ ↦ by simp⟩
      · exact ⟨0, 0, 1, funext fun _ ↦ by simp⟩
      · exact ⟨0, EuclideanSpace.single i (1 : ℝ), 0,
          funext fun v ↦ by simp [EuclideanSpace.inner_single_left]⟩)
    exact hle hφ

/-- Every pointwise collision invariant is an almost-everywhere collision invariant. -/
lemma IsCollisionInvariant.isAeCollisionInvariant (hφ : IsCollisionInvariant φ) :
    IsAeCollisionInvariant φ := by
  filter_upwards [ae_prod_sphere_norm_eq_one d] with q hq
  exact hφ q.1.1 q.1.2 q.2 hq

/-- Almost-everywhere collision invariants are closed under scalar multiplication. -/
lemma IsAeCollisionInvariant.const_smul (hφ : IsAeCollisionInvariant φ) (c : ℝ) :
    IsAeCollisionInvariant (fun v ↦ c * φ v) := by
  filter_upwards [hφ] with q hq; linear_combination c * hq

/-- Almost-everywhere collision invariants are closed under negation. -/
lemma IsAeCollisionInvariant.neg (hφ : IsAeCollisionInvariant φ) :
    IsAeCollisionInvariant (fun v ↦ -φ v) := by
  filter_upwards [hφ] with q hq; linear_combination -hq

/-- Almost-everywhere collision invariants are closed under addition. -/
lemma IsAeCollisionInvariant.add (hφ : IsAeCollisionInvariant φ)
    (hψ : IsAeCollisionInvariant ψ) : IsAeCollisionInvariant (fun v ↦ φ v + ψ v) := by
  filter_upwards [hφ, hψ] with q hq1 hq2; linear_combination hq1 + hq2

/-- Almost-everywhere collision invariants are closed under subtraction. -/
lemma IsAeCollisionInvariant.sub (hφ : IsAeCollisionInvariant φ)
    (hψ : IsAeCollisionInvariant ψ) : IsAeCollisionInvariant (fun v ↦ φ v - ψ v) := by
  filter_upwards [hφ, hψ] with q hq1 hq2; linear_combination hq1 - hq2

/-- Every quadratic combination $v \mapsto a + \langle b, v \rangle + c \lVert v \rVert^2$ is an
almost-everywhere collision invariant. -/
lemma isAeCollisionInvariant_quadratic (a : ℝ) (b : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    IsAeCollisionInvariant (fun v ↦ a + inner ℝ b v + c * ‖v‖ ^ 2) :=
  (isCollisionInvariant_quadratic a b c).isAeCollisionInvariant

/-- Almost-everywhere collision invariance is invariant under Lebesgue almost-everywhere equality.
-/
theorem isAeCollisionInvariant_congr_ae (h : φ =ᵐ[volume] ψ) :
    IsAeCollisionInvariant φ ↔ IsAeCollisionInvariant ψ := by
  have haux : ∀ {f g : EuclideanSpace ℝ (Fin d) → ℝ}, f =ᵐ[volume] g →
      IsAeCollisionInvariant f → IsAeCollisionInvariant g := by
    intro f g hfg hf
    obtain ⟨N, hsubN, hNmeas, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hfg)
    let μ : Measure ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d)) := (volume.prod volume).prod (sphereSurfaceMeasure d)
    have hfst : ∀ᵐ q ∂μ, q.1.1 ∉ N := by
      rw [ae_iff, show {q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) | ¬q.1.1 ∉ N} =
          (N ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) ×ˢ Set.univ by ext q; simp,
        Measure.prod_prod, Measure.prod_prod, hN0, zero_mul, zero_mul]
    have hsnd : ∀ᵐ q ∂μ, q.1.2 ∉ N := by
      rw [ae_iff, show {q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) | ¬q.1.2 ∉ N} =
          ((Set.univ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ N) ×ˢ Set.univ by ext q; simp,
        Measure.prod_prod, Measure.prod_prod, hN0, mul_zero, zero_mul]
    let bad : Set ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d)) :=
      {q | ‖q.2‖ = 1 ∧ (elasticPostVel q.1.1 q.1.2 q.2 ∈ N ∨
        elasticPostVelStar q.1.1 q.1.2 q.2 ∈ N)}
    have hbad_meas : MeasurableSet bad :=
      ((continuous_norm.measurable.comp measurable_snd) (measurableSet_singleton 1)).inter
        (((continuous_elasticPostVel continuous_fst.fst continuous_fst.snd
            continuous_snd).measurable hNmeas).union
          ((continuous_elasticPostVelStar continuous_fst.fst continuous_fst.snd
            continuous_snd).measurable hNmeas))
    have hbad_zero : μ bad = 0 := by
      rw [Measure.prod_apply_symm hbad_meas]
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := d)] with ω hω
      rw [Pi.zero_apply]
      have hmp : (volume.prod volume)
          ((elasticCollisionEquiv ω hω) ⁻¹' (N ×ˢ Set.univ ∪ Set.univ ×ˢ N)) =
          (volume.prod volume) (N ×ˢ Set.univ ∪ Set.univ ×ˢ N) :=
        (measurePreserving_elasticCollisionEquiv ω hω).measure_preimage
          ((hNmeas.prod MeasurableSet.univ).union
            (MeasurableSet.univ.prod hNmeas)).nullMeasurableSet
      rw [show (fun p ↦ (p, ω)) ⁻¹' bad =
        (elasticCollisionEquiv ω hω) ⁻¹' (N ×ˢ Set.univ ∪ Set.univ ×ˢ N) by
        ext p; simp [bad, elasticCollisionEquiv_apply, hω], hmp]
      exact measure_union_null (by rw [Measure.prod_prod, hN0, zero_mul])
        (by rw [Measure.prod_prod, hN0, mul_zero])
    have hpost : ∀ᵐ q ∂μ, q ∉ bad := ae_iff.mpr (by simpa [Set.compl_def] using hbad_zero)
    filter_upwards [hf, hfst, hsnd, hpost, ae_prod_sphere_norm_eq_one d] with q hfq h1 h2 hqbad hω
    have heq : ∀ x, x ∉ N → f x = g x := fun x hx ↦ by by_contra hne; exact hx (hsubN hne)
    rw [← heq _ (fun hm ↦ hqbad ⟨hω, Or.inl hm⟩), ← heq _ (fun hm ↦ hqbad ⟨hω, Or.inr hm⟩),
      ← heq _ h1, ← heq _ h2]
    exact hfq
  exact ⟨haux h, haux h.symm⟩

/-- Uniqueness of quadratic coefficients on any non-empty open ball around the origin in dimension
$d \ge 1$. -/
theorem eq_quadratic_of_eqOn_ball {d : ℕ} (hd : 1 ≤ d) {a₁ a₂ c₁ c₂ : ℝ}
    {b₁ b₂ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (h : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      a₁ + inner ℝ b₁ v + c₁ * ‖v‖ ^ 2 = a₂ + inner ℝ b₂ v + c₂ * ‖v‖ ^ 2) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have ha : a₁ = a₂ := by simpa using h 0 (Metric.mem_ball_self hr)
  subst ha
  have hhalf_pos : 0 < r / 2 := half_pos hr
  have hmem : ∀ i : Fin d, EuclideanSpace.single i (r / 2) ∈
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r := fun i ↦ by
    simp only [Metric.mem_ball, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_pos hhalf_pos]; linarith
  have hb : b₁ = b₂ := by
    ext i; let e := EuclideanSpace.single i (r / 2)
    have hpos := h e (hmem i)
    have hneg := h (-e) (by simpa only [Metric.mem_ball, dist_zero_right, norm_neg] using hmem i)
    simp only [inner_neg_right, norm_neg] at hneg
    have hsub : inner ℝ b₁ e = inner ℝ b₂ e := by linarith
    simp only [e, EuclideanSpace.inner_single_right, conj_trivial] at hsub
    exact mul_left_cancel₀ hhalf_pos.ne' (by linarith)
  subst hb; refine ⟨rfl, rfl, ?_⟩
  let e₀ := EuclideanSpace.single (⟨0, hd⟩ : Fin d) (r / 2); have hc := h e₀ (hmem ⟨0, hd⟩)
  have hnorm_ne : ‖e₀‖ ^ 2 ≠ 0 := by
    simp only [e₀, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hhalf_pos]; positivity
  exact mul_right_cancel₀ hnorm_ne (by linarith)

end BasicClosure

section Witnesses

/-- In velocity dimensions $d \le 1$, every function $\varphi : \mathbb{R}^d \to \mathbb{R}$ is a
pointwise collision invariant, because every 1-dimensional elastic collision merely swaps $(v, v_*)$
and in dimension $0$ there are no unit vectors. -/
theorem isCollisionInvariant_of_le_one {d : ℕ} (hd : d ≤ 1)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : IsCollisionInvariant φ := fun v vStar ω hω ↦ by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
  · simp [Subsingleton.elim ω 0] at hω
  · have hinner_eq : inner ℝ (v - vStar) ω • ω = v - vStar := by
      ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
      have hω0 : ω 0 * ω 0 = 1 := by
        have hsq : ‖ω‖ ^ 2 = 1 := by rw [hω, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at hsq
        simp only [Fin.sum_univ_one, Fin.isValue, Real.norm_eq_abs, sq_abs] at hsq
        linarith [sq (ω 0)]
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Fin.sum_univ_one, Fin.isValue, PiLp.sub_apply]
      linear_combination (v 0 - vStar 0) * hω0
    rw [elasticPostVel_apply, elasticPostVelStar_apply, hinner_eq, sub_sub_cancel, add_sub_cancel,
      add_comm]

/-- Positive non-vacuity witness: $v \mapsto 1 + \lVert v \rVert^2$ is a pointwise collision
invariant in every dimension $d$. -/
theorem isCollisionInvariant_one_add_norm_sq (d : ℕ) :
    IsCollisionInvariant (fun v : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖v‖ ^ 2) :=
  (isCollisionInvariant_const 1).add isCollisionInvariant_norm_sq

/-- Non-vacuity witness for `IsCollisionInvariant` with nonzero value at the origin. -/
theorem exists_isCollisionInvariant (d : ℕ) :
    ∃ φ : {φ : EuclideanSpace ℝ (Fin d) → ℝ // φ 0 ≠ 0}, IsCollisionInvariant φ.val :=
  ⟨⟨fun v ↦ 1 + ‖v‖ ^ 2, by simp⟩, isCollisionInvariant_one_add_norm_sq d⟩

/-- Positive non-vacuity witness for `IsAeCollisionInvariant`: $v \mapsto 1 + \lVert v \rVert^2$
is an almost-everywhere collision invariant in every dimension $d$. -/
theorem isAeCollisionInvariant_one_add_norm_sq (d : ℕ) :
    IsAeCollisionInvariant (fun v : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖v‖ ^ 2) :=
  (isCollisionInvariant_one_add_norm_sq d).isAeCollisionInvariant

/-- Sharpness and separation witness for $d \ge 2$: $v \mapsto \lVert v \rVert^4$ is not a
pointwise elastic collision invariant when $d \ge 2$. -/
theorem not_isCollisionInvariant_norm_pow_four {d : ℕ} (hd : 2 ≤ d) :
    ¬ IsCollisionInvariant (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 4) := by
  intro hinv
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have h10 : inner ℝ e₁ e₀ = 0 := by
    rw [real_inner_comm]; simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have hv' : elasticPostVel e₀ e₁ e₀ = 0 := by
    rw [elasticPostVel_apply, inner_sub_left, real_inner_self_eq_norm_sq, he₀, one_pow, h10,
      sub_zero, one_smul, sub_self]
  have hvStar' : elasticPostVelStar e₀ e₁ e₀ = e₁ + e₀ := by
    rw [elasticPostVelStar_apply, inner_sub_left, real_inner_self_eq_norm_sq, he₀, one_pow, h10,
      sub_zero, one_smul]
  have hnorm_sum : ‖e₁ + e₀‖ ^ 2 = 2 := by rw [norm_add_sq_real, he₁, he₀, h10]; norm_num
  have hval := hinv e₀ e₁ e₀ he₀
  dsimp only at hval
  rw [hv', hvStar', norm_zero, zero_pow (by norm_num), zero_add,
    show ‖e₁ + e₀‖ ^ 4 = (‖e₁ + e₀‖ ^ 2) ^ 2 by ring, hnorm_sum, he₀, he₁] at hval
  norm_num at hval

/-- Non-tautology witness: for every $d \ge 2$, there exists a continuous function failing
`IsCollisionInvariant`. -/
theorem exists_not_isCollisionInvariant {d : ℕ} (hd : 2 ≤ d) :
    ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ, ¬ IsCollisionInvariant φ :=
  ⟨fun v ↦ ‖v‖ ^ 4, not_isCollisionInvariant_norm_pow_four hd⟩

end Witnesses

/-! ### Section 2: Pointwise Arkeryd–Cercignani Classification (`2 ≤ d`) -/

section PointwiseArkerydCercignani

private lemma exists_unit_orthogonal {d : ℕ} (hd : 2 ≤ d)
    (e : EuclideanSpace ℝ (Fin d)) (he : ‖e‖ = 1) :
    ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧ inner ℝ e u = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let w : EuclideanSpace ℝ (Fin d) := e₀ - inner ℝ e₀ e • e
  by_cases hw : w = 0
  · have he₀_eq : e₀ = inner ℝ e₀ e • e := sub_eq_zero.mp hw
    have hcoeff : inner ℝ e₀ e ≠ 0 := fun h0 ↦ by
      have : e₀ = 0 := by rw [he₀_eq, h0, zero_smul]
      simp [this] at he₀
    refine ⟨e₁, by simp [e₁], (mul_eq_zero.mp ?_).resolve_left hcoeff⟩
    calc inner ℝ e₀ e * inner ℝ e e₁ = inner ℝ (inner ℝ e₀ e • e) e₁ := by
          rw [inner_smul_left, conj_trivial]
      _ = inner ℝ e₀ e₁ := by rw [← he₀_eq]
      _ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  · refine ⟨‖w‖⁻¹ • w, norm_inv_smul_eq_one hw, ?_⟩
    rw [inner_smul_right, real_inner_comm]
    have hwe : inner ℝ w e = 0 := by
      dsimp [w]; rw [inner_sub_left, inner_smul_left, conj_trivial,
        real_inner_self_eq_norm_sq, he, one_pow, mul_one, sub_self]
    rw [hwe, mul_zero]

private lemma orthog_additive_of_isCollisionInvariant {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsCollisionInvariant φ) :
    ∀ x y : EuclideanSpace ℝ (Fin d), inner ℝ x y = 0 →
      (φ (x + y) - φ 0) = (φ x - φ 0) + (φ y - φ 0) := by
  intro x y hxy
  by_cases hy : y = 0
  · subst hy; simp
  · let ω := ‖y‖⁻¹ • y
    have hinner : inner ℝ (x + y) ω = ‖y‖ := by
      dsimp [ω]; rw [inner_add_left, inner_smul_right, inner_smul_right, hxy, mul_zero, zero_add,
        real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hy)]
    have hsmul : inner ℝ (x + y - 0) ω • ω = y := by
      rw [sub_zero, hinner]; dsimp [ω]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), one_smul]
    have hcol := hφ (x + y) 0 ω (norm_inv_smul_eq_one hy)
    rw [elasticPostVel_apply, elasticPostVelStar_apply, hsmul, add_sub_cancel_right, zero_add]
      at hcol
    linarith

private lemma even_orthog_additive_radial {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (heven : ∀ x, f (-x) = f x)
    (horth : ∀ x y : EuclideanSpace ℝ (Fin d), inner ℝ x y = 0 → f (x + y) = f x + f y)
    {x y : EuclideanSpace ℝ (Fin d)} (hnorm : ‖x‖ = ‖y‖) : f x = f y := by
  let u := (1 / 2 : ℝ) • (x + y); let v := (1 / 2 : ℝ) • (x - y)
  have huv : inner ℝ u v = 0 := by
    dsimp [u, v]
    rw [inner_smul_left, inner_smul_right, conj_trivial, inner_add_left, inner_sub_right,
      inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm y x, hnorm]; ring
  have hx : u + v = x := by
    ext i; simp only [u, v, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  have hy : u + (-v) = y := by
    ext i; simp only [u, v, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul]; ring
  calc f x = f (u + v) := by rw [hx]
    _ = f u + f v := horth u v huv
    _ = f u + f (-v) := by rw [heven v]
    _ = f (u + (-v)) := (horth u (-v) (by rw [inner_neg_right, huv, neg_zero])).symm
    _ = f y := by rw [hy]

private lemma even_orthog_additive_eq_mul_norm_sq {d : ℕ} (hd : 2 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    (heven : ∀ x, f (-x) = f x)
    (horth : ∀ x y : EuclideanSpace ℝ (Fin d), inner ℝ x y = 0 → f (x + y) = f x + f y) :
    ∃ c : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), f x = c * ‖x‖ ^ 2 := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have h01 : inner ℝ e₀ e₁ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  let g0 : ℝ → ℝ := fun t ↦ f (Real.sqrt t • e₀)
  have hg0_add : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → g0 (s + t) = g0 s + g0 t := fun {s t} hs ht ↦ by
    dsimp [g0]
    have horth_st : inner ℝ (Real.sqrt s • e₀) (Real.sqrt t • e₁) = 0 := by
      rw [inner_smul_left, inner_smul_right, conj_trivial, h01, mul_zero, mul_zero]
    have hnorm_st : ‖Real.sqrt (s + t) • e₀‖ = ‖Real.sqrt s • e₀ + Real.sqrt t • e₁‖ := by
      have hsq1 : ‖Real.sqrt (s + t) • e₀‖ ^ 2 = s + t := by
        rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (add_nonneg hs ht)]
      have hsq2 : ‖Real.sqrt s • e₀ + Real.sqrt t • e₁‖ ^ 2 = s + t := by
        rw [norm_add_sq_real, horth_st, norm_smul, norm_smul, he₀, he₁, mul_one, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hs, Real.sq_sqrt ht]; ring
      nlinarith [norm_nonneg (Real.sqrt (s + t) • e₀),
        norm_nonneg (Real.sqrt s • e₀ + Real.sqrt t • e₁)]
    have hrad_t := even_orthog_additive_radial heven horth
      (x := Real.sqrt t • e₁) (y := Real.sqrt t • e₀) (by rw [norm_smul, norm_smul, he₁, he₀])
    rw [even_orthog_additive_radial heven horth hnorm_st, horth _ _ horth_st, hrad_t]
  let gFun : ℝ → ℝ := fun t ↦ if 0 ≤ t then g0 t else -g0 (-t)
  have hf0 : f 0 = 0 := by have h0 := horth 0 0 (inner_zero_left 0); rw [add_zero] at h0; linarith
  have hgFun_neg : ∀ t : ℝ, gFun (-t) = -gFun t := fun t ↦ by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · simp [gFun, show 0 ≤ -t by linarith, show ¬ 0 ≤ t by linarith]
    · simp [gFun, g0, hf0]
    · simp [gFun, ht.le, show ¬ 0 ≤ -t by linarith]
  have hnonneg : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → gFun (a + b) = gFun a + gFun b :=
    fun {a b} ha hb ↦ by simp only [gFun, ha, hb, add_nonneg ha hb, ↓reduceIte]; exact hg0_add ha hb
  have hmixed : ∀ {a b : ℝ}, 0 ≤ a → b < 0 → gFun (a + b) = gFun a + gFun b :=
    fun {a b} ha hb ↦ by
      by_cases hab : 0 ≤ a + b
      · have h1 := hnonneg hab (by linarith : 0 ≤ -b)
        rw [show (a + b) + -b = a by ring, hgFun_neg] at h1; linarith
      · have h1 := hnonneg ha (by linarith : 0 ≤ -(a + b))
        rw [show a + -(a + b) = -b by ring, hgFun_neg, hgFun_neg] at h1; linarith
  let g : ℝ →+ ℝ :=
    { toFun := gFun, map_zero' := by simp [gFun, g0, hf0]
      map_add' := fun x y ↦ by
        rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
        · exact hnonneg hx hy
        · exact hmixed hx hy
        · rw [add_comm, hmixed hy hx, add_comm]
        · have h1 := hnonneg (by linarith : 0 ≤ -x) (by linarith : 0 ≤ -y)
          rw [show -x + -y = -(x + y) by ring, hgFun_neg, hgFun_neg, hgFun_neg] at h1; linarith }
  refine ⟨g 1, fun x ↦ ?_⟩
  have hfx : f x = g (‖x‖ ^ 2) := by
    change f x = gFun (‖x‖ ^ 2); simp only [gFun, sq_nonneg, ↓reduceIte]
    exact even_orthog_additive_radial heven horth (by
      rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sqrt_sq (norm_nonneg x)])
  rw [hfx, Real.eq_mul_one_of_measurable
    ((hf.comp (Real.continuous_sqrt.smul continuous_const).measurable).ite measurableSet_Ici
      ((hf.comp (Real.continuous_sqrt.smul continuous_const).measurable).comp
        measurable_neg).neg) (‖x‖ ^ 2)]

private lemma odd_orthog_additive_is_add {d : ℕ} (hd : 2 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hodd : ∀ x, f (-x) = -f x)
    (horth : ∀ x y : EuclideanSpace ℝ (Fin d), inner ℝ x y = 0 → f (x + y) = f x + f y) :
    ∀ x y : EuclideanSpace ℝ (Fin d), f (x + y) = f x + f y := by
  have hf0 : f 0 = 0 := by have h := horth 0 0 (inner_zero_left 0); rw [add_zero] at h; linarith
  have hf_two : ∀ w : EuclideanSpace ℝ (Fin d), f ((2 : ℝ) • w) = 2 * f w := fun w ↦ by
    by_cases hw : w = 0
    · subst hw; simp [hf0]
    · let u := ‖w‖⁻¹ • w
      obtain ⟨e, he, heu⟩ := exists_unit_orthogonal hd u (norm_inv_smul_eq_one hw)
      have hew : inner ℝ e w = 0 := by
        rw [show w = ‖w‖ • u from by
          dsimp [u]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), one_smul],
          inner_smul_right, real_inner_comm, heu, mul_zero]
      have hwe : inner ℝ w e = 0 := by rw [real_inner_comm, hew]
      have hv12 : inner ℝ (‖w‖ • e + w) (-(‖w‖ • e) + w) = 0 := by
        rw [inner_add_left, inner_add_right, inner_add_right, inner_neg_right, inner_neg_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, conj_trivial,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he, one_pow, hew, hwe]; ring
      rw [← show (‖w‖ • e + w) + (-(‖w‖ • e) + w) = (2 : ℝ) • w from by rw [two_smul]; abel,
        horth _ _ hv12,
        horth (‖w‖ • e) w (by rw [inner_smul_left, conj_trivial, hew, mul_zero]),
        horth (-(‖w‖ • e)) w
          (by rw [inner_neg_left, inner_smul_left, conj_trivial, hew, mul_zero, neg_zero]),
        hodd (‖w‖ • e)]; ring
  have hline_sub : ∀ e : EuclideanSpace ℝ (Fin d), ‖e‖ = 1 →
      ∀ a b : ℝ, 0 < a → 0 < b → f ((a - b) • e) = f (a • e) - f (b • e) := by
    intro e he a b ha hb
    obtain ⟨u, hu, heu⟩ := exists_unit_orthogonal hd e he
    have hue : inner ℝ u e = 0 := by rw [real_inner_comm, heu]
    let t := Real.sqrt (a * b)
    have hv12 : inner ℝ (a • e + t • u) ((-b) • e + t • u) = 0 := by
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
        real_inner_self_eq_norm_sq, he, hu, one_pow, heu, hue, mul_zero, mul_one, add_zero,
        zero_add]; linear_combination Real.sq_sqrt (mul_pos ha hb).le
    have hsum : (a • e + t • u) + ((-b) • e + t • u) = (a - b) • e + (2 : ℝ) • (t • u) := by
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hleft := hsum ▸ horth (a • e + t • u) ((-b) • e + t • u) hv12
    rw [horth ((a - b) • e) ((2 : ℝ) • (t • u)) (by
        rw [inner_smul_left, inner_smul_right, inner_smul_right, conj_trivial, heu, mul_zero,
          mul_zero, mul_zero]),
      horth (a • e) (t • u) (by rw [inner_smul_left, inner_smul_right, conj_trivial, heu,
        mul_zero, mul_zero]),
      horth ((-b) • e) (t • u) (by rw [inner_smul_left, inner_smul_right, conj_trivial, heu,
        mul_zero, mul_zero]),
      neg_smul, hodd (b • e), hf_two (t • u)] at hleft
    linarith
  have hline_add : ∀ e : EuclideanSpace ℝ (Fin d), ‖e‖ = 1 →
      ∀ s t : ℝ, f ((s + t) • e) = f (s • e) + f (t • e) := by
    intro e he s t
    have hpos : ∀ {a b : ℝ}, 0 < a → 0 < b → f ((a + b) • e) = f (a • e) + f (b • e) :=
      fun {a b} ha hb ↦ by
        have h1 := hline_sub e he (a + b) b (add_pos ha hb) hb
        rw [add_sub_cancel_right] at h1; linarith
    rcases lt_trichotomy s 0 with hs | rfl | hs <;> rcases lt_trichotomy t 0 with ht | rfl | ht
    · have h1 := hpos (by linarith : 0 < -s) (by linarith : 0 < -t)
      rw [show (-s + -t) • e = -((s + t) • e) by rw [← neg_add, neg_smul],
        neg_smul, neg_smul, hodd, hodd, hodd] at h1; linarith
    · simp [hf0]
    · have h1 := hline_sub e he t (-s) ht (by linarith : 0 < -s)
      rw [show t - -s = s + t by ring, neg_smul, hodd] at h1; linarith
    · simp [hf0]
    · simp [hf0]
    · simp [hf0]
    · have h1 := hline_sub e he s (-t) hs (by linarith : 0 < -t)
      rw [show s - -t = s + t by ring, neg_smul, hodd] at h1; linarith
    · simp [hf0]
    · exact hpos hs ht
  intro x y
  by_cases hx : x = 0
  · subst hx; simp [hf0]
  · let e := ‖x‖⁻¹ • x; have he : ‖e‖ = 1 := norm_inv_smul_eq_one hx
    have hx_eq : x = ‖x‖ • e := by
      dsimp [e]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
    let yPar := inner ℝ y e • e; let yPerp := y - yPar
    have hinner_ey : inner ℝ e yPerp = 0 := by
      dsimp [yPerp, yPar]; rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he,
        one_pow, mul_one, real_inner_comm y e, sub_self]
    have h1 := horth (x + yPar) yPerp (by
      rw [hx_eq]; dsimp [yPar]; rw [← add_smul, inner_smul_left, conj_trivial, hinner_ey, mul_zero])
    have h2 := horth yPar yPerp (by
      dsimp [yPar]; rw [inner_smul_left, conj_trivial, hinner_ey, mul_zero])
    have h3 : f (x + yPar) = f x + f yPar := by
      rw [hx_eq]; dsimp [yPar]; rw [← add_smul]; exact hline_add e he ‖x‖ (inner ℝ y e)
    rw [show (x + yPar) + yPerp = x + y by dsimp [yPerp]; abel] at h1
    rw [show yPar + yPerp = y by dsimp [yPerp]; abel] at h2; linarith

private lemma odd_orthog_additive_eq_inner {d : ℕ} (hd : 2 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    (hodd : ∀ x, f (-x) = -f x)
    (horth : ∀ x y : EuclideanSpace ℝ (Fin d), inner ℝ x y = 0 → f (x + y) = f x + f y) :
    ∃ b : EuclideanSpace ℝ (Fin d), ∀ x : EuclideanSpace ℝ (Fin d), f x = inner ℝ b x := by
  have hadd := odd_orthog_additive_is_add hd hodd horth
  have hf0 : f 0 = 0 := by have h := hadd 0 0; rw [add_zero] at h; linarith
  have hcoord : ∀ (i : Fin d) (t : ℝ), f (t • EuclideanSpace.single i (1 : ℝ)) =
      f (EuclideanSpace.single i (1 : ℝ)) * t := fun i t ↦ by
    let φi : ℝ →+ ℝ :=
      { toFun := fun s ↦ f (s • EuclideanSpace.single i (1 : ℝ))
        map_zero' := by simp [hf0]
        map_add' := fun s₁ s₂ ↦ by rw [add_smul]; exact hadd _ _ }
    simpa [φi] using Real.eq_mul_one_of_measurable (f := φi)
      (hf.comp (continuous_id.smul continuous_const).measurable) t
  let b := ∑ i : Fin d, f (EuclideanSpace.single i (1 : ℝ)) • EuclideanSpace.single i (1 : ℝ)
  refine ⟨b, fun x ↦ ?_⟩
  have hx_sum : x = ∑ i : Fin d, x i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hmap_sum : ∀ (s : Finset (Fin d)) (g : Fin d → EuclideanSpace ℝ (Fin d)),
      f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := fun s g ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp [hf0]
    | @insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, hadd, ih]
  calc f x = f (∑ i : Fin d, x i • EuclideanSpace.single i (1 : ℝ)) := by rw [← hx_sum]
    _ = ∑ i : Fin d, f (x i • EuclideanSpace.single i (1 : ℝ)) := hmap_sum Finset.univ _
    _ = ∑ i : Fin d, f (EuclideanSpace.single i (1 : ℝ)) * x i :=
        Finset.sum_congr rfl fun i _ ↦ hcoord i (x i)
    _ = inner ℝ b x := by
        dsimp [b]; rw [sum_inner]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp [inner_smul_left, EuclideanSpace.inner_single_left]

/-- **Pointwise Arkeryd–Cercignani Classification Theorem.** In velocity dimension $d \ge 2$, a
Borel-measurable function $\varphi : \mathbb{R}^d \to \mathbb{R}$ is a pointwise elastic collision
invariant if and only if $\varphi(v) = a + \langle b, v \rangle + c \lVert v \rVert^2$ for some
$a, c \in \mathbb{R}$ and $b \in \mathbb{R}^d$. -/
theorem isCollisionInvariant_iff_exists_quadratic {d : ℕ} (hd : 2 ≤ d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Measurable φ) :
    IsCollisionInvariant φ ↔
      ∃ (a : ℝ) (b : EuclideanSpace ℝ (Fin d)) (c : ℝ),
        φ = fun v ↦ a + inner ℝ b v + c * ‖v‖ ^ 2 := by
  constructor
  · intro hinv
    let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ φ v - φ 0
    have horth : ∀ x y : EuclideanSpace ℝ (Fin d),
        inner ℝ x y = 0 → ψ (x + y) = ψ x + ψ y :=
      orthog_additive_of_isCollisionInvariant hinv
    let fe : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ (ψ v + ψ (-v)) / 2
    let fo : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ (ψ v - ψ (-v)) / 2
    have hψ_meas : Measurable ψ := hφ.sub_const _
    have hfe_meas : Measurable fe := (hψ_meas.add (hψ_meas.comp measurable_neg)).div_const 2
    have hfo_meas : Measurable fo := (hψ_meas.sub (hψ_meas.comp measurable_neg)).div_const 2
    have hfe_orth : ∀ x y, inner ℝ x y = 0 → fe (x + y) = fe x + fe y := fun x y hxy ↦ by
      have hneg : inner ℝ (-x) (-y) = 0 := by rw [inner_neg_left, inner_neg_right, neg_neg, hxy]
      dsimp [fe]; rw [horth x y hxy, show -(x + y) = -x + -y by abel, horth (-x) (-y) hneg]; ring
    have hfo_orth : ∀ x y, inner ℝ x y = 0 → fo (x + y) = fo x + fo y := fun x y hxy ↦ by
      have hneg : inner ℝ (-x) (-y) = 0 := by rw [inner_neg_left, inner_neg_right, neg_neg, hxy]
      dsimp [fo]; rw [horth x y hxy, show -(x + y) = -x + -y by abel, horth (-x) (-y) hneg]; ring
    obtain ⟨c, hc⟩ := even_orthog_additive_eq_mul_norm_sq hd hfe_meas
      (fun v ↦ by dsimp [fe]; rw [neg_neg, add_comm]) hfe_orth
    obtain ⟨b, hb⟩ := odd_orthog_additive_eq_inner hd hfo_meas
      (fun v ↦ by dsimp [fo]; rw [neg_neg]; ring) hfo_orth
    exact ⟨φ 0, b, c, funext fun v ↦ by
      rw [show φ v = φ 0 + fo v + fe v by dsimp [fo, fe, ψ]; ring, hb v, hc v]⟩
  · rintro ⟨a, b, c, rfl⟩; exact isCollisionInvariant_quadratic a b c

/-- **Pointwise Arkeryd–Cercignani Classification (Continuous Case).** In velocity dimension
$d \ge 2$, a continuous function $\varphi : \mathbb{R}^d \to \mathbb{R}$ is a pointwise elastic
collision invariant if and only if $\varphi(v) = a + \langle b, v \rangle + c \lVert v \rVert^2$
for some $a, c \in \mathbb{R}$ and $b \in \mathbb{R}^d$. -/
theorem isCollisionInvariant_iff_exists_quadratic_of_continuous {d : ℕ} (hd : 2 ≤ d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ) :
    IsCollisionInvariant φ ↔
      ∃ (a : ℝ) (b : EuclideanSpace ℝ (Fin d)) (c : ℝ),
        φ = fun v ↦ a + inner ℝ b v + c * ‖v‖ ^ 2 :=
  isCollisionInvariant_iff_exists_quadratic hd hφ.measurable

end PointwiseArkerydCercignani

/-! ### Section 3: Almost-Everywhere Arkeryd–Cercignani Classification (`2 ≤ d`) -/

section AeArkerydCercignani

private lemma sphereSurfaceMeasure_pos_of_mem_isOpen {d : ℕ} (hd : 1 ≤ d)
    {ω : EuclideanSpace ℝ (Fin d)} (hω : ‖ω‖ = 1)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hωU : ω ∈ U) :
    0 < sphereSurfaceMeasure d U := by
  let x₀ : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • ω
  have hx₀_norm : ‖x₀‖ = 1 / 2 := by
    dsimp [x₀]; rw [norm_smul, hω, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx₀_norm; norm_num at hx₀_norm
  let π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ ‖x‖⁻¹ • x
  have hπ_cont : ContinuousAt π x₀ :=
    (continuousAt_inv₀ (norm_ne_zero_iff.mpr hx₀_ne)).comp continuous_norm.continuousAt |>.smul
      continuous_id.continuousAt
  have hπ_val : π x₀ = ω := by
    dsimp [π, x₀]
    rw [norm_smul, hω, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num), smul_smul]
    norm_num
  have hpunc_open : IsOpen (puncturedUnitBall d) := by
    rw [puncturedUnitBall_def]; exact Metric.isOpen_ball.sdiff isClosed_singleton
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
    (hπ_cont.preimage_mem_nhds (hπ_val ▸ hU.mem_nhds hωU))
    (hpunc_open.mem_nhds (mem_puncturedUnitBall.mpr ⟨by linarith, hx₀_ne⟩)))
  have hπ_meas : Measurable π := continuous_norm.measurable.inv.smul measurable_id
  rw [sphereSurfaceMeasure_def, smul_apply, smul_eq_mul,
    Measure.map_apply hπ_meas hU.measurableSet, Measure.restrict_apply (hπ_meas hU.measurableSet)]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Nat.cast_pos.mpr hd)).ne'
    ((Metric.measure_ball_pos volume x₀ hr_pos).trans_le (measure_mono hr_sub)).ne'

private lemma isCollisionInvariant_of_continuous_of_isAeCollisionInvariant {d : ℕ} (hd : 1 ≤ d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφc : Continuous φ)
    (hφae : IsAeCollisionInvariant φ) : IsCollisionInvariant φ := by
  by_contra hnot; rw [isCollisionInvariant_iff] at hnot; push Not at hnot
  obtain ⟨v, vStar, ω, hω, hne⟩ := hnot
  let F : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    φ (elasticPostVel q.1.1 q.1.2 q.2) + φ (elasticPostVelStar q.1.1 q.1.2 q.2) -
      (φ q.1.1 + φ q.1.2)
  have hF_cont : Continuous F :=
    ((hφc.comp (continuous_elasticPostVel continuous_fst.fst continuous_fst.snd
        continuous_snd)).add
      (hφc.comp (continuous_elasticPostVelStar continuous_fst.fst continuous_fst.snd
        continuous_snd))).sub
      ((hφc.comp continuous_fst.fst).add (hφc.comp continuous_fst.snd))
  obtain ⟨U₁, U₂, hU₁, hU₂, hvU₁, hωU₂, hsub⟩ := isOpen_prod_iff.mp
    (isClosed_singleton.isOpen_compl.preimage hF_cont) (v, vStar) ω
    (by simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, F]
        exact sub_ne_zero.mpr hne)
  let μ : Measure ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d)) := (volume.prod volume).prod (sphereSurfaceMeasure d)
  have hzero : μ (U₁ ×ˢ U₂) = 0 :=
    measure_mono_null (fun q hq ↦ sub_ne_zero.mp (hsub hq)) (ae_iff.mp hφae)
  have hpos : 0 < μ (U₁ ×ˢ U₂) := by
    dsimp [μ]; rw [Measure.prod_prod]
    exact ENNReal.mul_pos (hU₁.measure_pos _ ⟨(v, vStar), hvU₁⟩).ne'
      (sphereSurfaceMeasure_pos_of_mem_isOpen hd hω hU₂ hωU₂).ne'
  exact hpos.ne' hzero

private lemma elasticPostVel_sub_const {d : ℕ} (v vStar ω u : EuclideanSpace ℝ (Fin d)) :
    elasticPostVel (v - u) (vStar - u) ω = elasticPostVel v vStar ω - u := by
  simp only [elasticPostVel_apply, sub_sub_sub_cancel_right]; abel

private lemma elasticPostVelStar_sub_const {d : ℕ} (v vStar ω u : EuclideanSpace ℝ (Fin d)) :
    elasticPostVelStar (v - u) (vStar - u) ω = elasticPostVelStar v vStar ω - u := by
  simp only [elasticPostVelStar_apply, sub_sub_sub_cancel_right]; abel

private lemma isAeCollisionInvariant_convolution {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφloc : LocallyIntegrable φ volume) (hφae : IsAeCollisionInvariant φ)
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) :
    IsAeCollisionInvariant (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) := by
  let ψ := hφloc.aestronglyMeasurable.mk φ
  have hφψ : φ =ᵐ[volume] ψ := hφloc.aestronglyMeasurable.ae_eq_mk
  have hψ_meas : Measurable ψ := hφloc.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hψ_loc : LocallyIntegrable ψ volume := hφloc.congr hφψ
  have hψae : IsAeCollisionInvariant ψ := (isAeCollisionInvariant_congr_ae hφψ).mp hφae
  have hconv_eq : ∀ x : EuclideanSpace ℝ (Fin d),
      (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x =
        (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ) x := fun x ↦ by
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    refine integral_congr_ae ?_
    filter_upwards [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hφψ]
      with t ht; rw [ht]
  let μ : Measure ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d)) := (volume.prod volume).prod (sphereSurfaceMeasure d)
  let S : Set (((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :=
    {p | ψ (elasticPostVel p.1.1.1 p.1.1.2 p.1.2 - p.2) +
        ψ (elasticPostVelStar p.1.1.1 p.1.1.2 p.1.2 - p.2) ≠
      ψ (p.1.1.1 - p.2) + ψ (p.1.1.2 - p.2)}
  have hS_meas : MeasurableSet S := by
    let P := ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)
    have h1 : Continuous (fun p : P ↦ p.1.1.1) := continuous_fst.fst.fst
    have h2 : Continuous (fun p : P ↦ p.1.1.2) := continuous_fst.fst.snd
    have h3 : Continuous (fun p : P ↦ p.1.2) := continuous_fst.snd
    have h4 : Continuous (fun p : P ↦ p.2) := continuous_snd
    exact (measurableSet_eq_fun
      ((hψ_meas.comp ((continuous_elasticPostVel h1 h2 h3).sub h4).measurable).add
        (hψ_meas.comp ((continuous_elasticPostVelStar h1 h2 h3).sub h4).measurable))
      ((hψ_meas.comp (h1.sub h4).measurable).add (hψ_meas.comp (h2.sub h4).measurable))).compl
  have hS_zero : (μ.prod volume) S = 0 := by
    rw [Measure.prod_apply_symm hS_meas]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun t ↦ ?_)
    rw [Pi.zero_apply]
    let T : ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) →
        ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :=
      fun q ↦ ((q.1.1 - t, q.1.2 - t), q.2)
    have hsub_mp : MeasurePreserving (fun v : EuclideanSpace ℝ (Fin d) ↦ v - t) volume volume := by
      simpa only [← sub_eq_add_neg] using measurePreserving_add_right volume (-t)
    have hT_mp : MeasurePreserving T μ μ := (hsub_mp.prod hsub_mp).prod (MeasurePreserving.id _)
    let bad : Set ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d)) :=
      {q | ψ (elasticPostVel q.1.1 q.1.2 q.2) + ψ (elasticPostVelStar q.1.1 q.1.2 q.2) ≠
        ψ q.1.1 + ψ q.1.2}
    have hpre : (fun q ↦ (q, t)) ⁻¹' S = T ⁻¹' bad := by
      ext q
      change (ψ (elasticPostVel q.1.1 q.1.2 q.2 - t) +
          ψ (elasticPostVelStar q.1.1 q.1.2 q.2 - t) ≠ ψ (q.1.1 - t) + ψ (q.1.2 - t)) ↔
        (ψ (elasticPostVel (q.1.1 - t) (q.1.2 - t) q.2) +
          ψ (elasticPostVelStar (q.1.1 - t) (q.1.2 - t) q.2) ≠ ψ (q.1.1 - t) + ψ (q.1.2 - t))
      rw [elasticPostVel_sub_const, elasticPostVelStar_sub_const]
    dsimp only
    rw [hpre, hT_mp.measure_preimage (measurableSet_collision_ne hψ_meas).nullMeasurableSet]
    exact ae_iff.mp hψae
  have hae_swap := Measure.ae_ae_of_ae_prod (ae_iff.mpr (by simpa [Set.compl_def] using hS_zero))
  have hint : ∀ v : EuclideanSpace ℝ (Fin d),
      Integrable (fun t ↦ ρ.normed volume t * ψ (v - t)) volume := fun v ↦
    ρ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ρ.continuous_normed hψ_loc v
  rw [isAeCollisionInvariant_iff]
  filter_upwards [hae_swap] with q hqt
  rw [hconv_eq, hconv_eq, hconv_eq, hconv_eq]
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← integral_add (hint _) (hint _), ← integral_add (hint _) (hint _)]
  refine integral_congr_ae ?_
  filter_upwards [hqt] with t ht; rw [← mul_add, ← mul_add, ht]

private noncomputable def unitBumpSeq (d n : ℕ) :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) where
  rIn := 1 / (2 * ((n : ℝ) + 1))
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by gcongr; linarith

private lemma tendsto_unitBumpSeq_rOut (d : ℕ) :
    Tendsto (fun n ↦ (unitBumpSeq d n).rOut) atTop (𝓝 0) := by
  simpa [unitBumpSeq] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

private lemma ae_eq_quadratic_on_closedBall {d : ℕ} (hd : 2 ≤ d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφloc : LocallyIntegrable φ volume)
    (hφae : IsAeCollisionInvariant φ) (R : ℝ) :
    ∃ (a : ℝ) (b : EuclideanSpace ℝ (Fin d)) (c : ℝ),
      φ =ᵐ[volume.restrict (Metric.closedBall 0 R)]
        fun v ↦ a + inner ℝ b v + c * ‖v‖ ^ 2 := by
  let μR := volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
  let φSeq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun n ↦ (unitBumpSeq d n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ
  have hφSeq_cont : ∀ n, Continuous (φSeq n) := fun n ↦
    (unitBumpSeq d n).hasCompactSupport_normed.continuous_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (unitBumpSeq d n).continuous_normed hφloc
  have hφ_memLp : MemLp φ 1 μR :=
    memLp_one_iff_integrable.mpr (hφloc.integrableOn_isCompact (isCompact_closedBall 0 R))
  have hφSeq_memLp : ∀ n, MemLp (φSeq n) 1 μR := fun n ↦
    memLp_one_iff_integrable.mpr
      ((hφSeq_cont n).continuousOn.integrableOn_compact (isCompact_closedBall 0 R))
  let basisFun : (Unit ⊕ Unit ⊕ Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    Sum.elim (fun _ _ ↦ (1 : ℝ)) (Sum.elim (fun _ v ↦ ‖v‖ ^ 2) (fun i v ↦ v i))
  have hbasis_memLp : ∀ k, MemLp (basisFun k) 1 μR := fun k ↦
    memLp_one_iff_integrable.mpr (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 R)
      (by rcases k with ⟨⟩ | (⟨⟩ | i)
          · exact continuous_const.continuousOn
          · exact (continuous_norm.pow 2).continuousOn
          · exact (EuclideanSpace.proj i).continuous.continuousOn))
  let gen : (Unit ⊕ Unit ⊕ Fin d) → Lp ℝ 1 μR := fun k ↦ (hbasis_memLp k).toLp (basisFun k)
  let Q : Submodule ℝ (Lp ℝ 1 μR) := Submodule.span ℝ (Set.range gen)
  have hQ_fd : FiniteDimensional ℝ Q := FiniteDimensional.span_of_finite ℝ (Set.finite_range gen)
  have hQ_closed : IsClosed (Q : Set (Lp ℝ 1 μR)) := Submodule.isClosed_of_finiteDimensional Q
  have hφSeq_memQ : ∀ n, (hφSeq_memLp n).toLp (φSeq n) ∈ Q := fun n ↦ by
    obtain ⟨a, b, c, hfn⟩ :=
      (isCollisionInvariant_iff_exists_quadratic_of_continuous hd (hφSeq_cont n)).mp
        (isCollisionInvariant_of_continuous_of_isAeCollisionInvariant (by omega) (hφSeq_cont n)
          (isAeCollisionInvariant_convolution hφloc hφae (unitBumpSeq d n)))
    have hsum_ae : (hφSeq_memLp n).toLp (φSeq n) =
        a • gen (.inl ()) + c • gen (.inr (.inl ())) +
          ∑ i : Fin d, b i • gen (.inr (.inr i)) := by
      refine Lp.ext ?_
      filter_upwards [(hφSeq_memLp n).coeFn_toLp,
        Lp.coeFn_add (a • gen (.inl ()) + c • gen (.inr (.inl ())))
          (∑ i : Fin d, b i • gen (.inr (.inr i))),
        Lp.coeFn_add (a • gen (.inl ())) (c • gen (.inr (.inl ()))),
        Lp.coeFn_smul a (gen (.inl ())), Lp.coeFn_smul c (gen (.inr (.inl ()))),
        Lp.coeFn_finsetSum Finset.univ (fun i : Fin d ↦ b i • gen (.inr (.inr i))),
        Filter.eventually_all.mpr (fun i : Fin d ↦ Lp.coeFn_smul (b i) (gen (.inr (.inr i)))),
        Filter.eventually_all.mpr (fun k ↦ (hbasis_memLp k).coeFn_toLp)] with
        v hφn hadd1 hadd2 hsa hsc hsum hsb hbas
      rw [hφn, hadd1, Pi.add_apply, hadd2, Pi.add_apply, hsa, Pi.smul_apply, hsc, Pi.smul_apply,
        hsum, Finset.sum_apply, Finset.sum_congr rfl (fun i _ ↦ by
          rw [hsb i, Pi.smul_apply, smul_eq_mul, hbas (.inr (.inr i))]),
        hbas (.inl ()), hbas (.inr (.inl ())), hfn]
      simp only [basisFun, Sum.elim_inl, Sum.elim_inr, smul_eq_mul, inner_eq_sum_mul]; ring
    rw [hsum_ae]
    exact Q.add_mem (Q.add_mem (Q.smul_mem a (Submodule.subset_span ⟨.inl (), rfl⟩))
      (Q.smul_mem c (Submodule.subset_span ⟨.inr (.inl ()), rfl⟩)))
      (Q.sum_mem fun i _ ↦ Q.smul_mem (b i) (Submodule.subset_span ⟨.inr (.inr i), rfl⟩))
  have htend : Tendsto (fun n ↦ (hφSeq_memLp n).toLp (φSeq n)) atTop (𝓝 (hφ_memLp.toLp φ)) := by
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
      ((TauCeti.tendsto_setLIntegral_enorm_normed_convolution_sub
        (tendsto_unitBumpSeq_rOut d) hφloc (isCompact_closedBall 0 R)).congr fun n ↦ ?_)
    have hae : (⇑((hφSeq_memLp n).toLp (φSeq n)) - ⇑(hφ_memLp.toLp φ)) =ᵐ[μR]
        fun v ↦ φSeq n v - φ v := by
      filter_upwards [(hφSeq_memLp n).coeFn_toLp, hφ_memLp.coeFn_toLp] with v hv1 hv2
      simp [hv1, hv2]
    have heLp : eLpNorm (fun v ↦ φSeq n v - φ v) 1 μR =
        ∫⁻ x in Metric.closedBall 0 R, ‖φSeq n x - φ x‖ₑ ∂volume :=
      eLpNorm_one_eq_lintegral_eNorm
        ((hφSeq_memLp n).aestronglyMeasurable.sub hφ_memLp.aestronglyMeasurable)
    rw [← heLp, eLpNorm_congr_ae hae]
  obtain ⟨coeff, hcoeff⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp
    (hQ_closed.mem_of_tendsto htend (Eventually.of_forall hφSeq_memQ))
  let a := coeff (.inl ()); let c := coeff (.inr (.inl ()))
  let b := ∑ i : Fin d, coeff (.inr (.inr i)) • EuclideanSpace.single i (1 : ℝ)
  refine ⟨a, b, c, hφ_memLp.coeFn_toLp.symm.trans ?_⟩
  rw [← hcoeff]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun k ↦ coeff k • gen k),
    Filter.eventually_all.mpr (fun k ↦ Lp.coeFn_smul (coeff k) (gen k)),
    Filter.eventually_all.mpr (fun k ↦ (hbasis_memLp k).coeFn_toLp)] with v hsum hsmul hbas
  rw [hsum, Finset.sum_apply, Finset.sum_congr rfl (fun k _ ↦ by
    rw [hsmul k, Pi.smul_apply, smul_eq_mul, hbas k])]
  simp_rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
  simp only [basisFun, Sum.elim_inl, Sum.elim_inr, mul_one, a, c]
  dsimp only [b]; rw [sum_inner]
  have hb_eq : (∑ i : Fin d, inner ℝ (coeff (.inr (.inr i)) •
      EuclideanSpace.single i (1 : ℝ)) v) = ∑ i : Fin d, coeff (.inr (.inr i)) * v i :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [inner_smul_left, conj_trivial, EuclideanSpace.inner_single_left, starRingEnd_apply,
        star_one, one_mul]
  rw [hb_eq]; ring

/-- **Almost-Everywhere Arkeryd–Cercignani Classification Theorem.** In velocity dimension
$d \ge 2$, a locally integrable function $\varphi : \mathbb{R}^d \to \mathbb{R}$ is an
almost-everywhere elastic collision invariant if and only if there exist $a, c \in \mathbb{R}$ and
$b \in \mathbb{R}^d$ such that $\varphi(v) = a + \langle b, v \rangle + c \lVert v \rVert^2$
for Lebesgue-almost every $v \in \mathbb{R}^d$. -/
theorem isAeCollisionInvariant_iff_ae_eq_quadratic {d : ℕ} (hd : 2 ≤ d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφloc : LocallyIntegrable φ volume) :
    IsAeCollisionInvariant φ ↔
      ∃ (a : ℝ) (b : EuclideanSpace ℝ (Fin d)) (c : ℝ),
        φ =ᵐ[volume] fun v ↦ a + inner ℝ b v + c * ‖v‖ ^ 2 := by
  constructor
  · intro hφae
    choose a b c hball using fun N : ℕ ↦
      ae_eq_quadratic_on_closedBall hd hφloc hφae ((N : ℝ) + 1)
    have hcoeff : ∀ N : ℕ, a N = a 0 ∧ b N = b 0 ∧ c N = c 0 := fun N ↦ by
      have hsub1 : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (((0 : ℕ) : ℝ) + 1) := by
        simpa using Metric.ball_subset_closedBall (x := (0 : EuclideanSpace ℝ (Fin d))) (ε := 1)
      have hsubN : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((N : ℝ) + 1) :=
        Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
      have h0_res : φ =ᵐ[volume.restrict (Metric.ball 0 1)]
          fun v ↦ a 0 + inner ℝ (b 0) v + c 0 * ‖v‖ ^ 2 :=
        ae_restrict_of_ae_restrict_of_subset hsub1 (hball 0)
      have hN_res : φ =ᵐ[volume.restrict (Metric.ball 0 1)]
          fun v ↦ a N + inner ℝ (b N) v + c N * ‖v‖ ^ 2 :=
        ae_restrict_of_ae_restrict_of_subset hsubN (hball N)
      have heq_ae : (fun v ↦ a N + inner ℝ (b N) v + c N * ‖v‖ ^ 2) =ᵐ[
          volume.restrict (Metric.ball 0 1)]
          fun v ↦ a 0 + inner ℝ (b 0) v + c 0 * ‖v‖ ^ 2 := hN_res.symm.trans h0_res
      refine eq_quadratic_of_eqOn_ball (by omega) zero_lt_one fun v hv ↦ ?_
      by_contra hne
      let D : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦
        (a N + inner ℝ (b N) w + c N * ‖w‖ ^ 2) - (a 0 + inner ℝ (b 0) w + c 0 * ‖w‖ ^ 2)
      have hD_cont : Continuous D :=
        ((continuous_const.add (continuous_const.inner continuous_id)).add
          (continuous_const.mul (continuous_norm.pow 2))).sub
          ((continuous_const.add (continuous_const.inner continuous_id)).add
            (continuous_const.mul (continuous_norm.pow 2)))
      have hpos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∩ D ⁻¹' ({0}ᶜ)) :=
        (Metric.isOpen_ball.inter (isClosed_singleton.isOpen_compl.preimage hD_cont)).measure_pos
          volume ⟨v, hv, sub_ne_zero.mpr hne⟩
      have hzero : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∩ D ⁻¹' ({0}ᶜ)) = 0 := by
        rw [Set.inter_comm, ← Measure.restrict_apply' measurableSet_ball]
        exact measure_mono_null (fun w hw ↦ sub_ne_zero.mp hw) (ae_iff.mp heq_ae)
      exact hpos.ne' hzero
    refine ⟨a 0, b 0, c 0, ?_⟩
    rw [Filter.EventuallyEq, ae_iff]
    let bad : Set (EuclideanSpace ℝ (Fin d)) :=
      {v | φ v ≠ a 0 + inner ℝ (b 0) v + c 0 * ‖v‖ ^ 2}
    have hcov : bad ⊆ ⋃ N : ℕ, Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((N : ℝ) + 1) ∩
        bad := fun v hv ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge ‖v‖
      exact Set.mem_iUnion.mpr ⟨N, ⟨by simp [Metric.mem_closedBall]; linarith, hv⟩⟩
    refine measure_mono_null hcov (measure_iUnion_null fun N ↦ ?_)
    have hN_ball := hball N
    rw [(hcoeff N).1, (hcoeff N).2.1, (hcoeff N).2.2] at hN_ball
    rw [Set.inter_comm, ← Measure.restrict_apply' measurableSet_closedBall]
    exact ae_iff.mp hN_ball
  · rintro ⟨a, b, c, hae⟩
    exact (isAeCollisionInvariant_congr_ae hae).mpr (isAeCollisionInvariant_quadratic a b c)

/-- Separation witness for $d \ge 2$ in the almost-everywhere setting: $v \mapsto \lVert v \rVert^4$
is not an almost-everywhere collision invariant when $d \ge 2$. -/
theorem not_isAeCollisionInvariant_norm_pow_four {d : ℕ} (hd : 2 ≤ d) :
    ¬ IsAeCollisionInvariant (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 4) := fun hae ↦
  not_isCollisionInvariant_norm_pow_four hd
    (isCollisionInvariant_of_continuous_of_isAeCollisionInvariant (by omega)
      (continuous_norm.pow 4) hae)

/-- Non-tautology witness for `IsAeCollisionInvariant`: for every $d \ge 2$, there exists a
locally integrable function failing `IsAeCollisionInvariant`. -/
theorem exists_not_isAeCollisionInvariant {d : ℕ} (hd : 2 ≤ d) :
    ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ, ¬ IsAeCollisionInvariant φ :=
  ⟨fun v ↦ ‖v‖ ^ 4, not_isAeCollisionInvariant_norm_pow_four hd⟩

end AeArkerydCercignani

end PaperLib.Analysis.PDE
