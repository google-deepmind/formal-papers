module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Covering.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# `(G, X)`-Structures and Invariant Affine Structures on `S¹`

This module develops foundational results on radiant vector fields, `(G, X)`-manifolds, and
invariant affine structures on the circle following W. M. Goldman,
*Geometric Structures on Manifolds* (AMS GSM 227, 2022), Chapters 5–6:

- **Euler's radiant vector field and homogeneous functions**: the coordinate-free radiant
  derivative `Manifold.radDeriv f x = fderiv ℝ f x x` on any real normed space `E`, its
  coordinate formula `∑ i, x i * ∂_i f(x)` on `Fin n → ℝ` (`Manifold.radDeriv_pi_eq_sum`), and
  Euler's homogeneous function theorem `Manifold.euler_homogeneous_iff`.
- **`(G, X)`-manifold invariant open subsets**: for a `(G, X)`-manifold with covering map
  `proj : M_tilde → M`, transitive deck group `π`, developing map `dev : M_tilde → X`, holonomy
  `h : π →* G`, and `h.range`-invariant open set `Ω ⊆ X`, the subset `M_Ω = proj '' (dev ⁻¹' Ω)`
  is open in `M`, satisfies `proj ⁻¹' M_Ω = dev ⁻¹' Ω` (hence matching connected components), and
  is independent of the choice of developing pair and covering isomorphism
  (`Manifold.gx_manifold_invariant_open_subset`).
- **Classification of invariant affine structures on `S¹`**: we define affine developing maps
  (`Manifold.IsAffineDevelopingMapCircle`) and `S¹`-invariant affine developing maps
  (`Manifold.IsInvariantAffineDevelopingMapCircle`) with respect to the universal cover
  `Circle.exp : ℝ → Circle`, and prove the complete classification theorem
  `Manifold.isInvariantAffineDevelopingMapCircle_iff`: a smooth developing map defines an
  `S¹`-invariant affine structure on `S¹` if and only if it is affine-equivalent to either
  `θ ↦ θ` or `θ ↦ exp(c θ)` (`c ≠ 0`). We deduce `Manifold.invariant_affine_structures_on_circle`
  and exhibit `θ ↦ 2 θ + sin θ` as a non-invariant affine developing map on `S¹`
  (`Manifold.exists_affineDevelopingMapCircle_not_invariant`).

## Main declarations

- `Manifold.radDeriv`, `Manifold.radDeriv_pi_eq_sum`, `Manifold.euler_homogeneous_iff`
- `Manifold.gx_manifold_invariant_open_subset`
- `Manifold.IsAffineDevelopingMapCircle`, `Manifold.IsInvariantAffineDevelopingMapCircle`,
  `Manifold.isInvariantAffineDevelopingMapCircle_iff`,
  `Manifold.invariant_affine_structures_on_circle`,
  `Manifold.exists_affineDevelopingMapCircle_not_invariant`

## References

* J. -F. Pommaret, *How Many Structure Constants Do Exist in Riemannian Geometry*,
  arXiv:2105.15126 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff Pointwise

namespace Manifold

/-! ### Euler's radiant vector field and homogeneous functions -/

section EulerRadiant

/-- The radiant (Euler) directional derivative `(Rad f)(x) = Df(x)(x)` of a scalar function `f`
on a real normed space `E`. -/
noncomputable def radDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ f x x

/-- Definitional unfolding of `Manifold.radDeriv`. -/
theorem radDeriv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x : E) :
    radDeriv f x = fderiv ℝ f x x := rfl

/-- The radiant derivative of a constant function vanishes everywhere. -/
@[simp]
theorem radDeriv_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (x : E) :
    radDeriv (fun _ : E ↦ c) x = 0 := by
  simp [radDeriv_def]

/-- The radiant derivative at the origin vanishes for every function. -/
@[simp, grind =]
theorem radDeriv_at_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) :
    radDeriv f 0 = 0 := by
  simp [radDeriv_def]

/-- On `ℝⁿ = Fin n → ℝ`, the radiant derivative of a differentiable function agrees with the
coordinate sum `∑ i, x i * ∂_i f(x)`. -/
theorem radDeriv_pi_eq_sum {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (hf : DifferentiableAt ℝ f x) :
    radDeriv f x = ∑ i : Fin n, x i * deriv (fun t : ℝ ↦ f (Function.update x i t)) (x i) := by
  have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [radDeriv_def]
  conv_lhs => arg 2; rw [hx]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  congr 1
  have hpath : HasDerivAt (fun t : ℝ ↦ Function.update x i t) (Pi.single i (1 : ℝ)) (x i) := by
    rw [hasDerivAt_pi]
    intro j
    by_cases hji : j = i
    · subst hji; simpa using hasDerivAt_id' (x j)
    · simpa [Function.update_of_ne hji, Pi.single_eq_of_ne hji] using hasDerivAt_const (x i) (x j)
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (Function.update x i t))
      (fderiv ℝ f x (Pi.single i (1 : ℝ))) (x i) := by
    have hf' : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
      simpa [Function.update_eq_self] using hf.hasFDerivAt
    exact hf'.comp_hasDerivAt (x i) hpath
  exact hcomp.deriv.symm

/-- Euler's homogeneous function theorem: a `C¹` function `f : E → ℝ` on a real normed space `E`
is positively homogeneous of degree `m` if and only if `radDeriv f x = m * f x` for all `x : E`. -/
theorem euler_homogeneous_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℝ) (f : E → ℝ) (hf : ContDiff ℝ 1 f) :
    (∀ (x : E) (t : ℝ), 0 < t → f (t • x) = t ^ m * f x) ↔
      ∀ x : E, radDeriv f x = m * f x := by
  have hderiv_smul : ∀ (x : E) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ f (s • x)) (fderiv ℝ f (t • x) x) t := fun x t ↦ by
    have h1 : HasFDerivAt f (fderiv ℝ f (t • x)) (t • x) :=
      (hf.differentiable one_ne_zero (t • x)).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ ↦ s • x) x t := by
      simpa using (hasDerivAt_id t).smul_const x
    exact h1.comp_hasDerivAt t h2
  constructor
  · intro h x
    have hd1 : HasDerivAt (fun s : ℝ ↦ f (s • x)) (radDeriv f x) 1 := by
      simpa only [one_smul, radDeriv_def] using hderiv_smul x 1
    have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ m * f x) (m * f x) 1 := by
      simpa using (Real.hasDerivAt_rpow_const (p := m) (Or.inl one_ne_zero)).mul_const (f x)
    have heq : (fun s : ℝ ↦ f (s • x)) =ᶠ[nhds 1] (fun s : ℝ ↦ s ^ m * f x) := by
      filter_upwards [Ioi_mem_nhds one_pos] with s hs
      exact h x s hs
    exact hd1.unique (hd2.congr_of_eventuallyEq heq)
  · intro h x t ht
    let g : ℝ → ℝ := fun s ↦ s ^ (-m) * f (s • x)
    have hg : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt g 0 s := by
      intro s hs
      have hs_ne : s ≠ 0 := (Set.mem_Ioi.mp hs).ne'
      have hd1 : HasDerivAt (fun r : ℝ ↦ r ^ (-m)) (-m * s ^ (-m - 1)) s :=
        Real.hasDerivAt_rpow_const (p := -m) (Or.inl hs_ne)
      have hd2 := hderiv_smul x s
      have hfd : fderiv ℝ f (s • x) x = s⁻¹ * (m * f (s • x)) := by
        have hrad := h (s • x)
        rw [radDeriv_def, map_smul, smul_eq_mul] at hrad
        calc fderiv ℝ f (s • x) x = s⁻¹ * (s * fderiv ℝ f (s • x) x) := by
              rw [← mul_assoc, inv_mul_cancel₀ hs_ne, one_mul]
          _ = s⁻¹ * (m * f (s • x)) := by rw [hrad]
      have hzero : (-m * s ^ (-m - 1)) * f (s • x) + s ^ (-m) * fderiv ℝ f (s • x) x = 0 := by
        rw [hfd, Real.rpow_sub_one hs_ne (-m)]
        ring
      rw [← hzero]
      exact hd1.mul hd2
    have hconst : g t = g 1 :=
      isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun s hs ↦ (hg s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ (hg s hs).deriv)
        (Set.mem_Ioi.mpr ht) (Set.mem_Ioi.mpr one_pos)
    dsimp [g] at hconst
    rw [Real.one_rpow, one_mul, one_smul] at hconst
    calc f (t • x) = (t ^ m * t ^ (-m)) * f (t • x) := by
          rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, one_mul]
      _ = t ^ m * (t ^ (-m) * f (t • x)) := by ring
      _ = t ^ m * f x := by rw [hconst]

end EulerRadiant

/-! ### `(G, X)`-manifold invariant open subsets -/

section GXManifolds

/-- Let `M` be a `(G, X)`-manifold with covering map `proj : M_tilde → M`, transitive deck
transformation group `π`, developing map `dev : M_tilde → X`, holonomy homomorphism `h : π →* G`,
and an `h.range`-invariant open subset `Ω ⊆ X`. Setting `M_Ω := proj '' (dev ⁻¹' Ω)`:
1. `dev ⁻¹' Ω` is a `π`-invariant open subset of `M_tilde`.
2. `M_Ω` is open in `M`.
3. `proj ⁻¹' M_Ω = dev ⁻¹' Ω`, so every connected component of `proj ⁻¹' M_Ω` is a connected
   component of `dev ⁻¹' Ω`.
4. `M_Ω` is unchanged under replacing `(dev, Ω)` by `(g • dev, g • Ω)` and under covering space
   homeomorphisms `F : M_tilde' ≃ₜ M_tilde`. -/
theorem gx_manifold_invariant_open_subset
    {M M_tilde X G π : Type*}
    [TopologicalSpace M] [TopologicalSpace M_tilde] [TopologicalSpace X]
    [Group G] [MulAction G X] [Group π] [MulAction π M_tilde]
    (proj : M_tilde → M) (hproj : IsCoveringMap proj)
    (h_trans : ∀ ⦃x y : M_tilde⦄, proj x = proj y → ∃ γ : π, y = γ • x)
    (dev : M_tilde → X) (h_dev : IsLocalHomeomorph dev)
    (h : π →* G)
    (h_equiv : ∀ (γ : π) (x : M_tilde), dev (γ • x) = h γ • dev x)
    (Ω : Set X) (hΩ_open : IsOpen Ω) (hΩ_inv : ∀ γ ∈ h.range, γ • Ω = Ω) :
    let M_Ω : Set M := proj '' (dev ⁻¹' Ω)
    (IsOpen (dev ⁻¹' Ω) ∧ ∀ γ : π, γ • (dev ⁻¹' Ω) = dev ⁻¹' Ω) ∧
    IsOpen M_Ω ∧
    (proj ⁻¹' M_Ω = dev ⁻¹' Ω ∧
      ∀ x ∈ proj ⁻¹' M_Ω, ∃ y ∈ dev ⁻¹' Ω,
        connectedComponentIn (proj ⁻¹' M_Ω) x = connectedComponentIn (dev ⁻¹' Ω) y) ∧
    (∀ g : G, proj '' ((fun x ↦ g • dev x) ⁻¹' (g • Ω)) = M_Ω) ∧
    (∀ {M_tilde' : Type*} [TopologicalSpace M_tilde'] (proj' : M_tilde' → M)
      (F : M_tilde' ≃ₜ M_tilde), proj' = proj ∘ F → proj' '' ((dev ∘ F) ⁻¹' Ω) = M_Ω) := by
  intro M_Ω
  have h1_open : IsOpen (dev ⁻¹' Ω) := h_dev.continuous.isOpen_preimage Ω hΩ_open
  have h1_inv : ∀ γ : π, γ • (dev ⁻¹' Ω) = dev ⁻¹' Ω := by
    intro γ
    ext x
    simp only [mem_smul_set_iff_inv_smul_mem, mem_preimage]
    rw [h_equiv, map_inv, ← mem_smul_set_iff_inv_smul_mem, hΩ_inv (h γ) ⟨γ, rfl⟩]
  have h2_open : IsOpen M_Ω := hproj.isOpenMap (dev ⁻¹' Ω) h1_open
  have h_pre : proj ⁻¹' M_Ω = dev ⁻¹' Ω := by
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      obtain ⟨γ, rfl⟩ := h_trans hyx
      have hx : γ • y ∈ γ • (dev ⁻¹' Ω) := smul_mem_smul_set hy
      rwa [h1_inv γ] at hx
    · exact fun hx ↦ ⟨x, hx, rfl⟩
  refine ⟨⟨h1_open, h1_inv⟩, h2_open, ⟨h_pre, fun x hx ↦ ⟨x, h_pre ▸ hx, by rw [h_pre]⟩⟩,
    fun g ↦ ?_, fun proj' F hF ↦ ?_⟩
  · congr 1
    ext x
    simp only [mem_preimage, smul_mem_smul_set_iff]
  · rw [hF, preimage_comp, image_comp, F.image_preimage]

end GXManifolds

/-! ### Classification of invariant affine structures on the circle `S¹` -/

section InvariantAffineCircle

/-- A smooth developing map `x : ℝ → ℝ` defining an affine structure on `S¹` with respect to the
universal covering map `Circle.exp : ℝ → Circle`. -/
def IsAffineDevelopingMapCircle (x : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) x ∧
  (∀ θ : ℝ, deriv x θ ≠ 0) ∧
  IsLocalHomeomorph x ∧
  ∀ γ : ℝ → ℝ, Continuous γ → Circle.exp ∘ γ = Circle.exp →
    ∃ A : ℝ ≃ᵃ[ℝ] ℝ, ∀ θ : ℝ, x (γ θ) = A (x θ)

/-- Definitional unfolding of `Manifold.IsAffineDevelopingMapCircle`. -/
theorem isAffineDevelopingMapCircle_def (x : ℝ → ℝ) :
    IsAffineDevelopingMapCircle x =
      (ContDiff ℝ (⊤ : ℕ∞) x ∧
        (∀ θ : ℝ, deriv x θ ≠ 0) ∧
        IsLocalHomeomorph x ∧
        ∀ γ : ℝ → ℝ, Continuous γ → Circle.exp ∘ γ = Circle.exp →
          ∃ A : ℝ ≃ᵃ[ℝ] ℝ, ∀ θ : ℝ, x (γ θ) = A (x θ)) := rfl

/-- An affine developing map `x : ℝ → ℝ` on `S¹` is `S¹`-invariant if every left translation by
`g ∈ S¹` lifts to an affine transformation of the developing image. -/
def IsInvariantAffineDevelopingMapCircle (x : ℝ → ℝ) : Prop :=
  IsAffineDevelopingMapCircle x ∧
  ∀ g : Circle,
    (∃ F : ℝ → ℝ, Continuous F ∧ Circle.exp ∘ F = (fun z : Circle ↦ g * z) ∘ Circle.exp) ∧
    ∀ F : ℝ → ℝ, Continuous F → Circle.exp ∘ F = (fun z : Circle ↦ g * z) ∘ Circle.exp →
      ∃ A : ℝ ≃ᵃ[ℝ] ℝ, ∀ θ : ℝ, x (F θ) = A (x θ)

/-- Definitional unfolding of `Manifold.IsInvariantAffineDevelopingMapCircle`. -/
theorem isInvariantAffineDevelopingMapCircle_def (x : ℝ → ℝ) :
    IsInvariantAffineDevelopingMapCircle x =
      (IsAffineDevelopingMapCircle x ∧
        ∀ g : Circle,
          (∃ F : ℝ → ℝ, Continuous F ∧ Circle.exp ∘ F = (fun z : Circle ↦ g * z) ∘ Circle.exp) ∧
          ∀ F : ℝ → ℝ, Continuous F → Circle.exp ∘ F = (fun z : Circle ↦ g * z) ∘ Circle.exp →
            ∃ A : ℝ ≃ᵃ[ℝ] ℝ, ∀ θ : ℝ, x (F θ) = A (x θ)) := rfl

private lemma circle_lift_add_const {F : ℝ → ℝ} (hF : Continuous F) (g : Circle)
    (heq : Circle.exp ∘ F = (fun z : Circle ↦ g * z) ∘ Circle.exp) :
    ∀ θ : ℝ, F θ = θ + F 0 := by
  let ψ : ℝ → ℝ := fun θ ↦ F θ - θ
  have hψ_cont : Continuous ψ := hF.sub continuous_id
  have hψ_exp : ∀ θ : ℝ, Circle.exp (ψ θ) = g := fun θ ↦ by
    have h1 : Circle.exp (F θ) = g * Circle.exp θ := congrFun heq θ
    rw [show ψ θ = F θ + (-θ) from sub_eq_add_neg _ _, Circle.exp_add, h1, Circle.exp_neg,
      mul_assoc, mul_inv_cancel, mul_one]
  have hψ_diff : ∀ θ : ℝ, ψ θ - ψ 0 ∈ AddSubgroup.zmultiples (2 * Real.pi) := fun θ ↦ by
    have h1 : Circle.exp (ψ θ - ψ 0) = 1 := by
      rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, hψ_exp θ, hψ_exp 0, mul_inv_cancel]
    have h2 : Complex.exp ((ψ θ - ψ 0) * Complex.I) = 1 := by
      have h1' := congr_arg Subtype.val h1
      simpa [Circle.coe_exp, sub_mul, Complex.exp_sub] using h1'
    rw [Complex.exp_eq_one_iff] at h2
    obtain ⟨k, hk⟩ := h2
    refine ⟨k, ?_⟩
    have h3 : ((ψ θ - ψ 0 : ℝ) : ℂ) = ((k * (2 * Real.pi) : ℝ) : ℂ) :=
      mul_right_cancel₀ Complex.I_ne_zero (by push_cast; linear_combination hk)
    have h4 := Complex.ofReal_injective h3
    simp only [zsmul_eq_mul]
    linarith
  have hrange_sub :
      Set.range (fun θ ↦ ψ θ - ψ 0) ⊆ (AddSubgroup.zmultiples (2 * Real.pi) : Set ℝ) :=
    fun _ ⟨θ, hθ⟩ ↦ hθ ▸ hψ_diff θ
  have hconn : IsPreconnected (Set.range (fun θ ↦ ψ θ - ψ 0)) :=
    (isConnected_range (hψ_cont.sub continuous_const)).isPreconnected
  have hconst : ∀ θ : ℝ, ψ θ - ψ 0 = 0 := by
    intro θ
    by_contra hne
    have h0_mem : (0 : ℝ) ∈ Set.range (fun t ↦ ψ t - ψ 0) := ⟨0, sub_self _⟩
    have hθ_mem : ψ θ - ψ 0 ∈ Set.range (fun t ↦ ψ t - ψ 0) := ⟨θ, rfl⟩
    have hpi : 0 < 2 * Real.pi := by positivity
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmid : -Real.pi ∈ Icc (ψ θ - ψ 0) 0 := by
        obtain ⟨k, hk⟩ := hψ_diff θ
        simp only [zsmul_eq_mul] at hk
        have hk_neg : (k : ℝ) ≤ -1 := by
          have hk0 : k < 0 := by exact_mod_cast (by nlinarith : (k : ℝ) < 0)
          have hk_int : k ≤ -1 := by omega
          exact_mod_cast hk_int
        exact ⟨by nlinarith, by linarith⟩
      have hmem := hconn.Icc_subset hθ_mem h0_mem hmid
      obtain ⟨k, hk⟩ := hrange_sub hmem
      simp only [zsmul_eq_mul] at hk
      have hk1 : (k : ℝ) = -(1 / 2) := by nlinarith [Real.pi_pos]
      have hk_gt : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < (k : ℝ))
      have hk_lt : k < (0 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 0)
      omega
    · have hmid : Real.pi ∈ Icc 0 (ψ θ - ψ 0) := by
        obtain ⟨k, hk⟩ := hψ_diff θ
        simp only [zsmul_eq_mul] at hk
        have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by
          have hk0 : 0 < k := by exact_mod_cast (by nlinarith : (0 : ℝ) < (k : ℝ))
          have hk_int : 1 ≤ k := by omega
          exact_mod_cast hk_int
        exact ⟨by linarith, by nlinarith⟩
      have hmem := hconn.Icc_subset h0_mem hθ_mem hmid
      obtain ⟨k, hk⟩ := hrange_sub hmem
      simp only [zsmul_eq_mul] at hk
      have hk1 : (k : ℝ) = 1 / 2 := by nlinarith [Real.pi_pos]
      have hk_gt : (0 : ℤ) < k := by exact_mod_cast (by linarith : (0 : ℝ) < (k : ℝ))
      have hk_lt : k < (1 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 1)
      omega
  intro θ
  have h0 := hconst θ
  dsimp [ψ] at h0
  linarith

private lemma circle_exists_lift (g : Circle) :
    ∃ F : ℝ → ℝ, Continuous F ∧ Circle.exp ∘ F = (fun z : Circle ↦ g * z) ∘ Circle.exp := by
  refine ⟨fun θ ↦ Complex.arg g + θ, continuous_const.add continuous_id, ?_⟩
  ext θ
  have hg : Complex.exp (Complex.arg (g : ℂ) * Complex.I) = (g : ℂ) := by
    have h1 := Complex.norm_mul_exp_arg_mul_I (g : ℂ)
    rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h1
    exact h1
  simp only [Function.comp_apply, Circle.exp_add, Circle.coe_mul, Circle.coe_exp, hg]

private lemma isInvariantAffineDevelopingMapCircle_of_shift (x : ℝ → ℝ)
    (hsmooth : ContDiff ℝ (⊤ : ℕ∞) x) (hderiv : ∀ θ : ℝ, deriv x θ ≠ 0)
    (hlocal : IsLocalHomeomorph x)
    (hshift : ∀ a : ℝ, ∃ A : ℝ ≃ᵃ[ℝ] ℝ, ∀ θ : ℝ, x (θ + a) = A (x θ)) :
    IsInvariantAffineDevelopingMapCircle x := by
  refine ⟨⟨hsmooth, hderiv, hlocal, fun γ hγ heq ↦ ?_⟩,
    fun g ↦ ⟨circle_exists_lift g, fun F hF heq ↦ ?_⟩⟩
  · have heq' : Circle.exp ∘ γ = (fun z ↦ 1 * z) ∘ Circle.exp :=
      funext fun t ↦ (congrFun heq t).trans (one_mul _).symm
    obtain ⟨A, hA⟩ := hshift (γ 0)
    exact ⟨A, fun θ ↦ by rw [circle_lift_add_const hγ 1 heq' θ, hA θ]⟩
  · obtain ⟨A, hA⟩ := hshift (F 0)
    exact ⟨A, fun θ ↦ by rw [circle_lift_add_const hF g heq θ, hA θ]⟩

private lemma affineEquiv_real_eq_mul_add (A : ℝ ≃ᵃ[ℝ] ℝ) :
    ∃ a b : ℝ, a ≠ 0 ∧ ∀ t : ℝ, A t = a * t + b := by
  refine ⟨A.linear 1, A 0, ?_, fun t ↦ ?_⟩
  · intro h0
    have h1 : A.linear 1 = A.linear 0 := by rw [h0, map_zero]
    exact one_ne_zero (A.linear.injective h1)
  · have h1 := A.map_vadd (0 : ℝ) t
    simp only [vadd_eq_add, add_zero] at h1
    rw [h1]
    have hlin : A.linear t = t * A.linear 1 := by
      simpa only [smul_eq_mul, mul_one] using A.linear.map_smul t (1 : ℝ)
    linarith

private lemma invariantAffineDevelopingMapCircle_deriv_exp (x : ℝ → ℝ)
    (hx : IsInvariantAffineDevelopingMapCircle x) :
    ∃ c : ℝ, ∀ θ : ℝ, deriv x θ = deriv x 0 * Real.exp (c * θ) := by
  rcases hx with ⟨⟨hsmooth, hderiv, _, _⟩, hinv⟩
  have hshift : ∀ a : ℝ, ∃ m b : ℝ, m ≠ 0 ∧ ∀ θ : ℝ, x (θ + a) = m * x θ + b := by
    intro a
    obtain ⟨A, hA⟩ := (hinv (Circle.exp a)).2 (fun θ ↦ θ + a)
      (continuous_id.add continuous_const) (by ext θ; simp [Circle.exp_add, mul_comm])
    obtain ⟨m, b, hm, hmb⟩ := affineEquiv_real_eq_mul_add A
    exact ⟨m, b, hm, fun θ ↦ (hA θ).trans (hmb (x θ))⟩
  have hd_diff : Differentiable ℝ x := hsmooth.differentiable (by decide)
  have hderiv_diff : Differentiable ℝ (deriv x) :=
    (contDiff_infty_iff_deriv.mp hsmooth).2.differentiable (by decide)
  have hderiv_mul : ∀ a θ : ℝ, deriv x (θ + a) * deriv x 0 = deriv x a * deriv x θ := by
    intro a θ
    obtain ⟨m, b, _, hmb⟩ := hshift a
    have hd_shift : ∀ t : ℝ, deriv x (t + a) = m * deriv x t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ x (s + a)) (deriv x (t + a)) t := by
        have hc := (hd_diff (t + a)).hasDerivAt.comp t ((hasDerivAt_id' t).add_const a)
        simpa only [Function.comp_def, mul_one] using hc
      have h2 : HasDerivAt (fun s : ℝ ↦ m * x s + b) (m * deriv x t) t :=
        ((hd_diff t).hasDerivAt.const_mul m).add_const b
      exact h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall hmb))
    have h0 : deriv x a = m * deriv x 0 := by simpa using hd_shift 0
    rw [hd_shift θ, h0]
    ring
  let f : ℝ → ℝ := fun θ ↦ deriv x θ / deriv x 0
  have hf_diff : Differentiable ℝ f := hderiv_diff.div_const _
  have hf_mul : ∀ a θ : ℝ, f (θ + a) = f a * f θ := fun a θ ↦ by
    dsimp only [f]
    have h0 := hderiv 0
    have hm := hderiv_mul a θ
    field_simp [h0]
    linarith
  have hf0 : f 0 = 1 := div_self (hderiv 0)
  set c : ℝ := deriv f 0
  have hf_ode : ∀ θ : ℝ, deriv f θ = c * f θ := fun θ ↦ by
    have h1 : HasDerivAt (fun a : ℝ ↦ f (θ + a)) (deriv f θ) 0 := by
      have hfθ : HasDerivAt f (deriv f θ) (θ + 0) := by
        simpa only [add_zero] using (hf_diff θ).hasDerivAt
      have hc := hfθ.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add θ)
      simpa only [Function.comp_def, mul_one] using hc
    have h2 : HasDerivAt (fun a : ℝ ↦ f a * f θ) (c * f θ) 0 :=
      (hf_diff 0).hasDerivAt.mul_const (f θ)
    exact h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun a ↦ hf_mul a θ))
  have hf_exp : ∀ θ : ℝ, f θ = Real.exp (c * θ) := fun θ ↦ by
    let g : ℝ → ℝ := fun t ↦ Real.exp (-(c * t)) * f t
    have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := fun t ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(c * s)))
          (Real.exp (-(c * t)) * (-c)) t := by
        simpa using HasDerivAt.exp (((hasDerivAt_id t).const_mul c).neg)
      have hd2 : HasDerivAt f (c * f t) t := hf_ode t ▸ (hf_diff t).hasDerivAt
      have h0 : Real.exp (-(c * t)) * (-c) * f t + Real.exp (-(c * t)) * (c * f t) = 0 := by
        ring
      rw [← h0]
      exact hd1.mul hd2
    have hconst : g θ = g 0 :=
      is_const_of_deriv_eq_zero (fun t ↦ (hg_deriv t).differentiableAt)
        (fun t ↦ (hg_deriv t).deriv) θ 0
    dsimp [g] at hconst
    rw [mul_zero, neg_zero, Real.exp_zero, one_mul, hf0] at hconst
    calc f θ = Real.exp (c * θ) * (Real.exp (-(c * θ)) * f θ) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ = Real.exp (c * θ) := by rw [hconst, mul_one]
  refine ⟨c, fun θ ↦ ?_⟩
  have h1 := hf_exp θ
  dsimp only [f] at h1
  rw [div_eq_iff (hderiv 0)] at h1
  linarith

/-- Complete classification of `S¹`-invariant affine structures on the circle `S¹` (Goldman):
a function `x : ℝ → ℝ` is an `S¹`-invariant affine developing map on `S¹` if and only if it is
post-equivalent via an affine automorphism `A ∈ Aff(ℝ)` to either the Euclidean developing map
`θ ↦ θ` or an exponential Hopf developing map `θ ↦ exp(c θ)` (`c ≠ 0`). -/
theorem isInvariantAffineDevelopingMapCircle_iff (x : ℝ → ℝ) :
    IsInvariantAffineDevelopingMapCircle x ↔
      (∃ A : ℝ ≃ᵃ[ℝ] ℝ, ∀ θ : ℝ, x θ = A θ) ∨
      (∃ (c : ℝ) (_ : c ≠ 0) (A : ℝ ≃ᵃ[ℝ] ℝ), ∀ θ : ℝ, x θ = A (Real.exp (c * θ))) := by
  constructor
  · intro hx
    obtain ⟨c, hx_deriv⟩ := invariantAffineDevelopingMapCircle_deriv_exp x hx
    have hd_diff : Differentiable ℝ x := hx.1.1.differentiable (by decide)
    have hderiv : ∀ θ : ℝ, deriv x θ ≠ 0 := hx.1.2.1
    by_cases hc : c = 0
    · left
      have hx_lin : ∀ θ : ℝ, x θ = deriv x 0 * θ + x 0 := fun θ ↦ by
        let g : ℝ → ℝ := fun t ↦ x t - deriv x 0 * t
        have hg : ∀ t : ℝ, HasDerivAt g 0 t := fun t ↦ by
          have h1 : HasDerivAt x (deriv x 0) t := by
            have := hx_deriv t
            rw [hc, zero_mul, Real.exp_zero, mul_one] at this
            exact this ▸ (hd_diff t).hasDerivAt
          have h2 : HasDerivAt (fun s : ℝ ↦ deriv x 0 * s) (deriv x 0) t := by
            simpa using (hasDerivAt_id' t).const_mul (deriv x 0)
          rw [← sub_self (deriv x 0)]
          exact h1.sub h2
        have hconst : g θ = g 0 :=
          is_const_of_deriv_eq_zero (fun t ↦ (hg t).differentiableAt) (fun t ↦ (hg t).deriv) θ 0
        dsimp [g] at hconst
        linarith
      refine ⟨(LinearEquiv.smulOfNeZero ℝ ℝ (deriv x 0) (hderiv 0)).toAffineEquiv.trans
        (AffineEquiv.constVAdd ℝ ℝ (x 0)), fun θ ↦ ?_⟩
      simp only [AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv,
        LinearEquiv.smulOfNeZero_apply, smul_eq_mul, AffineEquiv.constVAdd_apply, vadd_eq_add]
      linarith [hx_lin θ]
    · right
      let k : ℝ := deriv x 0 / c
      have hk : k ≠ 0 := div_ne_zero (hderiv 0) hc
      have hx_exp : ∀ θ : ℝ, x θ = k * Real.exp (c * θ) + (x 0 - k) := fun θ ↦ by
        let g : ℝ → ℝ := fun t ↦ x t - k * Real.exp (c * t)
        have hg : ∀ t : ℝ, HasDerivAt g 0 t := fun t ↦ by
          have h1 : HasDerivAt x (deriv x 0 * Real.exp (c * t)) t :=
            hx_deriv t ▸ (hd_diff t).hasDerivAt
          have h2 : HasDerivAt (fun s : ℝ ↦ k * Real.exp (c * s))
              (deriv x 0 * Real.exp (c * t)) t := by
            have hd := (HasDerivAt.exp ((hasDerivAt_id' t).const_mul c)).const_mul k
            have hval : k * (Real.exp (c * t) * (c * 1)) = deriv x 0 * Real.exp (c * t) := by
              dsimp [k]; field_simp [hc]
            rwa [hval] at hd
          rw [← sub_self (deriv x 0 * Real.exp (c * t))]
          exact h1.sub h2
        have hconst : g θ = g 0 :=
          is_const_of_deriv_eq_zero (fun t ↦ (hg t).differentiableAt) (fun t ↦ (hg t).deriv) θ 0
        dsimp [g] at hconst
        rw [mul_zero, Real.exp_zero, mul_one] at hconst
        linarith
      refine ⟨c, hc, (LinearEquiv.smulOfNeZero ℝ ℝ k hk).toAffineEquiv.trans
        (AffineEquiv.constVAdd ℝ ℝ (x 0 - k)), fun θ ↦ ?_⟩
      simp only [AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv,
        LinearEquiv.smulOfNeZero_apply, smul_eq_mul, AffineEquiv.constVAdd_apply, vadd_eq_add]
      linarith [hx_exp θ]
  · rintro (⟨A, hA⟩ | ⟨c, hc, A, hA⟩)
    · obtain ⟨m, b, hm, hmb⟩ := affineEquiv_real_eq_mul_add A
      have hx_eq : x = fun θ ↦ m * θ + b := funext fun θ ↦ (hA θ).trans (hmb θ)
      rw [hx_eq]
      refine isInvariantAffineDevelopingMapCircle_of_shift _
        ((contDiff_const.mul contDiff_id).add contDiff_const)
        (fun θ ↦ by
          have hd : HasDerivAt (fun t : ℝ ↦ m * t + b) m θ := by
            simpa using ((hasDerivAt_id θ).const_mul m).add_const b
          rw [hd.deriv]; exact hm)
        (((Homeomorph.mulLeft₀ m hm).trans (Homeomorph.addRight b)).isLocalHomeomorph)
        (fun a ↦ ⟨AffineEquiv.constVAdd ℝ ℝ (m * a), fun θ ↦ by
          simp only [AffineEquiv.constVAdd_apply, vadd_eq_add]; ring⟩)
    · obtain ⟨m, b, hm, hmb⟩ := affineEquiv_real_eq_mul_add A
      have hx_eq : x = fun θ ↦ m * Real.exp (c * θ) + b :=
        funext fun θ ↦ (hA θ).trans (hmb (Real.exp (c * θ)))
      rw [hx_eq]
      refine isInvariantAffineDevelopingMapCircle_of_shift _
        ((contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).add
          contDiff_const)
        (fun θ ↦ by
          have hd : HasDerivAt (fun t : ℝ ↦ m * Real.exp (c * t) + b)
              (m * (Real.exp (c * θ) * c)) θ := by
            simpa using ((HasDerivAt.exp ((hasDerivAt_id θ).const_mul c)).const_mul m).add_const b
          rw [hd.deriv]
          exact mul_ne_zero hm (mul_ne_zero (Real.exp_ne_zero _) hc))
        ((((Homeomorph.mulLeft₀ m hm).trans (Homeomorph.addRight b)).isLocalHomeomorph.comp
          Real.isOpenEmbedding_exp.isLocalHomeomorph).comp
            (Homeomorph.mulLeft₀ c hc).isLocalHomeomorph)
        (fun a ↦ ⟨(LinearEquiv.smulOfNeZero ℝ ℝ (Real.exp (c * a))
          (Real.exp_ne_zero _)).toAffineEquiv.trans
          (AffineEquiv.constVAdd ℝ ℝ (b * (1 - Real.exp (c * a)))), fun θ ↦ by
            simp only [AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv,
              LinearEquiv.smulOfNeZero_apply, smul_eq_mul, AffineEquiv.constVAdd_apply, vadd_eq_add,
              mul_add, Real.exp_add]
            ring⟩)

/-- The canonical Euclidean developing map `θ ↦ θ` and every exponential developing map
`θ ↦ exp(c θ)` (`c ≠ 0`) define `S¹`-invariant affine structures on the circle `S¹`. -/
theorem invariant_affine_structures_on_circle :
    IsInvariantAffineDevelopingMapCircle (fun θ : ℝ ↦ θ) ∧
    ∀ c : ℝ, c ≠ 0 → IsInvariantAffineDevelopingMapCircle (fun θ : ℝ ↦ Real.exp (c * θ)) :=
  ⟨(isInvariantAffineDevelopingMapCircle_iff _).mpr (Or.inl ⟨AffineEquiv.refl ℝ ℝ, fun _ ↦ rfl⟩),
   fun c hc ↦ (isInvariantAffineDevelopingMapCircle_iff _).mpr
     (Or.inr ⟨c, hc, AffineEquiv.refl ℝ ℝ, fun _ ↦ rfl⟩)⟩

/-- Negative witness distinguishing `IsAffineDevelopingMapCircle` from
`IsInvariantAffineDevelopingMapCircle`: the map `x(θ) = 2 θ + sin θ` defines a valid affine
structure on `S¹` that is not `S¹`-invariant. -/
theorem exists_affineDevelopingMapCircle_not_invariant :
    ∃ x : ℝ → ℝ, IsAffineDevelopingMapCircle x ∧ ¬IsInvariantAffineDevelopingMapCircle x := by
  let x : ℝ → ℝ := fun θ ↦ 2 * θ + Real.sin θ
  have hx_deriv : ∀ θ : ℝ, HasDerivAt x (2 + Real.cos θ) θ := fun θ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 θ := by
      simpa using (hasDerivAt_id' θ).const_mul (2 : ℝ)
    exact h1.add (Real.hasDerivAt_sin θ)
  have hx_pos : ∀ θ : ℝ, 0 < 2 + Real.cos θ := fun θ ↦ by linarith [Real.neg_one_le_cos θ]
  have hx_strict : StrictMono x :=
    strictMono_of_deriv_pos fun θ ↦ (hx_deriv θ).deriv ▸ hx_pos θ
  have hx_cont : Continuous x := (continuous_const.mul continuous_id).add Real.continuous_sin
  have hx_surj : Function.Surjective x := fun y ↦ by
    have hlow : x ((y - 1) / 2) ≤ y := by
      dsimp [x]; linarith [Real.sin_le_one ((y - 1) / 2)]
    have hhigh : y ≤ x ((y + 1) / 2) := by
      dsimp [x]; linarith [Real.neg_one_le_sin ((y + 1) / 2)]
    have hle : (y - 1) / 2 ≤ (y + 1) / 2 := by linarith
    obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc hle hx_cont.continuousOn ⟨hlow, hhigh⟩
    exact ⟨θ, hθ⟩
  have hx_homeo : IsLocalHomeomorph x :=
    (hx_strict.orderIsoOfSurjective x hx_surj).toHomeomorph.isLocalHomeomorph
  have hx_aff : IsAffineDevelopingMapCircle x := by
    refine ⟨(contDiff_const.mul contDiff_id).add Real.contDiff_sin,
      fun θ ↦ ((hx_deriv θ).deriv ▸ hx_pos θ).ne', hx_homeo, fun γ hγ heq ↦ ?_⟩
    have hconst := circle_lift_add_const hγ 1 (by
      funext t
      simpa only [Function.comp_apply, one_mul] using congrFun heq t)
    have h2pi : Circle.exp (γ 0) = 1 := by
      have h0 := congrFun heq 0
      simpa using h0
    have hexp : Complex.exp ((γ 0 : ℝ) * Complex.I) = 1 := by
      have h1' := congr_arg Subtype.val h2pi
      simpa [Circle.coe_exp] using h1'
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
    have hγ0 : γ 0 = k * (2 * Real.pi) :=
      Complex.ofReal_injective
        (mul_right_cancel₀ Complex.I_ne_zero (by push_cast; linear_combination hk))
    refine ⟨AffineEquiv.constVAdd ℝ ℝ (2 * (γ 0)), fun θ ↦ ?_⟩
    simp only [x, hconst θ, AffineEquiv.constVAdd_apply, vadd_eq_add]
    have hsin : Real.sin (θ + γ 0) = Real.sin θ := by
      rw [hγ0, Real.sin_add_int_mul_two_pi]
    rw [hsin]; ring
  refine ⟨x, hx_aff, fun hinv ↦ ?_⟩
  rcases (isInvariantAffineDevelopingMapCircle_iff x).mp hinv with ⟨A, hA⟩ | ⟨c, hc, A, hA⟩
  · obtain ⟨m, b, _, hmb⟩ := affineEquiv_real_eq_mul_add A
    have h0 : x 0 = b := by simpa [x] using (hA 0).trans (hmb 0)
    have hpi : x Real.pi = m * Real.pi + b := (hA Real.pi).trans (hmb Real.pi)
    have hhalf : x (Real.pi / 2) = m * (Real.pi / 2) + b :=
      (hA (Real.pi / 2)).trans (hmb (Real.pi / 2))
    simp only [x, Real.sin_zero, Real.sin_pi, Real.sin_pi_div_two] at h0 hpi hhalf
    linarith
  · obtain ⟨m, b, _, hmb⟩ := affineEquiv_real_eq_mul_add A
    have hderiv_eq : ∀ θ : ℝ, 2 + Real.cos θ = m * c * Real.exp (c * θ) := fun θ ↦ by
      have h1 := hx_deriv θ
      have h2 : HasDerivAt (fun t : ℝ ↦ m * Real.exp (c * t) + b)
          (m * c * Real.exp (c * θ)) θ := by
        have hd := ((HasDerivAt.exp ((hasDerivAt_id' θ).const_mul c)).const_mul m).add_const b
        have hval : m * (Real.exp (c * θ) * (c * 1)) = m * c * Real.exp (c * θ) := by ring
        rwa [hval] at hd
      exact h1.unique (h2.congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ (hA t).trans (hmb (Real.exp (c * t)))))
    have h0 := hderiv_eq 0
    have h2pi := hderiv_eq (2 * Real.pi)
    simp only [Real.cos_zero, Real.cos_two_pi, mul_zero, Real.exp_zero, mul_one] at h0 h2pi
    have hexp1 : Real.exp (c * (2 * Real.pi)) = 1 := by
      have hmc : m * c = 3 := by linarith
      rw [hmc] at h2pi
      linarith
    have hzero : c * (2 * Real.pi) = 0 :=
      Real.exp_injective (hexp1.trans Real.exp_zero.symm)
    rcases mul_eq_zero.mp hzero with hc0 | hpi0
    · exact hc hc0
    · linarith [Real.pi_pos]

end InvariantAffineCircle

end Manifold
