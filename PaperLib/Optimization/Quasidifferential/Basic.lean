module

public import PaperLib.Optimization.VariationalAnalysis.Subderivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Demyanov–Rubinov Quasidifferentials, Support Calculus, and Inf-Stationarity

First-order nonsmooth and nonconvex quasidifferential calculus on general real inner product
spaces following Demyanov and Rubinov:

1. **One-sided directional differentiability and directional derivative**: `HasDirDerivAt`
   (factored onto `VariationalAnalysis.HasDirDerivAt`), `IsDirDifferentiableAt`, and
   `rightDirDeriv`, with uniqueness along `Set.Ioi 0`, positive homogeneity in the direction,
   linearity in the objective, local congruence, and Fréchet / gradient smooth bridges.
2. **Compact convex support and infimum functionals**: `dirSup` and `dirInf` over `Set E`, with
   attainment (`IsGreatest` / `IsLeast`), reflection duality, Minkowski sum, difference, and
   finite-sum additivity, signed scalar multiplication, convex-hull invariance, and
   projection-based inclusion duality (`A ⊆ B ↔ ∀ g, dirSup A g ≤ dirSup B g`) on any real inner
   product space without completeness or finite-dimensionality restrictions.
3. **Demyanov–Rubinov quasidifferentials**: `HasQuasidifferentialAt` and `IsQuasidifferentiableAt`
   pairing nonempty compact convex subdifferentials and superdifferentials, max-plus-min
   attainment, shift non-uniqueness, and difference-set equivalence.
4. **Smooth functions**: `[ {grad}, {0} ]` and `[ {0}, {grad} ]` quasidifferentials from
   `HasFDerivAt`, `HasGradientAt`, and `ContDiffAt ℝ 1`.
5. **Demyanov–Rubinov inf-stationarity and local minimality**: `IsInfStationaryPair` and
   `IsInfStationaryAt`, duality equivalence `-V ⊆ U ↔ ∀ g, 0 ≤ rightDirDeriv Ψ X g`,
   representation-independence, necessary condition at local minimizers, and strict descent
   directions at non-inf-stationary points.
6. **Algebraic calculus rules**: Minkowski sum rule, finite-sum rule, nonnegative and negative
   scalar multiplication (swapping subdifferential and superdifferential for `c < 0`), negation,
   and difference rule.
7. **Benchmark witnesses**: `x ↦ |x|` (inf-stationary at `0`) and `x ↦ |x| - 2 * x` (non-inf-
   stationary at `0`) on `ℝ`, inner-product absolute values `x ↦ |⟪u, x⟫|`, and the genuine
   difference-of-convex saddle cusp `x ↦ |x 0| - |x 1|` on `EuclideanSpace ℝ (Fin 2)` with
   nontrivial segment subdifferential and superdifferential.

## Main declarations

- `Optimization.HasDirDerivAt`, `Optimization.IsDirDifferentiableAt`,
  `Optimization.rightDirDeriv`, `HasFDerivAt.hasDirDerivAt`, `HasGradientAt.hasDirDerivAt`.
- `Optimization.dirSup`, `Optimization.dirInf`, `Optimization.isGreatest_inner_dirSup`,
  `Optimization.isLeast_inner_dirInf`, `Optimization.dirSup_add`, `Optimization.dirInf_add`,
  `Optimization.dirSup_sub`, `Optimization.dirInf_sub`, `Optimization.dirSup_convexHull`,
  `Optimization.dirInf_convexHull`, `Optimization.subset_iff_forall_dirSup_le_of_isBounded`,
  `Optimization.subset_iff_forall_dirSup_le`.
- `Optimization.HasQuasidifferentialAt`, `Optimization.IsQuasidifferentiableAt`,
  `Optimization.HasQuasidifferentialAt.exists_max_min_inner`,
  `Optimization.HasQuasidifferentialAt.shift`,
  `Optimization.HasQuasidifferentialAt.sub_eq_sub`.
- `Optimization.hasQuasidifferentialAt_singleton_sub_of_hasGradientAt`,
  `Optimization.hasQuasidifferentialAt_singleton_super_of_hasGradientAt`,
  `Optimization.hasQuasidifferentialAt_singleton_sub_of_contDiffAt`,
  `Optimization.hasQuasidifferentialAt_singleton_super_of_contDiffAt`,
  `Optimization.isQuasidifferentiableAt_of_contDiffAt`.
- `Optimization.IsInfStationaryPair`, `Optimization.IsInfStationaryAt`,
  `Optimization.hasQuasidifferentialAt_neg_super_subset_sub_iff`,
  `Optimization.HasQuasidifferentialAt.isInfStationaryAt_iff`,
  `IsLocalMinOn.neg_super_subset_sub`, `IsLocalMinOn.isInfStationaryAt`,
  `Optimization.exists_descent_dir_of_not_subset`.
- `Optimization.HasQuasidifferentialAt.add`, `Optimization.HasQuasidifferentialAt.finset_sum`,
  `Optimization.HasQuasidifferentialAt.smul_of_nonneg`,
  `Optimization.HasQuasidifferentialAt.smul_of_neg`,
  `Optimization.HasQuasidifferentialAt.const_smul`,
  `Optimization.HasQuasidifferentialAt.neg`, `Optimization.HasQuasidifferentialAt.sub`.
- `Optimization.hasQuasidifferentialAt_abs_zero`, `Optimization.isInfStationaryAt_abs_zero`,
  `Optimization.hasQuasidifferentialAt_abs_sub_two_mul_zero`,
  `Optimization.not_isInfStationaryAt_abs_sub_two_mul_zero`,
  `Optimization.hasQuasidifferentialAt_abs_inner_zero`,
  `Optimization.hasQuasidifferentialAt_abs_coord_sub_fin2`,
  `Optimization.not_isInfStationaryAt_abs_coord_sub_fin2`.

## References

* Vinesha Peiris, Nadezda Sukhorukova, *Nonsmooth Optimisation and neural networks*,
  arXiv:2503.01860 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped BigOperators Pointwise RealInnerProductSpace Topology

namespace Optimization

/-! ### Private Local Lipschitz Continuity Helpers -/

section PrivateLipschitzGroup
variable {E : Type*} [NormedAddCommGroup E]

private lemma isLocallyLipschitzAt_const (c : ℝ) (x : E) :
    VariationalAnalysis.IsLocallyLipschitzAt (fun _ : E ↦ c) x :=
  VariationalAnalysis.isLocallyLipschitzAt_iff.2
    ⟨0, VariationalAnalysis.isLocallyLipschitzWithAt_iff.2
      ⟨le_rfl, Set.univ, Filter.univ_mem, fun _ _ _ _ ↦ by simp⟩⟩

private lemma isLocallyLipschitzAt_const_smul {f : E → ℝ} {x : E}
    (hf : VariationalAnalysis.IsLocallyLipschitzAt f x) (c : ℝ) :
    VariationalAnalysis.IsLocallyLipschitzAt (c • f) x := by
  obtain ⟨K, hK⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.1 hf
  obtain ⟨hK0, U, hU, hlip⟩ := VariationalAnalysis.isLocallyLipschitzWithAt_iff.1 hK
  refine VariationalAnalysis.isLocallyLipschitzAt_iff.2
    ⟨|c| * K, VariationalAnalysis.isLocallyLipschitzWithAt_iff.2
      ⟨mul_nonneg (abs_nonneg c) hK0, U, hU, fun y hy z hz ↦ ?_⟩⟩
  calc |(c • f) y - (c • f) z|
      = |c * (f y - f z)| := by change |c * f y - c * f z| = _; rw [← mul_sub]
    _ = |c| * |f y - f z| := abs_mul c (f y - f z)
    _ ≤ |c| * (K * ‖y - z‖) := mul_le_mul_of_nonneg_left (hlip y hy z hz) (abs_nonneg c)
    _ = (|c| * K) * ‖y - z‖ := (mul_assoc |c| K ‖y - z‖).symm

private lemma isLocallyLipschitzAt_congr {f₁ f₂ : E → ℝ} {x : E}
    (h : f₁ =ᶠ[𝓝 x] f₂) (hf₁ : VariationalAnalysis.IsLocallyLipschitzAt f₁ x) :
    VariationalAnalysis.IsLocallyLipschitzAt f₂ x := by
  obtain ⟨K, hK⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.1 hf₁
  obtain ⟨hK0, U, hU, hlip⟩ := VariationalAnalysis.isLocallyLipschitzWithAt_iff.1 hK
  refine VariationalAnalysis.isLocallyLipschitzAt_iff.2
    ⟨K, VariationalAnalysis.isLocallyLipschitzWithAt_iff.2
      ⟨hK0, U ∩ {y | f₁ y = f₂ y}, Filter.inter_mem hU h, fun y hy z hz ↦ ?_⟩⟩
  rw [← hy.2, ← hz.2]; exact hlip y hy.1 z hz.1

end PrivateLipschitzGroup

section PrivateLipschitzNormed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma isLocallyLipschitzAt_of_hasStrictFDerivAt {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E}
    (hf : HasStrictFDerivAt f f' x) : VariationalAnalysis.IsLocallyLipschitzAt f x := by
  have hbd : ∀ᶠ p : E × E in 𝓝 (x, x), ‖f p.1 - f p.2 - f' (p.1 - p.2)‖ ≤ 1 * ‖p.1 - p.2‖ :=
    hf.isLittleO.bound one_pos
  rw [nhds_prod_eq] at hbd
  obtain ⟨U₁, hU₁, U₂, hU₂, hsub⟩ := Filter.mem_prod_iff.1 hbd
  refine VariationalAnalysis.isLocallyLipschitzAt_iff.2
    ⟨‖f'‖ + 1, VariationalAnalysis.isLocallyLipschitzWithAt_iff.2
      ⟨by positivity, U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, fun y hy z hz ↦ ?_⟩⟩
  have hp : ‖f y - f z - f' (y - z)‖ ≤ 1 * ‖y - z‖ := hsub (Set.mk_mem_prod hy.1 hz.2)
  rw [Real.norm_eq_abs, one_mul] at hp
  have hfn : |f' (y - z)| ≤ ‖f'‖ * ‖y - z‖ := by
    simpa [Real.norm_eq_abs] using f'.le_opNorm (y - z)
  calc |f y - f z|
      = |(f y - f z - f' (y - z)) + f' (y - z)| := by ring_nf
    _ ≤ |f y - f z - f' (y - z)| + |f' (y - z)| := abs_add_le _ _
    _ ≤ ‖y - z‖ + ‖f'‖ * ‖y - z‖ := add_le_add hp hfn
    _ = (‖f'‖ + 1) * ‖y - z‖ := by ring

end PrivateLipschitzNormed

/-! ### One-Sided Directional Differentiability and Directional Derivative -/

section DirectionalDerivative
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One-sided right directional derivative of `Ψ : E → ℝ` at `X : E` in direction `g : E` with
value `d : ℝ`, factored onto `VariationalAnalysis.HasDirDerivAt`. -/
abbrev HasDirDerivAt (Ψ : E → ℝ) (d : ℝ) (X g : E) : Prop :=
  VariationalAnalysis.HasDirDerivAt Ψ d X g

/-- Logical characterization of `Optimization.HasDirDerivAt` in terms of `HasDerivWithinAt`. -/
@[grind =] theorem hasDirDerivAt_iff {Ψ : E → ℝ} {d : ℝ} {X g : E} :
    HasDirDerivAt Ψ d X g ↔ HasDerivWithinAt (fun t : ℝ ↦ Ψ (X + t • g)) d (Set.Ioi 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self (lt_irrefl (0 : ℝ))]
  exact (tendsto_congr fun t ↦ by simp [slope_def_field]).symm

/-- Definitional unfolding of `Optimization.HasDirDerivAt` in terms of `HasDerivWithinAt`. -/
theorem hasDirDerivAt_def (Ψ : E → ℝ) (d : ℝ) (X g : E) :
    HasDirDerivAt Ψ d X g = HasDerivWithinAt (fun t : ℝ ↦ Ψ (X + t • g)) d (Set.Ioi 0) 0 :=
  propext hasDirDerivAt_iff

/-- Difference-quotient characterization of `HasDirDerivAt` along `𝓝[>] (0 : ℝ)`. -/
theorem hasDirDerivAt_iff_tendsto {Ψ : E → ℝ} {d : ℝ} {X g : E} :
    HasDirDerivAt Ψ d X g ↔
      Tendsto (fun t : ℝ ↦ (Ψ (X + t • g) - Ψ X) / t) (𝓝[>] (0 : ℝ)) (𝓝 d) :=
  Iff.rfl

/-- Uniqueness of the right-hand directional derivative at `X` in direction `g`. -/
theorem HasDirDerivAt.unique {Ψ : E → ℝ} {d₁ d₂ : ℝ} {X g : E}
    (h₁ : HasDirDerivAt Ψ d₁ X g) (h₂ : HasDirDerivAt Ψ d₂ X g) : d₁ = d₂ :=
  VariationalAnalysis.HasDirDerivAt.unique h₁ h₂

/-- In the zero direction `0`, every function has right directional derivative `0`. -/
theorem hasDirDerivAt_zero_dir (Ψ : E → ℝ) (X : E) : HasDirDerivAt Ψ 0 X 0 :=
  VariationalAnalysis.hasDirDerivAt_zero_right Ψ X

/-- Every constant function has right directional derivative `0` in every direction. -/
theorem hasDirDerivAt_const (c : ℝ) (X g : E) :
    HasDirDerivAt (fun _ : E ↦ c) 0 X g :=
  hasDirDerivAt_iff.2 (hasDerivWithinAt_const (0 : ℝ) (Set.Ioi (0 : ℝ)) c)

/-- Local congruence of `HasDirDerivAt` under eventual equality in `𝓝 X`. -/
theorem HasDirDerivAt.congr_of_eventuallyEq {Ψ₁ Ψ₂ : E → ℝ} {d : ℝ} {X g : E}
    (h₁ : HasDirDerivAt Ψ₁ d X g) (hΨ : Ψ₁ =ᶠ[𝓝 X] Ψ₂) : HasDirDerivAt Ψ₂ d X g := by
  rw [hasDirDerivAt_iff] at h₁ ⊢
  have hcont : ContinuousAt (fun t : ℝ ↦ X + t • g) 0 := by fun_prop
  have hev : (fun t : ℝ ↦ Ψ₂ (X + t • g)) =ᶠ[𝓝 (0 : ℝ)] (fun t : ℝ ↦ Ψ₁ (X + t • g)) :=
    (by simpa using hcont.tendsto : Tendsto (fun t : ℝ ↦ X + t • g) (𝓝 0) (𝓝 X)).eventually
      hΨ.symm
  exact h₁.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds)
    (by simpa using hΨ.symm.self_of_nhds)

/-- Positive homogeneity of `HasDirDerivAt` in the direction `g` for `0 ≤ c`. -/
theorem HasDirDerivAt.smul_dir {Ψ : E → ℝ} {d : ℝ} {X g : E}
    (h : HasDirDerivAt Ψ d X g) {c : ℝ} (hc : 0 ≤ c) :
    HasDirDerivAt Ψ (c * d) X (c • g) := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp
  · exact VariationalAnalysis.HasDirDerivAt.smul_right_of_pos h hcpos

/-- Addition rule for `HasDirDerivAt`. -/
theorem HasDirDerivAt.add {Ψ₁ Ψ₂ : E → ℝ} {d₁ d₂ : ℝ} {X g : E}
    (h₁ : HasDirDerivAt Ψ₁ d₁ X g) (h₂ : HasDirDerivAt Ψ₂ d₂ X g) :
    HasDirDerivAt (Ψ₁ + Ψ₂) (d₁ + d₂) X g :=
  hasDirDerivAt_iff.2 (HasDerivWithinAt.add (hasDirDerivAt_iff.1 h₁) (hasDirDerivAt_iff.1 h₂))

/-- Negation rule for `HasDirDerivAt`. -/
theorem HasDirDerivAt.neg {Ψ : E → ℝ} {d : ℝ} {X g : E}
    (h : HasDirDerivAt Ψ d X g) : HasDirDerivAt (-Ψ) (-d) X g :=
  hasDirDerivAt_iff.2 (HasDerivWithinAt.neg (hasDirDerivAt_iff.1 h))

/-- Subtraction rule for `HasDirDerivAt`. -/
theorem HasDirDerivAt.sub {Ψ₁ Ψ₂ : E → ℝ} {d₁ d₂ : ℝ} {X g : E}
    (h₁ : HasDirDerivAt Ψ₁ d₁ X g) (h₂ : HasDirDerivAt Ψ₂ d₂ X g) :
    HasDirDerivAt (Ψ₁ - Ψ₂) (d₁ - d₂) X g :=
  hasDirDerivAt_iff.2 (HasDerivWithinAt.sub (hasDirDerivAt_iff.1 h₁) (hasDirDerivAt_iff.1 h₂))

/-- Scalar multiplication rule for `HasDirDerivAt`. -/
theorem HasDirDerivAt.const_smul {Ψ : E → ℝ} {d : ℝ} {X g : E}
    (h : HasDirDerivAt Ψ d X g) (c : ℝ) : HasDirDerivAt (c • Ψ) (c * d) X g :=
  hasDirDerivAt_iff.2 (HasDerivWithinAt.const_mul c (hasDirDerivAt_iff.1 h))

/-- Pointwise constant multiplication rule for `HasDirDerivAt`. -/
theorem HasDirDerivAt.const_mul {Ψ : E → ℝ} {d : ℝ} {X g : E}
    (h : HasDirDerivAt Ψ d X g) (c : ℝ) : HasDirDerivAt (fun y ↦ c * Ψ y) (c * d) X g :=
  hasDirDerivAt_iff.2 (HasDerivWithinAt.const_mul c (hasDirDerivAt_iff.1 h))

/-- Constant left-addition rule for `HasDirDerivAt`. -/
theorem HasDirDerivAt.const_add {Ψ : E → ℝ} {d : ℝ} {X g : E}
    (h : HasDirDerivAt Ψ d X g) (c : ℝ) : HasDirDerivAt (fun y ↦ c + Ψ y) d X g := by
  simpa using (hasDirDerivAt_const c X g).add h

/-- Constant right-addition rule for `HasDirDerivAt`. -/
theorem HasDirDerivAt.add_const {Ψ : E → ℝ} {d : ℝ} {X g : E}
    (h : HasDirDerivAt Ψ d X g) (c : ℝ) : HasDirDerivAt (fun y ↦ Ψ y + c) d X g := by
  simpa using h.add (hasDirDerivAt_const c X g)

/-- Constant subtraction rule for `HasDirDerivAt`. -/
theorem HasDirDerivAt.sub_const {Ψ : E → ℝ} {d : ℝ} {X g : E}
    (h : HasDirDerivAt Ψ d X g) (c : ℝ) : HasDirDerivAt (fun y ↦ Ψ y - c) d X g := by
  simpa using h.sub (hasDirDerivAt_const c X g)

/-- Finite-sum rule for `HasDirDerivAt`. -/
theorem HasDirDerivAt.finset_sum {ι : Type*} (s : Finset ι) {Ψ : ι → E → ℝ} {d : ι → ℝ} {X g : E}
    (h : ∀ i ∈ s, HasDirDerivAt (Ψ i) (d i) X g) :
    HasDirDerivAt (fun y ↦ ∑ i ∈ s, Ψ i y) (∑ i ∈ s, d i) X g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have heq : (fun y ↦ ∑ i ∈ insert a t, Ψ i y) =
        (Ψ a) + (fun y ↦ ∑ i ∈ t, Ψ i y) := funext fun y ↦ Finset.sum_insert hat
    rw [heq, Finset.sum_insert hat]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Smooth Fréchet bridge: if `Ψ` has Fréchet derivative `f'` at `X`, then `Ψ` has right-hand
directional derivative `f' g` in every direction `g : E`. -/
theorem _root_.HasFDerivAt.hasDirDerivAt {Ψ : E → ℝ} {f' : E →L[ℝ] ℝ} {X : E}
    (hf : HasFDerivAt Ψ f' X) (g : E) : HasDirDerivAt Ψ (f' g) X g :=
  VariationalAnalysis.hasDirDerivAt_of_hasFDerivAt hf g

/-- Smooth Hilbert-space gradient bridge: if `Ψ` has gradient `grad` at `X`, then `Ψ` has
right-hand directional derivative `⟪grad, g⟫` in every direction `g : E`. -/
theorem _root_.HasGradientAt.hasDirDerivAt [CompleteSpace E] {Ψ : E → ℝ} {grad X : E}
    (hg : HasGradientAt Ψ grad X) (g : E) : HasDirDerivAt Ψ ⟪grad, g⟫ X g := by
  simpa [InnerProductSpace.toDual_apply_apply] using
    (hasGradientAt_iff_hasFDerivAt.1 hg).hasDirDerivAt g

/-- One-sided directional differentiability of `Ψ : E → ℝ` at `X : E`: `Ψ` admits a right-hand
directional derivative in every direction `g : E`. -/
@[expose] def IsDirDifferentiableAt (Ψ : E → ℝ) (X : E) : Prop :=
  ∀ g : E, ∃ d : ℝ, HasDirDerivAt Ψ d X g

/-- Definitional unfolding of `Optimization.IsDirDifferentiableAt`. -/
theorem isDirDifferentiableAt_def (Ψ : E → ℝ) (X : E) :
    IsDirDifferentiableAt Ψ X = ∀ g : E, ∃ d : ℝ, HasDirDerivAt Ψ d X g := rfl

/-- Logical characterization of `Optimization.IsDirDifferentiableAt`. -/
@[simp, grind =] theorem isDirDifferentiableAt_iff {Ψ : E → ℝ} {X : E} :
    IsDirDifferentiableAt Ψ X ↔ ∀ g : E, ∃ d : ℝ, HasDirDerivAt Ψ d X g := Iff.rfl

/-- The one-sided right directional derivative `Ψ'(X, g)` of `Ψ : E → ℝ` at `X : E` in direction
`g : E`, defined as `derivWithin (fun t : ℝ ↦ Ψ (X + t • g)) (Set.Ioi 0) 0`. -/
@[expose] noncomputable def rightDirDeriv (Ψ : E → ℝ) (X g : E) : ℝ :=
  derivWithin (fun t : ℝ ↦ Ψ (X + t • g)) (Set.Ioi 0) 0

/-- Definitional unfolding of `Optimization.rightDirDeriv`. -/
theorem rightDirDeriv_def (Ψ : E → ℝ) (X g : E) :
    rightDirDeriv Ψ X g = derivWithin (fun t : ℝ ↦ Ψ (X + t • g)) (Set.Ioi 0) 0 := rfl

/-- If `HasDirDerivAt Ψ d X g`, then `rightDirDeriv Ψ X g = d`. -/
theorem HasDirDerivAt.rightDirDeriv_eq {Ψ : E → ℝ} {d : ℝ} {X g : E}
    (h : HasDirDerivAt Ψ d X g) : rightDirDeriv Ψ X g = d :=
  (hasDirDerivAt_iff.1 h).derivWithin (uniqueDiffWithinAt_Ioi (0 : ℝ))

/-- When `Ψ` has right-hand directional derivative `d` at `X` in direction `g`,
`Optimization.rightDirDeriv` agrees with `VariationalAnalysis.dirDeriv`. -/
theorem HasDirDerivAt.rightDirDeriv_eq_dirDeriv {Ψ : E → ℝ} {d : ℝ} {X g : E}
    (h : HasDirDerivAt Ψ d X g) :
    rightDirDeriv Ψ X g = VariationalAnalysis.dirDeriv Ψ X g := by
  rw [h.rightDirDeriv_eq, VariationalAnalysis.HasDirDerivAt.dirDeriv_eq h]

/-- If `Ψ` is directionally differentiable at `X`, then `rightDirDeriv Ψ X g` is its right-hand
directional derivative in every direction `g : E`. -/
theorem IsDirDifferentiableAt.hasDirDerivAt {Ψ : E → ℝ} {X : E}
    (h : IsDirDifferentiableAt Ψ X) (g : E) :
    HasDirDerivAt Ψ (rightDirDeriv Ψ X g) X g := by
  obtain ⟨d, hd⟩ := h g; rwa [hd.rightDirDeriv_eq]

/-- In direction `0`, `rightDirDeriv Ψ X 0` vanishes identically. -/
@[simp, grind =] theorem rightDirDeriv_zero_dir (Ψ : E → ℝ) (X : E) :
    rightDirDeriv Ψ X 0 = 0 := (hasDirDerivAt_zero_dir Ψ X).rightDirDeriv_eq

/-- Positive homogeneity of `rightDirDeriv` in the direction `g` when `Ψ` is directionally
differentiable at `X`. -/
theorem IsDirDifferentiableAt.rightDirDeriv_smul_dir {Ψ : E → ℝ} {X : E}
    (h : IsDirDifferentiableAt Ψ X) (g : E) {c : ℝ} (hc : 0 ≤ c) :
    rightDirDeriv Ψ X (c • g) = c * rightDirDeriv Ψ X g :=
  ((h.hasDirDerivAt g).smul_dir hc).rightDirDeriv_eq

end DirectionalDerivative

/-! ### Pointwise Finite-Sum Helpers and Support / Infimum Functionals -/

section PointwiseFinsetSum

/-- Pointwise finite-sum nonemptiness for families of nonempty sets. -/
theorem nonempty_finset_sum {E : Type*} [AddCommMonoid E] {ι : Type*} (s : Finset ι)
    {F : ι → Set E} (hne : ∀ i ∈ s, (F i).Nonempty) : (∑ i ∈ s, F i).Nonempty := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, ← Set.singleton_zero]; exact Set.singleton_nonempty 0
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact (hne a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hne i (Finset.mem_insert_of_mem hi))

/-- Pointwise finite-sum compactness for families of compact sets. -/
theorem isCompact_finset_sum {E : Type*} [NormedAddCommGroup E] {ι : Type*} (s : Finset ι)
    {F : ι → Set E} (hcomp : ∀ i ∈ s, IsCompact (F i)) : IsCompact (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, ← Set.singleton_zero]; exact isCompact_singleton
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact (hcomp a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hcomp i (Finset.mem_insert_of_mem hi))

/-- Pointwise finite-sum convexity for families of convex sets. -/
theorem convex_finset_sum {E : Type*} [AddCommMonoid E] [Module ℝ E] {ι : Type*} (s : Finset ι)
    {F : ι → Set E} (hconv : ∀ i ∈ s, Convex ℝ (F i)) : Convex ℝ (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, ← Set.singleton_zero]; exact convex_singleton 0
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact (hconv a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hconv i (Finset.mem_insert_of_mem hi))

end PointwiseFinsetSum

section SupportCalculus
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Upper directional support functional `sSup ((fun μ ↦ ⟪μ, g⟫) '' U)` of `U : Set E` in
direction `g : E`. -/
@[expose] noncomputable def dirSup (U : Set E) (g : E) : ℝ := sSup ((fun μ : E ↦ ⟪μ, g⟫) '' U)

/-- Definitional unfolding of `Optimization.dirSup`. -/
theorem dirSup_def (U : Set E) (g : E) : dirSup U g = sSup ((fun μ : E ↦ ⟪μ, g⟫) '' U) := rfl

/-- Lower directional infimum functional `sInf ((fun ν ↦ ⟪ν, g⟫) '' V)` of `V : Set E` in
direction `g : E`. -/
@[expose] noncomputable def dirInf (V : Set E) (g : E) : ℝ := sInf ((fun ν : E ↦ ⟪ν, g⟫) '' V)

/-- Definitional unfolding of `Optimization.dirInf`. -/
theorem dirInf_def (V : Set E) (g : E) : dirInf V g = sInf ((fun ν : E ↦ ⟪ν, g⟫) '' V) := rfl

private lemma bddAbove_image_inner_of_isBounded {U : Set E} (hU : Bornology.IsBounded U) (g : E) :
    BddAbove ((fun μ : E ↦ ⟪μ, g⟫) '' U) := by
  obtain ⟨R, hR⟩ := hU.exists_norm_le
  refine ⟨max R 0 * ‖g‖, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (real_inner_le_norm μ g).trans
    (mul_le_mul_of_nonneg_right ((hR μ hμ).trans (le_max_left R 0)) (norm_nonneg g))

/-- On a nonempty compact set `U`, `dirSup U g` is the greatest element of
`((fun μ ↦ ⟪μ, g⟫) '' U)`. -/
theorem isGreatest_inner_dirSup {U : Set E} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (g : E) : IsGreatest ((fun μ : E ↦ ⟪μ, g⟫) '' U) (dirSup U g) := by
  have himg_comp : IsCompact ((fun μ : E ↦ ⟪μ, g⟫) '' U) :=
    hU_comp.image (continuous_id.inner continuous_const)
  exact ⟨himg_comp.sSup_mem (hU_ne.image _), fun _ hx ↦ le_csSup himg_comp.bddAbove hx⟩

/-- Attainment of `dirSup U g` on a nonempty compact set `U`. -/
theorem exists_mem_inner_eq_dirSup {U : Set E} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (g : E) : ∃ μ ∈ U, ⟪μ, g⟫ = dirSup U g ∧ ∀ μ' ∈ U, ⟪μ', g⟫ ≤ dirSup U g := by
  obtain ⟨⟨μ, hμU, hμeq⟩, hle⟩ := isGreatest_inner_dirSup hU_ne hU_comp g
  exact ⟨μ, hμU, hμeq, fun μ' hμ' ↦ hle ⟨μ', hμ', rfl⟩⟩

/-- On a nonempty compact set `V`, `dirInf V g` is the least element of
`((fun ν ↦ ⟪ν, g⟫) '' V)`. -/
theorem isLeast_inner_dirInf {V : Set E} (hV_ne : V.Nonempty) (hV_comp : IsCompact V)
    (g : E) : IsLeast ((fun ν : E ↦ ⟪ν, g⟫) '' V) (dirInf V g) := by
  have himg_comp : IsCompact ((fun ν : E ↦ ⟪ν, g⟫) '' V) :=
    hV_comp.image (continuous_id.inner continuous_const)
  exact ⟨himg_comp.sInf_mem (hV_ne.image _), fun _ hx ↦ csInf_le himg_comp.bddBelow hx⟩

/-- Attainment of `dirInf V g` on a nonempty compact set `V`. -/
theorem exists_mem_inner_eq_dirInf {V : Set E} (hV_ne : V.Nonempty) (hV_comp : IsCompact V)
    (g : E) : ∃ ν ∈ V, ⟪ν, g⟫ = dirInf V g ∧ ∀ ν' ∈ V, dirInf V g ≤ ⟪ν', g⟫ := by
  obtain ⟨⟨ν, hνV, hνeq⟩, hle⟩ := isLeast_inner_dirInf hV_ne hV_comp g
  exact ⟨ν, hνV, hνeq, fun ν' hν' ↦ hle ⟨ν', hν', rfl⟩⟩

/-- Support value of a singleton `{μ}` in direction `g`. -/
@[simp, grind =] theorem dirSup_singleton (μ g : E) : dirSup {μ} g = ⟪μ, g⟫ := by
  simp [dirSup_def]

/-- Infimum value of a singleton `{ν}` in direction `g`. -/
@[simp, grind =] theorem dirInf_singleton (ν g : E) : dirInf {ν} g = ⟪ν, g⟫ := by
  simp [dirInf_def]

/-- Support value of the zero set `0 : Set E` in direction `g`. -/
@[simp, grind =] theorem dirSup_zero (g : E) : dirSup (0 : Set E) g = 0 := by
  rw [← Set.singleton_zero, dirSup_singleton, inner_zero_left]

/-- Infimum value of the zero set `0 : Set E` in direction `g`. -/
@[simp, grind =] theorem dirInf_zero (g : E) : dirInf (0 : Set E) g = 0 := by
  rw [← Set.singleton_zero, dirInf_singleton, inner_zero_left]

/-- Reflection duality: `dirInf (-U) g = - dirSup U g`. -/
theorem dirInf_neg_eq_neg_dirSup (U : Set E) (g : E) : dirInf (-U) g = -dirSup U g := by
  have himg : ((fun ν : E ↦ ⟪ν, g⟫) '' (-U)) = -((fun μ : E ↦ ⟪μ, g⟫) '' U) := by
    ext r; simp only [Set.mem_image, Set.mem_neg]
    refine ⟨fun ⟨ν, hν, hr⟩ ↦ ⟨-ν, hν, ?_⟩, fun ⟨μ, hμ, hr⟩ ↦ ⟨-μ, by simpa using hμ, ?_⟩⟩
    · rw [inner_neg_left, hr]
    · rw [inner_neg_left, hr, neg_neg]
  rw [dirInf_def, dirSup_def, himg, Real.sInf_def, neg_neg]

/-- Reflection duality: `dirSup (-V) g = - dirInf V g`. -/
theorem dirSup_neg_eq_neg_dirInf (V : Set E) (g : E) : dirSup (-V) g = -dirInf V g := by
  have h := dirInf_neg_eq_neg_dirSup (-V) g; rw [neg_neg] at h; linarith

/-- Minkowski sum additivity of `dirSup` on nonempty compact sets. -/
theorem dirSup_add {U₁ U₂ : Set E} (hU₁_ne : U₁.Nonempty) (hU₁_comp : IsCompact U₁)
    (hU₂_ne : U₂.Nonempty) (hU₂_comp : IsCompact U₂) (g : E) :
    dirSup (U₁ + U₂) g = dirSup U₁ g + dirSup U₂ g := by
  obtain ⟨μ₁, hμ₁, hμ₁_eq, hμ₁_le⟩ := exists_mem_inner_eq_dirSup hU₁_ne hU₁_comp g
  obtain ⟨μ₂, hμ₂, hμ₂_eq, hμ₂_le⟩ := exists_mem_inner_eq_dirSup hU₂_ne hU₂_comp g
  refine IsGreatest.csSup_eq ⟨⟨μ₁ + μ₂, Set.add_mem_add hμ₁ hμ₂, ?_⟩, ?_⟩
  · dsimp only; rw [inner_add_left, hμ₁_eq, hμ₂_eq]
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Set.mem_add.1 hz
    dsimp only; rw [inner_add_left]; exact add_le_add (hμ₁_le u₁ hu₁) (hμ₂_le u₂ hu₂)

/-- Minkowski sum additivity of `dirInf` on nonempty compact sets. -/
theorem dirInf_add {V₁ V₂ : Set E} (hV₁_ne : V₁.Nonempty) (hV₁_comp : IsCompact V₁)
    (hV₂_ne : V₂.Nonempty) (hV₂_comp : IsCompact V₂) (g : E) :
    dirInf (V₁ + V₂) g = dirInf V₁ g + dirInf V₂ g := by
  obtain ⟨ν₁, hν₁, hν₁_eq, hν₁_le⟩ := exists_mem_inner_eq_dirInf hV₁_ne hV₁_comp g
  obtain ⟨ν₂, hν₂, hν₂_eq, hν₂_le⟩ := exists_mem_inner_eq_dirInf hV₂_ne hV₂_comp g
  refine IsLeast.csInf_eq ⟨⟨ν₁ + ν₂, Set.add_mem_add hν₁ hν₂, ?_⟩, ?_⟩
  · dsimp only; rw [inner_add_left, hν₁_eq, hν₂_eq]
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Set.mem_add.1 hz
    dsimp only; rw [inner_add_left]; exact add_le_add (hν₁_le v₁ hv₁) (hν₂_le v₂ hv₂)

/-- Minkowski difference rule for `dirSup` on nonempty compact sets. -/
theorem dirSup_sub {U V : Set E} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hV_ne : V.Nonempty) (hV_comp : IsCompact V) (g : E) :
    dirSup (U - V) g = dirSup U g - dirInf V g := by
  rw [sub_eq_add_neg, dirSup_add hU_ne hU_comp hV_ne.neg hV_comp.neg g,
    dirSup_neg_eq_neg_dirInf, sub_eq_add_neg]

/-- Minkowski difference rule for `dirInf` on nonempty compact sets. -/
theorem dirInf_sub {V U : Set E} (hV_ne : V.Nonempty) (hV_comp : IsCompact V)
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U) (g : E) :
    dirInf (V - U) g = dirInf V g - dirSup U g := by
  rw [sub_eq_add_neg, dirInf_add hV_ne hV_comp hU_ne.neg hU_comp.neg g,
    dirInf_neg_eq_neg_dirSup, sub_eq_add_neg]

/-- Finite Minkowski-sum additivity of `dirSup` on nonempty compact sets. -/
theorem dirSup_finset_sum {ι : Type*} (s : Finset ι) {F : ι → Set E}
    (hne : ∀ i ∈ s, (F i).Nonempty) (hcomp : ∀ i ∈ s, IsCompact (F i)) (g : E) :
    dirSup (∑ i ∈ s, F i) g = ∑ i ∈ s, dirSup (F i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hne_t : ∀ i ∈ t, (F i).Nonempty := fun i hi ↦ hne i (Finset.mem_insert_of_mem hi)
    have hcomp_t : ∀ i ∈ t, IsCompact (F i) := fun i hi ↦ hcomp i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hat, Finset.sum_insert hat,
      dirSup_add (hne a (Finset.mem_insert_self a t)) (hcomp a (Finset.mem_insert_self a t))
        (nonempty_finset_sum t hne_t) (isCompact_finset_sum t hcomp_t) g, ih hne_t hcomp_t]

/-- Finite Minkowski-sum additivity of `dirInf` on nonempty compact sets. -/
theorem dirInf_finset_sum {ι : Type*} (s : Finset ι) {F : ι → Set E}
    (hne : ∀ i ∈ s, (F i).Nonempty) (hcomp : ∀ i ∈ s, IsCompact (F i)) (g : E) :
    dirInf (∑ i ∈ s, F i) g = ∑ i ∈ s, dirInf (F i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hne_t : ∀ i ∈ t, (F i).Nonempty := fun i hi ↦ hne i (Finset.mem_insert_of_mem hi)
    have hcomp_t : ∀ i ∈ t, IsCompact (F i) := fun i hi ↦ hcomp i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hat, Finset.sum_insert hat,
      dirInf_add (hne a (Finset.mem_insert_self a t)) (hcomp a (Finset.mem_insert_self a t))
        (nonempty_finset_sum t hne_t) (isCompact_finset_sum t hcomp_t) g, ih hne_t hcomp_t]

/-- Nonnegative scalar multiplication rule for `dirSup` on a nonempty compact set. -/
theorem dirSup_smul_of_nonneg {U : Set E} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    {c : ℝ} (hc : 0 ≤ c) (g : E) : dirSup (c • U) g = c * dirSup U g := by
  obtain ⟨μ, hμ, hμ_eq, hμ_le⟩ := exists_mem_inner_eq_dirSup hU_ne hU_comp g
  refine IsGreatest.csSup_eq ⟨⟨c • μ, Set.smul_mem_smul_set hμ, ?_⟩, ?_⟩
  · dsimp only; rw [real_inner_smul_left, hμ_eq]
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨u, hu, rfl⟩ := Set.mem_smul_set.1 hz
    dsimp only; rw [real_inner_smul_left]; exact mul_le_mul_of_nonneg_left (hμ_le u hu) hc

/-- Nonnegative scalar multiplication rule for `dirInf` on a nonempty compact set. -/
theorem dirInf_smul_of_nonneg {V : Set E} (hV_ne : V.Nonempty) (hV_comp : IsCompact V)
    {c : ℝ} (hc : 0 ≤ c) (g : E) : dirInf (c • V) g = c * dirInf V g := by
  obtain ⟨ν, hν, hν_eq, hν_le⟩ := exists_mem_inner_eq_dirInf hV_ne hV_comp g
  refine IsLeast.csInf_eq ⟨⟨c • ν, Set.smul_mem_smul_set hν, ?_⟩, ?_⟩
  · dsimp only; rw [real_inner_smul_left, hν_eq]
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨v, hv, rfl⟩ := Set.mem_smul_set.1 hz
    dsimp only; rw [real_inner_smul_left]; exact mul_le_mul_of_nonneg_left (hν_le v hv) hc

/-- Negative scalar multiplication swaps `dirSup` and `dirInf` on a nonempty compact set. -/
theorem dirSup_smul_of_neg {V : Set E} (hV_ne : V.Nonempty) (hV_comp : IsCompact V)
    {c : ℝ} (hc : c < 0) (g : E) : dirSup (c • V) g = c * dirInf V g := by
  obtain ⟨ν, hν, hν_eq, hν_le⟩ := exists_mem_inner_eq_dirInf hV_ne hV_comp g
  refine IsGreatest.csSup_eq ⟨⟨c • ν, Set.smul_mem_smul_set hν, ?_⟩, ?_⟩
  · dsimp only; rw [real_inner_smul_left, hν_eq]
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨v, hv, rfl⟩ := Set.mem_smul_set.1 hz
    dsimp only; rw [real_inner_smul_left]; exact mul_le_mul_of_nonpos_left (hν_le v hv) hc.le

/-- Negative scalar multiplication swaps `dirInf` and `dirSup` on a nonempty compact set. -/
theorem dirInf_smul_of_neg {U : Set E} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    {c : ℝ} (hc : c < 0) (g : E) : dirInf (c • U) g = c * dirSup U g := by
  obtain ⟨μ, hμ, hμ_eq, hμ_le⟩ := exists_mem_inner_eq_dirSup hU_ne hU_comp g
  refine IsLeast.csInf_eq ⟨⟨c • μ, Set.smul_mem_smul_set hμ, ?_⟩, ?_⟩
  · dsimp only; rw [real_inner_smul_left, hμ_eq]
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨u, hu, rfl⟩ := Set.mem_smul_set.1 hz
    dsimp only; rw [real_inner_smul_left]; exact mul_le_mul_of_nonpos_left (hμ_le u hu) hc.le

/-- Convex-hull invariance of `dirSup` for any nonempty `S : Set E` whose inner-product image in
direction `g` is bounded above. -/
theorem dirSup_convexHull_of_bddAbove {S : Set E} (hS_ne : S.Nonempty) {g : E}
    (hS_bdd : BddAbove ((fun μ : E ↦ ⟪μ, g⟫) '' S)) :
    dirSup (convexHull ℝ S) g = dirSup S g := by
  have hsub : convexHull ℝ S ⊆ {z : E | ⟪z, g⟫ ≤ dirSup S g} := by
    refine convexHull_min (fun s hs ↦ le_csSup hS_bdd ⟨s, hs, rfl⟩) ?_
    intro x hx y hy a b ha hb hab
    change ⟪a • x + b • y, g⟫ ≤ dirSup S g
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    calc a * ⟪x, g⟫ + b * ⟪y, g⟫
        ≤ a * dirSup S g + b * dirSup S g :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = (a + b) * dirSup S g := (add_mul a b (dirSup S g)).symm
      _ = dirSup S g := by rw [hab, one_mul]
  have hco_ne : ((fun μ : E ↦ ⟪μ, g⟫) '' convexHull ℝ S).Nonempty :=
    (hS_ne.mono (subset_convexHull ℝ S)).image _
  have hco_bdd : BddAbove ((fun μ : E ↦ ⟪μ, g⟫) '' convexHull ℝ S) :=
    ⟨dirSup S g, by rintro _ ⟨z, hz, rfl⟩; exact hsub hz⟩
  exact le_antisymm (csSup_le hco_ne (by rintro _ ⟨z, hz, rfl⟩; exact hsub hz))
    (csSup_le_csSup hco_bdd (hS_ne.image _) (Set.image_mono (subset_convexHull ℝ S)))

/-- Convex-hull invariance of `dirSup` for any nonempty compact set `S : Set E`. -/
theorem dirSup_convexHull {S : Set E} (hS_ne : S.Nonempty) (hS_comp : IsCompact S) (g : E) :
    dirSup (convexHull ℝ S) g = dirSup S g :=
  dirSup_convexHull_of_bddAbove hS_ne (bddAbove_image_inner_of_isBounded hS_comp.isBounded g)

/-- Convex-hull invariance of `dirInf` for any nonempty `S : Set E` whose inner-product image in
direction `g` is bounded below. -/
theorem dirInf_convexHull_of_bddBelow {S : Set E} (hS_ne : S.Nonempty) {g : E}
    (hS_bdd : BddBelow ((fun ν : E ↦ ⟪ν, g⟫) '' S)) :
    dirInf (convexHull ℝ S) g = dirInf S g := by
  have hsub : convexHull ℝ S ⊆ {z : E | dirInf S g ≤ ⟪z, g⟫} := by
    refine convexHull_min (fun s hs ↦ csInf_le hS_bdd ⟨s, hs, rfl⟩) ?_
    intro x hx y hy a b ha hb hab
    change dirInf S g ≤ ⟪a • x + b • y, g⟫
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    calc dirInf S g = (a + b) * dirInf S g := by rw [hab, one_mul]
      _ = a * dirInf S g + b * dirInf S g := add_mul a b (dirInf S g)
      _ ≤ a * ⟪x, g⟫ + b * ⟪y, g⟫ :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  have hco_ne : ((fun ν : E ↦ ⟪ν, g⟫) '' convexHull ℝ S).Nonempty :=
    (hS_ne.mono (subset_convexHull ℝ S)).image _
  have hco_bdd : BddBelow ((fun ν : E ↦ ⟪ν, g⟫) '' convexHull ℝ S) :=
    ⟨dirInf S g, by rintro _ ⟨z, hz, rfl⟩; exact hsub hz⟩
  exact le_antisymm
    (csInf_le_csInf hco_bdd (hS_ne.image _) (Set.image_mono (subset_convexHull ℝ S)))
    (le_csInf hco_ne (by rintro _ ⟨z, hz, rfl⟩; exact hsub hz))

/-- Convex-hull invariance of `dirInf` for any nonempty compact set `S : Set E`. -/
theorem dirInf_convexHull {S : Set E} (hS_ne : S.Nonempty) (hS_comp : IsCompact S) (g : E) :
    dirInf (convexHull ℝ S) g = dirInf S g :=
  dirInf_convexHull_of_bddBelow hS_ne
    (hS_comp.image (continuous_id.inner continuous_const)).bddBelow

/-- Support-function characterization of set inclusion on any real inner product space: for
nonempty bounded `A` and nonempty compact convex `B`, `A ⊆ B` holds if and only if
`dirSup A g ≤ dirSup B g` in every direction `g : E`. -/
theorem subset_iff_forall_dirSup_le_of_isBounded {A B : Set E}
    (hA_ne : A.Nonempty) (hA_bdd : Bornology.IsBounded A)
    (hB_ne : B.Nonempty) (hB_comp : IsCompact B) (hB_conv : Convex ℝ B) :
    A ⊆ B ↔ ∀ g : E, dirSup A g ≤ dirSup B g := by
  refine ⟨fun hAB g ↦ csSup_le_csSup (bddAbove_image_inner_of_isBounded hB_comp.isBounded g)
      (hA_ne.image _) (Set.image_mono hAB), fun hle a haA ↦ ?_⟩
  by_contra haB
  obtain ⟨b₀, hb₀B, hmin⟩ := hB_comp.exists_isMinOn hB_ne
    ((continuous_const (y := a).sub continuous_id).norm.pow 2).continuousOn
  set g : E := a - b₀
  have hg_pos : 0 < ‖g‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ haB (h ▸ hb₀B)))
  have hproj : ∀ b ∈ B, ⟪b, g⟫ ≤ ⟪a, g⟫ - ‖g‖ ^ 2 := by
    intro b hbB
    have hinner_nonpos : ⟪g, b - b₀⟫ ≤ 0 := by
      by_contra hpos; push Not at hpos
      set t : ℝ := min 1 (⟪g, b - b₀⟫ / (‖b - b₀‖ ^ 2 + 1))
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hpos (by positivity))
      have hsq : ‖g‖ ^ 2 ≤ ‖a - ((1 - t) • b₀ + t • b)‖ ^ 2 :=
        hmin (hB_conv hb₀B hbB (sub_nonneg.2 (min_le_left _ _)) ht_pos.le (by ring))
      rw [show a - ((1 - t) • b₀ + t • b) = g - t • (b - b₀) by simp [g]; module,
        norm_sub_sq_real g (t • (b - b₀)), real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg ht_pos.le, mul_pow] at hsq
      have htb : t * (‖b - b₀‖ ^ 2 + 1) ≤ ⟪g, b - b₀⟫ :=
        (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
      nlinarith [sq_nonneg ‖b - b₀‖]
    have hid : ⟪a, g⟫ - ⟪b, g⟫ = ‖g‖ ^ 2 - ⟪g, b - b₀⟫ := by
      rw [← inner_sub_left, show a - b = g - (b - b₀) by simp [g], inner_sub_left,
        real_inner_self_eq_norm_sq, real_inner_comm (b - b₀) g]
    linarith
  have hsupB : dirSup B g ≤ ⟪a, g⟫ - ‖g‖ ^ 2 :=
    csSup_le (hB_ne.image _) (by rintro _ ⟨b, hbB, rfl⟩; exact hproj b hbB)
  have ha_le : ⟪a, g⟫ ≤ dirSup A g :=
    le_csSup (bddAbove_image_inner_of_isBounded hA_bdd g) ⟨a, haA, rfl⟩
  linarith [hle g]

/-- Support-function characterization of set inclusion for nonempty compact `A` and nonempty
compact convex `B` on any real inner product space. -/
theorem subset_iff_forall_dirSup_le {A B : Set E}
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A)
    (hB_ne : B.Nonempty) (hB_comp : IsCompact B) (hB_conv : Convex ℝ B) :
    A ⊆ B ↔ ∀ g : E, dirSup A g ≤ dirSup B g :=
  subset_iff_forall_dirSup_le_of_isBounded hA_ne hA_comp.isBounded hB_ne hB_comp hB_conv

end SupportCalculus

/-! ### Demyanov–Rubinov Quasidifferential -/

section Quasidifferential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Demyanov–Rubinov quasidifferential `[U, V]` of `Ψ : E → ℝ` on an open set `Ω : Set E` at
`X : E`: `X ∈ Ω`, `Ψ` is locally Lipschitz at `X`, the subdifferential `U` and superdifferential
`V` are nonempty compact convex subsets of `E`, and in every direction `g : E` the right-hand
directional derivative of `Ψ` at `X` equals `dirSup U g + dirInf V g`. -/
@[expose] def HasQuasidifferentialAt (Ω : Set E) (Ψ : E → ℝ) (X : E) (U V : Set E) : Prop :=
  IsOpen Ω ∧ X ∈ Ω ∧ VariationalAnalysis.IsLocallyLipschitzAt Ψ X ∧
    U.Nonempty ∧ V.Nonempty ∧ IsCompact U ∧ IsCompact V ∧ Convex ℝ U ∧ Convex ℝ V ∧
    ∀ g : E, HasDirDerivAt Ψ (dirSup U g + dirInf V g) X g

/-- Definitional unfolding of `Optimization.HasQuasidifferentialAt`. -/
theorem hasQuasidifferentialAt_def (Ω : Set E) (Ψ : E → ℝ) (X : E) (U V : Set E) :
    HasQuasidifferentialAt Ω Ψ X U V =
      (IsOpen Ω ∧ X ∈ Ω ∧ VariationalAnalysis.IsLocallyLipschitzAt Ψ X ∧
        U.Nonempty ∧ V.Nonempty ∧ IsCompact U ∧ IsCompact V ∧ Convex ℝ U ∧ Convex ℝ V ∧
        ∀ g : E, HasDirDerivAt Ψ (dirSup U g + dirInf V g) X g) := rfl

/-- Logical characterization of `Optimization.HasQuasidifferentialAt`. -/
@[simp, grind =] theorem hasQuasidifferentialAt_iff {Ω : Set E} {Ψ : E → ℝ} {X : E} {U V : Set E} :
    HasQuasidifferentialAt Ω Ψ X U V ↔
      IsOpen Ω ∧ X ∈ Ω ∧ VariationalAnalysis.IsLocallyLipschitzAt Ψ X ∧
        U.Nonempty ∧ V.Nonempty ∧ IsCompact U ∧ IsCompact V ∧ Convex ℝ U ∧ Convex ℝ V ∧
        ∀ g : E, HasDirDerivAt Ψ (dirSup U g + dirInf V g) X g := Iff.rfl

/-- Openness of the domain `Ω` in `HasQuasidifferentialAt Ω Ψ X U V`. -/
theorem HasQuasidifferentialAt.isOpen_domain {Ω : Set E} {Ψ : E → ℝ} {X : E} {U V : Set E}
    (h : HasQuasidifferentialAt Ω Ψ X U V) : IsOpen Ω := h.1

/-- Domain membership `X ∈ Ω` in `HasQuasidifferentialAt Ω Ψ X U V`. -/
theorem HasQuasidifferentialAt.mem_domain {Ω : Set E} {Ψ : E → ℝ} {X : E} {U V : Set E}
    (h : HasQuasidifferentialAt Ω Ψ X U V) : X ∈ Ω := h.2.1

/-- Local Lipschitz continuity of `Ψ` at `X` from `HasQuasidifferentialAt Ω Ψ X U V`. -/
theorem HasQuasidifferentialAt.locallyLipschitzAt {Ω : Set E} {Ψ : E → ℝ} {X : E} {U V : Set E}
    (h : HasQuasidifferentialAt Ω Ψ X U V) : VariationalAnalysis.IsLocallyLipschitzAt Ψ X :=
  h.2.2.1

/-- Continuity of `Ψ` at `X` from `HasQuasidifferentialAt Ω Ψ X U V`. -/
theorem HasQuasidifferentialAt.continuousAt {Ω : Set E} {Ψ : E → ℝ} {X : E} {U V : Set E}
    (h : HasQuasidifferentialAt Ω Ψ X U V) : ContinuousAt Ψ X :=
  h.locallyLipschitzAt.continuousAt

/-- Nonemptiness of the subdifferential `U` in `HasQuasidifferentialAt Ω Ψ X U V`. -/
theorem HasQuasidifferentialAt.sub_nonempty {Ω : Set E} {Ψ : E → ℝ} {X : E} {U V : Set E}
    (h : HasQuasidifferentialAt Ω Ψ X U V) : U.Nonempty := h.2.2.2.1

/-- Nonemptiness of the superdifferential `V` in `HasQuasidifferentialAt Ω Ψ X U V`. -/
theorem HasQuasidifferentialAt.super_nonempty {Ω : Set E} {Ψ : E → ℝ} {X : E} {U V : Set E}
    (h : HasQuasidifferentialAt Ω Ψ X U V) : V.Nonempty := h.2.2.2.2.1

/-- Compactness of the subdifferential `U` in `HasQuasidifferentialAt Ω Ψ X U V`. -/
theorem HasQuasidifferentialAt.isCompact_sub {Ω : Set E} {Ψ : E → ℝ} {X : E} {U V : Set E}
    (h : HasQuasidifferentialAt Ω Ψ X U V) : IsCompact U := h.2.2.2.2.2.1

/-- Compactness of the superdifferential `V` in `HasQuasidifferentialAt Ω Ψ X U V`. -/
theorem HasQuasidifferentialAt.isCompact_super {Ω : Set E} {Ψ : E → ℝ} {X : E} {U V : Set E}
    (h : HasQuasidifferentialAt Ω Ψ X U V) : IsCompact V := h.2.2.2.2.2.2.1

/-- Convexity of the subdifferential `U` in `HasQuasidifferentialAt Ω Ψ X U V`. -/
theorem HasQuasidifferentialAt.convex_sub {Ω : Set E} {Ψ : E → ℝ} {X : E} {U V : Set E}
    (h : HasQuasidifferentialAt Ω Ψ X U V) : Convex ℝ U := h.2.2.2.2.2.2.2.1

/-- Convexity of the superdifferential `V` in `HasQuasidifferentialAt Ω Ψ X U V`. -/
theorem HasQuasidifferentialAt.convex_super {Ω : Set E} {Ψ : E → ℝ} {X : E} {U V : Set E}
    (h : HasQuasidifferentialAt Ω Ψ X U V) : Convex ℝ V := h.2.2.2.2.2.2.2.2.1

/-- Directional derivative formula `dirSup U g + dirInf V g` from `HasQuasidifferentialAt`. -/
theorem HasQuasidifferentialAt.hasDirDerivAt {Ω : Set E} {Ψ : E → ℝ} {X : E} {U V : Set E}
    (h : HasQuasidifferentialAt Ω Ψ X U V) (g : E) :
    HasDirDerivAt Ψ (dirSup U g + dirInf V g) X g := h.2.2.2.2.2.2.2.2.2 g

/-- Directional differentiability of `Ψ` at `X` from `HasQuasidifferentialAt Ω Ψ X U V`. -/
theorem HasQuasidifferentialAt.isDirDifferentiableAt {Ω : Set E} {Ψ : E → ℝ} {X : E}
    {U V : Set E} (h : HasQuasidifferentialAt Ω Ψ X U V) : IsDirDifferentiableAt Ψ X :=
  fun g ↦ ⟨dirSup U g + dirInf V g, h.hasDirDerivAt g⟩

/-- Explicit `rightDirDeriv` identity `rightDirDeriv Ψ X g = dirSup U g + dirInf V g`. -/
theorem HasQuasidifferentialAt.rightDirDeriv_eq {Ω : Set E} {Ψ : E → ℝ} {X : E} {U V : Set E}
    (h : HasQuasidifferentialAt Ω Ψ X U V) (g : E) :
    rightDirDeriv Ψ X g = dirSup U g + dirInf V g :=
  (h.hasDirDerivAt g).rightDirDeriv_eq

/-- Local congruence of `HasQuasidifferentialAt` under eventual equality in `𝓝 X`. -/
theorem HasQuasidifferentialAt.congr_of_eventuallyEq {Ω : Set E} {Ψ₁ Ψ₂ : E → ℝ} {X : E}
    {U V : Set E} (h : HasQuasidifferentialAt Ω Ψ₁ X U V) (hΨ : Ψ₁ =ᶠ[𝓝 X] Ψ₂) :
    HasQuasidifferentialAt Ω Ψ₂ X U V :=
  ⟨h.isOpen_domain, h.mem_domain, isLocallyLipschitzAt_congr hΨ h.locallyLipschitzAt,
    h.sub_nonempty, h.super_nonempty, h.isCompact_sub, h.isCompact_super,
    h.convex_sub, h.convex_super, fun g ↦ (h.hasDirDerivAt g).congr_of_eventuallyEq hΨ⟩

/-- Quasidifferentiability of `Ψ : E → ℝ` on `Ω : Set E` at `X : E`: there exists at least one
quasidifferential `[U, V]` of `Ψ` at `X`. -/
@[expose] def IsQuasidifferentiableAt (Ω : Set E) (Ψ : E → ℝ) (X : E) : Prop :=
  ∃ U V : Set E, HasQuasidifferentialAt Ω Ψ X U V

/-- Definitional unfolding of `Optimization.IsQuasidifferentiableAt`. -/
theorem isQuasidifferentiableAt_def (Ω : Set E) (Ψ : E → ℝ) (X : E) :
    IsQuasidifferentiableAt Ω Ψ X = ∃ U V : Set E, HasQuasidifferentialAt Ω Ψ X U V := rfl

/-- Logical characterization of `Optimization.IsQuasidifferentiableAt`. -/
@[simp, grind =] theorem isQuasidifferentiableAt_iff {Ω : Set E} {Ψ : E → ℝ} {X : E} :
    IsQuasidifferentiableAt Ω Ψ X ↔ ∃ U V : Set E, HasQuasidifferentialAt Ω Ψ X U V := Iff.rfl

/-- `HasQuasidifferentialAt Ω Ψ X U V` implies `IsQuasidifferentiableAt Ω Ψ X`. -/
theorem HasQuasidifferentialAt.isQuasidifferentiableAt {Ω : Set E} {Ψ : E → ℝ} {X : E}
    {U V : Set E} (h : HasQuasidifferentialAt Ω Ψ X U V) : IsQuasidifferentiableAt Ω Ψ X :=
  ⟨U, V, h⟩

/-- Max-plus-min attainment form of `HasQuasidifferentialAt`: in every direction `g : E`, there
exist `μ ∈ U` maximizing `⟪·, g⟫` on `U` and `ν ∈ V` minimizing `⟪·, g⟫` on `V` such that
`HasDirDerivAt Ψ (⟪μ, g⟫ + ⟪ν, g⟫) X g`. -/
theorem HasQuasidifferentialAt.exists_max_min_inner {Ω : Set E} {Ψ : E → ℝ} {X : E}
    {U V : Set E} (h : HasQuasidifferentialAt Ω Ψ X U V) (g : E) :
    ∃ μ ∈ U, ∃ ν ∈ V, (∀ μ' ∈ U, ⟪μ', g⟫ ≤ ⟪μ, g⟫) ∧
      (∀ ν' ∈ V, ⟪ν, g⟫ ≤ ⟪ν', g⟫) ∧ HasDirDerivAt Ψ (⟪μ, g⟫ + ⟪ν, g⟫) X g := by
  obtain ⟨μ, hμU, hμ_eq, hμ_le⟩ := exists_mem_inner_eq_dirSup h.sub_nonempty h.isCompact_sub g
  obtain ⟨ν, hνV, hν_eq, hν_le⟩ := exists_mem_inner_eq_dirInf h.super_nonempty h.isCompact_super g
  exact ⟨μ, hμU, ν, hνV, fun μ' hμ' ↦ hμ_eq ▸ hμ_le μ' hμ',
    fun ν' hν' ↦ hν_eq ▸ hν_le ν' hν', hμ_eq.symm ▸ hν_eq.symm ▸ h.hasDirDerivAt g⟩

/-- Shift non-uniqueness of quasidifferentials: translating `U` by `w` and `V` by `-w` preserves
`HasQuasidifferentialAt`. -/
theorem HasQuasidifferentialAt.shift {Ω : Set E} {Ψ : E → ℝ} {X : E} {U V : Set E}
    (h : HasQuasidifferentialAt Ω Ψ X U V) (w : E) :
    HasQuasidifferentialAt Ω Ψ X ((w + ·) '' U) ((-w + ·) '' V) := by
  rw [(Set.singleton_add : {w} + U = (w + ·) '' U).symm,
    (Set.singleton_add : {-w} + V = (-w + ·) '' V).symm]
  refine ⟨h.isOpen_domain, h.mem_domain, h.locallyLipschitzAt,
    (Set.singleton_nonempty w).add h.sub_nonempty,
    (Set.singleton_nonempty (-w)).add h.super_nonempty,
    isCompact_singleton.add h.isCompact_sub, isCompact_singleton.add h.isCompact_super,
    (convex_singleton w).add h.convex_sub, (convex_singleton (-w)).add h.convex_super, fun g ↦ ?_⟩
  rw [dirSup_add (Set.singleton_nonempty w) isCompact_singleton h.sub_nonempty h.isCompact_sub g,
    dirInf_add (Set.singleton_nonempty (-w)) isCompact_singleton h.super_nonempty
      h.isCompact_super g, dirSup_singleton, dirInf_singleton, inner_neg_left]
  have hcancel : (⟪w, g⟫ + dirSup U g) + (-⟪w, g⟫ + dirInf V g) =
      dirSup U g + dirInf V g := by ring
  rw [hcancel]; exact h.hasDirDerivAt g

/-- Demyanov–Rubinov equivalence relation: any two quasidifferentials `[U₁, V₁]` and `[U₂, V₂]`
of the same function `Ψ` at `X` satisfy `U₁ - V₂ = U₂ - V₁`. -/
theorem HasQuasidifferentialAt.sub_eq_sub {Ω₁ Ω₂ : Set E} {Ψ : E → ℝ} {X : E}
    {U₁ V₁ U₂ V₂ : Set E} (h₁ : HasQuasidifferentialAt Ω₁ Ψ X U₁ V₁)
    (h₂ : HasQuasidifferentialAt Ω₂ Ψ X U₂ V₂) : U₁ - V₂ = U₂ - V₁ := by
  have hne₁ : (U₁ - V₂).Nonempty := h₁.sub_nonempty.sub h₂.super_nonempty
  have hne₂ : (U₂ - V₁).Nonempty := h₂.sub_nonempty.sub h₁.super_nonempty
  have hcomp₁ : IsCompact (U₁ - V₂) := by
    rw [sub_eq_add_neg]; exact h₁.isCompact_sub.add h₂.isCompact_super.neg
  have hcomp₂ : IsCompact (U₂ - V₁) := by
    rw [sub_eq_add_neg]; exact h₂.isCompact_sub.add h₁.isCompact_super.neg
  have hsup : ∀ g : E, dirSup (U₁ - V₂) g = dirSup (U₂ - V₁) g := fun g ↦ by
    have hd := (h₁.hasDirDerivAt g).unique (h₂.hasDirDerivAt g)
    rw [dirSup_sub h₁.sub_nonempty h₁.isCompact_sub h₂.super_nonempty h₂.isCompact_super g,
      dirSup_sub h₂.sub_nonempty h₂.isCompact_sub h₁.super_nonempty h₁.isCompact_super g]
    linarith
  exact Set.Subset.antisymm
    ((subset_iff_forall_dirSup_le hne₁ hcomp₁ hne₂ hcomp₂
      (h₂.convex_sub.sub h₁.convex_super)).2 fun g ↦ (hsup g).le)
    ((subset_iff_forall_dirSup_le hne₂ hcomp₂ hne₁ hcomp₁
      (h₁.convex_sub.sub h₂.convex_super)).2 fun g ↦ (hsup g).ge)

end Quasidifferential

/-! ### Smooth Functions -/

section SmoothInnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Smooth subdifferential representation via `innerSL`: if `Ψ` is locally Lipschitz at `X ∈ Ω`
(`IsOpen Ω`) and `HasFDerivAt Ψ (innerSL ℝ grad) X`, then `[ {grad}, {0} ]` is a
quasidifferential of `Ψ` at `X`. -/
theorem hasQuasidifferentialAt_singleton_sub_of_hasFDerivAt_innerSL {Ω : Set E} {Ψ : E → ℝ}
    {grad X : E} (hΩ : IsOpen Ω) (hX : X ∈ Ω)
    (hlip : VariationalAnalysis.IsLocallyLipschitzAt Ψ X)
    (hf : HasFDerivAt Ψ (innerSL ℝ grad) X) :
    HasQuasidifferentialAt Ω Ψ X {grad} {0} :=
  ⟨hΩ, hX, hlip, Set.singleton_nonempty grad, Set.singleton_nonempty 0, isCompact_singleton,
    isCompact_singleton, convex_singleton grad, convex_singleton 0,
    fun g ↦ by simpa using hf.hasDirDerivAt g⟩

/-- Smooth superdifferential representation via `innerSL`: if `Ψ` is locally Lipschitz at `X ∈ Ω`
(`IsOpen Ω`) and `HasFDerivAt Ψ (innerSL ℝ grad) X`, then `[ {0}, {grad} ]` is a
quasidifferential of `Ψ` at `X`. -/
theorem hasQuasidifferentialAt_singleton_super_of_hasFDerivAt_innerSL {Ω : Set E} {Ψ : E → ℝ}
    {grad X : E} (hΩ : IsOpen Ω) (hX : X ∈ Ω)
    (hlip : VariationalAnalysis.IsLocallyLipschitzAt Ψ X)
    (hf : HasFDerivAt Ψ (innerSL ℝ grad) X) :
    HasQuasidifferentialAt Ω Ψ X {0} {grad} :=
  ⟨hΩ, hX, hlip, Set.singleton_nonempty 0, Set.singleton_nonempty grad, isCompact_singleton,
    isCompact_singleton, convex_singleton 0, convex_singleton grad,
    fun g ↦ by simpa using hf.hasDirDerivAt g⟩

/-- Every constant function on an open set `Ω` has quasidifferential `[ {0}, {0} ]` at `X ∈ Ω`. -/
theorem hasQuasidifferentialAt_const {Ω : Set E} {X : E} (hΩ : IsOpen Ω) (hX : X ∈ Ω) (c : ℝ) :
    HasQuasidifferentialAt Ω (fun _ : E ↦ c) X {0} {0} :=
  hasQuasidifferentialAt_singleton_sub_of_hasFDerivAt_innerSL hΩ hX
    (isLocallyLipschitzAt_const c X) (by simpa using hasFDerivAt_const c X)

end SmoothInnerProduct

section SmoothHilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Smooth subdifferential choice on a real Hilbert space: if `Ψ` is locally Lipschitz at `X ∈ Ω`
(`IsOpen Ω`) and `HasGradientAt Ψ grad X`, then `[ {grad}, {0} ]` is a quasidifferential of `Ψ`
at `X`. -/
theorem hasQuasidifferentialAt_singleton_sub_of_hasGradientAt {Ω : Set E} {Ψ : E → ℝ}
    {grad X : E} (hΩ : IsOpen Ω) (hX : X ∈ Ω)
    (hlip : VariationalAnalysis.IsLocallyLipschitzAt Ψ X) (hg : HasGradientAt Ψ grad X) :
    HasQuasidifferentialAt Ω Ψ X {grad} {0} := by
  have hdual : InnerProductSpace.toDual ℝ E grad = innerSL ℝ grad := by
    ext v; simp [InnerProductSpace.toDual_apply_apply]
  exact hasQuasidifferentialAt_singleton_sub_of_hasFDerivAt_innerSL hΩ hX hlip
    (hdual ▸ hasGradientAt_iff_hasFDerivAt.1 hg)

/-- Smooth superdifferential choice on a real Hilbert space: if `Ψ` is locally Lipschitz at
`X ∈ Ω` (`IsOpen Ω`) and `HasGradientAt Ψ grad X`, then `[ {0}, {grad} ]` is a quasidifferential
of `Ψ` at `X`. -/
theorem hasQuasidifferentialAt_singleton_super_of_hasGradientAt {Ω : Set E} {Ψ : E → ℝ}
    {grad X : E} (hΩ : IsOpen Ω) (hX : X ∈ Ω)
    (hlip : VariationalAnalysis.IsLocallyLipschitzAt Ψ X) (hg : HasGradientAt Ψ grad X) :
    HasQuasidifferentialAt Ω Ψ X {0} {grad} := by
  have hdual : InnerProductSpace.toDual ℝ E grad = innerSL ℝ grad := by
    ext v; simp [InnerProductSpace.toDual_apply_apply]
  exact hasQuasidifferentialAt_singleton_super_of_hasFDerivAt_innerSL hΩ hX hlip
    (hdual ▸ hasGradientAt_iff_hasFDerivAt.1 hg)

/-- Any `C¹` function `Ψ` at `X ∈ Ω` (`IsOpen Ω`) on a real Hilbert space has quasidifferential
`[ {gradient Ψ X}, {0} ]` at `X`. -/
theorem hasQuasidifferentialAt_singleton_sub_of_contDiffAt {Ω : Set E} {Ψ : E → ℝ} {X : E}
    (hΩ : IsOpen Ω) (hX : X ∈ Ω) (hΨ : ContDiffAt ℝ 1 Ψ X) :
    HasQuasidifferentialAt Ω Ψ X {gradient Ψ X} {0} :=
  hasQuasidifferentialAt_singleton_sub_of_hasGradientAt hΩ hX
    (isLocallyLipschitzAt_of_hasStrictFDerivAt (hΨ.hasStrictFDerivAt_fderiv one_ne_zero))
    (hΨ.differentiableAt one_ne_zero).hasGradientAt

/-- Any `C¹` function `Ψ` at `X ∈ Ω` (`IsOpen Ω`) on a real Hilbert space has quasidifferential
`[ {0}, {gradient Ψ X} ]` at `X`. -/
theorem hasQuasidifferentialAt_singleton_super_of_contDiffAt {Ω : Set E} {Ψ : E → ℝ} {X : E}
    (hΩ : IsOpen Ω) (hX : X ∈ Ω) (hΨ : ContDiffAt ℝ 1 Ψ X) :
    HasQuasidifferentialAt Ω Ψ X {0} {gradient Ψ X} :=
  hasQuasidifferentialAt_singleton_super_of_hasGradientAt hΩ hX
    (isLocallyLipschitzAt_of_hasStrictFDerivAt (hΨ.hasStrictFDerivAt_fderiv one_ne_zero))
    (hΨ.differentiableAt one_ne_zero).hasGradientAt

/-- Any `C¹` function `Ψ` at `X ∈ Ω` (`IsOpen Ω`) on a real Hilbert space is
quasidifferentiable at `X`. -/
theorem isQuasidifferentiableAt_of_contDiffAt {Ω : Set E} {Ψ : E → ℝ} {X : E}
    (hΩ : IsOpen Ω) (hX : X ∈ Ω) (hΨ : ContDiffAt ℝ 1 Ψ X) :
    IsQuasidifferentiableAt Ω Ψ X :=
  (hasQuasidifferentialAt_singleton_sub_of_contDiffAt hΩ hX hΨ).isQuasidifferentiableAt

end SmoothHilbert

/-! ### Demyanov–Rubinov Inf-Stationarity and Necessary Local Optimality -/

section InfStationaryPair
variable {E : Type*} [Neg E]

/-- Demyanov–Rubinov inf-stationarity inclusion `-V ⊆ U` for a pair of sets `[U, V]`. -/
@[expose] def IsInfStationaryPair (U V : Set E) : Prop := -V ⊆ U

/-- Definitional unfolding of `Optimization.IsInfStationaryPair`. -/
theorem isInfStationaryPair_def (U V : Set E) : IsInfStationaryPair U V = (-V ⊆ U) := rfl

/-- Logical characterization of `Optimization.IsInfStationaryPair`. -/
@[simp, grind =] theorem isInfStationaryPair_iff {U V : Set E} :
    IsInfStationaryPair U V ↔ -V ⊆ U := Iff.rfl

end InfStationaryPair

section InfStationarity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Demyanov–Rubinov inf-stationarity of `Ψ : E → ℝ` on `Ω : Set E` at `X : E`: there exists a
quasidifferential `[U, V]` of `Ψ` at `X` satisfying `-V ⊆ U`. -/
@[expose] def IsInfStationaryAt (Ω : Set E) (Ψ : E → ℝ) (X : E) : Prop :=
  ∃ U V : Set E, HasQuasidifferentialAt Ω Ψ X U V ∧ -V ⊆ U

/-- Definitional unfolding of `Optimization.IsInfStationaryAt`. -/
theorem isInfStationaryAt_def (Ω : Set E) (Ψ : E → ℝ) (X : E) :
    IsInfStationaryAt Ω Ψ X = ∃ U V : Set E, HasQuasidifferentialAt Ω Ψ X U V ∧ -V ⊆ U := rfl

/-- Logical characterization of `Optimization.IsInfStationaryAt`. -/
@[simp, grind =] theorem isInfStationaryAt_iff {Ω : Set E} {Ψ : E → ℝ} {X : E} :
    IsInfStationaryAt Ω Ψ X ↔ ∃ U V : Set E, HasQuasidifferentialAt Ω Ψ X U V ∧ -V ⊆ U :=
  Iff.rfl

/-- Fundamental Demyanov–Rubinov duality equivalence: for any quasidifferential `[U, V]` of `Ψ`
at `X`, `-V ⊆ U` holds if and only if `0 ≤ rightDirDeriv Ψ X g` for every direction `g : E`. -/
theorem hasQuasidifferentialAt_neg_super_subset_sub_iff {Ω : Set E} {Ψ : E → ℝ} {X : E}
    {U V : Set E} (h : HasQuasidifferentialAt Ω Ψ X U V) :
    -V ⊆ U ↔ ∀ g : E, 0 ≤ rightDirDeriv Ψ X g := by
  rw [subset_iff_forall_dirSup_le h.super_nonempty.neg h.isCompact_super.neg
    h.sub_nonempty h.isCompact_sub h.convex_sub]
  refine forall_congr' fun g ↦ ?_
  rw [dirSup_neg_eq_neg_dirInf, h.rightDirDeriv_eq g]
  constructor <;> intro hg <;> linarith

/-- Support-sum form of the Demyanov–Rubinov inf-stationarity equivalence: for any
quasidifferential `[U, V]` of `Ψ` at `X`, `-V ⊆ U` holds if and only if
`0 ≤ dirSup U g + dirInf V g` for all `g : E`. -/
theorem hasQuasidifferentialAt_neg_super_subset_sub_iff_dirSup_add_dirInf {Ω : Set E} {Ψ : E → ℝ}
    {X : E} {U V : Set E} (h : HasQuasidifferentialAt Ω Ψ X U V) :
    -V ⊆ U ↔ ∀ g : E, 0 ≤ dirSup U g + dirInf V g := by
  rw [hasQuasidifferentialAt_neg_super_subset_sub_iff h]
  exact forall_congr' fun g ↦ by rw [h.rightDirDeriv_eq g]

/-- Representation-independence of `IsInfStationaryAt`: if `h : HasQuasidifferentialAt Ω Ψ X U V`,
then `Ψ` is inf-stationary at `X` if and only if `-V ⊆ U` for this specific `[U, V]`. -/
theorem HasQuasidifferentialAt.isInfStationaryAt_iff {Ω : Set E} {Ψ : E → ℝ} {X : E}
    {U V : Set E} (h : HasQuasidifferentialAt Ω Ψ X U V) :
    IsInfStationaryAt Ω Ψ X ↔ -V ⊆ U := by
  refine ⟨fun ⟨U', V', h', hsub⟩ ↦ ?_, fun hsub ↦ ⟨U, V, h, hsub⟩⟩
  rw [hasQuasidifferentialAt_neg_super_subset_sub_iff h]
  exact (hasQuasidifferentialAt_neg_super_subset_sub_iff h').1 hsub

/-- Necessary optimality condition at an unconstrained local minimum: if `IsLocalMin Ψ X` and
`HasQuasidifferentialAt Ω Ψ X U V`, then `-V ⊆ U`. -/
theorem _root_.IsLocalMin.neg_super_subset_sub {Ω : Set E} {Ψ : E → ℝ} {X : E} {U V : Set E}
    (hmin : IsLocalMin Ψ X) (h : HasQuasidifferentialAt Ω Ψ X U V) : -V ⊆ U := by
  rw [hasQuasidifferentialAt_neg_super_subset_sub_iff h]; intro g
  have hlim := hasDirDerivAt_iff_tendsto.1 (h.rightDirDeriv_eq g ▸ h.hasDirDerivAt g)
  have hcont : ContinuousAt (fun t : ℝ ↦ X + t • g) 0 := by fun_prop
  have htend : Tendsto (fun t : ℝ ↦ X + t • g) (𝓝[>] (0 : ℝ)) (𝓝 X) :=
    (by simpa using hcont.tendsto : Tendsto (fun t : ℝ ↦ X + t • g) (𝓝 0) (𝓝 X)).mono_left
      nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin, htend.eventually hmin] with t (ht0 : 0 < t) hle
  exact div_nonneg (sub_nonneg.2 hle) ht0.le

/-- Every unconstrained local minimizer of a quasidifferentiable function is inf-stationary. -/
theorem _root_.IsLocalMin.isInfStationaryAt {Ω : Set E} {Ψ : E → ℝ} {X : E}
    (hmin : IsLocalMin Ψ X) (h : IsQuasidifferentiableAt Ω Ψ X) : IsInfStationaryAt Ω Ψ X :=
  let ⟨U, V, hUV⟩ := h; ⟨U, V, hUV, hmin.neg_super_subset_sub hUV⟩

/-- Necessary optimality condition on the open domain `Ω`: if `IsLocalMinOn Ψ Ω X` and
`HasQuasidifferentialAt Ω Ψ X U V`, then `-V ⊆ U`. -/
theorem _root_.IsLocalMinOn.neg_super_subset_sub {Ω : Set E} {Ψ : E → ℝ} {X : E} {U V : Set E}
    (hmin : IsLocalMinOn Ψ Ω X) (h : HasQuasidifferentialAt Ω Ψ X U V) : -V ⊆ U :=
  (hmin.isLocalMin (h.isOpen_domain.mem_nhds h.mem_domain)).neg_super_subset_sub h

/-- Every local minimizer `X ∈ Ω` on `Ω` of a quasidifferentiable function is inf-stationary in
the sense of Demyanov–Rubinov. -/
theorem _root_.IsLocalMinOn.isInfStationaryAt {Ω : Set E} {Ψ : E → ℝ} {X : E}
    (hmin : IsLocalMinOn Ψ Ω X) (h : IsQuasidifferentiableAt Ω Ψ X) : IsInfStationaryAt Ω Ψ X :=
  let ⟨U, V, hUV⟩ := h; ⟨U, V, hUV, hmin.neg_super_subset_sub hUV⟩

/-- Strict descent direction existence: if `HasQuasidifferentialAt Ω Ψ X U V` and `¬ (-V ⊆ U)`,
then there exists a direction `g : E` with `rightDirDeriv Ψ X g < 0` along which `Ψ (X + t • g) <
Ψ X` for all sufficiently small `t > 0`. -/
theorem exists_descent_dir_of_not_subset {Ω : Set E} {Ψ : E → ℝ} {X : E} {U V : Set E}
    (h : HasQuasidifferentialAt Ω Ψ X U V) (hnot : ¬(-V ⊆ U)) :
    ∃ g : E, rightDirDeriv Ψ X g < 0 ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), Ψ (X + t • g) < Ψ X := by
  have hex : ∃ g : E, rightDirDeriv Ψ X g < 0 := by
    by_contra hall; push Not at hall
    exact hnot ((hasQuasidifferentialAt_neg_super_subset_sub_iff h).2 hall)
  obtain ⟨g, hg⟩ := hex
  refine ⟨g, hg, ?_⟩
  have hlim := hasDirDerivAt_iff_tendsto.1 (h.rightDirDeriv_eq g ▸ h.hasDirDerivAt g)
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (Iio_mem_nhds hg)] with t (ht0 : 0 < t) hlt
  have hmul : Ψ (X + t • g) - Ψ X < 0 := by
    have := mul_lt_mul_of_pos_right hlt ht0
    rwa [div_mul_cancel₀ _ ht0.ne', zero_mul] at this
  linarith

end InfStationarity

/-! ### Quasidifferential Sum, Scaling, Negation, and Subtraction Calculus -/

section SumScaleCalculus
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Sum rule for quasidifferentials: if `[U₁, V₁]` and `[U₂, V₂]` are quasidifferentials of `f₁`
and `f₂` at `x ∈ Ω`, then `[U₁ + U₂, V₁ + V₂]` is a quasidifferential of `f₁ + f₂` at `x`. -/
theorem HasQuasidifferentialAt.add {Ω : Set E} {f₁ f₂ : E → ℝ} {x : E} {U₁ V₁ U₂ V₂ : Set E}
    (h₁ : HasQuasidifferentialAt Ω f₁ x U₁ V₁) (h₂ : HasQuasidifferentialAt Ω f₂ x U₂ V₂) :
    HasQuasidifferentialAt Ω (f₁ + f₂) x (U₁ + U₂) (V₁ + V₂) := by
  refine ⟨h₁.isOpen_domain, h₁.mem_domain, h₁.locallyLipschitzAt.add h₂.locallyLipschitzAt,
    h₁.sub_nonempty.add h₂.sub_nonempty, h₁.super_nonempty.add h₂.super_nonempty,
    h₁.isCompact_sub.add h₂.isCompact_sub, h₁.isCompact_super.add h₂.isCompact_super,
    h₁.convex_sub.add h₂.convex_sub, h₁.convex_super.add h₂.convex_super, fun g ↦ ?_⟩
  rw [dirSup_add h₁.sub_nonempty h₁.isCompact_sub h₂.sub_nonempty h₂.isCompact_sub g,
    dirInf_add h₁.super_nonempty h₁.isCompact_super h₂.super_nonempty h₂.isCompact_super g,
    add_add_add_comm]
  exact (h₁.hasDirDerivAt g).add (h₂.hasDirDerivAt g)

/-- Closure of `IsQuasidifferentiableAt` under addition. -/
theorem IsQuasidifferentiableAt.add {Ω : Set E} {f₁ f₂ : E → ℝ} {x : E}
    (h₁ : IsQuasidifferentiableAt Ω f₁ x) (h₂ : IsQuasidifferentiableAt Ω f₂ x) :
    IsQuasidifferentiableAt Ω (f₁ + f₂) x :=
  let ⟨U₁, V₁, h₁'⟩ := h₁; let ⟨U₂, V₂, h₂'⟩ := h₂; ⟨U₁ + U₂, V₁ + V₂, h₁'.add h₂'⟩

/-- Finite-sum rule for quasidifferentials over `s : Finset ι`. -/
theorem HasQuasidifferentialAt.finset_sum {ι : Type*} (s : Finset ι) {Ω : Set E}
    {f : ι → E → ℝ} {x : E} {U V : ι → Set E} (hΩ : IsOpen Ω) (hx : x ∈ Ω)
    (h : ∀ i ∈ s, HasQuasidifferentialAt Ω (f i) x (U i) (V i)) :
    HasQuasidifferentialAt Ω (fun y ↦ ∑ i ∈ s, f i y) x (∑ i ∈ s, U i) (∑ i ∈ s, V i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, ← Set.singleton_zero]
    simpa only [Finset.sum_empty] using hasQuasidifferentialAt_const hΩ hx 0
  | insert a t hat ih =>
    have heq : (fun y ↦ ∑ i ∈ insert a t, f i y) =
        (f a) + (fun y ↦ ∑ i ∈ t, f i y) := funext fun y ↦ Finset.sum_insert hat
    rw [heq, Finset.sum_insert hat, Finset.sum_insert hat]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Nonnegative scalar multiplication rule for quasidifferentials: for `0 ≤ c`, `c • f` has
quasidifferential `[c • U, c • V]` at `x`. -/
theorem HasQuasidifferentialAt.smul_of_nonneg {Ω : Set E} {f : E → ℝ} {x : E} {U V : Set E}
    (h : HasQuasidifferentialAt Ω f x U V) {c : ℝ} (hc : 0 ≤ c) :
    HasQuasidifferentialAt Ω (c • f) x (c • U) (c • V) := by
  refine ⟨h.isOpen_domain, h.mem_domain, isLocallyLipschitzAt_const_smul h.locallyLipschitzAt c,
    h.sub_nonempty.smul_set, h.super_nonempty.smul_set,
    h.isCompact_sub.image (continuous_const.smul continuous_id),
    h.isCompact_super.image (continuous_const.smul continuous_id),
    h.convex_sub.smul c, h.convex_super.smul c, fun g ↦ ?_⟩
  rw [dirSup_smul_of_nonneg h.sub_nonempty h.isCompact_sub hc g,
    dirInf_smul_of_nonneg h.super_nonempty h.isCompact_super hc g, ← mul_add]
  exact (h.hasDirDerivAt g).const_smul c

/-- Negative scalar multiplication rule for quasidifferentials: for `c < 0`, `c • f` has
quasidifferential `[c • V, c • U]` at `x` (swapping subdifferential and superdifferential). -/
theorem HasQuasidifferentialAt.smul_of_neg {Ω : Set E} {f : E → ℝ} {x : E} {U V : Set E}
    (h : HasQuasidifferentialAt Ω f x U V) {c : ℝ} (hc : c < 0) :
    HasQuasidifferentialAt Ω (c • f) x (c • V) (c • U) := by
  refine ⟨h.isOpen_domain, h.mem_domain, isLocallyLipschitzAt_const_smul h.locallyLipschitzAt c,
    h.super_nonempty.smul_set, h.sub_nonempty.smul_set,
    h.isCompact_super.image (continuous_const.smul continuous_id),
    h.isCompact_sub.image (continuous_const.smul continuous_id),
    h.convex_super.smul c, h.convex_sub.smul c, fun g ↦ ?_⟩
  rw [dirSup_smul_of_neg h.super_nonempty h.isCompact_super hc g,
    dirInf_smul_of_neg h.sub_nonempty h.isCompact_sub hc g, add_comm, ← mul_add]
  exact (h.hasDirDerivAt g).const_smul c

/-- Combined real scalar multiplication rule for quasidifferentials. -/
theorem HasQuasidifferentialAt.const_smul {Ω : Set E} {f : E → ℝ} {x : E} {U V : Set E}
    (h : HasQuasidifferentialAt Ω f x U V) (c : ℝ) :
    HasQuasidifferentialAt Ω (c • f) x
      (if 0 ≤ c then c • U else c • V) (if 0 ≤ c then c • V else c • U) := by
  by_cases hc : 0 ≤ c
  · simp only [hc, ↓reduceIte]; exact h.smul_of_nonneg hc
  · simp only [hc, ↓reduceIte]; exact h.smul_of_neg (lt_of_not_ge hc)

/-- Closure of `IsQuasidifferentiableAt` under real scalar multiplication. -/
theorem IsQuasidifferentiableAt.const_smul {Ω : Set E} {f : E → ℝ} {x : E}
    (h : IsQuasidifferentiableAt Ω f x) (c : ℝ) : IsQuasidifferentiableAt Ω (c • f) x :=
  let ⟨_, _, hUV⟩ := h; (hUV.const_smul c).isQuasidifferentiableAt

/-- Negation rule (`c = -1`) for quasidifferentials: `-f` has quasidifferential `[-V, -U]` at `x`.
-/
theorem HasQuasidifferentialAt.neg {Ω : Set E} {f : E → ℝ} {x : E} {U V : Set E}
    (h : HasQuasidifferentialAt Ω f x U V) : HasQuasidifferentialAt Ω (-f) x (-V) (-U) := by
  simpa [neg_one_smul] using h.smul_of_neg (c := (-1 : ℝ)) (by norm_num)

/-- Closure of `IsQuasidifferentiableAt` under negation. -/
theorem IsQuasidifferentiableAt.neg {Ω : Set E} {f : E → ℝ} {x : E}
    (h : IsQuasidifferentiableAt Ω f x) : IsQuasidifferentiableAt Ω (-f) x :=
  let ⟨U, V, hUV⟩ := h; ⟨-V, -U, hUV.neg⟩

/-- Subtraction rule for quasidifferentials: `f₁ - f₂` has quasidifferential
`[U₁ - V₂, V₁ - U₂]` at `x`. -/
theorem HasQuasidifferentialAt.sub {Ω : Set E} {f₁ f₂ : E → ℝ} {x : E} {U₁ V₁ U₂ V₂ : Set E}
    (h₁ : HasQuasidifferentialAt Ω f₁ x U₁ V₁) (h₂ : HasQuasidifferentialAt Ω f₂ x U₂ V₂) :
    HasQuasidifferentialAt Ω (f₁ - f₂) x (U₁ - V₂) (V₁ - U₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]; exact h₁.add h₂.neg

/-- Closure of `IsQuasidifferentiableAt` under subtraction. -/
theorem IsQuasidifferentiableAt.sub {Ω : Set E} {f₁ f₂ : E → ℝ} {x : E}
    (h₁ : IsQuasidifferentiableAt Ω f₁ x) (h₂ : IsQuasidifferentiableAt Ω f₂ x) :
    IsQuasidifferentiableAt Ω (f₁ - f₂) x :=
  let ⟨U₁, V₁, h₁'⟩ := h₁; let ⟨U₂, V₂, h₂'⟩ := h₂; ⟨U₁ - V₂, V₁ - U₂, h₁'.sub h₂'⟩

end SumScaleCalculus

/-! ### Benchmark Witnesses -/

section Witnesses

/-- On `ℝ`, `x ↦ |x|` has quasidifferential `[Set.Icc (-1) 1, {0}]` at `0`. -/
theorem hasQuasidifferentialAt_abs_zero :
    HasQuasidifferentialAt Set.univ (fun x : ℝ ↦ |x|) 0 (Set.Icc (-1) 1) {0} := by
  have hlip : VariationalAnalysis.IsLocallyLipschitzAt (fun x : ℝ ↦ |x|) 0 :=
    VariationalAnalysis.isLocallyLipschitzAt_iff.2
      ⟨1, VariationalAnalysis.isLocallyLipschitzWithAt_iff.2
        ⟨zero_le_one, Set.univ, Filter.univ_mem, fun y _ z _ ↦ by
          simpa [Real.norm_eq_abs] using abs_abs_sub_abs_le_abs_sub y z⟩⟩
  refine ⟨isOpen_univ, Set.mem_univ 0, hlip, ⟨0, by norm_num⟩, Set.singleton_nonempty 0,
    isCompact_Icc, isCompact_singleton, convex_Icc (-1) 1, convex_singleton 0, fun g ↦ ?_⟩
  have hsup : dirSup (Set.Icc (-1 : ℝ) 1) g = |g| := by
    refine IsGreatest.csSup_eq ⟨⟨if 0 ≤ g then 1 else -1, ?_, ?_⟩, ?_⟩
    · split_ifs <;> constructor <;> norm_num
    · split_ifs with hg
      · simp [abs_of_nonneg hg]
      · simp [abs_of_neg (lt_of_not_ge hg)]
    · rintro _ ⟨μ, ⟨hμ1, hμ2⟩, rfl⟩
      change g * μ ≤ |g|
      rcases le_or_gt 0 g with hg | hg
      · rw [abs_of_nonneg hg]; nlinarith
      · rw [abs_of_neg hg]; nlinarith
  rw [hsup, dirInf_singleton, inner_zero_left, add_zero, hasDirDerivAt_iff_tendsto]
  refine (tendsto_const_nhds (x := |g|)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
  simp only [zero_add, smul_eq_mul, abs_zero, sub_zero, abs_mul, abs_of_pos ht0]
  exact (mul_div_cancel_left₀ |g| ht0.ne').symm

/-- On `ℝ`, `x ↦ |x|` is inf-stationary at `0`. -/
theorem isInfStationaryAt_abs_zero : IsInfStationaryAt Set.univ (fun x : ℝ ↦ |x|) 0 := by
  refine ⟨Set.Icc (-1) 1, {0}, hasQuasidifferentialAt_abs_zero, fun x hx ↦ ?_⟩
  simp only [Set.mem_neg, Set.mem_singleton_iff, neg_eq_zero] at hx
  subst hx; norm_num

/-- On `ℝ`, `x ↦ |x| - 2 * x` has quasidifferential `[Set.Icc (-1) 1, {-2}]` at `0`. -/
theorem hasQuasidifferentialAt_abs_sub_two_mul_zero :
    HasQuasidifferentialAt Set.univ (fun x : ℝ ↦ |x| - 2 * x) 0 (Set.Icc (-1) 1) {-2} := by
  have hlin : HasQuasidifferentialAt Set.univ (fun x : ℝ ↦ 2 * x) 0 {2} {0} := by
    have hlip : VariationalAnalysis.IsLocallyLipschitzAt (fun x : ℝ ↦ 2 * x) 0 :=
      VariationalAnalysis.isLocallyLipschitzAt_iff.2
        ⟨2, VariationalAnalysis.isLocallyLipschitzWithAt_iff.2
          ⟨by norm_num, Set.univ, Filter.univ_mem, fun y _ z _ ↦ by
            rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Real.norm_eq_abs]⟩⟩
    have hf : HasFDerivAt (fun x : ℝ ↦ 2 * x) (innerSL ℝ (2 : ℝ)) 0 := by
      have hd : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
      exact hd.hasFDerivAt.congr_fderiv (by ext; simp)
    exact hasQuasidifferentialAt_singleton_sub_of_hasFDerivAt_innerSL
      isOpen_univ (Set.mem_univ 0) hlip hf
  have hsub := hasQuasidifferentialAt_abs_zero.sub hlin
  have hU : Set.Icc (-1 : ℝ) 1 - ({0} : Set ℝ) = Set.Icc (-1 : ℝ) 1 := by simp
  have hV : ({0} : Set ℝ) - ({2} : Set ℝ) = ({-2} : Set ℝ) := by
    ext x
    simp only [Set.sub_singleton, Set.mem_image, Set.mem_singleton_iff, exists_eq_left]
    constructor <;> intro h <;> linarith
  rwa [hU, hV] at hsub

/-- On `ℝ`, `x ↦ |x| - 2 * x` is NOT inf-stationary at `0`. -/
theorem not_isInfStationaryAt_abs_sub_two_mul_zero :
    ¬IsInfStationaryAt Set.univ (fun x : ℝ ↦ |x| - 2 * x) 0 := by
  rw [hasQuasidifferentialAt_abs_sub_two_mul_zero.isInfStationaryAt_iff]
  intro hsub
  have hle := hsub (by simp : (2 : ℝ) ∈ -({-2} : Set ℝ))
  simp only [Set.mem_Icc] at hle; linarith

/-- On any real inner product space `E` and any `u : E`, `x ↦ |⟪u, x⟫|` has quasidifferential
`[convexHull ℝ {-u, u}, {0}]` at `0`. -/
theorem hasQuasidifferentialAt_abs_inner_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : E) :
    HasQuasidifferentialAt Set.univ (fun x : E ↦ |⟪u, x⟫|) 0
      (convexHull ℝ {-u, u}) {0} := by
  have hlip : VariationalAnalysis.IsLocallyLipschitzAt (fun x : E ↦ |⟪u, x⟫|) 0 :=
    VariationalAnalysis.isLocallyLipschitzAt_iff.2
      ⟨‖u‖, VariationalAnalysis.isLocallyLipschitzWithAt_iff.2
        ⟨norm_nonneg u, Set.univ, Filter.univ_mem, fun y _ z _ ↦ by
          calc |(|⟪u, y⟫| - |⟪u, z⟫|)|
              ≤ |⟪u, y⟫ - ⟪u, z⟫| := abs_abs_sub_abs_le_abs_sub _ _
            _ = |⟪u, y - z⟫| := by rw [← inner_sub_right]
            _ ≤ ‖u‖ * ‖y - z‖ := abs_real_inner_le_norm u (y - z)⟩⟩
  have hfin : ({-u, u} : Set E).Finite := (Set.finite_singleton u).insert (-u)
  refine ⟨isOpen_univ, Set.mem_univ 0, hlip, ⟨u, subset_convexHull ℝ {-u, u} (by simp)⟩,
    Set.singleton_nonempty 0, hfin.isCompact_convexHull (𝕜 := ℝ), isCompact_singleton,
    convex_convexHull ℝ {-u, u}, convex_singleton 0, fun g ↦ ?_⟩
  rw [dirSup_convexHull ⟨u, by simp⟩ hfin.isCompact g]
  have hsup : dirSup ({-u, u} : Set E) g = |⟪u, g⟫| := by
    refine IsGreatest.csSup_eq ⟨⟨if 0 ≤ ⟪u, g⟫ then u else -u, ?_, ?_⟩, ?_⟩
    · split_ifs <;> simp
    · split_ifs with hg
      · dsimp only; rw [abs_of_nonneg hg]
      · dsimp only; rw [inner_neg_left, abs_of_neg (lt_of_not_ge hg)]
    · rintro _ ⟨μ, hμ, rfl⟩
      rcases Set.mem_insert_iff.1 hμ with rfl | hμ'
      · dsimp only; rw [inner_neg_left]; exact neg_le_abs _
      · dsimp only; rw [Set.mem_singleton_iff.1 hμ']; exact le_abs_self _
  rw [hsup, dirInf_singleton, inner_zero_left, add_zero, hasDirDerivAt_iff_tendsto]
  refine (tendsto_const_nhds (x := |⟪u, g⟫|)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
  simp only [zero_add, inner_zero_right, abs_zero, sub_zero, real_inner_smul_right,
    abs_mul, abs_of_pos ht0]
  exact (mul_div_cancel_left₀ |⟪u, g⟫| ht0.ne').symm

/-- Genuine nonconvex, nonconcave difference-of-convex witness on `EuclideanSpace ℝ (Fin 2)` at
`0`: `x ↦ |x 0| - |x 1|` has quasidifferential `[convexHull ℝ {-e₀, e₀}, convexHull ℝ {-e₁, e₁}]`
where both subdifferential and superdifferential are nontrivial orthogonal segments. -/
theorem hasQuasidifferentialAt_abs_coord_sub_fin2 :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    HasQuasidifferentialAt Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0| - |x 1|) 0
      (convexHull ℝ {-e₀, e₀}) (convexHull ℝ {-e₁, e₁}) := by
  intro e₀ e₁
  have h0 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ |⟪e₀, x⟫|) =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0| := by
    ext x; simp [e₀, EuclideanSpace.inner_single_left]
  have h1 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ |⟪e₁, x⟫|) =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 1| := by
    ext x; simp [e₁, EuclideanSpace.inner_single_left]
  have hq0 := h0 ▸ hasQuasidifferentialAt_abs_inner_zero e₀
  have hq1 := h1 ▸ hasQuasidifferentialAt_abs_inner_zero e₁
  have hsub := hq0.sub hq1
  have hU : convexHull ℝ ({-e₀, e₀} : Set (EuclideanSpace ℝ (Fin 2))) - {0} =
      convexHull ℝ {-e₀, e₀} := by simp
  have hV : ({0} : Set (EuclideanSpace ℝ (Fin 2))) - convexHull ℝ {-e₁, e₁} =
      convexHull ℝ {-e₁, e₁} := by
    rw [Set.singleton_zero, zero_sub]
    have hsub_neg : convexHull ℝ ({-e₁, e₁} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        -convexHull ℝ ({-e₁, e₁} : Set (EuclideanSpace ℝ (Fin 2))) := by
      refine convexHull_min ?_ (convex_convexHull ℝ {-e₁, e₁}).neg
      intro z hz; rw [Set.mem_neg]
      rcases Set.mem_insert_iff.1 hz with rfl | hz'
      · simpa using subset_convexHull ℝ ({-e₁, e₁} : Set (EuclideanSpace ℝ (Fin 2))) (by simp)
      · rw [Set.mem_singleton_iff.1 hz']
        exact subset_convexHull ℝ ({-e₁, e₁} : Set (EuclideanSpace ℝ (Fin 2))) (by simp)
    exact Set.Subset.antisymm (fun z hz ↦ by simpa using hsub_neg (Set.mem_neg.1 hz)) hsub_neg
  rwa [hU, hV] at hsub

/-- On `EuclideanSpace ℝ (Fin 2)`, the saddle cusp `x ↦ |x 0| - |x 1|` is NOT inf-stationary at
`0` because `-convexHull ℝ {-e₁, e₁} ⊈ convexHull ℝ {-e₀, e₀}`. -/
theorem not_isInfStationaryAt_abs_coord_sub_fin2 :
    ¬IsInfStationaryAt Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0| - |x 1|) 0 := by
  have hq := hasQuasidifferentialAt_abs_coord_sub_fin2
  dsimp only at hq
  rw [hq.isInfStationaryAt_iff]
  intro hsub
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₁_mem : e₁ ∈ -convexHull ℝ ({-e₁, e₁} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [Set.mem_neg]; exact subset_convexHull ℝ {-e₁, e₁} (by simp)
  have hzero_coord : convexHull ℝ ({-e₀, e₀} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {w : EuclideanSpace ℝ (Fin 2) | w 1 = 0} := by
    refine convexHull_min ?_ ?_
    · intro z hz
      rcases Set.mem_insert_iff.1 hz with rfl | hz'
      · simp [e₀]
      · rw [Set.mem_singleton_iff.1 hz']; simp [e₀]
    · intro x hx y hy a b _ _ _
      change x 1 = 0 at hx; change y 1 = 0 at hy; change (a • x + b • y) 1 = 0
      simp [hx, hy]
  have h10 : e₁ 1 = 0 := hzero_coord (hsub he₁_mem)
  have h11 : e₁ 1 = 1 := by simp [e₁]
  linarith

end Witnesses

end Optimization
