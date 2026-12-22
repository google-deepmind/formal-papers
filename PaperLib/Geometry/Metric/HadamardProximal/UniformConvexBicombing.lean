module

public import PaperLib.Geometry.Metric.ConicalBicombing.Basic

/-!
# Reversible and Uniformly Convex Conical Geodesic Bicombings

This module develops reversible ($W$-hyperbolic) and uniformly convex conical geodesic bicombings
on metric spaces, establishes canonical models on $\mathrm{CAT}(0)$ and uniformly convex real
normed spaces (together with a non-uniformly-convex counterexample on
$(\mathbb{R}^2, \|\cdot\|_\infty)$), and proves the equalization lemma for sequences along interior
convex combinations.

## Main declarations

- `Metric.ConicalBicombing.IsReversible`, `Metric.ConicalBicombing.IsWHyperbolic`,
  `Metric.ConicalBicombing.IsModulusOfUniformConvexity`,
  `Metric.ConicalBicombing.IsMonotoneModulus`, `Metric.ConicalBicombing.IsUniformlyConvex`,
  `Metric.ConicalBicombing.IsUCW`: reversible, $W$-hyperbolic, uniformly convex, and
  $\mathrm{UCW}$-conical geodesic bicombings.
- `Metric.ConicalBicombing.isUCW_ofCATZeroSpace`,
  `Metric.ConicalBicombing.exists_isModulusOfUniformConvexity_ofNormedSpace`,
  `Metric.ConicalBicombing.isUCW_ofNormedSpace`,
  `Metric.ConicalBicombing.not_isUniformlyConvex_ofNormedSpace_withLp_top`: canonical
  $\mathrm{UCW}$ models on $\mathrm{CAT}(0)$ and uniformly convex normed spaces, together with the
  $(\mathbb{R}^2, \|\cdot\|_\infty)$ non-uniformly-convex counterexample.
- `Metric.ConicalBicombing.tendsto_dist_zero_of_eventually_dist_le`,
  `Metric.ConicalBicombing.tendsto_dist_zero_of_limsup_le`,
  `Metric.tendsto_dist_zero_of_catZeroGeodesic`: equalization lemmas in uniformly convex
  $W$-hyperbolic and $\mathrm{CAT}(0)$ spaces.

## References

* Muhammad Aqeel Ahmad Khan, Hafiza Arham Maqbool, *A multi-step approximant for fixed point
  problem and convex optimization problem in Hadamard spaces*, arXiv:1802.09717 (2018) (source
  licensed under CC BY 4.0).
-/

public section
noncomputable section

open Bornology Filter Set
open scoped Topology

namespace Metric
namespace ConicalBicombing

/-! ### 1. Reversible, $W$-Hyperbolic, and Uniformly Convex Conical Bicombings -/

/-- A modulus $\eta : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is *monotone* (nonincreasing in the
radius variable) if $\eta(r, \varepsilon) \le \eta(s, \varepsilon)$ whenever
$\varepsilon \in (0, 2]$ and $0 < s \le r$. -/
@[expose] def IsMonotoneModulus (η : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃ε : ℝ⦄, ε ∈ Set.Ioc (0 : ℝ) 2 → ∀ ⦃s r : ℝ⦄, 0 < s → s ≤ r → η r ε ≤ η s ε

/-- Definitional equality for `Metric.ConicalBicombing.IsMonotoneModulus`. -/
theorem isMonotoneModulus_def (η : ℝ → ℝ → ℝ) :
    IsMonotoneModulus η =
      (∀ ⦃ε : ℝ⦄, ε ∈ Set.Ioc (0 : ℝ) 2 → ∀ ⦃s r : ℝ⦄, 0 < s → s ≤ r → η r ε ≤ η s ε) :=
  rfl

@[simp, grind =]
theorem isMonotoneModulus_iff {η : ℝ → ℝ → ℝ} :
    IsMonotoneModulus η ↔
      ∀ ⦃ε : ℝ⦄, ε ∈ Set.Ioc (0 : ℝ) 2 → ∀ ⦃s r : ℝ⦄, 0 < s → s ≤ r → η r ε ≤ η s ε :=
  Iff.rfl

section PseudoMetric
variable {X : Type*} [PseudoMetricSpace X]

/-- A conical geodesic bicombing `σ` on `X` is *reversible* if
`σ x y t = σ y x (1 - t)` for all `x, y : X` and `t ∈ [0, 1]`. -/
@[expose] def IsReversible (σ : ConicalBicombing X) : Prop :=
  ∀ x y : X, ∀ t ∈ Set.Icc (0 : ℝ) 1, σ x y t = σ y x (1 - t)

/-- Definitional equality for `Metric.ConicalBicombing.IsReversible`. -/
theorem isReversible_def (σ : ConicalBicombing X) :
    σ.IsReversible = ∀ x y : X, ∀ t ∈ Set.Icc (0 : ℝ) 1, σ x y t = σ y x (1 - t) :=
  rfl

@[simp, grind =]
theorem isReversible_iff {σ : ConicalBicombing X} :
    σ.IsReversible ↔ ∀ x y : X, ∀ t ∈ Set.Icc (0 : ℝ) 1, σ x y t = σ y x (1 - t) :=
  Iff.rfl

/-- A conical geodesic bicombing `σ` on `X` satisfies Kohlenbach's *$W$-hyperbolic* subsegment
axiom if `σ (σ x y s) (σ x y u) t = σ x y ((1 - t) * s + t * u)` for all `x, y : X` and
`s, u, t ∈ [0, 1]`. -/
@[expose] def IsWHyperbolic (σ : ConicalBicombing X) : Prop :=
  ∀ x y : X, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    σ (σ x y s) (σ x y u) t = σ x y ((1 - t) * s + t * u)

/-- Definitional equality for `Metric.ConicalBicombing.IsWHyperbolic`. -/
theorem isWHyperbolic_def (σ : ConicalBicombing X) :
    σ.IsWHyperbolic =
      ∀ x y : X, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        σ (σ x y s) (σ x y u) t = σ x y ((1 - t) * s + t * u) :=
  rfl

@[simp, grind =]
theorem isWHyperbolic_iff {σ : ConicalBicombing X} :
    σ.IsWHyperbolic ↔
      ∀ x y : X, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        σ (σ x y s) (σ x y u) t = σ x y ((1 - t) * s + t * u) :=
  Iff.rfl

/-- Every $W$-hyperbolic conical bicombing is reversible (by specializing `s = 1` and `u = 0`). -/
theorem IsWHyperbolic.isReversible {σ : ConicalBicombing X} (h : σ.IsWHyperbolic) :
    σ.IsReversible := by
  intro x y t ht
  have h10 := h y x 1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, zero_le_one⟩ t ht
  rw [σ.apply_one, σ.apply_zero, mul_one, mul_zero, add_zero] at h10
  exact h10

/-- A function `η : ℝ → ℝ → ℝ` is a *modulus of uniform convexity* for a conical bicombing `σ` if
for every `r > 0` and `ε ∈ (0, 2]`, `0 < η r ε ≤ 1` and any points `a, x, y : X` with
`dist x a ≤ r`, `dist y a ≤ r`, and `ε * r ≤ dist x y` satisfy
`dist (σ x y (1 / 2)) a ≤ (1 - η r ε) * r`. -/
@[expose] def IsModulusOfUniformConvexity (σ : ConicalBicombing X) (η : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃r ε : ℝ⦄, 0 < r → ε ∈ Set.Ioc (0 : ℝ) 2 →
    0 < η r ε ∧ η r ε ≤ 1 ∧
      ∀ ⦃a x y : X⦄, dist x a ≤ r → dist y a ≤ r → ε * r ≤ dist x y →
        dist (σ x y (1 / 2)) a ≤ (1 - η r ε) * r

/-- Definitional equality for `Metric.ConicalBicombing.IsModulusOfUniformConvexity`. -/
theorem isModulusOfUniformConvexity_def (σ : ConicalBicombing X) (η : ℝ → ℝ → ℝ) :
    σ.IsModulusOfUniformConvexity η =
      (∀ ⦃r ε : ℝ⦄, 0 < r → ε ∈ Set.Ioc (0 : ℝ) 2 →
        0 < η r ε ∧ η r ε ≤ 1 ∧
          ∀ ⦃a x y : X⦄, dist x a ≤ r → dist y a ≤ r → ε * r ≤ dist x y →
            dist (σ x y (1 / 2)) a ≤ (1 - η r ε) * r) :=
  rfl

@[simp, grind =]
theorem isModulusOfUniformConvexity_iff {σ : ConicalBicombing X} {η : ℝ → ℝ → ℝ} :
    σ.IsModulusOfUniformConvexity η ↔
      ∀ ⦃r ε : ℝ⦄, 0 < r → ε ∈ Set.Ioc (0 : ℝ) 2 →
        0 < η r ε ∧ η r ε ≤ 1 ∧
          ∀ ⦃a x y : X⦄, dist x a ≤ r → dist y a ≤ r → ε * r ≤ dist x y →
            dist (σ x y (1 / 2)) a ≤ (1 - η r ε) * r :=
  Iff.rfl

/-- Positivity of a modulus of uniform convexity `η r ε` for `r > 0` and `ε ∈ (0, 2]`. -/
theorem IsModulusOfUniformConvexity.pos {σ : ConicalBicombing X} {η : ℝ → ℝ → ℝ}
    (hη : σ.IsModulusOfUniformConvexity η) {r ε : ℝ} (hr : 0 < r) (hε : ε ∈ Set.Ioc (0 : ℝ) 2) :
    0 < η r ε :=
  (hη hr hε).1

/-- Upper bound `η r ε ≤ 1` for a modulus of uniform convexity. -/
theorem IsModulusOfUniformConvexity.le_one {σ : ConicalBicombing X} {η : ℝ → ℝ → ℝ}
    (hη : σ.IsModulusOfUniformConvexity η) {r ε : ℝ} (hr : 0 < r) (hε : ε ∈ Set.Ioc (0 : ℝ) 2) :
    η r ε ≤ 1 :=
  (hη hr hε).2.1

/-- Midpoint contraction inequality from `σ.IsModulusOfUniformConvexity η`. -/
theorem IsModulusOfUniformConvexity.dist_half_le {σ : ConicalBicombing X} {η : ℝ → ℝ → ℝ}
    (hη : σ.IsModulusOfUniformConvexity η) {r ε : ℝ} (hr : 0 < r) (hε : ε ∈ Set.Ioc (0 : ℝ) 2)
    {a x y : X} (hx : dist x a ≤ r) (hy : dist y a ≤ r) (hxy : ε * r ≤ dist x y) :
    dist (σ x y (1 / 2)) a ≤ (1 - η r ε) * r :=
  (hη hr hε).2.2 hx hy hxy

/-- Pointwise smaller positive moduli also witness `IsModulusOfUniformConvexity`. -/
theorem IsModulusOfUniformConvexity.mono {σ : ConicalBicombing X} {η η' : ℝ → ℝ → ℝ}
    (hη : σ.IsModulusOfUniformConvexity η)
    (hpos : ∀ ⦃r ε : ℝ⦄, 0 < r → ε ∈ Set.Ioc (0 : ℝ) 2 → 0 < η' r ε)
    (hle : ∀ ⦃r ε : ℝ⦄, 0 < r → ε ∈ Set.Ioc (0 : ℝ) 2 → η' r ε ≤ η r ε) :
    σ.IsModulusOfUniformConvexity η' := fun _ _ hr hε ↦
  ⟨hpos hr hε, (hle hr hε).trans (hη.le_one hr hε), fun _ _ _ hx hy hxy ↦
    (hη.dist_half_le hr hε hx hy hxy).trans <|
      mul_le_mul_of_nonneg_right (sub_le_sub_left (hle hr hε) 1) hr.le⟩

/-- A conical geodesic bicombing `σ` is *uniformly convex* if it admits a modulus of uniform
convexity. -/
@[expose] def IsUniformlyConvex (σ : ConicalBicombing X) : Prop :=
  ∃ η : ℝ → ℝ → ℝ, σ.IsModulusOfUniformConvexity η

/-- Definitional equality for `Metric.ConicalBicombing.IsUniformlyConvex`. -/
theorem isUniformlyConvex_def (σ : ConicalBicombing X) :
    σ.IsUniformlyConvex = ∃ η : ℝ → ℝ → ℝ, σ.IsModulusOfUniformConvexity η :=
  rfl

@[simp, grind =]
theorem isUniformlyConvex_iff {σ : ConicalBicombing X} :
    σ.IsUniformlyConvex ↔ ∃ η : ℝ → ℝ → ℝ, σ.IsModulusOfUniformConvexity η :=
  Iff.rfl

/-- Every conical bicombing admitting a modulus of uniform convexity is uniformly convex. -/
theorem IsModulusOfUniformConvexity.isUniformlyConvex {σ : ConicalBicombing X}
    {η : ℝ → ℝ → ℝ} (hη : σ.IsModulusOfUniformConvexity η) : σ.IsUniformlyConvex :=
  ⟨η, hη⟩

/-- A conical geodesic bicombing `σ` is a *$\mathrm{UCW}$-bicombing* (in the sense of Kohlenbach
and Leuştean) if `σ` is $W$-hyperbolic and admits a monotone modulus of uniform convexity. -/
@[expose] def IsUCW (σ : ConicalBicombing X) : Prop :=
  σ.IsWHyperbolic ∧ ∃ η : ℝ → ℝ → ℝ, σ.IsModulusOfUniformConvexity η ∧ IsMonotoneModulus η

/-- Definitional equality for `Metric.ConicalBicombing.IsUCW`. -/
theorem isUCW_def (σ : ConicalBicombing X) :
    σ.IsUCW =
      (σ.IsWHyperbolic ∧ ∃ η : ℝ → ℝ → ℝ, σ.IsModulusOfUniformConvexity η ∧ IsMonotoneModulus η) :=
  rfl

@[simp, grind =]
theorem isUCW_iff {σ : ConicalBicombing X} :
    σ.IsUCW ↔
      σ.IsWHyperbolic ∧ ∃ η : ℝ → ℝ → ℝ, σ.IsModulusOfUniformConvexity η ∧ IsMonotoneModulus η :=
  Iff.rfl

/-- Every $\mathrm{UCW}$-bicombing is $W$-hyperbolic. -/
theorem IsUCW.isWHyperbolic {σ : ConicalBicombing X} (h : σ.IsUCW) : σ.IsWHyperbolic :=
  h.1

/-- Every $\mathrm{UCW}$-bicombing is reversible. -/
theorem IsUCW.isReversible {σ : ConicalBicombing X} (h : σ.IsUCW) : σ.IsReversible :=
  h.1.isReversible

/-- Every $\mathrm{UCW}$-bicombing is uniformly convex. -/
theorem IsUCW.isUniformlyConvex {σ : ConicalBicombing X} (h : σ.IsUCW) : σ.IsUniformlyConvex :=
  let ⟨η, hη, _⟩ := h.2
  ⟨η, hη⟩

end PseudoMetric

/-! ### 2. Canonical $\mathrm{UCW}$ Models and Non-Uniformly-Convex Counterexample -/

section CATZeroModels
variable {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X]

/-- On any $\mathrm{CAT}(0)$ metric space, the canonical geodesic bicombing `ofCATZeroSpace X` is
$W$-hyperbolic. -/
theorem isWHyperbolic_ofCATZeroSpace : (ofCATZeroSpace X).IsWHyperbolic := by
  intro x y s hs u hu t ht
  rw [ofCATZeroSpace_apply, ofCATZeroSpace_apply, ofCATZeroSpace_apply, ofCATZeroSpace_apply]
  have hseg := (TauCeti.isGeodesicSegment_catZeroGeodesic x y).comp_lineMap hs hu
  have heq : TauCeti.catZeroGeodesic x y (AffineMap.lineMap s u t) =
      TauCeti.catZeroGeodesic (TauCeti.catZeroGeodesic x y s)
        (TauCeti.catZeroGeodesic x y u) t :=
    hseg.eq_catZeroGeodesic ht
  rw [AffineMap.lineMap_apply_ring'] at heq
  exact heq.symm.trans (congrArg (TauCeti.catZeroGeodesic x y) (by ring))

/-- On any $\mathrm{CAT}(0)$ metric space, `ofCATZeroSpace X` is reversible. -/
theorem isReversible_ofCATZeroSpace : (ofCATZeroSpace X).IsReversible :=
  isWHyperbolic_ofCATZeroSpace.isReversible

/-- On a $\mathrm{CAT}(0)$ metric space, a subset `C ⊆ X` is `(ofCATZeroSpace X)`-convex if and
only if it is geodesically convex. -/
theorem isConvex_ofCATZeroSpace_iff {C : Set X} :
    (ofCATZeroSpace X).IsConvex C ↔ Metric.IsGeodesicallyConvex C := by
  rw [ConicalBicombing.isConvex_iff, Metric.isGeodesicallyConvex_iff]
  refine ⟨fun h γ x y hγ hx hy t ht ↦ ?_, fun h x hx y hy t ht ↦ ?_⟩
  · rw [hγ.eq_catZeroGeodesic ht, ← ofCATZeroSpace_apply]
    exact h hx hy ht
  · rw [ofCATZeroSpace_apply]
    exact h (TauCeti.isGeodesicSegment_catZeroGeodesic x y) hx hy t ht

/-- On a $\mathrm{CAT}(0)$ metric space, `(r, ε) ↦ ε ^ 2 / 8` is a quadratic modulus of uniform
convexity for `ofCATZeroSpace X`. -/
theorem isModulusOfUniformConvexity_ofCATZeroSpace :
    (ofCATZeroSpace X).IsModulusOfUniformConvexity (fun _ ε ↦ ε ^ 2 / 8) := by
  intro r ε hr ⟨hε0, hε2⟩
  refine ⟨by positivity, by nlinarith, fun a x y hxa hya hxy ↦ ?_⟩
  rw [ofCATZeroSpace_apply, dist_comm]
  have hcmp := (TauCeti.isGeodesicSegment_catZeroGeodesic x y).dist_sq_le a
    (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [dist_comm a x, dist_comm a y] at hcmp
  have hxa_sq : dist x a ^ 2 ≤ r ^ 2 := by nlinarith [dist_nonneg (x := x) (y := a)]
  have hya_sq : dist y a ^ 2 ≤ r ^ 2 := by nlinarith [dist_nonneg (x := y) (y := a)]
  have hxy_sq : (ε * r) ^ 2 ≤ dist x y ^ 2 := by nlinarith [mul_pos hε0 hr]
  have hsq : dist a (TauCeti.catZeroGeodesic x y (1 / 2)) ^ 2 ≤ ((1 - ε ^ 2 / 8) * r) ^ 2 := by
    have hdiff : 0 ≤ ((1 - ε ^ 2 / 8) ^ 2 - (1 - ε ^ 2 / 4)) * r ^ 2 :=
      mul_nonneg (by nlinarith [sq_nonneg (ε ^ 2)]) (sq_nonneg r)
    nlinarith
  have hrhs : 0 ≤ (1 - ε ^ 2 / 8) * r := mul_nonneg (by nlinarith) hr.le
  nlinarith [dist_nonneg (x := a) (y := TauCeti.catZeroGeodesic x y (1 / 2))]

/-- On any $\mathrm{CAT}(0)$ metric space, `ofCATZeroSpace X` is a $\mathrm{UCW}$-bicombing. -/
theorem isUCW_ofCATZeroSpace : (ofCATZeroSpace X).IsUCW :=
  ⟨isWHyperbolic_ofCATZeroSpace, fun _ ε ↦ ε ^ 2 / 8,
    isModulusOfUniformConvexity_ofCATZeroSpace, fun _ _ _ _ _ _ ↦ le_rfl⟩

end CATZeroModels

section NormedModels

/-- On any real seminormed space, the affine bicombing `ofNormedSpace E` is $W$-hyperbolic. -/
theorem isWHyperbolic_ofNormedSpace {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    (ofNormedSpace E).IsWHyperbolic := by
  intro x y s _ u _ t _
  simp only [ofNormedSpace_apply]
  module

/-- On any real seminormed space, the affine bicombing `ofNormedSpace E` is reversible. -/
theorem isReversible_ofNormedSpace {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    (ofNormedSpace E).IsReversible :=
  isWHyperbolic_ofNormedSpace.isReversible

private def normedUCWModulus (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [UniformConvexSpace E] : ℝ → ℝ → ℝ := fun _ ε ↦
  if hε : 0 < ε then min 1 ((exists_forall_closed_ball_dist_add_le_two_sub E hε).choose / 2)
  else 1

/-- On any uniformly convex real seminormed space, the affine bicombing `ofNormedSpace E` admits a
radius-independent (hence globally $r$-antitone) modulus of uniform convexity. -/
theorem exists_isModulusOfUniformConvexity_ofNormedSpace {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [UniformConvexSpace E] :
    ∃ η : ℝ → ℝ → ℝ,
      (ofNormedSpace E).IsModulusOfUniformConvexity η ∧ ∀ ε : ℝ, Antitone (fun r ↦ η r ε) := by
  refine ⟨normedUCWModulus E, ?_, fun _ _ _ _ ↦ le_rfl⟩
  intro r ε hr ⟨hε0, _⟩
  dsimp only [normedUCWModulus]
  rw [dite_eq_left_of_eq_true (eq_true hε0)]
  set δ := (exists_forall_closed_ball_dist_add_le_two_sub E hε0).choose
  obtain ⟨hδ_pos, hδ_ball⟩ := (exists_forall_closed_ball_dist_add_le_two_sub E hε0).choose_spec
  refine ⟨lt_min zero_lt_one (half_pos hδ_pos), min_le_left _ _, fun a x y hxa hya hxy ↦ ?_⟩
  rw [ofNormedSpace_apply, dist_eq_norm]
  rw [dist_eq_norm] at hxa hya hxy
  have hr_inv : 0 ≤ r⁻¹ := inv_nonneg.2 hr.le
  set u : E := r⁻¹ • (x - a)
  set v : E := r⁻¹ • (y - a)
  have hu : ‖u‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg hr_inv]
    exact (mul_le_mul_of_nonneg_left hxa hr_inv).trans_eq (inv_mul_cancel₀ hr.ne')
  have hv : ‖v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg hr_inv]
    exact (mul_le_mul_of_nonneg_left hya hr_inv).trans_eq (inv_mul_cancel₀ hr.ne')
  have huv : ε ≤ ‖u - v‖ := by
    have hsub : u - v = r⁻¹ • (x - y) := by simp only [u, v]; module
    rw [hsub, norm_smul, Real.norm_of_nonneg hr_inv]
    calc ε = r⁻¹ * (ε * r) := by field_simp
      _ ≤ r⁻¹ * ‖x - y‖ := mul_le_mul_of_nonneg_left hxy hr_inv
  have hadd := hδ_ball hu hv huv
  have hmid : (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y - a = (r / 2) • (u + v) := by
    simp only [u, v, smul_add, smul_smul]
    have hr1 : (r / 2) * r⁻¹ = (1 / 2 : ℝ) := by field_simp
    rw [hr1]
    module
  rw [hmid, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ r / 2)]
  have hmin : min 1 (δ / 2) ≤ δ / 2 := min_le_right _ _
  nlinarith

/-- On any uniformly convex real normed space, the affine bicombing `ofNormedSpace E` is a
$\mathrm{UCW}$-bicombing admitting a radius-independent modulus of uniform convexity. -/
theorem isUCW_ofNormedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [UniformConvexSpace E] : (ofNormedSpace E).IsUCW := by
  obtain ⟨η, hη, hanti⟩ := exists_isModulusOfUniformConvexity_ofNormedSpace (E := E)
  exact ⟨isWHyperbolic_ofNormedSpace, η, hη, fun ε _ _ _ _ hsr ↦ hanti ε hsr⟩

/-- On $(\mathbb{R}^2, \|\cdot\|_\infty)$, modeled by `WithLp ⊤ (ℝ × ℝ)`, the affine conical
bicombing `ofNormedSpace` is not uniformly convex. -/
theorem not_isUniformlyConvex_ofNormedSpace_withLp_top :
    ¬ (ofNormedSpace (WithLp ⊤ (ℝ × ℝ))).IsUniformlyConvex := by
  rintro ⟨η, hη⟩
  obtain ⟨hη_pos, -, hmid⟩ := hη zero_lt_one ⟨by norm_num, le_rfl⟩
  let a : WithLp ⊤ (ℝ × ℝ) := WithLp.toLp ⊤ (0, 0)
  let x : WithLp ⊤ (ℝ × ℝ) := WithLp.toLp ⊤ (1, 1)
  let y : WithLp ⊤ (ℝ × ℝ) := WithLp.toLp ⊤ (1, -1)
  have hxa : dist x a ≤ 1 := by
    rw [dist_eq_norm, WithLp.prod_norm_eq_sup]
    norm_num [a, x]
  have hya : dist y a ≤ 1 := by
    rw [dist_eq_norm, WithLp.prod_norm_eq_sup]
    norm_num [a, y]
  have hxy : 2 * 1 ≤ dist x y := by
    rw [dist_eq_norm, WithLp.prod_norm_eq_sup]
    norm_num [x, y]
  have hm := hmid hxa hya hxy
  have hm_eq : dist (ofNormedSpace (WithLp ⊤ (ℝ × ℝ)) x y (1 / 2)) a = 1 := by
    rw [ofNormedSpace_apply, dist_eq_norm, WithLp.prod_norm_eq_sup]
    norm_num [a, x, y]
  linarith

end NormedModels

/-! ### 3. Equalization Lemma in Uniformly Convex $W$-Hyperbolic Spaces -/

section Equalization
variable {X : Type*} [PseudoMetricSpace X]

/-- Interior convex-combination contraction along a $W$-hyperbolic conical bicombing: if `u` and
`v` lie in the closed ball of radius `R` around `x` and their midpoint lies at distance at most
`(1 - θ) * R` from `x` (`θ ≥ 0`), then for any `t ∈ [a, b] ⊆ (0, 1)`, `σ u v t` lies at distance
at most `(1 - min (2 * a) (2 * (1 - b)) * θ) * R` from `x`. -/
private lemma dist_interior_le_of_midpoint (σ : ConicalBicombing X) (hW : σ.IsWHyperbolic)
    {a b t R θ : ℝ} (ht_ab : t ∈ Icc a b) (ha : 0 < a) (hb : b < 1) (hθ : 0 ≤ θ)
    {x u v : X} (hu : dist u x ≤ R) (hv : dist v x ≤ R)
    (hm : dist (σ u v (1 / 2)) x ≤ (1 - θ) * R) :
    dist (σ u v t) x ≤ (1 - min (2 * a) (2 * (1 - b)) * θ) * R := by
  have hR : 0 ≤ R := dist_nonneg.trans hu
  set m := σ u v (1 / 2)
  set τ := min (2 * a) (2 * (1 - b))
  have hxx : ∀ s ∈ Icc (0 : ℝ) 1, dist (σ x x s) x = 0 := fun s hs ↦ by
    simpa using σ.dist_apply_target x x hs
  by_cases ht_half : t ≤ 1 / 2
  · have h2t : 2 * t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht_ab.1], by linarith⟩
    have hsub : σ u v t = σ u m (2 * t) := by
      have hw := hW u v 0 ⟨le_rfl, zero_le_one⟩ (1 / 2) ⟨by norm_num, by norm_num⟩ (2 * t) h2t
      rw [σ.apply_zero] at hw
      exact (hw.trans (congrArg (σ u v) (by ring))).symm
    have hcon := σ.dist_conical (x := u) (y := m) (x' := x) (y' := x) h2t
    have htri := dist_triangle (σ u m (2 * t)) (σ x x (2 * t)) x
    rw [hxx (2 * t) h2t, add_zero] at htri
    have hτ_le : τ ≤ 2 * t := (min_le_left _ _).trans (by linarith [ht_ab.1])
    have h1 : dist (σ u v t) x ≤ (1 - 2 * t) * R + (2 * t) * ((1 - θ) * R) := by
      rw [hsub]
      nlinarith [h2t.1, h2t.2]
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτ_le hθ) hR]
  · push Not at ht_half
    have h2t : 2 * (1 - t) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht_ab.2], by linarith⟩
    have hsub : σ u v t = σ v m (2 * (1 - t)) := by
      have hw := hW u v 1 ⟨zero_le_one, le_rfl⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
        (2 * (1 - t)) h2t
      rw [σ.apply_one] at hw
      exact (hw.trans (congrArg (σ u v) (by ring))).symm
    have hcon := σ.dist_conical (x := v) (y := m) (x' := x) (y' := x) h2t
    have htri := dist_triangle (σ v m (2 * (1 - t))) (σ x x (2 * (1 - t))) x
    rw [hxx (2 * (1 - t)) h2t, add_zero] at htri
    have hτ_le : τ ≤ 2 * (1 - t) := (min_le_right _ _).trans (by linarith [ht_ab.2])
    have h1 : dist (σ u v t) x ≤
        (1 - 2 * (1 - t)) * R + (2 * (1 - t)) * ((1 - θ) * R) := by
      rw [hsub]
      nlinarith [h2t.1, h2t.2]
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτ_le hθ) hR]

/-- Radial contraction estimate toward a basepoint `x`: pulling `p` and `q` with `dist p x ≤ ρ + γ`,
`dist q x ≤ ρ + γ`, and `δ ≤ dist p q` radially toward `x` at parameter `γ / (ρ + γ)` contracts
their interior convex combination `σ p q t` cleanly inside radius `ρ`. -/
theorem dist_combo_le_of_radial_pullback (σ : ConicalBicombing X) {η : ℝ → ℝ → ℝ}
    (hη : σ.IsModulusOfUniformConvexity η) {ρ δ γ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hγ : 0 < γ)
    (hγ_δ : γ ≤ δ / 4) {x p q : X} (hp : dist p x ≤ ρ + γ) (hq : dist q x ≤ ρ + γ)
    (hpq : δ ≤ dist p q) :
    ∃ u v : X, dist u x ≤ ρ ∧ dist v x ≤ ρ ∧ dist p u ≤ γ ∧ dist q v ≤ γ ∧
      dist (σ u v (1 / 2)) x ≤ (1 - η ρ (min 2 (δ / (2 * ρ)))) * ρ := by
  set ε₀ := min 2 (δ / (2 * ρ))
  have hε₀ : ε₀ ∈ Ioc (0 : ℝ) 2 := ⟨lt_min zero_lt_two (by positivity), min_le_left _ _⟩
  obtain ⟨_, _, hmod⟩ := hη hρ hε₀
  set s := γ / (ρ + γ)
  have hs_pos : 0 < ρ + γ := by linarith
  have hs_mem : s ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hγ.le hs_pos.le, (div_le_one hs_pos).2 (by linarith)⟩
  set u := σ p x s
  set v := σ q x s
  have hux : dist u x ≤ ρ := by
    rw [σ.dist_apply_target p x hs_mem]
    have h1s : 1 - s = ρ / (ρ + γ) := by simp only [s]; field_simp; ring
    rw [h1s]
    calc (ρ / (ρ + γ)) * dist p x ≤ (ρ / (ρ + γ)) * (ρ + γ) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ = ρ := div_mul_cancel₀ ρ hs_pos.ne'
  have hvx : dist v x ≤ ρ := by
    rw [σ.dist_apply_target q x hs_mem]
    have h1s : 1 - s = ρ / (ρ + γ) := by simp only [s]; field_simp; ring
    rw [h1s]
    calc (ρ / (ρ + γ)) * dist q x ≤ (ρ / (ρ + γ)) * (ρ + γ) :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ = ρ := div_mul_cancel₀ ρ hs_pos.ne'
  have hpu : dist p u ≤ γ := by
    rw [σ.dist_source_apply p x hs_mem]
    calc s * dist p x ≤ (γ / (ρ + γ)) * (ρ + γ) :=
          mul_le_mul_of_nonneg_left hp hs_mem.1
      _ = γ := div_mul_cancel₀ γ hs_pos.ne'
  have hqv : dist q v ≤ γ := by
    rw [σ.dist_source_apply q x hs_mem]
    calc s * dist q x ≤ (γ / (ρ + γ)) * (ρ + γ) :=
          mul_le_mul_of_nonneg_left hq hs_mem.1
      _ = γ := div_mul_cancel₀ γ hs_pos.ne'
  have huv : ε₀ * ρ ≤ dist u v := by
    have htri1 := dist_triangle4 p u v q
    rw [dist_comm v q] at htri1
    have hε_le : ε₀ * ρ ≤ δ / 2 := by
      calc ε₀ * ρ ≤ (δ / (2 * ρ)) * ρ := mul_le_mul_of_nonneg_right (min_le_right _ _) hρ.le
        _ = δ / 2 := by field_simp
    linarith
  exact ⟨u, v, hux, hvx, hpu, hqv, hmod hux hvx huv⟩

/-- Equalization lemma (eventual-bound form) in a uniformly convex $W$-hyperbolic space: if
`0 < a ≤ b < 1`, `α n ∈ [a, b]`, `c ≥ 0`, both `dist (u n) x` and `dist (v n) x` are eventually at
most `c + ε` for every `ε > 0`, and `dist (σ (u n) (v n) (α n)) x → c`, then
`dist (u n) (v n) → 0`. -/
theorem tendsto_dist_zero_of_eventually_dist_le {σ : ConicalBicombing X}
    (hW : σ.IsWHyperbolic) (hUC : σ.IsUniformlyConvex) {a b c : ℝ} (ha : 0 < a) (hb : b < 1)
    {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Icc a b) (hc : 0 ≤ c) {x : X} {u v : ℕ → X}
    (hu : ∀ ε > 0, ∀ᶠ n in atTop, dist (u n) x ≤ c + ε)
    (hv : ∀ ε > 0, ∀ᶠ n in atTop, dist (v n) x ≤ c + ε)
    (hlim : Tendsto (fun n ↦ dist (σ (u n) (v n) (α n)) x) atTop (𝓝 c)) :
    Tendsto (fun n ↦ dist (u n) (v n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hdist_eq (n : ℕ) : dist (dist (u n) (v n)) 0 = dist (u n) (v n) := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  simp_rw [hdist_eq]
  rcases hc.eq_or_lt with rfl | hc_pos
  · filter_upwards [hu (δ / 3) (by positivity), hv (δ / 3) (by positivity)] with n hun hvn
    have htri := dist_triangle_right (u n) (v n) x
    linarith
  · obtain ⟨η, hη⟩ := hUC
    have hab : a ≤ b := (hα 0).1.trans (hα 0).2
    set τ := min (2 * a) (2 * (1 - b))
    have hτ_pos : 0 < τ := lt_min (by positivity) (by linarith)
    set ε₀ := min 2 ((δ / 2) / (2 * c))
    have hε₀ : ε₀ ∈ Ioc (0 : ℝ) 2 := ⟨lt_min zero_lt_two (by positivity), min_le_left _ _⟩
    obtain ⟨hθ_pos, -, -⟩ := hη hc_pos hε₀
    set θ := η c ε₀
    set γ := min (δ / 8) (τ * θ * c / 4)
    have hγ_pos : 0 < γ := lt_min (by positivity) (by positivity)
    have hτθc_pos : 0 < τ * θ * c := by positivity
    have hlim_ev : ∀ᶠ n in atTop, c - τ * θ * c / 2 < dist (σ (u n) (v n) (α n)) x :=
      hlim.eventually (Ioi_mem_nhds (by linarith))
    filter_upwards [hu γ hγ_pos, hv γ hγ_pos, hlim_ev] with n hun hvn hcn
    by_contra! hge
    have hge' : δ / 2 ≤ dist (u n) (v n) := by linarith
    obtain ⟨p, q, hpx, hqx, hup, hvq, hmid⟩ :=
      dist_combo_le_of_radial_pullback σ hη hc_pos (half_pos hδ) hγ_pos
        (by linarith [min_le_left (δ / 8) (τ * θ * c / 4)]) hun hvn hge'
    have hint := dist_interior_le_of_midpoint σ hW (hα n) ha hb hθ_pos.le hpx hqx hmid
    have hα_Icc : α n ∈ Icc (0 : ℝ) 1 := ⟨ha.le.trans (hα n).1, (hα n).2.trans hb.le⟩
    have hcon := σ.dist_conical (x := u n) (y := v n) (x' := p) (y' := q) hα_Icc
    have hcon_γ : dist (σ (u n) (v n) (α n)) (σ p q (α n)) ≤ γ := by
      nlinarith [hα_Icc.1, hα_Icc.2]
    have htri := dist_triangle (σ (u n) (v n) (α n)) (σ p q (α n)) x
    have hγ_bound : γ ≤ τ * θ * c / 4 := min_le_right _ _
    linarith

/-- Equalization lemma (`limsup` form) in a uniformly convex $W$-hyperbolic space: for bounded
sequences `u, v : ℕ → X` with `limsup (dist (u n) x) ≤ c`, `limsup (dist (v n) x) ≤ c`, and
`dist (σ (u n) (v n) (α n)) x → c` along `α n ∈ [a, b] ⊆ (0, 1)`, one has `dist (u n) (v n) → 0`. -/
theorem tendsto_dist_zero_of_limsup_le {σ : ConicalBicombing X}
    (hW : σ.IsWHyperbolic) (hUC : σ.IsUniformlyConvex) {a b c : ℝ} (ha : 0 < a) (hb : b < 1)
    {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Icc a b) (hc : 0 ≤ c) {x : X} {u v : ℕ → X}
    (hu_bdd : Bornology.IsBounded (Set.range u)) (hv_bdd : Bornology.IsBounded (Set.range v))
    (hu_lim : Filter.limsup (fun n ↦ dist (u n) x) atTop ≤ c)
    (hv_lim : Filter.limsup (fun n ↦ dist (v n) x) atTop ≤ c)
    (hlim : Tendsto (fun n ↦ dist (σ (u n) (v n) (α n)) x) atTop (𝓝 c)) :
    Tendsto (fun n ↦ dist (u n) (v n)) atTop (𝓝 0) := by
  have h_ev {w : ℕ → X} (hw_bdd : IsBounded (range w))
      (hw_lim : Filter.limsup (fun n ↦ dist (w n) x) atTop ≤ c) :
      ∀ ε > 0, ∀ᶠ n in atTop, dist (w n) x ≤ c + ε := by
    obtain ⟨R, hR⟩ := hw_bdd.subset_closedBall x
    have hbdd_top : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ dist (w n) x) :=
      ⟨R, eventually_map.2 (Eventually.of_forall fun n ↦ mem_closedBall.1 (hR (mem_range_self n)))⟩
    exact fun ε hε ↦ (eventually_lt_add_pos_of_limsup_le hbdd_top hw_lim hε).mono fun _ h ↦ h.le
  exact tendsto_dist_zero_of_eventually_dist_le hW hUC ha hb hα hc
    (h_ev hu_bdd hu_lim) (h_ev hv_bdd hv_lim) hlim

/-- Equalization lemma (eventual-bound form) specialized to any $\mathrm{UCW}$-bicombing. -/
theorem IsUCW.tendsto_dist_zero_of_eventually_dist_le {σ : ConicalBicombing X} (hσ : σ.IsUCW)
    {a b c : ℝ} (ha : 0 < a) (hb : b < 1) {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Icc a b) (hc : 0 ≤ c)
    {x : X} {u v : ℕ → X} (hu : ∀ ε > 0, ∀ᶠ n in atTop, dist (u n) x ≤ c + ε)
    (hv : ∀ ε > 0, ∀ᶠ n in atTop, dist (v n) x ≤ c + ε)
    (hlim : Tendsto (fun n ↦ dist (σ (u n) (v n) (α n)) x) atTop (𝓝 c)) :
    Tendsto (fun n ↦ dist (u n) (v n)) atTop (𝓝 0) :=
  ConicalBicombing.tendsto_dist_zero_of_eventually_dist_le hσ.isWHyperbolic hσ.isUniformlyConvex
    ha hb hα hc hu hv hlim

/-- Equalization lemma (`limsup` form) specialized to any $\mathrm{UCW}$-bicombing. -/
theorem IsUCW.tendsto_dist_zero_of_limsup_le {σ : ConicalBicombing X} (hσ : σ.IsUCW)
    {a b c : ℝ} (ha : 0 < a) (hb : b < 1) {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Icc a b) (hc : 0 ≤ c)
    {x : X} {u v : ℕ → X} (hu_bdd : Bornology.IsBounded (Set.range u))
    (hv_bdd : Bornology.IsBounded (Set.range v))
    (hu_lim : Filter.limsup (fun n ↦ dist (u n) x) atTop ≤ c)
    (hv_lim : Filter.limsup (fun n ↦ dist (v n) x) atTop ≤ c)
    (hlim : Tendsto (fun n ↦ dist (σ (u n) (v n) (α n)) x) atTop (𝓝 c)) :
    Tendsto (fun n ↦ dist (u n) (v n)) atTop (𝓝 0) :=
  ConicalBicombing.tendsto_dist_zero_of_limsup_le hσ.isWHyperbolic hσ.isUniformlyConvex ha hb hα hc
    hu_bdd hv_bdd hu_lim hv_lim hlim

end Equalization

end ConicalBicombing
end Metric

namespace Metric

/-- Equalization lemma in a $\mathrm{CAT}(0)$ metric space along `TauCeti.catZeroGeodesic`: if `u`
and `v` are bounded sequences with `limsup (dist (u n) x) ≤ c`, `limsup (dist (v n) x) ≤ c`, and
`dist (TauCeti.catZeroGeodesic (u n) (v n) (α n)) x → c` for `α n ∈ [a, b] ⊆ (0, 1)`, then
`dist (u n) (v n) → 0`. -/
theorem tendsto_dist_zero_of_catZeroGeodesic {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X]
    {a b c : ℝ} (ha : 0 < a) (hb : b < 1) {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Icc a b) (hc : 0 ≤ c)
    {x : X} {u v : ℕ → X} (hu_bdd : Bornology.IsBounded (Set.range u))
    (hv_bdd : Bornology.IsBounded (Set.range v))
    (hu_lim : Filter.limsup (fun n ↦ dist (u n) x) atTop ≤ c)
    (hv_lim : Filter.limsup (fun n ↦ dist (v n) x) atTop ≤ c)
    (hlim : Tendsto (fun n ↦ dist (TauCeti.catZeroGeodesic (u n) (v n) (α n)) x) atTop (𝓝 c)) :
    Tendsto (fun n ↦ dist (u n) (v n)) atTop (𝓝 0) :=
  ConicalBicombing.isUCW_ofCATZeroSpace.tendsto_dist_zero_of_limsup_le ha hb hα hc hu_bdd
    hv_bdd hu_lim hv_lim hlim

end Metric

