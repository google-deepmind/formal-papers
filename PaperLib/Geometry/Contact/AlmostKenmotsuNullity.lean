module

public import PaperLib.Geometry.Contact.AlmostKenmotsu
public import PaperLib.Geometry.Contact.TransSasakianCurvature
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

import Mathlib.Analysis.InnerProductSpace.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# $(\kappa, \mu)$-Nullity Almost Kenmotsu Geometry and Hyperbolic Kenmotsu Witness

Dileo–Pastore nullity distributions and rigidity theory on smooth almost Kenmotsu manifolds,
together with the canonical Kenmotsu (`(-1, 0)`-nullity) structure on hyperbolic upper half-space
`UpperHalfSpace E` (for any finite-dimensional inner product space `E` carrying an orthogonal
linear complex structure `J₀`, instantiated in every odd dimension `2n + 3 ≥ 3`).

## Main declarations
- `TauCeti.Manifold.AlmostContactMetricStructure.kappaMuNullity`, `IsKappaMuAlmostKenmotsu`,
  `kappaMuPrimeNullity`, `IsKappaMuPrimeAlmostKenmotsu`: the $(\kappa, \mu)$- and
  $(\kappa, \mu)'$-nullity distributions and predicates.
- `TauCeti.Manifold.AlmostContactMetricStructure.IsKappaMuAlmostKenmotsu.hOp_eq_zero`,
  `kappa_eq_neg_one`, `covDeriv_ξ`, `curvatureTensor_ξ`, `ricciTensor_ξ`, `ricciOperator_ξ`,
  `sectionalCurvature_ξ`: Dileo–Pastore rigidity theorem forcing `h = 0`, `κ = -1`,
  `∇_u ξ = u - η(u) ξ`, `R(u, v) ξ = -(η(v) u - η(u) v)`, `Ric(u, ξ) = -(dim M - 1) η(u)`,
  `Q ξ = -(dim M - 1) ξ`, and `K(ξ, u) = -1`.
- `TauCeti.Manifold.AlmostContactMetricStructure.IsKappaMuPrimeAlmostKenmotsu.hPrime_sq_eq`,
  `kappa_le_neg_one`, `covDerivEndo_hPrime_ξ`, `mu_eq_neg_two`: Dileo–Pastore theorem for
  $(\kappa, \mu)'$-almost Kenmotsu manifolds (`κ ≤ -1`, `(∇_ξ h') = -(μ + 2) h'`, and `μ = -2`
  whenever `h' ≠ 0`).
- `TauCeti.Manifold.hyperbolicKenmotsuStructureOf`, `hyperbolicKenmotsuStructureOf_ξ`,
  `hyperbolicKenmotsuStructureOf_η_apply`, `hyperbolicKenmotsuStructureOf_φ_apply`,
  `hyperbolicKenmotsuStructure`: canonical smooth Kenmotsu (`(-1, 0)`-nullity) structure on
  `UpperHalfSpace E`, its evaluation API, and its instantiation on
  `ℍ²ⁿ⁺³ = UpperHalfSpace (EuclideanSpace ℝ (Fin (2 * n + 2)))`.

## References

* Dibakar Dey, *Almost Kenmotsu metric as Ricci-Yamabe soliton*, arXiv:2005.02322 (2020) (source
  licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative Module VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### $(\kappa, \mu)$- and $(\kappa, \mu)'$-Nullity Distributions -/

section NullityDefinitions

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [T2Space M]

namespace AlmostContactMetricStructure

/-- The `(κ, μ)`-nullity subspace `N(κ, μ)_x ⊆ T_x M` consisting of tangent vectors `w` satisfying
`R(u, v) w = κ (⟪v, w⟫ u - ⟪u, w⟫ v) + μ (⟪v, w⟫ h u - ⟪u, w⟫ h v)` for all `u, v ∈ T_x M`. -/
@[expose] def kappaMuNullity (S : AlmostContactMetricStructure I M) (κ μ : ℝ) (x : M) :
    Submodule ℝ (TangentSpace I x) where
  carrier := {w | ∀ u v : TangentSpace I x,
    (leviCivitaConnection I M).curvatureTensor x u v w =
      κ • (inner ℝ v w • u - inner ℝ u w • v) +
        μ • (inner ℝ v w • S.hOp x u - inner ℝ u w • S.hOp x v)}
  zero_mem' u v := by simp
  add_mem' {w₁ w₂} hw₁ hw₂ u v := by
    dsimp only [Set.mem_ofPred_eq] at hw₁ hw₂ ⊢
    simp only [map_add, inner_add_right]
    rw [hw₁ u v, hw₂ u v]
    module
  smul_mem' c {w} hw u v := by
    dsimp only [Set.mem_ofPred_eq] at hw ⊢
    simp only [map_smul, real_inner_smul_right]
    rw [hw u v]
    simp only [smul_add, smul_sub, smul_smul, mul_left_comm]

/-- Unfolding lemma for `AlmostContactMetricStructure.kappaMuNullity`. -/
theorem kappaMuNullity_def (S : AlmostContactMetricStructure I M) (κ μ : ℝ) (x : M)
    (w : TangentSpace I x) :
    w ∈ S.kappaMuNullity κ μ x ↔ ∀ u v : TangentSpace I x,
      (leviCivitaConnection I M).curvatureTensor x u v w =
        κ • (inner ℝ v w • u - inner ℝ u w • v) +
          μ • (inner ℝ v w • S.hOp x u - inner ℝ u w • S.hOp x v) := Iff.rfl

/-- Membership characterization for `AlmostContactMetricStructure.kappaMuNullity`. -/
@[simp, grind =]
theorem mem_kappaMuNullity (S : AlmostContactMetricStructure I M) (κ μ : ℝ) (x : M)
    (w : TangentSpace I x) :
    w ∈ S.kappaMuNullity κ μ x ↔ ∀ u v : TangentSpace I x,
      (leviCivitaConnection I M).curvatureTensor x u v w =
        κ • (inner ℝ v w • u - inner ℝ u w • v) +
          μ • (inner ℝ v w • S.hOp x u - inner ℝ u w • S.hOp x v) := Iff.rfl

/-- An almost Kenmotsu manifold is a *`(κ, μ)`-almost Kenmotsu manifold* if `ξ` belongs everywhere
to the `(κ, μ)`-nullity distribution. -/
@[expose] def IsKappaMuAlmostKenmotsu (S : AlmostContactMetricStructure I M) (κ μ : ℝ) : Prop :=
  S.IsAlmostKenmotsu ∧ ∀ x : M, S.ξ x ∈ S.kappaMuNullity κ μ x

/-- Unfolding lemma for `AlmostContactMetricStructure.IsKappaMuAlmostKenmotsu`. -/
theorem isKappaMuAlmostKenmotsu_def (S : AlmostContactMetricStructure I M) (κ μ : ℝ) :
    S.IsKappaMuAlmostKenmotsu κ μ ↔
      S.IsAlmostKenmotsu ∧ ∀ x : M, S.ξ x ∈ S.kappaMuNullity κ μ x := Iff.rfl

/-- Characterization of `(κ, μ)`-almost Kenmotsu manifolds in terms of `R(u, v) ξ`. -/
@[grind =]
theorem isKappaMuAlmostKenmotsu_iff (S : AlmostContactMetricStructure I M) (κ μ : ℝ) :
    S.IsKappaMuAlmostKenmotsu κ μ ↔
      S.IsAlmostKenmotsu ∧ ∀ (x : M) (u v : TangentSpace I x),
        (leviCivitaConnection I M).curvatureTensor x u v (S.ξ x) =
          κ • (S.η x v • u - S.η x u • v) +
            μ • (S.η x v • S.hOp x u - S.η x u • S.hOp x v) := by
  simp only [isKappaMuAlmostKenmotsu_def, mem_kappaMuNullity, S.inner_ξ_right]

/-- The `(κ, μ)'`-nullity subspace `N'(κ, μ)_x ⊆ T_x M` consisting of tangent vectors `w`
satisfying `R(u, v) w = κ (⟪v, w⟫ u - ⟪u, w⟫ v) + μ (⟪v, w⟫ h' u - ⟪u, w⟫ h' v)` for all
`u, v ∈ T_x M`. -/
@[expose] def kappaMuPrimeNullity (S : AlmostContactMetricStructure I M) (κ μ : ℝ) (x : M) :
    Submodule ℝ (TangentSpace I x) where
  carrier := {w | ∀ u v : TangentSpace I x,
    (leviCivitaConnection I M).curvatureTensor x u v w =
      κ • (inner ℝ v w • u - inner ℝ u w • v) +
        μ • (inner ℝ v w • S.hPrime x u - inner ℝ u w • S.hPrime x v)}
  zero_mem' u v := by simp
  add_mem' {w₁ w₂} hw₁ hw₂ u v := by
    dsimp only [Set.mem_ofPred_eq] at hw₁ hw₂ ⊢
    simp only [map_add, inner_add_right]
    rw [hw₁ u v, hw₂ u v]
    module
  smul_mem' c {w} hw u v := by
    dsimp only [Set.mem_ofPred_eq] at hw ⊢
    simp only [map_smul, real_inner_smul_right]
    rw [hw u v]
    simp only [smul_add, smul_sub, smul_smul, mul_left_comm]

/-- Unfolding lemma for `AlmostContactMetricStructure.kappaMuPrimeNullity`. -/
theorem kappaMuPrimeNullity_def (S : AlmostContactMetricStructure I M) (κ μ : ℝ) (x : M)
    (w : TangentSpace I x) :
    w ∈ S.kappaMuPrimeNullity κ μ x ↔ ∀ u v : TangentSpace I x,
      (leviCivitaConnection I M).curvatureTensor x u v w =
        κ • (inner ℝ v w • u - inner ℝ u w • v) +
          μ • (inner ℝ v w • S.hPrime x u - inner ℝ u w • S.hPrime x v) := Iff.rfl

/-- Membership characterization for `AlmostContactMetricStructure.kappaMuPrimeNullity`. -/
@[simp, grind =]
theorem mem_kappaMuPrimeNullity (S : AlmostContactMetricStructure I M) (κ μ : ℝ) (x : M)
    (w : TangentSpace I x) :
    w ∈ S.kappaMuPrimeNullity κ μ x ↔ ∀ u v : TangentSpace I x,
      (leviCivitaConnection I M).curvatureTensor x u v w =
        κ • (inner ℝ v w • u - inner ℝ u w • v) +
          μ • (inner ℝ v w • S.hPrime x u - inner ℝ u w • S.hPrime x v) := Iff.rfl

/-- An almost Kenmotsu manifold is a *`(κ, μ)'`-almost Kenmotsu manifold* if `ξ` belongs
everywhere to the `(κ, μ)'`-nullity distribution. -/
@[expose] def IsKappaMuPrimeAlmostKenmotsu (S : AlmostContactMetricStructure I M) (κ μ : ℝ) :
    Prop :=
  S.IsAlmostKenmotsu ∧ ∀ x : M, S.ξ x ∈ S.kappaMuPrimeNullity κ μ x

/-- Unfolding lemma for `AlmostContactMetricStructure.IsKappaMuPrimeAlmostKenmotsu`. -/
theorem isKappaMuPrimeAlmostKenmotsu_def (S : AlmostContactMetricStructure I M) (κ μ : ℝ) :
    S.IsKappaMuPrimeAlmostKenmotsu κ μ ↔
      S.IsAlmostKenmotsu ∧ ∀ x : M, S.ξ x ∈ S.kappaMuPrimeNullity κ μ x := Iff.rfl

/-- Characterization of `(κ, μ)'`-almost Kenmotsu manifolds in terms of `R(u, v) ξ`. -/
@[grind =]
theorem isKappaMuPrimeAlmostKenmotsu_iff (S : AlmostContactMetricStructure I M) (κ μ : ℝ) :
    S.IsKappaMuPrimeAlmostKenmotsu κ μ ↔
      S.IsAlmostKenmotsu ∧ ∀ (x : M) (u v : TangentSpace I x),
        (leviCivitaConnection I M).curvatureTensor x u v (S.ξ x) =
          κ • (S.η x v • u - S.η x u • v) +
            μ • (S.η x v • S.hPrime x u - S.η x u • S.hPrime x v) := by
  simp only [isKappaMuPrimeAlmostKenmotsu_def, mem_kappaMuPrimeNullity, S.inner_ξ_right]

/-- When `h = 0` everywhere, `(κ, μ)`-nullity and `(κ, μ')'`-nullity coincide for any `μ, μ'`. -/
theorem isKappaMuAlmostKenmotsu_iff_isKappaMuPrimeAlmostKenmotsu_of_hOp_eq_zero
    {S : AlmostContactMetricStructure I M} (hz : ∀ x : M, S.hOp x = 0) (κ μ μ' : ℝ) :
    S.IsKappaMuAlmostKenmotsu κ μ ↔ S.IsKappaMuPrimeAlmostKenmotsu κ μ' := by
  have hz' : ∀ x : M, S.hPrime x = 0 := fun x ↦ by
    ext u; simp [hPrime_apply, hz x]
  simp [isKappaMuAlmostKenmotsu_iff, isKappaMuPrimeAlmostKenmotsu_iff, hz, hz']

end AlmostContactMetricStructure

end NullityDefinitions

/-! ### Helper Lemmas for Endomorphism Differentiation and Orthogonal Splitting -/

section Helpers

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem covDerivEndo_zero_nullity [T2Space M] (x : M) (w u : TangentSpace I x) :
    covDerivEndo (0 : Π y : M, TangentSpace I y →ₗ[ℝ] TangentSpace I y) x w u = 0 := by
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have hUd : MDiffAt (T% U) x := hU.contMDiffAt.mdifferentiableAt (by simp)
  have hZ : ∀ ⦃X : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% X) →
      CMDiff ∞ (T% fun y ↦ (0 : Π z : M, TangentSpace I z →ₗ[ℝ] TangentSpace I z) y (X y)) :=
    fun _ hX ↦ ((contMDiff_const (c := (0 : ℝ))).smul_section hX).congr fun y ↦ by simp
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)
  have hfun : (fun y ↦ (0 : Π z : M, TangentSpace I z →ₗ[ℝ] TangentSpace I z) y (U y)) = 0 := rfl
  rw [covDerivEndo_apply hZ hUd w, hfun, hcov.zero (Set.mem_univ x), zero_apply, Pi.zero_apply,
    LinearMap.zero_apply, sub_self]

private theorem covDerivEndo_const_smul [T2Space M]
    {T : Π x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hT : ∀ ⦃X : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% fun x ↦ T x (X x)))
    (c : ℝ) (x : M) (w u : TangentSpace I x) :
    covDerivEndo (fun y ↦ c • T y) x w u = c • covDerivEndo T x w u := by
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have hUd : MDiffAt (T% U) x := hU.contMDiffAt.mdifferentiableAt (by simp)
  have hT' : ∀ ⦃X : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% fun x ↦ (c • T x) (X x)) :=
    fun _ hX ↦ (contMDiff_const.smul_section (hT hX)).congr fun z ↦
      congrArg (TotalSpace.mk' E z) rfl
  have hTUd : MDiffAt (T% fun y ↦ T y (U y)) x := (hT hU).contMDiffAt.mdifferentiableAt (by simp)
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)
  have hfun : (fun y ↦ (c • T y) (U y)) = (fun _ : M ↦ c) • (fun y ↦ T y (U y)) := rfl
  rw [covDerivEndo_apply hT' hUd w, covDerivEndo_apply hT hUd w, hfun,
    hcov.leibniz hTUd mdifferentiableAt_const (Set.mem_univ x), mvfderiv_const]
  simp [smul_sub]

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem contMDiff_φ_comp_φ_section (S : AlmostContactMetricStructure I M) :
    ∀ ⦃X : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% fun x ↦ ((S.φ x).comp (S.φ x)) (X x)) :=
  fun _ hX ↦ S.contMDiff_φ_apply (S.contMDiff_φ_apply hX)

private theorem covDerivEndo_φ_sq_ξ [T2Space M] {S : AlmostContactMetricStructure I M}
    (h : S.IsAlmostKenmotsu) (c : ℝ) (x : M) (u : TangentSpace I x) :
    covDerivEndo (fun y ↦ c • ((S.φ y).comp (S.φ y))) x (S.ξ x) u = 0 := by
  rw [covDerivEndo_const_smul (contMDiff_φ_comp_φ_section S)]
  change c • covDerivEndo (fun y ↦ (S.φ y).comp (S.φ y)) x (S.ξ x) u = 0
  rw [covDerivEndo_comp (A := S.φ) (B := S.φ) (fun _ hX ↦ S.contMDiff_φ_apply hX)
    (fun _ hX ↦ S.contMDiff_φ_apply hX) x (S.ξ x) u,
    h.covDerivEndo_φ_ξ x, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, add_zero,
    smul_zero]

end Helpers

section NullityHelpers

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] in
private theorem φ_pow4 (S : AlmostContactMetricStructure I M) (x : M) (u : TangentSpace I x) :
    S.φ x (S.φ x (S.φ x (S.φ x u))) = -(S.φ x (S.φ x u)) := by
  calc
    S.φ x (S.φ x (S.φ x (S.φ x u))) = S.φ x (S.φ x (-u + S.η x u • S.ξ x)) := by
      rw [S.φ_apply_φ x u]
    _ = S.φ x (-S.φ x u) := by
      rw [map_add, map_neg, map_smul, S.φ_ξ, smul_zero, add_zero]
    _ = -(S.φ x (S.φ x u)) := map_neg _ _

private theorem exists_nonzero_ker_η_nullity (S : AlmostContactMetricStructure I M) (x : M)
    (hdim : 1 < Module.finrank ℝ E) :
    ∃ u : TangentSpace I x, u ≠ 0 ∧ S.η x u = 0 := by
  have hrank : 1 < Module.finrank ℝ (TangentSpace I x) := hdim
  have hsum := LinearMap.finrank_range_add_finrank_ker (S.η x)
  have hrange : Module.finrank ℝ (LinearMap.range (S.η x)) ≤ 1 := by
    simpa only [Module.finrank_self] using Submodule.finrank_le (LinearMap.range (S.η x))
  have hker : 0 < Module.finrank ℝ (LinearMap.ker (S.η x)) := by omega
  have hnt : Nontrivial (LinearMap.ker (S.η x)) := Module.finrank_pos_iff.mp hker
  obtain ⟨⟨u, hu⟩, hne⟩ := exists_ne (0 : LinearMap.ker (S.η x))
  exact ⟨u, fun h0 ↦ hne (Subtype.ext h0), LinearMap.mem_ker.mp hu⟩

end NullityHelpers

/-! ### Dileo–Pastore Rigidity Theorem for $(\kappa, \mu)$-Almost Kenmotsu Manifolds -/

namespace AlmostContactMetricStructure.IsKappaMuAlmostKenmotsu

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {S : AlmostContactMetricStructure I M} {κ μ : ℝ}

/-- Extract the underlying `IsAlmostKenmotsu` hypothesis from a `(κ, μ)`-almost Kenmotsu
structure. -/
theorem isAlmostKenmotsu [T2Space M] (h : S.IsKappaMuAlmostKenmotsu κ μ) : S.IsAlmostKenmotsu := h.1

/-- Pointwise `(κ, μ)`-nullity curvature formula for `R(u, v) ξ`. -/
theorem curvatureTensor_ξ_eq [T2Space M] (h : S.IsKappaMuAlmostKenmotsu κ μ) (x : M)
    (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (S.ξ x) =
      κ • (S.η x v • u - S.η x u • v) +
        μ • (S.η x v • S.hOp x u - S.η x u • S.hOp x v) :=
  (isKappaMuAlmostKenmotsu_iff S κ μ).mp h |>.2 x u v

/-- On a `(κ, μ)`-almost Kenmotsu manifold, the Jacobi operator satisfies
`l u = -κ • φ(φ u) + μ • h u`. -/
theorem jacobiOp_eq [T2Space M] (h : S.IsKappaMuAlmostKenmotsu κ μ) (x : M)
    (u : TangentSpace I x) :
    S.jacobiOp x u = -κ • S.φ x (S.φ x u) + μ • S.hOp x u := by
  rw [jacobiOp_apply, h.curvatureTensor_ξ_eq, S.η_ξ, one_smul, h.isAlmostKenmotsu.hOp_ξ,
    smul_zero, sub_zero, S.φ_apply_φ]
  module

/-- On a `(κ, μ)`-almost Kenmotsu manifold, `h² = (κ + 1) φ²`. -/
theorem hOp_sq_eq [T2Space M] (h : S.IsKappaMuAlmostKenmotsu κ μ) (x : M)
    (u : TangentSpace I x) :
    S.hOp x (S.hOp x u) = (κ + 1) • S.φ x (S.φ x u) := by
  have hlhs : S.φ x (S.jacobiOp x (S.φ x u)) - S.jacobiOp x u =
      (2 * κ) • S.φ x (S.φ x u) := by
    rw [h.jacobiOp_eq x (S.φ x u), h.jacobiOp_eq x u, map_add, map_smul, map_smul,
      φ_pow4, h.isAlmostKenmotsu.hOp_φ, map_neg, S.φ_apply_φ x u, S.φ_apply_φ x (S.hOp x u),
      h.isAlmostKenmotsu.η_hOp, zero_smul, add_zero, neg_neg]
    module
  have hdp := h.isAlmostKenmotsu.φ_jacobiOp_φ_sub_jacobiOp x u
  rw [hlhs, smul_sub] at hdp
  have h2 : (2 : ℝ) • S.hOp x (S.hOp x u) = (2 : ℝ) • ((κ + 1) • S.φ x (S.φ x u)) := by
    calc
      (2 : ℝ) • S.hOp x (S.hOp x u) =
          (2 : ℝ) • S.hOp x (S.hOp x u) - (2 : ℝ) • S.φ x (S.φ x u) +
            (2 : ℝ) • S.φ x (S.φ x u) := by abel
      _ = (2 * κ) • S.φ x (S.φ x u) + (2 : ℝ) • S.φ x (S.φ x u) := by rw [← hdp]
      _ = (2 : ℝ) • ((κ + 1) • S.φ x (S.φ x u)) := by module
  exact smul_right_injective (TangentSpace I x) (by norm_num : (2 : ℝ) ≠ 0) h2

/-- On a `(κ, μ)`-almost Kenmotsu manifold, `(h')² = (κ + 1) φ²`. -/
theorem hPrime_sq_eq [T2Space M] (h : S.IsKappaMuAlmostKenmotsu κ μ) (x : M)
    (u : TangentSpace I x) :
    S.hPrime x (S.hPrime x u) = (κ + 1) • S.φ x (S.φ x u) := by
  rw [h.isAlmostKenmotsu.hPrime_sq_eq_hOp_sq, h.hOp_sq_eq]

/-- In dimension `> 1`, any `(κ, μ)`-almost Kenmotsu manifold has `κ ≤ -1`. -/
theorem kappa_le_neg_one [Nonempty M] [T2Space M] (h : S.IsKappaMuAlmostKenmotsu κ μ)
    (hdim : 1 < Module.finrank ℝ E) : κ ≤ -1 := by
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨u, hu0, huη⟩ := exists_nonzero_ker_η_nullity S x hdim
  have hnorm : 0 ≤ inner ℝ (S.hOp x u) (S.hOp x u) := real_inner_self_nonneg
  rw [h.isAlmostKenmotsu.inner_hOp_right, h.hOp_sq_eq, S.φ_apply_φ, huη, zero_smul, add_zero,
    smul_neg, inner_neg_left, real_inner_smul_left] at hnorm
  have hpos : 0 < inner ℝ u u :=
    lt_of_le_of_ne real_inner_self_nonneg fun hz ↦ hu0 (inner_self_eq_zero.mp hz.symm)
  nlinarith

/-- On a `(κ, μ)`-almost Kenmotsu manifold, `(∇_ξ h') u = -μ h u - 2 h' u`. -/
theorem covDerivEndo_hPrime_ξ [T2Space M] (h : S.IsKappaMuAlmostKenmotsu κ μ) (x : M)
    (u : TangentSpace I x) :
    covDerivEndo S.hPrime x (S.ξ x) u = -μ • S.hOp x u - (2 : ℝ) • S.hPrime x u := by
  have hl := h.isAlmostKenmotsu.jacobiOp_eq_hPrime x u
  rw [h.jacobiOp_eq, h.hPrime_sq_eq] at hl
  calc
    covDerivEndo S.hPrime x (S.ξ x) u =
        (S.φ x (S.φ x u) - (κ + 1) • S.φ x (S.φ x u) - (2 : ℝ) • S.hPrime x u) -
          ((S.φ x (S.φ x u) - (κ + 1) • S.φ x (S.φ x u) - (2 : ℝ) • S.hPrime x u) -
            covDerivEndo S.hPrime x (S.ξ x) u) := by abel
    _ = (S.φ x (S.φ x u) - (κ + 1) • S.φ x (S.φ x u) - (2 : ℝ) • S.hPrime x u) -
          (-κ • S.φ x (S.φ x u) + μ • S.hOp x u) := by rw [← hl]
    _ = -μ • S.hOp x u - (2 : ℝ) • S.hPrime x u := by module

/-- **Dileo–Pastore rigidity (part 1)**: on every `(κ, μ)`-almost Kenmotsu manifold, `h' = 0`
everywhere. -/
theorem hPrime_eq_zero [T2Space M] (h : S.IsKappaMuAlmostKenmotsu κ μ) (x : M) :
    S.hPrime x = 0 := by
  have heq : (fun y ↦ (S.hPrime y).comp (S.hPrime y)) =
      fun y ↦ (κ + 1) • ((S.φ y).comp (S.φ y)) := by
    funext y; ext w; exact h.hPrime_sq_eq y w
  have hderiv : ∀ u : TangentSpace I x,
      covDerivEndo (fun y ↦ (S.hPrime y).comp (S.hPrime y)) x (S.ξ x) u = 0 := fun u ↦ by
    rw [heq]
    exact covDerivEndo_φ_sq_ξ h.isAlmostKenmotsu (κ + 1) x u
  have hsq_zero : ∀ u : TangentSpace I x, S.hPrime x (S.hPrime x u) = 0 := by
    intro u
    have hd := hderiv u
    rw [covDerivEndo_comp (fun _ hX ↦ S.contMDiff_hPrime_apply hX)
      (fun _ hX ↦ S.contMDiff_hPrime_apply hX) x (S.ξ x) u,
      h.covDerivEndo_hPrime_ξ x (S.hPrime x u), h.covDerivEndo_hPrime_ξ x u,
      map_sub, map_smul, map_smul] at hd
    have hanti : S.hOp x (S.hPrime x u) + S.hPrime x (S.hOp x u) = 0 := by
      rw [hPrime_apply, h.isAlmostKenmotsu.hOp_φ, map_neg, hPrime_apply, neg_add_cancel]
    have h4 : (-4 : ℝ) • S.hPrime x (S.hPrime x u) = 0 := by
      calc
        (-4 : ℝ) • S.hPrime x (S.hPrime x u) =
            (-μ • S.hOp x (S.hPrime x u) - (2 : ℝ) • S.hPrime x (S.hPrime x u) +
              (-μ • S.hPrime x (S.hOp x u) - (2 : ℝ) • S.hPrime x (S.hPrime x u))) +
              μ • (S.hOp x (S.hPrime x u) + S.hPrime x (S.hOp x u)) := by module
        _ = 0 := by rw [hd, hanti, smul_zero, add_zero]
    exact (smul_eq_zero.mp h4).resolve_left (by norm_num)
  ext u
  have hi : inner ℝ (S.hPrime x u) (S.hPrime x u) = 0 := by
    rw [h.isAlmostKenmotsu.inner_hPrime_right, hsq_zero u, inner_zero_left]
  exact inner_self_eq_zero.mp hi

/-- **Dileo–Pastore rigidity (part 2)**: on every `(κ, μ)`-almost Kenmotsu manifold, `h = 0`
everywhere. -/
theorem hOp_eq_zero [T2Space M] (h : S.IsKappaMuAlmostKenmotsu κ μ) (x : M) :
    S.hOp x = 0 :=
  (h.isAlmostKenmotsu.hOp_eq_zero_iff_hPrime_eq_zero x).mpr (h.hPrime_eq_zero x)

/-- **Dileo–Pastore rigidity (part 3)**: in dimension `> 1`, every `(κ, μ)`-almost Kenmotsu
manifold has `κ = -1`. -/
theorem kappa_eq_neg_one [Nonempty M] [T2Space M] (h : S.IsKappaMuAlmostKenmotsu κ μ)
    (hdim : 1 < Module.finrank ℝ E) : κ = -1 := by
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨u, hu0, huη⟩ := exists_nonzero_ker_η_nullity S x hdim
  have hsq := h.hOp_sq_eq x u
  rw [h.hOp_eq_zero x, LinearMap.zero_apply, S.φ_apply_φ, huη, zero_smul, add_zero, smul_neg]
    at hsq
  have hk : (κ + 1) • u = 0 := neg_eq_zero.mp hsq.symm
  exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp hk).resolve_right hu0)

/-- On a `(κ, μ)`-almost Kenmotsu manifold, `∇_u ξ = u - η(u) ξ`. -/
theorem covDeriv_ξ [T2Space M] (h : S.IsKappaMuAlmostKenmotsu κ μ) (x : M)
    (u : TangentSpace I x) :
    leviCivitaConnection I M S.ξ x u = u - S.η x u • S.ξ x :=
  (h.isAlmostKenmotsu.covDeriv_ξ_eq_iff_hOp_eq_zero x).mpr (h.hOp_eq_zero x) u

/-- On a `(κ, μ)`-almost Kenmotsu manifold, `R(u, v) ξ = -(η(v) u - η(u) v)`. -/
theorem curvatureTensor_ξ [T2Space M] (h : S.IsKappaMuAlmostKenmotsu κ μ) (x : M)
    (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (S.ξ x) = -(S.η x v • u - S.η x u • v) := by
  have hT0 : S.hPrime = 0 := funext fun y ↦ h.hPrime_eq_zero y
  rw [h.isAlmostKenmotsu.curvatureTensor_ξ_hPrime, hT0, Pi.zero_apply, LinearMap.zero_apply,
    covDerivEndo_zero_nullity, covDerivEndo_zero_nullity]
  simp only [LinearMap.zero_apply, add_zero, sub_zero]
  abel

/-- On a `(κ, μ)`-almost Kenmotsu manifold, `Ric(u, ξ) = -(dim M - 1) η(u)`. -/
theorem ricciTensor_ξ [T2Space M] (h : S.IsKappaMuAlmostKenmotsu κ μ) (x : M)
    (u : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u (S.ξ x) =
      -((Module.finrank ℝ E : ℝ) - 1) * S.η x u := by
  have hmap : (((leviCivitaConnection I M).curvatureTensor x).flip u).flip (S.ξ x) =
      -S.η x u • LinearMap.id + (S.η x).smulRight u := by
    ext w
    change (leviCivitaConnection I M).curvatureTensor x w u (S.ξ x) =
      -S.η x u • w + S.η x w • u
    rw [h.curvatureTensor_ξ]
    module
  rw [CovariantDerivative.ricciTensor_apply, hmap, map_add, map_smul, LinearMap.trace_id,
    LinearMap.trace_smulRight, (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq, smul_eq_mul]
  ring

/-- On a `(κ, μ)`-almost Kenmotsu manifold, `Ric(ξ, u) = -(dim M - 1) η(u)`. -/
theorem ricciTensor_ξ_left [T2Space M] (h : S.IsKappaMuAlmostKenmotsu κ μ) (x : M)
    (u : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x (S.ξ x) u =
      -((Module.finrank ℝ E : ℝ) - 1) * S.η x u := by
  rw [CovariantDerivative.IsMetricCompatible.ricciTensor_comm (cov := leviCivitaConnection I M)
    (isMetricCompatible_leviCivitaConnection (I := I) (M := M))
    (isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)).torsion, h.ricciTensor_ξ]

/-- On a `(κ, μ)`-almost Kenmotsu manifold, `Q ξ = -(dim M - 1) ξ`. -/
theorem ricciOperator_ξ [T2Space M] (h : S.IsKappaMuAlmostKenmotsu κ μ) (x : M) :
    ricciOperator I x (S.ξ x) = -((Module.finrank ℝ E : ℝ) - 1) • S.ξ x := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_ricciOperator, h.ricciTensor_ξ_left, real_inner_smul_left, S.inner_ξ_left]

/-- On a `(κ, μ)`-almost Kenmotsu manifold, every plane spanned by `ξ` and a nonzero vector
`u ∈ ker η` has sectional curvature `-1`. -/
theorem sectionalCurvature_ξ [T2Space M] (h : S.IsKappaMuAlmostKenmotsu κ μ) (x : M)
    {u : TangentSpace I x} (hu0 : u ≠ 0) (huη : S.η x u = 0) :
    (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection (I := I) (M := M)) x (S.ξ x) u = -1 := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hnum : inner ℝ ((leviCivitaConnection I M).curvatureTensor x (S.ξ x) u u) (S.ξ x) =
      -inner ℝ u u := by
    have hanti : (leviCivitaConnection I M).curvatureTensor x (S.ξ x) u (S.ξ x) =
        -(leviCivitaConnection I M).curvatureTensor x u (S.ξ x) (S.ξ x) :=
      congrArg (fun L ↦ L (S.ξ x)) ((leviCivitaConnection I M).curvatureTensor_antisymm x (S.ξ x) u)
    rw [hmc.inner_curvatureTensor_eq_neg x (S.ξ x) u u (S.ξ x), hanti, inner_neg_right, neg_neg,
      h.curvatureTensor_ξ]
    simp only [huη, zero_smul, S.η_ξ, one_smul, sub_zero, inner_neg_right]
  have hgram : (Matrix.gram ℝ ![S.ξ x, u]).det = inner ℝ u u := by
    rw [Matrix.real_det_gram_fin_two, S.inner_ξ_ξ, S.inner_ξ_left, huη]
    ring
  rw [CovariantDerivative.sectionalCurvature_apply, hnum, hgram]
  have hu2 : inner ℝ u u ≠ 0 := fun hz ↦ hu0 (inner_self_eq_zero.mp hz)
  field_simp

end AlmostContactMetricStructure.IsKappaMuAlmostKenmotsu

/-! ### Dileo–Pastore Symmetry Theorem for $(\kappa, \mu)'$-Almost Kenmotsu Manifolds -/

namespace AlmostContactMetricStructure.IsKappaMuPrimeAlmostKenmotsu

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {S : AlmostContactMetricStructure I M} {κ μ : ℝ}

/-- Extract the underlying `IsAlmostKenmotsu` hypothesis from a `(κ, μ)'`-almost Kenmotsu
structure. -/
theorem isAlmostKenmotsu [T2Space M] (h : S.IsKappaMuPrimeAlmostKenmotsu κ μ) :
    S.IsAlmostKenmotsu := h.1

/-- Pointwise `(κ, μ)'`-nullity curvature formula for `R(u, v) ξ`. -/
theorem curvatureTensor_ξ_eq [T2Space M] (h : S.IsKappaMuPrimeAlmostKenmotsu κ μ) (x : M)
    (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (S.ξ x) =
      κ • (S.η x v • u - S.η x u • v) +
        μ • (S.η x v • S.hPrime x u - S.η x u • S.hPrime x v) :=
  (isKappaMuPrimeAlmostKenmotsu_iff S κ μ).mp h |>.2 x u v

/-- On a `(κ, μ)'`-almost Kenmotsu manifold, `l u = -κ • φ(φ u) + μ • h' u`. -/
theorem jacobiOp_eq [T2Space M] (h : S.IsKappaMuPrimeAlmostKenmotsu κ μ) (x : M)
    (u : TangentSpace I x) :
    S.jacobiOp x u = -κ • S.φ x (S.φ x u) + μ • S.hPrime x u := by
  rw [jacobiOp_apply, h.curvatureTensor_ξ_eq, S.η_ξ, one_smul, S.hPrime_ξ, smul_zero, sub_zero,
    S.φ_apply_φ]
  module

/-- On a `(κ, μ)'`-almost Kenmotsu manifold, `(h')² = (κ + 1) φ²`. -/
theorem hPrime_sq_eq [T2Space M] (h : S.IsKappaMuPrimeAlmostKenmotsu κ μ) (x : M)
    (u : TangentSpace I x) :
    S.hPrime x (S.hPrime x u) = (κ + 1) • S.φ x (S.φ x u) := by
  have hlhs : S.φ x (S.jacobiOp x (S.φ x u)) - S.jacobiOp x u =
      (2 * κ) • S.φ x (S.φ x u) := by
    rw [h.jacobiOp_eq x (S.φ x u), h.jacobiOp_eq x u, map_add, map_smul, map_smul,
      φ_pow4, h.isAlmostKenmotsu.hPrime_φ_eq_neg_φ_hPrime, map_neg, S.φ_apply_φ x u,
      S.φ_apply_φ x (S.hPrime x u), h.isAlmostKenmotsu.η_hPrime, zero_smul, add_zero, neg_neg]
    module
  have hdp := h.isAlmostKenmotsu.φ_jacobiOp_φ_sub_jacobiOp_hPrime x u
  rw [hlhs, smul_sub] at hdp
  have h2 : (2 : ℝ) • S.hPrime x (S.hPrime x u) = (2 : ℝ) • ((κ + 1) • S.φ x (S.φ x u)) := by
    calc
      (2 : ℝ) • S.hPrime x (S.hPrime x u) =
          (2 : ℝ) • S.hPrime x (S.hPrime x u) - (2 : ℝ) • S.φ x (S.φ x u) +
            (2 : ℝ) • S.φ x (S.φ x u) := by abel
      _ = (2 * κ) • S.φ x (S.φ x u) + (2 : ℝ) • S.φ x (S.φ x u) := by rw [← hdp]
      _ = (2 : ℝ) • ((κ + 1) • S.φ x (S.φ x u)) := by module
  exact smul_right_injective (TangentSpace I x) (by norm_num : (2 : ℝ) ≠ 0) h2

/-- On a `(κ, μ)'`-almost Kenmotsu manifold, `h² = (κ + 1) φ²`. -/
theorem hOp_sq_eq [T2Space M] (h : S.IsKappaMuPrimeAlmostKenmotsu κ μ) (x : M)
    (u : TangentSpace I x) :
    S.hOp x (S.hOp x u) = (κ + 1) • S.φ x (S.φ x u) := by
  rw [← h.isAlmostKenmotsu.hPrime_sq_eq_hOp_sq, h.hPrime_sq_eq]

/-- In dimension `> 1`, any `(κ, μ)'`-almost Kenmotsu manifold has `κ ≤ -1`. -/
theorem kappa_le_neg_one [Nonempty M] [T2Space M] (h : S.IsKappaMuPrimeAlmostKenmotsu κ μ)
    (hdim : 1 < Module.finrank ℝ E) : κ ≤ -1 := by
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨u, hu0, huη⟩ := exists_nonzero_ker_η_nullity S x hdim
  have hnorm : 0 ≤ inner ℝ (S.hPrime x u) (S.hPrime x u) := real_inner_self_nonneg
  rw [h.isAlmostKenmotsu.inner_hPrime_right, h.hPrime_sq_eq, S.φ_apply_φ, huη, zero_smul,
    add_zero, smul_neg, inner_neg_left, real_inner_smul_left] at hnorm
  have hpos : 0 < inner ℝ u u :=
    lt_of_le_of_ne real_inner_self_nonneg fun hz ↦ hu0 (inner_self_eq_zero.mp hz.symm)
  nlinarith

/-- On a `(κ, μ)'`-almost Kenmotsu manifold, `(∇_ξ h') u = -(μ + 2) • h' u`. -/
theorem covDerivEndo_hPrime_ξ [T2Space M] (h : S.IsKappaMuPrimeAlmostKenmotsu κ μ) (x : M)
    (u : TangentSpace I x) :
    covDerivEndo S.hPrime x (S.ξ x) u = -(μ + 2) • S.hPrime x u := by
  have hl := h.isAlmostKenmotsu.jacobiOp_eq_hPrime x u
  rw [h.jacobiOp_eq, h.hPrime_sq_eq] at hl
  calc
    covDerivEndo S.hPrime x (S.ξ x) u =
        (S.φ x (S.φ x u) - (κ + 1) • S.φ x (S.φ x u) - (2 : ℝ) • S.hPrime x u) -
          ((S.φ x (S.φ x u) - (κ + 1) • S.φ x (S.φ x u) - (2 : ℝ) • S.hPrime x u) -
            covDerivEndo S.hPrime x (S.ξ x) u) := by abel
    _ = (S.φ x (S.φ x u) - (κ + 1) • S.φ x (S.φ x u) - (2 : ℝ) • S.hPrime x u) -
          (-κ • S.φ x (S.φ x u) + μ • S.hPrime x u) := by rw [← hl]
    _ = -(μ + 2) • S.hPrime x u := by module

/-- **Dileo–Pastore `(κ, μ)'` theorem**: on any `(κ, μ)'`-almost Kenmotsu manifold admitting a
point where `h' ≠ 0`, necessarily `μ = -2`. -/
theorem mu_eq_neg_two [T2Space M] (h : S.IsKappaMuPrimeAlmostKenmotsu κ μ)
    (hne : ∃ x : M, S.hPrime x ≠ 0) : μ = -2 := by
  obtain ⟨x, hx⟩ := hne
  have hsq_ne : ∃ u : TangentSpace I x, S.hPrime x (S.hPrime x u) ≠ 0 := by
    by_contra hzero
    push Not at hzero
    apply hx
    ext u
    have hi : inner ℝ (S.hPrime x u) (S.hPrime x u) = 0 := by
      rw [h.isAlmostKenmotsu.inner_hPrime_right, hzero u, inner_zero_left]
    exact inner_self_eq_zero.mp hi
  obtain ⟨u, hu⟩ := hsq_ne
  have heq : (fun y ↦ (S.hPrime y).comp (S.hPrime y)) =
      fun y ↦ (κ + 1) • ((S.φ y).comp (S.φ y)) := by
    funext y; ext w; exact h.hPrime_sq_eq y w
  have hd : covDerivEndo (fun y ↦ (S.hPrime y).comp (S.hPrime y)) x (S.ξ x) u = 0 := by
    rw [heq]
    exact covDerivEndo_φ_sq_ξ h.isAlmostKenmotsu (κ + 1) x u
  rw [covDerivEndo_comp (fun _ hX ↦ S.contMDiff_hPrime_apply hX)
    (fun _ hX ↦ S.contMDiff_hPrime_apply hX) x (S.ξ x) u,
    h.covDerivEndo_hPrime_ξ x (S.hPrime x u), h.covDerivEndo_hPrime_ξ x u, map_smul] at hd
  have h2mu : (-2 * (μ + 2)) • S.hPrime x (S.hPrime x u) = 0 := by
    calc
      (-2 * (μ + 2)) • S.hPrime x (S.hPrime x u) =
          -(μ + 2) • S.hPrime x (S.hPrime x u) + -(μ + 2) • S.hPrime x (S.hPrime x u) := by
        module
      _ = 0 := hd
  have hc : -2 * (μ + 2) = 0 := (smul_eq_zero.mp h2mu).resolve_right hu
  linarith

/-- Equivalent form of `mu_eq_neg_two` assuming `∃ x, h_x ≠ 0`. -/
theorem mu_eq_neg_two_of_hOp_ne_zero [T2Space M] (h : S.IsKappaMuPrimeAlmostKenmotsu κ μ)
    (hne : ∃ x : M, S.hOp x ≠ 0) : μ = -2 := by
  obtain ⟨x, hx⟩ := hne
  exact h.mu_eq_neg_two ⟨x, mt (h.isAlmostKenmotsu.hOp_eq_zero_iff_hPrime_eq_zero x).mpr hx⟩

end AlmostContactMetricStructure.IsKappaMuPrimeAlmostKenmotsu

/-! ### Canonical Positive Witness: Hyperbolic Upper Half-Space `UpperHalfSpace E` -/

section HyperbolicWitness

open TauCeti.UpperHalfSpace

section GeneralOrthogonalComplex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "P" => WithLp 2 (E × ℝ)
local notation "J" => 𝓘(ℝ, P)

private def vertVec : P := WithLp.toLp 2 ((0 : E), (1 : ℝ))

omit [FiniteDimensional ℝ E] in
private def fstLM : P →ₗ[ℝ] E :=
  LinearMap.fst ℝ E ℝ ∘ₗ (WithLp.linearEquiv 2 ℝ (E × ℝ)).toLinearMap

omit [FiniteDimensional ℝ E] in
private def sndLM : P →ₗ[ℝ] ℝ :=
  LinearMap.snd ℝ E ℝ ∘ₗ (WithLp.linearEquiv 2 ℝ (E × ℝ)).toLinearMap

omit [FiniteDimensional ℝ E] in
private theorem fstLM_toLp (a : E) (b : ℝ) : fstLM (WithLp.toLp 2 (a, b)) = a := rfl

omit [FiniteDimensional ℝ E] in
private theorem sndLM_toLp (a : E) (b : ℝ) : sndLM (WithLp.toLp 2 (a, b)) = b := rfl

omit [FiniteDimensional ℝ E] in
private theorem withLp_prod_ext {p q : P}
    (hfst : fstLM p = fstLM q) (hsnd : sndLM p = sndLM q) : p = q :=
  (WithLp.ext_iff 2).mpr (Prod.ext hfst hsnd)

private def uhsPhi (J₀ : E →ₗᵢ[ℝ] E) (x : UpperHalfSpace E) :
    TangentSpace J x →ₗ[ℝ] TangentSpace J x where
  toFun v := (tangentSpaceCastModel J x).symm
    (WithLp.toLp 2 (J₀ (fstLM (tangentSpaceCastModel J x v)), (0 : ℝ)))
  map_add' u v := by
    apply (tangentSpaceCastModel J x).injective
    apply withLp_prod_ext <;>
      simp only [map_add, ContinuousLinearEquiv.apply_symm_apply, fstLM_toLp, sndLM_toLp, add_zero]
  map_smul' c v := by
    apply (tangentSpaceCastModel J x).injective
    apply withLp_prod_ext <;>
      simp only [map_smul, ContinuousLinearEquiv.apply_symm_apply, fstLM_toLp, sndLM_toLp,
        RingHom.id_apply, smul_zero]

private def uhsEta (x : UpperHalfSpace E) : TangentSpace J x →ₗ[ℝ] ℝ where
  toFun v := -sndLM (tangentSpaceCastModel J x v) / height x
  map_add' u v := by rw [map_add, map_add]; ring
  map_smul' c v := by rw [map_smul, map_smul]; simp only [smul_eq_mul, RingHom.id_apply]; ring

private def uhsXi (x : UpperHalfSpace E) : TangentSpace J x :=
  (-height x) • constantField vertVec x

omit [FiniteDimensional ℝ E] in
private theorem contMDiff_height :
    ContMDiff J 𝓘(ℝ) ∞ (height : UpperHalfSpace E → ℝ) := by
  have heq : (height : UpperHalfSpace E → ℝ) = (WithLp.sndL 2 ℝ E ℝ) ∘ coe :=
    funext fun x ↦ (snd_coe x).symm
  rw [heq]
  exact (((WithLp.sndL 2 ℝ E ℝ).contDiff.contMDiff).comp contMDiff_coe).of_le le_top

private theorem uhs_decomp (x : UpperHalfSpace E) (v : TangentSpace J x) :
    v = (∑ i : Fin (Module.finrank ℝ E),
        (height x ^ 2 * inner ℝ v
          (constantField (WithLp.toLp 2 (stdOrthonormalBasis ℝ E i, (0 : ℝ))) x)) •
          constantField (WithLp.toLp 2 (stdOrthonormalBasis ℝ E i, (0 : ℝ))) x) +
      (height x ^ 2 * inner ℝ v (constantField vertVec x)) •
        constantField vertVec x := by
  let bE := stdOrthonormalBasis ℝ E
  apply (tangentSpaceCastModel J x).injective
  rw [map_add, map_sum, map_smul]
  have hne : height x ^ 2 ≠ 0 := pow_ne_zero 2 (height_pos x).ne'
  have hcoord : ∀ i : Fin (Module.finrank ℝ E),
      height x ^ 2 * inner ℝ v (constantField (WithLp.toLp 2 (bE i, (0 : ℝ))) x) =
        inner ℝ (fstLM (tangentSpaceCastModel J x v)) (bE i) := by
    intro i
    rw [inner_def, constantField_apply, ContinuousLinearEquiv.apply_symm_apply,
      mul_div_cancel₀ _ hne, WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_zero_right,
      add_zero]
    rfl
  have hvcoord : height x ^ 2 * inner ℝ v (constantField vertVec x) =
      sndLM (tangentSpaceCastModel J x v) := by
    rw [inner_def, constantField_apply, ContinuousLinearEquiv.apply_symm_apply,
      mul_div_cancel₀ _ hne, vertVec, WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_zero_right,
      zero_add, RCLike.inner_apply, conj_trivial, one_mul]
    rfl
  have hsum_eq : (∑ i : Fin (Module.finrank ℝ E),
        tangentSpaceCastModel J x ((height x ^ 2 * inner ℝ v
          (constantField (WithLp.toLp 2 (bE i, (0 : ℝ))) x)) •
          constantField (WithLp.toLp 2 (bE i, (0 : ℝ))) x)) =
      ∑ i : Fin (Module.finrank ℝ E),
        inner ℝ (fstLM (tangentSpaceCastModel J x v)) (bE i) •
          WithLp.toLp 2 (bE i, (0 : ℝ)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [hcoord i, map_smul, constantField_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [hsum_eq, hvcoord, constantField_apply, ContinuousLinearEquiv.apply_symm_apply, vertVec]
  apply withLp_prod_ext
  · rw [map_add, map_sum, map_smul]
    simp only [map_smul, fstLM_toLp, smul_zero, add_zero]
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]]
    exact (bE.sum_repr' (fstLM (tangentSpaceCastModel J x v))).symm
  · rw [map_add, map_sum, map_smul]
    simp only [map_smul, sndLM_toLp, smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_add,
      mul_one]

private theorem uhsPhi_eq_sum (J₀ : E →ₗᵢ[ℝ] E) (x : UpperHalfSpace E)
    (v : TangentSpace J x) :
    uhsPhi J₀ x v =
      ∑ i : Fin (Module.finrank ℝ E),
        (height x ^ 2 * inner ℝ v
          (constantField (WithLp.toLp 2 (stdOrthonormalBasis ℝ E i, (0 : ℝ))) x)) •
          constantField (WithLp.toLp 2 (J₀ (stdOrthonormalBasis ℝ E i), (0 : ℝ))) x := by
  let bE := stdOrthonormalBasis ℝ E
  apply (tangentSpaceCastModel J x).injective
  rw [map_sum]
  have hne : height x ^ 2 ≠ 0 := pow_ne_zero 2 (height_pos x).ne'
  have hcoord : ∀ i : Fin (Module.finrank ℝ E),
      height x ^ 2 * inner ℝ v (constantField (WithLp.toLp 2 (bE i, (0 : ℝ))) x) =
        inner ℝ (fstLM (tangentSpaceCastModel J x v)) (bE i) := by
    intro i
    rw [inner_def, constantField_apply, ContinuousLinearEquiv.apply_symm_apply,
      mul_div_cancel₀ _ hne, WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_zero_right,
      add_zero]
    rfl
  have hsum_eq : (∑ i : Fin (Module.finrank ℝ E),
        tangentSpaceCastModel J x ((height x ^ 2 * inner ℝ v
          (constantField (WithLp.toLp 2 (bE i, (0 : ℝ))) x)) •
          constantField (WithLp.toLp 2 (J₀ (bE i), (0 : ℝ))) x)) =
      ∑ i : Fin (Module.finrank ℝ E),
        inner ℝ (fstLM (tangentSpaceCastModel J x v)) (bE i) •
          WithLp.toLp 2 (J₀ (bE i), (0 : ℝ)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [hcoord i, map_smul, constantField_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [hsum_eq]
  change WithLp.toLp 2 (J₀ (fstLM (tangentSpaceCastModel J x v)), (0 : ℝ)) = _
  apply withLp_prod_ext
  · rw [map_sum]
    simp only [map_smul, fstLM_toLp]
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]]
    have hsum := bE.sum_repr' (fstLM (tangentSpaceCastModel J x v))
    calc
      J₀ (fstLM (tangentSpaceCastModel J x v)) =
          J₀ (∑ i, ⟪bE i, fstLM (tangentSpaceCastModel J x v)⟫_ℝ • bE i) := by
        rw [hsum]
      _ = ∑ i, ⟪bE i, fstLM (tangentSpaceCastModel J x v)⟫_ℝ • J₀ (bE i) := by
        simp [map_sum, map_smul]
  · rw [map_sum]
    simp only [map_smul, sndLM_toLp, smul_eq_mul, mul_zero, Finset.sum_const_zero]

private theorem contMDiff_finset_sum_section {ι : Type*} (s : Finset ι)
    (W : ι → Π x : UpperHalfSpace E, TangentSpace J x)
    (hW : ∀ i ∈ s, ContMDiff J (𝓘(ℝ, P)).tangent ∞
      (fun x ↦ (⟨x, W i x⟩ : TangentBundle J _))) :
    ContMDiff J (𝓘(ℝ, P)).tangent ∞
      (fun x ↦ (⟨x, ∑ i ∈ s, W i x⟩ : TangentBundle J (UpperHalfSpace E))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz : ContMDiff J (𝓘(ℝ, P)).tangent ∞ (fun x : UpperHalfSpace E ↦
        (⟨x, (0 : ℝ) • constantField vertVec x⟩ : TangentBundle J (UpperHalfSpace E))) :=
      (contMDiff_const (c := (0 : ℝ))).smul_section (contMDiff_constantField vertVec)
    exact hz.congr fun x ↦ by simp
  | @insert a s ha ih =>
    have ha' := hW a (Finset.mem_insert_self a s)
    have ih' := ih fun i hi ↦ hW i (Finset.mem_insert_of_mem hi)
    exact (ha'.add_section ih').congr fun x ↦
      congrArg (TotalSpace.mk' P x) (Finset.sum_insert ha)

/-- Canonical smooth Kenmotsu almost contact metric structure on hyperbolic upper half-space
`UpperHalfSpace E` induced by any orthogonal linear complex structure `J₀ : E →ₗᵢ[ℝ] E` with
`J₀² = -id`. Here `ξ = -t ∂_t`, `η = -dt / t`, and `φ(v, s) = (J₀ v, 0)`. -/
def hyperbolicKenmotsuStructureOf (J₀ : E →ₗᵢ[ℝ] E) (hJ : ∀ v : E, J₀ (J₀ v) = -v) :
    AlmostContactMetricStructure J (UpperHalfSpace E) where
  toAlmostContact x :=
    { φ := uhsPhi J₀ x
      ξ := uhsXi x
      η := uhsEta x
      η_ξ := by
        simp only [uhsEta, uhsXi, constantField_apply, vertVec, LinearMap.coe_mk, AddHom.coe_mk,
          map_smul, ContinuousLinearEquiv.apply_symm_apply, sndLM_toLp, smul_eq_mul]
        have hne : height x ≠ 0 := (height_pos x).ne'
        field_simp
      φ_apply_φ v := by
        apply (tangentSpaceCastModel J x).injective
        simp only [uhsPhi, uhsEta, uhsXi, constantField_apply, vertVec, LinearMap.coe_mk,
          AddHom.coe_mk, map_add, map_neg, map_smul, ContinuousLinearEquiv.apply_symm_apply]
        apply withLp_prod_ext
        · simp only [map_add, map_neg, map_smul, fstLM_toLp, hJ, smul_zero, add_zero]
        · simp only [map_add, map_neg, map_smul, sndLM_toLp, smul_eq_mul, mul_one]
          have hne : height x ≠ 0 := (height_pos x).ne'
          field_simp
          ring }
  contMDiff_ξ := contMDiff_height.neg.smul_section (contMDiff_constantField vertVec)
  contMDiff_φ_apply X hX := by
    let bE := stdOrthonormalBasis ℝ E
    let W : Fin (Module.finrank ℝ E) → Π x : UpperHalfSpace E, TangentSpace J x := fun i x ↦
      (height x ^ 2 * inner ℝ (X x) (constantField (WithLp.toLp 2 (bE i, (0 : ℝ))) x)) •
        constantField (WithLp.toLp 2 (J₀ (bE i), (0 : ℝ))) x
    have hterm : ∀ i : Fin (Module.finrank ℝ E),
        ContMDiff J (𝓘(ℝ, P)).tangent ∞ (fun x : UpperHalfSpace E ↦
          (⟨x, W i x⟩ : TangentBundle J (UpperHalfSpace E))) := fun i ↦
      ((contMDiff_height.pow 2).mul
        (ContMDiff.inner_bundle (IB := J) (F := P)
          (E := fun y : UpperHalfSpace E ↦ TangentSpace J y)
          hX (contMDiff_constantField _))).smul_section (contMDiff_constantField _)
    exact (contMDiff_finset_sum_section Finset.univ W fun i _ ↦ hterm i).congr fun x ↦
      congrArg (TotalSpace.mk' P x) (uhsPhi_eq_sum J₀ x (X x))
  inner_φ_φ x u v := by
    rw [inner_def, inner_def]
    simp only [uhsPhi, uhsEta, LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearEquiv.apply_symm_apply, WithLp.prod_inner_apply,
      J₀.inner_map_map, inner_zero_right, add_zero]
    have h1 : inner ℝ (WithLp.ofLp (tangentSpaceCastModel J x u)).1
        (WithLp.ofLp (tangentSpaceCastModel J x v)).1 =
        inner ℝ (fstLM (tangentSpaceCastModel J x u))
          (fstLM (tangentSpaceCastModel J x v)) := rfl
    have h2 : inner ℝ (WithLp.ofLp (tangentSpaceCastModel J x u)).2
        (WithLp.ofLp (tangentSpaceCastModel J x v)).2 =
        sndLM (tangentSpaceCastModel J x u) * sndLM (tangentSpaceCastModel J x v) :=
      mul_comm _ _
    rw [h1, h2]
    have hne : height x ≠ 0 := (height_pos x).ne'
    field_simp
    ring

private theorem covDerivPhi_zero_right (S : AlmostContactMetricStructure J (UpperHalfSpace E))
    (X : Π x : UpperHalfSpace E, TangentSpace J x) (x : UpperHalfSpace E) :
    S.covDerivPhi X 0 x = 0 := by
  have hφ0 : (fun y ↦ S.φ y ((0 : Π z : UpperHalfSpace E, TangentSpace J z) y)) = 0 :=
    funext fun y ↦ map_zero (S.φ y)
  have hcov := (leviCivitaConnection J (UpperHalfSpace E)).isCovariantDerivativeOn (s := Set.univ)
  rw [AlmostContactMetricStructure.covDerivPhi_def, hφ0, hcov.zero (Set.mem_univ x), zero_apply,
    map_zero, sub_self]

private theorem covDerivPhi_sum_right {ι : Type*}
    (S : AlmostContactMetricStructure J (UpperHalfSpace E))
    (X : Π x : UpperHalfSpace E, TangentSpace J x) (s : Finset ι)
    (W : ι → Π x : UpperHalfSpace E, TangentSpace J x)
    (hW : ∀ i ∈ s, ContMDiff J (𝓘(ℝ, P)).tangent ∞
      (fun x ↦ (⟨x, W i x⟩ : TangentBundle J _)))
    (x : UpperHalfSpace E) :
    S.covDerivPhi X (fun y ↦ ∑ i ∈ s, W i y) x = ∑ i ∈ s, S.covDerivPhi X (W i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change S.covDerivPhi X 0 x = 0
    exact covDerivPhi_zero_right S X x
  | @insert a s ha ih =>
    have ha' := hW a (Finset.mem_insert_self a s)
    have ihW := contMDiff_finset_sum_section s W fun i hi ↦ hW i (Finset.mem_insert_of_mem hi)
    have hsplit : (fun y ↦ ∑ i ∈ insert a s, W i y) = W a + fun y ↦ ∑ i ∈ s, W i y :=
      funext fun y ↦ Finset.sum_insert ha
    rw [hsplit, S.covDerivPhi_add_right X ha' ihW x, Finset.sum_insert ha,
      ih fun i hi ↦ hW i (Finset.mem_insert_of_mem hi)]

private theorem uhs_covDerivPhi_const (J₀ : E →ₗᵢ[ℝ] E) (hJ : ∀ v : E, J₀ (J₀ v) = -v)
    (u v : P) (x : UpperHalfSpace E) :
    (hyperbolicKenmotsuStructureOf J₀ hJ).covDerivPhi (constantField u) (constantField v) x =
      inner ℝ ((hyperbolicKenmotsuStructureOf J₀ hJ).φ x (constantField u x)) (constantField v x) •
          (hyperbolicKenmotsuStructureOf J₀ hJ).ξ x -
        (hyperbolicKenmotsuStructureOf J₀ hJ).η x (constantField v x) •
          (hyperbolicKenmotsuStructureOf J₀ hJ).φ x (constantField u x) := by
  let Jv : P := WithLp.toLp 2 (J₀ (fstLM v), (0 : ℝ))
  have hφv : (fun y : UpperHalfSpace E ↦
      (hyperbolicKenmotsuStructureOf J₀ hJ).φ y (constantField v y)) = constantField Jv :=
    funext fun y ↦ by
      apply (tangentSpaceCastModel J y).injective
      change tangentSpaceCastModel J y (uhsPhi J₀ y (constantField v y)) =
        tangentSpaceCastModel J y (constantField Jv y)
      simp [uhsPhi, Jv]
  have hskew : inner ℝ (J₀ (fstLM u)) (fstLM v) = -inner ℝ (fstLM u) (J₀ (fstLM v)) := by
    have h := J₀.inner_map_map (J₀ (fstLM u)) (fstLM v)
    rw [hJ, inner_neg_left] at h
    exact h.symm
  apply (tangentSpaceCastModel J x).injective
  rw [AlmostContactMetricStructure.covDerivPhi_def, hφv]
  have hcon_u : constantField u x = (tangentSpaceCastModel J x).symm u := constantField_apply u x
  rw [hcon_u, map_sub, leviCivitaConnection_const_apply]
  have hφ_cast : ∀ w : TangentSpace J x,
      tangentSpaceCastModel J x ((hyperbolicKenmotsuStructureOf J₀ hJ).φ x w) =
        WithLp.toLp 2 (J₀ (fstLM (tangentSpaceCastModel J x w)), (0 : ℝ)) :=
    fun w ↦ by
      change tangentSpaceCastModel J x (uhsPhi J₀ x w) = _
      simp [uhsPhi]
  rw [hφ_cast, leviCivitaConnection_const_apply]
  have hinner_lhs : inner ℝ ((hyperbolicKenmotsuStructureOf J₀ hJ).φ x (constantField u x))
      (constantField v x) = inner ℝ (J₀ (fstLM u)) (fstLM v) / height x ^ 2 := by
    rw [inner_def, hφ_cast, constantField_apply, constantField_apply,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
      WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_zero_left, add_zero]
    rfl
  have heta_v : (hyperbolicKenmotsuStructureOf J₀ hJ).η x (constantField v x) =
      -sndLM v / height x := by
    change uhsEta x (constantField v x) = _
    simp [uhsEta, constantField_apply]
  have hxi_cast : tangentSpaceCastModel J x ((hyperbolicKenmotsuStructureOf J₀ hJ).ξ x) =
      (-height x) • vertVec := by
    change tangentSpaceCastModel J x (uhsXi x) = _
    simp [uhsXi, constantField_apply]
  rw [← hcon_u]
  simp only [map_sub, map_smul, hinner_lhs, heta_v, hxi_cast, hφ_cast]
  simp only [Jv, vertVec, constantField_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hne : height x ≠ 0 := (height_pos x).ne'
  apply withLp_prod_ext
  · simp only [map_sub, map_smul, fstLM_toLp, WithLp.toLp_snd, map_zero, smul_zero, zero_sub]
    have hv : v.snd = sndLM v := rfl
    rw [hv, div_eq_mul_inv]
    module
  · simp only [map_sub, map_smul, sndLM_toLp, WithLp.toLp_snd, smul_eq_mul, mul_zero,
      sub_zero, zero_mul, mul_one, WithLp.prod_inner_apply, inner_zero_right, add_zero]
    have hu1 : (WithLp.ofLp u).1 = fstLM u := rfl
    rw [hu1, hskew]
    field_simp

/-- The canonical structure `hyperbolicKenmotsuStructureOf J₀ hJ` on `UpperHalfSpace E` is
`1`-Kenmotsu (`IsBetaKenmotsu (fun _ ↦ 1)`). -/
theorem isBetaKenmotsu_one_hyperbolicKenmotsuStructureOf (J₀ : E →ₗᵢ[ℝ] E)
    (hJ : ∀ v : E, J₀ (J₀ v) = -v) :
    (hyperbolicKenmotsuStructureOf J₀ hJ).IsBetaKenmotsu (fun _ ↦ 1) := by
  rw [AlmostContactMetricStructure.isBetaKenmotsu_iff]
  refine ⟨contMDiff_const, fun X Y _ hY x ↦ ?_⟩
  let bE := stdOrthonormalBasis ℝ E
  let f : Fin (Module.finrank ℝ E) → UpperHalfSpace E → ℝ := fun i y ↦
    height y ^ 2 * inner ℝ (Y y) (constantField (WithLp.toLp 2 (bE i, (0 : ℝ))) y)
  let g : UpperHalfSpace E → ℝ := fun y ↦ height y ^ 2 * inner ℝ (Y y) (constantField vertVec y)
  let W : Fin (Module.finrank ℝ E) → Π y : UpperHalfSpace E, TangentSpace J y := fun i y ↦
    f i y • constantField (WithLp.toLp 2 (bE i, (0 : ℝ))) y
  have hf : ∀ i, ContMDiff J 𝓘(ℝ) ∞ (f i) := fun i ↦
    (contMDiff_height.pow 2).mul
      (ContMDiff.inner_bundle (IB := J) (F := P) (E := fun y : UpperHalfSpace E ↦ TangentSpace J y)
        hY (contMDiff_constantField _))
  have hg : ContMDiff J 𝓘(ℝ) ∞ g :=
    (contMDiff_height.pow 2).mul
      (ContMDiff.inner_bundle (IB := J) (F := P) (E := fun y : UpperHalfSpace E ↦ TangentSpace J y)
        hY (contMDiff_constantField _))
  have hW : ∀ i, ContMDiff J (𝓘(ℝ, P)).tangent ∞
      (fun y ↦ (⟨y, W i y⟩ : TangentBundle J _)) := fun i ↦
    (hf i).smul_section (contMDiff_constantField _)
  have hYeq : Y = (fun y ↦ ∑ i, W i y) + g • constantField vertVec :=
    funext fun y ↦ uhs_decomp y (Y y)
  have hsum_cmd : ContMDiff J (𝓘(ℝ, P)).tangent ∞
      (fun y ↦ (⟨y, ∑ i, W i y⟩ : TangentBundle J _)) :=
    contMDiff_finset_sum_section Finset.univ W fun i _ ↦ hW i
  let a : P := tangentSpaceCastModel J x (X x)
  have hXa : X x = constantField a x := by simp [a]
  have hXeq : ∀ Z : Π y : UpperHalfSpace E, TangentSpace J y,
      (hyperbolicKenmotsuStructureOf J₀ hJ).covDerivPhi X Z x =
        (hyperbolicKenmotsuStructureOf J₀ hJ).covDerivPhi (constantField a) Z x :=
    fun Z ↦ by simp only [AlmostContactMetricStructure.covDerivPhi_def, hXa]
  have hterm_cd : ∀ i : Fin (Module.finrank ℝ E),
      (hyperbolicKenmotsuStructureOf J₀ hJ).covDerivPhi (constantField a) (W i) x =
        f i x • (inner ℝ ((hyperbolicKenmotsuStructureOf J₀ hJ).φ x (constantField a x))
            (constantField (WithLp.toLp 2 (bE i, (0 : ℝ))) x) •
            (hyperbolicKenmotsuStructureOf J₀ hJ).ξ x -
          (hyperbolicKenmotsuStructureOf J₀ hJ).η x
            (constantField (WithLp.toLp 2 (bE i, (0 : ℝ))) x) •
            (hyperbolicKenmotsuStructureOf J₀ hJ).φ x (constantField a x)) := fun i ↦ by
    change (hyperbolicKenmotsuStructureOf J₀ hJ).covDerivPhi (constantField a)
      (f i • constantField (WithLp.toLp 2 (bE i, (0 : ℝ)))) x = _
    rw [(hyperbolicKenmotsuStructureOf J₀ hJ).covDerivPhi_smul_right (constantField a)
      (hf i) (contMDiff_constantField _) x, uhs_covDerivPhi_const]
  have hsmul : ∀ (hfn : UpperHalfSpace E → ℝ) (V : Π q : UpperHalfSpace E, TangentSpace J q),
      (hfn • V) x = hfn x • V x := fun _ _ ↦ rfl
  rw [hXeq Y, hYeq,
    (hyperbolicKenmotsuStructureOf J₀ hJ).covDerivPhi_add_right (constantField a) hsum_cmd
      (hg.smul_section (contMDiff_constantField _)) x,
    covDerivPhi_sum_right (hyperbolicKenmotsuStructureOf J₀ hJ) (constantField a) Finset.univ W
      (fun i _ ↦ hW i) x,
    (hyperbolicKenmotsuStructureOf J₀ hJ).covDerivPhi_smul_right (constantField a) hg
      (contMDiff_constantField _) x,
    uhs_covDerivPhi_const, Finset.sum_congr rfl fun i _ ↦ hterm_cd i, hXa]
  dsimp only [W]
  rw [one_smul]
  simp only [Pi.add_apply, hsmul, smul_eq_mul, inner_add_right, inner_sum,
    real_inner_smul_right, map_add, map_sum, map_smul, add_smul, Finset.sum_smul,
    Finset.sum_sub_distrib, smul_sub, smul_smul]
  module

/-- **Positive Kenmotsu witness**: `(UpperHalfSpace E, hyperbolicKenmotsuStructureOf J₀ hJ)` is a
smooth Kenmotsu manifold (`IsAlmostKenmotsu ∧ IsNormal`). -/
theorem isKenmotsu_hyperbolicKenmotsuStructureOf (J₀ : E →ₗᵢ[ℝ] E)
    (hJ : ∀ v : E, J₀ (J₀ v) = -v) :
    (hyperbolicKenmotsuStructureOf J₀ hJ).IsKenmotsu :=
  (hyperbolicKenmotsuStructureOf J₀ hJ).isKenmotsu_iff_isBetaKenmotsu_one.mpr
    (isBetaKenmotsu_one_hyperbolicKenmotsuStructureOf J₀ hJ)

/-- `(UpperHalfSpace E, hyperbolicKenmotsuStructureOf J₀ hJ)` is almost Kenmotsu. -/
theorem isAlmostKenmotsu_hyperbolicKenmotsuStructureOf (J₀ : E →ₗᵢ[ℝ] E)
    (hJ : ∀ v : E, J₀ (J₀ v) = -v) :
    (hyperbolicKenmotsuStructureOf J₀ hJ).IsAlmostKenmotsu :=
  (isKenmotsu_hyperbolicKenmotsuStructureOf J₀ hJ).1

/-- **Positive `(κ, μ)`-nullity witness**: `(UpperHalfSpace E, hyperbolicKenmotsuStructureOf J₀ hJ)`
is a `(-1, 0)`-almost Kenmotsu manifold (and a `(-1, 0)'`-almost Kenmotsu manifold). -/
theorem isKappaMuAlmostKenmotsu_hyperbolicKenmotsuStructureOf (J₀ : E →ₗᵢ[ℝ] E)
    (hJ : ∀ v : E, J₀ (J₀ v) = -v) :
    (hyperbolicKenmotsuStructureOf J₀ hJ).IsKappaMuAlmostKenmotsu (-1) 0 := by
  refine ⟨isAlmostKenmotsu_hyperbolicKenmotsuStructureOf J₀ hJ, fun x u v ↦ ?_⟩
  rw [TauCeti.UpperHalfSpace.curvatureTensor_eq,
    (hyperbolicKenmotsuStructureOf J₀ hJ).inner_ξ_right,
    (hyperbolicKenmotsuStructureOf J₀ hJ).inner_ξ_right, zero_smul, add_zero]

/-- Evaluation of the Reeb vector field `ξ` on `hyperbolicKenmotsuStructureOf J₀ hJ`. -/
@[simp]
theorem hyperbolicKenmotsuStructureOf_ξ (J₀ : E →ₗᵢ[ℝ] E) (hJ : ∀ v : E, J₀ (J₀ v) = -v)
    (x : UpperHalfSpace E) :
    (hyperbolicKenmotsuStructureOf J₀ hJ).ξ x =
      -height x • constantField (WithLp.toLp 2 ((0 : E), (1 : ℝ))) x := by
  rfl

/-- Evaluation of the contact form `η` on `hyperbolicKenmotsuStructureOf J₀ hJ`. -/
@[simp]
theorem hyperbolicKenmotsuStructureOf_η_apply (J₀ : E →ₗᵢ[ℝ] E)
    (hJ : ∀ v : E, J₀ (J₀ v) = -v) (x : UpperHalfSpace E) (u : TangentSpace J x) :
    (hyperbolicKenmotsuStructureOf J₀ hJ).η x u =
      -(height x)⁻¹ * (tangentSpaceCastModel J x u).snd := by
  change -(tangentSpaceCastModel J x u).snd / height x = _
  rw [div_eq_mul_inv]
  ring

/-- Evaluation of the `(1, 1)`-tensor `φ` on `hyperbolicKenmotsuStructureOf J₀ hJ`. -/
@[simp]
theorem hyperbolicKenmotsuStructureOf_φ_apply (J₀ : E →ₗᵢ[ℝ] E)
    (hJ : ∀ v : E, J₀ (J₀ v) = -v) (x : UpperHalfSpace E) (u : TangentSpace J x) :
    (hyperbolicKenmotsuStructureOf J₀ hJ).φ x u =
      (tangentSpaceCastModel J x).symm
        (WithLp.toLp 2 (J₀ (tangentSpaceCastModel J x u).fst, (0 : ℝ))) := by
  rfl

end GeneralOrthogonalComplex

section StandardHyperbolicModel

/-- The canonical smooth Kenmotsu structure on the `(2n + 3)`-dimensional hyperbolic upper
half-space `UpperHalfSpace (EuclideanSpace ℝ (Fin (2 * n + 2)))` for every `n : ℕ`. -/
@[expose] def hyperbolicKenmotsuStructure (n : ℕ) :
    AlmostContactMetricStructure
      𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin (2 * n + 2)) × ℝ))
      (UpperHalfSpace (EuclideanSpace ℝ (Fin (2 * n + 2)))) :=
  hyperbolicKenmotsuStructureOf (standardComplexStructure n) (standardComplexStructure_sq n)

/-- Unfolding lemma for `hyperbolicKenmotsuStructure`. -/
theorem hyperbolicKenmotsuStructure_def (n : ℕ) :
    hyperbolicKenmotsuStructure n =
      hyperbolicKenmotsuStructureOf (standardComplexStructure n) (standardComplexStructure_sq n) :=
  rfl

/-- `hyperbolicKenmotsuStructure n` is a smooth Kenmotsu manifold in dimension `2n + 3 ≥ 3`. -/
theorem isKenmotsu_hyperbolicKenmotsuStructure (n : ℕ) :
    (hyperbolicKenmotsuStructure n).IsKenmotsu :=
  isKenmotsu_hyperbolicKenmotsuStructureOf
    (standardComplexStructure n) (standardComplexStructure_sq n)

/-- `hyperbolicKenmotsuStructure n` is a smooth almost Kenmotsu manifold in dimension
`2n + 3 ≥ 3`. -/
theorem isAlmostKenmotsu_hyperbolicKenmotsuStructure (n : ℕ) :
    (hyperbolicKenmotsuStructure n).IsAlmostKenmotsu :=
  (isKenmotsu_hyperbolicKenmotsuStructure n).1

/-- `hyperbolicKenmotsuStructure n` is a `(-1, 0)`-almost Kenmotsu manifold in dimension
`2n + 3 ≥ 3`. -/
theorem isKappaMuAlmostKenmotsu_hyperbolicKenmotsuStructure (n : ℕ) :
    (hyperbolicKenmotsuStructure n).IsKappaMuAlmostKenmotsu (-1) 0 :=
  isKappaMuAlmostKenmotsu_hyperbolicKenmotsuStructureOf
    (standardComplexStructure n) (standardComplexStructure_sq n)

end StandardHyperbolicModel

end HyperbolicWitness

end TauCeti.Manifold
