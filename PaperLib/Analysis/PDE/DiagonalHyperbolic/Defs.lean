module

public import PaperLib.Analysis.ODE.NonautonomousFlow

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Classical Solutions, Characteristic Flows, and Duhamel Transport for 1D Diagonal Hyperbolic PDEs

Foundational slab calculus, classical solution predicates, scalar ODE flow variational formulas,
and characteristic Duhamel transport for `n × n` diagonal quasilinear hyperbolic systems
`∂_t u_i(t, x) + λ_i(t, x, u(t, x)) ∂_x u_i(t, x) = g_i(t, x, u(t, x))` (`i : Fin n`).

## Main declarations

- `DiagonalHyperbolic.spaceTimeSlab`, `DiagonalHyperbolic.halfOpenHorizon`,
  `DiagonalHyperbolic.IsBoundedC1Slab`, `DiagonalHyperbolic.IsClassicalDiagSolOn`,
  `DiagonalHyperbolic.IsCompactlyEnclosedDiagSolOn`, `DiagonalHyperbolic.IsLocalDiagSolOn`:
  slabs, horizons, and classical diagonal solution predicates.
- `DiagonalHyperbolic.hasFDerivWithinAt_spaceTimeSlab_of_partials`,
  `DiagonalHyperbolic.contDiffOn_spaceTimeSlab_of_partials`, `DiagonalHyperbolic.glueSlabField`,
  `DiagonalHyperbolic.IsCompactlyEnclosedDiagSolOn.glue`: slab `C^1` regularity and gluing.
- `DiagonalHyperbolic.hasDerivAt_nonautFlow_space_scalar`,
  `DiagonalHyperbolic.deriv_nonautFlow_space_scalar`,
  `DiagonalHyperbolic.deriv_nonautFlow_space_scalar_pos`,
  `DiagonalHyperbolic.hasDerivWithinAt_nonautFlow_initTime_scalar`: scalar flow variational laws.
- `DiagonalHyperbolic.diagCharFlow`, `DiagonalHyperbolic.diagCharFlow_congr_slab`,
  `DiagonalHyperbolic.IsClassicalDiagSolOn.eq_add_charIntegral`,
  `DiagonalHyperbolic.IsClassicalDiagSolOn.eq_u₀_add_charIntegral`: characteristic Duhamel laws.
- `DiagonalHyperbolic.dampedTransportWitness`, `DiagonalHyperbolic.stationarySinField`,
  `DiagonalHyperbolic.isCompactlyEnclosedDiagSolOn_dampedTransportWitness`,
  `DiagonalHyperbolic.not_isClassicalDiagSolOn_stationarySinField`: witness and separation.

## References

* Yuusuke Sugiyama, *Global existence and Blow-up for the 1D damped compressible Euler equations
  with time and space dependent perturbation*, arXiv:2212.11072 (2022) (source licensed under
  CC0 1.0).
-/

public section
noncomputable section
namespace DiagonalHyperbolic

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff ENNReal Interval NNReal

/-! ### 1. Space-Time Slabs, Horizons, and Classical Solution Predicates -/

/-- Closed space-time slab `[t₀, t₁] × ℝ ⊆ ℝ × ℝ`. -/
def spaceTimeSlab (t₀ t₁ : ℝ) : Set (ℝ × ℝ) := Icc t₀ t₁ ×ˢ univ

/-- Defining equation for `spaceTimeSlab`. -/
theorem spaceTimeSlab_def (t₀ t₁ : ℝ) : spaceTimeSlab t₀ t₁ = Icc t₀ t₁ ×ˢ univ := by rfl

@[simp, grind =] theorem mem_spaceTimeSlab {t₀ t₁ : ℝ} {p : ℝ × ℝ} :
    p ∈ spaceTimeSlab t₀ t₁ ↔ t₀ ≤ p.1 ∧ p.1 ≤ t₁ := by simp [spaceTimeSlab]

/-- Half-open forward time horizon `[t₀, t₀ + T)` for `T : ℝ≥0∞` (`[t₀, ∞)` when `T = ⊤`). -/
def halfOpenHorizon (t₀ : ℝ) (T : ℝ≥0∞) : Set ℝ := {t : ℝ | t₀ ≤ t ∧ ENNReal.ofReal (t - t₀) < T}

/-- Defining equation for `halfOpenHorizon`. -/
theorem halfOpenHorizon_def (t₀ : ℝ) (T : ℝ≥0∞) :
    halfOpenHorizon t₀ T = {t : ℝ | t₀ ≤ t ∧ ENNReal.ofReal (t - t₀) < T} := by rfl

@[simp, grind =] theorem mem_halfOpenHorizon {t₀ : ℝ} {T : ℝ≥0∞} {t : ℝ} :
    t ∈ halfOpenHorizon t₀ T ↔ t₀ ≤ t ∧ ENNReal.ofReal (t - t₀) < T := by rfl

@[simp, grind =] theorem halfOpenHorizon_zero (t₀ : ℝ) : halfOpenHorizon t₀ 0 = ∅ := by ext t; simp

@[simp, grind =] theorem halfOpenHorizon_ofReal (t₀ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    halfOpenHorizon t₀ (ENNReal.ofReal R) = Ico t₀ (t₀ + R) := by
  ext t; simp only [mem_halfOpenHorizon, mem_Ico]
  refine ⟨fun ⟨ht, hlt⟩ ↦ ⟨ht, ?_⟩, fun ⟨ht, hlt⟩ ↦
    ⟨ht, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sub_nonneg.mpr ht)).mpr (by linarith)⟩⟩
  have hRpos : 0 < R := by
    by_contra hle; obtain rfl : R = 0 := le_antisymm (not_lt.mp hle) hR; simp at hlt
  linarith [(ENNReal.ofReal_lt_ofReal_iff hRpos).mp hlt]

@[simp, grind =] theorem halfOpenHorizon_top (t₀ : ℝ) : halfOpenHorizon t₀ ⊤ = Ici t₀ := by
  ext t; simp [ENNReal.ofReal_lt_top]

/-- The base time `t₀` belongs to `halfOpenHorizon t₀ T` if and only if `0 < T`. -/
@[grind =] theorem mem_halfOpenHorizon_self {t₀ : ℝ} {T : ℝ≥0∞} :
    t₀ ∈ halfOpenHorizon t₀ T ↔ 0 < T := by simp [pos_iff_ne_zero]

section SlabSliceHelpers
private lemma uniqueDiffOn_spaceTimeSlab {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    UniqueDiffOn ℝ (spaceTimeSlab t₀ t₁) := (uniqueDiffOn_Icc ht).prod uniqueDiffOn_univ

private lemma derivWithin_Icc_self (f : ℝ → ℝ) (t : ℝ) : derivWithin f (Icc t t) t = 0 := by
  rw [Icc_self]; exact derivWithin_zero_of_not_accPt fun h ↦
    (accPt_iff_frequently.mp h) (Eventually.of_forall fun _ ⟨hne, hy⟩ ↦ hne hy)

private lemma contDiffOn_coord {n : ℕ} {u : ℝ → ℝ → (Fin n → ℝ)} {t₀ t₁ : ℝ}
    (hu : ContDiffOn ℝ 1 (uncurry u) (spaceTimeSlab t₀ t₁)) (i : Fin n) :
    ContDiffOn ℝ 1 (uncurry fun t x ↦ u t x i) (spaceTimeSlab t₀ t₁) :=
  ((ContinuousLinearMap.proj (R := ℝ) i).contDiff.comp_contDiffOn hu).congr fun _ _ ↦ rfl

private lemma hasDerivWithinAt_fderivWithin_time {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ → ℝ → E} {t₀ t₁ : ℝ}
    (hF : ContDiffOn ℝ 1 (uncurry F) (spaceTimeSlab t₀ t₁)) {p : ℝ × ℝ}
    (hp : p ∈ spaceTimeSlab t₀ t₁) : HasDerivWithinAt (fun τ ↦ F τ p.2)
      (fderivWithin ℝ (uncurry F) (spaceTimeSlab t₀ t₁) p (1, 0)) (Icc t₀ t₁) p.1 := by
  have hdf := (hF.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
  have hmap : MapsTo (fun τ : ℝ ↦ (τ, p.2)) (Icc t₀ t₁) (spaceTimeSlab t₀ t₁) :=
    fun τ hτ ↦ ⟨hτ, mem_univ p.2⟩
  exact hdf.comp_hasDerivWithinAt p.1
    ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)).hasDerivWithinAt hmap

private lemma continuousOn_derivWithin_time_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ → ℝ → E} {t₀ t₁ : ℝ} (ht₀₁ : t₀ < t₁)
    (hF : ContDiffOn ℝ 1 (uncurry F) (spaceTimeSlab t₀ t₁)) : ContinuousOn
      (fun p : ℝ × ℝ ↦ derivWithin (fun τ ↦ F τ p.2) (Icc t₀ t₁) p.1) (spaceTimeSlab t₀ t₁) :=
  ((hF.continuousOn_fderivWithin (uniqueDiffOn_spaceTimeSlab ht₀₁) le_rfl).clm_apply
    (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr fun p hp ↦
    (hasDerivWithinAt_fderivWithin_time hF hp).derivWithin (uniqueDiffOn_Icc ht₀₁ p.1 hp.1)

private lemma continuousOn_deriv_space_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ → ℝ → E} {t₀ t₁ : ℝ} (ht₀₁ : t₀ < t₁)
    (hF : ContDiffOn ℝ 1 (uncurry F) (spaceTimeSlab t₀ t₁)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ F p.1 y) p.2) (spaceTimeSlab t₀ t₁) := by
  refine ((hF.continuousOn_fderivWithin (uniqueDiffOn_spaceTimeSlab ht₀₁) le_rfl).clm_apply
    (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr fun p hp ↦ ?_
  have hdf := (hF.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
  have hmap : MapsTo (fun y ↦ (p.1, y)) univ (spaceTimeSlab t₀ t₁) := fun y _ ↦ ⟨hp.1, mem_univ y⟩
  have hslice := hdf.comp_hasDerivWithinAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)).hasDerivWithinAt hmap
  change HasDerivWithinAt (fun y ↦ F p.1 y) _ univ p.2 at hslice
  exact (hasDerivWithinAt_univ.mp hslice).deriv
end SlabSliceHelpers

section Predicates
variable {n : ℕ} {U : Set (Fin n → ℝ)} {lam g : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
  {u₀ : ℝ → (Fin n → ℝ)} {t₀ t₁ s₀ s₁ t : ℝ} {T : ℝ≥0∞} {u : ℝ → ℝ → (Fin n → ℝ)}
/-- Bounded `C^1` slab field on `[t₀, t₁]`. -/
def IsBoundedC1Slab (u : ℝ → ℝ → (Fin n → ℝ)) (t₀ t₁ : ℝ) : Prop :=
  t₀ ≤ t₁ ∧ ContDiffOn ℝ 1 (uncurry u) (spaceTimeSlab t₀ t₁) ∧ ∃ M ≥ 0, ∀ t ∈ Icc t₀ t₁,
    ∀ x : ℝ, ∀ i : Fin n, |u t x i| ≤ M ∧ |derivWithin (fun τ ↦ u τ x i) (Icc t₀ t₁) t| ≤ M ∧
      |deriv (fun y ↦ u t y i) x| ≤ M

/-- Defining equation for `IsBoundedC1Slab`. -/
theorem isBoundedC1Slab_def (u : ℝ → ℝ → (Fin n → ℝ)) (t₀ t₁ : ℝ) :
    IsBoundedC1Slab u t₀ t₁ = (t₀ ≤ t₁ ∧ ContDiffOn ℝ 1 (uncurry u) (spaceTimeSlab t₀ t₁) ∧
      ∃ M ≥ 0, ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, ∀ i : Fin n, |u t x i| ≤ M ∧
        |derivWithin (fun τ ↦ u τ x i) (Icc t₀ t₁) t| ≤ M ∧ |deriv (fun y ↦ u t y i) x| ≤ M) := by
  rfl

@[simp, grind =] theorem isBoundedC1Slab_iff : IsBoundedC1Slab u t₀ t₁ ↔
    t₀ ≤ t₁ ∧ ContDiffOn ℝ 1 (uncurry u) (spaceTimeSlab t₀ t₁) ∧
      ∃ M ≥ 0, ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, ∀ i : Fin n, |u t x i| ≤ M ∧
        |derivWithin (fun τ ↦ u τ x i) (Icc t₀ t₁) t| ≤ M ∧ |deriv (fun y ↦ u t y i) x| ≤ M :=
  by rfl

/-- Time-ordering projection from `IsBoundedC1Slab`. -/
theorem IsBoundedC1Slab.le (hu : IsBoundedC1Slab u t₀ t₁) : t₀ ≤ t₁ := hu.1

/-- Slab `C^1` regularity projection from `IsBoundedC1Slab`. -/
theorem IsBoundedC1Slab.contDiffOn (hu : IsBoundedC1Slab u t₀ t₁) :
    ContDiffOn ℝ 1 (uncurry u) (spaceTimeSlab t₀ t₁) := hu.2.1

/-- Uniform `C^1` bound extraction from `IsBoundedC1Slab`. -/
theorem IsBoundedC1Slab.exists_bound (hu : IsBoundedC1Slab u t₀ t₁) :
    ∃ M ≥ 0, ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, ∀ i : Fin n, |u t x i| ≤ M ∧
      |derivWithin (fun τ ↦ u τ x i) (Icc t₀ t₁) t| ≤ M ∧ |deriv (fun y ↦ u t y i) x| ≤ M := hu.2.2

/-- Restriction of `IsBoundedC1Slab` to a sub-slab `[s₀, s₁] ⊆ [t₀, t₁]`. -/
theorem IsBoundedC1Slab.mono (hu : IsBoundedC1Slab u t₀ t₁) (hs : s₀ ≤ s₁)
    (hsub : Icc s₀ s₁ ⊆ Icc t₀ t₁) : IsBoundedC1Slab u s₀ s₁ := by
  obtain ⟨M, hM0, hM⟩ := hu.exists_bound
  refine ⟨hs, hu.contDiffOn.mono (prod_mono_left hsub), M, hM0, fun t ht x i ↦ ?_⟩
  obtain ⟨hval, hdt, hdx⟩ := hM t (hsub ht) x i; refine ⟨hval, ?_, hdx⟩
  rcases eq_or_lt_of_le hs with rfl | hs_lt
  · obtain rfl : t = s₀ := le_antisymm ht.2 ht.1; rwa [derivWithin_Icc_self, abs_zero]
  · have ht₀₁ : t₀ < t₁ := lt_of_le_of_lt (hsub (left_mem_Icc.mpr hs_lt.le)).1
      (lt_of_lt_of_le hs_lt (hsub (right_mem_Icc.mpr hs_lt.le)).2)
    have h1 := hasDerivWithinAt_fderivWithin_time (contDiffOn_coord hu.contDiffOn i)
      (p := (t, x)) ⟨hsub ht, mem_univ x⟩
    rwa [(h1.mono hsub).derivWithin (uniqueDiffOn_Icc hs_lt t ht),
      ← h1.derivWithin (uniqueDiffOn_Icc ht₀₁ t (hsub ht))]

/-- Classical solution of `∂_t^+ u_i + λ_i(t, x, u) ∂_x u_i = g_i(t, x, u)` in `U` on `[t₀, t₁]`. -/
def IsClassicalDiagSolOn (U : Set (Fin n → ℝ)) (lam g : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (u₀ : ℝ → (Fin n → ℝ)) (t₀ t₁ : ℝ) (u : ℝ → ℝ → (Fin n → ℝ)) : Prop :=
  t₀ ≤ t₁ ∧ ContDiffOn ℝ 1 (uncurry u) (spaceTimeSlab t₀ t₁) ∧
    (∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, u t x ∈ U) ∧ (∀ x : ℝ, u t₀ x = u₀ x) ∧
    ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, ∀ i : Fin n, ∃ qt qx : ℝ,
      HasDerivWithinAt (fun τ ↦ u τ x i) qt (Icc t₀ t₁) t ∧
      HasDerivAt (fun y ↦ u t y i) qx x ∧ qt + lam t x (u t x) i * qx = g t x (u t x) i

/-- Defining equation for `IsClassicalDiagSolOn`. -/
theorem isClassicalDiagSolOn_def (U : Set (Fin n → ℝ))
    (lam g : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (u₀ : ℝ → (Fin n → ℝ)) (t₀ t₁ : ℝ)
    (u : ℝ → ℝ → (Fin n → ℝ)) : IsClassicalDiagSolOn U lam g u₀ t₀ t₁ u =
      (t₀ ≤ t₁ ∧ ContDiffOn ℝ 1 (uncurry u) (spaceTimeSlab t₀ t₁) ∧
        (∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, u t x ∈ U) ∧ (∀ x : ℝ, u t₀ x = u₀ x) ∧
        ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, ∀ i : Fin n, ∃ qt qx : ℝ,
          HasDerivWithinAt (fun τ ↦ u τ x i) qt (Icc t₀ t₁) t ∧
          HasDerivAt (fun y ↦ u t y i) qx x ∧ qt + lam t x (u t x) i * qx = g t x (u t x) i) := by
  rfl

@[simp, grind =] theorem isClassicalDiagSolOn_iff : IsClassicalDiagSolOn U lam g u₀ t₀ t₁ u ↔
    t₀ ≤ t₁ ∧ ContDiffOn ℝ 1 (uncurry u) (spaceTimeSlab t₀ t₁) ∧
      (∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, u t x ∈ U) ∧ (∀ x : ℝ, u t₀ x = u₀ x) ∧
      ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, ∀ i : Fin n, ∃ qt qx : ℝ,
        HasDerivWithinAt (fun τ ↦ u τ x i) qt (Icc t₀ t₁) t ∧
        HasDerivAt (fun y ↦ u t y i) qx x ∧ qt + lam t x (u t x) i * qx = g t x (u t x) i := by
  rfl

/-- Time-ordering projection from `IsClassicalDiagSolOn`. -/
theorem IsClassicalDiagSolOn.le (hu : IsClassicalDiagSolOn U lam g u₀ t₀ t₁ u) : t₀ ≤ t₁ := hu.1

/-- Slab `C^1` regularity projection from `IsClassicalDiagSolOn`. -/
theorem IsClassicalDiagSolOn.contDiffOn (hu : IsClassicalDiagSolOn U lam g u₀ t₀ t₁ u) :
    ContDiffOn ℝ 1 (uncurry u) (spaceTimeSlab t₀ t₁) := hu.2.1

/-- State-domain enclosure projection from `IsClassicalDiagSolOn`. -/
theorem IsClassicalDiagSolOn.mem_domain (hu : IsClassicalDiagSolOn U lam g u₀ t₀ t₁ u)
    (ht : t ∈ Icc t₀ t₁) (x : ℝ) : u t x ∈ U := hu.2.2.1 t ht x

/-- Initial-condition projection from `IsClassicalDiagSolOn`. -/
theorem IsClassicalDiagSolOn.init (hu : IsClassicalDiagSolOn U lam g u₀ t₀ t₁ u) (x : ℝ) :
    u t₀ x = u₀ x := hu.2.2.2.1 x

/-- Spatial-slice differentiability of a classical diagonal solution. -/
theorem IsClassicalDiagSolOn.hasDerivAt_space (hu : IsClassicalDiagSolOn U lam g u₀ t₀ t₁ u)
    (ht : t ∈ Icc t₀ t₁) (x : ℝ) (i : Fin n) :
    HasDerivAt (fun y ↦ u t y i) (deriv (fun y ↦ u t y i) x) x := by
  obtain ⟨_, qx, _, hqx, _⟩ := hu.2.2.2.2 t ht x i; rwa [hqx.deriv]

/-- Relative time-slice differentiability on `[t₀, t₁]` when `t₀ < t₁`. -/
theorem IsClassicalDiagSolOn.hasDerivWithinAt_time (hu : IsClassicalDiagSolOn U lam g u₀ t₀ t₁ u)
    (ht₀₁ : t₀ < t₁) (ht : t ∈ Icc t₀ t₁) (x : ℝ) (i : Fin n) :
    HasDerivWithinAt (fun τ ↦ u τ x i) (derivWithin (fun τ ↦ u τ x i) (Icc t₀ t₁) t)
      (Icc t₀ t₁) t := by
  obtain ⟨qt, _, hqt, _, _⟩ := hu.2.2.2.2 t ht x i
  rwa [hqt.derivWithin (uniqueDiffOn_Icc ht₀₁ t ht)]

/-- Pointwise diagonal PDE identity in terms of `derivWithin` and `deriv` when `t₀ < t₁`. -/
theorem IsClassicalDiagSolOn.pde_of_lt (hu : IsClassicalDiagSolOn U lam g u₀ t₀ t₁ u)
    (ht₀₁ : t₀ < t₁) (ht : t ∈ Icc t₀ t₁) (x : ℝ) (i : Fin n) :
    derivWithin (fun τ ↦ u τ x i) (Icc t₀ t₁) t +
      lam t x (u t x) i * deriv (fun y ↦ u t y i) x = g t x (u t x) i := by
  obtain ⟨qt, qx, hqt, hqx, hpde⟩ := hu.2.2.2.2 t ht x i
  rwa [hqt.derivWithin (uniqueDiffOn_Icc ht₀₁ t ht), hqx.deriv]

/-- Pointwise diagonal PDE identity at interior times `t ∈ (t₀, t₁)` in terms of `deriv`. -/
theorem IsClassicalDiagSolOn.pde_interior (hu : IsClassicalDiagSolOn U lam g u₀ t₀ t₁ u)
    (ht : t ∈ Ioo t₀ t₁) (x : ℝ) (i : Fin n) :
    deriv (fun τ ↦ u τ x i) t + lam t x (u t x) i * deriv (fun y ↦ u t y i) x =
      g t x (u t x) i := by
  obtain ⟨qt, qx, hqt, hqx, hpde⟩ := hu.2.2.2.2 t (Ioo_subset_Icc_self ht) x i
  rwa [(hqt.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv, hqx.deriv]

/-- Restriction of `IsClassicalDiagSolOn` to `[s₀, s₁] ⊆ [t₀, t₁]` with initial data `u s₀`. -/
theorem IsClassicalDiagSolOn.mono (hu : IsClassicalDiagSolOn U lam g u₀ t₀ t₁ u) (hs : s₀ ≤ s₁)
    (hsub : Icc s₀ s₁ ⊆ Icc t₀ t₁) : IsClassicalDiagSolOn U lam g (u s₀) s₀ s₁ u := by
  refine ⟨hs, hu.contDiffOn.mono (prod_mono_left hsub),
    fun t ht x ↦ hu.mem_domain (hsub ht) x, fun _ ↦ rfl, fun t ht x i ↦ ?_⟩
  obtain ⟨qt, qx, hqt, hqx, hpde⟩ := hu.2.2.2.2 t (hsub ht) x i
  exact ⟨qt, qx, hqt.mono hsub, hqx, hpde⟩

/-- Classical compactly enclosed `C^1_b` slab solution on `[t₀, t₁]`. -/
def IsCompactlyEnclosedDiagSolOn (U : Set (Fin n → ℝ))
    (lam g : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (u₀ : ℝ → (Fin n → ℝ)) (t₀ t₁ : ℝ)
    (u : ℝ → ℝ → (Fin n → ℝ)) : Prop :=
  IsClassicalDiagSolOn U lam g u₀ t₀ t₁ u ∧ IsBoundedC1Slab u t₀ t₁ ∧
    ∃ K : Set (Fin n → ℝ), IsCompact K ∧ K ⊆ U ∧ ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, u t x ∈ K

/-- Defining equation for `IsCompactlyEnclosedDiagSolOn`. -/
theorem isCompactlyEnclosedDiagSolOn_def (U : Set (Fin n → ℝ))
    (lam g : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (u₀ : ℝ → (Fin n → ℝ)) (t₀ t₁ : ℝ)
    (u : ℝ → ℝ → (Fin n → ℝ)) : IsCompactlyEnclosedDiagSolOn U lam g u₀ t₀ t₁ u =
      (IsClassicalDiagSolOn U lam g u₀ t₀ t₁ u ∧ IsBoundedC1Slab u t₀ t₁ ∧
        ∃ K : Set (Fin n → ℝ), IsCompact K ∧ K ⊆ U ∧ ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, u t x ∈ K) := by rfl

@[simp, grind =] theorem isCompactlyEnclosedDiagSolOn_iff :
    IsCompactlyEnclosedDiagSolOn U lam g u₀ t₀ t₁ u ↔
      IsClassicalDiagSolOn U lam g u₀ t₀ t₁ u ∧ IsBoundedC1Slab u t₀ t₁ ∧
        ∃ K : Set (Fin n → ℝ), IsCompact K ∧ K ⊆ U ∧ ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, u t x ∈ K := by rfl

/-- Projection to `IsClassicalDiagSolOn` from `IsCompactlyEnclosedDiagSolOn`. -/
theorem IsCompactlyEnclosedDiagSolOn.isClassicalDiagSolOn
    (hu : IsCompactlyEnclosedDiagSolOn U lam g u₀ t₀ t₁ u) :
    IsClassicalDiagSolOn U lam g u₀ t₀ t₁ u := hu.1

/-- Projection to `IsBoundedC1Slab` from `IsCompactlyEnclosedDiagSolOn`. -/
theorem IsCompactlyEnclosedDiagSolOn.isBoundedC1Slab
    (hu : IsCompactlyEnclosedDiagSolOn U lam g u₀ t₀ t₁ u) : IsBoundedC1Slab u t₀ t₁ := hu.2.1

/-- Compact state-enclosure extraction from `IsCompactlyEnclosedDiagSolOn`. -/
theorem IsCompactlyEnclosedDiagSolOn.exists_compact
    (hu : IsCompactlyEnclosedDiagSolOn U lam g u₀ t₀ t₁ u) :
    ∃ K : Set (Fin n → ℝ), IsCompact K ∧ K ⊆ U ∧ ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, u t x ∈ K := hu.2.2

/-- Restriction of `IsCompactlyEnclosedDiagSolOn` to `[s₀, s₁] ⊆ [t₀, t₁]`. -/
theorem IsCompactlyEnclosedDiagSolOn.mono (hu : IsCompactlyEnclosedDiagSolOn U lam g u₀ t₀ t₁ u)
    (hs : s₀ ≤ s₁) (hsub : Icc s₀ s₁ ⊆ Icc t₀ t₁) :
    IsCompactlyEnclosedDiagSolOn U lam g (u s₀) s₀ s₁ u := by
  obtain ⟨K, hK, hKU, hmem⟩ := hu.exists_compact
  exact ⟨hu.1.mono hs hsub, hu.2.1.mono hs hsub, K, hK, hKU, fun t ht x ↦ hmem t (hsub ht) x⟩

/-- Local-in-time classical `C^1_b` solution on `halfOpenHorizon t₀ T`. -/
def IsLocalDiagSolOn (U : Set (Fin n → ℝ)) (lam g : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (u₀ : ℝ → (Fin n → ℝ)) (t₀ : ℝ) (T : ℝ≥0∞) (u : ℝ → ℝ → (Fin n → ℝ)) : Prop :=
  ∀ t₁ ∈ halfOpenHorizon t₀ T, IsCompactlyEnclosedDiagSolOn U lam g u₀ t₀ t₁ u

/-- Defining equation for `IsLocalDiagSolOn`. -/
theorem isLocalDiagSolOn_def (U : Set (Fin n → ℝ))
    (lam g : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (u₀ : ℝ → (Fin n → ℝ)) (t₀ : ℝ) (T : ℝ≥0∞)
    (u : ℝ → ℝ → (Fin n → ℝ)) : IsLocalDiagSolOn U lam g u₀ t₀ T u =
      ∀ t₁ ∈ halfOpenHorizon t₀ T, IsCompactlyEnclosedDiagSolOn U lam g u₀ t₀ t₁ u := by rfl

@[simp, grind =] theorem isLocalDiagSolOn_iff : IsLocalDiagSolOn U lam g u₀ t₀ T u ↔
    ∀ t₁ ∈ halfOpenHorizon t₀ T, IsCompactlyEnclosedDiagSolOn U lam g u₀ t₀ t₁ u := by rfl
end Predicates

/-! ### 2. Slab `C^1` Regularity from Partial Derivatives and Time-Slab Gluing -/

section SlabCalculusAndGluing
section NormedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Relative Fréchet differentiability of `Function.uncurry F` within `spaceTimeSlab t₀ t₁` from
continuous relative time derivative `q` and pointwise spatial derivative `p`. -/
theorem hasFDerivWithinAt_spaceTimeSlab_of_partials {F q p : ℝ → ℝ → E} {t₀ t₁ t : ℝ}
    (hq_cont : ContinuousOn (uncurry q) (spaceTimeSlab t₀ t₁))
    (hq_deriv : ∀ τ ∈ Icc t₀ t₁, ∀ y : ℝ, HasDerivWithinAt (fun s ↦ F s y) (q τ y) (Icc t₀ t₁) τ)
    (hp_deriv : ∀ τ ∈ Icc t₀ t₁, ∀ y : ℝ, HasDerivAt (fun z ↦ F τ z) (p τ y) y)
    (ht : t ∈ Icc t₀ t₁) (x : ℝ) : HasFDerivWithinAt (uncurry F)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (q t x) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (p t x)) (spaceTimeSlab t₀ t₁) (t, x) := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
  obtain ⟨η, hη, hq_near⟩ :=
    continuousWithinAt_iff.mp (hq_cont (t, x) ⟨ht, mem_univ x⟩) (c / 2) (half_pos hc)
  have hp_at := (hasDerivAt_iff_isLittleO.mp (hp_deriv t ht x)).bound (half_pos hc)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (t, x) hη),
    nhdsWithin_le_nhds ((continuous_snd.continuousAt (x := (t, x))).eventually hp_at)]
    with z hz_slab hz_ball hz_space
  have hseg_sub : segment ℝ t z.1 ⊆ Icc t₀ t₁ := (convex_Icc t₀ t₁).segment_subset ht hz_slab.1
  have hseg_deriv : ∀ τ ∈ segment ℝ t z.1,
      HasDerivWithinAt (fun s ↦ F s z.2 - s • q t x) (q τ z.2 - q t x) (segment ℝ t z.1) τ := by
    intro τ hτ; refine ((hq_deriv τ (hseg_sub hτ) z.2).mono hseg_sub).sub ?_
    simpa only [one_smul] using ((hasDerivAt_id' τ).smul_const (q t x)).hasDerivWithinAt
  have hseg_bound : ∀ τ ∈ segment ℝ t z.1, ‖q τ z.2 - q t x‖ ≤ c / 2 := fun τ hτ ↦ by
    have hτ_d : dist τ t ≤ dist z.1 t := by simpa [dist_eq_norm] using norm_sub_le_of_mem_segment hτ
    have hz_lt : max (dist z.1 t) (dist z.2 x) < η := by
      simpa [mem_ball, Prod.dist_eq] using hz_ball
    have hpair : dist (τ, z.2) (t, x) < η := by
      rw [Prod.dist_eq]; exact max_lt (hτ_d.trans_lt ((le_max_left _ _).trans_lt hz_lt))
        ((le_max_right _ _).trans_lt hz_lt)
    have hlt := @hq_near (τ, z.2) ⟨hseg_sub hτ, mem_univ z.2⟩ hpair
    rw [uncurry_apply_pair, uncurry_apply_pair, dist_eq_norm] at hlt; exact hlt.le
  have htime_bound : ‖F z.1 z.2 - F t z.2 - (z.1 - t) • q t x‖ ≤ (c / 2) * ‖z.1 - t‖ := by
    convert (convex_segment t z.1).norm_image_sub_le_of_norm_hasDerivWithin_le hseg_deriv
      hseg_bound (left_mem_segment ℝ t z.1) (right_mem_segment ℝ t z.1) using 2; rw [sub_smul]; abel
  have hdecomp : uncurry F z - uncurry F (t, x) -
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (q t x) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (p t x)) (z - (t, x)) =
      (F z.1 z.2 - F t z.2 - (z.1 - t) • q t x) + (F t z.2 - F t x - (z.2 - x) • p t x) := by
    dsimp only [uncurry]; simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.fst_sub, Prod.snd_sub]; abel
  rw [hdecomp]; refine (norm_add_le _ _).trans ((add_le_add htime_bound hz_space).trans ?_)
  calc (c / 2) * ‖z.1 - t‖ + (c / 2) * ‖z.2 - x‖
    _ ≤ (c / 2) * ‖z - (t, x)‖ + (c / 2) * ‖z - (t, x)‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le (z - (t, x))) (half_pos hc).le)
          (mul_le_mul_of_nonneg_left (norm_snd_le (z - (t, x))) (half_pos hc).le)
    _ = c * ‖z - (t, x)‖ := by ring

/-- On `spaceTimeSlab t₀ t₁` (`t₀ < t₁`), continuous relative time and space partial derivatives
imply `ContDiffOn ℝ 1 (Function.uncurry F) (spaceTimeSlab t₀ t₁)`. -/
theorem contDiffOn_spaceTimeSlab_of_partials {F q p : ℝ → ℝ → E} {t₀ t₁ : ℝ} (ht₀₁ : t₀ < t₁)
    (hq_cont : ContinuousOn (uncurry q) (spaceTimeSlab t₀ t₁))
    (hp_cont : ContinuousOn (uncurry p) (spaceTimeSlab t₀ t₁))
    (hq_deriv : ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, HasDerivWithinAt (fun τ ↦ F τ x) (q t x) (Icc t₀ t₁) t)
    (hp_deriv : ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, HasDerivAt (fun y ↦ F t y) (p t x) x) :
    ContDiffOn ℝ 1 (uncurry F) (spaceTimeSlab t₀ t₁) := by
  rw [show (1 : ℕ∞ω) = 0 + 1 from (zero_add 1).symm,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (uniqueDiffOn_spaceTimeSlab ht₀₁)]
  refine ⟨by simp, fun z ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (q z.1 z.2) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (p z.1 z.2), contDiffOn_zero.mpr ?_, fun z hz ↦
    hasFDerivWithinAt_spaceTimeSlab_of_partials hq_cont hq_deriv hp_deriv hz.1 z.2⟩
  exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × ℝ) E
      (ContinuousLinearMap.fst ℝ ℝ ℝ)).continuous.comp_continuousOn hq_cont).add
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × ℝ) E
      (ContinuousLinearMap.snd ℝ ℝ ℝ)).continuous.comp_continuousOn hp_cont)

omit [NormedSpace ℝ E] in
private lemma continuousOn_if_le_spaceTimeSlab {f₁ f₂ : ℝ → ℝ → E} {t₀ t₁ t₂ : ℝ}
    (hf₁ : ContinuousOn (uncurry f₁) (spaceTimeSlab t₀ t₁))
    (hf₂ : ContinuousOn (uncurry f₂) (spaceTimeSlab t₁ t₂)) (hmatch : ∀ x : ℝ, f₁ t₁ x = f₂ t₁ x) :
    ContinuousOn (uncurry fun t x ↦ if t ≤ t₁ then f₁ t x else f₂ t x) (spaceTimeSlab t₀ t₂) := by
  intro p hp; rcases lt_trichotomy p.1 t₁ with hlt | hp1 | hgt
  · refine ((hf₁ p ⟨⟨hp.1.1, hlt.le⟩, mem_univ p.2⟩).congr
      (fun z hz ↦ ite_eq_left hz.1.2) (ite_eq_left hlt.le)).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((continuous_fst.continuousAt (x := p)).eventually (Iio_mem_nhds hlt))] with z hz h'
    exact ⟨⟨hz.1.1, h'.le⟩, mem_univ z.2⟩
  · rw [continuousWithinAt_iff]; intro ε hε
    obtain ⟨δ₁, hδ₁, hb₁⟩ := continuousWithinAt_iff.mp (hf₁ p ⟨⟨hp.1.1, hp1.le⟩, mem_univ p.2⟩) ε hε
    obtain ⟨δ₂, hδ₂, hb₂⟩ := continuousWithinAt_iff.mp (hf₂ p ⟨⟨hp1.ge, hp.1.2⟩, mem_univ p.2⟩) ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz hd ↦ ?_⟩; dsimp only [uncurry]
    by_cases hz_le : z.1 ≤ t₁
    · rw [ite_eq_left hz_le, ite_eq_left hp1.le]
      exact hb₁ ⟨⟨hz.1.1, hz_le⟩, mem_univ z.2⟩ (hd.trans_le (min_le_left _ _))
    · rw [ite_eq_right hz_le, ite_eq_left hp1.le, hp1, hmatch p.2, ← hp1]
      exact hb₂ ⟨⟨(not_le.mp hz_le).le, hz.1.2⟩, mem_univ z.2⟩ (hd.trans_le (min_le_right _ _))
  · refine ((hf₂ p ⟨⟨hgt.le, hp.1.2⟩, mem_univ p.2⟩).congr (fun z hz ↦ ?_)
      (ite_eq_right (not_le.mpr hgt))).mono_of_mem_nhdsWithin ?_
    · dsimp only [uncurry]; rcases eq_or_lt_of_le hz.1.1 with heq | h'
      · rw [ite_eq_left heq.symm.le, ← heq, hmatch z.2]
      · exact ite_eq_right (not_le.mpr h')
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((continuous_fst.continuousAt (x := p)).eventually (Ioi_mem_nhds hgt))] with z hz h'
      exact ⟨⟨h'.le, hz.1.2⟩, mem_univ z.2⟩
end NormedSpace

/-- Time-glued slab field coinciding with `u₁` for `t ≤ t₁` and `u₂` for `t > t₁`. -/
def glueSlabField {n : ℕ} (t₁ : ℝ) (u₁ u₂ : ℝ → ℝ → (Fin n → ℝ)) (t x : ℝ) : Fin n → ℝ :=
  if t ≤ t₁ then u₁ t x else u₂ t x

/-- Defining equation for `glueSlabField`. -/
theorem glueSlabField_def {n : ℕ} (t₁ : ℝ) (u₁ u₂ : ℝ → ℝ → (Fin n → ℝ)) (t x : ℝ) :
    glueSlabField t₁ u₁ u₂ t x = if t ≤ t₁ then u₁ t x else u₂ t x := by rfl

@[simp, grind =] theorem glueSlabField_of_le {n : ℕ} {t₁ t : ℝ} (u₁ u₂ : ℝ → ℝ → (Fin n → ℝ))
    (x : ℝ) (ht : t ≤ t₁) : glueSlabField t₁ u₁ u₂ t x = u₁ t x := ite_eq_left ht

@[simp, grind =] theorem glueSlabField_of_gt {n : ℕ} {t₁ t : ℝ} (u₁ u₂ : ℝ → ℝ → (Fin n → ℝ))
    (x : ℝ) (ht : t₁ < t) : glueSlabField t₁ u₁ u₂ t x = u₂ t x := ite_eq_right (not_le.mpr ht)

private lemma glueSlabField_of_ge {n : ℕ} {t₁ t : ℝ} {u₁ u₂ : ℝ → ℝ → (Fin n → ℝ)} {x : ℝ}
    (hmatch : u₁ t₁ x = u₂ t₁ x) (ht : t₁ ≤ t) : glueSlabField t₁ u₁ u₂ t x = u₂ t x := by
  rcases eq_or_lt_of_le ht with rfl | hgt; · simp [glueSlabField, hmatch]
  · exact glueSlabField_of_gt u₁ u₂ x hgt

section Gluing
variable {n : ℕ} {U : Set (Fin n → ℝ)} {lam g : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
  {u₀ : ℝ → (Fin n → ℝ)} {t₀ t₁ t₂ : ℝ} {u₁ u₂ : ℝ → ℝ → (Fin n → ℝ)}

private lemma IsCompactlyEnclosedDiagSolOn.congr_slab {a b : ℝ} {v₁ v₂ : ℝ → ℝ → (Fin n → ℝ)}
    (hv : IsCompactlyEnclosedDiagSolOn U lam g u₀ a b v₁)
    (heq : ∀ t ∈ Icc a b, ∀ x : ℝ, v₂ t x = v₁ t x) :
    IsCompactlyEnclosedDiagSolOn U lam g u₀ a b v₂ := by
  obtain ⟨M, hM0, hM⟩ := hv.2.1.exists_bound; obtain ⟨K, hK, hKU, hmem⟩ := hv.exists_compact
  have hc1 := hv.1.contDiffOn.congr fun p hp ↦ heq p.1 hp.1 p.2
  refine ⟨⟨hv.1.le, hc1, fun t ht x ↦ heq t ht x ▸ hv.1.mem_domain ht x,
      fun x ↦ (heq a (left_mem_Icc.mpr hv.1.le) x).trans (hv.1.init x), fun t ht x i ↦ ?_⟩,
    ⟨hv.1.le, hc1, M, hM0, fun t ht x i ↦ ?_⟩, K, hK, hKU, fun t ht x ↦ heq t ht x ▸ hmem t ht x⟩
  · obtain ⟨qt, qx, hqt, hqx, hpde⟩ := hv.1.2.2.2.2 t ht x i
    exact ⟨qt, qx, hqt.congr (fun τ hτ ↦ congrFun (heq τ hτ x) i) (congrFun (heq t ht x) i),
      (show (fun y ↦ v₂ t y i) = fun y ↦ v₁ t y i from funext fun y ↦ congrFun (heq t ht y) i) ▸
        hqx, by rwa [heq t ht x]⟩
  · obtain ⟨hval, hdt, hdx⟩ := hM t ht x i
    rw [congrFun (heq t ht x) i,
      derivWithin_congr (fun τ hτ ↦ congrFun (heq τ hτ x) i) (congrFun (heq t ht x) i),
      show (fun y ↦ v₂ t y i) = fun y ↦ v₁ t y i from funext fun y ↦ congrFun (heq t ht y) i]
    exact ⟨hval, hdt, hdx⟩

/-- Time-slab gluing of classical compactly enclosed `C^1_b` slab solutions across `t₁` (`t₀ ≤ t₁`
and `t₁ ≤ t₂`), without requiring continuity of `lam` or `g`. -/
theorem IsCompactlyEnclosedDiagSolOn.glue (hu₁ : IsCompactlyEnclosedDiagSolOn U lam g u₀ t₀ t₁ u₁)
    (hu₂ : IsCompactlyEnclosedDiagSolOn U lam g (u₁ t₁) t₁ t₂ u₂) :
    IsCompactlyEnclosedDiagSolOn U lam g u₀ t₀ t₂ (glueSlabField t₁ u₁ u₂) := by
  rcases eq_or_lt_of_le hu₁.1.le with rfl | ht₀₁
  · exact ((funext hu₁.1.init : u₁ t₀ = u₀) ▸ hu₂).congr_slab fun t ht x ↦
      glueSlabField_of_ge (hu₂.1.init x).symm ht.1
  rcases eq_or_lt_of_le hu₂.1.le with rfl | ht₁₂
  · exact hu₁.congr_slab fun t ht x ↦ glueSlabField_of_le u₁ u₂ x ht.2
  have hu_ge (t : ℝ) (ht : t₁ ≤ t) (x : ℝ) := glueSlabField_of_ge (hu₂.1.init x).symm ht
  let q₁ : ℝ → ℝ → (Fin n → ℝ) := fun t x i ↦ derivWithin (fun τ ↦ u₁ τ x i) (Icc t₀ t₁) t
  let q₂ : ℝ → ℝ → (Fin n → ℝ) := fun t x i ↦ derivWithin (fun τ ↦ u₂ τ x i) (Icc t₁ t₂) t
  let q : ℝ → ℝ → (Fin n → ℝ) := fun t x ↦ if t ≤ t₁ then q₁ t x else q₂ t x
  let p₁ : ℝ → ℝ → (Fin n → ℝ) := fun t x i ↦ deriv (fun y ↦ u₁ t y i) x
  let p₂ : ℝ → ℝ → (Fin n → ℝ) := fun t x i ↦ deriv (fun y ↦ u₂ t y i) x
  let p : ℝ → ℝ → (Fin n → ℝ) := fun t x ↦ if t ≤ t₁ then p₁ t x else p₂ t x
  have hp_match (x : ℝ) : p₁ t₁ x = p₂ t₁ x :=
    funext fun i ↦ congrArg (deriv · x) (funext fun y ↦ congrFun (hu₂.1.init y).symm i)
  have hq_match (x : ℝ) : q₁ t₁ x = q₂ t₁ x := by
    ext i; have hpde₁ := hu₁.1.pde_of_lt ht₀₁ ⟨ht₀₁.le, le_rfl⟩ x i
    have hpde₂ := hu₂.1.pde_of_lt ht₁₂ ⟨le_rfl, ht₁₂.le⟩ x i
    rw [hu₂.1.init x, ← show deriv (fun y ↦ u₁ t₁ y i) x = deriv (fun y ↦ u₂ t₁ y i) x from
      congrFun (hp_match x) i] at hpde₂; linarith
  have hq_cont := continuousOn_if_le_spaceTimeSlab (f₁ := q₁) (f₂ := q₂)
    (continuousOn_pi.mpr fun i ↦ continuousOn_derivWithin_time_of_contDiffOn ht₀₁
      (contDiffOn_coord hu₁.1.contDiffOn i))
    (continuousOn_pi.mpr fun i ↦ continuousOn_derivWithin_time_of_contDiffOn ht₁₂
      (contDiffOn_coord hu₂.1.contDiffOn i)) hq_match
  have hp_cont := continuousOn_if_le_spaceTimeSlab (f₁ := p₁) (f₂ := p₂)
    (continuousOn_pi.mpr fun i ↦ continuousOn_deriv_space_of_contDiffOn ht₀₁
      (contDiffOn_coord hu₁.1.contDiffOn i))
    (continuousOn_pi.mpr fun i ↦ continuousOn_deriv_space_of_contDiffOn ht₁₂
      (contDiffOn_coord hu₂.1.contDiffOn i)) hp_match
  have hq_deriv_i (t : ℝ) (ht : t ∈ Icc t₀ t₂) (x : ℝ) (i : Fin n) :
      HasDerivWithinAt (fun τ ↦ glueSlabField t₁ u₁ u₂ τ x i) (q t x i) (Icc t₀ t₂) t := by
    have hleft (s : ℝ) (hs : s ∈ Icc t₀ t₁) := (hu₁.1.hasDerivWithinAt_time ht₀₁ hs x i).congr
      (fun τ hτ ↦ congrFun (glueSlabField_of_le u₁ u₂ x hτ.2) i)
      (congrFun (glueSlabField_of_le u₁ u₂ x hs.2) i)
    have hright (s : ℝ) (hs : s ∈ Icc t₁ t₂) := (hu₂.1.hasDerivWithinAt_time ht₁₂ hs x i).congr
      (fun τ hτ ↦ congrFun (hu_ge τ hτ.1 x) i) (congrFun (hu_ge s hs.1 x) i)
    rcases lt_trichotomy t t₁ with hlt | rfl | hgt
    · refine (hleft t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin ?_ |>.congr_deriv
        (by simp [q, q₁, ite_eq_left hlt.le])
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with _ hτ h'
      exact ⟨hτ.1, h'.le⟩
    · have h₂' : HasDerivWithinAt (fun τ ↦ glueSlabField t u₁ u₂ τ x i) (q₁ t x i) (Icc t t₂) t :=
        congrFun (hq_match x) i ▸ hright t ⟨le_rfl, ht₁₂.le⟩
      simpa only [q, ite_eq_left (le_rfl : t ≤ t), Icc_union_Icc_eq_Icc ht₀₁.le ht₁₂.le] using
        (hleft t ⟨ht₀₁.le, le_rfl⟩).union h₂'
    · refine (hright t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin ?_ |>.congr_deriv
        (by simp [q, q₂, ite_eq_right (not_le.mpr hgt)])
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with _ hτ h'
      exact ⟨h'.le, hτ.2⟩
  have hp_deriv_i (t : ℝ) (ht : t ∈ Icc t₀ t₂) (x : ℝ) (i : Fin n) :
      HasDerivAt (fun y ↦ glueSlabField t₁ u₁ u₂ t y i) (p t x i) x := by
    by_cases hle : t ≤ t₁
    · simpa only [p, ite_eq_left hle, p₁, show (fun y ↦ glueSlabField t₁ u₁ u₂ t y i) =
        fun y ↦ u₁ t y i from funext fun y ↦ congrFun (glueSlabField_of_le u₁ u₂ y hle) i] using
        hu₁.1.hasDerivAt_space ⟨ht.1, hle⟩ x i
    · simpa only [p, ite_eq_right hle, p₂, show (fun y ↦ glueSlabField t₁ u₁ u₂ t y i) =
        fun y ↦ u₂ t y i from funext fun y ↦ congrFun (hu_ge t (not_le.mp hle).le y) i] using
        hu₂.1.hasDerivAt_space ⟨(not_le.mp hle).le, ht.2⟩ x i
  have hu_c1 := contDiffOn_spaceTimeSlab_of_partials (ht₀₁.trans ht₁₂) hq_cont hp_cont
    (fun t ht x ↦ hasDerivWithinAt_pi.mpr fun i ↦ hq_deriv_i t ht x i)
    (fun t ht x ↦ hasDerivAt_pi.mpr fun i ↦ hp_deriv_i t ht x i)
  obtain ⟨M₁, hM₁0, hM₁⟩ := hu₁.2.1.exists_bound; obtain ⟨M₂, _, hM₂⟩ := hu₂.2.1.exists_bound
  obtain ⟨K₁, hK₁, hK₁U, hmem₁⟩ := hu₁.exists_compact
  obtain ⟨K₂, hK₂, hK₂U, hmem₂⟩ := hu₂.exists_compact
  refine ⟨⟨(ht₀₁.trans ht₁₂).le, hu_c1, fun t ht x ↦ ?_,
      fun x ↦ (glueSlabField_of_le u₁ u₂ x ht₀₁.le).trans (hu₁.1.init x),
      fun t ht x i ↦ ⟨q t x i, p t x i, hq_deriv_i t ht x i, hp_deriv_i t ht x i, ?_⟩⟩,
    ⟨(ht₀₁.trans ht₁₂).le, hu_c1, max M₁ M₂, hM₁0.trans (le_max_left _ _), fun t ht x i ↦ ?_⟩,
    K₁ ∪ K₂, hK₁.union hK₂, union_subset hK₁U hK₂U, fun t ht x ↦ ?_⟩
  · by_cases hle : t ≤ t₁
    · rw [glueSlabField_of_le u₁ u₂ x hle]; exact hu₁.1.mem_domain ⟨ht.1, hle⟩ x
    · rw [glueSlabField_of_gt u₁ u₂ x (not_le.mp hle)]
      exact hu₂.1.mem_domain ⟨(not_le.mp hle).le, ht.2⟩ x
  · by_cases hle : t ≤ t₁
    · simpa only [q, p, ite_eq_left hle, q₁, p₁, glueSlabField_of_le u₁ u₂ x hle] using
        hu₁.1.pde_of_lt ht₀₁ ⟨ht.1, hle⟩ x i
    · simpa only [q, p, ite_eq_right hle, q₂, p₂, glueSlabField_of_gt u₁ u₂ x (not_le.mp hle)] using
        hu₂.1.pde_of_lt ht₁₂ ⟨(not_le.mp hle).le, ht.2⟩ x i
  · rw [(hq_deriv_i t ht x i).derivWithin (uniqueDiffOn_Icc (ht₀₁.trans ht₁₂) t ht),
      (hp_deriv_i t ht x i).deriv]; by_cases hle : t ≤ t₁
    · obtain ⟨hv, hdt, hdx⟩ := hM₁ t ⟨ht.1, hle⟩ x i
      simpa only [glueSlabField_of_le u₁ u₂ x hle, q, p, ite_eq_left hle] using
        ⟨hv.trans (le_max_left _ _), hdt.trans (le_max_left _ _), hdx.trans (le_max_left _ _)⟩
    · obtain ⟨hv, hdt, hdx⟩ := hM₂ t ⟨(not_le.mp hle).le, ht.2⟩ x i
      simpa only [glueSlabField_of_gt u₁ u₂ x (not_le.mp hle), q, p, ite_eq_right hle] using
        ⟨hv.trans (le_max_right _ _), hdt.trans (le_max_right _ _), hdx.trans (le_max_right _ _)⟩
  · by_cases hle : t ≤ t₁
    · rw [glueSlabField_of_le u₁ u₂ x hle]; exact Or.inl (hmem₁ t ⟨ht.1, hle⟩ x)
    · rw [glueSlabField_of_gt u₁ u₂ x (not_le.mp hle)]
      exact Or.inr (hmem₂ t ⟨(not_le.mp hle).le, ht.2⟩ x)
end Gluing
end SlabCalculusAndGluing

/-! ### 3. Scalar Variational Formulas for 1D Nonautonomous Flows -/

section ScalarVariational
variable {F Fₓ : ℝ → ℝ → ℝ} {a b K t τ : ℝ}

private lemma scalar_lip_of_deriv_bound
    (hF_deriv : ∀ s ∈ Icc a b, ∀ y : ℝ, HasDerivAt (F s) (Fₓ s y) y)
    (hFₓ_bound : ∀ s ∈ Icc a b, ∀ y : ℝ, |Fₓ s y| ≤ K) :
    ∀ s ∈ Icc a b, ∀ y₁ y₂ : ℝ, ‖F s y₁ - F s y₂‖ ≤ K * ‖y₁ - y₂‖ := fun s hs y₁ y₂ ↦
  convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ ↦ (hF_deriv s hs y).hasDerivWithinAt)
    (fun y _ ↦ by simpa only [Real.norm_eq_abs] using hFₓ_bound s hs y) (mem_univ y₂) (mem_univ y₁)

/-- Liouville–Jacobi spatial variational formula for a 1D nonautonomous ODE flow:
`∂_x Φ(τ; t, x) = exp (∫ σ in t..τ, Fₓ σ (Φ(σ; t, x)))`. -/
theorem hasDerivAt_nonautFlow_space_scalar (ht : t ∈ Icc a b) (hτ : τ ∈ Icc a b)
    (hF_cont : ContinuousOn (uncurry F) (Icc a b ×ˢ univ))
    (hFₓ_cont : ContinuousOn (uncurry Fₓ) (Icc a b ×ˢ univ))
    (hF_deriv : ∀ s ∈ Icc a b, ∀ y : ℝ, HasDerivAt (F s) (Fₓ s y) y)
    (hFₓ_bound : ∀ s ∈ Icc a b, ∀ y : ℝ, |Fₓ s y| ≤ K) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ ODE.nonautFlow F a b t y τ)
      (Real.exp (∫ σ in t..τ, Fₓ σ (ODE.nonautFlow F a b t x σ))) x := by
  have hab : a ≤ b := ht.1.trans ht.2; have hK0 : 0 ≤ K := (abs_nonneg _).trans (hFₓ_bound t ht 0)
  have hF_lip := scalar_lip_of_deriv_bound hF_deriv hFₓ_bound
  have hF_smooth : ∀ s ∈ Icc a b, ContDiff ℝ ((0 : ℕ∞) + 1) (F s) := fun s hs ↦ by
    change ContDiff ℝ 1 (F s)
    refine contDiff_one_iff_deriv.mpr ⟨fun y ↦ (hF_deriv s hs y).differentiableAt, ?_⟩
    rw [show deriv (F s) = Fₓ s from funext fun y ↦ (hF_deriv s hs y).deriv]
    exact hFₓ_cont.comp_continuous (continuous_const.prodMk continuous_id) fun y ↦ ⟨hs, mem_univ y⟩
  have hF_iter : ∀ k : ℕ, (k : ℕ∞) ≤ 0 + 1 →
      ContinuousOn (fun p : ℝ × ℝ ↦ iteratedFDeriv ℝ k (F p.1) p.2) (Icc a b ×ˢ univ) := by
    intro k hk; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by exact_mod_cast hk) with rfl | rfl
    · refine ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin 0) ℝ).continuous.comp_continuousOn
        hF_cont).congr fun p _ ↦ ?_
      rw [iteratedFDeriv_eq_equiv_comp, comp_apply, iteratedDeriv_zero, comp_apply,
        uncurry_apply_pair]
    · refine ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin 1) ℝ).continuous.comp_continuousOn
        hFₓ_cont).congr fun p hp ↦ ?_
      rw [iteratedFDeriv_eq_equiv_comp, comp_apply, iteratedDeriv_one,
        (hF_deriv p.1 hp.1 p.2).deriv, comp_apply, uncurry_apply_pair]
  have hpath := ODE.contDiff_nonautFlow_path (n := 0) ht hF_cont hF_smooth hF_iter hF_lip
  let Ψ : ℝ → C(Icc a b, ℝ) := fun y ↦ ⟨fun s : Icc a b ↦ ODE.nonautFlow F a b t y s,
    (ODE.continuousOn_nonautFlow ht hF_cont hF_lip y).comp_continuous continuous_subtypeVal
      fun s ↦ s.property⟩
  have hflow_hasDeriv (y s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivAt (fun z : ℝ ↦ ODE.nonautFlow F a b t z s) ((deriv Ψ y) ⟨s, hs⟩) y := by
    have hd := HasFDerivAt.comp_hasDerivAt y
      (ContinuousMap.evalCLM ℝ (⟨s, hs⟩ : Icc a b)).hasFDerivAt
      ((hpath.differentiable one_ne_zero y).hasDerivAt); exact hd
  let J : ℝ → ℝ := fun s ↦ (deriv Ψ x) (projIcc a b hab s)
  have hJ_cont : Continuous J := (deriv Ψ x).continuous.comp (continuous_projIcc (h := hab))
  have hJ_eq (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivAt (fun z : ℝ ↦ ODE.nonautFlow F a b t z s) (J s) x := by
    simpa only [J, projIcc_of_mem hab hs] using hflow_hasDeriv x s hs
  have hJ_volterra (s : ℝ) (hs : s ∈ Icc a b) :
      J s = 1 + ∫ σ in t..s, Fₓ σ (ODE.nonautFlow F a b t x σ) * J σ := by
    let Fp : ℝ → ℝ → ℝ := fun y σ ↦ F σ (ODE.nonautFlow F a b t y σ)
    let Fp' : ℝ → ℝ → ℝ := fun y σ ↦
      Fₓ σ (ODE.nonautFlow F a b t y σ) * deriv (fun z ↦ ODE.nonautFlow F a b t z σ) y
    have hsub_ts : Ι t s ⊆ Icc a b := uIoc_subset_uIcc.trans (uIcc_subset_Icc ht hs)
    have hFp_int (y : ℝ) : IntervalIntegrable (Fp y) volume t s :=
      ((hF_cont.comp (continuousOn_id.prodMk (ODE.continuousOn_nonautFlow ht hF_cont hF_lip y))
        fun σ hσ ↦ ⟨hσ, mem_univ _⟩).mono (uIcc_subset_Icc ht hs)).intervalIntegrable
    have hFp'_int : IntervalIntegrable (Fp' x) volume t s := by
      have hc : ContinuousOn (fun σ ↦ Fₓ σ (ODE.nonautFlow F a b t x σ) * J σ) (Icc a b) :=
        (hFₓ_cont.comp (continuousOn_id.prodMk (ODE.continuousOn_nonautFlow ht hF_cont hF_lip x))
          fun σ hσ ↦ ⟨hσ, mem_univ _⟩).mul hJ_cont.continuousOn
      exact (hc.mono (uIcc_subset_Icc ht hs)).intervalIntegrable.congr fun σ hσ ↦ by
        rw [← (hJ_eq σ (uIcc_subset_Icc ht hs (uIoc_subset_uIcc hσ))).deriv]
    have h_diff : ∀ᵐ σ ∂volume, σ ∈ Ι t s → ∀ y ∈ (univ : Set ℝ),
        HasDerivAt (fun z ↦ Fp z σ) (Fp' y σ) y :=
      Eventually.of_forall fun σ hσ y _ ↦ (hF_deriv σ (hsub_ts hσ) _).comp y
        (hflow_hasDeriv y σ (hsub_ts hσ)).differentiableAt.hasDerivAt
    have h_bound : ∀ᵐ σ ∂volume, σ ∈ Ι t s → ∀ y ∈ (univ : Set ℝ),
        ‖Fp' y σ‖ ≤ K * Real.exp (K * (b - a)) := Eventually.of_forall fun σ hσ y _ ↦ by
      have hσ_mem := hsub_ts hσ; have hf := ODE.norm_fderiv_nonautFlow_le ht hσ_mem hF_cont hF_lip y
      rw [← norm_deriv_eq_norm_fderiv] at hf; rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul (hFₓ_bound σ hσ_mem _) (hf.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hσ_mem.1, ht.2],
          by linarith [hσ_mem.2, ht.1]⟩) hK0))) (norm_nonneg _) hK0
    have hint_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := Fp) (F' := Fp') (bound := fun _ ↦ K * Real.exp (K * (b - a))) univ_mem
      (Eventually.of_forall fun y ↦ (intervalIntegrable_iff.mp (hFp_int y)).aestronglyMeasurable)
      (hFp_int x) (intervalIntegrable_iff.mp hFp'_int).aestronglyMeasurable
      h_bound intervalIntegrable_const h_diff).2
    have hcongr_rhs : ∫ σ in t..s, Fp' x σ = ∫ σ in t..s, Fₓ σ (ODE.nonautFlow F a b t x σ) * J σ :=
      integral_congr fun σ hσ ↦ by dsimp only [Fp']; rw [(hJ_eq σ (uIcc_subset_Icc ht hs hσ)).deriv]
    rw [hcongr_rhs] at hint_deriv
    exact (hJ_eq s hs).unique (((hasDerivAt_id' x).add hint_deriv).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ ODE.nonautFlow_eq_integral ht hF_cont hF_lip y hs))
  let g_ext : ℝ → ℝ := fun r ↦ Fₓ (projIcc a b hab r) (ODE.nonautFlow F a b t x (projIcc a b hab r))
  have hg_cont : Continuous g_ext :=
    (hFₓ_cont.comp (continuousOn_id.prodMk (ODE.continuousOn_nonautFlow ht hF_cont hF_lip x))
      fun σ hσ ↦ ⟨hσ, mem_univ _⟩).comp_continuous
      (continuous_subtypeVal.comp (continuous_projIcc (h :=
          hab))) fun r ↦ (projIcc a b hab r).property
  let G : ℝ → ℝ := fun s ↦ ∫ r in t..s, g_ext r
  have hJ_deriv : ∀ s ∈ Icc a b, HasDerivWithinAt J (g_ext s * J s) (Icc a b) s := fun s hs ↦ by
    have hgj_cont : Continuous fun r ↦ g_ext r * J r := hg_cont.mul hJ_cont
    have hEq (r : ℝ) (hr : r ∈ Icc a b) : J r = 1 + ∫ σ in t..r, g_ext σ * J σ :=
      (hJ_volterra r hr).trans (congrArg (1 + ·) (integral_congr fun σ hσ ↦ by
        dsimp only [g_ext]; rw [projIcc_of_mem hab (uIcc_subset_Icc ht hr hσ)]))
    exact ((hgj_cont.integral_hasStrictDerivAt t s).hasDerivAt.const_add 1).hasDerivWithinAt.congr
      hEq (hEq s hs)
  let H : ℝ → ℝ := fun s ↦ J s * Real.exp (-G s)
  have hH_deriv : ∀ s ∈ Icc a b, HasDerivWithinAt H 0 (Icc a b) s := fun s hs ↦ by
    have hd := (hJ_deriv s hs).mul
      (((hg_cont.integral_hasStrictDerivAt t s).hasDerivAt.neg.exp).hasDerivWithinAt)
    change HasDerivWithinAt H _ (Icc a b) s at hd; convert hd using 1; ring
  have hH_zero := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hH_deriv
    (fun _ _ ↦ le_of_eq norm_zero) ht hτ
  rw [zero_mul] at hH_zero
  have hJt : J t = 1 := by simpa only [integral_same, add_zero] using hJ_volterra t ht
  have h1 : J τ * Real.exp (-G τ) = 1 :=
    (sub_eq_zero.mp (norm_le_zero_iff.mp hH_zero)).trans (by simp [H, G, hJt])
  have hJτ_exp : J τ = Real.exp (G τ) := by
    rw [← one_mul (Real.exp (G τ)), ← h1, mul_assoc, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, mul_one]
  have hGτ_eq : G τ = ∫ σ in t..τ, Fₓ σ (ODE.nonautFlow F a b t x σ) := integral_congr fun σ hσ ↦
    by dsimp only [g_ext]; rw [projIcc_of_mem hab (uIcc_subset_Icc ht hτ hσ)]
  rw [← hGτ_eq, ← hJτ_exp]; exact hJ_eq τ hτ

/-- Spatial derivative value of a 1D nonautonomous ODE flow. -/
theorem deriv_nonautFlow_space_scalar (ht : t ∈ Icc a b) (hτ : τ ∈ Icc a b)
    (hF_cont : ContinuousOn (uncurry F) (Icc a b ×ˢ univ))
    (hFₓ_cont : ContinuousOn (uncurry Fₓ) (Icc a b ×ˢ univ))
    (hF_deriv : ∀ s ∈ Icc a b, ∀ y : ℝ, HasDerivAt (F s) (Fₓ s y) y)
    (hFₓ_bound : ∀ s ∈ Icc a b, ∀ y : ℝ, |Fₓ s y| ≤ K) (x : ℝ) :
    deriv (fun y : ℝ ↦ ODE.nonautFlow F a b t y τ) x =
      Real.exp (∫ σ in t..τ, Fₓ σ (ODE.nonautFlow F a b t x σ)) :=
  (hasDerivAt_nonautFlow_space_scalar ht hτ hF_cont hFₓ_cont hF_deriv hFₓ_bound x).deriv

/-- Strict positivity of the spatial derivative of a 1D nonautonomous ODE flow. -/
theorem deriv_nonautFlow_space_scalar_pos (ht : t ∈ Icc a b) (hτ : τ ∈ Icc a b)
    (hF_cont : ContinuousOn (uncurry F) (Icc a b ×ˢ univ))
    (hFₓ_cont : ContinuousOn (uncurry Fₓ) (Icc a b ×ˢ univ))
    (hF_deriv : ∀ s ∈ Icc a b, ∀ y : ℝ, HasDerivAt (F s) (Fₓ s y) y)
    (hFₓ_bound : ∀ s ∈ Icc a b, ∀ y : ℝ, |Fₓ s y| ≤ K) (x : ℝ) :
    0 < deriv (fun y : ℝ ↦ ODE.nonautFlow F a b t y τ) x :=
  deriv_nonautFlow_space_scalar ht hτ hF_cont hFₓ_cont hF_deriv hFₓ_bound x ▸ Real.exp_pos _

/-- Backward-Kolmogorov initial-time variational formula for a 1D nonautonomous ODE flow. -/
theorem hasDerivWithinAt_nonautFlow_initTime_scalar (ht : t ∈ Icc a b) (hτ : τ ∈ Icc a b)
    (hF_cont : ContinuousOn (uncurry F) (Icc a b ×ˢ univ))
    (hFₓ_cont : ContinuousOn (uncurry Fₓ) (Icc a b ×ˢ univ))
    (hF_deriv : ∀ s ∈ Icc a b, ∀ y : ℝ, HasDerivAt (F s) (Fₓ s y) y)
    (hFₓ_bound : ∀ s ∈ Icc a b, ∀ y : ℝ, |Fₓ s y| ≤ K) (x : ℝ) :
    HasDerivWithinAt (fun s : ℝ ↦ ODE.nonautFlow F a b s x τ)
      (-F t x * Real.exp (∫ σ in t..τ, Fₓ σ (ODE.nonautFlow F a b t x σ))) (Icc a b) t := by
  have hspace := hasDerivAt_nonautFlow_space_scalar ht hτ hF_cont hFₓ_cont hF_deriv hFₓ_bound x
  have hinit := ODE.hasDerivWithinAt_nonautFlow_initTime ht hτ hF_cont
    (scalar_lip_of_deriv_bound hF_deriv hFₓ_bound) hspace.differentiableAt
  simpa only [hspace.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul] using hinit
end ScalarVariational

/-! ### 4. Characteristic Flows and Duhamel Transport Representation -/

section CharacteristicDuhamel
/-- Characteristic flow `τ ↦ Φ_i(τ; t, x)` on `[t₀, t₁]` of `(σ, y) ↦ lam σ y (u σ y) i`. -/
def diagCharFlow {n : ℕ} (lam : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (u : ℝ → ℝ → (Fin n → ℝ)) (i : Fin n) (t₀ t₁ t x τ : ℝ) : ℝ :=
  ODE.nonautFlow (fun σ y ↦ lam σ y (u σ y) i) t₀ t₁ t x τ

/-- Defining equation for `diagCharFlow`. -/
theorem diagCharFlow_def {n : ℕ} (lam : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (u : ℝ → ℝ → (Fin n → ℝ)) (i : Fin n) (t₀ t₁ t x τ : ℝ) :
    diagCharFlow lam u i t₀ t₁ t x τ =
      ODE.nonautFlow (fun σ y ↦ lam σ y (u σ y) i) t₀ t₁ t x τ := by rfl

@[simp, grind =] theorem diagCharFlow_self {n : ℕ} (lam : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (u : ℝ → ℝ → (Fin n → ℝ)) (i : Fin n) {t₀ t₁ t : ℝ} (ht : t ∈ Icc t₀ t₁) (x : ℝ) :
    diagCharFlow lam u i t₀ t₁ t x t = x := ODE.nonautFlow_init _ ht x

/-- Sub-slab invariance of `diagCharFlow`: restricting from `[t₀, t₁]` to `[s₀, s₁] ⊆ [t₀, t₁]`
leaves the characteristic trajectory unchanged at every `τ ∈ [s₀, s₁]`. -/
theorem diagCharFlow_congr_slab {n : ℕ} {lam : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {u : ℝ → ℝ → (Fin n → ℝ)} {i : Fin n} {s₀ s₁ t₀ t₁ K t τ : ℝ} (hsub : Icc s₀ s₁ ⊆ Icc t₀ t₁)
    (ht : t ∈ Icc s₀ s₁) (hτ : τ ∈ Icc s₀ s₁)
    (hcont : ContinuousOn (uncurry fun σ y ↦ lam σ y (u σ y) i) (spaceTimeSlab t₀ t₁))
    (hlip : ∀ s ∈ Icc t₀ t₁, ∀ y₁ y₂ : ℝ,
      |lam s y₁ (u s y₁) i - lam s y₂ (u s y₂) i| ≤ K * |y₁ - y₂|) (x : ℝ) :
    diagCharFlow lam u i t₀ t₁ t x τ = diagCharFlow lam u i s₀ s₁ t x τ := by
  have hv_lip : ∀ s ∈ Icc t₀ t₁, ∀ y₁ y₂ : ℝ,
      ‖lam s y₁ (u s y₁) i - lam s y₂ (u s y₂) i‖ ≤ K * ‖y₁ - y₂‖ :=
    fun s hs y₁ y₂ ↦ by simpa only [Real.norm_eq_abs] using hlip s hs y₁ y₂
  exact ODE.eq_nonautFlow_of_hasDerivWithinAt ht (hcont.mono (prod_mono_left hsub))
    (fun s hs y₁ y₂ ↦ hv_lip s (hsub hs) y₁ y₂)
    ((ODE.continuousOn_nonautFlow (hsub ht) hcont hv_lip x).mono hsub)
    (ODE.nonautFlow_init _ (hsub ht) x)
    (fun s hs ↦ (ODE.hasDerivWithinAt_nonautFlow (hsub ht) hcont hv_lip x (hsub hs)).mono hsub) hτ
variable {n : ℕ} {U : Set (Fin n → ℝ)} {lam g : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
  {u₀ : ℝ → (Fin n → ℝ)} {t₀ t₁ K τ t : ℝ} {u : ℝ → ℝ → (Fin n → ℝ)}
/-- Characteristic Duhamel representation for a classical diagonal solution. -/
theorem IsClassicalDiagSolOn.eq_add_charIntegral (hu : IsClassicalDiagSolOn U lam g u₀ t₀ t₁ u)
    (i : Fin n) (hlam_cont : ContinuousOn (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ lam p.1 p.2.1 p.2.2 i)
      (Icc t₀ t₁ ×ˢ univ ×ˢ U))
    (hg_cont : ContinuousOn (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ g p.1 p.2.1 p.2.2 i)
      (Icc t₀ t₁ ×ˢ univ ×ˢ U))
    (hlam_lip : ∀ s ∈ Icc t₀ t₁, ∀ y₁ y₂ : ℝ,
      |lam s y₁ (u s y₁) i - lam s y₂ (u s y₂) i| ≤ K * |y₁ - y₂|)
    (hτ : τ ∈ Icc t₀ t₁) (ht : t ∈ Icc t₀ t₁) (x : ℝ) :
    u t x i = u τ (diagCharFlow lam u i t₀ t₁ t x τ) i +
      ∫ σ in τ..t, g σ (diagCharFlow lam u i t₀ t₁ t x σ)
        (u σ (diagCharFlow lam u i t₀ t₁ t x σ)) i := by
  rcases eq_or_lt_of_le hu.le with rfl | ht₀₁
  · obtain rfl : τ = t₀ := le_antisymm hτ.2 hτ.1; obtain rfl : t = τ := le_antisymm ht.2 ht.1; simp
  have hgraph : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, p.2, u p.1 p.2)) (spaceTimeSlab t₀ t₁) :=
    continuousOn_fst.prodMk (continuousOn_snd.prodMk hu.contDiffOn.continuousOn)
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ (p.1, p.2, u p.1 p.2)) (spaceTimeSlab t₀ t₁)
      (Icc t₀ t₁ ×ˢ univ ×ˢ U) := fun p hp ↦ ⟨hp.1, mem_univ p.2, hu.mem_domain hp.1 p.2⟩
  let v : ℝ → ℝ → ℝ := fun σ y ↦ lam σ y (u σ y) i
  have hlam_c : ContinuousOn (uncurry v) (spaceTimeSlab t₀ t₁) := hlam_cont.comp hgraph hmaps
  have hg_c : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2 (u p.1 p.2) i) (spaceTimeSlab t₀ t₁) :=
    hg_cont.comp hgraph hmaps
  have hv_lip : ∀ s ∈ Icc t₀ t₁, ∀ y₁ y₂ : ℝ, ‖v s y₁ - v s y₂‖ ≤ K * ‖y₁ - y₂‖ :=
    fun s hs y₁ y₂ ↦ by simpa only [Real.norm_eq_abs] using hlam_lip s hs y₁ y₂
  let Φ : ℝ → ℝ := diagCharFlow lam u i t₀ t₁ t x
  have hΦ_cont : ContinuousOn Φ (Icc t₀ t₁) := ODE.continuousOn_nonautFlow ht hlam_c hv_lip x
  let ui : ℝ × ℝ → ℝ := uncurry fun s y ↦ u s y i
  have hui_c1 : ContDiffOn ℝ 1 ui (spaceTimeSlab t₀ t₁) := contDiffOn_coord hu.contDiffOn i
  let ψ : ℝ → ℝ := fun σ ↦ u σ (Φ σ) i; let rhs : ℝ → ℝ := fun σ ↦ g σ (Φ σ) (u σ (Φ σ)) i
  have hψ_cont : ContinuousOn ψ (Icc t₀ t₁) :=
    hui_c1.continuousOn.comp (continuousOn_id.prodMk hΦ_cont) fun σ hσ ↦ ⟨hσ, mem_univ _⟩
  have hrhs_cont : ContinuousOn rhs (Icc t₀ t₁) :=
    hg_c.comp (continuousOn_id.prodMk hΦ_cont) fun σ hσ ↦ ⟨hσ, mem_univ _⟩
  have hψ_deriv : ∀ σ ∈ Ioo t₀ t₁, HasDerivAt ψ (rhs σ) σ := fun σ hσ ↦ by
    have hnhds : spaceTimeSlab t₀ t₁ ∈ 𝓝 (σ, Φ σ) := mem_of_superset
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hσ, mem_univ _⟩) (prod_mono_left Ioo_subset_Icc_self)
    have hdf := ((hui_c1.differentiableOn one_ne_zero (σ, Φ σ)
      ⟨Ioo_subset_Icc_self hσ, mem_univ _⟩).differentiableAt hnhds).hasFDerivAt
    have h1 := hdf.comp_hasDerivAt σ ((hasDerivAt_id' σ).prodMk (hasDerivAt_const σ (Φ σ)))
    change HasDerivAt (fun s ↦ u s (Φ σ) i) _ σ at h1
    have h2 := hdf.comp_hasDerivAt (Φ σ) ((hasDerivAt_const (Φ σ) σ).prodMk (hasDerivAt_id' (Φ σ)))
    change HasDerivAt (fun y ↦ u σ y i) _ (Φ σ) at h2
    have hchain := hdf.comp_hasDerivAt σ
      ((hasDerivAt_id' σ).prodMk (ODE.hasDerivAt_nonautFlow ht hlam_c hv_lip x hσ))
    change HasDerivAt ψ (fderiv ℝ ui (σ, Φ σ) (1, v σ (Φ σ))) σ at hchain
    have hlin : fderiv ℝ ui (σ, Φ σ) (1, v σ (Φ σ)) = rhs σ := by
      rw [show ((1 : ℝ), v σ (Φ σ)) = (1, 0) + v σ (Φ σ) • ((0 : ℝ), (1 : ℝ)) by simp,
        map_add, map_smul, smul_eq_mul, ← h1.deriv, ← h2.deriv]
      exact hu.pde_interior hσ (Φ σ) i
    rwa [hlin] at hchain
  have hint : ∫ σ in τ..t, rhs σ = ψ t - ψ τ := by
    rcases le_total τ t with hle | hle
    · exact integral_eq_sub_of_hasDerivAt_of_le hle (hψ_cont.mono (Icc_subset_Icc hτ.1 ht.2))
        (fun σ hσ ↦ hψ_deriv σ ⟨lt_of_le_of_lt hτ.1 hσ.1, lt_of_lt_of_le hσ.2 ht.2⟩)
        (hrhs_cont.mono (uIcc_subset_Icc hτ ht)).intervalIntegrable
    · rw [integral_symm, integral_eq_sub_of_hasDerivAt_of_le hle
        (hψ_cont.mono (Icc_subset_Icc ht.1 hτ.2))
        (fun σ hσ ↦ hψ_deriv σ ⟨lt_of_le_of_lt ht.1 hσ.1, lt_of_lt_of_le hσ.2 hτ.2⟩)
        (hrhs_cont.mono (uIcc_subset_Icc ht hτ)).intervalIntegrable]; ring
  have hψt : ψ t = u t x i := by simp [ψ, Φ, ht]
  linarith

/-- Initial-time specialization of the characteristic Duhamel representation (`τ = t₀`). -/
theorem IsClassicalDiagSolOn.eq_u₀_add_charIntegral (hu : IsClassicalDiagSolOn U lam g u₀ t₀ t₁ u)
    (i : Fin n) (hlam_cont : ContinuousOn (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ lam p.1 p.2.1 p.2.2 i)
      (Icc t₀ t₁ ×ˢ univ ×ˢ U))
    (hg_cont : ContinuousOn (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ g p.1 p.2.1 p.2.2 i)
      (Icc t₀ t₁ ×ˢ univ ×ˢ U))
    (hlam_lip : ∀ s ∈ Icc t₀ t₁, ∀ y₁ y₂ : ℝ,
      |lam s y₁ (u s y₁) i - lam s y₂ (u s y₂) i| ≤ K * |y₁ - y₂|) (ht : t ∈ Icc t₀ t₁) (x : ℝ) :
    u t x i = u₀ (diagCharFlow lam u i t₀ t₁ t x t₀) i +
      ∫ σ in t₀..t, g σ (diagCharFlow lam u i t₀ t₁ t x σ)
        (u σ (diagCharFlow lam u i t₀ t₁ t x σ)) i := by
  rw [hu.eq_add_charIntegral i hlam_cont hg_cont hlam_lip (left_mem_Icc.mpr hu.le) ht x, hu.init]
end CharacteristicDuhamel

/-! ### 5. Damped Transport Witness and Non-Solution Separation -/

section Witnesses
/-- Smooth bounded scalar (`n = 1`) traveling-damped wave profile
`u(t, x) = exp(-μ (t - t₀)) * sin(x - c₀ (t - t₀))`. -/
def dampedTransportWitness (c₀ μ t₀ t x : ℝ) : Fin 1 → ℝ :=
  fun _ ↦ Real.exp (-μ * (t - t₀)) * sin (x - c₀ * (t - t₀))

/-- Defining equation for `dampedTransportWitness`. -/
theorem dampedTransportWitness_def (c₀ μ t₀ t x : ℝ) : dampedTransportWitness c₀ μ t₀ t x =
    fun _ ↦ Real.exp (-μ * (t - t₀)) * sin (x - c₀ * (t - t₀)) := by rfl

@[simp, grind =] theorem dampedTransportWitness_apply (c₀ μ t₀ t x : ℝ) (i : Fin 1) :
    dampedTransportWitness c₀ μ t₀ t x i =
      Real.exp (-μ * (t - t₀)) * sin (x - c₀ * (t - t₀)) := by rfl

/-- `dampedTransportWitness c₀ μ t₀` is a classical compactly enclosed `C^1_b` slab solution of
`∂_t u + c₀ ∂_x u = -μ u` in `univ` on `[t₀, t₁]` (`t₀ ≤ t₁`) with initial data `sin x`. -/
theorem isCompactlyEnclosedDiagSolOn_dampedTransportWitness (c₀ μ t₀ : ℝ) {t₁ : ℝ}
    (ht₀₁ : t₀ ≤ t₁) : IsCompactlyEnclosedDiagSolOn univ (fun _ _ _ _ ↦ c₀)
      (fun _ _ w i ↦ -μ * w i) (fun x _ ↦ sin x) t₀ t₁ (dampedTransportWitness c₀ μ t₀) := by
  have hu_smooth : ContDiff ℝ 1 (uncurry (dampedTransportWitness c₀ μ t₀)) :=
    contDiff_pi.mpr fun _ ↦ by
      change ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ Real.exp (-μ * (p.1 - t₀)) * sin (p.2 - c₀ * (p.1 - t₀)))
      fun_prop
  have hdt (t x : ℝ) (i : Fin 1) : HasDerivAt (fun τ ↦ dampedTransportWitness c₀ μ t₀ τ x i)
      ((-μ * Real.exp (-μ * (t - t₀))) * sin (x - c₀ * (t - t₀)) +
        Real.exp (-μ * (t - t₀)) * (cos (x - c₀ * (t - t₀)) * (-c₀))) t := by
    have h1 : HasDerivAt (fun τ ↦ -μ * (τ - t₀)) (-μ) t := by
      simpa using ((hasDerivAt_id' t).sub_const t₀).const_mul (-μ)
    have h2 : HasDerivAt (fun τ ↦ x - c₀ * (τ - t₀)) (-c₀) t := by
      simpa using (((hasDerivAt_id' t).sub_const t₀).const_mul c₀).const_sub x
    have hmul := h1.exp.mul h2.sin
    change HasDerivAt (fun τ ↦ dampedTransportWitness c₀ μ t₀ τ x i) _ t at hmul
    simpa only [mul_comm (Real.exp _) (-μ)] using hmul
  have hdx (t x : ℝ) (i : Fin 1) : HasDerivAt (fun y ↦ dampedTransportWitness c₀ μ t₀ t y i)
      (Real.exp (-μ * (t - t₀)) * cos (x - c₀ * (t - t₀))) x := by
    simpa only [dampedTransportWitness_apply, mul_one] using
      (((hasDerivAt_id' x).sub_const (c₀ * (t - t₀))).sin.const_mul (Real.exp (-μ * (t - t₀))))
  have hexp_le (t : ℝ) (ht : t ∈ Icc t₀ t₁) :
      Real.exp (-μ * (t - t₀)) ≤ Real.exp (|μ| * (t₁ - t₀)) := by
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) (abs_nonneg μ)
  have hsol : IsClassicalDiagSolOn univ (fun _ _ _ _ ↦ c₀) (fun _ _ w i ↦ -μ * w i)
      (fun x _ ↦ sin x) t₀ t₁ (dampedTransportWitness c₀ μ t₀) :=
    ⟨ht₀₁, hu_smooth.contDiffOn, fun _ _ _ ↦ mem_univ _, fun x ↦ by ext i; simp,
      fun t _ x i ↦ ⟨_, _, (hdt t x i).hasDerivWithinAt, hdx t x i, by
        simp only [dampedTransportWitness_apply]; ring⟩⟩
  set E : ℝ := Real.exp (|μ| * (t₁ - t₀)); set M : ℝ := (1 + |μ| + |c₀|) * E
  have hM0 : 0 ≤ M := by positivity
  have hEM : E * 1 ≤ M := by nlinarith [Real.exp_pos (|μ| * (t₁ - t₀)), abs_nonneg μ, abs_nonneg c₀]
  refine ⟨hsol, ⟨ht₀₁, hu_smooth.contDiffOn, M, hM0, fun t ht x i ↦ ⟨?_, ?_, ?_⟩⟩,
    closedBall 0 E, isCompact_closedBall 0 E, subset_univ _, fun t ht x ↦ ?_⟩
  · rw [dampedTransportWitness_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul (hexp_le t ht) (abs_sin_le_one _) (abs_nonneg _) (Real.exp_pos _).le).trans
      hEM
  · rcases eq_or_lt_of_le ht₀₁ with rfl | hlt
    · obtain rfl : t = t₀ := le_antisymm ht.2 ht.1; rwa [derivWithin_Icc_self, abs_zero]
    · rw [((hdt t x i).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hlt t ht)]
      refine (abs_add_le _ _).trans ?_; simp only [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
      have hE := hexp_le t ht
      calc |μ| * Real.exp (-μ * (t - t₀)) * |sin (x - c₀ * (t - t₀))| +
            Real.exp (-μ * (t - t₀)) * (|cos (x - c₀ * (t - t₀))| * |c₀|)
        _ ≤ |μ| * E * 1 + E * (1 * |c₀|) := by gcongr; exacts [abs_sin_le_one _, abs_cos_le_one _]
        _ ≤ M := by nlinarith [Real.exp_pos (|μ| * (t₁ - t₀))]
  · rw [(hdx t x i).deriv, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul (hexp_le t ht) (abs_cos_le_one _) (abs_nonneg _) (Real.exp_pos _).le).trans
      hEM
  · rw [mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, dampedTransportWitness_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul (hexp_le t ht) (abs_sin_le_one _) (abs_nonneg _)
      (Real.exp_pos _).le).trans_eq (mul_one E)

/-- Stationary scalar wave profile `(t, x) ↦ sin x` (`Fin 1 → ℝ`). -/
def stationarySinField : ℝ → ℝ → (Fin 1 → ℝ) := fun _ x _ ↦ sin x

/-- Defining equation for `stationarySinField`. -/
theorem stationarySinField_def : stationarySinField = fun (_ x : ℝ) (_ : Fin 1) ↦ sin x := by rfl

@[simp, grind =] theorem stationarySinField_apply (t x : ℝ) (i : Fin 1) :
    stationarySinField t x i = sin x := by rfl

/-- Non-solution separation: on `[t₀, t₁]` (`t₀ < t₁`), `stationarySinField` fails to solve
`∂_t u + c₀ ∂_x u = -μ u` whenever `c₀ ≠ 0` or `μ ≠ 0`. -/
theorem not_isClassicalDiagSolOn_stationarySinField {c₀ μ t₀ t₁ : ℝ} (ht₀₁ : t₀ < t₁)
    (hpar : c₀ ≠ 0 ∨ μ ≠ 0) : ¬ IsClassicalDiagSolOn univ (fun _ _ _ _ ↦ c₀)
      (fun _ _ w i ↦ -μ * w i) (fun x _ ↦ sin x) t₀ t₁ stationarySinField := by
  intro hu
  have hpde (x : ℝ) : c₀ * cos x = -μ * sin x := by
    have h := hu.pde_of_lt ht₀₁ (left_mem_Icc.mpr ht₀₁.le) x 0
    have hdt : derivWithin (fun _ : ℝ ↦ sin x) (Icc t₀ t₁) t₀ = 0 :=
      (hasDerivWithinAt_const t₀ (Icc t₀ t₁) (sin x)).derivWithin
        (uniqueDiffOn_Icc ht₀₁ t₀ (left_mem_Icc.mpr ht₀₁.le))
    simpa only [stationarySinField_apply, hdt, Real.deriv_sin, zero_add] using h
  have hpi := hpde (Real.pi / 2)
  rw [cos_pi_div_two, sin_pi_div_two, mul_zero, mul_one, eq_neg_iff_add_eq_zero, zero_add] at hpi
  exact hpar.elim (· (by simpa using hpde 0)) (· hpi)
end Witnesses
end DiagonalHyperbolic
