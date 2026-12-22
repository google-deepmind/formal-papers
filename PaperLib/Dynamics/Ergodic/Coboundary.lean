module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Measurable Additive Coboundaries and Anosov's Integral Vanishing Lemma

This module develops measurable additive coboundaries for dynamical systems on measure spaces,
proves Anosov's $L^1$ integral-vanishing theorem on finite measure spaces via complex exponential
dominated convergence and Hahn–Banach duality, specializes the theorem to circle rotations on
`AddCircle p`, and provides `[Nontrivial]` separation witnesses alongside an infinite-measure
sharpness counterexample on `(ℤ, Measure.count)`.

## Main declarations

- `MeasureTheory.IsAdditiveCoboundary`, `MeasureTheory.isAdditiveCoboundary_def`,
  `MeasureTheory.isAdditiveCoboundary_iff`: measurable additive coboundaries
  `ψ x - ψ (T x) = φ x` a.e. with `AEStronglyMeasurable ψ μ`, together with `AEMeasurable`,
  `Measurable`, and `StronglyMeasurable` characterizations, closure under `+`, `-`, scalar
  multiplication, Birkhoff sums along iterates, and pullback under almost-everywhere
  semiconjugacies.
- `MeasureTheory.integral_eq_zero_of_ae_sub_comp`,
  `MeasureTheory.integral_eq_zero_of_ae_sub_comp_of_aemeasurable`,
  `MeasureTheory.integral_eq_zero_of_ae_comp_sub`,
  `MeasureTheory.IsAdditiveCoboundary.integral_eq_zero`,
  `MeasureTheory.integral_eq_of_isAdditiveCoboundary_sub`: Anosov's $L^1$ integral-vanishing
  theorem for measure-preserving transformations on finite measure spaces with values in any real
  normed space (in particular `[RCLike 𝕜]`).
- `MeasureTheory.integral_eq_zero_of_ae_sub_add`,
  `MeasureTheory.integral_eq_zero_of_ae_sub_add_left`, `AddCircle.integral_eq_zero_of_ae_sub_add`,
  `AddCircle.integral_eq_zero_of_ae_sub_add_of_aemeasurable`,
  `AddCircle.integral_eq_zero_of_isAdditiveCoboundary`: specializations to finite right/left
  invariant measures on additive groups and to rotations on `AddCircle p`.
- `MeasureTheory.exists_nontrivial_isAdditiveCoboundary`,
  `MeasureTheory.exists_nontrivial_not_isAdditiveCoboundary`,
  `MeasureTheory.exists_sigmaFinite_isAdditiveCoboundary_integral_ne_zero`: `[Nontrivial]`
  positive/negative witnesses on `AddCircle (1 : ℝ)` and the sharp $\sigma$-finite
  infinite-measure counterexample on `(ℤ, Measure.count)`.

## References

* Mark Mordechai Etkind, Nir Lev, *Functions tiling simultaneously with two arithmetic
  progressions*, arXiv:2211.16058 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology

namespace MeasureTheory

/-! ### 1. Measurable additive coboundaries and structural API -/

section CoboundaryDefs

variable {X G : Type*} [MeasurableSpace X] [TopologicalSpace G] [AddCommGroup G]

/-- An observable `φ : X → G` is a **measurable additive coboundary** for `T : X → X` with respect
to `μ : Measure X` if there exists a `μ`-almost everywhere strongly measurable transfer function
`ψ : X → G` satisfying `ψ x - ψ (T x) = φ x` for `μ`-almost every `x : X`. -/
def IsAdditiveCoboundary (T : X → X) (μ : Measure X) (φ : X → G) : Prop :=
  ∃ ψ : X → G, AEStronglyMeasurable ψ μ ∧ (fun x ↦ ψ x - ψ (T x)) =ᵐ[μ] φ

/-- Definitional equality unfolding `MeasureTheory.IsAdditiveCoboundary`. -/
lemma isAdditiveCoboundary_def (T : X → X) (μ : Measure X) (φ : X → G) :
    IsAdditiveCoboundary T μ φ =
      ∃ ψ : X → G, AEStronglyMeasurable ψ μ ∧ (fun x ↦ ψ x - ψ (T x)) =ᵐ[μ] φ :=
  rfl

/-- Logical characterization of `MeasureTheory.IsAdditiveCoboundary`. -/
@[simp, grind =]
lemma isAdditiveCoboundary_iff {T : X → X} {μ : Measure X} {φ : X → G} :
    IsAdditiveCoboundary T μ φ ↔
      ∃ ψ : X → G, AEStronglyMeasurable ψ μ ∧ (fun x ↦ ψ x - ψ (T x)) =ᵐ[μ] φ :=
  Iff.rfl

/-- `IsAdditiveCoboundary` is invariant under `μ`-almost everywhere equality of the observable. -/
theorem IsAdditiveCoboundary.congr_ae {T : X → X} {μ : Measure X} {φ₁ φ₂ : X → G}
    (h : IsAdditiveCoboundary T μ φ₁) (hφ : φ₁ =ᵐ[μ] φ₂) : IsAdditiveCoboundary T μ φ₂ :=
  let ⟨ψ, hψ, heq⟩ := h
  ⟨ψ, hψ, heq.trans hφ⟩

/-- Congruence lemma for `IsAdditiveCoboundary` under `μ`-almost everywhere equality. -/
theorem isAdditiveCoboundary_congr_ae {T : X → X} {μ : Measure X} {φ₁ φ₂ : X → G}
    (hφ : φ₁ =ᵐ[μ] φ₂) : IsAdditiveCoboundary T μ φ₁ ↔ IsAdditiveCoboundary T μ φ₂ :=
  ⟨fun h ↦ h.congr_ae hφ, fun h ↦ h.congr_ae hφ.symm⟩

/-- Every difference `ψ - ψ ∘ T` of an a.e. strongly measurable function is an additive
coboundary. -/
theorem isAdditiveCoboundary_sub_comp_of_aestronglyMeasurable (T : X → X) (μ : Measure X)
    {ψ : X → G} (hψ : AEStronglyMeasurable ψ μ) :
    IsAdditiveCoboundary T μ (fun x ↦ ψ x - ψ (T x)) :=
  ⟨ψ, hψ, EventuallyEq.rfl⟩

/-- The zero observable is an additive coboundary for every map and measure. -/
theorem isAdditiveCoboundary_zero (T : X → X) (μ : Measure X) :
    IsAdditiveCoboundary T μ (0 : X → G) :=
  ⟨0, aestronglyMeasurable_zero, EventuallyEq.of_eq (funext fun _ ↦ sub_self 0)⟩

/-- Any observable equal to `0` almost everywhere is an additive coboundary. -/
theorem isAdditiveCoboundary_of_ae_eq_zero {T : X → X} {μ : Measure X} {φ : X → G}
    (hφ : φ =ᵐ[μ] 0) : IsAdditiveCoboundary T μ φ :=
  (isAdditiveCoboundary_zero T μ).congr_ae hφ.symm

/-- Every observable is an additive coboundary with respect to the zero measure. -/
theorem isAdditiveCoboundary_zero_measure (T : X → X) (φ : X → G) :
    IsAdditiveCoboundary T (0 : Measure X) φ :=
  ⟨0, aestronglyMeasurable_zero_measure _, ae_zero (α := X) ▸ eventually_bot⟩

/-- For the identity map `id`, `φ` is an additive coboundary if and only if `φ =ᵐ[μ] 0`. -/
theorem isAdditiveCoboundary_id_iff {μ : Measure X} {φ : X → G} :
    IsAdditiveCoboundary id μ φ ↔ φ =ᵐ[μ] 0 := by
  refine ⟨fun ⟨ψ, _, heq⟩ ↦ ?_, isAdditiveCoboundary_of_ae_eq_zero⟩
  refine heq.symm.trans (EventuallyEq.of_eq (funext fun x ↦ ?_))
  simp

/-- When `G` is second-countable, pseudometrizable, and Borel measurable, an `AEMeasurable`
witness `ψ` with `ψ - ψ ∘ T =ᵐ[μ] φ` yields `IsAdditiveCoboundary T μ φ`. -/
theorem isAdditiveCoboundary_of_aemeasurable [MeasurableSpace G] [PseudoMetrizableSpace G]
    [BorelSpace G] [SecondCountableTopology G] {T : X → X} {μ : Measure X} {φ ψ : X → G}
    (hψ : AEMeasurable ψ μ) (heq : (fun x ↦ ψ x - ψ (T x)) =ᵐ[μ] φ) :
    IsAdditiveCoboundary T μ φ :=
  ⟨ψ, aestronglyMeasurable_iff_aemeasurable.mpr hψ, heq⟩

/-- Characterization of `IsAdditiveCoboundary` via `AEMeasurable` transfer functions when `G` is
second-countable, pseudometrizable, and Borel measurable. -/
theorem isAdditiveCoboundary_iff_exists_aemeasurable [MeasurableSpace G]
    [PseudoMetrizableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {T : X → X} {μ : Measure X} {φ : X → G} :
    IsAdditiveCoboundary T μ φ ↔
      ∃ ψ : X → G, AEMeasurable ψ μ ∧ (fun x ↦ ψ x - ψ (T x)) =ᵐ[μ] φ :=
  ⟨fun ⟨ψ, hψ, heq⟩ ↦ ⟨ψ, hψ.aemeasurable, heq⟩,
    fun ⟨_, hψ, heq⟩ ↦ isAdditiveCoboundary_of_aemeasurable hψ heq⟩

/-- A measurable witness `ψ` with `ψ - ψ ∘ T =ᵐ[μ] φ` yields `IsAdditiveCoboundary T μ φ` when `G`
is second-countable, pseudometrizable, and Borel measurable. -/
theorem isAdditiveCoboundary_of_measurable [MeasurableSpace G] [PseudoMetrizableSpace G]
    [BorelSpace G] [SecondCountableTopology G] {T : X → X} {μ : Measure X} {φ ψ : X → G}
    (hψ : Measurable ψ) (heq : (fun x ↦ ψ x - ψ (T x)) =ᵐ[μ] φ) :
    IsAdditiveCoboundary T μ φ :=
  isAdditiveCoboundary_of_aemeasurable hψ.aemeasurable heq

/-- For a quasi-measure-preserving transformation `T`, an additive coboundary admits a genuinely
`StronglyMeasurable` transfer function. -/
theorem QuasiMeasurePreserving.isAdditiveCoboundary_iff_exists_stronglyMeasurable
    {T : X → X} {μ : Measure X} (hT : QuasiMeasurePreserving T μ μ) {φ : X → G} :
    IsAdditiveCoboundary T μ φ ↔
      ∃ ψ : X → G, StronglyMeasurable ψ ∧ (fun x ↦ ψ x - ψ (T x)) =ᵐ[μ] φ := by
  refine ⟨fun ⟨ψ, hψ, heq⟩ ↦ ?_, fun ⟨ψ, hψ, heq⟩ ↦ ⟨ψ, hψ.aestronglyMeasurable, heq⟩⟩
  refine ⟨hψ.mk ψ, hψ.stronglyMeasurable_mk, ?_⟩
  have hcomp : ψ ∘ T =ᵐ[μ] hψ.mk ψ ∘ T := hT.ae_eq_comp hψ.ae_eq_mk
  filter_upwards [hψ.ae_eq_mk, hcomp, heq] with x hx1 hx2 hx3
  dsimp only [Function.comp_apply] at hx2
  rw [← hx1, ← hx2, hx3]

/-- For a quasi-measure-preserving transformation `T` and second-countable pseudometrizable
Borel group `G`, an additive coboundary admits a genuinely `Measurable` transfer function. -/
theorem QuasiMeasurePreserving.isAdditiveCoboundary_iff_exists_measurable
    [MeasurableSpace G] [PseudoMetrizableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {T : X → X} {μ : Measure X} (hT : QuasiMeasurePreserving T μ μ) {φ : X → G} :
    IsAdditiveCoboundary T μ φ ↔
      ∃ ψ : X → G, Measurable ψ ∧ (fun x ↦ ψ x - ψ (T x)) =ᵐ[μ] φ := by
  rw [hT.isAdditiveCoboundary_iff_exists_stronglyMeasurable]
  exact ⟨fun ⟨ψ, hψ, heq⟩ ↦ ⟨ψ, hψ.measurable, heq⟩,
    fun ⟨ψ, hψ, heq⟩ ↦ ⟨ψ, stronglyMeasurable_iff_measurable.mpr hψ, heq⟩⟩

/-- Negation preserves measurable additive coboundaries when negation on `G` is continuous. -/
theorem IsAdditiveCoboundary.neg [ContinuousNeg G] {T : X → X} {μ : Measure X} {φ : X → G}
    (h : IsAdditiveCoboundary T μ φ) : IsAdditiveCoboundary T μ (-φ) := by
  obtain ⟨ψ, hψ, heq⟩ := h
  refine ⟨-ψ, hψ.neg, ?_⟩
  filter_upwards [heq] with x hx
  simp only [Pi.neg_apply, ← hx]
  abel

/-- An observable `φ` is an additive coboundary if and only if `-φ` is. -/
theorem isAdditiveCoboundary_neg_iff [ContinuousNeg G] {T : X → X} {μ : Measure X} {φ : X → G} :
    IsAdditiveCoboundary T μ (-φ) ↔ IsAdditiveCoboundary T μ φ :=
  ⟨fun h ↦ neg_neg φ ▸ h.neg, IsAdditiveCoboundary.neg⟩

/-- Characterization of `IsAdditiveCoboundary` in terms of `ψ (T x) - ψ x = φ x` a.e. -/
theorem isAdditiveCoboundary_iff_exists_comp_sub [ContinuousNeg G] {T : X → X} {μ : Measure X}
    {φ : X → G} :
    IsAdditiveCoboundary T μ φ ↔
      ∃ ψ : X → G, AEStronglyMeasurable ψ μ ∧ (fun x ↦ ψ (T x) - ψ x) =ᵐ[μ] φ := by
  constructor
  · rintro ⟨ψ, hψ, heq⟩
    refine ⟨-ψ, hψ.neg, ?_⟩
    filter_upwards [heq] with x hx
    rw [Pi.neg_apply, Pi.neg_apply, ← hx]
    abel
  · rintro ⟨ψ, hψ, heq⟩
    refine ⟨-ψ, hψ.neg, ?_⟩
    filter_upwards [heq] with x hx
    rw [Pi.neg_apply, Pi.neg_apply, ← hx]
    abel

/-- Addition preserves measurable additive coboundaries when addition on `G` is continuous. -/
theorem IsAdditiveCoboundary.add [ContinuousAdd G] {T : X → X} {μ : Measure X} {φ₁ φ₂ : X → G}
    (h₁ : IsAdditiveCoboundary T μ φ₁) (h₂ : IsAdditiveCoboundary T μ φ₂) :
    IsAdditiveCoboundary T μ (φ₁ + φ₂) := by
  obtain ⟨ψ₁, hψ₁, heq₁⟩ := h₁
  obtain ⟨ψ₂, hψ₂, heq₂⟩ := h₂
  refine ⟨ψ₁ + ψ₂, hψ₁.add hψ₂, ?_⟩
  filter_upwards [heq₁, heq₂] with x hx₁ hx₂
  simp only [Pi.add_apply, ← hx₁, ← hx₂]
  abel

/-- Subtraction preserves measurable additive coboundaries in a topological additive group. -/
theorem IsAdditiveCoboundary.sub [IsTopologicalAddGroup G] {T : X → X} {μ : Measure X}
    {φ₁ φ₂ : X → G} (h₁ : IsAdditiveCoboundary T μ φ₁) (h₂ : IsAdditiveCoboundary T μ φ₂) :
    IsAdditiveCoboundary T μ (φ₁ - φ₂) := by
  obtain ⟨ψ₁, hψ₁, heq₁⟩ := h₁
  obtain ⟨ψ₂, hψ₂, heq₂⟩ := h₂
  refine ⟨ψ₁ - ψ₂, hψ₁.sub hψ₂, ?_⟩
  filter_upwards [heq₁, heq₂] with x hx₁ hx₂
  simp only [Pi.sub_apply, ← hx₁, ← hx₂]
  abel

/-- Constant scalar multiplication preserves measurable additive coboundaries. -/
theorem IsAdditiveCoboundary.smul {R : Type*} [DistribSMul R G]
    [ContinuousConstSMul R G] {T : X → X} {μ : Measure X} {φ : X → G} (c : R)
    (h : IsAdditiveCoboundary T μ φ) : IsAdditiveCoboundary T μ (c • φ) := by
  obtain ⟨ψ, hψ, heq⟩ := h
  refine ⟨c • ψ, hψ.const_smul c, ?_⟩
  filter_upwards [heq] with x hx
  simp only [Pi.smul_apply, ← hx, smul_sub]

/-- Natural-number scalar multiples of measurable additive coboundaries are coboundaries. -/
theorem IsAdditiveCoboundary.nsmul [ContinuousAdd G] {T : X → X} {μ : Measure X} {φ : X → G}
    (n : ℕ) (h : IsAdditiveCoboundary T μ φ) : IsAdditiveCoboundary T μ (n • φ) := by
  induction n with
  | zero => simpa only [zero_nsmul] using isAdditiveCoboundary_zero T μ
  | succ n ih => simpa only [succ_nsmul] using ih.add h

/-- Integer scalar multiples of measurable additive coboundaries are coboundaries. -/
theorem IsAdditiveCoboundary.zsmul [IsTopologicalAddGroup G] {T : X → X} {μ : Measure X}
    {φ : X → G} (k : ℤ) (h : IsAdditiveCoboundary T μ φ) : IsAdditiveCoboundary T μ (k • φ) := by
  cases k with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, natCast_zsmul] using h.nsmul n
  | negSucc n => simpa only [negSucc_zsmul] using (h.nsmul (n + 1)).neg

/-- If `T` is quasi-measure-preserving and `φ` is an additive coboundary for `T`, then for every
`n : ℕ` the `n`-step Birkhoff sum `x ↦ ∑ k ∈ Finset.range n, φ (T^[k] x)` is an additive
coboundary for `T^[n]`. -/
theorem QuasiMeasurePreserving.isAdditiveCoboundary_birkhoffSum {T : X → X} {μ : Measure X}
    (hT : QuasiMeasurePreserving T μ μ) {φ : X → G} (h : IsAdditiveCoboundary T μ φ) (n : ℕ) :
    IsAdditiveCoboundary (T^[n]) μ (fun x ↦ ∑ k ∈ Finset.range n, φ (T^[k] x)) := by
  obtain ⟨ψ, hψ, heq⟩ := h
  refine ⟨ψ, hψ, ?_⟩
  have hstep : ∀ k : ℕ, ∀ᵐ x ∂μ, ψ (T^[k] x) - ψ (T^[k + 1] x) = φ (T^[k] x) := by
    intro k
    have hk : QuasiMeasurePreserving (T^[k]) μ μ := by
      induction k with
      | zero => simpa using QuasiMeasurePreserving.id μ
      | succ k ih => simpa only [iterate_succ'] using hT.comp ih
    filter_upwards [hk.ae_eq_comp heq] with x hx
    simpa only [Function.comp_apply, iterate_succ_apply'] using hx
  have hall : ∀ᵐ x ∂μ, ∀ k ∈ Finset.range n, ψ (T^[k] x) - ψ (T^[k + 1] x) = φ (T^[k] x) :=
    (ae_all_iff.mpr hstep).mono fun x hx k _ ↦ hx k
  filter_upwards [hall] with x hx
  calc
    ψ x - ψ (T^[n] x) = ψ (T^[0] x) - ψ (T^[n] x) := by simp
    _ = ∑ k ∈ Finset.range n, (ψ (T^[k] x) - ψ (T^[k + 1] x)) := by
      symm
      exact Finset.sum_range_sub' (fun k ↦ ψ (T^[k] x)) n
    _ = ∑ k ∈ Finset.range n, φ (T^[k] x) := Finset.sum_congr rfl hx

/-- Pullback of an additive coboundary under a quasi-measure-preserving almost-everywhere
semiconjugacy `S ∘ π =ᵐ[μ] π ∘ T`. -/
theorem QuasiMeasurePreserving.isAdditiveCoboundary_comp_of_ae_semiconj {Y : Type*}
    [MeasurableSpace Y] {T : X → X} {S : Y → Y} {π : X → Y} {μ : Measure X} {ν : Measure Y}
    (hπ : QuasiMeasurePreserving π μ ν) (hsemi : S ∘ π =ᵐ[μ] π ∘ T) {φ : Y → G}
    (h : IsAdditiveCoboundary S ν φ) : IsAdditiveCoboundary T μ (φ ∘ π) := by
  obtain ⟨ψ, hψ, heq⟩ := h
  refine ⟨ψ ∘ π, hψ.comp_quasiMeasurePreserving hπ, ?_⟩
  filter_upwards [hπ.ae_eq_comp heq, hsemi] with x hx1 hx2
  dsimp only [Function.comp_apply] at hx1 hx2 ⊢
  rw [← hx1, hx2]

end CoboundaryDefs

/-! ### 2. Anosov's $L^1$ integral-vanishing theorem -/

section AnosovIntegralVanishing

/-- Real-valued core of Anosov's theorem: if `(X, μ)` is a finite measure space, `T` is
`μ`-preserving, `φ ∈ L¹(μ)`, and `ψ x - ψ (T x) = φ x` a.e. for an a.e. strongly measurable
`ψ : X → ℝ`, then `∫ x, φ x ∂μ = 0`. -/
private lemma integral_eq_zero_of_ae_sub_comp_real {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {φ ψ : X → ℝ} (hφ : Integrable φ μ) (hψ : AEStronglyMeasurable ψ μ)
    (h_eq : ∀ᵐ x ∂μ, ψ x - ψ (T x) = φ x) : ∫ x, φ x ∂μ = 0 := by
  let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ inv_pos.mpr (by positivity)
  have ht_tendsto : Tendsto t atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let F : ℝ → X → ℂ := fun r x ↦ Complex.exp (Complex.I * (r : ℂ) * (ψ x : ℂ))
  have hF_meas : ∀ r : ℝ, AEStronglyMeasurable (F r) μ := by
    intro r
    have hcont : Continuous (fun y : ℝ ↦ Complex.exp (Complex.I * (r : ℂ) * (y : ℂ))) :=
      Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal))
    exact hcont.comp_aestronglyMeasurable hψ
  have hF_int : ∀ r : ℝ, Integrable (F r) μ := by
    intro r
    refine Integrable.of_bound (hF_meas r) 1 (Eventually.of_forall fun x ↦ ?_)
    have hexp : F r x = Complex.exp (Complex.I * ((r * ψ x : ℝ) : ℂ)) := by
      dsimp only [F]
      push_cast
      ring_nf
    rw [hexp, Complex.norm_exp_I_mul_ofReal]
  have hF_comp_int : ∀ r : ℝ, ∫ x, F r (T x) ∂μ = ∫ x, F r x ∂μ := by
    intro r
    have hmeas_map : AEStronglyMeasurable (F r) (Measure.map T μ) := by
      rw [hT.map_eq]
      exact hF_meas r
    calc
      ∫ x, F r (T x) ∂μ = ∫ y, F r y ∂Measure.map T μ :=
        (integral_map hT.measurable.aemeasurable hmeas_map).symm
      _ = ∫ x, F r x ∂μ := by rw [hT.map_eq]
  let g : ℕ → X → ℂ := fun n x ↦
    F (t n) (T x) *
      ((Complex.exp (Complex.I * (t n : ℂ) * (φ x : ℂ)) - 1) / (Complex.I * (t n : ℂ)))
  have hg_meas : ∀ n : ℕ, AEStronglyMeasurable (g n) μ := by
    intro n
    have h1 : AEStronglyMeasurable (fun x ↦ F (t n) (T x)) μ :=
      (hF_meas (t n)).comp_quasiMeasurePreserving hT.quasiMeasurePreserving
    have hcont2 : Continuous (fun y : ℝ ↦
        (Complex.exp (Complex.I * (t n : ℂ) * (y : ℂ)) - 1) / (Complex.I * (t n : ℂ))) := by
      refine Continuous.div_const ?_ _
      exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub
        continuous_const
    exact h1.mul (hcont2.comp_aestronglyMeasurable hφ.aestronglyMeasurable)
  have hg_bound : ∀ n : ℕ, ∀ᵐ x ∂μ, ‖g n x‖ ≤ ‖φ x‖ := by
    intro n
    refine Eventually.of_forall fun x ↦ ?_
    have hF_norm : ‖F (t n) (T x)‖ = 1 := by
      have hexp : F (t n) (T x) = Complex.exp (Complex.I * ((t n * ψ (T x) : ℝ) : ℂ)) := by
        dsimp only [F]
        push_cast
        ring_nf
      rw [hexp, Complex.norm_exp_I_mul_ofReal]
    have hnum_norm : ‖Complex.exp (Complex.I * (t n : ℂ) * (φ x : ℂ)) - 1‖ ≤ t n * ‖φ x‖ := by
      have hexp : Complex.exp (Complex.I * (t n : ℂ) * (φ x : ℂ)) =
          Complex.exp (Complex.I * ((t n * φ x : ℝ) : ℂ)) := by
        push_cast
        ring_nf
      rw [hexp]
      calc
        ‖Complex.exp (Complex.I * ((t n * φ x : ℝ) : ℂ)) - 1‖
          ≤ ‖t n * φ x‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
        _ = t n * ‖φ x‖ := by rw [norm_mul, Real.norm_of_nonneg (ht_pos n).le]
    have hden_norm : ‖Complex.I * (t n : ℂ)‖ = t n := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (ht_pos n).le]
    dsimp only [g]
    rw [norm_mul, hF_norm, one_mul, norm_div, hden_norm]
    exact (div_le_iff₀ (ht_pos n)).mpr (by simpa only [mul_comm] using hnum_norm)
  have hg_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ g n x) atTop (𝓝 ((φ x : ℝ) : ℂ)) := by
    refine Eventually.of_forall fun x ↦ ?_
    have hF_lim : Tendsto (fun n ↦ F (t n) (T x)) atTop (𝓝 (1 : ℂ)) := by
      have harg : Tendsto (fun n ↦ Complex.I * (t n : ℂ) * (ψ (T x) : ℂ)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun n ↦ (t n : ℂ)) atTop (𝓝 0) :=
          (Complex.continuous_ofReal.tendsto 0).comp ht_tendsto
        simpa using (tendsto_const_nhds.mul h0).mul tendsto_const_nhds
      simpa only [F, Function.comp_def, Complex.exp_zero] using
        (Complex.continuous_exp.tendsto 0).comp harg
    have hdiff_lim : Tendsto (fun n ↦
        (Complex.exp (Complex.I * (t n : ℂ) * (φ x : ℂ)) - 1) / (Complex.I * (t n : ℂ)))
        atTop (𝓝 (φ x : ℂ)) := by
      have hderiv : HasDerivAt (fun z : ℂ ↦ Complex.exp (z * (φ x : ℂ))) (φ x : ℂ) 0 := by
        have hmul : HasDerivAt (fun z : ℂ ↦ z * (φ x : ℂ)) (φ x : ℂ) 0 := by
          simpa using (hasDerivAt_id (0 : ℂ)).mul_const (φ x : ℂ)
        simpa only [Function.comp_def, zero_mul, Complex.exp_zero, one_mul] using
          (Complex.hasDerivAt_exp (0 * (φ x : ℂ))).comp 0 hmul
      have hslope := hderiv.tendsto_slope_zero
      have hslope' : Tendsto (fun z : ℂ ↦ (Complex.exp (z * (φ x : ℂ)) - 1) / z)
          (𝓝[≠] 0) (𝓝 (φ x : ℂ)) := by
        refine hslope.congr (fun z ↦ ?_)
        simp only [zero_add, zero_mul, Complex.exp_zero, smul_eq_mul, div_eq_inv_mul]
      have hz : Tendsto (fun n ↦ Complex.I * (t n : ℂ)) atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun n ↦ ?_)
        · have h0 : Tendsto (fun n ↦ (t n : ℂ)) atTop (𝓝 0) :=
            (Complex.continuous_ofReal.tendsto 0).comp ht_tendsto
          simpa using tendsto_const_nhds.mul h0
        · simp only [mem_compl_iff, mem_singleton_iff, mul_eq_zero, Complex.I_ne_zero,
            Complex.ofReal_eq_zero, false_or]
          exact (ht_pos n).ne'
      refine (hslope'.comp hz).congr fun n ↦ ?_
      simp only [Function.comp_apply, mul_assoc]
    simpa only [one_mul] using hF_lim.mul hdiff_lim
  have hg_int_zero : ∀ n : ℕ, ∫ x, g n x ∂μ = 0 := by
    intro n
    have hae : g n =ᵐ[μ] fun x ↦ (Complex.I * (t n : ℂ))⁻¹ * (F (t n) x - F (t n) (T x)) := by
      filter_upwards [h_eq] with x hx
      dsimp only [g, F]
      have hexp_mul : Complex.exp (Complex.I * (t n : ℂ) * (ψ (T x) : ℂ)) *
          Complex.exp (Complex.I * (t n : ℂ) * (φ x : ℂ)) =
          Complex.exp (Complex.I * (t n : ℂ) * (ψ x : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        rw [← hx]
        push_cast
        ring
      rw [div_eq_inv_mul, mul_left_comm, mul_sub, mul_one, hexp_mul]
    have hF_comp_intble : Integrable (fun x ↦ F (t n) (T x)) μ :=
      (hT.map_eq.symm ▸ hF_int (t n)).comp_measurable hT.measurable
    rw [integral_congr_ae hae, integral_const_mul,
      integral_sub (hF_int (t n)) hF_comp_intble,
      hF_comp_int (t n), sub_self, mul_zero]
  have hlim := tendsto_integral_of_dominated_convergence (fun x ↦ ‖φ x‖)
    hg_meas hφ.norm hg_bound hg_lim
  have hconst : Tendsto (fun n ↦ ∫ x, g n x ∂μ) atTop (𝓝 (0 : ℂ)) := by
    simpa only [hg_int_zero] using (tendsto_const_nhds (x := (0 : ℂ)))
  have hc_zero : ∫ x, (φ x : ℂ) ∂μ = 0 := tendsto_nhds_unique hlim hconst
  have hofReal : ((∫ x, φ x ∂μ : ℝ) : ℂ) = 0 := by
    change Complex.ofRealCLM (∫ x, φ x ∂μ) = 0
    rw [← Complex.ofRealCLM.integral_comp_comm hφ]
    exact hc_zero
  exact Complex.ofReal_eq_zero.mp hofReal

/-- **Anosov's $L^1$ Integral-Vanishing Theorem**: if `T : X → X` preserves a finite measure `μ`
on `X`, `φ : X → E` is `μ`-integrable with values in a real normed space `E`, and there exists a
`μ`-a.e. strongly measurable function `ψ : X → E` satisfying `ψ x - ψ (T x) = φ x` for `μ`-a.e.
`x`, then `∫ x, φ x ∂μ = 0`. -/
theorem integral_eq_zero_of_ae_sub_comp {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} [IsFiniteMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) {φ ψ : X → E} (hφ : Integrable φ μ)
    (hψ : AEStronglyMeasurable ψ μ) (h_eq : ∀ᵐ x ∂μ, ψ x - ψ (T x) = φ x) :
    ∫ x, φ x ∂μ = 0 := by
  by_cases hE : CompleteSpace E
  · obtain ⟨ℓ, _, hℓ_val⟩ := exists_dual_vector'' ℝ (∫ x, φ x ∂μ)
    have hℓ_zero : ℓ (∫ x, φ x ∂μ) = 0 := by
      rw [← ℓ.integral_comp_comm hφ]
      refine integral_eq_zero_of_ae_sub_comp_real hT (ℓ.integrable_comp hφ)
        (ℓ.continuous.comp_aestronglyMeasurable hψ) ?_
      filter_upwards [h_eq] with x hx
      rw [← ℓ.map_sub, hx]
    rw [hℓ_zero] at hℓ_val
    exact norm_eq_zero.mp hℓ_val.symm
  · exact integral_of_not_completeSpace hE

/-- Variant of Anosov's $L^1$ integral-vanishing theorem accepting an `AEMeasurable` transfer
function `ψ : X → E` when `E` is second-countable and Borel measurable (e.g. `E = ℝ` or `ℂ`). -/
theorem integral_eq_zero_of_ae_sub_comp_of_aemeasurable {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ : Measure X} [IsFiniteMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) {φ ψ : X → E} (hφ : Integrable φ μ)
    (hψ : AEMeasurable ψ μ) (h_eq : ∀ᵐ x ∂μ, ψ x - ψ (T x) = φ x) :
    ∫ x, φ x ∂μ = 0 :=
  integral_eq_zero_of_ae_sub_comp hT hφ (aestronglyMeasurable_iff_aemeasurable.mpr hψ) h_eq

/-- Symmetric form of Anosov's integral-vanishing theorem for `ψ (T x) - ψ x = φ x` a.e. -/
theorem integral_eq_zero_of_ae_comp_sub {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} [IsFiniteMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) {φ ψ : X → E} (hφ : Integrable φ μ)
    (hψ : AEStronglyMeasurable ψ μ) (h_eq : ∀ᵐ x ∂μ, ψ (T x) - ψ x = φ x) :
    ∫ x, φ x ∂μ = 0 := by
  refine integral_eq_zero_of_ae_sub_comp hT hφ hψ.neg ?_
  filter_upwards [h_eq] with x hx
  rw [Pi.neg_apply, Pi.neg_apply, ← hx]
  abel

/-- Any `μ`-integrable measurable additive coboundary for a finite-measure-preserving
transformation `T` has zero integral. -/
theorem IsAdditiveCoboundary.integral_eq_zero {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} [IsFiniteMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) {φ : X → E} (hφ : Integrable φ μ)
    (hcob : IsAdditiveCoboundary T μ φ) : ∫ x, φ x ∂μ = 0 :=
  let ⟨_, hψ, heq⟩ := hcob
  integral_eq_zero_of_ae_sub_comp hT hφ hψ heq

/-- Two `μ`-integrable observables whose difference is a measurable additive coboundary for a
finite-measure-preserving map `T` have equal integrals. -/
theorem integral_eq_of_isAdditiveCoboundary_sub {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} [IsFiniteMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) {φ₁ φ₂ : X → E}
    (hφ₁ : Integrable φ₁ μ) (hφ₂ : Integrable φ₂ μ)
    (hcob : IsAdditiveCoboundary T μ (φ₁ - φ₂)) : ∫ x, φ₁ x ∂μ = ∫ x, φ₂ x ∂μ := by
  have hzero : ∫ x, (φ₁ - φ₂) x ∂μ = 0 := hcob.integral_eq_zero hT (hφ₁.sub hφ₂)
  rw [Pi.sub_def, integral_sub hφ₁ hφ₂, sub_eq_zero] at hzero
  exact hzero

/-- Anosov's integral-vanishing theorem for right translations on an additive measurable group
carrying a finite right-invariant measure `μ`. -/
theorem integral_eq_zero_of_ae_sub_add {G E : Type*} [MeasurableSpace G] [AddGroup G]
    [MeasurableAdd G] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure G}
    [IsFiniteMeasure μ] [μ.IsAddRightInvariant] (b : G) {φ ψ : G → E}
    (hφ : Integrable φ μ) (hψ : AEStronglyMeasurable ψ μ)
    (h_eq : ∀ᵐ x ∂μ, ψ x - ψ (x + b) = φ x) : ∫ x, φ x ∂μ = 0 :=
  integral_eq_zero_of_ae_sub_comp (measurePreserving_add_right μ b) hφ hψ h_eq

/-- Anosov's integral-vanishing theorem for left translations on an additive measurable group
carrying a finite left-invariant measure `μ`. -/
theorem integral_eq_zero_of_ae_sub_add_left {G E : Type*} [MeasurableSpace G] [AddGroup G]
    [MeasurableAdd G] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure G}
    [IsFiniteMeasure μ] [μ.IsAddLeftInvariant] (b : G) {φ ψ : G → E}
    (hφ : Integrable φ μ) (hψ : AEStronglyMeasurable ψ μ)
    (h_eq : ∀ᵐ x ∂μ, ψ x - ψ (b + x) = φ x) : ∫ x, φ x ∂μ = 0 :=
  integral_eq_zero_of_ae_sub_comp (measurePreserving_add_left μ b) hφ hψ h_eq

end AnosovIntegralVanishing

end MeasureTheory

/-! ### 3. Circle rotation specialization -/

namespace AddCircle

section CircleCoboundary

variable {p : ℝ} [Fact (0 < p)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Anosov's Integral Vanishing Lemma on the Circle**: if `φ : AddCircle p → E` is integrable
and `ψ(x) - ψ(x + b) = φ(x)` almost everywhere for an a.e. strongly measurable function `ψ`,
then `∫ x, φ x = 0`. -/
theorem integral_eq_zero_of_ae_sub_add (b : AddCircle p) {φ ψ : AddCircle p → E}
    (hφ : Integrable φ) (hψ : AEStronglyMeasurable ψ)
    (h_eq : ∀ᵐ x, ψ x - ψ (x + b) = φ x) : ∫ x, φ x = 0 :=
  MeasureTheory.integral_eq_zero_of_ae_sub_add b hφ hψ h_eq

/-- Variant of `AddCircle.integral_eq_zero_of_ae_sub_add` accepting an `AEMeasurable` witness `ψ`
when `E` is second-countable and Borel measurable (in particular `E = ℝ` or `ℂ`). -/
theorem integral_eq_zero_of_ae_sub_add_of_aemeasurable [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (b : AddCircle p) {φ ψ : AddCircle p → E}
    (hφ : Integrable φ) (hψ : AEMeasurable ψ)
    (h_eq : ∀ᵐ x, ψ x - ψ (x + b) = φ x) : ∫ x, φ x = 0 :=
  MeasureTheory.integral_eq_zero_of_ae_sub_comp_of_aemeasurable
    (measurePreserving_add_right volume b) hφ hψ h_eq

/-- Any integrable measurable additive coboundary for a rotation `(· + b)` on `AddCircle p` has
zero integral. -/
theorem integral_eq_zero_of_isAdditiveCoboundary (b : AddCircle p) {φ : AddCircle p → E}
    (hφ : Integrable φ) (hcob : MeasureTheory.IsAdditiveCoboundary (· + b) volume φ) :
    ∫ x, φ x = 0 :=
  hcob.integral_eq_zero (measurePreserving_add_right volume b) hφ

/-- A nonzero constant function on `AddCircle p` is never a measurable additive coboundary for
any circle rotation `(· + b)`. -/
theorem not_isAdditiveCoboundary_const (b : AddCircle p) {c : E} (hc : c ≠ 0) :
    ¬ MeasureTheory.IsAdditiveCoboundary (· + b) volume (fun _ ↦ c) := by
  rintro ⟨ψ, hψ, heq⟩
  obtain ⟨ℓ, _, hℓ_val⟩ := exists_dual_vector'' ℝ c
  have hcob_real : MeasureTheory.IsAdditiveCoboundary (· + b) volume (fun _ ↦ ‖c‖) := by
    refine ⟨fun x ↦ ℓ (ψ x), ℓ.continuous.comp_aestronglyMeasurable hψ, ?_⟩
    filter_upwards [heq] with x hx
    rw [← ℓ.map_sub, hx, hℓ_val]
    rfl
  have hint : ∫ _ : AddCircle p, ‖c‖ = 0 :=
    integral_eq_zero_of_isAdditiveCoboundary b (integrable_const ‖c‖) hcob_real
  rw [integral_const, Measure.real_def, AddCircle.measure_univ,
    ENNReal.toReal_ofReal (Fact.out : 0 < p).le, smul_eq_mul, mul_eq_zero] at hint
  have hnorm_zero : ‖c‖ = 0 := hint.resolve_left (Fact.out : 0 < p).ne'
  exact hc (norm_eq_zero.mp hnorm_zero)

end CircleCoboundary

end AddCircle

/-! ### 4. `[Nontrivial]` separation witnesses and infinite-measure sharpness -/

namespace MeasureTheory

section CoboundaryWitnesses

private lemma half_coe_unitAddCircle_ne_zero :
    (((1 / 2 : ℝ) : AddCircle (1 : ℝ))) ≠ 0 := by
  have h1 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  intro h
  rw [AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  rw [zsmul_eq_mul, mul_one] at hn
  have h2 : (2 : ℤ) * n = 1 := by
    have hr : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hr
  omega

/-- `[Nontrivial]` non-vacuity witness: on `(AddCircle (1 : ℝ), volume)` with the half-turn
rotation `x ↦ x + 1/2`, the continuous observable `x ↦ dist x 0 - dist (x + 1/2) 0` is an
a.e. nonzero integrable additive coboundary with integral `0`. -/
theorem exists_nontrivial_isAdditiveCoboundary :
    ∃ (T : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) (φ : AddCircle (1 : ℝ) → ℝ),
      Nontrivial (AddCircle (1 : ℝ)) ∧
        IsFiniteMeasure (volume : Measure (AddCircle (1 : ℝ))) ∧
        (volume : Measure (AddCircle (1 : ℝ))) ≠ 0 ∧
        MeasurePreserving T volume volume ∧ Integrable φ volume ∧ ¬ (φ =ᵐ[volume] 0) ∧
        IsAdditiveCoboundary T volume φ ∧ ∫ x, φ x ∂volume = 0 := by
  have h1 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let b : AddCircle (1 : ℝ) := ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
  have hb0 : b ≠ 0 := half_coe_unitAddCircle_ne_zero
  have hnt : Nontrivial (AddCircle (1 : ℝ)) := ⟨⟨b, 0, hb0⟩⟩
  let ψ : AddCircle (1 : ℝ) → ℝ := fun x ↦ dist x 0
  let φ : AddCircle (1 : ℝ) → ℝ := fun x ↦ ψ x - ψ (x + b)
  have hψ_cont : Continuous ψ := continuous_dist.comp (continuous_id.prodMk continuous_const)
  have hφ_cont : Continuous φ :=
    hψ_cont.sub (hψ_cont.comp (continuous_id.add continuous_const))
  have hφ_int : Integrable φ := hφ_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hcob : IsAdditiveCoboundary (· + b) volume φ :=
    isAdditiveCoboundary_sub_comp_of_aestronglyMeasurable (· + b) volume
      hψ_cont.aestronglyMeasurable
  have hμ_ne : (volume : Measure (AddCircle (1 : ℝ))) ≠ 0 := by
    intro h0
    have hu := congrArg (fun m : Measure (AddCircle (1 : ℝ)) ↦ m Set.univ) h0
    simp at hu
  have hne_ae : ¬ (φ =ᵐ[volume] 0) := by
    intro hae
    have h0 : φ = 0 := (hφ_cont.ae_eq_iff_eq volume continuous_zero).mp hae
    have hval := congrFun h0 0
    simp only [φ, ψ, Pi.zero_apply, dist_self, zero_add, zero_sub, neg_eq_zero,
      dist_eq_zero] at hval
    exact hb0 hval
  exact ⟨(· + b), φ, hnt, inferInstance, hμ_ne, measurePreserving_add_right volume b, hφ_int,
    hne_ae, hcob, hcob.integral_eq_zero (measurePreserving_add_right volume b) hφ_int⟩

/-- `[Nontrivial]` non-tautology witness: on `(AddCircle (1 : ℝ), volume)`, the constant
integrable observable `1` is not a measurable additive coboundary for the half-turn rotation. -/
theorem exists_nontrivial_not_isAdditiveCoboundary :
    ∃ (T : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) (φ : AddCircle (1 : ℝ) → ℝ),
      Nontrivial (AddCircle (1 : ℝ)) ∧
        IsFiniteMeasure (volume : Measure (AddCircle (1 : ℝ))) ∧
        (volume : Measure (AddCircle (1 : ℝ))) ≠ 0 ∧
        MeasurePreserving T volume volume ∧ Integrable φ volume ∧
        ¬ IsAdditiveCoboundary T volume φ := by
  have h1 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let b : AddCircle (1 : ℝ) := ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
  have hnt : Nontrivial (AddCircle (1 : ℝ)) := ⟨⟨b, 0, half_coe_unitAddCircle_ne_zero⟩⟩
  have hμ_ne : (volume : Measure (AddCircle (1 : ℝ))) ≠ 0 := by
    intro h0
    have hu := congrArg (fun m : Measure (AddCircle (1 : ℝ)) ↦ m Set.univ) h0
    simp at hu
  exact ⟨(· + b), fun _ ↦ (1 : ℝ), hnt, inferInstance, hμ_ne,
    measurePreserving_add_right volume b, integrable_const 1,
    AddCircle.not_isAdditiveCoboundary_const b one_ne_zero⟩

/-- **Infinite-Measure Sharpness Counterexample on `(ℤ, Measure.count)`**: the finite-measure
hypothesis in Anosov's integral-vanishing theorem cannot be weakened to `SigmaFinite`. Under the
measure-preserving shift `n ↦ n + 1` on `(ℤ, Measure.count)`, the bounded measurable step
function `ψ(n) = 1_{n < 0}` has telescoping coboundary `φ(n) = ψ(n) - ψ(n + 1) = 1_{n = -1}`,
which is `Measure.count`-integrable with `∫ n, φ n ∂Measure.count = 1 ≠ 0`. -/
theorem exists_sigmaFinite_isAdditiveCoboundary_integral_ne_zero :
    ∃ (T : ℤ → ℤ) (φ ψ : ℤ → ℝ),
      Nontrivial ℤ ∧ SigmaFinite (Measure.count : Measure ℤ) ∧
        ¬ IsFiniteMeasure (Measure.count : Measure ℤ) ∧
        MeasurePreserving T Measure.count Measure.count ∧
        Integrable φ Measure.count ∧ Measurable ψ ∧ (∀ x, ‖ψ x‖ ≤ 1) ∧
        (∀ x, ψ x - ψ (T x) = φ x) ∧ IsAdditiveCoboundary T Measure.count φ ∧
        ∫ x, φ x ∂Measure.count ≠ 0 := by
  let ψ : ℤ → ℝ := fun n ↦ if 0 ≤ n then 0 else 1
  let φ : ℤ → ℝ := Set.indicator {-1} (fun _ ↦ (1 : ℝ))
  have hψ_meas : Measurable ψ := Measurable.of_discrete
  have hψ_bound : ∀ n : ℤ, ‖ψ n‖ ≤ 1 := fun n ↦ by
    dsimp only [ψ]
    split_ifs <;> norm_num
  have h_eq : ∀ n : ℤ, ψ n - ψ (n + 1) = φ n := by
    intro n
    dsimp only [ψ, φ]
    simp only [Set.indicator_apply, Set.mem_singleton_iff]
    split_ifs <;> norm_num <;> omega
  have hφ_int : Integrable φ Measure.count := by
    rw [integrable_indicator_iff (MeasurableSet.singleton (-1))]
    exact integrableOn_const (by simp)
  have hφ_integral : ∫ n : ℤ, φ n ∂Measure.count = 1 := by
    rw [integral_indicator (MeasurableSet.singleton (-1)), setIntegral_const]
    simp [Measure.real_def]
  have hnot_fin : ¬ IsFiniteMeasure (Measure.count : Measure ℤ) := by
    intro hfin
    have htop := hfin.measure_univ_lt_top
    rw [Measure.count_univ] at htop
    simp at htop
  exact ⟨(· + 1), φ, ψ, inferInstance, inferInstance, hnot_fin,
    measurePreserving_add_right Measure.count 1, hφ_int, hψ_meas, hψ_bound, h_eq,
    isAdditiveCoboundary_of_measurable hψ_meas (EventuallyEq.of_eq (funext h_eq)),
    by rw [hφ_integral]; exact one_ne_zero⟩

end CoboundaryWitnesses

end MeasureTheory
