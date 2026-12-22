module

public import PaperLib.Probability.PointProcess.DifferenceCalculus
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Process.Filtration
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.Probability.PointProcess.SpecificEntropy
import PaperLib.Probability.SteinMethod.NormalEquation.Regularity
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Point-Insertion Configuration Shifts and General Poisson Malliavin–Stein Bounds

Set-wise point-insertion shifts `pointInsertShift x μ := μ.restrict ({x}ᶜ) + Measure.dirac x` on
`Measure X`, natural product-space history filtrations on `Measure (ℝ × Y)` with future-insertion
invariance and vanishing add-one difference, the exact Malliavin commutator identity for
Kabanov–Skorokhod divergences, and general arbitrary-variance `1`-Wasserstein Malliavin–Stein
normal approximation bounds with exact Dirac-to-Gaussian `1`-Wasserstein calibration.

## Main declarations

* `MeasureTheory.pointInsertShift`, `MeasureTheory.pointInsertShift_apply_set`,
  `MeasureTheory.pointInsertShift_eq_add_dirac_of_singleton_zero`,
  `MeasureTheory.measurable_pointInsertShift`, `MeasureTheory.pointInsertShift_restrict_of_not_mem`,
  `MeasureTheory.pointInsertShift_apply_of_not_mem`,
  `TauCeti.Probability.IsPoissonRandomMeasure.ae_pointInsertShift_eq_add_dirac`:
  point-insertion shift on `Measure X`, Giry measurability, and a.s. Dirac-addition agreement.
* `MeasureTheory.productHistoryFiltration`, `MeasureTheory.productMeasureFiltration`,
  `MeasureTheory.eq_of_measurable_productHistoryFiltration`,
  `MeasureTheory.eq_of_measurable_productHistoryFiltration_pointInsertShift`,
  `MeasureTheory.eq_of_measurable_productHistoryFiltration_add_dirac`,
  `MeasureTheory.addOneDiff_eq_zero_of_measurable_productHistoryFiltration`,
  `MeasureTheory.productMeasureFiltration_eq_comap_productHistoryFiltration`:
  product-space history filtrations on `Measure (ℝ × Y)` and strict-future shift invariance.
* `MeasureTheory.addOneDiff_poissonKabanovInt`:
  exact Poisson Malliavin commutator identity for `poissonKabanovInt`.
* `TauCeti.Probability.wassersteinEDist_one_dirac_zero_gaussianReal`,
  `IsPoissonRandomMeasure.abs_integral_sub_gaussianReal_of_ae_eq_poissonKabanovInt_le`,
  `IsPoissonRandomMeasure.wassersteinEDist_of_ae_eq_poissonKabanovInt_le`,
  `IsPoissonRandomMeasure.wassersteinEDist_of_ae_eq_poissonKabanovInt_le_one_div`:
  exact `W₁(δ₀, N(0, σ²)) = σ √(2 / π)` calibration and general positive-variance `1`-Wasserstein
  Malliavin–Stein normal approximation bounds for Kabanov–Skorokhod divergences.
* `MeasureTheory.exists_pointInsertShift_preserves_history_real`,
  `TauCeti.Probability.exists_poisson_malliavin_stein_sharpness_real`,
  `TauCeti.Probability.exists_poisson_kabanov_stein_bound_real`:
  history-invariance, exact `√(2 / π) / σ` sharpness, and nontrivial non-Gaussian witnesses.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace MeasureTheory

/-! ### Point-Insertion Configuration Shift on `Measure X` -/

section PointInsertShift
variable {X : Type*} [MeasurableSpace X]

/-- The **point-insertion shift** `ε_x^+(μ) := μ|_{{x}ᶜ} + δ_x` on `Measure X`, replacing any
existing atom at `x` by a single unit point mass at `x`. -/
def pointInsertShift (x : X) (μ : Measure X) : Measure X := μ.restrict ({x}ᶜ) + Measure.dirac x

/-- Definitional expansion of `pointInsertShift`. -/
lemma pointInsertShift_def (x : X) (μ : Measure X) :
    pointInsertShift x μ = μ.restrict ({x}ᶜ) + Measure.dirac x := (rfl)

/-- Set evaluation of `pointInsertShift x μ` via complement restriction and Dirac mass. -/
@[simp, grind =] theorem pointInsertShift_apply (x : X) (μ : Measure X) (A : Set X) :
    pointInsertShift x μ A = μ.restrict ({x}ᶜ) A + Measure.dirac x A := (rfl)

/-- Evaluation of `pointInsertShift x μ` on a measurable set `A`: removes `{x}` from `A` before
evaluating `μ` and adds `1` if and only if `x ∈ A`. -/
theorem pointInsertShift_apply_set (x : X) (μ : Measure X)
    {A : Set X} (hA : MeasurableSet A) [Decidable (x ∈ A)] :
    pointInsertShift x μ A = if x ∈ A then μ (A \ {x}) + 1 else μ (A \ {x}) := by
  rw [pointInsertShift_apply, Measure.restrict_apply hA, Measure.dirac_apply' _ hA, ← Set.sdiff_eq]
  by_cases hx : x ∈ A <;> simp [hx]

/-- When `μ {x} = 0`, `pointInsertShift x μ` coincides with `μ + Measure.dirac x`. -/
theorem pointInsertShift_eq_add_dirac_of_singleton_zero {x : X} {μ : Measure X}
    (hx : μ {x} = 0) : pointInsertShift x μ = μ + Measure.dirac x := by
  rw [pointInsertShift_def, Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; simpa using hx)]

/-- Giry measurability of `μ ↦ pointInsertShift x μ` on `Measure X`. -/
@[fun_prop] theorem measurable_pointInsertShift [MeasurableSingletonClass X] (x : X) :
    Measurable (pointInsertShift x) :=
  (Measure.measurable_restrict (measurableSet_singleton x).compl).add measurable_const

/-- Inserting `x ∉ S` leaves the restriction of `μ` to any measurable set `S` unchanged. -/
theorem pointInsertShift_restrict_of_not_mem {x : X} {S : Set X} (hS : MeasurableSet S)
    (hx : x ∉ S) (μ : Measure X) : (pointInsertShift x μ).restrict S = μ.restrict S := by
  have hdir : (Measure.dirac x).restrict S = 0 :=
    Measure.restrict_eq_zero.mpr (by rw [Measure.dirac_apply' _ hS]; simp [hx])
  rw [pointInsertShift_def, Measure.restrict_add, Measure.restrict_restrict hS,
    inter_eq_left.mpr (subset_compl_singleton_iff.mpr hx), hdir, add_zero]

/-- Inserting `x ∉ A` leaves the evaluation of `μ` on any measurable set `A` unchanged. -/
theorem pointInsertShift_apply_of_not_mem {x : X} {A : Set X} (hA : MeasurableSet A)
    (hx : x ∉ A) (μ : Measure X) : pointInsertShift x μ A = μ A := by
  rw [pointInsertShift_apply, Measure.restrict_apply hA, Measure.dirac_apply' _ hA,
    inter_eq_left.mpr (subset_compl_singleton_iff.mpr hx), indicator_of_notMem hx, add_zero]
end PointInsertShift

/-! ### Product-Space Natural History Filtration and Future-Shift Invariance -/

section ProductHistoryFiltration

private lemma measurableSet_Iic_prod_univ {Y : Type*} [MeasurableSpace Y] (t : ℝ) :
    MeasurableSet (Iic t ×ˢ (univ : Set Y)) := measurableSet_Iic.prod MeasurableSet.univ

private lemma comap_restrict_Iic_mono {Ω Y : Type*} [MeasurableSpace Y]
    (N : Ω → Measure (ℝ × Y)) {s t : ℝ} (hst : s ≤ t) :
    MeasurableSpace.comap (fun ω ↦ (N ω).restrict (Iic s ×ˢ univ)) inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ (N ω).restrict (Iic t ×ˢ univ)) inferInstance := by
  have hcomp : (fun ω ↦ (N ω).restrict (Iic s ×ˢ univ)) =
      (fun μ : Measure (ℝ × Y) ↦ μ.restrict (Iic s ×ˢ univ)) ∘
      (fun ω ↦ (N ω).restrict (Iic t ×ˢ univ)) := by
    ext ω
    rw [Function.comp_apply, Measure.restrict_restrict (measurableSet_Iic_prod_univ s),
      prod_inter_prod, inter_univ, Iic_inter_Iic, min_eq_left hst]
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    (Measure.measurable_restrict (measurableSet_Iic_prod_univ s)).comap_le

/-- Canonical history filtration on configuration space `Measure (ℝ × Y)`: at time `t : ℝ`,
`productHistoryFiltration Y t` is the pullback `σ`-algebra generated by restricting configurations
to `(-∞, t] × Y`. -/
def productHistoryFiltration (Y : Type*) [MeasurableSpace Y] :
    Filtration ℝ (inferInstance : MeasurableSpace (Measure (ℝ × Y))) where
  seq t := MeasurableSpace.comap
    (fun μ : Measure (ℝ × Y) ↦ μ.restrict (Iic t ×ˢ univ)) inferInstance
  mono' _ _ hst := comap_restrict_Iic_mono id hst
  le' t := (Measure.measurable_restrict (measurableSet_Iic_prod_univ t)).comap_le

/-- Pointwise evaluation of `productHistoryFiltration Y` at time `t : ℝ`. -/
@[simp, grind =] theorem productHistoryFiltration_apply (Y : Type*) [MeasurableSpace Y] (t : ℝ) :
    productHistoryFiltration Y t = MeasurableSpace.comap
      (fun μ : Measure (ℝ × Y) ↦ μ.restrict (Iic t ×ˢ univ)) inferInstance := (rfl)

variable {Y : Type*} [MeasurableSpace Y]

/-- Evaluating a configuration on any measurable rectangle `T ×ˢ U` with `T ⊆ (-∞, t]` is
`productHistoryFiltration Y t`-measurable. -/
theorem measurable_eval_prod_productHistoryFiltration {t : ℝ} {T : Set ℝ} {U : Set Y}
    (hT : MeasurableSet T) (hTt : T ⊆ Iic t) (hU : MeasurableSet U) :
    Measurable[productHistoryFiltration Y t] (fun μ : Measure (ℝ × Y) ↦ μ (T ×ˢ U)) := by
  have heq : (fun μ : Measure (ℝ × Y) ↦ μ (T ×ˢ U)) =
      (fun ν : Measure (ℝ × Y) ↦ ν (T ×ˢ U)) ∘
      (fun μ : Measure (ℝ × Y) ↦ μ.restrict (Iic t ×ˢ univ)) := by
    ext μ
    rw [Function.comp_apply, Measure.restrict_apply (hT.prod hU), prod_inter_prod, inter_univ,
      inter_eq_left.mpr hTt]
  rw [heq, productHistoryFiltration_apply]
  exact (Measure.measurable_coe (hT.prod hU)).comp (comap_measurable _)

/-- Any `productHistoryFiltration Y t`-measurable functional into a space with measurable
singletons depends on a configuration `μ` only through `μ.restrict (Iic t ×ˢ univ)`. -/
theorem eq_of_measurable_productHistoryFiltration {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {t : ℝ} {F : Measure (ℝ × Y) → α}
    (hF : Measurable[productHistoryFiltration Y t] F) {μ₁ μ₂ : Measure (ℝ × Y)}
    (hμ : μ₁.restrict (Iic t ×ˢ univ) = μ₂.restrict (Iic t ×ˢ univ)) : F μ₁ = F μ₂ := by
  obtain ⟨S, _, hS⟩ := (MeasurableSpace.measurableSet_comap.mp
    (hF (measurableSet_singleton (F μ₁))))
  have h1 : μ₁.restrict (Iic t ×ˢ univ) ∈ S := by
    change μ₁ ∈ (fun μ : Measure (ℝ × Y) ↦ μ.restrict (Iic t ×ˢ univ)) ⁻¹' S
    rw [hS]; exact mem_singleton (F μ₁)
  have h2 : μ₂ ∈ F ⁻¹' {F μ₁} := by rw [← hS]; change μ₂.restrict _ ∈ S; rwa [← hμ]
  exact (mem_singleton_iff.mp h2).symm

/-- **Future point-insertion shift invariance:** a `productHistoryFiltration Y t`-measurable
functional is invariant under `pointInsertShift (v, θ)` whenever `t < v`. -/
theorem eq_of_measurable_productHistoryFiltration_pointInsertShift {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {t v : ℝ} (htv : t < v) (θ : Y) {F : Measure (ℝ × Y) → α}
    (hF : Measurable[productHistoryFiltration Y t] F) (μ : Measure (ℝ × Y)) :
    F (pointInsertShift (v, θ) μ) = F μ :=
  eq_of_measurable_productHistoryFiltration hF <|
    pointInsertShift_restrict_of_not_mem (measurableSet_Iic_prod_univ t)
      (fun hmem ↦ htv.not_ge (mem_Iic.mp hmem.1)) μ

/-- **Future Dirac-addition invariance:** a `productHistoryFiltration Y t`-measurable functional is
invariant under adding `Measure.dirac (v, θ)` whenever `t < v`. -/
theorem eq_of_measurable_productHistoryFiltration_add_dirac {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {t v : ℝ} (htv : t < v) (θ : Y) {F : Measure (ℝ × Y) → α}
    (hF : Measurable[productHistoryFiltration Y t] F) (μ : Measure (ℝ × Y)) :
    F (μ + Measure.dirac (v, θ)) = F μ := by
  refine eq_of_measurable_productHistoryFiltration hF ?_
  have hnot : (v, θ) ∉ Iic t ×ˢ (univ : Set Y) := fun hmem ↦ htv.not_ge (mem_Iic.mp hmem.1)
  have hdir : (Measure.dirac (v, θ)).restrict (Iic t ×ˢ (univ : Set Y)) = 0 :=
    Measure.restrict_eq_zero.mpr
      (by rw [Measure.dirac_apply' _ (measurableSet_Iic_prod_univ t)]; simp [hnot])
  rw [Measure.restrict_add, hdir, add_zero]

/-- **Vanishing future add-one difference:** for a real-valued `productHistoryFiltration Y t`-
measurable functional `F`, `addOneDiff F (v, θ) μ = 0` for every `v > t`, `θ : Y`, and `μ`. -/
theorem addOneDiff_eq_zero_of_measurable_productHistoryFiltration {t v : ℝ} (htv : t < v) (θ : Y)
    {F : Measure (ℝ × Y) → ℝ} (hF : Measurable[productHistoryFiltration Y t] F)
    (μ : Measure (ℝ × Y)) : addOneDiff F (v, θ) μ = 0 := by
  rw [addOneDiff_apply, eq_of_measurable_productHistoryFiltration_add_dirac htv θ hF μ, sub_self]

/-- Natural history filtration on `(Ω, m)` generated by `N : Ω → Measure (ℝ × Y)` via restrictions
to `(-∞, t] × Y`. -/
def productMeasureFiltration {Ω : Type*} {m : MeasurableSpace Ω}
    (N : Ω → Measure (ℝ × Y)) : Filtration ℝ m where
  seq t := MeasurableSpace.comap (fun ω ↦ (N ω).restrict (Iic t ×ˢ univ)) inferInstance ⊓ m
  mono' _ _ hst := inf_le_inf_right m (comap_restrict_Iic_mono N hst)
  le' _ := inf_le_right

/-- Evaluation of `productMeasureFiltration N` at time `t : ℝ`. -/
@[simp, grind =] theorem productMeasureFiltration_apply {Ω : Type*} {m : MeasurableSpace Ω}
    (N : Ω → Measure (ℝ × Y)) (t : ℝ) :
    productMeasureFiltration (m := m) N t = MeasurableSpace.comap
      (fun ω ↦ (N ω).restrict (Iic t ×ˢ univ)) inferInstance ⊓ m := (rfl)

/-- For `m`-measurable `N : Ω → Measure (ℝ × Y)`, `productMeasureFiltration N t` is the pure
pullback `σ`-algebra of `ω ↦ (N ω).restrict (Iic t ×ˢ univ)`. -/
theorem productMeasureFiltration_apply_of_measurable {Ω : Type*} {m : MeasurableSpace Ω}
    {N : Ω → Measure (ℝ × Y)} (hN : Measurable[m] N) (t : ℝ) :
    productMeasureFiltration (m := m) N t =
      MeasurableSpace.comap (fun ω ↦ (N ω).restrict (Iic t ×ˢ univ)) inferInstance :=
  inf_eq_left.mpr (((Measure.measurable_restrict (measurableSet_Iic_prod_univ t)).comp hN).comap_le)

/-- Pullback bridge identifying `productMeasureFiltration N t` with the `N`-comap of the canonical
configuration-space history `σ`-algebra `productHistoryFiltration Y t`. -/
theorem productMeasureFiltration_eq_comap_productHistoryFiltration {Ω : Type*}
    {m : MeasurableSpace Ω} {N : Ω → Measure (ℝ × Y)} (hN : Measurable[m] N) (t : ℝ) :
    productMeasureFiltration (m := m) N t =
      MeasurableSpace.comap N (productHistoryFiltration Y t) := by
  rw [productMeasureFiltration_apply_of_measurable hN t, productHistoryFiltration_apply,
    MeasurableSpace.comap_comp]
  rfl

/-- Composing a `productHistoryFiltration Y t`-measurable functional with an `m`-measurable random
measure `N` yields a `productMeasureFiltration N t`-measurable random variable. -/
theorem measurable_comp_productMeasureFiltration {Ω α : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace α] {N : Ω → Measure (ℝ × Y)} (hN : Measurable[m] N) {t : ℝ}
    {F : Measure (ℝ × Y) → α} (hF : Measurable[productHistoryFiltration Y t] F) :
    Measurable[productMeasureFiltration (m := m) N t] (F ∘ N) := by
  rw [productMeasureFiltration_eq_comap_productHistoryFiltration hN t]
  exact hF.comp (comap_measurable N)

/-- Evaluating an `m`-measurable random measure `N` on any measurable rectangle `T ×ˢ U` with
`T ⊆ (-∞, t]` is `productMeasureFiltration N t`-measurable. -/
theorem measurable_eval_prod_productMeasureFiltration {Ω : Type*} {m : MeasurableSpace Ω}
    {N : Ω → Measure (ℝ × Y)} (hN : Measurable[m] N) {t : ℝ} {T : Set ℝ} {U : Set Y}
    (hT : MeasurableSet T) (hTt : T ⊆ Iic t) (hU : MeasurableSet U) :
    Measurable[productMeasureFiltration (m := m) N t] (fun ω ↦ N ω (T ×ˢ U)) :=
  measurable_comp_productMeasureFiltration hN
    (measurable_eval_prod_productHistoryFiltration hT hTt hU)

/-- Witness on `ℝ × ℝ`: inserting `(2, 1)` into `μ = Measure.dirac (0, 0)` preserves
`μ.restrict (Iic 1 ×ˢ univ)` while raising the mass of `{(2, 1)}` from `0` to `1`. -/
theorem exists_pointInsertShift_preserves_history_real :
    ∃ μ : Measure (ℝ × ℝ), μ ≠ 0 ∧ μ {((2 : ℝ), (1 : ℝ))} = 0 ∧
      (pointInsertShift ((2 : ℝ), (1 : ℝ)) μ).restrict (Iic (1 : ℝ) ×ˢ univ) =
        μ.restrict (Iic (1 : ℝ) ×ˢ univ) ∧
      pointInsertShift ((2 : ℝ), (1 : ℝ)) μ {((2 : ℝ), (1 : ℝ))} = 1 := by
  refine ⟨Measure.dirac ((0 : ℝ), (0 : ℝ)), Measure.dirac_ne_zero, ?_, ?_, ?_⟩
  · rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
    have hne : ((0 : ℝ), (0 : ℝ)) ≠ ((2 : ℝ), (1 : ℝ)) := by norm_num
    simp [hne]
  · exact pointInsertShift_restrict_of_not_mem (measurableSet_Iic_prod_univ 1)
      (fun h ↦ by norm_num at h) _
  · classical rw [pointInsertShift_apply_set _ _ (measurableSet_singleton _)]; simp

end ProductHistoryFiltration

/-! ### Exact Poisson Malliavin Commutator Identity -/

section MalliavinCommutator
variable {X : Type*} [MeasurableSpace X]

/-- **Exact Poisson Malliavin commutator identity** `[D_x, δ](u)(μ) = u(x, μ + δ_x) + δ(D_x u)(μ)`:
under integrability of the four constituent integrals, the add-one difference of a compensated
Kabanov–Skorokhod divergence equals the shifted integrand at `x` plus the divergence of the
configuration-shifted difference `u(·, μ + δ_x) - u(·, μ)`. -/
theorem addOneDiff_poissonKabanovInt {Λ : Measure X} {u : X × Measure X → ℝ}
    (hu : Measurable u) {x : X} {μ : Measure X}
    (hμ : Integrable (fun z ↦ u (z, μ)) μ)
    (hμ_add : Integrable (fun z ↦ u (z, μ + Measure.dirac x)) μ)
    (hΛ : Integrable (fun z ↦ u (z, μ + Measure.dirac z)) Λ)
    (hΛ_add : Integrable (fun z ↦ u (z, μ + Measure.dirac x + Measure.dirac z)) Λ) :
    addOneDiff (poissonKabanovInt Λ u) x μ =
      u (x, μ + Measure.dirac x) +
        poissonKabanovInt Λ (fun q ↦ u (q.1, q.2 + Measure.dirac x) - u (q.1, q.2)) μ := by
  have hu_x_m : Measurable fun z ↦ u (z, μ + Measure.dirac x) :=
    hu.comp (measurable_id.prodMk measurable_const)
  have hdir : Integrable (fun z ↦ u (z, μ + Measure.dirac x)) (Measure.dirac x) :=
    integrable_dirac' hu_x_m.stronglyMeasurable eNorm_lt_top
  have hΛ_comm : (fun z ↦ u (z, μ + Measure.dirac z + Measure.dirac x) -
      u (z, μ + Measure.dirac z)) =
      fun z ↦ u (z, μ + Measure.dirac x + Measure.dirac z) - u (z, μ + Measure.dirac z) := by
    ext z; rw [add_right_comm μ (Measure.dirac z) (Measure.dirac x)]
  rw [addOneDiff_apply, poissonKabanovInt_apply, poissonKabanovInt_apply, poissonKabanovInt_apply,
    integral_add_measure hμ_add hdir, integral_dirac' _ x hu_x_m.stronglyMeasurable,
    integral_sub hμ_add hμ]
  dsimp only
  rw [hΛ_comm, integral_sub hΛ_add hΛ]
  ring

end MalliavinCommutator
end MeasureTheory

namespace TauCeti.Probability

/-! ### Poisson Almost-Sure Equivalence of Point-Insertion Shift and Dirac Addition -/

section PoissonPointInsert
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

/-- Under a Poisson random measure `N` with intensity `Λ`, if `Λ {x} = 0` then `N ω {x} = 0`
almost surely and hence `pointInsertShift x (N ω) = N ω + Measure.dirac x` almost surely. -/
theorem IsPoissonRandomMeasure.ae_pointInsertShift_eq_add_dirac [MeasurableSingletonClass X]
    (hp : IsPoissonRandomMeasure P N Λ) {x : X} (hx : Λ {x} = 0) :
    ∀ᵐ ω ∂P, pointInsertShift x (N ω) = N ω + Measure.dirac x := by
  let := hp.isProbabilityMeasure
  have hvoid : P {ω | N ω {x} = 0} = 1 := by
    have hv := hp.voidProb_eq (measurableSet_singleton x)
    rwa [Measure.voidProb_def, hx, ENNReal.expNeg_zero] at hv
  have hnull : P {ω | N ω {x} = 0}ᶜ = 0 := by
    have hm : MeasurableSet {ω | N ω {x} = 0} :=
      (Measure.measurable_coe (measurableSet_singleton x)).comp hp.measurable
        (measurableSet_singleton 0)
    rw [prob_compl_eq_one_sub hm, hvoid, tsub_self]
  exact (ae_iff.mpr hnull).mono fun _ hω ↦ pointInsertShift_eq_add_dirac_of_singleton_zero hω

end PoissonPointInsert

/-! ### Scaled Normal Stein ODE, Taylor Remainder, and Exact Dirac–Gaussian Calibration -/

section ScaledSteinHelpers

private lemma abs_normalSteinSol_add_sub_le_sq {h : ℝ → ℝ} (hh : LipschitzWith 1 h)
    (w y : ℝ) :
    |normalSteinSol h (w + y) - normalSteinSol h w - y * deriv (normalSteinSol h) w| ≤ y ^ 2 := by
  let φ : ℝ → ℝ := normalSteinSol h
  have hφ_diff : Differentiable ℝ φ :=
    (contDiff_one_normalSteinSol_of_lipschitzWith hh).differentiable_one
  have hd_lip (t : ℝ) : |deriv φ t - deriv φ w| ≤ 2 * |t - w| := by
    simpa only [φ, NNReal.coe_one, mul_one] using
      abs_deriv_normalSteinSol_sub_le_of_lipschitzWith hh t w
  have haux (ε : ℝ) (hε : |ε| ≤ 1) :
      0 ≤ y ^ 2 - ε * (φ (w + y) - φ w - y * deriv φ w) := by
    let ψ : ℝ → ℝ := fun t ↦ (t - w) ^ 2 - ε * (φ t - φ w - (t - w) * deriv φ w)
    have hψ_hd (t : ℝ) : HasDerivAt ψ (2 * (t - w) - ε * (deriv φ t - deriv φ w)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ s - w) 1 t := (hasDerivAt_id' t).sub_const w
      have h1 : HasDerivAt (fun s : ℝ ↦ (s - w) ^ 2) (2 * (t - w)) t := by
        simpa only [Function.comp_def, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one] using
          (hasDerivAt_pow 2 (t - w)).comp t hlin
      exact h1.sub (((((hφ_diff t).hasDerivAt.sub_const (φ w)).sub
        (hlin.mul_const (deriv φ w))).congr_deriv (by ring)).const_mul ε)
    have hψ_diff : Differentiable ℝ ψ := fun t ↦ (hψ_hd t).differentiableAt
    have herr (t : ℝ) : |ε * (deriv φ t - deriv φ w)| ≤ 2 * |t - w| := by
      rw [abs_mul]
      exact (mul_le_mul hε (hd_lip t) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    rcases le_total 0 y with hy | hy
    · have hmono : MonotoneOn ψ (Ici w) :=
        monotoneOn_of_deriv_nonneg (convex_Ici w) hψ_diff.continuous.continuousOn
          hψ_diff.differentiableOn fun t ht ↦ by
            rw [interior_Ici] at ht; rw [(hψ_hd t).deriv]
            have hle := (le_abs_self _).trans (herr t)
            rw [abs_of_nonneg (sub_nonneg.mpr ht.le)] at hle; linarith
      have h0 : ψ w ≤ ψ (w + y) := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by linarith))
        (by linarith)
      dsimp only [ψ] at h0; linarith
    · have hanti : AntitoneOn ψ (Iic w) :=
        antitoneOn_of_deriv_nonpos (convex_Iic w) hψ_diff.continuous.continuousOn
          hψ_diff.differentiableOn fun t ht ↦ by
            rw [interior_Iic] at ht; rw [(hψ_hd t).deriv]
            have hle := (neg_le_abs _).trans (herr t)
            rw [abs_of_nonpos (sub_nonpos.mpr ht.le)] at hle; linarith
      have h0 : ψ w ≤ ψ (w + y) := hanti (mem_Iic.mpr (by linarith)) (mem_Iic.mpr le_rfl)
        (by linarith)
      dsimp only [ψ] at h0; linarith
  exact abs_le.mpr ⟨by linarith [haux (-1) (by norm_num)], by linarith [haux 1 (by norm_num)]⟩

private lemma exists_scaledNormalSteinSol {σ : ℝ} (hσ : 0 < σ) {h : ℝ → ℝ}
    (hh : LipschitzWith 1 h) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ 1 φ ∧
      (∀ x, σ ^ 2 * deriv φ x - x * φ x =
        h x - ∫ z, h z ∂gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) ∧
      (∀ x, |φ x| ≤ 1) ∧ (∀ x, |deriv φ x| ≤ Real.sqrt (2 / Real.pi) / σ) ∧
      (∀ w y, |φ (w + y) - φ w - y * deriv φ w| ≤ y ^ 2 / σ ^ 2) := by
  let hσ_fn : ℝ → ℝ := fun z ↦ h (σ * z) / σ
  have hhσ : LipschitzWith 1 hσ_fn := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [hσ_fn, Real.dist_eq, NNReal.coe_one, one_mul, ← sub_div, abs_div, abs_of_pos hσ]
    have hlip := hh.dist_le_mul (σ * x) (σ * y)
    simp only [Real.dist_eq, NNReal.coe_one, one_mul, ← mul_sub, abs_mul, abs_of_pos hσ] at hlip
    exact (div_le_iff₀ hσ).mpr (by linarith)
  let ψ : ℝ → ℝ := normalSteinSol hσ_fn
  let φ : ℝ → ℝ := fun x ↦ ψ (x / σ)
  have hψ_c1 : ContDiff ℝ 1 ψ := contDiff_one_normalSteinSol_of_lipschitzWith hhσ
  have hφ_c1 : ContDiff ℝ 1 φ := hψ_c1.comp (contDiff_id.div_const σ)
  have hφ_deriv (x : ℝ) : deriv φ x = deriv ψ (x / σ) / σ := by
    have h2 : HasDerivAt φ (deriv ψ (x / σ) * (1 / σ)) x := by
      simpa only [φ, Function.comp_def] using
        (hψ_c1.differentiable_one (x / σ)).hasDerivAt.comp x ((hasDerivAt_id' x).div_const σ)
    rw [h2.deriv]; ring
  have hgauss_map : (gaussianReal 0 1).map (σ * ·) = gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]; rfl
  have hint_eq : ∫ z, hσ_fn z ∂gaussianReal 0 1 =
      (∫ z, h z ∂gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) / σ := by
    rw [← hgauss_map, integral_map (measurable_const_mul σ).aemeasurable
      hh.continuous.aestronglyMeasurable]
    exact integral_div σ (fun z ↦ h (σ * z))
  refine ⟨φ, hφ_c1, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun w y ↦ ?_⟩
  · have hode := normalSteinOp_normalSteinSol_of_lipschitzWith hhσ (x / σ)
    rw [normalSteinOp_apply, hint_eq] at hode
    have hx_eval : hσ_fn (x / σ) = h x / σ := by dsimp only [hσ_fn]; rw [mul_div_cancel₀ x hσ.ne']
    rw [hx_eval] at hode
    have hmul := congrArg (σ * ·) hode
    dsimp only [φ]; rw [hφ_deriv x]
    have hσ_ne : σ ≠ 0 := hσ.ne'
    field_simp [hσ_ne] at hmul ⊢; linarith
  · simpa only [φ, ψ, NNReal.coe_one] using abs_normalSteinSol_le_of_lipschitzWith hhσ (x / σ)
  · rw [hφ_deriv x, abs_div, abs_of_pos hσ]
    exact div_le_div_of_nonneg_right
      (by simpa only [ψ, NNReal.coe_one, mul_one] using
        abs_deriv_normalSteinSol_le_sqrt_two_div_pi_of_lipschitzWith hhσ (x / σ)) hσ.le
  · have hstep : φ (w + y) - φ w - y * deriv φ w =
        ψ (w / σ + y / σ) - ψ (w / σ) - (y / σ) * deriv ψ (w / σ) := by
      dsimp only [φ]; rw [hφ_deriv w, add_div]; ring
    rw [hstep, ← div_pow]
    exact abs_normalSteinSol_add_sub_le_sq hhσ (w / σ) (y / σ)

private lemma hasFiniteMoment_one_map_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ} (hW_int : Integrable W P) :
    TauCeti.HasFiniteMoment 1 (P.map W) := by
  have hW_ae : AEMeasurable W P := hW_int.aemeasurable
  rw [TauCeti.hasFiniteMoment_map_iff_memLp_edist hW_ae 0]
  exact (memLp_congr_eNorm (measurable_edist_left.comp_aemeasurable hW_ae).aestronglyMeasurable
    hW_int.aestronglyMeasurable
    (.of_forall fun _ ↦ by simp [eDist_eq_eNorm_sub])).2 (memLp_one_iff_integrable.mpr hW_int)

private lemma hasFiniteMoment_one_gaussianReal (v : ℝ≥0) :
    TauCeti.HasFiniteMoment 1 (gaussianReal 0 v) := by
  simpa only [Measure.map_id] using hasFiniteMoment_one_map_of_integrable
    (integrable_gaussianReal_of_lipschitzWith LipschitzWith.id 0 v)

/-- Exact `1`-Wasserstein calibration between `Measure.dirac 0` and a centered Gaussian
`gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩` for `σ ≥ 0`:
`W₁(δ₀, N(0, σ²)) = ENNReal.ofReal (σ * √(2 / π))`. -/
theorem wassersteinEDist_one_dirac_zero_gaussianReal {σ : ℝ} (hσ : 0 ≤ σ) :
    TauCeti.wassersteinEDist 1 (Measure.dirac (0 : ℝ))
      (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) =
      ENNReal.ofReal (σ * Real.sqrt (2 / Real.pi)) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  rw [TauCeti.wassersteinEDist_dirac_left measurable_edist 1 (0 : ℝ) (gaussianReal 0 v),
    eLpNorm_one_eq_lintegral_eNorm]
  · have hnorm : (fun y : ℝ ↦ ‖edist (0 : ℝ) y‖ₑ) = fun y : ℝ ↦ ENNReal.ofReal |y| := by
      ext y; simp [eDist_eq_eNorm_sub, Real.eNorm_eq_ofReal_abs]
    have hint : Integrable (fun y : ℝ ↦ |y|) (gaussianReal 0 v) :=
      (integrable_gaussianReal_of_lipschitzWith LipschitzWith.id 0 v).norm
    rw [hnorm, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ abs_nonneg _),
      integral_abs_gaussianReal v]
    congr 1; change Real.sqrt (2 * σ ^ 2 / Real.pi) = σ * Real.sqrt (2 / Real.pi)
    rw [show 2 * σ ^ 2 / Real.pi = σ ^ 2 * (2 / Real.pi) by ring,
      Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ]
  · exact measurable_edist_right.aestronglyMeasurable

end ScaledSteinHelpers

/-! ### General `1`-Wasserstein Malliavin–Stein Bounds for Kabanov–Skorokhod Divergences -/

section GeneralMalliavinStein
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

/-- **General arbitrary-variance `1`-Lipschitz Malliavin–Stein bound for Kabanov–Skorokhod
divergences.** Let `N` be a Poisson random measure with `σ`-finite intensity `Λ`, let `σ > 0`, and
let `F : Measure X → ℝ` be measurable and agree `P`-a.s. with `poissonKabanovInt Λ u` along `N`.
Under `(Λ.prod P)`-integrability of `u(x, N + δ_x)`, `D_x F(N) * u(x, N + δ_x)`, and
`|u(x, N + δ_x)| * (D_x F(N))²`, every `1`-Lipschitz `h : ℝ → ℝ` satisfies
`|∫ h(F(N)) dP - ∫ h dN(0, σ²)| ≤ (√(2/π) / σ) * E|σ² - ∫ D_x F(N) u(x, N + δ_x) dΛ| +
  (1 / σ²) * ∫ |u(x, N + δ_x)| (D_x F(N))² d(Λ × P)`. -/
theorem IsPoissonRandomMeasure.abs_integral_sub_gaussianReal_of_ae_eq_poissonKabanovInt_le
    [SigmaFinite Λ] (hp : IsPoissonRandomMeasure P N Λ) {σ : ℝ} (hσ : 0 < σ)
    {u : X × Measure X → ℝ} (hu : Measurable u) {F : Measure X → ℝ} (hF : Measurable F)
    (hF_ae : ∀ᵐ ω ∂P, F (N ω) = poissonKabanovInt Λ u (N ω))
    (hu_int : Integrable (fun p : X × Ω ↦ u (p.1, N p.2 + Measure.dirac p.1)) (Λ.prod P))
    (hDF_int : Integrable (fun p : X × Ω ↦
      addOneDiff F p.1 (N p.2) * u (p.1, N p.2 + Measure.dirac p.1)) (Λ.prod P))
    (hDF_sq_int : Integrable (fun p : X × Ω ↦
      |u (p.1, N p.2 + Measure.dirac p.1)| * (addOneDiff F p.1 (N p.2)) ^ 2) (Λ.prod P))
    {h : ℝ → ℝ} (hh : LipschitzWith 1 h) :
    |(∫ ω, h (F (N ω)) ∂P) - ∫ z, h z ∂gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩| ≤
      (Real.sqrt (2 / Real.pi) / σ) *
        (∫ ω, |σ ^ 2 -
          ∫ x, addOneDiff F x (N ω) * u (x, N ω + Measure.dirac x) ∂Λ| ∂P) +
      (1 / σ ^ 2) *
        ∫ p, |u (p.1, N p.2 + Measure.dirac p.1)| *
          (addOneDiff F p.1 (N p.2)) ^ 2 ∂(Λ.prod P) := by
  let := hp.isProbabilityMeasure
  let W : Ω → ℝ := fun ω ↦ F (N ω)
  have hW_m : Measurable W := hF.comp hp.measurable
  have hW_int : Integrable W P :=
    (hp.integrable_poissonKabanovInt hu hu_int).congr (hF_ae.mono fun _ hω ↦ hω.symm)
  have hhW_int : Integrable (fun ω ↦ h (W ω)) P := by
    refine ((integrable_const |h 0|).add hW_int.norm).mono'
      (hh.continuous.measurable.comp hW_m).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have hlip := hh.dist_le_mul (W ω) 0
    simp only [Real.dist_eq, sub_zero, NNReal.coe_one, one_mul] at hlip
    simp only [Pi.add_apply, Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (h (W ω)) (h 0)]
  obtain ⟨φ, hφ_c1, hφ_ode, hφ_bdd, hdφ_bdd, hφ_taylor⟩ := exists_scaledNormalSteinSol hσ hh
  have hφ_m : Measurable φ := hφ_c1.continuous.measurable
  have hdφ_m : Measurable (deriv φ) := (hφ_c1.continuous_deriv le_rfl).measurable
  have hm_add : Measurable fun p : X × Ω ↦ N p.2 + Measure.dirac p.1 :=
    (hp.measurable.comp measurable_snd).add (Measure.measurable_dirac.comp measurable_fst)
  have hu_comp_m : Measurable fun p : X × Ω ↦ u (p.1, N p.2 + Measure.dirac p.1) :=
    hu.comp (measurable_fst.prodMk hm_add)
  have hφFu_add : Integrable (fun p : X × Ω ↦
      φ (F (N p.2 + Measure.dirac p.1)) * u (p.1, N p.2 + Measure.dirac p.1)) (Λ.prod P) :=
    hu_int.norm.mono' (((hφ_m.comp hF).comp hm_add).mul hu_comp_m).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_right (hφ_bdd _) (abs_nonneg _)).trans_eq (one_mul _))
  have hφFu : Integrable (fun p : X × Ω ↦
      φ (F (N p.2)) * u (p.1, N p.2 + Measure.dirac p.1)) (Λ.prod P) :=
    hu_int.norm.mono' (((hφ_m.comp hW_m).comp measurable_snd).mul hu_comp_m).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_right (hφ_bdd _) (abs_nonneg _)).trans_eq (one_mul _))
  obtain ⟨hφK_int, hIBP⟩ :=
    hp.integral_mul_poissonKabanovInt (F := φ ∘ F) (hφ_m.comp hF) hu hu_int hφFu_add hφFu
  have hWφ_int : Integrable (fun ω ↦ W ω * φ (W ω)) P :=
    hφK_int.congr (hF_ae.mono fun ω hω ↦ by dsimp only [W, Function.comp_apply]; rw [hω, mul_comm])
  have hdφW_int : Integrable (fun ω ↦ deriv φ (W ω)) P :=
    Integrable.of_bound (hdφ_m.comp hW_m).aestronglyMeasurable (Real.sqrt (2 / Real.pi) / σ)
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hdφ_bdd (W ω))
  have hWφ_eq : ∫ ω, W ω * φ (W ω) ∂P =
      ∫ p, (φ (W p.2 + addOneDiff F p.1 (N p.2)) - φ (W p.2)) *
        u (p.1, N p.2 + Measure.dirac p.1) ∂(Λ.prod P) := by
    have hdiff_int : Integrable (fun p : X × Ω ↦
        addOneDiff (φ ∘ F) p.1 (N p.2) * u (p.1, N p.2 + Measure.dirac p.1)) (Λ.prod P) :=
      (hφFu_add.sub hφFu).congr (ae_of_all _ fun _ ↦ by
        simp only [Pi.sub_apply, addOneDiff_apply, Function.comp_apply]; ring)
    have h1 : ∫ ω, W ω * φ (W ω) ∂P =
        ∫ ω, (φ ∘ F) (N ω) * poissonKabanovInt Λ u (N ω) ∂P :=
      integral_congr_ae (hF_ae.mono fun ω hω ↦ by
        dsimp only [W, Function.comp_apply]; rw [hω, mul_comm])
    rw [h1, hIBP, ← integral_prod _ hdiff_int]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by
      simp only [W, addOneDiff_apply, Function.comp_apply, add_sub_cancel])
  have hT_int : Integrable (fun p : X × Ω ↦
      deriv φ (W p.2) * (addOneDiff F p.1 (N p.2) * u (p.1, N p.2 + Measure.dirac p.1)))
      (Λ.prod P) :=
    (hDF_int.norm.const_mul (Real.sqrt (2 / Real.pi) / σ)).mono'
      (((hdφ_m.comp hW_m).comp measurable_snd).aestronglyMeasurable.mul
        hDF_int.aestronglyMeasurable) (ae_of_all _ fun _ ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hdφ_bdd _) (abs_nonneg _))
  let T : ℝ := ∫ p, deriv φ (W p.2) *
    (addOneDiff F p.1 (N p.2) * u (p.1, N p.2 + Measure.dirac p.1)) ∂(Λ.prod P)
  have hT_eq : T = ∫ ω, deriv φ (W ω) *
      (∫ x, addOneDiff F x (N ω) * u (x, N ω + Measure.dirac x) ∂Λ) ∂P := by
    dsimp only [T]; rw [integral_prod_symm _ hT_int]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; exact integral_const_mul _ _)
  have hT_inner_int : Integrable (fun ω ↦ deriv φ (W ω) *
      (∫ x, addOneDiff F x (N ω) * u (x, N ω + Measure.dirac x) ∂Λ)) P :=
    hT_int.integral_prod_right.congr
      (ae_of_all _ fun _ ↦ by dsimp only; exact integral_const_mul _ _)
  let m_γ : ℝ := ∫ z, h z ∂gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩
  have hstein : (∫ ω, h (W ω) ∂P) - m_γ =
      ((∫ ω, σ ^ 2 * deriv φ (W ω) ∂P) - T) + (T - ∫ ω, W ω * φ (W ω) ∂P) := by
    have h0 : (∫ ω, h (W ω) ∂P) - m_γ =
        (∫ ω, σ ^ 2 * deriv φ (W ω) ∂P) - ∫ ω, W ω * φ (W ω) ∂P := by
      calc (∫ ω, h (W ω) ∂P) - m_γ = ∫ ω, (h (W ω) - m_γ) ∂P := by
            rw [integral_sub hhW_int (integrable_const m_γ), integral_const]; simp
        _ = ∫ ω, (σ ^ 2 * deriv φ (W ω) - W ω * φ (W ω)) ∂P :=
            integral_congr_ae (ae_of_all _ fun ω ↦ (hφ_ode (W ω)).symm)
        _ = (∫ ω, σ ^ 2 * deriv φ (W ω) ∂P) - ∫ ω, W ω * φ (W ω) ∂P :=
            integral_sub (hdφW_int.const_mul (σ ^ 2)) hWφ_int
    linarith
  have hterm1 : |(∫ ω, σ ^ 2 * deriv φ (W ω) ∂P) - T| ≤
      (Real.sqrt (2 / Real.pi) / σ) *
        ∫ ω, |σ ^ 2 -
          ∫ x, addOneDiff F x (N ω) * u (x, N ω + Measure.dirac x) ∂Λ| ∂P := by
    let G₁ : Ω → ℝ := fun ω ↦ deriv φ (W ω) *
      (σ ^ 2 - ∫ x, addOneDiff F x (N ω) * u (x, N ω + Measure.dirac x) ∂Λ)
    have hdiff_eq : (∫ ω, σ ^ 2 * deriv φ (W ω) ∂P) - T = ∫ ω, G₁ ω ∂P := by
      rw [hT_eq, ← integral_sub (hdφW_int.const_mul (σ ^ 2)) hT_inner_int]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only [G₁]; ring)
    have hint_lhs : Integrable G₁ P :=
      ((hdφW_int.const_mul (σ ^ 2)).sub hT_inner_int).congr
        (ae_of_all _ fun _ ↦ by simp only [G₁, Pi.sub_apply]; ring)
    have hint_rhs : Integrable (fun ω ↦
        |σ ^ 2 - ∫ x, addOneDiff F x (N ω) * u (x, N ω + Measure.dirac x) ∂Λ|) P :=
      ((integrable_const (σ ^ 2)).sub hDF_int.integral_prod_right).norm
    have hnorm1 : |∫ ω, G₁ ω ∂P| ≤ ∫ ω, |G₁ ω| ∂P := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm G₁
    rw [hdiff_eq, ← integral_const_mul]
    exact hnorm1.trans (integral_mono hint_lhs.norm (hint_rhs.const_mul _) fun _ ↦ by
      dsimp only [G₁]; rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hdφ_bdd _) (abs_nonneg _))
  have hterm2 : |T - ∫ ω, W ω * φ (W ω) ∂P| ≤
      (1 / σ ^ 2) *
        ∫ p, |u (p.1, N p.2 + Measure.dirac p.1)| *
          (addOneDiff F p.1 (N p.2)) ^ 2 ∂(Λ.prod P) := by
    let G₂ : X × Ω → ℝ := fun p ↦
      (φ (W p.2 + addOneDiff F p.1 (N p.2)) - φ (W p.2) -
        addOneDiff F p.1 (N p.2) * deriv φ (W p.2)) * u (p.1, N p.2 + Measure.dirac p.1)
    have hdiff_W_int : Integrable (fun p : X × Ω ↦
        (φ (W p.2 + addOneDiff F p.1 (N p.2)) - φ (W p.2)) *
          u (p.1, N p.2 + Measure.dirac p.1)) (Λ.prod P) :=
      (hφFu_add.sub hφFu).congr (ae_of_all _ fun _ ↦ by
        simp only [W, Pi.sub_apply, addOneDiff_apply, add_sub_cancel]; ring)
    have hrem_int : Integrable G₂ (Λ.prod P) :=
      (hdiff_W_int.sub hT_int).congr (ae_of_all _ fun _ ↦ by simp only [G₂, Pi.sub_apply]; ring)
    have hsub_eq : T - ∫ ω, W ω * φ (W ω) ∂P = -∫ p, G₂ p ∂(Λ.prod P) := by
      rw [hWφ_eq, ← integral_sub hT_int hdiff_W_int, ← integral_neg]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only [G₂]; ring)
    have hnorm2 : |∫ p, G₂ p ∂(Λ.prod P)| ≤ ∫ p, |G₂ p| ∂(Λ.prod P) := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm G₂
    rw [hsub_eq, abs_neg, ← integral_const_mul]
    exact hnorm2.trans (integral_mono hrem_int.norm (hDF_sq_int.const_mul _) fun p ↦ by
      dsimp only [G₂]; rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hφ_taylor (W p.2) (addOneDiff F p.1 (N p.2)))
        (abs_nonneg _)).trans_eq (by ring))
  change |(∫ ω, h (W ω) ∂P) - m_γ| ≤ _
  rw [hstein]
  exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)

/-- **General arbitrary-variance `1`-Wasserstein Malliavin–Stein bound for Kabanov–Skorokhod
divergences.** Under the hypotheses of
`IsPoissonRandomMeasure.abs_integral_sub_gaussianReal_of_ae_eq_poissonKabanovInt_le`,
the `1`-Wasserstein distance between `P.map (F ∘ N)` and `gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩`
is bounded by the two Malliavin–Stein discrepancy terms with constants `√(2/π) / σ` and
`1 / σ²`. -/
theorem IsPoissonRandomMeasure.wassersteinEDist_of_ae_eq_poissonKabanovInt_le [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {σ : ℝ} (hσ : 0 < σ)
    {u : X × Measure X → ℝ} (hu : Measurable u) {F : Measure X → ℝ} (hF : Measurable F)
    (hF_ae : ∀ᵐ ω ∂P, F (N ω) = poissonKabanovInt Λ u (N ω))
    (hu_int : Integrable (fun p : X × Ω ↦ u (p.1, N p.2 + Measure.dirac p.1)) (Λ.prod P))
    (hDF_int : Integrable (fun p : X × Ω ↦
      addOneDiff F p.1 (N p.2) * u (p.1, N p.2 + Measure.dirac p.1)) (Λ.prod P))
    (hDF_sq_int : Integrable (fun p : X × Ω ↦
      |u (p.1, N p.2 + Measure.dirac p.1)| * (addOneDiff F p.1 (N p.2)) ^ 2) (Λ.prod P)) :
    TauCeti.wassersteinEDist 1
        (P.map fun ω ↦ F (N ω)) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) ≤
      ENNReal.ofReal
        ((Real.sqrt (2 / Real.pi) / σ) *
          (∫ ω, |σ ^ 2 -
            ∫ x, addOneDiff F x (N ω) * u (x, N ω + Measure.dirac x) ∂Λ| ∂P) +
        (1 / σ ^ 2) *
          ∫ p, |u (p.1, N p.2 + Measure.dirac p.1)| *
            (addOneDiff F p.1 (N p.2)) ^ 2 ∂(Λ.prod P)) := by
  let := hp.isProbabilityMeasure
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let W : Ω → ℝ := fun ω ↦ F (N ω)
  have hW_m : Measurable W := hF.comp hp.measurable
  have hW_int : Integrable W P :=
    (hp.integrable_poissonKabanovInt hu hu_int).congr (hF_ae.mono fun _ hω ↦ hω.symm)
  let : IsProbabilityMeasure (P.map W) :=
    ⟨by rw [Measure.map_apply hW_m MeasurableSet.univ]; simp⟩
  have hmom_W : TauCeti.HasFiniteMoment 1 (P.map W) := hasFiniteMoment_one_map_of_integrable hW_int
  have hmom_γ : TauCeti.HasFiniteMoment 1 (gaussianReal 0 v) := hasFiniteMoment_one_gaussianReal v
  change TauCeti.wassersteinEDist 1 (P.map W) (gaussianReal 0 v) ≤ _
  rw [TauCeti.wassersteinEDist_one_eq_iSup hmom_W hmom_γ]
  refine iSup₂_le fun h hh ↦ ENNReal.ofReal_le_ofReal ?_
  rw [integral_map hW_m.aemeasurable hh.continuous.aestronglyMeasurable]
  exact (le_abs_self _).trans
    (hp.abs_integral_sub_gaussianReal_of_ae_eq_poissonKabanovInt_le hσ hu hF hF_ae hu_int
      hDF_int hDF_sq_int hh)

/-- Coarse `1 / σ` corollary of
`IsPoissonRandomMeasure.wassersteinEDist_of_ae_eq_poissonKabanovInt_le` obtained from
`√(2 / π) ≤ 1`. -/
theorem IsPoissonRandomMeasure.wassersteinEDist_of_ae_eq_poissonKabanovInt_le_one_div
    [SigmaFinite Λ] (hp : IsPoissonRandomMeasure P N Λ) {σ : ℝ} (hσ : 0 < σ)
    {u : X × Measure X → ℝ} (hu : Measurable u) {F : Measure X → ℝ} (hF : Measurable F)
    (hF_ae : ∀ᵐ ω ∂P, F (N ω) = poissonKabanovInt Λ u (N ω))
    (hu_int : Integrable (fun p : X × Ω ↦ u (p.1, N p.2 + Measure.dirac p.1)) (Λ.prod P))
    (hDF_int : Integrable (fun p : X × Ω ↦
      addOneDiff F p.1 (N p.2) * u (p.1, N p.2 + Measure.dirac p.1)) (Λ.prod P))
    (hDF_sq_int : Integrable (fun p : X × Ω ↦
      |u (p.1, N p.2 + Measure.dirac p.1)| * (addOneDiff F p.1 (N p.2)) ^ 2) (Λ.prod P)) :
    TauCeti.wassersteinEDist 1
        (P.map fun ω ↦ F (N ω)) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) ≤
      ENNReal.ofReal
        ((1 / σ) *
          (∫ ω, |σ ^ 2 -
            ∫ x, addOneDiff F x (N ω) * u (x, N ω + Measure.dirac x) ∂Λ| ∂P) +
        (1 / σ ^ 2) *
          ∫ p, |u (p.1, N p.2 + Measure.dirac p.1)| *
            (addOneDiff F p.1 (N p.2)) ^ 2 ∂(Λ.prod P)) := by
  refine (hp.wassersteinEDist_of_ae_eq_poissonKabanovInt_le hσ hu hF hF_ae hu_int hDF_int
    hDF_sq_int).trans (ENNReal.ofReal_le_ofReal ?_)
  have hsqrt : Real.sqrt (2 / Real.pi) ≤ 1 := by
    rw [Real.sqrt_le_one]; exact (div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  have hint_nn :
      0 ≤ ∫ ω, |σ ^ 2 - ∫ x, addOneDiff F x (N ω) * u (x, N ω + Measure.dirac x) ∂Λ| ∂P :=
    integral_nonneg fun _ ↦ abs_nonneg _
  exact add_le_add (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsqrt hσ.le) hint_nn)
    le_rfl

end GeneralMalliavinStein

/-! ### Sharpness and Non-Gaussian Domain-Authentic Witnesses -/

section Witnesses

/-- **Sharpness witness for the `√(2 / π) / σ` constant:** for every `σ > 0`, taking the
nontrivial Poisson random measure on `ℝ` with intensity `volume.restrict (Icc 0 1)` and `u = 0`,
`F = 0` attains exact equality between `W₁(δ₀, N(0, σ²))` and the Malliavin–Stein bound. -/
theorem exists_poisson_malliavin_stein_sharpness_real {σ : ℝ} (hσ : 0 < σ) :
    ∃ (Λ : Measure ℝ) (P : Measure (Measure ℝ)) (u : ℝ × Measure ℝ → ℝ) (F : Measure ℝ → ℝ),
      SigmaFinite Λ ∧ Λ ≠ 0 ∧ IsPoissonRandomMeasure P id Λ ∧ Measurable u ∧ Measurable F ∧
      (∀ᵐ ν ∂P, F ν = poissonKabanovInt Λ u ν) ∧
      Integrable (fun p : ℝ × Measure ℝ ↦ u (p.1, p.2 + Measure.dirac p.1)) (Λ.prod P) ∧
      Integrable (fun p : ℝ × Measure ℝ ↦
        addOneDiff F p.1 p.2 * u (p.1, p.2 + Measure.dirac p.1)) (Λ.prod P) ∧
      Integrable (fun p : ℝ × Measure ℝ ↦
        |u (p.1, p.2 + Measure.dirac p.1)| * (addOneDiff F p.1 p.2) ^ 2) (Λ.prod P) ∧
      TauCeti.wassersteinEDist 1 (P.map F) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) =
        ENNReal.ofReal
          ((Real.sqrt (2 / Real.pi) / σ) *
            (∫ ν, |σ ^ 2 - ∫ x, addOneDiff F x ν * u (x, ν + Measure.dirac x) ∂Λ| ∂P) +
          (1 / σ ^ 2) *
            ∫ p, |u (p.1, p.2 + Measure.dirac p.1)| *
              (addOneDiff F p.1 p.2) ^ 2 ∂(Λ.prod P)) := by
  let A : Set ℝ := Icc (0 : ℝ) 1
  let Λ : Measure ℝ := (volume : Measure ℝ).restrict A
  have hΛA : Λ A = 1 := by dsimp [Λ, A]; rw [Measure.restrict_apply_self, Real.volume_Icc]; norm_num
  have hΛ_ne : Λ ≠ 0 := fun h0 ↦ by rw [h0] at hΛA; simp at hΛA
  have : IsFiniteMeasure Λ := ⟨by
    dsimp only [Λ, A]; rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩
  let P : Measure (Measure ℝ) := Λ.poissonLaw
  have hp : IsPoissonRandomMeasure P id Λ := isPoissonRandomMeasure_poissonLaw Λ
  let := hp.isProbabilityMeasure
  refine ⟨Λ, P, 0, 0, inferInstance, hΛ_ne, hp, measurable_const, measurable_const,
    ae_of_all _ fun ν ↦ (poissonKabanovInt_zero Λ ν).symm, by simp, by simp, by simp, ?_⟩
  have hmap : P.map (0 : Measure ℝ → ℝ) = Measure.dirac (0 : ℝ) := by
    change P.map (fun _ ↦ (0 : ℝ)) = Measure.dirac (0 : ℝ)
    rw [Measure.map_const, measure_univ, one_smul]
  rw [hmap, wassersteinEDist_one_dirac_zero_gaussianReal hσ.le]; congr 1
  simp only [Pi.zero_apply, addOneDiff_zero, mul_zero, integral_zero, sub_zero, abs_zero, zero_mul,
    add_zero, abs_of_pos (sq_pos_of_pos hσ), integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hσ_ne : σ ≠ 0 := hσ.ne'
  field_simp [hσ_ne]

/-- **Nontrivial Kabanov–Skorokhod Malliavin–Stein witness on `ℝ`:** for
`Λ = volume.restrict (Icc 0 1)`, `P = Λ.poissonLaw`, `u(x, _) = (Icc 0 1).indicator 1 x`, and
`F ν = (ν (Icc 0 1)).toReal - 1`, `F` agrees `P`-a.s. with `poissonKabanovInt Λ u`, satisfies all
integrability hypotheses of `wassersteinEDist_of_ae_eq_poissonKabanovInt_le` at `σ = 1`, and obeys
`0 < W₁(P.map F, N(0, 1)) ≤ 1`. -/
theorem exists_poisson_kabanov_stein_bound_real :
    ∃ (Λ : Measure ℝ) (P : Measure (Measure ℝ)) (u : ℝ × Measure ℝ → ℝ) (F : Measure ℝ → ℝ),
      SigmaFinite Λ ∧ IsPoissonRandomMeasure P id Λ ∧ Measurable u ∧ Measurable F ∧
      (∀ᵐ ν ∂P, F ν = poissonKabanovInt Λ u ν) ∧
      Integrable (fun p : ℝ × Measure ℝ ↦ u (p.1, p.2 + Measure.dirac p.1)) (Λ.prod P) ∧
      Integrable (fun p : ℝ × Measure ℝ ↦
        addOneDiff F p.1 p.2 * u (p.1, p.2 + Measure.dirac p.1)) (Λ.prod P) ∧
      Integrable (fun p : ℝ × Measure ℝ ↦
        |u (p.1, p.2 + Measure.dirac p.1)| * (addOneDiff F p.1 p.2) ^ 2) (Λ.prod P) ∧
      0 < TauCeti.wassersteinEDist 1 (P.map F) (gaussianReal 0 1) ∧
      TauCeti.wassersteinEDist 1 (P.map F) (gaussianReal 0 1) ≤ 1 := by
  let A : Set ℝ := Icc (0 : ℝ) 1
  have hA : MeasurableSet A := measurableSet_Icc
  let Λ : Measure ℝ := (volume : Measure ℝ).restrict A
  have hΛA : Λ A = 1 := by dsimp [Λ, A]; rw [Measure.restrict_apply_self, Real.volume_Icc]; norm_num
  have : IsFiniteMeasure Λ := ⟨by
    dsimp only [Λ, A]; rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩
  let P : Measure (Measure ℝ) := Λ.poissonLaw
  have hp : IsPoissonRandomMeasure P id Λ := isPoissonRandomMeasure_poissonLaw Λ
  let := hp.isProbabilityMeasure
  let g : ℝ → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
  have hg_m : Measurable g := measurable_const.indicator hA
  let u : ℝ × Measure ℝ → ℝ := fun p ↦ g p.1
  have hu_m : Measurable u := hg_m.comp measurable_fst
  let F : Measure ℝ → ℝ := fun ν ↦ (ν A).toReal - 1
  have hF_m : Measurable F := ((Measure.measurable_coe hA).ennreal_toReal).sub measurable_const
  have hg_mean : ∫ x, g x ∂Λ = 1 := by
    dsimp only [g]; rw [integral_indicator hA, setIntegral_const, Measure.real, hΛA]; simp
  have hae_fin : ∀ᵐ ν ∂P, ν A < ∞ := hp.ae_lt_top hA (by rw [hΛA]; exact ENNReal.one_lt_top)
  have hF_ae : ∀ᵐ ν ∂P, F ν = poissonKabanovInt Λ u ν := by
    filter_upwards [hae_fin] with ν _
    rw [poissonKabanovInt_apply]; dsimp only [F, u, g]
    rw [integral_indicator hA, setIntegral_const, Measure.real, smul_eq_mul, mul_one,
      show ∫ x, A.indicator (fun _ ↦ (1 : ℝ)) x ∂Λ = 1 from hg_mean]
  have hDF_eq (x : ℝ) (ν : Measure ℝ) (hfin : ν A < ∞) : addOneDiff F x ν = g x := by
    rw [addOneDiff_apply]; dsimp only [F, g]; rw [add_apply, Measure.dirac_apply' _ hA]
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, indicator_of_mem hx, Pi.one_apply,
        ENNReal.toReal_add hfin.ne ENNReal.one_ne_top, ENNReal.toReal_one]; ring
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, add_zero]; ring
  have hDF_bdd (x : ℝ) (ν : Measure ℝ) : |addOneDiff F x ν| ≤ 1 := by
    by_cases hfin : ν A < ∞
    · rw [hDF_eq x ν hfin]; dsimp only [g]; by_cases hx : x ∈ A <;> simp [hx]
    · rw [not_lt, top_le_iff] at hfin
      rw [addOneDiff_apply]; dsimp only [F]; rw [add_apply, hfin, top_add]; simp
  have hg_bdd (x : ℝ) : |g x| ≤ 1 := by dsimp only [g]; by_cases hx : x ∈ A <;> simp [hx]
  have hu_int :
      Integrable (fun p : ℝ × Measure ℝ ↦ u (p.1, p.2 + Measure.dirac p.1)) (Λ.prod P) :=
    Integrable.of_bound (hg_m.comp measurable_fst).aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hg_bdd p.1)
  have hDF_int : Integrable (fun p : ℝ × Measure ℝ ↦
      addOneDiff F p.1 p.2 * u (p.1, p.2 + Measure.dirac p.1)) (Λ.prod P) :=
    Integrable.of_bound ((Measurable.addOneDiff hF_m).mul
      (hg_m.comp measurable_fst)).aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hDF_bdd p.1 p.2) (hg_bdd p.1) (abs_nonneg _) zero_le_one).trans_eq
          (mul_one 1))
  have hDF_sq_int : Integrable (fun p : ℝ × Measure ℝ ↦
      |u (p.1, p.2 + Measure.dirac p.1)| * (addOneDiff F p.1 p.2) ^ 2) (Λ.prod P) :=
    Integrable.of_bound (((hg_m.comp measurable_fst).norm).mul
      ((Measurable.addOneDiff hF_m).pow_const 2)).aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (sq_nonneg (addOneDiff F p.1 p.2))]
        have hd1 : (addOneDiff F p.1 p.2) ^ 2 ≤ 1 := by
          rw [← sq_abs]; nlinarith [hDF_bdd p.1 p.2, abs_nonneg (addOneDiff F p.1 p.2)]
        exact (mul_le_mul (hg_bdd p.1) hd1 (sq_nonneg _) zero_le_one).trans_eq (mul_one 1))
  have hle : TauCeti.wassersteinEDist 1 (P.map F) (gaussianReal 0 1) ≤ 1 := by
    have hbound := hp.wassersteinEDist_of_ae_eq_poissonKabanovInt_le (σ := 1) zero_lt_one
      hu_m hF_m hF_ae hu_int hDF_int hDF_sq_int
    dsimp only [id_eq] at hbound
    have hvar_eq : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = (1 : ℝ≥0) := by ext; norm_num
    rw [show gaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ = gaussianReal 0 1 from
      congrArg (gaussianReal 0) hvar_eq] at hbound
    have hterm1 :
        ∫ ν, |(1 : ℝ) ^ 2 - ∫ x, addOneDiff F x ν * u (x, ν + Measure.dirac x) ∂Λ| ∂P = 0 := by
      have hae0 : (fun ν ↦
          |(1 : ℝ) ^ 2 - ∫ x, addOneDiff F x ν * u (x, ν + Measure.dirac x) ∂Λ|) =ᵐ[P] 0 :=
        hae_fin.mono fun ν hfin ↦ by
          dsimp only [Pi.zero_apply]
          have hinner : (fun x ↦ addOneDiff F x ν * u (x, ν + Measure.dirac x)) = g := by
            ext x; rw [hDF_eq x ν hfin]; dsimp only [u, g]; by_cases hx : x ∈ A <;> simp [hx]
          rw [hinner, hg_mean]; simp
      rw [integral_congr_ae hae0, Pi.zero_def, integral_zero]
    have hterm2 : ∫ p, |u (p.1, p.2 + Measure.dirac p.1)| *
        (addOneDiff F p.1 p.2) ^ 2 ∂(Λ.prod P) = 1 := by
      rw [integral_prod_symm _ hDF_sq_int]
      have hae1 : (fun ν ↦ ∫ x, |u (x, ν + Measure.dirac x)| * (addOneDiff F x ν) ^ 2 ∂Λ) =ᵐ[P]
          fun _ ↦ (1 : ℝ) :=
        hae_fin.mono fun ν hfin ↦ by
          dsimp only
          have hinner : (fun x ↦ |u (x, ν + Measure.dirac x)| * (addOneDiff F x ν) ^ 2) = g := by
            ext x; rw [hDF_eq x ν hfin]; dsimp only [u, g]; by_cases hx : x ∈ A <;> simp [hx]
          rw [hinner, hg_mean]
      rw [integral_congr_ae hae1, integral_const, probReal_univ, smul_eq_mul, mul_one]
    rw [hterm1, hterm2] at hbound
    simpa only [mul_zero, zero_add, one_pow, div_one, one_mul, ENNReal.ofReal_one] using hbound
  have hpos : 0 < TauCeti.wassersteinEDist 1 (P.map F) (gaussianReal 0 1) := by
    let : IsProbabilityMeasure (P.map F) :=
      ⟨by rw [Measure.map_apply hF_m MeasurableSet.univ]; simp⟩
    rw [pos_iff_ne_zero]; intro hzero
    have heq_law : P.map F = gaussianReal 0 1 :=
      (TauCeti.wassersteinEDist_eq_zero_iff one_ne_zero ENNReal.one_ne_top
        (P.map F) (gaussianReal 0 1)).mp hzero
    have hmass_γ : (gaussianReal 0 1) {(-1 : ℝ)} = 0 := by
      let := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
      exact measure_singleton (-1 : ℝ)
    have hmass_F : (P.map F) {(-1 : ℝ)} ≠ 0 := by
      rw [Measure.map_apply hF_m (measurableSet_singleton (-1 : ℝ))]
      have hsub : {ν : Measure ℝ | id ν A = 0} ⊆ F ⁻¹' {(-1 : ℝ)} := fun ν hν ↦ by
        change (ν A).toReal - 1 = -1; have hνA : ν A = 0 := hν; simp [hνA]
      have hvoid : P {ν : Measure ℝ | id ν A = 0} = (ENNReal.expNeg 1 : ℝ≥0∞) := by
        rw [← Measure.voidProb_def, hp.voidProb_eq hA, hΛA]
      exact fun h0 ↦ (by simp : (ENNReal.expNeg 1 : ℝ≥0∞) ≠ 0) (hvoid ▸ measure_mono_null hsub h0)
    exact hmass_F (heq_law ▸ hmass_γ)
  exact ⟨Λ, P, u, F, inferInstance, hp, hu_m, hF_m, hF_ae,
    hu_int, hDF_int, hDF_sq_int, hpos, hle⟩
end Witnesses
end TauCeti.Probability
