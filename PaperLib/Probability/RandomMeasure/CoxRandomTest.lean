module

public import PaperLib.Probability.RandomMeasure.CoxProcess

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.RandomMeasure.Determination

/-!
# Parameter-Directed Poisson Processes, Disintegration, and Random-Set Void Probabilities

This module extends `PaperLib.Probability.RandomMeasure.CoxProcess` with:

1. **Parameter-Directed Poisson Processes (`ProbabilityTheory.IsDirectedPoisson`)**:
   A triple `(N, ξ, Λ)` where `N : Ω → Measure X` is conditionally a Poisson random measure with
   intensity `Λ (ξ ω)` given an auxiliary directing random element `ξ : Ω → Ω₀`. This strictly
   refines `ProbabilityTheory.IsCoxProcess P N (Λ ∘ ξ)` when `Λ` is not injective.
2. **Joint Law Determination on Finite-Intensity Regions**:
   Whenever `(N, ξ, Λ)` is directed Poisson and `Λ (ξ ω) B < ∞` almost surely on a measurable set
   `B ⊆ X`, the joint law of `(ξ, (N ·).restrict B)` equals `(P.map ξ).compProd κ`, where `κ`
   samples from `Kernel.finitePoisson X` along `ω₀ ↦ (Λ ω₀).restrict B`.
3. **Random-Test Laplace and Random-Set Void Identities**:
   Extension of the Cox Laplace functional to jointly measurable tests `F : Ω₀ × X → ℝ≥0∞` on
   `Set.univ ×ˢ B`, yielding the exact conditional void-probability formula
   `P {ω | N ω {x | (ξ ω, x) ∈ E} = 0} = ∫⁻ ω, ENNReal.expNeg (Λ (ξ ω) {x | (ξ ω, x) ∈ E}) ∂P`
   (and its real-valued Bochner integral counterpart) for jointly measurable random sets `E`.

## Main declarations

- `ProbabilityTheory.IsDirectedPoisson`, `ProbabilityTheory.isDirectedPoisson_def`,
  `ProbabilityTheory.isDirectedPoisson_iff`, `ProbabilityTheory.IsDirectedPoisson.isCoxProcess`,
  `ProbabilityTheory.isDirectedPoisson_kernel_id_iff`,
  `ProbabilityTheory.IsDirectedPoisson.restrict`, `ProbabilityTheory.IsDirectedPoisson.map`,
  `ProbabilityTheory.isDirectedPoisson_compProd_finitePoisson`,
  `ProbabilityTheory.isDirectedPoisson_compProd_partition`.
- `ProbabilityTheory.IsDirectedPoisson.map_prod_restrict_eq_compProd_finitePoisson`,
  `ProbabilityTheory.IsDirectedPoisson.lintegral_mul_expNeg_prod`,
  `ProbabilityTheory.IsDirectedPoisson.voidProb_randomSet_eq`,
  `ProbabilityTheory.IsDirectedPoisson.measureReal_void_randomSet_eq`.
- `ProbabilityTheory.IsCoxProcess.lintegral_mul_expNeg_prod`,
  `ProbabilityTheory.IsCoxProcess.voidProb_randomSet_eq`,
  `ProbabilityTheory.IsCoxProcess.measureReal_void_randomSet_eq`.
- `ProbabilityTheory.exists_isDirectedPoisson_real`,
  `ProbabilityTheory.not_isDirectedPoisson_dirac_real`.

## References

* Gourab Ghatak, Sanjoy Kumar Jhawar, Martin Haenggi, *Line-constrained nearest-neighbor
  distance distributions and two-turn bounds for Poisson line Cox processes*, arXiv:2411.16441
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

section DirectedPoisson

variable {Ω Ω₀ X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀] [MeasurableSpace X]
  [MeasurableSpace Y] {P : Measure Ω} {N : Ω → Measure X} {ξ : Ω → Ω₀} {Λ : Ω₀ → Measure X}

/-- A triple `(N, ξ, Λ)` is a **parameter-directed Poisson process** under `P` if `P` is a
probability measure, `N`, `ξ`, and `Λ` are measurable, and `ξ`-weighted Laplace functionals match
the conditional Poisson transforms with directing intensity `Λ (ξ ω)`. -/
@[expose] def IsDirectedPoisson (P : Measure Ω) (N : Ω → Measure X) (ξ : Ω → Ω₀)
    (Λ : Ω₀ → Measure X) : Prop :=
  IsProbabilityMeasure P ∧ Measurable N ∧ Measurable ξ ∧ Measurable Λ ∧
    ∀ (h : Ω₀ → ℝ≥0∞), Measurable h → ∀ (f : X → ℝ≥0∞), Measurable f →
      ∫⁻ ω, h (ξ ω) * (ENNReal.expNeg (∫⁻ x, f x ∂N ω) : ℝ≥0∞) ∂P =
        ∫⁻ ω, h (ξ ω) *
          (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂Λ (ξ ω)) : ℝ≥0∞) ∂P

/-- Definitional equation for `ProbabilityTheory.IsDirectedPoisson`. -/
theorem isDirectedPoisson_def (P : Measure Ω) (N : Ω → Measure X) (ξ : Ω → Ω₀)
    (Λ : Ω₀ → Measure X) :
    IsDirectedPoisson P N ξ Λ =
      (IsProbabilityMeasure P ∧ Measurable N ∧ Measurable ξ ∧ Measurable Λ ∧
        ∀ (h : Ω₀ → ℝ≥0∞), Measurable h → ∀ (f : X → ℝ≥0∞), Measurable f →
          ∫⁻ ω, h (ξ ω) * (ENNReal.expNeg (∫⁻ x, f x ∂N ω) : ℝ≥0∞) ∂P =
            ∫⁻ ω, h (ξ ω) *
              (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂Λ (ξ ω)) :
                ℝ≥0∞) ∂P) :=
  rfl

/-- Logical characterization of `ProbabilityTheory.IsDirectedPoisson`. -/
@[simp, grind =]
theorem isDirectedPoisson_iff :
    IsDirectedPoisson P N ξ Λ ↔
      IsProbabilityMeasure P ∧ Measurable N ∧ Measurable ξ ∧ Measurable Λ ∧
        ∀ (h : Ω₀ → ℝ≥0∞), Measurable h → ∀ (f : X → ℝ≥0∞), Measurable f →
          ∫⁻ ω, h (ξ ω) * (ENNReal.expNeg (∫⁻ x, f x ∂N ω) : ℝ≥0∞) ∂P =
            ∫⁻ ω, h (ξ ω) *
              (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂Λ (ξ ω)) :
                ℝ≥0∞) ∂P :=
  Iff.rfl

/-- The sample-space measure of a parameter-directed Poisson process is a probability measure. -/
theorem IsDirectedPoisson.isProbabilityMeasure (h : IsDirectedPoisson P N ξ Λ) :
    IsProbabilityMeasure P := h.1

/-- The point-process component `N` of a parameter-directed Poisson process is measurable. -/
@[fun_prop] theorem IsDirectedPoisson.measurable_left (h : IsDirectedPoisson P N ξ Λ) :
    Measurable N := h.2.1

/-- The directing parameter `ξ` of a parameter-directed Poisson process is measurable. -/
@[fun_prop] theorem IsDirectedPoisson.measurable_param (h : IsDirectedPoisson P N ξ Λ) :
    Measurable ξ := h.2.2.1

/-- The intensity kernel `Λ` of a parameter-directed Poisson process is measurable. -/
@[fun_prop] theorem IsDirectedPoisson.measurable_kernel (h : IsDirectedPoisson P N ξ Λ) :
    Measurable Λ := h.2.2.2.1

/-- Joint `ξ`-weighted Laplace functional identity of a parameter-directed Poisson process. -/
theorem IsDirectedPoisson.lintegral_mul_expNeg (hDP : IsDirectedPoisson P N ξ Λ)
    {h : Ω₀ → ℝ≥0∞} (hh : Measurable h) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, h (ξ ω) * (ENNReal.expNeg (∫⁻ x, f x ∂N ω) : ℝ≥0∞) ∂P =
      ∫⁻ ω, h (ξ ω) *
        (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂Λ (ξ ω)) : ℝ≥0∞) ∂P :=
  hDP.2.2.2.2 h hh f hf

/-- Every parameter-directed Poisson process `(N, ξ, Λ)` induces a directed Cox process
`(N, Λ ∘ ξ)`. -/
theorem IsDirectedPoisson.isCoxProcess (hDP : IsDirectedPoisson P N ξ Λ) :
    IsCoxProcess P N (Λ ∘ ξ) := by
  refine isCoxProcess_iff.mpr ⟨hDP.isProbabilityMeasure, hDP.measurable_left,
    hDP.measurable_kernel.comp hDP.measurable_param, fun h hh f hf ↦ ?_⟩
  exact hDP.lintegral_mul_expNeg (hh.comp hDP.measurable_kernel) hf

/-- A directed Cox process `(N, Λ)` is equivalently a parameter-directed Poisson process with
parameter `Λ` and identity kernel `id`. -/
theorem isDirectedPoisson_kernel_id_iff {Λ : Ω → Measure X} :
    IsDirectedPoisson P N Λ id ↔ IsCoxProcess P N Λ := by
  simp [isDirectedPoisson_iff, isCoxProcess_iff, measurable_id]

/-- Restriction permanence of `IsDirectedPoisson` to a measurable set `B`. -/
theorem IsDirectedPoisson.restrict (hDP : IsDirectedPoisson P N ξ Λ) {B : Set X}
    (hB : MeasurableSet B) :
    IsDirectedPoisson P (fun ω ↦ (N ω).restrict B) ξ (fun ω₀ ↦ (Λ ω₀).restrict B) := by
  have hm_res := Measure.measurable_restrict_const hB
  refine isDirectedPoisson_iff.mpr ⟨hDP.isProbabilityMeasure, hm_res.comp hDP.measurable_left,
    hDP.measurable_param, hm_res.comp hDP.measurable_kernel, fun h hh f hf ↦ ?_⟩
  have hind (x : X) : 1 - (ENNReal.expNeg (B.indicator f x) : ℝ≥0∞) =
      B.indicator (fun y ↦ 1 - (ENNReal.expNeg (f y) : ℝ≥0∞)) x := by
    by_cases hx : x ∈ B <;> simp [hx]
  have h1 := hDP.lintegral_mul_expNeg hh (hf.indicator hB)
  simp_rw [lintegral_indicator hB, hind, lintegral_indicator hB] at h1
  exact h1

/-- Pushforward permanence of `IsDirectedPoisson` along a measurable map `q : X → Y`. -/
theorem IsDirectedPoisson.map (hDP : IsDirectedPoisson P N ξ Λ) {q : X → Y}
    (hq : Measurable q) :
    IsDirectedPoisson P (fun ω ↦ (N ω).map q) ξ (fun ω₀ ↦ (Λ ω₀).map q) := by
  refine isDirectedPoisson_iff.mpr ⟨hDP.isProbabilityMeasure,
    (Measure.measurable_map q hq).comp hDP.measurable_left, hDP.measurable_param,
    (Measure.measurable_map q hq).comp hDP.measurable_kernel, fun h hh f hf ↦ ?_⟩
  simp_rw [lintegral_map hf hq,
    lintegral_map (by fun_prop : Measurable fun y ↦ 1 - (ENNReal.expNeg (f y) : ℝ≥0∞)) hq]
  exact hDP.lintegral_mul_expNeg hh (hf.comp hq)

/-- **Canonical Markov-kernel realization** for `IsDirectedPoisson`: when `Λ ω₀ Set.univ < ∞`
almost surely under `P₀`, `(Prod.snd, Prod.fst, Λ)` is directed Poisson under
`P₀.compProd ((Kernel.finitePoisson X).comap Λ hΛ)`. -/
theorem isDirectedPoisson_compProd_finitePoisson {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {Λ : Ω₀ → Measure X} (hΛ : Measurable Λ) (hfin : ∀ᵐ ω₀ ∂P₀, Λ ω₀ univ < ∞) :
    IsDirectedPoisson (P₀.compProd ((Kernel.finitePoisson X).comap Λ hΛ))
      Prod.snd Prod.fst Λ := by
  refine isDirectedPoisson_iff.mpr ⟨inferInstance, measurable_snd, measurable_fst, hΛ, ?_⟩
  intro h hh f hf
  have hmL : Measurable fun p : Ω₀ × Measure X ↦
      h p.1 * (ENNReal.expNeg (∫⁻ x, f x ∂p.2) : ℝ≥0∞) := by fun_prop
  have hmR : Measurable fun p : Ω₀ × Measure X ↦
      h p.1 * (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂Λ p.1) : ℝ≥0∞) := by
    fun_prop
  rw [Measure.lintegral_compProd hmL, Measure.lintegral_compProd hmR]
  refine lintegral_congr_ae (hfin.mono fun ω₀ hω₀ ↦ ?_)
  let : IsFiniteMeasure (Λ ω₀) := ⟨hω₀⟩
  have hlap := Measure.laplaceFunctional_finitePoissonLawOf (Λ ω₀) hf
  rw [Measure.laplaceFunctional_def] at hlap
  simp only [id_eq] at hlap
  dsimp only
  rw [Kernel.comap_apply, Kernel.finitePoisson_apply,
    lintegral_const_mul _ (Measure.measurable_expNeg_lintegral (N := fun η ↦ η)
      measurable_id hf),
    hlap, lintegral_const, measure_univ, mul_one]

/-- **Canonical σ-finite Markov-kernel realization** for `IsDirectedPoisson`: if `E : ℕ → Set X`
is a measurable partition of `Set.univ` such that `Λ ω₀ (E n) < ∞` almost surely under `P₀`, then
there exists a Markov kernel `κ` such that `(Prod.snd, Prod.fst, Λ)` is directed Poisson under
`P₀.compProd κ`. -/
theorem isDirectedPoisson_compProd_partition {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {Λ : Ω₀ → Measure X} (hΛ : Measurable Λ) {E : ℕ → Set X}
    (hE_meas : ∀ n, MeasurableSet (E n)) (hE_disj : Pairwise (Disjoint on E))
    (hE_union : ⋃ n, E n = univ) (hfin : ∀ᵐ ω₀ ∂P₀, ∀ n : ℕ, Λ ω₀ (E n) < ∞) :
    ∃ (κ : Kernel Ω₀ (Measure X)),
      IsMarkovKernel κ ∧ IsDirectedPoisson (P₀.compProd κ) Prod.snd Prod.fst Λ := by
  let piece (n : ℕ) (ω₀ : Ω₀) : Measure (Measure X) :=
    ((Λ ω₀).restrict (E n)).finitePoissonLawOf
  have hpiece_meas (n : ℕ) : Measurable (piece n) :=
    Measure.measurable_finitePoissonLawOf.comp
      ((Measure.measurable_restrict_const (hE_meas n)).comp hΛ)
  have hpiece_prob (n : ℕ) (ω₀ : Ω₀) : IsProbabilityMeasure (piece n ω₀) :=
    Measure.instIsProbabilityMeasureFinitePoissonLawOf _
  let pieceProb (n : ℕ) (ω₀ : Ω₀) : ProbabilityMeasure (Measure X) :=
    ⟨piece n ω₀, hpiece_prob n ω₀⟩
  have hpieceProb_meas : Measurable (fun (ω₀ : Ω₀) (n : ℕ) ↦ pieceProb n ω₀) :=
    Measurable.of_eval fun n ↦ (hpiece_meas n).subtype_mk
  let κ_fun : Ω₀ → Measure (Measure X) := fun ω₀ ↦
    (Measure.infinitePi fun n ↦ piece n ω₀).map Measure.sum
  have hκ_meas : Measurable κ_fun :=
    (Measure.measurable_map Measure.sum Measure.measurable_sum).comp
      (TauCeti.MeasureTheory.measurable_infinitePi.comp hpieceProb_meas)
  have hκ_markov : IsMarkovKernel (⟨κ_fun, hκ_meas⟩ : Kernel Ω₀ (Measure X)) :=
    ⟨fun ω₀ ↦ ⟨by
      have huniv : (univ : Set (ℕ → Measure X)) = pi (∅ : Finset ℕ) (fun _ ↦ univ) := by simp
      dsimp only [Kernel.coe_mk, κ_fun]
      rw [Measure.map_apply Measure.measurable_sum .univ, preimage_univ, huniv,
        Measure.infinitePi_pi _ (fun _ h ↦ False.elim (Finset.notMem_empty _ h)),
        Finset.prod_empty]⟩⟩
  refine ⟨⟨κ_fun, hκ_meas⟩, hκ_markov, ?_⟩
  refine isDirectedPoisson_iff.mpr ⟨inferInstance, measurable_snd, measurable_fst, hΛ, ?_⟩
  intro h hh f hf
  have hmL : Measurable fun p : Ω₀ × Measure X ↦
      h p.1 * (ENNReal.expNeg (∫⁻ x, f x ∂p.2) : ℝ≥0∞) := by fun_prop
  have hmR : Measurable fun p : Ω₀ × Measure X ↦
      h p.1 * (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂Λ p.1) : ℝ≥0∞) := by
    fun_prop
  rw [Measure.lintegral_compProd hmL, Measure.lintegral_compProd hmR]
  refine lintegral_congr_ae (hfin.mono fun ω₀ hω₀ ↦ ?_)
  dsimp only [Kernel.coe_mk, κ_fun]
  rw [lintegral_const_mul _ (Measure.measurable_expNeg_lintegral (N := fun η ↦ η) measurable_id hf),
    lintegral_const, measure_univ, mul_one]
  congr 1
  have hL (n : ℕ) :
      (Measure.infinitePi fun k ↦ piece k ω₀).laplaceFunctional (fun η ↦ η n) f =
        (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞)
          ∂((Λ ω₀).restrict (E n))) : ℝ≥0∞) := by
    have _ : IsFiniteMeasure ((Λ ω₀).restrict (E n)) :=
      isFiniteMeasure_restrict.mpr (hω₀ n).ne
    calc
      _ = (piece n ω₀).laplaceFunctional id f := by
        simpa only [Measure.laplaceFunctional_def, Function.comp_apply, id_eq] using
          (measurePreserving_eval_infinitePi (fun k ↦ piece k ω₀) n).lintegral_comp
            (Measure.measurable_expNeg_lintegral measurable_id hf)
      _ = _ := Measure.laplaceFunctional_finitePoissonLawOf _ hf
  have hsum := (iIndepFun_infinitePi (fun _ : ℕ ↦ measurable_id)).laplaceFunctional_sum_eq_expNeg
    (fun n ↦ measurable_pi_apply n) hf hL
  have hmeas_sum : Measure.sum (fun n ↦ (Λ ω₀).restrict (E n)) = Λ ω₀ := by
    ext A hA
    rw [Measure.sum_apply _ hA]
    simp_rw [Measure.restrict_apply hA]
    rw [← measure_iUnion (fun i j hij ↦ (hE_disj hij).mono inf_le_right inf_le_right)
      (fun n ↦ hA.inter (hE_meas n)), ← inter_iUnion, hE_union, inter_univ]
  rw [hmeas_sum] at hsum
  have hmap_lap : ((Measure.infinitePi fun k ↦ piece k ω₀).map Measure.sum).laplaceFunctional id f =
      (Measure.infinitePi fun k ↦ piece k ω₀).laplaceFunctional Measure.sum f :=
    Measure.laplaceFunctional_map _ Measure.measurable_sum measurable_id hf
  rw [Measure.laplaceFunctional_def] at hmap_lap
  simpa only [id_eq] using hmap_lap.trans hsum

end DirectedPoisson

section DisintegrationAndRandomTest

variable {Ω Ω₀ X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {ξ : Ω → Ω₀} {Λ : Ω₀ → Measure X}

/-- **Joint law determination on finite-intensity sets.** If `(N, ξ, Λ)` is directed Poisson and
`Λ (ξ ω) B < ∞` almost surely, then `(ξ, (N ·).restrict B)` has joint distribution
`(P.map ξ).compProd ((Kernel.finitePoisson X).comap (fun ω₀ ↦ (Λ ω₀).restrict B) hΛB)`. -/
theorem IsDirectedPoisson.map_prod_restrict_eq_compProd_finitePoisson
    (hDP : IsDirectedPoisson P N ξ Λ) {B : Set X} (hB : MeasurableSet B)
    (hfin : ∀ᵐ ω ∂P, Λ (ξ ω) B < ∞) :
    P.map (fun ω ↦ (ξ ω, (N ω).restrict B)) =
      (P.map ξ).compProd ((Kernel.finitePoisson X).comap (fun ω₀ ↦ (Λ ω₀).restrict B)
        ((Measure.measurable_restrict_const hB).comp hDP.measurable_kernel)) := by
  let := hDP.isProbabilityMeasure
  let ΛB : Ω₀ → Measure X := fun ω₀ ↦ (Λ ω₀).restrict B
  let NB : Ω → Measure X := fun ω ↦ (N ω).restrict B
  have hΛB : Measurable ΛB := (Measure.measurable_restrict_const hB).comp hDP.measurable_kernel
  have hNB : Measurable NB := (Measure.measurable_restrict_const hB).comp hDP.measurable_left
  have hDPB : IsDirectedPoisson P NB ξ ΛB := hDP.restrict hB
  let Q₁ : Measure (Ω₀ × Measure X) := P.map (fun ω ↦ (ξ ω, NB ω))
  let Q₂ : Measure (Ω₀ × Measure X) := (P.map ξ).compProd ((Kernel.finitePoisson X).comap ΛB hΛB)
  have hfin_map : ∀ᵐ ω₀ ∂(P.map ξ), ΛB ω₀ univ < ∞ := by
    rw [ae_map_iff hDP.measurable_param.aemeasurable]
    · filter_upwards [hfin] with ω hω
      simpa [ΛB, Measure.restrict_apply_univ] using hω
    · exact measurableSet_lt ((Measure.measurable_coe .univ).comp hΛB) measurable_const
  have hDP₂ : IsDirectedPoisson Q₂ Prod.snd Prod.fst ΛB :=
    isDirectedPoisson_compProd_finitePoisson hΛB hfin_map
  refine Measure.ext_prod fun {S} {T} hS hT ↦ ?_
  let μ₁ : Measure (Measure X) := (Q₁.restrict (S ×ˢ univ)).map Prod.snd
  let μ₂ : Measure (Measure X) := (Q₂.restrict (S ×ˢ univ)).map Prod.snd
  have hμ₁_apply (U : Set (Measure X)) (hU : MeasurableSet U) : μ₁ U = Q₁ (S ×ˢ U) := by
    rw [Measure.map_apply measurable_snd hU, Measure.restrict_apply (hU.preimage measurable_snd)]
    have heq : Prod.snd ⁻¹' U ∩ (S ×ˢ univ) = S ×ˢ U := by
      ext ⟨ω₀, η⟩; simp [and_comm]
    rw [heq]
  have hμ₂_apply (U : Set (Measure X)) (hU : MeasurableSet U) : μ₂ U = Q₂ (S ×ˢ U) := by
    rw [Measure.map_apply measurable_snd hU, Measure.restrict_apply (hU.preimage measurable_snd)]
    have heq : Prod.snd ⁻¹' U ∩ (S ×ˢ univ) = S ×ˢ U := by
      ext ⟨ω₀, η⟩; simp [and_comm]
    rw [heq]
  have hμ₁_fin : IsFiniteMeasure μ₁ := by
    refine ⟨?_⟩
    rw [hμ₁_apply .univ .univ]
    exact measure_lt_top Q₁ _
  have hμ_eq : μ₁ = μ₂ := by
    have hmap := Measure.map_eq_of_laplaceFunctional_eq (P := μ₁) (Q := μ₂)
      measurable_id.aemeasurable measurable_id.aemeasurable fun f hf ↦ ?_
    · simpa using hmap
    · have hm_exp : Measurable fun η : Measure X ↦ (ENNReal.expNeg (∫⁻ x, f x ∂η) : ℝ≥0∞) :=
        Measure.measurable_expNeg_lintegral measurable_id hf
      have hL₁ : μ₁.laplaceFunctional id f =
          ∫⁻ ω, S.indicator 1 (ξ ω) * (ENNReal.expNeg (∫⁻ x, f x ∂NB ω) : ℝ≥0∞) ∂P := by
        simp only [Measure.laplaceFunctional_def, id_eq, μ₁]
        rw [lintegral_map hm_exp measurable_snd]
        change ∫⁻ p, (ENNReal.expNeg (∫⁻ x, f x ∂p.2) : ℝ≥0∞) ∂Q₁.restrict (S ×ˢ univ) = _
        have hm_ind : Measurable ((S ×ˢ univ).indicator
            fun p : Ω₀ × Measure X ↦ (ENNReal.expNeg (∫⁻ x, f x ∂p.2) : ℝ≥0∞)) :=
          (hm_exp.comp measurable_snd).indicator (hS.prod .univ)
        rw [← lintegral_indicator (hS.prod .univ),
          lintegral_map hm_ind (hDP.measurable_param.prodMk hNB)]
        refine lintegral_congr fun ω ↦ ?_
        by_cases hω : ξ ω ∈ S <;> simp [hω]
      have hL₂ : μ₂.laplaceFunctional id f =
          ∫⁻ ω, S.indicator 1 (ξ ω) *
            (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂ΛB (ξ ω)) : ℝ≥0∞) ∂P := by
        simp only [Measure.laplaceFunctional_def, id_eq, μ₂]
        rw [lintegral_map hm_exp measurable_snd]
        change ∫⁻ p, (ENNReal.expNeg (∫⁻ x, f x ∂p.2) : ℝ≥0∞) ∂Q₂.restrict (S ×ˢ univ) = _
        rw [← lintegral_indicator (hS.prod .univ)]
        have hstep := hDP₂.lintegral_mul_expNeg (measurable_one.indicator hS) hf
        have hcongrL :
            (fun p : Ω₀ × Measure X ↦ S.indicator 1 p.1 *
              (ENNReal.expNeg (∫⁻ x, f x ∂p.2) : ℝ≥0∞)) =
            (S ×ˢ univ).indicator
              (fun p : Ω₀ × Measure X ↦ (ENNReal.expNeg (∫⁻ x, f x ∂p.2) : ℝ≥0∞)) := by
          ext ⟨ω₀, η⟩; by_cases hω₀ : ω₀ ∈ S <;> simp [hω₀]
        rw [← hcongrL, hstep]
        have hmR : Measurable fun ω₀ : Ω₀ ↦ S.indicator 1 ω₀ *
            (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂ΛB ω₀) : ℝ≥0∞) :=
          (measurable_one.indicator hS).mul
            (Measure.measurable_expNeg_lintegral hΛB (by fun_prop))
        change ∫⁻ p : Ω₀ × Measure X, _ ∂Q₂ = _
        have hfst : Q₂.map Prod.fst = P.map ξ := Measure.fst_compProd (P.map ξ) _
        rw [← lintegral_map hmR measurable_fst, hfst, lintegral_map hmR hDP.measurable_param]
      rw [hL₁, hL₂]
      exact hDPB.lintegral_mul_expNeg (measurable_one.indicator hS) hf
  rw [← hμ₁_apply T hT, ← hμ₂_apply T hT, hμ_eq]

private lemma measurable_finEval_set (E : Set (Ω₀ × X)) (hE : MeasurableSet E) :
    Measurable fun p : Ω₀ × Measure X ↦
      if p.2 univ < ∞ then p.2 {x | (p.1, x) ∈ E} else 0 := by
  let C : ∀ s : Set (Ω₀ × X), MeasurableSet s → Prop := fun s _ ↦
    Measurable fun p : Ω₀ × Measure X ↦ if p.2 univ < ∞ then p.2 {x | (p.1, x) ∈ s} else 0
  have hfin_set : MeasurableSet {η : Measure X | η univ < ∞} :=
    measurableSet_lt (Measure.measurable_coe .univ) measurable_const
  refine MeasurableSpace.induction_on_inter
      (m := Prod.instMeasurableSpace) (C := C)
      generateFrom_prod.symm isPiSystem_prod ?_ ?_ ?_ ?_ E hE
  · dsimp [C]; simp [measurable_const]
  · rintro _ ⟨A, hA, D, hD, rfl⟩
    dsimp [C]
    have hfun : (fun p : Ω₀ × Measure X ↦
        if p.2 univ < ∞ then p.2 {x | (p.1, x) ∈ A ×ˢ D} else 0) =
        fun p ↦ if p.2 univ < ∞ then A.indicator 1 p.1 * p.2 D else 0 := by
      ext ⟨ω₀, η⟩
      by_cases hη : η univ < ∞ <;> by_cases hω : ω₀ ∈ A <;> simp [hη, hω]
    rw [hfun]
    exact Measurable.ite (hfin_set.preimage measurable_snd)
      (((measurable_one.indicator hA).comp measurable_fst).mul
        ((Measure.measurable_coe hD).comp measurable_snd))
      measurable_const
  · intro s hs hC
    dsimp [C] at hC ⊢
    have hfun : (fun p : Ω₀ × Measure X ↦
        if p.2 univ < ∞ then p.2 {x | (p.1, x) ∈ sᶜ} else 0) =
        fun p ↦ (if p.2 univ < ∞ then p.2 univ else 0) -
          (if p.2 univ < ∞ then p.2 {x | (p.1, x) ∈ s} else 0) := by
      ext ⟨ω₀, η⟩
      by_cases hη : η univ < ∞
      · simp only [hη, ↓reduceIte, mem_compl_iff]
        have hsx : MeasurableSet {x | (ω₀, x) ∈ s} := measurable_prodMk_left hs
        have hlt : η {x | (ω₀, x) ∈ s} < ∞ := lt_of_le_of_lt (measure_mono (subset_univ _)) hη
        rw [show {x | (ω₀, x) ∉ s} = {x | (ω₀, x) ∈ s}ᶜ from rfl,
          measure_compl hsx hlt.ne]
      · simp [hη]
    rw [hfun]
    have huniv : Measurable fun p : Ω₀ × Measure X ↦
        if p.2 univ < ∞ then p.2 univ else 0 :=
      Measurable.ite (hfin_set.preimage measurable_snd)
        ((Measure.measurable_coe .univ).comp measurable_snd) measurable_const
    exact huniv.sub hC
  · intro f hdisj hf hC
    dsimp [C] at hC ⊢
    have hfun : (fun p : Ω₀ × Measure X ↦
        if p.2 univ < ∞ then p.2 {x | (p.1, x) ∈ ⋃ i, f i} else 0) =
        fun p ↦ ∑' i, (if p.2 univ < ∞ then p.2 {x | (p.1, x) ∈ f i} else 0) := by
      ext ⟨ω₀, η⟩
      by_cases hη : η univ < ∞
      · simp only [hη, ↓reduceIte]
        have heq : {x | (ω₀, x) ∈ ⋃ i, f i} = ⋃ i, {x | (ω₀, x) ∈ f i} := by
          ext x; simp
        have hdisj_x : Pairwise (Disjoint on fun i ↦ {x | (ω₀, x) ∈ f i}) :=
          fun i j hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦
            Set.disjoint_left.mp (hdisj hij) hxi hxj
        rw [heq, measure_iUnion hdisj_x fun i ↦ measurable_prodMk_left (hf i)]
      · simp [hη]
    rw [hfun]
    exact Measurable.tsum hC

private lemma measurable_finLIntegral_prod (F : Ω₀ × X → ℝ≥0∞) (hF : Measurable F) :
    Measurable fun p : Ω₀ × Measure X ↦
      if p.2 univ < ∞ then ∫⁻ x, F (p.1, x) ∂p.2 else 0 := by
  let g := SimpleFunc.eapprox F
  have hsup : (fun p : Ω₀ × Measure X ↦
      if p.2 univ < ∞ then ∫⁻ x, F (p.1, x) ∂p.2 else 0) =
      fun p ↦ ⨆ n : ℕ, (if p.2 univ < ∞ then ∫⁻ x, g n (p.1, x) ∂p.2 else 0) := by
    ext ⟨ω₀, η⟩
    by_cases hη : η univ < ∞
    · simp only [hη, ↓reduceIte]
      have hmono : Monotone fun n x ↦ g n (ω₀, x) :=
        fun m n hmn x ↦ SimpleFunc.monotone_eapprox F hmn (ω₀, x)
      have hmeas (n : ℕ) : Measurable fun x ↦ (g n (ω₀, x) : ℝ≥0∞) :=
        (g n).measurable.comp measurable_prodMk_left
      rw [← lintegral_iSup hmeas hmono]
      congr 1
      ext x
      exact (SimpleFunc.iSup_eapprox_apply hF (ω₀, x)).symm
    · simp [hη]
  rw [hsup]
  refine Measurable.iSup fun n ↦ ?_
  have hsf : (fun p : Ω₀ × Measure X ↦
      if p.2 univ < ∞ then ∫⁻ x, g n (p.1, x) ∂p.2 else 0) =
      fun p ↦ ∑ c ∈ (g n).range,
        c * (if p.2 univ < ∞ then p.2 {x | (p.1, x) ∈ g n ⁻¹' {c}} else 0) := by
    ext ⟨ω₀, η⟩
    by_cases hη : η univ < ∞
    · simp only [hη, ↓reduceIte]
      have hcomp : (fun x ↦ (g n (ω₀, x) : ℝ≥0∞)) =
          fun x ↦ ∑ c ∈ (g n).range,
            (Prod.mk ω₀ ⁻¹' (g n ⁻¹' {c})).indicator (fun _ ↦ c) x := by
        ext x
        rw [Finset.sum_eq_single (g n (ω₀, x))]
        · simp
        · intro c _ hc
          simp [Ne.symm hc]
        · intro hnot
          exact False.elim (hnot (SimpleFunc.mem_range_self (g n) (ω₀, x)))
      rw [hcomp, lintegral_finsetSum _ fun c _ ↦
        measurable_const.indicator
          (measurable_prodMk_left (SimpleFunc.measurableSet_preimage (g n) {c}))]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [lintegral_indicator_const
        (measurable_prodMk_left (SimpleFunc.measurableSet_preimage (g n) {c}))]
      rfl
    · simp [hη]
  rw [hsf]
  refine Finset.measurable_sum _ fun c _ ↦
    measurable_const.mul (measurable_finEval_set (g n ⁻¹' {c})
      (SimpleFunc.measurableSet_preimage (g n) {c}))

/-- **Jointly measurable test-function extension.** If `(N, ξ, Λ)` is directed Poisson and
`Λ (ξ ω) B < ∞` almost surely on measurable `B`, then the conditional Poisson Laplace identity
extends to arbitrary jointly measurable tests `F : Ω₀ × X → ℝ≥0∞` on `B`. -/
theorem IsDirectedPoisson.lintegral_mul_expNeg_prod (hDP : IsDirectedPoisson P N ξ Λ)
    {B : Set X} (hB : MeasurableSet B) (hfin : ∀ᵐ ω ∂P, Λ (ξ ω) B < ∞)
    {h : Ω₀ → ℝ≥0∞} (hh : Measurable h) {F : Ω₀ × X → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, h (ξ ω) * (ENNReal.expNeg (∫⁻ x, F (ξ ω, x) ∂(N ω).restrict B) : ℝ≥0∞) ∂P =
      ∫⁻ ω, h (ξ ω) *
        (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (F (ξ ω, x)) : ℝ≥0∞)
          ∂(Λ (ξ ω)).restrict B) : ℝ≥0∞) ∂P := by
  let := hDP.isProbabilityMeasure
  let ΛB : Ω₀ → Measure X := fun ω₀ ↦ (Λ ω₀).restrict B
  let NB : Ω → Measure X := fun ω ↦ (N ω).restrict B
  have hΛB : Measurable ΛB := (Measure.measurable_restrict_const hB).comp hDP.measurable_kernel
  have hNB : Measurable NB := (Measure.measurable_restrict_const hB).comp hDP.measurable_left
  let κ : Kernel Ω₀ (Measure X) := (Kernel.finitePoisson X).comap ΛB hΛB
  have hjoint := hDP.map_prod_restrict_eq_compProd_finitePoisson hB hfin
  let Φ (p : Ω₀ × Measure X) : ℝ≥0∞ :=
    h p.1 * (ENNReal.expNeg (if p.2 univ < ∞ then ∫⁻ x, F (p.1, x) ∂p.2 else 0) : ℝ≥0∞)
  have hΦ : Measurable Φ :=
    (hh.comp measurable_fst).mul
      (measurable_coe_nnreal_ennreal.comp
        (ENNReal.measurable_expNeg.comp (measurable_finLIntegral_prod F hF)))
  have hNB_lt : ∀ᵐ ω ∂P, NB ω univ < ∞ := by
    have hlt := (hDP.isCoxProcess.restrict hB).ae_lt_top MeasurableSet.univ (by
      filter_upwards [hfin] with ω hω
      simpa [Measure.restrict_apply_univ] using hω)
    filter_upwards [hlt] with ω hω
    simpa [NB, Measure.restrict_apply_univ] using hω
  have hLHS :
      (∫⁻ ω, h (ξ ω) * (ENNReal.expNeg (∫⁻ x, F (ξ ω, x) ∂NB ω) : ℝ≥0∞) ∂P) =
        ∫⁻ p : Ω₀ × Measure X, Φ p ∂(P.map (fun ω ↦ (ξ ω, NB ω))) := by
    rw [lintegral_map hΦ (hDP.measurable_param.prodMk hNB)]
    refine lintegral_congr_ae (hNB_lt.mono fun ω hω ↦ ?_)
    simp [Φ, hω]
  rw [hLHS, hjoint, Measure.lintegral_compProd hΦ]
  have hfin_map : ∀ᵐ ω₀ ∂(P.map ξ), ΛB ω₀ univ < ∞ := by
    rw [ae_map_iff hDP.measurable_param.aemeasurable]
    · filter_upwards [hfin] with ω hω
      simpa [ΛB, Measure.restrict_apply_univ] using hω
    · exact measurableSet_lt ((Measure.measurable_coe .univ).comp hΛB) measurable_const
  have hκ_lt : ∀ᵐ ω₀ ∂(P.map ξ), ∀ᵐ η ∂κ ω₀, η univ < ∞ := by
    filter_upwards [hfin_map] with ω₀ hω₀
    let : IsFiniteMeasure (ΛB ω₀) := ⟨hω₀⟩
    have hjoin := Measure.join_finitePoissonLawOf (ΛB ω₀)
    have hint_lt : ∫⁻ η : Measure X, η univ ∂κ ω₀ < ∞ := by
      dsimp only [κ]
      rw [Kernel.comap_apply, Kernel.finitePoisson_apply]
      have hid : ∫⁻ η : Measure X, η univ ∂(ΛB ω₀).finitePoissonLawOf =
          (ΛB ω₀).finitePoissonLawOf.join univ := by
        rw [Measure.join_apply MeasurableSet.univ]
      rw [hid, hjoin]
      exact hω₀
    exact ae_lt_top (Measure.measurable_coe .univ) hint_lt.ne
  let G (ω₀ : Ω₀) : ℝ≥0∞ :=
    h ω₀ * (ENNReal.expNeg (if ΛB ω₀ univ < ∞ then
      ∫⁻ x, 1 - (ENNReal.expNeg (F (ω₀, x)) : ℝ≥0∞) ∂ΛB ω₀ else 0) : ℝ≥0∞)
  have hF' : Measurable fun q : Ω₀ × X ↦ 1 - (ENNReal.expNeg (F q) : ℝ≥0∞) := by fun_prop
  have hG : Measurable G :=
    hh.mul (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      ((measurable_finLIntegral_prod _ hF').comp (measurable_id.prodMk hΛB))))
  have houter : (fun ω₀ : Ω₀ ↦ ∫⁻ η, Φ (ω₀, η) ∂κ ω₀) =ᵐ[P.map ξ] G := by
    filter_upwards [hfin_map, hκ_lt] with ω₀ hω₀ hη_lt
    let : IsFiniteMeasure (ΛB ω₀) := ⟨hω₀⟩
    have hstep1 :
        (∫⁻ η, Φ (ω₀, η) ∂κ ω₀) =
          ∫⁻ η, h ω₀ * (ENNReal.expNeg (∫⁻ x, F (ω₀, x) ∂η) : ℝ≥0∞) ∂κ ω₀ := by
      refine lintegral_congr_ae (hη_lt.mono fun η hη ↦ ?_)
      simp [Φ, hη]
    have hmeas_exp :
        Measurable fun η : Measure X ↦ (ENNReal.expNeg (∫⁻ x, F (ω₀, x) ∂η) : ℝ≥0∞) :=
      Measure.measurable_expNeg_lintegral measurable_id (hF.comp measurable_prodMk_left)
    rw [hstep1, Kernel.comap_apply, Kernel.finitePoisson_apply, lintegral_const_mul _ hmeas_exp]
    have hlap := Measure.laplaceFunctional_finitePoissonLawOf (ΛB ω₀) (f := fun x ↦ F (ω₀, x))
      (hF.comp (measurable_prodMk_left (x := ω₀)))
    rw [Measure.laplaceFunctional_def] at hlap
    simp only [id_eq] at hlap
    rw [hlap]
    simp [G, hω₀]
  rw [lintegral_congr_ae houter, lintegral_map hG hDP.measurable_param]
  refine lintegral_congr_ae (hfin.mono fun ω hω ↦ ?_)
  simp [G, hω, ΛB]

/-- **Random-set void probability for `IsDirectedPoisson`** (extended-real form). If `E ⊆ Ω₀ × X`
is measurable and contained in `Set.univ ×ˢ B` where `Λ (ξ ω) B < ∞` almost surely, then
`P {ω | N ω {x | (ξ ω, x) ∈ E} = 0} = ∫⁻ ω, ENNReal.expNeg (Λ (ξ ω) {x | (ξ ω, x) ∈ E}) ∂P`. -/
theorem IsDirectedPoisson.voidProb_randomSet_eq (hDP : IsDirectedPoisson P N ξ Λ)
    {B : Set X} (hB : MeasurableSet B) (hfin : ∀ᵐ ω ∂P, Λ (ξ ω) B < ∞)
    {E : Set (Ω₀ × X)} (hE : MeasurableSet E) (hEB : E ⊆ Set.univ ×ˢ B) :
    P {ω | N ω {x | (ξ ω, x) ∈ E} = 0} =
      ∫⁻ ω, (ENNReal.expNeg (Λ (ξ ω) {x | (ξ ω, x) ∈ E}) : ℝ≥0∞) ∂P := by
  let := hDP.isProbabilityMeasure
  let F : Ω₀ × X → ℝ≥0∞ := E.indicator (fun _ ↦ ∞)
  have hF : Measurable F := measurable_const.indicator hE
  have hid := hDP.lintegral_mul_expNeg_prod hB hfin (h := fun _ ↦ 1) measurable_const hF
  have hEx (ω₀ : Ω₀) : {x | (ω₀, x) ∈ E} ⊆ B := fun x hx ↦ (hEB hx).2
  have hEx_meas (ω₀ : Ω₀) : MeasurableSet {x | (ω₀, x) ∈ E} := measurable_prodMk_left hE
  have hNB_lt : ∀ᵐ ω ∂P, N ω B < ∞ := by
    have hlt := (hDP.isCoxProcess.restrict hB).ae_lt_top .univ (by
      filter_upwards [hfin] with ω hω; simpa [Measure.restrict_apply_univ] using hω)
    filter_upwards [hlt] with ω hω
    simpa [Measure.restrict_apply_univ] using hω
  let T : Set Ω :=
    {ω | (if (N ω).restrict B univ < ∞ then
      ((N ω).restrict B) {x | (ξ ω, x) ∈ E} else 0) = 0}
  have hm_eval : Measurable fun ω ↦
      if (N ω).restrict B univ < ∞ then ((N ω).restrict B) {x | (ξ ω, x) ∈ E} else 0 :=
    (measurable_finEval_set E hE).comp (hDP.measurable_param.prodMk
      ((Measure.measurable_restrict_const hB).comp hDP.measurable_left))
  have hT : MeasurableSet T := measurableSet_eq_fun hm_eval measurable_const
  have hae_eq : ({ω | N ω {x | (ξ ω, x) ∈ E} = 0} : Set Ω) =ᵐ[P] T := by
    filter_upwards [hNB_lt] with ω hω
    have hω' : (N ω).restrict B univ < ∞ := by simpa [Measure.restrict_apply_univ] using hω
    simp only [T, mem_ofPred_eq, hω', ↓reduceIte, Measure.restrict_apply (hEx_meas (ξ ω)),
      inter_eq_left.mpr (hEx (ξ ω))]
  have hL :
      P {ω | N ω {x | (ξ ω, x) ∈ E} = 0} =
        ∫⁻ ω, 1 * (ENNReal.expNeg (∫⁻ x, F (ξ ω, x) ∂(N ω).restrict B) : ℝ≥0∞) ∂P := by
    rw [measure_congr hae_eq, ← lintegral_indicator_one hT]
    refine lintegral_congr_ae (hNB_lt.mono fun ω hω ↦ ?_)
    have hF_eval : (∫⁻ x, F (ξ ω, x) ∂(N ω).restrict B) = ∞ * N ω {x | (ξ ω, x) ∈ E} := by
      have hind : (fun x ↦ F (ξ ω, x)) = {x | (ξ ω, x) ∈ E}.indicator (fun _ ↦ ∞) := by
        ext x; by_cases hx : (ξ ω, x) ∈ E <;> simp [F, hx]
      rw [hind, lintegral_indicator_const (hEx_meas (ξ ω)),
        Measure.restrict_apply (hEx_meas (ξ ω)), inter_eq_left.mpr (hEx (ξ ω))]
    have hω' : (N ω).restrict B univ < ∞ := by simpa [Measure.restrict_apply_univ] using hω
    dsimp only
    rw [one_mul, hF_eval]
    by_cases h0 : N ω {x | (ξ ω, x) ∈ E} = 0
    · have hTω : ω ∈ T := by
        simp only [T, mem_ofPred_eq, hω', ↓reduceIte, Measure.restrict_apply (hEx_meas (ξ ω)),
          inter_eq_left.mpr (hEx (ξ ω)), h0]
      simp [h0, hTω]
    · have hTω : ω ∉ T := by
        simp only [T, mem_ofPred_eq, hω', ↓reduceIte, Measure.restrict_apply (hEx_meas (ξ ω)),
          inter_eq_left.mpr (hEx (ξ ω)), h0, not_false_eq_true]
      simp [h0, hTω]
  have hR :
      (∫⁻ ω, 1 * (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (F (ξ ω, x)) : ℝ≥0∞)
          ∂(Λ (ξ ω)).restrict B) : ℝ≥0∞) ∂P) =
        ∫⁻ ω, (ENNReal.expNeg (Λ (ξ ω) {x | (ξ ω, x) ∈ E}) : ℝ≥0∞) ∂P := by
    refine lintegral_congr fun ω ↦ ?_
    have hind : (fun x ↦ 1 - (ENNReal.expNeg (F (ξ ω, x)) : ℝ≥0∞)) =
        {x | (ξ ω, x) ∈ E}.indicator 1 := by
      ext x; by_cases hx : (ξ ω, x) ∈ E <;> simp [F, hx]
    rw [one_mul, hind, lintegral_indicator_one (hEx_meas (ξ ω)),
      Measure.restrict_apply (hEx_meas (ξ ω)), inter_eq_left.mpr (hEx (ξ ω))]
  rw [hL, hid, hR]

/-- **Random-set void probability for `IsDirectedPoisson`** (real-valued form). If `E ⊆ Ω₀ × X`
is measurable and contained in `Set.univ ×ˢ B` where `Λ (ξ ω) B < ∞` almost surely, then
`P.real {ω | N ω {x | (ξ ω, x) ∈ E} = 0}` equals
`∫ ω, Real.exp (-((Λ (ξ ω) {x | (ξ ω, x) ∈ E}).toReal)) ∂P`. -/
theorem IsDirectedPoisson.measureReal_void_randomSet_eq (hDP : IsDirectedPoisson P N ξ Λ)
    {B : Set X} (hB : MeasurableSet B) (hfin : ∀ᵐ ω ∂P, Λ (ξ ω) B < ∞)
    {E : Set (Ω₀ × X)} (hE : MeasurableSet E) (hEB : E ⊆ Set.univ ×ˢ B) :
    P.real {ω | N ω {x | (ξ ω, x) ∈ E} = 0} =
      ∫ ω, Real.exp (-((Λ (ξ ω) {x | (ξ ω, x) ∈ E}).toReal)) ∂P := by
  let := hDP.isProbabilityMeasure
  have hEx (ω₀ : Ω₀) : {x | (ω₀, x) ∈ E} ⊆ B := fun x hx ↦ (hEB hx).2
  have hEx_meas (ω₀ : Ω₀) : MeasurableSet {x | (ω₀, x) ∈ E} := measurable_prodMk_left hE
  have hm_Λ : Measurable fun ω ↦
      if Λ (ξ ω) B < ∞ then (Λ (ξ ω)).restrict B {x | (ξ ω, x) ∈ E} else 0 := by
    have hm_eval := (measurable_finEval_set E hE).comp
      (hDP.measurable_param.prodMk ((Measure.measurable_restrict_const hB).comp
        (hDP.measurable_kernel.comp hDP.measurable_param)))
    have heq :
        (fun ω ↦ if Λ (ξ ω) B < ∞ then
          (Λ (ξ ω)).restrict B {x | (ξ ω, x) ∈ E} else 0) =
        fun ω ↦ if (Λ (ξ ω)).restrict B univ < ∞ then
          ((Λ (ξ ω)).restrict B) {x | (ξ ω, x) ∈ E} else 0 := by
      ext ω
      simp
    exact heq ▸ hm_eval
  have hm_exp : Measurable fun ω ↦ Real.exp (-((if Λ (ξ ω) B < ∞ then
      (Λ (ξ ω)).restrict B {x | (ξ ω, x) ∈ E} else 0).toReal)) := by fun_prop
  have hae_exp :
      (fun ω ↦ Real.exp (-((Λ (ξ ω) {x | (ξ ω, x) ∈ E}).toReal))) =ᵐ[P]
        fun ω ↦ Real.exp (-((if Λ (ξ ω) B < ∞ then
          (Λ (ξ ω)).restrict B {x | (ξ ω, x) ∈ E} else 0).toReal)) := by
    filter_upwards [hfin] with ω hω
    simp only [hω, ↓reduceIte, Measure.restrict_apply (hEx_meas (ξ ω)),
      inter_eq_left.mpr (hEx (ξ ω))]
  have hae_meas : AEStronglyMeasurable
      (fun ω ↦ Real.exp (-((Λ (ξ ω) {x | (ξ ω, x) ∈ E}).toReal))) P :=
    hm_exp.aestronglyMeasurable.congr hae_exp.symm
  have hae_enn :
      (fun ω ↦ (ENNReal.expNeg (Λ (ξ ω) {x | (ξ ω, x) ∈ E}) : ℝ≥0∞)) =ᵐ[P]
        fun ω ↦ ENNReal.ofReal (Real.exp (-((Λ (ξ ω) {x | (ξ ω, x) ∈ E}).toReal))) := by
    filter_upwards [hfin] with ω hω
    have hlt : Λ (ξ ω) {x | (ξ ω, x) ∈ E} < ∞ :=
      lt_of_le_of_lt (measure_mono (hEx (ξ ω))) hω
    rw [← ENNReal.coe_toNNReal hlt.ne, ENNReal.expNeg_coe]
    rfl
  rw [Measure.real, hDP.voidProb_randomSet_eq hB hfin hE hEB, lintegral_congr_ae hae_enn,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hae_meas]

/-- **Jointly measurable test-function extension for `IsCoxProcess`.** -/
theorem IsCoxProcess.lintegral_mul_expNeg_prod {Λ : Ω → Measure X} (hCox : IsCoxProcess P N Λ)
    {B : Set X} (hB : MeasurableSet B) (hfin : ∀ᵐ ω ∂P, Λ ω B < ∞)
    {h : Measure X → ℝ≥0∞} (hh : Measurable h) {F : Measure X × X → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, h (Λ ω) * (ENNReal.expNeg (∫⁻ x, F (Λ ω, x) ∂(N ω).restrict B) : ℝ≥0∞) ∂P =
      ∫⁻ ω, h (Λ ω) *
        (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (F (Λ ω, x)) : ℝ≥0∞)
          ∂(Λ ω).restrict B) : ℝ≥0∞) ∂P :=
  (isDirectedPoisson_kernel_id_iff.mpr hCox).lintegral_mul_expNeg_prod hB hfin hh hF

/-- **Random-set void probability for `IsCoxProcess`** (extended-real form). -/
theorem IsCoxProcess.voidProb_randomSet_eq {Λ : Ω → Measure X} (hCox : IsCoxProcess P N Λ)
    {B : Set X} (hB : MeasurableSet B) (hfin : ∀ᵐ ω ∂P, Λ ω B < ∞)
    {E : Set (Measure X × X)} (hE : MeasurableSet E) (hEB : E ⊆ Set.univ ×ˢ B) :
    P {ω | N ω {x | (Λ ω, x) ∈ E} = 0} =
      ∫⁻ ω, (ENNReal.expNeg (Λ ω {x | (Λ ω, x) ∈ E}) : ℝ≥0∞) ∂P :=
  (isDirectedPoisson_kernel_id_iff.mpr hCox).voidProb_randomSet_eq hB hfin hE hEB

/-- **Random-set void probability for `IsCoxProcess`** (real-valued form). -/
theorem IsCoxProcess.measureReal_void_randomSet_eq {Λ : Ω → Measure X}
    (hCox : IsCoxProcess P N Λ) {B : Set X} (hB : MeasurableSet B)
    (hfin : ∀ᵐ ω ∂P, Λ ω B < ∞) {E : Set (Measure X × X)} (hE : MeasurableSet E)
    (hEB : E ⊆ Set.univ ×ˢ B) :
    P.real {ω | N ω {x | (Λ ω, x) ∈ E} = 0} =
      ∫ ω, Real.exp (-((Λ ω {x | (Λ ω, x) ∈ E}).toReal)) ∂P :=
  (isDirectedPoisson_kernel_id_iff.mpr hCox).measureReal_void_randomSet_eq hB hfin hE hEB

end DisintegrationAndRandomTest

section Witnesses

/-- **Positive intended-domain witness on `ℝ`:** an exponential random scale `ξ ~ Exp(1)`
directing a homogeneous Poisson process on `[0, 1]` yields a parameter-directed Poisson process
with exact random-interval void probability `∫_{t>0} exp(-t * min(t, 1)) * exp(-t) dt` and
explicit unit-interval void probability `1 / 2`. -/
theorem exists_isDirectedPoisson_real :
    ∃ (Q : Measure (ℝ × Measure ℝ)) (N : ℝ × Measure ℝ → Measure ℝ)
      (ξ : ℝ × Measure ℝ → ℝ) (Λ : ℝ → Measure ℝ),
      IsDirectedPoisson Q N ξ Λ ∧
        Q.real {ω | N ω (Set.Icc 0 1) = 0} = 1 / 2 := by
  let P₀ : Measure ℝ := ProbabilityTheory.expMeasure 1
  let : IsProbabilityMeasure P₀ := ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  let Λ : ℝ → Measure ℝ := fun θ ↦ (Real.toNNReal θ : ℝ≥0∞) • μ
  have hΛ : Measurable Λ :=
    Measure.measurable_of_measurable_coe _ fun s _ ↦ by
      dsimp only [Λ]
      simp_rw [smul_apply, smul_eq_mul]
      exact (measurable_coe_nnreal_ennreal.comp measurable_real_toNNReal).mul measurable_const
  have hμ_univ : μ univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  have hfin : ∀ᵐ θ ∂P₀, Λ θ univ < ∞ := ae_of_all _ fun θ ↦ by
    simp only [Λ, smul_apply, smul_eq_mul, hμ_univ, mul_one]
    exact ENNReal.coe_lt_top
  let Q : Measure (ℝ × Measure ℝ) := P₀.compProd ((Kernel.finitePoisson ℝ).comap Λ hΛ)
  have hDP : IsDirectedPoisson Q Prod.snd Prod.fst Λ :=
    isDirectedPoisson_compProd_finitePoisson hΛ hfin
  refine ⟨Q, Prod.snd, Prod.fst, Λ, hDP, ?_⟩
  have hE : MeasurableSet ((Set.univ : Set ℝ) ×ˢ Set.Icc (0 : ℝ) 1) :=
    MeasurableSet.univ.prod measurableSet_Icc
  have hfinQ : ∀ᵐ ω ∂Q, Λ (Prod.fst ω) (Set.Icc 0 1) < ∞ :=
    ae_of_all _ fun ω ↦ by
      have : μ (Set.Icc 0 1) = 1 := by
        rw [Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc]
        norm_num
      simp only [Λ, smul_apply, smul_eq_mul, this, mul_one]
      exact ENNReal.coe_lt_top
  have hvoid := hDP.measureReal_void_randomSet_eq measurableSet_Icc hfinQ hE Subset.rfl
  have hset :
      {ω : ℝ × Measure ℝ |
        ω.2 {x | (ω.1, x) ∈ (Set.univ : Set ℝ) ×ˢ Set.Icc (0 : ℝ) 1} = 0} =
      {ω : ℝ × Measure ℝ | ω.2 (Set.Icc (0 : ℝ) 1) = 0} := by
    ext ω; simp [Set.Icc]
  rw [← hset, hvoid]
  have hfst : Q.map Prod.fst = P₀ := Measure.fst_compProd P₀ _
  have hμ1 : μ (Set.Icc 0 1) = 1 := by
    rw [Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc]
    norm_num
  have hslice (θ : ℝ) : {x : ℝ | (θ, x) ∈ (Set.univ : Set ℝ) ×ˢ Set.Icc (0 : ℝ) 1} =
      Set.Icc (0 : ℝ) 1 := by
    ext x; simp
  simp_rw [hslice]
  have hfun_eq :
      (fun ω : ℝ × Measure ℝ ↦ Real.exp (-((Λ ω.1 (Set.Icc 0 1)).toReal))) =
        fun ω ↦ Real.exp (-(Real.toNNReal ω.1 : ℝ)) := by
    ext ω
    simp [Λ, hμ1]
  rw [hfun_eq, ← integral_map measurable_fst.aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun θ : ℝ ↦ Real.exp (-(Real.toNNReal θ : ℝ)))
      (Q.map Prod.fst)), hfst]
  have hae_pos : ∀ᵐ θ ∂P₀, 0 < θ := TauCeti.Probability.ae_pos_expMeasure 1
  have hae_exp :
      (fun θ : ℝ ↦ Real.exp (-(Real.toNNReal θ : ℝ))) =ᵐ[P₀] fun θ ↦ Real.exp ((-1 : ℝ) * θ) :=
    hae_pos.mono fun θ hθ ↦ by dsimp only; rw [Real.coe_toNNReal θ hθ.le]; ring_nf
  rw [integral_congr_ae hae_exp]
  have hmgf := TauCeti.Probability.mgf_id_expMeasure (r := 1) one_pos (t := -1) (by norm_num)
  rw [ProbabilityTheory.mgf] at hmgf
  simp only [id_eq] at hmgf
  rw [hmgf]
  norm_num

/-- **Negative witness on `ℝ`:** a deterministic empty configuration `δ_0` is not directed
Poisson with respect to unit Lebesgue intensity on `[0, 1]`. -/
theorem not_isDirectedPoisson_dirac_real :
    ¬ IsDirectedPoisson (Measure.dirac (0 : Measure ℝ)) id (fun _ : Measure ℝ ↦ (0 : ℝ))
      (fun _ : ℝ ↦ (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
  intro hDP
  have hnot := hDP.isCoxProcess
  have hvoid := hnot.voidProb_eq (A := Set.Icc (0 : ℝ) 1) measurableSet_Icc
  have hlhs : (Measure.dirac (0 : Measure ℝ)).voidProb id (Set.Icc (0 : ℝ) 1) = 1 := by
    have hm : MeasurableSet {μ : Measure ℝ | id μ (Set.Icc (0 : ℝ) 1) = 0} :=
      measurableSet_eq_fun (Measure.measurable_coe measurableSet_Icc) measurable_const
    rw [Measure.voidProb_def, Measure.dirac_apply' _ hm]
    simp
  have hrhs :
      (∫⁻ ω : Measure ℝ, (ENNReal.expNeg (((fun _ : ℝ ↦
        (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) ∘
        fun _ : Measure ℝ ↦ (0 : ℝ)) ω (Set.Icc (0 : ℝ) 1)) : ℝ≥0∞)
        ∂Measure.dirac (0 : Measure ℝ)) = (ENNReal.expNeg 1 : ℝ≥0∞) := by
    have hvol : ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1) = 1 := by
      rw [Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc]
      norm_num
    simp [hvol]
  rw [hlhs, hrhs] at hvoid
  have hlt : (ENNReal.expNeg 1 : ℝ≥0∞) < 1 :=
    ENNReal.expNeg_lt_one (one_ne_zero : (1 : ℝ≥0∞) ≠ 0)
  exact hlt.ne hvoid.symm

end Witnesses

end ProbabilityTheory
