module

public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

import PaperLib.Dynamics.Ergodic.ProductErgodicity
import PaperLib.Dynamics.Ergodic.SkewShiftMixing
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.Dynamics.Ergodic.RadonNikodym
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Measure-Preserving, Ergodic, Weakly Mixing, and Null Families of Transformations

This module develops the general ergodic theory of $\Theta$-indexed families of measure-preserving
transformations and measurable group actions without topological or compactness assumptions,
generalizing single-map ergodicity and `ErgodicSMul` and complementing
`PaperLib.Dynamics.Ergodic.GroupWeakMixing`:

1. **$\Theta$-indexed systems**: `MeasureTheory.IsFamilyMeasurePreserving`,
   `MeasureTheory.IsFamilyErgodic`, and `MeasureTheory.IsFamilyWeaklyMixing`, with accessor APIs,
   almost-everywhere constancy of invariant measurable functions, single-map and `ErgodicSMul`
   bridges, and descent from weak mixing to ergodicity.
2. **Equivariant factor descent**: preservation of `IsFamilyErgodic` and `IsFamilyWeaklyMixing`
   under both almost-everywhere and strictly equivariant measure-preserving factors.
3. **Double ergodicity and weak mixing**: universe-polymorphic forward implication
   `IsFamilyWeaklyMixing.prod_ergodic`, full equivalence
   `isFamilyWeaklyMixing_iff_forall_isFamilyErgodic_prod`, and product stability
   `IsFamilyWeaklyMixing.prod` via an elementary Fubini and $\pi$-$\lambda$ argument.
4. **Absolute-continuity and extreme-point criteria**: `IsFamilyErgodic.eq_of_absolutelyContinuous`,
   `isFamilyErgodic_iff_forall_ac_eq`, and `isFamilyErgodic_iff_extreme_convex`.
5. **Null $\Theta$-systems**: `MeasureTheory.IsNullFamily`, vanishing of invariant integrable
   functions (`IsNullFamily.ae_eq_zero_of_integrable_invariant`), absence of nontrivial
   finite-dimensional Koopman-invariant subspaces in $L^2(\ell; \mathbb{C})$
   (`IsNullFamily.no_nontrivial_finiteDimensional_invariant_subspace`), and the implication from
   ergodicity on an infinite measure space to nullity
   (`IsFamilyErgodic.isNullFamily_of_measure_univ_eq_top`).
6. **`[Nontrivial]` non-vacuity and sharpness witnesses**: separating measure preservation,
   ergodicity, weak mixing, and nullity on concrete nontrivial spaces.

## Main declarations

- `MeasureTheory.IsFamilyMeasurePreserving`, `MeasureTheory.isFamilyMeasurePreserving_def`,
  `MeasureTheory.isFamilyMeasurePreserving_iff`, `MeasureTheory.IsFamilyMeasurePreserving.prod`.
- `MeasureTheory.IsFamilyErgodic`, `MeasureTheory.isFamilyErgodic_def`,
  `MeasureTheory.isFamilyErgodic_iff`, `MeasureTheory.IsFamilyErgodic.ae_const_of_invariant`,
  `MeasureTheory.isFamilyErgodic_unit_iff`, `MeasureTheory.isFamilyErgodic_smul_iff`.
- `MeasureTheory.IsFamilyWeaklyMixing`, `MeasureTheory.isFamilyWeaklyMixing_def`,
  `MeasureTheory.isFamilyWeaklyMixing_iff`, `MeasureTheory.IsFamilyWeaklyMixing.isFamilyErgodic`,
  `MeasureTheory.IsFamilyWeaklyMixing.measurePreserving`.
- `MeasureTheory.IsFamilyErgodic.factor`, `MeasureTheory.IsFamilyErgodic.factor_strict`,
  `MeasureTheory.IsFamilyWeaklyMixing.factor`, `MeasureTheory.IsFamilyWeaklyMixing.factor_strict`.
- `MeasureTheory.IsFamilyWeaklyMixing.prod_ergodic`,
  `MeasureTheory.isFamilyWeaklyMixing_iff_forall_isFamilyErgodic_prod`,
  `MeasureTheory.IsFamilyWeaklyMixing.prod`.
- `MeasureTheory.IsFamilyErgodic.eq_of_absolutelyContinuous`,
  `MeasureTheory.isFamilyErgodic_iff_forall_ac_eq`,
  `MeasureTheory.isFamilyErgodic_iff_extreme_convex`.
- `MeasureTheory.IsNullFamily`, `MeasureTheory.isNullFamily_def`, `MeasureTheory.isNullFamily_iff`,
  `MeasureTheory.IsNullFamily.ae_eq_zero_of_integrable_invariant`,
  `MeasureTheory.IsNullFamily.ae_eq_zero_of_integrable_invariant_ae`,
  `MeasureTheory.IsNullFamily.no_nontrivial_finiteDimensional_invariant_subspace`,
  `MeasureTheory.IsFamilyErgodic.isNullFamily_of_measure_univ_eq_top`.
- `MeasureTheory.exists_nontrivial_isFamilyErgodic_and_not_isFamilyWeaklyMixing`,
  `MeasureTheory.exists_nontrivial_isFamilyMeasurePreserving_not_isFamilyErgodic`,
  `MeasureTheory.exists_nontrivial_isFamilyWeaklyMixing`,
  `MeasureTheory.exists_nontrivial_isNullFamily`,
  `MeasureTheory.exists_nontrivial_isFamilyErgodic_not_isNullFamily`.

## References

* Nachi Avraham-Re'em, Emmanuel Roy, *Ergodicity and weak mixing for group-indexed infinitely
  divisible stationary processes*, arXiv:2601.17988 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace MeasureTheory

/-! ### 1. Measure-preserving, ergodic, and weakly mixing families -/

section BasicDefinitions

variable {Θ Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- A `Θ`-indexed family of self-maps `T : Θ → Ω → Ω` is **measure-preserving** for `μ` if
each `T θ` preserves `μ`. -/
def IsFamilyMeasurePreserving (T : Θ → Ω → Ω) (μ : Measure Ω) : Prop :=
  ∀ θ, MeasurePreserving (T θ) μ μ

/-- Definitional equality unfolding `MeasureTheory.IsFamilyMeasurePreserving`. -/
lemma isFamilyMeasurePreserving_def (T : Θ → Ω → Ω) (μ : Measure Ω) :
    IsFamilyMeasurePreserving T μ = ∀ θ, MeasurePreserving (T θ) μ μ :=
  rfl

@[simp, grind =]
lemma isFamilyMeasurePreserving_iff {T : Θ → Ω → Ω} {μ : Measure Ω} :
    IsFamilyMeasurePreserving T μ ↔ ∀ θ, MeasurePreserving (T θ) μ μ :=
  Iff.rfl

/-- Extract single-index `MeasurePreserving` from `IsFamilyMeasurePreserving`. -/
theorem IsFamilyMeasurePreserving.measurePreserving {T : Θ → Ω → Ω} {μ : Measure Ω}
    (h : IsFamilyMeasurePreserving T μ) (θ : Θ) : MeasurePreserving (T θ) μ μ :=
  h θ

/-- The diagonal product of two measure-preserving `Θ`-families on `SFinite` measure spaces is
measure-preserving for the product measure. -/
theorem IsFamilyMeasurePreserving.prod {T : Θ → Ω → Ω} {S : Θ → Ω' → Ω'}
    {μ : Measure Ω} {ν : Measure Ω'} [SFinite μ] [SFinite ν]
    (hT : IsFamilyMeasurePreserving T μ) (hS : IsFamilyMeasurePreserving S ν) :
    IsFamilyMeasurePreserving (fun θ (p : Ω × Ω') ↦ (T θ p.1, S θ p.2)) (μ.prod ν) :=
  fun θ ↦ (hT θ).prod (hS θ)

/-- A `Θ`-indexed family `T : Θ → Ω → Ω` is **ergodic** for `μ` if it is measure-preserving
and every measurable set that is `μ`-a.e. invariant under every `T θ` is null or conull. -/
def IsFamilyErgodic (T : Θ → Ω → Ω) (μ : Measure Ω) : Prop :=
  IsFamilyMeasurePreserving T μ ∧
    ∀ s : Set Ω, MeasurableSet s → (∀ θ, T θ ⁻¹' s =ᵐ[μ] s) →
      μ s = 0 ∨ μ sᶜ = 0

/-- Definitional equality unfolding `MeasureTheory.IsFamilyErgodic`. -/
lemma isFamilyErgodic_def (T : Θ → Ω → Ω) (μ : Measure Ω) :
    IsFamilyErgodic T μ =
      (IsFamilyMeasurePreserving T μ ∧
        ∀ s : Set Ω, MeasurableSet s → (∀ θ, T θ ⁻¹' s =ᵐ[μ] s) →
          μ s = 0 ∨ μ sᶜ = 0) :=
  rfl

@[simp, grind =]
lemma isFamilyErgodic_iff {T : Θ → Ω → Ω} {μ : Measure Ω} :
    IsFamilyErgodic T μ ↔
      IsFamilyMeasurePreserving T μ ∧
        ∀ s : Set Ω, MeasurableSet s → (∀ θ, T θ ⁻¹' s =ᵐ[μ] s) →
          μ s = 0 ∨ μ sᶜ = 0 :=
  Iff.rfl

/-- Every ergodic family is measure-preserving. -/
theorem IsFamilyErgodic.isFamilyMeasurePreserving {T : Θ → Ω → Ω} {μ : Measure Ω}
    (h : IsFamilyErgodic T μ) : IsFamilyMeasurePreserving T μ :=
  h.1

/-- Extract single-index `MeasurePreserving` from `IsFamilyErgodic`. -/
theorem IsFamilyErgodic.measurePreserving {T : Θ → Ω → Ω} {μ : Measure Ω}
    (h : IsFamilyErgodic T μ) (θ : Θ) : MeasurePreserving (T θ) μ μ :=
  h.1 θ

/-- Every null-measurable set that is almost everywhere invariant under an ergodic family is
almost everywhere empty or almost everywhere universal. -/
theorem IsFamilyErgodic.eventuallyEmptyOrUniv {T : Θ → Ω → Ω} {μ : Measure Ω}
    (h : IsFamilyErgodic T μ) {s : Set Ω} (hs : NullMeasurableSet s μ)
    (hinv : ∀ θ, T θ ⁻¹' s =ᵐ[μ] s) : EventuallyEmptyOrUniv s (ae μ) := by
  rcases hs with ⟨t, htm, hst⟩
  have htinv : ∀ θ, T θ ⁻¹' t =ᵐ[μ] t := fun θ ↦
    ((h.measurePreserving θ).quasiMeasurePreserving.preimage_ae_eq hst.symm).trans
      ((hinv θ).trans hst)
  refine EventuallyEmptyOrUniv.congr ?_ hst.symm
  rw [eventuallyEmptyOrUniv_iff]
  rcases h.2 t htm htinv with h0 | h1
  · exact Or.inr (ae_iff.mpr (by simpa using h0))
  · exact Or.inl (ae_iff.mpr h1)

/-- Every null-measurable function from `Ω` to a nonempty countably separated measurable space that
is almost everywhere invariant under an ergodic `Θ`-family is almost everywhere constant. -/
theorem IsFamilyErgodic.ae_const_of_invariant_nullMeasurable {E : Type*} [Nonempty E]
    [MeasurableSpace E] [MeasurableSpace.CountablySeparated E]
    {T : Θ → Ω → Ω} {μ : Measure Ω} (h : IsFamilyErgodic T μ) {f : Ω → E}
    (hf : NullMeasurable f μ) (hinv : ∀ θ, f ∘ T θ =ᵐ[μ] f) :
    ∃ c : E, f =ᵐ[μ] Function.const Ω c := by
  refine exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU ↦ ?_
  refine eventuallyEmptyOrUniv_iff.mp (h.eventuallyEmptyOrUniv (hf hU) fun θ ↦ ?_)
  refine ((hinv θ).mono fun x hx ↦ ?_).set_eq
  rw [← Set.preimage_comp, Set.mem_preimage, Set.mem_preimage, hx]

/-- Every measurable function from `Ω` to a nonempty countably separated measurable space
(such as `ℝ`, `ℂ`, or `ℝ≥0∞`) that is almost everywhere invariant under an ergodic
`Θ`-family is almost everywhere constant. -/
theorem IsFamilyErgodic.ae_const_of_invariant {E : Type*} [Nonempty E]
    [MeasurableSpace E] [MeasurableSpace.CountablySeparated E]
    {T : Θ → Ω → Ω} {μ : Measure Ω} (h : IsFamilyErgodic T μ) {f : Ω → E}
    (hf : Measurable f) (hinv : ∀ θ, f ∘ T θ =ᵐ[μ] f) :
    ∃ c : E, f =ᵐ[μ] Function.const Ω c :=
  h.ae_const_of_invariant_nullMeasurable hf.nullMeasurable hinv

/-- Every almost-everywhere strongly measurable function from `Ω` to a nonempty metrizable
topological space that is almost everywhere invariant under an ergodic `Θ`-family is almost
everywhere constant. -/
theorem IsFamilyErgodic.ae_const_of_invariant_aestronglyMeasurable {E : Type*}
    [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E] [Nonempty E]
    {T : Θ → Ω → Ω} {μ : Measure Ω} (h : IsFamilyErgodic T μ) {f : Ω → E}
    (hf : AEStronglyMeasurable f μ) (hinv : ∀ θ, f ∘ T θ =ᵐ[μ] f) :
    ∃ c : E, f =ᵐ[μ] Function.const Ω c := by
  borelize E
  rcases hf.isSeparable_ae_range with ⟨s, hs, hfs⟩
  have := hs.secondCountableTopology
  refine exists_eventuallyEq_const_of_eventually_mem_of_forall_separating MeasurableSet hfs
    fun U hU ↦ eventuallyEmptyOrUniv_iff.mp (h.eventuallyEmptyOrUniv
      (hf.aemeasurable.nullMeasurable hU) fun θ ↦ ?_)
  refine ((hinv θ).mono fun x hx ↦ ?_).set_eq
  rw [← Set.preimage_comp, Set.mem_preimage, Set.mem_preimage, hx]

/-- A single transformation `f : Ω → Ω` is `Ergodic` if and only if the `Unit`-indexed family
`fun _ ↦ f` satisfies `IsFamilyErgodic`. -/
theorem isFamilyErgodic_unit_iff {f : Ω → Ω} {μ : Measure Ω} :
    IsFamilyErgodic (fun (_ : Unit) ↦ f) μ ↔ Ergodic f μ := by
  constructor
  · intro h
    refine Ergodic.of_preimage_eq (h.measurePreserving ()) fun s hs hfs ↦
      h.eventuallyEmptyOrUniv hs.nullMeasurableSet fun _ ↦ by rw [hfs]
  · intro h
    refine ⟨fun _ ↦ h.toMeasurePreserving, fun s hs hinv ↦ ?_⟩
    rcases eventuallyEmptyOrUniv_iff.mp (h.quasiErgodic.aeconst_set hs.nullMeasurableSet (hinv ()))
      with h1 | h0
    · exact Or.inr (ae_iff.mp h1)
    · exact Or.inl (by simpa using ae_iff.mp h0)

/-- Bridge to Mathlib's `ErgodicSMul`: for a measurable scalar action of `G` on `Ω`,
`IsFamilyErgodic (fun g x ↦ g • x) μ` is equivalent to `ErgodicSMul G Ω μ`. -/
theorem isFamilyErgodic_smul_iff {G : Type*} [SMul G Ω] [MeasurableConstSMul G Ω]
    {μ : Measure Ω} :
    IsFamilyErgodic (fun (g : G) (x : Ω) ↦ g • x) μ ↔ ErgodicSMul G Ω μ := by
  constructor
  · intro h
    have : SMulInvariantMeasure G Ω μ :=
      ⟨fun g s hs ↦ (h.measurePreserving g).measure_preimage hs.nullMeasurableSet⟩
    exact ⟨fun hs hpre ↦ h.eventuallyEmptyOrUniv hs.nullMeasurableSet hpre⟩
  · intro h
    refine ⟨fun g ↦ measurePreserving_smul g μ, fun s hs hpre ↦ ?_⟩
    rcases eventuallyEmptyOrUniv_iff.mp (h.aeconst_of_forall_preimage_smul_ae_eq hs hpre)
      with h1 | h0
    · exact Or.inr (ae_iff.mp h1)
    · exact Or.inl (by simpa using ae_iff.mp h0)

/-- A `Θ`-indexed family `T : Θ → Ω → Ω` is **weakly mixing** (doubly ergodic) for `μ` if
its diagonal square `fun θ p ↦ (T θ p.1, T θ p.2)` is ergodic for `μ.prod μ`. -/
def IsFamilyWeaklyMixing (T : Θ → Ω → Ω) (μ : Measure Ω) : Prop :=
  IsFamilyErgodic (fun θ (p : Ω × Ω) ↦ (T θ p.1, T θ p.2)) (μ.prod μ)

/-- Definitional equality unfolding `MeasureTheory.IsFamilyWeaklyMixing`. -/
lemma isFamilyWeaklyMixing_def (T : Θ → Ω → Ω) (μ : Measure Ω) :
    IsFamilyWeaklyMixing T μ =
      IsFamilyErgodic (fun θ (p : Ω × Ω) ↦ (T θ p.1, T θ p.2)) (μ.prod μ) :=
  rfl

@[simp, grind =]
lemma isFamilyWeaklyMixing_iff {T : Θ → Ω → Ω} {μ : Measure Ω} :
    IsFamilyWeaklyMixing T μ ↔
      IsFamilyErgodic (fun θ (p : Ω × Ω) ↦ (T θ p.1, T θ p.2)) (μ.prod μ) :=
  Iff.rfl

private lemma measurePreserving_fst_of_prod {f : Ω → Ω} {g : Ω' → Ω'}
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (h : MeasurePreserving (fun p : Ω × Ω' ↦ (f p.1, g p.2)) (μ.prod ν) (μ.prod ν)) :
    MeasurePreserving f μ μ := by
  have hne : Nonempty Ω' := by
    by_contra hemp
    have h0 : ν Set.univ = 0 := by
      rw [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hemp), measure_empty]
    exact one_ne_zero (measure_univ (μ := ν) ▸ h0)
  obtain ⟨y₀⟩ := hne
  have hf_meas : Measurable f := by
    have heq : f = Prod.fst ∘ (fun p : Ω × Ω' ↦ (f p.1, g p.2)) ∘ fun x ↦ (x, y₀) :=
      rfl
    rw [heq]
    exact measurable_fst.comp (h.measurable.comp (measurable_id.prodMk measurable_const))
  refine ⟨hf_meas, ?_⟩
  have hfst : (μ.prod ν).map Prod.fst = μ := by simp [Measure.map_fst_prod]
  calc
    μ.map f = ((μ.prod ν).map Prod.fst).map f := by rw [hfst]
    _ = (μ.prod ν).map (f ∘ Prod.fst) := Measure.map_map hf_meas measurable_fst
    _ = ((μ.prod ν).map (fun p : Ω × Ω' ↦ (f p.1, g p.2))).map Prod.fst :=
      (Measure.map_map measurable_fst h.measurable).symm
    _ = μ := by rw [h.map_eq, hfst]

/-- Every weakly mixing family on a probability space is measure-preserving. -/
theorem IsFamilyWeaklyMixing.isFamilyMeasurePreserving {T : Θ → Ω → Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h : IsFamilyWeaklyMixing T μ) :
    IsFamilyMeasurePreserving T μ :=
  fun θ ↦ measurePreserving_fst_of_prod (h.measurePreserving θ)

/-- Extract single-index `MeasurePreserving` from `IsFamilyWeaklyMixing` on a probability space. -/
theorem IsFamilyWeaklyMixing.measurePreserving {T : Θ → Ω → Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h : IsFamilyWeaklyMixing T μ) (θ : Θ) :
    MeasurePreserving (T θ) μ μ :=
  h.isFamilyMeasurePreserving θ

end BasicDefinitions

/-! ### 2. Equivariant factor descent -/

section FactorDescent

variable {Θ Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Almost-everywhere equivariant factor descent for `IsFamilyErgodic`: if `φ` is a
measure-preserving map from `(Ω, μ)` to `(Ω', ν)` intertwining `T` and a measure-preserving
family `S` almost everywhere, then ergodicity of `T` descends to `S`. -/
theorem IsFamilyErgodic.factor {T : Θ → Ω → Ω} {S : Θ → Ω' → Ω'}
    {μ : Measure Ω} {ν : Measure Ω'} {φ : Ω → Ω'}
    (hT : IsFamilyErgodic T μ) (hS : IsFamilyMeasurePreserving S ν)
    (hφ : MeasurePreserving φ μ ν) (heqv : ∀ θ, φ ∘ T θ =ᵐ[μ] S θ ∘ φ) :
    IsFamilyErgodic S ν := by
  refine ⟨hS, fun s hs hinv ↦ ?_⟩
  have hpre : ∀ θ, T θ ⁻¹' (φ ⁻¹' s) =ᵐ[μ] φ ⁻¹' s := fun θ ↦ by
    have h1 : (φ ∘ T θ) ⁻¹' s =ᵐ[μ] (S θ ∘ φ) ⁻¹' s :=
      ((heqv θ).mono fun x hx ↦ by
        change φ (T θ x) = S θ (φ x) at hx
        simp only [Set.mem_preimage, Function.comp_apply, hx]).set_eq
    exact h1.trans (hφ.quasiMeasurePreserving.preimage_ae_eq (hinv θ))
  rcases hT.2 (φ ⁻¹' s) (hφ.measurable hs) hpre with h0 | h1
  · left; rwa [hφ.measure_preimage hs.nullMeasurableSet] at h0
  · right; rwa [← Set.preimage_compl, hφ.measure_preimage hs.compl.nullMeasurableSet] at h1

/-- Strictly equivariant factor descent for `IsFamilyErgodic`. -/
theorem IsFamilyErgodic.factor_strict {T : Θ → Ω → Ω} {S : Θ → Ω' → Ω'}
    {μ : Measure Ω} {ν : Measure Ω'} {φ : Ω → Ω'}
    (hT : IsFamilyErgodic T μ) (hS : IsFamilyMeasurePreserving S ν)
    (hφ : MeasurePreserving φ μ ν) (heqv : ∀ θ x, φ (T θ x) = S θ (φ x)) :
    IsFamilyErgodic S ν :=
  hT.factor hS hφ fun θ ↦ Eventually.of_forall (heqv θ)

/-- Almost-everywhere equivariant factor descent for `IsFamilyWeaklyMixing` on `SFinite` measure
spaces. -/
theorem IsFamilyWeaklyMixing.factor {T : Θ → Ω → Ω} {S : Θ → Ω' → Ω'}
    {μ : Measure Ω} {ν : Measure Ω'} [SFinite μ] [SFinite ν] {φ : Ω → Ω'}
    (hT : IsFamilyWeaklyMixing T μ) (hS : IsFamilyMeasurePreserving S ν)
    (hφ : MeasurePreserving φ μ ν) (heqv : ∀ θ, φ ∘ T θ =ᵐ[μ] S θ ∘ φ) :
    IsFamilyWeaklyMixing S ν := by
  refine IsFamilyErgodic.factor hT (hS.prod hS) (hφ.prod hφ) fun θ ↦ ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (heqv θ),
    Measure.quasiMeasurePreserving_snd.ae (heqv θ)] with p hp1 hp2
  exact Prod.ext hp1 hp2

/-- Strictly equivariant factor descent for `IsFamilyWeaklyMixing` on `SFinite` measure spaces. -/
theorem IsFamilyWeaklyMixing.factor_strict {T : Θ → Ω → Ω} {S : Θ → Ω' → Ω'}
    {μ : Measure Ω} {ν : Measure Ω'} [SFinite μ] [SFinite ν] {φ : Ω → Ω'}
    (hT : IsFamilyWeaklyMixing T μ) (hS : IsFamilyMeasurePreserving S ν)
    (hφ : MeasurePreserving φ μ ν) (heqv : ∀ θ x, φ (T θ x) = S θ (φ x)) :
    IsFamilyWeaklyMixing S ν :=
  hT.factor hS hφ fun θ ↦ Eventually.of_forall (heqv θ)

/-- Every weakly mixing family on a probability space is ergodic. -/
theorem IsFamilyWeaklyMixing.isFamilyErgodic {T : Θ → Ω → Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h : IsFamilyWeaklyMixing T μ) :
    IsFamilyErgodic T μ :=
  IsFamilyErgodic.factor_strict h h.isFamilyMeasurePreserving measurePreserving_fst fun _ _ ↦ rfl

end FactorDescent

/-! ### 3. Double ergodicity and weak mixing (Appendix A) -/

section DoubleErgodicity

private lemma integral_comp_measurePreserving {α : Type*} [MeasurableSpace α] {f : α → α}
    {μ : Measure α} (hf : MeasurePreserving f μ μ) {g : α → ℝ}
    (hg : AEStronglyMeasurable g μ) :
    ∫ x, g (f x) ∂μ = ∫ x, g x ∂μ := by
  rw [← integral_map hf.measurable.aemeasurable (hf.map_eq.symm ▸ hg), hf.map_eq]

private lemma ae_eq_zero_of_forall_prod_setIntegral_eq_zero {Ω : Type u} {Ω' : Type v}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} {f : Ω × Ω' → ℝ}
    (hf : Integrable f (μ.prod ν))
    (hrect : ∀ (B : Set Ω) (D : Set Ω'), MeasurableSet B → MeasurableSet D →
      ∫ p in B ×ˢ D, f p ∂μ.prod ν = 0) :
    f =ᵐ[μ.prod ν] 0 := by
  have huniv : ∫ p, f p ∂μ.prod ν = 0 := by
    simpa [Set.univ_prod_univ] using hrect Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
  suffices ∀ E, MeasurableSet E → ∫ p in E, f p ∂μ.prod ν = 0 from
    hf.ae_eq_zero_of_forall_setIntegral_eq_zero fun E hE _ ↦ this E hE
  intro E hE
  induction E, hE using MeasurableSpace.induction_on_inter
      generateFrom_prod.symm isPiSystem_prod with
  | empty => simp
  | basic E hE =>
    rcases hE with ⟨B, hB, D, hD, rfl⟩
    exact hrect B D hB hD
  | compl E hE ih =>
    have hadd := integral_add_compl hE hf
    linarith
  | iUnion g hdisj hmeas ih =>
    rw [integral_iUnion hmeas hdisj hf.integrableOn]
    simp [ih]

private lemma prod_kernel_ae_zero {Θ : Type*} {Ω : Type u} {Ω' : Type v}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {T : Θ → Ω → Ω} {S : Θ → Ω' → Ω'}
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hT : IsFamilyWeaklyMixing T μ) (hS : IsFamilyErgodic S ν)
    {f : Ω × Ω' → ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ p, ‖f p‖ ≤ 1)
    (hf_int : Integrable f (μ.prod ν)) (hf_zero_int : ∫ p, f p ∂μ.prod ν = 0)
    (hf_inv : ∀ θ, (fun p : Ω × Ω' ↦ f (T θ p.1, S θ p.2)) =ᵐ[μ.prod ν] f) :
    (fun p : Ω × Ω ↦ ∫ y, f (p.1, y) * f (p.2, y) ∂ν) =ᵐ[μ.prod μ] 0 := by
  have hT_mp := hT.isFamilyMeasurePreserving
  have hS_mp := hS.isFamilyMeasurePreserving
  let fY : Ω' → ℝ := fun y ↦ ∫ x, f (x, y) ∂μ
  have hfY_sm : StronglyMeasurable fY := hf_meas.stronglyMeasurable.integral_prod_left'
  have hfY_inv : ∀ θ, fY ∘ S θ =ᵐ[ν] fY := fun θ ↦ by
    have hswap : ∀ᵐ q : Ω' × Ω ∂ν.prod μ, f (T θ q.2, S θ q.1) = f (q.2, q.1) :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae (hf_inv θ)
    filter_upwards [Measure.ae_ae_of_ae_prod hswap] with y hy
    change ∫ x, f (x, S θ y) ∂μ = ∫ x, f (x, y) ∂μ
    have hslice : AEStronglyMeasurable (fun x ↦ f (x, S θ y)) μ :=
      (hf_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    rw [← integral_comp_measurePreserving (hT_mp θ) hslice]
    exact integral_congr_ae hy
  obtain ⟨c, hc⟩ := hS.ae_const_of_invariant hfY_sm.measurable hfY_inv
  have hc_zero : c = 0 := calc
    c = ∫ _, c ∂ν := by simp
    _ = ∫ y, fY y ∂ν := (integral_congr_ae hc).symm
    _ = ∫ p, f p ∂μ.prod ν := (integral_prod_symm f hf_int).symm
    _ = 0 := hf_zero_int
  have hfY_zero : fY =ᵐ[ν] 0 := hc.trans (Eventually.of_forall fun _ ↦ hc_zero)
  let F : Ω × Ω → ℝ := fun p ↦ ∫ y, f (p.1, y) * f (p.2, y) ∂ν
  have hprod_meas : Measurable (fun q : (Ω × Ω) × Ω' ↦ f (q.1.1, q.2) * f (q.1.2, q.2)) :=
    (hf_meas.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hf_meas.comp (measurable_fst.snd.prodMk measurable_snd))
  have hprod_int : Integrable (fun q : (Ω × Ω) × Ω' ↦ f (q.1.1, q.2) * f (q.1.2, q.2))
      ((μ.prod μ).prod ν) :=
    Integrable.of_bound hprod_meas.aestronglyMeasurable 1 (Eventually.of_forall fun q ↦ by
      rw [norm_mul]
      exact (mul_le_mul (hf_bdd _) (hf_bdd _) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
  have hF_inv :
      ∀ θ, F ∘ (fun p : Ω × Ω ↦ (T θ p.1, T θ p.2)) =ᵐ[μ.prod μ] F := fun θ ↦ by
    have hμ := Measure.ae_ae_of_ae_prod (hf_inv θ)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ,
      Measure.quasiMeasurePreserving_snd.ae hμ] with p hp1 hp2
    change ∫ y, f (T θ p.1, y) * f (T θ p.2, y) ∂ν = ∫ y, f (p.1, y) * f (p.2, y) ∂ν
    have hslice : AEStronglyMeasurable (fun y ↦ f (T θ p.1, y) * f (T θ p.2, y)) ν :=
      ((hf_meas.comp (measurable_const.prodMk measurable_id)).mul
        (hf_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    rw [← integral_comp_measurePreserving (hS_mp θ) hslice]
    refine integral_congr_ae ?_
    filter_upwards [hp1, hp2] with y hy1 hy2
    rw [hy1, hy2]
  obtain ⟨C, hC⟩ :=
    hT.ae_const_of_invariant hprod_meas.stronglyMeasurable.integral_prod_right'.measurable hF_inv
  have hC_zero : C = 0 := calc
    C = ∫ _, C ∂μ.prod μ := by simp
    _ = ∫ p, F p ∂μ.prod μ := (integral_congr_ae hC).symm
    _ = ∫ q, f (q.1.1, q.2) * f (q.1.2, q.2) ∂(μ.prod μ).prod ν :=
      (integral_prod _ hprod_int).symm
    _ = ∫ y, (∫ p, f (p.1, y) * f (p.2, y) ∂μ.prod μ) ∂ν :=
      integral_prod_symm _ hprod_int
    _ = ∫ y, fY y * fY y ∂ν := integral_congr_ae (Eventually.of_forall fun y ↦ by
      simpa [fY] using integral_prod_mul (μ := μ) (ν := μ)
        (fun x ↦ f (x, y)) (fun x ↦ f (x, y)))
    _ = ∫ _, (0 : ℝ) ∂ν :=
      integral_congr_ae (by filter_upwards [hfY_zero] with y hy; simp [hy])
    _ = 0 := by simp
  exact hC.trans (Eventually.of_forall fun _ ↦ hC_zero)

private lemma setIntegral_rect_eq_zero_of_kernel_zero {Ω : Type u} {Ω' : Type v}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : Ω × Ω' → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ p, ‖f p‖ ≤ 1) (hf_int : Integrable f (μ.prod ν))
    (hF_zero : (fun p : Ω × Ω ↦ ∫ y, f (p.1, y) * f (p.2, y) ∂ν) =ᵐ[μ.prod μ] 0)
    (B : Set Ω) (D : Set Ω') :
    ∫ p in B ×ˢ D, f p ∂μ.prod ν = 0 := by
  let g : Ω' → ℝ := fun y ↦ ∫ x in B, f (x, y) ∂μ
  have hg_sm : StronglyMeasurable g := hf_meas.stronglyMeasurable.integral_prod_left'
  have hg_bdd : ∀ y, ‖g y‖ ≤ 1 := fun y ↦ calc
    ‖∫ x in B, f (x, y) ∂μ‖ ≤ ∫ x in B, ‖f (x, y)‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _ in B, (1 : ℝ) ∂μ :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const 1) (Eventually.of_forall fun x ↦ hf_bdd (x, y))
    _ = μ.real B := by simp
    _ ≤ 1 := measureReal_le_one
  have hg_sq_int : Integrable (fun y ↦ (g y) ^ 2) ν :=
    Integrable.of_bound (hg_sm.pow 2).aestronglyMeasurable 1 (Eventually.of_forall fun y ↦ by
      rw [norm_pow]; have h1 := hg_bdd y; nlinarith [norm_nonneg (g y)])
  have hprod_meas : Measurable (fun q : (Ω × Ω) × Ω' ↦ f (q.1.1, q.2) * f (q.1.2, q.2)) :=
    (hf_meas.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hf_meas.comp (measurable_fst.snd.prodMk measurable_snd))
  have hprod_res_int :
      Integrable (fun q : (Ω × Ω) × Ω' ↦ f (q.1.1, q.2) * f (q.1.2, q.2))
        (((μ.prod μ).restrict (B ×ˢ B)).prod ν) :=
    Integrable.of_bound hprod_meas.aestronglyMeasurable 1 (Eventually.of_forall fun q ↦ by
      rw [norm_mul]
      exact (mul_le_mul (hf_bdd _) (hf_bdd _) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
  have hg_sq_zero : ∫ y, (g y) ^ 2 ∂ν = 0 := calc
    ∫ y, (g y) ^ 2 ∂ν = ∫ y, g y * g y ∂ν := by simp_rw [sq]
    _ = ∫ y, (∫ p in B ×ˢ B, f (p.1, y) * f (p.2, y) ∂μ.prod μ) ∂ν :=
      integral_congr_ae (Eventually.of_forall fun y ↦
        (setIntegral_prod_mul (μ := μ) (ν := μ)
          (fun x ↦ f (x, y)) (fun x ↦ f (x, y)) B B).symm)
    _ = ∫ q, f (q.1.1, q.2) * f (q.1.2, q.2) ∂(((μ.prod μ).restrict (B ×ˢ B)).prod ν) :=
      (integral_prod_symm _ hprod_res_int).symm
    _ = ∫ p in B ×ˢ B, (∫ y, f (p.1, y) * f (p.2, y) ∂ν) ∂μ.prod μ :=
      integral_prod _ hprod_res_int
    _ = ∫ _ in B ×ˢ B, (0 : ℝ) ∂μ.prod μ := integral_congr_ae (ae_restrict_of_ae hF_zero)
    _ = 0 := by simp
  have hg_ae : g =ᵐ[ν] 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun y ↦ sq_nonneg (g y)) hg_sq_int).mp
      hg_sq_zero] with y hy
    exact sq_eq_zero_iff.mp hy
  have hres_eq : (μ.prod ν).restrict (B ×ˢ D) = (μ.restrict B).prod (ν.restrict D) :=
    (Measure.prod_restrict B D).symm
  calc
    ∫ p in B ×ˢ D, f p ∂μ.prod ν
      = ∫ p, f p ∂(μ.restrict B).prod (ν.restrict D) := by rw [hres_eq]
    _ = ∫ y in D, g y ∂ν :=
      integral_prod_symm f (by rw [← hres_eq]; exact hf_int.integrableOn)
    _ = ∫ _ in D, (0 : ℝ) ∂ν := integral_congr_ae (ae_restrict_of_ae hg_ae)
    _ = 0 := by simp

/-- **Double ergodicity implies weak mixing (universe-polymorphic forward direction)**: if a
probability-preserving `Θ`-family `T` on `(Ω, μ)` is weakly mixing (i.e., `T × T` is ergodic on
`μ.prod μ`) and `S` is any ergodic probability-preserving `Θ`-family on `(Ω', ν)`, then the
diagonal product `T × S` is ergodic on `μ.prod ν`. -/
theorem IsFamilyWeaklyMixing.prod_ergodic {Θ : Type*} {Ω : Type u} {Ω' : Type v}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {T : Θ → Ω → Ω} {S : Θ → Ω' → Ω'}
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hT : IsFamilyWeaklyMixing T μ) (hS : IsFamilyErgodic S ν) :
    IsFamilyErgodic (fun θ (p : Ω × Ω') ↦ (T θ p.1, S θ p.2)) (μ.prod ν) := by
  refine ⟨hT.isFamilyMeasurePreserving.prod hS.isFamilyMeasurePreserving,
    fun A hA hA_inv ↦ ?_⟩
  let r : ℝ := (μ.prod ν).real A
  let f : Ω × Ω' → ℝ := fun p ↦ A.indicator (fun _ ↦ (1 : ℝ)) p - r
  have hf_meas : Measurable f := (measurable_const.indicator hA).sub measurable_const
  have hf_bdd : ∀ p, ‖f p‖ ≤ 1 := fun p ↦ by
    have hr0 : 0 ≤ r := measureReal_nonneg
    have hr1 : r ≤ 1 := measureReal_le_one
    rw [Real.norm_eq_abs]
    by_cases hp : p ∈ A <;> simp only [f, hp, Set.indicator_of_mem, Set.indicator_of_notMem,
      not_false_eq_true, abs_le] <;> constructor <;> linarith
  have hf_int : Integrable f (μ.prod ν) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (Eventually.of_forall hf_bdd)
  have hf_zero_int : ∫ p, f p ∂μ.prod ν = 0 := by
    rw [show ∫ p, f p ∂μ.prod ν =
        ∫ p, A.indicator (fun _ ↦ (1 : ℝ)) p ∂μ.prod ν - ∫ _, r ∂μ.prod ν from
      integral_sub ((integrable_const (1 : ℝ)).indicator hA) (integrable_const r)]
    simp [integral_indicator_const (1 : ℝ) hA, r]
  have hf_inv :
      ∀ θ, (fun p : Ω × Ω' ↦ f (T θ p.1, S θ p.2)) =ᵐ[μ.prod ν] f := fun θ ↦ by
    filter_upwards [hA_inv θ] with p hp
    have hiff : (T θ p.1, S θ p.2) ∈ A ↔ p ∈ A := by simpa [Set.mem_preimage] using hp
    by_cases hpA : p ∈ A <;> simp [f, hpA, hiff]
  have hF_zero := prod_kernel_ae_zero hT hS hf_meas hf_bdd hf_int hf_zero_int hf_inv
  have hf_zero : f =ᵐ[μ.prod ν] 0 := ae_eq_zero_of_forall_prod_setIntegral_eq_zero hf_int
    fun B D _ _ ↦ setIntegral_rect_eq_zero_of_kernel_zero hf_meas hf_bdd hf_int hF_zero B D
  by_cases hr : r = 0
  · exact Or.inl ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp hr)
  · right
    rw [← mem_ae_iff]
    filter_upwards [hf_zero] with p hp
    have hind : A.indicator (fun _ ↦ (1 : ℝ)) p = r := sub_eq_zero.mp hp
    by_contra hpA
    rw [Set.indicator_of_notMem hpA] at hind
    exact hr hind.symm

/-- **Double ergodicity characterization of weak mixing**: for a probability-preserving `Θ`-family
`T` on `(Ω, μ)`, `IsFamilyWeaklyMixing T μ` holds if and only if the diagonal product `T × S` is
ergodic for every ergodic probability-preserving `Θ`-family `S` on a probability space `(Ω', ν)`
in the same universe. -/
theorem isFamilyWeaklyMixing_iff_forall_isFamilyErgodic_prod {Θ : Type*} {Ω : Type u}
    [MeasurableSpace Ω] {T : Θ → Ω → Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] :
    IsFamilyWeaklyMixing T μ ↔
      ∀ {Ω' : Type u} [MeasurableSpace Ω'] {S : Θ → Ω' → Ω'} {ν : Measure Ω'}
        [IsProbabilityMeasure ν],
        IsFamilyErgodic S ν →
          IsFamilyErgodic (fun θ (p : Ω × Ω') ↦ (T θ p.1, S θ p.2)) (μ.prod ν) := by
  constructor
  · intro hT Ω' _ S ν _ hS
    exact hT.prod_ergodic hS
  · intro H
    let ν₀ : Measure PUnit.{u + 1} := Measure.dirac PUnit.unit
    have hν₀_erg : IsFamilyErgodic (fun (_ : Θ) (y : PUnit.{u + 1}) ↦ y) ν₀ := by
      refine ⟨fun _ ↦ MeasurePreserving.id ν₀, fun s _ _ ↦ ?_⟩
      rcases s.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
      · exact Or.inl (by simp)
      · right
        have hs : s = Set.univ :=
          Set.eq_univ_iff_forall.mpr fun z ↦ Subsingleton.elim z y ▸ hy
        simp [hs]
    have hprod₀ := H (Ω' := PUnit.{u + 1}) (S := fun _ y ↦ y) (ν := ν₀) hν₀_erg
    have hT_mp : IsFamilyMeasurePreserving T μ :=
      fun θ ↦ measurePreserving_fst_of_prod (g := id) (hprod₀.measurePreserving θ)
    have hT_erg : IsFamilyErgodic T μ :=
      hprod₀.factor_strict hT_mp measurePreserving_fst fun _ _ ↦ rfl
    exact H hT_erg

/-- The diagonal product of two weakly mixing probability-preserving `Θ`-families is weakly
mixing. -/
theorem IsFamilyWeaklyMixing.prod {Θ : Type*} {Ω : Type u} {Ω' : Type v}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {T : Θ → Ω → Ω} {S : Θ → Ω' → Ω'}
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hT : IsFamilyWeaklyMixing T μ) (hS : IsFamilyWeaklyMixing S ν) :
    IsFamilyWeaklyMixing (fun θ (p : Ω × Ω') ↦ (T θ p.1, S θ p.2)) (μ.prod ν) := by
  have h2 := hT.prod_ergodic (hT.prod_ergodic hS)
  have hmp1 := (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc μ ν ν).symm
  have hmp2 := (MeasurePreserving.id μ).prod
    ((Measure.measurePreserving_swap (μ := μ) (ν := ν)).prod (MeasurePreserving.id ν))
  have hmp3 := (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc ν μ ν)
  have hmp4 := (measurePreserving_prodAssoc μ ν (μ.prod ν)).symm
  have hφ := hmp4.comp (hmp3.comp (hmp2.comp hmp1))
  have hprod_mp := (hT.isFamilyMeasurePreserving.prod hS.isFamilyMeasurePreserving).prod
    (hT.isFamilyMeasurePreserving.prod hS.isFamilyMeasurePreserving)
  exact h2.factor_strict hprod_mp hφ fun _ _ ↦ rfl

end DoubleErgodicity

/-! ### 4. Absolute-continuity and extreme-point characterizations of ergodicity -/

section ExtremeAndAC

variable {Θ Ω : Type*} [MeasurableSpace Ω]

private lemma measurePreserving_restrict_of_ae_inv {f : Ω → Ω} {μ : Measure Ω}
    (hf : MeasurePreserving f μ μ) {s : Set Ω} (hs : MeasurableSet s)
    (hinv : f ⁻¹' s =ᵐ[μ] s) :
    MeasurePreserving f (μ.restrict s) (μ.restrict s) := by
  refine ⟨hf.measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply hf.measurable hA, Measure.restrict_apply (hf.measurable hA),
    Measure.restrict_apply hA]
  have hset : f ⁻¹' A ∩ s =ᵐ[μ] f ⁻¹' (A ∩ s) := by
    rw [Set.preimage_inter]
    exact EventuallyEqSet.inter EventuallyEqSet.rfl hinv.symm
  rw [measure_congr hset, hf.measure_preimage (hA.inter hs).nullMeasurableSet]

/-- If `T` is ergodic for a finite measure `μ`, then every finite `T`-invariant measure `ν ≪ μ`
is a scalar multiple of `μ`. -/
theorem IsFamilyErgodic.eq_smul_of_absolutelyContinuous {T : Θ → Ω → Ω}
    {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : IsFamilyErgodic T μ) (hTν : IsFamilyMeasurePreserving T ν) (hνμ : ν ≪ μ) :
    ∃ c : ℝ≥0∞, ν = c • μ := by
  have hinv : ∀ θ, ν.rnDeriv μ ∘ T θ =ᵐ[μ] ν.rnDeriv μ :=
    fun θ ↦ (hTν θ).rnDeriv_comp_aeEq (hμ.measurePreserving θ)
  obtain ⟨c, hc⟩ := hμ.ae_const_of_invariant (Measure.measurable_rnDeriv ν μ) hinv
  refine ⟨c, ?_⟩
  ext s _
  calc
    ν s = ∫⁻ a in s, ν.rnDeriv μ a ∂μ := (Measure.setLIntegral_rnDeriv hνμ s).symm
    _ = ∫⁻ _ in s, c ∂μ := lintegral_congr_ae (ae_restrict_of_ae hc)
    _ = (c • μ) s := by simp

/-- If `T` is ergodic for a probability measure `μ`, then every `T`-invariant probability measure
absolutely continuous with respect to `μ` equals `μ`. -/
theorem IsFamilyErgodic.eq_of_absolutelyContinuous {T : Θ → Ω → Ω}
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsFamilyErgodic T μ) (hTν : IsFamilyMeasurePreserving T ν) (hνμ : ν ≪ μ) :
    ν = μ := by
  obtain ⟨c, rfl⟩ := hμ.eq_smul_of_absolutelyContinuous hTν hνμ
  have hc : c = 1 := by simpa using (measure_univ : (c • μ) Set.univ = 1)
  simp [hc]

/-- **Absolute-continuity criterion for ergodicity**: a `T`-invariant probability measure `μ` is
ergodic if and only if every `T`-invariant probability measure `ν ≪ μ` equals `μ`. -/
theorem isFamilyErgodic_iff_forall_ac_eq {T : Θ → Ω → Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hT : IsFamilyMeasurePreserving T μ) :
    IsFamilyErgodic T μ ↔
      ∀ (ν : Measure Ω), IsProbabilityMeasure ν → IsFamilyMeasurePreserving T ν →
        ν ≪ μ → ν = μ := by
  constructor
  · intro hμ ν _ hTν hνμ
    exact hμ.eq_of_absolutelyContinuous hTν hνμ
  · intro H
    refine ⟨hT, fun s hs hinv ↦ ?_⟩
    by_contra hne
    push Not at hne
    rcases hne with ⟨hs0, hsc0⟩
    let ν : Measure Ω := (μ s)⁻¹ • μ.restrict s
    have hν_prob : IsProbabilityMeasure ν := ⟨by
      simp [ν, ENNReal.inv_mul_cancel hs0 (measure_ne_top μ s)]⟩
    have hν_mp : IsFamilyMeasurePreserving T ν := fun θ ↦
      (measurePreserving_restrict_of_ae_inv (hT θ) hs (hinv θ)).smul_measure (μ s)⁻¹
    have heq : ν = μ :=
      H ν hν_prob hν_mp (Measure.restrict_le_self.absolutelyContinuous.smul_left (μ s)⁻¹)
    exact hsc0 (by rw [← heq]; simp [ν, Measure.restrict_apply hs.compl])

/-- **Extreme-point criterion for ergodicity**: a `T`-invariant probability measure `μ` is ergodic
if and only if whenever `μ = t • ν₁ + (1 - t) • ν₂` for `t ∈ Ioo 0 1` and `T`-invariant
probability measures `ν₁, ν₂`, one has `ν₁ = μ`. -/
theorem isFamilyErgodic_iff_extreme_convex {T : Θ → Ω → Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hT : IsFamilyMeasurePreserving T μ) :
    IsFamilyErgodic T μ ↔
      ∀ (ν₁ ν₂ : Measure Ω) (t : ℝ≥0∞),
        IsProbabilityMeasure ν₁ → IsProbabilityMeasure ν₂ →
        IsFamilyMeasurePreserving T ν₁ → IsFamilyMeasurePreserving T ν₂ →
        t ∈ Set.Ioo (0 : ℝ≥0∞) 1 →
        μ = t • ν₁ + (1 - t) • ν₂ → ν₁ = μ := by
  constructor
  · intro hμ ν₁ ν₂ t _ _ hTν₁ _ ht hconv
    have hν₁_ac : ν₁ ≪ μ := by
      rw [hconv]
      exact (Measure.absolutelyContinuous_smul ht.1.ne').trans
        (Measure.AbsolutelyContinuous.add_right Measure.AbsolutelyContinuous.rfl _)
    exact hμ.eq_of_absolutelyContinuous hTν₁ hν₁_ac
  · intro H
    refine ⟨hT, fun s hs hinv ↦ ?_⟩
    by_contra hne
    push Not at hne
    rcases hne with ⟨hs0, hsc0⟩
    have hsum : μ s + μ sᶜ = 1 := by rw [measure_add_measure_compl hs, measure_univ]
    have hlt1 : μ s < 1 := hsum ▸ ENNReal.lt_add_right (measure_ne_top μ s) hsc0
    have hsub : 1 - μ s = μ sᶜ := by
      rw [← hsum, ENNReal.add_sub_cancel_left (measure_ne_top μ s)]
    let ν₁ : Measure Ω := (μ s)⁻¹ • μ.restrict s
    let ν₂ : Measure Ω := (μ sᶜ)⁻¹ • μ.restrict sᶜ
    have hν₁_prob : IsProbabilityMeasure ν₁ := ⟨by
      simp [ν₁, ENNReal.inv_mul_cancel hs0 (measure_ne_top μ s)]⟩
    have hν₂_prob : IsProbabilityMeasure ν₂ := ⟨by
      simp [ν₂, ENNReal.inv_mul_cancel hsc0 (measure_ne_top μ sᶜ)]⟩
    have hν₁_mp : IsFamilyMeasurePreserving T ν₁ := fun θ ↦
      (measurePreserving_restrict_of_ae_inv (hT θ) hs (hinv θ)).smul_measure (μ s)⁻¹
    have hν₂_mp : IsFamilyMeasurePreserving T ν₂ := fun θ ↦
      (measurePreserving_restrict_of_ae_inv (hT θ) hs.compl
        (by simpa [Set.preimage_compl] using (hinv θ).compl)).smul_measure (μ sᶜ)⁻¹
    have hconv : μ = μ s • ν₁ + (1 - μ s) • ν₂ := by
      rw [hsub]
      simp only [ν₁, ν₂, smul_smul, ENNReal.mul_inv_cancel hs0 (measure_ne_top μ s),
        ENNReal.mul_inv_cancel hsc0 (measure_ne_top μ sᶜ), one_smul]
      exact (Measure.restrict_add_restrict_compl hs).symm
    have heq := H ν₁ ν₂ (μ s) hν₁_prob hν₂_prob hν₁_mp hν₂_mp
      ⟨pos_iff_ne_zero.mpr hs0, hlt1⟩ hconv
    exact hsc0 (by rw [← heq]; simp [ν₁, Measure.restrict_apply hs.compl])

end ExtremeAndAC

/-! ### 5. Null `Θ`-systems on infinite and σ-finite measure spaces -/

section NullSystems

variable {Θ L : Type*} [MeasurableSpace L]

/-- A `Θ`-indexed family `T : Θ → L → L` on `(L, ℓ)` is **null** if it admits no
a.e.-invariant measurable set of positive finite measure, i.e., every measurable `T`-invariant
set has measure `0` or `⊤`. -/
def IsNullFamily (T : Θ → L → L) (ℓ : Measure L) : Prop :=
  ∀ A : Set L, MeasurableSet A → (∀ θ, T θ ⁻¹' A =ᵐ[ℓ] A) →
    ℓ A = 0 ∨ ℓ A = ⊤

/-- Definitional equality unfolding `MeasureTheory.IsNullFamily`. -/
lemma isNullFamily_def (T : Θ → L → L) (ℓ : Measure L) :
    IsNullFamily T ℓ =
      ∀ A : Set L, MeasurableSet A → (∀ θ, T θ ⁻¹' A =ᵐ[ℓ] A) →
        ℓ A = 0 ∨ ℓ A = ⊤ :=
  rfl

@[simp, grind =]
lemma isNullFamily_iff {T : Θ → L → L} {ℓ : Measure L} :
    IsNullFamily T ℓ ↔
      ∀ A : Set L, MeasurableSet A → (∀ θ, T θ ⁻¹' A =ᵐ[ℓ] A) →
        ℓ A = 0 ∨ ℓ A = ⊤ :=
  Iff.rfl

/-- Every invariant measurable set of finite measure for a null family has measure zero. -/
theorem IsNullFamily.measure_eq_zero_of_lt_top {T : Θ → L → L} {ℓ : Measure L}
    (hnull : IsNullFamily T ℓ) {A : Set L} (hA : MeasurableSet A)
    (hinv : ∀ θ, T θ ⁻¹' A =ᵐ[ℓ] A) (hfin : ℓ A < ⊤) : ℓ A = 0 :=
  (hnull A hA hinv).resolve_right hfin.ne

/-- Every ergodic family on an infinite measure space (`ℓ Set.univ = ⊤`) is null. -/
theorem IsFamilyErgodic.isNullFamily_of_measure_univ_eq_top {T : Θ → L → L} {ℓ : Measure L}
    (h : IsFamilyErgodic T ℓ) (hinf : ℓ Set.univ = ⊤) : IsNullFamily T ℓ := by
  intro A hA hinv
  rcases h.2 A hA hinv with h0 | hc0
  · exact Or.inl h0
  · right
    have hadd := measure_add_measure_compl (μ := ℓ) hA
    rw [hc0, add_zero, hinf] at hadd
    exact hadd

/-- Every measurable integrable function into a normed group (in particular `ℝ` or `ℂ`) that is
almost everywhere invariant under a null `Θ`-family vanishes almost everywhere. -/
theorem IsNullFamily.ae_eq_zero_of_integrable_invariant {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {T : Θ → L → L} {ℓ : Measure L} (hnull : IsNullFamily T ℓ) {f : L → E}
    (hf_meas : Measurable f) (hf : Integrable f ℓ) (hinv : ∀ θ, f ∘ T θ =ᵐ[ℓ] f) :
    f =ᵐ[ℓ] 0 := by
  let A : ℕ → Set L := fun n ↦ {x | ((n : ℝ) + 1)⁻¹ ≤ ‖f x‖}
  have hA_zero : ∀ n : ℕ, ℓ (A n) = 0 := fun n ↦ by
    have hAm : MeasurableSet (A n) :=
      measurableSet_le measurable_const (continuous_norm.measurable.comp hf_meas)
    have hA_inv : ∀ θ, T θ ⁻¹' A n =ᵐ[ℓ] A n := fun θ ↦
      ((hinv θ).mono fun x hx ↦ by
        change f (T θ x) = f x at hx
        simp only [A, Set.mem_preimage, Set.mem_ofPred_eq, hx]).set_eq
    have hc_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ((n : ℝ) + 1)⁻¹ :=
      ENNReal.ofReal_pos.mpr (by positivity)
    have hmarkov :
        ENNReal.ofReal ((n : ℝ) + 1)⁻¹ * ℓ (A n) ≤ ∫⁻ x, ‖f x‖ₑ ∂ℓ := by
      have hsub : A n ⊆ {x | ENNReal.ofReal ((n : ℝ) + 1)⁻¹ ≤ ‖f x‖ₑ} :=
        fun x hx ↦ by
          change ENNReal.ofReal ((n : ℝ) + 1)⁻¹ ≤ ‖f x‖ₑ
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal hx
      exact (mul_le_mul_right (measure_mono hsub) _).trans
        (mul_meas_ge_le_lintegral₀ hf.aestronglyMeasurable.eNorm _)
    have hfin : ℓ (A n) < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top hc_pos.ne'] at hmarkov
      exact hf.2.not_ge hmarkov
    exact hnull.measure_eq_zero_of_lt_top hAm hA_inv hfin
  have hsupp : {x | f x ≠ 0} ⊆ ⋃ n : ℕ, A n := fun x hx ↦ by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hx)
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    simpa [A, one_div] using hn.le
  exact ae_iff.mpr (measure_mono_null hsupp (measure_iUnion_null hA_zero))

/-- Version of `IsNullFamily.ae_eq_zero_of_integrable_invariant` for a measure-preserving null
family requiring only `Integrable f ℓ` (without explicit `Measurable f`). -/
theorem IsNullFamily.ae_eq_zero_of_integrable_invariant_ae {E : Type*} [NormedAddCommGroup E]
    {T : Θ → L → L} {ℓ : Measure L} (hnull : IsNullFamily T ℓ)
    (hT : IsFamilyMeasurePreserving T ℓ) {f : L → E}
    (hf : Integrable f ℓ) (hinv : ∀ θ, f ∘ T θ =ᵐ[ℓ] f) :
    f =ᵐ[ℓ] 0 := by
  borelize E
  let g : L → E := hf.aestronglyMeasurable.mk f
  have hfg : f =ᵐ[ℓ] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg_inv : ∀ θ, g ∘ T θ =ᵐ[ℓ] g := fun θ ↦
    ((hT θ).quasiMeasurePreserving.ae_eq_comp hfg.symm).trans ((hinv θ).trans hfg)
  exact hfg.trans (hnull.ae_eq_zero_of_integrable_invariant
    hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable (hf.congr hfg) hg_inv)

/-- **Absence of finite-dimensional Koopman-invariant subspaces**: if a measure-preserving
`Θ`-family `T` on `(L, ℓ)` is null, then every finite-dimensional subspace `W` of `Lp ℂ 2 ℓ`
invariant under all Koopman operators `Lp.compMeasurePreserving (T θ) (hT θ)` is trivial. -/
theorem IsNullFamily.no_nontrivial_finiteDimensional_invariant_subspace
    {T : Θ → L → L} {ℓ : Measure L} (hnull : IsNullFamily T ℓ)
    (hT : IsFamilyMeasurePreserving T ℓ)
    (W : Submodule ℂ (Lp ℂ 2 ℓ)) [FiniteDimensional ℂ W]
    (hW : ∀ θ (f : Lp ℂ 2 ℓ), f ∈ W → Lp.compMeasurePreserving (T θ) (hT θ) f ∈ W) :
    W = ⊥ := by
  let n : ℕ := Module.finrank ℂ W
  let e : OrthonormalBasis (Fin n) ℂ W := stdOrthonormalBasis ℂ W
  let eLp : Fin n → Lp ℂ 2 ℓ := fun i ↦ (e i : Lp ℂ 2 ℓ)
  let ρ : L → ℝ := fun x ↦ ∑ i : Fin n, ‖(eLp i : L → ℂ) x‖ ^ 2
  have hterm_int :
      ∀ i : Fin n, Integrable (fun x ↦ ‖(eLp i : L → ℂ) x‖ ^ 2) ℓ := fun i ↦
    (Lp.memLp (eLp i)).norm.integrable_sq
  have hρ_int : Integrable ρ ℓ := integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i
  have hρ_inv : ∀ θ, ρ ∘ T θ =ᵐ[ℓ] ρ := fun θ ↦ by
    let U : Lp ℂ 2 ℓ →ₗᵢ[ℂ] Lp ℂ 2 ℓ :=
      Lp.compMeasurePreservingₗᵢ ℂ (T θ) (hT θ)
    let U_W : W →ₗᵢ[ℂ] W :=
      { toLinearMap :=
          { toFun := fun w ↦ ⟨U w.val, hW θ w.val w.property⟩
            map_add' := fun u v ↦ Subtype.ext (U.map_add u.val v.val)
            map_smul' := fun c u ↦ Subtype.ext (U.map_smul c u.val) }
        norm_map' := fun u ↦ U.norm_map u.val }
    let U_eq : W ≃ₗᵢ[ℂ] W :=
      LinearIsometryEquiv.ofSurjective U_W (LinearMap.injective_iff_surjective.mp U_W.injective)
    let e' : OrthonormalBasis (Fin n) ℂ W := e.map U_eq
    have he'_apply : ∀ i : Fin n, e' i = U_W (e i) := fun i ↦ by
      change U_eq (e i) = U_W (e i)
      rfl
    have he_ae : ∀ i : Fin n, ∀ᵐ x ∂ℓ,
        (eLp i : L → ℂ) (T θ x) =
          ∑ j : Fin n, ⟪e j, U_W (e i)⟫_ℂ * (eLp j : L → ℂ) x := by
      intro i
      have hLp : Lp.compMeasurePreserving (T θ) (hT θ) (eLp i) =
          ∑ j : Fin n, ⟪e j, U_W (e i)⟫_ℂ • eLp j := by
        simpa [U_W, U, eLp, Submodule.coe_sum, Submodule.coe_smul] using
          congr_arg Subtype.val (e.sum_repr' (U_W (e i))).symm
      have hsmul : ∀ j : Fin n,
          ((⟪e j, U_W (e i)⟫_ℂ • eLp j : Lp ℂ 2 ℓ) : L → ℂ) =ᵐ[ℓ]
            fun x ↦ ⟪e j, U_W (e i)⟫_ℂ * (eLp j : L → ℂ) x := fun j ↦ by
        filter_upwards [Lp.coeFn_smul ⟪e j, U_W (e i)⟫_ℂ (eLp j)] with x hx
        simpa [Pi.smul_apply, smul_eq_mul] using hx
      filter_upwards [Lp.coeFn_compMeasurePreserving (eLp i) (hT θ),
        Lp.coeFn_finsetSum Finset.univ (fun j : Fin n ↦ ⟪e j, U_W (e i)⟫_ℂ • eLp j),
        ae_all_iff.mpr hsmul] with x hx1 hxsum hx2
      change (Lp.compMeasurePreserving (T θ) (hT θ) (eLp i) : L → ℂ) x =
        (eLp i : L → ℂ) (T θ x) at hx1
      rw [← hx1, hLp, hxsum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ ↦ hx2 j
    filter_upwards [ae_all_iff.mpr he_ae] with x hx
    let w : W := ∑ j : Fin n, starRingEnd ℂ ((eLp j : L → ℂ) x) • e j
    have hw_inner : ∀ i : Fin n, ⟪w, e i⟫_ℂ = (eLp i : L → ℂ) x := fun i ↦ by
      simp only [w, sum_inner, inner_smul_left, starRingEnd_self_apply]
      rw [Finset.sum_eq_single i]
      · simp [e.orthonormal.1 i]
      · intro j _ hji; simp [e.orthonormal.2 hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hw_inner' : ∀ i : Fin n, ⟪w, e' i⟫_ℂ = (eLp i : L → ℂ) (T θ x) := fun i ↦ by
      rw [he'_apply i, hx i]
      simp only [w, sum_inner, inner_smul_left, starRingEnd_self_apply]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    change ∑ i : Fin n, ‖(eLp i : L → ℂ) (T θ x)‖ ^ 2 =
      ∑ i : Fin n, ‖(eLp i : L → ℂ) x‖ ^ 2
    simp_rw [← hw_inner', ← hw_inner]
    exact (e'.sum_sq_norm_inner_left w).trans (e.sum_sq_norm_inner_left w).symm
  have hρ_zero : ρ =ᵐ[ℓ] 0 := hnull.ae_eq_zero_of_integrable_invariant_ae hT hρ_int hρ_inv
  have hnorm_sq : ∀ i : Fin n, ∫ x, ‖(eLp i : L → ℂ) x‖ ^ 2 ∂ℓ = 1 := fun i ↦ by
    have hre : RCLike.re (⟪eLp i, eLp i⟫_ℂ) = ‖eLp i‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    have h2 : ∫ x, ‖(eLp i : L → ℂ) x‖ ^ 2 ∂ℓ = ‖eLp i‖ ^ 2 := by
      rw [← hre, L2.inner_def, ← integral_re (L2.integrable_inner (eLp i) (eLp i))]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    have hn : ‖eLp i‖ = 1 := e.orthonormal.1 i
    rw [h2, hn, one_pow]
  have hn_zero : (n : ℝ) = 0 := calc
    (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
    _ = ∑ i : Fin n, ∫ x, ‖(eLp i : L → ℂ) x‖ ^ 2 ∂ℓ :=
      Finset.sum_congr rfl fun i _ ↦ (hnorm_sq i).symm
    _ = ∫ x, ρ x ∂ℓ := (integral_finsetSum Finset.univ fun i _ ↦ hterm_int i).symm
    _ = ∫ _, (0 : ℝ) ∂ℓ := integral_congr_ae hρ_zero
    _ = 0 := by simp
  exact Submodule.finrank_eq_zero.mp (Nat.cast_eq_zero.mp hn_zero)

end NullSystems

/-! ### 6. `[Nontrivial]` non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def uniformBool : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count

private lemma isProbabilityMeasure_uniformBool : IsProbabilityMeasure uniformBool := ⟨by
  simp only [uniformBool, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_bool, Nat.cast_ofNat]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

private lemma measurePreserving_count_of_equiv {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (e : α ≃ α) :
    MeasurePreserving e Measure.count Measure.count := by
  refine ⟨Measurable.of_discrete, ?_⟩
  ext s hs
  rw [Measure.map_apply Measurable.of_discrete hs,
    Measure.count_apply MeasurableSet.of_discrete, Measure.count_apply hs,
    show e ⁻¹' s = e.symm '' s from (e.image_symm_eq_preimage s).symm]
  exact congr_arg ENat.toENNReal (e.symm.injective.encard_image s)

private lemma isFamilyErgodic_bool_not {c : ℝ≥0∞} (hc : c ≠ 0) :
    IsFamilyErgodic (fun (_ : Unit) (b : Bool) ↦ !b) (c • Measure.count) := by
  let e : Bool ≃ Bool := ⟨fun b ↦ !b, fun b ↦ !b, Bool.not_not, Bool.not_not⟩
  refine ⟨fun _ ↦ (measurePreserving_count_of_equiv e).smul_measure c, fun s _ hinv ↦ ?_⟩
  have hpt : ∀ b : Bool, ((!b) ∈ s) = (b ∈ s) := fun b ↦ propext <| by
    by_contra hne
    have hsub : {b} ⊆ {x : Bool | ¬ (((!x) ∈ s) ↔ (x ∈ s))} := fun x hx ↦ by
      rw [Set.mem_singleton_iff] at hx; subst hx; exact hne
    have h0 := measure_mono_null hsub (ae_iff.mp (hinv ()))
    simp [hc] at h0
  by_cases ht : true ∈ s
  · right
    have hf : false ∈ s := by simpa [ht] using (hpt true).symm
    have hsc : sᶜ = ∅ := by ext b; cases b <;> simp [ht, hf]
    simp [hsc]
  · left
    have hf : false ∉ s := by simpa [ht] using (hpt true).symm
    have hs : s = ∅ := by ext b; cases b <;> simp [ht, hf]
    simp [hs]

/-- Positive ergodicity and negative weak-mixing witness on a `[Nontrivial]` probability space:
Boolean negation on `Bool` with uniform probability measure is ergodic (`IsFamilyErgodic`) yet
fails to be weakly mixing (`¬ IsFamilyWeaklyMixing`), witnessed by the invariant diagonal. -/
theorem exists_nontrivial_isFamilyErgodic_and_not_isFamilyWeaklyMixing :
    ∃ (Θ Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (T : Θ → Ω → Ω) (μ : Measure Ω),
      IsProbabilityMeasure μ ∧ IsFamilyErgodic T μ ∧ ¬ IsFamilyWeaklyMixing T μ := by
  have hprob := isProbabilityMeasure_uniformBool
  have hnot_wm :
      ¬ IsFamilyWeaklyMixing (fun (_ : Unit) (b : Bool) ↦ !b) uniformBool := fun hwm ↦ by
    let Δ : Set (Bool × Bool) := {p | p.1 = p.2}
    have hΔ_inv : ∀ _ : Unit,
        (fun p : Bool × Bool ↦ (!p.1, !p.2)) ⁻¹' Δ =ᵐ[uniformBool.prod uniformBool] Δ :=
      fun _ ↦ EventuallyEqSet.of_eq <| by ext ⟨a, b⟩; cases a <;> cases b <;> simp [Δ]
    have hpt_pos : ∀ p : Bool × Bool, (uniformBool.prod uniformBool) {p} ≠ 0 :=
      fun ⟨a, b⟩ ↦ by
      rw [← Set.singleton_prod_singleton, Measure.prod_prod]
      exact mul_ne_zero (by simp [uniformBool]) (by simp [uniformBool])
    rcases hwm.2 Δ MeasurableSet.of_discrete hΔ_inv with h0 | hc0
    · exact hpt_pos (true, true) (measure_mono_null (Set.singleton_subset_iff.mpr rfl) h0)
    · exact hpt_pos (true, false)
        (measure_mono_null (Set.singleton_subset_iff.mpr (by simp [Δ])) hc0)
  exact ⟨Unit, Bool, inferInstance, inferInstance, fun _ b ↦ !b, uniformBool, hprob,
    isFamilyErgodic_bool_not (by simp), hnot_wm⟩

/-- Negative ergodicity witness on a `[Nontrivial]` probability space: the identity family on
`Bool` with uniform probability measure is measure-preserving yet not ergodic. -/
theorem exists_nontrivial_isFamilyMeasurePreserving_not_isFamilyErgodic :
    ∃ (Θ Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (T : Θ → Ω → Ω) (μ : Measure Ω),
      IsProbabilityMeasure μ ∧ IsFamilyMeasurePreserving T μ ∧ ¬ IsFamilyErgodic T μ := by
  have hprob := isProbabilityMeasure_uniformBool
  have hnot_erg :
      ¬ IsFamilyErgodic (fun (_ : Unit) (b : Bool) ↦ b) uniformBool := fun herg ↦ by
    rcases herg.2 {true} MeasurableSet.of_discrete (fun _ ↦ EventuallyEqSet.rfl) with h0 | hc0
    · simp [uniformBool] at h0
    · have hf0 : uniformBool {false} = 0 := measure_mono_null (by simp) hc0
      simp [uniformBool] at hf0
  exact ⟨Unit, Bool, inferInstance, inferInstance, fun _ b ↦ b, uniformBool, hprob,
    fun _ ↦ MeasurePreserving.id uniformBool, hnot_erg⟩

/-- Positive weak-mixing witness on a `[Nontrivial]` probability space: the fair two-sided
Bernoulli shift on `ℤ → Bool` is weakly mixing (`IsFamilyWeaklyMixing`). -/
theorem exists_nontrivial_isFamilyWeaklyMixing :
    ∃ (Θ Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (T : Θ → Ω → Ω) (μ : Measure Ω),
      IsProbabilityMeasure μ ∧ IsFamilyWeaklyMixing T μ := by
  let T : (ℤ → Bool) → (ℤ → Bool) := coordShift (fun k : ℤ ↦ k + 1)
  let μ : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure
  have hsm : IsStronglyMixing T μ :=
    isStronglyMixing_coordShift_add_infinitePi uniformBoolMeasure (a := (1 : ℤ))
      (fun _ hn ↦ by simpa using hn)
  have hwm : IsFamilyWeaklyMixing (fun (_ : Unit) ↦ T) μ :=
    isFamilyErgodic_unit_iff.mpr (hsm.isWeaklyMixing.ergodic_prod hsm.isWeaklyMixing.ergodic)
  have hnt : Nontrivial (ℤ → Bool) :=
    ⟨⟨fun _ ↦ true, fun _ ↦ false, fun h ↦ Bool.false_ne_true (congr_fun h 0).symm⟩⟩
  exact ⟨Unit, ℤ → Bool, inferInstance, hnt, fun _ ↦ T, μ, inferInstance, hwm⟩

/-- Positive null-system witness on a `[Nontrivial]` σ-finite infinite measure space: translation
by `1` on `(ℤ, Measure.count)` is measure-preserving, ergodic, and null. -/
theorem exists_nontrivial_isNullFamily :
    ∃ (Θ L : Type) (_ : MeasurableSpace L) (_ : Nontrivial L)
      (T : Θ → L → L) (ℓ : Measure L),
      SigmaFinite ℓ ∧ IsFamilyMeasurePreserving T ℓ ∧
        IsFamilyErgodic T ℓ ∧ IsNullFamily T ℓ := by
  let T : Unit → ℤ → ℤ := fun _ n ↦ n + 1
  have hmp : IsFamilyMeasurePreserving T Measure.count :=
    fun _ ↦ measurePreserving_count_of_equiv (Equiv.addRight (1 : ℤ))
  have herg : IsFamilyErgodic T Measure.count := by
    refine ⟨hmp, fun s _ hinv ↦ ?_⟩
    have hpt : ∀ n : ℤ, (n + 1 ∈ s) = (n ∈ s) := fun n ↦ propext <| by
      by_contra hne
      have hsub : ({n} : Set ℤ) ⊆ {k : ℤ | ¬ ((k + 1 ∈ s) ↔ (k ∈ s))} := fun k hk ↦ by
        rw [Set.mem_singleton_iff] at hk; subst hk; exact hne
      have h0 := measure_mono_null hsub (ae_iff.mp (hinv ()))
      simp at h0
    have hall : ∀ n : ℤ, n ∈ s ↔ (0 : ℤ) ∈ s := fun n ↦ by
      induction n using Int.induction_on with
      | zero => rfl
      | succ k ih => rw [hpt k, ih]
      | pred k ih =>
        have hstep := hpt (-(k : ℤ) - 1)
        rw [sub_add_cancel] at hstep
        exact (iff_of_eq hstep).symm.trans ih
    by_cases h0 : (0 : ℤ) ∈ s
    · right; simp [Set.eq_univ_iff_forall.mpr fun n ↦ (hall n).mpr h0]
    · left; simp [Set.eq_empty_iff_forall_notMem.mpr fun n hn ↦ h0 ((hall n).mp hn)]
  exact ⟨Unit, ℤ, inferInstance, inferInstance, T, Measure.count, inferInstance, hmp, herg,
    herg.isNullFamily_of_measure_univ_eq_top (by simp)⟩

/-- Negative null-system and sharpness witness on a `[Nontrivial]` space: Boolean negation on
`(Bool, Measure.count)` is ergodic yet not null, showing that the infinite-measure assumption in
`IsFamilyErgodic.isNullFamily_of_measure_univ_eq_top` cannot be dropped. -/
theorem exists_nontrivial_isFamilyErgodic_not_isNullFamily :
    ∃ (Θ L : Type) (_ : MeasurableSpace L) (_ : Nontrivial L)
      (T : Θ → L → L) (ℓ : Measure L),
      IsFamilyErgodic T ℓ ∧ ¬ IsNullFamily T ℓ := by
  have herg : IsFamilyErgodic (fun (_ : Unit) (b : Bool) ↦ !b) Measure.count := by
    simpa using isFamilyErgodic_bool_not (c := 1) one_ne_zero
  have hnot_null :
      ¬ IsNullFamily (fun (_ : Unit) (b : Bool) ↦ !b) Measure.count := fun hnull ↦ by
    rcases hnull Set.univ MeasurableSet.univ (fun _ ↦ EventuallyEqSet.rfl) with h0 | htop
    · rw [Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_bool] at h0
      norm_num at h0
    · simp at htop
  exact ⟨Unit, Bool, inferInstance, inferInstance, fun _ b ↦ !b, Measure.count,
    herg, hnot_null⟩

end Witnesses

end MeasureTheory
