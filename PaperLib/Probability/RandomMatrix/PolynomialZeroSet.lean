/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Almost-Sure Nonvanishing of Multivariate Polynomials on Atomless Random Variables

Extending `TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus`, this module establishes
almost-sure nonvanishing of nonzero multivariate polynomials evaluated along injective measurable
embeddings (such as `ℝ ↪ ℂ`) on finite products of `σ`-finite measures without point masses, and
deduces the corresponding almost-sure nonvanishing statements for mutually independent atomless
random variables.

## Main declarations

* `MvPolynomial.measurable_eval_comp`: measurability of polynomial evaluation composed
  coordinatewise with a measurable map `φ : R → K`.
* `MvPolynomial.measurableSet_setOfPred_eval_comp_eq_zero`: measurability of the pulled-back
  zero locus `{x : ι → R | P.eval (fun i ↦ φ (x i)) = 0}`.
* `MvPolynomial.measure_pi_setOfPred_eval_comp_eq_zero`: for a finite product of `σ`-finite
  measures with `NullSingletonClass` and an injective measurable map `φ : R → K` into a measurable
  integral domain `K`, the pulled-back zero locus of any nonzero `P : MvPolynomial ι K` has
  product measure `0`.
* `MeasureTheory.ae_mvPolynomial_eval_comp_ne_zero_of_pi`: almost-sure nonvanishing under
  `Measure.pi μ` for general injective measurable `φ : R → K`.
* `MeasureTheory.ae_mvPolynomial_eval_ne_zero_of_pi`: almost-sure nonvanishing under
  `Measure.pi μ` for nonzero `P : MvPolynomial σ ℝ`.
* `MeasureTheory.ae_mvPolynomial_eval_complex_ne_zero_of_pi`: almost-sure nonvanishing under
  `Measure.pi μ` for nonzero `P : MvPolynomial σ ℂ` evaluated on real coordinates.
* `ProbabilityTheory.iIndepFun.ae_mvPolynomial_eval_comp_ne_zero`: almost-sure nonvanishing for
  a.e.-measurable mutually independent random variables with atomless marginals under general
  injective measurable `φ : R → K`.
* `ProbabilityTheory.iIndepFun.ae_mvPolynomial_eval_ne_zero`: almost-sure nonvanishing for
  mutually independent real random variables with atomless marginals and nonzero
  `P : MvPolynomial σ ℂ`.
* `ProbabilityTheory.iIndepFun.ae_mvPolynomial_eval_real_ne_zero`: real-coefficient counterpart
  for nonzero `P : MvPolynomial σ ℝ`.
* `MeasureTheory.ae_mvPolynomial_eval_finTwo_mul_sub_one_ne_zero_volume`,
  `ProbabilityTheory.exists_iIndepFun_ae_mvPolynomial_eval_ne_zero_witness`, and
  `MeasureTheory.ae_mvPolynomial_eval_eq_zero_pi_dirac`: non-vacuity and sharpness witnesses for
  Lebesgue volume, uniform product variables, and Dirac measures.

## References

* Lyudmila Grigoryeva, Allen Hart, Juan-Pablo Ortega, *Learning strange attractors with
  reservoir systems*, arXiv:2108.05024 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set

namespace MvPolynomial

section MeasurableComp

variable {R K ι : Type*} [MeasurableSpace R]
  [CommSemiring K] [MeasurableSpace K] [MeasurableAdd₂ K] [MeasurableMul₂ K]

/-- Composing coordinatewise with a measurable map `φ : R → K` preserves measurability of
multivariate polynomial evaluation. -/
theorem measurable_eval_comp {φ : R → K} (hφ : Measurable φ) (P : MvPolynomial ι K) :
    Measurable fun x : ι → R ↦ eval (fun i ↦ φ (x i)) P :=
  (measurable_eval P).comp (measurable_pi_iff.mpr fun i ↦ hφ.comp (measurable_pi_apply i))

/-- The pulled-back zero locus `{x : ι → R | P.eval (fun i ↦ φ (x i)) = 0}` is measurable
whenever `φ : R → K` is measurable and singletons in `K` are measurable. -/
theorem measurableSet_setOfPred_eval_comp_eq_zero [MeasurableSingletonClass K]
    {φ : R → K} (hφ : Measurable φ) (P : MvPolynomial ι K) :
    MeasurableSet {x : ι → R | eval (fun i ↦ φ (x i)) P = 0} :=
  measurable_eval_comp hφ P (measurableSet_singleton 0)

end MeasurableComp

section NullComp

variable {R K ι : Type*} [MeasurableSpace R] [CommRing K] [IsDomain K]
  [MeasurableSpace K] [MeasurableSingletonClass K] [MeasurableAdd₂ K] [MeasurableMul₂ K]

/-- Inductive core on `Fin n`: the pulled-back zero locus of a nonzero `MvPolynomial (Fin n) K`
along an injective measurable map `φ : R → K` has product measure zero. -/
private theorem measure_pi_setOfPred_eval_comp_eq_zero_fin
    {φ : R → K} (hφ_meas : Measurable φ) (hφ_inj : Function.Injective φ) :
    ∀ (n : ℕ) (μ : Fin n → Measure R) [∀ i, SigmaFinite (μ i)]
      [∀ i, NullSingletonClass (μ i)] (P : MvPolynomial (Fin n) K),
      P ≠ 0 → Measure.pi μ {x : Fin n → R | eval (fun i ↦ φ (x i)) P = 0} = 0 := by
  intro n
  induction n with
  | zero =>
    intro μ _ _ P hP
    obtain ⟨a, rfl⟩ := C_surjective (Fin 0) P
    have ha : a ≠ 0 := by
      intro h0
      apply hP
      simp [h0]
    have hempty : {x : Fin 0 → R | eval (fun i ↦ φ (x i)) (C a) = 0} = ∅ := by
      ext x
      simp [ha]
    rw [hempty, measure_empty]
  | succ n ih =>
    intro μ _ _ P hP
    set Q := finSuccEquiv K n P with hQdef
    have hQ : Q ≠ 0 := by simpa [hQdef] using hP
    have he := (measurePreserving_piFinSuccAbove μ 0).symm
    rw [← he.measure_preimage_equiv {x : Fin (n + 1) → R | eval (fun i ↦ φ (x i)) P = 0}]
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ R) 0
    set T := e.symm ⁻¹' {x : Fin (n + 1) → R | eval (fun i ↦ φ (x i)) P = 0} with hTdef
    have hT : MeasurableSet T :=
      e.symm.measurable (measurableSet_setOfPred_eval_comp_eq_zero hφ_meas P)
    have hslice : ∀ s : Fin n → R, (fun y : R ↦ (y, s)) ⁻¹' T =
        {y : R | Polynomial.eval (φ y) (Polynomial.map (eval (fun j ↦ φ (s j))) Q) = 0} := by
      intro s
      ext y
      have he_symm : e.symm (y, s) = Fin.cons y s := by
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]
      have hcomp : (fun i : Fin (n + 1) ↦ φ ((Fin.cons y s : Fin (n + 1) → R) i)) =
          Fin.cons (φ y) (fun j ↦ φ (s j)) := by
        ext i
        refine Fin.cases rfl (fun _ ↦ rfl) i
      simp [hTdef, he_symm, hcomp, ← eval_eq_eval_mv_eval', hQdef]
    have hae : (fun s ↦ μ 0 ((fun y : R ↦ (y, s)) ⁻¹' T))
        =ᵐ[Measure.pi fun j ↦ μ (Fin.succAbove 0 j)] 0 := by
      filter_upwards
        [compl_mem_ae_iff.2 (ih (fun j ↦ μ (Fin.succAbove 0 j))
          Q.leadingCoeff (Polynomial.leadingCoeff_ne_zero.2 hQ))]
        with s hs
      have hne : Polynomial.map (eval (fun j ↦ φ (s j))) Q ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.1 <| by
          rwa [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hs]
      rw [hslice s]
      have hsub :
          {y : R | Polynomial.eval (φ y) (Polynomial.map (eval (fun j ↦ φ (s j))) Q) = 0} =
            φ ⁻¹' {z : K | Polynomial.IsRoot (Polynomial.map (eval (fun j ↦ φ (s j))) Q) z} := by
        ext y
        simp [Polynomial.IsRoot]
      rw [hsub]
      exact ((Polynomial.finite_setOfPred_isRoot hne).preimage hφ_inj.injOn).measure_zero (μ 0)
    rw [Measure.prod_apply_symm hT, lintegral_congr_ae hae]
    simp

/-- For any finite product of `σ`-finite measures with `NullSingletonClass`, the preimage under
an injective measurable map `φ : R → K` of the zero locus of a nonzero `P : MvPolynomial ι K`
has product measure zero. -/
theorem measure_pi_setOfPred_eval_comp_eq_zero [Fintype ι] (μ : ι → Measure R)
    [∀ i, SigmaFinite (μ i)] [∀ i, NullSingletonClass (μ i)]
    {φ : R → K} (hφ_meas : Measurable φ) (hφ_inj : Function.Injective φ)
    (P : MvPolynomial ι K) (hP : P ≠ 0) :
    Measure.pi μ {x : ι → R | eval (fun i ↦ φ (x i)) P = 0} = 0 := by
  have hφ := measurePreserving_piCongrLeft (α := fun _ : ι ↦ R) μ (Fintype.equivFin ι).symm
  rw [← hφ.measure_preimage_equiv {x : ι → R | eval (fun i ↦ φ (x i)) P = 0}]
  have hpre : (⇑(MeasurableEquiv.piCongrLeft (fun _ : ι ↦ R) (Fintype.equivFin ι).symm) ⁻¹'
      {x : ι → R | eval (fun i ↦ φ (x i)) P = 0}) =
      {z : Fin (Fintype.card ι) → R |
        eval (fun j ↦ φ (z j)) (rename (Fintype.equivFin ι) P) = 0} := by
    ext z
    have happ : (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ R) (Fintype.equivFin ι).symm) z
        = fun i ↦ z (Fintype.equivFin ι i) := by
      funext i
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    simp [happ, eval_rename, Function.comp_def]
  rw [hpre]
  exact measure_pi_setOfPred_eval_comp_eq_zero_fin hφ_meas hφ_inj _ _ _
    ((map_ne_zero_iff _ (rename_injective _ (Fintype.equivFin ι).injective)).2 hP)

end NullComp

end MvPolynomial

namespace MeasureTheory

/-- Under a finite product of `σ`-finite atomless measures, a nonzero multivariate polynomial
evaluated coordinatewise along an injective measurable map `φ : R → K` is almost surely
nonzero. -/
theorem ae_mvPolynomial_eval_comp_ne_zero_of_pi {σ R K : Type*}
    [MeasurableSpace R] [CommRing K] [IsDomain K]
    [MeasurableSpace K] [MeasurableSingletonClass K] [MeasurableAdd₂ K] [MeasurableMul₂ K]
    [Fintype σ] (μ : σ → Measure R) [∀ i, SigmaFinite (μ i)] [∀ i, NullSingletonClass (μ i)]
    {φ : R → K} (hφ_meas : Measurable φ) (hφ_inj : Function.Injective φ)
    (P : MvPolynomial σ K) (hP : P ≠ 0) :
    ∀ᵐ x ∂(Measure.pi μ), P.eval (fun i ↦ φ (x i)) ≠ 0 :=
  compl_mem_ae_iff.mpr
    (MvPolynomial.measure_pi_setOfPred_eval_comp_eq_zero μ hφ_meas hφ_inj P hP)

/-- Under a finite product of `σ`-finite real measures with null singletons, any nonzero real
multivariate polynomial is almost surely nonzero. -/
theorem ae_mvPolynomial_eval_ne_zero_of_pi {σ : Type*} [Fintype σ]
    (μ : σ → Measure ℝ) [∀ i, SigmaFinite (μ i)] [∀ i, NullSingletonClass (μ i)]
    (P : MvPolynomial σ ℝ) (hP : P ≠ 0) :
    ∀ᵐ x ∂(Measure.pi μ), P.eval x ≠ 0 :=
  compl_mem_ae_iff.mpr (MvPolynomial.measure_pi_setOfPred_eval_eq_zero μ P hP)

/-- Under a finite product of `σ`-finite real measures with null singletons, any nonzero complex
multivariate polynomial evaluated at real coordinates is almost surely nonzero. -/
theorem ae_mvPolynomial_eval_complex_ne_zero_of_pi {σ : Type*} [Fintype σ]
    (μ : σ → Measure ℝ) [∀ i, SigmaFinite (μ i)] [∀ i, NullSingletonClass (μ i)]
    (P : MvPolynomial σ ℂ) (hP : P ≠ 0) :
    ∀ᵐ x ∂(Measure.pi μ), P.eval (fun i ↦ (x i : ℂ)) ≠ 0 :=
  ae_mvPolynomial_eval_comp_ne_zero_of_pi μ Complex.continuous_ofReal.measurable
    Complex.ofReal_injective P hP

end MeasureTheory

namespace ProbabilityTheory

/-- A nonzero multivariate polynomial evaluated along an injective measurable map `φ : R → K` at
mutually independent a.e.-measurable random variables with atomless laws is almost surely
nonzero. -/
theorem iIndepFun.ae_mvPolynomial_eval_comp_ne_zero
    {Ω σ R K : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [MeasurableSpace R] [CommRing K] [IsDomain K]
    [MeasurableSpace K] [MeasurableSingletonClass K] [MeasurableAdd₂ K] [MeasurableMul₂ K]
    [Finite σ] {X : σ → Ω → R} (hX_indep : iIndepFun X μ)
    (hX_meas : ∀ i, AEMeasurable (X i) μ)
    (hX_atom : ∀ i, NullSingletonClass (μ.map (X i)))
    {φ : R → K} (hφ_meas : Measurable φ) (hφ_inj : Function.Injective φ)
    (P : MvPolynomial σ K) (hP : P ≠ 0) :
    ∀ᵐ ω ∂μ, P.eval (fun i ↦ φ (X i ω)) ≠ 0 := by
  let _ : Fintype σ := Fintype.ofFinite σ
  have := hX_indep.isProbabilityMeasure
  have hpi : ∀ᵐ x ∂(Measure.pi fun i ↦ μ.map (X i)), P.eval (fun i ↦ φ (x i)) ≠ 0 :=
    MeasureTheory.ae_mvPolynomial_eval_comp_ne_zero_of_pi
      (fun i ↦ μ.map (X i)) hφ_meas hφ_inj P hP
  rw [← hX_indep.map_fun_eq_pi_map hX_meas] at hpi
  exact (ae_map_iff (AEMeasurable.of_eval fun i ↦ hX_meas i)
    (MvPolynomial.measurableSet_setOfPred_eval_comp_eq_zero hφ_meas P).compl).mp hpi

/-- A nonzero complex multivariate polynomial evaluated at mutually independent real random
variables with atomless laws is almost surely nonzero. -/
theorem iIndepFun.ae_mvPolynomial_eval_ne_zero
    {Ω σ : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [Finite σ] {X : σ → Ω → ℝ} (hX_indep : iIndepFun X μ)
    (hX_meas : ∀ i, Measurable (X i))
    (hX_atom : ∀ i, NullSingletonClass (μ.map (X i)))
    (P : MvPolynomial σ ℂ) (hP : P ≠ 0) :
    ∀ᵐ ω ∂μ, P.eval (fun i ↦ (X i ω : ℂ)) ≠ 0 :=
  hX_indep.ae_mvPolynomial_eval_comp_ne_zero (fun i ↦ (hX_meas i).aemeasurable) hX_atom
    Complex.continuous_ofReal.measurable Complex.ofReal_injective P hP

/-- A nonzero real multivariate polynomial evaluated at mutually independent real random variables
with atomless laws is almost surely nonzero. -/
theorem iIndepFun.ae_mvPolynomial_eval_real_ne_zero
    {Ω σ : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [Finite σ] {X : σ → Ω → ℝ} (hX_indep : iIndepFun X μ)
    (hX_meas : ∀ i, Measurable (X i))
    (hX_atom : ∀ i, NullSingletonClass (μ.map (X i)))
    (P : MvPolynomial σ ℝ) (hP : P ≠ 0) :
    ∀ᵐ ω ∂μ, P.eval (fun i ↦ X i ω) ≠ 0 :=
  hX_indep.ae_mvPolynomial_eval_comp_ne_zero (fun i ↦ (hX_meas i).aemeasurable) hX_atom
    measurable_id Function.injective_id P hP

end ProbabilityTheory

section Witnesses

namespace MeasureTheory

/-- Non-vacuity witness on Lebesgue product measure: `X 0 * X 1 - 1` is nonzero almost
everywhere under `volume` on `Fin 2 → ℝ`. -/
theorem ae_mvPolynomial_eval_finTwo_mul_sub_one_ne_zero_volume :
    ∀ᵐ x ∂(volume : Measure (Fin 2 → ℝ)),
      (MvPolynomial.X 0 * MvPolynomial.X 1 - 1 : MvPolynomial (Fin 2) ℝ).eval x ≠ 0 := by
  have hP : (MvPolynomial.X 0 * MvPolynomial.X 1 - 1 : MvPolynomial (Fin 2) ℝ) ≠ 0 := by
    intro h
    have heval := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (0 : ℝ))) h
    simp at heval
  rw [MeasureTheory.volume_pi]
  exact ae_mvPolynomial_eval_ne_zero_of_pi (fun _ : Fin 2 ↦ (volume : Measure ℝ)) _ hP

/-- Sharpness counterexample: dropping `NullSingletonClass` invalidates almost-sure
nonvanishing, as `Measure.dirac (0 : ℝ)` violates `NullSingletonClass` and `X 0` is nonzero in
`MvPolynomial (Fin 1) ℝ` yet vanishes almost everywhere under the product of Dirac measures at
`0`. -/
theorem ae_mvPolynomial_eval_eq_zero_pi_dirac :
    ¬ NullSingletonClass (Measure.dirac (0 : ℝ)) ∧
      (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ≠ 0 ∧
      ∀ᵐ x ∂(Measure.pi fun _ : Fin 1 ↦ Measure.dirac (0 : ℝ)),
        (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ).eval x = 0 := by
  refine ⟨?_, MvPolynomial.X_ne_zero 0, ?_⟩
  · intro h
    have h0 : Measure.dirac (0 : ℝ) {0} = 0 := h.measure_singleton 0
    rw [Measure.dirac_apply_of_mem (Set.mem_singleton (0 : ℝ))] at h0
    exact one_ne_zero h0
  · rw [ae_iff]
    have hsub : {x : Fin 1 → ℝ | ¬ (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ).eval x = 0} =
        Set.univ.pi (fun _ : Fin 1 ↦ ({0} : Set ℝ)ᶜ) := by
      ext x
      simp [Fin.forall_fin_one]
    rw [hsub, Measure.pi_pi]
    simp

end MeasureTheory

namespace ProbabilityTheory

/-- Active non-vacuity witness for `iIndepFun.ae_mvPolynomial_eval_ne_zero`: independent
coordinates uniformly distributed on `[0, 1]` almost surely avoid the zero locus of the nonzero
complex polynomial `X 0 + i * X 1`. -/
theorem exists_iIndepFun_ae_mvPolynomial_eval_ne_zero_witness :
    ∃ (μ : Measure (Fin 2 → ℝ)) (X : Fin 2 → (Fin 2 → ℝ) → ℝ)
      (P : MvPolynomial (Fin 2) ℂ),
      IsProbabilityMeasure μ ∧ iIndepFun X μ ∧ (∀ i, Measurable (X i)) ∧
        (∀ i, NullSingletonClass (μ.map (X i))) ∧ P ≠ 0 ∧
        ∀ᵐ ω ∂μ, P.eval (fun i ↦ (X i ω : ℂ)) ≠ 0 := by
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hν_prob : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  let μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ ν
  let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i x ↦ x i
  let P : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have hX_indep : iIndepFun X μ := iIndepFun_pi fun i ↦ (measurable_id (α := ℝ)).aemeasurable
  have hX_atom : ∀ i, NullSingletonClass (μ.map (X i)) := by
    intro i
    have hmap : μ.map (X i) = ν := (measurePreserving_eval (fun _ : Fin 2 ↦ ν) i).map_eq
    rw [hmap]
    infer_instance
  have hP : P ≠ 0 := by
    intro h
    have heval := congrArg (MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else 0)) h
    simp [P] at heval
  refine ⟨μ, X, P, inferInstance, hX_indep, hX_meas, hX_atom, hP, ?_⟩
  exact hX_indep.ae_mvPolynomial_eval_ne_zero hX_meas hX_atom P hP

end ProbabilityTheory

end Witnesses

end
