module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import PaperLib.Analysis.Real.CauchyFunctional
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Almost-Additive and Almost-Pexider Functional Equations

Theory of almost-everywhere additive (Cauchy) and almost-everywhere Pexider functional equations
on `ℝ` with respect to Lebesgue measure `volume` and the product measure `volume.prod volume`,
together with exponential and multiplicative corollaries on `ℝ` and `(0, ∞)`.

## Main declarations

* `Real.eq_of_add_mul_ae_eq_add_mul`, `Real.eq_of_mul_ae_eq_mul`,
  `Real.addMonoidHom_eq_of_ae_eq`: uniqueness of slope and intercept for affine functions and
  uniqueness of additive homomorphisms coinciding Lebesgue almost everywhere on `ℝ`.
* `Real.exists_addMonoidHom_ae_eq_of_ae_add`: Erdős–de Bruijn representation showing that any
  function satisfying `φ (x + y) = φ x + φ y` almost everywhere on `ℝ × ℝ` agrees almost
  everywhere with a unique additive homomorphism `ℝ →+ ℝ` (without measurability assumptions).
* `Real.exists_eq_mul_ae_of_ae_add`, `Real.existsUnique_eq_mul_ae_of_ae_add`,
  `Real.ae_add_aemeasurable_iff`: complete classification of Lebesgue almost-everywhere measurable
  almost-additive functions `ℝ → ℝ` as `φ =ᵐ[volume] fun x ↦ c * x`.
* `Real.exists_eq_add_mul_ae_of_ae_pexider`,
  `Real.exists_eq_add_mul_ae_of_ae_pexider_of_aemeasurable_right`,
  `Real.existsUnique_eq_add_mul_ae_of_ae_pexider`,
  `Real.ae_pexider_aemeasurable_iff`, `Real.exists_eq_add_mul_of_aemeasurable_pexider`,
  `Real.exists_eq_add_mul_of_continuous_pexider`: classification of almost-everywhere and globally
  Pexider-additive triples `A x + B y = C (x + y)`.
* `Real.exists_eq_exp_mul_ae_of_ae_mul_eq`, `Real.ae_exp_cauchy_aemeasurable_iff`,
  `Real.exists_eq_exp_mul_of_continuous_mul_eq`, `Real.exists_eq_exp_mul_of_continuous_mul_eq_self`,
  `Real.exists_eq_exp_mul_of_continuousOn_Ioi_add_mul_eq`,
  `Real.exists_eq_exp_mul_of_continuousOn_Ioi_add_mul_eq_self`,
  `Real.exists_eq_mul_rpow_of_continuousOn_Ioi_mul_eq`,
  `Real.exists_eq_rpow_of_continuousOn_Ioi_mul_eq_self`: almost-everywhere and continuous
  exponential and power Cauchy/Pexider classifications on `ℝ` and `(0, ∞)`.
* `Real.ae_pexider_witness_null_perturbation`, `Real.exp_pexider_witness`,
  `Real.exists_addMonoidHom_ae_add_not_aemeasurable_and_not_ae_eq_mul`,
  `Real.exists_pos_mul_eq_not_aemeasurable_and_not_ae_eq_exp_mul`: positive witnesses and
  measurability-sharpness counterexamples via Hamel additive pathologies.

## Formalization notes

None.

## References

* Beso Chikvinidze, Michael Mania, Revaz Tevzadze, *Functional Equations for the Stochastic
  Exponential*, arXiv:2112.14189 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter MeasureTheory Set

namespace Real

section SlopeUniqueness

private lemma quasiMeasurePreserving_add_left_volume (a : ℝ) :
    QuasiMeasurePreserving (fun y : ℝ ↦ a + y) volume volume :=
  (measurePreserving_add_left (volume : Measure ℝ) a).quasiMeasurePreserving

private lemma quasiMeasurePreserving_sub_left_volume (z : ℝ) :
    QuasiMeasurePreserving (fun u : ℝ ↦ z - u) volume volume :=
  quasiMeasurePreserving_sub_left (volume : Measure ℝ) z

private lemma quasiMeasurePreserving_add_prod_volume :
    QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ p.1 + p.2) (volume.prod volume) volume :=
  quasiMeasurePreserving_add (volume : Measure ℝ) (volume : Measure ℝ)

/-- Uniqueness of slope and intercept for affine functions coinciding Lebesgue almost everywhere
on `ℝ`. -/
theorem eq_of_add_mul_ae_eq_add_mul {c₁ a₁ c₂ a₂ : ℝ}
    (h : (fun x : ℝ ↦ c₁ * x + a₁) =ᵐ[volume] fun x : ℝ ↦ c₂ * x + a₂) :
    c₁ = c₂ ∧ a₁ = a₂ := by
  have hshift : (fun x : ℝ ↦ c₁ * (1 + x) + a₁) =ᵐ[volume]
      fun x : ℝ ↦ c₂ * (1 + x) + a₂ :=
    (quasiMeasurePreserving_add_left_volume 1).ae_eq_comp h
  have hc : c₁ = c₂ := by
    have hae : ∀ᵐ x : ℝ ∂volume, c₁ = c₂ := by
      filter_upwards [h, hshift] with x hx hx1
      change c₁ * x + a₁ = c₂ * x + a₂ at hx
      change c₁ * (1 + x) + a₁ = c₂ * (1 + x) + a₂ at hx1
      linarith
    obtain ⟨_, hconst⟩ := hae.exists
    exact hconst
  have ha : a₁ = a₂ := by
    have hae : ∀ᵐ x : ℝ ∂volume, a₁ = a₂ := by
      filter_upwards [h] with x hx
      change c₁ * x + a₁ = c₂ * x + a₂ at hx
      rw [hc] at hx
      linarith
    obtain ⟨_, hconst⟩ := hae.exists
    exact hconst
  exact ⟨hc, ha⟩

/-- Uniqueness of slope for linear functions coinciding Lebesgue almost everywhere on `ℝ`. -/
theorem eq_of_mul_ae_eq_mul {c₁ c₂ : ℝ}
    (h : (fun x : ℝ ↦ c₁ * x) =ᵐ[volume] fun x : ℝ ↦ c₂ * x) : c₁ = c₂ := by
  have h' : (fun x : ℝ ↦ c₁ * x + 0) =ᵐ[volume] fun x : ℝ ↦ c₂ * x + 0 := by
    simpa only [add_zero] using h
  exact (eq_of_add_mul_ae_eq_add_mul h').1

/-- Two additive homomorphisms `ℝ →+ ℝ` that agree Lebesgue almost everywhere are equal
everywhere. -/
theorem addMonoidHom_eq_of_ae_eq {φ₁ φ₂ : ℝ →+ ℝ} (h : (⇑φ₁ : ℝ → ℝ) =ᵐ[volume] ⇑φ₂) :
    φ₁ = φ₂ := by
  ext z
  have hsub : (fun x : ℝ ↦ φ₁ (z - x)) =ᵐ[volume] fun x : ℝ ↦ φ₂ (z - x) :=
    (quasiMeasurePreserving_sub_left_volume z).ae_eq_comp h
  obtain ⟨x, hx1, hx2⟩ := (h.and hsub).exists
  dsimp only at hx2
  calc φ₁ z = φ₁ (x + (z - x)) := by rw [add_sub_cancel]
    _ = φ₁ x + φ₁ (z - x) := φ₁.map_add x (z - x)
    _ = φ₂ x + φ₂ (z - x) := by rw [hx1, hx2]
    _ = φ₂ (x + (z - x)) := (φ₂.map_add x (z - x)).symm
    _ = φ₂ z := by rw [add_sub_cancel]

end SlopeUniqueness

section AlmostAdditive

/-- **Erdős–de Bruijn Representation for Almost-Additive Functions.** Any function `φ : ℝ → ℝ`
satisfying `φ (p.1 + p.2) = φ p.1 + φ p.2` for `(volume.prod volume)`-almost every `p : ℝ × ℝ`
agrees Lebesgue almost everywhere with a genuine additive homomorphism `φHom : ℝ →+ ℝ`. -/
theorem exists_addMonoidHom_ae_eq_of_ae_add {φ : ℝ → ℝ}
    (hadd : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), φ (p.1 + p.2) = φ p.1 + φ p.2) :
    ∃ φHom : ℝ →+ ℝ, φ =ᵐ[volume] ⇑φHom := by
  classical
  let S : Set ℝ := {x : ℝ | ∀ᵐ y : ℝ ∂volume, φ (x + y) = φ x + φ y}
  have hS : ∀ᵐ x : ℝ ∂volume, x ∈ S := Measure.ae_ae_of_ae_prod hadd
  have hex_split : ∀ z : ℝ, ∃ u : ℝ, u ∈ S ∧ z - u ∈ S := by
    intro z
    have hSsub : ∀ᵐ u : ℝ ∂volume, z - u ∈ S :=
      (quasiMeasurePreserving_sub_left_volume z).ae hS
    exact (hS.and hSsub).exists
  have hshift_of_split : ∀ {z u : ℝ}, u ∈ S → z - u ∈ S →
      ∀ᵐ y : ℝ ∂volume, φ (z + y) = (φ u + φ (z - u)) + φ y := by
    intro z u hu hzu
    have h1 : ∀ᵐ y : ℝ ∂volume, φ (u + ((z - u) + y)) = φ u + φ ((z - u) + y) :=
      (quasiMeasurePreserving_add_left_volume (z - u)).ae hu
    filter_upwards [h1, hzu] with y hy1 hy2
    have hsum : u + ((z - u) + y) = z + y := by ring
    rw [hsum] at hy1
    linarith
  let φ_fun : ℝ → ℝ := fun z ↦
    let u := (hex_split z).choose
    φ u + φ (z - u)
  have hφ_shift : ∀ z : ℝ, ∀ᵐ y : ℝ ∂volume, φ (z + y) = φ_fun z + φ y := by
    intro z
    have hspec := (hex_split z).choose_spec
    filter_upwards [hshift_of_split hspec.1 hspec.2] with y hy
    simpa only [φ_fun] using hy
  have hφ_add : ∀ z₁ z₂ : ℝ, φ_fun (z₁ + z₂) = φ_fun z₁ + φ_fun z₂ := by
    intro z₁ z₂
    have h12 : ∀ᵐ y : ℝ ∂volume, φ ((z₁ + z₂) + y) = φ_fun (z₁ + z₂) + φ y :=
      hφ_shift (z₁ + z₂)
    have h1 : ∀ᵐ y : ℝ ∂volume, φ (z₁ + (z₂ + y)) = φ_fun z₁ + φ (z₂ + y) :=
      (quasiMeasurePreserving_add_left_volume z₂).ae (hφ_shift z₁)
    have h2 : ∀ᵐ y : ℝ ∂volume, φ (z₂ + y) = φ_fun z₂ + φ y :=
      hφ_shift z₂
    obtain ⟨y, hy12, hy1, hy2⟩ := (h12.and (h1.and h2)).exists
    rw [add_assoc z₁ z₂ y] at hy12
    linarith
  have hφ_zero : φ_fun 0 = 0 := by
    have h0 := hφ_add 0 0
    rw [add_zero] at h0
    linarith
  let φHom : ℝ →+ ℝ :=
    { toFun := φ_fun
      map_zero' := hφ_zero
      map_add' := hφ_add }
  refine ⟨φHom, ?_⟩
  filter_upwards [hS] with x hx
  have h1 : ∀ᵐ y : ℝ ∂volume, φ (x + y) = φ x + φ y := hx
  have h2 : ∀ᵐ y : ℝ ∂volume, φ (x + y) = φHom x + φ y := hφ_shift x
  obtain ⟨y, hy1, hy2⟩ := (h1.and h2).exists
  linarith

/-- **Almost-Everywhere Additive (Cauchy) Functional Equation Classification.** If `φ : ℝ → ℝ`
is Lebesgue almost-everywhere measurable and satisfies `φ (p.1 + p.2) = φ p.1 + φ p.2` for
`(volume.prod volume)`-almost every `p : ℝ × ℝ`, then there exists `c : ℝ` such that
`φ =ᵐ[volume] fun x ↦ c * x`. -/
theorem exists_eq_mul_ae_of_ae_add {φ : ℝ → ℝ} (hφ : AEMeasurable φ volume)
    (hadd : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), φ (p.1 + p.2) = φ p.1 + φ p.2) :
    ∃ c : ℝ, φ =ᵐ[volume] fun x ↦ c * x := by
  obtain ⟨φHom, hae⟩ := exists_addMonoidHom_ae_eq_of_ae_add hadd
  have hφ_meas : AEMeasurable (⇑φHom) volume := hφ.congr hae
  refine ⟨φHom 1, ?_⟩
  filter_upwards [hae] with x hx
  exact hx.trans (eq_mul_one_of_aemeasurable hφ_meas x)

/-- Unique-slope form of `Real.exists_eq_mul_ae_of_ae_add`. -/
theorem existsUnique_eq_mul_ae_of_ae_add {φ : ℝ → ℝ} (hφ : AEMeasurable φ volume)
    (hadd : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), φ (p.1 + p.2) = φ p.1 + φ p.2) :
    ∃! c : ℝ, φ =ᵐ[volume] fun x ↦ c * x := by
  obtain ⟨c, hc⟩ := exists_eq_mul_ae_of_ae_add hφ hadd
  exact ⟨c, hc, fun c' hc' ↦ eq_of_mul_ae_eq_mul (hc'.symm.trans hc)⟩

/-- Characterization of Lebesgue almost-everywhere measurable almost-additive functions on `ℝ`. -/
theorem ae_add_aemeasurable_iff {φ : ℝ → ℝ} :
    (AEMeasurable φ volume ∧
        ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), φ (p.1 + p.2) = φ p.1 + φ p.2) ↔
      ∃ c : ℝ, φ =ᵐ[volume] fun x ↦ c * x := by
  constructor
  · rintro ⟨hφ, hadd⟩
    exact exists_eq_mul_ae_of_ae_add hφ hadd
  · rintro ⟨c, hae⟩
    refine ⟨((measurable_const.mul measurable_id).aemeasurable).congr hae.symm, ?_⟩
    have h1 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), φ p.1 = c * p.1 :=
      Measure.quasiMeasurePreserving_fst.ae hae
    have h2 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), φ p.2 = c * p.2 :=
      Measure.quasiMeasurePreserving_snd.ae hae
    have h12 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), φ (p.1 + p.2) = c * (p.1 + p.2) :=
      quasiMeasurePreserving_add_prod_volume.ae hae
    filter_upwards [h1, h2, h12] with p hp1 hp2 hp12
    rw [hp12, hp1, hp2]
    ring

end AlmostAdditive

section AlmostPexider

/-- **Almost-Everywhere Pexider Functional Equation Classification.** If `A, B, C : ℝ → ℝ` are
Lebesgue almost-everywhere measurable and satisfy `A p.1 + B p.2 = C (p.1 + p.2)` for
`(volume.prod volume)`-almost every `p : ℝ × ℝ`, then there exist `c, a, b : ℝ` such that
`A =ᵐ[volume] fun x ↦ c * x + a`, `B =ᵐ[volume] fun y ↦ c * y + b`, and
`C =ᵐ[volume] fun z ↦ c * z + (a + b)`. -/
theorem exists_eq_add_mul_ae_of_ae_pexider {A B C : ℝ → ℝ}
    (hA : AEMeasurable A volume) (hB : AEMeasurable B volume) (hC : AEMeasurable C volume)
    (hpex : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), A p.1 + B p.2 = C (p.1 + p.2)) :
    ∃ c a b : ℝ,
      (A =ᵐ[volume] fun x ↦ c * x + a) ∧
      (B =ᵐ[volume] fun y ↦ c * y + b) ∧
      (C =ᵐ[volume] fun z ↦ c * z + (a + b)) := by
  have hleft : ∀ᵐ x : ℝ ∂volume, ∀ᵐ y : ℝ ∂volume, A x + B y = C (x + y) :=
    Measure.ae_ae_of_ae_prod hpex
  obtain ⟨x₀, hx₀⟩ := hleft.exists
  have hpex_swap : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), A p.2 + B p.1 = C (p.2 + p.1) :=
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae hpex
  have hright : ∀ᵐ y : ℝ ∂volume, ∀ᵐ x : ℝ ∂volume, A x + B y = C (x + y) :=
    Measure.ae_ae_of_ae_prod hpex_swap
  obtain ⟨y₀, hy₀⟩ := hright.exists
  let φC : ℝ → ℝ := fun z ↦ C (x₀ + y₀ + z) - A x₀ - B y₀
  have hφC_meas : AEMeasurable φC volume :=
    ((hC.comp_quasiMeasurePreserving (quasiMeasurePreserving_add_left_volume (x₀ + y₀))).sub_const
      (A x₀)).sub_const (B y₀)
  have hmp_prod : QuasiMeasurePreserving (Prod.map (fun u : ℝ ↦ x₀ + u) (fun v : ℝ ↦ y₀ + v))
      (volume.prod volume) (volume.prod volume) :=
    (quasiMeasurePreserving_add_left_volume x₀).prodMap (quasiMeasurePreserving_add_left_volume y₀)
  have hpex_shift : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      A (x₀ + p.1) + B (y₀ + p.2) = C ((x₀ + p.1) + (y₀ + p.2)) :=
    hmp_prod.ae hpex
  have hA_shift : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      A (x₀ + p.1) + B y₀ = C ((x₀ + p.1) + y₀) :=
    ((quasiMeasurePreserving_add_left_volume x₀).comp Measure.quasiMeasurePreserving_fst).ae hy₀
  have hB_shift : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      A x₀ + B (y₀ + p.2) = C (x₀ + (y₀ + p.2)) :=
    ((quasiMeasurePreserving_add_left_volume y₀).comp Measure.quasiMeasurePreserving_snd).ae hx₀
  have hφC_add : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), φC (p.1 + p.2) = φC p.1 + φC p.2 := by
    filter_upwards [hpex_shift, hA_shift, hB_shift] with p hp hAp hBp
    dsimp only [φC]
    have h1 : x₀ + y₀ + (p.1 + p.2) = (x₀ + p.1) + (y₀ + p.2) := by ring
    have h2 : x₀ + y₀ + p.1 = (x₀ + p.1) + y₀ := by ring
    have h3 : x₀ + y₀ + p.2 = x₀ + (y₀ + p.2) := by ring
    rw [h1, h2, h3]
    linarith
  obtain ⟨c₃, hφC_lin⟩ := exists_eq_mul_ae_of_ae_add hφC_meas hφC_add
  let d : ℝ := A x₀ + B y₀ - c₃ * (x₀ + y₀)
  have hC_ae : C =ᵐ[volume] fun z ↦ c₃ * z + d := by
    have hsub : ∀ᵐ z : ℝ ∂volume, φC (-(x₀ + y₀) + z) = c₃ * (-(x₀ + y₀) + z) :=
      (quasiMeasurePreserving_add_left_volume (-(x₀ + y₀))).ae hφC_lin
    filter_upwards [hsub] with z hz
    dsimp only [φC] at hz
    have hsum : x₀ + y₀ + (-(x₀ + y₀) + z) = z := by ring
    rw [hsum] at hz
    dsimp only [d]
    linarith
  let φA : ℝ → ℝ := fun u ↦ A (x₀ + u) - A x₀
  have hφA_meas : AEMeasurable φA volume :=
    (hA.comp_quasiMeasurePreserving (quasiMeasurePreserving_add_left_volume x₀)).sub_const (A x₀)
  have hA_add_shift : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      A (x₀ + (p.1 + p.2)) + B y₀ = C ((x₀ + (p.1 + p.2)) + y₀) :=
    ((quasiMeasurePreserving_add_left_volume x₀).comp quasiMeasurePreserving_add_prod_volume).ae
      hy₀
  have hA_snd : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      A (x₀ + p.2) + B y₀ = C ((x₀ + p.2) + y₀) :=
    ((quasiMeasurePreserving_add_left_volume x₀).comp Measure.quasiMeasurePreserving_snd).ae hy₀
  have hφA_add : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), φA (p.1 + p.2) = φA p.1 + φA p.2 := by
    filter_upwards [hpex_shift, hA_add_shift, hB_shift, hA_snd] with p hp h12 hB2 hA2
    dsimp only [φA]
    have hsum1 : (x₀ + p.1) + (y₀ + p.2) = (x₀ + (p.1 + p.2)) + y₀ := by ring
    have hsum2 : x₀ + (y₀ + p.2) = (x₀ + p.2) + y₀ := by ring
    rw [hsum1] at hp
    rw [hsum2] at hB2
    linarith
  obtain ⟨c₁, hφA_lin⟩ := exists_eq_mul_ae_of_ae_add hφA_meas hφA_add
  let a : ℝ := A x₀ - c₁ * x₀
  have hA_ae : A =ᵐ[volume] fun x ↦ c₁ * x + a := by
    have hsub : ∀ᵐ x : ℝ ∂volume, φA (-x₀ + x) = c₁ * (-x₀ + x) :=
      (quasiMeasurePreserving_add_left_volume (-x₀)).ae hφA_lin
    filter_upwards [hsub] with x hx
    dsimp only [φA] at hx
    have hsum : x₀ + (-x₀ + x) = x := by ring
    rw [hsum] at hx
    dsimp only [a]
    linarith
  let φB : ℝ → ℝ := fun v ↦ B (y₀ + v) - B y₀
  have hφB_meas : AEMeasurable φB volume :=
    (hB.comp_quasiMeasurePreserving (quasiMeasurePreserving_add_left_volume y₀)).sub_const (B y₀)
  have hB_add_shift : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      A x₀ + B (y₀ + (p.1 + p.2)) = C (x₀ + (y₀ + (p.1 + p.2))) :=
    ((quasiMeasurePreserving_add_left_volume y₀).comp quasiMeasurePreserving_add_prod_volume).ae
      hx₀
  have hB_fst : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      A x₀ + B (y₀ + p.1) = C (x₀ + (y₀ + p.1)) :=
    ((quasiMeasurePreserving_add_left_volume y₀).comp Measure.quasiMeasurePreserving_fst).ae hx₀
  have hφB_add : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), φB (p.1 + p.2) = φB p.1 + φB p.2 := by
    filter_upwards [hpex_shift, hB_add_shift, hA_shift, hB_fst] with p hp h12 hA1 hB1
    dsimp only [φB]
    have hsum1 : (x₀ + p.1) + (y₀ + p.2) = x₀ + (y₀ + (p.1 + p.2)) := by ring
    have hsum2 : (x₀ + p.1) + y₀ = x₀ + (y₀ + p.1) := by ring
    rw [hsum1] at hp
    rw [hsum2] at hA1
    linarith
  obtain ⟨c₂, hφB_lin⟩ := exists_eq_mul_ae_of_ae_add hφB_meas hφB_add
  let b : ℝ := B y₀ - c₂ * y₀
  have hB_ae : B =ᵐ[volume] fun y ↦ c₂ * y + b := by
    have hsub : ∀ᵐ y : ℝ ∂volume, φB (-y₀ + y) = c₂ * (-y₀ + y) :=
      (quasiMeasurePreserving_add_left_volume (-y₀)).ae hφB_lin
    filter_upwards [hsub] with y hy
    dsimp only [φB] at hy
    have hsum : y₀ + (-y₀ + y) = y := by ring
    rw [hsum] at hy
    dsimp only [b]
    linarith
  have hlin_prod : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      (c₁ * p.1 + a) + (c₂ * p.2 + b) = c₃ * (p.1 + p.2) + d := by
    have h1 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), A p.1 = c₁ * p.1 + a :=
      Measure.quasiMeasurePreserving_fst.ae hA_ae
    have h2 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), B p.2 = c₂ * p.2 + b :=
      Measure.quasiMeasurePreserving_snd.ae hB_ae
    have h12 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), C (p.1 + p.2) = c₃ * (p.1 + p.2) + d :=
      quasiMeasurePreserving_add_prod_volume.ae hC_ae
    filter_upwards [hpex, h1, h2, h12] with p hp h1' h2' h12'
    linarith
  have hlin_swap : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      (c₁ * p.2 + a) + (c₂ * p.1 + b) = c₃ * (p.2 + p.1) + d :=
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae hlin_prod
  obtain ⟨x₁, hx₁⟩ := (Measure.ae_ae_of_ae_prod hlin_prod).exists
  obtain ⟨y₁, hy₁⟩ := (Measure.ae_ae_of_ae_prod hlin_swap).exists
  have hEqB : (fun y : ℝ ↦ c₂ * y + (c₁ * x₁ + a + b)) =ᵐ[volume]
      fun y : ℝ ↦ c₃ * y + (c₃ * x₁ + d) := by
    filter_upwards [hx₁] with y hy
    linarith
  have hEqA : (fun x : ℝ ↦ c₁ * x + (a + c₂ * y₁ + b)) =ᵐ[volume]
      fun x : ℝ ↦ c₃ * x + (c₃ * y₁ + d) := by
    filter_upwards [hy₁] with x hx
    linarith
  obtain ⟨hc₁, _⟩ := eq_of_add_mul_ae_eq_add_mul hEqA
  obtain ⟨hc₂, hd'⟩ := eq_of_add_mul_ae_eq_add_mul hEqB
  have hd : d = a + b := by
    rw [hc₁] at hd'
    linarith
  refine ⟨c₃, a, b, ?_, ?_, ?_⟩
  · filter_upwards [hA_ae] with x hx
    rwa [← hc₁]
  · filter_upwards [hB_ae] with y hy
    rwa [← hc₂]
  · filter_upwards [hC_ae] with z hz
    rwa [← hd]

/-- **Almost-Everywhere Pexider Classification (Single Measurability Hypothesis).** If
`A, B, C : ℝ → ℝ` satisfy `A p.1 + B p.2 = C (p.1 + p.2)` for `(volume.prod volume)`-almost every
`p : ℝ × ℝ` and `C` alone is Lebesgue almost-everywhere measurable, then `A` and `B` are also
almost-everywhere measurable and `A, B, C` agree almost everywhere with affine maps of common
slope. -/
theorem exists_eq_add_mul_ae_of_ae_pexider_of_aemeasurable_right {A B C : ℝ → ℝ}
    (hC : AEMeasurable C volume)
    (hpex : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), A p.1 + B p.2 = C (p.1 + p.2)) :
    ∃ c a b : ℝ,
      (A =ᵐ[volume] fun x ↦ c * x + a) ∧
      (B =ᵐ[volume] fun y ↦ c * y + b) ∧
      (C =ᵐ[volume] fun z ↦ c * z + (a + b)) := by
  have hleft : ∀ᵐ x : ℝ ∂volume, ∀ᵐ y : ℝ ∂volume, A x + B y = C (x + y) :=
    Measure.ae_ae_of_ae_prod hpex
  obtain ⟨x₀, hx₀⟩ := hleft.exists
  have hpex_swap : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), A p.2 + B p.1 = C (p.2 + p.1) :=
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae hpex
  obtain ⟨y₀, hy₀⟩ := (Measure.ae_ae_of_ae_prod hpex_swap).exists
  have hAae : A =ᵐ[volume] fun x ↦ C (x + y₀) - B y₀ := by
    filter_upwards [hy₀] with x hx
    linarith
  have hBae : B =ᵐ[volume] fun y ↦ C (x₀ + y) - A x₀ := by
    filter_upwards [hx₀] with y hy
    linarith
  have hA : AEMeasurable A volume :=
    ((hC.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_add_right (volume : Measure ℝ) y₀)).sub_const (B y₀)).congr
      hAae.symm
  have hB : AEMeasurable B volume :=
    ((hC.comp_quasiMeasurePreserving (quasiMeasurePreserving_add_left_volume x₀)).sub_const
      (A x₀)).congr hBae.symm
  exact exists_eq_add_mul_ae_of_ae_pexider hA hB hC hpex

/-- Unique-parameter form of `Real.exists_eq_add_mul_ae_of_ae_pexider`. -/
theorem existsUnique_eq_add_mul_ae_of_ae_pexider {A B C : ℝ → ℝ}
    (hA : AEMeasurable A volume) (hB : AEMeasurable B volume) (hC : AEMeasurable C volume)
    (hpex : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), A p.1 + B p.2 = C (p.1 + p.2)) :
    ∃! t : ℝ × ℝ × ℝ,
      (A =ᵐ[volume] fun x ↦ t.1 * x + t.2.1) ∧
      (B =ᵐ[volume] fun y ↦ t.1 * y + t.2.2) ∧
      (C =ᵐ[volume] fun z ↦ t.1 * z + (t.2.1 + t.2.2)) := by
  obtain ⟨c, a, b, hA', hB', hC'⟩ := exists_eq_add_mul_ae_of_ae_pexider hA hB hC hpex
  refine ⟨(c, a, b), ⟨hA', hB', hC'⟩, ?_⟩
  rintro ⟨c', a', b'⟩ ⟨hA'', hB'', _⟩
  obtain ⟨hc, ha⟩ := eq_of_add_mul_ae_eq_add_mul (hA''.symm.trans hA')
  obtain ⟨_, hb⟩ := eq_of_add_mul_ae_eq_add_mul (hB''.symm.trans hB')
  exact Prod.ext hc (Prod.ext ha hb)

/-- Characterization of Lebesgue almost-everywhere measurable almost-Pexider triples on `ℝ`. -/
theorem ae_pexider_aemeasurable_iff {A B C : ℝ → ℝ} :
    (AEMeasurable A volume ∧ AEMeasurable B volume ∧ AEMeasurable C volume ∧
        ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), A p.1 + B p.2 = C (p.1 + p.2)) ↔
      ∃ c a b : ℝ,
        (A =ᵐ[volume] fun x ↦ c * x + a) ∧
        (B =ᵐ[volume] fun y ↦ c * y + b) ∧
        (C =ᵐ[volume] fun z ↦ c * z + (a + b)) := by
  constructor
  · rintro ⟨hA, hB, hC, hpex⟩
    exact exists_eq_add_mul_ae_of_ae_pexider hA hB hC hpex
  · rintro ⟨c, a, b, hA, hB, hC⟩
    have hAm : AEMeasurable A volume :=
      (((measurable_const.mul measurable_id).add measurable_const).aemeasurable).congr hA.symm
    have hBm : AEMeasurable B volume :=
      (((measurable_const.mul measurable_id).add measurable_const).aemeasurable).congr hB.symm
    have hCm : AEMeasurable C volume :=
      (((measurable_const.mul measurable_id).add measurable_const).aemeasurable).congr hC.symm
    refine ⟨hAm, hBm, hCm, ?_⟩
    have h1 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), A p.1 = c * p.1 + a :=
      Measure.quasiMeasurePreserving_fst.ae hA
    have h2 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), B p.2 = c * p.2 + b :=
      Measure.quasiMeasurePreserving_snd.ae hB
    have h12 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), C (p.1 + p.2) = c * (p.1 + p.2) + (a + b) :=
      quasiMeasurePreserving_add_prod_volume.ae hC
    filter_upwards [h1, h2, h12] with p hp1 hp2 hp12
    rw [hp1, hp2, hp12]
    ring

/-- **Everywhere Pexider Classification (Almost-Everywhere Measurable).** If `A, B, C : ℝ → ℝ`
satisfy `A x + B y = C (x + y)` for all `x, y : ℝ` and `C` is Lebesgue almost-everywhere
measurable, then `A`, `B`, and `C` are affine with common slope everywhere on `ℝ`. -/
theorem exists_eq_add_mul_of_aemeasurable_pexider {A B C : ℝ → ℝ}
    (hC : AEMeasurable C volume) (hpex : ∀ x y : ℝ, A x + B y = C (x + y)) :
    ∃ c a b : ℝ,
      (∀ x : ℝ, A x = c * x + a) ∧
      (∀ y : ℝ, B y = c * y + b) ∧
      (∀ z : ℝ, C z = c * z + (a + b)) := by
  let φ : ℝ →+ ℝ :=
    { toFun := fun z ↦ C z - A 0 - B 0
      map_zero' := by
        have h00 := hpex 0 0
        rw [add_zero] at h00
        linarith
      map_add' := fun x y ↦ by
        have hxy := hpex x y
        have hx0 := hpex x 0
        have h0y := hpex 0 y
        rw [add_zero] at hx0
        rw [zero_add] at h0y
        linarith }
  have hφ_meas : AEMeasurable (⇑φ) volume := (hC.sub_const (A 0)).sub_const (B 0)
  refine ⟨φ 1, A 0, B 0, fun x ↦ ?_, fun y ↦ ?_, fun z ↦ ?_⟩
  · have hx0 := hpex x 0
    rw [add_zero] at hx0
    have hlin := eq_mul_one_of_aemeasurable hφ_meas x
    change C x - A 0 - B 0 = φ 1 * x at hlin
    linarith
  · have h0y := hpex 0 y
    rw [zero_add] at h0y
    have hlin := eq_mul_one_of_aemeasurable hφ_meas y
    change C y - A 0 - B 0 = φ 1 * y at hlin
    linarith
  · have hlin := eq_mul_one_of_aemeasurable hφ_meas z
    change C z - A 0 - B 0 = φ 1 * z at hlin
    linarith

/-- **Continuous Pexider Functional Equation Classification.** If `A, B, C : ℝ → ℝ` satisfy
`A x + B y = C (x + y)` for all `x, y : ℝ` and `C` is continuous, then there exist `c, a, b : ℝ`
such that `A x = c * x + a`, `B y = c * y + b`, and `C z = c * z + (a + b)` for all
`x, y, z : ℝ`. -/
theorem exists_eq_add_mul_of_continuous_pexider {A B C : ℝ → ℝ}
    (hC : Continuous C) (hpex : ∀ x y : ℝ, A x + B y = C (x + y)) :
    ∃ c a b : ℝ,
      (∀ x : ℝ, A x = c * x + a) ∧
      (∀ y : ℝ, B y = c * y + b) ∧
      (∀ z : ℝ, C z = c * z + (a + b)) :=
  exists_eq_add_mul_of_aemeasurable_pexider hC.aemeasurable hpex

end AlmostPexider

section ExponentialAndPower

/-- **Almost-Everywhere Exponential Pexider Classification.** If `f, g, h : ℝ → ℝ` are Lebesgue
almost-everywhere measurable, strictly positive almost everywhere, and satisfy
`f p.1 * g p.2 = h (p.1 + p.2)` for `(volume.prod volume)`-almost every `p : ℝ × ℝ`, then there
exist `c, a, b : ℝ` such that `f =ᵐ[volume] fun x ↦ Real.exp (c * x + a)`,
`g =ᵐ[volume] fun y ↦ Real.exp (c * y + b)`, and `h =ᵐ[volume] fun z ↦ Real.exp (c * z + (a + b))`.
-/
theorem exists_eq_exp_mul_ae_of_ae_mul_eq {f g h : ℝ → ℝ}
    (hf : AEMeasurable f volume) (hg : AEMeasurable g volume) (hh : AEMeasurable h volume)
    (hfpos : ∀ᵐ x : ℝ ∂volume, 0 < f x) (hgpos : ∀ᵐ y : ℝ ∂volume, 0 < g y)
    (hhpos : ∀ᵐ z : ℝ ∂volume, 0 < h z)
    (hmul : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), f p.1 * g p.2 = h (p.1 + p.2)) :
    ∃ c a b : ℝ,
      (f =ᵐ[volume] fun x ↦ Real.exp (c * x + a)) ∧
      (g =ᵐ[volume] fun y ↦ Real.exp (c * y + b)) ∧
      (h =ᵐ[volume] fun z ↦ Real.exp (c * z + (a + b))) := by
  let A : ℝ → ℝ := fun x ↦ Real.log (f x)
  let B : ℝ → ℝ := fun y ↦ Real.log (g y)
  let C : ℝ → ℝ := fun z ↦ Real.log (h z)
  have hA : AEMeasurable A volume := Real.measurable_log.comp_aemeasurable hf
  have hB : AEMeasurable B volume := Real.measurable_log.comp_aemeasurable hg
  have hC : AEMeasurable C volume := Real.measurable_log.comp_aemeasurable hh
  have hpex : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), A p.1 + B p.2 = C (p.1 + p.2) := by
    have hp1 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), 0 < f p.1 :=
      Measure.quasiMeasurePreserving_fst.ae hfpos
    have hp2 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), 0 < g p.2 :=
      Measure.quasiMeasurePreserving_snd.ae hgpos
    filter_upwards [hp1, hp2, hmul] with p h1 h2 hprod
    dsimp only [A, B, C]
    rw [← Real.log_mul h1.ne' h2.ne', hprod]
  obtain ⟨c, a, b, hAae, hBae, hCae⟩ := exists_eq_add_mul_ae_of_ae_pexider hA hB hC hpex
  refine ⟨c, a, b, ?_, ?_, ?_⟩
  · filter_upwards [hfpos, hAae] with x hxpos hAx
    dsimp only [A] at hAx
    rw [← hAx, Real.exp_log hxpos]
  · filter_upwards [hgpos, hBae] with y hypos hBy
    dsimp only [B] at hBy
    rw [← hBy, Real.exp_log hypos]
  · filter_upwards [hhpos, hCae] with z hzpos hCz
    dsimp only [C] at hCz
    rw [← hCz, Real.exp_log hzpos]

/-- **Almost-Everywhere Exponential Cauchy Classification (Without Positivity Hypothesis).** A map
`f : ℝ → ℝ` is Lebesgue almost-everywhere measurable and satisfies `f (p.1 + p.2) = f p.1 * f p.2`
for `(volume.prod volume)`-almost every `p : ℝ × ℝ` if and only if either `f =ᵐ[volume] 0` or
`f =ᵐ[volume] fun x ↦ Real.exp (c * x)` for some `c : ℝ`. -/
theorem ae_exp_cauchy_aemeasurable_iff {f : ℝ → ℝ} :
    (AEMeasurable f volume ∧
        ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), f (p.1 + p.2) = f p.1 * f p.2) ↔
      (f =ᵐ[volume] 0) ∨ ∃ c : ℝ, f =ᵐ[volume] fun x ↦ Real.exp (c * x) := by
  classical
  constructor
  · rintro ⟨hf, hmul⟩
    by_cases hnz : ∀ᵐ x : ℝ ∂volume, f x ≠ 0
    · right
      have habs_meas : AEMeasurable (fun x : ℝ ↦ |f x|) volume :=
        continuous_abs.measurable.comp_aemeasurable hf
      have habs_pos : ∀ᵐ x : ℝ ∂volume, 0 < |f x| := hnz.mono fun _ hx ↦ abs_pos.mpr hx
      have habs_mul : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
          |f p.1| * |f p.2| = |f (p.1 + p.2)| := by
        filter_upwards [hmul] with p hp
        rw [← abs_mul, hp]
      obtain ⟨c, a, b, h1, h2, h3⟩ :=
        exists_eq_exp_mul_ae_of_ae_mul_eq habs_meas habs_meas habs_meas
          habs_pos habs_pos habs_pos habs_mul
      have h12 : (fun x : ℝ ↦ c * x + a) =ᵐ[volume] fun x : ℝ ↦ c * x + (a + b) := by
        filter_upwards [h1, h3] with x hx1 hx3
        exact Real.exp_injective (hx1.symm.trans hx3)
      have h23 : (fun x : ℝ ↦ c * x + b) =ᵐ[volume] fun x : ℝ ↦ c * x + (a + b) := by
        filter_upwards [h2, h3] with x hx2 hx3
        exact Real.exp_injective (hx2.symm.trans hx3)
      have hb0 : b = 0 := by
        have h := (eq_of_add_mul_ae_eq_add_mul h12).2
        linarith
      have ha0 : a = 0 := by
        have h := (eq_of_add_mul_ae_eq_add_mul h23).2
        linarith
      have habs_eq : (fun x : ℝ ↦ |f x|) =ᵐ[volume] fun x : ℝ ↦ Real.exp (c * x) := by
        filter_upwards [h1] with x hx
        simpa only [ha0, add_zero] using hx
      let s : ℝ → ℝ := fun x ↦ f x / Real.exp (c * x)
      have hs_sign : ∀ᵐ x : ℝ ∂volume, s x = 1 ∨ s x = -1 := by
        filter_upwards [habs_eq] with x hx
        have hsabs : |s x| = 1 := by
          dsimp only [s]
          rw [abs_div, abs_of_pos (Real.exp_pos _), hx, div_self (Real.exp_ne_zero _)]
        exact abs_eq zero_le_one |>.mp hsabs
      have hs_mul : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), s (p.1 + p.2) = s p.1 * s p.2 := by
        filter_upwards [hmul] with p hp
        dsimp only [s]
        rw [hp, mul_add, Real.exp_add]
        ring
      let S : Set ℝ := {x : ℝ | (s x = 1 ∨ s x = -1) ∧ ∀ᵐ y : ℝ ∂volume, s (x + y) = s x * s y}
      have hS : ∀ᵐ x : ℝ ∂volume, x ∈ S :=
        hs_sign.and (Measure.ae_ae_of_ae_prod hs_mul)
      have hex_split : ∀ z : ℝ, ∃ u : ℝ, u ∈ S ∧ z - u ∈ S := fun z ↦
        (hS.and ((quasiMeasurePreserving_sub_left_volume z).ae hS)).exists
      have hshift_of_split : ∀ {z u : ℝ}, u ∈ S → z - u ∈ S →
          ∀ᵐ y : ℝ ∂volume, s (z + y) = (s u * s (z - u)) * s y := by
        intro z u hu hzu
        have h1' : ∀ᵐ y : ℝ ∂volume, s (u + ((z - u) + y)) = s u * s ((z - u) + y) :=
          (quasiMeasurePreserving_add_left_volume (z - u)).ae hu.2
        filter_upwards [h1', hzu.2] with y hy1 hy2
        have hsum : u + ((z - u) + y) = z + y := by ring
        rw [hsum] at hy1
        rw [hy1, hy2, mul_assoc]
      let s_fun : ℝ → ℝ := fun z ↦
        let u := (hex_split z).choose
        s u * s (z - u)
      have hs_fun_sign : ∀ z : ℝ, s_fun z = 1 ∨ s_fun z = -1 := by
        intro z
        have hspec := (hex_split z).choose_spec
        dsimp only [s_fun]
        rcases hspec.1.1 with h1' | h1' <;> rcases hspec.2.1 with h2' | h2' <;>
          simp [h1', h2']
      have hs_shift : ∀ z : ℝ, ∀ᵐ y : ℝ ∂volume, s (z + y) = s_fun z * s y := fun z ↦ by
        have hspec := (hex_split z).choose_spec
        simpa only [s_fun] using hshift_of_split hspec.1 hspec.2
      have hs_fun_mul : ∀ z₁ z₂ : ℝ, s_fun (z₁ + z₂) = s_fun z₁ * s_fun z₂ := by
        intro z₁ z₂
        have h12 : ∀ᵐ y : ℝ ∂volume, s ((z₁ + z₂) + y) = s_fun (z₁ + z₂) * s y :=
          hs_shift (z₁ + z₂)
        have h1' : ∀ᵐ y : ℝ ∂volume, s (z₁ + (z₂ + y)) = s_fun z₁ * s (z₂ + y) :=
          (quasiMeasurePreserving_add_left_volume z₂).ae (hs_shift z₁)
        have h2' : ∀ᵐ y : ℝ ∂volume, s (z₂ + y) = s_fun z₂ * s y :=
          hs_shift z₂
        have hynz : ∀ᵐ y : ℝ ∂volume, s y ≠ 0 := by
          filter_upwards [hs_sign] with y hy
          rcases hy with hy1 | hy1 <;> simp [hy1]
        obtain ⟨y, hy12, hy1, hy2, hy0⟩ := (h12.and (h1'.and (h2'.and hynz))).exists
        rw [add_assoc z₁ z₂ y] at hy12
        have heq : s_fun (z₁ + z₂) * s y = (s_fun z₁ * s_fun z₂) * s y := by
          calc s_fun (z₁ + z₂) * s y = s (z₁ + (z₂ + y)) := hy12.symm
            _ = s_fun z₁ * s (z₂ + y) := hy1
            _ = s_fun z₁ * (s_fun z₂ * s y) := by rw [hy2]
            _ = (s_fun z₁ * s_fun z₂) * s y := by ring
        exact mul_right_cancel₀ hy0 heq
      have hs_fun_one : ∀ z : ℝ, s_fun z = 1 := by
        intro z
        have hhalf : s_fun z = s_fun (z / 2) * s_fun (z / 2) := by
          rw [← hs_fun_mul, add_halves]
        rcases hs_fun_sign (z / 2) with hs1 | hs1 <;> rw [hhalf, hs1] <;> norm_num
      have hs_one : ∀ᵐ x : ℝ ∂volume, s x = 1 := by
        filter_upwards [hS] with x hx
        have h1' : ∀ᵐ y : ℝ ∂volume, s (x + y) = s x * s y := hx.2
        have h2' : ∀ᵐ y : ℝ ∂volume, s (x + y) = 1 * s y := by
          filter_upwards [hs_shift x] with y hy
          rwa [hs_fun_one x] at hy
        have hynz : ∀ᵐ y : ℝ ∂volume, s y ≠ 0 := by
          filter_upwards [hs_sign] with y hy
          rcases hy with hy1 | hy1 <;> simp [hy1]
        obtain ⟨y, hy1, hy2, hy0⟩ := (h1'.and (h2'.and hynz)).exists
        exact mul_right_cancel₀ hy0 (hy1.symm.trans hy2)
      refine ⟨c, ?_⟩
      filter_upwards [hs_one] with x hx
      dsimp only [s] at hx
      calc f x = (f x / Real.exp (c * x)) * Real.exp (c * x) :=
            (div_mul_cancel₀ _ (Real.exp_ne_zero _)).symm
        _ = Real.exp (c * x) := by rw [hx, one_mul]
    · left
      have hfreq : ∃ᶠ x : ℝ in ae volume, f x = 0 := by
        simpa only [not_not] using not_eventually.mp hnz
      have hrow : ∀ᵐ x : ℝ ∂volume, ∀ᵐ y : ℝ ∂volume, f (x + y) = f x * f y :=
        Measure.ae_ae_of_ae_prod hmul
      obtain ⟨x₀, hx₀, hy₀⟩ := (hfreq.and_eventually hrow).exists
      have hshift : ∀ᵐ z : ℝ ∂volume, f (x₀ + (-x₀ + z)) = f x₀ * f (-x₀ + z) :=
        (quasiMeasurePreserving_add_left_volume (-x₀)).ae hy₀
      filter_upwards [hshift] with z hz
      have hsum : x₀ + (-x₀ + z) = z := by ring
      rw [hsum, hx₀, zero_mul] at hz
      exact hz
  · rintro (hz | ⟨c, hce⟩)
    · refine ⟨measurable_const.aemeasurable.congr hz.symm, ?_⟩
      have h1 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), f p.1 = 0 :=
        Measure.quasiMeasurePreserving_fst.ae hz
      have h2 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), f p.2 = 0 :=
        Measure.quasiMeasurePreserving_snd.ae hz
      have h12 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), f (p.1 + p.2) = 0 :=
        quasiMeasurePreserving_add_prod_volume.ae hz
      filter_upwards [h1, h2, h12] with p hp1 hp2 hp12
      simp [hp1, hp2, hp12]
    · refine ⟨((Real.measurable_exp.comp (measurable_const.mul measurable_id)).aemeasurable).congr
          hce.symm, ?_⟩
      have h1 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), f p.1 = Real.exp (c * p.1) :=
        Measure.quasiMeasurePreserving_fst.ae hce
      have h2 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), f p.2 = Real.exp (c * p.2) :=
        Measure.quasiMeasurePreserving_snd.ae hce
      have h12 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), f (p.1 + p.2) = Real.exp (c * (p.1 + p.2)) :=
        quasiMeasurePreserving_add_prod_volume.ae hce
      filter_upwards [h1, h2, h12] with p hp1 hp2 hp12
      rw [hp12, hp1, hp2, mul_add, Real.exp_add]

/-- **Continuous Exponential Pexider Classification on `ℝ`.** If `A, B, C : ℝ → ℝ` are continuous,
strictly positive everywhere on `ℝ`, and satisfy `A x * B y = C (x + y)` for all `x, y : ℝ`, then
there exist `c, a, b : ℝ` such that `A x = Real.exp (c * x + a)`, `B y = Real.exp (c * y + b)`,
and `C z = Real.exp (c * z + (a + b))` for all `x, y, z : ℝ`. -/
theorem exists_eq_exp_mul_of_continuous_mul_eq {A B C : ℝ → ℝ}
    (hA : Continuous A) (hB : Continuous B) (hC : Continuous C)
    (hApos : ∀ x : ℝ, 0 < A x) (hBpos : ∀ y : ℝ, 0 < B y) (hCpos : ∀ z : ℝ, 0 < C z)
    (hmul : ∀ x y : ℝ, A x * B y = C (x + y)) :
    ∃ c a b : ℝ,
      (∀ x : ℝ, A x = Real.exp (c * x + a)) ∧
      (∀ y : ℝ, B y = Real.exp (c * y + b)) ∧
      (∀ z : ℝ, C z = Real.exp (c * z + (a + b))) := by
  obtain ⟨c, a, b, hAae, hBae, hCae⟩ :=
    exists_eq_exp_mul_ae_of_ae_mul_eq hA.aemeasurable hB.aemeasurable hC.aemeasurable
      (Eventually.of_forall hApos) (Eventually.of_forall hBpos) (Eventually.of_forall hCpos)
      (Eventually.of_forall fun p ↦ hmul p.1 p.2)
  have hcont_exp : ∀ r : ℝ, Continuous fun t : ℝ ↦ Real.exp (c * t + r) := fun r ↦
    Real.continuous_exp.comp ((continuous_const.mul continuous_id).add continuous_const)
  refine ⟨c, a, b, fun x ↦ ?_, fun y ↦ ?_, fun z ↦ ?_⟩
  · exact congrFun (Measure.eq_of_ae_eq hAae hA (hcont_exp a)) x
  · exact congrFun (Measure.eq_of_ae_eq hBae hB (hcont_exp b)) y
  · exact congrFun (Measure.eq_of_ae_eq hCae hC (hcont_exp (a + b))) z

/-- **Continuous Positive Exponential Cauchy Classification on `ℝ`.** If `f : ℝ → ℝ` is continuous,
strictly positive everywhere on `ℝ`, and satisfies `f (x + y) = f x * f y` for all `x, y : ℝ`,
then `f x = Real.exp (c * x)` for some `c : ℝ`. -/
theorem exists_eq_exp_mul_of_continuous_mul_eq_self {f : ℝ → ℝ}
    (hf : Continuous f) (hfpos : ∀ x : ℝ, 0 < f x)
    (hmul : ∀ x y : ℝ, f (x + y) = f x * f y) :
    ∃ c : ℝ, ∀ x : ℝ, f x = Real.exp (c * x) := by
  rcases exp_cauchy_continuous_iff.mp ⟨hf, hmul⟩ with hzero | ⟨c, hc⟩
  · exact absurd (hzero 0) (hfpos 0).ne'
  · exact ⟨c, hc⟩

/-- **Continuous Positive Exponential Cauchy Classification on `(0, ∞)`.** If `f : ℝ → ℝ` is
continuous on `Set.Ioi 0`, strictly positive on `Set.Ioi 0`, and satisfies
`f (x + y) = f x * f y` for all `x, y > 0`, then there exists `c : ℝ` such that
`f x = Real.exp (c * x)` for all `x > 0`. -/
theorem exists_eq_exp_mul_of_continuousOn_Ioi_add_mul_eq_self {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi 0)) (hfpos : ∀ x ∈ Ioi (0 : ℝ), 0 < f x)
    (hmul : ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ), f (x + y) = f x * f y) :
    ∃ c : ℝ, ∀ x ∈ Ioi (0 : ℝ), f x = Real.exp (c * x) := by
  let φ : ℝ → ℝ := fun x ↦ Real.log (f x)
  have hφ_add : ∀ {x y : ℝ}, 0 < x → 0 < y → φ (x + y) = φ x + φ y := by
    intro x y hx hy
    dsimp only [φ]
    rw [hmul x hx y hy, Real.log_mul (hfpos x hx).ne' (hfpos y hy).ne']
  let φ_ext : ℝ → ℝ := fun t ↦ if 0 < t then φ t else if t = 0 then 0 else -φ (-t)
  have hφ_ext_pos : ∀ {t : ℝ}, 0 < t → φ_ext t = φ t := fun ht ↦ by
    dsimp only [φ_ext]
    split_ifs
    rfl
  have hφ_ext_zero : ∀ {t : ℝ}, t = 0 → φ_ext t = 0 := fun ht ↦ by
    dsimp only [φ_ext]
    split_ifs <;> linarith
  have hφ_ext_neg : ∀ {t : ℝ}, t < 0 → φ_ext t = -φ (-t) := fun ht ↦ by
    dsimp only [φ_ext]
    split_ifs <;> linarith
  have hφ_ext_add : ∀ x y : ℝ, φ_ext (x + y) = φ_ext x + φ_ext y := by
    have hpos_neg : ∀ {a b : ℝ}, 0 < a → b < 0 → φ_ext (a + b) = φ_ext a + φ_ext b := by
      intro a b ha hb
      rw [hφ_ext_pos ha, hφ_ext_neg hb]
      rcases lt_trichotomy (a + b) 0 with hab | hab | hab
      · rw [hφ_ext_neg hab]
        have h := hφ_add ha (neg_pos.mpr hab)
        have heq : a + -(a + b) = -b := by ring
        rw [heq] at h
        linarith
      · rw [hφ_ext_zero hab]
        have heq : -b = a := by linarith
        rw [heq]
        ring
      · rw [hφ_ext_pos hab]
        have h := hφ_add hab (neg_pos.mpr hb)
        have heq : a + b + -b = a := by ring
        rw [heq] at h
        linarith
    intro x y
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rcases lt_trichotomy y 0 with hy | rfl | hy
      · rw [hφ_ext_neg (add_neg hx hy), hφ_ext_neg hx, hφ_ext_neg hy]
        have h := hφ_add (neg_pos.mpr hx) (neg_pos.mpr hy)
        have heq : -(x + y) = -x + -y := by ring
        rw [heq, h]
        ring
      · simp [φ_ext]
      · rw [add_comm x y, add_comm (φ_ext x) (φ_ext y)]
        exact hpos_neg hy hx
    · simp [φ_ext]
    · rcases lt_trichotomy y 0 with hy | rfl | hy
      · exact hpos_neg hx hy
      · simp [φ_ext]
      · rw [hφ_ext_pos (add_pos hx hy), hφ_ext_pos hx, hφ_ext_pos hy]
        exact hφ_add hx hy
  let φHom : ℝ →+ ℝ :=
    { toFun := φ_ext
      map_zero' := hφ_ext_zero rfl
      map_add' := hφ_ext_add }
  have hcont_at_one : ContinuousAt (⇑φHom) 1 := by
    have hlog_cont : ContinuousOn φ (Ioi 0) := fun x hx ↦
      (Real.continuousAt_log (hfpos x hx).ne').comp_continuousWithinAt (hf x hx)
    have hcont_one : ContinuousAt φ 1 := hlog_cont.continuousAt (Ioi_mem_nhds zero_lt_one)
    refine hcont_one.congr ?_
    filter_upwards [Ioi_mem_nhds zero_lt_one] with x hx
    exact (hφ_ext_pos hx).symm
  refine ⟨φHom 1, fun x hx ↦ ?_⟩
  have hlin := eq_mul_one_of_continuousAt hcont_at_one x
  have hlog_eq : Real.log (f x) = φHom 1 * x := by
    simpa only [φHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hφ_ext_pos hx] using hlin
  rw [← hlog_eq, Real.exp_log (hfpos x hx)]

/-- **Continuous Positive Exponential Pexider Classification on `(0, ∞)`.** If `A, B, C : ℝ → ℝ`
are strictly positive on `Set.Ioi 0`, `C` is continuous on `Set.Ioi 0`, and
`A x * B y = C (x + y)` for all `x, y > 0`, then there exist `c, a, b : ℝ` such that
`A x = Real.exp (c * x + a)`, `B y = Real.exp (c * y + b)`, and `C z = Real.exp (c * z + (a + b))`
for all `x, y, z > 0`. -/
theorem exists_eq_exp_mul_of_continuousOn_Ioi_add_mul_eq {A B C : ℝ → ℝ}
    (hC : ContinuousOn C (Ioi 0))
    (hApos : ∀ x ∈ Ioi (0 : ℝ), 0 < A x) (hBpos : ∀ y ∈ Ioi (0 : ℝ), 0 < B y)
    (hCpos : ∀ z ∈ Ioi (0 : ℝ), 0 < C z)
    (hmul : ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ), A x * B y = C (x + y)) :
    ∃ c a b : ℝ,
      (∀ x ∈ Ioi (0 : ℝ), A x = Real.exp (c * x + a)) ∧
      (∀ y ∈ Ioi (0 : ℝ), B y = Real.exp (c * y + b)) ∧
      (∀ z ∈ Ioi (0 : ℝ), C z = Real.exp (c * z + (a + b))) := by
  let f : ℝ → ℝ := fun z ↦ C (z + 2) / (A 1 * B 1)
  have hf_cont : ContinuousOn f (Ioi 0) := by
    refine ContinuousOn.div ?_ continuousOn_const (fun _ _ ↦ mul_ne_zero
      (hApos 1 zero_lt_one).ne' (hBpos 1 zero_lt_one).ne')
    exact hC.comp (continuousOn_id.add continuousOn_const) (fun z hz ↦ by
      rw [mem_Ioi] at hz ⊢; linarith)
  have hf_pos : ∀ z ∈ Ioi (0 : ℝ), 0 < f z := fun z hz ↦
    div_pos (hCpos (z + 2) (by rw [mem_Ioi] at hz ⊢; linarith))
      (mul_pos (hApos 1 zero_lt_one) (hBpos 1 zero_lt_one))
  have hf_mul : ∀ u ∈ Ioi (0 : ℝ), ∀ v ∈ Ioi (0 : ℝ), f (u + v) = f u * f v := by
    intro u hu v hv
    rw [mem_Ioi] at hu hv
    have hu1 := hmul (u + 1) (show u + 1 ∈ Ioi (0 : ℝ) from by rw [mem_Ioi]; linarith)
      1 zero_lt_one
    have hv1 := hmul 1 zero_lt_one
      (v + 1) (show v + 1 ∈ Ioi (0 : ℝ) from by rw [mem_Ioi]; linarith)
    have huv := hmul (u + 1) (show u + 1 ∈ Ioi (0 : ℝ) from by rw [mem_Ioi]; linarith)
      (v + 1) (show v + 1 ∈ Ioi (0 : ℝ) from by rw [mem_Ioi]; linarith)
    have heq1 : u + 1 + 1 = u + 2 := by ring
    have heq2 : 1 + (v + 1) = v + 2 := by ring
    have heq3 : u + 1 + (v + 1) = u + v + 2 := by ring
    rw [heq1] at hu1
    rw [heq2] at hv1
    rw [heq3] at huv
    have hAB_ne : A 1 * B 1 ≠ 0 := mul_ne_zero (hApos 1 zero_lt_one).ne' (hBpos 1 zero_lt_one).ne'
    dsimp only [f]
    rw [← huv, div_mul_div_comm, ← hu1, ← hv1]
    field_simp [hAB_ne]
  obtain ⟨c, hc⟩ := exists_eq_exp_mul_of_continuousOn_Ioi_add_mul_eq_self hf_cont hf_pos hf_mul
  let k : ℝ := Real.log (A 1 * B 1) - 2 * c
  have hC_tail : ∀ w : ℝ, 2 < w → C w = Real.exp (c * w + k) := by
    intro w hw
    have hw2 : w - 2 ∈ Ioi (0 : ℝ) := by rw [mem_Ioi]; linarith
    have hfc := hc (w - 2) hw2
    dsimp only [f] at hfc
    have hABpos : 0 < A 1 * B 1 := mul_pos (hApos 1 zero_lt_one) (hBpos 1 zero_lt_one)
    have hCw : C w = (A 1 * B 1) * Real.exp (c * (w - 2)) := by
      have heq : w - 2 + 2 = w := by ring
      rw [heq] at hfc
      exact (div_eq_iff hABpos.ne').mp hfc |>.trans (mul_comm _ _)
    calc C w = Real.exp (Real.log (A 1 * B 1)) * Real.exp (c * (w - 2)) := by
          rw [Real.exp_log hABpos, ← hCw]
      _ = Real.exp (Real.log (A 1 * B 1) + c * (w - 2)) := (Real.exp_add _ _).symm
      _ = Real.exp (c * w + k) := by
          congr 1; dsimp only [k]; ring
  let a : ℝ := 3 * c + k - Real.log (B 3)
  let b : ℝ := 3 * c + k - Real.log (A 3)
  have hA_eq : ∀ x ∈ Ioi (0 : ℝ), A x = Real.exp (c * x + a) := by
    intro x hx
    rw [mem_Ioi] at hx
    have hmul3 := hmul x hx 3 (by norm_num)
    have hC3 := hC_tail (x + 3) (by linarith)
    rw [← hmul3] at hC3
    have hB3pos : 0 < B 3 := hBpos 3 (by norm_num)
    calc A x = (A x * B 3) / B 3 := (mul_div_cancel_right₀ _ hB3pos.ne').symm
      _ = Real.exp (c * (x + 3) + k) / Real.exp (Real.log (B 3)) := by
          rw [hC3, Real.exp_log hB3pos]
      _ = Real.exp (c * (x + 3) + k - Real.log (B 3)) := (Real.exp_sub _ _).symm
      _ = Real.exp (c * x + a) := by congr 1; dsimp only [a]; ring
  have hB_eq : ∀ y ∈ Ioi (0 : ℝ), B y = Real.exp (c * y + b) := by
    intro y hy
    rw [mem_Ioi] at hy
    have hmul3 := hmul 3 (by norm_num) y hy
    have hC3 := hC_tail (3 + y) (by linarith)
    rw [← hmul3] at hC3
    have hA3pos : 0 < A 3 := hApos 3 (by norm_num)
    calc B y = (A 3 * B y) / A 3 := (mul_div_cancel_left₀ _ hA3pos.ne').symm
      _ = Real.exp (c * (3 + y) + k) / Real.exp (Real.log (A 3)) := by
          rw [hC3, Real.exp_log hA3pos]
      _ = Real.exp (c * (3 + y) + k - Real.log (A 3)) := (Real.exp_sub _ _).symm
      _ = Real.exp (c * y + b) := by congr 1; dsimp only [b]; ring
  refine ⟨c, a, b, hA_eq, hB_eq, fun z hz ↦ ?_⟩
  rw [mem_Ioi] at hz
  have hz2 : z / 2 ∈ Ioi (0 : ℝ) := by rw [mem_Ioi]; linarith
  have hC_half := hmul (z / 2) hz2 (z / 2) hz2
  rw [add_halves] at hC_half
  rw [← hC_half, hA_eq (z / 2) hz2, hB_eq (z / 2) hz2, ← Real.exp_add]
  congr 1
  ring

/-- **Continuous Positive Power Pexider Classification on `(0, ∞)`.** If `A, B, C : ℝ → ℝ` are
continuous on `Set.Ioi 0`, strictly positive on `Set.Ioi 0`, and satisfy `A x * B y = C (x * y)`
for all `x, y > 0`, then there exist `c, α, β : ℝ` with `0 < α`, `0 < β`, `A x = α * x ^ c`,
`B y = β * y ^ c`, and `C z = (α * β) * z ^ c` for all `x, y, z > 0`. -/
theorem exists_eq_mul_rpow_of_continuousOn_Ioi_mul_eq {A B C : ℝ → ℝ}
    (hA : ContinuousOn A (Ioi 0)) (hB : ContinuousOn B (Ioi 0)) (hC : ContinuousOn C (Ioi 0))
    (hApos : ∀ x ∈ Ioi (0 : ℝ), 0 < A x) (hBpos : ∀ y ∈ Ioi (0 : ℝ), 0 < B y)
    (hCpos : ∀ z ∈ Ioi (0 : ℝ), 0 < C z)
    (hmul : ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ), A x * B y = C (x * y)) :
    ∃ c α β : ℝ, 0 < α ∧ 0 < β ∧
      (∀ x ∈ Ioi (0 : ℝ), A x = α * x ^ c) ∧
      (∀ y ∈ Ioi (0 : ℝ), B y = β * y ^ c) ∧
      (∀ z ∈ Ioi (0 : ℝ), C z = (α * β) * z ^ c) := by
  let A₁ : ℝ → ℝ := fun u ↦ A (Real.exp u)
  let B₁ : ℝ → ℝ := fun v ↦ B (Real.exp v)
  let C₁ : ℝ → ℝ := fun w ↦ C (Real.exp w)
  have hA₁ : Continuous A₁ :=
    hA.comp_continuous Real.continuous_exp fun u ↦ Real.exp_pos u
  have hB₁ : Continuous B₁ :=
    hB.comp_continuous Real.continuous_exp fun v ↦ Real.exp_pos v
  have hC₁ : Continuous C₁ :=
    hC.comp_continuous Real.continuous_exp fun w ↦ Real.exp_pos w
  have hmul₁ : ∀ u v : ℝ, A₁ u * B₁ v = C₁ (u + v) := fun u v ↦ by
    dsimp only [A₁, B₁, C₁]
    rw [Real.exp_add]
    exact hmul (Real.exp u) (Real.exp_pos u) (Real.exp v) (Real.exp_pos v)
  obtain ⟨c, a, b, hA₁eq, hB₁eq, hC₁eq⟩ :=
    exists_eq_exp_mul_of_continuous_mul_eq hA₁ hB₁ hC₁
      (fun u ↦ hApos _ (Real.exp_pos u))
      (fun v ↦ hBpos _ (Real.exp_pos v))
      (fun w ↦ hCpos _ (Real.exp_pos w)) hmul₁
  refine ⟨c, Real.exp a, Real.exp b, Real.exp_pos a, Real.exp_pos b, ?_, ?_, ?_⟩
  · intro x hx
    have h := hA₁eq (Real.log x)
    dsimp only [A₁] at h
    rw [Real.exp_log hx, Real.exp_add, mul_comm c (Real.log x),
      ← Real.rpow_def_of_pos hx, mul_comm (x ^ c)] at h
    exact h
  · intro y hy
    have h := hB₁eq (Real.log y)
    dsimp only [B₁] at h
    rw [Real.exp_log hy, Real.exp_add, mul_comm c (Real.log y),
      ← Real.rpow_def_of_pos hy, mul_comm (y ^ c)] at h
    exact h
  · intro z hz
    have h := hC₁eq (Real.log z)
    dsimp only [C₁] at h
    rw [Real.exp_log hz, Real.exp_add, Real.exp_add, mul_comm c (Real.log z),
      ← Real.rpow_def_of_pos hz, mul_comm (z ^ c)] at h
    exact h

/-- **Continuous Positive Power Cauchy Classification on `(0, ∞)`.** If `f : ℝ → ℝ` is continuous
on `Set.Ioi 0`, strictly positive on `Set.Ioi 0`, and satisfies `f (x * y) = f x * f y` for all
`x, y > 0`, then there exists `c : ℝ` such that `f x = x ^ c` for all `x > 0`. -/
theorem exists_eq_rpow_of_continuousOn_Ioi_mul_eq_self {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi 0)) (hfpos : ∀ x ∈ Ioi (0 : ℝ), 0 < f x)
    (hmul : ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ), f (x * y) = f x * f y) :
    ∃ c : ℝ, ∀ x ∈ Ioi (0 : ℝ), f x = x ^ c := by
  obtain ⟨c, α, β, _, _, hA, _, _⟩ :=
    exists_eq_mul_rpow_of_continuousOn_Ioi_mul_eq hf hf hf hfpos hfpos hfpos
      (fun x hx y hy ↦ (hmul x hx y hy).symm)
  have h1 := hA 1 zero_lt_one
  rw [Real.one_rpow, mul_one] at h1
  have hf1 : f 1 = 1 := by
    have h11 := hmul 1 zero_lt_one 1 zero_lt_one
    rw [mul_one] at h11
    exact mul_right_cancel₀ (hfpos 1 zero_lt_one).ne' (by linarith)
  have hα : α = 1 := h1.symm.trans hf1
  refine ⟨c, fun x hx ↦ ?_⟩
  rw [hA x hx, hα, one_mul]

end ExponentialAndPower

section Witnesses

/-- **Positive Almost-Pexider Witness (With Null-Set Perturbation).** Modifying an affine Pexider
triple on a Lebesgue-null singleton `{0}` preserves almost-everywhere measurability and the
product-almost-everywhere Pexider identity. -/
theorem ae_pexider_witness_null_perturbation :
    let A : ℝ → ℝ := fun x ↦ if x = 0 then 7 else 2 * x + 1
    let B : ℝ → ℝ := fun y ↦ 2 * y + 3
    let C : ℝ → ℝ := fun z ↦ 2 * z + 4
    AEMeasurable A volume ∧ AEMeasurable B volume ∧ AEMeasurable C volume ∧
      (∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), A p.1 + B p.2 = C (p.1 + p.2)) ∧
      (A =ᵐ[volume] fun x ↦ 2 * x + 1) ∧ (B =ᵐ[volume] fun y ↦ 2 * y + 3) ∧
      (C =ᵐ[volume] fun z ↦ 2 * z + 4) := by
  intro A B C
  have hAae : A =ᵐ[volume] fun x ↦ 2 * x + 1 := by
    refine ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_) (measure_singleton (0 : ℝ)))
    by_contra hx0
    exact hx (by dsimp only [A]; split_ifs with h <;> simp_all)
  have hAm : AEMeasurable A volume :=
    (((measurable_const.mul measurable_id).add measurable_const).aemeasurable).congr hAae.symm
  have hBm : AEMeasurable B volume :=
    ((measurable_const.mul measurable_id).add measurable_const).aemeasurable
  have hCm : AEMeasurable C volume :=
    ((measurable_const.mul measurable_id).add measurable_const).aemeasurable
  have hpex : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), A p.1 + B p.2 = C (p.1 + p.2) := by
    have hp1 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), A p.1 = 2 * p.1 + 1 :=
      Measure.quasiMeasurePreserving_fst.ae hAae
    filter_upwards [hp1] with p hp1'
    dsimp only [B, C]
    rw [hp1']
    ring
  exact ⟨hAm, hBm, hCm, hpex, hAae, EventuallyEq.rfl, EventuallyEq.rfl⟩

/-- **Positive Exponential Pexider Witness.** The smooth strictly positive family
`(exp(2x + 1), exp(2y + 3), exp(2z + 4))` satisfies the continuous and almost-everywhere
exponential Pexider equation. -/
theorem exp_pexider_witness :
    let f : ℝ → ℝ := fun x ↦ Real.exp (2 * x + 1)
    let g : ℝ → ℝ := fun y ↦ Real.exp (2 * y + 3)
    let h : ℝ → ℝ := fun z ↦ Real.exp (2 * z + 4)
    Continuous f ∧ Continuous g ∧ Continuous h ∧
      (∀ x : ℝ, 0 < f x) ∧ (∀ y : ℝ, 0 < g y) ∧ (∀ z : ℝ, 0 < h z) ∧
      (∀ x y : ℝ, f x * g y = h (x + y)) := by
  intro f g h
  refine ⟨by fun_prop, by fun_prop, by fun_prop,
    fun _ ↦ Real.exp_pos _, fun _ ↦ Real.exp_pos _, fun _ ↦ Real.exp_pos _, fun x y ↦ ?_⟩
  dsimp only [f, g, h]
  rw [← Real.exp_add]
  congr 1
  ring

/-- **Measurability Sharpness Witness (Almost-Additive Failure Without `AEMeasurable`).** Using a
Hamel-basis additive endomorphism from `Real.exists_addMonoidHom_dense_graph_and_not_aemeasurable`,
there exists an everywhere-additive map `φ : ℝ → ℝ` (satisfying `φ (p.1 + p.2) = φ p.1 + φ p.2`
everywhere, hence almost everywhere on `ℝ × ℝ`) that is not Lebesgue almost-everywhere measurable
and coincides almost everywhere with no linear function `x ↦ c * x`. -/
theorem exists_addMonoidHom_ae_add_not_aemeasurable_and_not_ae_eq_mul :
    ∃ φ : ℝ → ℝ, (∀ p : ℝ × ℝ, φ (p.1 + p.2) = φ p.1 + φ p.2) ∧
      (∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), φ (p.1 + p.2) = φ p.1 + φ p.2) ∧
      ¬ AEMeasurable φ volume ∧ ¬ ∃ c : ℝ, φ =ᵐ[volume] fun x ↦ c * x := by
  obtain ⟨f, _, _, _, _, hf_nmeas⟩ := exists_addMonoidHom_dense_graph_and_not_aemeasurable
  refine ⟨⇑f, fun p ↦ f.map_add p.1 p.2,
    Eventually.of_forall fun p ↦ f.map_add p.1 p.2, hf_nmeas, ?_⟩
  rintro ⟨c, hae⟩
  exact hf_nmeas (((measurable_const.mul measurable_id).aemeasurable).congr hae.symm)

/-- **Measurability Sharpness Witness (Exponential Cauchy Failure Without `AEMeasurable`).**
Composing `Real.exp` with a non-measurable additive endomorphism yields a strictly positive
everywhere multiplicative-additive function `g : ℝ → ℝ` (`g (x + y) = g x * g y`) that is not
almost-everywhere measurable and admits no almost-everywhere representation
`x ↦ Real.exp (c * x + a)`. -/
theorem exists_pos_mul_eq_not_aemeasurable_and_not_ae_eq_exp_mul :
    ∃ g : ℝ → ℝ, (∀ x : ℝ, 0 < g x) ∧
      (∀ x y : ℝ, g x * g y = g (x + y)) ∧
      ¬ AEMeasurable g volume ∧
      ¬ ∃ c a : ℝ, g =ᵐ[volume] fun x ↦ Real.exp (c * x + a) := by
  obtain ⟨f, _, _, _, _, hf_nmeas⟩ := exists_addMonoidHom_dense_graph_and_not_aemeasurable
  let g : ℝ → ℝ := fun x ↦ Real.exp (f x)
  refine ⟨g, fun _ ↦ Real.exp_pos _, fun x y ↦ ?_, ?_, ?_⟩
  · dsimp only [g]
    rw [← Real.exp_add, f.map_add]
  · intro hgm
    have hfm : AEMeasurable (⇑f) volume := by
      have hlog : (⇑f : ℝ → ℝ) = fun x ↦ Real.log (g x) := by
        ext x; dsimp only [g]; rw [Real.log_exp]
      rw [hlog]
      exact Real.measurable_log.comp_aemeasurable hgm
    exact hf_nmeas hfm
  · rintro ⟨c, a, hae⟩
    have hfae : (⇑f : ℝ → ℝ) =ᵐ[volume] fun x ↦ c * x + a := by
      filter_upwards [hae] with x hx
      dsimp only [g] at hx
      exact Real.exp_injective hx
    exact hf_nmeas (((measurable_const.mul measurable_id).add measurable_const).aemeasurable.congr
      hfae.symm)

end Witnesses

end Real
