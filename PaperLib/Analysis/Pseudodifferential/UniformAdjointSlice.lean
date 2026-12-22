module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.TimeDependentSymbols
public import PaperLib.Analysis.PseudodifferentialHyperbolic.UniformAdjoint

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# Quantitative Fourier Decay of Translated Cutoff Slices for Uniform Adjoints

This module isolates the translated spatial cutoff slice `adjSlice` used in the oscillatory
integral representation of localized formal `L²` adjoints of uniform Hörmander symbols, together
with its smoothness, Fourier representation, and quantitative uniform rapid decay of iterated
frequency-shift derivatives.

## Main declarations

- `PaperLib.PseudodifferentialHyperbolic.exists_uniformSeminorm_bound`:
  finite common upper bound for all `uniformSeminorm γ δ a` with `γ.length ≤ K₁`, `δ.length ≤ K₂`.
- `PaperLib.PseudodifferentialHyperbolic.adjSlice`:
  the translated cutoff Fourier slice `θ ↦ 𝓕 (z ↦ φ z • a(z + c, ξ - s • θ)) θ`.
- `PaperLib.PseudodifferentialHyperbolic.integral_shiftIntegrand_cutoffSymbol_eq_fourier_adjSlice`:
  identifies the localized adjoint shift integral with `𝓕 (adjSlice φ c a s ξ) (c - x)`.
- `PaperLib.PseudodifferentialHyperbolic.contDiff_adjSlice`:
  smoothness of `adjSlice φ c a s ξ` in the shift variable `θ`.
- `PaperLib.PseudodifferentialHyperbolic.exists_norm_coordinateDeriv_adjSlice_le_quant`:
  quantitative uniform rapid decay in `θ` for iterated coordinate derivatives of `adjSlice`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform Finset Metric
open scoped ContDiff RealInnerProductSpace InnerProductSpace SchwartzMap Topology

namespace PaperLib.PseudodifferentialHyperbolic

open TauCeti _root_.PseudodifferentialHyperbolic

section QuantitativeAdjSlice

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- Any uniform symbol admits a finite common upper bound `Ma ≥ 0` on all uniform seminorms
`uniformSeminorm γ δ a` with `γ.length ≤ K₁` and `δ.length ≤ K₂`. -/
theorem exists_uniformSeminorm_bound {m : ℝ} {a : Symbol n V W m} (ha : a.IsUniform)
    (K₁ K₂ : ℕ) :
    ∃ Ma : ℝ, 0 ≤ Ma ∧
      ∀ γ δ : List (Fin n), γ.length ≤ K₁ → δ.length ≤ K₂ →
        uniformSeminorm γ δ a ≤ Ma := by
  let Ma : ℝ :=
    ∑ p ∈ Finset.range (K₁ + 1), ∑ q ∈ Finset.range (K₂ + 1),
      ∑ γ : Fin p → Fin n, ∑ δ : Fin q → Fin n,
        uniformSeminorm (List.ofFn γ) (List.ofFn δ) a
  have hMa0 : 0 ≤ Ma := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ uniformSeminorm_nonneg _ _ ha
  refine ⟨Ma, hMa0, fun γ δ hγ hδ ↦ ?_⟩
  have hγ_eq : γ = List.ofFn (fun i : Fin γ.length ↦ γ.get i) := (List.ofFn_get γ).symm
  have hδ_eq : δ = List.ofFn (fun i : Fin δ.length ↦ δ.get i) := (List.ofFn_get δ).symm
  rw [hγ_eq, hδ_eq]
  have h1 : uniformSeminorm (List.ofFn (fun i : Fin γ.length ↦ γ.get i))
      (List.ofFn (fun i : Fin δ.length ↦ δ.get i)) a ≤
      ∑ δ' : Fin δ.length → Fin n,
        uniformSeminorm (List.ofFn (fun i : Fin γ.length ↦ γ.get i)) (List.ofFn δ') a :=
    Finset.single_le_sum
      (f := fun δ' : Fin δ.length → Fin n ↦
        uniformSeminorm (List.ofFn (fun i : Fin γ.length ↦ γ.get i)) (List.ofFn δ') a)
      (fun _ _ ↦ uniformSeminorm_nonneg _ _ ha) (Finset.mem_univ _)
  have h2 : (∑ δ' : Fin δ.length → Fin n,
      uniformSeminorm (List.ofFn (fun i : Fin γ.length ↦ γ.get i)) (List.ofFn δ') a) ≤
      ∑ γ' : Fin γ.length → Fin n, ∑ δ' : Fin δ.length → Fin n,
        uniformSeminorm (List.ofFn γ') (List.ofFn δ') a :=
    Finset.single_le_sum
      (f := fun γ' : Fin γ.length → Fin n ↦
        ∑ δ' : Fin δ.length → Fin n, uniformSeminorm (List.ofFn γ') (List.ofFn δ') a)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ uniformSeminorm_nonneg _ _ ha)
      (Finset.mem_univ _)
  have h3 : (∑ γ' : Fin γ.length → Fin n, ∑ δ' : Fin δ.length → Fin n,
      uniformSeminorm (List.ofFn γ') (List.ofFn δ') a) ≤
      ∑ q ∈ Finset.range (K₂ + 1),
        ∑ γ' : Fin γ.length → Fin n, ∑ δ' : Fin q → Fin n,
          uniformSeminorm (List.ofFn γ') (List.ofFn δ') a :=
    Finset.single_le_sum
      (f := fun q ↦ ∑ γ' : Fin γ.length → Fin n, ∑ δ' : Fin q → Fin n,
        uniformSeminorm (List.ofFn γ') (List.ofFn δ') a)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ uniformSeminorm_nonneg _ _ ha)
      (Finset.mem_range_succ_iff.2 hδ)
  have h4 : (∑ q ∈ Finset.range (K₂ + 1),
      ∑ γ' : Fin γ.length → Fin n, ∑ δ' : Fin q → Fin n,
        uniformSeminorm (List.ofFn γ') (List.ofFn δ') a) ≤ Ma :=
    Finset.single_le_sum
      (f := fun p ↦ ∑ q ∈ Finset.range (K₂ + 1),
        ∑ γ' : Fin p → Fin n, ∑ δ' : Fin q → Fin n,
          uniformSeminorm (List.ofFn γ') (List.ofFn δ') a)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ uniformSeminorm_nonneg _ _ ha)
      (Finset.mem_range_succ_iff.2 hγ)
  exact ((h1.trans h2).trans h3).trans h4

/-- Quantitative uniform-in-`c` rapid Fourier decay of translated cutoff slices
`z ↦ φ z • a(z + c, ξ)` with constant independent of `a`. -/
private lemma exists_one_add_norm_pow_mul_norm_fourier_translated_le_quant
    (m : ℝ) (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : Symbol n V W m} (_ha : a.IsUniform) {Ma : ℝ}, 0 ≤ Ma →
        (∀ γ : List (Fin n), γ.length ≤ N → uniformSeminorm γ [] a ≤ Ma) →
        ∀ (c η ξ : CoordinateSpace n),
          (1 + ‖η‖) ^ N * ‖𝓕 (fun z ↦ φ z • a.coefficient (z + c, ξ)) η‖ ≤
            (C * Ma) * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
  obtain ⟨R, hR⟩ := hφs.isBounded.subset_closedBall 0
  set S : Set (CoordinateSpace n) := closedBall 0 R
  have hS' : volume S ≠ ⊤ := (isCompact_closedBall 0 R).measure_lt_top.ne
  obtain ⟨B, hB0, hB⟩ := hφs.exists_bound_iteratedFDeriv_of_contDiff
    (hφ.of_le (by exact_mod_cast le_top : (N : WithTop ℕ∞) ≤ ∞))
  let M : ℕ → ℝ := fun p ↦ ∑ _r : Fin p → Fin n,
    ∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ) * B *
      ∑ _w : Fin (p - i) → Fin n, (1 : ℝ)
  let C₀ : ℝ := ∑ p ∈ Finset.range (N + 1), M p
  have hM0 (p : ℕ) : 0 ≤ M p :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB0)
        (Finset.sum_nonneg fun _ _ ↦ zero_le_one)
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun p _ ↦ hM0 p
  refine ⟨2 ^ N * (C₀ * volume.real S),
    mul_nonneg (pow_nonneg zero_le_two _) (mul_nonneg hC₀ measureReal_nonneg),
    fun {a} ha {Ma} hMa0 hMa c η ξ ↦ ?_⟩
  set g : CoordinateSpace n → V →L[ℂ] W := fun z ↦ φ z • a.coefficient (z + c, ξ)
  have hg_cd : ContDiff ℝ N g :=
    (hφ.smul (a.contDiff_coefficient.comp ((contDiff_id.add contDiff_const).prodMk
      contDiff_const))).of_le (by exact_mod_cast le_top)
  have hgS : tsupport g ⊆ S := (tsupport_smul_subset_left _ _).trans hR
  have hbound : ∀ p ≤ N, ∀ z,
      ‖iteratedFDeriv ℝ p g z‖ ≤ (C₀ * Ma) * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
    intro p hp z
    have hp_le : ‖iteratedFDeriv ℝ p g z‖ ≤ (M p * Ma) * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
      refine (norm_iteratedFDeriv_le_sum_coordinateDeriv
        (hg_cd.of_le (by exact_mod_cast hp)) z).trans ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have hcd1 : ContDiff ℝ (List.ofFn r).length φ := hφ.of_le (by simp)
      have hcd2 : ContDiff ℝ (List.ofFn r).length (fun z ↦ a.coefficient (z + c, ξ)) :=
        (a.contDiff_coefficient.comp ((contDiff_id.add contDiff_const).prodMk
          contDiff_const)).of_le (by simp)
      refine (norm_coordinateDeriv_smul_le (List.ofFn r) hcd1 hcd2 z).trans ?_
      have hlen : (List.ofFn r).length = p := List.length_ofFn
      rw [Finset.sum_mul, Finset.sum_mul]
      have hstep : ∀ i ∈ Finset.range ((List.ofFn r).length + 1),
          ((List.ofFn r).length.choose i : ℝ) * ‖iteratedFDeriv ℝ i φ z‖ *
            ∑ w : Fin ((List.ofFn r).length - i) → Fin n,
              ‖coordinateDeriv (List.ofFn w) (fun z ↦ a.coefficient (z + c, ξ)) z‖ ≤
          ((List.ofFn r).length.choose i : ℝ) * B *
            (∑ _w : Fin ((List.ofFn r).length - i) → Fin n, (1 : ℝ)) * Ma *
              (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
        intro i hi
        have hi' : i ≤ p := by
          have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          omega
        have hBi : ‖iteratedFDeriv ℝ i φ z‖ ≤ B := hB i (hi'.trans hp) z
        have hsumw : ∑ w : Fin ((List.ofFn r).length - i) → Fin n,
              ‖coordinateDeriv (List.ofFn w) (fun z ↦ a.coefficient (z + c, ξ)) z‖ ≤
            (∑ _w : Fin ((List.ofFn r).length - i) → Fin n, (1 : ℝ)) * Ma *
              (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_le_sum fun w _ ↦ ?_
          have hshift : coordinateDeriv (List.ofFn w) (fun y ↦ a.coefficient (y + c, ξ)) z =
              coordinateDeriv (List.ofFn w) (fun y ↦ a.coefficient (y, ξ)) (z + c) := by
            simpa only [sub_neg_eq_add] using
              coordinateDeriv_comp_sub_const (fun y ↦ a.coefficient (y, ξ)) (-c) (List.ofFn w) z
          rw [hshift, one_mul]
          have hle := le_uniformSeminorm (List.ofFn w) [] ha (z + c) ξ
          simp only [mixedDeriv_def, coordinateDeriv_nil, List.length_nil, Nat.cast_zero,
            sub_zero] at hle
          have hwlen : (List.ofFn w).length ≤ N := by
            rw [List.length_ofFn, hlen]
            omega
          exact hle.trans (mul_le_mul_of_nonneg_right (hMa _ hwlen) (by positivity))
        calc ((List.ofFn r).length.choose i : ℝ) * ‖iteratedFDeriv ℝ i φ z‖ *
              ∑ w : Fin ((List.ofFn r).length - i) → Fin n,
                ‖coordinateDeriv (List.ofFn w) (fun z ↦ a.coefficient (z + c, ξ)) z‖
            ≤ ((List.ofFn r).length.choose i : ℝ) * B *
                ((∑ _w : Fin ((List.ofFn r).length - i) → Fin n, (1 : ℝ)) * Ma *
                  (1 + ‖ξ‖ ^ 2) ^ (m / 2)) := by
              gcongr
          _ = ((List.ofFn r).length.choose i : ℝ) * B *
                (∑ _w : Fin ((List.ofFn r).length - i) → Fin n, (1 : ℝ)) * Ma *
                (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by ring
      have hsum_le := Finset.sum_le_sum hstep
      revert hsum_le
      rw [hlen]
      exact id
    refine hp_le.trans ?_
    gcongr
    exact Finset.single_le_sum (fun q _ ↦ hM0 q) (Finset.mem_range_succ_iff.2 hp)
  have hF := one_add_norm_pow_mul_norm_fourier_le_of_tsupport_subset hg_cd hS' hgS hbound η
  exact hF.trans_eq (by ring)

/-- The translated cutoff Fourier slice `θ ↦ 𝓕 (z ↦ φ z • a(z + c, ξ - s • θ)) θ`. -/
def adjSlice (φ : CoordinateSpace n → ℝ) (c : CoordinateSpace n)
    {m : ℝ} (a : Symbol n V W m) (s : ℝ) (ξ θ : CoordinateSpace n) : V →L[ℂ] W :=
  𝓕 (fun z ↦ φ z • a.coefficient (z + c, ξ - s • θ)) θ

/-- Unapplied definitional identity for `adjSlice`. -/
theorem adjSlice_def (φ : CoordinateSpace n → ℝ) (c : CoordinateSpace n)
    {m : ℝ} (a : Symbol n V W m) (s : ℝ) (ξ : CoordinateSpace n) :
    adjSlice φ c a s ξ = fun θ ↦ 𝓕 (fun z ↦ φ z • a.coefficient (z + c, ξ - s • θ)) θ := by
  rfl

/-- Pointwise evaluation formula for `adjSlice`. -/
@[simp]
theorem adjSlice_apply (φ : CoordinateSpace n → ℝ) (c : CoordinateSpace n)
    {m : ℝ} (a : Symbol n V W m) (s : ℝ) (ξ θ : CoordinateSpace n) :
    adjSlice φ c a s ξ θ = 𝓕 (fun z ↦ φ z • a.coefficient (z + c, ξ - s • θ)) θ := by
  rfl

/-- The oscillatory shift integral for a spatially localized cutoff symbol equals the Fourier
transform of `adjSlice φ c a s ξ` evaluated at `c - x`. -/
theorem integral_shiftIntegrand_cutoffSymbol_eq_fourier_adjSlice
    (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (c : CoordinateSpace n) {m : ℝ} (a : Symbol n V W m) (s : ℝ) (x ξ : CoordinateSpace n) :
    ∫ θ, (𝐞 ⟪θ, x⟫ : ℂ) •
        𝓕 (fun y ↦ (Symbol.cutoffSymbol φ hφ hφs c a).coefficient (y, ξ - s • θ)) θ =
      𝓕 (adjSlice φ c a s ξ) (c - x) := by
  rw [Real.fourier_eq]
  refine integral_congr_ae (.of_forall fun θ ↦ ?_)
  simp only [Symbol.fourier_cutoffSymbol_slice, adjSlice_apply, Circle.smul_def, smul_smul,
    ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
  congr 3
  rw [real_inner_comm θ c, inner_sub_right]
  ring

private lemma contDiff_adjSliceIntegrand
    (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (c : CoordinateSpace n) {m : ℝ} (a : Symbol n V W m) (s : ℝ) (ξ : CoordinateSpace n) :
    ContDiff ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n ↦
      (𝐞 (-⟪q.2, q.1⟫) : ℂ) • (φ q.2 • a.coefficient (q.2 + c, ξ - s • q.1))) := by
  have hchar : ContDiff ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n ↦
      (𝐞 (-⟪q.2, q.1⟫) : ℂ)) := by
    have heq : (fun q : CoordinateSpace n × CoordinateSpace n ↦ (𝐞 (-⟪q.2, q.1⟫) : ℂ)) =
        fun q ↦ Complex.exp (↑(2 * π * (-⟪q.2, q.1⟫)) * Complex.I) :=
      funext fun q ↦ Real.fourierChar_apply _
    rw [heq]
    exact Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp
        ((contDiff_const (c := (2 * π : ℝ))).mul
          (ContDiff.inner ℝ contDiff_snd contDiff_fst).neg)).mul contDiff_const)
  have hval : ContDiff ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n ↦
      φ q.2 • a.coefficient (q.2 + c, ξ - s • q.1)) :=
    (hφ.comp contDiff_snd).smul
      (a.contDiff_coefficient.comp
        ((contDiff_snd.add contDiff_const).prodMk
          (contDiff_const.sub (contDiff_fst.const_smul s))))
  exact hchar.smul hval

/-- The translated cutoff slice `adjSlice φ c a s ξ` is `C^∞`-smooth in `θ`. -/
theorem contDiff_adjSlice
    (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (c : CoordinateSpace n) {m : ℝ} (a : Symbol n V W m) (s : ℝ) (ξ : CoordinateSpace n) :
    ContDiff ℝ ∞ (adjSlice φ c a s ξ) := by
  have heq : adjSlice φ c a s ξ = fun θ ↦ ∫ z,
      (𝐞 (-⟪z, θ⟫) : ℂ) • (φ z • a.coefficient (z + c, ξ - s • θ)) := by
    funext θ
    rw [adjSlice_apply, Real.fourier_eq]
    simp only [Circle.smul_def]
  rw [heq]
  exact contDiff_integral_of_compact_support (K := tsupport φ)
    (F := fun q : CoordinateSpace n × CoordinateSpace n ↦
      (𝐞 (-⟪q.2, q.1⟫) : ℂ) • (φ q.2 • a.coefficient (q.2 + c, ξ - s • q.1)))
    hφs (contDiff_adjSliceIntegrand φ hφ c a s ξ) fun θ z hz ↦ by
      rw [image_eq_zero_of_notMem_tsupport hz, zero_smul, smul_zero]

private lemma coordinateDeriv_singleton_adjSlice
    (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (c : CoordinateSpace n) {m : ℝ} (a : Symbol n V W m) (s : ℝ) (ξ θ : CoordinateSpace n)
    (j : Fin n) :
    coordinateDeriv [j] (adjSlice φ c a s ξ) θ =
      (-(2 * π * Complex.I)) • adjSlice (fun z ↦ z j * φ z) c a s ξ θ +
        (-s) • adjSlice φ c (Symbol.frequencyDeriv j a) s ξ θ := by
  let F : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W := fun q ↦
    (𝐞 (-⟪q.2, q.1⟫) : ℂ) • (φ q.2 • a.coefficient (q.2 + c, ξ - s • q.1))
  have hF_cd : ContDiff ℝ ∞ F := contDiff_adjSliceIntegrand φ hφ c a s ξ
  have hKF : ∀ θ', ∀ z ∉ tsupport φ, F (θ', z) = 0 := fun θ' z hz ↦ by
    simp only [F, image_eq_zero_of_notMem_tsupport hz, zero_smul, smul_zero]
  have heq : adjSlice φ c a s ξ = fun θ' ↦ ∫ z, F (θ', z) :=
    funext fun θ' ↦ by rw [adjSlice_apply, Real.fourier_eq]; simp only [Circle.smul_def, F]
  have hderiv : HasFDerivAt (adjSlice φ c a s ξ)
      (∫ z, fderiv ℝ (fun θ' ↦ F (θ', z)) θ) θ := by
    rw [heq]
    exact hasFDerivAt_integral_of_compact_support hφs (hF_cd.of_le (by simp)) hKF θ
  have hF'_cd : ContDiff ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n ↦
      fderiv ℝ (fun θ' ↦ F (θ', q.2)) q.1) := by
    have hcomp : ContDiff ℝ ∞ (fun r : (CoordinateSpace n × CoordinateSpace n) ×
        CoordinateSpace n ↦ F (r.2, r.1.2)) :=
      hF_cd.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    exact ContDiff.fderiv (f := fun (q : CoordinateSpace n × CoordinateSpace n)
      (θ' : CoordinateSpace n) ↦ F (θ', q.2)) hcomp contDiff_fst (by simp)
  have hint_deriv : Integrable (fun z ↦ fderiv ℝ (fun θ' ↦ F (θ', z)) θ) := by
    refine (hF'_cd.continuous.comp
      (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact hφs fun z hz ↦ by
      by_contra hnot
      apply hz
      simp only [Function.comp_apply, id_eq]
      have h0 : (fun θ' ↦ F (θ', z)) = 0 := funext fun θ' ↦ hKF θ' z hnot
      rw [h0, fderiv_zero, Pi.zero_apply]
  have hpt (z : CoordinateSpace n) :
      fderiv ℝ (fun θ' ↦ F (θ', z)) θ (EuclideanSpace.single j 1) =
        (-(2 * π * Complex.I)) •
          ((𝐞 (-⟪z, θ⟫) : ℂ) • ((z j * φ z) • a.coefficient (z + c, ξ - s • θ))) +
        (-s) • ((𝐞 (-⟪z, θ⟫) : ℂ) •
          (φ z • (Symbol.frequencyDeriv j a).coefficient (z + c, ξ - s • θ))) := by
    let g1 : CoordinateSpace n → ℂ := fun θ' ↦ (𝐞 (-⟪z, θ'⟫) : ℂ)
    let g2 : CoordinateSpace n → V →L[ℂ] W := fun θ' ↦ φ z • a.coefficient (z + c, ξ - s • θ')
    have hexp_arg : HasFDerivAt
        (fun θ' : CoordinateSpace n ↦ ((2 * π * (-⟪z, θ'⟫) : ℝ) : ℂ) * Complex.I)
        (((2 * π : ℝ) • (-(innerSL ℝ z))).smulRight Complex.I) θ := by
      simpa only [Complex.real_smul, Pi.neg_apply, innerSL_apply_apply ℝ] using
        (((innerSL ℝ z).hasFDerivAt.neg).const_mul (2 * π)).smul_const Complex.I
    have hexp := ((Complex.hasDerivAt_exp
      (((2 * π * (-⟪z, θ⟫) : ℝ) : ℂ) * Complex.I)).hasFDerivAt.restrictScalars ℝ).comp
      θ hexp_arg
    rw [show (Complex.exp ∘ fun θ' : CoordinateSpace n ↦
        ((2 * π * (-⟪z, θ'⟫) : ℝ) : ℂ) * Complex.I) = g1 from
      funext fun θ' ↦ (Real.fourierChar_apply _).symm] at hexp
    have hg : HasFDerivAt (fun ζ ↦ a.coefficient (z + c, ζ))
        (fderiv ℝ (fun ζ ↦ a.coefficient (z + c, ζ)) (ξ - s • θ)) (ξ - s • θ) :=
      ((a.contDiff_coefficient.comp (contDiff_prodMk_right (z + c))).differentiable (by simp)
        _).hasFDerivAt
    have hl : HasFDerivAt (fun θ' : CoordinateSpace n ↦ ξ - s • θ')
        (-(s • ContinuousLinearMap.id ℝ (CoordinateSpace n))) θ := by
      simpa using ((hasFDerivAt_id θ).const_smul s).const_sub ξ
    have hg2 : HasFDerivAt g2
        (φ z • ((fderiv ℝ (fun ζ ↦ a.coefficient (z + c, ζ)) (ξ - s • θ)).comp
          (-(s • ContinuousLinearMap.id ℝ (CoordinateSpace n))))) θ :=
      (hg.comp θ hl).const_smul (φ z)
    rw [(hexp.fun_smul hg2).fderiv]
    simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.id_apply, ContinuousLinearMap.toSpanSingleton_apply,
      innerSL_apply_apply ℝ, EuclideanSpace.inner_single_right, conj_trivial, one_mul,
      map_neg, map_smul, smul_eq_mul, g1, g2]
    have hchar : Complex.exp (↑(2 * π * (-⟪z, θ⟫)) * Complex.I) = (𝐞 (-⟪z, θ⟫) : ℂ) :=
      (Real.fourierChar_apply _).symm
    have hfreq : (fderiv ℝ (fun ζ ↦ a.coefficient (z + c, ζ)) (ξ - s • θ))
        (EuclideanSpace.single j 1) =
        (Symbol.frequencyDeriv j a).coefficient (z + c, ξ - s • θ) := by
      rw [Symbol.coefficient_frequencyDeriv, coordinateDeriv_cons, coordinateDeriv_nil]
    rw [hchar, hfreq, add_comm]
    congr 1
    · simp only [← Complex.coe_smul (E := V →L[ℂ] W), smul_smul]
      congr 1; rw [Complex.real_smul]; push_cast; ring
    · simp only [← neg_smul, ← Complex.coe_smul (E := V →L[ℂ] W), smul_smul]
      congr 1; push_cast; ring
  have hchar_cont : Continuous (fun z : CoordinateSpace n ↦ (𝐞 (-⟪z, θ⟫) : ℂ)) :=
    (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg).subtypeVal
  have hint1 : Integrable (fun z ↦
      (-(2 * π * Complex.I)) •
        ((𝐞 (-⟪z, θ⟫) : ℂ) • ((z j * φ z) • a.coefficient (z + c, ξ - s • θ)))) := by
    refine ((hchar_cont.fun_smul
      ((((EuclideanSpace.proj j).continuous).fun_mul hφ.continuous).fun_smul
        (a.contDiff_coefficient.continuous.comp
          ((continuous_id.fun_add continuous_const).prodMk continuous_const)))).fun_const_smul
      (-(2 * π * Complex.I))).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact hφs fun z hz ↦ by
      by_contra hnot; exact hz (by simp [image_eq_zero_of_notMem_tsupport hnot])
  have hint2 : Integrable (fun z ↦
      (-s) • ((𝐞 (-⟪z, θ⟫) : ℂ) •
        (φ z • (Symbol.frequencyDeriv j a).coefficient (z + c, ξ - s • θ)))) := by
    refine ((hchar_cont.fun_smul
      (hφ.continuous.fun_smul
        ((Symbol.frequencyDeriv j a).contDiff_coefficient.continuous.comp
          ((continuous_id.fun_add continuous_const).prodMk continuous_const)))).fun_const_smul
      (-s)).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact hφs fun z hz ↦ by
      by_contra hnot; exact hz (by simp [image_eq_zero_of_notMem_tsupport hnot])
  rw [coordinateDeriv_cons, coordinateDeriv_nil, hderiv.fderiv,
    ContinuousLinearMap.integral_apply hint_deriv]
  simp_rw [hpt]
  rw [integral_add hint1 hint2, integral_smul, integral_smul]
  simp only [adjSlice_apply, Real.fourier_eq, Circle.smul_def]

/-- Quantitative uniform-in-`c`, `|s| ≤ R`, `ξ` rapid decay of `adjSlice` in `θ`. -/
private lemma exists_norm_adjSlice_le_quant
    (m : ℝ) (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    {R r : ℝ} (hR : 1 ≤ R) :
    ∃ (C : ℝ) (K₁ K₂ : ℕ), 0 ≤ C ∧
      ∀ {a : Symbol n V W m} (_ha : a.IsUniform) {Ma : ℝ}, 0 ≤ Ma →
        (∀ γ δ : List (Fin n), γ.length ≤ K₁ → δ.length ≤ K₂ →
          uniformSeminorm γ δ a ≤ Ma) →
        ∀ (c : CoordinateSpace n) (s : ℝ), |s| ≤ R →
          ∀ (ξ θ : CoordinateSpace n),
            ‖adjSlice φ c a s ξ θ‖ ≤
              (C * Ma) * (1 + ‖ξ‖ ^ 2) ^ (m / 2) * (1 + ‖θ‖) ^ (-r) := by
  let N : ℕ := ⌈r + |m|⌉₊
  obtain ⟨C₀, hC₀, hF⟩ :=
    exists_one_add_norm_pow_mul_norm_fourier_translated_le_quant (V := V) (W := W) m φ hφ hφs N
  refine ⟨C₀ * 2 ^ (|m| / 2) * R ^ |m|, N, 0, by positivity,
    fun {a} ha {Ma} hMa0 hMa c s hs ξ θ ↦ ?_⟩
  have h1 : (1 + ‖θ‖) ^ N * ‖adjSlice φ c a s ξ θ‖ ≤
      (C₀ * Ma) * (1 + ‖ξ - s • θ‖ ^ 2) ^ (m / 2) :=
    hF ha hMa0 (fun γ hγ ↦ hMa γ [] hγ (by simp)) c θ (ξ - s • θ)
  have hpeetre : (1 + ‖ξ - s • θ‖ ^ 2) ^ (m / 2) ≤
      2 ^ (|m| / 2) * (1 + ‖s • θ‖ ^ 2) ^ (|m| / 2) * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
    have hp := one_add_norm_sq_rpow_le_mul_sub m (ξ - s • θ) ξ
    rwa [sub_sub_cancel_left, norm_neg] at hp
  have hshift : (1 + ‖s • θ‖ ^ 2) ^ (|m| / 2) ≤ R ^ |m| * (1 + ‖θ‖ ^ 2) ^ (|m| / 2) := by
    have hsn : ‖s • θ‖ ≤ ‖R • θ‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (by linarith)]
      gcongr
    have hle : (1 + ‖s • θ‖ ^ 2) ^ (|m| / 2) ≤ (1 + ‖R • θ‖ ^ 2) ^ (|m| / 2) := by gcongr
    have hsc := one_add_norm_smul_sq_rpow_le hR |m| θ
    rw [abs_abs] at hsc
    exact hle.trans hsc
  have hbr : (1 + ‖θ‖ ^ 2) ^ (|m| / 2) ≤ (1 + ‖θ‖) ^ |m| :=
    one_add_norm_sq_rpow_le_one_add_norm_rpow θ (abs_nonneg m)
  have ht_pos : (0 : ℝ) < 1 + ‖θ‖ := by positivity
  have ht_ge1 : (1 : ℝ) ≤ 1 + ‖θ‖ := le_add_of_nonneg_right (norm_nonneg θ)
  have hpow : (1 + ‖θ‖) ^ |m| * ((1 + ‖θ‖) ^ N)⁻¹ ≤ (1 + ‖θ‖) ^ (-r) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos]
    refine Real.rpow_le_rpow_of_exponent_le ht_ge1 ?_
    have hceil : r + |m| ≤ (N : ℝ) := Nat.le_ceil _
    linarith
  have hpow_pos : (0 : ℝ) < (1 + ‖θ‖) ^ N := by positivity
  have hnorm : ‖adjSlice φ c a s ξ θ‖ ≤
      (C₀ * Ma) * (1 + ‖ξ - s • θ‖ ^ 2) ^ (m / 2) * ((1 + ‖θ‖) ^ N)⁻¹ := by
    rw [le_mul_inv_iff₀ hpow_pos, mul_comm]
    exact h1
  calc ‖adjSlice φ c a s ξ θ‖
      ≤ (C₀ * Ma) * (1 + ‖ξ - s • θ‖ ^ 2) ^ (m / 2) * ((1 + ‖θ‖) ^ N)⁻¹ := hnorm
    _ ≤ (C₀ * Ma) * (2 ^ (|m| / 2) * (R ^ |m| * (1 + ‖θ‖) ^ |m|) * (1 + ‖ξ‖ ^ 2) ^ (m / 2)) *
          ((1 + ‖θ‖) ^ N)⁻¹ := by
        gcongr
        refine hpeetre.trans ?_
        gcongr
        exact hshift.trans (by gcongr)
    _ = (C₀ * 2 ^ (|m| / 2) * R ^ |m| * Ma) * (1 + ‖ξ‖ ^ 2) ^ (m / 2) *
          ((1 + ‖θ‖) ^ |m| * ((1 + ‖θ‖) ^ N)⁻¹) := by ring
    _ ≤ (C₀ * 2 ^ (|m| / 2) * R ^ |m| * Ma) * (1 + ‖ξ‖ ^ 2) ^ (m / 2) * (1 + ‖θ‖) ^ (-r) := by
        gcongr

/-- Quantitative uniform rapid decay in `θ` for iterated coordinate derivatives of `adjSlice`. -/
theorem exists_norm_coordinateDeriv_adjSlice_le_quant (w : List (Fin n)) :
    ∀ (m : ℝ) (φ : CoordinateSpace n → ℝ) (_hφ : ContDiff ℝ ∞ φ) (_hφs : HasCompactSupport φ)
      {R r : ℝ} (_hR : 1 ≤ R),
      ∃ (C : ℝ) (K₁ K₂ : ℕ), 0 ≤ C ∧
        ∀ {a : Symbol n V W m} (_ha : a.IsUniform) {Ma : ℝ}, 0 ≤ Ma →
          (∀ γ δ : List (Fin n), γ.length ≤ K₁ → δ.length ≤ K₂ →
            uniformSeminorm γ δ a ≤ Ma) →
          ∀ (c : CoordinateSpace n) (s : ℝ), |s| ≤ R →
            ∀ (ξ θ : CoordinateSpace n),
              ‖coordinateDeriv w (adjSlice φ c a s ξ) θ‖ ≤
                (C * Ma) * (1 + ‖ξ‖ ^ 2) ^ (m / 2) * (1 + ‖θ‖) ^ (-r) := by
  refine List.reverseRecOn w ?_ ?_
  · intro m φ hφ hφs R r hR
    simpa only [coordinateDeriv_nil] using
      exists_norm_adjSlice_le_quant (V := V) (W := W) m φ hφ hφs hR (r := r)
  · intro w j ih m φ hφ hφs R r hR
    have hφj : ContDiff ℝ ∞ (fun z : CoordinateSpace n ↦ z j * φ z) :=
      ((EuclideanSpace.proj j).contDiff).mul hφ
    have hφjs : HasCompactSupport (fun z : CoordinateSpace n ↦ z j * φ z) :=
      HasCompactSupport.of_support_subset_isCompact hφs fun z hz ↦
        subset_tsupport _ fun h0 ↦ hz (by simp [h0])
    obtain ⟨C₁, K₁₁, K₂₁, hC₁0, hC₁⟩ := ih m (fun z ↦ z j * φ z) hφj hφjs hR (r := r)
    obtain ⟨C₂, K₁₂, K₂₂, hC₂0, hC₂⟩ := ih (m - 1) φ hφ hφs hR (r := r)
    refine ⟨(2 * π) * C₁ + R * C₂, max K₁₁ K₁₂, max K₂₁ (K₂₂ + 1), by positivity,
      fun {a} ha {Ma} hMa0 hMa c s hs ξ θ ↦ ?_⟩
    have hfun : coordinateDeriv [j] (adjSlice φ c a s ξ) =
        (-(2 * π * Complex.I)) • adjSlice (fun z ↦ z j * φ z) c a s ξ +
          (-s) • adjSlice φ c (Symbol.frequencyDeriv j a) s ξ :=
      funext fun θ' ↦ coordinateDeriv_singleton_adjSlice φ hφ hφs c a s ξ θ' j
    have h1_cd : ContDiff ℝ ∞
        ((-(2 * π * Complex.I)) • adjSlice (fun z ↦ z j * φ z) c a s ξ) := by
      simpa only [Pi.smul_def] using
        (contDiff_adjSlice (fun z ↦ z j * φ z) hφj hφjs c a s ξ).const_smul (-(2 * π * Complex.I))
    have h2_cd : ContDiff ℝ ∞
        ((-s) • adjSlice φ c (Symbol.frequencyDeriv j a) s ξ) := by
      simpa only [Pi.smul_def] using
        (contDiff_adjSlice φ hφ hφs c (Symbol.frequencyDeriv j a) s ξ).const_smul (-s)
    rw [coordinateDeriv_append, hfun,
      coordinateDeriv_add w (h1_cd.of_le (WithTop.coe_le_coe.2 le_top))
        (h2_cd.of_le (WithTop.coe_le_coe.2 le_top)),
      coordinateDeriv_const_smul, coordinateDeriv_const_smul]
    have hnormI : ‖-(2 * π * Complex.I)‖ = 2 * π := by
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg pi_pos.le, Complex.norm_I, mul_one]
    have hbr_le : (1 + ‖ξ‖ ^ 2) ^ ((m - 1) / 2) ≤ (1 + ‖ξ‖ ^ 2) ^ (m / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ξ‖]) (by linarith)
    have hMa1 : ∀ γ δ : List (Fin n), γ.length ≤ K₁₁ → δ.length ≤ K₂₁ →
        uniformSeminorm γ δ a ≤ Ma := fun γ δ hγ hδ ↦
      hMa γ δ (hγ.trans (le_max_left _ _)) (hδ.trans (le_max_left _ _))
    have hMa2 : ∀ γ δ : List (Fin n), γ.length ≤ K₁₂ → δ.length ≤ K₂₂ →
        uniformSeminorm γ δ (Symbol.frequencyDeriv j a) ≤ Ma := fun γ δ hγ hδ ↦ by
      rw [uniformSeminorm_frequencyDeriv]
      refine hMa γ (δ ++ [j]) (hγ.trans (le_max_right _ _)) ?_
      simp only [List.length_append, List.length_singleton]
      exact (Nat.add_le_add_right hδ 1).trans (le_max_right _ _)
    calc ‖(-(2 * π * Complex.I)) •
            coordinateDeriv w (adjSlice (fun z ↦ z j * φ z) c a s ξ) θ +
            (-s) • coordinateDeriv w (adjSlice φ c (Symbol.frequencyDeriv j a) s ξ) θ‖
        ≤ ‖(-(2 * π * Complex.I)) •
            coordinateDeriv w (adjSlice (fun z ↦ z j * φ z) c a s ξ) θ‖ +
          ‖(-s) • coordinateDeriv w (adjSlice φ c (Symbol.frequencyDeriv j a) s ξ) θ‖ :=
            norm_add_le _ _
      _ = (2 * π) * ‖coordinateDeriv w (adjSlice (fun z ↦ z j * φ z) c a s ξ) θ‖ +
            |s| * ‖coordinateDeriv w (adjSlice φ c (Symbol.frequencyDeriv j a) s ξ) θ‖ := by
            rw [norm_smul, norm_smul, hnormI, Real.norm_eq_abs, abs_neg]
      _ ≤ (2 * π) * ((C₁ * Ma) * (1 + ‖ξ‖ ^ 2) ^ (m / 2) * (1 + ‖θ‖) ^ (-r)) +
            R * ((C₂ * Ma) * (1 + ‖ξ‖ ^ 2) ^ ((m - 1) / 2) * (1 + ‖θ‖) ^ (-r)) := by
            gcongr
            · exact hC₁ ha hMa0 hMa1 c s hs ξ θ
            · exact hC₂ (ha.frequencyDeriv j) hMa0 hMa2 c s hs ξ θ
      _ ≤ (2 * π) * ((C₁ * Ma) * (1 + ‖ξ‖ ^ 2) ^ (m / 2) * (1 + ‖θ‖) ^ (-r)) +
            R * ((C₂ * Ma) * (1 + ‖ξ‖ ^ 2) ^ (m / 2) * (1 + ‖θ‖) ^ (-r)) := by
            gcongr
      _ = (((2 * π) * C₁ + R * C₂) * Ma) * (1 + ‖ξ‖ ^ 2) ^ (m / 2) * (1 + ‖θ‖) ^ (-r) := by
            ring

end QuantitativeAdjSlice

end PaperLib.PseudodifferentialHyperbolic
