module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.LatticeSymbol
public import PaperLib.Analysis.PseudodifferentialHyperbolic.TimeDependentSymbols
public import TauCeti.Analysis.Pseudodifferential.Composition.Classical

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# Quantitative Slice Estimates for Uniform Pseudodifferential Composition

This module develops the translated cutoff-slice machinery needed for quantitative bilinear
seminorm bounds on global uniform Kohn–Nirenberg composition symbols:

1. **Finite uniform-seminorm sums and uniformity closure**: `uniformSeminormSum`,
   `uniformSeminormSum_nonneg`, `uniformSeminorm_le_uniformSeminormSum`, and `isUniform_sub`.
2. **Translated composition slices**: `compSlice` expresses the shifted composition integral of
   `a` with a spatially localized piece `Symbol.cutoffSymbol φ hφ hφs c b` as a Fourier transform
   (`integral_sharpIntegrand_cutoffSymbol_eq_fourier_compSlice`), establishes smoothness
   (`contDiff_compSlice`), and proves quantitative polynomial decay bounds for all coordinate
   derivatives (`exists_norm_coordinateDeriv_compSlice_le`) with constants independent of the
   symbols and their seminorm bounds.
3. **Spatial derivative order bookkeeping**: `baseSpatialOrder` and `baseSpatialOrder_sub_one_le`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Filter Real FourierTransform Finset Metric Topology Set
open scoped ContDiff RealInnerProductSpace SchwartzMap

namespace PaperLib.PseudodifferentialHyperbolic

open TauCeti _root_.PseudodifferentialHyperbolic

section UniformSeminormHelpers

variable {n : ℕ} {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U]

/-- Finite sum of all global uniform seminorms of a symbol `a` up to spatial derivative order `K₁`
and frequency derivative order `K₂`. -/
def uniformSeminormSum {m : ℝ} (K₁ K₂ : ℕ) (a : Symbol n V W m) : ℝ :=
  ∑ p : Fin (K₁ + 1), ∑ u : Fin p → Fin n,
    ∑ q : Fin (K₂ + 1), ∑ v : Fin q → Fin n,
      uniformSeminorm (List.ofFn u) (List.ofFn v) a

/-- Defining formula for `uniformSeminormSum`. -/
theorem uniformSeminormSum_def {m : ℝ} (K₁ K₂ : ℕ) (a : Symbol n V W m) :
    uniformSeminormSum K₁ K₂ a =
      ∑ p : Fin (K₁ + 1), ∑ u : Fin p → Fin n,
        ∑ q : Fin (K₂ + 1), ∑ v : Fin q → Fin n,
          uniformSeminorm (List.ofFn u) (List.ofFn v) a := by
  rw [uniformSeminormSum]

/-- Every finite uniform-seminorm sum of a uniform symbol is nonnegative. -/
theorem uniformSeminormSum_nonneg {m : ℝ} (K₁ K₂ : ℕ) {a : Symbol n V W m}
    (ha : a.IsUniform) : 0 ≤ uniformSeminormSum K₁ K₂ a :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      uniformSeminorm_nonneg _ _ ha

/-- Any individual uniform seminorm of derivative orders at most `(K₁, K₂)` is bounded above by
`uniformSeminormSum K₁ K₂ a`. -/
theorem uniformSeminorm_le_uniformSeminormSum {m : ℝ} (K₁ K₂ : ℕ) {a : Symbol n V W m}
    (ha : a.IsUniform) {γ δ : List (Fin n)} (hγ : γ.length ≤ K₁) (hδ : δ.length ≤ K₂) :
    uniformSeminorm γ δ a ≤ uniformSeminormSum K₁ K₂ a := by
  let p : Fin (K₁ + 1) := ⟨γ.length, Nat.lt_succ_of_le hγ⟩
  let q : Fin (K₂ + 1) := ⟨δ.length, Nat.lt_succ_of_le hδ⟩
  let u : Fin p → Fin n := fun i ↦ γ.get i
  let v : Fin q → Fin n := fun j ↦ δ.get j
  have hγeq : List.ofFn u = γ := List.ofFn_get γ
  have hδeq : List.ofFn v = δ := List.ofFn_get δ
  rw [← hγeq, ← hδeq, uniformSeminormSum]
  refine le_trans ?_ (Finset.single_le_sum (f := fun p' : Fin (K₁ + 1) ↦
      ∑ u' : Fin p' → Fin n, ∑ q' : Fin (K₂ + 1), ∑ v' : Fin q' → Fin n,
        uniformSeminorm (List.ofFn u') (List.ofFn v') a)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ uniformSeminorm_nonneg _ _ ha) (Finset.mem_univ p))
  refine le_trans ?_ (Finset.single_le_sum (f := fun u' : Fin p → Fin n ↦
      ∑ q' : Fin (K₂ + 1), ∑ v' : Fin q' → Fin n,
        uniformSeminorm (List.ofFn u') (List.ofFn v') a)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        uniformSeminorm_nonneg _ _ ha) (Finset.mem_univ u))
  refine le_trans ?_ (Finset.single_le_sum (f := fun q' : Fin (K₂ + 1) ↦
      ∑ v' : Fin q' → Fin n, uniformSeminorm (List.ofFn u) (List.ofFn v') a)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ uniformSeminorm_nonneg _ _ ha) (Finset.mem_univ q))
  exact Finset.single_le_sum (fun _ _ ↦ uniformSeminorm_nonneg _ _ ha) (Finset.mem_univ v)

/-- Subtraction preserves global uniformity of symbols. -/
theorem isUniform_sub {m : ℝ} {a b : Symbol n V W m}
    (ha : a.IsUniform) (hb : b.IsUniform) : (a - b).IsUniform :=
  ha.sub hb

/-- Base spatial derivative order required on `b` for the `2n`-fold spatial decay bound. -/
def baseSpatialOrder (n : ℕ) (m' : ℝ) : ℕ :=
  ⌈(n : ℝ) + 1 + |m'|⌉₊ + 2 * n

/-- Defining formula for `baseSpatialOrder`. -/
theorem baseSpatialOrder_def (n : ℕ) (m' : ℝ) :
    baseSpatialOrder n m' = ⌈(n : ℝ) + 1 + |m'|⌉₊ + 2 * n := by
  rw [baseSpatialOrder]

private lemma ceil_add_abs_sub_one_le (r m' : ℝ) :
    ⌈r + |m' - 1|⌉₊ ≤ ⌈r + |m'|⌉₊ + 1 := by
  refine Nat.ceil_le.2 ?_
  have h1 : |m' - 1| ≤ |m'| + 1 := by
    have := abs_sub m' 1
    simpa using this
  have h2 : r + |m'| ≤ (⌈r + |m'|⌉₊ : ℝ) := Nat.le_ceil _
  push_cast
  linarith

/-- Lowering the symbol order `m'` by `1` increases `baseSpatialOrder n m'` by at most `1`. -/
theorem baseSpatialOrder_sub_one_le (n : ℕ) (m' : ℝ) :
    baseSpatialOrder n (m' - 1) ≤ baseSpatialOrder n m' + 1 := by
  simp only [baseSpatialOrder]
  have := ceil_add_abs_sub_one_le ((n : ℝ) + 1) m'
  omega

end UniformSeminormHelpers

section CompSliceEstimates

variable {n : ℕ} {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U]

private lemma coordinateDeriv_comp_add_const_aux {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] (φ : CoordinateSpace n → A) (c : CoordinateSpace n)
    (α : List (Fin n)) (x : CoordinateSpace n) :
    coordinateDeriv α (fun y ↦ φ (y + c)) x = coordinateDeriv α φ (x + c) := by
  simpa only [sub_neg_eq_add] using coordinateDeriv_comp_sub_const φ (-c) α x

/-- Quantitative version of translated cutoff-slice Fourier decay tracking linear dependence on
the spatial seminorm bound `Mb` of `b`. -/
private lemma exists_fourier_translated_le_quant
    (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (m : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {b : Symbol n V W m}, b.IsUniform → ∀ {Mb : ℝ}, 0 ≤ Mb →
        (∀ γ : List (Fin n), γ.length ≤ N → uniformSeminorm γ [] b ≤ Mb) →
        ∀ (c η ξ : CoordinateSpace n),
          (1 + ‖η‖) ^ N * ‖𝓕 (fun z ↦ φ z • b.coefficient (z + c, ξ)) η‖ ≤
            C * Mb * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
  obtain ⟨R, hR⟩ := hφs.isBounded.subset_closedBall 0
  set S : Set (CoordinateSpace n) := closedBall 0 R
  have hS' : volume S ≠ ⊤ := (isCompact_closedBall 0 R).measure_lt_top.ne
  obtain ⟨B, hB0, hB⟩ := hφs.exists_bound_iteratedFDeriv_of_contDiff
    (hφ.of_le (by exact_mod_cast le_top : (N : WithTop ℕ∞) ≤ ∞))
  let M : ℕ → ℝ := fun p ↦ ∑ _r : Fin p → Fin n,
    ∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ) * B *
      (Fintype.card (Fin (p - i) → Fin n) : ℝ)
  let C₀ : ℝ := ∑ p ∈ Finset.range (N + 1), M p
  have hM0 (p : ℕ) : 0 ≤ M p :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB0) (Nat.cast_nonneg _)
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun p _ ↦ hM0 p
  refine ⟨2 ^ N * (C₀ * volume.real S), by positivity, fun {b} hb {Mb} hMb0 hMb c η ξ ↦ ?_⟩
  set g : CoordinateSpace n → V →L[ℂ] W := fun z ↦ φ z • b.coefficient (z + c, ξ)
  have hg_cd : ContDiff ℝ N g :=
    (hφ.smul (b.contDiff_coefficient.comp ((contDiff_id.add contDiff_const).prodMk
      contDiff_const))).of_le (by exact_mod_cast le_top)
  have hgS : tsupport g ⊆ S := (tsupport_smul_subset_left _ _).trans hR
  have hbound : ∀ p ≤ N, ∀ z,
      ‖iteratedFDeriv ℝ p g z‖ ≤ (C₀ * Mb) * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
    intro p hp z
    have hp_le : ‖iteratedFDeriv ℝ p g z‖ ≤ M p * Mb * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
      refine (norm_iteratedFDeriv_le_sum_coordinateDeriv
        (hg_cd.of_le (by exact_mod_cast hp)) z).trans ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have hcd1 : ContDiff ℝ (List.ofFn r).length φ := hφ.of_le (by simp)
      have hcd2 : ContDiff ℝ (List.ofFn r).length (fun z ↦ b.coefficient (z + c, ξ)) :=
        (b.contDiff_coefficient.comp ((contDiff_id.add contDiff_const).prodMk
          contDiff_const)).of_le (by simp)
      refine (norm_coordinateDeriv_smul_le (List.ofFn r) hcd1 hcd2 z).trans ?_
      have hlen : (List.ofFn r).length = p := List.length_ofFn
      rw [Finset.sum_mul, Finset.sum_mul]
      have hstep : ∀ i ∈ Finset.range ((List.ofFn r).length + 1),
          ((List.ofFn r).length.choose i : ℝ) * ‖iteratedFDeriv ℝ i φ z‖ *
            ∑ w : Fin ((List.ofFn r).length - i) → Fin n,
              ‖coordinateDeriv (List.ofFn w) (fun z ↦ b.coefficient (z + c, ξ)) z‖ ≤
          ((List.ofFn r).length.choose i : ℝ) * B *
            (Fintype.card (Fin ((List.ofFn r).length - i) → Fin n) : ℝ) * Mb *
              (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
        intro i hi
        have hi' : i ≤ p := by
          have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          omega
        have hBi : ‖iteratedFDeriv ℝ i φ z‖ ≤ B := hB i (hi'.trans hp) z
        have hsumw : ∑ w : Fin ((List.ofFn r).length - i) → Fin n,
              ‖coordinateDeriv (List.ofFn w) (fun z ↦ b.coefficient (z + c, ξ)) z‖ ≤
            (Fintype.card (Fin ((List.ofFn r).length - i) → Fin n) : ℝ) *
              (Mb * (1 + ‖ξ‖ ^ 2) ^ (m / 2)) := by
          calc ∑ w : Fin ((List.ofFn r).length - i) → Fin n,
                ‖coordinateDeriv (List.ofFn w) (fun z ↦ b.coefficient (z + c, ξ)) z‖
              ≤ ∑ _w : Fin ((List.ofFn r).length - i) → Fin n,
                  (Mb * (1 + ‖ξ‖ ^ 2) ^ (m / 2)) := by
                refine Finset.sum_le_sum fun w _ ↦ ?_
                rw [coordinateDeriv_comp_add_const_aux (fun y ↦ b.coefficient (y, ξ)) c
                  (List.ofFn w) z]
                have hlenw : (List.ofFn w).length ≤ N := by
                  rw [List.length_ofFn, hlen]
                  omega
                have h1 := le_uniformSeminorm (List.ofFn w) [] hb (z + c) ξ
                have h2 := hMb (List.ofFn w) hlenw
                simp only [mixedDeriv_def, coordinateDeriv_nil, List.length_nil,
                  CharP.cast_eq_zero, sub_zero] at h1
                exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
            _ = (Fintype.card (Fin ((List.ofFn r).length - i) → Fin n) : ℝ) *
                  (Mb * (1 + ‖ξ‖ ^ 2) ^ (m / 2)) := by
                simp
        calc ((List.ofFn r).length.choose i : ℝ) * ‖iteratedFDeriv ℝ i φ z‖ *
              ∑ w : Fin ((List.ofFn r).length - i) → Fin n,
                ‖coordinateDeriv (List.ofFn w) (fun z ↦ b.coefficient (z + c, ξ)) z‖
            ≤ ((List.ofFn r).length.choose i : ℝ) * B *
                ((Fintype.card (Fin ((List.ofFn r).length - i) → Fin n) : ℝ) *
                  (Mb * (1 + ‖ξ‖ ^ 2) ^ (m / 2))) := by
              gcongr
          _ = ((List.ofFn r).length.choose i : ℝ) * B *
                (Fintype.card (Fin ((List.ofFn r).length - i) → Fin n) : ℝ) * Mb *
                (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by ring
      have hsum_le := Finset.sum_le_sum hstep
      revert hsum_le
      rw [hlen]
      exact id
    refine hp_le.trans ?_
    gcongr
    exact Finset.single_le_sum (fun q _ ↦ hM0 q) (Finset.mem_range_succ_iff.2 hp)
  have hF := one_add_norm_pow_mul_norm_fourier_le_of_tsupport_subset hg_cd hS' hgS hbound η
  refine hF.trans_eq ?_
  ring

/-- The `η`-slice `a(x, ξ + sη) ∘ 𝓕 (z ↦ φ z • b(z + c, ξ)) η` associated with a cutoff
localized composition integral. -/
def compSlice {m' m : ℝ} (φ : CoordinateSpace n → ℝ) (c : CoordinateSpace n)
    (a : Symbol n W U m') (b : Symbol n V W m) (s : ℝ) (x ξ η : CoordinateSpace n) :
    V →L[ℂ] U :=
  (a.coefficient (x, ξ + s • η)).comp (𝓕 (fun z ↦ φ z • b.coefficient (z + c, ξ)) η)

/-- Pointwise evaluation formula for `compSlice`. -/
@[simp]
theorem compSlice_apply {m' m : ℝ} (φ : CoordinateSpace n → ℝ) (c : CoordinateSpace n)
    (a : Symbol n W U m') (b : Symbol n V W m) (s : ℝ) (x ξ η : CoordinateSpace n) :
    compSlice φ c a b s x ξ η =
      (a.coefficient (x, ξ + s • η)).comp (𝓕 (fun z ↦ φ z • b.coefficient (z + c, ξ)) η) := by
  rw [compSlice]

/-- The shifted composition integral for `Symbol.cutoffSymbol φ hφ hφs c b` equals the Fourier
transform of `compSlice φ c a b s x ξ` evaluated at `c - x`. -/
theorem integral_sharpIntegrand_cutoffSymbol_eq_fourier_compSlice {m' m : ℝ}
    (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (c : CoordinateSpace n) (a : Symbol n W U m') (b : Symbol n V W m)
    (s : ℝ) (x ξ : CoordinateSpace n) :
    ∫ η, Symbol.sharpIntegrand a (Symbol.cutoffSymbol φ hφ hφs c b) s (x, ξ) η =
      𝓕 (compSlice φ c a b s x ξ) (c - x) := by
  rw [Real.fourier_eq]
  refine integral_congr_ae (.of_forall fun η ↦ ?_)
  simp only [Symbol.sharpIntegrand_apply, Symbol.fourier_cutoffSymbol_slice, compSlice_apply,
    ContinuousLinearMap.comp_smul, Circle.smul_def, smul_smul, ← Circle.coe_mul,
    ← AddChar.map_add_eq_mul]
  congr 3
  rw [real_inner_comm η c, inner_sub_right]
  ring

private lemma contDiff_fourier_translated {m : ℝ}
    (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (c : CoordinateSpace n) (b : Symbol n V W m) (ξ : CoordinateSpace n) :
    ContDiff ℝ ∞ fun η ↦ 𝓕 (fun z ↦ φ z • b.coefficient (z + c, ξ)) η := by
  have heq : (fun η ↦ 𝓕 (fun z ↦ φ z • b.coefficient (z + c, ξ)) η) =
      fun η ↦ ∫ z, (𝐞 (-⟪z, η⟫) : ℂ) • (φ z • b.coefficient (z + c, ξ)) := by
    funext η
    rw [Real.fourier_eq]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp [Circle.smul_def]
  rw [heq]
  have hchar : ContDiff ℝ ∞ fun q : CoordinateSpace n × CoordinateSpace n ↦
      (𝐞 (-⟪q.2, q.1⟫) : ℂ) := by
    have h1 : (fun q : CoordinateSpace n × CoordinateSpace n ↦ (𝐞 (-⟪q.2, q.1⟫) : ℂ)) =
        fun q ↦ Complex.exp (↑(2 * π * (-⟪q.2, q.1⟫)) * Complex.I) :=
      funext fun q ↦ Real.fourierChar_apply _
    rw [h1]
    exact Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp
        ((contDiff_const (c := (2 * π : ℝ))).mul
          (ContDiff.inner ℝ contDiff_snd contDiff_fst).neg)).mul contDiff_const)
  refine contDiff_integral_of_compact_support (K := tsupport φ)
    (F := fun q : CoordinateSpace n × CoordinateSpace n ↦
      (𝐞 (-⟪q.2, q.1⟫) : ℂ) • (φ q.2 • b.coefficient (q.2 + c, ξ)))
    hφs ?_ fun η z hz ↦ ?_
  · exact hchar.smul ((hφ.comp contDiff_snd).smul
      (b.contDiff_coefficient.comp ((contDiff_snd.add contDiff_const).prodMk contDiff_const)))
  · rw [image_eq_zero_of_notMem_tsupport hz, zero_smul, smul_zero]

/-- For a smooth compactly supported cutoff `φ`, the slice `η ↦ compSlice φ c a b s x ξ η` is
smooth. -/
theorem contDiff_compSlice {m' m : ℝ}
    (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (c : CoordinateSpace n) (a : Symbol n W U m') (b : Symbol n V W m)
    (s : ℝ) (x ξ : CoordinateSpace n) :
    ContDiff ℝ ∞ (compSlice φ c a b s x ξ) := by
  let Φ : (W →L[ℂ] U) →L[ℝ] (V →L[ℂ] W) →L[ℝ] (V →L[ℂ] U) :=
    (ContinuousLinearMap.compL ℂ V W U).bilinearRestrictScalars ℝ ℝ
  have h1 : ContDiff ℝ ∞ fun η ↦ a.coefficient (x, ξ + s • η) :=
    a.contDiff_coefficient.comp
      (contDiff_const.prodMk (contDiff_const.add (contDiff_id.const_smul s)))
  have h2 : ContDiff ℝ ∞ fun η ↦ 𝓕 (fun z ↦ φ z • b.coefficient (z + c, ξ)) η :=
    contDiff_fourier_translated φ hφ hφs c b ξ
  exact (Φ.contDiff.comp h1).clm_apply h2

private lemma coordinateDeriv_singleton_compSlice {m' m : ℝ}
    (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (c : CoordinateSpace n) (a : Symbol n W U m') (b : Symbol n V W m)
    (s : ℝ) (x ξ η : CoordinateSpace n) (j : Fin n) :
    coordinateDeriv [j] (compSlice φ c a b s x ξ) η =
      s • compSlice φ c (Symbol.frequencyDeriv j a) b s x ξ η +
        (-(2 * π * Complex.I)) • compSlice (fun z ↦ z j * φ z) c a b s x ξ η := by
  let Φ : (W →L[ℂ] U) →L[ℝ] (V →L[ℂ] W) →L[ℝ] (V →L[ℂ] U) :=
    (ContinuousLinearMap.compL ℂ V W U).bilinearRestrictScalars ℝ ℝ
  let f1 : CoordinateSpace n → W →L[ℂ] U := fun η' ↦ a.coefficient (x, ξ + s • η')
  let f2 : CoordinateSpace n → V →L[ℂ] W :=
    fun η' ↦ 𝓕 (fun z ↦ φ z • b.coefficient (z + c, ξ)) η'
  have hf1_cd : ContDiff ℝ ∞ f1 :=
    a.contDiff_coefficient.comp
      (contDiff_const.prodMk (contDiff_const.add (contDiff_id.const_smul s)))
  have hf2_cd : ContDiff ℝ ∞ f2 := contDiff_fourier_translated φ hφ hφs c b ξ
  have h1 : HasFDerivAt f1 (fderiv ℝ f1 η) η := (hf1_cd.differentiable (by simp) η).hasFDerivAt
  have h2 : HasFDerivAt f2 (fderiv ℝ f2 η) η := (hf2_cd.differentiable (by simp) η).hasFDerivAt
  have hcomp : HasFDerivAt (compSlice φ c a b s x ξ) _ η := (Φ.hasFDerivAt.comp η h1).clm_apply h2
  have hd1 : fderiv ℝ f1 η (EuclideanSpace.single j 1) =
      s • (Symbol.frequencyDeriv j a).coefficient (x, ξ + s • η) := by
    have hg : HasFDerivAt (fun ζ ↦ a.coefficient (x, ζ))
        (fderiv ℝ (fun ζ ↦ a.coefficient (x, ζ)) (ξ + s • η)) (ξ + s • η) :=
      ((a.contDiff_coefficient.comp (contDiff_prodMk_right x)).differentiable (by simp)
        _).hasFDerivAt
    have hl : HasFDerivAt (fun η' : CoordinateSpace n ↦ ξ + s • η')
        (s • ContinuousLinearMap.id ℝ (CoordinateSpace n)) η := by
      simpa using ((hasFDerivAt_id η).const_smul s).const_add ξ
    have hcomp1 : HasFDerivAt f1
        ((fderiv ℝ (fun ζ ↦ a.coefficient (x, ζ)) (ξ + s • η)).comp
          (s • ContinuousLinearMap.id ℝ (CoordinateSpace n))) η :=
      by simpa only [Function.comp_def] using hg.comp η hl
    rw [hcomp1.fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      map_smul, Symbol.coefficient_frequencyDeriv, coordinateDeriv_cons, coordinateDeriv_nil]
  have hd2 : fderiv ℝ f2 η (EuclideanSpace.single j 1) =
      (-(2 * π * Complex.I)) • 𝓕 (fun z ↦ (z j * φ z) • b.coefficient (z + c, ξ)) η := by
    rw [← coordinateDeriv_nil (f := f2), ← coordinateDeriv_cons]
    exact Symbol.coordinateDeriv_fourier_translated φ hφ hφs c b ξ η j
  rw [coordinateDeriv_cons, coordinateDeriv_nil, hcomp.fderiv]
  simp only [add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    Function.comp_apply, hd1, hd2, Φ, f1, f2,
    ContinuousLinearMap.bilinearRestrictScalars_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
    compSlice_apply]
  rw [add_comm]

private lemma exists_norm_compSlice_le_quant
    (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (m' m : ℝ) {R r : ℝ} (hR : 1 ≤ R) (_hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : Symbol n W U m'}, a.IsUniform → ∀ {b : Symbol n V W m}, b.IsUniform →
        ∀ {Ma Mb : ℝ}, 0 ≤ Ma → 0 ≤ Mb →
        uniformSeminorm [] [] a ≤ Ma →
        (∀ γ : List (Fin n), γ.length ≤ ⌈r + |m'|⌉₊ → uniformSeminorm γ [] b ≤ Mb) →
        ∀ (c : CoordinateSpace n) (s : ℝ), |s| ≤ R →
          ∀ (x ξ η : CoordinateSpace n),
            ‖compSlice φ c a b s x ξ η‖ ≤
              C * Ma * Mb * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) * (1 + ‖η‖) ^ (-r) := by
  let N : ℕ := ⌈r + |m'|⌉₊
  obtain ⟨Cb, hCb0, hCb⟩ := exists_fourier_translated_le_quant (V := V) (W := W) φ hφ hφs m N
  refine ⟨2 ^ (|m'| / 2) * R ^ |m'| * Cb, by positivity,
    fun {a} ha {b} hb {Ma Mb} hMa0 hMb0 hMa hMb c s hs x ξ η ↦ ?_⟩
  have ha_le : ‖a.coefficient (x, ξ + s • η)‖ ≤
      Ma * 2 ^ (|m'| / 2) * R ^ |m'| * (1 + ‖ξ‖ ^ 2) ^ (m' / 2) * (1 + ‖η‖) ^ |m'| := by
    have h1 : ‖a.coefficient (x, ξ + s • η)‖ ≤ Ma * (1 + ‖ξ + s • η‖ ^ 2) ^ (m' / 2) := by
      have h0 := le_uniformSeminorm [] [] ha x (ξ + s • η)
      simp only [mixedDeriv_nil_nil, List.length_nil, CharP.cast_eq_zero, sub_zero] at h0
      exact h0.trans (mul_le_mul_of_nonneg_right hMa (by positivity))
    have h2 : (1 + ‖ξ + s • η‖ ^ 2) ^ (m' / 2) ≤
        2 ^ (|m'| / 2) * (1 + ‖ξ‖ ^ 2) ^ (m' / 2) * (1 + ‖s • η‖ ^ 2) ^ (|m'| / 2) :=
      one_add_norm_add_sq_rpow_le_mul m' ξ (s • η)
    have h3 : (1 + ‖s • η‖ ^ 2) ^ (|m'| / 2) ≤ R ^ |m'| * (1 + ‖η‖ ^ 2) ^ (|m'| / 2) := by
      have hsn : ‖s • η‖ ≤ ‖R • η‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (zero_le_one.trans hR)]
        gcongr
      refine (Real.rpow_le_rpow (by positivity)
        (show 1 + ‖s • η‖ ^ 2 ≤ 1 + ‖R • η‖ ^ 2 by gcongr) (by positivity)).trans ?_
      simpa only [abs_abs] using one_add_norm_smul_sq_rpow_le hR |m'| η
    have h4 : (1 + ‖η‖ ^ 2) ^ (|m'| / 2) ≤ (1 + ‖η‖) ^ |m'| :=
      one_add_norm_sq_rpow_le_one_add_norm_rpow η (abs_nonneg m')
    calc ‖a.coefficient (x, ξ + s • η)‖
        ≤ Ma * (1 + ‖ξ + s • η‖ ^ 2) ^ (m' / 2) := h1
      _ ≤ Ma * (2 ^ (|m'| / 2) * (1 + ‖ξ‖ ^ 2) ^ (m' / 2) *
            (R ^ |m'| * (1 + ‖η‖) ^ |m'|)) := by
          gcongr
          exact h2.trans (by gcongr; exact h3.trans (by gcongr))
      _ = Ma * 2 ^ (|m'| / 2) * R ^ |m'| * (1 + ‖ξ‖ ^ 2) ^ (m' / 2) * (1 + ‖η‖) ^ |m'| := by
          ring
  have hb_le : ‖𝓕 (fun z ↦ φ z • b.coefficient (z + c, ξ)) η‖ ≤
      Cb * Mb * (1 + ‖ξ‖ ^ 2) ^ (m / 2) * (1 + ‖η‖) ^ (-(r + |m'|)) := by
    have hpos : (0 : ℝ) < 1 + ‖η‖ := by positivity
    have hge1 : (1 : ℝ) ≤ 1 + ‖η‖ := by linarith [norm_nonneg η]
    have hN : r + |m'| ≤ (N : ℝ) := Nat.le_ceil _
    have hpow : (1 + ‖η‖) ^ (r + |m'|) ≤ (1 + ‖η‖) ^ N := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hge1 hN
    have h1 := hCb hb hMb0 hMb c η ξ
    have h2 : (1 + ‖η‖) ^ (r + |m'|) * ‖𝓕 (fun z ↦ φ z • b.coefficient (z + c, ξ)) η‖ ≤
        Cb * Mb * (1 + ‖ξ‖ ^ 2) ^ (m / 2) :=
      (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans h1
    rw [Real.rpow_neg hpos.le, le_mul_inv_iff₀ (Real.rpow_pos_of_pos hpos _), mul_comm]
    exact h2
  have hξ : (1 + ‖ξ‖ ^ 2) ^ (m' / 2) * (1 + ‖ξ‖ ^ 2) ^ (m / 2) =
      (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) := by
    rw [← Real.rpow_add (by positivity)]
    ring_nf
  have hη : (1 + ‖η‖) ^ |m'| * (1 + ‖η‖) ^ (-(r + |m'|)) = (1 + ‖η‖) ^ (-r) := by
    rw [← Real.rpow_add (by positivity)]
    ring_nf
  calc ‖compSlice φ c a b s x ξ η‖
      ≤ ‖a.coefficient (x, ξ + s • η)‖ * ‖𝓕 (fun z ↦ φ z • b.coefficient (z + c, ξ)) η‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (Ma * 2 ^ (|m'| / 2) * R ^ |m'| * (1 + ‖ξ‖ ^ 2) ^ (m' / 2) * (1 + ‖η‖) ^ |m'|) *
          (Cb * Mb * (1 + ‖ξ‖ ^ 2) ^ (m / 2) * (1 + ‖η‖) ^ (-(r + |m'|))) := by
        gcongr
    _ = (2 ^ (|m'| / 2) * R ^ |m'| * Cb) * Ma * Mb *
          ((1 + ‖ξ‖ ^ 2) ^ (m' / 2) * (1 + ‖ξ‖ ^ 2) ^ (m / 2)) *
          ((1 + ‖η‖) ^ |m'| * (1 + ‖η‖) ^ (-(r + |m'|))) := by ring
    _ = _ := by rw [hξ, hη]

/-- Quantitative polynomial decay estimate for coordinate derivatives of `compSlice`, with a
constant independent of `a, b, Ma, Mb, c, s, x, ξ, η`. -/
theorem exists_norm_coordinateDeriv_compSlice_le (α : List (Fin n)) :
    ∀ (m m' : ℝ) (φ : CoordinateSpace n → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ {R r : ℝ}, 1 ≤ R → 0 ≤ r →
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ {a : Symbol n W U m'}, a.IsUniform → ∀ {b : Symbol n V W m}, b.IsUniform →
            ∀ {Ma Mb : ℝ}, 0 ≤ Ma → 0 ≤ Mb →
            (∀ δ : List (Fin n), δ.length ≤ α.length → uniformSeminorm [] δ a ≤ Ma) →
            (∀ γ : List (Fin n), γ.length ≤ ⌈r + |m'|⌉₊ + α.length →
              uniformSeminorm γ [] b ≤ Mb) →
            ∀ (c : CoordinateSpace n) (s : ℝ), |s| ≤ R →
              ∀ (x ξ η : CoordinateSpace n),
                ‖coordinateDeriv α (compSlice φ c a b s x ξ) η‖ ≤
                  C * Ma * Mb * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) * (1 + ‖η‖) ^ (-r) := by
  refine List.reverseRecOn α ?_ ?_
  · intro m m' φ hφ hφs R r hR hr
    obtain ⟨C, hC0, hC⟩ :=
      exists_norm_compSlice_le_quant (V := V) (W := W) (U := U) φ hφ hφs m' m hR hr
    refine ⟨C, hC0, fun {a} ha {b} hb {Ma Mb} hMa0 hMb0 hMa hMb c s hs x ξ η ↦ ?_⟩
    simpa [coordinateDeriv_nil] using
      hC ha hb hMa0 hMb0 (hMa [] le_rfl) (fun γ hγ ↦ hMb γ (by simpa using hγ)) c s hs x ξ η
  · intro ws j ih m m' φ hφ hφs R r hR hr
    have hψ_cd : ContDiff ℝ ∞ fun z : CoordinateSpace n ↦ z j * φ z :=
      (EuclideanSpace.proj j).contDiff.mul hφ
    have hψ_supp : HasCompactSupport fun z : CoordinateSpace n ↦ z j * φ z := hφs.mul_left
    obtain ⟨C₁, hC₁0, hC₁⟩ := ih m (m' - 1) φ hφ hφs hR hr
    obtain ⟨C₂, hC₂0, hC₂⟩ := ih m m' (fun z ↦ z j * φ z) hψ_cd hψ_supp hR hr
    refine ⟨R * C₁ + (2 * π) * C₂, by positivity,
      fun {a} ha {b} hb {Ma Mb} hMa0 hMb0 hMa hMb c s hs x ξ η ↦ ?_⟩
    have hfun : coordinateDeriv [j] (compSlice φ c a b s x ξ) =
        s • compSlice φ c (Symbol.frequencyDeriv j a) b s x ξ +
          (-(2 * π * Complex.I)) • compSlice (fun z ↦ z j * φ z) c a b s x ξ := by
      funext η'
      exact coordinateDeriv_singleton_compSlice φ hφ hφs c a b s x ξ η' j
    have hcd1 : ContDiff ℝ ws.length (s • compSlice φ c (Symbol.frequencyDeriv j a) b s x ξ) :=
      ((contDiff_compSlice φ hφ hφs c (Symbol.frequencyDeriv j a) b s x ξ).const_smul s).of_le
        (by exact_mod_cast le_top)
    have hcd2 : ContDiff ℝ ws.length
        ((-(2 * π * Complex.I)) • compSlice (fun z ↦ z j * φ z) c a b s x ξ) :=
      ((contDiff_compSlice (fun z ↦ z j * φ z) hψ_cd hψ_supp c a b s x ξ).const_smul
        (-(2 * π * Complex.I))).of_le (by exact_mod_cast le_top)
    rw [coordinateDeriv_append, hfun, coordinateDeriv_add ws hcd1 hcd2, Pi.add_apply,
      coordinateDeriv_const_smul, coordinateDeriv_const_smul, Pi.smul_apply, Pi.smul_apply]
    have hord : (1 + ‖ξ‖ ^ 2) ^ ((m' - 1 + m) / 2) ≤ (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) :=
      rpow_weight_le_rpow_weight ξ (by linarith)
    have hnormI : ‖-(2 * π * Complex.I)‖ = 2 * π := by
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hMa1 : ∀ δ : List (Fin n), δ.length ≤ ws.length →
        uniformSeminorm [] δ (Symbol.frequencyDeriv j a) ≤ Ma := fun δ hδ ↦ by
      rw [uniformSeminorm_frequencyDeriv]
      exact hMa (δ ++ [j]) (by simp only [List.length_append, List.length_singleton]; omega)
    have hMb1 : ∀ γ : List (Fin n), γ.length ≤ ⌈r + |m' - 1|⌉₊ + ws.length →
        uniformSeminorm γ [] b ≤ Mb := fun γ hγ ↦ by
      have hceil := ceil_add_abs_sub_one_le r m'
      exact hMb γ (by simp only [List.length_append, List.length_singleton]; omega)
    have hMa2 : ∀ δ : List (Fin n), δ.length ≤ ws.length → uniformSeminorm [] δ a ≤ Ma :=
      fun δ hδ ↦ hMa δ (by simp only [List.length_append, List.length_singleton]; omega)
    have hMb2 : ∀ γ : List (Fin n), γ.length ≤ ⌈r + |m'|⌉₊ + ws.length →
        uniformSeminorm γ [] b ≤ Mb :=
      fun γ hγ ↦ hMb γ (by simp only [List.length_append, List.length_singleton]; omega)
    have hterm1 :
        ‖s • coordinateDeriv ws (compSlice φ c (Symbol.frequencyDeriv j a) b s x ξ) η‖ ≤
          R * C₁ * Ma * Mb * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) * (1 + ‖η‖) ^ (-r) := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |s| * ‖coordinateDeriv ws (compSlice φ c (Symbol.frequencyDeriv j a) b s x ξ) η‖
          ≤ R * (C₁ * Ma * Mb * (1 + ‖ξ‖ ^ 2) ^ ((m' - 1 + m) / 2) * (1 + ‖η‖) ^ (-r)) := by
            gcongr
            exact hC₁ (ha.frequencyDeriv j) hb hMa0 hMb0 hMa1 hMb1 c s hs x ξ η
        _ ≤ R * (C₁ * Ma * Mb * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) * (1 + ‖η‖) ^ (-r)) := by gcongr
        _ = R * C₁ * Ma * Mb * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) * (1 + ‖η‖) ^ (-r) := by ring
    have hterm2 :
        ‖(-(2 * π * Complex.I)) •
            coordinateDeriv ws (compSlice (fun z ↦ z j * φ z) c a b s x ξ) η‖ ≤
          (2 * π) * C₂ * Ma * Mb * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) * (1 + ‖η‖) ^ (-r) := by
      rw [norm_smul, hnormI]
      calc (2 * π) * ‖coordinateDeriv ws (compSlice (fun z ↦ z j * φ z) c a b s x ξ) η‖
          ≤ (2 * π) * (C₂ * Ma * Mb * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) * (1 + ‖η‖) ^ (-r)) := by
            gcongr
            exact hC₂ ha hb hMa0 hMb0 hMa2 hMb2 c s hs x ξ η
        _ = (2 * π) * C₂ * Ma * Mb * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) * (1 + ‖η‖) ^ (-r) := by
            ring
    calc ‖s • coordinateDeriv ws (compSlice φ c (Symbol.frequencyDeriv j a) b s x ξ) η +
            (-(2 * π * Complex.I)) •
              coordinateDeriv ws (compSlice (fun z ↦ z j * φ z) c a b s x ξ) η‖
        ≤ ‖s • coordinateDeriv ws (compSlice φ c (Symbol.frequencyDeriv j a) b s x ξ) η‖ +
            ‖(-(2 * π * Complex.I)) •
              coordinateDeriv ws (compSlice (fun z ↦ z j * φ z) c a b s x ξ) η‖ :=
          norm_add_le _ _
      _ ≤ R * C₁ * Ma * Mb * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) * (1 + ‖η‖) ^ (-r) +
            (2 * π) * C₂ * Ma * Mb * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) * (1 + ‖η‖) ^ (-r) :=
          add_le_add hterm1 hterm2
      _ = (R * C₁ + (2 * π) * C₂) * Ma * Mb *
            (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) * (1 + ‖η‖) ^ (-r) := by ring

end CompSliceEstimates

end PaperLib.PseudodifferentialHyperbolic
