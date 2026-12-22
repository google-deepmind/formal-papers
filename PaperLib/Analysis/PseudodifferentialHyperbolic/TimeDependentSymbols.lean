module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.KohnNirenbergCalculus
public import PaperLib.Analysis.PseudodifferentialHyperbolic.SobolevOperators
public import TauCeti.Analysis.Pseudodifferential.Frequency.Multiplier
public import TauCeti.Analysis.Pseudodifferential.Symbol.Topology

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv

/-!
# Time-Dependent Uniform Symbols, Frequency-Only Sobolev Calculus, and Smooth Sobolev Spaces

This module extends the global uniform Kohn–Nirenberg calculus on `CoordinateSpace n` (`ℝⁿ`) with
time-dependent uniform symbol families `C(S, S^m)` and `C^1(S, S^m)`, canonical Sobolev mappings
`PseudodifferentialHyperbolic.sobolevMap`, the Japanese bracket operator `⟨D_x⟩^r`, and the smooth
Sobolev intersection `H^∞(ℝⁿ, V)` with smooth `C^∞` embedding.

## Main declarations

- `PseudodifferentialHyperbolic.sobolevMap`: canonical continuous linear extension
  `H^s(ℝⁿ, V) →L[ℂ] H^{s - m}(ℝⁿ, V)` of a uniform symbol `a ∈ S^m_{\mathrm{unif}}`, with
  `IsSobolevExtension`, additivity, scalar homogeneity, exact right composition with
  `x`-independent symbols, and an explicit Plancherel operator-norm bound.
- `PseudodifferentialHyperbolic.japaneseBracket`,
  `PseudodifferentialHyperbolic.japaneseBracketCLM`: the order-`r` symbol
  `⟨ξ⟩^r = (1 + ‖ξ‖²)^{r/2} I` and its invertible Sobolev operator `⟨D_x⟩^r : H^s → H^{s - r}`.
- `PseudodifferentialHyperbolic.IsSpatialConst`, `PseudodifferentialHyperbolic.uniformSeminorm`,
  `PseudodifferentialHyperbolic.ContinuousOnUniform`,
  `PseudodifferentialHyperbolic.HasTimeDerivWithinUniform`: global uniform seminorms and
  continuous/differentiable parameter families on `S ⊆ ℝ`, with algebraic/composition closure
  and operator-norm continuity and differentiability of `t ↦ sobolevMap s (a t)`.
- `PseudodifferentialHyperbolic.MemSmoothSobolev`: `H^∞(ℝⁿ, V)` predicate (`∀ s, MemSobolev s 2`)
  with smooth `C^∞(ℝⁿ, V)` representation `MemSmoothSobolev.exists_contDiff_infty_ae_eq`.

## References

* Claudia Garetto, Bolys Sabitbek, *$C^\infty$ well-posedness of higher order hyperbolic
  pseudo-differential equations with multiplicities*, arXiv:2405.04927 (2024) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Real FourierTransform TemperedDistribution Topology Set
open TopologicalSpace (Compacts)
open scoped ENNReal SchwartzMap BesselPotentialSpace RealInnerProductSpace InnerProductSpace
  ContDiff LineDeriv

namespace PseudodifferentialHyperbolic

open TauCeti

/-! ### Canonical Sobolev mapping and `x`-independent symbol calculus -/

section SobolevMap

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V]

/-- Canonical continuous linear Sobolev extension `H^s(ℝⁿ, V) →L[ℂ] H^{s - m}(ℝⁿ, V)` of a
uniform symbol `a ∈ S^m_{\mathrm{unif}}(ℝⁿ; 𝓛(V, V))`. -/
def sobolevMap (s : ℝ) {m : ℝ} (a : Symbol n V V m) (ha : a.IsUniform) :
    H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - m}(CoordinateSpace n, V) :=
  (Symbol.existsUnique_sobolevMapping_of_isUniform a ha s).choose

/-- `sobolevMap s a ha` is a Sobolev extension of `a`. -/
theorem isSobolevExtension_sobolevMap (s : ℝ) {m : ℝ} (a : Symbol n V V m) (ha : a.IsUniform) :
    IsSobolevExtension s (s - m) a (sobolevMap s a ha) :=
  (Symbol.existsUnique_sobolevMapping_of_isUniform a ha s).choose_spec.1

/-- Any continuous linear Sobolev extension `H^s → H^{s - m}` of `a` equals `sobolevMap s a ha`. -/
theorem eq_sobolevMap_of_isSobolevExtension {s m : ℝ} {a : Symbol n V V m} (ha : a.IsUniform)
    {L : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - m}(CoordinateSpace n, V)}
    (hL : IsSobolevExtension s (s - m) a L) : L = sobolevMap s a ha :=
  eq_of_isSobolevExtension hL (isSobolevExtension_sobolevMap s a ha)

/-- Proof-irrelevance for the `IsUniform` argument of `sobolevMap`. -/
theorem sobolevMap_congr_proof (s : ℝ) {m : ℝ} (a : Symbol n V V m) (ha₁ ha₂ : a.IsUniform) :
    sobolevMap s a ha₁ = sobolevMap s a ha₂ :=
  eq_of_isSobolevExtension (isSobolevExtension_sobolevMap s a ha₁)
    (isSobolevExtension_sobolevMap s a ha₂)

/-- `sobolevMap` vanishes on the zero symbol. -/
@[simp]
theorem sobolevMap_zero (s m : ℝ) :
    sobolevMap s (0 : Symbol n V V m) Symbol.isUniform_zero = 0 :=
  (eq_sobolevMap_of_isSobolevExtension Symbol.isUniform_zero
    (isSobolevExtension_zero s (s - m))).symm

/-- `sobolevMap` is additive in the symbol. -/
theorem sobolevMap_add (s : ℝ) {m : ℝ} {a b : Symbol n V V m}
    (ha : a.IsUniform) (hb : b.IsUniform) :
    sobolevMap s (a + b) (ha.add hb) = sobolevMap s a ha + sobolevMap s b hb :=
  (eq_sobolevMap_of_isSobolevExtension (ha.add hb)
    (isSobolevExtension_add (isSobolevExtension_sobolevMap s a ha)
      (isSobolevExtension_sobolevMap s b hb))).symm

/-- `sobolevMap` is homogeneous in the symbol. -/
theorem sobolevMap_smul (s : ℝ) {m : ℝ} (c : ℂ) {a : Symbol n V V m} (ha : a.IsUniform) :
    sobolevMap s (c • a) (ha.smul c) = c • sobolevMap s a ha :=
  (eq_sobolevMap_of_isSobolevExtension (ha.smul c)
    (isSobolevExtension_smul c (isSobolevExtension_sobolevMap s a ha))).symm

/-- `sobolevMap` is subtractive in the symbol. -/
theorem sobolevMap_sub (s : ℝ) {m : ℝ} {a b : Symbol n V V m}
    (ha : a.IsUniform) (hb : b.IsUniform) (hab : (a - b).IsUniform) :
    sobolevMap s (a - b) hab = sobolevMap s a ha - sobolevMap s b hb :=
  (eq_sobolevMap_of_isSobolevExtension hab
    (isSobolevExtension_sub (isSobolevExtension_sobolevMap s a ha)
      (isSobolevExtension_sobolevMap s b hb))).symm

/-- `sobolevMap` commutes with negation of symbols. -/
theorem sobolevMap_neg (s : ℝ) {m : ℝ} {a : Symbol n V V m} (ha : a.IsUniform)
    (hna : (-a).IsUniform) :
    sobolevMap s (-a) hna = -sobolevMap s a ha := by
  have h : -sobolevMap s a ha = (-1 : ℂ) • sobolevMap s a ha := by simp
  rw [h]
  refine (eq_sobolevMap_of_isSobolevExtension hna ?_).symm
  rw [show (-a : Symbol n V V m) = (-1 : ℂ) • a from (neg_one_smul ℂ a).symm]
  exact isSobolevExtension_smul (-1) (isSobolevExtension_sobolevMap s a ha)

/-- `sobolevMap` of a constant symbol is `BesselPotentialSpace.postcomp`. -/
theorem sobolevMap_const (s : ℝ) (T : V →L[ℂ] V) :
    sobolevMap s (Symbol.const T) (Symbol.isUniform_const T) =
      BesselPotentialSpace.inclusion (by linarith : s - 0 ≤ s) ∘L
        BesselPotentialSpace.postcomp (CoordinateSpace n) s 2 T := by
  have hL : IsSobolevExtension s (s - 0) (Symbol.const T)
      (BesselPotentialSpace.inclusion (by linarith) ∘L
        BesselPotentialSpace.postcomp (CoordinateSpace n) s 2 T) :=
    isSobolevExtension_inclusion_comp (by linarith) (Symbol.isSobolevExtension_postcomp_const s T)
  exact (eq_sobolevMap_of_isSobolevExtension (Symbol.isUniform_const T) hL).symm

/-- `sobolevMap` commutes with canonical Sobolev inclusions `H^{s₂} ↪ H^{s₁}` (`s₁ ≤ s₂`). -/
theorem inclusion_comp_sobolevMap {m s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (a : Symbol n V V m)
    (ha : a.IsUniform) :
    BesselPotentialSpace.inclusion (sub_le_sub_right hs m) ∘L sobolevMap s₂ a ha =
      sobolevMap s₁ a ha ∘L BesselPotentialSpace.inclusion hs :=
  Symbol.inclusion_comp_eq_comp_inclusion_of_isSobolevExtension hs (sub_le_sub_right hs m)
    (isSobolevExtension_sobolevMap s₂ a ha) (isSobolevExtension_sobolevMap s₁ a ha)

/-- Viewing a symbol `a` at a higher order `m' ≥ m` leaves `sobolevMap` unchanged on tempered
distributions. -/
theorem toDistr_sobolevMap_inclusion (s : ℝ) {m m' : ℝ} (hm : m ≤ m') (a : Symbol n V V m)
    (ha : a.IsUniform) (u : H^{s}(CoordinateSpace n, V)) :
    (sobolevMap s (Symbol.inclusion hm a) (ha.inclusion hm) u).toDistr =
      (sobolevMap s a ha u).toDistr := by
  have h := eq_of_isSobolevExtension
    (isSobolevExtension_inclusion_comp (sub_le_sub_left hm s)
      (isSobolevExtension_sobolevMap s a ha))
    ((isSobolevExtension_inclusion_symbol hm).1
      (isSobolevExtension_sobolevMap s (Symbol.inclusion hm a) (ha.inclusion hm)))
  have hu := congrArg (fun L ↦ (L u).toDistr) h
  simpa using hu.symm

/-- Action of `sobolevMap s a ha` on a Schwartz input `u` equals the Schwartz quantization
`a.quantizeUniformCLM ha u` as a tempered distribution. -/
theorem toDistr_sobolevMap_toBesselPotentialSpaceCLM (s : ℝ) {m : ℝ} (a : Symbol n V V m)
    (ha : a.IsUniform) (u : 𝓢(CoordinateSpace n, V)) :
    (sobolevMap s a ha (SchwartzMap.toBesselPotentialSpaceCLM s 2 u)).toDistr =
      (a.quantizeUniformCLM ha u : 𝓢'(CoordinateSpace n, V)) :=
  isSobolevExtension_iff_quantizeUniformCLM.1 (isSobolevExtension_sobolevMap s a ha) u

/-- Action of `sobolevMap s a ha` on a Schwartz input `u` lands in `H^{s - m}` via
`toBesselPotentialSpaceCLM`. -/
theorem sobolevMap_toBesselPotentialSpaceCLM (s : ℝ) {m : ℝ} (a : Symbol n V V m)
    (ha : a.IsUniform) (u : 𝓢(CoordinateSpace n, V)) :
    sobolevMap s a ha (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM (s - m) 2 (a.quantizeUniformCLM ha u) := by
  apply BesselPotentialSpace.ext
  rw [toDistr_sobolevMap_toBesselPotentialSpaceCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM]

end SobolevMap

/-! ### Spatially constant (frequency-only) symbols, exact composition, and Plancherel bounds -/

section SpatialConst

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- A symbol `a : Symbol n V W m` is *spatially constant* (`x`-independent) if
`a.coefficient (x, ξ) = a.coefficient (0, ξ)` for all `x` and `ξ`. -/
def IsSpatialConst {m : ℝ} (a : Symbol n V W m) : Prop :=
  ∀ x ξ : CoordinateSpace n, a.coefficient (x, ξ) = a.coefficient (0, ξ)

/-- Definitional characterization of `PseudodifferentialHyperbolic.IsSpatialConst`. -/
@[simp, grind =]
theorem isSpatialConst_iff {m : ℝ} {a : Symbol n V W m} :
    IsSpatialConst a ↔ ∀ x ξ : CoordinateSpace n, a.coefficient (x, ξ) = a.coefficient (0, ξ) :=
  Iff.rfl

/-- The zero symbol is spatially constant. -/
theorem isSpatialConst_zero (m : ℝ) : IsSpatialConst (0 : Symbol n V W m) := fun _ _ ↦ rfl

/-- Constant symbols are spatially constant. -/
theorem isSpatialConst_const (T : V →L[ℂ] W) :
    IsSpatialConst (Symbol.const (n := n) T) :=
  fun x ξ ↦ by simp [Symbol.coefficient_const]

/-- Frequency-only symbols `Symbol.ofFrequency` are spatially constant. -/
theorem isSpatialConst_ofFrequency (b : CoordinateSpace n → V →L[ℂ] W) {m : ℝ}
    (hb : ContDiff ℝ ∞ b)
    (hbound : ∀ k : ℕ, ∃ C, ∀ ξ,
      ‖iteratedFDeriv ℝ k b ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - k) / 2)) :
    IsSpatialConst (Symbol.ofFrequency b hb hbound) :=
  fun x ξ ↦ by simp [Symbol.coefficient_ofFrequency]

theorem IsSpatialConst.add {m : ℝ} {a b : Symbol n V W m}
    (ha : IsSpatialConst a) (hb : IsSpatialConst b) : IsSpatialConst (a + b) :=
  fun x ξ ↦ by simp [ha x ξ, hb x ξ]

theorem IsSpatialConst.sub {m : ℝ} {a b : Symbol n V W m}
    (ha : IsSpatialConst a) (hb : IsSpatialConst b) : IsSpatialConst (a - b) :=
  fun x ξ ↦ by simp [ha x ξ, hb x ξ]

theorem IsSpatialConst.neg {m : ℝ} {a : Symbol n V W m}
    (ha : IsSpatialConst a) : IsSpatialConst (-a) :=
  fun x ξ ↦ by simp [ha x ξ]

theorem IsSpatialConst.smul {m : ℝ} (c : ℂ) {a : Symbol n V W m}
    (ha : IsSpatialConst a) : IsSpatialConst (c • a) :=
  fun x ξ ↦ by simp [ha x ξ]

theorem IsSpatialConst.inclusion {m m' : ℝ} (hm : m ≤ m') {a : Symbol n V W m}
    (ha : IsSpatialConst a) : IsSpatialConst (Symbol.inclusion hm a) :=
  fun x ξ ↦ by simpa only [Symbol.coefficient_inclusion] using ha x ξ

theorem IsSpatialConst.comp {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] {m₁ m₂ : ℝ}
    {b : Symbol n W U m₁} {a : Symbol n V W m₂}
    (hb : IsSpatialConst b) (ha : IsSpatialConst a) : IsSpatialConst (b.comp a) :=
  fun x ξ ↦ by simp [hb x ξ, ha x ξ]

/-- For a spatially constant symbol `a`, its mixed derivative `∂_x^α ∂_ξ^β a` vanishes whenever
`α ≠ []`. -/
theorem IsSpatialConst.mixedDeriv_eq_zero {m : ℝ} {a : Symbol n V W m} (ha : IsSpatialConst a)
    {α : List (Fin n)} (hα : α ≠ []) (β : List (Fin n)) (x ξ : CoordinateSpace n) :
    mixedDeriv α β a.coefficient x ξ = 0 := by
  have hc : (fun y ↦ coordinateDeriv β (fun η ↦ a.coefficient (y, η)) ξ) =
      fun _ ↦ coordinateDeriv β (fun η ↦ a.coefficient (0, η)) ξ :=
    funext fun y ↦ congrFun (congrArg (coordinateDeriv β) (funext fun η ↦ ha y η)) ξ
  rw [mixedDeriv_def, hc, coordinateDeriv_const _ hα, Pi.zero_apply]

/-- Every spatially constant symbol is automatically uniform (`TauCeti.Symbol.IsUniform`). -/
theorem IsSpatialConst.isUniform {m : ℝ} {a : Symbol n V W m} (ha : IsSpatialConst a) :
    a.IsUniform := by
  rw [Symbol.isUniform_iff]
  intro α β
  obtain ⟨C, hC0, hC⟩ := a.exists_bound {0} isCompact_singleton [] β
  rcases eq_or_ne α [] with rfl | hα
  · refine ⟨C, hC0, fun x ξ ↦ ?_⟩
    have hm1 : mixedDeriv ([] : List (Fin n)) β a.coefficient x ξ =
        mixedDeriv ([] : List (Fin n)) β a.coefficient 0 ξ := by
      have hc : (fun η ↦ a.coefficient (x, η)) = fun η ↦ a.coefficient (0, η) := funext (ha x)
      simp [mixedDeriv_def, hc]
    rw [hm1]
    exact hC 0 rfl ξ
  · refine ⟨0, le_rfl, fun x ξ ↦ ?_⟩
    rw [ha.mixedDeriv_eq_zero hα β x ξ, norm_zero, zero_mul]

/-- For a spatially constant symbol `a`, `a.seminorm K α β = 0` whenever `α ≠ []`. -/
theorem IsSpatialConst.seminorm_eq_zero_of_ne {m : ℝ} {a : Symbol n V W m} (ha : IsSpatialConst a)
    (K : Compacts (CoordinateSpace n)) {α : List (Fin n)} (hα : α ≠ []) (β : List (Fin n)) :
    Symbol.seminorm K α β a = 0 := by
  refine le_antisymm (Symbol.seminorm_le_bound K α β a le_rfl fun x _ ξ ↦ ?_) (apply_nonneg _ _)
  rw [ha.mixedDeriv_eq_zero hα β x ξ, norm_zero, zero_mul]

/-- For a spatially constant symbol `a`, `a.seminorm K [] β ≤ a.seminorm {0} [] β` for all
compact `K`. -/
theorem IsSpatialConst.seminorm_le_singleton {m : ℝ} {a : Symbol n V W m} (ha : IsSpatialConst a)
    (K : Compacts (CoordinateSpace n)) (β : List (Fin n)) :
    Symbol.seminorm K [] β a ≤ Symbol.seminorm {0} [] β a := by
  refine Symbol.seminorm_le_bound K [] β a (apply_nonneg _ _) fun x _ ξ ↦ ?_
  have h1 : mixedDeriv ([] : List (Fin n)) β a.coefficient x ξ =
      mixedDeriv ([] : List (Fin n)) β a.coefficient 0 ξ := by
    have hc : (fun η ↦ a.coefficient (x, η)) = fun η ↦ a.coefficient (0, η) := funext (ha x)
    simp [mixedDeriv_def, hc]
  rw [h1]
  exact Symbol.le_seminorm {0} [] β a rfl ξ

/-- Every symbol has a smooth frequency slice `ξ ↦ a.coefficient (0, ξ)` of temperate growth. -/
theorem hasTemperateGrowth_coefficient_zero {m : ℝ} (a : Symbol n V W m) :
    (fun ξ : CoordinateSpace n ↦ a.coefficient (0, ξ)).HasTemperateGrowth := by
  refine Function.HasTemperateGrowth.of_norm_iteratedFDeriv_le_one_add_norm_sq_rpow (m := m)
    (a.contDiff_coefficient.comp (contDiff_prodMk_right 0)) fun k ↦ ?_
  obtain ⟨G, _, hG⟩ := a.exists_norm_iteratedFDeriv_coordinateDeriv_le isCompact_singleton [] k
  exact ⟨G, fun ξ ↦ by simpa [coordinateDeriv_nil] using hG 0 rfl ξ⟩

end SpatialConst

section SpatialConstQuantize

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- On Schwartz functions, quantizing a spatially constant symbol agrees with
`TauCeti.quantizeFrequencyCLM`. -/
theorem IsSpatialConst.quantizeUniformCLM_apply {m : ℝ} {a : Symbol n V V m}
    (ha : IsSpatialConst a) (haU : a.IsUniform) (u : 𝓢(CoordinateSpace n, V))
    (x : CoordinateSpace n) :
    a.quantizeUniformCLM haU u x =
      quantizeFrequencyCLM (fun ξ ↦ a.coefficient (0, ξ)) u x := by
  rw [Symbol.quantizeUniformCLM_apply,
    show a.coefficient = fun p ↦ a.coefficient (0, p.2) from funext fun p ↦ ha p.1 p.2]
  exact quantizeSchwartzValue_comp_snd (hasTemperateGrowth_coefficient_zero a) u x

/-- On Schwartz functions, quantizing a spatially constant symbol equals `quantizeFrequencyCLM`. -/
theorem IsSpatialConst.quantizeUniformCLM_eq {m : ℝ} {a : Symbol n V V m}
    (ha : IsSpatialConst a) (haU : a.IsUniform) (u : 𝓢(CoordinateSpace n, V)) :
    a.quantizeUniformCLM haU u = quantizeFrequencyCLM (fun ξ ↦ a.coefficient (0, ξ)) u :=
  SchwartzMap.ext (ha.quantizeUniformCLM_apply haU u)

end SpatialConstQuantize

section SpatialConstSobolev

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V]

/-- **Exact right composition on `H^s` with any spatially constant symbol (zero remainder)**:
for any uniform `a ∈ S^{m₁}_{\mathrm{unif}}` and spatially constant `b ∈ S^{m₂}`,
`(sobolevMap (s - m₂) a ha (sobolevMap s b hb.isUniform u)).toDistr =
  (sobolevMap s (a.comp b) (ha.comp hb.isUniform) u).toDistr`. -/
theorem toDistr_sobolevMap_comp_of_isSpatialConst (s : ℝ) {m₁ m₂ : ℝ}
    (a : Symbol n V V m₁) (ha : a.IsUniform) (b : Symbol n V V m₂) (hb : IsSpatialConst b)
    (u : H^{s}(CoordinateSpace n, V)) :
    (sobolevMap (s - m₂) a ha (sobolevMap s b hb.isUniform u)).toDistr =
      (sobolevMap s (a.comp b) (ha.comp hb.isUniform) u).toDistr := by
  let L₁ : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - m₂ - m₁}(CoordinateSpace n, V) :=
    sobolevMap (s - m₂) a ha ∘L sobolevMap s b hb.isUniform
  let L₂ : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - m₂ - m₁}(CoordinateSpace n, V) :=
    BesselPotentialSpace.inclusion (by linarith : s - m₂ - m₁ ≤ s - (m₁ + m₂)) ∘L
      sobolevMap s (a.comp b) (ha.comp hb.isUniform)
  have hExt : L₁ = L₂ := by
    refine BesselPotentialSpace.continuousLinearMap_ext (p := 2) ENNReal.ofNat_ne_top fun φ ↦ ?_
    apply BesselPotentialSpace.ext
    simp only [L₁, L₂, ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
      sobolevMap_toBesselPotentialSpaceCLM, hb.quantizeUniformCLM_eq,
      SchwartzMap.toDistr_toBesselPotentialSpaceCLM]
    ext ψ
    rw [SchwartzMap.toTemperedDistributionCLM_apply_apply (volume : Measure (CoordinateSpace n)),
      SchwartzMap.toTemperedDistributionCLM_apply_apply (volume : Measure (CoordinateSpace n))]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Symbol.quantizeUniformCLM_apply, Symbol.quantizeUniformCLM_apply,
      quantizeSchwartzValue_quantizeFrequencyCLM (hasTemperateGrowth_coefficient_zero b)]
    congr 1
    refine quantizeSchwartzValue_congr_left (fun ξ ↦ ?_) φ
    simp [Symbol.coefficient_comp, hb x ξ]
  have hu := congrArg (fun L ↦ (L u).toDistr) hExt
  simpa [L₁, L₂] using hu

/-- **Exact composition in `H^{s - m}` with a spatially constant symbol on the right**. -/
theorem sobolevMap_comp_of_isSpatialConst (s : ℝ) {m₁ m₂ m : ℝ} (hm : m = m₁ + m₂)
    (a : Symbol n V V m₁) (ha : a.IsUniform) (b : Symbol n V V m₂) (hb : IsSpatialConst b)
    (u : H^{s}(CoordinateSpace n, V)) :
    (sobolevMap (s - m₂) a ha (sobolevMap s b hb.isUniform u)).copy (s - m) (by rw [hm]; ring) =
      BesselPotentialSpace.inclusion (by linarith : s - m ≤ s - (m₁ + m₂))
        (sobolevMap s (a.comp b) (ha.comp hb.isUniform) u) := by
  apply BesselPotentialSpace.ext
  rw [BesselPotentialSpace.toDistr_copy _ (by rw [hm]; ring),
    BesselPotentialSpace.toDistr_inclusion,
    toDistr_sobolevMap_comp_of_isSpatialConst s a ha b hb u]

private lemma bracket_rescaled_ratio_le (m : ℝ) (ζ : CoordinateSpace n) :
    (1 + ‖(2 * π) • ζ‖ ^ 2) ^ (m / 2) ≤
      max 1 ((2 * π) ^ |m|) * (1 + ‖ζ‖ ^ 2) ^ (m / 2) := by
  have h1 : 0 < 1 + ‖ζ‖ ^ 2 := by positivity
  have h2π : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
  have h2π_pos : (0 : ℝ) < 2 * π := by positivity
  have h2π_sq : (1 : ℝ) ≤ (2 * π) ^ 2 := by nlinarith
  rw [norm_smul, Real.norm_of_nonneg h2π_pos.le, mul_pow]
  rcases le_total 0 m with hm | hm
  · have hle : 1 + (2 * π) ^ 2 * ‖ζ‖ ^ 2 ≤ (2 * π) ^ 2 * (1 + ‖ζ‖ ^ 2) := by
      nlinarith [sq_nonneg ‖ζ‖]
    have hr := Real.rpow_le_rpow (z := m / 2) (by positivity) hle (by linarith)
    rw [Real.mul_rpow (by positivity) h1.le, ← Real.rpow_natCast (2 * π) 2,
      ← Real.rpow_mul h2π_pos.le, show ((2 : ℕ) : ℝ) * (m / 2) = |m| by
        rw [abs_of_nonneg hm]; push_cast; ring] at hr
    exact (by exact_mod_cast hr : (1 + (2 * π) ^ 2 * ‖ζ‖ ^ 2) ^ (m / 2) ≤
      (2 * π) ^ |m| * (1 + ‖ζ‖ ^ 2) ^ (m / 2)).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity))
  · have hle : 1 + ‖ζ‖ ^ 2 ≤ 1 + (2 * π) ^ 2 * ‖ζ‖ ^ 2 := by
      nlinarith [sq_nonneg ‖ζ‖]
    have hr := Real.rpow_le_rpow_of_nonpos (z := m / 2) h1 hle (by linarith)
    exact hr.trans (le_mul_of_one_le_left (by positivity) (le_max_left 1 _))

/-- **Explicit Plancherel operator-norm bound for spatially constant symbols**:
if `a ∈ S^m` is `x`-independent and `‖a(0, ξ)‖ ≤ M₀ ⟨ξ⟩^m` for all `ξ` (`M₀ ≥ 0`), then
`‖sobolevMap s a ha‖ ≤ max 1 ((2 * π) ^ |m|) * M₀`. -/
theorem norm_sobolevMap_le_of_bound_of_isSpatialConst (s : ℝ) {m M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (a : Symbol n V V m) (ha : IsSpatialConst a)
    (hbound : ∀ ξ : CoordinateSpace n, ‖a.coefficient (0, ξ)‖ ≤ M₀ * (1 + ‖ξ‖ ^ 2) ^ (m / 2)) :
    ‖sobolevMap s a ha.isUniform‖ ≤ max 1 ((2 * π) ^ |m|) * M₀ := by
  let C : ℝ := max 1 ((2 * π) ^ |m|) * M₀
  have hC : 0 ≤ C := mul_nonneg (le_max_of_le_left zero_le_one) hM₀
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun u ↦ ?_
  refine DenseRange.induction_on (SchwartzMap.denseRange_toBesselPotentialSpaceCLM s
    (p := 2) ENNReal.ofNat_ne_top) u
    (isClosed_le ((sobolevMap s a ha.isUniform).continuous.norm)
      (continuous_const.mul continuous_norm)) fun φ ↦ ?_
  rw [sobolevMap_toBesselPotentialSpaceCLM, ha.quantizeUniformCLM_eq,
    SchwartzMap.norm_toBesselPotentialSpaceCLM, SchwartzMap.norm_toBesselPotentialSpaceCLM]
  set f : CoordinateSpace n → V := fun ζ ↦
    (((1 + ‖ζ‖ ^ 2) ^ ((s - m) / 2) : ℝ) : ℂ) •
      𝓕 (quantizeFrequencyCLM (fun ξ ↦ a.coefficient (0, ξ)) φ) ζ
  set g : CoordinateSpace n → V := fun ζ ↦
    (((1 + ‖ζ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 φ ζ
  have hf_meas : AEStronglyMeasurable f volume :=
    (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier (s - m) _ 2
      two_ne_zero).aestronglyMeasurable
  have hg_lt : eLpNorm g 2 volume ≠ ⊤ :=
    (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier s φ 2 two_ne_zero).eLpNorm_lt_top.ne
  have hmono : eLpNorm f 2 volume ≤ eLpNorm (C • g) 2 volume := by
    refine eLpNorm_mono hf_meas fun ζ ↦ ?_
    simp only [f, g, Pi.smul_apply,
      fourier_quantizeFrequencyCLM_apply (hasTemperateGrowth_coefficient_zero a),
      norm_smul, Complex.norm_real, Real.norm_of_nonneg (rpow_weight_pos ζ _).le,
      Real.norm_of_nonneg hC]
    have hpt : ‖a.coefficient (0, (2 * π) • ζ) (𝓕 φ ζ)‖ ≤
        C * (1 + ‖ζ‖ ^ 2) ^ (m / 2) * ‖𝓕 φ ζ‖ := by
      refine ((a.coefficient (0, (2 * π) • ζ)).le_opNorm (𝓕 φ ζ)).trans ?_
      have hb := hbound ((2 * π) • ζ)
      have hbr := bracket_rescaled_ratio_le m ζ
      calc ‖a.coefficient (0, (2 * π) • ζ)‖ * ‖𝓕 φ ζ‖
          ≤ (M₀ * (1 + ‖(2 * π) • ζ‖ ^ 2) ^ (m / 2)) * ‖𝓕 φ ζ‖ := by gcongr
        _ ≤ (M₀ * (max 1 ((2 * π) ^ |m|) * (1 + ‖ζ‖ ^ 2) ^ (m / 2))) * ‖𝓕 φ ζ‖ := by gcongr
        _ = C * (1 + ‖ζ‖ ^ 2) ^ (m / 2) * ‖𝓕 φ ζ‖ := by dsimp [C]; ring
    have hexp : (1 + ‖ζ‖ ^ 2) ^ ((s - m) / 2) * (1 + ‖ζ‖ ^ 2) ^ (m / 2) =
        (1 + ‖ζ‖ ^ 2) ^ (s / 2) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖ζ‖ ^ 2)]
      congr 1; ring
    calc (1 + ‖ζ‖ ^ 2) ^ ((s - m) / 2) * ‖a.coefficient (0, (2 * π) • ζ) (𝓕 φ ζ)‖
        ≤ (1 + ‖ζ‖ ^ 2) ^ ((s - m) / 2) * (C * (1 + ‖ζ‖ ^ 2) ^ (m / 2) * ‖𝓕 φ ζ‖) := by gcongr
      _ = C * ((1 + ‖ζ‖ ^ 2) ^ (s / 2) * ‖𝓕 φ ζ‖) := by rw [← hexp]; ring
  have hsmul : eLpNorm (C • g) 2 volume = ENNReal.ofReal C * eLpNorm g 2 volume := by
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hC]
  rw [hsmul] at hmono
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg_lt) hmono
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at htoReal

/-- Explicit Plancherel operator-norm bound via the singleton seminorm
`Symbol.seminorm {0} [] []`. -/
theorem norm_sobolevMap_le_of_isSpatialConst (s : ℝ) {m : ℝ} (a : Symbol n V V m)
    (ha : IsSpatialConst a) :
    ‖sobolevMap s a ha.isUniform‖ ≤ max 1 ((2 * π) ^ |m|) * Symbol.seminorm {0} [] [] a :=
  norm_sobolevMap_le_of_bound_of_isSpatialConst s (apply_nonneg _ _) a ha fun ξ ↦
    Symbol.norm_coefficient_le_seminorm {0} a rfl ξ

end SpatialConstSobolev

/-! ### Japanese bracket symbol `⟨ξ⟩^r` and invertible Sobolev shifts -/

section JapaneseBracket

/-- The Japanese bracket symbol `⟨ξ⟩^r = (1 + ‖ξ‖²)^{r/2} I` in the angular frequency `ξ`,
a spatially constant uniform symbol of order `r`. -/
def japaneseBracket (n : ℕ) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] (r : ℝ) :
    Symbol n V V r :=
  Symbol.ofFrequency (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V)
    ((Complex.ofRealCLM.contDiff.comp
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow (CoordinateSpace n) (r / 2)).1).smul
      contDiff_const)
    fun k ↦ by
      simpa only [ContinuousLinearMap.smulRight_apply, Complex.ofRealCLM_apply, sub_div] using
        ContinuousLinearMap.exists_norm_iteratedFDeriv_comp_left_le
          (Complex.ofRealCLM.smulRight (ContinuousLinearMap.id ℂ V))
          ((Function.hasTemperateGrowth_one_add_norm_sq_rpow
            (CoordinateSpace n) (r / 2)).1.of_le (mod_cast le_top))
          (exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le (r / 2) k)

section JapaneseBracketLemmas

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

@[simp, grind =]
theorem coefficient_japaneseBracket (r : ℝ) (p : CoordinateSpace n × CoordinateSpace n) :
    (japaneseBracket n V r).coefficient p =
      (((1 + ‖p.2‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V :=
  Symbol.coefficient_ofFrequency _ _ p

theorem isSpatialConst_japaneseBracket (r : ℝ) : IsSpatialConst (japaneseBracket n V r) :=
  fun x ξ ↦ by simp

theorem isUniform_japaneseBracket (r : ℝ) : (japaneseBracket n V r).IsUniform :=
  Symbol.isUniform_ofFrequency _ _

@[simp]
theorem japaneseBracket_zero :
    (japaneseBracket n V 0 : Symbol n V V 0) = Symbol.const (ContinuousLinearMap.id ℂ V) := by
  ext1; funext p; simp

/-- Multiplying two Japanese bracket symbols adds their orders. -/
theorem coefficient_japaneseBracket_comp (r₁ r₂ : ℝ) :
    ((japaneseBracket n V r₂).comp (japaneseBracket n V r₁)).coefficient =
      (japaneseBracket n V (r₁ + r₂)).coefficient := by
  funext ⟨x, ξ⟩
  ext v
  simp only [Symbol.coefficient_comp, ContinuousLinearMap.comp_apply, coefficient_japaneseBracket,
    smul_apply, ContinuousLinearMap.id_apply, smul_smul, ← Complex.ofReal_mul,
    ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2)]
  congr 3; ring

/-- The inverse bracket product cancels to the identity constant symbol. -/
theorem japaneseBracket_comp_neg (r : ℝ) :
    (japaneseBracket n V (-r)).comp (japaneseBracket n V r) =
      Symbol.inclusion (by ring_nf; exact le_rfl) (Symbol.const (ContinuousLinearMap.id ℂ V)) := by
  ext1
  rw [coefficient_japaneseBracket_comp, add_neg_cancel, Symbol.coefficient_inclusion,
    japaneseBracket_zero]

end JapaneseBracketLemmas

end JapaneseBracket

section JapaneseBracketCLM

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V]

/-- The invertible Japanese bracket operator `⟨D_x⟩^r : H^s(ℝⁿ, V) →L[ℂ] H^{s - r}(ℝⁿ, V)`
with angular-frequency symbol `⟨ξ⟩^r = (1 + ‖ξ‖²)^{r/2}`. -/
def japaneseBracketCLM (s r : ℝ) :
    H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - r}(CoordinateSpace n, V) :=
  sobolevMap s (japaneseBracket n V r) (isUniform_japaneseBracket r)

/-- `japaneseBracketCLM s r` is a Sobolev extension of `japaneseBracket n V r`. -/
theorem isSobolevExtension_japaneseBracketCLM (s r : ℝ) :
    IsSobolevExtension s (s - r) (japaneseBracket n V r) (japaneseBracketCLM s r) :=
  isSobolevExtension_sobolevMap s (japaneseBracket n V r) (isUniform_japaneseBracket r)

/-- Unfolding `japaneseBracketCLM` to `sobolevMap`. -/
theorem japaneseBracketCLM_eq_sobolevMap (s r : ℝ) :
    japaneseBracketCLM (n := n) (V := V) s r =
      sobolevMap s (japaneseBracket n V r) (isUniform_japaneseBracket r) :=
  eq_sobolevMap_of_isSobolevExtension (isUniform_japaneseBracket r)
    (isSobolevExtension_japaneseBracketCLM s r)

/-- `⟨D_x⟩^0` acts as the identity on tempered distributions. -/
@[simp, grind =]
theorem toDistr_japaneseBracketCLM_zero (s : ℝ) (u : H^{s}(CoordinateSpace n, V)) :
    (japaneseBracketCLM s 0 u).toDistr = u.toDistr := by
  have hL : IsSobolevExtension s (s - 0) (japaneseBracket n V 0)
      (BesselPotentialSpace.inclusion (by linarith : s - 0 ≤ s)) := by
    rw [japaneseBracket_zero]
    have hpost : BesselPotentialSpace.postcomp (CoordinateSpace n) s 2
        (ContinuousLinearMap.id ℂ V) = ContinuousLinearMap.id ℂ _ := by
      refine BesselPotentialSpace.continuousLinearMap_ext (p := 2) ENNReal.ofNat_ne_top fun φ ↦ ?_
      apply BesselPotentialSpace.ext
      have hφ : SchwartzMap.postcompCLM (𝕜 := ℂ) (ContinuousLinearMap.id ℂ V) φ = φ := by
        ext x; simp
      rw [← SchwartzMap.toBesselPotentialSpaceCLM_postcompCLM, hφ, ContinuousLinearMap.id_apply]
    simp
  have heq := eq_of_isSobolevExtension (isSobolevExtension_japaneseBracketCLM s 0) hL
  have hu := congrArg (fun L ↦ (L u).toDistr) heq
  simpa using hu

/-- `⟨D_x⟩^0` is the identity on `H^s(ℝⁿ, V)` (up to `copy`). -/
@[simp]
theorem japaneseBracketCLM_zero (s : ℝ) (u : H^{s}(CoordinateSpace n, V)) :
    (japaneseBracketCLM s 0 u).copy s (by ring) = u := by
  apply BesselPotentialSpace.ext
  rw [BesselPotentialSpace.toDistr_copy _ (by ring), toDistr_japaneseBracketCLM_zero]

/-- `⟨D_x⟩^{r₂} ∘ ⟨D_x⟩^{r₁} = ⟨D_x⟩^{r₁ + r₂}` on tempered distributions. -/
theorem toDistr_japaneseBracketCLM_comp (s r₁ r₂ : ℝ) (u : H^{s}(CoordinateSpace n, V)) :
    (japaneseBracketCLM (s - r₁) r₂ (japaneseBracketCLM s r₁ u)).toDistr =
      (japaneseBracketCLM s (r₁ + r₂) u).toDistr := by
  rw [japaneseBracketCLM_eq_sobolevMap, japaneseBracketCLM_eq_sobolevMap,
    japaneseBracketCLM_eq_sobolevMap,
    sobolevMap_congr_proof s (japaneseBracket n V r₁) _
      (isSpatialConst_japaneseBracket r₁).isUniform,
    toDistr_sobolevMap_comp_of_isSpatialConst s _ (isUniform_japaneseBracket r₂)
      _ (isSpatialConst_japaneseBracket r₁)]
  have hcomp : (japaneseBracket n V r₂).comp (japaneseBracket n V r₁) =
      Symbol.inclusion (by linarith : r₁ + r₂ ≤ r₂ + r₁)
        (japaneseBracket n V (r₁ + r₂)) := by
    ext1
    rw [Symbol.coefficient_inclusion]
    exact coefficient_japaneseBracket_comp (n := n) (V := V) r₁ r₂
  have heq := eq_of_isSobolevExtension
    (isSobolevExtension_sobolevMap s ((japaneseBracket n V r₂).comp (japaneseBracket n V r₁))
      ((isUniform_japaneseBracket r₂).comp (isSpatialConst_japaneseBracket r₁).isUniform))
    (by
      rw [hcomp]
      exact (isSobolevExtension_inclusion_symbol (by linarith)).2
        (isSobolevExtension_inclusion_comp (by linarith)
          (isSobolevExtension_sobolevMap s (japaneseBracket n V (r₁ + r₂))
            (isUniform_japaneseBracket (r₁ + r₂)))))
  have hu := congrArg (fun L ↦ (L u).toDistr) heq
  simpa using hu

/-- Applying `⟨D_x⟩^{-r}` after `⟨D_x⟩^r` recovers `u` in `H^s(ℝⁿ, V)`. -/
theorem japaneseBracketCLM_neg_cancel (s r : ℝ) (u : H^{s}(CoordinateSpace n, V)) :
    (japaneseBracketCLM (s - r) (-r) (japaneseBracketCLM s r u)).copy s (by ring) = u := by
  apply BesselPotentialSpace.ext
  rw [BesselPotentialSpace.toDistr_copy _ (by ring), toDistr_japaneseBracketCLM_comp,
    add_neg_cancel, toDistr_japaneseBracketCLM_zero]

/-- Right inverse: applying `⟨D_x⟩^r` after `⟨D_x⟩^{-r}` recovers `v` in `H^{s - r}(ℝⁿ, V)`. -/
theorem japaneseBracketCLM_cancel_neg (s r : ℝ) (v : H^{s - r}(CoordinateSpace n, V)) :
    (japaneseBracketCLM (s - r - (-r)) r (japaneseBracketCLM (s - r) (-r) v)).copy (s - r)
      (by ring) = v := by
  apply BesselPotentialSpace.ext
  rw [BesselPotentialSpace.toDistr_copy _ (by ring), toDistr_japaneseBracketCLM_comp,
    neg_add_cancel, toDistr_japaneseBracketCLM_zero]

end JapaneseBracketCLM

/-! ### Global uniform seminorms and continuous/differentiable symbol families -/

section UniformSeminorm

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {m : ℝ}

/-- Global uniform symbol seminorm `sup_K p_{K, α, β}(a)` over compact sets `K ⊆ ℝⁿ`. -/
def uniformSeminorm (α β : List (Fin n)) (a : Symbol n V W m) : ℝ :=
  sSup (Set.range fun K : Compacts (CoordinateSpace n) ↦ Symbol.seminorm K α β a)

theorem uniformSeminorm_nonneg (α β : List (Fin n)) {a : Symbol n V W m} (ha : a.IsUniform) :
    0 ≤ uniformSeminorm α β a := by
  have hb := (Symbol.isUniform_iff_bddAbove_seminorm.mp ha) α β
  exact (apply_nonneg (Symbol.seminorm ⊥ α β) a).trans (le_csSup hb ⟨⊥, rfl⟩)

theorem le_uniformSeminorm (α β : List (Fin n)) {a : Symbol n V W m} (ha : a.IsUniform)
    (x ξ : CoordinateSpace n) :
    ‖mixedDeriv α β a.coefficient x ξ‖ ≤
      uniformSeminorm α β a * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by
  have hb := (Symbol.isUniform_iff_bddAbove_seminorm.mp ha) α β
  exact (Symbol.le_seminorm {x} α β a rfl ξ).trans
    (mul_le_mul_of_nonneg_right (le_csSup hb ⟨{x}, rfl⟩) (rpow_weight_pos ξ _).le)

theorem uniformSeminorm_le_bound (α β : List (Fin n)) (a : Symbol n V W m) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ξ : CoordinateSpace n,
      ‖mixedDeriv α β a.coefficient x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2)) :
    uniformSeminorm α β a ≤ C :=
  csSup_le (Set.range_nonempty _) fun _ ⟨K, hK⟩ ↦
    hK ▸ Symbol.seminorm_le_bound K α β a hC fun x _ ξ ↦ h x ξ

theorem uniformSeminorm_le_iff (α β : List (Fin n)) {a : Symbol n V W m} (ha : a.IsUniform)
    {C : ℝ} (hC : 0 ≤ C) :
    uniformSeminorm α β a ≤ C ↔ ∀ x ξ : CoordinateSpace n,
      ‖mixedDeriv α β a.coefficient x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) :=
  ⟨fun h x ξ ↦ (le_uniformSeminorm α β ha x ξ).trans
    (mul_le_mul_of_nonneg_right h (rpow_weight_pos ξ _).le), uniformSeminorm_le_bound α β a hC⟩

@[simp]
theorem uniformSeminorm_zero (α β : List (Fin n)) :
    uniformSeminorm α β (0 : Symbol n V W m) = 0 :=
  le_antisymm (uniformSeminorm_le_bound α β 0 le_rfl fun _ _ ↦ by simp)
    (uniformSeminorm_nonneg α β Symbol.isUniform_zero)

theorem uniformSeminorm_add_le (α β : List (Fin n)) {a b : Symbol n V W m}
    (ha : a.IsUniform) (hb : b.IsUniform) :
    uniformSeminorm α β (a + b) ≤ uniformSeminorm α β a + uniformSeminorm α β b :=
  uniformSeminorm_le_bound α β _
    (add_nonneg (uniformSeminorm_nonneg α β ha) (uniformSeminorm_nonneg α β hb)) fun x ξ ↦ by
    rw [Symbol.coefficient_add]
    exact norm_mixedDeriv_add_le a.contDiff_coefficient b.contDiff_coefficient
      (le_uniformSeminorm α β ha x ξ) (le_uniformSeminorm α β hb x ξ)

theorem uniformSeminorm_smul_le (α β : List (Fin n)) (c : ℂ) {a : Symbol n V W m}
    (ha : a.IsUniform) :
    uniformSeminorm α β (c • a) ≤ ‖c‖ * uniformSeminorm α β a :=
  uniformSeminorm_le_bound α β _
    (mul_nonneg (norm_nonneg c) (uniformSeminorm_nonneg α β ha)) fun x ξ ↦ by
    rw [Symbol.coefficient_smul]
    exact norm_mixedDeriv_smul_le c (le_uniformSeminorm α β ha x ξ)

@[simp]
theorem uniformSeminorm_neg (α β : List (Fin n)) (a : Symbol n V W m) :
    uniformSeminorm α β (-a) = uniformSeminorm α β a := by
  have h : (fun K : Compacts (CoordinateSpace n) ↦ Symbol.seminorm K α β (-a)) =
      fun K ↦ Symbol.seminorm K α β a :=
    funext fun K ↦ map_neg_eq_map (Symbol.seminorm K α β) a
  simp only [uniformSeminorm, h]

theorem uniformSeminorm_sub_le (α β : List (Fin n)) {a b : Symbol n V W m}
    (ha : a.IsUniform) (hb : b.IsUniform) :
    uniformSeminorm α β (a - b) ≤ uniformSeminorm α β a + uniformSeminorm α β b := by
  have hnb : (-b).IsUniform := by
    rw [show (-b : Symbol n V W m) = (-1 : ℂ) • b from (neg_one_smul ℂ b).symm]
    exact hb.smul (-1)
  simpa only [sub_eq_add_neg, uniformSeminorm_neg] using uniformSeminorm_add_le α β ha hnb

theorem uniformSeminorm_inclusion_le {m' : ℝ} (hm : m ≤ m') (α β : List (Fin n))
    {a : Symbol n V W m} (ha : a.IsUniform) :
    uniformSeminorm α β (Symbol.inclusion hm a) ≤ uniformSeminorm α β a :=
  csSup_le (Set.range_nonempty _) fun _ ⟨K, hK⟩ ↦ hK ▸
    (Symbol.seminorm_inclusion_le hm K α β a).trans
      (le_csSup (Symbol.isUniform_iff_bddAbove_seminorm.mp ha α β) ⟨K, rfl⟩)

@[simp]
theorem uniformSeminorm_spatialDeriv (j : Fin n) (α β : List (Fin n)) (a : Symbol n V W m) :
    uniformSeminorm α β (Symbol.spatialDeriv j a) = uniformSeminorm (α ++ [j]) β a := by
  simp only [uniformSeminorm, Symbol.seminorm_spatialDeriv]

@[simp]
theorem uniformSeminorm_frequencyDeriv (j : Fin n) (α β : List (Fin n)) (a : Symbol n V W m) :
    uniformSeminorm α β (Symbol.frequencyDeriv j a) = uniformSeminorm α (β ++ [j]) a := by
  simp only [uniformSeminorm, Symbol.seminorm_frequencyDeriv]

theorem uniformSeminorm_comp_le {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] {m' : ℝ}
    (α β : List (Fin n)) {b : Symbol n W U m'} {a : Symbol n V W m}
    (hb : b.IsUniform) (ha : a.IsUniform) :
    uniformSeminorm α β (b.comp a) ≤
      (β.sublists'.revzip.map fun t ↦ (α.sublists'.revzip.map fun s ↦
        uniformSeminorm s.1 t.1 b * uniformSeminorm s.2 t.2 a).sum).sum := by
  refine csSup_le (Set.range_nonempty _) fun _ ⟨K, hK⟩ ↦ hK ▸ ?_
  refine (Symbol.seminorm_comp_le K α β b a).trans (List.sum_le_sum fun t _ ↦
    List.sum_le_sum fun s _ ↦ ?_)
  exact mul_le_mul
    (le_csSup (Symbol.isUniform_iff_bddAbove_seminorm.mp hb s.1 t.1) ⟨K, rfl⟩)
    (le_csSup (Symbol.isUniform_iff_bddAbove_seminorm.mp ha s.2 t.2) ⟨K, rfl⟩)
    (apply_nonneg _ _) (uniformSeminorm_nonneg s.1 t.1 hb)

theorem seminorm_le_uniformSeminorm (K : Compacts (CoordinateSpace n)) (α β : List (Fin n))
    {a : Symbol n V W m} (ha : a.IsUniform) :
    Symbol.seminorm K α β a ≤ uniformSeminorm α β a :=
  le_csSup (Symbol.isUniform_iff_bddAbove_seminorm.mp ha α β) ⟨K, rfl⟩

/-- For a spatially constant symbol `a`, `uniformSeminorm α β a` vanishes when `α ≠ []`. -/
theorem IsSpatialConst.uniformSeminorm_eq_zero_of_ne {a : Symbol n V W m} (ha : IsSpatialConst a)
    {α : List (Fin n)} (hα : α ≠ []) (β : List (Fin n)) :
    uniformSeminorm α β a = 0 :=
  le_antisymm (uniformSeminorm_le_bound α β a le_rfl fun x ξ ↦ by
    rw [ha.mixedDeriv_eq_zero hα β x ξ, norm_zero, zero_mul])
    (uniformSeminorm_nonneg α β ha.isUniform)

/-- For a spatially constant symbol `a`, `uniformSeminorm [] β a = Symbol.seminorm {0} [] β a`. -/
theorem IsSpatialConst.uniformSeminorm_nil_eq {a : Symbol n V W m} (ha : IsSpatialConst a)
    (β : List (Fin n)) :
    uniformSeminorm [] β a = Symbol.seminorm {0} [] β a :=
  le_antisymm
    (csSup_le (Set.range_nonempty _) fun _ ⟨K, hK⟩ ↦ hK ▸ ha.seminorm_le_singleton K β)
    (le_csSup (Symbol.isUniform_iff_bddAbove_seminorm.mp ha.isUniform [] β) ⟨{0}, rfl⟩)

end UniformSeminorm

section TimeDependentFamilies

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {m : ℝ}

/-- Continuity of a time-dependent symbol family `a : ℝ → Symbol n V W m` on `S ⊆ ℝ` with respect
to the global uniform symbol seminorms (`C(S, S^m_{\mathrm{unif}})`). -/
def ContinuousOnUniform (S : Set ℝ) (a : ℝ → Symbol n V W m) : Prop :=
  (∀ t ∈ S, (a t).IsUniform) ∧
  ∀ α β : List (Fin n), ∀ t₀ ∈ S,
    Tendsto (fun t ↦ uniformSeminorm α β (a t - a t₀)) (𝓝[S] t₀) (𝓝 0)

@[simp, grind =]
theorem continuousOnUniform_iff (S : Set ℝ) (a : ℝ → Symbol n V W m) :
    ContinuousOnUniform S a ↔
      (∀ t ∈ S, (a t).IsUniform) ∧
      ∀ α β : List (Fin n), ∀ t₀ ∈ S,
        Tendsto (fun t ↦ uniformSeminorm α β (a t - a t₀)) (𝓝[S] t₀) (𝓝 0) :=
  Iff.rfl

private theorem isUniform_neg {a : Symbol n V W m} (ha : a.IsUniform) : (-a).IsUniform := by
  rw [show (-a : Symbol n V W m) = (-1 : ℂ) • a from (neg_one_smul ℂ a).symm]
  exact ha.smul (-1)

private theorem isUniform_sub {a b : Symbol n V W m} (ha : a.IsUniform) (hb : b.IsUniform) :
    (a - b).IsUniform :=
  sub_eq_add_neg a b ▸ ha.add (isUniform_neg hb)

theorem ContinuousOnUniform.isUniform {S : Set ℝ} {a : ℝ → Symbol n V W m}
    (ha : ContinuousOnUniform S a) {t : ℝ} (ht : t ∈ S) : (a t).IsUniform :=
  ha.1 t ht

/-- Uniform-in-`x` symbol continuity implies continuity in the local `Symbol` topology. -/
theorem ContinuousOnUniform.continuousOn {S : Set ℝ} {a : ℝ → Symbol n V W m}
    (ha : ContinuousOnUniform S a) : ContinuousOn a S := by
  intro t₀ ht₀
  rw [ContinuousWithinAt, Symbol.withSeminorms.tendsto_nhds]
  rintro ⟨K, α, β⟩ ε hε
  filter_upwards [(ha.2 α β t₀ ht₀).eventually (gt_mem_nhds hε), self_mem_nhdsWithin] with t ht htS
  rw [Symbol.seminormFamily_apply]
  exact (seminorm_le_uniformSeminorm K α β (isUniform_sub (ha.1 t htS) (ha.1 t₀ ht₀))).trans_lt ht

/-- Constant symbol families are uniformly continuous on any set `S`. -/
theorem continuousOnUniform_const (S : Set ℝ) {a₀ : Symbol n V W m} (ha₀ : a₀.IsUniform) :
    ContinuousOnUniform S (fun _ ↦ a₀) :=
  ⟨fun _ _ ↦ ha₀, fun α β _ _ ↦ by simp [tendsto_const_nhds]⟩

/-- Zero symbol family is uniformly continuous. -/
theorem continuousOnUniform_zero (S : Set ℝ) :
    ContinuousOnUniform S (fun _ : ℝ ↦ (0 : Symbol n V W m)) :=
  continuousOnUniform_const S Symbol.isUniform_zero

/-- Restricting `ContinuousOnUniform` to a subset. -/
theorem ContinuousOnUniform.mono {S T : Set ℝ} {a : ℝ → Symbol n V W m}
    (ha : ContinuousOnUniform T a) (hST : S ⊆ T) : ContinuousOnUniform S a :=
  ⟨fun t ht ↦ ha.1 t (hST ht),
    fun α β t₀ ht₀ ↦ (ha.2 α β t₀ (hST ht₀)).mono_left (nhdsWithin_mono t₀ hST)⟩

/-- `ContinuousOnUniform` is closed under addition. -/
theorem ContinuousOnUniform.add {S : Set ℝ} {a b : ℝ → Symbol n V W m}
    (ha : ContinuousOnUniform S a) (hb : ContinuousOnUniform S b) :
    ContinuousOnUniform S (fun t ↦ a t + b t) := by
  refine ⟨fun t ht ↦ (ha.1 t ht).add (hb.1 t ht), fun α β t₀ ht₀ ↦ ?_⟩
  refine squeeze_zero' (eventually_mem_nhdsWithin.mono fun t ht ↦
    uniformSeminorm_nonneg α β (isUniform_sub ((ha.1 t ht).add (hb.1 t ht))
      ((ha.1 t₀ ht₀).add (hb.1 t₀ ht₀)))) (eventually_mem_nhdsWithin.mono fun t ht ↦ ?_)
      (by simpa using (ha.2 α β t₀ ht₀).add (hb.2 α β t₀ ht₀))
  rw [add_sub_add_comm]
  exact uniformSeminorm_add_le α β (isUniform_sub (ha.1 t ht) (ha.1 t₀ ht₀))
    (isUniform_sub (hb.1 t ht) (hb.1 t₀ ht₀))

/-- `ContinuousOnUniform` is closed under negation. -/
theorem ContinuousOnUniform.neg {S : Set ℝ} {a : ℝ → Symbol n V W m}
    (ha : ContinuousOnUniform S a) :
    ContinuousOnUniform S (fun t ↦ -a t) := by
  refine ⟨fun t ht ↦ isUniform_neg (ha.1 t ht), fun α β t₀ ht₀ ↦ ?_⟩
  have h : (fun t ↦ uniformSeminorm α β (-a t - -a t₀)) =
      fun t ↦ uniformSeminorm α β (a t - a t₀) := by
    ext t
    rw [show -a t - -a t₀ = -(a t - a t₀) by abel, uniformSeminorm_neg]
  rw [h]
  exact ha.2 α β t₀ ht₀

/-- `ContinuousOnUniform` is closed under subtraction. -/
theorem ContinuousOnUniform.sub {S : Set ℝ} {a b : ℝ → Symbol n V W m}
    (ha : ContinuousOnUniform S a) (hb : ContinuousOnUniform S b) :
    ContinuousOnUniform S (fun t ↦ a t - b t) := by
  simpa only [sub_eq_add_neg] using ha.add hb.neg

/-- `ContinuousOnUniform` is closed under finite sums. -/
theorem ContinuousOnUniform.sum {ι : Type*} (I : Finset ι) {S : Set ℝ}
    {a : ι → ℝ → Symbol n V W m} (ha : ∀ i ∈ I, ContinuousOnUniform S (a i)) :
    ContinuousOnUniform S (fun t ↦ ∑ i ∈ I, a i t) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using continuousOnUniform_zero (n := n) (V := V) (W := W) (m := m) S
  | insert i₀ I hi₀ ih =>
    simp only [Finset.sum_insert hi₀]
    exact (ha i₀ (Finset.mem_insert_self i₀ I)).add
      (ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))

/-- `ContinuousOnUniform` is closed under scalar multiplication by a continuous scalar function. -/
theorem ContinuousOnUniform.smul {S : Set ℝ} {c : ℝ → ℂ} {a : ℝ → Symbol n V W m}
    (hc : ContinuousOn c S) (ha : ContinuousOnUniform S a) :
    ContinuousOnUniform S (fun t ↦ c t • a t) := by
  refine ⟨fun t ht ↦ (ha.1 t ht).smul (c t), fun α β t₀ ht₀ ↦ ?_⟩
  have hc_lim : Tendsto (fun t ↦ ‖c t - c t₀‖ * uniformSeminorm α β (a t₀) +
      ‖c t‖ * uniformSeminorm α β (a t - a t₀)) (𝓝[S] t₀) (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ ‖c t - c t₀‖) (𝓝[S] t₀) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (hc t₀ ht₀)
    have h2 : Tendsto (fun t ↦ ‖c t‖) (𝓝[S] t₀) (𝓝 ‖c t₀‖) := (hc t₀ ht₀).norm
    simpa using (h1.mul_const (uniformSeminorm α β (a t₀))).add (h2.mul (ha.2 α β t₀ ht₀))
  refine squeeze_zero' (eventually_mem_nhdsWithin.mono fun t ht ↦
    uniformSeminorm_nonneg α β (isUniform_sub ((ha.1 t ht).smul (c t))
      ((ha.1 t₀ ht₀).smul (c t₀)))) (eventually_mem_nhdsWithin.mono fun t ht ↦ ?_) hc_lim
  have hsplit : c t • a t - c t₀ • a t₀ = (c t - c t₀) • a t₀ + c t • (a t - a t₀) := by
    rw [sub_smul, smul_sub]
    abel
  rw [hsplit]
  exact (uniformSeminorm_add_le α β ((ha.1 t₀ ht₀).smul _)
    ((isUniform_sub (ha.1 t ht) (ha.1 t₀ ht₀)).smul _)).trans
    (add_le_add (uniformSeminorm_smul_le α β _ (ha.1 t₀ ht₀))
      (uniformSeminorm_smul_le α β _ (isUniform_sub (ha.1 t ht) (ha.1 t₀ ht₀))))

/-- `ContinuousOnUniform` is preserved under symbol-order inclusions `m ≤ m'`. -/
theorem ContinuousOnUniform.inclusion {m' : ℝ} (hm : m ≤ m') {S : Set ℝ}
    {a : ℝ → Symbol n V W m} (ha : ContinuousOnUniform S a) :
    ContinuousOnUniform S (fun t ↦ Symbol.inclusion hm (a t)) := by
  refine ⟨fun t ht ↦ (ha.1 t ht).inclusion hm, fun α β t₀ ht₀ ↦ ?_⟩
  refine squeeze_zero' (eventually_mem_nhdsWithin.mono fun t ht ↦
    uniformSeminorm_nonneg α β (isUniform_sub ((ha.1 t ht).inclusion hm)
      ((ha.1 t₀ ht₀).inclusion hm))) (eventually_mem_nhdsWithin.mono fun t ht ↦ ?_)
      (ha.2 α β t₀ ht₀)
  rw [← map_sub]
  exact uniformSeminorm_inclusion_le hm α β (isUniform_sub (ha.1 t ht) (ha.1 t₀ ht₀))

/-- `ContinuousOnUniform` is preserved under spatial derivatives. -/
theorem ContinuousOnUniform.spatialDeriv (j : Fin n) {S : Set ℝ}
    {a : ℝ → Symbol n V W m} (ha : ContinuousOnUniform S a) :
    ContinuousOnUniform S (fun t ↦ Symbol.spatialDeriv j (a t)) := by
  refine ⟨fun t ht ↦ (ha.1 t ht).spatialDeriv j, fun α β t₀ ht₀ ↦ ?_⟩
  have h : (fun t ↦ uniformSeminorm α β (Symbol.spatialDeriv j (a t) -
      Symbol.spatialDeriv j (a t₀))) =
      fun t ↦ uniformSeminorm (α ++ [j]) β (a t - a t₀) := by
    ext t
    rw [← map_sub, uniformSeminorm_spatialDeriv]
  rw [h]
  exact ha.2 (α ++ [j]) β t₀ ht₀

/-- `ContinuousOnUniform` is preserved under frequency derivatives. -/
theorem ContinuousOnUniform.frequencyDeriv (j : Fin n) {S : Set ℝ}
    {a : ℝ → Symbol n V W m} (ha : ContinuousOnUniform S a) :
    ContinuousOnUniform S (fun t ↦ Symbol.frequencyDeriv j (a t)) := by
  refine ⟨fun t ht ↦ (ha.1 t ht).frequencyDeriv j, fun α β t₀ ht₀ ↦ ?_⟩
  have h : (fun t ↦ uniformSeminorm α β (Symbol.frequencyDeriv j (a t) -
      Symbol.frequencyDeriv j (a t₀))) =
      fun t ↦ uniformSeminorm α (β ++ [j]) (a t - a t₀) := by
    ext t
    rw [← map_sub, uniformSeminorm_frequencyDeriv]
  rw [h]
  exact ha.2 α (β ++ [j]) t₀ ht₀

private theorem tendsto_uniformSeminorm_comp {ι U : Type*} [NormedAddCommGroup U]
    [NormedSpace ℂ U] {m' : ℝ} {l : Filter ι} {P : ι → Prop} (hP : ∀ᶠ i in l, P i)
    (α β : List (Fin n)) {b : ι → Symbol n W U m'} {a : ι → Symbol n V W m}
    (hbU : ∀ i, P i → (b i).IsUniform) (haU : ∀ i, P i → (a i).IsUniform)
    (h : ∀ s₁ t₁ s₂ t₂,
      Tendsto (fun i ↦ uniformSeminorm s₁ t₁ (b i) * uniformSeminorm s₂ t₂ (a i)) l (𝓝 0)) :
    Tendsto (fun i ↦ uniformSeminorm α β ((b i).comp (a i))) l (𝓝 0) := by
  refine squeeze_zero' (hP.mono fun i hi ↦ uniformSeminorm_nonneg α β ((hbU i hi).comp (haU i hi)))
    (hP.mono fun i hi ↦ uniformSeminorm_comp_le α β (hbU i hi) (haU i hi)) ?_
  have hsum := tendsto_list_sum (a := fun _ ↦ (0 : ℝ)) β.sublists'.revzip fun t _ ↦ by
    simpa using tendsto_list_sum (a := fun _ ↦ (0 : ℝ)) α.sublists'.revzip
      fun s _ ↦ h s.1 t.1 s.2 t.2
  simpa using hsum

/-- `ContinuousOnUniform` is closed under pointwise symbol composition `b(t) ∘ a(t)`. -/
theorem ContinuousOnUniform.comp {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] {m' : ℝ}
    {S : Set ℝ} {b : ℝ → Symbol n W U m'} {a : ℝ → Symbol n V W m}
    (hb : ContinuousOnUniform S b) (ha : ContinuousOnUniform S a) :
    ContinuousOnUniform S (fun t ↦ (b t).comp (a t)) := by
  refine ⟨fun t ht ↦ (hb.1 t ht).comp (ha.1 t ht), fun α β t₀ ht₀ ↦ ?_⟩
  have hmem : ∀ᶠ t in 𝓝[S] t₀, t ∈ S := eventually_mem_nhdsWithin
  have h₁ := tendsto_uniformSeminorm_comp hmem α β
    (b := fun t ↦ b t - b t₀) (a := fun t ↦ a t - a t₀)
    (fun t ht ↦ isUniform_sub (hb.1 t ht) (hb.1 t₀ ht₀))
    (fun t ht ↦ isUniform_sub (ha.1 t ht) (ha.1 t₀ ht₀))
    fun s₁ t₁ s₂ t₂ ↦ by simpa using (hb.2 s₁ t₁ t₀ ht₀).mul (ha.2 s₂ t₂ t₀ ht₀)
  have h₂ := tendsto_uniformSeminorm_comp hmem α β
    (b := fun t ↦ b t - b t₀) (a := fun _ ↦ a t₀)
    (fun t ht ↦ isUniform_sub (hb.1 t ht) (hb.1 t₀ ht₀)) (fun _ _ ↦ ha.1 t₀ ht₀)
    fun s₁ t₁ s₂ t₂ ↦ by
      simpa using (hb.2 s₁ t₁ t₀ ht₀).mul_const (uniformSeminorm s₂ t₂ (a t₀))
  have h₃ := tendsto_uniformSeminorm_comp hmem α β
    (b := fun _ ↦ b t₀) (a := fun t ↦ a t - a t₀)
    (fun _ _ ↦ hb.1 t₀ ht₀) (fun t ht ↦ isUniform_sub (ha.1 t ht) (ha.1 t₀ ht₀))
    fun s₁ t₁ s₂ t₂ ↦ by
      simpa using (ha.2 s₂ t₂ t₀ ht₀).const_mul (uniformSeminorm s₁ t₁ (b t₀))
  refine squeeze_zero' (hmem.mono fun t ht ↦
    uniformSeminorm_nonneg α β (isUniform_sub ((hb.1 t ht).comp (ha.1 t ht))
      ((hb.1 t₀ ht₀).comp (ha.1 t₀ ht₀)))) (hmem.mono fun t ht ↦ ?_)
      (by simpa using (h₁.add h₂).add h₃)
  have hdecomp : (b t).comp (a t) - (b t₀).comp (a t₀) =
      (b t - b t₀).comp (a t - a t₀) + (b t - b t₀).comp (a t₀) + (b t₀).comp (a t - a t₀) := by
    simp only [Symbol.sub_comp, Symbol.comp_sub]
    abel
  rw [hdecomp]
  have hu1 := (isUniform_sub (hb.1 t ht) (hb.1 t₀ ht₀)).comp
    (isUniform_sub (ha.1 t ht) (ha.1 t₀ ht₀))
  have hu2 := (isUniform_sub (hb.1 t ht) (hb.1 t₀ ht₀)).comp (ha.1 t₀ ht₀)
  have hu3 := (hb.1 t₀ ht₀).comp (isUniform_sub (ha.1 t ht) (ha.1 t₀ ht₀))
  exact (uniformSeminorm_add_le α β (hu1.add hu2) hu3).trans
    (add_le_add_left (uniformSeminorm_add_le α β hu1 hu2) _)

/-- For a family of spatially constant symbols, local `Symbol`-topology `ContinuousOn` implies
global `ContinuousOnUniform`. -/
theorem IsSpatialConst.continuousOnUniform_of_continuousOn {S : Set ℝ}
    {a : ℝ → Symbol n V W m} (hconst : ∀ t ∈ S, IsSpatialConst (a t))
    (hcont : ContinuousOn a S) : ContinuousOnUniform S a := by
  refine ⟨fun t ht ↦ (hconst t ht).isUniform, fun α β t₀ ht₀ ↦ ?_⟩
  have hmem : ∀ᶠ t in 𝓝[S] t₀, t ∈ S := eventually_mem_nhdsWithin
  rcases eq_or_ne α [] with rfl | hα
  · have hlim : Tendsto (fun t ↦ Symbol.seminorm {0} [] β (a t - a t₀)) (𝓝[S] t₀) (𝓝 0) := by
      have hsub_cont : ContinuousOn (fun t ↦ a t - a t₀) S :=
        hcont.sub (continuousOn_const (c := a t₀))
      have hc := ((Symbol.withSeminorms.continuous_seminorm ({0}, [], β)).comp_continuousOn
        hsub_cont) t₀ ht₀
      rw [ContinuousWithinAt] at hc
      simpa only [Function.comp_def, Symbol.seminormFamily_apply, sub_self, map_zero] using hc
    refine hlim.congr' (hmem.mono fun t ht ↦ ?_)
    exact ((hconst t ht).sub (hconst t₀ ht₀)).uniformSeminorm_nil_eq β |>.symm
  · refine tendsto_const_nhds.congr' (hmem.mono fun t ht ↦ ?_)
    exact (((hconst t ht).sub (hconst t₀ ht₀)).uniformSeminorm_eq_zero_of_ne hα β).symm

/-- Differentiability of a time-dependent uniform symbol family `a : ℝ → Symbol n V W m` within
`S ⊆ ℝ` with time derivative `da : ℝ → Symbol n V W m` (`C^1(S, S^m_{\mathrm{unif}})`):
both `a` and `da` belong to `C(S, S^m_{\mathrm{unif}})`, `(a τ).coefficient (x, ξ)` has derivative
`(da t).coefficient (x, ξ)` within `S` at every `t ∈ S`, and the difference quotients converge to
`da t₀` in every global uniform seminorm `uniformSeminorm α β`. -/
def HasTimeDerivWithinUniform (S : Set ℝ) (a da : ℝ → Symbol n V W m) : Prop :=
  ContinuousOnUniform S a ∧
  ContinuousOnUniform S da ∧
  (∀ t ∈ S, ∀ x ξ : CoordinateSpace n,
    HasDerivWithinAt (fun τ ↦ (a τ).coefficient (x, ξ)) ((da t).coefficient (x, ξ)) S t) ∧
  ∀ α β : List (Fin n), ∀ t₀ ∈ S,
    Tendsto (fun t ↦ uniformSeminorm α β (((t - t₀ : ℝ) : ℂ)⁻¹ • (a t - a t₀) - da t₀))
      (𝓝[S \ {t₀}] t₀) (𝓝 0)

@[simp, grind =]
theorem hasTimeDerivWithinUniform_iff (S : Set ℝ) (a da : ℝ → Symbol n V W m) :
    HasTimeDerivWithinUniform S a da ↔
      ContinuousOnUniform S a ∧
      ContinuousOnUniform S da ∧
      (∀ t ∈ S, ∀ x ξ : CoordinateSpace n,
        HasDerivWithinAt (fun τ ↦ (a τ).coefficient (x, ξ)) ((da t).coefficient (x, ξ)) S t) ∧
      ∀ α β : List (Fin n), ∀ t₀ ∈ S,
        Tendsto (fun t ↦ uniformSeminorm α β (((t - t₀ : ℝ) : ℂ)⁻¹ • (a t - a t₀) - da t₀))
          (𝓝[S \ {t₀}] t₀) (𝓝 0) :=
  Iff.rfl

theorem HasTimeDerivWithinUniform.continuousOnUniform {S : Set ℝ} {a da : ℝ → Symbol n V W m}
    (ha : HasTimeDerivWithinUniform S a da) : ContinuousOnUniform S a :=
  ha.1

theorem HasTimeDerivWithinUniform.continuousOnUniform_deriv {S : Set ℝ}
    {a da : ℝ → Symbol n V W m} (ha : HasTimeDerivWithinUniform S a da) :
    ContinuousOnUniform S da :=
  ha.2.1

/-- Time-constant uniform symbols have zero time derivative. -/
theorem hasTimeDerivWithinUniform_const (S : Set ℝ) {a₀ : Symbol n V W m} (ha₀ : a₀.IsUniform) :
    HasTimeDerivWithinUniform S (fun _ ↦ a₀) (fun _ ↦ 0) :=
  ⟨continuousOnUniform_const S ha₀, continuousOnUniform_zero S,
    fun _ _ _ _ ↦ by simpa using hasDerivWithinAt_const _ _ _,
    fun α β _ _ ↦ by simp [tendsto_const_nhds]⟩

/-- `HasTimeDerivWithinUniform` is closed under addition. -/
theorem HasTimeDerivWithinUniform.add {S : Set ℝ} {a da b db : ℝ → Symbol n V W m}
    (ha : HasTimeDerivWithinUniform S a da) (hb : HasTimeDerivWithinUniform S b db) :
    HasTimeDerivWithinUniform S (fun t ↦ a t + b t) (fun t ↦ da t + db t) := by
  refine ⟨ha.1.add hb.1, ha.2.1.add hb.2.1, fun t ht x ξ ↦ (ha.2.2.1 t ht x ξ).add
    (hb.2.2.1 t ht x ξ), fun α β t₀ ht₀ ↦ ?_⟩
  have hmem : ∀ᶠ t in 𝓝[S \ {t₀}] t₀, t ∈ S \ {t₀} := eventually_mem_nhdsWithin
  refine squeeze_zero' (hmem.mono fun t ht ↦ ?_) (hmem.mono fun t ht ↦ ?_)
    (by simpa only [add_zero] using (ha.2.2.2 α β t₀ ht₀).add (hb.2.2.2 α β t₀ ht₀))
  · exact uniformSeminorm_nonneg α β (isUniform_sub
      ((isUniform_sub ((ha.1.1 t ht.1).add (hb.1.1 t ht.1))
        ((ha.1.1 t₀ ht₀).add (hb.1.1 t₀ ht₀))).smul (((t - t₀ : ℝ) : ℂ)⁻¹))
      ((ha.2.1.1 t₀ ht₀).add (hb.2.1.1 t₀ ht₀)))
  · have hsplit : ((t - t₀ : ℝ) : ℂ)⁻¹ • (a t + b t - (a t₀ + b t₀)) - (da t₀ + db t₀) =
        (((t - t₀ : ℝ) : ℂ)⁻¹ • (a t - a t₀) - da t₀) +
          (((t - t₀ : ℝ) : ℂ)⁻¹ • (b t - b t₀) - db t₀) := by
      rw [add_sub_add_comm, smul_add]
      abel
    rw [hsplit]
    exact uniformSeminorm_add_le α β
      (isUniform_sub ((isUniform_sub (ha.1.1 t ht.1) (ha.1.1 t₀ ht₀)).smul (((t - t₀ : ℝ) : ℂ)⁻¹))
        (ha.2.1.1 t₀ ht₀))
      (isUniform_sub ((isUniform_sub (hb.1.1 t ht.1) (hb.1.1 t₀ ht₀)).smul (((t - t₀ : ℝ) : ℂ)⁻¹))
        (hb.2.1.1 t₀ ht₀))

/-- `HasTimeDerivWithinUniform` is closed under negation. -/
theorem HasTimeDerivWithinUniform.neg {S : Set ℝ} {a da : ℝ → Symbol n V W m}
    (ha : HasTimeDerivWithinUniform S a da) :
    HasTimeDerivWithinUniform S (fun t ↦ -a t) (fun t ↦ -da t) := by
  refine ⟨ha.1.neg, ha.2.1.neg, fun t ht x ξ ↦ (ha.2.2.1 t ht x ξ).neg, fun α β t₀ ht₀ ↦ ?_⟩
  have h : (fun t ↦ uniformSeminorm α β (((t - t₀ : ℝ) : ℂ)⁻¹ • (-a t - -a t₀) - -da t₀)) =
      fun t ↦ uniformSeminorm α β (((t - t₀ : ℝ) : ℂ)⁻¹ • (a t - a t₀) - da t₀) := by
    ext t
    have heq : ((t - t₀ : ℝ) : ℂ)⁻¹ • (-a t - -a t₀) - -da t₀ =
        -(((t - t₀ : ℝ) : ℂ)⁻¹ • (a t - a t₀) - da t₀) := by
      rw [show -a t - -a t₀ = -(a t - a t₀) by abel, smul_neg]
      abel
    rw [heq, uniformSeminorm_neg]
  rw [h]
  exact ha.2.2.2 α β t₀ ht₀

/-- `HasTimeDerivWithinUniform` is closed under subtraction. -/
theorem HasTimeDerivWithinUniform.sub {S : Set ℝ} {a da b db : ℝ → Symbol n V W m}
    (ha : HasTimeDerivWithinUniform S a da) (hb : HasTimeDerivWithinUniform S b db) :
    HasTimeDerivWithinUniform S (fun t ↦ a t - b t) (fun t ↦ da t - db t) := by
  simpa only [sub_eq_add_neg] using ha.add hb.neg

/-- `HasTimeDerivWithinUniform` is closed under finite sums. -/
theorem HasTimeDerivWithinUniform.sum {ι : Type*} (I : Finset ι) {S : Set ℝ}
    {a da : ι → ℝ → Symbol n V W m}
    (ha : ∀ i ∈ I, HasTimeDerivWithinUniform S (a i) (da i)) :
    HasTimeDerivWithinUniform S (fun t ↦ ∑ i ∈ I, a i t) (fun t ↦ ∑ i ∈ I, da i t) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa using hasTimeDerivWithinUniform_const S
      (Symbol.isUniform_zero : (0 : Symbol n V W m).IsUniform)
  | insert i₀ I hi₀ ih =>
    simp only [Finset.sum_insert hi₀]
    exact (ha i₀ (Finset.mem_insert_self i₀ I)).add
      (ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))

/-- `HasTimeDerivWithinUniform` for scalar-multiplied constant symbols `t ↦ c(t) • a₀`. -/
theorem hasTimeDerivWithinUniform_smul_const {S : Set ℝ} {c dc : ℝ → ℂ}
    (hc_cont : ContinuousOn c S) (hdc_cont : ContinuousOn dc S)
    (hc : ∀ t ∈ S, HasDerivWithinAt c (dc t) S t)
    {a₀ : Symbol n V W m} (ha₀ : a₀.IsUniform) :
    HasTimeDerivWithinUniform S (fun t ↦ c t • a₀) (fun t ↦ dc t • a₀) := by
  refine ⟨(continuousOnUniform_const S ha₀).smul hc_cont,
    (continuousOnUniform_const S ha₀).smul hdc_cont,
    fun t ht x ξ ↦ ?_, fun α β t₀ ht₀ ↦ ?_⟩
  · simpa only [Symbol.coefficient_smul, Pi.smul_apply] using
      (hc t ht).smul_const (a₀.coefficient (x, ξ))
  · have hmem : ∀ᶠ t in 𝓝[S \ {t₀}] t₀, t ∈ S \ {t₀} := eventually_mem_nhdsWithin
    have hq : Tendsto (fun t ↦ ‖((t - t₀ : ℝ) : ℂ)⁻¹ * (c t - c t₀) - dc t₀‖ *
        uniformSeminorm α β a₀) (𝓝[S \ {t₀}] t₀) (𝓝 0) := by
      have hd := hasDerivWithinAt_iff_tendsto_slope.mp (hc t₀ ht₀)
      have hd' : Tendsto (fun t ↦ ‖((t - t₀ : ℝ) : ℂ)⁻¹ * (c t - c t₀) - dc t₀‖)
          (𝓝[S \ {t₀}] t₀) (𝓝 0) := by
        refine (tendsto_iff_norm_sub_tendsto_zero.mp hd).congr fun t ↦ ?_
        simp only [slope_def_module, Complex.real_smul, Complex.ofReal_inv]
      simpa only [zero_mul] using hd'.mul_const (uniformSeminorm α β a₀)
    refine squeeze_zero' (hmem.mono fun t _ ↦ ?_) (hmem.mono fun t _ ↦ ?_) hq
    · exact uniformSeminorm_nonneg α β (isUniform_sub
        ((isUniform_sub (ha₀.smul _) (ha₀.smul _)).smul (((t - t₀ : ℝ) : ℂ)⁻¹)) (ha₀.smul _))
    · have hId : ((t - t₀ : ℝ) : ℂ)⁻¹ • (c t • a₀ - c t₀ • a₀) - dc t₀ • a₀ =
          (((t - t₀ : ℝ) : ℂ)⁻¹ * (c t - c t₀) - dc t₀) • a₀ := by
        rw [← sub_smul, smul_smul, ← sub_smul]
      rw [hId]
      exact uniformSeminorm_smul_le α β _ ha₀

/-- `HasTimeDerivWithinUniform` is preserved under symbol-order inclusions `m ≤ m'`. -/
theorem HasTimeDerivWithinUniform.inclusion {m' : ℝ} (hm : m ≤ m') {S : Set ℝ}
    {a da : ℝ → Symbol n V W m} (ha : HasTimeDerivWithinUniform S a da) :
    HasTimeDerivWithinUniform S (fun t ↦ Symbol.inclusion hm (a t))
      (fun t ↦ Symbol.inclusion hm (da t)) := by
  refine ⟨ha.1.inclusion hm, ha.2.1.inclusion hm, fun t ht x ξ ↦ ?_, fun α β t₀ ht₀ ↦ ?_⟩
  · simpa only [Symbol.coefficient_inclusion] using ha.2.2.1 t ht x ξ
  · have hmem : ∀ᶠ t in 𝓝[S \ {t₀}] t₀, t ∈ S \ {t₀} := eventually_mem_nhdsWithin
    refine squeeze_zero' (hmem.mono fun t ht ↦ ?_) (hmem.mono fun t ht ↦ ?_) (ha.2.2.2 α β t₀ ht₀)
    · exact uniformSeminorm_nonneg α β (isUniform_sub
        ((isUniform_sub ((ha.1.1 t ht.1).inclusion hm)
          ((ha.1.1 t₀ ht₀).inclusion hm)).smul (((t - t₀ : ℝ) : ℂ)⁻¹))
        ((ha.2.1.1 t₀ ht₀).inclusion hm))
    · have hlin : ((t - t₀ : ℝ) : ℂ)⁻¹ • (Symbol.inclusion hm (a t) -
          Symbol.inclusion hm (a t₀)) - Symbol.inclusion hm (da t₀) =
          Symbol.inclusion hm (((t - t₀ : ℝ) : ℂ)⁻¹ • (a t - a t₀) - da t₀) := by
        rw [← map_sub, ← map_smul, ← map_sub]
      rw [hlin]
      exact uniformSeminorm_inclusion_le hm α β
        (isUniform_sub ((isUniform_sub (ha.1.1 t ht.1) (ha.1.1 t₀ ht₀)).smul (((t - t₀ : ℝ) : ℂ)⁻¹))
          (ha.2.1.1 t₀ ht₀))

/-- **Product rule for `HasTimeDerivWithinUniform` under pointwise symbol composition**:
`d/dt (b(t) ∘ a(t)) = db(t) ∘ a(t) + b(t) ∘ da(t)`. -/
theorem HasTimeDerivWithinUniform.comp {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {m' : ℝ} {S : Set ℝ} {b db : ℝ → Symbol n W U m'} {a da : ℝ → Symbol n V W m}
    (hb : HasTimeDerivWithinUniform S b db) (ha : HasTimeDerivWithinUniform S a da) :
    HasTimeDerivWithinUniform S (fun t ↦ (b t).comp (a t))
      (fun t ↦ (db t).comp (a t) + (b t).comp (da t)) := by
  have hlim_all : ∀ α β : List (Fin n), ∀ t₀ ∈ S,
      Tendsto (fun τ ↦ uniformSeminorm α β (((τ - t₀ : ℝ) : ℂ)⁻¹ •
        ((b τ).comp (a τ) - (b t₀).comp (a t₀)) - ((db t₀).comp (a t₀) + (b t₀).comp (da t₀))))
        (𝓝[S \ {t₀}] t₀) (𝓝 0) := fun α β t₀ ht₀ ↦ by
    have hmem : ∀ᶠ τ in 𝓝[S \ {t₀}] t₀, τ ∈ S \ {t₀} := eventually_mem_nhdsWithin
    let qb : ℝ → Symbol n W U m' := fun t ↦ ((t - t₀ : ℝ) : ℂ)⁻¹ • (b t - b t₀) - db t₀
    let qa : ℝ → Symbol n V W m := fun t ↦ ((t - t₀ : ℝ) : ℂ)⁻¹ • (a t - a t₀) - da t₀
    have hqb_lim : ∀ s t, Tendsto (fun τ ↦ uniformSeminorm s t (qb τ))
        (𝓝[S \ {t₀}] t₀) (𝓝 0) := fun s t ↦ hb.2.2.2 s t t₀ ht₀
    have hqa_lim : ∀ s t, Tendsto (fun τ ↦ uniformSeminorm s t (qa τ))
        (𝓝[S \ {t₀}] t₀) (𝓝 0) := fun s t ↦ ha.2.2.2 s t t₀ ht₀
    have ha_diff_lim : ∀ s t, Tendsto (fun τ ↦ uniformSeminorm s t (a τ - a t₀))
        (𝓝[S \ {t₀}] t₀) (𝓝 0) :=
      fun s t ↦ (ha.1.2 s t t₀ ht₀).mono_left (nhdsWithin_mono t₀ sdiff_subset)
    have ha_lim : ∀ s t, Tendsto (fun τ ↦ uniformSeminorm s t (a τ))
        (𝓝[S \ {t₀}] t₀) (𝓝 (uniformSeminorm s t (a t₀))) := fun s t ↦ by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hmem.mono fun τ hτ ↦ ?_) (ha_diff_lim s t)
      rw [Real.norm_eq_abs, abs_le]
      have h1 : uniformSeminorm s t (a τ) ≤
          uniformSeminorm s t (a τ - a t₀) + uniformSeminorm s t (a t₀) := by
        simpa only [sub_add_cancel] using
          uniformSeminorm_add_le s t (isUniform_sub (ha.1.1 τ hτ.1) (ha.1.1 t₀ ht₀)) (ha.1.1 t₀ ht₀)
      have h2 : uniformSeminorm s t (a t₀) ≤
          uniformSeminorm s t (a τ - a t₀) + uniformSeminorm s t (a τ) := by
        have hsub : a t₀ = -(a τ - a t₀) + a τ := by abel
        have hle := uniformSeminorm_add_le s t
          (isUniform_neg (isUniform_sub (ha.1.1 τ hτ.1) (ha.1.1 t₀ ht₀))) (ha.1.1 τ hτ.1)
        simpa only [← hsub, uniformSeminorm_neg] using hle
      exact ⟨by linarith, by linarith⟩
    have hqbU : ∀ τ ∈ S \ {t₀}, (qb τ).IsUniform := fun τ hτ ↦
      isUniform_sub ((isUniform_sub (hb.1.1 τ hτ.1) (hb.1.1 t₀ ht₀)).smul (((τ - t₀ : ℝ) : ℂ)⁻¹))
        (hb.2.1.1 t₀ ht₀)
    have hqaU : ∀ τ ∈ S \ {t₀}, (qa τ).IsUniform := fun τ hτ ↦
      isUniform_sub ((isUniform_sub (ha.1.1 τ hτ.1) (ha.1.1 t₀ ht₀)).smul (((τ - t₀ : ℝ) : ℂ)⁻¹))
        (ha.2.1.1 t₀ ht₀)
    have h₁ := tendsto_uniformSeminorm_comp hmem α β
      (b := qb) (a := a) hqbU (fun τ hτ ↦ ha.1.1 τ hτ.1) fun s₁ t₁ s₂ t₂ ↦ by
        simpa only [zero_mul] using (hqb_lim s₁ t₁).mul (ha_lim s₂ t₂)
    have h₂ := tendsto_uniformSeminorm_comp hmem α β
      (b := fun _ ↦ db t₀) (a := fun τ ↦ a τ - a t₀)
      (fun _ _ ↦ hb.2.1.1 t₀ ht₀) (fun τ hτ ↦ isUniform_sub (ha.1.1 τ hτ.1) (ha.1.1 t₀ ht₀))
      fun s₁ t₁ s₂ t₂ ↦ by
        simpa only [mul_zero] using (ha_diff_lim s₂ t₂).const_mul (uniformSeminorm s₁ t₁ (db t₀))
    have h₃ := tendsto_uniformSeminorm_comp hmem α β
      (b := fun _ ↦ b t₀) (a := qa)
      (fun _ _ ↦ hb.1.1 t₀ ht₀) hqaU fun s₁ t₁ s₂ t₂ ↦ by
        simpa only [mul_zero] using (hqa_lim s₂ t₂).const_mul (uniformSeminorm s₁ t₁ (b t₀))
    refine squeeze_zero' (hmem.mono fun τ hτ ↦ ?_) (hmem.mono fun τ hτ ↦ ?_)
      (by simpa only [add_zero] using (h₁.add h₂).add h₃)
    · exact uniformSeminorm_nonneg α β (isUniform_sub
        ((isUniform_sub ((hb.1.1 τ hτ.1).comp (ha.1.1 τ hτ.1))
          ((hb.1.1 t₀ ht₀).comp (ha.1.1 t₀ ht₀))).smul (((τ - t₀ : ℝ) : ℂ)⁻¹))
        (((hb.2.1.1 t₀ ht₀).comp (ha.1.1 t₀ ht₀)).add ((hb.1.1 t₀ ht₀).comp (ha.2.1.1 t₀ ht₀))))
    · have hdecomp : ((τ - t₀ : ℝ) : ℂ)⁻¹ • ((b τ).comp (a τ) - (b t₀).comp (a t₀)) -
          ((db t₀).comp (a t₀) + (b t₀).comp (da t₀)) =
          (qb τ).comp (a τ) + (db t₀).comp (a τ - a t₀) + (b t₀).comp (qa τ) := by
        have hba : (b τ).comp (a τ) - (b t₀).comp (a t₀) =
            (b τ - b t₀).comp (a τ) + (b t₀).comp (a τ - a t₀) := by
          simp only [Symbol.sub_comp, Symbol.comp_sub]
          abel
        dsimp only [qb, qa]
        simp only [Symbol.sub_comp, Symbol.comp_sub, Symbol.smul_comp, Symbol.comp_smul,
          hba, smul_add]
        abel
      rw [hdecomp]
      have hu1 := (hqbU τ hτ).comp (ha.1.1 τ hτ.1)
      have hu2 := (hb.2.1.1 t₀ ht₀).comp (isUniform_sub (ha.1.1 τ hτ.1) (ha.1.1 t₀ ht₀))
      have hu3 := (hb.1.1 t₀ ht₀).comp (hqaU τ hτ)
      exact (uniformSeminorm_add_le α β (hu1.add hu2) hu3).trans
        (add_le_add_left (uniformSeminorm_add_le α β hu1 hu2) _)
  refine ⟨hb.1.comp ha.1, (hb.2.1.comp ha.1).add (hb.1.comp ha.2.1), fun t₀ ht₀ x ξ ↦ ?_, hlim_all⟩
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  have hmem : ∀ᶠ τ in 𝓝[S \ {t₀}] t₀, τ ∈ S \ {t₀} := eventually_mem_nhdsWithin
  let Wξ : ℝ := (1 + ‖ξ‖ ^ 2) ^ ((m' + m - ([] : List (Fin n)).length) / 2)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (hmem.mono fun τ hτ ↦ ?_)
    (by simpa only [zero_mul] using (hlim_all [] [] t₀ ht₀).mul_const Wξ)
  let R : Symbol n V U (m' + m) := ((τ - t₀ : ℝ) : ℂ)⁻¹ •
    ((b τ).comp (a τ) - (b t₀).comp (a t₀)) - ((db t₀).comp (a t₀) + (b t₀).comp (da t₀))
  have hRU : R.IsUniform := isUniform_sub
    ((isUniform_sub ((hb.1.1 τ hτ.1).comp (ha.1.1 τ hτ.1))
      ((hb.1.1 t₀ ht₀).comp (ha.1.1 t₀ ht₀))).smul (((τ - t₀ : ℝ) : ℂ)⁻¹))
    (((hb.2.1.1 t₀ ht₀).comp (ha.1.1 t₀ ht₀)).add ((hb.1.1 t₀ ht₀).comp (ha.2.1.1 t₀ ht₀)))
  have hcoeff : slope (fun τ ↦ ((b τ).comp (a τ)).coefficient (x, ξ)) t₀ τ -
      ((db t₀).comp (a t₀) + (b t₀).comp (da t₀)).coefficient (x, ξ) = R.coefficient (x, ξ) := by
    rw [slope_def_module, ← Complex.coe_smul, Complex.ofReal_inv]
    simp only [R, Symbol.coefficient_sub, Symbol.coefficient_smul, Pi.sub_apply, Pi.smul_apply]
  rw [hcoeff]
  simpa only [mixedDeriv_nil_nil] using le_uniformSeminorm [] [] hRU x ξ

end TimeDependentFamilies

/-! ### Operator-norm continuity and differentiability of spatially constant symbol families -/

section TimeDependentSobolevMap

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V] {m : ℝ}

/-- **Operator-norm continuity of `t ↦ sobolevMap s (a t)`** for spatially constant families
`a ∈ C(S, S^m_{\mathrm{unif}})`. -/
theorem ContinuousOnUniform.continuousOn_sobolevMap (s : ℝ) {S : Set ℝ}
    {a : ℝ → Symbol n V V m} (ha : ContinuousOnUniform S a)
    (hconst : ∀ t ∈ S, IsSpatialConst (a t)) (haU : ∀ t, (a t).IsUniform) :
    ContinuousOn (fun t ↦ sobolevMap s (a t) (haU t)) S := by
  intro t₀ ht₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hmem : ∀ᶠ t in 𝓝[S] t₀, t ∈ S := eventually_mem_nhdsWithin
  let C : ℝ := max 1 ((2 * π) ^ |m|)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (hmem.mono fun t ht ↦ ?_)
    (by simpa only [mul_zero] using (ha.2 [] [] t₀ ht₀).const_mul C)
  have hsub : sobolevMap s (a t) (haU t) - sobolevMap s (a t₀) (haU t₀) =
      sobolevMap s (a t - a t₀) ((hconst t ht).sub (hconst t₀ ht₀)).isUniform :=
    (sobolevMap_sub s (haU t) (haU t₀) _).symm
  rw [hsub]
  refine (norm_sobolevMap_le_of_isSpatialConst s (a t - a t₀)
    ((hconst t ht).sub (hconst t₀ ht₀))).trans ?_
  rw [← ((hconst t ht).sub (hconst t₀ ht₀)).uniformSeminorm_nil_eq []]

/-- **Operator-norm differentiability of `t ↦ sobolevMap s (a t)`** for spatially constant families
`a ∈ C^1(S, S^m_{\mathrm{unif}})`: the derivative within `S` at `t₀ ∈ S` is
`sobolevMap s (da t₀)` in the strong operator norm on `H^s →L[ℂ] H^{s - m}`. -/
theorem HasTimeDerivWithinUniform.hasDerivWithinAt_sobolevMap (s : ℝ) {S : Set ℝ}
    {a da : ℝ → Symbol n V V m} (ha : HasTimeDerivWithinUniform S a da)
    (hconst_a : ∀ t ∈ S, IsSpatialConst (a t)) (hconst_da : ∀ t ∈ S, IsSpatialConst (da t))
    (haU : ∀ t, (a t).IsUniform) {t₀ : ℝ} (ht₀ : t₀ ∈ S)
    (hdaU : (da t₀).IsUniform) :
    HasDerivWithinAt (fun t ↦ sobolevMap s (a t) (haU t))
      (sobolevMap s (da t₀) hdaU) S t₀ := by
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  have hmem : ∀ᶠ t in 𝓝[S \ {t₀}] t₀, t ∈ S \ {t₀} := eventually_mem_nhdsWithin
  let C : ℝ := max 1 ((2 * π) ^ |m|)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (hmem.mono fun t ht ↦ ?_)
    (by simpa only [mul_zero] using (ha.2.2.2 [] [] t₀ ht₀).const_mul C)
  have hsub_u : (a t - a t₀).IsUniform := ((hconst_a t ht.1).sub (hconst_a t₀ ht₀)).isUniform
  have hsmul_u : (((t - t₀ : ℝ) : ℂ)⁻¹ • (a t - a t₀)).IsUniform :=
    hsub_u.smul (((t - t₀ : ℝ) : ℂ)⁻¹)
  have hsc : IsSpatialConst (((t - t₀ : ℝ) : ℂ)⁻¹ • (a t - a t₀) - da t₀) :=
    (((hconst_a t ht.1).sub (hconst_a t₀ ht₀)).smul (((t - t₀ : ℝ) : ℂ)⁻¹)).sub
      (hconst_da t₀ ht₀)
  have hslope : slope (fun τ ↦ sobolevMap s (a τ) (haU τ)) t₀ t -
      sobolevMap s (da t₀) hdaU =
      sobolevMap s (((t - t₀ : ℝ) : ℂ)⁻¹ • (a t - a t₀) - da t₀) hsc.isUniform := by
    calc
      slope (fun τ ↦ sobolevMap s (a τ) (haU τ)) t₀ t - sobolevMap s (da t₀) hdaU
        = ((t - t₀ : ℝ) : ℂ)⁻¹ • (sobolevMap s (a t) (haU t) - sobolevMap s (a t₀) (haU t₀)) -
            sobolevMap s (da t₀) hdaU := by
          rw [slope_def_module, ← Complex.coe_smul, Complex.ofReal_inv]
      _ = ((t - t₀ : ℝ) : ℂ)⁻¹ • sobolevMap s (a t - a t₀) hsub_u -
            sobolevMap s (da t₀) hdaU := by
          rw [sobolevMap_sub s (haU t) (haU t₀) hsub_u]
      _ = sobolevMap s (((t - t₀ : ℝ) : ℂ)⁻¹ • (a t - a t₀)) hsmul_u -
            sobolevMap s (da t₀) hdaU := by
          rw [← sobolevMap_smul s (((t - t₀ : ℝ) : ℂ)⁻¹) hsub_u]
      _ = sobolevMap s (((t - t₀ : ℝ) : ℂ)⁻¹ • (a t - a t₀) - da t₀) hsc.isUniform :=
          (sobolevMap_sub s hsmul_u hdaU hsc.isUniform).symm
  rw [hslope]
  refine (norm_sobolevMap_le_of_isSpatialConst s _ hsc).trans ?_
  rw [← hsc.uniformSeminorm_nil_eq []]

end TimeDependentSobolevMap

/-! ### Smooth Sobolev intersection `H^∞(ℝⁿ, V)` and smooth `C^∞` embedding -/

section SmoothSobolev

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- Smooth Sobolev membership `u ∈ H^∞(ℝⁿ, V) = ⋂_{s ∈ ℝ} H^s(ℝⁿ, V)` on tempered distributions. -/
def MemSmoothSobolev (u : 𝓢'(CoordinateSpace n, V)) : Prop :=
  ∀ s : ℝ, MemSobolev s 2 u

@[simp, grind =]
theorem memSmoothSobolev_iff {u : 𝓢'(CoordinateSpace n, V)} :
    MemSmoothSobolev u ↔ ∀ s : ℝ, MemSobolev s 2 u :=
  Iff.rfl

theorem memSmoothSobolev_zero : MemSmoothSobolev (0 : 𝓢'(CoordinateSpace n, V)) :=
  fun s ↦ memSobolev_fun_zero (E := CoordinateSpace n) (F := V) s 2

/-- Every Schwartz function belongs to `H^∞(ℝⁿ, V)` (hence in particular every `C_c^∞` function). -/
theorem schwartzMap_memSmoothSobolev (φ : 𝓢(CoordinateSpace n, V)) :
    MemSmoothSobolev (φ : 𝓢'(CoordinateSpace n, V)) :=
  fun _ ↦ φ.memSobolev

theorem MemSmoothSobolev.add {u v : 𝓢'(CoordinateSpace n, V)}
    (hu : MemSmoothSobolev u) (hv : MemSmoothSobolev v) : MemSmoothSobolev (u + v) :=
  fun s ↦ (hu s).add (hv s)

theorem MemSmoothSobolev.sub {u v : 𝓢'(CoordinateSpace n, V)}
    (hu : MemSmoothSobolev u) (hv : MemSmoothSobolev v) : MemSmoothSobolev (u - v) :=
  fun s ↦ (hu s).sub (hv s)

theorem MemSmoothSobolev.smul (c : ℂ) {u : 𝓢'(CoordinateSpace n, V)}
    (hu : MemSmoothSobolev u) : MemSmoothSobolev (c • u) :=
  fun s ↦ (hu s).smul c

theorem MemSmoothSobolev.lineDerivOp (v : CoordinateSpace n) {u : 𝓢'(CoordinateSpace n, V)}
    (hu : MemSmoothSobolev u) : MemSmoothSobolev (∂_{v} u) :=
  fun s ↦ by simpa using (hu (s + 1)).lineDerivOp (m := v)

/-- Projection of `u ∈ H^∞(ℝⁿ, V)` into `H^s(ℝⁿ, V)` at any real order `s`. -/
def MemSmoothSobolev.toBessel (s : ℝ) {u : 𝓢'(CoordinateSpace n, V)}
    (hu : MemSmoothSobolev u) : H^{s}(CoordinateSpace n, V) :=
  (hu s).toBesselPotentialSpace

@[simp, grind =]
theorem MemSmoothSobolev.toDistr_toBessel (s : ℝ) {u : 𝓢'(CoordinateSpace n, V)}
    (hu : MemSmoothSobolev u) : (hu.toBessel s).toDistr = u :=
  MemSobolev.toBesselPotentialSpace_toDistr (hu s)

/-- Compatibility of `MemSmoothSobolev.toBessel` across Sobolev inclusions `s₁ ≤ s₂`. -/
theorem MemSmoothSobolev.inclusion_toBessel {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    {u : 𝓢'(CoordinateSpace n, V)} (hu : MemSmoothSobolev u) :
    BesselPotentialSpace.inclusion hs (hu.toBessel s₂) = hu.toBessel s₁ := by
  apply BesselPotentialSpace.ext
  simp

/-- Uniform pseudodifferential operators preserve `H^∞(ℝⁿ, V)`. -/
theorem MemSmoothSobolev.sobolevMap [FiniteDimensional ℂ V] {m : ℝ} (a : Symbol n V V m)
    (ha : a.IsUniform) {u : 𝓢'(CoordinateSpace n, V)} (hu : MemSmoothSobolev u)
    {v : 𝓢'(CoordinateSpace n, V)}
    (hv : ∀ s : ℝ, (PseudodifferentialHyperbolic.sobolevMap (s + m) a ha
      (hu.toBessel (s + m))).toDistr = v) :
    MemSmoothSobolev v := fun s ↦ by
  rw [← hv s]
  exact (PseudodifferentialHyperbolic.sobolevMap (s + m) a ha
    (hu.toBessel (s + m))).memSobolev_toDistr.mono (by linarith)

/-- **Sobolev `H^∞ ↪ C^∞` smooth embedding**: every `u ∈ H^∞(ℝⁿ, V)` is represented almost
everywhere (with respect to its `L² = H^0` projection) by a unique smooth function
`g ∈ C^∞(ℝⁿ, V)`. -/
theorem MemSmoothSobolev.exists_contDiff_infty_ae_eq {u : 𝓢'(CoordinateSpace n, V)}
    (hu : MemSmoothSobolev u) :
    ∃ g : CoordinateSpace n → V, ContDiff ℝ ∞ g ∧ (hu.toBessel 0).toLp =ᵐ[volume] g := by
  set u₀ : Lp V 2 (volume : Measure (CoordinateSpace n)) := (hu.toBessel 0).toLp
  have hu₀_distr : (u₀ : 𝓢'(CoordinateSpace n, V)) = u := by
    have hb := (hu.toBessel 0).bessel_toDistr_eq_toLp
    rw [TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply,
      hu.toDistr_toBessel] at hb
    exact hb.symm
  have hex : ∀ k : ℕ, ∃ g : CoordinateSpace n → V, ContDiff ℝ k g ∧ u₀ =ᵐ[volume] g := fun k ↦ by
    let s : ℝ := (Module.finrank ℝ (CoordinateSpace n) : ℝ) + (k : ℝ) + 1
    have hs : (Module.finrank ℝ (CoordinateSpace n) : ℝ) + 2 * (k : ℝ) < 2 * s := by
      dsimp [s]; linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ (CoordinateSpace n))]
    have hmem : MemSobolev s 2 (u₀ : 𝓢'(CoordinateSpace n, V)) := hu₀_distr.symm ▸ hu s
    exact hmem.exists_contDiff_ae_eq hs
  obtain ⟨g₀, hg₀_cd, hg₀_ae⟩ := hex 0
  refine ⟨g₀, contDiff_infty.mpr fun k ↦ ?_, hg₀_ae⟩
  obtain ⟨gk, hgk_cd, hgk_ae⟩ := hex k
  have hae : g₀ =ᵐ[volume] gk := hg₀_ae.symm.trans hgk_ae
  have heq : g₀ = gk := (hg₀_cd.continuous.ae_eq_iff_eq volume hgk_cd.continuous).mp hae
  rwa [heq]

end SmoothSobolev

end PseudodifferentialHyperbolic
