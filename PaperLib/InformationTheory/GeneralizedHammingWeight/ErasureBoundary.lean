module

public import PaperLib.InformationTheory.GeneralizedHammingWeight.Hierarchy
public import PaperLib.Probability.Percolation.TransitiveSharpThreshold
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import TauCeti.InformationTheory.Coding.Additive.Equivalence

import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Erasure Subcodes, Downward Boundaries, and Transitive Bit-Erasure Thresholds

This module develops the connection between generalized Hamming weights of linear codes over an
arbitrary field and sharp threshold bounds for Bernoulli erasure patterns under standard Lean
axioms:

1. **Unit-interval `OrderIso` area identity (`MeasureTheory`)**: for any continuous order
   automorphism `e : unitInterval ≃o unitInterval`, integrating `e.symm` and `e` over `[0, 1]`
   sums to `1` (`MeasureTheory.integral_orderIso_unitInterval_symm_add_eq_one`), yielding the
   horizontal-vs.-vertical area difference formula
   `MeasureTheory.integral_orderIso_unitInterval_symm_sub_eq`.
2. **Erasure subcodes and monotone erasure events (`TauCeti.LinearCode`)**: the erasure subcode
   `TauCeti.LinearCode.erasureSubcode C ω` of codewords supported on `{i | ω i = true}`, its
   dimension-threshold upper set `TauCeti.LinearCode.erasureDimEvent C r`, and the intrinsic and
   extrinsic bit-erasure events `TauCeti.LinearCode.bitErasureEvent C i` and
   `TauCeti.LinearCode.extrinsicBitErasureEvent C i`.
3. **Tillich–Zémor boundary and threshold-curve area bound**: the exact identification of the
   positive downward boundary of `erasureDimEvent C r` with configurations of residual dimension
   `r`, the Tillich–Zémor lower bound `d_r(C) ≤ minPosDownBoundarySize (C.erasureDimEvent r)`,
   the inverse-threshold order isomorphism `TauCeti.LinearCode.erasureThresholdEquiv`, and the
   area gap inequality `∫₀¹ (e_{r+1}⁻¹(α) - e_r⁻¹(α)) dα ≤ 1 / d_r(C)`.
4. **KKMPS 2-transitive bit-erasure decay and concrete witness**: stabilizer transitivity on
   `{i}ᶜ` under a 2-transitive permutation automorphism group yields exponential decay of
   extrinsic and total bit-erasure probabilities below the half-threshold `pStar`, existence of
   `pStar ∈ (0, 1)` for transitive proper nonzero codes, and a concrete `[4, 3, 2]_2`
   single-parity-check witness.

## Main declarations

* `MeasureTheory.integral_orderIso_unitInterval_symm_add_eq_one`,
  `MeasureTheory.integral_orderIso_unitInterval_symm_sub_eq`: unit-interval inverse-curve
  integral identities.
* `TauCeti.LinearCode.erasureSubcode`, `TauCeti.LinearCode.erasureDimEvent`,
  `TauCeti.LinearCode.bitErasureEvent`, `TauCeti.LinearCode.extrinsicBitErasureEvent`:
  erasure subcodes and Boolean monotone erasure events.
* `TauCeti.LinearCode.tillichZemor_le_minPosDownBoundarySize`,
  `TauCeti.LinearCode.erasureThresholdEquiv`,
  `TauCeti.LinearCode.integral_erasureThresholdEquiv_symm_sub_le`: Tillich–Zémor downward
  boundary bound and inverse-threshold area gap inequality.
* `TauCeti.LinearCode.extrinsicBitErasure_prob_le_of_isMultiplyPretransitive`,
  `TauCeti.LinearCode.bitErasure_prob_le_of_isMultiplyPretransitive`,
  `TauCeti.LinearCode.exists_extrinsicBitThreshold_eq_half`: KKMPS 2-transitive bit-erasure
  exponential decay and threshold existence.
* `InformationTheory.Coding.exists_erasureBoundary_spc_four_witness`: concrete non-degenerate
  witness on `singleParityCheckCode (ZMod 2) (Fin 4)`.

## References

* Henry D. Pfister, Oscar Sprumont, Gilles Zémor, *From Bit to Block: Decoding on Erasure
  Channels*, arXiv:2501.05748 (2025) (source licensed under CC BY 4.0).
-/

public section

/-! ### Section 1: Unit-interval inverse-curve area identities -/

namespace MeasureTheory

private lemma continuous_orderIso_symm {e : unitInterval ≃o unitInterval}
    (he : Continuous e) : Continuous e.symm := by
  let h : unitInterval ≃ₜ unitInterval := Continuous.homeoOfEquivCompactToT2 he
  exact h.continuous_symm

private lemma intervalIntegrable_unitInterval_projIcc {f : unitInterval → unitInterval}
    (hf : Continuous f) :
    IntervalIntegrable (fun x : ℝ ↦ ((f (Set.projIcc 0 1 zero_le_one x) : unitInterval) : ℝ))
      volume (0 : ℝ) 1 := by
  refine Continuous.intervalIntegrable ?_ 0 1
  exact continuous_subtypeVal.comp (hf.comp continuous_projIcc)

/-- **Unit-interval inverse-curve area identity**: for any continuous order automorphism
`e : unitInterval ≃o unitInterval`, the sum of the `[0, 1]` integrals of `e.symm` and `e`
equals `1`. -/
theorem integral_orderIso_unitInterval_symm_add_eq_one
    {e : unitInterval ≃o unitInterval} (he : Continuous e) :
    (∫ α in (0 : ℝ)..1,
        ((e.symm (Set.projIcc 0 1 zero_le_one α) : unitInterval) : ℝ)) +
      (∫ p in (0 : ℝ)..1,
        ((e (Set.projIcc 0 1 zero_le_one p) : unitInterval) : ℝ)) = 1 := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    simp only [μ, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
    exact ENNReal.one_lt_top⟩
  let φ : ℝ → ℝ := fun p ↦ ((e (Set.projIcc 0 1 zero_le_one p) : unitInterval) : ℝ)
  let ψ : ℝ → ℝ := fun α ↦ ((e.symm (Set.projIcc 0 1 zero_le_one α) : unitInterval) : ℝ)
  have hφ_cont : Continuous φ := continuous_subtypeVal.comp (he.comp continuous_projIcc)
  have hψ_cont : Continuous ψ :=
    continuous_subtypeVal.comp ((continuous_orderIso_symm he).comp continuous_projIcc)
  let S : Set (ℝ × ℝ) := {x : ℝ × ℝ | x.2 ≤ φ x.1}
  have hS_meas : MeasurableSet S :=
    (isClosed_le continuous_snd (hφ_cont.comp continuous_fst)).measurableSet
  have hS_int : Integrable (S.indicator (fun _ ↦ (1 : ℝ))) (μ.prod μ) :=
    (integrable_const (1 : ℝ)).indicator hS_meas
  have hFubini := integral_prod_symm (S.indicator (fun _ ↦ (1 : ℝ))) hS_int
  rw [integral_prod _ hS_int] at hFubini
  have hLHS : (∫ p, ∫ α, S.indicator (fun _ ↦ (1 : ℝ)) (p, α) ∂μ ∂μ) =
      ∫ p in (0 : ℝ)..1, φ p := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun p _ ↦ ?_
    have hp_val : φ p ∈ Set.Icc (0 : ℝ) 1 := (e (Set.projIcc 0 1 zero_le_one p)).property
    have hsec : ∫ α in Set.Icc (0 : ℝ) 1, S.indicator (fun _ ↦ (1 : ℝ)) (p, α) =
        ∫ α in Set.Icc (0 : ℝ) 1, (Set.Icc (0 : ℝ) (φ p)).indicator (fun _ ↦ (1 : ℝ)) α := by
      refine setIntegral_congr_fun measurableSet_Icc fun α hα ↦ ?_
      by_cases hle : α ≤ φ p
      · simp [S, hle, hα.1]
      · simp [S, hle]
    change ∫ α in Set.Icc (0 : ℝ) 1, S.indicator (fun _ ↦ (1 : ℝ)) (p, α) = φ p
    rw [hsec, setIntegral_indicator measurableSet_Icc,
      Set.inter_eq_right.mpr (Set.Icc_subset_Icc_right hp_val.2), setIntegral_const,
      Real.volume_real_Icc, sub_zero, max_eq_left hp_val.1, smul_eq_mul, mul_one]
  have hRHS : (∫ α, ∫ p, S.indicator (fun _ ↦ (1 : ℝ)) (p, α) ∂μ ∂μ) =
      1 - ∫ α in (0 : ℝ)..1, ψ α := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    have h1 : (1 : ℝ) - ∫ α in Set.Icc (0 : ℝ) 1, ψ α =
        ∫ α in Set.Icc (0 : ℝ) 1, (1 - ψ α) := by
      rw [integral_sub (integrableOn_const (hs := by simp [Real.volume_Icc]))
        (hψ_cont.continuousOn.integrableOn_Icc)]
      simp [Real.volume_real_Icc]
    rw [h1]
    refine setIntegral_congr_fun measurableSet_Icc fun α hα ↦ ?_
    have hα_val : ψ α ∈ Set.Icc (0 : ℝ) 1 := (e.symm (Set.projIcc 0 1 zero_le_one α)).property
    have hsec : ∫ p in Set.Icc (0 : ℝ) 1, S.indicator (fun _ ↦ (1 : ℝ)) (p, α) =
        ∫ p in Set.Icc (0 : ℝ) 1, (Set.Icc (ψ α) 1).indicator (fun _ ↦ (1 : ℝ)) p := by
      refine setIntegral_congr_fun measurableSet_Icc fun p hp ↦ ?_
      have hiff : α ≤ φ p ↔ ψ α ≤ p := by
        have h1 : (Set.projIcc 0 1 zero_le_one α : ℝ) = α := by
          rw [Set.projIcc_of_mem zero_le_one hα]
        have h2 : (Set.projIcc 0 1 zero_le_one p : ℝ) = p := by
          rw [Set.projIcc_of_mem zero_le_one hp]
        change α ≤ ((e (Set.projIcc 0 1 zero_le_one p) : unitInterval) : ℝ) ↔
          ((e.symm (Set.projIcc 0 1 zero_le_one α) : unitInterval) : ℝ) ≤ p
        conv_lhs => rw [← h1]
        conv_rhs => rw [← h2]
        rw [Subtype.coe_le_coe, Subtype.coe_le_coe, OrderIso.symm_apply_le]
      by_cases hle : α ≤ φ p
      · have hle' : ψ α ≤ p := hiff.mp hle
        simp [S, hle, hle', hp.2]
      · have hle' : ¬ ψ α ≤ p := fun h ↦ hle (hiff.mpr h)
        simp [S, hle, hle']
    change ∫ p in Set.Icc (0 : ℝ) 1, S.indicator (fun _ ↦ (1 : ℝ)) (p, α) = 1 - ψ α
    rw [hsec, setIntegral_indicator measurableSet_Icc,
      Set.inter_eq_right.mpr (Set.Icc_subset_Icc_left hα_val.1), setIntegral_const,
      Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hα_val.2), smul_eq_mul, mul_one]
  linarith

/-- **Horizontal vs. vertical area difference**: for any two continuous order automorphisms
`e₁ e₂ : unitInterval ≃o unitInterval`, the integral of `e₂.symm - e₁.symm` on `[0, 1]` equals
the integral of `e₁ - e₂` on `[0, 1]`. -/
theorem integral_orderIso_unitInterval_symm_sub_eq
    {e₁ e₂ : unitInterval ≃o unitInterval} (he₁ : Continuous e₁) (he₂ : Continuous e₂) :
    ∫ α in (0 : ℝ)..1,
        (((e₂.symm (Set.projIcc 0 1 zero_le_one α) : unitInterval) : ℝ) -
          ((e₁.symm (Set.projIcc 0 1 zero_le_one α) : unitInterval) : ℝ)) =
      ∫ p in (0 : ℝ)..1,
        (((e₁ (Set.projIcc 0 1 zero_le_one p) : unitInterval) : ℝ) -
          ((e₂ (Set.projIcc 0 1 zero_le_one p) : unitInterval) : ℝ)) := by
  have hi1 := intervalIntegrable_unitInterval_projIcc he₁
  have hi2 := intervalIntegrable_unitInterval_projIcc he₂
  have his1 := intervalIntegrable_unitInterval_projIcc (continuous_orderIso_symm he₁)
  have his2 := intervalIntegrable_unitInterval_projIcc (continuous_orderIso_symm he₂)
  rw [intervalIntegral.integral_sub his2 his1, intervalIntegral.integral_sub hi1 hi2]
  have h1 := integral_orderIso_unitInterval_symm_add_eq_one he₁
  have h2 := integral_orderIso_unitInterval_symm_add_eq_one he₂
  linarith

end MeasureTheory

/-! ### Section 2: Erasure subcodes and erasure events -/

namespace TauCeti.LinearCode

section ErasureSubcode

variable {R F ι : Type*}

/-- The erasure subcode `C.erasureSubcode ω` consists of all codewords in `C` vanishing on every
un-erased coordinate `i` with `ω i = false`. -/
def erasureSubcode [Semiring R] (C : LinearCode R ι) (ω : ι → Bool) : LinearCode R ι :=
  C ⊓ Submodule.pi {i : ι | ω i = false} fun _ ↦ (⊥ : Submodule R R)

/-- Definitional expansion of `erasureSubcode`. -/
theorem erasureSubcode_def [Semiring R] (C : LinearCode R ι) (ω : ι → Bool) :
    C.erasureSubcode ω =
      C ⊓ Submodule.pi {i : ι | ω i = false} fun _ ↦ (⊥ : Submodule R R) := by rfl

/-- A word belongs to `C.erasureSubcode ω` iff it belongs to `C` and vanishes wherever
`ω i = false` (equivalently, every nonzero coordinate has `ω i = true`). -/
@[simp, grind =]
theorem mem_erasureSubcode [Semiring R] {C : LinearCode R ι} {ω : ι → Bool} {c : ι → R} :
    c ∈ C.erasureSubcode ω ↔ c ∈ C ∧ ∀ i, c i ≠ 0 → ω i = true := by
  rw [erasureSubcode_def, Submodule.mem_inf, Submodule.mem_pi]
  constructor
  · rintro ⟨hc, hpi⟩
    refine ⟨hc, fun i hci ↦ ?_⟩
    cases hi : ω i
    · exact False.elim (hci (by simpa using hpi i hi))
    · rfl
  · rintro ⟨hc, hsupp⟩
    refine ⟨hc, fun i hi ↦ ?_⟩
    by_contra hci
    exact Bool.false_ne_true (Eq.trans hi.symm (hsupp i hci))

/-- Every erasure subcode is a subcode of `C`. -/
theorem erasureSubcode_le [Semiring R] (C : LinearCode R ι) (ω : ι → Bool) :
    C.erasureSubcode ω ≤ C := inf_le_left

/-- Erasure subcodes are monotone with respect to the erasure pattern `ω`. -/
theorem erasureSubcode_mono [Semiring R] (C : LinearCode R ι) {ω ω' : ι → Bool} (h : ω ≤ ω') :
    C.erasureSubcode ω ≤ C.erasureSubcode ω' := fun _ hc ↦ by
  rw [mem_erasureSubcode] at hc ⊢
  exact ⟨hc.1, fun i hci ↦ Bool.eq_true_of_true_le (hc.2 i hci ▸ h i)⟩

/-- With no erased coordinates (`ω = const false`), the erasure subcode is trivial (`⊥`). -/
@[simp]
theorem erasureSubcode_const_false [Semiring R] (C : LinearCode R ι) :
    C.erasureSubcode (fun _ ↦ false) = ⊥ := by
  ext c
  simp only [mem_erasureSubcode, Submodule.mem_bot]
  constructor
  · rintro ⟨_, hc⟩
    ext i
    by_contra hci
    exact Bool.false_ne_true (hc i hci)
  · rintro rfl
    exact ⟨C.zero_mem, fun _ h ↦ False.elim (h rfl)⟩

/-- When all coordinates are erased (`ω = const true`), the erasure subcode equals `C`. -/
@[simp]
theorem erasureSubcode_const_true [Semiring R] (C : LinearCode R ι) :
    C.erasureSubcode (fun _ ↦ true) = C := by
  ext c
  simp

/-- Over a field, `finrank F (C.erasureSubcode ω)` equals the dimension of
`shorten C {i | ω i = true}`. -/
theorem finrank_erasureSubcode_eq_finrank_shorten [Field F]
    (C : LinearCode F ι) (ω : ι → Bool) :
    Module.finrank F (C.erasureSubcode ω) =
      Module.finrank F (shorten C {i : ι | ω i = true}) := by
  rw [finrank_shorten_eq]
  have hsub : C.erasureSubcode ω =
      C ⊓ Submodule.pi {i : ι | ω i = true}ᶜ fun _ ↦ (⊥ : Submodule F F) := by
    rw [erasureSubcode_def]
    congr 1
    have hset : {i : ι | ω i = false} = {i : ι | ω i = true}ᶜ := by
      ext i
      cases ω i <;> simp
    rw [hset]
  rw [hsub]

/-- Setting coordinate `i` to `false` intersects `C.erasureSubcode ω` with the hyperplane
`c i = 0`. -/
theorem erasureSubcode_setCoord_false [Semiring R] (C : LinearCode R ι) (ω : ι → Bool)
    (i : ι) (c : ι → R) :
    c ∈ C.erasureSubcode (ProbabilityTheory.setCoord ω i false) ↔
      c ∈ C.erasureSubcode ω ∧ c i = 0 := by
  classical
  simp only [mem_erasureSubcode]
  constructor
  · rintro ⟨hc, hsupp⟩
    refine ⟨⟨hc, fun j hcj ↦ ?_⟩, ?_⟩
    · by_cases hji : j = i
      · subst hji
        have hfalse := hsupp j hcj
        simp at hfalse
      · simpa [ProbabilityTheory.setCoord_of_ne _ false hji] using hsupp j hcj
    · by_contra hci
      have hfalse := hsupp i hci
      simp at hfalse
  · rintro ⟨⟨hc, hsupp⟩, hci⟩
    refine ⟨hc, fun j hcj ↦ ?_⟩
    by_cases hji : j = i
    · exact False.elim (hcj (hji ▸ hci))
    · rw [ProbabilityTheory.setCoord_of_ne _ false hji]
      exact hsupp j hcj

/-- Closing a coordinate `i ∈ subcodeSupport (C.erasureSubcode ω)` reduces the dimension of the
erasure subcode by exactly `1`. -/
theorem finrank_erasureSubcode_setCoord_false_add_one_of_mem [Field F] [Finite ι]
    (C : LinearCode F ι) {ω : ι → Bool} {i : ι}
    (hi : i ∈ subcodeSupport (C.erasureSubcode ω)) :
    Module.finrank F (C.erasureSubcode (ProbabilityTheory.setCoord ω i false)) + 1 =
      Module.finrank F (C.erasureSubcode ω) := by
  rcases mem_subcodeSupport.mp hi with ⟨v, hv_mem, hvi⟩
  let D : LinearCode F ι := C.erasureSubcode ω
  let φ : D →ₗ[F] F := (LinearMap.proj i).comp D.subtype
  have hrange_top : LinearMap.range φ = ⊤ := eq_top_iff.mpr fun a _ ↦
    ⟨(a / v i) • ⟨v, hv_mem⟩, by simp [φ, div_mul_cancel₀ a hvi]⟩
  have hker_eq : (LinearMap.ker φ).map D.subtype =
      C.erasureSubcode (ProbabilityTheory.setCoord ω i false) := by
    ext c
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype,
      erasureSubcode_setCoord_false]
    constructor
    · rintro ⟨⟨x, hxD⟩, hxi, rfl⟩
      exact ⟨hxD, hxi⟩
    · rintro ⟨hcD, hci⟩
      exact ⟨⟨c, hcD⟩, hci, rfl⟩
  have hrn := φ.finrank_range_add_finrank_ker
  rw [hrange_top, finrank_top, Module.finrank_self] at hrn
  rw [← hker_eq, Submodule.finrank_map_subtype_eq]
  dsimp only [D] at hrn
  rw [← hrn, add_comm]

/-- Closing a coordinate `i ∉ subcodeSupport (C.erasureSubcode ω)` leaves the erasure subcode
(and hence its dimension) unchanged. -/
theorem finrank_erasureSubcode_setCoord_false_of_notMem [Field F]
    (C : LinearCode F ι) {ω : ι → Bool} {i : ι}
    (hi : i ∉ subcodeSupport (C.erasureSubcode ω)) :
    Module.finrank F (C.erasureSubcode (ProbabilityTheory.setCoord ω i false)) =
      Module.finrank F (C.erasureSubcode ω) := by
  have hsub : C.erasureSubcode (ProbabilityTheory.setCoord ω i false) = C.erasureSubcode ω := by
    ext c
    rw [erasureSubcode_setCoord_false]
    refine ⟨fun h ↦ h.1, fun hc ↦ ⟨hc, ?_⟩⟩
    by_contra hci
    exact hi (mem_subcodeSupport.mpr ⟨c, hc, hci⟩)
  rw [hsub]

end ErasureSubcode

section ErasureEvents

variable {R F ι : Type*}

/-- The erasure dimension event `C.erasureDimEvent r`: erasure patterns `ω` whose erasure subcode
has `F`-dimension at least `r`. -/
def erasureDimEvent [Field F] (C : LinearCode F ι) (r : ℕ) : Set (ι → Bool) :=
  {ω | r ≤ Module.finrank F (C.erasureSubcode ω)}

/-- Definitional expansion of `erasureDimEvent`. -/
theorem erasureDimEvent_def [Field F] (C : LinearCode F ι) (r : ℕ) :
    C.erasureDimEvent r = {ω | r ≤ Module.finrank F (C.erasureSubcode ω)} := by rfl

/-- Membership in `C.erasureDimEvent r`. -/
@[simp, grind =]
theorem mem_erasureDimEvent [Field F] {C : LinearCode F ι} {r : ℕ} {ω : ι → Bool} :
    ω ∈ C.erasureDimEvent r ↔ r ≤ Module.finrank F (C.erasureSubcode ω) := by rfl

/-- Over a finite coordinate set, `C.erasureDimEvent r` is an increasing (upper) Boolean event. -/
theorem isUpperSet_erasureDimEvent [Field F] [Finite ι] (C : LinearCode F ι) (r : ℕ) :
    IsUpperSet (C.erasureDimEvent r) := by
  let _ := Fintype.ofFinite ι
  intro ω ω' hle hω
  exact hω.trans (Submodule.finrank_mono (C.erasureSubcode_mono hle))

/-- `C.erasureDimEvent` is antitone in the dimension threshold `r`. -/
theorem erasureDimEvent_antitone [Field F] (C : LinearCode F ι) :
    Antitone C.erasureDimEvent := by
  intro r₁ r₂ hr ω hω
  exact hr.trans hω

/-- At threshold `r = 0`, `C.erasureDimEvent 0` is the full configuration space `Set.univ`. -/
@[simp]
theorem erasureDimEvent_zero [Field F] (C : LinearCode F ι) :
    C.erasureDimEvent 0 = Set.univ := by
  ext ω
  simp

/-- For `1 ≤ r`, the all-`false` pattern does not belong to `C.erasureDimEvent r`. -/
theorem const_false_notMem_erasureDimEvent [Field F] (C : LinearCode F ι) {r : ℕ}
    (hr : 1 ≤ r) : (fun _ ↦ false) ∉ C.erasureDimEvent r := by
  rw [mem_erasureDimEvent, erasureSubcode_const_false, finrank_bot]
  omega

/-- For `r ≤ Module.finrank F C`, the all-`true` pattern belongs to `C.erasureDimEvent r`. -/
theorem const_true_mem_erasureDimEvent [Field F] (C : LinearCode F ι) {r : ℕ}
    (hr : r ≤ Module.finrank F C) : (fun _ ↦ true) ∈ C.erasureDimEvent r := by
  rw [mem_erasureDimEvent, erasureSubcode_const_true]
  exact hr

/-- The intrinsic bit-erasure event `C.bitErasureEvent i`: patterns `ω` for which coordinate `i`
is unrecoverable from `ω` (i.e. lies in `subcodeSupport (C.erasureSubcode ω)`). -/
def bitErasureEvent [Semiring R] (C : LinearCode R ι) (i : ι) : Set (ι → Bool) :=
  {ω | i ∈ subcodeSupport (C.erasureSubcode ω)}

/-- Definitional expansion of `bitErasureEvent`. -/
theorem bitErasureEvent_def [Semiring R] (C : LinearCode R ι) (i : ι) :
    C.bitErasureEvent i = {ω | i ∈ subcodeSupport (C.erasureSubcode ω)} := by rfl

/-- Membership in `C.bitErasureEvent i`. -/
@[simp, grind =]
theorem mem_bitErasureEvent [Semiring R] {C : LinearCode R ι} {i : ι} {ω : ι → Bool} :
    ω ∈ C.bitErasureEvent i ↔ i ∈ subcodeSupport (C.erasureSubcode ω) := by rfl

/-- `C.bitErasureEvent i` is an increasing (upper) Boolean event. -/
theorem isUpperSet_bitErasureEvent [Semiring R] (C : LinearCode R ι) (i : ι) :
    IsUpperSet (C.bitErasureEvent i) :=
  fun _ _ hle hω ↦ subcodeSupport_mono (C.erasureSubcode_mono hle) hω

/-- The extrinsic bit-erasure event `C.extrinsicBitErasureEvent i` on `({i}ᶜ : Set ι) → Bool`:
complementary erasure patterns `ω'` that leave coordinate `i` unrecoverable when `i` is erased. -/
noncomputable def extrinsicBitErasureEvent [Semiring R] (C : LinearCode R ι) (i : ι) :
    Set (({i}ᶜ : Set ι) → Bool) := by
  classical
  exact {ω' | i ∈ subcodeSupport (C.erasureSubcode
    (fun j ↦ if hj : j = i then true else ω' ⟨j, hj⟩))}

/-- Definitional expansion of `extrinsicBitErasureEvent`. -/
theorem extrinsicBitErasureEvent_def [Semiring R] [DecidableEq ι] (C : LinearCode R ι)
    (i : ι) :
    C.extrinsicBitErasureEvent i =
      {ω' | i ∈ subcodeSupport (C.erasureSubcode
        (fun j ↦ if hj : j = i then true else ω' ⟨j, hj⟩))} := by
  classical
  ext ω'
  simp only [extrinsicBitErasureEvent, Set.mem_ofPred_eq, mem_subcodeSupport, mem_erasureSubcode]
  constructor <;> rintro ⟨c, ⟨hc, hsupp⟩, hci⟩ <;> refine ⟨c, ⟨hc, fun j hcj ↦ ?_⟩, hci⟩
  · have h := hsupp j hcj
    by_cases hj : j = i <;> simp_all
  · have h := hsupp j hcj
    by_cases hj : j = i <;> simp_all

/-- Membership in `C.extrinsicBitErasureEvent i`: existence of a codeword `c ∈ C` with `c i ≠ 0`
and all other nonzero coordinates erased in `ω'`. -/
@[simp, grind =]
theorem mem_extrinsicBitErasureEvent [Semiring R] {C : LinearCode R ι} {i : ι}
    {ω' : ({i}ᶜ : Set ι) → Bool} :
    ω' ∈ C.extrinsicBitErasureEvent i ↔
      ∃ c ∈ C, c i ≠ 0 ∧ ∀ (j : ι) (hj : j ≠ i), c j ≠ 0 → ω' ⟨j, hj⟩ = true := by
  classical
  rw [extrinsicBitErasureEvent_def]
  simp only [Set.mem_ofPred_eq, mem_subcodeSupport, mem_erasureSubcode]
  constructor
  · rintro ⟨c, ⟨hc, hsupp⟩, hci⟩
    refine ⟨c, hc, hci, fun j hj hcj ↦ ?_⟩
    simpa [hj] using hsupp j hcj
  · rintro ⟨c, hc, hci, hsupp⟩
    refine ⟨c, ⟨hc, fun j hcj ↦ ?_⟩, hci⟩
    by_cases hj : j = i
    · simp [hj]
    · simp [hj, hsupp j hj hcj]

/-- `C.extrinsicBitErasureEvent i` is an increasing (upper) Boolean event on
`({i}ᶜ : Set ι) → Bool`. -/
theorem isUpperSet_extrinsicBitErasureEvent [Semiring R] (C : LinearCode R ι) (i : ι) :
    IsUpperSet (C.extrinsicBitErasureEvent i) := by
  intro ω' ω'' hle hω'
  rcases mem_extrinsicBitErasureEvent.mp hω' with ⟨c, hc, hci, hsupp⟩
  exact mem_extrinsicBitErasureEvent.mpr
    ⟨c, hc, hci, fun j hj hcj ↦ Bool.eq_true_of_true_le (hsupp j hj hcj ▸ hle ⟨j, hj⟩)⟩

/-- `C.bitErasureEvent i` decomposes as the event `{ω | ω i = true}` intersected with the
preimage of `C.extrinsicBitErasureEvent i` along coordinate restriction to `{i}ᶜ`. -/
theorem bitErasureEvent_eq_inter_preimage_extrinsicBitErasureEvent [Semiring R]
    (C : LinearCode R ι) (i : ι) :
    C.bitErasureEvent i =
      {ω : ι → Bool | ω i = true} ∩
        (({i}ᶜ : Set ι).domRestrict ⁻¹' C.extrinsicBitErasureEvent i) := by
  ext ω
  simp only [mem_bitErasureEvent, mem_subcodeSupport, mem_erasureSubcode, Set.mem_inter_iff,
    Set.mem_ofPred_eq, Set.mem_preimage, mem_extrinsicBitErasureEvent, Set.domRestrict_apply]
  constructor
  · rintro ⟨c, ⟨hc, hsupp⟩, hci⟩
    exact ⟨hsupp i hci, c, hc, hci, fun j _ hcj ↦ hsupp j hcj⟩
  · rintro ⟨hωi, c, hc, hci, hsupp⟩
    refine ⟨c, ⟨hc, fun j hcj ↦ ?_⟩, hci⟩
    by_cases hji : j = i
    · exact hji ▸ hωi
    · exact hsupp j hji hcj

private lemma preimage_extrinsicBitErasureEvent_eq [Semiring R]
    (C : LinearCode R ι) (i : ι) :
    (({i}ᶜ : Set ι).domRestrict ⁻¹' C.extrinsicBitErasureEvent i) =
      {ω : ι → Bool |
        i ∈ subcodeSupport (C.erasureSubcode (ProbabilityTheory.setCoord ω i true))} := by
  ext ω
  simp only [Set.mem_preimage, mem_extrinsicBitErasureEvent, Set.domRestrict_apply,
    Set.mem_ofPred_eq, mem_subcodeSupport, mem_erasureSubcode]
  constructor
  · rintro ⟨c, hc, hci, hsupp⟩
    refine ⟨c, ⟨hc, fun j hcj ↦ ?_⟩, hci⟩
    by_cases hji : j = i
    · subst hji; simp
    · rw [ProbabilityTheory.setCoord_of_ne _ true hji]
      exact hsupp j hji hcj
  · rintro ⟨c, ⟨hc, hsupp⟩, hci⟩
    refine ⟨c, hc, hci, fun j hji hcj ↦ ?_⟩
    simpa [ProbabilityTheory.setCoord_of_ne _ true hji] using hsupp j hcj

/-- Under homogeneous Bernoulli erasures on a finite coordinate set `ι`, the bit-erasure
probability at coordinate `i` equals `p` times the extrinsic bit-erasure probability on `{i}ᶜ`. -/
theorem bernoulliHomMeasure_real_bitErasureEvent [Semiring R] [Finite ι]
    (C : LinearCode R ι) (p : unitInterval) (i : ι) :
    (ProbabilityTheory.bernoulliHomMeasure ι p).real (C.bitErasureEvent i) =
      (p : ℝ) *
        (ProbabilityTheory.bernoulliHomMeasure ({i}ᶜ : Set ι) p).real
          (C.extrinsicBitErasureEvent i) := by
  classical
  have hm_top : (MeasurableSpace.pi : MeasurableSpace (({i}ᶜ : Set ι) → Bool)) = ⊤ :=
    ProbabilityTheory.measurableSpace_pi_bool_eq_top
  have hmE : MeasurableSet (C.extrinsicBitErasureEvent i) := by
    rw [MeasurableSet, hm_top]; trivial
  have hmeas_res : Measurable
      (({i}ᶜ : Set ι).domRestrict : (ι → Bool) → ({i}ᶜ : Set ι) → Bool) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (j : ι)
  have hmap_eq : (ProbabilityTheory.bernoulliProdMeasure fun _ : ι ↦ p)
        (({i}ᶜ : Set ι).domRestrict ⁻¹' C.extrinsicBitErasureEvent i) =
      ProbabilityTheory.bernoulliHomMeasure ({i}ᶜ : Set ι) p (C.extrinsicBitErasureEvent i) := by
    rw [← MeasureTheory.Measure.map_apply hmeas_res hmE,
      ProbabilityTheory.map_domRestrict_bernoulliProdMeasure,
      ProbabilityTheory.bernoulliHomMeasure_def]
  have hind : ProbabilityTheory.IndepSet {ω : ι → Bool | ω i = true}
      (({i}ᶜ : Set ι).domRestrict ⁻¹' C.extrinsicBitErasureEvent i)
      (ProbabilityTheory.bernoulliHomMeasure ι p) := by
    have hcomap := ProbabilityTheory.indep_comap_domRestrict_bernoulliProdMeasure
      (fun _ : ι ↦ p) (disjoint_compl_right : Disjoint ({i} : Set ι) {i}ᶜ)
    refine hcomap.indepSet_of_measurableSet ?_ ⟨C.extrinsicBitErasureEvent i, hmE, rfl⟩
    exact ⟨(fun η : ({i} : Set ι) → Bool ↦ η ⟨i, rfl⟩) ⁻¹' {true},
      (measurableSet_singleton true).preimage (measurable_pi_apply _), rfl⟩
  rw [bitErasureEvent_eq_inter_preimage_extrinsicBitErasureEvent,
    MeasureTheory.measureReal_def, hind.measure_inter_eq_mul, ENNReal.toReal_mul,
    ← MeasureTheory.measureReal_def, ← MeasureTheory.measureReal_def,
    ProbabilityTheory.bernoulliHomMeasure_def,
    ProbabilityTheory.bernoulliProdMeasure_real_eval_true,
    MeasureTheory.measureReal_def, hmap_eq, ← MeasureTheory.measureReal_def]

/-- Under homogeneous Bernoulli erasures on a finite coordinate set `ι`, the extrinsic
bit-erasure probability on `{i}ᶜ` equals the probability on `ι → Bool` that `i` belongs to the
support of `C.erasureSubcode (setCoord ω i true)`. -/
theorem bernoulliHomMeasure_real_extrinsicBitErasureEvent_eq [Semiring R] [Finite ι]
    (C : LinearCode R ι) (p : unitInterval) (i : ι) :
    (ProbabilityTheory.bernoulliHomMeasure ({i}ᶜ : Set ι) p).real
        (C.extrinsicBitErasureEvent i) =
      (ProbabilityTheory.bernoulliHomMeasure ι p).real
        {ω : ι → Bool |
          i ∈ subcodeSupport (C.erasureSubcode (ProbabilityTheory.setCoord ω i true))} := by
  have hm_top : (MeasurableSpace.pi : MeasurableSpace (({i}ᶜ : Set ι) → Bool)) = ⊤ :=
    ProbabilityTheory.measurableSpace_pi_bool_eq_top
  have hmE : MeasurableSet (C.extrinsicBitErasureEvent i) := by
    rw [MeasurableSet, hm_top]; trivial
  have hmeas_res : Measurable
      (({i}ᶜ : Set ι).domRestrict : (ι → Bool) → ({i}ᶜ : Set ι) → Bool) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (j : ι)
  rw [← preimage_extrinsicBitErasureEvent_eq, MeasureTheory.measureReal_def,
    MeasureTheory.measureReal_def, ProbabilityTheory.bernoulliHomMeasure_def,
    ProbabilityTheory.bernoulliHomMeasure_def,
    ← MeasureTheory.Measure.map_apply hmeas_res hmE,
    ProbabilityTheory.map_domRestrict_bernoulliProdMeasure]

end ErasureEvents

/-! ### Section 3: Tillich–Zémor boundary inequality and threshold-curve area bound -/

section TillichZemorAndArea

variable {F ι : Type*} [Field F] [Fintype ι]

/-- For `1 ≤ r`, the downward boundary size of `C.erasureDimEvent r` at `ω` is nonzero if and
only if `Module.finrank F (C.erasureSubcode ω) = r`. -/
theorem downBoundarySize_erasureDimEvent_ne_zero_iff (C : LinearCode F ι) {r : ℕ}
    (hr1 : 1 ≤ r) (ω : ι → Bool) :
    ProbabilityTheory.downBoundarySize (C.erasureDimEvent r) ω ≠ 0 ↔
      Module.finrank F (C.erasureSubcode ω) = r := by
  classical
  by_cases hω : ω ∈ C.erasureDimEvent r
  · rw [ProbabilityTheory.downBoundarySize_of_mem hω, ne_eq, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    simp only [not_forall, Finset.mem_univ, true_implies, mem_erasureDimEvent, not_not] at hω ⊢
    constructor
    · rintro ⟨i, hi_lt⟩
      by_cases hωi : ω i = true
      · have hflip : ProbabilityTheory.setCoord ω i (!ω i) =
            ProbabilityTheory.setCoord ω i false := by simp [hωi]
        rw [hflip] at hi_lt
        by_cases hsupp : i ∈ subcodeSupport (C.erasureSubcode ω)
        · have hdim := C.finrank_erasureSubcode_setCoord_false_add_one_of_mem hsupp
          omega
        · rw [C.finrank_erasureSubcode_setCoord_false_of_notMem hsupp] at hi_lt
          omega
      · have hωi_f : ω i = false := Bool.eq_false_iff.mpr hωi
        have hle : ω ≤ ProbabilityTheory.setCoord ω i (!ω i) := by
          simp only [hωi_f, Bool.not_false]
          exact ProbabilityTheory.le_setCoord_true ω i
        have hmono : Module.finrank F (C.erasureSubcode ω) ≤
            Module.finrank F (C.erasureSubcode (ProbabilityTheory.setCoord ω i (!ω i))) :=
          Submodule.finrank_mono (C.erasureSubcode_mono hle)
        omega
    · intro hdim
      have hpos : 0 < Module.finrank F (C.erasureSubcode ω) := by omega
      obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
      have hv_fun : (v : ι → F) ≠ 0 := fun h ↦ hv (Subtype.ext h)
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv_fun
      have hsupp : i ∈ subcodeSupport (C.erasureSubcode ω) :=
          mem_subcodeSupport.mpr ⟨v, v.property, hi⟩
      have hωi : ω i = true := (mem_erasureSubcode.mp v.property).2 i hi
      refine ⟨i, ?_⟩
      have hflip : ProbabilityTheory.setCoord ω i (!ω i) =
          ProbabilityTheory.setCoord ω i false := by simp [hωi]
      rw [hflip]
      have hsub := C.finrank_erasureSubcode_setCoord_false_add_one_of_mem hsupp
      omega
  · rw [ProbabilityTheory.downBoundarySize_of_notMem hω]
    simp only [mem_erasureDimEvent, not_le] at hω
    exact ⟨fun h ↦ False.elim (h rfl), fun h ↦ False.elim (by omega)⟩

/-- Whenever `1 ≤ r` and `Module.finrank F (C.erasureSubcode ω) = r`, the downward boundary size
of `C.erasureDimEvent r` at `ω` equals `(subcodeSupport (C.erasureSubcode ω)).ncard`. -/
theorem downBoundarySize_erasureDimEvent_eq_ncard (C : LinearCode F ι) {r : ℕ}
    (hr1 : 1 ≤ r) {ω : ι → Bool} (hdim : Module.finrank F (C.erasureSubcode ω) = r) :
    ProbabilityTheory.downBoundarySize (C.erasureDimEvent r) ω =
      (subcodeSupport (C.erasureSubcode ω)).ncard := by
  classical
  have hω : ω ∈ C.erasureDimEvent r := by simp [hdim]
  rw [ProbabilityTheory.downBoundarySize_of_mem hω,
    ← Set.ncard_coe_finset]
  congr 1
  ext i
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, mem_erasureDimEvent,
    not_le]
  constructor
  · intro hi_lt
    by_contra hnot
    by_cases hωi : ω i = true
    · have hflip : ProbabilityTheory.setCoord ω i (!ω i) =
          ProbabilityTheory.setCoord ω i false := by simp [hωi]
      rw [hflip, C.finrank_erasureSubcode_setCoord_false_of_notMem hnot] at hi_lt
      omega
    · have hωi_f : ω i = false := Bool.eq_false_iff.mpr hωi
      have hle : ω ≤ ProbabilityTheory.setCoord ω i (!ω i) := by
        simp only [hωi_f, Bool.not_false]
        exact ProbabilityTheory.le_setCoord_true ω i
      have hmono : Module.finrank F (C.erasureSubcode ω) ≤
          Module.finrank F (C.erasureSubcode (ProbabilityTheory.setCoord ω i (!ω i))) :=
        Submodule.finrank_mono (C.erasureSubcode_mono hle)
      omega
  · intro hsupp
    rcases mem_subcodeSupport.mp hsupp with ⟨c, hc, hci⟩
    have hωi : ω i = true := (mem_erasureSubcode.mp hc).2 i hci
    have hflip : ProbabilityTheory.setCoord ω i (!ω i) =
        ProbabilityTheory.setCoord ω i false := by simp [hωi]
    rw [hflip]
    have hsub := C.finrank_erasureSubcode_setCoord_false_add_one_of_mem hsupp
    have _ := hr1
    omega

/-- **Tillich–Zémor boundary lower bound**: for `1 ≤ r ≤ Module.finrank F C`, the `r`-th
generalized Hamming weight `d_r(C)` lower-bounds the minimal positive downward boundary size of
`C.erasureDimEvent r`. -/
theorem tillichZemor_le_minPosDownBoundarySize (C : LinearCode F ι) {r : ℕ}
    (hr1 : 1 ≤ r) (hr : r ≤ Module.finrank F C) :
    generalizedHammingWeight C r ≤
      ProbabilityTheory.minPosDownBoundarySize (C.erasureDimEvent r) := by
  refine ProbabilityTheory.le_minPosDownBoundarySize_of_forall ?_ fun ω hω ↦ ?_
  · refine ProbabilityTheory.exists_downBoundarySize_ne_zero_of_nonempty_of_ne_univ
      (C.isUpperSet_erasureDimEvent r) ⟨fun _ ↦ true, C.const_true_mem_erasureDimEvent hr⟩ ?_
    intro huniv
    have hbot : (fun _ : ι ↦ false) ∈ C.erasureDimEvent r := huniv ▸ Set.mem_univ _
    exact C.const_false_notMem_erasureDimEvent hr1 hbot
  · have hdim := (C.downBoundarySize_erasureDimEvent_ne_zero_iff hr1 ω).mp hω
    rw [C.downBoundarySize_erasureDimEvent_eq_ncard hr1 hdim]
    exact generalizedHammingWeight_le_ncard_subcodeSupport (C.erasureSubcode_le ω) hdim

/-- The probability of a nonzero downward boundary for `C.erasureDimEvent r` equals the
dimension-drop probability `ℙ_p(dim ≥ r) - ℙ_p(dim ≥ r + 1)`. -/
theorem bernoulliHomMeasure_real_erasureDimEvent_sub_succ (C : LinearCode F ι)
    (p : unitInterval) {r : ℕ} (hr1 : 1 ≤ r) :
    (ProbabilityTheory.bernoulliHomMeasure ι p).real
        {ω | ProbabilityTheory.downBoundarySize (C.erasureDimEvent r) ω ≠ 0} =
      (ProbabilityTheory.bernoulliHomMeasure ι p).real (C.erasureDimEvent r) -
        (ProbabilityTheory.bernoulliHomMeasure ι p).real (C.erasureDimEvent (r + 1)) := by
  have hm_top : (MeasurableSpace.pi : MeasurableSpace (ι → Bool)) = ⊤ :=
    ProbabilityTheory.measurableSpace_pi_bool_eq_top
  have hm1 : MeasurableSet (C.erasureDimEvent r) := by rw [MeasurableSet, hm_top]; trivial
  have hm2 : MeasurableSet (C.erasureDimEvent (r + 1)) := by rw [MeasurableSet, hm_top]; trivial
  have hset : {ω : ι → Bool | ProbabilityTheory.downBoundarySize (C.erasureDimEvent r) ω ≠ 0} =
      C.erasureDimEvent r \ C.erasureDimEvent (r + 1) := by
    ext ω
    rw [Set.mem_ofPred_eq, C.downBoundarySize_erasureDimEvent_ne_zero_iff hr1 ω,
      Set.mem_sdiff, mem_erasureDimEvent, mem_erasureDimEvent]
    omega
  rw [hset, MeasureTheory.measureReal_sdiff (C.erasureDimEvent_antitone (Nat.le_succ r)) hm2]

/-- The order automorphism `unitInterval ≃o unitInterval` sending `p` to
`(bernoulliHomMeasure ι p).real (C.erasureDimEvent r)` for `1 ≤ r ≤ Module.finrank F C`. -/
noncomputable def erasureThresholdEquiv (C : LinearCode F ι) (r : ℕ)
    (hr1 : 1 ≤ r) (hr : r ≤ Module.finrank F C) : unitInterval ≃o unitInterval :=
  let f : unitInterval → unitInterval := fun p ↦
    ⟨(ProbabilityTheory.bernoulliHomMeasure ι p).real (C.erasureDimEvent r),
      MeasureTheory.measureReal_nonneg, MeasureTheory.measureReal_le_one⟩
  have hup := C.isUpperSet_erasureDimEvent r
  have hne : (C.erasureDimEvent r).Nonempty := ⟨fun _ ↦ true, C.const_true_mem_erasureDimEvent hr⟩
  have hproper : C.erasureDimEvent r ≠ Set.univ := fun huniv ↦
    C.const_false_notMem_erasureDimEvent hr1 (huniv ▸ Set.mem_univ _)
  have hstrict : StrictMono f := fun p q hpq ↦
    ProbabilityTheory.bernoulliHomMeasure_real_strictMono_of_isUpperSet hup hne hproper hpq
  have h0 : f 0 = 0 := Subtype.ext <| by
    dsimp only [f]
    rw [ProbabilityTheory.bernoulliHomMeasure_zero, MeasureTheory.measureReal_def,
      MeasureTheory.Measure.dirac_apply' _ (by rw [MeasurableSet,
        ProbabilityTheory.measurableSpace_pi_bool_eq_top]; trivial)]
    simp [C.const_false_notMem_erasureDimEvent hr1]
  have h1 : f 1 = 1 := Subtype.ext <| by
    dsimp only [f]
    rw [ProbabilityTheory.bernoulliHomMeasure_one, MeasureTheory.measureReal_def,
      MeasureTheory.Measure.dirac_apply' _ (by rw [MeasurableSet,
        ProbabilityTheory.measurableSpace_pi_bool_eq_top]; trivial)]
    simp [C.const_true_mem_erasureDimEvent hr]
  have hsurj : Function.Surjective f := fun y ↦ by
    let g : ℝ → ℝ := fun s ↦ ProbabilityTheory.multilinearExt (C.erasureDimEvent r) (fun _ ↦ s)
    have hg_cont : Continuous g :=
      (ProbabilityTheory.contDiff_multilinearExt _).continuous.comp
        (continuous_pi fun _ ↦ continuous_id)
    have hg0 : g 0 = 0 := by
      dsimp only [g]
      rw [← Set.Icc.coe_zero (R := ℝ),
        ProbabilityTheory.multilinearExt_const_coe_eq_bernoulliHomMeasure_real]
      exact congrArg Subtype.val h0
    have hg1 : g 1 = 1 := by
      dsimp only [g]
      rw [← Set.Icc.coe_one (R := ℝ),
        ProbabilityTheory.multilinearExt_const_coe_eq_bernoulliHomMeasure_real]
      exact congrArg Subtype.val h1
    have hivt := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hg_cont.continuousOn
    have hy_mem : (y : ℝ) ∈ Set.Icc (g 0) (g 1) := by rw [hg0, hg1]; exact y.property
    obtain ⟨s, hs_mem, hs_eq⟩ := hivt hy_mem
    refine ⟨⟨s, hs_mem⟩, Subtype.ext ?_⟩
    dsimp only [f]
    rw [← ProbabilityTheory.multilinearExt_const_coe_eq_bernoulliHomMeasure_real]
    exact hs_eq
  { toEquiv := Equiv.ofBijective f ⟨hstrict.injective, hsurj⟩
    map_rel_iff' := @fun a b ↦ hstrict.le_iff_le }

/-- Evaluation of `C.erasureThresholdEquiv r hr1 hr` at `p : unitInterval`. -/
@[simp]
theorem erasureThresholdEquiv_apply (C : LinearCode F ι) (r : ℕ)
    (hr1 : 1 ≤ r) (hr : r ≤ Module.finrank F C) (p : unitInterval) :
    ((C.erasureThresholdEquiv r hr1 hr p : unitInterval) : ℝ) =
      (ProbabilityTheory.bernoulliHomMeasure ι p).real (C.erasureDimEvent r) := by rfl

/-- `C.erasureThresholdEquiv r hr1 hr` sends `0` to `0`. -/
@[simp]
theorem erasureThresholdEquiv_zero (C : LinearCode F ι) (r : ℕ)
    (hr1 : 1 ≤ r) (hr : r ≤ Module.finrank F C) :
    C.erasureThresholdEquiv r hr1 hr 0 = 0 := by
  ext
  simp only [erasureThresholdEquiv_apply, ProbabilityTheory.bernoulliHomMeasure_zero,
    MeasureTheory.measureReal_def, Set.Icc.coe_zero]
  rw [MeasureTheory.Measure.dirac_apply' _ (by
    rw [MeasurableSet, ProbabilityTheory.measurableSpace_pi_bool_eq_top]; trivial)]
  simp [C.const_false_notMem_erasureDimEvent hr1]

/-- `C.erasureThresholdEquiv r hr1 hr` sends `1` to `1`. -/
@[simp]
theorem erasureThresholdEquiv_one (C : LinearCode F ι) (r : ℕ)
    (hr1 : 1 ≤ r) (hr : r ≤ Module.finrank F C) :
    C.erasureThresholdEquiv r hr1 hr 1 = 1 := by
  ext
  simp only [erasureThresholdEquiv_apply, ProbabilityTheory.bernoulliHomMeasure_one,
    MeasureTheory.measureReal_def, Set.Icc.coe_one]
  rw [MeasureTheory.Measure.dirac_apply' _ (by
    rw [MeasurableSet, ProbabilityTheory.measurableSpace_pi_bool_eq_top]; trivial)]
  simp [C.const_true_mem_erasureDimEvent hr]

/-- Continuity of `C.erasureThresholdEquiv r hr1 hr`. -/
theorem continuous_erasureThresholdEquiv (C : LinearCode F ι) (r : ℕ)
    (hr1 : 1 ≤ r) (hr : r ≤ Module.finrank F C) :
    Continuous (C.erasureThresholdEquiv r hr1 hr) := by
  refine Continuous.subtype_mk ?_ _
  have heq : (fun (p : unitInterval) ↦
        (ProbabilityTheory.bernoulliHomMeasure ι p).real (C.erasureDimEvent r)) =
      fun (p : unitInterval) ↦
        ProbabilityTheory.multilinearExt (C.erasureDimEvent r) (fun _ ↦ (p : ℝ)) := by
    ext p
    rw [ProbabilityTheory.multilinearExt_const_coe_eq_bernoulliHomMeasure_real]
  rw [heq]
  exact (ProbabilityTheory.contDiff_multilinearExt _).continuous.comp
    (continuous_pi fun _ ↦ continuous_subtypeVal)

/-- Order-inversion equivalence `e.symm α ≤ p ↔ α ≤ e p` for `erasureThresholdEquiv`. -/
theorem erasureThresholdEquiv_symm_le_iff (C : LinearCode F ι) (r : ℕ)
    (hr1 : 1 ≤ r) (hr : r ≤ Module.finrank F C) (α p : unitInterval) :
    (C.erasureThresholdEquiv r hr1 hr).symm α ≤ p ↔ α ≤ C.erasureThresholdEquiv r hr1 hr p :=
  OrderIso.symm_apply_le _

/-- Order-inversion equivalence `p ≤ e.symm α ↔ e p ≤ α` for `erasureThresholdEquiv`. -/
theorem le_erasureThresholdEquiv_symm_iff (C : LinearCode F ι) (r : ℕ)
    (hr1 : 1 ≤ r) (hr : r ≤ Module.finrank F C) (p α : unitInterval) :
    p ≤ (C.erasureThresholdEquiv r hr1 hr).symm α ↔ C.erasureThresholdEquiv r hr1 hr p ≤ α :=
  OrderIso.le_symm_apply _

/-- `erasureThresholdEquiv` is antitone in the dimension threshold `r`. -/
theorem erasureThresholdEquiv_antitone (C : LinearCode F ι) {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) (hr₁1 : 1 ≤ r₁) (hr₂ : r₂ ≤ Module.finrank F C) (p : unitInterval) :
    C.erasureThresholdEquiv r₂ (hr₁1.trans hr) hr₂ p ≤
      C.erasureThresholdEquiv r₁ hr₁1 (hr.trans hr₂) p := by
  change ((C.erasureThresholdEquiv r₂ _ _ p : unitInterval) : ℝ) ≤
    ((C.erasureThresholdEquiv r₁ _ _ p : unitInterval) : ℝ)
  simp only [erasureThresholdEquiv_apply]
  exact MeasureTheory.measureReal_mono (C.erasureDimEvent_antitone hr)

/-- **Inverse-threshold area gap bound**: for `1 ≤ r` and `r + 1 ≤ Module.finrank F C`, the area
between the inverse threshold curves `e_{r+1}⁻¹` and `e_r⁻¹` on `[0, 1]` is bounded above by
`1 / d_r(C)`. -/
theorem integral_erasureThresholdEquiv_symm_sub_le (C : LinearCode F ι) {r : ℕ}
    (hr1 : 1 ≤ r) (hr : r + 1 ≤ Module.finrank F C) :
    ∫ α in (0 : ℝ)..1,
        (((C.erasureThresholdEquiv (r + 1) (by omega) hr).symm
            (Set.projIcc 0 1 zero_le_one α) : unitInterval) : ℝ) -
          (((C.erasureThresholdEquiv r hr1 (by omega)).symm
            (Set.projIcc 0 1 zero_le_one α) : unitInterval) : ℝ) ≤
      1 / (generalizedHammingWeight C r : ℝ) := by
  have he1 := C.continuous_erasureThresholdEquiv r hr1 (by omega)
  have he2 := C.continuous_erasureThresholdEquiv (r + 1) (by omega) hr
  rw [MeasureTheory.integral_orderIso_unitInterval_symm_sub_eq he1 he2]
  have hd_pos : (0 : ℝ) < (generalizedHammingWeight C r : ℝ) :=
    Nat.cast_pos.mpr (one_le_generalizedHammingWeight C hr1 (by omega))
  let A : Set (ι → Bool) := C.erasureDimEvent r
  have hA : IsUpperSet A := C.isUpperSet_erasureDimEvent r
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (generalizedHammingWeight C r : ℝ) *
          (((C.erasureThresholdEquiv r hr1 (by omega)
              (Set.projIcc 0 1 zero_le_one t) : unitInterval) : ℝ) -
            ((C.erasureThresholdEquiv (r + 1) (by omega) hr
              (Set.projIcc 0 1 zero_le_one t) : unitInterval) : ℝ)) ≤
        ∑ i : ι, (ProbabilityTheory.bernoulliHomMeasure ι
          (Set.projIcc 0 1 zero_le_one t)).real (ProbabilityTheory.pivotalSet A i) := by
    intro t _
    set q : unitInterval := Set.projIcc 0 1 zero_le_one t
    simp only [erasureThresholdEquiv_apply]
    rw [← C.bernoulliHomMeasure_real_erasureDimEvent_sub_succ q hr1]
    have htz : (generalizedHammingWeight C r : ℝ) ≤
        (ProbabilityTheory.minPosDownBoundarySize A : ℝ) :=
      Nat.cast_le.mpr (C.tillichZemor_le_minPosDownBoundarySize hr1 (by omega))
    have hmul := mul_le_mul_of_nonneg_right htz
      (MeasureTheory.measureReal_nonneg : 0 ≤ (ProbabilityTheory.bernoulliHomMeasure ι q).real
        {ω | ProbabilityTheory.downBoundarySize A ω ≠ 0})
    have hderiv := ProbabilityTheory.mul_bernoulliHomMeasure_real_downBoundarySize_ne_zero_le_deriv
      hA q
    rw [ProbabilityTheory.deriv_multilinearExt_const_eq_sum_pivotalSet_of_isUpperSet hA q] at hderiv
    exact hmul.trans hderiv
  have hint_lhs : IntervalIntegrable (fun p : ℝ ↦
      (generalizedHammingWeight C r : ℝ) *
        (((C.erasureThresholdEquiv r hr1 (by omega)
            (Set.projIcc 0 1 zero_le_one p) : unitInterval) : ℝ) -
          ((C.erasureThresholdEquiv (r + 1) (by omega) hr
            (Set.projIcc 0 1 zero_le_one p) : unitInterval) : ℝ)))
      MeasureTheory.volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact continuous_const.mul
      ((continuous_subtypeVal.comp (he1.comp continuous_projIcc)).sub
        (continuous_subtypeVal.comp (he2.comp continuous_projIcc)))
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦
      ∑ i : ι, (ProbabilityTheory.bernoulliHomMeasure ι
        (Set.projIcc 0 1 zero_le_one t)).real (ProbabilityTheory.pivotalSet A i))
      MeasureTheory.volume 0 1 := by
    have heq : (fun t : ℝ ↦ ∑ i : ι, (ProbabilityTheory.bernoulliHomMeasure ι
          (Set.projIcc 0 1 zero_le_one t)).real (ProbabilityTheory.pivotalSet A i)) =
        fun t ↦ ∑ i : ι, ProbabilityTheory.multilinearExt (ProbabilityTheory.pivotalSet A i)
          (fun _ ↦ (Set.projIcc 0 1 zero_le_one t : ℝ)) := by
      ext t
      exact Finset.sum_congr rfl fun i _ ↦
        (ProbabilityTheory.multilinearExt_const_coe_eq_bernoulliHomMeasure_real _ _).symm
    rw [heq]
    refine Continuous.intervalIntegrable ?_ 0 1
    exact continuous_finsetSum Finset.univ fun i _ ↦
      (ProbabilityTheory.contDiff_multilinearExt _).continuous.comp
        (continuous_pi fun _ ↦ continuous_subtypeVal.comp continuous_projIcc)
  have hmono := intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs hpt
  have hrusso := ProbabilityTheory.bernoulliHomMeasure_real_sub_eq_integral_pivotalSet hA 0 1
  have h0 : (ProbabilityTheory.bernoulliHomMeasure ι 0).real A = 0 := by
    rw [ProbabilityTheory.bernoulliHomMeasure_zero, MeasureTheory.measureReal_def,
      MeasureTheory.Measure.dirac_apply' _ (by
        rw [MeasurableSet, ProbabilityTheory.measurableSpace_pi_bool_eq_top]; trivial)]
    simp [A, C.const_false_notMem_erasureDimEvent hr1]
  have h1 : (ProbabilityTheory.bernoulliHomMeasure ι 1).real A = 1 := by
    rw [ProbabilityTheory.bernoulliHomMeasure_one, MeasureTheory.measureReal_def,
      MeasureTheory.Measure.dirac_apply' _ (by
        rw [MeasurableSet, ProbabilityTheory.measurableSpace_pi_bool_eq_top]; trivial)]
    simp [A, C.const_true_mem_erasureDimEvent (by omega : r ≤ Module.finrank F C)]
  rw [h0, h1, sub_zero, Set.Icc.coe_zero, Set.Icc.coe_one] at hrusso
  rw [intervalIntegral.integral_const_mul, ← hrusso] at hmono
  exact (le_div_iff₀' hd_pos).mpr hmono

end TillichZemorAndArea

/-! ### Section 4: KKMPS 2-transitive bit-erasure decay and threshold existence -/

section TransitiveBitErasure

private lemma mem_subcodeSupport_erasureSubcode_comp_iff {R ι : Type*} [Ring R]
    {C : LinearCode R ι} {g : AdditiveCode.permutationAut C.toAddSubgroup}
    (ω : ι → Bool) (j : ι) :
    j ∈ subcodeSupport (C.erasureSubcode (fun k ↦ ω ((g : Equiv.Perm ι) k))) ↔
      (g : Equiv.Perm ι) j ∈ subcodeSupport (C.erasureSubcode ω) := by
  simp only [mem_subcodeSupport, mem_erasureSubcode]
  constructor
  · rintro ⟨c, ⟨hc, hsupp⟩, hcj⟩
    refine ⟨c ∘ (g : Equiv.Perm ι).symm, ⟨?_, fun m hm ↦ ?_⟩, ?_⟩
    · exact AdditiveCode.comp_symm_mem_of_mem_permutationAut g.property hc
    · have h' := hsupp ((g : Equiv.Perm ι).symm m) hm
      simpa using h'
    · simpa using hcj
  · rintro ⟨d, ⟨hd, hsupp⟩, hdj⟩
    have hg_inv : (g : Equiv.Perm ι)⁻¹ ∈ AdditiveCode.permutationAut C.toAddSubgroup :=
      Subgroup.inv_mem _ g.property
    refine ⟨d ∘ (g : Equiv.Perm ι), ⟨?_, fun k hk ↦ ?_⟩, ?_⟩
    · simpa [Equiv.Perm.inv_def] using
        AdditiveCode.comp_symm_mem_of_mem_permutationAut hg_inv hd
    · exact hsupp ((g : Equiv.Perm ι) k) hk
    · exact hdj

private lemma extrinsicBitErasure_prob_eq_of_isPretransitive {F ι : Type*} [Field F] [Finite ι]
    (C : LinearCode F ι)
    [MulAction.IsPretransitive (AdditiveCode.permutationAut C.toAddSubgroup) ι]
    (q : unitInterval) (i₀ i : ι) :
    (ProbabilityTheory.bernoulliHomMeasure ι q).real
        {ω | i ∈ subcodeSupport (C.erasureSubcode (ProbabilityTheory.setCoord ω i true))} =
      (ProbabilityTheory.bernoulliHomMeasure ι q).real
        {ω | i₀ ∈ subcodeSupport (C.erasureSubcode (ProbabilityTheory.setCoord ω i₀ true))} := by
  classical
  obtain ⟨g, hgi⟩ := MulAction.exists_smul_eq (AdditiveCode.permutationAut C.toAddSubgroup) i₀ i
  let π : Equiv.Perm ι := g
  have hπi : π i₀ = i := hgi
  let e : (ι → Bool) ≃ᵐ (ι → Bool) := MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) π.symm
  have hmp : (ProbabilityTheory.bernoulliHomMeasure ι q).map e =
      ProbabilityTheory.bernoulliHomMeasure ι q := by
    rw [ProbabilityTheory.bernoulliHomMeasure_def]
    exact ProbabilityTheory.map_piCongrLeft_bernoulliProdMeasure (fun _ ↦ q) π.symm
  have hm_top : (MeasurableSpace.pi : MeasurableSpace (ι → Bool)) = ⊤ :=
    ProbabilityTheory.measurableSpace_pi_bool_eq_top
  have hmS : MeasurableSet
      {ω : ι → Bool |
        i₀ ∈ subcodeSupport (C.erasureSubcode (ProbabilityTheory.setCoord ω i₀ true))} := by
    rw [MeasurableSet, hm_top]; trivial
  have hpre : e ⁻¹'
      {ω : ι → Bool |
        i₀ ∈ subcodeSupport (C.erasureSubcode (ProbabilityTheory.setCoord ω i₀ true))} =
      {ω : ι → Bool |
        i ∈ subcodeSupport (C.erasureSubcode (ProbabilityTheory.setCoord ω i true))} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have he_apply : e ω = fun k ↦ ω (π k) := by
      ext k
      simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    have hsc : ProbabilityTheory.setCoord (e ω) i₀ true =
        fun k ↦ ProbabilityTheory.setCoord ω i true (π k) := by
      rw [he_apply]
      ext k
      by_cases hki : k = i₀
      · subst hki; simp [hπi]
      · have hne : π k ≠ i := fun heq ↦ hki (π.injective (heq.trans hπi.symm))
        rw [ProbabilityTheory.setCoord_of_ne _ true hki,
          ProbabilityTheory.setCoord_of_ne _ true hne]
    rw [hsc, mem_subcodeSupport_erasureSubcode_comp_iff (g := g), hπi]
  rw [← hpre, MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
    ← MeasureTheory.Measure.map_apply e.measurable hmS, hmp]

section MultiplyPretransitive

variable {F ι : Type*} [Field F] [Fintype ι]

/-- **KKMPS 2-transitive extrinsic bit-erasure decay**: if `permutationAut C.toAddSubgroup` acts
2-transitively on `ι` (`2 ≤ Fintype.card ι`) and coordinate `i₀` has half-threshold `pStar`, then
for every `p ≤ pStar` and every coordinate `i`, the extrinsic bit-erasure probability satisfies
`P_p(i ∈ supp(C(ω^{i ← true}))) ≤ exp(-(pStar - p) log₂(|ι| - 1))`. -/
theorem extrinsicBitErasure_prob_le_of_isMultiplyPretransitive
    (C : LinearCode F ι) (hcard : 2 ≤ Fintype.card ι)
    (h2trans : MulAction.IsMultiplyPretransitive
      (AdditiveCode.permutationAut C.toAddSubgroup) ι 2)
    (i₀ : ι) {pStar p : unitInterval}
    (hpStar : (ProbabilityTheory.bernoulliHomMeasure ι pStar).real
      {ω | i₀ ∈ subcodeSupport (C.erasureSubcode (ProbabilityTheory.setCoord ω i₀ true))} = 1 / 2)
    (hp : p ≤ pStar) (i : ι) :
    (ProbabilityTheory.bernoulliHomMeasure ι p).real
        {ω | i ∈ subcodeSupport (C.erasureSubcode (ProbabilityTheory.setCoord ω i true))} ≤
      Real.exp (-((pStar : ℝ) - (p : ℝ)) * Real.logb 2 (Fintype.card ι - 1)) := by
  classical
  let G := AdditiveCode.permutationAut C.toAddSubgroup
  have : MulAction.IsMultiplyPretransitive G ι 2 := h2trans
  have : MulAction.IsPretransitive G ι := MulAction.isPretransitive_of_is_two_pretransitive
  have h1trans_stab :
      MulAction.IsPretransitive (MulAction.stabilizer G i) (SubMulAction.ofStabilizer G i) := by
    rw [← MulAction.is_one_pretransitive_iff]
    exact (SubMulAction.ofStabilizer.isMultiplyPretransitive (G := G) (n := 1) (a := i)).mp h2trans
  let β := SubMulAction.ofStabilizer G i
  let H := MulAction.stabilizer G i
  have : MulAction.IsPretransitive H β := h1trans_stab
  let _ : Fintype β := Fintype.ofFinite β
  have hβ_card : Fintype.card β = Fintype.card ι - 1 := by
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
    exact SubMulAction.nat_card_ofStabilizer_eq G i
  have hβ_pos : 1 ≤ Fintype.card β := by omega
  let A : Set (β → Bool) := C.extrinsicBitErasureEvent i
  have hA_up : IsUpperSet A := C.isUpperSet_extrinsicBitErasureEvent i
  have hA_inv : ∀ (h : H) (ω' : β → Bool), (fun j ↦ ω' (h • j)) ∈ A ↔ ω' ∈ A := by
    intro h ω'
    let ψ : ({i}ᶜ : Set ι) → Bool := fun j ↦ ω' (⟨j.val, j.property⟩ : β)
    let ψ' : ({i}ᶜ : Set ι) → Bool := fun j ↦ ω' (h • (⟨j.val, j.property⟩ : β))
    have h1 : (fun j ↦ ω' (h • j)) ∈ A ↔ ψ' ∈ C.extrinsicBitErasureEvent i := Iff.rfl
    have h2 : ω' ∈ A ↔ ψ ∈ C.extrinsicBitErasureEvent i := Iff.rfl
    rw [h1, h2, mem_extrinsicBitErasureEvent, mem_extrinsicBitErasureEvent]
    let g : G := (h : G)
    have hgi : (g : Equiv.Perm ι) i = i := h.property
    constructor
    · rintro ⟨c, hc, hci, hsupp⟩
      refine ⟨c ∘ (g : Equiv.Perm ι).symm,
        AdditiveCode.comp_symm_mem_of_mem_permutationAut g.property hc, ?_, fun m hm hcm ↦ ?_⟩
      · have hgi_symm : (g : Equiv.Perm ι).symm i = i :=
          (g : Equiv.Perm ι).symm_apply_eq.mpr hgi.symm
        simpa [hgi_symm] using hci
      · have hne : (g : Equiv.Perm ι).symm m ≠ i := fun heq ↦
          hm (by rw [← hgi, ← heq, Equiv.apply_symm_apply])
        have hstep := hsupp ((g : Equiv.Perm ι).symm m) hne hcm
        have hsmul : h • (⟨(g : Equiv.Perm ι).symm m, hne⟩ : β) = ⟨m, hm⟩ := by
          ext
          change (g : Equiv.Perm ι) ((g : Equiv.Perm ι).symm m) = m
          simp
        simpa [ψ', ψ, hsmul] using hstep
    · rintro ⟨d, hd, hdi, hsupp⟩
      have hg_inv : (g : Equiv.Perm ι)⁻¹ ∈ G := Subgroup.inv_mem _ g.property
      refine ⟨d ∘ (g : Equiv.Perm ι), ?_, ?_, fun k hk hck ↦ ?_⟩
      · simpa [Equiv.Perm.inv_def] using
          AdditiveCode.comp_symm_mem_of_mem_permutationAut hg_inv hd
      · simpa [hgi] using hdi
      · have hne : (g : Equiv.Perm ι) k ≠ i := fun heq ↦
          hk ((g : Equiv.Perm ι).injective (heq.trans hgi.symm))
        have hstep := hsupp ((g : Equiv.Perm ι) k) hne hck
        have hsmul : h • (⟨k, hk⟩ : β) = ⟨(g : Equiv.Perm ι) k, hne⟩ := rfl
        simpa [ψ', ψ, hsmul] using hstep
  have hpStar_i : (ProbabilityTheory.bernoulliHomMeasure β pStar).real A = 1 / 2 := by
    change (ProbabilityTheory.bernoulliHomMeasure ({i}ᶜ : Set ι) pStar).real
      (C.extrinsicBitErasureEvent i) = 1 / 2
    rw [C.bernoulliHomMeasure_real_extrinsicBitErasureEvent_eq pStar i,
      extrinsicBitErasure_prob_eq_of_isPretransitive C pStar i₀ i, hpStar]
  have hdec := ProbabilityTheory.transitive_sharp_threshold_le
    (G := H) (ι := β) hβ_pos hA_up hA_inv hpStar_i hp
  have heq_prob : (ProbabilityTheory.bernoulliHomMeasure ι p).real
        {ω | i ∈ subcodeSupport (C.erasureSubcode (ProbabilityTheory.setCoord ω i true))} =
      (ProbabilityTheory.bernoulliHomMeasure β p).real A :=
    (C.bernoulliHomMeasure_real_extrinsicBitErasureEvent_eq p i).symm
  rw [heq_prob]
  refine hdec.trans_eq ?_
  have hcard_cast : (Fintype.card β : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    rw [hβ_card, Nat.cast_sub (by omega : 1 ≤ Fintype.card ι), Nat.cast_one]
  rw [hcard_cast]

/-- **KKMPS 2-transitive bit-erasure decay (full bit-erasure form)**: under the hypotheses of
`extrinsicBitErasure_prob_le_of_isMultiplyPretransitive`, the bit-erasure probability
`(bernoulliHomMeasure ι p).real (C.bitErasureEvent i)` satisfies the same exponential bound. -/
theorem bitErasure_prob_le_of_isMultiplyPretransitive
    (C : LinearCode F ι) (hcard : 2 ≤ Fintype.card ι)
    (h2trans : MulAction.IsMultiplyPretransitive
      (AdditiveCode.permutationAut C.toAddSubgroup) ι 2)
    (i₀ : ι) {pStar p : unitInterval}
    (hpStar : (ProbabilityTheory.bernoulliHomMeasure ι pStar).real
      {ω | i₀ ∈ subcodeSupport (C.erasureSubcode (ProbabilityTheory.setCoord ω i₀ true))} = 1 / 2)
    (hp : p ≤ pStar) (i : ι) :
    (ProbabilityTheory.bernoulliHomMeasure ι p).real (C.bitErasureEvent i) ≤
      Real.exp (-((pStar : ℝ) - (p : ℝ)) * Real.logb 2 (Fintype.card ι - 1)) := by
  rw [C.bernoulliHomMeasure_real_bitErasureEvent p i,
    C.bernoulliHomMeasure_real_extrinsicBitErasureEvent_eq p i]
  have hmul : (p : ℝ) * (ProbabilityTheory.bernoulliHomMeasure ι p).real
        {ω | i ∈ subcodeSupport (C.erasureSubcode (ProbabilityTheory.setCoord ω i true))} ≤
      (ProbabilityTheory.bernoulliHomMeasure ι p).real
        {ω | i ∈ subcodeSupport (C.erasureSubcode (ProbabilityTheory.setCoord ω i true))} :=
    mul_le_of_le_one_left MeasureTheory.measureReal_nonneg (unitInterval.le_one p)
  exact hmul.trans
    (C.extrinsicBitErasure_prob_le_of_isMultiplyPretransitive hcard h2trans i₀ hpStar hp i)

end MultiplyPretransitive

/-- Every nontrivial proper linear code with a transitive permutation automorphism group admits an
extrinsic bit-erasure half-threshold `pStar ∈ (0, 1)`. -/
theorem exists_extrinsicBitThreshold_eq_half {F ι : Type*} [Field F] [Finite ι]
    (C : LinearCode F ι) (hbot : C ≠ ⊥) (htop : C ≠ ⊤)
    (h1trans : MulAction.IsPretransitive (AdditiveCode.permutationAut C.toAddSubgroup) ι)
    (i₀ : ι) :
    ∃ pStar : unitInterval, 0 < (pStar : ℝ) ∧ (pStar : ℝ) < 1 ∧
      (ProbabilityTheory.bernoulliHomMeasure ι pStar).real
        {ω | i₀ ∈ subcodeSupport (C.erasureSubcode (ProbabilityTheory.setCoord ω i₀ true))} =
        1 / 2 := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype ({i₀}ᶜ : Set ι) := Fintype.ofFinite ({i₀}ᶜ : Set ι)
  let G := AdditiveCode.permutationAut C.toAddSubgroup
  have : MulAction.IsPretransitive G ι := h1trans
  let A : Set (({i₀}ᶜ : Set ι) → Bool) := C.extrinsicBitErasureEvent i₀
  let f : ℝ → ℝ := fun s ↦ ProbabilityTheory.multilinearExt A (fun _ ↦ s)
  have hcont : Continuous f :=
    (ProbabilityTheory.contDiff_multilinearExt A).continuous.comp
      (continuous_pi fun _ ↦ continuous_id)
  have hnot_single : Pi.single i₀ (1 : F) ∉ C := by
    intro hmem
    apply htop
    rw [eq_top_iff]
    intro x _
    have hbasis : ∀ j : ι, Pi.single j (1 : F) ∈ C := fun j ↦ by
      obtain ⟨g, hgj⟩ := MulAction.exists_smul_eq G i₀ j
      change (g : Equiv.Perm ι) i₀ = j at hgj
      have hcomp : Pi.single i₀ (1 : F) ∘ (g : Equiv.Perm ι).symm ∈ C :=
        AdditiveCode.comp_symm_mem_of_mem_permutationAut g.property hmem
      have hpi : Pi.single i₀ (1 : F) ∘ (g : Equiv.Perm ι).symm = Pi.single j (1 : F) := by
        ext k
        by_cases hkj : k = j
        · subst hkj
          rw [← hgj]
          simp [Function.comp_apply]
        · have hne : (g : Equiv.Perm ι).symm k ≠ i₀ := fun heq ↦
            hkj (by rw [← hgj, ← heq, Equiv.apply_symm_apply])
          simp [Function.comp_apply, hkj, hne]
      rwa [hpi] at hcomp
    have hx_sum : x = ∑ j : ι, x j • Pi.single j (1 : F) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx_sum]
    exact Submodule.sum_mem C fun j _ ↦ C.smul_mem (x j) (hbasis j)
  have h0_notMem : (fun _ : ({i₀}ᶜ : Set ι) ↦ false) ∉ A := by
    intro hmem
    rcases mem_extrinsicBitErasureEvent.mp hmem with ⟨c, hc, hci, hsupp⟩
    have hc_eq : c = c i₀ • Pi.single i₀ (1 : F) := by
      ext j
      by_cases hji : j = i₀
      · subst hji; simp
      · by_contra hcj
        have hfalse := hsupp j hji (by simpa [hji] using hcj)
        simp at hfalse
    have hsmul : (c i₀)⁻¹ • c ∈ C := C.smul_mem (c i₀)⁻¹ hc
    have hpi : (c i₀)⁻¹ • c = Pi.single i₀ (1 : F) := by
      conv_lhs => rhs; rw [hc_eq]
      rw [smul_smul, inv_mul_cancel₀ hci, one_smul]
    rw [hpi] at hsmul
    exact hnot_single hsmul
  have h1_mem : (fun _ : ({i₀}ᶜ : Set ι) ↦ true) ∈ A := by
    have hex : ∃ c ∈ C, c ≠ (0 : ι → F) := by
      by_contra h
      push Not at h
      exact hbot (eq_bot_iff.mpr fun x hx ↦ h x hx)
    rcases hex with ⟨c, hc, hc0⟩
    obtain ⟨j, hcj⟩ := Function.ne_iff.mp hc0
    obtain ⟨g, hgj⟩ := MulAction.exists_smul_eq G i₀ j
    change (g : Equiv.Perm ι) i₀ = j at hgj
    have hg_inv : (g : Equiv.Perm ι)⁻¹ ∈ G := Subgroup.inv_mem _ g.property
    have hd_mem : c ∘ (g : Equiv.Perm ι) ∈ C := by
      simpa [Equiv.Perm.inv_def] using
        AdditiveCode.comp_symm_mem_of_mem_permutationAut hg_inv hc
    refine mem_extrinsicBitErasureEvent.mpr ⟨c ∘ (g : Equiv.Perm ι), hd_mem, ?_, fun _ _ _ ↦ rfl⟩
    change c ((g : Equiv.Perm ι) i₀) ≠ 0
    rwa [hgj]
  have hf0 : f 0 = 0 := by
    have heq := ProbabilityTheory.multilinearExt_const_coe_eq_bernoulliHomMeasure_real
      (0 : unitInterval) A
    rw [ProbabilityTheory.bernoulliHomMeasure_zero, MeasureTheory.measureReal_def,
      MeasureTheory.Measure.dirac_apply' _ (by
        rw [MeasurableSet, ProbabilityTheory.measurableSpace_pi_bool_eq_top]; trivial)] at heq
    simpa [f, h0_notMem] using heq
  have hf1 : f 1 = 1 := by
    have heq := ProbabilityTheory.multilinearExt_const_coe_eq_bernoulliHomMeasure_real
      (1 : unitInterval) A
    rw [ProbabilityTheory.bernoulliHomMeasure_one, MeasureTheory.measureReal_def,
      MeasureTheory.Measure.dirac_apply' _ (by
        rw [MeasurableSet, ProbabilityTheory.measurableSpace_pi_bool_eq_top]; trivial)] at heq
    simpa [f, h1_mem] using heq
  have hivt := intermediate_value_Ioo (zero_le_one : (0 : ℝ) ≤ 1) hcont.continuousOn
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (f 0) (f 1) := by rw [hf0, hf1]; norm_num
  obtain ⟨s, hs_mem, hs_eq⟩ := hivt hhalf
  refine ⟨⟨s, hs_mem.1.le, hs_mem.2.le⟩, hs_mem.1, hs_mem.2, ?_⟩
  rw [← C.bernoulliHomMeasure_real_extrinsicBitErasureEvent_eq _ i₀,
    ← ProbabilityTheory.multilinearExt_const_coe_eq_bernoulliHomMeasure_real]
  exact hs_eq

end TransitiveBitErasure

end TauCeti.LinearCode

/-! ### Concrete non-degenerate witness on `singleParityCheckCode (ZMod 2) (Fin 4)` -/

namespace InformationTheory.Coding

section Witnesses

/-- Concrete non-degenerate witness on the `[4, 3, 2]_2` binary single-parity-check code
`singleParityCheckCode (ZMod 2) (Fin 4)`: it has dimension `3`, minimum weight `d_1 = 2`, a
2-transitive permutation automorphism group, minimal positive downward boundary size `2`, an
interior half-threshold `pStar ∈ (0, 1)` where the KKMPS bit-erasure decay holds, and satisfies
the inverse-threshold area gap inequality `≤ 1 / 2`. -/
theorem exists_erasureBoundary_spc_four_witness :
    ∃ pStar : unitInterval,
      Module.finrank (ZMod 2) (TauCeti.singleParityCheckCode (ZMod 2) (Fin 4)) = 3 ∧
      TauCeti.generalizedHammingWeight (TauCeti.singleParityCheckCode (ZMod 2) (Fin 4)) 1 = 2 ∧
      MulAction.IsMultiplyPretransitive
        (TauCeti.AdditiveCode.permutationAut
          (TauCeti.singleParityCheckCode (ZMod 2) (Fin 4)).toAddSubgroup) (Fin 4) 2 ∧
      ProbabilityTheory.minPosDownBoundarySize
        (TauCeti.LinearCode.erasureDimEvent
          (TauCeti.singleParityCheckCode (ZMod 2) (Fin 4)) 1) = 2 ∧
      0 < (pStar : ℝ) ∧ (pStar : ℝ) < 1 ∧
      (ProbabilityTheory.bernoulliHomMeasure (Fin 4) pStar).real
        {ω | (0 : Fin 4) ∈ TauCeti.subcodeSupport
          (TauCeti.LinearCode.erasureSubcode (TauCeti.singleParityCheckCode (ZMod 2) (Fin 4))
            (ProbabilityTheory.setCoord ω 0 true))} = 1 / 2 ∧
      (∀ (p : unitInterval), p ≤ pStar → ∀ i : Fin 4,
        (ProbabilityTheory.bernoulliHomMeasure (Fin 4) p).real
          (TauCeti.LinearCode.bitErasureEvent
            (TauCeti.singleParityCheckCode (ZMod 2) (Fin 4)) i) ≤
          Real.exp (-((pStar : ℝ) - (p : ℝ)) * Real.logb 2 (Fintype.card (Fin 4) - 1))) ∧
      ∫ α in (0 : ℝ)..1,
        (((TauCeti.LinearCode.erasureThresholdEquiv
              (TauCeti.singleParityCheckCode (ZMod 2) (Fin 4)) 2
              (by omega) (by rw [TauCeti.finrank_singleParityCheckCode]; simp)).symm
            (Set.projIcc 0 1 zero_le_one α) : unitInterval) : ℝ) -
          (((TauCeti.LinearCode.erasureThresholdEquiv
              (TauCeti.singleParityCheckCode (ZMod 2) (Fin 4)) 1
              (by omega) (by rw [TauCeti.finrank_singleParityCheckCode]; simp)).symm
            (Set.projIcc 0 1 zero_le_one α) : unitInterval) : ℝ) ≤
        1 / (TauCeti.generalizedHammingWeight
          (TauCeti.singleParityCheckCode (ZMod 2) (Fin 4)) 1 : ℝ) := by
  let C : TauCeti.LinearCode (ZMod 2) (Fin 4) := TauCeti.singleParityCheckCode (ZMod 2) (Fin 4)
  have hdim : Module.finrank (ZMod 2) C = 3 := by
    simp [C, TauCeti.finrank_singleParityCheckCode]
  have hmds : TauCeti.IsMDS C := TauCeti.isMDS_singleParityCheckCode (by decide)
  have hd1 : TauCeti.generalizedHammingWeight C 1 = 2 := by
    rw [TauCeti.generalizedHammingWeight_eq_of_isMDS hmds le_rfl (by omega), hdim, Fintype.card_fin]
  have haut : TauCeti.AdditiveCode.permutationAut C.toAddSubgroup = ⊤ := by
    rw [eq_top_iff]
    intro π _
    rw [TauCeti.AdditiveCode.mem_permutationAut]
    ext x
    simp only [C, TauCeti.AdditiveCode.mem_reindex, Submodule.mem_toAddSubgroup,
      TauCeti.mem_singleParityCheckCode, Equiv.symm_symm]
    simp only [Function.comp_apply, Equiv.sum_comp]
  have h2trans : MulAction.IsMultiplyPretransitive
      (TauCeti.AdditiveCode.permutationAut C.toAddSubgroup) (Fin 4) 2 := by
    rw [MulAction.is_two_pretransitive_iff]
    intro a b c d hab hcd
    have hperm : MulAction.IsMultiplyPretransitive (Equiv.Perm (Fin 4)) (Fin 4) 2 :=
      Equiv.Perm.isMultiplyPretransitive (Fin 4) 2
    obtain ⟨π, hπa, hπb⟩ := (MulAction.is_two_pretransitive_iff.mp hperm) hab hcd
    exact ⟨⟨π, haut ▸ Subgroup.mem_top π⟩, hπa, hπb⟩
  have hmin_ge : 2 ≤ ProbabilityTheory.minPosDownBoundarySize
      (TauCeti.LinearCode.erasureDimEvent C 1) :=
    calc
      2 = TauCeti.generalizedHammingWeight C 1 := hd1.symm
      _ ≤ ProbabilityTheory.minPosDownBoundarySize
          (TauCeti.LinearCode.erasureDimEvent C 1) :=
        TauCeti.LinearCode.tillichZemor_le_minPosDownBoundarySize C le_rfl (by omega)
  have hmin_le : ProbabilityTheory.minPosDownBoundarySize
      (TauCeti.LinearCode.erasureDimEvent C 1) ≤ 2 := by
    let ω₀ : Fin 4 → Bool := ![true, true, false, false]
    let w₀ : Fin 4 → ZMod 2 := ![1, 1, 0, 0]
    have hw₀_mem : w₀ ∈ TauCeti.LinearCode.erasureSubcode C ω₀ := by
      rw [TauCeti.LinearCode.mem_erasureSubcode, TauCeti.mem_singleParityCheckCode]
      refine ⟨by decide, fun i hi ↦ ?_⟩
      fin_cases i <;> simp_all [w₀, ω₀]
    have hsub_span : TauCeti.LinearCode.erasureSubcode C ω₀ = Submodule.span (ZMod 2) {w₀} := by
      refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw₀_mem))
      intro v hv
      rcases TauCeti.LinearCode.mem_erasureSubcode.mp hv with ⟨hvC, hvsupp⟩
      have hv2 : v 2 = 0 := by
        by_contra h; exact Bool.false_ne_true (hvsupp 2 h)
      have hv3 : v 3 = 0 := by
        by_contra h; exact Bool.false_ne_true (hvsupp 3 h)
      have hsum : ∑ i : Fin 4, v i = 0 := by
        simpa [C, TauCeti.mem_singleParityCheckCode] using hvC
      rw [Fin.sum_univ_four, hv2, hv3, add_zero, add_zero] at hsum
      have hadd_eq : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
      have hv1 : v 1 = v 0 := hadd_eq (v 0) (v 1) hsum
      rw [Submodule.mem_span_singleton]
      refine ⟨v 0, ?_⟩
      ext i
      fin_cases i <;> simp [w₀, hv1, hv2, hv3]
    have hdim₀ : Module.finrank (ZMod 2) (TauCeti.LinearCode.erasureSubcode C ω₀) = 1 := by
      rw [hsub_span, finrank_span_singleton (by decide : w₀ ≠ 0)]
    have hsupp₀ : TauCeti.subcodeSupport (TauCeti.LinearCode.erasureSubcode C ω₀) = {0, 1} := by
      rw [hsub_span, TauCeti.subcodeSupport_span_singleton]
      ext i
      fin_cases i <;> simp [w₀]
    have hdb : ProbabilityTheory.downBoundarySize
        (TauCeti.LinearCode.erasureDimEvent C 1) ω₀ = 2 := by
      rw [TauCeti.LinearCode.downBoundarySize_erasureDimEvent_eq_ncard C le_rfl hdim₀, hsupp₀]
      simp
    calc
      ProbabilityTheory.minPosDownBoundarySize (TauCeti.LinearCode.erasureDimEvent C 1) ≤
          ProbabilityTheory.downBoundarySize (TauCeti.LinearCode.erasureDimEvent C 1) ω₀ :=
        ProbabilityTheory.minPosDownBoundarySize_le (by rw [hdb]; omega)
      _ = 2 := hdb
  have hmin : ProbabilityTheory.minPosDownBoundarySize
      (TauCeti.LinearCode.erasureDimEvent C 1) = 2 :=
    le_antisymm hmin_le hmin_ge
  have hbot : C ≠ ⊥ := (TauCeti.isMDS_def C).mp hmds |>.1
  have htop : C ≠ ⊤ := fun h ↦ by
    have hdim_top : Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin 4 → ZMod 2)) = 3 := by
      rw [← h]
      exact hdim
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim_top
    omega
  have : MulAction.IsMultiplyPretransitive
      (TauCeti.AdditiveCode.permutationAut C.toAddSubgroup) (Fin 4) 2 := h2trans
  have h1trans : MulAction.IsPretransitive
      (TauCeti.AdditiveCode.permutationAut C.toAddSubgroup) (Fin 4) :=
    MulAction.isPretransitive_of_is_two_pretransitive
  obtain ⟨pStar, hp0, hp1, hpStar⟩ :=
    TauCeti.LinearCode.exists_extrinsicBitThreshold_eq_half C hbot htop h1trans 0
  refine ⟨pStar, hdim, hd1, h2trans, hmin, hp0, hp1, hpStar, fun p hp i ↦ ?_, ?_⟩
  · exact TauCeti.LinearCode.bitErasure_prob_le_of_isMultiplyPretransitive
      C (by decide) h2trans 0 hpStar hp i
  · exact TauCeti.LinearCode.integral_erasureThresholdEquiv_symm_sub_le C le_rfl (by omega)

end Witnesses

end InformationTheory.Coding
