module

public import PaperLib.Analysis.CrouzeixTheorem.CrouzeixConjecture
public import PaperLib.Analysis.InnerProductSpace.LumerRange
public import Mathlib.Analysis.Normed.Module.DoubleDual

import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Normed.Operator.DunfordPettis.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Compact Numerical Ranges and Crouzeix's Linear Bound

This module develops three companion chapters to
`PaperLib.Analysis.InnerProductSpace.LumerRange`:

1. **Small-parameter Lumer quotients and exponential support criterion**:
   - The directional-derivative limit of Lumer's difference quotient
     `((‖1 + r • T‖ - 1) / r) → T.supRe` as `r → 0⁺`
     (`ContinuousLinearMap.tendsto_lumerQuotient_right`) and along rotated directions
     `Complex.exp (Complex.I * θ)` (`ContinuousLinearMap.tendsto_lumerQuotient_exp`).
   - Sufficiency of the exponential support values `Complex.reMulDual (Complex.exp (Complex.I * θ))`
     for `θ ∈ Set.Icc (-Real.pi) Real.pi` to decide inclusion and equality of `ConvexBody ℂ`
     (`ConvexBody.coe_subset_of_forall_supportFun_reMulDual_exp_le`,
     `ConvexBody.eq_of_forall_supportFun_reMulDual_exp_eq`).

2. **Hilbert-space reflexivity and compactness of compact-operator numerical ranges**:
   - Fréchet–Riesz proof of Hilbert-space reflexivity
     (`InnerProductSpace.surjective_inclusionInDoubleDual`).
   - Exact identification of the quadratic-form image of the closed unit ball as
     `convexHull ℝ (insert 0 T.numericalRange)`
     (`ContinuousLinearMap.image_closedBall_numericalRange_eq`), and compactness of that hull for
     every compact operator on a complete Hilbert space via reflexivity and weak sequential
     compactness
     (`ContinuousLinearMap.isCompact_convexHull_insert_zero_numericalRange_of_isCompactOperator`).
   - Complete compactness criterion for infinite-dimensional compact operators:
     `W(T)` is compact if and only if `0 ∈ W(T)`
     (`ContinuousLinearMap.isCompact_numericalRange_iff_zero_mem_of_not_finiteDimensional`), with
     `closure W(T) = convexHull ℝ (insert 0 W(T))`
     (`ContinuousLinearMap.closure_numericalRange_of_isCompactOperator`), illustrated by
     `¬ IsCompact (invSuccDiagLp (𝕜 := 𝕜)).numericalRange` versus the compact numerical range of
     `InnerProductSpace.rankOne 𝕜 (lp.single 2 0 1) (lp.single 2 1 1)` on `lp (fun _ : ℕ ↦ 𝕜) 2`.

3. **Space-scoped Crouzeix conjecture predicates and proved linear bound**:
   - `ContinuousLinearMap.HasNumericalRangeSpectralBound`,
     `ContinuousLinearMap.CrouzeixConjectureOn`, and the specialization
     `ContinuousLinearMap.CrouzeixConjecture.crouzeixConjectureOn` from
     `ContinuousLinearMap.CrouzeixConjecture`.
   - Complete proof of Crouzeix's inequality with constant `2` for every affine linear operator
     `a • T + b • 1` (`ContinuousLinearMap.norm_linear_le_two_mul_sSup_numericalRange`) and every
     polynomial of degree at most `1`
     (`ContinuousLinearMap.norm_aeval_le_two_mul_sSup_numericalRange_of_natDegree_le_one`), together
     with the sharpness witness `jordanShiftFinTwo` and `Polynomial.X` showing that `C = 2` cannot
     be improved.

## Main declarations

- `ContinuousLinearMap.tendsto_lumerQuotient_right`,
  `ContinuousLinearMap.tendsto_lumerQuotient_exp`: small-parameter Lumer quotients.
- `ConvexBody.coe_subset_of_forall_supportFun_reMulDual_exp_le`,
  `ConvexBody.eq_of_forall_supportFun_reMulDual_exp_eq`: support-function criterion on `[-π, π]`.
- `InnerProductSpace.surjective_inclusionInDoubleDual`: reflexivity of complete Hilbert spaces.
- `ContinuousLinearMap.image_closedBall_numericalRange_eq`,
  `ContinuousLinearMap.isCompact_convexHull_insert_zero_numericalRange_of_isCompactOperator`,
  `ContinuousLinearMap.isCompact_numericalRange_of_zero_mem`,
  `ContinuousLinearMap.closure_numericalRange_of_isCompactOperator`,
  `ContinuousLinearMap.isCompact_numericalRange_iff_zero_mem_of_not_finiteDimensional`:
  characterization of compactness of the numerical range of a compact operator.
- `ContinuousLinearMap.not_isCompact_numericalRange_invSuccDiagLp`,
  `ContinuousLinearMap.isCompact_numericalRange_rankOne_lp_single`: non-compact vs. compact
  infinite-dimensional compact-operator witnesses.
- `ContinuousLinearMap.HasNumericalRangeSpectralBound`,
  `ContinuousLinearMap.CrouzeixConjectureOn`,
  `ContinuousLinearMap.CrouzeixConjecture.crouzeixConjectureOn`,
  `ContinuousLinearMap.norm_linear_le_two_mul_sSup_numericalRange`,
  `ContinuousLinearMap.norm_aeval_le_two_mul_sSup_numericalRange_of_natDegree_le_one`,
  `ContinuousLinearMap.opNorm_aeval_jordanShiftFinTwo_X_eq_two_mul_sSup_numericalRange`:
  Crouzeix conjecture predicates, proved linear case, and sharpness.

## References

* Thomas Ransford, Nathan Walsh, *Norms of polynomials of the Volterra operator*,
  arXiv:2206.09947 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

/-! ### Small-Parameter Lumer Quotients -/

namespace ContinuousLinearMap

section LumerQuotient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]

/-- **Small-parameter Lumer quotient**: as `r → 0⁺`, `(‖1 + r • T‖ - 1) / r → T.supRe`. -/
theorem tendsto_lumerQuotient_right (T : H →L[ℂ] H) :
    Tendsto (fun r : ℝ ↦ (‖(1 : H →L[ℂ] H) + (r : ℂ) • T‖ - 1) / r)
      (𝓝[>] (0 : ℝ)) (𝓝 T.supRe) := by
  have hcomp : Tendsto (fun r : ℝ ↦ ‖(r⁻¹ : ℂ) • (1 : H →L[ℂ] H) + T‖ - r⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 T.supRe) := by
    have h0 := (tendsto_norm_smul_one_add_sub T).comp tendsto_inv_nhdsGT_zero
    simpa only [Function.comp_def, Complex.ofReal_inv] using h0
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hscale : (r⁻¹ : ℂ) • (1 : H →L[ℂ] H) + T =
      r⁻¹ • ((1 : H →L[ℂ] H) + (r : ℂ) • T) := by
    have h1 : r⁻¹ • (1 : H →L[ℂ] H) = ((r : ℂ)⁻¹) • (1 : H →L[ℂ] H) := by
      rw [← smul_one_smul ℂ r⁻¹ (1 : H →L[ℂ] H), Complex.real_smul, mul_one, Complex.ofReal_inv]
    have h2 : r⁻¹ • ((r : ℂ) • T) = T := by
      rw [← smul_assoc, Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne',
        Complex.ofReal_one, one_smul]
    rw [smul_add, h1, h2, add_comm]
  rw [hscale, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  ring

/-- **Exponential-direction Lumer quotient**: as `r → 0⁺`,
`(‖1 + (r * exp (I * θ)) • T‖ - 1) / r → (exp (I * θ) • T).supRe`. -/
theorem tendsto_lumerQuotient_exp (T : H →L[ℂ] H) (θ : ℝ) :
    Tendsto (fun r : ℝ ↦
        (‖(1 : H →L[ℂ] H) + ((r : ℂ) * Complex.exp (Complex.I * θ)) • T‖ - 1) / r)
      (𝓝[>] (0 : ℝ)) (𝓝 ((Complex.exp (Complex.I * θ) • T).supRe)) := by
  simpa only [mul_smul] using tendsto_lumerQuotient_right (Complex.exp (Complex.I * θ) • T)

end LumerQuotient

end ContinuousLinearMap

/-! ### Exponential Support-Function Criterion for `ConvexBody ℂ` -/

namespace ConvexBody

/-- If `K.supportFun (Complex.reMulDual (Complex.exp (I * θ))) ≤
L.supportFun (Complex.reMulDual (Complex.exp (I * θ)))` for all `θ ∈ [-π, π]`, then
`(K : Set ℂ) ⊆ (L : Set ℂ)`. -/
theorem coe_subset_of_forall_supportFun_reMulDual_exp_le {K L : ConvexBody ℂ}
    (h : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      K.supportFun (Complex.reMulDual (Complex.exp (Complex.I * θ))) ≤
        L.supportFun (Complex.reMulDual (Complex.exp (Complex.I * θ)))) :
    (K : Set ℂ) ⊆ (L : Set ℂ) := by
  change K ≤ L
  rw [ConvexBody.le_iff_forall_supportFun_le]
  intro f
  rw [Complex.eq_reMulDual f]
  set ζ : ℂ := Complex.mk (f 1) (-f Complex.I)
  by_cases hζ : ζ = 0
  · simp [hζ]
  · have hnorm_nn : 0 ≤ ‖ζ‖ := norm_nonneg ζ
    have hθ : ζ.arg ∈ Set.Icc (-Real.pi) Real.pi := Set.Ioc_subset_Icc_self ζ.arg_mem_Ioc
    have hζ_eq : ζ = (‖ζ‖ : ℂ) * Complex.exp (Complex.I * ζ.arg) := by
      have h0 := Complex.norm_mul_exp_arg_mul_I ζ
      rw [mul_comm (Complex.I : ℂ) (ζ.arg : ℂ)]
      exact h0.symm
    have hdual : Complex.reMulDual ζ =
        ‖ζ‖ • Complex.reMulDual (Complex.exp (Complex.I * ζ.arg)) := by
      rw [← Complex.reMulDual_smul_real, ← hζ_eq]
    rw [hdual, K.supportFun_smul_of_nonneg _ hnorm_nn,
      L.supportFun_smul_of_nonneg _ hnorm_nn]
    exact mul_le_mul_of_nonneg_left (h ζ.arg hθ) hnorm_nn

/-- Two planar convex bodies `K L : ConvexBody ℂ` coincide whenever their support functions agree
on `Complex.reMulDual (Complex.exp (I * θ))` for all `θ ∈ [-π, π]`. -/
theorem eq_of_forall_supportFun_reMulDual_exp_eq {K L : ConvexBody ℂ}
    (h : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      K.supportFun (Complex.reMulDual (Complex.exp (Complex.I * θ))) =
        L.supportFun (Complex.reMulDual (Complex.exp (Complex.I * θ)))) :
    K = L :=
  SetLike.coe_injective <| Set.Subset.antisymm
    (coe_subset_of_forall_supportFun_reMulDual_exp_le fun θ hθ ↦ (h θ hθ).le)
    (coe_subset_of_forall_supportFun_reMulDual_exp_le fun θ hθ ↦ (h θ hθ).ge)

end ConvexBody

/-! ### Hilbert-Space Reflexivity and Compact Numerical Ranges -/

namespace InnerProductSpace

/-- Every complete inner product space over `ℝ` or `ℂ` is reflexive. -/
theorem surjective_inclusionInDoubleDual {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E) := by
  intro φ
  let ψ : StrongDual 𝕜 E :=
    { toFun := fun y ↦ starRingEnd 𝕜 (φ (InnerProductSpace.toDual 𝕜 E y))
      map_add' := fun y z ↦ by simp
      map_smul' := fun c y ↦ by
        rw [LinearIsometryEquiv.map_smulₛₗ, ContinuousLinearMap.map_smul, smul_eq_mul,
          map_mul, RCLike.conj_conj, RingHom.id_apply, smul_eq_mul]
      cont := RCLike.continuous_conj.comp
        (φ.continuous.comp (InnerProductSpace.toDual 𝕜 E).continuous) }
  let x : E := (InnerProductSpace.toDual 𝕜 E).symm ψ
  refine ⟨x, ContinuousLinearMap.ext fun f ↦ ?_⟩
  let y : E := (InnerProductSpace.toDual 𝕜 E).symm f
  have hy : InnerProductSpace.toDual 𝕜 E y = f :=
    (InnerProductSpace.toDual 𝕜 E).apply_symm_apply f
  have hx : InnerProductSpace.toDual 𝕜 E x = ψ :=
    (InnerProductSpace.toDual 𝕜 E).apply_symm_apply ψ
  rw [NormedSpace.dual_def, ← hy]
  change (InnerProductSpace.toDual 𝕜 E y) x = φ (InnerProductSpace.toDual 𝕜 E y)
  rw [InnerProductSpace.toDual_apply_apply, ← inner_conj_symm,
    ← InnerProductSpace.toDual_apply_apply (x := x) (y := y), hx]
  simp [ψ]

end InnerProductSpace

namespace ContinuousLinearMap

section CompactNumericalRangeHull

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- On any inner product space, the quadratic-form image of the closed unit ball equals
`convexHull ℝ (insert 0 T.numericalRange)`. -/
theorem image_closedBall_numericalRange_eq (T : E →L[𝕜] E) :
    (fun x : E ↦ ⟪x, T x⟫_𝕜) '' Metric.closedBall 0 1 =
      convexHull ℝ (insert (0 : 𝕜) T.numericalRange) := by
  by_cases hE : Subsingleton E
  · have hball : Metric.closedBall (0 : E) 1 = {0} := by
      ext x; simp [Subsingleton.elim x 0]
    rw [hball, Set.image_singleton, T.numericalRange_eq_empty_of_subsingleton]
    simp [convexHull_singleton]
  · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hE
    let C : Set 𝕜 := {w : 𝕜 | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ z ∈ T.numericalRange, w = t • z}
    have hS_sub_C : (fun x : E ↦ ⟪x, T x⟫_𝕜) '' Metric.closedBall 0 1 ⊆ C := by
      rintro _ ⟨x, hx, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      by_cases hx0 : x = 0
      · obtain ⟨z₀, hz₀⟩ := T.numericalRange_nonempty
        exact ⟨0, ⟨le_rfl, zero_le_one⟩, z₀, hz₀, by simp [hx0]⟩
      · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let u : E := (‖x‖⁻¹ : 𝕜) • x
        have hu : ‖u‖ = 1 := by
          rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hnorm_pos,
            inv_mul_cancel₀ hnorm_pos.ne']
        have hxu : x = (‖x‖ : 𝕜) • u := by
          dsimp only [u]
          rw [smul_smul, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr hnorm_pos.ne'), one_smul]
        have hsq_mem : ‖x‖ ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨sq_nonneg _, by nlinarith [hnorm_pos.le]⟩
        refine ⟨‖x‖ ^ 2, hsq_mem, ⟪u, T u⟫_𝕜, T.inner_apply_self_mem_numericalRange hu, ?_⟩
        have hcalc : ⟪(‖x‖ : 𝕜) • u, T ((‖x‖ : 𝕜) • u)⟫_𝕜 = ‖x‖ ^ 2 • ⟪u, T u⟫_𝕜 := by
          rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal,
            RCLike.real_smul_eq_coe_mul, RCLike.ofReal_pow]
          ring
        rw [← hxu] at hcalc
        exact hcalc
    have hC_sub_S : C ⊆ (fun x : E ↦ ⟪x, T x⟫_𝕜) '' Metric.closedBall 0 1 := by
      rintro _ ⟨t, ht, z, hz, rfl⟩
      obtain ⟨u, hu, rfl⟩ := mem_numericalRange_iff.mp hz
      let x : E := (Real.sqrt t : 𝕜) • u
      have hx_ball : x ∈ Metric.closedBall (0 : E) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, RCLike.norm_ofReal,
          abs_of_nonneg (Real.sqrt_nonneg t), hu, mul_one]
        exact Real.sqrt_le_one.mpr ht.2
      refine ⟨x, hx_ball, ?_⟩
      dsimp only [x]
      rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal,
        RCLike.real_smul_eq_coe_mul, ← mul_assoc, ← RCLike.ofReal_mul, Real.mul_self_sqrt ht.1]
    have hSC : (fun x : E ↦ ⟪x, T x⟫_𝕜) '' Metric.closedBall 0 1 = C :=
      Set.Subset.antisymm hS_sub_C hC_sub_S
    rw [hSC]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, z, hz, rfl⟩
      have hmem : (1 - t) • (0 : 𝕜) + t • z ∈ segment ℝ (0 : 𝕜) z :=
        ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩
      rw [smul_zero, zero_add] at hmem
      exact segment_subset_convexHull (Set.mem_insert 0 _) (Set.mem_insert_of_mem 0 hz) hmem
    · refine convexHull_min ?_ ?_
      · intro w hw
        rcases hw with rfl | hw
        · obtain ⟨z₀, hz₀⟩ := T.numericalRange_nonempty
          exact ⟨0, ⟨le_rfl, zero_le_one⟩, z₀, hz₀, by simp⟩
        · exact ⟨1, ⟨zero_le_one, le_rfl⟩, w, hw, by simp⟩
      · rintro _ ⟨t₁, ht₁, z₁, hz₁, rfl⟩ _ ⟨t₂, ht₂, z₂, hz₂, rfl⟩ a b ha hb hab
        let t : ℝ := a * t₁ + b * t₂
        have ht_nn : 0 ≤ t := add_nonneg (mul_nonneg ha ht₁.1) (mul_nonneg hb ht₂.1)
        have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_nn, by nlinarith [ht₁.2, ht₂.2]⟩
        rcases ht_mem.1.eq_or_lt with ht0 | ht_pos
        · have h1 : a * t₁ = 0 := by nlinarith [ht₁.1, ht₂.1]
          have h2 : b * t₂ = 0 := by nlinarith [ht₁.1, ht₂.1]
          obtain ⟨z₀, hz₀⟩ := T.numericalRange_nonempty
          refine ⟨0, ⟨le_rfl, zero_le_one⟩, z₀, hz₀, ?_⟩
          rw [smul_smul, smul_smul, h1, h2, zero_smul, zero_smul, add_zero, zero_smul]
        · let z : 𝕜 := (a * t₁ / t) • z₁ + (b * t₂ / t) • z₂
          have hz_mem : z ∈ T.numericalRange := by
            refine T.convex_numericalRange hz₁ hz₂ (div_nonneg (mul_nonneg ha ht₁.1) ht_pos.le)
              (div_nonneg (mul_nonneg hb ht₂.1) ht_pos.le) ?_
            rw [← add_div]
            exact div_self ht_pos.ne'
          refine ⟨t, ht_mem, z, hz_mem, ?_⟩
          simp only [z, smul_add, smul_smul]
          congr 1 <;> field_simp [ht_pos.ne']

end CompactNumericalRangeHull

section CompactNumericalRangeComplete

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- For a compact operator `T` on a complete Hilbert space,
`convexHull ℝ (insert 0 T.numericalRange)` is compact. -/
theorem isCompact_convexHull_insert_zero_numericalRange_of_isCompactOperator {T : E →L[𝕜] E}
    (hT : IsCompactOperator T) :
    IsCompact (convexHull ℝ (insert (0 : 𝕜) T.numericalRange)) := by
  rw [← T.image_closedBall_numericalRange_eq]
  refine IsSeqCompact.isCompact fun y hy ↦ ?_
  choose x hx hyx using hy
  have hweak_compact : IsCompact (toWeakSpace 𝕜 E '' Metric.closedBall (0 : E) 1) :=
    TauCeti.isCompact_toWeakSpace_closedBall InnerProductSpace.surjective_inclusionInDoubleDual 0 1
  have hweak_seq : IsSeqCompact (toWeakSpace 𝕜 E '' Metric.closedBall (0 : E) 1) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact hweak_compact
  obtain ⟨-, ⟨a, ha, rfl⟩, φ, hφ, hlim⟩ :=
    hweak_seq fun n ↦ Set.mem_image_of_mem (toWeakSpace 𝕜 E) (hx n)
  refine ⟨⟪a, T a⟫_𝕜, Set.mem_image_of_mem _ ha, φ, hφ, ?_⟩
  have hT_lim : Tendsto (fun n ↦ T (x (φ n))) atTop (𝓝 (T a)) :=
    (isDunfordPettis_def.mp hT.isDunfordPettis) hlim
  have hweak_inner : Tendsto (fun n ↦ ⟪T a, x (φ n)⟫_𝕜) atTop (𝓝 ⟪T a, a⟫_𝕜) := by
    have hfun := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim)
      (InnerProductSpace.toDual 𝕜 E (T a))
    simpa [InnerProductSpace.toDual_apply_apply] using hfun
  have hright : Tendsto (fun n ↦ ⟪x (φ n), T a⟫_𝕜) atTop (𝓝 ⟪a, T a⟫_𝕜) := by
    have hconj : Tendsto (fun n ↦ starRingEnd 𝕜 ⟪T a, x (φ n)⟫_𝕜) atTop
        (𝓝 (starRingEnd 𝕜 ⟪T a, a⟫_𝕜)) :=
      RCLike.continuous_conj.continuousAt.tendsto.comp hweak_inner
    simpa only [inner_conj_symm] using hconj
  have hdiff : Tendsto (fun n ↦ ⟪x (φ n), T (x (φ n))⟫_𝕜 - ⟪x (φ n), T a⟫_𝕜) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using (tendsto_sub_nhds_zero_iff.mpr hT_lim).norm)
    rw [← inner_sub_right]
    calc ‖⟪x (φ n), T (x (φ n)) - T a⟫_𝕜‖
        ≤ ‖x (φ n)‖ * ‖T (x (φ n)) - T a‖ := norm_inner_le_norm _ _
      _ ≤ 1 * ‖T (x (φ n)) - T a‖ := by
          gcongr
          simpa [Metric.mem_closedBall, dist_zero_right] using hx (φ n)
      _ = ‖T (x (φ n)) - T a‖ := one_mul _
  have hsum := hdiff.add hright
  simp only [sub_add_cancel, zero_add] at hsum
  exact hsum.congr fun n ↦ hyx (φ n)

/-- If `T` is a compact operator on a complete Hilbert space and `(0 : 𝕜) ∈ T.numericalRange`, then
`T.numericalRange` is compact. -/
theorem isCompact_numericalRange_of_zero_mem {T : E →L[𝕜] E} (hT : IsCompactOperator T)
    (h0 : (0 : 𝕜) ∈ T.numericalRange) : IsCompact T.numericalRange := by
  have hhull := isCompact_convexHull_insert_zero_numericalRange_of_isCompactOperator hT
  rwa [Set.insert_eq_of_mem h0, T.convex_numericalRange.convexHull_eq] at hhull

/-- On an infinite-dimensional complete Hilbert space, the closure of the numerical range of a
compact operator `T` equals `convexHull ℝ (insert 0 T.numericalRange)`. -/
theorem closure_numericalRange_of_isCompactOperator (hH : ¬ FiniteDimensional 𝕜 E)
    {T : E →L[𝕜] E} (hT : IsCompactOperator T) :
    closure T.numericalRange = convexHull ℝ (insert (0 : 𝕜) T.numericalRange) := by
  have hcompact := isCompact_convexHull_insert_zero_numericalRange_of_isCompactOperator hT
  have h0_cl : (0 : 𝕜) ∈ closure T.numericalRange :=
    zero_mem_closure_numericalRange_of_isCompactOperator hH hT
  refine Set.Subset.antisymm ?_ ?_
  · refine closure_minimal ?_ hcompact.isClosed
    exact (Set.subset_insert 0 T.numericalRange).trans (subset_convexHull ℝ _)
  · refine convexHull_min ?_ T.convex_numericalRange.closure
    exact Set.insert_subset h0_cl subset_closure

/-- On an infinite-dimensional complete Hilbert space, the closure of the numerical range of a
compact operator is compact. -/
theorem isCompact_closure_numericalRange_of_isCompactOperator (hH : ¬ FiniteDimensional 𝕜 E)
    {T : E →L[𝕜] E} (hT : IsCompactOperator T) :
    IsCompact (closure T.numericalRange) := by
  rw [closure_numericalRange_of_isCompactOperator hH hT]
  exact isCompact_convexHull_insert_zero_numericalRange_of_isCompactOperator hT

/-- **Compactness dichotomy for compact operators**: on an infinite-dimensional complete Hilbert
space, the numerical range of a compact operator `T` is compact if and only if
`(0 : 𝕜) ∈ T.numericalRange`. -/
theorem isCompact_numericalRange_iff_zero_mem_of_not_finiteDimensional
    (hH : ¬ FiniteDimensional 𝕜 E) {T : E →L[𝕜] E} (hT : IsCompactOperator T) :
    IsCompact T.numericalRange ↔ (0 : 𝕜) ∈ T.numericalRange := by
  refine ⟨fun hcomp ↦ ?_, isCompact_numericalRange_of_zero_mem hT⟩
  by_contra h0
  exact not_isClosed_numericalRange_of_isCompactOperator hH hT h0 hcomp.isClosed

end CompactNumericalRangeComplete

section CompactNumericalRangeWitnesses

/-- The diagonal compact operator `invSuccDiagLp` on `lp (fun _ : ℕ ↦ 𝕜) 2` has non-compact
numerical range. -/
theorem not_isCompact_numericalRange_invSuccDiagLp {𝕜 : Type*} [RCLike 𝕜] :
    ¬ IsCompact (invSuccDiagLp (𝕜 := 𝕜)).numericalRange := fun hcomp ↦
  not_isClosed_numericalRange_invSuccDiagLp hcomp.isClosed

/-- Every rank-one operator `InnerProductSpace.rankOne 𝕜 u v` on a normed inner product space is a
compact operator. -/
theorem isCompactOperator_rankOne {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (u v : E) :
    IsCompactOperator (InnerProductSpace.rankOne 𝕜 u v) := by
  change IsCompactOperator ((InnerProductSpace.rankOne 𝕜 u v : E →L[𝕜] E).toLinearMap)
  rw [isCompactOperator_iff_image_closedBall_subset_compact _ zero_lt_one]
  refine ⟨(fun c : 𝕜 ↦ c • u) '' Metric.closedBall (0 : 𝕜) ‖v‖, ?_, ?_⟩
  · exact (isCompact_closedBall (0 : 𝕜) ‖v‖).image (continuous_id.smul continuous_const)
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨⟪v, x⟫_𝕜, ?_, (InnerProductSpace.rankOne_apply u v x).symm⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    calc ‖⟪v, x⟫_𝕜‖ ≤ ‖v‖ * ‖x‖ := norm_inner_le_norm v x
      _ ≤ ‖v‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg v)
      _ = ‖v‖ := mul_one _

/-- On `lp (fun _ : ℕ ↦ 𝕜) 2`, the rank-one operator sending `e₁` to `e₀` has `0` in its numerical
range. -/
theorem zero_mem_numericalRange_rankOne_lp_single {𝕜 : Type*} [RCLike 𝕜] :
    (0 : 𝕜) ∈ (InnerProductSpace.rankOne 𝕜
      (lp.single (E := fun _ : ℕ ↦ 𝕜) 2 0 (1 : 𝕜))
      (lp.single (E := fun _ : ℕ ↦ 𝕜) 2 1 (1 : 𝕜))).numericalRange := by
  let e₀ : lp (fun _ : ℕ ↦ 𝕜) 2 := lp.single 2 0 1
  let e₁ : lp (fun _ : ℕ ↦ 𝕜) 2 := lp.single 2 1 1
  refine mem_numericalRange_iff.mpr ⟨e₀, ?_, ?_⟩
  · simp [e₀, lp.norm_single]
  · have h10 : ⟪e₁, e₀⟫_𝕜 = 0 := by
      have hsum : HasSum (fun n : ℕ ↦ ⟪e₁ n, e₀ n⟫_𝕜) ⟪e₁, e₀⟫_𝕜 := lp.hasSum_inner e₁ e₀
      have hzero : ∀ n : ℕ, ⟪e₁ n, e₀ n⟫_𝕜 = 0 := fun n ↦ by
        rcases eq_or_ne n 0 with rfl | hn0
        · simp [e₁]
        · simp [e₀, hn0]
      rw [← hsum.tsum_eq]
      simp only [hzero, tsum_zero]
    rw [InnerProductSpace.rankOne_apply, h10, zero_smul, inner_zero_right]

/-- Positive infinite-dimensional compactness witness: on `lp (fun _ : ℕ ↦ 𝕜) 2`, the compact
rank-one operator `rankOne 𝕜 (lp.single 2 0 1) (lp.single 2 1 1)` has compact numerical range. -/
theorem isCompact_numericalRange_rankOne_lp_single {𝕜 : Type*} [RCLike 𝕜] :
    IsCompact (InnerProductSpace.rankOne 𝕜
      (lp.single (E := fun _ : ℕ ↦ 𝕜) 2 0 (1 : 𝕜))
      (lp.single (E := fun _ : ℕ ↦ 𝕜) 2 1 (1 : 𝕜))).numericalRange :=
  isCompact_numericalRange_of_zero_mem (isCompactOperator_rankOne _ _)
    zero_mem_numericalRange_rankOne_lp_single

end CompactNumericalRangeWitnesses

/-! ### Crouzeix's Conjecture and Linear Bound -/

section Crouzeix

universe u

/-- Spectral-constant bound `‖p(T)‖ ≤ C * sup_{z ∈ W(T)} |p(z)|` for all complex polynomials `p`. -/
def HasNumericalRangeSpectralBound {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : H →L[ℂ] H) (C : ℝ) : Prop :=
  ∀ p : Polynomial ℂ,
    ‖Polynomial.aeval T p‖ ≤ C * sSup ((fun z : ℂ ↦ ‖Polynomial.eval z p‖) '' T.numericalRange)

lemma hasNumericalRangeSpectralBound_def {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : H →L[ℂ] H) (C : ℝ) :
    T.HasNumericalRangeSpectralBound C ↔
      ∀ p : Polynomial ℂ,
        ‖Polynomial.aeval T p‖ ≤
          C * sSup ((fun z : ℂ ↦ ‖Polynomial.eval z p‖) '' T.numericalRange) :=
  Iff.rfl

/-- **Crouzeix's conjecture on a fixed complex inner product space `H`** (M. Crouzeix, "Bounds on
analytic functions of matrices", *Integral Equations Operator Theory* 48 (2004), no. 4, 461–477):
every bounded linear operator `T : H →L[ℂ] H` satisfies Crouzeix's bound with constant `2`. -/
def CrouzeixConjectureOn (H : Type*) [SeminormedAddCommGroup H] [InnerProductSpace ℂ H] : Prop :=
  ∀ T : H →L[ℂ] H, T.HasNumericalRangeSpectralBound 2

lemma crouzeixConjectureOn_def (H : Type*) [SeminormedAddCommGroup H] [InnerProductSpace ℂ H] :
    CrouzeixConjectureOn H ↔ ∀ T : H →L[ℂ] H, T.HasNumericalRangeSpectralBound 2 :=
  Iff.rfl

/-- Under the universal Hilbert-space holomorphic conjecture
`ContinuousLinearMap.CrouzeixConjecture`, every complete complex Hilbert space `H` satisfies the
polynomial conjecture `CrouzeixConjectureOn H`. -/
theorem CrouzeixConjecture.crouzeixConjectureOn
    (hCr : ContinuousLinearMap.CrouzeixConjecture.{u}) (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    CrouzeixConjectureOn H :=
  fun T p ↦ hCr.norm_aeval_le_two T p

@[simp] theorem hasNumericalRangeSpectralBound_of_subsingleton {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Subsingleton H]
    (T : H →L[ℂ] H) (C : ℝ) : T.HasNumericalRangeSpectralBound C := by
  intro p
  have haeval : Polynomial.aeval T p = 0 := Subsingleton.elim _ 0
  rw [haeval, norm_zero, T.numericalRange_eq_empty_of_subsingleton, Set.image_empty,
    Real.sSup_empty, mul_zero]

@[simp] theorem crouzeixConjectureOn_of_subsingleton {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Subsingleton H] :
    CrouzeixConjectureOn H :=
  fun T ↦ T.hasNumericalRangeSpectralBound_of_subsingleton 2

@[simp] theorem hasNumericalRangeSpectralBound_zero_iff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H] {C : ℝ} :
    (0 : H →L[ℂ] H).HasNumericalRangeSpectralBound C ↔ 1 ≤ C := by
  refine ⟨fun h ↦ ?_, fun hC p ↦ ?_⟩
  · have h1 := h 1
    simpa [numericalRange_zero, norm_one] using h1
  · have haeval : Polynomial.aeval (0 : H →L[ℂ] H) p = algebraMap ℂ (H →L[ℂ] H) (p.coeff 0) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero]
    rw [haeval, Algebra.algebraMap_eq_smul_one, norm_smul, norm_one, mul_one, numericalRange_zero,
      Set.image_singleton, csSup_singleton, ← Polynomial.coeff_zero_eq_eval_zero]
    exact le_mul_of_one_le_left (norm_nonneg _) hC

/-- **Crouzeix's linear bound**: on every normed complex inner product space (including subsingleton
spaces), every affine linear operator `a • T + b • 1` satisfies
`‖a • T + b • 1‖ ≤ 2 * sSup ((fun z ↦ ‖a * z + b‖) '' T.numericalRange)`. -/
theorem norm_linear_le_two_mul_sSup_numericalRange {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : H →L[ℂ] H) (a b : ℂ) :
    ‖a • T + b • (1 : H →L[ℂ] H)‖ ≤
      2 * sSup ((fun z : ℂ ↦ ‖a * z + b‖) '' T.numericalRange) := by
  by_cases hH : Subsingleton H
  · have hzero : a • T + b • (1 : H →L[ℂ] H) = 0 := Subsingleton.elim _ 0
    rw [hzero, norm_zero, T.numericalRange_eq_empty_of_subsingleton, Set.image_empty,
      Real.sSup_empty, mul_zero]
  · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hH
    set S : H →L[ℂ] H := a • T + b • (1 : H →L[ℂ] H)
    have hS_range : S.numericalRange = (fun z : ℂ ↦ a * z + b) '' T.numericalRange := by
      ext w
      simp only [mem_numericalRange_iff, Set.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨⟪x, T x⟫_ℂ, ⟨x, hx, rfl⟩, ?_⟩
        simp [S, add_apply, smul_apply, one_def, id_apply, inner_add_right, inner_smul_right,
          inner_self_eq_norm_sq_to_K, hx]
      · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨x, hx, ?_⟩
        simp [S, add_apply, smul_apply, one_def, id_apply, inner_add_right, inner_smul_right,
          inner_self_eq_norm_sq_to_K, hx]
    have hrad : S.numericalRadius =
        sSup ((fun z : ℂ ↦ ‖a * z + b‖) '' T.numericalRange) := by
      rw [S.numericalRadius_def, hS_range, Set.image_image]
    rw [← hrad]
    exact S.opNorm_le_two_mul_numericalRadius

/-- **Crouzeix's inequality for polynomials of degree at most `1`**: for every `p : Polynomial ℂ`
with `p.natDegree ≤ 1`,
`‖Polynomial.aeval T p‖ ≤ 2 * sSup ((fun z ↦ ‖Polynomial.eval z p‖) '' T.numericalRange)`. -/
theorem norm_aeval_le_two_mul_sSup_numericalRange_of_natDegree_le_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : H →L[ℂ] H) {p : Polynomial ℂ}
    (hp : p.natDegree ≤ 1) :
    ‖Polynomial.aeval T p‖ ≤
      2 * sSup ((fun z : ℂ ↦ ‖Polynomial.eval z p‖) '' T.numericalRange) := by
  obtain ⟨a, b, rfl⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hp
  have haeval : Polynomial.aeval T (Polynomial.C a * Polynomial.X + Polynomial.C b) =
      a • T + b • (1 : H →L[ℂ] H) := by
    simp [Algebra.algebraMap_eq_smul_one]
  have heval : (fun z : ℂ ↦ ‖Polynomial.eval z (Polynomial.C a * Polynomial.X + Polynomial.C b)‖) =
      fun z : ℂ ↦ ‖a * z + b‖ := by
    ext z
    simp
  rw [haeval, heval]
  exact norm_linear_le_two_mul_sSup_numericalRange T a b

/-- Sharpness witness for Crouzeix's constant `2` on degree-`1` polynomials: for
`jordanShiftFinTwo` and `Polynomial.X`,
`‖Polynomial.aeval jordanShiftFinTwo Polynomial.X‖ = 2 * sup_{z ∈ W(J)} |z|`. -/
theorem opNorm_aeval_jordanShiftFinTwo_X_eq_two_mul_sSup_numericalRange :
    ‖Polynomial.aeval jordanShiftFinTwo (Polynomial.X : Polynomial ℂ)‖ =
      2 * sSup ((fun z : ℂ ↦ ‖Polynomial.eval z (Polynomial.X : Polynomial ℂ)‖) ''
        jordanShiftFinTwo.numericalRange) := by
  have himg : (fun z : ℂ ↦ ‖Polynomial.eval z (Polynomial.X : Polynomial ℂ)‖) ''
      jordanShiftFinTwo.numericalRange =
      norm '' jordanShiftFinTwo.numericalRange := by
    ext r
    simp
  rw [Polynomial.aeval_X, himg, ← jordanShiftFinTwo.numericalRadius_def, norm_jordanShiftFinTwo,
    numericalRadius_jordanShiftFinTwo]
  norm_num

end Crouzeix

end ContinuousLinearMap
