module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Cosine.HilbertBasis
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
public import TauCeti.MeasureTheory.Function.WeightL2Isometry
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# One-Dimensional Orthonormal Bases on the Unit Interval

This module provides the canonical one-dimensional probability spaces, continuous mode families,
`L²` Hilbert bases, and Stone--Weierstrass uniform density theorems on `[0, 1]` (`unitInterval`)
and the unit additive circle `AddCircle (1 : ℝ)` used in product ANOVA decompositions: the uniform
probability measure on `unitInterval`, the exponential Fourier modes on `AddCircle (1 : ℝ)`, the
half-period cosine basis on `(unitInterval, unitUniformMeasure)`, and the weighted Chebyshev basis
on `(unitInterval, unitChebyshevMeasure)`.

## Main declarations

* `unitInterval.unitUniformMeasure`, `unitInterval.isProbabilityMeasure_unitUniformMeasure`,
  `unitInterval.isOpenPosMeasure_unitUniformMeasure`,
  `unitInterval.map_val_unitUniformMeasure_eq_uniformMeasure`,
  `unitInterval.integral_unitUniformMeasure`, `unitInterval.integral_coe_unitUniformMeasure`,
  `unitInterval.memLp_continuous_unitUniformMeasure`
* `unitInterval.unitFourierFun`, `unitInterval.measurePreserving_coe_unitUniformMeasure`,
  `unitInterval.integral_coe_addCircle_unitUniformMeasure`,
  `AddCircle.integral_haarAddCircle_one_eq_intervalIntegral`,
  `AddCircle.dense_span_fourier_addCircle`, `AddCircle.fourierBasis_zero_ae_one`,
  `AddCircle.fourierBasis_eq_toLp`
* `unitInterval.unitCosineFun`, `unitInterval.chebyshevAngleToUnitUniformL2Equiv`,
  `unitInterval.chebyshevAngleToUnitUniformL2Equiv_def`,
  `unitInterval.coeFn_chebyshevAngleToUnitUniformL2Equiv`,
  `unitInterval.coeFn_chebyshevAngleToUnitUniformL2Equiv_symm`,
  `unitInterval.unitCosineBasis`, `unitInterval.unitCosineBasis_def`,
  `unitInterval.coeFn_unitCosineBasis`,
  `unitInterval.unitCosineBasis_eq_toLp`, `unitInterval.unitCosineBasis_zero_ae_one`,
  `unitInterval.unitCosineBasis_repr_eq_integral`, `unitInterval.dense_span_unitCosineFun`
* `unitInterval.unitChebyshevWeightReal`, `unitInterval.unitChebyshevMeasure`,
  `unitInterval.isProbabilityMeasure_unitChebyshevMeasure`,
  `unitInterval.isOpenPosMeasure_unitChebyshevMeasure`,
  `unitInterval.integral_unitChebyshevMeasure`,
  `unitInterval.memLp_continuous_unitChebyshevMeasure`, `unitInterval.unitChebyshevFun`,
  `unitInterval.unitChebyshevFun_eq_eval_T`, `unitInterval.chebyshevMeasureToUnitL2Equiv`,
  `unitInterval.chebyshevMeasureToUnitL2Equiv_def`,
  `unitInterval.coeFn_chebyshevMeasureToUnitL2Equiv`,
  `unitInterval.coeFn_chebyshevMeasureToUnitL2Equiv_symm`,
  `unitInterval.unitChebyshevBasis`, `unitInterval.unitChebyshevBasis_def`,
  `unitInterval.coeFn_unitChebyshevBasis`,
  `unitInterval.unitChebyshevBasis_eq_toLp`, `unitInterval.unitChebyshevBasis_zero_ae_one`,
  `unitInterval.unitChebyshevBasis_repr_eq_integral`, `unitInterval.dense_span_unitChebyshevFun`

## References

* Daniel Potts, Pascal Schröter, *ANOVA approximation with mixed tensor product basis on
  scattered points*, arXiv:2306.09174 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Real

private lemma two_mul_cos_nat_mul_cos_nat (m n : ℕ) (θ : ℝ) :
    2 * Real.cos (m * θ) * Real.cos (n * θ) =
      Real.cos ((m + n : ℕ) * θ) + Real.cos ((Int.natAbs ((m : ℤ) - n) : ℕ) * θ) := by
  have hcos : 2 * Real.cos ((m : ℝ) * θ) * Real.cos ((n : ℝ) * θ) =
      Real.cos ((m : ℝ) * θ + (n : ℝ) * θ) + Real.cos ((m : ℝ) * θ - (n : ℝ) * θ) := by
    rw [Real.cos_add, Real.cos_sub]; ring
  rw [hcos]
  congr 1
  · congr 1; push_cast; ring
  · have hsub : (m : ℝ) * θ - (n : ℝ) * θ = ((m : ℤ) - n : ℤ) * θ := by push_cast; ring
    rw [hsub]
    rcases le_total (n : ℤ) m with h | h
    · have hnat : (Int.natAbs ((m : ℤ) - n) : ℤ) = (m : ℤ) - n :=
        Int.natAbs_of_nonneg (sub_nonneg.mpr h)
      rw [← Int.cast_natCast (Int.natAbs ((m : ℤ) - n)), hnat]
    · have hnat : (Int.natAbs ((m : ℤ) - n) : ℤ) = -((m : ℤ) - n) :=
        Int.ofNat_natAbs_of_nonpos (sub_nonpos.mpr h)
      rw [← Real.cos_neg, ← Int.cast_natCast (Int.natAbs ((m : ℤ) - n)), hnat, Int.cast_neg,
        neg_mul]

private lemma memLp_continuous_of_isFiniteMeasure {E : Type*} [NormedAddCommGroup E]
    (μ : Measure unitInterval) [IsFiniteMeasure μ] (p : ℝ≥0∞) (f : C(unitInterval, E)) :
    MemLp f p μ := by
  have huniv : (Set.univ : Set unitInterval).Nonempty := ⟨0, Set.mem_univ 0⟩
  obtain ⟨x₀, -, hx₀⟩ :=
    isCompact_univ.exists_isMaxOn huniv (continuous_norm.comp f.continuous).continuousOn
  refine MemLp.of_bound f.continuous.aestronglyMeasurable ‖f x₀‖ ?_
  exact Filter.Eventually.of_forall fun x ↦ hx₀ (Set.mem_univ x)

private lemma cos_mode_mul_mem_span (f : ℕ → C(unitInterval, ℂ)) (θ : unitInterval → ℝ)
    (hf0 : f 0 = 1)
    (hfne : ∀ {k : ℕ}, k ≠ 0 → ∀ x, f k x = ((Real.sqrt 2 * Real.cos (k * θ x) : ℝ) : ℂ))
    (m n : ℕ) : f m * f n ∈ Submodule.span ℂ (Set.range f) := by
  by_cases hm : m = 0
  · subst hm
    rw [hf0, one_mul]
    exact Submodule.subset_span ⟨n, rfl⟩
  by_cases hn : n = 0
  · subst hn
    rw [hf0, mul_one]
    exact Submodule.subset_span ⟨m, rfl⟩
  let d : ℕ := Int.natAbs ((m : ℤ) - n)
  have hsm : m + n ≠ 0 := by omega
  have hmul : ∀ x : unitInterval,
      f m x * f n x =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * f (m + n) x +
          ((if d = 0 then (1 : ℝ) else 1 / Real.sqrt 2 : ℝ) : ℂ) * f d x := fun x ↦ by
    have htrig := two_mul_cos_nat_mul_cos_nat m n (θ x)
    have h2 : Real.sqrt 2 * Real.cos (m * θ x) * (Real.sqrt 2 * Real.cos (n * θ x)) =
        2 * Real.cos (m * θ x) * Real.cos (n * θ x) := by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      calc Real.sqrt 2 * Real.cos (m * θ x) * (Real.sqrt 2 * Real.cos (n * θ x))
          = (Real.sqrt 2 * Real.sqrt 2) * (Real.cos (m * θ x) * Real.cos (n * θ x)) := by ring
        _ = 2 * Real.cos (m * θ x) * Real.cos (n * θ x) := by rw [hsq]; ring
    rw [hfne hm x, hfne hn x, hfne hsm x, ← Complex.ofReal_mul, h2, htrig]
    have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    by_cases hd : d = 0
    · have hdn : Int.natAbs ((m : ℤ) - n) = 0 := hd
      have hfd : f d x = 1 := by rw [hd, hf0]; rfl
      have hite : (if d = 0 then (1 : ℝ) else 1 / Real.sqrt 2) = 1 := by simp [hd]
      rw [hite, hfd, mul_one, hdn, Nat.cast_zero, zero_mul, Real.cos_zero,
        ← Complex.ofReal_mul, ← Complex.ofReal_add]
      congr 1
      field_simp [hsqrt2]
    · have hite : (if d = 0 then (1 : ℝ) else 1 / Real.sqrt 2) = 1 / Real.sqrt 2 := by simp [hd]
      rw [hite, hfne hd x, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      congr 1
      change Real.cos (↑(m + n) * θ x) + Real.cos (↑d * θ x) =
        1 / Real.sqrt 2 * (Real.sqrt 2 * Real.cos (↑(m + n) * θ x)) +
          1 / Real.sqrt 2 * (Real.sqrt 2 * Real.cos (↑d * θ x))
      field_simp [hsqrt2]
  have heq : f m * f n =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • f (m + n) +
        ((if d = 0 then (1 : ℝ) else 1 / Real.sqrt 2 : ℝ) : ℂ) • f d := by
    ext x; exact hmul x
  rw [heq]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨m + n, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, rfl⟩))

private def realSpanStarSubalgebra (f : ℕ → C(unitInterval, ℂ)) (hf0 : f 0 = 1)
    (hfstar : ∀ k x, star (f k x) = f k x)
    (hfmul : ∀ m n, f m * f n ∈ Submodule.span ℂ (Set.range f)) :
    StarSubalgebra ℂ C(unitInterval, ℂ) where
  carrier := Submodule.span ℂ (Set.range f)
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  one_mem' := Submodule.subset_span ⟨0, hf0⟩
  mul_mem' {a b} ha hb := by
    induction ha using Submodule.span_induction with
    | mem _ hax =>
      obtain ⟨m, rfl⟩ := hax
      induction hb using Submodule.span_induction with
      | mem _ hby =>
        obtain ⟨n, rfl⟩ := hby
        exact hfmul m n
      | zero => simp
      | add _ _ _ _ h1 h2 =>
        simpa [mul_add] using (Submodule.span ℂ (Set.range f)).add_mem h1 h2
      | smul c _ _ h1 =>
        simpa [mul_smul_comm] using (Submodule.span ℂ (Set.range f)).smul_mem c h1
    | zero => simp
    | add _ _ _ _ h1 h2 =>
      simpa [add_mul] using (Submodule.span ℂ (Set.range f)).add_mem h1 h2
    | smul c _ _ h1 =>
      simpa [smul_mul_assoc] using (Submodule.span ℂ (Set.range f)).smul_mem c h1
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, hf0⟩)
  star_mem' {a} ha := by
    induction ha using Submodule.span_induction with
    | mem _ hax =>
      obtain ⟨k, rfl⟩ := hax
      rw [show star (f k) = f k by ext x; exact hfstar k x]
      exact Submodule.subset_span ⟨k, rfl⟩
    | zero => simp
    | add _ _ _ _ h1 h2 =>
      simpa [star_add] using (Submodule.span ℂ (Set.range f)).add_mem h1 h2
    | smul c _ _ h1 =>
      simpa [star_smul] using (Submodule.span ℂ (Set.range f)).smul_mem (star c) h1

private lemma dense_span_of_cos_modes (f : ℕ → C(unitInterval, ℂ)) (θ : unitInterval → ℝ)
    (hf0 : f 0 = 1)
    (hfne : ∀ {k : ℕ}, k ≠ 0 → ∀ x, f k x = ((Real.sqrt 2 * Real.cos (k * θ x) : ℝ) : ℂ))
    (hfstar : ∀ k x, star (f k x) = f k x)
    (hinj : Function.Injective (fun x ↦ f 1 x)) :
    Dense (Submodule.span ℂ (Set.range f) : Set C(unitInterval, ℂ)) := by
  let A := realSpanStarSubalgebra f hf0 hfstar (cos_mode_mul_mem_span f θ hf0 hfne)
  have hsep : A.SeparatesPoints := fun x y hxy ↦
    ⟨⇑(f 1), ⟨f 1, Submodule.subset_span ⟨1, rfl⟩, rfl⟩, fun heq ↦ hxy (hinj heq)⟩
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (congrArg (Subalgebra.toSubmodule ∘ StarSubalgebra.toSubalgebra) htop)

private def piRescaledL2Equiv {μUnit : Measure unitInterval} {μRef : Measure ℝ}
    {toRef : unitInterval → ℝ} {fromRef : ℝ → unitInterval}
    (hTo : MeasurePreserving toRef (μUnit.withDensity fun _ ↦ ENNReal.ofReal Real.pi) μRef)
    (hFrom : MeasurePreserving fromRef μRef (μUnit.withDensity fun _ ↦ ENNReal.ofReal Real.pi))
    (hId : toRef ∘ fromRef =ᵐ[μRef] id) :
    Lp ℂ 2 μRef ≃ₗᵢ[ℂ] Lp ℂ 2 μUnit :=
  (Lp.compMeasurePreservingₗᵢEquiv ℂ hTo hFrom hId).trans
    (TauCeti.weightL2Isometry ℂ μUnit (fun _ ↦ Real.pi)
      (Filter.Eventually.of_forall fun _ ↦ Real.pi_pos) aemeasurable_const)

private lemma coeFn_piRescaledL2Equiv {μUnit : Measure unitInterval} {μRef : Measure ℝ}
    {toRef : unitInterval → ℝ} {fromRef : ℝ → unitInterval}
    (hTo : MeasurePreserving toRef (μUnit.withDensity fun _ ↦ ENNReal.ofReal Real.pi) μRef)
    (hFrom : MeasurePreserving fromRef μRef (μUnit.withDensity fun _ ↦ ENNReal.ofReal Real.pi))
    (hId : toRef ∘ fromRef =ᵐ[μRef] id) (f : Lp ℂ 2 μRef) :
    ⇑(piRescaledL2Equiv hTo hFrom hId f) =ᵐ[μUnit]
      fun x : unitInterval ↦ (Real.sqrt Real.pi : ℂ) * f (toRef x) := by
  have hac : μUnit ≪ μUnit.withDensity fun _ ↦ ENNReal.ofReal Real.pi :=
    absolutelyContinuous_withDensity_ofReal aemeasurable_const
      (Filter.Eventually.of_forall fun _ ↦ Real.pi_pos)
  have h1 := TauCeti.coeFn_weightL2Isometry (𝕜 := ℂ) (E := ℂ) μUnit (fun _ ↦ Real.pi)
    (Filter.Eventually.of_forall fun _ ↦ Real.pi_pos) aemeasurable_const
    (Lp.compMeasurePreservingₗᵢEquiv ℂ hTo hFrom hId f)
  have h2 := (Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ hTo hFrom hId f).filter_mono hac.ae_le
  filter_upwards [h1, h2] with x hx1 hx2
  rw [piRescaledL2Equiv, LinearIsometryEquiv.trans_apply, hx1, hx2, Function.comp_apply,
    Complex.real_smul]

private lemma coeFn_piRescaledL2Equiv_symm {μUnit : Measure unitInterval} {μRef : Measure ℝ}
    {toRef : unitInterval → ℝ} {fromRef : ℝ → unitInterval}
    (hTo : MeasurePreserving toRef (μUnit.withDensity fun _ ↦ ENNReal.ofReal Real.pi) μRef)
    (hFrom : MeasurePreserving fromRef μRef (μUnit.withDensity fun _ ↦ ENNReal.ofReal Real.pi))
    (hId : toRef ∘ fromRef =ᵐ[μRef] id) (f : Lp ℂ 2 μUnit) :
    ⇑((piRescaledL2Equiv hTo hFrom hId).symm f) =ᵐ[μRef]
      fun θ : ℝ ↦ (Real.sqrt Real.pi : ℂ)⁻¹ * f (fromRef θ) := by
  let wIso := TauCeti.weightL2Isometry (E := ℂ) ℂ μUnit (fun _ ↦ Real.pi)
    (Filter.Eventually.of_forall fun _ ↦ Real.pi_pos) aemeasurable_const
  have h1 :
      ⇑(wIso.symm f) =ᵐ[μUnit.withDensity fun _ ↦ ENNReal.ofReal Real.pi]
        fun x : unitInterval ↦ (Real.sqrt Real.pi : ℂ)⁻¹ * f x := by
    filter_upwards [(TauCeti.coeFn_weightL2Isometry_symm (𝕜 := ℂ) (E := ℂ) μUnit
        (fun _ ↦ Real.pi) (Filter.Eventually.of_forall fun _ ↦ Real.pi_pos)
        aemeasurable_const f).filter_mono
          (withDensity_absolutelyContinuous μUnit _).ae_le] with x hx
    rw [hx, Complex.real_smul, Complex.ofReal_inv]
  have h2 := Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℂ hTo hFrom hId (wIso.symm f)
  have h3 := hFrom.quasiMeasurePreserving.ae_eq_comp h1
  filter_upwards [h2, h3] with θ hθ2 hθ3
  change ⇑((Lp.compMeasurePreservingₗᵢEquiv ℂ hTo hFrom hId).symm (wIso.symm f)) θ = _
  exact hθ2.trans hθ3

private lemma map_piRescaledL2Equiv_basis_eq_toLp
    {μUnit : Measure unitInterval} [IsFiniteMeasure μUnit] {μRef : Measure ℝ}
    {toRef : unitInterval → ℝ} {fromRef : ℝ → unitInterval}
    (hTo : MeasurePreserving toRef (μUnit.withDensity fun _ ↦ ENNReal.ofReal Real.pi) μRef)
    (hFrom : MeasurePreserving fromRef μRef (μUnit.withDensity fun _ ↦ ENNReal.ofReal Real.pi))
    (hId : toRef ∘ fromRef =ᵐ[μRef] id)
    (b : HilbertBasis ℕ ℂ (Lp ℂ 2 μRef)) (g : ℕ → ℝ → ℝ) (φ : ℕ → C(unitInterval, ℂ))
    (hb : ∀ k, ⇑(b k) =ᵐ[μRef] fun θ ↦ (algebraMap ℝ ℂ) (g k θ))
    (hφ : ∀ k x, φ k x = ((Real.sqrt Real.pi * g k (toRef x) : ℝ) : ℂ)) (k : ℕ) :
    b.mapₗᵢ (piRescaledL2Equiv hTo hFrom hId) k = ContinuousMap.toLp 2 μUnit ℂ (φ k) := by
  apply Lp.ext
  have hac : μUnit ≪ μUnit.withDensity fun _ ↦ ENNReal.ofReal Real.pi :=
    absolutelyContinuous_withDensity_ofReal aemeasurable_const
      (Filter.Eventually.of_forall fun _ ↦ Real.pi_pos)
  have hbasis : ⇑(b.mapₗᵢ (piRescaledL2Equiv hTo hFrom hId) k) =ᵐ[μUnit]
      fun x : unitInterval ↦ (Real.sqrt Real.pi : ℂ) * (b k) (toRef x) := by
    rw [HilbertBasis.mapₗᵢ_apply]
    exact coeFn_piRescaledL2Equiv hTo hFrom hId (b k)
  have hcomp : (fun x : unitInterval ↦ (b k) (toRef x)) =ᵐ[μUnit]
      fun x : unitInterval ↦ ((g k (toRef x) : ℝ) : ℂ) := by
    filter_upwards [(hTo.quasiMeasurePreserving.ae_eq_comp (hb k)).filter_mono hac.ae_le] with x hx
    exact hx.trans (congrFun RCLike.algebraMap_eq_ofReal _)
  filter_upwards [hbasis, hcomp, ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) μUnit (φ k)] with
    x h1 h2 h3
  rw [h1, h2, h3, hφ k x, Complex.ofReal_mul]

namespace unitInterval

/-! ### 1. Uniform Probability Measure on `unitInterval` -/

/-- The canonical uniform probability measure on `unitInterval`, defined as the subtype pullback
of Lebesgue measure along `(↑) : unitInterval → ℝ`. -/
def unitUniformMeasure : Measure unitInterval := Measure.comap Subtype.val volume

/-- Definitional unfolding of `unitInterval.unitUniformMeasure`. -/
theorem unitUniformMeasure_def : unitUniformMeasure = Measure.comap Subtype.val volume := by
  unfold unitUniformMeasure; rfl

/-- `unitInterval.unitUniformMeasure` agrees with the canonical `volume` measure on
`unitInterval`. -/
theorem unitUniformMeasure_eq_volume : unitUniformMeasure = volume := by
  unfold unitUniformMeasure; rfl

/-- `unitInterval.unitUniformMeasure` is a probability measure. -/
instance isProbabilityMeasure_unitUniformMeasure : IsProbabilityMeasure unitUniformMeasure := by
  rw [unitUniformMeasure_eq_volume]; infer_instance

/-- `unitInterval.unitUniformMeasure` assigns positive measure to every nonempty open subset of
`unitInterval`. -/
instance isOpenPosMeasure_unitUniformMeasure : Measure.IsOpenPosMeasure unitUniformMeasure :=
  ⟨fun U hU hne ↦ by
    rw [unitUniformMeasure_eq_volume, unitInterval.volume_apply]
    rcases isOpen_induced_iff.mp hU with ⟨V, hV, rfl⟩
    obtain ⟨x, hx⟩ := hne
    have hx_cl : (x : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]; exact x.property
    obtain ⟨y, hyV, hyI⟩ := mem_closure_iff.mp hx_cl V hV hx
    have hpos : 0 < volume (V ∩ Set.Ioo (0 : ℝ) 1) :=
      (hV.inter isOpen_Ioo).measure_pos volume ⟨y, hyV, hyI⟩
    have hsub :
        V ∩ Set.Ioo (0 : ℝ) 1 ⊆ ((↑) : unitInterval → ℝ) '' (((↑) : unitInterval → ℝ) ⁻¹' V) := by
      rintro z ⟨hzV, hz0, hz1⟩
      exact ⟨⟨z, hz0.le, hz1.le⟩, hzV, rfl⟩
    exact (hpos.trans_le (measure_mono hsub)).ne'⟩

/-- Pushing `unitInterval.unitUniformMeasure` forward to `ℝ` yields Lebesgue measure restricted to
`[0, 1]`. -/
theorem map_val_unitUniformMeasure_eq_restrict_Icc :
    Measure.map Subtype.val unitUniformMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rw [unitUniformMeasure_eq_volume]; exact measurePreserving_subtypeVal.map_eq

/-- Pushing `unitInterval.unitUniformMeasure` forward to `ℝ` yields Lebesgue measure restricted to
`(0, 1]`. -/
theorem map_val_unitUniformMeasure_eq_restrict_Ioc :
    Measure.map Subtype.val unitUniformMeasure = volume.restrict (Set.Ioc (0 : ℝ) 1) := by
  rw [map_val_unitUniformMeasure_eq_restrict_Icc, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]

/-- Pushing `unitInterval.unitUniformMeasure` forward to `ℝ` yields
`TauCeti.Probability.uniformMeasure 0 1`. -/
theorem map_val_unitUniformMeasure_eq_uniformMeasure :
    Measure.map Subtype.val unitUniformMeasure = TauCeti.Probability.uniformMeasure 0 1 := by
  rw [map_val_unitUniformMeasure_eq_restrict_Ioc, TauCeti.Probability.uniformMeasure_eq_smul,
    sub_zero, ENNReal.ofReal_one, inv_one, one_smul]

/-- Bochner integration against `unitInterval.unitUniformMeasure` is interval integration over
`[0, 1]`. -/
theorem integral_unitUniformMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : unitInterval → E) :
    ∫ x : unitInterval, f x ∂unitUniformMeasure =
      ∫ t in (0 : ℝ)..1, f (Set.projIcc 0 1 zero_le_one t) := by
  have hfun : f = fun x : unitInterval ↦ f (Set.projIcc 0 1 zero_le_one (x : ℝ)) := by
    ext x; rw [Set.projIcc_val]
  rw [unitUniformMeasure_eq_volume]
  conv_lhs => rw [hfun]
  exact (TauCeti.intervalIntegral_eq_integral_unitInterval
    (fun t ↦ f (Set.projIcc 0 1 zero_le_one t))).symm

/-- Integrating a real-line function `g : ℝ → E` over `unitInterval` with respect to
`unitInterval.unitUniformMeasure` equals its interval integral over `[0, 1]`. -/
theorem integral_coe_unitUniformMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    ∫ x : unitInterval, g x ∂unitUniformMeasure = ∫ t in (0 : ℝ)..1, g t := by
  rw [unitUniformMeasure_eq_volume]
  exact (TauCeti.intervalIntegral_eq_integral_unitInterval g).symm

/-- Every continuous function on `unitInterval` belongs to `Lp` with respect to
`unitInterval.unitUniformMeasure`. -/
theorem memLp_continuous_unitUniformMeasure {E : Type*} [NormedAddCommGroup E]
    (p : ℝ≥0∞) (f : C(unitInterval, E)) : MemLp f p unitUniformMeasure :=
  memLp_continuous_of_isFiniteMeasure unitUniformMeasure p f

/-! ### 2. Fourier Basis on `AddCircle (1 : ℝ)` and Transfer from `unitInterval` -/

/-- The `k`-th complex exponential Fourier mode `x ↦ exp (2π i k x)` on `unitInterval`. -/
def unitFourierFun (k : ℤ) : C(unitInterval, ℂ) where
  toFun x := Complex.exp (2 * Real.pi * Complex.I * k * x)
  continuous_toFun := by fun_prop

/-- Definitional unfolding of `unitInterval.unitFourierFun`. -/
theorem unitFourierFun_def (k : ℤ) :
    ⇑(unitFourierFun k) = fun x : unitInterval ↦ Complex.exp (2 * Real.pi * Complex.I * k * x) := by
  unfold unitFourierFun; rfl

/-- Pointwise evaluation of `unitInterval.unitFourierFun`. -/
@[simp, grind =]
theorem unitFourierFun_apply (k : ℤ) (x : unitInterval) :
    unitFourierFun k x = Complex.exp (2 * Real.pi * Complex.I * k * x) := by
  unfold unitFourierFun; rfl

/-- The zeroth Fourier mode on `unitInterval` is the constant function `1`. -/
@[simp]
theorem unitFourierFun_zero : unitFourierFun 0 = 1 := by ext x; simp

/-- Pulling `_root_.fourier k` back along the quotient projection `unitInterval → AddCircle 1`
yields `unitInterval.unitFourierFun k`. -/
theorem unitFourierFun_eq_fourier (k : ℤ) (x : unitInterval) :
    unitFourierFun k x = AddCircle.fourier (T := (1 : ℝ)) k ((x : ℝ) : AddCircle (1 : ℝ)) := by
  rw [unitFourierFun_apply, AddCircle.fourier_coe_apply, Complex.ofReal_one, div_one]

/-- Every Fourier mode on `unitInterval` has pointwise norm `1`. -/
theorem norm_unitFourierFun_apply (k : ℤ) (x : unitInterval) : ‖unitFourierFun k x‖ = 1 := by
  rw [unitFourierFun_apply, show (2 : ℂ) * Real.pi * Complex.I * k * x =
    ((2 * Real.pi * (k : ℝ) * (x : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Every Fourier mode on `unitInterval` has uniform norm at most `1`. -/
theorem norm_unitFourierFun_le (k : ℤ) : ‖unitFourierFun k‖ ≤ 1 :=
  (ContinuousMap.norm_le _ zero_le_one).2 fun x ↦ (norm_unitFourierFun_apply k x).le

/-- The quotient projection `x ↦ (x : AddCircle (1 : ℝ))` is measure-preserving from
`(unitInterval, unitUniformMeasure)` to `(AddCircle 1, AddCircle.haarAddCircle)`. -/
theorem measurePreserving_coe_unitUniformMeasure :
    MeasurePreserving (fun x : unitInterval ↦ ((x : ℝ) : AddCircle (1 : ℝ)))
      unitUniformMeasure (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) := by
  have hm : Measurable (fun x : unitInterval ↦ ((x : ℝ) : AddCircle (1 : ℝ))) :=
    AddCircle.measurable_mk'.comp measurable_subtypeVal
  refine ⟨hm, ?_⟩
  have hcomp : (fun x : unitInterval ↦ ((x : ℝ) : AddCircle (1 : ℝ))) =
      ((↑) : ℝ → AddCircle (1 : ℝ)) ∘ Subtype.val := rfl
  rw [hcomp, ← Measure.map_map AddCircle.measurable_mk' measurable_subtypeVal,
    map_val_unitUniformMeasure_eq_restrict_Ioc]
  have hmp := @AddCircle.measurePreserving_mk 1 ⟨zero_lt_one⟩ 0
  rw [zero_add] at hmp
  rw [hmp.map_eq, AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

/-- Integrating a function on `AddCircle (1 : ℝ)` along the projection from `unitInterval`
equals its integral against normalized Haar measure on `AddCircle (1 : ℝ)`. -/
theorem integral_coe_addCircle_unitUniformMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : AddCircle (1 : ℝ) → E) :
    ∫ x : unitInterval, f ((x : ℝ) : AddCircle (1 : ℝ)) ∂unitUniformMeasure =
      ∫ t : AddCircle (1 : ℝ), f t ∂(@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) := by
  rw [integral_coe_unitUniformMeasure (fun t : ℝ ↦ f (t : AddCircle (1 : ℝ)))]
  have hpre := @AddCircle.intervalIntegral_preimage 1 ⟨zero_lt_one⟩ E _ _ 0 f
  rw [zero_add] at hpre
  rw [hpre, @AddCircle.integral_haarAddCircle 1 ⟨zero_lt_one⟩ E _ _ f, inv_one, one_smul]

end unitInterval

namespace AddCircle

/-- On `AddCircle (1 : ℝ)`, integration against normalized Haar measure `AddCircle.haarAddCircle`
equals interval integration over `[0, 1]`. -/
theorem integral_haarAddCircle_one_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : AddCircle (1 : ℝ) → E) :
    ∫ t : AddCircle (1 : ℝ), f t ∂(@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) =
      ∫ x in (0 : ℝ)..1, f (x : AddCircle (1 : ℝ)) := by
  rw [@AddCircle.integral_haarAddCircle 1 ⟨zero_lt_one⟩ E _ _ f, inv_one, one_smul]
  simpa only [zero_add] using (@AddCircle.intervalIntegral_preimage 1 ⟨zero_lt_one⟩ E _ _ 0 f).symm

/-- The linear span of the Fourier modes `_root_.fourier k` is uniformly dense in
`C(AddCircle T, ℂ)`. -/
theorem dense_span_fourier_addCircle (T : ℝ) [Fact (0 < T)] :
    Dense (Submodule.span ℂ (Set.range (@fourier T)) : Set C(AddCircle T, ℂ)) :=
  Submodule.dense_iff_topologicalClosure_eq_top.mpr (@span_fourier_closure_eq_top T _)

/-- The zeroth vector of `_root_.fourierBasis` is almost everywhere equal to `1`. -/
theorem fourierBasis_zero_ae_one (T : ℝ) [Fact (0 < T)] :
    ∀ᵐ t ∂(@AddCircle.haarAddCircle T _), @fourierBasis T _ 0 t = 1 := by
  filter_upwards [@coeFn_fourierLp T _ 2 _ 0] with t ht
  rw [coe_fourierBasis, ht, AddCircle.fourier_zero]

/-- Each vector of `_root_.fourierBasis` is the `L²` class of the continuous mode
`_root_.fourier k`. -/
theorem fourierBasis_eq_toLp (T : ℝ) [Fact (0 < T)] (k : ℤ) :
    @fourierBasis T _ k =
      ContinuousMap.toLp 2 (@AddCircle.haarAddCircle T _) ℂ (fourier k) :=
  congrFun (@coe_fourierBasis T _) k

end AddCircle

namespace unitInterval

/-! ### 3. Half-Period Cosine Basis on `unitInterval` -/

/-- The `k`-th orthonormal half-period cosine mode on `unitInterval`: `1` for `k = 0` and
`x ↦ √2 * cos (π k x)` for `k ≠ 0`. -/
def unitCosineFun (k : ℕ) : C(unitInterval, ℂ) where
  toFun x := if k = 0 then 1 else ((Real.sqrt 2 * Real.cos (Real.pi * k * x) : ℝ) : ℂ)
  continuous_toFun := by
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte]; exact continuous_const
    · simp only [hk, ↓reduceIte]; fun_prop

/-- Definitional unfolding of `unitInterval.unitCosineFun`. -/
theorem unitCosineFun_def (k : ℕ) :
    ⇑(unitCosineFun k) =
      fun x : unitInterval ↦
        if k = 0 then (1 : ℂ) else ((Real.sqrt 2 * Real.cos (Real.pi * k * x) : ℝ) : ℂ) := by
  unfold unitCosineFun; rfl

/-- Pointwise evaluation of `unitInterval.unitCosineFun`. -/
@[simp, grind =]
theorem unitCosineFun_apply (k : ℕ) (x : unitInterval) :
    unitCosineFun k x =
      if k = 0 then 1 else ((Real.sqrt 2 * Real.cos (Real.pi * k * x) : ℝ) : ℂ) := by
  unfold unitCosineFun; rfl

/-- The zeroth half-period cosine mode is the constant function `1`. -/
@[simp]
theorem unitCosineFun_zero : unitCosineFun 0 = 1 := by ext x; simp

/-- Evaluation of `unitInterval.unitCosineFun` at positive index `k ≠ 0`. -/
theorem unitCosineFun_of_ne_zero {k : ℕ} (hk : k ≠ 0) (x : unitInterval) :
    unitCosineFun k x = ((Real.sqrt 2 * Real.cos (Real.pi * k * x) : ℝ) : ℂ) := by simp [hk]

/-- Every half-period cosine mode on `unitInterval` is real-valued, hence self-conjugate. -/
theorem star_unitCosineFun (k : ℕ) (x : unitInterval) :
    star (unitCosineFun k x) = unitCosineFun k x := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [unitCosineFun_of_ne_zero hk, Complex.star_def, Complex.conj_ofReal]

/-- Every half-period cosine mode on `unitInterval` has pointwise norm at most `√2`. -/
theorem unitCosineFun_norm_apply_le (k : ℕ) (x : unitInterval) :
    ‖unitCosineFun k x‖ ≤ Real.sqrt 2 := by
  by_cases hk : k = 0
  · simp only [hk, unitCosineFun_zero, one_apply, norm_one]
    exact Real.one_le_sqrt.mpr (by norm_num)
  · rw [unitCosineFun_of_ne_zero hk, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_cos_le_one _)

/-- Every half-period cosine mode on `unitInterval` has uniform norm at most `√2`. -/
theorem unitCosineFun_norm_le (k : ℕ) : ‖unitCosineFun k‖ ≤ Real.sqrt 2 :=
  (ContinuousMap.norm_le _ (Real.sqrt_nonneg 2)).2 (unitCosineFun_norm_apply_le k)

/-- Relation between `unitInterval.unitCosineFun` and `TauCeti.normalizedChebyshevCosine` under
the angular rescaling `θ = π x`. -/
theorem unitCosineFun_eq_mul_normalizedChebyshevCosine (k : ℕ) (x : unitInterval) :
    unitCosineFun k x =
      ((Real.sqrt Real.pi * TauCeti.normalizedChebyshevCosine k (Real.pi * x) : ℝ) : ℂ) := by
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  by_cases hk : k = 0
  · simp only [hk, unitCosineFun_zero, one_apply,
      TauCeti.normalizedChebyshevCosine_zero]
    rw [mul_one_div_cancel hpi, Complex.ofReal_one]
  · rw [unitCosineFun_of_ne_zero hk, TauCeti.normalizedChebyshevCosine_of_ne_zero hk]
    congr 1
    rw [Real.sqrt_div Real.pi_pos.le 2,
      show Real.pi * (k : ℝ) * (x : ℝ) = (k : ℝ) * (Real.pi * (x : ℝ)) by ring]
    have htwo : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hpi, htwo]

private def toChebAngle : unitInterval → ℝ := fun x ↦ Real.pi * (x : ℝ)

private def fromChebAngle : ℝ → unitInterval := fun θ ↦ Set.projIcc 0 1 zero_le_one (θ / Real.pi)

private lemma measurePreserving_toChebAngle :
    MeasurePreserving toChebAngle (unitUniformMeasure.withDensity fun _ ↦ ENNReal.ofReal Real.pi)
      TauCeti.chebyshevAngleMeasure := by
  have hm : Measurable toChebAngle := by
    change Measurable fun x : unitInterval ↦ Real.pi * (x : ℝ)
    fun_prop
  refine ⟨hm, ?_⟩
  have hcomp : toChebAngle = (fun t : ℝ ↦ Real.pi * t) ∘ Subtype.val := rfl
  have hpre : (fun t : ℝ ↦ Real.pi * t) ⁻¹' Set.Ioc (0 : ℝ) Real.pi = Set.Ioc (0 : ℝ) 1 := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨pos_of_mul_pos_right h1 Real.pi_pos.le, (mul_le_iff_le_one_right Real.pi_pos).mp h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨mul_pos Real.pi_pos h1, mul_le_of_le_one_right Real.pi_pos.le h2⟩
  rw [withDensity_const, Measure.map_smul _ hm.aemeasurable, hcomp,
    ← Measure.map_map (measurable_const_mul Real.pi) measurable_subtypeVal,
    map_val_unitUniformMeasure_eq_restrict_Ioc, ← hpre,
    ← Measure.restrict_map (measurable_const_mul Real.pi) measurableSet_Ioc,
    Real.map_volume_mul_left Real.pi_ne_zero, abs_of_pos (inv_pos.mpr Real.pi_pos),
    Measure.restrict_smul, ← TauCeti.chebyshevAngleMeasure_def, smul_smul,
    ← ENNReal.ofReal_mul Real.pi_pos.le, mul_inv_cancel₀ Real.pi_ne_zero, ENNReal.ofReal_one,
    one_smul]

private lemma toChebAngle_comp_fromChebAngle_ae :
    toChebAngle ∘ fromChebAngle =ᵐ[TauCeti.chebyshevAngleMeasure] id := by
  rw [TauCeti.chebyshevAngleMeasure_def]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  have h01 : θ / Real.pi ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hθ.1.le Real.pi_pos.le, (div_le_one Real.pi_pos).mpr hθ.2⟩
  simp only [Function.comp_apply, toChebAngle, fromChebAngle, id_eq]
  rw [Set.projIcc_of_mem zero_le_one h01]
  exact mul_div_cancel₀ θ Real.pi_ne_zero

private lemma measurePreserving_fromChebAngle :
    MeasurePreserving fromChebAngle TauCeti.chebyshevAngleMeasure
      (unitUniformMeasure.withDensity fun _ ↦ ENNReal.ofReal Real.pi) := by
  have hm : Measurable fromChebAngle := by
    change Measurable fun θ : ℝ ↦ Set.projIcc 0 1 zero_le_one (θ / Real.pi)
    fun_prop
  refine ⟨hm, ?_⟩
  have hinv : fromChebAngle ∘ toChebAngle = id := by
    ext x
    simp only [Function.comp_apply, fromChebAngle, toChebAngle, id_eq,
      mul_div_cancel_left₀ _ Real.pi_ne_zero, Set.projIcc_val]
  rw [← measurePreserving_toChebAngle.map_eq,
    Measure.map_map hm measurePreserving_toChebAngle.measurable, hinv, Measure.map_id]

/-- The linear isometric equivalence
`L²(TauCeti.chebyshevAngleMeasure) ≃ₗᵢ[ℂ] L²(unitInterval, unitUniformMeasure)`
induced by `θ = π x` with rescaling factor `√π`. -/
def chebyshevAngleToUnitUniformL2Equiv :
    Lp ℂ 2 TauCeti.chebyshevAngleMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 unitUniformMeasure :=
  piRescaledL2Equiv measurePreserving_toChebAngle measurePreserving_fromChebAngle
    toChebAngle_comp_fromChebAngle_ae

/-- Definitional factorization of `unitInterval.chebyshevAngleToUnitUniformL2Equiv`. -/
theorem chebyshevAngleToUnitUniformL2Equiv_def
    (hTo : MeasurePreserving (fun x : unitInterval ↦ Real.pi * (x : ℝ))
      (unitUniformMeasure.withDensity fun _ ↦ ENNReal.ofReal Real.pi)
      TauCeti.chebyshevAngleMeasure)
    (hFrom : MeasurePreserving (fun θ : ℝ ↦ Set.projIcc 0 1 zero_le_one (θ / Real.pi))
      TauCeti.chebyshevAngleMeasure
      (unitUniformMeasure.withDensity fun _ ↦ ENNReal.ofReal Real.pi))
    (hId : ((fun x : unitInterval ↦ Real.pi * (x : ℝ)) ∘
        fun θ : ℝ ↦ Set.projIcc 0 1 zero_le_one (θ / Real.pi)) =ᵐ[TauCeti.chebyshevAngleMeasure]
      id) :
    chebyshevAngleToUnitUniformL2Equiv =
      (Lp.compMeasurePreservingₗᵢEquiv ℂ hTo hFrom hId).trans
        (TauCeti.weightL2Isometry (E := ℂ) ℂ unitUniformMeasure (fun _ ↦ Real.pi)
          (Filter.Eventually.of_forall fun _ ↦ Real.pi_pos) aemeasurable_const) := by
  unfold chebyshevAngleToUnitUniformL2Equiv piRescaledL2Equiv
  rfl

/-- Almost-everywhere action of `unitInterval.chebyshevAngleToUnitUniformL2Equiv`. -/
theorem coeFn_chebyshevAngleToUnitUniformL2Equiv
    (f : Lp ℂ 2 TauCeti.chebyshevAngleMeasure) :
    ⇑(chebyshevAngleToUnitUniformL2Equiv f) =ᵐ[unitUniformMeasure]
      fun x : unitInterval ↦ (Real.sqrt Real.pi : ℂ) * f (Real.pi * x) := by
  unfold chebyshevAngleToUnitUniformL2Equiv
  exact coeFn_piRescaledL2Equiv measurePreserving_toChebAngle measurePreserving_fromChebAngle
    toChebAngle_comp_fromChebAngle_ae f

/-- Almost-everywhere inverse action of `unitInterval.chebyshevAngleToUnitUniformL2Equiv`. -/
theorem coeFn_chebyshevAngleToUnitUniformL2Equiv_symm (f : Lp ℂ 2 unitUniformMeasure) :
    ⇑(chebyshevAngleToUnitUniformL2Equiv.symm f) =ᵐ[TauCeti.chebyshevAngleMeasure]
      fun θ : ℝ ↦ (Real.sqrt Real.pi : ℂ)⁻¹ * f (Set.projIcc 0 1 zero_le_one (θ / Real.pi)) := by
  unfold chebyshevAngleToUnitUniformL2Equiv
  exact coeFn_piRescaledL2Equiv_symm measurePreserving_toChebAngle measurePreserving_fromChebAngle
    toChebAngle_comp_fromChebAngle_ae f

/-- The orthonormal half-period cosine Hilbert basis of `Lp ℂ 2 unitUniformMeasure`, transported
from `TauCeti.chebyshevCosineHilbertBasis ℂ` across `chebyshevAngleToUnitUniformL2Equiv`. -/
def unitCosineBasis : HilbertBasis ℕ ℂ (Lp ℂ 2 unitUniformMeasure) :=
  (TauCeti.chebyshevCosineHilbertBasis ℂ).mapₗᵢ chebyshevAngleToUnitUniformL2Equiv

/-- Definitional unfolding of `unitInterval.unitCosineBasis`. -/
theorem unitCosineBasis_def :
    unitCosineBasis =
      (TauCeti.chebyshevCosineHilbertBasis ℂ).mapₗᵢ chebyshevAngleToUnitUniformL2Equiv := by
  unfold unitCosineBasis
  rfl

/-- Each vector of `unitInterval.unitCosineBasis` equals the `L²` class of
`unitInterval.unitCosineFun k`. -/
theorem unitCosineBasis_eq_toLp (k : ℕ) :
    unitCosineBasis k = ContinuousMap.toLp 2 unitUniformMeasure ℂ (unitCosineFun k) := by
  rw [unitCosineBasis_def]
  unfold chebyshevAngleToUnitUniformL2Equiv
  exact map_piRescaledL2Equiv_basis_eq_toLp measurePreserving_toChebAngle
    measurePreserving_fromChebAngle toChebAngle_comp_fromChebAngle_ae
    (TauCeti.chebyshevCosineHilbertBasis ℂ) TauCeti.normalizedChebyshevCosine unitCosineFun
    (TauCeti.coeFn_chebyshevCosineHilbertBasis ℂ) unitCosineFun_eq_mul_normalizedChebyshevCosine k

/-- Almost-everywhere representative of `unitInterval.unitCosineBasis k`. -/
theorem coeFn_unitCosineBasis (k : ℕ) :
    ⇑(unitCosineBasis k) =ᵐ[unitUniformMeasure] fun x ↦ unitCosineFun k x := by
  rw [unitCosineBasis_eq_toLp]; exact ContinuousMap.coeFn_toLp unitUniformMeasure (unitCosineFun k)

/-- The zeroth vector of `unitInterval.unitCosineBasis` is almost everywhere equal to `1`. -/
theorem unitCosineBasis_zero_ae_one : ∀ᵐ x ∂unitUniformMeasure, unitCosineBasis 0 x = 1 := by
  filter_upwards [coeFn_unitCosineBasis 0] with x hx
  rw [hx, unitCosineFun_zero, one_apply]

/-- Integral formula for the `k`-th coordinate in `unitInterval.unitCosineBasis`. -/
theorem unitCosineBasis_repr_eq_integral (f : Lp ℂ 2 unitUniformMeasure) (k : ℕ) :
    unitCosineBasis.repr f k = ∫ x : unitInterval, unitCosineFun k x * f x ∂unitUniformMeasure := by
  rw [unitCosineBasis.repr_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_unitCosineBasis k] with x hx
  rw [hx, RCLike.inner_apply, starRingEnd_apply, star_unitCosineFun, mul_comm]

/-- The linear span of the half-period cosine modes `unitInterval.unitCosineFun k` is uniformly
dense in `C(unitInterval, ℂ)`. -/
theorem dense_span_unitCosineFun :
    Dense (Submodule.span ℂ (Set.range unitCosineFun) : Set C(unitInterval, ℂ)) := by
  refine dense_span_of_cos_modes unitCosineFun (fun x ↦ Real.pi * x) unitCosineFun_zero
    (fun {k} hk x ↦ by
      rw [unitCosineFun_of_ne_zero hk,
        show Real.pi * (k : ℝ) * (x : ℝ) = (k : ℝ) * (Real.pi * (x : ℝ)) by ring])
    star_unitCosineFun ?_
  intro x y heq
  dsimp only at heq
  have hcos : Real.cos (Real.pi * (x : ℝ)) = Real.cos (Real.pi * (y : ℝ)) := by
    rw [unitCosineFun_of_ne_zero one_ne_zero, unitCosineFun_of_ne_zero one_ne_zero] at heq
    have hre := congrArg Complex.re heq
    simp only [Nat.cast_one, mul_one, Complex.ofReal_re] at hre
    exact mul_left_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne' hre
  have hxI : Real.pi * (x : ℝ) ∈ Set.Icc 0 Real.pi :=
    ⟨mul_nonneg Real.pi_pos.le x.property.1, mul_le_of_le_one_right Real.pi_pos.le x.property.2⟩
  have hyI : Real.pi * (y : ℝ) ∈ Set.Icc 0 Real.pi :=
    ⟨mul_nonneg Real.pi_pos.le y.property.1, mul_le_of_le_one_right Real.pi_pos.le y.property.2⟩
  exact Subtype.ext (mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos hxI hyI hcos))

/-! ### 4. Chebyshev Basis on `unitInterval` -/

/-- The Chebyshev probability density on `unitInterval`:
`x ↦ 1 / (π √(x - x²))`. -/
def unitChebyshevWeightReal (x : unitInterval) : ℝ :=
  1 / (Real.pi * Real.sqrt ((x : ℝ) - (x : ℝ) ^ 2))

/-- Definitional unfolding of `unitInterval.unitChebyshevWeightReal`. -/
theorem unitChebyshevWeightReal_def :
    unitChebyshevWeightReal =
      fun x : unitInterval ↦ 1 / (Real.pi * Real.sqrt ((x : ℝ) - (x : ℝ) ^ 2)) := by
  unfold unitChebyshevWeightReal; rfl

/-- Pointwise evaluation of `unitInterval.unitChebyshevWeightReal`. -/
@[simp, grind =]
theorem unitChebyshevWeightReal_apply (x : unitInterval) :
    unitChebyshevWeightReal x = 1 / (Real.pi * Real.sqrt ((x : ℝ) - (x : ℝ) ^ 2)) := by
  unfold unitChebyshevWeightReal; rfl

/-- `unitInterval.unitChebyshevWeightReal` is everywhere nonnegative. -/
theorem unitChebyshevWeightReal_nonneg (x : unitInterval) : 0 ≤ unitChebyshevWeightReal x := by
  rw [unitChebyshevWeightReal_apply]; positivity

/-- `unitInterval.unitChebyshevWeightReal` is measurable. -/
@[fun_prop]
theorem measurable_unitChebyshevWeightReal : Measurable unitChebyshevWeightReal := by
  rw [unitChebyshevWeightReal_def]; fun_prop

/-- `unitInterval.unitChebyshevWeightReal` is strictly positive almost everywhere under
`unitInterval.unitUniformMeasure`. -/
theorem ae_pos_unitChebyshevWeightReal :
    ∀ᵐ x ∂unitUniformMeasure, 0 < unitChebyshevWeightReal x := by
  rw [unitUniformMeasure_eq_volume]
  have h01 : ∀ᵐ x : unitInterval ∂volume, x ≠ 0 ∧ x ≠ 1 := by
    rw [ae_iff]
    refine measure_mono_null (t := ({0, 1} : Set unitInterval)) ?_ ?_
    · rintro x hx
      simp only [Set.mem_ofPred_eq, not_and_or, ne_eq, not_not] at hx
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hx
    · exact (Set.toFinite ({0, 1} : Set unitInterval)).measure_zero volume
  filter_upwards [h01] with x ⟨hx0, hx1⟩
  have hx_pos : (0 : ℝ) < (x : ℝ) :=
    lt_of_le_of_ne x.property.1 (fun h ↦ hx0 (Subtype.ext h.symm))
  have hx_lt : (x : ℝ) < 1 :=
    lt_of_le_of_ne x.property.2 (fun h ↦ hx1 (Subtype.ext h))
  have hsub : 0 < (x : ℝ) - (x : ℝ) ^ 2 := by nlinarith
  rw [unitChebyshevWeightReal_apply]
  exact div_pos one_pos (mul_pos Real.pi_pos (Real.sqrt_pos.mpr hsub))

/-- The Chebyshev arcsine probability measure on `unitInterval`, given by weighting
`unitInterval.unitUniformMeasure` with `unitInterval.unitChebyshevWeightReal`. -/
def unitChebyshevMeasure : Measure unitInterval :=
  unitUniformMeasure.withDensity fun x ↦ ENNReal.ofReal (unitChebyshevWeightReal x)

/-- Definitional unfolding of `unitInterval.unitChebyshevMeasure`. -/
theorem unitChebyshevMeasure_def :
    unitChebyshevMeasure =
      unitUniformMeasure.withDensity fun x ↦ ENNReal.ofReal (unitChebyshevWeightReal x) := by
  unfold unitChebyshevMeasure; rfl

/-- Pushing `unitInterval.unitChebyshevMeasure` forward along `x ↦ 2x - 1` yields the
probability-normalized Chebyshev `T` measure
`(ENNReal.ofReal π)⁻¹ • Polynomial.Chebyshev.measureT`. -/
theorem map_toCheb_unitChebyshevMeasure :
    Measure.map (fun x : unitInterval ↦ 2 * (x : ℝ) - 1) unitChebyshevMeasure =
      (ENNReal.ofReal Real.pi)⁻¹ • Polynomial.Chebyshev.measureT := by
  let wReal : ℝ → ℝ := fun t ↦ 1 / (Real.pi * Real.sqrt (t - t ^ 2))
  have hval : unitChebyshevMeasure.map Subtype.val =
      (volume.restrict (Set.Ioc (0 : ℝ) 1)).withDensity (fun t ↦ ENNReal.ofReal (wReal t)) := by
    have hcomp : (fun x : unitInterval ↦ ENNReal.ofReal (unitChebyshevWeightReal x)) =
        (fun t : ℝ ↦ ENNReal.ofReal (wReal t)) ∘ Subtype.val := by
      ext x; simp [wReal]
    rw [unitChebyshevMeasure_def, hcomp,
      measurableEmbedding_subtypeVal.map_withDensity_comp _,
      map_val_unitUniformMeasure_eq_restrict_Ioc]
  have hcomp2 : (fun x : unitInterval ↦ 2 * (x : ℝ) - 1) = (fun t : ℝ ↦ 2 * t - 1) ∘ Subtype.val :=
    rfl
  rw [hcomp2, ← Measure.map_map (by fun_prop) measurable_subtypeVal, hval]
  have hpre : (fun t : ℝ ↦ 2 * t - 1) ⁻¹' Set.Ioc (-1 : ℝ) 1 = Set.Ioc (0 : ℝ) 1 := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Ioc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hjac : (((volume.restrict (Set.Ioc (0 : ℝ) 1)).withDensity (fun _ ↦ ENNReal.ofReal 2)).map
      (fun t : ℝ ↦ 2 * t - 1)) = volume.restrict (Set.Ioc (-1 : ℝ) 1) := by
    rw [withDensity_const, Measure.map_smul _ (by fun_prop), ← hpre,
      ← Measure.restrict_map (by fun_prop) measurableSet_Ioc,
      show (fun t : ℝ ↦ 2 * t - 1) = (fun t : ℝ ↦ 2 * t + (-1)) by ext t; ring,
      TauCeti.map_volume_mul_add two_ne_zero (-1), Measure.restrict_smul, smul_smul,
      abs_of_pos (inv_pos.mpr zero_lt_two), ← ENNReal.ofReal_mul zero_le_two,
      mul_inv_cancel₀ two_ne_zero, ENNReal.ofReal_one, one_smul]
  let g : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (Real.pi⁻¹ * Real.sqrt (1 - u ^ 2)⁻¹)
  have hh : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
      ENNReal.ofReal 2 * g (2 * t - 1) = ENNReal.ofReal (wReal t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
    rw [← ENNReal.ofReal_mul zero_le_two]
    congr 1
    have h4 : 1 - (2 * t - 1) ^ 2 = 4 * (t - t ^ 2) := by ring
    have hsq4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4, Real.sqrt_inv, Real.sqrt_mul (by norm_num), hsq4, mul_inv]
    simp only [wReal]
    ring
  rw [Measure.map_withDensity_eq_withDensity
    (by fun_prop) aemeasurable_const (by fun_prop) hjac hh]
  rw [TauCeti.chebyshevMeasureT_eq_withDensity,
    ← withDensity_smul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.mpr Real.pi_pos).ne')]
  congr 1
  ext u
  simp only [g, Pi.smul_apply, smul_eq_mul]
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le), ENNReal.ofReal_inv_of_pos Real.pi_pos]

/-- `unitInterval.unitChebyshevMeasure` is a probability measure. -/
instance isProbabilityMeasure_unitChebyshevMeasure : IsProbabilityMeasure unitChebyshevMeasure := by
  refine ⟨?_⟩
  have h1 := congrArg (fun m : Measure ℝ ↦ m Set.univ) map_toCheb_unitChebyshevMeasure
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ] at h1
  rw [h1, smul_apply, smul_eq_mul, TauCeti.chebyshevMeasureT_univ,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.pi_pos).ne' ENNReal.ofReal_ne_top]

/-- `unitInterval.unitChebyshevMeasure` assigns positive measure to every nonempty open subset of
`unitInterval`. -/
instance isOpenPosMeasure_unitChebyshevMeasure : Measure.IsOpenPosMeasure unitChebyshevMeasure := by
  have hac : unitUniformMeasure ≪ unitChebyshevMeasure := by
    rw [unitChebyshevMeasure_def]
    exact absolutelyContinuous_withDensity_ofReal measurable_unitChebyshevWeightReal.aemeasurable
      ae_pos_unitChebyshevWeightReal
  exact hac.isOpenPosMeasure

/-- Integration against `unitInterval.unitChebyshevMeasure` is weighted integration against
`unitInterval.unitUniformMeasure`. -/
theorem integral_unitChebyshevMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : unitInterval → E) :
    ∫ x : unitInterval, f x ∂unitChebyshevMeasure =
      ∫ x : unitInterval, unitChebyshevWeightReal x • f x ∂unitUniformMeasure := by
  rw [unitChebyshevMeasure_def,
    integral_withDensity_eq_integral_toReal_smul
      measurable_unitChebyshevWeightReal.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (unitChebyshevWeightReal_nonneg x)]

/-- Every continuous function on `unitInterval` belongs to `Lp` with respect to
`unitInterval.unitChebyshevMeasure`. -/
theorem memLp_continuous_unitChebyshevMeasure {E : Type*} [NormedAddCommGroup E]
    (p : ℝ≥0∞) (f : C(unitInterval, E)) : MemLp f p unitChebyshevMeasure :=
  memLp_continuous_of_isFiniteMeasure unitChebyshevMeasure p f

/-- The `k`-th orthonormal Chebyshev mode on `unitInterval`: `1` for `k = 0` and
`x ↦ √2 * cos (k * arccos (2x - 1))` for `k ≠ 0`. -/
def unitChebyshevFun (k : ℕ) : C(unitInterval, ℂ) where
  toFun x :=
    if k = 0 then 1 else ((Real.sqrt 2 * Real.cos (k * Real.arccos (2 * (x : ℝ) - 1)) : ℝ) : ℂ)
  continuous_toFun := by
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte]; exact continuous_const
    · simp only [hk, ↓reduceIte]; fun_prop

/-- Definitional unfolding of `unitInterval.unitChebyshevFun`. -/
theorem unitChebyshevFun_def (k : ℕ) :
    ⇑(unitChebyshevFun k) =
      fun x : unitInterval ↦
        if k = 0 then (1 : ℂ)
        else ((Real.sqrt 2 * Real.cos (k * Real.arccos (2 * (x : ℝ) - 1)) : ℝ) : ℂ) := by
  unfold unitChebyshevFun; rfl

/-- Pointwise evaluation of `unitInterval.unitChebyshevFun`. -/
@[simp, grind =]
theorem unitChebyshevFun_apply (k : ℕ) (x : unitInterval) :
    unitChebyshevFun k x =
      if k = 0 then 1
      else ((Real.sqrt 2 * Real.cos (k * Real.arccos (2 * (x : ℝ) - 1)) : ℝ) : ℂ) := by
  unfold unitChebyshevFun; rfl

/-- The zeroth Chebyshev mode on `unitInterval` is the constant function `1`. -/
@[simp]
theorem unitChebyshevFun_zero : unitChebyshevFun 0 = 1 := by ext x; simp

/-- Evaluation of `unitInterval.unitChebyshevFun` at positive index `k ≠ 0`. -/
theorem unitChebyshevFun_of_ne_zero {k : ℕ} (hk : k ≠ 0) (x : unitInterval) :
    unitChebyshevFun k x =
      ((Real.sqrt 2 * Real.cos (k * Real.arccos (2 * (x : ℝ) - 1)) : ℝ) : ℂ) := by simp [hk]

/-- On `unitInterval`, `unitInterval.unitChebyshevFun` coincides with the shifted Chebyshev
polynomial `(Polynomial.Chebyshev.T ℝ k).eval (2x - 1)` (scaled by `√2` for `k ≠ 0`). -/
theorem unitChebyshevFun_eq_eval_T (k : ℕ) (x : unitInterval) :
    unitChebyshevFun k x =
      if k = 0 then 1
      else ((Real.sqrt 2 * (Polynomial.Chebyshev.T ℝ k).eval (2 * (x : ℝ) - 1) : ℝ) : ℂ) := by
  by_cases hk : k = 0
  · simp [hk]
  · have hx1 : (-1 : ℝ) ≤ 2 * (x : ℝ) - 1 := by linarith [x.property.1]
    have hx2 : 2 * (x : ℝ) - 1 ≤ 1 := by linarith [x.property.2]
    rw [unitChebyshevFun_of_ne_zero hk, ite_eq_right hk]
    congr 2
    rw [← Int.cast_natCast k, ← Polynomial.Chebyshev.T_real_cos, Real.cos_arccos hx1 hx2]

/-- Relation between `unitInterval.unitChebyshevFun` and `TauCeti.normalizedChebyshevT` under
the affine change of variables `u = 2x - 1`. -/
theorem unitChebyshevFun_eq_mul_normalizedChebyshevT (k : ℕ) (x : unitInterval) :
    unitChebyshevFun k x =
      ((Real.sqrt Real.pi * TauCeti.normalizedChebyshevT k (2 * (x : ℝ) - 1) : ℝ) : ℂ) := by
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [unitChebyshevFun_eq_eval_T, TauCeti.normalizedChebyshevT_def]
  by_cases hk : k = 0
  · simp only [hk, ↓reduceIte, Nat.cast_zero, Polynomial.Chebyshev.T_zero, Polynomial.eval_one,
      TauCeti.chebyshevTNormSq_zero]
    rw [mul_one_div_cancel hpi, Complex.ofReal_one]
  · simp only [hk, ↓reduceIte, TauCeti.chebyshevTNormSq_of_ne_zero hk]
    congr 1
    rw [Real.sqrt_div Real.pi_pos.le 2]
    have htwo : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hpi, htwo]

/-- Every Chebyshev mode on `unitInterval` is real-valued, hence self-conjugate. -/
theorem star_unitChebyshevFun (k : ℕ) (x : unitInterval) :
    star (unitChebyshevFun k x) = unitChebyshevFun k x := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [unitChebyshevFun_of_ne_zero hk, Complex.star_def, Complex.conj_ofReal]

/-- Every Chebyshev mode on `unitInterval` has pointwise norm at most `√2`. -/
theorem unitChebyshevFun_norm_apply_le (k : ℕ) (x : unitInterval) :
    ‖unitChebyshevFun k x‖ ≤ Real.sqrt 2 := by
  by_cases hk : k = 0
  · simp only [hk, unitChebyshevFun_zero, one_apply, norm_one]
    exact Real.one_le_sqrt.mpr (by norm_num)
  · rw [unitChebyshevFun_of_ne_zero hk, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_cos_le_one _)

/-- Every Chebyshev mode on `unitInterval` has uniform norm at most `√2`. -/
theorem unitChebyshevFun_norm_le (k : ℕ) : ‖unitChebyshevFun k‖ ≤ Real.sqrt 2 :=
  (ContinuousMap.norm_le _ (Real.sqrt_nonneg 2)).2 (unitChebyshevFun_norm_apply_le k)

private def toChebCoord : unitInterval → ℝ := fun x ↦ 2 * (x : ℝ) - 1

private def fromChebCoord : ℝ → unitInterval := fun u ↦ Set.projIcc 0 1 zero_le_one ((u + 1) / 2)

private lemma measurePreserving_toChebCoord :
    MeasurePreserving toChebCoord
      (unitChebyshevMeasure.withDensity fun _ ↦ ENNReal.ofReal Real.pi)
      Polynomial.Chebyshev.measureT := by
  have hm : Measurable toChebCoord := by
    change Measurable fun x : unitInterval ↦ 2 * (x : ℝ) - 1
    fun_prop
  refine ⟨hm, ?_⟩
  rw [withDensity_const, Measure.map_smul _ hm.aemeasurable]
  change ENNReal.ofReal Real.pi •
      Measure.map (fun x : unitInterval ↦ 2 * (x : ℝ) - 1) unitChebyshevMeasure =
    Polynomial.Chebyshev.measureT
  rw [map_toCheb_unitChebyshevMeasure, smul_smul, ← ENNReal.ofReal_inv_of_pos Real.pi_pos,
    ← ENNReal.ofReal_mul Real.pi_pos.le, mul_inv_cancel₀ Real.pi_ne_zero, ENNReal.ofReal_one,
    one_smul]

private lemma toChebCoord_comp_fromChebCoord_ae :
    toChebCoord ∘ fromChebCoord =ᵐ[Polynomial.Chebyshev.measureT] id := by
  filter_upwards [TauCeti.ae_mem_Icc_measureT] with u hu
  have h01 : (u + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  simp only [Function.comp_apply, toChebCoord, fromChebCoord, id_eq]
  rw [Set.projIcc_of_mem zero_le_one h01]; dsimp only; ring

private lemma measurePreserving_fromChebCoord :
    MeasurePreserving fromChebCoord Polynomial.Chebyshev.measureT
      (unitChebyshevMeasure.withDensity fun _ ↦ ENNReal.ofReal Real.pi) := by
  have hm : Measurable fromChebCoord := by
    change Measurable fun u : ℝ ↦ Set.projIcc 0 1 zero_le_one ((u + 1) / 2)
    fun_prop
  refine ⟨hm, ?_⟩
  have hinv : fromChebCoord ∘ toChebCoord = id := by
    ext x
    simp only [Function.comp_apply, fromChebCoord, toChebCoord, id_eq]
    rw [show (2 * (x : ℝ) - 1 + 1) / 2 = (x : ℝ) by ring, Set.projIcc_val]
  rw [← measurePreserving_toChebCoord.map_eq,
    Measure.map_map hm measurePreserving_toChebCoord.measurable, hinv, Measure.map_id]

/-- The linear isometric equivalence
`L²(Polynomial.Chebyshev.measureT) ≃ₗᵢ[ℂ] L²(unitInterval, unitChebyshevMeasure)`
induced by `u = 2x - 1` with rescaling factor `√π`. -/
def chebyshevMeasureToUnitL2Equiv :
    Lp ℂ 2 Polynomial.Chebyshev.measureT ≃ₗᵢ[ℂ] Lp ℂ 2 unitChebyshevMeasure :=
  piRescaledL2Equiv measurePreserving_toChebCoord measurePreserving_fromChebCoord
    toChebCoord_comp_fromChebCoord_ae

/-- Definitional factorization of `unitInterval.chebyshevMeasureToUnitL2Equiv`. -/
theorem chebyshevMeasureToUnitL2Equiv_def
    (hTo : MeasurePreserving (fun x : unitInterval ↦ 2 * (x : ℝ) - 1)
      (unitChebyshevMeasure.withDensity fun _ ↦ ENNReal.ofReal Real.pi)
      Polynomial.Chebyshev.measureT)
    (hFrom : MeasurePreserving (fun u : ℝ ↦ Set.projIcc 0 1 zero_le_one ((u + 1) / 2))
      Polynomial.Chebyshev.measureT
      (unitChebyshevMeasure.withDensity fun _ ↦ ENNReal.ofReal Real.pi))
    (hId : ((fun x : unitInterval ↦ 2 * (x : ℝ) - 1) ∘
        fun u : ℝ ↦ Set.projIcc 0 1 zero_le_one ((u + 1) / 2)) =ᵐ[
          Polynomial.Chebyshev.measureT] id) :
    chebyshevMeasureToUnitL2Equiv =
      (Lp.compMeasurePreservingₗᵢEquiv ℂ hTo hFrom hId).trans
        (TauCeti.weightL2Isometry (E := ℂ) ℂ unitChebyshevMeasure (fun _ ↦ Real.pi)
          (Filter.Eventually.of_forall fun _ ↦ Real.pi_pos) aemeasurable_const) := by
  unfold chebyshevMeasureToUnitL2Equiv piRescaledL2Equiv
  rfl

/-- Almost-everywhere action of `unitInterval.chebyshevMeasureToUnitL2Equiv`. -/
theorem coeFn_chebyshevMeasureToUnitL2Equiv (f : Lp ℂ 2 Polynomial.Chebyshev.measureT) :
    ⇑(chebyshevMeasureToUnitL2Equiv f) =ᵐ[unitChebyshevMeasure]
      fun x : unitInterval ↦ (Real.sqrt Real.pi : ℂ) * f (2 * (x : ℝ) - 1) := by
  unfold chebyshevMeasureToUnitL2Equiv
  exact coeFn_piRescaledL2Equiv measurePreserving_toChebCoord measurePreserving_fromChebCoord
    toChebCoord_comp_fromChebCoord_ae f

/-- Almost-everywhere inverse action of `unitInterval.chebyshevMeasureToUnitL2Equiv`. -/
theorem coeFn_chebyshevMeasureToUnitL2Equiv_symm (f : Lp ℂ 2 unitChebyshevMeasure) :
    ⇑(chebyshevMeasureToUnitL2Equiv.symm f) =ᵐ[Polynomial.Chebyshev.measureT]
      fun u : ℝ ↦ (Real.sqrt Real.pi : ℂ)⁻¹ * f (Set.projIcc 0 1 zero_le_one ((u + 1) / 2)) := by
  unfold chebyshevMeasureToUnitL2Equiv
  exact coeFn_piRescaledL2Equiv_symm measurePreserving_toChebCoord measurePreserving_fromChebCoord
    toChebCoord_comp_fromChebCoord_ae f

/-- The orthonormal Chebyshev Hilbert basis of `Lp ℂ 2 unitChebyshevMeasure`, transported from
`TauCeti.chebyshevTHilbertBasis ℂ` across `chebyshevMeasureToUnitL2Equiv`. -/
def unitChebyshevBasis : HilbertBasis ℕ ℂ (Lp ℂ 2 unitChebyshevMeasure) :=
  (TauCeti.chebyshevTHilbertBasis ℂ).mapₗᵢ chebyshevMeasureToUnitL2Equiv

/-- Definitional unfolding of `unitInterval.unitChebyshevBasis`. -/
theorem unitChebyshevBasis_def :
    unitChebyshevBasis =
      (TauCeti.chebyshevTHilbertBasis ℂ).mapₗᵢ chebyshevMeasureToUnitL2Equiv := by
  unfold unitChebyshevBasis
  rfl

/-- Each vector of `unitInterval.unitChebyshevBasis` equals the `L²` class of
`unitInterval.unitChebyshevFun k`. -/
theorem unitChebyshevBasis_eq_toLp (k : ℕ) :
    unitChebyshevBasis k = ContinuousMap.toLp 2 unitChebyshevMeasure ℂ (unitChebyshevFun k) := by
  rw [unitChebyshevBasis_def]
  unfold chebyshevMeasureToUnitL2Equiv
  refine map_piRescaledL2Equiv_basis_eq_toLp measurePreserving_toChebCoord
    measurePreserving_fromChebCoord toChebCoord_comp_fromChebCoord_ae
    (TauCeti.chebyshevTHilbertBasis ℂ) TauCeti.normalizedChebyshevT unitChebyshevFun
    (fun j ↦ by
      rw [TauCeti.coe_chebyshevTHilbertBasis]
      exact TauCeti.coeFn_normalizedChebyshevTLp j)
    unitChebyshevFun_eq_mul_normalizedChebyshevT k

/-- Almost-everywhere representative of `unitInterval.unitChebyshevBasis k`. -/
theorem coeFn_unitChebyshevBasis (k : ℕ) :
    ⇑(unitChebyshevBasis k) =ᵐ[unitChebyshevMeasure] fun x ↦ unitChebyshevFun k x := by
  rw [unitChebyshevBasis_eq_toLp]
  exact ContinuousMap.coeFn_toLp unitChebyshevMeasure (unitChebyshevFun k)

/-- The zeroth vector of `unitInterval.unitChebyshevBasis` is almost everywhere equal to `1`. -/
theorem unitChebyshevBasis_zero_ae_one :
    ∀ᵐ x ∂unitChebyshevMeasure, unitChebyshevBasis 0 x = 1 := by
  filter_upwards [coeFn_unitChebyshevBasis 0] with x hx
  rw [hx, unitChebyshevFun_zero, one_apply]

/-- Integral formula for the `k`-th coordinate in `unitInterval.unitChebyshevBasis`. -/
theorem unitChebyshevBasis_repr_eq_integral (f : Lp ℂ 2 unitChebyshevMeasure) (k : ℕ) :
    unitChebyshevBasis.repr f k =
      ∫ x : unitInterval, unitChebyshevFun k x * f x ∂unitChebyshevMeasure := by
  rw [unitChebyshevBasis.repr_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_unitChebyshevBasis k] with x hx
  rw [hx, RCLike.inner_apply, starRingEnd_apply, star_unitChebyshevFun, mul_comm]

/-- The linear span of the Chebyshev modes `unitInterval.unitChebyshevFun k` is uniformly dense
in `C(unitInterval, ℂ)`. -/
theorem dense_span_unitChebyshevFun :
    Dense (Submodule.span ℂ (Set.range unitChebyshevFun) : Set C(unitInterval, ℂ)) := by
  refine dense_span_of_cos_modes unitChebyshevFun (fun x ↦ Real.arccos (2 * (x : ℝ) - 1))
    unitChebyshevFun_zero (fun hk x ↦ unitChebyshevFun_of_ne_zero hk x) star_unitChebyshevFun ?_
  intro x y heq
  dsimp only at heq
  rw [unitChebyshevFun_eq_eval_T, unitChebyshevFun_eq_eval_T] at heq
  simp only [one_ne_zero, ↓reduceIte, Nat.cast_one, Polynomial.Chebyshev.T_one,
    Polynomial.eval_X] at heq
  have hre := congrArg Complex.re heq
  simp only [Complex.ofReal_re] at hre
  have hlin := mul_left_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne' hre
  exact Subtype.ext (by linarith)

end unitInterval
