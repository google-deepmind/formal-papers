module

public import PaperLib.NumericalAnalysis.Approximation.Wilhelmsen
public import Mathlib.MeasureTheory.Measure.Regular

import PaperLib.Optimization.Conic.SparseNNLS
import PaperLib.Optimization.MomentDuality.RichterRogosinski
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Measure.Regular

/-!
# General Richter–Tchakaloff Theorem for Arbitrary Measures

The general Richter–Tchakaloff representation theorem on arbitrary measurable spaces and arbitrary
(possibly infinite, non-`σ`-finite) measures, without compactness, topology, finite-measure, or
constant-function (`1 ∈ V`) assumptions:

1. **General Richter–Tchakaloff theorem (`MeasureTheory`)**:
   `MeasureTheory.exists_finiteAtomic_integral_eq_of_support` and
   `MeasureTheory.exists_finiteAtomic_integral_eq_of_finiteDimensional` show that for any
   measurable space `X`, any measure `μ` supported on `S` (`μ Sᶜ = 0`), and any finite-dimensional
   real subspace `V ⊆ (X → ℝ)` of `μ`-integrable functions, every integral `∫ t, f t ∂μ` (`f ∈ V`)
   is simultaneously reproduced by a positive linear combination `∑ j, c j * f (x j)` with
   `n ≤ Module.finrank ℝ V` points `x j ∈ S` and strictly positive weights `c j > 0`. Under
   `[MeasurableSingletonClass X]`,
   `MeasureTheory.exists_finiteAtomic_measure_eq_integral_of_support` and
   `MeasureTheory.exists_finiteAtomic_measure_eq_integral` realize this rule as a finite atomic
   measure `∑ j, ENNReal.ofReal (c j) • Measure.dirac (x j)`.
2. **Tchakaloff sets, exact quadrature, and regular atomic measures (`Quadrature`)**:
   `Quadrature.exists_tchakaloffSet_of_integrable`,
   `Quadrature.exists_tchakaloffSet_of_integrable_univ`,
   `Quadrature.exists_isExactQuadrature_of_integrable`,
   `Quadrature.exists_isExactQuadrature_of_integrable_univ`,
   `Quadrature.exists_regular_finiteAtomic_eq_integral_of_support`, and
   `Quadrature.exists_regular_finiteAtomic_eq_integral` deduce Tchakaloff-set existence, exact
   positive quadrature, and representation by a finite regular atomic Borel measure on Hausdorff
   spaces.
3. **Non-vacuity and sharpness witness**:
   `Quadrature.richterTchakaloff_volume_real_witness` exhibits a 2-dimensional subspace of
   `C(ℝ, ℝ)` not containing `1` that is integrable against the infinite Lebesgue measure `volume`,
   admits a 2-node regular atomic representation, and cannot be represented by fewer than
   `Module.finrank ℝ V = 2` nodes.

## Main declarations

- `MeasureTheory.exists_finiteAtomic_integral_eq_of_support`,
  `MeasureTheory.exists_finiteAtomic_integral_eq_of_finiteDimensional`,
  `MeasureTheory.exists_finiteAtomic_measure_eq_integral_of_support`,
  `MeasureTheory.exists_finiteAtomic_measure_eq_integral`.
- `Quadrature.exists_tchakaloffSet_of_integrable`,
  `Quadrature.exists_tchakaloffSet_of_integrable_univ`,
  `Quadrature.exists_isExactQuadrature_of_integrable`,
  `Quadrature.exists_isExactQuadrature_of_integrable_univ`,
  `Quadrature.exists_regular_finiteAtomic_eq_integral_of_support`,
  `Quadrature.exists_regular_finiteAtomic_eq_integral`.
- `Quadrature.richterTchakaloff_volume_real_witness`.

## Formalization notes

None.

## References

* R. Ben Taher, K. Schmüdgen, E. H. Zerouali, *The Quaternionic Moment Problem*,
  arXiv:2608.00188 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped BigOperators ENNReal NNReal

namespace MeasureTheory

/-! ### 1. General Richter–Tchakaloff Theorem -/

section GeneralRichterTchakaloff

private lemma coe_finset_sum_apply_fun {X : Type*} {V : Submodule ℝ (X → ℝ)} {ι : Type*}
    (s : Finset ι) (a : ι → ℝ) (g : ι → V) (t : X) :
    (∑ i ∈ s, a i • g i : V).val t = ∑ i ∈ s, a i * (g i : X → ℝ) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ih]

private lemma compress_nonneg_sum_submodule {X : Type*} (V : Submodule ℝ (X → ℝ))
    [FiniteDimensional ℝ V] (L : V →ₗ[ℝ] ℝ) {S : Set X} {r : ℕ}
    (a : Fin r → X) (ha : ∀ j, a j ∈ S) (u : Fin r → ℝ) (hu : ∀ j, 0 ≤ u j)
    (hrep : ∀ f : V, L f = ∑ j, u j * f.val (a j)) :
    ∃ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ),
      n ≤ Module.finrank ℝ V ∧ (∀ k, x k ∈ S) ∧ (∀ k, 0 < c k) ∧
        ∀ f : V, L f = ∑ k, c k * f.val (x k) := by
  classical
  set d := Module.finrank ℝ V
  let b := Module.finBasis ℝ V
  let A : Matrix (Fin d) (Fin r) ℝ := Matrix.of fun i j ↦ (b i : X → ℝ) (a j)
  let y : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 u
  have hy : y ∈ ProperCone.nonnegOrthant (Fin r) := fun j ↦ hu j
  obtain ⟨T, w, _, hcard, hw_pos, hAw⟩ := NNLS.exists_conicCaratheodory A y hy
  let e : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  refine ⟨Fintype.card T, fun k ↦ a (e k).val, fun k ↦ w (e k),
    by simpa [d, Fintype.card_coe] using hcard,
    fun k ↦ ha (e k).val, fun k ↦ hw_pos (e k), fun f ↦ ?_⟩
  have hbasis : ∀ i : Fin d,
      L (b i) = ∑ k : Fin (Fintype.card T), w (e k) * (b i : X → ℝ) (a (e k).val) := fun i ↦ by
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) hAw
    simp only [Matrix.mulVec, dotProduct, NNLS.reducedMatrix_apply, A, Matrix.of_apply] at hi
    rw [hrep (b i)]
    change ∑ j : Fin r, u j * (b i : X → ℝ) (a j) =
      ∑ k : Fin (Fintype.card T), w (e k) * (b i : X → ℝ) (a (e k).val)
    have hsum_T : ∑ k : Fin (Fintype.card T), w (e k) * (b i : X → ℝ) (a (e k).val) =
        ∑ t : T, (b i : X → ℝ) (a t.val) * w t := by
      rw [Fintype.sum_equiv e _ (fun t : T ↦ w t * (b i : X → ℝ) (a t.val)) (fun _ ↦ rfl)]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hsum_T, hi]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hf_eq : f = ∑ i : Fin d, b.repr f i • b i := (b.sum_repr f).symm
  conv_lhs => rw [hf_eq, map_sum]
  simp_rw [map_smul, smul_eq_mul, hbasis, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hval : f.val (a (e k).val) = ∑ i : Fin d, b.repr f i * (b i : X → ℝ) (a (e k).val) := by
    have hv := congrArg (fun g : V ↦ g.val (a (e k).val)) hf_eq
    exact hv.trans (coe_finset_sum_apply_fun Finset.univ (b.repr f) b (a (e k).val))
  rw [hval, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **General Richter–Tchakaloff Theorem (support-restricted form)**: for an arbitrary measurable
space `X`, an arbitrary (possibly infinite) measure `μ` supported on `S` (`μ Sᶜ = 0`), and a
finite-dimensional real subspace `V ⊆ (X → ℝ)` of `μ`-integrable functions, every `μ`-integral on
`V` is reproduced by a finite positive combination of at most `Module.finrank ℝ V` point
evaluations in `S`. -/
theorem exists_finiteAtomic_integral_eq_of_support {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (V : Submodule ℝ (X → ℝ)) [FiniteDimensional ℝ V]
    {S : Set X} (hsupp : μ Sᶜ = 0) (hV : ∀ f ∈ V, Integrable f μ) :
    ∃ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ),
      n ≤ Module.finrank ℝ V ∧ (∀ j, x j ∈ S) ∧ (∀ j, 0 < c j) ∧
        ∀ f ∈ V, ∫ t, f t ∂μ = ∑ j, c j * f (x j) := by
  classical
  set d := Module.finrank ℝ V
  let b := Module.finBasis ℝ V
  let L : V →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∫ t, f.val t ∂μ
      map_add' := fun f g ↦ integral_add (hV f.val f.property) (hV g.val g.property)
      map_smul' := fun r f ↦ by simpa using integral_const_mul (μ := μ) r f.val }
  by_cases hd : d = 0
  · refine ⟨0, Fin.elim0, Fin.elim0, by simp, fun j ↦ j.elim0, fun j ↦ j.elim0, fun f hf ↦ ?_⟩
    have : Subsingleton V := Module.finrank_zero_iff.mp hd
    have hfeq : f = 0 := congrArg Subtype.val (Subsingleton.elim (⟨f, hf⟩ : V) 0)
    simp [hfeq]
  have hb_int : ∀ i : Fin d, Integrable (b i : X → ℝ) μ := fun i ↦ hV (b i).val (b i).property
  let w : X → ℝ := fun t ↦ ∑ i : Fin d, |(b i : X → ℝ) t|
  have hw_nonneg : ∀ t, 0 ≤ w t := fun t ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hw_int : Integrable w μ := integrable_finsetSum _ fun i _ ↦ (hb_int i).abs
  have hle_w : ∀ i t, |(b i : X → ℝ) t| ≤ w t := fun i t ↦
    Finset.single_le_sum (f := fun j ↦ |(b j : X → ℝ) t|) (fun j _ ↦ abs_nonneg _)
      (Finset.mem_univ i)
  set M : ℝ := ∫ t, w t ∂μ
  have hM_nonneg : 0 ≤ M := integral_nonneg hw_nonneg
  by_cases hM0 : M = 0
  · refine ⟨0, Fin.elim0, Fin.elim0, Nat.zero_le _, fun j ↦ j.elim0, fun j ↦ j.elim0,
        fun f hf ↦ ?_⟩
    have hw_ae : w =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hw_nonneg hw_int).mp hM0
    have hf_ae : f =ᵐ[μ] 0 := by
      filter_upwards [hw_ae] with t ht
      have hbi : ∀ i : Fin d, (b i : X → ℝ) t = 0 := fun i ↦
        abs_nonpos_iff.mp ((hle_w i t).trans (le_of_eq ht))
      have hval : f t = ∑ i : Fin d, b.repr ⟨f, hf⟩ i * (b i : X → ℝ) t := by
        have hv := congrArg (fun g : V ↦ g.val t) (b.sum_repr ⟨f, hf⟩).symm
        exact hv.trans (coe_finset_sum_apply_fun Finset.univ (b.repr ⟨f, hf⟩) b t)
      simp [hval, hbi]
    simp [integral_eq_zero_of_ae hf_ae]
  · have hM_pos : 0 < M := lt_of_le_of_ne hM_nonneg (Ne.symm hM0)
    let ρ₀ : X → ℝ≥0 := fun t ↦ Real.toNNReal (M⁻¹ * w t)
    have hρ₀_coe : ∀ t, (ρ₀ t : ℝ) = M⁻¹ * w t := fun t ↦
      Real.coe_toNNReal _ (mul_nonneg (inv_nonneg.mpr hM_pos.le) (hw_nonneg t))
    have hρ₀_meas : AEMeasurable ρ₀ μ :=
      measurable_real_toNNReal.comp_aemeasurable (hw_int.aemeasurable.const_mul M⁻¹)
    let ν₀ : Measure X := μ.withDensity fun t ↦ (ρ₀ t : ℝ≥0∞)
    have hρ₀_int : Integrable (fun t ↦ (ρ₀ t : ℝ)) μ := by
      simpa only [hρ₀_coe] using hw_int.const_mul M⁻¹
    have hν₀_prob : IsProbabilityMeasure ν₀ := by
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        lintegral_coe_eq_integral _ hρ₀_int]
      have hint_one : ∫ t, (ρ₀ t : ℝ) ∂μ = 1 := by
        simp_rw [hρ₀_coe, integral_const_mul]
        exact inv_mul_cancel₀ hM_pos.ne'
      rw [hint_one, ENNReal.ofReal_one]
    let S' : Set X := {t ∈ S | 0 < w t}
    have hν₀_supp : ν₀ S'ᶜ = 0 := by
      rw [withDensity_apply_eq_zero' hρ₀_meas.coe_nnreal_ennreal]
      refine measure_mono_null (fun t ht ↦ ?_) hsupp
      rcases ht with ⟨hρne, hnotS'⟩
      have hρ0 : ρ₀ t ≠ 0 := by
        simpa only [Set.mem_ofPred_eq, ne_eq, ENNReal.coe_eq_zero] using hρne
      have hwt_pos : 0 < w t := by
        by_contra hle
        have hwt0 : w t = 0 := le_antisymm (not_lt.mp hle) (hw_nonneg t)
        apply hρ0
        ext
        simp [hρ₀_coe, hwt0]
      exact fun htS ↦ hnotS' ⟨htS, hwt_pos⟩
    let g : Fin d → X → ℝ := fun i t ↦ if 0 < w t then M * (b i : X → ℝ) t / w t else 0
    have hmul_eq : ∀ i t, (ρ₀ t : ℝ) • g i t = (b i : X → ℝ) t := fun i t ↦ by
      rw [smul_eq_mul, hρ₀_coe]
      by_cases hwt : 0 < w t
      · dsimp only [g]
        split_ifs
        field_simp [hM_pos.ne', hwt.ne']
      · have hwt0 : w t = 0 := le_antisymm (not_lt.mp hwt) (hw_nonneg t)
        have hbi0 : (b i : X → ℝ) t = 0 := abs_nonpos_iff.mp ((hle_w i t).trans (le_of_eq hwt0))
        simp [g, hwt, hbi0]
    have hg_int : ∀ i : Fin d, Integrable (g i) ν₀ := fun i ↦ by
      rw [integrable_withDensity_iff_integrable_coe_smul₀ hρ₀_meas]
      simpa only [hmul_eq i] using hb_int i
    have hg_eq : ∀ i : Fin d, ∫ t, g i t ∂ν₀ = ∫ t, (b i : X → ℝ) t ∂μ := fun i ↦ by
      rw [integral_withDensity_eq_integral_smul₀ hρ₀_meas (g i)]
      simp_rw [NNReal.smul_def, hmul_eq i]
    obtain ⟨r, _, a, w₀, ha_mem, hw₀_pos, _, hrep_g⟩ :=
      exists_finiteSupport_eq_integral hν₀_supp hg_int
    let u : Fin r → ℝ := fun j ↦ w₀ j * M / w (a j)
    have hu_pos : ∀ j, 0 < u j := fun j ↦
      div_pos (mul_pos (hw₀_pos j) hM_pos) (ha_mem j).2
    have hrep_basis : ∀ i : Fin d, L (b i) = ∑ j, u j * (b i : X → ℝ) (a j) := fun i ↦ by
      change ∫ t, (b i : X → ℝ) t ∂μ = ∑ j, u j * (b i : X → ℝ) (a j)
      rw [← hg_eq i, ← hrep_g i]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hwa : 0 < w (a j) := (ha_mem j).2
      dsimp only [g, u]
      split_ifs
      ring
    have hrep_V : ∀ f : V, L f = ∑ j, u j * f.val (a j) := fun f ↦ by
      have hf_eq : f = ∑ i : Fin d, b.repr f i • b i := (b.sum_repr f).symm
      conv_lhs => rw [hf_eq, map_sum]
      simp_rw [map_smul, smul_eq_mul, hrep_basis, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hval : f.val (a j) = ∑ i : Fin d, b.repr f i * (b i : X → ℝ) (a j) := by
        have hv := congrArg (fun h : V ↦ h.val (a j)) hf_eq
        exact hv.trans (coe_finset_sum_apply_fun Finset.univ (b.repr f) b (a j))
      rw [hval, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    obtain ⟨n, x, c, hn, hx, hc, hrep_final⟩ := compress_nonneg_sum_submodule V L a
      (fun j ↦ (ha_mem j).1) u (fun j ↦ (hu_pos j).le) hrep_V
    exact ⟨n, x, c, hn, hx, hc, fun f hf ↦ hrep_final ⟨f, hf⟩⟩

/-- **General Richter–Tchakaloff Theorem**: for any measurable space `X`, any (possibly infinite)
measure `μ` on `X`, and any finite-dimensional real subspace `V ⊆ (X → ℝ)` of `μ`-integrable
functions, there exist at most `Module.finrank ℝ V` points `x : Fin n → X` and strictly positive
weights `c : Fin n → ℝ` reproducing `∫ t, f t ∂μ` for all `f ∈ V`. -/
theorem exists_finiteAtomic_integral_eq_of_finiteDimensional {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (V : Submodule ℝ (X → ℝ)) [FiniteDimensional ℝ V]
    (hV : ∀ f ∈ V, Integrable f μ) :
    ∃ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ),
      n ≤ Module.finrank ℝ V ∧ (∀ j, 0 < c j) ∧
        ∀ f ∈ V, ∫ t, f t ∂μ = ∑ j, c j * f (x j) := by
  obtain ⟨n, x, c, hn, _, hc, hrep⟩ :=
    exists_finiteAtomic_integral_eq_of_support μ V (S := Set.univ) (by simp) hV
  exact ⟨n, x, c, hn, hc, hrep⟩

/-- **Atomic-Measure Form of the General Richter–Tchakaloff Theorem**: under
`[MeasurableSingletonClass X]`, the reproducing points and weights from
`MeasureTheory.exists_finiteAtomic_integral_eq_of_support` define a finite atomic measure
`ν = ∑ j, ENNReal.ofReal (c j) • Measure.dirac (x j)` supported on `S` (`ν Sᶜ = 0`) that
integrates every `f ∈ V` with `∫ t, f t ∂μ = ∫ t, f t ∂ν = ∑ j, c j * f (x j)`. -/
theorem exists_finiteAtomic_measure_eq_integral_of_support {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) (V : Submodule ℝ (X → ℝ))
    [FiniteDimensional ℝ V] {S : Set X} (hsupp : μ Sᶜ = 0) (hV : ∀ f ∈ V, Integrable f μ) :
    ∃ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ),
      n ≤ Module.finrank ℝ V ∧ (∀ j, x j ∈ S) ∧ (∀ j, 0 < c j) ∧
        let ν : Measure X := ∑ j, ENNReal.ofReal (c j) • Measure.dirac (x j)
        IsFiniteMeasure ν ∧ ν Sᶜ = 0 ∧
          ∀ f ∈ V, Integrable f ν ∧ ∫ t, f t ∂μ = ∫ t, f t ∂ν ∧
            ∫ t, f t ∂μ = ∑ j, c j * f (x j) := by
  obtain ⟨n, x, c, hn, hx, hc, hrep⟩ :=
    exists_finiteAtomic_integral_eq_of_support μ V hsupp hV
  refine ⟨n, x, c, hn, hx, hc, ?_⟩
  dsimp only
  change IsFiniteMeasure (finiteProbMeasure x c) ∧ finiteProbMeasure x c Sᶜ = 0 ∧ _
  refine ⟨inferInstance, finiteProbMeasure_compl_eq_zero hx c, fun f hf ↦ ?_⟩
  refine ⟨integrable_finiteProbMeasure x c f, ?_, hrep f hf⟩
  change ∫ t, f t ∂μ = ∫ t, f t ∂finiteProbMeasure x c
  rw [integral_finiteProbMeasure x (fun j ↦ (hc j).le) f]
  simpa [smul_eq_mul] using hrep f hf

/-- Unconstrained (`S = Set.univ`) version of
`MeasureTheory.exists_finiteAtomic_measure_eq_integral_of_support`. -/
theorem exists_finiteAtomic_measure_eq_integral {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) (V : Submodule ℝ (X → ℝ))
    [FiniteDimensional ℝ V] (hV : ∀ f ∈ V, Integrable f μ) :
    ∃ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ),
      n ≤ Module.finrank ℝ V ∧ (∀ j, 0 < c j) ∧
        let ν : Measure X := ∑ j, ENNReal.ofReal (c j) • Measure.dirac (x j)
        IsFiniteMeasure ν ∧
          ∀ f ∈ V, Integrable f ν ∧ ∫ t, f t ∂μ = ∫ t, f t ∂ν ∧
            ∫ t, f t ∂μ = ∑ j, c j * f (x j) := by
  obtain ⟨n, x, c, hn, _, hc, hfin, _, hrep⟩ :=
    exists_finiteAtomic_measure_eq_integral_of_support μ V (S := Set.univ) (by simp) hV
  exact ⟨n, x, c, hn, hc, hfin, hrep⟩

end GeneralRichterTchakaloff

end MeasureTheory

namespace Quadrature

open MeasureTheory

/-! ### 2. Tchakaloff Sets, Exact Quadrature, and Regular Finite Atomic Measures -/

section ContinuousRichterTchakaloff

private lemma exists_finiteAtomic_continuous_of_support {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (μ : Measure X) (V : Submodule ℝ C(X, ℝ)) [FiniteDimensional ℝ V]
    {S : Set X} (hsupp : μ Sᶜ = 0) (hV : ∀ f : V, Integrable f.val μ) :
    ∃ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ),
      n ≤ Module.finrank ℝ V ∧ (∀ j, x j ∈ S) ∧ (∀ j, 0 < c j) ∧
        ∀ f : V, ∫ t, f.val t ∂μ = ∑ j, c j * f.val (x j) := by
  let coeLM : C(X, ℝ) →ₗ[ℝ] (X → ℝ) := FunLike.coeLinearMap ℝ C(X, ℝ)
  let V' : Submodule ℝ (X → ℝ) := V.map coeLM
  let e : V ≃ₗ[ℝ] V' := V.equivMapOfInjective coeLM DFunLike.coe_injective
  have : FiniteDimensional ℝ V' := e.finiteDimensional
  have hdim : Module.finrank ℝ V' = Module.finrank ℝ V := e.symm.finrank_eq
  have hV' : ∀ g ∈ V', Integrable g μ := by
    rintro g ⟨f, hf, rfl⟩
    exact hV ⟨f, hf⟩
  obtain ⟨n, x, c, hn, hx, hc, hrep⟩ :=
    exists_finiteAtomic_integral_eq_of_support μ V' hsupp hV'
  refine ⟨n, x, c, hn.trans_eq hdim, hx, hc, fun f ↦ ?_⟩
  exact hrep (coeLM f.val) ⟨f.val, f.property, rfl⟩

/-- **Tchakaloff Set Existence for Arbitrary Integrable Subspaces**: on any topological measurable
space `X`, any measure `μ` supported on `S` (`μ Sᶜ = 0`), and any finite-dimensional subspace
`V ⊆ C(X, ℝ)` of `μ`-integrable functions, `S` is a Tchakaloff set for `(V, L)` where
`L f = ∫ x, f.1 x ∂μ`. -/
theorem exists_tchakaloffSet_of_integrable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} (V : Submodule ℝ C(X, ℝ)) [FiniteDimensional ℝ V]
    (hV : ∀ f : V, Integrable f.val μ) {L : V →ₗ[ℝ] ℝ} (hL : ∀ f : V, L f = ∫ x, f.val x ∂μ)
    {S : Set X} (hsupp : μ Sᶜ = 0) :
    IsTchakaloffSet V L S := by
  obtain ⟨n, x, c, hn, hx, hc, hrep⟩ := exists_finiteAtomic_continuous_of_support μ V hsupp hV
  exact ⟨n, x, c, hn, hx, hc, fun f ↦ (hL f).trans (hrep f)⟩

/-- Unconstrained (`S = Set.univ`) version of `Quadrature.exists_tchakaloffSet_of_integrable`. -/
theorem exists_tchakaloffSet_of_integrable_univ {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} (V : Submodule ℝ C(X, ℝ)) [FiniteDimensional ℝ V]
    (hV : ∀ f : V, Integrable f.val μ) {L : V →ₗ[ℝ] ℝ} (hL : ∀ f : V, L f = ∫ x, f.val x ∂μ) :
    IsTchakaloffSet V L Set.univ :=
  exists_tchakaloffSet_of_integrable V hV hL (S := Set.univ) (by simp)

/-- **Exact Positive Quadrature for Arbitrary Integrable Subspaces**: any measure `μ` supported on
`S` (`μ Sᶜ = 0`) and any finite-dimensional subspace `V ⊆ C(X, ℝ)` of `μ`-integrable functions
admit an exact positive quadrature rule supported in `S` with at most `Module.finrank ℝ V`
nodes. -/
theorem exists_isExactQuadrature_of_integrable {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (μ : Measure X) (V : Submodule ℝ C(X, ℝ)) [FiniteDimensional ℝ V]
    {S : Set X} (hsupp : μ Sᶜ = 0) (hV : ∀ f : V, Integrable f.val μ) :
    ∃ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ),
      n ≤ Module.finrank ℝ V ∧ (∀ j, x j ∈ S) ∧ (∀ j, 0 < c j) ∧
        IsExactQuadrature μ V x c := by
  obtain ⟨n, x, c, hn, hx, hc, hrep⟩ := exists_finiteAtomic_continuous_of_support μ V hsupp hV
  exact ⟨n, x, c, hn, hx, hc, fun f hf ↦ (hrep ⟨f, hf⟩).symm⟩

/-- Unconstrained (`S = Set.univ`) version of
`Quadrature.exists_isExactQuadrature_of_integrable`. -/
theorem exists_isExactQuadrature_of_integrable_univ {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (μ : Measure X) (V : Submodule ℝ C(X, ℝ)) [FiniteDimensional ℝ V]
    (hV : ∀ f : V, Integrable f.val μ) :
    ∃ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ),
      n ≤ Module.finrank ℝ V ∧ (∀ j, 0 < c j) ∧ IsExactQuadrature μ V x c := by
  obtain ⟨n, x, c, hn, _, hc, hq⟩ :=
    exists_isExactQuadrature_of_integrable μ V (S := Set.univ) (by simp) hV
  exact ⟨n, x, c, hn, hc, hq⟩

/-- **Regular Finite Atomic Borel Measure Representation (support-restricted form)**: on a
Hausdorff Borel space `X`, any measure `μ` supported on `S` (`μ Sᶜ = 0`) and any
finite-dimensional subspace `V ⊆ C(X, ℝ)` of `μ`-integrable functions are represented by a finite,
regular, atomic Borel measure `ν = ∑ j, ENNReal.ofReal (c j) • Measure.dirac (x j)` with
`n ≤ Module.finrank ℝ V`, `x j ∈ S`, `c j > 0`, and `ν Sᶜ = 0`. -/
theorem exists_regular_finiteAtomic_eq_integral_of_support {X : Type*} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) (V : Submodule ℝ C(X, ℝ))
    [FiniteDimensional ℝ V] {S : Set X} (hsupp : μ Sᶜ = 0) (hV : ∀ f : V, Integrable f.val μ) :
    ∃ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ),
      n ≤ Module.finrank ℝ V ∧ (∀ j, x j ∈ S) ∧ (∀ j, 0 < c j) ∧
        let ν : Measure X := ∑ j, ENNReal.ofReal (c j) • Measure.dirac (x j)
        ν.Regular ∧ IsFiniteMeasure ν ∧ ν Sᶜ = 0 ∧
          ∀ f : V, Integrable f.val ν ∧ ∫ t, f.val t ∂μ = ∫ t, f.val t ∂ν ∧
            ∫ t, f.val t ∂μ = ∑ j, c j * f.val (x j) := by
  obtain ⟨n, x, c, hn, hx, hc, hrep⟩ := exists_finiteAtomic_continuous_of_support μ V hsupp hV
  refine ⟨n, x, c, hn, hx, hc, ?_⟩
  dsimp only
  let ν : Measure X := ∑ j, ENNReal.ofReal (c j) • Measure.dirac (x j)
  have hfin : IsFiniteMeasure ν := by
    change IsFiniteMeasure (finiteProbMeasure x c)
    infer_instance
  have hinner : ν.InnerRegular := by
    dsimp [ν]
    infer_instance
  have hreg : ν.Regular := inferInstance
  refine ⟨hreg, hfin, finiteProbMeasure_compl_eq_zero hx c, fun f ↦ ?_⟩
  refine ⟨integrable_finiteProbMeasure x c f.val, ?_, hrep f⟩
  change ∫ t, f.val t ∂μ = ∫ t, f.val t ∂finiteProbMeasure x c
  rw [integral_finiteProbMeasure x (fun j ↦ (hc j).le) f.val]
  simpa [smul_eq_mul] using hrep f

/-- **Regular Finite Atomic Borel Measure Representation**: on a Hausdorff Borel space `X`, any
(possibly infinite) measure `μ` and any finite-dimensional subspace `V ⊆ C(X, ℝ)` of
`μ`-integrable functions admit a finite regular atomic Borel measure
`ν = ∑ j, ENNReal.ofReal (c j) • Measure.dirac (x j)` with `n ≤ Module.finrank ℝ V` and `c j > 0`
reproducing `∫ t, f.1 t ∂μ` for all `f ∈ V`. -/
theorem exists_regular_finiteAtomic_eq_integral {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) (V : Submodule ℝ C(X, ℝ))
    [FiniteDimensional ℝ V] (hV : ∀ f : V, Integrable f.val μ) :
    ∃ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ),
      n ≤ Module.finrank ℝ V ∧ (∀ j, 0 < c j) ∧
        let ν : Measure X := ∑ j, ENNReal.ofReal (c j) • Measure.dirac (x j)
        ν.Regular ∧ IsFiniteMeasure ν ∧
          ∀ f : V, Integrable f.val ν ∧ ∫ t, f.val t ∂μ = ∫ t, f.val t ∂ν ∧
            ∫ t, f.val t ∂μ = ∑ j, c j * f.val (x j) := by
  obtain ⟨n, x, c, hn, _, hc, hreg, hfin, _, hrep⟩ :=
    exists_regular_finiteAtomic_eq_integral_of_support μ V (S := Set.univ) (by simp) hV
  exact ⟨n, x, c, hn, hc, hreg, hfin, hrep⟩

end ContinuousRichterTchakaloff

/-! ### 3. Infinite-Mass Non-Vacuity and Sharpness Witness -/

section Witnesses

private noncomputable def tentZero : C(ℝ, ℝ) :=
  ⟨fun t ↦ max (1 - |t|) 0, (continuous_const.sub continuous_abs).max continuous_const⟩

private noncomputable def tentTwo : C(ℝ, ℝ) :=
  ⟨fun t ↦ max (1 - |t - 2|) 0,
    (continuous_const.sub (continuous_abs.comp (continuous_id.sub continuous_const))).max
      continuous_const⟩

private lemma hasCompactSupport_tent (a : ℝ) :
    HasCompactSupport (fun t : ℝ ↦ max (1 - |t - a|) 0) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := a - 1) (b := a + 1)) fun t ht ↦ ?_
  rw [Function.mem_support] at ht
  by_contra hmem
  have h1 : 1 ≤ |t - a| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
    rcases hmem with hlt | hgt
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  exact ht (max_eq_right (by linarith))

private lemma tentZero_hasCompactSupport : HasCompactSupport (tentZero : ℝ → ℝ) := by
  simpa [tentZero] using hasCompactSupport_tent 0

private lemma tentTwo_hasCompactSupport : HasCompactSupport (tentTwo : ℝ → ℝ) :=
  hasCompactSupport_tent 2

private lemma tentZero_integrable : Integrable (tentZero : ℝ → ℝ) volume :=
  tentZero.continuous.integrable_of_hasCompactSupport tentZero_hasCompactSupport

private lemma tentTwo_integrable : Integrable (tentTwo : ℝ → ℝ) volume :=
  tentTwo.continuous.integrable_of_hasCompactSupport tentTwo_hasCompactSupport

private lemma tentZero_integral_pos : 0 < ∫ t, tentZero t ∂volume :=
  tentZero.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero tentZero_hasCompactSupport
    (fun t ↦ le_max_right _ _) (x := 0) (by simp [tentZero])

private lemma tentTwo_integral_pos : 0 < ∫ t, tentTwo t ∂volume :=
  tentTwo.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero tentTwo_hasCompactSupport
    (fun t ↦ le_max_right _ _) (x := 2) (by simp [tentTwo])

/-- **Infinite-mass non-vacuity and sharpness witness**: on `ℝ` with the infinite Lebesgue measure
`volume` (`volume Set.univ = ⊤`), the 2-dimensional subspace `V = span {tentZero, tentTwo}` inside
`C(ℝ, ℝ)` does not contain `1`, consists entirely of `volume`-integrable functions, admits a
2-node regular finite atomic Borel representation via
`Quadrature.exists_regular_finiteAtomic_eq_integral`, and admits no reproducing quadrature rule
with fewer than `Module.finrank ℝ V = 2` nodes. -/
theorem richterTchakaloff_volume_real_witness :
    let φ₀ : C(ℝ, ℝ) := ⟨fun t ↦ max (1 - |t|) 0,
      (continuous_const.sub continuous_abs).max continuous_const⟩
    let φ₁ : C(ℝ, ℝ) := ⟨fun t ↦ max (1 - |t - 2|) 0,
      (continuous_const.sub (continuous_abs.comp (continuous_id.sub continuous_const))).max
        continuous_const⟩
    let V : Submodule ℝ C(ℝ, ℝ) := Submodule.span ℝ {φ₀, φ₁}
    (volume (Set.univ : Set ℝ) = ⊤) ∧
    (1 : C(ℝ, ℝ)) ∉ V ∧
    Module.finrank ℝ V = 2 ∧
    (∃ (n : ℕ) (x : Fin n → ℝ) (c : Fin n → ℝ),
      n ≤ Module.finrank ℝ V ∧ (∀ j, 0 < c j) ∧
        let ν : Measure ℝ := ∑ j, ENNReal.ofReal (c j) • Measure.dirac (x j)
        ν.Regular ∧ IsFiniteMeasure ν ∧
          ∀ f : V, Integrable f.val ν ∧ ∫ t, f.val t ∂volume = ∫ t, f.val t ∂ν ∧
            ∫ t, f.val t ∂volume = ∑ j, c j * f.val (x j)) ∧
    (∀ (n : ℕ) (x : Fin n → ℝ) (c : Fin n → ℝ),
      (∀ f : V, ∫ t, f.val t ∂volume = ∑ j, c j * f.val (x j)) → 2 ≤ n) := by
  intro φ₀ φ₁ V
  have hφ₀_eq : φ₀ = tentZero := rfl
  have hφ₁_eq : φ₁ = tentTwo := rfl
  have hvol : volume (Set.univ : Set ℝ) = ⊤ := Real.volume_univ
  have hnot_one : (1 : C(ℝ, ℝ)) ∉ V := by
    intro h1
    rw [Submodule.mem_span_pair] at h1
    rcases h1 with ⟨a, b, hab⟩
    have h4 := congrArg (fun g : C(ℝ, ℝ) ↦ g 4) hab
    have hφ₀4 : φ₀ 4 = 0 := by simp [φ₀]
    have hφ₁4 : φ₁ 4 = 0 := by simp [φ₁]; norm_num
    simp [hφ₀4, hφ₁4] at h4
  have hli : LinearIndependent ℝ ![φ₀, φ₁] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrArg (fun g : C(ℝ, ℝ) ↦ g 0) hc
    have h2 := congrArg (fun g : C(ℝ, ℝ) ↦ g 2) hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, FunLike.coe_add,
      FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      zero_apply] at h0 h2
    have hφ₀0 : φ₀ 0 = 1 := by simp [φ₀]
    have hφ₀2 : φ₀ 2 = 0 := by simp [φ₀]
    have hφ₁0 : φ₁ 0 = 0 := by simp [φ₁]
    have hφ₁2 : φ₁ 2 = 1 := by simp [φ₁]
    rw [hφ₀0, hφ₁0] at h0
    rw [hφ₀2, hφ₁2] at h2
    fin_cases i <;> dsimp <;> linarith
  have hdim : Module.finrank ℝ V = 2 := by
    have hrange : Set.range ![φ₀, φ₁] = {φ₀, φ₁} := by ext g; simp; tauto
    change Module.finrank ℝ (Submodule.span ℝ {φ₀, φ₁}) = 2
    rw [← hrange, finrank_span_eq_card hli]
    simp
  have hV_int : ∀ f : V, Integrable f.val volume := fun ⟨f, hf⟩ ↦ by
    rw [Submodule.mem_span_pair] at hf
    rcases hf with ⟨a, b, rfl⟩
    change Integrable (fun t ↦ (a • φ₀ + b • φ₁) t) volume
    have hfun : (fun t ↦ (a • φ₀ + b • φ₁) t) = fun t ↦ a * tentZero t + b * tentTwo t := rfl
    rw [hfun]
    exact (tentZero_integrable.const_mul a).add (tentTwo_integrable.const_mul b)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.toFinite {φ₀, φ₁})
  refine ⟨hvol, hnot_one, hdim,
    exists_regular_finiteAtomic_eq_integral volume V hV_int, ?_⟩
  intro n x c hrep
  by_contra hlt
  push Not at hlt
  have hφ₀_mem : φ₀ ∈ V := Submodule.subset_span (Set.mem_insert _ _)
  have hφ₁_mem : φ₁ ∈ V := Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have h0_pos : 0 < ∫ t, φ₀ t ∂volume := hφ₀_eq ▸ tentZero_integral_pos
  have h1_pos : 0 < ∫ t, φ₁ t ∂volume := hφ₁_eq ▸ tentTwo_integral_pos
  interval_cases n
  · have h0 := hrep ⟨φ₀, hφ₀_mem⟩
    simp at h0
    linarith
  · have hx := le_or_gt (x 0) 1
    rcases hx with hle | hgt
    · have h1 := hrep ⟨φ₁, hφ₁_mem⟩
      have hφ₁x : φ₁ (x 0) = 0 := by
        simp only [φ₁, ContinuousMap.coe_mk, max_eq_right_iff, sub_nonpos]
        rw [abs_of_neg (by linarith)]
        linarith
      simp only [Fin.sum_univ_one, hφ₁x, mul_zero] at h1
      linarith
    · have h0 := hrep ⟨φ₀, hφ₀_mem⟩
      have hφ₀x : φ₀ (x 0) = 0 := by
        simp only [φ₀, ContinuousMap.coe_mk, max_eq_right_iff, sub_nonpos]
        rw [abs_of_pos (by linarith)]
        linarith
      simp only [Fin.sum_univ_one, hφ₀x, mul_zero] at h0
      linarith

end Witnesses

end Quadrature

end
