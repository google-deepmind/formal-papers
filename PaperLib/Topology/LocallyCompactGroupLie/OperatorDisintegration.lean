module

public import PaperLib.Topology.LocallyCompactGroupLie.AbelianSpectrum
public import TauCeti.MeasureTheory.MeasurableSpace.Uniformization
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic

import Mathlib.Data.Finsupp.Encodable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# Operator Disintegration and Measurable Selection on Coordinate Hilbert Bundles

This module establishes the von Neumann commutant-disintegration theory on the coordinate
Hilbert bundle `MeasureTheory.FiberSpace E` and applies Jankov–von Neumann measurable selection
to deduce almost-everywhere irreducibility of fiber representations from maximality of an abelian
von Neumann subalgebra of the commutant.

## Main declarations

- `MeasureTheory.exists_decomposableOp_of_comm_diagMulOp`: every bounded operator commuting with
  all bounded measurable diagonal multiplication operators is a decomposable operator.
- `MeasureTheory.exists_diagMulOp_of_comm_decomposableOp`: every bounded operator commuting with
  all decomposable operators is a diagonal multiplication operator.
- `MeasureTheory.exists_decomposableOp_of_mem_commutant`,
  `MeasureTheory.decomposableOp_mem_commutant`,
  `MeasureTheory.exists_diagMulOp_of_mem_algebra`: bicommutant bridge for spectral direct
  integrals of abelian von Neumann algebras.
- `MeasureTheory.ae_irreducible_of_maximal_abelian`: if an abelian von Neumann algebra
  diagonalized by a coordinate direct integral is maximal abelian inside the commutant $\pi(G)'$,
  then the disintegrated strongly continuous unitary fiber representations $\rho_x$ are
  $\nu$-almost everywhere irreducible.
-/

public section

open Filter Set TopologicalSpace MeasureTheory
open scoped Pointwise Topology InnerProductSpace ComplexConjugate ENNReal

universe u v

namespace MeasureTheory

section FiberUtilities

variable {X : Type u} {E : ℕ → Set X}

/-- Two bounded operators on `FiberSpace E x` agreeing on every `fiberBasis E n x` are equal. -/
theorem clm_eq_of_eq_fiberBasis {x : X}
    {T₁ T₂ : FiberSpace.{u, v} E x →L[ℂ] FiberSpace.{u, v} E x}
    (h : ∀ n : ℕ, T₁ (fiberBasis.{u, v} E n x) = T₂ (fiberBasis.{u, v} E n x)) :
    T₁ = T₂ := by
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  have h1 : HasSum (fun n : ℕ ↦ ξ.val n • T₁ (fiberBasis.{u, v} E n x)) (T₁ ξ) := by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_coe, map_smul] using
      (hasSum_fiberBasis ξ).map T₁.toLinearMap T₁.continuous
  have h2 : HasSum (fun n : ℕ ↦ ξ.val n • T₂ (fiberBasis.{u, v} E n x)) (T₂ ξ) := by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_coe, map_smul] using
      (hasSum_fiberBasis ξ).map T₂.toLinearMap T₂.continuous
  have h1' : HasSum (fun n : ℕ ↦ ξ.val n • T₂ (fiberBasis.{u, v} E n x)) (T₁ ξ) := by
    simpa only [h] using h1
  exact h1'.unique h2

private lemma fiberSpace_val_finset_sum {x : X} (F : Finset ℕ)
    (f : ℕ → FiberSpace.{u, v} E x) (j : ℕ) :
    (∑ k ∈ F, f k).val j = ∑ k ∈ F, (f k).val j := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Each coordinate basis section `fiberBasis E n` is square-integrable on a finite measure
space. -/
theorem isSquareIntegrableSection_fiberBasis [MeasurableSpace X] {ν : Measure X}
    [IsFiniteMeasure ν] (hE : ∀ n : ℕ, MeasurableSet (E n)) (n : ℕ) :
    IsSquareIntegrableSection (fiberBasis.{u, v} E) ν (fiberBasis.{u, v} E n) := by
  have hm : IsMeasurableSection (fiberBasis.{u, v} E) (fiberBasis.{u, v} E n) := by
    rw [isMeasurableSection_fiberBasis_iff]
    intro m
    by_cases hmn : m = n
    · subst hmn
      have hfun : (fun x : X ↦ (fiberBasis.{u, v} E m x).val m) =
          (E m).indicator (fun _ ↦ (1 : ℂ)) := by
        ext x; by_cases hx : x ∈ E m <;> simp [hx]
      rw [hfun]; exact measurable_const.indicator (hE m)
    · have hfun : (fun x : X ↦ (fiberBasis.{u, v} E n x).val m) = fun _ ↦ 0 := by
        ext x; simp [hmn]
      rw [hfun]; exact measurable_const
  refine ⟨hm, ?_⟩
  have hhe := isFundamentalMeasurableSeq_fiberBasis.{u, v} hE
  refine (integrable_const (1 : ℝ)).mono'
    ((hhe.measurable_norm hm).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_fiberBasis]
  by_cases hx : x ∈ E n <;> simp [hx]

/-- A fiberwise operator field on `FiberSpace E` is a bounded measurable operator field whenever
all matrix entries $x \mapsto \langle e_m(x), T(x) e_n(x)\rangle$ are measurable and $\|T(x)\|$
is essentially bounded. -/
theorem isBoundedMeasurableOpField_fiberBasis_of_inner [MeasurableSpace X] {ν : Measure X}
    {T : ∀ x : X, FiberSpace.{u, v} E x →L[ℂ] FiberSpace.{u, v} E x}
    (hmat : ∀ m n : ℕ, Measurable fun x : X ↦
      ⟪fiberBasis.{u, v} E m x, T x (fiberBasis.{u, v} E n x)⟫_ℂ)
    (hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂ν, ‖T x‖ ≤ C) :
    IsBoundedMeasurableOpField (fiberBasis.{u, v} E) ν T := by
  refine ⟨fun s hs ↦ ?_, hbd⟩
  rw [isMeasurableSection_fiberBasis_iff] at hs ⊢
  intro m
  have hlim : ∀ x : X, Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (s x).val n * ⟪fiberBasis.{u, v} E m x, T x (fiberBasis.{u, v} E n x)⟫_ℂ)
      atTop (𝓝 ((T x (s x)).val m)) := by
    intro x
    let L : FiberSpace.{u, v} E x →L[ℂ] ℂ :=
      (innerSL ℂ (fiberBasis.{u, v} E m x)).comp (T x)
    have hsum := (hasSum_fiberBasis (s x)).map L.toLinearMap L.continuous
    have ht := hsum.tendsto_sum_nat
    simpa only [L, Function.comp_def, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, inner_fiberBasis_left, map_smul, smul_eq_mul] using ht
  exact measurable_of_tendsto_metrizable
    (fun N ↦ Finset.measurable_sum (Finset.range N) fun n _ ↦ (hs n).mul (hmat m n))
    (tendsto_pi_nhds.mpr hlim)

/-- Equal decomposable operators on `FiberSpace E` have $\nu$-almost everywhere equal fiber
operator fields. -/
theorem ae_eq_of_decomposableOp_eq [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    (hE : ∀ n : ℕ, MeasurableSet (E n))
    {T₁ T₂ : ∀ x : X, FiberSpace.{u, v} E x →L[ℂ] FiberSpace.{u, v} E x}
    (hT₁ : IsBoundedMeasurableOpField (fiberBasis.{u, v} E) ν T₁)
    (hT₂ : IsBoundedMeasurableOpField (fiberBasis.{u, v} E) ν T₂)
    (heq : decomposableOp (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν T₁ hT₁ =
      decomposableOp (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν T₂ hT₂) :
    ∀ᵐ x ∂ν, T₁ x = T₂ x := by
  let he := isFundamentalMeasurableSeq_fiberBasis.{u, v} hE
  have hn (n : ℕ) : ∀ᵐ x ∂ν, T₁ x (fiberBasis.{u, v} E n x) = T₂ x (fiberBasis.{u, v} E n x) := by
    have hap := congrArg
      (· (DirectIntegralL2.mk he ν (fiberBasis.{u, v} E n)
        (isSquareIntegrableSection_fiberBasis hE n))) heq
    rw [decomposableOp_mk, decomposableOp_mk, DirectIntegralL2.mk_eq_mk_iff] at hap
    exact hap
  filter_upwards [ae_all_iff.mpr hn] with x hx
  exact clm_eq_of_eq_fiberBasis hx

end FiberUtilities

section RationalReconstruction

private def qToC (p : ℚ × ℚ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

private lemma qToC_zero : qToC 0 = 0 := by simp [qToC]

private lemma qToC_one_zero : qToC (1, 0) = 1 := by simp [qToC]

private lemma exists_seq_qToC_tendsto (z : ℂ) :
    ∃ p : ℕ → ℚ × ℚ, Tendsto (fun k : ℕ ↦ qToC (p k)) atTop (𝓝 z) := by
  have hex (r : ℝ) : ∃ q : ℕ → ℚ, Tendsto (fun k : ℕ ↦ (q k : ℝ)) atTop (𝓝 r) := by
    have h1 (k : ℕ) : ∃ q : ℚ, r < q ∧ (q : ℝ) < r + 1 / (k + 1 : ℝ) :=
      exists_rat_btwn (lt_add_of_pos_right r (by positivity))
    choose q hq1 hq2 using h1
    refine ⟨q, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hq1 k))]
    have hle : (1 : ℝ) / (k + 1 : ℝ) ≤ 1 / (K + 1 : ℝ) := by
      gcongr
    linarith [hq2 k]
  obtain ⟨qr, hqr⟩ := hex z.re
  obtain ⟨qi, hqi⟩ := hex z.im
  refine ⟨fun k ↦ (qr k, qi k), ?_⟩
  have h1 : Tendsto (fun k ↦ (qr k : ℂ)) atTop (𝓝 (z.re : ℂ)) :=
    (Complex.continuous_ofReal.tendsto z.re).comp hqr
  have h2 : Tendsto (fun k ↦ (qi k : ℂ) * Complex.I) atTop (𝓝 ((z.im : ℂ) * Complex.I)) :=
    ((Complex.continuous_ofReal.tendsto z.im).comp hqi).mul tendsto_const_nhds
  simpa only [qToC, Complex.re_add_im] using h1.add h2

variable {X : Type u} {E : ℕ → Set X}

private lemma fiberOpOfCols_finset_bound {x : X} (col : ℕ → FiberSpace.{u, v} E x)
    (C : ℝ) (hbound : ∀ q : ℕ →₀ (ℚ × ℚ),
      ‖q.sum fun n p ↦ qToC p • col n‖ ≤
        C * ‖q.sum fun n p ↦ qToC p • fiberBasis.{u, v} E n x‖)
    (F : Finset ℕ) (c : ℕ → ℂ) :
    ‖∑ n ∈ F, c n • col n‖ ≤ C * ‖∑ n ∈ F, c n • fiberBasis.{u, v} E n x‖ := by
  choose p hp using fun n : ℕ ↦ exists_seq_qToC_tendsto (c n)
  let qk (k : ℕ) : ℕ →₀ (ℚ × ℚ) := ∑ n ∈ F, Finsupp.single n (p n k)
  have hqk_eval (k m : ℕ) : qk k m = if m ∈ F then p m k else 0 := by
    classical
    change (∑ n ∈ F, Finsupp.single n (p n k)) m = _
    induction F using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, add_apply, Finsupp.single_apply, ih]
      by_cases hma : m = a
      · subst hma; simp [ha]
      · simp [hma]
  have hqk_supp (k : ℕ) : (qk k).support ⊆ F := by
    intro m hm
    by_contra hnot
    exact Finsupp.mem_support_iff.mp hm (by simp [hqk_eval k m, hnot])
  have hsum_eq (k : ℕ) (v : ℕ → FiberSpace.{u, v} E x) :
      (qk k).sum (fun n r ↦ qToC r • v n) = ∑ n ∈ F, qToC (p n k) • v n := by
    rw [Finsupp.sum_of_support_subset (qk k) (hqk_supp k) _ (fun _ _ ↦ by simp [qToC_zero])]
    exact Finset.sum_congr rfl fun n hn ↦ by simp [hqk_eval k n, hn]
  have hlhs : Tendsto (fun k ↦ ‖∑ n ∈ F, qToC (p n k) • col n‖) atTop
      (𝓝 ‖∑ n ∈ F, c n • col n‖) :=
    (tendsto_finsetSum F fun n _ ↦ (hp n).smul_const (col n)).norm
  have hrhs : Tendsto (fun k ↦ C * ‖∑ n ∈ F, qToC (p n k) • fiberBasis.{u, v} E n x‖) atTop
      (𝓝 (C * ‖∑ n ∈ F, c n • fiberBasis.{u, v} E n x‖)) :=
    ((tendsto_finsetSum F fun n _ ↦ (hp n).smul_const (fiberBasis.{u, v} E n x)).norm).const_mul C
  refine le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun k ↦ ?_)
  simpa only [hsum_eq] using hbound (qk k)

private lemma fiberOpOfCols_tendsto {x : X} (col : ℕ → FiberSpace.{u, v} E x)
    (C : ℝ) (hC0 : 0 ≤ C)
    (hbound : ∀ q : ℕ →₀ (ℚ × ℚ),
      ‖q.sum fun n p ↦ qToC p • col n‖ ≤
        C * ‖q.sum fun n p ↦ qToC p • fiberBasis.{u, v} E n x‖)
    (ξ : FiberSpace.{u, v} E x) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ξ.val n • col n) atTop
      (𝓝 (limUnder atTop fun N : ℕ ↦ ∑ n ∈ Finset.range N, ξ.val n • col n)) := by
  have hcauchy : CauchySeq fun N : ℕ ↦ ∑ n ∈ Finset.range N, ξ.val n • col n := by
    have hbase : CauchySeq fun N : ℕ ↦ ∑ n ∈ Finset.range N, ξ.val n • fiberBasis.{u, v} E n x :=
      (hasSum_fiberBasis ξ).tendsto_sum_nat.cauchySeq
    rw [Metric.cauchySeq_iff] at hbase ⊢
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hbase (ε / (C + 1)) (by positivity)
    refine ⟨N₀, fun m hm n hn ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    have hdiff (v : ℕ → FiberSpace.{u, v} E x) :
        (∑ k ∈ Finset.range n, ξ.val k • v k) - (∑ k ∈ Finset.range m, ξ.val k • v k) =
          ∑ k ∈ Finset.Ico m n, ξ.val k • v k := by
      rw [← Finset.sum_range_add_sum_Ico (fun k ↦ ξ.val k • v k) hmn, add_sub_cancel_left]
    rw [dist_eq_norm, norm_sub_rev, hdiff col]
    have hle := fiberOpOfCols_finset_bound col C hbound (Finset.Ico m n) ξ.val
    have hbase' := hN₀ m hm n hn
    rw [dist_eq_norm, norm_sub_rev, hdiff (fun k ↦ fiberBasis.{u, v} E k x)] at hbase'
    calc ‖∑ k ∈ Finset.Ico m n, ξ.val k • col k‖
        ≤ C * ‖∑ k ∈ Finset.Ico m n, ξ.val k • fiberBasis.{u, v} E k x‖ := hle
      _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hbase'.le hC0
      _ < (C + 1) * (ε / (C + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one C) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact tendsto_nhds_limUnder ⟨y, hy⟩

private noncomputable def fiberOpOfCols {x : X} (col : ℕ → FiberSpace.{u, v} E x)
    (C : ℝ) (hC0 : 0 ≤ C)
    (hbound : ∀ q : ℕ →₀ (ℚ × ℚ),
      ‖q.sum fun n p ↦ qToC p • col n‖ ≤
        C * ‖q.sum fun n p ↦ qToC p • fiberBasis.{u, v} E n x‖) :
    FiberSpace.{u, v} E x →L[ℂ] FiberSpace.{u, v} E x :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ limUnder atTop fun N : ℕ ↦ ∑ n ∈ Finset.range N, ξ.val n • col n
      map_add' := fun ξ₁ ξ₂ ↦ by
        have h1 := fiberOpOfCols_tendsto col C hC0 hbound ξ₁
        have h2 := fiberOpOfCols_tendsto col C hC0 hbound ξ₂
        have h12 := fiberOpOfCols_tendsto col C hC0 hbound (ξ₁ + ξ₂)
        have hsum : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (ξ₁ + ξ₂).val n • col n) atTop
            (𝓝 ((limUnder atTop fun N ↦ ∑ n ∈ Finset.range N, ξ₁.val n • col n) +
              (limUnder atTop fun N ↦ ∑ n ∈ Finset.range N, ξ₂.val n • col n))) := by
          refine (h1.add h2).congr fun N ↦ ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun n _ ↦ by
            rw [← add_smul]; rfl
        exact tendsto_nhds_unique h12 hsum
      map_smul' := fun c ξ ↦ by
        have h1 := fiberOpOfCols_tendsto col C hC0 hbound ξ
        have hc := fiberOpOfCols_tendsto col C hC0 hbound (c • ξ)
        have hsm : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (c • ξ).val n • col n) atTop
            (𝓝 (c • limUnder atTop fun N ↦ ∑ n ∈ Finset.range N, ξ.val n • col n)) := by
          refine (h1.const_smul c).congr fun N ↦ ?_
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun n _ ↦ by
            rw [smul_smul]; rfl
        exact tendsto_nhds_unique hc hsm }
    C fun ξ ↦ by
      have hl := (fiberOpOfCols_tendsto col C hC0 hbound ξ).norm
      have hr := ((hasSum_fiberBasis ξ).tendsto_sum_nat.norm).const_mul C
      exact le_of_tendsto_of_tendsto hl hr (Eventually.of_forall fun N ↦
        fiberOpOfCols_finset_bound col C hbound (Finset.range N) ξ.val)

private lemma norm_fiberOpOfCols_le {x : X} (col : ℕ → FiberSpace.{u, v} E x)
    (C : ℝ) (hC0 : 0 ≤ C)
    (hbound : ∀ q : ℕ →₀ (ℚ × ℚ),
      ‖q.sum fun n p ↦ qToC p • col n‖ ≤
        C * ‖q.sum fun n p ↦ qToC p • fiberBasis.{u, v} E n x‖) :
    ‖fiberOpOfCols col C hC0 hbound‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC0 _

private lemma fiberOpOfCols_basis {x : X} (col : ℕ → FiberSpace.{u, v} E x)
    (C : ℝ) (hC0 : 0 ≤ C)
    (hbound : ∀ q : ℕ →₀ (ℚ × ℚ),
      ‖q.sum fun n p ↦ qToC p • col n‖ ≤
        C * ‖q.sum fun n p ↦ qToC p • fiberBasis.{u, v} E n x‖)
    (n : ℕ) :
    fiberOpOfCols col C hC0 hbound (fiberBasis.{u, v} E n x) = col n := by
  by_cases hx : x ∈ E n
  · have hlim := fiberOpOfCols_tendsto col C hC0 hbound (fiberBasis.{u, v} E n x)
    have hconst : Tendsto
        (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (fiberBasis.{u, v} E n x).val k • col k)
        atTop (𝓝 (col n)) := by
      refine tendsto_atTop_of_eventually_const (i₀ := n + 1) fun N hN ↦ ?_
      have hmem : n ∈ Finset.range N := Finset.mem_range.mpr hN
      rw [Finset.sum_eq_single n]
      · simp [hx]
      · intro k _ hkn; simp [hkn]
      · intro hn; exact (hn hmem).elim
    exact tendsto_nhds_unique hlim hconst
  · have hcol0 : col n = 0 := by
      have hb := hbound (Finsupp.single n (1, 0))
      rw [Finsupp.sum_single_index (by simp [qToC_zero]),
        Finsupp.sum_single_index (by simp [qToC_zero]), qToC_one_zero, one_smul, one_smul,
        fiberBasis_eq_zero_of_not_mem hx, norm_zero, mul_zero] at hb
      exact norm_le_zero_iff.mp hb
    rw [fiberBasis_eq_zero_of_not_mem hx, map_zero, hcol0]

end RationalReconstruction

section CommutantCharacterization

variable {X : Type u} [MeasurableSpace X] {ν : Measure X} {E : ℕ → Set X}

private lemma isSquareIntegrableSection_finsupp_sum
    (hE : ∀ n : ℕ, MeasurableSet (E n))
    (s : ℕ → ∀ x : X, FiberSpace.{u, v} E x)
    (hs : ∀ n : ℕ, IsSquareIntegrableSection (fiberBasis.{u, v} E) ν (s n))
    (q : ℕ →₀ (ℚ × ℚ)) :
    IsSquareIntegrableSection (fiberBasis.{u, v} E) ν
      (fun x ↦ q.sum fun n p ↦ qToC p • s n x) := by
  let he := isFundamentalMeasurableSeq_fiberBasis.{u, v} hE
  have hfin (F : Finset ℕ) :
      IsSquareIntegrableSection (fiberBasis.{u, v} E) ν
        (fun x ↦ ∑ n ∈ F, qToC (q n) • s n x) := by
    classical
    induction F using Finset.induction_on with
    | empty =>
      have h0 : (fun _ : X ↦ ∑ n ∈ (∅ : Finset ℕ), qToC (q n) • s n _) =
          (0 : ∀ x : X, FiberSpace.{u, v} E x) := funext fun _ ↦ Finset.sum_empty
      simpa only [Finset.sum_empty] using
        (h0 ▸ isSquareIntegrableSection_zero (fiberBasis.{u, v} E) ν :
          IsSquareIntegrableSection (fiberBasis.{u, v} E) ν
            (fun x ↦ ∑ n ∈ (∅ : Finset ℕ), qToC (q n) • s n x))
    | insert a F ha ih =>
      have hEq : (fun x ↦ ∑ n ∈ insert a F, qToC (q n) • s n x) =
          (fun x ↦ qToC (q a) • s a x) + (fun x ↦ ∑ n ∈ F, qToC (q n) • s n x) :=
        funext fun _ ↦ Finset.sum_insert ha
      rw [hEq]
      exact ((hs a).smul (qToC (q a))).add he ih
  exact hfin q.support

private lemma mk_finsupp_sum
    (hE : ∀ n : ℕ, MeasurableSet (E n))
    (s : ℕ → ∀ x : X, FiberSpace.{u, v} E x)
    (hs : ∀ n : ℕ, IsSquareIntegrableSection (fiberBasis.{u, v} E) ν (s n))
    (q : ℕ →₀ (ℚ × ℚ)) :
    DirectIntegralL2.mk (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν
      (fun x ↦ q.sum fun n p ↦ qToC p • s n x)
      (isSquareIntegrableSection_finsupp_sum hE s hs q) =
      q.sum fun n p ↦ qToC p • DirectIntegralL2.mk (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE)
        ν (s n) (hs n) := by
  let he := isFundamentalMeasurableSeq_fiberBasis.{u, v} hE
  have hfin (F : Finset ℕ)
      (hF : IsSquareIntegrableSection (fiberBasis.{u, v} E) ν
        (fun x ↦ ∑ n ∈ F, qToC (q n) • s n x)) :
      DirectIntegralL2.mk he ν (fun x ↦ ∑ n ∈ F, qToC (q n) • s n x) hF =
        ∑ n ∈ F, qToC (q n) • DirectIntegralL2.mk he ν (s n) (hs n) := by
    classical
    induction F using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, ← DirectIntegralL2.mk_zero he ν, DirectIntegralL2.mk_eq_mk_iff]
      exact Eventually.of_forall fun _ ↦ by simp
    | insert a F ha ih =>
      have hF' : IsSquareIntegrableSection (fiberBasis.{u, v} E) ν
          (fun x ↦ ∑ n ∈ F, qToC (q n) • s n x) := by
        have hEq : (fun x ↦ ∑ n ∈ F, qToC (q n) • s n x) =
            (fun x ↦ ∑ n ∈ insert a F, qToC (q n) • s n x) - (fun x ↦ qToC (q a) • s a x) :=
          funext fun _ ↦ by simp [Finset.sum_insert ha]
        rw [hEq]; exact hF.sub he ((hs a).smul _)
      rw [Finset.sum_insert ha, ← ih hF', DirectIntegralL2.mk_smul, DirectIntegralL2.mk_add,
        DirectIntegralL2.mk_eq_mk_iff]
      exact Eventually.of_forall fun x ↦ Finset.sum_insert ha
  exact hfin q.support (isSquareIntegrableSection_finsupp_sum hE s hs q)

/-- **Commutant of Diagonal Operators**: every bounded linear operator on `DirectIntegralL2`
commuting with all bounded measurable diagonal multiplication operators is a decomposable
operator whose fiber norms are everywhere bounded by `‖T‖`. -/
theorem exists_decomposableOp_of_comm_diagMulOp [IsFiniteMeasure ν]
    (hE : ∀ n : ℕ, MeasurableSet (E n))
    (T : DirectIntegralL2 (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν →L[ℂ]
         DirectIntegralL2 (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν)
    (hcomm : ∀ (φ : X → ℂ) (hφ : Measurable φ)
      (hbd : ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ x ∂ν, ‖φ x‖ ≤ R),
      T.comp (diagMulOp (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν φ hφ hbd) =
        (diagMulOp (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν φ hφ hbd).comp T) :
    ∃ (Tf : ∀ x : X, FiberSpace.{u, v} E x →L[ℂ] FiberSpace.{u, v} E x)
      (hTf : IsBoundedMeasurableOpField (fiberBasis.{u, v} E) ν Tf),
      (∀ x : X, ‖Tf x‖ ≤ ‖T‖) ∧
      T = decomposableOp (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν Tf hTf := by
  classical
  let he := isFundamentalMeasurableSeq_fiberBasis.{u, v} hE
  let en (n : ℕ) : DirectIntegralL2 he ν :=
    DirectIntegralL2.mk he ν (fiberBasis.{u, v} E n) (isSquareIntegrableSection_fiberBasis hE n)
  choose s hs hs_eq using fun n : ℕ ↦ DirectIntegralL2.exists_mk (T (en n))
  let fq (q : ℕ →₀ (ℚ × ℚ)) (x : X) : FiberSpace.{u, v} E x :=
    q.sum fun n p ↦ qToC p • fiberBasis.{u, v} E n x
  let gq (q : ℕ →₀ (ℚ × ℚ)) (x : X) : FiberSpace.{u, v} E x :=
    q.sum fun n p ↦ qToC p • s n x
  have hfq (q : ℕ →₀ (ℚ × ℚ)) : IsSquareIntegrableSection (fiberBasis.{u, v} E) ν (fq q) :=
    isSquareIntegrableSection_finsupp_sum hE (fiberBasis.{u, v} E)
      (isSquareIntegrableSection_fiberBasis hE) q
  have hgq (q : ℕ →₀ (ℚ × ℚ)) : IsSquareIntegrableSection (fiberBasis.{u, v} E) ν (gq q) :=
    isSquareIntegrableSection_finsupp_sum hE s hs q
  have hT_fg (q : ℕ →₀ (ℚ × ℚ)) :
      T (DirectIntegralL2.mk he ν (fq q) (hfq q)) = DirectIntegralL2.mk he ν (gq q) (hgq q) := by
    rw [mk_finsupp_sum hE (fiberBasis.{u, v} E) (isSquareIntegrableSection_fiberBasis hE) q,
      mk_finsupp_sum hE s hs q]
    change T (∑ n ∈ q.support, qToC (q n) • en n) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_smul, hs_eq n]
  let Abad (q : ℕ →₀ (ℚ × ℚ)) : Set X := { x : X | ‖T‖ * ‖fq q x‖ < ‖gq q x‖ }
  have hAbad_meas (q : ℕ →₀ (ℚ × ℚ)) : MeasurableSet (Abad q) :=
    measurableSet_lt (measurable_const.mul (he.measurable_norm (hfq q).1))
      (he.measurable_norm (hgq q).1)
  have hq_ae (q : ℕ →₀ (ℚ × ℚ)) : ∀ᵐ x ∂ν, ‖gq q x‖ ≤ ‖T‖ * ‖fq q x‖ := by
    let φ : X → ℂ := (Abad q).indicator (fun _ ↦ (1 : ℂ))
    have hφ : Measurable φ := measurable_const.indicator (hAbad_meas q)
    have hφbd : ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ x ∂ν, ‖φ x‖ ≤ R :=
      ⟨1, zero_le_one, Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ Abad q <;> simp [φ, hx]⟩
    have hTc := congrArg (· (DirectIntegralL2.mk he ν (fq q) (hfq q))) (hcomm φ hφ hφbd)
    simp only [ContinuousLinearMap.comp_apply, diagMulOp_mk, hT_fg q] at hTc
    have hle_norm : ‖DirectIntegralL2.mk he ν (fun x ↦ φ x • gq q x)
        ((hgq q).smul_bounded he hφ hφbd)‖ ≤
        ‖T‖ * ‖DirectIntegralL2.mk he ν (fun x ↦ φ x • fq q x)
          ((hfq q).smul_bounded he hφ hφbd)‖ := by
      rw [← hTc]; exact T.le_opNorm _
    have hsq_le : ∫ x, ‖φ x • gq q x‖ ^ 2 ∂ν ≤ ‖T‖ ^ 2 * ∫ x, ‖φ x • fq q x‖ ^ 2 ∂ν := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hle_norm 2
      rw [mul_pow, norm_mk, norm_mk,
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq
      exact hsq
    let diff : X → ℝ := fun x ↦ ‖φ x • gq q x‖ ^ 2 - ‖T‖ ^ 2 * ‖φ x • fq q x‖ ^ 2
    have hdiff_int : Integrable diff ν :=
      ((hgq q).smul_bounded he hφ hφbd).2.sub
        (((hfq q).smul_bounded he hφ hφbd).2.const_mul (‖T‖ ^ 2))
    have hdiff_nonneg : ∀ x : X, 0 ≤ diff x := by
      intro x
      by_cases hx : x ∈ Abad q
      · have hlt : ‖T‖ * ‖fq q x‖ < ‖gq q x‖ := hx
        have hsq : (‖T‖ * ‖fq q x‖) ^ 2 ≤ ‖gq q x‖ ^ 2 :=
          (pow_le_pow_left₀ (mul_nonneg (norm_nonneg T) (norm_nonneg _)) hlt.le 2)
        have h1 : φ x = 1 := Set.indicator_of_mem hx _
        simp only [diff, h1, one_smul]
        linarith [mul_pow ‖T‖ ‖fq q x‖ 2]
      · have h0 : φ x = 0 := Set.indicator_of_notMem hx _
        simp [diff, h0]
    have hint_le : ∫ x, diff x ∂ν ≤ 0 := by
      rw [integral_sub ((hgq q).smul_bounded he hφ hφbd).2
        (((hfq q).smul_bounded he hφ hφbd).2.const_mul (‖T‖ ^ 2)), integral_const_mul]
      linarith
    have hint_eq : ∫ x, diff x ∂ν = 0 :=
      le_antisymm hint_le (integral_nonneg hdiff_nonneg)
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hdiff_nonneg)
      hdiff_int).mp hint_eq
    refine hae0.mono fun x hx0 ↦ ?_
    change diff x = 0 at hx0
    by_contra hlt
    push Not at hlt
    have h1 : φ x = 1 := Set.indicator_of_mem hlt _
    have hpos : 0 < diff x := by
      simp only [diff, h1, one_smul]
      have hsq : (‖T‖ * ‖fq q x‖) ^ 2 < ‖gq q x‖ ^ 2 :=
        pow_lt_pow_left₀ hlt (mul_nonneg (norm_nonneg T) (norm_nonneg _)) two_ne_zero
      linarith [mul_pow ‖T‖ ‖fq q x‖ 2]
    linarith
  let B : Set X := ⋂ q : ℕ →₀ (ℚ × ℚ), (Abad q)ᶜ
  have hB_meas : MeasurableSet B := MeasurableSet.iInter fun q ↦ (hAbad_meas q).compl
  have hB_ae : ∀ᵐ x ∂ν, x ∈ B := by
    filter_upwards [ae_all_iff.mpr hq_ae] with x hx
    exact Set.mem_iInter.mpr fun q hbad ↦ not_lt_of_ge (hx q) hbad
  have hB_bound {x : X} (hx : x ∈ B) (q : ℕ →₀ (ℚ × ℚ)) :
      ‖gq q x‖ ≤ ‖T‖ * ‖fq q x‖ :=
    not_lt.mp (Set.mem_iInter.mp hx q)
  let Tf (x : X) : FiberSpace.{u, v} E x →L[ℂ] FiberSpace.{u, v} E x :=
    if hx : x ∈ B then fiberOpOfCols (fun n ↦ s n x) ‖T‖ (norm_nonneg T) (hB_bound hx) else 0
  have hTf_norm (x : X) : ‖Tf x‖ ≤ ‖T‖ := by
    by_cases hx : x ∈ B
    · simp only [Tf, hx, ↓reduceDIte]
      exact norm_fiberOpOfCols_le _ _ (norm_nonneg T) (hB_bound hx)
    · simp only [Tf, hx, ↓reduceDIte, norm_zero, norm_nonneg]
  have hTf_basis {x : X} (hx : x ∈ B) (n : ℕ) : Tf x (fiberBasis.{u, v} E n x) = s n x := by
    simp only [Tf, hx, ↓reduceDIte]
    exact fiberOpOfCols_basis _ _ (norm_nonneg T) (hB_bound hx) n
  have hTf_field : IsBoundedMeasurableOpField (fiberBasis.{u, v} E) ν Tf := by
    refine isBoundedMeasurableOpField_fiberBasis_of_inner (fun m n ↦ ?_)
      ⟨‖T‖, norm_nonneg T, Eventually.of_forall hTf_norm⟩
    have hfun : (fun x : X ↦ ⟪fiberBasis.{u, v} E m x, Tf x (fiberBasis.{u, v} E n x)⟫_ℂ) =
        B.indicator (fun x ↦ (s n x).val m) := by
      ext x
      by_cases hx : x ∈ B
      · rw [hTf_basis hx n, inner_fiberBasis_left, Set.indicator_of_mem hx]
      · simp [Tf, hx]
    rw [hfun]
    exact ((isMeasurableSection_fiberBasis_iff (s n)).mp (hs n).1 m).indicator hB_meas
  refine ⟨Tf, hTf_field, hTf_norm, ?_⟩
  let D : DirectIntegralL2 he ν →L[ℂ] DirectIntegralL2 he ν := T - decomposableOp he ν Tf hTf_field
  have hD_en (n : ℕ) : D (en n) = 0 := by
    change T (en n) - decomposableOp he ν Tf hTf_field (en n) = 0
    rw [sub_eq_zero, hs_eq n, decomposableOp_mk, DirectIntegralL2.mk_eq_mk_iff]
    exact hB_ae.mono fun x hx ↦ (hTf_basis hx n).symm
  have hD_diag (φ : X → ℂ) (hφ : Measurable φ)
      (hbd : ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ x ∂ν, ‖φ x‖ ≤ R) (n : ℕ) :
      D (diagMulOp he ν φ hφ hbd (en n)) = 0 := by
    have hcommD : D.comp (diagMulOp he ν φ hφ hbd) = (diagMulOp he ν φ hφ hbd).comp D := by
      ext a
      have h1 := congrArg (· a) (hcomm φ hφ hbd)
      have h2 := congrArg (· a) (diagMulOp_comm_decomposableOp he ν φ hφ hbd Tf hTf_field)
      simp only [D, ContinuousLinearMap.comp_apply, sub_apply, map_sub] at h1 h2 ⊢
      rw [h1, h2]
    have hEq := congrArg (· (en n)) hcommD
    simp only [ContinuousLinearMap.comp_apply, hD_en n, map_zero] at hEq
    exact hEq
  have hker_closed : IsClosed (LinearMap.ker D.toLinearMap : Set (DirectIntegralL2 he ν)) :=
    (isClosed_singleton (x := (0 : DirectIntegralL2 he ν))).preimage D.continuous
  have : CompleteSpace (DirectIntegralL2 he ν) := instCompleteSpaceDirectIntegralL2Fiber hE ν
  have : CompleteSpace (LinearMap.ker D.toLinearMap) := hker_closed.completeSpace_coe
  have hker_orth : (LinearMap.ker D.toLinearMap)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    obtain ⟨r, hr, rfl⟩ := DirectIntegralL2.exists_mk w
    have hrn (n : ℕ) : ∀ᵐ x ∂ν, (r x).val n = 0 := by
      let φ : X → ℂ := fun x ↦
        if (r x).val n = 0 then 0 else (r x).val n / (‖(r x).val n‖ : ℂ)
      have hr_meas : Measurable fun x : X ↦ (r x).val n :=
        (isMeasurableSection_fiberBasis_iff r).mp hr.1 n
      have hφ_meas : Measurable φ :=
        Measurable.ite (measurableSet_eq_fun hr_meas measurable_const) measurable_const
          (hr_meas.div (Complex.continuous_ofReal.measurable.comp hr_meas.norm))
      have hφ_bd : ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ x ∂ν, ‖φ x‖ ≤ R :=
        ⟨1, zero_le_one, Eventually.of_forall fun x ↦ by
          by_cases hz : (r x).val n = 0
          · simp [φ, hz]
          · simp only [φ, hz, ↓reduceIte, norm_div, Complex.norm_real,
              Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hz), le_rfl]⟩
      have hmem : diagMulOp he ν φ hφ_meas hφ_bd (en n) ∈ LinearMap.ker D.toLinearMap :=
        hD_diag φ hφ_meas hφ_bd n
      have hinner0 : ⟪DirectIntegralL2.mk he ν r hr,
          diagMulOp he ν φ hφ_meas hφ_bd (en n)⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal' _ _).mp hw _ hmem
      rw [diagMulOp_mk, inner_mk_mk] at hinner0
      have hpt (x : X) :
          ⟪r x, φ x • fiberBasis.{u, v} E n x⟫_ℂ = (‖(r x).val n‖ : ℂ) := by
        rw [inner_smul_right, inner_fiberBasis_right]
        by_cases hz : (r x).val n = 0
        · simp [φ, hz]
        · have hne : (‖(r x).val n‖ : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
          simp only [φ, hz, ↓reduceIte]
          rw [div_mul_eq_mul_div, Complex.mul_conj', ← Complex.ofReal_pow, sq,
            Complex.ofReal_mul, mul_div_cancel_right₀ _ hne]
      have hre0 : ∫ x, ‖(r x).val n‖ ∂ν = 0 := by
        have hEq : ∫ x, ⟪r x, φ x • fiberBasis.{u, v} E n x⟫_ℂ ∂ν =
            ((∫ x, ‖(r x).val n‖ ∂ν : ℝ) : ℂ) := by
          simp_rw [hpt]
          exact integral_complex_ofReal
        rw [hEq] at hinner0
        exact Complex.ofReal_eq_zero.mp hinner0
      have hint_norm : Integrable (fun x : X ↦ ‖(r x).val n‖) ν := by
        refine ((integrable_const (1 : ℝ)).add hr.2).mono' hr_meas.norm.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        have hcoord : ‖(r x).val n‖ ≤ ‖r x‖ := by
          rw [← inner_fiberBasis_left]
          calc ‖⟪fiberBasis.{u, v} E n x, r x⟫_ℂ‖
              ≤ ‖fiberBasis.{u, v} E n x‖ * ‖r x‖ := norm_inner_le_norm _ _
            _ ≤ 1 * ‖r x‖ := mul_le_mul_of_nonneg_right
                (by rw [norm_fiberBasis]; by_cases hx : x ∈ E n <;> simp [hx]) (norm_nonneg _)
            _ = ‖r x‖ := one_mul _
        change ‖(r x).val n‖ ≤ 1 + ‖r x‖ ^ 2
        nlinarith [sq_nonneg (‖r x‖ - 1)]
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
        hint_norm).mp hre0
      exact hae0.mono fun x hx ↦ norm_eq_zero.mp hx
    rw [← DirectIntegralL2.mk_zero he ν, DirectIntegralL2.mk_eq_mk_iff]
    filter_upwards [ae_all_iff.mpr hrn] with x hx
    exact FiberSpace.ext (lp.ext (funext fun n ↦ by simpa using hx n))
  have hker_top : LinearMap.ker D.toLinearMap = ⊤ :=
    (Submodule.orthogonal_eq_bot_iff).mp hker_orth
  ext a
  have ha : D a = 0 := by
    have hmem : a ∈ LinearMap.ker D.toLinearMap := hker_top ▸ Submodule.mem_top
    exact hmem
  exact sub_eq_zero.mp ha

private noncomputable def rankOneField (E : ℕ → Set X) (m n : ℕ) (x : X) :
    FiberSpace.{u, v} E x →L[ℂ] FiberSpace.{u, v} E x :=
  (innerSL ℂ (fiberBasis.{u, v} E n x)).smulRight (fiberBasis.{u, v} E m x)

omit [MeasurableSpace X] in
private lemma rankOneField_apply (E : ℕ → Set X) (m n : ℕ) (x : X) (ξ : FiberSpace.{u, v} E x) :
    rankOneField E m n x ξ = ξ.val n • fiberBasis.{u, v} E m x := by
  simp [rankOneField]

private lemma isBoundedMeasurableOpField_rankOneField (hE : ∀ n : ℕ, MeasurableSet (E n))
    (ν : Measure X) (m n : ℕ) :
    IsBoundedMeasurableOpField (fiberBasis.{u, v} E) ν (rankOneField.{u, v} E m n) := by
  refine isBoundedMeasurableOpField_fiberBasis_of_inner (fun k j ↦ ?_)
    ⟨1, zero_le_one, Eventually.of_forall fun x ↦ ?_⟩
  · have hfun : (fun x : X ↦ ⟪fiberBasis.{u, v} E k x,
        rankOneField.{u, v} E m n x (fiberBasis.{u, v} E j x)⟫_ℂ) =
        (E m ∩ E n).indicator (fun _ ↦ if k = m ∧ j = n then (1 : ℂ) else 0) := by
      ext x
      rw [rankOneField_apply, inner_smul_right, inner_fiberBasis_left, fiberBasis_val_apply,
        fiberBasis_val_apply]
      by_cases hxm : x ∈ E m <;> by_cases hxn : x ∈ E n <;>
        by_cases hkm : k = m <;> by_cases hjn : j = n <;>
        simp [hxm, hxn, hkm, hjn, Ne.symm]
    rw [hfun]
    exact measurable_const.indicator ((hE m).inter (hE n))
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ ?_
    rw [rankOneField_apply, norm_smul, one_mul]
    have h1 : ‖fiberBasis.{u, v} E m x‖ ≤ 1 := by
      rw [norm_fiberBasis]; by_cases hx : x ∈ E m <;> simp [hx]
    have h2 : ‖ξ.val n‖ ≤ ‖ξ‖ := by
      rw [← inner_fiberBasis_left]
      calc ‖⟪fiberBasis.{u, v} E n x, ξ⟫_ℂ‖
          ≤ ‖fiberBasis.{u, v} E n x‖ * ‖ξ‖ := norm_inner_le_norm _ _
        _ ≤ 1 * ‖ξ‖ := mul_le_mul_of_nonneg_right
            (by rw [norm_fiberBasis]; by_cases hx : x ∈ E n <;> simp [hx]) (norm_nonneg _)
        _ = ‖ξ‖ := one_mul _
    calc ‖ξ.val n‖ * ‖fiberBasis.{u, v} E m x‖ ≤ ‖ξ.val n‖ * 1 :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = ‖ξ.val n‖ := mul_one _
      _ ≤ ‖ξ‖ := h2

/-- **Commutant of Decomposable Operators**: every bounded linear operator on `DirectIntegralL2`
commuting with all decomposable operators is a bounded measurable diagonal multiplication
operator. -/
theorem exists_diagMulOp_of_comm_decomposableOp [IsFiniteMeasure ν]
    (hE : ∀ n : ℕ, MeasurableSet (E n))
    (T : DirectIntegralL2 (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν →L[ℂ]
         DirectIntegralL2 (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν)
    (hcomm : ∀ (S : ∀ x : X, FiberSpace.{u, v} E x →L[ℂ] FiberSpace.{u, v} E x)
      (hS : IsBoundedMeasurableOpField (fiberBasis.{u, v} E) ν S),
      T.comp (decomposableOp (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν S hS) =
        (decomposableOp (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν S hS).comp T) :
    ∃ (φ : X → ℂ) (hφ : Measurable φ) (hbd : ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ x ∂ν, ‖φ x‖ ≤ R),
      T = diagMulOp (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν φ hφ hbd := by
  classical
  let he := isFundamentalMeasurableSeq_fiberBasis.{u, v} hE
  obtain ⟨Tf, hTf, hTf_norm, hT_eq⟩ := exists_decomposableOp_of_comm_diagMulOp hE T
    fun φ hφ hbd ↦ hcomm (diagMulField φ)
      (isBoundedMeasurableOpField_diagMulField (fiberBasis.{u, v} E) ν hφ hbd)
  have hcomm_rk (m n : ℕ) : ∀ᵐ x ∂ν,
      (Tf x).comp (rankOneField.{u, v} E m n x) = (rankOneField.{u, v} E m n x).comp (Tf x) := by
    have hRk := isBoundedMeasurableOpField_rankOneField hE ν m n
    have hc := hcomm (rankOneField.{u, v} E m n) hRk
    rw [hT_eq, ← decomposableOp_comp he ν Tf _ hTf hRk (hST := hTf.comp hRk),
      ← decomposableOp_comp he ν _ Tf hRk hTf (hST := hRk.comp hTf)] at hc
    exact ae_eq_of_decomposableOp_eq hE (hTf.comp hRk) (hRk.comp hTf) hc
  have hcomm_all : ∀ᵐ x ∂ν, ∀ m n : ℕ,
      (Tf x).comp (rankOneField.{u, v} E m n x) = (rankOneField.{u, v} E m n x).comp (Tf x) :=
    ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun n ↦ hcomm_rk m n
  let F (n : ℕ) : Set X := E n ∩ ⋂ k < n, (E k)ᶜ
  have hF_meas (n : ℕ) : MeasurableSet (F n) :=
    (hE n).inter (MeasurableSet.biInter (Set.to_countable _) fun k _ ↦ (hE k).compl)
  have hF_disj {m n : ℕ} (hmn : m ≠ n) (x : X) (hm : x ∈ F m) (hn : x ∈ F n) : False := by
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact (Set.mem_iInter₂.mp hn.2 m hlt) hm.1
    · exact (Set.mem_iInter₂.mp hm.2 n hgt) hn.1
  let diagEntry (n : ℕ) (x : X) : ℂ := (Tf x (fiberBasis.{u, v} E n x)).val n
  have hdiag_meas (n : ℕ) : Measurable (diagEntry n) :=
    (isMeasurableSection_fiberBasis_iff _).mp
      (hTf.1 (fiberBasis.{u, v} E n) (isSquareIntegrableSection_fiberBasis (ν := ν) hE n).1) n
  let φ : X → ℂ := fun x ↦
    if h : ∃ n : ℕ, x ∈ E n then diagEntry (Nat.find h) x else 0
  have hφ_lim (x : X) : Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (F n).indicator (diagEntry n) x) atTop (𝓝 (φ x)) := by
    by_cases h : ∃ n : ℕ, x ∈ E n
    · let n₀ := Nat.find h
      have hn₀_mem : x ∈ F n₀ :=
        ⟨Nat.find_spec h, Set.mem_iInter₂.mpr fun k hk ↦ Nat.find_min h hk⟩
      refine tendsto_atTop_of_eventually_const (i₀ := n₀ + 1) fun N hN ↦ ?_
      have hEq : φ x = diagEntry n₀ x := by simp [φ, h, n₀]
      rw [hEq, Finset.sum_eq_single n₀]
      · exact Set.indicator_of_mem hn₀_mem _
      · intro k _ hkn
        exact Set.indicator_of_notMem (fun hk ↦ hF_disj hkn x hk hn₀_mem) _
      · intro hn; exact (hn (Finset.mem_range.mpr hN)).elim
    · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ ↦ ?_
      have hEq : φ x = 0 := by simp [φ, h]
      rw [hEq]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      exact Set.indicator_of_notMem (s := F k) (fun hk ↦ h ⟨k, hk.1⟩) _
  have hφ_meas : Measurable φ :=
    measurable_of_tendsto_metrizable
      (fun N ↦ Finset.measurable_sum (Finset.range N) fun n _ ↦
        (hdiag_meas n).indicator (hF_meas n))
      (tendsto_pi_nhds.mpr hφ_lim)
  have hφ_bd : ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ x ∂ν, ‖φ x‖ ≤ R := by
    refine ⟨‖T‖, norm_nonneg T, Eventually.of_forall fun x ↦ ?_⟩
    by_cases h : ∃ n : ℕ, x ∈ E n
    · let n₀ := Nat.find h
      simp only [φ, h, ↓reduceDIte, diagEntry]
      rw [← inner_fiberBasis_left]
      have h1 : ‖fiberBasis.{u, v} E n₀ x‖ ≤ 1 := by
        rw [norm_fiberBasis]; by_cases hx : x ∈ E n₀ <;> simp [hx]
      calc ‖⟪fiberBasis.{u, v} E n₀ x, Tf x (fiberBasis.{u, v} E n₀ x)⟫_ℂ‖
          ≤ ‖fiberBasis.{u, v} E n₀ x‖ * ‖Tf x (fiberBasis.{u, v} E n₀ x)‖ :=
            norm_inner_le_norm _ _
        _ ≤ 1 * (‖Tf x‖ * ‖fiberBasis.{u, v} E n₀ x‖) :=
            mul_le_mul h1 ((Tf x).le_opNorm _) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (‖T‖ * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hTf_norm x) h1 (norm_nonneg _) (norm_nonneg T)) zero_le_one
        _ = ‖T‖ := by ring
    · simp only [φ, h, ↓reduceDIte, norm_zero, norm_nonneg]
  refine ⟨φ, hφ_meas, hφ_bd, ?_⟩
  rw [hT_eq]
  ext a
  obtain ⟨s, hs, rfl⟩ := DirectIntegralL2.exists_mk a
  rw [decomposableOp_mk, diagMulOp_mk, DirectIntegralL2.mk_eq_mk_iff]
  filter_upwards [hcomm_all] with x hx
  suffices hOp : Tf x = diagMulField φ x by rw [hOp, diagMulField_apply]
  refine clm_eq_of_eq_fiberBasis fun m ↦ ?_
  by_cases h : ∃ n : ℕ, x ∈ E n
  · let n₀ := Nat.find h
    have hn₀ : x ∈ E n₀ := Nat.find_spec h
    have hap := congrArg (· (fiberBasis.{u, v} E n₀ x)) (hx m n₀)
    simp only [ContinuousLinearMap.comp_apply, rankOneField_apply, fiberBasis_val_apply, hn₀,
      and_self, ↓reduceIte, one_smul] at hap
    rw [hap, diagMulField_apply]
    simp [φ, h, n₀, diagEntry]
  · have hnotm : x ∉ E m := fun hm ↦ h ⟨m, hm⟩
    rw [fiberBasis_eq_zero_of_not_mem hnotm, map_zero, map_zero]

end CommutantCharacterization

section BicommutantBridge

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {X : Type u} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
  {E : ℕ → Set X}

/-- Every operator in the commutant of a spectral-diagonalized abelian von Neumann algebra $A$
disintegrates into a bounded measurable operator field bounded fiberwise by `‖S‖`. -/
theorem exists_decomposableOp_of_mem_commutant (hE : ∀ n : ℕ, MeasurableSet (E n))
    {A : VonNeumannAlgebra V}
    (U : V ≃ₗᵢ[ℂ] DirectIntegralL2 (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν)
    (hdiag_mem : ∀ (φ : X → ℂ) (hφ : Measurable φ)
      (hbd : ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ x ∂ν, ‖φ x‖ ≤ R),
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        diagMulOp (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν φ hφ hbd ∘L
        U.toContinuousLinearEquiv.toContinuousLinearMap ∈ A)
    {S : V →L[ℂ] V} (hS : S ∈ A.commutant) :
    ∃ (Tf : ∀ x : X, FiberSpace.{u, v} E x →L[ℂ] FiberSpace.{u, v} E x)
      (hTf : IsBoundedMeasurableOpField (fiberBasis.{u, v} E) ν Tf),
      (∀ x : X, ‖Tf x‖ ≤ ‖S‖) ∧
      ∀ v : V, U (S v) =
        decomposableOp (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν Tf hTf (U v) := by
  let he := isFundamentalMeasurableSeq_fiberBasis.{u, v} hE
  let uCLM : V →L[ℂ] DirectIntegralL2 he ν := U.toContinuousLinearEquiv.toContinuousLinearMap
  let uSymm : DirectIntegralL2 he ν →L[ℂ] V := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let T : DirectIntegralL2 he ν →L[ℂ] DirectIntegralL2 he ν := uCLM ∘L S ∘L uSymm
  have hT_norm : ‖T‖ ≤ ‖S‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun a ↦ ?_
    change ‖U (S (U.symm a))‖ ≤ ‖S‖ * ‖a‖
    rw [U.norm_map]
    simpa only [U.symm.norm_map] using S.le_opNorm (U.symm a)
  have hT_comm : ∀ (φ : X → ℂ) (hφ : Measurable φ)
      (hbd : ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ x ∂ν, ‖φ x‖ ≤ R),
      T.comp (diagMulOp he ν φ hφ hbd) = (diagMulOp he ν φ hφ hbd).comp T := by
    intro φ hφ hbd
    have hmemA := hdiag_mem φ hφ hbd
    have hcommSA : (uSymm ∘L diagMulOp he ν φ hφ hbd ∘L uCLM) * S =
        S * (uSymm ∘L diagMulOp he ν φ hφ hbd ∘L uCLM) :=
      (VonNeumannAlgebra.mem_commutant_iff.mp hS) _ hmemA
    ext a
    have hap := congrArg (fun L : V →L[ℂ] V ↦ U (L (U.symm a))) hcommSA
    simpa [T, uCLM, uSymm, ContinuousLinearMap.mul_def] using hap.symm
  obtain ⟨Tf, hTf, hTf_norm, hT_eq⟩ := exists_decomposableOp_of_comm_diagMulOp hE T hT_comm
  refine ⟨Tf, hTf, fun x ↦ (hTf_norm x).trans hT_norm, fun v ↦ ?_⟩
  have hv := congrArg (· (U v)) hT_eq
  simpa [T, uCLM, uSymm] using hv

omit [IsFiniteMeasure ν] in
/-- Conjugating any decomposable operator by $U$ yields an element of $A'$. -/
theorem decomposableOp_mem_commutant (hE : ∀ n : ℕ, MeasurableSet (E n))
    {A : VonNeumannAlgebra V}
    (U : V ≃ₗᵢ[ℂ] DirectIntegralL2 (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν)
    {C : StarSubalgebra ℂ (V →L[ℂ] V)} (hC_adjoin : VonNeumannAlgebra.adjoin (C : Set _) = A)
    (hC_diag : ∀ a ∈ C, ∃ (φ : X → ℂ) (hφ : Measurable φ)
      (hbd : ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ x ∂ν, ‖φ x‖ ≤ R),
      ∀ v : V, U (a v) =
        diagMulOp (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν φ hφ hbd (U v))
    (Tf : ∀ x : X, FiberSpace.{u, v} E x →L[ℂ] FiberSpace.{u, v} E x)
    (hTf : IsBoundedMeasurableOpField (fiberBasis.{u, v} E) ν Tf) :
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      decomposableOp (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν Tf hTf ∘L
      U.toContinuousLinearEquiv.toContinuousLinearMap ∈ A.commutant := by
  let he := isFundamentalMeasurableSeq_fiberBasis.{u, v} hE
  rw [← hC_adjoin, ← SetLike.mem_coe, VonNeumannAlgebra.coe_commutant_adjoin]
  have hstarC : star (C : Set (V →L[ℂ] V)) ⊆ (C : Set (V →L[ℂ] V)) := fun _ hx ↦ by
    have : star (star _) ∈ C := star_mem hx
    simpa using this
  rw [Set.union_eq_left.mpr hstarC, Set.mem_centralizer_iff]
  intro a ha
  obtain ⟨φ, hφ, hbd, ha_diag⟩ := hC_diag a ha
  ext v
  apply U.injective
  have hc := congrArg (· (U v)) (diagMulOp_comm_decomposableOp he ν φ hφ hbd Tf hTf)
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.apply_symm_apply] at hc ⊢
  rw [ha_diag, ha_diag, LinearIsometryEquiv.apply_symm_apply, hc]

/-- Every element of a spectral-diagonalized abelian von Neumann algebra $A$ acts as a bounded
measurable diagonal multiplication operator. -/
theorem exists_diagMulOp_of_mem_algebra (hE : ∀ n : ℕ, MeasurableSet (E n))
    {A : VonNeumannAlgebra V}
    (U : V ≃ₗᵢ[ℂ] DirectIntegralL2 (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν)
    {C : StarSubalgebra ℂ (V →L[ℂ] V)} (hC_adjoin : VonNeumannAlgebra.adjoin (C : Set _) = A)
    (hC_diag : ∀ a ∈ C, ∃ (φ : X → ℂ) (hφ : Measurable φ)
      (hbd : ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ x ∂ν, ‖φ x‖ ≤ R),
      ∀ v : V, U (a v) =
        diagMulOp (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν φ hφ hbd (U v))
    {S : V →L[ℂ] V} (hS : S ∈ A) :
    ∃ (φ : X → ℂ) (hφ : Measurable φ) (hbd : ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ x ∂ν, ‖φ x‖ ≤ R),
      ∀ v : V, U (S v) =
        diagMulOp (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν φ hφ hbd (U v) := by
  let he := isFundamentalMeasurableSeq_fiberBasis.{u, v} hE
  let uCLM : V →L[ℂ] DirectIntegralL2 he ν := U.toContinuousLinearEquiv.toContinuousLinearMap
  let uSymm : DirectIntegralL2 he ν →L[ℂ] V := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let T : DirectIntegralL2 he ν →L[ℂ] DirectIntegralL2 he ν := uCLM ∘L S ∘L uSymm
  have hS_bi : S ∈ A.commutant.commutant := by rwa [VonNeumannAlgebra.commutant_commutant]
  have hT_comm : ∀ (Tf : ∀ x : X, FiberSpace.{u, v} E x →L[ℂ] FiberSpace.{u, v} E x)
      (hTf : IsBoundedMeasurableOpField (fiberBasis.{u, v} E) ν Tf),
      T.comp (decomposableOp he ν Tf hTf) = (decomposableOp he ν Tf hTf).comp T := by
    intro Tf hTf
    have hmem := decomposableOp_mem_commutant hE U hC_adjoin hC_diag Tf hTf
    have hcomm := (VonNeumannAlgebra.mem_commutant_iff.mp hS_bi) _ hmem
    ext a
    have hap := congrArg (fun L : V →L[ℂ] V ↦ U (L (U.symm a))) hcomm
    simpa [T, uCLM, uSymm, ContinuousLinearMap.mul_def] using hap.symm
  obtain ⟨φ, hφ, hbd, hT_eq⟩ := exists_diagMulOp_of_comm_decomposableOp hE T hT_comm
  refine ⟨φ, hφ, hbd, fun v ↦ ?_⟩
  have hv := congrArg (· (U v)) hT_eq
  simpa [T, uCLM, uSymm] using hv

end BicommutantBridge

section IrreducibilitySelection

variable {G : Type u} [Group G] [TopologicalSpace G] [SeparableSpace G]
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

private lemma norm_sq_finsupp_fiberBasis {X : Type u} {E : ℕ → Set X} {x : X}
    (q : ℕ →₀ (ℚ × ℚ)) :
    ‖q.sum fun j c ↦ qToC c • fiberBasis.{u, v} E j x‖ ^ 2 =
      q.sum fun j c ↦ (E j).indicator (fun _ ↦ ‖qToC c‖ ^ 2) x := by
  let u : FiberSpace.{u, v} E x := q.sum fun j c ↦ qToC c • fiberBasis.{u, v} E j x
  have hu_val (j : ℕ) : u.val j = (E j).indicator (fun _ ↦ qToC (q j)) x := by
    change (∑ k ∈ q.support, qToC (q k) • fiberBasis.{u, v} E k x).val j = _
    rw [fiberSpace_val_finset_sum]
    by_cases hj : j ∈ q.support
    · rw [Finset.sum_eq_single j]
      · by_cases hx : x ∈ E j <;> simp [FiberSpace.val_smul, hx]
      · intro k _ hkj
        simp [FiberSpace.val_smul, Ne.symm hkj]
      · intro h; exact (h hj).elim
    · have hqj : q j = 0 := Finsupp.notMem_support_iff.mp hj
      have hsum0 : ∑ k ∈ q.support, (qToC (q k) • fiberBasis.{u, v} E k x).val j = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hkj : k ≠ j := fun h ↦ hj (h ▸ hk)
          simp [FiberSpace.val_smul, Ne.symm hkj]
      rw [hsum0, hqj]
      by_cases hx : x ∈ E j <;> simp [hx, qToC_zero]
  have hsum := hasSum_norm_sq_fiberSpace u
  have hfin : ∑ j ∈ q.support, ‖u.val j‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← hsum.tsum_eq]
    refine (tsum_eq_sum fun j hj ↦ ?_).symm
    have hqj : q j = 0 := Finsupp.notMem_support_iff.mp hj
    rw [hu_val j, hqj]
    by_cases hx : x ∈ E j <;> simp [hx, qToC_zero]
  rw [← hfin]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hu_val j]
  by_cases hx : x ∈ E j <;> simp [hx]

/-- **Almost-Everywhere Fiber Irreducibility via Measurable Selection**: if an abelian von Neumann
algebra $A \subseteq \pi(G)'$ satisfies $A' \cap \pi(G)' = A$ and is diagonalized on a Polish
standard Borel coordinate direct integral $\int_X^\oplus H(x)\,d\nu(x)$ disintegrating $\pi$ into
strongly continuous unitary fiber representations $\rho_x$, then $\rho_x$ is irreducible unitary
for $\nu$-almost every $x \in X$. -/
theorem ae_irreducible_of_maximal_abelian
    {π : ContRepresentation ℂ G V} (hπ : π.IsUnitary)
    {A : VonNeumannAlgebra V}
    (hA_max : A.commutant ⊓
      (VonNeumannAlgebra.adjoin (Set.range fun g : G ↦ (π g : V →L[ℂ] V))).commutant = A)
    {X : Type u} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} [IsFiniteMeasure ν]
    {E : ℕ → Set X} (hE : ∀ n : ℕ, MeasurableSet (E n))
    (U : V ≃ₗᵢ[ℂ] DirectIntegralL2 (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν)
    (hE_ae : ∀ᵐ x ∂ν, ∃ n : ℕ, x ∈ E n)
    (C : StarSubalgebra ℂ (V →L[ℂ] V)) (hC_adjoin : VonNeumannAlgebra.adjoin (C : Set _) = A)
    (hC_diag : ∀ a ∈ C, ∃ (φ : X → ℂ) (hφ : Measurable φ)
      (hbd : ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ x ∂ν, ‖φ x‖ ≤ R),
      ∀ v : V, U (a v) =
        diagMulOp (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν φ hφ hbd (U v))
    (ρ : ∀ x : X, ContRepresentation ℂ G (FiberSpace.{u, v} E x))
    (hρ_unit : ∀ x : X, (ρ x).IsUnitary)
    (hρ_cont : ∀ (x : X) (ξ : FiberSpace.{u, v} E x), Continuous fun g : G ↦ ρ x g ξ)
    (hρ_bd : ∀ g : G, IsBoundedMeasurableOpField (fiberBasis.{u, v} E) ν (fun x ↦ ρ x g))
    (hU_inter : ∀ (g : G) (v : V),
      U (π g v) = decomposableOp (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν
        (fun x ↦ ρ x g) (hρ_bd g) (U v)) :
    ∀ᵐ x ∂ν, Nontrivial (FiberSpace.{u, v} E x) ∧ (ρ x).IsUnitary ∧
      ∀ T : FiberSpace.{u, v} E x →L[ℂ] FiberSpace.{u, v} E x,
        (∀ g : G, T ∘L ρ x g = ρ x g ∘L T) →
        ∃ c : ℂ, T = c • ContinuousLinearMap.id ℂ (FiberSpace.{u, v} E x) := by
  classical
  let he := isFundamentalMeasurableSeq_fiberBasis.{u, v} hE
  have : Nonempty G := ⟨1⟩
  obtain ⟨gseq, hgseq⟩ := TopologicalSpace.exists_dense_seq G
  let ρMat (k i j : ℕ) (x : X) : ℂ := (ρ x (gseq k) (fiberBasis.{u, v} E j x)).val i
  have hρMat_meas (k i j : ℕ) : Measurable (ρMat k i j) :=
    (isMeasurableSection_fiberBasis_iff _).mp
      ((hρ_bd (gseq k)).1 (fiberBasis.{u, v} E j)
        (isSquareIntegrableSection_fiberBasis (ν := ν) hE j).1) i
  let Y := ℕ × ℕ → ℂ
  let R1 : Set (X × Y) :=
    ⋂ i : ℕ, ⋂ j : ℕ, (Prod.fst ⁻¹' (E i ∩ E j)) ∪ { p : X × Y | p.2 (i, j) = 0 }
  let R2 : Set (X × Y) :=
    ⋂ q : ℕ →₀ (ℚ × ℚ), ⋂ K : ℕ,
      { p : X × Y |
        ∑ i ∈ Finset.range K, ‖q.sum fun j c ↦ p.2 (i, j) * qToC c‖ ^ 2 ≤
          q.sum fun j c ↦ (E j).indicator (fun _ ↦ ‖qToC c‖ ^ 2) p.1 }
  let R3 : Set (X × Y) :=
    ⋂ k : ℕ, ⋂ i : ℕ, ⋂ j : ℕ, ⋂ m : ℕ, ⋃ N₀ : ℕ, ⋂ N : ℕ, ⋂ _ : N₀ ≤ N,
      { p : X × Y |
        ‖(∑ l ∈ Finset.range N, p.2 (i, l) * ρMat k l j p.1) -
          (∑ l ∈ Finset.range N, ρMat k i l p.1 * p.2 (l, j))‖ ≤ 1 / (m + 1 : ℝ) }
  let R4 : Set (X × Y) :=
    (⋃ i : ℕ, ⋃ j : ℕ, ⋃ _ : i ≠ j, { p : X × Y | p.2 (i, j) ≠ 0 }) ∪
    (⋃ i : ℕ, ⋃ j : ℕ, (Prod.fst ⁻¹' (E i ∩ E j)) ∩ { p : X × Y | p.2 (i, i) ≠ p.2 (j, j) })
  let R : Set (X × Y) := R1 ∩ R2 ∩ R3 ∩ R4
  have heval (a b : ℕ) : Measurable fun p : X × Y ↦ p.2 (a, b) :=
    (measurable_pi_apply (a, b)).comp measurable_snd
  have hR1_meas : MeasurableSet R1 :=
    MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      (((hE i).inter (hE j)).preimage measurable_fst).union
        (measurableSet_eq_fun (heval i j) measurable_const)
  have hR2_meas : MeasurableSet R2 := by
    refine MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun K ↦ ?_
    refine measurableSet_le ?_ ?_
    · refine Finset.measurable_sum (Finset.range K) fun i _ ↦ ?_
      have hlin : Measurable fun p : X × Y ↦ ∑ j ∈ q.support, p.2 (i, j) * qToC (q j) :=
        Finset.measurable_sum q.support fun j _ ↦ (heval i j).mul measurable_const
      exact hlin.norm.pow_const 2
    · change Measurable fun p : X × Y ↦
        ∑ j ∈ q.support, (E j).indicator (fun _ ↦ ‖qToC (q j)‖ ^ 2) p.1
      refine Finset.measurable_sum q.support fun j _ ↦ ?_
      exact (measurable_const.indicator (hE j)).comp measurable_fst
  have hR3_meas : MeasurableSet R3 := by
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun i ↦
      MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun m ↦
      MeasurableSet.iUnion fun N₀ ↦ MeasurableSet.iInter fun N ↦ MeasurableSet.iInter fun _ ↦ ?_
    refine measurableSet_le ?_ measurable_const
    have h1 : Measurable fun p : X × Y ↦ ∑ l ∈ Finset.range N, p.2 (i, l) * ρMat k l j p.1 :=
      Finset.measurable_sum (Finset.range N) fun l _ ↦
        (heval i l).mul ((hρMat_meas k l j).comp measurable_fst)
    have h2 : Measurable fun p : X × Y ↦ ∑ l ∈ Finset.range N, ρMat k i l p.1 * p.2 (l, j) :=
      Finset.measurable_sum (Finset.range N) fun l _ ↦
        ((hρMat_meas k i l).comp measurable_fst).mul (heval l j)
    exact (h1.sub h2).norm
  have hR4_meas : MeasurableSet R4 := by
    refine MeasurableSet.union ?_ ?_
    · exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦
        MeasurableSet.iUnion fun _ ↦ (measurableSet_eq_fun (heval i j) measurable_const).compl
    · exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦
        (((hE i).inter (hE j)).preimage measurable_fst).inter
          (measurableSet_eq_fun (heval i i) (heval j j)).compl
  have hR_meas : MeasurableSet R := ((hR1_meas.inter hR2_meas).inter hR3_meas).inter hR4_meas
  have hR_an : AnalyticSet R := hR_meas.analyticSet
  have hmat_to_op : ∀ {x : X} {M : Y}, (x, M) ∈ R →
      ∃ T : FiberSpace.{u, v} E x →L[ℂ] FiberSpace.{u, v} E x,
        ‖T‖ ≤ 1 ∧ (∀ i j : ℕ, ⟪fiberBasis.{u, v} E i x, T (fiberBasis.{u, v} E j x)⟫_ℂ = M (i, j)) ∧
        (∀ g : G, T ∘L ρ x g = ρ x g ∘L T) ∧
        (∀ c : ℂ, T ≠ c • ContinuousLinearMap.id ℂ (FiberSpace.{u, v} E x)) := by
    intro x M hRmem
    have h1 : (x, M) ∈ R1 := hRmem.1.1.1
    have h2 : (x, M) ∈ R2 := hRmem.1.1.2
    have h3 : (x, M) ∈ R3 := hRmem.1.2
    have h4 : (x, M) ∈ R4 := hRmem.2
    have h1_zero (i j : ℕ) (hnot : x ∉ E i ∨ x ∉ E j) : M (i, j) = 0 := by
      have hm := Set.mem_iInter.mp (Set.mem_iInter.mp h1 i) j
      rcases hm with hmem | hzero
      · exact (hnot.elim (fun hi ↦ hi hmem.1) (fun hj ↦ hj hmem.2)).elim
      · exact hzero
    have hcol_mem (j : ℕ) : Memℓp (fun i : ℕ ↦ M (i, j)) 2 := by
      rw [memℓp_gen_iff (by norm_num)]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      refine summable_of_sum_range_le (c := 1) (fun _ ↦ sq_nonneg _) fun K ↦ ?_
      have hK := Set.mem_iInter.mp (Set.mem_iInter.mp h2 (Finsupp.single j (1, 0))) K
      change ∑ i ∈ Finset.range K,
          ‖(Finsupp.single j (1, 0)).sum fun l c ↦ M (i, l) * qToC c‖ ^ 2 ≤
          (Finsupp.single j (1, 0)).sum fun l c ↦ (E l).indicator (fun _ ↦ ‖qToC c‖ ^ 2) x at hK
      have hlhs : ∑ i ∈ Finset.range K,
          ‖(Finsupp.single j (1, 0)).sum fun l c ↦ M (i, l) * qToC c‖ ^ 2 =
          ∑ i ∈ Finset.range K, ‖M (i, j)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finsupp.sum_single_index (by simp [qToC_zero]), qToC_one_zero, mul_one]
      have hrhs : ((Finsupp.single j (1, 0)).sum fun l c ↦
            (E l).indicator (fun _ ↦ ‖qToC c‖ ^ 2) x) ≤ 1 := by
        rw [Finsupp.sum_single_index (by simp [qToC_zero]), qToC_one_zero, norm_one, one_pow]
        by_cases hx : x ∈ E j <;> simp [hx]
      rw [hlhs] at hK
      exact hK.trans hrhs
    let col (j : ℕ) : FiberSpace.{u, v} E x :=
      FiberSpace.ofLp ⟨fun i ↦ M (i, j), hcol_mem j⟩ fun i hi ↦ h1_zero i j (Or.inl hi)
    have hcol_bound (q : ℕ →₀ (ℚ × ℚ)) :
        ‖q.sum fun j c ↦ qToC c • col j‖ ≤
          1 * ‖q.sum fun j c ↦ qToC c • fiberBasis.{u, v} E j x‖ := by
      rw [one_mul]
      let v : FiberSpace.{u, v} E x := q.sum fun j c ↦ qToC c • col j
      have hv_val (i : ℕ) : v.val i = q.sum fun j c ↦ M (i, j) * qToC c := by
        change (∑ j ∈ q.support, qToC (q j) • col j).val i =
          ∑ j ∈ q.support, M (i, j) * qToC (q j)
        rw [fiberSpace_val_finset_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change qToC (q j) * (col j).val i = M (i, j) * qToC (q j)
        rw [FiberSpace.val_ofLp, lp.coe_mk, mul_comm]
      have hsq : ‖v‖ ^ 2 ≤ ‖q.sum fun j c ↦ qToC c • fiberBasis.{u, v} E j x‖ ^ 2 := by
        rw [norm_sq_finsupp_fiberBasis]
        refine le_of_tendsto (hasSum_norm_sq_fiberSpace v).tendsto_sum_nat
          (Eventually.of_forall fun K ↦ ?_)
        have hK := Set.mem_iInter.mp (Set.mem_iInter.mp h2 q) K
        change ∑ i ∈ Finset.range K, ‖q.sum fun j c ↦ M (i, j) * qToC c‖ ^ 2 ≤
          q.sum fun j c ↦ (E j).indicator (fun _ ↦ ‖qToC c‖ ^ 2) x at hK
        simpa only [hv_val] using hK
      exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
    let T := fiberOpOfCols col 1 zero_le_one hcol_bound
    have hT_mat (i j : ℕ) :
        ⟪fiberBasis.{u, v} E i x, T (fiberBasis.{u, v} E j x)⟫_ℂ = M (i, j) := by
      rw [fiberOpOfCols_basis, inner_fiberBasis_left, FiberSpace.val_ofLp, lp.coe_mk]
    have hT_comm_seq (k : ℕ) : T ∘L ρ x (gseq k) = ρ x (gseq k) ∘L T := by
      refine clm_eq_of_eq_fiberBasis fun j ↦ FiberSpace.ext (lp.ext (funext fun i ↦ ?_))
      change (T (ρ x (gseq k) (fiberBasis.{u, v} E j x))).val i =
        (ρ x (gseq k) (T (fiberBasis.{u, v} E j x))).val i
      have hL : Tendsto (fun N ↦ ∑ l ∈ Finset.range N, M (i, l) * ρMat k l j x) atTop
          (𝓝 ((T (ρ x (gseq k) (fiberBasis.{u, v} E j x))).val i)) := by
        let L : FiberSpace.{u, v} E x →L[ℂ] ℂ := (innerSL ℂ (fiberBasis.{u, v} E i x)).comp T
        have hs := (hasSum_fiberBasis (ρ x (gseq k) (fiberBasis.{u, v} E j x))).map
          L.toLinearMap L.continuous
        rw [← inner_fiberBasis_left]
        refine hs.tendsto_sum_nat.congr fun N ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [L, Function.comp_def, ContinuousLinearMap.coe_coe,
          ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_smul, smul_eq_mul,
          hT_mat i l, ρMat, mul_comm]
      have hR : Tendsto (fun N ↦ ∑ l ∈ Finset.range N, ρMat k i l x * M (l, j)) atTop
          (𝓝 ((ρ x (gseq k) (T (fiberBasis.{u, v} E j x))).val i)) := by
        let L : FiberSpace.{u, v} E x →L[ℂ] ℂ :=
          (innerSL ℂ (fiberBasis.{u, v} E i x)).comp (ρ x (gseq k))
        have hs := (hasSum_fiberBasis (T (fiberBasis.{u, v} E j x))).map
          L.toLinearMap L.continuous
        rw [← inner_fiberBasis_left]
        refine hs.tendsto_sum_nat.congr fun N ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [L, Function.comp_def, ContinuousLinearMap.coe_coe,
          ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_smul, smul_eq_mul,
          inner_fiberBasis_left,
          ← inner_fiberBasis_left E l x (T (fiberBasis.{u, v} E j x)), hT_mat l j, ρMat, mul_comm]
      have hsub_le (m : ℕ) :
          ‖(T (ρ x (gseq k) (fiberBasis.{u, v} E j x))).val i -
            (ρ x (gseq k) (T (fiberBasis.{u, v} E j x))).val i‖ ≤ 1 / (m + 1 : ℝ) := by
        have hm := Set.mem_iInter.mp (Set.mem_iInter.mp
          (Set.mem_iInter.mp (Set.mem_iInter.mp h3 k) i) j) m
        obtain ⟨N₀, hN₀⟩ := Set.mem_iUnion.mp hm
        refine le_of_tendsto (hL.sub hR).norm ?_
        filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
        exact Set.mem_iInter.mp (Set.mem_iInter.mp hN₀ N) hN
      have hnorm0 : ‖(T (ρ x (gseq k) (fiberBasis.{u, v} E j x))).val i -
          (ρ x (gseq k) (T (fiberBasis.{u, v} E j x))).val i‖ = 0 := by
        refine le_antisymm ?_ (norm_nonneg _)
        refine le_of_tendsto_of_tendsto tendsto_const_nhds
          (by simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
            (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1))
          (Eventually.of_forall hsub_le)
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    have hT_comm (g : G) : T ∘L ρ x g = ρ x g ∘L T := by
      refine ContinuousLinearMap.ext fun ξ ↦ ?_
      exact congrFun (hgseq.equalizer
        (T.continuous.comp (hρ_cont x ξ)) (hρ_cont x (T ξ))
        (funext fun k ↦ congrArg (· ξ) (hT_comm_seq k))) g
    have hT_nonscalar (c : ℂ) : T ≠ c • ContinuousLinearMap.id ℂ (FiberSpace.{u, v} E x) := by
      intro hsc
      rcases h4 with h4a | h4b
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h4a
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hi
        obtain ⟨hij, hne⟩ := Set.mem_iUnion.mp hj
        have h0 : M (i, j) = 0 := by
          rw [← hT_mat i j, hsc]
          simp [hij]
        exact hne h0
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h4b
        obtain ⟨j, ⟨⟨hxi, hxj⟩, hne⟩⟩ := Set.mem_iUnion.mp hi
        have hi_eq : M (i, i) = c := by rw [← hT_mat i i, hsc]; simp [hxi]
        have hj_eq : M (j, j) = c := by rw [← hT_mat j j, hsc]; simp [hxj]
        exact hne (hi_eq.trans hj_eq.symm)
    exact ⟨T, norm_fiberOpOfCols_le col 1 zero_le_one hcol_bound, hT_mat, hT_comm, hT_nonscalar⟩
  obtain ⟨Mfun, hMfun_meas, hMfun_ae⟩ := hR_an.exists_measurable_ae_uniformization ν
  let Sgood : Set X := { x : X | (x, Mfun x) ∈ R }
  have hSgood_meas : MeasurableSet Sgood :=
    hR_meas.preimage (measurable_id.prodMk hMfun_meas)
  let Tf (x : X) : FiberSpace.{u, v} E x →L[ℂ] FiberSpace.{u, v} E x :=
    if hx : x ∈ Sgood then Classical.choose (hmat_to_op hx) else 0
  have hTf_spec {x : X} (hx : x ∈ Sgood) :
      ‖Tf x‖ ≤ 1 ∧ (∀ i j : ℕ, ⟪fiberBasis.{u, v} E i x, Tf x (fiberBasis.{u, v} E j x)⟫_ℂ =
        Mfun x (i, j)) ∧
      (∀ g : G, Tf x ∘L ρ x g = ρ x g ∘L Tf x) ∧
      (∀ c : ℂ, Tf x ≠ c • ContinuousLinearMap.id ℂ (FiberSpace.{u, v} E x)) := by
    simp only [Tf, hx, ↓reduceDIte]
    exact Classical.choose_spec (hmat_to_op hx)
  have hTf_field : IsBoundedMeasurableOpField (fiberBasis.{u, v} E) ν Tf := by
    refine isBoundedMeasurableOpField_fiberBasis_of_inner (fun i j ↦ ?_)
      ⟨1, zero_le_one, Eventually.of_forall fun x ↦ ?_⟩
    · have hfun : (fun x : X ↦ ⟪fiberBasis.{u, v} E i x, Tf x (fiberBasis.{u, v} E j x)⟫_ℂ) =
          Sgood.indicator (fun x ↦ Mfun x (i, j)) := by
        ext x
        by_cases hx : x ∈ Sgood
        · rw [(hTf_spec hx).2.1 i j, Set.indicator_of_mem hx]
        · simp [Tf, hx]
      rw [hfun]
      exact ((measurable_pi_apply (i, j)).comp hMfun_meas).indicator hSgood_meas
    · by_cases hx : x ∈ Sgood
      · exact (hTf_spec hx).1
      · simp [Tf, hx]
  let uCLM : V →L[ℂ] DirectIntegralL2 he ν := U.toContinuousLinearEquiv.toContinuousLinearMap
  let uSymm : DirectIntegralL2 he ν →L[ℂ] V := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let Sop : V →L[ℂ] V := uSymm ∘L decomposableOp he ν Tf hTf_field ∘L uCLM
  have hSop_commA : Sop ∈ A.commutant :=
    decomposableOp_mem_commutant hE U hC_adjoin hC_diag Tf hTf_field
  have hSop_commG :
      Sop ∈ (VonNeumannAlgebra.adjoin (Set.range fun g : G ↦ (π g : V →L[ℂ] V))).commutant := by
    rw [← SetLike.mem_coe, VonNeumannAlgebra.coe_commutant_adjoin]
    have hstar : star (Set.range fun g : G ↦ (π g : V →L[ℂ] V)) ⊆
        Set.range fun g : G ↦ (π g : V →L[ℂ] V) := by
      rintro a ha
      obtain ⟨g, hg⟩ := Set.mem_star.mp ha
      dsimp only at hg
      refine ⟨g⁻¹, ?_⟩
      dsimp only
      rw [← hπ.adjoint_eq_inv g, ← ContinuousLinearMap.star_eq_adjoint, hg, star_star]
    rw [Set.union_eq_left.mpr hstar, Set.mem_centralizer_iff]
    rintro _ ⟨g, rfl⟩
    ext v
    apply U.injective
    have hcomm_dec : decomposableOp he ν Tf hTf_field ∘L
        decomposableOp he ν (fun x ↦ ρ x g) (hρ_bd g) =
        decomposableOp he ν (fun x ↦ ρ x g) (hρ_bd g) ∘L decomposableOp he ν Tf hTf_field := by
      rw [← decomposableOp_comp he ν Tf _ hTf_field (hρ_bd g) (hST := hTf_field.comp (hρ_bd g)),
        ← decomposableOp_comp he ν _ Tf (hρ_bd g) hTf_field (hST := (hρ_bd g).comp hTf_field)]
      ext a
      obtain ⟨s, hs, rfl⟩ := DirectIntegralL2.exists_mk a
      rw [decomposableOp_mk, decomposableOp_mk, DirectIntegralL2.mk_eq_mk_iff]
      refine Eventually.of_forall fun x ↦ ?_
      by_cases hx : x ∈ Sgood
      · exact congrArg (· (s x)) ((hTf_spec hx).2.2.1 g)
      · simp [Tf, hx]
    have hap := congrArg (· (U v)) hcomm_dec
    simp only [Sop, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, uCLM, uSymm,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.apply_symm_apply, hU_inter g] at hap ⊢
    exact hap.symm
  have hSop_memA : Sop ∈ A := by
    rw [← hA_max]
    exact VonNeumannAlgebra.mem_inf.mpr ⟨hSop_commA, hSop_commG⟩
  obtain ⟨φ, hφ, hφ_bd, hSop_diag⟩ :=
    exists_diagMulOp_of_mem_algebra hE U hC_adjoin hC_diag hSop_memA
  have hTf_eq_diag : ∀ᵐ x ∂ν, Tf x = diagMulField φ x := by
    refine ae_eq_of_decomposableOp_eq hE hTf_field
      (isBoundedMeasurableOpField_diagMulField (fiberBasis.{u, v} E) ν hφ hφ_bd) ?_
    ext a
    have hv := hSop_diag (U.symm a)
    change decomposableOp he ν Tf hTf_field a = diagMulOp he ν φ hφ hφ_bd a
    simpa [Sop, uCLM, uSymm] using hv
  filter_upwards [hE_ae, hMfun_ae, hTf_eq_diag] with x hxE hxM hxDiag
  obtain ⟨n₀, hn₀⟩ := hxE
  refine ⟨nontrivial_fiberSpace_of_mem hn₀, hρ_unit x, fun T hTcomm ↦ ?_⟩
  by_cases hT0 : T = 0
  · exact ⟨0, by simp [hT0]⟩
  · have hnorm_pos : 0 < ‖T‖ := norm_pos_iff.mpr hT0
    let T1 : FiberSpace.{u, v} E x →L[ℂ] FiberSpace.{u, v} E x := ((‖T‖⁻¹ : ℝ) : ℂ) • T
    have hT1_norm : ‖T1‖ ≤ 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
        inv_mul_cancel₀ hnorm_pos.ne']
    have hT1_comm (g : G) : T1 ∘L ρ x g = ρ x g ∘L T1 := by
      ext ξ; simp [T1, congrArg (· ξ) (hTcomm g)]
    by_contra hnotsc
    push Not at hnotsc
    have hT1_notsc : ∀ c : ℂ, T1 ≠ c • ContinuousLinearMap.id ℂ (FiberSpace.{u, v} E x) := by
      intro c hc
      refine hnotsc ((‖T‖ : ℂ) * c) ?_
      have h1 : T = (‖T‖ : ℂ) • T1 := by
        simp [T1, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
      calc T = (‖T‖ : ℂ) • T1 := h1
        _ = (‖T‖ : ℂ) • (c • ContinuousLinearMap.id ℂ (FiberSpace.{u, v} E x)) := by rw [hc]
        _ = ((‖T‖ : ℂ) * c) • ContinuousLinearMap.id ℂ (FiberSpace.{u, v} E x) := smul_smul _ _ _
    let M1 : Y := fun p ↦ ⟪fiberBasis.{u, v} E p.1 x, T1 (fiberBasis.{u, v} E p.2 x)⟫_ℂ
    have hM1_in_R : (x, M1) ∈ R := by
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · refine Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mpr fun j ↦ ?_
        by_cases hmem : x ∈ E i ∩ E j
        · exact Or.inl hmem
        · refine Or.inr ?_
          by_cases hi : x ∈ E i
          · have hj : x ∉ E j := fun hj ↦ hmem ⟨hi, hj⟩
            simp [M1, fiberBasis_eq_zero_of_not_mem hj]
          · change ⟪fiberBasis.{u, v} E i x, T1 (fiberBasis.{u, v} E j x)⟫_ℂ = 0
            rw [inner_fiberBasis_left]
            exact (T1 (fiberBasis.{u, v} E j x)).val_eq_zero_of_not_mem hi
      · refine Set.mem_iInter.mpr fun q ↦ Set.mem_iInter.mpr fun K ↦ ?_
        let u : FiberSpace.{u, v} E x := q.sum fun j c ↦ qToC c • fiberBasis.{u, v} E j x
        have hTu_val (i : ℕ) : (T1 u).val i = q.sum fun j c ↦ M1 (i, j) * qToC c := by
          rw [← inner_fiberBasis_left]
          change ⟪fiberBasis.{u, v} E i x,
            T1 (∑ j ∈ q.support, qToC (q j) • fiberBasis.{u, v} E j x)⟫_ℂ =
            ∑ j ∈ q.support, M1 (i, j) * qToC (q j)
          rw [map_sum, inner_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, inner_smul_right, mul_comm]
        have hle1 : ∑ i ∈ Finset.range K, ‖(T1 u).val i‖ ^ 2 ≤ ‖T1 u‖ ^ 2 := by
          rw [← (hasSum_norm_sq_fiberSpace (T1 u)).tsum_eq]
          exact (hasSum_norm_sq_fiberSpace (T1 u)).summable.sum_le_tsum (Finset.range K)
            fun _ _ ↦ sq_nonneg _
        have hle2 : ‖T1 u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          calc ‖T1 u‖ ≤ ‖T1‖ * ‖u‖ := T1.le_opNorm u
            _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hT1_norm (norm_nonneg u)
            _ = ‖u‖ := one_mul _
        change ∑ i ∈ Finset.range K, ‖q.sum fun j c ↦ M1 (i, j) * qToC c‖ ^ 2 ≤
          q.sum fun j c ↦ (E j).indicator (fun _ ↦ ‖qToC c‖ ^ 2) x
        rw [← norm_sq_finsupp_fiberBasis]
        have hle1' : ∑ i ∈ Finset.range K, ‖q.sum fun j c ↦ M1 (i, j) * qToC c‖ ^ 2 ≤ ‖T1 u‖ ^ 2 :=
          by simpa only [hTu_val] using hle1
        exact hle1'.trans hle2
      · refine Set.mem_iInter.mpr fun k ↦ Set.mem_iInter.mpr fun i ↦
          Set.mem_iInter.mpr fun j ↦ Set.mem_iInter.mpr fun m ↦ ?_
        have hL : Tendsto (fun N ↦ ∑ l ∈ Finset.range N, M1 (i, l) * ρMat k l j x) atTop
            (𝓝 ((T1 (ρ x (gseq k) (fiberBasis.{u, v} E j x))).val i)) := by
          let L : FiberSpace.{u, v} E x →L[ℂ] ℂ := (innerSL ℂ (fiberBasis.{u, v} E i x)).comp T1
          have hs := (hasSum_fiberBasis (ρ x (gseq k) (fiberBasis.{u, v} E j x))).map
            L.toLinearMap L.continuous
          rw [← inner_fiberBasis_left]
          refine hs.tendsto_sum_nat.congr fun N ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [L, Function.comp_def, ContinuousLinearMap.coe_coe,
            ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_smul, smul_eq_mul,
            M1, ρMat, mul_comm]
        have hR : Tendsto (fun N ↦ ∑ l ∈ Finset.range N, ρMat k i l x * M1 (l, j)) atTop
            (𝓝 ((ρ x (gseq k) (T1 (fiberBasis.{u, v} E j x))).val i)) := by
          let L : FiberSpace.{u, v} E x →L[ℂ] ℂ :=
            (innerSL ℂ (fiberBasis.{u, v} E i x)).comp (ρ x (gseq k))
          have hs := (hasSum_fiberBasis (T1 (fiberBasis.{u, v} E j x))).map
            L.toLinearMap L.continuous
          rw [← inner_fiberBasis_left]
          refine hs.tendsto_sum_nat.congr fun N ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [L, Function.comp_def, ContinuousLinearMap.coe_coe,
            ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_smul, smul_eq_mul,
            inner_fiberBasis_left, M1, ρMat, mul_comm]
        have heq_lim : (T1 (ρ x (gseq k) (fiberBasis.{u, v} E j x))).val i =
            (ρ x (gseq k) (T1 (fiberBasis.{u, v} E j x))).val i :=
          congrArg (fun ξ : FiberSpace.{u, v} E x ↦ ξ.val i)
            (congrArg (· (fiberBasis.{u, v} E j x)) (hT1_comm (gseq k)))
        have hsub0 : Tendsto (fun N ↦ (∑ l ∈ Finset.range N, M1 (i, l) * ρMat k l j x) -
            (∑ l ∈ Finset.range N, ρMat k i l x * M1 (l, j))) atTop (𝓝 0) := by
          simpa only [heq_lim, sub_self] using hL.sub hR
        obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hsub0 (1 / (m + 1 : ℝ)) (by positivity)
        refine Set.mem_iUnion.mpr ⟨N₀, Set.mem_iInter.mpr fun N ↦ Set.mem_iInter.mpr fun hN ↦ ?_⟩
        simpa only [Set.mem_ofPred_eq, dist_zero_right] using (hN₀ N hN).le
      · by_contra hnot4
        have hoff : ∀ i j : ℕ, i ≠ j → M1 (i, j) = 0 := by
          intro i j hij
          by_contra hne
          exact hnot4 (Or.inl (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j,
            Set.mem_iUnion.mpr ⟨hij, hne⟩⟩⟩))
        have hdiag : ∀ i j : ℕ, x ∈ E i → x ∈ E j → M1 (i, i) = M1 (j, j) := by
          intro i j hxi hxj
          by_contra hne
          exact hnot4 (Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, ⟨⟨hxi, hxj⟩, hne⟩⟩⟩))
        refine hT1_notsc (M1 (n₀, n₀))
          (clm_eq_of_eq_fiberBasis fun j ↦ FiberSpace.ext (lp.ext (funext fun i ↦ ?_)))
        rw [← inner_fiberBasis_left]
        change M1 (i, j) = (M1 (n₀, n₀) • fiberBasis.{u, v} E j x).val i
        by_cases hij : i = j
        · subst hij
          by_cases hxi : x ∈ E i
          · rw [hdiag i n₀ hxi hn₀]; simp [FiberSpace.val_smul, hxi]
          · simp [M1, fiberBasis_eq_zero_of_not_mem hxi]
        · rw [hoff i j hij]; simp [FiberSpace.val_smul, hij]
    have hxSgood : x ∈ Sgood := hxM ⟨(x, M1), hM1_in_R, rfl⟩
    exact (hTf_spec hxSgood).2.2.2 (φ x) hxDiag

end IrreducibilitySelection

end MeasureTheory
