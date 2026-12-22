/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GrossencharacterGamma

import Mathlib.MeasureTheory.Group.FundamentalDomain
import TauCeti.Analysis.MellinTransform
import TauCeti.NumberTheory.LFunctions.DedekindZeta.UnitQuotient
import TauCeti.NumberTheory.LFunctions.Theta.GammaIntegral

/-!
# Weighted Grössencharakter theta kernels, Mellin functional equations, and unit unfolding

Using the archimedean weight, domination bound, and Gamma integral from `GrossencharacterGamma`,
this file constructs Hecke's weighted theta kernels, Poisson transformation law, Mellin
`WeakFEPair`, surface-average vanishing, and unit-quotient unfolding for ideal lattices.
-/

public noncomputable section

open Complex Filter MeasureTheory Set NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone NumberField.Units
  TauCeti.NumberField.mixedEmbedding TauCeti.NumberField.Units
open scoped BigOperators ComplexConjugate ENNReal Pointwise Real Topology nonZeroDivisors

namespace TauCeti.LFunctions

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

/-! ### 3. Weighted lattice theta series, Poisson summation, and `WeakFEPair` -/

/-- The weighted harmonic lattice theta series on a lattice `M` with weight `c : M → ℂ`. -/
def weightedLatticeTheta
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (M : Submodule ℤ (mixedSpace K))
    (c : M → ℂ) (y : realSpace K) : ℂ :=
  archWeight p m v y * ∑' x : M, c x * archGaussianHarmonic p m y (x : mixedSpace K)

theorem weightedLatticeTheta_def
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (M : Submodule ℤ (mixedSpace K))
    (c : M → ℂ) (y : realSpace K) :
    weightedLatticeTheta p m v M c y =
      archWeight p m v y * ∑' x : M, c x * archGaussianHarmonic p m y (x : mixedSpace K) := (rfl)

/-- The finite Gauss-type sum `∑ q : M ⧸ L, c(q.out) * exp(2πi ⟨q.out, ξ⟩)` for an `L`-periodic
function `c : M → ℂ` on a superlattice `L ≤ M` of finite index. -/
def cosetDualWeight (L M : Submodule ℤ (mixedSpace K))
    (c : M → ℂ) [Fintype (M ⧸ L.comap M.subtype)] (ξ : mixedSpace K) : ℂ :=
  ∑ q : M ⧸ L.comap M.subtype,
    c q.out *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (mixedInner K (q.out : mixedSpace K) ξ : ℂ))

/-- The dual weighted harmonic theta series on `mixedDual K L`. -/
def weightedDualTheta
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (L M : Submodule ℤ (mixedSpace K))
    (c : M → ℂ) [Fintype (M ⧸ L.comap M.subtype)] (y : realSpace K) : ℂ :=
  (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m * archWeight p m (-v) y *
    ∑' ξ : mixedDual K L,
      cosetDualWeight L M c (ξ : mixedSpace K) * archGaussianHarmonic p m y (ξ : mixedSpace K)

theorem summable_weighted_archGaussianHarmonic
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (M : Submodule ℤ (mixedSpace K)) [DiscreteTopology M]
    {c : M → ℂ} {B : ℝ} (hc : ∀ x, ‖c x‖ ≤ B) {y : realSpace K} (hy : ∀ w, 0 < y w) :
    Summable fun x : M ↦
      c x * (archWeight p m v y * archGaussianHarmonic p m y (x : mixedSpace K)) := by
  have hy2 : ∀ w, 0 < ((1 / 2 : ℝ) • y) w := fun w ↦ mul_pos (by norm_num) (hy w)
  have hsum := ((summable_archGaussian M ((1 / 2 : ℝ) • y) hy2).norm.mul_left
    (harmonicDomConst p m)).mul_left (max B 0)
  refine Summable.of_norm_bounded hsum fun x ↦ ?_
  rw [norm_mul]
  exact mul_le_mul ((hc x).trans (le_max_left B 0))
    (norm_archWeight_mul_archGaussianHarmonic_le p m v hy (x : mixedSpace K))
    (norm_nonneg _) (le_max_right B 0)

theorem summable_archGaussianHarmonic
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (M : Submodule ℤ (mixedSpace K)) [DiscreteTopology M]
    {y : realSpace K} (hy : ∀ w, 0 < y w) :
    Summable fun x : M ↦ archGaussianHarmonic p m y (x : mixedSpace K) := by
  have hW : archWeight p m (fun _ ↦ 0) y ≠ 0 := by
    rw [archWeight_def, Finset.prod_ne_zero_iff]
    intro w _
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (hy w).ne'))
  have h := (summable_weighted_archGaussianHarmonic p m (fun _ ↦ 0) M
    (c := fun _ ↦ (1 : ℂ)) (B := 1) (fun _ ↦ by simp) hy).mul_left (archWeight p m (fun _ ↦ 0) y)⁻¹
  exact h.congr fun x ↦ by simp [hW]

/-- **Poisson summation transformation law** for `weightedLatticeTheta` with an `L`-periodic
weight `c : M → ℂ`. -/
theorem weightedLatticeTheta_inv
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) {L M : Submodule ℤ (mixedSpace K)}
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M]
    (hLM : L ≤ M) [Fintype (M ⧸ L.comap M.subtype)]
    {c : M → ℂ} (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.val, hLM ℓ.property⟩) = c x)
    {y : realSpace K} (hy : ∀ w, 0 < y w) :
    weightedLatticeTheta p m v M c y =
      (archNorm y : ℂ) ^ (-(1 / 2 : ℂ)) * weightedDualTheta p m v L M c y⁻¹ := by
  set Q := M ⧸ L.comap M.subtype
  have hc_bdd : ∃ B : ℝ, ∀ x : M, ‖c x‖ ≤ B := by
    refine ⟨∑ q : Q, ‖c q.out‖, fun x ↦ ?_⟩
    set q : Q := Submodule.Quotient.mk x
    have hdiff : x - q.out ∈ L.comap M.subtype := by
      rw [← Submodule.Quotient.eq]
      exact (Submodule.Quotient.mk_out q).symm
    have hx : x = q.out + ⟨(x - q.out : M).val, hLM hdiff⟩ :=
      Subtype.ext (by simp)
    have heq : c x = c q.out := by
      conv_lhs => rw [hx]
      exact hc_per q.out ⟨(x - q.out : M).val, hdiff⟩
    rw [heq]
    exact Finset.single_le_sum (fun i _ ↦ norm_nonneg (c i.out)) (Finset.mem_univ q)
  obtain ⟨B, hB⟩ := hc_bdd
  let e : Q × L ≃ M :=
    { toFun := fun z ↦ z.1.out + ⟨z.2.val, hLM z.2.property⟩
      invFun := fun x ↦
        (Submodule.Quotient.mk x,
          ⟨(x - (Submodule.Quotient.mk (p := L.comap M.subtype) x).out : M).val, by
            have hmem : x - (Submodule.Quotient.mk (p := L.comap M.subtype) x).out ∈
                L.comap M.subtype := by
              rw [← Submodule.Quotient.eq]
              exact (Submodule.Quotient.mk_out _).symm
            exact hmem⟩)
      left_inv := fun ⟨q, ℓ⟩ ↦ by
        have hmk : Submodule.Quotient.mk (p := L.comap M.subtype)
            (q.out + ⟨ℓ.val, hLM ℓ.property⟩) = q := by
          have hℓ0 : Submodule.Quotient.mk (p := L.comap M.subtype) ⟨ℓ.val, hLM ℓ.property⟩ = 0 :=
            (Submodule.Quotient.mk_eq_zero _).mpr ℓ.property
          rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_out, hℓ0, add_zero]
        apply Prod.ext hmk
        exact Subtype.ext (by simp [hmk])
      right_inv := fun x ↦ Subtype.ext (by simp) }
  have hsum_M : Summable fun x : M ↦ c x * archGaussianHarmonic p m y (x : mixedSpace K) := by
    have hW : archWeight p m v y ≠ 0 := by
      rw [archWeight_def, Finset.prod_ne_zero_iff]
      intro w _
      exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (hy w).ne'))
    exact ((summable_weighted_archGaussianHarmonic p m v M hB hy).mul_left
      (archWeight p m v y)⁻¹).congr fun x ↦ by
      field_simp [hW]
  have hsum_QL : Summable fun z : Q × L ↦
      c (e z) * archGaussianHarmonic p m y ((e z : M) : mixedSpace K) :=
    (e.summable_iff).mpr hsum_M
  have htsum_split :
      (∑' x : M, c x * archGaussianHarmonic p m y (x : mixedSpace K)) =
        ∑ q : Q, c q.out *
          ∑' ℓ : L, archGaussianHarmonic p m y ((q.out : mixedSpace K) + (ℓ : mixedSpace K)) := by
    rw [← e.tsum_eq, Summable.tsum_prod' hsum_QL (fun q ↦ hsum_QL.comp_injective
      (fun _ _ h ↦ by simpa using h)), tsum_fintype]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun ℓ ↦ ?_
    simp only [e, Equiv.coe_fn_mk, hc_per, Submodule.coe_add]
  have hy' : ∀ w, 0 < y⁻¹ w := fun w ↦ inv_pos.mpr (hy w)
  have hpois (q : Q) :
      (∑' ℓ : L, archGaussianHarmonic p m y ((q.out : mixedSpace K) + (ℓ : mixedSpace K))) =
        (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
          (∏ w : InfinitePlace K, ((y w : ℂ) ^ harmonicPlaceDeg p m w)⁻¹) *
          (archNorm y : ℂ) ^ (-(1 / 2 : ℂ)) *
          ∑' ξ : mixedDual K L,
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              (mixedInner K (q.out : mixedSpace K) (ξ : mixedSpace K) : ℂ)) *
              archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K) := by
    have h1 := tsum_eq_tsum_mixedDual_mixedFourier K L
      (archGaussianHarmonicSchwartz p m y hy) (q.out : mixedSpace K)
    simp only [archGaussianHarmonicSchwartz_apply] at h1
    rw [h1]
    have h2 : (fun ξ : mixedDual K L ↦
        mixedFourier K (archGaussianHarmonic p m y) (ξ : mixedSpace K) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (mixedInner K (q.out : mixedSpace K) (ξ : mixedSpace K) : ℂ))) =
        fun ξ : mixedDual K L ↦
          ((-Complex.I) ^ harmonicDeg p m *
            (∏ w : InfinitePlace K, ((y w : ℂ) ^ harmonicPlaceDeg p m w)⁻¹) *
            (archNorm y : ℂ) ^ (-(1 / 2 : ℂ))) *
            (Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              (mixedInner K (q.out : mixedSpace K) (ξ : mixedSpace K) : ℂ)) *
              archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K)) := by
      funext ξ
      rw [mixedFourier_archGaussianHarmonic p m y hy]
      ring
    have hf_eq : ⇑(archGaussianHarmonicSchwartz p m y hy) = archGaussianHarmonic p m y :=
      funext fun x ↦ archGaussianHarmonicSchwartz_apply p m y hy x
    rw [hf_eq, h2, tsum_mul_left]
    ring
  have hsum_dual (q : Q) :
      Summable fun ξ : mixedDual K L ↦
        c q.out * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (mixedInner K (q.out : mixedSpace K) (ξ : mixedSpace K) : ℂ)) *
          archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K)) := by
    have hbase := (summable_archGaussianHarmonic p m (mixedDual K L) hy').norm.mul_left ‖c q.out‖
    refine Summable.of_norm_bounded hbase fun ξ ↦ ?_
    rw [norm_mul, norm_mul]
    have hexp : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (mixedInner K (q.out : mixedSpace K) (ξ : mixedSpace K) : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : (2 * (Real.pi : ℂ) * Complex.I *
          (mixedInner K (q.out : mixedSpace K) (ξ : mixedSpace K) : ℂ)).re = 0 := by
        simp [Complex.mul_re]
      rw [hre, Real.exp_zero]
    rw [hexp, one_mul]
  rw [weightedLatticeTheta_def, htsum_split]
  simp_rw [hpois]
  have hpull : (∑ q : Q, c q.out * ((ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
      (∏ w : InfinitePlace K, ((y w : ℂ) ^ harmonicPlaceDeg p m w)⁻¹) *
      (archNorm y : ℂ) ^ (-(1 / 2 : ℂ)) *
      ∑' ξ : mixedDual K L,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (mixedInner K (q.out : mixedSpace K) (ξ : mixedSpace K) : ℂ)) *
          archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K))) =
      (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
        (∏ w : InfinitePlace K, ((y w : ℂ) ^ harmonicPlaceDeg p m w)⁻¹) *
        (archNorm y : ℂ) ^ (-(1 / 2 : ℂ)) *
        ∑' ξ : mixedDual K L,
          cosetDualWeight L M c (ξ : mixedSpace K) *
            archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K) := by
    have hswap : (∑ q : Q, c q.out * ∑' ξ : mixedDual K L,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (mixedInner K (q.out : mixedSpace K) (ξ : mixedSpace K) : ℂ)) *
          archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K)) =
        ∑' ξ : mixedDual K L, cosetDualWeight L M c (ξ : mixedSpace K) *
          archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K) := by
      simp_rw [← tsum_mul_left]
      rw [← Summable.tsum_finsetSum (fun q _ ↦ hsum_dual q)]
      refine tsum_congr fun ξ ↦ ?_
      rw [cosetDualWeight, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ ↦ by ring
    rw [← hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hpull, weightedDualTheta]
  have hW := archWeight_mul_inv_pow p m v hy
  rw [← hW]
  simp only [mul_assoc, mul_left_comm, mul_comm]
  convert rfl

/-- Constant term subtracted from `weightedLatticeTheta`: `c 0 * archWeight p m v y` when
`harmonicDeg p m = 0`, and `0` otherwise. -/
def weightedLatticeThetaConst
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (M : Submodule ℤ (mixedSpace K))
    (c : M → ℂ) (y : realSpace K) : ℂ :=
  if harmonicDeg p m = 0 then c 0 * archWeight p m v y else 0

theorem weightedLatticeThetaConst_def
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (M : Submodule ℤ (mixedSpace K))
    (c : M → ℂ) (y : realSpace K) :
    weightedLatticeThetaConst p m v M c y =
      if harmonicDeg p m = 0 then c 0 * archWeight p m v y else 0 := (rfl)

/-- Constant term subtracted from `weightedDualTheta`. -/
def weightedDualThetaConst
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (L M : Submodule ℤ (mixedSpace K))
    (c : M → ℂ) [Fintype (M ⧸ L.comap M.subtype)] (y : realSpace K) : ℂ :=
  if harmonicDeg p m = 0 then
    (ZLattice.covolume L : ℂ)⁻¹ * (∑ q : M ⧸ L.comap M.subtype, c q.out) * archWeight p m (-v) y
  else 0

theorem weightedLatticeTheta_sub_const
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (M : Submodule ℤ (mixedSpace K)) [DiscreteTopology M]
    {c : M → ℂ} {B : ℝ} (hc : ∀ x, ‖c x‖ ≤ B) {y : realSpace K} (hy : ∀ w, 0 < y w) :
    weightedLatticeTheta p m v M c y - weightedLatticeThetaConst p m v M c y =
      ∑' x : {x : M // x ≠ 0},
        c x.val * (archWeight p m v y * archGaussianHarmonic p m y (x.val : mixedSpace K)) := by
  have hsum := summable_weighted_archGaussianHarmonic p m v M hc hy
  have hsplit := hsum.tsum_eq_add_tsum_ite (0 : M)
  have hzero : c 0 * (archWeight p m v y * archGaussianHarmonic p m y (0 : mixedSpace K)) =
      weightedLatticeThetaConst p m v M c y := by
    rw [weightedLatticeThetaConst]
    by_cases hdeg : harmonicDeg p m = 0
    · rw [ite_eq_left hdeg]
      have hsum0 : (∑ w : {w : InfinitePlace K // w.IsReal}, if p w then 1 else 0) +
          (∑ w : {w : InfinitePlace K // w.IsComplex}, (m w).natAbs) = 0 := by
        rw [← harmonicDeg_eq_sum_add_sum, hdeg]
      have hp0 : p = fun _ ↦ false := funext fun w ↦ by
        have h1 : (∑ v : {v : InfinitePlace K // v.IsReal}, if p v then 1 else 0) = 0 := by omega
        have hw := (Finset.sum_eq_zero_iff.mp h1) w (Finset.mem_univ w)
        cases hp : p w <;> simp_all
      have hm0 : m = fun _ ↦ (0 : ℤ) := funext fun w ↦ by
        have h2 : (∑ v : {v : InfinitePlace K // v.IsComplex}, (m v).natAbs) = 0 := by omega
        exact Int.natAbs_eq_zero.mp ((Finset.sum_eq_zero_iff.mp h2) w (Finset.mem_univ w))
      subst hp0; subst hm0
      simp [archGaussianHarmonic_apply, archGaussian_zero]
    · rw [ite_eq_right (fun h ↦ absurd h hdeg), archGaussianHarmonic_apply,
        harmonicPoly_zero_of_pos (Nat.pos_of_ne_zero hdeg)]
      simp
  have htsum_eq : weightedLatticeTheta p m v M c y =
      ∑' x : M, c x * (archWeight p m v y * archGaussianHarmonic p m y (x : mixedSpace K)) := by
    rw [weightedLatticeTheta_def, ← tsum_mul_left]
    exact tsum_congr fun x ↦ by ring
  rw [htsum_eq, hsplit, ZeroMemClass.coe_zero, hzero, add_sub_cancel_left]
  rw [← tsum_subtype_eq_of_support_subset (s := {x : M | x ≠ 0}) (by
    intro x hx
    simp only [Function.mem_support, ne_eq] at hx
    by_contra h0
    simp only [mem_ofPred_eq, not_not] at h0
    exact hx (by simp [h0]))]
  exact tsum_congr fun x ↦ ite_eq_right (fun h ↦ absurd h x.property)

private theorem mixedInner_zero_right (x : mixedSpace K) : mixedInner K x 0 = 0 := by
  simp [mixedInner_def]

private theorem weightedDualTheta_sub_const
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (L M : Submodule ℤ (mixedSpace K))
    [DiscreteTopology L] [IsZLattice ℝ L]
    [Fintype (M ⧸ L.comap M.subtype)] (c : M → ℂ) {y : realSpace K} (hy : ∀ w, 0 < y w) :
    weightedDualTheta p m v L M c y - weightedDualThetaConst p m v L M c y =
      (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
        ∑' ξ : {ξ : mixedDual K L // ξ ≠ 0},
          cosetDualWeight L M c (ξ.val : mixedSpace K) *
            (archWeight p m (-v) y * archGaussianHarmonic p m y (ξ.val : mixedSpace K)) := by
  have hB : ∀ ξ : mixedDual K L, ‖cosetDualWeight L M c (ξ : mixedSpace K)‖ ≤
      ∑ q : M ⧸ L.comap M.subtype, ‖c q.out‖ := fun ξ ↦ by
    unfold cosetDualWeight
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
    rw [norm_mul, Complex.norm_exp]
    have hre : (2 * (Real.pi : ℂ) * Complex.I *
        (mixedInner K (q.out : mixedSpace K) (ξ : mixedSpace K) : ℂ)).re = 0 := by
      simp [Complex.mul_re]
    rw [hre, Real.exp_zero, mul_one]
  have hsub := weightedLatticeTheta_sub_const p m (-v) (mixedDual K L) hB hy
  have hdual_eq : weightedDualTheta p m v L M c y =
      (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
        weightedLatticeTheta p m (-v) (mixedDual K L)
          (fun ξ ↦ cosetDualWeight L M c (ξ : mixedSpace K)) y := by
    rw [weightedDualTheta, weightedLatticeTheta_def]; ring
  have hconst_eq : weightedDualThetaConst p m v L M c y =
      (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
        weightedLatticeThetaConst p m (-v) (mixedDual K L)
          (fun ξ ↦ cosetDualWeight L M c (ξ : mixedSpace K)) y := by
    rw [weightedDualThetaConst, weightedLatticeThetaConst]
    by_cases hdeg : harmonicDeg p m = 0
    · simp only [hdeg, ↓reduceIte, pow_zero, mul_one, cosetDualWeight, ZeroMemClass.coe_zero,
        mixedInner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      ring
    · simp [hdeg]
  rw [hdual_eq, hconst_eq, ← mul_sub, hsub]

/-- **Bound on the tail `weightedLatticeTheta - weightedLatticeThetaConst`** in terms of the
untwisted `latticeTheta` at `(1 / 2) • y`. -/
theorem norm_weightedLatticeTheta_sub_const_le
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (M : Submodule ℤ (mixedSpace K)) [DiscreteTopology M]
    {c : M → ℂ} {B : ℝ} (hB0 : 0 ≤ B) (hc : ∀ x, ‖c x‖ ≤ B)
    {y : realSpace K} (hy : ∀ w, 0 < y w) :
    ‖weightedLatticeTheta p m v M c y - weightedLatticeThetaConst p m v M c y‖ ≤
      B * harmonicDomConst p m * ‖latticeTheta M ((1 / 2 : ℝ) • y) - 1‖ := by
  have hy2 : ∀ w, 0 < ((1 / 2 : ℝ) • y) w := fun w ↦ mul_pos (by norm_num) (hy w)
  have hsum_pos : Summable fun x : {x : M // x ≠ 0} ↦
      ‖archGaussian ((1 / 2 : ℝ) • y) (x.val : mixedSpace K)‖ :=
    (summable_archGaussian M ((1 / 2 : ℝ) • y) hy2).norm.subtype _
  have htheta_eq : ‖latticeTheta M ((1 / 2 : ℝ) • y) - 1‖ =
      ∑' x : {x : M // x ≠ 0}, ‖archGaussian ((1 / 2 : ℝ) • y) (x.val : mixedSpace K)‖ := by
    rw [latticeTheta_eq_one_add M ((1 / 2 : ℝ) • y) hy2, add_sub_cancel_left]
    have hnonneg (x : {x : M // x ≠ 0}) :
        archGaussian ((1 / 2 : ℝ) • y) (x.val : mixedSpace K) =
          (‖archGaussian ((1 / 2 : ℝ) • y) (x.val : mixedSpace K)‖ : ℂ) := by
      rw [archGaussian_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hts : (∑' x : {x : M // x ≠ 0}, archGaussian ((1 / 2 : ℝ) • y) (x.val : mixedSpace K)) =
        ((∑' x : {x : M // x ≠ 0},
          ‖archGaussian ((1 / 2 : ℝ) • y) (x.val : mixedSpace K)‖ : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      exact tsum_congr hnonneg
    rw [hts, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)]
  rw [weightedLatticeTheta_sub_const p m v M hc hy, htheta_eq, ← tsum_mul_left]
  refine tsum_of_norm_bounded (hsum_pos.mul_left (B * harmonicDomConst p m)).hasSum fun x ↦ ?_
  rw [norm_mul, mul_assoc]
  exact mul_le_mul (hc x.val)
    (norm_archWeight_mul_archGaussianHarmonic_le p m v hy (x.val : mixedSpace K))
    (norm_nonneg _) hB0

theorem continuousAt_weightedLatticeTheta
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (M : Submodule ℤ (mixedSpace K)) [DiscreteTopology M]
    {c : M → ℂ} {B : ℝ} (hB0 : 0 ≤ B) (hc : ∀ x, ‖c x‖ ≤ B)
    {y₀ : realSpace K} (hy₀ : ∀ w, 0 < y₀ w) :
    ContinuousAt (weightedLatticeTheta p m v M c) y₀ := by
  have heq : weightedLatticeTheta p m v M c =
      fun y ↦ ∑' x : M,
        c x * (archWeight p m v y * archGaussianHarmonic p m y (x : mixedSpace K)) :=
    funext fun y ↦ by
      rw [weightedLatticeTheta_def, ← tsum_mul_left]
      exact tsum_congr fun x ↦ by ring
  rw [heq]
  set δ : ℝ := (Finset.univ.inf' Finset.univ_nonempty y₀) / 2
  have hδ : 0 < δ := by
    have : 0 < Finset.univ.inf' Finset.univ_nonempty y₀ :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ hy₀ w
    exact half_pos this
  set U : Set (realSpace K) := {y | ∀ w, δ < y w}
  have hU_open : IsOpen U :=
    isOpen_pi_iff.mpr fun y hy ↦ ⟨Finset.univ, fun w ↦ Ioi δ,
      fun w _ ↦ ⟨isOpen_Ioi, hy w⟩, fun z hz w ↦ hz w (Finset.mem_univ w)⟩
  have hy₀U : y₀ ∈ U := fun w ↦ by
    have hle : Finset.univ.inf' Finset.univ_nonempty y₀ ≤ y₀ w :=
      Finset.inf'_le y₀ (Finset.mem_univ w)
    have hpos : 0 < Finset.univ.inf' Finset.univ_nonempty y₀ :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun v _ ↦ hy₀ v
    dsimp only [δ]
    linarith
  have hsum : Summable fun x : M ↦
      B * harmonicDomConst p m * ‖archGaussian (fun _ ↦ δ / 2) (x : mixedSpace K)‖ :=
    (summable_archGaussian M (fun _ ↦ δ / 2) (fun _ ↦ half_pos hδ)).norm.mul_left _
  have hcont_on : ContinuousOn (fun y ↦ ∑' x : M,
      c x * (archWeight p m v y * archGaussianHarmonic p m y (x : mixedSpace K))) U := by
    refine continuousOn_tsum (fun x ↦ ?_) hsum (fun x y hy ↦ ?_)
    · intro y hy
      have hypos : ∀ w, 0 < y w := fun w ↦ hδ.trans (hy w)
      have hW : ContinuousWithinAt (archWeight p m v) U y :=
        (continuousAt_archWeight p m v hypos).continuousWithinAt
      have hG : ContinuousAt (fun z : realSpace K ↦ archGaussian z (x : mixedSpace K)) y := by
        have hfun : (fun z : realSpace K ↦ archGaussian z (x : mixedSpace K)) =
            fun z ↦ (Real.exp (-Real.pi * ∑ w : InfinitePlace K,
              z w * normAtPlace w (x : mixedSpace K) ^ 2) : ℂ) :=
          funext fun z ↦ archGaussian_apply z x.val
        rw [hfun]
        have hc : Continuous fun z : realSpace K ↦
            (Real.exp (-Real.pi * ∑ w : InfinitePlace K,
              z w * normAtPlace w (x : mixedSpace K) ^ 2) : ℂ) := by
          fun_prop
        exact hc.continuousAt
      have hH : ContinuousWithinAt
          (fun z : realSpace K ↦ archGaussianHarmonic p m z (x : mixedSpace K)) U y := by
        have hfun : (fun z : realSpace K ↦ archGaussianHarmonic p m z (x : mixedSpace K)) =
            fun z ↦ harmonicPoly p m (x : mixedSpace K) * archGaussian z (x : mixedSpace K) :=
          funext fun z ↦ archGaussianHarmonic_apply p m z x.val
        rw [hfun]
        exact continuousWithinAt_const.mul (hG.continuousWithinAt (s := U))
      exact continuousWithinAt_const.mul (hW.mul hH)
    · have hypos : ∀ w, 0 < y w := fun w ↦ hδ.trans (hy w)
      rw [norm_mul, mul_assoc]
      refine mul_le_mul (hc x) ?_ (norm_nonneg _) hB0
      refine (norm_archWeight_mul_archGaussianHarmonic_le p m v hypos _).trans
        (mul_le_mul_of_nonneg_left ?_ (harmonicDomConst_pos p m).le)
      rw [archGaussian_apply, archGaussian_apply, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      rw [neg_mul, neg_mul]
      refine neg_le_neg (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)
      refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith [hy w]
  exact hcont_on.continuousAt (hU_open.mem_nhds hy₀U)

/-! ### 4. Unit-quotient fundamental domains and surface average of `archWeight` -/

private abbrev UnitQuot (E : Type*) [Field E] : Type _ :=
  (𝓞 E)ˣ ⧸ torsion E

private instance : Countable (UnitQuot K) := by
  have h1 : Countable ((𝓞 K)ˣ) := by
    let f : (𝓞 K)ˣ → torsion K × (Fin (Units.rank K) → ℤ) := fun u ↦
      (exist_unique_eq_mul_prod K u).exists.choose
    have hf : Function.Injective f := fun u₁ u₂ h ↦ by
      have h1 : u₁ = ((f u₁).1 : (𝓞 K)ˣ) * ∏ i, fundSystem K i ^ (f u₁).2 i :=
        (exist_unique_eq_mul_prod K u₁).exists.choose_spec
      have h2 : u₂ = ((f u₂).1 : (𝓞 K)ˣ) * ∏ i, fundSystem K i ^ (f u₂).2 i :=
        (exist_unique_eq_mul_prod K u₂).exists.choose_spec
      rw [h1, h2, h]
    exact hf.countable
  exact Quotient.countable

private def unitQuotScale (q : UnitQuot K) (y : realSpace K) : realSpace K :=
  unitScale q.out y

private theorem unitQuotScale_mk (u : (𝓞 K)ˣ) {y : realSpace K} (hy : ∀ w, 0 < y w) :
    unitQuotScale (QuotientGroup.mk u : UnitQuot K) y = unitScale u y := by
  obtain ⟨ζ, hζ⟩ := QuotientGroup.mk_out_eq_mul (torsion K) u
  have hζ' : (QuotientGroup.mk u : (𝓞 K)ˣ ⧸ torsion K).out = u * ζ := hζ
  unfold unitQuotScale
  rw [hζ', ← unitScale_unitScale,
    (unitScale_eq_self_iff (fun w ↦ (hy w).ne') ζ).mpr ζ.property]

private def unitQuotSurfaceSMul (q : UnitQuot K) (x : normOneSurface K) : normOneSurface K :=
  ⟨unitQuotScale q x.val, (unitScale_mem_normOneSurface q.out).mpr x.property⟩

private instance : MulAction (UnitQuot K) (normOneSurface K) where
  smul := unitQuotSurfaceSMul
  one_smul x := by
    apply Subtype.ext
    change unitQuotScale (QuotientGroup.mk 1 : UnitQuot K) x.val = x.val
    rw [unitQuotScale_mk 1 (mem_normOneSurface.mp x.property).1, unitScale_one]
  mul_smul q₁ q₂ x := by
    refine QuotientGroup.induction_on q₁ fun u₁ ↦ QuotientGroup.induction_on q₂ fun u₂ ↦ ?_
    apply Subtype.ext
    have hpos := (mem_normOneSurface.mp x.property).1
    change unitQuotScale (QuotientGroup.mk (u₁ * u₂) : UnitQuot K) x.val =
      unitQuotScale (QuotientGroup.mk u₁ : UnitQuot K)
        (unitQuotScale (QuotientGroup.mk u₂ : UnitQuot K) x.val)
    rw [unitQuotScale_mk (u₁ * u₂) hpos, unitQuotScale_mk u₂ hpos,
      unitQuotScale_mk u₁ (fun w ↦ by
        rw [unitScale_apply]; exact mul_pos (sq_pos_of_pos (AbsoluteValue.pos _
          (Units.ne_zero (Units.map (algebraMap (𝓞 K) K).toMonoidHom u₂)))) (hpos w)),
      unitScale_unitScale]

private theorem one_mem_normOneSurface_aux : (1 : realSpace K) ∈ normOneSurface K :=
  mem_normOneSurface.mpr ⟨fun _ ↦ zero_lt_one, by simp [archNorm_apply]⟩

private instance : MeasurableConstSMul (UnitQuot K) (normOneSurface K) where
  measurable_const_smul q := by
    set c : normOneSurface K :=
      ⟨unitScale q.out 1, (unitScale_mem_normOneSurface q.out).mpr one_mem_normOneSurface_aux⟩
    have heq : (fun x : normOneSurface K ↦ q • x) = surfaceMul c := funext fun x ↦ by
      apply Subtype.ext
      rw [surfaceMul_apply]
      ext w
      change unitScale q.out x.val w = unitScale q.out 1 w * x.val w
      simp [unitScale_apply]
    rw [heq]
    exact (surfaceMul c).continuous.measurable

private instance : SMulInvariantMeasure (UnitQuot K) (normOneSurface K) (surfaceHaar K) where
  measure_preimage_smul q s hs := by
    set c : normOneSurface K :=
      ⟨unitScale q.out 1, (unitScale_mem_normOneSurface q.out).mpr one_mem_normOneSurface_aux⟩
    have heq : (fun x : normOneSurface K ↦ q • x) = surfaceMul c := funext fun x ↦ by
      apply Subtype.ext
      rw [surfaceMul_apply]
      ext w
      change unitScale q.out x.val w = unitScale q.out 1 w * x.val w
      simp [unitScale_apply]
    rw [heq]
    exact (measurePreserving_surfaceMul c).measure_preimage hs.nullMeasurableSet

private theorem isFundamentalDomain_surfaceHaar {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) :
    IsFundamentalDomain (UnitQuot K)
      (Subtype.val ⁻¹' D : Set (normOneSurface K)) (surfaceHaar K) := by
  refine IsFundamentalDomain.mk'
    (measurable_subtypeVal hD.measurableSet).nullMeasurableSet fun x ↦ ?_
  obtain ⟨u, hu⟩ := hD.exists_unitScale_mem x.val x.property
  refine ⟨QuotientGroup.mk u, ?_, fun q hq ↦ ?_⟩
  · change unitQuotScale (QuotientGroup.mk u : UnitQuot K) x.val ∈ D
    rwa [unitQuotScale_mk u (mem_normOneSurface.mp x.property).1]
  · refine QuotientGroup.induction_on q (fun u' hu' ↦ ?_) hq
    change unitQuotScale (QuotientGroup.mk u' : UnitQuot K) x.val ∈ D at hu'
    rw [unitQuotScale_mk u' (mem_normOneSurface.mp x.property).1] at hu'
    rw [QuotientGroup.eq]
    have hmem : unitScale (u' * u⁻¹) (unitScale u x.val) ∈ D := by
      rw [unitScale_unitScale, mul_assoc, inv_mul_cancel, mul_one]; exact hu'
    have htors : u' * u⁻¹ ∈ torsion K := (hD.unitScale_mem_iff _ hu (u' * u⁻¹)).mp hmem
    have hinv : u'⁻¹ * u ∈ torsion K := by
      have := (torsion K).inv_mem htors
      simpa [mul_comm] using this
    exact hinv

/-- **Vanishing of the surface average of `archWeight`** when `harmonicDeg p m = 0`, `v ≠ 0`,
`∑ w, mult w * v w = 0`, and `archWeight p m v` is invariant under unit scaling. -/
theorem integral_archWeight_eq_zero_of_ne_zero
    {p : {w : InfinitePlace K // w.IsReal} → Bool}
    {m : {w : InfinitePlace K // w.IsComplex} → ℤ}
    {v : InfinitePlace K → ℝ}
    (hdeg : harmonicDeg p m = 0)
    (hv_sum : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    (hv_ne : v ≠ 0)
    (hunit : ∀ (u : (𝓞 K)ˣ) (x : normOneSurface K),
      archWeight p m v (unitScale u x.val) = archWeight p m v x.val)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D) :
    ∫ x in Subtype.val ⁻¹' D, archWeight p m v (x : realSpace K) ∂surfaceHaar K = 0 := by
  have hd (w : InfinitePlace K) : harmonicPlaceDeg p m w = 0 :=
    harmonicPlaceDeg_eq_zero_of_harmonicDeg_eq_zero hdeg w
  have hsq_pos : 0 < ∑ w : InfinitePlace K, (mult w : ℝ) * v w ^ 2 := by
    have hne : ∃ w, v w ≠ 0 := by
      by_contra h
      push Not at h
      exact hv_ne (funext h)
    obtain ⟨w₀, hw₀⟩ := hne
    refine Finset.sum_pos' (fun w _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      ⟨w₀, Finset.mem_univ w₀, mul_pos
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mult_ne_zero (w := w₀))))
        (sq_pos_of_ne_zero hw₀)⟩
  set t : ℝ := Real.pi / (∑ w : InfinitePlace K, (mult w : ℝ) * v w ^ 2)
  set c_vec : realSpace K := fun w ↦ Real.exp (t * v w)
  have hc_pos : ∀ w, 0 < c_vec w := fun w ↦ Real.exp_pos _
  have hc_mem : c_vec ∈ normOneSurface K := by
    rw [mem_normOneSurface]
    refine ⟨hc_pos, ?_⟩
    rw [archNorm_apply]
    have hprod : (∏ w : InfinitePlace K, Real.exp (t * v w) ^ mult w) =
        Real.exp (t * ∑ w : InfinitePlace K, (mult w : ℝ) * v w) := by
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [← Real.exp_natCast_mul]; congr 1; ring
    rw [hprod, hv_sum, mul_zero, Real.exp_zero]
  set c : normOneSurface K := ⟨c_vec, hc_mem⟩
  have hWc : archWeight p m v c.val = -Complex.I := by
    rw [archWeight_def]
    have hterm (w : InfinitePlace K) :
        ((Real.exp (t * v w) : ℝ) : ℂ) ^
          ((harmonicPlaceDeg p m w : ℂ) / 2 - Complex.I * (mult w : ℂ) * (v w : ℂ) / 2) =
          Complex.exp (-(Complex.I / 2) * ((t * ((mult w : ℝ) * v w ^ 2) : ℝ) : ℂ)) := by
      rw [hd w, Nat.cast_zero, zero_div, zero_sub,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
        ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
      congr 1; push_cast; ring
    have hprod : (∏ w : InfinitePlace K,
        ((c_vec w : ℝ) : ℂ) ^
          ((harmonicPlaceDeg p m w : ℂ) / 2 - Complex.I * (mult w : ℂ) * (v w : ℂ) / 2)) =
        Complex.exp (-(Complex.I / 2) *
          ((t * ∑ w : InfinitePlace K, (mult w : ℝ) * v w ^ 2 : ℝ) : ℂ)) := by
      simp_rw [c_vec, hterm, ← Complex.exp_sum, ← Finset.mul_sum, ← Complex.ofReal_sum,
        ← Finset.mul_sum]
    change (∏ w : InfinitePlace K, ((c_vec w : ℝ) : ℂ) ^ _) = -Complex.I
    rw [hprod]
    have ht : t * ∑ w : InfinitePlace K, (mult w : ℝ) * v w ^ 2 = Real.pi :=
      div_mul_cancel₀ Real.pi hsq_pos.ne'
    rw [ht]
    have hexp : -(Complex.I / 2) * (Real.pi : ℂ) = -(Real.pi / 2 * Complex.I) := by ring
    rw [hexp, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
  have hDc := hD.mul hc_mem
  have hinv_Q (q : UnitQuot K) (x : normOneSurface K) :
      archWeight p m v ((q • x : normOneSurface K) : realSpace K) =
        archWeight p m v (x : realSpace K) :=
    hunit q.out x
  have heq1 := (isFundamentalDomain_surfaceHaar hD).setIntegral_eq
    (isFundamentalDomain_surfaceHaar hDc)
    (f := fun x : normOneSurface K ↦ archWeight p m v x.val) hinv_Q
  have hpre : surfaceMul c ⁻¹' (Subtype.val ⁻¹' ((c.val * ·) '' D)) = Subtype.val ⁻¹' D := by
    ext x
    simp only [Set.mem_preimage, surfaceMul_apply]
    exact Function.Injective.mem_set_image fun a b hab ↦ funext fun w ↦
      mul_left_cancel₀ (hc_pos w).ne' (congrFun hab w)
  have heq2 : ∫ x in Subtype.val ⁻¹' ((c.val * ·) '' D), archWeight p m v (x : realSpace K)
        ∂surfaceHaar K =
      archWeight p m v c.val *
        ∫ x in Subtype.val ⁻¹' D, archWeight p m v (x : realSpace K) ∂surfaceHaar K := by
    rw [← (measurePreserving_surfaceMul c).setIntegral_preimage_emb
      (surfaceMul c).measurableEmbedding (fun x : normOneSurface K ↦ archWeight p m v x.val),
      hpre, ← integral_const_mul]
    refine setIntegral_congr_fun (measurable_subtypeVal hD.measurableSet) fun x _ ↦ ?_
    rw [surfaceMul_apply, archWeight_mul p m v hc_pos (mem_normOneSurface.mp x.property).1]
  rw [heq2, hWc] at heq1
  have hne : (1 : ℂ) - (-Complex.I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  apply mul_left_cancel₀ hne
  linear_combination heq1

/-! ### 5. Weighted Mellin kernels and `WeakFEPair` -/

/-- The weighted Mellin kernel obtained by integrating `weightedLatticeTheta` over a unit
fundamental domain `D`. -/
def weightedMellinKernel
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (D : Set (realSpace K))
    (M : Submodule ℤ (mixedSpace K)) (c : M → ℂ) (u : ℝ) : ℂ :=
  ∫ x in Subtype.val ⁻¹' D,
    weightedLatticeTheta p m v M c (surfaceScale (x : realSpace K) u) ∂surfaceHaar K

theorem weightedMellinKernel_def
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (D : Set (realSpace K))
    (M : Submodule ℤ (mixedSpace K)) (c : M → ℂ) (u : ℝ) :
    weightedMellinKernel p m v D M c u =
      ∫ x in Subtype.val ⁻¹' D,
        weightedLatticeTheta p m v M c (surfaceScale (x : realSpace K) u) ∂surfaceHaar K := (rfl)

/-- The dual weighted Mellin kernel obtained by integrating `weightedDualTheta` over `D⁻¹`. -/
def weightedDualMellinKernel
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (D : Set (realSpace K))
    (L M : Submodule ℤ (mixedSpace K))
    [Fintype (M ⧸ L.comap M.subtype)] (c : M → ℂ) (u : ℝ) : ℂ :=
  ∫ x in Subtype.val ⁻¹' D⁻¹,
    weightedDualTheta p m v L M c (surfaceScale (x : realSpace K) u) ∂surfaceHaar K

/-- Constant term of `weightedMellinKernel`. -/
def weightedMellinConst
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (D : Set (realSpace K))
    (M : Submodule ℤ (mixedSpace K)) (c : M → ℂ) : ℂ :=
  if harmonicDeg p m = 0 then
    c 0 * ∫ x in Subtype.val ⁻¹' D, archWeight p m v (x : realSpace K) ∂surfaceHaar K
  else 0

theorem weightedMellinConst_def
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (D : Set (realSpace K))
    (M : Submodule ℤ (mixedSpace K)) (c : M → ℂ) :
    weightedMellinConst p m v D M c =
      if harmonicDeg p m = 0 then
        c 0 * ∫ x in Subtype.val ⁻¹' D, archWeight p m v (x : realSpace K) ∂surfaceHaar K
      else 0 := (rfl)

/-- Constant term of `weightedDualMellinKernel`. -/
def weightedDualMellinConst
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (D : Set (realSpace K))
    (L M : Submodule ℤ (mixedSpace K))
    [Fintype (M ⧸ L.comap M.subtype)] (c : M → ℂ) : ℂ :=
  if harmonicDeg p m = 0 then
    (ZLattice.covolume L : ℂ)⁻¹ * (∑ q : M ⧸ L.comap M.subtype, c q.out) *
      ∫ x in Subtype.val ⁻¹' D⁻¹, archWeight p m (-v) (x : realSpace K) ∂surfaceHaar K
  else 0

theorem weightedDualMellinConst_def
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (D : Set (realSpace K))
    (L M : Submodule ℤ (mixedSpace K))
    [Fintype (M ⧸ L.comap M.subtype)] (c : M → ℂ) :
    weightedDualMellinConst p m v D L M c =
      if harmonicDeg p m = 0 then
        (ZLattice.covolume L : ℂ)⁻¹ * (∑ q : M ⧸ L.comap M.subtype, c q.out) *
          ∫ x in Subtype.val ⁻¹' D⁻¹, archWeight p m (-v) (x : realSpace K) ∂surfaceHaar K
      else 0 := (rfl)

theorem weightedMellinKernel_inv
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (D : Set (realSpace K))
    {L M : Submodule ℤ (mixedSpace K)}
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M]
    (hLM : L ≤ M) [Fintype (M ⧸ L.comap M.subtype)]
    {c : M → ℂ} (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.val, hLM ℓ.property⟩) = c x)
    {u : ℝ} (hu : 0 < u) :
    weightedMellinKernel p m v D M c (1 / u) =
      ((u ^ (1 / 2 : ℝ) : ℝ) : ℂ) * weightedDualMellinKernel p m v D L M c u := by
  have hpre : surfaceInv K ⁻¹' (Subtype.val ⁻¹' D⁻¹) = Subtype.val ⁻¹' D := by
    ext x; simp
  have hpt (x : normOneSurface K) :
      weightedLatticeTheta p m v M c (surfaceScale (x : realSpace K) (1 / u)) =
        ((u ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          weightedDualTheta p m v L M c (surfaceScale (surfaceInv K x : realSpace K) u) := by
    have hpos := surfaceScale_pos (mem_normOneSurface.mp x.property).1 (one_div_pos.mpr hu)
    rw [weightedLatticeTheta_inv p m v hLM hc_per hpos,
      archNorm_surfaceScale_of_mem_normOneSurface x.property (one_div_pos.mpr hu).le,
      surfaceScale_inv _ (one_div_pos.mpr hu).le, one_div, inv_inv, surfaceInv_apply,
      Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg hu.le, ← Complex.cpow_neg,
      neg_neg, Complex.ofReal_cpow hu.le]
    norm_num
  rw [weightedMellinKernel, weightedDualMellinKernel,
    integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul, ← hpre,
    measurePreserving_surfaceInv.setIntegral_preimage_emb (surfaceInv K).measurableEmbedding
      (fun x : normOneSurface K ↦ weightedDualTheta p m v L M c (surfaceScale x.val u))]

theorem continuousOn_weightedMellinKernel
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) {D : Set (realSpace K)}
    (hDm : MeasurableSet D) (hD : Bornology.IsBounded D)
    (M : Submodule ℤ (mixedSpace K)) [DiscreteTopology M]
    {c : M → ℂ} {B : ℝ} (hB0 : 0 ≤ B) (hc : ∀ x, ‖c x‖ ≤ B) :
    ContinuousOn (weightedMellinKernel p m v D M c) (Ioi 0) := by
  intro u₀ hu₀
  replace hu₀ : 0 < u₀ := hu₀
  refine ContinuousAt.continuousWithinAt ?_
  set F : ℝ → normOneSurface K → ℂ := fun u x ↦
    weightedLatticeTheta p m v M c (surfaceScale (x : realSpace K) u)
  have hscale (u : ℝ) : Continuous fun x : normOneSurface K ↦
      surfaceScale (x : realSpace K) u :=
    continuous_surfaceScale.comp (continuous_subtypeVal.prodMk continuous_const)
  obtain ⟨C, hC1, hC⟩ := exists_forall_mem_Icc_of_isBounded hD
  set δ := C⁻¹ * (u₀ / 2) ^ (1 / (Module.finrank ℚ K : ℝ))
  have hδ : 0 < δ := by positivity
  have hmeas : ∀ᶠ u in nhds u₀, AEStronglyMeasurable (F u)
      ((surfaceHaar K).restrict (Subtype.val ⁻¹' D)) := by
    filter_upwards [Ioi_mem_nhds hu₀] with u (hu : 0 < u)
    refine (continuous_iff_continuousAt.mpr fun x : normOneSurface K ↦ ?_).aestronglyMeasurable
    exact ContinuousAt.comp (g := weightedLatticeTheta p m v M c)
      (continuousAt_weightedLatticeTheta p m v M hB0 hc
        (surfaceScale_pos (mem_normOneSurface.mp x.property).1 hu))
      (hscale u).continuousAt
  have hbound : ∀ᶠ u in nhds u₀, ∀ᵐ x ∂(surfaceHaar K).restrict (Subtype.val ⁻¹' D),
      ‖F u x‖ ≤ B * harmonicDomConst p m * ‖latticeTheta M fun _ ↦ δ / 2‖ := by
    filter_upwards [Ioi_mem_nhds (half_lt_self hu₀)] with u (hu : u₀ / 2 < u)
    filter_upwards [ae_restrict_mem (measurable_subtypeVal hDm)] with x hx
    have hpos : ∀ w, 0 < surfaceScale (x : realSpace K) u w :=
      surfaceScale_pos (mem_normOneSurface.mp x.property).1 (lt_trans (half_pos hu₀) hu)
    have hsum_le : ‖weightedLatticeTheta p m v M c (surfaceScale (x : realSpace K) u)‖ ≤
        B * harmonicDomConst p m *
          ‖latticeTheta M ((1 / 2 : ℝ) • surfaceScale (x : realSpace K) u)‖ := by
      have hheq : weightedLatticeTheta p m v M c (surfaceScale (x : realSpace K) u) =
          ∑' a : M, c a * (archWeight p m v (surfaceScale (x : realSpace K) u) *
            archGaussianHarmonic p m (surfaceScale (x : realSpace K) u) (a : mixedSpace K)) := by
        rw [weightedLatticeTheta_def, ← tsum_mul_left]
        exact tsum_congr fun a ↦ by ring
      rw [hheq]
      have hy2 : ∀ w, 0 < ((1 / 2 : ℝ) • surfaceScale (x : realSpace K) u) w :=
        fun w ↦ mul_pos (by norm_num) (hpos w)
      have hsum_g := (summable_archGaussian M _ hy2).norm.mul_left (B * harmonicDomConst p m)
      have hlt_norm : ‖latticeTheta M ((1 / 2 : ℝ) • surfaceScale (x : realSpace K) u)‖ =
          ∑' a : M, ‖archGaussian ((1 / 2 : ℝ) • surfaceScale (x : realSpace K) u)
            (a : mixedSpace K)‖ := by
        rw [latticeTheta_def]
        have hpos_a (a : M) : archGaussian ((1 / 2 : ℝ) • surfaceScale (x : realSpace K) u)
            (a : mixedSpace K) =
            (‖archGaussian ((1 / 2 : ℝ) • surfaceScale (x : realSpace K) u)
              (a : mixedSpace K)‖ : ℂ) := by
          rw [archGaussian_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have hts : (∑' a : M, archGaussian ((1 / 2 : ℝ) • surfaceScale (x : realSpace K) u)
            (a : mixedSpace K)) =
            ((∑' a : M, ‖archGaussian ((1 / 2 : ℝ) • surfaceScale (x : realSpace K) u)
              (a : mixedSpace K)‖ : ℝ) : ℂ) := by
          rw [Complex.ofReal_tsum]; exact tsum_congr hpos_a
        rw [hts, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)]
      rw [hlt_norm, ← tsum_mul_left]
      refine tsum_of_norm_bounded hsum_g.hasSum fun a ↦ ?_
      rw [norm_mul, mul_assoc]
      exact mul_le_mul (hc a)
        (norm_archWeight_mul_archGaussianHarmonic_le p m v hpos _) (norm_nonneg _) hB0
    refine hsum_le.trans
      (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hB0 (harmonicDomConst_pos p m).le))
    refine norm_latticeTheta_le M (fun _ ↦ half_pos hδ) fun w ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, surfaceScale_apply]
    have hle : δ ≤ x.val w * u ^ (1 / (Module.finrank ℚ K : ℝ)) :=
      mul_le_mul (hC x hx x.property w).1 (Real.rpow_le_rpow (by positivity) hu.le (by positivity))
        (by positivity) ((mem_normOneSurface.mp x.property).1 w).le
    linarith
  have hint : Integrable (fun _ ↦ B * harmonicDomConst p m * ‖latticeTheta M fun _ ↦ δ / 2‖)
      ((surfaceHaar K).restrict (Subtype.val ⁻¹' D)) := by
    have := isFiniteMeasure_restrict.mpr (surfaceHaar_preimage_lt_top hD).ne
    exact integrable_const _
  have hcont : ∀ᵐ x ∂(surfaceHaar K).restrict (Subtype.val ⁻¹' D),
      ContinuousAt (fun u ↦ F u x) u₀ := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have hu : Continuous fun u : ℝ ↦ surfaceScale (x : realSpace K) u :=
      continuous_surfaceScale.comp (continuous_const.prodMk continuous_id)
    exact ContinuousAt.comp (g := weightedLatticeTheta p m v M c)
      (continuousAt_weightedLatticeTheta p m v M hB0 hc
        (surfaceScale_pos (mem_normOneSurface.mp x.property).1 hu₀))
      hu.continuousAt
  exact continuousAt_of_dominated hmeas hbound hint hcont

theorem isBigO_weightedMellinKernel_sub_const
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    {D : Set (realSpace K)} (hDm : MeasurableSet D) (hD : Bornology.IsBounded D)
    (hDS : D ⊆ normOneSurface K)
    (M : Submodule ℤ (mixedSpace K)) [DiscreteTopology M]
    {c : M → ℂ} {B : ℝ} (hB0 : 0 ≤ B) (hc : ∀ x, ‖c x‖ ≤ B) (r : ℝ) :
    (fun u ↦ weightedMellinKernel p m v D M c u - weightedMellinConst p m v D M c)
      =O[atTop] (fun u ↦ u ^ r) := by
  have hhalf_scale (x : realSpace K) {u : ℝ} (hu : 0 < u) :
      (1 / 2 : ℝ) • surfaceScale x u = surfaceScale x (u / (2 : ℝ) ^ Module.finrank ℚ K) := by
    ext w
    have hn : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    have h2 : ((2 : ℝ) ^ Module.finrank ℚ K) ^ (1 / (Module.finrank ℚ K : ℝ)) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        mul_one_div_cancel hn, Real.rpow_one]
    simp only [Pi.smul_apply, smul_eq_mul, surfaceScale_apply]
    rw [Real.div_rpow hu.le (by positivity), h2]
    ring
  obtain ⟨α, hα, C₀, hC₀, hdec⟩ := exists_norm_latticeTheta_surfaceScale_sub_one_le M hD hDS
  have hfin : surfaceHaar K (Subtype.val ⁻¹' D) < ∞ := surfaceHaar_preimage_lt_top hD
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ Module.finrank ℚ K := by positivity
  have hshift : Tendsto (fun u : ℝ ↦ u / (2 : ℝ) ^ Module.finrank ℚ K) atTop atTop :=
    tendsto_id.atTop_div_const h2n_pos
  have hα' : 0 < α / 2 := half_pos hα
  have hbound : ∀ᶠ u : ℝ in atTop,
      ‖weightedMellinKernel p m v D M c u - weightedMellinConst p m v D M c‖ ≤
        (B * harmonicDomConst p m * C₀ * (surfaceHaar K (Subtype.val ⁻¹' D)).toReal) *
          Real.exp (-(α / 2) * u ^ (Module.finrank ℚ K : ℝ)⁻¹) := by
    filter_upwards [hshift.eventually hdec, eventually_gt_atTop (0 : ℝ)] with u hu_dec hu
    have hconst_int : weightedMellinConst p m v D M c =
        ∫ x in Subtype.val ⁻¹' D,
          weightedLatticeThetaConst p m v M c (surfaceScale (x : realSpace K) u)
          ∂surfaceHaar K := by
      rw [weightedMellinConst]
      by_cases hdeg : harmonicDeg p m = 0
      · rw [ite_eq_left hdeg, ← integral_const_mul]
        refine setIntegral_congr_fun (measurable_subtypeVal hDm) fun x _ ↦ ?_
        rw [weightedLatticeThetaConst, ite_eq_left hdeg,
          archWeight_surfaceScale_of_deg_zero hdeg hv (mem_normOneSurface.mp x.property).1 hu]
      · simp [hdeg, weightedLatticeThetaConst]
    have hfin_m : IsFiniteMeasure ((surfaceHaar K).restrict (Subtype.val ⁻¹' D)) :=
      isFiniteMeasure_restrict.mpr hfin.ne
    have hconst_intbl : Integrable (fun x : normOneSurface K ↦
        weightedLatticeThetaConst p m v M c (surfaceScale (x : realSpace K) u))
        ((surfaceHaar K).restrict (Subtype.val ⁻¹' D)) := by
      rw [show (fun x : normOneSurface K ↦
          weightedLatticeThetaConst p m v M c (surfaceScale (x : realSpace K) u)) =
          fun x : normOneSurface K ↦
            if harmonicDeg p m = 0 then
              c 0 * archWeight p m v (x : realSpace K)
            else 0 by
        funext x
        rw [weightedLatticeThetaConst]
        split_ifs with hdeg
        · rw [archWeight_surfaceScale_of_deg_zero hdeg hv (mem_normOneSurface.mp x.property).1 hu]
        · rfl]
      split_ifs with hdeg
      · have hcont : Continuous fun x : normOneSurface K ↦
            c 0 * archWeight p m v (x : realSpace K) :=
          continuous_const.mul (continuous_iff_continuousAt.mpr fun x ↦
            (continuousAt_archWeight p m v (mem_normOneSurface.mp x.property).1).comp
              continuous_subtypeVal.continuousAt)
        refine Integrable.of_bound hcont.aestronglyMeasurable ‖c 0‖ ?_
        filter_upwards with x
        have hd (w : InfinitePlace K) : harmonicPlaceDeg p m w = 0 :=
          harmonicPlaceDeg_eq_zero_of_harmonicDeg_eq_zero hdeg w
        rw [norm_mul, norm_archWeight p m v (mem_normOneSurface.mp x.property).1]
        simp [hd]
      · exact integrable_zero _ _ _
    have hdiff_meas : AEStronglyMeasurable (fun x : normOneSurface K ↦
        weightedLatticeTheta p m v M c (surfaceScale (x : realSpace K) u) -
          weightedLatticeThetaConst p m v M c (surfaceScale (x : realSpace K) u))
        ((surfaceHaar K).restrict (Subtype.val ⁻¹' D)) := by
      have hscale : Continuous fun x : normOneSurface K ↦ surfaceScale (x : realSpace K) u :=
        continuous_surfaceScale.comp (continuous_subtypeVal.prodMk continuous_const)
      have hcont_th : Continuous fun x : normOneSurface K ↦
          weightedLatticeTheta p m v M c (surfaceScale (x : realSpace K) u) :=
        continuous_iff_continuousAt.mpr fun x ↦
          ContinuousAt.comp (g := weightedLatticeTheta p m v M c)
            (continuousAt_weightedLatticeTheta p m v M hB0 hc
              (surfaceScale_pos (mem_normOneSurface.mp x.property).1 hu)) hscale.continuousAt
      exact hcont_th.aestronglyMeasurable.sub hconst_intbl.aestronglyMeasurable
    have hpt_bound : ∀ᵐ x : normOneSurface K ∂(surfaceHaar K).restrict (Subtype.val ⁻¹' D),
        ‖weightedLatticeTheta p m v M c (surfaceScale (x : realSpace K) u) -
          weightedLatticeThetaConst p m v M c (surfaceScale (x : realSpace K) u)‖ ≤
          B * harmonicDomConst p m * C₀ *
            Real.exp (-(α / 2) * u ^ (Module.finrank ℚ K : ℝ)⁻¹) := by
      filter_upwards [ae_restrict_mem (measurable_subtypeVal hDm)] with x hx
      have hpos := surfaceScale_pos (mem_normOneSurface.mp x.property).1 hu
      have h1 := norm_weightedLatticeTheta_sub_const_le p m v M hB0 hc hpos
      rw [hhalf_scale x.val hu] at h1
      have h2 := hu_dec x.val hx
      have hpow_eq : (u / (2 : ℝ) ^ Module.finrank ℚ K) ^ (Module.finrank ℚ K : ℝ)⁻¹ =
          u ^ (Module.finrank ℚ K : ℝ)⁻¹ / 2 := by
        have hn : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
        rw [Real.div_rpow hu.le (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_inv_cancel₀ hn, Real.rpow_one]
      rw [hpow_eq] at h2
      have hexp_eq : -α * (u ^ (Module.finrank ℚ K : ℝ)⁻¹ / 2) =
          -(α / 2) * u ^ (Module.finrank ℚ K : ℝ)⁻¹ := by ring
      rw [hexp_eq] at h2
      calc ‖weightedLatticeTheta p m v M c (surfaceScale (x : realSpace K) u) -
              weightedLatticeThetaConst p m v M c (surfaceScale (x : realSpace K) u)‖
          ≤ B * harmonicDomConst p m * ‖latticeTheta M
              (surfaceScale x.val (u / (2 : ℝ) ^ Module.finrank ℚ K)) - 1‖ := h1
        _ ≤ B * harmonicDomConst p m *
              (C₀ * Real.exp (-(α / 2) * u ^ (Module.finrank ℚ K : ℝ)⁻¹)) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg hB0 (harmonicDomConst_pos p m).le)
        _ = B * harmonicDomConst p m * C₀ *
              Real.exp (-(α / 2) * u ^ (Module.finrank ℚ K : ℝ)⁻¹) := by ring
    have hdiff_intbl : Integrable (fun x : normOneSurface K ↦
        weightedLatticeTheta p m v M c (surfaceScale (x : realSpace K) u) -
          weightedLatticeThetaConst p m v M c (surfaceScale (x : realSpace K) u))
        ((surfaceHaar K).restrict (Subtype.val ⁻¹' D)) :=
      Integrable.of_bound hdiff_meas _ hpt_bound
    have hth_intbl : Integrable (fun x : normOneSurface K ↦
        weightedLatticeTheta p m v M c (surfaceScale (x : realSpace K) u))
        ((surfaceHaar K).restrict (Subtype.val ⁻¹' D)) := by
      have h := hdiff_intbl.add hconst_intbl
      exact h.congr (Filter.Eventually.of_forall fun x ↦ by simp)
    rw [weightedMellinKernel, hconst_int, ← integral_sub hth_intbl hconst_intbl]
    calc ‖∫ x in Subtype.val ⁻¹' D,
            (weightedLatticeTheta p m v M c (surfaceScale (x : realSpace K) u) -
              weightedLatticeThetaConst p m v M c (surfaceScale (x : realSpace K) u))
            ∂surfaceHaar K‖
        ≤ (B * harmonicDomConst p m * C₀ *
            Real.exp (-(α / 2) * u ^ (Module.finrank ℚ K : ℝ)⁻¹)) *
            ((surfaceHaar K).restrict (Subtype.val ⁻¹' D) univ).toReal :=
          norm_integral_le_of_norm_le_const hpt_bound
      _ = (B * harmonicDomConst p m * C₀ * (surfaceHaar K (Subtype.val ⁻¹' D)).toReal) *
            Real.exp (-(α / 2) * u ^ (Module.finrank ℚ K : ℝ)⁻¹) := by
          rw [Measure.restrict_apply_univ]; ring
  have hexp_bigO : (fun u ↦ weightedMellinKernel p m v D M c u -
      weightedMellinConst p m v D M c) =O[atTop]
      fun u : ℝ ↦ Real.exp (-(α / 2) * u ^ (Module.finrank ℚ K : ℝ)⁻¹) := by
    refine Asymptotics.IsBigO.of_bound
      (B * harmonicDomConst p m * C₀ * (surfaceHaar K (Subtype.val ⁻¹' D)).toReal) ?_
    filter_upwards [hbound] with u hu
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), neg_mul] using hu
  exact TauCeti.isBigO_rpow_of_isBigO_exp_neg hα'
    (inv_pos.mpr (Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K)))) hexp_bigO r

private theorem weightedDualMellinKernel_eq
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (D : Set (realSpace K))
    (L M : Submodule ℤ (mixedSpace K))
    [Fintype (M ⧸ L.comap M.subtype)] (c : M → ℂ) (u : ℝ) :
    weightedDualMellinKernel p m v D L M c u =
      (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
        weightedMellinKernel p m (-v) D⁻¹ (mixedDual K L)
          (fun ξ ↦ cosetDualWeight L M c (ξ : mixedSpace K)) u := by
  rw [weightedDualMellinKernel, weightedMellinKernel, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ ?_)
  unfold weightedDualTheta weightedLatticeTheta; ring

private theorem weightedDualMellinConst_eq
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (D : Set (realSpace K))
    (L M : Submodule ℤ (mixedSpace K))
    [Fintype (M ⧸ L.comap M.subtype)] (c : M → ℂ) :
    weightedDualMellinConst p m v D L M c =
      (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
        weightedMellinConst p m (-v) D⁻¹ (mixedDual K L)
          (fun ξ ↦ cosetDualWeight L M c (ξ : mixedSpace K)) := by
  rw [weightedDualMellinConst, weightedMellinConst]
  by_cases hdeg : harmonicDeg p m = 0
  · simp only [hdeg, ↓reduceIte, pow_zero, mul_one, cosetDualWeight, ZeroMemClass.coe_zero,
      mixedInner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    ring
  · simp [hdeg]

private theorem norm_cosetDualWeight_le (L M : Submodule ℤ (mixedSpace K))
    [Fintype (M ⧸ L.comap M.subtype)] (c : M → ℂ) (ξ : mixedSpace K) :
    ‖cosetDualWeight L M c ξ‖ ≤ ∑ q : M ⧸ L.comap M.subtype, ‖c q.out‖ := by
  unfold cosetDualWeight
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
  rw [norm_mul, Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * Complex.I *
      (mixedInner K (q.out : mixedSpace K) ξ : ℂ)).re = 0 := by
    simp [Complex.mul_re]
  rw [hre, Real.exp_zero, mul_one]

/-- **The Mellin `WeakFEPair` attached to a weighted harmonic theta kernel** for `L ≤ M` of
finite index, weight `k = 1 / 2`, and root number `ε = 1`. -/
def weightedMellinFEPair
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {L M : Submodule ℤ (mixedSpace K)}
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M]
    (hLM : L ≤ M) [Fintype (M ⧸ L.comap M.subtype)]
    {c : M → ℂ} (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.val, hLM ℓ.property⟩) = c x) :
    WeakFEPair ℂ :=
  have hc_bdd : ∃ B ≥ 0, ∀ x : M, ‖c x‖ ≤ B := by
    refine ⟨∑ q : M ⧸ L.comap M.subtype, ‖c q.out‖,
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun x ↦ ?_⟩
    set q : M ⧸ L.comap M.subtype := Submodule.Quotient.mk x
    have hdiff : x - q.out ∈ L.comap M.subtype := by
      rw [← Submodule.Quotient.eq]; exact (Submodule.Quotient.mk_out q).symm
    have heq : c x = c q.out := by
      have hx : x = q.out + ⟨(x - q.out : M).val, hLM hdiff⟩ := Subtype.ext (by simp)
      conv_lhs => rw [hx]
      exact hc_per q.out ⟨(x - q.out : M).val, hdiff⟩
    rw [heq]
    exact Finset.single_le_sum (fun i _ ↦ norm_nonneg (c i.out)) (Finset.mem_univ q)
  have hnegv : ∑ w : InfinitePlace K, (mult w : ℝ) * (-v) w = 0 := by
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hv, neg_zero]
  have hDinv := hD.inv
  { f := weightedMellinKernel p m v D M c
    g := weightedDualMellinKernel p m v D L M c
    f₀ := weightedMellinConst p m v D M c
    g₀ := weightedDualMellinConst p m v D L M c
    k := 1 / 2
    hk := by norm_num
    ε := 1
    hε := one_ne_zero
    hf_int := (continuousOn_weightedMellinKernel p m v hD.measurableSet hD.isBounded M
      hc_bdd.choose_spec.1 hc_bdd.choose_spec.2).locallyIntegrableOn measurableSet_Ioi
    hg_int := by
      have hcont : ContinuousOn (weightedDualMellinKernel p m v D L M c) (Ioi 0) := by
        have hfun : weightedDualMellinKernel p m v D L M c =
            fun u ↦ ((ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m) *
              weightedMellinKernel p m (-v) D⁻¹ (mixedDual K L)
                (fun ξ ↦ cosetDualWeight L M c (ξ : mixedSpace K)) u :=
          funext fun u ↦ weightedDualMellinKernel_eq p m v D L M c u
        rw [hfun]
        exact continuousOn_const.mul (continuousOn_weightedMellinKernel p m (-v)
          hDinv.measurableSet hDinv.isBounded (mixedDual K L)
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (fun ξ ↦ norm_cosetDualWeight_le L M c ξ.val))
      exact hcont.locallyIntegrableOn measurableSet_Ioi
    hf_top := fun r ↦ isBigO_weightedMellinKernel_sub_const p m v hv hD.measurableSet
      hD.isBounded hD.subset M hc_bdd.choose_spec.1 hc_bdd.choose_spec.2 r
    hg_top := fun r ↦ by
      have hfun : (fun u ↦ weightedDualMellinKernel p m v D L M c u -
          weightedDualMellinConst p m v D L M c) =
          fun u ↦ ((ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m) *
            (weightedMellinKernel p m (-v) D⁻¹ (mixedDual K L)
              (fun ξ ↦ cosetDualWeight L M c (ξ : mixedSpace K)) u -
            weightedMellinConst p m (-v) D⁻¹ (mixedDual K L)
              (fun ξ ↦ cosetDualWeight L M c (ξ : mixedSpace K))) :=
        funext fun u ↦ by
          rw [weightedDualMellinKernel_eq, weightedDualMellinConst_eq, ← mul_sub]
      rw [hfun]
      exact (isBigO_weightedMellinKernel_sub_const p m (-v) hnegv hDinv.measurableSet
        hDinv.isBounded hDinv.subset (mixedDual K L)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (fun ξ ↦ norm_cosetDualWeight_le L M c ξ.val)
        r).const_mul_left _
    h_feq := fun t ht ↦ by
      rw [one_mul, smul_eq_mul]
      exact weightedMellinKernel_inv p m v D hLM hc_per ht }

@[simp]
theorem weightedMellinFEPair_f₀
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {L M : Submodule ℤ (mixedSpace K)}
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M]
    (hLM : L ≤ M) [Fintype (M ⧸ L.comap M.subtype)]
    {c : M → ℂ} (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.val, hLM ℓ.property⟩) = c x) :
    (weightedMellinFEPair p m v hv hD hLM hc_per).f₀ = weightedMellinConst p m v D M c := (rfl)

@[simp]
theorem weightedMellinFEPair_g₀
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {L M : Submodule ℤ (mixedSpace K)}
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M]
    (hLM : L ≤ M) [Fintype (M ⧸ L.comap M.subtype)]
    {c : M → ℂ} (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.val, hLM ℓ.property⟩) = c x) :
    (weightedMellinFEPair p m v hv hD hLM hc_per).g₀ =
      weightedDualMellinConst p m v D L M c := (rfl)

@[simp]
theorem weightedMellinFEPair_k
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {L M : Submodule ℤ (mixedSpace K)}
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M]
    (hLM : L ≤ M) [Fintype (M ⧸ L.comap M.subtype)]
    {c : M → ℂ} (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.val, hLM ℓ.property⟩) = c x) :
    (weightedMellinFEPair p m v hv hD hLM hc_per).k = 1 / 2 := (rfl)

end TauCeti.LFunctions
