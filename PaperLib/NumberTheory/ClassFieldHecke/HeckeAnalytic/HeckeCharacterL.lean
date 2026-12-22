/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeLatticeWeight
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.ThreeFourOne

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Analytic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Multiplicative
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Restrict
import TauCeti.NumberTheory.LFunctions.DedekindZeta.UnitQuotient
import TauCeti.NumberTheory.LSeries.Landau.Basic
import TauCeti.NumberTheory.LSeries.Landau.Laplace
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.FundamentalCone
import TauCeti.NumberTheory.NumberField.Global.RayClass.Basic
import TauCeti.NumberTheory.NumberField.Global.RayClass.Exact
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# Analytic continuation and nonvanishing of unitary Hecke L-functions

For every number field `K` (universe-polymorphic `K : Type*`) and every unitary Hecke character
`χ : HeckeCharacter K` (`χ.shift = 0`), this file proves:
1. **Analytic continuation** (`exists_analyticOnNhd_eqOn_LSeries_unitaryHeckeCharacter`):
   If `∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * t)`, then the L-series
   `LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction)` extends to a
   function analytic on `{s : ℂ | 0 < s.re}`.
2. **Boundary nonvanishing** (`unitaryHeckeLFunction_ne_zero_of_one_le_re`):
   The analytic continuation is nonzero on `{s : ℂ | 1 ≤ s.re}`, combining the 3-4-1 inequality
   with Landau's theorem in the quadratic case.
-/

public noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.InfinitePlace.Completion NumberField.mixedEmbedding
  NumberField.mixedEmbedding.fundamentalCone NumberField.Units Set Submodule
  TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
  TauCeti.NumberField.mixedEmbedding Topology
open scoped BigOperators ComplexOrder NumberField Pointwise nonZeroDivisors

namespace TauCeti.LFunctions

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

private theorem absNorm_pos_nz (J : (Ideal (𝓞 K))⁰) : 0 < Ideal.absNorm (J : Ideal (𝓞 K)) :=
  Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff (I := (J : Ideal (𝓞 K)))).not.mpr
    (nonZeroDivisors.coe_ne_zero J))

/-! ### 1. Ideal-class decomposition and analytic continuation -/

/-- Every ideal class in `ClassGroup (𝓞 K)` has an integral ideal representative coprime to
`χ.finiteConductor`. -/
private theorem exists_rep_coprime (χ : HeckeCharacter K) (c : ClassGroup (𝓞 K)) :
    ∃ J : (Ideal (𝓞 K))⁰, (finiteConductorModulus χ).IsCoprimeTo (J : Ideal (𝓞 K)) ∧
      ClassGroup.mk0 J = c := by
  obtain ⟨r, rfl⟩ := rayClassToClassGroup_surjective (finiteConductorModulus χ) c
  obtain ⟨J, rfl⟩ := idealClass_surjective (finiteConductorModulus χ) r
  have hcop : (finiteConductorModulus χ).IsCoprimeTo (J : Ideal (𝓞 K)) :=
    Modulus.mem_integralIdealsPrimeTo.mp J.property
  refine ⟨⟨J.val, mem_nonZeroDivisors_of_ne_zero (Modulus.isCoprimeTo_iff.mp hcop).1⟩, hcop, ?_⟩
  rw [idealClass_apply, rayClassToClassGroup_rayClassMk, ← ClassGroup.mk_mk0 (K := K)]
  congr 1
  apply Units.ext
  exact (NumberFieldArithmetic.coe_integralIdealsAwayHom
    (finiteConductorModulus χ).support J).symm

private def localCosetDualWeight (L M : Submodule ℤ (mixedSpace K))
    [Fintype (M ⧸ L.comap M.subtype)] (c : M → ℂ) (ξ : mixedSpace K) : ℂ :=
  ∑ q : M ⧸ L.comap M.subtype,
    c q.out * Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      (mixedInner K (q.out : mixedSpace K) ξ : ℂ))

private theorem norm_localCosetDualWeight_le (L M : Submodule ℤ (mixedSpace K))
    [Fintype (M ⧸ L.comap M.subtype)] (c : M → ℂ) (ξ : mixedSpace K) :
    ‖localCosetDualWeight L M c ξ‖ ≤ ∑ q : M ⧸ L.comap M.subtype, ‖c q.out‖ := by
  unfold localCosetDualWeight
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
  rw [norm_mul, Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * Complex.I *
      (mixedInner K (q.out : mixedSpace K) ξ : ℂ)).re = 0 := by
    simp [Complex.mul_re]
  rw [hre, Real.exp_zero, mul_one]

omit [NumberField K] in
private theorem localWeighted_bdd {L M : Submodule ℤ (mixedSpace K)}
    (hLM : L ≤ M) [Finite (M ⧸ L.comap M.subtype)]
    {c : M → ℂ} (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.val, hLM ℓ.property⟩) = c x) :
    ∃ B ≥ 0, ∀ x : M, ‖c x‖ ≤ B := by
  let _ : Fintype (M ⧸ L.comap M.subtype) := Fintype.ofFinite _
  refine ⟨∑ q : M ⧸ L.comap M.subtype, ‖c q.out‖,
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun x ↦ ?_⟩
  set q : M ⧸ L.comap M.subtype := Submodule.Quotient.mk x
  have hdiff : x - q.out ∈ L.comap M.subtype := by
    rw [← Submodule.Quotient.eq]; exact (Submodule.Quotient.mk_out q).symm
  have heq : c x = c q.out := by
    have hx : x = q.out + ⟨(x - q.out : M).val, hLM hdiff⟩ := Subtype.ext (by simp)
    conv_lhs => rw [hx]; exact hc_per q.out ⟨(x - q.out : M).val, hdiff⟩
  rw [heq]
  exact Finset.single_le_sum (fun i _ ↦ norm_nonneg (c i.out)) (Finset.mem_univ q)

private theorem localWeighted_coset_pois
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    {L : Submodule ℤ (mixedSpace K)} [DiscreteTopology L] [IsZLattice ℝ L]
    {y : realSpace K} (hy : ∀ w, 0 < y w) (a : mixedSpace K) :
    (∑' ℓ : L, archGaussianHarmonic p m y (a + (ℓ : mixedSpace K))) =
      (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
        (∏ w : InfinitePlace K, ((y w : ℂ) ^ harmonicPlaceDeg p m w)⁻¹) *
        (archNorm y : ℂ) ^ (-(1 / 2 : ℂ)) *
        ∑' ξ : mixedDual K L,
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (mixedInner K a (ξ : mixedSpace K) : ℂ)) *
            archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K) := by
  have h1 := tsum_eq_tsum_mixedDual_mixedFourier K L (archGaussianHarmonicSchwartz p m y hy) a
  simp only [archGaussianHarmonicSchwartz_apply] at h1
  rw [h1]
  have h2 : (fun ξ : mixedDual K L ↦
      mixedFourier K (archGaussianHarmonic p m y) (ξ : mixedSpace K) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (mixedInner K a (ξ : mixedSpace K) : ℂ))) =
      fun ξ : mixedDual K L ↦
        ((-Complex.I) ^ harmonicDeg p m *
          (∏ w : InfinitePlace K, ((y w : ℂ) ^ harmonicPlaceDeg p m w)⁻¹) *
          (archNorm y : ℂ) ^ (-(1 / 2 : ℂ))) *
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (mixedInner K a (ξ : mixedSpace K) : ℂ)) *
            archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K)) := by
    funext ξ; rw [mixedFourier_archGaussianHarmonic p m y hy]; ring
  have hf_eq : ⇑(archGaussianHarmonicSchwartz p m y hy) = archGaussianHarmonic p m y :=
    funext fun x ↦ archGaussianHarmonicSchwartz_apply p m y hy x
  rw [hf_eq, h2, tsum_mul_left]; ring

private theorem localWeightedLatticeTheta_inv
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) {L M : Submodule ℤ (mixedSpace K)}
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M]
    (hLM : L ≤ M) [Fintype (M ⧸ L.comap M.subtype)]
    {c : M → ℂ} (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.val, hLM ℓ.property⟩) = c x)
    {y : realSpace K} (hy : ∀ w, 0 < y w) :
    weightedLatticeTheta p m v M c y =
      (archNorm y : ℂ) ^ (-(1 / 2 : ℂ)) *
        ((ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
          weightedLatticeTheta p m (-v) (mixedDual K L)
            (fun ξ ↦ localCosetDualWeight L M c (ξ : mixedSpace K)) y⁻¹) := by
  let Q := M ⧸ L.comap M.subtype
  obtain ⟨B, -, hB⟩ := localWeighted_bdd hLM hc_per
  let e : Q × L ≃ M :=
    { toFun := fun z ↦ z.1.out + ⟨z.2.val, hLM z.2.property⟩
      invFun := fun x ↦
        (Submodule.Quotient.mk x,
          ⟨(x - (Submodule.Quotient.mk (p := L.comap M.subtype) x).out : M).val, by
            have hmem : x - (Submodule.Quotient.mk (p := L.comap M.subtype) x).out ∈
                L.comap M.subtype := by
              rw [← Submodule.Quotient.eq]; exact (Submodule.Quotient.mk_out _).symm
            exact hmem⟩)
      left_inv := fun ⟨q, ℓ⟩ ↦ by
        have hmk : Submodule.Quotient.mk (p := L.comap M.subtype)
            (q.out + ⟨ℓ.val, hLM ℓ.property⟩) = q := by
          have hℓ0 : Submodule.Quotient.mk (p := L.comap M.subtype) ⟨ℓ.val, hLM ℓ.property⟩ = 0 :=
            (Submodule.Quotient.mk_eq_zero _).mpr ℓ.property
          rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_out, hℓ0, add_zero]
        exact Prod.ext hmk (Subtype.ext (by simp [hmk]))
      right_inv := fun x ↦ Subtype.ext (by simp) }
  have hsum_M : Summable fun x : M ↦ c x * archGaussianHarmonic p m y (x : mixedSpace K) := by
    have hW : archWeight p m v y ≠ 0 := by
      rw [archWeight_def, Finset.prod_ne_zero_iff]
      intro w _
      exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (hy w).ne'))
    exact ((summable_weighted_archGaussianHarmonic p m v M hB hy).mul_left
      (archWeight p m v y)⁻¹).congr fun x ↦ by field_simp [hW]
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
    exact tsum_congr fun ℓ ↦ by simp only [e, Equiv.coe_fn_mk, hc_per, Submodule.coe_add]
  have hy' : ∀ w, 0 < y⁻¹ w := fun w ↦ inv_pos.mpr (hy w)
  have hsum_dual (q : Q) :
      Summable fun ξ : mixedDual K L ↦
        c q.out * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (mixedInner K (q.out : mixedSpace K) (ξ : mixedSpace K) : ℂ)) *
          archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K)) := by
    refine Summable.of_norm_bounded
      ((summable_archGaussianHarmonic p m (mixedDual K L) hy').norm.mul_left ‖c q.out‖) fun ξ ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_exp,
      show (2 * (Real.pi : ℂ) * Complex.I *
        (mixedInner K (q.out : mixedSpace K) (ξ : mixedSpace K) : ℂ)).re = 0 by
        simp [Complex.mul_re],
      Real.exp_zero, one_mul]
  rw [weightedLatticeTheta_def, weightedLatticeTheta_def, htsum_split]
  simp_rw [localWeighted_coset_pois p m hy]
  have hswap : (∑ q : Q, c q.out * ∑' ξ : mixedDual K L,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (mixedInner K (q.out : mixedSpace K) (ξ : mixedSpace K) : ℂ)) *
        archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K)) =
      ∑' ξ : mixedDual K L, localCosetDualWeight L M c (ξ : mixedSpace K) *
        archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K) := by
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun q _ ↦ hsum_dual q)]
    refine tsum_congr fun ξ ↦ ?_
    rw [localCosetDualWeight, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  set C₀ : ℂ := (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
    (∏ w : InfinitePlace K, ((y w : ℂ) ^ harmonicPlaceDeg p m w)⁻¹) *
    (archNorm y : ℂ) ^ (-(1 / 2 : ℂ))
  have hpull : (∑ q : Q, c q.out * (C₀ * ∑' ξ : mixedDual K L,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (mixedInner K (q.out : mixedSpace K) (ξ : mixedSpace K) : ℂ)) *
        archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K))) =
      C₀ * ∑' ξ : mixedDual K L, localCosetDualWeight L M c (ξ : mixedSpace K) *
        archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K) := by
    rw [← hswap, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hpull]
  have hW := archWeight_mul_inv_pow p m v hy
  set S_dual : ℂ := ∑' ξ : mixedDual K L,
    localCosetDualWeight L M c (ξ : mixedSpace K) * archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K)
  change archWeight p m v y * (C₀ * S_dual) =
    (archNorm y : ℂ) ^ (-(1 / 2 : ℂ)) * ((ZLattice.covolume L : ℂ)⁻¹ *
      (-Complex.I) ^ harmonicDeg p m * (archWeight p m (-v) y⁻¹ * S_dual))
  rw [← hW]
  dsimp only [C₀]
  ring

private def localWeightedFEPair
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {L M : Submodule ℤ (mixedSpace K)}
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M]
    (hLM : L ≤ M) [Fintype (M ⧸ L.comap M.subtype)]
    {c : M → ℂ} (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.val, hLM ℓ.property⟩) = c x) :
    WeakFEPair ℂ :=
  have hc_bdd : ∃ B ≥ 0, ∀ x : M, ‖c x‖ ≤ B := localWeighted_bdd hLM hc_per
  have hnegv : ∑ w : InfinitePlace K, (mult w : ℝ) * (-v) w = 0 := by
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hv, neg_zero]
  have hDinv := hD.inv
  { f := weightedMellinKernel p m v D M c
    g := fun u ↦ (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
      weightedMellinKernel p m (-v) D⁻¹ (mixedDual K L)
        (fun ξ ↦ localCosetDualWeight L M c (ξ : mixedSpace K)) u
    f₀ := weightedMellinConst p m v D M c
    g₀ := weightedDualMellinConst p m v D L M c
    k := 1 / 2
    hk := by norm_num
    ε := 1
    hε := one_ne_zero
    hf_int := (continuousOn_weightedMellinKernel p m v hD.measurableSet hD.isBounded M
      hc_bdd.choose_spec.1 hc_bdd.choose_spec.2).locallyIntegrableOn measurableSet_Ioi
    hg_int := (continuousOn_const.mul (continuousOn_weightedMellinKernel p m (-v)
      hDinv.measurableSet hDinv.isBounded (mixedDual K L)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (fun ξ ↦ norm_localCosetDualWeight_le L M c ξ.val))).locallyIntegrableOn measurableSet_Ioi
    hf_top := fun r ↦ isBigO_weightedMellinKernel_sub_const p m v hv hD.measurableSet
      hD.isBounded hD.subset M hc_bdd.choose_spec.1 hc_bdd.choose_spec.2 r
    hg_top := fun r ↦ by
      have hg₀_eq : weightedDualMellinConst p m v D L M c =
          (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
            weightedMellinConst p m (-v) D⁻¹ (mixedDual K L)
              (fun ξ ↦ localCosetDualWeight L M c (ξ : mixedSpace K)) := by
        rw [weightedDualMellinConst_def, weightedMellinConst_def]
        by_cases hdeg : harmonicDeg p m = 0
        · have hinner0 (x : mixedSpace K) : mixedInner K x 0 = 0 := by
            rw [← mixedInnerBilin_apply, map_zero]
          simp only [hdeg, ↓reduceIte, pow_zero, mul_one, localCosetDualWeight,
            ZeroMemClass.coe_zero, hinner0, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
          ring
        · simp [hdeg]
      have hfun : (fun u ↦ (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
            weightedMellinKernel p m (-v) D⁻¹ (mixedDual K L)
              (fun ξ ↦ localCosetDualWeight L M c (ξ : mixedSpace K)) u -
            weightedDualMellinConst p m v D L M c) =
          fun u ↦ ((ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m) *
            (weightedMellinKernel p m (-v) D⁻¹ (mixedDual K L)
              (fun ξ ↦ localCosetDualWeight L M c (ξ : mixedSpace K)) u -
            weightedMellinConst p m (-v) D⁻¹ (mixedDual K L)
              (fun ξ ↦ localCosetDualWeight L M c (ξ : mixedSpace K))) :=
        funext fun u ↦ by rw [hg₀_eq, ← mul_sub]
      rw [hfun]
      exact (isBigO_weightedMellinKernel_sub_const p m (-v) hnegv hDinv.measurableSet
        hDinv.isBounded hDinv.subset (mixedDual K L)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        (fun ξ ↦ norm_localCosetDualWeight_le L M c ξ.val) r).const_mul_left _
    h_feq := fun u hu ↦ by
      rw [one_mul, smul_eq_mul, ← one_div]
      have hpre : surfaceInv K ⁻¹' (Subtype.val ⁻¹' D⁻¹) = Subtype.val ⁻¹' D := by
        ext x; simp
      have hpt (x : normOneSurface K) :
          weightedLatticeTheta p m v M c (surfaceScale (x : realSpace K) (1 / u)) =
            ((u ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
              ((ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
                weightedLatticeTheta p m (-v) (mixedDual K L)
                  (fun ξ ↦ localCosetDualWeight L M c (ξ : mixedSpace K))
                  (surfaceScale (surfaceInv K x : realSpace K) u)) := by
        have hpos := surfaceScale_pos (mem_normOneSurface.mp x.property).1 (one_div_pos.mpr hu)
        rw [localWeightedLatticeTheta_inv p m v hLM hc_per hpos,
          archNorm_surfaceScale_of_mem_normOneSurface x.property (one_div_pos.mpr hu).le,
          surfaceScale_inv _ (one_div_pos.mpr hu).le, one_div, inv_inv, surfaceInv_apply,
          Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg hu.le, ← Complex.cpow_neg,
          neg_neg, Complex.ofReal_cpow hu.le]
        norm_num
      rw [weightedMellinKernel_def, weightedMellinKernel_def,
        integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
        integral_const_mul, ← hpre,
        measurePreserving_surfaceInv.setIntegral_preimage_emb (surfaceInv K).measurableEmbedding
          (fun x : normOneSurface K ↦ weightedLatticeTheta p m (-v) (mixedDual K L)
            (fun ξ ↦ localCosetDualWeight L M c (ξ : mixedSpace K)) (surfaceScale x.val u))]
      ring }

/-- For a normalized unitary Hecke character `χ` (`χ.shift = 0`, `heckeAvgImShift χ = 0`), the
function `s ↦ (s - 1) * L(χ, s)` extends analytically to `{s : ℂ | 0 < s.re}`, and its value at
`s = 1` vanishes whenever `χ ≠ 1`. -/
theorem exists_analyticOnNhd_sub_one_mul_LSeries_normalized
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (havg : heckeAvgImShift χ = 0) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G {s : ℂ | 0 < s.re} ∧
      (∀ s : ℂ, 1 < s.re →
        G s = (s - 1) *
          LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s) ∧
      (χ ≠ 1 → G 1 = 0) := by
  set p := heckeRealParity χ
  set m := heckeComplexFreq χ
  set v := heckeImagExp χ
  have hv_sum : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0 :=
    sum_mult_heckeImagExp_eq_zero χ
  set D := unitFundamentalDomain K
  have hD : IsUnitFundamentalDomain K D := isUnitFundamentalDomain_unitFundamentalDomain
  choose J hJ_cop hJ_cls using fun c : ClassGroup (𝓞 K) ↦ exists_rep_coprime χ c⁻¹
  set 𝔣0 : (Ideal (𝓞 K))⁰ := ⟨χ.finiteConductor,
    mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩
  let M (c : ClassGroup (𝓞 K)) : Submodule ℤ (mixedSpace K) :=
    idealLattice K (FractionalIdeal.mk0 K (J c))
  let L (c : ClassGroup (𝓞 K)) : Submodule ℤ (mixedSpace K) :=
    idealLattice K (FractionalIdeal.mk0 K (J c * 𝔣0))
  have hLM (c : ClassGroup (𝓞 K)) : L c ≤ M c := idealLattice_mul_le (J c) 𝔣0
  have hfinQ (c : ClassGroup (𝓞 K)) :
      Finite (M c ⧸ (L c).comap (M c).subtype) := by
    have hfin_q : Finite (𝓞 K ⧸ χ.finiteConductor) :=
      Ring.HasFiniteQuotients.finiteQuotient χ.finiteConductor_ne_bot
    exact Finite.of_equiv (𝓞 K ⧸ χ.finiteConductor)
      (latticeQuotientEquivQuotient χ (J c) (hJ_cop c)).symm.toEquiv
  let fePair (c : ClassGroup (𝓞 K)) : WeakFEPair ℂ :=
    let _ : Fintype (M c ⧸ (L c).comap (M c).subtype) := Fintype.ofFinite _
    localWeightedFEPair p m v hv_sum hD (hLM c) (finiteCondLatticeWeight_add_mem χ (J c))
  let classCoeff (c : ClassGroup (𝓞 K)) : ℂ :=
    ((χ.idealCharacter ⟨FractionalIdeal.mk0 K (J c), coe_mk0_mem_idealsPrimeTo (hJ_cop c)⟩)⁻¹ : ℂˣ)
  let Φ (c : ClassGroup (𝓞 K)) (s : ℂ) : ℂ :=
    (s - 1) * (fePair c).Λ₀ (s / 2) -
      (2 * (s - 1) / s) * (fePair c).f₀ + 2 * (fePair c).g₀
  let num (s : ℂ) : ℂ :=
    ∑ c : ClassGroup (𝓞 K),
      classCoeff c * ((Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s) * Φ c s
  let den (s : ℂ) : ℂ := (torsionOrder K : ℂ) * heckeGammaFactor p m v s
  have ht0 : (torsionOrder K : ℂ) ≠ 0 := by
    have hpos : 0 < torsionOrder K := by
      rw [torsionOrder]; exact Nat.card_pos
    exact Nat.cast_ne_zero.mpr hpos.ne'
  refine ⟨fun s ↦ num s / den s, ?_, ?_, ?_⟩
  · -- Analyticity of `num / den` on `{s | 0 < s.re}`.
    intro s hs
    have hs_pos : 0 < s.re := hs
    have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs_pos
    have hnum : AnalyticAt ℂ num s := by
      dsimp only [num]
      refine Finset.analyticAt_fun_sum _ fun c _ ↦ ?_
      have hNpos : 0 < (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℝ) :=
        Nat.cast_pos.mpr (absNorm_pos_nz (J c))
      have hcpow : AnalyticAt ℂ (fun z : ℂ ↦ (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ z) s :=
        (Differentiable.analyticAt (fun z ↦ differentiableAt_id.const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr hNpos.ne'))) s)
      have hΦ : AnalyticAt ℂ (Φ c) s := by
        have hΛ₀ : AnalyticAt ℂ (fun z : ℂ ↦ (fePair c).Λ₀ (z / 2)) s :=
          AnalyticAt.comp (g := (fePair c).Λ₀) (f := fun z : ℂ ↦ z / 2)
            ((fePair c).differentiable_Λ₀.analyticAt (s / 2))
            (analyticAt_id.div analyticAt_const two_ne_zero)
        have h1 : AnalyticAt ℂ (fun z : ℂ ↦ (z - 1) * (fePair c).Λ₀ (z / 2)) s :=
          (analyticAt_id.sub analyticAt_const).mul hΛ₀
        have h2 : AnalyticAt ℂ (fun z : ℂ ↦ (2 * (z - 1) / z) * (fePair c).f₀) s :=
          ((analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).div analyticAt_id hs0).mul
            analyticAt_const
        exact (h1.sub h2).add analyticAt_const
      exact (analyticAt_const.mul hcpow).mul hΦ
    have hgamma_an : AnalyticOnNhd ℂ (heckeGammaFactor p m v) {z : ℂ | 0 < z.re} :=
      DifferentiableOn.analyticOnNhd
        (fun z hz ↦ (differentiableAt_heckeGammaFactor_of_re_pos p m v hz).differentiableWithinAt)
        (isOpen_lt continuous_const Complex.continuous_re)
    have hden : AnalyticAt ℂ den s := analyticAt_const.mul (hgamma_an s hs)
    have hden0 : den s ≠ 0 := mul_ne_zero ht0 (heckeGammaFactor_ne_zero_of_re_pos p m v hs)
    exact hnum.div hden hden0
  · -- Agreement with `(s - 1) * L(χ, s)` on `{s | 1 < s.re}`.
    intro s hs
    have hs0 : 0 < s.re := zero_lt_one.trans hs
    have hs_ne0 : s ≠ 0 := fun h ↦ by simp [h] at hs0
    have hs_ne1 : s ≠ 1 := fun h ↦ by simp [h] at hs
    have hden0 : den s ≠ 0 := mul_ne_zero ht0 (heckeGammaFactor_ne_zero_of_re_pos p m v hs0)
    rw [div_eq_iff hden0]
    have hΦ_eq (c : ClassGroup (𝓞 K)) :
        Φ c s = (s - 1) * mellin (fun u : ℝ ↦ (fePair c).f u - (fePair c).f₀) (s / 2) := by
      have hhalf : (fePair c).k < (s / 2).re := by
        change (1 / 2 : ℝ) < (s / 2).re
        rw [Complex.div_ofNat_re]; linarith
      have hm := ((fePair c).hasMellin hhalf).2
      rw [hm, WeakFEPair.Λ]
      have hε : (fePair c).ε = 1 := rfl
      have hk : (fePair c).k = 1 / 2 := rfl
      rw [hε, hk]
      simp only [smul_eq_mul]
      have h1s : (1 / 2 : ℂ) - s / 2 ≠ 0 := by
        intro h
        apply hs_ne1
        linear_combination -2 * h
      change (s - 1) * (fePair c).Λ₀ (s / 2) - (2 * (s - 1) / s) * (fePair c).f₀ +
          2 * (fePair c).g₀ =
        (s - 1) * ((fePair c).Λ₀ (s / 2) - 1 / (s / 2) * (fePair c).f₀ -
          1 / ((1 / 2 : ℝ) - s / 2) * (fePair c).g₀)
      push_cast
      field_simp [hs_ne0, h1s]
      ring
    have hunfold (c : ClassGroup (𝓞 K)) :
        classCoeff c * ((Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s) *
          mellin (fun u : ℝ ↦ (fePair c).f u - (fePair c).f₀) (s / 2) =
        den s * ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
          (unitaryHeckeWeight χ hχ).val (𝔟 : Ideal (𝓞 K)) *
            (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
      have hm_eq := mellin_weightedMellinKernel_sub_const p m v hv_sum hD (J c)
        zero_le_one (norm_finiteCondLatticeWeight_le_one hχ (J c))
        (finiteCondLatticeWeight_unit_compat hχ havg (J c)) hs
      have hfe_f : (fun u : ℝ ↦ (fePair c).f u - (fePair c).f₀) =
          fun u : ℝ ↦ weightedMellinKernel p m v D (M c) (finiteCondLatticeWeight χ (J c)) u -
            weightedMellinConst p m v D (M c) (finiteCondLatticeWeight χ (J c)) := rfl
      rw [hfe_f, hm_eq]
      set Ic : (FractionalIdeal (𝓞 K)⁰ K)ˣ := FractionalIdeal.mk0 K (J c)
      have hcls_inv : (ClassGroup.mk K Ic)⁻¹ = c := by
        rw [ClassGroup.mk_mk0, hJ_cls c, inv_inv]
      let e_cls : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c} ≃
          {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = (ClassGroup.mk K Ic)⁻¹} :=
        Equiv.subtypeEquivRight fun _ ↦ by rw [hcls_inv]
      let e_cone : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c} × torsion K ≃
          idealSet K (J c) :=
        (Equiv.prodCongr e_cls (Equiv.refl _)).trans <|
          (idealLatticeFundamentalConeEquiv Ic).trans
            (idealSetEquivIdealLatticeFundamentalCone K (J c)).symm
      have he_cone_val (𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c}) (ζ : torsion K) :
          ((e_cone (𝔟, ζ) : idealSet K (J c)) : mixedSpace K) =
            (ζ : (𝓞 K)ˣ) • mixedEmbedding K (coneGen Ic (e_cls 𝔟)) := by
        have h1 := coe_idealSetEquivIdealLatticeFundamentalCone (K := K) (J := J c) (e_cone (𝔟, ζ))
        have h2 : idealSetEquivIdealLatticeFundamentalCone K (J c) (e_cone (𝔟, ζ)) =
            idealLatticeFundamentalConeEquiv Ic (e_cls 𝔟, ζ) := by
          simp [e_cone]
        rw [← h1, h2, coe_idealLatticeFundamentalConeEquiv]
      have ha_val (𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c}) (ζ : torsion K) :
          let a := e_cone (𝔟, ζ)
          finiteCondLatticeWeight χ (J c) ⟨a.val, a.property.2⟩ * archChar p m v a.val =
            (unitaryHeckeWeight χ hχ).val (J c : Ideal (𝓞 K)) *
              (unitaryHeckeWeight χ hχ).val (𝔟 : Ideal (𝓞 K)) := by
        dsimp only
        set a : idealSet K (J c) := e_cone (𝔟, ζ)
        set x0 : 𝓞 K := idealLatticePreimage (J c) ⟨a.val, a.property.2⟩
        have hx0 := idealLatticePreimage_spec (J c) ⟨a.val, a.property.2⟩
        have hx0K_eq : (x0 : K) = ((ζ.val : 𝓞 K) : K) * coneGen Ic (e_cls 𝔟) := by
          apply mixedEmbedding_injective K
          rw [hx0.2, he_cone_val 𝔟 ζ, unitSMul_smul, ← map_mul]
        have hI_eq : Ideal.span ({x0} : Set (𝓞 K)) =
            (J c : Ideal (𝓞 K)) * (𝔟 : Ideal (𝓞 K)) := by
          apply FractionalIdeal.coeIdeal_injective (K := K)
          dsimp only
          rw [FractionalIdeal.coeIdeal_span_singleton,
            show algebraMap (𝓞 K) K x0 = (x0 : K) from rfl, hx0K_eq,
            map_mul,
            ← FractionalIdeal.coeIdeal_span_singleton,
            Ideal.span_singleton_eq_top.mpr ζ.val.isUnit,
            FractionalIdeal.coeIdeal_top, one_mul,
            ← mul_eq_spanSingleton_coneGen Ic (e_cls 𝔟),
            FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_mul, mul_comm]
          rfl
        have hx0_ne : x0 ≠ 0 := by
          intro h0
          have hbot : (J c : Ideal (𝓞 K)) * (𝔟 : Ideal (𝓞 K)) = ⊥ := by
            rw [← hI_eq, h0, Ideal.span_singleton_eq_bot]
          exact mul_ne_zero (nonZeroDivisors.coe_ne_zero (J c))
            (nonZeroDivisors.coe_ne_zero 𝔟.val) hbot
        rw [finiteCondLatticeWeight_eq χ (J c) ⟨a.val, a.property.2⟩ hx0.2, ← map_mul, ← hI_eq]
        have hcop_iff : (finiteConductorModulus χ).IsCoprimeTo (Ideal.span ({x0} : Set (𝓞 K))) ↔
            ∀ v ∈ (finiteConductorModulus χ).support, x0 ∉ v.asIdeal := by
          rw [Modulus.isCoprimeTo_iff]
          constructor
          · intro h v hv hmem
            exact h.2 v hv
              (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hmem))
          · intro h
            refine ⟨by simpa [Ideal.span_singleton_eq_bot] using hx0_ne, fun v hv hdvd ↦ ?_⟩
            exact h v hv ((Ideal.span_singleton_le_iff_mem v.asIdeal).mp (Ideal.le_of_dvd hdvd))
        by_cases hcop : (finiteConductorModulus χ).IsCoprimeTo (Ideal.span ({x0} : Set (𝓞 K)))
        · have hx0K : (x0 : K) ≠ 0 := by exact_mod_cast hx0_ne
          set xK : Kˣ := Units.mk0 (x0 : K) hx0K
          have hprin : toPrincipalIdeal (𝓞 K) K xK =
              FractionalIdeal.mk0 K ⟨Ideal.span {x0},
                mem_nonZeroDivisors_of_ne_zero (Modulus.isCoprimeTo_iff.mp hcop).1⟩ := by
            apply Units.ext
            rw [coe_toPrincipalIdeal]
            simp [xK]
          have hxK_mem :
              toPrincipalIdeal (𝓞 K) K xK ∈ idealsPrimeTo (finiteConductorModulus χ) := by
            rw [hprin]; exact coe_mk0_mem_idealsPrimeTo hcop
          rw [val_unitaryHeckeWeight, heckeMultiplicativeWeight_apply_of_isCoprimeTo χ hcop,
            finiteCondWeightRing_apply_of_ne_zero χ hx0_ne (hcop_iff.mp hcop), ← hx0.2]
          change _ * archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
              (mixedEmbedding K (xK : K)) = _
          rw [← prod_infiniteComponent_inv_eq_archChar hχ havg xK, ← Units.val_mul,
            ← idealCharacter_apply_toPrincipalIdeal_general χ xK hxK_mem]
          congr 2
          exact Subtype.ext hprin
        · have hnot : ¬ ∀ v ∈ (finiteConductorModulus χ).support, x0 ∉ v.asIdeal :=
            fun h ↦ hcop (hcop_iff.mpr h)
          rw [val_unitaryHeckeWeight, heckeMultiplicativeWeight_apply_of_not_isCoprimeTo χ hcop,
            finiteCondWeightRing_apply_of_not_coprime χ hnot, zero_mul]
      set G_b : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c} → ℂ := fun 𝔟 ↦
        (unitaryHeckeWeight χ hχ).val (J c : Ideal (𝓞 K)) *
          (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ (-s) *
          ((unitaryHeckeWeight χ hχ).val (𝔟 : Ideal (𝓞 K)) *
            (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s))
      have hGn : Summable fun 𝔟 ↦ ‖G_b 𝔟‖ := by
        have hbase :=
          ((summable_idealTerm_of_unitary_of_one_lt_re (unitaryHeckeWeight χ hχ) hs).norm).subtype
            (fun 𝔟 : (Ideal (𝓞 K))⁰ ↦ ClassGroup.mk0 𝔟 = c)
        refine (hbase.mul_left ‖(unitaryHeckeWeight χ hχ).val (J c : Ideal (𝓞 K)) *
            (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ (-s)‖).congr fun 𝔟 ↦ ?_
        simp only [Function.comp_apply, G_b, idealTerm_def,
          UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
          MultiplicativeIdealWeight.toIdealArithmeticFunction_apply, Complex.cpow_neg,
          div_eq_mul_inv, norm_mul]
      have h1_sum : Summable fun _ : torsion K ↦ ‖(1 : ℂ)‖ := Summable.of_finite
      have htsum_idealSet :
          (∑' a : idealSet K (J c),
            finiteCondLatticeWeight χ (J c) ⟨a.val, a.property.2⟩ * archChar p m v a.val *
              ((mixedEmbedding.norm a.val : ℝ) : ℂ) ^ (-s)) =
            (torsionOrder K : ℂ) *
              ((unitaryHeckeWeight χ hχ).val (J c : Ideal (𝓞 K)) *
                ((Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ (-s)) *
                ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
                  (unitaryHeckeWeight χ hχ).val (𝔟 : Ideal (𝓞 K)) *
                    (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s)) := by
        rw [← e_cone.tsum_eq]
        have hcongr :
            (∑' q : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c} × torsion K,
              finiteCondLatticeWeight χ (J c) ⟨(e_cone q).val, (e_cone q).property.2⟩ *
                archChar p m v (e_cone q).val *
                ((mixedEmbedding.norm (e_cone q).val : ℝ) : ℂ) ^ (-s)) =
              ∑' q : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c} × torsion K,
                G_b q.1 * 1 := by
          refine tsum_congr fun ⟨𝔟, ζ⟩ ↦ ?_
          have hnorm : ((mixedEmbedding.norm (e_cone (𝔟, ζ) : mixedSpace K) : ℝ) : ℂ) ^ (-s) =
              (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) *
                (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
            rw [he_cone_val 𝔟 ζ, norm_unit_smul, norm_mixedEmbedding_coneGen,
              FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast,
              Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast,
              Complex.natCast_mul_cpow]
            rfl
          dsimp only [G_b]
          rw [ha_val 𝔟 ζ, hnorm]
          ring
        rw [hcongr, ← tsum_mul_tsum_of_summable_norm hGn h1_sum, tsum_const, torsionOrder,
          nsmul_eq_mul, mul_one, mul_comm]
        dsimp only [G_b]
        rw [tsum_mul_left]
      rw [htsum_idealSet]
      have hcoeff_mul : classCoeff c * (unitaryHeckeWeight χ hχ).val (J c : Ideal (𝓞 K)) = 1 := by
        rw [val_unitaryHeckeWeight, heckeMultiplicativeWeight_apply_of_isCoprimeTo χ (hJ_cop c)]
        dsimp only [classCoeff]
        rw [← Units.val_mul]
        have hinv : (χ.idealCharacter ⟨FractionalIdeal.mk0 K (J c),
            coe_mk0_mem_idealsPrimeTo (hJ_cop c)⟩)⁻¹ *
            χ.idealCharacter ⟨FractionalIdeal.mk0 K ⟨(J c : Ideal (𝓞 K)),
              mem_nonZeroDivisors_of_ne_zero (Modulus.isCoprimeTo_iff.mp (hJ_cop c)).1⟩,
              coe_mk0_mem_idealsPrimeTo (hJ_cop c)⟩ = 1 := inv_mul_cancel _
        rw [hinv, Units.val_one]
      have hN_mul : (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s *
          (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ (-s) = 1 := by
        have hN0 : (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (absNorm_pos_nz (J c)).ne'
        rw [← Complex.cpow_add _ _ hN0, add_neg_cancel, Complex.cpow_zero]
      dsimp only [den]
      calc classCoeff c * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s *
            (heckeGammaFactor p m v s * ((torsionOrder K : ℂ) *
              ((unitaryHeckeWeight χ hχ).val (J c : Ideal (𝓞 K)) *
                (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ (-s) *
                ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
                  (unitaryHeckeWeight χ hχ).val (𝔟 : Ideal (𝓞 K)) *
                    (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s))))
          = (classCoeff c * (unitaryHeckeWeight χ hχ).val (J c : Ideal (𝓞 K))) *
            ((Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s *
              (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ (-s)) *
            ((torsionOrder K : ℂ) * heckeGammaFactor p m v s *
              ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
                (unitaryHeckeWeight χ hχ).val (𝔟 : Ideal (𝓞 K)) *
                  (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s)) := by ring
        _ = (torsionOrder K : ℂ) * heckeGammaFactor p m v s *
              ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
                (unitaryHeckeWeight χ hχ).val (𝔟 : Ideal (𝓞 K)) *
                  (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
            rw [hcoeff_mul, hN_mul, one_mul, one_mul]
    have hnum_eq : num s = (s - 1) * den s *
        ∑ c : ClassGroup (𝓞 K),
          ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
            (unitaryHeckeWeight χ hχ).val (𝔟 : Ideal (𝓞 K)) *
              (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [hΦ_eq c]
      have := hunfold c
      linear_combination (s - 1) * this
    rw [hnum_eq]
    have hL_eq : LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s =
        ∑ c : ClassGroup (𝓞 K),
          ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
            (unitaryHeckeWeight χ hχ).val (𝔟 : Ideal (𝓞 K)) *
              (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
      have hsum_all := summable_idealTerm_of_unitary_of_one_lt_re (unitaryHeckeWeight χ hχ) hs
      rw [LSeries_normCoeff K hsum_all]
      let e_fib : (Σ c : ClassGroup (𝓞 K), {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c}) ≃
          (Ideal (𝓞 K))⁰ := Equiv.sigmaFiberEquiv ClassGroup.mk0
      rw [← e_fib.tsum_eq]
      have hsum_sig := e_fib.summable_iff.mpr hsum_all
      change (∑' p : (Σ c : ClassGroup (𝓞 K), {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c}),
          (idealTerm K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction s ∘ e_fib) p) = _
      rw [Summable.tsum_sigma' (fun c ↦ hsum_sig.comp_injective sigma_mk_injective) hsum_sig,
        tsum_fintype]
      refine Finset.sum_congr rfl fun c _ ↦ tsum_congr fun 𝔟 ↦ ?_
      simp [e_fib, idealTerm_def, Complex.cpow_neg, div_eq_mul_inv]
    rw [hL_eq]; ring
  · -- Vanishing of the residue at `s = 1` when `χ ≠ 1`.
    intro hχ_ne
    have hnum1 : num 1 = 2 * ∑ c : ClassGroup (𝓞 K),
        classCoeff c * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) * (fePair c).g₀ := by
      dsimp only [num, Φ]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp [Complex.cpow_one]
      ring
    suffices hR0 : (∑ c : ClassGroup (𝓞 K),
        classCoeff c * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) * (fePair c).g₀) = 0 by
      dsimp only
      rw [hnum1, hR0, mul_zero, zero_div]
    by_cases hdeg : harmonicDeg p m ≠ 0
    · -- Case 1: `harmonicDeg p m ≠ 0`.
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      have hg0 : (fePair c).g₀ = 0 := by
        let _ : Fintype (M c ⧸ (L c).comap (M c).subtype) := Fintype.ofFinite _
        change weightedDualMellinConst p m v D (L c) (M c)
          (finiteCondLatticeWeight χ (J c)) = 0
        rw [weightedDualMellinConst_def, ite_eq_right hdeg]
      rw [hg0, mul_zero]
    · push Not at hdeg
      by_cases h𝔣 : χ.finiteConductor ≠ ⊤
      · -- Case 2: `χ.finiteConductor ≠ ⊤`.
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        have hg0 : (fePair c).g₀ = 0 := by
          let _ : Fintype (M c ⧸ (L c).comap (M c).subtype) := Fintype.ofFinite _
          change weightedDualMellinConst p m v D (L c) (M c)
            (finiteCondLatticeWeight χ (J c)) = 0
          rw [weightedDualMellinConst_def, ite_eq_left hdeg,
            sum_finiteCondLatticeWeight_eq_zero_of_finiteConductor_ne_top χ h𝔣 (J c) (hJ_cop c)]
          simp
        rw [hg0, mul_zero]
      · push Not at h𝔣
        by_cases hv0 : v ≠ 0
        · -- Case 3: `harmonicDeg = 0`, `𝔣 = ⊤`, `v ≠ 0`.
          refine Finset.sum_eq_zero fun c _ ↦ ?_
          have hg0 : (fePair c).g₀ = 0 := by
            let _ : Fintype (M c ⧸ (L c).comap (M c).subtype) := Fintype.ofFinite _
            change weightedDualMellinConst p m v D (L c) (M c)
              (finiteCondLatticeWeight χ (J c)) = 0
            rw [weightedDualMellinConst_def, ite_eq_left hdeg]
            have hinv_u : ∀ u : (𝓞 K)ˣ, ∀ y ∈ normOneSurface K,
                archWeight p m (-v) (unitScale u y) = archWeight p m (-v) y := by
              intro u y hy
              have hy_pos : ∀ w, 0 < y w := (mem_normOneSurface.mp hy).1
              have huK_ne : ((u : 𝓞 K) : K) ≠ 0 := by exact_mod_cast Units.ne_zero u
              have hu_pos : ∀ w : InfinitePlace K, 0 < (w ((u : 𝓞 K) : K)) ^ 2 := fun w ↦
                sq_pos_of_pos (InfinitePlace.pos_iff.mpr huK_ne)
              have hsc : unitScale u y = (fun w : InfinitePlace K ↦ (w ((u : 𝓞 K) : K)) ^ 2) * y :=
                funext fun w ↦ by rw [unitScale_apply]; rfl
              rw [hsc, archWeight_mul p m (-v) hu_pos hy_pos]
              suffices h1 :
                  archWeight p m (-v) (fun w : InfinitePlace K ↦ (w ((u : 𝓞 K) : K)) ^ 2) = 1 by
                rw [h1, one_mul]
              set uK : Kˣ := Units.mk0 ((u : 𝓞 K) : K) huK_ne
              have hprin_u : toPrincipalIdeal (𝓞 K) K uK = 1 := by
                apply Units.ext
                rw [Units.val_one, coe_toPrincipalIdeal]
                change FractionalIdeal.spanSingleton (𝓞 K)⁰ ((u : 𝓞 K) : K) = 1
                rw [← FractionalIdeal.coeIdeal_span_singleton,
                  Ideal.span_singleton_eq_top.mpr u.isUnit, FractionalIdeal.coeIdeal_top]
              have hu_mem : toPrincipalIdeal (𝓞 K) K uK ∈
                  idealsPrimeTo (finiteConductorModulus χ) := by
                rw [hprin_u]; exact Subgroup.one_mem _
              have hu_id := idealCharacter_apply_toPrincipalIdeal_general χ uK hu_mem
              have hsupp_empty : (finiteConductorModulus χ).support = ∅ := by
                ext w
                simp only [mem_support_finiteConductorModulus_iff, h𝔣, Finset.notMem_empty,
                  iff_false]
                exact fun hdvd ↦ w.isPrime.ne_top (top_unique (Ideal.le_of_dvd hdvd))
              have harch1 : archChar p m v (mixedEmbedding K (uK : K)) = 1 := by
                rw [← prod_infiniteComponent_inv_eq_archChar hχ havg uK]
                have h1 : (χ.idealCharacter ⟨toPrincipalIdeal (𝓞 K) K uK, hu_mem⟩ : ℂ) = 1 := by
                  have heq : (⟨toPrincipalIdeal (𝓞 K) K uK, hu_mem⟩ :
                      idealsPrimeTo (finiteConductorModulus χ)) = 1 := Subtype.ext hprin_u
                  rw [heq, map_one, Units.val_one]
                rw [hsupp_empty, Finset.prod_empty, inv_one, one_mul] at hu_id
                rw [← hu_id, h1]
              have hd0 (w : InfinitePlace K) : harmonicPlaceDeg p m w = 0 :=
                harmonicPlaceDeg_eq_zero_of_harmonicDeg_eq_zero hdeg w
              have hhp1 : harmonicPoly p m (mixedEmbedding K (uK : K)) = 1 := by
                rw [harmonicPoly_def]
                have h1 : (∏ w : {w : InfinitePlace K // w.IsReal},
                    if p w then ((mixedEmbedding K (uK : K)).1 w : ℂ) else 1) = 1 :=
                  Finset.prod_eq_one fun w _ ↦ by
                    have hpw : p w = false := by
                      have h := hd0 w.val
                      rw [harmonicPlaceDeg_isReal] at h
                      cases hp : p w <;> simp [hp] at h ⊢
                    simp [hpw]
                have h2 : (∏ w : {w : InfinitePlace K // w.IsComplex},
                    if 0 ≤ m w then ((mixedEmbedding K (uK : K)).2 w) ^ (m w).natAbs
                    else starRingEnd ℂ ((mixedEmbedding K (uK : K)).2 w) ^ (m w).natAbs) = 1 :=
                  Finset.prod_eq_one fun w _ ↦ by
                    have hmw : (m w).natAbs = 0 := by
                      have h := hd0 w.val
                      rwa [harmonicPlaceDeg_isComplex] at h
                    simp [hmw]
                rw [h1, h2, mul_one]
              rw [archChar_def, hhp1, one_mul] at harch1
              rw [archWeight_def, ← harch1]
              refine Finset.prod_congr rfl fun w _ ↦ ?_
              have hnw : normAtPlace w (mixedEmbedding K (uK : K)) = w ((u : 𝓞 K) : K) := by
                rw [normAtPlace_apply]; rfl
              have hw_pos : 0 < w ((u : 𝓞 K) : K) := InfinitePlace.pos_iff.mpr huK_ne
              rw [hnw, hd0 w]
              simp only [Nat.cast_zero, zero_div, zero_sub, neg_zero, zero_add, Pi.neg_apply]
              rw [Complex.cpow_def_of_ne_zero
                    (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hw_pos).ne'),
                Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hw_pos.ne'),
                ← Complex.ofReal_log (sq_pos_of_pos hw_pos).le,
                ← Complex.ofReal_log hw_pos.le, Real.log_pow]
              congr 1; push_cast; ring
            have hneg_v : -v ≠ 0 := neg_ne_zero.mpr hv0
            have hneg_sum : ∑ w : InfinitePlace K, (mult w : ℝ) * (-v) w = 0 := by
              simp [hv_sum]
            have hint0 := integral_archWeight_eq_zero_of_ne_zero hdeg hneg_sum hneg_v
              (fun u x ↦ hinv_u u x.val x.property) hD.inv
            rw [hint0, mul_zero]
          rw [hg0, mul_zero]
        · -- Case 4: `harmonicDeg = 0`, `𝔣 = ⊤`, `v = 0` ⇒ unramified nontrivial class character.
          push Not at hv0
          have hsupp_empty : (finiteConductorModulus χ).support = ∅ := by
            ext w
            simp only [mem_support_finiteConductorModulus_iff, h𝔣, Finset.notMem_empty, iff_false]
            exact fun hdvd ↦ w.isPrime.ne_top (top_unique (Ideal.le_of_dvd hdvd))
          have hd0 (w : InfinitePlace K) : harmonicPlaceDeg p m w = 0 :=
            harmonicPlaceDeg_eq_zero_of_harmonicDeg_eq_zero hdeg w
          have hinf1 (w : InfinitePlace K) : χ.infiniteComponent w = 1 := by
            by_cases hw : w.IsReal
            · have hpw : χ.infinityType.realParity ⟨w, hw⟩ = 0 := by
                have h := hd0 w
                rw [harmonicPlaceDeg_isReal p m ⟨w, hw⟩] at h
                have hp : p ⟨w, hw⟩ = false := by cases h' : p ⟨w, hw⟩ <;> simp [h'] at h ⊢
                rw [show p = heckeRealParity χ from rfl, heckeRealParity_def] at hp
                simpa using hp
              have hrew : χ.infinityType.realExponent ⟨w, hw⟩ = 0 := by
                apply Complex.ext
                · simp [hχ]
                · have hv_w : v w = 0 := congrFun hv0 w
                  have hraw : heckeRawIm χ w = 0 := by
                    rw [show v = heckeImagExp χ from rfl, heckeImagExp_def, havg, zero_sub,
                      neg_eq_zero] at hv_w
                    exact hv_w
                  rw [heckeRawIm_def, dite_eq_left hw] at hraw
                  exact hraw
              have hrc : χ.realComponent ⟨w, hw⟩ = 1 := by
                ext x
                rw [HeckeCharacter.realComponent_eq, coe_realUnitsCharacter_apply, hrew, hpw]
                simp
              ext u
              have h := congrFun (congrArg DFunLike.coe hrc)
                (Units.mapContinuousMulEquiv (continuousMulEquivRealOfIsReal hw) u)
              rw [HeckeCharacter.realComponent_apply] at h
              have hsymm : (Units.mapContinuousMulEquiv (continuousMulEquivRealOfIsReal hw)).symm
                  (Units.mapContinuousMulEquiv (continuousMulEquivRealOfIsReal hw) u) = u :=
                (Units.mapContinuousMulEquiv (continuousMulEquivRealOfIsReal hw)).symm_apply_apply u
              rw [hsymm] at h
              simpa [HeckeCharacter.infiniteComponent_apply] using h
            · have hwc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
              have hmw : χ.infinityType.complexAngularFrequency ⟨w, hwc⟩ = 0 := by
                have h := hd0 w
                rw [harmonicPlaceDeg_isComplex p m ⟨w, hwc⟩] at h
                have hm0 : m ⟨w, hwc⟩ = 0 := Int.natAbs_eq_zero.mp h
                rw [show m = heckeComplexFreq χ from rfl, heckeComplexFreq_def] at hm0
                exact neg_eq_zero.mp hm0
              have hcew : χ.infinityType.complexExponent ⟨w, hwc⟩ = 0 := by
                apply Complex.ext
                · simp [hχ]
                · have hv_w : v w = 0 := congrFun hv0 w
                  have hraw : heckeRawIm χ w = 0 := by
                    rw [show v = heckeImagExp χ from rfl, heckeImagExp_def, havg, zero_sub,
                      neg_eq_zero] at hv_w
                    exact hv_w
                  rw [heckeRawIm_def, dite_eq_right hw, div_eq_zero_iff] at hraw
                  exact hraw.resolve_right two_ne_zero
              have hcc : χ.complexComponent ⟨w, hwc⟩ = 1 := by
                ext z
                rw [HeckeCharacter.complexComponent_eq, coe_complexUnitsCharacter_apply, hcew, hmw]
                simp
              ext u
              have h := congrFun (congrArg DFunLike.coe hcc)
                (Units.mapContinuousMulEquiv (continuousMulEquivComplexOfIsComplex hwc) u)
              rw [HeckeCharacter.complexComponent_apply] at h
              have hsymm :
                  (Units.mapContinuousMulEquiv (continuousMulEquivComplexOfIsComplex hwc)).symm
                    (Units.mapContinuousMulEquiv
                      (continuousMulEquivComplexOfIsComplex hwc) u) = u :=
                (Units.mapContinuousMulEquiv
                  (continuousMulEquivComplexOfIsComplex hwc)).symm_apply_apply u
              rw [hsymm] at h
              simpa [HeckeCharacter.infiniteComponent_apply] using h
          have hconst_term (c : ClassGroup (𝓞 K)) :
              (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) * (fePair c).g₀ =
                ((2⁻¹ ^ nrComplexPlaces K * Real.sqrt |NumberField.discr K| : ℝ) : ℂ)⁻¹ *
                  ∫ y in Subtype.val ⁻¹' D⁻¹, archWeight p m (-v) (y : realSpace K)
                    ∂surfaceHaar K := by
            let _ : Fintype (M c ⧸ (L c).comap (M c).subtype) := Fintype.ofFinite _
            change (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) *
                weightedDualMellinConst p m v D (L c) (M c)
                  (finiteCondLatticeWeight χ (J c)) = _
            rw [weightedDualMellinConst_def, ite_eq_left hdeg]
            have hL_eq_M : L c = M c := by
              change idealLattice K (FractionalIdeal.mk0 K (J c * 𝔣0)) =
                idealLattice K (FractionalIdeal.mk0 K (J c))
              have h𝔣1 : 𝔣0 = 1 := Subtype.ext (by
                simpa [𝔣0, Submonoid.coe_one, Ideal.one_eq_top] using h𝔣)
              rw [h𝔣1, mul_one]
            have hcov : ZLattice.covolume (L c) =
                (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℝ) *
                  ((2⁻¹) ^ nrComplexPlaces K * Real.sqrt |NumberField.discr K|) := by
              rw [hL_eq_M, NumberField.mixedEmbedding.covolume_idealLattice,
                FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast,
                mul_assoc]
            have hsum_q : (∑ q : M c ⧸ (L c).comap (M c).subtype,
                finiteCondLatticeWeight χ (J c) q.out) = 1 := by
              have hcard : Fintype.card (M c ⧸ (L c).comap (M c).subtype) = 1 := by
                have hfin_q : Finite (𝓞 K ⧸ χ.finiteConductor) :=
                  Ring.HasFiniteQuotients.finiteQuotient χ.finiteConductor_ne_bot
                let _ : Fintype (𝓞 K ⧸ χ.finiteConductor) := Fintype.ofFinite _
                rw [Fintype.card_congr (latticeQuotientEquivQuotient χ (J c) (hJ_cop c)).toEquiv]
                have hsub : Subsingleton (𝓞 K ⧸ χ.finiteConductor) := by
                  rw [h𝔣]; exact Ideal.Quotient.subsingleton_iff.mpr rfl
                exact Fintype.card_eq_one_iff.mpr ⟨0, fun x ↦ Subsingleton.elim x 0⟩
              have h1w (x : M c) : finiteCondLatticeWeight χ (J c) x = 1 := by
                rw [finiteCondLatticeWeight_eq χ (J c) x (idealLatticePreimage_spec (J c) x).2]
                exact finiteCondWeightRing_eq_one_of_finiteConductor_eq_top h𝔣 _
              simp_rw [h1w]
              rw [Finset.sum_const, Finset.card_univ, hcard, one_smul]
            rw [hsum_q, mul_one, hcov, Complex.ofReal_mul, Complex.ofReal_natCast, mul_inv]
            have hN0 : (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (absNorm_pos_nz (J c)).ne'
            field_simp [hN0]
          have hfactor : (∑ c : ClassGroup (𝓞 K),
              classCoeff c * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) * (fePair c).g₀) =
              (((2⁻¹ ^ nrComplexPlaces K * Real.sqrt |NumberField.discr K| : ℝ) : ℂ)⁻¹ *
                ∫ y in Subtype.val ⁻¹' D⁻¹, archWeight p m (-v) (y : realSpace K)
                  ∂surfaceHaar K) *
              ∑ c : ClassGroup (𝓞 K), classCoeff c := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [mul_assoc, hconst_term c, mul_comm]
          rw [hfactor]
          suffices hcl0 : (∑ c : ClassGroup (𝓞 K), classCoeff c) = 0 by rw [hcl0, mul_zero]
          have hall_prime : idealsPrimeTo (finiteConductorModulus χ) = ⊤ := by
            ext I
            simp only [Subgroup.mem_top, iff_true]
            change I ∈ NumberFieldArithmetic.idealsAway K (finiteConductorModulus χ).support
            rw [hsupp_empty, NumberFieldArithmetic.mem_idealsAway_iff]
            simp
          let toTop : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* idealsPrimeTo (finiteConductorModulus χ) :=
            { toFun := fun I ↦ ⟨I, hall_prime.symm ▸ Subgroup.mem_top I⟩
              map_one' := rfl
              map_mul' := fun _ _ ↦ rfl }
          let ψ_ideal : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* ℂˣ := χ.idealCharacter.comp toTop
          have hker_prin : (toPrincipalIdeal (𝓞 K) K).range ≤ ψ_ideal.ker := by
            rintro _ ⟨x, rfl⟩
            rw [MonoidHom.mem_ker]
            change χ.idealCharacter ⟨toPrincipalIdeal (𝓞 K) K x, _⟩ = 1
            rw [idealCharacter_apply_toPrincipalIdeal_general]
            simp [hsupp_empty, hinf1]
          let φ : ClassGroup (𝓞 K) →* ℂˣ :=
            (QuotientGroup.lift (toPrincipalIdeal (𝓞 K) K).range ψ_ideal hker_prin).comp
              (ClassGroup.equiv K).toMonoidHom
          have hφ_mk (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : φ (ClassGroup.mk K I) = ψ_ideal I := by
            dsimp only [φ]
            rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ClassGroup.equiv_mk,
              FractionalIdeal.canonicalEquiv_self]
            rfl
          have hclassCoeff_eq (c : ClassGroup (𝓞 K)) : classCoeff c = (φ c : ℂ) := by
            have hc_eq : c = (ClassGroup.mk0 (J c))⁻¹ := by rw [hJ_cls c, inv_inv]
            conv_rhs => rw [hc_eq, ← ClassGroup.mk_mk0 (K := K), map_inv, hφ_mk]
            rfl
          simp_rw [hclassCoeff_eq]
          refine sum_monoidHom_eq_zero_of_ne_one φ ?_
          intro hφ1
          apply hχ_ne
          ext z
          obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective z
          have hsplit := IdeleGroup.prod_ofCompletion_mul_ofFiniteIdele y
          rw [← hsplit, QuotientGroup.mk_mul, map_mul, QuotientGroup.mk_prod, map_prod]
          have h1 : (∏ w : InfinitePlace K,
              χ (QuotientGroup.mk (IdeleGroup.ofCompletion (𝓞 K) K w (w.ideleInfiniteCoord y)))) =
              1 := Finset.prod_eq_one fun w _ ↦ by
            change χ (IdeleClassGroup.ofCompletion (𝓞 K) K w (w.ideleInfiniteCoord y)) = 1
            rw [← HeckeCharacter.infiniteComponent_apply, hinf1 w]; rfl
          have hfin_mem : IdeleGroup.toFiniteIdele (𝓞 K) K y ∈
              finiteIdelesAway K (finiteConductorModulus χ).support := by
            rw [mem_finiteIdelesAway_iff, ← toFractionalIdeal_mem_idealsAway_iff]
            change FiniteAdeleRing.toFractionalIdeal (IdeleGroup.toFiniteIdele (𝓞 K) K y) ∈
              idealsPrimeTo (finiteConductorModulus χ)
            rw [hall_prime]; exact Subgroup.mem_top _
          let a : finiteIdelesAway K (finiteConductorModulus χ).support :=
            ⟨IdeleGroup.toFiniteIdele (𝓞 K) K y, hfin_mem⟩
          have h2 : χ (QuotientGroup.mk (IdeleGroup.ofFiniteIdele (𝓞 K) K
              (IdeleGroup.toFiniteIdele (𝓞 K) K y))) = 1 := by
            have hid := χ.idealCharacter_apply_toIdealsAway a
            simp only [hsupp_empty, Finset.prod_empty, inv_one, mul_one] at hid
            rw [← hid]
            have hφa := congrFun (congrArg DFunLike.coe hφ1)
              (ClassGroup.mk K (toIdealsAway K (finiteConductorModulus χ).support a).val)
            rw [hφ_mk] at hφa
            exact hφa
          rw [h1, h2, mul_one]; rfl

private theorem LSeries_unitaryHeckeWeight_mul_normPow (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (t : ℝ) (s : ℂ) :
    LSeries (normCoeff K (unitaryHeckeWeight (χ * HeckeCharacter.normPow K (Complex.I * t))
        (shift_mul_normPow_I_mul hχ t)).toIdealArithmeticFunction) s =
      LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction)
        (s + Complex.I * t) := by
  rw [unitaryHeckeWeight_mul_normPow χ hχ t,
    funext (UnitaryIdealWeight.normCoeff_normTwist (Complex.I * t) (by simp)
      (unitaryHeckeWeight χ hχ))]
  exact LSeries.LSeries_mul_natCast_cpow_neg _ (Complex.I * t) s

/-- **Analytic continuation of unitary Hecke L-functions.** For every number field `K` and every
unitary Hecke character `χ : HeckeCharacter K` (`χ.shift = 0`) that is not a pure imaginary norm
power (`∀ t : ℝ, χ ≠ normPow K (I * t)`), the L-series of `unitaryHeckeWeight χ hχ` extends to a
function analytic on the entire right half-plane `{s : ℂ | 0 < s.re}`. -/
theorem exists_analyticOnNhd_eqOn_LSeries_unitaryHeckeCharacter
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * t)) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f {s : ℂ | 0 < s.re} ∧
      Set.EqOn f (LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction))
        {s : ℂ | 1 < s.re} := by
  set t₀ : ℝ := heckeAvgImShift χ
  set χ₀ : HeckeCharacter K := χ * HeckeCharacter.normPow K (Complex.I * (-t₀ : ℝ))
  have hcast : Complex.I * ((-t₀ : ℝ) : ℂ) = -(Complex.I * (t₀ : ℂ)) := by push_cast; ring
  have hχ₀_shift : χ₀.shift = 0 := shift_mul_normPow_I_mul hχ (-t₀)
  have hχ₀_avg : heckeAvgImShift χ₀ = 0 := by
    simpa only [χ₀, hcast] using heckeAvgImShift_mul_normPow_neg χ
  have hχ₀_ne : χ₀ ≠ 1 := by
    intro h1
    apply hnt t₀
    have hmul := congrArg (· * HeckeCharacter.normPow K (Complex.I * t₀)) h1
    simp only [χ₀, hcast, mul_assoc, ← HeckeCharacter.normPow_add, neg_add_cancel,
      HeckeCharacter.normPow_zero, mul_one, one_mul] at hmul
    exact hmul
  obtain ⟨G, hG_an, hG_eq, hG1⟩ :=
    exists_analyticOnNhd_sub_one_mul_LSeries_normalized hχ₀_shift hχ₀_avg
  have hG1_0 : G 1 = 0 := hG1 hχ₀_ne
  let f₀ : ℂ → ℂ := dslope G 1
  have hf₀_an : AnalyticOnNhd ℂ f₀ {s : ℂ | 0 < s.re} := hG_an.dslope 1
  have hf₀_eq : ∀ s : ℂ, 1 < s.re →
      f₀ s = LSeries (normCoeff K
        (unitaryHeckeWeight χ₀ hχ₀_shift).toIdealArithmeticFunction) s := by
    intro s hs
    have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
    rw [show f₀ s = (s - 1)⁻¹ * (G s - G 1) from dslope_of_ne G hs1,
      hG1_0, sub_zero, hG_eq s hs, inv_mul_cancel_left₀ (sub_ne_zero.mpr hs1)]
  refine ⟨fun z ↦ f₀ (z + Complex.I * t₀), ?_, ?_⟩
  · intro z hz
    have hz' : 0 < (z + Complex.I * t₀).re := by simpa using hz
    exact AnalyticAt.comp (g := f₀) (f := fun w : ℂ ↦ w + Complex.I * t₀)
      (hf₀_an (z + Complex.I * t₀) hz') (analyticAt_id.add analyticAt_const)
  · intro s hs
    dsimp only
    have hs' : 1 < (s + Complex.I * t₀).re := by simpa using hs
    rw [hf₀_eq (s + Complex.I * t₀) hs']
    have hχ_eq : χ = χ₀ * HeckeCharacter.normPow K (Complex.I * t₀) := by
      simp only [χ₀, hcast, mul_assoc, ← HeckeCharacter.normPow_add, neg_add_cancel,
        HeckeCharacter.normPow_zero, mul_one]
    have hw_eq : unitaryHeckeWeight χ hχ =
        unitaryHeckeWeight (χ₀ * HeckeCharacter.normPow K (Complex.I * t₀))
          (shift_mul_normPow_I_mul hχ₀_shift t₀) := by
      congr 1
    rw [hw_eq, LSeries_unitaryHeckeWeight_mul_normPow χ₀ hχ₀_shift t₀ s]

/-! ### 2. Boundary nonvanishing on `{s : ℂ | 1 ≤ s.re}` -/

private theorem convolution_one_primePow (w : UnitaryIdealWeight K)
    (v : HeightOneSpectrum (𝓞 K)) (k : ℕ) :
    IdealArithmeticFunction.convolution 1 w.toIdealArithmeticFunction
        ⟨v.asIdeal ^ k, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k v.ne_bot)⟩ =
      ∑ i ∈ Finset.range (k + 1), w.val v.asIdeal ^ i := by
  set P : (Ideal (𝓞 K))⁰ := ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
  have hPk : (⟨v.asIdeal ^ k, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k v.ne_bot)⟩ :
      (Ideal (𝓞 K))⁰) = P ^ k := Subtype.ext rfl
  rw [hPk, IdealArithmeticFunction.convolution_apply]
  refine (Finset.sum_nbij (fun i : ℕ ↦ (P ^ (k - i), P ^ i)) ?_ ?_ ?_ ?_).symm
  · intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [TauCeti.Ideal.mem_divisorsAntidiagonal, ← pow_add, Nat.sub_add_cancel hik]
  · intro i₁ _ i₂ _ heq
    have hpow : (P ^ i₁ : (Ideal (𝓞 K))⁰) = P ^ i₂ := congrArg Prod.snd heq
    have hval : v.asIdeal ^ i₁ = v.asIdeal ^ i₂ := congrArg Subtype.val hpow
    have hnorm : Ideal.absNorm v.asIdeal ^ i₁ = Ideal.absNorm v.asIdeal ^ i₂ := by
      rw [← map_pow, hval, map_pow]
    have hne0 : Ideal.absNorm v.asIdeal ≠ 0 :=
      (Ideal.absNorm_eq_zero_iff (I := v.asIdeal)).not.mpr v.ne_bot
    have hne1 : Ideal.absNorm v.asIdeal ≠ 1 :=
      (Ideal.absNorm_eq_one_iff (I := v.asIdeal)).not.mpr v.isPrime.ne_top
    have hge2 : 2 ≤ Ideal.absNorm v.asIdeal := by omega
    exact Nat.pow_right_injective hge2 hnorm
  · intro q hq
    have hmul : q.1 * q.2 = P ^ k := TauCeti.Ideal.mem_divisorsAntidiagonal.mp hq
    have hdvd : (q.2 : Ideal (𝓞 K)) ∣ v.asIdeal ^ k := by
      refine ⟨(q.1 : Ideal (𝓞 K)), ?_⟩
      have h := congrArg Subtype.val hmul
      simpa [Submonoid.coe_mul, mul_comm] using h.symm
    obtain ⟨i, hik, hq2⟩ := (dvd_prime_pow v.prime k).mp hdvd
    have hq2_eq : q.2 = P ^ i := Subtype.ext (associated_iff_eq.mp hq2)
    have hq1_eq : q.1 = P ^ (k - i) := by
      apply Subtype.ext
      apply mul_left_cancel₀ (nonZeroDivisors.coe_ne_zero (P ^ i))
      have h1 : (q.1 : Ideal (𝓞 K)) * (P ^ i : (Ideal (𝓞 K))⁰) = (P ^ k : (Ideal (𝓞 K))⁰) := by
        rw [← hq2_eq]; exact congrArg Subtype.val hmul
      have h2 : ((P ^ (k - i) : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) * (P ^ i : (Ideal (𝓞 K))⁰) =
          (P ^ k : (Ideal (𝓞 K))⁰) :=
        congrArg Subtype.val (show P ^ (k - i) * P ^ i = P ^ k by
          rw [← pow_add, Nat.sub_add_cancel hik])
      rw [mul_comm, h1, ← h2, mul_comm]
    exact ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hik), Prod.ext hq1_eq.symm hq2_eq.symm⟩
  · intro i _
    simp [P, map_pow]

/-- Auxiliary Landau nonvanishing at `s = 1` for a quadratic unitary Hecke character (`χ ^ 2 = 1`,
`χ ≠ 1`), universe-polymorphic in `K`. -/
private theorem unitaryHeckeLFunction_one_ne_zero_of_sq_eq_one
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (_hχ_ne : χ ≠ 1) (hχ_sq : χ ^ 2 = 1)
    {f : ℂ → ℂ} (hf_an : AnalyticOnNhd ℂ f {s : ℂ | 0 < s.re})
    (hf_eq : Set.EqOn f
      (LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction))
      {s : ℂ | 1 < s.re}) :
    f 1 ≠ 0 := by
  intro hf1
  set w := unitaryHeckeWeight χ hχ
  have hw_sq (v : HeightOneSpectrum (𝓞 K)) : w.val v.asIdeal ^ 2 = 1 ∨ w.val v.asIdeal = 0 := by
    by_cases hv : v.asIdeal ∣ χ.finiteConductor
    · right
      rw [val_unitaryHeckeWeight]
      exact heckeMultiplicativeWeight_apply_of_not_isCoprimeTo χ fun hc ↦
        (Modulus.isCoprimeTo_iff.mp hc).2 v ((Modulus.mem_support_iff _ v).mpr hv) dvd_rfl
    · left
      obtain ⟨u, hu⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
      have hu' := v.isUniformizer_iff_valued_eq_exp_neg_one.mp hu
      rw [val_unitaryHeckeWeight, heckeMultiplicativeWeight_apply_prime χ hv u hu']
      have hsq := congrArg (fun ψ : HeckeCharacter K ↦ (ψ.finiteComponent v u : ℂ)) hχ_sq
      simpa [HeckeCharacter.finiteComponent_pow, Units.val_pow_eq_pow_val] using hsq
  have hw_vals (v : HeightOneSpectrum (𝓞 K)) :
      w.val v.asIdeal = 1 ∨ w.val v.asIdeal = -1 ∨ w.val v.asIdeal = 0 := by
    rcases hw_sq v with h | h
    · rcases sq_eq_one_iff.mp h with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h)
  set a_id : IdealArithmeticFunction K :=
    IdealArithmeticFunction.convolution 1 w.toIdealArithmeticFunction
  set a : ℕ → ℂ := ⇑(normCoeff K a_id)
  have hgeom_neg (k : ℕ) :
      (∑ i ∈ Finset.range (k + 1), (-1 : ℂ) ^ i) = if Even k then 1 else 0 := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases hm : Even m
      · have hne : ¬ Even (m + 1) := by simpa [Nat.even_add_one] using hm
        rw [ite_eq_left hm, ite_eq_right hne, pow_succ, hm.neg_one_pow]; ring
      · have hev : Even (m + 1) := by simpa [Nat.even_add_one] using hm
        rw [ite_eq_right hm, ite_eq_left hev, hev.neg_one_pow, zero_add]
  have ha_prime_pow (v : HeightOneSpectrum (𝓞 K)) (k : ℕ) :
      (0 : ℂ) ≤ a_id ⟨v.asIdeal ^ k, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k v.ne_bot)⟩ ∧
        (Even k → (1 : ℂ) ≤
          a_id ⟨v.asIdeal ^ k, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k v.ne_bot)⟩) := by
    dsimp only [a_id]
    rw [convolution_one_primePow w v k]
    rcases hw_vals v with h1 | hneg | h0
    · rw [h1]
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      exact ⟨by exact_mod_cast Nat.zero_le _, fun _ ↦ by exact_mod_cast Nat.succ_pos k⟩
    · rw [hneg, hgeom_neg k]
      split_ifs with hk
      · exact ⟨zero_le_one, fun _ ↦ le_rfl⟩
      · exact ⟨le_rfl, fun h ↦ absurd h hk⟩
    · rw [h0, Finset.sum_range_succ', pow_zero]
      have hzero : (∑ i ∈ Finset.range k, (0 : ℂ) ^ (i + 1)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ zero_pow (Nat.succ_ne_zero i)
      rw [hzero, zero_add]
      exact ⟨zero_le_one, fun _ ↦ le_rfl⟩
  have hmult : a_id.IsMultiplicative := by
    have hw_mult : w.toIdealArithmeticFunction.IsMultiplicative := by
      rw [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
      exact w.val.isMultiplicative_toIdealArithmeticFunction
    exact IdealArithmeticFunction.isMultiplicative_one.convolution hw_mult
  have ha_id_nonneg (I : (Ideal (𝓞 K))⁰) : (0 : ℂ) ≤ a_id I := by
    obtain ⟨S, e, hI⟩ := Ideal.exists_eq_prod_pow (nonZeroDivisors.coe_ne_zero I)
    rw [hmult.map_prod_pow S e I hI]
    exact Finset.prod_nonneg fun v _ ↦ (ha_prime_pow v (e v)).1
  have ha_id_sq_ge_one (I : (Ideal (𝓞 K))⁰) : (1 : ℂ) ≤ a_id (I ^ 2) := by
    obtain ⟨S, e, hI⟩ := Ideal.exists_eq_prod_pow (nonZeroDivisors.coe_ne_zero I)
    have hI2 : ((I ^ 2 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) = ∏ v ∈ S, v.asIdeal ^ (2 * e v) := by
      rw [SubmonoidClass.coe_pow, hI, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [← pow_mul, mul_comm]
    rw [hmult.map_prod_pow S (fun v ↦ 2 * e v) (I ^ 2) hI2]
    refine Finset.induction_on S (by simp) fun v T hv ih ↦ ?_
    rw [Finset.prod_insert hv]
    have hv1 := (ha_prime_pow v (2 * e v)).2 (even_two_mul (e v))
    rw [Complex.le_def] at hv1 ih ⊢
    refine ⟨?_, by simp [← hv1.2, ← ih.2]⟩
    simp only [Complex.one_re, Complex.mul_re, ← hv1.2, ← ih.2, Complex.one_im, mul_zero, sub_zero]
    exact one_le_mul_of_one_le_of_one_le hv1.1 ih.1
  have ha_nonneg : (0 : ℕ → ℂ) ≤ a := fun n ↦ by
    change 0 ≤ normCoeff K a_id n
    rw [normCoeff_eq_sum_absNormFiber]
    exact Finset.sum_nonneg fun I _ ↦ ha_id_nonneg I
  have hsum1 (s : ℂ) (hs : 1 < s.re) :
      Summable (idealTerm K (1 : IdealArithmeticFunction K) s) := by
    have := summable_idealTerm_of_unitary_of_one_lt_re (1 : UnitaryIdealWeight K) hs
    simpa [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] using this
  have ha_LSeries (s : ℂ) (hs : 1 < s.re) :
      LSeries a s = dedekindZeta K s *
        LSeries (normCoeff K w.toIdealArithmeticFunction) s := by
    have h1 := hsum1 s hs
    have h2 := summable_idealTerm_of_unitary_of_one_lt_re w hs
    have hconv := hasSum_idealTerm_convolution h1.hasSum h2.hasSum
    have hreg := (regroupByNorm K hconv).LSeries_eq
    rw [hreg, dedekindZeta_eq_LSeries_normCoeff_one, ← LSeries_normCoeff K h1,
      ← LSeries_normCoeff K h2]
  have habs_le_one : LSeries.abscissaOfAbsConv a ≤ 1 := by
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun s hs ↦ ?_
    have hs' : 1 < (s : ℂ).re := by simpa using hs
    have h1 := hsum1 (s : ℂ) hs'
    have h2 := summable_idealTerm_of_unitary_of_one_lt_re w hs'
    exact (regroupByNorm K (hasSum_idealTerm_convolution h1.hasSum h2.hasSum)).LSeriesSummable
  obtain ⟨Z, hZ_an, hZ_eq, -⟩ :=
    exists_analyticOnNhd_sub_one_mul_LSeries_normalized (K := K)
      HeckeCharacter.shift_one heckeAvgImShift_one
  let F : ℂ → ℂ := fun s ↦ Z s * dslope f 1 s
  have hF_diff : DifferentiableOn ℂ F {s : ℂ | 0 < s.re} :=
    (hZ_an.mul (hf_an.dslope 1)).differentiableOn
  have hF_eq : ∀ s : ℂ, 0 < s.re → LSeries.abscissaOfAbsConv a < s.re → F s = LSeries a s := by
    intro s hs habs
    have hF_gt1 : ∀ z : ℂ, 1 < z.re → F z = LSeries a z := by
      intro z hz
      have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz
      have hZ_z : Z z = (z - 1) * dedekindZeta K z := by
        have h := hZ_eq z hz
        rw [unitaryHeckeWeight_one, UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] at h
        simpa [dedekindZeta_eq_LSeries_normCoeff_one] using h
      dsimp only [F]
      rw [hZ_z, dslope_of_ne f hz1, slope_def_field, hf1, sub_zero, hf_eq hz, ha_LSeries z hz]
      field_simp [sub_ne_zero.mpr hz1]
    let U : Set ℂ := {z : ℂ | 0 < z.re ∧ LSeries.abscissaOfAbsConv a < z.re}
    have hU_conn : IsPreconnected U := by
      refine Convex.isPreconnected fun z₁ hz₁ z₂ hz₂ t₁ t₂ ht₁ ht₂ hsum ↦ ⟨?_, ?_⟩
      · have hre : (t₁ • z₁ + t₂ • z₂).re = t₁ * z₁.re + t₂ * z₂.re := by
          simp [Complex.real_smul]
        change 0 < (t₁ • z₁ + t₂ • z₂).re
        rw [hre]
        have h1 : 0 < z₁.re := hz₁.1
        have h2 : 0 < z₂.re := hz₂.1
        rcases eq_or_lt_of_le ht₁ with rfl | ht1
        · have ht2 : t₂ = 1 := by linarith
          rw [ht2]; linarith
        · nlinarith [mul_pos ht1 h1, mul_nonneg ht₂ h2.le]
      · change LSeries.abscissaOfAbsConv a < ((t₁ • z₁ + t₂ • z₂).re : EReal)
        have hre : (t₁ • z₁ + t₂ • z₂).re = t₁ * z₁.re + t₂ * z₂.re := by
          simp [Complex.real_smul]
        rw [hre]
        by_cases hle : z₁.re ≤ z₂.re
        · refine hz₁.2.trans_le (EReal.coe_le_coe_iff.mpr ?_)
          have heq : t₁ * z₁.re + t₂ * z₂.re - z₁.re = t₂ * (z₂.re - z₁.re) := by
            linear_combination z₁.re * hsum
          nlinarith [mul_nonneg ht₂ (sub_nonneg.mpr hle)]
        · refine hz₂.2.trans_le (EReal.coe_le_coe_iff.mpr ?_)
          have heq : t₁ * z₁.re + t₂ * z₂.re - z₂.re = t₁ * (z₁.re - z₂.re) := by
            linear_combination z₂.re * hsum
          nlinarith [mul_nonneg ht₁ (sub_nonneg.mpr (le_of_not_ge hle))]
    have hF_anU : AnalyticOnNhd ℂ F U := fun z hz ↦
      (hZ_an z hz.1).mul ((hf_an.dslope 1) z hz.1)
    have hL_anU : AnalyticOnNhd ℂ (LSeries a) U :=
      (LSeries_analyticOnNhd a).mono fun _ hz ↦ hz.2
    have h2_mem : (2 : ℂ) ∈ U := by
      refine ⟨by norm_num, habs_le_one.trans_lt ?_⟩
      change ((1 : ℝ) : EReal) < ((2 : ℝ) : EReal)
      exact EReal.coe_lt_coe_iff.mpr (by norm_num)
    have hev : F =ᶠ[𝓝 (2 : ℂ)] LSeries a := by
      have hopen1 : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
      exact Filter.eventually_of_mem hopen1 fun z hz ↦ hF_gt1 z hz
    exact hF_anU.eqOn_of_preconnected_of_eventuallyEq hL_anU hU_conn h2_mem hev ⟨hs, habs⟩
  have habs_le_zero : LSeries.abscissaOfAbsConv a ≤ 0 :=
    TauCeti.LSeries.abscissaOfAbsConv_le_of_differentiableOn ha_nonneg
      (habs_le_one.trans_lt (EReal.coe_lt_top 1)).ne hF_diff hF_eq
  set d : ℕ := 2 * Module.finrank ℚ K
  have hd_pos : 0 < d := mul_pos two_pos Module.finrank_pos
  set σ : ℝ := (d : ℝ)⁻¹
  have hσ_pos : 0 < σ := inv_pos.mpr (Nat.cast_pos.mpr hd_pos)
  have hsum_σ : LSeriesSummable a (σ : ℂ) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (habs_le_zero.trans_lt (by simpa using hσ_pos))
  have hsum_comp : Summable fun k : ℕ ↦ ‖LSeries.term a (σ : ℂ) (k ^ d)‖ :=
    hsum_σ.norm.comp_injective (Nat.pow_left_injective hd_pos.ne')
  have hharm : Summable fun k : ℕ ↦ (k : ℝ)⁻¹ := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hsum_comp
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hkd0 : k ^ d ≠ 0 := pow_ne_zero d hk
      rw [LSeries.term_of_ne_zero hkd0, norm_div]
      have hden : ‖((k ^ d : ℕ) : ℂ) ^ (σ : ℂ)‖ = (k : ℝ) := by
        rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hkd0), Complex.ofReal_re,
          Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k)]
        simp [σ, hd_pos.ne']
      rw [hden]
      have hge1 : (1 : ℝ) ≤ ‖a (k ^ d)‖ := by
        have hkO : (k : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hk
        set I : (Ideal (𝓞 K))⁰ :=
          ⟨Ideal.span {(k : 𝓞 K)}, mem_nonZeroDivisors_of_ne_zero (by
            simpa [Ideal.span_singleton_eq_bot] using hkO)⟩
        have hN_I : Ideal.absNorm ((I ^ 2 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) = k ^ d := by
          have hI2 : ((I ^ 2 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) =
              (I : Ideal (𝓞 K)) * (I : Ideal (𝓞 K)) := by simp [sq]
          rw [hI2, map_mul]
          have hNI : Ideal.absNorm (I : Ideal (𝓞 K)) = k ^ Module.finrank ℚ K := by
            change Ideal.absNorm (Ideal.span {(k : 𝓞 K)}) = k ^ Module.finrank ℚ K
            rw [Ideal.absNorm_span_singleton]
            have hnm : Algebra.norm ℤ (k : 𝓞 K) = (k : ℤ) ^ Module.finrank ℚ K := by
              rw [show (k : 𝓞 K) = algebraMap ℤ (𝓞 K) (k : ℤ) by simp, Algebra.norm_algebraMap,
                NumberField.RingOfIntegers.rank]
            rw [hnm, Int.natAbs_pow, Int.natAbs_natCast]
          rw [hNI, ← pow_add, ← two_mul]
        have h1_le : (1 : ℂ) ≤ a (k ^ d) := by
          change (1 : ℂ) ≤ normCoeff K a_id (k ^ d)
          rw [normCoeff_eq_sum_absNormFiber]
          have hmem : I ^ 2 ∈ Ideal.absNormFiber (𝓞 K) (k ^ d) := by
            rw [Ideal.mem_absNormFiber]; exact hN_I
          exact (ha_id_sq_ge_one I).trans
            (Finset.single_le_sum (fun J _ ↦ ha_id_nonneg J) hmem)
        exact (Complex.le_def.mp h1_le).1.trans (Complex.re_le_norm _)
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right hge1 (Nat.cast_nonneg k)
  exact Real.not_summable_natCast_inv hharm

/-- **Boundary nonvanishing of unitary Hecke L-functions.** For every number field `K` and every
unitary Hecke character `χ : HeckeCharacter K` (`χ.shift = 0`) that is not a pure imaginary norm
power, any analytic continuation `f` on `{s | 0 < s.re}` agreeing with the L-series of
`unitaryHeckeWeight χ hχ` on `{s | 1 < s.re}` is nonzero on `{s : ℂ | 1 ≤ s.re}`. -/
theorem unitaryHeckeLFunction_ne_zero_of_one_le_re
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * t))
    {f : ℂ → ℂ} (hf_an : AnalyticOnNhd ℂ f {s : ℂ | 0 < s.re})
    (hf_eq : Set.EqOn f
      (LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction))
      {s : ℂ | 1 < s.re})
    {s : ℂ} (hs : 1 ≤ s.re) :
    f s ≠ 0 := by
  rcases lt_or_eq_of_le hs with hlt | heq
  · rw [hf_eq hlt, UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
    have hsum := summable_idealTerm_of_unitary_of_one_lt_re (unitaryHeckeWeight χ hχ) hlt
    rw [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] at hsum
    exact (unitaryHeckeWeight χ hχ).val.LSeries_ne_zero_of_summable_idealTerm hsum
  · have hs_re : s.re = 1 := heq.symm
    have hs_pos : 0 < s.re := by linarith
    by_cases hsq : χ ^ 2 = HeckeCharacter.normPow K (Complex.I * (-2 * s.im : ℝ))
    · set χ_t : HeckeCharacter K := χ * HeckeCharacter.normPow K (Complex.I * s.im)
      have hχt_shift : χ_t.shift = 0 := shift_mul_normPow_I_mul hχ s.im
      have hχt_ne : χ_t ≠ 1 := by
        intro h1
        apply hnt (-s.im)
        have hmul := congrArg (· * HeckeCharacter.normPow K (Complex.I * (-s.im : ℝ))) h1
        have hadd : Complex.I * (s.im : ℂ) + Complex.I * ((-s.im : ℝ) : ℂ) = 0 := by
          push_cast; ring
        simp only [χ_t, mul_assoc, ← HeckeCharacter.normPow_add, hadd,
          HeckeCharacter.normPow_zero, mul_one, one_mul] at hmul
        exact hmul
      have hχt_sq : χ_t ^ 2 = 1 := by
        rw [sq, mul_mul_mul_comm, ← sq, hsq, ← HeckeCharacter.normPow_add,
          ← HeckeCharacter.normPow_add]
        have h0 : Complex.I * ((-2 * s.im : ℝ) : ℂ) +
            (Complex.I * (s.im : ℂ) + Complex.I * (s.im : ℂ)) = 0 := by push_cast; ring
        rw [h0, HeckeCharacter.normPow_zero]
      let f_t : ℂ → ℂ := fun z ↦ f (z + Complex.I * s.im)
      have hft_an : AnalyticOnNhd ℂ f_t {z : ℂ | 0 < z.re} := fun z hz ↦
        AnalyticAt.comp (g := f) (f := fun w : ℂ ↦ w + Complex.I * s.im)
          (hf_an (z + Complex.I * s.im) (by simpa using hz)) (analyticAt_id.add analyticAt_const)
      have hft_eq : Set.EqOn f_t
          (LSeries (normCoeff K (unitaryHeckeWeight χ_t hχt_shift).toIdealArithmeticFunction))
          {z : ℂ | 1 < z.re} := fun z hz ↦ by
        dsimp only [f_t]
        rw [hf_eq (by simpa using hz), LSeries_unitaryHeckeWeight_mul_normPow χ hχ s.im z]
      have hft1 : f_t 1 = f s := by
        dsimp only [f_t]
        congr 1
        apply Complex.ext <;> simp [hs_re]
      rw [← hft1]
      exact unitaryHeckeLFunction_one_ne_zero_of_sq_eq_one hχt_shift hχt_ne hχt_sq hft_an hft_eq
    · have hχ2_shift : (χ ^ 2).shift = 0 := by
        rw [sq, HeckeCharacter.shift_mul, hχ, add_zero]
      have h2s_re : (2 * s - 1).re = 1 := by simp [hs_re]; norm_num
      have h2s_pos : 0 < (2 * s - 1).re := by linarith
      have hg₂ : ∃ g₂ : ℂ → ℂ, ContinuousAt g₂ (2 * s - 1) ∧
          Set.EqOn g₂ (LSeries (normCoeff K
            (unitaryHeckeWeight (χ ^ 2) hχ2_shift).toIdealArithmeticFunction))
            {z : ℂ | 1 < z.re} := by
        by_cases hnt2 : ∀ u : ℝ, χ ^ 2 ≠ HeckeCharacter.normPow K (Complex.I * u)
        · obtain ⟨g₂, hg₂_an, hg₂_eq⟩ :=
            exists_analyticOnNhd_eqOn_LSeries_unitaryHeckeCharacter hχ2_shift hnt2
          exact ⟨g₂, (hg₂_an _ h2s_pos).continuousAt, hg₂_eq⟩
        · push Not at hnt2
          obtain ⟨u, hu⟩ := hnt2
          have hu_ne : u ≠ -2 * s.im := fun h ↦ hsq (h ▸ hu)
          obtain ⟨Z, hZ_an, hZ_eq, -⟩ :=
            exists_analyticOnNhd_sub_one_mul_LSeries_normalized (K := K)
              HeckeCharacter.shift_one heckeAvgImShift_one
          let g₂ : ℂ → ℂ := fun z ↦ Z (z + Complex.I * u) / (z + Complex.I * u - 1)
          have hne1 : (2 * s - 1) + Complex.I * u - 1 ≠ 0 := by
            intro h
            have him := congrArg Complex.im h
            simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im, Complex.zero_im,
              mul_zero, zero_mul, add_zero, sub_zero, Complex.re_ofNat, Complex.im_ofNat] at him
            exact hu_ne (by linarith)
          refine ⟨g₂, ?_, ?_⟩
          · exact ((hZ_an _ (by simpa using h2s_pos)).continuousAt.comp
              (continuousAt_id.add continuousAt_const)).div
              ((continuousAt_id.add continuousAt_const).sub continuousAt_const) hne1
          · intro z hz
            have hz_gt : 1 < z.re := hz
            have hz' : 1 < (z + Complex.I * u).re := by simpa using hz_gt
            have hz1 : z + Complex.I * u - 1 ≠ 0 := by
              intro h; have hre := congrArg Complex.re h; simp at hre; linarith
            dsimp only [g₂]
            rw [hZ_eq _ hz', mul_div_cancel_left₀ _ hz1]
            have hL := LSeries_unitaryHeckeWeight_mul_normPow (1 : HeckeCharacter K)
              HeckeCharacter.shift_one u z
            simpa [hu] using hL.symm
      obtain ⟨g₂, hg₂_cont, hg₂_eq⟩ := hg₂
      set S := (finiteConductorModulus χ).support
      let corr : ℂ → ℂ := fun z ↦
        ∏ v ∈ S, (1 - (unitaryHeckeWeight (χ ^ 2) hχ2_shift).val v.asIdeal /
          (v.asIdeal.absNorm : ℂ) ^ z)
      let f₂ : ℂ → ℂ := fun z ↦ g₂ z * corr z
      have hcorr_cont : ContinuousAt corr (2 * s - 1) := by
        have hcont : Continuous corr := by
          dsimp only [corr]
          refine Finset.induction_on S continuous_const fun v T hv ih ↦ ?_
          simp_rw [Finset.prod_insert hv]
          have hNpos : 0 < (v.asIdeal.absNorm : ℝ) :=
            Nat.cast_pos.mpr (Nat.pos_of_ne_zero
              ((Ideal.absNorm_eq_zero_iff (I := v.asIdeal)).not.mpr v.ne_bot))
          have hcpow_cont : Continuous fun z : ℂ ↦ (v.asIdeal.absNorm : ℂ) ^ z :=
            continuous_const.cpow continuous_id (fun _ ↦ Or.inl (by simpa using hNpos))
          have hcpow_ne : ∀ z : ℂ, (v.asIdeal.absNorm : ℂ) ^ z ≠ 0 := fun z ↦
            Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hNpos.ne'))
          exact (continuous_const.sub (continuous_const.div hcpow_cont hcpow_ne)).mul ih
        exact hcont.continuousAt
      have hf₂_eq : Set.EqOn f₂
          (LSeries (normCoeff K ((unitaryHeckeWeight χ hχ) ^ 2).toIdealArithmeticFunction))
          {z : ℂ | 1 < z.re} := fun z hz ↦ by
        dsimp only [f₂, corr]
        rw [hg₂_eq hz, unitaryHeckeWeight_sq_eq_restrictAway χ hχ]
        have hsum2 := summable_idealTerm_of_unitary_of_one_lt_re
          (unitaryHeckeWeight (χ ^ 2) hχ2_shift) hz
        rw [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] at hsum2
        simp only [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
          UnitaryIdealWeight.val_restrictAway]
        exact ((unitaryHeckeWeight (χ ^ 2) hχ2_shift).val.LSeries_restrictAway S hsum2).symm
      exact (unitaryHeckeWeight χ hχ).ne_zero_of_eqOn_LSeries hs_re
        (hf_an s hs_pos).differentiableAt hf_eq (hg₂_cont.mul hcorr_cont) hf₂_eq

end TauCeti.LFunctions
