module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.UnitaryHeckeWeight
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_1.UnitaryHeckeMellin
public import TauCeti.Analysis.Complex.FiniteOrder
public import TauCeti.Analysis.Complex.VerticalStrip.Growth
public import TauCeti.Analysis.Meromorphic.Continuation
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic

import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeCharacterL
import Mathlib.Analysis.Calculus.DSlope
import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.FundamentalCone
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.TraceDual
import TauCeti.NumberTheory.NumberField.Global.RayClass.Basic
import TauCeti.NumberTheory.NumberField.Global.RayClass.Exact

/-!
# Global Meromorphic Continuation and Vertical-Strip Growth of Unitary Hecke L-Functions

For every number field `K` (`K : Type*`) and every unitary Hecke character `χ : HeckeCharacter K`
(`χ.shift = 0`), including all infinite-order Grössencharaktere, this module establishes:

1. Global meromorphic continuation `unitaryHeckeLFunction χ hχ`, L-series identity on `1 < Re s`,
   norm-power translation, specialization to `dedekindZetaC K`, analyticity off
   `1 - I * heckeAvgImShift χ`, entirety for non-norm-power characters, and an entire finite-order
   pole-cleared multiple.
2. Dual unfolding via the trace dual and the sharp left-half-plane polynomial bound
   `exists_unitaryHeckeLFunction_left_halfPlane_bound`.
3. Phragmén–Lindelöf vertical-strip polynomial growth
   `hasVerticalStripGrowth_unitaryHeckeLFunction`.

## Main declarations

* `HeckeAnalytic.unitaryHeckeLFunction`, `HeckeAnalytic.unitaryHeckeLFunction_def`,
  `HeckeAnalytic.meromorphicNFOn_unitaryHeckeLFunction`,
  `HeckeAnalytic.meromorphic_unitaryHeckeLFunction`,
  `HeckeAnalytic.unitaryHeckeLFunction_eq_LSeries`,
  `HeckeAnalytic.unitaryHeckeLFunction_mul_normPow`,
  `HeckeAnalytic.unitaryHeckeLFunction_one_eq_dedekindZetaC`,
  `HeckeAnalytic.analyticAt_unitaryHeckeLFunction`,
  `HeckeAnalytic.differentiable_unitaryHeckeLFunction`,
  `HeckeAnalytic.exists_entire_finiteOrder_pole_cleared_unitaryHeckeLFunction`.
* `HeckeAnalytic.exists_unitaryHeckeLFunction_left_halfPlane_bound`,
  `HeckeAnalytic.hasVerticalStripGrowth_unitaryHeckeLFunction`.
-/

public noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.InfinitePlace.Completion NumberField.mixedEmbedding
  NumberField.mixedEmbedding.fundamentalCone NumberField.Units Set Submodule
  TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter TauCeti.LFunctions
  TauCeti.NumberField.mixedEmbedding TauCeti.NumberField.Units Topology
open scoped BigOperators ComplexConjugate Pointwise Real nonZeroDivisors

namespace HeckeAnalytic

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Canonical global meromorphic continuation and exact pole location -/

/-- The canonical global meromorphic continuation of the L-series of a unitary Hecke character
`χ : HeckeCharacter K` (`χ.shift = 0`), in meromorphic normal form on `ℂ`. -/
def unitaryHeckeLFunction (χ : HeckeCharacter K) (hχ : χ.shift = 0) : ℂ → ℂ :=
  TauCeti.meromorphicContinuation 1
    (LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction))

/-- Definitional expansion of `unitaryHeckeLFunction`. -/
theorem unitaryHeckeLFunction_def (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    unitaryHeckeLFunction χ hχ = TauCeti.meromorphicContinuation 1
      (LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction)) := (rfl)

/-- `unitaryHeckeLFunction χ hχ` is in meromorphic normal form on all of `ℂ`. -/
theorem meromorphicNFOn_unitaryHeckeLFunction (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    MeromorphicNFOn (unitaryHeckeLFunction χ hχ) Set.univ :=
  meromorphicNFOn_meromorphicContinuation _ _

/-- `unitaryHeckeLFunction χ hχ` is meromorphic on `ℂ`. -/
theorem meromorphic_unitaryHeckeLFunction (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    Meromorphic (unitaryHeckeLFunction χ hχ) :=
  meromorphicOn_univ.mp (meromorphicNFOn_unitaryHeckeLFunction χ hχ).meromorphicOn

private theorem absNorm_pos_nz (J : (Ideal (𝓞 K))⁰) : 0 < Ideal.absNorm (J : Ideal (𝓞 K)) :=
  Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff (I := (J : Ideal (𝓞 K)))).not.mpr
    (nonZeroDivisors.coe_ne_zero J))

private theorem exists_rep_coprime_aux (χ : HeckeCharacter K) (c : ClassGroup (𝓞 K)) :
    ∃ J : (Ideal (𝓞 K))⁰, (finiteConductorModulus χ).IsCoprimeTo (J : Ideal (𝓞 K)) ∧
      ClassGroup.mk0 J = c := by
  obtain ⟨r, rfl⟩ := rayClassToClassGroup_surjective (finiteConductorModulus χ) c
  obtain ⟨J, rfl⟩ := idealClass_surjective (finiteConductorModulus χ) r
  have hcop := Modulus.mem_integralIdealsPrimeTo.mp J.property
  refine ⟨⟨J.val, mem_nonZeroDivisors_of_ne_zero (Modulus.isCoprimeTo_iff.mp hcop).1⟩, hcop, ?_⟩
  rw [idealClass_apply, rayClassToClassGroup_rayClassMk, ← ClassGroup.mk_mk0 (K := K)]
  congr 1; exact Units.ext (NumberFieldArithmetic.coe_integralIdealsAwayHom
    (finiteConductorModulus χ).support J).symm

private def normClassRep (χ : HeckeCharacter K) (c : ClassGroup (𝓞 K)) : (Ideal (𝓞 K))⁰ :=
  (exists_rep_coprime_aux χ c⁻¹).choose

private theorem normClassRep_coprime (χ : HeckeCharacter K) (c : ClassGroup (𝓞 K)) :
    (finiteConductorModulus χ).IsCoprimeTo (normClassRep χ c : Ideal (𝓞 K)) :=
  (exists_rep_coprime_aux χ c⁻¹).choose_spec.1

private theorem normClassRep_class (χ : HeckeCharacter K) (c : ClassGroup (𝓞 K)) :
    ClassGroup.mk0 (normClassRep χ c) = c⁻¹ :=
  (exists_rep_coprime_aux χ c⁻¹).choose_spec.2

private abbrev normCondIdeal (χ : HeckeCharacter K) : (Ideal (𝓞 K))⁰ :=
  ⟨χ.finiteConductor, mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩

private abbrev normClassM (χ : HeckeCharacter K) (c : ClassGroup (𝓞 K)) :=
  idealLattice K (FractionalIdeal.mk0 K (normClassRep χ c))

private abbrev normClassL (χ : HeckeCharacter K) (c : ClassGroup (𝓞 K)) :=
  idealLattice K (FractionalIdeal.mk0 K (normClassRep χ c * normCondIdeal χ))

private theorem normClassL_le_M (χ : HeckeCharacter K) (c : ClassGroup (𝓞 K)) :
    normClassL χ c ≤ normClassM χ c :=
  idealLattice_mul_le (normClassRep χ c) (normCondIdeal χ)

private instance normClassQuotFintype (χ : HeckeCharacter K) (c : ClassGroup (𝓞 K)) :
    Fintype (normClassM χ c ⧸ (normClassL χ c).comap (normClassM χ c).subtype) :=
  let _ : Finite (𝓞 K ⧸ χ.finiteConductor) :=
    Ring.HasFiniteQuotients.finiteQuotient χ.finiteConductor_ne_bot
  let _ : Finite (normClassM χ c ⧸ (normClassL χ c).comap (normClassM χ c).subtype) :=
    Finite.of_equiv (𝓞 K ⧸ χ.finiteConductor)
      (latticeQuotientEquivQuotient χ (normClassRep χ c) (normClassRep_coprime χ c)).symm.toEquiv
  Fintype.ofFinite _

private theorem normClassWeight_per (χ : HeckeCharacter K) (c : ClassGroup (𝓞 K))
    (x : normClassM χ c) (ℓ : normClassL χ c) :
    finiteCondLatticeWeight χ (normClassRep χ c) (x + ⟨ℓ.val, normClassL_le_M χ c ℓ.property⟩) =
      finiteCondLatticeWeight χ (normClassRep χ c) x :=
  finiteCondLatticeWeight_add_mem χ (normClassRep χ c) x ℓ

private def normCosetDualWeight (χ : HeckeCharacter K) (c : ClassGroup (𝓞 K))
    (ξ : mixedSpace K) : ℂ :=
  ∑ q : normClassM χ c ⧸ (normClassL χ c).comap (normClassM χ c).subtype,
    finiteCondLatticeWeight χ (normClassRep χ c) q.out *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (mixedInner K (q.out : mixedSpace K) ξ : ℂ))

private theorem norm_normCosetDualWeight_le (χ : HeckeCharacter K) (c : ClassGroup (𝓞 K))
    (ξ : mixedSpace K) :
    ‖normCosetDualWeight χ c ξ‖ ≤
      ∑ q : normClassM χ c ⧸ (normClassL χ c).comap (normClassM χ c).subtype,
        ‖finiteCondLatticeWeight χ (normClassRep χ c) q.out‖ := by
  refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun q _ ↦ by
    rw [norm_mul, Complex.norm_exp,
      show (2 * (Real.pi : ℂ) * Complex.I * (mixedInner K (q.out : mixedSpace K) ξ : ℂ)).re = 0
        by simp [Complex.mul_re], Real.exp_zero, mul_one]

private theorem normClassL_span_top (χ : HeckeCharacter K) (c : ClassGroup (𝓞 K)) :
    Submodule.span ℝ ((normClassL χ c : Submodule ℤ (mixedSpace K)) : Set (mixedSpace K)) = ⊤ := by
  classical exact IsZLattice.span_top

private def normClassFEPair (χ : HeckeCharacter K) (c : ClassGroup (𝓞 K)) : WeakFEPair ℂ :=
  (exists_weightedMellinFEPair (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
    (sum_mult_heckeImagExp_eq_zero χ) isUnitFundamentalDomain_unitFundamentalDomain
    (normClassL_span_top χ c) (normClassL_le_M χ c) (normClassWeight_per χ c)).choose

private def normClassDualScale (χ : HeckeCharacter K) (c : ClassGroup (𝓞 K)) : ℂ :=
  (exists_weightedMellinFEPair (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
    (sum_mult_heckeImagExp_eq_zero χ) isUnitFundamentalDomain_unitFundamentalDomain
    (normClassL_span_top χ c) (normClassL_le_M χ c) (normClassWeight_per χ c)).choose_spec.choose

private theorem normClassFEPair_spec (χ : HeckeCharacter K) (c : ClassGroup (𝓞 K)) :
    normClassDualScale χ c ≠ 0 ∧ (normClassFEPair χ c).k = 1 / 2 ∧ (normClassFEPair χ c).ε = 1 ∧
    (normClassFEPair χ c).f = weightedMellinKernel (heckeRealParity χ)
      (heckeComplexFreq χ) (heckeImagExp χ) (unitFundamentalDomain K) (normClassM χ c)
      (finiteCondLatticeWeight χ (normClassRep χ c)) ∧
    (normClassFEPair χ c).f₀ = weightedMellinConst (heckeRealParity χ)
      (heckeComplexFreq χ) (heckeImagExp χ) (unitFundamentalDomain K) (normClassM χ c)
      (finiteCondLatticeWeight χ (normClassRep χ c)) ∧
    (normClassFEPair χ c).g = (fun u ↦ normClassDualScale χ c *
      weightedMellinKernel (heckeRealParity χ) (heckeComplexFreq χ) (-heckeImagExp χ)
        (unitFundamentalDomain K)⁻¹ (mixedDual K (normClassL χ c))
        (fun ξ ↦ normCosetDualWeight χ c ξ.val) u) ∧
    (normClassFEPair χ c).g₀ = normClassDualScale χ c *
      weightedMellinConst (heckeRealParity χ) (heckeComplexFreq χ) (-heckeImagExp χ)
        (unitFundamentalDomain K)⁻¹ (mixedDual K (normClassL χ c))
        (fun ξ ↦ normCosetDualWeight χ c ξ.val) ∧
    TauCeti.OrderLE (normClassFEPair χ c).Λ₀ 1 :=
  (exists_weightedMellinFEPair (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
    (sum_mult_heckeImagExp_eq_zero χ) isUnitFundamentalDomain_unitFundamentalDomain
    (normClassL_span_top χ c) (normClassL_le_M χ c)
    (normClassWeight_per χ c)).choose_spec.choose_spec

private theorem normClassFEPair_f (χ : HeckeCharacter K) (c : ClassGroup (𝓞 K)) :
    (normClassFEPair χ c).f = weightedMellinKernel (heckeRealParity χ)
      (heckeComplexFreq χ) (heckeImagExp χ) (unitFundamentalDomain K) (normClassM χ c)
      (finiteCondLatticeWeight χ (normClassRep χ c)) :=
  (normClassFEPair_spec χ c).2.2.2.1

private theorem normClassFEPair_g (χ : HeckeCharacter K) (c : ClassGroup (𝓞 K)) :
    (normClassFEPair χ c).g = fun u ↦ normClassDualScale χ c *
      weightedMellinKernel (heckeRealParity χ) (heckeComplexFreq χ) (-heckeImagExp χ)
        (unitFundamentalDomain K)⁻¹ (mixedDual K (normClassL χ c))
        (fun ξ ↦ normCosetDualWeight χ c ξ.val) u :=
  (normClassFEPair_spec χ c).2.2.2.2.2.1

private theorem normClassFEPair_f₀ (χ : HeckeCharacter K) (c : ClassGroup (𝓞 K)) :
    (normClassFEPair χ c).f₀ = weightedMellinConst (heckeRealParity χ)
      (heckeComplexFreq χ) (heckeImagExp χ) (unitFundamentalDomain K) (normClassM χ c)
      (finiteCondLatticeWeight χ (normClassRep χ c)) :=
  (normClassFEPair_spec χ c).2.2.2.2.1

private theorem normClassFEPair_g₀_eq_mul (χ : HeckeCharacter K) (c : ClassGroup (𝓞 K)) :
    (normClassFEPair χ c).g₀ = normClassDualScale χ c *
      weightedMellinConst (heckeRealParity χ) (heckeComplexFreq χ) (-heckeImagExp χ)
        (unitFundamentalDomain K)⁻¹ (mixedDual K (normClassL χ c))
        (fun ξ ↦ normCosetDualWeight χ c ξ.val) :=
  (normClassFEPair_spec χ c).2.2.2.2.2.2.1

private theorem normClassFEPair_k (χ : HeckeCharacter K) (c : ClassGroup (𝓞 K)) :
    (normClassFEPair χ c).k = 1 / 2 :=
  (normClassFEPair_spec χ c).2.1

private theorem normClassFEPair_ε (χ : HeckeCharacter K) (c : ClassGroup (𝓞 K)) :
    (normClassFEPair χ c).ε = 1 :=
  (normClassFEPair_spec χ c).2.2.1

private def normClassCoeff (χ : HeckeCharacter K) (c : ClassGroup (𝓞 K)) : ℂ :=
  ((χ.idealCharacter ⟨FractionalIdeal.mk0 K (normClassRep χ c),
    coe_mk0_mem_idealsPrimeTo (normClassRep_coprime χ c)⟩)⁻¹ : ℂˣ)

private def normClassTerm (χ : HeckeCharacter K) (c : ClassGroup (𝓞 K)) (s : ℂ) : ℂ :=
  invHeckeGammaFactor (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ) s *
      ((s - 1) * (normClassFEPair χ c).Λ₀ (s / 2) + 2 * (normClassFEPair χ c).g₀) -
    2 * (s - 1) * (normClassFEPair χ c).f₀ *
      dslope (invHeckeGammaFactor (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)) 0 s

private def normPoleCleared (χ : HeckeCharacter K) (s : ℂ) : ℂ :=
  (torsionOrder K : ℂ)⁻¹ * ∑ c : ClassGroup (𝓞 K),
    normClassCoeff χ c * ((Ideal.absNorm (normClassRep χ c : Ideal (𝓞 K)) : ℂ) ^ s) *
      normClassTerm χ c s

private theorem differentiable_normPoleCleared (χ : HeckeCharacter K) :
    Differentiable ℂ (normPoleCleared χ) := by
  have hinv := differentiable_invHeckeGammaFactor
    (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
  have hdsl : Differentiable ℂ (dslope (invHeckeGammaFactor
      (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)) 0) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope
      (isOpen_univ.mem_nhds (Set.mem_univ (0 : ℂ)))).mpr hinv.differentiableOn)
  refine (Differentiable.fun_sum fun c _ ↦ ?_).const_mul _
  refine ((differentiable_const _).mul fun s ↦ differentiableAt_id.const_cpow
    (.inl (Nat.cast_ne_zero.mpr (absNorm_pos_nz _).ne'))).mul ?_
  exact (hinv.mul (((differentiable_id.sub (differentiable_const 1)).mul
    ((normClassFEPair χ c).differentiable_Λ₀.comp (differentiable_id.div_const 2))).add
    (differentiable_const _))).sub
    ((((differentiable_const (2 : ℂ)).mul
      (differentiable_id.sub (differentiable_const 1))).mul (differentiable_const _)).mul hdsl)

private theorem orderLE_normPoleCleared (χ : HeckeCharacter K) :
    TauCeti.OrderLE (normPoleCleared χ) 1 := by
  have hinv := orderLE_invHeckeGammaFactor
    (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
  have hlin : TauCeti.OrderLE (fun s : ℂ ↦ s - 1) 1 :=
    (show (Polynomial.X - 1 : Polynomial ℂ).eval = fun s : ℂ ↦ s - 1 from
      funext fun _ ↦ by simp) ▸ ((Polynomial.X - 1 : Polynomial ℂ).orderLE_eval.mono zero_le_one)
  refine (TauCeti.OrderLE.sum fun c _ ↦ ?_).const_mul _
  have hNpos : 0 < (Ideal.absNorm (normClassRep χ c : Ideal (𝓞 K)) : ℝ) :=
    Nat.cast_pos.mpr (absNorm_pos_nz _)
  have hcpow : TauCeti.OrderLE (fun s : ℂ ↦
      (Ideal.absNorm (normClassRep χ c : Ideal (𝓞 K)) : ℂ) ^ s) 1 := by
    rw [show (fun s : ℂ ↦ (Ideal.absNorm (normClassRep χ c : Ideal (𝓞 K)) : ℂ) ^ s) =
        fun s : ℂ ↦ Complex.exp ((Real.log (Ideal.absNorm (normClassRep χ c : Ideal (𝓞 K))) : ℂ) *
          s) from funext fun s ↦ by
      rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hNpos.ne'),
        Complex.ofReal_log hNpos.le]]
    exact TauCeti.orderLE_cexp_mul _
  have hΛ₀ : TauCeti.OrderLE (fun s : ℂ ↦ (normClassFEPair χ c).Λ₀ (s / 2)) 1 := by
    rw [show (fun s : ℂ ↦ (normClassFEPair χ c).Λ₀ (s / 2)) =
        fun s : ℂ ↦ (normClassFEPair χ c).Λ₀ ((2 : ℂ)⁻¹ * s + 0) from
      funext fun _ ↦ by congr 1; ring]
    exact (normClassFEPair_spec χ c).2.2.2.2.2.2.2.comp_mul_add _ _
  exact (hcpow.const_mul _).mul ((hinv.mul ((hlin.mul hΛ₀).add (TauCeti.orderLE_const _ 1))).sub
    ((((hlin.const_mul 2).mul (TauCeti.orderLE_const _ 1)).mul (orderLE_dslope_zero hinv))))

private theorem normClassFEPair_f₀_eq_zero_of_ne
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (havg : heckeAvgImShift χ = 0)
    (c : ClassGroup (𝓞 K)) (h : harmonicDeg (heckeRealParity χ) (heckeComplexFreq χ) ≠ 0 ∨
      χ.finiteConductor ≠ ⊤ ∨ heckeImagExp χ ≠ 0) : (normClassFEPair χ c).f₀ = 0 := by
  set p := heckeRealParity χ; set m := heckeComplexFreq χ; set v := heckeImagExp χ
  rw [normClassFEPair_f₀, weightedMellinConst_def]
  by_cases hdeg : harmonicDeg p m = 0
  · rw [ite_eq_left hdeg]
    by_cases h𝔣 : χ.finiteConductor ≠ ⊤
    · obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal χ.finiteConductor h𝔣
      let w : HeightOneSpectrum (𝓞 K) :=
        ⟨𝔪, h𝔪.isPrime, fun hb ↦ χ.finiteConductor_ne_bot (le_bot_iff.mp (hb ▸ hle))⟩
      rw [finiteCondLatticeWeight_eq χ (normClassRep χ c) 0 (by simp :
          mixedEmbedding K (((0 : 𝓞 K) : K)) = ((0 : normClassM χ c) : mixedSpace K)),
        finiteCondWeightRing_apply_of_not_coprime χ fun hall ↦ hall w
          ((mem_support_finiteConductorModulus_iff χ w).mpr (Ideal.dvd_iff_le.mpr hle))
          w.asIdeal.zero_mem, zero_mul]
    · have hv0 : v ≠ 0 := h.elim (absurd hdeg) (·.elim (absurd · h𝔣) id)
      push Not at h𝔣
      have hsupp : (finiteConductorModulus χ).support = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        fun w hw ↦ w.isPrime.ne_top (top_unique (Ideal.le_of_dvd
          ((mem_support_finiteConductorModulus_iff χ w).mp hw |>.trans h𝔣.dvd)))
      have hinv_u (u : (𝓞 K)ˣ) (x : normOneSurface K) :
          archWeight p m v (unitScale u x.val) = archWeight p m v x.val := by
        rw [archWeight_unitScale p m v u (mem_normOneSurface.mp x.property).1]
        set uK : Kˣ := Units.mk0 ((u : 𝓞 K) : K) (by exact_mod_cast Units.ne_zero u)
        have hprin_u : toPrincipalIdeal (𝓞 K) K uK = 1 := Units.ext <| by
          rw [Units.val_one, coe_toPrincipalIdeal]
          change FractionalIdeal.spanSingleton (𝓞 K)⁰ ((u : 𝓞 K) : K) = 1
          rw [← FractionalIdeal.coeIdeal_span_singleton,
            Ideal.span_singleton_eq_top.mpr u.isUnit, FractionalIdeal.coeIdeal_top]
        have hu_mem : toPrincipalIdeal (𝓞 K) K uK ∈ idealsPrimeTo (finiteConductorModulus χ) :=
          hprin_u.symm ▸ Subgroup.one_mem _
        have harch1 : archChar p m v (mixedEmbedding K (uK : K)) = 1 := by
          have hu_id := idealCharacter_apply_toPrincipalIdeal_general χ uK hu_mem
          rw [hsupp, Finset.prod_empty, inv_one, one_mul] at hu_id
          rw [← prod_infiniteComponent_inv_eq_archChar hχ havg uK, ← hu_id,
            show (⟨toPrincipalIdeal (𝓞 K) K uK, hu_mem⟩ :
              idealsPrimeTo (finiteConductorModulus χ)) = 1 from Subtype.ext hprin_u, map_one]; rfl
        rw [archChar_def, harmonicPoly_eq_one_of_harmonicDeg_eq_zero hdeg, one_mul] at harch1
        have hprod1 : (∏ w : InfinitePlace K, (normAtPlace w (mixedEmbedding K (uK : K)) : ℂ) ^
            ((harmonicPlaceDeg p m w : ℂ) - Complex.I * (mult w : ℂ) * (v w : ℂ))) = 1 := by
          rw [← inv_one, ← harch1, ← Finset.prod_inv_distrib]
          exact Finset.prod_congr rfl fun w _ ↦ by
            rw [← Complex.cpow_neg, harmonicPlaceDeg_eq_zero_of_harmonicDeg_eq_zero hdeg w]; simp
        change (∏ w : InfinitePlace K, (normAtPlace w (mixedEmbedding K (uK : K)) : ℂ) ^ _) * _ = _
        rw [hprod1, one_mul]
      rw [integral_archWeight_eq_zero_of_ne_zero hdeg (sum_mult_heckeImagExp_eq_zero χ) hv0
        hinv_u isUnitFundamentalDomain_unitFundamentalDomain, mul_zero]
  · exact ite_eq_right hdeg

private theorem normPoleCleared_eq_sum_Λ
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (havg : heckeAvgImShift χ = 0)
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    normPoleCleared χ s = (s - 1) * (torsionOrder K : ℂ)⁻¹ *
      invHeckeGammaFactor (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ) s *
      ∑ c : ClassGroup (𝓞 K),
        normClassCoeff χ c * ((Ideal.absNorm (normClassRep χ c : Ideal (𝓞 K)) : ℂ) ^ s) *
          (normClassFEPair χ c).Λ (s / 2) := by
  have h1s : (1 / 2 : ℂ) - s / 2 ≠ 0 := fun h ↦ hs1 (by linear_combination -2 * h)
  have hterm_eq (c : ClassGroup (𝓞 K)) : normClassTerm χ c s =
      invHeckeGammaFactor (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ) s *
        ((s - 1) * (normClassFEPair χ c).Λ (s / 2)) := by
    have hΛ_expand : (s - 1) * (normClassFEPair χ c).Λ (s / 2) =
        (s - 1) * (normClassFEPair χ c).Λ₀ (s / 2) -
          (2 * (s - 1) / s) * (normClassFEPair χ c).f₀ + 2 * (normClassFEPair χ c).g₀ := by
      rw [WeakFEPair.Λ, normClassFEPair_ε, normClassFEPair_k]
      simp only [smul_eq_mul]; push_cast; field_simp [hs0, h1s]; ring
    rw [hΛ_expand, normClassTerm]
    by_cases hf0 : (normClassFEPair χ c).f₀ = 0
    · rw [hf0]; ring
    · have hdeg := by_contra fun hne ↦ hf0 (normClassFEPair_f₀_eq_zero_of_ne hχ havg c (.inl hne))
      have hv0 := by_contra fun hne ↦
        hf0 (normClassFEPair_f₀_eq_zero_of_ne hχ havg c (.inr (.inr hne)))
      rw [dslope_of_ne _ hs0, slope_def_field, invHeckeGammaFactor_zero_eq_zero hdeg hv0,
        sub_zero, sub_zero]; field_simp [hs0]; ring
  rw [normPoleCleared]; simp_rw [hterm_eq]; rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem normPoleCleared_unfold_class
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (havg : heckeAvgImShift χ = 0)
    (c : ClassGroup (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    normClassCoeff χ c * ((Ideal.absNorm (normClassRep χ c : Ideal (𝓞 K)) : ℂ) ^ s) *
      (normClassFEPair χ c).Λ (s / 2) =
    (torsionOrder K : ℂ) *
      heckeGammaFactor (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ) s *
      ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
        (unitaryHeckeWeight χ hχ).val (𝔟 : Ideal (𝓞 K)) *
          (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
  classical
  set p := heckeRealParity χ; set m := heckeComplexFreq χ; set v := heckeImagExp χ
  set J := normClassRep χ c
  have hhalf : (normClassFEPair χ c).k < (s / 2).re := by
    rw [normClassFEPair_k, Complex.div_ofNat_re]; linarith
  rw [← ((normClassFEPair χ c).hasMellin hhalf).2, normClassFEPair_f, normClassFEPair_f₀,
    mellin_weightedMellinKernel_sub_const p m v (sum_mult_heckeImagExp_eq_zero χ)
      isUnitFundamentalDomain_unitFundamentalDomain J zero_le_one
      (norm_finiteCondLatticeWeight_le_one hχ J) (finiteCondLatticeWeight_unit_compat hχ havg J) hs]
  let B := {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c}
  set Ic : (FractionalIdeal (𝓞 K)⁰ K)ˣ := FractionalIdeal.mk0 K J
  let e_cls : B ≃ {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = (ClassGroup.mk K Ic)⁻¹} :=
    Equiv.subtypeEquivRight fun _ ↦ by rw [ClassGroup.mk_mk0, normClassRep_class χ c, inv_inv]
  let e_cone : B × torsion K ≃ idealSet K J :=
    (Equiv.prodCongr e_cls (Equiv.refl _)).trans <|
      (idealLatticeFundamentalConeEquiv Ic).trans
        (idealSetEquivIdealLatticeFundamentalCone K J).symm
  have he_cone_val (𝔟 : B) (ζ : torsion K) : ((e_cone (𝔟, ζ) : idealSet K J) : mixedSpace K) =
      (ζ : (𝓞 K)ˣ) • mixedEmbedding K (coneGen Ic (e_cls 𝔟)) := by
    rw [← coe_idealSetEquivIdealLatticeFundamentalCone (K := K) (J := J) (e_cone (𝔟, ζ)),
      show idealSetEquivIdealLatticeFundamentalCone K J (e_cone (𝔟, ζ)) =
        idealLatticeFundamentalConeEquiv Ic (e_cls 𝔟, ζ) by simp [e_cone],
      coe_idealLatticeFundamentalConeEquiv]
  have ha_val (𝔟 : B) (ζ : torsion K) : let a := e_cone (𝔟, ζ)
      finiteCondLatticeWeight χ J ⟨a.val, a.property.2⟩ * archChar p m v a.val =
        (unitaryHeckeWeight χ hχ).val (J : Ideal (𝓞 K)) *
          (unitaryHeckeWeight χ hχ).val (𝔟 : Ideal (𝓞 K)) := by
    dsimp only
    set a : idealSet K J := e_cone (𝔟, ζ)
    set x0 : 𝓞 K := idealLatticePreimage J ⟨a.val, a.property.2⟩
    have hx0 := idealLatticePreimage_spec J ⟨a.val, a.property.2⟩
    have hx0K_eq : (x0 : K) = ((ζ.val : 𝓞 K) : K) * coneGen Ic (e_cls 𝔟) :=
      mixedEmbedding_injective K <| by rw [hx0.2, he_cone_val 𝔟 ζ, unitSMul_smul, ← map_mul]
    have hI_eq : Ideal.span ({x0} : Set (𝓞 K)) = (J : Ideal (𝓞 K)) * (𝔟 : Ideal (𝓞 K)) := by
      apply FractionalIdeal.coeIdeal_injective (K := K); dsimp only
      rw [FractionalIdeal.coeIdeal_span_singleton,
        show algebraMap (𝓞 K) K x0 = (x0 : K) from rfl, hx0K_eq, map_mul,
        ← FractionalIdeal.coeIdeal_span_singleton, Ideal.span_singleton_eq_top.mpr ζ.val.isUnit,
        FractionalIdeal.coeIdeal_top, one_mul, ← mul_eq_spanSingleton_coneGen Ic (e_cls 𝔟),
        FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_mul, mul_comm]; rfl
    have hx0_ne : x0 ≠ 0 := fun h0 ↦ mul_ne_zero (nonZeroDivisors.coe_ne_zero J)
      (nonZeroDivisors.coe_ne_zero 𝔟.val)
      (by rw [← hI_eq, h0, Ideal.span_singleton_zero, Ideal.zero_eq_bot])
    rw [finiteCondLatticeWeight_eq χ J ⟨a.val, a.property.2⟩ hx0.2, ← map_mul, ← hI_eq]
    have hcop_iff : (finiteConductorModulus χ).IsCoprimeTo (Ideal.span ({x0} : Set (𝓞 K))) ↔
        ∀ w ∈ (finiteConductorModulus χ).support, x0 ∉ w.asIdeal := by
      rw [Modulus.isCoprimeTo_iff]
      exact ⟨fun h w hw hm ↦ h.2 w hw (Ideal.dvd_iff_le.mpr
          ((Ideal.span_singleton_le_iff_mem w.asIdeal).mpr hm)),
        fun h ↦ ⟨by simpa [Ideal.span_singleton_eq_bot] using hx0_ne, fun w hw hdvd ↦
          h w hw ((Ideal.span_singleton_le_iff_mem w.asIdeal).mp (Ideal.le_of_dvd hdvd))⟩⟩
    by_cases hcop : (finiteConductorModulus χ).IsCoprimeTo (Ideal.span ({x0} : Set (𝓞 K)))
    · set xK : Kˣ := Units.mk0 (x0 : K) (by exact_mod_cast hx0_ne)
      have hprin : toPrincipalIdeal (𝓞 K) K xK = FractionalIdeal.mk0 K ⟨Ideal.span {x0},
          mem_nonZeroDivisors_of_ne_zero (Modulus.isCoprimeTo_iff.mp hcop).1⟩ :=
        Units.ext <| by rw [coe_toPrincipalIdeal]; simp [xK]
      have hxK_mem : toPrincipalIdeal (𝓞 K) K xK ∈ idealsPrimeTo (finiteConductorModulus χ) :=
        hprin ▸ coe_mk0_mem_idealsPrimeTo hcop
      rw [val_unitaryHeckeWeight, heckeMultiplicativeWeight_apply_of_isCoprimeTo χ hcop,
        finiteCondWeightRing_apply_of_ne_zero χ hx0_ne (hcop_iff.mp hcop), ← hx0.2]
      change _ * archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
        (mixedEmbedding K (xK : K)) = _
      rw [← prod_infiniteComponent_inv_eq_archChar hχ havg xK, ← Units.val_mul,
        ← idealCharacter_apply_toPrincipalIdeal_general χ xK hxK_mem]
      congr 2; exact Subtype.ext hprin
    · rw [val_unitaryHeckeWeight, heckeMultiplicativeWeight_apply_of_not_isCoprimeTo χ hcop,
        finiteCondWeightRing_apply_of_not_coprime χ (mt hcop_iff.mpr hcop), zero_mul]
  set G_b : B → ℂ := fun 𝔟 ↦ (unitaryHeckeWeight χ hχ).val (J : Ideal (𝓞 K)) *
    (Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-s) *
    ((unitaryHeckeWeight χ hχ).val (𝔟 : Ideal (𝓞 K)) *
      (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s))
  have hGn : Summable fun 𝔟 ↦ ‖G_b 𝔟‖ :=
    (((summable_idealTerm_of_unitary_of_one_lt_re (unitaryHeckeWeight χ hχ) hs).norm.subtype
      _).mul_left ‖(unitaryHeckeWeight χ hχ).val (J : Ideal (𝓞 K)) *
        (Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-s)‖).congr fun 𝔟 ↦ by
      simp [G_b, idealTerm_def, Complex.cpow_neg, div_eq_mul_inv]
  have hcongr : (∑' q : B × torsion K,
        finiteCondLatticeWeight χ J ⟨(e_cone q).val, (e_cone q).property.2⟩ *
          archChar p m v (e_cone q).val *
          ((mixedEmbedding.norm (e_cone q).val : ℝ) : ℂ) ^ (-s)) =
      ∑' q : B × torsion K, G_b q.1 * 1 := by
    refine tsum_congr fun ⟨𝔟, ζ⟩ ↦ ?_
    dsimp only [G_b]
    rw [ha_val 𝔟 ζ, he_cone_val 𝔟 ζ, norm_unit_smul, norm_mixedEmbedding_coneGen,
      FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast,
      Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast,
      Complex.natCast_mul_cpow, show (e_cls 𝔟 : (Ideal (𝓞 K))⁰) = 𝔟 from rfl]; ring
  rw [← e_cone.tsum_eq, hcongr, ← tsum_mul_tsum_of_summable_norm hGn
      (Summable.of_finite (f := fun _ : torsion K ↦ ‖(1 : ℂ)‖)),
    tsum_const, nsmul_eq_mul, mul_one, mul_comm, tsum_mul_left, ← torsionOrder]
  have hcoeff_mul : normClassCoeff χ c *
      (unitaryHeckeWeight χ hχ).val (J : Ideal (𝓞 K)) = 1 := by
    rw [val_unitaryHeckeWeight,
      heckeMultiplicativeWeight_apply_of_isCoprimeTo χ (normClassRep_coprime χ c)]
    exact congrArg Units.val (inv_mul_cancel _)
  have hN_mul : (Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ s *
      (Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-s) = 1 := by
    rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (absNorm_pos_nz _).ne'),
      add_neg_cancel, Complex.cpow_zero]
  linear_combination (torsionOrder K : ℂ) *
    heckeGammaFactor p m v s *
    (∑' 𝔟 : B,
      (unitaryHeckeWeight χ hχ).val (𝔟 : Ideal (𝓞 K)) *
        (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s)) *
    ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ s *
      (Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-s) * hcoeff_mul + hN_mul)

private theorem normPoleCleared_eq_sub_one_mul_LSeries
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (havg : heckeAvgImShift χ = 0)
    {s : ℂ} (hs : 1 < s.re) : normPoleCleared χ s =
      (s - 1) * LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s := by
  have hs_pos : 0 < s.re := zero_lt_one.trans hs
  have hgam_ne := heckeGammaFactor_ne_zero_of_re_pos
    (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ) hs_pos
  have ht0 : (torsionOrder K : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by rw [torsionOrder]; exact Nat.card_pos.ne')
  rw [normPoleCleared_eq_sum_Λ hχ havg (fun h ↦ by simp [h] at hs_pos) (fun h ↦ by simp [h] at hs)]
  have hL_eq : LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s =
      ∑ c : ClassGroup (𝓞 K), ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
        (unitaryHeckeWeight χ hχ).val (𝔟 : Ideal (𝓞 K)) *
          (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
    have hsum_all := summable_idealTerm_of_unitary_of_one_lt_re (unitaryHeckeWeight χ hχ) hs
    let e_fib := Equiv.sigmaFiberEquiv (ClassGroup.mk0 (R := 𝓞 K))
    have hsum_sig := e_fib.summable_iff.mpr hsum_all
    rw [LSeries_normCoeff K hsum_all, ← e_fib.tsum_eq]
    change (∑' p' : (Σ c : ClassGroup (𝓞 K), {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c}),
        (idealTerm K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction s ∘ e_fib) p') = _
    rw [Summable.tsum_sigma' (fun _ ↦ hsum_sig.comp_injective sigma_mk_injective) hsum_sig,
      tsum_fintype]
    exact Finset.sum_congr rfl fun _ _ ↦ tsum_congr fun 𝔟 ↦ by
      simp [e_fib, idealTerm_def, Complex.cpow_neg, div_eq_mul_inv]
  simp_rw [normPoleCleared_unfold_class hχ havg _ hs]
  rw [← Finset.mul_sum, ← hL_eq, invHeckeGammaFactor_def]; field_simp [ht0, hgam_ne]

private theorem normPoleCleared_one_eq_zero
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (havg : heckeAvgImShift χ = 0) (hne : χ ≠ 1) :
    normPoleCleared χ 1 = 0 := by
  obtain ⟨G, hG_an, hG_eq, hG1⟩ := exists_analyticOnNhd_sub_one_mul_LSeries_normalized hχ havg
  have hP_an : AnalyticOnNhd ℂ (normPoleCleared χ) {s : ℂ | 0 < s.re} :=
    (analyticOnNhd_univ_iff_differentiable.mpr (differentiable_normPoleCleared χ)).mono
      (Set.subset_univ _)
  have hev : normPoleCleared χ =ᶠ[𝓝 (2 : ℂ)] G := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with s hs
    rw [normPoleCleared_eq_sub_one_mul_LSeries hχ havg hs, hG_eq s hs]
  rw [hP_an.eqOn_of_preconnected_of_eventuallyEq hG_an (convex_halfSpace_re_gt 0).isPreconnected
    (by norm_num) hev (by norm_num)]
  exact hG1 hne

private theorem unitaryHeckeLFunction_eq_div_normPoleCleared
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (havg : heckeAvgImShift χ = 0)
    {s : ℂ} (hs : s ≠ 1) : unitaryHeckeLFunction χ hχ s = normPoleCleared χ s / (s - 1) := by
  let g : ℂ → ℂ := fun z ↦ normPoleCleared χ z / (z - 1)
  have hg_an (z : ℂ) (hz : z ≠ 1) : AnalyticAt ℂ g z :=
    ((differentiable_normPoleCleared χ).analyticAt z).div
      (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hz)
  have hg_mero : Meromorphic g := fun z ↦
    ((differentiable_normPoleCleared χ).analyticAt z).meromorphicAt.div
      (analyticAt_id.sub analyticAt_const).meromorphicAt
  rw [unitaryHeckeLFunction_def, meromorphicContinuation_eq_toMeromorphicNFOn hg_mero
      (fun z hz ↦ hg_an z fun h ↦ by simp [h] at hz) fun z hz ↦ by
      dsimp only [g]; rw [normPoleCleared_eq_sub_one_mul_LSeries hχ havg hz,
        mul_div_cancel_left₀ _ (sub_ne_zero.mpr fun h ↦ by simp [h] at hz)],
    toMeromorphicNFOn_apply_of_analyticAt hg_mero (hg_an s hs)]

private def normChar (χ : HeckeCharacter K) : HeckeCharacter K :=
  χ * HeckeCharacter.normPow K (Complex.I * (-heckeAvgImShift χ : ℝ))

private theorem normChar_shift {χ : HeckeCharacter K} (hχ : χ.shift = 0) :
    (normChar χ).shift = 0 := shift_mul_normPow_I_mul hχ _

private theorem normChar_avg (χ : HeckeCharacter K) : heckeAvgImShift (normChar χ) = 0 := by
  simpa only [normChar, show Complex.I * ((-heckeAvgImShift χ : ℝ) : ℂ) =
      -(Complex.I * (heckeAvgImShift χ : ℂ)) by push_cast; ring] using
    heckeAvgImShift_mul_normPow_neg χ

private theorem normChar_mul_back (χ : HeckeCharacter K) :
    normChar χ * HeckeCharacter.normPow K (Complex.I * (heckeAvgImShift χ : ℝ)) = χ := by
  simp only [normChar, show Complex.I * ((-heckeAvgImShift χ : ℝ) : ℂ) =
    -(Complex.I * (heckeAvgImShift χ : ℂ)) by push_cast; ring, mul_assoc,
    ← HeckeCharacter.normPow_add, neg_add_cancel, HeckeCharacter.normPow_zero, mul_one]

private theorem LSeries_unitaryHeckeWeight_mul_normPow_aux (χ : HeckeCharacter K)
    (hχ : χ.shift = 0) (t : ℝ) (s : ℂ) :
    LSeries (normCoeff K (unitaryHeckeWeight (χ * HeckeCharacter.normPow K (Complex.I * t))
        (shift_mul_normPow_I_mul hχ t)).toIdealArithmeticFunction) s =
      LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction)
        (s + Complex.I * t) := by
  rw [unitaryHeckeWeight_mul_normPow χ hχ t,
    funext (UnitaryIdealWeight.normCoeff_normTwist (Complex.I * t) (by simp)
      (unitaryHeckeWeight χ hχ))]
  exact TauCeti.LSeries.LSeries_mul_natCast_cpow_neg _ (Complex.I * t) s

private theorem normChar_LSeries_eq (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    {s : ℂ} (hs : 1 < s.re) :
    unitaryHeckeLFunction (normChar χ) (normChar_shift hχ)
        (s + Complex.I * (heckeAvgImShift χ : ℂ)) =
      LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s := by
  have hs' : 1 < (s + Complex.I * (heckeAvgImShift χ : ℂ)).re := by simpa using hs
  have hs1 : s + Complex.I * (heckeAvgImShift χ : ℂ) ≠ 1 := fun h ↦ by simp [h] at hs'
  have hwt : unitaryHeckeWeight χ hχ = unitaryHeckeWeight
      (normChar χ * HeckeCharacter.normPow K (Complex.I * heckeAvgImShift χ))
      (shift_mul_normPow_I_mul (normChar_shift hχ) _) := by
    have hcongr : ∀ {ψ₁ ψ₂ : HeckeCharacter K} (h₁ : ψ₁.shift = 0) (h₂ : ψ₂.shift = 0),
        ψ₁ = ψ₂ → unitaryHeckeWeight ψ₁ h₁ = unitaryHeckeWeight ψ₂ h₂ := by
      rintro _ _ _ _ rfl; rfl
    exact hcongr hχ _ (normChar_mul_back χ).symm
  rw [unitaryHeckeLFunction_eq_div_normPoleCleared (normChar_shift hχ) (normChar_avg χ) hs1,
    normPoleCleared_eq_sub_one_mul_LSeries (normChar_shift hχ) (normChar_avg χ) hs',
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr hs1), hwt, LSeries_unitaryHeckeWeight_mul_normPow_aux]

private theorem unitaryHeckeLFunction_eq_shift_normalized
    (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    unitaryHeckeLFunction χ hχ = fun s ↦ unitaryHeckeLFunction (normChar χ) (normChar_shift hχ)
      (s + Complex.I * (heckeAvgImShift χ : ℂ)) :=
  meromorphicContinuation_eq (fun _ _ ↦ MeromorphicNFAt.comp_analyticAt
    (g := fun z : ℂ ↦ z + Complex.I * (heckeAvgImShift χ : ℂ))
    (meromorphicNFOn_unitaryHeckeLFunction (normChar χ) (normChar_shift hχ) (Set.mem_univ _))
    (analyticAt_id.add analyticAt_const)) fun _ hs ↦ normChar_LSeries_eq χ hχ hs

/-- On the half-plane `1 < Re s`, `unitaryHeckeLFunction χ hχ` agrees with the Dirichlet series
of `unitaryHeckeWeight χ hχ`. -/
theorem unitaryHeckeLFunction_eq_LSeries (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    {s : ℂ} (hs : 1 < s.re) : unitaryHeckeLFunction χ hχ s =
      LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s := by
  rw [unitaryHeckeLFunction_eq_shift_normalized χ hχ]; exact normChar_LSeries_eq χ hχ hs

/-- Twisting a unitary Hecke character by `normPow K (I * t)` translates `unitaryHeckeLFunction`
vertically by `I * t` on the entire complex plane. -/
theorem unitaryHeckeLFunction_mul_normPow (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (t : ℝ) (s : ℂ) :
    unitaryHeckeLFunction (χ * HeckeCharacter.normPow K (Complex.I * t))
        (shift_mul_normPow_I_mul hχ t) s = unitaryHeckeLFunction χ hχ (s + Complex.I * t) :=
  congrFun (meromorphicContinuation_eq (fun _ _ ↦ MeromorphicNFAt.comp_analyticAt
    (g := fun w : ℂ ↦ w + Complex.I * t)
    (meromorphicNFOn_unitaryHeckeLFunction χ hχ (Set.mem_univ _))
    (analyticAt_id.add analyticAt_const)) fun z hz ↦ by
    dsimp only [Function.comp_apply]
    rw [unitaryHeckeLFunction_eq_LSeries χ hχ (by simpa using hz),
      LSeries_unitaryHeckeWeight_mul_normPow_aux]) s

/-- The unitary Hecke L-function of the trivial character coincides globally with
`dedekindZetaC K`. -/
theorem unitaryHeckeLFunction_one_eq_dedekindZetaC :
    unitaryHeckeLFunction (1 : HeckeCharacter K) HeckeCharacter.shift_one = dedekindZetaC K := by
  rw [unitaryHeckeLFunction_def, dedekindZetaC_def, unitaryHeckeWeight_one,
    UnitaryIdealWeight.toIdealArithmeticFunction_one]
  congr 1; funext s; exact (dedekindZeta_eq_LSeries_normCoeff_one K s).symm

/-- `unitaryHeckeLFunction χ hχ` is analytic at every `s ≠ 1 - I * heckeAvgImShift χ`. -/
theorem analyticAt_unitaryHeckeLFunction (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    {s : ℂ} (hs : s ≠ 1 - Complex.I * (heckeAvgImShift χ : ℂ)) :
    AnalyticAt ℂ (unitaryHeckeLFunction χ hχ) s := by
  rw [unitaryHeckeLFunction_eq_shift_normalized χ hχ]
  have hs' : s + Complex.I * (heckeAvgImShift χ : ℂ) ≠ 1 := fun h ↦ hs (by linear_combination h)
  exact AnalyticAt.comp (g := unitaryHeckeLFunction (normChar χ) (normChar_shift hχ))
    (f := fun z : ℂ ↦ z + Complex.I * (heckeAvgImShift χ : ℂ))
    ((((differentiable_normPoleCleared (normChar χ)).analyticAt _).div
      (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hs')).congr <| by
      filter_upwards [isOpen_ne.mem_nhds hs'] with z hz
      exact (unitaryHeckeLFunction_eq_div_normPoleCleared (normChar_shift hχ)
        (normChar_avg χ) hz).symm)
    (analyticAt_id.add analyticAt_const)

/-- For every unitary Hecke character `χ` that is not a pure imaginary norm power,
`unitaryHeckeLFunction χ hχ` is entire. -/
theorem differentiable_unitaryHeckeLFunction (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * t)) :
    Differentiable ℂ (unitaryHeckeLFunction χ hχ) := by
  have hne : normChar χ ≠ 1 := fun h1 ↦ hnt (heckeAvgImShift χ) <| by
    have := normChar_mul_back χ; rw [h1, one_mul] at this; exact this.symm
  let f : ℂ → ℂ := dslope (normPoleCleared (normChar χ)) 1
  have hf_diff : Differentiable ℂ f := differentiableOn_univ.mp ((Complex.differentiableOn_dslope
    (isOpen_univ.mem_nhds (Set.mem_univ (1 : ℂ)))).mpr
    (differentiable_normPoleCleared (normChar χ)).differentiableOn)
  have hEq : unitaryHeckeLFunction (normChar χ) (normChar_shift hχ) = f :=
    meromorphicContinuation_eq (analyticOnNhd_univ_iff_differentiable.mpr hf_diff).meromorphicNFOn
      fun s hs ↦ by
        have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
        dsimp only [f]
        rw [dslope_of_ne _ hs1, slope_def_field,
          normPoleCleared_one_eq_zero (normChar_shift hχ) (normChar_avg χ) hne, sub_zero,
          normPoleCleared_eq_sub_one_mul_LSeries (normChar_shift hχ) (normChar_avg χ) hs,
          mul_div_cancel_left₀ _ (sub_ne_zero.mpr hs1)]
  rw [unitaryHeckeLFunction_eq_shift_normalized χ hχ, hEq]
  exact hf_diff.comp (differentiable_id.add (differentiable_const _))

/-- Clearing the possible simple pole at `s = 1 - I * heckeAvgImShift χ` produces an entire
function of finite order. -/
theorem exists_entire_finiteOrder_pole_cleared_unitaryHeckeLFunction
    (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ TauCeti.IsFiniteOrder G ∧
      ∀ s : ℂ, s ≠ 1 - Complex.I * (heckeAvgImShift χ : ℂ) →
        G s = (s - (1 - Complex.I * (heckeAvgImShift χ : ℂ))) *
          unitaryHeckeLFunction χ hχ s := by
  refine ⟨fun s ↦ normPoleCleared (normChar χ) (s + Complex.I * (heckeAvgImShift χ : ℂ)),
    (differentiable_normPoleCleared (normChar χ)).comp
      (differentiable_id.add (differentiable_const _)), ?_, fun s hs ↦ ?_⟩
  · rw [show (fun s : ℂ ↦ normPoleCleared (normChar χ) (s + Complex.I * (heckeAvgImShift χ : ℂ))) =
        fun s : ℂ ↦ normPoleCleared (normChar χ) (1 * s + Complex.I * (heckeAvgImShift χ : ℂ)) from
      funext fun _ ↦ by simp]
    exact (orderLE_normPoleCleared (normChar χ)).isFiniteOrder.comp_mul_add _ _
  · have hs' : s + Complex.I * (heckeAvgImShift χ : ℂ) ≠ 1 := fun h ↦ hs (by linear_combination h)
    rw [unitaryHeckeLFunction_eq_shift_normalized χ hχ]; dsimp only
    rw [unitaryHeckeLFunction_eq_div_normPoleCleared (normChar_shift hχ) (normChar_avg χ) hs',
      show s - (1 - Complex.I * (heckeAvgImShift χ : ℂ)) =
        (s + Complex.I * (heckeAvgImShift χ : ℂ)) - 1 by ring,
      mul_div_cancel₀ _ (sub_ne_zero.mpr hs')]

/-! ### 2. Dual unfolding and sharp left-half-plane polynomial bound -/

private theorem finiteCondLatticeWeight_unit_smul_eq
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (havg : heckeAvgImShift χ = 0)
    (J : (Ideal (𝓞 K))⁰) (u : (𝓞 K)ˣ) (x : idealLattice K (FractionalIdeal.mk0 K J)) :
    archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
        (mixedEmbedding K (u : K)) *
      finiteCondLatticeWeight χ J ((u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J)) x) =
      finiteCondLatticeWeight χ J x := by
  have hx := idealLatticePreimage_spec J x; set a := idealLatticePreimage J x
  have hcompat := finiteCondLatticeWeight_unit_compat hχ havg J u x
  have hux : ((u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) x :
      idealLattice K (FractionalIdeal.mk0 K J)) : mixedSpace K) =
      mixedEmbedding K (((u : 𝓞 K) * a : 𝓞 K) : K) := by
    rw [Units.unitSMulIdealLatticeEquiv_apply, ← hx.2, mixedEmbedding.unitSMul_smul, ← map_mul]
    simp
  rcases eq_or_ne a 0 with ha0 | ha0
  · rw [finiteCondLatticeWeight_eq χ J _ (a := 0) (by simpa [ha0] using hux.symm),
      finiteCondLatticeWeight_eq χ J x (a := 0) (by simpa [ha0] using hx.2)]
    by_cases htop : χ.finiteConductor = ⊤
    · simp only [finiteCondWeightRing_eq_one_of_finiteConductor_eq_top htop, mul_one]
      have h1_mem : (1 : mixedSpace K) ∈
          idealLattice K (FractionalIdeal.mk0 K (1 : (Ideal (𝓞 K))⁰)) :=
        (mem_idealLattice K _).mpr ⟨1, (FractionalIdeal.mem_coeIdeal _).mpr
          ⟨1, by rw [Submonoid.coe_one, Ideal.one_eq_top]; exact Submodule.mem_top, map_one _⟩,
          map_one _⟩
      let x₁ : idealLattice K (FractionalIdeal.mk0 K (1 : (Ideal (𝓞 K))⁰)) := ⟨1, h1_mem⟩
      have hcompat1 := finiteCondLatticeWeight_unit_compat hχ havg 1 u x₁
      have hu1 : ((u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K (1 : (Ideal (𝓞 K))⁰)) x₁ :
          idealLattice K (FractionalIdeal.mk0 K (1 : (Ideal (𝓞 K))⁰))) : mixedSpace K) =
          mixedEmbedding K ((u : 𝓞 K) : K) := by
        rw [Units.unitSMulIdealLatticeEquiv_apply]
        change u • (1 : mixedSpace K) = mixedEmbedding K ((u : 𝓞 K) : K)
        rw [mixedEmbedding.unitSMul_smul, mul_one]
      have hw_u : finiteCondLatticeWeight χ 1
          (u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K (1 : (Ideal (𝓞 K))⁰)) x₁) = 1 := by
        rw [finiteCondLatticeWeight_eq χ 1 _ hu1.symm,
          finiteCondWeightRing_eq_one_of_finiteConductor_eq_top htop]
      have hw_1 : finiteCondLatticeWeight χ 1 x₁ = 1 := by
        rw [finiteCondLatticeWeight_eq χ 1 x₁ (a := (1 : 𝓞 K)) (by simp [x₁]),
          finiteCondWeightRing_eq_one_of_finiteConductor_eq_top htop]
      have harch_1 : archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ) 1 = 1 := by
        simp [archChar_def, harmonicPoly_def]
      have hu_smul : u • (x₁ : mixedSpace K) = mixedEmbedding K (u : K) := by
        change u • (1 : mixedSpace K) = mixedEmbedding K (u : K)
        rw [mixedEmbedding.unitSMul_smul, mul_one]
      rw [hw_u, hw_1, hu_smul, show (x₁ : mixedSpace K) = 1 from rfl, harch_1, one_mul, one_mul]
        at hcompat1
      exact hcompat1
    · obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal χ.finiteConductor htop
      let v : HeightOneSpectrum (𝓞 K) :=
        ⟨𝔪, h𝔪.isPrime, fun hb ↦ χ.finiteConductor_ne_bot (le_bot_iff.mp (hb ▸ hle))⟩
      rw [finiteCondWeightRing_apply_of_not_coprime χ fun h ↦ h v
        ((mem_support_finiteConductorModulus_iff χ v).mpr (Ideal.dvd_iff_le.mpr hle))
        v.asIdeal.zero_mem, mul_zero]
  · have hne : mixedEmbedding.norm (x : mixedSpace K) ≠ 0 := by
      rw [← hx.2, mixedEmbedding.norm_eq_norm]
      exact Rat.cast_ne_zero.mpr (abs_ne_zero.mpr
        (Algebra.norm_ne_zero_iff.mpr (by exact_mod_cast ha0)))
    have hc0 : archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
        (x : mixedSpace K) ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_archChar _ _ _ hne]; exact one_ne_zero
    rw [mixedEmbedding.unitSMul_smul, archChar_mul] at hcompat
    exact mul_right_cancel₀ hc0 (by linear_combination hcompat)

private theorem dual_cosetWeight_unit_compat
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (havg : heckeAvgImShift χ = 0)
    (c : ClassGroup (𝓞 K)) (α : Kˣ) (J_dual : (Ideal (𝓞 K))⁰)
    (hI_eq : FractionalIdeal.dual ℤ ℚ
        (FractionalIdeal.mk0 K (normClassRep χ c * normCondIdeal χ) :
          FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ ((α⁻¹ : Kˣ) : K) *
        (FractionalIdeal.mk0 K J_dual : FractionalIdeal (𝓞 K)⁰ K))
    (u : (𝓞 K)ˣ) (x' : idealLattice K (FractionalIdeal.mk0 K J_dual)) :
    normCosetDualWeight χ c
        (traceToEuclidean K (mixedEmbedding K ((α⁻¹ : Kˣ) : K) *
          ((u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J_dual) x' :
            idealLattice K (FractionalIdeal.mk0 K J_dual)) : mixedSpace K))) *
      archChar (heckeRealParity χ) (-heckeComplexFreq χ) (-heckeImagExp χ)
        (u • (x' : mixedSpace K)) =
    normCosetDualWeight χ c
        (traceToEuclidean K (mixedEmbedding K ((α⁻¹ : Kˣ) : K) * x'.val)) *
      archChar (heckeRealParity χ) (-heckeComplexFreq χ) (-heckeImagExp χ) x'.val := by
  set p := heckeRealParity χ; set m := heckeComplexFreq χ; set v := heckeImagExp χ
  set c_dual := normCosetDualWeight χ c
  set a_inv_emb := mixedEmbedding K ((α⁻¹ : Kˣ) : K)
  set Q := normClassM χ c ⧸ (normClassL χ c).comap (normClassM χ c).subtype
  obtain ⟨b, hbJ, hbx⟩ := (mem_idealLattice K (FractionalIdeal.mk0 K J_dual)).mp x'.property
  set y_K : K := ((α⁻¹ : Kˣ) : K) * b
  have hy_dual : y_K ∈ FractionalIdeal.dual ℤ ℚ
      (FractionalIdeal.mk0 K (normClassRep χ c * normCondIdeal χ) :
        FractionalIdeal (𝓞 K)⁰ K) := by
    rw [hI_eq, FractionalIdeal.mem_singleton_mul]; exact ⟨b, hbJ, rfl⟩
  have hxy : a_inv_emb * x'.val = mixedEmbedding K y_K := by rw [← hbx, ← map_mul]
  have huxy : a_inv_emb * ((u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J_dual) x' :
      idealLattice K (FractionalIdeal.mk0 K J_dual)) : mixedSpace K) =
      mixedEmbedding K (((u : 𝓞 K) : K) * y_K) := by
    rw [Units.unitSMulIdealLatticeEquiv_apply, mixedEmbedding.unitSMul_smul, ← hbx,
      ← map_mul, ← map_mul]; congr 1; ring
  set ξ : mixedSpace K := traceToEuclidean K (a_inv_emb * x'.val)
  have hξ_mem (ℓ : normClassL χ c) : ∃ n : ℤ, mixedInner K ℓ.val ξ = (n : ℝ) := by
    obtain ⟨w, hw, hwx⟩ := (mem_idealLattice K
      (FractionalIdeal.mk0 K (normClassRep χ c * normCondIdeal χ))).mp ℓ.property
    obtain ⟨n, hn⟩ := (FractionalIdeal.mem_dual
      (FractionalIdeal.mk0 K (normClassRep χ c * normCondIdeal χ)).ne_zero).mp hy_dual w hw
    refine ⟨n, ?_⟩
    dsimp only [ξ]; rw [hxy, ← hwx, mixedInner_mixedEmbedding_traceToEuclidean, mul_comm]
    exact_mod_cast (show Algebra.trace ℚ K (y_K * w) = n from by
      simpa [Algebra.traceForm_apply] using hn.symm)
  let F : normClassM χ c → ℂ := fun z ↦ finiteCondLatticeWeight χ (normClassRep χ c) z *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (mixedInner K z.val ξ : ℂ))
  have hF_inv (z₁ z₂ : normClassM χ c)
      (hdiff : z₁ - z₂ ∈ (normClassL χ c).comap (normClassM χ c).subtype) : F z₁ = F z₂ := by
    set ℓ : normClassL χ c := ⟨(z₁ - z₂ : normClassM χ c).val, hdiff⟩
    have hz1 : z₁ = z₂ + ⟨ℓ.val, normClassL_le_M χ c ℓ.property⟩ := Subtype.ext (by simp [ℓ])
    obtain ⟨n, hn⟩ := hξ_mem ℓ
    have hw_eq : finiteCondLatticeWeight χ (normClassRep χ c) z₁ =
        finiteCondLatticeWeight χ (normClassRep χ c) z₂ := by
      conv_lhs => rw [hz1]; exact finiteCondLatticeWeight_add_mem χ (normClassRep χ c) z₂ ℓ
    have hinner : mixedInner K z₁.val ξ = mixedInner K z₂.val ξ + (n : ℝ) := by
      rw [congrArg Subtype.val hz1, Submodule.coe_add, ← mixedInnerBilin_apply, map_add,
        LinearMap.add_apply, mixedInnerBilin_apply, mixedInnerBilin_apply, hn]
    dsimp only [F]
    rw [hw_eq, hinner, Complex.ofReal_add, Complex.ofReal_intCast, mul_add, Complex.exp_add,
      show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
        by ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  let uMap (v' : (𝓞 K)ˣ) := v'.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K (normClassRep χ c))
  have huMap_pres (v' : (𝓞 K)ˣ) (z₁ z₂ : normClassM χ c)
      (h : z₁ - z₂ ∈ (normClassL χ c).comap (normClassM χ c).subtype) :
      uMap v' z₁ - uMap v' z₂ ∈ (normClassL χ c).comap (normClassM χ c).subtype := by
    change ((uMap v' z₁ - uMap v' z₂ : normClassM χ c) : mixedSpace K) ∈ normClassL χ c
    rw [show ((uMap v' z₁ - uMap v' z₂ : normClassM χ c) : mixedSpace K) =
      v' • ((z₁ - z₂ : normClassM χ c) : mixedSpace K) by
      simp only [Submodule.coe_sub, uMap, Units.unitSMulIdealLatticeEquiv_apply,
        mixedEmbedding.unitSMul_smul, mul_sub]]
    have hm := (v'.unitSMulIdealLatticeEquiv
      (FractionalIdeal.mk0 K (normClassRep χ c * normCondIdeal χ))
      ⟨(z₁ - z₂ : normClassM χ c).val, h⟩).property
    rwa [Units.unitSMulIdealLatticeEquiv_apply] at hm
  let qMap (v' : (𝓞 K)ˣ) : Q → Q := Quotient.lift
    (fun z : normClassM χ c ↦ Submodule.Quotient.mk
      (p := (normClassL χ c).comap (normClassM χ c).subtype) (uMap v' z))
    fun z₁ z₂ h ↦ (Submodule.Quotient.eq _).mpr
      (huMap_pres v' z₁ z₂ ((Submodule.Quotient.eq _).mp (Quotient.sound h)))
  let e_u : Q ≃ Q :=
    { toFun := qMap u, invFun := qMap u⁻¹,
      left_inv := fun q ↦ Quotient.inductionOn q fun z ↦
        congrArg Submodule.Quotient.mk (Subtype.ext <| by
          simp only [uMap, Units.unitSMulIdealLatticeEquiv_apply, mixedEmbedding.unitSMul_smul]
          rw [← mul_assoc, ← map_mul, show ((u⁻¹ : (𝓞 K)ˣ) : K) * (u : K) = 1 by
            exact_mod_cast u.inv_mul, map_one, one_mul]),
      right_inv := fun q ↦ Quotient.inductionOn q fun z ↦
        congrArg Submodule.Quotient.mk (Subtype.ext <| by
          simp only [uMap, Units.unitSMulIdealLatticeEquiv_apply, mixedEmbedding.unitSMul_smul]
          rw [← mul_assoc, ← map_mul, show ((u : 𝓞 K) : K) * ((u⁻¹ : (𝓞 K)ˣ) : K) = 1 by
            exact_mod_cast u.mul_inv, map_one, one_mul]) }
  have hterm_q (q : Q) : finiteCondLatticeWeight χ (normClassRep χ c) q.out *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (mixedInner K (q.out : mixedSpace K)
          (traceToEuclidean K (mixedEmbedding K (((u : 𝓞 K) : K) * y_K))) : ℂ)) =
      archChar p m v (mixedEmbedding K (u : K)) * F (e_u q).out := by
    have haq := idealLatticePreimage_spec (normClassRep χ c) q.out
    have hinner_u : mixedInner K (q.out : mixedSpace K)
          (traceToEuclidean K (mixedEmbedding K (((u : 𝓞 K) : K) * y_K))) =
        mixedInner K ((uMap u q.out : normClassM χ c) : mixedSpace K) ξ := by
      have huqv : ((uMap u q.out : normClassM χ c) : mixedSpace K) = mixedEmbedding K
          (((u : 𝓞 K) : K) * (idealLatticePreimage (normClassRep χ c) q.out : K)) := by
        simp only [uMap, Units.unitSMulIdealLatticeEquiv_apply, ← haq.2,
          mixedEmbedding.unitSMul_smul, ← map_mul]
      rw [show ξ = traceToEuclidean K (mixedEmbedding K y_K) from congrArg (traceToEuclidean K) hxy,
        huqv, ← haq.2, mixedInner_mixedEmbedding_traceToEuclidean,
        mixedInner_mixedEmbedding_traceToEuclidean]
      congr 2; ring
    have hF_eq : F (uMap u q.out) = F (e_u q).out := hF_inv _ _ <| by
      rw [← Submodule.Quotient.eq]
      change e_u (Submodule.Quotient.mk q.out) = Submodule.Quotient.mk (e_u q).out
      rw [Submodule.Quotient.mk_out, Submodule.Quotient.mk_out]
    rw [hinner_u, ← finiteCondLatticeWeight_unit_smul_eq hχ havg (normClassRep χ c) u q.out,
      mul_assoc]
    exact congrArg (archChar p m v (mixedEmbedding K (u : K)) * ·) hF_eq
  have hcoset (η : mixedSpace K) :
      c_dual η = ∑ q : Q, finiteCondLatticeWeight χ (normClassRep χ c) q.out *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (mixedInner K (q.out : mixedSpace K) η : ℂ)) :=
    rfl
  have hcJ_rel : c_dual (traceToEuclidean K (a_inv_emb *
        ((u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J_dual) x' :
          idealLattice K (FractionalIdeal.mk0 K J_dual)) : mixedSpace K))) =
      archChar p m v (mixedEmbedding K (u : K)) * c_dual ξ := by
    rw [huxy, hcoset, hcoset]
    simp_rw [hterm_q]; rw [← Finset.mul_sum]
    exact congrArg _ (Fintype.sum_equiv e_u (fun q ↦ F (e_u q).out) (fun q ↦ F q.out) fun _ ↦ rfl)
  rw [hcJ_rel, mixedEmbedding.unitSMul_smul, archChar_mul]
  have hne_u : mixedEmbedding.norm (mixedEmbedding K (u : K)) ≠ 0 := by
    rw [mixedEmbedding.norm_unit]; exact one_ne_zero
  linear_combination (c_dual ξ * archChar p (-m)
      (-v) x'.val) * archChar_mul_archChar_neg p m v hne_u

private theorem exists_dual_mellin_bound_normClassFEPair
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (havg : heckeAvgImShift χ = 0)
    (c : ClassGroup (𝓞 K)) {σ₁ σ₂ : ℝ} (hσ₂ : σ₂ < 0) :
    ∃ C_c > 0, ∀ s : ℂ, s.re ∈ Set.Icc σ₁ σ₂ → ‖(normClassFEPair χ c).Λ (s / 2)‖ ≤
      C_c * ‖heckeGammaFactor (heckeRealParity χ) (-heckeComplexFreq χ) (-heckeImagExp χ)
        (1 - s)‖ := by
  set p := heckeRealParity χ; set m := heckeComplexFreq χ; set v := heckeImagExp χ
  set D := unitFundamentalDomain K
  have hD := isUnitFundamentalDomain_unitFundamentalDomain (K := K)
  have hv_sum := sum_mult_heckeImagExp_eq_zero χ
  have hnegv_sum : ∑ w : InfinitePlace K, (mult w : ℝ) * (-v) w = 0 := by
    simpa only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] using hv_sum
  set I_L := FractionalIdeal.mk0 K (normClassRep χ c * normCondIdeal χ)
  set I_dual : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
    Units.mk0 (FractionalIdeal.dual ℤ ℚ (I_L : FractionalIdeal (𝓞 K)⁰ K))
      (FractionalIdeal.dual_ne_zero ℤ ℚ I_L.ne_zero)
  obtain ⟨a_den, aI, ha_ne, hI_eq⟩ :=
    FractionalIdeal.exists_eq_spanSingleton_mul (I_dual : FractionalIdeal (𝓞 K)⁰ K)
  set J_dual : (Ideal (𝓞 K))⁰ := ⟨aI, mem_nonZeroDivisors_of_ne_zero fun hbot ↦
    I_dual.ne_zero (by rw [hI_eq, hbot, Submodule.zero_eq_bot, FractionalIdeal.coeIdeal_bot,
      mul_zero])⟩
  set α : Kˣ := Units.mk0 (algebraMap (𝓞 K) K a_den) (mt IsFractionRing.to_map_eq_zero_iff.mp ha_ne)
  have hI_eq' : (I_dual : FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.spanSingleton (𝓞 K)⁰
      ((α⁻¹ : Kˣ) : K) * (FractionalIdeal.mk0 K J_dual : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [hI_eq, Units.val_inv_eq_inv_val]; rfl
  let Q := normClassM χ c ⧸ (normClassL χ c).comap (normClassM χ c).subtype
  let c_dual := normCosetDualWeight χ c
  obtain ⟨hker_eq, hconst_eq⟩ := dual_idealLattice_scaling p m v hv_sum (normClassL χ c)
    (I_L := I_L) (I_dual := I_dual) rfl rfl α J_dual hI_eq' c_dual
  set a_inv_emb := mixedEmbedding K ((α⁻¹ : Kˣ) : K)
  set M_dual := idealLattice K (FractionalIdeal.mk0 K J_dual)
  set lamVec : realSpace K := fun w ↦ (mult w : ℝ) ^ 2 * normAtPlace w a_inv_emb ^ 2
  have hlam_pos (w : InfinitePlace K) : 0 < lamVec w :=
    mul_pos (pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mult_ne_zero (w := w)))) 2)
      (sq_pos_of_pos (by
        rw [normAtPlace_apply]; exact InfinitePlace.pos_iff.mpr (Units.ne_zero α⁻¹)))
  set rLam : ℝ := archNorm lamVec; have hrLam : 0 < rLam := archNorm_pos hlam_pos
  set D_dual : Set (realSpace K) := (surfacePart lamVec * ·) '' D⁻¹
  have hD_dual : IsUnitFundamentalDomain K D_dual :=
    hD.inv.mul (surfacePart_mem_normOneSurface hlam_pos)
  set C_dual : ℂ := (archWeight p (-m) (-v) lamVec)⁻¹ *
    ((∏ w : InfinitePlace K, (mult w : ℂ) ^ harmonicPlaceDeg p m w) * harmonicPoly p (-m) a_inv_emb)
  let c_J : M_dual → ℂ := fun x' ↦ c_dual (traceToEuclidean K (a_inv_emb * x'.val))
  set B_c : ℝ := ∑ q : Q, ‖finiteCondLatticeWeight χ (normClassRep χ c) q.out‖
  have hB0 : 0 ≤ B_c := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hcJ_bdd (x' : M_dual) : ‖c_J x'‖ ≤ B_c :=
    norm_normCosetDualWeight_le χ c _
  have hcJ_unit (u : (𝓞 K)ˣ) (x' : M_dual) :
      c_J (u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J_dual) x') *
        archChar p (-m) (-v) (u • (x' : mixedSpace K)) = c_J x' * archChar p (-m) (-v) x'.val :=
    dual_cosetWeight_unit_compat hχ havg c α J_dual hI_eq' u x'
  have hsum_dual : Summable fun a : idealSet K J_dual ↦
      (mixedEmbedding.norm a.val : ℝ) ^ (-(1 - σ₂)) :=
    ((hasSum_norm_cpow_idealSet J_dual (s := ((1 - σ₂ : ℝ) : ℂ))
      (by simp; linarith)).summable.norm).congr fun a ↦ by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos
            (fundamentalCone.norm_pos_of_mem a.property.1)]; simp
  set M_ser : ℝ := ∑' a : idealSet K J_dual, (mixedEmbedding.norm a.val : ℝ) ^ (-(1 - σ₂))
  set K_pre : ℂ := normClassDualScale χ c * C_dual
  set R_pow : ℝ := max (rLam ^ (-(1 - σ₁) / 2)) (rLam ^ (-(1 - σ₂) / 2))
  have hR_nonneg : 0 ≤ R_pow :=
    le_max_of_le_left (Real.rpow_nonneg hrLam.le _)
  have hM_nonneg : 0 ≤ M_ser := tsum_nonneg fun a ↦
    Real.rpow_nonneg (fundamentalCone.norm_pos_of_mem a.property.1).le _
  refine ⟨‖K_pre‖ * R_pow * (B_c * M_ser) + 1, by positivity, fun s hs ↦ ?_⟩
  have h1s_gt1 : 1 < (1 - s).re := by simp only [sub_re, one_re]; linarith [hs.2]
  have hfeq : (normClassFEPair χ c).Λ (s / 2) = (normClassFEPair χ c).symm.Λ ((1 - s) / 2) := by
    have h := (normClassFEPair χ c).functional_equation ((1 - s) / 2)
    rw [normClassFEPair_k, normClassFEPair_ε, one_smul,
      show ((1 / 2 : ℝ) : ℂ) - (1 - s) / 2 = s / 2 by push_cast; ring] at h
    exact h
  have hhalf : (normClassFEPair χ c).symm.k < ((1 - s) / 2).re := by
    change (normClassFEPair χ c).k < ((1 - s) / 2).re
    rw [normClassFEPair_k, Complex.div_ofNat_re]; linarith
  have hm_trans : (normClassFEPair χ c).symm.Λ ((1 - s) / 2) =
      K_pre * (rLam : ℂ) ^ (-((1 - s) / 2)) *
        mellin (fun u ↦ weightedMellinKernel p (-m) (-v) D_dual M_dual c_J u -
          weightedMellinConst p (-m) (-v) D_dual M_dual c_J) ((1 - s) / 2) := by
    rw [← ((normClassFEPair χ c).symm.hasMellin hhalf).2]
    have hcongr : mellin (fun u ↦ (normClassFEPair χ c).symm.f u - (normClassFEPair χ c).symm.f₀)
          ((1 - s) / 2) = mellin (fun u ↦ K_pre * (weightedMellinKernel p (-m) (-v) D_dual M_dual
            c_J (rLam * u) - weightedMellinConst p (-m) (-v) D_dual M_dual c_J)) ((1 - s) / 2) := by
      rw [mellin, mellin]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ congrArg _ ?_
      change (normClassFEPair χ c).g u - (normClassFEPair χ c).g₀ = _
      rw [normClassFEPair_g, normClassFEPair_g₀_eq_mul]
      dsimp only
      rw [← mul_sub, hker_eq u hu, hconst_eq, ← mul_sub]
      dsimp only [K_pre]; ring
    rw [hcongr]
    have h1 := mellin_const_smul (fun u ↦ weightedMellinKernel p (-m) (-v) D_dual M_dual c_J
      (rLam * u) - weightedMellinConst p (-m) (-v) D_dual M_dual c_J) ((1 - s) / 2) K_pre
    have h2 := mellin_comp_mul_left (fun u ↦ weightedMellinKernel p (-m) (-v) D_dual M_dual c_J u -
      weightedMellinConst p (-m) (-v) D_dual M_dual c_J) ((1 - s) / 2) hrLam
    simp only [smul_eq_mul] at h1 h2; rw [h1, h2]; dsimp only [K_pre]; ring
  rw [hfeq, hm_trans, mellin_weightedMellinKernel_sub_const p (-m) (-v) hnegv_sum hD_dual J_dual
    hB0 hcJ_bdd hcJ_unit h1s_gt1]
  have hr_norm : ‖(rLam : ℂ) ^ (-((1 - s) / 2))‖ ≤ R_pow := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hrLam,
      show (-((1 - s) / 2)).re = -(1 - s.re) / 2 by simp [Complex.div_ofNat_re]; ring]
    rcases le_total 1 rLam with hr1 | hr1
    · exact (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith [hs.2])).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge hrLam hr1
        (by linarith [hs.1])).trans (le_max_left _ _)
  have hser_norm : ‖∑' a : idealSet K J_dual, c_J ⟨a.val, a.property.2⟩ * archChar p (-m)
      (-v) a.val *
        (mixedEmbedding.norm a.val : ℂ) ^ (-(1 - s))‖ ≤ B_c * M_ser := by
    have hterm_le (a : idealSet K J_dual) : ‖c_J ⟨a.val, a.property.2⟩ * archChar p (-m)
        (-v) a.val *
          (mixedEmbedding.norm a.val : ℂ) ^ (-(1 - s))‖ ≤
        B_c * (mixedEmbedding.norm a.val : ℝ) ^ (-(1 - σ₂)) := by
      have ha_pos := fundamentalCone.norm_pos_of_mem a.property.1
      have ha_ge1 : 1 ≤ mixedEmbedding.norm a.val := by
        rw [← intNorm_idealSetEquiv_apply a] at ha_pos ⊢
        exact_mod_cast Nat.cast_pos.mp ha_pos
      rw [norm_mul, norm_mul, norm_archChar p (-m) (-v) ha_pos.ne', mul_one,
        Complex.norm_cpow_eq_rpow_re_of_pos ha_pos, show (-(1 - s)).re = -(1 - s.re) by simp]
      exact mul_le_mul (hcJ_bdd ⟨a.val, a.property.2⟩)
        (Real.rpow_le_rpow_of_exponent_le ha_ge1 (by linarith [hs.2]))
        (Real.rpow_nonneg ha_pos.le _) hB0
    have hsum_term := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
      (hsum_dual.mul_left B_c)
    exact (norm_tsum_le_tsum_norm hsum_term).trans
      ((hsum_term.tsum_le_tsum hterm_le (hsum_dual.mul_left B_c)).trans_eq tsum_mul_left)
  have hmul_bd : ‖K_pre‖ * ‖(rLam : ℂ) ^ (-((1 - s) / 2))‖ *
      ‖∑' a : idealSet K J_dual, c_J ⟨a.val, a.property.2⟩ * archChar p (-m) (-v) a.val *
        (mixedEmbedding.norm a.val : ℂ) ^ (-(1 - s))‖ ≤ ‖K_pre‖ * R_pow * (B_c * M_ser) := by gcongr
  calc ‖K_pre * (rLam : ℂ) ^ (-((1 - s) / 2)) * (heckeGammaFactor p (-m) (-v) (1 - s) *
        ∑' a : idealSet K J_dual, c_J ⟨a.val, a.property.2⟩ * archChar p (-m) (-v) a.val *
          (mixedEmbedding.norm a.val : ℂ) ^ (-(1 - s)))‖
      = (‖K_pre‖ * ‖(rLam : ℂ) ^ (-((1 - s) / 2))‖ *
          ‖∑' a : idealSet K J_dual, c_J ⟨a.val, a.property.2⟩ * archChar p (-m) (-v) a.val *
            (mixedEmbedding.norm a.val : ℂ) ^ (-(1 - s))‖) *
        ‖heckeGammaFactor p (-m) (-v) (1 - s)‖ := by simp only [norm_mul]; ring
    _ ≤ (‖K_pre‖ * R_pow * (B_c * M_ser) + 1) * ‖heckeGammaFactor p (-m) (-v) (1 - s)‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

private theorem exists_unitaryHeckeLFunction_left_halfPlane_bound_normalized
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (havg : heckeAvgImShift χ = 0)
    {σ₁ σ₂ : ℝ} (hσ₂ : σ₂ < 0) :
    ∃ C > 0, ∃ T₀ ≥ 1, ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
      ‖unitaryHeckeLFunction χ hχ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * |t| ^ ((Module.finrank ℚ K : ℝ) * (1 / 2 - σ)) := by
  set p := heckeRealParity χ; set m := heckeComplexFreq χ; set v := heckeImagExp χ
  obtain ⟨_, _, c₂, hc₂, T₀, hT₀, hgam⟩ := exists_heckeGammaFactor_ratio_strip_bounds p m v σ₁ σ₂
  choose C_c hC_c hdual using
    fun c : ClassGroup (𝓞 K) ↦ exists_dual_mellin_bound_normClassFEPair hχ havg c (σ₁ := σ₁) hσ₂
  have ht_pos : 0 < (torsionOrder K : ℝ) := by
    rw [torsionOrder]; exact Nat.cast_pos.mpr Nat.card_pos
  set S_const : ℝ := (torsionOrder K : ℝ)⁻¹ * ∑ c : ClassGroup (𝓞 K),
    ‖normClassCoeff χ c‖ * ((Ideal.absNorm (normClassRep χ c : Ideal (𝓞 K)) : ℝ) ^ σ₂) * C_c c
  have hS_nonneg : 0 ≤ S_const := mul_nonneg (inv_nonneg.mpr ht_pos.le)
    (Finset.sum_nonneg fun c _ ↦ mul_nonneg (mul_nonneg (norm_nonneg _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (hC_c c).le)
  refine ⟨(S_const + 1) * c₂, by positivity, T₀, hT₀, fun σ hσ t ht ↦ ?_⟩
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs_re : s.re = σ := by simp [s]
  have hs0 : s ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp [hs_re] at this; linarith [hσ.2]
  have hs1 : s ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; simp [hs_re] at this; linarith [hσ.2]
  have hgam_s := hgam σ hσ t ht
  rw [unitaryHeckeLFunction_eq_div_normPoleCleared hχ havg hs1,
    normPoleCleared_eq_sum_Λ hχ havg hs0 hs1,
    show (s - 1) * (torsionOrder K : ℂ)⁻¹ * invHeckeGammaFactor p m v s *
        (∑ c : ClassGroup (𝓞 K), normClassCoeff χ c *
          ((Ideal.absNorm (normClassRep χ c : Ideal (𝓞 K)) : ℂ) ^ s) *
          (normClassFEPair χ c).Λ (s / 2)) / (s - 1) =
      (torsionOrder K : ℂ)⁻¹ * invHeckeGammaFactor p m v s *
        ∑ c : ClassGroup (𝓞 K), normClassCoeff χ c *
          ((Ideal.absNorm (normClassRep χ c : Ideal (𝓞 K)) : ℂ) ^ s) *
          (normClassFEPair χ c).Λ (s / 2) by field_simp [sub_ne_zero.mpr hs1],
    norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum_le : ‖∑ c : ClassGroup (𝓞 K),
        normClassCoeff χ c * ((Ideal.absNorm (normClassRep χ c : Ideal (𝓞 K)) : ℂ) ^ s) *
          (normClassFEPair χ c).Λ (s / 2)‖ ≤
      (∑ c : ClassGroup (𝓞 K), ‖normClassCoeff χ c‖ *
        ((Ideal.absNorm (normClassRep χ c : Ideal (𝓞 K)) : ℝ) ^ σ₂) * C_c c) *
        ‖heckeGammaFactor p (-m) (-v) (1 - s)‖ := by
    rw [Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
    have hN_pos : 0 < (Ideal.absNorm (normClassRep χ c : Ideal (𝓞 K)) : ℝ) :=
      Nat.cast_pos.mpr (absNorm_pos_nz _)
    rw [norm_mul, norm_mul, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hN_pos, hs_re]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (absNorm_pos_nz _)) hσ.2)
      (norm_nonneg _)) (hdual c s (hs_re ▸ hσ)) (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hN_pos.le _))).trans_eq (by ring)
  have hratio_norm : ‖invHeckeGammaFactor p m v s‖ * ‖heckeGammaFactor p (-m) (-v) (1 - s)‖ =
      ‖heckeGammaFactor p (-m) (-v) (1 - s) / heckeGammaFactor p m v s‖ := by
    rw [invHeckeGammaFactor_def, norm_inv, norm_div, div_eq_inv_mul]
  calc (torsionOrder K : ℝ)⁻¹ * ‖invHeckeGammaFactor p m v s‖ *
        ‖∑ c : ClassGroup (𝓞 K), normClassCoeff χ c *
          ((Ideal.absNorm (normClassRep χ c : Ideal (𝓞 K)) : ℂ) ^ s) *
          (normClassFEPair χ c).Λ (s / 2)‖
      ≤ S_const * ‖heckeGammaFactor p (-m) (-v) (1 - s) / heckeGammaFactor p m v s‖ :=
        (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
          (by rw [← hratio_norm]; dsimp only [S_const]; ring)
    _ ≤ (S_const + 1) * c₂ * |t| ^ ((Module.finrank ℚ K : ℝ) * (1 / 2 - σ)) :=
        (mul_le_mul (show S_const ≤ S_const + 1 by linarith) hgam_s.2.2.2 (norm_nonneg _)
          (by linarith)).trans_eq (by ring)

/-- **Sharp left-half-plane polynomial bound** for every unitary Hecke character `χ`
(`χ.shift = 0`) on any compact vertical strip `σ₁ ≤ Re s ≤ σ₂ < 0`:
`‖L(χ, σ + t * I)‖ ≤ C * |t| ^ ([K : ℚ] * (1 / 2 - σ))` for sufficiently large `|t|`. -/
theorem exists_unitaryHeckeLFunction_left_halfPlane_bound
    (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    {σ₁ σ₂ : ℝ} (hσ₁₂ : σ₁ ≤ σ₂) (hσ₂ : σ₂ < 0) :
    ∃ C > 0, ∃ T₀ ≥ 1, ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
      ‖unitaryHeckeLFunction χ hχ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * |t| ^ ((Module.finrank ℚ K : ℝ) * (1 / 2 - σ)) := by
  set t₀ : ℝ := heckeAvgImShift χ
  obtain ⟨C₀, hC₀, T₁, hT₁, hbd⟩ := exists_unitaryHeckeLFunction_left_halfPlane_bound_normalized
    (normChar_shift hχ) (normChar_avg χ) (σ₁ := σ₁) hσ₂
  set T₀ : ℝ := max (2 * T₁) (2 * |t₀| + 2)
  set M_2 : ℝ := (2 : ℝ) ^ ((Module.finrank ℚ K : ℝ) * (1 / 2 - σ₁))
  have hM2_pos : 0 < M_2 := lt_of_lt_of_le zero_lt_one (Real.one_le_rpow one_le_two
    (mul_nonneg (Nat.cast_nonneg _) (by linarith [hσ₁₂, hσ₂])))
  refine ⟨C₀ * M_2, mul_pos hC₀ hM2_pos, T₀,
    (by linarith : (1 : ℝ) ≤ 2 * T₁).trans (le_max_left _ _), fun σ hσ t ht ↦ ?_⟩
  rw [unitaryHeckeLFunction_eq_shift_normalized χ hχ]; dsimp only
  rw [show ((σ : ℂ) + (t : ℂ) * Complex.I) + Complex.I * (t₀ : ℂ) =
    (σ : ℂ) + ((t + t₀ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  have ht_ge1 : 2 * T₁ ≤ |t| := (le_max_left _ _).trans ht
  have ht0_half : |t₀| ≤ |t| / 2 := by linarith [(le_max_right _ _).trans ht]
  have hlo : T₁ ≤ |t + t₀| := by
    have := abs_sub_abs_le_abs_sub t (-t₀); rw [sub_neg_eq_add, abs_neg] at this; linarith
  have hhi : |t + t₀| ≤ 2 * |t| := (abs_add_le t t₀).trans (by linarith)
  have hexp : 0 ≤ (Module.finrank ℚ K : ℝ) * (1 / 2 - σ) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith [hσ.2])
  have hpow_le : |t + t₀| ^ ((Module.finrank ℚ K : ℝ) * (1 / 2 - σ)) ≤
      M_2 * |t| ^ ((Module.finrank ℚ K : ℝ) * (1 / 2 - σ)) :=
    (Real.rpow_le_rpow (abs_nonneg _) hhi hexp).trans <|
      (Real.mul_rpow zero_le_two (abs_nonneg _)).le.trans <| mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_left (by linarith [hσ.1]) (Nat.cast_nonneg _)))
        (Real.rpow_nonneg (abs_nonneg _) _)
  exact (hbd σ hσ (t + t₀) hlo).trans
    ((mul_le_mul_of_nonneg_left hpow_le hC₀.le).trans_eq (by ring))

/-! ### 3. Vertical-strip polynomial growth via Phragmén–Lindelöf -/

private theorem norm_LSeries_unitary_le_of_two_le_re (w : UnitaryIdealWeight K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, 2 ≤ s.re →
      ‖LSeries (normCoeff K w.toIdealArithmeticFunction) s‖ ≤ M := by
  have hsum1 : LSeriesSummable (normCoeff K (1 : IdealArithmeticFunction K)) 2 :=
    (LSeriesSummable_normCoeff_one_iff K (s := (2 : ℂ))).mpr (by norm_num)
  refine ⟨∑' n : ℕ, ‖LSeries.term (normCoeff K 1) 2 n‖,
    tsum_nonneg fun _ ↦ norm_nonneg _, fun s hs ↦ ?_⟩
  have hterm (n : ℕ) : ‖LSeries.term (normCoeff K w.toIdealArithmeticFunction) s n‖ ≤
      ‖LSeries.term (normCoeff K (1 : IdealArithmeticFunction K)) 2 n‖ := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      simpa using div_le_div₀ (norm_nonneg _)
        (UnitaryIdealWeight.norm_normCoeff_le_norm_normCoeff_one K w n)
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) _)
        (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)) hs)
  have hsum_w := hsum1.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  exact (norm_tsum_le_tsum_norm hsum_w).trans (hsum_w.tsum_le_tsum hterm hsum1.norm)

private theorem hasVerticalStripGrowth_poleCleared
    (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    {F : ℂ → ℂ} (hF_diff : Differentiable ℂ F) (hF_FO : TauCeti.IsFiniteOrder F)
    (hF_eq : ∀ s : ℂ, s ≠ 1 - Complex.I * (heckeAvgImShift χ : ℂ) →
      F s = (s - (1 - Complex.I * (heckeAvgImShift χ : ℂ))) * unitaryHeckeLFunction χ hχ s) :
    TauCeti.HasVerticalStripGrowth F := by
  set t₀ : ℝ := heckeAvgImShift χ; set p₀ : ℂ := 1 - Complex.I * (t₀ : ℂ)
  rw [TauCeti.hasVerticalStripGrowth_iff]; intro a b _
  let σ₂ : ℝ := max b 2; let σ₁ : ℝ := min a (-1)
  have hσ₂_ge2 : 2 ≤ σ₂ := le_max_right b 2
  have hσ₁_le : σ₁ ≤ a ∧ σ₁ ≤ -1 := ⟨min_le_left a (-1), min_le_right a (-1)⟩
  let k : ℕ := ⌈(Module.finrank ℚ K : ℝ) * (1 / 2 - σ₁)⌉₊ + 1
  have hk_ge : (Module.finrank ℚ K : ℝ) * (1 / 2 - σ₁) + 1 ≤ (k : ℝ) := by
    dsimp only [k]; push_cast; linarith [Nat.le_ceil ((Module.finrank ℚ K : ℝ) * (1 / 2 - σ₁))]
  set G : ℂ → ℂ := fun z ↦ F z / (z - ((σ₁ - 1 : ℝ) : ℂ)) ^ k
  have hden1 (z : ℂ) (hz : σ₁ ≤ z.re) : 1 ≤ ‖z - ((σ₁ - 1 : ℝ) : ℂ)‖ :=
    (show 1 ≤ (z - ((σ₁ - 1 : ℝ) : ℂ)).re by simp; linarith).trans
      ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hG_diff : DiffContOnCl ℂ G (Complex.re ⁻¹' Ioo σ₁ σ₂) :=
    DifferentiableOn.diffContOnCl fun z hz ↦ by
      have hzre : σ₁ ≤ z.re := closure_minimal
        (fun _ (h : _ ∈ Complex.re ⁻¹' Ioo σ₁ σ₂) ↦ h.1.le)
        (isClosed_le continuous_const Complex.continuous_re) hz
      exact ((hF_diff z).div ((differentiableAt_id.sub_const _).pow k)
        (pow_ne_zero k fun h0 ↦ by
          have := congrArg Complex.re (sub_eq_zero.mp h0); simp at this; linarith)
        ).differentiableWithinAt
  have hG_exp : ∃ A B : ℝ, G =O[Bornology.cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Ioo σ₁ σ₂)]
      (fun w ↦ Real.exp (B * ‖w‖ ^ A)) := by
    obtain ⟨A, hA⟩ := TauCeti.isFiniteOrder_def.mp hF_FO
    refine ⟨A + 1, 1, (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩).trans
      (by simpa only [one_mul] using (hA.isBigO (by linarith : A < A + 1)).mono inf_le_left)⟩
    filter_upwards [(eventually_mem_principal _).filter_mono inf_le_right] with w hw
    dsimp only [G]; rw [one_mul, norm_div, norm_pow]
    exact div_le_self (norm_nonneg _) (one_le_pow₀ (hden1 w hw.1.le))
  obtain ⟨M_R, hMR0, hMR⟩ := norm_LSeries_unitary_le_of_two_le_re (unitaryHeckeWeight χ hχ)
  set C_R : ℝ := (1 + ‖((σ₁ - 1 : ℝ) : ℂ) - p₀‖) * (M_R + 1)
  have hG_right_bd (w : ℂ) (hw : w.re = σ₂) : ‖G w‖ ≤ C_R := by
    have hwp : w ≠ p₀ := fun h ↦ by have := congrArg Complex.re h; simp [hw, p₀] at this; linarith
    have hnum : ‖w - p₀‖ ≤ (1 + ‖((σ₁ - 1 : ℝ) : ℂ) - p₀‖) * ‖w - ((σ₁ - 1 : ℝ) : ℂ)‖ := by
      have h1 : ‖w - p₀‖ ≤ ‖w - ((σ₁ - 1 : ℝ) : ℂ)‖ + ‖((σ₁ - 1 : ℝ) : ℂ) - p₀‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le (w - ((σ₁ - 1 : ℝ) : ℂ)) (((σ₁ - 1 : ℝ) : ℂ) - p₀)
      nlinarith [norm_nonneg (((σ₁ - 1 : ℝ) : ℂ) - p₀), hden1 w (by linarith)]
    have hLw : ‖unitaryHeckeLFunction χ hχ w‖ ≤ M_R := by
      rw [unitaryHeckeLFunction_eq_LSeries χ hχ (by linarith)]; exact hMR w (by linarith)
    dsimp only [G]
    rw [hF_eq w hwp, norm_div, norm_mul, norm_pow,
      div_le_iff₀ (pow_pos (by linarith [hden1 w (by linarith)]) k)]
    have hmul : ‖w - p₀‖ * ‖unitaryHeckeLFunction χ hχ w‖ ≤ C_R * ‖w - ((σ₁ - 1 : ℝ) : ℂ)‖ := by
      refine (mul_le_mul hnum (hLw.trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _)
        (mul_nonneg (by positivity) (norm_nonneg _))).trans_eq ?_
      dsimp only [C_R]; ring
    have hpow1 : ‖w - ((σ₁ - 1 : ℝ) : ℂ)‖ ^ 1 ≤ ‖w - ((σ₁ - 1 : ℝ) : ℂ)‖ ^ k :=
      pow_le_pow_right₀ (hden1 w (by linarith)) (Nat.le_add_left 1 _)
    rw [pow_one] at hpow1
    exact hmul.trans (mul_le_mul_of_nonneg_left hpow1 (by dsimp only [C_R]; positivity))
  obtain ⟨C_L0, hCL0, T_L, hTL, hL_bd⟩ :=
    exists_unitaryHeckeLFunction_left_halfPlane_bound χ hχ (le_refl σ₁) (by linarith [hσ₁_le.2])
  have hG_cont : Continuous fun t : ℝ ↦ ‖G ((σ₁ : ℂ) + (t : ℂ) * Complex.I)‖ :=
    Continuous.norm <| (hF_diff.continuous.comp (by fun_prop)).div
      (((continuous_const.add (continuous_ofReal.mul continuous_const)).sub
        continuous_const).pow k) fun t ↦ pow_ne_zero k fun h0 ↦ by
          have := congrArg Complex.re (sub_eq_zero.mp h0); simp at this; linarith
  obtain ⟨C_cpt, hC_cpt⟩ :=
    (isCompact_Icc (a := -T_L) (b := T_L)).bddAbove_image hG_cont.continuousOn
  set C_tail : ℝ := (|σ₁ - 1| + |t₀| + 1) * C_L0 + 1; set C_L : ℝ := max C_cpt 0 + C_tail
  have hG_left_bd (w : ℂ) (hw : w.re = σ₁) : ‖G w‖ ≤ C_L := by
    have hw_eq : w = (σ₁ : ℂ) + (w.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hw]
    by_cases hwt : |w.im| ≤ T_L
    · have h1 : ‖G w‖ ≤ C_cpt := hw_eq ▸ hC_cpt ⟨w.im, abs_le.mp hwt, rfl⟩
      have : 0 < C_tail := by dsimp only [C_tail]; positivity
      dsimp only [C_L]; linarith [le_max_left C_cpt 0]
    · push Not at hwt
      have hwp : w ≠ p₀ := fun h ↦ by have := congrArg Complex.re h; simp [hw, p₀] at this; linarith
      have him1 : 1 ≤ |w.im| := hTL.trans hwt.le
      have hLw : ‖unitaryHeckeLFunction χ hχ w‖ ≤
          C_L0 * |w.im| ^ ((Module.finrank ℚ K : ℝ) * (1 / 2 - σ₁)) := by
        have h := hL_bd σ₁ (left_mem_Icc.mpr le_rfl) w.im hwt.le; rwa [← hw_eq] at h
      have hw_sub : ‖w - p₀‖ ≤ (|σ₁ - 1| + |t₀| + 1) * |w.im| := by
        have h1 := Complex.norm_le_abs_re_add_abs_im (w - p₀)
        rw [show (w - p₀).re = σ₁ - 1 by simp [hw, p₀],
          show (w - p₀).im = w.im + t₀ by simp [p₀]] at h1
        nlinarith [abs_add_le w.im t₀, abs_nonneg (σ₁ - 1), abs_nonneg t₀]
      have hpow_le : |w.im| ^ ((Module.finrank ℚ K : ℝ) * (1 / 2 - σ₁) + 1) ≤
          ‖w - ((σ₁ - 1 : ℝ) : ℂ)‖ ^ k :=
        (Real.rpow_le_rpow_of_exponent_le him1 hk_ge).trans <|
          (Real.rpow_natCast _ _).le.trans (pow_le_pow_left₀ (abs_nonneg _)
            (by simpa using Complex.abs_im_le_norm (w - ((σ₁ - 1 : ℝ) : ℂ))) k)
      dsimp only [G]
      rw [hF_eq w hwp, norm_div, norm_mul, norm_pow,
        div_le_iff₀ (pow_pos (by linarith [hden1 w hw.ge]) k)]
      have heq_rpow : ((|σ₁ - 1| + |t₀| + 1) * |w.im|) *
            (C_L0 * |w.im| ^ ((Module.finrank ℚ K : ℝ) * (1 / 2 - σ₁))) =
          ((|σ₁ - 1| + |t₀| + 1) * C_L0) *
            |w.im| ^ ((Module.finrank ℚ K : ℝ) * (1 / 2 - σ₁) + 1) := by
        rw [Real.rpow_add (by linarith), Real.rpow_one]; ring
      refine ((mul_le_mul hw_sub hLw (norm_nonneg _) (by positivity)).trans_eq heq_rpow).trans ?_
      exact mul_le_mul (by dsimp only [C_L, C_tail]; linarith [le_max_right C_cpt 0])
        hpow_le (by positivity) (by positivity)
  let C_PL : ℝ := max C_L C_R; let K_den : ℝ := σ₂ - σ₁ + 3
  have hC_PL : 0 < C_PL := lt_max_of_lt_left (by dsimp only [C_L, C_tail]; positivity)
  have hK_den : 0 < K_den := by dsimp only [K_den]; linarith
  refine ⟨C_PL * K_den ^ k, by positivity, k, Nat.cast_nonneg k, 0, le_rfl, fun s hs _ ↦ ?_⟩
  have hs_in : s.re ∈ Icc σ₁ σ₂ := ⟨hσ₁_le.1.trans hs.1, hs.2.trans (le_max_left b 2)⟩
  have hGs := TauCeti.PhragmenLindelof.vertical_strip_of_isBigO_exp_rpow (by linarith : σ₁ < σ₂)
    hG_diff hG_exp (fun w hw ↦ (hG_left_bd w hw).trans (le_max_left _ _))
    (fun w hw ↦ (hG_right_bd w hw).trans (le_max_right _ _)) hs_in
  have hden_hi : ‖s - ((σ₁ - 1 : ℝ) : ℂ)‖ ≤ K_den * (1 + |s.im|) := by
    have hre_bd : |(s - ((σ₁ - 1 : ℝ) : ℂ)).re| ≤ σ₂ - σ₁ + 1 := by
      simp only [sub_re, ofReal_re]; exact abs_le.mpr ⟨by linarith [hs_in.1], by linarith [hs_in.2]⟩
    have := Complex.norm_le_abs_re_add_abs_im (s - ((σ₁ - 1 : ℝ) : ℂ))
    simp only [sub_im, ofReal_im, sub_zero] at this; dsimp only [K_den]; nlinarith [abs_nonneg s.im]
  dsimp only [G] at hGs
  rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (by linarith [hden1 s hs_in.1]) k)] at hGs
  exact hGs.trans <| (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hden_hi k)
    hC_PL.le).trans_eq (by rw [mul_pow, Real.rpow_natCast]; ring)

/-- **Vertical-strip polynomial growth** for every unitary Hecke L-function (`χ.shift = 0`),
established by Phragmén–Lindelöf interpolation between the right-half-plane Dirichlet series bound
and the sharp left-half-plane bound. -/
theorem hasVerticalStripGrowth_unitaryHeckeLFunction
    (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    TauCeti.HasVerticalStripGrowth (unitaryHeckeLFunction χ hχ) := by
  set t₀ : ℝ := heckeAvgImShift χ; set p₀ : ℂ := 1 - Complex.I * (t₀ : ℂ)
  obtain ⟨F, hF_diff, hF_FO, hF_eq⟩ :=
    exists_entire_finiteOrder_pole_cleared_unitaryHeckeLFunction χ hχ
  have hF_vsg := hasVerticalStripGrowth_poleCleared χ hχ hF_diff hF_FO hF_eq
  rw [TauCeti.hasVerticalStripGrowth_iff]; intro a b hab
  obtain ⟨C, hC, A, hA, T₀, _, hbd⟩ := TauCeti.hasVerticalStripGrowth_iff.mp hF_vsg a b hab
  refine ⟨C, hC, A, hA, max T₀ (|t₀| + 1), le_max_of_le_right (by positivity), fun s hs ht ↦ ?_⟩
  have hsp_ge1 : 1 ≤ ‖s - p₀‖ := by
    have := abs_sub_abs_le_abs_sub s.im (-t₀); rw [sub_neg_eq_add, abs_neg] at this
    exact (by linarith [(le_max_right T₀ (|t₀| + 1)).trans ht] : (1 : ℝ) ≤ |s.im + t₀|).trans
      ((show (s - p₀).im = s.im + t₀ by simp [p₀]) ▸ Complex.abs_im_le_norm (s - p₀))
  have hs_ne : s ≠ p₀ := fun h ↦ by rw [h, sub_self, norm_zero] at hsp_ge1; linarith
  have hFs := hbd s hs ((le_max_left T₀ (|t₀| + 1)).trans ht)
  rw [hF_eq s hs_ne, norm_mul] at hFs
  exact (le_mul_of_one_le_left (norm_nonneg _) hsp_ge1).trans hFs

end HeckeAnalytic
