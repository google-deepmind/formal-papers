module

public import PaperLib.NumberTheory.LSeries.KlingenSiegel.HeckeFourier
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.FundamentalCone
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.TraceDual

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.RingTheory.FractionalIdeal.Norm

/-!
# Totally Real Ideal Lattices, Cone Bounds, and Dominated Poisson Summation

This module provides the geometry-of-numbers and harmonic-analysis infrastructure on a totally real
number field `K` needed to evaluate the Fourier expansion and convergence of Hecke–Hilbert
Eisenstein series in `PaperLib.NumberTheory.LSeries.KlingenSiegel.HilbertEisenstein`. All results
are proved unconditionally under standard Lean axioms.

## Main declarations

* `PaperLib.KlingenSiegel.realPlaceHom`: the real embedding `K →+* ℝ` attached to an archimedean
  place `w : NumberField.InfinitePlace K` of a totally real number field `K`.
* `PaperLib.KlingenSiegel.exists_pos_forall_ne_zero_exists_unit_mul_ge`: uniform archimedean
  lower bound via unit-cone representatives: there exists `c_K > 0` such that every `x ∈ K \ {0}`
  has a unit `u : (𝓞 K)ˣ` with `c_K * |N(x)| ^ (1 / d) ≤ |(u * x)_w|` for all `w`.
* `PaperLib.KlingenSiegel.tsum_prod_quad_rpow_le_mul_norm`: box-packing bound on the inner lattice
  sum `∑' d : I, ∏ w, ((c_w x + d_w)^2 + (c_w y)^2)^(-m - s)`.
* `PaperLib.KlingenSiegel.exists_summable_bound_ideal_translates`: local uniform translate bound
  over a fractional ideal `I`.
* `PaperLib.KlingenSiegel.finite_and_card_ideal_dvd_le_absNorm`: every nonzero integral ideal `𝔄`
  of `𝓞 K` has finitely many integral ideal divisors, at most `Ideal.absNorm 𝔄`.
* `PaperLib.KlingenSiegel.summable_sum_abs_pow_mul_exp_fractionalIdeal`: exponential lattice
  summability over any nonzero fractional ideal `J`.
* `PaperLib.KlingenSiegel.tsum_ideal_prod_eq_tsum_dual`: dominated Poisson summation for product
  functions on a nonzero fractional ideal `I` of a totally real number field `K`.

## References

* J. Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften, Vol. 322,
  Springer, Berlin, 1999, Chapter I (§5) and Chapter III (§2). ISBN: 978-3-540-65399-8.
  DOI: 10.1007/978-3-662-03983-0.
* E. Hecke, *Vorlesungen über die Theorie der algebraischen Zahlen*, Akademische
  Verlagsgesellschaft, Leipzig, 1923, Chapter VIII.
* Diksha Rani Bansal, Bibekananda Maji, *A Number Field Analogue of Ramanujan's identity for
  $ζ(2m+1)$*, arXiv:2407.03660 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex MeasureTheory Filter Set Real
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open TauCeti.NumberField.mixedEmbedding
open scoped Topology BigOperators nonZeroDivisors FourierTransform RealInnerProductSpace

namespace PaperLib.KlingenSiegel

variable (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyReal K]

/-! ### Real places, embeddings, norm, trace, and trace dual on totally real fields -/

omit [NumberField K] in
theorem isEmpty_complexPlace : IsEmpty {w : InfinitePlace K // w.IsComplex} := by
  refine ⟨fun w ↦ ?_⟩
  exact (not_isReal_iff_isComplex.mpr w.property) (NumberField.IsTotallyReal.isReal w.val)

/-- Coordinate extraction `mixedSpace K → ℝ` at an archimedean place `w` of a totally real field. -/
def mixedRealCoord (w : InfinitePlace K) (x : mixedSpace K) : ℝ :=
  x.1 ⟨w, NumberField.IsTotallyReal.isReal w⟩

/-- The real ring homomorphism `K →+* ℝ` attached to an archimedean place `w` of a totally real
number field `K`. -/
def realPlaceHom (w : InfinitePlace K) : K →+* ℝ :=
  (Pi.evalRingHom (fun _ : {v : InfinitePlace K // v.IsReal} ↦ ℝ)
    ⟨w, NumberField.IsTotallyReal.isReal w⟩).comp ((RingHom.fst _ _).comp (mixedEmbedding K))

omit [NumberField K] in
@[simp]
theorem realPlaceHom_apply (w : InfinitePlace K) (x : K) :
    realPlaceHom K w x = mixedRealCoord K w (mixedEmbedding K x) := by
  rfl

/-- Equivalence between `InfinitePlace K` and `{w : InfinitePlace K // w.IsReal}` on a totally
real field. -/
def infinitePlaceEquivRealSubtype :
    InfinitePlace K ≃ {w : InfinitePlace K // w.IsReal} where
  toFun w := ⟨w, NumberField.IsTotallyReal.isReal w⟩
  invFun w := w.val
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_infinitePlace : Fintype.card (InfinitePlace K) = Module.finrank ℚ K := by
  classical
  have h0 : nrComplexPlaces K = 0 := NumberField.IsTotallyReal.nrComplexPlaces_eq_zero K
  have h1 := card_add_two_mul_card_eq_rank K
  have h2 : nrRealPlaces K = Fintype.card {w : InfinitePlace K // w.IsReal} := rfl
  have h3 : nrComplexPlaces K = Fintype.card {w : InfinitePlace K // w.IsComplex} := rfl
  have h4 : Fintype.card (InfinitePlace K) = Fintype.card {w : InfinitePlace K // w.IsReal} :=
    Fintype.card_congr (infinitePlaceEquivRealSubtype K)
  omega

omit [NumberField K] in
theorem normAtPlace_eq_abs_coord (x : mixedSpace K) (w : InfinitePlace K) :
    normAtPlace w x = |mixedRealCoord K w x| :=
  normAtPlace_apply_of_isReal (NumberField.IsTotallyReal.isReal w) x

omit [NumberField K] in
theorem normAtPlace_mixedEmbedding_eq_abs (w : InfinitePlace K) (x : K) :
    normAtPlace w (mixedEmbedding K x) = |realPlaceHom K w x| :=
  normAtPlace_eq_abs_coord K (mixedEmbedding K x) w

theorem prod_abs_realPlaceHom_eq_abs_norm (x : K) :
    ∏ w : InfinitePlace K, |realPlaceHom K w x| = |(Algebra.norm ℚ x : ℝ)| := by
  have h1 := NumberField.mixedEmbedding.norm_eq_norm x
  rw [NumberField.mixedEmbedding.norm_apply] at h1
  have habs : ((|(Algebra.norm ℚ x)| : ℚ) : ℝ) = |(Algebra.norm ℚ x : ℝ)| := by
    push_cast; rfl
  rw [← habs, ← h1]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [NumberField.IsTotallyReal.mult_eq w, pow_one]
  exact (normAtPlace_mixedEmbedding_eq_abs K w x).symm

theorem prod_realPlaceHom_eq_norm (x : K) :
    ∏ w : InfinitePlace K, realPlaceHom K w x = (Algebra.norm ℚ x : ℝ) := by
  have hcomplex : ∀ φ : K →+* ℂ,
      Complex.ofRealHom.comp (realPlaceHom K (InfinitePlace.mk φ)) = φ := by
    intro φ
    ext a
    simp only [RingHom.comp_apply, Complex.ofRealHom_eq_coe, realPlaceHom_apply, mixedRealCoord,
      mixedEmbedding_apply_isReal]
    have hreal : ComplexEmbedding.IsReal φ :=
      NumberField.IsTotallyReal.complexEmbedding_isReal φ
    have hmk : (InfinitePlace.mk φ).embedding = φ := by
      rcases InfinitePlace.embedding_mk_eq φ with h | h
      · exact h
      · rw [h]
        exact hreal
    have hre := embedding_of_isReal_apply
      (NumberField.IsTotallyReal.isReal (InfinitePlace.mk φ)) a
    rw [hmk] at hre
    exact hre
  have hcard : Fintype.card (K →+* ℂ) = Fintype.card (InfinitePlace K) := by
    rw [card_infinitePlace, NumberField.Embeddings.card K ℂ]
  let e : (K →+* ℂ) ≃ InfinitePlace K := Equiv.ofBijective InfinitePlace.mk
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun φ₁ φ₂ h ↦ by
      have h1 := hcomplex φ₁
      have h2 := hcomplex φ₂
      rw [h] at h1
      exact h1.symm.trans h2, hcard⟩)
  let eAlg : (K →ₐ[ℚ] ℂ) ≃ (K →+* ℂ) :=
    { toFun := AlgHom.toRingHom
      invFun := RingHom.toRatAlgHom
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hnorm : ((Algebra.norm ℚ x : ℝ) : ℂ) = ∏ φ : K →+* ℂ, φ x := by
    have hq : ((Algebra.norm ℚ x : ℝ) : ℂ) = algebraMap ℚ ℂ (Algebra.norm ℚ x) := by
      rw [Complex.ofReal_ratCast, eq_ratCast]
    rw [hq, Algebra.norm_eq_prod_embeddings ℚ ℂ x]
    exact Fintype.prod_equiv eAlg _ _ fun _ ↦ rfl
  apply Complex.ofReal_injective
  rw [Complex.ofReal_prod, hnorm]
  refine (Fintype.prod_equiv e _ _ fun φ ↦ ?_).symm
  exact (RingHom.congr_fun (hcomplex φ) x).symm

omit [NumberField K] in
private lemma traceToEuclidean_eq_refl :
    traceToEuclidean K = ContinuousLinearEquiv.refl ℝ (mixedSpace K) := by
  ext x w
  · simp [traceToEuclidean_apply_isReal]
  · exact IsEmpty.elim' (isEmpty_complexPlace K) w

private lemma mixedInner_eq_sum_infinitePlace (x y : mixedSpace K) :
    mixedInner K x y = ∑ w : InfinitePlace K, mixedRealCoord K w x * mixedRealCoord K w y := by
  classical
  have hemp : (Finset.univ : Finset {w : InfinitePlace K // w.IsComplex}) = ∅ := by
    ext w
    exact ⟨fun _ ↦ IsEmpty.elim' (isEmpty_complexPlace K) w,
      fun h ↦ False.elim (Finset.notMem_empty w h)⟩
  rw [mixedInner_def, hemp, Finset.sum_empty, add_zero]
  exact (Fintype.sum_equiv (infinitePlaceEquivRealSubtype K) _ _ fun w ↦ rfl).symm

theorem sum_realPlaceHom_eq_trace (x : K) :
    ∑ w : InfinitePlace K, realPlaceHom K w x = (Algebra.trace ℚ K x : ℝ) := by
  have h := mixedInner_mixedEmbedding_traceToEuclidean x 1
  rw [mul_one, traceToEuclidean_eq_refl, ContinuousLinearEquiv.refl_apply,
    mixedInner_eq_sum_infinitePlace] at h
  rw [← h]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [← realPlaceHom_apply, ← realPlaceHom_apply, map_one, mul_one]

/-- The fractional ideal unit corresponding to the different ideal `differentIdeal ℤ (𝓞 K)`. -/
def differentUnit : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  Units.mk0 (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K)
    ((FractionalIdeal.coeIdeal_ne_zero (K := K)).mpr differentIdeal_ne_bot)

/-- The trace dual unit `(I * 𝔡_K)⁻¹` of a fractional ideal unit `I`. -/
def dualUnit (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  (I * differentUnit K)⁻¹

omit [IsTotallyReal K] in
/-- Definitional equation for the trace dual unit `dualUnit K I = (I * differentUnit K)⁻¹`. -/
theorem dualUnit_eq (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    dualUnit K I = (I * differentUnit K)⁻¹ := by rfl

omit [IsTotallyReal K] in
/-- As a fractional ideal, `dualUnit K I` equals `FractionalIdeal.dual ℤ ℚ I`. -/
theorem coe_dualUnit (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ((dualUnit K I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K) := by
  change ((I * differentUnit K)⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ).val = _
  rw [Units.val_inv_eq_inv_val, Units.val_mul, differentUnit, Units.val_mk0,
    FractionalIdeal.dual_eq_mul_inv ℤ ℚ (I := (I : FractionalIdeal (𝓞 K)⁰ K)),
    coeIdeal_differentIdeal ℤ ℚ K (𝓞 K), mul_inv, inv_inv, mul_comm]

private lemma mixedDual_idealLattice_eq (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    mixedDual K (idealLattice K I) = idealLattice K (dualUnit K I) := by
  have h := TauCeti.NumberField.mixedEmbedding.mixedDual_idealLattice (coe_dualUnit K I)
  rw [traceToEuclidean_eq_refl] at h
  rw [h]
  ext x
  simp

/-! ### Uniform archimedean lower bound via unit-cone representatives -/

private lemma exists_pos_mul_rpow_le_normAtPlace_fundamentalCone :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ fundamentalCone K, ∀ w : InfinitePlace K,
      c * (mixedEmbedding.norm x) ^ ((Module.finrank ℚ K : ℝ)⁻¹) ≤ normAtPlace w x := by
  classical
  let B := (NumberField.Units.basisUnitLattice K).ofZLatticeBasis ℝ
  have hbd : Bornology.IsBounded (ZSpan.fundamentalDomain B) := ZSpan.fundamentalDomain_isBounded B
  obtain ⟨M, hM⟩ := hbd.subset_closedBall 0
  let M' : ℝ := max M 0
  have hM'_nonneg : 0 ≤ M' := le_max_right M 0
  let d : ℝ := (Module.finrank ℚ K : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  refine ⟨Real.exp (-d * M'), Real.exp_pos _, fun x hx w ↦ ?_⟩
  have hnorm_pos : 0 < mixedEmbedding.norm x := fundamentalCone.norm_pos_of_mem hx
  have hw_pos : ∀ v : InfinitePlace K, 0 < normAtPlace v x :=
    fun v ↦ fundamentalCone.normAtPlace_pos_of_mem hx v
  let w₀ : InfinitePlace K := Units.dirichletUnitTheorem.w₀
  have hlog_bound : ∀ v : {v : InfinitePlace K // v ≠ w₀},
      |Real.log (normAtPlace v.val x) - Real.log (mixedEmbedding.norm x) / d| ≤ M' := by
    intro v
    have hmem : mixedEmbedding.logMap x ∈ Metric.closedBall 0 M := hM hx.1
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hcoord : ‖mixedEmbedding.logMap x v‖ ≤ M := (norm_le_pi_norm _ v).trans hmem
    rw [Real.norm_eq_abs, mixedEmbedding.logMap_apply,
      NumberField.IsTotallyReal.mult_eq v.val, Nat.cast_one, one_mul] at hcoord
    rw [div_eq_mul_inv]
    exact hcoord.trans (le_max_left _ _)
  have hsum_zero : ∑ v : InfinitePlace K,
      (Real.log (normAtPlace v x) - Real.log (mixedEmbedding.norm x) / d) = 0 := by
    have hprod : ∏ v : InfinitePlace K, normAtPlace v x = mixedEmbedding.norm x := by
      rw [mixedEmbedding.norm_apply]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [NumberField.IsTotallyReal.mult_eq v, pow_one]
    have hlog_prod : ∑ v : InfinitePlace K, Real.log (normAtPlace v x) =
        Real.log (mixedEmbedding.norm x) := by
      rw [← Real.log_prod fun v _ ↦ (hw_pos v).ne', hprod]
    have hcard : (Finset.univ : Finset (InfinitePlace K)).card = Module.finrank ℚ K := by
      rw [Finset.card_univ, card_infinitePlace]
    rw [Finset.sum_sub_distrib, hlog_prod, Finset.sum_const, hcard, nsmul_eq_mul]
    field_simp [hd_pos.ne']
    ring
  have hall : ∀ v : InfinitePlace K,
      -d * M' ≤ Real.log (normAtPlace v x) - Real.log (mixedEmbedding.norm x) / d := by
    intro v
    by_cases hv : v = w₀
    · subst hv
      have hsplit : (Real.log (normAtPlace w₀ x) - Real.log (mixedEmbedding.norm x) / d) =
          -∑ u ∈ Finset.univ.erase w₀,
            (Real.log (normAtPlace u x) - Real.log (mixedEmbedding.norm x) / d) := by
        have hadd := Finset.add_sum_erase Finset.univ
          (fun u : InfinitePlace K ↦
            Real.log (normAtPlace u x) - Real.log (mixedEmbedding.norm x) / d)
          (Finset.mem_univ w₀)
        linarith
      rw [hsplit]
      have habs : |∑ u ∈ Finset.univ.erase w₀,
          (Real.log (normAtPlace u x) - Real.log (mixedEmbedding.norm x) / d)| ≤ d * M' := by
        calc
          |∑ u ∈ Finset.univ.erase w₀,
              (Real.log (normAtPlace u x) - Real.log (mixedEmbedding.norm x) / d)|
              ≤ ∑ u ∈ Finset.univ.erase w₀,
                  |Real.log (normAtPlace u x) - Real.log (mixedEmbedding.norm x) / d| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _u ∈ Finset.univ.erase w₀, M' :=
                Finset.sum_le_sum fun u hu ↦ hlog_bound ⟨u, (Finset.mem_erase.mp hu).1⟩
          _ = ((Finset.univ.erase w₀).card : ℝ) * M' := by simp
          _ ≤ d * M' := by
                gcongr
                have hcard :
                    (Finset.univ : Finset (InfinitePlace K)).card = Module.finrank ℚ K := by
                  rw [Finset.card_univ, card_infinitePlace]
                have hle : (Finset.univ.erase w₀).card ≤
                    (Finset.univ : Finset (InfinitePlace K)).card :=
                  Finset.card_le_card (Finset.erase_subset _ _)
                dsimp only [d]
                exact_mod_cast hle.trans_eq hcard
      linarith [(abs_le.mp habs).2]
    · have h1 := (abs_le.mp (hlog_bound ⟨v, hv⟩)).1
      have hd1 : (1 : ℝ) ≤ d := by
        dsimp only [d]
        exact_mod_cast (Nat.succ_le_of_lt Module.finrank_pos : 1 ≤ Module.finrank ℚ K)
      nlinarith
  have hlog_le : Real.log (Real.exp (-d * M') * (mixedEmbedding.norm x) ^ d⁻¹) ≤
      Real.log (normAtPlace w x) := by
    rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hnorm_pos _).ne',
      Real.log_exp, Real.log_rpow hnorm_pos]
    have h := hall w
    rw [div_eq_mul_inv] at h
    linarith
  exact (Real.log_le_log_iff (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hnorm_pos _))
    (hw_pos w)).mp hlog_le

/-- **Uniform archimedean lower bound via unit-cone representatives**: there exists `c_K > 0`
depending only on `K` such that every nonzero `x : K` has a unit `u : (𝓞 K)ˣ` satisfying
`c_K * |N(x)|^(1/d) ≤ |realPlaceHom K w (u * x)|` for all archimedean places `w`. -/
theorem exists_pos_forall_ne_zero_exists_unit_mul_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ x : K, x ≠ 0 →
      ∃ u : (𝓞 K)ˣ, ∀ w : InfinitePlace K,
        c * |(Algebra.norm ℚ x : ℝ)| ^ ((Module.finrank ℚ K : ℝ)⁻¹) ≤
          |realPlaceHom K w ((u.val : K) * x)| := by
  obtain ⟨c, hc, hcone⟩ := exists_pos_mul_rpow_le_normAtPlace_fundamentalCone K
  refine ⟨c, hc, fun x hx ↦ ?_⟩
  have hnorm_ne : mixedEmbedding.norm (mixedEmbedding K x) ≠ 0 := by
    rw [NumberField.mixedEmbedding.norm_eq_norm]
    exact Rat.cast_ne_zero.mpr (abs_ne_zero.mpr ((Algebra.norm_eq_zero_iff (R := ℚ)).not.mpr hx))
  obtain ⟨u, hu⟩ := fundamentalCone.exists_unit_smul_mem hnorm_ne
  refine ⟨u, fun w ↦ ?_⟩
  have hux : u • mixedEmbedding K x = mixedEmbedding K ((u.val : K) * x) := by
    rw [mixedEmbedding.unitSMul_smul, ← map_mul]
  have h1 := hcone (u • mixedEmbedding K x) hu w
  rw [mixedEmbedding.norm_unit_smul, NumberField.mixedEmbedding.norm_eq_norm, hux,
    normAtPlace_mixedEmbedding_eq_abs] at h1
  simpa using h1

/-! ### Measure-preserving identification of `mixedSpace K` with `InfinitePlace K → ℝ` -/

private def mixedToRealPi : mixedSpace K ≃L[ℝ] (InfinitePlace K → ℝ) where
  toFun x w := mixedRealCoord K w x
  invFun y := (fun w ↦ y w.val, fun w ↦ IsEmpty.elim' (isEmpty_complexPlace K) w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    ext w
    · rfl
    · exact IsEmpty.elim' (isEmpty_complexPlace K) w
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun w ↦
    (continuous_apply (⟨w, NumberField.IsTotallyReal.isReal w⟩ :
      {v : InfinitePlace K // v.IsReal})).comp continuous_fst
  continuous_invFun := Continuous.prodMk
    (continuous_pi fun w ↦ continuous_apply w.val)
    (continuous_pi fun w ↦ IsEmpty.elim' (isEmpty_complexPlace K) w)

private lemma measurePreserving_mixedToRealPi
    [DecidablePred (InfinitePlace.IsReal (K := K))]
    [DecidablePred (InfinitePlace.IsComplex (K := K))] :
    MeasurePreserving (mixedToRealPi K) volume volume := by
  have hprob : IsProbabilityMeasure
      (volume : Measure ({w : InfinitePlace K // w.IsComplex} → ℂ)) := by
    constructor
    have hvol : (volume : Measure ({w : InfinitePlace K // w.IsComplex} → ℂ)) Set.univ =
        Measure.pi (fun _ : {w : InfinitePlace K // w.IsComplex} ↦ (volume : Measure ℂ))
          (Set.univ.pi fun _ ↦ Set.univ) := by
      simp [MeasureTheory.volume_pi]
    rw [hvol, Measure.pi_pi]
    have hemp : (Finset.univ : Finset {w : InfinitePlace K // w.IsComplex}) = ∅ := by
      ext w
      exact ⟨fun _ ↦ IsEmpty.elim' (isEmpty_complexPlace K) w,
        fun h ↦ False.elim (Finset.notMem_empty w h)⟩
    simp [hemp]
  have hfst : MeasurePreserving
      (Prod.fst : mixedSpace K → ({w : InfinitePlace K // w.IsReal} → ℝ)) volume volume :=
    @MeasureTheory.measurePreserving_fst _ _ _ _ volume volume hprob
  have hpi : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (infinitePlaceEquivRealSubtype K).symm)
      volume volume :=
    MeasureTheory.volume_measurePreserving_piCongrLeft
      (fun _ : InfinitePlace K ↦ ℝ) (infinitePlaceEquivRealSubtype K).symm
  have heq : (mixedToRealPi K : mixedSpace K → (InfinitePlace K → ℝ)) =
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (infinitePlaceEquivRealSubtype K).symm) ∘
        Prod.fst := by
    ext x w
    rfl
  rw [heq]
  exact hpi.comp hfst

private lemma integral_mixedSpace_prod
    [DecidablePred (InfinitePlace.IsReal (K := K))]
    [DecidablePred (InfinitePlace.IsComplex (K := K))]
    (g : InfinitePlace K → ℝ → ℂ) :
    ∫ x : mixedSpace K, ∏ w : InfinitePlace K, g w (mixedRealCoord K w x) =
      ∏ w : InfinitePlace K, ∫ t : ℝ, g w t := by
  have hmp := measurePreserving_mixedToRealPi K
  have h1 := hmp.integral_comp (mixedToRealPi K).toHomeomorph.measurableEmbedding
    (fun y : InfinitePlace K → ℝ ↦ ∏ w : InfinitePlace K, g w (y w))
  change ∫ x : mixedSpace K, ∏ w : InfinitePlace K, g w ((mixedToRealPi K) x w) = _
  rw [h1]
  exact MeasureTheory.integral_fintype_prod_volume_eq_prod g

private lemma mixedFourier_prod (g : InfinitePlace K → ℝ → ℂ) (m : mixedSpace K) :
    mixedFourier K (fun x : mixedSpace K ↦ ∏ w : InfinitePlace K, g w (mixedRealCoord K w x)) m =
      ∏ w : InfinitePlace K,
        ∫ t : ℝ, g w t * cexp (-(2 * π * I * (mixedRealCoord K w m : ℂ) * (t : ℂ))) := by
  classical
  rw [mixedFourier_apply]
  have hrew : (fun x : mixedSpace K ↦
      𝐞 (-mixedInner K x m) • ∏ w : InfinitePlace K, g w (mixedRealCoord K w x)) =
      fun x : mixedSpace K ↦ ∏ w : InfinitePlace K,
        (g w (mixedRealCoord K w x) *
          cexp (-(2 * π * I * (mixedRealCoord K w m : ℂ) * (mixedRealCoord K w x : ℂ)))) := by
    ext x
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mixedInner_eq_sum_infinitePlace,
      Finset.prod_mul_distrib, mul_comm]
    congr 1
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    ring
  rw [hrew]
  exact integral_mixedSpace_prod K
    (fun w t ↦ g w t * cexp (-(2 * π * I * (mixedRealCoord K w m : ℂ) * (t : ℂ))))

private lemma integrable_mixedSpace_prod
    [DecidablePred (InfinitePlace.IsReal (K := K))]
    [DecidablePred (InfinitePlace.IsComplex (K := K))]
    {g : InfinitePlace K → ℝ → ℂ}
    (hg : ∀ w : InfinitePlace K, Integrable (g w) volume) :
    Integrable
      (fun x : mixedSpace K ↦ ∏ w : InfinitePlace K, g w (mixedRealCoord K w x)) volume := by
  have hmp := measurePreserving_mixedToRealPi K
  have hpi : Integrable
      (fun y : InfinitePlace K → ℝ ↦ ∏ w : InfinitePlace K, g w (y w)) volume := by
    have h := MeasureTheory.Integrable.fintype_prod
      (μ := fun _ : InfinitePlace K ↦ (volume : Measure ℝ)) (f := g) hg
    simpa [MeasureTheory.volume_pi] using h
  exact hmp.integrable_comp_of_integrable hpi

/-! ### Box-packing lattice sum bound -/

private lemma exists_pos_disjoint_boxes (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ ρ : ℝ, 0 < ρ ∧ Pairwise fun d₁ d₂ : ↥(I : FractionalIdeal (𝓞 K)⁰ K) ↦
      Disjoint {y : InfinitePlace K → ℝ | ∀ w, |y w - realPlaceHom K w d₁.val| < ρ}
        {y : InfinitePlace K → ℝ | ∀ w, |y w - realPlaceHom K w d₂.val| < ρ} := by
  classical
  have hdisc : DiscreteTopology (idealLattice K I) := inferInstance
  rw [discreteTopology_iff_isOpen_singleton_zero] at hdisc
  have hnhds : ({(0 : idealLattice K I)} : Set (idealLattice K I)) ∈ 𝓝 0 :=
    hdisc.mem_nhds rfl
  rw [Metric.mem_nhds_iff] at hnhds
  obtain ⟨r, hr, hball⟩ := hnhds
  refine ⟨r / 2, half_pos hr, fun d₁ d₂ hne ↦ Set.disjoint_left.mpr fun y hy1 hy2 ↦ hne ?_⟩
  let z : idealLattice K I :=
    ⟨mixedEmbedding K (d₁.val - d₂.val), (mem_idealLattice K I).mpr
      ⟨d₁.val - d₂.val, Submodule.sub_mem (I : FractionalIdeal
          (𝓞 K)⁰ K).val d₁.property d₂.property, rfl⟩⟩
  have hz_norm : ‖z‖ < r := by
    change ‖mixedEmbedding K (d₁.val - d₂.val)‖ < r
    have hle : ∀ w : InfinitePlace K, normAtPlace w (mixedEmbedding K (d₁.val - d₂.val)) < r := by
      intro w
      rw [normAtPlace_mixedEmbedding_eq_abs, map_sub]
      have h1 := hy1 w
      have h2 := hy2 w
      calc
        |realPlaceHom K w d₁.val - realPlaceHom K w d₂.val|
            = |(realPlaceHom K w d₁.val - y w) + (y w - realPlaceHom K w d₂.val)| := by ring_nf
        _ ≤ |realPlaceHom K w d₁.val - y w| + |y w - realPlaceHom K w d₂.val| := abs_add_le _ _
        _ = |y w - realPlaceHom K w d₁.val| + |y w - realPlaceHom K w d₂.val| := by
            rw [abs_sub_comm]
        _ < r / 2 + r / 2 := add_lt_add h1 h2
        _ = r := add_halves r
    rw [norm_eq_sup'_normAtPlace]
    exact (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun w _ ↦ hle w
  have hz0 : z = 0 := hball (by simpa [Metric.mem_ball, dist_zero_right] using hz_norm)
  have hsub0 : mixedEmbedding K (d₁.val - d₂.val) = 0 := congr_arg Subtype.val hz0
  have h12 : d₁.val - d₂.val = 0 :=
    (map_eq_zero_iff (mixedEmbedding K) (mixedEmbedding_injective K)).mp hsub0
  exact Subtype.ext (sub_eq_zero.mp h12)

private lemma integral_quad_rpow_le {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : 0 ≤ s)
    (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    ∫ t : ℝ, ((a + t) ^ 2 + b ^ 2) ^ (-(m : ℝ) - s) ≤
      π * |b| ^ (1 - 2 * (m : ℝ) - 2 * s) := by
  have hb_pos : 0 < |b| := abs_pos.mpr hb
  have hexp : -(m : ℝ) - s ≤ -1 := by
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    linarith
  have htrans : ∫ t : ℝ, ((a + t) ^ 2 + b ^ 2) ^ (-(m : ℝ) - s) =
      |b| ^ (1 - 2 * (m : ℝ) - 2 * s) * ∫ v : ℝ, (v ^ 2 + 1) ^ (-(m : ℝ) - s) := by
    let g : ℝ → ℝ := fun t ↦ ((a + t) ^ 2 + b ^ 2) ^ (-(m : ℝ) - s)
    have h1 : ∫ t : ℝ, g t = |b| * ∫ v : ℝ, g (b * v + -a) := by
      have ht : ∫ t : ℝ, g t = ∫ u : ℝ, g (u + -a) :=
        (integral_add_right_eq_self g (-a)).symm
      have hm1 := Measure.integral_comp_mul_left (fun u : ℝ ↦ g (u + -a)) b
      rw [abs_inv, smul_eq_mul] at hm1
      rw [ht, hm1, ← mul_assoc, mul_inv_cancel₀ hb_pos.ne', one_mul]
    have hpt : ∀ v : ℝ, g (b * v + -a) =
        |b| ^ (-2 * (m : ℝ) - 2 * s) * (v ^ 2 + 1) ^ (-(m : ℝ) - s) := by
      intro v
      have hq : (a + (b * v + -a)) ^ 2 + b ^ 2 = |b| ^ 2 * (v ^ 2 + 1) := by
        rw [sq_abs]
        ring
      simp only [g, hq]
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast |b| 2,
        ← Real.rpow_mul hb_pos.le]
      congr 2
      ring
    change ∫ t : ℝ, g t = _
    rw [h1]
    simp_rw [hpt]
    rw [integral_const_mul, ← mul_assoc]
    congr 1
    calc
      |b| * |b| ^ (-2 * (m : ℝ) - 2 * s)
          = |b| ^ (1 : ℝ) * |b| ^ (-2 * (m : ℝ) - 2 * s) := by rw [Real.rpow_one]
      _ = |b| ^ (1 + (-2 * (m : ℝ) - 2 * s)) := (Real.rpow_add hb_pos _ _).symm
      _ = |b| ^ (1 - 2 * (m : ℝ) - 2 * s) := by congr 1; ring
  rw [htrans, mul_comm π _]
  gcongr
  have hint_inv : Integrable (fun v : ℝ ↦ (v ^ 2 + 1)⁻¹) volume := by
    simpa [add_comm] using integrable_inv_one_add_sq
  have hle : ∀ v : ℝ, (v ^ 2 + 1) ^ (-(m : ℝ) - s) ≤ (v ^ 2 + 1)⁻¹ := by
    intro v
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg v]) hexp
  have hint : Integrable (fun v : ℝ ↦ (v ^ 2 + 1) ^ (-(m : ℝ) - s)) volume := by
    refine hint_inv.mono' ?_ (Eventually.of_forall fun v ↦ ?_)
    · exact (Continuous.rpow_const (by fun_prop)
        fun v ↦ Or.inl (by positivity)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      exact hle v
  have hpi : ∫ v : ℝ, (v ^ 2 + 1)⁻¹ = π := by
    simpa [add_comm] using integral_univ_inv_one_add_sq
  rw [← hpi]
  exact integral_mono hint hint_inv hle

/-- **Box-packing lattice sum bound**: for fixed `I`, `m ≥ 1`, `s ≥ 0`, `x ∈ ℝ`, `y > 0`, and
uniform lower bound `b₀ > 0`, there is a constant `C > 0` such that whenever `c ∈ K` satisfies
`|c_w| * y ≥ b₀` for all archimedean places `w`, the inner lattice sum over `d ∈ I` is summable
and bounded by `C * |N(c)| ^ (1 - 2m - 2s)`. -/
theorem tsum_prod_quad_rpow_le_mul_norm (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : 0 ≤ s) (x : ℝ) {y : ℝ} (hy : 0 < y)
    {b₀ : ℝ} (hb₀ : 0 < b₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : K, (∀ w : InfinitePlace K, b₀ ≤ |realPlaceHom K w c| * y) →
      Summable (fun d : ↥(I : FractionalIdeal (𝓞 K)⁰ K) ↦ ∏ w : InfinitePlace K,
        ((realPlaceHom K w c * x + realPlaceHom K w d.val) ^ 2 +
          (realPlaceHom K w c * y) ^ 2) ^ (-(m : ℝ) - s)) ∧
      ∑' d : ↥(I : FractionalIdeal (𝓞 K)⁰ K), (∏ w : InfinitePlace K,
        ((realPlaceHom K w c * x + realPlaceHom K w d.val) ^ 2 +
          (realPlaceHom K w c * y) ^ 2) ^ (-(m : ℝ) - s)) ≤
        C * |(Algebra.norm ℚ c : ℝ)| ^ (1 - 2 * (m : ℝ) - 2 * s) := by
  classical
  obtain ⟨ρ, hρ, hdisj⟩ := exists_pos_disjoint_boxes K I
  let dK : ℕ := Module.finrank ℚ K
  let C₀ : ℝ := 2 + 2 * ρ ^ 2 / b₀ ^ 2
  have hC₀_pos : 0 < C₀ := by positivity
  let C : ℝ := (2 * ρ)⁻¹ ^ dK * C₀ ^ ((dK : ℝ) * ((m : ℝ) + s)) *
    π ^ dK * y ^ ((dK : ℝ) * (1 - 2 * (m : ℝ) - 2 * s))
  refine ⟨C, by positivity, fun c hc ↦ ?_⟩
  let g : (InfinitePlace K → ℝ) → ℝ := fun t ↦ ∏ w : InfinitePlace K,
    ((realPlaceHom K w c * x + t w) ^ 2 + (realPlaceHom K w c * y) ^ 2) ^ (-(m : ℝ) - s)
  have hcw_pos : ∀ w : InfinitePlace K, 0 < |realPlaceHom K w c * y| := by
    intro w
    rw [abs_mul, abs_of_pos hy]
    exact lt_of_lt_of_le hb₀ (hc w)
  have hg_nonneg : ∀ t, 0 ≤ g t := fun t ↦ Finset.prod_nonneg fun w _ ↦ by positivity
  have hg_int : Integrable g volume := by
    have h1d : ∀ w : InfinitePlace K, Integrable (fun t : ℝ ↦
        ((realPlaceHom K w c * x + t) ^ 2 + (realPlaceHom K w c * y) ^ 2) ^ (-(m : ℝ) - s))
        volume := by
      intro w
      let bw : ℝ := realPlaceHom K w c * y
      have hbw : bw ≠ 0 := abs_pos.mp (hcw_pos w)
      have hsub := integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hbw)
      have hshift := hsub.comp_add_left (realPlaceHom K w c * x)
      refine (hshift.const_mul (|bw| ^ (-2 * (m : ℝ) - 2 * s))).mono' ?_
        (Eventually.of_forall fun t ↦ ?_)
      · exact (Continuous.rpow_const (by fun_prop) fun t ↦
          Or.inl (by positivity)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by positivity)]
        have hexp : -(m : ℝ) - s ≤ -1 := by
          have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
          linarith
        have hfac : (realPlaceHom K w c * x + t) ^ 2 + bw ^ 2 =
            |bw| ^ 2 * ((bw⁻¹ * (realPlaceHom K w c * x + t)) ^ 2 + 1) := by
          rw [sq_abs]
          field_simp [hbw]
        rw [hfac, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast |bw| 2,
          ← Real.rpow_mul (abs_pos.mpr hbw).le]
        have hpow : ((2 : ℕ) : ℝ) * (-(m : ℝ) - s) = -2 * (m : ℝ) - 2 * s := by
          push_cast; ring
        rw [hpow]
        gcongr
        have hinv : (1 + (bw⁻¹ * (realPlaceHom K w c * x + t)) ^ 2)⁻¹ =
            ((bw⁻¹ * (realPlaceHom K w c * x + t)) ^ 2 + 1) ^ (-1 : ℝ) := by
          rw [Real.rpow_neg_one, add_comm]
        rw [hinv]
        exact Real.rpow_le_rpow_of_exponent_le
          (by nlinarith [sq_nonneg (bw⁻¹ * (realPlaceHom K w c * x + t))]) hexp
    have hpi := MeasureTheory.Integrable.fintype_prod
      (μ := fun _ : InfinitePlace K ↦ (volume : Measure ℝ)) h1d
    simpa [MeasureTheory.volume_pi, g] using hpi
  let Q : ↥(I : FractionalIdeal (𝓞 K)⁰ K) → Set (InfinitePlace K → ℝ) := fun d ↦
    {t : InfinitePlace K → ℝ | ∀ w : InfinitePlace K, |t w - realPlaceHom K w d.val| < ρ}
  have hQ_meas : ∀ d : ↥(I : FractionalIdeal (𝓞 K)⁰ K), MeasurableSet (Q d) := by
    intro d
    have hEq : Q d = Set.univ.pi fun w : InfinitePlace K ↦
        Set.Ioo (realPlaceHom K w d.val - ρ) (realPlaceHom K w d.val + ρ) := by
      ext t
      simp [Q, abs_lt, sub_lt_iff_lt_add, lt_sub_iff_add_lt, add_comm]
    rw [hEq]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hQ_vol : ∀ d : ↥(I : FractionalIdeal (𝓞 K)⁰ K), (volume (Q d)).toReal = (2 * ρ) ^ dK := by
    intro d
    have hEq : Q d = Set.univ.pi fun w : InfinitePlace K ↦
        Set.Ioo (realPlaceHom K w d.val - ρ) (realPlaceHom K w d.val + ρ) := by
      ext t
      simp [Q, abs_lt, sub_lt_iff_lt_add, lt_sub_iff_add_lt, add_comm]
    rw [hEq, MeasureTheory.volume_pi_pi]
    simp only [Real.volume_Ioo, ENNReal.toReal_prod]
    have hdiff : ∀ w : InfinitePlace K,
        realPlaceHom K w d.val + ρ - (realPlaceHom K w d.val - ρ) = 2 * ρ := fun _ ↦ by ring
    simp_rw [hdiff]
    rw [Finset.prod_const, Finset.card_univ, card_infinitePlace,
      ENNReal.toReal_ofReal (by linarith)]
  have hbox_le : ∀ d : ↥(I : FractionalIdeal (𝓞 K)⁰ K),
      (2 * ρ) ^ dK * g (fun w ↦ realPlaceHom K w d.val) ≤
        C₀ ^ ((dK : ℝ) * ((m : ℝ) + s)) * ∫ t in Q d, g t := by
    intro d
    have hpt : ∀ t ∈ Q d, g (fun w ↦ realPlaceHom K w d.val) ≤
        C₀ ^ ((dK : ℝ) * ((m : ℝ) + s)) * g t := by
      intro t ht
      have hcoord : ∀ w : InfinitePlace K,
          ((realPlaceHom K w c * x + realPlaceHom K w d.val) ^ 2 +
            (realPlaceHom K w c * y) ^ 2) ^ (-(m : ℝ) - s) ≤
          C₀ ^ ((m : ℝ) + s) *
            ((realPlaceHom K w c * x + t w) ^ 2 +
              (realPlaceHom K w c * y) ^ 2) ^ (-(m : ℝ) - s) := by
        intro w
        have hdiff : |t w - realPlaceHom K w d.val| < ρ := ht w
        have hbw_ge : b₀ ≤ |realPlaceHom K w c * y| := by
          rw [abs_mul, abs_of_pos hy]
          exact hc w
        have hbw_ne : realPlaceHom K w c * y ≠ 0 := abs_pos.mp (hcw_pos w)
        have hbw_sq_pos : 0 < (realPlaceHom K w c * y) ^ 2 := sq_pos_of_ne_zero hbw_ne
        have hsq : (realPlaceHom K w c * x + t w) ^ 2 + (realPlaceHom K w c * y) ^ 2 ≤
            C₀ * ((realPlaceHom K w c * x + realPlaceHom K w d.val) ^ 2 +
              (realPlaceHom K w c * y) ^ 2) := by
          have h1 : (realPlaceHom K w c * x + t w) ^ 2 ≤
              2 * (realPlaceHom K w c * x + realPlaceHom K w d.val) ^ 2 + 2 * ρ ^ 2 := by
            have htri : (realPlaceHom K w c * x + t w) =
                (realPlaceHom K w c * x + realPlaceHom K w d.val) +
                    (t w - realPlaceHom K w d.val) := by
              ring
            rw [htri]
            have h2 : (t w - realPlaceHom K w d.val) ^ 2 ≤ ρ ^ 2 := by
              rw [← sq_abs]
              exact sq_le_sq' (by linarith [abs_nonneg (t w - realPlaceHom K w d.val)]) hdiff.le
            nlinarith [sq_nonneg ((realPlaceHom K w c * x + realPlaceHom K w d.val) -
              (t w - realPlaceHom K w d.val))]
          have h2 : 2 * ρ ^ 2 ≤ (2 * ρ ^ 2 / b₀ ^ 2) * (realPlaceHom K w c * y) ^ 2 := by
            have hb2 : b₀ ^ 2 ≤ (realPlaceHom K w c * y) ^ 2 := by
              rw [← sq_abs (realPlaceHom K w c * y)]
              exact sq_le_sq' (by linarith) hbw_ge
            rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hb₀)]
            nlinarith [sq_nonneg ρ]
          have h3 : 0 ≤ (2 * ρ ^ 2 / b₀ ^ 2) *
              (realPlaceHom K w c * x + realPlaceHom K w d.val) ^ 2 := by positivity
          have hC₀_eq : C₀ * ((realPlaceHom K w c * x + realPlaceHom K w d.val) ^ 2 +
                (realPlaceHom K w c * y) ^ 2) =
              2 * (realPlaceHom K w c * x + realPlaceHom K w d.val) ^ 2 +
                (2 * ρ ^ 2 / b₀ ^ 2) * (realPlaceHom K w c * x + realPlaceHom K w d.val) ^ 2 +
                2 * (realPlaceHom K w c * y) ^ 2 +
                (2 * ρ ^ 2 / b₀ ^ 2) * (realPlaceHom K w c * y) ^ 2 := by
            dsimp only [C₀]; ring
          rw [hC₀_eq]
          linarith [sq_nonneg (realPlaceHom K w c * y)]
        have hA_pos : 0 < (realPlaceHom K w c * x + realPlaceHom K w d.val) ^ 2 +
            (realPlaceHom K w c * y) ^ 2 := by positivity
        have hB_pos : 0 < (realPlaceHom K w c * x + t w) ^ 2 +
            (realPlaceHom K w c * y) ^ 2 := by positivity
        have hneg : -(m : ℝ) - s = -((m : ℝ) + s) := by ring
        rw [hneg, Real.rpow_neg hA_pos.le, Real.rpow_neg hB_pos.le]
        have hpos : 0 < (m : ℝ) + s := by
          have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
          linarith
        have hpow := Real.rpow_le_rpow hB_pos.le hsq hpos.le
        rw [Real.mul_rpow hC₀_pos.le hA_pos.le] at hpow
        have hAp : 0 < ((realPlaceHom K w c * x + realPlaceHom K w d.val) ^ 2 +
            (realPlaceHom K w c * y) ^ 2) ^ ((m : ℝ) + s) := Real.rpow_pos_of_pos hA_pos _
        have hBp : 0 < ((realPlaceHom K w c * x + t w) ^ 2 +
            (realPlaceHom K w c * y) ^ 2) ^ ((m : ℝ) + s) := Real.rpow_pos_of_pos hB_pos _
        calc
          (((realPlaceHom K w c * x + realPlaceHom K w d.val) ^ 2 +
              (realPlaceHom K w c * y) ^ 2) ^ ((m : ℝ) + s))⁻¹
              = (((realPlaceHom K w c * x + realPlaceHom K w d.val) ^ 2 +
                  (realPlaceHom K w c * y) ^ 2) ^ ((m : ℝ) + s))⁻¹ *
                (((realPlaceHom K w c * x + t w) ^ 2 +
                  (realPlaceHom K w c * y) ^ 2) ^ ((m : ℝ) + s) *
                (((realPlaceHom K w c * x + t w) ^ 2 +
                  (realPlaceHom K w c * y) ^ 2) ^ ((m : ℝ) + s))⁻¹) := by
                rw [mul_inv_cancel₀ hBp.ne', mul_one]
          _ ≤ (((realPlaceHom K w c * x + realPlaceHom K w d.val) ^ 2 +
                  (realPlaceHom K w c * y) ^ 2) ^ ((m : ℝ) + s))⁻¹ *
                ((C₀ ^ ((m : ℝ) + s) * ((realPlaceHom K w c * x + realPlaceHom K w d.val) ^ 2 +
                  (realPlaceHom K w c * y) ^ 2) ^ ((m : ℝ) + s)) *
                (((realPlaceHom K w c * x + t w) ^ 2 +
                  (realPlaceHom K w c * y) ^ 2) ^ ((m : ℝ) + s))⁻¹) := by gcongr
          _ = C₀ ^ ((m : ℝ) + s) * (((realPlaceHom K w c * x + t w) ^ 2 +
                (realPlaceHom K w c * y) ^ 2) ^ ((m : ℝ) + s))⁻¹ := by
                rw [← mul_assoc, mul_left_comm _ (C₀ ^ ((m : ℝ) + s)),
                  inv_mul_cancel₀ hAp.ne', mul_one]
      calc
        g (fun w ↦ realPlaceHom K w d.val)
            ≤ ∏ w : InfinitePlace K, (C₀ ^ ((m : ℝ) + s) *
                ((realPlaceHom K w c * x + t w) ^ 2 +
                  (realPlaceHom K w c * y) ^ 2) ^ (-(m : ℝ) - s)) := by
              dsimp only [g]
              gcongr with w
              exact hcoord w
        _ = (∏ _w : InfinitePlace K, C₀ ^ ((m : ℝ) + s)) * g t := Finset.prod_mul_distrib
        _ = C₀ ^ ((dK : ℝ) * ((m : ℝ) + s)) * g t := by
              rw [Finset.prod_const, Finset.card_univ, card_infinitePlace, ← Real.rpow_natCast,
                ← Real.rpow_mul hC₀_pos.le, mul_comm ((m : ℝ) + s) (dK : ℝ)]
    have hfin : volume (Q d) < ⊤ := by
      have hEq : Q d = Set.univ.pi fun w : InfinitePlace K ↦
          Set.Ioo (realPlaceHom K w d.val - ρ) (realPlaceHom K w d.val + ρ) := by
        ext t
        simp [Q, abs_lt, sub_lt_iff_lt_add, lt_sub_iff_add_lt, add_comm]
      rw [hEq, MeasureTheory.volume_pi_pi]
      exact ENNReal.prod_lt_top fun _ _ ↦ by simp [Real.volume_Ioo]
    have hconst : ∫ _t in Q d, g (fun w ↦ realPlaceHom K w d.val) =
        (2 * ρ) ^ dK * g (fun w ↦ realPlaceHom K w d.val) := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, hQ_vol d]
    rw [← hconst, ← integral_const_mul]
    exact setIntegral_mono_on (integrableOn_const hfin.ne)
      ((hg_int.integrableOn).const_mul _) (hQ_meas d) hpt
  have hfin_bound : ∀ S : Finset ↥(I : FractionalIdeal (𝓞 K)⁰ K),
      ∑ d ∈ S, g (fun w ↦ realPlaceHom K w d.val) ≤
        (2 * ρ)⁻¹ ^ dK * C₀ ^ ((dK : ℝ) * ((m : ℝ) + s)) * ∫ t : InfinitePlace K → ℝ, g t := by
    intro S
    have hsum_int : ∑ d ∈ S, ∫ t in Q d, g t ≤ ∫ t : InfinitePlace K → ℝ, g t := by
      rw [← integral_biUnion_finset S (fun d _ ↦ hQ_meas d)
        (fun d₁ _ d₂ _ hne ↦ hdisj hne) (fun d _ ↦ hg_int.integrableOn)]
      exact setIntegral_le_integral hg_int (Eventually.of_forall hg_nonneg)
    have hmul : (2 * ρ) ^ dK * ∑ d ∈ S, g (fun w ↦ realPlaceHom K w d.val) ≤
        C₀ ^ ((dK : ℝ) * ((m : ℝ) + s)) * ∫ t : InfinitePlace K → ℝ, g t := by
      rw [Finset.mul_sum]
      calc
        ∑ d ∈ S, (2 * ρ) ^ dK * g (fun w ↦ realPlaceHom K w d.val)
            ≤ ∑ d ∈ S, C₀ ^ ((dK : ℝ) * ((m : ℝ) + s)) * ∫ t in Q d, g t :=
              Finset.sum_le_sum fun d _ ↦ hbox_le d
        _ = C₀ ^ ((dK : ℝ) * ((m : ℝ) + s)) * ∑ d ∈ S, ∫ t in Q d, g t :=
              (Finset.mul_sum _ _ _).symm
        _ ≤ C₀ ^ ((dK : ℝ) * ((m : ℝ) + s)) * ∫ t : InfinitePlace K → ℝ, g t := by
              gcongr
    have hpos : 0 < (2 * ρ) ^ dK := by positivity
    rw [inv_pow]
    calc
      ∑ d ∈ S, g (fun w ↦ realPlaceHom K w d.val)
          = ((2 * ρ) ^ dK)⁻¹ * ((2 * ρ) ^ dK * ∑ d ∈ S, g (fun w ↦ realPlaceHom K w d.val)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      _ ≤ ((2 * ρ) ^ dK)⁻¹ * (C₀ ^ ((dK : ℝ) * ((m : ℝ) + s)) *
            ∫ t : InfinitePlace K → ℝ, g t) := by
            gcongr
      _ = _ := by ring
  have hs_sum : Summable (fun d : ↥(I : FractionalIdeal (𝓞 K)⁰ K) ↦
      g (fun w ↦ realPlaceHom K w d.val)) :=
    summable_of_sum_le (fun d ↦ hg_nonneg _) hfin_bound
  refine ⟨hs_sum, ?_⟩
  have htsum_le : ∑' d : ↥(I : FractionalIdeal (𝓞 K)⁰ K), g (fun w ↦ realPlaceHom K w d.val) ≤
      (2 * ρ)⁻¹ ^ dK * C₀ ^ ((dK : ℝ) * ((m : ℝ) + s)) * ∫ t : InfinitePlace K → ℝ, g t :=
    hs_sum.tsum_le_of_sum_le hfin_bound
  have hint_le : ∫ t : InfinitePlace K → ℝ, g t ≤
      π ^ dK * y ^ ((dK : ℝ) * (1 - 2 * (m : ℝ) - 2 * s)) *
        |(Algebra.norm ℚ c : ℝ)| ^ (1 - 2 * (m : ℝ) - 2 * s) := by
    have hprod_int : ∫ t : InfinitePlace K → ℝ, g t = ∏ w : InfinitePlace K,
        ∫ t : ℝ, ((realPlaceHom K w c * x + t) ^ 2 +
          (realPlaceHom K w c * y) ^ 2) ^ (-(m : ℝ) - s) := by
      dsimp only [g]
      exact MeasureTheory.integral_fintype_prod_volume_eq_prod (fun w t ↦
        ((realPlaceHom K w c * x + t) ^ 2 + (realPlaceHom K w c * y) ^ 2) ^ (-(m : ℝ) - s))
    rw [hprod_int]
    calc
      ∏ w : InfinitePlace K, ∫ t : ℝ, ((realPlaceHom K w c * x + t) ^ 2 +
            (realPlaceHom K w c * y) ^ 2) ^ (-(m : ℝ) - s)
          ≤ ∏ w : InfinitePlace K, (π * |realPlaceHom K w c * y| ^ (1 - 2 * (m : ℝ) - 2 * s)) := by
            gcongr with w
            exact integral_quad_rpow_le hm hs _ (abs_pos.mp (hcw_pos w))
      _ = π ^ dK * ∏ w : InfinitePlace K, (|realPlaceHom K w c| ^ (1 - 2 * (m : ℝ) - 2 * s) *
            y ^ (1 - 2 * (m : ℝ) - 2 * s)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_infinitePlace]
            congr 1
            refine Finset.prod_congr rfl fun w _ ↦ ?_
            rw [abs_mul, abs_of_pos hy, Real.mul_rpow (abs_nonneg _) hy.le]
      _ = π ^ dK * (∏ w : InfinitePlace K, |realPlaceHom K w c| ^ (1 - 2 * (m : ℝ) - 2 * s)) *
            y ^ ((dK : ℝ) * (1 - 2 * (m : ℝ) - 2 * s)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_infinitePlace,
              ← Real.rpow_natCast (y ^ (1 - 2 * (m : ℝ) - 2 * s)),
              ← Real.rpow_mul hy.le, mul_comm (1 - 2 * (m : ℝ) - 2 * s)]
            ring
      _ = π ^ dK * y ^ ((dK : ℝ) * (1 - 2 * (m : ℝ) - 2 * s)) *
            |(Algebra.norm ℚ c : ℝ)| ^ (1 - 2 * (m : ℝ) - 2 * s) := by
            have hprod_rpow : ∏ w : InfinitePlace K,
                |realPlaceHom K w c| ^ (1 - 2 * (m : ℝ) - 2 * s) =
                (∏ w : InfinitePlace K, |realPlaceHom K w c|) ^ (1 - 2 * (m : ℝ) - 2 * s) := by
              have hpos : ∀ w : InfinitePlace K, 0 < |realPlaceHom K w c| := fun w ↦ by
                have := hcw_pos w
                rw [abs_mul, abs_of_pos hy] at this
                exact pos_of_mul_pos_left this hy.le
              rw [Real.rpow_def_of_pos (Finset.prod_pos fun w _ ↦ hpos w),
                Real.log_prod fun w _ ↦ (hpos w).ne', Finset.sum_mul, Real.exp_sum]
              refine Finset.prod_congr rfl fun w _ ↦ ?_
              rw [Real.rpow_def_of_pos (hpos w)]
            rw [hprod_rpow, prod_abs_realPlaceHom_eq_abs_norm]
            ring
  calc
    ∑' d : ↥(I : FractionalIdeal (𝓞 K)⁰ K), g (fun w ↦ realPlaceHom K w d.val)
        ≤ (2 * ρ)⁻¹ ^ dK * C₀ ^ ((dK : ℝ) * ((m : ℝ) + s)) *
            (π ^ dK * y ^ ((dK : ℝ) * (1 - 2 * (m : ℝ) - 2 * s)) *
              |(Algebra.norm ℚ c : ℝ)| ^ (1 - 2 * (m : ℝ) - 2 * s)) :=
          htsum_le.trans (mul_le_mul_of_nonneg_left hint_le (by positivity))
    _ = C * |(Algebra.norm ℚ c : ℝ)| ^ (1 - 2 * (m : ℝ) - 2 * s) := by
          dsimp only [C]
          ring

/-- Local uniform domination of translates over a fractional ideal `I` for fixed `c ≠ 0`. -/
theorem exists_summable_bound_ideal_translates (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : 0 ≤ s) (x : ℝ) {y : ℝ} (hy : 0 < y)
    {c : K} (hc : c ≠ 0) (R : ℝ) :
    ∃ u : ↥(I : FractionalIdeal (𝓞 K)⁰ K) → ℝ, Summable u ∧
      ∀ d : ↥(I : FractionalIdeal (𝓞 K)⁰ K), ∀ v : InfinitePlace K → ℝ,
        (∀ w : InfinitePlace K, |v w| ≤ R) →
        ∏ w : InfinitePlace K, ((realPlaceHom K w c * x + (v w + realPlaceHom K w d.val)) ^ 2 +
          (realPlaceHom K w c * y) ^ 2) ^ (-(m : ℝ) - s) ≤ u d := by
  classical
  have hcw_pos : ∀ w : InfinitePlace K, 0 < |realPlaceHom K w c| * y := fun w ↦ by
    have hne : realPlaceHom K w c ≠ 0 := by
      intro h0
      exact hc ((map_eq_zero_iff (realPlaceHom K w) (RingHom.injective _)).mp h0)
    exact mul_pos (abs_pos.mpr hne) hy
  let b₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun w : InfinitePlace K ↦ |realPlaceHom K w c| * y)
  have hb₀ : 0 < b₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ hcw_pos w
  have hc_ge : ∀ w : InfinitePlace K, b₀ ≤ |realPlaceHom K w c| * y :=
    fun w ↦ Finset.inf'_le _ (Finset.mem_univ w)
  obtain ⟨_, _, hbound⟩ := tsum_prod_quad_rpow_le_mul_norm K I hm hs x hy hb₀
  have hsum_I := (hbound c hc_ge).1
  let R' : ℝ := max R 0
  let C₁ : ℝ := 2 + 2 * R' ^ 2 / b₀ ^ 2
  have hC₁_pos : 0 < C₁ := by positivity
  let dK : ℕ := Module.finrank ℚ K
  refine ⟨fun d ↦ C₁ ^ ((dK : ℝ) * ((m : ℝ) + s)) * ∏ w : InfinitePlace K,
      ((realPlaceHom K w c * x + realPlaceHom K w d.val) ^ 2 +
        (realPlaceHom K w c * y) ^ 2) ^ (-(m : ℝ) - s),
    hsum_I.mul_left _, fun d v hv ↦ ?_⟩
  have hcoord : ∀ w : InfinitePlace K,
      ((realPlaceHom K w c * x + (v w + realPlaceHom K w d.val)) ^ 2 +
        (realPlaceHom K w c * y) ^ 2) ^ (-(m : ℝ) - s) ≤
      C₁ ^ ((m : ℝ) + s) *
        ((realPlaceHom K w c * x + realPlaceHom K w d.val) ^ 2 +
          (realPlaceHom K w c * y) ^ 2) ^ (-(m : ℝ) - s) := by
    intro w
    have hvw : |v w| ≤ R' := (hv w).trans (le_max_left _ _)
    have hbw_ge : b₀ ≤ |realPlaceHom K w c * y| := by
      rw [abs_mul, abs_of_pos hy]
      exact hc_ge w
    have hbw_ne : realPlaceHom K w c * y ≠ 0 := abs_pos.mp (lt_of_lt_of_le hb₀ hbw_ge)
    have hbw_sq_pos : 0 < (realPlaceHom K w c * y) ^ 2 := sq_pos_of_ne_zero hbw_ne
    have hsq : (realPlaceHom K w c * x + realPlaceHom K w d.val) ^ 2 +
          (realPlaceHom K w c * y) ^ 2 ≤
        C₁ * ((realPlaceHom K w c * x + (v w + realPlaceHom K w d.val)) ^ 2 +
          (realPlaceHom K w c * y) ^ 2) := by
      have h1 : (realPlaceHom K w c * x + realPlaceHom K w d.val) ^ 2 ≤
          2 * (realPlaceHom K w c * x + (v w + realPlaceHom K w d.val)) ^ 2 + 2 * R' ^ 2 := by
        have htri : realPlaceHom K w c * x + realPlaceHom K w d.val =
            (realPlaceHom K w c * x + (v w + realPlaceHom K w d.val)) + (-v w) := by ring
        rw [htri]
        have h2 : (-v w) ^ 2 ≤ R' ^ 2 := by
          rw [neg_sq, ← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (v w)]) hvw
        nlinarith [sq_nonneg ((realPlaceHom K w c * x + (v w + realPlaceHom K w d.val)) - (-v w))]
      have h2 : 2 * R' ^ 2 ≤ (2 * R' ^ 2 / b₀ ^ 2) * (realPlaceHom K w c * y) ^ 2 := by
        have hb2 : b₀ ^ 2 ≤ (realPlaceHom K w c * y) ^ 2 := by
          rw [← sq_abs (realPlaceHom K w c * y)]
          exact sq_le_sq' (by linarith) hbw_ge
        rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hb₀)]
        nlinarith [sq_nonneg R']
      have h3 : 0 ≤ (2 * R' ^ 2 / b₀ ^ 2) *
          (realPlaceHom K w c * x + (v w + realPlaceHom K w d.val)) ^ 2 := by positivity
      have hC₁_eq : C₁ * ((realPlaceHom K w c * x + (v w + realPlaceHom K w d.val)) ^ 2 +
            (realPlaceHom K w c * y) ^ 2) =
          2 * (realPlaceHom K w c * x + (v w + realPlaceHom K w d.val)) ^ 2 +
            (2 * R' ^ 2 / b₀ ^ 2) * (realPlaceHom K w c * x + (v w + realPlaceHom K w d.val)) ^ 2 +
            2 * (realPlaceHom K w c * y) ^ 2 +
            (2 * R' ^ 2 / b₀ ^ 2) * (realPlaceHom K w c * y) ^ 2 := by
        dsimp only [C₁]; ring
      rw [hC₁_eq]
      linarith [sq_nonneg (realPlaceHom K w c * y)]
    have hA_pos : 0 < (realPlaceHom K w c * x + (v w + realPlaceHom K w d.val)) ^ 2 +
        (realPlaceHom K w c * y) ^ 2 := by positivity
    have hB_pos : 0 < (realPlaceHom K w c * x + realPlaceHom K w d.val) ^ 2 +
        (realPlaceHom K w c * y) ^ 2 := by positivity
    have hneg : -(m : ℝ) - s = -((m : ℝ) + s) := by ring
    rw [hneg, Real.rpow_neg hA_pos.le, Real.rpow_neg hB_pos.le]
    have hpos : 0 < (m : ℝ) + s := by
      have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
      linarith
    have hpow := Real.rpow_le_rpow hB_pos.le hsq hpos.le
    rw [Real.mul_rpow hC₁_pos.le hA_pos.le] at hpow
    have hAp : 0 < ((realPlaceHom K w c * x + (v w + realPlaceHom K w d.val)) ^ 2 +
        (realPlaceHom K w c * y) ^ 2) ^ ((m : ℝ) + s) := Real.rpow_pos_of_pos hA_pos _
    have hBp : 0 < ((realPlaceHom K w c * x + realPlaceHom K w d.val) ^ 2 +
        (realPlaceHom K w c * y) ^ 2) ^ ((m : ℝ) + s) := Real.rpow_pos_of_pos hB_pos _
    calc
      (((realPlaceHom K w c * x + (v w + realPlaceHom K w d.val)) ^ 2 +
          (realPlaceHom K w c * y) ^ 2) ^ ((m : ℝ) + s))⁻¹
          = (((realPlaceHom K w c * x + (v w + realPlaceHom K w d.val)) ^ 2 +
              (realPlaceHom K w c * y) ^ 2) ^ ((m : ℝ) + s))⁻¹ *
            (((realPlaceHom K w c * x + realPlaceHom K w d.val) ^ 2 +
              (realPlaceHom K w c * y) ^ 2) ^ ((m : ℝ) + s) *
            (((realPlaceHom K w c * x + realPlaceHom K w d.val) ^ 2 +
              (realPlaceHom K w c * y) ^ 2) ^ ((m : ℝ) + s))⁻¹) := by
            rw [mul_inv_cancel₀ hBp.ne', mul_one]
      _ ≤ (((realPlaceHom K w c * x + (v w + realPlaceHom K w d.val)) ^ 2 +
              (realPlaceHom K w c * y) ^ 2) ^ ((m : ℝ) + s))⁻¹ *
            ((C₁ ^ ((m : ℝ) + s) *
              ((realPlaceHom K w c * x + (v w + realPlaceHom K w d.val)) ^ 2 +
                (realPlaceHom K w c * y) ^ 2) ^ ((m : ℝ) + s)) *
            (((realPlaceHom K w c * x + realPlaceHom K w d.val) ^ 2 +
              (realPlaceHom K w c * y) ^ 2) ^ ((m : ℝ) + s))⁻¹) := by gcongr
      _ = C₁ ^ ((m : ℝ) + s) * (((realPlaceHom K w c * x + realPlaceHom K w d.val) ^ 2 +
            (realPlaceHom K w c * y) ^ 2) ^ ((m : ℝ) + s))⁻¹ := by
            rw [← mul_assoc, mul_left_comm _ (C₁ ^ ((m : ℝ) + s)),
              inv_mul_cancel₀ hAp.ne', mul_one]
  calc
    ∏ w : InfinitePlace K, ((realPlaceHom K w c * x + (v w + realPlaceHom K w d.val)) ^ 2 +
          (realPlaceHom K w c * y) ^ 2) ^ (-(m : ℝ) - s)
        ≤ ∏ w : InfinitePlace K, (C₁ ^ ((m : ℝ) + s) *
            ((realPlaceHom K w c * x + realPlaceHom K w d.val) ^ 2 +
              (realPlaceHom K w c * y) ^ 2) ^ (-(m : ℝ) - s)) := by
          gcongr with w
          exact hcoord w
    _ = (∏ _w : InfinitePlace K, C₁ ^ ((m : ℝ) + s)) *
          ∏ w : InfinitePlace K, ((realPlaceHom K w c * x + realPlaceHom K w d.val) ^ 2 +
            (realPlaceHom K w c * y) ^ 2) ^ (-(m : ℝ) - s) := Finset.prod_mul_distrib
    _ = C₁ ^ ((dK : ℝ) * ((m : ℝ) + s)) *
          ∏ w : InfinitePlace K, ((realPlaceHom K w c * x + realPlaceHom K w d.val) ^ 2 +
            (realPlaceHom K w c * y) ^ 2) ^ (-(m : ℝ) - s) := by
          rw [Finset.prod_const, Finset.card_univ, card_infinitePlace, ← Real.rpow_natCast,
            ← Real.rpow_mul hC₁_pos.le, mul_comm ((m : ℝ) + s) (dK : ℝ)]

/-! ### Divisor count bound in `𝓞 K` -/

omit [IsTotallyReal K] in
/-- **Divisor count bound in `𝓞 K`**: for every nonzero integral ideal `𝔄` of `𝓞 K`, the set of
integral ideals dividing `𝔄` is finite and has cardinality at most `Ideal.absNorm 𝔄`. -/
theorem finite_and_card_ideal_dvd_le_absNorm {𝔄 : Ideal (𝓞 K)} (h𝔄 : 𝔄 ≠ 0) :
    {𝔟 : Ideal (𝓞 K) | 𝔟 ∣ 𝔄}.Finite ∧
      Nat.card {𝔟 : Ideal (𝓞 K) // 𝔟 ∣ 𝔄} ≤ Ideal.absNorm 𝔄 := by
  classical
  have hnorm_pos : 0 < Ideal.absNorm 𝔄 :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr h𝔄)
  have hsub : {𝔟 : Ideal (𝓞 K) | 𝔟 ∣ 𝔄} ⊆
      ⋃ n ∈ Finset.Icc 1 (Ideal.absNorm 𝔄), {𝔟 : Ideal (𝓞 K) | Ideal.absNorm 𝔟 = n} := by
    intro 𝔟 h𝔟
    rcases h𝔟 with ⟨𝔠, h𝔠⟩
    have h𝔟_ne : 𝔟 ≠ 0 := fun h0 ↦ h𝔄 (by rw [h𝔠, h0, zero_mul])
    have hpos : 1 ≤ Ideal.absNorm 𝔟 :=
      Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr h𝔟_ne))
    have hdvd : Ideal.absNorm 𝔟 ∣ Ideal.absNorm 𝔄 :=
      ⟨Ideal.absNorm 𝔠, by rw [h𝔠, map_mul]⟩
    have hle : Ideal.absNorm 𝔟 ≤ Ideal.absNorm 𝔄 := Nat.le_of_dvd hnorm_pos hdvd
    exact Set.mem_iUnion₂.mpr ⟨Ideal.absNorm 𝔟, Finset.mem_Icc.mpr ⟨hpos, hle⟩, rfl⟩
  have hfin : {𝔟 : Ideal (𝓞 K) | 𝔟 ∣ 𝔄}.Finite := by
    refine (Set.Finite.biUnion (Finset.finite_toSet _) fun n _ ↦ ?_).subset hsub
    exact Ring.HasFiniteQuotients.finite_absNorm_eq n
  refine ⟨hfin, ?_⟩
  suffices h : ∀ (s : Multiset (Ideal (𝓞 K))), (∀ 𝔭 ∈ s, Prime 𝔭) →
      ∀ (𝔄 : Ideal (𝓞 K)), 𝔄 = s.prod →
        Nat.card {𝔟 : Ideal (𝓞 K) // 𝔟 ∣ 𝔄} ≤ Ideal.absNorm 𝔄 by
    have hfac := UniqueFactorizationMonoid.prod_normalizedFactors h𝔄
    rw [associated_iff_eq] at hfac
    have hprime : ∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔄, Prime 𝔭 :=
      fun 𝔭 h𝔭 ↦ UniqueFactorizationMonoid.prime_of_normalized_factor 𝔭 h𝔭
    exact h _ hprime 𝔄 hfac.symm
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    intro _ 𝔄 h𝔄1
    rw [Multiset.prod_zero] at h𝔄1
    subst h𝔄1
    have huniq : Unique {𝔟 : Ideal (𝓞 K) // 𝔟 ∣ (1 : Ideal (𝓞 K))} :=
      { default := ⟨1, dvd_refl 1⟩
        uniq := fun ⟨𝔟, h𝔟⟩ ↦ Subtype.ext (by
          change 𝔟 = 1
          rcases h𝔟 with ⟨c, hc⟩
          have htop : 𝔟 = ⊤ := by
            rw [Ideal.one_eq_top] at hc
            exact top_unique (hc ▸ Ideal.mul_le_left)
          rw [htop, ← Ideal.one_eq_top]) }
    have hsub1 : Subsingleton {𝔟 : Ideal (𝓞 K) // 𝔟 ∣ (1 : Ideal (𝓞 K))} :=
      ⟨fun a b ↦ (huniq.uniq a).trans (huniq.uniq b).symm⟩
    have h1 : Nat.card {𝔟 : Ideal (𝓞 K) // 𝔟 ∣ (1 : Ideal (𝓞 K))} = 1 :=
      @Nat.card_unique _ ⟨huniq.default⟩ hsub1
    rw [h1, Ideal.one_eq_top, Ideal.absNorm_top]
  | cons 𝔭 t ih =>
    intro hprime 𝔄 h𝔄p
    rw [Multiset.prod_cons] at h𝔄p
    have h𝔭 : Prime 𝔭 := hprime 𝔭 (Multiset.mem_cons_self _ _)
    have ht : ∀ q ∈ t, Prime q := fun q hq ↦ hprime q (Multiset.mem_cons_of_mem hq)
    have ht_ne : t.prod ≠ 0 := by
      intro h0
      rw [Multiset.prod_eq_zero_iff] at h0
      exact (ht 0 h0).ne_zero rfl
    have h𝔭_ne : 𝔭 ≠ 0 := h𝔭.ne_zero
    have h𝔭_norm : 2 ≤ Ideal.absNorm 𝔭 := by
      have h1 : Ideal.absNorm 𝔭 ≠ 1 := by
        intro h1
        have htop : 𝔭 = ⊤ := Ideal.absNorm_eq_one_iff.mp h1
        exact h𝔭.not_isUnit (by rw [htop, ← Ideal.one_eq_top]; exact isUnit_one)
      have h0 : Ideal.absNorm 𝔭 ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr h𝔭_ne
      omega
    have hfin_t : {𝔟 : Ideal (𝓞 K) | 𝔟 ∣ t.prod}.Finite := by
      have hnorm_t : 0 < Ideal.absNorm t.prod :=
        Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr ht_ne)
      refine (Set.Finite.biUnion (Finset.finite_toSet (Finset.Icc 1 (Ideal.absNorm t.prod)))
        fun n _ ↦ Ring.HasFiniteQuotients.finite_absNorm_eq n).subset fun 𝔟 ⟨𝔠, h𝔠⟩ ↦ ?_
      have h𝔟_ne : 𝔟 ≠ 0 := fun h0 ↦ ht_ne (by rw [h𝔠, h0, zero_mul])
      exact Set.mem_iUnion₂.mpr ⟨Ideal.absNorm 𝔟, Finset.mem_Icc.mpr
        ⟨Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr h𝔟_ne)),
          Nat.le_of_dvd hnorm_t ⟨Ideal.absNorm 𝔠, by rw [h𝔠, map_mul]⟩⟩, rfl⟩
    let f : Bool × {𝔟 : Ideal (𝓞 K) // 𝔟 ∣ t.prod} → {𝔟 : Ideal (𝓞 K) // 𝔟 ∣ 𝔄} := fun x ↦
      if x.1 then ⟨𝔭 * x.2.val, h𝔄p.symm ▸ mul_dvd_mul_left 𝔭 x.2.property⟩
      else ⟨x.2.val, h𝔄p.symm ▸ dvd_mul_of_dvd_right x.2.property 𝔭⟩
    have hf_surj : Function.Surjective f := by
      rintro ⟨𝔟, h𝔟⟩
      rw [h𝔄p] at h𝔟
      by_cases hdiv : 𝔭 ∣ 𝔟
      · rcases hdiv with ⟨𝔟', rfl⟩
        have h' : 𝔟' ∣ t.prod := (mul_dvd_mul_iff_left h𝔭_ne).mp h𝔟
        exact ⟨(true, ⟨𝔟', h'⟩), by simp [f]⟩
      · have h' : 𝔟 ∣ t.prod := by
          rcases h𝔟 with ⟨𝔠, h𝔠⟩
          have h𝔭_dvd : 𝔭 ∣ 𝔟 * 𝔠 := ⟨t.prod, h𝔠.symm⟩
          rcases h𝔭.dvd_or_dvd h𝔭_dvd with h1 | ⟨𝔠', rfl⟩
          · exact absurd h1 hdiv
          · refine ⟨𝔠', ?_⟩
            have : 𝔭 * t.prod = 𝔭 * (𝔟 * 𝔠') := by
              rw [h𝔠]; ring
            exact mul_left_cancel₀ h𝔭_ne this
        exact ⟨(false, ⟨𝔟, h'⟩), by simp [f]⟩
    have hfin_sub : Finite {𝔟 : Ideal (𝓞 K) // 𝔟 ∣ t.prod} := hfin_t.to_subtype
    have hfin_prod : Finite (Bool × {𝔟 : Ideal (𝓞 K) // 𝔟 ∣ t.prod}) :=
      @Finite.instProd _ _ inferInstance hfin_sub
    have hcard_le : Nat.card {𝔟 : Ideal (𝓞 K) // 𝔟 ∣ 𝔄} ≤
        Nat.card (Bool × {𝔟 : Ideal (𝓞 K) // 𝔟 ∣ t.prod}) :=
      @Nat.card_le_card_of_surjective _ _ hfin_prod f hf_surj
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hcard_le
    rw [h𝔄p, map_mul]
    calc
      Nat.card {𝔟 : Ideal (𝓞 K) // 𝔟 ∣ 𝔭 * t.prod}
          ≤ 2 * Nat.card {𝔟 : Ideal (𝓞 K) // 𝔟 ∣ t.prod} := h𝔄p ▸ hcard_le
      _ ≤ Ideal.absNorm 𝔭 * Ideal.absNorm t.prod :=
            Nat.mul_le_mul h𝔭_norm (ih ht t.prod rfl)

/-! ### Exponential lattice summability -/

private lemma summable_exp_neg_mul_abs_int {β : ℝ} (hβ : 0 < β) :
    Summable (fun n : ℤ ↦ Real.exp (-β * |(n : ℝ)|)) := by
  have hnat : Summable (fun n : ℕ ↦ Real.exp (-β * (n : ℝ))) := by
    have hr : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hβ)
    have hgeom := summable_geometric_of_lt_one (Real.exp_pos _).le hr
    refine hgeom.congr fun n ↦ ?_
    rw [← Real.exp_natCast_mul]
    ring_nf
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine hnat.congr fun n ↦ ?_
    simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  · refine hnat.congr fun n ↦ ?_
    simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]

private lemma summable_pi_fin_prod_nonneg {n : ℕ} {f : ℤ → ℝ} (hf0 : ∀ k, 0 ≤ f k)
    (hf : Summable f) : Summable (fun v : Fin n → ℤ ↦ ∏ i : Fin n, f (v i)) := by
  induction n with
  | zero =>
    exact (hasSum_fintype _).summable
  | succ k ih =>
    let e : (ℤ × (Fin k → ℤ)) ≃ (Fin (k + 1) → ℤ) :=
      (Fin.consEquiv (fun _ : Fin (k + 1) ↦ ℤ))
    rw [← e.summable_iff]
    have hprod : ((fun v : Fin (k + 1) → ℤ ↦ ∏ i : Fin (k + 1), f (v i)) ∘ e) =
        fun p : ℤ × (Fin k → ℤ) ↦ f p.1 * ∏ j : Fin k, f (p.2 j) := by
      ext ⟨a, v⟩
      change ∏ i : Fin (k + 1), f (e (a, v) i) = _
      rw [Fin.prod_univ_succ]
      simp [e]
    rw [hprod]
    exact hf.mul_of_nonneg ih hf0 (fun v ↦ Finset.prod_nonneg fun _ _ ↦ hf0 _)

private lemma summable_exp_neg_mul_sum_abs_int {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β) :
    Summable (fun n : ι → ℤ ↦ Real.exp (-β * ∑ i : ι, |(n i : ℝ)|)) := by
  let eFin := Fintype.equivFin ι
  let ePi : (Fin (Fintype.card ι) → ℤ) ≃ (ι → ℤ) := Equiv.piCongrLeft' (fun _ ↦ ℤ) eFin.symm
  rw [← ePi.summable_iff]
  have hprod : ((fun n : ι → ℤ ↦ Real.exp (-β * ∑ i : ι, |(n i : ℝ)|)) ∘ ePi) =
      fun v : Fin (Fintype.card ι) → ℤ ↦
        ∏ j : Fin (Fintype.card ι), Real.exp (-β * |(v j : ℝ)|) := by
    ext v
    change Real.exp (-β * ∑ i : ι, |(ePi v i : ℝ)|) = _
    rw [Finset.mul_sum, Real.exp_sum]
    exact Fintype.prod_equiv eFin _ _ fun i ↦ by
      simp [ePi, Equiv.piCongrLeft'_apply]
  rw [hprod]
  exact summable_pi_fin_prod_nonneg (f := fun k : ℤ ↦ Real.exp (-β * |(k : ℝ)|))
    (fun _ ↦ (Real.exp_pos _).le) (summable_exp_neg_mul_abs_int hβ)

/-- **Exponential lattice summability**: for any fractional ideal unit `J` and `α > 0`,
`∑' ν : J, (∑ w, |ν_w|) ^ d * exp (-α * ∑ w, |ν_w|)` is summable. -/
theorem summable_sum_abs_pow_mul_exp_fractionalIdeal (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    {α : ℝ} (hα : 0 < α) :
    Summable (fun ν : ↥(J : FractionalIdeal (𝓞 K)⁰ K) ↦
      (∑ w : InfinitePlace K, |realPlaceHom K w ν.val|) ^ (Module.finrank ℚ K) *
        Real.exp (-α * ∑ w : InfinitePlace K, |realPlaceHom K w ν.val|)) := by
  classical
  let dK : ℕ := Module.finrank ℚ K
  have hpoly : ∀ t : ℝ, 0 ≤ t →
      t ^ dK * Real.exp (-α * t) ≤
        ((dK.factorial : ℝ) / (α / 2) ^ dK) * Real.exp (-(α / 2) * t) := by
    intro t ht
    have hexp_ge : ((α / 2) * t) ^ dK / (dK.factorial : ℝ) ≤ Real.exp ((α / 2) * t) :=
      Real.pow_div_factorial_le_exp ((α / 2) * t) (by positivity) dK
    have hmul := mul_le_mul_of_nonneg_right hexp_ge (Real.exp_pos (-α * t)).le
    have hprod : Real.exp ((α / 2) * t) * Real.exp (-α * t) = Real.exp (-(α / 2) * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hprod, mul_pow] at hmul
    have hfac_pos : 0 < (dK.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have ha_pos : 0 < (α / 2) ^ dK := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hfac_pos] at hmul
    calc
      t ^ dK * Real.exp (-α * t)
          = ((α / 2) ^ dK)⁻¹ * ((α / 2) ^ dK * t ^ dK * Real.exp (-α * t)) := by
            rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ha_pos.ne', one_mul]
      _ ≤ ((α / 2) ^ dK)⁻¹ * (Real.exp (-(α / 2) * t) * (dK.factorial : ℝ)) := by gcongr
      _ = ((dK.factorial : ℝ) / (α / 2) ^ dK) * Real.exp (-(α / 2) * t) := by ring
  let B := fractionalIdealLatticeBasis K J
  let ι := Module.Free.ChooseBasisIndex ℤ ((J : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)
  let f_lin : (mixedSpace K) ≃L[ℝ] (ι → ℝ) := B.equivFun.toContinuousLinearEquiv
  have hlip : ∃ C : ℝ, 0 < C ∧ ∀ x : mixedSpace K, ‖f_lin x‖ ≤ C * ‖x‖ := by
    refine ⟨‖(f_lin : mixedSpace K →L[ℝ] (ι → ℝ))‖ + 1, by positivity, fun x ↦ ?_⟩
    exact ((f_lin : mixedSpace K →L[ℝ] (ι → ℝ)).le_opNorm x).trans (by nlinarith [norm_nonneg x])
  obtain ⟨C, hC, hC_le⟩ := hlip
  have hnorm_le_sum : ∀ x : mixedSpace K, ‖x‖ ≤ ∑ w : InfinitePlace K, |mixedRealCoord K w x| := by
    intro x
    rw [norm_eq_sup'_normAtPlace]
    refine Finset.sup'_le Finset.univ_nonempty _ fun w _ ↦ ?_
    rw [normAtPlace_eq_abs_coord]
    exact Finset.single_le_sum (fun u _ ↦ abs_nonneg (mixedRealCoord K u x)) (Finset.mem_univ w)
  have hcard_pos : 0 < (Fintype.card ι : ℝ) := by
    have hpos : 0 < Fintype.card ι := by
      have hcard := Module.finrank_eq_card_basis B
      rw [← hcard]
      exact Module.finrank_pos
    exact Nat.cast_pos.mpr hpos
  have hsum_ge : ∀ x : mixedSpace K,
      (C * (Fintype.card ι : ℝ))⁻¹ * ∑ i : ι, |(f_lin x) i| ≤
        ∑ w : InfinitePlace K, |mixedRealCoord K w x| := by
    intro x
    have h1 : ∑ i : ι, |(f_lin x) i| ≤ (Fintype.card ι : ℝ) * ‖f_lin x‖ := by
      calc
        ∑ i : ι, |(f_lin x) i| ≤ ∑ _i : ι, ‖f_lin x‖ :=
          Finset.sum_le_sum fun i _ ↦ by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (f_lin x) i
        _ = (Fintype.card ι : ℝ) * ‖f_lin x‖ := by simp
    have h2 : (Fintype.card ι : ℝ) * ‖f_lin x‖ ≤ (C * (Fintype.card ι : ℝ)) * ‖x‖ := by
      have := mul_le_mul_of_nonneg_left (hC_le x) hcard_pos.le
      linarith
    have h3 : (C * (Fintype.card ι : ℝ)) * ‖x‖ ≤
        (C * (Fintype.card ι : ℝ)) * ∑ w : InfinitePlace K, |mixedRealCoord K w x| :=
      mul_le_mul_of_nonneg_left (hnorm_le_sum x) (by positivity)
    rw [inv_mul_le_iff₀ (by positivity)]
    exact h1.trans (h2.trans h3)
  let β : ℝ := (α / 2) * (C * (Fintype.card ι : ℝ))⁻¹
  have hβ : 0 < β := by positivity
  have hcoords_int : ∀ ν : ↥(J : FractionalIdeal (𝓞 K)⁰ K),
      ∃ n : ι → ℤ, ∀ i, (f_lin (mixedEmbedding K ν.val)) i = (n i : ℝ) := by
    intro ν
    have hmem : mixedEmbedding K ν.val ∈ Submodule.span ℤ (Set.range B) :=
      (mem_span_fractionalIdealLatticeBasis K (I := J)).mpr ⟨ν.val, ν.property, rfl⟩
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    obtain ⟨c, hc⟩ := hmem
    refine ⟨fun i ↦ c i, fun i ↦ ?_⟩
    have hsmul : ∀ (a : ℤ) (v : mixedSpace K), a • v = (a : ℝ) • v :=
      fun a v ↦ (Int.cast_smul_eq_zsmul ℝ a v).symm
    have h1 : B.repr (mixedEmbedding K ν.val) i = (c i : ℝ) := by
      rw [← hc, map_finsuppSum, Finsupp.sum_apply, Finsupp.sum_fintype _ _ (by simp)]
      simp [hsmul, B.repr_self, Finsupp.single_apply]
    simpa [f_lin, B] using h1
  choose coords hcoords using hcoords_int
  have hcoords_inj : Function.Injective coords := by
    intro ν₁ ν₂ h
    apply Subtype.ext
    apply mixedEmbedding_injective K
    apply f_lin.injective
    ext i
    rw [hcoords ν₁ i, hcoords ν₂ i, h]
  have hsum_int : Summable (fun n : ι → ℤ ↦ Real.exp (-β * ∑ i : ι, |(n i : ℝ)|)) :=
    summable_exp_neg_mul_sum_abs_int hβ
  have hdom : Summable (fun ν : ↥(J : FractionalIdeal (𝓞 K)⁰ K) ↦
      ((dK.factorial : ℝ) / (α / 2) ^ dK) * Real.exp (-β * ∑ i : ι, |(coords ν i : ℝ)|)) :=
    (hsum_int.comp_injective hcoords_inj).mul_left _
  refine Summable.of_nonneg_of_le (fun ν ↦ by positivity) (fun ν ↦ ?_) hdom
  refine (hpoly _ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).trans ?_
  have hge := hsum_ge (mixedEmbedding K ν.val)
  have hceq : ∑ i : ι, |(f_lin (mixedEmbedding K ν.val)) i| = ∑ i : ι, |(coords ν i : ℝ)| :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hcoords ν i]
  rw [hceq] at hge
  have hne : -(α / 2) * ∑ w : InfinitePlace K, |realPlaceHom K w ν.val| ≤
      -β * ∑ i : ι, |(coords ν i : ℝ)| := by
    dsimp only [β]
    have hmul := mul_le_mul_of_nonneg_left hge (show 0 ≤ α / 2 by positivity)
    have hsum_eq : ∑ w : InfinitePlace K, |mixedRealCoord K w (mixedEmbedding K ν.val)| =
        ∑ w : InfinitePlace K, |realPlaceHom K w ν.val| :=
      Finset.sum_congr rfl fun w _ ↦ by rw [realPlaceHom_apply]
    rw [hsum_eq] at hmul
    linarith
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hne) (by positivity)

/-! ### Dominated Poisson summation on ideal lattices of totally real fields -/

/-- **Dominated Poisson summation for product functions on ideal lattices**: for a totally real
number field `K`, fractional ideal unit `J`, and continuous integrable functions `g_w : ℝ → ℂ`
whose product satisfies local uniform translate domination over `J` and whose dual Fourier
transform is summable over `dualUnit K J`,
`∑' d : J, ∏ w, g_w (d_w) = (N(J) * √|discr K|)⁻¹ * ∑' μ : J^∨, ∏ w, 𝓕 (g_w) (μ_w)`. -/
theorem tsum_ideal_prod_eq_tsum_dual (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (g : InfinitePlace K → ℝ → ℂ)
    (hg_cont : ∀ w : InfinitePlace K, Continuous (g w))
    (hg_int : ∀ w : InfinitePlace K, Integrable (g w) volume)
    (hdom : ∀ R : ℝ, ∃ u : ↥(J : FractionalIdeal (𝓞 K)⁰ K) → ℝ, Summable u ∧
      ∀ d : ↥(J : FractionalIdeal (𝓞 K)⁰ K), ∀ v : InfinitePlace K → ℝ,
        (∀ w : InfinitePlace K, |v w| ≤ R) →
        ‖∏ w : InfinitePlace K, g w (v w + realPlaceHom K w d.val)‖ ≤ u d)
    (hdual : Summable fun μ : ↥(dualUnit K J : FractionalIdeal (𝓞 K)⁰ K) ↦
      ∏ w : InfinitePlace K, ∫ t : ℝ,
        g w t * cexp (-(2 * π * I * (realPlaceHom K w μ.val : ℂ) * (t : ℂ)))) :
    ∑' d : ↥(J : FractionalIdeal (𝓞 K)⁰ K), (∏ w : InfinitePlace K, g w (realPlaceHom K w d.val)) =
      (((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
          Real.sqrt ((NumberField.discr K).natAbs : ℝ) : ℝ) : ℂ)⁻¹ *
        ∑' μ : ↥(dualUnit K J : FractionalIdeal (𝓞 K)⁰ K),
          ∏ w : InfinitePlace K, ∫ t : ℝ,
            g w t * cexp (-(2 * π * I * (realPlaceHom K w μ.val : ℂ) * (t : ℂ))) := by
  classical
  let f : mixedSpace K → ℂ := fun x ↦ ∏ w : InfinitePlace K, g w (mixedRealCoord K w x)
  let e := euclidean.toMixed K
  let L' : Submodule ℤ (euclidean.mixedSpace K) :=
    ZLattice.comap ℝ (idealLattice K J) e.toLinearMap
  let f' : euclidean.mixedSpace K → ℂ := f ∘ e
  have hf_cont : Continuous f := by
    have hcoord : ∀ w : InfinitePlace K,
        Continuous (fun x : mixedSpace K ↦ g w (mixedRealCoord K w x)) := fun w ↦
      (hg_cont w).comp
        ((continuous_apply (⟨w, NumberField.IsTotallyReal.isReal w⟩ :
          {v : InfinitePlace K // v.IsReal})).comp continuous_fst)
    have hprod : ∀ s : Finset (InfinitePlace K),
        Continuous (fun x : mixedSpace K ↦ ∏ w ∈ s, g w (mixedRealCoord K w x)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        have hstep : (fun x : mixedSpace K ↦ ∏ w ∈ insert a s, g w (mixedRealCoord K w x)) =
            fun x ↦ g a (mixedRealCoord K a x) * ∏ w ∈ s, g w (mixedRealCoord K w x) := by
          ext x
          exact Finset.prod_insert ha
        rw [hstep]
        exact (hcoord a).mul ih
    exact hprod Finset.univ
  have hf'_cont : Continuous f' := hf_cont.comp e.continuous
  have hf_int : Integrable f volume := integrable_mixedSpace_prod K hg_int
  have hf'_int : Integrable f' volume :=
    (euclidean.volumePreserving_toMixed K).integrable_comp_of_integrable hf_int
  let eL : L' ≃ idealLattice K J :=
    e.toEquiv.subtypeEquiv fun x ↦ ZLattice.mem_comap ℝ (idealLattice K J) e.toLinearMap
  let eD : ZLattice.dual L' ≃ mixedDual K (idealLattice K J) :=
    e.toEquiv.subtypeEquiv fun m ↦ by
      rw [← comap_mixedDual]
      exact ZLattice.mem_comap ℝ _ e.toLinearMap
  let eI : ↥(J : FractionalIdeal (𝓞 K)⁰ K) ≃ idealLattice K J :=
    { toFun := fun d ↦ ⟨mixedEmbedding K d.val, (mem_idealLattice K J).mpr ⟨d.val, d.property, rfl⟩⟩
      invFun := fun ℓ ↦ ⟨((mem_idealLattice K J).mp ℓ.property).choose,
        ((mem_idealLattice K J).mp ℓ.property).choose_spec.1⟩
      left_inv := fun d ↦ Subtype.ext <| mixedEmbedding_injective K
        ((mem_idealLattice K J).mp
          ((mem_idealLattice K J).mpr ⟨d.val, d.property, rfl⟩)).choose_spec.2
      right_inv := fun ℓ ↦ Subtype.ext ((mem_idealLattice K J).mp ℓ.property).choose_spec.2 }
  let eIdual : ↥(dualUnit K J : FractionalIdeal (𝓞 K)⁰ K) ≃ mixedDual K (idealLattice K J) :=
    { toFun := fun μ ↦ ⟨mixedEmbedding K μ.val, by
        rw [mixedDual_idealLattice_eq]
        exact (mem_idealLattice K (dualUnit K J)).mpr ⟨μ.val, μ.property, rfl⟩⟩
      invFun := fun m ↦
        ⟨((mem_idealLattice K (dualUnit K J)).mp
            (by rw [← mixedDual_idealLattice_eq]; exact m.property)).choose,
          ((mem_idealLattice K (dualUnit K J)).mp
            (by rw [← mixedDual_idealLattice_eq]; exact m.property)).choose_spec.1⟩
      left_inv := fun μ ↦ Subtype.ext <| mixedEmbedding_injective K
        ((mem_idealLattice K (dualUnit K J)).mp
          ((mem_idealLattice K (dualUnit K J)).mpr ⟨μ.val, μ.property, rfl⟩)).choose_spec.2
      right_inv := fun m ↦ Subtype.ext <|
        ((mem_idealLattice K (dualUnit K J)).mp
          (by rw [← mixedDual_idealLattice_eq]; exact m.property)).choose_spec.2 }
  have hf'_dom : ∀ R : ℝ, ∃ u : L' → ℝ, Summable u ∧
      ∀ ℓ : L', ∀ x ∈ Metric.closedBall (0 : euclidean.mixedSpace K) R,
        ‖f' (x + ℓ.val)‖ ≤ u ℓ := by
    intro R
    let R' : ℝ := ‖(e : euclidean.mixedSpace K →L[ℝ] mixedSpace K)‖ * max R 0
    obtain ⟨u, hu_sum, hu_le⟩ := hdom R'
    refine ⟨u ∘ eI.symm ∘ eL, hu_sum.comp_injective (eI.symm.injective.comp eL.injective),
      fun ℓ x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hex : ‖e x‖ ≤ R' :=
      ((e : euclidean.mixedSpace K →L[ℝ] mixedSpace K).le_opNorm x).trans
        (mul_le_mul_of_nonneg_left (hx.trans (le_max_left _ _)) (norm_nonneg _))
    have hvw : ∀ w : InfinitePlace K, |mixedRealCoord K w (e x)| ≤ R' := fun w ↦ by
      rw [← normAtPlace_eq_abs_coord K (e x) w]
      have h2 : normAtPlace w (e x) ≤ ‖e x‖ := by
        rw [norm_eq_sup'_normAtPlace]
        exact Finset.le_sup' (fun u ↦ normAtPlace u (e x)) (Finset.mem_univ w)
      exact h2.trans hex
    have hmap : f' (x + ℓ.val) = ∏ w : InfinitePlace K,
        g w (mixedRealCoord K w (e x) + realPlaceHom K w (eI.symm (eL ℓ)).val) := by
      have hℓ : mixedEmbedding K (eI.symm (eL ℓ)).val = e ℓ.val :=
        congr_arg Subtype.val (eI.apply_symm_apply (eL ℓ))
      simp only [f', f, Function.comp_apply, map_add]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [realPlaceHom_apply, hℓ]
      rfl
    rw [hmap]
    exact hu_le (eI.symm (eL ℓ)) (fun w ↦ mixedRealCoord K w (e x)) hvw
  have hf'_dual : Summable (fun m : ZLattice.dual L' ↦ 𝓕 f' m) := by
    let eEq : ↥(dualUnit K J : FractionalIdeal (𝓞 K)⁰ K) ≃ ZLattice.dual L' := eIdual.trans eD.symm
    rw [← eEq.summable_iff]
    refine hdual.congr fun μ ↦ ?_
    change _ = 𝓕 (fun x ↦ f (e x)) (eD.symm (eIdual μ))
    have hsymm : e (eD.symm (eIdual μ) : euclidean.mixedSpace K) = mixedEmbedding K μ.val := by
      simp [eD, eIdual]
    rw [← mixedFourier_toMixed K f, hsymm]
    exact (mixedFourier_prod K g (mixedEmbedding K μ.val)).symm
  have hpois := tsum_eq_tsum_dual_fourier_of_dominated L' hf'_cont hf'_int hf'_dom hf'_dual 0
  have hcov : ZLattice.covolume L' =
      (FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
        Real.sqrt ((NumberField.discr K).natAbs : ℝ) := by
    rw [ZLattice.covolume_comap _ _ _ (euclidean.volumePreserving_toMixed K),
      NumberField.mixedEmbedding.covolume_idealLattice,
      NumberField.IsTotallyReal.nrComplexPlaces_eq_zero K, pow_zero, mul_one]
    congr 2
    rw [← Int.cast_natCast (R := ℝ), ← Int.abs_eq_natAbs, Int.cast_abs]
  rw [hcov] at hpois
  have hLHS : ∑' d : ↥(J : FractionalIdeal (𝓞 K)⁰ K),
        (∏ w : InfinitePlace K, g w (realPlaceHom K w d.val)) =
      ∑' ℓ : L', f' (0 + ℓ.val) := by
    rw [← (eL.trans eI.symm).tsum_eq]
    congr 1 with ℓ
    have h1 : mixedEmbedding K ((eL.trans eI.symm) ℓ).val = e ℓ.val :=
      congr_arg Subtype.val (eI.apply_symm_apply (eL ℓ))
    simp only [f', f, Function.comp_apply, zero_add]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [realPlaceHom_apply, h1]
  have hRHS : ∑' m : ZLattice.dual L',
        𝓕 f' m * cexp (2 * π * I * ⟪(0 : euclidean.mixedSpace K), m.val⟫) =
      ∑' μ : ↥(dualUnit K J : FractionalIdeal (𝓞 K)⁰ K), ∏ w : InfinitePlace K,
        ∫ t : ℝ, g w t * cexp (-(2 * π * I * (realPlaceHom K w μ.val : ℂ) * (t : ℂ))) := by
    let eEq : ↥(dualUnit K J : FractionalIdeal (𝓞 K)⁰ K) ≃ ZLattice.dual L' := eIdual.trans eD.symm
    rw [← eEq.tsum_eq]
    congr 1 with μ
    have hsymm : e (eEq μ : euclidean.mixedSpace K) = mixedEmbedding K μ.val := by
      simp [eEq, eD, eIdual]
    simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    change 𝓕 (fun x ↦ f (e x)) (eEq μ) = _
    rw [← mixedFourier_toMixed K f, hsymm, mixedFourier_prod]
    rfl
  rw [hLHS, hpois, hRHS]

end PaperLib.KlingenSiegel
