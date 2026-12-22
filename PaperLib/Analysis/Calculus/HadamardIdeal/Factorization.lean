module

public import PaperLib.Analysis.Calculus.HadamardIdeal.Basic
public import TauCeti.Analysis.Calculus.Hadamard.Basic
public import TauCeti.Analysis.Calculus.Hadamard.Convex
public import TauCeti.Analysis.Calculus.Hadamard.HalfSpace

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Morse–Hadamard Quadratic Splitting and Coordinate Hadamard Factorization

Building on the smooth scalar subalgebra and jet-vanishing filtration in
`PaperLib.Analysis.Calculus.HadamardIdeal.Basic` together with the integral Hadamard and Taylor
remainder operators from `TauCeti.Analysis.Calculus.Hadamard`, this module constructs the symmetric
continuous bilinear Morse–Hadamard remainder operator `ContDiff.morseHadamardBilin`, establishes
exact second-order Taylor and critical-point splittings, proves vector-valued coordinate Hadamard
factorizations, introduces smooth basis coordinate functions `ContDiff.coordSmooth`, and proves both
coordinate generation of `ContDiff.vanishingIdeal` and the finite-dimensional jet-power theorem
`vanishingIdeal a ^ k = jetVanishingIdeal a k`.

## Main declarations

* `ContDiff.taylorRemainderFactor_zero_diag_eq_hadamardFactor`, `ContDiff.morseHadamardBilin`,
  `ContDiff.contDiff_morseHadamardBilin`, `ContDiff.morseHadamardBilin_symm`,
  `ContDiff.eq_add_fderiv_add_morseHadamardBilin`,
  `ContDiff.sub_eq_morseHadamardBilin_of_fderiv_eq_zero`: integral Morse–Hadamard symmetric
  continuous bilinear remainder operator and second-order Taylor splitting.
* `ContDiff.contDiff_hadamardFactor_apply`, `ContDiff.sub_eq_sum_coord_smul_hadamardFactor`,
  `ContDiff.coordSmooth`, `ContDiff.vanishingIdeal_eq_span_coord`,
  `ContDiff.eq_sum_prod_coordSmooth_mul_taylorRemainderFactor`,
  `ContDiff.vanishingIdeal_pow_eq_jetVanishingIdeal`: smooth basis coordinates, coordinate Hadamard
  factorization, coordinate ideal span, and finite-dimensional jet-power equality.

## References

* Austin Davis, Cheng-Yi Hung, Sangjun Ko, Kaichuan Qi, *Finite-Rank Lie Algebroids for Singular
  Foliations of Prescribed Vanishing Order*, arXiv:2608.07351 (2026) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace ContDiff

/-! ### 1. Integral Taylor–Hadamard operators and Morse–Hadamard quadratic splitting -/

section MorseHadamard

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma contDiff_infty_taylorRemainderFactor {f : E → F} (hf : ContDiff ℝ ∞ f) (n : ℕ)
    (a : E) : ContDiff ℝ ∞ (TauCeti.taylorRemainderFactor n f a) :=
  (show ContDiff ℝ (((⊤ : ℕ∞) + (n + 1) : ℕ∞)) f by simpa using hf).contDiff_taylorRemainderFactor a

/-- Along `y - a`, `TauCeti.taylorRemainderFactor 0 f a y` agrees with `hadamardFactor f a y`. -/
theorem taylorRemainderFactor_zero_diag_eq_hadamardFactor [CompleteSpace F] {f : E → F}
    (hf : ContDiff ℝ 1 f) (a y : E) :
    TauCeti.taylorRemainderFactor 0 f a y (fun _ ↦ y - a) = hadamardFactor f a y (y - a) := by
  have hf0 : ContDiff ℝ ((0 : ℕ) + 1) f := by simpa using hf
  have hT := hf0.eq_sum_add_taylorRemainderFactor_apply a y
  rw [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one,
    one_smul, iteratedFDeriv_zero_apply] at hT
  calc
    TauCeti.taylorRemainderFactor 0 f a y (fun _ ↦ y - a)
      = f y - f a := by rw [hT, add_sub_cancel_left]
    _ = hadamardFactor f a y (y - a) := hf.sub_eq_hadamardFactor_apply f a y

/-- The **Morse–Hadamard continuous bilinear remainder operator**
`B_f(a, y) = ∫ t in 0..1, (1 - t) • D²f(a + t • (y - a))` valued in `E →L[ℝ] E →L[ℝ] F`. -/
noncomputable def morseHadamardBilin (f : E → F) (a y : E) : E →L[ℝ] E →L[ℝ] F :=
  segmentAverage (fun t ↦ 1 - t) (fderiv ℝ (fderiv ℝ f)) a (y - a)

/-- Definitional unfolding of `ContDiff.morseHadamardBilin`. -/
theorem morseHadamardBilin_def (f : E → F) (a y : E) :
    morseHadamardBilin f a y =
      segmentAverage (fun t ↦ 1 - t) (fderiv ℝ (fderiv ℝ f)) a (y - a) := rfl

/-- Integral representation of `morseHadamardBilin` over `Set.Icc 0 1`. -/
theorem morseHadamardBilin_eq_integral_Icc (f : E → F) (a y : E) :
    morseHadamardBilin f a y =
      ∫ t in Set.Icc (0 : ℝ) 1, (1 - t) • fderiv ℝ (fderiv ℝ f) (a + t • (y - a)) := by
  rw [morseHadamardBilin_def]
  exact congrFun (segmentAverage_eq_integral_Icc (fun t ↦ 1 - t) (fderiv ℝ (fderiv ℝ f)) a) (y - a)

/-- At `y = a`, `morseHadamardBilin f a a` equals `(2 : ℝ)⁻¹ • D²f(a)`. -/
@[simp, grind =] theorem morseHadamardBilin_self [CompleteSpace F] (f : E → F) (a : E) :
    morseHadamardBilin f a a = (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ f) a := by
  rw [morseHadamardBilin_def, sub_self, segmentAverage_zero]
  have hint : (∫ t in (0 : ℝ)..1, (1 - t)) = (2 : ℝ)⁻¹ := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      intervalIntegral.intervalIntegrable_id]
    norm_num [integral_id]
  rw [hint]

/-- If `f : E → F` is of class `C^{k + 2}`, then `morseHadamardBilin f a` is of class `C^k`. -/
theorem contDiff_morseHadamardBilin {f : E → F} {k : ℕ∞} (hf : ContDiff ℝ (k + 2 : ℕ∞) f)
    (a : E) : ContDiff ℝ k (morseHadamardBilin f a) := by
  have hk : ((k + 1 : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((k + 2 : ℕ∞) : WithTop ℕ∞) := by
    have heq : (k + 1 : ℕ∞) + 1 = k + 2 := add_assoc k 1 1
    exact_mod_cast heq.le
  have hd1 : ContDiff ℝ (k + 1 : ℕ∞) (fderiv ℝ f) := hf.fderiv_right (m := (k + 1 : ℕ∞)) hk
  have hd2 : ContDiff ℝ k (fderiv ℝ (fderiv ℝ f)) :=
    hd1.fderiv_right (m := k) (by exact_mod_cast le_rfl)
  exact (hd2.contDiff_segmentAverage
    ((by fun_prop : Continuous fun t : ℝ ↦ 1 - t).intervalIntegrable 0 1) a).comp
    (contDiff_id.sub contDiff_const)

/-- For `f : E → F` of class `C^∞`, `morseHadamardBilin f a` is `C^∞` in `y`. -/
theorem contDiff_infty_morseHadamardBilin {f : E → F} (hf : ContDiff ℝ ∞ f) (a : E) :
    ContDiff ℝ ∞ (morseHadamardBilin f a) :=
  contDiff_morseHadamardBilin (k := ⊤) (by simpa using hf) a

private lemma continuous_morseHadamardBilin_integrand {f : E → F} (hf : ContDiff ℝ 2 f)
    (a v : E) :
    Continuous fun t : ℝ ↦ (1 - t) • fderiv ℝ (fderiv ℝ f) (a + t • v) := by
  let _ : IsBoundedSMul ℝ (E →L[ℝ] E →L[ℝ] F) :=
    @NormedSpace.toIsBoundedSMul ℝ (E →L[ℝ] E →L[ℝ] F) _ _ _
  have hd : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous
  exact (by fun_prop : Continuous fun t : ℝ ↦ 1 - t).smul (hd.comp (by fun_prop))

/-- Pointwise evaluation of `morseHadamardBilin f a y` commutes with the segment integral. -/
theorem morseHadamardBilin_apply [CompleteSpace F] {f : E → F} (hf : ContDiff ℝ 2 f)
    (a y u v : E) :
    morseHadamardBilin f a y u v =
      ∫ t in (0 : ℝ)..1, (1 - t) • fderiv ℝ (fderiv ℝ f) (a + t • (y - a)) u v := by
  have h1 := continuous_morseHadamardBilin_integrand hf a (y - a)
  have h2 : Continuous fun t : ℝ ↦ ((1 - t) • fderiv ℝ (fderiv ℝ f) (a + t • (y - a))) u :=
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] F) u).continuous.comp h1
  have hApply := ContinuousLinearMap.segmentAverage_apply
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] F) u) (fun t ↦ 1 - t)
    (fderiv ℝ (fderiv ℝ f)) a (y - a) (h1.intervalIntegrable 0 1)
  simp only [ContinuousLinearMap.apply_apply] at hApply
  rw [morseHadamardBilin_def, hApply,
    ContinuousLinearMap.intervalIntegral_apply (h2.intervalIntegrable 0 1) v]
  simp

/-- **Symmetry of the Morse–Hadamard bilinear remainder.** -/
theorem morseHadamardBilin_symm [CompleteSpace F] {f : E → F} (hf : ContDiff ℝ 2 f)
    (a y u v : E) :
    morseHadamardBilin f a y u v = morseHadamardBilin f a y v u := by
  rw [morseHadamardBilin_apply hf, morseHadamardBilin_apply hf]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [(hf.contDiffAt.isSymmSndFDerivAt (by norm_num) :
    IsSymmSndFDerivAt ℝ f (a + t • (y - a))) u v]

/-- **Exact Morse–Hadamard second-order Taylor splitting.** -/
theorem eq_add_fderiv_add_morseHadamardBilin [CompleteSpace F] {f : E → F} (hf : ContDiff ℝ 2 f)
    (a y : E) :
    f y = f a + fderiv ℝ f a (y - a) + morseHadamardBilin f a y (y - a) (y - a) := by
  have h := map_add_eq_sum_add_integral_iteratedFDeriv (n := 1) (x := a) (y := y - a)
    (fun _ _ ↦ hf.contDiffAt)
  rw [add_sub_cancel] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
    iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, pow_one] at h
  rw [show (1 : ℕ) + 1 = 2 from rfl] at h
  simp only [iteratedFDeriv_two_apply] at h
  rwa [morseHadamardBilin_apply hf]

/-- On `(y - a, y - a)`, `morseHadamardBilin` agrees with `taylorRemainderFactor 1`. -/
theorem morseHadamardBilin_diag_eq_taylorRemainderFactor_one [CompleteSpace F] {f : E → F}
    (hf : ContDiff ℝ 2 f) (a y : E) :
    morseHadamardBilin f a y (y - a) (y - a) =
      TauCeti.taylorRemainderFactor 1 f a y (fun _ ↦ y - a) := by
  have hT := (show ContDiff ℝ ((1 : ℕ) + 1) f from hf).eq_sum_add_taylorRemainderFactor_apply a y
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
    iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply] at hT
  have hM := eq_add_fderiv_add_morseHadamardBilin hf a y
  calc
    morseHadamardBilin f a y (y - a) (y - a)
      = f y - (f a + fderiv ℝ f a (y - a)) := by rw [hM, add_sub_cancel_left]
    _ = TauCeti.taylorRemainderFactor 1 f a y (fun _ ↦ y - a) := by rw [hT, add_sub_cancel_left]

/-- **Critical-point Morse–Hadamard quadratic splitting.** -/
theorem sub_eq_morseHadamardBilin_of_fderiv_eq_zero [CompleteSpace F] {f : E → F}
    (hf : ContDiff ℝ 2 f) {a : E} (ha : fderiv ℝ f a = 0) (y : E) :
    f y - f a = morseHadamardBilin f a y (y - a) (y - a) := by
  have h := eq_add_fderiv_add_morseHadamardBilin hf a y
  simp only [ha, zero_apply, add_zero] at h
  rw [h, add_sub_cancel_left]

end MorseHadamard

/-! ### 2. Coordinate Hadamard factorization and jet-power equality -/

section CoordinateHadamard

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Evaluating `hadamardFactor f a` along a fixed vector `v : E` is `C^∞` when `f` is `C^∞`. -/
theorem contDiff_hadamardFactor_apply {f : E → F} (hf : ContDiff ℝ ∞ f) (a v : E) :
    ContDiff ℝ ∞ fun y ↦ hadamardFactor f a y v :=
  (hf.contDiff_hadamardFactor f a).clm_apply contDiff_const

/-- **Vector-valued coordinate Hadamard factorization.** -/
theorem sub_eq_sum_coord_smul_hadamardFactor [CompleteSpace F] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) {f : E → F} (hf : ContDiff ℝ 1 f) (a y : E) :
    f y - f a = ∑ i : ι, b.coord i (y - a) • hadamardFactor f a y (b i) := by
  rw [hf.sub_eq_hadamardFactor_apply f a y]
  conv_lhs => rw [← b.sum_repr (y - a)]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, Module.Basis.coord_apply]

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- Smooth relative basis coordinate `y ↦ b.coord i (y - a)` bundled in `smoothSubalgebra E`. -/
noncomputable def coordSmooth {ι : Type*} (b : Module.Basis ι ℝ E) (a : E) (i : ι) :
    smoothSubalgebra E :=
  ⟨fun y ↦ b.coord i (y - a),
    show ContDiff ℝ ∞ fun y ↦ b.coord i (y - a) from
      (LinearMap.toContinuousLinearMap (b.coord i)).contDiff.comp (contDiff_id.sub contDiff_const)⟩

/-- Underlying function of `ContDiff.coordSmooth b a i`. -/
theorem coordSmooth_def {ι : Type*} (b : Module.Basis ι ℝ E) (a : E) (i : ι) :
    (coordSmooth b a i : E → ℝ) = fun y ↦ b.coord i (y - a) := rfl

/-- Pointwise evaluation of `ContDiff.coordSmooth b a i`. -/
@[simp, grind =] theorem coe_coordSmooth_apply {ι : Type*} (b : Module.Basis ι ℝ E) (a : E)
    (i : ι) (y : E) : (coordSmooth b a i : E → ℝ) y = b.coord i (y - a) := rfl

/-- Every relative basis coordinate `coordSmooth b a i` belongs to `vanishingIdeal a`. -/
theorem coordSmooth_mem_vanishingIdeal {ι : Type*} (b : Module.Basis ι ℝ E) (a : E) (i : ι) :
    coordSmooth b a i ∈ vanishingIdeal a := by simp

/-- The Fréchet derivative of `coordSmooth b a i` at any `x : E` is the `i`-th coordinate
functional `b.coord i`. -/
@[simp] theorem fderiv_coordSmooth {ι : Type*} (b : Module.Basis ι ℝ E) (a : E) (i : ι) (x : E) :
    fderiv ℝ (coordSmooth b a i : E → ℝ) x = LinearMap.toContinuousLinearMap (b.coord i) := by
  let L : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (b.coord i)
  have hEq : (coordSmooth b a i : E → ℝ) = fun y ↦ L y - L a := funext fun y ↦ map_sub L y a
  rw [hEq, fderiv_sub_const, L.fderiv]

/-- Directional differentiation along a basis vector `b i` sends `coordSmooth b a j` to the
Kronecker delta constant `if i = j then 1 else 0`. -/
theorem lineDerivEnd_coordSmooth {ι : Type*} [DecidableEq ι] (b : Module.Basis ι ℝ E) (a : E)
    (i j : ι) :
    lineDerivEnd (b i) (coordSmooth b a j) =
      algebraMap ℝ (smoothSubalgebra E) (if i = j then 1 else 0) := by
  ext x
  rw [coe_lineDerivEnd_apply, coe_algebraMap_smoothSubalgebra_apply, fderiv_coordSmooth]
  change b.coord j (b i) = if i = j then 1 else 0
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

/-- **Coordinate ideal generation (Hadamard's lemma).** -/
theorem vanishingIdeal_eq_span_coord {ι : Type*} (b : Module.Basis ι ℝ E) (a : E) :
    vanishingIdeal a = Ideal.span (Set.range fun i : ι ↦ coordSmooth b a i) := by
  have : Finite ι := Module.Finite.finite_basis b
  cases nonempty_fintype ι
  refine le_antisymm (fun f hf ↦ ?_)
    (Ideal.span_le.mpr (Set.range_subset_iff.mpr (coordSmooth_mem_vanishingIdeal b a)))
  rw [mem_vanishingIdeal_iff] at hf
  let g : ι → smoothSubalgebra E := fun i ↦
    ⟨fun y ↦ hadamardFactor (f : E → ℝ) a y (b i),
      contDiff_hadamardFactor_apply (contDiff_coe f) a (b i)⟩
  have hdecomp : f = ∑ i : ι, g i * coordSmooth b a i := by
    ext y
    have hexp := sub_eq_sum_coord_smul_hadamardFactor b ((contDiff_coe f).of_le (by norm_num)) a y
    rw [hf, sub_zero] at hexp
    calc
      (f : E → ℝ) y = ∑ i : ι, b.coord i (y - a) • hadamardFactor (f : E → ℝ) a y (b i) := hexp
      _ = ∑ i : ι, (g i : E → ℝ) y * (coordSmooth b a i : E → ℝ) y :=
        Finset.sum_congr rfl fun i _ ↦ by simp [g, mul_comm]
      _ = ((∑ i : ι, g i * coordSmooth b a i : smoothSubalgebra E) : E → ℝ) y := by simp
  rw [hdecomp]
  exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ (g i) (Ideal.subset_span ⟨i, rfl⟩)

private noncomputable def taylorCoeffSmooth {ι : Type*} (b : Module.Basis ι ℝ E) (a : E) (m : ℕ)
    (f : smoothSubalgebra E) (idx : Fin (m + 1) → ι) : smoothSubalgebra E :=
  ⟨fun y ↦ TauCeti.taylorRemainderFactor m (f : E → ℝ) a y (fun r ↦ b (idx r)),
    show ContDiff ℝ ∞ fun y ↦
        TauCeti.taylorRemainderFactor m (f : E → ℝ) a y (fun r ↦ b (idx r)) from
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m + 1) ↦ E) ℝ
        (fun r ↦ b (idx r))).contDiff.comp
          (contDiff_infty_taylorRemainderFactor (contDiff_coe f) m a)⟩

private lemma eq_sum_prod_coordSmooth_mul_taylorCoeffSmooth {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) {a : E} {m : ℕ} {f : smoothSubalgebra E}
    (hf : f ∈ jetVanishingIdeal a (m + 1)) :
    f = ∑ idx : Fin (m + 1) → ι,
      (∏ r : Fin (m + 1), coordSmooth b a (idx r)) * taylorCoeffSmooth b a m f idx := by
  ext y
  have hTaylor := ((contDiff_coe f).of_le (by simp)).eq_sum_add_taylorRemainderFactor_apply
    (n := m) a y
  have hsum : ∑ j ∈ Finset.range (m + 1),
      (j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j (f : E → ℝ) a (fun _ ↦ y - a) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [mem_jetVanishingIdeal_iff.mp hf j (Finset.mem_range.mp hj)]; simp
  rw [hsum, zero_add] at hTaylor
  calc
    (f : E → ℝ) y = TauCeti.taylorRemainderFactor m (f : E → ℝ) a y (fun _ ↦ y - a) := hTaylor
    _ = ∑ idx : Fin (m + 1) → ι,
          (∏ r : Fin (m + 1), (coordSmooth b a (idx r) : E → ℝ) y) *
            TauCeti.taylorRemainderFactor m (f : E → ℝ) a y (fun r ↦ b (idx r)) := by
      set T := TauCeti.taylorRemainderFactor m (f : E → ℝ) a y
      conv_lhs => rw [← b.sum_repr (y - a)]
      rw [T.map_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [T.map_smul_univ, smul_eq_mul]
      rfl
    _ = ((∑ idx : Fin (m + 1) → ι,
          (∏ r : Fin (m + 1), coordSmooth b a (idx r)) * taylorCoeffSmooth b a m f idx :
            smoothSubalgebra E) : E → ℝ) y := by simp [taylorCoeffSmooth]

/-- **Explicit homogeneous coordinate decomposition of `f ∈ jetVanishingIdeal a k` (`k ≥ 1`).** -/
theorem eq_sum_prod_coordSmooth_mul_taylorRemainderFactor {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) {a : E} {k : ℕ} (hk : 1 ≤ k) {f : smoothSubalgebra E}
    (hf : f ∈ jetVanishingIdeal a k) (y : E) :
    (f : E → ℝ) y = ∑ idx : Fin k → ι,
      (∏ r : Fin k, (coordSmooth b a (idx r) : E → ℝ) y) *
        TauCeti.taylorRemainderFactor (k - 1) (f : E → ℝ) a y
          (fun r ↦ b (idx (Fin.cast (Nat.sub_add_cancel hk) r))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hEq := congrFun (congrArg Subtype.val
    (eq_sum_prod_coordSmooth_mul_taylorCoeffSmooth b hf)) y
  simpa [taylorCoeffSmooth] using hEq

/-- **Finite-dimensional Hadamard jet-power theorem:**
`vanishingIdeal a ^ k = jetVanishingIdeal a k` for every `k : ℕ`. -/
theorem vanishingIdeal_pow_eq_jetVanishingIdeal (a : E) (k : ℕ) :
    vanishingIdeal a ^ k = jetVanishingIdeal a k := by
  cases k with
  | zero => simp
  | succ m =>
    refine le_antisymm (vanishingIdeal_pow_le_jetVanishingIdeal a (m + 1)) fun f hf ↦ ?_
    let b := Module.finBasis ℝ E
    rw [eq_sum_prod_coordSmooth_mul_taylorCoeffSmooth b hf]
    refine Ideal.sum_mem _ fun idx _ ↦ Ideal.mul_mem_right _ _ ?_
    have hprod := Ideal.prod_mem_prod (s := Finset.univ)
      (I := fun _ : Fin (m + 1) ↦ vanishingIdeal a)
      (x := fun r ↦ coordSmooth b a (idx r))
      fun r _ ↦ coordSmooth_mem_vanishingIdeal b a (idx r)
    simpa using hprod

/-- On finite-dimensional `E`, `f ∈ vanishingIdeal a ^ k` iff `iteratedFDeriv ℝ j f a = 0` for all
`j < k`. -/
theorem mem_vanishingIdeal_pow_iff {a : E} {k : ℕ} {f : smoothSubalgebra E} :
    f ∈ vanishingIdeal a ^ k ↔ ∀ j < k, iteratedFDeriv ℝ j (f : E → ℝ) a = 0 := by
  rw [vanishingIdeal_pow_eq_jetVanishingIdeal, mem_jetVanishingIdeal_iff]

end FiniteDimensional

end CoordinateHadamard

end ContDiff
