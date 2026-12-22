module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure
public import TauCeti.RingTheory.Polynomial.SymmetricPower

import PaperLib.Probability.FunctionalLimit.ConvergenceModes
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.Polynomial.SymmetricPower

/-!
# Complex Polynomial Logarithmic Potentials, Measurable Root Selection, and Root Localization

This module develops four reusable tools for complex polynomials and their empirical root
measures on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. **Measurable lexicographic root selection (`Polynomial.monicCoeffToRoots`,
   `Polynomial.polyRoots`, `Polynomial.polyEmpiricalMeasure`)**:
   via the elementary symmetric homeomorphism (`Sym.coeffHomeomorph`) and Lusin--Souslin
   (`ContinuousOn.measurableEmbedding`) on the Borel cone of lexicographically nondecreasing
   tuples in `Fin d → ℂ`, producing a Borel-measurable ordered enumeration of the roots
   (with multiplicity) of a complex polynomial from its coefficients and the corresponding
   empirical `ProbabilityMeasure ℂ`.
2. **Planar logarithmic potential distributional identity
   (`Polynomial.integral_log_norm_eval_mul_laplacian`,
   `Polynomial.integral_log_norm_div_mul_laplacian`)**:
   for any nonzero polynomial `p : ℂ[X]` and any compactly supported `C²` test function
   `φ : ℂ → ℝ`, `(2π)⁻¹ ∫ z, log ‖p.eval z‖ * Δ φ z = ∑ a ∈ p.roots, φ a`, yielding the
   exact potential representation for differences of empirical root measures of two polynomials.
3. **Weighted logarithmic-derivative root localization (Gauss--Lucas and circular variants)**:
   convex-hull and modulus bounds for roots of `∑ k, w k ∏_{j ≠ k} (X - Z j)` and its circular
   variant `∑ k, w k (Z k + X) ∏_{j ≠ k} (X - Z j)` under nonnegative weights with positive sum,
   plus unit-circle localization when `‖Z k‖ = 1`.
4. **Countable smooth test family for weak convergence on `ℂ`
   (`MeasureTheory.exists_countable_smoothCompactSupport_tendsto_probabilityMeasure`)**:
   reduces weak convergence of sequences (or filters) of `ProbabilityMeasure ℂ` to convergence
   against a fixed countable family of `C_c^∞(ℂ, ℝ)` functions.

## Main declarations

* `Polynomial.monicCoeffToRoots`, `Polynomial.monicCoeffToRoots_monotone`,
  `Polynomial.sym_ofFn_monicCoeffToRoots`, `Polynomial.multiset_monicCoeffToRoots`,
  `Polynomial.measurable_monicCoeffToRoots`: Borel-measurable lexicographic root selector for
  monic complex polynomials parameterized by lower coefficients.
* `Polynomial.polyRoots`, `Polynomial.polyEmpiricalMeasure`,
  `Polynomial.multiset_polyRoots_eq_roots`, `Polynomial.integral_polyEmpiricalMeasure`,
  `Polynomial.measurable_polyEmpiricalMeasure_of_coeffs`: Borel-measurable root tuples and
  empirical probability measures of fixed-degree polynomials.
* `Polynomial.integral_log_norm_eval_mul_laplacian`,
  `Polynomial.integral_log_norm_div_mul_laplacian`,
  `Polynomial.integral_polyEmpiricalMeasure_sub_eq_laplacian`: planar logarithmic potential
  distributional identities.
* `Polynomial.mem_convexHull_of_isRoot_weightedLogDeriv`,
  `Polynomial.norm_le_sup'_of_isRoot_weightedLogDeriv`,
  `Polynomial.norm_le_sup'_of_isRoot_circularWeightedLogDeriv`,
  `Polynomial.norm_eq_one_of_isRoot_circularWeightedLogDeriv`: generalized Gauss--Lucas and
  circular root localization.
* `MeasureTheory.exists_countable_smoothCompactSupport_tendsto_probabilityMeasure`: countable
  `C_c^∞(ℂ, ℝ)` convergence characterization on `ProbabilityMeasure ℂ`.
* `Polynomial.witness_monicCoeffToRoots_quadratic`,
  `Polynomial.witness_not_norm_le_sup'_of_signed_weights`: concrete non-vacuity and
  nonnegative-weight sharpness witnesses.

## References

* André Galligo, Joseph Najnudel, Truong Vu, *Anti-concentration applied to roots of randomized
  derivatives of polynomials*, arXiv:2404.12472 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators CompactlySupported ContDiff ENNReal Laplacian NNReal

namespace Polynomial

/-! ### 1. Measurable Lexicographic Root Selection -/

section RootSelection

private def lexComplexKey (z : ℂ) : ℝ ×ₗ ℝ :=
  toLex (z.re, z.im)

private lemma lexComplexKey_injective : Function.Injective lexComplexKey := by
  intro z w h
  have h' : (z.re, z.im) = (w.re, w.im) := toLex.injective h
  exact Complex.ext (congrArg Prod.fst h') (congrArg Prod.snd h')

private def lexRootCone (d : ℕ) : Set (Fin d → ℂ) :=
  {r : Fin d → ℂ | Monotone fun i ↦ lexComplexKey (r i)}

private lemma mem_lexRootCone_iff {d : ℕ} {r : Fin d → ℂ} :
    r ∈ lexRootCone d ↔
      ∀ i j : Fin d, i ≤ j →
        (r i).re < (r j).re ∨ ((r i).re = (r j).re ∧ (r i).im ≤ (r j).im) := by
  refine forall₃_congr fun i j _ ↦ ?_
  change toLex ((r i).re, (r i).im) ≤ toLex ((r j).re, (r j).im) ↔ _
  rw [Prod.Lex.toLex_le_toLex]

private lemma measurableSet_lexRootCone (d : ℕ) : MeasurableSet (lexRootCone d) := by
  have heq : lexRootCone d =
      ⋂ i : Fin d, ⋂ j : Fin d, ⋂ (_ : i ≤ j),
        ({r : Fin d → ℂ | (r i).re < (r j).re} ∪
          ({r : Fin d → ℂ | (r i).re = (r j).re} ∩
            {r : Fin d → ℂ | (r i).im ≤ (r j).im})) := by
    ext r
    simp only [mem_lexRootCone_iff, mem_iInter, mem_union, mem_inter_iff, Set.mem_ofPred_eq]
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    MeasurableSet.iInter fun _ ↦ MeasurableSet.union ?_ ?_
  · exact measurableSet_lt (Complex.continuous_re.comp (continuous_apply i)).measurable
      (Complex.continuous_re.comp (continuous_apply j)).measurable
  · exact (measurableSet_eq_fun (Complex.continuous_re.comp (continuous_apply i)).measurable
        (Complex.continuous_re.comp (continuous_apply j)).measurable).inter
      (measurableSet_le (Complex.continuous_im.comp (continuous_apply i)).measurable
        (Complex.continuous_im.comp (continuous_apply j)).measurable)

private noncomputable def coeffMapOfFn (d : ℕ) (r : Fin d → ℂ) : Fin d → ℂ :=
  Sym.coeffEquiv ℂ d (Sym.ofFn r)

private lemma continuous_coeffMapOfFn (d : ℕ) : Continuous (coeffMapOfFn d) :=
  Sym.continuous_coeffEquiv_comp_ofFn

private lemma injOn_coeffMapOfFn_lexRootCone (d : ℕ) :
    Set.InjOn (coeffMapOfFn d) (lexRootCone d) := by
  intro r₁ hr₁ r₂ hr₂ hEq
  have hsym : Sym.ofFn r₁ = Sym.ofFn r₂ := (Sym.coeffEquiv ℂ d).injective hEq
  obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.mp hsym
  have hkey₁ : Monotone (lexComplexKey ∘ r₁) := hr₁
  have hkey₂ : Monotone (lexComplexKey ∘ r₂) := hr₂
  have hs₁ : (lexComplexKey ∘ r₁) ∘ Tuple.sort (lexComplexKey ∘ r₁) = lexComplexKey ∘ r₁ := by
    rw [Tuple.sort_eq_refl_iff_monotone.mpr hkey₁]
    rfl
  have hs₂ : (lexComplexKey ∘ r₂) ∘ Tuple.sort (lexComplexKey ∘ r₂) = lexComplexKey ∘ r₂ := by
    rw [Tuple.sort_eq_refl_iff_monotone.mpr hkey₂]
    rfl
  have hcomp : (lexComplexKey ∘ r₁) ∘ σ = lexComplexKey ∘ r₂ := by
    funext i
    exact congrArg lexComplexKey (congrFun hσ i)
  have hsort : lexComplexKey ∘ r₁ = lexComplexKey ∘ r₂ := by
    calc lexComplexKey ∘ r₁
        = (lexComplexKey ∘ r₁) ∘ Tuple.sort (lexComplexKey ∘ r₁) := hs₁.symm
      _ = ((lexComplexKey ∘ r₁) ∘ σ) ∘ Tuple.sort ((lexComplexKey ∘ r₁) ∘ σ) :=
          (Tuple.comp_perm_comp_sort_eq_comp_sort (f := lexComplexKey ∘ r₁) (σ := σ)).symm
      _ = (lexComplexKey ∘ r₂) ∘ Tuple.sort (lexComplexKey ∘ r₂) := by rw [hcomp]
      _ = lexComplexKey ∘ r₂ := hs₂
  funext i
  exact lexComplexKey_injective (congrFun hsort i)

private lemma bijOn_coeffMapOfFn_lexRootCone (d : ℕ) :
    Set.BijOn (coeffMapOfFn d) (lexRootCone d) Set.univ := by
  refine ⟨fun _ _ ↦ Set.mem_univ _, injOn_coeffMapOfFn_lexRootCone d, fun a _ ↦ ?_⟩
  obtain ⟨r₀, hr₀⟩ := Sym.ofFn_surjective ((Sym.coeffEquiv ℂ d).symm a)
  let σ : Equiv.Perm (Fin d) := Tuple.sort (lexComplexKey ∘ r₀)
  refine ⟨r₀ ∘ σ, ?_, ?_⟩
  · exact Tuple.monotone_sort (lexComplexKey ∘ r₀)
  · rw [coeffMapOfFn, Sym.ofFn_comp_perm, hr₀, Equiv.apply_symm_apply]

private noncomputable def lexRootEquiv (d : ℕ) : lexRootCone d ≃ (Fin d → ℂ) :=
  ((bijOn_coeffMapOfFn_lexRootCone d).equiv (coeffMapOfFn d)).trans (Equiv.Set.univ (Fin d → ℂ))

/-- Canonical lexicographically nondecreasing root tuple of the monic degree-`d` polynomial
`TauCeti.Polynomial.monicOfCoeff a` with lower coefficients `a : Fin d → ℂ`. -/
noncomputable def monicCoeffToRoots (d : ℕ) (a : Fin d → ℂ) : Fin d → ℂ :=
  ((lexRootEquiv d).symm a).val

/-- `Polynomial.monicCoeffToRoots d a` is lexicographically nondecreasing. -/
theorem monicCoeffToRoots_monotone (d : ℕ) (a : Fin d → ℂ) :
    Monotone fun i ↦ toLex ((monicCoeffToRoots d a i).re, (monicCoeffToRoots d a i).im) :=
  ((lexRootEquiv d).symm a).property

/-- Recovering the unordered root tuple from `Polynomial.monicCoeffToRoots d a`. -/
@[simp, grind =]
theorem sym_ofFn_monicCoeffToRoots (d : ℕ) (a : Fin d → ℂ) :
    Sym.ofFn (monicCoeffToRoots d a) = (Sym.coeffEquiv ℂ d).symm a := by
  apply (Sym.coeffEquiv ℂ d).injective
  rw [Equiv.apply_symm_apply]
  change (lexRootEquiv d) ((lexRootEquiv d).symm a) = a
  exact (lexRootEquiv d).apply_symm_apply a

/-- Recovering the lower coefficients from `Polynomial.monicCoeffToRoots d a`. -/
theorem coeffEquiv_ofFn_monicCoeffToRoots (d : ℕ) (a : Fin d → ℂ) :
    Sym.coeffEquiv ℂ d (Sym.ofFn (monicCoeffToRoots d a)) = a := by
  rw [sym_ofFn_monicCoeffToRoots, Equiv.apply_symm_apply]

/-- The multiset of `Polynomial.monicCoeffToRoots d a` equals the root multiset of
`TauCeti.Polynomial.monicOfCoeff a`. -/
@[simp, grind =]
theorem multiset_monicCoeffToRoots (d : ℕ) (a : Fin d → ℂ) :
    Multiset.ofList (List.ofFn (monicCoeffToRoots d a)) =
      (TauCeti.Polynomial.monicOfCoeff a).roots := by
  have hcoe := congrArg (fun s : Sym ℂ d ↦ (s : Multiset ℂ)) (sym_ofFn_monicCoeffToRoots d a)
  simpa only [Sym.coe_ofFn, Sym.coeffEquiv_symm_apply] using hcoe

/-- Linear factorization of `TauCeti.Polynomial.monicOfCoeff a` along
`Polynomial.monicCoeffToRoots d a`. -/
theorem monicOfCoeff_eq_prod_monicCoeffToRoots (d : ℕ) (a : Fin d → ℂ) :
    TauCeti.Polynomial.monicOfCoeff a =
      ∏ i : Fin d, (X - C (monicCoeffToRoots d a i)) := by
  rw [← Sym.toMonic_ofFn, sym_ofFn_monicCoeffToRoots, Sym.toMonic_coeffEquiv_symm]

/-- Any lexicographically nondecreasing tuple `r : Fin d → ℂ` is recovered by applying
`Polynomial.monicCoeffToRoots d` to its elementary symmetric coefficients. -/
theorem monicCoeffToRoots_coeffEquiv_ofFn {d : ℕ} {r : Fin d → ℂ}
    (hr : Monotone fun i ↦ toLex ((r i).re, (r i).im)) :
    monicCoeffToRoots d (Sym.coeffEquiv ℂ d (Sym.ofFn r)) = r := by
  have hr_mem : r ∈ lexRootCone d := hr
  have h : lexRootEquiv d ⟨r, hr_mem⟩ = Sym.coeffEquiv ℂ d (Sym.ofFn r) := rfl
  exact congrArg Subtype.val (h ▸ (lexRootEquiv d).symm_apply_apply ⟨r, hr_mem⟩)

/-- `Polynomial.monicCoeffToRoots d` is Borel measurable on `Fin d → ℂ`. -/
@[fun_prop]
theorem measurable_monicCoeffToRoots (d : ℕ) : Measurable (monicCoeffToRoots d) := by
  have hemb : MeasurableEmbedding ((lexRootCone d).domRestrict (coeffMapOfFn d)) :=
    (continuous_coeffMapOfFn d).continuousOn.measurableEmbedding
      (measurableSet_lexRootCone d) (injOn_coeffMapOfFn_lexRootCone d)
  intro s hs
  have hpre : monicCoeffToRoots d ⁻¹' s =
      ((lexRootCone d).domRestrict (coeffMapOfFn d)) ''
        ((Subtype.val : lexRootCone d → Fin d → ℂ) ⁻¹' s) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_image, Set.domRestrict_apply]
    constructor
    · intro ha
      refine ⟨(lexRootEquiv d).symm a, ha, ?_⟩
      change (lexRootEquiv d) ((lexRootEquiv d).symm a) = a
      exact (lexRootEquiv d).apply_symm_apply a
    · rintro ⟨x, hx, hxa⟩
      have hxe : (lexRootEquiv d) x = a := hxa
      change ((lexRootEquiv d).symm a).val ∈ s
      rw [← hxe, (lexRootEquiv d).symm_apply_apply]
      exact hx
  rw [hpre]
  exact hemb.measurableSet_image.mpr (hs.preimage measurable_subtypeVal)

/-- Lexicographically ordered root tuple of a complex polynomial normalized by its degree-`d`
coefficient `p.coeff d`. When `p ≠ 0` and `p.natDegree = d`, its multiset equals `p.roots`. -/
@[expose] noncomputable def polyRoots (d : ℕ) (p : ℂ[X]) : Fin d → ℂ :=
  monicCoeffToRoots d (fun i : Fin d ↦ p.coeff i / p.coeff d)

/-- Definitional unfolding of `Polynomial.polyRoots`. -/
theorem polyRoots_def (d : ℕ) (p : ℂ[X]) :
    polyRoots d p = monicCoeffToRoots d (fun i : Fin d ↦ p.coeff i / p.coeff d) := rfl

private theorem monicOfCoeff_coeff_div_eq {d : ℕ} {p : ℂ[X]} (hp : p ≠ 0) (hdeg : p.natDegree = d) :
    TauCeti.Polynomial.monicOfCoeff (fun i : Fin d ↦ p.coeff i / p.coeff d) =
      C (p.coeff d)⁻¹ * p := by
  have hlc : p.coeff d ≠ 0 := by
    rw [← hdeg]
    exact leadingCoeff_ne_zero.mpr hp
  have hdeg' : (C (p.coeff d)⁻¹ * p).natDegree = d := by
    rw [natDegree_C_mul (inv_ne_zero hlc), hdeg]
  have hmonic : (C (p.coeff d)⁻¹ * p).Monic := by
    rw [Monic, leadingCoeff, hdeg', coeff_C_mul, inv_mul_cancel₀ hlc]
  have hco := TauCeti.Polynomial.monicOfCoeff_coeff hmonic hdeg'
  rw [← hco]
  congr 1
  ext i
  rw [coeff_C_mul, inv_mul_eq_div]

/-- When `p ≠ 0` has `natDegree = d`, `Polynomial.polyRoots d p` enumerates `p.roots` with
multiplicity. -/
@[simp]
theorem multiset_polyRoots_eq_roots {d : ℕ} {p : ℂ[X]} (hp : p ≠ 0) (hdeg : p.natDegree = d) :
    Multiset.ofList (List.ofFn (polyRoots d p)) = p.roots := by
  have hlc : p.coeff d ≠ 0 := by
    rw [← hdeg]
    exact leadingCoeff_ne_zero.mpr hp
  rw [polyRoots_def, multiset_monicCoeffToRoots, monicOfCoeff_coeff_div_eq hp hdeg,
    roots_C_mul _ (inv_ne_zero hlc)]

/-- Factorization of a nonzero degree-`d` polynomial along `Polynomial.polyRoots d p`. -/
theorem eq_C_coeff_mul_prod_polyRoots {d : ℕ} {p : ℂ[X]} (hp : p ≠ 0) (hdeg : p.natDegree = d) :
    p = C (p.coeff d) * ∏ i : Fin d, (X - C (polyRoots d p i)) := by
  have hlc : p.coeff d ≠ 0 := by
    rw [← hdeg]
    exact leadingCoeff_ne_zero.mpr hp
  have hmonic := monicOfCoeff_eq_prod_monicCoeffToRoots d (fun i : Fin d ↦ p.coeff i / p.coeff d)
  rw [monicOfCoeff_coeff_div_eq hp hdeg] at hmonic
  calc p = C (p.coeff d) * (C (p.coeff d)⁻¹ * p) := by
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hlc, map_one, one_mul]
    _ = C (p.coeff d) * ∏ i : Fin d, (X - C (polyRoots d p i)) := by
        rw [hmonic]; rfl

/-- Empirical probability measure of `Polynomial.polyRoots d p` for `d ≠ 0`. -/
@[expose] noncomputable def polyEmpiricalMeasure (d : ℕ) [NeZero d] (p : ℂ[X]) :
    ProbabilityMeasure ℂ :=
  TauCeti.Probability.empiricalMeasureOfFintype (polyRoots d p)

/-- Definitional unfolding of `Polynomial.polyEmpiricalMeasure`. -/
theorem polyEmpiricalMeasure_def (d : ℕ) [NeZero d] (p : ℂ[X]) :
    polyEmpiricalMeasure d p =
      TauCeti.Probability.empiricalMeasureOfFintype (polyRoots d p) := rfl

/-- Integrating any real function against `Polynomial.polyEmpiricalMeasure d p` averages over
`p.roots` when `p ≠ 0` and `p.natDegree = d`. -/
theorem integral_polyEmpiricalMeasure {d : ℕ} [NeZero d] {p : ℂ[X]} (hp : p ≠ 0)
    (hdeg : p.natDegree = d) (f : ℂ → ℝ) :
    ∫ z, f z ∂(polyEmpiricalMeasure d p : Measure ℂ) = (d : ℝ)⁻¹ * (p.roots.map f).sum := by
  rw [polyEmpiricalMeasure_def,
    ← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype,
    TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass f,
    Fintype.card_fin, smul_eq_mul]
  congr 1
  have hsum : ∑ i : Fin d, f (polyRoots d p i) =
      ((Multiset.ofList (List.ofFn (polyRoots d p))).map f).sum := by
    rw [← List.sum_ofFn, ← Multiset.sum_coe, Multiset.map_coe, List.map_ofFn]
    rfl
  rw [hsum, multiset_polyRoots_eq_roots hp hdeg]

/-- Measurability of `x ↦ polyRoots d (∑ i : Fin (d + 1), C (a x i) * X ^ i.val)` from a
measurable coefficient tuple `a : Ω → Fin (d + 1) → ℂ`. -/
@[fun_prop]
theorem measurable_polyRoots_of_coeffs {Ω : Type*} [MeasurableSpace Ω] (d : ℕ)
    {a : Ω → Fin (d + 1) → ℂ} (ha : Measurable a) :
    Measurable fun x ↦ polyRoots d (∑ i : Fin (d + 1), C (a x i) * X ^ (i : ℕ)) := by
  have hrew : (fun x ↦ polyRoots d (∑ i : Fin (d + 1), C (a x i) * X ^ (i : ℕ))) =
      monicCoeffToRoots d ∘
        (fun (x : Ω) (i : Fin d) ↦ a x i.castSucc / a x (Fin.last d)) := by
    funext x
    rw [Function.comp_apply, polyRoots_def]
    congr 1
    ext i
    have hcoeff (k : ℕ) (hk : k ≤ d) :
        (∑ j : Fin (d + 1), C (a x j) * X ^ (j : ℕ)).coeff k = a x ⟨k, by omega⟩ := by
      rw [← lcoeff_apply, map_sum, Finset.sum_eq_single ⟨k, by omega⟩]
      · simp
      · intro j _ hj
        have hne : (j : ℕ) ≠ k := fun h ↦ hj (Fin.ext h)
        simp [hne.symm]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hcoeff i.val i.isLt.le, hcoeff d le_rfl]
    rfl
  rw [hrew]
  refine (measurable_monicCoeffToRoots d).comp (measurable_pi_iff.2 fun i ↦ ?_)
  exact ((measurable_pi_apply (Fin.castSucc i)).comp ha).div
    ((measurable_pi_apply (Fin.last d)).comp ha)

/-- Measurability of `polyEmpiricalMeasure d` for coefficient-parameterized polynomials. -/
@[fun_prop]
theorem measurable_polyEmpiricalMeasure_of_coeffs {Ω : Type*} [MeasurableSpace Ω] (d : ℕ)
    [NeZero d] {a : Ω → Fin (d + 1) → ℂ} (ha : Measurable a) :
    Measurable fun x ↦
      polyEmpiricalMeasure d (∑ i : Fin (d + 1), C (a x i) * X ^ (i : ℕ)) := by
  simp_rw [polyEmpiricalMeasure_def]
  exact TauCeti.Probability.measurable_empiricalMeasureOfFintype.comp
    (measurable_polyRoots_of_coeffs d ha)

end RootSelection

/-! ### 2. Planar Logarithmic Potential Distributional Identity -/

section PlanarLaplacian

private lemma integrable_log_norm_sub_mul_laplacian {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) (a : ℂ) :
    Integrable fun z ↦ Real.log ‖z - a‖ * Δ φ z := by
  have hτ := TauCeti.integrable_laplacian_mul_planarNewtonianKernel_sub hφ hc a
  have hrew : (fun z ↦ Real.log ‖z - a‖ * Δ φ z) =
      fun z ↦ -(2 * Real.pi) * (Δ φ z * TauCeti.planarNewtonianKernel (z - a)) := by
    funext z
    rw [TauCeti.planarNewtonianKernel_def]
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    field_simp [hpi]
  rw [hrew]
  exact hτ.const_mul (-(2 * Real.pi))

private lemma integral_log_norm_sub_mul_laplacian {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) (a : ℂ) :
    (2 * Real.pi)⁻¹ * ∫ z, Real.log ‖z - a‖ * Δ φ z = φ a := by
  have hτ := TauCeti.integral_laplacian_mul_planarNewtonianKernel_sub hφ hc a
  have hrew : (fun z ↦ Δ φ z * TauCeti.planarNewtonianKernel (z - a)) =
      fun z ↦ -(2 * Real.pi)⁻¹ * (Real.log ‖z - a‖ * Δ φ z) := by
    funext z
    rw [TauCeti.planarNewtonianKernel_def]
    ring
  rw [hrew, integral_const_mul] at hτ
  linarith

private lemma norm_multiset_prod_complex (m : Multiset ℂ) :
    ‖m.prod‖ = (m.map norm).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih => simp [ih]

/-- **Planar logarithmic potential distributional identity for complex polynomials.**
For every nonzero `p : ℂ[X]` and every compactly supported `C²` function `φ : ℂ → ℝ`,
`z ↦ log ‖p.eval z‖ * Δ φ z` is integrable and
`(2π)⁻¹ ∫ z, log ‖p.eval z‖ * Δ φ z = ∑ a ∈ p.roots, φ a`. -/
theorem integral_log_norm_eval_mul_laplacian {p : ℂ[X]} (hp : p ≠ 0) {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    Integrable (fun z ↦ Real.log ‖p.eval z‖ * Δ φ z) ∧
      (2 * Real.pi)⁻¹ * ∫ z, Real.log ‖p.eval z‖ * Δ φ z = (p.roots.map φ).sum := by
  have hfac : p = C p.leadingCoeff * (p.roots.map fun a ↦ X - C a).prod :=
    (C_leadingCoeff_mul_prod_multiset_X_sub_C
      (splits_iff_card_roots.mp (IsAlgClosed.splits p))).symm
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hnull : ∀ᵐ z : ℂ ∂volume, ∀ a ∈ p.roots, z ≠ a := by
    have hfin : (p.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
    have hzero : volume (p.roots.toFinset : Set ℂ) = 0 := hfin.countable.measure_zero volume
    rw [ae_iff]
    refine measure_mono_null (fun z hz ↦ ?_) hzero
    push Not at hz
    obtain ⟨a, ha, rfl⟩ := hz
    exact Multiset.mem_toFinset.mpr ha
  have hae : (fun z ↦ Real.log ‖p.eval z‖ * Δ φ z) =ᵐ[volume]
      fun z ↦ Real.log ‖p.leadingCoeff‖ * Δ φ z +
        (p.roots.map fun a ↦ Real.log ‖z - a‖ * Δ φ z).sum := by
    filter_upwards [hnull] with z hz
    have hprod : p.eval z = p.leadingCoeff * (p.roots.map fun a ↦ z - a).prod := by
      nth_rw 1 [hfac]
      simp [eval_multiset_prod, Multiset.map_map]
    have hprod_ne : (p.roots.map fun a ↦ z - a).prod ≠ 0 := by
      intro h0
      rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
      obtain ⟨a, ha, ha0⟩ := h0
      exact hz a ha (sub_eq_zero.mp ha0)
    have hlog_prod : Real.log ‖(p.roots.map fun a ↦ z - a).prod‖ =
        (p.roots.map fun a ↦ Real.log ‖z - a‖).sum := by
      have hnorm : ‖(p.roots.map fun a ↦ z - a).prod‖ =
          (p.roots.map fun a ↦ ‖z - a‖).prod := by
        rw [norm_multiset_prod_complex, Multiset.map_map]
        rfl
      rw [hnorm, Real.log_multiset_prod]
      · simp [Multiset.map_map]
      · intro r hr
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hr
        exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hz a ha))
    rw [hprod, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hlc) (norm_ne_zero_iff.mpr hprod_ne),
      hlog_prod, add_mul, Multiset.sum_map_mul_right]
  have hΔ_int : Integrable (fun z ↦ Real.log ‖p.leadingCoeff‖ * Δ φ z) :=
    ((hφ.continuous_laplacian.integrable_of_hasCompactSupport hc.laplacian).const_mul _)
  have hΔ_zero : ∫ z, Real.log ‖p.leadingCoeff‖ * Δ φ z = 0 := by
    rw [integral_const_mul, TauCeti.integral_laplacian_eq_zero_of_hasCompactSupport hφ hc,
      mul_zero]
  let L := p.roots.toList
  have hL : (p.roots : Multiset ℂ) = L := (Multiset.coe_toList p.roots).symm
  have hsum_eval :
      (fun z ↦ (p.roots.map fun a ↦ Real.log ‖z - a‖ * Δ φ z).sum) =
        fun z ↦ ∑ i : Fin L.length, Real.log ‖z - L.get i‖ * Δ φ z := by
    funext z
    rw [hL, Multiset.map_coe, Multiset.sum_coe, ← List.sum_ofFn]
    congr 1
    exact List.ext_get (by simp) fun i hi₁ hi₂ ↦ by simp
  have hsum_int : Integrable (fun z ↦ (p.roots.map fun a ↦ Real.log ‖z - a‖ * Δ φ z).sum) := by
    rw [hsum_eval]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_log_norm_sub_mul_laplacian hφ hc _
  refine ⟨(hΔ_int.add hsum_int).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_add hΔ_int hsum_int, hΔ_zero, zero_add, hsum_eval,
    integral_finsetSum _ fun i _ ↦ integrable_log_norm_sub_mul_laplacian hφ hc _,
    Finset.mul_sum]
  have hfin_sum : (∑ i : Fin L.length, (2 * Real.pi)⁻¹ * ∫ z, Real.log ‖z - L.get i‖ * Δ φ z) =
      ∑ i : Fin L.length, φ (L.get i) :=
    Finset.sum_congr rfl fun i _ ↦ integral_log_norm_sub_mul_laplacian hφ hc (L.get i)
  rw [hfin_sum, hL, Multiset.map_coe, Multiset.sum_coe, ← List.sum_ofFn]
  congr 1
  exact List.ext_get (by simp) fun i hi₁ hi₂ ↦ by simp

/-- Difference of root sums of two nonzero polynomials `q` and `p` expressed via the planar
logarithmic potential of `q / p`. -/
theorem integral_log_norm_div_mul_laplacian {p q : ℂ[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    Integrable (fun z ↦ Real.log ‖q.eval z / p.eval z‖ * Δ φ z) ∧
      (2 * Real.pi)⁻¹ * ∫ z, Real.log ‖q.eval z / p.eval z‖ * Δ φ z =
        (q.roots.map φ).sum - (p.roots.map φ).sum := by
  have ⟨hip, hep⟩ := integral_log_norm_eval_mul_laplacian hp hφ hc
  have ⟨hiq, heq⟩ := integral_log_norm_eval_mul_laplacian hq hφ hc
  have hnull : ∀ᵐ z : ℂ ∂volume, p.eval z ≠ 0 ∧ q.eval z ≠ 0 := by
    have hfin : ((p.roots.toFinset ∪ q.roots.toFinset : Finset ℂ) : Set ℂ).Finite :=
      Finset.finite_toSet _
    have hzero : volume ((p.roots.toFinset ∪ q.roots.toFinset : Finset ℂ) : Set ℂ) = 0 :=
      hfin.countable.measure_zero volume
    rw [ae_iff]
    refine measure_mono_null (fun z hz ↦ ?_) hzero
    rw [Set.mem_ofPred_eq, not_and_or, not_ne_iff, not_ne_iff] at hz
    rcases hz with hpz | hqz
    · exact Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hpz))
    · exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((mem_roots hq).mpr hqz))
  have hae : (fun z ↦ Real.log ‖q.eval z / p.eval z‖ * Δ φ z) =ᵐ[volume]
      fun z ↦ Real.log ‖q.eval z‖ * Δ φ z - Real.log ‖p.eval z‖ * Δ φ z := by
    filter_upwards [hnull] with z ⟨hpz, hqz⟩
    rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr hqz) (norm_ne_zero_iff.mpr hpz), sub_mul]
  refine ⟨(hiq.sub hip).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_sub hiq hip, mul_sub, heq, hep]

/-- Difference of empirical root measure integrals of two nonzero polynomials `q` (degree `d'`)
and `p` (degree `d`) via `log ‖q / p‖ * Δ φ`. -/
theorem integral_polyEmpiricalMeasure_sub_eq_laplacian {d d' : ℕ} [NeZero d] [NeZero d']
    {p q : ℂ[X]} (hp : p ≠ 0) (hdp : p.natDegree = d) (hq : q ≠ 0) (hdq : q.natDegree = d')
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    ∫ z, φ z ∂(polyEmpiricalMeasure d' q : Measure ℂ) -
        ∫ z, φ z ∂(polyEmpiricalMeasure d p : Measure ℂ) =
      (((d : ℝ) - d') / (d' * d)) * (q.roots.map φ).sum +
        (2 * Real.pi * d)⁻¹ * ∫ z, Real.log ‖q.eval z / p.eval z‖ * Δ φ z := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hd' : (d' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d')
  have hlog := (integral_log_norm_div_mul_laplacian hp hq hφ hc).2
  rw [integral_polyEmpiricalMeasure hq hdq, integral_polyEmpiricalMeasure hp hdp,
    show (2 * Real.pi * d)⁻¹ * ∫ z, Real.log ‖q.eval z / p.eval z‖ * Δ φ z =
      (d : ℝ)⁻¹ * ((2 * Real.pi)⁻¹ * ∫ z, Real.log ‖q.eval z / p.eval z‖ * Δ φ z) by ring,
    hlog]
  field_simp [hd, hd']
  ring

end PlanarLaplacian

/-! ### 3. Weighted Logarithmic-Derivative Root Localization -/

section RootLocalization

/-- **Weighted Gauss--Lucas convex-hull localization**: if `w : Fin n → ℝ` are nonnegative weights
not all zero, then every root of `∑ k, C (w k : ℂ) * ∏ j ∈ univ.erase k, (X - C (Z j))` lies
in the real convex hull of `{Z j}`. -/
theorem mem_convexHull_of_isRoot_weightedLogDeriv {n : ℕ} (Z : Fin n → ℂ) {w : Fin n → ℝ}
    (hw : ∀ k, 0 ≤ w k) (hw_pos : ∃ k, 0 < w k) {z : ℂ}
    (hroot : (∑ k : Fin n, C (w k : ℂ) * ∏ j ∈ Finset.univ.erase k, (X - C (Z j))).IsRoot z) :
    z ∈ convexHull ℝ (Set.range Z) := by
  classical
  by_cases hmem : ∃ k, z = Z k
  · obtain ⟨k, rfl⟩ := hmem
    exact subset_convexHull ℝ (Set.range Z) ⟨k, rfl⟩
  push Not at hmem
  have hev : (∑ k : Fin n, (w k : ℂ) * ∏ j ∈ Finset.univ.erase k, (z - Z j)) = 0 := by
    simpa [IsRoot.def, eval_finsetSum, eval_prod] using hroot
  have hprod_ne : (∏ j : Fin n, (z - Z j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hmem j)
  have hsum_div : (∑ k : Fin n, (w k : ℂ) / (z - Z k)) = 0 := by
    have hmul : (∏ j : Fin n, (z - Z j)) * (∑ k : Fin n, (w k : ℂ) / (z - Z k)) = 0 := by
      rw [Finset.mul_sum, ← hev]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ z - Z j) (Finset.mem_univ k)]
      have hzk : z - Z k ≠ 0 := sub_ne_zero.mpr (hmem k)
      field_simp [hzk]
    exact (mul_eq_zero.mp hmul).resolve_left hprod_ne
  let α : Fin n → ℝ := fun k ↦ w k / ‖z - Z k‖ ^ 2
  have hα_nonneg : ∀ k, 0 ≤ α k := fun k ↦ div_nonneg (hw k) (sq_nonneg _)
  have hα_pos : 0 < ∑ k : Fin n, α k := by
    obtain ⟨k₀, hk₀⟩ := hw_pos
    refine Finset.sum_pos' (fun k _ ↦ hα_nonneg k) ⟨k₀, Finset.mem_univ k₀, ?_⟩
    exact div_pos hk₀ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hmem k₀))))
  have hbar : (∑ k : Fin n, (α k : ℂ) * (z - Z k)) = 0 := by
    have hconj := congrArg star hsum_div
    rw [star_zero, star_sum] at hconj
    rw [← hconj]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hzk : z - Z k ≠ 0 := sub_ne_zero.mpr (hmem k)
    have hnormSq : (star (z - Z k) * (z - Z k)) = ((‖z - Z k‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    have hst : star (z - Z k) ≠ 0 := star_ne_zero.mpr hzk
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal]
    dsimp only [α]
    rw [Complex.ofReal_div, ← hnormSq]
    change (w k : ℂ) / (star (z - Z k) * (z - Z k)) * (z - Z k) = (w k : ℂ) / star (z - Z k)
    field_simp [hzk, hst]
  have hsum_z : (∑ k : Fin n, α k) • z = ∑ k : Fin n, α k • Z k := by
    simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at hbar
    have hleft : (∑ k : Fin n, (α k : ℂ) * z) = (∑ k : Fin n, α k) • z := by
      rw [← Finset.sum_mul]
      simp [Complex.real_smul]
    have hright : (∑ k : Fin n, (α k : ℂ) * Z k) = ∑ k : Fin n, α k • Z k := by
      refine Finset.sum_congr rfl fun k _ ↦ by simp [Complex.real_smul]
    rw [hleft, hright] at hbar
    exact hbar
  let S := ∑ k : Fin n, α k
  let wt : Fin n → ℝ := fun k ↦ α k / S
  have hwt_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin n)), 0 ≤ wt k := fun k _ ↦
    div_nonneg (hα_nonneg k) hα_pos.le
  have hwt_sum : ∑ k ∈ (Finset.univ : Finset (Fin n)), wt k = 1 := by
    simp only [wt, ← Finset.sum_div]
    exact div_self hα_pos.ne'
  have hz_eq : z = Finset.univ.centerMass wt Z := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hwt_sum]
    have hdiv := congrArg (fun u : ℂ ↦ S⁻¹ • u) hsum_z
    simpa only [S, smul_smul, inv_mul_cancel₀ hα_pos.ne', one_smul, Finset.smul_sum, wt,
      div_eq_inv_mul] using hdiv
  rw [hz_eq]
  exact Finset.centerMass_mem_convexHull _ hwt_nonneg (by rw [hwt_sum]; exact zero_lt_one)
    fun k _ ↦ ⟨k, rfl⟩

/-- **Weighted Gauss--Lucas modulus bound**: if `w : Fin n → ℝ` are nonnegative with `∃ k, 0 < w k`,
then every root of `∑ k, C (w k : ℂ) * ∏ j ∈ univ.erase k, (X - C (Z j))` has modulus at most
`max_k ‖Z k‖`. -/
theorem norm_le_sup'_of_isRoot_weightedLogDeriv {n : ℕ} [NeZero n] (Z : Fin n → ℂ)
    {w : Fin n → ℝ} (hw : ∀ k, 0 ≤ w k) (hw_pos : ∃ k, 0 < w k) {z : ℂ}
    (hroot : (∑ k : Fin n, C (w k : ℂ) * ∏ j ∈ Finset.univ.erase k, (X - C (Z j))).IsRoot z) :
    ‖z‖ ≤ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ ‖Z k‖) := by
  have hz := mem_convexHull_of_isRoot_weightedLogDeriv Z hw hw_pos hroot
  set R := Finset.univ.sup' Finset.univ_nonempty (fun k ↦ ‖Z k‖)
  have hsub : Set.range Z ⊆ closedBall (0 : ℂ) R := by
    rintro _ ⟨k, rfl⟩
    exact mem_closedBall_zero_iff.mpr (Finset.le_sup' (fun j ↦ ‖Z j‖) (Finset.mem_univ k))
  have hmem : z ∈ closedBall (0 : ℂ) R :=
    (convex_closedBall (0 : ℂ) R).convexHull_subset_iff.mpr hsub hz
  exact mem_closedBall_zero_iff.mp hmem

/-- **Mobius real-part identity**: for `z ≠ a`, `Re ((z + a) / (z - a)) = (‖z‖² - ‖a‖²) / ‖z - a‖²`.
-/
theorem re_add_div_sub_complex (z a : ℂ) (h : z ≠ a) :
    ((z + a) / (z - a)).re = (‖z‖ ^ 2 - ‖a‖ ^ 2) / ‖z - a‖ ^ 2 := by
  have hne : ‖z - a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
  rw [eq_div_iff hne, Complex.div_re, Complex.normSq_eq_norm_sq, ← add_div, div_mul_cancel₀ _ hne,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

/-- For `‖z‖ > max_k ‖Z k‖` and nonnegative weights not all zero,
`Re (∑ k, w k * (z + Z k) / (z - Z k)) > 0`. -/
theorem re_circularSum_pos_of_sup'_lt {n : ℕ} [NeZero n] (Z : Fin n → ℂ) {w : Fin n → ℝ}
    (hw : ∀ k, 0 ≤ w k) (hw_pos : ∃ k, 0 < w k) {z : ℂ}
    (hz : Finset.univ.sup' Finset.univ_nonempty (fun k ↦ ‖Z k‖) < ‖z‖) :
    0 < (∑ k : Fin n, (w k : ℂ) * ((z + Z k) / (z - Z k))).re := by
  have hne (k : Fin n) : z ≠ Z k := by
    intro hEq
    have hk := Finset.le_sup' (fun j ↦ ‖Z j‖) (Finset.mem_univ k)
    rw [← hEq] at hk
    linarith
  have hre : (∑ k : Fin n, (w k : ℂ) * ((z + Z k) / (z - Z k))).re =
      ∑ k : Fin n, w k * ((‖z‖ ^ 2 - ‖Z k‖ ^ 2) / ‖z - Z k‖ ^ 2) := by
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [re_add_div_sub_complex z (Z k) (hne k)]
  rw [hre]
  obtain ⟨k₀, hk₀⟩ := hw_pos
  have hterm (k : Fin n) : 0 ≤ w k * ((‖z‖ ^ 2 - ‖Z k‖ ^ 2) / ‖z - Z k‖ ^ 2) := by
    have hk : ‖Z k‖ < ‖z‖ :=
      lt_of_le_of_lt (Finset.le_sup' (fun j ↦ ‖Z j‖) (Finset.mem_univ k)) hz
    have hsq : ‖Z k‖ ^ 2 < ‖z‖ ^ 2 := by nlinarith [norm_nonneg (Z k)]
    exact mul_nonneg (hw k) (div_nonneg (sub_nonneg.mpr hsq.le) (sq_nonneg _))
  refine Finset.sum_pos' (fun k _ ↦ hterm k) ⟨k₀, Finset.mem_univ k₀, ?_⟩
  have hk0_lt : ‖Z k₀‖ < ‖z‖ :=
    lt_of_le_of_lt (Finset.le_sup' (fun j ↦ ‖Z j‖) (Finset.mem_univ k₀)) hz
  have hsq : ‖Z k₀‖ ^ 2 < ‖z‖ ^ 2 := by nlinarith [norm_nonneg (Z k₀)]
  exact mul_pos hk₀ (div_pos (sub_pos.mpr hsq) (sq_pos_of_pos (norm_pos_iff.mpr
    (sub_ne_zero.mpr (hne k₀)))))

/-- **Circular weighted root modulus bound**: every root of
`∑ k, C (w k : ℂ) * (C (Z k) + X) * ∏ j ∈ univ.erase k, (X - C (Z j))` under nonnegative weights
not all zero has modulus at most `max_k ‖Z k‖`. -/
theorem norm_le_sup'_of_isRoot_circularWeightedLogDeriv {n : ℕ} [NeZero n] (Z : Fin n → ℂ)
    {w : Fin n → ℝ} (hw : ∀ k, 0 ≤ w k) (hw_pos : ∃ k, 0 < w k) {z : ℂ}
    (hroot : (∑ k : Fin n,
      C (w k : ℂ) * (C (Z k) + X) * ∏ j ∈ Finset.univ.erase k, (X - C (Z j))).IsRoot z) :
    ‖z‖ ≤ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ ‖Z k‖) := by
  classical
  by_contra hgt
  push Not at hgt
  have hne (k : Fin n) : z ≠ Z k := by
    intro hEq
    have hk := Finset.le_sup' (fun j ↦ ‖Z j‖) (Finset.mem_univ k)
    rw [← hEq] at hk
    linarith
  have hev : (∑ k : Fin n, (w k : ℂ) * (Z k + z) *
      ∏ j ∈ Finset.univ.erase k, (z - Z j)) = 0 := by
    simpa [IsRoot.def, eval_finsetSum, eval_prod] using hroot
  have hprod_ne : (∏ j : Fin n, (z - Z j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hne j)
  have hsum0 : (∑ k : Fin n, (w k : ℂ) * ((z + Z k) / (z - Z k))) = 0 := by
    have hmul : (∏ j : Fin n, (z - Z j)) *
        (∑ k : Fin n, (w k : ℂ) * ((z + Z k) / (z - Z k))) = 0 := by
      rw [Finset.mul_sum, ← hev]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ z - Z j) (Finset.mem_univ k)]
      have hzk : z - Z k ≠ 0 := sub_ne_zero.mpr (hne k)
      field_simp [hzk]
      ring
    exact (mul_eq_zero.mp hmul).resolve_left hprod_ne
  have hpos := re_circularSum_pos_of_sup'_lt Z hw hw_pos hgt
  rw [hsum0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- **Unit-circle invariance for the circular randomized derivative**: if every `Z k` has modulus
`1` and `w k ≥ 0` are not all zero, then every root of the circular randomized derivative also lies
on the unit circle `‖z‖ = 1`. -/
theorem norm_eq_one_of_isRoot_circularWeightedLogDeriv {n : ℕ} [NeZero n] {Z : Fin n → ℂ}
    (hZ : ∀ k, ‖Z k‖ = 1) {w : Fin n → ℝ} (hw : ∀ k, 0 ≤ w k) (hw_pos : ∃ k, 0 < w k)
    {z : ℂ} (hroot : (∑ k : Fin n,
      C (w k : ℂ) * (C (Z k) + X) * ∏ j ∈ Finset.univ.erase k, (X - C (Z j))).IsRoot z) :
    ‖z‖ = 1 := by
  classical
  have hle : ‖z‖ ≤ 1 := by
    have h1 := norm_le_sup'_of_isRoot_circularWeightedLogDeriv Z hw hw_pos hroot
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun k ↦ ‖Z k‖) = 1 := by
      refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ (hZ k).le) ?_
      obtain ⟨k₀, _⟩ := hw_pos
      exact (hZ k₀).symm.le.trans (Finset.le_sup' (fun k ↦ ‖Z k‖) (Finset.mem_univ k₀))
    rwa [hsup] at h1
  refine le_antisymm hle ?_
  by_contra hlt
  push Not at hlt
  have hne (k : Fin n) : z ≠ Z k := fun hEq ↦ by linarith [hZ k, hEq ▸ hlt]
  have hev : (∑ k : Fin n, (w k : ℂ) * (Z k + z) *
      ∏ j ∈ Finset.univ.erase k, (z - Z j)) = 0 := by
    simpa [IsRoot.def, eval_finsetSum, eval_prod] using hroot
  have hprod_ne : (∏ j : Fin n, (z - Z j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hne j)
  have hsum0 : (∑ k : Fin n, (w k : ℂ) * ((z + Z k) / (z - Z k))) = 0 := by
    have hmul : (∏ j : Fin n, (z - Z j)) *
        (∑ k : Fin n, (w k : ℂ) * ((z + Z k) / (z - Z k))) = 0 := by
      rw [Finset.mul_sum, ← hev]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ z - Z j) (Finset.mem_univ k)]
      have hzk : z - Z k ≠ 0 := sub_ne_zero.mpr (hne k)
      field_simp [hzk]
      ring
    exact (mul_eq_zero.mp hmul).resolve_left hprod_ne
  have hre : (∑ k : Fin n, (w k : ℂ) * ((z + Z k) / (z - Z k))).re =
      ∑ k : Fin n, w k * ((‖z‖ ^ 2 - 1) / ‖z - Z k‖ ^ 2) := by
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [re_add_div_sub_complex z (Z k) (hne k), hZ k, one_pow]
  have hneg : (∑ k : Fin n, (w k : ℂ) * ((z + Z k) / (z - Z k))).re < 0 := by
    rw [hre]
    obtain ⟨k₀, hk₀⟩ := hw_pos
    have hsq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    refine Finset.sum_neg' (fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (hw k)
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsq.le) (sq_nonneg _)))
      ⟨k₀, Finset.mem_univ k₀, mul_neg_of_pos_of_neg hk₀
        (div_neg_of_neg_of_pos (sub_neg.mpr hsq) (sq_pos_of_pos
          (norm_pos_iff.mpr (sub_ne_zero.mpr (hne k₀)))))⟩
  rw [hsum0, Complex.zero_re] at hneg
  exact lt_irrefl 0 hneg

end RootLocalization

end Polynomial

/-! ### 4. Countable Smooth Compactly Supported Test Family on `ℂ` -/

namespace MeasureTheory

section CountableSmoothTests

private noncomputable def smoothBallCutoff (R : ℕ) : C_c(ℂ, ℝ) where
  toFun z := Real.smoothTransition ((R + 1 : ℝ) ^ 2 - ‖z‖ ^ 2)
  continuous_toFun := Real.smoothTransition.continuous.comp
    (continuous_const.sub (continuous_norm.pow 2))
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (R + 1)) ?_
    intro z hz
    rw [Function.mem_support] at hz
    by_contra hmem
    rw [mem_closedBall_zero_iff, not_le] at hmem
    have hle : (R + 1 : ℝ) ^ 2 - ‖z‖ ^ 2 ≤ 0 := by
      have : (R + 1 : ℝ) ^ 2 < ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      linarith
    exact hz (Real.smoothTransition.zero_of_nonpos hle)

private lemma smoothBallCutoff_contDiff (R : ℕ) : ContDiff ℝ ∞ (smoothBallCutoff R) := by
  have hnormSq : ContDiff ℝ ∞ (fun z : ℂ ↦ ‖z‖ ^ 2) := by
    have heq : (fun z : ℂ ↦ ‖z‖ ^ 2) = fun z : ℂ ↦ z.re ^ 2 + z.im ^ 2 := by
      funext z
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    rw [heq]
    exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)
  exact Real.smoothTransition.contDiff.comp ((contDiff_const (c := (R + 1 : ℝ) ^ 2)).sub hnormSq)

private lemma smoothBallCutoff_eq_one {R : ℕ} {z : ℂ} (hz : ‖z‖ ≤ R) :
    smoothBallCutoff R z = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have hsq : ‖z‖ ^ 2 ≤ (R : ℝ) ^ 2 := by nlinarith [norm_nonneg z]
  nlinarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]

private lemma smoothBallCutoff_mem_Icc (R : ℕ) (z : ℂ) :
    smoothBallCutoff R z ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private noncomputable def evalRatTermList (L : List ((ℕ × ℕ) × ℚ)) (z : ℂ) : ℝ :=
  (L.map fun ((a, b), q) ↦ (q : ℝ) * z.re ^ a * z.im ^ b).sum

private lemma evalRatTermList_contDiff (L : List ((ℕ × ℕ) × ℚ)) :
    ContDiff ℝ ∞ (evalRatTermList L) := by
  induction L with
  | nil =>
    have hzero : evalRatTermList [] = fun _ ↦ 0 := rfl
    rw [hzero]
    exact contDiff_const
  | cons hd tl ih =>
    rcases hd with ⟨⟨a, b⟩, q⟩
    have hcons : evalRatTermList (((a, b), q) :: tl) =
        fun z : ℂ ↦ (q : ℝ) * z.re ^ a * z.im ^ b + evalRatTermList tl z := by
      funext z
      change ((q : ℝ) * z.re ^ a * z.im ^ b +
        (tl.map fun ((a', b'), q') ↦ (q' : ℝ) * z.re ^ a' * z.im ^ b').sum) = _
      rfl
    rw [hcons]
    exact ((contDiff_const.mul (Complex.reCLM.contDiff.pow a)).mul
      (Complex.imCLM.contDiff.pow b)).add ih

private noncomputable def smoothTestFn (p : ℕ × List ((ℕ × ℕ) × ℚ)) : C_c(ℂ, ℝ) where
  toFun z := smoothBallCutoff p.1 z * evalRatTermList p.2 z
  continuous_toFun :=
    (smoothBallCutoff p.1).continuous.mul (evalRatTermList_contDiff p.2).continuous
  hasCompactSupport' := (smoothBallCutoff p.1).hasCompactSupport.mul_right

private lemma smoothTestFn_contDiff (p : ℕ × List ((ℕ × ℕ) × ℚ)) :
    ContDiff ℝ ∞ (smoothTestFn p) :=
  (smoothBallCutoff_contDiff p.1).mul (evalRatTermList_contDiff p.2)

private lemma approx_evalRatTermList_on_closedBall (R : ℕ) (f : C(ℂ, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : List ((ℕ × ℕ) × ℚ), ∀ z ∈ closedBall (0 : ℂ) (R + 1),
      |f z - evalRatTermList L z| < ε := by
  let K := closedBall (0 : ℂ) (R + 1)
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 (R + 1))
  let φ_re : C(K, ℝ) := ⟨fun z ↦ (z : ℂ).re, Complex.continuous_re.comp continuous_subtypeVal⟩
  let φ_im : C(K, ℝ) := ⟨fun z ↦ (z : ℂ).im, Complex.continuous_im.comp continuous_subtypeVal⟩
  let A : Subalgebra ℝ C(K, ℝ) := Algebra.adjoin ℝ {φ_re, φ_im}
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    by_cases hre : (x : ℂ).re = (y : ℂ).re
    · refine ⟨φ_im, ⟨φ_im, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
        rfl⟩, fun him ↦ hxy (Subtype.ext (Complex.ext hre him))⟩
    · refine ⟨φ_re, ⟨φ_re, Algebra.subset_adjoin (Set.mem_insert _ _), rfl⟩, hre⟩
  have hdense := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  let fK : C(K, ℝ) := f.restrict K
  have hmem : fK ∈ (A.topologicalClosure : Set C(K, ℝ)) := hdense ▸ Set.mem_univ fK
  rw [Subalgebra.topologicalClosure_coe, Metric.mem_closure_iff] at hmem
  obtain ⟨g, hgA, hg_dist⟩ := hmem (ε / 2) (half_pos hε)
  have hex_real : ∃ Q : MvPolynomial (Fin 2) ℝ,
      ∀ z : K, g z = MvPolynomial.eval ![φ_re z, φ_im z] Q := by
    have hrec : ∀ h ∈ A, ∃ Q : MvPolynomial (Fin 2) ℝ,
        ∀ z : K, h z = MvPolynomial.eval ![φ_re z, φ_im z] Q := by
      intro h hh
      induction hh using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with rfl | rfl
        · refine ⟨MvPolynomial.X 0, fun z ↦ by simp⟩
        · refine ⟨MvPolynomial.X 1, fun z ↦ by simp⟩
      | algebraMap r =>
        refine ⟨MvPolynomial.C r, fun z ↦ by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨Qx, hQx⟩ := hx
        obtain ⟨Qy, hQy⟩ := hy
        refine ⟨Qx + Qy, fun z ↦ by simp [hQx z, hQy z]⟩
      | mul x y _ _ hx hy =>
        obtain ⟨Qx, hQx⟩ := hx
        obtain ⟨Qy, hQy⟩ := hy
        refine ⟨Qx * Qy, fun z ↦ by simp [hQx z, hQy z]⟩
    exact hrec g hgA
  obtain ⟨Q, hQ⟩ := hex_real
  let M_list := Q.support.toList
  let B : ℝ := ∑ m ∈ Q.support, ((R + 1 : ℝ) + 1) ^ (m 0 + m 1)
  have hB : 0 < B + 1 := by
    have : 0 ≤ B := Finset.sum_nonneg fun m _ ↦ pow_nonneg (by positivity) _
    linarith
  let δ : ℝ := (ε / 2) / (B + 1)
  have hδ : 0 < δ := div_pos (half_pos hε) hB
  choose ratCoeff hratCoeff using fun m : Fin 2 →₀ ℕ ↦
    exists_rat_btwn (show Q.coeff m - δ < Q.coeff m + δ by linarith)
  let L : List ((ℕ × ℕ) × ℚ) := M_list.map fun m ↦ ((m 0, m 1), ratCoeff m)
  refine ⟨L, fun z hz ↦ ?_⟩
  have hK_norm : |z.re| ≤ R + 1 ∧ |z.im| ≤ R + 1 := by
    have hnz : ‖z‖ ≤ R + 1 := mem_closedBall_zero_iff.mp hz
    exact ⟨(Complex.abs_re_le_norm z).trans hnz, (Complex.abs_im_le_norm z).trans hnz⟩
  have hfg : |f z - g ⟨z, hz⟩| < ε / 2 := by
    have := ContinuousMap.dist_apply_le_dist (f := fK) (g := g) ⟨z, hz⟩
    rw [Real.dist_eq] at this
    exact lt_of_le_of_lt this hg_dist
  have hdiff : |g ⟨z, hz⟩ - evalRatTermList L z| ≤
      ∑ m ∈ Q.support, δ * ((R + 1 : ℝ) + 1) ^ (m 0 + m 1) := by
    have hg_eq : g ⟨z, hz⟩ = ∑ m ∈ Q.support, Q.coeff m * (z.re ^ m 0 * z.im ^ m 1) := by
      rw [hQ ⟨z, hz⟩, MvPolynomial.eval_eq']
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [Fin.prod_univ_two, φ_re, φ_im]
    have hL_eq : evalRatTermList L z =
        ∑ m ∈ Q.support, (ratCoeff m : ℝ) * (z.re ^ m 0 * z.im ^ m 1) := by
      simp only [evalRatTermList, L, M_list, List.map_map, Function.comp_def]
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList, Finset.sum_eq_multiset_sum]
      congr 1
      refine Multiset.map_congr rfl fun m _ ↦ by ring
    rw [hg_eq, hL_eq, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [← sub_mul, abs_mul, abs_mul, abs_pow, abs_pow]
    have hc_le : |Q.coeff m - (ratCoeff m : ℝ)| ≤ δ := by
      have ⟨h1, h2⟩ := hratCoeff m
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hp_le : |z.re| ^ m 0 * |z.im| ^ m 1 ≤ ((R + 1 : ℝ) + 1) ^ (m 0 + m 1) := by
      rw [pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (by linarith [hK_norm.1]) _)
        (pow_le_pow_left₀ (abs_nonneg _) (by linarith [hK_norm.2]) _)
        (pow_nonneg (abs_nonneg _) _) (pow_nonneg (by positivity) _)
    exact mul_le_mul hc_le hp_le (mul_nonneg (pow_nonneg (abs_nonneg _) _)
      (pow_nonneg (abs_nonneg _) _)) hδ.le
  have hsum_δ : (∑ m ∈ Q.support, δ * ((R + 1 : ℝ) + 1) ^ (m 0 + m 1)) < ε / 2 := by
    rw [← Finset.mul_sum]
    change δ * B < ε / 2
    rw [show δ * B = (ε / 2) * (B / (B + 1)) by dsimp only [δ]; ring]
    have hfrac : B / (B + 1) < 1 := (div_lt_one hB).mpr (lt_add_one B)
    nlinarith [half_pos hε]
  calc |f z - evalRatTermList L z|
      ≤ |f z - g ⟨z, hz⟩| + |g ⟨z, hz⟩ - evalRatTermList L z| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hfg (lt_of_le_of_lt hdiff hsum_δ)
    _ = ε := add_halves ε

/-- **Countable `C_c^∞(ℂ, ℝ)` convergence characterization on `ProbabilityMeasure ℂ`**:
there exists a sequence `Φ : ℕ → C_c(ℂ, ℝ)` of infinitely differentiable compactly supported test
functions such that a family of Borel probability measures on `ℂ` converges weakly to `μ` along a
filter `l` if and only if its integrals against every `Φ m` converge to `∫ Φ m dμ`. -/
theorem exists_countable_smoothCompactSupport_tendsto_probabilityMeasure :
    ∃ Φ : ℕ → C_c(ℂ, ℝ), (∀ m, ContDiff ℝ ∞ (Φ m)) ∧
      ∀ {ι : Type*} (l : Filter ι) (νs : ι → ProbabilityMeasure ℂ) (μ : ProbabilityMeasure ℂ),
        Tendsto νs l (𝓝 μ) ↔
          ∀ m : ℕ, Tendsto (fun i ↦ ∫ z, Φ m z ∂(νs i : Measure ℂ)) l
            (𝓝 (∫ z, Φ m z ∂(μ : Measure ℂ))) := by
  let Φ : ℕ → C_c(ℂ, ℝ) := fun m ↦
    match (Encodable.decode (α := ℕ × List ((ℕ × ℕ) × ℚ)) m) with
    | some p => smoothTestFn p
    | none => 0
  refine ⟨Φ, fun m ↦ ?_, fun l νs μ ↦ ⟨fun h m ↦ ?_, fun h ↦ ?_⟩⟩
  · dsimp only [Φ]
    cases Encodable.decode (α := ℕ × List ((ℕ × ℕ) × ℚ)) m with
    | none => exact contDiff_const (c := (0 : ℝ))
    | some p => exact smoothTestFn_contDiff p
  · exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h)
      (Φ m).toBoundedContinuousFunction
  · have _ : IsProbabilityMeasure (μ : Measure ℂ) := μ.prop
    have _ (i : _) : IsProbabilityMeasure (νs i : Measure ℂ) := (νs i).prop
    rw [tendsto_probabilityMeasure_iff_tendstoVaguely, tendstoVaguely_iff]
    refine ⟨inferInstance, Eventually.of_forall fun _ ↦ inferInstance, fun f ↦ ?_⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨R, hR⟩ := f.hasCompactSupport.isBounded.subset_closedBall (0 : ℂ)
    let Rnat : ℕ := Nat.ceil (max R 0)
    have hRnat : tsupport f ⊆ closedBall (0 : ℂ) Rnat := by
      refine hR.trans (closedBall_subset_closedBall ?_)
      exact (le_max_left R 0).trans (Nat.le_ceil _)
    obtain ⟨L, hL⟩ :=
      approx_evalRatTermList_on_closedBall Rnat f.toContinuousMap (by positivity : 0 < ε / 3)
    let p : ℕ × List ((ℕ × ℕ) × ℚ) := (Rnat, L)
    let m : ℕ := Encodable.encode p
    have hΦm : Φ m = smoothTestFn p := by
      dsimp only [Φ, m]
      rw [Encodable.encodek]
    have hsup_err : ∀ z : ℂ, |f z - Φ m z| ≤ ε / 3 := fun z ↦ by
      rw [hΦm]
      change |f z - smoothBallCutoff Rnat z * evalRatTermList L z| ≤ ε / 3
      by_cases hz : z ∈ closedBall (0 : ℂ) (Rnat + 1)
      · have hcutoff : smoothBallCutoff Rnat z * f z = f z := by
          by_cases hzs : z ∈ tsupport f
          · have hnz : ‖z‖ ≤ Rnat := mem_closedBall_zero_iff.mp (hRnat hzs)
            rw [smoothBallCutoff_eq_one hnz, one_mul]
          · rw [image_eq_zero_of_notMem_tsupport hzs, mul_zero]
        rw [← hcutoff, ← mul_sub, abs_mul]
        have hIcc := smoothBallCutoff_mem_Icc Rnat z
        rw [abs_of_nonneg hIcc.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hIcc.2).trans (hL z hz).le
      · have hfz0 : f z = 0 := image_eq_zero_of_notMem_tsupport fun hzs ↦
          hz (closedBall_subset_closedBall (le_add_of_nonneg_right zero_le_one) (hRnat hzs))
        have hnz : (Rnat + 1 : ℝ) < ‖z‖ := by simpa [mem_closedBall_zero_iff] using hz
        have hχ0 : smoothBallCutoff Rnat z = 0 := by
          refine Real.smoothTransition.zero_of_nonpos ?_
          have : (Rnat + 1 : ℝ) ^ 2 < ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
          linarith
        rw [hfz0, hχ0, zero_mul, sub_zero, abs_zero]
        positivity
    have hint_err (ν : ProbabilityMeasure ℂ) :
        |∫ z, f z ∂(ν : Measure ℂ) - ∫ z, Φ m z ∂(ν : Measure ℂ)| ≤ ε / 3 := by
      have _ : IsProbabilityMeasure (ν : Measure ℂ) := ν.prop
      have hf_int : Integrable f (ν : Measure ℂ) := f.toBoundedContinuousFunction.integrable _
      have hΦ_int : Integrable (Φ m) (ν : Measure ℂ) :=
        (Φ m).toBoundedContinuousFunction.integrable _
      rw [← integral_sub hf_int hΦ_int]
      refine (abs_integral_le_integral_abs).trans ?_
      calc ∫ z, |f z - Φ m z| ∂(ν : Measure ℂ)
          ≤ ∫ _, ε / 3 ∂(ν : Measure ℂ) :=
            integral_mono (hf_int.sub hΦ_int).abs (integrable_const _) hsup_err
        _ = ε / 3 := by simp
    have hm_ev := Metric.tendsto_nhds.mp (h m) (ε / 3) (by positivity)
    filter_upwards [hm_ev] with i hi
    rw [Real.dist_eq] at hi ⊢
    have h1 := hint_err (νs i)
    have h2 := hint_err μ
    have htri : |∫ z, f z ∂(νs i : Measure ℂ) - ∫ z, f z ∂(μ : Measure ℂ)| ≤
        |∫ z, f z ∂(νs i : Measure ℂ) - ∫ z, Φ m z ∂(νs i : Measure ℂ)| +
          |∫ z, Φ m z ∂(νs i : Measure ℂ) - ∫ z, Φ m z ∂(μ : Measure ℂ)| +
          |∫ z, Φ m z ∂(μ : Measure ℂ) - ∫ z, f z ∂(μ : Measure ℂ)| := by
      have ha := abs_add_le
        ((∫ z, f z ∂(νs i : Measure ℂ) - ∫ z, Φ m z ∂(νs i : Measure ℂ)) +
          (∫ z, Φ m z ∂(νs i : Measure ℂ) - ∫ z, Φ m z ∂(μ : Measure ℂ)))
        (∫ z, Φ m z ∂(μ : Measure ℂ) - ∫ z, f z ∂(μ : Measure ℂ))
      have hb := abs_add_le
        (∫ z, f z ∂(νs i : Measure ℂ) - ∫ z, Φ m z ∂(νs i : Measure ℂ))
        (∫ z, Φ m z ∂(νs i : Measure ℂ) - ∫ z, Φ m z ∂(μ : Measure ℂ))
      have hsplit : (∫ z, f z ∂(νs i : Measure ℂ) - ∫ z, f z ∂(μ : Measure ℂ)) =
          ((∫ z, f z ∂(νs i : Measure ℂ) - ∫ z, Φ m z ∂(νs i : Measure ℂ)) +
            (∫ z, Φ m z ∂(νs i : Measure ℂ) - ∫ z, Φ m z ∂(μ : Measure ℂ))) +
            (∫ z, Φ m z ∂(μ : Measure ℂ) - ∫ z, f z ∂(μ : Measure ℂ)) := by ring
      rw [hsplit]
      linarith
    linarith [abs_sub_comm (∫ z, Φ m z ∂(μ : Measure ℂ)) (∫ z, f z ∂(μ : Measure ℂ))]

end CountableSmoothTests

end MeasureTheory

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

namespace Polynomial

section Witnesses

private lemma monotone_witness_roots :
    Monotone fun i : Fin 2 ↦ toLex ((![(-1 : ℂ), 1] i).re, (![(-1 : ℂ), 1] i).im) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact le_rfl
  · rw [Prod.Lex.toLex_le_toLex]
    left
    norm_num
  · simp at hij
  · exact le_rfl

/-- Concrete `[Nontrivial]` non-vacuity witness: `monicCoeffToRoots` selects `![-1, 1]` on
`X ^ 2 - 1`. -/
theorem witness_monicCoeffToRoots_quadratic :
    monicCoeffToRoots 2 ![-1, (0 : ℂ)] = ![(-1 : ℂ), 1] := by
  have hpoly : TauCeti.Polynomial.monicOfCoeff ![-1, (0 : ℂ)] =
      (Sym.toMonic (Sym.ofFn ![(-1 : ℂ), 1]) : ℂ[X]) := by
    rw [Sym.toMonic_ofFn, Fin.prod_univ_two]
    refine Polynomial.funext fun z ↦ ?_
    simp [TauCeti.Polynomial.eval_monicOfCoeff, Fin.sum_univ_two]
    ring
  have hsym : Sym.ofFn ![(-1 : ℂ), 1] = (Sym.coeffEquiv ℂ 2).symm ![-1, (0 : ℂ)] := by
    apply Sym.toMonic_injective
    apply Subtype.ext
    rw [← hpoly, Sym.toMonic_coeffEquiv_symm]
  have hcoeff : ![-1, (0 : ℂ)] = Sym.coeffEquiv ℂ 2 (Sym.ofFn ![(-1 : ℂ), 1]) := by
    rw [hsym, Equiv.apply_symm_apply]
  rw [hcoeff]
  exact monicCoeffToRoots_coeffEquiv_ofFn monotone_witness_roots

/-- Concrete sharpness witness for `norm_le_sup'_of_isRoot_weightedLogDeriv`: dropping
nonnegativity of weights (`w = ![2, -1]`) allows a root `z = 2` outside `max_k ‖Z k‖ = 1`. -/
theorem witness_not_norm_le_sup'_of_signed_weights :
    let Z : Fin 2 → ℂ := ![0, 1]
    let w : Fin 2 → ℝ := ![2, -1]
    (∑ k : Fin 2, w k ≠ 0) ∧
      ∃ z : ℂ, (∑ k : Fin 2,
        C (w k : ℂ) * ∏ j ∈ Finset.univ.erase k, (X - C (Z j))).IsRoot z ∧
        Finset.univ.sup' Finset.univ_nonempty (fun k ↦ ‖Z k‖) < ‖z‖ := by
  refine ⟨by simp; norm_num, 2, ?_, ?_⟩
  · rw [IsRoot.def, eval_finsetSum, Fin.sum_univ_two]
    have h0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have h1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    simp [h0, h1]
    norm_num
  · have hsup :
        Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 2 ↦ ‖(![0, (1 : ℂ)] k)‖) = 1 := by
      refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ by fin_cases k <;> simp) ?_
      have hmem :=
        Finset.le_sup' (fun k : Fin 2 ↦ ‖(![0, (1 : ℂ)] k)‖) (Finset.mem_univ (1 : Fin 2))
      exact le_trans (by simp) hmem
    rw [hsup]
    norm_num

end Witnesses

end Polynomial
