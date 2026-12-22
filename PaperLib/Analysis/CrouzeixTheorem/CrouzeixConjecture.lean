module

public import PaperLib.Analysis.CrouzeixPalencia.Basic
public import PaperLib.Analysis.CrouzeixPalencia.SpectralConstant
public import PaperLib.Analysis.Matrix.HolomorphicMatrix.Basic
public import PaperLib.Analysis.Matrix.SpectralSet

import PaperLib.Analysis.CrouzeixPalencia.SpectralSet
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Crouzeix's Conjecture, Functional-Calculus Bridges, Base Cases, and Sharpness

This module defines Crouzeix's $2$-spectral-set conjecture (M. Crouzeix, 2004; S. Jin, 2026
preprint; E. Lorist and F. L. Schwenninger, 2026 preprint) as canonical
propositional predicates on complete complex Hilbert spaces and finite complex matrices, together
with functional-calculus bridges, conditional consequences, unconditional $1$-spectral-set base
cases, and sharpness counterexamples proved under standard Lean axioms:

1. **Functional-calculus and numerical-range bridges**: `ContinuousLinearMap.holoCalc_eq_evalOnOpen`
   identifies the Dunford--Riesz operator calculus `ContinuousLinearMap.holoCalc` with
   `ContinuousLinearMap.evalOnOpen`; `Matrix.toEuclideanCLM_numericalRange`,
   `Matrix.toEuclideanCLM_aeval`, and `Matrix.toEuclideanCLM_holoCalc_eq_evalOnOpen` transport
   numerical ranges, polynomial evaluation, and `PaperLib.Matrix.holoCalc` across
   `Matrix.toEuclideanCLM`; and `Complex.uniformNormOn_closure_eq` identifies supremum norms on a
   bounded set and its closure for continuous functions.
2. **Canonical conjecture predicates**: `ContinuousLinearMap.CrouzeixConjecture` (universal
   $2$-spectral-set bound for bounded linear operators on complete complex Hilbert spaces) and
   `Matrix.CrouzeixConjecture` (universal polynomial $2$-spectral-set bound for finite complex
   square matrices), with `_def`/`_iff` unfolding lemmas and conditional consequences.
3. **Unconditional $1$-spectral-set base cases**:
   `ContinuousLinearMap.norm_aeval_le_numericalRange_of_isStarNormal`,
   `ContinuousLinearMap.norm_aeval_le_numericalRange_of_isSelfAdjoint`,
   `Matrix.norm_aeval_le_numericalRange_of_isStarNormal`, and
   `Matrix.IsHermitian.norm_aeval_le_numericalRange`.
4. **Sharpness counterexamples**: `Matrix.exists_fin_two_not_crouzeix_bound_of_lt_two` and
   `Matrix.not_exists_crouzeix_const_lt_two` (refuting any constant $C < 2$ on
   `Matrix.single 0 1 2`), `Matrix.not_exists_spectrum_spectral_const` (refuting replacement of
   $W(A)$ by $\sigma(A)$ on `Matrix.single 0 1 1`), and
   `Matrix.not_exists_real_numericalRange_spectral_const` (refuting any finite real
   numerical-range constant on the $2 \times 2$ real skew-symmetric rotation).

## Main declarations

- `ContinuousLinearMap.holoCalc_eq_evalOnOpen`, `Matrix.toEuclideanCLM_numericalRange`,
  `Matrix.toEuclideanCLM_aeval`, `Matrix.toEuclideanCLM_holoCalc_eq_evalOnOpen`,
  `Complex.uniformNormOn_closure_eq`.
- `ContinuousLinearMap.CrouzeixConjecture`, `ContinuousLinearMap.crouzeixConjecture_def`,
  `ContinuousLinearMap.crouzeixConjecture_iff`, `Matrix.CrouzeixConjecture`,
  `Matrix.crouzeixConjecture_def`, `Matrix.crouzeixConjecture_iff`.
- `ContinuousLinearMap.CrouzeixConjecture.norm_holoCalc_le_two`,
  `ContinuousLinearMap.CrouzeixConjecture.norm_aeval_le_two`,
  `ContinuousLinearMap.CrouzeixConjecture.norm_evalOnOpen_le_of_isBounded`,
  `ContinuousLinearMap.CrouzeixConjecture.operatorCrouzeixConst_le_two`,
  `ContinuousLinearMap.CrouzeixConjecture.domainCrouzeixConst_le_two`,
  `ContinuousLinearMap.CrouzeixConjecture.universalCrouzeixConst_eq_two`,
  `ContinuousLinearMap.CrouzeixConjecture.matrixCrouzeixConjecture`.
- `Matrix.CrouzeixConjecture.isCSpectralSet_numericalRange`,
  `Matrix.CrouzeixConjecture.norm_holoCalc_le_two`,
  `Matrix.CrouzeixConjecture.isSpectralSetBound_holoCalc`,
  `Matrix.CrouzeixConjecture.isSpectralSetBound_aeval`.
- `ContinuousLinearMap.norm_aeval_le_numericalRange_of_isStarNormal`,
  `ContinuousLinearMap.norm_aeval_le_numericalRange_of_isSelfAdjoint`,
  `Matrix.norm_aeval_le_numericalRange_of_isStarNormal`,
  `Matrix.IsHermitian.norm_aeval_le_numericalRange`.
- `Matrix.exists_fin_two_not_crouzeix_bound_of_lt_two`, `Matrix.not_exists_crouzeix_const_lt_two`,
  `Matrix.not_exists_spectrum_spectral_const`,
  `Matrix.not_exists_real_numericalRange_spectral_const`.

## References

* Mohamed Amine Aouichaoui, Ryan O'Loughlin, *Sharp spectral constants for scaled $q$-numerical
  ranges*, arXiv:2608.09866 (2026) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Polynomial

/-! ### 1. Bridges Between Operator Calculi and Matrix Calculi -/

namespace Complex

/-- For any bounded set `S ⊆ ℂ` and any function `f : ℂ → ℂ` continuous on `closure S`, the
uniform norm on `closure S` equals the uniform norm on `S`. -/
theorem uniformNormOn_closure_eq {f : ℂ → ℂ} {S : Set ℂ} (hS : Bornology.IsBounded S)
    (hf : ContinuousOn f (closure S)) :
    uniformNormOn f (closure S) = uniformNormOn f S := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp [uniformNormOn_def]
  · have hK : IsCompact (closure S) := hS.isCompact_closure
    have hbdd_cl : BddAbove ((fun z ↦ ‖f z‖) '' closure S) :=
      hK.bddAbove_image (continuous_norm.comp_continuousOn hf)
    have hbdd_S : BddAbove ((fun z ↦ ‖f z‖) '' S) := hbdd_cl.mono (image_mono subset_closure)
    apply le_antisymm
    · refine uniformNormOn_le_of_forall_le (uniformNormOn_nonneg f S) fun z hz ↦ ?_
      obtain ⟨u, huS, hu_lim⟩ := mem_closure_iff_seq_limit.mp hz
      have hcont_at : ContinuousWithinAt (fun w ↦ ‖f w‖) (closure S) z :=
        (continuous_norm.continuousAt.comp_continuousWithinAt (hf z hz))
      have htend : Tendsto (fun n ↦ ‖f (u n)‖) atTop (𝓝 ‖f z‖) :=
        hcont_at.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim
          (Eventually.of_forall fun n ↦ subset_closure (huS n)))
      exact le_of_tendsto htend (Eventually.of_forall fun n ↦
        norm_le_uniformNormOn_of_bddAbove hbdd_S (huS n))
    · exact uniformNormOn_mono subset_closure hbdd_cl

end Complex

namespace ContinuousLinearMap

open TauCeti.Contour

/-- For any bounded operator `A : H →L[ℂ] H` on a complete complex Hilbert space, any open
neighborhood `U` of `closure A.numericalRange`, and any function `f` complex differentiable on `U`,
the Dunford--Riesz operator calculus `holoCalc U f A` agrees with `A.evalOnOpen hU hA f hf`. -/
theorem holoCalc_eq_evalOnOpen
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) {U : Set ℂ} (hU : IsOpen U)
    (hA : closure A.numericalRange ⊆ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    holoCalc U f A = A.evalOnOpen hU hA f hf := by
  have hTU : spectrum ℂ A ⊆ U := A.spectrum_subset_closure_numericalRange.trans hA
  obtain ⟨C, hC, hCU, hnull⟩ := exists_isSpectralCycle_spectrum hU hTU
  have hCin : C.IsIn (U \ spectrum ℂ A) := Cycle.isIn_iff.mpr fun z hz ↦
    ⟨Cycle.isIn_iff.mp hCU hz, spectrum.notMem_iff.mpr
      ((A.mem_continuousResolventSet_toPMap_top_iff z).mp
        (Cycle.isIn_iff.mp hC.isIn_resolventSet hz))⟩
  rw [holoCalc_eq_rieszIntegral hU hf hC hCU hnull, LinearPMap.rieszIntegral_def,
    A.evalOnOpen_def,
    TauCeti.holomorphicCalculusOn_eq_integral A ⟨U, hU⟩ hTU
      (TauCeti.HolomorphicFunctions.of ⟨U, hU⟩ f hf) C hCin hnull hC.windingNumber_eq_one]
  congr 1
  refine Cycle.integral_congr fun s hs ↦ ?_
  have hsU : s ∈ U := (Cycle.isIn_iff.mp hCU) hs
  have hsR : s ∈ _root_.resolventSet ℂ A :=
    (A.mem_continuousResolventSet_toPMap_top_iff s).mp
      (Cycle.isIn_iff.mp hC.isIn_resolventSet hs)
  have hext : TauCeti.HolomorphicFunctions.extend
      (TauCeti.HolomorphicFunctions.of ⟨U, hU⟩ f hf) s = f s := by
    simpa [TauCeti.HolomorphicFunctions.of_apply] using
      TauCeti.HolomorphicFunctions.extend_apply
        (TauCeti.HolomorphicFunctions.of ⟨U, hU⟩ f hf) ⟨s, hsU⟩
  rw [hext, A.resolvent_toPMap_top hsR]

end ContinuousLinearMap

namespace Matrix

open PaperLib.Matrix

/-- The Euclidean operator `Matrix.toEuclideanCLM A` has the same numerical range as the matrix
`A` over `ℝ` or `ℂ`. -/
theorem toEuclideanCLM_numericalRange {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) :
    (toEuclideanCLM (n := n) (𝕜 := 𝕜) A).numericalRange = A.numericalRange := by
  ext z
  rw [ContinuousLinearMap.mem_numericalRange_iff, Matrix.mem_numericalRange_iff]
  simp only [← ContinuousLinearMap.coe_coe, coe_toEuclideanCLM_eq_toEuclideanLin]

/-- `Matrix.toEuclideanCLM` intertwines polynomial evaluation `Polynomial.aeval`. -/
theorem toEuclideanCLM_aeval {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (p : Polynomial 𝕜) :
    toEuclideanCLM (n := n) (𝕜 := 𝕜) (Polynomial.aeval A p) =
      Polynomial.aeval (toEuclideanCLM (n := n) (𝕜 := 𝕜) A) p := by
  simpa using (Polynomial.aeval_algHom_apply
    (toEuclideanCLM (n := n) (𝕜 := 𝕜)).toAlgEquiv.toAlgHom A p).symm

/-- For any finite complex matrix `A : Matrix n n ℂ`, any open neighborhood `U` of
`A.numericalRange`, and any `f` complex differentiable on `U`, `Matrix.toEuclideanCLM` sends
`PaperLib.Matrix.holoCalc U f A` to `(Matrix.toEuclideanCLM A).evalOnOpen`. -/
theorem toEuclideanCLM_holoCalc_eq_evalOnOpen {n : Type*} [Fintype n] [DecidableEq n]
    {U : Set ℂ} {f : ℂ → ℂ} (A : Matrix n n ℂ) (hU : IsOpen U)
    (hA : A.numericalRange ⊆ U) (hf : DifferentiableOn ℂ f U) :
    toEuclideanCLM (n := n) (𝕜 := ℂ) (holoCalc U f A) =
      (toEuclideanCLM (n := n) (𝕜 := ℂ) A).evalOnOpen hU
        (by rwa [toEuclideanCLM_numericalRange,
          A.isCompact_numericalRange.isClosed.closure_eq])
        f hf := by
  rw [toEuclideanCLM_holoCalc]
  exact ContinuousLinearMap.holoCalc_eq_evalOnOpen _ hU _ hf

end Matrix

/-! ### 2. Canonical Formulations of Crouzeix's Conjecture -/

namespace ContinuousLinearMap

/-- **Crouzeix's Conjecture (Hilbert-space holomorphic form)** (M. Crouzeix, *Bounds for
analytical functions of matrices*, Integral Equations Operator Theory 48 (2004), 461--477;
S. Jin, *The numerical range is a $2$-spectral set*, Preprints 202607.1919 v4 (2026);
E. Lorist and F. L. Schwenninger, *A solution to Crouzeix's conjecture*, 2026 preprint): for every
bounded linear operator `A` on a complete complex Hilbert space `H` in universe
`u`, every open neighborhood `U` of `closure A.numericalRange`, and every function `f` complex
differentiable on `U`, `‖A.evalOnOpen hU hA f hf‖ ≤ 2 * Complex.uniformNormOn f (closure
A.numericalRange)`. -/
def CrouzeixConjecture.{u} : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) {U : Set ℂ} (hU : IsOpen U)
    (hA : closure A.numericalRange ⊆ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U),
    ‖A.evalOnOpen hU hA f hf‖ ≤
      2 * Complex.uniformNormOn f (closure A.numericalRange)

/-- Definitional expansion of `ContinuousLinearMap.CrouzeixConjecture`. -/
theorem crouzeixConjecture_def.{u} :
    CrouzeixConjecture.{u} =
      ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (A : H →L[ℂ] H) {U : Set ℂ} (hU : IsOpen U)
        (hA : closure A.numericalRange ⊆ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U),
        ‖A.evalOnOpen hU hA f hf‖ ≤
          2 * Complex.uniformNormOn f (closure A.numericalRange) := by
  rw [CrouzeixConjecture]

/-- Characterization of `ContinuousLinearMap.CrouzeixConjecture`. -/
theorem crouzeixConjecture_iff.{u} :
    CrouzeixConjecture.{u} ↔
      ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (A : H →L[ℂ] H) {U : Set ℂ} (hU : IsOpen U)
        (hA : closure A.numericalRange ⊆ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U),
        ‖A.evalOnOpen hU hA f hf‖ ≤
          2 * Complex.uniformNormOn f (closure A.numericalRange) :=
  Iff.rfl

end ContinuousLinearMap

namespace Matrix

open scoped Matrix.Norms.L2Operator

/-- **Crouzeix's Conjecture (matrix polynomial form)** (M. Crouzeix, 2004): for every finite
index type `n` in universe `u`, every complex square matrix `A : Matrix n n ℂ`, and every complex
polynomial `p : Polynomial ℂ`, `‖Polynomial.aeval A p‖ ≤ 2 * Complex.uniformNormOn
(fun z ↦ p.eval z) A.numericalRange` in the Euclidean operator norm `L2Operator`. -/
def CrouzeixConjecture.{u} : Prop :=
  ∀ {n : Type u} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (p : Polynomial ℂ),
    ‖Polynomial.aeval A p‖ ≤
      2 * Complex.uniformNormOn (fun z ↦ p.eval z) A.numericalRange

/-- Definitional expansion of `Matrix.CrouzeixConjecture`. -/
theorem crouzeixConjecture_def.{u} :
    CrouzeixConjecture.{u} =
      ∀ {n : Type u} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (p : Polynomial ℂ),
        ‖Polynomial.aeval A p‖ ≤
          2 * Complex.uniformNormOn (fun z ↦ p.eval z) A.numericalRange := by
  rw [CrouzeixConjecture]

/-- Characterization of `Matrix.CrouzeixConjecture`. -/
theorem crouzeixConjecture_iff.{u} :
    CrouzeixConjecture.{u} ↔
      ∀ {n : Type u} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (p : Polynomial ℂ),
        ‖Polynomial.aeval A p‖ ≤
          2 * Complex.uniformNormOn (fun z ↦ p.eval z) A.numericalRange :=
  Iff.rfl

end Matrix

/-! ### 3. Conditional Hilbert-Space and Matrix Consequences -/

namespace ContinuousLinearMap.CrouzeixConjecture

/-- Under `ContinuousLinearMap.CrouzeixConjecture`, the Dunford--Riesz operator calculus obeys
`‖holoCalc U f A‖ ≤ 2 * Complex.uniformNormOn f (closure A.numericalRange)`. -/
theorem norm_holoCalc_le_two.{u} (hCr : ContinuousLinearMap.CrouzeixConjecture.{u})
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) {U : Set ℂ} (hU : IsOpen U)
    (hA : closure A.numericalRange ⊆ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ‖holoCalc U f A‖ ≤
      2 * Complex.uniformNormOn f (closure A.numericalRange) := by
  rw [A.holoCalc_eq_evalOnOpen hU hA hf]
  exact hCr A hU hA hf

/-- Under `ContinuousLinearMap.CrouzeixConjecture`, polynomial evaluation obeys
`‖Polynomial.aeval A p‖ ≤ 2 * Complex.uniformNormOn (fun z ↦ p.eval z) A.numericalRange`. -/
theorem norm_aeval_le_two.{u} (hCr : ContinuousLinearMap.CrouzeixConjecture.{u})
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (p : Polynomial ℂ) :
    ‖Polynomial.aeval A p‖ ≤
      2 * Complex.uniformNormOn (fun z ↦ p.eval z) A.numericalRange := by
  rw [← A.evalOnOpen_polynomial isOpen_univ (subset_univ _) p]
  have hbound := hCr A isOpen_univ (subset_univ _) p.differentiable.differentiableOn
  rwa [Complex.uniformNormOn_closure_eq A.isBounded_numericalRange
    p.continuous.continuousOn] at hbound

/-- Under `ContinuousLinearMap.CrouzeixConjecture`, any bounded open domain
`Ω ⊇ closure A.numericalRange` and `f ∈ DiffContOnCl ℂ f Ω` satisfy
`‖A.evalOnOpen hΩ hA f hf.differentiableOn‖ ≤ 2 * Complex.uniformNormOn f (closure Ω)`. -/
theorem norm_evalOnOpen_le_of_isBounded.{u} (hCr : ContinuousLinearMap.CrouzeixConjecture.{u})
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hA : closure A.numericalRange ⊆ Ω) {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f Ω) :
    ‖A.evalOnOpen hΩ hA f hf.differentiableOn‖ ≤
      2 * Complex.uniformNormOn f (closure Ω) := by
  rcases subsingleton_or_nontrivial H with _ | _
  · have hzero : A.evalOnOpen hΩ hA f hf.differentiableOn = 0 := Subsingleton.elim _ _
    rw [hzero, norm_zero]
    exact mul_nonneg zero_le_two (Complex.uniformNormOn_nonneg f (closure Ω))
  · have hbdd : BddAbove ((fun z ↦ ‖f z‖) '' closure Ω) :=
      hΩ_bdd.isCompact_closure.bddAbove_image
        (continuous_norm.comp_continuousOn hf.continuousOn)
    have hsub : Complex.uniformNormOn f (closure A.numericalRange) ≤
        Complex.uniformNormOn f (closure Ω) :=
      Complex.uniformNormOn_mono (hA.trans subset_closure) hbdd
    exact (hCr A hΩ hA hf.differentiableOn).trans (mul_le_mul_of_nonneg_left hsub zero_le_two)

/-- Under `ContinuousLinearMap.CrouzeixConjecture`, `A.operatorCrouzeixConst Ω hΩ hA ≤ 2`. -/
theorem operatorCrouzeixConst_le_two.{u} (hCr : ContinuousLinearMap.CrouzeixConjecture.{u})
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (A : H →L[ℂ] H) (hA : closure A.numericalRange ⊆ Ω) :
    A.operatorCrouzeixConst Ω hΩ hA ≤ 2 := by
  rw [operatorCrouzeixConst_def]
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
  · simp [Complex.uniformNormOn_def]
  · refine csSup_le ?_ ?_
    · refine ⟨‖A.evalOnOpen hΩ hA (fun _ ↦ 1) (differentiableOn_const 1)‖,
        fun _ ↦ 1, diffContOnCl_const, ?_, rfl⟩
      exact Complex.uniformNormOn_const (1 : ℂ) hΩ_ne.closure |>.trans (by simp)
    · rintro r ⟨f, hf, hsup1, rfl⟩
      have hbound := hCr.norm_evalOnOpen_le_of_isBounded A hΩ hΩ_bdd hA hf
      rwa [hsup1, mul_one] at hbound

/-- Under `ContinuousLinearMap.CrouzeixConjecture`, `Complex.domainCrouzeixConst.{u} Ω hΩ ≤ 2`
for every nonempty bounded open domain `Ω ⊆ ℂ`. -/
theorem domainCrouzeixConst_le_two.{u} (hCr : ContinuousLinearMap.CrouzeixConjecture.{u})
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty) :
    Complex.domainCrouzeixConst.{u} Ω hΩ ≤ 2 := by
  rw [Complex.domainCrouzeixConst_def]
  obtain ⟨z₀, hz₀⟩ := hΩ_ne
  let H₀ : Type u := EuclideanSpace ℂ (ULift.{u} (Fin 1))
  let A₀ : H₀ →L[ℂ] H₀ := z₀ • 1
  have hA₀ : closure A₀.numericalRange ⊆ Ω := by
    have hsub : A₀.numericalRange ⊆ {z₀} := by
      rintro w ⟨x, hx1, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hx1
      simp [A₀, inner_smul_right, inner_self_eq_norm_sq_to_K, hx1]
    exact (closure_mono hsub).trans (by simpa using hz₀)
  refine csSup_le ⟨A₀.operatorCrouzeixConst Ω hΩ hA₀,
    H₀, inferInstance, inferInstance, inferInstance, A₀, hA₀, rfl⟩ ?_
  rintro r ⟨H₁, _, _, _, A₁, hA₁, rfl⟩
  exact hCr.operatorCrouzeixConst_le_two hΩ hΩ_bdd A₁ hA₁

/-- Under `ContinuousLinearMap.CrouzeixConjecture`, the universal Crouzeix constant equals `2`:
`Complex.universalCrouzeixConst.{u} = 2`. -/
theorem universalCrouzeixConst_eq_two.{u} (hCr : ContinuousLinearMap.CrouzeixConjecture.{u}) :
    Complex.universalCrouzeixConst.{u} = 2 := by
  refine le_antisymm ?_ Complex.two_le_universalCrouzeixConst.{u}
  rw [Complex.universalCrouzeixConst_def]
  let B₀ := Complex.SmoothConvexBoundary.ball (0 : ℂ) zero_lt_one
  refine csSup_le ⟨Complex.domainCrouzeixConst.{u} (Metric.ball 0 1) B₀.isOpen_domain,
    Metric.ball 0 1, B₀, rfl⟩ ?_
  rintro r ⟨Ω, B, rfl⟩
  exact hCr.domainCrouzeixConst_le_two B.isOpen_domain B.isBounded_domain B.nonempty_domain

/-- `ContinuousLinearMap.CrouzeixConjecture.{u}` implies `Matrix.CrouzeixConjecture.{u}`. -/
theorem matrixCrouzeixConjecture.{u} (hCr : ContinuousLinearMap.CrouzeixConjecture.{u}) :
    Matrix.CrouzeixConjecture.{u} := by
  intro n _ _ A p
  open scoped Matrix.Norms.L2Operator in
  rw [← Matrix.l2_opNorm_toEuclideanCLM, Matrix.toEuclideanCLM_aeval,
    ← Matrix.toEuclideanCLM_numericalRange]
  exact hCr.norm_aeval_le_two (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A) p

end ContinuousLinearMap.CrouzeixConjecture

namespace Matrix.CrouzeixConjecture

open PaperLib.Matrix
open scoped Matrix.Norms.L2Operator

/-- Under `Matrix.CrouzeixConjecture`, `A.numericalRange` is a `2`-spectral set for every finite
complex square matrix `A`. -/
theorem isCSpectralSet_numericalRange.{u} (hCr : Matrix.CrouzeixConjecture.{u})
    {n : Type u} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    A.IsCSpectralSet A.numericalRange 2 := by
  rw [A.isCSpectralSet_iff_polynomial_of_convex A.convex_numericalRange]
  refine ⟨A.isCompact_numericalRange, A.spectrum_subset_numericalRange, by norm_num, ?_⟩
  intro p
  simpa using hCr A p

/-- Under `Matrix.CrouzeixConjecture`, `‖holoCalc U f A‖ ≤ 2 * Complex.uniformNormOn f
A.numericalRange` for every open neighborhood `U` of `A.numericalRange` and holomorphic `f`. -/
theorem norm_holoCalc_le_two.{u} (hCr : Matrix.CrouzeixConjecture.{u})
    {n : Type u} [Fintype n] [DecidableEq n] {U : Set ℂ} {f : ℂ → ℂ} (A : Matrix n n ℂ)
    (hU : IsOpen U) (hA : A.numericalRange ⊆ U) (hf : DifferentiableOn ℂ f U) :
    ‖holoCalc U f A‖ ≤ 2 * Complex.uniformNormOn f A.numericalRange := by
  have hspec :=
    (A.isCSpectralSet_iff_holoCalc A.numericalRange 2).mp (hCr.isCSpectralSet_numericalRange A)
  exact hspec.2.2.2 U hU hA f hf

/-- Under `Matrix.CrouzeixConjecture`, `A.IsSpectralSetBound f (holoCalc U f A) 2` holds for
every open neighborhood `U` of `A.numericalRange` and holomorphic `f`. -/
theorem isSpectralSetBound_holoCalc.{u} (hCr : Matrix.CrouzeixConjecture.{u})
    {n : Type u} [Fintype n] [DecidableEq n] {U : Set ℂ} {f : ℂ → ℂ} (A : Matrix n n ℂ)
    (hU : IsOpen U) (hA : A.numericalRange ⊆ U) (hf : DifferentiableOn ℂ f U) :
    A.IsSpectralSetBound f (holoCalc U f A) 2 := by
  rw [isSpectralSetBound_iff]
  intro p
  have hspec : spectrum ℂ A ⊆ U := A.spectrum_subset_numericalRange.trans hA
  rw [← holoCalc_polynomial hU hspec p, ← holoCalc_sub hU hspec hf
    p.differentiable.differentiableOn]
  have hsup : Complex.uniformNormOn (fun z ↦ f z - p.eval z) A.numericalRange =
      Polynomial.supDistOn A.numericalRange f (fun z ↦ p.eval z) := by
    rw [Complex.uniformNormOn_def, Polynomial.supDistOn_def]
  rw [← hsup]
  exact hCr.norm_holoCalc_le_two A hU hA (hf.sub p.differentiable.differentiableOn)

/-- Under `Matrix.CrouzeixConjecture`, `A.IsSpectralSetBound (fun z ↦ q.eval z)
(Polynomial.aeval A q) 2` holds for every complex polynomial `q`. -/
theorem isSpectralSetBound_aeval.{u} (hCr : Matrix.CrouzeixConjecture.{u})
    {n : Type u} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (q : Polynomial ℂ) :
    A.IsSpectralSetBound (fun z ↦ q.eval z) (Polynomial.aeval A q) 2 := by
  rw [← holoCalc_polynomial isOpen_univ (subset_univ _) q]
  exact hCr.isSpectralSetBound_holoCalc A isOpen_univ (subset_univ _)
    q.differentiable.differentiableOn

end Matrix.CrouzeixConjecture

/-! ### 4. Unconditional $1$-Spectral-Set Base Cases (under standard Lean axioms) -/

section UnconditionalBaseCases

/-- **Base case 1 (normal Hilbert-space operators)**: for every normal operator `A : H →L[ℂ] H`
on a complete complex Hilbert space and every complex polynomial `p`,
`‖Polynomial.aeval A p‖ ≤ Complex.uniformNormOn (fun z ↦ p.eval z) A.numericalRange`. -/
theorem ContinuousLinearMap.norm_aeval_le_numericalRange_of_isStarNormal
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) [IsStarNormal A] (p : Polynomial ℂ) :
    ‖Polynomial.aeval A p‖ ≤
      Complex.uniformNormOn (fun z ↦ p.eval z) A.numericalRange := by
  rcases subsingleton_or_nontrivial H with _ | _
  · rw [Subsingleton.elim (Polynomial.aeval A p) 0, norm_zero]
    exact Complex.uniformNormOn_nonneg _ _
  · rw [← cfc_polynomial p A]
    have hcl_eq : Complex.uniformNormOn (fun z ↦ p.eval z) (closure A.numericalRange) =
        Complex.uniformNormOn (fun z ↦ p.eval z) A.numericalRange :=
      Complex.uniformNormOn_closure_eq A.isBounded_numericalRange p.continuous.continuousOn
    rw [← hcl_eq]
    refine norm_cfc_le (Complex.uniformNormOn_nonneg _ _) fun z hz ↦ ?_
    exact Complex.norm_le_uniformNormOn_of_isCompact A.isBounded_numericalRange.isCompact_closure
      p.continuous.continuousOn (A.spectrum_subset_closure_numericalRange hz)

/-- **Base case 2 (self-adjoint Hilbert-space operators)**: for every self-adjoint bounded
operator `A : H →L[ℂ] H` on a complete complex Hilbert space and every complex polynomial `p`,
`‖Polynomial.aeval A p‖ ≤ Complex.uniformNormOn (fun z ↦ p.eval z) A.numericalRange`. -/
theorem ContinuousLinearMap.norm_aeval_le_numericalRange_of_isSelfAdjoint
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (p : Polynomial ℂ) :
    ‖Polynomial.aeval A p‖ ≤
      Complex.uniformNormOn (fun z ↦ p.eval z) A.numericalRange := by
  have := hA.isStarNormal
  exact A.norm_aeval_le_numericalRange_of_isStarNormal p

section MatrixBaseCases

open scoped Matrix.Norms.L2Operator

/-- **Base case 3 (normal complex matrices)**: for every finite normal matrix `A : Matrix n n ℂ`
and complex polynomial `p`,
`‖Polynomial.aeval A p‖ ≤ Complex.uniformNormOn (fun z ↦ p.eval z) A.numericalRange`. -/
theorem Matrix.norm_aeval_le_numericalRange_of_isStarNormal
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) [IsStarNormal A] (p : Polynomial ℂ) :
    ‖Polynomial.aeval A p‖ ≤
      Complex.uniformNormOn (fun z ↦ p.eval z) A.numericalRange := by
  have hspec := (Matrix.isSpectralSetBound_cfc_of_isStarNormal A
    (f := fun z ↦ p.eval z) p.continuous.continuousOn).norm_sub_aeval_le 0
  rw [cfc_polynomial p A, map_zero, sub_zero, one_mul] at hspec
  have hsup : Polynomial.supDistOn A.numericalRange (fun z ↦ p.eval z)
      (fun z ↦ (0 : Polynomial ℂ).eval z) =
      Complex.uniformNormOn (fun z ↦ p.eval z) A.numericalRange := by
    simp only [Polynomial.supDistOn_def, Complex.uniformNormOn_def, Polynomial.eval_zero, sub_zero]
  rwa [hsup] at hspec

/-- **Base case 4 (Hermitian complex matrices)**: for every Hermitian matrix `A : Matrix n n ℂ`
and complex polynomial `p`,
`‖Polynomial.aeval A p‖ ≤ Complex.uniformNormOn (fun z ↦ p.eval z) A.numericalRange`. -/
theorem Matrix.IsHermitian.norm_aeval_le_numericalRange
    {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (p : Polynomial ℂ) :
    ‖Polynomial.aeval A p‖ ≤
      Complex.uniformNormOn (fun z ↦ p.eval z) A.numericalRange := by
  have := hA.isSelfAdjoint.isStarNormal
  exact Matrix.norm_aeval_le_numericalRange_of_isStarNormal A p

end MatrixBaseCases

end UnconditionalBaseCases

/-! ### 5. Sharpness Counterexamples (under standard Lean axioms) -/

namespace Matrix

open scoped Matrix.Norms.L2Operator

private lemma single_zero_one_fin_two_mul_scalar (c : ℂ) :
    Matrix.single (0 : Fin 2) (1 : Fin 2) c =
      c • Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- **Sharpness witness for `C = 2`**: for $A = 2 E_{0,1} \in M_2(\mathbb{C})$ and $p(z) = z$,
$\|p(A)\| = 2$ while $\sup_{z \in W(A)} |p(z)| = 1$, so every constant $C < 2$ violates
$\|p(A)\| \le C \sup_{W(A)} |p|$. -/
theorem exists_fin_two_not_crouzeix_bound_of_lt_two {C : ℝ} (hC : C < 2) :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single (0 : Fin 2) (1 : Fin 2) (2 : ℂ)
    ‖Polynomial.aeval A (Polynomial.X : ℂ[X])‖ = 2 ∧
      Complex.uniformNormOn (fun z ↦ (Polynomial.X : ℂ[X]).eval z) A.numericalRange = 1 ∧
      C * Complex.uniformNormOn (fun z ↦ (Polynomial.X : ℂ[X]).eval z) A.numericalRange <
        ‖Polynomial.aeval A (Polynomial.X : ℂ[X])‖ := by
  dsimp only
  let N : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single (0 : Fin 2) (1 : Fin 2) (2 : ℂ)
  have hAN : A = (2 : ℂ) • N := single_zero_one_fin_two_mul_scalar 2
  have hnormA : ‖Polynomial.aeval A (Polynomial.X : ℂ[X])‖ = 2 := by
    rw [Polynomial.aeval_X, hAN, norm_smul, Complex.norm_ofNat,
      l2_opNorm_single_zero_one_fin_two, mul_one]
  have hW : A.numericalRange = Metric.closedBall 0 1 := by
    rw [hAN, numericalRange_smul, numericalRange_single_zero_one_fin_two]
    ext z
    simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right]
    refine ⟨?_, fun hz ↦ ⟨(2 : ℂ)⁻¹ * z, ?_, ?_⟩⟩
    · rintro ⟨w, hw, rfl⟩
      rw [norm_mul, Complex.norm_ofNat]
      linarith
    · rw [norm_mul, norm_inv, Complex.norm_ofNat]
      linarith
    · field_simp
  have hsup : Complex.uniformNormOn (fun z ↦ (Polynomial.X : ℂ[X]).eval z)
      A.numericalRange = 1 := by
    rw [hW, Complex.uniformNormOn_def]
    refine le_antisymm ?_ ?_
    · refine csSup_le (Nonempty.image _ ⟨0, Metric.mem_closedBall_self zero_le_one⟩) ?_
      rintro _ ⟨z, hz, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using hz
    · refine le_csSup ⟨1, ?_⟩ ⟨1, by simp, by simp⟩
      rintro _ ⟨z, hz, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using hz
  refine ⟨hnormA, hsup, ?_⟩
  rw [show C * Complex.uniformNormOn (fun z ↦ (Polynomial.X : ℂ[X]).eval z)
      A.numericalRange = C by rw [hsup, mul_one],
    show ‖Polynomial.aeval A (Polynomial.X : ℂ[X])‖ = 2 from hnormA]
  exact hC

/-- **Refutation of every universal constant `C < 2`**: no real constant `C < 2` bounds
`‖Polynomial.aeval A p‖ ≤ C * Complex.uniformNormOn (fun z ↦ p.eval z) A.numericalRange` uniformly
across all finite complex matrices. -/
theorem not_exists_crouzeix_const_lt_two :
    ¬ ∃ C : ℝ, C < 2 ∧
      ∀ (n : Type) [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (p : Polynomial ℂ),
        ‖Polynomial.aeval A p‖ ≤
          C * Complex.uniformNormOn (fun z ↦ p.eval z) A.numericalRange := by
  rintro ⟨C, hC, hbound⟩
  obtain ⟨_, _, hlt⟩ := exists_fin_two_not_crouzeix_bound_of_lt_two hC
  exact hlt.not_ge (hbound (Fin 2) (Matrix.single 0 1 2) (Polynomial.X : ℂ[X]))

/-- **Sharpness of replacing $W(A)$ by $\sigma(A)$**: on the $2 \times 2$ nilpotent shift
$A = E_{0,1} \in M_2(\mathbb{C})$, $\sigma(A) = \{0\}$ while $\|A\| = 1$, so no real constant `C`
satisfies `‖Polynomial.aeval A p‖ ≤ C * Complex.uniformNormOn (fun z ↦ p.eval z) (spectrum ℂ A)`
for all complex polynomials `p`. -/
theorem not_exists_spectrum_spectral_const :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)
    spectrum ℂ A = {0} ∧
      ‖Polynomial.aeval A (Polynomial.X : ℂ[X])‖ = 1 ∧
      Complex.uniformNormOn (fun z ↦ (Polynomial.X : ℂ[X]).eval z) (spectrum ℂ A) = 0 ∧
      ¬ ∃ C : ℝ, ∀ p : Polynomial ℂ,
        ‖Polynomial.aeval A p‖ ≤
          C * Complex.uniformNormOn (fun z ↦ p.eval z) (spectrum ℂ A) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)
  have hspec : spectrum ℂ A = {0} := by
    ext μ
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det]
    have hdet : (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A).det = μ ^ 2 := by
      rw [Matrix.det_fin_two]; simp [A, sq]
    rw [hdet, isUnit_iff_ne_zero, ne_eq, not_not, sq_eq_zero_iff, Set.mem_singleton_iff]
  have hnorm : ‖Polynomial.aeval A (Polynomial.X : ℂ[X])‖ = 1 := by
    rw [Polynomial.aeval_X]; exact l2_opNorm_single_zero_one_fin_two
  have hsup : Complex.uniformNormOn (fun z ↦ (Polynomial.X : ℂ[X]).eval z)
      (spectrum ℂ A) = 0 := by
    rw [hspec, Complex.uniformNormOn_def]
    simp
  refine ⟨hspec, hnorm, hsup, ?_⟩
  rintro ⟨C, hC⟩
  have h0 := hC (Polynomial.X : ℂ[X])
  rw [hnorm, hsup, mul_zero] at h0
  linarith

/-- **Sharpness of complex scalars (failure over `ℝ`)**: the $2 \times 2$ real skew-symmetric
rotation matrix $J = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ has `J.numericalRange = {0}`
and `‖J‖ = 1`, refuting any finite numerical-range spectral constant over `ℝ`. -/
theorem not_exists_real_numericalRange_spectral_const :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, (0 : ℝ)]]
    J.numericalRange = {0} ∧
      ‖Polynomial.aeval J (Polynomial.X : ℝ[X])‖ = 1 ∧
      (∀ C : ℝ, ¬ J.IsSpectralSetBound id J C) ∧
      ¬ ∃ C : ℝ, ∀ p : Polynomial ℝ,
        ‖Polynomial.aeval J p‖ ≤
          C * sSup ((fun x : ℝ ↦ ‖p.eval x‖) '' J.numericalRange) := by
  dsimp only
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, (0 : ℝ)]]
  have hW : J.numericalRange = {0} := numericalRange_skewSymmetric_fin_two
  have hnorm : ‖Polynomial.aeval J (Polynomial.X : ℝ[X])‖ = 1 := by
    rw [Polynomial.aeval_X]; exact l2_opNorm_skewSymmetric_fin_two
  have hnot_spec : ∀ C : ℝ, ¬ J.IsSpectralSetBound id J C := by
    intro C hC
    have h0 := hC.norm_sub_aeval_le 0
    rw [map_zero, sub_zero, l2_opNorm_skewSymmetric_fin_two] at h0
    have hsup0 : Polynomial.supDistOn J.numericalRange id
        (fun x ↦ (0 : Polynomial ℝ).eval x) = 0 := by
      simp [Polynomial.supDistOn_def, hW]
    rw [hsup0, mul_zero] at h0
    linarith
  refine ⟨hW, hnorm, hnot_spec, ?_⟩
  rintro ⟨C, hC⟩
  have h0 := hC (Polynomial.X : ℝ[X])
  have hsupX : sSup ((fun x : ℝ ↦ ‖(Polynomial.X : ℝ[X]).eval x‖) '' J.numericalRange) = 0 := by
    simp [hW]
  rw [hnorm, hsupX, mul_zero] at h0
  linarith

end Matrix

end
