module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeZetaAux

import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeMaster
import PaperLib.NumberTheory.ClassFieldHecke.DedekindZeta
import PaperLib.NumberTheory.ClassFieldHecke.RayClassDensity
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Cancellation.Nonvanishing
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.NumberTheory.NumberField.DedekindZeta

/-!
# Global Hecke–Tate Continuation, Prime Ideal Theorem, Zero-Free Regions, and Explicit Formula

Foundations (under standard Lean axioms), base-case witnesses, sharpness counterexamples, and
complete proofs under standard Lean axioms
on global Hecke `L`-functions `rayClassHeckeL χ`, unitary Größencharacters, and `dedekindZetaC L`:
1. `TauCeti.LFunctions.heckeTate_analyticZeros_explicitFormula_and_primeIdeal`: global Hecke–Tate
   analytic continuation and functional equation, Hecke's prime ideal theorem for unitary
   Größencharacters, Lagarias–Odlyzko vertical-strip bounds, Weiss's classical zero-free region,
   Weiss–Thorner–Zaman log-free zero density, the Lagarias–Odlyzko smooth Mellin–Laplace
   contour-shift explicit formula for ray-class families `RayClassCharacter 𝔪`, Stark's effective
   lower bound on real zeros of `dedekindZetaC L`, and Heilbronn–Stark quadratic subfield descent.
2. `TauCeti.LFunctions.heckeContinuation_and_zeroExplicit_corollaries`: bundled consequences under
   standard Lean axioms (global continuation and half-plane agreement of `dedekindZetaC` /
   `heckeLFunctionC`, global Takagi–Artin factorization, Weyl equidistribution and norm-section
   cancellation, constant-shrinking Weiss zero-free region, quantitative Deuring–Heilbronn zero
   repulsion, Stark's bounds for `1 < [L : ℚ]`, `n^n`, and abelian conductor squares, general
   unique-quadratic-subfield descent, and abelian quadratic-subfield uniqueness).

## Main declarations

- `TauCeti.LFunctions.abelianAnalyticConductor`, `TauCeti.LFunctions.abelianHeckeL`,
  `TauCeti.LFunctions.heckeZeroCount`, `TauCeti.LFunctions.heckeBandZeroCount`,
  `TauCeti.LFunctions.abelianFamilyZeroCount`, `TauCeti.LFunctions.abelianFamilyZeroCountExcept`,
  `TauCeti.LFunctions.abelianFamilyZeroCount_le_except_add_one`,
  `TauCeti.LFunctions.modulusAnalyticConductor`, `TauCeti.LFunctions.rayClassHeckeL`,
  `TauCeti.LFunctions.rayClassZeroCount`, `TauCeti.LFunctions.rayClassBandZeroCount`,
  `TauCeti.LFunctions.rayClassFamilyZeroCount`, `TauCeti.LFunctions.rayClassFamilyZeroCountExcept`,
  `TauCeti.LFunctions.rayClassLogDerivCoeff`,
  `TauCeti.LFunctions.classicalZeroFreeEta`, `TauCeti.LFunctions.bilatLaplace`,
  `TauCeti.LFunctions.IsAdmissibleContourWeight`, `TauCeti.LFunctions.tentContourWeight`,
  `TauCeti.LFunctions.heckeLogDerivCoeff`.
- `TauCeti.LFunctions.heckeTate_analyticZeros_explicitFormula_and_primeIdeal`,
  `TauCeti.LFunctions.heckeContinuation_and_zeroExplicit_corollaries`.
-/

public noncomputable section

open Asymptotics Complex Filter IsDedekindDomain _root_.NumberField Set
open scoped BigOperators NNReal NumberField symmDiff Topology

namespace TauCeti.LFunctions

open PaperLib.LSeries

/-! ### 1. Foundations (under standard Lean axioms): Zero-Free Witnesses, Ray-Class Counts, and
Sharpness -/

/-- **Finite support of the explicit-formula prime-power sum (under standard Lean axioms)**. -/
theorem hasFiniteSupport_heckeLogDerivCoeff_mul_weight {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]
    (χ : Gal(L/K) →* ℂˣ) {f : ℝ → ℝ} (hf : IsAdmissibleContourWeight f) {x : ℝ} (hx : 1 < x) :
    Function.HasFiniteSupport
      (fun n : ℕ ↦ heckeLogDerivCoeff K L χ n * (f (Real.log (n : ℝ) / Real.log x) : ℂ)) := by
  refine (Finset.Icc 2 ⌊x⌋₊).finite_toSet.subset fun n hn ↦ ?_
  rw [Function.mem_support] at hn; rw [Finset.mem_coe, Finset.mem_Icc]
  have hn0 : n ≠ 0 := fun h ↦ by subst h; simp [hf.apply_zero] at hn
  have hn1 : n ≠ 1 := fun h ↦ by subst h; simp [hf.apply_zero] at hn
  have hmem : Real.log (n : ℝ) / Real.log x ∈ Set.Icc 0 1 := by
    by_contra hnot; exact hn (by simp [(isAdmissibleContourWeight_iff f).mp hf |>.2.1 _ hnot])
  refine ⟨by omega, Nat.le_floor ?_⟩
  rw [← Real.exp_log (Nat.cast_pos.mpr (by omega)), ← Real.exp_log (zero_lt_one.trans hx)]
  exact Real.exp_le_exp.mpr (by simpa using (div_le_iff₀ (Real.log_pos hx)).mp hmem.2)

/-- **Sharpness counterexample for `β₁ < 1` in Stark's bound (under standard Lean axioms)**:
`dedekindZetaC ℚ 1 = 0` in meromorphic normal form. -/
theorem dedekindZetaC_rat_one_eq_zero : dedekindZetaC ℚ (1 : ℝ) = 0 := by
  simpa using ((meromorphicNFAt_iff_analyticAt_or.mp
    (meromorphicNFOn_dedekindZetaC ℚ (Set.mem_univ (1 : ℂ)))).resolve_left
    not_analyticAt_dedekindZetaC_rat_one).2.2

/-- **Sharpness counterexample for `0 < β₁` and `-1/2 ≤ Re(s)` (under standard Lean axioms)**:
`dedekindZetaC ℚ (-2) = 0`. -/
theorem dedekindZetaC_rat_neg_two_eq_zero : dedekindZetaC ℚ ((-2 : ℝ) : ℂ) = 0 := by
  rw [dedekindZetaC_rat_eq_riemannZeta (by norm_num)]
  simpa using riemannZeta_neg_two_mul_nat_add_one 0

/-- **Under standard Lean axioms, zero-free witness on `Re(s) = 1`**: `heckeZeroCount K L χ 1 T =
0`. -/
theorem heckeZeroCount_one_eq_zero (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]
    (χ : Gal(L/K) →* ℂˣ) (T : ℝ) : heckeZeroCount K L χ 1 T = 0 := by
  rw [heckeZeroCount_def, TauCeti.zeroCount_eq_zero_iff (TauCeti.zeroCount_support_finite
    (MeromorphicOn.divisor_finite_inter_support (isBounded_zeroBox 1 T) (subset_univ _)))]
  intro z hz
  rw [mem_zeroBox_iff] at hz
  have hzre : z.re = 1 := le_antisymm hz.2.1 hz.1
  set w := (ClassFieldTheory.primitiveArtinCharacter K L χ).character.toUnitaryIdealWeight
  set f := abelianHeckeL K L χ
  have hf_def : f = TauCeti.meromorphicContinuation 1
      (LSeries (TauCeti.normCoeff K w.toIdealArithmeticFunction)) := by
    dsimp only [f]; rw [abelianHeckeL_def, heckeLFunctionC_def]
  by_cases hex : ∃ g : ℂ → ℂ, MeromorphicNFOn g Set.univ ∧
      Set.EqOn g (LSeries (TauCeti.normCoeff K w.toIdealArithmeticFunction)) {s | 1 < s.re}
  · have hfeq := hf_def ▸ TauCeti.meromorphicContinuation_eqOn hex
    have hfm : MeromorphicOn f Set.univ := by
      dsimp only [f]; rw [abelianHeckeL_def]
      exact (meromorphicNFOn_heckeLFunctionC _).meromorphicOn
    set U : Set ℂ := {s : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re}
    have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hce : 1 - 1 / (Module.finrank ℚ K : ℝ) < 1 := TauCeti.cancellationExponent_lt_one (K := K)
    have hzU : z ∈ U := by change 1 - 1 / (Module.finrank ℚ K : ℝ) < z.re; linarith
    have heq_z (g : ℂ → ℂ) (hgm : MeromorphicOn g U)
        (hg : ∀ s : ℂ, 1 < s.re →
          LSeries (TauCeti.normCoeff K w.toIdealArithmeticFunction) s = g s) :
        f =ᶠ[𝓝[≠] z] g :=
      (hfm.mono_set (subset_univ U)).eventuallyEq_of_isPreconnected hgm
        (convex_halfSpace_re_gt _).isPreconnected
        (by change 1 - 1 / (Module.finrank ℚ K : ℝ) < (2 : ℂ).re
            rw [show (2 : ℂ).re = 2 by norm_num]; linarith) hzU <|
        Filter.Eventually.filter_mono nhdsWithin_le_nhds <| by
          filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
            (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with s hs
          exact (hfeq hs).trans (hg s hs)
    by_cases hχ : χ = 1
    · subst hχ; obtain ⟨G, hG, hGζ⟩ := TauCeti.exists_differentiableOn_eq_dedekindZeta_sub K
      set Tfn : ℂ → ℂ := fun s ↦ G s + (dedekindZeta_residue K : ℂ) / (s - 1)
      have hTm : MeromorphicOn Tfn U := fun s hs ↦
        (hG.analyticAt (hUo.mem_nhds hs)).meromorphicAt.add
          (analyticAt_const.meromorphicAt.div (analyticAt_id.sub analyticAt_const).meromorphicAt)
      rw [hfm.divisor_apply (Set.mem_univ z), meromorphicOrderAt_congr (heq_z Tfn hTm fun s hs ↦ by
        rw [show LSeries (TauCeti.normCoeff K w.toIdealArithmeticFunction) s =
          NumberField.dedekindZeta K s by
            simpa [w] using ClassFieldTheory.LSeries_primitiveArtinCharacter_one K L s]
        simp [Tfn, hGζ s hs])]
      by_cases hz1 : z = 1
      · subst hz1
        have hord : meromorphicOrderAt Tfn 1 = (-1 : ℤ) :=
          (meromorphicOrderAt_eq_int_iff (hTm 1 hzU)).mpr
            ⟨fun s ↦ (s - 1) * G s + dedekindZeta_residue K,
              ((analyticAt_id.sub analyticAt_const).mul
                (hG.analyticAt (hUo.mem_nhds hzU))).add analyticAt_const,
              by simpa using Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K),
              by filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 1)
                 simp only [Tfn, zpow_neg_one, smul_eq_mul]; field_simp [sub_ne_zero.mpr hs]⟩
        simp [hord]
      · have hTa : AnalyticAt ℂ Tfn z := (hG.analyticAt (hUo.mem_nhds hzU)).add
          (analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hz1))
        rw [hTa.meromorphicOrderAt_eq, hTa.analyticOrderAt_eq_zero.mpr
          (TauCeti.ne_zero_of_eqOn_dedekindZeta (K := K) hzre hz1 hTa.differentiableAt
            fun s hs ↦ by simp [Tfn, hGζ s hs])]; simp
    · have hd :=
        ClassFieldTheory.differentiableOn_continuedLFunctionOfWeight_primitiveArtinCharacter hχ
      have hha : AnalyticAt ℂ (TauCeti.continuedLFunctionOfWeight w) z :=
        hd.analyticAt (hUo.mem_nhds hzU)
      rw [hfm.divisor_apply (Set.mem_univ z), meromorphicOrderAt_congr (heq_z _
        (fun s hs ↦ (hd.analyticAt (hUo.mem_nhds hs)).meromorphicAt)
        (fun s hs ↦ (TauCeti.continuedLFunctionOfWeight_eq_LSeries w hs).symm)),
        hha.meromorphicOrderAt_eq, hha.analyticOrderAt_eq_zero.mpr
          (ClassFieldTheory.continuedLFunctionOfWeight_primitiveArtinCharacter_ne_zero hχ hzre.ge)]
      simp
  · simp [show f = 0 from hf_def.trans (TauCeti.meromorphicContinuation_of_not_exists hex)]

/-- **Under standard Lean axioms, family zero-free witness on `Re(s) = 1`**:
`abelianFamilyZeroCount K L 1 T = 0`. -/
theorem abelianFamilyZeroCount_one_eq_zero (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L] (T : ℝ) :
    abelianFamilyZeroCount K L 1 T = 0 := by
  simp [abelianFamilyZeroCount_def, heckeZeroCount_one_eq_zero K L _ T]

/-- **Uniqueness of the exceptional character at `β₁` (under standard Lean axioms)**. -/
theorem heckeLFunctionC_ne_zero_of_ne_exc {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]
    {c_ZFR β₁ : ℝ} {χ₁ χ : Gal(L/K) →* ℂˣ}
    (hzfr : ∀ (ψ : Gal(L/K) →* ℂˣ) (ρ : ℂ), ρ ∈ criticalStrip → abelianHeckeL K L ψ ρ = 0 →
      (ψ, ρ) ≠ (χ₁, (β₁ : ℂ)) → c_ZFR / Real.log ((abelianAnalyticConductor K L : ℝ) *
        (|ρ.im| + 3) ^ Module.finrank ℚ K) ≤ 1 - ρ.re)
    (hβ₀ : 0 < β₁) (hβ₁ : β₁ < 1)
    (hexc : 1 - c_ZFR / Real.log ((abelianAnalyticConductor K L : ℝ) *
      (3 : ℝ) ^ Module.finrank ℚ K) < β₁) (hne : χ ≠ χ₁) :
    abelianHeckeL K L χ (β₁ : ℂ) ≠ 0 := fun hz ↦ by
  have hge := hzfr χ (β₁ : ℂ)
    ((mem_criticalStrip_iff _).mpr ⟨by simpa using hβ₀, by simpa using hβ₁⟩)
    hz (fun h ↦ hne (Prod.mk.inj h).1)
  simp only [Complex.ofReal_im, abs_zero, zero_add, Complex.ofReal_re] at hge; linarith

/-- **Modulus analytic conductor** `Q(K, 𝔪) = |d_K| * N(𝔪_f) * [K : ℚ] ^ [K : ℚ]`. -/
def modulusAnalyticConductor (K : Type) [Field K] [NumberField K]
    (𝔪 : GlobalNumberFields.Modulus K) : ℕ :=
  (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
    (Module.finrank ℚ K) ^ (Module.finrank ℚ K)

/-- Definitional expansion of `modulusAnalyticConductor K 𝔪`. -/
theorem modulusAnalyticConductor_def (K : Type) [Field K] [NumberField K]
    (𝔪 : GlobalNumberFields.Modulus K) :
    modulusAnalyticConductor K 𝔪 = (NumberField.discr K).natAbs *
      Ideal.absNorm 𝔪.finitePart * (Module.finrank ℚ K) ^ (Module.finrank ℚ K) := (rfl)

/-- For every number field `K` and modulus `𝔪`, `1 ≤ modulusAnalyticConductor K 𝔪`. -/
theorem one_le_modulusAnalyticConductor (K : Type) [Field K] [NumberField K]
    (𝔪 : GlobalNumberFields.Modulus K) :
    1 ≤ modulusAnalyticConductor K 𝔪 :=
  Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K)))
    (Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp 𝔪.finitePart_ne_zero)))
    (Nat.one_le_pow _ _ Module.finrank_pos)

/-- **Canonical primitive Hecke `L`-function** attached to a ray class character `χ` mod `𝔪`. -/
def rayClassHeckeL {K : Type} [Field K] [NumberField K] {𝔪 : GlobalNumberFields.Modulus K}
    (χ : GlobalNumberFields.RayClassCharacter 𝔪) : ℂ → ℂ :=
  heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character

/-- Definitional expansion of `rayClassHeckeL χ`. -/
theorem rayClassHeckeL_def {K : Type} [Field K] [NumberField K] {𝔪 : GlobalNumberFields.Modulus K}
    (χ : GlobalNumberFields.RayClassCharacter 𝔪) :
    rayClassHeckeL χ = heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character := (rfl)

/-- For `χ = 1`, `rayClassHeckeL (1 : RayClassCharacter 𝔪) = dedekindZetaC K`. -/
@[simp] theorem rayClassHeckeL_one {K : Type} [Field K] [NumberField K]
    (𝔪 : GlobalNumberFields.Modulus K) :
    rayClassHeckeL (1 : GlobalNumberFields.RayClassCharacter 𝔪) = dedekindZetaC K := by
  rw [rayClassHeckeL_def, PrimitiveRayClassCharacter.of_one,
    PrimitiveRayClassCharacter.character_one, heckeLFunctionC_def, dedekindZetaC_def,
    GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight_one,
    TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one]
  congr 1; funext s; exact (TauCeti.dedekindZeta_eq_LSeries_normCoeff_one K s).symm

/-- Multiplicity-weighted zero count of `rayClassHeckeL χ` in `zeroBox σ T`. -/
def rayClassZeroCount {K : Type} [Field K] [NumberField K] {𝔪 : GlobalNumberFields.Modulus K}
    (χ : GlobalNumberFields.RayClassCharacter 𝔪) (σ T : ℝ) : ℕ :=
  TauCeti.zeroCount (rayClassHeckeL χ) Set.univ (zeroBox σ T)

/-- Definitional expansion of `rayClassZeroCount χ σ T`. -/
theorem rayClassZeroCount_def {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪) (σ T : ℝ) :
    rayClassZeroCount χ σ T = TauCeti.zeroCount (rayClassHeckeL χ) Set.univ (zeroBox σ T) := (rfl)

/-- Multiplicity-weighted zero count of `rayClassHeckeL χ` in `criticalHorizontalBand t T`. -/
def rayClassBandZeroCount {K : Type} [Field K] [NumberField K] {𝔪 : GlobalNumberFields.Modulus K}
    (χ : GlobalNumberFields.RayClassCharacter 𝔪) (t T : ℝ) : ℕ :=
  TauCeti.zeroCount (rayClassHeckeL χ) Set.univ (criticalHorizontalBand t T)

/-- Definitional expansion of `rayClassBandZeroCount χ t T`. -/
theorem rayClassBandZeroCount_def {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪) (t T : ℝ) :
    rayClassBandZeroCount χ t T =
      TauCeti.zeroCount (rayClassHeckeL χ) Set.univ (criticalHorizontalBand t T) := (rfl)

/-- Family-summed zero count `∑_{χ mod 𝔪} rayClassZeroCount χ σ T`. -/
def rayClassFamilyZeroCount (K : Type) [Field K] [NumberField K]
    (𝔪 : GlobalNumberFields.Modulus K) (σ T : ℝ) : ℕ :=
  ∑ᶠ χ : GlobalNumberFields.RayClassCharacter 𝔪, rayClassZeroCount χ σ T

/-- Definitional expansion of `rayClassFamilyZeroCount K 𝔪 σ T`. -/
theorem rayClassFamilyZeroCount_def (K : Type) [Field K] [NumberField K]
    (𝔪 : GlobalNumberFields.Modulus K) (σ T : ℝ) :
    rayClassFamilyZeroCount K 𝔪 σ T =
      ∑ᶠ χ : GlobalNumberFields.RayClassCharacter 𝔪, rayClassZeroCount χ σ T := (rfl)

/-- Family-summed ray-class zero count excluding a designated real-zero pair `(χ₁, β₁)`. -/
def rayClassFamilyZeroCountExcept (K : Type) [Field K] [NumberField K]
    (𝔪 : GlobalNumberFields.Modulus K)
    (χ₁ : GlobalNumberFields.RayClassCharacter 𝔪) (β₁ σ T : ℝ) : ℕ := by
  classical
  exact ∑ᶠ χ : GlobalNumberFields.RayClassCharacter 𝔪,
    if χ = χ₁ then TauCeti.zeroCount (rayClassHeckeL χ) Set.univ (zeroBox σ T \ {(β₁ : ℂ)})
    else rayClassZeroCount χ σ T

/-- Definitional expansion of `rayClassFamilyZeroCountExcept K 𝔪 χ₁ β₁ σ T`. -/
theorem rayClassFamilyZeroCountExcept_def (K : Type) [Field K] [NumberField K]
    (𝔪 : GlobalNumberFields.Modulus K)
    [DecidableEq (GlobalNumberFields.RayClassCharacter 𝔪)]
    (χ₁ : GlobalNumberFields.RayClassCharacter 𝔪) (β₁ σ T : ℝ) :
    rayClassFamilyZeroCountExcept K 𝔪 χ₁ β₁ σ T =
      ∑ᶠ χ : GlobalNumberFields.RayClassCharacter 𝔪,
        if χ = χ₁ then TauCeti.zeroCount (rayClassHeckeL χ) Set.univ (zeroBox σ T \ {(β₁ : ℂ)})
        else rayClassZeroCount χ σ T := by
  classical
  change (∑ᶠ χ : GlobalNumberFields.RayClassCharacter 𝔪, _) = _
  congr!

/-- **Canonical primitive ray-class logarithmic-derivative coefficient sequence**
`a_χ(n) = ∑_{N(𝔞) = n} ψ_χ(𝔞) Λ(𝔞)`. -/
def rayClassLogDerivCoeff {K : Type} [Field K] [NumberField K] {𝔪 : GlobalNumberFields.Modulus K}
    (χ : GlobalNumberFields.RayClassCharacter 𝔪) (n : ℕ) : ℂ :=
  TauCeti.normCoeff K
    ((PrimitiveRayClassCharacter.of
      χ).character.toUnitaryIdealWeight.toIdealArithmeticFunction.vonMangoldtTransform)
    n

/-- Definitional expansion of `rayClassLogDerivCoeff χ n`. -/
theorem rayClassLogDerivCoeff_def {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪) (n : ℕ) :
    rayClassLogDerivCoeff χ n = TauCeti.normCoeff K
      ((PrimitiveRayClassCharacter.of
        χ).character.toUnitaryIdealWeight.toIdealArithmeticFunction.vonMangoldtTransform)
      n := (rfl)

/-- For `ℚ` and the trivial modulus `Modulus.one ℚ`, `modulusAnalyticConductor ℚ 1 = 1`. -/
@[simp, grind =] theorem modulusAnalyticConductor_rat_one :
    modulusAnalyticConductor ℚ (GlobalNumberFields.Modulus.one ℚ) = 1 := by
  simp [modulusAnalyticConductor_def]

private lemma three_le_modulusConductor_mul_pow {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} {t : ℝ} (ht : 0 ≤ t) :
    (3 : ℝ) ≤ (modulusAnalyticConductor K 𝔪 : ℝ) * (t + 3) ^ Module.finrank ℚ K := by
  have hQ1 : (1 : ℝ) ≤ modulusAnalyticConductor K 𝔪 :=
    Nat.one_le_cast.mpr (one_le_modulusAnalyticConductor K 𝔪)
  have hpow : (3 : ℝ) ≤ (t + 3) ^ Module.finrank ℚ K :=
    le_trans (by linarith : (3 : ℝ) ≤ (t + 3) ^ 1)
      (pow_le_pow_right₀ (by linarith) Module.finrank_pos)
  nlinarith

private lemma log_modulusConductor_mul_pow_pos {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} {t : ℝ} (ht : 0 ≤ t) :
    0 < Real.log ((modulusAnalyticConductor K 𝔪 : ℝ) * (t + 3) ^ Module.finrank ℚ K) :=
  Real.log_pos
    (lt_of_lt_of_le (by norm_num) (three_le_modulusConductor_mul_pow (K := K) (𝔪 := 𝔪) ht))

private lemma factorial_two_mul_le_two_mul_pow_sq {n : ℕ} (hn : 1 ≤ n) :
    Nat.factorial (2 * n) ≤ 2 * (n ^ n) ^ 2 := by
  have h2pow {a : ℕ} (ha : 1 ≤ a) : 2 * a ^ a ≤ (a + 1) ^ a := by
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
    have h1 : (2 : ℝ) ≤ (1 + 1 / (a : ℝ)) ^ a := by
      have hb := one_add_mul_le_pow
        (by linarith [show (0 : ℝ) ≤ 1 / (a : ℝ) by positivity] : (-2 : ℝ) ≤ 1 / (a : ℝ)) a
      rw [mul_one_div_cancel ha_pos.ne'] at hb; linarith
    have h2 : (2 * (a : ℝ) ^ a) ≤ ((a : ℝ) + 1) ^ a :=
      (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq
        (by rw [← mul_pow]; congr 1; field_simp)
    exact_mod_cast h2
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction k with
  | zero => decide
  | succ m ih =>
    set a := m + 1
    have hbin : 4 * (a ^ a) ^ 2 ≤ ((a + 1) ^ a) ^ 2 :=
      (show 4 * (a ^ a) ^ 2 = (2 * a ^ a) ^ 2 by ring).trans_le
        (Nat.pow_le_pow_left (h2pow (Nat.succ_pos m)) 2)
    rw [show 2 * (a + 1) = 2 * a + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]
    calc (2 * a + 2) * ((2 * a + 1) * Nat.factorial (2 * a))
        ≤ 4 * (a + 1) ^ 2 * (2 * (a ^ a) ^ 2) := by
          rw [← mul_assoc]; exact le_trans (Nat.mul_le_mul_left _ (ih (Nat.succ_pos m)))
            (Nat.mul_le_mul_right _ (by nlinarith))
      _ = 2 * (a + 1) ^ 2 * (4 * (a ^ a) ^ 2) := by ring
      _ ≤ 2 * (a + 1) ^ 2 * ((a + 1) ^ a) ^ 2 := Nat.mul_le_mul_left _ hbin
      _ = 2 * ((a + 1) ^ (a + 1)) ^ 2 := by rw [pow_succ (a + 1) a]; ring

private lemma index_ker_eq_two_of_isRealGaloisChar {G : Type*} [Group G] {χ₁ : G →* ℂˣ}
    (hreal : ClassFieldTheory.IsRealGaloisChar χ₁) (hne1 : χ₁ ≠ 1) : χ₁.ker.index = 2 := by
  classical
  have hval (g : G) : χ₁ g = 1 ∨ χ₁ g = -1 :=
    (hreal.apply_eq_one_or_neg_one g).imp Units.ext fun h ↦ Units.ext (by simpa using h)
  rw [Subgroup.index_ker]
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : G, χ₁ g₀ ≠ 1 := by by_contra! hall; exact hne1 (DFunLike.ext _ _ hall)
  have hset : (χ₁.range : Set ℂˣ) = ↑({1, -1} : Finset ℂˣ) := by
    ext u; simp only [SetLike.mem_coe, MonoidHom.mem_range, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ hval g, fun h ↦ h.elim (fun h ↦ ⟨1, by simp [h]⟩)
      (fun h ↦ ⟨g₀, by simp [h, (hval g₀).resolve_left hg₀]⟩)⟩
  rw [show Nat.card ↥χ₁.range = (χ₁.range : Set ℂˣ).ncard from Nat.card_coe_set_eq _, hset,
    Set.ncard_coe_finset, Finset.card_pair (fun h ↦ by
      have hv := congrArg (Units.val : ℂˣ → ℂ) h; norm_num at hv)]

private lemma stark_div_ge_of_denom_le {c Q D : ℝ} {n : ℕ} (hc : 0 < c) (hQ : 2 ≤ Q)
    (hD : 0 < D) (hDQ : D ≤ Q ^ 2)
    (hprod : (Nat.factorial n : ℝ) * D ^ (1 / (n : ℝ)) ≤ 2 * Q ^ 2) :
    (c / 4) / (Q ^ 2 * Real.log Q) ≤
      c / ((Nat.factorial n : ℝ) * D ^ (1 / (n : ℝ)) * Real.log (max D 3)) := by
  have hlog_pos : 0 < Real.log (max D 3) :=
    Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  have hlog : Real.log (max D 3) ≤ 2 * Real.log Q :=
    (Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
      (max_le hDQ (by nlinarith))).trans_eq (by rw [Real.log_pow]; ring)
  have hden_pos : 0 < (Nat.factorial n : ℝ) * D ^ (1 / (n : ℝ)) * Real.log (max D 3) :=
    mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Real.rpow_pos_of_pos hD _)) hlog_pos
  have hden := (mul_le_mul hprod hlog hlog_pos.le (by positivity)).trans_eq
    (by ring : 2 * Q ^ 2 * (2 * Real.log Q) = 4 * (Q ^ 2 * Real.log Q))
  rw [show (c / 4) / (Q ^ 2 * Real.log Q) = c / (4 * (Q ^ 2 * Real.log Q)) by ring]
  exact div_le_div_of_nonneg_left hc.le hden_pos hden

/-! ### 2. Main Theorem: Global Hecke–Tate Continuation, Prime Ideal Theorem, and Analytic Zeros -/

/-- **Global Hecke–Tate continuation, Hecke's Größencharacter prime ideal theorem, zero-free
region, log-free zero density, smooth contour explicit formula, Stark's effective real-zero bound,
and Heilbronn–Stark quadratic descent** (Hecke 1920; Tate 1950; Heilbronn 1973; Stark 1974;
Lagarias–Odlyzko 1977; Weiss 1983; Thorner–Zaman 2019) for primitive ray-class Hecke `L`-functions
`rayClassHeckeL χ`, unitary Größencharacters, and `dedekindZetaC L`. -/
public theorem heckeTate_analyticZeros_explicitFormula_and_primeIdeal.{u, v} :
  (∀ (K : Type u) [Field K] [NumberField K] (χ : PrimitiveRayClassCharacter K),
    ∃ d : AnalyticLFunctionData,
      d.degree = Module.finrank ℚ K ∧
      (d.conductor : ℕ) = (NumberField.discr K).natAbs * Ideal.absNorm χ.conductor.finitePart ∧
      d.coeff = TauCeti.normCoeff K χ.character.toUnitaryIdealWeight.toIdealArithmeticFunction ∧
      (∀ s : ℂ, 0 < s.re → d.gammaFactor s ≠ 0) ∧
      (χ.character ≠ 1 → d.polarOrder = 0) ∧
      (χ.character = 1 → d.polarOrder = Finsupp.single 0 1 + Finsupp.single 1 1) ∧
      d.HasDirichletAgreement ∧ d.HasMeromorphicContinuation ∧
      d.HasFunctionalEquation ∧ d.IsFiniteOrder ∧
      (χ.character ≠ 1 → Differentiable ℂ (lFunction d)) ∧
      (χ.character = 1 → ∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (lFunction d) s)) ∧
  (∀ (K : Type u) [Field K] [NumberField K] (ψ : GlobalNumberFields.HeckeCharacter K),
    ψ.shift = 0 →
    (∀ t : ℝ, ψ ≠ GlobalNumberFields.HeckeCharacter.normPow K (Complex.I * t)) →
    ∀ (S : Set (HeightOneSpectrum (𝓞 K))), S.Finite →
      (fun x : ℝ ↦ GlobalNumberFields.primeIdealHeckeSum ψ S x) =o[atTop]
        fun x : ℝ ↦ x / Real.log x) ∧
  (∃ c_ZFR > (0 : ℝ), ∃ C_LO > (0 : ℝ),
    ∀ (K : Type) [Field K] [NumberField K] (𝔪 : GlobalNumberFields.Modulus K),
      (∀ (χ : GlobalNumberFields.RayClassCharacter 𝔪) (t : ℝ),
        (rayClassBandZeroCount χ t 1 : ℝ) ≤
          C_LO * (Real.log ((NumberField.discr K).natAbs * Ideal.absNorm
              (PrimitiveRayClassCharacter.of χ).conductor.finitePart : ℝ) +
            (Module.finrank ℚ K : ℝ) * Real.log (|t| + 3))) ∧
      (∀ χ : GlobalNumberFields.RayClassCharacter 𝔪,
        (∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 0 → s ≠ 0 → rayClassHeckeL χ s ≠ 0) ∧
        analyticOrderNatAt (rayClassHeckeL χ) 0 ≤ Module.finrank ℚ K ∧
        ∀ t : ℝ,
          ‖-(deriv (rayClassHeckeL χ) (-1 / 2 + (t : ℂ) * Complex.I) /
              rayClassHeckeL χ (-1 / 2 + (t : ℂ) * Complex.I))‖ ≤
            C_LO * (Real.log ((NumberField.discr K).natAbs * Ideal.absNorm
                (PrimitiveRayClassCharacter.of χ).conductor.finitePart : ℝ) +
              (Module.finrank ℚ K : ℝ) * Real.log (|t| + 3))) ∧
      ∃ exc : Option (GlobalNumberFields.RayClassCharacter 𝔪 × ℝ),
        (∀ χ₁ β₁, exc = some (χ₁, β₁) →
          ClassFieldTheory.IsRealGaloisChar χ₁ ∧
          1 - c_ZFR / Real.log ((modulusAnalyticConductor K 𝔪 : ℝ) *
            (3 : ℝ) ^ Module.finrank ℚ K) < β₁ ∧ β₁ < 1 ∧
          rayClassHeckeL χ₁ (β₁ : ℂ) = 0 ∧
          deriv (rayClassHeckeL χ₁) (β₁ : ℂ) ≠ 0) ∧
        ∀ (χ : GlobalNumberFields.RayClassCharacter 𝔪) (ρ : ℂ),
          ρ ∈ criticalStrip → rayClassHeckeL χ ρ = 0 →
          exc ≠ some (χ, ρ.re) ∨ ρ.im ≠ 0 →
          c_ZFR / Real.log ((modulusAnalyticConductor K 𝔪 : ℝ) *
            (|ρ.im| + 3) ^ Module.finrank ℚ K) ≤ 1 - ρ.re) ∧
  (∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 2 ∧
    ∃ C_ZDE > (0 : ℝ), ∃ c_ZDE : ℝ, 1 ≤ c_ZDE ∧
      ∀ (K : Type) [Field K] [NumberField K] (𝔪 : GlobalNumberFields.Modulus K) (σ T : ℝ),
        1 - δ₀ ≤ σ → σ < 1 → 1 ≤ T →
          (rayClassFamilyZeroCount K 𝔪 σ T : ℝ) ≤
            C_ZDE * ((modulusAnalyticConductor K 𝔪 : ℝ) *
              T ^ Module.finrank ℚ K) ^ (c_ZDE * (1 - σ)) ∧
          ∀ (χ₁ : GlobalNumberFields.RayClassCharacter 𝔪) (β₁ : ℝ),
            ClassFieldTheory.IsRealGaloisChar χ₁ → 0 < β₁ → β₁ < 1 →
            rayClassHeckeL χ₁ (β₁ : ℂ) = 0 →
            (rayClassFamilyZeroCountExcept K 𝔪 χ₁ β₁ σ T : ℝ) ≤
              C_ZDE * min 1 ((1 - β₁) * Real.log ((modulusAnalyticConductor K 𝔪 : ℝ) *
                T ^ Module.finrank ℚ K)) *
              ((modulusAnalyticConductor K 𝔪 : ℝ) *
                T ^ Module.finrank ℚ K) ^ (c_ZDE * (1 - σ))) ∧
  (∀ (K : Type) [Field K] [NumberField K] (𝔪 : GlobalNumberFields.Modulus K)
    (χ : GlobalNumberFields.RayClassCharacter 𝔪) {f : ℝ → ℝ},
    IsAdmissibleContourWeight f → ∀ {x : ℝ}, 1 < x →
      Summable (criticalStrip.indicator fun ρ : ℂ ↦
        (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
          bilatLaplace f (-ρ * (Real.log x : ℂ))) ∧
      MeasureTheory.Integrable (fun t : ℝ ↦
        (-(deriv (rayClassHeckeL χ) (-1 / 2 + (t : ℂ) * Complex.I) /
            rayClassHeckeL χ (-1 / 2 + (t : ℂ) * Complex.I))) *
          bilatLaplace f (-(-1 / 2 + (t : ℂ) * Complex.I) * (Real.log x : ℂ))) ∧
      ((Real.log x : ℂ)⁻¹ *
        ∑ᶠ n : ℕ, rayClassLogDerivCoeff χ n *
          (f (Real.log (n : ℝ) / Real.log x) : ℂ)) =
        Set.indicator ({1} : Set (GlobalNumberFields.RayClassCharacter 𝔪))
          (fun _ ↦ bilatLaplace f (-(Real.log x : ℂ))) χ -
          (∑' ρ : ℂ, criticalStrip.indicator (fun ρ : ℂ ↦
            (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
              bilatLaplace f (-ρ * (Real.log x : ℂ))) ρ) -
          (analyticOrderNatAt (rayClassHeckeL χ) 0 : ℂ) * bilatLaplace f 0 +
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t : ℝ,
              (-(deriv (rayClassHeckeL χ) (-1 / 2 + (t : ℂ) * Complex.I) /
                  rayClassHeckeL χ (-1 / 2 + (t : ℂ) * Complex.I))) *
                bilatLaplace f (-(-1 / 2 + (t : ℂ) * Complex.I) * (Real.log x : ℂ))) ∧
  (∃ c_Stark : ℝ, 0 < c_Stark ∧
    ∀ (L : Type u) [Field L] [NumberField L] (β₁ : ℝ),
      0 < β₁ → β₁ < 1 → dedekindZetaC L (β₁ : ℂ) = 0 →
        c_Stark / ((Nat.factorial (Module.finrank ℚ L) : ℝ) *
          ((NumberField.discr L).natAbs : ℝ) ^ (1 / (Module.finrank ℚ L : ℝ)) *
          Real.log (max ((NumberField.discr L).natAbs : ℝ) 3)) ≤ 1 - β₁) ∧
  (∀ {F : Type u} {L : Type v} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsGalois F L] {β₁ : ℝ},
    0 < β₁ → β₁ < 1 →
    dedekindZetaC L (β₁ : ℂ) = 0 → deriv (dedekindZetaC L) (β₁ : ℂ) ≠ 0 →
    ∃ E : IntermediateField F L, Module.finrank F E ≤ 2 ∧ dedekindZetaC E (β₁ : ℂ) = 0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := heckeTate_master_proof.{u, v}
  refine ⟨h1, h2, h3, ?_, h5, h6, h7⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt, C_ZDE, hC_ZDE, c_ZDE, hc_ZDE, h4'⟩ := h4
  refine ⟨δ₀, hδ₀_pos, hδ₀_lt, C_ZDE, hC_ZDE, c_ZDE, hc_ZDE,
    fun K _ _ 𝔪 σ T hσ_lo hσ_hi hT ↦ ?_⟩
  obtain ⟨h4a, h4b⟩ := h4' K 𝔪 σ T hσ_lo hσ_hi hT
  refine ⟨h4a, fun χ₁ β₁ hreal hβ₀ hβ₁ hzero₁ ↦ ?_⟩
  classical
  rw [rayClassFamilyZeroCountExcept_def]
  exact h4b χ₁ β₁ hreal hβ₀ hβ₁ hzero₁

/-! ### 3. standard Lean axioms Helper Lemmas & Bundled Corollaries -/

private lemma heckeLFunctionC_one_modulus_one.{u} (K : Type u) [Field K] [NumberField K] :
    heckeLFunctionC
        (1 : GlobalNumberFields.RayClassCharacter (GlobalNumberFields.Modulus.one K)) =
      dedekindZetaC K := by
  rw [heckeLFunctionC_def, dedekindZetaC_def,
    GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight_one,
    TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one]
  congr 1; funext s; exact (TauCeti.dedekindZeta_eq_LSeries_normCoeff_one K s).symm

private lemma heckeTate_analytic_and_LSeries_aux.{u}
    (hHT : ∀ (K : Type u) [Field K] [NumberField K] (χ : PrimitiveRayClassCharacter K),
      ∃ d : AnalyticLFunctionData,
        d.degree = Module.finrank ℚ K ∧
        (d.conductor : ℕ) = (NumberField.discr K).natAbs * Ideal.absNorm χ.conductor.finitePart ∧
        d.coeff =
          TauCeti.normCoeff K χ.character.toUnitaryIdealWeight.toIdealArithmeticFunction ∧
        (∀ s : ℂ, 0 < s.re → d.gammaFactor s ≠ 0) ∧
        (χ.character ≠ 1 → d.polarOrder = 0) ∧
        (χ.character = 1 → d.polarOrder = Finsupp.single 0 1 + Finsupp.single 1 1) ∧
        d.HasDirichletAgreement ∧ d.HasMeromorphicContinuation ∧
        d.HasFunctionalEquation ∧ d.IsFiniteOrder ∧
        (χ.character ≠ 1 → Differentiable ℂ (lFunction d)) ∧
        (χ.character = 1 → ∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (lFunction d) s)) :
    (∀ (K : Type u) [Field K] [NumberField K],
      AnalyticOnNhd ℂ (dedekindZetaC K) {(1 : ℂ)}ᶜ) ∧
    (∀ (K : Type u) [Field K] [NumberField K] {s : ℂ},
      1 < s.re → dedekindZetaC K s = NumberField.dedekindZeta K s) ∧
    (∀ {K : Type u} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} {χ : GlobalNumberFields.RayClassCharacter 𝔪},
      χ ≠ 1 → Differentiable ℂ (heckeLFunctionC χ)) ∧
    (∀ {K : Type u} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪) {s : ℂ},
      1 < s.re → heckeLFunctionC χ s =
        LSeries (TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) s) := by
  have hprim (K : Type u) [Field K] [NumberField K] (χ : PrimitiveRayClassCharacter K) :
      ∃ d : AnalyticLFunctionData,
        lFunction d = heckeLFunctionC χ.character ∧
        (∀ s : ℂ, 1 < s.re → lFunction d s =
          LSeries (TauCeti.normCoeff K χ.character.toUnitaryIdealWeight.toIdealArithmeticFunction)
            s) ∧
        (χ.character ≠ 1 → Differentiable ℂ (lFunction d)) ∧
        (χ.character = 1 → ∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (lFunction d) s) := by
    obtain ⟨d, _, _, hcoeff, hγ, hp_ne, hp_eq, hD, hM, _, _, hdiff, hana⟩ := hHT K χ
    have hp_gt (s : ℂ) (hs : 1 < s.re) : d.polarOrder s = 0 := by
      by_cases h1 : χ.character = 1
      · have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
        have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
        simp [hp_eq h1, Ne.symm hs0, Ne.symm hs1]
      · simp [hp_ne h1]
    have hγ_gt (s : ℂ) (hs : 1 < s.re) : d.gammaFactor s ≠ 0 := hγ s (zero_lt_one.trans hs)
    refine ⟨d, ?_, ?_, hdiff, hana⟩
    · rw [heckeLFunctionC_def, ← hcoeff]
      exact HasDirichletAgreement.lFunction_eq_meromorphicContinuation hD hM hp_gt hγ_gt
    · intro s hs
      rw [← hcoeff]
      exact HasDirichletAgreement.lFunction_eq_LSeries hD hM hs (hp_gt s hs) (hγ_gt s hs)
  refine ⟨fun K _ _ s hs ↦ ?_, fun K _ _ s hs ↦ ?_, fun {K} _ _ {𝔪} {χ} hχ ↦ ?_,
      fun {K} _ _ {𝔪} χ s hs ↦ ?_⟩
  · obtain ⟨d, hl, _, _, hana⟩ := hprim K (1 : PrimitiveRayClassCharacter K)
    rw [← hl.trans (heckeLFunctionC_one_modulus_one K)]
    exact hana PrimitiveRayClassCharacter.character_one s hs
  · obtain ⟨d, hl, hL, _, _⟩ := hprim K (1 : PrimitiveRayClassCharacter K)
    rw [← hl.trans (heckeLFunctionC_one_modulus_one K), hL s hs,
      PrimitiveRayClassCharacter.character_one,
      GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight_one,
      TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one,
      TauCeti.dedekindZeta_eq_LSeries_normCoeff_one]
  · have hprim_ne : (PrimitiveRayClassCharacter.of χ).character ≠ 1 := fun h1 ↦
      hχ (by rw [← PrimitiveRayClassCharacter.induced_character_of χ, h1, map_one])
    obtain ⟨d, hl, _, hdiff, _⟩ := hprim K (PrimitiveRayClassCharacter.of χ)
    have hg_diff : Differentiable ℂ fun z ↦
        heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character z *
          (PrimitiveRayClassCharacter.of χ).character.eulerCorrection 𝔪 z :=
      (hl ▸ hdiff hprim_ne).mul
        ((PrimitiveRayClassCharacter.of χ).character.differentiable_eulerCorrection 𝔪)
    rwa [show heckeLFunctionC χ = _ from funext fun s ↦
      (((meromorphicNFOn_heckeLFunctionC χ
          (Set.mem_univ s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
        (hg_diff.analyticAt s).meromorphicNFAt).mp
        (heckeLFunctionC_eventuallyEq_primitive χ s)).eq_of_nhds]
  · obtain ⟨d, hl, hL, _, _⟩ := hprim K (PrimitiveRayClassCharacter.of χ)
    rw [heckeLFunctionC_eq_primitive χ hs, ← hl, hL s hs,
      ← GlobalNumberFields.RayClassCharacter.LSeries_induced
        (PrimitiveRayClassCharacter.conductor_of_dvd χ) _ hs,
      PrimitiveRayClassCharacter.induced_character_of]

private lemma heckeTate_takagiArtin_factorization_aux
    (h1_0 : ∀ (K : Type) [Field K] [NumberField K],
      AnalyticOnNhd ℂ (dedekindZetaC K) {(1 : ℂ)}ᶜ)
    (h2_0 : ∀ (K : Type) [Field K] [NumberField K] {s : ℂ},
      1 < s.re → dedekindZetaC K s = NumberField.dedekindZeta K s)
    (h3_0 : ∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} {χ : GlobalNumberFields.RayClassCharacter 𝔪},
      χ ≠ 1 → Differentiable ℂ (heckeLFunctionC χ))
    (h4_0 : ∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪) {s : ℂ},
      1 < s.re → heckeLFunctionC χ s =
        LSeries (TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) s) :
    (∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
      [Algebra K L] [IsAbelianGalois K L] {s : ℂ},
      s ≠ 1 → dedekindZetaC L s =
        ∏ χ : Gal(L/K) →* ℂˣ,
          heckeLFunctionC (ClassFieldTheory.primitiveArtinCharacter K L χ).character s) ∧
    (∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
      [Algebra K L] [IsAbelianGalois K L]
      (E : IntermediateField K L) {s : ℂ},
      s ≠ 1 → dedekindZetaC E s =
        ∏ᶠ χ : {χ : Gal(L/K) →* ℂˣ // E.fixingSubgroup ≤ χ.ker},
          heckeLFunctionC (ClassFieldTheory.primitiveArtinCharacter K L χ.val).character s) := by
  have h5 (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
      [Algebra K L] [IsAbelianGalois K L] {s : ℂ} (hs : s ≠ 1) :
      dedekindZetaC L s =
        ∏ χ : Gal(L/K) →* ℂˣ,
          heckeLFunctionC (ClassFieldTheory.primitiveArtinCharacter K L χ).character s := by
    have hprod_ana : AnalyticOnNhd ℂ (fun z ↦ ∏ χ : Gal(L/K) →* ℂˣ,
        heckeLFunctionC (ClassFieldTheory.primitiveArtinCharacter K L χ).character z) {(1 : ℂ)}ᶜ :=
      fun z hz ↦ Finset.analyticAt_fun_prod Finset.univ fun χ _ ↦ by
        by_cases hχ : χ = 1
        · subst hχ
          rw [ClassFieldTheory.primitiveArtinCharacter_one,
            PrimitiveRayClassCharacter.character_one, heckeLFunctionC_one_modulus_one K]
          exact h1_0 K z hz
        · exact (h3_0 (mt (ClassFieldTheory.character_primitiveArtinCharacter_eq_one_iff
              (K := K) (L := L)).mp hχ)).analyticAt z
    have hpre : IsPreconnected ({(1 : ℂ)}ᶜ : Set ℂ) := (isConnected_compl_singleton_of_one_lt_rank
      (by rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num) 1).isPreconnected
    have hev : dedekindZetaC L =ᶠ[𝓝 (2 : ℂ)] fun z ↦ ∏ χ : Gal(L/K) →* ℂˣ,
        heckeLFunctionC (ClassFieldTheory.primitiveArtinCharacter K L χ).character z := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
      rw [h2_0 L hz, ClassFieldTheory.dedekindZeta_eq_prod_LSeries_primitiveArtinCharacter K L hz]
      exact Finset.prod_congr rfl fun χ _ ↦ (h4_0 _ hz).symm
    exact (h1_0 L).eqOn_of_preconnected_of_eventuallyEq
      hprod_ana hpre (by norm_num : (2 : ℂ) ∈ {(1 : ℂ)}ᶜ) hev hs
  refine ⟨h5, fun K L _ _ _ _ _ _ E s hs ↦ ?_⟩
  have : IsAbelianGalois K E := IsAbelianGalois.tower_bot K E L
  rw [h5 K E hs, ← finprod_eq_prod_of_fintype]
  let r : Gal(L/K) →* Gal(E/K) := AlgEquiv.restrictNormalHom E
  have hsurj : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective L
  have hker : r.ker = E.fixingSubgroup := IntermediateField.restrictNormalHom_ker E
  let φ : (Gal(E/K) →* ℂˣ) → {χ : Gal(L/K) →* ℂˣ // E.fixingSubgroup ≤ χ.ker} := fun ψ ↦
    ⟨ψ.comp r, fun σ hσ ↦ by
      have h1 : r σ = 1 := MonoidHom.mem_ker.mp (hker.symm ▸ hσ)
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, h1, map_one]⟩
  have hbij : Function.Bijective φ := ⟨fun ψ₁ ψ₂ h ↦ MonoidHom.ext fun τ ↦ by
      obtain ⟨σ, rfl⟩ := hsurj τ; exact DFunLike.congr_fun (congrArg Subtype.val h) σ,
    fun ⟨χ, hχ⟩ ↦ by
      have heq (σ₁ σ₂ : Gal(L/K)) (h : r σ₁ = r σ₂) : χ σ₁ = χ σ₂ := by
        have h1 : χ (σ₁ * σ₂⁻¹) = 1 := MonoidHom.mem_ker.mp (hχ (hker ▸ by
          rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]))
        rwa [map_mul, map_inv, mul_inv_eq_one] at h1
      exact ⟨⟨⟨fun τ ↦ χ (Function.surjInv hsurj τ),
          (heq _ _ (by rw [Function.surjInv_eq hsurj, map_one])).trans (map_one χ)⟩,
        fun τ₁ τ₂ ↦ (heq _ _ (by simp [Function.surjInv_eq hsurj])).trans (map_mul χ _ _)⟩,
        Subtype.ext (MonoidHom.ext fun σ ↦ heq _ _ (Function.surjInv_eq hsurj (r σ)))⟩⟩
  rw [← finprod_comp_equiv (Equiv.ofBijective φ hbij)]
  refine finprod_congr fun ψ ↦ ?_
  change heckeLFunctionC (ClassFieldTheory.primitiveArtinCharacter K E ψ).character s =
    heckeLFunctionC (ClassFieldTheory.primitiveArtinCharacter K L (ψ.comp r)).character s
  rw [show r = AlgEquiv.restrictNormalHom E from rfl, ← IntermediateField.restrictNormalHom_val,
    ClassFieldTheory.primitiveArtinCharacter_comp_restrictNormalHom K L E.val ψ]

private lemma grossencharacter_weyl_corollaries_aux.{u}
    (hPIT : ∀ (K : Type u) [Field K] [NumberField K] (ψ : GlobalNumberFields.HeckeCharacter K),
      ψ.shift = 0 →
      (∀ t : ℝ, ψ ≠ GlobalNumberFields.HeckeCharacter.normPow K (Complex.I * t)) →
      ∀ (S : Set (HeightOneSpectrum (𝓞 K))), S.Finite →
        (fun x : ℝ ↦ GlobalNumberFields.primeIdealHeckeSum ψ S x) =o[atTop]
          fun x : ℝ ↦ x / Real.log x) :
    (∀ {K : Type u} [Field K] [NumberField K] (ψ : GlobalNumberFields.HeckeCharacter K),
      ψ.shift = 0 →
      (∀ t : ℝ, ψ ≠ GlobalNumberFields.HeckeCharacter.normPow K (Complex.I * t)) →
      ∀ {S : Set (HeightOneSpectrum (𝓞 K))}, S.Finite →
        Tendsto (fun x : ℝ ↦ GlobalNumberFields.primeIdealHeckeSum ψ S x /
            (TauCeti.primeCount K Sᶜ x : ℂ)) atTop (𝓝 0)) ∧
    (∀ {K : Type u} [Field K] [NumberField K] {w : InfinitePlace K}
      {ψ : GlobalNumberFields.HeckeCharacter K},
      ψ.shift = 0 → ψ ≠ 1 →
      (∀ t : ℝ≥0ˣ, ψ (QuotientGroup.mk (GlobalNumberFields.ideleNormSection K w t)) = 1) →
      ∀ {S : Set (HeightOneSpectrum (𝓞 K))}, S.Finite →
        (fun x : ℝ ↦ GlobalNumberFields.primeIdealHeckeSum ψ S x) =o[atTop]
          fun x : ℝ ↦ x / Real.log x) ∧
    (∀ {K : Type u} [Field K] [NumberField K] {w : InfinitePlace K}
      {ψ : GlobalNumberFields.HeckeCharacter K},
      ψ.shift = 0 → ψ ≠ 1 →
      (∀ t : ℝ≥0ˣ, ψ (QuotientGroup.mk (GlobalNumberFields.ideleNormSection K w t)) = 1) →
      ∀ {S : Set (HeightOneSpectrum (𝓞 K))}, S.Finite →
        Tendsto (fun x : ℝ ↦ GlobalNumberFields.primeIdealHeckeSum ψ S x /
            (TauCeti.primeCount K Sᶜ x : ℂ)) atTop (𝓝 0)) := by
  have h7 {K : Type u} [Field K] [NumberField K] (ψ : GlobalNumberFields.HeckeCharacter K)
      (hunit : ψ.shift = 0)
      (hne : ∀ t : ℝ, ψ ≠ GlobalNumberFields.HeckeCharacter.normPow K (Complex.I * t))
      {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) :
      Tendsto (fun x : ℝ ↦ GlobalNumberFields.primeIdealHeckeSum ψ S x /
          (TauCeti.primeCount K Sᶜ x : ℂ)) atTop (𝓝 0) := by
    have ho := hPIT K ψ hunit hne S hS
    have hnz : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 :=
      (eventually_gt_atTop (1 : ℝ)).mono fun x hx ↦ (div_pos (by linarith) (Real.log_pos hx)).ne'
    have hlim_sum : Tendsto (fun x : ℝ ↦ GlobalNumberFields.primeIdealHeckeSum ψ S x /
        ((x / Real.log x : ℝ) : ℂ)) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr <|
      ho.norm_norm.tendsto_div_nhds_zero.congr fun x ↦ by simp [norm_div]
    have hSdiff : (Sᶜ ∆ (Set.univ : Set (HeightOneSpectrum (𝓞 K)))).Finite := by
      convert hS; ext v; simp [Set.mem_symmDiff]
    have hpit_Sc : TauCeti.primeCount K Sᶜ ~[atTop] fun x : ℝ ↦ x / Real.log x :=
      ((TauCeti.primeCount_sub_primeCount_isLittleO_div_log hSdiff).add
        (TauCeti.primeCount_univ_isEquivalent_div_log K).isLittleO).congr_left fun x ↦ by
        simp only [Pi.sub_apply]; ring
    have hlim_cnt : Tendsto
        (fun x : ℝ ↦ (TauCeti.primeCount K Sᶜ x : ℂ) / ((x / Real.log x : ℝ) : ℂ)) atTop (𝓝 1) := by
      have hc := (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp
        ((Asymptotics.isEquivalent_iff_tendsto_one hnz).mp hpit_Sc)
      rw [Complex.ofReal_one] at hc; exact hc.congr fun x ↦ by simp
    exact ((zero_div (1 : ℂ)) ▸ hlim_sum.div hlim_cnt one_ne_zero).congr'
      (hnz.mono fun x hx ↦ div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.mpr hx) _ _)
  exact ⟨h7,
    fun {K} _ _ _ _ hunit hψ htriv S hS ↦ hPIT K _ hunit
      (fun t ↦ GlobalNumberFields.not_eq_normPow_of_trivial_on_ideleNormSection
        hψ htriv (Complex.I * t)) S hS,
    fun {K} _ _ _ _ hunit hψ htriv _ hS ↦ h7 _ hunit
      (fun t ↦ GlobalNumberFields.not_eq_normPow_of_trivial_on_ideleNormSection
        hψ htriv (Complex.I * t)) hS⟩

private lemma weiss_shrink_aux
    (hW : ∃ c_ZFR > (0 : ℝ), ∃ C_LO > (0 : ℝ),
      ∀ (K : Type) [Field K] [NumberField K] (𝔪 : GlobalNumberFields.Modulus K),
        ∃ exc : Option (GlobalNumberFields.RayClassCharacter 𝔪 × ℝ),
          (∀ χ₁ β₁, exc = some (χ₁, β₁) →
            ClassFieldTheory.IsRealGaloisChar χ₁ ∧
            1 - c_ZFR / Real.log ((modulusAnalyticConductor K 𝔪 : ℝ) *
              (3 : ℝ) ^ Module.finrank ℚ K) < β₁ ∧ β₁ < 1 ∧
            rayClassHeckeL χ₁ (β₁ : ℂ) = 0 ∧
            deriv (rayClassHeckeL χ₁) (β₁ : ℂ) ≠ 0) ∧
          ∀ (χ : GlobalNumberFields.RayClassCharacter 𝔪) (ρ : ℂ),
            ρ ∈ criticalStrip → rayClassHeckeL χ ρ = 0 →
            exc ≠ some (χ, ρ.re) ∨ ρ.im ≠ 0 →
            c_ZFR / Real.log ((modulusAnalyticConductor K 𝔪 : ℝ) *
              (|ρ.im| + 3) ^ Module.finrank ℚ K) ≤ 1 - ρ.re)
    {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ c' > (0 : ℝ), c' ≤ c₀ ∧ ∃ C_LO > (0 : ℝ),
      ∀ (K : Type) [Field K] [NumberField K] (𝔪 : GlobalNumberFields.Modulus K),
        ∃ exc : Option (GlobalNumberFields.RayClassCharacter 𝔪 × ℝ),
          (∀ χ₁ β₁, exc = some (χ₁, β₁) →
            ClassFieldTheory.IsRealGaloisChar χ₁ ∧
            1 - c' / Real.log ((modulusAnalyticConductor K 𝔪 : ℝ) *
              (3 : ℝ) ^ Module.finrank ℚ K) < β₁ ∧ β₁ < 1 ∧
            rayClassHeckeL χ₁ (β₁ : ℂ) = 0 ∧
            deriv (rayClassHeckeL χ₁) (β₁ : ℂ) ≠ 0) ∧
          ∀ (χ : GlobalNumberFields.RayClassCharacter 𝔪) (ρ : ℂ),
            ρ ∈ criticalStrip → rayClassHeckeL χ ρ = 0 →
            exc ≠ some (χ, ρ.re) ∨ ρ.im ≠ 0 →
            c' / Real.log ((modulusAnalyticConductor K 𝔪 : ℝ) *
              (|ρ.im| + 3) ^ Module.finrank ℚ K) ≤ 1 - ρ.re := by
  obtain ⟨c_ZFR, hc_pos, C_LO, hCLO, hmain⟩ := hW
  let c' : ℝ := min c_ZFR c₀
  refine ⟨c', lt_min hc_pos hc₀, min_le_right _ _, C_LO, hCLO, fun K _ _ 𝔪 ↦ ?_⟩
  obtain ⟨exc, hexc, hzfr⟩ := hmain K 𝔪
  have hsh (ρ : ℂ) := div_le_div_of_nonneg_right (min_le_left c_ZFR c₀)
    (log_modulusConductor_mul_pow_pos (K := K) (𝔪 := 𝔪) (abs_nonneg ρ.im)).le
  rcases exc with _ | ⟨χ₁, β₁⟩
  · exact ⟨none, (fun _ _ h ↦ nomatch h),
      fun χ ρ hρ hz _ ↦ le_trans (hsh ρ) (hzfr χ ρ hρ hz (Or.inl fun h ↦ nomatch h))⟩
  · by_cases hkeep : 1 - c' / Real.log ((modulusAnalyticConductor K 𝔪 : ℝ) *
        (3 : ℝ) ^ Module.finrank ℚ K) < β₁
    · refine ⟨some (χ₁, β₁), fun _ _ hq ↦ ?_,
        fun χ ρ hρ hz hne ↦ le_trans (hsh ρ) (hzfr χ ρ hρ hz hne)⟩
      rcases Prod.mk.inj (Option.some.inj hq) with ⟨rfl, rfl⟩
      have hp := hexc χ₁ β₁ rfl; exact ⟨hp.1, hkeep, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
    · refine ⟨none, (fun _ _ h ↦ nomatch h), fun χ ρ hρ hz _ ↦ ?_⟩
      by_cases heq : some (χ₁, β₁) = some (χ, ρ.re) ∧ ρ.im = 0
      · rcases Prod.mk.inj (Option.some.inj heq.1) with ⟨rfl, hre⟩
        rw [heq.2, abs_zero, zero_add, ← hre]; linarith
      · exact le_trans (hsh ρ) (hzfr χ ρ hρ hz (not_and_or.mp heq))

private lemma rayClass_one_le_zeroCountExcept_aux
    (h1_0 : ∀ (K : Type) [Field K] [NumberField K],
      AnalyticOnNhd ℂ (dedekindZetaC K) {(1 : ℂ)}ᶜ)
    (h3_0 : ∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} {χ : GlobalNumberFields.RayClassCharacter 𝔪},
      χ ≠ 1 → Differentiable ℂ (heckeLFunctionC χ))
    (h4_0 : ∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪) {s : ℂ},
      1 < s.re → heckeLFunctionC χ s =
        LSeries (TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) s)
    {K : Type} [Field K] [NumberField K] {𝔪 : GlobalNumberFields.Modulus K}
    (χ₁ : GlobalNumberFields.RayClassCharacter 𝔪) (β₁ : ℝ) {σ T : ℝ}
    {χ : GlobalNumberFields.RayClassCharacter 𝔪} {ρ : ℂ}
    (hmem : ρ ∈ zeroBox σ T) (hρ1 : ρ ≠ 1) (hne : (χ, ρ) ≠ (χ₁, (β₁ : ℂ)))
    (hz : rayClassHeckeL χ ρ = 0) :
    1 ≤ rayClassFamilyZeroCountExcept K 𝔪 χ₁ β₁ σ T := by
  classical
  let _ : Fintype (GlobalNumberFields.RayClassGroup 𝔪) :=
    Fintype.ofFinite (GlobalNumberFields.RayClassGroup 𝔪)
  let _ : Fintype (GlobalNumberFields.RayClassCharacter 𝔪) :=
    Fintype.ofFinite (GlobalNumberFields.RayClassCharacter 𝔪)
  have han : AnalyticOnNhd ℂ (rayClassHeckeL χ) {(1 : ℂ)}ᶜ := by
    by_cases hχ : χ = 1
    · subst hχ; rw [rayClassHeckeL_one]; exact h1_0 K
    · have hprim_ne : (PrimitiveRayClassCharacter.of χ).character ≠ 1 := fun h1 ↦
        hχ (by rw [← PrimitiveRayClassCharacter.induced_character_of χ, h1, map_one])
      exact fun z _ ↦ (h3_0 hprim_ne).analyticAt z
  have h2_ne : rayClassHeckeL χ 2 ≠ 0 := by
    have hgt : (1 : ℝ) < (2 : ℂ).re := by norm_num
    rw [rayClassHeckeL_def, h4_0 _ hgt, ← TauCeti.continuedLFunctionOfWeight_eq_LSeries _ hgt]
    exact TauCeti.continuedLFunctionOfWeight_ne_zero_of_one_lt_re
      (PrimitiveRayClassCharacter.of χ).character.toUnitaryIdealWeight hgt
  obtain ⟨g, _, hgz0, hev⟩ := (han ρ hρ1).analyticOrderAt_ne_top.mp fun htop ↦ h2_ne <|
    han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (isConnected_compl_singleton_of_one_lt_rank
        (by rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num)
        1).isPreconnected
      hρ1 (analyticOrderAt_eq_top.mp htop) (by norm_num)
  have hord1 : 1 ≤ analyticOrderNatAt (rayClassHeckeL χ) ρ := by
    cases hn : analyticOrderNatAt (rayClassHeckeL χ) ρ with
    | zero =>
      have hself := hev.self_of_nhds; dsimp only at hself
      rw [hn, pow_zero, one_smul] at hself; exact absurd (hself.symm.trans hz) hgz0
    | succ k => exact Nat.succ_pos k
  have hfm : MeromorphicOn (rayClassHeckeL χ) Set.univ :=
    (meromorphicNFOn_heckeLFunctionC _).meromorphicOn
  have hdiv : (MeromorphicOn.divisor (rayClassHeckeL χ) Set.univ ρ).toNat =
      analyticOrderNatAt (rayClassHeckeL χ) ρ := by
    rw [MeromorphicOn.divisor_eq_analyticOrderNatAt hfm (han ρ hρ1) (Set.mem_univ ρ),
      Int.toNat_natCast]
  have hterm (R : Set ℂ) (hR : ρ ∈ R) (hRb : Bornology.IsBounded R) :
      1 ≤ TauCeti.zeroCount (rayClassHeckeL χ) Set.univ R := by
    have hfin := TauCeti.zeroCount_support_finite
      (MeromorphicOn.divisor_finite_inter_support (f := rayClassHeckeL χ) hRb (subset_univ _))
    rw [TauCeti.zeroCount_def, finsum_mem_eq_sum _ hfin]
    exact le_trans (hdiv.symm ▸ hord1) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (hfin.mem_toFinset.mpr ⟨hR, by rw [Function.mem_support, hdiv]; omega⟩))
  rw [rayClassFamilyZeroCountExcept_def, finsum_eq_sum_of_fintype]
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun ψ : GlobalNumberFields.RayClassCharacter 𝔪 ↦ if ψ = χ₁ then
      TauCeti.zeroCount (rayClassHeckeL ψ) Set.univ (zeroBox σ T \ {(β₁ : ℂ)})
    else rayClassZeroCount ψ σ T) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ χ))
  by_cases hχ : χ = χ₁
  · subst hχ; rw [ite_eq_left rfl]
    exact hterm _ ⟨hmem, fun h ↦ hne (Prod.ext rfl h)⟩
      ((isBounded_zeroBox σ T).subset sdiff_subset)
  · rw [ite_eq_right hχ, rayClassZeroCount_def]; exact hterm _ hmem (isBounded_zeroBox σ T)

private lemma deuringHeilbronn_of_weiss_and_zde_aux
    (hShrink : ∀ {c₀ : ℝ}, 0 < c₀ →
      ∃ c' > (0 : ℝ), c' ≤ c₀ ∧ ∃ C_LO > (0 : ℝ),
        ∀ (K : Type) [Field K] [NumberField K] (𝔪 : GlobalNumberFields.Modulus K),
          ∃ exc : Option (GlobalNumberFields.RayClassCharacter 𝔪 × ℝ),
            (∀ χ₁ β₁, exc = some (χ₁, β₁) →
              ClassFieldTheory.IsRealGaloisChar χ₁ ∧
              1 - c' / Real.log ((modulusAnalyticConductor K 𝔪 : ℝ) *
                (3 : ℝ) ^ Module.finrank ℚ K) < β₁ ∧ β₁ < 1 ∧
              rayClassHeckeL χ₁ (β₁ : ℂ) = 0 ∧
              deriv (rayClassHeckeL χ₁) (β₁ : ℂ) ≠ 0) ∧
            ∀ (χ : GlobalNumberFields.RayClassCharacter 𝔪) (ρ : ℂ),
              ρ ∈ criticalStrip → rayClassHeckeL χ ρ = 0 →
              exc ≠ some (χ, ρ.re) ∨ ρ.im ≠ 0 →
              c' / Real.log ((modulusAnalyticConductor K 𝔪 : ℝ) *
                (|ρ.im| + 3) ^ Module.finrank ℚ K) ≤ 1 - ρ.re)
    (hOneLe : ∀ {K : Type} [Field K] [NumberField K] {𝔪 : GlobalNumberFields.Modulus K}
      (χ₁ : GlobalNumberFields.RayClassCharacter 𝔪) (β₁ : ℝ) {σ T : ℝ}
      {χ : GlobalNumberFields.RayClassCharacter 𝔪} {ρ : ℂ},
      ρ ∈ zeroBox σ T → ρ ≠ 1 → (χ, ρ) ≠ (χ₁, (β₁ : ℂ)) →
      rayClassHeckeL χ ρ = 0 → 1 ≤ rayClassFamilyZeroCountExcept K 𝔪 χ₁ β₁ σ T)
    (hZDE_all : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 2 ∧
      ∃ C_ZDE > (0 : ℝ), ∃ c_ZDE : ℝ, 1 ≤ c_ZDE ∧
        ∀ (K : Type) [Field K] [NumberField K] (𝔪 : GlobalNumberFields.Modulus K) (σ T : ℝ),
          1 - δ₀ ≤ σ → σ < 1 → 1 ≤ T →
            (rayClassFamilyZeroCount K 𝔪 σ T : ℝ) ≤
              C_ZDE * ((modulusAnalyticConductor K 𝔪 : ℝ) *
                T ^ Module.finrank ℚ K) ^ (c_ZDE * (1 - σ)) ∧
            ∀ (χ₁ : GlobalNumberFields.RayClassCharacter 𝔪) (β₁ : ℝ),
              ClassFieldTheory.IsRealGaloisChar χ₁ → 0 < β₁ → β₁ < 1 →
              rayClassHeckeL χ₁ (β₁ : ℂ) = 0 →
              (rayClassFamilyZeroCountExcept K 𝔪 χ₁ β₁ σ T : ℝ) ≤
                C_ZDE * min 1 ((1 - β₁) * Real.log ((modulusAnalyticConductor K 𝔪 : ℝ) *
                  T ^ Module.finrank ℚ K)) *
                ((modulusAnalyticConductor K 𝔪 : ℝ) *
                  T ^ Module.finrank ℚ K) ^ (c_ZDE * (1 - σ))) :
    ∃ c_DH > (0 : ℝ),
      ∀ (K : Type) [Field K] [NumberField K] (𝔪 : GlobalNumberFields.Modulus K),
        ∃ exc : Option (GlobalNumberFields.RayClassCharacter 𝔪 × ℝ),
          (∀ χ₁ β₁, exc = some (χ₁, β₁) →
            ClassFieldTheory.IsRealGaloisChar χ₁ ∧
            1 - c_DH / Real.log ((modulusAnalyticConductor K 𝔪 : ℝ) *
              (3 : ℝ) ^ Module.finrank ℚ K) < β₁ ∧ β₁ < 1 ∧
            rayClassHeckeL χ₁ (β₁ : ℂ) = 0 ∧
            deriv (rayClassHeckeL χ₁) (β₁ : ℂ) ≠ 0 ∧
            ∀ (χ : GlobalNumberFields.RayClassCharacter 𝔪) (ρ : ℂ),
              ρ ∈ criticalStrip → rayClassHeckeL χ ρ = 0 →
              (χ, ρ) ≠ (χ₁, (β₁ : ℂ)) →
              min c_DH (c_DH * Real.log (((1 - β₁) *
                Real.log ((modulusAnalyticConductor K 𝔪 : ℝ) *
                  (|ρ.im| + 3) ^ Module.finrank ℚ K))⁻¹) /
                Real.log ((modulusAnalyticConductor K 𝔪 : ℝ) *
                  (|ρ.im| + 3) ^ Module.finrank ℚ K)) ≤ 1 - ρ.re) ∧
          ∀ (χ : GlobalNumberFields.RayClassCharacter 𝔪) (ρ : ℂ),
            ρ ∈ criticalStrip → rayClassHeckeL χ ρ = 0 →
            exc ≠ some (χ, ρ.re) ∨ ρ.im ≠ 0 →
            c_DH / Real.log ((modulusAnalyticConductor K 𝔪 : ℝ) *
              (|ρ.im| + 3) ^ Module.finrank ℚ K) ≤ 1 - ρ.re := by
  obtain ⟨δ₀, hδ0, _, C_ZDE, hCZDE, c_ZDE, hcZDE, hZDE⟩ := hZDE_all
  have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  obtain ⟨c', hc'_pos, hc'_cap, _, _, hW⟩ :=
    hShrink (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hlog3)
  let C₁ : ℝ := C_ZDE + 2; have hlogC₁ : 0 < Real.log C₁ := Real.log_pos (by dsimp [C₁]; linarith)
  have hcZDE_pos : 0 < c_ZDE := by linarith
  let c_DH : ℝ := min (min (c' / (2 * Real.log C₁ + 1)) δ₀) (1 / (2 * c_ZDE))
  have hcDH_pos : 0 < c_DH := lt_min (lt_min (by positivity) hδ0) (by positivity)
  have hcDH_div : c_DH ≤ c' / (2 * Real.log C₁ + 1) :=
    le_trans (min_le_left _ _) (min_le_left _ _)
  have hcDH_c' : c_DH ≤ c' := le_trans hcDH_div (div_le_self hc'_pos.le (by linarith))
  have hcDH_δ : c_DH ≤ δ₀ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hcDH_inv : c_DH ≤ 1 / (2 * c_ZDE) := min_le_right _ _
  refine ⟨c_DH, hcDH_pos, fun K _ _ 𝔪 ↦ ?_⟩
  obtain ⟨exc', hexc', hzfr'⟩ := hW K 𝔪
  have hsh (ρ : ℂ) := div_le_div_of_nonneg_right hcDH_c'
    (log_modulusConductor_mul_pow_pos (K := K) (𝔪 := 𝔪) (abs_nonneg ρ.im)).le
  rcases exc' with _ | ⟨χ₁, β₁⟩
  · exact ⟨none, (fun _ _ h ↦ nomatch h),
      fun χ ρ hρ hz _ ↦ le_trans (hsh ρ) (hzfr' χ ρ hρ hz (Or.inl fun h ↦ nomatch h))⟩
  · by_cases hkeep : 1 - c_DH / Real.log ((modulusAnalyticConductor K 𝔪 : ℝ) *
        (3 : ℝ) ^ Module.finrank ℚ K) < β₁
    · refine ⟨some (χ₁, β₁), fun _ _ hq ↦ ?_,
        fun χ ρ hρ hz hne ↦ le_trans (hsh ρ) (hzfr' χ ρ hρ hz hne)⟩
      rcases Prod.mk.inj (Option.some.inj hq) with ⟨rfl, rfl⟩
      obtain ⟨hreal, _, hp_lt1, hp_zero, hp_deriv⟩ := hexc' χ₁ β₁ rfl
      have hp_pos : 0 < β₁ := by
        have h3 := three_le_modulusConductor_mul_pow (K := K) (𝔪 := 𝔪) (le_refl (0 : ℝ))
        rw [zero_add] at h3
        have hlog0 : Real.log 3 ≤ Real.log ((modulusAnalyticConductor K 𝔪 : ℝ) *
            (3 : ℝ) ^ Module.finrank ℚ K) := Real.log_le_log (by norm_num) h3
        have : c_DH / Real.log ((modulusAnalyticConductor K 𝔪 : ℝ) *
            (3 : ℝ) ^ Module.finrank ℚ K) ≤ 1 / 2 :=
          (div_le_iff₀ (lt_of_lt_of_le hlog3 hlog0)).mpr (by nlinarith [hcDH_c', hc'_cap])
        linarith
      refine ⟨hreal, hkeep, hp_lt1, hp_zero, hp_deriv, fun χ ρ hρ hz hne ↦ ?_⟩
      by_cases hσ : ρ.re < 1 - δ₀
      · exact le_trans (min_le_left _ _) (by linarith)
      · push Not at hσ; refine le_trans (min_le_right _ _) ?_
        set T : ℝ := |ρ.im| + 3
        set M : ℝ := (modulusAnalyticConductor K 𝔪 : ℝ) * T ^ Module.finrank ℚ K
        have hM : 0 < M := lt_of_lt_of_le (by norm_num)
          (three_le_modulusConductor_mul_pow (K := K) (𝔪 := 𝔪) (abs_nonneg _))
        have hlogM : 0 < Real.log M :=
          log_modulusConductor_mul_pow_pos (K := K) (𝔪 := 𝔪) (abs_nonneg _)
        set u : ℝ := (1 - β₁) * Real.log M; have hu : 0 < u := mul_pos (by linarith) hlogM
        set X : ℝ := u⁻¹; have hX_pos : 0 < X := inv_pos.mpr hu
        have hρm := (mem_criticalStrip_iff ρ).mp hρ
        by_cases hX : X ≤ C₁ ^ 2
        · by_cases hlogX : Real.log X ≤ 0
          · exact le_trans (div_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos hcDH_pos.le hlogX) hlogM.le) (by linarith [hρm.2])
          · push Not at hlogX
            have hlogX_le : Real.log X ≤ 2 * Real.log C₁ + 1 := by
              have h1 := Real.log_le_log hX_pos hX; rw [Real.log_pow] at h1
              push_cast at h1; linarith
            exact le_trans (div_le_div_of_nonneg_right
              ((mul_le_mul hcDH_div hlogX_le hlogX.le (by positivity)).trans_eq
                (div_mul_cancel₀ c' (by positivity))) hlogM.le) (hzfr' χ ρ hρ hz <| by
                by_contra hcon; push Not at hcon
                rcases Prod.mk.inj (Option.some.inj hcon.1) with ⟨rfl, rfl⟩
                exact hne (Prod.ext rfl (Complex.ext rfl
                  (hcon.2.trans (Complex.ofReal_im ρ.re).symm))))
        · push Not at hX
          have h1_le : (1 : ℝ) ≤ C₁ * u * M ^ (c_ZDE * (1 - ρ.re)) := le_trans
            (Nat.one_le_cast.mpr (hOneLe χ₁ β₁
              ((mem_zeroBox_iff _ _ _).mpr ⟨le_rfl, hρm.2.le, by dsimp [T]; linarith⟩)
              (fun h ↦ by subst h; have h1re : (1 : ℂ).re = 1 := Complex.one_re; linarith [hρm.2])
              hne hz))
            (le_trans ((hZDE K 𝔪 ρ.re T hσ hρm.2
                (by dsimp [T]; linarith [abs_nonneg ρ.im])).2 χ₁ β₁ hreal hp_pos hp_lt1 hp_zero)
              (mul_le_mul_of_nonneg_right (by
                by_cases hm0 : 0 ≤ min 1 u
                · exact mul_le_mul (by dsimp [C₁]; linarith) (min_le_right 1 u) hm0 (by positivity)
                · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hCZDE.le (le_of_not_ge hm0))
                    (by positivity)) (Real.rpow_pos_of_pos hM _).le))
          have hXC₁ : X / C₁ ≤ M ^ (c_ZDE * (1 - ρ.re)) := (div_le_iff₀ (by positivity)).mpr <| by
            have hmul := mul_le_mul_of_nonneg_left h1_le hX_pos.le
            have hXu : X * (C₁ * u * M ^ (c_ZDE * (1 - ρ.re))) =
                C₁ * M ^ (c_ZDE * (1 - ρ.re)) := by dsimp [X]; field_simp [hu.ne']
            linarith
          have hsqrt : Real.sqrt X ≤ X / C₁ := (le_div_iff₀ (by positivity)).mpr <| by
            have hC₁s : C₁ ≤ Real.sqrt X := by
              have hsq := Real.sqrt_le_sqrt hX.le
              rwa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ C₁)] at hsq
            linarith [(mul_le_mul_of_nonneg_right hC₁s (Real.sqrt_nonneg X)).trans_eq
              (Real.mul_self_sqrt hX_pos.le)]
          have hlog_ineq := Real.log_le_log (Real.sqrt_pos.mpr hX_pos) (le_trans hsqrt hXC₁)
          rw [Real.log_sqrt hX_pos.le, Real.log_rpow hM] at hlog_ineq
          have hlogX : 0 < Real.log X := Real.log_pos (by dsimp [C₁] at hX; nlinarith)
          refine (div_le_iff₀ hlogM).mpr
            (le_trans (mul_le_mul_of_nonneg_right hcDH_inv hlogX.le) ?_)
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
    · refine ⟨none, (fun _ _ h ↦ nomatch h), fun χ ρ hρ hz _ ↦ ?_⟩
      by_cases heq : some (χ₁, β₁) = some (χ, ρ.re) ∧ ρ.im = 0
      · rcases Prod.mk.inj (Option.some.inj heq.1) with ⟨rfl, hre⟩
        rw [heq.2, abs_zero, zero_add, ← hre]; linarith
      · exact le_trans (hsh ρ) (hzfr' χ ρ hρ hz (not_and_or.mp heq))

private lemma stark_effective_corollaries_aux.{u}
    (hStark : ∃ c_Stark : ℝ, 0 < c_Stark ∧
      ∀ (L : Type u) [Field L] [NumberField L] (β₁ : ℝ),
        0 < β₁ → β₁ < 1 → dedekindZetaC L (β₁ : ℂ) = 0 →
          c_Stark / ((Nat.factorial (Module.finrank ℚ L) : ℝ) *
            ((NumberField.discr L).natAbs : ℝ) ^ (1 / (Module.finrank ℚ L : ℝ)) *
            Real.log (max ((NumberField.discr L).natAbs : ℝ) 3)) ≤ 1 - β₁) :
    (∃ c_Stark : ℝ, 0 < c_Stark ∧
      ∀ (L : Type u) [Field L] [NumberField L], 1 < Module.finrank ℚ L →
        ∀ {β₁ : ℝ}, 0 < β₁ → β₁ < 1 → dedekindZetaC L (β₁ : ℂ) = 0 →
          c_Stark / ((Nat.factorial (Module.finrank ℚ L) : ℝ) *
            ((NumberField.discr L).natAbs : ℝ) ^ (1 / (Module.finrank ℚ L : ℝ)) *
            Real.log ((NumberField.discr L).natAbs : ℝ)) ≤ 1 - β₁) ∧
    (∃ c_Stark : ℝ, 0 < c_Stark ∧
      ∀ (L : Type u) [Field L] [NumberField L] {β₁ : ℝ},
        0 < β₁ → β₁ < 1 → dedekindZetaC L (β₁ : ℂ) = 0 →
          c_Stark / (((Module.finrank ℚ L : ℝ) ^ Module.finrank ℚ L) *
            ((NumberField.discr L).natAbs : ℝ) ^ (1 / (Module.finrank ℚ L : ℝ)) *
            Real.log (max ((NumberField.discr L).natAbs : ℝ) 3)) ≤ 1 - β₁) := by
  obtain ⟨c_Stark, hc, hbound⟩ := hStark
  refine ⟨⟨c_Stark, hc, fun L _ _ hL _ hβ0 hβ1 hz ↦ ?_⟩,
    ⟨c_Stark, hc, fun L _ _ β₁ hβ0 hβ1 hz ↦ ?_⟩⟩
  · have h := hbound L _ hβ0 hβ1 hz
    rwa [max_eq_left (Nat.ofNat_le_cast.mpr
      (ClassFieldTheory.three_le_natAbs_discr_of_one_lt_finrank hL))] at h
  · set nL : ℕ := Module.finrank ℚ L; set D : ℝ := ((NumberField.discr L).natAbs : ℝ)
    have hDL : 0 < D :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (discr_ne_zero L)))
    have hlog : 0 < Real.log (max D 3) :=
      Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_right D 3))
    have hden_pos : 0 < (Nat.factorial nL : ℝ) * D ^ (1 / (nL : ℝ)) * Real.log (max D 3) :=
      mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Real.rpow_pos_of_pos hDL _)) hlog
    have hden_le : (Nat.factorial nL : ℝ) * D ^ (1 / (nL : ℝ)) * Real.log (max D 3) ≤
        ((nL : ℝ) ^ nL) * D ^ (1 / (nL : ℝ)) * Real.log (max D 3) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.factorial_le_pow nL) (Real.rpow_pos_of_pos hDL _).le) hlog.le
    exact le_trans (div_le_div_of_nonneg_left hc.le hden_pos hden_le) (hbound L β₁ hβ0 hβ1 hz)

private lemma stark_abelian_conductor_sq_aux
    (h6 : ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
      [Algebra K L] [IsAbelianGalois K L] (E : IntermediateField K L) {s : ℂ},
      s ≠ 1 → dedekindZetaC E s =
        ∏ᶠ χ : {χ : Gal(L/K) →* ℂˣ // E.fixingSubgroup ≤ χ.ker},
          heckeLFunctionC (ClassFieldTheory.primitiveArtinCharacter K L χ.val).character s)
    (hStark0 : ∃ c_Stark : ℝ, 0 < c_Stark ∧
      ∀ (L : Type) [Field L] [NumberField L] (β₁ : ℝ),
        0 < β₁ → β₁ < 1 → dedekindZetaC L (β₁ : ℂ) = 0 →
          c_Stark / ((Nat.factorial (Module.finrank ℚ L) : ℝ) *
            ((NumberField.discr L).natAbs : ℝ) ^ (1 / (Module.finrank ℚ L : ℝ)) *
            Real.log (max ((NumberField.discr L).natAbs : ℝ) 3)) ≤ 1 - β₁) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
        [Algebra K L] [IsAbelianGalois K L],
        2 ≤ abelianAnalyticConductor K L →
        ∀ {χ₁ : Gal(L/K) →* ℂˣ}, ClassFieldTheory.IsRealGaloisChar χ₁ →
          ∀ {β₁ : ℝ}, 0 < β₁ → β₁ < 1 → abelianHeckeL K L χ₁ (β₁ : ℂ) = 0 →
            c / ((abelianAnalyticConductor K L : ℝ) ^ 2 *
              Real.log (abelianAnalyticConductor K L : ℝ)) ≤ 1 - β₁ := by
  classical
  obtain ⟨c_Stark, hc, hstark⟩ := hStark0
  refine ⟨c_Stark / 4, by positivity, fun K L _ _ _ _ _ _ hQ χ₁ hreal β₁ hβ0 hβ1 hz ↦ ?_⟩
  set Q : ℝ := (abelianAnalyticConductor K L : ℝ); set nK : ℕ := Module.finrank ℚ K
  have hnK1 : 1 ≤ nK := Module.finrank_pos; have hQ2 : (2 : ℝ) ≤ Q := Nat.ofNat_le_cast.mpr hQ
  have hDK1 : 1 ≤ (NumberField.discr K).natAbs :=
    Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K))
  have hM1 := ClassFieldTheory.one_le_maxConductorNorm K L
  by_cases hχ1 : χ₁ = 1
  · subst hχ1; rw [abelianHeckeL_one] at hz
    have hQ_ge : (NumberField.discr K).natAbs * nK ^ nK ≤ abelianAnalyticConductor K L := by
      rw [abelianAnalyticConductor_def]
      exact le_trans (by rw [mul_one]) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM1))
    have hDK_Q : ((NumberField.discr K).natAbs : ℝ) ≤ Q :=
      Nat.cast_le.mpr (le_trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hnK1)) hQ_ge)
    have hDK_rpow : ((NumberField.discr K).natAbs : ℝ) ^ (1 / (nK : ℝ)) ≤
        (NumberField.discr K).natAbs :=
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hDK1)
        (div_le_one_of_le₀ (Nat.one_le_cast.mpr hnK1) (by positivity))).trans_eq (Real.rpow_one _)
    have hleQ : (Nat.factorial nK : ℝ) * ((NumberField.discr K).natAbs : ℝ) ^ (1 / (nK : ℝ)) ≤
        Q := by
      have hcast : ((NumberField.discr K).natAbs : ℝ) * ((nK : ℝ) ^ nK) ≤ Q := by
        dsimp only [Q]; exact_mod_cast hQ_ge
      calc (Nat.factorial nK : ℝ) * ((NumberField.discr K).natAbs : ℝ) ^ (1 / (nK : ℝ))
          ≤ ((nK : ℝ) ^ nK) * ((NumberField.discr K).natAbs : ℝ) :=
            mul_le_mul (by exact_mod_cast Nat.factorial_le_pow nK) hDK_rpow (by positivity)
              (by positivity)
        _ = ((NumberField.discr K).natAbs : ℝ) * ((nK : ℝ) ^ nK) := mul_comm _ _
        _ ≤ Q := hcast
    exact (stark_div_ge_of_denom_le hc hQ2 (Nat.cast_pos.mpr hDK1) (by nlinarith)
      (by nlinarith)).trans (hstark K β₁ hβ0 hβ1 hz)
  · let E : IntermediateField K L := IntermediateField.fixedField χ₁.ker
    have hfix : E.fixingSubgroup = χ₁.ker := IntermediateField.fixingSubgroup_fixedField χ₁.ker
    have hdegKE : Module.finrank K E = 2 := by
      have h1 := Module.finrank_mul_finrank K E L
      rw [IntermediateField.finrank_fixedField_eq_card χ₁.ker] at h1
      have h2 : Nat.card χ₁.ker * 2 = Module.finrank K L := by
        rw [← index_ker_eq_two_of_isRealGaloisChar hreal hχ1, Subgroup.card_mul_index,
          IsGalois.card_aut_eq_finrank]
      have : 0 < Nat.card χ₁.ker := Nat.card_pos; nlinarith
    have hdegQE : Module.finrank ℚ E = 2 * nK := by
      have := (Module.finrank_mul_finrank ℚ K E).symm; rw [hdegKE, mul_comm] at this; exact this
    have hβ_ne1 : (β₁ : ℂ) ≠ 1 := fun h ↦
      hβ1.ne (Complex.ofReal_inj.mp (h.trans Complex.ofReal_one.symm))
    have hzetaE : dedekindZetaC E (β₁ : ℂ) = 0 := by
      rw [h6 K L E hβ_ne1, finprod_eq_prod_of_fintype]
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨χ₁, hfix.le⟩ :
        {χ : Gal(L/K) →* ℂˣ // E.fixingSubgroup ≤ χ.ker}))
        (by simpa [abelianHeckeL_def] using hz)
    have hDE_le : (NumberField.discr E).natAbs ≤
        ((NumberField.discr K).natAbs * ClassFieldTheory.maxConductorNorm K L) ^ 2 :=
      (ClassFieldTheory.natAbs_discr_le_mul_maxConductorNorm_pow K E).trans
        (by rw [hdegKE]; exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _
          ((ClassFieldTheory.maxConductorNorm_le_iff K E).mpr fun ψ ↦ by
            rw [← ClassFieldTheory.primitiveArtinCharacter_comp_restrictNormalHom K L E.val ψ]
            exact ClassFieldTheory.absNorm_conductor_primitiveArtinCharacter_le_maxConductorNorm
              K L _)) 2)
    set B : ℝ := ((NumberField.discr K).natAbs : ℝ) *
      (ClassFieldTheory.maxConductorNorm K L : ℝ)
    have hB1 : 1 ≤ B := by
      have : (1 : ℝ) ≤ (NumberField.discr K).natAbs := Nat.one_le_cast.mpr hDK1
      have : (1 : ℝ) ≤ ClassFieldTheory.maxConductorNorm K L := Nat.one_le_cast.mpr hM1
      dsimp [B]; nlinarith
    have hDE_rpow : ((NumberField.discr E).natAbs : ℝ) ^ (1 / ((2 * nK : ℕ) : ℝ)) ≤ B := by
      have hcast : ((NumberField.discr E).natAbs : ℝ) ≤ B ^ 2 := by
        dsimp only [B]; exact_mod_cast hDE_le
      calc ((NumberField.discr E).natAbs : ℝ) ^ (1 / ((2 * nK : ℕ) : ℝ))
          ≤ (B ^ 2) ^ (1 / ((2 * nK : ℕ) : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hcast (by positivity)
        _ = B ^ (1 / (nK : ℝ)) := by
            rw [← Real.rpow_natCast B 2, ← Real.rpow_mul (by linarith)]
            congr 1; push_cast; field_simp
        _ ≤ B := (Real.rpow_le_rpow_of_exponent_le hB1 (div_le_one_of_le₀
            (Nat.one_le_cast.mpr hnK1) (by positivity))).trans_eq (Real.rpow_one B)
    have hprod : (Nat.factorial (2 * nK) : ℝ) *
        ((NumberField.discr E).natAbs : ℝ) ^ (1 / ((2 * nK : ℕ) : ℝ)) ≤ 2 * Q ^ 2 :=
      (mul_le_mul (show (Nat.factorial (2 * nK) : ℝ) ≤ 2 * ((nK ^ nK : ℕ) : ℝ) ^ 2 by
          exact_mod_cast factorial_two_mul_le_two_mul_pow_sq hnK1)
        (hDE_rpow.trans (by nlinarith : B ≤ B ^ 2)) (by positivity) (by positivity)).trans_eq
        (by dsimp [Q, B]; rw [abelianAnalyticConductor_def]; push_cast; ring)
    have hDE_Q2 : ((NumberField.discr E).natAbs : ℝ) ≤ Q ^ 2 := by
      have hleQ : (NumberField.discr K).natAbs * ClassFieldTheory.maxConductorNorm K L ≤
          abelianAnalyticConductor K L := by
        rw [abelianAnalyticConductor_def]
        exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hnK1)
      have hnat := hDE_le.trans (Nat.pow_le_pow_left hleQ 2)
      dsimp only [Q]; exact_mod_cast hnat
    have hE := hstark E β₁ hβ0 hβ1 hzetaE; rw [hdegQE] at hE
    exact (stark_div_ge_of_denom_le hc hQ2 (Nat.cast_pos.mpr (Nat.pos_of_ne_zero
      (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero E)))) hDE_Q2 hprod).trans hE

private lemma heilbronnStark_unique_abelian_aux
    (h1_0 : ∀ (K : Type) [Field K] [NumberField K],
      AnalyticOnNhd ℂ (dedekindZetaC K) {(1 : ℂ)}ᶜ)
    (h3_0 : ∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} {χ : GlobalNumberFields.RayClassCharacter 𝔪},
      χ ≠ 1 → Differentiable ℂ (heckeLFunctionC χ))
    (h5 : ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
      [Algebra K L] [IsAbelianGalois K L] {s : ℂ},
      s ≠ 1 → dedekindZetaC L s =
        ∏ χ : Gal(L/K) →* ℂˣ,
          heckeLFunctionC (ClassFieldTheory.primitiveArtinCharacter K L χ).character s)
    (h6 : ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
      [Algebra K L] [IsAbelianGalois K L] (E : IntermediateField K L) {s : ℂ},
      s ≠ 1 → dedekindZetaC E s =
        ∏ᶠ χ : {χ : Gal(L/K) →* ℂˣ // E.fixingSubgroup ≤ χ.ker},
          heckeLFunctionC (ClassFieldTheory.primitiveArtinCharacter K L χ.val).character s)
    (hHS0 : ∀ {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
      [Algebra F L] [IsGalois F L] {β₁ : ℝ},
      0 < β₁ → β₁ < 1 →
      dedekindZetaC L (β₁ : ℂ) = 0 → deriv (dedekindZetaC L) (β₁ : ℂ) ≠ 0 →
      ∃ E : IntermediateField F L, Module.finrank F E ≤ 2 ∧ dedekindZetaC E (β₁ : ℂ) = 0)
    {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsAbelianGalois F L] {β₁ : ℝ}
    (hβ0 : 0 < β₁) (hβ1 : β₁ < 1)
    (hzL : dedekindZetaC L (β₁ : ℂ) = 0) (hsimple : deriv (dedekindZetaC L) (β₁ : ℂ) ≠ 0)
    (hF_ne : dedekindZetaC F (β₁ : ℂ) ≠ 0) :
    ∃! E : IntermediateField F L, Module.finrank F E = 2 ∧ dedekindZetaC E (β₁ : ℂ) = 0 := by
  classical
  have hβ_ne1 : (β₁ : ℂ) ≠ 1 := fun h ↦
    hβ1.ne (Complex.ofReal_inj.mp (h.trans Complex.ofReal_one.symm))
  obtain ⟨E₀, hE₀_le, hzE₀⟩ := hHS0 (F := F) hβ0 hβ1 hzL hsimple
  have hE₀_pos : 1 ≤ Module.finrank F E₀ := Module.finrank_pos
  have hE₀_two : Module.finrank F E₀ = 2 := by
    rcases (by omega : Module.finrank F E₀ = 1 ∨ Module.finrank F E₀ = 2) with h1 | h2
    · have hbot := IntermediateField.finrank_eq_one_iff.mp h1; subst hbot
      exact False.elim (hF_ne (by
        rw [← dedekindZetaC_eq_of_ringEquiv (IntermediateField.botEquiv F L).toRingEquiv]
        exact hzE₀))
    · exact h2
  refine ⟨E₀, ⟨hE₀_two, hzE₀⟩, fun E ⟨hE_two, hzE⟩ ↦ ?_⟩
  by_contra hne
  have hex_char (K₁ : IntermediateField F L) (hK₁ : Module.finrank F K₁ = 2)
      (hzK₁ : dedekindZetaC K₁ (β₁ : ℂ) = 0) :
      ∃ χ : Gal(L/F) →* ℂˣ, χ.ker = K₁.fixingSubgroup ∧ abelianHeckeL F L χ (β₁ : ℂ) = 0 := by
    rw [h6 F L K₁ hβ_ne1, finprod_eq_prod_of_fintype, Finset.prod_eq_zero_iff] at hzK₁
    obtain ⟨⟨χ, hχle⟩, _, hχz⟩ := hzK₁
    rw [← abelianHeckeL_def] at hχz
    have hχne1 : χ ≠ 1 := fun h1 ↦ by subst h1; rw [abelianHeckeL_one] at hχz; exact hF_ne hχz
    have hidx : K₁.fixingSubgroup.index = 2 := by
      have h1 := Module.finrank_mul_finrank F K₁ L
      have hcard := IntermediateField.finrank_fixedField_eq_card K₁.fixingSubgroup
      rw [IntermediateField.fixedField_fixingSubgroup K₁] at hcard
      have h2 : Nat.card K₁.fixingSubgroup * K₁.fixingSubgroup.index = Module.finrank F L := by
        rw [Subgroup.card_mul_index, IsGalois.card_aut_eq_finrank]
      rw [hK₁, hcard] at h1; have : 0 < Nat.card K₁.fixingSubgroup := Nat.card_pos; nlinarith
    have hidx_eq : χ.ker.index = 2 := by
      have hdvd := Subgroup.index_dvd_of_le hχle; rw [hidx] at hdvd
      have hle := Nat.le_of_dvd (by decide) hdvd
      have hpos : 0 < χ.ker.index := Subgroup.index_pos
      have hne1 : χ.ker.index ≠ 1 := fun h1 ↦ hχne1 (MonoidHom.ext fun g ↦
        MonoidHom.mem_ker.mp ((Subgroup.index_eq_one.mp h1).symm ▸ Subgroup.mem_top g))
      omega
    have hcard_eq : Nat.card χ.ker = Nat.card K₁.fixingSubgroup := by
      have h1 := Subgroup.card_mul_index χ.ker; have h2 := Subgroup.card_mul_index K₁.fixingSubgroup
      rw [hidx_eq] at h1; rw [hidx] at h2; omega
    exact ⟨χ, (Subgroup.eq_of_le_of_card_ge hχle hcard_eq.le).symm, hχz⟩
  obtain ⟨χ₁, hker₁, hχ₁z⟩ := hex_char E hE_two hzE
  obtain ⟨χ₂, hker₂, hχ₂z⟩ := hex_char E₀ hE₀_two hzE₀
  have hχne : χ₁ ≠ χ₂ := fun heq ↦ hne <| by
    rw [← IntermediateField.fixedField_fixingSubgroup E,
      ← IntermediateField.fixedField_fixingSubgroup E₀, hker₁.symm.trans (heq ▸ hker₂)]
  let P : ℂ → ℂ := fun s ↦ ∏ χ ∈ (Finset.univ.erase χ₁).erase χ₂, abelianHeckeL F L χ s
  have hev : dedekindZetaC L =ᶠ[𝓝 (β₁ : ℂ)]
      fun s ↦ abelianHeckeL F L χ₁ s * (abelianHeckeL F L χ₂ s * P s) := by
    filter_upwards [(isOpen_compl_singleton (x := (1 : ℂ))).mem_nhds hβ_ne1] with s hs
    rw [h5 F L hs]; simp_rw [← abelianHeckeL_def]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ χ₁),
      ← Finset.mul_prod_erase (Finset.univ.erase χ₁) _
        (Finset.mem_erase.mpr ⟨hχne.symm, Finset.mem_univ χ₂⟩)]
  have hd (χ : Gal(L/F) →* ℂˣ) : DifferentiableAt ℂ (abelianHeckeL F L χ) (β₁ : ℂ) := by
    by_cases hχ : χ = 1
    · subst hχ; rw [abelianHeckeL_one]; exact (h1_0 F (β₁ : ℂ) hβ_ne1).differentiableAt
    · rw [abelianHeckeL_def]
      exact (h3_0 (mt (ClassFieldTheory.character_primitiveArtinCharacter_eq_one_iff F L).mp
        hχ)).differentiableAt
  exact hsimple <| by
    rw [hev.deriv_eq, deriv_fun_mul (hd χ₁) ((hd χ₂).fun_mul
      (DifferentiableAt.fun_finsetProd fun χ _ ↦ hd χ)), hχ₁z, hχ₂z, zero_mul, mul_zero,
      zero_mul, zero_add]

/-- **Bundled corollaries of global Hecke–Tate continuation, Hecke's Größencharacter prime ideal
theorem, Weiss's zero-free region, log-free zero density, Stark's bound, and Heilbronn–Stark
descent** (under standard Lean axioms):
1–9. Global analyticity and half-plane agreement of `dedekindZetaC K` and `heckeLFunctionC χ`,
   global Takagi–Artin factorization (including intermediate fields), Weyl equidistribution
   average cancellation, and norm-section prime-ideal cancellation.
10–16. Constant-shrinking refinement of Weiss's zero-free region, quantitative Deuring–Heilbronn
   zero repulsion, Stark's bounds for `1 < [L : ℚ]`, `n^n`, and abelian conductor squares, general
   unique-quadratic-subfield descent, and abelian quadratic-subfield uniqueness. -/
theorem heckeContinuation_and_zeroExplicit_corollaries.{u, v} :
    (∀ (K : Type u) [Field K] [NumberField K],
      AnalyticOnNhd ℂ (dedekindZetaC K) {(1 : ℂ)}ᶜ) ∧
    (∀ (K : Type u) [Field K] [NumberField K] {s : ℂ},
      1 < s.re → dedekindZetaC K s = NumberField.dedekindZeta K s) ∧
    (∀ {K : Type u} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} {χ : GlobalNumberFields.RayClassCharacter 𝔪},
      χ ≠ 1 → Differentiable ℂ (heckeLFunctionC χ)) ∧
    (∀ {K : Type u} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪) {s : ℂ},
      1 < s.re → heckeLFunctionC χ s =
        LSeries (TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) s) ∧
    (∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
      [Algebra K L] [IsAbelianGalois K L] {s : ℂ},
      s ≠ 1 → dedekindZetaC L s =
        ∏ χ : Gal(L/K) →* ℂˣ,
          heckeLFunctionC (ClassFieldTheory.primitiveArtinCharacter K L χ).character s) ∧
    (∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
      [Algebra K L] [IsAbelianGalois K L]
      (E : IntermediateField K L) {s : ℂ},
      s ≠ 1 → dedekindZetaC E s =
        ∏ᶠ χ : {χ : Gal(L/K) →* ℂˣ // E.fixingSubgroup ≤ χ.ker},
          heckeLFunctionC (ClassFieldTheory.primitiveArtinCharacter K L χ.val).character s) ∧
    (∀ {K : Type u} [Field K] [NumberField K] (ψ : GlobalNumberFields.HeckeCharacter K),
      ψ.shift = 0 →
      (∀ t : ℝ, ψ ≠ GlobalNumberFields.HeckeCharacter.normPow K (Complex.I * t)) →
      ∀ {S : Set (HeightOneSpectrum (𝓞 K))}, S.Finite →
        Tendsto (fun x : ℝ ↦ GlobalNumberFields.primeIdealHeckeSum ψ S x /
            (TauCeti.primeCount K Sᶜ x : ℂ)) atTop (𝓝 0)) ∧
    (∀ {K : Type u} [Field K] [NumberField K] {w : InfinitePlace K}
      {ψ : GlobalNumberFields.HeckeCharacter K},
      ψ.shift = 0 → ψ ≠ 1 →
      (∀ t : ℝ≥0ˣ, ψ (QuotientGroup.mk (GlobalNumberFields.ideleNormSection K w t)) = 1) →
      ∀ {S : Set (HeightOneSpectrum (𝓞 K))}, S.Finite →
        (fun x : ℝ ↦ GlobalNumberFields.primeIdealHeckeSum ψ S x) =o[atTop]
          fun x : ℝ ↦ x / Real.log x) ∧
    (∀ {K : Type u} [Field K] [NumberField K] {w : InfinitePlace K}
      {ψ : GlobalNumberFields.HeckeCharacter K},
      ψ.shift = 0 → ψ ≠ 1 →
      (∀ t : ℝ≥0ˣ, ψ (QuotientGroup.mk (GlobalNumberFields.ideleNormSection K w t)) = 1) →
      ∀ {S : Set (HeightOneSpectrum (𝓞 K))}, S.Finite →
        Tendsto (fun x : ℝ ↦ GlobalNumberFields.primeIdealHeckeSum ψ S x /
            (TauCeti.primeCount K Sᶜ x : ℂ)) atTop (𝓝 0)) ∧
    (∀ {c₀ : ℝ}, 0 < c₀ →
      ∃ c' > (0 : ℝ), c' ≤ c₀ ∧ ∃ C_LO > (0 : ℝ),
        ∀ (K : Type) [Field K] [NumberField K] (𝔪 : GlobalNumberFields.Modulus K),
          ∃ exc : Option (GlobalNumberFields.RayClassCharacter 𝔪 × ℝ),
            (∀ χ₁ β₁, exc = some (χ₁, β₁) →
              ClassFieldTheory.IsRealGaloisChar χ₁ ∧
              1 - c' / Real.log ((modulusAnalyticConductor K 𝔪 : ℝ) *
                (3 : ℝ) ^ Module.finrank ℚ K) < β₁ ∧ β₁ < 1 ∧
              rayClassHeckeL χ₁ (β₁ : ℂ) = 0 ∧
              deriv (rayClassHeckeL χ₁) (β₁ : ℂ) ≠ 0) ∧
            ∀ (χ : GlobalNumberFields.RayClassCharacter 𝔪) (ρ : ℂ),
              ρ ∈ criticalStrip → rayClassHeckeL χ ρ = 0 →
              exc ≠ some (χ, ρ.re) ∨ ρ.im ≠ 0 →
              c' / Real.log ((modulusAnalyticConductor K 𝔪 : ℝ) *
                (|ρ.im| + 3) ^ Module.finrank ℚ K) ≤ 1 - ρ.re) ∧
    (∃ c_DH > (0 : ℝ),
      ∀ (K : Type) [Field K] [NumberField K] (𝔪 : GlobalNumberFields.Modulus K),
        ∃ exc : Option (GlobalNumberFields.RayClassCharacter 𝔪 × ℝ),
          (∀ χ₁ β₁, exc = some (χ₁, β₁) →
            ClassFieldTheory.IsRealGaloisChar χ₁ ∧
            1 - c_DH / Real.log ((modulusAnalyticConductor K 𝔪 : ℝ) *
              (3 : ℝ) ^ Module.finrank ℚ K) < β₁ ∧ β₁ < 1 ∧
            rayClassHeckeL χ₁ (β₁ : ℂ) = 0 ∧
            deriv (rayClassHeckeL χ₁) (β₁ : ℂ) ≠ 0 ∧
            ∀ (χ : GlobalNumberFields.RayClassCharacter 𝔪) (ρ : ℂ),
              ρ ∈ criticalStrip → rayClassHeckeL χ ρ = 0 →
              (χ, ρ) ≠ (χ₁, (β₁ : ℂ)) →
              min c_DH (c_DH * Real.log (((1 - β₁) *
                Real.log ((modulusAnalyticConductor K 𝔪 : ℝ) *
                  (|ρ.im| + 3) ^ Module.finrank ℚ K))⁻¹) /
                Real.log ((modulusAnalyticConductor K 𝔪 : ℝ) *
                  (|ρ.im| + 3) ^ Module.finrank ℚ K)) ≤ 1 - ρ.re) ∧
          ∀ (χ : GlobalNumberFields.RayClassCharacter 𝔪) (ρ : ℂ),
            ρ ∈ criticalStrip → rayClassHeckeL χ ρ = 0 →
            exc ≠ some (χ, ρ.re) ∨ ρ.im ≠ 0 →
            c_DH / Real.log ((modulusAnalyticConductor K 𝔪 : ℝ) *
              (|ρ.im| + 3) ^ Module.finrank ℚ K) ≤ 1 - ρ.re) ∧
    (∃ c_Stark : ℝ, 0 < c_Stark ∧
      ∀ (L : Type u) [Field L] [NumberField L], 1 < Module.finrank ℚ L →
        ∀ {β₁ : ℝ}, 0 < β₁ → β₁ < 1 → dedekindZetaC L (β₁ : ℂ) = 0 →
          c_Stark / ((Nat.factorial (Module.finrank ℚ L) : ℝ) *
            ((NumberField.discr L).natAbs : ℝ) ^ (1 / (Module.finrank ℚ L : ℝ)) *
            Real.log ((NumberField.discr L).natAbs : ℝ)) ≤ 1 - β₁) ∧
    (∃ c_Stark : ℝ, 0 < c_Stark ∧
      ∀ (L : Type u) [Field L] [NumberField L] {β₁ : ℝ},
        0 < β₁ → β₁ < 1 → dedekindZetaC L (β₁ : ℂ) = 0 →
          c_Stark / (((Module.finrank ℚ L : ℝ) ^ Module.finrank ℚ L) *
            ((NumberField.discr L).natAbs : ℝ) ^ (1 / (Module.finrank ℚ L : ℝ)) *
            Real.log (max ((NumberField.discr L).natAbs : ℝ) 3)) ≤ 1 - β₁) ∧
    (∃ c : ℝ, 0 < c ∧
      ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
        [Algebra K L] [IsAbelianGalois K L],
        2 ≤ abelianAnalyticConductor K L →
        ∀ {χ₁ : Gal(L/K) →* ℂˣ}, ClassFieldTheory.IsRealGaloisChar χ₁ →
          ∀ {β₁ : ℝ}, 0 < β₁ → β₁ < 1 → abelianHeckeL K L χ₁ (β₁ : ℂ) = 0 →
            c / ((abelianAnalyticConductor K L : ℝ) ^ 2 *
              Real.log (abelianAnalyticConductor K L : ℝ)) ≤ 1 - β₁) ∧
    (∀ {F : Type u} {L : Type v} [Field F] [NumberField F] [Field L] [NumberField L]
      [Algebra F L] [IsGalois F L] (K₀ : IntermediateField F L),
      (∀ E : IntermediateField F L, Module.finrank F E = 2 → E = K₀) →
      ∀ {β₁ : ℝ}, 0 < β₁ → β₁ < 1 →
        dedekindZetaC L (β₁ : ℂ) = 0 → deriv (dedekindZetaC L) (β₁ : ℂ) ≠ 0 →
        dedekindZetaC F (β₁ : ℂ) ≠ 0 → dedekindZetaC K₀ (β₁ : ℂ) = 0) ∧
    (∀ {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
      [Algebra F L] [IsAbelianGalois F L] {β₁ : ℝ},
      0 < β₁ → β₁ < 1 →
      dedekindZetaC L (β₁ : ℂ) = 0 → deriv (dedekindZetaC L) (β₁ : ℂ) ≠ 0 →
      dedekindZetaC F (β₁ : ℂ) ≠ 0 →
      ∃! E : IntermediateField F L, Module.finrank F E = 2 ∧ dedekindZetaC E (β₁ : ℂ) = 0) := by
  obtain ⟨h1_u, h2_u, h3_u, h4_u⟩ :=
    heckeTate_analytic_and_LSeries_aux.{u}
      heckeTate_analyticZeros_explicitFormula_and_primeIdeal.{u, v}.1
  obtain ⟨h1_0, h2_0, h3_0, h4_0⟩ :=
    heckeTate_analytic_and_LSeries_aux.{0}
      heckeTate_analyticZeros_explicitFormula_and_primeIdeal.{0, 0}.1
  obtain ⟨h5, h6⟩ := heckeTate_takagiArtin_factorization_aux h1_0 h2_0 h3_0 h4_0
  obtain ⟨h7, h8, h9⟩ :=
    grossencharacter_weyl_corollaries_aux.{u}
      heckeTate_analyticZeros_explicitFormula_and_primeIdeal.{u, v}.2.1
  have hW_proj := heckeTate_analyticZeros_explicitFormula_and_primeIdeal.{0, 0}.2.2.1
  have hShrink : ∀ {c₀ : ℝ}, 0 < c₀ → _ := fun hc₀ ↦
    weiss_shrink_aux (let ⟨c, hc, C, hC, hm⟩ := hW_proj; ⟨c, hc, C, hC, fun K _ _ 𝔪 ↦ (hm K 𝔪).2.2⟩)
      hc₀
  have hDH := deuringHeilbronn_of_weiss_and_zde_aux hShrink
    (rayClass_one_le_zeroCountExcept_aux h1_0 h3_0 h4_0)
    heckeTate_analyticZeros_explicitFormula_and_primeIdeal.{0, 0}.2.2.2.1
  obtain ⟨hStarkGt, hStarkPow⟩ :=
    stark_effective_corollaries_aux.{u}
      heckeTate_analyticZeros_explicitFormula_and_primeIdeal.{u, v}.2.2.2.2.2.1
  have hStarkAbelian := stark_abelian_conductor_sq_aux h6
    heckeTate_analyticZeros_explicitFormula_and_primeIdeal.{0, 0}.2.2.2.2.2.1
  have hUniqueGen : ∀ {F : Type u} {L : Type v} [Field F] [NumberField F] [Field L] [NumberField L]
      [Algebra F L] [IsGalois F L] (K₀ : IntermediateField F L),
      (∀ E : IntermediateField F L, Module.finrank F E = 2 → E = K₀) →
      ∀ {β₁ : ℝ}, 0 < β₁ → β₁ < 1 →
        dedekindZetaC L (β₁ : ℂ) = 0 → deriv (dedekindZetaC L) (β₁ : ℂ) ≠ 0 →
        dedekindZetaC F (β₁ : ℂ) ≠ 0 → dedekindZetaC K₀ (β₁ : ℂ) = 0 := by
    intro F L _ _ _ _ _ _ K₀ hK₀_uniq β₁ hβ0 hβ1 hzL hsimple hF_ne
    obtain ⟨E, hE_le, hzE⟩ :=
      heckeTate_analyticZeros_explicitFormula_and_primeIdeal.{u, v}.2.2.2.2.2.2
        (F := F) hβ0 hβ1 hzL hsimple
    have hE_pos : 1 ≤ Module.finrank F E := Module.finrank_pos
    rcases (by omega : Module.finrank F E = 1 ∨ Module.finrank F E = 2) with h1 | h2
    · have hbot := IntermediateField.finrank_eq_one_iff.mp h1; subst hbot
      exact False.elim (hF_ne (by
        rw [← dedekindZetaC_eq_of_ringEquiv (IntermediateField.botEquiv F L).toRingEquiv]
        exact hzE))
    · exact (hK₀_uniq E h2) ▸ hzE
  exact ⟨h1_u, h2_u, h3_u, h4_u, h5, h6, h7, h8, h9, hShrink, hDH, hStarkGt, hStarkPow,
    hStarkAbelian, hUniqueGen,
    heilbronnStark_unique_abelian_aux h1_0 h3_0 h5 h6
      heckeTate_analyticZeros_explicitFormula_and_primeIdeal.{0, 0}.2.2.2.2.2.2⟩

end TauCeti.LFunctions
