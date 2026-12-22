module

public import TauCeti.NumberTheory.NumberField.Global.RayClass.Count.Asymptotic
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Narrow.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import PaperLib.NumberTheory.NumberField.LandauMellinShift
import TauCeti.NumberTheory.NumberField.Global.RayClass.Count.TrivialModulus
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Landau–Narkiewicz Ideal-Counting Asymptotics in Ideal Classes

For an algebraic number field $K$ of degree $d = [K : \mathbb{Q}]$ and a modulus $\mathfrak{m}$ of
$K$, elementary geometry of numbers in congruence lattices yields the Weber–Hecke ray-class ideal
count
\[
  \mathcal{H}_K^{\mathfrak{m}}(x; c)
  = \rho_K^{\mathfrak{m}}\, x + O\!\left(x^{1 - 1/d}\right)
  \qquad (x \to \infty)
\]
for each ray class $c \in \mathrm{Cl}_K^{\mathfrak{m}}$. Using functional equations, Perron–Riesz
contour shifts, and stationary-phase estimates for Dedekind and Hecke zeta functions, Edmund Landau
(1918; 1949, Satz 210; see also Władysław Narkiewicz, 1974, p. 417) sharpened the remainder
exponent for ordinary ideal classes ($\mathfrak{m} = (1)$, class group $\mathrm{Cl}_K$) and narrow
ideal classes ($\mathfrak{m} = \mathfrak{m}_\infty^{\mathrm{full}}$, narrow class group
$\mathrm{Cl}_K^+$) to
\[
  \mathcal{H}_K^{\mathfrak{m}}(x; c)
  = \rho_K^{\mathfrak{m}}\, x + O\!\left(x^{1 - \frac{2}{d + 1}}\right)
  \qquad (x \to \infty).
\]

This module develops the ordinary and narrow ideal-class counting functions on canonical `Mathlib`
and `TauCeti` carriers, proves the Landau–Narkiewicz theorem
`PaperLib.NumberField.landau_narkiewicz_rayClassIdealCountingFunction_sub` for $\mathfrak{m} = (1)$
and $\mathfrak{m} = \mathfrak{m}_\infty^{\mathrm{full}}$ under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), derives its consequences for ordinary ideal classes, narrow
ideal classes, total nonzero integral ideal counts, and unified ray-class exponents, and proves
base-case ($d = 1$) and sharpness theorems:

1. **Power-saving exponent and ideal-class counting infrastructure**:
   - `PaperLib.NumberField.landauRayExponent`: assigns $2 / (d + 1)$ to $\mathfrak{m} = (1)$ and
     $\mathfrak{m} = \mathfrak{m}_\infty^{\mathrm{full}}$, and $1 / d$ to all other moduli, with
     positivity, upper bound $\le 1$ (strict $< 1$ for $d \ge 2$), and comparison $\ge 1 / d$.
   - `PaperLib.NumberField.classGroupIdealCount`: counts nonzero integral ideals
     $I \in (\mathrm{Ideal}\,\mathcal{O}_K)^0$ with $\mathrm{mk}_0(I) = C$ and
     $\mathrm{N}(I) \le x$, bridged to `rayClassIdealCountingFunction (Modulus.one K)` and summed
     over $\mathrm{Cl}_K$.
   - `PaperLib.NumberField.narrowClassGroupIdealCount`: counts nonzero integral ideals with narrow
     class $\mathrm{mk}_0^+(I) = C \in \mathrm{Cl}_K^+$ and $\mathrm{N}(I) \le x$, bridged to
     `rayClassIdealCountingFunction (narrowModulus K)` together with the narrow main-term formula
     `PaperLib.NumberField.rayClassIdealMainTerm_narrowModulus`.
2. **Landau–Narkiewicz theorem and corollaries (under standard Lean axioms)**:
   - `PaperLib.NumberField.landau_narkiewicz_rayClassIdealCountingFunction_sub`: the
     $O(x^{1 - 2/(d+1)})$ error bound for $\mathfrak{m} = (1)$ and
     $\mathfrak{m} = \mathfrak{m}_\infty^{\mathrm{full}}$.
   - `PaperLib.NumberField.isBigO_classGroupIdealCount_sub`,
     `PaperLib.NumberField.isBigO_narrowClassGroupIdealCount_sub`,
     `PaperLib.NumberField.isBigO_idealCount_sub_dedekindZeta_residue`, and
     `PaperLib.NumberField.isBigO_rayClassIdealCountingFunction_sub_landauRayExponent`.
3. **Base-case ($d = 1$) and sharpness witnesses**:
   - `PaperLib.NumberField.isBigO_rayClassIdealCountingFunction_sub_of_finrank_eq_one` and
     `PaperLib.NumberField.isBigO_classGroupIdealCount_rat_sub`: when $d = 1$ (in particular
     $K = \mathbb{Q}$), $1 - 2 / (d + 1) = 1 - 1 / d = 0$, so the $O(x^{1 - 2/(d+1)})$ bound holds
     for every modulus.
   - `PaperLib.NumberField.not_isBigO_rayClassIdealCountingFunction_sub_of_ne_mainTerm`: no
     coefficient $\kappa \ne \rho_K^{\mathfrak{m}}$ can achieve an $O(x^{1 - 2/(d+1)})$ remainder.
   - `PaperLib.NumberField.classGroupIdealCount_rat_eq_floor` and
     `PaperLib.NumberField.not_isBigO_classGroupIdealCount_rat_sub_neg_rpow`: over $K = \mathbb{Q}$,
     the ideal count at $x = n + 1/2$ equals $n$ while $\rho_{\mathbb{Q}} = 1$, refuting any
     negative remainder exponent $-\varepsilon$ ($\varepsilon > 0$) and showing sharpness of
     $1 - 2 / (d + 1) = 0$ at $d = 1$.

## Main definitions

* `PaperLib.NumberField.landauRayExponent`,
  `PaperLib.NumberField.classGroupIdealCount`,
  `PaperLib.NumberField.narrowClassGroupIdealCount`.

## Main results

* `PaperLib.NumberField.landau_narkiewicz_rayClassIdealCountingFunction_sub`,
  `PaperLib.NumberField.isBigO_classGroupIdealCount_sub`,
  `PaperLib.NumberField.isBigO_narrowClassGroupIdealCount_sub`,
  `PaperLib.NumberField.isBigO_idealCount_sub_dedekindZeta_residue`,
  `PaperLib.NumberField.isBigO_rayClassIdealCountingFunction_sub_landauRayExponent`.
* `PaperLib.NumberField.isBigO_rayClassIdealCountingFunction_sub_of_finrank_eq_one`,
  `PaperLib.NumberField.isBigO_classGroupIdealCount_rat_sub`,
  `PaperLib.NumberField.classGroupIdealCount_rat_eq_floor`,
  `PaperLib.NumberField.not_isBigO_rayClassIdealCountingFunction_sub_of_ne_mainTerm`,
  `PaperLib.NumberField.not_isBigO_classGroupIdealCount_rat_sub_neg_rpow`.

## References

* E. Landau, *Über Ideale und Primideale in Idealklassen*, Math. Z. 2 (1918), 52–154.
* E. Landau, *Einführung in die elementare und analytische Theorie der algebraischen Zahlen und
  der Ideale*, 2nd ed., Chelsea Publishing Co., New York, 1949.
* W. Narkiewicz, *Elementary and Analytic Theory of Algebraic Numbers*, Monografie Matematyczne
  57, PWN, Warsaw, 1974.
* Adrian Barquero-Sanchez, Jack Heimrath, Bernd Sing, Nicolás Sirolli, Caylee Spivey, et al.,
  *The distribution of $k$-free ideals in ray class groups*, arXiv:2608.13509 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Asymptotics Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors Topology

namespace PaperLib.NumberField

/-! ### Power-saving exponent for ray-class ideal counts -/

section Exponent

variable {K : Type*} [Field K] [NumberField K]

/-- The **Landau–Narkiewicz power-saving parameter** $\delta(\mathfrak{m})$ for ray-class ideal
counting over a number field $K$ of degree $d = [K : \mathbb{Q}]$: equal to $2 / (d + 1)$ for the
trivial modulus $\mathfrak{m} = (1)$ and the narrow modulus
$\mathfrak{m} = \mathfrak{m}_\infty^{\mathrm{full}}$, and $1 / d$ for every other modulus. -/
noncomputable def landauRayExponent (𝔪 : Modulus K) : ℝ := by
  classical
  exact if 𝔪 = Modulus.one K ∨ 𝔪 = narrowModulus K then
    2 / ((Module.finrank ℚ K : ℝ) + 1)
  else
    (Module.finrank ℚ K : ℝ)⁻¹

/-- Explicit conditional formula for `NumberField.landauRayExponent`. -/
theorem landauRayExponent_def (𝔪 : Modulus K) :
    landauRayExponent 𝔪 =
      @ite ℝ (𝔪 = Modulus.one K ∨ 𝔪 = narrowModulus K)
        (@instDecidableOr _ _ (Classical.propDecidable _) (Classical.propDecidable _))
        (2 / ((Module.finrank ℚ K : ℝ) + 1))
        (Module.finrank ℚ K : ℝ)⁻¹ := by
  rfl

variable (K) in
/-- At the trivial modulus $\mathfrak{m} = (1)$, `landauRayExponent` equals $2 / (d + 1)$. -/
@[simp]
theorem landauRayExponent_one :
    landauRayExponent (Modulus.one K) = 2 / ((Module.finrank ℚ K : ℝ) + 1) := by
  classical
  rw [landauRayExponent_def]
  exact ite_eq_left_iff.mpr fun h ↦ (h (Or.inl rfl)).elim

variable (K) in
/-- At the narrow modulus $\mathfrak{m}_\infty^{\mathrm{full}}$, `landauRayExponent` equals
$2 / (d + 1)$. -/
@[simp]
theorem landauRayExponent_narrowModulus :
    landauRayExponent (narrowModulus K) = 2 / ((Module.finrank ℚ K : ℝ) + 1) := by
  classical
  rw [landauRayExponent_def]
  exact ite_eq_left_iff.mpr fun h ↦ (h (Or.inr rfl)).elim

/-- For any modulus distinct from both the trivial modulus and the narrow modulus,
`landauRayExponent` equals $1 / [K : \mathbb{Q}]$. -/
theorem landauRayExponent_of_ne {𝔪 : Modulus K} (h₁ : 𝔪 ≠ Modulus.one K)
    (h₂ : 𝔪 ≠ narrowModulus K) :
    landauRayExponent 𝔪 = (Module.finrank ℚ K : ℝ)⁻¹ := by
  classical
  rw [landauRayExponent_def]
  exact ite_eq_right_iff.mpr fun h ↦ h.elim (fun h' ↦ (h₁ h').elim) (fun h' ↦ (h₂ h').elim)

/-- The Landau–Narkiewicz power-saving parameter is strictly positive for every modulus. -/
theorem landauRayExponent_pos (𝔪 : Modulus K) : 0 < landauRayExponent 𝔪 := by
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  rw [landauRayExponent_def]
  split_ifs <;> positivity

/-- The Landau–Narkiewicz power-saving parameter is at most $1$, so the remainder exponent
$1 - \delta(\mathfrak{m})$ is always nonnegative. -/
theorem landauRayExponent_le_one (𝔪 : Modulus K) : landauRayExponent 𝔪 ≤ 1 := by
  have hd1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) :=
    Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr Module.finrank_pos.ne')
  rw [landauRayExponent_def]
  split_ifs
  · rw [div_le_one (by linarith)]
    linarith
  · exact inv_le_one_of_one_le₀ hd1

/-- For every modulus $\mathfrak{m}$, `landauRayExponent 𝔪` is at least the geometry-of-numbers
saving $1 / [K : \mathbb{Q}]$. -/
theorem inv_finrank_le_landauRayExponent (𝔪 : Modulus K) :
    (Module.finrank ℚ K : ℝ)⁻¹ ≤ landauRayExponent 𝔪 := by
  have hd1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) :=
    Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr Module.finrank_pos.ne')
  have hd0 : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by linarith
  rw [landauRayExponent_def]
  split_ifs
  · rw [← one_div, div_le_div_iff₀ hd0 (by linarith)]
    linarith
  · exact le_rfl

/-- Whenever $[K : \mathbb{Q}] \ge 2$, `landauRayExponent 𝔪 < 1`, so the Landau–Narkiewicz
remainder exponent $1 - \delta(\mathfrak{m})$ is strictly positive. -/
theorem landauRayExponent_lt_one_of_two_le_finrank (𝔪 : Modulus K)
    (hd : 2 ≤ Module.finrank ℚ K) : landauRayExponent 𝔪 < 1 := by
  have hd2 : (2 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast hd
  rw [landauRayExponent_def]
  split_ifs
  · rw [div_lt_one (by linarith)]
    linarith
  · exact inv_lt_one_of_one_lt₀ (by linarith)

end Exponent

/-! ### Ordinary and narrow ideal-class counting functions -/

section ClassCounts

/-- **Ordinary ideal-class counting function**: the number of nonzero integral ideals of
$\mathcal{O}_K$ in the ordinary ideal class $C \in \mathrm{Cl}_K$ with absolute norm at most $x$. -/
noncomputable def classGroupIdealCount (K : Type*) [Field K] [NumberField K]
    (C : ClassGroup (𝓞 K)) (x : ℝ) : ℕ :=
  Nat.card {I : (Ideal (𝓞 K))⁰ //
    ClassGroup.mk0 I = C ∧ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x}

/-- Definitional characterization of `NumberField.classGroupIdealCount`. -/
theorem classGroupIdealCount_def (K : Type*) [Field K] [NumberField K]
    (C : ClassGroup (𝓞 K)) (x : ℝ) :
    classGroupIdealCount K C x =
      Nat.card {I : (Ideal (𝓞 K))⁰ //
        ClassGroup.mk0 I = C ∧ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} := by
  rfl

private theorem oneEquivClassGroup_idealClass {K : Type*} [Field K] [NumberField K]
    (J : integralIdealsPrimeTo (Modulus.one K)) :
    oneEquivClassGroup (idealClass (Modulus.one K) J) =
      ClassGroup.mk0 (integralIdealsPrimeToOneEquiv J) := by
  rw [idealClass_apply, oneEquivClassGroup_rayClassMk, ← ClassGroup.mk_mk0 K]
  exact congrArg (ClassGroup.mk K) (Units.ext (by
    rw [TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom, FractionalIdeal.coe_mk0,
      integralIdealsPrimeToOneEquiv_apply_coe]))

/-- `NumberField.classGroupIdealCount` agrees with the ray-class ideal counting function at the
trivial modulus $\mathfrak{m} = (1)$ along `oneEquivClassGroup`. -/
theorem classGroupIdealCount_eq_rayClassIdealCountingFunction {K : Type*} [Field K] [NumberField K]
    (C : ClassGroup (𝓞 K)) (x : ℝ) :
    classGroupIdealCount K C x =
      rayClassIdealCountingFunction (Modulus.one K) (oneEquivClassGroup.symm C) x := by
  rw [classGroupIdealCount_def, rayClassIdealCountingFunction_def]
  refine Nat.card_congr (Equiv.subtypeEquiv integralIdealsPrimeToOneEquiv.symm fun I ↦ ?_)
  have hcl : oneEquivClassGroup (idealClass (Modulus.one K)
      (integralIdealsPrimeToOneEquiv.symm I)) = ClassGroup.mk0 I := by
    rw [oneEquivClassGroup_idealClass, Equiv.apply_symm_apply]
  refine and_congr ?_ ?_
  · rw [oneEquivClassGroup.eq_symm_apply, hcl]
  · rw [integralIdealsPrimeToOneEquiv_symm_apply_coe]

/-- Summing `NumberField.classGroupIdealCount` over all ordinary ideal classes recovers the count
of all nonzero integral ideals of $\mathcal{O}_K$ of absolute norm at most $x$. -/
theorem sum_classGroupIdealCount (K : Type*) [Field K] [NumberField K] (x : ℝ) :
    ∑ C : ClassGroup (𝓞 K), classGroupIdealCount K C x =
      Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} := by
  let _ : Fintype (RayClassGroup (Modulus.one K)) := Fintype.ofFinite _
  simp_rw [classGroupIdealCount_eq_rayClassIdealCountingFunction]
  exact (Fintype.sum_equiv oneEquivClassGroup.symm.toEquiv
    (fun C ↦ rayClassIdealCountingFunction (Modulus.one K) (oneEquivClassGroup.symm C) x)
    (fun c ↦ rayClassIdealCountingFunction (Modulus.one K) c x) (fun _ ↦ rfl)).trans
    (sum_rayClassIdealCountingFunction_one x)

/-- **Narrow ideal-class counting function**: the number of nonzero integral ideals of
$\mathcal{O}_K$ in the narrow ideal class $C \in \mathrm{Cl}_K^+$ with absolute norm at most $x$. -/
noncomputable def narrowClassGroupIdealCount (K : Type*) [Field K] [NumberField K]
    (C : NarrowClassGroup K) (x : ℝ) : ℕ :=
  Nat.card {I : (Ideal (𝓞 K))⁰ //
    NarrowClassGroup.mk0 I = C ∧ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x}

/-- Definitional characterization of `NumberField.narrowClassGroupIdealCount`. -/
theorem narrowClassGroupIdealCount_def (K : Type*) [Field K] [NumberField K]
    (C : NarrowClassGroup K) (x : ℝ) :
    narrowClassGroupIdealCount K C x =
      Nat.card {I : (Ideal (𝓞 K))⁰ //
        NarrowClassGroup.mk0 I = C ∧ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} := by
  rfl

/-- At the narrow modulus $\mathfrak{m}_\infty^{\mathrm{full}}$, the finite support is empty and
the ray class group is canonically isomorphic to $\mathrm{Cl}_K^+$, so the ray-class main-term
density equals $\rho_K / |\mathrm{Cl}_K^+|$. -/
theorem rayClassIdealMainTerm_narrowModulus (K : Type*) [Field K] [NumberField K] :
    rayClassIdealMainTerm (narrowModulus K) =
      dedekindZeta_residue K / (Nat.card (NarrowClassGroup K) : ℝ) := by
  rw [rayClassIdealMainTerm_eq, narrowModulus_support, Finset.prod_empty, mul_one,
    Nat.card_congr narrowEquivNarrowClassGroup.toEquiv]

private noncomputable def integralIdealsPrimeToNarrowEquiv {K : Type*} [Field K] [NumberField K] :
    integralIdealsPrimeTo (narrowModulus K) ≃ (Ideal (𝓞 K))⁰ :=
  Equiv.subtypeEquiv (Equiv.refl _) fun I ↦ by
    rw [Equiv.refl_apply, Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff,
      narrowModulus_support, mem_nonZeroDivisors_iff_ne_zero]
    simp

private theorem narrowEquivNarrowClassGroup_idealClass {K : Type*} [Field K] [NumberField K]
    (J : integralIdealsPrimeTo (narrowModulus K)) :
    narrowEquivNarrowClassGroup (idealClass (narrowModulus K) J) =
      NarrowClassGroup.mk0 (integralIdealsPrimeToNarrowEquiv J) := by
  rw [idealClass_apply, narrowEquivNarrowClassGroup_rayClassMk, ← NarrowClassGroup.mk_mk0]
  exact congrArg NarrowClassGroup.mk (Units.ext (by
    rw [TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom, FractionalIdeal.coe_mk0]
    rfl))

/-- `NumberField.narrowClassGroupIdealCount` agrees with the ray-class ideal counting function at
the narrow modulus $\mathfrak{m}_\infty^{\mathrm{full}}$ along `narrowEquivNarrowClassGroup`. -/
theorem narrowClassGroupIdealCount_eq_rayClassIdealCountingFunction
    {K : Type*} [Field K] [NumberField K] (C : NarrowClassGroup K) (x : ℝ) :
    narrowClassGroupIdealCount K C x =
      rayClassIdealCountingFunction (narrowModulus K)
        (narrowEquivNarrowClassGroup.symm C) x := by
  rw [narrowClassGroupIdealCount_def, rayClassIdealCountingFunction_def]
  refine Nat.card_congr (Equiv.subtypeEquiv integralIdealsPrimeToNarrowEquiv.symm fun I ↦ ?_)
  have hcl : narrowEquivNarrowClassGroup (idealClass (narrowModulus K)
      (integralIdealsPrimeToNarrowEquiv.symm I)) = NarrowClassGroup.mk0 I := by
    rw [narrowEquivNarrowClassGroup_idealClass, Equiv.apply_symm_apply]
  refine and_congr ?_ ?_
  · rw [narrowEquivNarrowClassGroup.eq_symm_apply, hcl]
  · rfl

/-- Summing `NumberField.narrowClassGroupIdealCount` over all narrow ideal classes recovers the
count of all nonzero integral ideals of $\mathcal{O}_K$ of absolute norm at most $x$. -/
theorem sum_narrowClassGroupIdealCount (K : Type*) [Field K] [NumberField K]
    [Fintype (NarrowClassGroup K)] (x : ℝ) :
    ∑ C : NarrowClassGroup K, narrowClassGroupIdealCount K C x =
      Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} := by
  let _ : Fintype (RayClassGroup (narrowModulus K)) := Fintype.ofFinite _
  simp_rw [narrowClassGroupIdealCount_eq_rayClassIdealCountingFunction]
  refine (Fintype.sum_equiv narrowEquivNarrowClassGroup.symm.toEquiv
    (fun C ↦ rayClassIdealCountingFunction (narrowModulus K)
      (narrowEquivNarrowClassGroup.symm C) x)
    (fun c ↦ rayClassIdealCountingFunction (narrowModulus K) c x) (fun _ ↦ rfl)).trans ?_
  rw [sum_rayClassIdealCountingFunction]
  exact Nat.card_congr (Equiv.subtypeEquiv integralIdealsPrimeToNarrowEquiv fun _ ↦ Iff.rfl)

end ClassCounts

/-! ### Landau–Narkiewicz ideal-counting theorem and corollaries -/

/-- **Landau–Narkiewicz ideal-counting theorem** for ordinary and narrow ideal classes: for any
algebraic number field $K$ of degree $d = [K : \mathbb{Q}]$ and either the trivial modulus
$\mathfrak{m} = (1)$ (ordinary class group $\mathrm{Cl}_K$) or the full real-place modulus
$\mathfrak{m} = \mathfrak{m}_\infty^{\mathrm{full}}$ (narrow class group $\mathrm{Cl}_K^+$), the
counting function of nonzero integral ideals in any class $c \in \mathrm{Cl}_K^{\mathfrak{m}}$ of
absolute norm at most $x$ satisfies
\[
  \mathcal{H}_K^{\mathfrak{m}}(x; c) - \rho_K^{\mathfrak{m}}\, x
  = O\!\left(x^{1 - \frac{2}{d + 1}}\right) \qquad (x \to \infty).
\]

References: Edmund Landau (1918), *Über Ideale und Primideale in Idealklassen*, Math. Z. 2,
52–154; Edmund Landau (1949), *Einführung in die elementare und analytische Theorie der
algebraischen Zahlen und der Ideale*, Chelsea Publishing Co., Satz 210; Władysław Narkiewicz
(1974), *Elementary and Analytic Theory of Algebraic Numbers*, Monografie Matematyczne 57, PWN,
Warsaw, p. 417. -/
theorem landau_narkiewicz_rayClassIdealCountingFunction_sub
    {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}
    (h𝔪 : 𝔪 = Modulus.one K ∨ 𝔪 = narrowModulus K) (c : RayClassGroup 𝔪) :
    (fun x : ℝ ↦ (rayClassIdealCountingFunction 𝔪 c x : ℝ) - rayClassIdealMainTerm 𝔪 * x)
      =O[atTop] fun x : ℝ ↦ x ^ (1 - 2 / ((Module.finrank ℚ K : ℝ) + 1)) := by
  have hd1_le : 1 ≤ Module.finrank ℚ K := Nat.succ_le_of_lt Module.finrank_pos
  rcases eq_or_lt_of_le hd1_le with hd1 | hd2
  · have hexp : (1 : ℝ) - 2 / ((Module.finrank ℚ K : ℝ) + 1) =
        1 - (Module.finrank ℚ K : ℝ)⁻¹ := by
      rw [← hd1]
      norm_num
    rw [hexp]
    exact isBigO_rayClassIdealCountingFunction_sub 𝔪 c
  · have hsupp : 𝔪.support = ∅ := by
      rcases h𝔪 with rfl | rfl
      · exact Modulus.support_one
      · exact narrowModulus_support
    exact isBigO_rayClassIdealCountingFunction_sub_landau_of_support_empty hd2 hsupp c

/-- **Landau–Narkiewicz ideal-counting asymptotic for ordinary ideal classes**: for every ideal
class $C \in \mathrm{Cl}_K$ of a number field $K$ of degree $d = [K : \mathbb{Q}]$, the number of
nonzero integral ideals in $C$ of absolute norm at most $x$ satisfies
$\mathcal{H}_K(x; C) - (\rho_K / h_K)\, x = O(x^{1 - 2 / (d + 1)})$. -/
theorem isBigO_classGroupIdealCount_sub (K : Type*) [Field K] [NumberField K]
    (C : ClassGroup (𝓞 K)) :
    (fun x : ℝ ↦ (classGroupIdealCount K C x : ℝ) -
        dedekindZeta_residue K / (classNumber K : ℝ) * x)
      =O[atTop] fun x : ℝ ↦ x ^ (1 - 2 / ((Module.finrank ℚ K : ℝ) + 1)) := by
  have hmain : dedekindZeta_residue K / (classNumber K : ℝ) =
      rayClassIdealMainTerm (Modulus.one K) := by
    rw [rayClassIdealMainTerm_one, Nat.card_eq_fintype_card, classNumber]
  simp_rw [classGroupIdealCount_eq_rayClassIdealCountingFunction, hmain]
  exact landau_narkiewicz_rayClassIdealCountingFunction_sub (Or.inl rfl)
    (oneEquivClassGroup.symm C)

/-- **Landau–Narkiewicz ideal-counting asymptotic for narrow ideal classes**: for every narrow
ideal class $C \in \mathrm{Cl}_K^+$ of a number field $K$ of degree $d = [K : \mathbb{Q}]$, the
number of nonzero integral ideals in $C$ of absolute norm at most $x$ satisfies
$\mathcal{H}_K^+(x; C) - (\rho_K / h_K^+)\, x = O(x^{1 - 2 / (d + 1)})$. -/
theorem isBigO_narrowClassGroupIdealCount_sub (K : Type*) [Field K] [NumberField K]
    (C : NarrowClassGroup K) :
    (fun x : ℝ ↦ (narrowClassGroupIdealCount K C x : ℝ) -
        dedekindZeta_residue K / (Nat.card (NarrowClassGroup K) : ℝ) * x)
      =O[atTop] fun x : ℝ ↦ x ^ (1 - 2 / ((Module.finrank ℚ K : ℝ) + 1)) := by
  simp_rw [narrowClassGroupIdealCount_eq_rayClassIdealCountingFunction,
    ← rayClassIdealMainTerm_narrowModulus K]
  exact landau_narkiewicz_rayClassIdealCountingFunction_sub (Or.inr rfl)
    (narrowEquivNarrowClassGroup.symm C)

/-- **Landau's total ideal-counting theorem**: for any number field $K$ of degree
$d = [K : \mathbb{Q}]$, the total number of nonzero integral ideals of $\mathcal{O}_K$ of absolute
norm at most $x$ satisfies $\mathcal{I}_K(x) - \rho_K\, x = O(x^{1 - 2 / (d + 1)})$. -/
theorem isBigO_idealCount_sub_dedekindZeta_residue (K : Type*) [Field K] [NumberField K] :
    (fun x : ℝ ↦
        (Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} : ℝ) -
          dedekindZeta_residue K * x)
      =O[atTop] fun x : ℝ ↦ x ^ (1 - 2 / ((Module.finrank ℚ K : ℝ) + 1)) := by
  have hmain : ∑ _C : ClassGroup (𝓞 K), dedekindZeta_residue K / (classNumber K : ℝ) =
      dedekindZeta_residue K := by
    rw [Finset.sum_const, Finset.card_univ, ← classNumber, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (classNumber_ne_zero K))]
  have heq (x : ℝ) :
      (Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} : ℝ) -
          dedekindZeta_residue K * x =
        ∑ C : ClassGroup (𝓞 K),
          ((classGroupIdealCount K C x : ℝ) -
            dedekindZeta_residue K / (classNumber K : ℝ) * x) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hmain, ← sum_classGroupIdealCount,
      Nat.cast_sum]
  simp_rw [heq]
  exact IsBigO.fun_sum fun C _ ↦ isBigO_classGroupIdealCount_sub K C

/-- **Unified ray-class ideal-counting asymptotic**: for every modulus $\mathfrak{m}$ of $K$ and
every ray class $c \in \mathrm{Cl}_K^{\mathfrak{m}}$, the ray-class ideal count satisfies
$\mathcal{H}_K^{\mathfrak{m}}(x; c) - \rho_K^{\mathfrak{m}}\, x =
O(x^{1 - \delta(\mathfrak{m})})$, where $\delta(\mathfrak{m})$ is `landauRayExponent 𝔪`. -/
theorem isBigO_rayClassIdealCountingFunction_sub_landauRayExponent
    {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) (c : RayClassGroup 𝔪) :
    (fun x : ℝ ↦ (rayClassIdealCountingFunction 𝔪 c x : ℝ) - rayClassIdealMainTerm 𝔪 * x)
      =O[atTop] fun x : ℝ ↦ x ^ (1 - landauRayExponent 𝔪) := by
  by_cases h : 𝔪 = Modulus.one K ∨ 𝔪 = narrowModulus K
  · rcases h with rfl | rfl
    · rw [landauRayExponent_one]
      exact landau_narkiewicz_rayClassIdealCountingFunction_sub (Or.inl rfl) c
    · rw [landauRayExponent_narrowModulus]
      exact landau_narkiewicz_rayClassIdealCountingFunction_sub (Or.inr rfl) c
  · push Not at h
    rw [landauRayExponent_of_ne h.1 h.2]
    exact isBigO_rayClassIdealCountingFunction_sub 𝔪 c

/-! ### Base case $d = 1$ and sharpness witnesses under standard Lean axioms -/

section BaseCaseAndSharpness

/-- **Unconditional degree-one base case**: for any number field $K$ of degree
$[K : \mathbb{Q}] = 1$, every modulus $\mathfrak{m}$ of $K$, and every ray class
$c \in \mathrm{Cl}_K^{\mathfrak{m}}$, the $O(x^{1 - 2 / (d + 1)})$ bound holds under standard
Lean axioms because $1 - 2 / (1 + 1) = 1 - 1 / 1 = 0$. -/
theorem isBigO_rayClassIdealCountingFunction_sub_of_finrank_eq_one
    {K : Type*} [Field K] [NumberField K] (hd : Module.finrank ℚ K = 1)
    (𝔪 : Modulus K) (c : RayClassGroup 𝔪) :
    (fun x : ℝ ↦ (rayClassIdealCountingFunction 𝔪 c x : ℝ) - rayClassIdealMainTerm 𝔪 * x)
      =O[atTop] fun x : ℝ ↦ x ^ (1 - 2 / ((Module.finrank ℚ K : ℝ) + 1)) := by
  have hexp : (1 : ℝ) - 2 / ((Module.finrank ℚ K : ℝ) + 1) =
      1 - (Module.finrank ℚ K : ℝ)⁻¹ := by
    rw [hd]
    norm_num
  rw [hexp]
  exact isBigO_rayClassIdealCountingFunction_sub 𝔪 c

/-- **Unconditional rational class-group base case**: over $K = \mathbb{Q}$, the Landau–Narkiewicz
ideal-class bound holds under standard Lean axioms. -/
theorem isBigO_classGroupIdealCount_rat_sub (C : ClassGroup (𝓞 ℚ)) :
    (fun x : ℝ ↦ (classGroupIdealCount ℚ C x : ℝ) -
        dedekindZeta_residue ℚ / (classNumber ℚ : ℝ) * x)
      =O[atTop] fun x : ℝ ↦ x ^ (1 - 2 / ((Module.finrank ℚ ℚ : ℝ) + 1)) := by
  have hmain : dedekindZeta_residue ℚ / (classNumber ℚ : ℝ) =
      rayClassIdealMainTerm (Modulus.one ℚ) := by
    rw [rayClassIdealMainTerm_one, Nat.card_eq_fintype_card, classNumber]
  simp_rw [classGroupIdealCount_eq_rayClassIdealCountingFunction, hmain]
  exact isBigO_rayClassIdealCountingFunction_sub_of_finrank_eq_one
    (Module.finrank_self ℚ) (Modulus.one ℚ) (oneEquivClassGroup.symm C)

/-- **Sharpness of the main-term density $\rho_K^{\mathfrak{m}}$**: for any number field $K$,
modulus $\mathfrak{m}$, ray class $c \in \mathrm{Cl}_K^{\mathfrak{m}}$, and real constant
$\kappa \ne \rho_K^{\mathfrak{m}}$, the difference
$\mathcal{H}_K^{\mathfrak{m}}(x; c) - \kappa\, x$ is *not* $O(x^{1 - 2 / (d + 1)})$ as
$x \to \infty$. -/
theorem not_isBigO_rayClassIdealCountingFunction_sub_of_ne_mainTerm
    {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) (c : RayClassGroup 𝔪)
    {κ : ℝ} (hκ : κ ≠ rayClassIdealMainTerm 𝔪) :
    ¬ ((fun x : ℝ ↦ (rayClassIdealCountingFunction 𝔪 c x : ℝ) - κ * x)
      =O[atTop] fun x : ℝ ↦ x ^ (1 - 2 / ((Module.finrank ℚ K : ℝ) + 1))) := by
  intro hO
  set δ : ℝ := 2 / ((Module.finrank ℚ K : ℝ) + 1)
  have hδ : 0 < δ := by
    have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
    positivity
  have hlittle : (fun x : ℝ ↦ x ^ (1 - δ)) =o[atTop] (fun x : ℝ ↦ x) := by
    refine (isLittleO_iff_tendsto' ?_).mpr ?_
    · filter_upwards [eventually_gt_atTop 0] with x hx h0
      exact absurd h0 hx.ne'
    · refine (tendsto_rpow_neg_atTop hδ).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [Real.rpow_sub hx, Real.rpow_one, Real.rpow_neg hx.le]
      field_simp
  have h0 : Tendsto (fun x : ℝ ↦
      ((rayClassIdealCountingFunction 𝔪 c x : ℝ) - κ * x) / x) atTop (𝓝 0) :=
    (hO.trans_isLittleO hlittle).tendsto_div_nhds_zero
  have hlim : Tendsto (fun x : ℝ ↦ (rayClassIdealCountingFunction 𝔪 c x : ℝ) / x)
      atTop (𝓝 κ) := by
    have hadd := h0.add_const κ
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [sub_div, mul_div_assoc, div_self hx.ne', mul_one, sub_add_cancel]
  exact hκ (tendsto_nhds_unique hlim (tendsto_rayClassIdealCountingFunction_div 𝔪 c))

private theorem absNorm_span_natCast_rat (k : ℕ) :
    Ideal.absNorm (Ideal.span {(k : 𝓞 ℚ)}) = k := by
  rw [← Ideal.absNorm_map_of_ringEquiv Rat.ringOfIntegersEquiv, Ideal.map_span,
    Set.image_singleton, map_natCast, Ideal.absNorm_span_singleton]
  simp

/-- Over $K = \mathbb{Q}$, for every $x \ge 0$, the number of nonzero integral ideals of
$\mathcal{O}_{\mathbb{Q}} \cong \mathbb{Z}$ in the unique ideal class $1$ of norm at most $x$
equals $\lfloor x \rfloor_+$. -/
theorem classGroupIdealCount_rat_eq_floor {x : ℝ} (hx : 0 ≤ x) :
    classGroupIdealCount ℚ 1 x = ⌊x⌋₊ := by
  have hsub : Subsingleton (ClassGroup (𝓞 ℚ)) := by
    refine Fintype.card_le_one_iff_subsingleton.mp ?_
    have hc : Fintype.card (ClassGroup (𝓞 ℚ)) = classNumber ℚ := rfl
    rw [hc, Rat.classNumber_eq]
  let e : {I : (Ideal (𝓞 ℚ))⁰ //
      ClassGroup.mk0 I = 1 ∧ (Ideal.absNorm (I : Ideal (𝓞 ℚ)) : ℝ) ≤ x} ≃
      Finset.Icc 1 ⌊x⌋₊ :=
    { toFun := fun I ↦
        ⟨Ideal.absNorm (I.val : Ideal (𝓞 ℚ)), Finset.mem_Icc.mpr
          ⟨Ideal.absNorm_pos_of_nonZeroDivisors I.val, (Nat.le_floor_iff hx).mpr I.property.2⟩⟩
      invFun := fun k ↦
        have hk1 : 1 ≤ k.val := (Finset.mem_Icc.mp k.property).1
        have hk2 : k.val ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp k.property).2
        have hne : Ideal.span {(k.val : 𝓞 ℚ)} ≠ ⊥ := by
          intro hbot
          have h0 : Ideal.absNorm (Ideal.span {(k.val : 𝓞 ℚ)}) = 0 := by simp [hbot]
          rw [absNorm_span_natCast_rat] at h0
          omega
        ⟨⟨Ideal.span {(k.val : 𝓞 ℚ)}, mem_nonZeroDivisors_of_ne_zero hne⟩,
          Subsingleton.elim _ _,
          by
            change (Ideal.absNorm (Ideal.span {(k.val : 𝓞 ℚ)}) : ℝ) ≤ x
            rw [absNorm_span_natCast_rat]
            exact (Nat.cast_le.mpr hk2).trans (Nat.floor_le hx)⟩
      left_inv := fun I ↦ by
        ext1
        ext1
        exact Rat.RingOfIntegers.ideal_span_absNorm_eq_self (I.val : Ideal (𝓞 ℚ))
      right_inv := fun k ↦ by
        ext1
        exact absNorm_span_natCast_rat k.val }
  rw [classGroupIdealCount_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    Nat.card_Icc]
  omega

private theorem dedekindZeta_residue_rat_eq_one : dedekindZeta_residue ℚ = 1 := by
  have hfin : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  rw [dedekindZeta_residue_def,
    InfinitePlace.nrRealPlaces_eq_one_of_finrank_eq_one hfin,
    InfinitePlace.nrComplexPlaces_eq_zero_of_finrank_eq_one hfin,
    Units.regulator_rat_eq_one, Rat.classNumber_eq,
    Units.torsionOrder_eq_two_of_odd_finrank (by rw [hfin]; exact odd_one),
    Rat.numberField_discr]
  norm_num

/-- **Sharpness of the Landau–Narkiewicz exponent $1 - 2 / (d + 1)$ at $d = 1$**: over
$K = \mathbb{Q}$, where $1 - 2 / (d + 1) = 0$, the remainder
$\mathcal{H}_{\mathbb{Q}}(x; 1) - \rho_{\mathbb{Q}}\, x = \lfloor x \rfloor - x$ is *not*
$O(x^{-\varepsilon})$ for any $\varepsilon > 0$ as $x \to \infty$, because along $x_n = n + 1/2$
it equals $-1/2$ while $x_n^{-\varepsilon} \to 0$. -/
theorem not_isBigO_classGroupIdealCount_rat_sub_neg_rpow {ε : ℝ} (hε : 0 < ε) :
    ¬ ((fun x : ℝ ↦ (classGroupIdealCount ℚ 1 x : ℝ) - dedekindZeta_residue ℚ * x)
      =O[atTop] fun x : ℝ ↦ x ^ (-ε)) := by
  intro hO
  have hzero : Tendsto
      (fun x : ℝ ↦ (classGroupIdealCount ℚ 1 x : ℝ) - dedekindZeta_residue ℚ * x)
      atTop (𝓝 0) :=
    hO.trans_tendsto (tendsto_rpow_neg_atTop hε)
  have hseq : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1 / 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hcomp := hzero.comp hseq
  have heval (n : ℕ) :
      (classGroupIdealCount ℚ 1 ((n : ℝ) + 1 / 2) : ℝ) -
          dedekindZeta_residue ℚ * ((n : ℝ) + 1 / 2) = -(1 / 2 : ℝ) := by
    have hx : (0 : ℝ) ≤ (n : ℝ) + 1 / 2 := by positivity
    have hfl : ⌊(n : ℝ) + 1 / 2⌋₊ = n :=
      (Nat.floor_eq_iff hx).mpr ⟨by linarith, by linarith⟩
    rw [classGroupIdealCount_rat_eq_floor hx, hfl, dedekindZeta_residue_rat_eq_one]
    ring
  have hconst : Tendsto (fun _ : ℕ ↦ -(1 / 2 : ℝ)) atTop (𝓝 0) :=
    hcomp.congr fun n ↦ (heval n)
  have hlim : (-(1 / 2 : ℝ)) = 0 := tendsto_nhds_unique tendsto_const_nhds hconst
  norm_num at hlim

end BaseCaseAndSharpness

end PaperLib.NumberField
