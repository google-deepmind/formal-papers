module

public import PaperLib.NumberTheory.Transcendental.ExponentialMatrix.Basic
public import PaperLib.NumberTheory.Transcendental.ExponentialMatrix.Defs
public import PaperLib.NumberTheory.Transcendental.ExponentialMatrix.Schanuel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.Irrational

import PaperLib.NumberTheory.Transcendental.BakerExtrapolation
import PaperLib.NumberTheory.Transcendental.GelfondSchneider
import Mathlib.Analysis.Complex.IsIntegral
import TauCeti.NumberTheory.Transcendental.Lindemann.Corollaries

/-!
# Baker's Theorem on Linear Forms in Logarithms

This module proves Baker's inhomogeneous theorem on linear forms in the logarithms of algebraic
numbers (`Complex.isInhomogeneousBaker_expAddChar`) on `Complex.expAddChar` via Baker's auxiliary
function and inductive extrapolation (`BakerAuxiliary`, `BakerExtrapolation`), pairs it with
base-case witnesses and hypothesis-sharpness counterexamples, and deduces the standard homogeneous
and inhomogeneous transcendence corollaries on `TauCeti.algebraicLogs`, `ℂ`, and `ℝ`.

## Main declarations

- `Complex.isInhomogeneousBaker_expAddChar`: Baker's inhomogeneous linear-logarithm theorem
  `Complex.expAddChar.IsInhomogeneousBaker`.
- `Complex.linearIndependent_algebraic_option_one_zero`,
  `Complex.linearIndependent_algebraic_option_one_of_fin_one`,
  `Complex.linearIndependent_algebraic_one_log_two`: unconditional base cases ($n = 0$,
  $n = 1$ via Hermite–Lindemann) and concrete witness for $(1, \log 2)$.
- `Complex.exists_linearIndependent_rat_not_linearIndependent_algebraic_option`,
  `Complex.exists_linearIndependent_rat_not_linearIndependent_algebraic_pair`,
  `Complex.exists_mem_algebraicLogs_not_linearIndependent_algebraic`: hypothesis-sharpness
  counterexamples showing that neither membership in `TauCeti.algebraicLogs` nor
  $\mathbb{Q}$-linear independence can be omitted.
- `Complex.isHomogeneousBaker_expAddChar`,
  `TauCeti.linearIndependent_algebraic_cons_one_of_algebraicLogs`,
  `TauCeti.linearIndependent_algebraic_iff_rat_of_algebraicLogs`,
  `TauCeti.eq_zero_or_transcendental_sum_mul_algebraicLogs`,
  `TauCeti.transcendental_sum_mul_algebraicLogs_of_ne_zero`,
  `TauCeti.add_sum_mul_algebraicLogs_ne_zero`,
  `TauCeti.transcendental_sum_mul_of_linearIndependent_algebraicLogs`,
  `TauCeti.transcendental_exp_sum_mul_of_linearIndependent_algebraicLogs`,
  `TauCeti.transcendental_exp_add_sum_mul_algebraicLogs`: consequences of Baker's theorem for
  linear forms in `TauCeti.algebraicLogs` and their exponentials.
- `Real.linearIndependent_algebraic_log_of_prime`,
  `Real.linearIndependent_algebraic_cons_one_log_of_prime`,
  `Real.transcendental_rat_sum_mul_log_of_linearIndependent`,
  `Real.add_sum_mul_log_ne_zero_of_linearIndependent`,
  `Real.transcendental_rat_prod_rpow_of_linearIndependent_log`,
  `Real.irrational_prod_rpow_of_linearIndependent_log`,
  `Real.transcendental_rat_exp_mul_prod_rpow`,
  `Real.transcendental_rat_mul_pi_add_sum_mul_log`,
  `Real.transcendental_rat_add_mul_pi_log`,
  `Real.transcendental_rat_pi_add_log_of_isAlgebraic`,
  `Real.transcendental_rat_pi_add_log_two`,
  `Real.irrational_pi_add_log_two`: real specializations for prime logarithms, inhomogeneous linear
  forms in logarithms, products of algebraic powers, and $\overline{\mathbb{Q}}$-linear combinations
  of $\pi$ and logarithms of algebraic numbers.
-/

public section

section PureHelpers

private lemma linearIndependent_rat_ofReal_comp {ι : Type*} {f : ι → ℝ}
    (hf : LinearIndependent ℚ f) :
    LinearIndependent ℚ (fun i ↦ (f i : ℂ)) :=
  hf.map' (IsScalarTower.toAlgHom ℚ ℝ ℂ).toLinearMap
    (LinearMap.ker_eq_bot.mpr Complex.ofReal_injective)

private lemma log_two_mem_algebraicLogs : (Real.log 2 : ℂ) ∈ TauCeti.algebraicLogs := by
  simpa using TauCeti.ofReal_log_mem_algebraicLogs_iff.mpr
    (isAlgebraic_natCast (R := ℚ) (A := ℝ) 2)

end PureHelpers

/-! ### Base Cases (under standard Lean axioms) and Hypothesis-Sharpness Counterexamples -/

namespace Complex

/-- Base case (under standard Lean axioms) $n = 0$ of Baker's inhomogeneous linear-logarithm
property: the singleton
family sending `none ↦ 1` is linearly independent over `integralClosure ℚ ℂ`. -/
theorem linearIndependent_algebraic_option_one_zero (l : Fin 0 → ℂ) :
    LinearIndependent (integralClosure ℚ ℂ) (Option.elim · (1 : ℂ) l) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc o ↦ ?_
  cases o with
  | some i => exact Fin.elim0 i
  | none =>
    rw [Fintype.sum_option, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hc
    exact Subtype.ext (by simpa [Subalgebra.smul_def] using hc)

/-- Base case (under standard Lean axioms) $n = 1$ of Baker's inhomogeneous linear-logarithm
property, proved
unconditionally from Hermite–Lindemann (`TauCeti.transcendental_of_mem_algebraicLogs`): for any
$\mathbb{Q}$-linearly independent singleton `l : Fin 1 → ℂ` in `TauCeti.algebraicLogs`, the
augmented family `Option.elim · (1 : ℂ) l` is linearly independent over `integralClosure ℚ ℂ`. -/
theorem linearIndependent_algebraic_option_one_of_fin_one {l : Fin 1 → ℂ}
    (hl : ∀ i, l i ∈ TauCeti.algebraicLogs) (hli : LinearIndependent ℚ l) :
    LinearIndependent (integralClosure ℚ ℂ) (Option.elim · (1 : ℂ) l) := by
  have hl0 : l 0 ≠ 0 := hli.ne_zero (0 : Fin 1)
  have htr : Transcendental ℚ (l 0) := TauCeti.transcendental_of_mem_algebraicLogs (hl 0) hl0
  refine Fintype.linearIndependent_iff.mpr fun c hc o ↦ ?_
  rw [Fintype.sum_option, Fin.sum_univ_one] at hc
  simp only [Option.elim_none, Option.elim_some, Subalgebra.smul_def, smul_eq_mul, mul_one] at hc
  have hc1 : c (some 0) = 0 := by
    by_contra hc1_ne
    have hc1C : (c (some 0) : ℂ) ≠ 0 := Subtype.coe_ne_coe.mpr hc1_ne
    have hl_eq : l 0 = -(c none : ℂ) * (c (some 0) : ℂ)⁻¹ := by
      apply mul_left_cancel₀ hc1C
      calc (c (some 0) : ℂ) * l 0
        _ = -(c none : ℂ) := by linear_combination hc
        _ = -(c none : ℂ) * ((c (some 0) : ℂ) * (c (some 0) : ℂ)⁻¹) := by
          rw [mul_inv_cancel₀ hc1C, mul_one]
        _ = (c (some 0) : ℂ) * (-(c none : ℂ) * (c (some 0) : ℂ)⁻¹) := by ring
    exact htr (hl_eq ▸ ((c none).property.isAlgebraic.neg.mul (c
        (some 0)).property.isAlgebraic.inv))
  have hc0 : c none = 0 := by
    rw [hc1, ZeroMemClass.coe_zero, zero_mul, add_zero] at hc
    exact Subtype.ext hc
  cases o with
  | none => exact hc0
  | some i =>
    fin_cases i
    exact hc1

/-- Under standard Lean axioms, concrete witness: the pair `(1, Real.log 2)` in `ℂ` is linearly
independent over
`integralClosure ℚ ℂ`. -/
theorem linearIndependent_algebraic_one_log_two :
    LinearIndependent (integralClosure ℚ ℂ) ![(1 : ℂ), (Real.log 2 : ℂ)] := by
  have hl : ∀ i : Fin 1, ![(Real.log 2 : ℂ)] i ∈ TauCeti.algebraicLogs := fun i ↦ by
    fin_cases i
    exact log_two_mem_algebraicLogs
  have hli : LinearIndependent ℚ ![(Real.log 2 : ℂ)] :=
    LinearIndependent.of_subsingleton (0 : Fin 1)
      (Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne')
  have hopt := linearIndependent_algebraic_option_one_of_fin_one hl hli
  have hcomp : ((Option.elim · (1 : ℂ) ![(Real.log 2 : ℂ)]) ∘ finSuccEquiv 1) =
      ![(1 : ℂ), (Real.log 2 : ℂ)] := by
    ext i
    fin_cases i <;> rfl
  rw [← hcomp]
  exact hopt.comp (finSuccEquiv 1) (finSuccEquiv 1).injective

/-- Under standard Lean axioms, hypothesis-sharpness counterexample for inhomogeneous Baker:
dropping membership in
`TauCeti.algebraicLogs` fails, witnessed by `l = ![Complex.I]` (`Complex.I ∉ TauCeti.algebraicLogs`
by Hermite–Lindemann, while `(-I) • 1 + 1 • I = 0` over `integralClosure ℚ ℂ`). -/
theorem exists_linearIndependent_rat_not_linearIndependent_algebraic_option :
    ∃ l : Fin 1 → ℂ, LinearIndependent ℚ l ∧ l 0 ∉ TauCeti.algebraicLogs ∧
      ¬ LinearIndependent (integralClosure ℚ ℂ) (Option.elim · (1 : ℂ) l) := by
  refine ⟨![Complex.I], LinearIndependent.of_subsingleton (0 : Fin 1) Complex.I_ne_zero, ?_, ?_⟩
  · intro hmem
    exact TauCeti.transcendental_of_mem_algebraicLogs hmem Complex.I_ne_zero
      (Complex.isIntegral_I ℚ).isAlgebraic
  · intro hli
    let Ibar : integralClosure ℚ ℂ := ⟨Complex.I, Complex.isIntegral_I ℚ⟩
    let c : Option (Fin 1) → integralClosure ℚ ℂ := fun o ↦ Option.elim o (-Ibar) (fun _ ↦ 1)
    have hsum : ∑ o : Option (Fin 1), c o • Option.elim o (1 : ℂ) ![Complex.I] = 0 := by
      simp [Fintype.sum_option, c, Subalgebra.smul_def, Ibar]
    exact one_ne_zero (Fintype.linearIndependent_iff.mp hli c hsum (some 0))

/-- Under standard Lean axioms, hypothesis-sharpness counterexample for homogeneous Baker:
dropping membership in
`TauCeti.algebraicLogs` fails, witnessed by `l = ![1, Complex.I]`. -/
theorem exists_linearIndependent_rat_not_linearIndependent_algebraic_pair :
    ∃ l : Fin 2 → ℂ, LinearIndependent ℚ l ∧ l 0 ∉ TauCeti.algebraicLogs ∧
      ¬ LinearIndependent (integralClosure ℚ ℂ) l := by
  refine ⟨![(1 : ℂ), Complex.I], ?_, ?_, ?_⟩
  · rw [LinearIndependent.pair_iff' one_ne_zero]
    intro q hq
    have him := congrArg Complex.im hq
    simp [Rat.smul_def] at him
  · intro hmem
    exact TauCeti.transcendental_of_mem_algebraicLogs hmem one_ne_zero isAlgebraic_one
  · intro hli
    let Ibar : integralClosure ℚ ℂ := ⟨Complex.I, Complex.isIntegral_I ℚ⟩
    let c : Fin 2 → integralClosure ℚ ℂ := ![-Ibar, 1]
    have hsum : ∑ i : Fin 2, c i • (![(1 : ℂ), Complex.I] i) = 0 := by
      simp [Fin.sum_univ_two, c, Subalgebra.smul_def, Ibar]
    exact one_ne_zero (Fintype.linearIndependent_iff.mp hli c hsum 1)

/-- Under standard Lean axioms, hypothesis-sharpness counterexample: dropping `LinearIndependent ℚ
l` fails even for
injective nowhere-zero families in `TauCeti.algebraicLogs`, witnessed by `(log 2, log 4)`. -/
theorem exists_mem_algebraicLogs_not_linearIndependent_algebraic :
    ∃ l : Fin 2 → ℂ, (∀ i, l i ∈ TauCeti.algebraicLogs) ∧ Function.Injective l ∧
      (∀ i, l i ≠ 0) ∧ ¬ LinearIndependent (integralClosure ℚ ℂ) l := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog4_pos : 0 < Real.log 4 := by linarith
  refine ⟨![(Real.log 2 : ℂ), (Real.log 4 : ℂ)], ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact log_two_mem_algebraicLogs
    · simpa using TauCeti.ofReal_log_mem_algebraicLogs_iff.mpr
        (isAlgebraic_natCast (R := ℚ) (A := ℝ) 4)
  · intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      have hR : Real.log 2 = Real.log 4 := Complex.ofReal_injective hij
      linarith
    · exfalso
      have hR : Real.log 4 = Real.log 2 := Complex.ofReal_injective hij
      linarith
    · rfl
  · intro i
    fin_cases i
    · exact Complex.ofReal_ne_zero.mpr hlog2_pos.ne'
    · exact Complex.ofReal_ne_zero.mpr hlog4_pos.ne'
  · intro hli
    let c : Fin 2 → integralClosure ℚ ℂ := ![-2, 1]
    have hsum : ∑ i : Fin 2, c i • (![(Real.log 2 : ℂ), (Real.log 4 : ℂ)] i) = 0 := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, c, Subalgebra.smul_def, smul_eq_mul, OneMemClass.coe_one,
        NegMemClass.coe_neg, one_mul]
      have h2 : ((2 : integralClosure ℚ ℂ) : ℂ) = 2 := rfl
      rw [h2, hlog4_eq, Complex.ofReal_mul]
      push_cast
      ring
    exact one_ne_zero (Fintype.linearIndependent_iff.mp hli c hsum 1)

/-! ### Baker's Theorem and Homogeneous Form -/

/-- **Baker's theorem on linear forms in logarithms**: the complex exponential character
`Complex.expAddChar` satisfies Baker's inhomogeneous linear-logarithm property
`AddChar.IsInhomogeneousBaker`.

Reference: Alan Baker (1966–1968), *Linear forms in the logarithms of algebraic numbers I–IV*,
Mathematika 13 (1966), 204–216; 14 (1967), 102–107, 220–228; 15 (1968), 204–216; and Alan Baker
(1975), *Transcendental Number Theory*, Ch. 2, Theorem 2.2. -/
theorem isInhomogeneousBaker_expAddChar : expAddChar.IsInhomogeneousBaker := by
  rw [AddChar.isInhomogeneousBaker_iff]
  intro n
  induction n with
  | zero =>
    intro l _ _
    exact linearIndependent_algebraic_option_one_zero l
  | succ m ih =>
    intro l hl hli
    have hl' : ∀ i, l i ∈ TauCeti.algebraicLogs := by
      simpa only [Complex.algebraicLogs_expAddChar] using hl
    refine Fintype.linearIndependent_iff.mpr fun c hc o ↦ ?_
    have hc0 : c (some 0) = 0 := by
      by_contra hc0_ne
      have hc0C : (c (some 0) : ℂ) ≠ 0 := Subtype.coe_ne_coe.mpr hc0_ne
      let β₀ : ℂ := -(c none : ℂ) * (c (some 0) : ℂ)⁻¹
      let β : Fin m → ℂ := fun j ↦ -(c (some j.succ) : ℂ) * (c (some 0) : ℂ)⁻¹
      have hβ₀ : IsAlgebraic ℚ β₀ :=
        (c none).property.isAlgebraic.neg.mul (c (some 0)).property.isAlgebraic.inv
      have hβ : ∀ j, IsAlgebraic ℚ (β j) := fun j ↦
        (c (some j.succ)).property.isAlgebraic.neg.mul (c (some 0)).property.isAlgebraic.inv
      have hrel : l 0 = β₀ + ∑ j : Fin m, β j * l j.succ := by
        rw [Fintype.sum_option, Fin.sum_univ_succ] at hc
        simp only [Option.elim_none, Option.elim_some, Subalgebra.smul_def, smul_eq_mul,
          mul_one] at hc
        apply mul_left_cancel₀ hc0C
        have hmul_sum :
            (c (some 0) : ℂ) * ∑ j : Fin m, β j * l j.succ =
              -(∑ j : Fin m, (c (some j.succ) : ℂ) * l j.succ) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [β]
          field_simp [hc0C]
        have hmul_β₀ : (c (some 0) : ℂ) * β₀ = -(c none : ℂ) := by
          dsimp only [β₀]
          field_simp [hc0C]
        rw [mul_add, hmul_β₀, hmul_sum]
        linear_combination hc
      exact baker_linear_relation_false hl' hli hβ₀ hβ hrel
    have hsub := ih (l ∘ Fin.succ) (fun j ↦ hl j.succ) (hli.comp Fin.succ (Fin.succ_injective m))
    let c' : Option (Fin m) → integralClosure ℚ ℂ :=
      fun o' ↦ Option.elim o' (c none) (fun j ↦ c (some j.succ))
    have hc' : ∑ o' : Option (Fin m), c' o' • Option.elim o' (1 : ℂ) (l ∘ Fin.succ) = 0 := by
      rw [Fintype.sum_option, Fin.sum_univ_succ, hc0, zero_smul, zero_add] at hc
      simpa only [Fintype.sum_option, Option.elim_none, Option.elim_some, c',
        Function.comp_apply] using hc
    have hc'0 := Fintype.linearIndependent_iff.mp hsub c' hc'
    cases o with
    | none => exact hc'0 none
    | some i =>
      refine Fin.cases ?_ ?_ i
      · exact hc0
      · intro j
        exact hc'0 (some j)

/-- **Baker's homogeneous theorem on linear forms in logarithms**: the complex exponential character
`Complex.expAddChar` satisfies `AddChar.IsHomogeneousBaker`. -/
theorem isHomogeneousBaker_expAddChar : expAddChar.IsHomogeneousBaker :=
  isInhomogeneousBaker_expAddChar.isHomogeneousBaker

end Complex

/-! ### Complex Linear-Form and Exponential Corollaries -/

namespace TauCeti

/-- Inhomogeneous Baker theorem in `Fin.cons` form: for every $\mathbb{Q}$-linearly independent
finite tuple `l : Fin n → ℂ` in `TauCeti.algebraicLogs`, the tuple `Fin.cons 1 l` is linearly
independent over `integralClosure ℚ ℂ`. -/
theorem linearIndependent_algebraic_cons_one_of_algebraicLogs {n : ℕ} {l : Fin n → ℂ}
    (hl : ∀ i, l i ∈ algebraicLogs) (hli : LinearIndependent ℚ l) :
    LinearIndependent (integralClosure ℚ ℂ) (Fin.cons (1 : ℂ) l) := by
  have hl' : ∀ i, l i ∈ Complex.expAddChar.algebraicLogs := by
    simpa only [Complex.algebraicLogs_expAddChar] using hl
  exact AddChar.isInhomogeneousBaker_iff_finCons.mp Complex.isInhomogeneousBaker_expAddChar
    n l hl' hli

/-- Homogeneous Baker theorem for arbitrary (possibly infinite) index types: a family in
`TauCeti.algebraicLogs` is linearly independent over `integralClosure ℚ ℂ` if and only if it is
linearly independent over `ℚ`. -/
theorem linearIndependent_algebraic_iff_rat_of_algebraicLogs {ι : Type*} {l : ι → ℂ}
    (hl : ∀ i, l i ∈ algebraicLogs) :
    LinearIndependent (integralClosure ℚ ℂ) l ↔ LinearIndependent ℚ l := by
  have hl' : ∀ i, l i ∈ Complex.expAddChar.algebraicLogs := by
    simpa only [Complex.algebraicLogs_expAddChar] using hl
  exact Complex.isHomogeneousBaker_expAddChar.linearIndependent_iff hl'

/-- **Zero-or-transcendental dichotomy for linear forms in logarithms**: every
$\overline{\mathbb{Q}}$-linear combination $\sum_i \beta_i \lambda_i$ of elements
$\lambda_i \in \mathcal{L}$ is either equal to $0$ or transcendental over $\mathbb{Q}$. -/
theorem eq_zero_or_transcendental_sum_mul_algebraicLogs {ι : Type*} [Fintype ι] {l β : ι → ℂ}
    (hl : ∀ i, l i ∈ algebraicLogs) (hβ : ∀ i, IsAlgebraic ℚ (β i)) :
    (∑ i, β i * l i) = 0 ∨ Transcendental ℚ (∑ i, β i * l i) := by
  classical
  by_cases h0 : (∑ i, β i * l i) = 0
  · exact Or.inl h0
  · right
    intro halg
    let W : Submodule ℚ ℂ := Submodule.span ℚ (Set.range l)
    have hW_fg : W.FG := Submodule.fg_span (Set.finite_range l)
    have : Module.Finite ℚ W := Module.Finite.iff_fg.mpr hW_fg
    let m : ℕ := Module.finrank ℚ W
    let b : Module.Basis (Fin m) ℚ W := Module.finBasis ℚ W
    let u : Fin m → ℂ := fun j ↦ (b j : ℂ)
    have hu_li : LinearIndependent ℚ u := b.linearIndependent.map' W.subtype W.ker_subtype
    have hW_le : W ≤ algebraicLogs := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hl i)
    have hu_mem : ∀ j, u j ∈ Complex.expAddChar.algebraicLogs := fun j ↦ by
      rw [Complex.algebraicLogs_expAddChar]
      exact hW_le (b j).property
    have haug := AddChar.isInhomogeneousBaker_iff.mp Complex.isInhomogeneousBaker_expAddChar
      m u hu_mem hu_li
    let w : ι → W := fun i ↦ ⟨l i, Submodule.subset_span ⟨i, rfl⟩⟩
    let γbar : Fin m → integralClosure ℚ ℂ := fun j ↦
      ∑ i : ι, ⟨β i, (hβ i).isIntegral⟩ * algebraMap ℚ (integralClosure ℚ ℂ) (b.repr (w i) j)
    have hsum_eq : ∑ i : ι, β i * l i = ∑ j : Fin m, (γbar j : ℂ) * u j := by
      calc ∑ i : ι, β i * l i
        _ = ∑ i : ι, β i * (∑ j : Fin m, ((b.repr (w i) j : ℚ) : ℂ) * u j) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            congr 1
            have hrep := congrArg W.subtype (b.sum_repr (w i))
            rw [map_sum] at hrep
            simpa only [Submodule.coe_subtype, map_smul, Rat.smul_def, w, u] using hrep.symm
        _ = ∑ i : ι, ∑ j : Fin m, (β i * ((b.repr (w i) j : ℚ) : ℂ)) * u j := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm
        _ = ∑ j : Fin m, ∑ i : ι, (β i * ((b.repr (w i) j : ℚ) : ℂ)) * u j :=
            Finset.sum_comm
        _ = ∑ j : Fin m, (γbar j : ℂ) * u j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.sum_mul]
            congr 1
            simp [γbar]
    let Λbar : integralClosure ℚ ℂ := ⟨∑ i, β i * l i, halg.isIntegral⟩
    let c : Option (Fin m) → integralClosure ℚ ℂ := fun o ↦ Option.elim o (-Λbar) γbar
    have hrel : ∑ o : Option (Fin m), c o • Option.elim o (1 : ℂ) u = 0 := by
      rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some, c, Subalgebra.smul_def, smul_eq_mul, mul_one,
        NegMemClass.coe_neg, Λbar]
      rw [← hsum_eq, neg_add_cancel]
    have hc_none : c none = 0 := Fintype.linearIndependent_iff.mp haug c hrel none
    have hneg0 : -(∑ i, β i * l i) = 0 := congrArg Subtype.val hc_none
    exact h0 (neg_eq_zero.mp hneg0)

/-- Every nonzero $\overline{\mathbb{Q}}$-linear combination $\sum_i \beta_i \lambda_i$ of elements
$\lambda_i \in \mathcal{L}$ is transcendental over $\mathbb{Q}$. -/
theorem transcendental_sum_mul_algebraicLogs_of_ne_zero {ι : Type*} [Fintype ι] {l β : ι → ℂ}
    (hl : ∀ i, l i ∈ algebraicLogs) (hβ : ∀ i, IsAlgebraic ℚ (β i))
    (hne : (∑ i, β i * l i) ≠ 0) :
    Transcendental ℚ (∑ i, β i * l i) :=
  (eq_zero_or_transcendental_sum_mul_algebraicLogs hl hβ).resolve_left hne

/-- **Inhomogeneous non-vanishing of linear forms in logarithms**: for any nonzero algebraic
constant $\beta_0 \in \overline{\mathbb{Q}} \setminus \{0\}$ and any algebraic coefficients
$\beta_i \in \overline{\mathbb{Q}}$ and logarithms $\lambda_i \in \mathcal{L}$, the inhomogeneous
linear form $\beta_0 + \sum_i \beta_i \lambda_i$ is nonzero. -/
theorem add_sum_mul_algebraicLogs_ne_zero {ι : Type*} [Fintype ι] {β₀ : ℂ} {l β : ι → ℂ}
    (hβ₀ : IsAlgebraic ℚ β₀) (hβ₀_ne : β₀ ≠ 0)
    (hl : ∀ i, l i ∈ algebraicLogs) (hβ : ∀ i, IsAlgebraic ℚ (β i)) :
    β₀ + ∑ i, β i * l i ≠ 0 := by
  intro h0
  have hsum_eq : ∑ i, β i * l i = -β₀ := eq_neg_of_add_eq_zero_right h0
  have htr : Transcendental ℚ (∑ i, β i * l i) :=
    transcendental_sum_mul_algebraicLogs_of_ne_zero hl hβ (hsum_eq ▸ neg_ne_zero.mpr hβ₀_ne)
  exact htr (hsum_eq ▸ hβ₀.neg)

/-- Any nontrivial $\overline{\mathbb{Q}}$-linear combination of a $\mathbb{Q}$-linearly
independent finite family in `TauCeti.algebraicLogs` is transcendental over $\mathbb{Q}$. -/
theorem transcendental_sum_mul_of_linearIndependent_algebraicLogs {ι : Type*} [Fintype ι]
    {l β : ι → ℂ} (hl : ∀ i, l i ∈ algebraicLogs) (hli : LinearIndependent ℚ l)
    (hβ : ∀ i, IsAlgebraic ℚ (β i)) (hβ_ne : ∃ i, β i ≠ 0) :
    Transcendental ℚ (∑ i, β i * l i) := by
  refine transcendental_sum_mul_algebraicLogs_of_ne_zero hl hβ fun h0 ↦ ?_
  have hli_alg : LinearIndependent (integralClosure ℚ ℂ) l :=
    (linearIndependent_algebraic_iff_rat_of_algebraicLogs hl).mpr hli
  let c : ι → integralClosure ℚ ℂ := fun i ↦ ⟨β i, (hβ i).isIntegral⟩
  have hrel : ∑ i, c i • l i = 0 := by simpa [c, Subalgebra.smul_def] using h0
  obtain ⟨i, hi⟩ := hβ_ne
  exact hi (congrArg Subtype.val (Fintype.linearIndependent_iff.mp hli_alg c hrel i))

/-- **Multi-variable Gelfond–Schneider theorem from Baker**: for a $\mathbb{Q}$-linearly
independent finite family `l` in `TauCeti.algebraicLogs` and algebraic coefficients `β` with at
least one irrational entry $\beta_i \notin \mathbb{Q}$, the exponential
$\exp\bigl(\sum_i \beta_i \lambda_i\bigr)$ is transcendental over $\mathbb{Q}$. -/
theorem transcendental_exp_sum_mul_of_linearIndependent_algebraicLogs {ι : Type*} [Fintype ι]
    {l β : ι → ℂ} (hl : ∀ i, l i ∈ algebraicLogs) (hli : LinearIndependent ℚ l)
    (hβ : ∀ i, IsAlgebraic ℚ (β i)) (hirr : ∃ i, ∀ q : ℚ, β i ≠ q) :
    Transcendental ℚ (Complex.exp (∑ i, β i * l i)) := by
  intro hexp
  set Λ : ℂ := ∑ i, β i * l i
  have hΛ_mem : Λ ∈ algebraicLogs := mem_algebraicLogs.mpr hexp
  by_cases hmem : Λ ∈ Submodule.span ℚ (Set.range l)
  · rcases (Submodule.mem_span_range_iff_exists_fun ℚ).mp hmem with ⟨q, hq⟩
    have hli_alg : LinearIndependent (integralClosure ℚ ℂ) l :=
      (linearIndependent_algebraic_iff_rat_of_algebraicLogs hl).mpr hli
    let c : ι → integralClosure ℚ ℂ :=
      fun i ↦ ⟨β i - (q i : ℂ), ((hβ i).sub (isAlgebraic_ratCast ℚ (q i))).isIntegral⟩
    have hrel : ∑ i, c i • l i = 0 := by
      have hq' : ∑ i, (q i : ℂ) * l i = Λ := by simpa [Rat.smul_def] using hq
      calc ∑ i, c i • l i
        _ = ∑ i, (β i * l i - (q i : ℂ) * l i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [c, Subalgebra.smul_def, sub_mul]
        _ = (∑ i, β i * l i) - ∑ i, (q i : ℂ) * l i := by rw [Finset.sum_sub_distrib]
        _ = 0 := by rw [hq', sub_self]
    obtain ⟨i, hi⟩ := hirr
    have hci : c i = 0 := Fintype.linearIndependent_iff.mp hli_alg c hrel i
    have heq : β i - (q i : ℂ) = 0 := congrArg Subtype.val hci
    exact hi (q i) (sub_eq_zero.mp heq)
  · let l' : Option ι → ℂ := (Option.elim · Λ l)
    have hl'_mem : ∀ o, l' o ∈ algebraicLogs := fun o ↦ by
      cases o with
      | none => exact hΛ_mem
      | some i => exact hl i
    have hl'_li : LinearIndependent ℚ l' := by
      refine Fintype.linearIndependent_iff.mpr fun q hq o ↦ ?_
      rw [Fintype.sum_option] at hq
      have hq_none : q none = 0 := by
        by_contra hq0
        apply hmem
        rw [Submodule.mem_span_range_iff_exists_fun]
        refine ⟨fun i ↦ -(q none)⁻¹ * q (some i), ?_⟩
        have hΛ_eq : q none • Λ = -(∑ i, q (some i) • l i) := eq_neg_of_add_eq_zero_left hq
        calc ∑ i, (-(q none)⁻¹ * q (some i)) • l i
          _ = (-(q none)⁻¹) • (∑ i, q (some i) • l i) := by
              rw [Finset.smul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ (smul_smul _ _ _).symm
          _ = (q none)⁻¹ • (-(∑ i, q (some i) • l i)) := by rw [neg_smul, smul_neg]
          _ = (q none)⁻¹ • (q none • Λ) := by rw [← hΛ_eq]
          _ = Λ := inv_smul_smul₀ hq0 Λ
      cases o with
      | none => exact hq_none
      | some i =>
        rw [hq_none, zero_smul, zero_add] at hq
        exact Fintype.linearIndependent_iff.mp hli (fun j ↦ q (some j)) hq i
    have hl'_alg : LinearIndependent (integralClosure ℚ ℂ) l' :=
      (linearIndependent_algebraic_iff_rat_of_algebraicLogs hl'_mem).mpr hl'_li
    let c : Option ι → integralClosure ℚ ℂ :=
      fun o ↦ Option.elim o (-1) (fun i ↦ ⟨β i, (hβ i).isIntegral⟩)
    have hrel : ∑ o : Option ι, c o • l' o = 0 := by
      rw [Fintype.sum_option]
      simp [c, l', Subalgebra.smul_def, Λ]
    have hc_none : c none = 0 := Fintype.linearIndependent_iff.mp hl'_alg c hrel none
    exact neg_ne_zero.mpr one_ne_zero hc_none

/-- **Inhomogeneous exponential transcendence from Baker**: for any nonzero algebraic constant
$\beta_0 \in \overline{\mathbb{Q}} \setminus \{0\}$, algebraic coefficients $\beta_i$, and
logarithms $\lambda_i \in \mathcal{L}$, the complex exponential
$\exp\bigl(\beta_0 + \sum_i \beta_i \lambda_i\bigr)$ is transcendental over $\mathbb{Q}$. -/
theorem transcendental_exp_add_sum_mul_algebraicLogs {ι : Type*} [Fintype ι] {β₀ : ℂ}
    {l β : ι → ℂ} (hβ₀ : IsAlgebraic ℚ β₀) (hβ₀_ne : β₀ ≠ 0)
    (hl : ∀ i, l i ∈ algebraicLogs) (hβ : ∀ i, IsAlgebraic ℚ (β i)) :
    Transcendental ℚ (Complex.exp (β₀ + ∑ i, β i * l i)) := by
  intro hexp
  set Λ : ℂ := β₀ + ∑ i, β i * l i
  let l' : Option ι → ℂ := (Option.elim · Λ l)
  let β' : Option ι → ℂ := (Option.elim · (-1) β)
  have hl' : ∀ o, l' o ∈ algebraicLogs := fun o ↦ by
    cases o with
    | none => exact mem_algebraicLogs.mpr hexp
    | some i => exact hl i
  have hβ' : ∀ o, IsAlgebraic ℚ (β' o) := fun o ↦ by
    cases o with
    | none => exact isAlgebraic_one.neg
    | some i => exact hβ i
  have hzero : β₀ + ∑ o : Option ι, β' o * l' o = 0 := by
    rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, β', l', Λ]
    ring
  exact add_sum_mul_algebraicLogs_ne_zero hβ₀ hβ₀_ne hl' hβ' hzero

end TauCeti

/-! ### Real Specializations -/

namespace Real

/-- For every injective family $(p_i)_{i \in \iota}$ of prime numbers, the complexified logarithms
$(\log p_i)_{i \in \iota}$ are linearly independent over `integralClosure ℚ ℂ`. -/
theorem linearIndependent_algebraic_log_of_prime {ι : Type*} {p : ι → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    LinearIndependent (integralClosure ℚ ℂ) (fun i ↦ (Real.log (p i) : ℂ)) := by
  have hl : ∀ i, (Real.log (p i) : ℂ) ∈ TauCeti.algebraicLogs := fun i ↦
    TauCeti.ofReal_log_mem_algebraicLogs_iff.mpr (isAlgebraic_natCast (p i))
  have hli : LinearIndependent ℚ (fun i ↦ (Real.log (p i) : ℂ)) :=
    linearIndependent_rat_ofReal_comp (Real.linearIndependent_rat_log_of_prime hp hinj)
  exact (TauCeti.linearIndependent_algebraic_iff_rat_of_algebraicLogs hl).mpr hli

/-- **Product of algebraic powers**: for positive real algebraic numbers $\alpha_i > 0$ whose
logarithms are $\mathbb{Q}$-linearly independent and algebraic real exponents $\beta_i$ at least
one of which is irrational, the real product $\prod_i \alpha_i^{\beta_i}$ is transcendental over
$\mathbb{Q}$. -/
theorem transcendental_rat_prod_rpow_of_linearIndependent_log {ι : Type*} [Fintype ι]
    {α β : ι → ℝ} (hpos : ∀ i, 0 < α i) (hα : ∀ i, IsAlgebraic ℚ (α i))
    (hli : LinearIndependent ℚ (fun i ↦ Real.log (α i)))
    (hβ : ∀ i, IsAlgebraic ℚ (β i)) (hirr : ∃ i, Irrational (β i)) :
    Transcendental ℚ (∏ i, (α i) ^ (β i)) := by
  have hprod_eq : ∏ i, (α i) ^ (β i) = Real.exp (∑ i, β i * Real.log (α i)) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Real.rpow_def_of_pos (hpos i), mul_comm]
  rw [hprod_eq, ← transcendental_algebraMap_iff Complex.ofReal_injective]
  change Transcendental ℚ ((Real.exp (∑ i, β i * Real.log (α i)) : ℝ) : ℂ)
  rw [Complex.ofReal_exp, Complex.ofReal_sum]
  simp only [Complex.ofReal_mul]
  refine TauCeti.transcendental_exp_sum_mul_of_linearIndependent_algebraicLogs
    (fun i ↦ TauCeti.ofReal_log_mem_algebraicLogs_iff.mpr (hα i))
    (linearIndependent_rat_ofReal_comp hli)
    (fun i ↦ (hβ i).algebraMap) ?_
  obtain ⟨i, hi⟩ := hirr
  refine ⟨i, fun q hq ↦ hi.ne_rat q ?_⟩
  exact Complex.ofReal_injective (by simpa using hq)

/-- For any real algebraic numbers $a, b$ not both zero and any positive real algebraic number
$\alpha > 0$ with $\alpha \ne 1$, the real linear combination $a\pi + b\log\alpha$ is
transcendental over $\mathbb{Q}$. -/
theorem transcendental_rat_add_mul_pi_log {a b α : ℝ} (ha : IsAlgebraic ℚ a)
    (hb : IsAlgebraic ℚ b) (hab : a ≠ 0 ∨ b ≠ 0) (hα_pos : 0 < α) (hα_ne : α ≠ 1)
    (hα : IsAlgebraic ℚ α) :
    Transcendental ℚ (a * Real.pi + b * Real.log α) := by
  have hlogα : Real.log α ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hα_pos hα_ne
  let l : Fin 2 → ℂ := ![(Real.pi : ℂ) * Complex.I, (Real.log α : ℂ)]
  let β : Fin 2 → ℂ := ![-(a : ℂ) * Complex.I, (b : ℂ)]
  have hl : ∀ i, l i ∈ TauCeti.algebraicLogs := fun i ↦ by
    fin_cases i
    · exact TauCeti.pi_mul_I_mem_algebraicLogs
    · exact TauCeti.ofReal_log_mem_algebraicLogs_iff.mpr hα
  have hli : LinearIndependent ℚ l := by
    refine Fintype.linearIndependent_iff.mpr fun q hq ↦ ?_
    rw [Fin.sum_univ_two] at hq
    simp only [l, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Rat.smul_def] at hq
    have him : (q 0 : ℝ) * Real.pi = 0 := by simpa using congrArg Complex.im hq
    have hre : (q 1 : ℝ) * Real.log α = 0 := by simpa using congrArg Complex.re hq
    have hq0 : q 0 = 0 := Rat.cast_eq_zero.mp ((mul_eq_zero.mp him).resolve_right Real.pi_ne_zero)
    have hq1 : q 1 = 0 := Rat.cast_eq_zero.mp ((mul_eq_zero.mp hre).resolve_right hlogα)
    exact Fin.forall_fin_two.mpr ⟨hq0, hq1⟩
  have hβ : ∀ i, IsAlgebraic ℚ (β i) := fun i ↦ by
    fin_cases i
    · exact (ha.algebraMap.neg).mul (Complex.isIntegral_I ℚ).isAlgebraic
    · exact hb.algebraMap
  have hβ_ne : ∃ i, β i ≠ 0 := by
    rcases hab with ha0 | hb0
    · exact ⟨0, mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ha0)) Complex.I_ne_zero⟩
    · exact ⟨1, Complex.ofReal_ne_zero.mpr hb0⟩
  have hsum : ∑ i : Fin 2, β i * l i = ((a * Real.pi + b * Real.log α : ℝ) : ℂ) := by
    rw [Fin.sum_univ_two]
    simp only [β, l, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Complex.ofReal_add, Complex.ofReal_mul]
    calc -(a : ℂ) * Complex.I * ((Real.pi : ℂ) * Complex.I) + (b : ℂ) * (Real.log α : ℂ)
      _ = -(a : ℂ) * (Real.pi : ℂ) * (Complex.I * Complex.I) + (b : ℂ) * (Real.log α : ℂ) := by
        ring
      _ = (a : ℂ) * (Real.pi : ℂ) + (b : ℂ) * (Real.log α : ℂ) := by
        rw [Complex.I_mul_I]
        ring
  have htrC := TauCeti.transcendental_sum_mul_of_linearIndependent_algebraicLogs hl hli hβ hβ_ne
  rw [hsum] at htrC
  exact (transcendental_algebraMap_iff Complex.ofReal_injective).mp htrC

/-- For every positive real number $\alpha > 0$ algebraic over $\mathbb{Q}$ with $\alpha \ne 1$,
$\pi + \log \alpha$ is transcendental over $\mathbb{Q}$. -/
theorem transcendental_rat_pi_add_log_of_isAlgebraic {α : ℝ} (hα_pos : 0 < α) (hα_ne : α ≠ 1)
    (hα : IsAlgebraic ℚ α) :
    Transcendental ℚ (Real.pi + Real.log α) := by
  simpa only [one_mul] using
    transcendental_rat_add_mul_pi_log isAlgebraic_one isAlgebraic_one (Or.inl one_ne_zero)
      hα_pos hα_ne hα

/-- The real number $\pi + \log 2$ is transcendental over $\mathbb{Q}$. -/
theorem transcendental_rat_pi_add_log_two : Transcendental ℚ (Real.pi + Real.log 2) :=
  transcendental_rat_pi_add_log_of_isAlgebraic (by norm_num) (by norm_num)
    (by simpa using isAlgebraic_natCast (R := ℚ) (A := ℝ) 2)

/-- The real number $\pi + \log 2$ is irrational. -/
theorem irrational_pi_add_log_two : Irrational (Real.pi + Real.log 2) :=
  transcendental_rat_pi_add_log_two.irrational

/-- For every injective finite tuple $p : \mathrm{Fin}\,n \to \mathbb{N}$ of prime numbers, the
augmented family `Option.elim · (1 : ℂ) (fun i ↦ (Real.log (p i) : ℂ))` is linearly independent
over `integralClosure ℚ ℂ`. -/
theorem linearIndependent_algebraic_cons_one_log_of_prime {n : ℕ} {p : Fin n → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    LinearIndependent (integralClosure ℚ ℂ)
      (Option.elim · (1 : ℂ) (fun i ↦ (Real.log (p i) : ℂ))) := by
  have hl : ∀ i, (Real.log (p i) : ℂ) ∈ Complex.expAddChar.algebraicLogs := fun i ↦ by
    rw [Complex.algebraicLogs_expAddChar]
    exact TauCeti.ofReal_log_mem_algebraicLogs_iff.mpr (isAlgebraic_natCast (p i))
  have hli : LinearIndependent ℚ (fun i ↦ (Real.log (p i) : ℂ)) :=
    linearIndependent_rat_ofReal_comp (Real.linearIndependent_rat_log_of_prime hp hinj)
  exact AddChar.isInhomogeneousBaker_iff.mp Complex.isInhomogeneousBaker_expAddChar n _ hl hli

/-- For positive real algebraic numbers $\alpha_i > 0$ whose real logarithms are
$\mathbb{Q}$-linearly independent, algebraic real coefficients $\beta_i$ not all zero, and any
algebraic real constant $\beta_0$, the linear form $\beta_0 + \sum_i \beta_i \log \alpha_i$ is
transcendental over $\mathbb{Q}$. -/
theorem transcendental_rat_sum_mul_log_of_linearIndependent {ι : Type*} [Fintype ι]
    {β₀ : ℝ} {α β : ι → ℝ} (hpos : ∀ i, 0 < α i) (hα : ∀ i, IsAlgebraic ℚ (α i))
    (hli : LinearIndependent ℚ (fun i ↦ Real.log (α i))) (hβ₀ : IsAlgebraic ℚ β₀)
    (hβ : ∀ i, IsAlgebraic ℚ (β i)) (hβ_ne : ∃ i, β i ≠ 0) :
    Transcendental ℚ (β₀ + ∑ i, β i * Real.log (α i)) := by
  intro halg
  have hsum_alg : IsAlgebraic ℚ (∑ i, β i * Real.log (α i)) := by
    have hsub := halg.sub hβ₀
    rwa [add_sub_cancel_left] at hsub
  have hl : ∀ i, (Real.log (α i) : ℂ) ∈ TauCeti.algebraicLogs := fun i ↦ by
    rw [TauCeti.mem_algebraicLogs, ← Complex.ofReal_exp, Real.exp_log (hpos i)]
    exact (hα i).algebraMap
  have hβ_neC : ∃ i, (β i : ℂ) ≠ 0 := by
    obtain ⟨i, hi⟩ := hβ_ne
    exact ⟨i, Complex.ofReal_ne_zero.mpr hi⟩
  have htrC := TauCeti.transcendental_sum_mul_of_linearIndependent_algebraicLogs
    hl (linearIndependent_rat_ofReal_comp hli) (fun i ↦ (hβ i).algebraMap) hβ_neC
  have hsumC : IsAlgebraic ℚ (∑ i, (β i : ℂ) * (Real.log (α i) : ℂ)) := by
    have h := hsum_alg.algebraMap (A := ℂ)
    simpa [Complex.ofReal_sum, Complex.ofReal_mul] using h
  exact htrC hsumC

/-- For positive real algebraic numbers $\alpha_i > 0$ whose real logarithms are
$\mathbb{Q}$-linearly independent, algebraic real coefficients $\beta_i$, and an algebraic real
constant $\beta_0$ such that $\beta_0 \ne 0$ or some $\beta_i \ne 0$, the inhomogeneous linear form
$\beta_0 + \sum_i \beta_i \log \alpha_i$ is nonzero. -/
theorem add_sum_mul_log_ne_zero_of_linearIndependent {ι : Type*} [Fintype ι]
    {β₀ : ℝ} {α β : ι → ℝ} (hpos : ∀ i, 0 < α i) (hα : ∀ i, IsAlgebraic ℚ (α i))
    (hli : LinearIndependent ℚ (fun i ↦ Real.log (α i))) (hβ₀ : IsAlgebraic ℚ β₀)
    (hβ : ∀ i, IsAlgebraic ℚ (β i)) (hne : β₀ ≠ 0 ∨ ∃ i, β i ≠ 0) :
    β₀ + ∑ i, β i * Real.log (α i) ≠ 0 := by
  rcases hne with hβ₀_ne | hβ_ne
  · intro h0
    have hl : ∀ i, (Real.log (α i) : ℂ) ∈ TauCeti.algebraicLogs := fun i ↦ by
      rw [TauCeti.mem_algebraicLogs, ← Complex.ofReal_exp, Real.exp_log (hpos i)]
      exact (hα i).algebraMap
    have h0C : (β₀ : ℂ) + ∑ i, (β i : ℂ) * (Real.log (α i) : ℂ) = 0 := by
      have h := congrArg (Complex.ofReal) h0
      simpa [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul] using h
    exact TauCeti.add_sum_mul_algebraicLogs_ne_zero hβ₀.algebraMap
      (Complex.ofReal_ne_zero.mpr hβ₀_ne) hl (fun i ↦ (hβ i).algebraMap) h0C
  · exact (transcendental_rat_sum_mul_log_of_linearIndependent hpos hα hli hβ₀ hβ hβ_ne).ne_zero

/-- **Baker's inhomogeneous multiplicative theorem**: for a nonzero real algebraic number
$\beta_0 \ne 0$, positive real algebraic numbers $\alpha_i > 0$, and algebraic real exponents
$\beta_i$, the product $\exp(\beta_0) \prod_i \alpha_i^{\beta_i}$ is transcendental over
$\mathbb{Q}$. -/
theorem transcendental_rat_exp_mul_prod_rpow {ι : Type*} [Fintype ι]
    {β₀ : ℝ} {α β : ι → ℝ} (hβ₀ : IsAlgebraic ℚ β₀) (hβ₀_ne : β₀ ≠ 0)
    (hpos : ∀ i, 0 < α i) (hα : ∀ i, IsAlgebraic ℚ (α i)) (hβ : ∀ i, IsAlgebraic ℚ (β i)) :
    Transcendental ℚ (Real.exp β₀ * ∏ i, (α i) ^ (β i)) := by
  have hprod_eq :
      Real.exp β₀ * ∏ i, (α i) ^ (β i) = Real.exp (β₀ + ∑ i, β i * Real.log (α i)) := by
    rw [Real.exp_add, Real.exp_sum]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Real.rpow_def_of_pos (hpos i), mul_comm]
  rw [hprod_eq, ← transcendental_algebraMap_iff Complex.ofReal_injective]
  change Transcendental ℚ ((Real.exp (β₀ + ∑ i, β i * Real.log (α i)) : ℝ) : ℂ)
  rw [Complex.ofReal_exp, Complex.ofReal_add, Complex.ofReal_sum]
  simp only [Complex.ofReal_mul]
  have hl : ∀ i, (Real.log (α i) : ℂ) ∈ TauCeti.algebraicLogs := fun i ↦ by
    rw [TauCeti.mem_algebraicLogs, ← Complex.ofReal_exp, Real.exp_log (hpos i)]
    exact (hα i).algebraMap
  exact TauCeti.transcendental_exp_add_sum_mul_algebraicLogs hβ₀.algebraMap
    (Complex.ofReal_ne_zero.mpr hβ₀_ne) hl (fun i ↦ (hβ i).algebraMap)

/-- For a real algebraic number $a$, positive real algebraic numbers $\alpha_i > 0$ whose real
logarithms are $\mathbb{Q}$-linearly independent, and real algebraic coefficients $\beta_i$ such
that $a \ne 0$ or some $\beta_i \ne 0$, the real linear combination
$a\pi + \sum_i \beta_i \log \alpha_i$ is transcendental over $\mathbb{Q}$. -/
theorem transcendental_rat_mul_pi_add_sum_mul_log {ι : Type*} [Fintype ι]
    {a : ℝ} {α β : ι → ℝ} (ha : IsAlgebraic ℚ a) (hpos : ∀ i, 0 < α i)
    (hα : ∀ i, IsAlgebraic ℚ (α i)) (hli : LinearIndependent ℚ (fun i ↦ Real.log (α i)))
    (hβ : ∀ i, IsAlgebraic ℚ (β i)) (hne : a ≠ 0 ∨ ∃ i, β i ≠ 0) :
    Transcendental ℚ (a * Real.pi + ∑ i, β i * Real.log (α i)) := by
  let l : Option ι → ℂ :=
    fun o ↦ Option.elim o ((Real.pi : ℂ) * Complex.I) (fun i ↦ (Real.log (α i) : ℂ))
  let γ : Option ι → ℂ := fun o ↦ Option.elim o (-(a : ℂ) * Complex.I) (fun i ↦ (β i : ℂ))
  have hl : ∀ o, l o ∈ TauCeti.algebraicLogs := fun o ↦ by
    cases o with
    | none => exact TauCeti.pi_mul_I_mem_algebraicLogs
    | some i =>
      simp only [l, Option.elim_some]
      rw [TauCeti.mem_algebraicLogs, ← Complex.ofReal_exp, Real.exp_log (hpos i)]
      exact (hα i).algebraMap
  have hli_opt : LinearIndependent ℚ l := by
    refine Fintype.linearIndependent_iff.mpr fun q hq o ↦ ?_
    rw [Fintype.sum_option] at hq
    simp only [Option.elim_none, Option.elim_some, l, Rat.smul_def] at hq
    have him : (q none : ℝ) * Real.pi = 0 := by
      simpa [Complex.im_sum] using congrArg Complex.im hq
    have hq_none : q none = 0 :=
      Rat.cast_eq_zero.mp ((mul_eq_zero.mp him).resolve_right Real.pi_ne_zero)
    have hre : ∑ i : ι, (q (some i) : ℝ) * Real.log (α i) = 0 := by
      simpa [Complex.re_sum] using congrArg Complex.re hq
    cases o with
    | none => exact hq_none
    | some i =>
      have hre' : ∑ j : ι, q (some j) • Real.log (α j) = 0 := by
        simpa [Rat.smul_def] using hre
      exact Fintype.linearIndependent_iff.mp hli (fun j ↦ q (some j)) hre' i
  have hγ : ∀ o, IsAlgebraic ℚ (γ o) := fun o ↦ by
    cases o with
    | none => exact ha.algebraMap.neg.mul (Complex.isIntegral_I ℚ).isAlgebraic
    | some i => exact (hβ i).algebraMap
  have hγ_ne : ∃ o, γ o ≠ 0 := by
    rcases hne with ha0 | ⟨i, hi⟩
    · exact ⟨none,
        mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ha0)) Complex.I_ne_zero⟩
    · exact ⟨some i, Complex.ofReal_ne_zero.mpr hi⟩
  have hsum :
      ∑ o : Option ι, γ o * l o = ((a * Real.pi + ∑ i, β i * Real.log (α i) : ℝ) : ℂ) := by
    rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, γ, l, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_sum]
    have hpi_term :
        -(a : ℂ) * Complex.I * ((Real.pi : ℂ) * Complex.I) = (a : ℂ) * (Real.pi : ℂ) := by
      calc -(a : ℂ) * Complex.I * ((Real.pi : ℂ) * Complex.I)
        _ = -(a : ℂ) * (Real.pi : ℂ) * (Complex.I * Complex.I) := by ring
        _ = (a : ℂ) * (Real.pi : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [hpi_term]
  have htrC := TauCeti.transcendental_sum_mul_of_linearIndependent_algebraicLogs hl hli_opt hγ hγ_ne
  rw [hsum] at htrC
  exact (transcendental_algebraMap_iff Complex.ofReal_injective).mp htrC

/-- For positive real algebraic numbers $\alpha_i > 0$ whose logarithms are $\mathbb{Q}$-linearly
independent and algebraic real exponents $\beta_i$ at least one of which is irrational, the real
product $\prod_i \alpha_i^{\beta_i}$ is irrational. -/
theorem irrational_prod_rpow_of_linearIndependent_log {ι : Type*} [Fintype ι]
    {α β : ι → ℝ} (hpos : ∀ i, 0 < α i) (hα : ∀ i, IsAlgebraic ℚ (α i))
    (hli : LinearIndependent ℚ (fun i ↦ Real.log (α i)))
    (hβ : ∀ i, IsAlgebraic ℚ (β i)) (hirr : ∃ i, Irrational (β i)) :
    Irrational (∏ i, (α i) ^ (β i)) :=
  (transcendental_rat_prod_rpow_of_linearIndependent_log hpos hα hli hβ hirr).irrational

end Real
