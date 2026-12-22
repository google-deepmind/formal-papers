/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# The Lang–Rohrlich Conjecture for Special Values of Euler's Gamma Function

This module states the Lang–Rohrlich conjecture (`PaperLib.Complex.LangRohrlichConjecture`) on
the algebraic independence over $\mathbb{Q}$ of $\pi$ and the values $\Gamma(a / q)$ at primitive
fractions $a / q$ ($1 \le a < q$, $\gcd(a, q) = 1$) for integers $q > 2$, and establishes basic
totient parity identities, the sharpness of the threshold $q > 2$ at $q = 2$, and conditional
transcendence corollaries under standard Lean axioms.

## Main definitions

- `PaperLib.Complex.LangRohrlichConjecture`: the Lang–Rohrlich conjecture on $\mathbb{C}$.

## Main results

- `PaperLib.Complex.two_mul_totient_div_two`,
  `PaperLib.Complex.two_le_one_add_totient_div_two`,
  `PaperLib.Complex.one_add_totient_div_two_small`: exact halving of $\varphi(q)$ for $q > 2$,
  lower bound $2 \le 1 + \varphi(q) / 2$, and explicit values at $q = 3, 4, 5$.
- `PaperLib.Complex.langRohrlichConjecture_def`, `PaperLib.Complex.langRohrlichConjecture_iff`:
  unfolding characterizations of `PaperLib.Complex.LangRohrlichConjecture`.
- `PaperLib.Complex.trdeg_adjoin_pi_gamma_half_le_one`: unconditional upper bound
  $\mathrm{tr.deg.}_{\mathbb{Q}}\,\mathbb{Q}(\pi, \Gamma(1/2)) \le 1$ via Euler's reflection
  formula, witnessing the necessity of $q > 2$ against $1 + \varphi(2) / 2 = 3 / 2$.
- `PaperLib.Complex.three_le_trdeg_gamma_fifths_of_langRohrlich`,
  `PaperLib.Complex.exists_transcendental_gamma_div_of_langRohrlich`,
  `PaperLib.Complex.exists_transcendental_gamma_fifth_of_langRohrlich`,
  `PaperLib.Complex.transcendental_gamma_one_fifth_of_langRohrlich`: conditional
  transcendence-degree and irrational-value transcendence consequences under
  `PaperLib.Complex.LangRohrlichConjecture`.

## References

- S. Gun, M. R. Murty, and P. Rath, *Transcendental values of certain Eichler integrals*, Bull.
  Lond. Math. Soc. 43 (2011), no. 5, 939–952, Conjecture 3.3, doi:10.1112/blms/bdr031.
- B. H. Gross, *On the periods of abelian integrals and a formula of Chowla and Selberg*, Invent.
  Math. 45 (1978), no. 2, 193–211, doi:10.1007/bf01390273.
- A. Baker, *Transcendental Number Theory*, Cambridge University Press, 1975,
  doi:10.1017/cbo9780511565977.
- M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Springer, 2000,
  doi:10.1007/978-3-662-11569-5.
* Sebastian Eterović, Adele Padgett, *Some equations involving the gamma function*,
  arXiv:2310.01658 (2023) (source licensed under CC BY 4.0).

## Tags

transcendence, gamma function, Lang-Rohrlich conjecture, transcendence degree
-/

public section

open scoped Cardinal

namespace PaperLib.Complex

section PrivateHelpers

private lemma trdeg_le_of_le_algebraicClosure {K L : IntermediateField ℚ ℂ}
    (h : K ≤ (algebraicClosure L ℂ).restrictScalars ℚ) :
    Algebra.trdeg ℚ K ≤ Algebra.trdeg ℚ L := by
  let M : IntermediateField ℚ ℂ := (algebraicClosure L ℂ).restrictScalars ℚ
  have hinc : Algebra.trdeg ℚ K ≤ Algebra.trdeg ℚ M :=
    trdeg_le_of_injective (IntermediateField.inclusion h) (IntermediateField.inclusion h).injective
  have hML : Algebra.trdeg ℚ M = Algebra.trdeg ℚ L := by
    change Algebra.trdeg ℚ (algebraicClosure L ℂ) = Algebra.trdeg ℚ L
    rw [← trdeg_add_eq ℚ L (A := algebraicClosure L ℂ),
      trdeg_eq_zero (R := L) (A := algebraicClosure L ℂ), add_zero]
  exact hinc.trans_eq hML

private lemma trdeg_adjoin_range_le {n : ℕ} (v : Fin n → ℂ) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range v)) ≤ n := by
  let K := IntermediateField.adjoin ℚ (Set.range v)
  let T : Set K := Set.range fun i : Fin n ↦
    (⟨v i, IntermediateField.subset_adjoin ℚ (Set.range v) ⟨i, rfl⟩⟩ : K)
  let K₀ : IntermediateField ℚ K := IntermediateField.adjoin ℚ T
  have hK₀ : K₀ = ⊤ := eq_top_iff.mpr fun z _ ↦ by
    have hKL : K ≤ K₀.map K.val := IntermediateField.adjoin_le_iff.mpr <| by
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨v i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩,
        IntermediateField.subset_adjoin ℚ T ⟨i, rfl⟩, rfl⟩
    rcases hKL z.property with ⟨w, hw, hw_eq⟩
    exact Subtype.val_injective hw_eq ▸ hw
  have : Algebra.IsAlgebraic K₀ K :=
    ⟨fun z ↦ isAlgebraic_algebraMap (⟨z, hK₀ ▸ IntermediateField.mem_top⟩ : K₀)⟩
  have htr0 : Algebra.trdeg (Algebra.adjoin ℚ T) K = 0 := by
    open scoped IntermediateField.algebraAdjoinAdjoin in
    rw [← TauCeti.trdeg_eq_of_isAlgebraic_base (R := Algebra.adjoin ℚ T) (S := K₀) (A := K)]
    exact trdeg_eq_zero
  let _ : Algebra.IsAlgebraic (Algebra.adjoin ℚ T) K := trdeg_eq_zero_iff.mp htr0
  have h1 : Algebra.trdeg ℚ K ≤ #T := Algebra.IsAlgebraic.trdeg_le_cardinalMk ℚ T
  have h2 : Cardinal.lift.{0} #T ≤ Cardinal.lift #(Fin n) := Cardinal.mk_range_le_lift
  rw [Cardinal.lift_uzero, Cardinal.mk_fin, Cardinal.lift_natCast] at h2
  exact h1.trans h2

private lemma sin_nat_mul_pi_div_five_mem_algebraicClosure (L : IntermediateField ℚ ℂ) (k : ℕ) :
    Complex.sin ((Real.pi : ℂ) * ((k : ℂ) / 5)) ∈ algebraicClosure L ℂ := by
  let θ : ℂ := (Real.pi : ℂ) * ((k : ℂ) / 5)
  have hu : Complex.exp (θ * Complex.I) ∈ algebraicClosure L ℂ := by
    have huQ : IsAlgebraic ℚ (Complex.exp (θ * Complex.I)) := by
      refine IsAlgebraic.of_pow (by decide : 0 < 10) ?_
      rw [← Complex.exp_natCast_mul]
      have heq : (10 : ℕ) * (θ * Complex.I) = (k : ℕ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        dsimp only [θ]; push_cast; ring
      rw [heq, Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow]
      exact isAlgebraic_one
    exact mem_algebraicClosure_iff.mpr (huQ.tower_top L)
  have hv : Complex.exp (-θ * Complex.I) ∈ algebraicClosure L ℂ := by
    rw [neg_mul, Complex.exp_neg]
    exact (algebraicClosure L ℂ).inv_mem hu
  have hI : Complex.I ∈ algebraicClosure L ℂ := by
    have hIQ : IsAlgebraic ℚ Complex.I := ⟨Polynomial.X ^ 2 + 1,
      fun hp ↦ by simpa using congrArg (fun p : Polynomial ℚ ↦ p.coeff 0) hp, by simp⟩
    exact mem_algebraicClosure_iff.mpr (hIQ.tower_top L)
  have h2 : (2 : ℂ) ∈ algebraicClosure L ℂ := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num]
    exact (algebraicClosure L ℂ).add_mem
      (algebraicClosure L ℂ).one_mem (algebraicClosure L ℂ).one_mem
  rw [Complex.sin]
  exact (algebraicClosure L ℂ).div_mem
    ((algebraicClosure L ℂ).mul_mem ((algebraicClosure L ℂ).sub_mem hv hu) hI) h2

end PrivateHelpers

/-- For every integer $q > 2$, Euler's totient $\varphi(q)$ is even, so
$2 \cdot (\varphi(q) / 2) = \varphi(q)$. -/
theorem two_mul_totient_div_two {q : ℕ} (hq : 2 < q) :
    2 * (Nat.totient q / 2) = Nat.totient q :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.totient_even hq))

/-- For every integer $q > 2$, the Lang–Rohrlich transcendence-degree lower bound $1 + \varphi(q)/2$
is at least $2$. -/
theorem two_le_one_add_totient_div_two {q : ℕ} (hq : 2 < q) :
    2 ≤ 1 + Nat.totient q / 2 := by
  have hpos : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
  have heq := two_mul_totient_div_two hq
  omega

/-- Explicit values of the Lang–Rohrlich dimension bound $1 + \varphi(q) / 2$ for $q = 3, 4, 5$. -/
theorem one_add_totient_div_two_small :
    1 + Nat.totient 3 / 2 = 2 ∧ 1 + Nat.totient 4 / 2 = 2 ∧ 1 + Nat.totient 5 / 2 = 3 :=
  ⟨by rw [Nat.totient_prime Nat.prime_three], by decide, by rw [Nat.totient_prime Nat.prime_five]⟩

/-- The Lang–Rohrlich conjecture (Gun, Murty, and Rath, *Bull. Lond. Math. Soc.* 43 (2011),
no. 5, 939–952, Conjecture 3.3): for every integer $q > 2$, the field generated over $\mathbb{Q}$
by $\pi$ and $\Gamma(a / q)$ for $1 \le a < q$ with $\gcd(a, q) = 1$ has transcendence degree at
least $1 + \varphi(q) / 2$ over $\mathbb{Q}$. -/
@[expose] def LangRohrlichConjecture : Prop :=
  ∀ q : ℕ, 2 < q →
    ((1 + Nat.totient q / 2 : ℕ) : Cardinal) ≤
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          ({(Real.pi : ℂ)} ∪
            {w : ℂ | ∃ a : ℕ, 1 ≤ a ∧ a < q ∧ Nat.Coprime a q ∧
              w = Complex.Gamma ((a : ℂ) / (q : ℂ))}))

/-- Definitional equality for `PaperLib.Complex.LangRohrlichConjecture`. -/
lemma langRohrlichConjecture_def :
    LangRohrlichConjecture =
      (∀ q : ℕ, 2 < q →
        ((1 + Nat.totient q / 2 : ℕ) : Cardinal) ≤
          Algebra.trdeg ℚ
            (IntermediateField.adjoin ℚ
              ({(Real.pi : ℂ)} ∪
                {w : ℂ | ∃ a : ℕ, 1 ≤ a ∧ a < q ∧ Nat.Coprime a q ∧
                  w = Complex.Gamma ((a : ℂ) / (q : ℂ))}))) := rfl

/-- Unfolding characterization of `PaperLib.Complex.LangRohrlichConjecture`. -/
lemma langRohrlichConjecture_iff :
    LangRohrlichConjecture ↔
      ∀ q : ℕ, 2 < q →
        ((1 + Nat.totient q / 2 : ℕ) : Cardinal) ≤
          Algebra.trdeg ℚ
            (IntermediateField.adjoin ℚ
              ({(Real.pi : ℂ)} ∪
                {w : ℂ | ∃ a : ℕ, 1 ≤ a ∧ a < q ∧ Nat.Coprime a q ∧
                  w = Complex.Gamma ((a : ℂ) / (q : ℂ))})) := Iff.rfl

/-- At $q = 2$, the field generated over $\mathbb{Q}$ by $\pi$ and the primitive half-integer value
$\Gamma(1 / 2)$ has transcendence degree at most $1$ over $\mathbb{Q}$ (since $\Gamma(1/2)^2 = \pi$
by Euler's reflection formula), witnessing the sharpness of the hypothesis $2 < q$ against the
unrounded quantity $1 + \varphi(2) / 2 = 3 / 2$. -/
theorem trdeg_adjoin_pi_gamma_half_le_one :
    Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ({(Real.pi : ℂ)} ∪
          {w : ℂ | ∃ a : ℕ, 1 ≤ a ∧ a < 2 ∧ Nat.Coprime a 2 ∧
            w = Complex.Gamma ((a : ℂ) / (2 : ℂ))})) ≤ 1 := by
  let L := IntermediateField.adjoin ℚ (Set.range ![(Real.pi : ℂ)])
  have hpiL : (Real.pi : ℂ) ∈ L := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
  have hle : IntermediateField.adjoin ℚ
      ({(Real.pi : ℂ)} ∪
        {w : ℂ | ∃ a : ℕ, 1 ≤ a ∧ a < 2 ∧ Nat.Coprime a 2 ∧
          w = Complex.Gamma ((a : ℂ) / (2 : ℂ))}) ≤
      (algebraicClosure L ℂ).restrictScalars ℚ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro w (hw | ⟨a, ha1, ha2, _, rfl⟩)
    · rw [Set.mem_singleton_iff.mp hw]
      exact mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap (⟨(Real.pi : ℂ), hpiL⟩ : L))
    · obtain rfl : a = 1 := by omega
      refine mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow (by decide : 0 < 2) ?_)
      have hrefl := Complex.Gamma_mul_Gamma_one_sub ((1 : ℂ) / (2 : ℂ))
      have hsub : (1 : ℂ) - (1 : ℂ) / (2 : ℂ) = (1 : ℂ) / (2 : ℂ) := by norm_num
      have hsin : Complex.sin ((Real.pi : ℂ) * ((1 : ℂ) / (2 : ℂ))) = 1 := by
        have : (Real.pi : ℂ) * ((1 : ℂ) / (2 : ℂ)) = ((Real.pi / 2 : ℝ) : ℂ) := by
          push_cast; ring
        rw [this, ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
      rw [hsub, hsin, div_one, ← sq] at hrefl
      push_cast
      rw [hrefl]
      exact isAlgebraic_algebraMap (⟨(Real.pi : ℂ), hpiL⟩ : L)
  exact (trdeg_le_of_le_algebraicClosure hle).trans
    (by simpa using trdeg_adjoin_range_le ![(Real.pi : ℂ)])

/-- Under `PaperLib.Complex.LangRohrlichConjecture`, the field
$\mathbb{Q}(\pi, \Gamma(1/5), \Gamma(2/5), \Gamma(3/5), \Gamma(4/5))$ has transcendence degree at
least $3$ over $\mathbb{Q}$. -/
theorem three_le_trdeg_gamma_fifths_of_langRohrlich (h : LangRohrlichConjecture) :
    (3 : Cardinal) ≤
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          {(Real.pi : ℂ), Complex.Gamma (1 / 5), Complex.Gamma (2 / 5),
            Complex.Gamma (3 / 5), Complex.Gamma (4 / 5)}) := by
  have h5 := h 5 (by decide)
  rw [one_add_totient_div_two_small.2.2] at h5
  have hadj : IntermediateField.adjoin ℚ
      ({(Real.pi : ℂ)} ∪
        {w : ℂ | ∃ a : ℕ, 1 ≤ a ∧ a < 5 ∧ Nat.Coprime a 5 ∧
          w = Complex.Gamma ((a : ℂ) / ((5 : ℕ) : ℂ))}) ≤
      IntermediateField.adjoin ℚ
        {(Real.pi : ℂ), Complex.Gamma (1 / 5), Complex.Gamma (2 / 5),
          Complex.Gamma (3 / 5), Complex.Gamma (4 / 5)} := by
    rw [IntermediateField.adjoin_le_iff]
    rintro w (hw | ⟨a, ha1, ha5, _, rfl⟩)
    · exact IntermediateField.subset_adjoin ℚ _ (by rw [Set.mem_singleton_iff.mp hw]; simp)
    · exact IntermediateField.subset_adjoin ℚ _ (by interval_cases a <;> norm_num)
  exact (by exact_mod_cast h5 : (3 : Cardinal) ≤ _).trans
    (trdeg_le_of_injective (IntermediateField.inclusion hadj)
      (IntermediateField.inclusion hadj).injective)

/-- Under `PaperLib.Complex.LangRohrlichConjecture`, for every integer $q > 2$ there exists at
least one integer $1 \le a < q$ coprime to $q$ for which $\Gamma(a / q)$ is transcendental over
$\mathbb{Q}$. -/
theorem exists_transcendental_gamma_div_of_langRohrlich (h : LangRohrlichConjecture)
    {q : ℕ} (hq : 2 < q) :
    ∃ a : ℕ, 1 ≤ a ∧ a < q ∧ Nat.Coprime a q ∧
      Transcendental ℚ (Complex.Gamma ((a : ℂ) / (q : ℂ))) := by
  by_contra hnone
  push Not at hnone
  let L := IntermediateField.adjoin ℚ (Set.range ![(Real.pi : ℂ)])
  have hpiL : (Real.pi : ℂ) ∈ L := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
  have hle : IntermediateField.adjoin ℚ
      ({(Real.pi : ℂ)} ∪
        {w : ℂ | ∃ a : ℕ, 1 ≤ a ∧ a < q ∧ Nat.Coprime a q ∧
          w = Complex.Gamma ((a : ℂ) / (q : ℂ))}) ≤
      (algebraicClosure L ℂ).restrictScalars ℚ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro w (hw | ⟨a, ha1, haq, hcop, rfl⟩)
    · rw [Set.mem_singleton_iff.mp hw]
      exact mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap (⟨(Real.pi : ℂ), hpiL⟩ : L))
    · have halg : IsAlgebraic ℚ (Complex.Gamma ((a : ℂ) / (q : ℂ))) := by
        simpa [Transcendental] using hnone a ha1 haq hcop
      exact mem_algebraicClosure_iff.mpr (halg.tower_top L)
  have h2 : (2 : Cardinal) ≤ ((1 + Nat.totient q / 2 : ℕ) : Cardinal) := by
    exact_mod_cast two_le_one_add_totient_div_two hq
  have h2_le_1 : (2 : Cardinal) ≤ 1 :=
    (h2.trans (h q hq)).trans
      ((trdeg_le_of_le_algebraicClosure hle).trans
        (by simpa using trdeg_adjoin_range_le ![(Real.pi : ℂ)]))
  norm_cast at h2_le_1

/-- Under `PaperLib.Complex.LangRohrlichConjecture`, at least one of $\Gamma(1/5), \Gamma(2/5),
\Gamma(3/5), \Gamma(4/5)$ is transcendental over $\mathbb{Q}$. -/
theorem exists_transcendental_gamma_fifth_of_langRohrlich (h : LangRohrlichConjecture) :
    ∃ a ∈ ({1, 2, 3, 4} : Finset ℕ), Transcendental ℚ (Complex.Gamma ((a : ℂ) / 5)) := by
  obtain ⟨a, ha1, ha5, _, htr⟩ :=
    exists_transcendental_gamma_div_of_langRohrlich h (by decide : 2 < 5)
  exact ⟨a, by interval_cases a <;> decide, by simpa using htr⟩

/-- Under `PaperLib.Complex.LangRohrlichConjecture`, $\Gamma(1 / 5)$ itself is transcendental over
$\mathbb{Q}$, since Euler's reflection formula expresses $\Gamma(4 / 5)$ and $\Gamma(3 / 5)$
algebraically over $\mathbb{Q}(\pi, \Gamma(1 / 5), \Gamma(2 / 5))$. -/
theorem transcendental_gamma_one_fifth_of_langRohrlich (h : LangRohrlichConjecture) :
    Transcendental ℚ (Complex.Gamma (1 / 5)) := by
  intro halg1
  let L := IntermediateField.adjoin ℚ (Set.range ![(Real.pi : ℂ), Complex.Gamma (2 / 5)])
  have hpi : (Real.pi : ℂ) ∈ algebraicClosure L ℂ := mem_algebraicClosure_iff.mpr
    (isAlgebraic_algebraMap (⟨(Real.pi : ℂ), IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩⟩ : L))
  have hG2 : Complex.Gamma (2 / 5) ∈ algebraicClosure L ℂ := mem_algebraicClosure_iff.mpr
    (isAlgebraic_algebraMap (⟨Complex.Gamma (2 / 5),
      IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩⟩ : L))
  have hG1 : Complex.Gamma (1 / 5) ∈ algebraicClosure L ℂ :=
    mem_algebraicClosure_iff.mpr (halg1.tower_top L)
  have hrefl_mem : ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      Complex.Gamma ((k : ℂ) / 5) ∈ algebraicClosure L ℂ →
      Complex.Gamma (1 - (k : ℂ) / 5) ∈ algebraicClosure L ℂ := by
    intro k _ _ hGk
    have hGk_ne : Complex.Gamma ((k : ℂ) / 5) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos <| by
      have : ((k : ℂ) / 5).re = (k : ℝ) / 5 := by simp
      rw [this]; positivity
    have hsin_mem : Complex.sin ((Real.pi : ℂ) * ((k : ℂ) / 5)) ∈ algebraicClosure L ℂ :=
      sin_nat_mul_pi_div_five_mem_algebraicClosure L k
    have hmul := Complex.Gamma_mul_Gamma_one_sub ((k : ℂ) / 5)
    have hval : Complex.Gamma (1 - (k : ℂ) / 5) =
        ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * ((k : ℂ) / 5))) /
          Complex.Gamma ((k : ℂ) / 5) := eq_div_of_mul_eq hGk_ne (by linear_combination hmul)
    rw [hval]
    exact (algebraicClosure L ℂ).div_mem ((algebraicClosure L ℂ).div_mem hpi hsin_mem) hGk
  have hG4 : Complex.Gamma (4 / 5) ∈ algebraicClosure L ℂ := by
    rw [show (4 / 5 : ℂ) = 1 - ((1 : ℕ) : ℂ) / 5 by norm_num]
    exact hrefl_mem 1 le_rfl (by decide) (by simpa using hG1)
  have hG3 : Complex.Gamma (3 / 5) ∈ algebraicClosure L ℂ := by
    rw [show (3 / 5 : ℂ) = 1 - ((2 : ℕ) : ℂ) / 5 by norm_num]
    exact hrefl_mem 2 (by decide) le_rfl (by simpa using hG2)
  have hle : IntermediateField.adjoin ℚ
      {(Real.pi : ℂ), Complex.Gamma (1 / 5), Complex.Gamma (2 / 5),
        Complex.Gamma (3 / 5), Complex.Gamma (4 / 5)} ≤
      (algebraicClosure L ℂ).restrictScalars ℚ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro w (rfl | rfl | rfl | rfl | rfl)
    exacts [hpi, hG1, hG2, hG3, hG4]
  have h3_le_2 : (3 : Cardinal) ≤ 2 :=
    (three_le_trdeg_gamma_fifths_of_langRohrlich h).trans
      ((trdeg_le_of_le_algebraicClosure hle).trans
        (by simpa using trdeg_adjoin_range_le ![(Real.pi : ℂ), Complex.Gamma (2 / 5)]))
  norm_cast at h3_le_2

end PaperLib.Complex
