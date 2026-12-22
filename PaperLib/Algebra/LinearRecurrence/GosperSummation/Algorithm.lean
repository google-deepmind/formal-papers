module

public import PaperLib.Algebra.LinearRecurrence.GosperSummation.Decomposition
public import Mathlib.Algebra.Field.ZMod

/-!
# Gosper's Indefinite Hypergeometric Summation Algorithm

This module completes the theory of Gosper's indefinite hypergeometric summation algorithm over
fields, establishing Gosper's Polynomiality Theorem, the bidirectional Decision Theorem reducing
existence of hypergeometric antidifferences to polynomial solutions of the Gosper equation, and
explicit positive, negative, and characteristic-sharpness witnesses.

1. **Gosper equations** (`PaperLib.RatFunc.IsGosperEquationSolution`,
   `PaperLib.Polynomial.IsGosperPolySolution`): rational and polynomial forms of the auxiliary
   linear difference equation `q(X + 1) * f(X) - r(X) * f(X - 1) = p(X)`, together with their
   unfolding API and the embedding bridge `PaperLib.Polynomial.IsGosperPolySolution.ratFunc`.
2. **Gosper's Polynomiality Theorem** (`PaperLib.RatFunc.isPolynomial_of_gosperEquation`): over a
   characteristic-zero field, if `q` and `r` are shift-coprime, any rational function solution
   `f : K(X)` of the Gosper equation is necessarily a polynomial.
3. **Gosper Decision Theorem**:
   - **Sufficiency** (`PaperLib.Seq.antidifference_eq_of_gosperPoly`,
     `PaperLib.Seq.exists_hypergeometric_antidifference_of_gosperPoly`): any polynomial solution
     `fPoly` yields an explicit hypergeometric antidifference
     `s n = (q(n + 1) * fPoly(n) / p(n)) * t n`.
   - **Necessity** (`PaperLib.Seq.exists_gosperPoly_of_hypergeometric_antidifference`,
     `PaperLib.Seq.exists_gosperPoly_of_isHypergeometric`): any hypergeometric antidifference
     produces a rational solution of the Gosper equation and hence a polynomial solution.
   - **Equivalence** (`PaperLib.Seq.exists_hypergeometric_antidifference_iff_exists_gosperPoly`):
     existence of a hypergeometric antidifference is equivalent to existence of a polynomial
     solution of the Gosper equation.
4. **Witnesses and sharpness**:
   - Positive witness (`PaperLib.Seq.exists_hypergeometric_antidifference_id`): `n ↦ (n : ℚ)` has a
     hypergeometric antidifference.
   - Negative witness (`PaperLib.Seq.not_exists_hypergeometric_antidifference_inv_nat`): over any
     characteristic-zero field `K`, `n ↦ (n : K)⁻¹` admits no hypergeometric antidifference.
   - Characteristic-zero sharpness (`PaperLib.RatFunc.not_isPolynomial_gosperEquation_zmod_two`):
     over `ZMod 2`, `(X ^ 2 - X)⁻¹` solves a shift-coprime Gosper equation without being a
     polynomial.

## Main definitions

* `PaperLib.RatFunc.IsGosperEquationSolution`: rational-function solution predicate for the Gosper
  difference equation `q(X + 1) * f(X) - r(X) * f(X - 1) = p(X)`.
* `PaperLib.Polynomial.IsGosperPolySolution`: polynomial solution predicate for the Gosper
  difference equation.

## Main results

* `PaperLib.RatFunc.isPolynomial_of_gosperEquation`: Gosper's Polynomiality Theorem over
  characteristic-zero fields.
* `PaperLib.Seq.antidifference_eq_of_gosperPoly`,
  `PaperLib.Seq.exists_hypergeometric_antidifference_of_gosperPoly`: sufficiency of polynomial
  Gosper solutions and explicit antidifference formula.
* `PaperLib.Seq.exists_gosperPoly_of_hypergeometric_antidifference`,
  `PaperLib.Seq.exists_gosperPoly_of_isHypergeometric`: necessity of polynomial Gosper solutions.
* `PaperLib.Seq.exists_hypergeometric_antidifference_iff_exists_gosperPoly`: bidirectional Gosper
  Decision Theorem.
* `PaperLib.Seq.not_exists_hypergeometric_antidifference_inv_nat`,
  `PaperLib.RatFunc.not_isPolynomial_gosperEquation_zmod_two`: harmonic obstruction and positive-
  characteristic sharpness counterexample.

## References

* R. W. Gosper, *Decision procedure for indefinite hypergeometric summation*, Proceedings of the
  National Academy of Sciences 75 (1978), 40--42, `doi:10.1073/pnas.75.1.40`.
* P. Paule, *Greatest Factorial Factorization and Symbolic Summation*, Journal of Symbolic
  Computation 20 (1995), 235--268, `doi:10.1006/jsco.1995.1049`.
* M. Kauers and P. Paule, *The Concrete Tetrahedron*, Springer, Wien, 2011,
  `doi:10.1007/978-3-7091-0445-3`.
* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, Cambridge University Press, 2013,
  `doi:10.1017/cbo9781139856065`.
* Hossein Teimoori Faal, *On Gosper-Karaji algebraic Identities*, arXiv:2212.10979 (2022)
  (source licensed under CC BY 4.0).

## Tags

Gosper algorithm, hypergeometric summation, polynomiality theorem, difference equation,
antidifference
-/

public section

open scoped Polynomial RatFunc

/-! ### 1. Gosper equation predicates and embedding bridge -/

section EquationPredicates

variable {K : Type*} [Field K]

namespace PaperLib.RatFunc

open _root_.RatFunc

/-- A rational function `f : K(X)` solves the *Gosper equation* associated to `(p, q, r)` if
`q(X + 1) * f(X) - r(X) * f(X - 1) = p(X)` in `K(X)`. -/
@[expose] def IsGosperEquationSolution (p q r : K[X]) (f : K⟮X⟯) : Prop :=
  algebraMap K[X] K⟮X⟯ (q.comp (Polynomial.X + 1)) * f -
    algebraMap K[X] K⟮X⟯ r * (TauCeti.RatFunc.translationAut (-1 : K) f) =
      algebraMap K[X] K⟮X⟯ p

/-- Definitional formula for `PaperLib.RatFunc.IsGosperEquationSolution`. -/
theorem isGosperEquationSolution_def (p q r : K[X]) (f : K⟮X⟯) :
    IsGosperEquationSolution p q r f =
      (algebraMap K[X] K⟮X⟯ (q.comp (Polynomial.X + 1)) * f -
        algebraMap K[X] K⟮X⟯ r * (TauCeti.RatFunc.translationAut (-1 : K) f) =
          algebraMap K[X] K⟮X⟯ p) :=
  rfl

/-- Equivalence characterization of `PaperLib.RatFunc.IsGosperEquationSolution`. -/
@[simp, grind =]
theorem isGosperEquationSolution_iff (p q r : K[X]) (f : K⟮X⟯) :
    IsGosperEquationSolution p q r f ↔
      algebraMap K[X] K⟮X⟯ (q.comp (Polynomial.X + 1)) * f -
        algebraMap K[X] K⟮X⟯ r * (TauCeti.RatFunc.translationAut (-1 : K) f) =
          algebraMap K[X] K⟮X⟯ p :=
  Iff.rfl

end PaperLib.RatFunc

namespace PaperLib.Polynomial

open _root_.Polynomial

/-- A polynomial `f : K[X]` solves the *polynomial Gosper equation* associated to `(p, q, r)` if
`q(X + 1) * f(X) - r(X) * f(X - 1) = p(X)` in `K[X]`. -/
@[expose] def IsGosperPolySolution (p q r f : K[X]) : Prop :=
  q.comp (X + 1) * f - r * f.comp (X - 1) = p

/-- Definitional formula for `PaperLib.Polynomial.IsGosperPolySolution`. -/
theorem isGosperPolySolution_def (p q r f : K[X]) :
    IsGosperPolySolution p q r f = (q.comp (X + 1) * f - r * f.comp (X - 1) = p) :=
  rfl

/-- Equivalence characterization of `PaperLib.Polynomial.IsGosperPolySolution`. -/
@[simp, grind =]
theorem isGosperPolySolution_iff (p q r f : K[X]) :
    IsGosperPolySolution p q r f ↔ q.comp (X + 1) * f - r * f.comp (X - 1) = p :=
  Iff.rfl

/-- Equivalence between polynomial solutions and embedded rational-function solutions of the
Gosper equation. -/
theorem isGosperPolySolution_iff_ratFunc (p q r f : K[X]) :
    IsGosperPolySolution p q r f ↔
      RatFunc.IsGosperEquationSolution p q r (algebraMap K[X] K⟮X⟯ f) := by
  rw [isGosperPolySolution_iff, RatFunc.isGosperEquationSolution_iff,
    RatFunc.translationAut_algebraMap]
  have hshift : f.comp (X + C (-1 : K)) = f.comp (X - 1) := by
    simp [sub_eq_add_neg]
  rw [hshift, ← map_mul, ← map_mul, ← map_sub, (RatFunc.algebraMap_injective K).eq_iff]

/-- Every polynomial solution of the Gosper equation embeds into `K(X)` as a rational-function
solution. -/
theorem IsGosperPolySolution.ratFunc {p q r f : K[X]} (h : IsGosperPolySolution p q r f) :
    RatFunc.IsGosperEquationSolution p q r (algebraMap K[X] K⟮X⟯ f) :=
  (isGosperPolySolution_iff_ratFunc p q r f).mp h

end PaperLib.Polynomial

end EquationPredicates

/-! ### 2. Gosper's Polynomiality Theorem -/

namespace PaperLib.RatFunc

open _root_.RatFunc

private lemma irreducible_comp_X_add_C {K : Type*} [Field K] {u : K[X]} (hu : Irreducible u)
    (c : K) :
    Irreducible (u.comp (Polynomial.X + Polynomial.C c)) := by
  have hmul : Irreducible (Polynomial.algEquivAevalXAddC c u) :=
    (MulEquiv.irreducible_iff (Polynomial.algEquivAevalXAddC c).toMulEquiv).mpr hu
  simpa [Polynomial.algEquivAevalXAddC_apply, ← Polynomial.comp_eq_aeval] using hmul

private lemma comp_X_add_C_ne_zero {K : Type*} [Field K] {p : K[X]} (hp : p ≠ 0) (c : K) :
    p.comp (Polynomial.X + Polynomial.C c) ≠ 0 := by
  have hneq := ((Polynomial.algEquivAevalXAddC c).injective.ne_iff' (map_zero _)).mpr hp
  simpa [Polynomial.algEquivAevalXAddC_apply, ← Polynomial.comp_eq_aeval] using hneq

private lemma dvd_left_of_irreducible_dvd_mul_coprime {K : Type*} [Field K]
    {a u v x y : K[X]} (ha : Irreducible a) (hav : a ∣ v) (hcop : IsCoprime u v)
    (hnot : ¬ a ∣ y) (hdvd : v ∣ x * u * y) :
    a ∣ x := by
  have hprime : Prime a := UniqueFactorizationMonoid.irreducible_iff_prime.mp ha
  rcases hprime.dvd_or_dvd (hav.trans hdvd) with hxu | hy
  · rcases hprime.dvd_or_dvd hxu with hx | hu
    · exact hx
    · exact absurd (hcop.isUnit_of_dvd' hu hav) ha.not_isUnit
  · exact absurd hy hnot

/-- **Gosper's Polynomiality Theorem**: over a characteristic-zero field `K`, if `q` and `r` are
shift-coprime, then every rational-function solution `f : K(X)` of the Gosper equation is a
polynomial `algebraMap K[X] K(X) fPoly` solving the polynomial Gosper equation. -/
theorem isPolynomial_of_gosperEquation {K : Type*} [Field K] [CharZero K] {p q r : K[X]}
    (hqr : Polynomial.IsShiftCoprime q r) {f : K⟮X⟯}
    (hf : IsGosperEquationSolution p q r f) :
    ∃ fPoly : K[X],
      f = algebraMap K[X] K⟮X⟯ fPoly ∧ Polynomial.IsGosperPolySolution p q r fPoly := by
  let u : K[X] := f.num
  let v : K[X] := f.denom
  have hv_monic : v.Monic := f.monic_denom
  have hv_ne : v ≠ 0 := f.denom_ne_zero
  have hcop : IsCoprime u v := f.isCoprime_num_denom
  by_cases hv_deg : v.natDegree = 0
  · have hv1 : v = 1 := Polynomial.eq_one_of_monic_natDegree_zero hv_monic hv_deg
    have hf_eq : f = algebraMap K[X] K⟮X⟯ u := by
      rw [← f.num_div_denom, show f.denom = 1 from hv1, map_one, div_one]
    refine ⟨u, hf_eq, ?_⟩
    exact (Polynomial.isGosperPolySolution_iff_ratFunc p q r u).mpr (hf_eq ▸ hf)
  · exfalso
    have hv_pos : 0 < v.natDegree := Nat.pos_of_ne_zero hv_deg
    obtain ⟨g, hg_irr, hg_dvd⟩ := Polynomial.exists_irreducible_of_natDegree_pos hv_pos
    obtain ⟨k₀, ha₀_dvd, ha₀_max⟩ := Polynomial.exists_max_nat_shift_dvd hg_irr hv_ne hg_dvd
    let a₀ : K[X] := g.comp (Polynomial.X + Polynomial.C (k₀ : K))
    have ha₀_irr : Irreducible a₀ := irreducible_comp_X_add_C hg_irr (k₀ : K)
    have ha₀_not_shift : ¬ a₀.comp (Polynomial.X + 1) ∣ v := by
      have hshift : a₀.comp (Polynomial.X + 1) =
          g.comp (Polynomial.X + Polynomial.C ((k₀ + 1 : ℕ) : K)) := by
        dsimp only [a₀]
        rw [Polynomial.comp_assoc]
        congr 1
        simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, Nat.cast_add,
          Nat.cast_one, map_add, map_one]
        ring
      rw [hshift]
      exact ha₀_max (k₀ + 1) (Nat.lt_succ_self k₀)
    have ha₀_not_vprev : ¬ a₀ ∣ v.comp (Polynomial.X - 1) := by
      rw [← Polynomial.C_1, Polynomial.dvd_comp_X_sub_C_iff, Polynomial.C_1]
      exact ha₀_not_shift
    obtain ⟨N, hb₀_dvd, hb₀_max⟩ := Polynomial.exists_max_nat_sub_shift_dvd ha₀_irr hv_ne ha₀_dvd
    let b₀ : K[X] := a₀.comp (Polynomial.X - Polynomial.C (N : K))
    have hb₀_irr : Irreducible b₀ := by
      simpa [b₀, sub_eq_add_neg] using irreducible_comp_X_add_C ha₀_irr (-(N : K))
    have hb₀_not_shift : ¬ b₀.comp (Polynomial.X - 1) ∣ v := by
      have hshift : b₀.comp (Polynomial.X - 1) =
          a₀.comp (Polynomial.X - Polynomial.C ((N + 1 : ℕ) : K)) := by
        dsimp only [b₀]
        rw [Polynomial.comp_assoc]
        congr 1
        simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, Nat.cast_add,
          Nat.cast_one, map_add, map_one]
        ring
      rw [hshift]
      exact hb₀_max (N + 1) (Nat.lt_succ_self N)
    have hb₀_not_vnext : ¬ b₀ ∣ v.comp (Polynomial.X + 1) := by
      rw [← Polynomial.C_1, Polynomial.dvd_comp_X_add_C_iff, Polynomial.C_1]
      exact hb₀_not_shift
    have hv_prev_ne : v.comp (Polynomial.X - 1) ≠ 0 := by
      simpa [sub_eq_add_neg, Polynomial.C_1] using comp_X_add_C_ne_zero hv_ne (-1 : K)
    have hf_tr : TauCeti.RatFunc.translationAut (-1 : K) f =
        algebraMap K[X] K⟮X⟯ (u.comp (Polynomial.X - 1)) /
          algebraMap K[X] K⟮X⟯ (v.comp (Polynomial.X - 1)) := by
      conv_lhs => rw [← f.num_div_denom]
      rw [map_div₀, RatFunc.translationAut_algebraMap, RatFunc.translationAut_algebraMap]
      simp [u, v, sub_eq_add_neg]
    have hclear : q.comp (Polynomial.X + 1) * u * v.comp (Polynomial.X - 1) -
        r * u.comp (Polynomial.X - 1) * v = p * v * v.comp (Polynomial.X - 1) := by
      rw [isGosperEquationSolution_iff] at hf
      have hf' := hf
      rw [hf_tr] at hf'
      conv_lhs at hf' => rw [← f.num_div_denom]
      change algebraMap K[X] K⟮X⟯ (q.comp (Polynomial.X + 1)) *
          (algebraMap K[X] K⟮X⟯ u / algebraMap K[X] K⟮X⟯ v) -
          algebraMap K[X] K⟮X⟯ r * (algebraMap K[X] K⟮X⟯ (u.comp (Polynomial.X - 1)) /
            algebraMap K[X] K⟮X⟯ (v.comp (Polynomial.X - 1))) =
          algebraMap K[X] K⟮X⟯ p at hf'
      have hv_rf : algebraMap K[X] K⟮X⟯ v ≠ 0 := algebraMap_ne_zero hv_ne
      have hvprev_rf : algebraMap K[X] K⟮X⟯ (v.comp (Polynomial.X - 1)) ≠ 0 :=
        algebraMap_ne_zero hv_prev_ne
      refine algebraMap_injective K ?_
      have hmul := congrArg (· * (algebraMap K[X] K⟮X⟯ v *
          algebraMap K[X] K⟮X⟯ (v.comp (Polynomial.X - 1)))) hf'
      simp only [map_sub, map_mul]
      field_simp [hv_rf, hvprev_rf] at hmul
      linear_combination hmul
    have hdvd_a₀_lhs : v ∣ q.comp (Polynomial.X + 1) * u * v.comp (Polynomial.X - 1) := by
      refine ⟨p * v.comp (Polynomial.X - 1) + r * u.comp (Polynomial.X - 1), ?_⟩
      linear_combination hclear
    have ha₀_dvd_qshift : a₀ ∣ q.comp (Polynomial.X + 1) :=
      dvd_left_of_irreducible_dvd_mul_coprime ha₀_irr ha₀_dvd hcop ha₀_not_vprev hdvd_a₀_lhs
    have ha₀_prev_dvd_q : a₀.comp (Polynomial.X - 1) ∣ q := by
      rwa [← Polynomial.C_1, Polynomial.dvd_comp_X_add_C_iff, Polynomial.C_1] at ha₀_dvd_qshift
    have hclear_shift :
        q.comp (Polynomial.X + Polynomial.C 2) * u.comp (Polynomial.X + 1) * v -
          r.comp (Polynomial.X + 1) * u * v.comp (Polynomial.X + 1) =
          p.comp (Polynomial.X + 1) * v.comp (Polynomial.X + 1) * v := by
      have hmap := congrArg (Polynomial.algEquivAevalXAddC (1 : K)) hclear
      have hu_cancel : (u.comp (Polynomial.X - 1)).comp (Polynomial.X + 1) = u := by
        simp [Polynomial.comp_assoc]
      have hv_cancel : (v.comp (Polynomial.X - 1)).comp (Polynomial.X + 1) = v := by
        simp [Polynomial.comp_assoc]
      have hq_shift : (q.comp (Polynomial.X + 1)).comp (Polynomial.X + 1) =
          q.comp (Polynomial.X + Polynomial.C 2) := by
        rw [Polynomial.comp_assoc]
        congr 1
        simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp]
        rw [Polynomial.C_ofNat]
        ring
      simp only [map_sub, map_mul, Polynomial.algEquivAevalXAddC_apply,
        ← Polynomial.comp_eq_aeval, Polynomial.C_1] at hmap
      rwa [hu_cancel, hv_cancel, hq_shift] at hmap
    have hdvd_b₀_lhs : v ∣ r.comp (Polynomial.X + 1) * u * v.comp (Polynomial.X + 1) := by
      refine ⟨q.comp (Polynomial.X + Polynomial.C 2) * u.comp (Polynomial.X + 1) -
          p.comp (Polynomial.X + 1) * v.comp (Polynomial.X + 1), ?_⟩
      linear_combination -hclear_shift
    have hb₀_dvd_rshift : b₀ ∣ r.comp (Polynomial.X + 1) :=
      dvd_left_of_irreducible_dvd_mul_coprime hb₀_irr hb₀_dvd hcop hb₀_not_vnext hdvd_b₀_lhs
    have hb₀_prev_dvd_r : b₀.comp (Polynomial.X - 1) ∣ r := by
      rwa [← Polynomial.C_1, Polynomial.dvd_comp_X_add_C_iff, Polynomial.C_1] at hb₀_dvd_rshift
    have hc₀_irr : Irreducible (a₀.comp (Polynomial.X - 1)) := by
      simpa [sub_eq_add_neg, Polynomial.C_1] using irreducible_comp_X_add_C ha₀_irr (-1 : K)
    have hcb : (a₀.comp (Polynomial.X - 1)).comp (Polynomial.X - Polynomial.C (N : K)) =
        b₀.comp (Polynomial.X - 1) := by
      simp only [b₀, Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.X_comp,
        Polynomial.C_comp, Polynomial.one_comp]
      ring_nf
    exact hqr.not_comp_X_sub_C_dvd hc₀_irr.not_isUnit ha₀_prev_dvd_q N (hcb ▸ hb₀_prev_dvd_r)

end PaperLib.RatFunc

/-! ### 3. Gosper Decision Theorem -/

namespace PaperLib.Seq

section FieldHelpers

variable {K : Type*} [Field K]

private lemma comp_X_add_one_ne_zero {g : K[X]} (hg : g ≠ 0) :
    g.comp (Polynomial.X + 1) ≠ 0 := by
  have hneq := ((Polynomial.algEquivAevalXAddC (1 : K)).injective.ne_iff' (map_zero _)).mpr hg
  simpa [Polynomial.algEquivAevalXAddC_apply, ← Polynomial.comp_eq_aeval, Polynomial.C_1] using
    hneq

private lemma q_ne_zero_of_decomp {z : K⟮X⟯} (hz : z ≠ 0) {p q r : K[X]}
    (hdecomp : RatFunc.IsGosperDecomposition (TauCeti.RatFunc.translationAut (-1 : K) z) p q r) :
    q ≠ 0 := by
  have htrz : TauCeti.RatFunc.translationAut (-1 : K) z ≠ 0 :=
    ((TauCeti.RatFunc.translationAut (-1 : K)).injective.ne_iff' (map_zero _)).mpr hz
  exact hdecomp.ne_zero_iff_q_ne_zero.mp htrz

end FieldHelpers

section DecisionTheorem

variable {K : Type*} [Field K] [CharZero K]

private lemma exists_nat_eval_ne_zero {g : K[X]} (hg : g ≠ 0) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → g.eval (n : K) ≠ 0 := by
  have hfin : {m : ℕ | g.IsRoot (m : K)}.Finite :=
    (Polynomial.finite_setOfPred_isRoot hg).preimage Nat.cast_injective.injOn
  obtain ⟨M, hM⟩ := hfin.bddAbove
  exact ⟨M + 1, fun n hn hr ↦ absurd (hM hr) (Nat.not_le_of_gt (by omega))⟩

private lemma isHypergeometric_poly_div {a b : K[X]} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsHypergeometric (fun n : ℕ ↦ a.eval (n : K) / b.eval (n : K)) := by
  obtain ⟨Na, hNa⟩ := exists_nat_eval_ne_zero ha
  obtain ⟨Nb, hNb⟩ := exists_nat_eval_ne_zero hb
  let N := max Na Nb
  let P : K[X] := a.comp (Polynomial.X + 1) * b
  let Q : K[X] := b.comp (Polynomial.X + 1) * a
  refine ⟨N, algebraMap K[X] K⟮X⟯ P / algebraMap K[X] K⟮X⟯ Q, ?_⟩
  refine hasRationalRatioFrom_of_rec (fun n hn ↦ ?_) (fun n hn ↦ ?_) (fun n hn ↦ ?_)
  · exact div_ne_zero (hNa n ((le_max_left _ _).trans hn)) (hNb n ((le_max_right _ _).trans hn))
  · have hb1 : b.eval ((n + 1 : ℕ) : K) ≠ 0 :=
      hNb (n + 1) ((le_max_right _ _).trans (hn.trans (Nat.le_succ n)))
    have ha0 : a.eval (n : K) ≠ 0 := hNa n ((le_max_left _ _).trans hn)
    simpa [Q, Polynomial.eval_mul, Polynomial.eval_comp, Nat.cast_add, Nat.cast_one] using
      mul_ne_zero hb1 ha0
  · have ha0 : a.eval (n : K) ≠ 0 := hNa n ((le_max_left _ _).trans hn)
    have hb0 : b.eval (n : K) ≠ 0 := hNb n ((le_max_right _ _).trans hn)
    have hb1 : b.eval ((n + 1 : ℕ) : K) ≠ 0 :=
      hNb (n + 1) ((le_max_right _ _).trans (hn.trans (Nat.le_succ n)))
    simp only [P, Q, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, Nat.cast_add, Nat.cast_one]
    rw [Nat.cast_add, Nat.cast_one] at hb1
    field_simp [ha0, hb0, hb1]

/-- **Explicit antidifference formula for Gosper's Decision Theorem (Sufficiency)**: given a
rational-ratio certificate `ht` for `t`, a Gosper decomposition `(p, q, r)` of `z(X - 1)`, and a
polynomial solution `fPoly` of the Gosper equation, the sequence
`s n = (q(n + 1) * fPoly(n) / p(n)) * t n` is hypergeometric and satisfies `s n - s (n - 1) = t n`
at all `n ≥ k₀ + 1` where `p(n)`, `p(n - 1)`, and `q(n)` are nonzero. -/
theorem antidifference_eq_of_gosperPoly {t : ℕ → K} {k₀ : ℕ} {z : K⟮X⟯}
    (ht : HasRationalRatioFrom t k₀ z) {p q r fPoly : K[X]}
    (hdecomp : RatFunc.IsGosperDecomposition (TauCeti.RatFunc.translationAut (-1 : K) z) p q r)
    (hsol : Polynomial.IsGosperPolySolution p q r fPoly) :
    let s : ℕ → K := fun n ↦ (q.eval ((n : K) + 1) * fPoly.eval (n : K) / p.eval (n : K)) * t n
    IsHypergeometric s ∧
      ∀ n : ℕ, k₀ + 1 ≤ n → p.eval (n : K) ≠ 0 → p.eval ((n - 1 : ℕ) : K) ≠ 0 →
        q.eval (n : K) ≠ 0 → s n - s (n - 1) = t n := by
  intro s
  have hq_ne : q ≠ 0 := q_ne_zero_of_decomp ht.ratio_ne_zero hdecomp
  have hf_ne : fPoly ≠ 0 := by
    intro h0
    have hp0 := (Polynomial.isGosperPolySolution_iff p q r 0).mp (h0 ▸ hsol)
    simp only [mul_zero, Polynomial.zero_comp, sub_self] at hp0
    exact hdecomp.p_ne_zero hp0.symm
  have hu_ne : q.comp (Polynomial.X + 1) * fPoly ≠ 0 :=
    mul_ne_zero (comp_X_add_one_ne_zero hq_ne) hf_ne
  refine ⟨?_, fun n hn hpn hpprev hqn ↦ ?_⟩
  · have hrat := (isHypergeometric_poly_div hu_ne hdecomp.p_ne_zero).mul ht.isHypergeometric
    simpa [s, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one] using hrat
  · have hcast_prev : ((n - 1 : ℕ) : K) = (n : K) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hm : k₀ ≤ n - 1 := by omega
    have ht_prev_ne : t (n - 1) ≠ 0 := ht.ne_zero_of_le hm
    have hden_ne : z.denom.eval ((n - 1 : ℕ) : K) ≠ 0 := ht.denom_eval_ne_zero hm
    have htr_z : TauCeti.RatFunc.translationAut (-1 : K) z =
        algebraMap K[X] K⟮X⟯ (z.num.comp (Polynomial.X - 1)) /
          algebraMap K[X] K⟮X⟯ (z.denom.comp (Polynomial.X - 1)) := by
      conv_lhs => rw [← z.num_div_denom]
      rw [map_div₀, RatFunc.translationAut_algebraMap, RatFunc.translationAut_algebraMap]
      simp [sub_eq_add_neg]
    have hden_comp_ne : z.denom.comp (Polynomial.X - 1) ≠ 0 := by
      intro h0
      have hev := congrArg (Polynomial.eval (n : K)) h0
      simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_one, ← hcast_prev, Polynomial.eval_zero] at hev
      exact hden_ne hev
    have hcross : z.num.comp (Polynomial.X - 1) * (p.comp (Polynomial.X - 1) * r) =
        (p * q) * z.denom.comp (Polynomial.X - 1) := by
      have hmul := hdecomp.mul_eq
      rw [htr_z] at hmul
      refine RatFunc.algebraMap_injective K ?_
      have hden_rf : algebraMap K[X] K⟮X⟯ (z.denom.comp (Polynomial.X - 1)) ≠ 0 :=
        RatFunc.algebraMap_ne_zero hden_comp_ne
      simp only [map_mul]
      have hmul' := congrArg (· * algebraMap K[X] K⟮X⟯ (z.denom.comp (Polynomial.X - 1))) hmul
      field_simp [hden_rf] at hmul'
      simp only [map_mul] at hmul'
      linear_combination hmul'
    have hcross_eval : z.num.eval ((n - 1 : ℕ) : K) * (p.eval ((n - 1 : ℕ) : K) * r.eval (n : K)) =
        (p.eval (n : K) * q.eval (n : K)) * z.denom.eval ((n - 1 : ℕ) : K) := by
      have hev := congrArg (Polynomial.eval (n : K)) hcross
      simpa [Polynomial.eval_mul, Polynomial.eval_comp, hcast_prev] using hev
    have hratio := ht.num_denom_eq hm
    rw [show (n - 1) + 1 = n by omega] at hratio
    have htn_rel : t n * z.denom.eval ((n - 1 : ℕ) : K) =
        z.num.eval ((n - 1 : ℕ) : K) * t (n - 1) := by
      have h := (div_eq_div_iff ht_prev_ne hden_ne).mp hratio
      linear_combination h
    have hrec_t : p.eval ((n - 1 : ℕ) : K) * r.eval (n : K) * t n =
        p.eval (n : K) * q.eval (n : K) * t (n - 1) := by
      refine mul_right_cancel₀ hden_ne ?_
      calc p.eval ((n - 1 : ℕ) : K) * r.eval (n : K) * t n * z.denom.eval ((n - 1 : ℕ) : K)
          = (p.eval ((n - 1 : ℕ) : K) * r.eval (n : K)) *
              (t n * z.denom.eval ((n - 1 : ℕ) : K)) := by ring
        _ = (p.eval ((n - 1 : ℕ) : K) * r.eval (n : K)) *
              (z.num.eval ((n - 1 : ℕ) : K) * t (n - 1)) := by rw [htn_rel]
        _ = (z.num.eval ((n - 1 : ℕ) : K) * (p.eval ((n - 1 : ℕ) : K) * r.eval (n : K))) *
              t (n - 1) := by ring
        _ = ((p.eval (n : K) * q.eval (n : K)) * z.denom.eval ((n - 1 : ℕ) : K)) *
              t (n - 1) := by rw [hcross_eval]
        _ = p.eval (n : K) * q.eval (n : K) * t (n - 1) * z.denom.eval ((n - 1 : ℕ) : K) := by ring
    have hsol_eval : q.eval ((n : K) + 1) * fPoly.eval (n : K) -
        r.eval (n : K) * fPoly.eval ((n - 1 : ℕ) : K) = p.eval (n : K) := by
      have hev := congrArg (Polynomial.eval (n : K))
        ((Polynomial.isGosperPolySolution_iff p q r fPoly).mp hsol)
      simpa [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_comp, hcast_prev] using hev
    have ht_prev_eq : t (n - 1) =
        ((p.eval ((n - 1 : ℕ) : K) * r.eval (n : K)) / (p.eval (n : K) * q.eval (n : K))) *
          t n := by
      rw [eq_comm, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hpn hqn)]
      linear_combination hrec_t
    have hprev_eq : s (n - 1) =
        (r.eval (n : K) * fPoly.eval ((n - 1 : ℕ) : K) / p.eval (n : K)) * t n := by
      have hs_prev : s (n - 1) =
          (q.eval (n : K) * fPoly.eval ((n - 1 : ℕ) : K) / p.eval ((n - 1 : ℕ) : K)) *
            t (n - 1) := by
        simp [s, hcast_prev]
      rw [hs_prev, ht_prev_eq]
      field_simp [hpprev, hpn, hqn]
    rw [hprev_eq]
    dsimp only [s]
    field_simp [hpn]
    linear_combination t n * hsol_eval

/-- **Gosper Decision Theorem (Sufficiency)**: if the polynomial Gosper equation associated to a
Gosper decomposition of `z(X - 1)` has a polynomial solution, then `t` has a hypergeometric
antidifference. -/
theorem exists_hypergeometric_antidifference_of_gosperPoly {t : ℕ → K} {k₀ : ℕ} {z : K⟮X⟯}
    (ht : HasRationalRatioFrom t k₀ z) {p q r fPoly : K[X]}
    (hdecomp : RatFunc.IsGosperDecomposition (TauCeti.RatFunc.translationAut (-1 : K) z) p q r)
    (hsol : Polynomial.IsGosperPolySolution p q r fPoly) :
    ∃ s : ℕ → K, IsHypergeometric s ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → s n - s (n - 1) = t n := by
  obtain ⟨hs, hdiff⟩ := antidifference_eq_of_gosperPoly ht hdecomp hsol
  obtain ⟨Np, hNp⟩ := exists_nat_eval_ne_zero hdecomp.p_ne_zero
  obtain ⟨Nq, hNq⟩ := exists_nat_eval_ne_zero (q_ne_zero_of_decomp ht.ratio_ne_zero hdecomp)
  refine ⟨_, hs, max (k₀ + 1) (max (Np + 1) Nq), fun n hn ↦ hdiff n ?_ ?_ ?_ ?_⟩
  · exact (le_max_left _ _).trans hn
  · have hNp1 : Np + 1 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    exact hNp n (Nat.le_of_succ_le hNp1)
  · have hNp1 : Np + 1 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    exact hNp (n - 1) (by omega)
  · exact hNq n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))

/-- **Gosper Decision Theorem (Necessity, for any given Gosper decomposition)**: if `t` has a
hypergeometric antidifference `s`, then the polynomial Gosper equation associated to any Gosper
decomposition `(p, q, r)` of `z(X - 1)` has a polynomial solution `fPoly`. -/
theorem exists_gosperPoly_of_hypergeometric_antidifference {t s : ℕ → K} {k₀ : ℕ} {z : K⟮X⟯}
    (ht : HasRationalRatioFrom t k₀ z) (hs : IsHypergeometric s)
    (hdiff : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → s n - s (n - 1) = t n) {p q r : K[X]}
    (hdecomp : RatFunc.IsGosperDecomposition (TauCeti.RatFunc.translationAut (-1 : K) z) p q r) :
    ∃ fPoly : K[X], Polynomial.IsGosperPolySolution p q r fPoly := by
  obtain ⟨k₁, w, hw⟩ := hs
  obtain ⟨N, hN⟩ := hdiff
  have hne : ∀ n : ℕ, max k₀ N ≤ n → s n ≠ s (n - 1) := by
    intro n hn heq
    have h0 : s n - s (n - 1) = 0 := sub_eq_zero.mpr heq
    rw [hN n ((le_max_right _ _).trans hn)] at h0
    exact ht.ne_zero_of_le ((le_max_left _ _).trans hn) h0
  have hdiff_ratio := hw.diff_sub_prev hne
  have ht_diff_ratio : HasRationalRatioFrom (fun n ↦ s n - s (n - 1)) (max k₀ N) z :=
    (ht.mono (le_max_left k₀ N)).congr_from fun n hn ↦
      (hN n ((le_max_right k₀ N).trans hn)).symm
  let wPrev : K⟮X⟯ := TauCeti.RatFunc.translationAut (-1 : K) w
  have hz_eq : z = wPrev * (w - 1) / (wPrev - 1) := ht_diff_ratio.unique hdiff_ratio
  have hz_ne : z ≠ 0 := ht.ratio_ne_zero
  have hwPrev_sub_ne : wPrev - 1 ≠ 0 := by
    intro h0
    apply hz_ne
    rw [hz_eq, h0, div_zero]
  let wPrev₂ : K⟮X⟯ := TauCeti.RatFunc.translationAut (-1 : K) wPrev
  have hwPrev₂_ne : wPrev₂ ≠ 0 := by
    have hw_ne : w ≠ 0 := hw.ratio_ne_zero
    have hwPrev_ne : wPrev ≠ 0 :=
      ((TauCeti.RatFunc.translationAut (-1 : K)).injective.ne_iff' (map_zero _)).mpr hw_ne
    exact ((TauCeti.RatFunc.translationAut (-1 : K)).injective.ne_iff' (map_zero _)).mpr hwPrev_ne
  have hwPrev₂_sub_ne : wPrev₂ - 1 ≠ 0 := by
    have htr : wPrev₂ - 1 = TauCeti.RatFunc.translationAut (-1 : K) (wPrev - 1) := by
      simp [wPrev₂]
    rw [htr]
    exact
      ((TauCeti.RatFunc.translationAut (-1 : K)).injective.ne_iff' (map_zero _)).mpr hwPrev_sub_ne
  have htrz_eq :
      TauCeti.RatFunc.translationAut (-1 : K) z = wPrev₂ * (wPrev - 1) / (wPrev₂ - 1) := by
    conv_lhs => rw [hz_eq]
    simp [wPrev, wPrev₂]
  let g : K⟮X⟯ := wPrev / (wPrev - 1)
  have hg_eq : g - (TauCeti.RatFunc.translationAut (-1 : K) z)⁻¹ *
      TauCeti.RatFunc.translationAut (-1 : K) g = 1 := by
    have htrg : TauCeti.RatFunc.translationAut (-1 : K) g = wPrev₂ / (wPrev₂ - 1) := by
      simp [g, wPrev₂]
    rw [htrz_eq, htrg]
    dsimp only [g]
    field_simp [hwPrev_sub_ne, hwPrev₂_ne, hwPrev₂_sub_ne]
  have hq_ne : q ≠ 0 := q_ne_zero_of_decomp hz_ne hdecomp
  have hq_rf : algebraMap K[X] K⟮X⟯ q ≠ 0 := RatFunc.algebraMap_ne_zero hq_ne
  have hq_shift_rf : algebraMap K[X] K⟮X⟯ (q.comp (Polynomial.X + 1)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (comp_X_add_one_ne_zero hq_ne)
  have hp_rf : algebraMap K[X] K⟮X⟯ p ≠ 0 := RatFunc.algebraMap_ne_zero hdecomp.p_ne_zero
  let f : K⟮X⟯ := (algebraMap K[X] K⟮X⟯ p / algebraMap K[X] K⟮X⟯ (q.comp (Polynomial.X + 1))) * g
  have hf_sol : RatFunc.IsGosperEquationSolution p q r f := by
    rw [RatFunc.isGosperEquationSolution_iff]
    have htr_f : TauCeti.RatFunc.translationAut (-1 : K) f =
        (algebraMap K[X] K⟮X⟯ (p.comp (Polynomial.X - 1)) / algebraMap K[X] K⟮X⟯ q) *
          TauCeti.RatFunc.translationAut (-1 : K) g := by
      have hq_back : (q.comp (Polynomial.X + 1)).comp (Polynomial.X + (-1 : K[X])) = q := by
        simp [Polynomial.comp_assoc]
      have hp_back : p.comp (Polynomial.X + (-1 : K[X])) = p.comp (Polynomial.X - 1) := by
        rw [sub_eq_add_neg]
      simp [f, map_mul, map_div₀, RatFunc.translationAut_algebraMap, hq_back, hp_back]
    have htr_z_inv : (TauCeti.RatFunc.translationAut (-1 : K) z)⁻¹ =
        algebraMap K[X] K⟮X⟯ (p.comp (Polynomial.X - 1) * r) /
          algebraMap K[X] K⟮X⟯ (p * q) := by
      rw [hdecomp.eq_div, inv_div]
    rw [htr_f]
    calc algebraMap K[X] K⟮X⟯ (q.comp (Polynomial.X + 1)) * f -
          algebraMap K[X] K⟮X⟯ r *
            ((algebraMap K[X] K⟮X⟯ (p.comp (Polynomial.X - 1)) / algebraMap K[X] K⟮X⟯ q) *
              TauCeti.RatFunc.translationAut (-1 : K) g)
        = algebraMap K[X] K⟮X⟯ p *
            (g - (TauCeti.RatFunc.translationAut (-1 : K) z)⁻¹ *
              TauCeti.RatFunc.translationAut (-1 : K) g) := by
            rw [htr_z_inv, map_mul, map_mul]
            dsimp only [f]
            field_simp [hq_shift_rf, hq_rf, hp_rf]
      _ = algebraMap K[X] K⟮X⟯ p := by rw [hg_eq, mul_one]
  obtain ⟨fPoly, -, hfPoly⟩ := RatFunc.isPolynomial_of_gosperEquation hdecomp.isShiftCoprime hf_sol
  exact ⟨fPoly, hfPoly⟩

/-- **Gosper Decision Theorem (Necessity, existential decomposition form)**: if `t` has a
hypergeometric antidifference, then some Gosper decomposition `(p, q, r)` of `z(X - 1)` admits a
polynomial solution `fPoly` of the Gosper equation. -/
theorem exists_gosperPoly_of_isHypergeometric {t s : ℕ → K} {k₀ : ℕ} {z : K⟮X⟯}
    (ht : HasRationalRatioFrom t k₀ z) (hs : IsHypergeometric s)
    (hdiff : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → s n - s (n - 1) = t n) :
    ∃ p q r fPoly : K[X],
      RatFunc.IsGosperDecomposition (TauCeti.RatFunc.translationAut (-1 : K) z) p q r ∧
        Polynomial.IsGosperPolySolution p q r fPoly := by
  obtain ⟨p, q, r, hdecomp⟩ :=
    RatFunc.exists_gosperDecomposition (TauCeti.RatFunc.translationAut (-1 : K) z)
  obtain ⟨fPoly, hfPoly⟩ := exists_gosperPoly_of_hypergeometric_antidifference ht hs hdiff hdecomp
  exact ⟨p, q, r, fPoly, hdecomp, hfPoly⟩

/-- **Gosper Decision Theorem (Equivalence)**: given a rational-ratio certificate `ht` for `t`
and a Gosper decomposition `(p, q, r)` of `z(X - 1)`, `t` admits a hypergeometric antidifference if
and only if the associated polynomial Gosper equation has a polynomial solution. -/
theorem exists_hypergeometric_antidifference_iff_exists_gosperPoly
    {t : ℕ → K} {k₀ : ℕ} {z : K⟮X⟯} (ht : HasRationalRatioFrom t k₀ z) {p q r : K[X]}
    (hdecomp : RatFunc.IsGosperDecomposition (TauCeti.RatFunc.translationAut (-1 : K) z) p q r) :
    (∃ s : ℕ → K, IsHypergeometric s ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → s n - s (n - 1) = t n) ↔
      ∃ fPoly : K[X], Polynomial.IsGosperPolySolution p q r fPoly :=
  ⟨fun ⟨_, hs, hdiff⟩ ↦ exists_gosperPoly_of_hypergeometric_antidifference ht hs hdiff hdecomp,
    fun ⟨_, hsol⟩ ↦ exists_hypergeometric_antidifference_of_gosperPoly ht hdecomp hsol⟩

end DecisionTheorem

/-! ### 4. Witnesses and sharpness counterexamples -/

section Witnesses

/-- Positive witness: `t n = (n : ℚ)` has the hypergeometric antidifference
`s n = n * (n + 1) / 2`. -/
theorem exists_hypergeometric_antidifference_id :
    ∃ s : ℕ → ℚ, IsHypergeometric s ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → s n - s (n - 1) = (n : ℚ) := by
  let s : ℕ → ℚ := fun n ↦ (n : ℚ) * ((n : ℚ) + 1) / 2
  have hs : IsHypergeometric s := by
    refine ⟨1, algebraMap ℚ[X] ℚ⟮X⟯ (Polynomial.X + 2) / algebraMap ℚ[X] ℚ⟮X⟯ Polynomial.X, ?_⟩
    refine hasRationalRatioFrom_of_rec (fun n hn ↦ ?_) (fun n hn ↦ ?_) (fun n _ ↦ ?_)
    · have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn1 : (n : ℚ) + 1 ≠ 0 := by
        have h := Nat.cast_ne_zero (R := ℚ) |>.mpr (Nat.succ_ne_zero n)
        simpa [Nat.cast_add, Nat.cast_one] using h
      exact div_ne_zero (mul_ne_zero hn0 hn1) two_ne_zero
    · simpa using Nat.cast_ne_zero (R := ℚ) |>.mpr (by omega : n ≠ 0)
    · dsimp only [s]
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat,
        Nat.cast_add, Nat.cast_one]
      ring
  refine ⟨s, hs, 0, fun n _ ↦ ?_⟩
  cases n with
  | zero => simp [s]
  | succ m =>
    dsimp only [s]
    simp only [Nat.succ_sub_one, Nat.cast_succ]
    ring

/-- Negative witness: over any characteristic-zero field `K`, the harmonic sequence
`t n = (n : K)⁻¹` has no hypergeometric antidifference. -/
theorem not_exists_hypergeometric_antidifference_inv_nat {K : Type*} [Field K] [CharZero K] :
    ¬ ∃ s : ℕ → K, IsHypergeometric s ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → s n - s (n - 1) = (n : K)⁻¹ := by
  let t : ℕ → K := fun n ↦ (n : K)⁻¹
  have ht : HasRationalRatioFrom t 1 ((RatFunc.X : K⟮X⟯) / (RatFunc.X + 1)) := by
    have hrat : (RatFunc.X : K⟮X⟯) / (RatFunc.X + 1) =
        algebraMap K[X] K⟮X⟯ Polynomial.X / algebraMap K[X] K⟮X⟯ (Polynomial.X + 1) := by
      simp
    rw [hrat]
    refine hasRationalRatioFrom_of_rec (fun n hn ↦ ?_) (fun n _ ↦ ?_) (fun n hn ↦ ?_)
    · exact inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    · have hn1 : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      simpa [Nat.cast_add, Nat.cast_one] using hn1
    · have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn1 : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      rw [Nat.cast_add, Nat.cast_one] at hn1
      simp only [t, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
        Nat.cast_add, Nat.cast_one]
      rw [mul_inv_cancel₀ hn1, mul_inv_cancel₀ hn0]
  have htr : TauCeti.RatFunc.translationAut (-1 : K) ((RatFunc.X : K⟮X⟯) / (RatFunc.X + 1)) =
      (RatFunc.X - 1) / RatFunc.X := by
    rw [map_div₀, map_add, map_one, TauCeti.RatFunc.translationAut_X]
    have hnum : RatFunc.X + RatFunc.C (-1 : K) = RatFunc.X - 1 := by
      rw [map_neg, map_one, sub_eq_add_neg]
    rw [hnum, sub_add_cancel]
  have hdecomp : RatFunc.IsGosperDecomposition
      (TauCeti.RatFunc.translationAut (-1 : K) ((RatFunc.X : K⟮X⟯) / (RatFunc.X + 1)))
      1 (Polynomial.X - 1) Polynomial.X := by
    rw [htr]
    exact RatFunc.isGosperDecomposition_X_sub_one_div_X
  intro hex
  obtain ⟨fPoly, hfPoly⟩ :=
    (exists_hypergeometric_antidifference_iff_exists_gosperPoly ht hdecomp).mp hex
  rw [Polynomial.isGosperPolySolution_iff] at hfPoly
  have hev := congrArg (Polynomial.eval (0 : K)) hfPoly
  simp at hev

end Witnesses

end PaperLib.Seq

namespace PaperLib.RatFunc

open _root_.RatFunc

/-- Characteristic-zero sharpness counterexample: over `ZMod 2`, `p = 1`, `q = 1 + X ^ 2 - X`,
`r = 1` are shift-coprime and `f = (X ^ 2 - X)⁻¹` solves the Gosper equation, yet `f` is not a
polynomial. -/
theorem not_isPolynomial_gosperEquation_zmod_two :
    let p : (ZMod 2)[X] := 1
    let q : (ZMod 2)[X] := 1 + Polynomial.X ^ 2 - Polynomial.X
    let r : (ZMod 2)[X] := 1
    let f : (ZMod 2)⟮X⟯ := (X ^ 2 - X)⁻¹
    Polynomial.IsShiftCoprime q r ∧ IsGosperEquationSolution p q r f ∧
      ¬ ∃ fPoly : (ZMod 2)[X], f = algebraMap (ZMod 2)[X] (ZMod 2)⟮X⟯ fPoly := by
  intro p q r f
  have hpoly_ne : (Polynomial.X ^ 2 - Polynomial.X : (ZMod 2)[X]) ≠ 0 := by
    intro h0
    have hc := congrArg (fun u : (ZMod 2)[X] ↦ u.coeff 2) h0
    simp [Polynomial.coeff_X] at hc
  have hden_ne : (X ^ 2 - X : (ZMod 2)⟮X⟯) ≠ 0 := by
    simpa using algebraMap_ne_zero hpoly_ne
  refine ⟨Polynomial.isShiftCoprime_one_right q, ?_, ?_⟩
  · have hchar : (2 : (ZMod 2)⟮X⟯) = 0 := by
      rw [← map_ofNat (algebraMap (ZMod 2) (ZMod 2)⟮X⟯) 2]
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [h2, map_zero]
    have hf_tr : TauCeti.RatFunc.translationAut (-1 : ZMod 2) f = f := by
      have hm1 : (-1 : ZMod 2) = 1 := by decide
      have htrX : TauCeti.RatFunc.translationAut (-1 : ZMod 2) X = X + 1 := by
        rw [TauCeti.RatFunc.translationAut_X, hm1, map_one]
      have hden : TauCeti.RatFunc.translationAut (-1 : ZMod 2) (X ^ 2 - X) = X ^ 2 - X := by
        rw [map_sub, map_pow, htrX]
        linear_combination X * hchar
      dsimp only [f]
      rw [map_inv₀, hden]
    have hq_shift : algebraMap (ZMod 2)[X] (ZMod 2)⟮X⟯ (q.comp (Polynomial.X + 1)) =
        1 + X ^ 2 - X := by
      have hchar_poly : (2 : (ZMod 2)[X]) = 0 := by
        rw [← Polynomial.C_ofNat]
        have h2 : (2 : ZMod 2) = 0 := by decide
        rw [h2, Polynomial.C_0]
      have hq_eq : q.comp (Polynomial.X + 1) = 1 + Polynomial.X ^ 2 - Polynomial.X := by
        dsimp only [q]
        simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.pow_comp,
          Polynomial.one_comp, Polynomial.X_comp]
        linear_combination Polynomial.X * hchar_poly
      rw [hq_eq]
      simp
    rw [isGosperEquationSolution_iff, hf_tr, hq_shift]
    dsimp only [p, r, f]
    rw [map_one, one_mul]
    calc (1 + X ^ 2 - X) * (X ^ 2 - X)⁻¹ - (X ^ 2 - X)⁻¹
        = (X ^ 2 - X) * (X ^ 2 - X)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hden_ne
  · rintro ⟨fPoly, hfPoly⟩
    have hpoly : (Polynomial.X ^ 2 - Polynomial.X : (ZMod 2)[X]) * fPoly = 1 := by
      refine algebraMap_injective (ZMod 2) ?_
      rw [map_mul, map_one, map_sub, map_pow, algebraMap_X, ← hfPoly]
      dsimp only [f]
      exact mul_inv_cancel₀ hden_ne
    have hev := congrArg (Polynomial.eval (0 : ZMod 2)) hpoly
    simp at hev

end PaperLib.RatFunc
