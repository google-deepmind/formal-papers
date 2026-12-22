module

public import PaperLib.NumberTheory.GaussSum.TraceExponentialSum
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import PaperLib.NumberTheory.ExponentialSum.ArtinSchreierBound
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.RatFunc.Degree
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

/-!
# Weil Polynomial Bound and Moreno–Moreno Rational Exponential Sum Bound

This module establishes unconditional Weil-type bounds for additive character sums of polynomials
and rational functions over an arbitrary finite field `Fq` of prime characteristic `p`, deduced from
the Artin–Schreier Bombieri–Weil curve bound
(`PaperLib.NumberTheory.ExponentialSum.ArtinSchreierBound`):

1. **Field-extension map on `RatFunc`**: `RatFunc.liftFieldHom φ : RatFunc k →+* RatFunc L` induced
   by any field homomorphism `φ : k →+* L`, together with its Artin–Schreier cleared-denominator
   characterization `RatFunc.liftFieldHom_div_eq_pow_sub_iff`.
2. **Weil polynomial exponential sum bound**: for a polynomial `f : Fq[X]` of degree `d ≥ 1` not of
   the form `g ^ p - g + C c` over `Fq`,
   $$
     \left\| \sum_{\xi \in \mathbb{F}_q} \psi_0(f(\xi)) \right\| \le (d - 1) \sqrt{q}
   $$
   (`Polynomial.norm_expSum_le_sub_one_mul_sqrt`), together with its coprime-degree specialization
   (`Polynomial.norm_expSum_le_sub_one_mul_sqrt_of_not_dvd`) and arbitrary nontrivial additive
   character variant (`Polynomial.norm_sum_addChar_eval_le_sub_one_mul_sqrt`).
3. **Moreno–Moreno rational function exponential sum bound**: for `f, g : Fq[X]` with `g ≠ 0`,
   `deg f ≤ deg g`, and `f / g` not of the form `H ^ p - H` over `AlgebraicClosure Fq`,
   $$
     \left\| \sum_{\substack{\xi \in \mathbb{F}_q \\ g(\xi) \neq 0}}
       \psi_0\!\left(\frac{f(\xi)}{g(\xi)}\right) \right\| \le (\deg g + s - 2)\sqrt{q} + 1,
   $$
   where `s` is the number of distinct roots of `g` in `AlgebraicClosure Fq`
   (`ExponentialSum.norm_sum_traceAddChar_ratFunc_le`), together with the twisted variant for any
   nontrivial additive character `ψ` (`ExponentialSum.norm_sum_addChar_ratFunc_le`).

## Main declarations

- `RatFunc.liftFieldHom`, `RatFunc.liftFieldHom_def`, `RatFunc.liftFieldHom_div`,
  `RatFunc.liftFieldHom_algebraMap`, `RatFunc.liftFieldHom_C`, `RatFunc.liftFieldHom_X`,
  `RatFunc.liftFieldHom_div_eq_pow_sub_iff`
- `Polynomial.dvd_natDegree_of_eq_pow_sub_add_C`, `Polynomial.norm_expSum_le_sub_one_mul_sqrt`,
  `Polynomial.norm_expSum_le_sub_one_mul_sqrt_of_not_dvd`,
  `Polynomial.norm_sum_addChar_eval_le_sub_one_mul_sqrt`
- `ExponentialSum.norm_sum_traceAddChar_ratFunc_le`, `ExponentialSum.norm_sum_addChar_ratFunc_le`
- Non-vacuity, sharpness, and character-twist necessity examples over `GaloisField 2 2` and
  `GaloisField 2 3`.

## References

* Mehdi Makhul, Arne Winterhof, *Normality of the Thue-Morse function for finite fields along
  polynomial values*, arXiv:2106.12218 (2021) (source licensed under CC BY 4.0).
-/

public section

open Polynomial Finset
open scoped BigOperators

namespace RatFunc

section LiftFieldHom

/-- Functorial ring homomorphism `RatFunc k →+* RatFunc L` induced by a field homomorphism
`φ : k →+* L`. -/
@[expose] noncomputable def liftFieldHom {k L : Type*} [Field k] [Field L] (φ : k →+* L) :
    RatFunc k →+* RatFunc L :=
  RatFunc.mapRingHom (Polynomial.mapRingHom φ) fun _ hp ↦
    Submonoid.mem_comap.mpr <| mem_nonZeroDivisors_iff_ne_zero.mpr <|
      (Polynomial.map_ne_zero_iff φ.injective).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hp)

/-- Explicit unfolding of `RatFunc.liftFieldHom`. -/
lemma liftFieldHom_def {k L : Type*} [Field k] [Field L] (φ : k →+* L) :
    liftFieldHom φ =
      RatFunc.mapRingHom (Polynomial.mapRingHom φ) (fun _ hp ↦
        Submonoid.mem_comap.mpr <| mem_nonZeroDivisors_iff_ne_zero.mpr <|
          (Polynomial.map_ne_zero_iff φ.injective).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hp)) :=
  rfl

/-- Evaluation of `RatFunc.liftFieldHom` on a quotient of polynomials. -/
@[grind =]
lemma liftFieldHom_div {k L : Type*} [Field k] [Field L] (φ : k →+* L) (f g : k[X]) :
    liftFieldHom φ (algebraMap k[X] (RatFunc k) f / algebraMap k[X] (RatFunc k) g) =
      algebraMap L[X] (RatFunc L) (f.map φ) / algebraMap L[X] (RatFunc L) (g.map φ) := by
  rw [liftFieldHom_def, RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply_div]
  rfl

/-- Evaluation of `RatFunc.liftFieldHom` on a polynomial. -/
@[simp, grind =]
lemma liftFieldHom_algebraMap {k L : Type*} [Field k] [Field L] (φ : k →+* L) (f : k[X]) :
    liftFieldHom φ (algebraMap k[X] (RatFunc k) f) =
      algebraMap L[X] (RatFunc L) (f.map φ) := by
  have h := liftFieldHom_div φ f 1
  simpa using h

/-- Evaluation of `RatFunc.liftFieldHom` on a scalar `C c`. -/
@[simp, grind =]
lemma liftFieldHom_C {k L : Type*} [Field k] [Field L] (φ : k →+* L) (c : k) :
    liftFieldHom φ (RatFunc.C c) = RatFunc.C (φ c) := by
  simp [← RatFunc.algebraMap_C]

/-- Evaluation of `RatFunc.liftFieldHom` on `RatFunc.X`. -/
@[simp, grind =]
lemma liftFieldHom_X {k L : Type*} [Field k] [Field L] (φ : k →+* L) :
    liftFieldHom φ RatFunc.X = RatFunc.X := by
  simp [← RatFunc.algebraMap_X]

/-- Clearing denominators for the Artin–Schreier equation `liftFieldHom φ (f / g) = H ^ p - H`. -/
theorem liftFieldHom_div_eq_pow_sub_iff {k L : Type*} [Field k] [Field L] (φ : k →+* L)
    {p : ℕ} (hp : 1 ≤ p) {f g : k[X]} (hg : g ≠ 0) (H : RatFunc L) :
    liftFieldHom φ (algebraMap k[X] (RatFunc k) f / algebraMap k[X] (RatFunc k) g) =
        H ^ p - H ↔
      f.map φ * H.denom ^ p =
        (H.num ^ p - H.num * H.denom ^ (p - 1)) * g.map φ := by
  have hgφ : g.map φ ≠ 0 := (Polynomial.map_ne_zero_iff φ.injective).mpr hg
  have hg_rat : algebraMap L[X] (RatFunc L) (g.map φ) ≠ 0 := RatFunc.algebraMap_ne_zero hgφ
  have hden_ne : H.denom ≠ 0 := H.denom_ne_zero
  have hden_rat : algebraMap L[X] (RatFunc L) H.denom ≠ 0 := RatFunc.algebraMap_ne_zero hden_ne
  have hden_p_rat : algebraMap L[X] (RatFunc L) (H.denom ^ p) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (pow_ne_zero p hden_ne)
  have hH : H = algebraMap L[X] (RatFunc L) H.num / algebraMap L[X] (RatFunc L) H.denom :=
    (RatFunc.num_div_denom H).symm
  have hpow : H ^ p - H =
      algebraMap L[X] (RatFunc L) (H.num ^ p - H.num * H.denom ^ (p - 1)) /
        algebraMap L[X] (RatFunc L) (H.denom ^ p) := by
    conv_lhs => rw [hH]
    rw [div_pow, ← map_pow, ← map_pow]
    conv_lhs => rhs; rw [← mul_div_mul_right _ _ (pow_ne_zero (p - 1) hden_rat)]
    rw [← map_pow, ← map_mul, ← map_mul, ← pow_succ',
      show p - 1 + 1 = p by omega, div_sub_div_same, ← map_sub]
  rw [liftFieldHom_div, hpow, div_eq_div_iff hg_rat hden_p_rat, ← map_mul, ← map_mul]
  exact RatFunc.algebraMap_injective L |>.eq_iff

end LiftFieldHom

end RatFunc

section SharedHelpers

private lemma finite_setOf_degree_eq_one {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) [Finite k] :
    {P : TauCeti.Place k F | P.degree = 1}.Finite :=
  (TauCeti.Place.finite_setOf_degree_le hF 1).subset fun _ hP ↦ le_of_eq hP

private lemma traceAddChar_pow_sub_self (p : ℕ) [Fact p.Prime] {Fq : Type*} [Field Fq]
    [CharP Fq p] (y : Fq) :
    FiniteField.traceAddChar p Fq (y ^ p - y) = 1 := by
  have hne : (FiniteField.traceAddChar p Fq y : ℂ) ≠ 0 := by
    intro h0
    have hn := FiniteField.norm_traceAddChar p y
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv,
    FiniteField.traceAddChar_pow_char, mul_inv_cancel₀ hne]

private lemma residue_adicOfIrreducible_poly {k : Type*} [Field k] (r : k[X]) (a : k) :
    let P := TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)
    IsLocalRing.residue P.integers ⟨algebraMap k[X] (RatFunc k) r, by
      rw [P.mem_integers_iff_ord_nonneg, TauCeti.Place.ord_adicOfIrreducible_algebraMap]
      exact Int.natCast_nonneg _⟩ = algebraMap k P.ResidueField (r.eval a) := by
  intro P
  have hrint : algebraMap k[X] (RatFunc k) r ∈ P.integers := by
    rw [P.mem_integers_iff_ord_nonneg, TauCeti.Place.ord_adicOfIrreducible_algebraMap]
    exact Int.natCast_nonneg _
  rw [IsScalarTower.algebraMap_apply k P.integers P.ResidueField,
    IsLocalRing.ResidueField.algebraMap_eq, ← sub_eq_zero, ← map_sub,
    TauCeti.Place.residue_adicOfIrreducible_eq_zero_iff]
  have hdiff : ((⟨algebraMap k[X] (RatFunc k) r, hrint⟩ -
      algebraMap k P.integers (r.eval a) : P.integers) : RatFunc k) =
      algebraMap k[X] (RatFunc k) (r - Polynomial.C (r.eval a)) := by
    simp [RatFunc.algebraMap_C]
  rw [hdiff, RatFunc.num_algebraMap]
  exact Polynomial.dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot])

end SharedHelpers

namespace Polynomial

section WeilPolyBound

/-- If a nonconstant polynomial `f` over a field of prime characteristic `p` has the Artin–Schreier
form `g ^ p - g + C c`, then `p` divides `f.natDegree` and `f.natDegree = p * g.natDegree`. -/
theorem dvd_natDegree_of_eq_pow_sub_add_C {p : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    {f g : Fq[X]} {c : Fq} (hf : 1 ≤ f.natDegree) (heq : f = g ^ p - g + C c) :
    p ∣ f.natDegree ∧ f.natDegree = p * g.natDegree ∧ 1 ≤ g.natDegree := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [zero_pow (Fact.out : p.Prime).ne_zero, sub_zero, zero_add] at heq
    rw [heq, natDegree_C] at hf
    omega
  have hgdeg : 1 ≤ g.natDegree := by
    by_contra! hle
    have h0 : g.natDegree = 0 := by omega
    have hgC := eq_C_of_natDegree_eq_zero h0
    rw [hgC, ← C_pow, ← C_sub, ← C_add] at heq
    rw [heq, natDegree_C] at hf
    omega
  have hgp_deg : (g ^ p).natDegree = p * g.natDegree := by
    rw [natDegree_pow' (by
      rw [pow_ne_zero_iff (Fact.out : p.Prime).ne_zero]
      exact leadingCoeff_ne_zero.mpr hg0), mul_comm]
  have hrem_deg : (-g + C c).natDegree ≤ g.natDegree :=
    (natDegree_add_le _ _).trans (by simp [natDegree_neg, natDegree_C])
  have hlt : (-g + C c).natDegree < (g ^ p).natDegree := by
    rw [hgp_deg]
    calc (-g + C c).natDegree ≤ g.natDegree := hrem_deg
      _ < p * g.natDegree := by nlinarith
  have hf_deg : f.natDegree = p * g.natDegree := by
    rw [heq, sub_eq_add_neg, add_assoc]
    exact (natDegree_add_eq_left_of_natDegree_lt hlt).trans hgp_deg
  exact ⟨⟨g.natDegree, hf_deg⟩, hf_deg, hgdeg⟩

private lemma placeFieldTraceEval_ratFunc_poly {k : Type*} [Field k]
    (f : k[X]) (a : k) :
    let P := TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)
    ExponentialSum.placeFieldTraceEval P (algebraMap k[X] (RatFunc k) f) = f.eval a := by
  intro P
  have hxint : algebraMap k[X] (RatFunc k) f ∈ P.integers := by
    rw [P.mem_integers_iff_ord_nonneg, TauCeti.Place.ord_adicOfIrreducible_algebraMap]
    exact Int.natCast_nonneg _
  exact ExponentialSum.placeFieldTraceEval_eq_of_degree_eq_one
    (TauCeti.Place.degree_adicOfIrreducible_X_sub_C a) hxint (f.eval a)
    (residue_adicOfIrreducible_poly f a)

private lemma norm_expSum_le_of_not_dvd_natDegree (p : ℕ) [Fact p.Prime] (Fq : Type*)
    [Field Fq] [Fintype Fq] [CharP Fq p] {f : Fq[X]}
    (hndvd : ¬ p ∣ f.natDegree) :
    ‖expSum p Fq f‖ ≤ ((f.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card Fq) := by
  classical
  let Pinf := TauCeti.Place.infty Fq
  have hK := TauCeti.IsFunctionField.ratFunc Fq
  have hex := TauCeti.isIntegrallyClosedIn_ratFunc (k := Fq)
  set x : RatFunc Fq := algebraMap Fq[X] (RatFunc Fq) f
  have hS : ({Pinf} : Finset (TauCeti.Place Fq (RatFunc Fq))).Nonempty :=
    Finset.singleton_nonempty _
  have hord : ∀ P ∈ ({Pinf} : Finset _), P.ord x = -(f.natDegree : ℤ) := fun P hP ↦ by
    rw [Finset.mem_singleton.mp hP]
    exact (TauCeti.Place.ord_infty x).trans (by simp [x, RatFunc.intDegree_polynomial])
  have hprime : ∀ P ∈ ({Pinf} : Finset _), ¬ p ∣ f.natDegree := fun _ _ ↦ hndvd
  have hreg : ∀ P : TauCeti.Place Fq (RatFunc Fq), P ∉ ({Pinf} : Finset _) → x ∈ P.integers := by
    intro P hP
    rw [Finset.mem_singleton] at hP
    rcases TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible P with rfl | ⟨q, hq, rfl⟩
    · exact (hP rfl).elim
    · rw [(TauCeti.Place.adicOfIrreducible (k := Fq) hq).mem_integers_iff_ord_nonneg,
        TauCeti.Place.ord_adicOfIrreducible_algebraMap]
      exact Int.natCast_nonneg _
  have hbw := ExponentialSum.norm_sum_traceAddChar_placeFieldTraceEval_le p hK hex
    {Pinf} (fun _ ↦ f.natDegree) hS hord hprime hreg
  rw [TauCeti.genus_ratFunc, Finset.sum_singleton, TauCeti.Place.degree_infty,
    Nat.card_eq_fintype_card] at hbw
  have hsum_eq : ∑ P ∈ (finite_setOf_degree_eq_one hK).toFinset.filter
        (· ∉ ({Pinf} : Finset _)),
        (FiniteField.traceAddChar p Fq (ExponentialSum.placeFieldTraceEval P x) : ℂ) =
      expSum p Fq f := by
    rw [expSum_def]
    refine Finset.sum_nbij'
      (fun P ↦ if hP : P.degree = 1 then
        ((TauCeti.Place.ratFuncDegreeOneEquiv Fq).symm ⟨P, hP⟩).getD 0 else 0)
      (fun a ↦ TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ ↦ by
        rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
        exact ⟨TauCeti.Place.degree_adicOfIrreducible_X_sub_C a,
          TauCeti.Place.adicOfIrreducible_ne_infty _⟩)
      ?_ ?_ ?_
    · intro P hP
      have hP_deg : P.degree = 1 := by
        have hmem := (Finset.mem_filter.mp hP).1
        rwa [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hmem
      have hP_ne : P ≠ Pinf := by simpa [Finset.mem_singleton] using (Finset.mem_filter.mp hP).2
      rcases TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C hP_deg with
        rfl | ⟨a, rfl⟩
      · exact (hP_ne rfl).elim
      · simp [TauCeti.Place.ratFuncDegreeOneEquiv_symm_adicOfIrreducible Fq a hP_deg]
    · intro a _
      have ha_deg : (TauCeti.Place.adicOfIrreducible
          (Polynomial.irreducible_X_sub_C a)).degree = 1 :=
        TauCeti.Place.degree_adicOfIrreducible_X_sub_C a
      simp [TauCeti.Place.ratFuncDegreeOneEquiv_symm_adicOfIrreducible Fq a ha_deg]
    · intro P hP
      have hP_deg : P.degree = 1 := by
        have hmem := (Finset.mem_filter.mp hP).1
        rwa [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hmem
      have hP_ne : P ≠ Pinf := by simpa [Finset.mem_singleton] using (Finset.mem_filter.mp hP).2
      rcases TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C hP_deg with
        rfl | ⟨a, rfl⟩
      · exact (hP_ne rfl).elim
      · rw [placeFieldTraceEval_ratFunc_poly f a]
        simp [TauCeti.Place.ratFuncDegreeOneEquiv_symm_adicOfIrreducible Fq a hP_deg]
  rw [← hsum_eq]
  refine hbw.trans_eq ?_
  congr 1
  push_cast
  ring

/-- **Weil polynomial exponential sum bound over finite fields**: if `f : Fq[X]` has degree `d ≥ 1`
and cannot be written in the form `g ^ p - g + C c` for `g : Fq[X]` and `c : Fq`, then
$$
  \left\| \sum_{\xi \in \mathbb{F}_q} \psi_0(f(\xi)) \right\| \le (\deg f - 1) \sqrt{q}.
$$ -/
theorem norm_expSum_le_sub_one_mul_sqrt (p : ℕ) [Fact p.Prime] (Fq : Type*)
    [Field Fq] [Fintype Fq] [CharP Fq p] {f : Fq[X]} (hf : 1 ≤ f.natDegree)
    (hnot : ¬ ∃ (g : Fq[X]) (c : Fq), f = g ^ p - g + C c) :
    ‖expSum p Fq f‖ ≤ ((f.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card Fq) := by
  have hstrong : ∀ (d : ℕ) (f : Fq[X]), f.natDegree = d → 1 ≤ f.natDegree →
      (¬ ∃ (g : Fq[X]) (c : Fq), f = g ^ p - g + C c) →
      ‖expSum p Fq f‖ ≤ ((f.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card Fq) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro f rfl hfd hfn
      by_cases hdvd : p ∣ f.natDegree
      · obtain ⟨e, he⟩ := hdvd
        have he_pos : 1 ≤ e := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at he; omega
        obtain ⟨a, ha⟩ := surjective_frobenius Fq p f.leadingCoeff
        change a ^ p = f.leadingCoeff at ha
        let g₀ : Fq[X] := C a * X ^ e
        let f₁ : Fq[X] := f - (g₀ ^ p - g₀)
        have hfn₁ : ¬ ∃ (g : Fq[X]) (c : Fq), f₁ = g ^ p - g + C c := by
          rintro ⟨g, c, hg⟩
          refine hfn ⟨g + g₀, c, ?_⟩
          have hadd : (g + g₀) ^ p = g ^ p + g₀ ^ p := add_pow_char g g₀ p
          calc f = f₁ + (g₀ ^ p - g₀) := by simp [f₁]
            _ = (g ^ p - g + C c) + (g₀ ^ p - g₀) := by rw [hg]
            _ = (g + g₀) ^ p - (g + g₀) + C c := by rw [hadd]; ring
        have hf₁_deg1 : 1 ≤ f₁.natDegree := by
          by_contra! hle
          have h0 : f₁.natDegree = 0 := by omega
          exact hfn₁ ⟨0, f₁.coeff 0, by
            rw [zero_pow (Fact.out : p.Prime).ne_zero, sub_zero, zero_add]
            exact eq_C_of_natDegree_eq_zero h0⟩
        have hf₁_lt : f₁.natDegree < f.natDegree := by
          have hg₀_pow : g₀ ^ p = C f.leadingCoeff * X ^ f.natDegree := by
            simp only [g₀, mul_pow, ← C_pow, ha, ← pow_mul, he]
            rw [mul_comm e p]
          have hf_split : f = C f.leadingCoeff * X ^ f.natDegree + f.eraseLead := by
            conv_lhs => rw [← Polynomial.eraseLead_add_C_mul_X_pow f]
            rw [add_comm]
          have hf₁_eq : f₁ = f.eraseLead + g₀ := by
            rw [show f₁ = f - g₀ ^ p + g₀ from by simp [f₁]; ring]
            nth_rw 1 [hf_split]
            rw [hg₀_pow]
            ring
          have hf0 : f ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) hfd
          have herase_lt : f.eraseLead = 0 ∨ f.eraseLead.natDegree < f.natDegree := by
            rcases eq_or_ne f.eraseLead 0 with h0 | hne
            · exact Or.inl h0
            · exact Or.inr
                (Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero f |>.resolve_right hne)
          have hg₀_lt : g₀.natDegree < f.natDegree := by
            have ha0 : a ≠ 0 := fun h0 ↦ by
              rw [h0, zero_pow (Fact.out : p.Prime).ne_zero] at ha
              exact Polynomial.leadingCoeff_ne_zero.mpr hf0 ha.symm
            calc g₀.natDegree = e := by simp [g₀, ha0]
              _ < p * e := by nlinarith [(Fact.out : p.Prime).two_le]
              _ = f.natDegree := he.symm
          rw [hf₁_eq]
          rcases herase_lt with h0 | hlt
          · simpa [h0] using hg₀_lt
          · exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt hlt hg₀_lt)
        have hsum_eq : expSum p Fq f₁ = expSum p Fq f := by
          rw [expSum_def, expSum_def]
          refine Finset.sum_congr rfl fun ξ _ ↦ ?_
          have heval : f.eval ξ = f₁.eval ξ + ((g₀.eval ξ) ^ p - g₀.eval ξ) := by simp [f₁]
          rw [heval, AddChar.map_add_eq_mul, traceAddChar_pow_sub_self, mul_one]
        have hih := ih f₁.natDegree hf₁_lt f₁ rfl hf₁_deg1 hfn₁
        rw [hsum_eq] at hih
        have hdeg_le : (f₁.natDegree : ℝ) - 1 ≤ (f.natDegree : ℝ) - 1 := by
          have : (f₁.natDegree : ℝ) ≤ f.natDegree := by exact_mod_cast hf₁_lt.le
          linarith
        exact hih.trans (mul_le_mul_of_nonneg_right hdeg_le (Real.sqrt_nonneg _))
      · exact norm_expSum_le_of_not_dvd_natDegree p Fq hdvd
  exact hstrong f.natDegree f rfl hf hnot

/-- **Coprime-degree Weil polynomial exponential sum bound**: if `f : Fq[X]` satisfies `1 ≤ deg f`
and `¬ p ∣ deg f`, then `‖expSum p Fq f‖ ≤ (deg f - 1) * √q`. -/
theorem norm_expSum_le_sub_one_mul_sqrt_of_not_dvd (p : ℕ) [Fact p.Prime] (Fq : Type*)
    [Field Fq] [Fintype Fq] [CharP Fq p] {f : Fq[X]} (hf : 1 ≤ f.natDegree)
    (hndvd : ¬ p ∣ f.natDegree) :
    ‖expSum p Fq f‖ ≤ ((f.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card Fq) :=
  norm_expSum_le_sub_one_mul_sqrt p Fq hf fun ⟨_, _, heq⟩ ↦
    hndvd (dvd_natDegree_of_eq_pow_sub_add_C hf heq).1

/-- **Weil polynomial exponential sum bound for an arbitrary nontrivial additive character**: for
`ψ ≠ 1` of the form `(FiniteField.traceAddChar p Fq).mulShift c` (`c ≠ 0`), if `C c * f` is not
of the form `g ^ p - g + C a` over `Fq`, then `‖∑ x, ψ (f.eval x)‖ ≤ (deg f - 1) * √q`. -/
theorem norm_sum_addChar_eval_le_sub_one_mul_sqrt (p : ℕ) [Fact p.Prime] (Fq : Type*)
    [Field Fq] [Fintype Fq] [CharP Fq p] {ψ : AddChar Fq ℂ} (hψ : ψ ≠ 1) {f : Fq[X]}
    (hf : 1 ≤ f.natDegree)
    (hnot : ∀ c : Fq, ψ = (FiniteField.traceAddChar p Fq).mulShift c →
      ¬ ∃ (g : Fq[X]) (a : Fq), C c * f = g ^ p - g + C a) :
    ‖∑ x : Fq, (ψ (f.eval x) : ℂ)‖ ≤ ((f.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card Fq) := by
  obtain ⟨c, rfl, hc⟩ := ExponentialSum.exists_mulShift_traceAddChar_eq p ψ
  have hc0 : c ≠ 0 := hc.mpr hψ
  have hsum : ∑ x : Fq, ((FiniteField.traceAddChar p Fq).mulShift c (f.eval x) : ℂ) =
      expSum p Fq (C c * f) := by
    rw [expSum_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [AddChar.mulShift_apply]
  have hcf : 1 ≤ (C c * f).natDegree := by rwa [natDegree_C_mul hc0]
  rw [hsum, ← natDegree_C_mul hc0 (p := f)]
  exact norm_expSum_le_sub_one_mul_sqrt p Fq hcf (hnot c rfl)

end WeilPolyBound

end Polynomial

namespace ExponentialSum

section MorenoMorenoBound

private lemma ratFunc_div_denom_dvd {k : Type*} [Field k] {u v : k[X]} (hv : v ≠ 0) :
    (algebraMap k[X] (RatFunc k) u / algebraMap k[X] (RatFunc k) v).denom ∣ v := by
  set z : RatFunc k := algebraMap k[X] (RatFunc k) u / algebraMap k[X] (RatFunc k) v
  have hz : algebraMap k[X] (RatFunc k) z.num * algebraMap k[X] (RatFunc k) v =
      algebraMap k[X] (RatFunc k) u * algebraMap k[X] (RatFunc k) z.denom := by
    have hv_rat : algebraMap k[X] (RatFunc k) v ≠ 0 := RatFunc.algebraMap_ne_zero hv
    have hd_rat : algebraMap k[X] (RatFunc k) z.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero z.denom_ne_zero
    have hmul : z * algebraMap k[X] (RatFunc k) v = algebraMap k[X] (RatFunc k) u :=
      div_mul_cancel₀ _ hv_rat
    rw [← RatFunc.num_div_denom z, div_mul_eq_mul_div, div_eq_iff hd_rat] at hmul
    exact hmul
  rw [← map_mul, ← map_mul] at hz
  have hpoly : z.num * v = u * z.denom := RatFunc.algebraMap_injective k hz
  have hdvd : z.denom ∣ z.num * v := ⟨u, by rw [hpoly, mul_comm]⟩
  exact z.isCoprime_num_denom.symm.dvd_of_dvd_mul_left hdvd

private lemma valuation_infty_lt_one_div {k : Type*} [Field k] {u v : k[X]} (hv : v ≠ 0)
    (hdeg : u = 0 ∨ u.natDegree < v.natDegree) :
    (TauCeti.Place.infty k).valuation
      (algebraMap k[X] (RatFunc k) u / algebraMap k[X] (RatFunc k) v) < 1 := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · have hz0 : algebraMap k[X] (RatFunc k) u / algebraMap k[X] (RatFunc k) v ≠ 0 :=
      div_ne_zero (RatFunc.algebraMap_ne_zero hu) (RatFunc.algebraMap_ne_zero hv)
    rw [TauCeti.Place.valuation_infty_lt_one_iff hz0,
      RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hu) (RatFunc.algebraMap_ne_zero hv),
      RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
    rcases hdeg with rfl | hlt
    · exact (hu rfl).elim
    · omega

private lemma exists_mod_pow_sub_dvd (p : ℕ) [Fact p.Prime] {Fq : Type*} [Field Fq] [Finite Fq]
    [CharP Fq p] {q : Fq[X]} (hq : Irreducible q) (a b₀ : Fq[X]) (hb₀ : ¬ q ∣ b₀) :
    ∃ w : Fq[X], w.natDegree < q.natDegree ∧ q ∣ a - w ^ p * b₀ := by
  classical
  have _ : (Ideal.span {q}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hq
  let L := Fq[X] ⧸ Ideal.span {q}
  let _ : Field L := Ideal.Quotient.field (Ideal.span {q})
  have hfd : FiniteDimensional Fq (TauCeti.Place.adicOfIrreducible hq).ResidueField :=
    (TauCeti.Place.adicOfIrreducible hq).finiteDimensional_residueField
      (TauCeti.IsFunctionField.ratFunc Fq)
  have hfin_res : Finite (TauCeti.Place.adicOfIrreducible hq).ResidueField :=
    Module.finite_of_finite Fq
  have hfin_L : Finite L :=
    Finite.of_equiv _ (TauCeti.Place.adicOfIrreducibleResidueFieldEquiv hq).symm.toEquiv
  have hchar_L : CharP L p :=
    charP_of_injective_algebraMap (algebraMap Fq L).injective p
  let π : Fq[X] →+* L := Ideal.Quotient.mk (Ideal.span {q})
  have hb_ne : π b₀ ≠ 0 := fun h0 ↦
    hb₀ (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0))
  obtain ⟨z, hz⟩ := surjective_frobenius L p (π a / π b₀)
  change z ^ p = π a / π b₀ at hz
  obtain ⟨w₀, hw₀⟩ := Ideal.Quotient.mk_surjective z
  let w : Fq[X] := w₀ % q
  have hq_deg : 0 < q.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr hq.degree_pos
  have hw_lt : w.natDegree < q.natDegree := by
    rcases eq_or_ne w 0 with h0 | hw0
    · simpa [h0] using hq_deg
    · exact Polynomial.natDegree_lt_natDegree hw0 (Polynomial.degree_mod_lt w₀ hq.ne_zero)
  have hπw : π w = z := by
    have hdiv : w₀ = q * (w₀ / q) + w := (EuclideanDomain.div_add_mod w₀ q).symm
    have hq0 : π q = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton q))
    have hmod : π w₀ = π w := by
      conv_lhs => rw [hdiv]
      simp [π, hq0]
    exact hmod.symm.trans hw₀
  refine ⟨w, hw_lt, ?_⟩
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  change π (a - w ^ p * b₀) = 0
  rw [map_sub, map_mul, map_pow, hπw, hz, div_mul_cancel₀ _ hb_ne, sub_self]

private lemma reduce_ratFunc_artinSchreier (p : ℕ) [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Finite Fq] [CharP Fq p] (x : RatFunc Fq)
    (hx_inf : (TauCeti.Place.infty Fq).valuation x < 1) :
    ∃ x_red H₀ : RatFunc Fq,
      x = x_red + (H₀ ^ p - H₀) ∧
      (TauCeti.Place.infty Fq).valuation x_red < 1 ∧
      x_red.denom ∣ x.denom ∧
      (∀ q : Fq[X], Irreducible q → q ∣ x_red.denom → ¬ p ∣ multiplicity q x_red.denom) ∧
      (∀ q : Fq[X], Irreducible q → q ∣ H₀.denom → q ∣ x.denom) := by
  have hstrong : ∀ (n : ℕ) (x : RatFunc Fq), x.denom.natDegree = n →
      (TauCeti.Place.infty Fq).valuation x < 1 →
      ∃ x_red H₀ : RatFunc Fq,
        x = x_red + (H₀ ^ p - H₀) ∧
        (TauCeti.Place.infty Fq).valuation x_red < 1 ∧
        x_red.denom ∣ x.denom ∧
        (∀ q : Fq[X], Irreducible q → q ∣ x_red.denom → ¬ p ∣ multiplicity q x_red.denom) ∧
        (∀ q : Fq[X], Irreducible q → q ∣ H₀.denom → q ∣ x.denom) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x rfl hxinf
      by_cases hred : ∀ q : Fq[X], Irreducible q → q ∣ x.denom → ¬ p ∣ multiplicity q x.denom
      · exact ⟨x, 0, by simp [zero_pow (Fact.out : p.Prime).ne_zero], hxinf, dvd_rfl, hred,
          fun q hq hqd ↦ (hq.not_dvd_one (by simpa [RatFunc.denom_zero] using hqd)).elim⟩
      · push Not at hred
        obtain ⟨q, hq, hqx, hpm⟩ := hred
        set m := multiplicity q x.denom
        have hfin : FiniteMultiplicity q x.denom :=
          .of_not_isUnit hq.not_isUnit x.denom_ne_zero
        obtain ⟨e, he⟩ := hpm
        have hm_pos : 1 ≤ m := multiplicity_pos_of_dvd hqx hfin
        have he_pos : 1 ≤ e := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at he; omega
        obtain ⟨b₀, hb₀_eq, hqb₀⟩ := hfin.exists_eq_pow_mul_and_not_dvd
        obtain ⟨w, hw_lt, hq_dvd_diff⟩ := exists_mod_pow_sub_dvd p hq x.num b₀ hqb₀
        let y : RatFunc Fq :=
          algebraMap Fq[X] (RatFunc Fq) w / algebraMap Fq[X] (RatFunc Fq) (q ^ e)
        let x' : RatFunc Fq := x - (y ^ p - y)
        have hqe_ne : q ^ e ≠ 0 := pow_ne_zero e hq.ne_zero
        have hy_inf : (TauCeti.Place.infty Fq).valuation y < 1 := by
          refine valuation_infty_lt_one_div hqe_ne (Or.inr ?_)
          calc w.natDegree < q.natDegree := hw_lt
            _ ≤ e * q.natDegree := Nat.le_mul_of_pos_left _ he_pos
            _ = (q ^ e).natDegree := (Polynomial.natDegree_pow' (pow_ne_zero e
                (Polynomial.leadingCoeff_ne_zero.mpr hq.ne_zero))).symm
        have hx'_inf : (TauCeti.Place.infty Fq).valuation x' < 1 := by
          have hyp_inf : (TauCeti.Place.infty Fq).valuation (y ^ p) < 1 := by
            rw [map_pow]
            have hpow_lt : ∀ k : ℕ, 1 ≤ k → ((TauCeti.Place.infty Fq).valuation y) ^ k < 1 := by
              intro k hk
              induction k, hk using Nat.le_induction with
              | base => simpa using hy_inf
              | succ k _ ih =>
                rw [pow_succ]
                exact (mul_le_mul_of_nonneg_left hy_inf.le bot_le).trans_lt (by simpa using ih)
            exact hpow_lt p (Fact.out : p.Prime).one_lt.le
          have hy_sub_inf : (TauCeti.Place.infty Fq).valuation (y ^ p - y) < 1 :=
            ((TauCeti.Place.infty Fq).valuation.map_sub (y ^ p) y).trans_lt (max_lt hyp_inf hy_inf)
          exact ((TauCeti.Place.infty Fq).valuation.map_sub x (y ^ p - y)).trans_lt
            (max_lt hxinf hy_sub_inf)
        have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
        have hm_eq : e + e * (p - 1) = m := by
          rw [he]; zify [hp1]; ring
        let r_num : Fq[X] := (x.num - w ^ p * b₀) + w * q ^ (e * (p - 1)) * b₀
        have hr_dvd : q ∣ r_num := by
          refine dvd_add hq_dvd_diff ?_
          have hq_pow : q ∣ q ^ (e * (p - 1)) :=
            dvd_pow_self q (Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp he_pos)
              (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt))
          exact (hq_pow.mul_left w).mul_right b₀
        obtain ⟨r₁, hr₁⟩ := hr_dvd
        have ⟨d₁, hd₁⟩ := hqx
        have hd₁_ne : d₁ ≠ 0 := fun h0 ↦ x.denom_ne_zero (by simp [hd₁, h0])
        have hx'_eq : x' = algebraMap Fq[X] (RatFunc Fq) r₁ / algebraMap Fq[X] (RatFunc Fq) d₁ := by
          have hq_rat : algebraMap Fq[X] (RatFunc Fq) q ≠ 0 := RatFunc.algebraMap_ne_zero hq.ne_zero
          have hq_pe : (q ^ e) ^ p = q ^ m := by rw [← pow_mul, ← mul_comm p e, ← he]
          have hy_clear : y ^ p - y =
              algebraMap Fq[X] (RatFunc Fq) (w ^ p - w * q ^ (e * (p - 1))) /
                algebraMap Fq[X] (RatFunc Fq) (q ^ m) := by
            simp only [y, div_pow, ← map_pow, hq_pe]
            have hqep_rat : algebraMap Fq[X] (RatFunc Fq) (q ^ (e * (p - 1))) ≠ 0 :=
              RatFunc.algebraMap_ne_zero (pow_ne_zero _ hq.ne_zero)
            calc algebraMap Fq[X] (RatFunc Fq) (w ^ p) / algebraMap Fq[X] (RatFunc Fq) (q ^ m) -
                  algebraMap Fq[X] (RatFunc Fq) w / algebraMap Fq[X] (RatFunc Fq) (q ^ e)
                = algebraMap Fq[X] (RatFunc Fq) (w ^ p) / algebraMap Fq[X] (RatFunc Fq) (q ^ m) -
                    (algebraMap Fq[X] (RatFunc Fq) w *
                        algebraMap Fq[X] (RatFunc Fq) (q ^ (e * (p - 1)))) /
                      (algebraMap Fq[X] (RatFunc Fq) (q ^ e) *
                        algebraMap Fq[X] (RatFunc Fq) (q ^ (e * (p - 1)))) := by
                      rw [mul_div_mul_right _ _ hqep_rat]
              _ = _ := by
                  rw [← map_mul, ← map_mul, ← pow_add, hm_eq, div_sub_div_same, ← map_sub]
          have hx_r : x' =
              algebraMap Fq[X] (RatFunc Fq) r_num / algebraMap Fq[X] (RatFunc Fq) x.denom := by
            dsimp only [x']
            conv_lhs => left; rw [← RatFunc.num_div_denom x]
            rw [hy_clear, show x.denom = q ^ m * b₀ from hb₀_eq, map_mul]
            have hb₀_rat : algebraMap Fq[X] (RatFunc Fq) b₀ ≠ 0 :=
              RatFunc.algebraMap_ne_zero (fun h0 ↦ hqb₀ (by simp [h0]))
            conv_lhs => rhs; rw [← mul_div_mul_right _ _ hb₀_rat]
            rw [← map_mul, div_sub_div_same, ← map_mul, ← map_sub,
              show x.num - (w ^ p - w * q ^ (e * (p - 1))) * b₀ = r_num from by simp [r_num]; ring]
          rw [hx_r, hr₁, hd₁, map_mul, map_mul, mul_div_mul_left _ _ hq_rat]
        have hx'_dvd_d₁ : x'.denom ∣ d₁ := hx'_eq ▸ ratFunc_div_denom_dvd hd₁_ne
        have hx'_dvd_x : x'.denom ∣ x.denom := hx'_dvd_d₁.trans ⟨q, by rw [hd₁, mul_comm]⟩
        have hx'_deg_lt : x'.denom.natDegree < x.denom.natDegree := by
          have hd₁_lt : d₁.natDegree < x.denom.natDegree := by
            have hq_deg : 1 ≤ q.natDegree :=
              Polynomial.natDegree_pos_iff_degree_pos.mpr hq.degree_pos
            rw [hd₁, Polynomial.natDegree_mul hq.ne_zero hd₁_ne]
            omega
          exact (Polynomial.natDegree_le_of_dvd hx'_dvd_d₁ hd₁_ne).trans_lt hd₁_lt
        obtain ⟨x_red, H₁, hx_eq, hred_inf, hred_dvd, hred_ndvd, hH₁_dvd⟩ :=
          ih x'.denom.natDegree hx'_deg_lt x' rfl hx'_inf
        refine ⟨x_red, y + H₁, ?_, hred_inf, hred_dvd.trans hx'_dvd_x, hred_ndvd, ?_⟩
        · have hadd : (y + H₁) ^ p = y ^ p + H₁ ^ p := add_pow_char y H₁ p
          calc x = x' + (y ^ p - y) := by simp [x']
            _ = (x_red + (H₁ ^ p - H₁)) + (y ^ p - y) := by rw [hx_eq]
            _ = x_red + ((y + H₁) ^ p - (y + H₁)) := by rw [hadd]; ring
        · intro r hr hru
          have hsum_eq : y + H₁ =
              algebraMap Fq[X] (RatFunc Fq) (y.num * H₁.denom + y.denom * H₁.num) /
                algebraMap Fq[X] (RatFunc Fq) (y.denom * H₁.denom) := by
            conv_lhs => rw [← RatFunc.num_div_denom y, ← RatFunc.num_div_denom H₁]
            rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero y.denom_ne_zero)
              (RatFunc.algebraMap_ne_zero H₁.denom_ne_zero),
              ← map_mul, ← map_mul, ← map_mul, ← map_add]
          have hden_dvd : (y + H₁).denom ∣ y.denom * H₁.denom :=
            hsum_eq ▸ ratFunc_div_denom_dvd (mul_ne_zero y.denom_ne_zero H₁.denom_ne_zero)
          rcases hr.prime.dvd_mul.mp (hru.trans hden_dvd) with hry | hrH
          · have hy_dvd : y.denom ∣ q ^ e := ratFunc_div_denom_dvd hqe_ne
            exact (hr.prime.dvd_of_dvd_pow (hry.trans hy_dvd)).trans hqx
          · exact (hH₁_dvd r hr hrH).trans hx'_dvd_x
  exact hstrong x.denom.natDegree x rfl hx_inf

private lemma placeFieldTraceEval_ratFunc_of_not_dvd {k : Type*} [Field k]
    (x : RatFunc k) (a : k) (ha : ¬ (X - C a) ∣ x.denom) :
    x ∈ (TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)).integers ∧
      ExponentialSum.placeFieldTraceEval
          (TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)) x =
        x.num.eval a / x.denom.eval a := by
  set P := TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)
  have hxint : x ∈ P.integers := by
    rw [P.mem_integers_iff_ord_nonneg, ← not_lt, TauCeti.Place.ord_adicOfIrreducible_neg_iff]
    exact ha
  have hPdeg : P.degree = 1 := TauCeti.Place.degree_adicOfIrreducible_X_sub_C a
  have ha_eval : x.denom.eval a ≠ 0 := mt Polynomial.dvd_iff_isRoot.mpr ha
  have hxnum_int : algebraMap k[X] (RatFunc k) x.num ∈ P.integers := by
    rw [P.mem_integers_iff_ord_nonneg, TauCeti.Place.ord_adicOfIrreducible_algebraMap]
    exact Int.natCast_nonneg _
  have hxden_int : algebraMap k[X] (RatFunc k) x.denom ∈ P.integers := by
    rw [P.mem_integers_iff_ord_nonneg, TauCeti.Place.ord_adicOfIrreducible_algebraMap]
    exact Int.natCast_nonneg _
  have hmul_sub : (⟨x, hxint⟩ : P.integers) * ⟨algebraMap k[X] (RatFunc k) x.denom, hxden_int⟩ =
      ⟨algebraMap k[X] (RatFunc k) x.num, hxnum_int⟩ := by
    apply Subtype.ext
    change x * algebraMap k[X] (RatFunc k) x.denom = algebraMap k[X] (RatFunc k) x.num
    conv_lhs => left; rw [← RatFunc.num_div_denom x]
    exact div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero x.denom_ne_zero)
  have hres_mul := congrArg (IsLocalRing.residue P.integers) hmul_sub
  rw [map_mul, residue_adicOfIrreducible_poly x.num a,
    residue_adicOfIrreducible_poly x.denom a] at hres_mul
  have hres_den_ne : algebraMap k P.ResidueField (x.denom.eval a) ≠ 0 :=
    (_root_.map_ne_zero _).mpr ha_eval
  have hres_x : IsLocalRing.residue P.integers ⟨x, hxint⟩ =
      algebraMap k P.ResidueField (x.num.eval a / x.denom.eval a) := by
    rw [map_div₀]
    exact eq_div_of_mul_eq hres_den_ne hres_mul
  exact ⟨hxint, ExponentialSum.placeFieldTraceEval_eq_of_degree_eq_one hPdeg hxint _ hres_x⟩

private lemma rootSet_ncard_ge_sum_natDegree {Fq : Type*} [Field Fq] [Finite Fq]
    {g : Fq[X]} (hg : g ≠ 0) (T : Finset Fq[X])
    (hT : ∀ q ∈ T, q.Monic ∧ Irreducible q ∧ q ∣ g) :
    ∑ q ∈ T, q.natDegree ≤ (g.rootSet (AlgebraicClosure Fq)).ncard := by
  classical
  let L := AlgebraicClosure Fq
  let φ := algebraMap Fq L
  have hφ_inj : Function.Injective φ := φ.injective
  let R : Fq[X] → Finset L := fun q ↦ (q.map φ).roots.toFinset
  have hR_card : ∀ q ∈ T, (R q).card = q.natDegree := fun q hq ↦ by
    have hq_sep : (q.map φ).Separable := (PerfectField.separable_of_irreducible (hT q hq).2.1).map
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hq_sep),
      IsAlgClosed.card_roots_map_eq_natDegree_of_injective q hφ_inj]
  have hR_disj : Set.PairwiseDisjoint (T : Set Fq[X]) R := by
    intro q₁ hq₁ q₂ hq₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    have hm₁ := (hT q₁ hq₁).1
    have hi₁ := (hT q₁ hq₁).2.1
    have hm₂ := (hT q₂ hq₂).1
    have hi₂ := (hT q₂ hq₂).2.1
    have hcop : IsCoprime q₁ q₂ := hi₁.isCoprime_or_dvd q₂ |>.resolve_right fun hd ↦
      hne (Polynomial.eq_of_monic_of_associated hm₁ hm₂ (hi₁.associated_of_dvd hi₂ hd))
    obtain ⟨u, v, huv⟩ := hcop
    have hev := congrArg (Polynomial.eval a ∘ Polynomial.map φ) huv
    simp only [Function.comp_apply, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one] at hev
    have hr₁ : (q₁.map φ).eval a = 0 :=
      (Polynomial.mem_roots ((Polynomial.map_ne_zero_iff hφ_inj).mpr hi₁.ne_zero)).mp
        (Multiset.mem_toFinset.mp ha₁)
    have hr₂ : (q₂.map φ).eval a = 0 :=
      (Polynomial.mem_roots ((Polynomial.map_ne_zero_iff hφ_inj).mpr hi₂.ne_zero)).mp
        (Multiset.mem_toFinset.mp ha₂)
    rw [hr₁, hr₂, mul_zero, mul_zero, add_zero] at hev
    exact zero_ne_one hev
  have hR_sub : T.biUnion R ⊆ (g.map φ).roots.toFinset := by
    intro a ha
    rw [Finset.mem_biUnion] at ha
    obtain ⟨q, hq, haq⟩ := ha
    have ha_root : (q.map φ).eval a = 0 :=
      (Polynomial.mem_roots ((Polynomial.map_ne_zero_iff hφ_inj).mpr (hT q hq).2.1.ne_zero)).mp
        (Multiset.mem_toFinset.mp haq)
    obtain ⟨c, hc⟩ := (hT q hq).2.2
    have hg_ne : g.map φ ≠ 0 := (Polynomial.map_ne_zero_iff hφ_inj).mpr hg
    refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg_ne).mpr ?_)
    rw [Polynomial.IsRoot, hc, Polynomial.map_mul, Polynomial.eval_mul, ha_root, zero_mul]
  have hncard : (g.rootSet L).ncard = (g.map φ).roots.toFinset.card := by
    rw [Polynomial.rootSet_def, Set.ncard_coe_finset]
  rw [hncard]
  calc ∑ q ∈ T, q.natDegree
      = ∑ q ∈ T, (R q).card := Finset.sum_congr rfl fun q hq ↦ (hR_card q hq).symm
    _ = (T.biUnion R).card := (Finset.card_biUnion hR_disj).symm
    _ ≤ (g.map φ).roots.toFinset.card := Finset.card_le_card hR_sub

/-- Pointwise evaluation of a fraction `u / v` of polynomials at `ξ` with `v.eval ξ ≠ 0`. -/
private lemma eval_ratFunc_div_eq {k : Type*} [Field k] {u v : k[X]} (hv : v ≠ 0) (ξ : k)
    (hvξ : v.eval ξ ≠ 0) :
    RatFunc.eval (RingHom.id k) ξ
        (algebraMap k[X] (RatFunc k) u / algebraMap k[X] (RatFunc k) v) =
      u.eval ξ / v.eval ξ := by
  set z : RatFunc k := algebraMap k[X] (RatFunc k) u / algebraMap k[X] (RatFunc k) v
  have hnot_z : ¬ (X - C ξ) ∣ z.denom := fun hd ↦
    hvξ (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (hd.trans (ratFunc_div_denom_dvd hv))
      (by simp))
  have hden_nz : z.denom.eval ξ ≠ 0 := mt Polynomial.dvd_iff_isRoot.mpr hnot_z
  have hmul : z * algebraMap k[X] (RatFunc k) v = algebraMap k[X] (RatFunc k) u :=
    div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero hv)
  have hev := congrArg (RatFunc.eval (RingHom.id k) ξ) hmul
  rw [RatFunc.eval_mul (RingHom.id k) ξ (by simpa using hden_nz) (by simp),
    RatFunc.eval_algebraMap, RatFunc.eval_algebraMap] at hev
  simp only [Polynomial.eval₂_id] at hev
  exact eq_div_of_mul_eq hvξ hev

private lemma eval_ratFunc_pow_sub_self {k : Type*} [Field k] {p : ℕ}
    (H : RatFunc k) (ξ : k) (hden_nz : H.denom.eval ξ ≠ 0) :
    (H ^ p - H).denom.eval ξ ≠ 0 ∧
      RatFunc.eval (RingHom.id k) ξ (H ^ p - H) =
        (RatFunc.eval (RingHom.id k) ξ H) ^ p - RatFunc.eval (RingHom.id k) ξ H := by
  have hHp_den : (H ^ p).denom ∣ H.denom ^ p := by
    have hp_eq : H ^ p = algebraMap k[X] (RatFunc k) (H.num ^ p) /
        algebraMap k[X] (RatFunc k) (H.denom ^ p) := by
      conv_lhs => rw [← RatFunc.num_div_denom H, div_pow, ← map_pow, ← map_pow]
    exact hp_eq ▸ ratFunc_div_denom_dvd (pow_ne_zero p H.denom_ne_zero)
  have hHp_nz : (H ^ p).denom.eval ξ ≠ 0 := fun h0 ↦
    (pow_ne_zero p hden_nz) (by
      simpa [Polynomial.eval_pow] using Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hHp_den h0)
  have hev_Hp : RatFunc.eval (RingHom.id k) ξ (H ^ p) =
      (RatFunc.eval (RingHom.id k) ξ H) ^ p := by
    have hmul : H ^ p * algebraMap k[X] (RatFunc k) (H.denom ^ p) =
        algebraMap k[X] (RatFunc k) (H.num ^ p) := by
      conv_lhs => left; rw [← RatFunc.num_div_denom H, div_pow, ← map_pow, ← map_pow]
      exact div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero (pow_ne_zero p H.denom_ne_zero))
    have hev := congrArg (RatFunc.eval (RingHom.id k) ξ) hmul
    rw [RatFunc.eval_mul (RingHom.id k) ξ (by simpa using hHp_nz)
        (by rw [RatFunc.denom_algebraMap, Polynomial.eval₂_one]; exact one_ne_zero),
      RatFunc.eval_algebraMap, RatFunc.eval_algebraMap] at hev
    have hev' : RatFunc.eval (RingHom.id k) ξ (H ^ p) * (H.denom.eval ξ) ^ p =
        (H.num.eval ξ) ^ p := by
      simpa [Polynomial.eval_pow] using hev
    rw [eq_div_of_mul_eq (pow_ne_zero p hden_nz) hev',
      RatFunc.eval, Polynomial.eval₂_id, Polynomial.eval₂_id, div_pow]
  have hneg_eq :
      -H = algebraMap k[X] (RatFunc k) (-H.num) / algebraMap k[X] (RatFunc k) H.denom := by
    conv_lhs => rw [← RatFunc.num_div_denom H]
    rw [← neg_div, ← map_neg]
  have hneg_dvd : (-H).denom ∣ H.denom := hneg_eq ▸ ratFunc_div_denom_dvd H.denom_ne_zero
  have hneg_den_nz : (-H).denom.eval ξ ≠ 0 := fun h0 ↦
    hden_nz (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hneg_dvd h0)
  have hden_sub : (H ^ p - H).denom.eval ξ ≠ 0 := by
    rw [sub_eq_add_neg]
    intro h0
    have hmul0 : ((H ^ p).denom * (-H).denom).eval ξ = 0 :=
      Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_add_dvd _ _) h0
    rw [Polynomial.eval_mul] at hmul0
    exact (mul_eq_zero.mp hmul0).elim hHp_nz hneg_den_nz
  refine ⟨hden_sub, ?_⟩
  have hzero := congrArg (RatFunc.eval (RingHom.id k) ξ) (neg_add_cancel H)
  rw [RatFunc.eval_add (RingHom.id k) ξ (by simpa using hneg_den_nz) (by simpa using hden_nz),
    RatFunc.eval_zero] at hzero
  have hev_neg : RatFunc.eval (RingHom.id k) ξ (-H) = -RatFunc.eval (RingHom.id k) ξ H :=
    eq_neg_of_add_eq_zero_left hzero
  rw [sub_eq_add_neg, RatFunc.eval_add (RingHom.id k) ξ
    (by simpa using hHp_nz) (by simpa using hneg_den_nz), hev_neg, hev_Hp, ← sub_eq_add_neg]

private lemma ratFunc_artinSchreier_normal_form (p : ℕ) [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Finite Fq] [CharP Fq p] {f g : Fq[X]} (hg : g ≠ 0) (hdeg : f.natDegree ≤ g.natDegree)
    (hnot : ¬ ∃ H : RatFunc (AlgebraicClosure Fq),
      RatFunc.liftFieldHom (algebraMap Fq (AlgebraicClosure Fq))
        (algebraMap Fq[X] (RatFunc Fq) f / algebraMap Fq[X] (RatFunc Fq) g) = H ^ p - H) :
    ∃ (c_inf : Fq) (x_red H₀ : RatFunc Fq),
      let f₀ : Fq[X] := f - C c_inf * g
      let x₀ : RatFunc Fq := algebraMap Fq[X] (RatFunc Fq) f₀ / algebraMap Fq[X] (RatFunc Fq) g
      x_red ≠ 0 ∧ x₀ = x_red + (H₀ ^ p - H₀) ∧
        (TauCeti.Place.infty Fq).valuation x_red < 1 ∧
        x₀.denom ∣ g ∧ x_red.denom ∣ g ∧
        (∀ q : Fq[X], Irreducible q → q ∣ x_red.denom → ¬ p ∣ multiplicity q x_red.denom) ∧
        (∀ q : Fq[X], Irreducible q → q ∣ H₀.denom → q ∣ g) := by
  let c_inf : Fq := if f.natDegree = g.natDegree then f.leadingCoeff / g.leadingCoeff else 0
  let f₀ : Fq[X] := f - C c_inf * g
  let x₀ : RatFunc Fq := algebraMap Fq[X] (RatFunc Fq) f₀ / algebraMap Fq[X] (RatFunc Fq) g
  have hx₀_eq : x₀ = algebraMap Fq[X] (RatFunc Fq) f / algebraMap Fq[X] (RatFunc Fq) g -
      RatFunc.C c_inf := by
    simp only [x₀, f₀, map_sub, map_mul, RatFunc.algebraMap_C]
    rw [sub_div, mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero hg)]
  have hf₀_lt : f₀ = 0 ∨ f₀.natDegree < g.natDegree := by
    by_cases hf0 : f = 0
    · left; simp [f₀, hf0, c_inf]
    · by_cases hdeq : f.natDegree = g.natDegree
      · have hg1 : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg
        have hc_def : c_inf = f.leadingCoeff / g.leadingCoeff := by simp [c_inf, hdeq]
        by_cases hf₀0 : f₀ = 0
        · exact Or.inl hf₀0
        · right
          have hcm_deg : (C c_inf * g).natDegree ≤ g.natDegree := by
            by_cases hc0 : c_inf = 0 <;> simp [hc0, Polynomial.natDegree_C_mul]
          have hf₀_le : f₀.natDegree ≤ g.natDegree :=
            (Polynomial.natDegree_sub_le _ _).trans (max_le hdeq.le hcm_deg)
          have hcoeff_top : f₀.coeff g.natDegree = 0 := by
            simp only [f₀, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
            rw [← hdeq, Polynomial.coeff_natDegree, hdeq, Polynomial.coeff_natDegree, hc_def,
              div_mul_cancel₀ _ hg1, sub_self]
          have hne_deg : f₀.natDegree ≠ g.natDegree := fun heq ↦ by
            have hnz : f₀.coeff f₀.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf₀0
            rw [heq] at hnz
            exact hnz hcoeff_top
          omega
      · right
        have hci : c_inf = 0 := by simp [c_inf, hdeq]
        simp only [f₀, hci, map_zero, zero_mul, sub_zero]
        omega
  have hx₀_den : x₀.denom ∣ g := ratFunc_div_denom_dvd hg
  obtain ⟨x_red, H₀, hx₀_red, hred_inf, hred_dvd_x₀, hred_ndvd, hH₀_dvd⟩ :=
    reduce_ratFunc_artinSchreier p x₀ (valuation_infty_lt_one_div hg hf₀_lt)
  have hx_red_ne : x_red ≠ 0 := by
    intro h0
    rw [h0, zero_add] at hx₀_red
    let L := AlgebraicClosure Fq
    let ι : Fq →+* L := algebraMap Fq L
    let Φ : RatFunc Fq →+* RatFunc L := RatFunc.liftFieldHom ι
    have hdeg_p : (X ^ p - X - C (ι c_inf) : L[X]).degree ≠ 0 := by
      have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
      have hsub : (X + C (ι c_inf) : L[X]).degree < (X ^ p : L[X]).degree := by
        rw [Polynomial.degree_X_pow]
        rcases eq_or_ne (ι c_inf) 0 with hc0 | hcne
        · simpa [hc0] using (by exact_mod_cast hp1 : (1 : WithBot ℕ) < p)
        · rw [Polynomial.degree_X_add_C]; exact_mod_cast hp1
      rw [show (X ^ p - X - C (ι c_inf) : L[X]) = X ^ p - (X + C (ι c_inf)) by ring,
        Polynomial.degree_sub_eq_left_of_degree_lt hsub, Polynomial.degree_X_pow]
      exact_mod_cast (Fact.out : p.Prime).ne_zero
    obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_root (X ^ p - X - C (ι c_inf) : L[X]) hdeg_p
    have hγ_eq : γ ^ p - γ = ι c_inf := by
      simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hγ
      exact hγ
    have _ : CharP L p := charP_of_injective_algebraMap ι.injective p
    have _ : CharP (RatFunc L) p := charP_of_injective_algebraMap RatFunc.C_injective p
    have hpow_add : (Φ H₀ + RatFunc.C γ) ^ p = (Φ H₀) ^ p + (RatFunc.C γ) ^ p :=
      add_pow_char (Φ H₀) (RatFunc.C γ) p
    refine hnot ⟨Φ H₀ + RatFunc.C γ, ?_⟩
    have hfg_eq : algebraMap Fq[X] (RatFunc Fq) f / algebraMap Fq[X] (RatFunc Fq) g =
        RatFunc.C c_inf + (H₀ ^ p - H₀) := by
      rw [← hx₀_red, hx₀_eq]; ring
    rw [hfg_eq, map_add, map_sub, map_pow, RatFunc.liftFieldHom_C, hpow_add, ← hγ_eq,
      map_sub, map_pow]
    ring
  exact ⟨c_inf, x_red, H₀, hx_red_ne, hx₀_red, hred_inf, hx₀_den,
    hred_dvd_x₀.trans hx₀_den, hred_ndvd, fun q hq hqd ↦ (hH₀_dvd q hq hqd).trans hx₀_den⟩

private lemma place_deg_and_root_bounds {Fq : Type*} [Field Fq] [Finite Fq]
    {x_red : RatFunc Fq} {g : Fq[X]} (hg : g ≠ 0)
    (hred_inf : (TauCeti.Place.infty Fq).valuation x_red < 1)
    (hx_red_ne : x_red ≠ 0) (hred_dvd_g : x_red.denom ∣ g)
    (S_red : Finset (TauCeti.Place Fq (RatFunc Fq)))
    (hmem_S : ∀ P, P ∈ S_red ↔ P.ord x_red < 0)
    (U_0 : Finset Fq)
    (hU₀ : ∀ ξ, ξ ∈ U_0 ↔ g.eval ξ = 0 ∧
      TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C ξ) ∉ S_red) :
    let m : TauCeti.Place Fq (RatFunc Fq) → ℕ := fun P ↦ (-P.ord x_red).toNat
    ∑ P ∈ S_red, m P * P.degree ≤ g.natDegree ∧
      ∑ P ∈ S_red, P.degree + U_0.card ≤ (g.rootSet (AlgebraicClosure Fq)).ncard := by
  classical
  intro m
  have hex_q : ∀ P ∈ S_red, ∃ q : Fq[X], ∃ hqi : Irreducible q,
      q.Monic ∧ P = TauCeti.Place.adicOfIrreducible hqi := fun P hP ↦ by
    have hneg : P.ord x_red < 0 := (hmem_S P).mp hP
    rcases TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible P with rfl | ⟨q, hq, rfl⟩
    · have := TauCeti.Place.ord_infty x_red ▸ hneg
      have := (TauCeti.Place.valuation_infty_lt_one_iff hx_red_ne).mp hred_inf
      omega
    · set q' := q * Polynomial.C q.leadingCoeff⁻¹
      have hunit : IsUnit (Polynomial.C q.leadingCoeff⁻¹ : Fq[X]) :=
        Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr
          (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq.ne_zero)))
      have hass : Associated q' q := ⟨hunit.unit⁻¹, by simp [q', mul_assoc]⟩
      have hq'm : q'.Monic := Polynomial.monic_mul_leadingCoeff_inv hq.ne_zero
      have hq'i : Irreducible q' := hass.symm.irreducible hq
      exact ⟨q', hq'i, hq'm, (TauCeti.Place.adicOfIrreducible_eq_adicOfIrreducible_iff hq hq'i).mpr
        hass.symm⟩
  choose qOf hqOf_irred hqOf_monic hqOf_eq using hex_q
  have hq_dvd_red : ∀ P (hP : P ∈ S_red), qOf P hP ∣ x_red.denom := fun P hP ↦ by
    have hneg : P.ord x_red < 0 := (hmem_S P).mp hP
    rwa [hqOf_eq P hP, TauCeti.Place.ord_adicOfIrreducible_neg_iff] at hneg
  have hprod_dvd : (∏ P ∈ S_red.attach, qOf P.val P.property ^ m P.val) ∣ x_red.denom := by
    refine Finset.prod_dvd_of_isRelPrime ?_ ?_
    · intro P₁ _ P₂ _ hne
      have hq_ne : qOf P₁.val P₁.property ≠ qOf P₂.val P₂.property :=
          fun h ↦ (fun hP ↦ hne (Subtype.ext hP)) <| by
        rw [hqOf_eq P₁.val P₁.property, hqOf_eq P₂.val P₂.property]
        exact (TauCeti.Place.adicOfIrreducible_eq_adicOfIrreducible_iff _ _).mpr (by rw [h])
      have hcop : IsCoprime (qOf P₁.val P₁.property) (qOf P₂.val P₂.property) :=
        (hqOf_irred P₁.val P₁.property).isCoprime_or_dvd _ |>.resolve_right fun hd ↦
          hq_ne (Polynomial.eq_of_monic_of_associated (hqOf_monic P₁.val P₁.property)
            (hqOf_monic P₂.val P₂.property) ((hqOf_irred P₁.val P₁.property).associated_of_dvd
              (hqOf_irred P₂.val P₂.property) hd))
      exact hcop.pow.isRelPrime
    · intro P _
      have hqm : (TauCeti.Place.adicOfIrreducible (hqOf_irred P.val P.property)).ord x_red =
          -(multiplicity (qOf P.val P.property) x_red.denom : ℤ) := by
        rw [TauCeti.Place.ord_adicOfIrreducible]
        have hnot : ¬ qOf P.val P.property ∣ x_red.num :=
            fun hqn ↦ (hqOf_irred P.val P.property).not_isUnit
          (x_red.isCoprime_num_denom.isUnit_of_dvd' hqn (hq_dvd_red P.val P.property))
        rw [multiplicity_eq_zero_of_not_dvd hnot]
        simp
      have hm_eq : m P.val = multiplicity (qOf P.val P.property) x_red.denom := by
        dsimp only [m]
        rw [← hqOf_eq P.val P.property] at hqm
        rw [hqm, neg_neg, Int.toNat_natCast]
      rw [hm_eq]
      exact pow_multiplicity_dvd _ _
  have hsum_m_deg : ∑ P ∈ S_red, m P * P.degree ≤ g.natDegree := by
    have hdeg_prod := Polynomial.natDegree_le_of_dvd hprod_dvd x_red.denom_ne_zero
    rw [Polynomial.natDegree_prod _ _ fun P _ ↦
      pow_ne_zero _ (hqOf_irred P.val P.property).ne_zero] at hdeg_prod
    have hterm : ∑ P ∈ S_red.attach, (qOf P.val P.property ^ m P.val).natDegree =
        ∑ P ∈ S_red, m P * P.degree := by
      rw [← Finset.sum_coe_sort S_red]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      have hdeg_P : (qOf P.val P.property).natDegree = P.val.degree := by
        have h := congrArg TauCeti.Place.degree (hqOf_eq P.val P.property)
        rw [TauCeti.Place.degree_adicOfIrreducible] at h
        exact h.symm
      rw [Polynomial.natDegree_pow' (pow_ne_zero _
        (Polynomial.leadingCoeff_ne_zero.mpr (hqOf_irred P.val P.property).ne_zero)), hdeg_P]
    rw [hterm] at hdeg_prod
    exact hdeg_prod.trans (Polynomial.natDegree_le_of_dvd hred_dvd_g hg)
  refine ⟨hsum_m_deg, ?_⟩
  let _ : DecidableEq Fq := Classical.decEq Fq
  let T_lin : Finset Fq[X] := U_0.image (fun ξ ↦ Polynomial.X - Polynomial.C ξ)
  let T_red : Finset Fq[X] := S_red.attach.image (fun P ↦ qOf P.val P.property)
  have hdisj_T : Disjoint T_red T_lin := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [T_red, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hq1
    simp only [T_lin, Finset.mem_image] at hq2
    obtain ⟨P, hP, rfl⟩ := hq1
    obtain ⟨ξ, hξ, heq⟩ := hq2
    have hP_eq : P = TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C ξ) := by
      rw [hqOf_eq P hP]
      exact (TauCeti.Place.adicOfIrreducible_eq_adicOfIrreducible_iff _ _).mpr (by rw [heq])
    exact ((hU₀ ξ).mp hξ).2 (hP_eq ▸ hP)
  have hsub := rootSet_ncard_ge_sum_natDegree hg (T_red ∪ T_lin) fun q hq ↦ by
    rcases Finset.mem_union.mp hq with h1 | h2
    · simp only [T_red, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at h1
      obtain ⟨P, hP, rfl⟩ := h1
      exact ⟨hqOf_monic P hP, hqOf_irred P hP, (hq_dvd_red P hP).trans hred_dvd_g⟩
    · simp only [T_lin, Finset.mem_image] at h2
      obtain ⟨ξ, hξ, rfl⟩ := h2
      exact ⟨Polynomial.monic_X_sub_C ξ, Polynomial.irreducible_X_sub_C ξ,
        Polynomial.dvd_iff_isRoot.mpr ((hU₀ ξ).mp hξ).1⟩
  rw [Finset.sum_union hdisj_T] at hsub
  have hT_red_sum : ∑ q ∈ T_red, q.natDegree = ∑ P ∈ S_red, P.degree := by
    dsimp only [T_red]
    rw [Finset.sum_image (g := fun P : S_red ↦ qOf P.val P.property)]
    · have hattach : ∑ P ∈ S_red.attach, (qOf P.val P.property).natDegree =
          ∑ P ∈ S_red.attach, P.val.degree := by
        refine Finset.sum_congr rfl fun P _ ↦ ?_
        have h := congrArg TauCeti.Place.degree (hqOf_eq P.val P.property)
        rw [TauCeti.Place.degree_adicOfIrreducible] at h
        exact h.symm
      rw [hattach]
      exact Finset.sum_attach S_red fun P ↦ P.degree
    · intro P₁ _ P₂ _ heq
      dsimp only at heq
      apply Subtype.ext
      rw [hqOf_eq P₁.val P₁.property, hqOf_eq P₂.val P₂.property]
      exact (TauCeti.Place.adicOfIrreducible_eq_adicOfIrreducible_iff _ _).mpr (by rw [heq])
  have hT_lin_sum : ∑ q ∈ T_lin, q.natDegree = U_0.card := by
    dsimp only [T_lin]
    rw [Finset.sum_image (g := fun ξ ↦ (Polynomial.X - Polynomial.C ξ : Fq[X]))]
    · simp
    · intro ξ₁ _ ξ₂ _ heq
      simpa using congrArg (fun r : Fq[X] ↦ r.coeff 0) heq
  linarith

/-- **Moreno–Moreno exponential sum bound for rational functions over finite fields**: for
`f, g : Fq[X]` with `g ≠ 0` and `deg f ≤ deg g` such that `f / g` is not of the form `H ^ p - H`
over `AlgebraicClosure Fq`,
$$
  \left\| \sum_{\substack{\xi \in \mathbb{F}_q \\ g(\xi) \neq 0}}
    \psi_0\!\left(\frac{f(\xi)}{g(\xi)}\right) \right\| \le (\deg g + s - 2)\sqrt{q} + 1,
$$
where `s = (g.rootSet (AlgebraicClosure Fq)).ncard` is the number of distinct roots of `g` in the
algebraic closure. -/
theorem norm_sum_traceAddChar_ratFunc_le (p : ℕ) [Fact p.Prime] (Fq : Type*)
    [Field Fq] [Fintype Fq] [DecidableEq Fq] [CharP Fq p] {f g : Fq[X]} (hg : g ≠ 0)
    (hdeg : f.natDegree ≤ g.natDegree)
    (hnot : ¬ ∃ H : RatFunc (AlgebraicClosure Fq),
      RatFunc.liftFieldHom (algebraMap Fq (AlgebraicClosure Fq))
        (algebraMap Fq[X] (RatFunc Fq) f / algebraMap Fq[X] (RatFunc Fq) g) = H ^ p - H) :
    ‖∑ x ∈ Finset.univ.filter (fun ξ : Fq ↦ g.eval ξ ≠ 0),
        (FiniteField.traceAddChar p Fq (f.eval x / g.eval x) : ℂ)‖ ≤
      ((g.natDegree : ℝ) + ((g.rootSet (AlgebraicClosure Fq)).ncard : ℝ) - 2) *
        Real.sqrt (Fintype.card Fq) + 1 := by
  classical
  obtain ⟨c_inf, x_red, H₀, hx_red_ne, hx₀_red, hred_inf, hx₀_den, hred_dvd_g, hred_ndvd,
    hH₀_dvd_g⟩ := ratFunc_artinSchreier_normal_form p hg hdeg hnot
  let f₀ : Fq[X] := f - C c_inf * g
  have hK := TauCeti.IsFunctionField.ratFunc Fq
  have hex := TauCeti.isIntegrallyClosedIn_ratFunc (k := Fq)
  let S_red : Finset (TauCeti.Place Fq (RatFunc Fq)) :=
    (TauCeti.Place.finite_setOf_degree_le hK x_red.denom.natDegree).toFinset.filter
      (fun P ↦ P.ord x_red < 0)
  have hmem_S : ∀ P : TauCeti.Place Fq (RatFunc Fq), P ∈ S_red ↔ P.ord x_red < 0 := fun P ↦ by
    simp only [S_red, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      and_iff_right_iff_imp]
    intro hord
    rcases TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible P with rfl | ⟨q, hq, rfl⟩
    · have h0 := (TauCeti.Place.ord_infty x_red).symm ▸ hord
      have hint := (TauCeti.Place.valuation_infty_lt_one_iff hx_red_ne).mp hred_inf
      omega
    · have hqd : q ∣ x_red.denom := (TauCeti.Place.ord_adicOfIrreducible_neg_iff hq).mp hord
      rw [TauCeti.Place.degree_adicOfIrreducible]
      exact Polynomial.natDegree_le_of_dvd hqd x_red.denom_ne_zero
  have hS_ne : S_red.Nonempty := by
    have hnu : ¬ IsUnit x_red.denom := fun hu ↦ by
      have hint := (TauCeti.Place.valuation_infty_lt_one_iff hx_red_ne).mp hred_inf
      rw [RatFunc.intDegree, Polynomial.natDegree_eq_zero_of_isUnit hu] at hint
      omega
    obtain ⟨q, hq, hqd⟩ := WfDvdMonoid.exists_irreducible_factor hnu x_red.denom_ne_zero
    exact ⟨TauCeti.Place.adicOfIrreducible hq,
      (hmem_S _).mpr ((TauCeti.Place.ord_adicOfIrreducible_neg_iff hq).mpr hqd)⟩
  let m : TauCeti.Place Fq (RatFunc Fq) → ℕ := fun P ↦ (-P.ord x_red).toNat
  have hm_ord : ∀ P ∈ S_red, P.ord x_red = -(m P : ℤ) := fun P hP ↦ by
    have hneg : P.ord x_red < 0 := (hmem_S P).mp hP
    dsimp only [m]; rw [Int.toNat_of_nonneg (by omega)]; ring
  have hm_prime : ∀ P ∈ S_red, ¬ p ∣ m P := fun P hP ↦ by
    have hneg : P.ord x_red < 0 := (hmem_S P).mp hP
    rcases TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible P with rfl | ⟨q, hq, rfl⟩
    · have h0 := TauCeti.Place.ord_infty x_red ▸ hneg
      have hint := (TauCeti.Place.valuation_infty_lt_one_iff hx_red_ne).mp hred_inf
      omega
    · have hqd : q ∣ x_red.denom := (TauCeti.Place.ord_adicOfIrreducible_neg_iff hq).mp hneg
      have hord_q : (TauCeti.Place.adicOfIrreducible hq).ord x_red =
          -(multiplicity q x_red.denom : ℤ) := by
        rw [TauCeti.Place.ord_adicOfIrreducible hq]
        have hnot : ¬ q ∣ x_red.num := fun hqn ↦
          hq.not_isUnit (x_red.isCoprime_num_denom.isUnit_of_dvd' hqn hqd)
        rw [multiplicity_eq_zero_of_not_dvd hnot]; simp
      have hm_eq : m (TauCeti.Place.adicOfIrreducible hq) = multiplicity q x_red.denom := by
        dsimp only [m]; rw [hord_q, neg_neg, Int.toNat_natCast]
      exact hm_eq ▸ hred_ndvd q hq hqd
  have hreg : ∀ P : TauCeti.Place Fq (RatFunc Fq), P ∉ S_red → x_red ∈ P.integers := fun P hP ↦ by
    rw [P.mem_integers_iff_ord_nonneg, ← not_lt]; exact mt (hmem_S P).mpr hP
  have hbw :=
    norm_sum_traceAddChar_placeFieldTraceEval_le p hK hex S_red m hS_ne hm_ord hm_prime hreg
  rw [TauCeti.genus_ratFunc, Nat.card_eq_fintype_card] at hbw
  let G_nz : Finset Fq := Finset.univ.filter (fun ξ : Fq ↦ g.eval ξ ≠ 0)
  let U_0 : Finset Fq := Finset.univ.filter (fun ξ : Fq ↦
    g.eval ξ = 0 ∧ TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C ξ) ∉ S_red)
  obtain ⟨hsum_m_deg, hroot_sum⟩ := place_deg_and_root_bounds hg hred_inf hx_red_ne hred_dvd_g
    S_red hmem_S U_0 (fun ξ ↦ by simp [U_0])
  let A_deg1 := (finite_setOf_degree_eq_one hK).toFinset.filter (· ∉ S_red)
  let Pinf := TauCeti.Place.infty Fq
  have hPinf_mem : Pinf ∈ A_deg1 := by
    rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨TauCeti.Place.degree_infty Fq, fun hS ↦ ?_⟩
    have hneg := (hmem_S Pinf).mp hS
    have h0 := TauCeti.Place.ord_infty x_red ▸ hneg
    have hint := (TauCeti.Place.valuation_infty_lt_one_iff hx_red_ne).mp hred_inf
    omega
  let SG_nz := G_nz.image
    (fun ξ ↦ TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C ξ))
  let SU_0 := U_0.image (fun ξ ↦ TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C ξ))
  have hA_split : A_deg1 = insert Pinf (SG_nz ∪ SU_0) := by
    ext P
    simp only [A_deg1, SG_nz, SU_0, G_nz, U_0, Finset.mem_filter, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨hdeg1, hnotS⟩
      rcases TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C hdeg1 with rfl | ⟨ξ, rfl⟩
      · exact Or.inl rfl
      · by_cases hg0 : g.eval ξ = 0
        · exact Or.inr (Or.inr ⟨ξ, ⟨hg0, hnotS⟩, rfl⟩)
        · exact Or.inr (Or.inl ⟨ξ, hg0, rfl⟩)
    · rintro (rfl | ⟨ξ, hnz, rfl⟩ | ⟨ξ, ⟨_, hnotS⟩, rfl⟩)
      · exact (Finset.mem_filter.mp hPinf_mem).elim fun h1 h2 ↦
          ⟨by simpa [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using h1, h2⟩
      · refine ⟨TauCeti.Place.degree_adicOfIrreducible_X_sub_C ξ, fun hS ↦ ?_⟩
        have hneg := (hmem_S _).mp hS
        rw [TauCeti.Place.ord_adicOfIrreducible_neg_iff] at hneg
        exact hnz (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (hneg.trans hred_dvd_g) (by simp))
      · exact ⟨TauCeti.Place.degree_adicOfIrreducible_X_sub_C ξ, hnotS⟩
  have hPinf_not_mem : Pinf ∉ SG_nz ∪ SU_0 := by
    simp only [SG_nz, SU_0, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
    dsimp only [Pinf]
    exact ⟨fun ξ _ h ↦ TauCeti.Place.adicOfIrreducible_ne_infty _ h,
      fun ξ _ h ↦ TauCeti.Place.adicOfIrreducible_ne_infty _ h⟩
  have hSG_disj : Disjoint SG_nz SU_0 := by
    rw [Finset.disjoint_left]
    intro P h1 h2
    simp only [SG_nz, SU_0, G_nz, U_0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h2
    obtain ⟨ξ₁, hnz, rfl⟩ := h1
    obtain ⟨ξ₂, ⟨h0, _⟩, heq⟩ := h2
    exact hnz (TauCeti.Place.adicOfIrreducible_X_sub_C_injective heq.symm ▸ h0)
  have hsum_A : ∑ P ∈ A_deg1,
        (FiniteField.traceAddChar p Fq (placeFieldTraceEval P x_red) : ℂ) =
      (FiniteField.traceAddChar p Fq (placeFieldTraceEval Pinf x_red) : ℂ) +
        ∑ P ∈ SG_nz, (FiniteField.traceAddChar p Fq (placeFieldTraceEval P x_red) : ℂ) +
        ∑ P ∈ SU_0, (FiniteField.traceAddChar p Fq (placeFieldTraceEval P x_red) : ℂ) := by
    rw [hA_split, Finset.sum_insert hPinf_not_mem, Finset.sum_union hSG_disj]; ring
  have hnorm_G : ‖∑ P ∈ SG_nz,
        (FiniteField.traceAddChar p Fq (placeFieldTraceEval P x_red) : ℂ)‖ ≤
      (((-2 : ℤ) + ∑ P ∈ S_red, ((m P : ℤ) + 1) * (P.degree : ℤ) : ℤ) : ℝ) *
        Real.sqrt (Fintype.card Fq) + 1 + (U_0.card : ℝ) := by
    have hsplit : ∑ P ∈ SG_nz,
          (FiniteField.traceAddChar p Fq (placeFieldTraceEval P x_red) : ℂ) =
        ∑ P ∈ A_deg1, (FiniteField.traceAddChar p Fq (placeFieldTraceEval P x_red) : ℂ) -
          (FiniteField.traceAddChar p Fq (placeFieldTraceEval Pinf x_red) : ℂ) -
          ∑ P ∈ SU_0, (FiniteField.traceAddChar p Fq (placeFieldTraceEval P x_red) : ℂ) := by
      rw [hsum_A]; ring
    rw [hsplit]
    have htri₁ := norm_sub_le
      (∑ P ∈ A_deg1, (FiniteField.traceAddChar p Fq (placeFieldTraceEval P x_red) : ℂ) -
        (FiniteField.traceAddChar p Fq (placeFieldTraceEval Pinf x_red) : ℂ))
      (∑ P ∈ SU_0, (FiniteField.traceAddChar p Fq (placeFieldTraceEval P x_red) : ℂ))
    have htri₂ := norm_sub_le
      (∑ P ∈ A_deg1, (FiniteField.traceAddChar p Fq (placeFieldTraceEval P x_red) : ℂ))
      (FiniteField.traceAddChar p Fq (placeFieldTraceEval Pinf x_red) : ℂ)
    have hunit_inf : ‖(FiniteField.traceAddChar p Fq (placeFieldTraceEval Pinf x_red) : ℂ)‖ = 1 :=
      FiniteField.norm_traceAddChar p _
    have hnorm_U0 : ‖∑ P ∈ SU_0,
        (FiniteField.traceAddChar p Fq (placeFieldTraceEval P x_red) : ℂ)‖ ≤ (U_0.card : ℝ) := by
      calc ‖∑ P ∈ SU_0, (FiniteField.traceAddChar p Fq (placeFieldTraceEval P x_red) : ℂ)‖
          ≤ ∑ P ∈ SU_0, ‖(FiniteField.traceAddChar p Fq (placeFieldTraceEval P x_red) : ℂ)‖ :=
            norm_sum_le _ _
        _ = ∑ _ ∈ SU_0, (1 : ℝ) :=
            Finset.sum_congr rfl fun _ _ ↦ FiniteField.norm_traceAddChar p _
        _ = (SU_0.card : ℝ) := by simp
        _ ≤ (U_0.card : ℝ) := by exact_mod_cast Finset.card_image_le
    rw [show (2 * ((0 : ℕ) : ℤ) - 2 : ℤ) = -2 from rfl] at hbw
    linarith
  have hsum_eval_eq : ∑ ξ ∈ G_nz,
        (FiniteField.traceAddChar p Fq (f.eval ξ / g.eval ξ) : ℂ) =
      (FiniteField.traceAddChar p Fq c_inf : ℂ) *
        ∑ P ∈ SG_nz, (FiniteField.traceAddChar p Fq (placeFieldTraceEval P x_red) : ℂ) := by
    rw [Finset.mul_sum, Finset.sum_image (fun _ _ _ _ h ↦
      TauCeti.Place.adicOfIrreducible_X_sub_C_injective h)]
    refine Finset.sum_congr rfl fun ξ hξ ↦ ?_
    have hξ_nz : g.eval ξ ≠ 0 := (Finset.mem_filter.mp hξ).2
    have hdvd_not : ¬ (Polynomial.X - Polynomial.C ξ) ∣ g := fun hd ↦
      hξ_nz (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hd (by simp))
    have hnot_red : ¬ (Polynomial.X - Polynomial.C ξ) ∣ x_red.denom := fun h ↦
      hdvd_not (h.trans hred_dvd_g)
    have hnot_H₀ : ¬ (Polynomial.X - Polynomial.C ξ) ∣ H₀.denom := fun h ↦
      hdvd_not (hH₀_dvd_g _ (Polynomial.irreducible_X_sub_C ξ) h)
    have hden_red_nz : x_red.denom.eval ξ ≠ 0 := mt Polynomial.dvd_iff_isRoot.mpr hnot_red
    have hden_H₀_nz : H₀.denom.eval ξ ≠ 0 := mt Polynomial.dvd_iff_isRoot.mpr hnot_H₀
    have hev_red := (placeFieldTraceEval_ratFunc_of_not_dvd x_red ξ hnot_red).2
    obtain ⟨hden_sub_nz, hev_sub⟩ :=
      eval_ratFunc_pow_sub_self H₀ ξ hden_H₀_nz
    have hev_eq := congrArg (RatFunc.eval (RingHom.id Fq) ξ) hx₀_red
    rw [RatFunc.eval_add (RingHom.id Fq) ξ
        (by simpa using hden_red_nz) (by simpa using hden_sub_nz),
      eval_ratFunc_div_eq hg ξ hξ_nz, hev_sub] at hev_eq
    have hev_red' : RatFunc.eval (RingHom.id Fq) ξ x_red =
        placeFieldTraceEval
          (TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C ξ)) x_red := by
      rw [hev_red, RatFunc.eval, Polynomial.eval₂_id, Polynomial.eval₂_id]
    have hf₀_eval : f₀.eval ξ / g.eval ξ = f.eval ξ / g.eval ξ - c_inf := by
      simp only [f₀, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
      rw [sub_div, mul_div_cancel_right₀ _ hξ_nz]
    have hval_eq : f.eval ξ / g.eval ξ = c_inf +
        placeFieldTraceEval
          (TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C ξ)) x_red +
        ((RatFunc.eval (RingHom.id Fq) ξ H₀) ^ p - RatFunc.eval (RingHom.id Fq) ξ H₀) := by
      dsimp only [f₀] at hf₀_eval
      linear_combination hev_eq - hf₀_eval + hev_red'
    rw [hval_eq, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, traceAddChar_pow_sub_self,
      mul_one]
  have hnorm_eq : ‖∑ ξ ∈ G_nz, (FiniteField.traceAddChar p Fq (f.eval ξ / g.eval ξ) : ℂ)‖ =
      ‖∑ P ∈ SG_nz, (FiniteField.traceAddChar p Fq (placeFieldTraceEval P x_red) : ℂ)‖ := by
    rw [hsum_eval_eq, norm_mul, FiniteField.norm_traceAddChar, one_mul]
  rw [show Finset.univ.filter (fun ξ : Fq ↦ g.eval ξ ≠ 0) = G_nz from rfl, hnorm_eq]
  have hq2 : (2 : ℝ) ≤ Fintype.card Fq := by exact_mod_cast (Fintype.one_lt_card (α := Fq))
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card Fq) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (Fintype.card Fq) := Real.sqrt_le_sqrt (by linarith)
  have hsum_coeff : (((-2 : ℤ) + ∑ P ∈ S_red, ((m P : ℤ) + 1) * (P.degree : ℤ) : ℤ) : ℝ) ≤
      (g.natDegree : ℝ) + ((g.rootSet (AlgebraicClosure Fq)).ncard : ℝ) - (U_0.card : ℝ) - 2 := by
    have hsplit_sum : ∑ P ∈ S_red, ((m P : ℤ) + 1) * (P.degree : ℤ) =
        ∑ P ∈ S_red, (m P : ℤ) * (P.degree : ℤ) + ∑ P ∈ S_red, (P.degree : ℤ) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun P _ ↦ by ring
    have h1 : (∑ P ∈ S_red, (m P : ℤ) * (P.degree : ℤ) : ℝ) ≤ (g.natDegree : ℝ) := by
      exact_mod_cast hsum_m_deg
    have h2 : (∑ P ∈ S_red, (P.degree : ℤ) : ℝ) + (U_0.card : ℝ) ≤
        ((g.rootSet (AlgebraicClosure Fq)).ncard : ℝ) := by
      exact_mod_cast hroot_sum
    push_cast at h1 h2
    push_cast [hsplit_sum]
    linarith
  calc ‖∑ P ∈ SG_nz, (FiniteField.traceAddChar p Fq (placeFieldTraceEval P x_red) : ℂ)‖
      ≤ (((-2 : ℤ) + ∑ P ∈ S_red, ((m P : ℤ) + 1) * (P.degree : ℤ) : ℤ) : ℝ) *
          Real.sqrt (Fintype.card Fq) + 1 + (U_0.card : ℝ) := hnorm_G
    _ ≤ ((g.natDegree : ℝ) + ((g.rootSet (AlgebraicClosure Fq)).ncard : ℝ) - (U_0.card : ℝ) - 2) *
          Real.sqrt (Fintype.card Fq) + 1 + (U_0.card : ℝ) := by
        gcongr
    _ = ((g.natDegree : ℝ) + ((g.rootSet (AlgebraicClosure Fq)).ncard : ℝ) - 2) *
          Real.sqrt (Fintype.card Fq) + 1 - (U_0.card : ℝ) * (Real.sqrt (Fintype.card Fq) - 1) := by
        ring
    _ ≤ ((g.natDegree : ℝ) + ((g.rootSet (AlgebraicClosure Fq)).ncard : ℝ) - 2) *
          Real.sqrt (Fintype.card Fq) + 1 := by
        have hnonneg : 0 ≤ (U_0.card : ℝ) * (Real.sqrt (Fintype.card Fq) - 1) :=
          mul_nonneg (Nat.cast_nonneg _) (by linarith)
        linarith

/-- **Moreno–Moreno exponential sum bound for an arbitrary nontrivial additive character**: for
`ψ ≠ 1` represented as `(FiniteField.traceAddChar p Fq).mulShift c` (`c ≠ 0`), if `f, g : Fq[X]`
satisfy `g ≠ 0`, `deg f ≤ deg g`, and `c * f / g` is not of the form `H ^ p - H` over
`AlgebraicClosure Fq`, then
$$
  \left\| \sum_{\substack{\xi \in \mathbb{F}_q \\ g(\xi) \neq 0}}
    \psi\!\left(\frac{f(\xi)}{g(\xi)}\right) \right\| \le (\deg g + s - 2)\sqrt{q} + 1.
$$ -/
theorem norm_sum_addChar_ratFunc_le (p : ℕ) [Fact p.Prime] (Fq : Type*)
    [Field Fq] [Fintype Fq] [DecidableEq Fq] [CharP Fq p] {ψ : AddChar Fq ℂ} (hψ : ψ ≠ 1)
    {f g : Fq[X]} (hg : g ≠ 0) (hdeg : f.natDegree ≤ g.natDegree)
    (hnot : ∀ c : Fq, ψ = (FiniteField.traceAddChar p Fq).mulShift c →
      ¬ ∃ H : RatFunc (AlgebraicClosure Fq),
        RatFunc.liftFieldHom (algebraMap Fq (AlgebraicClosure Fq))
          (algebraMap Fq[X] (RatFunc Fq) (C c * f) / algebraMap Fq[X] (RatFunc Fq) g) =
          H ^ p - H) :
    ‖∑ x ∈ Finset.univ.filter (fun ξ : Fq ↦ g.eval ξ ≠ 0),
        (ψ (f.eval x / g.eval x) : ℂ)‖ ≤
      ((g.natDegree : ℝ) + ((g.rootSet (AlgebraicClosure Fq)).ncard : ℝ) - 2) *
        Real.sqrt (Fintype.card Fq) + 1 := by
  obtain ⟨c, rfl, _⟩ := exists_mulShift_traceAddChar_eq p ψ
  have hsum : ∑ x ∈ Finset.univ.filter (fun ξ : Fq ↦ g.eval ξ ≠ 0),
        ((FiniteField.traceAddChar p Fq).mulShift c (f.eval x / g.eval x) : ℂ) =
      ∑ x ∈ Finset.univ.filter (fun ξ : Fq ↦ g.eval ξ ≠ 0),
        (FiniteField.traceAddChar p Fq ((C c * f).eval x / g.eval x) : ℂ) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [AddChar.mulShift_apply, mul_div_assoc]
  rw [hsum]
  exact norm_sum_traceAddChar_ratFunc_le p Fq hg
    ((Polynomial.natDegree_C_mul_le c f).trans hdeg) (hnot c rfl)

end MorenoMorenoBound

/-! ### Non-vacuity and sharpness witnesses over $\mathbb{F}_4$ and $\mathbb{F}_8$ -/

section Examples

/-- Non-vacuity witness for the polynomial Weil bound over $\mathbb{F}_4$:
`‖Polynomial.expSum 2 (GaloisField 2 2) (X ^ 3)‖ ≤ 4`. -/
example :
    let Fq := GaloisField 2 2
    let _ : Fintype Fq := Fintype.ofFinite Fq
    ‖Polynomial.expSum 2 Fq (X ^ 3)‖ ≤ ((3 : ℝ) - 1) * Real.sqrt (Fintype.card Fq) := by
  intro Fq _
  have hdeg : (X ^ 3 : Fq[X]).natDegree = 3 := Polynomial.natDegree_X_pow 3
  have hle := Polynomial.norm_expSum_le_sub_one_mul_sqrt_of_not_dvd 2 Fq
    (f := X ^ 3) (by rw [hdeg]; decide) (by rw [hdeg]; decide)
  rwa [hdeg] at hle

/-- Sharpness witness for Moreno–Moreno over $\mathbb{F}_4$: for $1 / X$ with $\deg g = 1$,
$s = 1$, the bound evaluates to $1$, and $\left\| \sum_{\xi \neq 0} \psi_0(\xi^{-1}) \right\| = 1$.
-/
example :
    let Fq := GaloisField 2 2
    let _ : Fintype Fq := Fintype.ofFinite Fq
    let _ : DecidableEq Fq := Classical.decEq Fq
    ‖∑ x ∈ Finset.univ.filter (fun ξ : Fq ↦ (Polynomial.X : Fq[X]).eval ξ ≠ 0),
        (FiniteField.traceAddChar 2 Fq
          ((1 : Fq[X]).eval x / (Polynomial.X : Fq[X]).eval x) : ℂ)‖ = 1 ∧
      1 ≤ (((Polynomial.X : Fq[X]).natDegree : ℝ) +
          (((Polynomial.X : Fq[X]).rootSet (AlgebraicClosure Fq)).ncard : ℝ) - 2) *
          Real.sqrt (Fintype.card Fq) + 1 := by
  classical
  intro Fq _ _
  have hsum : ∑ x ∈ Finset.univ.filter (fun ξ : Fq ↦ (Polynomial.X : Fq[X]).eval ξ ≠ 0),
        (FiniteField.traceAddChar 2 Fq
          ((1 : Fq[X]).eval x / (Polynomial.X : Fq[X]).eval x) : ℂ) = -1 := by
    have hfilt : Finset.univ.filter (fun ξ : Fq ↦ (Polynomial.X : Fq[X]).eval ξ ≠ 0) =
        Finset.univ.erase (0 : Fq) := by ext ξ; simp [Finset.mem_erase]
    rw [hfilt]
    have hbij : ∑ x ∈ Finset.univ.erase (0 : Fq), (FiniteField.traceAddChar 2 Fq (1 / x) : ℂ) =
        ∑ y ∈ Finset.univ.erase (0 : Fq), (FiniteField.traceAddChar 2 Fq (1 * y) : ℂ) :=
      Finset.sum_nbij' (fun x ↦ x⁻¹) (fun y ↦ y⁻¹)
        (fun _ hx ↦ by simpa [Finset.mem_erase] using (Finset.mem_erase.mp hx).1)
        (fun _ hy ↦ by simpa [Finset.mem_erase] using (Finset.mem_erase.mp hy).1)
        (fun _ _ ↦ inv_inv _) (fun _ _ ↦ inv_inv _) (fun _ _ ↦ by simp [div_eq_mul_inv])
    have h1 : ∀ x ∈ Finset.univ.erase (0 : Fq),
        ((1 : Fq[X]).eval x / (Polynomial.X : Fq[X]).eval x) = 1 / x := fun _ _ ↦ by simp
    rw [Finset.sum_congr rfl fun x hx ↦
        congrArg (fun z ↦ (FiniteField.traceAddChar 2 Fq z : ℂ)) (h1 x hx),
      hbij, FiniteField.sum_erase_zero_traceAddChar_mul 2 (1 : Fq)]
    simp
  refine ⟨by rw [hsum, norm_neg, norm_one], ?_⟩
  have hset : (Polynomial.X : Fq[X]).rootSet (AlgebraicClosure Fq) = {0} := by
    ext a; rw [Polynomial.mem_rootSet_of_ne Polynomial.X_ne_zero]; simp
  rw [Polynomial.natDegree_X, hset, Set.ncard_singleton]
  norm_num

/-- Sharpness of the `C c *` twist in `ExponentialSum.norm_sum_addChar_ratFunc_le`: over
$\mathbb{F}_8 = \mathrm{GaloisField}\; 2\; 3$, picking
$\alpha \in \mathbb{F}_8 \setminus \mathbb{F}_2$ and $\psi = \psi_0(\alpha \cdot -)$, the
rational function $f / g = \alpha^{-1}(1 + X) / X^2$ is not of the form $H^2 - H$ over
$\overline{\mathbb{F}_8}$, yet the untwisted sum equals $7 > \sqrt{8} + 1$. -/
example :
    let Fq := GaloisField 2 3
    let _ : Fintype Fq := Fintype.ofFinite Fq
    let _ : DecidableEq Fq := Classical.decEq Fq
    ∃ (ψ : AddChar Fq ℂ) (f g : Fq[X]),
      ψ ≠ 1 ∧ g ≠ 0 ∧ f.natDegree ≤ g.natDegree ∧
      (¬ ∃ H : RatFunc (AlgebraicClosure Fq),
        RatFunc.liftFieldHom (algebraMap Fq (AlgebraicClosure Fq))
          (algebraMap _ (RatFunc Fq) f / algebraMap _ (RatFunc Fq) g) = H ^ 2 - H) ∧
      ((g.natDegree : ℝ) + ((g.rootSet (AlgebraicClosure Fq)).ncard : ℝ) - 2) *
          Real.sqrt (Fintype.card Fq) + 1 <
        ‖∑ x ∈ Finset.univ.filter (fun ξ : Fq ↦ g.eval ξ ≠ 0), (ψ (f.eval x / g.eval x) : ℂ)‖ := by
  classical
  intro Fq _ _
  have hcard : Fintype.card Fq = 8 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by decide)]
    norm_num
  obtain ⟨α, hα0, hα1⟩ : ∃ α : Fq, α ≠ 0 ∧ α ≠ 1 := by
    by_contra! hall
    have hsub : (Finset.univ : Finset Fq) ⊆ {0, 1} := fun x _ ↦ by
      by_cases hx0 : x = 0 <;> simp [hx0, hall]
    have h2 : Fintype.card Fq ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  let ψ : AddChar Fq ℂ := (FiniteField.traceAddChar 2 Fq).mulShift α
  let f : Fq[X] := Polynomial.C α⁻¹ * (1 + Polynomial.X)
  let g : Fq[X] := Polynomial.X ^ 2
  have hψ : ψ ≠ 1 := (mulShift_traceAddChar_eq_one_iff 2 α).ne.mpr hα0
  have hg : g ≠ 0 := pow_ne_zero 2 Polynomial.X_ne_zero
  have hf_deg : f.natDegree ≤ g.natDegree := by
    have hf_le : f.natDegree ≤ 1 := (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_add_le _ _).trans (by simp))
    exact hf_le.trans (by simp [g])
  have hnot_H : ¬ ∃ H : RatFunc (AlgebraicClosure Fq),
      RatFunc.liftFieldHom (algebraMap Fq (AlgebraicClosure Fq))
        (algebraMap Fq[X] (RatFunc Fq) f / algebraMap Fq[X] (RatFunc Fq) g) = H ^ 2 - H := by
    rintro ⟨H, hH⟩
    let L := AlgebraicClosure Fq
    let φ := algebraMap Fq L
    rw [RatFunc.liftFieldHom_div_eq_pow_sub_iff φ (by decide) hg] at hH
    set u := H.num
    set v := H.denom
    have hf_map : f.map φ = Polynomial.C (φ α⁻¹) * (1 + Polynomial.X) := by simp [f]
    have hg_map : g.map φ = Polynomial.X ^ 2 := by simp [g]
    rw [hf_map, hg_map] at hH
    have hX_dvd_v : Polynomial.X ∣ v := by
      have hX2_dvd : Polynomial.X ^ 2 ∣ Polynomial.C (φ α⁻¹) * (1 + Polynomial.X) * v ^ 2 :=
        ⟨u ^ 2 - u * v ^ (2 - 1), by rw [hH, mul_comm]⟩
      by_contra hXv
      have hX_dvd_sq : Polynomial.X ∣ Polynomial.C (φ α⁻¹) * (1 + Polynomial.X) * v ^ 2 :=
        (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hX2_dvd
      rcases Polynomial.irreducible_X.prime.dvd_mul.mp hX_dvd_sq with hl | hr
      · have hev := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hl
          (Polynomial.eval_X (x := (0 : L)))
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
          Polynomial.eval_one, Polynomial.eval_X, add_zero, mul_one] at hev
        exact hα0 ((map_eq_zero_iff φ φ.injective).mp
          (inv_eq_zero.mp (by simpa [map_inv₀] using hev)))
      · exact hXv (Polynomial.irreducible_X.prime.dvd_of_dvd_pow hr)
    obtain ⟨v₁, hv₁⟩ := hX_dvd_v
    have hcancel : Polynomial.C (φ α⁻¹) * (1 + Polynomial.X) * v₁ ^ 2 =
        u ^ 2 - u * (Polynomial.X * v₁) := by
      apply mul_left_cancel₀ (pow_ne_zero 2 (Polynomial.X_ne_zero (R := L)))
      calc Polynomial.X ^ 2 * (Polynomial.C (φ α⁻¹) * (1 + Polynomial.X) * v₁ ^ 2)
          = Polynomial.C (φ α⁻¹) * (1 + Polynomial.X) * (Polynomial.X * v₁) ^ 2 := by ring
        _ = (u ^ 2 - u * (Polynomial.X * v₁) ^ (2 - 1)) * Polynomial.X ^ 2 := hv₁ ▸ hH
        _ = Polynomial.X ^ 2 * (u ^ 2 - u * (Polynomial.X * v₁)) := by simp; ring
    have hchar_L : CharP L 2 := charP_of_injective_algebraMap φ.injective 2
    have hsq_coeff1 : ∀ P : L[X], (P ^ 2).coeff 1 = 0 := fun P ↦ by
      rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_range_one]
      have h2 : (2 : L) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff L 2 2).mpr dvd_rfl
      simp only [Nat.sub_zero, Nat.sub_self]
      calc P.coeff 0 * P.coeff 1 + P.coeff 1 * P.coeff 0
          = (2 : L) * (P.coeff 0 * P.coeff 1) := by ring
        _ = 0 := by rw [h2, zero_mul]
    have hcancel_rw : Polynomial.C (φ α⁻¹) * (v₁ ^ 2 + v₁ ^ 2 * Polynomial.X) =
        u ^ 2 - u * v₁ * Polynomial.X := by
      calc Polynomial.C (φ α⁻¹) * (v₁ ^ 2 + v₁ ^ 2 * Polynomial.X)
          = Polynomial.C (φ α⁻¹) * (1 + Polynomial.X) * v₁ ^ 2 := by ring
        _ = u ^ 2 - u * (Polynomial.X * v₁) := hcancel
        _ = u ^ 2 - u * v₁ * Polynomial.X := by ring
    have hsq0 : ∀ P : L[X], (P ^ 2).coeff 0 = (P.coeff 0) ^ 2 := fun P ↦ by
      rw [sq, Polynomial.mul_coeff_zero, sq]
    have hmul0 : (u * v₁).coeff 0 = u.coeff 0 * v₁.coeff 0 := Polynomial.mul_coeff_zero u v₁
    have hc0 := congrArg (fun P : L[X] ↦ P.coeff 0) hcancel_rw
    have hc1 := congrArg (fun P : L[X] ↦ P.coeff 1) hcancel_rw
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_mul_X_zero,
      Polynomial.coeff_sub, hsq0, add_zero, zero_add, sub_zero, Polynomial.coeff_mul_X,
      hsq_coeff1, zero_sub, hmul0] at hc0 hc1
    have hneg_eq : ∀ z : L, -z = z := fun z ↦ by
      have h2 := (CharP.cast_eq_zero_iff L 2 2).mpr dvd_rfl
      have h2z : z + z = 0 := by rw [← two_mul, show (2 : L) = 0 by exact_mod_cast h2, zero_mul]
      exact (eq_neg_of_add_eq_zero_right h2z).symm
    rw [hneg_eq] at hc1
    have hu0_ne : u.coeff 0 ≠ 0 := fun hu0 ↦ Polynomial.irreducible_X.not_isUnit <|
      H.isCoprime_num_denom.isUnit_of_dvd' (Polynomial.X_dvd_iff.mpr hu0)
        (show Polynomial.X ∣ v from hv₁ ▸ dvd_mul_right _ _)
    have hu_eq_v₁ : u.coeff 0 = v₁.coeff 0 := mul_left_cancel₀ hu0_ne <| by
      calc u.coeff 0 * u.coeff 0 = (u.coeff 0) ^ 2 := (sq _).symm
        _ = φ α⁻¹ * (v₁.coeff 0) ^ 2 := hc0.symm
        _ = u.coeff 0 * v₁.coeff 0 := hc1
    have hφ1 : φ α⁻¹ = 1 := mul_right_cancel₀ (pow_ne_zero 2 (hu_eq_v₁ ▸ hu0_ne))
      (by rw [hc0, hu_eq_v₁, one_mul])
    exact hα1 (by simpa using congrArg Inv.inv (φ.injective (by simpa using hφ1)))
  refine ⟨ψ, f, g, hψ, hg, hf_deg, hnot_H, ?_⟩
  have hsum : ∑ x ∈ Finset.univ.filter (fun ξ : Fq ↦ g.eval ξ ≠ 0),
        (ψ (f.eval x / g.eval x) : ℂ) = 7 := by
    rw [show Finset.univ.filter (fun ξ : Fq ↦ g.eval ξ ≠ 0) = Finset.univ.erase (0 : Fq) by
      ext ξ; simp [g]]
    have hterm : ∀ ξ ∈ Finset.univ.erase (0 : Fq), (ψ (f.eval ξ / g.eval ξ) : ℂ) = 1 :=
      fun ξ hξ ↦ by
        have hξ0 : ξ ≠ 0 := (Finset.mem_erase.mp hξ).1
        have h2z : ξ⁻¹ + ξ⁻¹ = 0 := by
          have h2 := (CharP.cast_eq_zero_iff Fq 2 2).mpr dvd_rfl
          rw [← two_mul, show (2 : Fq) = 0 by exact_mod_cast h2, zero_mul]
        have harg : α * (f.eval ξ / g.eval ξ) = (ξ⁻¹) ^ 2 - ξ⁻¹ := by
          have hmul_eq : α * (f.eval ξ / g.eval ξ) = (ξ⁻¹) ^ 2 + ξ⁻¹ := by
            simp only [f, g, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
              Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_pow]
            field_simp [hα0, hξ0]
          rw [hmul_eq, sub_eq_add_neg]; congr 1
          exact eq_neg_of_add_eq_zero_right h2z
        change (FiniteField.traceAddChar 2 Fq (α * (f.eval ξ / g.eval ξ)) : ℂ) = 1
        rw [harg, traceAddChar_pow_sub_self]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, hcard]
    norm_num
  have hg_roots : (g.rootSet (AlgebraicClosure Fq)).ncard = 1 := by
    have hset : g.rootSet (AlgebraicClosure Fq) = {0} := by
      ext a; rw [Polynomial.mem_rootSet_of_ne hg]; simp [g]
    rw [hset, Set.ncard_singleton]
  rw [hsum, show g.natDegree = 2 from Polynomial.natDegree_X_pow 2, hg_roots, hcard]
  norm_num
  have hlt : Real.sqrt 8 < 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

end Examples

end ExponentialSum

