module

public import PaperLib.NumberTheory.ExponentialSum.WeightedLSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.MulChar.Basic

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ArtinSchreierEuler
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CurveRiemannHypothesis
import PaperLib.NumberTheory.ArithmeticGeometry.HasseWeilZeta
import PaperLib.NumberTheory.ExponentialSum.WeightedKummerCover
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Trace.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Independence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Radical
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.FieldTheory.Kummer.Extension
import TauCeti.RingTheory.Valuation.Discrete.PowerSubSelf

/-!
# The Weighted Weil--Perelmuter Bound for Prime-Power Polynomial Products

This module proves the sharp Weil and Weil--Perelmuter character sum bounds over
$\mathbb{Z}/p\mathbb{Z}$ for prime-power polynomial products $\prod_{a \in A} (x - a)^{e(a)}$
twisted by a nontrivial multiplicative character $\chi$ and an additive character $e_p(b x)$,
unconditionally under standard Lean axioms via the Riemann hypothesis for curves over finite
fields, weighted Kummer covers, and Artin--Schreier $L$-series factorizations.

## Main declarations

- `ZMod.norm_sum_mulChar_prod_sub_pow_le`, `ZMod.norm_sum_mulChar_prod_add_pow_le`:
  sharp Weil bound $\|\sum_x \chi(\prod_{a \in A} (x \mp a)^{e(a)})\| \le (|A| - 1)\sqrt{p}$
  whenever $\exists a \in A,\; \mathrm{ord}(\chi) \nmid e(a)$ (which entails $\chi \ne 1$ and $A$
  nonempty).
- `ZMod.norm_sum_mulChar_prod_sub_pow_mul_stdAddChar_le`,
  `ZMod.norm_sum_mulChar_prod_add_pow_mul_stdAddChar_le`:
  sharp Weil--Perelmuter mixed bound
  $\|\sum_x \chi(\prod_{a \in A} (x \mp a)^{e(a)}) e_p(b x)\| \le |A|\sqrt{p}$.
- `ZMod.nonvacuity_sextic_mod_seven_gcd_one`, `ZMod.nonvacuity_sextic_mod_seven_gcd_two`,
  `ZMod.counterexample_weighted_trivial_mulChar_mod_five`,
  `ZMod.counterexample_weighted_empty_set`,
  `ZMod.counterexample_weighted_orderOf_dvd_mod_five`: concrete sextic-character witnesses modulo
  $7$ (both coprime and non-coprime exponent families) and sharpness counterexamples for each
  hypothesis.

## References

* Zhixiong Chen, Ana I. Gómez, Domingo Gómez-Pérez, Andrew Tirkel, *Correlation, Linear
  Complexity, Maximum order Complexity on Families of binary Sequences*, arXiv:2107.11840 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Polynomial Finset TauCeti
open scoped BigOperators IntermediateField PowerSeries

namespace ZMod

section Helpers

variable {p : ℕ} [Fact p.Prime]

private lemma mulChar_pow_card_units_eq_one (χ : MulChar (ZMod p) ℂ) : χ ^ (p - 1) = 1 := by
  ext u; rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, ← map_pow]
  have hu : u ^ (p - 1) = 1 := by
    have h := pow_card_eq_one (x := u); rwa [Fintype.card_units, ZMod.card] at h
  rw [show (u : ZMod p) ^ (p - 1) = 1 by rw [← Units.val_pow_eq_pow_val, hu, Units.val_one],
    map_one]

private lemma orderOf_mulChar_dvd (χ : MulChar (ZMod p) ℂ) : orderOf χ ∣ p - 1 :=
  orderOf_dvd_of_pow_eq_one (mulChar_pow_card_units_eq_one χ)

private lemma orderOf_mulChar_pos (χ : MulChar (ZMod p) ℂ) : 0 < orderOf χ :=
  orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨p - 1, Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt, mulChar_pow_card_units_eq_one χ⟩)

private lemma two_le_orderOf_mulChar {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) : 2 ≤ orderOf χ := by
  have := orderOf_mulChar_pos χ
  have : orderOf χ ≠ 1 := fun h ↦ hχ (orderOf_eq_one_iff.mp h)
  omega

private lemma orderOf_mulChar_lt_prime (χ : MulChar (ZMod p) ℂ) : orderOf χ < p := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp) (orderOf_mulChar_dvd χ); omega

private lemma algebraMap_mem_integers_adicOfIrreducible {q : (ZMod p)[X]} (hq : Irreducible q)
    (r : (ZMod p)[X]) :
    algebraMap (ZMod p)[X] (RatFunc (ZMod p)) r ∈ (Place.adicOfIrreducible hq).integers := by
  rw [Place.mem_integers_iff_ord_nonneg, Place.ord_adicOfIrreducible_algebraMap hq]
  exact Nat.cast_nonneg _

private lemma ord_adicOfIrreducible_X_sub_C_prod_pow (A : Finset (ZMod p)) (e : ZMod p → ℕ)
    {a₀ : ZMod p} (ha₀ : a₀ ∈ A) :
    (Place.adicOfIrreducible (irreducible_X_sub_C a₀)).ord
      (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (∏ a ∈ A, (X - C a) ^ (e a))) = (e a₀ : ℤ) := by
  set P₀ := Place.adicOfIrreducible (irreducible_X_sub_C a₀)
  rw [map_prod, P₀.ord_prod A fun a _ ↦ RatFunc.algebraMap_ne_zero
    (pow_ne_zero _ (X_sub_C_ne_zero a))]
  rw [sum_eq_single a₀ (fun a _ hne ↦ by
    rw [map_pow, Place.ord_pow, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      Place.ord_adicOfIrreducible_X_sub_C_of_not_associated _ (fun hass ↦ by
        have hev := congrArg (eval a)
          (eq_of_monic_of_associated (monic_X_sub_C a₀) (monic_X_sub_C a) hass)
        simp only [eval_sub, eval_X, eval_C, sub_self, sub_eq_zero] at hev
        exact hne hev), mul_zero]) (fun h ↦ absurd ha₀ h)]
  rw [map_pow, Place.ord_pow, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
    Place.ord_adicOfIrreducible_X_sub_C_self a₀, mul_one]

private lemma placeTraceEval_smul {K : Type*} [Field K] [Algebra (ZMod p) K]
    (P : Place (ZMod p) K) (a : ZMod p) {x : K} (hx : x ∈ P.integers) :
    placeTraceEval P (algebraMap (ZMod p) K a * x) = a * placeTraceEval P x := by
  have hmem := mul_mem (Place.algebraMap_mem_integers P a) hx
  rw [placeTraceEval_of_mem_integers hmem, placeTraceEval_of_mem_integers hx,
    show IsLocalRing.residue P.integers ⟨algebraMap (ZMod p) K a * x, hmem⟩ =
      a • IsLocalRing.residue P.integers ⟨x, hx⟩ by
      rw [Algebra.smul_def, Place.algebraMap_residueField, ← map_mul]; rfl,
    map_smul, smul_eq_mul]

private lemma norm_le_sqrt_of_eval_zetaPoly {L : Type*} [Field L] [Algebra (ZMod p) L]
    (hL : IsFunctionField (ZMod p) L) (hexL : IsIntegrallyClosedIn (ZMod p) L) {ω : ℂ}
    (h0 : ((zetaPolynomial (ZMod p) L).map (Int.castRingHom ℂ)).eval ω⁻¹ = 0) :
    ‖ω‖ ≤ Real.sqrt p := by
  have hnorm := norm_eq_inv_sqrt_of_aeval_zetaPolynomial_eq_zero hL hexL
    (by rw [aeval_def, ← eval_map]; exact h0)
  rw [Nat.card_zmod, norm_inv, inv_inj] at hnorm; exact hnorm.le

private lemma norm_coeff_one_le_of_roots_bound {P : ℂ[X]} {M : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hc0 : P.coeff 0 = 1) (hdeg : P.natDegree ≤ M)
    (hroots : ∀ ω : ℂ, ω ≠ 0 → P.eval ω⁻¹ = 0 → ‖ω‖ ≤ B) :
    ‖P.coeff 1‖ ≤ (M : ℝ) * B := by
  obtain ⟨R, hR_card, hR_ne, hR_prod⟩ := exists_multiset_one_sub_mul_X_eq hc0
  have hcoeff01 : ∀ S : Multiset ℂ,
      ((S.map fun α ↦ 1 - C α * X).prod).coeff 0 = 1 ∧
      ((S.map fun α ↦ 1 - C α * X).prod).coeff 1 = -S.sum := fun S ↦ by
    induction S using Multiset.induction with
    | empty => simp [coeff_one]
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
      refine ⟨by simp [mul_coeff_zero, ih.1], ?_⟩
      rw [sub_mul, one_mul, mul_assoc, coeff_sub, coeff_C_mul, coeff_X_mul, ih.1, ih.2]; ring
  have hsum : ‖R.sum‖ ≤ (R.map norm).sum := Multiset.induction_on R (by simp) fun z s ih ↦ by
    simpa only [Multiset.sum_cons, Multiset.map_cons] using
      (norm_add_le z s.sum).trans (add_le_add le_rfl ih)
  have hle : (R.map norm).sum ≤ (R.card : ℝ) * B := by
    have hmem : ∀ x ∈ R.map norm, x ≤ B := fun x hx ↦ by
      obtain ⟨ω, hω, rfl⟩ := Multiset.mem_map.mp hx
      refine hroots ω (hR_ne ω hω) ?_
      rw [hR_prod, eval_multiset_prod, Multiset.prod_eq_zero_iff]
      exact Multiset.mem_map.mpr ⟨1 - C ω * X, Multiset.mem_map_of_mem _ hω,
        by simp [mul_inv_cancel₀ (hR_ne ω hω)]⟩
    calc (R.map norm).sum ≤ (R.map norm).card • B := Multiset.sum_le_card_nsmul _ B hmem
      _ = (R.card : ℝ) * B := by rw [Multiset.card_map, nsmul_eq_mul]
  rw [show P.coeff 1 = -R.sum by rw [hR_prod, (hcoeff01 R).2], norm_neg]
  exact hsum.trans (hle.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hR_card.trans_le hdeg) hB))

private lemma map_ratCast_seqZeta (c : ℕ → ℚ) :
    PowerSeries.map (Rat.castHom ℂ) (PowerSeries.seqZeta c) =
      PowerSeries.seqZeta (fun n ↦ (c n : ℂ)) := by
  have hc1 : PowerSeries.constantCoeff
      (PowerSeries.map (Rat.castHom ℂ) (PowerSeries.seqZeta c)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_seqZeta, map_one]
  refine (PowerSeries.logOf_inj hc1 (PowerSeries.constantCoeff_seqZeta _)).mp ?_
  rw [PowerSeries.logOf_seqZeta, PowerSeries.logOf_eq_mk_iff hc1]
  have hode := congrArg (PowerSeries.map (Rat.castHom ℂ)) (PowerSeries.mk_succ_mul_seqZeta c)
  rw [map_mul,
    show PowerSeries.map (Rat.castHom ℂ) (PowerSeries.derivative (PowerSeries.seqZeta c)) =
      PowerSeries.derivative (PowerSeries.map (Rat.castHom ℂ) (PowerSeries.seqZeta c)) by
      ext k; simp [PowerSeries.coeff_derivative],
    show PowerSeries.map (Rat.castHom ℂ) (PowerSeries.mk fun n ↦ c (n + 1)) =
      PowerSeries.mk fun n ↦ (c (n + 1) : ℂ) by ext k; simp] at hode
  exact hode

private lemma lSeries_eq_seqZeta {w : (ZMod p)[X] → ℂ}
    (hw : TauCeti.Polynomial.IsMonicMultiplicative w) :
    TauCeti.Polynomial.lSeries w = PowerSeries.seqZeta (TauCeti.Polynomial.lSeriesPowerSum w) := by
  set L := TauCeti.Polynomial.lSeries w
  set s := TauCeti.Polynomial.lSeriesPowerSum w
  have hL0 : PowerSeries.constantCoeff L = 1 :=
    TauCeti.Polynomial.constantCoeff_lSeries_of_isMonicMultiplicative hw
  refine (PowerSeries.logOf_inj hL0 (PowerSeries.constantCoeff_seqZeta s)).mp ?_
  rw [PowerSeries.logOf_seqZeta, PowerSeries.logOf_eq_mk_iff hL0]
  have hXmk : PowerSeries.X * PowerSeries.mk (fun n ↦ s (n + 1)) = PowerSeries.mk s := by
    ext n; cases n with
    | zero => simp [s, TauCeti.Polynomial.lSeriesPowerSum_zero]
    | succ k => simp [PowerSeries.coeff_succ_X_mul]
  have hX : PowerSeries.X * (PowerSeries.mk (fun n ↦ s (n + 1)) * L) =
      PowerSeries.X * PowerSeries.derivative L := by
    rw [← mul_assoc, hXmk, ← TauCeti.Polynomial.X_mul_derivative_lSeries_mul_inv hw, mul_assoc,
      PowerSeries.inv_mul_cancel L (by rw [hL0]; exact one_ne_zero), mul_one]
  ext n
  simpa only [PowerSeries.coeff_succ_X_mul] using congrArg (PowerSeries.coeff (n + 1)) hX

private noncomputable abbrev addNextCoeffWeight (c : ZMod p) (g : (ZMod p)[X]) : ℂ :=
  (stdAddChar (c * -g.nextCoeff) : ℂ)

private lemma isMonicMultiplicative_addNextCoeffWeight (c : ZMod p) :
    TauCeti.Polynomial.IsMonicMultiplicative (addNextCoeffWeight c) :=
  TauCeti.Polynomial.isMonicMultiplicative_iff.mpr
    ⟨by simp [addNextCoeffWeight, nextCoeff], fun _ _ h₁ h₂ ↦ by
      simp [addNextCoeffWeight, h₁.nextCoeff_mul h₂, mul_add, AddChar.map_add_eq_mul, mul_comm]⟩

private lemma lSeries_addNextCoeffWeight_zero_mul :
    TauCeti.Polynomial.lSeries (addNextCoeffWeight (p := p) 0) *
      (1 - PowerSeries.C (p : ℂ) * PowerSeries.X) = 1 := by
  have hL : TauCeti.Polynomial.lSeries (addNextCoeffWeight (p := p) 0) =
      PowerSeries.mk fun n ↦ (p : ℂ) ^ n := by
    ext n
    rw [TauCeti.Polynomial.coeff_lSeries, PowerSeries.coeff_mk]
    simp [addNextCoeffWeight, TauCeti.Polynomial.card_monicsOfDegree]
  rw [hL, mul_sub, mul_one]
  ext n; cases n with
  | zero => simp
  | succ k =>
    rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero k)),
      show (PowerSeries.mk fun n ↦ (p : ℂ) ^ n) * (PowerSeries.C (p : ℂ) * PowerSeries.X) =
        PowerSeries.X * (PowerSeries.C (p : ℂ) * PowerSeries.mk fun n ↦ (p : ℂ) ^ n) by ring,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
      pow_succ', sub_self]

private lemma lSeries_addNextCoeffWeight_ne_zero {c : ZMod p} (hc : c ≠ 0) :
    TauCeti.Polynomial.lSeries (addNextCoeffWeight c) = 1 := by
  ext n; cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff,
      TauCeti.Polynomial.constantCoeff_lSeries_of_isMonicMultiplicative
        (isMonicMultiplicative_addNextCoeffWeight c),
      map_one]
  | succ m =>
    rw [TauCeti.Polynomial.coeff_lSeries_eq_sum_monicOfCoeff, PowerSeries.coeff_one,
      ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero m))]
    let e := Fin.snocEquiv (fun _ : Fin (m + 1) ↦ ZMod p)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
    refine sum_eq_zero fun g _ ↦ ?_
    have hnext : ∀ a : ZMod p, (TauCeti.Polynomial.monicOfCoeff (e (a, g))).nextCoeff = a :=
      fun a ↦ by
        rw [nextCoeff_of_natDegree_pos (by rw [TauCeti.Polynomial.natDegree_monicOfCoeff]; omega),
          TauCeti.Polynomial.natDegree_monicOfCoeff, Nat.add_sub_cancel]
        simpa [e] using TauCeti.Polynomial.coeff_monicOfCoeff (e (a, g)) (Fin.last m)
    simp_rw [addNextCoeffWeight, hnext, show ∀ a : ZMod p, c * -a = (-c) * a from fun _ ↦ by ring]
    rw [sum_stdAddChar_mul (-c), ite_eq_right (fun h ↦ absurd h (neg_ne_zero.mpr hc))]

end Helpers

/-! ### 4. Main weighted Weil--Perelmuter bounds via Curve RH -/

section WeightedWeilPerelmuterBounds

variable {p : ℕ} [Fact p.Prime]

private noncomputable def ramClearingPoly (χ : MulChar (ZMod p) ℂ) (A : Finset (ZMod p))
    (e : ZMod p → ℕ) (c : ZMod p) : ℂ[X] :=
  ∏ a₀ ∈ A, ∏ r ∈ Ico 1 (Nat.gcd (orderOf χ) (e a₀)),
    (1 - C (weightedKummerRamRoot χ A e c a₀ r) * X)

private lemma coe_ramClearingPoly_mul_seqZeta (χ : MulChar (ZMod p) ℂ) (A : Finset (ZMod p))
    (e : ZMod p → ℕ) (c : ZMod p) :
    ((ramClearingPoly χ A e c : ℂ[X]) : PowerSeries ℂ) *
      PowerSeries.seqZeta (fun n ↦ ∑ a₀ ∈ A, ∑ r ∈ Ico 1 (Nat.gcd (orderOf χ) (e a₀)),
        (weightedKummerRamRoot χ A e c a₀ r) ^ n) = 1 := by
  change coeToPowerSeries.ringHom (ramClearingPoly χ A e c) * _ = 1
  rw [ramClearingPoly, map_prod]
  simp_rw [map_prod, map_sub, map_one, map_mul, coeToPowerSeries.ringHom_apply, coe_C, coe_X,
    PowerSeries.seqZeta_sum, ← prod_mul_distrib]
  refine prod_eq_one fun a₀ _ ↦ prod_eq_one fun r _ ↦ ?_
  rw [mul_comm]; exact PowerSeries.seqZeta_geom_mul_one_sub (weightedKummerRamRoot χ A e c a₀ r)

private lemma norm_eq_one_of_eval_ramClearingPoly_eq_zero (χ : MulChar (ZMod p) ℂ)
    (A : Finset (ZMod p)) (e : ZMod p → ℕ) (c : ZMod p) {ω : ℂ}
    (h0 : (ramClearingPoly χ A e c).eval ω⁻¹ = 0) : ‖ω‖ = 1 := by
  rw [ramClearingPoly, eval_prod, prod_eq_zero_iff] at h0
  obtain ⟨a₀, _, h0⟩ := h0
  rw [eval_prod, prod_eq_zero_iff] at h0
  obtain ⟨r, _, h0⟩ := h0
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, sub_eq_zero] at h0
  have hω_ne : ω ≠ 0 := fun h ↦ by simp [h] at h0
  have hω_eq : ω = weightedKummerRamRoot χ A e c a₀ r := by
    calc ω = weightedKummerRamRoot χ A e c a₀ r * ω⁻¹ * ω := by rw [← h0, one_mul]
      _ = weightedKummerRamRoot χ A e c a₀ r := by rw [mul_assoc, inv_mul_cancel₀ hω_ne, mul_one]
  rw [hω_eq, norm_weightedKummerRamRoot_eq_one]

private lemma norm_coeff_one_le_of_dvd_zeta_mul {L : Type*} [Field L] [Algebra (ZMod p) L]
    (hL : IsFunctionField (ZMod p) L) (hexL : IsIntegrallyClosedIn (ZMod p) L)
    {P extra : ℂ[X]} {degB : ℕ} (hP_c0 : P.coeff 0 = 1) (hP_deg : P.natDegree ≤ degB)
    (hP_dvd : P ∣ (zetaPolynomial (ZMod p) L).map (Int.castRingHom ℂ) * extra)
    (hextra : ∀ ω : ℂ, extra.eval ω⁻¹ = 0 → ‖ω‖ = 1) :
    ‖P.coeff 1‖ ≤ (degB : ℝ) * Real.sqrt p := by
  refine norm_coeff_one_le_of_roots_bound (Real.sqrt_nonneg p) hP_c0 hP_deg fun ω _ hω_eval ↦ ?_
  obtain ⟨R, hR⟩ := hP_dvd
  have hev : ((zetaPolynomial (ZMod p) L).map (Int.castRingHom ℂ) * extra).eval ω⁻¹ = 0 := by
    rw [hR, eval_mul, hω_eval, zero_mul]
  rw [eval_mul] at hev
  rcases mul_eq_zero.mp hev with hL0 | hex0
  · exact norm_le_sqrt_of_eval_zetaPoly hL hexL hL0
  · rw [hextra ω hex0]
    exact Real.one_le_sqrt.mpr (by exact_mod_cast (Fact.out : p.Prime).one_le)


private lemma weighted_kummer_bounds_of_coprime {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1)
    {A : Finset (ZMod p)} (hA : A.Nonempty) (e : ZMod p → ℕ) (he_pos : ∀ a ∈ A, 1 ≤ e a)
    (hgcd : Nat.gcd (orderOf χ) (A.gcd e) = 1) :
    ‖∑ x : ZMod p, χ (∏ a ∈ A, (x - a) ^ (e a))‖ ≤ ((A.card : ℝ) - 1) * Real.sqrt p ∧
      ∀ b : ZMod p, b ≠ 0 →
        ‖∑ x : ZMod p, χ (∏ a ∈ A, (x - a) ^ (e a)) * (stdAddChar (b * x) : ℂ)‖ ≤
          (A.card : ℝ) * Real.sqrt p := by
  classical
  set d := orderOf χ; have hd_pos := orderOf_mulChar_pos χ
  have hd_dvd := orderOf_mulChar_dvd χ
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  set F := RatFunc (ZMod p)
  set f : (ZMod p)[X] := ∏ a ∈ A, (X - C a) ^ (e a)
  set u : F := algebraMap (ZMod p)[X] F f
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hg₀_ord : orderOf g₀ = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg₀, Nat.card_eq_fintype_card, Fintype.card_units,
      ZMod.card]
  set ζu : (ZMod p)ˣ := g₀ ^ ((p - 1) / d)
  have hdiv_pos : 0 < (p - 1) / d := Nat.div_pos (Nat.le_of_dvd hp1_pos hd_dvd) hd_pos
  have hζu_ord : orderOf ζu = d := by
    rw [orderOf_pow' g₀ hdiv_pos.ne', hg₀_ord, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd_dvd),
      Nat.div_div_self hd_dvd hp1_pos.ne']
  set ζ : F := algebraMap (ZMod p) F (ζu : ZMod p)
  have hζ : IsPrimitiveRoot ζ d := by
    rw [IsPrimitiveRoot.iff_def]
    have heq : ∀ l : ℕ, ζ ^ l = 1 ↔ d ∣ l := fun l ↦ by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, ← map_one (algebraMap (ZMod p) F),
        (algebraMap (ZMod p) F).injective.eq_iff, ← Units.val_one, Units.val_inj,
        ← orderOf_dvd_iff_pow_eq_one, hζu_ord]
    exact ⟨(heq d).mpr dvd_rfl, fun l hl ↦ (heq l).mp hl⟩
  have hnotpow : ∀ q : ℕ, q.Prime → q ∣ d → ∀ w : F, w ^ q ≠ u := fun q hq hqd w hw ↦ by
    have hq_ndvd : ¬ q ∣ A.gcd e := fun hq_gcd ↦
      hq.not_dvd_one (hgcd ▸ Nat.dvd_gcd hqd hq_gcd)
    have hex_a : ∃ a ∈ A, ¬ q ∣ e a := by
      by_contra hfa; push Not at hfa; exact hq_ndvd (Finset.dvd_gcd hfa)
    obtain ⟨a₀, ha₀, hqa₀⟩ := hex_a
    have hord_wq := congrArg (Place.adicOfIrreducible (irreducible_X_sub_C a₀)).ord hw
    rw [Place.ord_pow, show u = algebraMap (ZMod p)[X] F (∏ a ∈ A, (X - C a) ^ (e a)) from rfl,
      ord_adicOfIrreducible_X_sub_C_prod_pow A e ha₀] at hord_wq
    exact hqa₀ (Int.natCast_dvd_natCast.mp ⟨_, hord_wq.symm⟩)
  have hNeZero_d : NeZero d := ⟨hd_pos.ne'⟩
  have hirr : Irreducible (X ^ d - C u : F[X]) :=
    TauCeti.X_pow_sub_C_irreducible_of_isPrimitiveRoot hζ hnotpow
  have hFact : Fact (Irreducible (X ^ d - C u : F[X])) := ⟨hirr⟩
  let K := AdjoinRoot (X ^ d - C u : F[X])
  set y : K := AdjoinRoot.root (X ^ d - C u : F[X])
  have hy : y ^ d = algebraMap F K u := by
    have h0 := AdjoinRoot.eval₂_root (X ^ d - C u : F[X])
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h0; exact h0
  have hgen : F⟮y⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _
  have hfinFK : FiniteDimensional F K := (AdjoinRoot.powerBasis hirr.ne_zero).finite
  have hfr : Module.finrank F K = d := by
    rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim hirr.ne_zero,
      natDegree_X_pow_sub_C]
  have hcov : IsWeightedKummerCover χ A e K y :=
    ⟨hgen, hy, (minpoly.eq_of_irreducible_of_monic hirr
      (by rw [aeval_def]; exact AdjoinRoot.eval₂_root _)
      (monic_X_pow_sub_C u hd_pos.ne')).symm, hfr⟩
  have hex : IsIntegrallyClosedIn (ZMod p) K :=
    isIntegrallyClosedIn_of_weighted_kummer hd_pos hgcd hζ hgen hy hfr
  have hF : IsFunctionField (ZMod p) F := IsFunctionField.ratFunc _
  have hK : IsFunctionField (ZMod p) K := hF.finite_extension
  set Sinf := (Place.finite_setOf_restrict_eq (ZMod p) F (k' := ZMod p) (F' := K)
    (Place.infty (ZMod p))).toFinset
  have hS_pos : ∀ Q ∈ Sinf, 0 < Q.degree := fun Q _ ↦ Q.one_le_degree_of_isFunctionField hK
  have hj_ndvd : ∀ j ∈ Ico 1 d, ∃ a ∈ A, ¬ orderOf (χ ^ j) ∣ e a := fun j hj ↦ by
    by_contra hfa; push Not at hfa
    obtain ⟨hj1, hjd⟩ := mem_Ico.mp hj
    have hj_pos : 0 < j := by omega
    have hord_j : orderOf (χ ^ j) = d / Nat.gcd d j := orderOf_pow' χ hj_pos.ne'
    have hdvd_d : orderOf (χ ^ j) ∣ d := hord_j ▸ Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d j)
    have heq1 : orderOf (χ ^ j) = 1 :=
      Nat.dvd_one.mp (hgcd ▸ Nat.dvd_gcd hdvd_d (Finset.dvd_gcd hfa))
    have := Nat.le_of_dvd hj_pos (orderOf_dvd_of_pow_eq_one (orderOf_eq_one_iff.mp heq1))
    omega
  have h1_ndvd : ∃ a ∈ A, ¬ orderOf χ ∣ e a := by
    simpa only [pow_one] using hj_ndvd 1 (mem_Ico.mpr ⟨le_rfl, two_le_orderOf_mulChar hχ⟩)
  refine ⟨?_, fun b hb ↦ ?_⟩
  · have hseq_eq : ∀ {n : ℕ}, 0 < n → (placeDegreeDivSum (ZMod p) K n : ℂ) =
        (∑ Q ∈ Sinf, if Q.degree ∣ n then (Q.degree : ℂ) else 0) +
          (TauCeti.Polynomial.lSeriesPowerSum (addNextCoeffWeight (p := p) 0) n +
            (∑ j ∈ Ico 1 d,
              TauCeti.Polynomial.lSeriesPowerSum (weightedMixedWeight (χ ^ j) A e 0) n) +
            ∑ a₀ ∈ A, ∑ r ∈ Ico 1 (Nat.gcd d (e a₀)),
              (weightedKummerRamRoot χ A e 0 a₀ r) ^ n) := fun {n} hn ↦ by
      classical
      have hsupp : (Function.support fun Q : Place (ZMod p) K ↦
          if Q.degree ∣ n then Q.degree else 0) ⊆
          ((Place.finite_setOf_degree_le hK n).toFinset : Set (Place (ZMod p) K)) := fun Q hQ ↦ by
        simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hQ
        exact (Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hQ.1)
      have hKsum : (placeDegreeDivSum (ZMod p) K n : ℂ) =
          ∑ Q ∈ (Place.finite_setOf_degree_le hK n).toFinset,
            if Q.degree ∣ n then (Q.degree : ℂ) else 0 := by
        rw [placeDegreeDivSum_def, finsum_eq_sum_of_support_subset _ hsupp, Nat.cast_sum]
        exact sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
      rw [hKsum, ← sum_filter_add_sum_filter_not _ (· ∈ Sinf),
        sum_subset (fun _ hQ ↦ (mem_filter.mp hQ).2) (fun Q hQ hnot ↦ by
          by_cases hdvd : Q.degree ∣ n
          · exact absurd (mem_filter.mpr
              ⟨(Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hdvd), hQ⟩) hnot
          · simp [hdvd]),
        show (∑ Q ∈ Finset.filter (· ∉ Sinf) (Place.finite_setOf_degree_le hK n).toFinset,
            if Q.degree ∣ n then (Q.degree : ℂ) else 0) =
          TauCeti.Polynomial.lSeriesPowerSum (addNextCoeffWeight (p := p) 0) n +
            (∑ j ∈ Ico 1 d,
              TauCeti.Polynomial.lSeriesPowerSum (weightedMixedWeight (χ ^ j) A e 0) n) +
            ∑ a₀ ∈ A, ∑ r ∈ Ico 1 (Nat.gcd d (e a₀)), (weightedKummerRamRoot χ A e 0 a₀ r) ^ n by
          rw [← kummer_weighted_finite_place_trace_sum he_pos hcov 0 hn]
          refine sum_congr rfl fun Q _ ↦ ?_
          change (if Q.degree ∣ n then (Q.degree : ℂ) else 0) =
            if Q.degree ∣ n then (Q.degree : ℂ) * (stdAddChar (((n / Q.degree : ℕ) : ZMod p) *
              placeTraceEval Q (algebraMap F K (RatFunc.C 0 * RatFunc.X))) : ℂ) else 0
          simp [placeTraceEval_zero]]
    have hZ_K : PowerSeries.map (Int.castRingHom ℂ) (zetaSeries (ZMod p) K) =
        (∏ Q ∈ Sinf, PowerSeries.eulerFactor ℂ Q.degree) *
          TauCeti.Polynomial.lSeries (addNextCoeffWeight (p := p) 0) *
          (∏ j ∈ Ico 1 d, weightedMixedLSeries (χ ^ j) A e 0) *
          PowerSeries.seqZeta (fun n ↦ ∑ a₀ ∈ A, ∑ r ∈ Ico 1 (Nat.gcd d (e a₀)),
            (weightedKummerRamRoot χ A e 0 a₀ r) ^ n) := by
      rw [show PowerSeries.map (Int.castRingHom ℂ) (zetaSeries (ZMod p) K) =
          PowerSeries.map (Rat.castHom ℂ)
            (PowerSeries.map (Int.castRingHom ℚ) (zetaSeries (ZMod p) K)) by ext k; simp,
        map_zetaSeries_eq_seqZeta hK, map_ratCast_seqZeta,
        show (∏ Q ∈ Sinf, PowerSeries.eulerFactor ℂ Q.degree) = PowerSeries.seqZeta
          (fun n ↦ ∑ Q ∈ Sinf, if Q.degree ∣ n then (Q.degree : ℂ) else 0) by
          rw [PowerSeries.seqZeta_sum]; refine prod_congr rfl fun Q hQ ↦ ?_
          rw [← show PowerSeries.map (Rat.castHom ℂ) (PowerSeries.eulerFactor ℚ Q.degree) =
              PowerSeries.eulerFactor ℂ Q.degree by ext k; simp [PowerSeries.coeff_eulerFactor],
            PowerSeries.eulerFactor_eq_seqZeta (hS_pos Q hQ), map_ratCast_seqZeta]
          exact PowerSeries.seqZeta_congr fun _ _ ↦ by split_ifs <;> simp,
        lSeries_eq_seqZeta (isMonicMultiplicative_addNextCoeffWeight (p := p) 0)]
      simp_rw [weightedMixedLSeries_eq_seqZeta]
      rw [← PowerSeries.seqZeta_sum, ← PowerSeries.seqZeta_add_apply,
        ← PowerSeries.seqZeta_add_apply, ← PowerSeries.seqZeta_add_apply]
      exact PowerSeries.seqZeta_congr fun n hn ↦ by
        simpa [add_assoc] using hseq_eq (Nat.pos_of_ne_zero hn)
    have hLK_coe : (((zetaPolynomial (ZMod p) K).map (Int.castRingHom ℂ) : ℂ[X]) :
        PowerSeries ℂ) =
        (1 - PowerSeries.X) * (1 - PowerSeries.C (p : ℂ) * PowerSeries.X) *
          PowerSeries.map (Int.castRingHom ℂ) (zetaSeries (ZMod p) K) := by
      rw [show (((zetaPolynomial (ZMod p) K).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
          PowerSeries.map (Int.castRingHom ℂ) (clearedZetaSeries (ZMod p) K) by
          rw [← coe_zetaPolynomial hK (exists_divisor_degree_eq_one hK hex)]; ext k; simp,
        clearedZetaSeries_def]
      simp only [map_mul, map_sub, map_one, PowerSeries.map_X, map_natCast, Nat.card_zmod]
    have hpoly_ps :
        (((zetaPolynomial (ZMod p) K).map (Int.castRingHom ℂ) *
            (∏ Q ∈ Sinf, (1 - (X : ℂ[X]) ^ Q.degree)) *
            ramClearingPoly χ A e 0 : ℂ[X]) : PowerSeries ℂ) =
        (((1 - (X : ℂ[X])) *
            ∏ j ∈ Ico 1 d, weightedMixedLPoly (χ ^ j) A e 0 (A.card - 1) : ℂ[X]) :
          PowerSeries ℂ) := by
      change coeToPowerSeries.ringHom _ = coeToPowerSeries.ringHom _
      simp only [map_mul, map_prod, map_sub, map_one, map_pow, coeToPowerSeries.ringHom_apply,
        coe_X]
      rw [prod_congr rfl fun j hj ↦
          coe_weightedMixedLPoly_zero_eq_of_exists_not_dvd hA e he_pos (hj_ndvd j hj),
        hLK_coe, hZ_K]
      calc _ = (1 - PowerSeries.X) *
              ((∏ Q ∈ Sinf, PowerSeries.eulerFactor ℂ Q.degree) *
                ∏ Q ∈ Sinf, (1 - PowerSeries.X ^ Q.degree)) *
              (TauCeti.Polynomial.lSeries (addNextCoeffWeight (p := p) 0) *
                (1 - PowerSeries.C (p : ℂ) * PowerSeries.X)) *
              (((ramClearingPoly χ A e 0 : ℂ[X]) : PowerSeries ℂ) *
                PowerSeries.seqZeta (fun n ↦ ∑ a₀ ∈ A, ∑ r ∈ Ico 1 (Nat.gcd d (e a₀)),
                  (weightedKummerRamRoot χ A e 0 a₀ r) ^ n)) *
              ∏ j ∈ Ico 1 d, weightedMixedLSeries (χ ^ j) A e 0 := by ring
        _ = _ := by
            rw [PowerSeries.prod_eulerFactor_mul_prod ℂ Sinf Place.degree hS_pos,
              lSeries_addNextCoeffWeight_zero_mul, coe_ramClearingPoly_mul_seqZeta,
              mul_one, mul_one, mul_one]
    set P := weightedMixedLPoly χ A e 0 (A.card - 1)
    have hP_dvd : P ∣ (zetaPolynomial (ZMod p) K).map (Int.castRingHom ℂ) *
        ((∏ Q ∈ Sinf, (1 - (X : ℂ[X]) ^ Q.degree)) * ramClearingPoly χ A e 0) := by
      rw [← mul_assoc, coe_injective ℂ hpoly_ps]
      have hdvd_p := dvd_prod_of_mem (fun j ↦ weightedMixedLPoly (χ ^ j) A e 0 (A.card - 1))
        (mem_Ico.mpr ⟨le_rfl, two_le_orderOf_mulChar hχ⟩)
      rw [pow_one] at hdvd_p; exact hdvd_p.mul_left _
    have hP_c0 : P.coeff 0 = 1 := by
      have h := congrArg (PowerSeries.coeff 0)
        (coe_weightedMixedLPoly_zero_eq_of_exists_not_dvd hA e he_pos h1_ndvd)
      rwa [coeff_coe, coeff_zero_weightedMixedLSeries] at h
    have hP_c1 : P.coeff 1 = ∑ x : ZMod p, χ (∏ a ∈ A, (x - a) ^ (e a)) := by
      have h := congrArg (PowerSeries.coeff 1)
        (coe_weightedMixedLPoly_zero_eq_of_exists_not_dvd hA e he_pos h1_ndvd)
      rw [coeff_coe, coeff_one_weightedMixedLSeries] at h
      simpa only [zero_mul, AddChar.map_zero_eq_one, mul_one] using h
    rw [← hP_c1, show ((A.card : ℝ) - 1) = ((A.card - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub hA.card_pos]; simp]
    refine norm_coeff_one_le_of_dvd_zeta_mul hK hex hP_c0
      (natDegree_weightedMixedLPoly_le χ A e 0 (A.card - 1)) hP_dvd fun ω hev ↦ ?_
    rw [eval_mul] at hev
    rcases mul_eq_zero.mp hev with hinf0 | hram0
    · rw [eval_prod, prod_eq_zero_iff] at hinf0; obtain ⟨Q, hQ, hQ0⟩ := hinf0
      simp only [eval_sub, eval_one, eval_pow, eval_X, sub_eq_zero] at hQ0
      have h1 : ‖ω⁻¹‖ ^ Q.degree = 1 := by rw [← norm_pow, hQ0.symm, norm_one]
      have hnorm_inv : ‖ω⁻¹‖ = 1 := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (pow_lt_one₀ (norm_nonneg _) hlt (hS_pos Q hQ).ne').ne h1
        · exact (one_lt_pow₀ hgt (hS_pos Q hQ).ne').ne' h1
      rw [norm_inv, inv_eq_one] at hnorm_inv; exact hnorm_inv
    · exact norm_eq_one_of_eval_ramClearingPoly_eq_zero χ A e 0 hram0
  · set x_F : F := RatFunc.C b * RatFunc.X; set x_K : K := algebraMap F K x_F
    obtain ⟨Q₀, hQ₀⟩ : Sinf.Nonempty := by
      obtain ⟨Qinf, hQinf⟩ := Place.restrict_surjective_of_finiteDimensional (k' := ZMod p)
        (F' := K) hF hK (Place.infty (ZMod p))
      exact ⟨Qinf, (Set.Finite.mem_toFinset _).mpr hQinf⟩
    set m : Place (ZMod p) K → ℕ := fun Q ↦ Place.ramificationIdx F Q
    have hord_xF : (Place.infty (ZMod p)).ord x_F = -1 := by
      rw [Place.ord_infty, RatFunc.intDegree_mul (by simp [hb]) RatFunc.X_ne_zero,
        RatFunc.intDegree_C, RatFunc.intDegree_X]; omega
    have hord : ∀ Q ∈ Sinf, Q.ord x_K = -(m Q : ℤ) := fun Q hQ ↦ by
      rw [Place.ord_algebraMap_restrict (ZMod p) F Q x_F, (Set.Finite.mem_toFinset _).mp hQ,
        hord_xF, mul_neg_one]
    have hprime : ∀ Q ∈ Sinf, ¬ p ∣ m Q := fun Q _ ↦
      Nat.not_dvd_of_pos_of_lt (Place.ramificationIdx_pos F Q)
        (lt_of_le_of_lt ((Place.ramificationIdx_le_finrank F Q).trans_eq hcov.finrank_eq)
          (orderOf_mulChar_lt_prime χ))
    have hreg : ∀ Q : Place (ZMod p) K, Q ∉ Sinf → x_K ∈ Q.integers := fun Q hQ ↦ by
      rcases Place.eq_infty_or_exists_eq_adicOfIrreducible (Q.restrict (ZMod p) F) with
        hinf | ⟨q, hqi, hqeq⟩
      · exact absurd ((Set.Finite.mem_toFinset _).mpr hinf) hQ
      · rw [← Place.mem_integers_restrict_iff (ZMod p) F Q x_F, hqeq,
          show x_F = algebraMap (ZMod p)[X] F (C b * X) by rw [map_mul]; rfl]
        exact algebraMap_mem_integers_adicOfIrreducible hqi (C b * X)
    have hCharK : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
    have hord₀_neg : Q₀.ord x_K < 0 := by
      rw [hord Q₀ hQ₀]; dsimp only [m]; have := Place.ramificationIdx_pos F Q₀; omega
    have hord₀_ndvd : ¬ (p : ℤ) ∣ Q₀.ord x_K := by
      rw [hord Q₀ hQ₀, dvd_neg]; exact_mod_cast hprime Q₀ hQ₀
    have hx_ne : ∀ w : K, w ^ p - w ≠ x_K :=
      ne_pow_sub_self_of_exists_reduced_artinSchreier_pole (v := Q₀.valuation) p
        ⟨0, by simpa only [zero_pow (Fact.out : p.Prime).ne_zero, sub_self, sub_zero,
          Place.ord_valuation] using hord₀_neg,
          by simpa only [zero_pow (Fact.out : p.Prime).ne_zero, sub_self, sub_zero,
            Place.ord_valuation] using hord₀_ndvd⟩
    have hFactAS : Fact (Irreducible (X ^ p - X - C x_K : K[X])) :=
      ⟨ArtinSchreier.irreducible_X_pow_sub_X_sub_C p hx_ne⟩
    let E := AdjoinRoot (X ^ p - X - C x_K : K[X])
    set z : E := AdjoinRoot.root (X ^ p - X - C x_K : K[X])
    have hz : z ^ p - z = algebraMap K E x_K := ArtinSchreier.root_pow_sub_root_of_dvd dvd_rfl
    have hgenE : K⟮z⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _
    let instSpE := ArtinSchreier.isSplittingField hz hgenE
    have hFinKE : FiniteDimensional K E := IsSplittingField.finiteDimensional E (X ^ p - X - C x_K)
    have hE : IsFunctionField (ZMod p) E := hK.finite_extension
    have hexE := isIntegrallyClosedIn_of_exists_reduced_artinSchreier_pole hK hex p hgenE hz Q₀
      ⟨0, by simpa only [zero_pow (Fact.out : p.Prime).ne_zero, sub_self, sub_zero] using hord₀_neg,
        by simpa only [zero_pow (Fact.out : p.Prime).ne_zero, sub_self, sub_zero] using hord₀_ndvd⟩
    have hL_eq : ∀ a : ZMod p, a ≠ 0 →
        artinSchreierLSeries Sinf x_K a *
          ((ramClearingPoly χ A e (a * b) : ℂ[X]) : PowerSeries ℂ) =
        ∏ j ∈ Ico 1 d, weightedMixedLSeries (χ ^ j) A e (a * b) := by
      intro a ha; classical
      have htrace_eq : ∀ n, n ≠ 0 → artinSchreierTraceSum Sinf x_K a n =
          TauCeti.Polynomial.lSeriesPowerSum (addNextCoeffWeight (a * b)) n +
            (∑ j ∈ Ico 1 d,
              TauCeti.Polynomial.lSeriesPowerSum (weightedMixedWeight (χ ^ j) A e (a * b)) n) +
            ∑ a₀ ∈ A, ∑ r ∈ Ico 1 (Nat.gcd d (e a₀)),
              (weightedKummerRamRoot χ A e (a * b) a₀ r) ^ n := fun n hn0 ↦ by
        have hn : 0 < n := Nat.pos_of_ne_zero hn0
        have hsupp : (Function.support fun Q : Place (ZMod p) K ↦
            if Q ∉ Sinf ∧ Q.degree ∣ n then (Q.degree : ℂ) *
              (stdAddChar (a * ((n / Q.degree : ℕ) : ZMod p) * placeTraceEval Q x_K) : ℂ)
            else 0) ⊆
            ((Finset.filter (· ∉ Sinf) (Place.finite_setOf_degree_le hK n).toFinset) :
              Set (Place (ZMod p) K)) := fun Q hQ ↦ by
          simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hQ
          exact mem_coe.mpr (mem_filter.mpr
            ⟨(Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hQ.1.2), hQ.1.1⟩)
        rw [artinSchreierTraceSum_def, finsum_eq_sum_of_support_subset _ hsupp,
          ← kummer_weighted_finite_place_trace_sum he_pos hcov (a * b) hn]
        refine sum_congr rfl fun Q hQ ↦ ?_
        have hQnot : Q ∉ Sinf := (mem_filter.mp hQ).2
        change (if Q ∉ Sinf ∧ Q.degree ∣ n then (Q.degree : ℂ) *
            (stdAddChar (a * ((n / Q.degree : ℕ) : ZMod p) * placeTraceEval Q x_K) : ℂ) else 0) =
          if Q.degree ∣ n then (Q.degree : ℂ) * (stdAddChar (((n / Q.degree : ℕ) : ZMod p) *
            placeTraceEval Q (algebraMap F K (RatFunc.C (a * b) * RatFunc.X))) : ℂ) else 0
        simp only [hQnot, not_false_eq_true, true_and]; split_ifs with hdvd
        · congr 2
          have hCa := DFunLike.congr_fun (RatFunc.algebraMap_eq_C (K := ZMod p)) a
          have hxmul : algebraMap F K (RatFunc.C (a * b) * RatFunc.X) =
              algebraMap (ZMod p) K a * x_K := by
            rw [show RatFunc.C (a * b) * RatFunc.X = algebraMap (ZMod p) F a * x_F by
                rw [hCa, map_mul, mul_assoc], map_mul,
              ← IsScalarTower.algebraMap_apply (ZMod p) F K]
          rw [hxmul, placeTraceEval_smul Q a (hreg Q hQnot)]; ring
        · rfl
      rw [artinSchreierLSeries_def, PowerSeries.seqZeta_congr htrace_eq,
        PowerSeries.seqZeta_add_apply, PowerSeries.seqZeta_add_apply,
        PowerSeries.seqZeta_sum, mul_assoc,
        mul_comm (PowerSeries.seqZeta fun n ↦ ∑ a₀ ∈ A, _),
        coe_ramClearingPoly_mul_seqZeta, mul_one,
        ← lSeries_eq_seqZeta (isMonicMultiplicative_addNextCoeffWeight (a * b)),
        lSeries_addNextCoeffWeight_ne_zero (mul_ne_zero ha hb), one_mul]
      simp_rw [weightedMixedLSeries_eq_seqZeta]
    have hpoly_ps :
        (((zetaPolynomial (ZMod p) E).map (Int.castRingHom ℂ) *
            ∏ a ∈ univ.erase (0 : ZMod p), ramClearingPoly χ A e (a * b) : ℂ[X]) :
          PowerSeries ℂ) =
        (((zetaPolynomial (ZMod p) K).map (Int.castRingHom ℂ) *
            ∏ a ∈ univ.erase (0 : ZMod p),
              ∏ j ∈ Ico 1 d, weightedMixedLPoly (χ ^ j) A e (a * b) A.card : ℂ[X]) :
          PowerSeries ℂ) := by
      have hL1 : (((zetaPolynomial (ZMod p) E).map (Int.castRingHom ℂ) *
            ∏ a ∈ univ.erase (0 : ZMod p), ramClearingPoly χ A e (a * b) : ℂ[X]) :
          PowerSeries ℂ) =
          (((zetaPolynomial (ZMod p) E).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) *
            ∏ a ∈ univ.erase (0 : ZMod p),
              ((ramClearingPoly χ A e (a * b) : ℂ[X]) : PowerSeries ℂ) := by
        change coeToPowerSeries.ringHom _ = _; simp only [map_mul, map_prod]; rfl
      have hR1 : (((zetaPolynomial (ZMod p) K).map (Int.castRingHom ℂ) *
            ∏ a ∈ univ.erase (0 : ZMod p),
              ∏ j ∈ Ico 1 d, weightedMixedLPoly (χ ^ j) A e (a * b) A.card : ℂ[X]) :
          PowerSeries ℂ) =
          (((zetaPolynomial (ZMod p) K).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) *
            ∏ a ∈ univ.erase (0 : ZMod p),
              ∏ j ∈ Ico 1 d,
                ((weightedMixedLPoly (χ ^ j) A e (a * b) A.card : ℂ[X]) : PowerSeries ℂ) := by
        change coeToPowerSeries.ringHom _ = _; simp only [map_mul, map_prod]; rfl
      rw [hL1, hR1, zetaPolynomial_artinSchreier_eq_prod hK hex hgenE hz Sinf m ⟨Q₀, hQ₀⟩
        hord hprime hreg, mul_assoc, ← prod_mul_distrib]
      congr 1; refine prod_congr rfl fun a ha ↦ ?_
      rw [hL_eq a (mem_erase.mp ha).1]
      exact prod_congr rfl fun j hj ↦
        (coe_weightedMixedLPoly_eq_of_exists_not_dvd e he_pos (hj_ndvd j hj) (a * b)).symm
    set P := weightedMixedLPoly χ A e b A.card
    have hP_dvd : P ∣ (zetaPolynomial (ZMod p) E).map (Int.castRingHom ℂ) *
        ∏ a ∈ univ.erase (0 : ZMod p), ramClearingPoly χ A e (a * b) := by
      rw [coe_injective ℂ hpoly_ps]
      have hdvd := dvd_prod_of_mem
        (fun j ↦ weightedMixedLPoly (χ ^ j) A e ((1 : ZMod p) * b) A.card)
        (mem_Ico.mpr ⟨le_rfl, two_le_orderOf_mulChar hχ⟩)
      rw [show weightedMixedLPoly (χ ^ 1) A e ((1 : ZMod p) * b) A.card = P by
        rw [pow_one, one_mul]] at hdvd
      exact (hdvd.trans (dvd_prod_of_mem
        (fun a ↦ ∏ j ∈ Ico 1 d, weightedMixedLPoly (χ ^ j) A e (a * b) A.card)
        (mem_erase.mpr ⟨one_ne_zero, mem_univ 1⟩))).mul_left _
    have hP_c0 : P.coeff 0 = 1 := by
      have h := congrArg (PowerSeries.coeff 0)
        (coe_weightedMixedLPoly_eq_of_exists_not_dvd e he_pos h1_ndvd b)
      rwa [coeff_coe, coeff_zero_weightedMixedLSeries] at h
    have hP_c1 : P.coeff 1 =
        ∑ x : ZMod p, χ (∏ a ∈ A, (x - a) ^ (e a)) * (stdAddChar (b * x) : ℂ) := by
      have h := congrArg (PowerSeries.coeff 1)
        (coe_weightedMixedLPoly_eq_of_exists_not_dvd e he_pos h1_ndvd b)
      rwa [coeff_coe, coeff_one_weightedMixedLSeries] at h
    rw [← hP_c1]
    refine norm_coeff_one_le_of_dvd_zeta_mul hE hexE hP_c0
      (natDegree_weightedMixedLPoly_le χ A e b A.card) hP_dvd fun ω hev ↦ ?_
    rw [eval_prod, prod_eq_zero_iff] at hev; obtain ⟨a, _, ha0⟩ := hev
    exact norm_eq_one_of_eval_ramClearingPoly_eq_zero χ A e (a * b) ha0

private lemma weighted_kummer_bounds {χ : MulChar (ZMod p) ℂ}
    {A : Finset (ZMod p)} (e : ZMod p → ℕ) (he : ∃ a ∈ A, ¬ orderOf χ ∣ e a) :
    ‖∑ x : ZMod p, χ (∏ a ∈ A, (x - a) ^ (e a))‖ ≤ ((A.card : ℝ) - 1) * Real.sqrt p ∧
      ∀ b : ZMod p,
        ‖∑ x : ZMod p, χ (∏ a ∈ A, (x - a) ^ (e a)) * (stdAddChar (b * x) : ℂ)‖ ≤
          (A.card : ℝ) * Real.sqrt p := by
  obtain ⟨a₀, ha₀, ha₀_ndvd⟩ := he
  set A' := A.filter (fun a ↦ 1 ≤ e a)
  have ha₀' : a₀ ∈ A' := mem_filter.mpr ⟨ha₀, Nat.pos_of_ne_zero fun h0 ↦
    ha₀_ndvd (h0 ▸ dvd_zero _)⟩
  have hA' : A'.Nonempty := ⟨a₀, ha₀'⟩
  have he_pos : ∀ a ∈ A', 1 ≤ e a := fun a ha ↦ (mem_filter.mp ha).2
  set d := orderOf χ; set m := Nat.gcd d (A'.gcd e)
  have hm_dvd_d : m ∣ d := Nat.gcd_dvd_left d (A'.gcd e)
  have hm_dvd_gcd : m ∣ A'.gcd e := Nat.gcd_dvd_right d (A'.gcd e)
  have hg_pos : 0 < A'.gcd e := Nat.pos_of_ne_zero fun hg0 ↦ by
    have hdvd : A'.gcd e ∣ e a₀ := Finset.gcd_dvd ha₀'
    rw [hg0, zero_dvd_iff] at hdvd; have := he_pos a₀ ha₀'; omega
  have hm_pos : 0 < m := Nat.gcd_pos_of_pos_right d hg_pos
  have hm_ne_d : m ≠ d := fun hmd ↦ ha₀_ndvd (dvd_trans (hmd ▸ hm_dvd_gcd) (Finset.gcd_dvd ha₀'))
  set χ' : MulChar (ZMod p) ℂ := χ ^ m
  set e' : ZMod p → ℕ := fun a ↦ e a / m
  have hd'_eq : orderOf χ' = d / m := by
    rw [orderOf_pow' χ hm_pos.ne', Nat.gcd_eq_right hm_dvd_d]
  have hχ' : χ' ≠ 1 := fun h1 ↦ by
    rw [orderOf_eq_one_iff.mpr h1] at hd'_eq
    have hmul := Nat.div_mul_cancel hm_dvd_d
    rw [← hd'_eq, one_mul] at hmul; exact hm_ne_d hmul
  have hm_dvd_e : ∀ a ∈ A', m ∣ e a := fun a ha ↦ dvd_trans hm_dvd_gcd (Finset.gcd_dvd ha)
  have he'_pos : ∀ a ∈ A', 1 ≤ e' a := fun a ha ↦
    Nat.div_pos (Nat.le_of_dvd (he_pos a ha) (hm_dvd_e a ha)) hm_pos
  have hgcd_eq : A'.gcd e = m * A'.gcd e' := by
    refine Nat.dvd_antisymm ?_ ?_
    · obtain ⟨k, hk⟩ := hm_dvd_gcd
      have hk_dvd : k ∣ A'.gcd e' := Finset.dvd_gcd fun a ha ↦ by
        apply Nat.dvd_of_mul_dvd_mul_left hm_pos
        rw [← hk, Nat.mul_div_cancel' (hm_dvd_e a ha)]; exact Finset.gcd_dvd ha
      rw [hk]; exact mul_dvd_mul_left m hk_dvd
    · exact Finset.dvd_gcd fun a ha ↦
        calc m * A'.gcd e' ∣ m * e' a := mul_dvd_mul_left m (Finset.gcd_dvd ha)
          _ = e a := Nat.mul_div_cancel' (hm_dvd_e a ha)
  have hgcd' : Nat.gcd (orderOf χ') (A'.gcd e') = 1 := by
    have hmul : m * 1 = m * Nat.gcd (orderOf χ') (A'.gcd e') := by
      rw [mul_one, ← Nat.gcd_mul_left, hd'_eq, Nat.mul_div_cancel' hm_dvd_d, ← hgcd_eq]
    exact Nat.eq_of_mul_eq_mul_left hm_pos hmul.symm
  have hχ_eq : ∀ x : ZMod p, χ (∏ a ∈ A, (x - a) ^ (e a)) = χ' (∏ a ∈ A', (x - a) ^ (e' a)) := by
    intro x
    have hfilt : ∏ a ∈ A, (x - a) ^ (e a) = ∏ a ∈ A', (x - a) ^ (e a) :=
      (prod_filter_of_ne fun a _ hne ↦ by
        by_contra hle
        exact hne (by rw [Nat.lt_one_iff.mp (not_le.mp hle), pow_zero])).symm
    have hprod : ∏ a ∈ A', (x - a) ^ (e a) = (∏ a ∈ A', (x - a) ^ (e' a)) ^ m := by
      rw [← prod_pow]
      exact prod_congr rfl fun a ha ↦ by rw [← pow_mul, Nat.div_mul_cancel (hm_dvd_e a ha)]
    rw [hfilt, hprod, mulChar_map_pow_of_ne_zero χ _ hm_pos.ne']
  obtain ⟨h0, hne⟩ := weighted_kummer_bounds_of_coprime hχ' hA' e' he'_pos hgcd'
  have hcard_le : (A'.card : ℝ) ≤ (A.card : ℝ) := Nat.cast_le.mpr (card_filter_le A _)
  have h0' : ‖∑ x : ZMod p, χ (∏ a ∈ A, (x - a) ^ (e a))‖ ≤ ((A.card : ℝ) - 1) * Real.sqrt p := by
    simp_rw [hχ_eq]
    exact h0.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg p))
  refine ⟨h0', fun b ↦ ?_⟩
  rcases eq_or_ne b 0 with rfl | hb
  · simp only [zero_mul, AddChar.map_zero_eq_one, mul_one]
    exact h0'.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg p))
  · simp_rw [hχ_eq]
    exact (hne b hb).trans (mul_le_mul_of_nonneg_right hcard_le (Real.sqrt_nonneg p))

/-- **Sharp Weil bound for prime-power multiplicative character sums** over `ZMod p`: for any
prime `p`, multiplicative character `χ : MulChar (ZMod p) ℂ`, finite `A : Finset (ZMod p)`, and
exponents `e : ZMod p → ℕ` not all divisible by `orderOf χ` (which entails `χ ≠ 1` and
`A.Nonempty`), $\|\sum_x \chi(\prod_{a \in A} (x - a)^{e(a)})\| \le (|A| - 1)\sqrt{p}$. -/
public theorem norm_sum_mulChar_prod_sub_pow_le
    {χ : MulChar (ZMod p) ℂ} {A : Finset (ZMod p)}
    (e : ZMod p → ℕ) (he : ∃ a ∈ A, ¬ orderOf χ ∣ e a) :
    ‖∑ x : ZMod p, χ (∏ a ∈ A, (x - a) ^ (e a))‖ ≤ ((A.card : ℝ) - 1) * Real.sqrt p :=
  (weighted_kummer_bounds e he).1

/-- **Sharp Weil--Perelmuter bound for prime-power mixed character sums** over `ZMod p`: for any
prime `p`, multiplicative character `χ : MulChar (ZMod p) ℂ`, additive frequency `b : ZMod p`,
finite `A : Finset (ZMod p)`, and exponents `e : ZMod p → ℕ` not all divisible by `orderOf χ`,
$\|\sum_x \chi(\prod_{a \in A} (x - a)^{e(a)}) e_p(b x)\| \le |A|\sqrt{p}$. -/
public theorem norm_sum_mulChar_prod_sub_pow_mul_stdAddChar_le
    {χ : MulChar (ZMod p) ℂ} (b : ZMod p) {A : Finset (ZMod p)}
    (e : ZMod p → ℕ) (he : ∃ a ∈ A, ¬ orderOf χ ∣ e a) :
    ‖∑ x : ZMod p, χ (∏ a ∈ A, (x - a) ^ (e a)) * (stdAddChar (b * x) : ℂ)‖ ≤
      (A.card : ℝ) * Real.sqrt p :=
  (weighted_kummer_bounds e he).2 b

/-- Additive-shift variant of the sharp Weil bound for prime-power multiplicative character
sums. -/
public theorem norm_sum_mulChar_prod_add_pow_le
    {χ : MulChar (ZMod p) ℂ} {A : Finset (ZMod p)}
    (e : ZMod p → ℕ) (he : ∃ a ∈ A, ¬ orderOf χ ∣ e a) :
    ‖∑ x : ZMod p, χ (∏ a ∈ A, (x + a) ^ (e a))‖ ≤ ((A.card : ℝ) - 1) * Real.sqrt p := by
  set A' := A.image (fun a : ZMod p ↦ -a)
  set e' : ZMod p → ℕ := fun a ↦ e (-a)
  rw [show (∑ x : ZMod p, χ (∏ a ∈ A, (x + a) ^ (e a))) =
      ∑ x : ZMod p, χ (∏ a ∈ A', (x - a) ^ (e' a)) from
    sum_congr rfl fun _ _ ↦ by
      rw [prod_image (fun _ _ _ _ h ↦ neg_injective h)]
      congr 1; exact prod_congr rfl fun a _ ↦ by dsimp only [e']; rw [neg_neg, sub_neg_eq_add],
    ← card_image_of_injective A neg_injective]
  obtain ⟨a₀, ha₀, ha₀_ndvd⟩ := he
  exact norm_sum_mulChar_prod_sub_pow_le e'
    ⟨-a₀, mem_image_of_mem _ ha₀, by simpa only [e', neg_neg] using ha₀_ndvd⟩

/-- Additive-shift variant of the sharp Weil--Perelmuter bound for prime-power mixed character
sums. -/
public theorem norm_sum_mulChar_prod_add_pow_mul_stdAddChar_le
    {χ : MulChar (ZMod p) ℂ} (b : ZMod p) {A : Finset (ZMod p)}
    (e : ZMod p → ℕ) (he : ∃ a ∈ A, ¬ orderOf χ ∣ e a) :
    ‖∑ x : ZMod p, χ (∏ a ∈ A, (x + a) ^ (e a)) * (stdAddChar (b * x) : ℂ)‖ ≤
      (A.card : ℝ) * Real.sqrt p := by
  set A' := A.image (fun a : ZMod p ↦ -a)
  set e' : ZMod p → ℕ := fun a ↦ e (-a)
  rw [show (∑ x : ZMod p, χ (∏ a ∈ A, (x + a) ^ (e a)) * (stdAddChar (b * x) : ℂ)) =
      ∑ x : ZMod p, χ (∏ a ∈ A', (x - a) ^ (e' a)) * (stdAddChar (b * x) : ℂ) from
    sum_congr rfl fun _ _ ↦ by
      rw [prod_image (fun _ _ _ _ h ↦ neg_injective h)]
      congr 2; exact prod_congr rfl fun a _ ↦ by dsimp only [e']; rw [neg_neg, sub_neg_eq_add],
    ← card_image_of_injective A neg_injective]
  obtain ⟨a₀, ha₀, ha₀_ndvd⟩ := he
  exact norm_sum_mulChar_prod_sub_pow_mul_stdAddChar_le b e'
    ⟨-a₀, mem_image_of_mem _ ha₀, by simpa only [e', neg_neg] using ha₀_ndvd⟩

end WeightedWeilPerelmuterBounds

/-! ### 5. Non-vacuity witnesses (`p = 7` sextic character) and sharpness counterexamples -/

section Witnesses

private noncomputable def omega6 : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

private lemma omega6_sq : omega6 ^ 2 = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp only [omega6, sq, Complex.mul_re]; ring_nf; rw [hsq]; norm_num
  · simp only [omega6, sq, Complex.mul_im]; ring_nf

private lemma omega6_cube : omega6 ^ 3 = -1 := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, omega6_sq]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp only [omega6, Complex.mul_re, Complex.neg_re, Complex.one_re]; ring_nf; rw [hsq]; norm_num
  · simp only [omega6, Complex.mul_im, Complex.neg_im, Complex.one_im]; ring_nf

private lemma omega6_pow_six : omega6 ^ 6 = 1 := by
  rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, omega6_cube]; norm_num

private lemma omega6_pow_ne_one {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k < 6) : omega6 ^ k ≠ 1 := by
  intro h; have hre := congrArg Complex.re h
  interval_cases k
  · simp [omega6] at hre
  · rw [omega6_sq] at hre; norm_num at hre
  · rw [omega6_cube] at hre; norm_num at hre
  · rw [show (4 : ℕ) = 3 + 1 by rfl, pow_add, pow_one, omega6_cube, neg_one_mul] at hre
    simp [omega6] at hre; norm_num at hre
  · rw [show (5 : ℕ) = 3 + 2 by rfl, pow_add, omega6_cube, neg_one_mul, omega6_sq] at hre
    norm_num at hre

private def sexticMod7Exp (x : ZMod 7) : ℕ :=
  if x = 1 then 0 else if x = 3 then 1 else if x = 2 then 2 else
  if x = 6 then 3 else if x = 4 then 4 else if x = 5 then 5 else 0

private lemma sexticMod7Exp_add : ∀ u v : ZMod 7, u ≠ 0 → v ≠ 0 →
    (sexticMod7Exp u + sexticMod7Exp v) % 6 = sexticMod7Exp (u * v) := by decide

private lemma sexticMod7Exp_three : sexticMod7Exp 3 = 1 := by decide

private lemma three_zmod7_ne_zero : (3 : ZMod 7) ≠ 0 := by decide

private lemma pair_zmod7_card : ({0, 1} : Finset (ZMod 7)).card = 2 := by decide

private lemma gcd_sextic_one :
    Nat.gcd 6 (({0, 1} : Finset (ZMod 7)).gcd fun a ↦ if a = 0 then 2 else 3) = 1 := by decide

private lemma gcd_sextic_two :
    Nat.gcd 6 (({0, 1} : Finset (ZMod 7)).gcd fun a ↦ if a = 0 then 2 else 4) = 2 := by decide

private noncomputable def sexticMod7Char (h7 : Fact (Nat.Prime 7)) : MulChar (ZMod 7) ℂ where
  toFun x := if x = 0 then 0 else omega6 ^ (sexticMod7Exp x)
  map_one' := by simp [sexticMod7Exp]
  map_mul' a b := by
    have := h7
    by_cases ha : a = 0
    · subst ha; simp
    · by_cases hb : b = 0
      · subst hb; simp
      · have hab : a * b ≠ 0 := mul_ne_zero ha hb
        simp only [ha, hb, hab, ↓reduceIte, ← pow_add]
        rw [← Nat.div_add_mod (sexticMod7Exp a + sexticMod7Exp b) 6, pow_add, pow_mul,
          omega6_pow_six, one_pow, one_mul, sexticMod7Exp_add a b ha hb]
  map_nonunit' a ha := by
    have := h7
    have h0 : a = 0 := not_ne_iff.mp fun hne ↦ ha (isUnit_iff_ne_zero.mpr hne)
    simp [h0]

private lemma orderOf_sexticMod7Char (h7 : Fact (Nat.Prime 7)) :
    orderOf (sexticMod7Char h7) = 6 := by
  have := h7
  have h6 : sexticMod7Char h7 ^ 6 = 1 := by
    ext u; rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
    have hu : (u : ZMod 7) ≠ 0 := u.ne_zero
    change (if (u : ZMod 7) = 0 then 0 else omega6 ^ (sexticMod7Exp u)) ^ 6 = 1
    rw [ite_eq_right (fun h ↦ absurd h hu), ← pow_mul, mul_comm _ 6, pow_mul, omega6_pow_six,
      one_pow]
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one h6) ?_
  by_contra hndvd
  have hpos : 0 < orderOf (sexticMod7Char h7) :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨6, by decide, h6⟩)
  have hle : orderOf (sexticMod7Char h7) ≤ 6 :=
    Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one h6)
  have hlt : orderOf (sexticMod7Char h7) < 6 :=
    lt_of_le_of_ne hle fun heq ↦ hndvd (heq ▸ dvd_rfl)
  have h3 := congrArg (fun ψ : MulChar (ZMod 7) ℂ ↦ ψ 3) (pow_orderOf_eq_one (sexticMod7Char h7))
  rw [MulChar.pow_apply' (sexticMod7Char h7) hpos.ne' 3,
    MulChar.one_apply (isUnit_iff_ne_zero.mpr three_zmod7_ne_zero)] at h3
  change (if (3 : ZMod 7) = 0 then 0 else omega6 ^ (sexticMod7Exp 3)) ^
    orderOf (sexticMod7Char h7) = 1 at h3
  rw [ite_eq_right (fun h ↦ absurd h three_zmod7_ne_zero), sexticMod7Exp_three, pow_one] at h3
  exact omega6_pow_ne_one hpos hlt h3

private lemma sextic_mod_seven_witness (h7 : Fact (Nat.Prime 7)) (e : ZMod 7 → ℕ)
    (he0 : e 0 = 2) (he1 : e 1 = 3 ∨ e 1 = 4) :
    let A : Finset (ZMod 7) := {0, 1}
    PowerSeries.coeff 2 (weightedMixedLSeries (sexticMod7Char h7) A e 0) = 0 ∧
      ‖∑ x : ZMod 7, sexticMod7Char h7 (∏ a ∈ A, (x - a) ^ (e a))‖ ≤
        ((A.card : ℝ) - 1) * Real.sqrt 7 ∧
      ‖∑ x : ZMod 7, sexticMod7Char h7 (∏ a ∈ A, (x - a) ^ (e a)) *
          (stdAddChar (1 * x) : ℂ)‖ ≤
        (A.card : ℝ) * Real.sqrt 7 := by
  have := h7
  set A : Finset (ZMod 7) := {0, 1}
  have hord : orderOf (sexticMod7Char h7) = 6 := orderOf_sexticMod7Char h7
  have he : ∀ a ∈ A, 1 ≤ e a ∧ e a < orderOf (sexticMod7Char h7) := fun a ha ↦ by
    rw [hord]; simp only [A, mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · omega
    · rcases he1 with h | h <;> omega
  have he' : ∃ a ∈ A, ¬ orderOf (sexticMod7Char h7) ∣ e a :=
    ⟨0, by simp [A], by rw [hord, he0]; decide⟩
  exact ⟨coeff_weightedMixedLSeries_eq_zero ⟨0, by simp [A]⟩ e he 0
      (Or.inr ⟨pair_zmod7_card, rfl⟩),
    norm_sum_mulChar_prod_sub_pow_le e he',
    norm_sum_mulChar_prod_sub_pow_mul_stdAddChar_le 1 e he'⟩

/-- **Non-vacuity witness (`p = 7`, sextic character, `gcd(6, e) = 1`)**: for `χ` of order `6`,
`A = {0, 1}`, and `e 0 = 2, e 1 = 3` (so `gcd(6, gcd(2, 3)) = 1`), the hypotheses of both
Lagrange vanishing (`[X^2] weightedMixedLSeries χ A e 0 = 0`) and the Weil / Weil--Perelmuter bounds
hold simultaneously. -/
public theorem nonvacuity_sextic_mod_seven_gcd_one :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let A : Finset (ZMod 7) := {0, 1}
    let e : ZMod 7 → ℕ := fun a ↦ if a = 0 then 2 else 3
    ∃ χ : MulChar (ZMod 7) ℂ, orderOf χ = 6 ∧ Nat.gcd (orderOf χ) (A.gcd e) = 1 ∧
      PowerSeries.coeff 2 (weightedMixedLSeries χ A e 0) = 0 ∧
      ‖∑ x : ZMod 7, χ (∏ a ∈ A, (x - a) ^ (e a))‖ ≤ ((A.card : ℝ) - 1) * Real.sqrt 7 ∧
      ‖∑ x : ZMod 7, χ (∏ a ∈ A, (x - a) ^ (e a)) * (stdAddChar (1 * x) : ℂ)‖ ≤
        (A.card : ℝ) * Real.sqrt 7 := by
  let h7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  set A : Finset (ZMod 7) := {0, 1}
  set e : ZMod 7 → ℕ := fun a ↦ if a = 0 then 2 else 3
  have hgcd : Nat.gcd (orderOf (sexticMod7Char h7)) (A.gcd e) = 1 := by
    rw [orderOf_sexticMod7Char h7]; exact gcd_sextic_one
  obtain ⟨h1, h2, h3⟩ := sextic_mod_seven_witness h7 e rfl (Or.inl rfl)
  exact ⟨sexticMod7Char h7, orderOf_sexticMod7Char h7, hgcd, h1, h2, h3⟩

/-- **Non-vacuity witness (`p = 7`, sextic character, `gcd(6, e) = 2`)**: for `χ` of order `6`,
`A = {0, 1}`, and `e 0 = 2, e 1 = 4` (so `gcd(6, gcd(2, 4)) = 2`), the hypotheses of both
Lagrange vanishing (`[X^2] weightedMixedLSeries χ A e 0 = 0`) and the Weil / Weil--Perelmuter bounds
hold simultaneously. -/
public theorem nonvacuity_sextic_mod_seven_gcd_two :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let A : Finset (ZMod 7) := {0, 1}
    let e : ZMod 7 → ℕ := fun a ↦ if a = 0 then 2 else 4
    ∃ χ : MulChar (ZMod 7) ℂ, orderOf χ = 6 ∧ Nat.gcd (orderOf χ) (A.gcd e) = 2 ∧
      PowerSeries.coeff 2 (weightedMixedLSeries χ A e 0) = 0 ∧
      ‖∑ x : ZMod 7, χ (∏ a ∈ A, (x - a) ^ (e a))‖ ≤ ((A.card : ℝ) - 1) * Real.sqrt 7 ∧
      ‖∑ x : ZMod 7, χ (∏ a ∈ A, (x - a) ^ (e a)) * (stdAddChar (1 * x) : ℂ)‖ ≤
        (A.card : ℝ) * Real.sqrt 7 := by
  let h7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  set A : Finset (ZMod 7) := {0, 1}
  set e : ZMod 7 → ℕ := fun a ↦ if a = 0 then 2 else 4
  have hgcd : Nat.gcd (orderOf (sexticMod7Char h7)) (A.gcd e) = 2 := by
    rw [orderOf_sexticMod7Char h7]; exact gcd_sextic_two
  obtain ⟨h1, h2, h3⟩ := sextic_mod_seven_witness h7 e rfl (Or.inr rfl)
  exact ⟨sexticMod7Char h7, orderOf_sexticMod7Char h7, hgcd, h1, h2, h3⟩

/-- **Necessity of `χ ≠ 1`**: at `p = 5` with `χ = 1`, `A = {0}`, and `e = 2`, the sum equals `4`,
strictly exceeding `1 * √5`. -/
public theorem counterexample_weighted_trivial_mulChar_mod_five :
    ‖∑ x : ZMod 5, (1 : MulChar (ZMod 5) ℂ) (∏ a ∈ ({0} : Finset (ZMod 5)), (x - a) ^ 2)‖ >
      (({0} : Finset (ZMod 5)).card : ℝ) * Real.sqrt 5 := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have heq : (∑ x : ZMod 5, (1 : MulChar (ZMod 5) ℂ)
      (∏ a ∈ ({0} : Finset (ZMod 5)), (x - a) ^ 2)) = 4 := by
    simp only [prod_singleton, sub_zero]
    rw [← add_sum_erase _ _ (mem_univ (0 : ZMod 5)),
      show ((0 : ZMod 5) ^ 2) = 0 by norm_num, MulChar.map_nonunit _ not_isUnit_zero, zero_add,
      sum_congr rfl fun x hx ↦ MulChar.one_apply (pow_ne_zero 2 (mem_erase.mp hx).1).isUnit]
    simp
  rw [heq]; simp only [card_singleton, Nat.cast_one, one_mul]
  norm_num; rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- **Necessity of `A.Nonempty`**: when `A = ∅`, the empty product is `1`, so the sum equals `p`,
strictly exceeding `0 = |∅| * √p`. -/
public theorem counterexample_weighted_empty_set {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (e : ZMod p → ℕ) :
    ‖∑ x : ZMod p, χ (∏ a ∈ (∅ : Finset (ZMod p)), (x - a) ^ (e a))‖ >
      ((∅ : Finset (ZMod p)).card : ℝ) * Real.sqrt p := by
  simp only [prod_empty, map_one, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one,
    card_empty, Nat.cast_zero, zero_mul, Complex.norm_natCast]
  exact_mod_cast (Fact.out : p.Prime).pos

private def legMod5 (x : ZMod 5) : ℤ :=
  if x = 0 then 0 else if x = 1 ∨ x = 4 then 1 else -1

/-- **Necessity of `∃ a ∈ A, ¬ orderOf χ ∣ e a`**: at `p = 5` with the Legendre character `χ`
(`orderOf χ = 2`), `A = {0}`, and `e 0 = 2`, `orderOf χ ∣ e 0` and the sum equals `4 > 1 * √5`. -/
public theorem counterexample_weighted_orderOf_dvd_mod_five :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ χ : MulChar (ZMod 5) ℂ, χ ≠ 1 ∧
      ‖∑ x : ZMod 5, χ (∏ a ∈ ({0} : Finset (ZMod 5)), (x - a) ^ 2)‖ >
        (({0} : Finset (ZMod 5)).card : ℝ) * Real.sqrt 5 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hmul5 : ∀ a b : ZMod 5, legMod5 (a * b) = legMod5 a * legMod5 b := by decide
  let χ : MulChar (ZMod 5) ℂ :=
    { toFun := fun x ↦ (legMod5 x : ℂ)
      map_one' := by simp [legMod5]
      map_mul' := fun a b ↦ by rw [hmul5 a b, Int.cast_mul]
      map_nonunit' := fun a ha ↦ by
        have h0 : a = 0 := not_ne_iff.mp fun hne ↦ ha (isUnit_iff_ne_zero.mpr hne)
        simp [h0, legMod5] }
  have hχ : χ ≠ 1 := fun h ↦ by
    have h2 : χ 2 = (1 : MulChar (ZMod 5) ℂ) 2 := congrArg (fun ψ ↦ ψ 2) h
    rw [MulChar.one_apply (by decide : IsUnit (2 : ZMod 5))] at h2
    have hl2 : legMod5 2 = -1 := by decide
    change (legMod5 2 : ℂ) = 1 at h2; rw [hl2] at h2; norm_num at h2
  have hsum : (∑ x : ZMod 5, χ (∏ a ∈ ({0} : Finset (ZMod 5)), (x - a) ^ 2)) = 4 := by
    have h5 : (∑ x : ZMod 5, legMod5 (x ^ 2)) = 4 := by decide
    simp only [prod_singleton, sub_zero]
    calc ∑ x : ZMod 5, χ (x ^ 2)
        = ((∑ x : ZMod 5, legMod5 (x ^ 2) : ℤ) : ℂ) := by push_cast; rfl
      _ = 4 := by rw [h5]; norm_num
  refine ⟨χ, hχ, ?_⟩
  rw [hsum]; simp only [card_singleton, Nat.cast_one, one_mul]
  norm_num; rw [Real.sqrt_lt' (by norm_num)]; norm_num

end Witnesses

end ZMod
