module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProgressionFourier
public import Mathlib.NumberTheory.MulChar.Basic

import PaperLib.NumberTheory.ExponentialSum.KummerCount
import PaperLib.NumberTheory.ExponentialSum.MultiKummerSeries
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.FieldTheory.FunctionField.Place.Extension.Independence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Kummer
import TauCeti.FieldTheory.FunctionField.Radical.Genus
import TauCeti.RingTheory.Valuation.Discrete.PowerSubSelf

/-!
# Multi-Character Weil and Weil--Perelmuter Bounds over `ZMod p`

Proof under standard Lean axioms of the multi-character Weil and Weil--Perelmuter bounds over
`ZMod p` for products of shifted multiplicative characters $\prod_{a \in A} \chi_a(x \mp a)$ and
their incomplete interval and arithmetic-progression character sums:
- $\|\sum_{x \in \mathbb{Z}/p\mathbb{Z}} \prod_{a \in A} \chi_a(x \mp a)\| \le (|A| - 1)\sqrt{p}$
  whenever $\chi_a \ne 1$ for at least one $a \in A$.
- $\|\sum_{x \in \mathbb{Z}/p\mathbb{Z}} (\prod_{a \in A} \chi_a(x \mp a)) e_p(b x)\|
  \le |A|\sqrt{p}$ for every $b \in \mathbb{Z}/p\mathbb{Z}$.
- Incomplete character sum bounds over any arithmetic progression
  $I \subseteq \mathbb{Z}/p\mathbb{Z}$ ($\le 3|A|\sqrt{p}\log p$) and over initial intervals
  $\{1, \dots, N\}$ ($N < p$,
  $\le (|A| - 1)\sqrt{p} + (\log p + 1/2)|A|\sqrt{p} \le 2|A|\sqrt{p}\log p$).

## Main declarations

- `ZMod.norm_sum_prod_mulChar_sub_le`, `ZMod.norm_sum_prod_mulChar_add_le`: complete
  multi-character Weil bounds over `ZMod p`.
- `ZMod.norm_sum_prod_mulChar_sub_mul_stdAddChar_le`,
  `ZMod.norm_sum_prod_mulChar_add_mul_stdAddChar_le`: mixed multiplicative-additive
  Weil--Perelmuter bounds over `ZMod p`.
- `ZMod.norm_sum_arithProgression_prod_mulChar_add_le`: incomplete character sum bound over
  arbitrary arithmetic progressions in `ZMod p`.
- `ZMod.norm_sum_Icc_prod_mulChar_add_le`, `ZMod.norm_sum_Icc_prod_mulChar_add_le_two_mul`: sharp
  and two-logarithm Polya--Vinogradov bounds over initial intervals `{1, ..., N}` (`N < p`).
- `ZMod.nonvacuity_prod_mulChar_mod_five`, `ZMod.counterexample_prod_trivial_mulChar_mod_five`:
  non-vacuity and sharpness witnesses at `p = 5`.

## References

* Arne Winterhof, Zibi Xiao, *Binary Sequences Derived from Differences of Consecutive Primitive
  Roots*, arXiv:2105.08003 (2021) (source licensed under CC BY 4.0).
-/

public section

open Polynomial Finset TauCeti
open scoped BigOperators IntermediateField PowerSeries

namespace ZMod

section Bounds

variable {p : ℕ} [Fact p.Prime]

/-! ### 1. Reduction to all-nontrivial characters -/

private lemma norm_mulChar_le_one (χ : MulChar (ZMod p) ℂ) (x : ZMod p) : ‖χ x‖ ≤ 1 := by
  by_cases hx : x = 0
  · rw [hx, MulChar.map_zero, norm_zero]; exact zero_le_one
  · have hpow : (χ x) ^ (p - 1) = 1 := by
      rw [← map_pow]
      have hu : (isUnit_iff_ne_zero.mpr hx).unit ^ (p - 1) = 1 := by
        have h := pow_card_eq_one (x := (isUnit_iff_ne_zero.mpr hx).unit)
        rwa [Fintype.card_units, ZMod.card] at h
      rw [show x ^ (p - 1) = 1 by
        rw [← (isUnit_iff_ne_zero.mpr hx).unit_spec, ← Units.val_pow_eq_pow_val, hu, Units.val_one],
        map_one]
    have h1 : ‖χ x‖ ^ (p - 1) = 1 := by rw [← norm_pow, hpow, norm_one]
    have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
    by_contra hgt; push Not at hgt
    exact (one_lt_pow₀ hgt hp1.ne').ne' h1

private lemma reduce_to_all_nontrivial {A : Finset (ZMod p)}
    {χ : ZMod p → MulChar (ZMod p) ℂ} (hχ : ∃ a ∈ A, χ a ≠ 1) (w : ZMod p → ℂ)
    (hw : ∀ x : ZMod p, ‖w x‖ = 1) (c : ℝ)
    (hbound : ∀ {S : Finset (ZMod p)}, S.Nonempty → (∀ a ∈ S, χ a ≠ 1) →
      ‖∑ x : ZMod p, (∏ a ∈ S, (χ a) (x - a)) * w x‖ ≤ ((S.card : ℝ) - 1 + c) * Real.sqrt p) :
    ‖∑ x : ZMod p, (∏ a ∈ A, (χ a) (x - a)) * w x‖ ≤ ((A.card : ℝ) - 1 + c) * Real.sqrt p := by
  classical
  set Apos := A.filter (fun a ↦ χ a ≠ 1)
  set Azero := A.filter (fun a ↦ χ a = 1)
  obtain ⟨a₀, ha₀A, ha₀⟩ := hχ
  have hApos : Apos.Nonempty := ⟨a₀, mem_filter.mpr ⟨ha₀A, ha₀⟩⟩
  have hcard : Apos.card + Azero.card = A.card := by
    simpa only [Apos, Azero, not_not] using
      card_filter_add_card_filter_not (s := A) (fun a ↦ χ a ≠ 1)
  have hdiff :
      (∑ x : ZMod p, (∏ a ∈ A, (χ a) (x - a)) * w x) -
        (∑ x : ZMod p, (∏ a ∈ Apos, (χ a) (x - a)) * w x) =
      ∑ x ∈ Azero, ((∏ a ∈ A, (χ a) (x - a)) * w x - (∏ a ∈ Apos, (χ a) (x - a)) * w x) := by
    rw [← sum_sub_distrib]
    refine (sum_subset (fun x _ ↦ mem_univ x) fun x _ hx0 ↦ ?_).symm
    have hprod_eq : (∏ a ∈ A, (χ a) (x - a)) = ∏ a ∈ Apos, (χ a) (x - a) := by
      rw [← prod_filter_mul_prod_filter_not A (fun a ↦ χ a ≠ 1)]
      have h1 : (∏ a ∈ A.filter (fun a ↦ ¬ χ a ≠ 1), (χ a) (x - a)) = 1 :=
        prod_eq_one fun a ha ↦ by
          obtain ⟨haA, ha1⟩ := mem_filter.mp ha; push Not at ha1
          have hxa : x - a ≠ 0 := fun h0 ↦ hx0 (sub_eq_zero.mp h0 ▸ mem_filter.mpr ⟨haA, ha1⟩)
          rw [ha1, MulChar.one_apply (isUnit_iff_ne_zero.mpr hxa)]
      rw [h1, mul_one]
    rw [hprod_eq, sub_self]
  have hdiff_norm :
      ‖(∑ x : ZMod p, (∏ a ∈ A, (χ a) (x - a)) * w x) -
        (∑ x : ZMod p, (∏ a ∈ Apos, (χ a) (x - a)) * w x)‖ ≤ (Azero.card : ℝ) := by
    rw [hdiff]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ x ∈ Azero, ‖(∏ a ∈ A, (χ a) (x - a)) * w x - (∏ a ∈ Apos, (χ a) (x - a)) * w x‖
        ≤ ∑ _x ∈ Azero, (1 : ℝ) := by
          refine sum_le_sum fun x hx ↦ ?_
          have hA0 : (∏ a ∈ A, (χ a) (x - a)) = 0 :=
            prod_eq_zero (mem_filter.mp hx).1 (by rw [sub_self, MulChar.map_zero])
          rw [hA0, zero_mul, zero_sub, norm_neg, norm_mul, hw x, mul_one, norm_prod]
          exact prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun a _ ↦ norm_mulChar_le_one _ _)
      _ = (Azero.card : ℝ) := by simp
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt p :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (Fact.out : p.Prime).one_le)
  have hsub := hbound hApos (fun a ha ↦ (mem_filter.mp ha).2)
  calc ‖∑ x : ZMod p, (∏ a ∈ A, (χ a) (x - a)) * w x‖
      ≤ ‖∑ x : ZMod p, (∏ a ∈ Apos, (χ a) (x - a)) * w x‖ +
          ‖(∑ x : ZMod p, (∏ a ∈ A, (χ a) (x - a)) * w x) -
            (∑ x : ZMod p, (∏ a ∈ Apos, (χ a) (x - a)) * w x)‖ := by
        simpa using norm_add_le (∑ x : ZMod p, (∏ a ∈ Apos, (χ a) (x - a)) * w x)
          ((∑ x : ZMod p, (∏ a ∈ A, (χ a) (x - a)) * w x) -
            (∑ x : ZMod p, (∏ a ∈ Apos, (χ a) (x - a)) * w x))
    _ ≤ ((Apos.card : ℝ) - 1 + c) * Real.sqrt p + (Azero.card : ℝ) := add_le_add hsub hdiff_norm
    _ ≤ ((Apos.card : ℝ) - 1 + c) * Real.sqrt p + (Azero.card : ℝ) * Real.sqrt p := by
        gcongr; exact le_mul_of_one_le_right (Nat.cast_nonneg _) h1_le_sqrt
    _ = ((A.card : ℝ) - 1 + c) * Real.sqrt p := by
        have hcardR : (Apos.card : ℝ) + (Azero.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hcard
        rw [← hcardR]; ring

/-! ### 2. Zeta polynomial divisibility and Curve Riemann Hypothesis bounds -/

private lemma orderOf_mulChar_dvd (χ : MulChar (ZMod p) ℂ) : orderOf χ ∣ p - 1 := by
  simpa [ZMod.card] using ExponentialSum.orderOf_mulChar_dvd_card_sub_one χ

private lemma orderOf_mulChar_lt_prime (χ : MulChar (ZMod p) ℂ) : orderOf χ < p := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp) (orderOf_mulChar_dvd χ); omega

private lemma algebraMap_mem_integers_adicOfIrreducible {q : (ZMod p)[X]} (hq : Irreducible q)
    (r : (ZMod p)[X]) :
    algebraMap (ZMod p)[X] (RatFunc (ZMod p)) r ∈ (Place.adicOfIrreducible hq).integers := by
  rw [Place.mem_integers_iff_ord_nonneg, Place.ord_adicOfIrreducible_algebraMap hq]
  exact Nat.cast_nonneg _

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

private lemma multiKummer_bound_zero {η : MulChar (ZMod p) ℂ} {A : Finset (ZMod p)}
    {e : ZMod p → ℕ} {K : Type*} [Field K] [Algebra (ZMod p) K] [Algebra (RatFunc (ZMod p)) K]
    [IsScalarTower (ZMod p) (RatFunc (ZMod p)) K] [FiniteDimensional (RatFunc (ZMod p)) K]
    {y : K} (hA : A.Nonempty) (he_lt : ∀ a ∈ A, 1 ≤ e a ∧ e a < orderOf η)
    (hgcd : Nat.gcd (orderOf η) (finsetNatGcd A e) = 1) (hd_ge2 : 2 ≤ orderOf η)
    (hcov : IsMultiKummerCover η A e K y) (hex : IsIntegrallyClosedIn (ZMod p) K) :
    ‖∑ x : ZMod p, ∏ a ∈ A, ((η ^ e a) (x - a))‖ ≤ ((A.card : ℝ) - 1) * Real.sqrt p := by
  classical
  set d := orderOf η; set F := RatFunc (ZMod p)
  have hF : IsFunctionField (ZMod p) F := IsFunctionField.ratFunc _
  have hK : IsFunctionField (ZMod p) K := hF.finite_extension
  set Sinf := (Place.finite_setOf_restrict_eq (ZMod p) F (k' := ZMod p) (F' := K)
    (Place.infty (ZMod p))).toFinset
  have hS_pos : ∀ Q ∈ Sinf, 0 < Q.degree := fun Q _ ↦ Q.one_le_degree_of_isFunctionField hK
  have hseq_eq : ∀ {n : ℕ}, 0 < n → (placeDegreeDivSum (ZMod p) K n : ℂ) =
      (∑ Q ∈ Sinf, if Q.degree ∣ n then (Q.degree : ℂ) else 0) +
        monicTraceSum (trivWeight (p := p) 0) n +
        ∑ j ∈ Ico 1 d,
          monicTraceSum (multiMixedWeight (branchChar η e j) (branchSet η A e j) 0) n :=
    fun {n} hn ↦ by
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
        show (∑ Q ∈ (Place.finite_setOf_degree_le hK n).toFinset.filter (· ∉ Sinf),
            if Q.degree ∣ n then (Q.degree : ℂ) else 0) =
          monicTraceSum (trivWeight (p := p) 0) n +
            ∑ j ∈ Ico 1 d,
              monicTraceSum (multiMixedWeight (branchChar η e j) (branchSet η A e j) 0) n by
          rw [← multiKummer_finite_place_trace_sum hcov 0 hn]
          exact sum_congr rfl fun _ _ ↦ by
            simp [zero_mul, map_zero, placeTraceEval_zero, AddChar.map_zero_eq_one], add_assoc]
  have hZ_K : PowerSeries.map (Int.castRingHom ℂ) (zetaSeries (ZMod p) K) =
      (∏ Q ∈ Sinf, PowerSeries.eulerFactor ℂ Q.degree) * monicLSeries (trivWeight (p := p) 0) *
        ∏ j ∈ Ico 1 d, multiMixedLSeries (branchChar η e j) (branchSet η A e j) 0 := by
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
      monicLSeries_eq_seqZeta (trivWeight_one 0) (fun _ _ h₁ h₂ ↦ trivWeight_mul 0 h₁ h₂)]
    simp_rw [multiMixedLSeries_eq_seqZeta]
    rw [← PowerSeries.seqZeta_sum, ← PowerSeries.seqZeta_add_apply, ← PowerSeries.seqZeta_add_apply]
    exact PowerSeries.seqZeta_congr fun n hn ↦ by simpa using hseq_eq (Nat.pos_of_ne_zero hn)
  have hLK_coe : (((zetaPolynomial (ZMod p) K).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
      (1 - PowerSeries.X) * (1 - PowerSeries.C (p : ℂ) * PowerSeries.X) *
        PowerSeries.map (Int.castRingHom ℂ) (zetaSeries (ZMod p) K) := by
    rw [show (((zetaPolynomial (ZMod p) K).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
        PowerSeries.map (Int.castRingHom ℂ) (clearedZetaSeries (ZMod p) K) by
        rw [← coe_zetaPolynomial hK (exists_divisor_degree_eq_one hK hex)]; ext k; simp,
      clearedZetaSeries_def]
    simp only [map_mul, map_sub, map_one, PowerSeries.map_X, map_natCast, Nat.card_zmod]
  have hpoly_ps :
      (((zetaPolynomial (ZMod p) K).map (Int.castRingHom ℂ) *
          ∏ Q ∈ Sinf, (1 - (X : ℂ[X]) ^ Q.degree) : ℂ[X]) : PowerSeries ℂ) =
      (((1 - (X : ℂ[X])) *
          ∏ j ∈ Ico 1 d, multiMixedLPoly (branchChar η e j) (branchSet η A e j) 0
            ((branchSet η A e j).card - 1) : ℂ[X]) : PowerSeries ℂ) := by
    change coeToPowerSeries.ringHom _ = coeToPowerSeries.ringHom _
    simp only [map_mul, map_prod, map_sub, map_one, map_pow, coeToPowerSeries.ringHom_apply, coe_X]
    have hprod_rhs :
        (∏ j ∈ Ico 1 d, ((multiMixedLPoly (branchChar η e j) (branchSet η A e j) 0
          ((branchSet η A e j).card - 1) : ℂ[X]) : PowerSeries ℂ)) =
        ∏ j ∈ Ico 1 d, multiMixedLSeries (branchChar η e j) (branchSet η A e j) 0 :=
      prod_congr rfl fun j hj ↦ by
        obtain ⟨hAj_ne, hψ_ne⟩ := reduced_branch_nonempty_and_nontrivial hgcd hj
        exact coe_multiMixedLPoly_zero_eq hAj_ne hψ_ne
    rw [hprod_rhs, hLK_coe, hZ_K]
    calc _ = (1 - PowerSeries.X) *
            ((∏ Q ∈ Sinf, PowerSeries.eulerFactor ℂ Q.degree) *
              ∏ Q ∈ Sinf, (1 - PowerSeries.X ^ Q.degree)) *
            (monicLSeries (trivWeight (p := p) 0) * (1 - PowerSeries.C (p : ℂ) * PowerSeries.X)) *
            ∏ j ∈ Ico 1 d, multiMixedLSeries (branchChar η e j) (branchSet η A e j) 0 := by ring
      _ = _ := by rw [PowerSeries.prod_eulerFactor_mul_prod ℂ Sinf Place.degree hS_pos,
            monicLSeries_trivWeight_zero_mul, mul_one, mul_one]
  have h1_mem : 1 ∈ Ico 1 d := mem_Ico.mpr ⟨le_rfl, hd_ge2⟩
  obtain ⟨hA1_ne, hψ1_ne⟩ := reduced_branch_nonempty_and_nontrivial hgcd h1_mem
  have hB1 : branchSet η A e 1 = A := branchSet_one_eq he_lt
  have hψ1 : branchChar η e 1 = fun a ↦ η ^ e a := branchChar_one η e
  set P := multiMixedLPoly (branchChar η e 1) (branchSet η A e 1) 0 ((branchSet η A e 1).card - 1)
  have hP_dvd : P ∣ (zetaPolynomial (ZMod p) K).map (Int.castRingHom ℂ) *
      ∏ Q ∈ Sinf, (1 - (X : ℂ[X]) ^ Q.degree) := by
    rw [coe_injective ℂ hpoly_ps]
    exact (dvd_prod_of_mem (fun j ↦ multiMixedLPoly (branchChar η e j) (branchSet η A e j) 0
      ((branchSet η A e j).card - 1)) h1_mem).mul_left _
  have hP_c0 : P.coeff 0 = 1 := by
    have h := congrArg (PowerSeries.coeff 0) (coe_multiMixedLPoly_zero_eq hA1_ne hψ1_ne)
    rwa [coeff_coe, coeff_zero_multiMixedLSeries] at h
  have hP_c1 : P.coeff 1 = ∑ x : ZMod p, ∏ a ∈ A, ((η ^ e a) (x - a)) := by
    have h := (coeff_coe P 1).symm.trans
      (congrArg (PowerSeries.coeff 1) (coe_multiMixedLPoly_zero_eq hA1_ne hψ1_ne))
    rw [coeff_one_multiMixedLSeries, hB1, hψ1] at h
    simpa only [zero_mul, AddChar.map_zero_eq_one, mul_one] using h
  rw [← hP_c1, show ((A.card : ℝ) - 1) = ((A.card - 1 : ℕ) : ℝ) by
    rw [Nat.cast_sub hA.card_pos]; simp]
  refine norm_coeff_one_le_of_roots_bound (Real.sqrt_nonneg p) hP_c0
    ((natDegree_multiMixedLPoly_le _ _ _ _).trans (by rw [hB1])) fun ω _ hω_eval ↦ ?_
  obtain ⟨R, hR⟩ := hP_dvd
  have hev : ((zetaPolynomial (ZMod p) K).map (Int.castRingHom ℂ) *
      ∏ Q ∈ Sinf, (1 - (X : ℂ[X]) ^ Q.degree)).eval ω⁻¹ = 0 := by
    rw [hR, eval_mul, hω_eval, zero_mul]
  rcases mul_eq_zero.mp (by rwa [eval_mul] at hev) with hLK0 | hinf0
  · exact norm_le_sqrt_of_eval_zetaPoly hK hex hLK0
  · rw [eval_prod, prod_eq_zero_iff] at hinf0; obtain ⟨Q, hQ, hQ0⟩ := hinf0
    simp only [eval_sub, eval_one, eval_pow, eval_X, sub_eq_zero] at hQ0
    have h1 : ‖ω⁻¹‖ ^ Q.degree = 1 := by rw [← norm_pow, hQ0.symm, norm_one]
    have hnorm_inv : ‖ω⁻¹‖ = 1 := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (pow_lt_one₀ (norm_nonneg _) hlt (hS_pos Q hQ).ne').ne h1
      · exact (one_lt_pow₀ hgt (hS_pos Q hQ).ne').ne' h1
    rw [norm_inv, inv_eq_one] at hnorm_inv
    exact hnorm_inv ▸ Real.one_le_sqrt.mpr (by exact_mod_cast (Fact.out : p.Prime).one_le)

private lemma multiKummer_bound_ne_zero {η : MulChar (ZMod p) ℂ} {A : Finset (ZMod p)}
    {e : ZMod p → ℕ} {K : Type*} [Field K] [Algebra (ZMod p) K] [Algebra (RatFunc (ZMod p)) K]
    [IsScalarTower (ZMod p) (RatFunc (ZMod p)) K] [FiniteDimensional (RatFunc (ZMod p)) K]
    {y : K} (he_lt : ∀ a ∈ A, 1 ≤ e a ∧ e a < orderOf η)
    (hgcd : Nat.gcd (orderOf η) (finsetNatGcd A e) = 1) (hd_ge2 : 2 ≤ orderOf η)
    (hcov : IsMultiKummerCover η A e K y) (hex : IsIntegrallyClosedIn (ZMod p) K)
    {b : ZMod p} (hb : b ≠ 0) :
    ‖∑ x : ZMod p, (∏ a ∈ A, ((η ^ e a) (x - a))) * (stdAddChar (b * x) : ℂ)‖ ≤
      (A.card : ℝ) * Real.sqrt p := by
  classical
  set d := orderOf η; set F := RatFunc (ZMod p)
  have hF : IsFunctionField (ZMod p) F := IsFunctionField.ratFunc _
  have hK : IsFunctionField (ZMod p) K := hF.finite_extension
  set Sinf := (Place.finite_setOf_restrict_eq (ZMod p) F (k' := ZMod p) (F' := K)
    (Place.infty (ZMod p))).toFinset
  set x_F : F := RatFunc.C b * RatFunc.X; set x_K : K := algebraMap F K x_F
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
        (orderOf_mulChar_lt_prime η))
  have hreg : ∀ Q : Place (ZMod p) K, Q ∉ Sinf → x_K ∈ Q.integers := fun Q hQ ↦ by
    rcases Place.eq_infty_or_exists_eq_adicOfIrreducible (Q.restrict (ZMod p) F) with
      hinf | ⟨q, hqi, hqeq⟩
    · exact absurd ((Set.Finite.mem_toFinset _).mpr hinf) hQ
    · rw [← Place.mem_integers_restrict_iff (ZMod p) F Q x_F, hqeq,
        show x_F = algebraMap (ZMod p)[X] F (C b * X) by rw [map_mul]; rfl]
      exact algebraMap_mem_integers_adicOfIrreducible hqi (C b * X)
  have _ : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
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
  have _ : Fact (Irreducible (X ^ p - X - C x_K : K[X])) :=
    ⟨ArtinSchreier.irreducible_X_pow_sub_X_sub_C p hx_ne⟩
  let E := AdjoinRoot (X ^ p - X - C x_K : K[X])
  set z : E := AdjoinRoot.root (X ^ p - X - C x_K : K[X])
  have hz : z ^ p - z = algebraMap K E x_K := ArtinSchreier.root_pow_sub_root_of_dvd dvd_rfl
  have hgenE : K⟮z⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _
  let _ := ArtinSchreier.isSplittingField hz hgenE
  have _ : FiniteDimensional K E := IsSplittingField.finiteDimensional E (X ^ p - X - C x_K)
  have hE : IsFunctionField (ZMod p) E := hK.finite_extension
  have hexE := isIntegrallyClosedIn_of_exists_reduced_artinSchreier_pole hK hex p hgenE hz Q₀
    ⟨0, by simpa only [zero_pow (Fact.out : p.Prime).ne_zero, sub_self, sub_zero] using hord₀_neg,
      by simpa only [zero_pow (Fact.out : p.Prime).ne_zero, sub_self, sub_zero] using hord₀_ndvd⟩
  have hL_eq : ∀ a : ZMod p, a ≠ 0 →
      artinSchreierLSeries Sinf x_K a =
        ∏ j ∈ Ico 1 d, multiMixedLSeries (branchChar η e j) (branchSet η A e j) (a * b) := by
    intro a ha; classical
    rw [artinSchreierLSeries_def, ← one_mul (∏ j ∈ Ico 1 d, _),
      ← monicLSeries_trivWeight_ne_zero (mul_ne_zero ha hb),
      monicLSeries_eq_seqZeta (trivWeight_one (a * b)) (fun _ _ h₁ h₂ ↦ trivWeight_mul _ h₁ h₂)]
    simp_rw [multiMixedLSeries_eq_seqZeta]
    rw [← PowerSeries.seqZeta_sum, ← PowerSeries.seqZeta_add_apply]
    refine PowerSeries.seqZeta_congr fun n hn0 ↦ ?_
    have hn : 0 < n := Nat.pos_of_ne_zero hn0
    have hsupp : (Function.support fun Q : Place (ZMod p) K ↦
        if Q ∉ Sinf ∧ Q.degree ∣ n then (Q.degree : ℂ) *
          (stdAddChar (a * ((n / Q.degree : ℕ) : ZMod p) * placeTraceEval Q x_K) : ℂ) else 0) ⊆
        (((Place.finite_setOf_degree_le hK n).toFinset.filter (· ∉ Sinf)) :
          Set (Place (ZMod p) K)) := fun Q hQ ↦ by
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hQ
      exact mem_coe.mpr (mem_filter.mpr
        ⟨(Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hQ.1.2), hQ.1.1⟩)
    rw [artinSchreierTraceSum_def, finsum_eq_sum_of_support_subset _ hsupp,
      ← multiKummer_finite_place_trace_sum hcov (a * b) hn]
    refine sum_congr rfl fun Q hQ ↦ ?_
    have hQnot : Q ∉ Sinf := (mem_filter.mp hQ).2
    simp only [hQnot, not_false_eq_true, true_and]; split_ifs with hdvd
    · congr 2
      have hCa := DFunLike.congr_fun (RatFunc.algebraMap_eq_C (K := ZMod p)) a
      have hxmul : algebraMap F K (RatFunc.C (a * b) * RatFunc.X) =
          algebraMap (ZMod p) K a * x_K := by
        rw [show RatFunc.C (a * b) * RatFunc.X = algebraMap (ZMod p) F a * x_F by
            rw [hCa, map_mul, mul_assoc], map_mul, ← IsScalarTower.algebraMap_apply (ZMod p) F K]
      rw [hxmul, placeTraceEval_smul Q a (hreg Q hQnot)]; ring
    · rfl
  let prodFactor : ZMod p → ℂ[X] := fun a ↦
    ∏ j ∈ Ico 1 d, multiMixedLPoly (branchChar η e j) (branchSet η A e j) (a * b)
      (branchSet η A e j).card
  have hpoly_ps :
      (((zetaPolynomial (ZMod p) E).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
      (((zetaPolynomial (ZMod p) K).map (Int.castRingHom ℂ) *
          ∏ a ∈ univ.erase (0 : ZMod p), prodFactor a : ℂ[X]) : PowerSeries ℂ) := by
    rw [zetaPolynomial_artinSchreier_eq_prod hK hex hgenE hz Sinf m ⟨Q₀, hQ₀⟩ hord hprime hreg]
    change _ = coeToPowerSeries.ringHom _
    simp only [map_mul, map_prod]; congr 1; refine prod_congr rfl fun a ha ↦ ?_
    rw [hL_eq a (mem_erase.mp ha).1]
    simp only [prodFactor, map_prod, coeToPowerSeries.ringHom_apply]
    exact prod_congr rfl fun j hj ↦ by
      obtain ⟨hAj_ne, hψ_ne⟩ := reduced_branch_nonempty_and_nontrivial hgcd hj
      exact (coe_multiMixedLPoly_eq hAj_ne hψ_ne (a * b)).symm
  have h1_mem : 1 ∈ Ico 1 d := mem_Ico.mpr ⟨le_rfl, hd_ge2⟩
  obtain ⟨hA1_ne, hψ1_ne⟩ := reduced_branch_nonempty_and_nontrivial hgcd h1_mem
  have hB1 : branchSet η A e 1 = A := branchSet_one_eq he_lt
  have hψ1 : branchChar η e 1 = fun a ↦ η ^ e a := branchChar_one η e
  set P := multiMixedLPoly (branchChar η e 1) (branchSet η A e 1) b (branchSet η A e 1).card
  have hP_dvd : P ∣ (zetaPolynomial (ZMod p) E).map (Int.castRingHom ℂ) := by
    rw [coe_injective ℂ hpoly_ps]
    have hdvd1 : P ∣ prodFactor 1 := by
      dsimp only [prodFactor]; rw [one_mul]
      exact dvd_prod_of_mem _ h1_mem
    exact (hdvd1.trans (dvd_prod_of_mem prodFactor
      (mem_erase.mpr ⟨one_ne_zero, mem_univ 1⟩))).mul_left _
  have hP_c0 : P.coeff 0 = 1 := by
    have h := congrArg (PowerSeries.coeff 0) (coe_multiMixedLPoly_eq hA1_ne hψ1_ne b)
    rwa [coeff_coe, coeff_zero_multiMixedLSeries] at h
  have hP_c1 : P.coeff 1 =
      ∑ x : ZMod p, (∏ a ∈ A, ((η ^ e a) (x - a))) * (stdAddChar (b * x) : ℂ) := by
    have h := (coeff_coe P 1).symm.trans
      (congrArg (PowerSeries.coeff 1) (coe_multiMixedLPoly_eq hA1_ne hψ1_ne b))
    rw [coeff_one_multiMixedLSeries, hB1, hψ1] at h
    exact h
  rw [← hP_c1]
  refine norm_coeff_one_le_of_roots_bound (Real.sqrt_nonneg p) hP_c0
    ((natDegree_multiMixedLPoly_le _ _ _ _).trans (card_branchSet_le η A e 1)) fun ω _ hω_eval ↦ ?_
  obtain ⟨R, hR⟩ := hP_dvd
  exact norm_le_sqrt_of_eval_zetaPoly hE hexE (by rw [hR, eval_mul, hω_eval, zero_mul])

private lemma multiKummer_all_nontrivial_bounds {A : Finset (ZMod p)} (hA : A.Nonempty)
    {χ : ZMod p → MulChar (ZMod p) ℂ} (hall : ∀ a ∈ A, χ a ≠ 1) :
    ‖∑ x : ZMod p, ∏ a ∈ A, (χ a) (x - a)‖ ≤ ((A.card : ℝ) - 1) * Real.sqrt p ∧
      ∀ b : ZMod p, b ≠ 0 →
        ‖∑ x : ZMod p, (∏ a ∈ A, (χ a) (x - a)) * (stdAddChar (b * x) : ℂ)‖ ≤
          (A.card : ℝ) * Real.sqrt p := by
  classical
  obtain ⟨η, e, hd_ge2, he_spec, hgcd⟩ := exists_cyclic_finset_decomposition hA hall
  set d := orderOf η; have hd_pos : 0 < d := by omega
  have hd_dvd : d ∣ p - 1 := orderOf_mulChar_dvd η
  set F := RatFunc (ZMod p); set u := multiKummerElem A e
  have hirr : Irreducible (X ^ d - C u : F[X]) :=
    irreducible_X_pow_sub_C_multiKummer hd_pos hd_dvd hgcd
  have _ : Fact (Irreducible (X ^ d - C u : F[X])) := ⟨hirr⟩
  let K := AdjoinRoot (X ^ d - C u : F[X]); set y : K := AdjoinRoot.root (X ^ d - C u : F[X])
  have hy : y ^ d = algebraMap F K u := by
    have h0 := AdjoinRoot.eval₂_root (X ^ d - C u : F[X])
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h0; exact h0
  have hgen : F⟮y⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _
  have _ : FiniteDimensional F K := (AdjoinRoot.powerBasis hirr.ne_zero).finite
  have hfr : Module.finrank F K = d := by
    rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim hirr.ne_zero,
      natDegree_X_pow_sub_C]
  have hmin : minpoly F y = X ^ d - C u :=
    (minpoly.eq_of_irreducible_of_monic hirr (by rw [aeval_def]; exact AdjoinRoot.eval₂_root _)
      (monic_X_pow_sub_C u hd_pos.ne')).symm
  have hcov : IsMultiKummerCover η A e K y := ⟨hgen, hy, hmin, hfr⟩
  have hex := isIntegrallyClosedIn_adjoinRoot_multiKummer hd_pos hd_dvd hgcd
  have he_lt : ∀ a ∈ A, 1 ≤ e a ∧ e a < orderOf η :=
    fun a ha ↦ ⟨(he_spec a ha).1, (he_spec a ha).2.1⟩
  have hχ_eq : ∀ x : ZMod p, (∏ a ∈ A, (χ a) (x - a)) = ∏ a ∈ A, ((η ^ e a) (x - a)) := fun x ↦
    prod_congr rfl fun a ha ↦ by rw [(he_spec a ha).2.2]
  simp_rw [hχ_eq]
  exact ⟨multiKummer_bound_zero hA he_lt hgcd hd_ge2 hcov hex,
    fun _ hb ↦ multiKummer_bound_ne_zero he_lt hgcd hd_ge2 hcov hex hb⟩

/-! ### 3. Public multi-character Weil and Weil--Perelmuter bounds -/

/-- **Multi-character Weil bound** over `ZMod p`: for any prime `p`, finite shift set
`A : Finset (ZMod p)`, and family `χ : ZMod p → MulChar (ZMod p) ℂ` with `χ a ≠ 1` for at least
one `a ∈ A`, `‖∑ x, ∏ a ∈ A, (χ a) (x - a)‖ ≤ (|A| - 1)√p`. -/
theorem norm_sum_prod_mulChar_sub_le {A : Finset (ZMod p)}
    {χ : ZMod p → MulChar (ZMod p) ℂ} (hχ : ∃ a ∈ A, χ a ≠ 1) :
    ‖∑ x : ZMod p, ∏ a ∈ A, (χ a) (x - a)‖ ≤ ((A.card : ℝ) - 1) * Real.sqrt p := by
  have h := reduce_to_all_nontrivial hχ (fun _ ↦ 1) (fun _ ↦ norm_one) 0
    fun hS hall ↦ by simpa using (multiKummer_all_nontrivial_bounds hS hall).1
  simpa using h

/-- **Additive-shift multi-character Weil bound** over `ZMod p`. -/
theorem norm_sum_prod_mulChar_add_le {A : Finset (ZMod p)}
    {χ : ZMod p → MulChar (ZMod p) ℂ} (hχ : ∃ a ∈ A, χ a ≠ 1) :
    ‖∑ x : ZMod p, ∏ a ∈ A, (χ a) (x + a)‖ ≤ ((A.card : ℝ) - 1) * Real.sqrt p := by
  set A' := A.image (fun a : ZMod p ↦ -a)
  let χ' : ZMod p → MulChar (ZMod p) ℂ := fun a ↦ χ (-a)
  obtain ⟨a₀, ha₀, hχ₀⟩ := hχ
  have hχ' : ∃ a ∈ A', χ' a ≠ 1 := ⟨-a₀, mem_image_of_mem _ ha₀, by simpa [χ'] using hχ₀⟩
  rw [show (∑ x : ZMod p, ∏ a ∈ A, (χ a) (x + a)) =
      ∑ x : ZMod p, ∏ a ∈ A', (χ' a) (x - a) from
    sum_congr rfl fun _ _ ↦ by
      rw [prod_image (fun _ _ _ _ h ↦ neg_injective h)]
      exact prod_congr rfl fun _ _ ↦ by simp [χ', sub_neg_eq_add],
    ← card_image_of_injective A neg_injective]
  exact norm_sum_prod_mulChar_sub_le hχ'

/-- **Multi-character Weil--Perelmuter mixed bound** over `ZMod p`: for any prime `p`, finite shift
set `A : Finset (ZMod p)`, family `χ : ZMod p → MulChar (ZMod p) ℂ` with `χ a ≠ 1` for at least
one `a ∈ A`, and additive frequency `b : ZMod p`,
`‖∑ x, (∏ a ∈ A, (χ a) (x - a)) e_p(b x)‖ ≤ |A|√p`. -/
theorem norm_sum_prod_mulChar_sub_mul_stdAddChar_le {A : Finset (ZMod p)}
    {χ : ZMod p → MulChar (ZMod p) ℂ} (hχ : ∃ a ∈ A, χ a ≠ 1) (b : ZMod p) :
    ‖∑ x : ZMod p, (∏ a ∈ A, (χ a) (x - a)) * (stdAddChar (b * x) : ℂ)‖ ≤
      (A.card : ℝ) * Real.sqrt p := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp only [zero_mul, AddChar.map_zero_eq_one, mul_one]
    exact (norm_sum_prod_mulChar_sub_le hχ).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg p))
  · have h := reduce_to_all_nontrivial hχ (fun x ↦ (stdAddChar (b * x) : ℂ))
      (fun x ↦ by rw [ZMod.stdAddChar_apply, Circle.norm_coe]) 1
      fun hS hall ↦ by simpa using (multiKummer_all_nontrivial_bounds hS hall).2 b hb
    simpa using h

/-- **Additive-shift multi-character Weil--Perelmuter mixed bound** over `ZMod p`. -/
theorem norm_sum_prod_mulChar_add_mul_stdAddChar_le {A : Finset (ZMod p)}
    {χ : ZMod p → MulChar (ZMod p) ℂ} (hχ : ∃ a ∈ A, χ a ≠ 1) (b : ZMod p) :
    ‖∑ x : ZMod p, (∏ a ∈ A, (χ a) (x + a)) * (stdAddChar (b * x) : ℂ)‖ ≤
      (A.card : ℝ) * Real.sqrt p := by
  set A' := A.image (fun a : ZMod p ↦ -a)
  let χ' : ZMod p → MulChar (ZMod p) ℂ := fun a ↦ χ (-a)
  obtain ⟨a₀, ha₀, hχ₀⟩ := hχ
  have hχ' : ∃ a ∈ A', χ' a ≠ 1 := ⟨-a₀, mem_image_of_mem _ ha₀, by simpa [χ'] using hχ₀⟩
  rw [show (∑ x : ZMod p, (∏ a ∈ A, (χ a) (x + a)) * (stdAddChar (b * x) : ℂ)) =
      ∑ x : ZMod p, (∏ a ∈ A', (χ' a) (x - a)) * (stdAddChar (b * x) : ℂ) from
    sum_congr rfl fun _ _ ↦ by
      rw [prod_image (fun _ _ _ _ h ↦ neg_injective h)]
      congr 1; exact prod_congr rfl fun _ _ ↦ by simp [χ', sub_neg_eq_add],
    ← card_image_of_injective A neg_injective]
  exact norm_sum_prod_mulChar_sub_mul_stdAddChar_le hχ' b

/-! ### 4. Incomplete arithmetic-progression and initial-interval bounds -/

private lemma fourier_sum_subset_eq (f : ZMod p → ℂ) (I : Finset (ZMod p)) :
    (p : ℂ) * ∑ x ∈ I, f x =
      ∑ ξ : ZMod p, indicatorFourierSum I (-ξ) *
        ∑ x : ZMod p, f x * (stdAddChar (ξ * x) : ℂ) := by
  have h1d : ∀ x : ZMod p,
      (∑ ξ : ZMod p, indicatorFourierSum I (-ξ) * (stdAddChar (ξ * x) : ℂ)) =
        if x ∈ I then (p : ℂ) else 0 := fun x ↦ by
    simp_rw [indicatorFourierSum_def, Finset.sum_mul]; rw [Finset.sum_comm]
    have hinner : ∀ u ∈ I,
        (∑ ξ : ZMod p, (stdAddChar (-ξ * u) : ℂ) * (stdAddChar (ξ * x) : ℂ)) =
          if u = x then (p : ℂ) else 0 := fun u _ ↦ by
      have hchar : ∀ ξ : ZMod p,
          (stdAddChar (-ξ * u) : ℂ) * (stdAddChar (ξ * x) : ℂ) =
            (stdAddChar (ξ * (x - u)) : ℂ) := fun ξ ↦ by
        rw [← AddChar.map_add_eq_mul]; congr 1; ring
      simp_rw [hchar, sum_stdAddChar_mul_right, sub_eq_zero, eq_comm]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  calc (p : ℂ) * ∑ x ∈ I, f x
      = ∑ x ∈ I, (p : ℂ) * f x := Finset.mul_sum _ _ _
    _ = ∑ x : ZMod p, (if x ∈ I then (p : ℂ) else 0) * f x := by
          simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ x : ZMod p,
          (∑ ξ : ZMod p, indicatorFourierSum I (-ξ) * (stdAddChar (ξ * x) : ℂ)) * f x :=
          Finset.sum_congr rfl fun x _ ↦ by rw [h1d x]
    _ = ∑ ξ : ZMod p, indicatorFourierSum I (-ξ) *
          ∑ x : ZMod p, f x * (stdAddChar (ξ * x) : ℂ) := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ξ _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- **Incomplete arithmetic-progression multi-character sum bound** over `ZMod p`: for any prime
`p`, finite arithmetic progression `I : Finset (ZMod p)`, and shifted multiplicative characters
with at least one `χ a ≠ 1`,
`‖∑ x ∈ I, ∏ a ∈ A, (χ a) (x + a)‖ ≤ 3 * |A| * √p * log p`. -/
theorem norm_sum_arithProgression_prod_mulChar_add_le {A : Finset (ZMod p)}
    {χ : ZMod p → MulChar (ZMod p) ℂ} (hχ : ∃ a ∈ A, χ a ≠ 1)
    {I : Finset (ZMod p)} (hI : I.IsArithProgression) :
    ‖∑ x ∈ I, ∏ a ∈ A, (χ a) (x + a)‖ ≤ 3 * (A.card : ℝ) * Real.sqrt p * Real.log p := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let f : ZMod p → ℂ := fun x ↦ ∏ a ∈ A, (χ a) (x + a)
  have hmul : (p : ℝ) * ‖∑ x ∈ I, f x‖ ≤
      (3 * (p : ℝ) * Real.log p) * ((A.card : ℝ) * Real.sqrt p) := by
    rw [show (p : ℝ) * ‖∑ x ∈ I, f x‖ = ‖(p : ℂ) * ∑ x ∈ I, f x‖ by
      rw [norm_mul, Complex.norm_natCast], fourier_sum_subset_eq f I]
    calc ‖∑ ξ : ZMod p, indicatorFourierSum I (-ξ) *
            ∑ x : ZMod p, f x * (stdAddChar (ξ * x) : ℂ)‖
        ≤ ∑ ξ : ZMod p, ‖indicatorFourierSum I (-ξ)‖ *
            ‖∑ x : ZMod p, f x * (stdAddChar (ξ * x) : ℂ)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ _ ↦ (norm_mul _ _).le)
      _ ≤ ∑ ξ : ZMod p, ‖indicatorFourierSum I (-ξ)‖ * ((A.card : ℝ) * Real.sqrt p) :=
          Finset.sum_le_sum fun ξ _ ↦
            mul_le_mul_of_nonneg_left
              (norm_sum_prod_mulChar_add_mul_stdAddChar_le hχ ξ) (norm_nonneg _)
      _ = (∑ ξ : ZMod p, ‖indicatorFourierSum I (-ξ)‖) * ((A.card : ℝ) * Real.sqrt p) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (3 * (p : ℝ) * Real.log p) * ((A.card : ℝ) * Real.sqrt p) := by
          have hl1 : ∑ ξ : ZMod p, ‖indicatorFourierSum I (-ξ)‖ ≤ 3 * (p : ℝ) * Real.log p :=
            (Equiv.sum_comp (Equiv.neg (ZMod p)) (fun ξ ↦ ‖indicatorFourierSum I ξ‖)).trans_le
              (sum_norm_indicatorFourierSum_le hI)
          exact mul_le_mul_of_nonneg_right hl1 (by positivity)
  have hdiv : (p : ℝ) * ‖∑ x ∈ I, f x‖ ≤
      (p : ℝ) * (3 * (A.card : ℝ) * Real.sqrt p * Real.log p) := by linarith
  exact le_of_mul_le_mul_left hdiv hp_pos

private lemma three_le_of_mulChar_ne_one {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) : 3 ≤ p := by
  have hp : p.Prime := Fact.out
  by_contra hlt; have hp2 : p = 2 := by have := hp.two_le; omega
  subst hp2; apply hχ; ext u
  have hv : (u : ZMod 2).val = 1 := by
    have hlt2 := (u : ZMod 2).val_lt
    have hne0 := (ZMod.val_ne_zero (u : ZMod 2)).mpr (Units.ne_zero u); omega
  have hu : (u : ZMod 2) = 1 := by rw [← ZMod.natCast_zmod_val (u : ZMod 2), hv]; rfl
  rw [hu, map_one, MulChar.one_apply isUnit_one]

private lemma norm_indicatorFourierSum_Icc_le {N a : ℕ} (hN : N < p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 1) :
    ‖indicatorFourierSum ((Icc 1 N).image (fun j : ℕ ↦ (j : ZMod p))) (a : ZMod p)‖ ≤
      (p : ℝ) / (2 * (if a ≤ p / 2 then (a : ℝ) else ((p - a : ℕ) : ℝ))) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha1
  have hap : (a : ℝ) < p := by exact_mod_cast (by omega : a < p)
  have hsin_pos : 0 < Real.sin (Real.pi * a / p) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    ((div_lt_iff₀ hp_pos).mpr (by nlinarith [Real.pi_pos]))
  set I := (Icc 1 N).image (fun j : ℕ ↦ (j : ZMod p))
  have hI_eq : I = (range N).image (fun k : ℕ ↦ (1 : ZMod p) + (k : ZMod p)) := by
    ext x; simp only [I, mem_image, mem_Icc, mem_range]
    refine ⟨fun ⟨j, ⟨hj1, hjN⟩, hjx⟩ ↦ ⟨j - 1, by omega, ?_⟩,
      fun ⟨k, hkN, hkx⟩ ↦ ⟨k + 1, ⟨by omega, by omega⟩, ?_⟩⟩
    · rw [← hjx, show (j : ZMod p) = (1 : ZMod p) + ((j - 1 : ℕ) : ZMod p) by
        push_cast [hj1]; ring]
    · rw [← hkx]; push_cast; ring
  have hsum_eq : indicatorFourierSum I (a : ZMod p) =
      ZMod.stdAddChar (a : ZMod p) * ∑ k ∈ range N, (ZMod.stdAddChar (a : ZMod p)) ^ k := by
    rw [indicatorFourierSum_def, hI_eq, sum_image (fun k₁ hk₁ k₂ hk₂ heq ↦ by
      rw [mem_coe, mem_range] at hk₁ hk₂
      have hk_eq : (k₁ : ZMod p) = (k₂ : ZMod p) := add_left_cancel heq
      rw [← ZMod.val_natCast_of_lt (lt_trans hk₁ hN),
        ← ZMod.val_natCast_of_lt (lt_trans hk₂ hN), hk_eq]), Finset.mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul]; congr 1; simp; ring
  have hea_ne : ZMod.stdAddChar (a : ZMod p) ≠ 1 := fun h1 ↦ by
    rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one] at h1
    have := Nat.le_of_dvd ha1 ((ZMod.natCast_eq_zero_iff a p).mp (ZMod.injective_stdAddChar h1))
    omega
  have hdenom : ‖ZMod.stdAddChar (a : ZMod p) - 1‖ = 2 * Real.sin (Real.pi * a / p) := by
    have hexp : ZMod.stdAddChar (a : ZMod p) =
        Complex.exp (Complex.I * ((2 * (Real.pi * a / p) : ℝ) : ℂ)) := by
      rw [← Int.cast_natCast a, ZMod.stdAddChar_coe]; congr 1; push_cast; ring
    rw [hexp, Complex.norm_exp_I_mul_ofReal_sub_one,
      show 2 * (Real.pi * ↑a / ↑p) / 2 = Real.pi * ↑a / ↑p by ring,
      Real.norm_of_nonneg (mul_pos zero_lt_two hsin_pos).le]
  have hnorm1 : ‖ZMod.stdAddChar (a : ZMod p)‖ = 1 := by rw [ZMod.stdAddChar_apply, Circle.norm_coe]
  have hsin_inv : (Real.sin (Real.pi * a / p))⁻¹ ≤
      (p : ℝ) / (2 * (if a ≤ p / 2 then (a : ℝ) else ((p - a : ℕ) : ℝ))) := by
    split_ifs with hle
    · have h2ap : 2 * (a : ℝ) ≤ p := by exact_mod_cast (by omega : 2 * a ≤ p)
      have hx2 : Real.pi * a / p ≤ Real.pi / 2 :=
        (div_le_div_iff₀ hp_pos two_pos).mpr (by nlinarith [Real.pi_pos])
      have hs : 2 * (a : ℝ) / p ≤ Real.sin (Real.pi * a / p) := by
        linarith [Real.mul_le_sin (by positivity) hx2,
          show 2 / Real.pi * (Real.pi * a / p) = 2 * (a : ℝ) / p by field_simp [Real.pi_ne_zero]]
      simpa only [inv_div] using inv_anti₀ (by positivity) hs
    · set b := p - a; have hb1 : 1 ≤ b := by omega
      have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb1
      have h2bp : 2 * (b : ℝ) ≤ p := by exact_mod_cast (by omega : 2 * b ≤ p)
      have hsin_eq : Real.sin (Real.pi * a / p) = Real.sin (Real.pi * b / p) := by
        rw [show Real.pi * (a : ℝ) / p = Real.pi - Real.pi * (b : ℝ) / p by
          have hb_sub : (b : ℝ) = (p : ℝ) - (a : ℝ) := Nat.cast_sub (by omega : a ≤ p)
          rw [hb_sub]; field_simp [hp_pos.ne']; ring, Real.sin_pi_sub]
      have hx2 : Real.pi * b / p ≤ Real.pi / 2 :=
        (div_le_div_iff₀ hp_pos two_pos).mpr (by nlinarith [Real.pi_pos])
      have hs : 2 * (b : ℝ) / p ≤ Real.sin (Real.pi * a / p) := by
        rw [hsin_eq]
        linarith [Real.mul_le_sin (by positivity) hx2,
          show 2 / Real.pi * (Real.pi * b / p) = 2 * (b : ℝ) / p by field_simp [Real.pi_ne_zero]]
      simpa only [inv_div] using inv_anti₀ (by positivity) hs
  rw [hsum_eq, norm_mul, hnorm1, one_mul, geom_sum_eq hea_ne, norm_div, hdenom]
  have hnum : ‖(ZMod.stdAddChar (a : ZMod p)) ^ N - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans_eq (by rw [norm_pow, hnorm1, one_pow, norm_one]; norm_num)
  exact ((div_le_div_of_nonneg_right hnum (by positivity)).trans_eq
    (by field_simp [hsin_pos.ne'])).trans hsin_inv

/-- **Sharp incomplete interval multi-character sum bound** over `ZMod p`: for any prime `p`,
`N < p`, and shifted multiplicative characters with at least one `χ a ≠ 1`,
`‖∑ j ∈ Finset.Icc 1 N, ∏ a ∈ A, (χ a) (j + a)‖ ≤ (|A| - 1)√p + (log p + 1/2)|A|√p`. -/
theorem norm_sum_Icc_prod_mulChar_add_le {A : Finset (ZMod p)}
    {χ : ZMod p → MulChar (ZMod p) ℂ} (hχ : ∃ a ∈ A, χ a ≠ 1) (N : ℕ) (hN : N < p) :
    ‖∑ j ∈ Finset.Icc 1 N, ∏ a ∈ A, (χ a) ((j : ZMod p) + a)‖ ≤
      ((A.card : ℝ) - 1) * Real.sqrt p + (Real.log p + 1 / 2) * (A.card : ℝ) * Real.sqrt p := by
  have hp : p.Prime := Fact.out
  obtain ⟨a₀, ha₀, hχ₀⟩ := hχ
  have hp3 : 3 ≤ p := three_le_of_mulChar_ne_one hχ₀
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hinj : Set.InjOn (fun j : ℕ ↦ (j : ZMod p)) (Icc 1 N) := fun i hi j hj hij ↦ by
    rw [mem_coe, mem_Icc] at hi hj; rw [natCast_eq_natCast_iff] at hij
    rcases le_total i j with h | h
    · have := Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_iff_dvd' h).mp hij) (by omega); omega
    · have := Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_iff_dvd' h).mp hij.symm) (by omega); omega
  set I : Finset (ZMod p) := (Icc 1 N).image (fun j : ℕ ↦ (j : ZMod p))
  let f : ZMod p → ℂ := fun x ↦ ∏ a ∈ A, (χ a) (x + a)
  have hsum_I : (∑ j ∈ Icc 1 N, ∏ a ∈ A, (χ a) ((j : ZMod p) + a)) = ∑ x ∈ I, f x :=
    (sum_image (f := f) hinj).symm
  rw [hsum_I]
  have h0_bound : ‖indicatorFourierSum I 0 * ∑ x : ZMod p, f x * (stdAddChar (0 * x) : ℂ)‖ ≤
      (p : ℝ) * (((A.card : ℝ) - 1) * Real.sqrt p) := by
    rw [norm_mul, indicatorFourierSum_zero, Complex.norm_natCast]
    have hI_le : (I.card : ℝ) ≤ p := by
      have : I.card ≤ p := (card_le_univ I).trans_eq (by simp [ZMod.card])
      exact_mod_cast this
    have hf0 : ‖∑ x : ZMod p, f x * (stdAddChar (0 * x) : ℂ)‖ ≤
        ((A.card : ℝ) - 1) * Real.sqrt p := by
      simpa only [zero_mul, AddChar.map_zero_eq_one, mul_one] using
        norm_sum_prod_mulChar_add_le ⟨a₀, ha₀, hχ₀⟩
    exact mul_le_mul hI_le hf0 (norm_nonneg _) hp_pos.le
  have hodd : 2 * (p / 2) + 1 = p := by rcases hp.eq_two_or_odd with rfl | hmod <;> omega
  have hp2_pos : 1 ≤ p / 2 := by omega
  have hharm : ∑ k ∈ Icc 1 (p / 2), (k : ℝ)⁻¹ ≤ Real.log p + 1 / 2 := by
    have h1 := Nat.sum_Icc_inv_le_log_add_one hp2_pos
    have hle_half : ((p / 2 : ℕ) : ℝ) ≤ (p : ℝ) / 2 := by
      rw [le_div_iff₀ two_pos]; exact_mod_cast (by omega : p / 2 * 2 ≤ p)
    have hlog_half : Real.log ((p / 2 : ℕ) : ℝ) ≤ Real.log p - Real.log 2 := by
      rw [← Real.log_div hp_pos.ne' two_pos.ne']
      exact Real.log_le_log (Nat.cast_pos.mpr hp2_pos) hle_half
    linarith [Real.log_two_gt_d9]
  have hfourier_nonzero : ∑ ξ ∈ univ.erase (0 : ZMod p), ‖indicatorFourierSum I (-ξ)‖ ≤
      (p : ℝ) * (Real.log p + 1 / 2) := by
    rw [show ∑ ξ ∈ univ.erase (0 : ZMod p), ‖indicatorFourierSum I (-ξ)‖ =
        ∑ ξ ∈ univ.erase (0 : ZMod p), ‖indicatorFourierSum I ξ‖ from
      Finset.sum_nbij (fun ξ ↦ -ξ) (fun ξ hξ ↦ by simpa using hξ)
        (fun _ _ _ _ h ↦ neg_injective h)
        (fun ξ hξ ↦ ⟨-ξ, by simpa using hξ, neg_neg ξ⟩) (fun _ _ ↦ rfl)]
    have hbij_zmod : ∑ ξ ∈ univ.erase (0 : ZMod p), ‖indicatorFourierSum I ξ‖ =
        ∑ a ∈ Icc 1 (p - 1), ‖indicatorFourierSum I (a : ZMod p)‖ := by
      symm
      refine Finset.sum_bij (fun a _ ↦ (a : ZMod p))
        (fun a ha ↦ by
          rw [mem_Icc] at ha; rw [mem_erase, ne_eq, ZMod.natCast_eq_zero_iff]
          exact ⟨fun hdvd ↦ by have := Nat.le_of_dvd (by omega) hdvd; omega, mem_univ _⟩)
        (fun a₁ h₁ a₂ h₂ h ↦ by
          rw [mem_Icc] at h₁ h₂
          rw [← ZMod.val_natCast_of_lt (by omega : a₁ < p),
            ← ZMod.val_natCast_of_lt (by omega : a₂ < p), h])
        (fun ξ hξ ↦ by
          rw [mem_erase] at hξ
          have hval : 1 ≤ ξ.val ∧ ξ.val ≤ p - 1 := by
            have := ξ.val_lt
            have hne0 : ξ.val ≠ 0 := fun h0 ↦
              hξ.1 (by rw [← ZMod.natCast_zmod_val ξ, h0, Nat.cast_zero])
            omega
          exact ⟨ξ.val, mem_Icc.mpr hval, ZMod.natCast_zmod_val ξ⟩)
        (fun _ _ ↦ rfl)
    rw [hbij_zmod]
    have hsp : Icc 1 (p - 1) = Icc 1 (p / 2) ∪ Icc (p / 2 + 1) (p - 1) := by
      ext a; simp only [mem_Icc, mem_union]; omega
    have hdisj : Disjoint (Icc 1 (p / 2)) (Icc (p / 2 + 1) (p - 1)) :=
      Finset.disjoint_left.mpr fun a h1 h2 ↦ by simp only [mem_Icc] at h1 h2; omega
    have hlow : ∑ a ∈ Icc 1 (p / 2), ‖indicatorFourierSum I (a : ZMod p)‖ ≤
        ∑ a ∈ Icc 1 (p / 2), (p : ℝ) / (2 * (a : ℝ)) :=
      Finset.sum_le_sum fun a ha ↦ by
        obtain ⟨ha1, ha2⟩ := mem_Icc.mp ha
        exact (norm_indicatorFourierSum_Icc_le hN ha1 (by omega)).trans_eq (by simp [ha2])
    have hhigh : ∑ a ∈ Icc (p / 2 + 1) (p - 1), ‖indicatorFourierSum I (a : ZMod p)‖ ≤
        ∑ k ∈ Icc 1 (p / 2), (p : ℝ) / (2 * (k : ℝ)) := by
      calc ∑ a ∈ Icc (p / 2 + 1) (p - 1), ‖indicatorFourierSum I (a : ZMod p)‖
          ≤ ∑ a ∈ Icc (p / 2 + 1) (p - 1), (p : ℝ) / (2 * ((p - a : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun a ha ↦ by
              obtain ⟨ha1, ha2⟩ := mem_Icc.mp ha
              have hnot : ¬ a ≤ p / 2 := by omega
              exact (norm_indicatorFourierSum_Icc_le hN (by omega) ha2).trans_eq (by simp [hnot])
        _ = ∑ k ∈ Icc 1 (p / 2), (p : ℝ) / (2 * (k : ℝ)) :=
            Finset.sum_bij (fun a _ ↦ p - a)
              (fun a ha ↦ by simp only [mem_Icc] at ha ⊢; omega)
              (fun a₁ h₁ a₂ h₂ h ↦ by simp only [mem_Icc] at h₁ h₂; omega)
              (fun k hk ↦ ⟨p - k, by simp only [mem_Icc] at hk ⊢; omega, by
                simp only [mem_Icc] at hk; omega⟩)
              (fun _ _ ↦ rfl)
    calc ∑ a ∈ Icc 1 (p - 1), ‖indicatorFourierSum I (a : ZMod p)‖
        = (∑ a ∈ Icc 1 (p / 2), _) + ∑ a ∈ Icc (p / 2 + 1) (p - 1), _ := by
          rw [hsp, Finset.sum_union hdisj]
      _ ≤ 2 * ∑ k ∈ Icc 1 (p / 2), (p : ℝ) / (2 * (k : ℝ)) := by linarith
      _ = (p : ℝ) * ∑ k ∈ Icc 1 (p / 2), (k : ℝ)⁻¹ := by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (p : ℝ) * (Real.log p + 1 / 2) := mul_le_mul_of_nonneg_left hharm hp_pos.le
  have hmul : (p : ℝ) * ‖∑ x ∈ I, f x‖ ≤
      (p : ℝ) * (((A.card : ℝ) - 1) * Real.sqrt p +
        (Real.log p + 1 / 2) * (A.card : ℝ) * Real.sqrt p) := by
    rw [show (p : ℝ) * ‖∑ x ∈ I, f x‖ = ‖(p : ℂ) * ∑ x ∈ I, f x‖ by
      rw [norm_mul, Complex.norm_natCast], fourier_sum_subset_eq f I,
      ← Finset.add_sum_erase univ _ (mem_univ (0 : ZMod p))]
    calc ‖indicatorFourierSum I (-0) * ∑ x : ZMod p, f x * (stdAddChar (0 * x) : ℂ) +
            ∑ ξ ∈ univ.erase (0 : ZMod p), indicatorFourierSum I (-ξ) *
              ∑ x : ZMod p, f x * (stdAddChar (ξ * x) : ℂ)‖
        ≤ ‖indicatorFourierSum I 0 * ∑ x : ZMod p, f x * (stdAddChar (0 * x) : ℂ)‖ +
            ∑ ξ ∈ univ.erase (0 : ZMod p), ‖indicatorFourierSum I (-ξ)‖ *
              ‖∑ x : ZMod p, f x * (stdAddChar (ξ * x) : ℂ)‖ := by
          rw [neg_zero]
          exact (norm_add_le _ _).trans
            (add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ _ ↦
              (norm_mul _ _).le)))
      _ ≤ (p : ℝ) * (((A.card : ℝ) - 1) * Real.sqrt p) +
            (∑ ξ ∈ univ.erase (0 : ZMod p), ‖indicatorFourierSum I (-ξ)‖) *
              ((A.card : ℝ) * Real.sqrt p) := by
          refine add_le_add h0_bound ?_
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun ξ _ ↦
            mul_le_mul_of_nonneg_left
              (norm_sum_prod_mulChar_add_mul_stdAddChar_le ⟨a₀, ha₀, hχ₀⟩ ξ) (norm_nonneg _)
      _ ≤ (p : ℝ) * (((A.card : ℝ) - 1) * Real.sqrt p) +
            ((p : ℝ) * (Real.log p + 1 / 2)) * ((A.card : ℝ) * Real.sqrt p) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hfourier_nonzero (by positivity))
      _ = (p : ℝ) * (((A.card : ℝ) - 1) * Real.sqrt p +
            (Real.log p + 1 / 2) * (A.card : ℝ) * Real.sqrt p) := by ring
  exact le_of_mul_le_mul_left hmul hp_pos

/-- **Two-logarithm corollary for incomplete interval multi-character sums** over `ZMod p`: for
any prime `p`, `N < p`, and shifted multiplicative characters with at least one `χ a ≠ 1`,
`‖∑ j ∈ Finset.Icc 1 N, ∏ a ∈ A, (χ a) (j + a)‖ ≤ 2 * |A| * √p * log p`. -/
theorem norm_sum_Icc_prod_mulChar_add_le_two_mul {A : Finset (ZMod p)}
    {χ : ZMod p → MulChar (ZMod p) ℂ} (hχ : ∃ a ∈ A, χ a ≠ 1) (N : ℕ) (hN : N < p) :
    ‖∑ j ∈ Finset.Icc 1 N, ∏ a ∈ A, (χ a) ((j : ZMod p) + a)‖ ≤
      2 * (A.card : ℝ) * Real.sqrt p * Real.log p := by
  have hp : p.Prime := Fact.out
  obtain ⟨a₀, ha₀, hχ₀⟩ := hχ
  have hp3 : 3 ≤ p := three_le_of_mulChar_ne_one hχ₀
  have hA1 : (1 : ℝ) ≤ A.card := Nat.one_le_cast.mpr (Finset.Nonempty.card_pos ⟨a₀, ha₀⟩)
  have htriv : ‖∑ j ∈ Finset.Icc 1 N, ∏ a ∈ A, (χ a) ((j : ZMod p) + a)‖ ≤ (N : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Icc 1 N, ‖∏ a ∈ A, (χ a) ((j : ZMod p) + a)‖
        ≤ ∑ _j ∈ Icc 1 N, (1 : ℝ) := sum_le_sum fun j _ ↦ by
          rw [norm_prod]
          exact prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun a _ ↦ norm_mulChar_le_one _ _)
      _ = (N : ℝ) := by simp
  have hexp3_lt : Real.exp 3 < 25 := by
    have heq : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
    have h1 : Real.exp 1 < (28 : ℝ) / 10 := Real.exp_one_lt_d9.trans (by norm_num)
    rw [heq]
    exact (pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by decide)).trans (by norm_num)
  by_cases hp7 : 7 ≤ p
  · have hlog : (3 : ℝ) / 2 ≤ Real.log p := by
      rw [show (3 : ℝ) / 2 = Real.log (Real.exp (3 / 2)) from (Real.log_exp _).symm]
      refine Real.log_le_log (Real.exp_pos _) ?_
      have hsq : Real.exp (3 / 2) ^ 2 = Real.exp 3 := by
        rw [sq, ← Real.exp_add]; norm_num
      have h7 : (7 : ℝ) ≤ p := by exact_mod_cast hp7
      nlinarith [Real.exp_pos (3 / 2), hexp3_lt]
    have hcoef : ((A.card : ℝ) - 1) + (Real.log p + 1 / 2) * (A.card : ℝ) ≤
        2 * (A.card : ℝ) * Real.log p := by nlinarith
    refine (norm_sum_Icc_prod_mulChar_add_le ⟨a₀, ha₀, hχ₀⟩ N hN).trans ?_
    calc ((A.card : ℝ) - 1) * Real.sqrt p + (Real.log p + 1 / 2) * (A.card : ℝ) * Real.sqrt p
        = (((A.card : ℝ) - 1) + (Real.log p + 1 / 2) * (A.card : ℝ)) * Real.sqrt p := by ring
      _ ≤ (2 * (A.card : ℝ) * Real.log p) * Real.sqrt p :=
          mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg p)
      _ = 2 * (A.card : ℝ) * Real.sqrt p * Real.log p := by ring
  · have hp35 : p = 3 ∨ p = 5 := by
      have : p ≠ 4 ∧ p ≠ 6 := ⟨fun h ↦ by subst h; exact absurd hp (by decide),
        fun h ↦ by subst h; exact absurd hp (by decide)⟩
      omega
    rcases hp35 with rfl | rfl
    · have hN2 : (N : ℝ) ≤ 2 := by exact_mod_cast (by omega : N ≤ 2)
      have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num))
      have hsq3 : (1 : ℝ) ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
      have hprod1 : (1 : ℝ) ≤ (A.card : ℝ) * Real.sqrt 3 * Real.log 3 :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA1 hsq3) hlog3
      exact htriv.trans (by push_cast; linarith)
    · have hN4 : (N : ℝ) ≤ 4 := by exact_mod_cast (by omega : N ≤ 4)
      have hlog5 : (3 : ℝ) / 2 ≤ Real.log 5 := by
        rw [show (3 : ℝ) / 2 = Real.log (Real.exp (3 / 2)) from (Real.log_exp _).symm]
        refine Real.log_le_log (Real.exp_pos _) ?_
        have hsq : Real.exp (3 / 2) ^ 2 = Real.exp 3 := by
          rw [sq, ← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (3 / 2), hexp3_lt]
      have hsq5 : (2 : ℝ) ≤ Real.sqrt 5 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have hprod3 : (3 : ℝ) ≤ Real.sqrt 5 * Real.log 5 := by nlinarith
      have hprodA : (3 : ℝ) ≤ (A.card : ℝ) * (Real.sqrt 5 * Real.log 5) := by nlinarith
      exact htriv.trans (by push_cast; linarith)

end Bounds

/-! ### 5. Non-vacuity and sharpness witnesses at `p = 5` -/

section Witnesses

/-- **Non-vacuity witness (`p = 5`, `A = {0, 1}`, distinct nontrivial characters)**: over
`ZMod 5`, there exists a family `χ : ZMod 5 → MulChar (ZMod 5) ℂ` with `χ 0 ≠ 1`, `χ 1 ≠ 1`, and
`χ 0 ≠ χ 1` satisfying the multi-character Weil bound on `{0, 1}`. -/
theorem nonvacuity_prod_mulChar_mod_five :
    ∃ (χ : ZMod 5 → MulChar (ZMod 5) ℂ),
      χ 0 ≠ 1 ∧ χ 1 ≠ 1 ∧ χ 0 ≠ χ 1 ∧
      ‖∑ x : ZMod 5, ∏ a ∈ ({0, 1} : Finset (ZMod 5)), (χ a) (x - a)‖ ≤
        ((({0, 1} : Finset (ZMod 5)).card : ℝ) - 1) * Real.sqrt 5 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨η, hη4, _⟩ := exists_mulChar_generator (p := 5)
  have hη_ne1 : η ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hη4; omega
  have hη2_ne1 : η ^ 2 ≠ 1 := fun h1 ↦ by
    have hdvd : orderOf η ∣ 2 := orderOf_dvd_of_pow_eq_one h1
    rw [hη4] at hdvd
    norm_num at hdvd
  have hη_ne_sq : η ≠ η ^ 2 := fun h ↦ hη_ne1 <| by
    have : η * 1 = η * η := by simpa [sq] using h
    exact (mul_left_cancel this).symm
  let χ : ZMod 5 → MulChar (ZMod 5) ℂ := fun a ↦ if a = 0 then η else η ^ 2
  have h0 : χ 0 = η := by simp [χ]
  have h1 : χ 1 = η ^ 2 := by simp [χ]
  exact ⟨χ, h0 ▸ hη_ne1, h1 ▸ hη2_ne1, h0 ▸ h1 ▸ hη_ne_sq,
    norm_sum_prod_mulChar_sub_le ⟨0, by simp, h0 ▸ hη_ne1⟩⟩

/-- **Sharpness counterexample (`p = 5`, `A = {0, 1}`, all trivial characters)**: when every
`χ a = 1`, the hypothesis `∃ a ∈ A, χ a ≠ 1` fails and the sum equals `3 > √5 = (|A| - 1)√5`. -/
theorem counterexample_prod_trivial_mulChar_mod_five :
    ‖∑ x : ZMod 5, ∏ a ∈ ({0, 1} : Finset (ZMod 5)), (1 : MulChar (ZMod 5) ℂ) (x - a)‖ >
      ((({0, 1} : Finset (ZMod 5)).card : ℝ) - 1) * Real.sqrt 5 := by
  have h01 : (0 : ZMod 5) ≠ 1 := by decide
  have hcard3 : (univ.filter (fun x : ZMod 5 ↦ ¬ (x = 0 ∨ x = 1))).card = 3 := by decide
  have hsum : (∑ x : ZMod 5, ∏ a ∈ ({0, 1} : Finset (ZMod 5)),
      (1 : MulChar (ZMod 5) ℂ) (x - a)) = 3 := by
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hval : ∀ x : ZMod 5,
        (∏ a ∈ ({0, 1} : Finset (ZMod 5)), (1 : MulChar (ZMod 5) ℂ) (x - a)) =
          if x = 0 ∨ x = 1 then 0 else 1 := fun x ↦ by
      rw [prod_pair h01]
      by_cases hx0 : x = 0
      · rw [hx0, sub_zero, MulChar.map_zero, zero_mul]; simp
      · by_cases hx1 : x = 1
        · rw [hx1, sub_self, MulChar.map_zero, mul_zero]; simp
        · rw [sub_zero, MulChar.one_apply (isUnit_iff_ne_zero.mpr hx0),
            MulChar.one_apply (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hx1)), mul_one]
          simp [hx0, hx1]
    simp_rw [hval]
    have hfin : (∑ x : ZMod 5, (if x = 0 ∨ x = 1 then (0 : ℂ) else 1)) =
        (((univ.filter (fun x : ZMod 5 ↦ ¬ (x = 0 ∨ x = 1))).card : ℕ) : ℂ) := by
      rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_one]
    rw [hfin, hcard3]; norm_num
  rw [hsum, card_pair h01]
  norm_num; rw [Real.sqrt_lt' (by norm_num)]; norm_num

end Witnesses

end ZMod
