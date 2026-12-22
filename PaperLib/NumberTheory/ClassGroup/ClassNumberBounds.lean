module

import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.ClassNumberOne.OrderClassification
public import PaperLib.NumberTheory.QuadraticOrder.ConductorLattice.Discriminant

import PaperLib.NumberTheory.ClassFieldHecke.BrauerSiegel
import PaperLib.NumberTheory.QuadraticOrder.ConductorLattice.Lattice
import PaperLib.NumberTheory.QuadraticOrder.ConductorLattice.OverorderPicard
import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
import Mathlib.NumberTheory.NumberField.QuadraticField.Basic
import TauCeti.Algebra.Order.Ring.Square
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values
import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.Units

/-!
# Imaginary Quadratic Class Number Classification and Effective Lower Bounds

This module formalizes the Baker–Heegner–Stark class-number-one classification and the
Goldfeld–Gross–Zagier–Oesterlé effective logarithmic class-number lower bound as a canonical
published-pillar megatheorem in `PaperLib`, together with foundations under standard Lean axioms,
base-case witnesses, hypothesis-sharpness counterexamples, and Siegel–Heilbronn lower bounds and
finiteness for all negative quadratic orders derived from `NumberField.brauerSiegel`:

1. **Foundations (under standard Lean axioms), witnesses, and sharpness counterexamples**
   (proved under standard Lean axioms, unmarked):
   - Oesterlé's finite Euler product `PaperLib.NumberTheory.ClassGroup.oesterleProduct` on
     `ℕ`, with positivity, upper bound `≤ 1`, and evaluation at `0`, `1`, and primes.
   - Elementary power lower bound `φ(f) ≫_ε f^{1 - ε}` for Euler's totient function and the
     conductor-order class-number inequality `h(-n) · φ(f) ≤ 3 · h(-f² n)` via the relative
     Picard identity `card_pic_intAddMulOrder_mul_relIndex_mul_prod_eq`.
   - Base-case witnesses at `Δ = 3, 4, 163`, small-discriminant completeness for `Δ < 51`, and
     concrete Goldfeld–Gross–Zagier verifications at `Δ = 3, 4, 7`.
   - Hypothesis-sharpness counterexamples at `Δ = 12` (showing `Int.IsFundamentalDiscr (-Δ)`
     cannot be weakened to `Int.IsQuadraticDiscr (-Δ)` in the 9-element classification), `Δ = 20`
     (a fundamental discriminant outside `heegnerDiscriminants` with `2 ≤ h(-20)`), and `Δ = 0`
     (showing `Int.IsFundamentalDiscr (-Δ)` cannot be dropped in Goldfeld–Gross–Zagier).
2. **Effective imaginary quadratic class-number megatheorem**
   (`effective_imagQuad_classNumber_bounds`):
   combines the Baker–Heegner–Stark completeness of the nine fundamental Heegner discriminants
   (upgraded via `card_pic_intAddMulOrder_eq_one_iff_of_classNumber_eq_one_imp` to all thirteen
   imaginary quadratic order discriminants, the four non-fundamental order discriminants,
   `2 ≤ h(-Δ)` for `Δ > 163`, finiteness and exact cardinality `13`, arbitrary imaginary quadratic
   number fields, and degree-one Hilbert class polynomials) with the Goldfeld–Gross–Zagier–Oesterlé
   effective logarithmic lower bound `(1 / 7000) · log Δ · oesterleProduct Δ < h(-Δ)` (yielding
   prime specialization `p ≡ 3 (mod 4)` and the explicit exponential upper bound `p < exp(7000 H)`
   whenever `h(-p) ≤ H`).
3. **Siegel lower bounds and Gauss–Heilbronn finiteness for all negative quadratic orders**
   (derived from `NumberField.brauerSiegel` and bundled in `classNumberBounds_corollaries`):
   uniform and asymptotic lower bounds `c · Δ^{1/2 - ε} ≤ h(-Δ)` across all negative quadratic
   order discriminants `-Δ` and finiteness of `{Δ | Int.IsQuadraticDiscr (-Δ) ∧ h(-Δ) ≤ n}`.

## Main definitions

- `PaperLib.NumberTheory.ClassGroup.oesterleProduct`: Oesterlé's finite Euler product
  `∏_{p ∣ n, p ≠ n} (1 - ⌊2 √p⌋ / (p + 1))`.

## Main results

- Foundations (under standard Lean axioms), witnesses, and sharpness counterexamples (unmarked):
  - `PaperLib.NumberTheory.ClassGroup.oesterleProduct_def`,
    `PaperLib.NumberTheory.ClassGroup.oesterleProduct_zero`,
    `PaperLib.NumberTheory.ClassGroup.oesterleProduct_one`,
    `PaperLib.NumberTheory.ClassGroup.oesterleProduct_pos`,
    `PaperLib.NumberTheory.ClassGroup.oesterleProduct_le_one`,
    `PaperLib.NumberTheory.ClassGroup.oesterleProduct_prime`
  - `PaperLib.NumberTheory.ClassGroup.exists_pos_mul_rpow_le_totient`,
    `PaperLib.NumberTheory.ClassGroup.card_primitiveReducedForms_mul_totient_le_three_mul`
  - `PaperLib.NumberTheory.ClassGroup.baker_heegner_stark_witness_three`,
    `PaperLib.NumberTheory.ClassGroup.baker_heegner_stark_witness_four`,
    `PaperLib.NumberTheory.ClassGroup.baker_heegner_stark_witness_one_sixty_three`,
    `PaperLib.NumberTheory.ClassGroup.mem_heegnerDiscriminants_of_lt_fifty_one`
  - `PaperLib.NumberTheory.ClassGroup.goldfeld_gross_zagier_witness_three`,
    `PaperLib.NumberTheory.ClassGroup.goldfeld_gross_zagier_witness_four`,
    `PaperLib.NumberTheory.ClassGroup.goldfeld_gross_zagier_witness_seven`
  - `PaperLib.NumberTheory.ClassGroup.sharpness_baker_heegner_stark_twelve`,
    `PaperLib.NumberTheory.ClassGroup.sharpness_baker_heegner_stark_twenty`,
    `PaperLib.NumberTheory.ClassGroup.sharpness_goldfeld_gross_zagier_zero`
- Published-pillar megatheorem:
  - `PaperLib.NumberTheory.ClassGroup.effective_imagQuad_classNumber_bounds`
- Bundled `@[megatheorem_corollary]` consequences (Baker–Heegner–Stark order, number-field, and
  Hilbert-class-polynomial classifications; Siegel order lower bounds and Gauss–Heilbronn
  finiteness from `NumberField.brauerSiegel`; Goldfeld–Gross–Zagier prime lower and exponential
  upper bounds):
  - `PaperLib.NumberTheory.ClassGroup.classNumberBounds_corollaries`

## References

- K. Heegner, *Diophantische Analysis und Modulfunktionen*, Math. Z. **56** (1952), 227–253,
  `doi:10.1007/BF01174749`.
- A. Baker, *Linear forms in the logarithms of algebraic numbers*, Mathematika **13** (1966),
  no. 2, 204–216, `doi:10.1112/S0025579300003971`.
- H. M. Stark, *A complete determination of the complex quadratic fields of class-number one*,
  Michigan Math. J. **14** (1967), no. 1, 1–27, Theorem 1, `doi:10.1307/mmj/1028999653`.
- H. M. Stark, *On the "gap" in a theorem of Heegner*, J. Number Theory **1** (1969), no. 1,
  16–27, `doi:10.1016/0022-314X(69)90023-7`.
- D. M. Goldfeld, *The class number of quadratic fields and the conjectures of Birch and
  Swinnerton-Dyer*, Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) **3** (1976), no. 4, 623–663
  (MR0450233).
- D. Goldfeld, *Gauss' class number problem for imaginary quadratic fields*, Bull. Amer. Math.
  Soc. (N.S.) **13** (1985), no. 1, 23–37, `doi:10.1090/S0273-0979-1985-15352-2`.
- J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki,
  Vol. 1983/84, Exp. No. 631, Astérisque **121–122** (1985), 309–323 (MR0768967).
- B. H. Gross and D. B. Zagier, *Heegner points and derivatives of L-series*, Invent. Math. **84**
  (1986), no. 2, 225–320, `doi:10.1007/BF01388809`.
- C. L. Siegel, *Über die Classenzahl quadratischer Zahlkörper*, Acta Arith. **1** (1935), no. 1,
  83–86, `doi:10.4064/aa-1-1-83-86`.
- R. Brauer, *On the zeta-functions of algebraic number fields*, Amer. J. Math. **69** (1947),
  no. 2, 243–250, `doi:10.2307/2371849`.
- H. Cohen, *A Course in Computational Algebraic Number Theory*, Graduate Texts in Mathematics
  **138**, Springer, Berlin, 1993, `doi:10.1007/978-3-662-02945-9`.
- H. Davenport, *Multiplicative Number Theory*, 2nd ed., Graduate Texts in Mathematics **74**,
  Springer, New York, 1980, `doi:10.1007/978-1-4757-5927-3`.
- J. Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften **322**,
  Springer, Berlin, 1999, `doi:10.1007/978-3-662-03983-0`.
-/

public section

open Finset
open scoped BigOperators NumberField

namespace PaperLib.NumberTheory.ClassGroup

open TauCeti

/-! ### Part 1: Foundations (under standard Lean axioms) (`oesterleProduct`), Witnesses, and
Sharpness -/

section StandardAxiomsFoundations

/-- Oesterlé's finite Euler product
`∏_{p ∣ n, p ≠ n} (1 - ⌊2 √p⌋ / (p + 1))`
appearing in the Goldfeld–Gross–Zagier–Oesterlé effective lower bound on imaginary quadratic class
numbers. -/
noncomputable def oesterleProduct (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors.erase n,
    (1 - (Nat.floor (2 * Real.sqrt (p : ℝ)) : ℝ) / ((p : ℝ) + 1))

/-- Definitional unfolding of `PaperLib.NumberTheory.ClassGroup.oesterleProduct`. -/
theorem oesterleProduct_def (n : ℕ) :
    oesterleProduct n =
      ∏ p ∈ n.primeFactors.erase n,
        (1 - (Nat.floor (2 * Real.sqrt (p : ℝ)) : ℝ) / ((p : ℝ) + 1)) := by
  rfl

/-- Evaluation of `oesterleProduct` at `0`. -/
@[simp, grind =]
theorem oesterleProduct_zero : oesterleProduct 0 = 1 := by
  simp [oesterleProduct_def]

/-- Evaluation of `oesterleProduct` at `1`. -/
@[simp, grind =]
theorem oesterleProduct_one : oesterleProduct 1 = 1 := by
  simp [oesterleProduct_def]

private lemma oesterleFactor_pos {p : ℕ} (hp : p.Prime) :
    0 < 1 - (Nat.floor (2 * Real.sqrt (p : ℝ)) : ℝ) / ((p : ℝ) + 1) := by
  have hpR : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp.two_le
  have hsq : (2 * Real.sqrt (p : ℝ)) ^ 2 < ((p : ℝ) + 1) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have hfl : (Nat.floor (2 * Real.sqrt (p : ℝ)) : ℝ) < (p : ℝ) + 1 :=
    lt_of_le_of_lt (Nat.floor_le (by positivity))
      (lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq)
  linarith [(div_lt_one (by positivity : (0 : ℝ) < (p : ℝ) + 1)).mpr hfl]

/-- For every natural number `n`, `oesterleProduct n` is strictly positive. -/
theorem oesterleProduct_pos (n : ℕ) : 0 < oesterleProduct n := by
  rw [oesterleProduct_def]
  exact Finset.prod_pos fun _ hp ↦
    oesterleFactor_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))

/-- For every natural number `n`, `oesterleProduct n ≤ 1`. -/
theorem oesterleProduct_le_one (n : ℕ) : oesterleProduct n ≤ 1 := by
  rw [oesterleProduct_def]
  exact Finset.prod_le_one₀
    (fun _ hp ↦ (oesterleFactor_pos (Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase hp))).le)
    (fun _ _ ↦ sub_le_self 1 (by positivity))

/-- At any prime `p`, the erased prime-factor set is empty, so `oesterleProduct p = 1`. -/
@[simp, grind =]
theorem oesterleProduct_prime {p : ℕ} (hp : p.Prime) : oesterleProduct p = 1 := by
  rw [oesterleProduct_def, hp.primeFactors]
  simp

/-- **Elementary power lower bound on Euler's totient function (under standard Lean axioms)**: for
every `ε > 0`, there exists `c > 0` such that `c · f^(1 - ε) ≤ φ(f)` for every positive integer
`f`. -/
theorem exists_pos_mul_rpow_le_totient {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ {f : ℕ}, 0 < f → c * (f : ℝ) ^ (1 - ε) ≤ (f.totient : ℝ) := by
  let P : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / ε))
  refine ⟨((1 : ℝ) / 2) ^ P, by positivity, fun {f} hf ↦ ?_⟩
  have hf_pos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr hf
  have hprod_pos : (0 : ℝ) < ∏ p ∈ f.primeFactors, (p : ℝ) :=
    Finset.prod_pos fun p hp ↦ Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
  have htot_eq : (f.totient : ℝ) =
      (f : ℝ) * ∏ p ∈ f.primeFactors, ((p : ℝ) - 1) / (p : ℝ) := by
    have hmul := congrArg (Nat.cast : ℕ → ℝ) (Nat.totient_mul_prod_primeFactors f)
    push_cast at hmul
    have hcast : ∏ p ∈ f.primeFactors, ((p - 1 : ℕ) : ℝ) =
        ∏ p ∈ f.primeFactors, ((p : ℝ) - 1) :=
      Finset.prod_congr rfl fun p hp ↦ Nat.cast_pred (Nat.prime_of_mem_primeFactors hp).pos
    rw [hcast] at hmul
    rw [Finset.prod_div_distrib, mul_div_assoc', eq_div_iff hprod_pos.ne']
    exact hmul
  rw [htot_eq, ← Finset.prod_filter_mul_prod_filter_not f.primeFactors (· < P)]
  set S₁ := f.primeFactors.filter (· < P)
  set S₂ := f.primeFactors.filter (fun p ↦ ¬ p < P)
  have hhalf : ∀ p ∈ f.primeFactors, (1 : ℝ) / 2 ≤ ((p : ℝ) - 1) / (p : ℝ) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr (Nat.prime_of_mem_primeFactors hp).two_le
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hS₁ : ((1 : ℝ) / 2) ^ P ≤ ∏ p ∈ S₁, ((p : ℝ) - 1) / (p : ℝ) := by
    have hcard : #S₁ ≤ P := by
      have hsub : S₁ ⊆ Finset.range P := fun p hp ↦
        Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      simpa using Finset.card_le_card hsub
    calc ((1 : ℝ) / 2) ^ P
        ≤ ((1 : ℝ) / 2) ^ #S₁ :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard
      _ = ∏ _ ∈ S₁, ((1 : ℝ) / 2) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ S₁, ((p : ℝ) - 1) / (p : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun p hp ↦
            hhalf p (Finset.mem_filter.mp hp).1
  have hS₂ : (f : ℝ) ^ (-ε) ≤ ∏ p ∈ S₂, ((p : ℝ) - 1) / (p : ℝ) := by
    have hterm : ∀ p ∈ S₂, (p : ℝ) ^ (-ε) ≤ ((p : ℝ) - 1) / (p : ℝ) := by
      intro p hp
      obtain ⟨hpf, hge⟩ := Finset.mem_filter.mp hp
      have hp_pos : (0 : ℝ) < (p : ℝ) :=
        Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hpf).pos
      have hP_le : (2 : ℝ) ^ (1 / ε) ≤ (p : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (not_lt.mp hge))
      have h2_le : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
        have h := Real.rpow_le_rpow (by positivity) hP_le hε.le
        rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one] at h
        exact h
      have hinv : (p : ℝ) ^ (-ε) ≤ (1 : ℝ) / 2 := by
        rw [Real.rpow_neg hp_pos.le, one_div]
        exact inv_anti₀ (by norm_num) h2_le
      exact hinv.trans (hhalf p hpf)
    have hprod_le : (∏ p ∈ S₂, (p : ℝ)) ≤ (f : ℝ) := by
      have hdvd : (∏ p ∈ S₂, p) ∣ f :=
        (Finset.prod_dvd_prod_of_subset S₂ f.primeFactors id (Finset.filter_subset _ _)).trans
          (Nat.prod_primeFactors_dvd f)
      rw [← Nat.cast_prod]
      exact Nat.cast_le.mpr (Nat.le_of_dvd hf hdvd)
    have hprod_S₂_pos : (0 : ℝ) < ∏ p ∈ S₂, (p : ℝ) :=
      Finset.prod_pos fun p hp ↦
        Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
    calc (f : ℝ) ^ (-ε)
        ≤ (∏ p ∈ S₂, (p : ℝ)) ^ (-ε) :=
          Real.rpow_le_rpow_of_nonpos hprod_S₂_pos hprod_le (by linarith)
      _ = ∏ p ∈ S₂, (p : ℝ) ^ (-ε) :=
          (Real.finsetProd_rpow S₂ (fun p ↦ (p : ℝ)) (fun p _ ↦ Nat.cast_nonneg p) (-ε)).symm
      _ ≤ ∏ p ∈ S₂, ((p : ℝ) - 1) / (p : ℝ) :=
          Finset.prod_le_prod₀ (fun p _ ↦ Real.rpow_nonneg (Nat.cast_nonneg p) _) hterm
  have hmul_le : ((1 : ℝ) / 2) ^ P * (f : ℝ) ^ (-ε) ≤
      (∏ p ∈ S₁, ((p : ℝ) - 1) / (p : ℝ)) * ∏ p ∈ S₂, ((p : ℝ) - 1) / (p : ℝ) :=
    mul_le_mul hS₁ hS₂ (Real.rpow_nonneg hf_pos.le _)
      (Finset.prod_nonneg fun p hp ↦ by linarith [hhalf p (Finset.mem_filter.mp hp).1])
  have hrpow : (f : ℝ) ^ (1 - ε) = (f : ℝ) * (f : ℝ) ^ (-ε) := by
    rw [sub_eq_add_neg, Real.rpow_add hf_pos, Real.rpow_one]
  rw [hrpow]
  calc ((1 : ℝ) / 2) ^ P * ((f : ℝ) * (f : ℝ) ^ (-ε))
      = (f : ℝ) * (((1 : ℝ) / 2) ^ P * (f : ℝ) ^ (-ε)) := by ring
    _ ≤ (f : ℝ) * ((∏ p ∈ S₁, ((p : ℝ) - 1) / (p : ℝ)) *
          ∏ p ∈ S₂, ((p : ℝ) - 1) / (p : ℝ)) :=
        mul_le_mul_of_nonneg_left hmul_le hf_pos.le

/-- **Conductor-order class-number lower bound (under standard Lean axioms)**: if
`-(Δ : ℤ) = f² · (-n)` with `-n` a negative fundamental discriminant and `f > 0`, then
`#(primitiveReducedForms n) · φ(f) ≤ 3 · #(primitiveReducedForms Δ)`. -/
theorem card_primitiveReducedForms_mul_totient_le_three_mul {Δ n f : ℕ}
    (hfund : Int.IsFundamentalDiscr (-(n : ℤ))) (hf : 0 < f)
    (hΔ : (-(Δ : ℤ)) = (f : ℤ) ^ 2 * (-(n : ℤ))) :
    #(primitiveReducedForms n) * f.totient ≤ 3 * #(primitiveReducedForms Δ) := by
  have hn_pos : 0 < n := by
    have := hfund.ne_zero
    omega
  have : NeZero n := ⟨hn_pos.ne'⟩
  have : NeZero f := ⟨hf.ne'⟩
  let D : ℤ := -(n : ℤ)
  have hD_fund : D.IsFundamentalDiscr := hfund
  have : Fact (¬ IsSquare D) := TauCeti.instFactNotIsSquareNegNatCast n
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hD_neg : (D : ℚ) < 0 := by exact_mod_cast (by omega : D < 0)
  have htc : NumberField.IsTotallyComplex K := QuadraticAlgebra.isTotallyComplex_iff.mpr hD_neg
  have hdiscr : NumberField.discr K = -(n : ℤ) := by
    rw [QuadraticOrder.discr_quadraticAlgebra_eq_fundamentalDiscrPart D
      hD_fund.emod_four_eq_zero_or_one, hD_fund.fundamentalDiscrPart_eq]
  have hpic_f : Nat.card (GlobalNumberFields.Pic (GlobalNumberFields.intAddMulOrder K f)) =
      #(primitiveReducedForms Δ) :=
    BinaryQuadraticForm.card_pic_intAddMulOrder_eq_card_primitiveReducedForms hK
      (by rw [hdiscr]; exact hΔ.symm)
  have hpic_1 : Nat.card (GlobalNumberFields.Pic (GlobalNumberFields.intAddMulOrder K 1)) =
      #(primitiveReducedForms n) := by
    rw [GlobalNumberFields.NumberFieldOrder.card_pic_intAddMulOrder_one,
      Nat.card_eq_fintype_card, ← NumberField.classNumber,
      BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms_of_discr_eq hK hdiscr]
  have hrel := GlobalNumberFields.NumberFieldOrder.card_pic_intAddMulOrder_mul_relIndex_mul_prod_eq
    (K := K) hK (one_dvd f)
  simp only [Nat.primeFactors_one, Finset.prod_empty, mul_one, hpic_f, hpic_1] at hrel
  have hunit_le : ((GlobalNumberFields.intAddMulOrder K f).orderUnitRange.relIndex
      (GlobalNumberFields.intAddMulOrder K 1).orderUnitRange : ℤ) ≤ 3 := by
    rw [GlobalNumberFields.NumberFieldOrder.intAddMulOrder_one,
      GlobalNumberFields.NumberFieldOrder.orderUnitRange_maximal,
      Subgroup.relIndex_top_right, GlobalNumberFields.NumberFieldOrder.orderUnitRange_def,
      GlobalNumberFields.NumberFieldOrder.index_range_unitsMap_intAddMulOrder hK]
    split_ifs <;> norm_num
  have htot_le : (f.totient : ℤ) ≤ ∏ p ∈ f.primeFactors,
      (p : ℤ) ^ (f.factorization p - 1) *
        ((p : ℤ) - Multiquadratic.fundamentalDiscriminantChar (NumberField.discr K)
          (@NumberField.QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩) p) := by
    have htot_eq : (f.totient : ℤ) = ∏ p ∈ f.primeFactors,
        (p : ℤ) ^ (f.factorization p - 1) * ((p : ℤ) - 1) := by
      rw [Nat.totient_eq_prod_factorization hf.ne', Finsupp.prod, Nat.support_factorization]
      push_cast
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [Nat.cast_pred (Nat.prime_of_mem_primeFactors hp).pos]
    rw [htot_eq]
    refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) fun p _ ↦ ?_
    · have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      exact mul_nonneg (by positivity) (by linarith)
    · have hχ := Multiquadratic.fundamentalDiscriminantChar_le_one
        (@NumberField.QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩) p
      have hp0 : (0 : ℤ) ≤ (p : ℤ) ^ (f.factorization p - 1) := by positivity
      exact mul_le_mul_of_nonneg_left (by linarith) hp0
  have hZ : (#(primitiveReducedForms n) : ℤ) * (f.totient : ℤ) ≤
      3 * (#(primitiveReducedForms Δ) : ℤ) := by
    have h1 : (#(primitiveReducedForms n) : ℤ) * (f.totient : ℤ) ≤
        (#(primitiveReducedForms n) : ℤ) * ∏ p ∈ f.primeFactors,
          (p : ℤ) ^ (f.factorization p - 1) *
            ((p : ℤ) - Multiquadratic.fundamentalDiscriminantChar (NumberField.discr K)
              (@NumberField.QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩) p) :=
      mul_le_mul_of_nonneg_left htot_le (Nat.cast_nonneg _)
    have h2 : (#(primitiveReducedForms Δ) : ℤ) *
        ((GlobalNumberFields.intAddMulOrder K f).orderUnitRange.relIndex
          (GlobalNumberFields.intAddMulOrder K 1).orderUnitRange : ℤ) ≤
        3 * (#(primitiveReducedForms Δ) : ℤ) := by
      have := mul_le_mul_of_nonneg_left hunit_le (Nat.cast_nonneg #(primitiveReducedForms Δ))
      linarith
    linarith
  exact_mod_cast hZ

private lemma exists_neg_fundamental_sq_mul {Δ : ℕ} (hΔ_pos : 0 < Δ)
    (hquad : Int.IsQuadraticDiscr (-(Δ : ℤ))) :
    ∃ n f : ℕ, Int.IsFundamentalDiscr (-(n : ℤ)) ∧ 0 < f ∧ Δ = f ^ 2 * n := by
  obtain ⟨⟨D₀, f⟩, ⟨hD₀, hf_pos, hDeq⟩, -⟩ :=
    Int.existsUnique_isFundamentalDiscr_mul_sq hquad (by omega)
  dsimp only at hD₀ hf_pos hDeq
  have hD₀_neg : D₀ < 0 := by nlinarith [pow_pos (Nat.cast_pos.mpr hf_pos : (0 : ℤ) < f) 2]
  have hD₀_eq : D₀ = -(D₀.natAbs : ℤ) := by
    have := Int.abs_eq_natAbs D₀
    have habs : |D₀| = -D₀ := abs_of_neg hD₀_neg
    omega
  refine ⟨D₀.natAbs, f, hD₀_eq ▸ hD₀, hf_pos, ?_⟩
  rw [hD₀_eq] at hDeq
  have hZ : (Δ : ℤ) = (f : ℤ) ^ 2 * (D₀.natAbs : ℤ) := by linarith
  exact_mod_cast hZ

/-- **Baker–Heegner–Stark witness at `Δ = 3` (under standard Lean axioms)**: `-3` is a fundamental
discriminant, `#(primitiveReducedForms 3) = 1`, and `3 ∈ heegnerDiscriminants`. -/
theorem baker_heegner_stark_witness_three :
    Int.IsFundamentalDiscr (-(3 : ℕ) : ℤ) ∧
      #(primitiveReducedForms 3) = 1 ∧ 3 ∈ heegnerDiscriminants :=
  ⟨isFundamentalDiscr_neg_of_mem_heegnerDiscriminants (by simp),
    card_primitiveReducedForms_eq_one_of_mem_heegnerDiscriminants (by simp), by simp⟩

/-- **Baker–Heegner–Stark witness at `Δ = 4` (under standard Lean axioms)**: `-4` is a fundamental
discriminant, `#(primitiveReducedForms 4) = 1`, and `4 ∈ heegnerDiscriminants`. -/
theorem baker_heegner_stark_witness_four :
    Int.IsFundamentalDiscr (-(4 : ℕ) : ℤ) ∧
      #(primitiveReducedForms 4) = 1 ∧ 4 ∈ heegnerDiscriminants :=
  ⟨isFundamentalDiscr_neg_of_mem_heegnerDiscriminants (by simp),
    card_primitiveReducedForms_eq_one_of_mem_heegnerDiscriminants (by simp), by simp⟩

/-- **Baker–Heegner–Stark witness at `Δ = 163` (under standard Lean axioms)**: `-163` is a
fundamental discriminant, `#(primitiveReducedForms 163) = 1`, and `163 ∈ heegnerDiscriminants`. -/
theorem baker_heegner_stark_witness_one_sixty_three :
    Int.IsFundamentalDiscr (-(163 : ℕ) : ℤ) ∧
      #(primitiveReducedForms 163) = 1 ∧ 163 ∈ heegnerDiscriminants :=
  ⟨isFundamentalDiscr_neg_of_mem_heegnerDiscriminants (by simp),
    card_primitiveReducedForms_eq_one_of_mem_heegnerDiscriminants (by simp), by simp⟩

/-- **Small-discriminant completeness (`Δ < 51`, under standard Lean axioms)**: every fundamental
discriminant `-Δ` with `Δ < 51` and `#(primitiveReducedForms Δ) = 1` lies in
`heegnerDiscriminants`. -/
theorem mem_heegnerDiscriminants_of_lt_fifty_one {Δ : ℕ}
    (hfund : Int.IsFundamentalDiscr (-(Δ : ℤ))) (h51 : Δ < 51)
    (h1 : #(primitiveReducedForms Δ) = 1) : Δ ∈ heegnerDiscriminants := by
  have : NeZero Δ := ⟨by have := hfund.ne_zero; omega⟩
  have hord : Δ ∈ heegnerOrderDiscriminants :=
    (card_primitiveReducedForms_eq_one_iff_of_lt_fifty_one h51).mp h1
  exact (isFundamentalDiscr_neg_iff_of_mem_heegnerOrderDiscriminants hord).mp hfund

private lemma goldfeld_gross_zagier_of_card_eq_one_of_le {Δ : ℕ} (hΔ : 1 ≤ Δ) (hle : Δ ≤ 163)
    (h1 : #(primitiveReducedForms Δ) = 1) :
    (1 / 7000 : ℝ) * Real.log (Δ : ℝ) * oesterleProduct Δ <
      (#(primitiveReducedForms Δ) : ℝ) := by
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hlog_le : Real.log (Δ : ℝ) ≤ (Δ : ℝ) - 1 := Real.log_le_sub_one_of_pos hΔ_pos
  have hΔ_le : (Δ : ℝ) ≤ 163 := by exact_mod_cast hle
  have hoes := oesterleProduct_le_one Δ
  rw [h1, Nat.cast_one]
  calc (1 / 7000 : ℝ) * Real.log (Δ : ℝ) * oesterleProduct Δ
      ≤ (1 / 7000 : ℝ) * Real.log (Δ : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hoes
          (mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hΔ)))
    _ < 1 := by linarith

/-- **Goldfeld–Gross–Zagier witness at `Δ = 3` (under standard Lean axioms)**:
explicit verification of `(1 / 7000) · log 3 · oesterleProduct 3 < #(primitiveReducedForms 3)`. -/
theorem goldfeld_gross_zagier_witness_three :
    (1 / 7000 : ℝ) * Real.log ((3 : ℕ) : ℝ) * oesterleProduct 3 <
      (#(primitiveReducedForms 3) : ℝ) :=
  goldfeld_gross_zagier_of_card_eq_one_of_le (by decide) (by decide)
    baker_heegner_stark_witness_three.2.1

/-- **Goldfeld–Gross–Zagier witness at `Δ = 4` (under standard Lean axioms)**:
explicit verification of `(1 / 7000) · log 4 · oesterleProduct 4 < #(primitiveReducedForms 4)`. -/
theorem goldfeld_gross_zagier_witness_four :
    (1 / 7000 : ℝ) * Real.log ((4 : ℕ) : ℝ) * oesterleProduct 4 <
      (#(primitiveReducedForms 4) : ℝ) :=
  goldfeld_gross_zagier_of_card_eq_one_of_le (by decide) (by decide)
    baker_heegner_stark_witness_four.2.1

/-- **Goldfeld–Gross–Zagier witness at `Δ = 7` (under standard Lean axioms)**:
explicit verification of `(1 / 7000) · log 7 · oesterleProduct 7 < #(primitiveReducedForms 7)`. -/
theorem goldfeld_gross_zagier_witness_seven :
    (1 / 7000 : ℝ) * Real.log ((7 : ℕ) : ℝ) * oesterleProduct 7 <
      (#(primitiveReducedForms 7) : ℝ) :=
  goldfeld_gross_zagier_of_card_eq_one_of_le (by decide) (by decide)
    (card_primitiveReducedForms_eq_one_of_mem_heegnerDiscriminants (by simp))

/-- **Hypothesis-sharpness counterexample for Baker–Heegner–Stark (`Δ = 12`)**: `-12` is a
quadratic discriminant with `#(primitiveReducedForms 12) = 1`, yet `12 ∉ heegnerDiscriminants`
(and `-12` is not fundamental), showing that `Int.IsFundamentalDiscr (-Δ)` cannot be weakened to
`Int.IsQuadraticDiscr (-Δ)` in the nine-element Heegner classification. -/
theorem sharpness_baker_heegner_stark_twelve :
    Int.IsQuadraticDiscr (-(12 : ℕ) : ℤ) ∧
      ¬ Int.IsFundamentalDiscr (-(12 : ℕ) : ℤ) ∧
      #(primitiveReducedForms 12) = 1 ∧
      12 ∉ heegnerDiscriminants :=
  ⟨Or.inl rfl,
    not_isFundamentalDiscr_neg_of_mem_nonFundamentalOrderDiscriminants (by simp),
    card_primitiveReducedForms_eq_one_of_mem_heegnerOrderDiscriminants (by simp),
    by simp [mem_heegnerDiscriminants]⟩

/-- **Non-class-number-one fundamental witness (`Δ = 20`)**: `-20` is a fundamental discriminant
outside `heegnerDiscriminants` with `2 ≤ #(primitiveReducedForms 20)`. -/
theorem sharpness_baker_heegner_stark_twenty :
    Int.IsFundamentalDiscr (-(20 : ℕ) : ℤ) ∧
      20 ∉ heegnerDiscriminants ∧
      2 ≤ #(primitiveReducedForms 20) := by
  refine ⟨?_, by simp [mem_heegnerDiscriminants], by rw [card_primitiveReducedForms_twenty]⟩
  rw [show (-(20 : ℕ) : ℤ) = 4 * (-5) by norm_num, Int.isFundamentalDiscr_four_mul]
  exact ⟨(Int.prime_iff_natAbs_prime.mpr (by simpa using Nat.prime_five)).squarefree, Or.inr rfl⟩

/-- **Hypothesis-sharpness counterexample for Goldfeld–Gross–Zagier (`Δ = 0`)**: `-0` is a
quadratic discriminant (`0 % 4 = 0`), yet `#(primitiveReducedForms 0) = 0` and
`(1 / 7000) · log 0 · oesterleProduct 0 = 0` is not strictly less than `0`, showing that
`Int.IsFundamentalDiscr (-Δ)` cannot be weakened to `Int.IsQuadraticDiscr (-Δ)`. -/
theorem sharpness_goldfeld_gross_zagier_zero :
    Int.IsQuadraticDiscr (-(0 : ℕ) : ℤ) ∧
      ¬ Int.IsFundamentalDiscr (-(0 : ℕ) : ℤ) ∧
      #(primitiveReducedForms 0) = 0 ∧
      ¬ ((1 / 7000 : ℝ) * Real.log ((0 : ℕ) : ℝ) * oesterleProduct 0 <
        (#(primitiveReducedForms 0) : ℝ)) := by
  have h0 : #(primitiveReducedForms 0) = 0 := by decide +kernel
  refine ⟨Or.inl rfl, fun h ↦ h.ne_zero rfl, h0, ?_⟩
  rw [h0]
  simp

end StandardAxiomsFoundations

/-! ### Part 2: Published-Pillar Megatheorem -/

section Megatheorems

/-- **Effective imaginary quadratic class-number bounds**:
1. **Baker–Heegner–Stark class-number-one theorem** (K. Heegner, *Diophantische Analysis und
   Modulfunktionen*, Math. Z. **56** (1952), 227–253, `doi:10.1007/BF01174749`, with the modular
   argument completed by H. M. Stark, *On the "gap" in a theorem of Heegner*, J. Number Theory
   **1** (1969), no. 1, 16–27, `doi:10.1016/0022-314X(69)90023-7`; A. Baker, *Linear forms in the
   logarithms of algebraic numbers*, Mathematika **13** (1966), no. 2, 204–216,
   `doi:10.1112/S0025579300003971`; H. M. Stark, *A complete determination of the complex quadratic
   fields of class-number one*, Michigan Math. J. **14** (1967), no. 1, 1–27, Theorem 1,
   `doi:10.1307/mmj/1028999653`): every negative fundamental discriminant `-Δ` with
   `#(TauCeti.primitiveReducedForms Δ) = 1` lies in `TauCeti.heegnerDiscriminants`.
2. **Goldfeld–Gross–Zagier–Oesterlé effective lower bound** (D. M. Goldfeld, *The class number of
   quadratic fields and the conjectures of Birch and Swinnerton-Dyer*, Ann. Scuola Norm. Sup. Pisa
   Cl. Sci. (4) **3** (1976), no. 4, 623–663, MR0450233; survey D. Goldfeld, *Gauss' class number
   problem for imaginary quadratic fields*, Bull. Amer. Math. Soc. (N.S.) **13** (1985), no. 1,
   23–37, `doi:10.1090/S0273-0979-1985-15352-2`; B. H. Gross and D. B. Zagier, *Heegner points and
   derivatives of L-series*, Invent. Math. **84** (1986), no. 2, 225–320,
   `doi:10.1007/BF01388809`; J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*,
   Séminaire Bourbaki, Vol. 1983/84, Exp. No. 631, Astérisque **121–122** (1985), 309–323,
   MR0768967, explicit constant `1 / 7000`): for every negative fundamental discriminant `-Δ`,
   `(1 / 7000) · log Δ · oesterleProduct Δ < #(primitiveReducedForms Δ)`. -/
public megatheorem effective_imagQuad_classNumber_bounds :
  (∀ {Δ : ℕ}, Int.IsFundamentalDiscr (-(Δ : ℤ)) →
    #(TauCeti.primitiveReducedForms Δ) = 1 → Δ ∈ TauCeti.heegnerDiscriminants) ∧
  (∀ {Δ : ℕ}, Int.IsFundamentalDiscr (-(Δ : ℤ)) →
    (1 / 7000 : ℝ) * Real.log (Δ : ℝ) * oesterleProduct Δ <
      (#(TauCeti.primitiveReducedForms Δ) : ℝ))

end Megatheorems

/-! ### Part 3: Bundled Class-Number-Bounds Corollaries -/

section BundledCorollaries

private lemma bakerHeegnerStark_order_iff_aux
    (hBHS : ∀ {Δ : ℕ}, Int.IsFundamentalDiscr (-(Δ : ℤ)) →
      #(primitiveReducedForms Δ) = 1 → Δ ∈ heegnerDiscriminants) {Δ : ℕ} :
    #(primitiveReducedForms Δ) = 1 ↔ Δ ∈ heegnerOrderDiscriminants := by
  refine ⟨fun h1 ↦ ?_, card_primitiveReducedForms_eq_one_of_mem_heegnerOrderDiscriminants⟩
  have hΔ0 : Δ ≠ 0 := by
    rintro rfl
    have h0 : #(primitiveReducedForms 0) = 0 := sharpness_goldfeld_gross_zagier_zero.2.2.1
    omega
  have hquad : Int.IsQuadraticDiscr (-(Δ : ℤ)) := by
    by_contra hnot
    have h12 : Δ % 4 = 1 ∨ Δ % 4 = 2 := by rw [Int.isQuadraticDiscr_iff] at hnot; omega
    have hempty : primitiveReducedForms Δ = ∅ :=
      Finset.subset_empty.mp ((primitiveReducedForms_subset_reducedForms Δ).trans
        (reducedForms_eq_empty_of_mod_four_eq_one_or_two h12).subset)
    rw [hempty, Finset.card_empty] at h1; omega
  obtain ⟨n, f, hfund, hf_pos, hΔ_eq⟩ :=
    exists_neg_fundamental_sq_mul (Nat.pos_of_ne_zero hΔ0) hquad
  have hn_pos : 0 < n := by have := hfund.ne_zero; omega
  have : NeZero n := ⟨hn_pos.ne'⟩; have : NeZero f := ⟨hf_pos.ne'⟩
  let D : ℤ := -(n : ℤ); have hD_fund : D.IsFundamentalDiscr := hfund
  have : Fact (¬ IsSquare D) := TauCeti.instFactNotIsSquareNegNatCast n
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hdiscr : NumberField.discr K = -(n : ℤ) := by
    rw [QuadraticOrder.discr_quadraticAlgebra_eq_fundamentalDiscrPart D
      hD_fund.emod_four_eq_zero_or_one, hD_fund.fundamentalDiscrPart_eq]
  have hDeq : (f : ℤ) ^ 2 * NumberField.discr K = -(Δ : ℤ) := by
    rw [hdiscr, hΔ_eq]; push_cast; ring
  have hpic : Nat.card (GlobalNumberFields.Pic (GlobalNumberFields.intAddMulOrder K f)) = 1 := by
    rw [BinaryQuadraticForm.card_pic_intAddMulOrder_eq_card_primitiveReducedForms hK hDeq, h1]
  have himp : NumberField.classNumber K = 1 → n ∈ heegnerDiscriminants := fun hcl ↦ by
    rw [BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms_of_discr_eq hK hdiscr] at hcl
    exact hBHS hfund hcl
  rw [hΔ_eq]
  open GlobalNumberFields in
  exact (NumberFieldOrder.card_pic_intAddMulOrder_eq_one_iff_of_classNumber_eq_one_imp
    hK hdiscr himp f).mp hpic

private lemma siegel_order_bound_of_brauerSiegel_aux {ε δ D₀ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hD₀ : 1 < D₀)
    (hBS : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
      D₀ ≤ ((NumberField.discr K).natAbs : ℝ) →
      (Module.finrank ℚ K : ℝ) / Real.log ((NumberField.discr K).natAbs : ℝ) ≤ δ →
      |NumberField.brauerSiegelRatio K - 1| ≤ 2 * ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Δ : ℕ}, 0 < Δ → Int.IsQuadraticDiscr (-(Δ : ℤ)) →
      c * (Δ : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (#(primitiveReducedForms Δ) : ℝ) := by
  let M : ℝ := max D₀ (Real.exp (2 / δ))
  have hM_gt_one : (1 : ℝ) < M := hD₀.trans_le (le_max_left _ _)
  have hM_pos : (0 : ℝ) < M := zero_lt_one.trans hM_gt_one
  let c_fund : ℝ := min 1 (M ^ (-((1 : ℝ) / 2 - ε)))
  have hfund_bound : ∀ {n : ℕ}, Int.IsFundamentalDiscr (-(n : ℤ)) →
      c_fund * (n : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (#(primitiveReducedForms n) : ℝ) := by
    intro n hfund
    have hn_pos : 0 < n := by have := hfund.ne_zero; omega
    have : NeZero n := ⟨hn_pos.ne'⟩
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    have hn_Rpos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn_ge1
    have h1_le_h : (1 : ℝ) ≤ (#(primitiveReducedForms n) : ℝ) :=
      Nat.one_le_cast.mpr (one_le_card_primitiveReducedForms hfund.emod_four_eq_zero_or_one)
    by_cases hlarge : M ≤ (n : ℝ)
    · let D : ℤ := -(n : ℤ); have hD_fund : D.IsFundamentalDiscr := hfund
      have : Fact (¬ IsSquare D) := TauCeti.instFactNotIsSquareNegNatCast n
      let K := QuadraticAlgebra ℚ (D : ℚ) 0
      have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _
      have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
      have hD_neg : (D : ℚ) < 0 := by exact_mod_cast (by omega : D < 0)
      have : NumberField.IsTotallyComplex K := QuadraticAlgebra.isTotallyComplex_iff.mpr hD_neg
      have hdiscr : NumberField.discr K = -(n : ℤ) := by
        rw [QuadraticOrder.discr_quadraticAlgebra_eq_fundamentalDiscrPart D
          hD_fund.emod_four_eq_zero_or_one, hD_fund.fundamentalDiscrPart_eq]
      have hnatAbs : (NumberField.discr K).natAbs = n := by
        rw [hdiscr, Int.natAbs_neg, Int.natAbs_natCast]
      have hD_ge_D₀ : D₀ ≤ ((NumberField.discr K).natAbs : ℝ) :=
        hnatAbs ▸ (le_max_left _ _).trans hlarge
      have hD_ge_exp : Real.exp (2 / δ) ≤ ((NumberField.discr K).natAbs : ℝ) :=
        hnatAbs ▸ (le_max_right _ _).trans hlarge
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (hM_gt_one.trans_le hlarge)
      have hdeg_div : (Module.finrank ℚ K : ℝ) /
          Real.log ((NumberField.discr K).natAbs : ℝ) ≤ δ := by
        rw [hK, Nat.cast_ofNat, hnatAbs, div_le_iff₀ hlogn_pos]
        have hlog_ge : 2 / δ ≤ Real.log (n : ℝ) :=
          (Real.log_exp _).symm.trans_le
            (Real.log_le_log (Real.exp_pos _) (by rwa [hnatAbs] at hD_ge_exp))
        exact (div_le_iff₀ hδ).mp hlog_ge |> fun h ↦ by linarith
      have hge : 1 - 2 * ε ≤ NumberField.brauerSiegelRatio K := by
        linarith [(abs_le.mp (hBS K hD_ge_D₀ hdeg_div)).1]
      have hreg : NumberField.Units.regulator K = 1 :=
        NumberField.Units.regulator_eq_one_of_isTotallyComplex_of_finrank_eq_two K hK
      have hcl : NumberField.classNumber K = #(primitiveReducedForms n) :=
        BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms_of_discr_eq hK hdiscr
      rw [NumberField.brauerSiegelRatio_def, hreg, mul_one, hcl, hnatAbs,
        Real.log_sqrt hn_Rpos.le] at hge
      have hlogh : Real.log (n : ℝ) * ((1 : ℝ) / 2 - ε) ≤
          Real.log (#(primitiveReducedForms n) : ℝ) := by
        have h1 := (le_div_iff₀ (half_pos hlogn_pos)).mp hge; linarith
      have hpow_le : (n : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (#(primitiveReducedForms n) : ℝ) := by
        rw [Real.rpow_def_of_pos hn_Rpos]
        exact (Real.exp_le_exp.mpr hlogh).trans_eq (Real.exp_log (zero_lt_one.trans_le h1_le_h))
      calc c_fund * (n : ℝ) ^ ((1 : ℝ) / 2 - ε)
          ≤ 1 * (n : ℝ) ^ ((1 : ℝ) / 2 - ε) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hn_Rpos.le _)
        _ ≤ (#(primitiveReducedForms n) : ℝ) := by linarith
    · push Not at hlarge
      rcases le_or_gt 0 ((1 : ℝ) / 2 - ε) with hexp | hexp
      · calc c_fund * (n : ℝ) ^ ((1 : ℝ) / 2 - ε)
            ≤ M ^ (-((1 : ℝ) / 2 - ε)) * M ^ ((1 : ℝ) / 2 - ε) :=
              mul_le_mul (min_le_right _ _) (Real.rpow_le_rpow hn_Rpos.le hlarge.le hexp)
                (Real.rpow_nonneg hn_Rpos.le _) (Real.rpow_nonneg hM_pos.le _)
          _ = 1 := by rw [← Real.rpow_add hM_pos, neg_add_cancel, Real.rpow_zero]
          _ ≤ (#(primitiveReducedForms n) : ℝ) := h1_le_h
      · calc c_fund * (n : ℝ) ^ ((1 : ℝ) / 2 - ε)
            ≤ 1 * 1 := mul_le_mul (min_le_left _ _)
                (Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 hexp.le)
                (Real.rpow_nonneg hn_Rpos.le _) zero_le_one
          _ ≤ (#(primitiveReducedForms n) : ℝ) := by linarith
  obtain ⟨c_tot, hc_tot_pos, htot_bound⟩ :=
    exists_pos_mul_rpow_le_totient (ε := 2 * ε) (by positivity)
  refine ⟨(1 / 3 : ℝ) * c_fund * c_tot, by positivity, fun {Δ} hΔ_pos hquad ↦ ?_⟩
  obtain ⟨n, f, hfund, hf_pos, hΔ_nat_eq⟩ := exists_neg_fundamental_sq_mul hΔ_pos hquad
  have hΔ_eq : (-(Δ : ℤ)) = (f : ℤ) ^ 2 * (-(n : ℤ)) := by rw [hΔ_nat_eq]; push_cast; ring
  have hΔ_nat : (Δ : ℝ) = (f : ℝ) ^ (2 : ℕ) * (n : ℝ) := by rw [hΔ_nat_eq]; push_cast; rfl
  have hpic_le : (#(primitiveReducedForms n) : ℝ) * (f.totient : ℝ) ≤
      3 * (#(primitiveReducedForms Δ) : ℝ) := by
    exact_mod_cast card_primitiveReducedForms_mul_totient_le_three_mul hfund hf_pos hΔ_eq
  have hf_Rpos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr hf_pos
  have hn_Rpos : (0 : ℝ) < (n : ℝ) := by
    have := hfund.ne_zero; exact_mod_cast (by omega : 0 < n)
  have hf_rpow : (f : ℝ) ^ (1 - 2 * ε) = ((f : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 2 - ε) := by
    rw [← Real.rpow_natCast (f : ℝ) 2, ← Real.rpow_mul hf_Rpos.le]; congr 1; ring
  have hcomb : (c_fund * c_tot) * (Δ : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤
      (#(primitiveReducedForms n) : ℝ) * (f.totient : ℝ) := by
    rw [hΔ_nat, Real.mul_rpow (by positivity) hn_Rpos.le, ← hf_rpow]
    calc (c_fund * c_tot) * ((f : ℝ) ^ (1 - 2 * ε) * (n : ℝ) ^ ((1 : ℝ) / 2 - ε))
        = (c_fund * (n : ℝ) ^ ((1 : ℝ) / 2 - ε)) * (c_tot * (f : ℝ) ^ (1 - 2 * ε)) := by ring
      _ ≤ (#(primitiveReducedForms n) : ℝ) * (f.totient : ℝ) :=
          mul_le_mul (hfund_bound hfund) (htot_bound hf_pos) (by positivity) (Nat.cast_nonneg _)
  linarith

/-- Bundled `@[megatheorem_corollary]` consequences of `effective_imagQuad_classNumber_bounds`
and `NumberField.brauerSiegel`:
1. Nine-discriminant fundamental class-number-one equivalence.
2. Thirteen-discriminant order class-number-one equivalence.
3. Four-discriminant non-fundamental order class-number-one equivalence.
4. Lower bound `2 ≤ #(primitiveReducedForms Δ)` for quadratic discriminants `-Δ` with `163 < Δ`.
5. Finiteness of `{Δ : ℕ | #(primitiveReducedForms Δ) = 1}`.
6. Exact cardinality `{Δ : ℕ | #(primitiveReducedForms Δ) = 1}.ncard = 13`.
7. Degree-one Hilbert class polynomial equivalence.
8. Imaginary quadratic number-field class-number-one classification for arbitrary `K : Type u`.
9. Siegel's uniform lower bound `c · Δ^(1/2 - ε) ≤ #(primitiveReducedForms Δ)` for all negative
   quadratic orders.
10. Siegel's asymptotic lower bound for all negative quadratic orders.
11. Gauss–Heilbronn finiteness for `#(primitiveReducedForms Δ) ≤ n`.
12. Gauss–Heilbronn finiteness for `#(primitiveReducedForms Δ) = n`.
13. Goldfeld–Gross–Zagier effective prime lower bound `(1 / 7000) · log p < h(-p)` for
    `p ≡ 3 (mod 4)`.
14. Effective exponential upper bound `p < exp(7000 · H)` for primes `p ≡ 3 (mod 4)` with
    `h(-p) ≤ H`. -/
@[megatheorem_corollary]
theorem classNumberBounds_corollaries.{u} :
    (∀ {Δ : ℕ}, Int.IsFundamentalDiscr (-(Δ : ℤ)) →
      (#(primitiveReducedForms Δ) = 1 ↔ Δ ∈ heegnerDiscriminants)) ∧
    (∀ {Δ : ℕ}, #(primitiveReducedForms Δ) = 1 ↔ Δ ∈ heegnerOrderDiscriminants) ∧
    (∀ {Δ : ℕ}, (#(primitiveReducedForms Δ) = 1 ∧ ¬ Int.IsFundamentalDiscr (-(Δ : ℤ))) ↔
      Δ ∈ nonFundamentalOrderDiscriminants) ∧
    (∀ {Δ : ℕ}, 163 < Δ → Int.IsQuadraticDiscr (-(Δ : ℤ)) →
      2 ≤ #(primitiveReducedForms Δ)) ∧
    {Δ : ℕ | #(primitiveReducedForms Δ) = 1}.Finite ∧
    {Δ : ℕ | #(primitiveReducedForms Δ) = 1}.ncard = 13 ∧
    (∀ (Δ : ℕ) [NeZero Δ], (BinaryQuadraticForm.hilbertClassPolynomial Δ).natDegree = 1 ↔
      Δ ∈ heegnerOrderDiscriminants) ∧
    (∀ (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyComplex K],
      Module.finrank ℚ K = 2 →
        (NumberField.classNumber K = 1 ↔
          (NumberField.discr K).natAbs ∈ heegnerDiscriminants)) ∧
    (∀ {ε : ℝ}, 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∀ {Δ : ℕ}, 0 < Δ → Int.IsQuadraticDiscr (-(Δ : ℤ)) →
        c * (Δ : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (#(primitiveReducedForms Δ) : ℝ)) ∧
    (∀ {ε : ℝ}, 0 < ε → ∃ c B : ℝ, 0 < c ∧ 0 < B ∧
      ∀ {Δ : ℕ}, Int.IsQuadraticDiscr (-(Δ : ℤ)) → B ≤ (Δ : ℝ) →
        c * (Δ : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (#(primitiveReducedForms Δ) : ℝ)) ∧
    (∀ n : ℕ, {Δ : ℕ | Int.IsQuadraticDiscr (-(Δ : ℤ)) ∧
      #(primitiveReducedForms Δ) ≤ n}.Finite) ∧
    (∀ n : ℕ, {Δ : ℕ | Int.IsQuadraticDiscr (-(Δ : ℤ)) ∧
      #(primitiveReducedForms Δ) = n}.Finite) ∧
    (∀ {p : ℕ}, p.Prime → p % 4 = 3 →
      (1 / 7000 : ℝ) * Real.log (p : ℝ) < (#(primitiveReducedForms p) : ℝ)) ∧
    (∀ {p H : ℕ}, p.Prime → p % 4 = 3 → #(primitiveReducedForms p) ≤ H →
      (p : ℝ) < Real.exp (7000 * (H : ℝ))) := by
  have h_fund_iff : ∀ {Δ : ℕ}, Int.IsFundamentalDiscr (-(Δ : ℤ)) →
      (#(primitiveReducedForms Δ) = 1 ↔ Δ ∈ heegnerDiscriminants) :=
    fun hfund ↦
      ⟨effective_imagQuad_classNumber_bounds.1 hfund,
        card_primitiveReducedForms_eq_one_of_mem_heegnerDiscriminants⟩
  have h_ord_iff : ∀ {Δ : ℕ}, #(primitiveReducedForms Δ) = 1 ↔ Δ ∈ heegnerOrderDiscriminants :=
    fun {_} ↦ bakerHeegnerStark_order_iff_aux effective_imagQuad_classNumber_bounds.1
  have h_set_eq :
      {Δ : ℕ | #(primitiveReducedForms Δ) = 1} = (heegnerOrderDiscriminants : Set ℕ) :=
    Set.ext fun _ ↦ h_ord_iff
  have h_siegel_unif : ∀ {ε : ℝ}, 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∀ {Δ : ℕ}, 0 < Δ → Int.IsQuadraticDiscr (-(Δ : ℤ)) →
        c * (Δ : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (#(primitiveReducedForms Δ) : ℝ) := fun {ε} hε ↦ by
    obtain ⟨δ, hδ, D₀, hD₀, hBS⟩ := NumberField.brauerSiegel.{0} (ε := 2 * ε) (by positivity)
    exact siegel_order_bound_of_brauerSiegel_aux hε hδ hD₀ hBS
  have h_fin_le : ∀ n : ℕ,
      {Δ : ℕ | Int.IsQuadraticDiscr (-(Δ : ℤ)) ∧ #(primitiveReducedForms Δ) ≤ n}.Finite := by
    intro n
    obtain ⟨c, hc, hbound⟩ := h_siegel_unif (ε := (1 : ℝ) / 4) (by norm_num)
    let B : ℕ := Nat.ceil (((n : ℝ) / c) ^ (4 : ℕ))
    refine (Set.finite_Iic B).subset fun Δ ⟨hquad, hle⟩ ↦ ?_
    change Δ ≤ B
    rcases eq_or_ne Δ 0 with rfl | hΔ0
    · exact Nat.zero_le B
    · have hb := hbound (Nat.pos_of_ne_zero hΔ0) hquad
      rw [show (1 : ℝ) / 2 - 1 / 4 = 1 / 4 by norm_num] at hb
      have hleR : (#(primitiveReducedForms Δ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
      have hle_div : (Δ : ℝ) ^ ((1 : ℝ) / 4) ≤ (n : ℝ) / c :=
        (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact hb.trans hleR)
      have hpow4 := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg Δ) _) hle_div 4
      have hrpow4 : ((Δ : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = (Δ : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg Δ)]; norm_num
      rw [hrpow4] at hpow4; exact Nat.cast_le.mp (hpow4.trans (Nat.le_ceil _))
  have h_ggz_prime : ∀ {p : ℕ}, p.Prime → p % 4 = 3 →
      (1 / 7000 : ℝ) * Real.log (p : ℝ) < (#(primitiveReducedForms p) : ℝ) := fun {p} hp hp4 ↦ by
    have hfund : Int.IsFundamentalDiscr (-(p : ℤ)) := by
      rw [Int.isFundamentalDiscr_iff_squarefree]
      refine Or.inl ⟨by omega, (Int.prime_iff_natAbs_prime.mpr
        (by rw [Int.natAbs_neg, Int.natAbs_natCast]; exact hp)).squarefree⟩
    have h := effective_imagQuad_classNumber_bounds.2 hfund
    rwa [oesterleProduct_prime hp, mul_one] at h
  refine ⟨h_fund_iff, h_ord_iff, ?_, ?_, h_set_eq ▸ heegnerOrderDiscriminants.finite_toSet, ?_,
    ?_, ?_, h_siegel_unif, ?_, h_fin_le,
    fun n ↦ (h_fin_le n).subset fun _ ⟨hq, heq⟩ ↦ ⟨hq, heq.le⟩, h_ggz_prime, ?_⟩
  · intro Δ
    refine ⟨fun ⟨h1, hnf⟩ ↦ ?_, fun hnon ↦ ?_⟩
    · have hord := h_ord_iff.mp h1
      rw [← heegnerOrderDiscriminants_sdiff_heegnerDiscriminants, Finset.mem_sdiff]
      exact ⟨hord, fun hh ↦
        hnf ((isFundamentalDiscr_neg_iff_of_mem_heegnerOrderDiscriminants hord).mpr hh)⟩
    · have hord : Δ ∈ heegnerOrderDiscriminants := by
        rw [← heegnerDiscriminants_union_nonFundamentalOrderDiscriminants, Finset.mem_union]
        exact Or.inr hnon
      exact ⟨card_primitiveReducedForms_eq_one_of_mem_heegnerOrderDiscriminants hord,
        not_isFundamentalDiscr_neg_of_mem_nonFundamentalOrderDiscriminants hnon⟩
  · intro Δ h163 hquad
    have : NeZero Δ := ⟨by omega⟩
    have h1 := one_le_card_primitiveReducedForms hquad
    have hne1 : #(primitiveReducedForms Δ) ≠ 1 := fun h ↦ by
      have hmem := h_ord_iff.mp h; rw [mem_heegnerOrderDiscriminants] at hmem; omega
    omega
  · rw [h_set_eq, Set.ncard_coe_finset, card_heegnerOrderDiscriminants]
  · intro Δ _; rw [BinaryQuadraticForm.natDegree_hilbertClassPolynomial, h_ord_iff]
  · intro K _ _ _ hK
    have hcmplx := NumberField.InfinitePlace.nrComplexPlaces_eq_one_of_finrank_eq_two hK
    have hnotpos : ¬ 0 < NumberField.discr K := by
      rw [← NumberField.InfinitePlace.even_nrComplexPlaces_iff_zero_lt_discr, hcmplx]; decide
    have hneg : NumberField.discr K < 0 :=
      lt_of_le_of_ne (not_lt.mp hnotpos) (NumberField.discr_ne_zero K)
    have hdiscr : NumberField.discr K = -((NumberField.discr K).natAbs : ℤ) := by
      have := Int.abs_eq_natAbs (NumberField.discr K)
      have habs : |NumberField.discr K| = -NumberField.discr K := abs_of_neg hneg; omega
    have hfund : Int.IsFundamentalDiscr (-((NumberField.discr K).natAbs : ℤ)) :=
      hdiscr ▸ @NumberField.QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩
    rw [BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms_of_discr_eq hK hdiscr,
      h_fund_iff hfund]
  · intro ε hε; obtain ⟨c, hc, hbound⟩ := h_siegel_unif hε
    exact ⟨c, 1, hc, one_pos, fun {Δ} hquad h1 ↦
      hbound (by exact_mod_cast (zero_lt_one.trans_le h1)) hquad⟩
  · intro p H hp hp4 hH
    have h := h_ggz_prime hp hp4
    have hHR : (#(primitiveReducedForms p) : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have hexp := Real.exp_lt_exp.mpr (by linarith : Real.log (p : ℝ) < 7000 * (H : ℝ))
    rwa [Real.exp_log (Nat.cast_pos.mpr hp.pos)] at hexp

end BundledCorollaries

end PaperLib.NumberTheory.ClassGroup
