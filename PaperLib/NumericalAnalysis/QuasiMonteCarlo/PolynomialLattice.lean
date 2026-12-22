module

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.Walsh
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.OfFn

import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.PrimitiveElement

/-!
# Interlaced Polynomial Lattice Point Sets and Dual-Lattice Walsh Orthogonality

This module formalizes polynomial lattice point sets over `Polynomial (ZMod b)` (for prime `b`),
the truncated formal Laurent valuation `v_m`, base-`b` digit interlacing `𝒟_α` of order `α`, and
the exact Walsh character orthogonality of polynomial lattices and interlaced polynomial lattices.

## Main declarations

- `QMC.polyLatticeGenSet`: finite set `𝒢_{b, m}` of nonzero polynomials in `(ZMod b)[X]` of degree
  strictly less than `m`, with cardinality `b ^ m - 1`.
- `QMC.exists_irreducible_zmod_natDegree`: existence of a monic irreducible polynomial of any
  degree `m ≥ 1` over `ZMod b`.
- `QMC.natToPoly`: base-`b` truncation map `tr_m : ℕ → (ZMod b)[X]` sending `n` to
  `∑_{r = 0}^{m - 1} digit b n r * X ^ r`.
- `QMC.laurentCoeff`, `QMC.laurentToReal`, `QMC.polyLatticePoint`: formal Laurent coefficients of
  `A(X) / P(X)`, the valuation `v_m`, and polynomial lattice points `y_n ∈ [0, 1)^s`.
- `QMC.digitInterlace`, `QMC.digitInterlaceMulti`, `QMC.deinterlaceNat`: base-`b` digit interlacing
  `𝒟_α` and frequency deinterlacing, with exact Walsh factorization
  `QMC.walsh_digitInterlace_of_digits_zero`.
- `QMC.interlacedPolyLatticePoint`, `QMC.interlacedQMC`, `QMC.inInterlacedDualLattice`: interlaced
  polynomial lattice point sets, QMC quadrature functional, and dual lattice membership predicate.
- `QMC.sum_walshMulti_polyLatticePoint`, `QMC.sum_walshMulti_interlacedPolyLatticePoint`: exact
  dual-lattice Walsh character orthogonality.

## References

* Fabian Rohner, Christoph Schwab, *Higher-Order QMC $hp$-FEM UQ for Singular Perturbation:
  Reaction-Diffusion with Gevrey-Parametric Reaction Coefficient*, arXiv:2610.39738 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators ENNReal Polynomial
open MeasureTheory Set Polynomial

namespace QMC

/-! ### Polynomial lattice point sets over `(ZMod b)[X]` -/

/-- The polynomial lattice generating set `𝒢_{b, m} = {q ∈ (ZMod b)[X] \ {0} : deg q < m}`. -/
noncomputable def polyLatticeGenSet (b m : ℕ) [NeZero b] : Finset (ZMod b)[X] :=
  ((Finset.univ : Finset (Fin m → ZMod b)).image (Polynomial.ofFn m)).erase 0

lemma polyLatticeGenSet_def (b m : ℕ) [NeZero b] :
    polyLatticeGenSet b m =
      ((Finset.univ : Finset (Fin m → ZMod b)).image (Polynomial.ofFn m)).erase 0 := rfl

@[simp, grind =]
lemma mem_polyLatticeGenSet {b m : ℕ} [NeZero b] (hm : 1 ≤ m) {q : (ZMod b)[X]} :
    q ∈ polyLatticeGenSet b m ↔ q ≠ 0 ∧ q.natDegree < m := by
  rw [polyLatticeGenSet_def, Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨hq0, v, _, rfl⟩
    exact ⟨hq0, Polynomial.ofFn_natDegree_lt hm v⟩
  · rintro ⟨hq0, hdeg⟩
    exact ⟨hq0, Polynomial.toFn m q, Finset.mem_univ _,
      Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt hdeg⟩

lemma card_polyLatticeGenSet (b m : ℕ) [NeZero b] :
    (polyLatticeGenSet b m).card = b ^ m - 1 := by
  rw [polyLatticeGenSet_def]
  have h0 : (0 : (ZMod b)[X]) ∈
      (Finset.univ : Finset (Fin m → ZMod b)).image (Polynomial.ofFn m) :=
    Finset.mem_image.2 ⟨0, Finset.mem_univ _, Polynomial.ofFn_zero m⟩
  rw [Finset.card_erase_of_mem h0, Finset.card_image_of_injective _ (Polynomial.injective_ofFn m),
    Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

lemma polyLatticeGenSet_nonempty {b m : ℕ} [NeZero b] (hb : 1 < b) (hm : 1 ≤ m) :
    (polyLatticeGenSet b m).Nonempty := by
  rw [← Finset.ne_empty_iff_nonempty]
  intro hemp
  have hcard := card_polyLatticeGenSet b m
  rw [hemp, Finset.card_empty] at hcard
  have hlt : 1 < b ^ m := Nat.one_lt_pow (by omega) hb
  omega

/-- Existence of a monic irreducible polynomial `P ∈ (ZMod b)[X]` of any degree `m ≥ 1`. -/
theorem exists_irreducible_zmod_natDegree (b m : ℕ) [Fact b.Prime] (hm : 1 ≤ m) :
    ∃ P : (ZMod b)[X], P.Monic ∧ Irreducible P ∧ P.natDegree = m := by
  have : NeZero m := ⟨by omega⟩
  let E := FiniteField.Extension (ZMod b) b m
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (ZMod b) E
  have hint : IsIntegral (ZMod b) α := Algebra.IsIntegral.isIntegral α
  refine ⟨minpoly (ZMod b) α, minpoly.monic hint, minpoly.irreducible hint, ?_⟩
  have hdeg := (Field.primitive_element_iff_minpoly_natDegree_eq (ZMod b) α).1 hα
  have hfin := FiniteField.finrank_extension (ZMod b) b m
  have halg : (FiniteField.instAlgebraExtension (ZMod b) b m : Algebra (ZMod b) E) =
      FiniteField.instAlgebraZModExtension (ZMod b) b m := by
    apply Algebra.algebra_ext
    intro r
    exact RingHom.congr_fun (Subsingleton.elim _ _) r
  rw [halg] at hfin
  exact hdeg.trans hfin

/-- Base-`b` polynomial truncation `tr_m(n) = ∑_{r = 0}^{m - 1} (digit b n r : ZMod b) * X ^ r`. -/
noncomputable def natToPoly (b m n : ℕ) : (ZMod b)[X] :=
  ∑ r ∈ Finset.range m, Polynomial.monomial r (digit b n r : ZMod b)

lemma natToPoly_def (b m n : ℕ) :
    natToPoly b m n = ∑ r ∈ Finset.range m, Polynomial.monomial r (digit b n r : ZMod b) := rfl

@[simp, grind =]
lemma natToPoly_zero (b m : ℕ) : natToPoly b m 0 = 0 := by
  simp [natToPoly]

lemma coeff_natToPoly (b m n r : ℕ) :
    (natToPoly b m n).coeff r = if r < m then (digit b n r : ZMod b) else 0 := by
  simp [natToPoly_def, Finsupp.single_apply]

lemma natDegree_natToPoly_lt {b m n : ℕ} (hm : 1 ≤ m) : (natToPoly b m n).natDegree < m := by
  rw [Nat.lt_iff_le_pred hm, Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_natToPoly, ite_eq_right_iff.2 fun h ↦ by omega]

lemma natToPoly_eq_zero_iff {b m n : ℕ} (hb : 1 < b) :
    natToPoly b m n = 0 ↔ b ^ m ∣ n := by
  have hbpos : 0 < b := by omega
  have : NeZero b := ⟨by omega⟩
  constructor
  · intro h
    have hdig : ∀ r < m, digit b n r = 0 := by
      intro r hr
      have hc : (natToPoly b m n).coeff r = 0 := by rw [h]; simp
      rw [coeff_natToPoly, ite_eq_left_iff.2 (fun hn ↦ absurd hr hn)] at hc
      have hval : ((digit b n r : ZMod b)).val = 0 := by rw [hc]; simp
      rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (digit_lt hbpos n r)] at hval
    have hmod : n % b ^ m = 0 := by
      refine nat_eq_of_digit_eq hb fun j ↦ ?_
      rw [digit_zero]
      by_cases hj : j < m
      · have hdiv := Nat.div_add_mod n (b ^ m)
        have hdm := digit_mul_pow_add (b := b) (q := n / b ^ m) (r := n % b ^ m) (m := m) (j := j)
          (Nat.mod_lt n (by positivity))
        rw [mul_comm, hdiv] at hdm
        rw [← hdig j hj, hdm, ite_eq_left_iff.2 (fun hn ↦ absurd hj hn)]
      · exact digit_eq_zero_of_lt
          ((Nat.mod_lt n (by positivity)).trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
    exact Nat.dvd_of_mod_eq_zero hmod
  · rintro ⟨q, rfl⟩
    ext r
    rw [coeff_natToPoly, Polynomial.coeff_zero]
    split_ifs with hr
    · have hd : digit b (b ^ m * q) r = 0 := by
        rw [mul_comm, digit_mul_pow hbpos, ite_eq_left_iff.2 (fun hn ↦ absurd hr hn)]
      simp [hd]
    · rfl

/-! ### Formal Laurent expansion of `A(X) / P(X)` and valuation `v_m` -/

/-- The `ℓ`-th negative-power formal Laurent coefficient `t_ℓ` (`ℓ ≥ 1`) in
`A(X) / P(X) = Q(X) + ∑_{ℓ = 1}^∞ t_ℓ X^{-ℓ}`, computed as `((A * X ^ ℓ) / P).coeff 0`. -/
noncomputable def laurentCoeff {b : ℕ} [Fact b.Prime] (P A : (ZMod b)[X]) (ℓ : ℕ) : ZMod b :=
  ((A * X ^ ℓ) / P).coeff 0

lemma laurentCoeff_def {b : ℕ} [Fact b.Prime] (P A : (ZMod b)[X]) (ℓ : ℕ) :
    laurentCoeff P A ℓ = ((A * X ^ ℓ) / P).coeff 0 := rfl

@[simp, grind =]
lemma laurentCoeff_zero_right {b : ℕ} [Fact b.Prime] (P : (ZMod b)[X]) (ℓ : ℕ) :
    laurentCoeff P 0 ℓ = 0 := by
  simp [laurentCoeff]

lemma laurentCoeff_add {b : ℕ} [Fact b.Prime] (P A B : (ZMod b)[X]) (ℓ : ℕ) :
    laurentCoeff P (A + B) ℓ = laurentCoeff P A ℓ + laurentCoeff P B ℓ := by
  simp only [laurentCoeff_def, add_mul, Polynomial.div_def, Polynomial.add_divByMonic,
    mul_add, Polynomial.coeff_add]

lemma laurentCoeff_sum {b : ℕ} [Fact b.Prime] (P : (ZMod b)[X])
    {ι : Type*} (s : Finset ι) (f : ι → (ZMod b)[X]) (ℓ : ℕ) :
    laurentCoeff P (∑ i ∈ s, f i) ℓ = ∑ i ∈ s, laurentCoeff P (f i) ℓ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [laurentCoeff_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, laurentCoeff_add, ih, Finset.sum_insert ha]

lemma laurentCoeff_smul {b : ℕ} [Fact b.Prime] (P : (ZMod b)[X]) (c : ZMod b)
    (A : (ZMod b)[X]) (ℓ : ℕ) :
    laurentCoeff P (C c * A) ℓ = c * laurentCoeff P A ℓ := by
  by_cases hP : P = 0
  · subst hP; simp [laurentCoeff]
  · have hdiv : (C c * A * X ^ ℓ) / P = C c * ((A * X ^ ℓ) / P) := by
      have h1 := EuclideanDomain.div_add_mod (A * X ^ ℓ) P
      by_cases hc : c = 0
      · subst hc; simp
      · have hdeg : (C c * ((A * X ^ ℓ) % P)).degree < P.degree := by
          calc (C c * ((A * X ^ ℓ) % P)).degree
              ≤ (C c).degree + ((A * X ^ ℓ) % P).degree := degree_mul_le _ _
            _ ≤ 0 + ((A * X ^ ℓ) % P).degree := by gcongr; exact degree_C_le
            _ = ((A * X ^ ℓ) % P).degree := zero_add _
            _ < P.degree := EuclideanDomain.mod_lt _ hP
        have heq : C c * A * X ^ ℓ = P * (C c * ((A * X ^ ℓ) / P)) + C c * ((A * X ^ ℓ) % P) := by
          calc C c * A * X ^ ℓ = C c * (A * X ^ ℓ) := by ring
            _ = C c * (P * ((A * X ^ ℓ) / P) + (A * X ^ ℓ) % P) :=
                congrArg (C c * ·) h1.symm
            _ = P * (C c * ((A * X ^ ℓ) / P)) + C c * ((A * X ^ ℓ) % P) := by ring
        have h2 := EuclideanDomain.div_add_mod (C c * A * X ^ ℓ) P
        have hdiff : P * ((C c * A * X ^ ℓ) / P - C c * ((A * X ^ ℓ) / P)) =
            C c * ((A * X ^ ℓ) % P) - (C c * A * X ^ ℓ) % P := by
          linear_combination heq + h2
        by_contra hne
        have hle := degree_le_mul_left P (sub_ne_zero.2 hne)
        rw [hdiff] at hle
        have hlt : (C c * ((A * X ^ ℓ) % P) - (C c * A * X ^ ℓ) % P).degree < P.degree :=
          lt_of_le_of_lt (degree_sub_le _ _)
            (max_lt hdeg (EuclideanDomain.mod_lt (C c * A * X ^ ℓ) hP))
        exact not_lt_of_ge hle hlt
    rw [laurentCoeff_def, laurentCoeff_def, hdiv, coeff_C_mul]

/-- Shift property of Laurent coefficients: multiplying `A` by `X ^ r` shifts negative-power
coefficients by `r` (`laurentCoeff P (A * X ^ r) ℓ = laurentCoeff P A (ℓ + r)`). -/
lemma laurentCoeff_mul_X_pow {b : ℕ} [Fact b.Prime] (P A : (ZMod b)[X]) (r ℓ : ℕ) :
    laurentCoeff P (A * X ^ r) ℓ = laurentCoeff P A (ℓ + r) := by
  simp only [laurentCoeff_def]
  rw [mul_assoc, ← pow_add, add_comm r ℓ]

/-- Exact polynomial quotient reconstruction: for `P ≠ 0` and `j < m`, the `j`-th coefficient of
`(A * X ^ m) / P` equals `laurentCoeff P A (m - j)`. -/
lemma coeff_mul_X_pow_div {b : ℕ} [Fact b.Prime] {P : (ZMod b)[X]} (hP : P ≠ 0)
    (A : (ZMod b)[X]) {m j : ℕ} (hjm : j < m) :
    ((A * X ^ m) / P).coeff j = laurentCoeff P A (m - j) := by
  have hsplit : m = (m - j) + j := by omega
  let Q₁ := (A * X ^ (m - j)) / P
  let R₁ := (A * X ^ (m - j)) % P
  have h1 : P * Q₁ + R₁ = A * X ^ (m - j) := EuclideanDomain.div_add_mod (A * X ^ (m - j)) P
  have hR1_deg : R₁.degree < P.degree := EuclideanDomain.mod_lt _ hP
  let Q₂ := (R₁ * X ^ j) / P
  let R₂ := (R₁ * X ^ j) % P
  have h2 : P * Q₂ + R₂ = R₁ * X ^ j := EuclideanDomain.div_add_mod (R₁ * X ^ j) P
  have hR2_deg : R₂.degree < P.degree := EuclideanDomain.mod_lt _ hP
  have htotal : A * X ^ m = P * (Q₁ * X ^ j + Q₂) + R₂ := by
    calc A * X ^ m = A * X ^ (m - j) * X ^ j := by rw [mul_assoc, ← pow_add, ← hsplit]
      _ = (P * Q₁ + R₁) * X ^ j := by rw [h1]
      _ = P * (Q₁ * X ^ j) + (P * Q₂ + R₂) := by rw [add_mul, mul_assoc, h2]
      _ = P * (Q₁ * X ^ j + Q₂) + R₂ := by ring
  have hdiv_eq : (A * X ^ m) / P = Q₁ * X ^ j + Q₂ := by
    have h3 := EuclideanDomain.div_add_mod (A * X ^ m) P
    have hdiff : P * ((A * X ^ m) / P - (Q₁ * X ^ j + Q₂)) = R₂ - (A * X ^ m) % P := by
      linear_combination htotal + h3
    by_contra hne
    have hle := degree_le_mul_left P (sub_ne_zero.2 hne)
    rw [hdiff] at hle
    have hlt : (R₂ - (A * X ^ m) % P).degree < P.degree :=
      lt_of_le_of_lt (degree_sub_le _ _) (max_lt hR2_deg (EuclideanDomain.mod_lt (A * X ^ m) hP))
    exact not_lt_of_ge hle hlt
  have hQ2_coeff : Q₂.coeff j = 0 := by
    by_cases hQ2 : Q₂ = 0
    · simp [hQ2]
    · refine coeff_eq_zero_of_natDegree_lt ?_
      have hPQ2_ne : P * Q₂ ≠ 0 := mul_ne_zero hP hQ2
      have hPJ : P * Q₂ = R₁ * X ^ j - R₂ := by linear_combination h2
      have hsub_lt : (R₁ * X ^ j - R₂).degree < ((P.natDegree + j : ℕ) : WithBot ℕ) := by
        refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
        · by_cases hR1 : R₁ = 0
          · simp [hR1]
          · have hR1_nat : R₁.natDegree < P.natDegree := by
              rw [degree_eq_natDegree hR1, degree_eq_natDegree hP] at hR1_deg
              exact_mod_cast hR1_deg
            have hRX_ne : R₁ * X ^ j ≠ 0 := mul_ne_zero hR1 (pow_ne_zero j X_ne_zero)
            rw [degree_eq_natDegree hRX_ne,
              Polynomial.natDegree_mul hR1 (pow_ne_zero j X_ne_zero),
              Polynomial.natDegree_X_pow]
            exact_mod_cast (by omega : R₁.natDegree + j < P.natDegree + j)
        · have hP_le : P.degree ≤ ((P.natDegree + j : ℕ) : WithBot ℕ) := by
            rw [degree_eq_natDegree hP]
            exact_mod_cast (by omega : P.natDegree ≤ P.natDegree + j)
          exact lt_of_lt_of_le hR2_deg hP_le
      rw [← hPJ, degree_eq_natDegree hPQ2_ne, Polynomial.natDegree_mul hP hQ2] at hsub_lt
      have hnat : P.natDegree + Q₂.natDegree < P.natDegree + j := by exact_mod_cast hsub_lt
      omega
  have hQ1_coeff : (Q₁ * X ^ j).coeff j = Q₁.coeff 0 := by
    simpa [Nat.sub_self] using coeff_mul_X_pow' Q₁ j j
  rw [hdiv_eq, coeff_add, hQ1_coeff, hQ2_coeff, add_zero, laurentCoeff_def]

/-- Exact divisibility criterion via formal Laurent coefficients: for `P ≠ 0` of degree `m`,
`P ∣ A` if and only if the first `m` negative-power Laurent coefficients
`laurentCoeff P A 1, ..., laurentCoeff P A m` all vanish. -/
theorem dvd_iff_forall_laurentCoeff_eq_zero {b m : ℕ} [Fact b.Prime] {P : (ZMod b)[X]}
    (hP : P ≠ 0) (hdeg : P.natDegree = m) (A : (ZMod b)[X]) :
    P ∣ A ↔ ∀ ℓ ∈ Finset.Icc 1 m, laurentCoeff P A ℓ = 0 := by
  constructor
  · rintro ⟨Q, rfl⟩ ℓ hℓ
    have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.1 hℓ).1
    have hdiv : (P * Q * X ^ ℓ) / P = Q * X ^ ℓ := by
      have h1 := EuclideanDomain.div_add_mod (P * Q * X ^ ℓ) P
      have hmod0 : (P * Q * X ^ ℓ) % P = 0 :=
        EuclideanDomain.mod_eq_zero.2 ⟨Q * X ^ ℓ, by ring⟩
      rw [hmod0, add_zero] at h1
      exact mul_left_cancel₀ hP (by linear_combination h1)
    rw [laurentCoeff_def, hdiv, mul_comm Q, coeff_X_pow_mul']
    simp [show ¬ (ℓ ≤ 0) by omega]
  · intro hall
    let R := A % P
    have hA_eq : P * (A / P) + R = A := EuclideanDomain.div_add_mod A P
    have hR_laur : ∀ ℓ ∈ Finset.Icc 1 m, laurentCoeff P R ℓ = 0 := by
      intro ℓ hℓ
      have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.1 hℓ).1
      have hPQ_laur : laurentCoeff P (P * (A / P)) ℓ = 0 := by
        have hdiv : (P * (A / P) * X ^ ℓ) / P = (A / P) * X ^ ℓ := by
          have h1 := EuclideanDomain.div_add_mod (P * (A / P) * X ^ ℓ) P
          have hmod0 : (P * (A / P) * X ^ ℓ) % P = 0 :=
            EuclideanDomain.mod_eq_zero.2 ⟨(A / P) * X ^ ℓ, by ring⟩
          rw [hmod0, add_zero] at h1
          exact mul_left_cancel₀ hP (by linear_combination h1)
        rw [laurentCoeff_def, hdiv, mul_comm (A / P), coeff_X_pow_mul']
        simp [show ¬ (ℓ ≤ 0) by omega]
      have hadd := laurentCoeff_add P (P * (A / P)) R ℓ
      rw [hA_eq, hall ℓ hℓ, hPQ_laur, zero_add] at hadd
      exact hadd.symm
    have hR_deg : R.degree < P.degree := EuclideanDomain.mod_lt A hP
    have hQ_zero : (R * X ^ m) / P = 0 := by
      ext j
      rw [coeff_zero]
      by_cases hj : j < m
      · rw [coeff_mul_X_pow_div hP R hj]
        exact hR_laur (m - j) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      · by_cases hR0 : R = 0
        · simp [hR0]
        · by_cases hQ0 : (R * X ^ m) / P = 0
          · simp [hQ0]
          · refine coeff_eq_zero_of_natDegree_lt ?_
            have h1 := EuclideanDomain.div_add_mod (R * X ^ m) P
            have hle : (P * ((R * X ^ m) / P)).degree ≤ (R * X ^ m).degree := by
              have hlt_rem : ((R * X ^ m) % P).degree < (P * ((R * X ^ m) / P)).degree :=
                lt_of_lt_of_le (EuclideanDomain.mod_lt _ hP) (degree_le_mul_left P hQ0)
              have hd := degree_add_eq_left_of_degree_lt hlt_rem
              rw [h1] at hd; exact hd.symm.le
            have hR_nat : R.natDegree < m := by
              rw [degree_eq_natDegree hR0, degree_eq_natDegree hP, hdeg] at hR_deg
              exact_mod_cast hR_deg
            have hPQ_ne : P * ((R * X ^ m) / P) ≠ 0 := mul_ne_zero hP hQ0
            have hRX_ne : R * X ^ m ≠ 0 := mul_ne_zero hR0 (pow_ne_zero m X_ne_zero)
            rw [degree_eq_natDegree hPQ_ne, degree_eq_natDegree hRX_ne,
              Polynomial.natDegree_mul hP hQ0,
              Polynomial.natDegree_mul hR0 (pow_ne_zero m X_ne_zero),
              Polynomial.natDegree_X_pow, hdeg] at hle
            have hnat_le : m + ((R * X ^ m) / P).natDegree ≤ R.natDegree + m := by
              exact_mod_cast hle
            omega
    have hRX_lt : (R * X ^ m).degree < P.degree :=
      (Polynomial.div_eq_zero_iff hP).1 hQ_zero
    have hR_eq0 : R = 0 := by
      by_contra hR0
      have hdeg_ge : (m : WithBot ℕ) ≤ (R * X ^ m).degree := by
        rw [degree_mul, degree_X_pow, degree_eq_natDegree hR0]
        exact le_add_of_nonneg_left (WithBot.coe_le_coe.2 (Nat.zero_le _))
      rw [degree_eq_natDegree hP, hdeg] at hRX_lt
      exact not_lt_of_ge hdeg_ge hRX_lt
    rw [← hA_eq, hR_eq0, add_zero]
    exact dvd_mul_right P _

/-- Truncated formal Laurent valuation `v_m(A / P) = ∑_{ℓ = 1}^m (laurentCoeff P A ℓ).val * b^{-ℓ}`
mapping `(ZMod b)[X]` into `[0, 1)`. -/
noncomputable def laurentToReal {b : ℕ} [Fact b.Prime] (m : ℕ) (P A : (ZMod b)[X]) : ℝ :=
  ∑ r ∈ Finset.range m, ((laurentCoeff P A (r + 1)).val : ℝ) / (b : ℝ) ^ (r + 1)

lemma laurentToReal_def {b : ℕ} [Fact b.Prime] (m : ℕ) (P A : (ZMod b)[X]) :
    laurentToReal m P A =
      ∑ r ∈ Finset.range m, ((laurentCoeff P A (r + 1)).val : ℝ) / (b : ℝ) ^ (r + 1) := rfl

@[simp, grind =]
lemma laurentToReal_zero {b : ℕ} [Fact b.Prime] (m : ℕ) (P : (ZMod b)[X]) :
    laurentToReal m P 0 = 0 := by
  simp [laurentToReal]

lemma laurentToReal_mem_Ico {b : ℕ} [hp : Fact b.Prime] (m : ℕ) (P A : (ZMod b)[X]) :
    laurentToReal m P A ∈ Ico (0 : ℝ) 1 := by
  have : NeZero b := ⟨hp.out.ne_zero⟩
  exact sum_b_adic_mem_Ico hp.out.one_lt (fun r ↦ (laurentCoeff P A (r + 1)).val)
    (fun r _ ↦ ZMod.val_lt _)

lemma realDigit_laurentToReal {b : ℕ} [hp : Fact b.Prime] (m : ℕ) (P A : (ZMod b)[X]) (a : ℕ) :
    realDigit b (laurentToReal m P A) a =
      if a < m then (laurentCoeff P A (a + 1)).val else 0 := by
  have : NeZero b := ⟨hp.out.ne_zero⟩
  let ξ : ℕ → ℕ := fun r ↦ if r < m then (laurentCoeff P A (r + 1)).val else 0
  have hsum : laurentToReal m P A = ∑ r ∈ Finset.range m, (ξ r : ℝ) / (b : ℝ) ^ (r + 1) :=
    Finset.sum_congr rfl fun r hr ↦ by simp [ξ, Finset.mem_range.1 hr]
  rw [hsum]
  exact realDigit_sum_b_adic hp.out.one_lt ξ
    (fun r hr ↦ by simp [ξ, hr, ZMod.val_lt])
    (fun r hr ↦ by simp [ξ, Nat.not_lt_of_ge hr]) a

/-- The `n`-th point `y_n ∈ [0, 1)^s` of the polynomial lattice point set `𝒮_{P, b, m, s}(q)`. -/
noncomputable def polyLatticePoint {b : ℕ} [Fact b.Prime] (m : ℕ) (P : (ZMod b)[X])
    {s : ℕ} (q : Fin s → (ZMod b)[X]) (n : ℕ) : Fin s → ℝ :=
  fun j ↦ laurentToReal m P (natToPoly b m n * q j)

lemma polyLatticePoint_def {b : ℕ} [Fact b.Prime] (m : ℕ) (P : (ZMod b)[X])
    {s : ℕ} (q : Fin s → (ZMod b)[X]) (n : ℕ) (j : Fin s) :
    polyLatticePoint m P q n j = laurentToReal m P (natToPoly b m n * q j) := rfl

@[simp, grind =]
lemma polyLatticePoint_zero {b : ℕ} [Fact b.Prime] (m : ℕ) (P : (ZMod b)[X])
    {s : ℕ} (q : Fin s → (ZMod b)[X]) :
    polyLatticePoint m P q 0 = 0 := by
  ext j; simp [polyLatticePoint]

lemma polyLatticePoint_mem_halfOpenUnitCube {b : ℕ} [Fact b.Prime] (m : ℕ) (P : (ZMod b)[X])
    {s : ℕ} (q : Fin s → (ZMod b)[X]) (n : ℕ) :
    polyLatticePoint m P q n ∈ halfOpenUnitCube s := by
  rw [halfOpenUnitCube_def]
  intro j _
  exact laurentToReal_mem_Ico m P _

/-! ### Digit interlacing `𝒟_α` and frequency deinterlacing -/

/-- Base-`b` digit interlacing `𝒟_α : [0, 1)^α → [0, 1)` mapping `(x_0, ..., x_{α - 1})` with
digits `x_r = ∑_{a ≥ 0} ξ_{r, a} b^{-(a + 1)}` to
`∑_{t = 0}^∞ ξ_{t % α, t / α} b^{-(t + 1)}` (the `1`-indexed formula
`∑_{a = 1}^∞ ∑_{r = 1}^α ξ_{r, a} b^{-r - (a - 1) α}`). -/
noncomputable def digitInterlace (b α : ℕ) (x : Fin α → ℝ) : ℝ :=
  if hα : 0 < α then
    ∑' t : ℕ, (realDigit b (x ⟨t % α, Nat.mod_lt t hα⟩) (t / α) : ℝ) / (b : ℝ) ^ (t + 1)
  else 0

lemma digitInterlace_def (b α : ℕ) (x : Fin α → ℝ) :
    digitInterlace b α x =
      if hα : 0 < α then
        ∑' t : ℕ, (realDigit b (x ⟨t % α, Nat.mod_lt t hα⟩) (t / α) : ℝ) / (b : ℝ) ^ (t + 1)
      else 0 := rfl

@[simp, grind =]
lemma digitInterlace_zero_order (b : ℕ) (x : Fin 0 → ℝ) : digitInterlace b 0 x = 0 := by
  simp [digitInterlace]

@[simp, grind =]
lemma digitInterlace_zero_vec (b α : ℕ) : digitInterlace b α (0 : Fin α → ℝ) = 0 := by
  simp [digitInterlace]

/-- Block-wise digit interlacing `𝒟_α : [0, 1)^{α s} → [0, 1)^s` acting on consecutive blocks of
length `α`. -/
noncomputable def digitInterlaceMulti (b α : ℕ) {s : ℕ} (x : Fin (α * s) → ℝ) : Fin s → ℝ :=
  fun j ↦ digitInterlace b α fun r : Fin α ↦ x ⟨α * j.val + r.val, by nlinarith [j.isLt, r.isLt]⟩

lemma digitInterlaceMulti_def (b α : ℕ) {s : ℕ} (x : Fin (α * s) → ℝ) (j : Fin s) :
    digitInterlaceMulti b α x j =
      digitInterlace b α fun r : Fin α ↦ x ⟨α * j.val + r.val, by nlinarith [j.isLt, r.isLt]⟩ := rfl

@[simp, grind =]
lemma digitInterlaceMulti_zero_vec (b α : ℕ) {s : ℕ} :
    digitInterlaceMulti b α (0 : Fin (α * s) → ℝ) = 0 := by
  ext j
  change digitInterlace b α 0 = 0
  simp

private lemma summable_b_adic_digits {b : ℕ} (hb : 1 < b) (ξ : ℕ → ℕ) (hξ : ∀ t, ξ t < b) :
    Summable fun t : ℕ ↦ (ξ t : ℝ) / (b : ℝ) ^ (t + 1) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hr_lt : (1 : ℝ) / (b : ℝ) < 1 := by rw [div_lt_one hbpos]; exact_mod_cast hb
  refine Summable.of_nonneg_of_le (fun t ↦ by positivity) (fun t ↦ ?_)
    ((summable_geometric_of_lt_one (by positivity) hr_lt).mul_left ((b : ℝ) / (b : ℝ)))
  have hle : (ξ t : ℝ) ≤ (b : ℝ) := by exact_mod_cast (hξ t).le
  calc (ξ t : ℝ) / (b : ℝ) ^ (t + 1)
      ≤ (b : ℝ) / (b : ℝ) ^ (t + 1) := by gcongr
    _ = ((b : ℝ) / (b : ℝ)) * ((1 : ℝ) / (b : ℝ)) ^ t := by
        rw [pow_succ', one_div_pow]; field_simp

lemma digitInterlace_eq_finite_sum_of_digits_zero {b α M : ℕ} (hα : 1 ≤ α)
    {x : Fin α → ℝ} (hx0 : ∀ (r : Fin α) (a : ℕ), M ≤ a → realDigit b (x r) a = 0) :
    digitInterlace b α x =
      ∑ t ∈ Finset.range (α * M),
        (realDigit b (x ⟨t % α, Nat.mod_lt t (by omega)⟩) (t / α) : ℝ) / (b : ℝ) ^ (t + 1) := by
  have hα0 : 0 < α := by omega
  rw [digitInterlace_def]
  simp only [hα0, ↓reduceDIte]
  refine tsum_eq_sum fun t ht ↦ ?_
  rw [Finset.mem_range, not_lt] at ht
  have hdiv : M ≤ t / α := (Nat.le_div_iff_mul_le hα0).2 (by linarith)
  simp [hx0 ⟨t % α, Nat.mod_lt t hα0⟩ (t / α) hdiv]

lemma digitInterlace_mem_Ico {b α : ℕ} (hb : 1 < b) (x : Fin α → ℝ) :
    digitInterlace b α x ∈ Ico (0 : ℝ) 1 := by
  by_cases hα : 0 < α
  · have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    rw [digitInterlace_def]
    simp only [hα, ↓reduceDIte]
    set ξ : ℕ → ℕ := fun t ↦ realDigit b (x ⟨t % α, Nat.mod_lt t hα⟩) (t / α)
    have hsum := summable_b_adic_digits hb ξ (fun t ↦ realDigit_lt (by omega) _ _)
    refine ⟨tsum_nonneg fun t ↦ by positivity, ?_⟩
    have hex_lt : ∃ a : ℕ, realDigit b (x ⟨0, hα⟩) a < b - 1 := by
      set y := x ⟨0, hα⟩
      by_cases hy0 : y < 0
      · refine ⟨0, ?_⟩
        have hfl : Nat.floor (y * (b : ℝ) ^ 1) = 0 :=
          Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hy0.le (by positivity))
        rw [realDigit_def, hfl, Nat.zero_mod]
        omega
      · push Not at hy0
        by_contra hall
        push Not at hall
        have hdig_eq : ∀ a : ℕ, realDigit b y a = b - 1 := fun a ↦
          le_antisymm (Nat.le_sub_one_of_lt (realDigit_lt (by omega) y a)) (hall a)
        have hrec : ∀ A : ℕ, Nat.floor (y * (b : ℝ) ^ A) + 1 = b ^ A * (Nat.floor y + 1) := by
          intro A
          induction A with
          | zero => simp
          | succ A ih =>
            set nA := Nat.floor (y * (b : ℝ) ^ A)
            set nA1 := Nat.floor (y * (b : ℝ) ^ (A + 1))
            have hlow : b * nA ≤ nA1 := by
              refine Nat.le_floor ?_
              push_cast
              rw [pow_succ']
              have hle := Nat.floor_le (a := y * (b : ℝ) ^ A) (by positivity)
              nlinarith
            have hhigh : nA1 < b * (nA + 1) := by
              rw [Nat.floor_lt (by positivity)]
              push_cast
              rw [pow_succ']
              have hlt := Nat.lt_floor_add_one (y * (b : ℝ) ^ A)
              nlinarith
            have hdiv : nA1 / b = nA :=
              le_antisymm
                (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 (by linarith)))
                ((Nat.le_div_iff_mul_le (by omega)).2 (by linarith))
            have hmod : nA1 % b = b - 1 := hdig_eq A
            have hdm := Nat.div_add_mod nA1 b
            rw [hdiv, hmod] at hdm
            have hstep : nA1 + 1 = b * (nA + 1) := by
              have hb1_nat : b - 1 + 1 = b := Nat.sub_add_cancel (by omega)
              linarith
            rw [hstep, ih, pow_succ', mul_assoc]
        have hgap : 0 < ((Nat.floor y + 1 : ℕ) : ℝ) - y := by
          push_cast; linarith [Nat.lt_floor_add_one y]
        obtain ⟨A, hA⟩ := exists_pow_lt_of_lt_one hgap (show (1 : ℝ) / (b : ℝ) < 1 by
          rw [div_lt_one hbpos]; exact hb1)
        rw [one_div_pow] at hA
        have hfl_le : (Nat.floor (y * (b : ℝ) ^ A) : ℝ) ≤ y * (b : ℝ) ^ A :=
          Nat.floor_le (by positivity)
        have hrecR : (Nat.floor (y * (b : ℝ) ^ A) : ℝ) + 1 =
            (b : ℝ) ^ A * ((Nat.floor y + 1 : ℕ) : ℝ) := by exact_mod_cast hrec A
        have h1 : 1 < (((Nat.floor y + 1 : ℕ) : ℝ) - y) * (b : ℝ) ^ A :=
          (div_lt_iff₀ (by positivity)).1 hA
        linarith
    obtain ⟨a₀, ha₀⟩ := hex_lt
    set t₀ := α * a₀
    have ht₀_mod : t₀ % α = 0 := Nat.mul_mod_right α a₀
    have ht₀_div : t₀ / α = a₀ := Nat.mul_div_right a₀ hα
    have hξ_t0 : ξ t₀ < b - 1 := by
      dsimp only [ξ]
      have hfin : (⟨t₀ % α, Nat.mod_lt t₀ hα⟩ : Fin α) = ⟨0, hα⟩ := by ext; exact ht₀_mod
      rw [hfin, ht₀_div]
      exact ha₀
    have hgeom_max : ∑' t : ℕ, (((b - 1 : ℕ) : ℝ) / (b : ℝ) ^ (t + 1)) = 1 := by
      have hr_lt : (1 : ℝ) / (b : ℝ) < 1 := by rw [div_lt_one hbpos]; exact hb1
      have hrew : (fun t : ℕ ↦ ((b - 1 : ℕ) : ℝ) / (b : ℝ) ^ (t + 1)) =
          fun t : ℕ ↦ (((b - 1 : ℕ) : ℝ) / (b : ℝ)) * ((1 : ℝ) / (b : ℝ)) ^ t := by
        ext t; rw [pow_succ', one_div_pow]; field_simp
      rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr_lt]
      have hsub : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
      rw [hsub]; field_simp
    have hsum_max : Summable fun t : ℕ ↦ ((b - 1 : ℕ) : ℝ) / (b : ℝ) ^ (t + 1) :=
      summable_b_adic_digits hb (fun _ ↦ b - 1) (fun _ ↦ by omega)
    have hle_all :
        ∀ t, (ξ t : ℝ) / (b : ℝ) ^ (t + 1) ≤ ((b - 1 : ℕ) : ℝ) / (b : ℝ) ^ (t + 1) :=
      fun t ↦ by
        gcongr
        exact_mod_cast Nat.le_sub_one_of_lt (realDigit_lt (by omega) _ _)
    have hlt_t0 :
        (ξ t₀ : ℝ) / (b : ℝ) ^ (t₀ + 1) < ((b - 1 : ℕ) : ℝ) / (b : ℝ) ^ (t₀ + 1) :=
      div_lt_div_of_pos_right (by exact_mod_cast hξ_t0) (by positivity)
    calc ∑' t : ℕ, (ξ t : ℝ) / (b : ℝ) ^ (t + 1)
        < ∑' t : ℕ, (((b - 1 : ℕ) : ℝ) / (b : ℝ) ^ (t + 1)) :=
          Summable.tsum_lt_tsum hle_all hlt_t0 hsum hsum_max
      _ = 1 := hgeom_max
  · simp [digitInterlace_def, hα]

lemma realDigit_digitInterlace_of_digits_zero {b α M : ℕ} (hb : 1 < b) (hα : 1 ≤ α)
    {x : Fin α → ℝ} (hx0 : ∀ (r : Fin α) (a : ℕ), M ≤ a → realDigit b (x r) a = 0) (t : ℕ) :
    realDigit b (digitInterlace b α x) t =
      realDigit b (x ⟨t % α, Nat.mod_lt t (by omega)⟩) (t / α) := by
  have hα0 : 0 < α := by omega
  let ξ : ℕ → ℕ := fun u ↦ realDigit b (x ⟨u % α, Nat.mod_lt u hα0⟩) (u / α)
  rw [digitInterlace_eq_finite_sum_of_digits_zero hα hx0]
  exact realDigit_sum_b_adic hb ξ
    (fun u _ ↦ realDigit_lt (by omega) _ _)
    (fun u hu ↦ hx0 ⟨u % α, Nat.mod_lt u hα0⟩ (u / α)
      ((Nat.le_div_iff_mul_le hα0).2 (by linarith))) t

/-- Frequency deinterlacing `deinterlaceNat b α k r`: extracts every `α`-th base-`b` digit of `k`
starting at offset `r : Fin α`, i.e.,
`digit b (deinterlaceNat b α k r) a = digit b k (α * a + r)`. -/
def deinterlaceNat (b α k : ℕ) (r : Fin α) : ℕ :=
  ∑ a ∈ Finset.range (digitLen b k), digit b k (α * a + r.val) * b ^ a

lemma deinterlaceNat_def (b α k : ℕ) (r : Fin α) :
    deinterlaceNat b α k r =
      ∑ a ∈ Finset.range (digitLen b k), digit b k (α * a + r.val) * b ^ a := rfl

@[simp, grind =]
lemma deinterlaceNat_zero (b α : ℕ) (r : Fin α) : deinterlaceNat b α 0 r = 0 := by
  simp [deinterlaceNat]

lemma digit_deinterlaceNat {b α k : ℕ} (hb : 1 < b) (r : Fin α) (a : ℕ) :
    digit b (deinterlaceNat b α k r) a = digit b k (α * a + r.val) := by
  rw [deinterlaceNat_def]
  by_cases ha : a < digitLen b k
  · exact digit_sum_mul_pow (by omega)
      (g := fun j ↦ digit b k (α * j + r.val))
      (fun j _ ↦ digit_lt (by omega) k (α * j + r.val)) ha
  · have hlt : ∑ j ∈ Finset.range (digitLen b k), digit b k (α * j + r.val) * b ^ j <
        b ^ digitLen b k :=
      sum_lt_pow_of_digits_lt (by omega) fun j _ ↦ digit_lt (by omega) k (α * j + r.val)
    have hle : digitLen b k ≤ a := not_lt.1 ha
    rw [digit_eq_zero_of_lt (hlt.trans_le (Nat.pow_le_pow_right (by omega) hle))]
    symm
    exact digit_eq_zero_of_ge_digitLen hb (by nlinarith [r.isLt])

lemma deinterlaceNat_eq_zero_iff_forall_digit {b α k : ℕ} (hb : 1 < b) :
    (∀ r : Fin α, deinterlaceNat b α k r = 0) ↔ α = 0 ∨ k = 0 := by
  by_cases hα : α = 0
  · simp [hα]
  · have hα0 : 0 < α := Nat.pos_of_ne_zero hα
    simp only [hα, false_or]
    constructor
    · intro hall
      refine nat_eq_of_digit_eq hb fun t ↦ ?_
      rw [digit_zero]
      have hd := digit_deinterlaceNat (k := k) hb ⟨t % α, Nat.mod_lt t hα0⟩ (t / α)
      rw [hall _, digit_zero, Nat.div_add_mod] at hd
      exact hd.symm
    · rintro rfl r
      simp

lemma deinterlaceNat_dvd_pow_iff {b α m k : ℕ} (hb : 1 < b) (hα : 1 ≤ α) :
    (∀ r : Fin α, natToPoly b m (deinterlaceNat b α k r) = 0) ↔ b ^ (α * m) ∣ k := by
  have hα0 : 0 < α := by omega
  simp_rw [natToPoly_eq_zero_iff hb]
  constructor
  · intro hall
    have hmod : k % b ^ (α * m) = 0 := by
      refine nat_eq_of_digit_eq hb fun t ↦ ?_
      rw [digit_zero]
      by_cases ht : t < α * m
      · obtain ⟨q_r, hq_r⟩ := hall ⟨t % α, Nat.mod_lt t hα0⟩
        have ha : t / α < m := (Nat.div_lt_iff_lt_mul hα0).2 (by linarith)
        have hd1 : digit b (deinterlaceNat b α k ⟨t % α, Nat.mod_lt t hα0⟩) (t / α) = 0 := by
          rw [hq_r, mul_comm, digit_mul_pow (by omega), ite_eq_left_iff.2 fun hn ↦ absurd ha hn]
        rw [digit_deinterlaceNat hb, Nat.div_add_mod] at hd1
        have hdiv := Nat.div_add_mod k (b ^ (α * m))
        have hdm := digit_mul_pow_add (b := b) (q := k / b ^ (α * m)) (r := k % b ^ (α * m))
          (m := α * m) (j := t) (Nat.mod_lt k (by positivity))
        rw [mul_comm, hdiv] at hdm
        rw [← hd1, hdm, ite_eq_left_iff.2 fun hn ↦ absurd ht hn]
      · exact digit_eq_zero_of_lt
          ((Nat.mod_lt k (by positivity)).trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
    exact Nat.dvd_of_mod_eq_zero hmod
  · rintro ⟨q, rfl⟩ r
    have hmod : deinterlaceNat b α (b ^ (α * m) * q) r % b ^ m = 0 := by
      refine nat_eq_of_digit_eq hb fun a ↦ ?_
      rw [digit_zero]
      by_cases ha : a < m
      · have hd1 : digit b (deinterlaceNat b α (b ^ (α * m) * q) r) a = 0 := by
          rw [digit_deinterlaceNat hb, mul_comm (b ^ (α * m)), digit_mul_pow (by omega),
            ite_eq_left_iff.2 fun hn ↦ absurd (by nlinarith [r.isLt] : α * a + r.val < α * m) hn]
        have hdiv := Nat.div_add_mod (deinterlaceNat b α (b ^ (α * m) * q) r) (b ^ m)
        have hdm := digit_mul_pow_add (b := b)
          (q := deinterlaceNat b α (b ^ (α * m) * q) r / b ^ m)
          (r := deinterlaceNat b α (b ^ (α * m) * q) r % b ^ m)
          (m := m) (j := a) (Nat.mod_lt _ (by positivity))
        rw [mul_comm, hdiv] at hdm
        rw [← hd1, hdm, ite_eq_left_iff.2 fun hn ↦ absurd ha hn]
      · exact digit_eq_zero_of_lt
          ((Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
    exact Nat.dvd_of_mod_eq_zero hmod

/-- Exact Walsh factorization under digit interlacing (for points with finite `b`-adic expansion,
in particular all polynomial lattice points):
`walsh b k (digitInterlace b α x) = ∏ r : Fin α, walsh b (deinterlaceNat b α k r) (x r)`. -/
lemma walsh_digitInterlace_of_digits_zero {b α M : ℕ} (hb : 1 < b) (hα : 1 ≤ α) (k : ℕ)
    {x : Fin α → ℝ} (hx0 : ∀ (r : Fin α) (a : ℕ), M ≤ a → realDigit b (x r) a = 0) :
    walsh b k (digitInterlace b α x) =
      ∏ r : Fin α, walsh b (deinterlaceNat b α k r) (x r) := by
  have hα0 : 0 < α := by omega
  let L := max (digitLen b k) M
  have hL_k : digitLen b k ≤ α * L := by
    have : digitLen b k ≤ L := le_max_left _ _
    nlinarith
  have hL_r : ∀ r : Fin α, digitLen b (deinterlaceNat b α k r) ≤ L := by
    intro r
    have hlt_k : deinterlaceNat b α k r < b ^ digitLen b k := by
      rw [deinterlaceNat_def]
      exact sum_lt_pow_of_digits_lt (by omega) fun j _ ↦ digit_lt (by omega) k (α * j + r.val)
    exact digitLen_le_of_lt_pow
      (hlt_k.trans_le (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
  rw [walsh_eq_pow_sum hb hL_k]
  have hprod_pow : ∏ r : Fin α, walsh b (deinterlaceNat b α k r) (x r) =
      walshRoot b ^ (∑ r : Fin α, ∑ a ∈ Finset.range L,
        digit b (deinterlaceNat b α k r) a * realDigit b (x r) a) := by
    rw [Finset.prod_congr rfl fun r _ ↦ walsh_eq_pow_sum hb (hL_r r) (x r),
      Finset.prod_pow_eq_pow_sum]
  rw [hprod_pow]
  congr 1
  simp_rw [realDigit_digitInterlace_of_digits_zero hb hα hx0, digit_deinterlaceNat hb]
  rw [← Finset.sum_product']
  refine (Finset.sum_nbij' (fun p : Fin α × ℕ ↦ α * p.2 + p.1.val)
    (fun t ↦ (⟨t % α, Nat.mod_lt t hα0⟩, t / α)) ?_ ?_ ?_ ?_ ?_).symm
  · intro p hp
    rcases Finset.mem_product.1 hp with ⟨_, hp2⟩
    rw [Finset.mem_range] at hp2 ⊢
    nlinarith [p.1.isLt]
  · intro t ht
    rw [Finset.mem_range] at ht
    exact Finset.mem_product.2 ⟨Finset.mem_univ _,
      Finset.mem_range.2 ((Nat.div_lt_iff_lt_mul hα0).2 (by linarith))⟩
  · intro p _
    ext
    · change (α * p.2 + p.1.val) % α = p.1.val
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.1.isLt]
    · change (α * p.2 + p.1.val) / α = p.2
      rw [Nat.mul_add_div hα0, Nat.div_eq_zero_iff.2 (Or.inr p.1.isLt), add_zero]
  · intro t _; exact Nat.div_add_mod t α
  · intro p _
    have hmod : (α * p.2 + p.1.val) % α = p.1.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.1.isLt]
    have hdiv : (α * p.2 + p.1.val) / α = p.2 := by
      rw [Nat.mul_add_div hα0, Nat.div_eq_zero_iff.2 (Or.inr p.1.isLt), add_zero]
    have hfin : (⟨(α * p.2 + p.1.val) % α, Nat.mod_lt _ hα0⟩ : Fin α) = p.1 := by ext; exact hmod
    rw [hfin, hdiv]

/-! ### Interlaced polynomial lattice rules and dual-lattice orthogonality -/

/-- The `n`-th point of the interlaced polynomial lattice point set `𝒟_α(𝒮_{P, b, m, α s}(q))` in
`[0, 1)^s`. -/
noncomputable def interlacedPolyLatticePoint {b : ℕ} [Fact b.Prime] (α m : ℕ) (P : (ZMod b)[X])
    {s : ℕ} (q : Fin (α * s) → (ZMod b)[X]) (n : ℕ) : Fin s → ℝ :=
  digitInterlaceMulti b α (polyLatticePoint m P q n)

lemma interlacedPolyLatticePoint_def {b : ℕ} [Fact b.Prime] (α m : ℕ) (P : (ZMod b)[X])
    {s : ℕ} (q : Fin (α * s) → (ZMod b)[X]) (n : ℕ) :
    interlacedPolyLatticePoint α m P q n = digitInterlaceMulti b α (polyLatticePoint m P q n) := rfl

@[simp, grind =]
lemma interlacedPolyLatticePoint_zero {b : ℕ} [Fact b.Prime] (α m : ℕ) (P : (ZMod b)[X])
    {s : ℕ} (q : Fin (α * s) → (ZMod b)[X]) :
    interlacedPolyLatticePoint α m P q 0 = 0 := by
  rw [interlacedPolyLatticePoint_def, polyLatticePoint_zero, digitInterlaceMulti_zero_vec]

lemma interlacedPolyLatticePoint_mem_halfOpenUnitCube {b : ℕ} [hp : Fact b.Prime] (α m : ℕ)
    (P : (ZMod b)[X]) {s : ℕ} (q : Fin (α * s) → (ZMod b)[X]) (n : ℕ) :
    interlacedPolyLatticePoint α m P q n ∈ halfOpenUnitCube s := by
  rw [halfOpenUnitCube_def]
  intro j _
  rw [interlacedPolyLatticePoint_def, digitInterlaceMulti_def]
  exact digitInterlace_mem_Ico hp.out.one_lt _

/-- Equal-weight Quasi-Monte Carlo quadrature rule `Q_{b^m, s}(F)` using the `N = b ^ m` interlaced
polynomial lattice points `interlacedPolyLatticePoint α m P q n` (`0 ≤ n < b ^ m`). -/
noncomputable def interlacedQMC {b : ℕ} [Fact b.Prime] (α m : ℕ) (P : (ZMod b)[X])
    {s : ℕ} (q : Fin (α * s) → (ZMod b)[X]) (F : (Fin s → ℝ) → ℝ) : ℝ :=
  (1 / ((b ^ m : ℕ) : ℝ)) * ∑ n ∈ Finset.range (b ^ m), F (interlacedPolyLatticePoint α m P q n)

lemma interlacedQMC_def {b : ℕ} [Fact b.Prime] (α m : ℕ) (P : (ZMod b)[X])
    {s : ℕ} (q : Fin (α * s) → (ZMod b)[X]) (F : (Fin s → ℝ) → ℝ) :
    interlacedQMC α m P q F =
      (1 / ((b ^ m : ℕ) : ℝ)) *
        ∑ n ∈ Finset.range (b ^ m), F (interlacedPolyLatticePoint α m P q n) := rfl

@[simp]
lemma interlacedQMC_const {b : ℕ} [hp : Fact b.Prime] (α m : ℕ) (P : (ZMod b)[X])
    {s : ℕ} (q : Fin (α * s) → (ZMod b)[X]) (c : ℝ) :
    interlacedQMC α m P q (fun _ ↦ c) = c := by
  have hb0 : ((b ^ m : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast pow_ne_zero m hp.out.ne_zero
  rw [interlacedQMC_def, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

/-- Deinterlaced frequency vector `𝒟_α^*(k) : Fin (α * s) → ℕ` sending block index `α * j + r` to
`deinterlaceNat b α (k j) r`. -/
def deinterlaceMulti (b α : ℕ) {s : ℕ} (k : Fin s → ℕ) (idx : Fin (α * s)) : ℕ :=
  if hα : 0 < α then
    deinterlaceNat b α (k ⟨idx.val / α, (Nat.div_lt_iff_lt_mul hα).2 (by linarith [idx.isLt])⟩)
      ⟨idx.val % α, Nat.mod_lt idx.val hα⟩
  else 0

lemma deinterlaceMulti_def (b α : ℕ) {s : ℕ} (k : Fin s → ℕ) (idx : Fin (α * s)) :
    deinterlaceMulti b α k idx =
      if hα : 0 < α then
        deinterlaceNat b α (k ⟨idx.val / α, (Nat.div_lt_iff_lt_mul hα).2 (by linarith [idx.isLt])⟩)
          ⟨idx.val % α, Nat.mod_lt idx.val hα⟩
      else 0 := rfl

@[simp, grind =]
lemma deinterlaceMulti_zero (b α : ℕ) {s : ℕ} : deinterlaceMulti b α (0 : Fin s → ℕ) = 0 := by
  ext idx; simp [deinterlaceMulti]

lemma deinterlaceMulti_block {b α s : ℕ} (hα : 1 ≤ α) (k : Fin s → ℕ) (j : Fin s) (r : Fin α) :
    deinterlaceMulti b α k ⟨α * j.val + r.val, by nlinarith [j.isLt, r.isLt]⟩ =
      deinterlaceNat b α (k j) r := by
  have hα0 : 0 < α := by omega
  rw [deinterlaceMulti_def]
  simp only [hα0, ↓reduceDIte]
  have hdiv : (α * j.val + r.val) / α = j.val := by
    rw [Nat.mul_add_div hα0, Nat.div_eq_zero_iff.2 (Or.inr r.isLt), add_zero]
  have hmod : (α * j.val + r.val) % α = r.val := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  have hj : (⟨(α * j.val +
      r.val) / α, (Nat.div_lt_iff_lt_mul hα0).2 (by nlinarith [j.isLt, r.isLt])⟩ :
      Fin s) = j := by ext; exact hdiv
  have hr : (⟨(α * j.val + r.val) % α, Nat.mod_lt _ hα0⟩ : Fin α) = r := by ext; exact hmod
  rw [hj, hr]

/-- Membership predicate `k ∈ 𝒟_α^⊥(𝒮_{P, b, m, α s}(q))` for the dual of an interlaced polynomial
lattice: `P ∣ ∑_{i : Fin (α * s)} tr_m((𝒟_α^* k)_i) * q_i`. -/
def inInterlacedDualLattice {b : ℕ} [Fact b.Prime] (α m : ℕ) (P : (ZMod b)[X])
    {s : ℕ} (q : Fin (α * s) → (ZMod b)[X]) (k : Fin s → ℕ) : Prop :=
  P ∣ ∑ idx : Fin (α * s), natToPoly b m (deinterlaceMulti b α k idx) * q idx

lemma inInterlacedDualLattice_def {b : ℕ} [Fact b.Prime] (α m : ℕ) (P : (ZMod b)[X])
    {s : ℕ} (q : Fin (α * s) → (ZMod b)[X]) (k : Fin s → ℕ) :
    inInterlacedDualLattice α m P q k ↔
      P ∣ ∑ idx : Fin (α * s), natToPoly b m (deinterlaceMulti b α k idx) * q idx := Iff.rfl

@[simp]
lemma zero_inInterlacedDualLattice {b : ℕ} [Fact b.Prime] (α m : ℕ) (P : (ZMod b)[X])
    {s : ℕ} (q : Fin (α * s) → (ZMod b)[X]) :
    inInterlacedDualLattice α m P q (0 : Fin s → ℕ) := by
  simp [inInterlacedDualLattice]

/-- Helper expressing the character sum over a polynomial lattice as a product of 1D character
sums over the `m` Laurent coordinates. -/
private lemma sum_walshMulti_polyLatticePoint_factor {b m d : ℕ} [hp : Fact b.Prime]
    (P : (ZMod b)[X]) (q : Fin d → (ZMod b)[X]) (L : Fin d → ℕ) :
    ∑ n ∈ Finset.range (b ^ m), walshMulti b L (polyLatticePoint m P q n) =
      ∏ r ∈ Finset.range m,
        if laurentCoeff P (∑ i : Fin d, natToPoly b m (L i) * q i) (r + 1) = 0
        then (b : ℂ) else 0 := by
  have hb : 1 < b := hp.out.one_lt
  have hbpos : 0 < b := hp.out.pos
  have : NeZero b := ⟨hp.out.ne_zero⟩
  let A : (ZMod b)[X] := ∑ i : Fin d, natToPoly b m (L i) * q i
  have hwalsh_n : ∀ n : ℕ,
      walshMulti b L (polyLatticePoint m P q n) =
        walshRoot b ^ (∑ r ∈ Finset.range m, digit b n r * (laurentCoeff P A (r + 1)).val) := by
    intro n
    have hcoord : ∀ i : Fin d,
        walsh b (L i) (polyLatticePoint m P q n i) =
          walshRoot b ^ (∑ a ∈ Finset.range m,
            digit b (L i) a * (laurentCoeff P (natToPoly b m n * q i) (a + 1)).val) := by
      intro i
      let M := max (digitLen b (L i)) m
      rw [walsh_eq_pow_sum hb (le_max_left (digitLen b (L i)) m), polyLatticePoint_def]
      congr 1
      have hsub : Finset.range m ⊆ Finset.range M :=
        Finset.range_mono (le_max_right (digitLen b (L i)) m)
      rw [← Finset.sum_subset hsub fun a _ ha ↦ by
        rw [Finset.mem_range] at ha
        rw [realDigit_laurentToReal, ite_eq_right_iff.2 fun h ↦ absurd h ha, mul_zero]]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [Finset.mem_range] at ha
      rw [realDigit_laurentToReal, ite_eq_left_iff.2 fun h ↦ absurd ha h]
    rw [walshMulti_def, Finset.prod_congr rfl fun i _ ↦ hcoord i, Finset.prod_pow_eq_pow_sum]
    rw [← walshRoot_pow_mod hbpos,
      ← walshRoot_pow_mod hbpos (∑ r ∈ Finset.range m,
        digit b n r * (laurentCoeff P A (r + 1)).val)]
    congr 1
    have hmod_eq : ∀ u v : ℕ, (u : ZMod b) = (v : ZMod b) → u % b = v % b := by
      intro u v huv
      have hval := congrArg ZMod.val huv
      simpa [ZMod.val_natCast] using hval
    apply hmod_eq
    push_cast
    simp_rw [ZMod.natCast_zmod_val]
    have hexp_i : ∀ (i : Fin d) (a : ℕ),
        laurentCoeff P (natToPoly b m n * q i) (a + 1) =
          ∑ r ∈ Finset.range m, (digit b n r : ZMod b) * laurentCoeff P (q i) (a + 1 + r) := by
      intro i a
      rw [natToPoly_def, Finset.sum_mul, laurentCoeff_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hterm : Polynomial.monomial r (digit b n r : ZMod b) * q i =
          (Polynomial.C (digit b n r : ZMod b) * q i) * X ^ r := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial]; ring
      rw [hterm, laurentCoeff_mul_X_pow, laurentCoeff_smul]
    simp_rw [hexp_i, Finset.mul_sum]
    have hswap1 : ∑ i : Fin d, ∑ a ∈ Finset.range m, ∑ r ∈ Finset.range m,
          (digit b (L i) a : ZMod b) * ((digit b n r : ZMod b) * laurentCoeff P (q i) (a + 1 + r)) =
        ∑ r ∈ Finset.range m, (digit b n r : ZMod b) *
          ∑ i : Fin d, ∑ a ∈ Finset.range m,
            (digit b (L i) a : ZMod b) * laurentCoeff P (q i) (a + 1 + r) := by
      calc ∑ i : Fin d, ∑ a ∈ Finset.range m, ∑ r ∈ Finset.range m,
              (digit b (L i) a : ZMod b) *
                ((digit b n r : ZMod b) * laurentCoeff P (q i) (a + 1 + r))
          = ∑ i : Fin d, ∑ r ∈ Finset.range m, ∑ a ∈ Finset.range m,
              (digit b (L i) a : ZMod b) *
                ((digit b n r : ZMod b) * laurentCoeff P (q i) (a + 1 + r)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ r ∈ Finset.range m, ∑ i : Fin d, ∑ a ∈ Finset.range m,
              (digit b (L i) a : ZMod b) *
                ((digit b n r : ZMod b) * laurentCoeff P (q i) (a + 1 + r)) :=
            Finset.sum_comm
        _ = ∑ r ∈ Finset.range m, (digit b n r : ZMod b) *
              ∑ i : Fin d, ∑ a ∈ Finset.range m,
                (digit b (L i) a : ZMod b) * laurentCoeff P (q i) (a + 1 + r) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hswap1]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    dsimp only [A]
    rw [laurentCoeff_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [natToPoly_def, Finset.sum_mul, laurentCoeff_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hterm : Polynomial.monomial a (digit b (L i) a : ZMod b) * q i =
        (Polynomial.C (digit b (L i) a : ZMod b) * q i) * X ^ a := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial]; ring
    rw [hterm, laurentCoeff_mul_X_pow, laurentCoeff_smul]
    congr 2; omega
  simp_rw [hwalsh_n]
  have hfactor : ∀ (c : ℕ → ℕ) (M : ℕ),
      ∑ n ∈ Finset.range (b ^ M),
        walshRoot b ^ (∑ r ∈ Finset.range M, digit b n r * c r) =
      ∏ r ∈ Finset.range M, ∑ η ∈ Finset.range b, (walshRoot b ^ c r) ^ η := by
    intro c M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.prod_range_succ, ← ih, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      refine (Finset.sum_nbij' (fun p : ℕ × ℕ ↦ p.2 * b ^ M + p.1)
        (fun n ↦ (n % b ^ M, n / b ^ M)) ?_ ?_ ?_ ?_ ?_).symm
      · intro p hp
        rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
        rw [Finset.mem_range] at hp1 hp2 ⊢
        rw [pow_succ']
        nlinarith
      · intro n hn
        rw [Finset.mem_range, pow_succ'] at hn
        exact Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.mod_lt n (by positivity)),
          Finset.mem_range.2 ((Nat.div_lt_iff_lt_mul (by positivity)).2 (by linarith))⟩
      · intro p hp
        rcases Finset.mem_product.1 hp with ⟨hp1, _⟩
        rw [Finset.mem_range] at hp1
        ext
        · change (p.2 * b ^ M + p.1) % b ^ M = p.1
          rw [mul_comm p.2, Nat.mul_add_mod, Nat.mod_eq_of_lt hp1]
        · change (p.2 * b ^ M + p.1) / b ^ M = p.2
          rw [mul_comm p.2, Nat.mul_add_div (by positivity),
            Nat.div_eq_zero_iff.2 (Or.inr hp1), add_zero]
      · intro n _
        change (n / b ^ M) * b ^ M + n % b ^ M = n
        rw [mul_comm, Nat.div_add_mod]
      · intro p hp
        rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
        rw [Finset.mem_range] at hp1 hp2
        rw [Finset.sum_range_succ, pow_add, ← pow_mul, mul_comm (c M)]
        congr 1
        · congr 1
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [Finset.mem_range] at hr
          rw [digit_mul_pow_add hp1, ite_eq_left_iff.2 fun hn ↦ absurd hr hn]
        · congr 2
          rw [digit_mul_pow_add hp1, ite_eq_right_iff.2 fun hn ↦ absurd hn (lt_irrefl M),
            Nat.sub_self, digit_def, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hp2]
  rw [hfactor (fun r ↦ (laurentCoeff P A (r + 1)).val) m]
  simp_rw [sum_walshRoot_pow hbpos]
  have hdvd_val : ∀ r : ℕ,
      b ∣ (laurentCoeff P A (r + 1)).val ↔ laurentCoeff P A (r + 1) = 0 := by
    intro r
    constructor
    · intro hdvd
      have hlt : (laurentCoeff P A (r + 1)).val < b := ZMod.val_lt _
      have h0 : (laurentCoeff P A (r + 1)).val = 0 :=
        Nat.eq_zero_of_dvd_of_lt hdvd hlt
      exact (ZMod.val_eq_zero _).1 h0
    · intro h0
      rw [h0, ZMod.val_zero]
      exact dvd_zero b
  simp_rw [hdvd_val]
  rfl

/-- Character orthogonality for non-interlaced polynomial lattice points (dual case):
when `P ∣ ∑_{i = 1}^d tr_m(L_i) * q_i`, the Walsh character sum equals `b ^ m`. -/
theorem sum_walshMulti_polyLatticePoint_of_dvd {b m d : ℕ} [Fact b.Prime]
    {P : (ZMod b)[X]} (hP : P ≠ 0) (hdeg : P.natDegree = m)
    (q : Fin d → (ZMod b)[X]) (L : Fin d → ℕ)
    (hdvd : P ∣ ∑ i : Fin d, natToPoly b m (L i) * q i) :
    ∑ n ∈ Finset.range (b ^ m), walshMulti b L (polyLatticePoint m P q n) =
      ((b ^ m : ℕ) : ℂ) := by
  rw [sum_walshMulti_polyLatticePoint_factor]
  have hall := (dvd_iff_forall_laurentCoeff_eq_zero hP hdeg _).1 hdvd
  have hcongr : ∏ r ∈ Finset.range m,
      (if laurentCoeff P (∑ i : Fin d, natToPoly b m (L i) * q i) (r + 1) = 0
        then (b : ℂ) else 0) =
      ∏ _ ∈ Finset.range m, (b : ℂ) :=
    Finset.prod_congr rfl fun r hr ↦ by
      rw [Finset.mem_range] at hr
      exact ite_eq_left_iff.2 fun hn ↦
        absurd (hall (r + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)) hn
  rw [hcongr, Finset.prod_const, Finset.card_range]
  push_cast; rfl

/-- Character orthogonality for non-interlaced polynomial lattice points (non-dual case):
when `¬ (P ∣ ∑_{i = 1}^d tr_m(L_i) * q_i)`, the Walsh character sum vanishes. -/
theorem sum_walshMulti_polyLatticePoint_of_not_dvd {b m d : ℕ} [Fact b.Prime]
    {P : (ZMod b)[X]} (hP : P ≠ 0) (hdeg : P.natDegree = m)
    (q : Fin d → (ZMod b)[X]) (L : Fin d → ℕ)
    (hndvd : ¬ (P ∣ ∑ i : Fin d, natToPoly b m (L i) * q i)) :
    ∑ n ∈ Finset.range (b ^ m), walshMulti b L (polyLatticePoint m P q n) = 0 := by
  rw [sum_walshMulti_polyLatticePoint_factor]
  have hex : ∃ ℓ ∈ Finset.Icc 1 m,
      laurentCoeff P (∑ i : Fin d, natToPoly b m (L i) * q i) ℓ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hndvd ((dvd_iff_forall_laurentCoeff_eq_zero hP hdeg _).2 hall)
  rcases hex with ⟨ℓ, hℓ, hne⟩
  have hℓ_mem : ℓ - 1 ∈ Finset.range m := by
    have := Finset.mem_Icc.1 hℓ; rw [Finset.mem_range]; omega
  have hℓ_sub : ℓ - 1 + 1 = ℓ := by have := (Finset.mem_Icc.1 hℓ).1; omega
  exact Finset.prod_eq_zero hℓ_mem (by rw [hℓ_sub]; exact ite_eq_right_iff.2 fun h ↦ absurd h hne)

/-- Character orthogonality for non-interlaced polynomial lattice points:
`∑_{n = 0}^{b^m - 1} walshMulti b L (polyLatticePoint m P q n)` equals `b ^ m` if
`P ∣ ∑_{i = 1}^d tr_m(L_i) * q_i`, and `0` otherwise. -/
theorem sum_walshMulti_polyLatticePoint {b m d : ℕ} [Fact b.Prime]
    {P : (ZMod b)[X]} (hP : P ≠ 0) (hdeg : P.natDegree = m)
    (q : Fin d → (ZMod b)[X]) (L : Fin d → ℕ)
    [Decidable (P ∣ ∑ i : Fin d, natToPoly b m (L i) * q i)] :
    ∑ n ∈ Finset.range (b ^ m), walshMulti b L (polyLatticePoint m P q n) =
      if P ∣ ∑ i : Fin d, natToPoly b m (L i) * q i then ((b ^ m : ℕ) : ℂ) else 0 := by
  by_cases h : P ∣ ∑ i : Fin d, natToPoly b m (L i) * q i
  · rw [ite_eq_left_iff.2 fun hn ↦ absurd h hn]
    exact sum_walshMulti_polyLatticePoint_of_dvd hP hdeg q L h
  · rw [ite_eq_right_iff.2 fun hn ↦ absurd hn h]
    exact sum_walshMulti_polyLatticePoint_of_not_dvd hP hdeg q L h

/-- Pointwise Walsh identity linking an interlaced polynomial lattice point to its deinterlaced
frequency vector on the underlying non-interlaced polynomial lattice. -/
lemma walshMulti_interlacedPolyLatticePoint {b α m s : ℕ} [hp : Fact b.Prime]
    (hα : 1 ≤ α) (P : (ZMod b)[X]) (q : Fin (α * s) → (ZMod b)[X])
    (k : Fin s → ℕ) (n : ℕ) :
    walshMulti b k (interlacedPolyLatticePoint α m P q n) =
      walshMulti b (deinterlaceMulti b α k) (polyLatticePoint m P q n) := by
  have hb : 1 < b := hp.out.one_lt
  have hα0 : 0 < α := by omega
  rw [walshMulti_def, walshMulti_def]
  have hcoord : ∀ j : Fin s,
      walsh b (k j) (interlacedPolyLatticePoint α m P q n j) =
        ∏ r : Fin α,
          walsh b (deinterlaceNat b α (k j) r)
            (polyLatticePoint m P q n ⟨α * j.val + r.val, by nlinarith [j.isLt, r.isLt]⟩) := by
    intro j
    rw [interlacedPolyLatticePoint_def, digitInterlaceMulti_def]
    refine walsh_digitInterlace_of_digits_zero (M := m) hb hα (k j) fun r a ha ↦ ?_
    rw [polyLatticePoint_def, realDigit_laurentToReal,
      ite_eq_right_iff.2 fun hlt ↦ absurd hlt (not_lt.2 ha)]
  rw [Finset.prod_congr rfl fun j _ ↦ hcoord j, ← Finset.prod_product']
  refine Finset.prod_nbij' (fun p : Fin s × Fin α ↦ ⟨α * p.1.val + p.2.val,
      by nlinarith [p.1.isLt, p.2.isLt]⟩)
    (fun idx : Fin (α * s) ↦
      (⟨idx.val / α, (Nat.div_lt_iff_lt_mul hα0).2 (by linarith [idx.isLt])⟩,
       ⟨idx.val % α, Nat.mod_lt idx.val hα0⟩))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
    ?_ ?_ ?_
  · intro p _
    ext
    · change (α * p.1.val + p.2.val) / α = p.1.val
      rw [Nat.mul_add_div hα0, Nat.div_eq_zero_iff.2 (Or.inr p.2.isLt), add_zero]
    · change (α * p.1.val + p.2.val) % α = p.2.val
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  · intro idx _
    ext; exact Nat.div_add_mod idx.val α
  · intro p _
    rw [deinterlaceMulti_block hα k p.1 p.2]

/-- Exact Walsh character orthogonality for interlaced polynomial lattice point sets (dual case). -/
theorem sum_walshMulti_interlacedPolyLatticePoint_of_mem {b α m s : ℕ} [Fact b.Prime]
    (hα : 1 ≤ α) {P : (ZMod b)[X]} (hP : P ≠ 0) (hdeg : P.natDegree = m)
    (q : Fin (α * s) → (ZMod b)[X]) (k : Fin s → ℕ)
    (hk : inInterlacedDualLattice α m P q k) :
    ∑ n ∈ Finset.range (b ^ m), walshMulti b k (interlacedPolyLatticePoint α m P q n) =
      ((b ^ m : ℕ) : ℂ) := by
  simp_rw [walshMulti_interlacedPolyLatticePoint hα]
  exact sum_walshMulti_polyLatticePoint_of_dvd hP hdeg q (deinterlaceMulti b α k)
    ((inInterlacedDualLattice_def α m P q k).1 hk)

/-- Exact Walsh character orthogonality for interlaced polynomial lattice point sets
(non-dual case). -/
theorem sum_walshMulti_interlacedPolyLatticePoint_of_not_mem {b α m s : ℕ} [Fact b.Prime]
    (hα : 1 ≤ α) {P : (ZMod b)[X]} (hP : P ≠ 0) (hdeg : P.natDegree = m)
    (q : Fin (α * s) → (ZMod b)[X]) (k : Fin s → ℕ)
    (hk : ¬ inInterlacedDualLattice α m P q k) :
    ∑ n ∈ Finset.range (b ^ m), walshMulti b k (interlacedPolyLatticePoint α m P q n) = 0 := by
  simp_rw [walshMulti_interlacedPolyLatticePoint hα]
  exact sum_walshMulti_polyLatticePoint_of_not_dvd hP hdeg q (deinterlaceMulti b α k)
    fun hdvd ↦ hk ((inInterlacedDualLattice_def α m P q k).2 hdvd)

/-- Exact Walsh character orthogonality for interlaced polynomial lattice point sets:
`∑_{n = 0}^{b^m - 1} walshMulti b k (interlacedPolyLatticePoint α m P q n)` equals `b ^ m` if
`k ∈ 𝒟_α^⊥(𝒮_{P, b, m, α s}(q))`, and `0` otherwise. -/
theorem sum_walshMulti_interlacedPolyLatticePoint {b α m s : ℕ} [Fact b.Prime]
    (hα : 1 ≤ α) {P : (ZMod b)[X]} (hP : P ≠ 0) (hdeg : P.natDegree = m)
    (q : Fin (α * s) → (ZMod b)[X]) (k : Fin s → ℕ)
    [Decidable (inInterlacedDualLattice α m P q k)] :
    ∑ n ∈ Finset.range (b ^ m), walshMulti b k (interlacedPolyLatticePoint α m P q n) =
      if inInterlacedDualLattice α m P q k then ((b ^ m : ℕ) : ℂ) else 0 := by
  by_cases hk : inInterlacedDualLattice α m P q k
  · rw [ite_eq_left_iff.2 fun hn ↦ absurd hk hn]
    exact sum_walshMulti_interlacedPolyLatticePoint_of_mem hα hP hdeg q k hk
  · rw [ite_eq_right_iff.2 fun hn ↦ absurd hn hk]
    exact sum_walshMulti_interlacedPolyLatticePoint_of_not_mem hα hP hdeg q k hk

/-! ### Non-vacuity and non-tautology witnesses -/

/-- Witness: over `ZMod 2`, with `P = X`, `m = 1`, `α = 2`, `s = 1`, and generating vector
`q = (1, 1)`, the dual lattice predicate `inInterlacedDualLattice` is neither tautologically true
nor vacuously false: `k = 0` belongs to it, while `k = 1` does not. -/
theorem exists_mem_and_not_mem_inInterlacedDualLattice :
    ∃ (q : Fin (2 * 1) → (ZMod 2)[X]) (k₁ k₂ : Fin 1 → ℕ),
      inInterlacedDualLattice 2 1 (Polynomial.X : (ZMod 2)[X]) q k₁ ∧
      ¬ inInterlacedDualLattice 2 1 (Polynomial.X : (ZMod 2)[X]) q k₂ := by
  refine ⟨fun _ ↦ 1, 0, fun _ ↦ 1, zero_inInterlacedDualLattice 2 1 _ _, ?_⟩
  rw [inInterlacedDualLattice_def]
  have hdl : digitLen 2 1 = 1 := by simp [digitLen_def]
  have hsum : ∑ idx : Fin (2 * 1),
      natToPoly 2 1 (deinterlaceMulti 2 2 (fun _ : Fin 1 ↦ 1) idx) * (1 : (ZMod 2)[X]) = 1 := by
    rw [Fin.sum_univ_two]
    have h0 : deinterlaceMulti 2 2 (fun _ : Fin 1 ↦ 1) 0 = 1 := by
      have hb := deinterlaceMulti_block (b := 2) (α := 2) (s := 1) (by omega)
        (fun _ : Fin 1 ↦ 1) 0 0
      simpa [deinterlaceNat_def, hdl, digit_def] using hb
    have h1 : deinterlaceMulti 2 2 (fun _ : Fin 1 ↦ 1) 1 = 0 := by
      have hb := deinterlaceMulti_block (b := 2) (α := 2) (s := 1) (by omega)
        (fun _ : Fin 1 ↦ 1) 0 1
      simpa [deinterlaceNat_def, hdl, digit_def] using hb
    rw [h0, h1, natToPoly_def, natToPoly_def]
    simp [digit_def]
  rw [hsum]
  intro hdvd
  have hdeg := Polynomial.natDegree_le_of_dvd hdvd one_ne_zero
  simp at hdeg

end QMC
