module

public import PaperLib.Computability.Complexity.IntPolyIrreducibility.Cert
public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Polynomial.Content

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Soundness of the Integer Polynomial Irreducibility Certificate Verifier

Proves that every dense integer coefficient list `cs` accepted by `checkIrredCert` represents a
nonconstant irreducible polynomial `Polynomial.ofCoeffList cs ∈ ℤ[X]`.

## Main results

- `PaperLib.Computability.IntPolyIrred.checkIrredCert_sound`: if `checkIrredCert (cs, cert) = true`,
  then `2 ≤ cs.length`, `cs.getLastD 0 ≠ 0`, and `Irreducible (Polynomial.ofCoeffList cs)`
  (using coefficient helpers such as `coeff_ofCoeffList_eq_zero_of_le`).

## References

- D. G. Cantor, *Irreducible polynomials with integral coefficients have succinct certificates*,
  Journal of Algorithms 2 (1981), no. 4, 385–392, `doi:10.1016/0196-6774(81)90036-5`.
- M. O. Rabin, *Probabilistic algorithms in finite fields*, SIAM J. Comput. 9 (1980), no. 2,
  273–280, `doi:10.1137/0209024`.
- A. K. Lenstra, H. W. Lenstra, Jr., and L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), no. 4, 515–534, `doi:10.1007/BF01457454`.
-/

public section

namespace PaperLib.Computability.IntPolyIrred

open Polynomial

/-! ### List-to-Polynomial Algebraic Correspondence -/

lemma getLastD_eq_getD_sub_one {α : Type*} (l : List α) (d : α) :
    l.getLastD d = l.getD (l.length - 1) d := by
  cases l with
  | nil => rfl
  | cons a t =>
    induction t generalizing a with
    | nil => simp
    | cons b t ih => simpa using ih b

lemma coeff_ofCoeffList_eq_zero_of_le (cs : List ℤ) {i : ℕ} (hi : cs.length ≤ i) :
    (ofCoeffList cs).coeff i = 0 := by
  rw [coeff_ofCoeffList, List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]

lemma natDegree_ofCoeffList_le (cs : List ℤ) : (ofCoeffList cs).natDegree ≤ cs.length - 1 := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
  exact coeff_ofCoeffList_eq_zero_of_le cs (by omega)

lemma natDegree_ofCoeffList_eq_of_getD_ne_zero {cs : List ℤ}
    (hlast : cs.getD (cs.length - 1) 0 ≠ 0) :
    (ofCoeffList cs).natDegree = cs.length - 1 ∧ ofCoeffList cs ≠ 0 := by
  have hc : (ofCoeffList cs).coeff (cs.length - 1) ≠ 0 := by
    rwa [coeff_ofCoeffList]
  have hne : ofCoeffList cs ≠ 0 := fun h0 ↦ by simp [h0] at hc
  exact ⟨le_antisymm (natDegree_ofCoeffList_le cs) (le_natDegree_of_ne_zero hc), hne⟩

lemma ofCoeffList_polyAdd (a b : List ℤ) :
    ofCoeffList (polyAdd a b) = ofCoeffList a + ofCoeffList b := by
  ext i
  rw [coeff_add, coeff_ofCoeffList, coeff_ofCoeffList, coeff_ofCoeffList]
  rw [polyAdd_def]
  by_cases hi : i < max a.length b.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl
  · have ha : a.length ≤ i := by omega
    have hb : b.length ≤ i := by omega
    simp [List.getD_eq_getElem?_getD, hi, ha, hb]

lemma ofCoeffList_polySub (a b : List ℤ) :
    ofCoeffList (polySub a b) = ofCoeffList a - ofCoeffList b := by
  ext i
  rw [coeff_sub, coeff_ofCoeffList, coeff_ofCoeffList, coeff_ofCoeffList]
  rw [polySub_def]
  by_cases hi : i < max a.length b.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl
  · have ha : a.length ≤ i := by omega
    have hb : b.length ≤ i := by omega
    simp [List.getD_eq_getElem?_getD, hi, ha, hb]

lemma ofCoeffList_polyScale (c : ℤ) (a : List ℤ) :
    ofCoeffList (polyScale c a) = C c * ofCoeffList a := by
  ext i
  rw [coeff_C_mul, coeff_ofCoeffList, coeff_ofCoeffList]
  rw [polyScale_def]
  by_cases hi : i < a.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  · have ha : a.length ≤ i := Nat.le_of_not_lt hi
    simp [List.getD_eq_getElem?_getD, ha]

private lemma list_sum_range_eq_finset_sum (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

lemma ofCoeffList_polyMul (a b : List ℤ) :
    ofCoeffList (polyMul a b) = ofCoeffList a * ofCoeffList b := by
  ext k
  rw [coeff_ofCoeffList, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (ofCoeffList a).coeff i * (ofCoeffList b).coeff j) k]
  rw [polyMul_def]
  by_cases hk : k < a.length + b.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
    simp only [Option.map_some, Option.getD_some, list_sum_range_eq_finset_sum, coeff_ofCoeffList]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
    symm
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    by_cases hia : i < a.length
    · have hib : b.length ≤ k - i := by omega
      rw [coeff_ofCoeffList_eq_zero_of_le b hib, mul_zero]
    · rw [coeff_ofCoeffList_eq_zero_of_le a (Nat.le_of_not_lt hia), zero_mul]

lemma ofCoeffList_one : ofCoeffList [1] = (1 : ℤ[X]) := by
  ext i
  cases i with
  | zero => simp [coeff_ofCoeffList]
  | succ i => simp [coeff_ofCoeffList, coeff_one]

lemma ofCoeffList_X : ofCoeffList [0, 1] = (X : ℤ[X]) := by
  ext i
  match i with
  | 0 => simp [coeff_ofCoeffList]
  | 1 => simp [coeff_ofCoeffList]
  | i + 2 => simp [coeff_ofCoeffList, coeff_X]

lemma polyEq_eq_true_iff (a b : List ℤ) :
    polyEq a b = true ↔ ofCoeffList a = ofCoeffList b := by
  rw [polyEq_def]
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h
    ext i
    rw [coeff_ofCoeffList, coeff_ofCoeffList]
    by_cases hi : i < max a.length b.length
    · exact h i hi
    · have ha : a.length ≤ i := by omega
      have hb : b.length ≤ i := by omega
      simp [List.getD_eq_getElem?_getD, ha, hb]
  · intro h i _
    have := congrArg (fun P : ℤ[X] ↦ P.coeff i) h
    simpa only [coeff_ofCoeffList] using this

lemma emod_toNat_eq_zero_iff {z : ℤ} {p : ℕ} (hp : 0 < p) :
    (z % (p : ℤ)).toNat = 0 ↔ (p : ℤ) ∣ z := by
  have hpz : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp
  have hnn : 0 ≤ z % (p : ℤ) := Int.emod_nonneg z (ne_of_gt hpz)
  rw [Int.dvd_iff_emod_eq_zero]
  omega

lemma polyEqModP_eq_true_iff (a b : List ℤ) {p : ℕ} (hp : 0 < p) :
    polyEqModP a b p = true ↔
      (ofCoeffList a).map (Int.castRingHom (ZMod p)) =
        (ofCoeffList b).map (Int.castRingHom (ZMod p)) := by
  rw [polyEqModP_def]
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, emod_toNat_eq_zero_iff hp]
  constructor
  · intro h
    ext i
    simp only [coeff_map, Int.coe_castRingHom, coeff_ofCoeffList]
    have hdvd : (p : ℤ) ∣ a.getD i 0 - b.getD i 0 := by
      by_cases hi : i < max a.length b.length
      · exact h i hi
      · have ha : a.length ≤ i := by omega
        have hb : b.length ≤ i := by omega
        simp [List.getD_eq_getElem?_getD, ha, hb]
    have hz : ((a.getD i 0 - b.getD i 0 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    rw [Int.cast_sub, sub_eq_zero] at hz
    exact hz
  · intro h i _
    have hi := congrArg (fun P : (ZMod p)[X] ↦ P.coeff i) h
    simp only [coeff_map, Int.coe_castRingHom, coeff_ofCoeffList] at hi
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact hi

lemma dotProd_eq_sum (a b : List ℤ) :
    dotProd a b = ∑ i ∈ Finset.range a.length, a.getD i 0 * b.getD i 0 := by
  rw [dotProd_def]
  exact list_sum_range_eq_finset_sum a.length _

/-! ### Primitivity and Primality Soundness -/

lemma isPrimitive_of_dotProd_eq_one {u cs : List ℤ} (_hlen : u.length = cs.length)
    (hdot : dotProd u cs = 1) : Polynomial.IsPrimitive (ofCoeffList cs) := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  have hr_dvd : ∀ i, r ∣ cs.getD i 0 := fun i ↦ by
    rcases hr with ⟨Q, hQ⟩
    have hc := congrArg (fun P : ℤ[X] ↦ P.coeff i) hQ
    rw [coeff_ofCoeffList, coeff_C_mul] at hc
    exact ⟨Q.coeff i, hc⟩
  have h1 : r ∣ 1 := by
    rw [← hdot, dotProd_eq_sum]
    refine Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_right (hr_dvd i) _
  exact isUnit_of_dvd_one h1

lemma natPrime_of_checkPrime {p : ℕ} (hp : checkPrime p = true) : Nat.Prime p := by
  rw [checkPrime_def] at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true] at hp
  rcases hp with ⟨hp2, hall⟩
  rw [Nat.prime_def_lt']
  refine ⟨hp2, fun m hm2 hmp hdvd ↦ ?_⟩
  rcases hall m hmp with hlt | hne
  · omega
  · exact hne (Nat.mod_eq_zero_of_dvd hdvd)

/-! ### Rabin Irreducibility Soundness -/

private lemma nat_bits_getD_eq_testBit (p j : ℕ) : p.bits.getD j false = p.testBit j := by
  induction p using Nat.binaryRec' generalizing j with
  | zero => simp
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h]
    cases j with
    | zero => simp
    | succ j =>
      rw [List.getD_cons_succ, Nat.testBit_bit_succ]
      exact ih j

private lemma mod_two_pow_succ (p j : ℕ) :
    p % 2 ^ (j + 1) = p % 2 ^ j + if p.testBit j then 2 ^ j else 0 := by
  have hdiv : p / 2 ^ j % 2 = if p.testBit j then 1 else 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (p / 2 ^ j) with h0 | h1
    · simp [h0]
    · simp [h1]
  have hpow : 2 ^ (j + 1) = 2 ^ j * 2 := by ring
  rw [hpow, Nat.mod_mul, hdiv]
  split_ifs <;> ring

private lemma mod_two_pow_bits_length (p : ℕ) : p % 2 ^ p.bits.length = p := by
  refine Nat.mod_eq_of_lt ?_
  induction p using Nat.binaryRec' with
  | zero => simp
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h, List.length_cons, pow_succ]
    cases b <;> simp [Nat.bit] <;> omega

private lemma irreducible_of_forall_isCoprime_X_pow_sub_X {p : ℕ} [Fact p.Prime]
    {f : (ZMod p)[X]} (hd : 0 < f.natDegree)
    (hcop : ∀ m, 1 ≤ m → m < f.natDegree → IsCoprime f (X ^ p ^ m - X)) :
    Irreducible f := by
  obtain ⟨a, hai, advd⟩ := exists_irreducible_of_natDegree_pos hd
  have ha_pos : 0 < a.natDegree := by
    have hne : a.natDegree ≠ 0 := fun h0 ↦
      hai.not_isUnit (isUnit_iff_degree_eq_zero.mpr (by
        rw [degree_eq_natDegree hai.ne_zero, h0]; rfl))
    omega
  refine (associated_of_dvd_of_natDegree_le advd (ne_zero_of_natDegree_gt hd) ?_).irreducible hai
  by_contra! hlt
  have hcard : Nat.card (ZMod p) = p := Nat.card_zmod p
  have hadvdX : a ∣ X ^ p ^ a.natDegree - X := by
    simpa only [hcard] using hai.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp dvd_rfl
  exact hai.not_isUnit ((hcop a.natDegree ha_pos hlt).isUnit_of_dvd' advd hadvdX)

lemma checkPowStep_sound {p : ℕ} (hp : 0 < p) {hk prev : List ℤ} {ps : PowStep}
    (hstep : checkPowStep p hk prev ps = true) :
    let φ := Int.castRingHom (ZMod p)
    let hbar := (ofCoeffList hk).map φ
    let π := Ideal.Quotient.mk (Ideal.span ({hbar} : Set (ZMod p)[X]))
    π (((ofCoeffList (ps.2.getD p.bits.length ([], [])).1).map φ)) =
      (π ((ofCoeffList prev).map φ)) ^ p := by
  intro φ hbar π
  rw [checkPowStep_def] at hstep
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hstep
  rcases hstep with ⟨⟨⟨⟨hsqLen, haccLen⟩, hsq0⟩, hacc0⟩, hall⟩
  rw [polyEqModP_eq_true_iff _ _ hp] at hsq0 hacc0
  have hsq_pow : ∀ j < p.bits.length,
      π ((ofCoeffList (ps.1.getD j ([], [])).1).map φ) =
        (π ((ofCoeffList prev).map φ)) ^ (2 ^ j) := by
    intro j hj
    induction j with
    | zero =>
      simp only [pow_zero, pow_one]
      exact congrArg π hsq0
    | succ j ih =>
      have hjlt : j < p.bits.length := by omega
      have hbody := (hall j hjlt).1
      simp only [hj, ↓reduceIte] at hbody
      rw [polyEqModP_eq_true_iff _ _ hp, ofCoeffList_polyMul, ofCoeffList_polyAdd,
        ofCoeffList_polyMul, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_mul] at hbody
      have hq : π ((ofCoeffList (ps.1.getD j ([], [])).1).map φ *
          (ofCoeffList (ps.1.getD j ([], [])).1).map φ) =
          π ((ofCoeffList (ps.1.getD (j + 1) ([], [])).1).map φ) := by
        rw [hbody, map_add, map_mul]
        have hzero : π hbar = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton hbar))
        rw [hzero, mul_zero, add_zero]
      rw [← hq, map_mul, ih hjlt, ← pow_add]
      congr 1
      ring
  have hacc_pow : ∀ j ≤ p.bits.length,
      π ((ofCoeffList (ps.2.getD j ([], [])).1).map φ) =
        (π ((ofCoeffList prev).map φ)) ^ (p % 2 ^ j) := by
    intro j hj
    induction j with
    | zero =>
      simp only [pow_zero, Nat.mod_one, pow_zero]
      rw [hacc0, ofCoeffList_one, Polynomial.map_one, map_one]
    | succ j ih =>
      have hjlt : j < p.bits.length := by omega
      have hbody := (hall j hjlt).2
      rw [polyEqModP_eq_true_iff _ _ hp, ofCoeffList_polyAdd, ofCoeffList_polyMul,
        Polynomial.map_add, Polynomial.map_mul] at hbody
      have hzero : π hbar = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton hbar))
      have hq : π ((ofCoeffList (ps.2.getD (j + 1) ([], [])).1).map φ) =
          π ((ofCoeffList (if p.bits.getD j false then
            polyMul (ps.2.getD j ([], [])).1 (ps.1.getD j ([], [])).1
          else (ps.2.getD j ([], [])).1)).map φ) := by
        rw [← add_zero (π _), ← mul_zero (π _), ← hzero, ← map_mul, ← map_add, ← hbody]
      rw [hq, nat_bits_getD_eq_testBit, mod_two_pow_succ]
      split_ifs with hbit
      · rw [ofCoeffList_polyMul, Polynomial.map_mul, map_mul, ih (by omega), hsq_pow j hjlt,
          ← pow_add]
      · rw [ih (by omega), add_zero]
  have hfin := hacc_pow p.bits.length le_rfl
  rwa [mod_two_pow_bits_length] at hfin

lemma irreducible_mod_p_of_checkRabin {p : ℕ} (hp : Nat.Prime p) {hk : List ℤ}
    (h2 : 2 ≤ hk.length) (hmon : hk.getD (hk.length - 1) 0 = 1)
    {rabin : List RabinStep} (hrab : checkRabin p hk rabin = true) :
    let φ := Int.castRingHom (ZMod p)
    Irreducible ((ofCoeffList hk).map φ) ∧
      ((ofCoeffList hk).map φ).natDegree = hk.length - 1 ∧
      ((ofCoeffList hk).map φ).Monic := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro φ
  set h := ofCoeffList hk
  set hbar := h.map φ
  have hdeg_h : h.natDegree = hk.length - 1 :=
    (natDegree_ofCoeffList_eq_of_getD_ne_zero (by rw [hmon]; decide)).1
  have hmon_h : h.Monic := by
    rw [Monic, leadingCoeff, hdeg_h, coeff_ofCoeffList, hmon]
  have hmon_bar : hbar.Monic := hmon_h.map φ
  have hdeg_bar : hbar.natDegree = hk.length - 1 := by
    rw [hmon_h.natDegree_map, hdeg_h]
  refine ⟨?_, hdeg_bar, hmon_bar⟩
  rw [checkRabin_def] at hrab
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hrab
  rcases hrab with ⟨hrlen, hall⟩
  set π := Ideal.Quotient.mk (Ideal.span ({hbar} : Set (ZMod p)[X]))
  have hgm_pow : ∀ m < hk.length - 1 - 1,
      π ((ofCoeffList
          ((rabin.getD m (([], []), ([], []))).1.2.getD p.bits.length ([], [])).1).map φ) =
        (π X) ^ (p ^ (m + 1)) := by
    intro m hm
    induction m with
    | zero =>
      have hst := checkPowStep_sound hp.pos (hall 0 hm).1
      simp only [↓reduceIte, ofCoeffList_X, Polynomial.map_X] at hst
      simpa only [zero_add, pow_one] using hst
    | succ m ih =>
      have hst := checkPowStep_sound hp.pos (hall (m + 1) hm).1
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel] at hst
      rw [hst, ih (by omega), ← pow_mul, ← pow_succ]
  refine irreducible_of_forall_isCoprime_X_pow_sub_X (by omega) fun m hm1 hmlt ↦ ?_
  have hm' : m - 1 < hk.length - 1 - 1 := by omega
  have hbez := (hall (m - 1) hm').2
  rw [polyEqModP_eq_true_iff _ _ hp.pos, ofCoeffList_polyAdd, ofCoeffList_polyMul,
    ofCoeffList_polyMul, ofCoeffList_polySub, ofCoeffList_X, ofCoeffList_one,
    Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_one] at hbez
  set step := rabin.getD (m - 1) (([], []), ([], []))
  set gm := (ofCoeffList (step.1.2.getD p.bits.length ([], [])).1).map φ
  have hgm : π gm = (π X) ^ (p ^ m) := by
    have := hgm_pow (m - 1) hm'
    rwa [Nat.sub_add_cancel hm1] at this
  have hsub_mem : gm - X ^ p ^ m ∈ Ideal.span ({hbar} : Set (ZMod p)[X]) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, hgm, sub_self]
  rcases Ideal.mem_span_singleton.mp hsub_mem with ⟨q, hq⟩
  have hgm_eq : gm = X ^ p ^ m + hbar * q := eq_add_of_sub_eq' hq
  refine ⟨(ofCoeffList step.2.1).map φ + (ofCoeffList step.2.2).map φ * q,
    (ofCoeffList step.2.2).map φ, ?_⟩
  calc ((ofCoeffList step.2.1).map φ + (ofCoeffList step.2.2).map φ * q) * hbar +
        (ofCoeffList step.2.2).map φ * (X ^ p ^ m - X)
      = (ofCoeffList step.2.1).map φ * hbar +
          (ofCoeffList step.2.2).map φ * (X ^ p ^ m + hbar * q - X) := by ring
    _ = (ofCoeffList step.2.1).map φ * hbar + (ofCoeffList step.2.2).map φ * (gm - X) := by
          rw [hgm_eq]
    _ = 1 := hbez

/-! ### Cauchy Root Bound and Factor $\ell^2$-Norm Bound -/

private noncomputable def polyL1Norm (f : ℂ[X]) : ℝ :=
  ∑ i ∈ Finset.range (f.natDegree + 1), ‖f.coeff i‖

private lemma polyL1Norm_C (c : ℂ) : polyL1Norm (C c) = ‖c‖ := by
  simp [polyL1Norm]

private lemma polyL1Norm_mul_X_sub_C_le (f : ℂ[X]) (z : ℂ) :
    polyL1Norm (f * (X - C z)) ≤ (1 + ‖z‖) * polyL1Norm f := by
  unfold polyL1Norm
  have hdeg : (f * (X - C z)).natDegree ≤ f.natDegree + 1 :=
    natDegree_mul_le.trans (by simp)
  have hsum_le : ∑ i ∈ Finset.range ((f * (X - C z)).natDegree + 1),
        ‖(f * (X - C z)).coeff i‖ ≤
      ∑ i ∈ Finset.range (f.natDegree + 2), ‖(f * (X - C z)).coeff i‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ ↦ norm_nonneg _
  refine hsum_le.trans ?_
  have hcoeff : ∀ i : ℕ, ‖(f * (X - C z)).coeff i‖ ≤
      (if i = 0 then 0 else ‖f.coeff (i - 1)‖) + ‖z‖ * ‖f.coeff i‖ := fun i ↦ by
    rw [mul_sub, coeff_sub]
    cases i with
    | zero =>
      simp [mul_comm]
    | succ i =>
      rw [coeff_mul_X, coeff_mul_C]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, mul_comm ‖f.coeff (i + 1)‖]
      simp
  calc ∑ i ∈ Finset.range (f.natDegree + 2), ‖(f * (X - C z)).coeff i‖
      ≤ ∑ i ∈ Finset.range (f.natDegree + 2),
          ((if i = 0 then 0 else ‖f.coeff (i - 1)‖) + ‖z‖ * ‖f.coeff i‖) :=
        Finset.sum_le_sum fun i _ ↦ hcoeff i
    _ = (∑ i ∈ Finset.range (f.natDegree + 2), if i = 0 then 0 else ‖f.coeff (i - 1)‖) +
        ‖z‖ * ∑ i ∈ Finset.range (f.natDegree + 2), ‖f.coeff i‖ := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = (∑ i ∈ Finset.range (f.natDegree + 1), ‖f.coeff i‖) +
        ‖z‖ * (∑ i ∈ Finset.range (f.natDegree + 1), ‖f.coeff i‖) := by
        congr 1
        · rw [Finset.sum_range_succ']
          simp
        · congr 1
          rw [Finset.sum_range_succ, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _),
            norm_zero, add_zero]
    _ = (1 + ‖z‖) * ∑ i ∈ Finset.range (f.natDegree + 1), ‖f.coeff i‖ := by ring

private lemma polyL1Norm_C_mul_prod_le (c : ℂ) (s : Multiset ℂ) (R : ℝ) (hR : 0 ≤ R)
    (hs : ∀ z ∈ s, ‖z‖ ≤ R) :
    polyL1Norm (C c * (s.map fun z ↦ X - C z).prod) ≤ ‖c‖ * (1 + R) ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [polyL1Norm_C]
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    have hmul : C c * ((X - C a) * (t.map fun z ↦ X - C z).prod) =
        (C c * (t.map fun z ↦ X - C z).prod) * (X - C a) := by ring
    rw [hmul, pow_succ]
    have ha : ‖a‖ ≤ R := hs a (Multiset.mem_cons_self a t)
    have ht := ih fun z hz ↦ hs z (Multiset.mem_cons_of_mem hz)
    have h1 := polyL1Norm_mul_X_sub_C_le (C c * (t.map fun z ↦ X - C z).prod) a
    have hnn : 0 ≤ polyL1Norm (C c * (t.map fun z ↦ X - C z).prod) :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    calc polyL1Norm ((C c * (t.map fun z ↦ X - C z).prod) * (X - C a))
        ≤ (1 + ‖a‖) * polyL1Norm (C c * (t.map fun z ↦ X - C z).prod) := h1
      _ ≤ (1 + R) * (‖c‖ * (1 + R) ^ t.card) :=
        mul_le_mul (by linarith) ht hnn (by linarith)
      _ = ‖c‖ * ((1 + R) ^ t.card * (1 + R)) := by ring

private lemma heightBound_eq_sum_natAbs (cs : List ℤ) :
    heightBound cs = (∑ i ∈ Finset.range cs.length, (cs.getD i 0).natAbs : ℕ) + 1 := by
  rw [heightBound_def]
  suffices h : (cs.map fun z ↦ (z.natAbs : ℤ)).sum =
      ((∑ i ∈ Finset.range cs.length, (cs.getD i 0).natAbs : ℕ) : ℤ) by
    rw [h]
  rw [Nat.cast_sum, ← list_sum_range_eq_finset_sum]
  congr 1
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.getElem_map, List.getElem_range]
  have hi' : i < cs.length := by simpa using hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]

private lemma norm_root_lt_heightBound {cs : List ℤ} (h2 : 2 ≤ cs.length)
    (hlast : cs.getD (cs.length - 1) 0 ≠ 0) {z : ℂ}
    (hz : ((ofCoeffList cs).map (Int.castRingHom ℂ)).eval z = 0) :
    ‖z‖ ≤ (heightBound cs : ℝ) := by
  set P := ofCoeffList cs
  set d := cs.length - 1
  have hdeg : P.natDegree = d := (natDegree_ofCoeffList_eq_of_getD_ne_zero hlast).1
  have hH_ge : (2 : ℝ) ≤ (heightBound cs : ℝ) := by
    rw [heightBound_eq_sum_natAbs]
    have hlast_pos : 1 ≤ (cs.getD d 0).natAbs := Int.natAbs_pos.mpr hlast
    have hmem : d ∈ Finset.range cs.length := Finset.mem_range.mpr (by omega)
    have hle : (cs.getD d 0).natAbs ≤ ∑ i ∈ Finset.range cs.length, (cs.getD i 0).natAbs :=
      Finset.single_le_sum (f := fun i ↦ (cs.getD i 0).natAbs) (fun _ _ ↦ Nat.zero_le _) hmem
    have : 2 ≤ (∑ i ∈ Finset.range cs.length, (cs.getD i 0).natAbs) + 1 := by omega
    exact_mod_cast this
  by_contra hlt
  push Not at hlt
  have hz1 : 1 ≤ ‖z‖ := by linarith
  have heval : (P.map (Int.castRingHom ℂ)).eval z =
      ∑ i ∈ Finset.range (d + 1), (P.coeff i : ℂ) * z ^ i := by
    rw [eval_eq_sum_range, natDegree_map_eq_of_injective (RingHom.injective_int _) P, hdeg]
    simp only [coeff_map, Int.coe_castRingHom]
  rw [heval, Finset.sum_range_succ] at hz
  have htop : (P.coeff d : ℂ) * z ^ d = -∑ i ∈ Finset.range d, (P.coeff i : ℂ) * z ^ i :=
    eq_neg_of_add_eq_zero_right hz
  have hnorm_top : ‖z‖ ^ d ≤ ‖(P.coeff d : ℂ) * z ^ d‖ := by
    rw [norm_mul, norm_pow, Complex.norm_intCast]
    have hcd : (1 : ℝ) ≤ |(P.coeff d : ℝ)| := by
      have : 1 ≤ (cs.getD d 0).natAbs := Int.natAbs_pos.mpr hlast
      rw [coeff_ofCoeffList, ← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast this
    calc ‖z‖ ^ d = 1 * ‖z‖ ^ d := (one_mul _).symm
      _ ≤ |(P.coeff d : ℝ)| * ‖z‖ ^ d :=
        mul_le_mul_of_nonneg_right hcd (pow_nonneg (norm_nonneg _) _)
  have hnorm_low : ‖∑ i ∈ Finset.range d, (P.coeff i : ℂ) * z ^ i‖ < ‖z‖ ^ d := by
    have htri : ‖∑ i ∈ Finset.range d, (P.coeff i : ℂ) * z ^ i‖ ≤
        ∑ i ∈ Finset.range d, ‖(P.coeff i : ℂ)‖ * ‖z‖ ^ i := by
      refine (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [norm_mul, norm_pow]
    have hpow_le : ∑ i ∈ Finset.range d, ‖(P.coeff i : ℂ)‖ * ‖z‖ ^ i ≤
        (∑ i ∈ Finset.range d, ‖(P.coeff i : ℂ)‖) * ‖z‖ ^ (d - 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 (by omega)) (norm_nonneg _)
    have hsum_lt : ∑ i ∈ Finset.range d, ‖(P.coeff i : ℂ)‖ < (heightBound cs : ℝ) := by
      rw [heightBound_eq_sum_natAbs]
      have hsub : ∑ i ∈ Finset.range d, |(cs.getD i 0 : ℝ)| ≤
          ∑ i ∈ Finset.range cs.length, |(cs.getD i 0 : ℝ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ ↦
          abs_nonneg _
      have heq : ∑ i ∈ Finset.range d, ‖(P.coeff i : ℂ)‖ =
          ∑ i ∈ Finset.range d, |(cs.getD i 0 : ℝ)| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [coeff_ofCoeffList, Complex.norm_intCast]
      rw [heq]
      push_cast
      linarith
    have hpos : 0 < ‖z‖ ^ (d - 1) := pow_pos (by linarith) _
    have hmul_lt : (∑ i ∈ Finset.range d, ‖(P.coeff i : ℂ)‖) * ‖z‖ ^ (d - 1) <
        ‖z‖ * ‖z‖ ^ (d - 1) :=
      mul_lt_mul_of_pos_right (hsum_lt.trans hlt) hpos
    have hzd : ‖z‖ * ‖z‖ ^ (d - 1) = ‖z‖ ^ d := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
    linarith
  rw [htop, norm_neg] at hnorm_top
  linarith

lemma sum_sq_coeff_dvd_le {cs : List ℤ} (h2 : 2 ≤ cs.length)
    (hlast : cs.getD (cs.length - 1) 0 ≠ 0) {A : ℤ[X]} (hAdvd : A ∣ ofCoeffList cs)
    (hAdeg : A.natDegree < cs.length - 1) :
    ∑ i ∈ Finset.range (cs.length - 1), (A.coeff i) ^ 2 ≤
      (heightBound cs + 1) ^ (2 * (cs.length - 1)) := by
  set P := ofCoeffList cs
  set d := cs.length - 1
  set H := heightBound cs
  have hPne : P ≠ 0 := (natDegree_ofCoeffList_eq_of_getD_ne_zero hlast).2
  have hAne : A ≠ 0 := fun h0 ↦
    hPne (by rcases hAdvd with ⟨B, hB⟩; rw [h0, zero_mul] at hB; exact hB)
  set AC : ℂ[X] := A.map (Int.castRingHom ℂ)
  set PC : ℂ[X] := P.map (Int.castRingHom ℂ)
  have hAC_ne : AC ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hAne
  have hAC_split : AC.Splits := IsAlgClosed.splits AC
  have hAC_eq : AC = C AC.leadingCoeff * (AC.roots.map fun z ↦ X - C z).prod :=
    hAC_split.eq_prod_roots
  have hroots_le : ∀ z ∈ AC.roots, ‖z‖ ≤ (H : ℝ) := fun z hz ↦ by
    have hAz : AC.eval z = 0 := (mem_roots hAC_ne).mp hz
    have hPz : PC.eval z = 0 := by
      rcases hAdvd with ⟨B, hB⟩
      have hBC : PC = AC * B.map (Int.castRingHom ℂ) := by
        simp [PC, AC, hB, Polynomial.map_mul]
      rw [hBC, eval_mul, hAz, zero_mul]
    exact norm_root_lt_heightBound h2 hlast hPz
  have hH_nonneg : (0 : ℝ) ≤ (H : ℝ) := by
    rw [show H = heightBound cs from rfl, heightBound_eq_sum_natAbs]
    positivity
  have hl1_AC : polyL1Norm AC ≤ ‖AC.leadingCoeff‖ * (1 + (H : ℝ)) ^ AC.natDegree := by
    have h1 := polyL1Norm_C_mul_prod_le AC.leadingCoeff AC.roots (H : ℝ) hH_nonneg hroots_le
    rw [← hAC_eq, ← hAC_split.natDegree_eq_card_roots] at h1
    exact h1
  have hlc_le : ‖AC.leadingCoeff‖ ≤ (H : ℝ) := by
    have hlc_dvd : A.leadingCoeff ∣ P.leadingCoeff := by
      rcases hAdvd with ⟨B, hB⟩
      exact ⟨B.leadingCoeff, by rw [hB, leadingCoeff_mul]⟩
    have hPlc_ne : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hPne
    have hAlc_abs : A.leadingCoeff.natAbs ≤ P.leadingCoeff.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hPlc_ne) (Int.natAbs_dvd_natAbs.mpr hlc_dvd)
    have hPlc_le : P.leadingCoeff.natAbs ≤ (heightBound cs).toNat := by
      have hdegP : P.natDegree = d := (natDegree_ofCoeffList_eq_of_getD_ne_zero hlast).1
      rw [leadingCoeff, hdegP, coeff_ofCoeffList, heightBound_eq_sum_natAbs]
      have hmem : d ∈ Finset.range cs.length := Finset.mem_range.mpr (by omega)
      have hsingle := Finset.single_le_sum (f := fun i ↦ (cs.getD i 0).natAbs)
        (fun _ _ ↦ Nat.zero_le _) hmem
      have htoNat : (((∑ i ∈ Finset.range cs.length, (cs.getD i 0).natAbs : ℕ) : ℤ) + 1).toNat =
          (∑ i ∈ Finset.range cs.length, (cs.getD i 0).natAbs) + 1 := by omega
      rw [htoNat]
      omega
    have hAC_lc : AC.leadingCoeff = (A.leadingCoeff : ℂ) :=
      leadingCoeff_map_of_injective (RingHom.injective_int (Int.castRingHom ℂ)) A
    rw [hAC_lc, Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    have hH_nn : (0 : ℤ) ≤ heightBound cs := by rw [heightBound_eq_sum_natAbs]; positivity
    have hH_nat : (H : ℝ) = ((heightBound cs).toNat : ℝ) := by
      rw [show H = heightBound cs from rfl, ← Int.cast_natCast, Int.toNat_of_nonneg hH_nn]
    rw [hH_nat]
    exact_mod_cast hAlc_abs.trans hPlc_le
  have hdeg_AC : AC.natDegree = A.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) _
  have hl1_le_pow : polyL1Norm AC ≤ ((H + 1 : ℤ) : ℝ) ^ d := by
    have h1H : (1 + (H : ℝ)) = ((H + 1 : ℤ) : ℝ) := by push_cast; ring
    have hH1_ge1 : (1 : ℝ) ≤ ((H + 1 : ℤ) : ℝ) := by linarith
    calc polyL1Norm AC ≤ ‖AC.leadingCoeff‖ * (1 + (H : ℝ)) ^ AC.natDegree := hl1_AC
      _ ≤ (H : ℝ) * ((H + 1 : ℤ) : ℝ) ^ A.natDegree := by
        rw [h1H, hdeg_AC]
        exact mul_le_mul_of_nonneg_right hlc_le (pow_nonneg (by linarith) _)
      _ ≤ ((H + 1 : ℤ) : ℝ) * ((H + 1 : ℤ) : ℝ) ^ (d - 1) := by
        refine mul_le_mul (by push_cast; linarith)
          (pow_le_pow_right₀ hH1_ge1 (by omega)) (pow_nonneg (by linarith) _) (by linarith)
      _ = ((H + 1 : ℤ) : ℝ) ^ d := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
  have hsq_real : (∑ i ∈ Finset.range d, ((A.coeff i : ℝ) ^ 2)) ≤ (polyL1Norm AC) ^ 2 := by
    have h1 : ∑ i ∈ Finset.range d, ((A.coeff i : ℝ) ^ 2) ≤
        (∑ i ∈ Finset.range d, |(A.coeff i : ℝ)|) ^ 2 := by
      have hsq : ∀ i, (A.coeff i : ℝ) ^ 2 = |(A.coeff i : ℝ)| ^ 2 := fun i ↦ (sq_abs _).symm
      simp_rw [hsq]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
    have h2' : ∑ i ∈ Finset.range d, |(A.coeff i : ℝ)| ≤ polyL1Norm AC := by
      unfold polyL1Norm
      rw [hdeg_AC]
      have hsub : ∑ i ∈ Finset.range d, |(A.coeff i : ℝ)| =
          ∑ i ∈ Finset.range (A.natDegree + 1), |(A.coeff i : ℝ)| := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi ↦ ?_
        rw [Finset.mem_range] at hi
        rw [coeff_eq_zero_of_natDegree_lt (by omega), Int.cast_zero, abs_zero]
      rw [hsub]
      refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      simp [AC, Complex.norm_intCast]
    exact h1.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) h2' 2)
  have hfinal_real : ((∑ i ∈ Finset.range d, (A.coeff i) ^ 2 : ℤ) : ℝ) ≤
      (((H + 1) ^ (2 * d) : ℤ) : ℝ) := by
    push_cast
    calc ∑ i ∈ Finset.range d, (A.coeff i : ℝ) ^ 2
        ≤ (polyL1Norm AC) ^ 2 := hsq_real
      _ ≤ (((H + 1 : ℤ) : ℝ) ^ d) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hl1_le_pow 2
      _ = ((H : ℝ) + 1) ^ (2 * d) := by push_cast; rw [← pow_mul, mul_comm d 2]
  exact_mod_cast hfinal_real

/-! ### Hensel Lift Membership in Lattice and Orthogonal Lower-Bound Soundness -/

private lemma dvd_mod_pow_of_hensel {P h q r s t w A B : ℤ[X]} {p k : ℕ}
    (hp : Nat.Prime p) (hk1 : 1 ≤ k) (hP : P = h * q + C ((p : ℤ) ^ k) * r)
    (hbez : s * h + t * q = 1 + C (p : ℤ) * w)
    (hAB : P = A * B)
    (hIrred : Irreducible (h.map (Int.castRingHom (ZMod p))))
    (hdiv : h.map (Int.castRingHom (ZMod p)) ∣ A.map (Int.castRingHom (ZMod p))) :
    h.map (Int.castRingHom (ZMod (p ^ k))) ∣ A.map (Int.castRingHom (ZMod (p ^ k))) := by
  let _ : Fact p.Prime := ⟨hp⟩
  set φp := Int.castRingHom (ZMod p)
  set φpk := Int.castRingHom (ZMod (p ^ k))
  have hcop_hq : IsCoprime (h.map φp) (q.map φp) := by
    refine ⟨s.map φp, t.map φp, ?_⟩
    have := congrArg (Polynomial.map φp) hbez
    simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] using this
  have hB_dvd_q : B.map φp ∣ q.map φp := by
    rcases hdiv with ⟨u, hu⟩
    have hPmod : h.map φp * q.map φp = h.map φp * (u * B.map φp) := by
      have h1 : P.map φp = h.map φp * q.map φp := by
        have hpk0 : φp ((p : ℤ) ^ k) = 0 := by
          simp [φp, zero_pow (by omega : k ≠ 0)]
        have := congrArg (Polynomial.map φp) hP
        rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
          hpk0, C_0, zero_mul, add_zero] at this
        exact this
      have h2 : P.map φp = A.map φp * B.map φp := by rw [hAB, Polynomial.map_mul]
      rw [← h1, h2, hu, mul_assoc]
    have hq_eq : q.map φp = u * B.map φp := mul_left_cancel₀ hIrred.ne_zero hPmod
    exact ⟨u, by rw [hq_eq, mul_comm]⟩
  have hcop_hB : IsCoprime (h.map φp) (B.map φp) := by
    rcases hcop_hq with ⟨a, b, hab⟩
    rcases hB_dvd_q with ⟨u, hu⟩
    exact ⟨a, b * u, by rw [← hab, hu]; ring⟩
  rcases hcop_hB with ⟨uBar, vBar, huvBar⟩
  obtain ⟨u, hu⟩ := Polynomial.map_surjective φp (ZMod.intCast_surjective) uBar
  obtain ⟨v, hv⟩ := Polynomial.map_surjective φp (ZMod.intCast_surjective) vBar
  have hdiff0 : (1 - (u * h + v * B)).map φp = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_mul, hu, hv, huvBar, sub_self]
  have hdvd_p : ∀ i, (p : ℤ) ∣ (1 - (u * h + v * B)).coeff i := fun i ↦ by
    have hc := congrArg (fun F : (ZMod p)[X] ↦ F.coeff i) hdiff0
    rw [coeff_map, Int.coe_castRingHom, coeff_zero] at hc
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hc
  let z : ℤ[X] :=
    ∑ i ∈ (1 - (u * h + v * B)).support, monomial i ((1 - (u * h + v * B)).coeff i / p)
  have hz_eq : C (p : ℤ) * z = 1 - (u * h + v * B) := by
    ext i
    rw [coeff_C_mul, show z.coeff i = (lcoeff ℤ i) z from rfl, map_sum]
    simp only [lcoeff_apply, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq]
    split_ifs with hi
    · exact Int.mul_ediv_cancel' (hdvd_p i)
    · rw [mul_zero]; exact (notMem_support_iff.mp hi).symm
  have huv_eq : u * h + v * B = 1 - C (p : ℤ) * z := by
    have := congrArg (fun F ↦ 1 - F) hz_eq
    simpa using this.symm
  let S : ℤ[X] := ∑ i ∈ Finset.range k, (C (p : ℤ) * z) ^ i
  have hgeom : (1 - C (p : ℤ) * z) * S = 1 - (C (p : ℤ) * z) ^ k := by
    have := geom_sum_mul (C (p : ℤ) * z) k
    have hneg : (1 - C (p : ℤ) * z) * S = -(S * (C (p : ℤ) * z - 1)) := by ring
    rw [hneg, show S = ∑ i ∈ Finset.range k, (C (p : ℤ) * z) ^ i from rfl, this]
    ring
  have hA_ident : A = (u * A * S + v * S * q) * h + C ((p : ℤ) ^ k) * (A * z ^ k + v * S * r) := by
    have h1 : A = A * (C (p : ℤ) * z) ^ k + A * ((1 - C (p : ℤ) * z) * S) := by
      rw [hgeom]; ring
    rw [← huv_eq] at h1
    calc A = A * (C (p : ℤ) * z) ^ k + A * ((u * h + v * B) * S) := h1
      _ = A * (C ((p : ℤ) ^ k) * z ^ k) + (u * A * S) * h + (v * S) * (A * B) := by
          rw [mul_pow, ← map_pow]; ring
      _ = A * (C ((p : ℤ) ^ k) * z ^ k) + (u * A * S) * h +
            (v * S) * (h * q + C ((p : ℤ) ^ k) * r) := by
          rw [← hAB, hP]
      _ = (u * A * S + v * S * q) * h + C ((p : ℤ) ^ k) * (A * z ^ k + v * S * r) := by ring
  refine ⟨(u * A * S + v * S * q).map φpk, ?_⟩
  have hpk0 : φpk ((p : ℤ) ^ k) = 0 := by
    change (((p : ℤ) ^ k : ℤ) : ZMod (p ^ k)) = 0
    rw [← Nat.cast_pow, Int.cast_natCast, ZMod.natCast_self]
  have hmap := congrArg (Polynomial.map φpk) hA_ident
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, hpk0,
    C_0, zero_mul, add_zero, mul_comm] at hmap
  exact hmap

private lemma mem_lattice_of_dvd_mod_pow {hk : List ℤ} {A : ℤ[X]} {d l p k : ℕ}
    (hp2 : 2 ≤ p) (hk1 : 1 ≤ k) (hl1 : 1 ≤ l) (hld : l < d) (hhkLen : hk.length = l + 1)
    (hmon : hk.getD l 0 = 1) (hAdeg : A.natDegree < d)
    (hdvd : (ofCoeffList hk).map (Int.castRingHom (ZMod (p ^ k))) ∣
      A.map (Int.castRingHom (ZMod (p ^ k)))) :
    ∃ c : Fin d → ℤ, ∀ j : Fin d,
      A.coeff j.val = ∑ i : Fin d, c i * b0Entry l ((p : ℤ) ^ k) hk i.val j.val := by
  have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ (by omega) (by omega)
  let _ : Fact (1 < p ^ k) := ⟨hpk_gt1⟩
  set h := ofCoeffList hk
  have hdeg_h : h.natDegree = l :=
    ((natDegree_ofCoeffList_eq_of_getD_ne_zero (cs := hk)
      (by rw [hhkLen, Nat.add_sub_cancel, hmon]; decide)).1).trans (by omega)
  have hmon_h : h.Monic := by
    rw [Monic, leadingCoeff, hdeg_h, coeff_ofCoeffList, hmon]
  set Q := A /ₘ h
  set R := A %ₘ h
  have hdivMod : R + h * Q = A := modByMonic_add_div A h
  have hRdeg : R.degree < h.degree := degree_modByMonic_lt A hmon_h
  have hRnat_lt : R ≠ 0 → R.natDegree < l := fun hR0 ↦ by
    rw [← hdeg_h]
    exact natDegree_lt_natDegree hR0 hRdeg
  have hRnat : ∀ j ≥ l, R.coeff j = 0 := fun j hj ↦ by
    by_cases hR0 : R = 0
    · simp [hR0]
    · exact coeff_eq_zero_of_natDegree_lt ((hRnat_lt hR0).trans_le hj)
  have hQnat : ∀ j ≥ d - l, Q.coeff j = 0 := fun j hj ↦ by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · have hdegHQ : (h * Q).natDegree = l + Q.natDegree := by
        rw [hmon_h.natDegree_mul' hQ0, hdeg_h]
      have hA_eq : h * Q = A - R := eq_sub_of_add_eq' hdivMod
      have hle : (h * Q).natDegree ≤ max A.natDegree R.natDegree := by
        rw [hA_eq]; exact natDegree_sub_le A R
      have hRle : R.natDegree < l := by
        by_cases hR0 : R = 0
        · simp [hR0]; omega
        · exact hRnat_lt hR0
      have hQlt : Q.natDegree < d - l := by omega
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  set φ := Int.castRingHom (ZMod (p ^ k))
  have hR_mod0 : R.map φ = 0 := by
    have hdvdR : h.map φ ∣ R.map φ := by
      have h1 : R.map φ = A.map φ - h.map φ * Q.map φ := by
        have := congrArg (Polynomial.map φ) (eq_sub_of_add_eq hdivMod)
        simpa [Polynomial.map_sub, Polynomial.map_mul] using this
      rw [h1]
      exact dvd_sub hdvd (dvd_mul_right _ _)
    by_contra hne
    rcases hdvdR with ⟨u, hu⟩
    have hu0 : u ≠ 0 := fun h0 ↦ hne (by rw [h0, mul_zero] at hu; exact hu)
    have hmon_bar : (h.map φ).Monic := hmon_h.map φ
    have hdeg_bar : (h.map φ).natDegree = l := by rw [hmon_h.natDegree_map, hdeg_h]
    have hdegR : (R.map φ).natDegree = l + u.natDegree := by
      rw [hu, hmon_bar.natDegree_mul' hu0, hdeg_bar]
    have hlt : (R.map φ).natDegree < l := by
      have hle : (R.map φ).natDegree ≤ R.natDegree := natDegree_map_le
      by_cases hR0 : R = 0
      · exact absurd (by simp [hR0]) hne
      · exact hle.trans_lt (hRnat_lt hR0)
    omega
  have hRdvd : ∀ i, ((p : ℤ) ^ k) ∣ R.coeff i := fun i ↦ by
    have hc := congrArg (fun F : (ZMod (p ^ k))[X] ↦ F.coeff i) hR_mod0
    rw [coeff_map, Int.coe_castRingHom, coeff_zero] at hc
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (R.coeff i) (p ^ k)).mp hc
    simpa [Nat.cast_pow] using this
  let c : Fin d → ℤ := fun i ↦
    if i.val < l then R.coeff i.val / (p : ℤ) ^ k else Q.coeff (i.val - l)
  refine ⟨c, fun j ↦ ?_⟩
  rw [← hdivMod, coeff_add, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ h.coeff a * Q.coeff b) j.val]
  have hsum_split : ∑ i : Fin d, c i * b0Entry l ((p : ℤ) ^ k) hk i.val j.val =
      (∑ i ∈ Finset.range l, (R.coeff i / (p : ℤ) ^ k) * b0Entry l ((p : ℤ) ^ k) hk i j.val) +
      (∑ i ∈ Finset.Ico l d, Q.coeff (i - l) * b0Entry l ((p : ℤ) ^ k) hk i j.val) := by
    have hpart : Finset.range d = Finset.range l ∪ Finset.Ico l d := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range l) (Finset.Ico l d) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
    have h1 : ∑ i : Fin d, c i * b0Entry l ((p : ℤ) ^ k) hk i.val j.val =
        ∑ i ∈ Finset.range d,
          (if i < l then R.coeff i / (p : ℤ) ^ k else Q.coeff (i - l)) *
            b0Entry l ((p : ℤ) ^ k) hk i j.val := by
      rw [← Fin.sum_univ_eq_sum_range]
    rw [h1, hpart, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [Finset.mem_range.mp hi]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hnot : ¬ i < l := by have := (Finset.mem_Ico.mp hi).1; omega
      simp [hnot]
  rw [hsum_split]
  congr 1
  · by_cases hjl : j.val < l
    · rw [Finset.sum_eq_single j.val]
      · simp only [b0Entry_of_lt hjl, ↓reduceIte]
        exact (Int.ediv_mul_cancel (hRdvd j.val)).symm
      · intro i hi hij
        simp only [b0Entry_of_lt (Finset.mem_range.mp hi), hij, ↓reduceIte, mul_zero]
      · intro hj; exact absurd (Finset.mem_range.mpr hjl) hj
    · rw [hRnat j.val (by omega)]
      symm
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hilt : i < l := Finset.mem_range.mp hi
      have hne : i ≠ j.val := by omega
      simp [b0Entry_of_lt hilt, hne]
  · have hshift : ∑ i ∈ Finset.Ico l d, Q.coeff (i - l) * b0Entry l ((p : ℤ) ^ k) hk i j.val =
        ∑ m ∈ Finset.range (d - l),
          Q.coeff m * (if m ≤ j.val then hk.getD (j.val - m) 0 else 0) := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp
    rw [hshift]
    have hreidx : ∑ a ∈ Finset.range (j.val + 1), h.coeff a * Q.coeff (j.val - a) =
        ∑ m ∈ Finset.range (j.val + 1), Q.coeff m * h.coeff (j.val - m) := by
      rw [← Finset.sum_range_reflect (fun m ↦ Q.coeff m * h.coeff (j.val - m)) (j.val + 1)]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have haj : a ≤ j.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hsub : j.val + 1 - 1 - a = j.val - a := by omega
      have hsub2 : j.val - (j.val - a) = a := by omega
      rw [hsub, hsub2, mul_comm]
    rw [hreidx]
    symm
    calc ∑ m ∈ Finset.range (d - l), Q.coeff m * (if m ≤ j.val then hk.getD (j.val - m) 0 else 0)
        = ∑ m ∈ Finset.range (max (d - l) (j.val + 1)),
            Q.coeff m * (if m ≤ j.val then hk.getD (j.val - m) 0 else 0) := by
          refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun m _ hm ↦ ?_
          rw [Finset.mem_range] at hm
          rw [hQnat m (by omega), zero_mul]
      _ = ∑ m ∈ Finset.range (j.val + 1),
            Q.coeff m * (if m ≤ j.val then hk.getD (j.val - m) 0 else 0) := by
          symm
          refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun m _ hm ↦ ?_
          rw [Finset.mem_range] at hm
          simp only [show ¬ m ≤ j.val by omega, ↓reduceIte, mul_zero]
      _ = ∑ m ∈ Finset.range (j.val + 1), Q.coeff m * h.coeff (j.val - m) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Finset.mem_range] at hm
          simp only [show m ≤ j.val by omega, ↓reduceIte, h, coeff_ofCoeffList]

private lemma lattice_lower_bound_sound {d l : ℕ} {pk Msq : ℤ} {hk : List ℤ} {lat : LatticePart}
    (hlat : checkLattice d l pk Msq hk lat = true) (_hMsq : 0 ≤ Msq)
    {v : Fin d → ℤ} (hv_ne : ∃ j : Fin d, v j ≠ 0)
    (hv_span : ∃ c : Fin d → ℤ, ∀ j : Fin d, v j = ∑ i : Fin d, c i * b0Entry l pk hk i.val j.val) :
    Msq < ∑ j : Fin d, (v j) ^ 2 := by
  rw [checkLattice_def] at hlat
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hlat
  rcases hlat with ⟨⟨⟨⟨⟨⟨⟨⟨hBlen, hVlen⟩, hQlen⟩, hBrow⟩, hVrow⟩, hQrow⟩, hmul⟩, horth⟩, hnorm⟩
  set B := lat.1
  set V := lat.2.1
  set Q := lat.2.2
  have hV_len : ∀ i < d, (V.getD i []).length = d := fun i hi ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hVrow _ (List.getElem_mem (by omega))
  have hB_len : ∀ i < d, (B.getD i []).length = d := fun i hi ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hBrow _ (List.getElem_mem (by omega))
  have hQ_len : ∀ i < d, (Q.getD i []).length = d := fun i hi ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hQrow _ (List.getElem_mem (by omega))
  have hVB : ∀ i j : Fin d,
      b0Entry l pk hk i.val j.val =
        ∑ r : Fin d, (V.getD i.val []).getD r.val 0 * (B.getD r.val []).getD j.val 0 := fun i j ↦ by
    have hcell := hmul i.val i.isLt j.val j.isLt
    rw [dotProd_eq_sum, hV_len i.val i.isLt] at hcell
    rw [← hcell, Fin.sum_univ_eq_sum_range
      (fun r ↦ (V.getD i.val []).getD r 0 * (B.getD r []).getD j.val 0)]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrl : r < B.length := by have := Finset.mem_range.mp hr; omega
    congr 1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hrl,
      Option.map_some, Option.getD_some]
  rcases hv_span with ⟨c, hc⟩
  let y : Fin d → ℤ := fun r ↦ ∑ i : Fin d, c i * (V.getD i.val []).getD r.val 0
  have hv_y : ∀ j : Fin d, v j = ∑ r : Fin d, y r * (B.getD r.val []).getD j.val 0 := fun j ↦ by
    rw [hc j]
    simp_rw [hVB, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  let S : Finset (Fin d) := Finset.univ.filter fun r ↦ y r ≠ 0
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hy0 : ∀ r : Fin d, y r = 0 := fun r ↦ by
      by_contra hne
      have : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩
      rw [hemp] at this; exact Finset.notMem_empty r this
    rcases hv_ne with ⟨j, hj⟩
    apply hj
    rw [hv_y j]
    exact Finset.sum_eq_zero fun r _ ↦ by rw [hy0 r, zero_mul]
  let t : Fin d := S.max' hSne
  have hyt_ne : y t ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hy_gt : ∀ r : Fin d, t < r → y r = 0 := fun r hr ↦ by
    by_contra hne
    have hmem : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩
    exact not_lt_of_ge (Finset.le_max' S r hmem) hr
  have hdot_vQt : ∑ j : Fin d, v j * (Q.getD t.val []).getD j.val 0 =
      y t * dotProd (B.getD t.val []) (Q.getD t.val []) := by
    simp_rw [hv_y, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm : ∀ r : Fin d,
        ∑ j : Fin d, y r * (B.getD r.val []).getD j.val 0 * (Q.getD t.val []).getD j.val 0 =
          y r * dotProd (B.getD r.val []) (Q.getD t.val []) := fun r ↦ by
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      rw [dotProd_eq_sum, hB_len r.val r.isLt, Fin.sum_univ_eq_sum_range
        (fun i ↦ (B.getD r.val []).getD i 0 * (Q.getD t.val []).getD i 0)]
    simp_rw [hterm]
    rw [Finset.sum_eq_single t]
    · intro r _ hrt
      rcases lt_or_gt_of_ne hrt with hlt | hgt
      · rw [horth t.val t.isLt r.val hlt, mul_zero]
      · rw [hy_gt r hgt, zero_mul]
    · intro ht; exact absurd (Finset.mem_univ t) ht
  have hCS : (∑ j : Fin d, v j * (Q.getD t.val []).getD j.val 0) ^ 2 ≤
      (∑ j : Fin d, (v j) ^ 2) * (∑ j : Fin d, ((Q.getD t.val []).getD j.val 0) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (fun j ↦ (Q.getD t.val []).getD j.val 0)
  have hQt_sq : ∑ j : Fin d, ((Q.getD t.val []).getD j.val 0) ^ 2 =
      dotProd (Q.getD t.val []) (Q.getD t.val []) := by
    rw [dotProd_eq_sum, hQ_len t.val t.isLt, Fin.sum_univ_eq_sum_range
      (fun j ↦ ((Q.getD t.val []).getD j 0) ^ 2)]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hstrict := hnorm t.val t.isLt
  have hyt_sq : (1 : ℤ) ≤ (y t) ^ 2 := by
    rcases lt_or_gt_of_ne hyt_ne with hlt | hgt <;> nlinarith
  have hdot_sq_ge : (dotProd (B.getD t.val []) (Q.getD t.val [])) *
        (dotProd (B.getD t.val []) (Q.getD t.val [])) ≤
      (y t * dotProd (B.getD t.val []) (Q.getD t.val [])) ^ 2 := by
    have h1 : (y t * dotProd (B.getD t.val []) (Q.getD t.val [])) ^ 2 =
        (y t) ^ 2 * (dotProd (B.getD t.val []) (Q.getD t.val []) *
          dotProd (B.getD t.val []) (Q.getD t.val [])) := by ring
    rw [h1]
    nlinarith [mul_self_nonneg (dotProd (B.getD t.val []) (Q.getD t.val []))]
  have hQt_nonneg : 0 ≤ dotProd (Q.getD t.val []) (Q.getD t.val []) := by
    rw [← hQt_sq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hQt_pos : 0 < dotProd (Q.getD t.val []) (Q.getD t.val []) := by
    by_contra hle
    have h0' : dotProd (Q.getD t.val []) (Q.getD t.val []) = 0 := by omega
    have h0 : ∑ j : Fin d, ((Q.getD t.val []).getD j.val 0) ^ 2 = 0 := by rwa [hQt_sq]
    have hall0 : ∀ j : Fin d, (Q.getD t.val []).getD j.val 0 = 0 := fun j ↦ by
      have hsq0 : ((Q.getD t.val []).getD j.val 0) ^ 2 = 0 := by
        have hle' : ((Q.getD t.val []).getD j.val 0) ^ 2 ≤
            ∑ i : Fin d, ((Q.getD t.val []).getD i.val 0) ^ 2 :=
          Finset.single_le_sum (f := fun i : Fin d ↦ ((Q.getD t.val []).getD i.val 0) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
        nlinarith [sq_nonneg ((Q.getD t.val []).getD j.val 0)]
      exact sq_eq_zero_iff.mp hsq0
    have hdbq0 : dotProd (B.getD t.val []) (Q.getD t.val []) = 0 := by
      rw [dotProd_eq_sum, hB_len t.val t.isLt, ← Fin.sum_univ_eq_sum_range
        (fun j ↦ (B.getD t.val []).getD j 0 * (Q.getD t.val []).getD j 0)]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [hall0 j, mul_zero]
    rw [h0', hdbq0] at hstrict
    simp at hstrict
  rw [hdot_vQt, hQt_sq] at hCS
  nlinarith

/-! ### Main Soundness Theorem -/

/-- **Soundness of `checkIrredCert`**: if `checkIrredCert (cs, cert) = true`, then `cs` has length
at least `2`, nonzero last entry, and `Polynomial.ofCoeffList cs` is irreducible in `ℤ[X]`. -/
theorem checkIrredCert_sound (cs : List ℤ) (cert : IrredCert)
    (h : checkIrredCert (cs, cert) = true) :
    2 ≤ cs.length ∧ cs.getLastD 0 ≠ 0 ∧ Irreducible (ofCoeffList cs) := by
  rcases cert with ⟨u, ⟨⟨p, k⟩, ⟨hk, qk, rk, s, t, w⟩⟩, rabin, lat⟩
  rw [checkIrredCert_def] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcs2, hlast⟩, hulen⟩, hdot1⟩, hprime⟩, hlc_mod⟩, hk1⟩,
    hhk2⟩, hhk_le⟩, hhk_mon⟩, hhensel⟩, hbez⟩, hrabin⟩, hlat⟩
  have hlast' : cs.getLastD 0 ≠ 0 := by
    rwa [getLastD_eq_getD_sub_one]
  refine ⟨hcs2, hlast', ?_⟩
  set P := ofCoeffList cs
  set d := cs.length - 1
  set l := hk.length - 1
  have hP_deg_ne := natDegree_ofCoeffList_eq_of_getD_ne_zero hlast
  have hP_prim : P.IsPrimitive := isPrimitive_of_dotProd_eq_one hulen hdot1
  have hp : Nat.Prime p := natPrime_of_checkPrime hprime
  let _ : Fact p.Prime := ⟨hp⟩
  have hlc_ndvd : ¬ ((p : ℤ) ∣ P.leadingCoeff) := by
    rw [leadingCoeff, hP_deg_ne.1, coeff_ofCoeffList]
    exact (emod_toNat_eq_zero_iff hp.pos).not.mp hlc_mod
  have hP_eq : P = ofCoeffList hk * ofCoeffList qk + C ((p : ℤ) ^ k) * ofCoeffList rk := by
    rw [polyEq_eq_true_iff, ofCoeffList_polyAdd, ofCoeffList_polyMul, ofCoeffList_polyScale]
      at hhensel
    exact hhensel
  have hbez_eq : ofCoeffList s * ofCoeffList hk + ofCoeffList t * ofCoeffList qk =
      1 + C (p : ℤ) * ofCoeffList w := by
    rw [polyEq_eq_true_iff, ofCoeffList_one, ofCoeffList_polySub, ofCoeffList_polyAdd,
      ofCoeffList_polyMul, ofCoeffList_polyMul, ofCoeffList_polyScale] at hbez
    exact (eq_add_of_sub_eq hbez.symm)
  obtain ⟨hIrr_bar, hdeg_bar, _⟩ := irreducible_mod_p_of_checkRabin hp hhk2 hhk_mon hrabin
  set φp := Int.castRingHom (ZMod p)
  have hPlc_bar : (P.leadingCoeff : ZMod p) ≠ 0 :=
    fun h0 ↦ hlc_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
  have hP_deg_bar : (P.map φp).natDegree = d := by
    rw [natDegree_map_of_leadingCoeff_ne_zero φp (by simpa [φp] using hPlc_bar), hP_deg_ne.1]
  have hP_not_unit : ¬ IsUnit P := fun hu ↦ by
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have h1 : P.natDegree = d := hP_deg_ne.1
    omega
  refine ⟨hP_not_unit, fun A B hAB ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hAu, hBu⟩
  have hAne : A ≠ 0 := fun h0 ↦ hP_deg_ne.2 (by rw [h0, zero_mul] at hAB; exact hAB)
  have hBne : B ≠ 0 := fun h0 ↦ hP_deg_ne.2 (by rw [h0, mul_zero] at hAB; exact hAB)
  have hA_deg_pos : 1 ≤ A.natDegree := by
    by_contra h0
    have hdeg0 : A.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hAB hAu
    have hu := Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hP_prim (A.coeff 0) ⟨B, hAB⟩
    exact hAu (hu.map C)
  have hB_deg_pos : 1 ≤ B.natDegree := by
    by_contra h0
    have hdeg0 : B.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hAB hBu
    have hu := Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hP_prim (B.coeff 0)
      ⟨A, by rw [hAB, mul_comm]⟩
    exact hBu (hu.map C)
  have hdeg_sum : A.natDegree + B.natDegree = d := by
    rw [← natDegree_mul hAne hBne, ← hAB, hP_deg_ne.1]
  have hAlc_bar : (A.leadingCoeff : ZMod p) ≠ 0 := fun h0 ↦ by
    apply hPlc_bar
    rw [hAB, leadingCoeff_mul, Int.cast_mul, h0, zero_mul]
  have hBlc_bar : (B.leadingCoeff : ZMod p) ≠ 0 := fun h0 ↦ by
    apply hPlc_bar
    rw [hAB, leadingCoeff_mul, Int.cast_mul, h0, mul_zero]
  have hA_deg_bar : (A.map φp).natDegree = A.natDegree :=
    natDegree_map_of_leadingCoeff_ne_zero φp (by simpa [φp] using hAlc_bar)
  have hB_deg_bar : (B.map φp).natDegree = B.natDegree :=
    natDegree_map_of_leadingCoeff_ne_zero φp (by simpa [φp] using hBlc_bar)
  have hP_mod_p : P.map φp = (ofCoeffList hk).map φp * (ofCoeffList qk).map φp := by
    have hpk0 : φp ((p : ℤ) ^ k) = 0 := by
      simp [φp, zero_pow (by omega : k ≠ 0)]
    have hmap := congrArg (Polynomial.map φp) hP_eq
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      hpk0, C_0, zero_mul, add_zero] at hmap
    exact hmap
  have hdvd_AB : (ofCoeffList hk).map φp ∣ A.map φp * B.map φp := by
    rw [← Polynomial.map_mul, ← hAB, hP_mod_p]; exact dvd_mul_right _ _
  have hdiv_or : (ofCoeffList hk).map φp ∣ A.map φp ∨ (ofCoeffList hk).map φp ∣ B.map φp :=
    hIrr_bar.prime.dvd_or_dvd hdvd_AB
  by_cases hlt : hk.length < cs.length
  · simp only [hlt, ↓reduceIte] at hlat
    have hH_nonneg : 0 ≤ heightBound cs + 1 := by
      rw [heightBound_eq_sum_natAbs]; positivity
    have hMsq_nonneg : 0 ≤ (heightBound cs + 1) ^ (2 * d) := pow_nonneg hH_nonneg _
    have handle_factor : ∀ (F G : ℤ[X]), P = F * G → F.natDegree < d → F ≠ 0 →
        (ofCoeffList hk).map φp ∣ F.map φp → False := fun F G hFG hFdeg hFne hFdiv ↦ by
      have hdvd_pk := dvd_mod_pow_of_hensel hp hk1 hP_eq hbez_eq hFG hIrr_bar hFdiv
      have hmem := mem_lattice_of_dvd_mod_pow hp.two_le hk1 (by omega : 1 ≤ l) (by omega : l < d)
        (by omega : hk.length = l + 1) hhk_mon hFdeg hdvd_pk
      have hF_vec_ne : ∃ j : Fin d, F.coeff j.val ≠ 0 :=
        ⟨⟨F.natDegree, hFdeg⟩, leadingCoeff_ne_zero.mpr hFne⟩
      have hgt := lattice_lower_bound_sound hlat hMsq_nonneg hF_vec_ne hmem
      have hle : ∑ i ∈ Finset.range d, (F.coeff i) ^ 2 ≤ (heightBound cs + 1) ^ (2 * d) :=
        sum_sq_coeff_dvd_le hcs2 hlast ⟨G, hFG⟩ hFdeg
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ (F.coeff i) ^ 2)] at hgt
      omega
    rcases hdiv_or with hAdiv | hBdiv
    · exact handle_factor A B hAB (by omega) hAne hAdiv
    · exact handle_factor B A (by rw [hAB, mul_comm]) (by omega) hBne hBdiv
  · have hld : l = d := by omega
    rcases hdiv_or with hAdiv | hBdiv
    · have hle := natDegree_le_of_dvd hAdiv
        (fun h0 ↦ by have := congrArg natDegree h0; simp [hA_deg_bar] at this; omega)
      omega
    · have hle := natDegree_le_of_dvd hBdiv
        (fun h0 ↦ by have := congrArg natDegree h0; simp [hB_deg_bar] at this; omega)
      omega

end PaperLib.Computability.IntPolyIrred
