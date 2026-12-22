module

public import PaperLib.KnotTheory.Tangle.RationalTangle.Slope
public import PaperLib.KnotTheory.TwoBridge.FareyRecursion
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Even Continued Fractions, Schubert Duality, and the Crossing-Number Identity

Rational continued fractions with nonzero even partial quotients
$[2a_1, \dots, 2a_n] = \frac{1}{2a_1 + \frac{1}{\ddots + \frac{1}{2a_n}}}$, their bijection
between even-length nonzero integer lists and reduced rationals $r \in (-1, 1)$ with odd
denominator and even numerator, Schubert reversal-negation duality via matrix transposition of
`KnotTheory.Farey.cfProd`, sign changes, the positive continued-fraction partial-quotient sum
`posCFSum`, and the crossing-number identity relating `posCFSum` to $\sum_i 2|a_i|$ minus the
number of sign changes. All proofs use only standard Lean axioms.

## Main declarations

- `EvenCFList`, `evenCFVal`, `evenCFVal_nil`, `evenCFVal_cons`, `cfSlope_map_two_mul`
- `evenCFVal_abs_lt_one`, `evenCFVal_ne_zero`, `evenCFVal_pos_iff`, `evenCFVal_neg_iff`,
  `evenCFVal_map_neg`
- `evenCFVal_parity_of_even`, `evenCFVal_parity_of_odd`, `evenCFVal_injective`,
  `exists_evenCFVal_eq`, `evenCFEquiv`, `evenCFEquiv_apply`, `evenCFVal_evenCFEquiv_symm`
- `cfProd_reverse`, `evenCFVal_neg_reverse_den`, `evenCFVal_neg_reverse_mul_mod`
- `signChanges`, `signChanges_map_neg`, `signChanges_reverse`, `signChanges_le_length_sub_one`,
  `signChanges_le_sum_two_mul_natAbs`
- `posCFSum`, `posCFSum_zero_left`, `posCFSum_step`, `posCFSum_sub_eq`, `posCFSum_evenCFVal`
- Concrete witnesses `evenCFVal_one_neg_one`, `signChanges_one_neg_one`, `posCFSum_two_three`,
  `evenCFVal_one_one`, `signChanges_one_one`, `posCFSum_two_five`

## References

* Masaaki Suzuki, Anh T. Tran, *Genera and crossing numbers of $2$-bridge knots*,
  arXiv:2204.09238 (2022) (source licensed under CC BY 4.0).
-/

namespace KnotTheory.TwoBridge

open PaperLib.KnotTheory KnotTheory.Farey

public section

section EvenCF

/-- Even-length lists of nonzero integers parametrizing even continued fractions
$[2a_1, \dots, 2a_{2m}]$. -/
@[expose] def EvenCFList : Type :=
  { L : List ℤ // Even L.length ∧ ∀ a ∈ L, a ≠ 0 }

/-- Rational value $[2a_1, \dots, 2a_n] = \frac{1}{2a_1 + \frac{1}{\ddots + \frac{1}{2a_n}}}$
of an even continued fraction. -/
def evenCFVal : List ℤ → ℚ
  | [] => 0
  | a :: L => (2 * (a : ℚ) + evenCFVal L)⁻¹

/-- The empty even continued fraction evaluates to $0$. -/
@[simp, grind =] lemma evenCFVal_nil : evenCFVal [] = 0 := by rfl

/-- Recursive evaluation of a nonempty even continued fraction. -/
@[simp, grind =] lemma evenCFVal_cons (a : ℤ) (L : List ℤ) :
    evenCFVal (a :: L) = (2 * (a : ℚ) + evenCFVal L)⁻¹ := by rfl

/-- Negating every partial quotient negates the value of an even continued fraction. -/
theorem evenCFVal_map_neg (L : List ℤ) : evenCFVal (L.map (- ·)) = -evenCFVal L := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, evenCFVal_cons, Int.cast_neg, ih]
    rw [show 2 * -(a : ℚ) + -evenCFVal L = -(2 * (a : ℚ) + evenCFVal L) by ring, inv_neg]

private lemma one_lt_abs_two_mul_add {a : ℤ} (ha : a ≠ 0) {r : ℚ} (hr : |r| < 1) :
    1 < |2 * (a : ℚ) + r| := by
  rw [abs_lt] at hr
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have ha' : (a : ℚ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    rw [abs_of_neg (by linarith)]
    linarith
  · have ha' : (1 : ℚ) ≤ (a : ℚ) := by exact_mod_cast hpos
    rw [abs_of_pos (by linarith)]
    linarith

/-- Every even continued fraction with nonzero entries satisfies $|[2a_1, \dots, 2a_n]| < 1$. -/
theorem evenCFVal_abs_lt_one {L : List ℤ} (hL : ∀ a ∈ L, a ≠ 0) : |evenCFVal L| < 1 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha : a ≠ 0 := hL a List.mem_cons_self
    have htail : ∀ x ∈ L, x ≠ 0 := fun x hx ↦ hL x (List.mem_cons_of_mem a hx)
    have hgt : 1 < |2 * (a : ℚ) + evenCFVal L| := one_lt_abs_two_mul_add ha (ih htail)
    rw [evenCFVal_cons, abs_inv]
    exact inv_lt_one_of_one_lt₀ hgt

/-- A nonempty even continued fraction with nonzero entries is strictly positive iff its leading
entry is positive. -/
theorem evenCFVal_pos_iff {L : List ℤ} (hL : ∀ a ∈ L, a ≠ 0) (a : ℤ) (ha : a ≠ 0) :
    0 < evenCFVal (a :: L) ↔ 0 < a := by
  have hr : |evenCFVal L| < 1 := evenCFVal_abs_lt_one hL
  rw [abs_lt] at hr
  rw [evenCFVal_cons, inv_pos]
  constructor
  · intro hpos
    by_contra hle
    have ha' : (a : ℚ) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
    linarith
  · intro hpos
    have ha' : (1 : ℚ) ≤ (a : ℚ) := by exact_mod_cast hpos
    linarith

/-- A nonempty even continued fraction with nonzero entries is strictly negative iff its leading
entry is negative. -/
theorem evenCFVal_neg_iff {L : List ℤ} (hL : ∀ a ∈ L, a ≠ 0) (a : ℤ) (ha : a ≠ 0) :
    evenCFVal (a :: L) < 0 ↔ a < 0 := by
  have hr : |evenCFVal L| < 1 := evenCFVal_abs_lt_one hL
  rw [abs_lt] at hr
  rw [evenCFVal_cons, inv_lt_zero]
  constructor
  · intro hneg
    by_contra hge
    have ha' : (1 : ℚ) ≤ (a : ℚ) := by exact_mod_cast (show 1 ≤ a by omega)
    linarith
  · intro hneg
    have ha' : (a : ℚ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    linarith

/-- Every nonempty even continued fraction with nonzero entries is nonzero. -/
theorem evenCFVal_ne_zero {L : List ℤ} (hL : ∀ a ∈ L, a ≠ 0) (hne : L ≠ []) :
    evenCFVal L ≠ 0 := by
  cases L with
  | nil => exact absurd rfl hne
  | cons a t =>
    have ha : a ≠ 0 := hL a List.mem_cons_self
    have ht : ∀ x ∈ t, x ≠ 0 := fun x hx ↦ hL x (List.mem_cons_of_mem a hx)
    rcases lt_or_gt_of_ne ha with hneg | hpos
    · exact ne_of_lt ((evenCFVal_neg_iff ht a ha).mpr hneg)
    · exact ne_of_gt ((evenCFVal_pos_iff ht a ha).mpr hpos)

private lemma cfRawNum_cons (k : ℤ) (M : List ℤ) : cfRawNum (k :: M) = cfRawDen M := by
  simp [cfRawNum_def, cfRawDen_def, cfRawVec_def, cfProd_cons, cfMat_def, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, Matrix.mul_apply]

private lemma cfRawDen_cons (k : ℤ) (M : List ℤ) :
    cfRawDen (k :: M) = cfRawNum M + k * cfRawDen M := by
  simp only [cfRawNum_def, cfRawDen_def, cfRawVec_def, cfProd_cons, cfMat_def, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma cfRawNum_nil : cfRawNum [] = 0 := by
  simp [cfRawNum_def, cfRawVec_def, cfProd_nil, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma cfRawDen_nil : cfRawDen [] = 1 := by
  simp [cfRawDen_def, cfRawVec_def, cfProd_nil, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma cfRaw_map_two_mul {L : List ℤ} (hL : ∀ a ∈ L, a ≠ 0) :
    cfRawDen (L.map (2 * ·)) ≠ 0 ∧
      (cfRawNum (L.map (2 * ·)) : ℚ) / (cfRawDen (L.map (2 * ·)) : ℚ) = evenCFVal L := by
  induction L with
  | nil => simp [cfRawNum_nil, cfRawDen_nil]
  | cons a L ih =>
    have ha : a ≠ 0 := hL a List.mem_cons_self
    have htail : ∀ x ∈ L, x ≠ 0 := fun x hx ↦ hL x (List.mem_cons_of_mem a hx)
    obtain ⟨hd, hval⟩ := ih htail
    have hdq : (cfRawDen (L.map (2 * ·)) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
    have hsum_ne : 2 * (a : ℚ) + evenCFVal L ≠ 0 := by
      have hgt := one_lt_abs_two_mul_add ha (evenCFVal_abs_lt_one htail)
      intro h0
      rw [h0, abs_zero] at hgt
      linarith
    have hden_eq : (cfRawDen ((a :: L).map (2 * ·)) : ℚ) =
        (2 * (a : ℚ) + evenCFVal L) * (cfRawDen (L.map (2 * ·)) : ℚ) := by
      rw [List.map_cons, cfRawDen_cons, ← hval]
      push_cast
      field_simp [hdq]
      ring
    have hd' : cfRawDen ((a :: L).map (2 * ·)) ≠ 0 := by
      intro h0
      have h0q : (cfRawDen ((a :: L).map (2 * ·)) : ℚ) = 0 := by exact_mod_cast h0
      rw [hden_eq] at h0q
      exact mul_ne_zero hsum_ne hdq h0q
    refine ⟨hd', ?_⟩
    rw [List.map_cons, cfRawNum_cons, ← List.map_cons, hden_eq, evenCFVal_cons]
    field_simp [hdq, hsum_ne]

/-- Matrix continued-fraction slope agrees with `evenCFVal` on doubled nonzero integer lists. -/
theorem cfSlope_map_two_mul {L : List ℤ} (hL : ∀ a ∈ L, a ≠ 0) :
    cfSlope (L.map (2 * ·)) = ((evenCFVal L : ℚ) : WithTop ℚ) := by
  obtain ⟨hd, hval⟩ := cfRaw_map_two_mul hL
  rw [cfSlope_def, homogeneousSlope_of_ne_zero hd, hval]

private lemma cfRaw_parity (L : List ℤ) :
    (Even L.length → Even (cfRawNum (L.map (2 * ·))) ∧ Odd (cfRawDen (L.map (2 * ·)))) ∧
      (Odd L.length → Odd (cfRawNum (L.map (2 * ·))) ∧ Even (cfRawDen (L.map (2 * ·)))) := by
  induction L with
  | nil =>
    refine ⟨fun _ ↦ ⟨by simp [cfRawNum_nil], by simp [cfRawDen_nil]⟩, fun h ↦ by simp at h⟩
  | cons a L ih =>
    constructor
    · intro heven
      have hodd : Odd L.length := by
        rcases heven with ⟨k, hk⟩
        rw [List.length_cons] at hk
        exact ⟨k - 1, by omega⟩
      obtain ⟨hn, hd⟩ := ih.2 hodd
      rw [List.map_cons, cfRawNum_cons, cfRawDen_cons]
      refine ⟨hd, ?_⟩
      rcases hn with ⟨m, hm⟩
      exact ⟨m + a * cfRawDen (L.map (2 * ·)), by linarith⟩
    · intro hodd
      have heven : Even L.length := by
        rcases hodd with ⟨k, hk⟩
        rw [List.length_cons] at hk
        exact ⟨k, by omega⟩
      obtain ⟨hn, hd⟩ := ih.1 heven
      rw [List.map_cons, cfRawNum_cons, cfRawDen_cons]
      refine ⟨hd, ?_⟩
      rcases hn with ⟨m, hm⟩
      exact ⟨m + a * cfRawDen (L.map (2 * ·)), by linarith⟩

private lemma even_of_mul_sign {ε x : ℤ} (hε : ε = 1 ∨ ε = -1) (hx : Even x) : Even (ε * x) := by
  rcases hε with rfl | rfl
  · simpa using hx
  · simpa using hx.neg

private lemma odd_of_mul_sign {ε x : ℤ} (hε : ε = 1 ∨ ε = -1) (hx : Odd x) : Odd (ε * x) := by
  rcases hε with rfl | rfl
  · simpa using hx
  · simpa using hx.neg

private lemma evenCFVal_num_den_eq_cfSign {L : List ℤ} (hL : ∀ a ∈ L, a ≠ 0) :
    cfSign (L.map (2 * ·)) * cfRawNum (L.map (2 * ·)) = (evenCFVal L).num ∧
      cfSign (L.map (2 * ·)) * cfRawDen (L.map (2 * ·)) = ((evenCFVal L).den : ℤ) := by
  have h1 := cfSign_mul_cfRawNum (L.map (2 * ·))
  have h2 := cfSign_mul_cfRawDen (L.map (2 * ·))
  rw [cfSlope_map_two_mul hL, slopeNum_coe] at h1
  rw [cfSlope_map_two_mul hL, slopeDen_coe] at h2
  exact ⟨h1, h2⟩

/-- An even-length even continued fraction has odd denominator and even numerator. -/
theorem evenCFVal_parity_of_even {L : List ℤ} (heven : Even L.length) (hL : ∀ a ∈ L, a ≠ 0) :
    Odd (evenCFVal L).den ∧ Even (evenCFVal L).num := by
  obtain ⟨hn, hd⟩ := (cfRaw_parity L).1 heven
  obtain ⟨hnum, hden⟩ := evenCFVal_num_den_eq_cfSign hL
  have hε := cfSign_eq_one_or_neg_one (L.map (2 * ·))
  have hoddZ : Odd ((evenCFVal L).den : ℤ) := hden ▸ odd_of_mul_sign hε hd
  have hoddN : Odd (evenCFVal L).den := by
    rcases hoddZ with ⟨k, hk⟩
    exact ⟨k.toNat, by omega⟩
  exact ⟨hoddN, hnum ▸ even_of_mul_sign hε hn⟩

/-- An odd-length even continued fraction has even denominator and odd numerator. -/
theorem evenCFVal_parity_of_odd {L : List ℤ} (hodd : Odd L.length) (hL : ∀ a ∈ L, a ≠ 0) :
    Even (evenCFVal L).den ∧ Odd (evenCFVal L).num := by
  obtain ⟨hn, hd⟩ := (cfRaw_parity L).2 hodd
  obtain ⟨hnum, hden⟩ := evenCFVal_num_den_eq_cfSign hL
  have hε := cfSign_eq_one_or_neg_one (L.map (2 * ·))
  have hevenZ : Even ((evenCFVal L).den : ℤ) := hden ▸ even_of_mul_sign hε hd
  have hevenN : Even (evenCFVal L).den := by
    rcases hevenZ with ⟨k, hk⟩
    exact ⟨k.toNat, by omega⟩
  exact ⟨hevenN, hnum ▸ odd_of_mul_sign hε hn⟩

/-- Uniqueness of even continued fraction expansions on lists of nonzero integers. -/
theorem evenCFVal_injective {L₁ L₂ : List ℤ} (h₁ : ∀ a ∈ L₁, a ≠ 0) (h₂ : ∀ a ∈ L₂, a ≠ 0)
    (heq : evenCFVal L₁ = evenCFVal L₂) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons b t₂ =>
      exact absurd heq.symm (evenCFVal_ne_zero h₂ (List.cons_ne_nil b t₂))
  | cons a₁ t₁ ih =>
    cases L₂ with
    | nil =>
      exact absurd heq (evenCFVal_ne_zero h₁ (List.cons_ne_nil a₁ t₁))
    | cons a₂ t₂ =>
      have ht₁ : ∀ x ∈ t₁, x ≠ 0 := fun x hx ↦ h₁ x (List.mem_cons_of_mem a₁ hx)
      have ht₂ : ∀ x ∈ t₂, x ≠ 0 := fun x hx ↦ h₂ x (List.mem_cons_of_mem a₂ hx)
      rw [evenCFVal_cons, evenCFVal_cons, inv_inj] at heq
      have hb₁ : |evenCFVal t₁| < 1 := evenCFVal_abs_lt_one ht₁
      have hb₂ : |evenCFVal t₂| < 1 := evenCFVal_abs_lt_one ht₂
      rw [abs_lt] at hb₁ hb₂
      have ha : a₁ = a₂ := by
        have hlt : ((a₁ - a₂ : ℤ) : ℚ) < 1 := by push_cast; linarith
        have hgt : (-1 : ℚ) < ((a₁ - a₂ : ℤ) : ℚ) := by push_cast; linarith
        have h1 : a₁ - a₂ < 1 := by exact_mod_cast hlt
        have h2 : -1 < a₁ - a₂ := by exact_mod_cast hgt
        omega
      subst ha
      have hteq : evenCFVal t₁ = evenCFVal t₂ := by linarith
      exact congrArg (a₁ :: ·) (ih ht₁ ht₂ hteq)

private lemma int_gcd_rat_num_den (r : ℚ) : Int.gcd r.num (r.den : ℤ) = 1 := by
  simpa using gcd_slopeNum_slopeDen (r : WithTop ℚ)

private lemma rat_num_den_of_coprime_pos {p : ℤ} {q : ℕ} (hq : 0 < q) (hcop : Int.gcd p q = 1) :
    ((p : ℚ) / (q : ℚ)).num = p ∧ ((p : ℚ) / (q : ℚ)).den = q := by
  have hqZ : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  set r : ℚ := (p : ℚ) / (q : ℚ)
  have hhom : homogeneousSlope r.num r.den = homogeneousSlope p q := by
    rw [homogeneousSlope_of_ne_zero hqZ]
    simpa [r] using homogeneousSlope_slopeNum_slopeDen (r : WithTop ℚ)
  rcases (homogeneousSlope_eq_iff (int_gcd_rat_num_den r) hcop).mp hhom with ⟨hn, hd⟩ | ⟨hn, hd⟩
  · exact ⟨hn, by exact_mod_cast hd⟩
  · have hpos : (0 : ℤ) < (r.den : ℤ) := Nat.cast_pos.mpr r.den_pos
    omega

private lemma exists_evenCFVal_step_pos {r : ℚ} (hr_pos : 0 < r) (hr_lt : r < 1)
    (hpar : (Odd r.den ∧ Even r.num) ∨ (Even r.den ∧ Odd r.num)) :
    ∃ (a : ℤ) (r' : ℚ), a ≠ 0 ∧ |r'| < 1 ∧ r'.den < r.den ∧
      r = (2 * (a : ℚ) + r')⁻¹ ∧
      ((Odd r.den ∧ Even r.num → Even r'.den ∧ Odd r'.num) ∧
       (Even r.den ∧ Odd r.num → Odd r'.den ∧ Even r'.num)) := by
  have hp_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
  have hp_nat_pos : 0 < r.num.natAbs := Int.natAbs_pos.mpr (ne_of_gt hp_pos)
  have hp_eq : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg (le_of_lt hp_pos)
  have hp_lt_q : r.num < (r.den : ℤ) := by
    have hq_pos : (0 : ℚ) < (r.den : ℚ) := Nat.cast_pos.mpr r.den_pos
    have hmul : (r.num : ℚ) < (r.den : ℚ) := by
      have hr_eq : (r.num : ℚ) / (r.den : ℚ) = r := r.num_div_den
      rw [← hr_eq, div_lt_one hq_pos] at hr_lt
      exact hr_lt
    exact_mod_cast hmul
  have hp_nat_lt_q : r.num.natAbs < r.den := by omega
  set p : ℕ := r.num.natAbs
  set q : ℕ := r.den
  have h2p_pos : 0 < 2 * p := by omega
  set m : ℕ := q / (2 * p)
  set s : ℕ := q % (2 * p)
  have hdiv : 2 * p * m + s = q := Nat.div_add_mod q (2 * p)
  have hs_lt : s < 2 * p := Nat.mod_lt q h2p_pos
  have hs_ne : s ≠ p := by
    intro hsp
    have hq_eq : q = p * (2 * m + 1) := by rw [← hdiv, hsp]; ring
    have hcop : Nat.Coprime p q := r.reduced
    have hdvd : p ∣ q := ⟨2 * m + 1, hq_eq⟩
    have hp_dvd_one : p ∣ 1 := by
      have h := Nat.dvd_gcd (dvd_refl p) hdvd
      rwa [hcop.gcd_eq_one] at h
    have hp1 : p = 1 := Nat.eq_one_of_dvd_one hp_dvd_one
    have hq_odd : Odd q := ⟨m, by rw [hq_eq, hp1]; ring⟩
    have hp_odd : Odd r.num := by rw [← hp_eq, hp1]; exact ⟨0, by norm_num⟩
    rcases hpar with ⟨_, hev⟩ | ⟨hev, _⟩
    · exact (Int.not_even_iff_odd.mpr hp_odd) hev
    · exact (Nat.not_even_iff_odd.mpr hq_odd) hev
  have hcop_qp : Int.gcd (q : ℤ) (p : ℤ) = 1 := by
    rw [Int.gcd_comm, hp_eq]
    exact int_gcd_rat_num_den r
  have hstep : ∀ (a : ℤ), a ≠ 0 → |(q : ℤ) - 2 * a * (p : ℤ)| < (p : ℤ) →
      ∃ r' : ℚ, |r'| < 1 ∧ r'.den < r.den ∧ r = (2 * (a : ℚ) + r')⁻¹ ∧
        ((Odd r.den ∧ Even r.num → Even r'.den ∧ Odd r'.num) ∧
         (Even r.den ∧ Odd r.num → Odd r'.den ∧ Even r'.num)) := by
    intro a ha habs
    set u : ℤ := (q : ℤ) - 2 * a * (p : ℤ)
    have hcop_up : Int.gcd u (p : ℤ) = 1 := by
      have h1 : Int.gcd ((q : ℤ) + -(2 * a) * (p : ℤ)) (p : ℤ) = Int.gcd (q : ℤ) (p : ℤ) :=
        Int.gcd_add_mul_right_left (p : ℤ) (q : ℤ) (-(2 * a))
      have hu : u = (q : ℤ) + -(2 * a) * (p : ℤ) := by dsimp [u]; ring
      rw [hu, h1, hcop_qp]
    set r' : ℚ := (u : ℚ) / (p : ℚ)
    have hnd : r'.num = u ∧ r'.den = p := rat_num_den_of_coprime_pos hp_nat_pos hcop_up
    have hr'_abs : |r'| < 1 := by
      rw [show r' = (u : ℚ) / (p : ℚ) from rfl, abs_div,
        abs_of_pos (a := (p : ℚ)) (Nat.cast_pos.mpr hp_nat_pos),
        div_lt_one (Nat.cast_pos.mpr hp_nat_pos)]
      exact_mod_cast habs
    have hr_eq : r = (2 * (a : ℚ) + r')⁻¹ := by
      have hpq_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp_nat_pos)
      have hr_def : r = (p : ℚ) / (q : ℚ) := by
        rw [← r.num_div_den, ← hp_eq]; rfl
      rw [hr_def]
      have hsum : 2 * (a : ℚ) + r' = (q : ℚ) / (p : ℚ) := by
        change 2 * (a : ℚ) + (u : ℚ) / (p : ℚ) = (q : ℚ) / (p : ℚ)
        dsimp [u]
        push_cast
        field_simp [hpq_ne]
        ring
      rw [hsum, inv_div]
    refine ⟨r', hr'_abs, by rw [hnd.2]; exact hp_nat_lt_q, hr_eq, ?_, ?_⟩
    · rintro ⟨hq_odd, hp_even⟩
      rw [hnd.1, hnd.2]
      refine ⟨?_, ?_⟩
      · rcases hp_even with ⟨k, hk⟩
        exact ⟨k.toNat, by omega⟩
      · rcases hq_odd with ⟨k, hk⟩
        have hqZ : (q : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
        exact ⟨(k : ℤ) - a * (p : ℤ), by dsimp [u]; linarith⟩
    · rintro ⟨hq_even, hp_odd⟩
      rw [hnd.1, hnd.2]
      refine ⟨?_, ?_⟩
      · rcases hp_odd with ⟨k, hk⟩
        exact ⟨k.toNat, by omega⟩
      · rcases hq_even with ⟨k, hk⟩
        have hqZ : (q : ℤ) = (k : ℤ) + (k : ℤ) := by exact_mod_cast hk
        exact ⟨(k : ℤ) - a * (p : ℤ), by dsimp [u]; linarith⟩
  have hdivZ : (q : ℤ) = 2 * (p : ℤ) * (m : ℤ) + (s : ℤ) := by exact_mod_cast hdiv.symm
  rcases lt_or_gt_of_ne hs_ne with hslt | hsgt
  · have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
      rw [hm0, mul_zero, zero_add] at hdiv
      omega
    have hm_ne : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos)
    have hdiff : (q : ℤ) - 2 * (m : ℤ) * (p : ℤ) = (s : ℤ) := by linarith
    obtain ⟨r', hr'⟩ := hstep (m : ℤ) hm_ne (by rw [hdiff, abs_lt]; constructor <;> omega)
    exact ⟨(m : ℤ), r', hm_ne, hr'⟩
  · have hm1_ne : ((m + 1 : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hdiff : (q : ℤ) - 2 * ((m + 1 : ℕ) : ℤ) * (p : ℤ) = (s : ℤ) - 2 * (p : ℤ) := by
      push_cast; linarith
    obtain ⟨r', hr'⟩ := hstep ((m + 1 : ℕ) : ℤ) hm1_ne
      (by rw [hdiff, abs_lt]; constructor <;> omega)
    exact ⟨((m + 1 : ℕ) : ℤ), r', hm1_ne, hr'⟩

private lemma exists_evenCFVal_aux (d : ℕ) :
    ∀ r : ℚ, r.den = d → |r| < 1 →
      ((Odd r.den ∧ Even r.num) →
        ∃ L : List ℤ, Even L.length ∧ (∀ a ∈ L, a ≠ 0) ∧ evenCFVal L = r) ∧
      ((Even r.den ∧ Odd r.num) →
        ∃ L : List ℤ, Odd L.length ∧ (∀ a ∈ L, a ≠ 0) ∧ evenCFVal L = r) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro r hd habs
    have hpos_case : ∀ r₀ : ℚ, r₀.den = d → 0 < r₀ → r₀ < 1 →
        ((Odd r₀.den ∧ Even r₀.num) →
          ∃ L : List ℤ, Even L.length ∧ (∀ a ∈ L, a ≠ 0) ∧ evenCFVal L = r₀) ∧
        ((Even r₀.den ∧ Odd r₀.num) →
          ∃ L : List ℤ, Odd L.length ∧ (∀ a ∈ L, a ≠ 0) ∧ evenCFVal L = r₀) := by
      intro r₀ hd₀ hr₀_pos hr₀_lt
      constructor
      · intro hpar
        obtain ⟨a, r', ha, hr'_abs, hr'_den, hr₀_eq, hpar', _⟩ :=
          exists_evenCFVal_step_pos hr₀_pos hr₀_lt (Or.inl hpar)
        obtain ⟨L', hodd', hL', hval'⟩ :=
          (ih r'.den (by omega) r' rfl hr'_abs).2 (hpar' hpar)
        refine ⟨a :: L', ?_, ?_, ?_⟩
        · rcases hodd' with ⟨k, hk⟩
          exact ⟨k + 1, by simp [hk]; omega⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ha
          · exact hL' x hx'
        · rw [evenCFVal_cons, hval', ← hr₀_eq]
      · intro hpar
        obtain ⟨a, r', ha, hr'_abs, hr'_den, hr₀_eq, _, hpar'⟩ :=
          exists_evenCFVal_step_pos hr₀_pos hr₀_lt (Or.inr hpar)
        obtain ⟨L', heven', hL', hval'⟩ :=
          (ih r'.den (by omega) r' rfl hr'_abs).1 (hpar' hpar)
        refine ⟨a :: L', ?_, ?_, ?_⟩
        · rcases heven' with ⟨k, hk⟩
          exact ⟨k, by simp [hk]; omega⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ha
          · exact hL' x hx'
        · rw [evenCFVal_cons, hval', ← hr₀_eq]
    rcases lt_trichotomy r 0 with hneg | rfl | hpos
    · have hnr_den : (-r).den = d := by simpa using hd
      have hnr_pos : 0 < -r := neg_pos.mpr hneg
      have hnr_lt : -r < 1 := by rw [abs_lt] at habs; linarith
      have hnr := hpos_case (-r) hnr_den hnr_pos hnr_lt
      constructor
      · intro ⟨hden, hnum⟩
        obtain ⟨L, heven, hL, hval⟩ := hnr.1 ⟨by simpa using hden, by simpa using hnum.neg⟩
        refine ⟨L.map (- ·), by simpa using heven, ?_, ?_⟩
        · intro x hx
          rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
          exact neg_ne_zero.mpr (hL y hy)
        · rw [evenCFVal_map_neg, hval, neg_neg]
      · intro ⟨hden, hnum⟩
        obtain ⟨L, hodd, hL, hval⟩ := hnr.2 ⟨by simpa using hden, by simpa using hnum.neg⟩
        refine ⟨L.map (- ·), by simpa using hodd, ?_, ?_⟩
        · intro x hx
          rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
          exact neg_ne_zero.mpr (hL y hy)
        · rw [evenCFVal_map_neg, hval, neg_neg]
    · constructor
      · intro _
        exact ⟨[], ⟨0, rfl⟩, fun _ h ↦ by simp at h, rfl⟩
      · intro ⟨hden, _⟩
        simp at hden
    · exact hpos_case r hd hpos ((abs_lt.mp habs).2)

/-- Every rational number $r \in (-1, 1)$ with odd denominator and even numerator has an
even-length even continued fraction expansion with nonzero entries. -/
theorem exists_evenCFVal_eq {r : ℚ} (habs : |r| < 1) (hden : Odd r.den) (hnum : Even r.num) :
    ∃ L : List ℤ, Even L.length ∧ (∀ a ∈ L, a ≠ 0) ∧ evenCFVal L = r :=
  (exists_evenCFVal_aux r.den r rfl habs).1 ⟨hden, hnum⟩

/-- Bijection between even-length nonzero integer lists and reduced rationals $r \in (-1, 1)$
with odd denominator and even numerator. -/
noncomputable def evenCFEquiv :
    EvenCFList ≃ { r : ℚ // |r| < 1 ∧ Odd r.den ∧ Even r.num } :=
  Equiv.ofBijective
    (fun L : EvenCFList ↦
      ⟨evenCFVal L.val, evenCFVal_abs_lt_one L.property.2,
        evenCFVal_parity_of_even L.property.1 L.property.2⟩)
    ⟨fun L₁ L₂ h ↦
        Subtype.ext <| evenCFVal_injective L₁.property.2 L₂.property.2 (congrArg Subtype.val h),
      fun ⟨r, habs, hden, hnum⟩ ↦ by
        obtain ⟨L, heven, hL, hval⟩ := exists_evenCFVal_eq habs hden hnum
        exact ⟨⟨L, heven, hL⟩, Subtype.ext hval⟩⟩

/-- Forward evaluation of `evenCFEquiv`. -/
@[simp, grind =] lemma evenCFEquiv_apply (L : EvenCFList) :
    (evenCFEquiv L).val = evenCFVal L.val := by rfl

/-- Evaluating `evenCFVal` on the inverse image of `evenCFEquiv` recovers the rational slope. -/
@[simp, grind =] lemma evenCFVal_evenCFEquiv_symm
    (r : { r : ℚ // |r| < 1 ∧ Odd r.den ∧ Even r.num }) :
    evenCFVal (evenCFEquiv.symm r).val = r.val :=
  congrArg Subtype.val (evenCFEquiv.apply_symm_apply r)

end EvenCF

section SchubertDuality

private lemma cfMat_transpose (a : ℤ) : (cfMat a).transpose = cfMat a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cfMat_def]

/-- Reversing the list of partial quotients transposes the continued-fraction matrix product. -/
theorem cfProd_reverse (L : List ℤ) : cfProd L.reverse = (cfProd L).transpose := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.reverse_cons, cfProd_append, cfProd_cons, cfProd_nil, Matrix.mul_one, ih,
      cfProd_cons, Matrix.transpose_mul, cfMat_transpose]

private def diagSign : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 0], ![0, -1]]

private lemma diagSign_mul_self : diagSign * diagSign = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagSign, Matrix.mul_apply, Fin.sum_univ_two]

private lemma diagSign_transpose : diagSign.transpose = diagSign := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagSign]

private lemma cfMat_neg (a : ℤ) : cfMat (-a) = -(diagSign * cfMat a * diagSign) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cfMat_def, diagSign]

private lemma cfProd_map_neg (L : List ℤ) :
    cfProd (L.map (- ·)) = (-1 : ℤ) ^ L.length • (diagSign * cfProd L * diagSign) := by
  induction L with
  | nil => simp [diagSign_mul_self]
  | cons a L ih =>
    rw [List.map_cons, cfProd_cons, cfMat_neg, ih, cfProd_cons, List.length_cons, pow_succ',
      Matrix.mul_smul, neg_mul, smul_neg, ← neg_smul, neg_one_mul]
    congr 1
    calc
      diagSign * cfMat a * diagSign * (diagSign * cfProd L * diagSign)
          = diagSign * cfMat a * (diagSign * diagSign) * cfProd L * diagSign := by
            simp only [Matrix.mul_assoc]
      _ = diagSign * (cfMat a * cfProd L) * diagSign := by
            rw [diagSign_mul_self, Matrix.mul_one]
            simp only [Matrix.mul_assoc]

private lemma cfProd_neg_reverse_of_even {L : List ℤ} (heven : Even L.length) :
    cfProd (L.map (- ·)).reverse = diagSign * (cfProd L).transpose * diagSign := by
  rw [cfProd_reverse, cfProd_map_neg, heven.neg_one_pow, one_smul,
    Matrix.transpose_mul, Matrix.transpose_mul, diagSign_transpose, Matrix.mul_assoc]

private lemma cfRaw_neg_reverse_entries {L : List ℤ} (heven : Even L.length) :
    cfRawNum ((L.map (- ·)).reverse.map (2 * ·)) = -cfProd (L.map (2 * ·)) 1 0 ∧
      cfRawDen ((L.map (- ·)).reverse.map (2 * ·)) = cfRawDen (L.map (2 * ·)) := by
  have hmap : (L.map (- ·)).reverse.map (2 * ·) = ((L.map (2 * ·)).map (- ·)).reverse := by
    rw [List.map_reverse, List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left fun x _ ↦ by simp [mul_neg]
  have heven2 : Even (L.map (2 * ·)).length := by simpa using heven
  have hprod := cfProd_neg_reverse_of_even heven2
  rw [hmap]
  constructor
  · simp only [cfRawNum_def, cfRawVec_def, hprod, diagSign, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · simp only [cfRawDen_def, cfRawVec_def, hprod, diagSign, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

/-- Schubert reversal-negation duality preserves the denominator of an even-length even continued
fraction. -/
theorem evenCFVal_neg_reverse_den {L : List ℤ} (heven : Even L.length) (hL : ∀ a ∈ L, a ≠ 0) :
    (evenCFVal (L.map (- ·)).reverse).den = (evenCFVal L).den := by
  have hL' : ∀ a ∈ (L.map (- ·)).reverse, a ≠ 0 := by
    intro a ha
    rw [List.mem_reverse, List.mem_map] at ha
    rcases ha with ⟨b, hb, rfl⟩
    exact neg_ne_zero.mpr (hL b hb)
  have hden_eq := (cfRaw_neg_reverse_entries heven).2
  have hd_ne : cfRawDen (L.map (2 * ·)) ≠ 0 := (cfRaw_map_two_mul hL).1
  have hsign_eq :
      cfSign ((L.map (- ·)).reverse.map (2 * ·)) = cfSign (L.map (2 * ·)) := by
    rw [cfSign_def, cfSign_def, hden_eq]
    simp [hd_ne]
  have h1 := (evenCFVal_num_den_eq_cfSign hL).2
  have h2 := (evenCFVal_num_den_eq_cfSign hL').2
  rw [hsign_eq, hden_eq] at h2
  have heqZ : ((evenCFVal (L.map (- ·)).reverse).den : ℤ) = ((evenCFVal L).den : ℤ) :=
    h2.symm.trans h1
  exact_mod_cast heqZ

/-- Schubert reversal-negation duality: the numerators of $[2a_1, \dots, 2a_{2m}]$ and
$[-2a_{2m}, \dots, -2a_1]$ are multiplicative inverses modulo their common denominator. -/
theorem evenCFVal_neg_reverse_mul_mod {L : List ℤ} (heven : Even L.length)
    (hL : ∀ a ∈ L, a ≠ 0) :
    ((evenCFVal L).num : ZMod (evenCFVal L).den) *
        ((evenCFVal (L.map (- ·)).reverse).num : ZMod (evenCFVal L).den) = 1 := by
  have hL' : ∀ a ∈ (L.map (- ·)).reverse, a ≠ 0 := by
    intro a ha
    rw [List.mem_reverse, List.mem_map] at ha
    rcases ha with ⟨b, hb, rfl⟩
    exact neg_ne_zero.mpr (hL b hb)
  obtain ⟨hnum_eq, hden_eq⟩ := cfRaw_neg_reverse_entries heven
  have hd_ne : cfRawDen (L.map (2 * ·)) ≠ 0 := (cfRaw_map_two_mul hL).1
  have hsign_eq :
      cfSign ((L.map (- ·)).reverse.map (2 * ·)) = cfSign (L.map (2 * ·)) := by
    rw [cfSign_def, cfSign_def, hden_eq]
    simp [hd_ne]
  set ε : ℤ := cfSign (L.map (2 * ·))
  have hε_sq : ε * ε = 1 := by
    rcases cfSign_eq_one_or_neg_one (L.map (2 * ·)) with h | h <;> simp [ε, h]
  have hnum1 : (evenCFVal L).num = ε * cfProd (L.map (2 * ·)) 0 1 := by
    rw [← (evenCFVal_num_den_eq_cfSign hL).1]
    simp [ε, cfRawNum_def, cfRawVec_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hden1 : ((evenCFVal L).den : ℤ) = ε * cfProd (L.map (2 * ·)) 1 1 := by
    rw [← (evenCFVal_num_den_eq_cfSign hL).2]
    simp [ε, cfRawDen_def, cfRawVec_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hnum2 : (evenCFVal (L.map (- ·)).reverse).num = -ε * cfProd (L.map (2 * ·)) 1 0 := by
    rw [← (evenCFVal_num_den_eq_cfSign hL').1, hsign_eq, hnum_eq]
    ring
  have hdet : (cfProd (L.map (2 * ·))).det = 1 := by
    rw [det_cfProd, List.length_map, heven.neg_one_pow]
  rw [Matrix.det_fin_two] at hdet
  have hbez : (evenCFVal L).num * (evenCFVal (L.map (- ·)).reverse).num =
      1 - ε * cfProd (L.map (2 * ·)) 0 0 * ((evenCFVal L).den : ℤ) := by
    rw [hnum1, hnum2, hden1]
    linear_combination
      (cfProd (L.map (2 * ·)) 0 0 * cfProd (L.map (2 * ·)) 1 1 -
        cfProd (L.map (2 * ·)) 0 1 * cfProd (L.map (2 * ·)) 1 0) * hε_sq + hdet
  have hcast := congrArg (Int.cast : ℤ → ZMod (evenCFVal L).den) hbez
  push_cast at hcast
  simpa [ZMod.natCast_self] using hcast

end SchubertDuality

section SignChangesAndPosCF

/-- Number of sign changes between consecutive nonzero terms of an integer list. -/
def signChanges : List ℤ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: t =>
      (if (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b) then 1 else 0) + signChanges (b :: t)

/-- The empty list has zero sign changes. -/
@[simp, grind =] lemma signChanges_nil : signChanges [] = 0 := by rfl

/-- A singleton list has zero sign changes. -/
@[simp, grind =] lemma signChanges_singleton (a : ℤ) : signChanges [a] = 0 := by rfl

/-- Recurrence for `signChanges` on lists of length at least $2$. -/
@[simp, grind =] lemma signChanges_cons_cons (a b : ℤ) (t : List ℤ) :
    signChanges (a :: b :: t) =
      (if (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b) then 1 else 0) + signChanges (b :: t) := by rfl

/-- Negating every element of a list preserves its number of sign changes. -/
theorem signChanges_map_neg (L : List ℤ) : signChanges (L.map (- ·)) = signChanges L := by
  match L with
  | [] => rfl
  | [_] => rfl
  | a :: b :: t =>
    simp only [List.map_cons, signChanges_cons_cons]
    have hiff : ((0 < -a ∧ -b < 0) ∨ (-a < 0 ∧ 0 < -b)) ↔
        ((0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b)) := by omega
    rw [if_congr hiff rfl rfl]
    exact congrArg _ (signChanges_map_neg (b :: t))

private lemma signChanges_append_pair (L : List ℤ) (a b : ℤ) :
    signChanges (L ++ [a, b]) =
      signChanges (L ++ [a]) + (if (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b) then 1 else 0) := by
  match L with
  | [] => simp
  | [c] => simp
  | c :: d :: t =>
    simp only [List.cons_append, signChanges_cons_cons]
    rw [show d :: (t ++ [a, b]) = (d :: t) ++ [a, b] from rfl,
      signChanges_append_pair (d :: t) a b, show (d :: t) ++ [a] = d :: (t ++ [a]) from rfl,
      add_assoc]

/-- Reversing a list preserves its number of sign changes. -/
theorem signChanges_reverse (L : List ℤ) : signChanges L.reverse = signChanges L := by
  match L with
  | [] => rfl
  | [_] => rfl
  | a :: b :: t =>
    rw [List.reverse_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      signChanges_append_pair, ← List.reverse_cons, signChanges_reverse (b :: t),
      signChanges_cons_cons, add_comm]
    congr 1
    have hiff : ((0 < b ∧ a < 0) ∨ (b < 0 ∧ 0 < a)) ↔
        ((0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b)) := by omega
    exact if_congr hiff rfl rfl

/-- The number of sign changes in a list is at most its length minus one. -/
theorem signChanges_le_length_sub_one (L : List ℤ) : signChanges L ≤ L.length - 1 := by
  match L with
  | [] => simp
  | [_] => simp
  | a :: b :: t =>
    have ih := signChanges_le_length_sub_one (b :: t)
    simp only [signChanges_cons_cons, List.length_cons] at ih ⊢
    split_ifs <;> omega

/-- For any list of nonzero integers, `signChanges L` is bounded above by
$\sum_{a \in L} 2 |a|$. -/
theorem signChanges_le_sum_two_mul_natAbs {L : List ℤ} (hL : ∀ a ∈ L, a ≠ 0) :
    signChanges L ≤ (L.map (fun a ↦ 2 * a.natAbs)).sum := by
  have hlen : L.length ≤ (L.map (fun a ↦ 2 * a.natAbs)).sum := by
    induction L with
    | nil => simp
    | cons a t ih =>
      have ha : 1 ≤ a.natAbs := Int.natAbs_pos.mpr (hL a List.mem_cons_self)
      have ht := ih (fun x hx ↦ hL x (List.mem_cons_of_mem a hx))
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  have hsc := signChanges_le_length_sub_one L
  omega

/-- Sum of partial quotients of the standard positive Euclidean continued fraction of $p / q$. -/
def posCFSum (q p : ℕ) : ℕ :=
  if q = 0 then 0 else p / q + posCFSum (p % q) q
termination_by q
decreasing_by exact Nat.mod_lt p (Nat.pos_of_ne_zero ‹_›)

/-- Base case of `posCFSum` when the first argument is $0$. -/
@[simp, grind =] lemma posCFSum_zero_left (p : ℕ) : posCFSum 0 p = 0 := by
  rw [posCFSum]; simp

/-- Euclidean recurrence step of `posCFSum`. -/
lemma posCFSum_step {q : ℕ} (hq : q ≠ 0) (p : ℕ) :
    posCFSum q p = p / q + posCFSum (p % q) q := by
  conv_lhs => rw [posCFSum]
  simp [hq]

private lemma posCFSum_sub_eq_of_two_mul_lt {q p : ℕ} (hq : 0 < q) (h2q : 2 * q < p) :
    posCFSum (p - q) p = posCFSum q p := by
  have hpq_ne : p - q ≠ 0 := by omega
  have hq_ne : q ≠ 0 := Nat.ne_of_gt hq
  have hdiv1 : p / (p - q) = 1 :=
    Nat.div_eq_of_lt_le (by omega) (by omega)
  have hmod1 : p % (p - q) = q := by
    have := Nat.div_add_mod p (p - q)
    rw [hdiv1] at this
    omega
  have hp_eq : p = (p - q) + q := by omega
  have hdiv2 : p / q = (p - q) / q + 1 := by
    conv_lhs => rw [hp_eq]
    exact Nat.add_div_right (p - q) hq
  have hmod2 : p % q = (p - q) % q := by
    conv_lhs => rw [hp_eq]
    exact Nat.add_mod_right (p - q) q
  rw [posCFSum_step hpq_ne p, hdiv1, hmod1, posCFSum_step hq_ne (p - q),
    posCFSum_step hq_ne p, hdiv2, hmod2]
  omega

/-- Complement symmetry of the positive continued-fraction partial-quotient sum:
`posCFSum (p - q) p = posCFSum q p` for $0 < q < p$. -/
theorem posCFSum_sub_eq {q p : ℕ} (hq : 0 < q) (hqp : q < p) :
    posCFSum (p - q) p = posCFSum q p := by
  rcases lt_trichotomy (2 * q) p with hlt | heq | hgt
  · exact posCFSum_sub_eq_of_two_mul_lt hq hlt
  · rw [show p - q = q by omega]
  · have h := posCFSum_sub_eq_of_two_mul_lt (q := p - q) (p := p) (by omega) (by omega)
    rw [show p - (p - q) = q by omega] at h
    exact h.symm

private lemma posCFSum_evenCFVal_cons_pos {a : ℤ} (ha : 0 < a) {L : List ℤ}
    (hL : ∀ x ∈ L, x ≠ 0)
    (ih : posCFSum (evenCFVal L).num.natAbs (evenCFVal L).den =
      (L.map (fun x ↦ 2 * x.natAbs)).sum - signChanges L) :
    posCFSum (evenCFVal (a :: L)).num.natAbs (evenCFVal (a :: L)).den =
      ((a :: L).map (fun x ↦ 2 * x.natAbs)).sum - signChanges (a :: L) := by
  set r : ℚ := evenCFVal L
  set q : ℕ := r.num.natAbs
  set p : ℕ := r.den
  set k : ℕ := a.natAbs
  have hk_pos : 0 < k := Int.natAbs_pos.mpr (ne_of_gt ha)
  have ha_eq : a = (k : ℤ) := (Int.natAbs_of_nonneg (le_of_lt ha)).symm
  have hp_pos : 0 < p := r.den_pos
  have hq_lt_p : q < p := by
    have habs : |r| < 1 := evenCFVal_abs_lt_one hL
    have hq_rat : (q : ℚ) / (p : ℚ) = |r| := by
      rw [← r.num_div_den, abs_div, abs_of_pos (a := (p : ℚ)) (Nat.cast_pos.mpr hp_pos)]
      congr 1
      rw [show (q : ℚ) = ((r.num.natAbs : ℤ) : ℚ) by rfl, Int.natCast_natAbs, Int.cast_abs]
    rw [← hq_rat, div_lt_one (Nat.cast_pos.mpr hp_pos)] at habs
    exact_mod_cast habs
  set D : ℤ := 2 * a * (p : ℤ) + r.num
  have hD_pos : 0 < D := by
    have h1 : -(p : ℤ) < r.num := by omega
    nlinarith [show (1 : ℤ) ≤ a by omega, show (1 : ℤ) ≤ (p : ℤ) by omega]
  have hcop_pD : Int.gcd (p : ℤ) D = 1 := by
    have h1 : Int.gcd (p : ℤ) (r.num + 2 * a * (p : ℤ)) = Int.gcd (p : ℤ) r.num := by
      simpa [mul_comm, mul_assoc] using Int.gcd_add_mul_right_right (p : ℤ) r.num (2 * a)
    rw [show D = r.num + 2 * a * (p : ℤ) by dsimp [D]; ring, h1, Int.gcd_comm]
    exact int_gcd_rat_num_den r
  have hval_eq : evenCFVal (a :: L) = (p : ℚ) / (D.toNat : ℚ) := by
    rw [evenCFVal_cons]
    have hD_cast : (D.toNat : ℚ) = (D : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg (le_of_lt hD_pos)
    have hpq_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp_pos)
    rw [hD_cast]
    change (2 * (a : ℚ) + r)⁻¹ = (p : ℚ) / (D : ℚ)
    rw [← r.num_div_den]
    change (2 * (a : ℚ) + (r.num : ℚ) / (p : ℚ))⁻¹ = (p : ℚ) / (D : ℚ)
    have hsum : 2 * (a : ℚ) + (r.num : ℚ) / (p : ℚ) = (D : ℚ) / (p : ℚ) := by
      dsimp [D]
      push_cast
      field_simp [hpq_ne]
    rw [hsum, inv_div]
  have hcop_nat : Int.gcd (p : ℤ) (D.toNat : ℤ) = 1 := by
    rwa [Int.toNat_of_nonneg (le_of_lt hD_pos)]
  have hnd : (evenCFVal (a :: L)).num = (p : ℤ) ∧ (evenCFVal (a :: L)).den = D.toNat := by
    rw [hval_eq]
    exact rat_num_den_of_coprime_pos (by omega) hcop_nat
  have hnum_abs : (evenCFVal (a :: L)).num.natAbs = p := by
    rw [hnd.1]; exact Int.natAbs_natCast p
  rw [hnum_abs, hnd.2]
  have hsc_le : signChanges L ≤ (L.map (fun x ↦ 2 * x.natAbs)).sum :=
    signChanges_le_sum_two_mul_natAbs hL
  cases L with
  | nil =>
    have hr0 : r.num = 0 := rfl
    have hp1 : p = 1 := rfl
    have hD_eq : D = ((2 * k : ℕ) : ℤ) := by
      dsimp [D]; rw [ha_eq, hr0, hp1]; push_cast; ring
    have hD_val : D.toNat = 2 * k := by rw [hD_eq, Int.toNat_natCast]
    rw [hD_val, hp1, posCFSum_step one_ne_zero (2 * k), Nat.div_one, Nat.mod_one,
      posCFSum_zero_left]
    simp [k]
  | cons b t =>
    have hb : b ≠ 0 := hL b List.mem_cons_self
    have ht : ∀ x ∈ t, x ≠ 0 := fun x hx ↦ hL x (List.mem_cons_of_mem b hx)
    rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
    · have hr_neg : r < 0 := (evenCFVal_neg_iff ht b hb).mpr hb_neg
      have hr_num_neg : r.num < 0 := Rat.num_neg.mpr hr_neg
      have hq_pos : 0 < q := Int.natAbs_pos.mpr (ne_of_lt hr_num_neg)
      have hD_val : D.toNat = p * (2 * k - 1) + (p - q) := by
        have hnum_eq : r.num = -(q : ℤ) := by omega
        have hnat : p * (2 * k - 1) + (p - q) + q = 2 * k * p := by
          have h1 : p * (2 * k - 1) + p = 2 * k * p := by
            have h2k : 2 * k - 1 + 1 = 2 * k := by omega
            calc
              p * (2 * k - 1) + p = p * (2 * k - 1 + 1) := by ring
              _ = p * (2 * k) := by rw [h2k]
              _ = 2 * k * p := by ring
          omega
        have hD_eq : D = ((p * (2 * k - 1) + (p - q) : ℕ) : ℤ) := by
          have hnatZ : ((p * (2 * k - 1) + (p - q) : ℕ) : ℤ) + (q : ℤ) =
              2 * (k : ℤ) * (p : ℤ) := by exact_mod_cast hnat
          dsimp [D]
          rw [ha_eq, hnum_eq]
          linarith
        rw [hD_eq, Int.toNat_natCast]
      rw [hD_val, posCFSum_step (Nat.ne_of_gt hp_pos),
        Nat.mul_add_div hp_pos, Nat.div_eq_of_lt (show p - q < p by omega), add_zero,
        Nat.mul_add_mod, Nat.mod_eq_of_lt (show p - q < p by omega),
        posCFSum_sub_eq hq_pos hq_lt_p, ih]
      simp only [List.map_cons, List.sum_cons, signChanges_cons_cons]
      have hcond : (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b) := Or.inl ⟨ha, hb_neg⟩
      simp only [hcond, ↓reduceIte]
      simp only [List.map_cons, List.sum_cons] at hsc_le
      omega
    · have hr_pos : 0 < r := (evenCFVal_pos_iff ht b hb).mpr hb_pos
      have hr_num_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
      have hD_val : D.toNat = p * (2 * k) + q := by
        have hnum_eq : r.num = (q : ℤ) := by omega
        have hD_eq : D = ((p * (2 * k) + q : ℕ) : ℤ) := by
          dsimp [D]; rw [ha_eq, hnum_eq]; ring
        rw [hD_eq, Int.toNat_natCast]
      rw [hD_val, posCFSum_step (Nat.ne_of_gt hp_pos),
        Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hq_lt_p, add_zero,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hq_lt_p, ih]
      simp only [List.map_cons, List.sum_cons, signChanges_cons_cons]
      have hcond : ¬((0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b)) := by omega
      simp only [hcond, ↓reduceIte, zero_add]
      simp only [List.map_cons, List.sum_cons] at hsc_le
      omega

/-- Crossing-number continued-fraction identity: for every list $L$ of nonzero integers, the sum of
partial quotients of the positive continued fraction of $|[2a_1, \dots, 2a_n]|$ equals
$\sum_{a \in L} 2 |a|$ minus the number of sign changes in $L$. -/
theorem posCFSum_evenCFVal {L : List ℤ} (hL : ∀ a ∈ L, a ≠ 0) :
    posCFSum (evenCFVal L).num.natAbs (evenCFVal L).den =
      (L.map (fun a ↦ 2 * a.natAbs)).sum - signChanges L := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have ha : a ≠ 0 := hL a List.mem_cons_self
    have ht : ∀ x ∈ t, x ≠ 0 := fun x hx ↦ hL x (List.mem_cons_of_mem a hx)
    rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
    · have ht_neg : ∀ x ∈ t.map (- ·), x ≠ 0 := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        exact neg_ne_zero.mpr (ht y hy)
      have hsum_neg : ∀ M : List ℤ,
          ((M.map (- ·)).map (fun x ↦ 2 * x.natAbs)).sum =
            (M.map (fun x ↦ 2 * x.natAbs)).sum := by
        intro M
        rw [List.map_map]
        congr 1
        exact List.map_congr_left fun x _ ↦ by simp
      have ih_neg : posCFSum (evenCFVal (t.map (- ·))).num.natAbs
          (evenCFVal (t.map (- ·))).den =
          ((t.map (- ·)).map (fun x ↦ 2 * x.natAbs)).sum - signChanges (t.map (- ·)) := by
        rw [evenCFVal_map_neg, Rat.neg_num, Int.natAbs_neg, Rat.neg_den, hsum_neg,
          signChanges_map_neg]
        exact ih ht
      have hstep := posCFSum_evenCFVal_cons_pos (neg_pos.mpr ha_neg) ht_neg ih_neg
      rw [show (-a) :: t.map (- ·) = (a :: t).map (- ·) from rfl,
        evenCFVal_map_neg, Rat.neg_num, Int.natAbs_neg, Rat.neg_den,
        hsum_neg, signChanges_map_neg] at hstep
      exact hstep
    · exact posCFSum_evenCFVal_cons_pos ha_pos ht (ih ht)

end SignChangesAndPosCF

section ConcreteWitnesses

/-- Concrete witness: $[2, -2] = 2 / 3$. -/
theorem evenCFVal_one_neg_one : evenCFVal [1, -1] = 2 / 3 := by
  simp; norm_num

/-- Concrete witness: $[1, -1]$ has $1$ sign change. -/
theorem signChanges_one_neg_one : signChanges [1, -1] = 1 := by
  decide

/-- Concrete witness: the positive continued-fraction sum of $2 / 3$ is $3$. -/
theorem posCFSum_two_three : posCFSum 2 3 = 3 := by
  rw [posCFSum_step (by decide), posCFSum_step (by decide)]
  simp

/-- Concrete witness: $[2, 2] = 2 / 5$. -/
theorem evenCFVal_one_one : evenCFVal [1, 1] = 2 / 5 := by
  simp; norm_num

/-- Concrete witness: $[1, 1]$ has $0$ sign changes. -/
theorem signChanges_one_one : signChanges [1, 1] = 0 := by
  decide

/-- Concrete witness: the positive continued-fraction sum of $2 / 5$ is $4$. -/
theorem posCFSum_two_five : posCFSum 2 5 = 4 := by
  rw [posCFSum_step (by decide), posCFSum_step (by decide)]
  simp

end ConcreteWitnesses

end
end KnotTheory.TwoBridge
