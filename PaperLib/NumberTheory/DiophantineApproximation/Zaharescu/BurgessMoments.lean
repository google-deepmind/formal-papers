/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Complete character sums for the Burgess bound

The even moment of a short Jacobi sum modulo an odd squarefree integer is controlled by
complete sums. We combine the quadratic Weil bound for nonsquare polynomials with a count
of tuples whose polynomial reduces to a square at selected primes.
-/

public section

open scoped BigOperators
open Polynomial Finset Real

namespace Zaharescu

/-- Exact type signature of `FiniteField.abs_sum_quadraticChar_eval_le_of_monic_not_isSquare`
from `PaperLib/NumberTheory/LegendreSymbol/QuadraticWeilBound.lean`. -/
@[expose] def QuadraticWeilHyp : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (_ : ringChar F ≠ 2) {f : F[X]} (_ : f.Monic) (_ : 1 ≤ f.natDegree)
    (_ : ¬ IsSquare f),
    |∑ a : F, (quadraticChar F (f.eval a) : ℝ)| ≤
      ((f.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card F)

/-! ### Complete Tuple Sums and Squarefree Weil Bound -/

/-- Complete character sum over `x ∈ {0, ..., d - 1}` of `∏ i, jacobiSym (x + h i) d`. -/
def completeTupleSum (d r : ℕ) (h : Fin (2 * r) → ℤ) : ℝ :=
  ∑ x ∈ Finset.range d, ∏ i : Fin (2 * r), (jacobiSym ((x : ℤ) + h i) d : ℝ)

lemma abs_jacobiSym_le_one (a : ℤ) (b : ℕ) : |(jacobiSym a b : ℝ)| ≤ 1 := by
  rcases jacobiSym.trichotomy a b with h | h | h <;> simp [h]

/-- A real-valued form of the pointwise product bound, with explicit index functions. -/
lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
  Finset.prod_le_prod₀ hf hfg

lemma abs_completeTupleSum_le (d r : ℕ) (h : Fin (2 * r) → ℤ) :
    |completeTupleSum d r h| ≤ (d : ℝ) := by
  unfold completeTupleSum
  calc
    |∑ x ∈ Finset.range d, ∏ i : Fin (2 * r), (jacobiSym ((x : ℤ) + h i) d : ℝ)|
        ≤ ∑ x ∈ Finset.range d, |∏ i : Fin (2 * r), (jacobiSym ((x : ℤ) + h i) d : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ Finset.range d, (1 : ℝ) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [Finset.abs_prod]
          calc
            ∏ i : Fin (2 * r), |(jacobiSym ((x : ℤ) + h i) d : ℝ)|
                ≤ ∏ _i : Fin (2 * r), (1 : ℝ) :=
                  prod_le_prod_nonneg _ _ _ (fun i _ ↦ abs_nonneg _)
                    (fun i _ ↦ abs_jacobiSym_le_one _ _)
            _ = 1 := by simp
    _ = (d : ℝ) := by simp

lemma completeTupleSum_eq_sum_zmod {d : ℕ} [NeZero d] (r : ℕ) (h : Fin (2 * r) → ℤ) :
    completeTupleSum d r h =
      ∑ x : ZMod d, ∏ i : Fin (2 * r), (jacobiSym ((x.val : ℤ) + h i) d : ℝ) := by
  unfold completeTupleSum
  refine Finset.sum_bij (fun x _ ↦ (x : ZMod d)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro x hx y hy hxy
    have hx' : x < d := Finset.mem_range.mp hx
    have hy' : y < d := Finset.mem_range.mp hy
    have := congrArg ZMod.val hxy
    rwa [ZMod.val_natCast_of_lt hx', ZMod.val_natCast_of_lt hy'] at this
  · intro x _
    refine ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
  · intro x hx
    have hx' : x < d := Finset.mem_range.mp hx
    simp [ZMod.val_natCast_of_lt hx']

lemma completeTupleSum_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b)
    (r : ℕ) (h : Fin (2 * r) → ℤ) :
    completeTupleSum (a * b) r h = completeTupleSum a r h * completeTupleSum b r h := by
  have : NeZero a := ⟨ha⟩
  have : NeZero b := ⟨hb⟩
  have : NeZero (a * b) := ⟨mul_ne_zero ha hb⟩
  rw [completeTupleSum_eq_sum_zmod, completeTupleSum_eq_sum_zmod, completeTupleSum_eq_sum_zmod]
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  let e := ZMod.chineseRemainder hcop
  refine Fintype.sum_equiv e _ _ fun x ↦ ?_
  have hxa : ∀ i : Fin (2 * r), ((x.val : ℤ) + h i) ≡ (((e x).1.val : ℤ) + h i) [ZMOD a] :=
    fun i ↦ by
      have h1 : (x.val : ZMod a) = ((e x).1.val : ZMod a) := by
        simp [e, ZMod.chineseRemainder]
      have h2 : (x.val : ℤ) ≡ ((e x).1.val : ℤ) [ZMOD a] := by
        rw [← ZMod.intCast_eq_intCast_iff]
        simpa using h1
      exact h2.add_right (h i)
  have hxb : ∀ i : Fin (2 * r), ((x.val : ℤ) + h i) ≡ (((e x).2.val : ℤ) + h i) [ZMOD b] :=
    fun i ↦ by
      have h1 : (x.val : ZMod b) = ((e x).2.val : ZMod b) := by
        simp [e, ZMod.chineseRemainder]
      have h2 : (x.val : ℤ) ≡ ((e x).2.val : ℤ) [ZMOD b] := by
        rw [← ZMod.intCast_eq_intCast_iff]
        simpa using h1
      exact h2.add_right (h i)
  calc
    ∏ i : Fin (2 * r), (jacobiSym ((x.val : ℤ) + h i) (a * b) : ℝ)
        = ∏ i : Fin (2 * r),
            ((jacobiSym ((x.val : ℤ) + h i) a : ℝ) * (jacobiSym ((x.val : ℤ) + h i) b : ℝ)) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [jacobiSym.mul_right]
          push_cast
          rfl
    _ = (∏ i : Fin (2 * r), (jacobiSym ((x.val : ℤ) + h i) a : ℝ)) *
        (∏ i : Fin (2 * r), (jacobiSym ((x.val : ℤ) + h i) b : ℝ)) := Finset.prod_mul_distrib
    _ = (∏ i : Fin (2 * r), (jacobiSym (((e x).1.val : ℤ) + h i) a : ℝ)) *
        (∏ i : Fin (2 * r), (jacobiSym (((e x).2.val : ℤ) + h i) b : ℝ)) := by
          congr 1
          · refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [jacobiSym.mod_left' (hxa i)]
          · refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [jacobiSym.mod_left' (hxb i)]

/-- The monic degree `2r` polynomial `∏ i, (X + h i)` over `ZMod p`. -/
noncomputable def tuplePoly (p r : ℕ) (h : Fin (2 * r) → ℤ) : (ZMod p)[X] :=
  ∏ i : Fin (2 * r), (Polynomial.X + Polynomial.C (h i : ZMod p))

lemma tuplePoly_monic (p r : ℕ) (h : Fin (2 * r) → ℤ) : (tuplePoly p r h).Monic := by
  unfold tuplePoly
  exact Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_add_C _

lemma tuplePoly_natDegree {p : ℕ} [Fact p.Prime] (r : ℕ) (h : Fin (2 * r) → ℤ) :
    (tuplePoly p r h).natDegree = 2 * r := by
  unfold tuplePoly
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ ↦ Polynomial.monic_X_add_C _)]
  simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]

private lemma rootMultiplicity_prod_eq_sum {K : Type*} [Field K] {ι : Type*}
    (s : Finset ι) (f : ι → K[X]) (c : K) (hprod : ∏ i ∈ s, f i ≠ 0) :
    Polynomial.rootMultiplicity c (∏ i ∈ s, f i) =
        ∑ i ∈ s, Polynomial.rootMultiplicity c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hprod ⊢
    rw [Finset.sum_insert ha]
    rw [Polynomial.rootMultiplicity_mul hprod]
    congr 1
    exact ih (right_ne_zero_of_mul hprod)

lemma exists_partner_of_isSquare_tuplePoly {p : ℕ} [Fact p.Prime] {r : ℕ}
    {h : Fin (2 * r) → ℤ} (hsq : IsSquare (tuplePoly p r h)) (i : Fin (2 * r)) :
    ∃ j : Fin (2 * r), j ≠ i ∧ (h j : ZMod p) = (h i : ZMod p) := by
  rcases hsq with ⟨g, hg⟩
  have hne : tuplePoly p r h ≠ 0 := (tuplePoly_monic p r h).ne_zero
  have hgne : g ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hg
    exact hne hg
  let c : ZMod p := -(h i : ZMod p)
  have heven : Even (Polynomial.rootMultiplicity c (tuplePoly p r h)) := by
    rw [hg, Polynomial.rootMultiplicity_mul (mul_ne_zero hgne hgne), ← two_mul]
    exact even_two_mul _
  have hmult : Polynomial.rootMultiplicity c (tuplePoly p r h) =
      (Finset.univ.filter fun j : Fin (2 * r) ↦ (h j : ZMod p) = (h i : ZMod p)).card := by
    unfold tuplePoly
    rw [rootMultiplicity_prod_eq_sum _ _ _ hne]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlin : (Polynomial.X + Polynomial.C (h j : ZMod p)) =
        Polynomial.X - Polynomial.C (-(h j : ZMod p)) := by
      simp [sub_neg_eq_add]
    rw [hlin, Polynomial.rootMultiplicity_X_sub_C]
    by_cases hji : (h j : ZMod p) = (h i : ZMod p)
    · have hc : c = -(h j : ZMod p) := by simp [c, hji]
      simp [hji, hc]
    · have hc : c ≠ -(h j : ZMod p) := by
        intro heq
        apply hji
        have := congrArg Neg.neg heq
        simpa [c] using this.symm
      simp [hji, hc]
  rw [hmult] at heven
  let S := Finset.univ.filter fun j : Fin (2 * r) ↦ (h j : ZMod p) = (h i : ZMod p)
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i, hiS⟩
  have hne1 : S.card ≠ 1 := by
    intro h1
    rw [h1] at heven
    exact Nat.not_even_one heven
  have hge2 : 1 < S.card := by omega
  obtain ⟨j, hjS, hji⟩ := Finset.exists_mem_ne hge2 i
  exact ⟨j, hji, (Finset.mem_filter.mp hjS).2⟩

lemma abs_completeTupleSum_prime_le (hWeil : QuadraticWeilHyp)
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {r : ℕ} (hr : 1 ≤ r)
    {h : Fin (2 * r) → ℤ} (hnsq : ¬ IsSquare (tuplePoly p r h)) :
    |completeTupleSum p r h| ≤ ((2 * r : ℝ) - 1) * Real.sqrt p := by
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  have hmon : (tuplePoly p r h).Monic := tuplePoly_monic p r h
  have hdeg : 1 ≤ (tuplePoly p r h).natDegree := by
    rw [tuplePoly_natDegree]
    omega
  have hW := hWeil (ZMod p) hchar hmon hdeg hnsq
  rw [tuplePoly_natDegree, ZMod.card] at hW
  have hsum : completeTupleSum p r h =
      ∑ a : ZMod p, (quadraticChar (ZMod p) ((tuplePoly p r h).eval a) : ℝ) := by
    rw [completeTupleSum_eq_sum_zmod]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    unfold tuplePoly
    rw [Polynomial.eval_prod, map_prod]
    push_cast
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    unfold legendreSym
    congr 1
    simp
  rw [hsum]
  simpa using hW

open scoped Classical in
/-- The product of primes `p ∣ d` where `tuplePoly p r h` is a square. -/
noncomputable def badDivisor (d r : ℕ) (h : Fin (2 * r) → ℤ) : ℕ :=
  ∏ p ∈ d.primeFactors.filter (fun p ↦ IsSquare (tuplePoly p r h)), p

open scoped Classical in
lemma badDivisor_dvd (d r : ℕ) (h : Fin (2 * r) → ℤ) : badDivisor d r h ∣ d := by
  unfold badDivisor
  calc
    ∏ p ∈ d.primeFactors.filter (fun p ↦ IsSquare (tuplePoly p r h)), p
        ∣ ∏ p ∈ d.primeFactors, p :=
          Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
    _ ∣ d := Nat.prod_primeFactors_dvd d

lemma badDivisor_pos {d : ℕ} (hd : d ≠ 0) (r : ℕ) (h : Fin (2 * r) → ℤ) :
    0 < badDivisor d r h := by
  exact Nat.pos_of_dvd_of_pos (badDivisor_dvd d r h) (Nat.pos_of_ne_zero hd)

open scoped Classical in
lemma abs_completeTupleSum_squarefree_le (hWeil : QuadraticWeilHyp)
    {d : ℕ} (hd : Squarefree d) (hodd : Odd d) {r : ℕ} (hr : 1 ≤ r)
    (h : Fin (2 * r) → ℤ) :
    |completeTupleSum d r h| ≤
      ((2 * r : ℝ) ^ d.primeFactors.card) * Real.sqrt d * Real.sqrt (badDivisor d r h) := by
  have hprod_d : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hd
  have hmul : completeTupleSum d r h = ∏ p ∈ d.primeFactors, completeTupleSum p r h := by
    have haux : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
        completeTupleSum (∏ p ∈ s, p) r h = ∏ p ∈ s, completeTupleSum p r h := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        simp [completeTupleSum]
      | insert p s hp ih =>
        intro hps
        rw [Finset.prod_insert hp, Finset.prod_insert hp]
        have hp_prime : p.Prime := hps p (Finset.mem_insert_self p s)
        have hs_prime : ∀ q ∈ s, q.Prime := fun q hq ↦ hps q (Finset.mem_insert_of_mem hq)
        have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
          refine Nat.Coprime.prod_right fun q hq ↦ ?_
          have hq_prime : q.Prime := hs_prime q hq
          exact (Nat.coprime_primes hp_prime hq_prime).mpr (fun heq ↦ hp (heq ▸ hq))
        have hs_ne : ∏ q ∈ s, q ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun q hq ↦ (hs_prime q hq).ne_zero
        rw [completeTupleSum_mul hp_prime.ne_zero hs_ne hcop, ih hs_prime]
    conv_lhs => rw [← hprod_d]
    exact haux d.primeFactors (fun p hp ↦ Nat.prime_of_mem_primeFactors hp)
  rw [hmul, Finset.abs_prod]
  let Sgood := d.primeFactors.filter (fun p ↦ ¬ IsSquare (tuplePoly p r h))
  let Sbad := d.primeFactors.filter (fun p ↦ IsSquare (tuplePoly p r h))
  have hdisj : Disjoint Sbad Sgood := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    exact h2 h1
  have hunion : Sbad ∪ Sgood = d.primeFactors := by
    ext p
    simp only [Sbad, Sgood, Finset.mem_union, Finset.mem_filter]
    tauto
  have hbound : ∀ p ∈ d.primeFactors,
      |completeTupleSum p r h| ≤
        (2 * r : ℝ) * Real.sqrt p * (if IsSquare (tuplePoly p r h) then Real.sqrt p else 1) := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hp_prime⟩
    have hp_dvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      intro h2
      rw [h2] at hp_dvd
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hp_dvd)
    by_cases hsq : IsSquare (tuplePoly p r h)
    · simp only [hsq, ↓reduceIte]
      have h1 : |completeTupleSum p r h| ≤ (p : ℝ) := abs_completeTupleSum_le p r h
      have hsqp : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg p)
      have h2r : (1 : ℝ) ≤ (2 * r : ℝ) := by
        have : (1 : ℕ) ≤ 2 * r := by omega
        exact_mod_cast this
      calc
        |completeTupleSum p r h| ≤ (p : ℝ) := h1
        _ = 1 * (p : ℝ) := (one_mul _).symm
        _ ≤ (2 * r : ℝ) * (p : ℝ) :=
            mul_le_mul_of_nonneg_right h2r (Nat.cast_nonneg p)
        _ = (2 * r : ℝ) * Real.sqrt p * Real.sqrt p := by
            rw [mul_assoc (2 * (r : ℝ)), hsqp]
    · simp only [hsq, ↓reduceIte, mul_one]
      have h1 := abs_completeTupleSum_prime_le hWeil hp2 hr hsq
      have h2 : ((2 * r : ℝ) - 1) ≤ (2 * r : ℝ) := by linarith
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))
  calc
    ∏ p ∈ d.primeFactors, |completeTupleSum p r h|
        ≤ ∏ p ∈ d.primeFactors,
            ((2 * r : ℝ) * Real.sqrt p * (if IsSquare (tuplePoly p r h) then Real.sqrt p else 1)) :=
          prod_le_prod_nonneg _ _ _ (fun _ _ ↦ abs_nonneg _) hbound
    _ = (∏ _p ∈ d.primeFactors, (2 * r : ℝ)) *
        (∏ p ∈ d.primeFactors, Real.sqrt p) *
        (∏ p ∈ d.primeFactors, (if IsSquare (tuplePoly p r h) then Real.sqrt p else 1)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    _ = ((2 * r : ℝ) ^ d.primeFactors.card) * Real.sqrt d * Real.sqrt (badDivisor d r h) := by
          congr 1
          · congr 1
            · simp
            · rw [← Real.sqrt_prod _ (fun p _ ↦ Nat.cast_nonneg p)]
              congr 1
              rw [← Nat.cast_prod, hprod_d]
          · rw [← hunion, Finset.prod_union hdisj]
            have hgood1 : ∏ p ∈ Sgood,
                (if IsSquare (tuplePoly p r h) then Real.sqrt p else 1) = 1 := by
              refine Finset.prod_eq_one fun p hp ↦ ?_
              have : ¬ IsSquare (tuplePoly p r h) := (Finset.mem_filter.mp hp).2
              simp [this]
            have hbad1 : ∏ p ∈ Sbad, (if IsSquare (tuplePoly p r h) then Real.sqrt p else 1) =
                ∏ p ∈ Sbad, Real.sqrt p := by
              refine Finset.prod_congr rfl fun p hp ↦ ?_
              have : IsSquare (tuplePoly p r h) := (Finset.mem_filter.mp hp).2
              simp [this]
            rw [hgood1, mul_one, hbad1, ← Real.sqrt_prod _ (fun p _ ↦ Nat.cast_nonneg p)]
            congr 1
            unfold badDivisor
            rw [Nat.cast_prod]

/-! ### Counting Bad Tuples and Bounding the 2r-th Moment -/

private lemma card_fin_modEq_le (B m : ℕ) (_hm : 0 < m) (r0 : ℕ) :
    ((Finset.univ.filter fun x : Fin B ↦ x.val ≡ r0 [MOD m]).card : ℝ) ≤
      (B : ℝ) / (m : ℝ) + 1 := by
  let S := Finset.univ.filter fun x : Fin B ↦ x.val ≡ r0 [MOD m]
  have hcard : S.card ≤ B / m + 1 := by
    have hmap : ∀ x ∈ S, x.val / m ∈ Finset.range (B / m + 1) := by
      intro x _
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt x.isLt))
    have hinj : Set.InjOn (fun x : Fin B ↦ x.val / m) (S : Set (Fin B)) := by
      intro x hx y hy hxy
      have hx' : x.val ≡ r0 [MOD m] := (Finset.mem_filter.mp hx).2
      have hy' : y.val ≡ r0 [MOD m] := (Finset.mem_filter.mp hy).2
      have hmod : x.val % m = y.val % m := hx'.trans hy'.symm
      ext
      calc
        x.val = m * (x.val / m) + x.val % m := (Nat.div_add_mod x.val m).symm
        _ = m * (y.val / m) + y.val % m := by dsimp only at hxy; rw [hxy, hmod]
        _ = y.val := Nat.div_add_mod y.val m
    have hle := Finset.card_le_card_of_injOn (fun x : Fin B ↦ x.val / m) hmap hinj
    simpa using hle
  calc
    (S.card : ℝ) ≤ ((B / m + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = ((B / m : ℕ) : ℝ) + 1 := by push_cast; rfl
    _ ≤ (B : ℝ) / (m : ℝ) + 1 := by
        linarith [Nat.cast_div_le (α := ℝ) (m := B) (n := m)]

private lemma modEq_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) {x y : ℕ}
    (hxy : ∀ p ∈ s, x ≡ y [MOD p]) :
    x ≡ y [MOD ∏ p ∈ s, p] := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq, Nat.mod_one]
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hp_prime : p.Prime := hs p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq ↦ ?_
      exact (Nat.coprime_primes hp_prime (hs_prime q hq)).mpr (fun heq ↦ hp (heq ▸ hq))
    have h1 : x ≡ y [MOD p] := hxy p (Finset.mem_insert_self p s)
    have h2 : x ≡ y [MOD ∏ q ∈ s, q] :=
        ih hs_prime (fun q hq ↦ hxy q (Finset.mem_insert_of_mem hq))
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩

/-- A tuple `h : Fin (2*r) → Fin B` is paired modulo every prime `p ∣ b`. -/
private def PairedMod (b r B : ℕ) (h : Fin (2 * r) → Fin B) : Prop :=
  ∀ p ∈ b.primeFactors, ∀ i : Fin (2 * r), ∃ j : Fin (2 * r), j ≠ i ∧ (h j).val ≡ (h i).val [MOD p]

/-- Dependency pattern for primes dividing `b`: `F p i = some j` records a witness `j < i`. -/
private abbrev DepPattern (b r : ℕ) :=
  {p // p ∈ b.primeFactors} → Fin (2 * r) → Option (Fin (2 * r))

private def ValidPattern (b r : ℕ) (F : DepPattern b r) : Prop :=
  (∀ p i j, F p i = some j → j < i) ∧
  (∀ p, r ≤ (Finset.univ.filter fun i : Fin (2 * r) ↦ (F p i).isSome).card)

private def ModAt (b r : ℕ) (F : DepPattern b r) (i : Fin (2 * r)) : ℕ :=
  ∏ p ∈ b.primeFactors.attach.filter (fun p ↦ (F p i).isSome), p.val

private lemma modAt_dvd (b r : ℕ) (F : DepPattern b r) (i : Fin (2 * r)) :
    ModAt b r F i ∣ b := by
  unfold ModAt
  calc
    ∏ p ∈ b.primeFactors.attach.filter (fun p ↦ (F p i).isSome), p.val
        ∣ ∏ p ∈ b.primeFactors.attach, p.val :=
          Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
    _ = ∏ p ∈ b.primeFactors, p := by rw [Finset.prod_attach b.primeFactors (fun p ↦ p)]
    _ ∣ b := Nat.prod_primeFactors_dvd b

private lemma modAt_pos {b : ℕ} (hb : b ≠ 0) (r : ℕ) (F : DepPattern b r) (i : Fin (2 * r)) :
    0 < ModAt b r F i :=
  Nat.pos_of_dvd_of_pos (modAt_dvd b r F i) (Nat.pos_of_ne_zero hb)

private lemma prod_modAt_ge {b : ℕ} (hb : Squarefree b) (r : ℕ) (F : DepPattern b r)
    (hF : ValidPattern b r F) :
    b ^ r ≤ ∏ i : Fin (2 * r), ModAt b r F i := by
  have hprod_b : ∏ p ∈ b.primeFactors, p = b := Nat.prod_primeFactors_of_squarefree hb
  have hswap : ∏ i : Fin (2 * r), ModAt b r F i =
      ∏ p ∈ b.primeFactors.attach,
        p.val ^ (Finset.univ.filter fun i : Fin (2 * r) ↦ (F p i).isSome).card := by
    unfold ModAt
    calc
      ∏ i : Fin (2 * r), ∏ p ∈ b.primeFactors.attach.filter (fun p ↦ (F p i).isSome), p.val
          = ∏ i : Fin (2 * r), ∏ p ∈ b.primeFactors.attach,
              (if (F p i).isSome then p.val else 1) := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [Finset.prod_filter]
      _ = ∏ p ∈ b.primeFactors.attach, ∏ i : Fin (2 * r), (if (F p i).isSome then p.val else 1) :=
            Finset.prod_comm
      _ = ∏ p ∈ b.primeFactors.attach,
            p.val ^ (Finset.univ.filter fun i : Fin (2 * r) ↦ (F p i).isSome).card := by
            refine Finset.prod_congr rfl fun p _ ↦ ?_
            rw [← Finset.prod_filter, Finset.prod_const]
  rw [hswap]
  conv_lhs => rw [← hprod_b, ← Finset.prod_pow,
      ← Finset.prod_attach b.primeFactors (fun p ↦ p ^ r)]
  refine Finset.prod_le_prod fun p _ ↦ ?_
  have hp_pos : 1 ≤ p.val := (Nat.prime_of_mem_primeFactors p.property).one_le
  exact Nat.pow_le_pow_right hp_pos (hF.2 p)

private def ConsistentPrefix (b r B : ℕ) (F : DepPattern b r) (k : ℕ) (hk : k ≤ 2 * r)
    (h : Fin k → Fin B) : Prop :=
  ∀ (i : Fin k) (p : {p // p ∈ b.primeFactors}) (j : Fin (2 * r)),
    F p ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ = some j →
      ∃ hj : j.val < i.val, (h i).val ≡ (h ⟨j.val, lt_trans hj i.isLt⟩).val [MOD p.val]

open scoped Classical in
private lemma card_consistentPrefix_le {b : ℕ} (hb : b ≠ 0) (r B : ℕ) (F : DepPattern b r)
    (_hF : ValidPattern b r F) :
    ∀ (k : ℕ) (hk : k ≤ 2 * r),
      ((Finset.univ.filter (ConsistentPrefix b r B F k hk)).card : ℝ) ≤
        ∏ i : Fin k, ((B : ℝ) / (ModAt b r F ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : ℝ) + 1) := by
  intro k
  induction k with
  | zero =>
    intro hk
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have hle : (Finset.univ.filter (ConsistentPrefix b r B F 0 hk)).card ≤ 1 := by
      calc
        (Finset.univ.filter (ConsistentPrefix b r B F 0 hk)).card
            ≤ (Finset.univ : Finset (Fin 0 → Fin B)).card := Finset.card_filter_le _ _
        _ = 1 := by simp
    exact_mod_cast hle
  | succ k ih =>
    intro hk1
    have hk : k ≤ 2 * r := Nat.le_of_succ_le hk1
    let S1 := Finset.univ.filter (ConsistentPrefix b r B F (k + 1) hk1)
    let S0 := Finset.univ.filter (ConsistentPrefix b r B F k hk)
    let proj : (Fin (k + 1) → Fin B) → (Fin k → Fin B) := fun h i ↦ h i.castSucc
    have hmaps : ∀ h ∈ S1, proj h ∈ S0 := by
      intro h hh
      rw [Finset.mem_filter] at hh ⊢
      refine ⟨Finset.mem_univ _, fun i p j hFp ↦ ?_⟩
      obtain ⟨hj, hmod⟩ := hh.2 i.castSucc p j hFp
      exact ⟨hj, hmod⟩
    have hfiber : ∀ h0 ∈ S0,
        ((S1.filter fun h ↦ proj h = h0).card : ℝ) ≤
          (B : ℝ) / (ModAt b r F ⟨k, hk1⟩ : ℝ) + 1 := by
      intro h0 _
      let T := S1.filter fun h ↦ proj h = h0
      by_cases hne : T.Nonempty
      · obtain ⟨h_ref, hh_ref⟩ := hne
        have h_ref_S1 : h_ref ∈ S1 := (Finset.mem_filter.mp hh_ref).1
        have h_ref_proj : proj h_ref = h0 := (Finset.mem_filter.mp hh_ref).2
        let m := ModAt b r F ⟨k, hk1⟩
        have hm_pos : 0 < m := modAt_pos hb r F ⟨k, hk1⟩
        let r0 := (h_ref (Fin.last k)).val
        let U := Finset.univ.filter fun x : Fin B ↦ x.val ≡ r0 [MOD m]
        have hT_le_U : T.card ≤ U.card := by
          refine Finset.card_le_card_of_injOn (fun h ↦ h (Fin.last k)) ?_ ?_
          · intro h hh
            rw [Finset.mem_coe, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            have hhS1 : h ∈ S1 := (Finset.mem_filter.mp hh).1
            have hhproj : proj h = h0 := (Finset.mem_filter.mp hh).2
            let sP :=
              (b.primeFactors.attach.filter (fun p ↦ (F p ⟨k, hk1⟩).isSome)).image Subtype.val
            have hm_eq : m = ∏ p ∈ sP, p := by
              unfold m ModAt sP
              rw [Finset.prod_image]
              intro x _ y _ hxy
              exact Subtype.ext hxy
            rw [hm_eq]
            refine modEq_prod_primes ?_ ?_
            · intro p hp
              rcases Finset.mem_image.mp hp with ⟨p', _, rfl⟩
              exact Nat.prime_of_mem_primeFactors p'.property
            · intro p hp
              rcases Finset.mem_image.mp hp with ⟨p', hp', rfl⟩
              have hsome : (F p' ⟨k, hk1⟩).isSome := (Finset.mem_filter.mp hp').2
              rcases Option.isSome_iff_exists.mp hsome with ⟨j, hjF⟩
              obtain ⟨hj1, hmod1⟩ := (Finset.mem_filter.mp hhS1).2 (Fin.last k) p' j hjF
              obtain ⟨hj2, hmod2⟩ := (Finset.mem_filter.mp h_ref_S1).2 (Fin.last k) p' j hjF
              have heq_j : h ⟨j.val, lt_trans hj1 (Fin.last k).isLt⟩ =
                  h_ref ⟨j.val, lt_trans hj2 (Fin.last k).isLt⟩ := by
                have h1 : h ⟨j.val, lt_trans hj1 (Fin.last k).isLt⟩ = proj h ⟨j.val, hj1⟩ := rfl
                have h2 : h_ref ⟨j.val, lt_trans hj2 (Fin.last k).isLt⟩ =
                    proj h_ref ⟨j.val, hj2⟩ := rfl
                rw [h1, h2, hhproj, h_ref_proj]
              rw [heq_j] at hmod1
              exact hmod1.trans hmod2.symm
          · intro h1 hh1 h2 hh2 hlast
            have hp1 : proj h1 = h0 := (Finset.mem_filter.mp hh1).2
            have hp2 : proj h2 = h0 := (Finset.mem_filter.mp hh2).2
            funext i
            refine Fin.lastCases hlast (fun j ↦ ?_) i
            have : proj h1 j = proj h2 j := by rw [hp1, hp2]
            exact this
        calc
          (T.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hT_le_U
          _ ≤ (B : ℝ) / (m : ℝ) + 1 := card_fin_modEq_le B m hm_pos r0
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp only [T] at hne
        rw [hne]
        simp only [Finset.card_empty, Nat.cast_zero]
        positivity
    have hcard_eq : (S1.card : ℝ) = ∑ h0 ∈ S0, ((S1.filter fun h ↦ proj h = h0).card : ℝ) := by
      rw [← Nat.cast_sum]
      congr 1
      exact Finset.card_eq_sum_card_fiberwise hmaps
    rw [hcard_eq]
    calc
      ∑ h0 ∈ S0, ((S1.filter fun h ↦ proj h = h0).card : ℝ)
          ≤ ∑ _h0 ∈ S0, ((B : ℝ) / (ModAt b r F ⟨k, hk1⟩ : ℝ) + 1) :=
            Finset.sum_le_sum hfiber
      _ = (S0.card : ℝ) * ((B : ℝ) / (ModAt b r F ⟨k, hk1⟩ : ℝ) + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (∏ i : Fin k, ((B : ℝ) / (ModAt b r F ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : ℝ) + 1)) *
            ((B : ℝ) / (ModAt b r F ⟨k, hk1⟩ : ℝ) + 1) := by
            refine mul_le_mul_of_nonneg_right (ih hk) (by positivity)
      _ = ∏ i : Fin (k + 1), ((B : ℝ) / (ModAt b r F ⟨i.val,
          lt_of_lt_of_le i.isLt hk1⟩ : ℝ) + 1) := by
            rw [Fin.prod_univ_castSucc]
            rfl

private lemma prod_div_add_one_le {b : ℕ} (hb : Squarefree b) {r : ℕ} {B : ℕ} (hB : 1 ≤ B)
    (F : DepPattern b r) (hF : ValidPattern b r F) :
    ∏ i : Fin (2 * r), ((B : ℝ) / (ModAt b r F i : ℝ) + 1) ≤
      (2 : ℝ) ^ (2 * r) * ((B : ℝ) ^ r + (B : ℝ) ^ (2 * r) / (b : ℝ) ^ r) := by
  have hb0 : b ≠ 0 := hb.ne_zero
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hb0
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  rw [Fintype.prod_add]
  have hterm : ∀ S : Finset (Fin (2 * r)),
      (∏ i ∈ S, ((B : ℝ) / (ModAt b r F i : ℝ))) * (∏ _i ∈ Sᶜ, (1 : ℝ)) ≤
        (B : ℝ) ^ r + (B : ℝ) ^ (2 * r) / (b : ℝ) ^ r := by
    intro S
    rw [Finset.prod_const_one, mul_one, Finset.prod_div_distrib, Finset.prod_const]
    by_cases hSr : S.card ≤ r
    · have hden : (1 : ℝ) ≤ ∏ i ∈ S, (ModAt b r F i : ℝ) := by
        have h1 : ∀ i ∈ S, (1 : ℝ) ≤ (ModAt b r F i : ℝ) := fun i _ ↦ by
          exact_mod_cast modAt_pos hb0 r F i
        calc
          (1 : ℝ) = ∏ _i ∈ S, (1 : ℝ) := by simp
          _ ≤ ∏ i ∈ S, (ModAt b r F i : ℝ) :=
              prod_le_prod_nonneg S _ _ (fun _ _ ↦ zero_le_one) h1
      have hnum : (B : ℝ) ^ S.card ≤ (B : ℝ) ^ r := pow_le_pow_right₀ hB1 hSr
      have hdiv : (B : ℝ) ^ S.card / ∏ i ∈ S, (ModAt b r F i : ℝ) ≤ (B : ℝ) ^ S.card :=
        div_le_self (by positivity) hden
      have hnn : 0 ≤ (B : ℝ) ^ (2 * r) / (b : ℝ) ^ r := by positivity
      linarith
    · push Not at hSr
      have hS_le : S.card ≤ 2 * r := by
        simpa using Finset.card_le_univ S
      have hSc_card : Sᶜ.card = 2 * r - S.card := by
        rw [Finset.card_compl, Fintype.card_fin]
      have hprod_ge : (b : ℝ) ^ r ≤ ∏ i : Fin (2 * r), (ModAt b r F i : ℝ) := by
        have := prod_modAt_ge hb r F hF
        exact_mod_cast this
      have hsplit : (∏ i ∈ S, (ModAt b r F i : ℝ)) * (∏ i ∈ Sᶜ, (ModAt b r F i : ℝ)) =
          ∏ i : Fin (2 * r), (ModAt b r F i : ℝ) := by
        rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]
      have hSc_le : ∏ i ∈ Sᶜ, (ModAt b r F i : ℝ) ≤ (b : ℝ) ^ (2 * r - S.card) := by
        calc
          ∏ i ∈ Sᶜ, (ModAt b r F i : ℝ)
              ≤ ∏ _i ∈ Sᶜ, (b : ℝ) := by
                refine prod_le_prod_nonneg Sᶜ _ _ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦ ?_
                exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) (modAt_dvd b r F i)
          _ = (b : ℝ) ^ Sᶜ.card := by simp
          _ = (b : ℝ) ^ (2 * r - S.card) := by rw [hSc_card]
      have hS_pos : 0 < ∏ i ∈ S, (ModAt b r F i : ℝ) :=
        Finset.prod_pos fun i _ ↦ by exact_mod_cast modAt_pos hb0 r F i
      have hden_ge : (b : ℝ) ^ (S.card - r) ≤ ∏ i ∈ S, (ModAt b r F i : ℝ) := by
        have hpow_add : (b : ℝ) ^ (S.card - r) * (b : ℝ) ^ (2 * r - S.card) = (b : ℝ) ^ r := by
          rw [← pow_add]
          congr 1
          omega
        have hmul_le : (b : ℝ) ^ (S.card - r) * (b : ℝ) ^ (2 * r - S.card) ≤
            (∏ i ∈ S, (ModAt b r F i : ℝ)) * (b : ℝ) ^ (2 * r - S.card) := by
          calc
            (b : ℝ) ^ (S.card - r) * (b : ℝ) ^ (2 * r - S.card) = (b : ℝ) ^ r := hpow_add
            _ ≤ ∏ i : Fin (2 * r), (ModAt b r F i : ℝ) := hprod_ge
            _ = (∏ i ∈ S, (ModAt b r F i : ℝ)) * (∏ i ∈ Sᶜ, (ModAt b r F i : ℝ)) := hsplit.symm
            _ ≤ (∏ i ∈ S, (ModAt b r F i : ℝ)) * (b : ℝ) ^ (2 * r - S.card) :=
                mul_le_mul_of_nonneg_left hSc_le (le_of_lt hS_pos)
        exact le_of_mul_le_mul_right hmul_le (pow_pos hb_pos _)
      have hstep : (B : ℝ) ^ S.card / ∏ i ∈ S, (ModAt b r F i : ℝ) ≤
          (B : ℝ) ^ r * ((B : ℝ) / (b : ℝ)) ^ (S.card - r) := by
        calc
          (B : ℝ) ^ S.card / ∏ i ∈ S, (ModAt b r F i : ℝ)
              ≤ (B : ℝ) ^ S.card / (b : ℝ) ^ (S.card - r) :=
                div_le_div_of_nonneg_left (by positivity) (pow_pos hb_pos _) hden_ge
          _ = (B : ℝ) ^ r * ((B : ℝ) / (b : ℝ)) ^ (S.card - r) := by
                rw [div_pow, ← mul_div_assoc, ← pow_add]
                congr 2
                omega
      by_cases hBb : (B : ℝ) ≤ (b : ℝ)
      · have hratio : (B : ℝ) / (b : ℝ) ≤ 1 := (div_le_one hb_pos).mpr hBb
        have hpow1 : ((B : ℝ) / (b : ℝ)) ^ (S.card - r) ≤ 1 :=
          pow_le_one₀ (by positivity) hratio
        have h1 : (B : ℝ) ^ r * ((B : ℝ) / (b : ℝ)) ^ (S.card - r) ≤ (B : ℝ) ^ r := by
          calc
            (B : ℝ) ^ r * ((B : ℝ) / (b : ℝ)) ^ (S.card - r) ≤ (B : ℝ) ^ r * 1 :=
              mul_le_mul_of_nonneg_left hpow1 (by positivity)
            _ = (B : ℝ) ^ r := mul_one _
        have hnn : 0 ≤ (B : ℝ) ^ (2 * r) / (b : ℝ) ^ r := by positivity
        linarith
      · push Not at hBb
        have hratio : 1 ≤ (B : ℝ) / (b : ℝ) := (one_le_div hb_pos).mpr (le_of_lt hBb)
        have hpowr : ((B : ℝ) / (b : ℝ)) ^ (S.card - r) ≤ ((B : ℝ) / (b : ℝ)) ^ r :=
          pow_le_pow_right₀ hratio (by omega)
        have h2 : (B : ℝ) ^ r * ((B : ℝ) / (b : ℝ)) ^ (S.card - r) ≤
            (B : ℝ) ^ (2 * r) / (b : ℝ) ^ r := by
          calc
            (B : ℝ) ^ r * ((B : ℝ) / (b : ℝ)) ^ (S.card - r)
                ≤ (B : ℝ) ^ r * ((B : ℝ) / (b : ℝ)) ^ r :=
                  mul_le_mul_of_nonneg_left hpowr (by positivity)
            _ = (B : ℝ) ^ (2 * r) / (b : ℝ) ^ r := by
                  rw [div_pow, ← mul_div_assoc, ← pow_add]
                  congr 2
                  omega
        have hnn : 0 ≤ (B : ℝ) ^ r := by positivity
        linarith
  calc
    ∑ S : Finset (Fin (2 * r)),
        (∏ i ∈ S, ((B : ℝ) / (ModAt b r F i : ℝ))) * (∏ _i ∈ Sᶜ, (1 : ℝ))
        ≤ ∑ _S : Finset (Fin (2 * r)), ((B : ℝ) ^ r + (B : ℝ) ^ (2 * r) / (b : ℝ) ^ r) :=
          Finset.sum_le_sum fun S _ ↦ hterm S
    _ = (2 : ℝ) ^ (2 * r) * ((B : ℝ) ^ r + (B : ℝ) ^ (2 * r) / (b : ℝ) ^ r) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
              nsmul_eq_mul]
          push_cast; rfl

open scoped Classical in
private lemma exists_validPattern_of_pairedMod {b r B : ℕ} {h : Fin (2 * r) → Fin B}
    (hp : PairedMod b r B h) :
    ∃ F : DepPattern b r, ValidPattern b r F ∧ ConsistentPrefix b r B F (2 * r) le_rfl h := by
  let F : DepPattern b r := fun p i =>
    if hex : ∃ j : Fin (2 * r), j < i ∧ (h j).val ≡ (h i).val [MOD p.val] then
      some (Classical.choose hex)
    else
      none
  refine ⟨F, ⟨?_, ?_⟩, ?_⟩
  · intro p i j hFj
    dsimp only [F] at hFj
    split_ifs at hFj with hex
    · have hj : j = Classical.choose hex := Option.some.inj hFj.symm
      rw [hj]
      exact (Classical.choose_spec hex).1
  · intro p
    let U := Finset.univ.filter fun i : Fin (2 * r) ↦ ¬ (F p i).isSome
    let D := Finset.univ.filter fun i : Fin (2 * r) ↦ (F p i).isSome
    have hUD : U.card + D.card = 2 * r := by
      have := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 * r)))) (p := fun i ↦ (F p i).isSome)
      simpa [U, D, add_comm] using this
    have hU_le_D : U.card ≤ D.card := by
      have hex_gt : ∀ i ∈ U, ∃ j ∈ D, i < j ∧ (h j).val ≡ (h i).val [MOD p.val] := by
        intro i hi
        have hnot : ¬ (F p i).isSome := (Finset.mem_filter.mp hi).2
        have hno_lt : ¬ ∃ j : Fin (2 * r), j < i ∧ (h j).val ≡ (h i).val [MOD p.val] := by
          intro hex
          apply hnot
          simp [F, hex]
        obtain ⟨j, hji, hmod⟩ := hp p.val p.property i
        have hij : i < j := by
          rcases lt_trichotomy j i with hlt | heq | hgt
          · exfalso; exact hno_lt ⟨j, hlt, hmod⟩
          · exfalso; exact hji heq
          · exact hgt
        have hjD : j ∈ D := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hexj : ∃ k : Fin (2 * r), k < j ∧ (h k).val ≡ (h j).val [MOD p.val] :=
            ⟨i, hij, hmod.symm⟩
          simp [F, hexj]
        exact ⟨j, hjD, hij, hmod⟩
      let g : Fin (2 * r) → Fin (2 * r) := fun i =>
        if hi : i ∈ U then Classical.choose (hex_gt i hi) else i
      refine Finset.card_le_card_of_injOn g ?_ ?_
      · intro i hi
        simp only [Finset.mem_coe] at hi ⊢
        simp only [g, hi, ↓reduceDIte]
        exact (Classical.choose_spec (hex_gt i hi)).1
      · intro i1 hi1 i2 hi2 hgeq
        simp only [Finset.mem_coe] at hi1 hi2
        have hs1 := Classical.choose_spec (hex_gt i1 hi1)
        have hs2 := Classical.choose_spec (hex_gt i2 hi2)
        have hg1 : g i1 = Classical.choose (hex_gt i1 hi1) := by simp [g, hi1]
        have hg2 : g i2 = Classical.choose (hex_gt i2 hi2) := by simp [g, hi2]
        rw [hg1, hg2] at hgeq
        have hmod12 : (h i1).val ≡ (h i2).val [MOD p.val] := by
          have h1 := hs1.2.2
          have h2 := hs2.2.2
          rw [hgeq] at h1
          exact h1.symm.trans h2
        rcases lt_trichotomy i1 i2 with hlt | heq | hgt
        · exfalso
          have hnot2 : ¬ (F p i2).isSome := (Finset.mem_filter.mp hi2).2
          apply hnot2
          have hex2 : ∃ k : Fin (2 * r), k < i2 ∧ (h k).val ≡ (h i2).val [MOD p.val] :=
            ⟨i1, hlt, hmod12⟩
          simp [F, hex2]
        · exact heq
        · exfalso
          have hnot1 : ¬ (F p i1).isSome := (Finset.mem_filter.mp hi1).2
          apply hnot1
          have hex1 : ∃ k : Fin (2 * r), k < i1 ∧ (h k).val ≡ (h i1).val [MOD p.val] :=
            ⟨i2, hgt, hmod12.symm⟩
          simp [F, hex1]
    change r ≤ D.card
    omega
  · intro i p j hFj
    dsimp only [F] at hFj
    split_ifs at hFj with hex
    · have hj : j = Classical.choose hex := Option.some.inj hFj.symm
      subst hj
      have hspec := Classical.choose_spec hex
      exact ⟨hspec.1, hspec.2.symm⟩

open scoped Classical in
private lemma card_pairedMod_le {b : ℕ} (hb : Squarefree b) {r B : ℕ} (hB : 1 ≤ B) :
    ((Finset.univ.filter (PairedMod b r B)).card : ℝ) ≤
      (((2 * r + 1) ^ (2 * r) : ℝ) ^ b.primeFactors.card) *
        (2 : ℝ) ^ (2 * r) * ((B : ℝ) ^ r + (B : ℝ) ^ (2 * r) / (b : ℝ) ^ r) := by
  let V := Finset.univ.filter (ValidPattern b r)
  have hsub : Finset.univ.filter (PairedMod b r B) ⊆
      V.biUnion (fun F ↦ Finset.univ.filter (ConsistentPrefix b r B F (2 * r) le_rfl)) := by
    intro h hh
    rw [Finset.mem_biUnion]
    obtain ⟨F, hVF, hCF⟩ := exists_validPattern_of_pairedMod (Finset.mem_filter.mp hh).2
    exact ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hVF⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCF⟩⟩
  have hcard_le : (Finset.univ.filter (PairedMod b r B)).card ≤
      ∑ F ∈ V, (Finset.univ.filter (ConsistentPrefix b r B F (2 * r) le_rfl)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hV_card : (V.card : ℝ) ≤ ((2 * r + 1) ^ (2 * r) : ℝ) ^ b.primeFactors.card := by
    have h1 : V.card ≤ Fintype.card (DepPattern b r) := by
      simpa using Finset.card_le_univ V
    have h2 : Fintype.card (DepPattern b r) = ((2 * r + 1) ^ (2 * r)) ^ b.primeFactors.card := by
      simp [DepPattern]
    rw [h2] at h1
    exact_mod_cast h1
  calc
    ((Finset.univ.filter (PairedMod b r B)).card : ℝ)
        ≤ ∑ F ∈ V, ((Finset.univ.filter (ConsistentPrefix b r B F (2 * r) le_rfl)).card : ℝ) := by
          rw [← Nat.cast_sum]
          exact_mod_cast hcard_le
    _ ≤ ∑ _F ∈ V, ((2 : ℝ) ^ (2 * r) * ((B : ℝ) ^ r + (B : ℝ) ^ (2 * r) / (b : ℝ) ^ r)) := by
          refine Finset.sum_le_sum fun F hFV ↦ ?_
          have hVF : ValidPattern b r F := (Finset.mem_filter.mp hFV).2
          exact (card_consistentPrefix_le hb.ne_zero r B F hVF (2 * r) le_rfl).trans
            (prod_div_add_one_le hb hB F hVF)
    _ = (V.card : ℝ) * ((2 : ℝ) ^ (2 * r) * ((B : ℝ) ^ r + (B : ℝ) ^ (2 * r) / (b : ℝ) ^ r)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((2 * r + 1) ^ (2 * r) : ℝ) ^ b.primeFactors.card) *
          (2 : ℝ) ^ (2 * r) * ((B : ℝ) ^ r + (B : ℝ) ^ (2 * r) / (b : ℝ) ^ r) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right hV_card (by positivity)

open scoped Classical in
/-- Bound the complete moments by grouping tuples by their square-factor divisors. -/
theorem sum_abs_completeTupleSum_le (hWeil : QuadraticWeilHyp)
    {d : ℕ} (hd : Squarefree d) (hodd : Odd d) {r : ℕ} (hr : 1 ≤ r)
    {B : ℕ} (hB : 1 ≤ B) :
    ∑ h : Fin (2 * r) → Fin B, |completeTupleSum d r (fun i ↦ (h i : ℤ))| ≤
      (2 : ℝ) ^ (2 * r) * ((4 * r * (2 * r + 1) ^ (2 * r) : ℝ) ^ d.primeFactors.card) *
        ((d : ℝ) * (B : ℝ) ^ r + Real.sqrt d * (B : ℝ) ^ (2 * r)) := by
  have hd0 : d ≠ 0 := hd.ne_zero
  let f : (Fin (2 * r) → Fin B) → ℕ := fun h ↦ badDivisor d r (fun i ↦ (h i : ℤ))
  have hf_mem : ∀ h ∈ (Finset.univ : Finset (Fin (2 * r) → Fin B)), f h ∈ d.divisors := fun h _ =>
    Nat.mem_divisors.mpr ⟨badDivisor_dvd d r _, hd0⟩
  have hgroup : ∑ h : Fin (2 * r) → Fin B, |completeTupleSum d r (fun i ↦ (h i : ℤ))| ≤
      ((2 * r : ℝ) ^ d.primeFactors.card) * Real.sqrt d *
        ∑ b ∈ d.divisors, Real.sqrt b * ((Finset.univ.filter fun h ↦ f h = b).card : ℝ) := by
    calc
      ∑ h : Fin (2 * r) → Fin B, |completeTupleSum d r (fun i ↦ (h i : ℤ))|
          ≤ ∑ h : Fin (2 * r) → Fin B,
              (((2 * r : ℝ) ^ d.primeFactors.card) * Real.sqrt d * Real.sqrt (f h)) :=
            Finset.sum_le_sum fun h _ ↦ abs_completeTupleSum_squarefree_le hWeil hd hodd hr _
      _ = ((2 * r : ℝ) ^ d.primeFactors.card) * Real.sqrt d *
            ∑ h : Fin (2 * r) → Fin B, Real.sqrt (f h) := by
            rw [Finset.mul_sum]
      _ = ((2 * r : ℝ) ^ d.primeFactors.card) * Real.sqrt d *
            ∑ b ∈ d.divisors, ∑ _h ∈ Finset.univ.filter (fun h ↦ f h = b), Real.sqrt b := by
            congr 1
            rw [← Finset.sum_fiberwise_of_maps_to hf_mem]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            refine Finset.sum_congr rfl fun h hh ↦ ?_
            rw [(Finset.mem_filter.mp hh).2]
      _ = ((2 * r : ℝ) ^ d.primeFactors.card) * Real.sqrt d *
            ∑ b ∈ d.divisors, Real.sqrt b * ((Finset.univ.filter fun h ↦ f h = b).card : ℝ) := by
            congr 1
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hdiv_bound : ∀ b ∈ d.divisors,
      Real.sqrt b * ((Finset.univ.filter fun h ↦ f h = b).card : ℝ) ≤
        (((2 * r + 1) ^ (2 * r) : ℝ) ^ d.primeFactors.card) * (2 : ℝ) ^ (2 * r) *
          (Real.sqrt d * (B : ℝ) ^ r + (B : ℝ) ^ (2 * r)) := by
    intro b hb_mem
    have hbd : b ∣ d := (Nat.mem_divisors.mp hb_mem).1
    have hb_sqf : Squarefree b := hd.squarefree_of_dvd hbd
    have hb_pos : 0 < b := Nat.pos_of_dvd_of_pos hbd (Nat.pos_of_ne_zero hd0)
    have hsub : Finset.univ.filter (fun h ↦ f h = b) ⊆ Finset.univ.filter (PairedMod b r B) := by
      intro h hh
      rw [Finset.mem_filter] at hh ⊢
      refine ⟨Finset.mem_univ _, fun p hp i ↦ ?_⟩
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have : Fact p.Prime := ⟨hp_prime⟩
      have hp_dvd_b : p ∣ b := Nat.dvd_of_mem_primeFactors hp
      rw [← hh.2] at hp_dvd_b
      have hp_mem_bad : p ∈ d.primeFactors.filter
          (fun q ↦ IsSquare (tuplePoly q r (fun k ↦ (h k : ℤ)))) := by
        have hp_dvd_prod : p ∣ ∏ q ∈ d.primeFactors.filter
            (fun q ↦ IsSquare (tuplePoly q r (fun k ↦ (h k : ℤ)))), q := hp_dvd_b
        have hdvd_mem : ∀ s : Finset ℕ, p ∣ ∏ q ∈ s, q → ∃ q ∈ s, p ∣ q := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            intro h1
            exact absurd (Nat.dvd_one.mp h1) hp_prime.ne_one
          | insert a s ha ih =>
            intro h1
            rw [Finset.prod_insert ha] at h1
            rcases hp_prime.dvd_mul.mp h1 with hpa | hps
            · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
            · obtain ⟨q, hq, hpq⟩ := ih hps
              exact ⟨q, Finset.mem_insert_of_mem hq, hpq⟩
        obtain ⟨q, hq, hpq⟩ := hdvd_mem _ hp_dvd_prod
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
        have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq
        rwa [heq]
      have hsq : IsSquare (tuplePoly p r (fun k ↦ (h k : ℤ))) :=
        (Finset.mem_filter.mp hp_mem_bad).2
      obtain ⟨j, hji, hmod⟩ := exists_partner_of_isSquare_tuplePoly hsq i
      refine ⟨j, hji, ?_⟩
      have h1 : ((h j).val : ZMod p) = ((h i).val : ZMod p) := by
        simpa using hmod
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
    have hcard_le : ((Finset.univ.filter fun h ↦ f h = b).card : ℝ) ≤
        ((Finset.univ.filter (PairedMod b r B)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hpf_le : b.primeFactors.card ≤ d.primeFactors.card :=
      Finset.card_le_card (Nat.primeFactors_mono hbd hd0)
    have hbase_ge1 : (1 : ℝ) ≤ ((2 * r + 1) ^ (2 * r) : ℝ) := by
      have : (1 : ℕ) ≤ (2 * r + 1) ^ (2 * r) := Nat.one_le_pow _ _ (by omega)
      exact_mod_cast this
    have hpow_le : (((2 * r + 1) ^ (2 * r) : ℝ) ^ b.primeFactors.card) ≤
        (((2 * r + 1) ^ (2 * r) : ℝ) ^ d.primeFactors.card) :=
      pow_le_pow_right₀ hbase_ge1 hpf_le
    have hsqrt_le : Real.sqrt b ≤ Real.sqrt d :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hbd)
    have hsqrt_div_le : Real.sqrt b / (b : ℝ) ^ r ≤ 1 := by
      have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_pos
      have hsqrt_b_le : Real.sqrt b ≤ (b : ℝ) := by
        calc
          Real.sqrt b ≤ Real.sqrt ((b : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = (b : ℝ) := Real.sqrt_sq (by linarith)
      have hb_le_br : (b : ℝ) ≤ (b : ℝ) ^ r := by
        simpa using pow_le_pow_right₀ hb1 hr
      exact (div_le_one (by positivity)).mpr (hsqrt_b_le.trans hb_le_br)
    have hinner : Real.sqrt b * ((B : ℝ) ^ r + (B : ℝ) ^ (2 * r) / (b : ℝ) ^ r) ≤
        Real.sqrt d * (B : ℝ) ^ r + (B : ℝ) ^ (2 * r) := by
      rw [mul_add]
      have h1 : Real.sqrt b * (B : ℝ) ^ r ≤ Real.sqrt d * (B : ℝ) ^ r :=
        mul_le_mul_of_nonneg_right hsqrt_le (by positivity)
      have h2 : Real.sqrt b * ((B : ℝ) ^ (2 * r) / (b : ℝ) ^ r) ≤ (B : ℝ) ^ (2 * r) := by
        calc
          Real.sqrt b * ((B : ℝ) ^ (2 * r) / (b : ℝ) ^ r)
              = (Real.sqrt b / (b : ℝ) ^ r) * (B : ℝ) ^ (2 * r) := by ring
          _ ≤ 1 * (B : ℝ) ^ (2 * r) := mul_le_mul_of_nonneg_right hsqrt_div_le (by positivity)
          _ = (B : ℝ) ^ (2 * r) := one_mul _
      linarith
    calc
      Real.sqrt b * ((Finset.univ.filter fun h ↦ f h = b).card : ℝ)
          ≤ Real.sqrt b * (((2 * r + 1) ^ (2 * r) : ℝ) ^ b.primeFactors.card *
              (2 : ℝ) ^ (2 * r) * ((B : ℝ) ^ r + (B : ℝ) ^ (2 * r) / (b : ℝ) ^ r)) :=
            mul_le_mul_of_nonneg_left (hcard_le.trans (card_pairedMod_le hb_sqf hB))
                (Real.sqrt_nonneg _)
      _ = (((2 * r + 1) ^ (2 * r) : ℝ) ^ b.primeFactors.card) * (2 : ℝ) ^ (2 * r) *
            (Real.sqrt b * ((B : ℝ) ^ r + (B : ℝ) ^ (2 * r) / (b : ℝ) ^ r)) := by ring
      _ ≤ (((2 * r + 1) ^ (2 * r) : ℝ) ^ d.primeFactors.card) * (2 : ℝ) ^ (2 * r) *
            (Real.sqrt d * (B : ℝ) ^ r + (B : ℝ) ^ (2 * r)) := by
            have h1 := mul_le_mul_of_nonneg_right hpow_le (by positivity : (0 : ℝ) ≤
                (2 : ℝ) ^ (2 * r))
            exact mul_le_mul h1 hinner (by positivity) (by positivity)
  have hdiv_card : (d.divisors.card : ℝ) ≤ (2 : ℝ) ^ d.primeFactors.card := by
    have hcard_le : d.divisors.card ≤ 2 ^ d.primeFactors.card := by
      have hinj : Set.InjOn Nat.primeFactors (d.divisors : Set ℕ) := by
        intro b1 hb1 b2 hb2 heq
        have hs1 : Squarefree b1 := hd.squarefree_of_dvd (Nat.mem_divisors.mp hb1).1
        have hs2 : Squarefree b2 := hd.squarefree_of_dvd (Nat.mem_divisors.mp hb2).1
        rw [← Nat.prod_primeFactors_of_squarefree hs1,
            ← Nat.prod_primeFactors_of_squarefree hs2, heq]
      have hmaps : ∀ b ∈ d.divisors, b.primeFactors ∈ d.primeFactors.powerset := fun b hb =>
        Finset.mem_powerset.mpr (Nat.primeFactors_mono (Nat.mem_divisors.mp hb).1 hd0)
      have hle := Finset.card_le_card_of_injOn Nat.primeFactors hmaps hinj
      simpa [Finset.card_powerset] using hle
    exact_mod_cast hcard_le
  calc
    ∑ h : Fin (2 * r) → Fin B, |completeTupleSum d r (fun i ↦ (h i : ℤ))|
        ≤ ((2 * r : ℝ) ^ d.primeFactors.card) * Real.sqrt d *
            ∑ b ∈ d.divisors, Real.sqrt b * ((Finset.univ.filter fun h ↦ f h = b).card : ℝ) :=
          hgroup
    _ ≤ ((2 * r : ℝ) ^ d.primeFactors.card) * Real.sqrt d *
          ∑ _b ∈ d.divisors, ((((2 * r + 1) ^ (2 * r) : ℝ) ^ d.primeFactors.card) *
            (2 : ℝ) ^ (2 * r) * (Real.sqrt d * (B : ℝ) ^ r + (B : ℝ) ^ (2 * r))) := by
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hdiv_bound) (by positivity)
    _ = ((2 * r : ℝ) ^ d.primeFactors.card) * Real.sqrt d *
          ((d.divisors.card : ℝ) * ((((2 * r + 1) ^ (2 * r) : ℝ) ^ d.primeFactors.card) *
            (2 : ℝ) ^ (2 * r) * (Real.sqrt d * (B : ℝ) ^ r + (B : ℝ) ^ (2 * r)))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * r : ℝ) ^ d.primeFactors.card) * Real.sqrt d *
          (((2 : ℝ) ^ d.primeFactors.card) * ((((2 * r + 1) ^ (2 * r) : ℝ) ^ d.primeFactors.card) *
            (2 : ℝ) ^ (2 * r) * (Real.sqrt d * (B : ℝ) ^ r + (B : ℝ) ^ (2 * r)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right hdiv_card (by positivity)
    _ = (2 : ℝ) ^ (2 * r) * ((4 * r * (2 * r + 1) ^ (2 * r) : ℝ) ^ d.primeFactors.card) *
          ((d : ℝ) * (B : ℝ) ^ r + Real.sqrt d * (B : ℝ) ^ (2 * r)) := by
          have hsqd : Real.sqrt d * Real.sqrt d = (d : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg d)
          have hpow_comb : ((2 * r : ℝ) ^ d.primeFactors.card) * ((2 : ℝ) ^ d.primeFactors.card) *
              (((2 * r + 1) ^ (2 * r) : ℝ) ^ d.primeFactors.card) =
              ((4 * r * (2 * r + 1) ^ (2 * r) : ℝ) ^ d.primeFactors.card) := by
            rw [← mul_pow, ← mul_pow]
            congr 1
            ring
          calc
            ((2 * r : ℝ) ^ d.primeFactors.card) * Real.sqrt d *
                (((2 : ℝ) ^ d.primeFactors.card) * ((((2 * r + 1) ^ (2 *
                    r) : ℝ) ^ d.primeFactors.card) *
                  (2 : ℝ) ^ (2 * r) * (Real.sqrt d * (B : ℝ) ^ r + (B : ℝ) ^ (2 * r))))
                = (2 : ℝ) ^ (2 * r) *
                  (((2 * r : ℝ) ^ d.primeFactors.card) * ((2 : ℝ) ^ d.primeFactors.card) *
                    (((2 * r + 1) ^ (2 * r) : ℝ) ^ d.primeFactors.card)) *
                  ((Real.sqrt d * Real.sqrt d) * (B : ℝ) ^ r + Real.sqrt d *
                      (B : ℝ) ^ (2 * r)) := by
                  ring
            _ = (2 : ℝ) ^ (2 * r) * ((4 * r * (2 * r + 1) ^ (2 * r) : ℝ) ^ d.primeFactors.card) *
                  ((d : ℝ) * (B : ℝ) ^ r + Real.sqrt d * (B : ℝ) ^ (2 * r)) := by
                  rw [hpow_comb, hsqd]

end Zaharescu

end
