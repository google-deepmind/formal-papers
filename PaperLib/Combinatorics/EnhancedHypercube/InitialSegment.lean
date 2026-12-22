module

public import PaperLib.Combinatorics.EnhancedHypercube.Basic
public import PaperLib.Combinatorics.EnhancedHypercube.ExtraConnectivity
public import PaperLib.Combinatorics.SimpleGraph.SubcubeIsoperimetry.SubcubeCount

/-!
# Binary Digit-Sum Prefix Identities and Initial Segments in Enhanced Hypercubes

This module develops the arithmetic infrastructure and initial-segment analysis underlying edge
isoperimetry and extra edge-connectivity on $(n, k)$-enhanced hypercubes $Q_{n, k}$:

1. **Binary digit-sum prefix sum $S_2(m)$ (`Nat.digitSumPrefix 2 m`)**: identification with
   `∑ j ∈ Finset.range m, j.popcount`, binary parity recurrences, dyadic evaluation
   `2 * digitSumPrefix 2 (2 ^ t) = t * 2 ^ t`, carry-free split identity when `2 ^ t ∣ m₁` and
   `m₂ ≤ 2 ^ t`, complement duality across `[0, 2 ^ d]`, exact binary-expansion formula for sums
   of distinct powers of `2`, and superadditivity
   `digitSumPrefix 2 a + digitSumPrefix 2 b + a ≤ digitSumPrefix 2 (a + b)` for `a ≤ b`.
2. **Periodic complementary-edge counter $c_p(m)$ (`Nat.compEdgeCount p m`)**: basic evaluations,
   piecewise specializations for `p = 2 ^ d` and the four dyadic intervals of `p = 2 ^ (n - 1)`,
   the linear bound `2 * compEdgeCount p m ≤ m`, monotonicity, quasi-periodicity, one-step
   recurrence, and superadditivity `compEdgeCount p a + compEdgeCount p b ≤ compEdgeCount p (a + b)`
   for even `p ≥ 2` (with an odd-period counterexample showing sharpness of `Even p`).
3. **Biconnectedness and internal edge counts of `PaperLib.Subcube.initialBinFinset m n`**:
   connectedness of induced subgraphs of `hypercubeGraph n` on
   `PaperLib.Subcube.initialBinFinset m n` (`1 ≤ m`) and its
   complement (`m < 2 ^ n`), biconnectedness in `hypercubeGraph n` and `enhancedHypercubeGraph n k`
   for `1 ≤ m < 2 ^ n` (with boundary counterexamples at `m = 0` and `m = 2 ^ n`), binary decoding
   of `kComplementaryFlip`, and exact internal edge counts in `hypercubeGraph n` and
   `enhancedHypercubeGraph n k`, together with concrete witnesses on $Q_{4, 2}$ at $m = 4, 6, 8$.

## Main declarations

- **Binary digit-sum prefix identities**: `Nat.digitSumPrefix_two_eq_sum_popcount`,
  `Nat.digitSumPrefix_two_succ`, `Nat.digitSumPrefix_two_mul_two`,
  `Nat.digitSumPrefix_two_mul_two_add_one`, `Nat.digitSumPrefix_two_mul_two_add_one_eq_add`,
  `Nat.digitSumPrefix_two_pow_succ`, `Nat.two_mul_digitSumPrefix_two_pow`,
  `Nat.digitSumPrefix_two_add_of_dvd`, `Nat.digitSumPrefix_two_two_pow_add`,
  `Nat.two_mul_digitSumPrefix_two_add_mul_two_pow`, `Nat.popcount_sum_two_pow`,
  `Nat.popcount_sum_two_pow_of_strictAnti`, `Nat.two_mul_digitSumPrefix_two_sum_pow`,
  `Nat.two_mul_digitSumPrefix_two_sum_pow_succ`, `Nat.digitSumPrefix_two_superadditive`,
  `Nat.two_mul_digitSumPrefix_two_superadditive`.
- **Complementary-edge counter**: `Nat.compEdgeCount`, `Nat.compEdgeCount_def`,
  `Nat.compEdgeCount_zero_right`, `Nat.compEdgeCount_of_lt`,
  `Nat.compEdgeCount_eq_zero_of_le_div_two`, `Nat.compEdgeCount_of_le`,
  `Nat.compEdgeCount_two_pow_of_le`, `Nat.compEdgeCount_two_pow_eq_zero`,
  `Nat.compEdgeCount_add_self`, `Nat.compEdgeCount_add_mul_self`, `Nat.compEdgeCount_succ`,
  `Nat.compEdgeCount_mono`, `Nat.two_mul_compEdgeCount_le`,
  `Nat.two_mul_compEdgeCount_two_pow_le`, `Nat.compEdgeCount_superadditive`,
  `Nat.compEdgeCount_two_pow_sub_one_eq_zero`, `Nat.compEdgeCount_two_pow_sub_one_of_le`,
  `Nat.compEdgeCount_two_pow_sub_one_eq_two_pow`, `Nat.compEdgeCount_two_pow_sub_one_eq_sub`,
  `Nat.compEdgeCount_two_pow_sub_one`, `Nat.exists_not_compEdgeCount_superadditive_odd`.
- **Initial segments in hypercubes and enhanced hypercubes**:
  `SimpleGraph.connected_induce_hypercubeGraph_initialBinFinset`,
  `SimpleGraph.connected_induce_hypercubeGraph_compl_initialBinFinset`,
  `SimpleGraph.isBiconnectedSubset_hypercubeGraph_initialBinFinset`,
  `SimpleGraph.isBiconnectedSubset_enhancedHypercubeGraph_initialBinFinset`,
  `SimpleGraph.card_internalEdgeFinset_hypercubeGraph_initialBinFinset`,
  `SimpleGraph.ofBoolVec_kComplementaryFlip`,
  `SimpleGraph.card_internalEdgeFinset_enhancedHypercubeGraph_initialBinFinset`.
- **Concrete witnesses and boundary sharpness**:
  `SimpleGraph.card_internalEdgeFinset_enhancedHypercubeGraph_four_two_four`,
  `SimpleGraph.card_internalEdgeFinset_enhancedHypercubeGraph_four_two_six`,
  `SimpleGraph.card_internalEdgeFinset_enhancedHypercubeGraph_four_two_eight`,
  `SimpleGraph.not_isBiconnectedSubset_enhancedHypercubeGraph_initialBinFinset_zero`,
  `SimpleGraph.not_isBiconnectedSubset_enhancedHypercubeGraph_initialBinFinset_two_pow`.

## References

* Yali Sun, Mingzu Zhang, Xing Feng, Xing Yang, *A concentration phenomenon for $h$-extra
  edge-connectivity reliability analysis of enhanced hypercubes $Q_{n,2}$ with exponentially
  many faulty links*, arXiv:2404.17150 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace Nat

/-! ### 1. Binary Digit-Sum Prefix Sums $S_2(m)$ -/

section DigitSumPrefixTwo

/-- The base-`2` digit-sum prefix sum `Nat.digitSumPrefix 2 m` equals the sum of binary Hamming
weights `j.popcount` over `0 ≤ j < m`. -/
theorem digitSumPrefix_two_eq_sum_popcount (m : ℕ) :
    digitSumPrefix 2 m = ∑ j ∈ Finset.range m, j.popcount := by
  rw [digitSumPrefix_def]
  exact Finset.sum_congr rfl fun j _ ↦ (popcount_eq_sum_digits_two j).symm

/-- One-step recurrence for `Nat.digitSumPrefix 2` in terms of `Nat.popcount`. -/
theorem digitSumPrefix_two_succ (m : ℕ) :
    digitSumPrefix 2 (m + 1) = digitSumPrefix 2 m + m.popcount := by
  rw [digitSumPrefix_succ, ← popcount_eq_sum_digits_two]

/-- Even-argument recurrence for `Nat.digitSumPrefix 2`:
`digitSumPrefix 2 (2 * q) = 2 * digitSumPrefix 2 q + q`. -/
theorem digitSumPrefix_two_mul_two (q : ℕ) :
    digitSumPrefix 2 (2 * q) = 2 * digitSumPrefix 2 q + q := by
  simpa using digitSumPrefix_mul_add (q := 2) q (r := 0) (by decide)

/-- Odd-argument recurrence for `Nat.digitSumPrefix 2` in terms of `q.popcount`. -/
theorem digitSumPrefix_two_mul_two_add_one (q : ℕ) :
    digitSumPrefix 2 (2 * q + 1) = 2 * digitSumPrefix 2 q + q + q.popcount := by
  rw [digitSumPrefix_two_succ, digitSumPrefix_two_mul_two, popcount_two_mul]

/-- Odd-argument recurrence expressing `digitSumPrefix 2 (2 * q + 1)` via `q` and `q + 1`. -/
theorem digitSumPrefix_two_mul_two_add_one_eq_add (q : ℕ) :
    digitSumPrefix 2 (2 * q + 1) = digitSumPrefix 2 q + digitSumPrefix 2 (q + 1) + q := by
  rw [digitSumPrefix_two_mul_two_add_one, digitSumPrefix_two_succ]
  ring

/-- Dyadic evaluation of `Nat.digitSumPrefix 2` at `2 ^ (t + 1)`. -/
theorem digitSumPrefix_two_pow_succ (t : ℕ) :
    digitSumPrefix 2 (2 ^ (t + 1)) = (t + 1) * 2 ^ t := by
  induction t with
  | zero =>
    rw [pow_one, show (2 : ℕ) = 2 * 1 by rfl, digitSumPrefix_two_mul_two,
      show (1 : ℕ) = 0 + 1 by rfl, digitSumPrefix_two_succ, digitSumPrefix_zero, popcount_zero]
    simp
  | succ t ih =>
    rw [_root_.pow_succ' 2 (t + 1), digitSumPrefix_two_mul_two, ih, _root_.pow_succ' 2 t]
    ring

/-- Twice the binary digit-sum prefix sum at `2 ^ t` equals `t * 2 ^ t`. -/
@[simp, grind =]
theorem two_mul_digitSumPrefix_two_pow (t : ℕ) :
    2 * digitSumPrefix 2 (2 ^ t) = t * 2 ^ t := by
  cases t with
  | zero =>
    rw [pow_zero, show (1 : ℕ) = 0 + 1 by rfl, digitSumPrefix_two_succ, digitSumPrefix_zero,
      popcount_zero]
  | succ t =>
    rw [digitSumPrefix_two_pow_succ, _root_.pow_succ' 2 t]
    ring

/-- Carry-free split identity for `Nat.digitSumPrefix 2`: when `2 ^ t ∣ m₁` and `m₂ ≤ 2 ^ t`,
`digitSumPrefix 2 (m₁ + m₂) = digitSumPrefix 2 m₁ + digitSumPrefix 2 m₂ + m₁.popcount * m₂`. -/
theorem digitSumPrefix_two_add_of_dvd {t m₁ m₂ : ℕ} (hdvd : 2 ^ t ∣ m₁) (hle : m₂ ≤ 2 ^ t) :
    digitSumPrefix 2 (m₁ + m₂) =
      digitSumPrefix 2 m₁ + digitSumPrefix 2 m₂ + m₁.popcount * m₂ := by
  obtain ⟨a, rfl⟩ := hdvd
  rw [Nat.mul_comm (2 ^ t) a, digitSumPrefix_add_mul_pow (by decide) a t hle,
    ← popcount_eq_sum_digits_two a, ← popcount_two_pow_mul t a, Nat.mul_comm a (2 ^ t)]

/-- Specialization of `Nat.digitSumPrefix_two_add_of_dvd` at `m₁ = 2 ^ t`. -/
theorem digitSumPrefix_two_two_pow_add {t m : ℕ} (hm : m ≤ 2 ^ t) :
    digitSumPrefix 2 (2 ^ t + m) = digitSumPrefix 2 (2 ^ t) + digitSumPrefix 2 m + m := by
  rw [digitSumPrefix_two_add_of_dvd (dvd_refl _) hm, popcount_two_pow, one_mul]

/-- Complement duality for `Nat.digitSumPrefix 2` on `[0, 2 ^ d]`: for `m ≤ 2 ^ d`,
`2 * digitSumPrefix 2 m + d * 2 ^ d = 2 * digitSumPrefix 2 (2 ^ d - m) + 2 * d * m`. -/
theorem two_mul_digitSumPrefix_two_add_mul_two_pow {d m : ℕ} (hm : m ≤ 2 ^ d) :
    2 * digitSumPrefix 2 m + d * 2 ^ d =
      2 * digitSumPrefix 2 (2 ^ d - m) + 2 * d * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_lt : m < 2 ^ d := Nat.lt_of_succ_le hm
    have hstep := ih hm_lt.le
    have hsub : 2 ^ d - m = (2 ^ d - (m + 1)) + 1 := by omega
    have hsub' : 2 ^ d - (m + 1) = 2 ^ d - 1 - m := by omega
    have hS_sub : digitSumPrefix 2 (2 ^ d - m) =
        digitSumPrefix 2 (2 ^ d - (m + 1)) + (2 ^ d - 1 - m).popcount := by
      rw [hsub, digitSumPrefix_two_succ, ← hsub']
    have hcomp := popcount_two_pow_sub_one_sub hm_lt
    rw [digitSumPrefix_two_succ]
    rw [hS_sub] at hstep
    have hmul : 2 * d * (m + 1) = 2 * d * m + 2 * d := by ring
    omega

/-- A sum of `r` distinct powers of `2` has binary Hamming weight `r`. -/
theorem popcount_sum_two_pow {r : ℕ} {t : Fin r → ℕ} (ht : Function.Injective t) :
    (∑ i : Fin r, 2 ^ t i).popcount = r := by
  have hsum : (∑ i : Fin r, 2 ^ t i) = Finset.equivBitIndices.symm (Finset.univ.image t) := by
    change (∑ i : Fin r, 2 ^ t i) = ∑ k ∈ Finset.univ.image t, 2 ^ k
    exact (Finset.sum_image fun _ _ _ _ h ↦ ht h).symm
  rw [hsum, popcount_def, Finset.equivBitIndices.apply_symm_apply,
    Finset.card_image_of_injective _ ht, Finset.card_univ, Fintype.card_fin]

/-- A sum of powers of `2` with strictly decreasing exponents has binary Hamming weight equal to
the number of summands. -/
theorem popcount_sum_two_pow_of_strictAnti {r : ℕ} {t : Fin r → ℕ} (ht : StrictAnti t) :
    (∑ i : Fin r, 2 ^ t i).popcount = r :=
  popcount_sum_two_pow ht.injective

/-- Binary-expansion formula for `2 * digitSumPrefix 2`: for a strictly decreasing tuple of
exponents `t : Fin r → ℕ`,
`2 * digitSumPrefix 2 (∑ i, 2 ^ t i) = (∑ i, t i * 2 ^ t i) + ∑ i, 2 * i * 2 ^ t i`. -/
theorem two_mul_digitSumPrefix_two_sum_pow {r : ℕ} {t : Fin r → ℕ} (ht : StrictAnti t) :
    2 * digitSumPrefix 2 (∑ i : Fin r, 2 ^ t i) =
      (∑ i : Fin r, t i * 2 ^ t i) + ∑ i : Fin r, 2 * (i : ℕ) * 2 ^ t i := by
  induction r with
  | zero => simp
  | succ r ih =>
    let t' : Fin r → ℕ := fun i ↦ t i.castSucc
    have ht' : StrictAnti t' := fun _ _ hij ↦ ht (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have hdvd : 2 ^ t (Fin.last r) ∣ ∑ i : Fin r, 2 ^ t' i :=
      Finset.dvd_sum fun i _ ↦ Nat.pow_dvd_pow 2 (ht (Fin.castSucc_lt_last i)).le
    rw [Fin.sum_univ_castSucc, digitSumPrefix_two_add_of_dvd hdvd le_rfl,
      popcount_sum_two_pow_of_strictAnti ht']
    have hmul :
        2 * (digitSumPrefix 2 (∑ i : Fin r, 2 ^ t' i) +
            digitSumPrefix 2 (2 ^ t (Fin.last r)) + r * 2 ^ t (Fin.last r)) =
          2 * digitSumPrefix 2 (∑ i : Fin r, 2 ^ t' i) +
            2 * digitSumPrefix 2 (2 ^ t (Fin.last r)) + 2 * r * 2 ^ t (Fin.last r) := by ring
    rw [hmul, ih ht', two_mul_digitSumPrefix_two_pow, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [t', Fin.val_castSucc, Fin.val_last]
    ring

/-- Binary-expansion formula for `2 * digitSumPrefix 2` indexed over `Fin (s + 1)`. -/
theorem two_mul_digitSumPrefix_two_sum_pow_succ {s : ℕ} {t : Fin (s + 1) → ℕ} (ht : StrictAnti t) :
    2 * digitSumPrefix 2 (∑ i : Fin (s + 1), 2 ^ t i) =
      (∑ i : Fin (s + 1), t i * 2 ^ t i) + ∑ i : Fin (s + 1), 2 * (i : ℕ) * 2 ^ t i :=
  two_mul_digitSumPrefix_two_sum_pow ht

private lemma digitSumPrefix_two_superadditive_aux :
    ∀ s a b : ℕ, a + b = s → a ≤ b →
      digitSumPrefix 2 a + digitSumPrefix 2 b + a ≤ digitSumPrefix 2 (a + b) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b hs hab
    rcases Nat.eq_zero_or_pos a with rfl | ha_pos
    · simp
    let qa := a / 2
    let qb := b / 2
    have hq_le : qa ≤ qb := Nat.div_le_div_right hab
    rcases Nat.mod_two_eq_zero_or_one a with hra | hra <;>
      rcases Nat.mod_two_eq_zero_or_one b with hrb | hrb
    · have ha : a = 2 * qa := by have := Nat.div_add_mod a 2; omega
      have hb : b = 2 * qb := by have := Nat.div_add_mod b 2; omega
      have hab_eq : a + b = 2 * (qa + qb) := by omega
      have hstep := ih (qa + qb) (by omega) qa qb rfl hq_le
      rw [hab_eq, digitSumPrefix_two_mul_two, ha, digitSumPrefix_two_mul_two, hb,
        digitSumPrefix_two_mul_two]
      omega
    · have ha : a = 2 * qa := by have := Nat.div_add_mod a 2; omega
      have hb : b = 2 * qb + 1 := by have := Nat.div_add_mod b 2; omega
      have hab_eq : a + b = 2 * (qa + qb) + 1 := by omega
      have hstep1 := ih (qa + qb) (by omega) qa qb rfl hq_le
      have hstep2 := ih (qa + (qb + 1)) (by omega) qa (qb + 1) rfl (by omega)
      rw [← Nat.add_assoc qa qb 1] at hstep2
      rw [hab_eq, digitSumPrefix_two_mul_two_add_one_eq_add, ha, digitSumPrefix_two_mul_two, hb,
        digitSumPrefix_two_mul_two_add_one_eq_add]
      omega
    · have ha : a = 2 * qa + 1 := by have := Nat.div_add_mod a 2; omega
      have hb : b = 2 * qb := by have := Nat.div_add_mod b 2; omega
      have hab_eq : a + b = 2 * (qa + qb) + 1 := by omega
      have hstep1 := ih (qa + qb) (by omega) qa qb rfl hq_le
      have hstep2 := ih (qa + 1 + qb) (by omega) (qa + 1) qb rfl (by omega)
      rw [show qa + 1 + qb = qa + qb + 1 by omega] at hstep2
      rw [hab_eq, digitSumPrefix_two_mul_two_add_one_eq_add, ha,
        digitSumPrefix_two_mul_two_add_one_eq_add, hb, digitSumPrefix_two_mul_two]
      omega
    · have ha : a = 2 * qa + 1 := by have := Nat.div_add_mod a 2; omega
      have hb : b = 2 * qb + 1 := by have := Nat.div_add_mod b 2; omega
      have hab_eq : a + b = 2 * (qa + qb + 1) := by omega
      have hstep1 := ih (qa + (qb + 1)) (by omega) qa (qb + 1) rfl (by omega)
      rw [← Nat.add_assoc qa qb 1] at hstep1
      have hstep2 : digitSumPrefix 2 (qa + 1) + digitSumPrefix 2 qb + qa ≤
          digitSumPrefix 2 (qa + qb + 1) := by
        rcases le_total (qa + 1) qb with hle | hle
        · have h := ih (qa + 1 + qb) (by omega) (qa + 1) qb rfl hle
          rw [show qa + 1 + qb = qa + qb + 1 by omega] at h
          omega
        · have h := ih (qb + (qa + 1)) (by omega) qb (qa + 1) rfl hle
          rw [show qb + (qa + 1) = qa + qb + 1 by omega] at h
          omega
      rw [hab_eq, digitSumPrefix_two_mul_two, ha, digitSumPrefix_two_mul_two_add_one_eq_add, hb,
        digitSumPrefix_two_mul_two_add_one_eq_add]
      omega

/-- Superadditivity of `Nat.digitSumPrefix 2`: for `a ≤ b`,
`digitSumPrefix 2 a + digitSumPrefix 2 b + a ≤ digitSumPrefix 2 (a + b)`. -/
theorem digitSumPrefix_two_superadditive {a b : ℕ} (hab : a ≤ b) :
    digitSumPrefix 2 a + digitSumPrefix 2 b + a ≤ digitSumPrefix 2 (a + b) :=
  digitSumPrefix_two_superadditive_aux (a + b) a b rfl hab

/-- Doubled superadditivity of `Nat.digitSumPrefix 2`: for `a ≤ b`,
`2 * digitSumPrefix 2 a + 2 * digitSumPrefix 2 b + 2 * a ≤ 2 * digitSumPrefix 2 (a + b)`. -/
theorem two_mul_digitSumPrefix_two_superadditive {a b : ℕ} (hab : a ≤ b) :
    2 * digitSumPrefix 2 a + 2 * digitSumPrefix 2 b + 2 * a ≤
      2 * digitSumPrefix 2 (a + b) := by
  have h := digitSumPrefix_two_superadditive hab
  omega

end DigitSumPrefixTwo

/-! ### 2. Periodic Complementary-Edge Counter $c_p(m)$ -/

section CompEdgeCount

/-- Periodic complementary-edge counter
$c_p(m) = \lfloor m / p \rfloor (p / 2) + \max(0, (m \bmod p) - p / 2)$ (expressed via natural
truncated subtraction `m % p - p / 2`). -/
@[expose] def compEdgeCount (p m : ℕ) : ℕ := (m / p) * (p / 2) + (m % p - p / 2)

/-- Definitional unfolding of `Nat.compEdgeCount`. -/
theorem compEdgeCount_def (p m : ℕ) :
    compEdgeCount p m = (m / p) * (p / 2) + (m % p - p / 2) := rfl

@[simp, grind =]
theorem compEdgeCount_zero_right (p : ℕ) : compEdgeCount p 0 = 0 := by
  simp [compEdgeCount_def]

/-- When `m < p`, `compEdgeCount p m` reduces to `m - p / 2`. -/
theorem compEdgeCount_of_lt {p m : ℕ} (hm : m < p) :
    compEdgeCount p m = m - p / 2 := by
  rw [compEdgeCount_def, Nat.div_eq_of_lt hm, Nat.mod_eq_of_lt hm, zero_mul, zero_add]

/-- When `m ≤ p / 2`, `compEdgeCount p m = 0`. -/
theorem compEdgeCount_eq_zero_of_le_div_two {p m : ℕ} (hm : m ≤ p / 2) :
    compEdgeCount p m = 0 := by
  rcases le_or_gt p 1 with hp1 | hp2
  · have hm0 : m = 0 := by omega
    subst hm0
    exact compEdgeCount_zero_right p
  · rw [compEdgeCount_of_lt (by omega)]
    omega

/-- For even `p` and `m ≤ p`, `compEdgeCount p m = m - p / 2`. -/
theorem compEdgeCount_of_le {p m : ℕ} (hp : Even p) (hm : m ≤ p) :
    compEdgeCount p m = m - p / 2 := by
  rcases lt_or_eq_of_le hm with hlt | heq
  · exact compEdgeCount_of_lt hlt
  · subst m
    rcases Nat.eq_zero_or_pos p with rfl | hp0
    · simp [compEdgeCount_def]
    · obtain ⟨h, rfl⟩ := hp
      have hdiv : (h + h) / (h + h) = 1 := Nat.div_self hp0
      rw [compEdgeCount_def, hdiv, Nat.mod_self]
      omega

/-- For `1 ≤ d` and `m ≤ 2 ^ d`, `compEdgeCount (2 ^ d) m = m - 2 ^ (d - 1)`. -/
theorem compEdgeCount_two_pow_of_le {d m : ℕ} (hd : 1 ≤ d) (hm : m ≤ 2 ^ d) :
    compEdgeCount (2 ^ d) m = m - 2 ^ (d - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have heven : Even (2 ^ (k + 1)) := ⟨2 ^ k, by rw [pow_succ']; ring⟩
  have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [pow_succ']; omega
  rw [compEdgeCount_of_le heven hm, hdiv, Nat.add_sub_cancel]

/-- For `1 ≤ d` and `m ≤ 2 ^ (d - 1)`, `compEdgeCount (2 ^ d) m = 0`. -/
theorem compEdgeCount_two_pow_eq_zero {d m : ℕ} (hd : 1 ≤ d) (hm : m ≤ 2 ^ (d - 1)) :
    compEdgeCount (2 ^ d) m = 0 := by
  have hm' : m ≤ 2 ^ d := hm.trans (Nat.pow_le_pow_right (by decide) (by omega))
  rw [compEdgeCount_two_pow_of_le hd hm']
  omega

/-- Quasi-periodicity of `Nat.compEdgeCount`: shifting `m` by `p` adds `p / 2`. -/
theorem compEdgeCount_add_self (p m : ℕ) :
    compEdgeCount p (m + p) = compEdgeCount p m + p / 2 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [compEdgeCount_def]
  · rw [compEdgeCount_def, compEdgeCount_def, Nat.add_div_right m hp, Nat.add_mod_right]
    ring

/-- Iterated quasi-periodicity of `Nat.compEdgeCount`: shifting `m` by `q * p` adds
`q * (p / 2)`. -/
theorem compEdgeCount_add_mul_self (p q m : ℕ) :
    compEdgeCount p (m + q * p) = compEdgeCount p m + q * (p / 2) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show m + (q + 1) * p = (m + q * p) + p by ring, compEdgeCount_add_self, ih]
    ring

/-- One-step recurrence for `Nat.compEdgeCount p` when `p ≥ 2` is even: incrementing `m` adds `1`
if `p / 2 ≤ m % p` and `0` otherwise. -/
theorem compEdgeCount_succ {p : ℕ} (hp : Even p) (hp2 : 2 ≤ p) (m : ℕ) :
    compEdgeCount p (m + 1) = compEdgeCount p m + if p / 2 ≤ m % p then 1 else 0 := by
  obtain ⟨h, rfl⟩ := hp
  have hp_pos : 0 < h + h := by omega
  have hdiv2 : (h + h) / 2 = h := by omega
  have hr_lt : m % (h + h) < h + h := Nat.mod_lt m hp_pos
  have hm_eq : m = m % (h + h) + (m / (h + h)) * (h + h) := by
    have := Nat.div_add_mod m (h + h)
    linarith
  by_cases hlast : m % (h + h) + 1 < h + h
  · have hdiv_succ : (m + 1) / (h + h) = m / (h + h) := by
      have h1 : m + 1 = (m % (h + h) + 1) + (h + h) * (m / (h + h)) := by linarith
      rw [h1, Nat.add_mul_div_left _ _ hp_pos, Nat.div_eq_of_lt hlast, zero_add]
    have hmod_succ : (m + 1) % (h + h) = m % (h + h) + 1 := by
      have h1 : m + 1 = (m % (h + h) + 1) + (h + h) * (m / (h + h)) := by linarith
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlast]
    rw [compEdgeCount_def, compEdgeCount_def, hdiv_succ, hmod_succ, hdiv2]
    split_ifs <;> omega
  · have hr_eq : m % (h + h) + 1 = h + h := by omega
    have hm1 : m + 1 = (m / (h + h) + 1) * (h + h) := by linarith
    have hdiv_succ : (m + 1) / (h + h) = m / (h + h) + 1 := by
      rw [hm1, Nat.mul_div_cancel _ hp_pos]
    have hmod_succ : (m + 1) % (h + h) = 0 := by
      rw [hm1, Nat.mul_mod_left]
    have hcond : h ≤ m % (h + h) := by omega
    rw [compEdgeCount_def, compEdgeCount_def, hdiv_succ, hmod_succ, hdiv2]
    simp only [hcond, ↓reduceIte]
    have : (m / (h + h) + 1) * h = m / (h + h) * h + h := by ring
    omega

/-- Monotonicity of `Nat.compEdgeCount p` in the second argument. -/
theorem compEdgeCount_mono (p : ℕ) : Monotone (compEdgeCount p) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [compEdgeCount_def]
  · have hr_lt : m % p < p := Nat.mod_lt m hp
    have hm_eq := Nat.div_add_mod m p
    have hp2 : p - 1 ≤ 2 * (p / 2) := by omega
    by_cases hlast : m % p + 1 < p
    · have h1 : m + 1 = (m % p + 1) + p * (m / p) := by omega
      have hdiv : (m + 1) / p = m / p := by
        rw [h1, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlast, zero_add]
      have hmod : (m + 1) % p = m % p + 1 := by
        rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlast]
      rw [compEdgeCount_def, compEdgeCount_def, hdiv, hmod]
      omega
    · have hm1 : m + 1 = (m / p + 1) * p := by linarith
      have hdiv : (m + 1) / p = m / p + 1 := by rw [hm1, Nat.mul_div_cancel _ hp]
      have hmod : (m + 1) % p = 0 := by rw [hm1, Nat.mul_mod_left]
      rw [compEdgeCount_def, compEdgeCount_def, hdiv, hmod, Nat.add_mul, one_mul]
      omega

/-- Linear upper bound `2 * compEdgeCount p m ≤ m` for every positive period `0 < p`. -/
theorem two_mul_compEdgeCount_le {p : ℕ} (hp : 0 < p) (m : ℕ) :
    2 * compEdgeCount p m ≤ m := by
  have hmod : m % p < p := Nat.mod_lt m hp
  have hdiv_mod := Nat.div_add_mod m p
  have hp2 : 2 * (p / 2) ≤ p := Nat.mul_div_le p 2
  have hp2' : p - 1 ≤ 2 * (p / 2) := by omega
  have h1 : 2 * ((m / p) * (p / 2)) ≤ p * (m / p) := by
    calc 2 * ((m / p) * (p / 2)) = (2 * (p / 2)) * (m / p) := by ring
      _ ≤ p * (m / p) := Nat.mul_le_mul_right _ hp2
  rw [compEdgeCount_def]
  omega

/-- Dyadic specialization of `Nat.two_mul_compEdgeCount_le`: `2 * compEdgeCount (2 ^ d) m ≤ m`. -/
theorem two_mul_compEdgeCount_two_pow_le (d m : ℕ) :
    2 * compEdgeCount (2 ^ d) m ≤ m :=
  two_mul_compEdgeCount_le (by positivity) m

/-- Superadditivity of `Nat.compEdgeCount p` for every even integer `p ≥ 2`:
`compEdgeCount p a + compEdgeCount p b ≤ compEdgeCount p (a + b)`. -/
theorem compEdgeCount_superadditive {p : ℕ} (hp : Even p) (hp2 : 2 ≤ p) (a b : ℕ) :
    compEdgeCount p a + compEdgeCount p b ≤ compEdgeCount p (a + b) := by
  obtain ⟨h, rfl⟩ := hp
  have hp_pos : 0 < h + h := by omega
  let qa := a / (h + h)
  let ra := a % (h + h)
  let qb := b / (h + h)
  let rb := b % (h + h)
  have hra_lt : ra < h + h := Nat.mod_lt a hp_pos
  have hrb_lt : rb < h + h := Nat.mod_lt b hp_pos
  have ha : a = ra + qa * (h + h) := by
    have := Nat.div_add_mod a (h + h)
    dsimp [qa, ra]
    linarith
  have hb : b = rb + qb * (h + h) := by
    have := Nat.div_add_mod b (h + h)
    dsimp [qb, rb]
    linarith
  have hab : a + b = (ra + rb) + (qa + qb) * (h + h) := by linarith
  rw [hab, ha, hb, compEdgeCount_add_mul_self, compEdgeCount_add_mul_self,
    compEdgeCount_add_mul_self]
  suffices hrem : compEdgeCount (h + h) ra + compEdgeCount (h + h) rb ≤
      compEdgeCount (h + h) (ra + rb) by
    have hmul : (qa + qb) * ((h + h) / 2) = qa * ((h + h) / 2) + qb * ((h + h) / 2) :=
      Nat.add_mul qa qb _
    omega
  have hdiv2 : (h + h) / 2 = h := by omega
  by_cases hra_le : ra ≤ h
  · rw [compEdgeCount_eq_zero_of_le_div_two (p := h + h) (m := ra) (by omega), zero_add]
    exact compEdgeCount_mono (h + h) (Nat.le_add_left rb ra)
  · by_cases hrb_le : rb ≤ h
    · rw [compEdgeCount_eq_zero_of_le_div_two (p := h + h) (m := rb) (by omega), add_zero]
      exact compEdgeCount_mono (h + h) (Nat.le_add_right ra rb)
    · have hsum_ge : h + h ≤ ra + rb := by omega
      have hrem_lt : ra + rb - (h + h) < h + h := by omega
      have hsplit : ra + rb = (ra + rb - (h + h)) + (h + h) := by omega
      rw [compEdgeCount_of_lt hra_lt, compEdgeCount_of_lt hrb_lt, hsplit, compEdgeCount_add_self,
        compEdgeCount_of_lt hrem_lt, hdiv2]
      omega

/-- First branch of `compEdgeCount (2 ^ (n - 1)) m`: `0` when `m ≤ 2 ^ (n - 2)`. -/
theorem compEdgeCount_two_pow_sub_one_eq_zero {n m : ℕ} (hm : m ≤ 2 ^ (n - 2)) :
    compEdgeCount (2 ^ (n - 1)) m = 0 := by
  rcases le_or_gt n 1 with hn1 | hn2
  · have hpow : n - 1 = 0 := by omega
    rw [hpow, pow_zero]
    simp [compEdgeCount_def, Nat.mod_one]
  · refine compEdgeCount_two_pow_eq_zero (by omega) ?_
    rwa [show n - 1 - 1 = n - 2 by omega]

/-- Second branch of `compEdgeCount (2 ^ (n - 1)) m`: `m - 2 ^ (n - 2)` when `m ≤ 2 ^ (n - 1)`. -/
theorem compEdgeCount_two_pow_sub_one_of_le {n m : ℕ} (hm : m ≤ 2 ^ (n - 1)) :
    compEdgeCount (2 ^ (n - 1)) m = m - 2 ^ (n - 2) := by
  rcases le_or_gt n 1 with hn1 | hn2
  · have h1 : n - 1 = 0 := by omega
    have h2 : n - 2 = 0 := by omega
    rw [h1, pow_zero] at hm
    rw [h1, h2, pow_zero, compEdgeCount_def, Nat.div_one, Nat.mod_one]
    omega
  · rw [compEdgeCount_two_pow_of_le (by omega) hm, show n - 1 - 1 = n - 2 by omega]

/-- Third branch of `compEdgeCount (2 ^ (n - 1)) m`: `2 ^ (n - 2)` when `2 ≤ n` and
`2 ^ (n - 1) ≤ m ≤ 2 ^ (n - 1) + 2 ^ (n - 2)`. -/
theorem compEdgeCount_two_pow_sub_one_eq_two_pow {n m : ℕ} (hn : 2 ≤ n)
    (hlo : 2 ^ (n - 1) ≤ m) (hhi : m ≤ 2 ^ (n - 1) + 2 ^ (n - 2)) :
    compEdgeCount (2 ^ (n - 1)) m = 2 ^ (n - 2) := by
  have hm_eq : m = (m - 2 ^ (n - 1)) + 2 ^ (n - 1) := by omega
  have hr_le : m - 2 ^ (n - 1) ≤ 2 ^ (n - 2) := by omega
  have hdiv : 2 ^ (n - 1) / 2 = 2 ^ (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, _root_.pow_succ' 2 (n - 2)]
    omega
  rw [hm_eq, compEdgeCount_add_self, compEdgeCount_two_pow_sub_one_eq_zero hr_le, zero_add, hdiv]

/-- Fourth branch of `compEdgeCount (2 ^ (n - 1)) m`: `m - 2 ^ (n - 1)` when `2 ≤ n` and
`2 ^ (n - 1) + 2 ^ (n - 2) ≤ m ≤ 2 ^ n`. -/
theorem compEdgeCount_two_pow_sub_one_eq_sub {n m : ℕ} (hn : 2 ≤ n)
    (hlo : 2 ^ (n - 1) + 2 ^ (n - 2) ≤ m) (hhi : m ≤ 2 ^ n) :
    compEdgeCount (2 ^ (n - 1)) m = m - 2 ^ (n - 1) := by
  have hpow_n : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, _root_.pow_succ' 2 (n - 1)]
    ring
  have hlo' : 2 ^ (n - 1) ≤ m := le_trans (Nat.le_add_right _ _) hlo
  have hm_eq : m = (m - 2 ^ (n - 1)) + 2 ^ (n - 1) := by omega
  have hr_le : m - 2 ^ (n - 1) ≤ 2 ^ (n - 1) := by omega
  have hr_lo : 2 ^ (n - 2) ≤ m - 2 ^ (n - 1) := by omega
  have hdiv : 2 ^ (n - 1) / 2 = 2 ^ (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, _root_.pow_succ' 2 (n - 2)]
    omega
  rw [hm_eq, compEdgeCount_add_self, compEdgeCount_two_pow_sub_one_of_le hr_le, hdiv]
  omega

/-- Complete four-branch piecewise formula for `compEdgeCount (2 ^ (n - 1)) m` on `m ≤ 2 ^ n`
when `2 ≤ n`. -/
theorem compEdgeCount_two_pow_sub_one {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ 2 ^ n) :
    compEdgeCount (2 ^ (n - 1)) m =
      if m ≤ 2 ^ (n - 2) then 0
      else if m ≤ 2 ^ (n - 1) then m - 2 ^ (n - 2)
      else if m < 2 ^ (n - 1) + 2 ^ (n - 2) then 2 ^ (n - 2)
      else m - 2 ^ (n - 1) := by
  split_ifs with h1 h2 h3
  · exact compEdgeCount_two_pow_sub_one_eq_zero h1
  · exact compEdgeCount_two_pow_sub_one_of_le h2
  · exact compEdgeCount_two_pow_sub_one_eq_two_pow hn (by omega) h3.le
  · exact compEdgeCount_two_pow_sub_one_eq_sub hn (by omega) hm

/-- Sharpness witness for `Even p` in `Nat.compEdgeCount_superadditive`: at odd period `p = 3`,
`compEdgeCount 3 2 + compEdgeCount 3 2 > compEdgeCount 3 (2 + 2)`. -/
theorem exists_not_compEdgeCount_superadditive_odd :
    ∃ p a b : ℕ, Odd p ∧ 2 ≤ p ∧
      ¬ (compEdgeCount p a + compEdgeCount p b ≤ compEdgeCount p (a + b)) :=
  ⟨3, 2, 2, by decide, by decide, by decide⟩

end CompEdgeCount

end Nat

namespace SimpleGraph

/-! ### 3. Biconnectedness and Internal Edge Counts of `PaperLib.Subcube.initialBinFinset` -/

section InitialSegmentBiconnected

private lemma mem_initialBinFinset_iff_ofBoolVec_lt_uncond {m n : ℕ} {x : Fin n → Bool} :
    x ∈ PaperLib.Subcube.initialBinFinset m n ↔ PaperLib.Nat.ofBoolVec x < m := by
  rcases le_or_gt m (2 ^ n) with hm | hm
  · exact PaperLib.Subcube.mem_initialBinFinset_iff_ofBoolVec_lt hm
  · refine ⟨fun _ ↦ (PaperLib.Nat.ofBoolVec_lt_two_pow x).trans hm, fun hx ↦ ?_⟩
    rw [PaperLib.Subcube.mem_initialBinFinset_iff]
    exact ⟨PaperLib.Nat.ofBoolVec x, hx, PaperLib.Nat.binVec_ofBoolVec x⟩

private lemma ofBoolVec_update_add {n : ℕ} (x : Fin n → Bool) (i : Fin n) (b : Bool) :
    PaperLib.Nat.ofBoolVec (Function.update x i b) + (x i).toNat * 2 ^ (i : ℕ) =
      PaperLib.Nat.ofBoolVec x + b.toNat * 2 ^ (i : ℕ) := by
  have hx := Finset.add_sum_erase Finset.univ (fun j : Fin n ↦ (x j).toNat * 2 ^ (j : ℕ))
    (Finset.mem_univ i)
  have hu := Finset.add_sum_erase Finset.univ
    (fun j : Fin n ↦ (Function.update x i b j).toNat * 2 ^ (j : ℕ)) (Finset.mem_univ i)
  have herase :
      ∑ j ∈ Finset.univ.erase i, (Function.update x i b j).toNat * 2 ^ (j : ℕ) =
        ∑ j ∈ Finset.univ.erase i, (x j).toNat * 2 ^ (j : ℕ) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [PaperLib.Nat.ofBoolVec_def, ← hu, Function.update_self, herase, PaperLib.Nat.ofBoolVec_def,
    ← hx]
  ring

private lemma ofBoolVec_const_true_add_one (n : ℕ) :
    PaperLib.Nat.ofBoolVec (fun _ : Fin n ↦ true) + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [PaperLib.Nat.ofBoolVec_succ, pow_succ']
    have : (true : Bool).toNat = 1 := rfl
    omega

private lemma connected_induce_hypercubeGraph_of_update_const {n : ℕ}
    {S : Set (Fin n → Bool)} (b : Bool) (hz : (fun _ : Fin n ↦ b) ∈ S)
    (hstep : ∀ x ∈ S, ∀ i : Fin n, x i ≠ b → Function.update x i b ∈ S) :
    ((hypercubeGraph n).induce S).Connected := by
  let z : Fin n → Bool := fun _ ↦ b
  have hreach : ∀ (w : ℕ) (x : Fin n → Bool) (hx : x ∈ S),
      #(Finset.univ.filter (fun i : Fin n ↦ x i ≠ b)) = w →
      ((hypercubeGraph n).induce S).Reachable ⟨x, hx⟩ ⟨z, hz⟩ := by
    intro w
    induction w with
    | zero =>
      intro x hx hw
      have hxz : x = z := funext fun i ↦ by_contra fun hne ↦ by
        have hi : i ∈ Finset.univ.filter (fun j : Fin n ↦ x j ≠ b) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        exact absurd (Finset.card_pos.mpr ⟨i, hi⟩) (by omega)
      subst hxz
      exact Reachable.rfl
    | succ w ih =>
      intro x hx hw
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (w.succ_pos.trans_eq hw.symm)
      have hxi : x i ≠ b := (Finset.mem_filter.mp hi).2
      let x' := Function.update x i b
      have hx' : x' ∈ S := hstep x hx i hxi
      have hadj : ((hypercubeGraph n).induce S).Adj ⟨x, hx⟩ ⟨x', hx'⟩ :=
        adj_hypercubeGraph_update x i hxi.symm
      have herase : Finset.univ.filter (fun j : Fin n ↦ x' j ≠ b) =
          (Finset.univ.filter (fun j : Fin n ↦ x j ≠ b)).erase i := by
        ext j
        by_cases hji : j = i <;> simp [x', hji]
      exact hadj.reachable.trans
        (ih x' hx' (by rw [herase, Finset.card_erase_of_mem hi, hw]; rfl))
  let _ : Nonempty S := ⟨⟨z, hz⟩⟩
  exact ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ (hreach _ u hu rfl).trans (hreach _ v hv rfl).symm⟩

/-- For `1 ≤ m`, the induced subgraph of `hypercubeGraph n` on
`PaperLib.Subcube.initialBinFinset m n` is connected. -/
theorem connected_induce_hypercubeGraph_initialBinFinset {n m : ℕ} (hm1 : 1 ≤ m) :
    ((hypercubeGraph n).induce
      (PaperLib.Subcube.initialBinFinset m n : Set (Fin n → Bool))).Connected := by
  refine connected_induce_hypercubeGraph_of_update_const false ?_ fun x hx i _ ↦ ?_
  · rw [Finset.mem_coe, mem_initialBinFinset_iff_ofBoolVec_lt_uncond,
      PaperLib.Nat.ofBoolVec_const_false]
    omega
  · rw [Finset.mem_coe, mem_initialBinFinset_iff_ofBoolVec_lt_uncond] at hx ⊢
    have hupd := ofBoolVec_update_add x i false
    simp only [Bool.toNat_false, zero_mul, add_zero] at hupd
    omega

/-- For `m < 2 ^ n`, the induced subgraph of `hypercubeGraph n` on the complement
`(PaperLib.Subcube.initialBinFinset m n)ᶜ` is connected. -/
theorem connected_induce_hypercubeGraph_compl_initialBinFinset {n m : ℕ} (hm : m < 2 ^ n) :
    ((hypercubeGraph n).induce
      (((PaperLib.Subcube.initialBinFinset m n)ᶜ : Finset (Fin n → Bool)) :
        Set (Fin n → Bool))).Connected := by
  refine connected_induce_hypercubeGraph_of_update_const true ?_ fun x hx i _ ↦ ?_
  · rw [Finset.mem_coe, Finset.mem_compl, mem_initialBinFinset_iff_ofBoolVec_lt_uncond]
    have htop := ofBoolVec_const_true_add_one n
    omega
  · rw [Finset.mem_coe, Finset.mem_compl, mem_initialBinFinset_iff_ofBoolVec_lt_uncond] at hx ⊢
    have hupd := ofBoolVec_update_add x i true
    simp only [Bool.toNat_true, one_mul] at hupd
    have hle : (x i).toNat * 2 ^ (i : ℕ) ≤ 2 ^ (i : ℕ) := by
      simpa using Nat.mul_le_mul_right (2 ^ (i : ℕ)) (Bool.toNat_le (x i))
    omega

/-- For `1 ≤ m` and `m < 2 ^ n`, `PaperLib.Subcube.initialBinFinset m n` is a biconnected vertex
subset of `hypercubeGraph n`. -/
theorem isBiconnectedSubset_hypercubeGraph_initialBinFinset {n m : ℕ} (hm1 : 1 ≤ m)
    (hmn : m < 2 ^ n) :
    (hypercubeGraph n).IsBiconnectedSubset (PaperLib.Subcube.initialBinFinset m n) :=
  ⟨connected_induce_hypercubeGraph_initialBinFinset hm1,
    connected_induce_hypercubeGraph_compl_initialBinFinset hmn⟩

/-- For `1 ≤ m` and `m < 2 ^ n`, `PaperLib.Subcube.initialBinFinset m n` is a biconnected vertex
subset of `enhancedHypercubeGraph n k`. -/
theorem isBiconnectedSubset_enhancedHypercubeGraph_initialBinFinset {n k m : ℕ} (hm1 : 1 ≤ m)
    (hmn : m < 2 ^ n) :
    (enhancedHypercubeGraph n k).IsBiconnectedSubset (PaperLib.Subcube.initialBinFinset m n) :=
  (isBiconnectedSubset_hypercubeGraph_initialBinFinset hm1 hmn).mono
    (hypercubeGraph_le_enhancedHypercubeGraph n k)

end InitialSegmentBiconnected

section InitialSegmentInternalEdges

/-- For `m ≤ 2 ^ n`, the initial binary segment `PaperLib.Subcube.initialBinFinset m n` spans
exactly `Nat.digitSumPrefix 2 m` internal edges in `hypercubeGraph n`. -/
theorem card_internalEdgeFinset_hypercubeGraph_initialBinFinset {n m : ℕ} (hm : m ≤ 2 ^ n) :
    #((hypercubeGraph n).internalEdgeFinset (PaperLib.Subcube.initialBinFinset m n)) =
      Nat.digitSumPrefix 2 m := by
  rw [internalEdgeFinset_def,
    ← PaperLib.Subcube.containedSubcubeCount_one_eq_card_edgeFinset_filter,
    PaperLib.Subcube.containedSubcubeCount_initialBinFinset hm,
    Nat.digitSumPrefix_two_eq_sum_popcount]
  exact Finset.sum_congr rfl fun j _ ↦ PaperLib.Nat.popcountChoose_one_left j

private lemma ofBoolVec_flip_lt :
    ∀ (n d : ℕ), d ≤ n → ∀ (x : Fin n → Bool),
      PaperLib.Nat.ofBoolVec (fun i : Fin n ↦ if i.val < d then !x i else x i) =
        (PaperLib.Nat.ofBoolVec x / 2 ^ d) * 2 ^ d +
          (2 ^ d - 1 - PaperLib.Nat.ofBoolVec x % 2 ^ d) := by
  intro n
  induction n with
  | zero =>
    intro d hd x
    obtain rfl : d = 0 := by omega
    simp
  | succ n ih =>
    intro d hd x
    cases d with
    | zero => simp
    | succ d =>
      have hd' : d ≤ n := by omega
      let x' : Fin n → Bool := fun r ↦ x r.succ
      have hsucc_y : (fun r : Fin n ↦
          (if r.succ.val < d + 1 then !x r.succ else x r.succ)) =
          fun r : Fin n ↦ if r.val < d then !x' r else x' r := by
        funext r
        simp only [Fin.val_succ, Nat.add_lt_add_iff_right, x']
      rw [PaperLib.Nat.ofBoolVec_succ, PaperLib.Nat.ofBoolVec_succ x, hsucc_y, ih d hd' x']
      simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte]
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := _root_.pow_succ' 2 d
      have hpos : 0 < 2 ^ d := by positivity
      let X := PaperLib.Nat.ofBoolVec x'
      change (!(x 0)).toNat + 2 * ((X / 2 ^ d) * 2 ^ d + (2 ^ d - 1 - X % 2 ^ d)) =
        (((x 0).toNat + 2 * X) / 2 ^ (d + 1)) * 2 ^ (d + 1) +
          (2 ^ (d + 1) - 1 - ((x 0).toNat + 2 * X) % 2 ^ (d + 1))
      have hr : X % 2 ^ d < 2 ^ d := Nat.mod_lt X hpos
      have hdiv_mod := Nat.div_add_mod X (2 ^ d)
      cases hx0 : x 0
      · have hb : (false : Bool).toNat = 0 := rfl
        have hnb : (!false : Bool).toNat = 1 := rfl
        rw [hb, hnb, zero_add, hpow]
        have hdiv : (2 * X) / (2 * 2 ^ d) = X / 2 ^ d :=
          Nat.mul_div_mul_left X (2 ^ d) (by decide)
        have hmod : (2 * X) % (2 * 2 ^ d) = 2 * (X % 2 ^ d) :=
          Nat.mul_mod_mul_left 2 X (2 ^ d)
        rw [hdiv, hmod]
        have : (X / 2 ^ d) * (2 * 2 ^ d) = 2 * ((X / 2 ^ d) * 2 ^ d) := by ring
        omega
      · have hb : (true : Bool).toNat = 1 := rfl
        have hnb : (!true : Bool).toNat = 0 := rfl
        rw [hb, hnb, zero_add, hpow]
        have hsplit : 1 + 2 * X = (1 + 2 * (X % 2 ^ d)) + (2 * 2 ^ d) * (X / 2 ^ d) := by
          linarith
        have hlt_rem : 1 + 2 * (X % 2 ^ d) < 2 * 2 ^ d := by omega
        have hdiv : (1 + 2 * X) / (2 * 2 ^ d) = X / 2 ^ d := by
          rw [hsplit, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt_rem, zero_add]
        have hmod : (1 + 2 * X) % (2 * 2 ^ d) = 1 + 2 * (X % 2 ^ d) := by
          rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_rem]
        rw [hdiv, hmod]
        have : (X / 2 ^ d) * (2 * 2 ^ d) = 2 * ((X / 2 ^ d) * 2 ^ d) := by ring
        omega

/-- Binary integer value of `kComplementaryFlip n k x` for `1 ≤ k ≤ n`: with
`p = 2 ^ (n - k + 1)`, flipping the lowest `n - k + 1` bits reflects `PaperLib.Nat.ofBoolVec x`
inside its length-`p` dyadic block. -/
theorem ofBoolVec_kComplementaryFlip {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (x : Fin n → Bool) :
    PaperLib.Nat.ofBoolVec (kComplementaryFlip n k x) =
      (PaperLib.Nat.ofBoolVec x / 2 ^ (n - k + 1)) * 2 ^ (n - k + 1) +
        (2 ^ (n - k + 1) - 1 - PaperLib.Nat.ofBoolVec x % 2 ^ (n - k + 1)) := by
  have heq : kComplementaryFlip n k x =
      fun i : Fin n ↦ if i.val < n - k + 1 then !x i else x i := by
    funext i
    rw [kComplementaryFlip_apply]
    have hiff : (i.val + k ≤ n) ↔ (i.val < n - k + 1) := by omega
    simp [hiff]
  rw [heq]
  exact ofBoolVec_flip_lt n (n - k + 1) (by omega) x

/-- Exact internal edge count of `PaperLib.Subcube.initialBinFinset m n` in
`enhancedHypercubeGraph n k`: for `1 ≤ k ≤ n - 1` and `m ≤ 2 ^ n`, the induced subgraph spans
`Nat.digitSumPrefix 2 m + Nat.compEdgeCount (2 ^ (n - k + 1)) m` edges. -/
theorem card_internalEdgeFinset_enhancedHypercubeGraph_initialBinFinset {n k m : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) (hm : m ≤ 2 ^ n) :
    #((enhancedHypercubeGraph n k).internalEdgeFinset (PaperLib.Subcube.initialBinFinset m n)) =
      Nat.digitSumPrefix 2 m + Nat.compEdgeCount (2 ^ (n - k + 1)) m := by
  let p := 2 ^ (n - k + 1)
  have heven : Even p := by
    refine ⟨2 ^ (n - k), ?_⟩
    change 2 ^ (n - k + 1) = 2 ^ (n - k) + 2 ^ (n - k)
    rw [pow_succ']
    ring
  have hp2 : 2 ≤ p := by
    have : 1 ≤ n - k + 1 := by omega
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (n - k + 1) := Nat.pow_le_pow_right (by decide) this
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_lt : m < 2 ^ n := Nat.lt_of_succ_le hm
    let A := PaperLib.Subcube.initialBinFinset m n
    let x := PaperLib.Nat.binVec n m
    have hx_val : PaperLib.Nat.ofBoolVec x = m := PaperLib.Nat.ofBoolVec_binVec hm_lt
    have hx_notMem : x ∉ A := by
      rw [PaperLib.Subcube.mem_initialBinFinset_iff_ofBoolVec_lt hm_lt.le, hx_val]
      exact lt_irrefl m
    have hins : PaperLib.Subcube.initialBinFinset (m + 1) n = insert x A := by
      rw [PaperLib.Subcube.initialBinFinset_def, Finset.range_add_one, Finset.image_insert,
        ← PaperLib.Subcube.initialBinFinset_def]
    have hhc_step : #((hypercubeGraph n).internalEdgeFinset (insert x A)) =
        #((hypercubeGraph n).internalEdgeFinset A) +
          #(A.filter ((hypercubeGraph n).Adj x ·)) :=
      card_internalEdgeFinset_insert_of_notMem _ hx_notMem
    rw [← hins, card_internalEdgeFinset_hypercubeGraph_initialBinFinset hm,
      card_internalEdgeFinset_hypercubeGraph_initialBinFinset hm_lt.le,
      Nat.digitSumPrefix_two_succ] at hhc_step
    have hdeg_hc : #(A.filter ((hypercubeGraph n).Adj x ·)) = m.popcount := by omega
    have hcomp_not_adj : ¬ (hypercubeGraph n).Adj x (kComplementaryFlip n k x) :=
      not_adj_hypercubeGraph_kComplementaryFlip hk1 hkn x
    have hfilter_eq :
        #(A.filter ((enhancedHypercubeGraph n k).Adj x ·)) =
          #(A.filter ((hypercubeGraph n).Adj x ·)) +
            if kComplementaryFlip n k x ∈ A then 1 else 0 := by
      by_cases hmem : kComplementaryFlip n k x ∈ A
      · have hset : A.filter ((enhancedHypercubeGraph n k).Adj x ·) =
            insert (kComplementaryFlip n k x) (A.filter ((hypercubeGraph n).Adj x ·)) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_insert, enhancedHypercubeGraph_adj,
            isKComplementaryEdge_iff]
          constructor
          · rintro ⟨hyA, hq | ⟨-, rfl⟩⟩
            · exact Or.inr ⟨hyA, hq⟩
            · exact Or.inl rfl
          · rintro (rfl | ⟨hyA, hq⟩)
            · exact ⟨hmem, Or.inr ⟨(kComplementaryFlip_ne hk1 (by omega) x).symm, rfl⟩⟩
            · exact ⟨hyA, Or.inl hq⟩
        have hnotMem_flt : kComplementaryFlip n k x ∉ A.filter ((hypercubeGraph n).Adj x ·) :=
          fun h ↦ hcomp_not_adj (Finset.mem_filter.mp h).2
        rw [hset, Finset.card_insert_of_notMem hnotMem_flt]
        simp only [hmem, ↓reduceIte]
      · have hset : A.filter ((enhancedHypercubeGraph n k).Adj x ·) =
            A.filter ((hypercubeGraph n).Adj x ·) := by
          ext y
          simp only [Finset.mem_filter, enhancedHypercubeGraph_adj, isKComplementaryEdge_iff]
          refine ⟨fun ⟨hyA, h⟩ ↦ ⟨hyA, ?_⟩, fun ⟨hyA, hq⟩ ↦ ⟨hyA, Or.inl hq⟩⟩
          rcases h with hq | ⟨-, rfl⟩
          · exact hq
          · exact (hmem hyA).elim
        rw [hset]
        simp only [hmem, ↓reduceIte, add_zero]
    have hmem_iff : (kComplementaryFlip n k x ∈ A) ↔ p / 2 ≤ m % p := by
      rw [PaperLib.Subcube.mem_initialBinFinset_iff_ofBoolVec_lt hm_lt.le,
        ofBoolVec_kComplementaryFlip hk1 (by omega) x, hx_val]
      change (m / p) * p + (p - 1 - m % p) < m ↔ p / 2 ≤ m % p
      obtain ⟨h, hp_eq⟩ := heven
      have hdiv_mod := Nat.div_add_mod m p
      have hmod_lt : m % p < p := Nat.mod_lt m (by omega)
      have hm_eq : m = (m / p) * p + m % p := by linarith
      omega
    have hc_succ := Nat.compEdgeCount_succ heven hp2 m
    dsimp only [p] at hc_succ hmem_iff
    rw [hins, card_internalEdgeFinset_insert_of_notMem _ hx_notMem, ih hm_lt.le, hfilter_eq,
      hdeg_hc, Nat.digitSumPrefix_two_succ, hc_succ]
    by_cases hc : 2 ^ (n - k + 1) / 2 ≤ m % 2 ^ (n - k + 1)
    · have hmemA : kComplementaryFlip n k x ∈ A := hmem_iff.mpr hc
      simp only [hmemA, hc, ↓reduceIte]
      omega
    · have hnmemA : kComplementaryFlip n k x ∉ A := mt hmem_iff.mp hc
      simp only [hnmemA, hc, ↓reduceIte]
      omega

end InitialSegmentInternalEdges

/-! ### 4. Concrete Witnesses and Boundary Sharpness on $Q_{4, 2}$ -/

section Witnesses

/-- Concrete witness on $Q_{4, 2}$ at $m = 4$: `PaperLib.Subcube.initialBinFinset 4 4` spans
`4` internal edges in `enhancedHypercubeGraph 4 2`. -/
theorem card_internalEdgeFinset_enhancedHypercubeGraph_four_two_four :
    #((enhancedHypercubeGraph 4 2).internalEdgeFinset
      (PaperLib.Subcube.initialBinFinset 4 4)) = 4 := by
  rw [card_internalEdgeFinset_enhancedHypercubeGraph_initialBinFinset (by omega) (by omega)
    (by omega)]
  decide

/-- Concrete witness on $Q_{4, 2}$ at $m = 6$: `PaperLib.Subcube.initialBinFinset 6 4` spans
`9` internal edges in `enhancedHypercubeGraph 4 2`. -/
theorem card_internalEdgeFinset_enhancedHypercubeGraph_four_two_six :
    #((enhancedHypercubeGraph 4 2).internalEdgeFinset
      (PaperLib.Subcube.initialBinFinset 6 4)) = 9 := by
  rw [card_internalEdgeFinset_enhancedHypercubeGraph_initialBinFinset (by omega) (by omega)
    (by omega)]
  decide

/-- Concrete witness on $Q_{4, 2}$ at $m = 8$: `PaperLib.Subcube.initialBinFinset 8 4` spans
`16` internal edges in `enhancedHypercubeGraph 4 2`. -/
theorem card_internalEdgeFinset_enhancedHypercubeGraph_four_two_eight :
    #((enhancedHypercubeGraph 4 2).internalEdgeFinset
      (PaperLib.Subcube.initialBinFinset 8 4)) = 16 := by
  rw [card_internalEdgeFinset_enhancedHypercubeGraph_initialBinFinset (by omega) (by omega)
    (by omega)]
  decide

/-- Boundary sharpness at `m = 0`: the empty segment `PaperLib.Subcube.initialBinFinset 0 n`
is never biconnected in `enhancedHypercubeGraph n k`. -/
theorem not_isBiconnectedSubset_enhancedHypercubeGraph_initialBinFinset_zero (n k : ℕ) :
    ¬ (enhancedHypercubeGraph n k).IsBiconnectedSubset (PaperLib.Subcube.initialBinFinset 0 n) := by
  rw [PaperLib.Subcube.initialBinFinset_zero, isBiconnectedSubset_iff]
  rintro ⟨hconn, -⟩
  obtain ⟨⟨_, hx⟩⟩ := hconn.nonempty
  exact Finset.notMem_empty _ hx

/-- Boundary sharpness at `m = 2 ^ n`: the full vertex set
`PaperLib.Subcube.initialBinFinset (2 ^ n) n` is never biconnected in
`enhancedHypercubeGraph n k`. -/
theorem not_isBiconnectedSubset_enhancedHypercubeGraph_initialBinFinset_two_pow (n k : ℕ) :
    ¬ (enhancedHypercubeGraph n k).IsBiconnectedSubset
      (PaperLib.Subcube.initialBinFinset (2 ^ n) n) := by
  rw [isBiconnectedSubset_iff]
  rintro ⟨-, hconn⟩
  obtain ⟨⟨x, hx⟩⟩ := hconn.nonempty
  rw [Finset.mem_coe, Finset.mem_compl,
    PaperLib.Subcube.mem_initialBinFinset_iff_ofBoolVec_lt le_rfl] at hx
  exact hx (PaperLib.Nat.ofBoolVec_lt_two_pow x)

end Witnesses

end SimpleGraph
