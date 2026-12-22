module

public import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm
public import TauCeti.Data.ZMod.MulCastHom
public import TauCeti.InformationTheory.Coding.Additive.Equivalence

/-!
# Lee Weight, Lee Distance, and the MLDR Parameter

This module develops the foundational theory of the Lee metric on `ZMod q` and finite product word
spaces `ι → ZMod q`, together with the maximum Lee distance with respect to rank (MLDR) parameter
for linear codes over prime-power residue rings `ZMod (p ^ t)`, proved under standard Lean axioms:

1. **Element Lee weight (`ZMod.leeWeight`)**: `min a.val (q - a.val)`, zero/negation/positivity
   characterizations, upper bound by `ZMod.maxElemLeeWeight q = q / 2`, coincidence with `{0, 1}`
   for `q ∈ {2, 3}`, exact scaling under `p ^ (t - 1)`, the identity
   `min (w_L (a - b)) (w_L (a + b)) = |w_L a - w_L b|`, and subadditivity.
2. **Maximum and average nonzero Lee weight**: `ZMod.maxElemLeeWeight`, the exact total-weight
   identity `4 * ∑ a : ZMod q, leeWeight a = if Even q then q ^ 2 else q ^ 2 - 1`, and
   `ZMod.avgNonzeroLeeWeight` together with positivity, bounds `1 ≤ μ_q ≤ ⌊q / 2⌋`, and concrete
   evaluations for `q = 2, 3, 4, 5`.
3. **Word Lee weight and distance (`InformationTheory.Coding.leeNorm`,
   `InformationTheory.Coding.leeDist`)**: coordinate-sum Lee weight and distance, metric axioms,
   comparisons with `hammingNorm`/`hammingDist`, coincidence with Hamming weight/distance for
   `q ∈ {2, 3}`, invariance under coordinate relabeling (`LinearMap.funLeft`, `Equiv`) and signed
   permutations (`signedEquiv`), and prime-power socle scaling (`leeNorm_smul_primePow`).
4. **Minimum Lee distance (`Set.leeMinDist`)**: `sInf` of pairwise Lee distances between distinct
   words, attainment, positivity/zero characterizations, upper bound `Fintype.card ι * (q / 2)`,
   additive-code weight characterization, Hamming comparisons, and reindexing/signed-permutation
   invariance for additive and `ZMod q`-linear codes.
5. **MLDR optimal parameter and MLDR codes (`InformationTheory.Coding.mldrMaxLeeMinDist`,
   `InformationTheory.Coding.IsMLDR`)**: extremal parameter `Φ(n, K, p^t)` over rank-`K` linear
   codes in `Fin n → ZMod (p ^ t)`, boundedness, universal upper bound, attainment for `p.Prime`,
   `1 ≤ t`, `1 ≤ K ≤ n`, reindexing invariance, and nontrivial `[2, 1]_5` positive and negative
   witnesses.

## Main declarations

* `ZMod.leeWeight`, `ZMod.maxElemLeeWeight`, `ZMod.sum_leeWeight_four_mul`,
  `ZMod.avgNonzeroLeeWeight`.
* `InformationTheory.Coding.leeNorm`, `InformationTheory.Coding.leeDist`,
  `InformationTheory.Coding.leeNorm_smul_primePow`,
  `InformationTheory.Coding.leeNorm_signedEquiv`, `InformationTheory.Coding.leeDist_signedEquiv`.
* `Set.leeMinDist`, `InformationTheory.Coding.leeMinDist_reindex_additiveCode`,
  `InformationTheory.Coding.leeMinDist_reindex_linearCode`,
  `InformationTheory.Coding.leeMinDist_signedEquiv`.
* `InformationTheory.Coding.mldrMaxLeeMinDist`, `InformationTheory.Coding.IsMLDR`,
  `InformationTheory.Coding.exists_linearCode_leeMinDist_eq_mldrMaxLeeMinDist`,
  `InformationTheory.Coding.exists_isMLDR`.

## References

* Tim L. Alderson, *Bounds on MLDR Codes Over ${\mathbb Z}_{p^t}$*, arXiv:2408.11107 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Element Lee weight and maximum / average nonzero Lee weight -/

namespace ZMod

/-- The Lee weight of a residue `a : ZMod q` is `min a.val (q - a.val)`. -/
def leeWeight {q : ℕ} (a : ZMod q) : ℕ := min a.val (q - a.val)

/-- Definitional formula for `ZMod.leeWeight`. -/
theorem leeWeight_def {q : ℕ} (a : ZMod q) : leeWeight a = min a.val (q - a.val) := rfl

/-- The maximum element Lee weight in `ZMod q` is `⌊q / 2⌋`. -/
def maxElemLeeWeight (q : ℕ) : ℕ := q / 2

/-- Definitional formula for `ZMod.maxElemLeeWeight`. -/
theorem maxElemLeeWeight_def (q : ℕ) : maxElemLeeWeight q = q / 2 := rfl

/-- The zero residue has Lee weight zero. -/
@[simp]
theorem leeWeight_zero {q : ℕ} : leeWeight (0 : ZMod q) = 0 := by simp [leeWeight_def]

/-- Negation preserves the element Lee weight for `q ≠ 0`. -/
@[simp]
theorem leeWeight_neg {q : ℕ} [NeZero q] (a : ZMod q) : leeWeight (-a) = leeWeight a := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hlt : a.val < q := a.val_lt
    have hneg : (-a).val = q - a.val := by rw [ZMod.neg_val]; simp [ha]
    rw [leeWeight_def, leeWeight_def, hneg]; omega

/-- For `q ≠ 0`, a residue has Lee weight zero if and only if it is zero. -/
@[simp]
theorem leeWeight_eq_zero_iff {q : ℕ} [NeZero q] {a : ZMod q} : leeWeight a = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact leeWeight_zero⟩
  have hlt : a.val < q := a.val_lt
  rw [leeWeight_def] at h
  rcases min_eq_iff.mp h with ⟨h0, _⟩ | ⟨h0, _⟩
  · exact (ZMod.val_eq_zero a).mp h0
  · omega

/-- For `q ≠ 0`, a residue has positive Lee weight if and only if it is nonzero. -/
@[simp]
theorem leeWeight_pos_iff {q : ℕ} [NeZero q] {a : ZMod q} : 0 < leeWeight a ↔ a ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, leeWeight_eq_zero_iff]

/-- For `q ≥ 2`, the residue `1 : ZMod q` has Lee weight `1`. -/
@[simp]
theorem leeWeight_one {q : ℕ} (hq : 2 ≤ q) : leeWeight (1 : ZMod q) = 1 := by
  have : Fact (1 < q) := ⟨hq⟩
  rw [leeWeight_def, ZMod.val_one]; omega

/-- Every residue in `ZMod q` has Lee weight at most `maxElemLeeWeight q = ⌊q / 2⌋`. -/
theorem leeWeight_le_maxElemLeeWeight {q : ℕ} (a : ZMod q) :
    leeWeight a ≤ maxElemLeeWeight q := by
  rw [leeWeight_def, maxElemLeeWeight_def]; omega

/-- For `q ∈ {2, 3}`, element Lee weight is `0` on `0` and `1` on nonzero residues. -/
theorem leeWeight_eq_ite_of_le_three {q : ℕ} (hq : q = 2 ∨ q = 3) (a : ZMod q) :
    leeWeight a = if a = 0 then 0 else 1 := by
  rcases hq with rfl | rfl <;> fin_cases a <;> decide

/-- Scaling a residue in `ZMod m` by `k` into `ZMod n` (`n = m * k`) scales Lee weight by `k`. -/
theorem leeWeight_natCast_mul_val {m k n : ℕ} (hn : n = m * k) (a : ZMod m) :
    leeWeight ((k * a.val : ℕ) : ZMod n) = k * leeWeight a := by
  rw [leeWeight_def, leeWeight_def, ZMod.val_natCast_mul_val hn a]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rcases mul_eq_zero.mp hn.symm with rfl | rfl <;> simp
  · rw [hn, mul_comm m k, ← Nat.mul_sub_left_distrib]
    rcases le_total a.val (m - a.val) with h | h
    · rw [min_eq_left h, min_eq_left (Nat.mul_le_mul_left k h)]
    · rw [min_eq_right h, min_eq_right (Nat.mul_le_mul_left k h)]

/-- `ZMod.mulCastHom` scales element Lee weight by the multiplier `k`. -/
theorem leeWeight_mulCastHom {m k n : ℕ} (h : m * k = n) (a : ZMod m) :
    leeWeight (mulCastHom k h a) = k * leeWeight a := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hn0 : n = 0 := by simpa using h.symm
    subst hn0; simp [leeWeight_def]
  · have : NeZero m := ⟨hm_pos.ne'⟩
    rw [mulCastHom_apply, ZMod.cast_eq_val, mul_comm, ← Nat.cast_mul]
    exact leeWeight_natCast_mul_val h.symm a

/-- For `1 ≤ t`, multiplying `a : ZMod p` by `p ^ (t - 1)` in `ZMod (p ^ t)` scales Lee weight
by `p ^ (t - 1)`. -/
theorem leeWeight_mul_primePow {p t : ℕ} (ht : 1 ≤ t) (a : ZMod p) :
    leeWeight ((p ^ (t - 1) : ZMod (p ^ t)) * (a.cast : ZMod (p ^ t))) =
      p ^ (t - 1) * leeWeight a := by
  have hm : p * p ^ (t - 1) = p ^ t := by rw [← pow_succ', Nat.sub_add_cancel ht]
  rw [mul_comm, ← Nat.cast_pow, ← mulCastHom_apply (h := hm)]
  exact leeWeight_mulCastHom hm a

private lemma leeWeight_sub_eq_or_add_aux {q : ℕ} [NeZero q] {a b : ZMod q}
    (ha : 2 * a.val ≤ q) (hb : 2 * b.val ≤ q) (hba : b.val ≤ a.val) :
    min (leeWeight (a - b)) (leeWeight (a + b)) = a.val - b.val ∧
      leeWeight a = a.val ∧ leeWeight b = b.val := by
  have ha_lt : a.val < q := a.val_lt
  have hwa : leeWeight a = a.val := by rw [leeWeight_def]; omega
  have hwb : leeWeight b = b.val := by rw [leeWeight_def]; omega
  have hsub_val : (a - b).val = a.val - b.val := by
    have hsub : a - b = ((a.val - b.val : ℕ) : ZMod q) := by
      rw [Nat.cast_sub hba, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hsub, ZMod.val_natCast_of_lt (by omega)]
  have hwsub : leeWeight (a - b) = a.val - b.val := by rw [leeWeight_def, hsub_val]; omega
  have hwadd_ge : a.val - b.val ≤ leeWeight (a + b) := by
    rw [leeWeight_def, ZMod.val_add]
    by_cases hsum : a.val + b.val < q
    · rw [Nat.mod_eq_of_lt hsum]; omega
    · rw [show a.val + b.val = q by omega, Nat.mod_self]; omega
  exact ⟨by rw [hwsub, min_eq_left hwadd_ge], hwa, hwb⟩

private lemma leeWeight_sub_eq_or_add_symm {q : ℕ} [NeZero q] {a b : ZMod q}
    (ha : 2 * a.val ≤ q) (hb : 2 * b.val ≤ q) :
    (min (leeWeight (a - b)) (leeWeight (a + b)) : ℤ) =
      |(leeWeight a : ℤ) - (leeWeight b : ℤ)| := by
  rcases le_total b.val a.val with hba | hab
  · obtain ⟨hmin, hwa, hwb⟩ := leeWeight_sub_eq_or_add_aux ha hb hba
    have hmin' : min (leeWeight (a - b) : ℤ) (leeWeight (a + b) : ℤ) =
        (a.val : ℤ) - (b.val : ℤ) := by
      have h1 : min (leeWeight (a - b) : ℤ) (leeWeight (a + b) : ℤ) =
          ((a.val - b.val : ℕ) : ℤ) := by
        exact_mod_cast hmin
      rwa [Nat.cast_sub hba] at h1
    rw [hmin', hwa, hwb]
    exact (abs_of_nonneg (sub_nonneg.mpr (Int.ofNat_le.mpr hba))).symm
  · obtain ⟨hmin, hwb, hwa⟩ := leeWeight_sub_eq_or_add_aux hb ha hab
    have hsw : min (leeWeight (a - b)) (leeWeight (a + b)) =
        min (leeWeight (b - a)) (leeWeight (b + a)) := by
      rw [← leeWeight_neg (a - b), neg_sub, add_comm]
    have hmin' : min (leeWeight (a - b) : ℤ) (leeWeight (a + b) : ℤ) =
        (b.val : ℤ) - (a.val : ℤ) := by
      have h1 : min (leeWeight (a - b) : ℤ) (leeWeight (a + b) : ℤ) =
          ((b.val - a.val : ℕ) : ℤ) := by
        exact_mod_cast hsw.trans hmin
      rwa [Nat.cast_sub hab] at h1
    rw [hmin', hwa, hwb, ← abs_neg, neg_sub]
    exact (abs_of_nonneg (sub_nonneg.mpr (Int.ofNat_le.mpr hab))).symm

/-- Exact distance/sum identity for element Lee weights: for any `a, b : ZMod q` (`q ≠ 0`),
`min (leeWeight (a - b)) (leeWeight (a + b)) = |(leeWeight a : ℤ) - (leeWeight b : ℤ)|`. -/
theorem leeWeight_sub_eq_or_add {q : ℕ} [NeZero q] (a b : ZMod q) :
    (min (leeWeight (a - b)) (leeWeight (a + b)) : ℤ) =
      |(leeWeight a : ℤ) - (leeWeight b : ℤ)| := by
  have hhalf (u : ZMod q) : 2 * u.val ≤ q ∨ 2 * (-u).val ≤ q := by
    by_cases hu : 2 * u.val ≤ q
    · exact Or.inl hu
    · right
      have hu0 : u ≠ 0 := by rintro rfl; simp at hu
      rw [ZMod.neg_val, ite_eq_right_iff.mpr (fun h ↦ absurd h hu0)]; omega
  rcases hhalf a with ha | ha <;> rcases hhalf b with hb | hb
  · exact leeWeight_sub_eq_or_add_symm ha hb
  · have h1 : min (leeWeight (a - b) : ℤ) (leeWeight (a + b) : ℤ) =
        min (leeWeight (a - (-b)) : ℤ) (leeWeight (a + (-b)) : ℤ) := by
      rw [sub_neg_eq_add, ← sub_eq_add_neg, min_comm]
    rw [h1, leeWeight_sub_eq_or_add_symm ha hb, leeWeight_neg]
  · have h1 : min (leeWeight (a - b) : ℤ) (leeWeight (a + b) : ℤ) =
        min (leeWeight ((-a) - b) : ℤ) (leeWeight ((-a) + b) : ℤ) := by
      rw [← leeWeight_neg ((-a) - b), ← leeWeight_neg ((-a) + b), min_comm]
      have hneg1 : -((-a) - b) = a + b := by ring
      have hneg2 : -((-a) + b) = a - b := by ring
      rw [hneg1, hneg2]
    rw [h1, leeWeight_sub_eq_or_add_symm ha hb, leeWeight_neg]
  · have h1 : min (leeWeight (a - b) : ℤ) (leeWeight (a + b) : ℤ) =
        min (leeWeight ((-a) - (-b)) : ℤ) (leeWeight ((-a) + (-b)) : ℤ) := by
      rw [← leeWeight_neg ((-a) - (-b)), ← leeWeight_neg ((-a) + (-b))]
      have hneg1 : -((-a) - (-b)) = a - b := by ring
      have hneg2 : -((-a) + (-b)) = a + b := by ring
      rw [hneg1, hneg2]
    rw [h1, leeWeight_sub_eq_or_add_symm ha hb, leeWeight_neg, leeWeight_neg]

/-- Element Lee weight is subadditive for `q ≠ 0`. -/
theorem leeWeight_add_le {q : ℕ} [NeZero q] (a b : ZMod q) :
    leeWeight (a + b) ≤ leeWeight a + leeWeight b := by
  have ha : a.val < q := a.val_lt
  have hb : b.val < q := b.val_lt
  rw [leeWeight_def, leeWeight_def, leeWeight_def, ZMod.val_add]
  by_cases h : a.val + b.val < q
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private lemma two_mul_sum_range (k : ℕ) : 2 * ∑ i ∈ Finset.range k, i = k * (k - 1) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.succ_sub_one]
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; ring

/-- Total element Lee weight identity: for every `q ≥ 1`,
`4 * ∑ a : ZMod q, leeWeight a = if Even q then q ^ 2 else q ^ 2 - 1`. -/
theorem sum_leeWeight_four_mul (q : ℕ) [NeZero q] :
    4 * ∑ a : ZMod q, leeWeight a = if Even q then q ^ 2 else q ^ 2 - 1 := by
  let e : Fin q ≃ ZMod q :=
    { toFun := fun i ↦ (i.val : ZMod q)
      invFun := fun a ↦ ⟨a.val, a.val_lt⟩
      left_inv := fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := fun a ↦ ZMod.natCast_zmod_val a }
  have hsum_range : ∑ a : ZMod q, leeWeight a = ∑ i ∈ Finset.range q, min i (q - i) := by
    rw [← Equiv.sum_comp e leeWeight]
    refine (Fin.sum_univ_eq_sum_range (fun i ↦ leeWeight (i : ZMod q)) q).trans ?_
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [leeWeight_def, ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)]
  have hsplit : ∑ i ∈ Finset.range q, min i (q - i) =
      (∑ i ∈ Finset.range (q / 2 + 1), i) + ∑ j ∈ Finset.range ((q + 1) / 2), j := by
    have hq_pos : 0 < q := NeZero.pos q
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : q / 2 + 1 ≤ q)]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ by rw [Finset.mem_range] at hi; omega
    · have h1 : ∑ i ∈ Finset.Ico (q / 2 + 1) q, min i (q - i) =
          ∑ i ∈ Finset.Ico (q / 2 + 1) q, (q - i) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [Finset.mem_Ico] at hi; omega
      have h2 : ∑ i ∈ Finset.Ico (q / 2 + 1) q, (q - i) =
          ∑ j ∈ Finset.Ico 1 ((q + 1) / 2), j := by
        refine Finset.sum_bij (fun i _ ↦ q - i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro i hi; rw [Finset.mem_Ico] at hi ⊢; omega
        · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Ico] at hi₁ hi₂; omega
        · intro j hj; rw [Finset.mem_Ico] at hj
          exact ⟨q - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      have h3 := Finset.sum_range_add_sum_Ico (fun j : ℕ ↦ j) (by omega : 1 ≤ (q + 1) / 2)
      rw [h1, h2, ← h3]; simp
  have h4 : 4 * ((∑ i ∈ Finset.range (q / 2 + 1), i) + ∑ j ∈ Finset.range ((q + 1) / 2), j) =
      2 * ((q / 2 + 1) * (q / 2)) + 2 * ((q + 1) / 2 * ((q + 1) / 2 - 1)) := by
    have hL := two_mul_sum_range (q / 2 + 1)
    have hR := two_mul_sum_range ((q + 1) / 2)
    rw [Nat.succ_sub_one] at hL; omega
  rw [hsum_range, hsplit, h4]
  by_cases hq : Even q
  · obtain ⟨m, hm⟩ := hq
    have hm2 : q = 2 * m := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨m, hm⟩ h), hm2]
    rw [show 2 * m / 2 = m by omega, show (2 * m + 1) / 2 = m by omega]
    rcases m with _ | m
    · rw [mul_zero] at hm2; exact absurd hm2 (NeZero.ne q)
    · simp only [Nat.add_sub_cancel]; ring
  · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hq
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq), hm]
    rw [show (2 * m + 1) / 2 = m by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
      Nat.succ_sub_one]
    have hsq : (2 * m + 1) ^ 2 - 1 = 4 * m * (m + 1) :=
      Nat.sub_eq_of_eq_add (by ring)
    rw [hsq]; ring

/-- The average nonzero Lee weight `μ_q` of `ZMod q` (defined as `0` for `q < 2`). -/
def avgNonzeroLeeWeight (q : ℕ) : ℚ :=
  if 2 ≤ q then
    (if Even q then (q : ℚ) ^ 2 / (4 * ((q : ℚ) - 1)) else ((q : ℚ) + 1) / 4)
  else 0

/-- Definitional formula for `ZMod.avgNonzeroLeeWeight`. -/
theorem avgNonzeroLeeWeight_def (q : ℕ) :
    avgNonzeroLeeWeight q =
      if 2 ≤ q then
        (if Even q then (q : ℚ) ^ 2 / (4 * ((q : ℚ) - 1)) else ((q : ℚ) + 1) / 4)
      else 0 := rfl

/-- Closed-form expression for `ZMod.avgNonzeroLeeWeight q` when `2 ≤ q` and `q` is even. -/
theorem avgNonzeroLeeWeight_even {q : ℕ} (hq : 2 ≤ q) (heven : Even q) :
    avgNonzeroLeeWeight q = (q : ℚ) ^ 2 / (4 * ((q : ℚ) - 1)) := by
  simp [avgNonzeroLeeWeight_def, hq, heven]

/-- Closed-form expression for `ZMod.avgNonzeroLeeWeight q` when `2 ≤ q` and `q` is odd. -/
theorem avgNonzeroLeeWeight_odd {q : ℕ} (hq : 2 ≤ q) (hodd : Odd q) :
    avgNonzeroLeeWeight q = ((q : ℚ) + 1) / 4 := by
  simp [avgNonzeroLeeWeight_def, hq, Nat.not_even_iff_odd.mpr hodd]

/-- Total Lee weight over `ZMod q` equals `(q - 1) * avgNonzeroLeeWeight q` in `ℚ`. -/
theorem sum_leeWeight_eq_sub_one_mul_avgNonzeroLeeWeight (q : ℕ) [NeZero q] :
    ∑ a : ZMod q, (leeWeight a : ℚ) = ((q : ℚ) - 1) * avgNonzeroLeeWeight q := by
  rcases Nat.lt_or_ge q 2 with hq1 | hq2
  · have hq_eq : q = 1 := by have := NeZero.pos q; omega
    subst hq_eq
    rw [Fintype.sum_eq_single (0 : ZMod 1) (fun a ha ↦ absurd (Subsingleton.elim a 0) ha)]
    simp [avgNonzeroLeeWeight_def]
  · have hq1_ne : (q : ℚ) - 1 ≠ 0 := by
      have : (2 : ℚ) ≤ q := by exact_mod_cast hq2
      linarith
    have h4 := congrArg (Nat.cast (R := ℚ)) (sum_leeWeight_four_mul q)
    push_cast at h4
    by_cases hev : Even q
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev h)] at h4
      rw [avgNonzeroLeeWeight_even hq2 hev]
      field_simp [hq1_ne] at h4 ⊢; linarith
    · have hodd : Odd q := Nat.not_even_iff_odd.mp hev
      have hge1 : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q (by omega)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hev), Nat.cast_sub hge1] at h4
      push_cast at h4
      rw [avgNonzeroLeeWeight_odd hq2 hodd]; linarith

/-- For `2 ≤ q`, `avgNonzeroLeeWeight q` equals the mean of `leeWeight a` over `a ≠ 0`. -/
theorem avgNonzeroLeeWeight_eq_sum_div {q : ℕ} [NeZero q] (hq : 2 ≤ q) :
    avgNonzeroLeeWeight q =
      (∑ a ∈ Finset.univ.erase (0 : ZMod q), (leeWeight a : ℚ)) / ((q : ℚ) - 1) := by
  have hq1_ne : (q : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ q := by exact_mod_cast hq
    linarith
  have hsum : ∑ a ∈ Finset.univ.erase (0 : ZMod q), (leeWeight a : ℚ) =
      ∑ a : ZMod q, (leeWeight a : ℚ) := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), leeWeight_zero, Nat.cast_zero, sub_zero]
  rw [hsum, sum_leeWeight_eq_sub_one_mul_avgNonzeroLeeWeight q, mul_div_cancel_left₀ _ hq1_ne]

/-- For `2 ≤ q`, the average nonzero Lee weight is at least `1`. -/
theorem one_le_avgNonzeroLeeWeight {q : ℕ} (hq : 2 ≤ q) : 1 ≤ avgNonzeroLeeWeight q := by
  have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast hq
  by_cases hev : Even q
  · rw [avgNonzeroLeeWeight_even hq hev, le_div_iff₀ (by linarith)]; nlinarith
  · have hq3 : (3 : ℚ) ≤ q := by
      have : 3 ≤ q := by rcases Nat.not_even_iff_odd.mp hev with ⟨m, rfl⟩; omega
      exact_mod_cast this
    rw [avgNonzeroLeeWeight_odd hq (Nat.not_even_iff_odd.mp hev)]; linarith

/-- For `2 ≤ q`, the average nonzero Lee weight is strictly positive. -/
theorem avgNonzeroLeeWeight_pos {q : ℕ} (hq : 2 ≤ q) : 0 < avgNonzeroLeeWeight q :=
  lt_of_lt_of_le zero_lt_one (one_le_avgNonzeroLeeWeight hq)

/-- The average nonzero Lee weight never exceeds the maximum element Lee weight `⌊q / 2⌋`. -/
theorem avgNonzeroLeeWeight_le_maxElemLeeWeight (q : ℕ) :
    avgNonzeroLeeWeight q ≤ (maxElemLeeWeight q : ℚ) := by
  rw [maxElemLeeWeight_def]
  rcases Nat.lt_or_ge q 2 with hq1 | hq2
  · rw [avgNonzeroLeeWeight_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]; positivity
  · by_cases hev : Even q
    · have ⟨m, hm⟩ := hev
      have hm_q : (1 : ℚ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      have hq_eq : q = 2 * m := by omega
      rw [avgNonzeroLeeWeight_even hq2 hev, hq_eq, Nat.mul_div_right _ (by omega)]
      push_cast; rw [div_le_iff₀ (by linarith)]; nlinarith
    · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hev
      have hm_q : (1 : ℚ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      rw [avgNonzeroLeeWeight_odd hq2 ⟨m, hm⟩, hm, show (2 * m + 1) / 2 = m by omega]
      push_cast; linarith

/-- Concrete evaluation: `avgNonzeroLeeWeight 2 = 1`. -/
@[simp]
theorem avgNonzeroLeeWeight_two : avgNonzeroLeeWeight 2 = 1 := by
  rw [avgNonzeroLeeWeight_even (by decide) (by decide)]; norm_num

/-- Concrete evaluation: `avgNonzeroLeeWeight 3 = 1`. -/
@[simp]
theorem avgNonzeroLeeWeight_three : avgNonzeroLeeWeight 3 = 1 := by
  rw [avgNonzeroLeeWeight_odd (by decide) (by decide)]; norm_num

/-- Concrete evaluation: `avgNonzeroLeeWeight 4 = 4 / 3`. -/
@[simp]
theorem avgNonzeroLeeWeight_four : avgNonzeroLeeWeight 4 = 4 / 3 := by
  rw [avgNonzeroLeeWeight_even (by decide) (by decide)]; norm_num

/-- Concrete evaluation: `avgNonzeroLeeWeight 5 = 3 / 2`. -/
@[simp]
theorem avgNonzeroLeeWeight_five : avgNonzeroLeeWeight 5 = 3 / 2 := by
  rw [avgNonzeroLeeWeight_odd (by decide) (by decide)]; norm_num

end ZMod

/-! ### 2. Word Lee weight and Lee distance -/

namespace InformationTheory.Coding

open TauCeti

section LeeNormDist

variable {q : ℕ} {ι : Type*} [Fintype ι]

/-- The Lee weight of a word `x : ι → ZMod q` is the sum of the Lee weights of its coordinates. -/
def leeNorm (x : ι → ZMod q) : ℕ := ∑ i, ZMod.leeWeight (x i)

/-- Definitional formula for `InformationTheory.Coding.leeNorm`. -/
theorem leeNorm_def (x : ι → ZMod q) : leeNorm x = ∑ i, ZMod.leeWeight (x i) := rfl

/-- The Lee distance between two words `x, y : ι → ZMod q` is `leeNorm (x - y)`. -/
def leeDist (x y : ι → ZMod q) : ℕ := leeNorm (x - y)

/-- Definitional formula for `InformationTheory.Coding.leeDist`. -/
theorem leeDist_def (x y : ι → ZMod q) : leeDist x y = leeNorm (x - y) := rfl

/-- The zero word has Lee weight zero. -/
@[simp]
theorem leeNorm_zero : leeNorm (0 : ι → ZMod q) = 0 := by simp [leeNorm_def]

/-- Lee distance from `x` to `0` is `leeNorm x`. -/
@[simp]
theorem leeDist_zero_right (x : ι → ZMod q) : leeDist x 0 = leeNorm x := by
  rw [leeDist_def, sub_zero]

/-- Lee distance from a word to itself is zero. -/
@[simp]
theorem leeDist_self (x : ι → ZMod q) : leeDist x x = 0 := by
  rw [leeDist_def, sub_self, leeNorm_zero]

section NeZero

variable [NeZero q]

/-- Coordinatewise negation preserves word Lee weight. -/
@[simp]
theorem leeNorm_neg (x : ι → ZMod q) : leeNorm (-x) = leeNorm x := by simp [leeNorm_def]

/-- Lee distance from `0` to `x` is `leeNorm x`. -/
@[simp]
theorem leeDist_zero_left (x : ι → ZMod q) : leeDist 0 x = leeNorm x := by
  rw [leeDist_def, zero_sub, leeNorm_neg]

/-- A word has Lee weight zero if and only if it is the zero word. -/
@[simp]
theorem leeNorm_eq_zero_iff {x : ι → ZMod q} : leeNorm x = 0 ↔ x = 0 := by
  simp [leeNorm_def, Finset.sum_eq_zero_iff, funext_iff]

/-- A word has positive Lee weight if and only if it is nonzero. -/
@[simp]
theorem leeNorm_pos_iff {x : ι → ZMod q} : 0 < leeNorm x ↔ x ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, leeNorm_eq_zero_iff]

/-- Word Lee weight is subadditive. -/
theorem leeNorm_add_le (x y : ι → ZMod q) : leeNorm (x + y) ≤ leeNorm x + leeNorm y := by
  simp only [leeNorm_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ ZMod.leeWeight_add_le (x i) (y i)

/-- Lee distance is symmetric. -/
theorem leeDist_comm (x y : ι → ZMod q) : leeDist x y = leeDist y x := by
  rw [leeDist_def, leeDist_def, ← leeNorm_neg, neg_sub]

/-- Two words have Lee distance zero if and only if they are equal. -/
@[simp]
theorem leeDist_eq_zero_iff {x y : ι → ZMod q} : leeDist x y = 0 ↔ x = y := by
  rw [leeDist_def, leeNorm_eq_zero_iff, sub_eq_zero]

/-- Two words have positive Lee distance if and only if they are distinct. -/
@[simp]
theorem leeDist_pos_iff {x y : ι → ZMod q} : 0 < leeDist x y ↔ x ≠ y := by
  rw [leeDist_def, leeNorm_pos_iff, sub_ne_zero]

/-- Triangle inequality for the Lee distance on `ι → ZMod q`. -/
theorem leeDist_triangle (x y z : ι → ZMod q) :
    leeDist x z ≤ leeDist x y + leeDist y z := by
  simpa only [leeDist_def, sub_add_sub_cancel] using leeNorm_add_le (x - y) (y - z)

/-- The Hamming weight of a word is at most its Lee weight. -/
theorem hammingNorm_le_leeNorm (x : ι → ZMod q) : hammingNorm x ≤ leeNorm x := by
  rw [hammingNorm, leeNorm_def, Finset.card_filter]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : x i = 0
  · simp [hi]
  · simp [hi, Nat.succ_le_iff.mpr (ZMod.leeWeight_pos_iff.mpr hi)]

/-- The Hamming distance between two words is at most their Lee distance. -/
theorem hammingDist_le_leeDist (x y : ι → ZMod q) : hammingDist x y ≤ leeDist x y := by
  rw [hammingDist_eq_hammingNorm_sub, leeDist_def]
  exact hammingNorm_le_leeNorm (x - y)

end NeZero

/-- The Lee weight of a word is at most `maxElemLeeWeight q * hammingNorm x`. -/
theorem leeNorm_le_maxElemLeeWeight_mul_hammingNorm (x : ι → ZMod q) :
    leeNorm x ≤ ZMod.maxElemLeeWeight q * hammingNorm x := by
  rw [leeNorm_def, hammingNorm, Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : x i = 0
  · simp [hi]
  · simpa [hi] using ZMod.leeWeight_le_maxElemLeeWeight (x i)

/-- The Lee distance between two words is at most `maxElemLeeWeight q * hammingDist x y`. -/
theorem leeDist_le_maxElemLeeWeight_mul_hammingDist (x y : ι → ZMod q) :
    leeDist x y ≤ ZMod.maxElemLeeWeight q * hammingDist x y := by
  rw [hammingDist_eq_hammingNorm_sub, leeDist_def]
  exact leeNorm_le_maxElemLeeWeight_mul_hammingNorm (x - y)

/-- Word Lee weight is bounded by `Fintype.card ι * ZMod.maxElemLeeWeight q`. -/
theorem leeNorm_le_card_mul_maxElemLeeWeight (x : ι → ZMod q) :
    leeNorm x ≤ Fintype.card ι * ZMod.maxElemLeeWeight q := by
  rw [mul_comm]
  exact (leeNorm_le_maxElemLeeWeight_mul_hammingNorm x).trans
    (Nat.mul_le_mul_left _ hammingNorm_le_card_fintype)

/-- Lee distance is bounded by `Fintype.card ι * ZMod.maxElemLeeWeight q`. -/
theorem leeDist_le_card_mul_maxElemLeeWeight (x y : ι → ZMod q) :
    leeDist x y ≤ Fintype.card ι * ZMod.maxElemLeeWeight q :=
  leeNorm_le_card_mul_maxElemLeeWeight (x - y)

/-- For `q ∈ {2, 3}`, word Lee weight coincides identically with Hamming weight. -/
theorem leeNorm_eq_hammingNorm_of_le_three (hq : q = 2 ∨ q = 3) (x : ι → ZMod q) :
    leeNorm x = hammingNorm x := by
  rw [leeNorm_def, hammingNorm, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ZMod.leeWeight_eq_ite_of_le_three hq]
  split_ifs <;> simp_all

/-- For `q ∈ {2, 3}`, Lee distance coincides identically with Hamming distance. -/
theorem leeDist_eq_hammingDist_of_le_three (hq : q = 2 ∨ q = 3) (x y : ι → ZMod q) :
    leeDist x y = hammingDist x y := by
  rw [leeDist_def, leeNorm_eq_hammingNorm_of_le_three hq, hammingDist_eq_hammingNorm_sub]

/-- Combining two words on a disjoint union sums their Lee weights. -/
@[simp]
theorem leeNorm_sumElim {κ : Type*} [Fintype κ] (x : ι → ZMod q) (y : κ → ZMod q) :
    leeNorm (Sum.elim x y) = leeNorm x + leeNorm y := by
  simp only [leeNorm_def, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- Combining two pairs of words on a disjoint union sums their Lee distances. -/
@[simp]
theorem leeDist_sumElim {κ : Type*} [Fintype κ] (x x' : ι → ZMod q) (y y' : κ → ZMod q) :
    leeDist (Sum.elim x y) (Sum.elim x' y') = leeDist x x' + leeDist y y' := by
  have hsub : Sum.elim x y - Sum.elim x' y' = Sum.elim (x - x') (y - y') := by
    ext i; cases i <;> rfl
  rw [leeDist_def, hsub, leeNorm_sumElim, leeDist_def, leeDist_def]

end LeeNormDist

end InformationTheory.Coding

namespace Equiv

/-- Relabeling coordinates along an equivalence preserves word Lee weight. -/
theorem leeNorm_comp {q : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ ≃ ι)
    (x : ι → ZMod q) :
    InformationTheory.Coding.leeNorm (x ∘ e) = InformationTheory.Coding.leeNorm x := by
  simp only [InformationTheory.Coding.leeNorm_def, Function.comp_apply]
  exact Equiv.sum_comp e fun i ↦ ZMod.leeWeight (x i)

/-- Relabeling coordinates along an equivalence preserves Lee distance. -/
theorem leeDist_comp {q : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ ≃ ι)
    (x y : ι → ZMod q) :
    InformationTheory.Coding.leeDist (x ∘ e) (y ∘ e) =
      InformationTheory.Coding.leeDist x y :=
  leeNorm_comp e (x - y)

end Equiv

namespace InformationTheory.Coding

open TauCeti

/-- Relabeling a word along an equivalence via `LinearMap.funLeft` preserves Lee weight. -/
@[simp]
theorem leeNorm_funLeft {q : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ ≃ ι)
    (x : ι → ZMod q) :
    leeNorm (LinearMap.funLeft (ZMod q) (ZMod q) e x) = leeNorm x :=
  Equiv.leeNorm_comp e x

/-- Relabeling two words along an equivalence via `LinearMap.funLeft` preserves Lee distance. -/
@[simp]
theorem leeDist_funLeft {q : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ ≃ ι)
    (x y : ι → ZMod q) :
    leeDist (LinearMap.funLeft (ZMod q) (ZMod q) e x)
      (LinearMap.funLeft (ZMod q) (ZMod q) e y) = leeDist x y :=
  Equiv.leeDist_comp e x y

/-- Every signed coordinate permutation preserves word Lee weight for `q ≠ 0`. -/
@[simp]
theorem leeNorm_signedEquiv {q : ℕ} [NeZero q] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι → ℤˣ) (e : ι ≃ κ) (x : ι → ZMod q) :
    leeNorm (signedEquiv u e x) = leeNorm x := by
  simp only [leeNorm_def, signedEquiv_apply]
  have hcoord (j : κ) :
      ZMod.leeWeight ((u (e.symm j) : ZMod q) * x (e.symm j)) = ZMod.leeWeight (x (e.symm j)) := by
    rcases Int.units_eq_one_or (u (e.symm j)) with hu | hu <;> simp [hu]
  simp_rw [hcoord]
  exact Equiv.sum_comp e.symm fun i ↦ ZMod.leeWeight (x i)

/-- Every signed coordinate permutation preserves Lee distance for `q ≠ 0`. -/
@[simp]
theorem leeDist_signedEquiv {q : ℕ} [NeZero q] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι → ℤˣ) (e : ι ≃ κ) (x y : ι → ZMod q) :
    leeDist (signedEquiv u e x) (signedEquiv u e y) = leeDist x y := by
  rw [leeDist_def, ← map_sub, leeNorm_signedEquiv, leeDist_def]

/-- Coordinatewise `ZMod.mulCastHom` scales word Lee weight by `k`. -/
theorem leeNorm_mulCastHom {m k n : ℕ} (h : m * k = n) {ι : Type*} [Fintype ι]
    (x : ι → ZMod m) :
    leeNorm (fun i ↦ ZMod.mulCastHom k h (x i)) = k * leeNorm x := by
  simp only [leeNorm_def, ZMod.leeWeight_mulCastHom, Finset.mul_sum]

/-- For `1 ≤ t`, scaling the cast of a word `x : ι → ZMod p` by `p ^ (t - 1)` in `ZMod (p ^ t)`
multiplies its Lee weight by `p ^ (t - 1)`. -/
theorem leeNorm_smul_primePow {p t : ℕ} (ht : 1 ≤ t) {ι : Type*} [Fintype ι]
    (x : ι → ZMod p) :
    leeNorm ((p ^ (t - 1) : ZMod (p ^ t)) • (fun i ↦ ((x i).cast : ZMod (p ^ t)))) =
      p ^ (t - 1) * leeNorm x := by
  simp only [leeNorm_def, Pi.smul_apply, smul_eq_mul, ZMod.leeWeight_mul_primePow ht,
    Finset.mul_sum]

end InformationTheory.Coding

/-! ### 3. Minimum Lee distance of codes -/

namespace Set

section LeeMinDist

open InformationTheory.Coding

variable {q : ℕ} {ι : Type*} [Fintype ι]

/-- The minimum Lee distance between distinct words of `E`, or zero if `E` has at most one word. -/
noncomputable def leeMinDist (E : Set (ι → ZMod q)) : ℕ :=
  sInf {d | ∃ x ∈ E, ∃ y ∈ E, x ≠ y ∧ leeDist x y = d}

/-- Definitional formula for `Set.leeMinDist`. -/
theorem leeMinDist_def (E : Set (ι → ZMod q)) :
    leeMinDist E = sInf {d | ∃ x ∈ E, ∃ y ∈ E, x ≠ y ∧ leeDist x y = d} := rfl

variable {E F : Set (ι → ZMod q)}

/-- A set of words with at most one element has minimum Lee distance zero. -/
theorem leeMinDist_eq_zero_of_subsingleton (hE : E.Subsingleton) : leeMinDist E = 0 :=
  Nat.sInf_eq_zero.2 <| .inr <| eq_empty_of_forall_notMem
    fun _ ⟨_, hx, _, hy, hxy, _⟩ ↦ hxy (hE hx hy)

@[simp]
theorem leeMinDist_empty : leeMinDist (∅ : Set (ι → ZMod q)) = 0 :=
  leeMinDist_eq_zero_of_subsingleton Set.subsingleton_empty

@[simp]
theorem leeMinDist_singleton (x : ι → ZMod q) : leeMinDist ({x} : Set (ι → ZMod q)) = 0 :=
  leeMinDist_eq_zero_of_subsingleton Set.subsingleton_singleton

/-- The minimum Lee distance is bounded above by the Lee distance between any two distinct words. -/
theorem leeMinDist_le {x y : ι → ZMod q} (hx : x ∈ E) (hy : y ∈ E) (hxy : x ≠ y) :
    leeMinDist E ≤ leeDist x y := by
  rw [leeMinDist_def]; exact Nat.sInf_le ⟨x, hx, y, hy, hxy, rfl⟩

/-- Every code with two distinct words attains its minimum Lee distance. -/
theorem exists_leeDist_eq_leeMinDist (hE : E.Nontrivial) :
    ∃ x ∈ E, ∃ y ∈ E, x ≠ y ∧ leeDist x y = leeMinDist E := by
  rw [leeMinDist_def]
  obtain ⟨x, hx, y, hy, hxy⟩ := hE
  exact Nat.sInf_mem (s := {d | ∃ x ∈ E, ∃ y ∈ E, x ≠ y ∧ leeDist x y = d})
    ⟨_, x, hx, y, hy, hxy, rfl⟩

/-- Lower bounds on minimum Lee distance are equivalent to lower bounds on all distinct pairs. -/
theorem le_leeMinDist_iff (hE : E.Nontrivial) {d : ℕ} :
    d ≤ leeMinDist E ↔ ∀ x ∈ E, ∀ y ∈ E, x ≠ y → d ≤ leeDist x y := by
  refine ⟨fun hd x hx y hy hxy ↦ hd.trans (leeMinDist_le hx hy hxy), fun hd ↦ ?_⟩
  obtain ⟨x, hx, y, hy, hxy, hdist⟩ := exists_leeDist_eq_leeMinDist hE
  exact hdist ▸ hd x hx y hy hxy

/-- For `q ≠ 0`, minimum Lee distance is positive iff the code contains two distinct words. -/
@[simp]
theorem leeMinDist_pos_iff [NeZero q] : 0 < leeMinDist E ↔ E.Nontrivial :=
  ⟨fun h ↦ not_subsingleton_iff.1 fun hE ↦ h.ne' (leeMinDist_eq_zero_of_subsingleton hE),
    fun hE ↦ (le_leeMinDist_iff hE).2 fun _ _ _ _ hxy ↦ leeDist_pos_iff.2 hxy⟩

/-- For `q ≠ 0`, minimum Lee distance is zero iff the code contains at most one word. -/
@[simp]
theorem leeMinDist_eq_zero_iff [NeZero q] : leeMinDist E = 0 ↔ E.Subsingleton := by
  simpa only [Nat.pos_iff_ne_zero, not_not, Set.not_nontrivial_iff] using
    (not_congr (leeMinDist_pos_iff (E := E)))

/-- The minimum Lee distance never exceeds `Fintype.card ι * ZMod.maxElemLeeWeight q`. -/
theorem leeMinDist_le_card_mul_maxElemLeeWeight :
    leeMinDist E ≤ Fintype.card ι * ZMod.maxElemLeeWeight q := by
  rcases E.subsingleton_or_nontrivial with hE | ⟨x, hx, y, hy, hxy⟩
  · exact (leeMinDist_eq_zero_of_subsingleton hE).trans_le (Nat.zero_le _)
  · exact (leeMinDist_le hx hy hxy).trans (leeDist_le_card_mul_maxElemLeeWeight x y)

/-- Inclusion reverses minimum Lee distance when the smaller code has two distinct words. -/
theorem leeMinDist_le_of_subset (hE : E.Nontrivial) (hEF : E ⊆ F) :
    leeMinDist F ≤ leeMinDist E := by
  obtain ⟨x, hx, y, hy, hxy, hdist⟩ := exists_leeDist_eq_leeMinDist hE
  exact hdist ▸ leeMinDist_le (hEF hx) (hEF hy) hxy

/-- A map preserving Lee distances between distinct words of `E` preserves minimum Lee distance. -/
theorem leeMinDist_image [NeZero q] {q' : ℕ} {κ : Type*} [Fintype κ]
    (f : (ι → ZMod q) → (κ → ZMod q'))
    (hf : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → leeDist (f x) (f y) = leeDist x y) :
    leeMinDist (f '' E) = leeMinDist E := by
  simp only [leeMinDist_def]
  congr 1; ext d; constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy, hd⟩
    have hne : x ≠ y := fun h ↦ hxy (congrArg f h)
    exact ⟨x, hx, y, hy, hne, (hf x hx y hy hne).symm.trans hd⟩
  · rintro ⟨x, hx, y, hy, hxy, hd⟩
    refine ⟨f x, mem_image_of_mem f hx, f y, mem_image_of_mem f hy, fun heq ↦ hxy ?_,
      (hf x hx y hy hxy).trans hd⟩
    rw [← leeDist_eq_zero_iff, ← hf x hx y hy hxy, heq, leeDist_self]

/-- In a code containing `0`, the Lee weight of any nonzero codeword bounds `leeMinDist`. -/
theorem leeMinDist_le_leeNorm {x : ι → ZMod q} (h0 : 0 ∈ E) (hx : x ∈ E) (hx0 : x ≠ 0) :
    leeMinDist E ≤ leeNorm x := by
  simpa only [leeDist_zero_right] using leeMinDist_le hx h0 hx0

section Additive

variable {G : AddSubgroup (ι → ZMod q)}

/-- For an additive code, minimum Lee distance is the least Lee weight of a nonzero codeword. -/
theorem leeMinDist_eq_sInf_leeNorm :
    leeMinDist (G : Set (ι → ZMod q)) = sInf {d | ∃ x ∈ G, x ≠ 0 ∧ leeNorm x = d} := by
  rw [leeMinDist_def]
  congr 1; ext d; constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨x - y, G.sub_mem hx hy, sub_ne_zero.mpr hxy, (leeDist_def x y).symm⟩
  · rintro ⟨x, hx, hx0, rfl⟩
    exact ⟨x, hx, 0, G.zero_mem, hx0, leeDist_zero_right x⟩

/-- Every nonzero additive code attains its minimum Lee distance at a nonzero codeword. -/
theorem exists_leeNorm_eq_leeMinDist (hG : G ≠ ⊥) :
    ∃ x ∈ G, x ≠ 0 ∧ leeNorm x = leeMinDist (G : Set (ι → ZMod q)) := by
  rw [leeMinDist_eq_sInf_leeNorm]
  obtain ⟨x, hx, hx0⟩ := G.bot_or_exists_ne_zero.resolve_left hG
  exact Nat.sInf_mem (s := {d | ∃ x ∈ G, x ≠ 0 ∧ leeNorm x = d}) ⟨_, x, hx, hx0, rfl⟩

/-- Lower bounds on nonzero codeword Lee weights characterize `leeMinDist` of a nonzero additive
code. -/
theorem le_leeMinDist_iff_leeNorm (hG : G ≠ ⊥) {d : ℕ} :
    d ≤ leeMinDist (G : Set (ι → ZMod q)) ↔ ∀ x ∈ G, x ≠ 0 → d ≤ leeNorm x := by
  refine ⟨fun hd x hx hx0 ↦ hd.trans (leeMinDist_le_leeNorm G.zero_mem hx hx0), fun hd ↦ ?_⟩
  obtain ⟨x, hx, hx0, hdist⟩ := exists_leeNorm_eq_leeMinDist hG
  exact hdist ▸ hd x hx hx0

end Additive

/-- For `q ≠ 0`, minimum Hamming distance is at most minimum Lee distance. -/
theorem hammingMinDist_le_leeMinDist [NeZero q] : hammingMinDist E ≤ leeMinDist E := by
  rcases E.subsingleton_or_nontrivial with hE | hE
  · simp [hammingMinDist_eq_zero_of_subsingleton hE]
  · obtain ⟨x, hx, y, hy, hxy, hdist⟩ := exists_leeDist_eq_leeMinDist hE
    exact hdist ▸ (hammingMinDist_le hx hy hxy).trans (hammingDist_le_leeDist x y)

/-- Minimum Lee distance is at most `maxElemLeeWeight q * hammingMinDist E`. -/
theorem leeMinDist_le_maxElemLeeWeight_mul_hammingMinDist :
    leeMinDist E ≤ ZMod.maxElemLeeWeight q * hammingMinDist E := by
  rcases E.subsingleton_or_nontrivial with hE | hE
  · simp [leeMinDist_eq_zero_of_subsingleton hE]
  · obtain ⟨x, hx, y, hy, hxy, hdist⟩ := exists_hammingDist_eq_hammingMinDist hE
    exact hdist ▸ (leeMinDist_le hx hy hxy).trans
      (leeDist_le_maxElemLeeWeight_mul_hammingDist x y)

/-- For `q ∈ {2, 3}`, minimum Lee distance equals minimum Hamming distance. -/
theorem leeMinDist_eq_hammingMinDist_of_le_three (hq : q = 2 ∨ q = 3) :
    leeMinDist E = hammingMinDist E := by
  simp only [leeMinDist_def, hammingMinDist_def, leeDist_eq_hammingDist_of_le_three hq]

end LeeMinDist

end Set

namespace InformationTheory.Coding

open TauCeti

private lemma leeMinDist_image_of_injective {q q' : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {E : Set (ι → ZMod q)} (f : (ι → ZMod q) → (κ → ZMod q')) (hinj : Function.Injective f)
    (hf : ∀ x y, leeDist (f x) (f y) = leeDist x y) :
    Set.leeMinDist (f '' E) = Set.leeMinDist E := by
  simp only [Set.leeMinDist_def]
  congr 1; ext d; constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy, hd⟩
    exact ⟨x, hx, y, hy, fun h ↦ hxy (congrArg f h), (hf x y).symm.trans hd⟩
  · rintro ⟨x, hx, y, hy, hxy, hd⟩
    exact ⟨f x, Set.mem_image_of_mem f hx, f y, Set.mem_image_of_mem f hy, hinj.ne hxy,
      (hf x y).trans hd⟩

/-- Coordinate relabeling preserves minimum Lee distance of additive codes. -/
@[simp↓]
theorem leeMinDist_reindex_additiveCode {q : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : AdditiveCode (ZMod q) ι) (e : κ ≃ ι) :
    Set.leeMinDist (AdditiveCode.reindex C e : Set (κ → ZMod q)) =
      Set.leeMinDist (C : Set (ι → ZMod q)) := by
  rw [AdditiveCode.coe_reindex]
  refine leeMinDist_image_of_injective (· ∘ e) (fun x y h ↦ funext fun i ↦ ?_)
    (fun x y ↦ Equiv.leeDist_comp e x y)
  simpa using congrFun h (e.symm i)

/-- Permutation-equivalent additive codes have the same minimum Lee distance. -/
theorem leeMinDist_eq_of_isPermutationEquivalent_additiveCode {q : ℕ} {ι κ : Type*} [Fintype ι]
    [Fintype κ] {C : AdditiveCode (ZMod q) ι} {D : AdditiveCode (ZMod q) κ}
    (h : AdditiveCode.IsPermutationEquivalent C D) :
    Set.leeMinDist (C : Set (ι → ZMod q)) = Set.leeMinDist (D : Set (κ → ZMod q)) := by
  obtain ⟨e, rfl⟩ := AdditiveCode.isPermutationEquivalent_iff.mp h
  exact (leeMinDist_reindex_additiveCode C e).symm

/-- Coordinate relabeling preserves minimum Lee distance of `ZMod q`-linear codes. -/
@[simp↓]
theorem leeMinDist_reindex_linearCode {q : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : LinearCode (ZMod q) ι) (e : κ ≃ ι) :
    Set.leeMinDist
        ((C.map (LinearEquiv.funCongrLeft (ZMod q) (ZMod q) e).toLinearMap :
            LinearCode (ZMod q) κ) : Set (κ → ZMod q)) =
      Set.leeMinDist (C : Set (ι → ZMod q)) := by
  rw [← Submodule.coe_toAddSubgroup
      (C.map (LinearEquiv.funCongrLeft (ZMod q) (ZMod q) e).toLinearMap),
    ← AdditiveCode.reindex_toAddSubgroup_eq_map, leeMinDist_reindex_additiveCode,
    Submodule.coe_toAddSubgroup]

/-- Permutation-equivalent `ZMod q`-linear codes have the same minimum Lee distance. -/
theorem leeMinDist_eq_of_isPermutationEquivalent {q : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : LinearCode (ZMod q) ι} {D : LinearCode (ZMod q) κ}
    (h : IsPermutationEquivalent C D) :
    Set.leeMinDist (C : Set (ι → ZMod q)) = Set.leeMinDist (D : Set (κ → ZMod q)) := by
  obtain ⟨e, rfl⟩ := isPermutationEquivalent_iff.mp h
  exact (leeMinDist_reindex_linearCode C e.symm).symm

/-- Signed coordinate permutations preserve minimum Lee distance for `q ≠ 0`. -/
theorem leeMinDist_signedEquiv {q : ℕ} [NeZero q] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι → ℤˣ) (e : ι ≃ κ) (C : LinearCode (ZMod q) ι) :
    Set.leeMinDist
        ((C.map (signedEquiv (R := ZMod q) u e : (ι → ZMod q) →ₗ[ZMod q] (κ → ZMod q)) :
            LinearCode (ZMod q) κ) : Set (κ → ZMod q)) =
      Set.leeMinDist (C : Set (ι → ZMod q)) := by
  rw [Submodule.map_coe]
  exact Set.leeMinDist_image _ fun x _ y _ _ ↦ leeDist_signedEquiv u e x y

end InformationTheory.Coding

/-! ### 4. The MLDR optimal parameter and MLDR codes -/

namespace InformationTheory.Coding

open TauCeti

/-- The MLDR optimal parameter `Φ(n, K, p^t)`: the maximum minimum Lee distance among all
`ZMod (p ^ t)`-linear codes of length `n` and `p`-rank `K`. -/
noncomputable def mldrMaxLeeMinDist (n K p t : ℕ) : ℕ :=
  sSup {d | ∃ C : LinearCode (ZMod (p ^ t)) (Fin n),
    AddCommGroup.pRank C p = K ∧ Set.leeMinDist (C : Set (Fin n → ZMod (p ^ t))) = d}

/-- Definitional formula for `InformationTheory.Coding.mldrMaxLeeMinDist`. -/
theorem mldrMaxLeeMinDist_def (n K p t : ℕ) :
    mldrMaxLeeMinDist n K p t =
      sSup {d | ∃ C : LinearCode (ZMod (p ^ t)) (Fin n),
        AddCommGroup.pRank C p = K ∧ Set.leeMinDist (C : Set (Fin n → ZMod (p ^ t))) = d} := rfl

/-- The set of minimum Lee distances of rank-`K` linear codes in `Fin n → ZMod (p ^ t)` is
bounded above. -/
theorem bddAbove_leeMinDist_of_pRank (n K p t : ℕ) :
    BddAbove {d | ∃ C : LinearCode (ZMod (p ^ t)) (Fin n),
      AddCommGroup.pRank C p = K ∧ Set.leeMinDist (C : Set (Fin n → ZMod (p ^ t))) = d} := by
  refine ⟨n * ZMod.maxElemLeeWeight (p ^ t), ?_⟩
  rintro d ⟨C, -, rfl⟩
  simpa using (Set.leeMinDist_le_card_mul_maxElemLeeWeight (E := (C : Set (Fin n → ZMod (p ^ t)))))

/-- Every linear code `C ≤ (ZMod (p ^ t)) ^ ι` satisfies
`Set.leeMinDist C ≤ mldrMaxLeeMinDist (Fintype.card ι) (AddCommGroup.pRank C p) p t`. -/
theorem leeMinDist_le_mldrMaxLeeMinDist {p t : ℕ} {ι : Type*} [Fintype ι]
    (C : LinearCode (ZMod (p ^ t)) ι) :
    Set.leeMinDist (C : Set (ι → ZMod (p ^ t))) ≤
      mldrMaxLeeMinDist (Fintype.card ι) (AddCommGroup.pRank C p) p t := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let f : (ι → ZMod (p ^ t)) ≃ₗ[ZMod (p ^ t)] (Fin (Fintype.card ι) → ZMod (p ^ t)) :=
    LinearEquiv.funCongrLeft (ZMod (p ^ t)) (ZMod (p ^ t)) e
  let C' : LinearCode (ZMod (p ^ t)) (Fin (Fintype.card ι)) := C.map f.toLinearMap
  have hrank : AddCommGroup.pRank C' p = AddCommGroup.pRank C p :=
    (AddCommGroup.pRank_congr (f.submoduleMap C).toAddEquiv p).symm
  have hdist : Set.leeMinDist (C' : Set (Fin (Fintype.card ι) → ZMod (p ^ t))) =
      Set.leeMinDist (C : Set (ι → ZMod (p ^ t))) :=
    leeMinDist_reindex_linearCode C e
  rw [mldrMaxLeeMinDist_def]
  exact le_csSup (bddAbove_leeMinDist_of_pRank (Fintype.card ι) (AddCommGroup.pRank C p) p t)
    ⟨C', hrank, hdist⟩

private lemma exists_linearCode_pRank_eq {n K p t : ℕ} (hp : p.Prime) (ht : 1 ≤ t)
    (hKn : K ≤ n) :
    ∃ C : LinearCode (ZMod (p ^ t)) (Fin n), AddCommGroup.pRank C p = K := by
  let C : LinearCode (ZMod (p ^ t)) (Fin n) :=
    { carrier := {x | ∀ j : Fin n, K ≤ j.val → x j = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun {x y} hx hy j hj ↦ by simp [hx j hj, hy j hj]
      smul_mem' := fun c {x} hx j hj ↦ by simp [hx j hj] }
  let eqv : C ≃+ (Fin K → ZMod (p ^ t)) :=
    { toFun := fun x i ↦ x.val (Fin.castLE hKn i)
      invFun := fun v ↦ ⟨fun j ↦ if hj : j.val < K then v ⟨j.val, hj⟩ else 0,
        fun j hj ↦ by simp [show ¬ j.val < K by omega]⟩
      left_inv := fun x ↦ Subtype.ext <| funext fun j ↦ by
        dsimp only; split_ifs with hj
        · exact congrArg x.val (Fin.ext rfl)
        · exact (x.property j (by omega)).symm
      right_inv := fun v ↦ funext fun i ↦ by simp [Fin.castLE]
      map_add' := fun _ _ ↦ rfl }
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  refine ⟨C, ?_⟩
  rw [AddCommGroup.pRank_congr eqv p, AddCommGroup.pRank_pi, AddCommGroup.pRank_zmod hp,
    ite_eq_left (dvd_pow_self p (by omega))]
  simp

/-- For `p` prime, `1 ≤ t`, and `K ≤ n`, there exists a rank-`K` linear code over
`ZMod (p ^ t)` of length `n` attaining `mldrMaxLeeMinDist n K p t`. -/
theorem exists_linearCode_leeMinDist_eq_mldrMaxLeeMinDist {n K p t : ℕ} (hp : p.Prime)
    (ht : 1 ≤ t) (hKn : K ≤ n) :
    ∃ C : LinearCode (ZMod (p ^ t)) (Fin n),
      AddCommGroup.pRank C p = K ∧
        Set.leeMinDist (C : Set (Fin n → ZMod (p ^ t))) = mldrMaxLeeMinDist n K p t := by
  obtain ⟨C₀, hC₀⟩ := exists_linearCode_pRank_eq (t := t) hp ht hKn
  have hne : {d | ∃ C : LinearCode (ZMod (p ^ t)) (Fin n),
      AddCommGroup.pRank C p = K ∧
        Set.leeMinDist (C : Set (Fin n → ZMod (p ^ t))) = d}.Nonempty :=
    ⟨_, C₀, hC₀, rfl⟩
  rw [mldrMaxLeeMinDist_def]
  exact Nat.sSup_mem hne (bddAbove_leeMinDist_of_pRank n K p t)

/-- A linear code `C ≤ (ZMod (p ^ t)) ^ ι` is *maximum Lee distance with respect to rank (MLDR)*
if it is nonzero and attains `mldrMaxLeeMinDist (Fintype.card ι) (AddCommGroup.pRank C p) p t`. -/
def IsMLDR {p t : ℕ} {ι : Type*} [Fintype ι] (C : LinearCode (ZMod (p ^ t)) ι) : Prop :=
  C ≠ ⊥ ∧ Set.leeMinDist (C : Set (ι → ZMod (p ^ t))) =
    mldrMaxLeeMinDist (Fintype.card ι) (AddCommGroup.pRank C p) p t

/-- Defining conjunction for `InformationTheory.Coding.IsMLDR`. -/
theorem isMLDR_def {p t : ℕ} {ι : Type*} [Fintype ι] (C : LinearCode (ZMod (p ^ t)) ι) :
    IsMLDR C = (C ≠ ⊥ ∧ Set.leeMinDist (C : Set (ι → ZMod (p ^ t))) =
      mldrMaxLeeMinDist (Fintype.card ι) (AddCommGroup.pRank C p) p t) := rfl

/-- Every MLDR code is nonzero. -/
theorem IsMLDR.ne_bot {p t : ℕ} {ι : Type*} [Fintype ι] {C : LinearCode (ZMod (p ^ t)) ι}
    (h : IsMLDR C) : C ≠ ⊥ := h.1

/-- Every MLDR code attains `mldrMaxLeeMinDist (Fintype.card ι) (AddCommGroup.pRank C p) p t`. -/
theorem IsMLDR.leeMinDist_eq {p t : ℕ} {ι : Type*} [Fintype ι] {C : LinearCode (ZMod (p ^ t)) ι}
    (h : IsMLDR C) :
    Set.leeMinDist (C : Set (ι → ZMod (p ^ t))) =
      mldrMaxLeeMinDist (Fintype.card ι) (AddCommGroup.pRank C p) p t := h.2

/-- Coordinate relabeling preserves the MLDR property. -/
@[simp]
theorem isMLDR_reindex_iff {p t : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : LinearCode (ZMod (p ^ t)) ι) (e : κ ≃ ι) :
    IsMLDR (C.map (LinearEquiv.funCongrLeft (ZMod (p ^ t)) (ZMod (p ^ t)) e).toLinearMap) ↔
      IsMLDR C := by
  let f := LinearEquiv.funCongrLeft (ZMod (p ^ t)) (ZMod (p ^ t)) e
  have hbot : C.map f.toLinearMap ≠ ⊥ ↔ C ≠ ⊥ :=
    not_congr Submodule.map_eq_bot_iff
  have hrank : AddCommGroup.pRank (C.map f.toLinearMap) p = AddCommGroup.pRank C p :=
    (AddCommGroup.pRank_congr (f.submoduleMap C).toAddEquiv p).symm
  rw [isMLDR_def, isMLDR_def, hbot, leeMinDist_reindex_linearCode, Fintype.card_congr e, hrank]

private lemma pRank_bot (G : Type*) [AddCommGroup G] [Subsingleton G] (p : ℕ) :
    AddCommGroup.pRank G p = 0 := by
  rw [AddCommGroup.pRank_def]
  have hcard : Nat.card (AddSubgroup.torsionBy G (p : ℤ)) = 1 := Nat.card_unique
  rw [hcard, Nat.factorization_one, zero_apply]

/-- For `p` prime, `1 ≤ t`, and `1 ≤ K ≤ n`, there exists a rank-`K` MLDR linear code over
`ZMod (p ^ t)` of length `n`. -/
theorem exists_isMLDR {n K p t : ℕ} (hp : p.Prime) (ht : 1 ≤ t) (hK : 1 ≤ K) (hKn : K ≤ n) :
    ∃ C : LinearCode (ZMod (p ^ t)) (Fin n), AddCommGroup.pRank C p = K ∧ IsMLDR C := by
  obtain ⟨C, hrank, hdist⟩ :=
    exists_linearCode_leeMinDist_eq_mldrMaxLeeMinDist hp ht hKn
  have hne : C ≠ ⊥ := by rintro rfl; rw [pRank_bot] at hrank; omega
  refine ⟨C, hrank, hne, ?_⟩
  simpa [Fintype.card_fin, hrank] using hdist

/-! ### 5. Nontrivial `[2, 1]_5` MLDR and non-MLDR witnesses -/

section Witness

private def code215 : LinearCode (ZMod (5 ^ 1)) (Fin 2) :=
  Submodule.span (ZMod (5 ^ 1)) {![(1 : ZMod (5 ^ 1)), 2]}

private def repCode25 : LinearCode (ZMod (5 ^ 1)) (Fin 2) :=
  Submodule.span (ZMod (5 ^ 1)) {![(1 : ZMod (5 ^ 1)), 1]}

private lemma pRank_span_singleton_of_fst_one (v : Fin 2 → ZMod (5 ^ 1)) (hv0 : v 0 = 1) :
    AddCommGroup.pRank (Submodule.span (ZMod (5 ^ 1)) {v}) 5 = 1 := by
  let C := Submodule.span (ZMod (5 ^ 1)) {v}
  let eqv : ZMod (5 ^ 1) ≃+ C :=
    { toFun := fun c ↦ ⟨c • v, Submodule.smul_mem C c (Submodule.subset_span rfl)⟩
      invFun := fun x ↦ x.val 0
      left_inv := fun c ↦ by simp [hv0]
      right_inv := fun x ↦ Subtype.ext <| by
        dsimp only
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.property
        have h0 : x.val 0 = c := by simpa [hv0] using congrFun hc.symm 0
        rw [h0, hc]
      map_add' := fun c₁ c₂ ↦ Subtype.ext (add_smul c₁ c₂ v) }
  have : NeZero (5 ^ 1) := ⟨by decide⟩
  rw [AddCommGroup.pRank_congr eqv.symm 5, AddCommGroup.pRank_zmod (by decide)]; simp

private lemma leeMinDist_span_singleton_of_fst_one (v : Fin 2 → ZMod (5 ^ 1)) (hv0 : v 0 = 1)
    (hall : ∀ c : ZMod (5 ^ 1), c ≠ 0 → leeNorm (c • v) = leeNorm v) :
    Set.leeMinDist (Submodule.span (ZMod (5 ^ 1)) {v} : Set (Fin 2 → ZMod (5 ^ 1))) =
      leeNorm v := by
  let C := Submodule.span (ZMod (5 ^ 1)) {v}
  have : Fact (1 < 5 ^ 1) := ⟨by decide⟩
  have hvne : v ≠ 0 := fun h ↦
    (one_ne_zero : (1 : ZMod (5 ^ 1)) ≠ 0) (by simpa [hv0] using congrFun h 0)
  have hvmem : v ∈ C := Submodule.subset_span rfl
  have hCne : C ≠ ⊥ := fun h ↦ hvne (by simpa [h] using hvmem)
  have hCne' : C.toAddSubgroup ≠ ⊥ := fun h ↦ hCne (Submodule.toAddSubgroup_injective h)
  refine le_antisymm (Set.leeMinDist_le_leeNorm C.zero_mem hvmem hvne) ?_
  refine (Set.le_leeMinDist_iff_leeNorm (G := C.toAddSubgroup) hCne').mpr fun x hx hx0 ↦ ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  exact (hall c (fun hc ↦ hx0 (by simp [hc]))).ge

private lemma sum_nonzero_smul_leeWeight_five (a : ZMod (5 ^ 1)) :
    ZMod.leeWeight (1 * a) + ZMod.leeWeight (2 * a) +
      ZMod.leeWeight (3 * a) + ZMod.leeWeight (4 * a) ≤ 6 := by
  fin_cases a <;> decide

private lemma smul_ne_zero_five {w : Fin 2 → ZMod (5 ^ 1)} (hw : w ≠ 0) (c : ZMod (5 ^ 1))
    (hc : c ≠ 0) : c • w ≠ 0 := by
  have hinv : ∃ d : ZMod (5 ^ 1), d * c = 1 := by
    fin_cases c
    · exact absurd rfl hc
    · exact ⟨1, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨4, by decide⟩
  obtain ⟨d, hd⟩ := hinv
  exact fun hcw ↦ hw (by simpa [smul_smul, hd] using congrArg (d • ·) hcw)

private lemma code215_params :
    AddCommGroup.pRank code215 5 = 1 ∧
      Set.leeMinDist (code215 : Set (Fin 2 → ZMod (5 ^ 1))) = 3 := by
  refine ⟨pRank_span_singleton_of_fst_one ![1, 2] rfl, ?_⟩
  have hall : ∀ c : ZMod (5 ^ 1), c ≠ 0 →
      leeNorm (c • (![1, 2] : Fin 2 → ZMod (5 ^ 1))) =
        leeNorm (![1, 2] : Fin 2 → ZMod (5 ^ 1)) := by
    intro c hc; fin_cases c
    · exact absurd rfl hc
    all_goals decide
  rw [code215, leeMinDist_span_singleton_of_fst_one ![1, 2] rfl hall]; decide

/-- Exact evaluation of the `[2, 1]_5` MLDR parameter: `mldrMaxLeeMinDist 2 1 5 1 = 3`. -/
theorem mldrMaxLeeMinDist_two_one_five_one : mldrMaxLeeMinDist 2 1 5 1 = 3 := by
  obtain ⟨hC_rank, hC_dist⟩ := code215_params
  apply le_antisymm
  · refine csSup_le ⟨_, code215, hC_rank, hC_dist⟩ ?_
    rintro d ⟨D, hDrank, rfl⟩
    have hDne : D ≠ ⊥ := by rintro rfl; rw [pRank_bot] at hDrank; omega
    obtain ⟨w, hwD, hw0⟩ := D.exists_mem_ne_zero_of_ne_bot hDne
    have hsum : leeNorm ((1 : ZMod (5 ^ 1)) • w) + leeNorm ((2 : ZMod (5 ^ 1)) • w) +
        leeNorm ((3 : ZMod (5 ^ 1)) • w) + leeNorm ((4 : ZMod (5 ^ 1)) • w) ≤ 12 := by
      simp only [leeNorm_def, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
      have h0 := sum_nonzero_smul_leeWeight_five (w 0)
      have h1 := sum_nonzero_smul_leeWeight_five (w 1)
      omega
    have hle (c : ZMod (5 ^ 1)) (hc : c ≠ 0) :
        Set.leeMinDist (D : Set (Fin 2 → ZMod (5 ^ 1))) ≤ leeNorm (c • w) :=
      Set.leeMinDist_le_leeNorm D.zero_mem (D.smul_mem c hwD) (smul_ne_zero_five hw0 c hc)
    have h1 := hle 1 (by decide); have h2 := hle 2 (by decide)
    have h3 := hle 3 (by decide); have h4 := hle 4 (by decide)
    omega
  · have hle := leeMinDist_le_mldrMaxLeeMinDist code215
    rwa [Fintype.card_fin, hC_rank, hC_dist] at hle

/-- Positive nontrivial MLDR witness: the `[2, 1]_5` code spanned by `(1, 2)` over `ZMod 5`
is MLDR with rank `1` and minimum Lee distance `3`. -/
theorem exists_isMLDR_two_one_five_one :
    ∃ C : LinearCode (ZMod (5 ^ 1)) (Fin 2),
      AddCommGroup.pRank C 5 = 1 ∧
        Set.leeMinDist (C : Set (Fin 2 → ZMod (5 ^ 1))) = 3 ∧ IsMLDR C := by
  obtain ⟨hC_rank, hC_dist⟩ := code215_params
  have hne : code215 ≠ ⊥ := by rintro h; rw [h, pRank_bot] at hC_rank; omega
  refine ⟨code215, hC_rank, hC_dist, hne, ?_⟩
  rw [Fintype.card_fin, hC_rank, hC_dist, mldrMaxLeeMinDist_two_one_five_one]

/-- Negative non-tautology witness: the `[2, 1]_5` repetition code spanned by `(1, 1)` over
`ZMod 5` is nonzero of rank `1` and minimum Lee distance `2`, hence is not MLDR. -/
theorem exists_ne_bot_and_not_isMLDR_two_one_five_one :
    ∃ C : LinearCode (ZMod (5 ^ 1)) (Fin 2),
      C ≠ ⊥ ∧ AddCommGroup.pRank C 5 = 1 ∧
        Set.leeMinDist (C : Set (Fin 2 → ZMod (5 ^ 1))) = 2 ∧ ¬ IsMLDR C := by
  have hR_rank : AddCommGroup.pRank repCode25 5 = 1 :=
    pRank_span_singleton_of_fst_one ![1, 1] rfl
  have hne : repCode25 ≠ ⊥ := by rintro h; rw [h, pRank_bot] at hR_rank; omega
  have hne' : repCode25.toAddSubgroup ≠ ⊥ :=
    fun h ↦ hne (Submodule.toAddSubgroup_injective h)
  have hvmem : (![1, 1] : Fin 2 → ZMod (5 ^ 1)) ∈ repCode25 :=
    Submodule.subset_span rfl
  have hvne : (![1, 1] : Fin 2 → ZMod (5 ^ 1)) ≠ 0 := by decide
  have hR_dist : Set.leeMinDist (repCode25 : Set (Fin 2 → ZMod (5 ^ 1))) = 2 := by
    refine le_antisymm ?_ ?_
    · have hnorm : leeNorm (![1, 1] : Fin 2 → ZMod (5 ^ 1)) = 2 := by decide
      exact (Set.leeMinDist_le_leeNorm repCode25.zero_mem hvmem hvne).trans_eq hnorm
    · refine (Set.le_leeMinDist_iff_leeNorm (G := repCode25.toAddSubgroup) hne').mpr
        fun x hx hx0 ↦ ?_
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      have hc : c ≠ 0 := fun hc ↦ hx0 (by simp [hc])
      fin_cases c
      · exact absurd rfl hc
      all_goals decide
  refine ⟨repCode25, hne, hR_rank, hR_dist, fun h ↦ ?_⟩
  have heq := h.leeMinDist_eq
  rw [Fintype.card_fin, hR_rank, hR_dist, mldrMaxLeeMinDist_two_one_five_one] at heq
  omega

end Witness

end InformationTheory.Coding

end
