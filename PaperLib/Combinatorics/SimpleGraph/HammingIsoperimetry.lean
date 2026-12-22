module

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Data.Nat.Digits.Defs

import PaperLib.Data.Nat.RadixCarry
import TauCeti.Data.Nat.Digits

/-!
# Edge Isoperimetry, Ternary Digit-Sum Prefix Sums, and Extra Edge Connectivity of Hamming Cubes

This module develops edge isoperimetry on finite graphs and Hamming cubes in three parts:
(1) base-$q$ digit-sum prefix sums `Nat.digitSumPrefix`, division-remainder and block-shift
identities, ternary $3$-way subadditivity `Nat.digitSumPrefix_three_subadditive`, and trapezoidal
remainder formula `Nat.two_mul_sub_digitSumPrefix_three`;
(2) finite graph `SimpleGraph.internalEdgeFinset`, `SimpleGraph.cutEdgeFinset`,
`SimpleGraph.minEdgeBoundaryCard`, `SimpleGraph.IsExtraEdgeCut`, and
`SimpleGraph.extraEdgeConnectivity`, with the cut-versus-connected-subset bridge;
(3) Hamming cube labeling `SimpleGraph.hammingVertexLabel`, `SimpleGraph.finPowEquivHamming`,
initial segments `SimpleGraph.hammingInitialSegment`, Lindsey's theorem
`SimpleGraph.card_internalEdgeFinset_uniformHammingGraph_three_le`, connectedness of initial
segments and complements, and `SimpleGraph.extraEdgeConnectivity_uniformHammingGraph_three`.

## Main declarations

* `Nat.digitSumPrefix`, `Nat.digitSumPrefix_mul_add`, `Nat.digitSumPrefix_three_mul_add`,
  `Nat.digitSumPrefix_three_pow`, `Nat.digitSumPrefix_add_mul_pow`,
  `Nat.digitSumPrefix_three_subadditive`, `Nat.two_mul_sub_digitSumPrefix_three`.
* `SimpleGraph.internalEdgeFinset`, `SimpleGraph.cutEdgeFinset`, `SimpleGraph.IsExtraEdgeCut`,
  `SimpleGraph.two_mul_card_internalEdgeFinset_add_card_edgeBoundaryFinset`,
  `SimpleGraph.minEdgeBoundaryCard`, `SimpleGraph.extraEdgeConnectivity`,
  `SimpleGraph.exists_finset_of_isExtraEdgeCut`, `SimpleGraph.isExtraEdgeCut_edgeBoundaryFinset`,
  `SimpleGraph.iInf_minEdgeBoundaryCard_le_extraEdgeConnectivity`.
* `SimpleGraph.hammingVertexLabel`, `SimpleGraph.finPowEquivHamming`,
  `SimpleGraph.hammingInitialSegment`, `SimpleGraph.hammingVertexLabel_lt_iff_lex_rev`,
  `SimpleGraph.card_internalEdgeFinset_hammingInitialSegment`,
  `SimpleGraph.card_internalEdgeFinset_uniformHammingGraph_three_le`,
  `SimpleGraph.minEdgeBoundaryCard_uniformHammingGraph_three`,
  `SimpleGraph.connected_induce_hammingInitialSegment`,
  `SimpleGraph.connected_induce_compl_hammingInitialSegment`,
  `SimpleGraph.extraEdgeConnectivity_uniformHammingGraph_three`,
  `SimpleGraph.extraEdgeConnectivity_uniformHammingGraph_three_ne_top`.

## References

* Ethan Soloway, Megan Triplett, Wenshi Zhao, *On the Existence of Partition of the Hypercube
  Graph into 3 Initial Segments*, arXiv:2501.05827 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

open Finset

/-! ### 1. Base-$q$ Digit-Sum Prefix Sums -/

/-- Sum of the base-`q` digit sums of `0, 1, …, m - 1`. -/
def digitSumPrefix (q m : ℕ) : ℕ := ∑ k ∈ Finset.range m, (q.digits k).sum

/-- Definitional expansion of `Nat.digitSumPrefix`. -/
theorem digitSumPrefix_def (q m : ℕ) :
    digitSumPrefix q m = ∑ k ∈ Finset.range m, (q.digits k).sum := rfl

/-- At `m = 0`, `Nat.digitSumPrefix q 0` vanishes. -/
@[simp, grind =]
theorem digitSumPrefix_zero (q : ℕ) : digitSumPrefix q 0 = 0 := by simp [digitSumPrefix_def]

/-- Recurrence step for `Nat.digitSumPrefix`. -/
@[simp, grind =]
theorem digitSumPrefix_succ (q m : ℕ) :
    digitSumPrefix q (m + 1) = digitSumPrefix q m + (q.digits m).sum := by
  simp [digitSumPrefix_def, Finset.sum_range_succ]

/-- Monotonicity of `Nat.digitSumPrefix` in the prefix length `m`. -/
theorem digitSumPrefix_mono (q : ℕ) : Monotone (digitSumPrefix q) := fun _ _ hmn ↦ by
  induction hmn with | refl => rfl | step _ ih => exact ih.trans (by simp)

private lemma sum_digits_mul_add {q j : ℕ} (hj : j < q) (n : ℕ) :
    (q.digits (q * n + j)).sum = (q.digits n).sum + j := by
  rw [Nat.add_comm (q * n) j, sum_digits_add_mul hj n, Nat.add_comm]

private lemma sum_digits_add_mul_pow {q a i k : ℕ} (hq : 2 ≤ q) (hi : i < q ^ k) :
    (q.digits (a * q ^ k + i)).sum = (q.digits a).sum + (q.digits i).sum := by
  induction k generalizing i with
  | zero =>
    obtain rfl : i = 0 := by simpa using hi
    simp
  | succ k ih =>
    have hi_div : i / q < q ^ k := Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using hi)
    have himod : i % q < q := Nat.mod_lt i (by omega)
    have h1 : a * q ^ (k + 1) + i = q * (a * q ^ k + i / q) + i % q := by
      conv_lhs => rw [pow_succ', ← Nat.div_add_mod i q]
      ring
    rw [h1, sum_digits_mul_add himod, ih hi_div]
    conv_rhs => rw [(Nat.div_add_mod i q).symm, sum_digits_mul_add himod]
    omega

/-- Exact division-remainder identity for `Nat.digitSumPrefix` when `r < q`. -/
theorem digitSumPrefix_mul_add {q : ℕ} (n : ℕ) {r : ℕ} (hr : r < q) :
    digitSumPrefix q (q * n + r) = q * digitSumPrefix q n + (q * (q - 1) / 2) * n +
      r * (q.digits n).sum + r * (r - 1) / 2 := by
  have hrange : ∀ m (hm : m ≤ q) k, (∑ j ∈ Finset.range m, (q.digits (q * k + j)).sum) =
      m * (q.digits k).sum + m * (m - 1) / 2 := fun m hm k ↦ by
    rw [Finset.sum_congr rfl fun j hj ↦
        sum_digits_mul_add ((Finset.mem_range.mp hj).trans_le hm) k,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, Finset.sum_range_id]
  have hblocks : digitSumPrefix q (q * n) = q * digitSumPrefix q n + (q * (q - 1) / 2) * n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [digitSumPrefix_def, show q * (n + 1) = q * n + q by ring, Finset.sum_range_add,
        ← digitSumPrefix_def, ih, hrange q le_rfl n, digitSumPrefix_succ]; ring
  rw [digitSumPrefix_def, Finset.sum_range_add, ← digitSumPrefix_def, hrange r hr.le n, hblocks]
  omega

/-- Base-$3$ specialization of `Nat.digitSumPrefix_mul_add` when `r < 3`. -/
theorem digitSumPrefix_three_mul_add (n : ℕ) {r : ℕ} (hr : r < 3) :
    digitSumPrefix 3 (3 * n + r) =
      3 * digitSumPrefix 3 n + 3 * n + r * (Nat.digits 3 n).sum + r * (r - 1) / 2 := by
  simpa using digitSumPrefix_mul_add (q := 3) n hr

/-- Exact formula `digitSumPrefix 3 (3 ^ L) = L * 3 ^ L` at powers of $3$. -/
@[simp]
theorem digitSumPrefix_three_pow (L : ℕ) : digitSumPrefix 3 (3 ^ L) = L * 3 ^ L := by
  induction L with
  | zero => simp [digitSumPrefix_def]
  | succ L ih =>
    have hmul := digitSumPrefix_three_mul_add (3 ^ L) (r := 0) (by decide)
    simp only [Nat.add_zero, Nat.zero_mul, Nat.zero_div, ih] at hmul
    rw [pow_succ', hmul]; ring

/-- Block-shift decomposition of `Nat.digitSumPrefix` for `2 ≤ q` and `i ≤ q ^ k`. -/
theorem digitSumPrefix_add_mul_pow {q : ℕ} (hq : 2 ≤ q) (a k : ℕ) {i : ℕ}
    (hi : i ≤ q ^ k) :
    digitSumPrefix q (a * q ^ k + i) =
      digitSumPrefix q (a * q ^ k) + digitSumPrefix q i + (q.digits a).sum * i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hi_lt : i < q ^ k := by omega
    rw [← Nat.add_assoc, digitSumPrefix_succ, ih hi_lt.le, digitSumPrefix_succ,
      sum_digits_add_mul_pow hq hi_lt]; ring

private lemma digitSumPrefix_three_mul_add_eq_comb (n : ℕ) {r : ℕ} (hr : r < 3) :
    digitSumPrefix 3 (3 * n + r) =
      (3 - r) * digitSumPrefix 3 n + r * digitSumPrefix 3 (n + 1) + 3 * n + r * (r - 1) / 2 := by
  rw [digitSumPrefix_three_mul_add n hr, digitSumPrefix_succ]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr2 | rfl
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hr2 with hr1 | rfl
    · obtain rfl : r = 0 := by omega
      ring
    · ring
  · ring

private lemma sum_three_sorted_eq (f : ℕ → ℕ) (x y z : ℕ) :
    f (max x (max y z)) + f (x + y + z - max x (max y z) - min x (min y z)) +
      f (min x (min y z)) = f x + f y + f z := by
  have hcase : ∀ a b c, max x (max y z) = a → min x (min y z) = c →
      x + y + z - a - c = b → f a + f b + f c = f x + f y + f z →
      f (max x (max y z)) + f (x + y + z - max x (max y z) - min x (min y z)) +
        f (min x (min y z)) = f x + f y + f z := by rintro _ _ _ rfl rfl rfl h; exact h
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · exact hcase z y x (by omega) (by omega) (by omega) (by ring)
    · rcases le_total x z with hxz | hzx
      · exact hcase y z x (by omega) (by omega) (by omega) (by ring)
      · exact hcase y x z (by omega) (by omega) (by omega) (by ring)
  · rcases le_total x z with hxz | hzx
    · exact hcase z x y (by omega) (by omega) (by omega) (by ring)
    · rcases le_total y z with hyz | hzy
      · exact hcase x z y (by omega) (by omega) (by omega) (by ring)
      · exact hcase x y z (by omega) (by omega) (by omega) rfl

private lemma three_sorted_ord_and_sum (x y z : ℕ) :
    min x (min y z) ≤ x + y + z - max x (max y z) - min x (min y z) ∧
      x + y + z - max x (max y z) - min x (min y z) ≤ max x (max y z) ∧
      max x (max y z) + (x + y + z - max x (max y z) - min x (min y z)) +
        min x (min y z) = x + y + z := by omega

private lemma cyclic_three_sum_eq :
    ∀ (t ra rb rc : Fin 3),
      (if t.val < ra.val then 1 else 0) + (if (t.val + 3 - ra.val) % 3 < rb.val then 1 else 0) +
        (if (t.val + 6 - ra.val - rb.val) % 3 < rc.val then 1 else 0) =
      (ra.val + rb.val + rc.val) / 3 + (if t.val < (ra.val + rb.val +
          rc.val) % 3 then 1 else 0) := by decide

private lemma cyclic_three_sum_t (f : ℕ → ℕ) (q : ℕ) (s r : Fin 3) :
    f (q + if (0 + 3 - s.val) % 3 < r.val then 1 else 0) +
      f (q + if (1 + 3 - s.val) % 3 < r.val then 1 else 0) +
      f (q + if (2 + 3 - s.val) % 3 < r.val then 1 else 0) =
      (3 - r.val) * f q + r.val * f (q + 1) := by
  fin_cases s <;> fin_cases r <;> simp <;> ring

private def threeSubadditiveTerm (d1 d2 ia ib ic : ℕ) : ℕ :=
  min (d1 + d2 + ia) (min (d1 + ib) ic) +
    (d1 + d2 + ia + (d1 + ib) + ic - max (d1 + d2 + ia) (max (d1 + ib) ic))

private lemma threeSubadditiveTerm_shift (qc d1 d2 ia ib ic : ℕ)
    (hia : ia ≤ 1) (hib : ib ≤ 1) (hic : ic ≤ 1) :
    let x := qc + d1 + d2 + ia; let y := qc + d1 + ib; let z := qc + ic
    (x + y + z - max x (max y z) - min x (min y z)) + 2 * min x (min y z) =
      3 * qc + (d1 - min d1 2) + threeSubadditiveTerm (min d1 2) (min d2 2) ia ib ic := by
  dsimp [threeSubadditiveTerm]; omega

private lemma threeSubadditiveGap_step1 :
    ∀ (ra rb rc d1 : Fin 3), (d1.val != 0 || decide (rc.val ≤ rb.val)) →
      ∀ (d2 : Fin 3), (d2.val != 0 || decide (rb.val ≤ ra.val)) →
        decide (3 * d1.val + rb.val + 2 * rc.val +
          ra.val * (ra.val - 1) / 2 + rb.val * (rb.val - 1) / 2 + rc.val * (rc.val - 1) / 2 ≤
          3 * ((ra.val + rb.val + rc.val) / 3) +
            (ra.val + rb.val + rc.val) % 3 * ((ra.val + rb.val + rc.val) % 3 - 1) / 2 +
            ∑ t : Fin 3, threeSubadditiveTerm d1.val d2.val (if t.val < ra.val then 1 else 0)
              (if (t.val + 3 - ra.val) % 3 < rb.val then 1 else 0)
              (if (t.val + 6 - ra.val - rb.val) % 3 < rc.val then 1 else 0)) = true := by
  intro ra rb rc d1 hd1
  fin_cases d1
  · exact (by revert ra rb rc hd1; decide : ∀ (ra rb rc : Fin 3), _ → _) ra rb rc hd1
  · exact (by revert ra rb rc hd1; decide : ∀ (ra rb rc : Fin 3), _ → _) ra rb rc hd1
  · exact (by revert ra rb rc hd1; decide : ∀ (ra rb rc : Fin 3), _ → _) ra rb rc hd1

private lemma digitSumPrefix_three_subadditive_small {a b c : ℕ}
    (hs : a + b + c < 3) (hcb : c ≤ b) (hba : b ≤ a) :
    digitSumPrefix 3 a + digitSumPrefix 3 b + digitSumPrefix 3 c + b + 2 * c ≤
      digitSumPrefix 3 (a + b + c) :=
  (by decide : ∀ (x y z : Fin 3), x.val + y.val + z.val < 3 → z.val ≤ y.val → y.val ≤ x.val →
    digitSumPrefix 3 x.val + digitSumPrefix 3 y.val + digitSumPrefix 3 z.val + y.val + 2 * z.val ≤
      digitSumPrefix 3 (x.val + y.val + z.val))
    ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ hs hcb hba

private lemma digitSumPrefix_three_subadditive_comb {a b c qa ra qb rb qc rc qabc rabc W : ℕ}
    (ha : a = 3 * qa + ra) (hra : ra < 3) (hb : b = 3 * qb + rb) (hrb : rb < 3)
    (hc : c = 3 * qc + rc) (hrc : rc < 3)
    (hrabc_eq : ra + rb + rc = 3 * qabc + rabc) (hrabc_lt : rabc < 3)
    (hsum3 : ((3 - ra) * digitSumPrefix 3 qa + ra * digitSumPrefix 3 (qa + 1)) +
      ((3 - rb) * digitSumPrefix 3 qb + rb * digitSumPrefix 3 (qb + 1)) +
      ((3 - rc) * digitSumPrefix 3 qc + rc * digitSumPrefix 3 (qc + 1)) + W ≤
      (3 - rabc) * digitSumPrefix 3 (qa + qb + qc + qabc) +
        rabc * digitSumPrefix 3 (qa + qb + qc + qabc + 1))
    (hcomb : b + 2 * c + ra * (ra - 1) / 2 + rb * (rb - 1) / 2 + rc * (rc - 1) / 2 ≤
      3 * qabc + rabc * (rabc - 1) / 2 + W) :
    digitSumPrefix 3 a + digitSumPrefix 3 b + digitSumPrefix 3 c + b + 2 * c ≤
      digitSumPrefix 3 (a + b + c) := by
  have hS_a := (congrArg (digitSumPrefix 3) ha).trans (digitSumPrefix_three_mul_add_eq_comb qa hra)
  have hS_b := (congrArg (digitSumPrefix 3) hb).trans (digitSumPrefix_three_mul_add_eq_comb qb hrb)
  have hS_c := (congrArg (digitSumPrefix 3) hc).trans (digitSumPrefix_three_mul_add_eq_comb qc hrc)
  have habc : a + b + c = 3 * (qa + qb + qc + qabc) + rabc := by omega
  have hS_abc := (congrArg (digitSumPrefix 3) habc).trans
    (digitSumPrefix_three_mul_add_eq_comb (qa + qb + qc + qabc) hrabc_lt)
  omega

private lemma digitSumPrefix_three_subadditive_yz_bound {a b c qa ra qb rb qc rc qabc rabc : ℕ}
    (hcb : c ≤ b) (hba : b ≤ a) (ha : a = 3 * qa + ra) (hra : ra < 3)
    (hb : b = 3 * qb + rb) (hrb : rb < 3) (hc : c = 3 * qc + rc) (hrc : rc < 3)
    (hrabc_eq : ra + rb + rc = 3 * qabc + rabc) (hrabc_lt : rabc < 3) :
    let ia (t : Fin 3) := if t.val < ra then 1 else 0
    let ib (t : Fin 3) := if (t.val + 3 - ra) % 3 < rb then 1 else 0
    let ic (t : Fin 3) := if (t.val + 6 - ra - rb) % 3 < rc then 1 else 0
    let a' (t : Fin 3) := qa + ia t; let b' (t : Fin 3) := qb + ib t
    let c' (t : Fin 3) := qc + ic t; let X (t : Fin 3) := max (a' t) (max (b' t) (c' t))
    let Z (t : Fin 3) := min (a' t) (min (b' t) (c' t))
    let Y (t : Fin 3) := a' t + b' t + c' t - X t - Z t
    b + 2 * c + ra * (ra - 1) / 2 + rb * (rb - 1) / 2 + rc * (rc - 1) / 2 ≤
      3 * qabc + rabc * (rabc - 1) / 2 + ∑ t : Fin 3, (Y t + 2 * Z t) := by
  intro ia ib ic a' b' c' X Z Y
  let d1 := qb - qc; let d2 := qa - qb
  have hqb_eq : qb = qc + d1 := by omega
  have hqa_eq : qa = qc + d1 + d2 := by omega
  have hYZ_eq : ∀ t : Fin 3, Y t + 2 * Z t =
      3 * qc + (d1 - min d1 2) + threeSubadditiveTerm (min d1 2) (min d2 2) (ia t) (ib t) (ic t) :=
    fun t ↦ by
      simpa [Y, Z, X, a', b', c', hqa_eq, hqb_eq] using
        threeSubadditiveTerm_shift qc d1 d2 (ia t) (ib t) (ic t)
          (by dsimp [ia]; split_ifs <;> decide) (by dsimp [ib]; split_ifs <;> decide)
          (by dsimp [ic]; split_ifs <;> decide)
  have hd1_m : min d1 2 < 3 := Nat.lt_succ_of_le (min_le_right _ _)
  have hd2_m : min d2 2 < 3 := Nat.lt_succ_of_le (min_le_right _ _)
  have hcond1 : ((⟨min d1 2, hd1_m⟩ : Fin 3).val != 0 || decide (rc ≤ rb)) := by
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
    exact by_cases (fun _ : min d1 2 = 0 ↦ Or.inr (by omega)) Or.inl
  have hcond2 : ((⟨min d2 2, hd2_m⟩ : Fin 3).val != 0 || decide (rb ≤ ra)) := by
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
    exact by_cases (fun _ : min d2 2 = 0 ↦ Or.inr (by omega)) Or.inl
  have hgap := of_decide_eq_true (threeSubadditiveGap_step1 ⟨ra, hra⟩ ⟨rb, hrb⟩
    ⟨rc, hrc⟩ ⟨min d1 2, hd1_m⟩ hcond1 ⟨min d2 2, hd2_m⟩ hcond2)
  change 3 * min d1 2 + rb + 2 * rc +
      ra * (ra - 1) / 2 + rb * (rb - 1) / 2 + rc * (rc - 1) / 2 ≤
    3 * ((ra + rb + rc) / 3) + (ra + rb + rc) % 3 * ((ra + rb + rc) % 3 - 1) / 2 +
      ∑ t : Fin 3, threeSubadditiveTerm (min d1 2) (min d2 2) (ia t) (ib t) (ic t) at hgap
  rw [show (ra + rb + rc) / 3 = qabc by omega, show (ra + rb + rc) % 3 = rabc by omega] at hgap
  have hd1_split : d1 = min d1 2 + (d1 - min d1 2) := by omega
  rw [Fin.sum_univ_three] at hgap ⊢; rw [hYZ_eq 0, hYZ_eq 1, hYZ_eq 2, hb, hc, hqb_eq]; linarith

private lemma digitSumPrefix_three_subadditive_aux :
    ∀ s a b c : ℕ, a + b + c = s → c ≤ b → b ≤ a →
      digitSumPrefix 3 a + digitSumPrefix 3 b + digitSumPrefix 3 c + b + 2 * c ≤
        digitSumPrefix 3 (a + b + c) := by
  intro s; induction s using Nat.strong_induction_on with | ind s ih =>
  intro a b c hs hcb hba
  by_cases hs3 : s < 3
  · exact digitSumPrefix_three_subadditive_small (hs ▸ hs3) hcb hba
  have hs_ge : 3 ≤ s := not_lt.mp hs3
  let qa := a / 3; let ra := a % 3; let qb := b / 3; let rb := b % 3
  let qc := c / 3; let rc := c % 3; let qabc := (ra + rb + rc) / 3; let rabc := (ra + rb + rc) % 3
  have ha : a = 3 * qa + ra := (Nat.div_add_mod a 3).symm
  have hb : b = 3 * qb + rb := (Nat.div_add_mod b 3).symm
  have hc : c = 3 * qc + rc := (Nat.div_add_mod c 3).symm
  have hrabc_eq : ra + rb + rc = 3 * qabc + rabc := (Nat.div_add_mod _ 3).symm
  have hra : ra < 3 := Nat.mod_lt a (by decide); have hrb : rb < 3 := Nat.mod_lt b (by decide)
  have hrc : rc < 3 := Nat.mod_lt c (by decide)
  have hrabc_lt : rabc < 3 := Nat.mod_lt _ (by decide)
  let ia (t : Fin 3) := if t.val < ra then 1 else 0
  let ib (t : Fin 3) := if (t.val + 3 - ra) % 3 < rb then 1 else 0
  let ic (t : Fin 3) := if (t.val + 6 - ra - rb) % 3 < rc then 1 else 0
  let a' (t : Fin 3) := qa + ia t; let b' (t : Fin 3) := qb + ib t
  let c' (t : Fin 3) := qc + ic t; let X (t : Fin 3) := max (a' t) (max (b' t) (c' t))
  let Z (t : Fin 3) := min (a' t) (min (b' t) (c' t))
  let Y (t : Fin 3) := a' t + b' t + c' t - X t - Z t
  have hXYZ := fun t ↦ three_sorted_ord_and_sum (a' t) (b' t) (c' t)
  have hsum_t_eq : ∀ t : Fin 3,
      a' t + b' t + c' t = qa + qb + qc + qabc + (if t.val < rabc then 1 else 0) := fun t ↦ by
    have hc_eq := cyclic_three_sum_eq t ⟨ra, hra⟩ ⟨rb, hrb⟩ ⟨rc, hrc⟩
    change (if t.val < ra then 1 else 0) + (if (t.val + 3 - ra) % 3 < rb then 1 else 0) +
        (if (t.val + 6 - ra - rb) % 3 < rc then 1 else 0) =
      qabc + (if t.val < rabc then 1 else 0) at hc_eq
    dsimp [a', b', c', ia, ib, ic]; linarith
  have hih : ∀ t : Fin 3,
      digitSumPrefix 3 (a' t) + digitSumPrefix 3 (b' t) + digitSumPrefix 3 (c' t) +
        (Y t + 2 * Z t) ≤
        digitSumPrefix 3 (qa + qb + qc + qabc + (if t.val < rabc then 1 else 0)) := fun t ↦ by
    have hsum_t : X t + Y t + Z t = a' t + b' t + c' t := (hXYZ t).2.2
    have hlt_s : X t + Y t + Z t < s := by
      rw [hsum_t, hsum_t_eq t]
      have : (if t.val < rabc then 1 else 0) ≤ rabc := by split_ifs <;> omega
      linarith
    have step := ih (X t + Y t + Z t) hlt_s (X t) (Y t) (Z t) rfl (hXYZ t).1 (hXYZ t).2.1
    rw [sum_three_sorted_eq (digitSumPrefix 3) (a' t) (b' t) (c' t), hsum_t, hsum_t_eq t] at step
    linarith
  have hsum_raw := Finset.sum_le_sum (s := Finset.univ) fun t _ ↦ hih t
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_raw
  have hsa : (∑ t : Fin 3, digitSumPrefix 3 (a' t)) =
      (3 - ra) * digitSumPrefix 3 qa + ra * digitSumPrefix 3 (qa + 1) := by
    simpa [Fin.sum_univ_three, a', ia] using
      cyclic_three_sum_t (digitSumPrefix 3) qa 0 ⟨ra, hra⟩
  have hsb : (∑ t : Fin 3, digitSumPrefix 3 (b' t)) =
      (3 - rb) * digitSumPrefix 3 qb + rb * digitSumPrefix 3 (qb + 1) := by
    simpa [Fin.sum_univ_three, b', ib] using
      cyclic_three_sum_t (digitSumPrefix 3) qb ⟨ra, hra⟩ ⟨rb, hrb⟩
  have hsc : (∑ t : Fin 3, digitSumPrefix 3 (c' t)) =
      (3 - rc) * digitSumPrefix 3 qc + rc * digitSumPrefix 3 (qc + 1) := by
    have hmod_eq : ∀ k : ℕ, (k + 3 - (ra + rb) % 3) % 3 = (k + 6 - ra - rb) % 3 :=
      fun _ ↦ by omega
    have hs := cyclic_three_sum_t (digitSumPrefix 3) qc ⟨(ra + rb) % 3, by omega⟩ ⟨rc, hrc⟩
    dsimp only at hs; rw [hmod_eq 0, hmod_eq 1, hmod_eq 2] at hs
    simpa [Fin.sum_univ_three, c', ic] using hs
  have hsabc : (∑ t : Fin 3, digitSumPrefix 3
      (qa + qb + qc + qabc + if t.val < rabc then 1 else 0)) =
      (3 - rabc) * digitSumPrefix 3 (qa + qb + qc + qabc) +
        rabc * digitSumPrefix 3 (qa + qb + qc + qabc + 1) := by
    simpa [Fin.sum_univ_three] using
      cyclic_three_sum_t (digitSumPrefix 3) (qa + qb + qc + qabc) 0 ⟨rabc, hrabc_lt⟩
  rw [hsa, hsb, hsc, hsabc] at hsum_raw
  exact digitSumPrefix_three_subadditive_comb ha hra hb hrb hc hrc hrabc_eq hrabc_lt hsum_raw
    (digitSumPrefix_three_subadditive_yz_bound hcb hba ha hra hb hrb hc hrc hrabc_eq hrabc_lt)

/-- Ternary three-way subadditivity inequality for `Nat.digitSumPrefix`: for all `c ≤ b ≤ a`,
`digitSumPrefix 3 a + digitSumPrefix 3 b + digitSumPrefix 3 c + b + 2 * c ≤`
`digitSumPrefix 3 (a + b + c)`. -/
theorem digitSumPrefix_three_subadditive {a b c : ℕ} (hcb : c ≤ b) (hba : b ≤ a) :
    digitSumPrefix 3 a + digitSumPrefix 3 b + digitSumPrefix 3 c + b + 2 * c ≤
      digitSumPrefix 3 (a + b + c) :=
  digitSumPrefix_three_subadditive_aux (a + b + c) a b c rfl hcb hba

private lemma digitSumPrefix_three_two_mul_pow (n : ℕ) :
    digitSumPrefix 3 (2 * 3 ^ n) = 2 * n * 3 ^ n + 3 ^ n := by
  rw [show 2 * 3 ^ n = 1 * 3 ^ n + 3 ^ n by ring, digitSumPrefix_add_mul_pow (by decide) 1 n le_rfl,
    Nat.one_mul, digitSumPrefix_three_pow, show (Nat.digits 3 1).sum = 1 by decide]; ring

private lemma digitSumPrefix_three_le_mul_of_le_pow {n m : ℕ} (hm : m ≤ 3 ^ n) :
    digitSumPrefix 3 m ≤ n * m := by
  induction n generalizing m with
  | zero =>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using hm) with rfl | rfl <;>
      simp [digitSumPrefix_def]
  | succ n ih =>
    obtain ⟨q, r, rfl, hr_lt⟩ : ∃ q r, m = q * 3 ^ n + r ∧ r < 3 ^ n :=
      ⟨m / 3 ^ n, m % 3 ^ n, by rw [Nat.mul_comm, Nat.div_add_mod],
        Nat.mod_lt m (pow_pos (by decide) n)⟩
    have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ'
    have hq_le : q ≤ 3 := by nlinarith [pow_pos (by decide : 0 < 3) n]
    have hS_m := digitSumPrefix_add_mul_pow (by decide) q n hr_lt.le
    have hS_r := ih hr_lt.le
    rcases Nat.lt_or_eq_of_le hq_le with hq3 | rfl
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hq3) with hq2 | rfl
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hq2) with hq1 | rfl
        · obtain rfl : q = 0 := by omega
          simp only [Nat.zero_mul, Nat.zero_add] at hS_m ⊢; nlinarith
        · rw [hS_m, Nat.one_mul, digitSumPrefix_three_pow,
            show (Nat.digits 3 1).sum = 1 by decide]; nlinarith
      · rw [hS_m, digitSumPrefix_three_two_mul_pow,
          show (Nat.digits 3 2).sum = 2 by decide]; nlinarith
    · obtain rfl : r = 0 := by omega
      rw [show 3 * 3 ^ n + 0 = 3 ^ (n + 1) by omega, digitSumPrefix_three_pow]

/-- Coordinate-wise trapezoidal remainder formula for `2 * (n * m - digitSumPrefix 3 m)` when
`m ≤ 3 ^ n`. -/
theorem two_mul_sub_digitSumPrefix_three {n m : ℕ} (hm : m ≤ 3 ^ n) :
    2 * (n * m - digitSumPrefix 3 m) =
      2 * ∑ i ∈ Finset.range n,
        min (m % 3 ^ (i + 1)) (min (3 ^ i) (3 ^ (i + 1) - m % 3 ^ (i + 1))) := by
  induction n generalizing m with
  | zero =>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using hm) with rfl | rfl <;>
      simp [digitSumPrefix_def]
  | succ n ih =>
    obtain ⟨q, r, rfl, hr_lt⟩ : ∃ q r, m = q * 3 ^ n + r ∧ r < 3 ^ n :=
      ⟨m / 3 ^ n, m % 3 ^ n, by rw [Nat.mul_comm, Nat.div_add_mod],
        Nat.mod_lt m (pow_pos (by decide) n)⟩
    have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ'
    have hq_le : q ≤ 3 := by nlinarith [pow_pos (by decide : 0 < 3) n]
    have hmod_r : (q * 3 ^ n + r) % 3 ^ n = r := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
    rw [Finset.sum_range_succ]
    have hsum_tail :
        (∑ i ∈ Finset.range n, min ((q * 3 ^ n + r) % 3 ^ (i + 1))
            (min (3 ^ i) (3 ^ (i + 1) - (q * 3 ^ n + r) % 3 ^ (i + 1)))) =
        ∑ i ∈ Finset.range n,
          min (r % 3 ^ (i + 1)) (min (3 ^ i) (3 ^ (i + 1) - r % 3 ^ (i + 1))) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [← Nat.mod_mod_of_dvd (q * 3 ^ n + r) (pow_dvd_pow 3 (Finset.mem_range.mp hi)), hmod_r]
    rw [hsum_tail, left_distrib 2, ← ih hr_lt.le]
    have hS_m := digitSumPrefix_add_mul_pow (by decide) q n hr_lt.le
    have hS_r_le := digitSumPrefix_three_le_mul_of_le_pow hr_lt.le
    rcases Nat.lt_or_eq_of_le hq_le with hq3 | rfl
    · have hm_lt : q * 3 ^ n + r < 3 ^ (n + 1) := by have : q ≤ 2 := by omega
                                                     nlinarith
      rw [Nat.mod_eq_of_lt hm_lt]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hq3) with hq2 | rfl
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hq2) with hq1 | rfl
        · obtain rfl : q = 0 := by omega
          simp only [Nat.zero_mul, Nat.zero_add]; rw [Nat.succ_mul n r, hpow]; omega
        · simp only [Nat.one_mul, digitSumPrefix_three_pow,
            show (Nat.digits 3 1).sum = 1 by decide] at hS_m ⊢
          rw [show (n + 1) * (3 ^ n + r) = n * 3 ^ n + 3 ^ n + n * r + r by ring, hS_m, hpow]; omega
      · rw [digitSumPrefix_three_two_mul_pow, show (Nat.digits 3 2).sum = 2 by decide] at hS_m
        rw [show (n + 1) * (2 * 3 ^ n + r) = 2 * n * 3 ^ n + 2 * 3 ^ n + n * r + r by ring,
          hS_m, hpow]; omega
    · obtain rfl : r = 0 := by omega
      rw [show 3 * 3 ^ n + 0 = 3 ^ (n + 1) by omega, digitSumPrefix_three_pow]; simp

end Nat

namespace SimpleGraph
open Finset

/-! ### 2. Finite Graph Internal Edges, Edge Boundaries, and Extra Edge Connectivity -/

section EdgeBoundary
variable {V : Type*} (G : SimpleGraph V)

section FiniteGraph
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- The finite set of edges of `G` with both endpoints in `A`. -/
def internalEdgeFinset (A : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, v ∈ A)

/-- Definitional expansion of `SimpleGraph.internalEdgeFinset`. -/
theorem internalEdgeFinset_def (A : Finset V) :
    G.internalEdgeFinset A = G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, v ∈ A) := rfl

/-- Membership in `SimpleGraph.internalEdgeFinset`. -/
@[simp, grind =]
theorem mem_internalEdgeFinset {A : Finset V} {e : Sym2 V} :
    e ∈ G.internalEdgeFinset A ↔ e ∈ G.edgeFinset ∧ ∀ v ∈ e, v ∈ A :=
  Finset.mem_filter

/-- Explicit pair membership in `SimpleGraph.internalEdgeFinset`. -/
theorem mk_mem_internalEdgeFinset {A : Finset V} {u v : V} :
    s(u, v) ∈ G.internalEdgeFinset A ↔ G.Adj u v ∧ u ∈ A ∧ v ∈ A := by
  simp only [mem_internalEdgeFinset, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff, forall_eq_or_imp,
    forall_eq]

/-- The internal edge set of `∅` is empty. -/
@[simp]
theorem internalEdgeFinset_empty : G.internalEdgeFinset ∅ = ∅ := by
  ext e; induction e using Sym2.ind with | _ u v =>
  simp only [mk_mem_internalEdgeFinset, notMem_empty, and_false]

/-- The internal edge set of `Finset.univ` is `G.edgeFinset`. -/
@[simp]
theorem internalEdgeFinset_univ : G.internalEdgeFinset Finset.univ = G.edgeFinset := by ext e; simp

/-- Monotonicity of `SimpleGraph.internalEdgeFinset` with respect to subset inclusion. -/
theorem internalEdgeFinset_mono {A B : Finset V} (hAB : A ⊆ B) :
    G.internalEdgeFinset A ⊆ G.internalEdgeFinset B := fun _ he ↦ by
  rw [mem_internalEdgeFinset] at he ⊢; exact ⟨he.1, fun v hv ↦ hAB (he.2 v hv)⟩

/-- The finite edge boundary of `A` in `G`: edges with one endpoint in `A` and one outside `A`. -/
def cutEdgeFinset (A : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e ↦ (∃ u ∈ A, u ∈ e) ∧ (∃ v ∉ A, v ∈ e))

/-- Definitional expansion of `SimpleGraph.cutEdgeFinset`. -/
theorem cutEdgeFinset_def (A : Finset V) :
    G.cutEdgeFinset A =
      G.edgeFinset.filter (fun e ↦ (∃ u ∈ A, u ∈ e) ∧ (∃ v ∉ A, v ∈ e)) := rfl

/-- Membership in `SimpleGraph.cutEdgeFinset`. -/
@[simp, grind =]
theorem mem_edgeBoundaryFinset {A : Finset V} {e : Sym2 V} :
    e ∈ G.cutEdgeFinset A ↔
      e ∈ G.edgeFinset ∧ (∃ u ∈ A, u ∈ e) ∧ (∃ v ∉ A, v ∈ e) := Finset.mem_filter

/-- Explicit pair membership in `SimpleGraph.cutEdgeFinset`. -/
theorem mk_mem_edgeBoundaryFinset {A : Finset V} {u v : V} :
    s(u, v) ∈ G.cutEdgeFinset A ↔
      G.Adj u v ∧ ((u ∈ A ∧ v ∉ A) ∨ (u ∉ A ∧ v ∈ A)) := by
  rw [mem_edgeBoundaryFinset, mem_edgeFinset, mem_edgeSet]
  refine and_congr_right fun _ ↦ ⟨fun ⟨⟨x, hxA, hxe⟩, ⟨y, hyA, hye⟩⟩ ↦ ?_, ?_⟩
  · rcases Sym2.mem_iff.mp hxe with rfl | rfl <;> rcases Sym2.mem_iff.mp hye with rfl | rfl
    · exact (hyA hxA).elim
    · exact Or.inl ⟨hxA, hyA⟩
    · exact Or.inr ⟨hyA, hxA⟩
    · exact (hyA hxA).elim
  · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · exact ⟨⟨u, hu, Sym2.mem_mk_left u v⟩, ⟨v, hv, Sym2.mem_mk_right u v⟩⟩
    · exact ⟨⟨v, hv, Sym2.mem_mk_right u v⟩, ⟨u, hu, Sym2.mem_mk_left u v⟩⟩

/-- Every edge in `G.cutEdgeFinset A` has the form `s(u, v)` with `u ∈ A` and `v ∉ A`. -/
theorem mem_edgeBoundaryFinset_iff_exists {A : Finset V} {e : Sym2 V} :
    e ∈ G.cutEdgeFinset A ↔ ∃ u ∈ A, ∃ v ∉ A, G.Adj u v ∧ e = s(u, v) := by
  induction e using Sym2.ind with | _ x y =>
  rw [mk_mem_edgeBoundaryFinset]
  refine ⟨fun ⟨hadj, h⟩ ↦ h.elim (fun ⟨hx, hy⟩ ↦ ⟨x, hx, y, hy, hadj, rfl⟩)
      (fun ⟨hx, hy⟩ ↦ ⟨y, hy, x, hx, hadj.symm, Sym2.eq_swap⟩),
    fun ⟨u, hu, v, hv, hadj, heq⟩ ↦ ?_⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hadj, Or.inl ⟨hu, hv⟩⟩
  · exact ⟨hadj.symm, Or.inr ⟨hv, hu⟩⟩

/-- Complement symmetry: `G.cutEdgeFinset Aᶜ = G.cutEdgeFinset A`. -/
@[simp]
theorem cutEdgeFinset_compl (A : Finset V) :
    G.cutEdgeFinset Aᶜ = G.cutEdgeFinset A := by
  ext e; simp [mem_edgeBoundaryFinset, and_comm]

/-- The edge boundary of `∅` is empty. -/
@[simp]
theorem cutEdgeFinset_empty : G.cutEdgeFinset ∅ = ∅ := by
  ext e; simp [mem_edgeBoundaryFinset]

/-- The edge boundary of `Finset.univ` is empty. -/
@[simp]
theorem cutEdgeFinset_univ : G.cutEdgeFinset Finset.univ = ∅ := by
  rw [← compl_empty, cutEdgeFinset_compl, cutEdgeFinset_empty]

/-- Disjointness of `G.internalEdgeFinset A` and `G.cutEdgeFinset A`. -/
theorem disjoint_internalEdgeFinset_edgeBoundaryFinset (A : Finset V) :
    Disjoint (G.internalEdgeFinset A) (G.cutEdgeFinset A) := by
  rw [Finset.disjoint_left]; rintro e he_int he_bd
  obtain ⟨v, hvA, hve⟩ := ((mem_edgeBoundaryFinset G).mp he_bd).2.2
  exact hvA (((mem_internalEdgeFinset G).mp he_int).2 v hve)

/-- Degree-sum identity decomposing `∑ v ∈ A, G.degree v` into twice the internal edges plus the
edge boundary of `A`. -/
theorem two_mul_card_internalEdgeFinset_add_card_edgeBoundaryFinset (A : Finset V) :
    2 * #(G.internalEdgeFinset A) + #(G.cutEdgeFinset A) = ∑ v ∈ A, G.degree v := by
  let S : Finset (V × V) := (A ×ˢ Finset.univ).filter (fun p ↦ G.Adj p.1 p.2)
  let S_int : Finset (V × V) := (A ×ˢ A).filter (fun p ↦ G.Adj p.1 p.2)
  let S_bd : Finset (V × V) := (A ×ˢ Aᶜ).filter (fun p ↦ G.Adj p.1 p.2)
  have hS_sum : #S = ∑ u ∈ A, G.degree u := by
    rw [Finset.card_eq_sum_card_fiberwise fun p hp ↦
      (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
    · rintro ⟨x, y⟩ hp; obtain ⟨hp1, rfl⟩ := Finset.mem_filter.mp hp
      exact (mem_neighborFinset G x y).mpr (Finset.mem_filter.mp hp1).2
    · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ (rfl : y₁ = y₂)
      exact Prod.ext (((Finset.mem_filter.mp hp₁).2).trans
        (Finset.mem_filter.mp hp₂).2.symm) rfl
    · intro v hv
      exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hu, Finset.mem_univ v⟩,
          (mem_neighborFinset G u v).mp hv⟩, rfl⟩, rfl⟩
  have hS_part : #S = #S_int + #S_bd := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext ⟨u, v⟩
      simp only [S, S_int, S_bd, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, Finset.mem_compl]; tauto
    · rw [Finset.disjoint_left]; rintro ⟨u, v⟩ h₁ h₂
      simp only [S_int, S_bd, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at h₁ h₂
      exact h₂.1.2 h₁.1.2
  have h_bd : #S_bd = #(G.cutEdgeFinset A) := by
    refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
    · rintro ⟨u, v⟩ hp
      simp only [S_bd, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp
      exact (mk_mem_edgeBoundaryFinset G).mpr ⟨hp.2, Or.inl hp.1⟩
    · rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq
      simp only [S_bd, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp₁ hp₂
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (hp₁.1.2 hp₂.1.1).elim
    · intro e he
      obtain ⟨u, hu, v, hv, hadj, rfl⟩ := (mem_edgeBoundaryFinset_iff_exists G).mp he
      exact ⟨(u, v), by simp [S_bd, hu, hv, hadj], rfl⟩
  have h_int : #S_int = 2 * #(G.internalEdgeFinset A) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p ↦ s(p.1, p.2)) (t := G.internalEdgeFinset A)
      fun p hp ↦ by
        obtain ⟨hp1, hadj⟩ := Finset.mem_filter.mp hp
        obtain ⟨hu, hv⟩ := Finset.mem_product.mp hp1
        exact (mk_mem_internalEdgeFinset G).mpr ⟨hadj, hu, hv⟩]
    have htwo : ∀ e ∈ G.internalEdgeFinset A,
        #(S_int.filter (fun p ↦ s(p.1, p.2) = e)) = 2 := by
      intro e he; induction e using Sym2.ind with | _ u v =>
      obtain ⟨hadj, hu, hv⟩ := (mk_mem_internalEdgeFinset G).mp he
      have hset : S_int.filter (fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨x, y⟩
        simp only [S_int, Finset.mem_filter, Finset.mem_product, Sym2.eq_iff, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        refine ⟨fun ⟨_, hxy⟩ ↦ hxy, fun h ↦ h.elim ?_ ?_⟩
        · rintro ⟨rfl, rfl⟩; exact ⟨⟨⟨hu, hv⟩, hadj⟩, Or.inl ⟨rfl, rfl⟩⟩
        · rintro ⟨rfl, rfl⟩; exact ⟨⟨⟨hv, hu⟩, hadj.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.card_pair (fun h ↦ hadj.ne (Prod.mk.inj h).1)]
    rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- Adding `x ∉ A` increases `#(G.internalEdgeFinset A)` by `#(A.filter (G.Adj x ·))`. -/
theorem card_internalEdgeFinset_insert_of_notMem {A : Finset V} {x : V} (hx : x ∉ A) :
    #(G.internalEdgeFinset (insert x A)) =
      #(G.internalEdgeFinset A) + #(A.filter (G.Adj x ·)) := by
  let N : Finset (Sym2 V) := (A.filter (G.Adj x ·)).image (fun y ↦ s(x, y))
  have hN_card : #N = #(A.filter (G.Adj x ·)) :=
    Finset.card_image_of_injOn fun _ _ _ _ h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hunion : G.internalEdgeFinset (insert x A) = G.internalEdgeFinset A ∪ N := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [mk_mem_internalEdgeFinset, Finset.mem_union, Finset.mem_insert, N, Finset.mem_image,
      Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rintro ⟨hadj, rfl | hu, rfl | hv⟩
      · exact (hadj.ne rfl).elim
      · exact Or.inr ⟨v, ⟨hv, hadj⟩, rfl⟩
      · exact Or.inr ⟨u, ⟨hu, hadj.symm⟩, Sym2.eq_swap⟩
      · exact Or.inl ⟨hadj, hu, hv⟩
    · rintro (⟨hadj, hu, hv⟩ | ⟨y, ⟨hy, hadj⟩, heq⟩)
      · exact ⟨hadj, Or.inr hu, Or.inr hv⟩
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hadj, Or.inl rfl, Or.inr hy⟩
        · exact ⟨hadj.symm, Or.inr hy, Or.inl rfl⟩
  have hdisj : Disjoint (G.internalEdgeFinset A) N :=
    Finset.disjoint_left.mpr fun _ he_A he_N ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp he_N
      exact hx ((mk_mem_internalEdgeFinset G).mp he_A).2.1
  rw [hunion, Finset.card_union_of_disjoint hdisj, hN_card]

/-- Minimum edge-boundary cardinality of `m`-element vertex subsets of `G`. -/
noncomputable def minEdgeBoundaryCard (m : ℕ) : ℕ :=
  sInf ((fun A : Finset V ↦ #(G.cutEdgeFinset A)) '' {A : Finset V | A.card = m})

/-- Definitional expansion of `SimpleGraph.minEdgeBoundaryCard`. -/
theorem minEdgeBoundaryCard_def (m : ℕ) :
    G.minEdgeBoundaryCard m =
      sInf ((fun A : Finset V ↦ #(G.cutEdgeFinset A)) '' {A : Finset V | A.card = m}) := rfl

/-- Every `m`-element subset `A` has edge boundary at least `G.minEdgeBoundaryCard m`. -/
theorem minEdgeBoundaryCard_le_card_edgeBoundaryFinset {A : Finset V} {m : ℕ} (hA : A.card = m) :
    G.minEdgeBoundaryCard m ≤ #(G.cutEdgeFinset A) := Nat.sInf_le ⟨A, hA, rfl⟩

/-- Attainment of `SimpleGraph.minEdgeBoundaryCard` when `m ≤ Fintype.card V`. -/
theorem exists_card_eq_and_card_edgeBoundaryFinset_eq {m : ℕ} (hm : m ≤ Fintype.card V) :
    ∃ A : Finset V, A.card = m ∧ #(G.cutEdgeFinset A) = G.minEdgeBoundaryCard m := by
  obtain ⟨A₀, -, hA₀⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset V)) (by simpa using hm)
  exact Nat.sInf_mem (s := (fun A : Finset V ↦ #(G.cutEdgeFinset A)) ''
    {A : Finset V | A.card = m}) ⟨_, ⟨A₀, hA₀, rfl⟩⟩

/-- Complement symmetry of `SimpleGraph.minEdgeBoundaryCard` when `m ≤ Fintype.card V`. -/
theorem minEdgeBoundaryCard_sub_card {m : ℕ} (hm : m ≤ Fintype.card V) :
    G.minEdgeBoundaryCard (Fintype.card V - m) = G.minEdgeBoundaryCard m := by
  rw [minEdgeBoundaryCard_def, minEdgeBoundaryCard_def]; congr 1; ext k
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨A, hA, hk⟩ ↦ ⟨Aᶜ, by rw [Finset.card_compl, hA, Nat.sub_sub_self hm],
      (congrArg Finset.card (cutEdgeFinset_compl G A)).trans hk⟩,
    fun ⟨A, hA, hk⟩ ↦ ⟨Aᶜ, by rw [Finset.card_compl, hA],
      (congrArg Finset.card (cutEdgeFinset_compl G A)).trans hk⟩⟩

end FiniteGraph

/-! ### Extra Edge Cuts and Extra Edge Connectivity -/

/-- An `h`-extra edge cut of `G` is a subset `E ⊆ G.edgeSet` whose deletion disconnects `G` so
that every connected component of `G.deleteEdges E` has at least `h` vertices. -/
def IsExtraEdgeCut (h : ℕ) (E : Set (Sym2 V)) : Prop :=
  E ⊆ G.edgeSet ∧ ¬(G.deleteEdges E).Connected ∧
    ∀ C : (G.deleteEdges E).ConnectedComponent, h ≤ C.supp.ncard

/-- Definitional expansion of `SimpleGraph.IsExtraEdgeCut`. -/
theorem isExtraEdgeCut_def (h : ℕ) (E : Set (Sym2 V)) :
    G.IsExtraEdgeCut h E = (E ⊆ G.edgeSet ∧ ¬(G.deleteEdges E).Connected ∧
      ∀ C : (G.deleteEdges E).ConnectedComponent, h ≤ C.supp.ncard) := rfl

/-- Logical characterization of `SimpleGraph.IsExtraEdgeCut`. -/
@[simp, grind =]
theorem isExtraEdgeCut_iff {h : ℕ} {E : Set (Sym2 V)} :
    G.IsExtraEdgeCut h E ↔ E ⊆ G.edgeSet ∧ ¬(G.deleteEdges E).Connected ∧
      ∀ C : (G.deleteEdges E).ConnectedComponent, h ≤ C.supp.ncard := Iff.rfl

/-- The `h`-extra edge connectivity in `ℕ∞` (`⊤` if no `h`-extra edge cut exists). -/
noncomputable def extraEdgeConnectivity (h : ℕ) : ℕ∞ :=
  ⨅ (E : Set (Sym2 V)) (_ : G.IsExtraEdgeCut h E), E.encard

/-- Definitional expansion of `SimpleGraph.extraEdgeConnectivity`. -/
theorem extraEdgeConnectivity_def (h : ℕ) :
    G.extraEdgeConnectivity h = ⨅ (E : Set (Sym2 V)) (_ : G.IsExtraEdgeCut h E), E.encard := rfl

/-- Every `h`-extra edge cut `E` of `G` has cardinality at least `G.extraEdgeConnectivity h`. -/
theorem extraEdgeConnectivity_le_encard {h : ℕ} {E : Set (Sym2 V)} (hE : G.IsExtraEdgeCut h E) :
    G.extraEdgeConnectivity h ≤ E.encard := iInf₂_le E hE

section CutBridge
variable {G} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Degree-sum identity `2 * e(A) + |∂A| = d * |A|` on a `d`-regular finite graph. -/
theorem IsRegularOfDegree.two_mul_card_internalEdgeFinset_add_card_edgeBoundaryFinset
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (A : Finset V) :
    2 * #(G.internalEdgeFinset A) + #(G.cutEdgeFinset A) = d * A.card := by
  rw [G.two_mul_card_internalEdgeFinset_add_card_edgeBoundaryFinset A]
  simp [hreg.degree_eq, mul_comm]

/-- Forward cut-to-subset theorem: on a finite connected graph `G`, every `h`-extra edge cut `E`
separates a component vertex set `A` (`(A : Set V) = C.supp` for a component `C`) satisfying
`h ≤ A.card ≤ Fintype.card V - h` whose edge boundary is contained in `E`. -/
theorem exists_finset_of_isExtraEdgeCut (hG : G.Connected) {h : ℕ} {E : Set (Sym2 V)}
    (hE : G.IsExtraEdgeCut h E) :
    ∃ A : Finset V, (∃ C : (G.deleteEdges E).ConnectedComponent, (A : Set V) = C.supp) ∧
      h ≤ A.card ∧ A.card ≤ Fintype.card V - h ∧
      (G.cutEdgeFinset A : Set (Sym2 V)) ⊆ E ∧
      (#(G.cutEdgeFinset A) : ℕ∞) ≤ E.encard := by
  classical
  obtain ⟨_, hnot_conn, hcomp⟩ := hE
  let G' := G.deleteEdges E; have hne : Nonempty V := hG.nonempty
  have hnot_pre : ¬G'.Preconnected := fun hpre ↦ hnot_conn ⟨hpre⟩
  simp only [Preconnected, not_forall] at hnot_pre
  obtain ⟨u, v, huv⟩ := hnot_pre
  let C₁ := G'.connectedComponentMk u; let C₂ := G'.connectedComponentMk v
  have hC_ne : C₁ ≠ C₂ := fun heq ↦ huv (ConnectedComponent.exact heq)
  let A : Finset V := C₁.supp.toFinset; let B : Finset V := C₂.supp.toFinset
  have hB_sub : B ⊆ Aᶜ := fun x hx ↦ Finset.mem_compl.mpr fun hxA ↦ hC_ne
    (ConnectedComponent.eq_of_common_vertex (Set.mem_toFinset.mp hxA) (Set.mem_toFinset.mp hx))
  have hA_ge : h ≤ A.card := (Set.ncard_eq_toFinset_card' C₁.supp).symm ▸ hcomp C₁
  have hB_ge : h ≤ B.card := (Set.ncard_eq_toFinset_card' C₂.supp).symm ▸ hcomp C₂
  have hB_le : B.card ≤ Fintype.card V - A.card := by
    simpa [Finset.card_compl] using Finset.card_le_card hB_sub
  have hA_hi : A.card ≤ Fintype.card V - h := by have := Finset.card_le_univ A; omega
  have hbd_sub : (G.cutEdgeFinset A : Set (Sym2 V)) ⊆ E := by
    intro e he
    obtain ⟨x, hxA, y, hyA, hadj, rfl⟩ := (mem_edgeBoundaryFinset_iff_exists G).mp he
    by_contra hnotE
    exact hyA (Set.mem_toFinset.mpr ((C₁.mem_supp_congr_adj
      (deleteEdges_adj.mpr ⟨hadj, hnotE⟩)).mp (Set.mem_toFinset.mp hxA)))
  exact ⟨A, ⟨C₁, Set.coe_toFinset C₁.supp⟩, hA_ge, hA_hi, hbd_sub,
    (Set.encard_coe_eq_coe_finsetCard _).symm.trans_le (Set.encard_le_encard hbd_sub)⟩

/-- Converse subset-to-cut theorem: for any `A : Finset V` with `1 ≤ h`,
`h ≤ A.card ≤ Fintype.card V - h`, and both `G.induce (A : Set V)` and `G.induce (Aᶜ : Set V)`
connected, `(G.cutEdgeFinset A : Set (Sym2 V))` is an `h`-extra edge cut of `G` of size
`#(G.cutEdgeFinset A)`. -/
theorem isExtraEdgeCut_edgeBoundaryFinset {h : ℕ} (hh : 1 ≤ h) {A : Finset V}
    (hA_lo : h ≤ A.card) (hA_hi : A.card ≤ Fintype.card V - h)
    (hA_conn : (G.induce (A : Set V)).Connected)
    (hAc_conn : (G.induce ((Aᶜ : Finset V) : Set V)).Connected) :
    G.IsExtraEdgeCut h (G.cutEdgeFinset A : Set (Sym2 V)) ∧
      ((G.cutEdgeFinset A : Set (Sym2 V)).encard) = #(G.cutEdgeFinset A) := by
  let E : Set (Sym2 V) := (G.cutEdgeFinset A : Set (Sym2 V))
  let G' := G.deleteEdges E
  have hE_sub : E ⊆ G.edgeSet := fun e he ↦
    mem_edgeFinset.mp ((mem_edgeBoundaryFinset G).mp (Finset.mem_coe.mp he)).1
  have hno_cross : ∀ {x y : V}, G'.Adj x y → (x ∈ A ↔ y ∈ A) := fun {x y} hadj ↦ by
    obtain ⟨hadjG, hnotE⟩ := deleteEdges_adj.mp hadj
    refine ⟨fun hx ↦ by_contra fun hy ↦ hnotE ?_, fun hy ↦ by_contra fun hx ↦ hnotE ?_⟩
    · exact Finset.mem_coe.mpr ((mk_mem_edgeBoundaryFinset G).mpr ⟨hadjG, Or.inl ⟨hx, hy⟩⟩)
    · exact Finset.mem_coe.mpr ((mk_mem_edgeBoundaryFinset G).mpr ⟨hadjG, Or.inr ⟨hx, hy⟩⟩)
  have hwalk_mem : ∀ {x y : V}, G'.Walk x y → (x ∈ A ↔ y ∈ A) := fun w ↦ by
    induction w with | nil => rfl | cons hadj _ ih => exact (hno_cross hadj).trans ih
  have hreach_mem : ∀ {x y : V}, G'.Reachable x y → (x ∈ A ↔ y ∈ A) :=
    fun ⟨w⟩ ↦ hwalk_mem w
  have hAc_card : h ≤ (Aᶜ).card := by rw [Finset.card_compl]; omega
  have hnot_conn : ¬G'.Connected := fun hconn ↦ by
    obtain ⟨u, hu⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hv⟩ : (Aᶜ).Nonempty := Finset.card_pos.mp (by omega)
    exact (Finset.mem_compl.mp hv) ((hreach_mem (hconn.preconnected u v)).mp hu)
  have hreach_on : ∀ {S : Finset V} (hS : G.cutEdgeFinset S = G.cutEdgeFinset A)
      (hSc : (G.induce (S : Set V)).Connected) {x y : V},
      x ∈ S → y ∈ S → G'.Reachable x y :=
    fun {S} hS hSc {x y} hx hy ↦
      (hSc.preconnected ⟨x, hx⟩ ⟨y, hy⟩).map
        { toFun := Subtype.val
          map_rel' := fun {u v} hadj ↦ deleteEdges_adj.mpr ⟨hadj, fun he ↦ by
            rcases ((mk_mem_edgeBoundaryFinset G).mp (hS ▸ Finset.mem_coe.mp he)).2 with
              ⟨_, hnv⟩ | ⟨hnu, _⟩
            · exact hnv v.property
            · exact hnu u.property⟩ }
  have hcomp_size : ∀ C : G'.ConnectedComponent, h ≤ C.supp.ncard :=
    ConnectedComponent.ind fun v ↦ by
      by_cases hv : v ∈ A
      · have hsupp : (G'.connectedComponentMk v).supp = (A : Set V) := Set.ext fun w ↦ by
          rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, reachable_comm]
          exact ⟨fun hr ↦ (hreach_mem hr).mp hv, fun hw ↦ hreach_on rfl hA_conn hv hw⟩
        rw [hsupp, Set.ncard_coe_finset]; exact hA_lo
      · have hsupp : (G'.connectedComponentMk v).supp = ((Aᶜ : Finset V) : Set V) :=
          Set.ext fun w ↦ by
            rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, reachable_comm,
              Finset.mem_coe, Finset.mem_compl]
            exact ⟨fun hr hwA ↦ hv ((hreach_mem hr).mpr hwA), fun hw ↦
              hreach_on (cutEdgeFinset_compl G A) hAc_conn (Finset.mem_compl.mpr hv)
                (Finset.mem_compl.mpr hw)⟩
        rw [hsupp, Set.ncard_coe_finset]; exact hAc_card
  exact ⟨⟨hE_sub, hnot_conn, hcomp_size⟩, Set.encard_coe_eq_coe_finsetCard _⟩

/-- Lower bound on `SimpleGraph.extraEdgeConnectivity` via `SimpleGraph.minEdgeBoundaryCard` over
`m ∈ [h, |V| - h]` on any finite connected graph. -/
theorem iInf_minEdgeBoundaryCard_le_extraEdgeConnectivity (hG : G.Connected) (h : ℕ) :
    (⨅ m ∈ Finset.Icc h (Fintype.card V - h), (G.minEdgeBoundaryCard m : ℕ∞)) ≤
      G.extraEdgeConnectivity h := by
  refine le_iInf₂ fun E hE ↦ ?_
  obtain ⟨A, -, hA_lo, hA_hi, -, henc⟩ := exists_finset_of_isExtraEdgeCut hG hE
  exact (iInf₂_le A.card (Finset.mem_Icc.mpr ⟨hA_lo, hA_hi⟩)).trans
    ((Nat.cast_le.mpr (G.minEdgeBoundaryCard_le_card_edgeBoundaryFinset rfl)).trans henc)

end CutBridge
end EdgeBoundary

/-! ### 3. Hamming Labeling, Initial Segments, Lindsey's Theorem, and Extra Edge Connectivity -/

section HammingIsoperimetry

/-- Base-`q` integer label `∑ i : Fin n, (x i : ℕ) * q ^ (i : ℕ)` of a vertex `x` of
`SimpleGraph.uniformHammingGraph n q`. -/
def hammingVertexLabel {n q : ℕ} (x : Fin n → Fin q) : ℕ :=
  ∑ i : Fin n, (x i : ℕ) * q ^ (i : ℕ)

/-- Definitional expansion of `SimpleGraph.hammingVertexLabel`. -/
theorem hammingVertexLabel_def {n q : ℕ} (x : Fin n → Fin q) :
    hammingVertexLabel x = ∑ i : Fin n, (x i : ℕ) * q ^ (i : ℕ) := rfl

/-- `SimpleGraph.hammingVertexLabel` agrees with `(finFunctionFinEquiv x : ℕ)`. -/
theorem hammingVertexLabel_eq_finFunctionFinEquiv {n q : ℕ} (x : Fin n → Fin q) :
    hammingVertexLabel x = (finFunctionFinEquiv x : ℕ) := rfl

/-- Every vertex `x : Fin n → Fin q` has `hammingVertexLabel x < q ^ n`. -/
theorem hammingVertexLabel_lt_pow {n q : ℕ} (x : Fin n → Fin q) :
    hammingVertexLabel x < q ^ n := (finFunctionFinEquiv x).isLt

/-- The all-zero vertex in `Fin n → Fin q` (`[NeZero q]`) has label `0`. -/
@[simp]
theorem hammingVertexLabel_zero (n q : ℕ) [NeZero q] :
    hammingVertexLabel (0 : Fin n → Fin q) = 0 := by simp [hammingVertexLabel_def]

/-- Base-`q` expansion equivalence `Fin (q ^ n) ≃ (Fin n → Fin q)` inverse to
`SimpleGraph.hammingVertexLabel`. -/
def finPowEquivHamming (n q : ℕ) [NeZero q] : Fin (q ^ n) ≃ (Fin n → Fin q) where
  toFun a i := ⟨a.val / q ^ (i : ℕ) % q, Nat.mod_lt _ (NeZero.pos q)⟩
  invFun x := ⟨hammingVertexLabel x, hammingVertexLabel_lt_pow x⟩
  left_inv a := Fin.ext <| by
    change hammingVertexLabel (finFunctionFinEquiv.symm a) = a.val
    rw [hammingVertexLabel_eq_finFunctionFinEquiv, finFunctionFinEquiv.apply_symm_apply]
  right_inv x := funext fun i ↦
    Fin.ext (congrArg Fin.val (congrFun (finFunctionFinEquiv.symm_apply_apply x) i))

/-- Coordinate `i` of `SimpleGraph.finPowEquivHamming n q a` is `(a : ℕ) / q ^ i % q`. -/
@[simp]
theorem finPowEquivHamming_apply_val {n q : ℕ} [NeZero q] (a : Fin (q ^ n)) (i : Fin n) :
    (finPowEquivHamming n q a i : ℕ) = (a : ℕ) / q ^ (i : ℕ) % q := rfl

/-- `(SimpleGraph.finPowEquivHamming n q).symm x` has value `SimpleGraph.hammingVertexLabel x`. -/
@[simp]
theorem finPowEquivHamming_symm_apply_val {n q : ℕ} [NeZero q] (x : Fin n → Fin q) :
    ((finPowEquivHamming n q).symm x : ℕ) = hammingVertexLabel x := rfl

/-- `SimpleGraph.hammingVertexLabel` is left-inverse to `SimpleGraph.finPowEquivHamming`. -/
@[simp]
theorem hammingVertexLabel_finPowEquivHamming {n q : ℕ} [NeZero q] (a : Fin (q ^ n)) :
    hammingVertexLabel (finPowEquivHamming n q a) = (a : ℕ) :=
  congrArg Fin.val ((finPowEquivHamming n q).symm_apply_apply a)

/-- `SimpleGraph.finPowEquivHamming` reconstructs `x` from `SimpleGraph.hammingVertexLabel x`. -/
@[simp]
theorem finPowEquivHamming_hammingVertexLabel {n q : ℕ} [NeZero q] (x : Fin n → Fin q) :
    finPowEquivHamming n q ⟨hammingVertexLabel x, hammingVertexLabel_lt_pow x⟩ = x :=
  (finPowEquivHamming n q).apply_symm_apply x

/-- Injectivity of `SimpleGraph.hammingVertexLabel`. -/
theorem hammingVertexLabel_injective {n q : ℕ} :
    Function.Injective (@hammingVertexLabel n q) := fun _ _ hxy ↦
  finFunctionFinEquiv.injective (Fin.ext hxy)

/-- Effect of updating coordinate `i` on `SimpleGraph.hammingVertexLabel`. -/
theorem hammingVertexLabel_update_add {n q : ℕ} (x : Fin n → Fin q) (i : Fin n) (c : Fin q) :
    hammingVertexLabel (Function.update x i c) + (x i : ℕ) * q ^ (i : ℕ) =
      hammingVertexLabel x + (c : ℕ) * q ^ (i : ℕ) := by
  have hx := Finset.add_sum_erase Finset.univ (fun j : Fin n ↦ (x j : ℕ) * q ^ (j : ℕ))
    (Finset.mem_univ i)
  have hu := Finset.add_sum_erase Finset.univ
    (fun j : Fin n ↦ (Function.update x i c j : ℕ) * q ^ (j : ℕ)) (Finset.mem_univ i)
  have herase :
      ∑ j ∈ Finset.univ.erase i, (Function.update x i c j : ℕ) * q ^ (j : ℕ) =
        ∑ j ∈ Finset.univ.erase i, (x j : ℕ) * q ^ (j : ℕ) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hammingVertexLabel_def, ← hu, Function.update_self, herase, hammingVertexLabel_def, ← hx]
  ring

/-- `SimpleGraph.hammingVertexLabel` strictly preserves and reflects the lexicographic order on
reversed coordinates `(x_{n - 1}, …, x_0)`. -/
theorem hammingVertexLabel_lt_iff_lex_rev {n q : ℕ} {x y : Fin n → Fin q} :
    hammingVertexLabel x < hammingVertexLabel y ↔
      Pi.Lex (· < ·) (· < ·) (x ∘ Fin.rev) (y ∘ Fin.rev) := by
  induction n with
  | zero => simp [hammingVertexLabel_def, Pi.Lex]
  | succ n ih =>
    have hsplit : ∀ z : Fin (n + 1) → Fin q, hammingVertexLabel z =
        hammingVertexLabel (z ∘ Fin.castSucc) + (z (Fin.last n) : ℕ) * q ^ n := fun z ↦ by
      simp [hammingVertexLabel_def, Fin.sum_univ_castSucc]
    rw [hsplit x, hsplit y]
    have hx_lt := hammingVertexLabel_lt_pow (x ∘ Fin.castSucc)
    have hy_lt := hammingVertexLabel_lt_pow (y ∘ Fin.castSucc)
    refine ⟨fun hlt ↦ ?_, fun ⟨j, heq, hj_lt⟩ ↦ ?_⟩
    · rcases lt_trichotomy (x (Fin.last n)) (y (Fin.last n)) with hlast | hlast | hlast
      · exact ⟨0, fun j hj ↦ (Nat.not_lt_zero j.val hj).elim,
          by simpa [Fin.rev_zero] using hlast⟩
      · rw [hlast] at hlt
        obtain ⟨k, heq, hk_lt⟩ := ih.mp (by omega :
          hammingVertexLabel (x ∘ Fin.castSucc) < hammingVertexLabel (y ∘ Fin.castSucc))
        refine ⟨k.succ, fun j hj ↦ Fin.cases (fun _ ↦ by simpa [Fin.rev_zero] using hlast)
          (fun j' hj' ↦ by
            simpa [Function.comp_apply, Fin.rev_succ] using heq j' (Fin.succ_lt_succ_iff.mp hj'))
          j hj, by simpa [Function.comp_apply, Fin.rev_succ] using hk_lt⟩
      · exfalso; have : (y (Fin.last n) : ℕ) + 1 ≤ (x (Fin.last n) : ℕ) := hlast; nlinarith
    · refine Fin.cases (fun _ h0 ↦ ?_) (fun k heq hk_lt ↦ ?_) j heq hj_lt
      · simp only [Function.comp_apply, Fin.rev_zero] at h0
        have : (x (Fin.last n) : ℕ) + 1 ≤ (y (Fin.last n) : ℕ) := h0; nlinarith
      · have hlast : x (Fin.last n) = y (Fin.last n) := by
          simpa [Function.comp_apply, Fin.rev_zero] using heq 0 (Fin.succ_pos k)
        have hlex' : Pi.Lex (· < ·) (· < ·)
            ((x ∘ Fin.castSucc) ∘ Fin.rev) ((y ∘ Fin.castSucc) ∘ Fin.rev) :=
          ⟨k, fun j' hj' ↦ by
              simpa [Function.comp_apply, Fin.rev_succ] using
                heq j'.succ (Fin.succ_lt_succ_iff.mpr hj'),
            by simpa [Function.comp_apply, Fin.rev_succ] using hk_lt⟩
        have hlt' := ih.mpr hlex'
        rw [hlast]; omega

/-- Initial segment `I_n(m)` of the first `m` vertices of `Fin n → Fin q` ordered by
`SimpleGraph.hammingVertexLabel`. -/
def hammingInitialSegment (n q m : ℕ) : Finset (Fin n → Fin q) :=
  Finset.univ.filter (fun x ↦ hammingVertexLabel x < m)

/-- Definitional expansion of `SimpleGraph.hammingInitialSegment`. -/
theorem hammingInitialSegment_def (n q m : ℕ) :
    hammingInitialSegment n q m =
      Finset.univ.filter (fun x ↦ hammingVertexLabel x < m) := rfl

/-- Membership in `SimpleGraph.hammingInitialSegment`. -/
@[simp, grind =]
theorem mem_hammingInitialSegment {n q m : ℕ} {x : Fin n → Fin q} :
    x ∈ hammingInitialSegment n q m ↔ hammingVertexLabel x < m := by
  simp [hammingInitialSegment_def]

/-- Cardinality of `SimpleGraph.hammingInitialSegment`: `min m (q ^ n)`. -/
@[simp]
theorem card_hammingInitialSegment (n q m : ℕ) [NeZero q] :
    #(hammingInitialSegment n q m) = min m (q ^ n) := by
  rw [← Finset.card_range (min m (q ^ n))]
  refine Finset.card_bij (fun x _ ↦ hammingVertexLabel x)
    (fun x hx ↦ Finset.mem_range.mpr (lt_min (mem_hammingInitialSegment.mp hx)
      (hammingVertexLabel_lt_pow x)))
    (fun _ _ _ _ h ↦ hammingVertexLabel_injective h) fun k hk ↦ ?_
  obtain ⟨hkm, hkq⟩ := lt_min_iff.mp (Finset.mem_range.mp hk)
  exact ⟨finPowEquivHamming n q ⟨k, hkq⟩, by simp [mem_hammingInitialSegment, hkm], by simp⟩

/-- When `m ≤ q ^ n`, `#(hammingInitialSegment n q m) = m`. -/
theorem card_hammingInitialSegment_of_le {n q m : ℕ} [NeZero q] (hm : m ≤ q ^ n) :
    #(hammingInitialSegment n q m) = m := by
  rw [card_hammingInitialSegment, Nat.min_eq_left hm]

private lemma sum_coords_finPowEquivHamming_eq_sum_digits {n q k : ℕ} [NeZero q] (hq : 2 ≤ q)
    (hk : k < q ^ n) :
    (∑ i : Fin n, (finPowEquivHamming n q ⟨k, hk⟩ i : ℕ)) = (q.digits k).sum := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by simpa using hk
    simp
  | succ n ih =>
    have hk_div : k / q < q ^ n := Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using hk)
    rw [Fin.sum_univ_succ]
    simp only [finPowEquivHamming_apply_val, Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ]
    have htail : (∑ i : Fin n, k / q ^ ((i : ℕ) + 1) % q) =
        ∑ i : Fin n, (finPowEquivHamming n q ⟨k / q, hk_div⟩ i : ℕ) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [finPowEquivHamming_apply_val, pow_succ', ← Nat.div_div_eq_div_mul]
    rw [htail, ih hk_div]
    conv_rhs => rw [(Nat.div_add_mod k q).symm]
    rw [Nat.add_comm (q * (k / q)) (k % q),
      Nat.sum_digits_add_mul (Nat.mod_lt k (by omega)) (k / q)]

/-- Exact internal edge count of initial segments in `SimpleGraph.uniformHammingGraph n q`: for
`2 ≤ q` and `m ≤ q ^ n`, `#((uniformHammingGraph n q).internalEdgeFinset`
`(hammingInitialSegment n q m)) = Nat.digitSumPrefix q m`. -/
theorem card_internalEdgeFinset_hammingInitialSegment {n q m : ℕ} [NeZero q] (hq : 2 ≤ q)
    (hm : m ≤ q ^ n) :
    #((uniformHammingGraph n q).internalEdgeFinset (hammingInitialSegment n q m)) =
      Nat.digitSumPrefix q m := by
  induction m with
  | zero =>
    have hempty : hammingInitialSegment n q 0 = ∅ := by ext x; simp
    simp [hempty]
  | succ m ih =>
    have hm_lt : m < q ^ n := Nat.lt_of_succ_le hm
    let x : Fin n → Fin q := finPowEquivHamming n q ⟨m, hm_lt⟩
    have hx_lbl : hammingVertexLabel x = m := hammingVertexLabel_finPowEquivHamming ⟨m, hm_lt⟩
    have hx_notMem : x ∉ hammingInitialSegment n q m := by simp [hx_lbl]
    have hinsert : hammingInitialSegment n q (m + 1) = insert x (hammingInitialSegment n q m) := by
      ext y; simp only [mem_hammingInitialSegment, Finset.mem_insert, Nat.lt_succ_iff,
        le_iff_lt_or_eq]
      exact ⟨fun h ↦ h.elim Or.inr fun heq ↦
          Or.inl (hammingVertexLabel_injective (heq.trans hx_lbl.symm)),
        fun h ↦ h.elim (fun hy ↦ Or.inr (hy ▸ hx_lbl)) Or.inl⟩
    rw [hinsert, card_internalEdgeFinset_insert_of_notMem _ hx_notMem, ih hm_lt.le,
      Nat.digitSumPrefix_succ, ← sum_coords_finPowEquivHamming_eq_sum_digits hq hm_lt]
    congr 1
    rw [← show #(Finset.univ : Finset (Σ i : Fin n, Fin (x i))) =
      ∑ i : Fin n, (x i : ℕ) by simp]
    symm
    refine Finset.card_bij (fun (p : Σ i : Fin n, Fin (x i)) _ ↦
      Function.update x p.1 ⟨p.2.val, p.2.isLt.trans (x p.1).isLt⟩) ?_ ?_ ?_
    · rintro ⟨i, c, hc⟩ _; dsimp only; rw [Finset.mem_filter, mem_hammingInitialSegment]
      have hc_ne : (⟨c, hc.trans (x i).isLt⟩ : Fin q) ≠ x i :=
        fun h ↦ hc.ne (congrArg Fin.val h)
      have hlbl := hammingVertexLabel_update_add x i ⟨c, hc.trans (x i).isLt⟩; dsimp only at hlbl
      have := Nat.mul_lt_mul_of_pos_right hc (pow_pos (by omega : 0 < q) (i : ℕ))
      exact ⟨by omega, adj_piHammingGraph_update x i hc_ne⟩
    · rintro ⟨i₁, c₁, hc₁⟩ _ ⟨i₂, c₂, hc₂⟩ _ heq
      by_cases hi : i₁ = i₂
      · subst hi; have hval := congrArg Fin.val (congrFun heq i₁)
        simp only [Function.update_self] at hval; exact Sigma.ext rfl (heq_of_eq (Fin.ext hval))
      · exfalso; have hval := congrFun heq i₁
        rw [Function.update_self, Function.update_of_ne hi] at hval
        exact hc₁.ne (congrArg Fin.val hval)
    · intro y hy; obtain ⟨hy_lt, hadj⟩ := Finset.mem_filter.mp hy
      rw [mem_hammingInitialSegment] at hy_lt
      obtain ⟨i, c, _, rfl⟩ := piHammingGraph_adj_iff_exists_update.mp hadj
      have hlbl := hammingVertexLabel_update_add x i c
      have hc_lt : (c : ℕ) < (x i : ℕ) := by_contra fun hge ↦ by
        have := Nat.mul_le_mul_right (q ^ (i : ℕ)) (not_lt.mp hge); omega
      exact ⟨⟨i, ⟨c.val, hc_lt⟩⟩, Finset.mem_univ _, rfl⟩

private lemma exists_fin_three_perm_anti (f : Fin 3 → ℕ) :
    ∃ σ : Equiv.Perm (Fin 3), f (σ 2) ≤ f (σ 1) ∧ f (σ 1) ≤ f (σ 0) := by
  have hp : ∀ (a b c : Fin 3), Function.Injective ![a, b, c] → f c ≤ f b → f b ≤ f a →
      ∃ σ : Equiv.Perm (Fin 3), f (σ 2) ≤ f (σ 1) ∧ f (σ 1) ≤ f (σ 0) :=
    fun a b c h hcb hba ↦
      ⟨Equiv.ofBijective ![a, b, c] (Finite.injective_iff_bijective.mp h), hcb, hba⟩
  rcases le_total (f 0) (f 1) with h01 | h10
  · rcases le_total (f 1) (f 2) with h12 | h21
    · exact hp 2 1 0 (by decide) h01 h12
    · rcases le_total (f 0) (f 2) with h02 | h20
      · exact hp 1 2 0 (by decide) h02 h21
      · exact hp 1 0 2 (by decide) h20 h01
  · rcases le_total (f 0) (f 2) with h02 | h20
    · exact hp 2 0 1 (by decide) h10 h02
    · rcases le_total (f 1) (f 2) with h12 | h21
      · exact hp 0 2 1 (by decide) h12 h20
      · exact ⟨1, h21, h10⟩

private lemma card_fin_three_pairs_le (P : Fin 3 → Prop) [DecidablePred P] :
    #((Finset.univ : Finset (Sym2 (Fin 3))).filter (fun p ↦ ¬p.IsDiag ∧ ∀ j ∈ p, P j)) ≤
      (if P 1 then 1 else 0) + 2 * (if P 2 then 1 else 0) := by
  have hdec : ∀ p0 p1 p2 : Bool, #((Finset.univ : Finset (Sym2 (Fin 3))).filter
      (fun p ↦ ¬p.IsDiag ∧ ∀ j ∈ p, (![p0, p1, p2] j) = true)) ≤
      (if p1 then 1 else 0) + 2 * (if p2 then 1 else 0) := by decide
  have hpred : ∀ j : Fin 3, ![decide (P 0), decide (P 1), decide (P 2)] j = true ↔ P j :=
    fun j ↦ by fin_cases j <;> simp
  let U : Finset (Sym2 (Fin 3)) := Finset.univ
  have hflt : U.filter (fun p ↦ ¬p.IsDiag ∧ ∀ j ∈ p, P j) =
      U.filter (fun p ↦ ¬p.IsDiag ∧
        ∀ j ∈ p, ![decide (P 0), decide (P 1), decide (P 2)] j = true) := by
    ext p; simp [hpred]
  rw [hflt]; simpa using hdec (decide (P 0)) (decide (P 1)) (decide (P 2))

/-- **Lindsey's theorem for the ternary Hamming cube**: for every dimension `n` and vertex subset
`A ⊆ Fin n → Fin 3`, `#((uniformHammingGraph n 3).internalEdgeFinset A) ≤`
`Nat.digitSumPrefix 3 A.card`. -/
theorem card_internalEdgeFinset_uniformHammingGraph_three_le (n : ℕ)
    (A : Finset (Fin n → Fin 3)) :
    #((uniformHammingGraph n 3).internalEdgeFinset A) ≤ Nat.digitSumPrefix 3 A.card := by
  induction n with
  | zero =>
    have hempty : (uniformHammingGraph 0 3).internalEdgeFinset A = ∅ := by
      ext e; induction e using Sym2.ind with | _ u v =>
      rw [mk_mem_internalEdgeFinset]
      exact iff_of_false (fun ⟨hadj, _⟩ ↦ hadj.ne (Subsingleton.elim u v))
        (Finset.notMem_empty _)
    simp [hempty]
  | succ n ih =>
    let cons3 (j : Fin 3) (x : Fin n → Fin 3) : Fin (n + 1) → Fin 3 :=
      @Fin.cons n (fun _ ↦ Fin 3) j x
    let slice (j : Fin 3) : Finset (Fin n → Fin 3) :=
      Finset.univ.filter (fun x ↦ cons3 j x ∈ A)
    have hcard_A : A.card = ∑ j : Fin 3, #(slice j) := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun y _ ↦ ⟨y 0, Fin.tail y⟩)
        (fun y hy ↦ by simp [slice, cons3, Fin.cons_self_tail, hy])
        (fun y₁ _ y₂ _ h ↦ ?_) ?_
      · rw [← Fin.cons_self_tail y₁, ← Fin.cons_self_tail y₂, (Sigma.mk.inj h).1,
          eq_of_heq (Sigma.mk.inj h).2]
      · rintro ⟨j, x⟩ hjx
        simp only [Finset.mem_sigma, Finset.mem_univ, slice, Finset.mem_filter, true_and] at hjx
        exact ⟨cons3 j x, hjx, by simp [cons3]⟩
    let sameZero (e : Sym2 (Fin (n + 1) → Fin 3)) : Prop := ∃ j : Fin 3, ∀ u ∈ e, u 0 = j
    let E_horiz := ((uniformHammingGraph (n + 1) 3).internalEdgeFinset A).filter sameZero
    let E_vert := ((uniformHammingGraph (n + 1) 3).internalEdgeFinset A).filter (¬sameZero ·)
    have hE_split :
        #((uniformHammingGraph (n + 1) 3).internalEdgeFinset A) = #E_horiz + #E_vert :=
      (Finset.card_filter_add_card_filter_not sameZero).symm
    have hsame_mk : ∀ u v : Fin (n + 1) → Fin 3, sameZero s(u, v) ↔ u 0 = v 0 :=
      fun u v ↦ by
        simp only [sameZero, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
        exact ⟨fun ⟨j, hu, hv⟩ ↦ hu.trans hv.symm, fun h ↦ ⟨u 0, rfl, h.symm⟩⟩
    have hhoriz_eq :
        #E_horiz = ∑ j : Fin 3, #((uniformHammingGraph n 3).internalEdgeFinset (slice j)) := by
      have hbi : E_horiz = Finset.univ.biUnion
          (fun j : Fin 3 ↦ ((uniformHammingGraph n 3).internalEdgeFinset (slice j)).image
            (Sym2.map (cons3 j))) := by
        ext e; induction e using Sym2.ind with | _ u v =>
        rw [Finset.mem_biUnion]
        simp only [E_horiz, Finset.mem_filter, mk_mem_internalEdgeFinset, hsame_mk,
          Finset.mem_univ, true_and, Finset.mem_image]
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨⟨k, hne, hother⟩, hu, hv⟩, huv0⟩
          have hk0 : k ≠ 0 := fun hk ↦ hne (hk ▸ huv0)
          obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hk0
          refine ⟨u 0, s(Fin.tail u, Fin.tail v), (mk_mem_internalEdgeFinset _).mpr
            ⟨⟨i, hne, fun i' hi' ↦ hother i'.succ (fun h ↦ hi' (Fin.succ_inj.mp h))⟩,
              by simp [slice, cons3, Fin.cons_self_tail, hu],
              by simp [slice, cons3, huv0, Fin.cons_self_tail, hv]⟩, ?_⟩
          change s(cons3 (u 0) (Fin.tail u), cons3 (u 0) (Fin.tail v)) = s(u, v)
          dsimp [cons3]; rw [Fin.cons_self_tail, huv0, Fin.cons_self_tail]
        · rintro ⟨j, e', he', heq⟩
          induction e' using Sym2.ind with | _ x₁ x₂ =>
          obtain ⟨⟨i, hne, hother⟩, hx₁, hx₂⟩ := (mk_mem_internalEdgeFinset _).mp he'
          simp only [slice, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
          have hadj' : (uniformHammingGraph (n + 1) 3).Adj (cons3 j x₁) (cons3 j x₂) :=
            ⟨i.succ, by simpa [cons3] using hne, fun k hk ↦ Fin.cases (fun _ ↦ rfl)
              (fun k' hk' ↦ by
                simpa [cons3] using hother k' (fun h ↦ hk' (congrArg Fin.succ h))) k hk⟩
          change s(cons3 j x₁, cons3 j x₂) = s(u, v) at heq
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨⟨hadj', hx₁, hx₂⟩, rfl⟩
          · exact ⟨⟨hadj'.symm, hx₂, hx₁⟩, rfl⟩
      rw [hbi, Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun j _ ↦ Finset.card_image_of_injective _
          (Sym2.map.injective fun x₁ x₂ h ↦ by simpa [cons3] using congrArg Fin.tail h)
      · intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; rintro e h₁ h₂
        obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp h₁
        obtain ⟨e₂, _, heq⟩ := Finset.mem_image.mp h₂
        induction e₁ using Sym2.ind with | _ x₁ y₁ =>
        induction e₂ using Sym2.ind with | _ x₂ y₂ =>
        change s(cons3 j₂ x₂, _) = s(cons3 j₁ x₁, _) at heq
        rcases Sym2.eq_iff.mp heq with ⟨h0, _⟩ | ⟨h0, _⟩ <;>
          exact hne (by simpa [cons3] using congrFun h0.symm 0)
    obtain ⟨σ, h21, h10⟩ := exists_fin_three_perm_anti (fun j ↦ #(slice j))
    have hcard_perm : A.card = #(slice (σ 0)) + #(slice (σ 1)) + #(slice (σ 2)) := by
      rw [hcard_A, ← Equiv.sum_comp σ, Fin.sum_univ_three]
    have hhoriz_perm : #E_horiz =
        #((uniformHammingGraph n 3).internalEdgeFinset (slice (σ 0))) +
        #((uniformHammingGraph n 3).internalEdgeFinset (slice (σ 1))) +
        #((uniformHammingGraph n 3).internalEdgeFinset (slice (σ 2))) := by
      rw [hhoriz_eq, ← Equiv.sum_comp σ, Fin.sum_univ_three]
    have hvert_le : #E_vert ≤ #(slice (σ 1)) + 2 * #(slice (σ 2)) := by
      let vertFiber (x : Fin n → Fin 3) : Finset (Sym2 (Fin 3)) :=
        (Finset.univ : Finset (Sym2 (Fin 3))).filter
          (fun p ↦ ¬p.IsDiag ∧ ∀ j ∈ p, x ∈ slice (σ j))
      let liftCons (x : Fin n → Fin 3) (j : Fin 3) : Fin (n + 1) → Fin 3 := cons3 (σ j) x
      have hbi_vert : E_vert = Finset.univ.biUnion
          (fun x : Fin n → Fin 3 ↦ (vertFiber x).image (Sym2.map (liftCons x))) := by
        ext e; induction e using Sym2.ind with | _ u v =>
        rw [Finset.mem_biUnion]
        simp only [E_vert, Finset.mem_filter, mk_mem_internalEdgeFinset, hsame_mk,
          Finset.mem_univ, true_and, Finset.mem_image]
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨⟨k, hne, hother⟩, hu, hv⟩, huv0⟩
          have hk0 : k = 0 := by_contra fun hk ↦ huv0 (hother 0 (Ne.symm hk))
          have htail_eq : Fin.tail u = Fin.tail v :=
            funext fun i ↦ hother i.succ (by rw [hk0]; exact Fin.succ_ne_zero i)
          refine ⟨Fin.tail u, s(σ.symm (u 0), σ.symm (v 0)), ?_, ?_⟩
          · simp only [vertFiber, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff]
            refine ⟨fun h ↦ huv0 (σ.symm.injective h), fun j hj ↦ ?_⟩
            rcases Sym2.mem_iff.mp hj with rfl | rfl
            · simp [slice, cons3, Fin.cons_self_tail, hu]
            · simp [slice, cons3, htail_eq, Fin.cons_self_tail, hv]
          · change s(liftCons (Fin.tail u) (σ.symm (u 0)),
              liftCons (Fin.tail u) (σ.symm (v 0))) = s(u, v)
            dsimp only [liftCons, cons3]
            rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Fin.cons_self_tail, htail_eq,
              Fin.cons_self_tail]
        · rintro ⟨x, p, hp, heq⟩
          induction p using Sym2.ind with | _ j₁ j₂ =>
          simp only [vertFiber, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff,
            Sym2.mem_iff, forall_eq_or_imp, forall_eq] at hp
          obtain ⟨hne_j, hx₁, hx₂⟩ := hp
          simp only [slice, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
          have hadj : (uniformHammingGraph (n + 1) 3).Adj (liftCons x j₁) (liftCons x j₂) := by
            refine ⟨0, by simpa [liftCons, cons3] using σ.injective.ne hne_j, fun k hk ↦ ?_⟩
            obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hk; simp [liftCons, cons3]
          change s(liftCons x j₁, liftCons x j₂) = s(u, v) at heq
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨⟨hadj, hx₁, hx₂⟩,
              by simpa [liftCons, cons3] using σ.injective.ne hne_j⟩
          · exact ⟨⟨hadj.symm, hx₂, hx₁⟩,
              by simpa [liftCons, cons3] using σ.injective.ne (Ne.symm hne_j)⟩
      rw [hbi_vert, Finset.card_biUnion]
      · have hsum_le :
            (∑ x : Fin n → Fin 3, #((vertFiber x).image (Sym2.map (liftCons x)))) ≤
              ∑ x : Fin n → Fin 3,
                ((if x ∈ slice (σ 1) then 1 else 0) +
                  2 * (if x ∈ slice (σ 2) then 1 else 0)) :=
          Finset.sum_le_sum fun x _ ↦ by
            rw [Finset.card_image_of_injective _ (Sym2.map.injective fun j₁ j₂ h ↦
              σ.injective (by simpa [liftCons, cons3] using congrFun h 0))]
            exact card_fin_three_pairs_le (fun j ↦ x ∈ slice (σ j))
        refine hsum_le.trans_eq ?_
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id,
          Finset.filter_mem_eq_inter, Finset.univ_inter]
      · intro x₁ _ x₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; rintro e h₁ h₂
        obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp h₁
        obtain ⟨p₂, _, heq⟩ := Finset.mem_image.mp h₂
        induction p₁ using Sym2.ind with | _ a₁ b₁ =>
        induction p₂ using Sym2.ind with | _ a₂ b₂ =>
        change s(liftCons x₂ a₂, _) = s(liftCons x₁ a₁, _) at heq
        rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;>
          exact hne (by simpa [liftCons, cons3] using congrArg Fin.tail h.symm)
    have hih0 := ih (slice (σ 0)); have hih1 := ih (slice (σ 1)); have hih2 := ih (slice (σ 2))
    have hsub := Nat.digitSumPrefix_three_subadditive h21 h10
    rw [hE_split, hhoriz_perm, hcard_perm]; linarith

/-- For `m ≤ 3 ^ n`, `SimpleGraph.hammingInitialSegment n 3 m` maximizes the number of internal
edges among all `m`-element subsets of `Fin n → Fin 3`, attaining `Nat.digitSumPrefix 3 m`. -/
theorem isGreatest_card_internalEdgeFinset_uniformHammingGraph_three {n m : ℕ}
    (hm : m ≤ 3 ^ n) :
    IsGreatest
      ((fun A : Finset (Fin n → Fin 3) ↦ #((uniformHammingGraph n 3).internalEdgeFinset A)) ''
        {A : Finset (Fin n → Fin 3) | A.card = m}) (Nat.digitSumPrefix 3 m) :=
  ⟨⟨hammingInitialSegment n 3 m, card_hammingInitialSegment_of_le hm,
    card_internalEdgeFinset_hammingInitialSegment (by decide) hm⟩,
    by rintro _ ⟨A, rfl, rfl⟩; exact card_internalEdgeFinset_uniformHammingGraph_three_le n A⟩

/-- Exact edge-isoperimetric profile of `SimpleGraph.uniformHammingGraph n 3`: for `m ≤ 3 ^ n`,
`(uniformHammingGraph n 3).minEdgeBoundaryCard m = 2 * (n * m - Nat.digitSumPrefix 3 m)`. -/
theorem minEdgeBoundaryCard_uniformHammingGraph_three {n m : ℕ} (hm : m ≤ 3 ^ n) :
    (uniformHammingGraph n 3).minEdgeBoundaryCard m = 2 * (n * m - Nat.digitSumPrefix 3 m) := by
  have hreg := isRegularOfDegree_uniformHammingGraph n 3
  have hmul2 : (2 * n) * m = 2 * (n * m) := Nat.mul_assoc 2 n m
  have hbd_init : #((uniformHammingGraph n 3).cutEdgeFinset (hammingInitialSegment n 3 m)) =
      2 * (n * m - Nat.digitSumPrefix 3 m) := by
    have hsum := hreg.two_mul_card_internalEdgeFinset_add_card_edgeBoundaryFinset
      (hammingInitialSegment n 3 m)
    rw [card_hammingInitialSegment_of_le hm,
      card_internalEdgeFinset_hammingInitialSegment (by decide) hm, hmul2] at hsum
    omega
  refine le_antisymm (hbd_init ▸ minEdgeBoundaryCard_le_card_edgeBoundaryFinset _
    (card_hammingInitialSegment_of_le hm)) ?_
  obtain ⟨A, hAm, hmin⟩ := exists_card_eq_and_card_edgeBoundaryFinset_eq
    (G := uniformHammingGraph n 3) (by simpa [Fintype.card_pi] using hm)
  have hsum := hreg.two_mul_card_internalEdgeFinset_add_card_edgeBoundaryFinset A
  have hlind := card_internalEdgeFinset_uniformHammingGraph_three_le n A
  rw [← hmin]; rw [hAm, hmul2] at hsum; rw [hAm] at hlind; omega

/-- First-difference identity for `minEdgeBoundaryCard` on `uniformHammingGraph n 3` (`m < 3 ^ n`):
`(uniformHammingGraph n 3).minEdgeBoundaryCard (m + 1) + 2 * (Nat.digits 3 m).sum =`
`(uniformHammingGraph n 3).minEdgeBoundaryCard m + 2 * n`. -/
theorem minEdgeBoundaryCard_uniformHammingGraph_three_succ {n m : ℕ} (hm : m < 3 ^ n) :
    (uniformHammingGraph n 3).minEdgeBoundaryCard (m + 1) + 2 * (Nat.digits 3 m).sum =
      (uniformHammingGraph n 3).minEdgeBoundaryCard m + 2 * n := by
  have hm1 : m + 1 ≤ 3 ^ n := hm
  have hle : ∀ k ≤ 3 ^ n, Nat.digitSumPrefix 3 k ≤ n * k := fun k hk ↦ by
    have hsum := (isRegularOfDegree_uniformHammingGraph n 3
      |>.two_mul_card_internalEdgeFinset_add_card_edgeBoundaryFinset (hammingInitialSegment n 3 k))
    rw [card_hammingInitialSegment_of_le hk,
      card_internalEdgeFinset_hammingInitialSegment (by decide) hk, Nat.mul_assoc] at hsum
    omega
  have hS_m := hle m hm.le; have hS_m1 := hle (m + 1) hm1
  rw [minEdgeBoundaryCard_uniformHammingGraph_three hm1,
    minEdgeBoundaryCard_uniformHammingGraph_three hm.le]
  have hsucc : Nat.digitSumPrefix 3 (m + 1) = Nat.digitSumPrefix 3 m + (Nat.digits 3 m).sum :=
    Nat.digitSumPrefix_succ 3 m
  have hmul : n * (m + 1) = n * m + n := Nat.mul_succ n m
  omega

/-- Integer first-difference formula for `minEdgeBoundaryCard` on `uniformHammingGraph n 3`. -/
theorem intCast_minEdgeBoundaryCard_uniformHammingGraph_three_succ_sub {n m : ℕ}
    (hm : m < 3 ^ n) :
    (((uniformHammingGraph n 3).minEdgeBoundaryCard (m + 1) : ℤ) -
      (uniformHammingGraph n 3).minEdgeBoundaryCard m) =
      2 * ((n : ℤ) - (Nat.digits 3 m).sum) := by
  have := minEdgeBoundaryCard_uniformHammingGraph_three_succ hm; omega

/-! ### Connectedness of Initial Segments and Complements, and Extra Edge Connectivity -/

private lemma connected_induce_of_update_const {n q : ℕ} {S : Set (Fin n → Fin q)} (d : Fin q)
    (hz : (fun _ : Fin n ↦ d) ∈ S)
    (hstep : ∀ x ∈ S, ∀ i : Fin n, x i ≠ d → Function.update x i d ∈ S) :
    ((uniformHammingGraph n q).induce S).Connected := by
  let z : Fin n → Fin q := fun _ ↦ d
  have hreach : ∀ (w : ℕ) (x : Fin n → Fin q) (hx : x ∈ S),
      #(Finset.univ.filter (fun i : Fin n ↦ x i ≠ d)) = w →
      ((uniformHammingGraph n q).induce S).Reachable ⟨x, hx⟩ ⟨z, hz⟩ := by
    intro w; induction w with
    | zero =>
      intro x hx hw
      have hxz : x = z := funext fun i ↦ by_contra fun hne ↦ by
        have hi : i ∈ Finset.univ.filter (fun j : Fin n ↦ x j ≠ d) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        exact absurd (Finset.card_pos.mpr ⟨i, hi⟩) (by omega)
      subst hxz; exact Reachable.rfl
    | succ w ih =>
      intro x hx hw
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (w.succ_pos.trans_eq hw.symm)
      have hxi : x i ≠ d := (Finset.mem_filter.mp hi).2
      let x' := Function.update x i d; have hx' : x' ∈ S := hstep x hx i hxi
      have hadj : ((uniformHammingGraph n q).induce S).Adj ⟨x, hx⟩ ⟨x', hx'⟩ :=
        adj_piHammingGraph_update x i hxi.symm
      have herase : Finset.univ.filter (fun j : Fin n ↦ x' j ≠ d) =
          (Finset.univ.filter (fun j : Fin n ↦ x j ≠ d)).erase i := by
        ext j; by_cases hji : j = i <;> simp [x', hji]
      exact hadj.reachable.trans (ih x' hx' (by rw [herase, Finset.card_erase_of_mem hi, hw]; rfl))
  let _ : Nonempty S := ⟨⟨z, hz⟩⟩
  exact ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ (hreach _ u hu rfl).trans (hreach _ v hv rfl).symm⟩

/-- For every nonzero `q` and `1 ≤ m`, the induced subgraph of
`SimpleGraph.uniformHammingGraph n q` on `SimpleGraph.hammingInitialSegment n q m` is connected. -/
theorem connected_induce_hammingInitialSegment {n q m : ℕ} [NeZero q] (hm : 1 ≤ m) :
    ((uniformHammingGraph n q).induce
      (hammingInitialSegment n q m : Set (Fin n → Fin q))).Connected := by
  refine connected_induce_of_update_const (0 : Fin q) ?_ fun x hx i _ ↦ ?_
  · change (0 : Fin n → Fin q) ∈ hammingInitialSegment n q m
    rwa [mem_hammingInitialSegment, hammingVertexLabel_zero]
  · rw [Finset.mem_coe, mem_hammingInitialSegment] at hx ⊢
    have hlbl := hammingVertexLabel_update_add x i 0
    rw [Fin.val_zero, zero_mul, add_zero] at hlbl; omega

/-- For every `q ≥ 2` and `m < q ^ n`, the induced subgraph of
`SimpleGraph.uniformHammingGraph n q` on `(SimpleGraph.hammingInitialSegment n q m)ᶜ` is
connected. -/
theorem connected_induce_compl_hammingInitialSegment {n q m : ℕ} (hq : 2 ≤ q)
    (hm : m < q ^ n) :
    ((uniformHammingGraph n q).induce
      (((hammingInitialSegment n q m)ᶜ : Finset (Fin n → Fin q)) :
        Set (Fin n → Fin q))).Connected := by
  let topDigit : Fin q := ⟨q - 1, by omega⟩
  have hzTop_lbl : hammingVertexLabel (fun _ : Fin n ↦ topDigit) + 1 = q ^ n := by
    have h1 : ∀ k : ℕ, (∑ i : Fin k, (q - 1) * q ^ (i : ℕ)) + 1 = q ^ k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Fin.sum_univ_castSucc, Fin.val_last]; simp only [Fin.val_castSucc]
        have hq1 : (q - 1) * q ^ k + q ^ k = q ^ (k + 1) := by
          rw [pow_succ', show (q - 1) * q ^ k + q ^ k = (q - 1 + 1) * q ^ k by ring,
            Nat.sub_add_cancel (by omega)]
        omega
    simpa [hammingVertexLabel_def, topDigit] using h1 n
  refine connected_induce_of_update_const topDigit ?_ fun x hx i _ ↦ ?_
  · rw [Finset.mem_coe, Finset.mem_compl, mem_hammingInitialSegment]; omega
  · rw [Finset.mem_coe, Finset.mem_compl, mem_hammingInitialSegment] at hx ⊢
    have hlbl := hammingVertexLabel_update_add x i topDigit
    have hle_mul : (x i : ℕ) * q ^ (i : ℕ) ≤ (topDigit : ℕ) * q ^ (i : ℕ) :=
      Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (x i).isLt)
    omega

/-- Exact formula for the `h`-extra edge connectivity of the ternary Hamming cube
`SimpleGraph.uniformHammingGraph n 3`: for every `1 ≤ h`,
`(uniformHammingGraph n 3).extraEdgeConnectivity h =`
`⨅ m ∈ Finset.Icc h (3 ^ n - h), ((uniformHammingGraph n 3).minEdgeBoundaryCard m : ℕ∞)`
(both sides equal `⊤` when `2 * h > 3 ^ n`). -/
theorem extraEdgeConnectivity_uniformHammingGraph_three {n h : ℕ} (hh : 1 ≤ h) :
    (uniformHammingGraph n 3).extraEdgeConnectivity h =
      ⨅ m ∈ Finset.Icc h (3 ^ n - h),
        (((uniformHammingGraph n 3).minEdgeBoundaryCard m : ℕ) : ℕ∞) := by
  have hcardV : Fintype.card (Fin n → Fin 3) = 3 ^ n := by simp [Fintype.card_pi]
  apply le_antisymm
  · refine le_iInf₂ fun m hm_mem ↦ ?_
    obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Icc.mp hm_mem
    have hm_lt : m < 3 ^ n := by omega
    let A := hammingInitialSegment n 3 m
    have hA_card : A.card = m := card_hammingInitialSegment_of_le hm_lt.le
    obtain ⟨hcut, henc⟩ := isExtraEdgeCut_edgeBoundaryFinset (G := uniformHammingGraph n 3) hh
      (A := A) (hA_card ▸ hm_lo) (by rw [hA_card, hcardV]; exact hm_hi)
      (connected_induce_hammingInitialSegment (hh.trans hm_lo))
      (connected_induce_compl_hammingInitialSegment (by decide) hm_lt)
    have hbd_eq : #((uniformHammingGraph n 3).cutEdgeFinset A) =
        (uniformHammingGraph n 3).minEdgeBoundaryCard m := by
      have hsum := (isRegularOfDegree_uniformHammingGraph n 3
        |>.two_mul_card_internalEdgeFinset_add_card_edgeBoundaryFinset A)
      rw [hA_card, card_internalEdgeFinset_hammingInitialSegment (by decide) hm_lt.le,
        Nat.mul_assoc] at hsum
      rw [minEdgeBoundaryCard_uniformHammingGraph_three hm_lt.le]; omega
    exact (extraEdgeConnectivity_le_encard _ hcut).trans_eq (henc.trans (congrArg Nat.cast hbd_eq))
  · have hconn := connected_uniformHammingGraph n (q := 3) (by decide)
    have hle := iInf_minEdgeBoundaryCard_le_extraEdgeConnectivity hconn h
    rwa [hcardV] at hle

/-- When `1 ≤ h` and `2 * h ≤ 3 ^ n`, the `h`-extra edge connectivity of
`SimpleGraph.uniformHammingGraph n 3` is finite (`≠ ⊤`). -/
theorem extraEdgeConnectivity_uniformHammingGraph_three_ne_top {n h : ℕ} (hh : 1 ≤ h)
    (h2 : 2 * h ≤ 3 ^ n) :
    (uniformHammingGraph n 3).extraEdgeConnectivity h ≠ ⊤ := by
  rw [extraEdgeConnectivity_uniformHammingGraph_three hh]
  exact ne_top_of_le_ne_top (WithTop.coe_ne_top)
    (iInf₂_le h (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))

/-! ### Nontriviality and Sharpness Witnesses -/

/-- Positive `[Nontrivial]` witness: on `uniformHammingGraph 2 3` (which has $9 \ge 2$ vertices),
the edge boundary of `hammingInitialSegment 2 3 3` is a $3$-extra edge cut of cardinality $6$. -/
theorem isExtraEdgeCut_uniformHammingGraph_two_three_witness :
    (uniformHammingGraph 2 3).IsExtraEdgeCut 3
      (((uniformHammingGraph 2 3).cutEdgeFinset (hammingInitialSegment 2 3 3) :
        Finset (Sym2 (Fin 2 → Fin 3))) : Set (Sym2 (Fin 2 → Fin 3))) ∧
      #((uniformHammingGraph 2 3).cutEdgeFinset (hammingInitialSegment 2 3 3)) = 6 := by
  have hcardV : Fintype.card (Fin 2 → Fin 3) = 9 := by simp [Fintype.card_pi]
  obtain ⟨hcut, -⟩ := isExtraEdgeCut_edgeBoundaryFinset (G := uniformHammingGraph 2 3) (h := 3)
    (by decide) (A := hammingInitialSegment 2 3 3)
    (by rw [card_hammingInitialSegment_of_le (by decide)])
    (by rw [card_hammingInitialSegment_of_le (by decide), hcardV]; decide)
    (connected_induce_hammingInitialSegment (by decide))
    (connected_induce_compl_hammingInitialSegment (by decide) (by decide))
  have hreg := (isRegularOfDegree_uniformHammingGraph 2 3
    |>.two_mul_card_internalEdgeFinset_add_card_edgeBoundaryFinset (hammingInitialSegment 2 3 3))
  rw [card_hammingInitialSegment_of_le (by decide),
    card_internalEdgeFinset_hammingInitialSegment (by decide) (by decide)] at hreg
  have : Nat.digitSumPrefix 3 3 = 3 := by decide
  exact ⟨hcut, by omega⟩

/-- Negative `[Nontrivial]` witness: the empty edge set is never an `h`-extra edge cut of
`uniformHammingGraph 2 3`. -/
theorem not_isExtraEdgeCut_empty_uniformHammingGraph_two_three (h : ℕ) :
    ¬(uniformHammingGraph 2 3).IsExtraEdgeCut h ∅ := fun ⟨_, hnot_conn, _⟩ ↦ by
  rw [deleteEdges_empty] at hnot_conn
  exact hnot_conn (connected_uniformHammingGraph 2 (q := 3) (by decide))

end HammingIsoperimetry
end SimpleGraph
