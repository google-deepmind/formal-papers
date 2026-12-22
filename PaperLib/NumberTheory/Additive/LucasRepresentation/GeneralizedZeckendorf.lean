module

public import PaperLib.NumberTheory.Additive.LucasRepresentation.PositiveRecurrence
public import Mathlib.Data.Nat.Fib.Zeckendorf

/-!
# Generalized Zeckendorf's Theorem for Positive Linear Recurrence Sequences

This module proves **Generalized Zeckendorf's Theorem** for Positive Linear Recurrence Sequences
(uniqueness of legal decompositions and the levelwise bijection `IsPLRS.intervalEquiv` onto
`Set.Ico (H n) (H (n + 1))` for any PLRR, and global existence and canonical decomposition
`plrsRep` under `2 ≤ E.order ∨ 2 ≤ paperCoeff E 1`), together with the shifted Fibonacci /
Zeckendorf specialization, the base-`B` positional specialization, and the degenerate `L = 1,
c₁ = 1` sharpness witness under standard Lean axioms.

## Main declarations

* `PaperLib.LinearRecurrence.IsPLRSRep.eq_of_evalSeq_eq`:
  uniqueness of legal PLRS decompositions for any Positive Linear Recurrence Relation.
* `PaperLib.LinearRecurrence.IsPLRS.exists_isPLRSRep_of_mem_Ico`,
  `PaperLib.LinearRecurrence.IsPLRS.intervalEquiv`:
  existence on `[H n, H (n + 1))` and the levelwise bijection from legal tuples of length `n` onto
  `Set.Ico (H n) (H (n + 1))` for any Positive Linear Recurrence Relation.
* `PaperLib.LinearRecurrence.IsPLRS.existsUnique_isPLRSRep`,
  `PaperLib.LinearRecurrence.plrsRep`, `PaperLib.LinearRecurrence.plrsRep_eq_iff`:
  global existence/uniqueness and the canonical legal PLRS decomposition of `N : ℕ` under
  `2 ≤ E.order ∨ 2 ≤ paperCoeff E 1`.
* `PaperLib.LinearRecurrence.fibRec`, `PaperLib.LinearRecurrence.fibIndices`,
  `PaperLib.LinearRecurrence.isZeckendorfRep_fibIndices`,
  `PaperLib.LinearRecurrence.fibIndices_plrsRep`,
  `PaperLib.LinearRecurrence.isPLRSRep_fibRec_iff`:
  the shifted Fibonacci PLRR and its exact correspondence with `Nat.zeckendorf`.
* `PaperLib.LinearRecurrence.baseRec`, `PaperLib.LinearRecurrence.evalSeq_baseRec`,
  `PaperLib.LinearRecurrence.isPLRSRep_baseRec_iff`:
  the base-`B` positional PLRR (`L = 1, c₁ = B`).
* `PaperLib.LinearRecurrence.isPLRR_ofPaperCoeffs_one`,
  `PaperLib.LinearRecurrence.plrsSeq_ofPaperCoeffs_one`,
  `PaperLib.LinearRecurrence.isPLRSRep_ofPaperCoeffs_one_iff`,
  `PaperLib.LinearRecurrence.not_exists_isPLRSRep_ofPaperCoeffs_one`:
  the degenerate `L = 1, c₁ = 1` witness establishing necessity of
  `2 ≤ E.order ∨ 2 ≤ paperCoeff E 1`.

## References

* Thomas C. Martinez, Steven J. Miller, Clayton Mizgerd, Chenyang Sun, *Generalizing
  Zeckendorf's Theorem to Homogeneous Linear Recurrences, I*, arXiv:2001.08455 (2020) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.LinearRecurrence

open _root_.LinearRecurrence

/-! ### Uniqueness, existence, and Generalized Zeckendorf's theorem -/

private theorem evalSeq_lt_of_prefix_mismatch {E : LinearRecurrence ℕ} [IsPLRR E] {H : ℕ → ℕ}
    (hH : IsPLRS E H) {u t w : List ℕ} {b c l : ℕ} (ht : IsPLRSRep E t) (hbc : b < c)
    (hlen : (b :: List.replicate l 0 ++ t).length = (c :: w).length) :
    evalSeq H (u ++ b :: List.replicate l 0 ++ t) < evalSeq H (u ++ c :: w) := by
  have ht_lt : evalSeq H t < H (l + t.length + 1) := lt_of_lt_of_le (ht.evalSeq_lt hH)
    (hH.monotoneOn (a := t.length + 1) (b := l + t.length + 1) (by simp) (by simp) (by omega))
  have hw_len : w.length + 1 = l + t.length + 1 := by
    simp only [List.cons_append, List.length_cons, List.length_append, List.length_replicate]
      at hlen; omega
  have hright : evalSeq H (b :: List.replicate l 0 ++ t) < evalSeq H (c :: w) := by
    simp only [List.cons_append, evalSeq_cons, evalSeq_replicate_zero_append, List.length_append,
      List.length_replicate, hw_len]
    have h1 : b * H (l + t.length + 1) + evalSeq H t < (b + 1) * H (l + t.length + 1) := by
      rw [Nat.add_one_mul]; exact Nat.add_lt_add_left ht_lt _
    exact lt_of_lt_of_le (lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hbc)) (Nat.le_add_right _ _)
  conv_lhs => rw [List.append_assoc]; rw [evalSeq_append]
  conv_rhs => rw [evalSeq_append]
  rw [hlen]; exact Nat.add_lt_add_left hright _

private theorem range_map_split (f : ℕ → ℕ) {p m : ℕ} (hpm : p < m) :
    (List.range m).map f =
      (List.range p).map f ++ f p :: (List.range (m - p - 1)).map (fun i ↦ f (p + 1 + i)) := by
  rw [show m = p + (1 + (m - p - 1)) by omega, List.range_add, List.map_append,
    List.range_add, List.map_append, List.map_map]
  simp [List.range_one]

private theorem evalSeq_cond1_ne_cond2 {E : LinearRecurrence ℕ} [IsPLRR E] {H : ℕ → ℕ}
    (hH : IsPLRS E H) {m p b0 l : ℕ} {t : List ℕ} (hb0 : b0 < paperCoeff E (p + 1))
    (ht : IsPLRSRep E t)
    (hlen : ((List.range m).map (fun i ↦ paperCoeff E (i + 1))).length =
      ((List.range p).map (fun i ↦ paperCoeff E (i + 1)) ++
        b0 :: List.replicate l 0 ++ t).length) :
    evalSeq H ((List.range p).map (fun i ↦ paperCoeff E (i + 1)) ++
        b0 :: List.replicate l 0 ++ t) <
      evalSeq H ((List.range m).map (fun i ↦ paperCoeff E (i + 1))) := by
  have hpm : p < m := by
    simp only [List.length_map, List.length_range, List.append_assoc, List.length_append,
      List.length_cons] at hlen; omega
  have hsplit := range_map_split (fun i ↦ paperCoeff E (i + 1)) hpm
  have hlen_tail : (b0 :: List.replicate l 0 ++ t).length =
      (paperCoeff E (p + 1) :: (List.range (m - p - 1)).map
        (fun i ↦ paperCoeff E (p + 1 + i + 1))).length := by
    have h1 := congrArg List.length hsplit
    simp only [List.length_append, List.length_map, List.length_range, List.length_cons]
      at hlen h1 ⊢; omega
  rw [hsplit]
  exact evalSeq_lt_of_prefix_mismatch hH
    (u := (List.range p).map (fun i ↦ paperCoeff E (i + 1))) ht hb0 hlen_tail

private theorem evalSeq_cond2_lt_of_prefix_lt {E : LinearRecurrence ℕ} [IsPLRR E] {H : ℕ → ℕ}
    (hH : IsPLRS E H) {p1 p2 b1 b2 l1 l2 : ℕ} {t1 t2 : List ℕ} (hp12 : p1 < p2)
    (hb1 : b1 < paperCoeff E (p1 + 1)) (ht1 : IsPLRSRep E t1)
    (hlen : ((List.range p1).map (fun i ↦ paperCoeff E (i + 1)) ++
        b1 :: List.replicate l1 0 ++ t1).length =
      ((List.range p2).map (fun i ↦ paperCoeff E (i + 1)) ++
        b2 :: List.replicate l2 0 ++ t2).length) :
    evalSeq H ((List.range p1).map (fun i ↦ paperCoeff E (i + 1)) ++
        b1 :: List.replicate l1 0 ++ t1) <
      evalSeq H ((List.range p2).map (fun i ↦ paperCoeff E (i + 1)) ++
        b2 :: List.replicate l2 0 ++ t2) := by
  have hsplit := range_map_split (fun i ↦ paperCoeff E (i + 1)) hp12
  have hrew : (List.range p2).map (fun i ↦ paperCoeff E (i + 1)) ++
      b2 :: List.replicate l2 0 ++ t2 =
      (List.range p1).map (fun i ↦ paperCoeff E (i + 1)) ++
        paperCoeff E (p1 + 1) :: ((List.range (p2 - p1 - 1)).map
          (fun i ↦ paperCoeff E (p1 + 1 + i + 1)) ++ b2 :: List.replicate l2 0 ++ t2) := by
    rw [hsplit]; simp [List.append_assoc]
  rw [hrew]
  have hlen_tail : (b1 :: List.replicate l1 0 ++ t1).length =
      (paperCoeff E (p1 + 1) :: ((List.range (p2 - p1 - 1)).map
        (fun i ↦ paperCoeff E (p1 + 1 + i + 1)) ++ b2 :: List.replicate l2 0 ++ t2)).length := by
    have h1 := congrArg List.length hsplit
    simp only [List.append_assoc, List.length_append, List.length_map, List.length_range,
      List.length_cons] at hlen h1 ⊢; omega
  exact evalSeq_lt_of_prefix_mismatch hH
    (u := (List.range p1).map (fun i ↦ paperCoeff E (i + 1))) ht1 hb1 hlen_tail

private theorem evalSeq_cond2_lt_of_val_lt {E : LinearRecurrence ℕ} [IsPLRR E] {H : ℕ → ℕ}
    (hH : IsPLRS E H) {p b1 b2 l1 l2 : ℕ} {t1 t2 : List ℕ} (hb12 : b1 < b2) (ht1 : IsPLRSRep E t1)
    (hlen : ((List.range p).map (fun i ↦ paperCoeff E (i + 1)) ++
        b1 :: List.replicate l1 0 ++ t1).length =
      ((List.range p).map (fun i ↦ paperCoeff E (i + 1)) ++
        b2 :: List.replicate l2 0 ++ t2).length) :
    evalSeq H ((List.range p).map (fun i ↦ paperCoeff E (i + 1)) ++
        b1 :: List.replicate l1 0 ++ t1) <
      evalSeq H ((List.range p).map (fun i ↦ paperCoeff E (i + 1)) ++
        b2 :: List.replicate l2 0 ++ t2) := by
  have hlen_tail : (b1 :: List.replicate l1 0 ++ t1).length =
      (b2 :: List.replicate l2 0 ++ t2).length := by
    simp only [List.append_assoc, List.length_append, List.length_map, List.length_range]
      at hlen ⊢; omega
  simpa [List.append_assoc] using evalSeq_lt_of_prefix_mismatch hH
    (u := (List.range p).map (fun i ↦ paperCoeff E (i + 1))) ht1 hb12 hlen_tail

/-- **Uniqueness of legal PLRS decompositions:** if `a` and `b` are legal decompositions for `E`
with `evalSeq H a = evalSeq H b`, then `a = b`. -/
theorem IsPLRSRep.eq_of_evalSeq_eq {E : LinearRecurrence ℕ} [IsPLRR E] {H : ℕ → ℕ}
    (hH : IsPLRS E H) :
    ∀ {n : ℕ} {a b : List ℕ}, a.length = n → IsPLRSRep E a → IsPLRSRep E b →
      evalSeq H a = evalSeq H b → a = b := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hlen_a ha hb heq
    have hlen_eq : a.length = b.length := ha.length_eq_of_evalSeq_eq hH hb heq
    cases ha with
    | nil =>
      cases hb with
      | nil => rfl
      | @cond1 _ hm1 _ _ =>
        simp only [List.length_nil, List.length_map, List.length_range] at hlen_eq; omega
      | cond2 => simp [List.append_assoc] at hlen_eq
    | @cond1 m hm1 hmL hc1 =>
      cases hb with
      | nil =>
        simp only [List.length_map, List.length_range, List.length_nil] at hlen_eq; omega
      | @cond1 m' _ _ _ =>
        have hmm : m = m' := by simpa using hlen_eq
        subst hmm; rfl
      | @cond2 p b0 l t _ hb0 _ ht =>
        exact absurd heq (evalSeq_cond1_ne_cond2 hH hb0 ht hlen_eq).ne'
    | @cond2 p1 b1 l1 t1 hp1 hb1 hpos1 ht1 =>
      cases hb with
      | nil => simp [List.append_assoc] at hlen_eq
      | @cond1 m' _ _ _ =>
        exact absurd heq (evalSeq_cond1_ne_cond2 hH hb1 ht1 hlen_eq.symm).ne
      | @cond2 p2 b2 l2 t2 hp2 hb2 hpos2 ht2 =>
        rcases lt_trichotomy p1 p2 with hp12 | rfl | hp21
        · exact absurd heq (evalSeq_cond2_lt_of_prefix_lt hH hp12 hb1 ht1 hlen_eq).ne
        · rcases lt_trichotomy b1 b2 with hb12 | rfl | hb21
          · exact absurd heq (evalSeq_cond2_lt_of_val_lt hH hb12 ht1 hlen_eq).ne
          · have hlen_tail : (b1 :: List.replicate l1 0 ++ t1).length =
                (b1 :: List.replicate l2 0 ++ t2).length := by
              simp only [List.append_assoc, List.length_append, List.length_map, List.length_range]
                at hlen_eq ⊢; omega
            conv at heq => lhs; rw [List.append_assoc, evalSeq_append]
            conv at heq => rhs; rw [List.append_assoc, evalSeq_append]
            rw [hlen_tail] at heq
            have hev_tail := Nat.add_left_cancel heq
            simp only [List.cons_append, evalSeq_cons, evalSeq_replicate_zero_append] at hev_tail
            have hlen_rep : (List.replicate l1 0 ++ t1).length =
                (List.replicate l2 0 ++ t2).length := by simpa using hlen_tail
            rw [hlen_rep] at hev_tail
            have ht1_len : t1.length < n := by
              simp only [List.append_assoc, List.length_append, List.length_cons] at hlen_a; omega
            have ht_eq : t1 = t2 :=
              ih t1.length ht1_len rfl ht1 ht2 (Nat.add_left_cancel hev_tail)
            subst ht_eq
            have hl_eq : l1 = l2 := by
              simp only [List.length_append, List.length_replicate] at hlen_rep; omega
            subst hl_eq; rfl
          · exact absurd heq.symm (evalSeq_cond2_lt_of_val_lt hH hb21 ht2 hlen_eq.symm).ne
        · exact absurd heq.symm (evalSeq_cond2_lt_of_prefix_lt hH hp21 hb2 ht2 hlen_eq.symm).ne

private def prefixRecSum (E : LinearRecurrence ℕ) (H : ℕ → ℕ) (n m : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 m, paperCoeff E i * H (n + 1 - i)

private theorem prefixRecSum_zero (E : LinearRecurrence ℕ) (H : ℕ → ℕ) (n : ℕ) :
    prefixRecSum E H n 0 = 0 := by simp [prefixRecSum]

private theorem prefixRecSum_succ (E : LinearRecurrence ℕ) (H : ℕ → ℕ) (n m : ℕ) :
    prefixRecSum E H n (m + 1) = prefixRecSum E H n m + paperCoeff E (m + 1) * H (n - m) := by
  simp [prefixRecSum, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]

private theorem prefixRecSum_mono (E : LinearRecurrence ℕ) (H : ℕ → ℕ) (n : ℕ) :
    Monotone (prefixRecSum E H n) := by
  intro a b hab; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with | zero => simp | succ k ihk =>
    exact (ihk (by omega)).trans (by rw [← Nat.add_assoc, prefixRecSum_succ]; omega)

private theorem exists_plrs_interval {E : LinearRecurrence ℕ} {H : ℕ → ℕ} (hH : IsPLRS E H)
    [IsPLRR E] (hdeg : 2 ≤ E.order ∨ 2 ≤ paperCoeff E 1) {r : ℕ} (hr_pos : 0 < r) :
    ∃ m, 1 ≤ m ∧ H m ≤ r ∧ r < H (m + 1) := by
  let m := (r + 1).findGreatest (fun k ↦ 1 ≤ k ∧ H k ≤ r)
  have hm_spec : 1 ≤ m ∧ H m ≤ r := Nat.findGreatest_spec (P := fun k ↦ 1 ≤ k ∧ H k ≤ r)
    (m := 1) (by omega) ⟨le_rfl, by simpa [hH.one_eq] using Nat.succ_le_of_lt hr_pos⟩
  have hm_lt : r < H (m + 1) := by
    by_contra hle
    have hself := hH.self_le hdeg (m + 1) (by omega)
    have := Nat.le_findGreatest (P := fun k ↦ 1 ≤ k ∧ H k ≤ r) (by omega : m + 1 ≤ r + 1)
      ⟨by omega, by omega⟩
    omega
  exact ⟨m, hm_spec.1, hm_spec.2, hm_lt⟩

/-- Any witness `H n < H (n + 1)` (`1 ≤ n`) rules out the constant `L = 1, c₁ = 1` case. -/
private theorem nondegenerate_of_lt_succ {E : LinearRecurrence ℕ} [IsPLRR E] {H : ℕ → ℕ}
    (hH : IsPLRS E H) {n : ℕ} (hn : 1 ≤ n) (hlt : H n < H (n + 1)) :
    2 ≤ E.order ∨ 2 ≤ paperCoeff E 1 := by
  by_contra h
  have hord_pos : 0 < E.order := IsPLRR.order_pos
  have hc1_pos : 0 < paperCoeff E 1 := IsPLRR.lead_pos
  have hord : E.order = 1 := by omega
  have hc1 : paperCoeff E 1 = 1 := by omega
  have hsol := (isSolution_iff_sum_paperCoeff E H).mp hH.isSolution (n - 1)
  rw [hord, show n - 1 + 1 + 1 = n + 1 by omega, Finset.Icc_self, Finset.sum_singleton, hc1,
    one_mul, show n + 1 - 1 = n by omega] at hsol
  omega

private theorem exists_isPLRSRep_of_mem_Ico_aux {E : LinearRecurrence ℕ} {H : ℕ → ℕ}
    (hH : IsPLRS E H) [IsPLRR E] (hdeg : 2 ≤ E.order ∨ 2 ≤ paperCoeff E 1) :
    ∀ {N n : ℕ}, 1 ≤ n → N ∈ Set.Ico (H n) (H (n + 1)) →
      ∃ a : List ℕ, IsPLRSRep E a ∧ a.length = n ∧ evalSeq H a = N := by
  have hc1 := IsPLRR.lead_pos (E := E)
  intro N; induction N using Nat.strongRecOn with
  | ind N ih =>
    intro n hn hN; rcases Set.mem_Ico.mp hN with ⟨hHn, hHn1⟩
    let kmax := min n E.order
    have hS0 := prefixRecSum_zero E H n
    have hSkmax : (n < E.order → H (n + 1) = prefixRecSum E H n kmax + 1) ∧
        (E.order ≤ n → H (n + 1) = prefixRecSum E H n kmax) := by
      constructor
      · intro hnL; have hk : kmax = n := min_eq_left hnL.le
        rw [hk, hH.init_rec n hn hnL]; rfl
      · intro hLn; have hk : kmax = E.order := min_eq_right hLn
        have hsol := (isSolution_iff_sum_paperCoeff E H).mp hH.isSolution (n - E.order)
        rw [show n - E.order + E.order + 1 = n + 1 by omega] at hsol; rw [hk, hsol]; rfl
    by_cases hfull : N = prefixRecSum E H n kmax
    · have hnL : n < E.order := by by_contra hLn; have := hSkmax.2 (by omega); omega
      refine ⟨(List.range n).map (fun i ↦ paperCoeff E (i + 1)),
        IsPLRSRep.cond1_of_isPLRR hn hnL, by simp, ?_⟩
      have hev := evalSeq_prefixCoeffs_append E H n []
      simp only [List.append_nil, List.length_nil, Nat.add_zero, evalSeq_nil] at hev
      have hk : kmax = n := min_eq_left hnL.le; rw [hev, hfull, hk]; rfl
    · have hN_lt_S : N < prefixRecSum E H n kmax := by
        rcases lt_or_ge n E.order with hnL | hLn
        · have := hSkmax.1 hnL; omega
        · have := hSkmax.2 hLn; omega
      let p := kmax.findGreatest (fun m ↦ prefixRecSum E H n m ≤ N)
      have hp_le_kmax : p ≤ kmax := Nat.findGreatest_le kmax
      have hp_spec : prefixRecSum E H n p ≤ N := Nat.findGreatest_spec
        (P := fun m ↦ prefixRecSum E H n m ≤ N) (m := 0) (Nat.zero_le _) (by omega)
      have hp_lt_kmax : p < kmax := by
        by_contra hge
        have hpeq : p = kmax := by omega
        have hspec_k : prefixRecSum E H n kmax ≤ N := hpeq ▸ hp_spec
        omega
      have hp_succ_gt : N < prefixRecSum E H n (p + 1) := by
        by_contra hle; have := Nat.le_findGreatest (P := fun m ↦ prefixRecSum E H n m ≤ N)
          (by omega : p + 1 ≤ kmax) (by omega); omega
      have hSp_succ := prefixRecSum_succ E H n p
      set D := N - prefixRecSum E H n p; have hnp_pos : 1 ≤ n - p := by omega
      have hHnp_pos : 0 < H (n - p) := hH.pos (n - p) hnp_pos
      set b := D / H (n - p); set r := D % H (n - p)
      have hb_lt : b < paperCoeff E (p + 1) := (Nat.div_lt_iff_lt_mul hHnp_pos).mpr (by omega)
      have hr_lt_H : r < H (n - p) := Nat.mod_lt D hHnp_pos
      have hdiv : b * H (n - p) + r = D := by
        simpa [b, r, mul_comm] using Nat.div_add_mod D (H (n - p))
      have hb_pos : p = 0 → 0 < b := fun hp0 ↦ by
        simp only [b, D, hp0, hS0, Nat.sub_zero]; exact Nat.div_pos hHn (hH.pos n hn)
      have hr_lt_N : r < N := by
        by_cases hp0 : p = 0
        · exact lt_of_lt_of_le (by simpa [hp0] using hr_lt_H) hHn
        · have hle1 : prefixRecSum E H n 1 ≤ prefixRecSum E H n p :=
            prefixRecSum_mono E H n (by omega)
          have hS1 : prefixRecSum E H n 1 = paperCoeff E 1 * H n := by simp [prefixRecSum_succ, hS0]
          have := Nat.mul_pos hc1 (hH.one_le hn)
          have hr_le_D : r ≤ D := hdiv ▸ Nat.le_add_left r (b * H (n - p))
          have : 0 < N := lt_of_lt_of_le (hH.pos n hn) hHn; omega
      have hsum_eq : ∑ k ∈ Finset.Icc 1 p, paperCoeff E k * H (p + (n - p) + 1 - k) =
          prefixRecSum E H n p := by refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 2; omega
      rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
      · set l := n - (p + 1)
        refine ⟨(List.range p).map (fun i ↦ paperCoeff E (i + 1)) ++
            b :: List.replicate l 0 ++ [],
          IsPLRSRep.cond2_of_isPLRR (by omega) hb_lt hb_pos IsPLRSRep.nil, ?_, ?_⟩
        · simp only [List.append_nil, List.length_append, List.length_map,
            List.length_range, List.length_cons, List.length_replicate, l]
          omega
        · rw [List.append_assoc, evalSeq_prefixCoeffs_append]
          simp only [List.append_nil, List.length_cons, List.length_replicate,
            evalSeq_cons, evalSeq_replicate_zero, add_zero]
          rw [show l + 1 = n - p by omega, hsum_eq, ← Nat.add_zero (b * H (n - p)), ← hr0, hdiv]
          exact Nat.add_sub_cancel' hp_spec
      · obtain ⟨m, hm1, hHm_le, hHm_lt⟩ := exists_plrs_interval hH hdeg hr_pos
        have hm_lt_np : m < n - p := by
          by_contra hge; have := hH.monotoneOn hnp_pos hm1 (by omega); omega
        obtain ⟨t, ht_rep, ht_len, ht_eval⟩ := ih r hr_lt_N hm1 ⟨hHm_le, hHm_lt⟩
        set l := n - p - 1 - m
        refine ⟨(List.range p).map (fun i ↦ paperCoeff E (i + 1)) ++
            b :: List.replicate l 0 ++ t,
          IsPLRSRep.cond2_of_isPLRR (by omega) hb_lt hb_pos ht_rep, ?_, ?_⟩
        · simp only [List.length_append, List.length_map, List.length_range,
            List.length_cons, List.length_replicate, l, ht_len]
          omega
        · rw [List.append_assoc, evalSeq_prefixCoeffs_append]
          simp only [List.cons_append, List.length_cons, List.length_append, List.length_replicate,
            evalSeq_cons, evalSeq_replicate_zero_append]
          rw [show l + t.length + 1 = n - p by omega, ht_eval, hsum_eq, hdiv]
          exact Nat.add_sub_cancel' hp_spec

/-- **Existence on `[H n, H (n + 1))`:** for any Positive Linear Recurrence Sequence, every
`N ∈ Set.Ico (H n) (H (n + 1))` (`1 ≤ n`) admits a legal PLRS decomposition of length `n`. -/
theorem IsPLRS.exists_isPLRSRep_of_mem_Ico {E : LinearRecurrence ℕ} {H : ℕ → ℕ}
    (hH : IsPLRS E H) [IsPLRR E] {N n : ℕ} (hn : 1 ≤ n) (hN : N ∈ Set.Ico (H n) (H (n + 1))) :
    ∃ a : List ℕ, IsPLRSRep E a ∧ a.length = n ∧ evalSeq H a = N :=
  exists_isPLRSRep_of_mem_Ico_aux hH (nondegenerate_of_lt_succ hH hn (lt_of_le_of_lt hN.1 hN.2))
    hn hN

/-- **Generalized Zeckendorf's theorem (existence and uniqueness):** assuming
`2 ≤ E.order ∨ 2 ≤ paperCoeff E 1`, every `N : ℕ` admits a unique legal PLRS decomposition. -/
theorem IsPLRS.existsUnique_isPLRSRep {E : LinearRecurrence ℕ} {H : ℕ → ℕ} (hH : IsPLRS E H)
    [IsPLRR E] (hdeg : 2 ≤ E.order ∨ 2 ≤ paperCoeff E 1) (N : ℕ) :
    ∃! a : List ℕ, IsPLRSRep E a ∧ evalSeq H a = N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · refine ⟨[], ⟨IsPLRSRep.nil, evalSeq_nil H⟩, ?_⟩
    rintro a ⟨ha, hev⟩; exact ha.eq_of_evalSeq_eq hH rfl IsPLRSRep.nil (by simp [hev])
  · obtain ⟨n, hn1, hHn_le, hHn_lt⟩ := exists_plrs_interval hH hdeg hN_pos
    obtain ⟨a, ha_rep, _, ha_eval⟩ := hH.exists_isPLRSRep_of_mem_Ico hn1 ⟨hHn_le, hHn_lt⟩
    refine ⟨a, ⟨ha_rep, ha_eval⟩, ?_⟩
    rintro b ⟨hb_rep, hb_eval⟩
    exact hb_rep.eq_of_evalSeq_eq hH rfl ha_rep (by rw [hb_eval, ha_eval])

/-- The canonical legal PLRS decomposition of `N : ℕ` for `E : LinearRecurrence ℕ`. -/
noncomputable def plrsRep (E : LinearRecurrence ℕ) (N : ℕ) : List ℕ := by
  classical
  exact if h : ∃ a : List ℕ, IsPLRSRep E a ∧ evalSeq (plrsSeq E) a = N then
    Classical.choose h
  else
    []

private theorem exists_plrsRep_witness {E : LinearRecurrence ℕ} [IsPLRR E]
    (hdeg : 2 ≤ E.order ∨ 2 ≤ paperCoeff E 1) (N : ℕ) :
    ∃ a : List ℕ, IsPLRSRep E a ∧ evalSeq (plrsSeq E) a = N := by
  have hex := (instIsPLRS_plrsSeq E).existsUnique_isPLRSRep hdeg N
  exact ⟨hex.choose, hex.choose_spec.1⟩

/-- When `N` admits no legal PLRS decomposition for `E`, `plrsRep E N` defaults to `[]`. -/
theorem plrsRep_of_not_exists {E : LinearRecurrence ℕ} {N : ℕ}
    (h : ¬ ∃ a : List ℕ, IsPLRSRep E a ∧ evalSeq (plrsSeq E) a = N) :
    plrsRep E N = [] := by
  classical
  simp [plrsRep, h]

/-- `plrsRep E N` is a legal PLRS decomposition whenever `IsPLRR E` and
`2 ≤ E.order ∨ 2 ≤ paperCoeff E 1`. -/
theorem isPLRSRep_plrsRep {E : LinearRecurrence ℕ} [IsPLRR E]
    (hdeg : 2 ≤ E.order ∨ 2 ≤ paperCoeff E 1) (N : ℕ) : IsPLRSRep E (plrsRep E N) := by
  classical
  have hex' := exists_plrsRep_witness hdeg N
  simp only [plrsRep, hex', ↓reduceDIte]
  exact (Classical.choose_spec hex').1

/-- Evaluating `plrsRep E N` against any `H` satisfying `IsPLRS E H` recovers `N`. -/
@[simp]
theorem evalSeq_plrsRep {E : LinearRecurrence ℕ} [IsPLRR E]
    (hdeg : 2 ≤ E.order ∨ 2 ≤ paperCoeff E 1) {H : ℕ → ℕ} (hH : IsPLRS E H) (N : ℕ) :
    evalSeq H (plrsRep E N) = N := by
  classical
  have hex' := exists_plrsRep_witness hdeg N
  rw [evalSeq_congr_pos (fun k hk ↦ hH.eq_plrsSeq k hk)]
  simp only [plrsRep, hex', ↓reduceDIte]
  exact (Classical.choose_spec hex').2

/-- `plrsRep E` recovers any legal list from its `evalSeq H` value. -/
@[simp]
theorem plrsRep_evalSeq {E : LinearRecurrence ℕ} [IsPLRR E]
    (hdeg : 2 ≤ E.order ∨ 2 ≤ paperCoeff E 1) {H : ℕ → ℕ} (hH : IsPLRS E H)
    {a : List ℕ} (ha : IsPLRSRep E a) : plrsRep E (evalSeq H a) = a :=
  (isPLRSRep_plrsRep hdeg _).eq_of_evalSeq_eq hH rfl ha (evalSeq_plrsRep hdeg hH _)

/-- Characterization of `plrsRep E N = a`. -/
theorem plrsRep_eq_iff {E : LinearRecurrence ℕ} [IsPLRR E]
    (hdeg : 2 ≤ E.order ∨ 2 ≤ paperCoeff E 1) {H : ℕ → ℕ} (hH : IsPLRS E H)
    {N : ℕ} {a : List ℕ} :
    plrsRep E N = a ↔ IsPLRSRep E a ∧ evalSeq H a = N :=
  ⟨by rintro rfl; exact ⟨isPLRSRep_plrsRep hdeg N, evalSeq_plrsRep hdeg hH N⟩,
   by rintro ⟨ha, rfl⟩; exact plrsRep_evalSeq hdeg hH ha⟩

/-- `plrsRep E 0 = []`. -/
@[simp]
theorem plrsRep_zero (E : LinearRecurrence ℕ) [IsPLRR E]
    (hdeg : 2 ≤ E.order ∨ 2 ≤ paperCoeff E 1) : plrsRep E 0 = [] :=
  (plrsRep_eq_iff hdeg (instIsPLRS_plrsSeq E)).mpr ⟨IsPLRSRep.nil, evalSeq_nil _⟩

/-- For `1 ≤ k`, the canonical decomposition of `H k` is `1 :: List.replicate (k - 1) 0`. -/
@[simp]
theorem plrsRep_plrs {E : LinearRecurrence ℕ} [IsPLRR E]
    (hdeg : 2 ≤ E.order ∨ 2 ≤ paperCoeff E 1) {H : ℕ → ℕ} (hH : IsPLRS E H)
    {k : ℕ} (hk : 1 ≤ k) : plrsRep E (H k) = 1 :: List.replicate (k - 1) 0 := by
  refine (plrsRep_eq_iff hdeg hH).mpr ⟨IsPLRSRep.one_cons_replicate_zero hdeg (k - 1), ?_⟩
  rw [evalSeq_one_cons_replicate_zero, Nat.sub_add_cancel hk]

/-- Any `N ∈ Set.Ico (H n) (H (n + 1))` (`1 ≤ n`) has canonical decomposition of length `n`. -/
theorem length_plrsRep {E : LinearRecurrence ℕ} [IsPLRR E] {H : ℕ → ℕ} (hH : IsPLRS E H)
    {n N : ℕ} (hn : 1 ≤ n) (hN : N ∈ Set.Ico (H n) (H (n + 1))) :
    (plrsRep E N).length = n := by
  have hdeg := nondegenerate_of_lt_succ hH hn (lt_of_le_of_lt hN.1 hN.2)
  obtain ⟨a, ha_rep, ha_len, ha_eval⟩ := hH.exists_isPLRSRep_of_mem_Ico hn hN
  rw [← ha_eval, plrsRep_evalSeq hdeg hH ha_rep, ha_len]

/-- **Levelwise Generalized Zeckendorf bijection:** for every `n ≥ 1`, `evalSeq H` restricts to a
bijection from legal lists of length `n` onto `Set.Ico (H n) (H (n + 1))`. -/
noncomputable def IsPLRS.intervalEquiv {E : LinearRecurrence ℕ} {H : ℕ → ℕ} (hH : IsPLRS E H)
    [IsPLRR E] {n : ℕ} (hn : 1 ≤ n) :
    {a : List ℕ // IsPLRSRep E a ∧ a.length = n} ≃ Set.Ico (H n) (H (n + 1)) where
  toFun a := ⟨evalSeq H a.val,
    ⟨by simpa [a.property.2] using a.property.1.le_evalSeq H (List.ne_nil_of_length_pos (by omega)),
     by simpa [a.property.2] using a.property.1.evalSeq_lt hH⟩⟩
  invFun y := ⟨plrsRep E y.val,
    ⟨isPLRSRep_plrsRep (nondegenerate_of_lt_succ hH hn
        (lt_of_le_of_lt y.property.1 y.property.2)) y.val,
     length_plrsRep hH hn y.property⟩⟩
  left_inv a := by
    have hlo : H n ≤ evalSeq H a.val := by
      simpa [a.property.2] using a.property.1.le_evalSeq H (List.ne_nil_of_length_pos (by omega))
    have hhi : evalSeq H a.val < H (n + 1) := by
        simpa [a.property.2] using a.property.1.evalSeq_lt hH
    exact Subtype.ext (plrsRep_evalSeq (nondegenerate_of_lt_succ hH hn (lt_of_le_of_lt hlo hhi))
      hH a.property.1)
  right_inv y := Subtype.ext
    (evalSeq_plrsRep (nondegenerate_of_lt_succ hH hn
        (lt_of_le_of_lt y.property.1 y.property.2)) hH y.val)

/-- Applying `IsPLRS.intervalEquiv` evaluates `evalSeq H` on the underlying list. -/
@[simp]
theorem IsPLRS.intervalEquiv_apply {E : LinearRecurrence ℕ} {H : ℕ → ℕ} (hH : IsPLRS E H)
    [IsPLRR E] {n : ℕ} (hn : 1 ≤ n) (a : {a : List ℕ // IsPLRSRep E a ∧ a.length = n}) :
    (hH.intervalEquiv hn a : ℕ) = evalSeq H a.val := by rfl

/-- Applying `(IsPLRS.intervalEquiv).symm` returns the canonical `plrsRep` list. -/
@[simp]
theorem IsPLRS.intervalEquiv_symm_apply {E : LinearRecurrence ℕ} {H : ℕ → ℕ} (hH : IsPLRS E H)
    [IsPLRR E] {n : ℕ} (hn : 1 ≤ n) (y : Set.Ico (H n) (H (n + 1))) :
    ((hH.intervalEquiv hn).symm y : List ℕ) = plrsRep E y.val := by rfl

/-! ### Fibonacci, base-`B`, and degenerate `L = 1, c₁ = 1` witnesses -/

/-- The Fibonacci PLRR `H_{n+1} = H_n + H_{n-1}` (`L = 2, c₁ = 1, c₂ = 1`). -/
def fibRec : LinearRecurrence ℕ :=
  ofPaperCoeffs 2 (fun k ↦ if k = 1 ∨ k = 2 then 1 else 0)

/-- Definitional specification of `PaperLib.LinearRecurrence.fibRec`. -/
theorem fibRec_def : fibRec = ofPaperCoeffs 2 (fun k ↦ if k = 1 ∨ k = 2 then 1 else 0) := by rfl

/-- The order of `fibRec` is `2`. -/
@[simp, grind =]
theorem fibRec_order : fibRec.order = 2 := by simp [fibRec_def]

/-- First paper coefficient of `fibRec`: `paperCoeff fibRec 1 = 1`. -/
@[simp, grind =]
theorem paperCoeff_fibRec_one : paperCoeff fibRec 1 = 1 := by simp [fibRec_def]

/-- Second paper coefficient of `fibRec`: `paperCoeff fibRec 2 = 1`. -/
@[simp, grind =]
theorem paperCoeff_fibRec_two : paperCoeff fibRec 2 = 1 := by simp [fibRec_def]

/-- `fibRec` is a Positive Linear Recurrence Relation. -/
instance instIsPLRR_fibRec : IsPLRR fibRec :=
  isPLRR_ofPaperCoeffs (by decide) (by decide) (by decide)

/-- The shifted Fibonacci sequence `n ↦ Nat.fib (n + 1)` is a PLRS for `fibRec`. -/
theorem isPLRS_fib : IsPLRS fibRec (fun n ↦ Nat.fib (n + 1)) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro n hn1 hnL
    have : fibRec.order = 2 := fibRec_order; obtain rfl : n = 1 := by omega
    simp [Nat.fib_add_two]
  · refine (isSolution_iff_sum_paperCoeff fibRec (fun n ↦ Nat.fib (n + 1))).mpr fun n ↦ ?_
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [fibRec_order, hIcc, Finset.sum_pair (by decide), paperCoeff_fibRec_one,
      paperCoeff_fibRec_two, one_mul, one_mul,
      show n + 2 + 1 - 1 = n + 2 by omega, show n + 2 + 1 - 2 = n + 1 by omega,
      show n + 2 + 1 + 1 = (n + 2) + 2 by omega, Nat.fib_add_two, add_comm]

/-- For every `n ≥ 1`, `plrsSeq fibRec n = Nat.fib (n + 1)`. -/
@[simp]
theorem plrsSeq_fibRec {n : ℕ} (hn : 1 ≤ n) : plrsSeq fibRec n = Nat.fib (n + 1) :=
  (isPLRS_fib.eq_plrsSeq n hn).symm

/-- Extract the descending list of Fibonacci indices `k ≥ 2` corresponding to `1` entries in a
coefficient tuple `a`. -/
def fibIndices : List ℕ → List ℕ
  | [] => []
  | x :: xs => if x = 1 then (xs.length + 2) :: fibIndices xs else fibIndices xs

/-- `fibIndices [] = []`. -/
@[simp, grind =]
theorem fibIndices_nil : fibIndices [] = [] := by rfl

/-- Cons step for `fibIndices`. -/
@[simp, grind =]
theorem fibIndices_cons (x : ℕ) (xs : List ℕ) :
    fibIndices (x :: xs) = if x = 1 then (xs.length + 2) :: fibIndices xs else fibIndices xs := by
  rfl

/-- Prepending zeros leaves `fibIndices` unchanged. -/
@[simp]
theorem fibIndices_replicate_zero_append (k : ℕ) (a : List ℕ) :
    fibIndices (List.replicate k 0 ++ a) = fibIndices a := by
  induction k with | zero => simp | succ k ih => simp [List.replicate_succ, ih]

private theorem fibRec_rep_cases {a : List ℕ} (ha : IsPLRSRep fibRec a) :
    a = [] ∨ a = [1] ∨ ∃ l t, IsPLRSRep fibRec t ∧ a = 1 :: 0 :: List.replicate l 0 ++ t := by
  cases ha with
  | nil => exact Or.inl rfl
  | @cond1 m hm1 hmL _ =>
    have : fibRec.order = 2 := fibRec_order; obtain rfl : m = 1 := by omega
    exact Or.inr (Or.inl (by simp))
  | @cond2 p b l t hp hb hpos ht =>
    have : fibRec.order = 2 := fibRec_order
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
    · have : paperCoeff fibRec (0 + 1) = 1 := paperCoeff_fibRec_one
      simp only [↓reduceIte] at hpos; omega
    · have : paperCoeff fibRec (1 + 1) = 1 := paperCoeff_fibRec_two
      obtain rfl : b = 0 := by omega
      exact Or.inr (Or.inr ⟨l, t, ht, by simp⟩)

private theorem head_fibIndices_of_ne_nil {a : List ℕ} (ha : IsPLRSRep fibRec a) (hne : a ≠ []) :
    (fibIndices a).head? = some (a.length + 1) := by
  rcases fibRec_rep_cases ha with rfl | rfl | ⟨l, t, _, rfl⟩
  · exact (hne rfl).elim
  · simp
  · simp [List.cons_append]

/-- Every legal PLRS tuple for `fibRec` maps under `fibIndices` to a valid Zeckendorf index
list. -/
theorem isZeckendorfRep_fibIndices {a : List ℕ} (ha : IsPLRSRep fibRec a) :
    (fibIndices a).IsZeckendorfRep := by
  have hrec : ∀ n a, a.length = n → IsPLRSRep fibRec a → (fibIndices a).IsZeckendorfRep := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a hlen ha
      rcases fibRec_rep_cases ha with rfl | rfl | ⟨l, t, ht, rfl⟩
      · simp
      · simp [List.IsZeckendorfRep]
      · have ht_len : t.length < n := by
          simp only [List.length_cons, List.length_append, List.length_replicate] at hlen; omega
        have iht := ih t.length ht_len t rfl ht
        simp only [List.cons_append, fibIndices_cons, ↓reduceIte, List.length_cons,
          List.length_append, List.length_replicate, fibIndices_replicate_zero_append]
        rw [List.IsZeckendorfRep, List.cons_append]
        refine iht.cons fun j hj ↦ ?_
        rcases eq_or_ne t [] with rfl | ht_ne
        · simp only [fibIndices_nil, List.nil_append, List.head?_cons,
            Option.mem_some_iff] at hj; subst hj; omega
        · have hhead := head_fibIndices_of_ne_nil ht ht_ne
          rw [List.head?_append, hhead] at hj
          have hj_eq : t.length + 1 = j := by simpa using hj
          subst hj_eq; omega
  exact hrec a.length a rfl ha

/-- `fibIndices` preserves evaluation:
`((fibIndices a).map Nat.fib).sum = evalSeq (plrsSeq fibRec) a`. -/
theorem sum_map_fib_fibIndices {a : List ℕ} (ha : IsPLRSRep fibRec a) :
    ((fibIndices a).map Nat.fib).sum = evalSeq (plrsSeq fibRec) a := by
  have hrec : ∀ n a, a.length = n → IsPLRSRep fibRec a →
      ((fibIndices a).map Nat.fib).sum = evalSeq (plrsSeq fibRec) a := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a hlen ha
      rcases fibRec_rep_cases ha with rfl | rfl | ⟨l, t, ht, rfl⟩
      · simp
      · simp
      · have ht_len : t.length < n := by
          simp only [List.length_cons, List.length_append, List.length_replicate] at hlen; omega
        have iht := ih t.length ht_len t rfl ht
        simp only [List.cons_append, fibIndices_cons, ↓reduceIte, show (0 = 1) ↔ False by decide,
          List.length_cons, List.length_append, List.length_replicate,
          fibIndices_replicate_zero_append, List.map_cons, List.sum_cons, evalSeq_cons,
          zero_mul, zero_add, evalSeq_replicate_zero_append, one_mul]
        rw [iht, plrsSeq_fibRec (by omega)]
  exact hrec a.length a rfl ha

/-- Evaluating a legal `fibRec` list and taking `Nat.zeckendorf` recovers `fibIndices a`. -/
theorem zeckendorf_evalSeq_fibRec {a : List ℕ} (ha : IsPLRSRep fibRec a) :
    Nat.zeckendorf (evalSeq (plrsSeq fibRec) a) = fibIndices a := by
  rw [← sum_map_fib_fibIndices ha]; exact Nat.zeckendorf_sum_fib (isZeckendorfRep_fibIndices ha)

/-- For every `N : ℕ`, `fibIndices (plrsRep fibRec N) = Nat.zeckendorf N`. -/
theorem fibIndices_plrsRep (N : ℕ) : fibIndices (plrsRep fibRec N) = Nat.zeckendorf N := by
  have hdeg : 2 ≤ fibRec.order ∨ 2 ≤ paperCoeff fibRec 1 := Or.inl (by simp)
  have hrep := isPLRSRep_plrsRep hdeg N
  have hev : evalSeq (plrsSeq fibRec) (plrsRep fibRec N) = N :=
    evalSeq_plrsRep hdeg (instIsPLRS_plrsSeq fibRec) N
  calc fibIndices (plrsRep fibRec N)
    _ = Nat.zeckendorf (evalSeq (plrsSeq fibRec) (plrsRep fibRec N)) :=
        (zeckendorf_evalSeq_fibRec hrep).symm
    _ = Nat.zeckendorf N := by rw [hev]

private theorem split_leading_zeros (xs : List ℕ) :
    ∃ l t, xs = List.replicate l 0 ++ t ∧
      (t = [] ∨ ∃ h : t ≠ [], 0 < t[0]'(List.length_pos_of_ne_nil h)) := by
  induction xs with
  | nil => exact ⟨0, [], rfl, Or.inl rfl⟩
  | cons y ys ih =>
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · obtain ⟨l, t, hEq, ht⟩ := ih; exact ⟨l + 1, t, by simp [List.replicate_succ, hEq], ht⟩
    · exact ⟨0, y :: ys, rfl, Or.inr ⟨List.cons_ne_nil y ys, hy⟩⟩

private theorem isChain_zero_mul_replicate (k : ℕ) {t : List ℕ}
    (ht : t.IsChain (fun x y ↦ x * y = 0)) :
    (List.replicate k 0 ++ t).IsChain (fun x y ↦ x * y = 0) := by
  induction k with
  | zero => simpa using ht
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    exact ih.isChain_cons fun _ ↦ zero_mul _

private theorem isChain_drop_replicate {R : ℕ → ℕ → Prop} (k : ℕ) {t : List ℕ}
    (h : (List.replicate k 0 ++ t).IsChain R) : t.IsChain R := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [List.replicate_succ, List.cons_append] at h; exact ih h.tail

/-- Characterization of legal decompositions for `fibRec`: `a = []`, or `a` starts with `1`,
has binary entries `≤ 1`, and has no adjacent `1`s (`a[i] * a[i + 1] = 0`). -/
theorem isPLRSRep_fibRec_iff {a : List ℕ} :
    IsPLRSRep fibRec a ↔
      a = [] ∨ (∀ h : a ≠ [], a[0]'(List.length_pos_of_ne_nil h) = 1) ∧
        (∀ x ∈ a, x ≤ 1) ∧ ∀ i, (hi : i + 1 < a.length) → a[i] * a[i + 1] = 0 := by
  have hchain_iff : ∀ l : List ℕ,
      (∀ i, (hi : i + 1 < l.length) → l[i] * l[i + 1] = 0) ↔ l.IsChain (fun x y ↦ x * y = 0) :=
    fun l ↦ (List.isChain_iff_getElem (R := fun x y ↦ x * y = 0)).symm
  rw [hchain_iff a]
  constructor
  · intro ha
    have hrec : ∀ n a, a.length = n → IsPLRSRep fibRec a →
        a = [] ∨ (∀ h : a ≠ [], a[0]'(List.length_pos_of_ne_nil h) = 1) ∧
          (∀ x ∈ a, x ≤ 1) ∧ a.IsChain (fun x y ↦ x * y = 0) := by
      intro n; induction n using Nat.strongRecOn with
      | ind n ih =>
        intro a hlen ha
        rcases fibRec_rep_cases ha with rfl | rfl | ⟨l, t, ht, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨fun _ ↦ rfl, by simp, List.IsChain.singleton 1⟩
        · have ht_len : t.length < n := by
            simp only [List.cons_append, List.length_cons, List.length_append,
              List.length_replicate] at hlen; omega
          have iht := ih t.length ht_len t rfl ht
          refine Or.inr ⟨fun _ ↦ by simp [List.cons_append], fun x hx ↦ ?_, ?_⟩
          · simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_replicate] at hx
            rcases hx with rfl | rfl | ⟨_, rfl⟩ | hxt
            · exact le_rfl
            · exact Nat.zero_le 1
            · exact Nat.zero_le 1
            · rcases iht with rfl | ⟨_, ht_le, _⟩
              · simp at hxt
              · exact ht_le x hxt
          · have ht_chain : t.IsChain (fun x y ↦ x * y = 0) := by
              rcases iht with rfl | ⟨_, _, hc⟩
              · exact List.IsChain.nil
              · exact hc
            have hrep := isChain_zero_mul_replicate (l + 1) ht_chain
            rw [List.cons_append, List.cons_append, ← List.cons_append, ← List.replicate_succ]
            exact hrep.isChain_cons fun _ ↦ one_mul _
    exact hrec a.length a rfl ha
  · rintro (rfl | ⟨hhead, hle, hchain⟩)
    · exact IsPLRSRep.nil
    · have hrec : ∀ n a, a.length = n →
          (∀ h : a ≠ [], a[0]'(List.length_pos_of_ne_nil h) = 1) →
          (∀ x ∈ a, x ≤ 1) → a.IsChain (fun x y ↦ x * y = 0) → IsPLRSRep fibRec a := by
        intro n; induction n using Nat.strongRecOn with
        | ind n ih =>
          intro a hlen hhead hle hchain; cases a with
          | nil => exact IsPLRSRep.nil
          | cons x xs =>
            have hx1 : x = 1 := hhead (List.cons_ne_nil x xs)
            subst hx1
            cases xs with
            | nil =>
              have h1 : ([1] : List ℕ) =
                  (List.range 1).map (fun i ↦ paperCoeff fibRec (i + 1)) := by simp
              rw [h1]; exact IsPLRSRep.cond1_of_isPLRR le_rfl (by simp)
            | cons y ys =>
              have hy0 : y = 0 := by simpa using (List.isChain_cons_cons.mp hchain).1
              subst hy0; obtain ⟨l, t, hys, ht_case⟩ := split_leading_zeros ys
              have ht_len : t.length < n := by
                have : ys.length = l + t.length := by simp [hys]
                simp only [List.length_cons] at hlen; omega
              have ht_chain := isChain_drop_replicate l (hys ▸ hchain.tail.tail)
              have ht_head : ∀ h : t ≠ [], t[0]'(List.length_pos_of_ne_nil h) = 1 := fun ht_ne ↦ by
                rcases ht_case with rfl | ⟨_, _⟩
                · exact (ht_ne rfl).elim
                · have := hle (t[0]'(List.length_pos_of_ne_nil ht_ne))
                    (List.mem_cons_of_mem 1 (List.mem_cons_of_mem 0
                      (by simp [hys, List.getElem_mem]))); omega
              have ht_le : ∀ z ∈ t, z ≤ 1 := fun z hz ↦
                hle z (List.mem_cons_of_mem 1 (List.mem_cons_of_mem 0 (by simp [hys, hz])))
              have ht_rep := ih t.length ht_len t rfl ht_head ht_le ht_chain
              have hcond := IsPLRSRep.cond2_of_isPLRR (E := fibRec) (p := 1) (b := 0) (l := l)
                (t := t) (by simp) (by simp) (fun h0 ↦ by omega) ht_rep
              have hmap : (List.range 1).map (fun i ↦ paperCoeff fibRec (i + 1)) = [1] := by
                simp
              rw [hmap] at hcond; simpa [List.cons_append, hys] using hcond
      exact hrec a.length a rfl hhead hle hchain

/-- The base-`B` PLRR `H_{n+1} = B * H_n` (`L = 1, c₁ = B`). -/
def baseRec (B : ℕ) : LinearRecurrence ℕ := ofPaperCoeffs 1 (fun _ ↦ B)

/-- Definitional specification of `PaperLib.LinearRecurrence.baseRec`. -/
theorem baseRec_def (B : ℕ) : baseRec B = ofPaperCoeffs 1 (fun _ ↦ B) := by rfl

/-- The order of `baseRec B` is `1`. -/
@[simp, grind =]
theorem baseRec_order (B : ℕ) : (baseRec B).order = 1 := by simp [baseRec_def]

/-- First paper coefficient of `baseRec B`: `paperCoeff (baseRec B) 1 = B`. -/
@[simp, grind =]
theorem paperCoeff_baseRec_one (B : ℕ) : paperCoeff (baseRec B) 1 = B := by simp [baseRec_def]

/-- `baseRec B` is a PLRR whenever `1 ≤ B`. -/
theorem isPLRR_baseRec {B : ℕ} (hB : 1 ≤ B) : IsPLRR (baseRec B) :=
  isPLRR_ofPaperCoeffs Nat.zero_lt_one hB hB

/-- `n ↦ B ^ (n - 1)` is a PLRS for `baseRec B`. -/
theorem isPLRS_baseRec (B : ℕ) : IsPLRS (baseRec B) (fun n ↦ B ^ (n - 1)) := by
  refine ⟨rfl, fun n hn1 hnL ↦ by rw [baseRec_order] at hnL; omega, ?_⟩
  refine (isSolution_iff_sum_paperCoeff (baseRec B) (fun n ↦ B ^ (n - 1))).mpr fun n ↦ ?_
  simp [Finset.Icc_self, pow_succ']

/-- For every `n ≥ 1`, `plrsSeq (baseRec B) n = B ^ (n - 1)`. -/
@[simp]
theorem plrsSeq_baseRec (B : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    plrsSeq (baseRec B) n = B ^ (n - 1) :=
  ((isPLRS_baseRec B).eq_plrsSeq n hn).symm

/-- Evaluation against `plrsSeq (baseRec B)` gives the base-`B` positional sum. -/
theorem evalSeq_baseRec (B : ℕ) (a : List ℕ) :
    evalSeq (plrsSeq (baseRec B)) a = ∑ i : Fin a.length, a[i] * B ^ (a.length - 1 - i.val) := by
  rw [evalSeq_eq_sum_fin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := i.isLt
  rw [plrsSeq_baseRec B (by omega)]
  congr 2; omega

/-- Characterization of legal decompositions for `baseRec B` (`2 ≤ B`): either `a = []`, or every
entry is `< B` and `0 < a[0]`. -/
theorem isPLRSRep_baseRec_iff {B : ℕ} (hB : 2 ≤ B) {a : List ℕ} :
    IsPLRSRep (baseRec B) a ↔
      a = [] ∨ (∀ x ∈ a, x < B) ∧ ∀ h : a ≠ [], 0 < a[0]'(List.length_pos_of_ne_nil h) := by
  have : IsPLRR (baseRec B) := isPLRR_baseRec (by omega)
  constructor
  · intro ha; induction ha with
    | nil => exact Or.inl rfl
    | @cond1 m hm1 hmL _ => have : (baseRec B).order = 1 := baseRec_order B; omega
    | @cond2 p b l t hp hb hpos ht ih =>
      have : (baseRec B).order = 1 := baseRec_order B
      have hp0 : p = 0 := by omega
      subst hp0
      have hb_lt : b < B := by simpa using hb
      have hb_pos : 0 < b := by simpa using hpos
      refine Or.inr ⟨fun x hx ↦ ?_, fun _ ↦ by simpa using hb_pos⟩
      simp only [List.range_zero, List.map_nil, List.nil_append, List.mem_cons,
        List.mem_append, List.mem_replicate] at hx
      rcases hx with (rfl | ⟨_, rfl⟩) | hxt
      · exact hb_lt
      · omega
      · rcases ih with rfl | ⟨ht_lt, _⟩
        · simp at hxt
        · exact ht_lt x hxt
  · rintro (rfl | ⟨hlt, hhead⟩)
    · exact IsPLRSRep.nil
    · have hrec : ∀ n a, a.length = n → (∀ x ∈ a, x < B) →
          (∀ h : a ≠ [], 0 < a[0]'(List.length_pos_of_ne_nil h)) → IsPLRSRep (baseRec B) a := by
        intro n; induction n using Nat.strongRecOn with
        | ind n ihn =>
          intro a hlen ha_lt ha_pos; cases a with
          | nil => exact IsPLRSRep.nil
          | cons b xs =>
            have hb_lt : b < B := ha_lt b List.mem_cons_self
            have hb_pos : 0 < b := ha_pos (List.cons_ne_nil b xs)
            obtain ⟨l, t, hxs, ht_case⟩ := split_leading_zeros xs
            have ht_len : t.length < n := by
              have : xs.length = l + t.length := by simp [hxs]
              simp only [List.length_cons] at hlen; omega
            have ht_lt : ∀ x ∈ t, x < B := fun x hx ↦
              ha_lt x (List.mem_cons_of_mem b (by simp [hxs, hx]))
            have ht_pos : ∀ h : t ≠ [], 0 < t[0]'(List.length_pos_of_ne_nil h) := fun ht_ne ↦ by
              rcases ht_case with rfl | ⟨_, ht0⟩; exacts [(ht_ne rfl).elim, ht0]
            have ht_rep := ihn t.length ht_len t rfl ht_lt ht_pos
            simpa [hxs] using IsPLRSRep.cond2_of_isPLRR (E := baseRec B) (p := 0) (b := b)
              (l := l) (t := t) (by simp) (by simpa using hb_lt)
              (fun _ ↦ hb_pos) ht_rep
      exact hrec a.length a rfl hlt hhead

/-- Degenerate `L = 1, c₁ = 1` witness: `ofPaperCoeffs 1 (fun _ ↦ 1)` is a valid PLRR. -/
theorem isPLRR_ofPaperCoeffs_one : IsPLRR (ofPaperCoeffs 1 (fun _ ↦ 1)) :=
  baseRec_def 1 ▸ isPLRR_baseRec le_rfl

/-- For the degenerate recurrence `L = 1, c₁ = 1`, `plrsSeq = 1` for all `n ≥ 1`. -/
@[simp]
theorem plrsSeq_ofPaperCoeffs_one {n : ℕ} (hn : 1 ≤ n) :
    plrsSeq (ofPaperCoeffs 1 (fun _ ↦ 1)) n = 1 := by
  rw [← baseRec_def 1, plrsSeq_baseRec 1 hn, one_pow]

/-- For the degenerate recurrence `L = 1, c₁ = 1`, the empty list is the sole legal tuple. -/
@[simp]
theorem isPLRSRep_ofPaperCoeffs_one_iff {a : List ℕ} :
    IsPLRSRep (ofPaperCoeffs 1 (fun _ ↦ 1)) a ↔ a = [] := by
  refine ⟨fun ha ↦ ?_, by rintro rfl; exact IsPLRSRep.nil⟩
  cases ha with
  | nil => rfl
  | @cond1 m hm1 hmL _ =>
    have : (ofPaperCoeffs 1 (fun _ ↦ 1)).order = 1 := ofPaperCoeffs_order 1 _
    omega
  | @cond2 p b l t hp hb hpos ht =>
    have : (ofPaperCoeffs 1 (fun _ ↦ 1)).order = 1 := ofPaperCoeffs_order 1 _
    have hp0 : p = 0 := by omega
    subst hp0
    have : paperCoeff (ofPaperCoeffs 1 (fun _ ↦ 1)) (0 + 1) = 1 := by simp
    simp only [↓reduceIte] at hpos; omega

/-- Sharpness of non-degeneracy: for `L = 1, c₁ = 1`, no legal list evaluates to `1`. -/
theorem not_exists_isPLRSRep_ofPaperCoeffs_one :
    ¬ ∃ a : List ℕ, IsPLRSRep (ofPaperCoeffs 1 (fun _ ↦ 1)) a ∧
      evalSeq (plrsSeq (ofPaperCoeffs 1 (fun _ ↦ 1))) a = 1 := by
  rintro ⟨a, ha, hev⟩; rw [isPLRSRep_ofPaperCoeffs_one_iff] at ha; subst ha; simp at hev

end PaperLib.LinearRecurrence
