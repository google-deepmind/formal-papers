module

public import PaperLib.Combinatorics.Words.DeBruijn
public import Mathlib.Order.Lattice.Nat

import Mathlib.Data.Set.Finite.List

/-!
# Factor-Unavoidable Sets, Martin De Bruijn Words, and the Evdokimov–Kitaev Theorem

This module develops factor-set avoidance (`List.AvoidsFactorSet`), factor-unavoidable sets
(`List.IsFactorUnavoidableSet`), Martin's greedy construction of Hamiltonian de Bruijn words
(`List.exists_deBruijn_word`) of order `k ≥ 1` over any nonempty finite alphabet, and the
Evdokimov–Kitaev theorem showing that the extremal factor-avoidance length
`List.maxFactorAvoidanceLength α n` over a nonempty finite alphabet `α` for uniform factor length
`n ≥ 1` equals `Fintype.card α ^ (n - 1) + n - 2`.

## Main declarations

- `List.AvoidsFactorSet`, `List.IsFactorUnavoidableSet`, `List.maxFactorAvoidanceLength`:
  factor avoidance of a set of words, finiteness of the set of avoiding words, and the extremal
  length `L_w(n)` of a word avoiding some factor-unavoidable set of uniform length `n`.
- `List.exists_deBruijn_word`:
  Martin's greedy construction of a word of length `Fintype.card α ^ k + k - 1` whose sliding
  windows visit every vertex of `DeBruijnVertex α k` without repetition (`k ≥ 1`).
- `List.length_le_of_avoidsFactorSet_of_isFactorUnavoidableSet`,
  `List.exists_isFactorUnavoidableSet_and_word_of_length`,
  `List.maxFactorAvoidanceLength_eq`:
  upper bound, extremal attainment witness, and exact Evdokimov–Kitaev formula
  `maxFactorAvoidanceLength α n = Fintype.card α ^ (n - 1) + n - 2`.

## References

* El-Mehdi Mehiri, Mohammed L. Nadji, *The Power Contamination Problem on Grids Revisited:
  Optimality, Combinatorics, and Links to Integer Sequences*, arXiv:2509.12756 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace List

section FactorAvoidanceDefs

variable {α : Type*}

/-- A finite word `w : List α` avoids a factor set `S : Set (List α)` if no word `u ∈ S` occurs
as a contiguous factor (infix) of `w`. -/
def AvoidsFactorSet (S : Set (List α)) (w : List α) : Prop :=
  ∀ u ∈ S, ¬ u <:+: w

/-- Definitional unfolding of `AvoidsFactorSet S w`: no word in `S` is an infix of `w`. -/
@[simp, grind =] lemma avoidsFactorSet_iff {S : Set (List α)} {w : List α} :
    AvoidsFactorSet S w ↔ ∀ u ∈ S, ¬ u <:+: w := Iff.rfl

/-- Antitonicity of `AvoidsFactorSet`: if `S ⊆ T` and `w` avoids `T`, then `w` avoids `S`. -/
lemma AvoidsFactorSet.anti {S T : Set (List α)} (hST : S ⊆ T) {w : List α}
    (hw : AvoidsFactorSet T w) : AvoidsFactorSet S w :=
  fun u hu ↦ hw u (hST hu)

/-- Factor closure of `AvoidsFactorSet`: if `v` is an infix of `w` and `w` avoids `S`, then `v`
avoids `S`. -/
lemma AvoidsFactorSet.of_infix {S : Set (List α)} {v w : List α}
    (hvw : v <:+: w) (hw : AvoidsFactorSet S w) : AvoidsFactorSet S v :=
  fun u hu huv ↦ hw u hu (huv.trans hvw)

/-- Non-vacuity witness: `[0, 1]` over `Fin 2` avoids `{[0, 0], [1, 1]}`. -/
lemma avoidsFactorSet_pair_zero_one :
    AvoidsFactorSet ({([0, 0] : List (Fin 2)), [1, 1]} : Set (List (Fin 2))) [0, 1] := by
  rintro u (rfl | rfl) ⟨l, r, hlr⟩ <;>
    · have hlen := congrArg length hlr
      simp only [length_append, length_cons, length_nil] at hlen
      obtain rfl := eq_nil_of_length_eq_zero (show l.length = 0 by omega)
      obtain rfl := eq_nil_of_length_eq_zero (show r.length = 0 by omega)
      simp only [nil_append, append_nil] at hlr
      exact absurd hlr (by decide)

/-- Non-tautology witness: `[0, 0]` over `Fin 2` does not avoid `{[0, 0], [1, 1]}`. -/
lemma not_avoidsFactorSet_pair_zero_zero :
    ¬ AvoidsFactorSet ({([0, 0] : List (Fin 2)), [1, 1]} : Set (List (Fin 2))) [0, 0] :=
  fun h ↦ h [0, 0] (Or.inl rfl) (infix_refl _)

/-- A set of words `S : Set (List α)` is factor-unavoidable over `α` if only finitely many finite
words `w : List α` avoid `S`. -/
def IsFactorUnavoidableSet (S : Set (List α)) : Prop :=
  { w : List α | AvoidsFactorSet S w }.Finite

/-- Definitional unfolding of `IsFactorUnavoidableSet S`: the set of words avoiding `S` is finite.
-/
@[simp, grind =] lemma isFactorUnavoidableSet_iff {S : Set (List α)} :
    IsFactorUnavoidableSet S ↔ { w : List α | AvoidsFactorSet S w }.Finite := Iff.rfl

private lemma isFactorUnavoidableSet_length_eq_one (α : Type*) :
    IsFactorUnavoidableSet { u : List α | u.length = 1 } := by
  refine Set.Finite.subset (Set.finite_singleton ([] : List α)) fun w hw ↦ ?_
  rcases w with _ | ⟨a, rest⟩
  · exact Set.mem_singleton []
  · exact (hw [a] rfl ⟨[], rest, rfl⟩).elim

private lemma not_isFactorUnavoidableSet_of_avoids_replicate {S : Set (List α)} (a : α)
    (hav : ∀ m : ℕ, AvoidsFactorSet S (replicate m a)) :
    ¬ IsFactorUnavoidableSet S := by
  intro hfin
  have hinj : Function.Injective (fun m : ℕ ↦ replicate m a) := fun _ _ heq ↦ by
    simpa only [length_replicate] using congrArg length heq
  exact Set.infinite_range_of_injective hinj (hfin.subset (by rintro _ ⟨m, rfl⟩; exact hav m))

/-- Non-vacuity witness: `{u : List (Fin 2) | u.length = 1}` is factor-unavoidable over `Fin 2`. -/
lemma isFactorUnavoidableSet_singletons :
    IsFactorUnavoidableSet { u : List (Fin 2) | u.length = 1 } :=
  isFactorUnavoidableSet_length_eq_one (Fin 2)

/-- Non-tautology witness: `{[0]}` over `Fin 2` is not factor-unavoidable. -/
lemma not_isFactorUnavoidableSet_singleton_zero :
    ¬ IsFactorUnavoidableSet ({([0] : List (Fin 2))} : Set (List (Fin 2))) := by
  refine not_isFactorUnavoidableSet_of_avoids_replicate (1 : Fin 2) ?_
  rintro m u rfl ⟨l, r, hlr⟩
  have hmem : (0 : Fin 2) ∈ replicate m (1 : Fin 2) := by
    rw [← hlr]; simp only [mem_append, mem_singleton, true_or, or_true]
  exact absurd (mem_replicate.mp hmem).2 (by decide)

end FactorAvoidanceDefs

section FactorAvoidanceUpperBound

variable {α : Type*}

private lemma exists_cycle_split_of_not_nodup {V : Type*} {W : List V} (hnd : ¬ W.Nodup) :
    ∃ (u : V) (P C Q : List V), W = P ++ u :: C ++ u :: Q := by
  induction W with
  | nil => exact (hnd nodup_nil).elim
  | cons a rest ih =>
    rw [nodup_cons] at hnd
    by_cases ha : a ∈ rest
    · obtain ⟨C, Q, rfl⟩ := append_of_mem ha
      exact ⟨a, [], C, Q, by simp only [nil_append, cons_append]⟩
    · obtain ⟨u, P, C, Q, rfl⟩ := ih (fun h ↦ hnd ⟨ha, h⟩)
      exact ⟨u, a :: P, C, Q, by simp only [cons_append]⟩

private lemma isChain_pump {V : Type*} {R : V → V → Prop} {u : V} {P C Q : List V}
    (hch : (P ++ u :: C ++ u :: Q).IsChain R) (t : ℕ) :
    (P ++ (replicate t (u :: C)).flatten ++ u :: Q).IsChain R := by
  have h1 : (P ++ (u :: (C ++ u :: Q))).IsChain R := by simpa [append_assoc] using hch
  obtain ⟨hP, h2⟩ := isChain_split.mp h1
  rw [← cons_append] at h2
  obtain ⟨hloop, hQ⟩ := isChain_split.mp h2
  induction t with
  | zero =>
    simpa only [replicate_zero, flatten_nil, append_nil] using isChain_split.mpr ⟨hP, hQ⟩
  | succ t ih =>
    have heq : u :: (((replicate t (u :: C)).flatten ++ u :: Q).tail) =
        (replicate t (u :: C)).flatten ++ u :: Q := by
      rcases t with _ | t'
      · rfl
      · simp [replicate_succ]
    have hsplit_ih :
        (P ++ u :: (((replicate t (u :: C)).flatten ++ u :: Q).tail)).IsChain R := by
      simpa only [heq, ← append_assoc] using ih
    obtain ⟨_, htail_ih⟩ := isChain_split.mp hsplit_ih
    have hstep :
        ((u :: C) ++ u :: (((replicate t (u :: C)).flatten ++ u :: Q).tail)).IsChain R :=
      isChain_split.mpr ⟨hloop, htail_ih⟩
    have hjoin :
        (P ++ u :: (C ++ u ::
          (((replicate t (u :: C)).flatten ++ u :: Q).tail))).IsChain R :=
      isChain_split.mpr ⟨hP, by simpa only [cons_append] using hstep⟩
    simpa only [heq, replicate_succ, flatten_cons, append_assoc, cons_append] using hjoin

/-- Upper bound half of the Evdokimov–Kitaev factor-avoidance theorem: if `S` is a
factor-unavoidable set of words of uniform length `n ≥ 1` over a finite alphabet `α`, then every
finite word `w : List α` avoiding `S` satisfies `w.length ≤ Fintype.card α ^ (n - 1) + n - 2`. -/
theorem length_le_of_avoidsFactorSet_of_isFactorUnavoidableSet [Fintype α]
    {n : ℕ} (hn : 1 ≤ n) {S : Set (List α)}
    (hS_len : ∀ u ∈ S, u.length = n)
    (hunav : IsFactorUnavoidableSet S)
    {w : List α} (hw : AvoidsFactorSet S w) :
    w.length ≤ Fintype.card α ^ (n - 1) + n - 2 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp only [Nat.sub_self, pow_zero]
    by_contra hlt
    rcases w with _ | ⟨a, rest⟩
    · simp only [length_nil] at hlt; omega
    · have ha_not : [a] ∉ S := fun haS ↦ hw [a] haS ⟨[], rest, rfl⟩
      refine not_isFactorUnavoidableSet_of_avoids_replicate a (fun m u huS ⟨l, r, hlr⟩ ↦ ?_) hunav
      obtain ⟨b, rfl⟩ := length_eq_one_iff.mp (hS_len u huS)
      have hb_mem : b ∈ replicate m a := by
        rw [← hlr]; simp only [mem_append, mem_singleton, true_or, or_true]
      obtain ⟨_, rfl⟩ := mem_replicate.mp hb_mem
      exact ha_not huS
  · by_contra hgt
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hk : 1 ≤ k := by omega
    simp only [Nat.succ_sub_one] at hgt
    let m := w.length - k
    have hw_len : w.length = k + m := by omega
    let W0 := deBruijnWalkEquiv α hk m ⟨w, hw_len⟩
    have hW0_len : W0.val.length = m + 1 := W0.property.1
    have hnot_nodup : ¬ W0.val.Nodup := fun hnd ↦ by
      have hle := hnd.length_le_card
      rw [DeBruijnVertex.card, hW0_len] at hle
      omega
    obtain ⟨u, P, C, Q, hsplit⟩ := exists_cycle_split_of_not_nodup hnot_nodup
    have hpump_chain : ∀ t : ℕ,
        (P ++ (replicate (t + 1) (u :: C)).flatten ++ u :: Q).IsChain DeBruijnAdj := by
      intro t
      have hch0 := W0.property.2
      rw [hsplit] at hch0
      exact isChain_pump hch0 (t + 1)
    have hpump_edges : ∀ t : ℕ,
        (P ++ (replicate (t + 1) (u :: C)).flatten ++ u :: Q).IsChain
          (fun x y ↦ [x, y] <:+: W0.val) := by
      intro t; rw [hsplit]; exact isChain_pump (isChain_isInfix (P ++ u :: C ++ u :: Q)) (t + 1)
    let pumpWord (t : ℕ) : List α :=
      deBruijnVerticesToWord (P ++ (replicate (t + 1) (u :: C)).flatten ++ u :: Q)
    have hpump_len : ∀ t : ℕ, (pumpWord t).length =
        k + (P.length + (t + 1) * (C.length + 1) + Q.length) := by
      intro t
      let mt := P.length + (t + 1) * (C.length + 1) + Q.length
      have hlen_list : (P ++ (replicate (t + 1) (u :: C)).flatten ++ u :: Q).length = mt + 1 := by
        simp [length_flatten, map_replicate, sum_replicate, mt, Nat.add_assoc]
      exact (IsDeBruijnWalk.length_deBruijnVerticesToWord hk ⟨hlen_list, hpump_chain t⟩)
    have hinj_pump : Function.Injective pumpWord := by
      intro t₁ t₂ heq
      have hlen_eq : (pumpWord t₁).length = (pumpWord t₂).length := congrArg length heq
      rw [hpump_len t₁, hpump_len t₂] at hlen_eq
      have hmul : (t₁ + 1) * (C.length + 1) = (t₂ + 1) * (C.length + 1) := by omega
      have ht_eq := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) hmul
      omega
    have hrange : Set.range pumpWord ⊆ { z : List α | AvoidsFactorSet S z } := by
      rintro _ ⟨t, rfl⟩ z hzS ⟨l, r, hlr⟩
      have hz_len : z.length = k + 1 := hS_len z hzS
      let Lt := P ++ (replicate (t + 1) (u :: C)).flatten ++ u :: Q
      let mt := P.length + (t + 1) * (C.length + 1) + Q.length
      have hLt_len : Lt.length = mt + 1 := by
        simp [Lt, length_flatten, map_replicate, sum_replicate, mt, Nat.add_assoc]
      have hl_lt : l.length < mt := by
        have htot := congrArg length hlr
        simp only [length_append, hz_len, hpump_len t] at htot; omega
      have hz_drop : ((deBruijnVerticesToWord Lt).drop l.length).take (k + 1) = z := by
        have hsplit_pw : deBruijnVerticesToWord Lt = l ++ (z ++ r) := by
          simpa only [append_assoc] using hlr.symm
        rw [hsplit_pw, drop_left, take_left' hz_len]
      have hedge_z := drop_take_succ_deBruijnVerticesToWord hk Lt (hpump_chain t) l.length
        (by rw [hLt_len]; omega)
      rcases isChain_iff_getElem.mp (hpump_edges t) l.length (by rw [hLt_len]; omega) with
        ⟨L₁, L₂, hL⟩
      have hL₁_lt : L₁.length + 1 < W0.val.length := by
        have := congrArg length hL
        simp only [length_append, length_cons, length_nil] at this; omega
      have hget0 : W0.val[L₁.length]'(by omega) = Lt[l.length]'(by omega) := by
        have h? : W0.val[L₁.length]? = some (Lt[l.length]'(by omega)) := by
          rw [← hL, append_assoc, getElem?_append_right le_rfl, Nat.sub_self,
            cons_append, getElem?_cons_zero]
        rwa [getElem?_eq_getElem (by omega), Option.some.injEq] at h?
      have hget1 : W0.val[L₁.length + 1]'(by omega) = Lt[l.length + 1]'(by omega) := by
        have h? : W0.val[L₁.length + 1]? = some (Lt[l.length + 1]'(by omega)) := by
          rw [← hL, append_assoc, getElem?_append_right (by omega)]
          have hsub : L₁.length + 1 - L₁.length = 1 := by omega
          simp only [hsub, cons_append, getElem?_cons_succ, getElem?_cons_zero]
          rfl
        rwa [getElem?_eq_getElem (by omega), Option.some.injEq] at h?
      have hw_reconstruct : deBruijnVerticesToWord W0.val = w :=
        congrArg Subtype.val ((deBruijnWalkEquiv α hk m).symm_apply_apply ⟨w, hw_len⟩)
      have hz_in_w : (w.drop L₁.length).take (k + 1) = z := by
        rw [← hw_reconstruct, drop_take_succ_deBruijnVerticesToWord hk W0.val W0.property.2
          L₁.length hL₁_lt, hget0, hget1, ← hedge_z, hz_drop]
      exact hw z hzS (hz_in_w ▸
        (take_prefix (k + 1) (w.drop L₁.length)).isInfix.trans (drop_suffix L₁.length w).isInfix)
    exact Set.infinite_range_of_injective hinj_pump (hunav.subset hrange)

end FactorAvoidanceUpperBound

section MartinGreedyInvariants

private def kmersOf {α : Type*} (k : ℕ) (s : List α) : List (List α) :=
  (range (s.length + 1 - k)).map fun i ↦ (s.drop i).take k

private lemma length_kmersOf {α : Type*} (k : ℕ) (s : List α) :
    (kmersOf k s).length = s.length + 1 - k := by
  simp only [kmersOf, length_map, length_range]

private lemma getElem_kmersOf {α : Type*} (k : ℕ) (s : List α) (i : ℕ)
    (hi : i < (kmersOf k s).length) :
    (kmersOf k s)[i] = (s.drop i).take k := by
  simp only [kmersOf, getElem_map, getElem_range]

private lemma kmersOf_replicate_sub_one {α : Type*} {k : ℕ} (hk : 1 ≤ k) (a : α) :
    kmersOf k (replicate (k - 1) a) = [] := by
  simp only [kmersOf, length_replicate]
  have h0 : k - 1 + 1 - k = 0 := by omega
  simp only [h0, range_zero, map_nil]

private lemma kmersOf_snoc {α : Type*} {k : ℕ} (hk : 1 ≤ k) {s : List α}
    (hs : k - 1 ≤ s.length) (c : α) :
    kmersOf k (s ++ [c]) = kmersOf k s ++ [s.drop (s.length - (k - 1)) ++ [c]] := by
  apply ext_getElem
  · simp only [length_kmersOf, length_append, length_singleton]; omega
  · intro i hi1 _
    rw [getElem_kmersOf]
    have hlen_s : (kmersOf k s).length = s.length + 1 - k := length_kmersOf k s
    have hi_le : i ≤ s.length + 1 - k := by
      rw [length_kmersOf, length_append, length_singleton] at hi1; omega
    rcases lt_or_eq_of_le hi_le with hlt | rfl
    · rw [getElem_append_left (by omega), getElem_kmersOf,
        drop_append_of_le_length (by omega),
        take_append_of_le_length (by simp only [length_drop]; omega)]
    · rw [getElem_append_right (by omega)]
      simp only [hlen_s, Nat.sub_self, getElem_cons_zero]
      have hsub : s.length + 1 - k = s.length - (k - 1) := by omega
      rw [hsub, drop_append_of_le_length (by omega)]
      exact take_of_length_le (by simp only [length_append, length_drop, length_singleton]; omega)

private lemma mem_kmersOf_iff {α : Type*} {k : ℕ} {s u : List α} (hu : u.length = k) :
    u ∈ kmersOf k s ↔ u <:+: s := by
  constructor
  · intro hmem
    obtain ⟨i, hi, rfl⟩ := getElem_of_mem hmem
    rw [getElem_kmersOf]
    exact (take_prefix k (s.drop i)).isInfix.trans (drop_suffix i s).isInfix
  · rintro ⟨l, r, hlr⟩
    have hl_lt : l.length < (kmersOf k s).length := by
      rw [length_kmersOf]
      have := congrArg length hlr
      simp only [length_append, hu] at this; omega
    have hget : (kmersOf k s)[l.length] = u := by
      rw [getElem_kmersOf]
      have hs_eq : s = l ++ (u ++ r) := by simpa only [append_assoc] using hlr.symm
      rw [hs_eq, drop_left, take_left' hu]
    exact hget ▸ getElem_mem _

private lemma length_of_mem_kmersOf {α : Type*} {k : ℕ} {s u : List α}
    (hu : u ∈ kmersOf k s) : u.length = k := by
  obtain ⟨i, hi, rfl⟩ := getElem_of_mem hu
  rw [getElem_kmersOf, length_take_of_le]
  rw [length_kmersOf] at hi
  simp only [length_drop]; omega

private def revFinList (q : ℕ) : List (Fin q) := (finRange q).reverse

private lemma pairwise_revFinList (q : ℕ) :
    (revFinList q).Pairwise (fun a b : Fin q ↦ b < a) := by
  rw [revFinList, pairwise_reverse, pairwise_iff_getElem]
  intro i j _ _ hij
  simpa only [getElem_finRange, Fin.lt_def, Fin.val_cast] using hij

private lemma mem_revFinList {q : ℕ} (c : Fin q) : c ∈ revFinList q := by
  simp only [revFinList, mem_reverse, mem_finRange]

private def martinStep (q k : ℕ) (s : List (Fin q)) : Option (Fin q) :=
  let pref := s.drop (s.length - (k - 1))
  (revFinList q).find? fun c ↦ decide (pref ++ [c] ∉ kmersOf k s)

private lemma martinStep_eq_some_iff {q k : ℕ} {s : List (Fin q)} {c : Fin q} :
    martinStep q k s = some c ↔
      s.drop (s.length - (k - 1)) ++ [c] ∉ kmersOf k s ∧
        ∀ d : Fin q, c < d → s.drop (s.length - (k - 1)) ++ [d] ∈ kmersOf k s := by
  simp only [martinStep, find?_eq_some_iff_append, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_not]
  constructor
  · rintro ⟨hnot, as, bs, hsplit, hall⟩
    refine ⟨hnot, fun d hcd ↦ ?_⟩
    have hd_mem : d ∈ revFinList q := mem_revFinList d
    rw [hsplit, mem_append, mem_cons] at hd_mem
    rcases hd_mem with hdas | rfl | hdbs
    · exact hall d hdas
    · exact (lt_irrefl _ hcd).elim
    · have hpw := pairwise_revFinList q
      rw [hsplit, pairwise_append] at hpw
      exact (lt_asymm hcd ((pairwise_cons.mp hpw.2.1).1 d hdbs)).elim
  · rintro ⟨hnot, hgt⟩
    obtain ⟨as, bs, hsplit⟩ := append_of_mem (mem_revFinList c)
    refine ⟨hnot, as, bs, hsplit, fun a ha ↦ hgt a ?_⟩
    have hpw := pairwise_revFinList q
    rw [hsplit, pairwise_append] at hpw
    exact hpw.2.2 a ha c mem_cons_self

private lemma martinStep_eq_none_iff {q k : ℕ} {s : List (Fin q)} :
    martinStep q k s = none ↔
      ∀ c : Fin q, s.drop (s.length - (k - 1)) ++ [c] ∈ kmersOf k s := by
  simp only [martinStep, find?_eq_none, decide_eq_true_eq, not_not]
  exact ⟨fun h c ↦ h c (mem_revFinList c), fun h c _ ↦ h c⟩

private structure IsMartinState {q k : ℕ} (hq : 0 < q) (s : List (Fin q)) : Prop where
  len_ge : k - 1 ≤ s.length
  init_eq : s.take (k - 1) = replicate (k - 1) ⟨0, hq⟩
  nodup_kmers : (kmersOf k s).Nodup
  greedy : ∀ (i : ℕ) (_ : i < (kmersOf k s).length) (hi_s : i + (k - 1) < s.length) (d : Fin q),
    s[i + (k - 1)]'hi_s < d →
      (s.drop i).take (k - 1) ++ [d] ∈ (kmersOf k s).take i

private lemma isMartinState_init {q k : ℕ} (hq : 0 < q) (hk : 1 ≤ k) :
    IsMartinState (k := k) hq (replicate (k - 1) ⟨0, hq⟩) where
  len_ge := by simp only [length_replicate, le_rfl]
  init_eq := by simp only [take_replicate, Nat.min_self]
  nodup_kmers := by rw [kmersOf_replicate_sub_one hk]; exact nodup_nil
  greedy := by intro i hi; rw [kmersOf_replicate_sub_one hk] at hi; simp at hi

private lemma isMartinState_step {q k : ℕ} (hq : 0 < q) (hk : 1 ≤ k)
    {s : List (Fin q)} (hs : IsMartinState (k := k) hq s) {c : Fin q}
    (hc : martinStep q k s = some c) :
    IsMartinState (k := k) hq (s ++ [c]) := by
  obtain ⟨hc_not, hc_gt⟩ := martinStep_eq_some_iff.mp hc
  have hlen_ge := hs.len_ge
  have hsnoc := kmersOf_snoc hk hlen_ge c
  refine ⟨by simp only [length_append, length_singleton]; omega,
    by rw [take_append_of_le_length hlen_ge, hs.init_eq], ?_, ?_⟩
  · rw [hsnoc, nodup_append]
    refine ⟨hs.nodup_kmers, nodup_singleton _, fun u hu1 v hv h_eq ↦ ?_⟩
    rw [mem_singleton] at hv
    subst hv h_eq
    exact hc_not hu1
  · intro i hi hi_s d hd
    rw [hsnoc] at hi ⊢
    have hlen_km : (kmersOf k s).length = s.length + 1 - k := length_kmersOf k s
    have hi_le : i ≤ (kmersOf k s).length := by
      simp only [length_append, length_singleton] at hi; omega
    rcases lt_or_eq_of_le hi_le with hlt | rfl
    · rw [take_append_of_le_length hlt.le]
      have hi_s' : i + (k - 1) < s.length := by omega
      rw [getElem_append_left hi_s'] at hd
      rw [drop_append_of_le_length (by omega),
        take_append_of_le_length (by simp only [length_drop]; omega)]
      exact hs.greedy i hlt hi_s' d hd
    · rw [take_left]
      have hidx : (kmersOf k s).length + (k - 1) = s.length := by omega
      have hget_c : (s ++ [c])[(kmersOf k s).length + (k - 1)]'hi_s = c := by
        simp only [hidx, getElem_append_right le_rfl, Nat.sub_self, getElem_cons_zero]
      rw [hget_c] at hd
      have hsub : (kmersOf k s).length = s.length - (k - 1) := by omega
      rw [hsub, drop_append_of_le_length (by omega),
        take_append_of_le_length (by simp only [length_drop]; omega),
        take_of_length_le (by simp only [length_drop]; omega)]
      exact hc_gt d hd

private def martinPosOcc {q : ℕ} (k : ℕ) (s X : List (Fin q)) : Finset ℕ :=
  (Finset.range (s.length - (k - 1) + 1)).filter
    (fun i ↦ 0 < i ∧ (s.drop i).take (k - 1) = X)

private def martinPrevChar {q : ℕ} (hq : 0 < q) (s : List (Fin q)) (i : ℕ) : Fin q :=
  if h : i - 1 < s.length then s[i - 1] else ⟨0, hq⟩

private lemma getElem_kmersOf_sub_one_eq_cons {α : Type*} {k : ℕ} (hk : 1 ≤ k)
    {s X : List α} {j : ℕ} (hj_pos : 0 < j)
    (hj_km : j - 1 < (kmersOf k s).length) (hj_s : j - 1 < s.length)
    (hjX : (s.drop j).take (k - 1) = X) :
    (kmersOf k s)[j - 1]'hj_km = s[j - 1]'hj_s :: X := by
  rw [getElem_kmersOf]
  have hdrop_cons : s.drop (j - 1) = s[j - 1]'hj_s :: s.drop j := by
    conv_lhs => rw [drop_eq_getElem_cons hj_s]
    have hsucc : j - 1 + 1 = j := by omega
    rw [hsucc]
  rcases k with _ | k'
  · omega
  · simp only [Nat.add_sub_cancel] at hjX
    rw [hdrop_cons, take_succ_cons, hjX]

private lemma injOn_martinPrevChar_martinPosOcc {q k : ℕ} (hq : 0 < q) (hk2 : 2 ≤ k)
    {s : List (Fin q)} (hs_ge : k - 1 ≤ s.length) (hnd : (kmersOf k s).Nodup)
    (X : List (Fin q)) :
    Set.InjOn (martinPrevChar hq s) (martinPosOcc k s X) := by
  intro i₁ hi₁ i₂ hi₂ heq_head
  simp only [martinPosOcc, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
  have hb₁ : i₁ - 1 < s.length := by omega
  have hb₂ : i₂ - 1 < s.length := by omega
  have hkm₁ : i₁ - 1 < (kmersOf k s).length := by rw [length_kmersOf]; omega
  have hkm₂ : i₂ - 1 < (kmersOf k s).length := by rw [length_kmersOf]; omega
  simp only [martinPrevChar, hb₁, hb₂, ↓reduceDIte] at heq_head
  have hval_eq : (kmersOf k s)[i₁ - 1]'hkm₁ = (kmersOf k s)[i₂ - 1]'hkm₂ := by
    rw [getElem_kmersOf_sub_one_eq_cons (by omega) hi₁.2.1 hkm₁ hb₁ hi₁.2.2,
      getElem_kmersOf_sub_one_eq_cons (by omega) hi₂.2.1 hkm₂ hb₂ hi₂.2.2, heq_head]
  have hidx_eq := (Nodup.getElem_inj_iff hnd).mp hval_eq
  omega

private lemma in_degree_count_bound {q k : ℕ} (hq : 0 < q) (hk2 : 2 ≤ k) {s : List (Fin q)}
    (hs_ge : k - 1 ≤ s.length) (hnd : (kmersOf k s).Nodup) (X : List (Fin q)) :
    (martinPosOcc k s X).card ≤ q := by
  have hcard : (martinPosOcc k s X).card ≤ (Finset.univ : Finset (Fin q)).card :=
    Finset.card_le_card_of_injOn (martinPrevChar hq s) (fun _ _ ↦ Finset.mem_univ _)
      (injOn_martinPrevChar_martinPosOcc hq hk2 hs_ge hnd X)
  simpa only [Finset.card_univ, Fintype.card_fin] using hcard

end MartinGreedyInvariants

section MartinDegreeBalance

private lemma exists_index_of_snoc_mem_kmersOf {α : Type*} {k : ℕ} (hk : 1 ≤ k)
    {s X : List α} (hX : X.length = k - 1) {c : α} (hmem : X ++ [c] ∈ kmersOf k s) :
    ∃ i : ℕ, i < (kmersOf k s).length ∧
      (s.drop i).take (k - 1) = X ∧ s[i + (k - 1)]? = some c := by
  obtain ⟨i, hi, heq⟩ := getElem_of_mem hmem
  rw [getElem_kmersOf] at heq
  refine ⟨i, hi, ?_, ?_⟩
  · have h1 := congrArg (take (k - 1)) heq
    rwa [take_take, Nat.min_eq_left (by omega), take_left' hX] at h1
  · have h? : ((s.drop i).take k)[k - 1]? = (X ++ [c])[k - 1]? :=
      congrArg (fun L ↦ L[k - 1]?) heq
    rwa [getElem?_take_of_lt (by omega), getElem?_drop,
      getElem?_append_right (by rw [hX]), hX, Nat.sub_self, getElem?_cons_zero] at h?

private lemma exists_ext_indices {q k : ℕ} (hk : 1 ≤ k) {s X : List (Fin q)}
    (hs_ge : k - 1 ≤ s.length) (hX : X.length = k - 1)
    (hout : ∀ c : Fin q, X ++ [c] ∈ kmersOf k s) :
    ∃ idx : Fin q → ℕ,
      (∀ c, idx c < (kmersOf k s).length) ∧
      (∀ c, (s.drop (idx c)).take (k - 1) = X) ∧
      Function.Injective idx ∧
      ((Finset.univ.image idx) ∪ {s.length - (k - 1)}).card = q + 1 := by
  choose idx hidx_lt hidx_X hidx_c using
    fun c : Fin q ↦ exists_index_of_snoc_mem_kmersOf hk hX (hout c)
  have hidx_inj : Function.Injective idx := fun c₁ c₂ heq ↦ by
    have h1 := hidx_c c₁; have h2 := hidx_c c₂
    rw [heq, h2] at h1; exact Option.some.inj h1.symm
  have hlen_km : (kmersOf k s).length = s.length + 1 - k := length_kmersOf k s
  have hlast_not : s.length - (k - 1) ∉ Finset.univ.image idx := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨c, _, hc_eq⟩
    have hlt := hidx_lt c; omega
  have hunion_card : ((Finset.univ.image idx) ∪ {s.length - (k - 1)}).card = q + 1 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hlast_not),
      Finset.card_singleton, Finset.card_image_of_injective _ hidx_inj, Finset.card_univ,
      Fintype.card_fin]
  exact ⟨idx, hidx_lt, hidx_X, hidx_inj, hunion_card⟩

private lemma out_degree_full_of_zero_ext_mem {q k : ℕ} (hq : 0 < q) (hk : 1 ≤ k)
    {s : List (Fin q)} (hs : IsMartinState (k := k) hq s)
    {X : List (Fin q)} (hX : X.length = k - 1)
    (hX0 : X ++ [⟨0, hq⟩] ∈ kmersOf k s) (c : Fin q) :
    X ++ [c] ∈ kmersOf k s := by
  let zero : Fin q := ⟨0, hq⟩
  rcases eq_or_lt_of_le (show zero ≤ c from Nat.zero_le c.val) with rfl | hc_pos
  · exact hX0
  · obtain ⟨i, hi, htake_i, hget_i⟩ := exists_index_of_snoc_mem_kmersOf hk hX hX0
    have hi_s : i + (k - 1) < s.length := by rw [length_kmersOf] at hi; omega
    rw [getElem?_eq_getElem hi_s, Option.some.injEq] at hget_i
    have hmem_take := hs.greedy i hi hi_s c (hget_i.symm ▸ hc_pos)
    rw [htake_i] at hmem_take
    exact mem_of_mem_take hmem_take

private lemma in_degree_full_of_out_degree_full {q k : ℕ} (hq : 0 < q) (hk2 : 2 ≤ k)
    {s : List (Fin q)} (hs : IsMartinState (k := k) hq s)
    (hY_end : s.drop (s.length - (k - 1)) = replicate (k - 1) ⟨0, hq⟩)
    {X : List (Fin q)} (hX : X.length = k - 1)
    (hout : ∀ c : Fin q, X ++ [c] ∈ kmersOf k s) (a : Fin q) :
    a :: X ∈ kmersOf k s := by
  obtain ⟨idx, hidx_lt, hidx_X, hidx_inj, hunion_card⟩ :=
    exists_ext_indices (by omega) hs.len_ge hX hout
  have hlen_km : (kmersOf k s).length = s.length + 1 - k := length_kmersOf k s
  let posOcc := martinPosOcc k s X
  have hposOcc_card : posOcc.card = q := by
    apply le_antisymm (in_degree_count_bound hq hk2 hs.len_ge hs.nodup_kmers X)
    by_cases hX_zeros : X = replicate (k - 1) ⟨0, hq⟩
    · let T : Finset ℕ := ((Finset.univ.image idx) ∪ {s.length - (k - 1)}).erase 0
      have hT_card : q ≤ T.card := by
        by_cases h0 : 0 ∈ (Finset.univ.image idx) ∪ {s.length - (k - 1)}
        · simp only [T, Finset.card_erase_of_mem h0, hunion_card]; omega
        · simp only [T, Finset.erase_eq_of_notMem h0, hunion_card]; omega
      have hT_sub : T ⊆ posOcc := by
        intro i hi
        obtain ⟨hne0, hmem⟩ := Finset.mem_erase.mp hi
        simp only [posOcc, martinPosOcc, Finset.mem_filter, Finset.mem_range]
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton] at hmem
        rcases hmem with ⟨c, rfl⟩ | rfl
        · have hlt := hidx_lt c; have := hs.len_ge
          exact ⟨by omega, ⟨by omega, hidx_X c⟩⟩
        · exact ⟨by omega, ⟨by omega, by rw [hY_end, ← hX_zeros]; exact take_of_length_le hX.le⟩⟩
      exact hT_card.trans (Finset.card_le_card hT_sub)
    · have h0_not : ∀ c : Fin q, idx c ≠ 0 := fun c hc0 ↦ by
        have htake0 := hidx_X c
        rw [hc0, drop_zero, hs.init_eq] at htake0
        exact hX_zeros htake0.symm
      have himg_sub : Finset.univ.image idx ⊆ posOcc := by
        intro i hi
        rcases Finset.mem_image.mp hi with ⟨c, _, rfl⟩
        have hlt := hidx_lt c; have hne := h0_not c; have := hs.len_ge
        simp only [posOcc, martinPosOcc, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, ⟨by omega, hidx_X c⟩⟩
      have himg_card : (Finset.univ.image idx).card = q := by
        rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Fintype.card_fin]
      calc q = (Finset.univ.image idx).card := himg_card.symm
        _ ≤ posOcc.card := Finset.card_le_card himg_sub
  let prevChar := martinPrevChar hq s
  have hprev_inj : Set.InjOn prevChar posOcc :=
    injOn_martinPrevChar_martinPosOcc hq hk2 hs.len_ge hs.nodup_kmers X
  have himg_eq_univ : posOcc.image prevChar = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injOn hprev_inj, hposOcc_card, Finset.card_univ, Fintype.card_fin]
  have ha_mem : a ∈ posOcc.image prevChar := by rw [himg_eq_univ]; exact Finset.mem_univ a
  rcases Finset.mem_image.mp ha_mem with ⟨i, hi_pos, ha_eq⟩
  have hs_ge := hs.len_ge
  simp only [posOcc, martinPosOcc, Finset.mem_filter, Finset.mem_range] at hi_pos
  have hb_i : i - 1 < s.length := by omega
  have hkm_i : i - 1 < (kmersOf k s).length := by rw [length_kmersOf]; omega
  simp only [prevChar, martinPrevChar, hb_i, ↓reduceDIte] at ha_eq
  have hkmer_i : (kmersOf k s)[i - 1]'hkm_i = a :: X := by
    rw [getElem_kmersOf_sub_one_eq_cons (by omega) hi_pos.2.1 hkm_i hb_i hi_pos.2.2, ha_eq]
  exact hkmer_i ▸ getElem_mem _

private lemma all_kmers_mem_of_martinStep_eq_none {q k : ℕ} (hq : 0 < q) (hk : 1 ≤ k)
    {s : List (Fin q)} (hs : IsMartinState (k := k) hq s) (hnone : martinStep q k s = none)
    (u : List (Fin q)) (hu : u.length = k) :
    u ∈ kmersOf k s := by
  have hall_end := martinStep_eq_none_iff.mp hnone
  let zero : Fin q := ⟨0, hq⟩
  rcases eq_or_lt_of_le hk with rfl | hk2
  · obtain ⟨c, rfl⟩ := length_eq_one_iff.mp hu
    have hdrop_nil : s.drop (s.length - 0) = [] := by simp
    simpa only [Nat.sub_self, hdrop_nil, nil_append] using hall_end c
  · have hY_zeros : s.drop (s.length - (k - 1)) = replicate (k - 1) zero := by
      let Y := s.drop (s.length - (k - 1))
      have hY_len : Y.length = k - 1 := by simp only [Y, length_drop]; have := hs.len_ge; omega
      obtain ⟨idx, hidx_lt, hidx_Y, _, hunion_card⟩ :=
        exists_ext_indices hk hs.len_ge hY_len hall_end
      let T : Finset ℕ := (Finset.univ.image idx) ∪ {s.length - (k - 1)}
      have hT_card : T.card = q + 1 := hunion_card
      have hlen_km : (kmersOf k s).length = s.length + 1 - k := length_kmersOf k s
      have h0_mem : 0 ∈ T := by
        by_contra h0_not
        have hT_sub : T ⊆ martinPosOcc k s Y := by
          intro i hi
          have hi_ne0 : i ≠ 0 := fun h0 ↦ h0_not (h0 ▸ hi)
          rw [martinPosOcc, Finset.mem_filter, Finset.mem_range]
          simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
            Finset.mem_singleton] at hi
          rcases hi with ⟨c, rfl⟩ | rfl
          · have hlt := hidx_lt c; have := hs.len_ge
            exact ⟨by omega, ⟨by omega, hidx_Y c⟩⟩
          · exact ⟨by omega, ⟨by omega, take_of_length_le hY_len.le⟩⟩
        have hle := (Finset.card_le_card hT_sub).trans
          (in_degree_count_bound hq hk2 hs.len_ge hs.nodup_kmers Y)
        omega
      simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton] at h0_mem
      rcases h0_mem with ⟨c, hc0⟩ | hlast0
      · have htake0 := hidx_Y c
        rw [hc0, drop_zero, hs.init_eq] at htake0
        exact htake0.symm
      · have hlen_eq : s.length = k - 1 := by have := hs.len_ge; omega
        rw [← hlast0, drop_zero, ← take_of_length_le hlen_eq.le, hs.init_eq]
    have hzeros_mem : replicate k zero ∈ kmersOf k s := by
      have h := hall_end zero
      rw [hY_zeros] at h
      rcases k with _ | k'
      · omega
      · simpa only [Nat.add_sub_cancel, ← replicate_succ'] using h
    have hsuff_zeros : ∀ (m : ℕ) (v : List (Fin q)), m ≤ k - 1 → v.length = m →
        v ++ replicate (k - m) zero ∈ kmersOf k s := by
      intro m
      induction m with
      | zero =>
        intro v _ hv
        obtain rfl := eq_nil_of_length_eq_zero hv
        simpa only [Nat.sub_zero, nil_append] using hzeros_mem
      | succ m ih =>
        intro v hm hv
        rcases v with _ | ⟨a, v'⟩
        · simp only [length_nil] at hv; omega
        · simp only [length_cons, Nat.add_right_cancel_iff] at hv
          let X := v' ++ replicate (k - (m + 1)) zero
          have hX_len : X.length = k - 1 := by
            simp only [X, length_append, length_replicate, hv]; omega
          have hX0_eq : X ++ [zero] = v' ++ replicate (k - m) zero := by
            have hsub : k - m = (k - (m + 1)) + 1 := by omega
            simp only [X, hsub, ← replicate_succ', append_assoc]
          have hout : ∀ c : Fin q, X ++ [c] ∈ kmersOf k s :=
            out_degree_full_of_zero_ext_mem hq hk hs hX_len (hX0_eq.symm ▸ ih v' (by omega) hv)
          simpa only [X, cons_append] using
            in_degree_full_of_out_degree_full hq hk2 hs hY_zeros hX_len hout a
    have hu_split : u = u.take (k - 1) ++ u.drop (k - 1) := (take_append_drop (k - 1) u).symm
    obtain ⟨c, hc⟩ := length_eq_one_iff.mp (show (u.drop (k - 1)).length = 1 by
      simp only [length_drop, hu]; omega)
    let X := u.take (k - 1)
    have hX_len : X.length = k - 1 := length_take_of_le (by omega)
    have hX0 : X ++ [zero] ∈ kmersOf k s := by
      have h1 := hsuff_zeros (k - 1) X le_rfl hX_len
      have hsub1 : k - (k - 1) = 1 := by omega
      simpa only [hsub1, replicate_one] using h1
    rw [hu_split, hc]
    exact out_degree_full_of_zero_ext_mem hq hk hs hX_len hX0 c

end MartinDegreeBalance

section MartinDeBruijnSequence

private def martinLoop (q k : ℕ) : ℕ → List (Fin q) → List (Fin q)
  | 0, s => s
  | fuel + 1, s =>
    match martinStep q k s with
    | none => s
    | some c => martinLoop q k fuel (s ++ [c])

private lemma kmersOf_length_le_pow {q k : ℕ} {s : List (Fin q)}
    (hnd : (kmersOf k s).Nodup) :
    (kmersOf k s).length ≤ q ^ k := by
  have hnodup_pmap : ((kmersOf k s).attach.map
      fun ⟨u, hu⟩ ↦ DeBruijnVertex.mk u (length_of_mem_kmersOf hu)).Nodup := by
    refine Nodup.map ?_ (nodup_attach.mpr hnd)
    rintro ⟨u₁, _⟩ ⟨u₂, _⟩ heq
    exact Subtype.ext (congrArg DeBruijnVertex.val heq)
  have hle := hnodup_pmap.length_le_card
  simpa only [length_map, length_attach, DeBruijnVertex.card, Fintype.card_fin] using hle

private lemma martinLoop_terminates {q k : ℕ} (hq : 0 < q) (hk : 1 ≤ k) :
    ∀ (fuel : ℕ) (s : List (Fin q)),
      IsMartinState (k := k) hq s →
      q ^ k ≤ (kmersOf k s).length + fuel →
      IsMartinState (k := k) hq (martinLoop q k fuel s) ∧
        martinStep q k (martinLoop q k fuel s) = none
  | 0, s, hs, hfuel => by
    simp only [martinLoop]
    refine ⟨hs, ?_⟩
    cases hstep : martinStep q k s with
    | none => rfl
    | some c =>
      exfalso
      have hs' := isMartinState_step hq hk hs hstep
      have hle := kmersOf_length_le_pow hs'.nodup_kmers
      rw [kmersOf_snoc hk hs.len_ge c, length_append, length_singleton] at hle
      omega
  | fuel + 1, s, hs, hfuel => by
    simp only [martinLoop]
    cases hstep : martinStep q k s with
    | none => exact ⟨hs, hstep⟩
    | some c =>
      have hs' := isMartinState_step hq hk hs hstep
      have hlen' : (kmersOf k (s ++ [c])).length = (kmersOf k s).length + 1 := by
        rw [kmersOf_snoc hk hs.len_ge c, length_append, length_singleton]
      exact martinLoop_terminates hq hk fuel (s ++ [c]) hs' (by omega)

/-- Martin's greedy construction of Hamiltonian de Bruijn words: for any nonempty finite alphabet
`α` and `k ≥ 1`, there exists a word `w : List α` of length `k + (Fintype.card α ^ k - 1)`
(equivalently `Fintype.card α ^ k + k - 1`) whose sliding-window walk in `deBruijnDigraph α k`
visits every vertex of `DeBruijnVertex α k` exactly once (`Nodup` and every length-`k` word over
`α` occurs as an infix of `w`). -/
theorem exists_deBruijn_word (α : Type*) [Fintype α] [Nonempty α] {k : ℕ} (hk : 1 ≤ k) :
    ∃ (w : List α) (hw : w.length = k + (Fintype.card α ^ k - 1)),
      (deBruijnWalkEquiv α hk (Fintype.card α ^ k - 1) ⟨w, hw⟩).val.Nodup ∧
      ∀ u : List α, u.length = k → u <:+: w := by
  let q := Fintype.card α
  have hq : 0 < q := Fintype.card_pos
  have hpow_pos : 1 ≤ q ^ k := Nat.one_le_pow _ _ hq
  let e : Fin q ≃ α := (Fintype.equivFin α).symm
  let s₀ := replicate (k - 1) (⟨0, hq⟩ : Fin q)
  obtain ⟨hs_final, hnone_final⟩ := martinLoop_terminates hq hk (q ^ k) s₀
    (isMartinState_init hq hk) (by rw [kmersOf_replicate_sub_one hk]; simp)
  let s := martinLoop q k (q ^ k) s₀
  have hmem_all : ∀ u : List (Fin q), u.length = k → u ∈ kmersOf k s :=
    all_kmers_mem_of_martinStep_eq_none hq hk hs_final hnone_final
  have hlen_km_le : (kmersOf k s).length ≤ q ^ k := kmersOf_length_le_pow hs_final.nodup_kmers
  have hlen_km_ge : q ^ k ≤ (kmersOf k s).length := by
    let univVerts := (Finset.univ : Finset (DeBruijnVertex (Fin q) k))
    have hsub : univVerts ⊆ (kmersOf k s).attach.toFinset.image
        (fun x ↦ DeBruijnVertex.mk x.val (length_of_mem_kmersOf x.property)) := by
      intro v _
      have hv_mem : v.val ∈ kmersOf k s := hmem_all v.val v.length_val
      exact Finset.mem_image.mpr ⟨⟨v.val, hv_mem⟩, mem_toFinset.mpr (mem_attach _ _),
        DeBruijnVertex.mk_val v⟩
    have hcard_univ : univVerts.card = q ^ k := by
      simp only [univVerts, Finset.card_univ, DeBruijnVertex.card, Fintype.card_fin]
    calc q ^ k = univVerts.card := hcard_univ.symm
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ (kmersOf k s).attach.toFinset.card := Finset.card_image_le
      _ ≤ (kmersOf k s).attach.length := toFinset_card_le _
      _ = (kmersOf k s).length := length_attach
  have hlen_km : (kmersOf k s).length = q ^ k := le_antisymm hlen_km_le hlen_km_ge
  have hs_len : s.length = k + (q ^ k - 1) := by
    have h1 := length_kmersOf k s; have hge := hs_final.len_ge; omega
  let w := s.map e
  have hw_len : w.length = k + (q ^ k - 1) := by simp only [w, length_map, hs_len]
  refine ⟨w, hw_len, ?_, ?_⟩
  · rw [deBruijnWalkEquiv_apply_val, nodup_iff_injective_getElem]
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    dsimp only at hij
    have hval := congrArg DeBruijnVertex.val hij
    rw [getElem_wordToDeBruijnVertices w hw_len i hi,
      getElem_wordToDeBruijnVertices w hw_len j hj] at hval
    rw [length_wordToDeBruijnVertices] at hi hj
    have hmap_eq : ∀ idx : ℕ, (w.drop idx).take k = ((s.drop idx).take k).map e := fun idx ↦ by
      simp only [w, ← map_drop, ← map_take]
    rw [hmap_eq i, hmap_eq j] at hval
    have hs_ij : (s.drop i).take k = (s.drop j).take k := map_injective_iff.mpr e.injective hval
    have hi_q : i < q ^ k := by dsimp only [q] at hpow_pos ⊢; omega
    have hj_q : j < q ^ k := by dsimp only [q] at hpow_pos ⊢; omega
    have hkm_ij : (kmersOf k s)[i]'(by rw [hlen_km]; exact hi_q) =
        (kmersOf k s)[j]'(by rw [hlen_km]; exact hj_q) := by
      rw [getElem_kmersOf, getElem_kmersOf, hs_ij]
    exact Fin.ext ((Nodup.getElem_inj_iff hs_final.nodup_kmers).mp hkm_ij)
  · intro u hu
    let u' := u.map e.symm
    have hu'_len : u'.length = k := by simp only [u', length_map, hu]
    rcases (mem_kmersOf_iff hu'_len).mp (hmem_all u' hu'_len) with ⟨l, r, hlr⟩
    refine ⟨l.map e, r.map e, ?_⟩
    have hmap := congrArg (map e) hlr
    simp only [map_append, u', map_map] at hmap
    have hid : (e ∘ e.symm) = id := funext e.apply_symm_apply
    simpa only [hid, map_id, w] using hmap

end MartinDeBruijnSequence

section EvdokimovKitaevTheorem

/-- Attainment half of the Evdokimov–Kitaev theorem: for any nonempty finite alphabet `α` and
`n ≥ 1`, there exist a factor-unavoidable set `S` of words of uniform length `n` over `α` and a
word `w` of length `Fintype.card α ^ (n - 1) + n - 2` avoiding `S`. -/
theorem exists_isFactorUnavoidableSet_and_word_of_length (α : Type*) [Fintype α] [Nonempty α]
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ (S : Set (List α)) (w : List α),
      (∀ u ∈ S, u.length = n) ∧ IsFactorUnavoidableSet S ∧ AvoidsFactorSet S w ∧
        w.length = Fintype.card α ^ (n - 1) + n - 2 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · refine ⟨{ u : List α | u.length = 1 }, [], fun _ hu ↦ hu,
      isFactorUnavoidableSet_length_eq_one α, ?_, by simp⟩
    intro u hu ⟨l, r, hlr⟩
    have := congrArg length hlr
    simp only [length_append, length_nil] at this
    have : u.length = 1 := hu
    omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hk : 1 ≤ k := by omega
    have hpow_pos : 1 ≤ Fintype.card α ^ k := Nat.one_le_pow _ _ Fintype.card_pos
    obtain ⟨w, hw_len, hnodup_W, _⟩ := exists_deBruijn_word α hk
    let m := Fintype.card α ^ k - 1
    let W := deBruijnWalkEquiv α hk m ⟨w, hw_len⟩
    have hW_len : W.val.length = m + 1 := W.property.1
    let S : Set (List α) := { u : List α | u.length = k + 1 ∧ ¬ u <:+: w }
    refine ⟨S, w, fun _ hu ↦ hu.1, ?_, fun _ hu ↦ hu.2, ?_⟩
    · refine (finite_length_le α w.length).subset fun z hz ↦ ?_
      change z.length ≤ w.length
      by_contra hgt
      let mz := z.length - k
      have hz_len : z.length = k + mz := by omega
      let Wz := deBruijnWalkEquiv α hk mz ⟨z, hz_len⟩
      have hWz_len : Wz.val.length = mz + 1 := Wz.property.1
      have hedge_in_W : ∀ (i : ℕ) (hi : i + 1 < Wz.val.length),
          ∃ (j : ℕ) (hj : j + 1 < W.val.length),
            Wz.val[i] = W.val[j] ∧ Wz.val[i + 1] = W.val[j + 1] := by
        intro i hi
        let u := (z.drop i).take (k + 1)
        have hu_len : u.length = k + 1 := length_take_of_le (by
          simp only [length_drop]; rw [hWz_len] at hi; omega)
        have hu_inf_z : u <:+: z :=
          (take_prefix (k + 1) (z.drop i)).isInfix.trans (drop_suffix i z).isInfix
        have hu_inf_w : u <:+: w := by
          by_contra hnot; exact hz u ⟨hu_len, hnot⟩ hu_inf_z
        rcases hu_inf_w with ⟨l, r, hlr⟩
        have hl_lt : l.length + 1 < W.val.length := by
          rw [hW_len]
          have := congrArg length hlr
          simp only [length_append, hu_len, hw_len] at this; omega
        have hz_rec : deBruijnVerticesToWord Wz.val = z :=
          congrArg Subtype.val ((deBruijnWalkEquiv α hk mz).symm_apply_apply ⟨z, hz_len⟩)
        have hw_rec : deBruijnVerticesToWord W.val = w :=
          congrArg Subtype.val ((deBruijnWalkEquiv α hk m).symm_apply_apply ⟨w, hw_len⟩)
        have hw_eq : w = l ++ (u ++ r) := by simpa only [append_assoc] using hlr.symm
        refine ⟨l.length, hl_lt, ?_, ?_⟩
        · ext1
          rw [← drop_take_deBruijnVerticesToWord hk Wz.val Wz.property.2 i (by omega), hz_rec,
            ← drop_take_deBruijnVerticesToWord hk W.val W.property.2 l.length (by omega), hw_rec]
          have h1 : (z.drop i).take k = u.take k := by
            simp only [u, take_take]; rw [Nat.min_eq_left (by omega)]
          have h2 : (w.drop l.length).take k = u.take k := by
            rw [hw_eq, drop_left, take_append_of_le_length (by omega)]
          exact h1.trans h2.symm
        · ext1
          rw [← drop_take_deBruijnVerticesToWord hk Wz.val Wz.property.2 (i + 1) hi, hz_rec,
            ← drop_take_deBruijnVerticesToWord hk W.val W.property.2 (l.length + 1) hl_lt, hw_rec]
          have h1 : (z.drop (i + 1)).take k = u.drop 1 := by
            have hdz : z.drop i = z[i]'(by rw [hWz_len] at hi; omega) :: z.drop (i + 1) :=
              drop_eq_getElem_cons (by rw [hWz_len] at hi; omega)
            simp only [u, hdz, take_succ_cons, drop_succ_cons, drop_zero]
          have h2 : (w.drop (l.length + 1)).take k = u.drop 1 := by
            have hw_eq' : w = (l ++ u.take 1) ++ (u.drop 1 ++ r) := by
              conv_lhs => rw [hw_eq, ← take_append_drop 1 u]
              simp only [append_assoc]
            have hlen_lu1 : (l ++ u.take 1).length = l.length + 1 := by
              simp only [length_append]; rw [length_take_of_le (by omega)]
            have hdu_len : (u.drop 1).length = k := by simp only [length_drop, hu_len]; omega
            rw [hw_eq', ← hlen_lu1, drop_left, take_left' hdu_len]
          exact h1.trans h2.symm
      obtain ⟨j₀, hj₀_lt, h0_eq, _⟩ := hedge_in_W 0 (by omega)
      have htrack : ∀ (i : ℕ) (hi : i < Wz.val.length),
          ∃ (hj : j₀ + i < W.val.length), Wz.val[i] = W.val[j₀ + i] := by
        intro i
        induction i with
        | zero => exact fun _ ↦ ⟨by omega, by simpa only [Nat.add_zero] using h0_eq⟩
        | succ i ih =>
          intro hi_succ
          obtain ⟨hji, hi_eq⟩ := ih (by omega)
          obtain ⟨j', hj'_lt, hj'_eq0, hj'_eq1⟩ := hedge_in_W i hi_succ
          have hW_inj : j₀ + i = j' :=
            (Nodup.getElem_inj_iff hnodup_W).mp (hi_eq.symm.trans hj'_eq0)
          subst hW_inj
          exact ⟨by omega, by simpa only [Nat.add_assoc] using hj'_eq1⟩
      obtain ⟨hlast_lt, _⟩ := htrack mz (by omega)
      omega
    · simp only [hw_len, Nat.succ_sub_one]; omega

/-- Extremal factor-avoidance length `L_w(n)` over an alphabet `α`, defined as the supremum of
`w.length` over all factor-unavoidable sets `S` of words of uniform length `n` over `α` and all
finite words `w : List α` avoiding `S`. -/
noncomputable def maxFactorAvoidanceLength (α : Type*) (n : ℕ) : ℕ :=
  sSup { ℓ : ℕ | ∃ (S : Set (List α)) (w : List α),
    (∀ u ∈ S, u.length = n) ∧ IsFactorUnavoidableSet S ∧ AvoidsFactorSet S w ∧ w.length = ℓ }

/-- Definitional unfolding of `maxFactorAvoidanceLength α n` as the supremum of lengths of words
avoiding a factor-unavoidable set of uniform length `n`. -/
lemma maxFactorAvoidanceLength_def (α : Type*) (n : ℕ) :
    maxFactorAvoidanceLength α n =
      sSup { ℓ : ℕ | ∃ (S : Set (List α)) (w : List α),
        (∀ u ∈ S, u.length = n) ∧ IsFactorUnavoidableSet S ∧ AvoidsFactorSet S w ∧
          w.length = ℓ } :=
  rfl

/-- **Evdokimov–Kitaev Factor-Avoidance Theorem**: for every nonempty finite alphabet `α` and every
uniform factor length `n ≥ 1`, `maxFactorAvoidanceLength α n = Fintype.card α ^ (n - 1) + n - 2`. -/
theorem maxFactorAvoidanceLength_eq (α : Type*) [Fintype α] [Nonempty α] {n : ℕ} (hn : 1 ≤ n) :
    maxFactorAvoidanceLength α n = Fintype.card α ^ (n - 1) + n - 2 := by
  rw [maxFactorAvoidanceLength_def]
  let M := Fintype.card α ^ (n - 1) + n - 2
  obtain ⟨S₀, w₀, hS₀_len, hunav₀, hav₀, hw₀_len⟩ :=
    exists_isFactorUnavoidableSet_and_word_of_length α hn
  have hmem_M : M ∈ { ℓ : ℕ | ∃ (S : Set (List α)) (w : List α),
      (∀ u ∈ S, u.length = n) ∧ IsFactorUnavoidableSet S ∧ AvoidsFactorSet S w ∧ w.length = ℓ } :=
    ⟨S₀, w₀, hS₀_len, hunav₀, hav₀, hw₀_len⟩
  have hbdd : ∀ ℓ ∈ { ℓ : ℕ | ∃ (S : Set (List α)) (w : List α),
      (∀ u ∈ S, u.length = n) ∧ IsFactorUnavoidableSet S ∧ AvoidsFactorSet S w ∧ w.length = ℓ },
      ℓ ≤ M := by
    rintro _ ⟨S, w, hS_len, hunav, hav, rfl⟩
    exact length_le_of_avoidsFactorSet_of_isFactorUnavoidableSet hn hS_len hunav hav
  exact le_antisymm (csSup_le ⟨M, hmem_M⟩ hbdd) (le_csSup ⟨M, hbdd⟩ hmem_M)

end EvdokimovKitaevTheorem

end List
