module

public import PaperLib.Combinatorics.KeyPolynomial.GreedyMatching

/-!
# Perturbation Lemmas for Greedy Column Matching

This module proves the four local perturbation lemmas for `greedyMatch V S` under insertion into
`S`, erasure from `S`, downward shift of a single source element in `V`, and Kohnert-type drops in
`S`. These lemmas drive the level-by-level left-swap monotonicity of the thread-step operator in
`PaperLib.Combinatorics.KeyPolynomial.ThreadStep`.

## Main declarations

- `KeyPolynomial.greedyMatch_insert_set`: inserting `q ∉ S` either leaves `greedyMatch V S`
  unchanged or replaces one `q' > q` in `greedyMatch V S` by `q`.
- `KeyPolynomial.greedyMatch_erase_set`: erasing `p ∈ S` (while preserving `GaleSetLe`) either
  leaves `greedyMatch V S` unchanged or replaces `p` by the smallest `r > p` in
  `S \ greedyMatch V S`.
- `KeyPolynomial.greedyMatch_shiftSrc_down`: shifting `j ∈ V` down to `i ∉ V` (`i < j`) preserves
  `GaleSetLe` and either fixes `greedyMatch V S` or swaps some `q ∈ M` with `p ∈ S \ M`, `p < q`.
- `KeyPolynomial.greedyMatch_dropSet`: dropping `r ∈ S` down to `r' ∉ S` (`r' < r`) with `r ∉ V`
  and `(r', r) ∩ V ⊆ S` preserves `GaleSetLe` and modifies `greedyMatch V S` in one of three exact
  ways.
-/

@[expose] public section

namespace KeyPolynomial

section GreedyPerturbation

variable {n : ℕ}

private lemma debt_eq_range {V₁ V₂ S₁ S₂ : Finset (Fin n)} {a b : ℕ}
    (hV : ∀ x : Fin n, a ≤ x.val → x.val < b → (x ∈ V₁ ↔ x ∈ V₂))
    (hS : ∀ x : Fin n, a ≤ x.val → x.val < b → (x ∈ S₁ ↔ x ∈ S₂))
    (h0 : greedyMatchDebt V₁ S₁ a = greedyMatchDebt V₂ S₂ a) :
    ∀ m, a ≤ m → m ≤ b → greedyMatchDebt V₁ S₁ m = greedyMatchDebt V₂ S₂ m := by
  intro m hm1 hm2
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm1
  induction t with
  | zero => simpa using h0
  | succ t ih =>
    have hlt_b : a + t < b := by omega
    have hih := ih (by omega) (by omega)
    rw [← Nat.add_assoc]
    by_cases hmn : a + t < n
    · let x : Fin n := ⟨a + t, hmn⟩
      have hx1 : a ≤ x.val := Nat.le_add_right a t
      have hx2 : x.val < b := hlt_b
      rw [greedyMatchDebt_step hmn, greedyMatchDebt_step hmn, hih]
      change (let d := greedyMatchDebt V₂ S₂ (a + t) + if x ∈ V₁ then 1 else 0
          if x ∈ S₁ ∧ 0 < d then d - 1 else d) =
        (let d := greedyMatchDebt V₂ S₂ (a + t) + if x ∈ V₂ then 1 else 0
          if x ∈ S₂ ∧ 0 < d then d - 1 else d)
      simp only [hV x hx1 hx2, hS x hx1 hx2]
    · rw [greedyMatchDebt_step_of_le (Nat.le_of_not_lt hmn),
        greedyMatchDebt_step_of_le (Nat.le_of_not_lt hmn), hih]

private lemma forall_range_ind {P : ℕ → Prop} {a b : ℕ} (h0 : P a)
    (hstep : ∀ m, a ≤ m → m < b → P m → P (m + 1)) :
    ∀ m, a ≤ m → m ≤ b → P m := by
  intro m hm1 hm2
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm1
  induction t with
  | zero => simpa using h0
  | succ t ih =>
    rw [← Nat.add_assoc]
    exact hstep (a + t) (Nat.le_add_right a t) (by omega) (ih (by omega) (by omega))

private lemma debt_inc_range {V₁ V₂ S₁ S₂ : Finset (Fin n)} {a b : ℕ} (hbn : b ≤ n)
    (hV : ∀ x : Fin n, a ≤ x.val → x.val < b → (x ∈ V₁ ↔ x ∈ V₂))
    (hS : ∀ x : Fin n, a ≤ x.val → x.val < b → (x ∈ S₁ ↔ x ∈ S₂))
    (hM : ∀ x : Fin n, a ≤ x.val → x.val < b → x ∈ S₂ →
      0 < greedyMatchDebt V₂ S₂ x.val + if x ∈ V₂ then 1 else 0)
    (h0 : greedyMatchDebt V₁ S₁ a = greedyMatchDebt V₂ S₂ a + 1) :
    ∀ m, a ≤ m → m ≤ b → greedyMatchDebt V₁ S₁ m = greedyMatchDebt V₂ S₂ m + 1 := by
  refine forall_range_ind h0 fun m hm1 hm2 ihm ↦ ?_
  have hmn : m < n := lt_of_lt_of_le hm2 hbn
  let x : Fin n := ⟨m, hmn⟩
  rw [greedyMatchDebt_step hmn, greedyMatchDebt_step hmn]
  change (let d := greedyMatchDebt V₁ S₁ x.val + if x ∈ V₁ then 1 else 0
      if x ∈ S₁ ∧ 0 < d then d - 1 else d) =
    (let d := greedyMatchDebt V₂ S₂ x.val + if x ∈ V₂ then 1 else 0
      if x ∈ S₂ ∧ 0 < d then d - 1 else d) + 1
  simp only [hV x hm1 hm2, hS x hm1 hm2]
  have hih' : greedyMatchDebt V₁ S₁ x.val = greedyMatchDebt V₂ S₂ x.val + 1 := ihm
  rw [hih']
  by_cases hxS : x ∈ S₂
  · have hp2 := hM x hm1 hm2 hxS
    have hp1 : 0 < greedyMatchDebt V₂ S₂ x.val + 1 + if x ∈ V₂ then 1 else 0 := by omega
    simp only [hxS, true_and, hp1, hp2, ite_true]; omega
  · simp only [hxS, false_and, ite_false]; omega

private lemma debt_dec_range {V₁ V₂ S₁ S₂ : Finset (Fin n)} {a b : ℕ} (hbn : b ≤ n)
    (hV : ∀ x : Fin n, a ≤ x.val → x.val < b → (x ∈ V₁ ↔ x ∈ V₂))
    (hS : ∀ x : Fin n, a ≤ x.val → x.val < b → (x ∈ S₁ ↔ x ∈ S₂))
    (hne1 : ∀ x : Fin n, a ≤ x.val → x.val < b → x ∈ S₂ →
      greedyMatchDebt V₂ S₂ x.val + (if x ∈ V₂ then 1 else 0) ≠ 1)
    (h0 : greedyMatchDebt V₁ S₁ a + 1 = greedyMatchDebt V₂ S₂ a) :
    ∀ m, a ≤ m → m ≤ b → greedyMatchDebt V₁ S₁ m + 1 = greedyMatchDebt V₂ S₂ m := by
  refine forall_range_ind h0 fun m hm1 hm2 ihm ↦ ?_
  have hmn : m < n := lt_of_lt_of_le hm2 hbn
  let x : Fin n := ⟨m, hmn⟩
  rw [greedyMatchDebt_step hmn, greedyMatchDebt_step hmn]
  change (let d := greedyMatchDebt V₁ S₁ x.val + if x ∈ V₁ then 1 else 0
      if x ∈ S₁ ∧ 0 < d then d - 1 else d) + 1 =
    (let d := greedyMatchDebt V₂ S₂ x.val + if x ∈ V₂ then 1 else 0
      if x ∈ S₂ ∧ 0 < d then d - 1 else d)
  simp only [hV x hm1 hm2, hS x hm1 hm2]
  have hih' : greedyMatchDebt V₁ S₁ x.val + 1 = greedyMatchDebt V₂ S₂ x.val := ihm
  by_cases hxS : x ∈ S₂
  · have hne := hne1 x hm1 hm2 hxS
    have hp1 : 0 < greedyMatchDebt V₁ S₁ x.val + if x ∈ V₂ then 1 else 0 := by omega
    have hp2 : 0 < greedyMatchDebt V₂ S₂ x.val + if x ∈ V₂ then 1 else 0 := by omega
    simp only [hxS, true_and, hp1, hp2, ite_true]; omega
  · simp only [hxS, false_and, ite_false]; omega

private lemma debt_zero_range {V S : Finset (Fin n)} {a b : ℕ} (hbn : b ≤ n)
    (hVS : ∀ x : Fin n, a ≤ x.val → x.val < b → x ∈ V → x ∈ S)
    (h0 : greedyMatchDebt V S a = 0) :
    (∀ m, a ≤ m → m ≤ b → greedyMatchDebt V S m = 0) ∧
    (∀ x : Fin n, a ≤ x.val → x.val < b → x ∈ greedyMatch V S → x ∈ V) := by
  have hall : ∀ m, a ≤ m → m ≤ b → greedyMatchDebt V S m = 0 := by
    refine forall_range_ind h0 fun m hm1 hm2 ihm ↦ ?_
    have hmn : m < n := lt_of_lt_of_le hm2 hbn
    let x : Fin n := ⟨m, hmn⟩
    rw [greedyMatchDebt_step hmn]
    change (let d := greedyMatchDebt V S x.val + if x ∈ V then 1 else 0
        if x ∈ S ∧ 0 < d then d - 1 else d) = 0
    have hih' : greedyMatchDebt V S x.val = 0 := ihm
    rw [hih', Nat.zero_add]
    by_cases hxV : x ∈ V
    · simp [hxV, hVS x hm1 hm2 hxV]
    · simp [hxV]
  refine ⟨hall, fun x hx1 hx2 hxM ↦ ?_⟩
  have hpos := (mem_greedyMatch_iff.mp hxM).2
  rw [hall x.val hx1 (le_of_lt hx2), Nat.zero_add] at hpos
  by_contra hxV; simp [hxV] at hpos

/-- Perturbation (insert): adding `q ∉ S` either leaves `greedyMatch V S` unchanged (with `q`
unmatched) or replaces one `q' > q` of `greedyMatch V S` by `q`. -/
theorem greedyMatch_insert_set {V S : Finset (Fin n)} (hgale : GaleSetLe V S)
    {q : Fin n} (hqS : q ∉ S) :
    let S' := insert q S
    let M := greedyMatch V S
    let M' := greedyMatch V S'
    (M' = M ∧ q ∉ M') ∨
    (∃ q' : Fin n, q < q' ∧ q' ∈ M ∧ M' = insert q (M.erase q')) := by
  intro S' M M'
  have hS_ne : ∀ x : Fin n, x ≠ q → (x ∈ S' ↔ x ∈ S) := fun x hx ↦ by simp [S', hx]
  have hd_le := debt_eq_range (V₁ := V) (V₂ := V) (S₁ := S') (S₂ := S) (a := 0) (b := q.val)
    (fun _ _ _ ↦ Iff.rfl) (fun x _ hx ↦ hS_ne x (Fin.ne_of_lt hx)) rfl
  have hd_q : greedyMatchDebt V S' q.val = greedyMatchDebt V S q.val :=
    hd_le q.val (Nat.zero_le _) le_rfl
  by_cases hdq : 0 < greedyMatchDebt V S q.val + if q ∈ V then 1 else 0
  · right
    have hd_succ : greedyMatchDebt V S' (q.val + 1) + 1 = greedyMatchDebt V S (q.val + 1) := by
      rw [greedyMatchDebt_step q.isLt, greedyMatchDebt_step q.isLt, hd_q, Fin.eta q q.isLt]
      have hqS' : q ∈ S' := Finset.mem_insert_self q S
      simp only [hqS', hdq, and_self, ite_true, hqS, false_and, ite_false]; omega
    let Q : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦
      q < x ∧ x ∈ S ∧ greedyMatchDebt V S x.val + (if x ∈ V then 1 else 0) = 1
    have hQne : Q.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hfin := debt_dec_range (V₁ := V) (V₂ := V) (S₁ := S') (S₂ := S) (a := q.val + 1) (b := n)
        le_rfl (fun _ _ _ ↦ Iff.rfl) (fun x hx _ ↦ hS_ne x (by intro h; subst h; omega))
        (fun x hx _ hxS h1 ↦ by
          have : x ∈ Q := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Fin.lt_def.mpr (by omega), hxS, h1⟩
          rw [hemp] at this; exact Finset.notMem_empty _ this)
        hd_succ n (Nat.succ_le_of_lt q.isLt) le_rfl
      have h0 := (greedyMatchDebt_eq_zero_iff_galeSetLe V S).mpr hgale; omega
    let q' : Fin n := Q.min' hQne
    have hq'_mem : q' ∈ Q := Finset.min'_mem Q hQne
    rcases (Finset.mem_filter.mp hq'_mem).2 with ⟨hqq', hq'S, hq'd⟩
    have hdiff := debt_dec_range (V₁ := V) (V₂ := V) (S₁ := S') (S₂ := S) (a := q.val + 1) (b :=
        q'.val)
      (le_of_lt q'.isLt) (fun _ _ _ ↦ Iff.rfl) (fun x hx _ ↦ hS_ne x (by intro h; subst h; omega))
      (fun x hx1 hx2 hxS h1 ↦ not_le_of_gt (Fin.lt_def.mpr hx2)
        (Finset.min'_le Q x (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Fin.lt_def.mpr (by omega), hxS, h1⟩))) hd_succ
    have hd_q' := hdiff q'.val (Nat.succ_le_of_lt hqq') le_rfl
    have hd_succ_q' : greedyMatchDebt V S' (q'.val + 1) = greedyMatchDebt V S (q'.val + 1) := by
      rw [greedyMatchDebt_step q'.isLt, greedyMatchDebt_step q'.isLt, Fin.eta q' q'.isLt]
      have hq'S' : q' ∈ S' := Finset.mem_insert_of_mem hq'S
      have hnot0 : ¬ 0 < greedyMatchDebt V S' q'.val + if q' ∈ V then 1 else 0 := by omega
      have hpos : 0 < greedyMatchDebt V S q'.val + if q' ∈ V then 1 else 0 := by omega
      simp only [hq'S', hnot0, and_false, ite_false, hq'S, hpos, and_self, ite_true]; omega
    have hd_ge := debt_eq_range (V₁ := V) (V₂ := V) (S₁ := S') (S₂ := S) (a := q'.val + 1) (b := n)
      (fun _ _ _ ↦ Iff.rfl)
      (fun x hx _ ↦ hS_ne x (by intro h; subst h; have := Fin.lt_def.mp hqq'; omega)) hd_succ_q'
    refine ⟨q', hqq', mem_greedyMatch_iff.mpr ⟨hq'S, by omega⟩, ?_⟩
    ext x; simp only [M', M, mem_greedyMatch_iff, Finset.mem_insert, Finset.mem_erase]
    rcases lt_trichotomy x q with hlt | rfl | hgt
    · simp only [hlt.ne, (hlt.trans hqq').ne, ne_eq, not_false_eq_true, false_or, true_and,
        hS_ne x hlt.ne, hd_le x.val (Nat.zero_le _) (le_of_lt hlt)]
    · have hxS' : x ∈ S' := Finset.mem_insert_self x S
      simp only [hxS', true_and, hd_q, hdq, true_or]
    · rcases lt_trichotomy x q' with hlt' | rfl | hgt'
      · simp only [hgt.ne', hlt'.ne, ne_eq, not_false_eq_true, false_or, true_and, hS_ne x hgt.ne']
        refine and_congr_right fun hxS ↦ ?_
        have hd_x := hdiff x.val (Nat.succ_le_of_lt hgt) (le_of_lt hlt')
        have hne1 : greedyMatchDebt V S x.val + (if x ∈ V then 1 else 0) ≠ 1 := fun h1 ↦
          not_le_of_gt hlt' (Finset.min'_le Q x
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hxS, h1⟩))
        omega
      · simp only [hqq'.ne', ne_eq, not_true_eq_false, false_or, false_and, iff_false, not_and]
        intro _; omega
      · simp only [(hqq'.trans hgt').ne', hgt'.ne', ne_eq, not_false_eq_true, false_or, true_and,
          hS_ne x (hqq'.trans hgt').ne', hd_ge x.val (Nat.succ_le_of_lt hgt') (le_of_lt x.isLt)]
  · left
    have hd_succ : greedyMatchDebt V S' (q.val + 1) = greedyMatchDebt V S (q.val + 1) := by
      rw [greedyMatchDebt_step q.isLt, greedyMatchDebt_step q.isLt, hd_q, Fin.eta q q.isLt]
      simp only [hdq, and_false, ite_false]
    have hd_ge := debt_eq_range (V₁ := V) (V₂ := V) (S₁ := S') (S₂ := S) (a := q.val + 1) (b := n)
      (fun _ _ _ ↦ Iff.rfl) (fun x hx _ ↦ hS_ne x (by intro h; subst h; omega)) hd_succ
    refine ⟨?_, by simp [M', hd_q, hdq]⟩
    ext x; simp only [M', M, mem_greedyMatch_iff]
    rcases lt_trichotomy x q with hlt | rfl | hgt
    · simp only [hS_ne x hlt.ne, hd_le x.val (Nat.zero_le _) (le_of_lt hlt)]
    · simp [hd_q, hdq]
    · simp only [hS_ne x hgt.ne', hd_ge x.val (Nat.succ_le_of_lt hgt) (le_of_lt x.isLt)]

/-- Perturbation (erase): removing `p ∈ S` while preserving `GaleSetLe` either leaves `greedyMatch`
unchanged (if `p ∉ M`) or replaces `p` by the smallest `r > p` in `S \ M`. -/
theorem greedyMatch_erase_set {V S : Finset (Fin n)} {p : Fin n} (hpS : p ∈ S)
    (hgale' : GaleSetLe V (S.erase p)) :
    let S' := S.erase p
    let M := greedyMatch V S
    let M' := greedyMatch V S'
    (p ∉ M ∧ M' = M) ∨
    (p ∈ M ∧ ∃ r : Fin n, p < r ∧ r ∈ S ∧ r ∉ M ∧
      (∀ y : Fin n, p < y → y ∈ S → y ∉ M → r ≤ y) ∧ M' = insert r (M.erase p)) := by
  intro S' M M'
  have hS_ne : ∀ x : Fin n, x ≠ p → (x ∈ S' ↔ x ∈ S) := fun x hx ↦ by simp [S', hx]
  have hd_le := debt_eq_range (V₁ := V) (V₂ := V) (S₁ := S') (S₂ := S) (a := 0) (b := p.val)
    (fun _ _ _ ↦ Iff.rfl) (fun x _ hx ↦ hS_ne x (Fin.ne_of_lt hx)) rfl
  have hd_p : greedyMatchDebt V S' p.val = greedyMatchDebt V S p.val :=
    hd_le p.val (Nat.zero_le _) le_rfl
  by_cases hpM : p ∈ M
  · right
    have hdp_pos := (mem_greedyMatch_iff.mp hpM).2
    have hd_succ : greedyMatchDebt V S' (p.val + 1) = greedyMatchDebt V S (p.val + 1) + 1 := by
      rw [greedyMatchDebt_step p.isLt, greedyMatchDebt_step p.isLt, hd_p, Fin.eta p p.isLt]
      have hpS' : p ∉ S' := Finset.notMem_erase p S
      simp only [hpS', false_and, ite_false, hpS, hdp_pos, and_self, ite_true]; omega
    let R : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ p < x ∧ x ∈ S ∧ x ∉ M
    have hRne : R.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hfin := debt_inc_range (V₁ := V) (V₂ := V) (S₁ := S') (S₂ := S) (a := p.val + 1) (b := n)
        le_rfl (fun _ _ _ ↦ Iff.rfl) (fun x hx _ ↦ hS_ne x (by intro h; subst h; omega))
        (fun x hx _ hxS ↦ by
          by_contra hnot
          have : x ∈ R := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Fin.lt_def.mpr (by omega), hxS,
              fun h ↦ hnot (mem_greedyMatch_iff.mp h).2⟩
          rw [hemp] at this; exact Finset.notMem_empty _ this)
        hd_succ n (Nat.succ_le_of_lt p.isLt) le_rfl
      have h0' := (greedyMatchDebt_eq_zero_iff_galeSetLe V S').mpr hgale'; omega
    let r : Fin n := R.min' hRne
    have hr_mem : r ∈ R := Finset.min'_mem R hRne
    rcases (Finset.mem_filter.mp hr_mem).2 with ⟨hpr, hrS, hrNotM⟩
    have hdiff := debt_inc_range (V₁ := V) (V₂ := V) (S₁ := S') (S₂ := S) (a := p.val + 1) (b :=
        r.val)
      (le_of_lt r.isLt) (fun _ _ _ ↦ Iff.rfl) (fun x hx _ ↦ hS_ne x (by intro h; subst h; omega))
      (fun x hx1 hx2 hxS ↦ by
        by_contra hnot
        exact not_le_of_gt (Fin.lt_def.mpr hx2) (Finset.min'_le R x (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Fin.lt_def.mpr (by omega), hxS,
            fun h ↦ hnot (mem_greedyMatch_iff.mp h).2⟩)))
      hd_succ
    have hd_r := hdiff r.val (Nat.succ_le_of_lt hpr) le_rfl
    have hd_r0 : greedyMatchDebt V S r.val + (if r ∈ V then 1 else 0) = 0 := by
      have : ¬ 0 < greedyMatchDebt V S r.val + if r ∈ V then 1 else 0 :=
        fun h ↦ hrNotM (mem_greedyMatch_iff.mpr ⟨hrS, h⟩)
      omega
    have hd_succ_r : greedyMatchDebt V S' (r.val + 1) = greedyMatchDebt V S (r.val + 1) := by
      rw [greedyMatchDebt_step r.isLt, greedyMatchDebt_step r.isLt, Fin.eta r r.isLt, hd_r]
      have hrS' : r ∈ S' := Finset.mem_erase.mpr ⟨hpr.ne', hrS⟩
      have hp1 : 0 < greedyMatchDebt V S r.val + 1 + if r ∈ V then 1 else 0 := by omega
      have hn2 : ¬ 0 < greedyMatchDebt V S r.val + if r ∈ V then 1 else 0 := by omega
      simp only [hrS', hp1, and_self, ite_true, hn2, and_false, ite_false]; omega
    have hd_ge := debt_eq_range (V₁ := V) (V₂ := V) (S₁ := S') (S₂ := S) (a := r.val + 1) (b := n)
      (fun _ _ _ ↦ Iff.rfl)
      (fun x hx _ ↦ hS_ne x (by intro h; subst h; have := Fin.lt_def.mp hpr; omega)) hd_succ_r
    refine ⟨hpM, r, hpr, hrS, hrNotM, fun y hy1 hy2 hy3 ↦
      Finset.min'_le R y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1, hy2, hy3⟩), ?_⟩
    ext x; simp only [M', M, mem_greedyMatch_iff, Finset.mem_insert, Finset.mem_erase]
    rcases lt_trichotomy x p with hlt | rfl | hgt
    · simp only [(hlt.trans hpr).ne, hlt.ne, ne_eq, not_false_eq_true, false_or, true_and,
        hS_ne x hlt.ne, hd_le x.val (Nat.zero_le _) (le_of_lt hlt)]
    · simp [S', hpr.ne]
    · rcases lt_trichotomy x r with hlt' | rfl | hgt'
      · simp only [hlt'.ne, hgt.ne', ne_eq, not_false_eq_true, false_or, true_and, hS_ne x hgt.ne']
        refine and_congr_right fun hxS ↦ ?_
        have hd_x := hdiff x.val (Nat.succ_le_of_lt hgt) (le_of_lt hlt')
        have hxM : x ∈ M := by
          by_contra hnotM
          exact not_le_of_gt hlt' (Finset.min'_le R x
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hxS, hnotM⟩))
        have hpos := (mem_greedyMatch_iff.mp hxM).2; omega
      · have hrS' : r ∈ S' := Finset.mem_erase.mpr ⟨hpr.ne', hrS⟩
        simp only [hrS', hd_r, true_and, true_or, iff_true]; omega
      · simp only [hgt'.ne', (hpr.trans hgt').ne', ne_eq, not_false_eq_true, false_or, true_and,
          hS_ne x (hpr.trans hgt').ne', hd_ge x.val (Nat.succ_le_of_lt hgt') (le_of_lt x.isLt)]
  · left
    have hdp0 : ¬ 0 < greedyMatchDebt V S p.val + if p ∈ V then 1 else 0 :=
      fun h ↦ hpM (mem_greedyMatch_iff.mpr ⟨hpS, h⟩)
    have hd_succ : greedyMatchDebt V S' (p.val + 1) = greedyMatchDebt V S (p.val + 1) := by
      rw [greedyMatchDebt_step p.isLt, greedyMatchDebt_step p.isLt, hd_p, Fin.eta p p.isLt]
      simp only [hdp0, and_false, ite_false]
    have hd_ge := debt_eq_range (V₁ := V) (V₂ := V) (S₁ := S') (S₂ := S) (a := p.val + 1) (b := n)
      (fun _ _ _ ↦ Iff.rfl) (fun x hx _ ↦ hS_ne x (by intro h; subst h; omega)) hd_succ
    refine ⟨hpM, ?_⟩
    ext x; simp only [M', M, mem_greedyMatch_iff]
    rcases lt_trichotomy x p with hlt | rfl | hgt
    · simp only [hS_ne x hlt.ne, hd_le x.val (Nat.zero_le _) (le_of_lt hlt)]
    · simp [hd_p, hdp0]
    · simp only [hS_ne x hgt.ne', hd_ge x.val (Nat.succ_le_of_lt hgt) (le_of_lt x.isLt)]

/-- Perturbation (source shift down): replacing `j ∈ V` by `i ∉ V` (`i < j`) preserves `GaleSetLe`
and either leaves `greedyMatch` unchanged or replaces one `q ∈ M` by `p ∈ S \ M` with `p < q`. -/
theorem greedyMatch_shiftSrc_down {V S : Finset (Fin n)} (hgale : GaleSetLe V S)
    {i j : Fin n} (hij : i < j) (hjV : j ∈ V) (hiV : i ∉ V) :
    let V' := insert i (V.erase j)
    let M := greedyMatch V S
    let M' := greedyMatch V' S
    GaleSetLe V' S ∧
      (M' = M ∨ ∃ p q : Fin n, p < q ∧ p ∈ S ∧ p ∉ M ∧ q ∈ M ∧ M' = insert p (M.erase q)) := by
  intro V' M M'
  have hgale' : GaleSetLe V' S := fun m ↦ le_trans (by
    by_cases hmj : m ≤ j
    · by_cases hmi : m ≤ i
      · have h1 : V'.filter (m ≤ ·) = insert i ((V.filter (m ≤ ·)).erase j) := by
          ext x; simp only [V', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          exact ⟨fun ⟨h, hmx⟩ ↦ h.elim Or.inl fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1, h2, hmx⟩,
            fun h ↦ h.elim (fun h1 ↦ ⟨Or.inl h1, h1 ▸ hmi⟩)
              fun ⟨h1, h2, h3⟩ ↦ ⟨Or.inr ⟨h1, h2⟩, h3⟩⟩
        have hj_mem : j ∈ V.filter (m ≤ ·) := Finset.mem_filter.mpr ⟨hjV, hmj⟩
        have hi_not : i ∉ (V.filter (m ≤ ·)).erase j :=
          fun h ↦ hiV (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
        rw [h1, Finset.card_insert_of_notMem hi_not, Finset.card_erase_of_mem hj_mem]
        have := Finset.card_pos.mpr ⟨j, hj_mem⟩; omega
      · exact Finset.card_le_card fun x hx ↦ by
          rcases Finset.mem_filter.mp hx with ⟨hxV', hmx⟩
          rcases Finset.mem_insert.mp hxV' with rfl | hxer
          · exact absurd hmx hmi
          · exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hxer, hmx⟩
    · exact Finset.card_le_card fun x hx ↦ by
        rcases Finset.mem_filter.mp hx with ⟨hxV', hmx⟩
        rcases Finset.mem_insert.mp hxV' with rfl | hxer
        · exact absurd (hmx.trans hij.le) hmj
        · exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hxer, hmx⟩) (hgale m)
  refine ⟨hgale', ?_⟩
  have hV_ne : ∀ x : Fin n, x ≠ i → x ≠ j → (x ∈ V' ↔ x ∈ V) :=
    fun x h1 h2 ↦ by simp [V', h1, h2]
  have hd_le := debt_eq_range (V₁ := V') (V₂ := V) (S₁ := S) (S₂ := S) (a := 0) (b := i.val)
    (fun x _ hx ↦ hV_ne x (Fin.ne_of_lt hx) (Fin.ne_of_lt (lt_trans hx hij)))
    (fun _ _ _ ↦ Iff.rfl) rfl
  have hd_i : greedyMatchDebt V' S i.val = greedyMatchDebt V S i.val :=
    hd_le i.val (Nat.zero_le _) le_rfl
  have hiV' : i ∈ V' := Finset.mem_insert_self i _
  have hjV' : j ∉ V' := by simp [V', hij.ne']
  let P : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ i ≤ x ∧ x < j ∧ x ∈ S ∧ x ∉ M
  by_cases hPne : P.Nonempty
  · right
    let p : Fin n := P.min' hPne
    have hp_mem : p ∈ P := Finset.min'_mem P hPne
    rcases (Finset.mem_filter.mp hp_mem).2 with ⟨hip, hpj, hpS, hpNotM⟩
    have hd_before_p : ∀ m, i.val + 1 ≤ m → m ≤ p.val →
        greedyMatchDebt V' S m = greedyMatchDebt V S m + 1 := by
      intro m him hmp
      have hi_lt_p : i < p := Fin.lt_def.mpr (by omega)
      have hd_succ_i : greedyMatchDebt V' S (i.val + 1) = greedyMatchDebt V S (i.val + 1) + 1 := by
        rw [greedyMatchDebt_step i.isLt, greedyMatchDebt_step i.isLt, hd_i, Fin.eta i i.isLt]
        by_cases hiS : i ∈ S
        · have hiM : i ∈ M := by
            by_contra hnotM; exact not_le_of_gt hi_lt_p
              (Finset.min'_le P i
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hij, hiS, hnotM⟩))
          have hpos : 0 < greedyMatchDebt V S i.val + 0 := by
            have h1 := (mem_greedyMatch_iff.mp hiM).2; simp only [hiV, ite_false] at h1; exact h1
          have hpos' : 0 < greedyMatchDebt V S i.val + 1 := by omega
          simp only [hiV', hiV, ite_true, ite_false, hiS, true_and, hpos, hpos']; omega
        · simp only [hiV', hiV, ite_true, ite_false, hiS, false_and, ite_false, Nat.add_zero]
      exact debt_inc_range (le_of_lt p.isLt)
        (fun x hx1 hx2 ↦ hV_ne x (by intro h; subst h; omega) (Fin.ne_of_lt (lt_trans hx2 hpj)))
        (fun _ _ _ ↦ Iff.rfl)
        (fun x hx1 hx2 hxS ↦ by
          by_contra hnot
          exact not_le_of_gt (Fin.lt_def.mpr hx2) (Finset.min'_le P x (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Fin.le_def.mpr (by omega), lt_trans (Fin.lt_def.mpr hx2) hpj, hxS,
              fun h ↦ hnot (mem_greedyMatch_iff.mp h).2⟩)))
        hd_succ_i m him hmp
    have hdp0 : greedyMatchDebt V S p.val + (if p ∈ V then 1 else 0) = 0 := by
      have : ¬ 0 < greedyMatchDebt V S p.val + if p ∈ V then 1 else 0 :=
        fun h ↦ hpNotM (mem_greedyMatch_iff.mpr ⟨hpS, h⟩)
      omega
    have hd_succ_p : greedyMatchDebt V' S (p.val + 1) = greedyMatchDebt V S (p.val + 1) := by
      rw [greedyMatchDebt_step p.isLt, greedyMatchDebt_step p.isLt, Fin.eta p p.isLt]
      rcases hip.eq_or_lt with hEq | hlt
      · rw [← hEq] at hdp0 ⊢
        have hnot : ¬ 0 < greedyMatchDebt V S i.val + 0 := by
          simp only [hiV, ite_false] at hdp0; omega
        have hpos : 0 < greedyMatchDebt V S i.val + 1 := by omega
        have hiS : i ∈ S := hEq ▸ hpS
        simp only [hd_i, hiV', hiV, ite_true, ite_false, hiS, true_and, hpos, hnot]; omega
      · have hd_p := hd_before_p p.val (Nat.succ_le_of_lt hlt) le_rfl
        have hp1 : 0 < greedyMatchDebt V S p.val + 1 + if p ∈ V then 1 else 0 := by omega
        have hn2 : ¬ 0 < greedyMatchDebt V S p.val + if p ∈ V then 1 else 0 := by omega
        simp only [hd_p, hV_ne p hlt.ne' hpj.ne, hpS, true_and, hp1, hn2, ite_true, ite_false]
        omega
    have hd_p_to_j := debt_eq_range (V₁ := V') (V₂ := V) (S₁ := S) (S₂ := S)
      (a := p.val + 1) (b := j.val)
      (fun x hx1 hx2 ↦ hV_ne x (by intro h; subst h; have := Fin.le_def.mp hip; omega)
        (Fin.ne_of_lt hx2)) (fun _ _ _ ↦ Iff.rfl) hd_succ_p
    have hd_j : greedyMatchDebt V' S j.val = greedyMatchDebt V S j.val :=
      hd_p_to_j j.val (Nat.succ_le_of_lt hpj) le_rfl
    let Q : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦
      j ≤ x ∧ x ∈ S ∧ greedyMatchDebt V S x.val + (if x ∈ V then 1 else 0) = 1
    have hdiff_j_of : (j ∈ S → greedyMatchDebt V S j.val + (if j ∈ V then 1 else 0) ≠ 1) →
        greedyMatchDebt V' S (j.val + 1) + 1 = greedyMatchDebt V S (j.val + 1) := by
      intro hne
      rw [greedyMatchDebt_step j.isLt, greedyMatchDebt_step j.isLt, hd_j, Fin.eta j j.isLt]
      by_cases hjS : j ∈ S
      · have hne1 := hne hjS; simp only [hjV, ite_true] at hne1
        have hp1 : 0 < greedyMatchDebt V S j.val + 0 := by omega
        have hp2 : 0 < greedyMatchDebt V S j.val + 1 := by omega
        simp only [hjV', hjV, ite_false, ite_true, hjS, true_and, hp1, hp2]; omega
      · simp only [hjV', hjV, ite_false, ite_true, hjS, false_and, Nat.add_zero]
    have hQne : Q.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hne_j : j ∈ S → greedyMatchDebt V S j.val + (if j ∈ V then 1 else 0) ≠ 1 :=
        fun hjS h1 ↦ by
          have : j ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hjS, h1⟩
          rw [hemp] at this; exact Finset.notMem_empty _ this
      have hfin := debt_dec_range (V₁ := V') (V₂ := V) (S₁ := S) (S₂ := S) (a := j.val + 1) (b := n)
        le_rfl (fun x hx _ ↦ hV_ne x (by intro h; subst h; have := Fin.lt_def.mp hij; omega)
          (by intro h; subst h; omega)) (fun _ _ _ ↦ Iff.rfl)
        (fun x hx _ hxS h1 ↦ by
          have : x ∈ Q := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Fin.le_def.mpr (by omega), hxS, h1⟩
          rw [hemp] at this; exact Finset.notMem_empty _ this)
        (hdiff_j_of hne_j) n (Nat.succ_le_of_lt j.isLt) le_rfl
      have h0 := (greedyMatchDebt_eq_zero_iff_galeSetLe V S).mpr hgale; omega
    let q : Fin n := Q.min' hQne
    have hq_mem : q ∈ Q := Finset.min'_mem Q hQne
    rcases (Finset.mem_filter.mp hq_mem).2 with ⟨hjq, hqS, hqd⟩
    have hpq : p < q := lt_of_lt_of_le hpj hjq
    have hdiff_jq : ∀ m, j.val + 1 ≤ m → m ≤ q.val →
        greedyMatchDebt V' S m + 1 = greedyMatchDebt V S m := fun m hjm hmq ↦
      debt_dec_range (le_of_lt q.isLt)
        (fun x hx _ ↦ hV_ne x (by intro h; subst h; have := Fin.lt_def.mp hij; omega)
          (by intro h; subst h; omega)) (fun _ _ _ ↦ Iff.rfl)
        (fun x hx1 hx2 hxS h1 ↦ not_le_of_gt (Fin.lt_def.mpr hx2) (Finset.min'_le Q x
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr (by omega), hxS, h1⟩)))
        (hdiff_j_of fun hjS h1 ↦ not_le_of_gt (Fin.lt_def.mpr (by omega))
          (Finset.min'_le Q j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hjS, h1⟩)))
        m hjm hmq
    have hd_succ_q : greedyMatchDebt V' S (q.val + 1) = greedyMatchDebt V S (q.val + 1) := by
      rw [greedyMatchDebt_step q.isLt, greedyMatchDebt_step q.isLt, Fin.eta q q.isLt]
      rcases hjq.eq_or_lt with hEq | hlt
      · rw [← hEq] at hqd hqS ⊢
        simp only [hjV, ite_true] at hqd
        have hn1 : ¬ 0 < greedyMatchDebt V S j.val + 0 := by omega
        have hp2 : 0 < greedyMatchDebt V S j.val + 1 := by omega
        simp only [hd_j, hjV', hjV, ite_false, ite_true, hqS, true_and, hn1, hp2]; omega
      · have hd_q := hdiff_jq q.val (Nat.succ_le_of_lt hlt) le_rfl
        have hn1 : ¬ 0 < greedyMatchDebt V' S q.val + if q ∈ V then 1 else 0 := by omega
        have hp2 : 0 < greedyMatchDebt V S q.val + if q ∈ V then 1 else 0 := by omega
        simp only [hV_ne q (hij.trans hlt).ne' hlt.ne', hqS, true_and, hn1, hp2,
          ite_false, ite_true]
        omega
    have hd_ge := debt_eq_range (V₁ := V') (V₂ := V) (S₁ := S) (S₂ := S) (a := q.val + 1) (b := n)
      (fun x hx _ ↦ hV_ne x
        (by intro h; subst h; have := Fin.lt_def.mp (hij.trans_le hjq); omega)
        (by intro h; subst h; have := Fin.le_def.mp hjq; omega)) (fun _ _ _ ↦ Iff.rfl) hd_succ_q
    refine ⟨p, q, hpq, hpS, hpNotM, mem_greedyMatch_iff.mpr ⟨hqS, by omega⟩, ?_⟩
    ext x; simp only [M', M, mem_greedyMatch_iff, Finset.mem_insert, Finset.mem_erase]
    rcases lt_trichotomy x p with hlt_p | rfl | hgt_p
    · simp only [hlt_p.ne, (hlt_p.trans hpq).ne, ne_eq, not_false_eq_true, false_or, true_and]
      by_cases hxi : x < i
      · simp only [hd_le x.val (Nat.zero_le _) (le_of_lt hxi),
          hV_ne x hxi.ne (hxi.trans hij).ne]
      · push Not at hxi
        refine and_congr_right fun hxS ↦ ?_
        have hxM : x ∈ M := by
          by_contra hnotM; exact not_le_of_gt hlt_p (Finset.min'_le P x
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi, hlt_p.trans hpj, hxS, hnotM⟩))
        have hpos := (mem_greedyMatch_iff.mp hxM).2
        rcases hxi.eq_or_lt with hEq | hgt_i
        · rw [← hEq] at hpos ⊢; simp only [hd_i, hiV', ite_true]; omega
        · simp only [hd_before_p x.val (Nat.succ_le_of_lt hgt_i) (le_of_lt hlt_p),
            hV_ne x hgt_i.ne' (hlt_p.trans hpj).ne]; omega
    · simp only [hpS, true_and, true_or, iff_true]
      rcases hip.eq_or_lt with hEq | hgt_i
      · rw [← hEq]; simp only [hd_i, hiV', ite_true]; omega
      · rw [hd_before_p p.val (Nat.succ_le_of_lt hgt_i) le_rfl]; omega
    · rcases lt_trichotomy x q with hlt_q | rfl | hgt_q
      · simp only [hgt_p.ne', hlt_q.ne, ne_eq, not_false_eq_true, false_or, true_and]
        rcases lt_trichotomy x j with hlt_j | rfl | hgt_j
        · simp only [hd_p_to_j x.val (Nat.succ_le_of_lt hgt_p) (le_of_lt hlt_j),
            hV_ne x (lt_of_le_of_lt hip hgt_p).ne' hlt_j.ne]
        · refine and_congr_right fun hxS ↦ ?_
          have hne1 : greedyMatchDebt V S x.val + (if x ∈ V then 1 else 0) ≠ 1 := fun h1 ↦
            not_le_of_gt hlt_q
              (Finset.min'_le Q x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hxS, h1⟩))
          simp only [hd_j, hjV', hjV, ite_false, ite_true] at hne1 ⊢; omega
        · refine and_congr_right fun hxS ↦ ?_
          have hne1 : greedyMatchDebt V S x.val + (if x ∈ V then 1 else 0) ≠ 1 := fun h1 ↦
            not_le_of_gt hlt_q
              (Finset.min'_le Q x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt_j.le, hxS, h1⟩))
          have hd_x := hdiff_jq x.val (Nat.succ_le_of_lt hgt_j) (le_of_lt hlt_q)
          simp only [hV_ne x (hij.trans hgt_j).ne' hgt_j.ne']; omega
      · simp only [hpq.ne', ne_eq, not_true_eq_false, false_or, false_and, iff_false, not_and]
        intro _
        rcases hjq.eq_or_lt with hEq | hgt_j
        · rw [← hEq] at hqd ⊢; simp only [hd_j, hjV', hjV, ite_false, ite_true] at hqd ⊢; omega
        · have hd_q := hdiff_jq q.val (Nat.succ_le_of_lt hgt_j) le_rfl
          simp only [hV_ne q (hij.trans hgt_j).ne' hgt_j.ne']; omega
      · simp only [(hpq.trans hgt_q).ne', hgt_q.ne', ne_eq, not_false_eq_true, false_or, true_and,
          hd_ge x.val (Nat.succ_le_of_lt hgt_q) (le_of_lt x.isLt),
          hV_ne x ((hij.trans_le hjq).trans hgt_q).ne' (lt_of_le_of_lt hjq hgt_q).ne']
  · left
    rw [Finset.not_nonempty_iff_eq_empty] at hPne
    have hall_M : ∀ x : Fin n, i ≤ x → x < j → x ∈ S → x ∈ M := fun x hix hxj hxS ↦ by
      by_contra hnotM
      have : x ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hix, hxj, hxS, hnotM⟩
      rw [hPne] at this; exact Finset.notMem_empty _ this
    have hd_succ_i : greedyMatchDebt V' S (i.val + 1) = greedyMatchDebt V S (i.val + 1) + 1 := by
      rw [greedyMatchDebt_step i.isLt, greedyMatchDebt_step i.isLt, hd_i, Fin.eta i i.isLt]
      by_cases hiS : i ∈ S
      · have hpos : 0 < greedyMatchDebt V S i.val + 0 := by
          have h1 := (mem_greedyMatch_iff.mp (hall_M i le_rfl hij hiS)).2
          simp only [hiV, ite_false] at h1; exact h1
        have hpos' : 0 < greedyMatchDebt V S i.val + 1 := by omega
        simp only [hiV', hiV, ite_true, ite_false, hiS, true_and, hpos, hpos']; omega
      · simp only [hiV', hiV, ite_true, ite_false, hiS, false_and, ite_false, Nat.add_zero]
    have hd_mid := debt_inc_range (V₁ := V') (V₂ := V) (S₁ := S) (S₂ := S)
      (a := i.val + 1) (b := j.val) (le_of_lt j.isLt)
      (fun x hx1 hx2 ↦ hV_ne x (by intro h; subst h; omega) (Fin.ne_of_lt hx2))
      (fun _ _ _ ↦ Iff.rfl)
      (fun x hx1 hx2 hxS ↦ (mem_greedyMatch_iff.mp
        (hall_M x (Fin.le_def.mpr (by omega)) (Fin.lt_def.mpr hx2) hxS)).2) hd_succ_i
    have hd_j := hd_mid j.val (Nat.succ_le_of_lt hij) le_rfl
    have hd_succ_j : greedyMatchDebt V' S (j.val + 1) = greedyMatchDebt V S (j.val + 1) := by
      rw [greedyMatchDebt_step j.isLt, greedyMatchDebt_step j.isLt, Fin.eta j j.isLt, hd_j]
      simp only [hjV', hjV, ite_false, ite_true, Nat.add_zero]
    have hd_ge := debt_eq_range (V₁ := V') (V₂ := V) (S₁ := S) (S₂ := S) (a := j.val + 1) (b := n)
      (fun x hx _ ↦ hV_ne x (by intro h; subst h; have := Fin.lt_def.mp hij; omega)
        (by intro h; subst h; omega)) (fun _ _ _ ↦ Iff.rfl) hd_succ_j
    ext x; simp only [M', M, mem_greedyMatch_iff]
    rcases lt_trichotomy x i with hlt | rfl | hgt
    · simp only [hd_le x.val (Nat.zero_le _) (le_of_lt hlt), hV_ne x hlt.ne (hlt.trans hij).ne]
    · refine and_congr_right fun hxS ↦ ?_
      have hpos := (mem_greedyMatch_iff.mp (hall_M x le_rfl hij hxS)).2
      simp only [hd_i, hiV', ite_true]; omega
    · rcases lt_trichotomy x j with hlt_j | rfl | hgt_j
      · refine and_congr_right fun hxS ↦ ?_
        have hpos := (mem_greedyMatch_iff.mp (hall_M x hgt.le hlt_j hxS)).2
        simp only [hd_mid x.val (Nat.succ_le_of_lt hgt) (le_of_lt hlt_j), hV_ne x hgt.ne' hlt_j.ne]
        omega
      · simp only [hd_j, hjV', hjV, ite_false, ite_true, Nat.add_zero]
      · simp only [hd_ge x.val (Nat.succ_le_of_lt hgt_j) (le_of_lt x.isLt),
          hV_ne x (hij.trans hgt_j).ne' hgt_j.ne']

/-- Perturbation (Kohnert drop): dropping `r ∈ S` to `r' ∉ S` (`r' < r`) when `r ∉ V` and every
`s ∈ (r', r) ∩ V` lies in `S` preserves `GaleSetLe` and modifies `greedyMatch` in one of three
exact ways. -/
theorem greedyMatch_dropSet {V S : Finset (Fin n)} (hgale : GaleSetLe V S)
    {r' r : Fin n} (hrr : r' < r) (hrS : r ∈ S) (hr'S : r' ∉ S) (hrV : r ∉ V)
    (hmid : ∀ s : Fin n, r' < s → s < r → s ∈ V → s ∈ S) :
    let S' := insert r' (S.erase r)
    let M := greedyMatch V S
    let M' := greedyMatch V S'
    GaleSetLe V S' ∧
      ((M' = M ∧ r ∉ M ∧ ∀ s : Fin n, r' < s → s < r → s ∈ M → s ∈ V) ∨
       (r ∈ M ∧ M' = insert r' (M.erase r)) ∨
       (r ∉ M ∧ ∃ q : Fin n, r' < q ∧ q < r ∧ q ∈ M ∧ M' = insert r' (M.erase q) ∧
          ∀ s : Fin n, q < s → s < r → s ∈ M → s ∈ V)) := by
  intro S' M M'
  have hS_ne : ∀ x : Fin n, x ≠ r' → x ≠ r → (x ∈ S' ↔ x ∈ S) :=
    fun x h1 h2 ↦ by simp [S', h1, h2]
  have hd_le := debt_eq_range (V₁ := V) (V₂ := V) (S₁ := S') (S₂ := S) (a := 0) (b := r'.val)
    (fun _ _ _ ↦ Iff.rfl)
    (fun x _ hx ↦ hS_ne x (Fin.ne_of_lt hx) (Fin.ne_of_lt (lt_trans hx hrr))) rfl
  have hd_r' : greedyMatchDebt V S' r'.val = greedyMatchDebt V S r'.val :=
    hd_le r'.val (Nat.zero_le _) le_rfl
  have hr'S' : r' ∈ S' := Finset.mem_insert_self r' _
  have hrNotS' : r ∉ S' := by simp [S', hrr.ne']
  have hVS_S : ∀ m₀, r'.val + 1 ≤ m₀ → ∀ x : Fin n, m₀ ≤ x.val → x.val < r.val + 1 → x ∈ V →
      x ∈ S :=
    fun _ hm0 x hx1 hx2 hxV ↦
      have hxr : x < r := lt_of_le_of_ne (Fin.le_def.mpr (by omega)) fun he ↦ hrV (he ▸ hxV)
      hmid x (Fin.lt_def.mpr (by omega)) hxr hxV
  have hVS_S' : ∀ m₀, r'.val + 1 ≤ m₀ → ∀ x : Fin n, m₀ ≤ x.val → x.val < r.val + 1 → x ∈ V →
      x ∈ S' :=
    fun m0 hm0 x hx1 hx2 hxV ↦
      have hxr : x < r := lt_of_le_of_ne (Fin.le_def.mpr (by omega)) fun he ↦ hrV (he ▸ hxV)
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxr.ne, hVS_S m0 hm0 x hx1 hx2 hxV⟩)
  by_cases hdr' : 0 < greedyMatchDebt V S r'.val + if r' ∈ V then 1 else 0
  · have hd_succ_r' : greedyMatchDebt V S' (r'.val + 1) + 1 = greedyMatchDebt V S (r'.val + 1) := by
      rw [greedyMatchDebt_step r'.isLt, greedyMatchDebt_step r'.isLt, hd_r', Fin.eta r' r'.isLt]
      simp only [hr'S', hdr', and_self, ite_true, hr'S, false_and, ite_false]; omega
    let Q : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦
      r' < x ∧ x < r ∧ x ∈ S ∧ greedyMatchDebt V S x.val + (if x ∈ V then 1 else 0) = 1
    by_cases hQne : Q.Nonempty
    · let q : Fin n := Q.min' hQne
      have hq_mem : q ∈ Q := Finset.min'_mem Q hQne
      rcases (Finset.mem_filter.mp hq_mem).2 with ⟨hr'q, hqr, hqS, hqd⟩
      have hdiff := debt_dec_range (V₁ := V) (V₂ := V) (S₁ := S') (S₂ := S)
        (a := r'.val + 1) (b := q.val) (le_of_lt q.isLt) (fun _ _ _ ↦ Iff.rfl)
        (fun x hx1 hx2 ↦ hS_ne x (by intro h; subst h; omega)
          (Fin.ne_of_lt (lt_trans hx2 hqr)))
        (fun x hx1 hx2 hxS h1 ↦ not_le_of_gt (Fin.lt_def.mpr hx2) (Finset.min'_le Q x
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by omega),
            lt_trans (Fin.lt_def.mpr hx2) hqr, hxS, h1⟩))) hd_succ_r'
      have hd_q := hdiff q.val (Nat.succ_le_of_lt hr'q) le_rfl
      have hd_q1_S : greedyMatchDebt V S (q.val + 1) = 0 := by
        rw [greedyMatchDebt_step q.isLt, Fin.eta q q.isLt]
        have hp : 0 < greedyMatchDebt V S q.val + if q ∈ V then 1 else 0 := by omega
        simp only [hqS, hp, and_self, ite_true]; omega
      have hd_q1_S' : greedyMatchDebt V S' (q.val + 1) = 0 := by
        rw [greedyMatchDebt_step q.isLt, Fin.eta q q.isLt]
        have hqS' : q ∈ S' := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hqr.ne, hqS⟩)
        have hn : ¬ 0 < greedyMatchDebt V S' q.val + if q ∈ V then 1 else 0 := by omega
        simp only [hqS', hn, and_false, ite_false]; omega
      rcases debt_zero_range (Nat.succ_le_of_lt r.isLt)
        (hVS_S (q.val + 1) (by have := Fin.lt_def.mp hr'q; omega)) hd_q1_S with ⟨hS0, hSinV⟩
      rcases debt_zero_range (Nat.succ_le_of_lt r.isLt)
        (hVS_S' (q.val + 1) (by have := Fin.lt_def.mp hr'q; omega)) hd_q1_S' with ⟨hS'0, _⟩
      have hd_ge := debt_eq_range (V₁ := V) (V₂ := V) (S₁ := S') (S₂ := S) (a := r.val + 1) (b := n)
        (fun _ _ _ ↦ Iff.rfl)
        (fun x hx _ ↦ hS_ne x (by intro h; subst h; have := Fin.lt_def.mp hrr; omega)
          (by intro h; subst h; omega))
        (by rw [hS'0 (r.val + 1) (by have := Fin.lt_def.mp hqr; omega) le_rfl,
          hS0 (r.val + 1) (by have := Fin.lt_def.mp hqr; omega) le_rfl])
      have hgale' : GaleSetLe V S' := by
        rw [← greedyMatchDebt_eq_zero_iff_galeSetLe] at hgale ⊢
        rw [hd_ge n (Nat.succ_le_of_lt r.isLt) le_rfl, hgale]
      have hrNotM : r ∉ M := by
        simp [M, hS0 r.val (Nat.succ_le_of_lt hqr) (Nat.le_succ _), hrV]
      refine ⟨hgale', Or.inr (Or.inr
        ⟨hrNotM, q, hr'q, hqr, mem_greedyMatch_iff.mpr ⟨hqS, by omega⟩, ?_,
        fun s hqs hsr hsM ↦ hSinV s (Nat.succ_le_of_lt hqs) (Nat.lt_succ_of_lt hsr) hsM⟩)⟩
      ext x; simp only [M', M, mem_greedyMatch_iff, Finset.mem_insert, Finset.mem_erase]
      rcases lt_trichotomy x r' with hlt | rfl | hgt
      · simp only [hlt.ne, (hlt.trans hr'q).ne, ne_eq, not_false_eq_true, false_or, true_and,
          hS_ne x hlt.ne (hlt.trans hrr).ne, hd_le x.val (Nat.zero_le _) (le_of_lt hlt)]
      · simp only [hr'S', hd_r', hdr', and_self, true_or]
      · rcases lt_trichotomy x q with hlt_q | rfl | hgt_q
        · simp only [hgt.ne', hlt_q.ne, ne_eq, not_false_eq_true, false_or, true_and,
            hS_ne x hgt.ne' (hlt_q.trans hqr).ne]
          refine and_congr_right fun hxS ↦ ?_
          have hd_x := hdiff x.val (Nat.succ_le_of_lt hgt) (le_of_lt hlt_q)
          have hne1 : greedyMatchDebt V S x.val + (if x ∈ V then 1 else 0) ≠ 1 := fun h1 ↦
            not_le_of_gt hlt_q (Finset.min'_le Q x
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hlt_q.trans hqr, hxS, h1⟩))
          omega
        · simp only [hr'q.ne', ne_eq, not_true_eq_false, false_or, false_and, iff_false, not_and]
          intro _; omega
        · rcases lt_trichotomy x r with hlt_r | rfl | hgt_r
          · simp only [(hr'q.trans hgt_q).ne', hgt_q.ne', ne_eq, not_false_eq_true, false_or,
              true_and, hS_ne x (hr'q.trans hgt_q).ne' hlt_r.ne,
              hS'0 x.val (Nat.succ_le_of_lt hgt_q) (by have := Fin.lt_def.mp hlt_r; omega),
              hS0 x.val (Nat.succ_le_of_lt hgt_q) (by have := Fin.lt_def.mp hlt_r; omega)]
          · simp [hrNotS', hrr.ne', hS0 x.val (Nat.succ_le_of_lt hqr) (Nat.le_succ _), hrV]
          · simp only [(hrr.trans hgt_r).ne', (hqr.trans hgt_r).ne', ne_eq, not_false_eq_true,
              false_or, true_and, hS_ne x (hrr.trans hgt_r).ne' hgt_r.ne',
              hd_ge x.val (Nat.succ_le_of_lt hgt_r) (le_of_lt x.isLt)]
    · rw [Finset.not_nonempty_iff_eq_empty] at hQne
      have hdiff := debt_dec_range (V₁ := V) (V₂ := V) (S₁ := S') (S₂ := S)
        (a := r'.val + 1) (b := r.val) (le_of_lt r.isLt) (fun _ _ _ ↦ Iff.rfl)
        (fun x hx1 hx2 ↦ hS_ne x (by intro h; subst h; omega) (Fin.ne_of_lt hx2))
        (fun x hx1 hx2 hxS h1 ↦ by
          have : x ∈ Q := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Fin.lt_def.mpr (by omega), Fin.lt_def.mpr hx2, hxS, h1⟩
          rw [hQne] at this; exact Finset.notMem_empty _ this) hd_succ_r'
      have hd_r := hdiff r.val (Nat.succ_le_of_lt hrr) le_rfl
      have hd_succ_r : greedyMatchDebt V S' (r.val + 1) = greedyMatchDebt V S (r.val + 1) := by
        rw [greedyMatchDebt_step r.isLt, greedyMatchDebt_step r.isLt, Fin.eta r r.isLt]
        have hp : 0 < greedyMatchDebt V S r.val + 0 := by omega
        simp only [hrNotS', false_and, ite_false, hrS, hrV, hp, and_self, ite_true]; omega
      have hd_ge := debt_eq_range (V₁ := V) (V₂ := V) (S₁ := S') (S₂ := S) (a := r.val + 1) (b := n)
        (fun _ _ _ ↦ Iff.rfl)
        (fun x hx _ ↦ hS_ne x (by intro h; subst h; have := Fin.lt_def.mp hrr; omega)
          (by intro h; subst h; omega)) hd_succ_r
      have hgale' : GaleSetLe V S' := by
        rw [← greedyMatchDebt_eq_zero_iff_galeSetLe] at hgale ⊢
        rw [hd_ge n (Nat.succ_le_of_lt r.isLt) le_rfl, hgale]
      refine ⟨hgale', Or.inr (Or.inl ⟨mem_greedyMatch_iff.mpr ⟨hrS, by omega⟩, ?_⟩)⟩
      ext x; simp only [M', M, mem_greedyMatch_iff, Finset.mem_insert, Finset.mem_erase]
      rcases lt_trichotomy x r' with hlt | rfl | hgt
      · simp only [hlt.ne, (hlt.trans hrr).ne, ne_eq, not_false_eq_true, false_or, true_and,
          hS_ne x hlt.ne (hlt.trans hrr).ne, hd_le x.val (Nat.zero_le _) (le_of_lt hlt)]
      · simp only [hr'S', hd_r', hdr', and_self, true_or]
      · rcases lt_trichotomy x r with hlt_r | rfl | hgt_r
        · simp only [hgt.ne', hlt_r.ne, ne_eq, not_false_eq_true, false_or, true_and,
            hS_ne x hgt.ne' hlt_r.ne]
          refine and_congr_right fun hxS ↦ ?_
          have hd_x := hdiff x.val (Nat.succ_le_of_lt hgt) (le_of_lt hlt_r)
          have hne1 : greedyMatchDebt V S x.val + (if x ∈ V then 1 else 0) ≠ 1 := fun h1 ↦ by
            have : x ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hlt_r, hxS, h1⟩
            rw [hQne] at this; exact Finset.notMem_empty _ this
          omega
        · simp [hrNotS', hrr.ne']
        · simp only [(hrr.trans hgt_r).ne', hgt_r.ne', ne_eq, not_false_eq_true, false_or,
            true_and, hS_ne x (hrr.trans hgt_r).ne' hgt_r.ne',
            hd_ge x.val (Nat.succ_le_of_lt hgt_r) (le_of_lt x.isLt)]
  · have hd1_S : greedyMatchDebt V S (r'.val + 1) = 0 := by
      rw [greedyMatchDebt_step r'.isLt, Fin.eta r' r'.isLt]
      simp only [hdr', and_false, ite_false]; omega
    have hd1_S' : greedyMatchDebt V S' (r'.val + 1) = 0 := by
      rw [greedyMatchDebt_step r'.isLt, hd_r', Fin.eta r' r'.isLt]
      simp only [hdr', and_false, ite_false]; omega
    rcases debt_zero_range (Nat.succ_le_of_lt r.isLt)
      (hVS_S (r'.val + 1) le_rfl) hd1_S with ⟨hS0, hSinV⟩
    rcases debt_zero_range (Nat.succ_le_of_lt r.isLt)
      (hVS_S' (r'.val + 1) le_rfl) hd1_S' with ⟨hS'0, _⟩
    have hd_ge := debt_eq_range (V₁ := V) (V₂ := V) (S₁ := S') (S₂ := S) (a := r.val + 1) (b := n)
      (fun _ _ _ ↦ Iff.rfl)
      (fun x hx _ ↦ hS_ne x (by intro h; subst h; have := Fin.lt_def.mp hrr; omega)
        (by intro h; subst h; omega))
      (by rw [hS'0 (r.val + 1) (by have := Fin.lt_def.mp hrr; omega) le_rfl,
        hS0 (r.val + 1) (by have := Fin.lt_def.mp hrr; omega) le_rfl])
    have hgale' : GaleSetLe V S' := by
      rw [← greedyMatchDebt_eq_zero_iff_galeSetLe] at hgale ⊢
      rw [hd_ge n (Nat.succ_le_of_lt r.isLt) le_rfl, hgale]
    have hrNotM : r ∉ M := by simp [M, hS0 r.val (Nat.succ_le_of_lt hrr) (Nat.le_succ _), hrV]
    refine ⟨hgale', Or.inl ⟨?_, hrNotM, fun s hr's hsr hsM ↦
      hSinV s (Nat.succ_le_of_lt hr's) (Nat.lt_succ_of_lt hsr) hsM⟩⟩
    ext x; simp only [M', M, mem_greedyMatch_iff]
    rcases lt_trichotomy x r' with hlt | rfl | hgt
    · simp only [hS_ne x hlt.ne (hlt.trans hrr).ne, hd_le x.val (Nat.zero_le _) (le_of_lt hlt)]
    · simp [hd_r', hdr']
    · rcases lt_trichotomy x r with hlt_r | rfl | hgt_r
      · simp only [hS_ne x hgt.ne' hlt_r.ne,
          hS'0 x.val (Nat.succ_le_of_lt hgt) (by have := Fin.lt_def.mp hlt_r; omega),
          hS0 x.val (Nat.succ_le_of_lt hgt) (by have := Fin.lt_def.mp hlt_r; omega)]
      · simp [hrNotS', hS0 x.val (Nat.succ_le_of_lt hrr) (Nat.le_succ _), hrV]
      · simp only [hS_ne x (hrr.trans hgt_r).ne' hgt_r.ne',
          hd_ge x.val (Nat.succ_le_of_lt hgt_r) (le_of_lt x.isLt)]

end GreedyPerturbation

end KeyPolynomial
