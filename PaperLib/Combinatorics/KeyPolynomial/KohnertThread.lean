module

public import PaperLib.Combinatorics.KeyPolynomial.DiagramOfTableau
public import PaperLib.Combinatorics.KeyPolynomial.ThreadStepSwap

/-!
# Columnwise Gale Order and Right-to-Left Thread-Length Propagation

This module establishes the inverse half of the Assaf--Searles combinatorial bijection between
Kohnert diagrams and quasi-key tableaux via right-to-left thread-length propagation:

1. Every Kohnert diagram `D ∈ kohnertDiagrams α` satisfies the columnwise Gale dominance condition
   `ColGaleOrder D`.
2. Right-to-left propagation `threadLenAt D M c` (iterating `threadStep` from column `M` down to
   column `c`) is invariant under left-swaps along Kohnert steps, so `threadLenAt D (sup α) 0`
   belongs to `lswap α` for every `D ∈ kohnertDiagrams α`.
3. On any diagram `diagramOfTableau T` coming from a quasi-key tableau `T`, `threadLenAt` recovers
   the exact columnwise row-length assignment `tableauLenAt T`.

## Main declarations

- `KeyPolynomial.ColGaleOrder`, `KeyPolynomial.colGaleOrder_skylineDiagram`,
  `KeyPolynomial.KohnertStep.colGaleOrder`, `KeyPolynomial.KohnertReach.colGaleOrder`: columnwise
  Gale invariant of Kohnert diagrams.
- `KeyPolynomial.threadLenAtAux`, `KeyPolynomial.threadLenAt`, `KeyPolynomial.threadLenAt_of_ge`,
  `KeyPolynomial.threadLenAt_step`, `KeyPolynomial.threadLenAt_spec`,
  `KeyPolynomial.threadLenAt_pos_iff`, `KeyPolynomial.threadLenAt_gt_of_pos`,
  `KeyPolynomial.threadLenAt_skylineDiagram`, `KeyPolynomial.KohnertStep.isLeftSwap_threadLenAt`,
  `KeyPolynomial.threadLenAt_mem_lswap`: right-to-left thread-length propagation and its left-swap
  invariance along Kohnert moves.
- `KeyPolynomial.tableauLenAt`, `KeyPolynomial.tableauLenAt_apply_entry`,
  `KeyPolynomial.tableauLenAt_eq_zero_of_notMem`,
  `KeyPolynomial.IsQuasiKeyTableau.col_strictMono_of_eq_len`,
  `KeyPolynomial.threadLenAt_diagramOfTableau`: recovery of tableau thread lengths from
  `diagramOfTableau T`.
-/

@[expose] public section

namespace KeyPolynomial

/-! ### Columnwise Gale Order and Right-to-Left Thread Lengths -/

section ThreadLengths

variable {n : ℕ}

/-- A diagram satisfies `ColGaleOrder D` if every column `c + 1` is Gale-dominated by column `c`. -/
def ColGaleOrder (D : Diagram n) : Prop :=
  ∀ c : ℕ, GaleSetLe (diagramColSet D (c + 1)) (diagramColSet D c)

/-- Every skyline diagram satisfies `ColGaleOrder`. -/
theorem colGaleOrder_skylineDiagram (α : Fin n → ℕ) : ColGaleOrder (skylineDiagram α) := by
  intro c m
  refine Finset.card_le_card (Finset.filter_subset_filter _ fun r hr ↦ ?_)
  rw [mem_diagramColSet_iff, mem_skylineDiagram_iff] at hr ⊢; omega

/-- Every Kohnert step preserves `ColGaleOrder`. -/
theorem KohnertStep.colGaleOrder {D D' : Diagram n} (hstep : KohnertStep D D')
    (hD : ColGaleOrder D) : ColGaleOrder D' := by
  rcases hstep with ⟨r, r', c, hrm, htgt, rfl⟩
  have hcol_ne : ∀ c', c' ≠ c → diagramColSet (kohnertMove D r r' c) c' = diagramColSet D c' := by
    intro c' hne; ext x
    simp only [mem_diagramColSet_iff, mem_kohnertMove_iff, ne_eq, Prod.mk.injEq, hne, and_false,
      not_false_eq_true, false_or, true_and]
  have hcol_c : diagramColSet (kohnertMove D r r' c) c =
      insert r' ((diagramColSet D c).erase r) := by
    ext x; simp only [mem_diagramColSet_iff, mem_kohnertMove_iff, Finset.mem_insert,
      Finset.mem_erase, ne_eq, Prod.mk.injEq, and_true]
  intro k
  by_cases hkc : k = c
  · subst hkc
    rw [hcol_ne (k + 1) (Nat.succ_ne_self k), hcol_c]
    have hr_not : r ∉ diagramColSet D (k + 1) := fun h ↦
      not_lt_of_ge (hrm.le_of_mem (mem_diagramColSet_iff.mp h)) (Nat.lt_succ_self k)
    have hmid : ∀ s : Fin n, r' < s → s < r → s ∈ diagramColSet D (k + 1) →
        s ∈ diagramColSet D k := fun s h1 h2 _ ↦ mem_diagramColSet_iff.mpr (htgt.2.2 s h1 h2)
    exact (greedyMatch_dropSet (hD k) htgt.1 (mem_diagramColSet_iff.mpr hrm.mem)
      (fun h ↦ htgt.2.1 (mem_diagramColSet_iff.mp h)) hr_not hmid).1
  · by_cases hkc1 : k + 1 = c
    · rw [hkc1, hcol_ne k hkc, hcol_c]
      have hg := hD k; rw [hkc1] at hg
      exact (greedyMatch_shiftSrc_down hg htgt.1 (mem_diagramColSet_iff.mpr hrm.mem)
        (fun h ↦ htgt.2.1 (mem_diagramColSet_iff.mp h))).1
    · rw [hcol_ne (k + 1) hkc1, hcol_ne k hkc]; exact hD k

/-- Every Kohnert-reachable diagram from a diagram with `ColGaleOrder` satisfies `ColGaleOrder`. -/
theorem KohnertReach.colGaleOrder {D D' : Diagram n} (hreach : KohnertReach D D')
    (hD : ColGaleOrder D) : ColGaleOrder D' := by
  induction hreach with
  | refl => exact hD
  | tail _ hstep ih => exact hstep.colGaleOrder ih

/-- Auxiliary recursion computing right-to-left propagated thread lengths `d` columns to the left
of the column horizon `M`. -/
def threadLenAtAux (D : Diagram n) (M : ℕ) : ℕ → Fin n → ℕ
  | 0 => 0
  | d + 1 => threadStep (threadLenAtAux D M d) (diagramColSet D (M - 1 - d)) (M - 1 - d)

/-- Base equation for `threadLenAtAux` at step `0`. -/
@[simp]
theorem threadLenAtAux_zero (D : Diagram n) (M : ℕ) : threadLenAtAux D M 0 = 0 := rfl

/-- Right-to-left propagated thread lengths at column `c` of diagram `D` with column horizon `M`. -/
def threadLenAt (D : Diagram n) (M c : ℕ) : Fin n → ℕ :=
  threadLenAtAux D M (M - c)

/-- Defining equation for `threadLenAt` at `c ≥ M`: all lengths vanish. -/
theorem threadLenAt_of_ge (D : Diagram n) {M c : ℕ} (hc : M ≤ c) :
    threadLenAt D M c = 0 := by
  simp [threadLenAt, Nat.sub_eq_zero_of_le hc]

/-- Backward recurrence for `threadLenAt` at any column `c < M`. -/
theorem threadLenAt_step (D : Diagram n) {M c : ℕ} (hc : c < M) :
    threadLenAt D M c = threadStep (threadLenAt D M (c + 1)) (diagramColSet D c) c := by
  have heq : M - c = (M - (c + 1)) + 1 := by omega
  have heq2 : M - 1 - (M - (c + 1)) = c := by omega
  simp only [threadLenAt, heq, threadLenAtAux, heq2]

/-- Every positive entry of `threadLenAt D M c` is at least `c + 1`, and support equals column `c`
for `c < M`. -/
theorem threadLenAt_spec (D : Diagram n) (M c : ℕ) :
    (∀ v : Fin n, 0 < threadLenAt D M c v → c < threadLenAt D M c v) ∧
    (c < M → ∀ v : Fin n, 0 < threadLenAt D M c v ↔ v ∈ diagramColSet D c) := by
  suffices h : ∀ d ≤ M,
      (∀ v : Fin n, 0 < threadLenAtAux D M d v → M - d < threadLenAtAux D M d v) ∧
      (0 < d → ∀ v : Fin n, 0 < threadLenAtAux D M d v ↔ v ∈ diagramColSet D (M - d)) by
    by_cases hc : c < M
    · have h1 := h (M - c) (Nat.sub_le M c)
      have heq : M - (M - c) = c := by omega
      rw [heq] at h1
      exact ⟨h1.1, fun _ ↦ h1.2 (by omega)⟩
    · rw [threadLenAt_of_ge D (by omega)]
      exact ⟨fun _ hv ↦ by simp at hv, fun hlt ↦ absurd hlt hc⟩
  intro d hd
  induction d with
  | zero => exact ⟨fun _ hv ↦ by simp at hv, fun h ↦ by omega⟩
  | succ d ih =>
    have hprev := (ih (Nat.le_of_succ_le hd)).1
    have hgt : ∀ v : Fin n, 0 < threadLenAtAux D M d v →
        (M - 1 - d) + 1 < threadLenAtAux D M d v := by
      intro v hv; have := hprev v hv; omega
    have hpos := fun v ↦ threadStep_pos_iff (S := diagramColSet D (M - 1 - d)) hgt (x := v)
    have heq : M - (d + 1) = M - 1 - d := by omega
    refine ⟨fun v hv ↦ ?_, fun _ v ↦ by rw [heq]; exact hpos v⟩
    have hvS : v ∈ diagramColSet D (M - 1 - d) := (hpos v).mp hv
    have hb := (threadStepAux_bounds (threadLenAtAux D M d) (diagramColSet D (M - 1 - d))
      (M - 1 - d) (Finset.univ.sup (threadLenAtAux D M d)) hgt v).1 hvS
    have : M - (d + 1) < threadStep (threadLenAtAux D M d) (diagramColSet D (M - 1 - d))
        (M - 1 - d) v := by
      rw [threadStep_def]; omega
    exact this

/-- For `c < M`, `0 < threadLenAt D M c v ↔ v ∈ diagramColSet D c`. -/
theorem threadLenAt_pos_iff (D : Diagram n) {M c : ℕ} (hc : c < M) {v : Fin n} :
    0 < threadLenAt D M c v ↔ v ∈ diagramColSet D c :=
  (threadLenAt_spec D M c).2 hc v

/-- Every positive entry of `threadLenAt D M (c + 1)` exceeds `c + 1`. -/
theorem threadLenAt_gt_of_pos (D : Diagram n) (M c : ℕ) {v : Fin n}
    (hv : 0 < threadLenAt D M (c + 1) v) : c + 1 < threadLenAt D M (c + 1) v :=
  (threadLenAt_spec D M (c + 1)).1 v hv

/-- On a skyline diagram `skylineDiagram α`, `threadLenAt` at column `c` equals `α` restricted to
rows with `c < α r`. -/
theorem threadLenAt_skylineDiagram (α : Fin n → ℕ) {M : ℕ} (hM : Finset.univ.sup α ≤ M) (c : ℕ) :
    threadLenAt (skylineDiagram α) M c = fun r ↦ if c < α r then α r else 0 := by
  suffices h : ∀ d ≤ M,
      threadLenAt (skylineDiagram α) M (M - d) = fun r ↦ if M - d < α r then α r else 0 by
    by_cases hc : c ≤ M
    · have := h (M - c) (Nat.sub_le M c)
      have heq : M - (M - c) = c := by omega
      rwa [heq] at this
    · rw [threadLenAt_of_ge _ (by omega)]
      ext r; have := Finset.le_sup (f := α) (Finset.mem_univ r); simp [show ¬ c < α r by omega]
  intro d hd
  induction d with
  | zero =>
    rw [Nat.sub_zero, threadLenAt_of_ge _ le_rfl]
    ext r; have := Finset.le_sup (f := α) (Finset.mem_univ r); simp [show ¬ M < α r by omega]
  | succ d ih =>
    have hlt : M - (d + 1) < M := by omega
    rw [threadLenAt_step _ hlt]
    have heq : M - (d + 1) + 1 = M - d := by omega
    rw [heq, ih (Nat.le_of_succ_le hd)]
    set k := M - (d + 1)
    set u : Fin n → ℕ := fun r ↦ if k + 1 < α r then α r else 0
    have hu : ∀ v : Fin n, 0 < u v → k + 1 < u v := fun v hv ↦ by
      simp only [u] at hv ⊢; split_ifs at hv ⊢ with h <;> omega
    have hsub_match : ∀ V : Finset (Fin n), ∀ S : Finset (Fin n), V ⊆ S → greedyMatch V S = V := by
      intro V S hVS
      have h0 : ∀ m ≤ n, greedyMatchDebt V S m = 0 := by
        intro m hm; induction m with
        | zero => rfl
        | succ m ihm =>
          have hmn : m < n := Nat.lt_of_succ_le hm
          rw [greedyMatchDebt_step hmn, ihm (Nat.le_of_lt hmn), Nat.zero_add]
          by_cases hxV : (⟨m, hmn⟩ : Fin n) ∈ V
          · simp [hxV, hVS hxV]
          · simp [hxV]
      ext x; simp only [mem_greedyMatch_iff, h0 x.val (le_of_lt x.isLt), Nat.zero_add]
      by_cases hxV : x ∈ V
      · simp [hxV, hVS hxV]
      · simp [hxV]
    have hstep_aux : ∀ (L : ℕ) (x : Fin n),
        threadStepAux u (diagramColSet (skylineDiagram α) k) k L x =
          if k < α x then (if α x ≤ L ∧ k + 1 < α x then α x else k + 1) else 0 := by
      intro L
      induction L with
      | zero =>
        intro x; simp only [threadStepAux_zero, mem_diagramColSet_iff, mem_skylineDiagram_iff]
        split_ifs <;> omega
      | succ L ihL =>
        intro x
        set V := Finset.univ.filter fun v : Fin n ↦ u v = L + 1
        have hVS : V ⊆ diagramColSet (skylineDiagram α) k := by
          intro v hv
          rw [mem_diagramColSet_iff, mem_skylineDiagram_iff]
          have h1 : u v = L + 1 := (Finset.mem_filter.mp hv).2
          have := hu v (by omega); simp only [u] at h1; split_ifs at h1; omega
        have hMV : greedyMatch V (diagramColSet (skylineDiagram α) k) = V := hsub_match V _ hVS
        change (if x ∈ greedyMatch V (diagramColSet (skylineDiagram α) k) then L + 1
          else threadStepAux u (diagramColSet (skylineDiagram α) k \
            greedyMatch V (diagramColSet (skylineDiagram α) k)) k L x) = _
        rw [hMV]
        have hrem_eq : ∀ (m : ℕ) (S : Finset (Fin n)),
            (∀ v : Fin n, 0 < u v → u v ≤ m → v ∈ S) →
            ∀ y ∈ S, threadStepAux u S k m y =
              if u y ≤ m ∧ 0 < u y then u y else k + 1 := by
          intro m; induction m with
          | zero => intro S _ y hy; simp [threadStepAux_zero, hy]
          | succ m ihm =>
            intro S hS y hy
            set Vm := Finset.univ.filter fun v : Fin n ↦ u v = m + 1
            have hVmS : Vm ⊆ S := fun v hv ↦ by
              have h1 : u v = m + 1 := (Finset.mem_filter.mp hv).2
              exact hS v (by omega) (by omega)
            have hMm : greedyMatch Vm S = Vm := hsub_match Vm S hVmS
            change (if y ∈ greedyMatch Vm S then m + 1
              else threadStepAux u (S \ greedyMatch Vm S) k m y) = _
            rw [hMm]
            by_cases hyVm : y ∈ Vm
            · have h1 : u y = m + 1 := (Finset.mem_filter.mp hyVm).2
              simp [hyVm, h1]
            · simp only [hyVm, ite_false]
              have hyS' : y ∈ S \ Vm := Finset.mem_sdiff.mpr ⟨hy, hyVm⟩
              rw [ihm (S \ Vm) (fun v hv1 hv2 ↦ Finset.mem_sdiff.mpr
                ⟨hS v hv1 (Nat.le_succ_of_le hv2), fun hv ↦ by
                  have := (Finset.mem_filter.mp hv).2; omega⟩) y hyS']
              have hne : u y ≠ m + 1 := fun h ↦ hyVm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              split_ifs <;> omega
        by_cases hxV : x ∈ V
        · have h1 : u x = L + 1 := (Finset.mem_filter.mp hxV).2
          have hxS := hVS hxV; rw [mem_diagramColSet_iff, mem_skylineDiagram_iff] at hxS
          simp only [u] at h1; split_ifs at h1 with h2
          · simp only [hxV, ite_true]; split_ifs <;> omega
        · simp only [hxV, ite_false]
          by_cases hxS : x ∈ diagramColSet (skylineDiagram α) k
          · have hxS' : x ∈ diagramColSet (skylineDiagram α) k \ V :=
              Finset.mem_sdiff.mpr ⟨hxS, hxV⟩
            rw [hrem_eq L _ (fun v hv1 hv2 ↦ Finset.mem_sdiff.mpr ⟨by
              rw [mem_diagramColSet_iff, mem_skylineDiagram_iff]
              have := hu v hv1; simp only [u] at hv1; split_ifs at hv1 <;> omega,
              fun hv ↦ by have := (Finset.mem_filter.mp hv).2; omega⟩) x hxS']
            rw [mem_diagramColSet_iff, mem_skylineDiagram_iff] at hxS
            have hne : u x ≠ L + 1 := fun h ↦ hxV (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            simp only [hxS, ite_true]; simp only [u] at hne ⊢
            split_ifs at hne ⊢ <;> omega
          · rw [threadStepAux_eq_zero_of_notMem _ _ _ _ (fun h ↦ hxS (Finset.mem_sdiff.mp h).1)]
            rw [mem_diagramColSet_iff, mem_skylineDiagram_iff] at hxS
            simp [hxS]
    ext r
    have hsup_le : Finset.univ.sup u ≤ Finset.univ.sup α := Finset.sup_le fun v _ ↦ by
      simp only [u]; split_ifs
      · exact Finset.le_sup (f := α) (Finset.mem_univ v)
      · exact Nat.zero_le _
    rw [← heq]
    change threadStep u (diagramColSet (skylineDiagram α) k) k r = _
    rw [← threadStepAux_eq_of_sup_le u _ k hsup_le, hstep_aux]
    have hle : α r ≤ Finset.univ.sup α := Finset.le_sup (f := α) (Finset.mem_univ r)
    split_ifs <;> omega

/-- Every Kohnert step induces a left-swap on `threadLenAt` at every column `k`. -/
theorem KohnertStep.isLeftSwap_threadLenAt {D D' : Diagram n} {M : ℕ}
    (hD_col : ∀ p ∈ D, p.2 < M) (hD_gale : ColGaleOrder D) (hstep : KohnertStep D D') :
    ∀ k : ℕ, IsLeftSwap (threadLenAt D M k) (threadLenAt D' M k) := by
  rcases hstep with ⟨r, r', c, hrm, htgt, rfl⟩
  have hcM : c < M := hD_col (r, c) hrm.mem
  have hcol_ne : ∀ k, k ≠ c → diagramColSet (kohnertMove D r r' c) k = diagramColSet D k := by
    intro k hne; ext x
    simp only [mem_diagramColSet_iff, mem_kohnertMove_iff, ne_eq, Prod.mk.injEq, hne, and_false,
      not_false_eq_true, false_or, true_and]
  have hcol_c : diagramColSet (kohnertMove D r r' c) c =
      insert r' ((diagramColSet D c).erase r) := by
    ext x; simp only [mem_diagramColSet_iff, mem_kohnertMove_iff, Finset.mem_insert,
      Finset.mem_erase, ne_eq, Prod.mk.injEq, and_true]
  have hgt_c : ∀ k, c < k → threadLenAt (kohnertMove D r r' c) M k = threadLenAt D M k := by
    intro k hk
    by_cases hkM : M ≤ k
    · rw [threadLenAt_of_ge _ hkM, threadLenAt_of_ge _ hkM]
    · obtain ⟨t, ht⟩ : ∃ t, k = M - t := ⟨M - k, by omega⟩
      have htM : t ≤ M := by omega
      subst ht
      induction t with
      | zero => rw [Nat.sub_zero, threadLenAt_of_ge _ le_rfl, threadLenAt_of_ge _ le_rfl]
      | succ t ih =>
        have hltM : M - (t + 1) < M := by omega
        rw [threadLenAt_step _ hltM, threadLenAt_step _ hltM]
        have hne : M - (t + 1) ≠ c := by omega
        rw [hcol_ne _ hne]
        have heq : M - (t + 1) + 1 = M - t := by omega
        rw [heq]
        by_cases hM_t : M - t < M
        · rw [ih (by omega) (by omega) (by omega)]
        · rw [threadLenAt_of_ge _ (by omega), threadLenAt_of_ge _ (by omega)]
  have h_at_c : IsLeftSwap (threadLenAt D M c) (threadLenAt (kohnertMove D r r' c) M c) := by
    rw [threadLenAt_step D hcM, threadLenAt_step _ hcM, hgt_c (c + 1) (Nat.lt_succ_self c), hcol_c]
    have hsupp_eq : (Finset.univ.filter fun v : Fin n ↦ 0 < threadLenAt D M (c + 1) v) =
        diagramColSet D (c + 1) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hc1 : c + 1 < M
      · exact threadLenAt_pos_iff D hc1
      · rw [threadLenAt_of_ge D (by omega)]
        simp only [Pi.zero_apply, lt_self_iff_false, false_iff, mem_diagramColSet_iff]
        intro hmem; have := hD_col (v, c + 1) hmem; omega
    have hgale : GaleSetLe (Finset.univ.filter fun v : Fin n ↦ 0 < threadLenAt D M (c + 1) v)
        (diagramColSet D c) := by rw [hsupp_eq]; exact hD_gale c
    have hur : threadLenAt D M (c + 1) r = 0 := by
      by_contra hne
      have hr1 : r ∈ diagramColSet D (c + 1) := by
        rw [← hsupp_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
      exact not_lt_of_ge (hrm.le_of_mem (mem_diagramColSet_iff.mp hr1)) (Nat.lt_succ_self c)
    have hmid : ∀ s : Fin n, r' < s → s < r → 0 < threadLenAt D M (c + 1) s →
        s ∈ diagramColSet D c := fun s h1 h2 _ ↦ mem_diagramColSet_iff.mpr (htgt.2.2 s h1 h2)
    exact (isLeftSwap_threadStep_dropSet hgale htgt.1 (mem_diagramColSet_iff.mpr hrm.mem)
      (fun h ↦ htgt.2.1 (mem_diagramColSet_iff.mp h)) hur hmid).2
  intro k
  by_cases hkc : c < k
  · rw [hgt_c k hkc]; exact isLeftSwap_refl _
  · push Not at hkc
    obtain ⟨t, ht⟩ : ∃ t, k = c - t := ⟨c - k, by omega⟩
    subst ht
    induction t with
    | zero => simpa using h_at_c
    | succ t ih =>
      by_cases hlt : t < c
      · have hk1 : c - (t + 1) + 1 = c - t := by omega
        have hkM : c - (t + 1) < M := by omega
        rw [threadLenAt_step D hkM, threadLenAt_step _ hkM, hk1, hcol_ne _ (by omega)]
        have hsupp : (Finset.univ.filter fun v : Fin n ↦ 0 < threadLenAt D M (c - t) v) =
            diagramColSet D (c - t) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact threadLenAt_pos_iff D (by omega)
        have hgale : GaleSetLe (Finset.univ.filter fun v : Fin n ↦ 0 < threadLenAt D M (c - t) v)
            (diagramColSet D (c - (t + 1))) := by
          rw [hsupp, ← hk1]; exact hD_gale (c - (t + 1))
        have hu : ∀ v : Fin n, 0 < threadLenAt D M (c - t) v →
            c - (t + 1) + 1 < threadLenAt D M (c - t) v := by
          intro v hv; rw [hk1]; exact (threadLenAt_spec D M (c - t)).1 v hv
        exact isLeftSwap_threadStep hu hgale (ih (by omega))
      · have heq : c - (t + 1) = c - t := by omega
        rw [heq]; exact ih (by omega)

/-- For every `D ∈ kohnertDiagrams α`, `threadLenAt D (sup α) 0` belongs to `lswap α`. -/
theorem threadLenAt_mem_lswap {α : Fin n → ℕ} {D : Diagram n} (hD : D ∈ kohnertDiagrams α) :
    threadLenAt D (Finset.univ.sup α) 0 ∈ lswap α := by
  have hreach := mem_kohnertDiagrams_iff.mp hD
  clear hD
  set M := Finset.univ.sup α
  suffices h : (∀ p ∈ D, p.2 < M) ∧ ColGaleOrder D ∧
      IsLeftSwap (threadLenAt (skylineDiagram α) M 0) (threadLenAt D M 0) by
    rw [mem_lswap_iff]
    have h0 : threadLenAt (skylineDiagram α) M 0 = α := by
      rw [threadLenAt_skylineDiagram α le_rfl 0]
      ext r; split_ifs with h <;> omega
    have h2 := h.2.2
    rwa [h0] at h2
  induction hreach with
  | refl =>
    exact ⟨fun _ hp ↦ mem_skylineDiagram_col_lt_sup hp, colGaleOrder_skylineDiagram α,
      isLeftSwap_refl _⟩
  | tail _ hstep ih =>
    exact ⟨hstep.maxCol_le ih.1, hstep.colGaleOrder ih.2.1,
      ih.2.2.trans (hstep.isLeftSwap_threadLenAt ih.1 ih.2.1 0)⟩

/-! ### Recovery of Tableau Thread Lengths from `diagramOfTableau T` -/

/-- The columnwise row-length assignment of a skyline filling `T` of shape `β`: at column `c` and
row `v`, equals `β r` if `v = T r c` for some `r` with `c < β r`, and `0` otherwise. -/
noncomputable def tableauLenAt {β : Fin n → ℕ} (T : SkylineFilling β) (c : ℕ) (v : Fin n) : ℕ :=
  if h : ∃ (r : Fin n) (hc : c < β r), T r ⟨c, hc⟩ = v then β h.choose else 0

/-- Evaluation of `tableauLenAt` at a cell entry `T r c` of a quasi-key tableau. -/
theorem tableauLenAt_apply_entry {β : Fin n → ℕ} {T : SkylineFilling β}
    (hT : IsQuasiKeyTableau β T) {r : Fin n} {c : ℕ} (hc : c < β r) :
    tableauLenAt T c (T r ⟨c, hc⟩) = β r := by
  have hex : ∃ (r' : Fin n) (hc' : c < β r'), T r' ⟨c, hc'⟩ = T r ⟨c, hc⟩ := ⟨r, hc, rfl⟩
  simp only [tableauLenAt, hex, dite_true]
  exact congrArg β (hT.col_injective c _ r hex.choose_spec.choose hc hex.choose_spec.choose_spec)

/-- Evaluation of `tableauLenAt` outside column `c` of `diagramOfTableau T`. -/
theorem tableauLenAt_eq_zero_of_notMem {β : Fin n → ℕ} {T : SkylineFilling β} {c : ℕ} {v : Fin n}
    (hv : v ∉ diagramColSet (diagramOfTableau T) c) :
    tableauLenAt T c v = 0 := by
  have hneg : ¬ ∃ (r : Fin n) (hc : c < β r), T r ⟨c, hc⟩ = v := fun hex ↦
    hv (mem_diagramColSet_iff.mpr (mem_diagramOfTableau_iff.mpr hex))
  simp [tableauLenAt, hneg]

/-- In any quasi-key tableau, rows of equal length have strictly increasing entries in every
column. -/
theorem IsQuasiKeyTableau.col_strictMono_of_eq_len {β : Fin n → ℕ} {T : SkylineFilling β}
    (hT : IsQuasiKeyTableau β T) {r₁ r₂ : Fin n} (hlt : r₁ < r₂) (heq : β r₁ = β r₂) :
    ∀ (c : ℕ) (h₁ : c < β r₁) (h₂ : c < β r₂), T r₁ ⟨c, h₁⟩ < T r₂ ⟨c, h₂⟩ := by
  intro c h₁ h₂
  obtain ⟨k, hk⟩ : ∃ k, c + k + 1 = β r₁ := ⟨β r₁ - 1 - c, by omega⟩
  induction k generalizing c with
  | zero =>
    by_contra hge; push Not at hge
    have hgt : T r₂ ⟨c, h₂⟩ < T r₁ ⟨c, h₁⟩ :=
      lt_of_le_of_ne hge fun h ↦ hlt.ne' (hT.col_injective c r₂ r₁ h₂ h₁ h)
    rcases hT.qk3 c r₁ r₂ h₁ h₂ hlt hgt with ⟨h₁', _⟩
    omega
  | succ k ih =>
    by_contra hge; push Not at hge
    have hgt : T r₂ ⟨c, h₂⟩ < T r₁ ⟨c, h₁⟩ :=
      lt_of_le_of_ne hge fun h ↦ hlt.ne' (hT.col_injective c r₂ r₁ h₂ h₁ h)
    rcases hT.qk3 c r₁ r₂ h₁ h₂ hlt hgt with ⟨h₁', hlt'⟩
    have h₂' : c + 1 < β r₂ := by omega
    have hih := ih (c + 1) h₁' h₂' (by omega)
    have hanti := hT.row_antitone r₂ ⟨c, h₂⟩ ⟨c + 1, h₂'⟩ (Nat.le_succ c)
    exact not_lt_of_ge hanti (lt_trans hlt' hih)

/-- For any quasi-key tableau `T` of shape `β` and `M ≥ sup β`, `threadLenAt (diagramOfTableau T) M`
recovers `tableauLenAt T` at every column `c`. -/
theorem threadLenAt_diagramOfTableau {β : Fin n → ℕ} {T : SkylineFilling β}
    (hT : IsQuasiKeyTableau β T) {M : ℕ} (hM : Finset.univ.sup β ≤ M) (c : ℕ) :
    threadLenAt (diagramOfTableau T) M c = tableauLenAt T c := by
  suffices h : ∀ d ≤ M,
      threadLenAt (diagramOfTableau T) M (M - d) = tableauLenAt T (M - d) by
    by_cases hc : c ≤ M
    · have := h (M - c) (Nat.sub_le M c)
      have heq : M - (M - c) = c := by omega
      rwa [heq] at this
    · rw [threadLenAt_of_ge _ (by omega)]
      ext v; symm; apply tableauLenAt_eq_zero_of_notMem
      rw [mem_diagramColSet_iff, mem_diagramOfTableau_iff]
      rintro ⟨r, hcr, _⟩
      have := Finset.le_sup (f := β) (Finset.mem_univ r); omega
  intro d hd
  induction d with
  | zero =>
    rw [Nat.sub_zero, threadLenAt_of_ge _ le_rfl]
    ext v; symm; apply tableauLenAt_eq_zero_of_notMem
    rw [mem_diagramColSet_iff, mem_diagramOfTableau_iff]
    rintro ⟨r, hMr, _⟩
    have := Finset.le_sup (f := β) (Finset.mem_univ r); omega
  | succ d ih =>
    set k := M - (d + 1)
    have hkM : k < M := by omega
    have hk1 : k + 1 = M - d := by omega
    rw [threadLenAt_step _ hkM, hk1, ih (Nat.le_of_succ_le hd), ← hk1]
    set S := diagramColSet (diagramOfTableau T) k
    set u := tableauLenAt T (k + 1)
    have hu : ∀ v : Fin n, 0 < u v → k + 1 < u v := by
      intro v hv; simp only [u, tableauLenAt] at hv ⊢
      split_ifs at hv ⊢ with h
      · exact h.choose_spec.choose
      · omega
    -- Key matching lemma for any threshold l > k + 1:
    have hmatch_level : ∀ l : ℕ, k + 1 < l →
        let V := Finset.univ.filter fun v : Fin n ↦ u v = l
        let Sle := Finset.univ.filter fun v : Fin n ↦
          0 < tableauLenAt T k v ∧ tableauLenAt T k v ≤ l
        greedyMatch V Sle = Finset.univ.filter fun v : Fin n ↦ tableauLenAt T k v = l := by
      intro l hl V Sle
      have hdebt : ∀ m ≤ n,
          greedyMatchDebt V Sle m =
            (Finset.univ.filter fun r : Fin n ↦
              ∃ (h1 : k + 1 < β r), β r = l ∧
                (T r ⟨k + 1, h1⟩).val < m ∧ m ≤ (T r ⟨k, Nat.lt_of_succ_lt h1⟩).val).card := by
        intro m hm
        induction m with
        | zero =>
          simp only [greedyMatchDebt_zero, Nat.not_lt_zero, false_and, and_false, exists_false]
          simp
        | succ m ihm =>
          have hmn : m < n := Nat.lt_of_succ_le hm
          let x : Fin n := ⟨m, hmn⟩
          have hxm : x.val = m := rfl
          rw [greedyMatchDebt_step hmn, ihm (Nat.le_of_lt hmn)]
          set A := Finset.univ.filter fun r : Fin n ↦
            ∃ (h1 : k + 1 < β r), β r = l ∧
              (T r ⟨k + 1, h1⟩).val < m ∧ m ≤ (T r ⟨k, Nat.lt_of_succ_lt h1⟩).val
          set A' := Finset.univ.filter fun r : Fin n ↦
            ∃ (h1 : k + 1 < β r), β r = l ∧
              (T r ⟨k + 1, h1⟩).val < m + 1 ∧ m + 1 ≤ (T r ⟨k, Nat.lt_of_succ_lt h1⟩).val
          have hno_cross : ∀ (r₁ r₂ : Fin n) (h1 : k + 1 < β r₁) (h2 : k < β r₂),
              β r₁ = l → β r₂ < l →
              ¬ (T r₁ ⟨k + 1, h1⟩ ≤ T r₂ ⟨k, h2⟩ ∧
                T r₂ ⟨k, h2⟩ ≤ T r₁ ⟨k, Nat.lt_of_succ_lt h1⟩) := by
            rintro r₁ r₂ h1 h2 hr₁ hr₂ ⟨hle1, hle2⟩
            rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
            · have hlt2 : T r₂ ⟨k, h2⟩ < T r₁ ⟨k, Nat.lt_of_succ_lt h1⟩ :=
                lt_of_le_of_ne hle2 fun h ↦ hlt.ne' (hT.col_injective k r₂ r₁ h2 _ h)
              rcases hT.qk3 k r₁ r₂ (Nat.lt_of_succ_lt h1) h2 hlt hlt2 with ⟨_, hlt1⟩
              exact not_lt_of_ge hle1 hlt1
            · omega
            · exact not_lt_of_ge hle1 (hT.qk4 k r₂ r₁ h2 h1 hgt (by omega))
          by_cases hxSle : x ∈ Sle
          · rcases Finset.mem_filter.mp hxSle with ⟨_, hpos_x, hle_x⟩
            have hxS : x ∈ S := by
              by_contra hnot; have := tableauLenAt_eq_zero_of_notMem hnot; omega
            rcases mem_diagramOfTableau_iff.mp (mem_diagramColSet_iff.mp hxS) with ⟨r₀, hcr₀, hTr₀⟩
            have hlen_r₀ : tableauLenAt T k x = β r₀ := hTr₀ ▸ tableauLenAt_apply_entry hT hcr₀
            rw [hlen_r₀] at hle_x
            rcases hle_x.eq_or_lt with hr₀_eq | hr₀_lt
            · -- x = T r₀ k with β r₀ = l
              have h1r₀ : k + 1 < β r₀ := by omega
              have hanti : T r₀ ⟨k + 1, h1r₀⟩ ≤ x := hTr₀ ▸ hT.row_antitone r₀ _ _ (Nat.le_succ k)
              have hcard_pos : 0 < A.card + if x ∈ V then 1 else 0 := by
                rcases hanti.eq_or_lt with hEq | hLt
                · have hxV : x ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    change tableauLenAt T (k + 1) x = l
                    rw [← hEq, tableauLenAt_apply_entry hT h1r₀, hr₀_eq]⟩
                  simp [hxV]
                · have hr0A : r₀ ∈ A := Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, h1r₀, hr₀_eq, hLt, by rw [hTr₀]⟩
                  have := Finset.card_pos.mpr ⟨r₀, hr0A⟩; omega
              change (if x ∈ Sle ∧ 0 < A.card + if x ∈ V then 1 else 0
                then (A.card + if x ∈ V then 1 else 0) - 1
                else A.card + if x ∈ V then 1 else 0) = A'.card
              simp only [hxSle, hcard_pos, and_self, ite_true]
              by_cases hxV : x ∈ V
              · rcases Finset.mem_filter.mp hxV with ⟨_, hux⟩
                have hxS1 : x ∈ diagramColSet (diagramOfTableau T) (k + 1) := by
                  by_contra hnot
                  have h0 : u x = 0 := tableauLenAt_eq_zero_of_notMem hnot
                  omega
                rcases mem_diagramOfTableau_iff.mp (mem_diagramColSet_iff.mp hxS1) with
                  ⟨r₁, hcr₁, hTr₁⟩
                have hβr₁ : β r₁ = l := by
                  rw [← tableauLenAt_apply_entry hT hcr₁, hTr₁]; exact hux
                by_cases hr10 : r₁ = r₀
                · subst hr10
                  have hAeq : A' = A := by
                    ext r; simp only [A', A, Finset.mem_filter, Finset.mem_univ, true_and]
                    constructor
                    · rintro ⟨h1, hbl, hlt1, hle1⟩
                      refine ⟨h1, hbl, ?_, by omega⟩
                      have hne : T r ⟨k + 1, h1⟩ ≠ x := fun h ↦ by
                        have := hT.col_injective (k + 1) r r₁ h1 hcr₁ (h.trans hTr₁.symm)
                        subst this; rw [hTr₀, hxm] at hle1; omega
                      have : (T r ⟨k + 1, h1⟩).val ≠ m := fun h ↦ hne (Fin.ext (h.trans hxm.symm))
                      omega
                    · rintro ⟨h1, hbl, hlt1, hle1⟩
                      refine ⟨h1, hbl, by omega, ?_⟩
                      have hne : T r ⟨k, Nat.lt_of_succ_lt h1⟩ ≠ x := fun h ↦ by
                        have := hT.col_injective k r r₁ (Nat.lt_of_succ_lt h1) hcr₀
                          (h.trans hTr₀.symm)
                        subst this; rw [hTr₁, hxm] at hlt1; omega
                      have : (T r ⟨k, Nat.lt_of_succ_lt h1⟩).val ≠ m := fun h ↦
                        hne (Fin.ext (h.trans hxm.symm))
                      omega
                  simp only [hxV, ite_true, hAeq]; omega
                · have hr1NotA : r₁ ∉ A := by
                    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
                    rintro ⟨h1, _, hlt1, _⟩; rw [hTr₁, hxm] at hlt1; omega
                  have hr0A : r₀ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1r₀, hr₀_eq,
                    lt_of_le_of_ne hanti fun h ↦
                      hr10 (hT.col_injective (k + 1) r₁ r₀ hcr₁ h1r₀
                        (hTr₁.trans (Fin.ext (h.trans hxm.symm)).symm)),
                    by rw [hTr₀]⟩
                  have hAeq : A' = insert r₁ (A.erase r₀) := by
                    ext r; simp only [A', A, Finset.mem_filter, Finset.mem_univ, true_and,
                      Finset.mem_insert, Finset.mem_erase]
                    constructor
                    · rintro ⟨h1, hbl, hlt1, hle1⟩
                      by_cases hrr1 : r = r₁
                      · exact Or.inl hrr1
                      · refine Or.inr ⟨fun h ↦ by subst h; rw [hTr₀, hxm] at hle1; omega,
                          h1, hbl, ?_, by omega⟩
                        have : (T r ⟨k + 1, h1⟩).val ≠ m := fun h ↦
                          hrr1 (hT.col_injective (k + 1) r r₁ h1 hcr₁
                            ((Fin.ext (h.trans hxm.symm)).trans hTr₁.symm))
                        omega
                    · rintro (hrr1 | ⟨hrr0, h1, hbl, hlt1, hle1⟩)
                      · subst hrr1
                        refine ⟨hcr₁, hβr₁, by rw [hTr₁, hxm]; omega, ?_⟩
                        have hle_c := hT.row_antitone r ⟨k, Nat.lt_of_succ_lt hcr₁⟩ ⟨k + 1, hcr₁⟩
                          (Nat.le_succ k)
                        have hne : T r ⟨k, Nat.lt_of_succ_lt hcr₁⟩ ≠ x := fun h ↦
                          hr10 (hT.col_injective k r r₀ _ hcr₀ (h.trans hTr₀.symm))
                        have hlt_c := lt_of_le_of_ne (hTr₁ ▸ hle_c) hne.symm
                        have := Fin.lt_def.mp hlt_c; omega
                      · refine ⟨h1, hbl, by omega, ?_⟩
                        have : (T r ⟨k, Nat.lt_of_succ_lt h1⟩).val ≠ m := fun h ↦
                          hrr0 (hT.col_injective k r r₀ _ hcr₀
                            ((Fin.ext (h.trans hxm.symm)).trans hTr₀.symm))
                        omega
                  have hr1NotEr : r₁ ∉ A.erase r₀ := fun h ↦ hr1NotA (Finset.mem_of_mem_erase h)
                  rw [hAeq, Finset.card_insert_of_notMem hr1NotEr, Finset.card_erase_of_mem hr0A]
                  have := Finset.card_pos.mpr ⟨r₀, hr0A⟩; simp only [hxV, ite_true]; omega
              · have hr0A : r₀ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1r₀, hr₀_eq,
                  lt_of_le_of_ne hanti fun h ↦ hxV (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    change tableauLenAt T (k + 1) x = l
                    rw [← (Fin.ext (h.trans hxm.symm) : T r₀ ⟨k + 1, h1r₀⟩ = x),
                      tableauLenAt_apply_entry hT h1r₀, hr₀_eq]⟩), by rw [hTr₀]⟩
                have hAeq : A' = A.erase r₀ := by
                  ext r; simp only [A', A, Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_erase]
                  constructor
                  · rintro ⟨h1, hbl, hlt1, hle1⟩
                    refine ⟨fun h ↦ by subst h; rw [hTr₀, hxm] at hle1; omega,
                      h1, hbl, ?_, by omega⟩
                    have : (T r ⟨k + 1, h1⟩).val ≠ m := fun h ↦
                      hxV (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                        change tableauLenAt T (k + 1) x = l
                        rw [← (Fin.ext (h.trans hxm.symm) : T r ⟨k + 1, h1⟩ = x),
                          tableauLenAt_apply_entry hT h1, hbl]⟩)
                    omega
                  · rintro ⟨hrr0, h1, hbl, hlt1, hle1⟩
                    refine ⟨h1, hbl, by omega, ?_⟩
                    have : (T r ⟨k, Nat.lt_of_succ_lt h1⟩).val ≠ m := fun h ↦
                      hrr0 (hT.col_injective k r r₀ _ hcr₀
                        ((Fin.ext (h.trans hxm.symm)).trans hTr₀.symm))
                    omega
                rw [hAeq, Finset.card_erase_of_mem hr0A]; simp only [hxV, ite_false]; omega
            · -- x = T r₀ k with β r₀ < l: BOTH A = ∅, x ∉ V, AND A' = ∅!
              have hA0 : A = ∅ := Finset.filter_eq_empty_iff.mpr fun r _ ⟨h1, hbl, hlt1, hle1⟩ ↦
                hno_cross r r₀ h1 hcr₀ hbl hr₀_lt
                  ⟨by rw [hTr₀]; exact Fin.le_def.mpr (by omega),
                   by rw [hTr₀]; exact Fin.le_def.mpr (by omega)⟩
              have hxNotV : x ∉ V := by
                intro hxV; rcases Finset.mem_filter.mp hxV with ⟨_, hux⟩
                have hxS1 : x ∈ diagramColSet (diagramOfTableau T) (k + 1) := by
                  by_contra hnot
                  have h0 : u x = 0 := tableauLenAt_eq_zero_of_notMem hnot
                  omega
                rcases mem_diagramOfTableau_iff.mp (mem_diagramColSet_iff.mp hxS1) with
                  ⟨r₁, hcr₁, hTr₁⟩
                have hβr₁ : β r₁ = l := by
                  rw [← tableauLenAt_apply_entry hT hcr₁, hTr₁]; exact hux
                exact hno_cross r₁ r₀ hcr₁ hcr₀ hβr₁ hr₀_lt
                  ⟨by rw [hTr₁, hTr₀],
                   by rw [hTr₀, ← hTr₁]; exact hT.row_antitone r₁ _ _ (Nat.le_succ k)⟩
              have hA'0 : A' = ∅ := Finset.filter_eq_empty_iff.mpr fun r _ ⟨h1, hbl, hlt1, hle1⟩ ↦
                hno_cross r r₀ h1 hcr₀ hbl hr₀_lt
                  ⟨by rw [hTr₀]; exact Fin.le_def.mpr (by omega),
                   by rw [hTr₀]; exact Fin.le_def.mpr (by omega)⟩
              change (if x ∈ Sle ∧ 0 < A.card + if x ∈ V then 1 else 0
                then (A.card + if x ∈ V then 1 else 0) - 1
                else A.card + if x ∈ V then 1 else 0) = A'.card
              simp [hA0, hxNotV, hA'0]
          · -- x ∉ Sle: no r with β r = l has T r k = x!
            have hno_end : ∀ (r : Fin n) (h1 : k + 1 < β r), β r = l →
                T r ⟨k, Nat.lt_of_succ_lt h1⟩ ≠ x := fun r h1 hbl hEq ↦
              hxSle (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [← hEq, tableauLenAt_apply_entry hT (Nat.lt_of_succ_lt h1)]; omega, by
                rw [← hEq, tableauLenAt_apply_entry hT (Nat.lt_of_succ_lt h1)]; omega⟩)
            change (if x ∈ Sle ∧ 0 < A.card + if x ∈ V then 1 else 0
              then (A.card + if x ∈ V then 1 else 0) - 1
              else A.card + if x ∈ V then 1 else 0) = A'.card
            simp only [hxSle, false_and, ite_false]
            by_cases hxV : x ∈ V
            · rcases Finset.mem_filter.mp hxV with ⟨_, hux⟩
              have hxS1 : x ∈ diagramColSet (diagramOfTableau T) (k + 1) := by
                by_contra hnot
                have h0 : u x = 0 := tableauLenAt_eq_zero_of_notMem hnot
                omega
              rcases mem_diagramOfTableau_iff.mp (mem_diagramColSet_iff.mp hxS1) with
                ⟨r₁, hcr₁, hTr₁⟩
              have hβr₁ : β r₁ = l := by
                rw [← tableauLenAt_apply_entry hT hcr₁, hTr₁]; exact hux
              have hr1NotA : r₁ ∉ A := by
                simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
                rintro ⟨h1, _, hlt1, _⟩; rw [hTr₁, hxm] at hlt1; omega
              have hAeq : A' = insert r₁ A := by
                ext r; simp only [A', A, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_insert]
                constructor
                · rintro ⟨h1, hbl, hlt1, hle1⟩
                  by_cases hrr1 : r = r₁
                  · exact Or.inl hrr1
                  · refine Or.inr ⟨h1, hbl, ?_, by omega⟩
                    have : (T r ⟨k + 1, h1⟩).val ≠ m := fun h ↦
                      hrr1 (hT.col_injective (k + 1) r r₁ h1 hcr₁
                        ((Fin.ext (h.trans hxm.symm)).trans hTr₁.symm))
                    omega
                · rintro (hrr1 | ⟨h1, hbl, hlt1, hle1⟩)
                  · subst hrr1
                    refine ⟨hcr₁, hβr₁, by rw [hTr₁, hxm]; omega, ?_⟩
                    have hle_c := hT.row_antitone r ⟨k, Nat.lt_of_succ_lt hcr₁⟩ ⟨k + 1, hcr₁⟩
                      (Nat.le_succ k)
                    have hlt_c := lt_of_le_of_ne (hTr₁ ▸ hle_c) (hno_end r hcr₁ hβr₁).symm
                    have := Fin.lt_def.mp hlt_c; omega
                  · refine ⟨h1, hbl, by omega, ?_⟩
                    have : (T r ⟨k, Nat.lt_of_succ_lt h1⟩).val ≠ m := fun h ↦
                      hno_end r h1 hbl (Fin.ext (h.trans hxm.symm))
                    omega
              rw [hAeq, Finset.card_insert_of_notMem hr1NotA]; simp [hxV]
            · have hAeq : A' = A := by
                ext r; simp only [A', A, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨h1, hbl, hlt1, hle1⟩
                  refine ⟨h1, hbl, ?_, by omega⟩
                  have : (T r ⟨k + 1, h1⟩).val ≠ m := fun h ↦
                    hxV (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                      change tableauLenAt T (k + 1) x = l
                      rw [← (Fin.ext (h.trans hxm.symm) : T r ⟨k + 1, h1⟩ = x),
                        tableauLenAt_apply_entry hT h1, hbl]⟩)
                  omega
                · rintro ⟨h1, hbl, hlt1, hle1⟩
                  refine ⟨h1, hbl, by omega, ?_⟩
                  have : (T r ⟨k, Nat.lt_of_succ_lt h1⟩).val ≠ m := fun h ↦
                    hno_end r h1 hbl (Fin.ext (h.trans hxm.symm))
                  omega
              simp [hxV, hAeq]
      ext x; simp only [mem_greedyMatch_iff, Sle, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hdebt x.val (le_of_lt x.isLt)]
      constructor
      · rintro ⟨⟨hpos, hle⟩, hdpos⟩
        rcases hle.eq_or_lt with hEq | hLt
        · exact hEq
        · exfalso
          have hxS : x ∈ S := by
            by_contra hnot; have := tableauLenAt_eq_zero_of_notMem hnot; omega
          rcases mem_diagramOfTableau_iff.mp (mem_diagramColSet_iff.mp hxS) with ⟨r₀, hcr₀, hTr₀⟩
          have hβr₀ : β r₀ < l := by rwa [← tableauLenAt_apply_entry hT hcr₀, hTr₀]
          have hno_cross : ∀ (r₁ : Fin n) (h1 : k + 1 < β r₁), β r₁ = l →
              ¬ (T r₁ ⟨k + 1, h1⟩ ≤ x ∧ x ≤ T r₁ ⟨k, Nat.lt_of_succ_lt h1⟩) := by
            rintro r₁ h1 hr₁ ⟨hle1, hle2⟩
            rcases lt_trichotomy r₁ r₀ with hlt | rfl | hgt
            · have hlt2 : T r₀ ⟨k, hcr₀⟩ < T r₁ ⟨k, Nat.lt_of_succ_lt h1⟩ :=
                lt_of_le_of_ne (hTr₀.symm ▸ hle2) fun h ↦
                  hlt.ne' (hT.col_injective k r₀ r₁ hcr₀ _ h)
              rcases hT.qk3 k r₁ r₀ (Nat.lt_of_succ_lt h1) hcr₀ hlt hlt2 with ⟨_, hlt1⟩
              exact not_lt_of_ge (hTr₀.symm ▸ hle1) hlt1
            · omega
            · exact not_lt_of_ge (hTr₀.symm ▸ hle1) (hT.qk4 k r₀ r₁ hcr₀ h1 hgt (by omega))
          have hA0 : (Finset.univ.filter fun r : Fin n ↦
              ∃ (h1 : k + 1 < β r), β r = l ∧
                (T r ⟨k + 1, h1⟩).val < x.val ∧ x.val ≤ (T r ⟨k, Nat.lt_of_succ_lt h1⟩).val) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun r _ ⟨h1, hbl, hlt1, hle1⟩ ↦
              hno_cross r h1 hbl ⟨Fin.le_def.mpr (le_of_lt hlt1), Fin.le_def.mpr hle1⟩
          have hxNotV : x ∉ V := by
            intro hxV; rcases Finset.mem_filter.mp hxV with ⟨_, hux⟩
            have hxS1 : x ∈ diagramColSet (diagramOfTableau T) (k + 1) := by
              by_contra hnot
              have h0 : u x = 0 := tableauLenAt_eq_zero_of_notMem hnot
              omega
            rcases mem_diagramOfTableau_iff.mp (mem_diagramColSet_iff.mp hxS1) with
              ⟨r₁, hcr₁, hTr₁⟩
            have hβr₁ : β r₁ = l := by
              rw [← tableauLenAt_apply_entry hT hcr₁, hTr₁]; exact hux
            exact hno_cross r₁ hcr₁ hβr₁
              ⟨by rw [hTr₁], by rw [← hTr₁]; exact hT.row_antitone r₁ _ _ (Nat.le_succ k)⟩
          rw [hA0] at hdpos
          simp [hxNotV] at hdpos
      · intro hEq
        refine ⟨⟨by omega, le_of_eq hEq⟩, ?_⟩
        have hxS : x ∈ S := by
          by_contra hnot; have := tableauLenAt_eq_zero_of_notMem hnot; omega
        rcases mem_diagramOfTableau_iff.mp (mem_diagramColSet_iff.mp hxS) with ⟨r₀, hcr₀, hTr₀⟩
        have hβr₀ : β r₀ = l := by rw [← tableauLenAt_apply_entry hT hcr₀, hTr₀]; exact hEq
        have h1r₀ : k + 1 < β r₀ := by omega
        have hanti : T r₀ ⟨k + 1, h1r₀⟩ ≤ x := hTr₀ ▸ hT.row_antitone r₀ _ _ (Nat.le_succ k)
        rcases hanti.eq_or_lt with hE | hL
        · have hxV : x ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change tableauLenAt T (k + 1) x = l
            rw [← hE, tableauLenAt_apply_entry hT h1r₀, hβr₀]⟩
          simp [hxV]
        · have hr0A : r₀ ∈ Finset.univ.filter fun r : Fin n ↦
              ∃ (h1 : k + 1 < β r), β r = l ∧
                (T r ⟨k + 1, h1⟩).val < x.val ∧ x.val ≤ (T r ⟨k, Nat.lt_of_succ_lt h1⟩).val :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1r₀, hβr₀, hL, by rw [hTr₀]⟩
          have := Finset.card_pos.mpr ⟨r₀, hr0A⟩; omega
    -- Assemble threadStep u S k = tableauLenAt T k by induction on L = sup u
    have hgt_eq : ∀ l : ℕ, k + 1 ≤ l →
        greedyMatch (Finset.univ.filter fun v : Fin n ↦ l < u v) S =
          Finset.univ.filter fun v : Fin n ↦ l < tableauLenAt T k v := by
      intro l hl
      set L := max (Finset.univ.sup β) l
      suffices hrec : ∀ t : ℕ, l + t ≤ L →
          greedyMatch (Finset.univ.filter fun v : Fin n ↦ L - t < u v) S =
            Finset.univ.filter fun v : Fin n ↦ L - t < tableauLenAt T k v by
        have := hrec (L - l) (by omega)
        have heq : L - (L - l) = l := by omega
        rwa [heq] at this
      intro t ht; induction t with
      | zero =>
        rw [Nat.sub_zero]
        have hV : (Finset.univ.filter fun v : Fin n ↦ L < u v) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun v _ hv ↦ by
            simp only [u, tableauLenAt] at hv; split_ifs at hv with h
            · have := Finset.le_sup (f := β) (Finset.mem_univ h.choose); omega
            · omega
        have hF : (Finset.univ.filter fun v : Fin n ↦ L < tableauLenAt T k v) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun v _ hv ↦ by
            simp only [tableauLenAt] at hv; split_ifs at hv with h
            · have := Finset.le_sup (f := β) (Finset.mem_univ h.choose); omega
            · omega
        rw [hV, hF, greedyMatch_empty]
      | succ t iht =>
        have hprev := iht (by omega)
        set m := L - t
        have hm_gt : k + 1 < m := by omega
        have hdisj : Disjoint (Finset.univ.filter fun v : Fin n ↦ m < u v)
            (Finset.univ.filter fun v : Fin n ↦ u v = m) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
        have hunion : (Finset.univ.filter fun v : Fin n ↦ L - (t + 1) < u v) =
            (Finset.univ.filter fun v : Fin n ↦ m < u v) ∪
              (Finset.univ.filter fun v : Fin n ↦ u v = m) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
        rw [hunion, greedyMatch_union hdisj, hprev]
        have hsdiff : S \ (Finset.univ.filter fun v : Fin n ↦ m < tableauLenAt T k v) =
            Finset.univ.filter fun v : Fin n ↦ 0 < tableauLenAt T k v ∧ tableauLenAt T k v ≤ m := by
          ext v; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hvS : v ∈ S
          · rcases mem_diagramOfTableau_iff.mp (mem_diagramColSet_iff.mp hvS) with ⟨r, hcr, hTr⟩
            have hvval : tableauLenAt T k v = β r := hTr ▸ tableauLenAt_apply_entry hT hcr
            rw [hvval]; simp only [hvS, true_and]; omega
          · rw [tableauLenAt_eq_zero_of_notMem hvS]
            exact ⟨fun h ↦ absurd h.1 hvS, fun h ↦ absurd h.1 (Nat.not_lt_zero 0)⟩
        rw [hsdiff, hmatch_level m hm_gt]
        ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    ext x
    by_cases hxS : x ∈ S
    · have hpos_lhs : 0 < threadStep u S k x := (threadStep_pos_iff hu).mpr hxS
      rcases mem_diagramOfTableau_iff.mp (mem_diagramColSet_iff.mp hxS) with ⟨r, hcr, hTr⟩
      have hval_rhs : tableauLenAt T k x = β r := hTr ▸ tableauLenAt_apply_entry hT hcr
      rw [hval_rhs]
      rcases (Nat.succ_le_of_lt hcr).eq_or_lt with hEq | hGt
      · have hEq' : k + 1 = β r := hEq
        have hnotgt : ¬ (k + 1 < threadStep u S k x) := by
          rw [threadStep_gt_iff hu le_rfl, hgt_eq (k + 1) le_rfl]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hval_rhs, hEq',
            lt_self_iff_false, not_false_eq_true]
        have hb := (threadStepAux_bounds u S k (Finset.univ.sup u) hu x).1 hxS
        rw [threadStep_def] at hnotgt ⊢; omega
      · have hGt' : k + 1 < β r := hGt
        have hxF : x ∈ Finset.univ.filter fun v : Fin n ↦ threadStep u S k v = β r := by
          rw [threadStep_fiber hu hGt', hgt_eq (β r) (le_of_lt hGt')]
          have hsdiff : S \ (Finset.univ.filter fun v : Fin n ↦ β r < tableauLenAt T k v) =
              Finset.univ.filter fun v : Fin n ↦
                0 < tableauLenAt T k v ∧ tableauLenAt T k v ≤ β r := by
            ext v; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hvS : v ∈ S
            · rcases mem_diagramOfTableau_iff.mp (mem_diagramColSet_iff.mp hvS) with ⟨r', hc', hT'⟩
              have hvval : tableauLenAt T k v = β r' := hT' ▸ tableauLenAt_apply_entry hT hc'
              rw [hvval]; simp only [hvS, true_and]; omega
            · rw [tableauLenAt_eq_zero_of_notMem hvS]
              exact ⟨fun h ↦ absurd h.1 hvS, fun h ↦ absurd h.1 (Nat.not_lt_zero 0)⟩
          rw [hsdiff, hmatch_level (β r) hGt']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval_rhs⟩
        exact (Finset.mem_filter.mp hxF).2
    · rw [tableauLenAt_eq_zero_of_notMem hxS, threadStep_def,
        threadStepAux_eq_zero_of_notMem _ _ _ _ hxS]

end ThreadLengths

end KeyPolynomial
