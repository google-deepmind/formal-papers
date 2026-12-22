module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Int.Interval
public import PaperLib.GroupTheory.AsymptoticRigidity.Nilprogression

/-!
# Hall Collecting and Volume Bounds for Upper-Triangular Nilprogressions

This module proves quantitative Hall collecting for upper-triangular noncommutative progressions
(`Group.Nilprogression.IsUpperTriangular`): every element of `P₀.progression` can be collected into
an ordered product `Group.evalOrderedBox P₀.gen n` with coordinates bounded by `B * P₀.scale i`
for an explicit constant `B = Group.hallCollectBound r C` depending only on the rank `r` and
commutator constant `C`.

## Main declarations

* `Group.hallCollectBound`: recursive Hall-collecting inflation bound depending only on `r` and `C`.
* `Group.Nilprogression.exists_evalOrderedBox_of_isUpperTriangular`: collects any element of an
  upper-triangular nilprogression into an ordered box of scale `hallCollectBound r C * P₀.scale i`.
* `Group.Nilprogression.ncard_progression_le_of_isUpperTriangular`: volume upper bound
  `|P₀.progression| ≤ K * ∏ i, (2 * ⌊P₀.scale i⌋ + 1)` with `K` depending only on `r` and `C`.
* `Group.Nilprogression.isInNormalForm_of_upperTriangular_injOn`: upgrades step-`s` nilpotency,
  `C₀`-upper-triangularity, and `C₀`-box injectivity to full `C`-normal form.
-/

@[expose] public section

open Set
open scoped Pointwise BigOperators commutatorElement

namespace Group

section HallCollecting

/-- Recursive inflation factor `hallCollectStep r C k` after collecting the first `k` generators
of a rank-`r` nilprogression with upper-triangular commutator constant `C`. -/
noncomputable def hallCollectStep (r : ℕ) (C : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => hallCollectStep r C k * Real.exp (hallCollectStep r C k * (r : ℝ) * C)

@[simp] theorem hallCollectStep_zero (r : ℕ) (C : ℝ) : hallCollectStep r C 0 = 1 := rfl

@[simp] theorem hallCollectStep_succ (r : ℕ) (C : ℝ) (k : ℕ) :
    hallCollectStep r C (k + 1) =
      hallCollectStep r C k * Real.exp (hallCollectStep r C k * (r : ℝ) * C) := rfl

/-- Overall Hall-collecting coordinate inflation bound for rank `r` and constant `C`. -/
noncomputable def hallCollectBound (r : ℕ) (C : ℝ) : ℝ :=
  hallCollectStep r C r

@[simp] theorem hallCollectBound_def (r : ℕ) (C : ℝ) :
    hallCollectBound r C = hallCollectStep r C r := rfl

/-- Volume-normal-form constant derived from Hall collecting at rank `r` and constant `C`. -/
noncomputable def hallVolumeConst (r : ℕ) (C : ℝ) : ℝ :=
  max C ((2 * hallCollectBound r C + 1) ^ r)

@[simp] theorem hallVolumeConst_def (r : ℕ) (C : ℝ) :
    hallVolumeConst r C = max C ((2 * hallCollectBound r C + 1) ^ r) := rfl

theorem one_le_hallCollectStep (r : ℕ) {C : ℝ} (hC : 0 ≤ C) (k : ℕ) :
    1 ≤ hallCollectStep r C k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [hallCollectStep]
    have hexp : 1 ≤ Real.exp (hallCollectStep r C k * (r : ℝ) * C) :=
      Real.one_le_exp (by positivity)
    nlinarith

theorem hallCollectStep_mono (r : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    Monotone (hallCollectStep r C) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  simp only [hallCollectStep]
  have h1 : 1 ≤ hallCollectStep r C k := one_le_hallCollectStep r hC k
  have hexp : 1 ≤ Real.exp (hallCollectStep r C k * (r : ℝ) * C) :=
    Real.one_le_exp (by positivity)
  nlinarith

theorem one_le_hallCollectBound (r : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    1 ≤ hallCollectBound r C :=
  one_le_hallCollectStep r hC r

theorem one_le_hallVolumeConst (r : ℕ) {C : ℝ} (hC : 1 ≤ C) :
    1 ≤ hallVolumeConst r C :=
  le_trans hC (le_max_left _ _)

theorem le_hallVolumeConst (r : ℕ) (C : ℝ) : C ≤ hallVolumeConst r C :=
  le_max_left _ _

private lemma signedGen_comm_swap {G : Type*} [Group G] (a b : G) (b₁ b₂ : Bool) :
    signedGen b b₂ * signedGen a b₁ =
      signedGen a b₁ * signedGen b b₂ * ⁅signedGen a (!b₁), signedGen b (!b₂)⁆⁻¹ := by
  have ha : signedGen a (!b₁) = (signedGen a b₁)⁻¹ := by cases b₁ <;> simp
  have hb : signedGen b (!b₂) = (signedGen b b₂)⁻¹ := by cases b₂ <;> simp
  rw [ha, hb, commutatorElement_def]
  group

private lemma countP_eq_map_tailIdx {r : ℕ} (j i : Fin r)
    (w : List (Fin (r - (j.val + 1)) × Bool)) :
    ((w.map fun p ↦ (tailIdx j p.1, p.2)).countP fun p ↦ p.1 == i) =
      if h : j.val < i.val then
        w.countP fun p ↦ p.1 == ⟨i.val - (j.val + 1), by omega⟩
      else 0 := by
  induction w with
  | nil => simp
  | cons hd tl ih =>
    rw [List.map_cons, List.countP_cons, ih]
    by_cases h : j.val < i.val
    · simp only [h, ↓reduceDIte, List.countP_cons]
      have hiff : (tailIdx j hd.1 == i) = (hd.1 == ⟨i.val - (j.val + 1), by omega⟩) := by
        rw [Bool.eq_iff_iff]
        simp only [beq_iff_eq, Fin.ext_iff, val_tailIdx]
        omega
      simp only [hiff]
    · simp only [h, ↓reduceDIte]
      have hne : (tailIdx j hd.1 == i) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq
        have hval := congrArg Fin.val heq
        simp only [val_tailIdx] at hval
        omega
      simp [hne]

private lemma push_left_one {G : Type*} [Group G] {r : ℕ} (P₀ : Nilprogression G r)
    {C : ℝ} (hut : P₀.IsUpperTriangular C) (k : Fin r) (b : Bool)
    (u : List (Fin r × Bool)) (hu : ∀ p ∈ u, k.val < p.1.val) :
    ∃ u' : List (Fin r × Bool),
      evalSignedWord P₀.gen u * signedGen (P₀.gen k) b =
        signedGen (P₀.gen k) b * evalSignedWord P₀.gen u' ∧
      (∀ p ∈ u', k.val < p.1.val) ∧
      ∀ i : Fin r, k.val < i.val →
        ((u'.countP fun p ↦ p.1 == i) : ℝ) ≤
          ((u.countP fun p ↦ p.1 == i) : ℝ) +
            ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ k.val < j.val ∧ j.val < i.val),
              ((u.countP fun p ↦ p.1 == j) : ℝ) *
                (C * P₀.scale i / (P₀.scale k * P₀.scale j)) := by
  induction u with
  | nil =>
    refine ⟨[], by simp, by simp, fun i _ ↦ by simp⟩
  | cons hd tl ih =>
    have hhd : k.val < hd.1.val := hu hd (List.mem_cons_self ..)
    have htl : ∀ p ∈ tl, k.val < p.1.val := fun p hp ↦ hu p (List.mem_cons_of_mem hd hp)
    obtain ⟨tl', htl_eval, htl_gt, htl_cnt⟩ := ih htl
    have hcomm_mem : ⁅signedGen (P₀.gen k) (!b), signedGen (P₀.gen hd.1) (!hd.2)⁆⁻¹ ∈
        noncommProgression (tailGen P₀.gen hd.1) (tailScale P₀.scale C k hd.1) := by
      rw [← inv_noncommProgression]
      exact Set.inv_mem_inv.mpr (hut k hd.1 hhd (!b) (!hd.2))
    obtain ⟨wc, hwc_cnt, hwc_eval⟩ := hcomm_mem
    let wlift : List (Fin r × Bool) := wc.map fun p ↦ (tailIdx hd.1 p.1, p.2)
    have hwlift_eval : evalSignedWord P₀.gen wlift = evalSignedWord (tailGen P₀.gen hd.1) wc := by
      simp only [wlift, evalSignedWord_def, List.map_map]
      congr 1
    have hwlift_gt : ∀ p ∈ wlift, k.val < p.1.val := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨q, -, rfl⟩
      simp only [val_tailIdx]
      omega
    refine ⟨hd :: (wlift ++ tl'), ?_, ?_, ?_⟩
    · rw [evalSignedWord_cons, mul_assoc, htl_eval, ← mul_assoc,
        signedGen_comm_swap (P₀.gen k) (P₀.gen hd.1) b hd.2, ← hwc_eval, ← hwlift_eval,
        evalSignedWord_cons, evalSignedWord_append]
      group
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hhd
      · rcases List.mem_append.mp hp' with h1 | h2
        · exact hwlift_gt p h1
        · exact htl_gt p h2
    · intro i hi
      rw [List.countP_cons, List.countP_append, List.countP_cons]
      have hcnt_wlift : ((wlift.countP fun p ↦ p.1 == i) : ℝ) ≤
          if hd.1.val < i.val then C * P₀.scale i / (P₀.scale k * P₀.scale hd.1) else 0 := by
        simp only [wlift, countP_eq_map_tailIdx]
        split_ifs with hlt
        · have hle_int := hwc_cnt ⟨i.val - (hd.1.val + 1), by omega⟩
          have hle_real : ((wc.countP fun p ↦ p.1 == ⟨i.val - (hd.1.val + 1), by omega⟩ : ℕ) : ℝ) ≤
              tailScale P₀.scale C k hd.1 ⟨i.val - (hd.1.val + 1), by omega⟩ := by
            exact_mod_cast le_trans (by exact_mod_cast hle_int)
              (Int.floor_le (tailScale P₀.scale C k hd.1 ⟨i.val - (hd.1.val + 1), by omega⟩))
          have hidx : tailIdx hd.1 ⟨i.val - (hd.1.val + 1), by omega⟩ = i := by
            ext; simp only [val_tailIdx]; omega
          simpa only [tailScale_apply, hidx] using hle_real
        · simp
      have hsum_split :
          ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ k.val < j.val ∧ j.val < i.val),
              (((hd :: tl).countP fun p ↦ p.1 == j) : ℝ) *
                (C * P₀.scale i / (P₀.scale k * P₀.scale j)) =
            (∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ k.val < j.val ∧ j.val < i.val),
              ((tl.countP fun p ↦ p.1 == j) : ℝ) *
                (C * P₀.scale i / (P₀.scale k * P₀.scale j))) +
            (if hd.1.val < i.val then C * P₀.scale i / (P₀.scale k * P₀.scale hd.1) else 0) := by
        have hterm : ∀ j : Fin r,
            (((hd :: tl).countP fun p ↦ p.1 == j) : ℝ) *
              (C * P₀.scale i / (P₀.scale k * P₀.scale j)) =
            ((tl.countP fun p ↦ p.1 == j) : ℝ) * (C * P₀.scale i / (P₀.scale k * P₀.scale j)) +
            (if hd.1 = j then C * P₀.scale i / (P₀.scale k * P₀.scale j) else 0) := fun j ↦ by
          rw [List.countP_cons]
          by_cases heq : hd.1 = j
          · simp [heq, add_mul]
          · have hbeq : (hd.1 == j) = false := beq_eq_false_iff_ne.mpr heq
            simp [heq, hbeq]
        simp_rw [hterm, Finset.sum_add_distrib]
        congr 1
        by_cases hlt : hd.1.val < i.val
        · rw [ite_eq_left_iff.mpr (fun h' ↦ (h' hlt).elim)]
          have hmem : hd.1 ∈ Finset.univ.filter (fun j : Fin r ↦ k.val < j.val ∧ j.val < i.val) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhd, hlt⟩
          rw [Finset.sum_eq_single hd.1]
          · simp
          · intro b _ hne; simp [Ne.symm hne]
          · intro hnot; exact (hnot hmem).elim
        · rw [ite_eq_right_iff.mpr (fun h' ↦ (hlt h').elim)]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hne : hd.1 ≠ j := fun heq ↦ hlt (heq ▸ hj.2)
          simp [hne]
      rw [hsum_split]
      have htl_i := htl_cnt i hi
      push_cast
      linarith

private lemma split_first_of_countP_pos {α : Type*} (p : α → Bool) (w : List α)
    (hpos : 0 < w.countP p) :
    ∃ (u : List α) (a : α) (v : List α),
      w = u ++ a :: v ∧ p a = true ∧ ∀ x ∈ u, p x = false := by
  induction w with
  | nil => simp at hpos
  | cons hd tl ih =>
    by_cases hhd : p hd = true
    · exact ⟨[], hd, tl, rfl, hhd, by simp⟩
    · have hfalse : p hd = false := Bool.eq_false_iff.mpr hhd
      rw [List.countP_cons, hfalse] at hpos
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hpos
      obtain ⟨u, a, v, htl_eq, ha, hu⟩ := ih hpos
      refine ⟨hd :: u, a, v, by simp [htl_eq], ha, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hfalse
      · exact hu x hx'

private lemma collect_one_letter {G : Type*} [Group G] {r : ℕ} (P₀ : Nilprogression G r)
    {C : ℝ} (hC : 0 ≤ C) (hscale : ∀ i : Fin r, 0 < P₀.scale i)
    (hut : P₀.IsUpperTriangular C) (k : Fin r) {α : ℝ} (hα : 0 ≤ α)
    (w : List (Fin r × Bool)) (hw_ge : ∀ p ∈ w, k.val ≤ p.1.val)
    (hw_cnt : ∀ i : Fin r, k.val ≤ i.val → ((w.countP fun p ↦ p.1 == i) : ℝ) ≤ α * P₀.scale i) :
    ∃ (nk : ℤ) (w' : List (Fin r × Bool)),
      evalSignedWord P₀.gen w = P₀.gen k ^ nk * evalSignedWord P₀.gen w' ∧
      |(nk : ℝ)| ≤ α * P₀.scale k ∧
      (∀ p ∈ w', k.val < p.1.val) ∧
      ∀ i : Fin r, k.val < i.val →
        ((w'.countP fun p ↦ p.1 == i) : ℝ) ≤
          α * Real.exp (α * (r : ℝ) * C) * P₀.scale i := by
  have haux : ∀ (t : ℕ) (B : ℝ), 0 ≤ B →
      ∀ (v : List (Fin r × Bool)),
        (v.countP fun p ↦ p.1 == k) = t →
        (∀ p ∈ v, k.val ≤ p.1.val) →
        (∀ i : Fin r, k.val < i.val → ((v.countP fun p ↦ p.1 == i) : ℝ) ≤ B * P₀.scale i) →
        ∃ (nk : ℤ) (v' : List (Fin r × Bool)),
          evalSignedWord P₀.gen v = P₀.gen k ^ nk * evalSignedWord P₀.gen v' ∧
          |(nk : ℝ)| ≤ (t : ℝ) ∧
          (∀ p ∈ v', k.val < p.1.val) ∧
          ∀ i : Fin r, k.val < i.val →
            ((v'.countP fun p ↦ p.1 == i) : ℝ) ≤
              B * (1 + (r : ℝ) * C / P₀.scale k) ^ t * P₀.scale i := by
    intro t
    induction t with
    | zero =>
      intro B _ v hcnt hv_ge hv_cnt
      refine ⟨0, v, by simp, by simp, fun p hp ↦ ?_, fun i hi ↦ by simpa using hv_cnt i hi⟩
      have hge := hv_ge p hp
      have hne : p.1 ≠ k := by
        intro heq
        have hpos : 0 < v.countP (fun q ↦ q.1 == k) :=
          List.countP_pos_iff.mpr ⟨p, hp, beq_iff_eq.mpr heq⟩
        omega
      have hne_val : p.1.val ≠ k.val := fun h ↦ hne (Fin.ext h)
      omega
    | succ t ih =>
      intro B hB v hcnt hv_ge hv_cnt
      have hpos : 0 < v.countP (fun p ↦ p.1 == k) := by omega
      obtain ⟨u, a, rest, hv_eq, ha_eq, hu_ne⟩ :=
        split_first_of_countP_pos (fun p : Fin r × Bool ↦ p.1 == k) v hpos
      have hak : a.1 = k := beq_iff_eq.mp ha_eq
      have hu_gt : ∀ p ∈ u, k.val < p.1.val := fun p hp ↦ by
        have hge := hv_ge p (hv_eq ▸ List.mem_append_left _ hp)
        have hne : p.1 ≠ k := beq_eq_false_iff_ne.mp (hu_ne p hp)
        have hne_val : p.1.val ≠ k.val := fun h ↦ hne (Fin.ext h)
        omega
      obtain ⟨u', hu'_eval, hu'_gt, hu'_cnt⟩ := push_left_one P₀ hut k a.2 u hu_gt
      let v1 : List (Fin r × Bool) := u' ++ rest
      have hv1_cnt_k : (v1.countP fun p ↦ p.1 == k) = t := by
        have hu'_zero : (u'.countP fun p ↦ p.1 == k) = 0 :=
          List.countP_eq_zero.mpr fun p hp ↦ by
            have := hu'_gt p hp
            rw [beq_iff_eq]
            intro heq; omega
        have hu_zero : (u.countP fun p ↦ p.1 == k) = 0 :=
          List.countP_eq_zero.mpr fun p hp ↦ by simp [hu_ne p hp]
        have hv_split : (v.countP fun p ↦ p.1 == k) =
            (u.countP fun p ↦ p.1 == k) + (if a.1 == k then 1 else 0) +
              (rest.countP fun p ↦ p.1 == k) := by
          rw [hv_eq, List.countP_append, List.countP_cons]; omega
        rw [List.countP_append, hu'_zero, zero_add]
        simp only [ha_eq, ↓reduceIte, hu_zero, zero_add] at hv_split
        omega
      have hv1_ge : ∀ p ∈ v1, k.val ≤ p.1.val := fun p hp ↦ by
        rcases List.mem_append.mp hp with h1 | h2
        · exact le_of_lt (hu'_gt p h1)
        · exact hv_ge p (hv_eq ▸ List.mem_append_right u (List.mem_cons_of_mem a h2))
      let B1 : ℝ := B * (1 + (r : ℝ) * C / P₀.scale k)
      have hB1 : 0 ≤ B1 := mul_nonneg hB (by have := hscale k; positivity)
      have hv1_cnt : ∀ i : Fin r, k.val < i.val →
          ((v1.countP fun p ↦ p.1 == i) : ℝ) ≤ B1 * P₀.scale i := by
        intro i hi
        have hne_ai : (a.1 == i) = false := by
          rw [beq_eq_false_iff_ne, hak]
          intro heq; omega
        have hv_i : (v.countP fun p ↦ p.1 == i) =
            (u.countP fun p ↦ p.1 == i) + (rest.countP fun p ↦ p.1 == i) := by
          rw [hv_eq, List.countP_append, List.countP_cons, hne_ai]; simp
        have hstep := hu'_cnt i hi
        have hsum_le :
            ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ k.val < j.val ∧ j.val < i.val),
              ((u.countP fun p ↦ p.1 == j) : ℝ) *
                (C * P₀.scale i / (P₀.scale k * P₀.scale j)) ≤
            (r : ℝ) * (B * C / P₀.scale k * P₀.scale i) := by
          have hterm_le : ∀ j ∈ Finset.univ.filter (fun j : Fin r ↦ k.val < j.val ∧ j.val < i.val),
              ((u.countP fun p ↦ p.1 == j) : ℝ) *
                (C * P₀.scale i / (P₀.scale k * P₀.scale j)) ≤
              B * C / P₀.scale k * P₀.scale i := fun j hj ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have hne_aj : (a.1 == j) = false := by
              rw [beq_eq_false_iff_ne, hak]; intro heq; omega
            have hu_le_v : (u.countP fun p ↦ p.1 == j) ≤ (v.countP fun p ↦ p.1 == j) := by
              rw [hv_eq, List.countP_append, List.countP_cons, hne_aj]; omega
            have hu_le : ((u.countP fun p ↦ p.1 == j) : ℝ) ≤ B * P₀.scale j :=
              le_trans (by exact_mod_cast hu_le_v) (hv_cnt j hj.1)
            have hfac_nonneg : 0 ≤ C * P₀.scale i / (P₀.scale k * P₀.scale j) := by
              have := hscale i; have := hscale k; have := hscale j; positivity
            have hmul := mul_le_mul_of_nonneg_right hu_le hfac_nonneg
            have hsimp : B * P₀.scale j * (C * P₀.scale i / (P₀.scale k * P₀.scale j)) =
                B * C / P₀.scale k * P₀.scale i := by
              have hjk : P₀.scale j ≠ 0 := ne_of_gt (hscale j)
              have hkk : P₀.scale k ≠ 0 := ne_of_gt (hscale k)
              field_simp [hjk, hkk]
            linarith
          have h1 := Finset.sum_le_sum hterm_le
          rw [Finset.sum_const, nsmul_eq_mul] at h1
          have hcard : ((Finset.univ.filter (fun j : Fin r ↦ k.val < j.val ∧
              j.val < i.val)).card : ℝ) ≤
              (r : ℝ) := by
            have hle := Finset.card_filter_le (Finset.univ : Finset (Fin r))
              (fun j : Fin r ↦ k.val < j.val ∧ j.val < i.val)
            rw [Finset.card_univ, Fintype.card_fin] at hle
            exact_mod_cast hle
          have hval_nn : 0 ≤ B * C / P₀.scale k * P₀.scale i := by
            have := hscale k; have := hscale i; positivity
          exact le_trans h1 (mul_le_mul_of_nonneg_right hcard hval_nn)
        have hv_bound := hv_cnt i hi
        have hv1_real : ((v1.countP fun p ↦ p.1 == i) : ℝ) =
            ((u'.countP fun p ↦ p.1 == i) : ℝ) + ((rest.countP fun p ↦ p.1 == i) : ℝ) := by
          simp [v1, List.countP_append]
        have hv_real : ((v.countP fun p ↦ p.1 == i) : ℝ) =
            ((u.countP fun p ↦ p.1 == i) : ℝ) + ((rest.countP fun p ↦ p.1 == i) : ℝ) := by
          exact_mod_cast hv_i
        have hB1_eq : B1 * P₀.scale i =
            B * P₀.scale i + (r : ℝ) * (B * C / P₀.scale k * P₀.scale i) := by
          dsimp only [B1]; ring
        linarith
      obtain ⟨nk_tail, v', hv1_eval, hnk_tail, hv'_gt, hv'_cnt⟩ :=
        ih B1 hB1 v1 hv1_cnt_k hv1_ge hv1_cnt
      let d : ℤ := if a.2 then 1 else -1
      refine ⟨d + nk_tail, v', ?_, ?_, hv'_gt, ?_⟩
      · have hda : signedGen (P₀.gen k) a.2 = P₀.gen k ^ d := by
          cases ha : a.2 <;> simp [d, ha]
        rw [hv_eq, evalSignedWord_append, evalSignedWord_cons, hak, ← mul_assoc, hu'_eval,
          mul_assoc, ← evalSignedWord_append]
        change signedGen (P₀.gen k) a.2 * evalSignedWord P₀.gen v1 = _
        rw [hv1_eval, hda, ← mul_assoc, ← zpow_add]
      · have hd_abs : |(d : ℝ)| = 1 := by cases ha : a.2 <;> simp [d, ha]
        have htri : |((d + nk_tail : ℤ) : ℝ)| ≤ |(d : ℝ)| + |(nk_tail : ℝ)| := by
          push_cast; exact abs_add_le _ _
        have hsucc : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
        linarith
      · intro i hi
        have h1 := hv'_cnt i hi
        have hpow : B1 * (1 + (r : ℝ) * C / P₀.scale k) ^ t =
            B * (1 + (r : ℝ) * C / P₀.scale k) ^ (t + 1) := by
          dsimp only [B1]; rw [pow_succ']; ring
        rwa [hpow] at h1
  set t : ℕ := w.countP fun p ↦ p.1 == k
  obtain ⟨nk, w', hw_eval, hnk_le, hw'_gt, hw'_cnt⟩ :=
    haux t α hα w rfl hw_ge (fun i hi ↦ hw_cnt i (le_of_lt hi))
  have ht_le : (t : ℝ) ≤ α * P₀.scale k := hw_cnt k le_rfl
  refine ⟨nk, w', hw_eval, le_trans hnk_le ht_le, hw'_gt, fun i hi ↦ ?_⟩
  have h1 := hw'_cnt i hi
  have hexp_base : 1 + (r : ℝ) * C / P₀.scale k ≤ Real.exp ((r : ℝ) * C / P₀.scale k) := by
    linarith [Real.add_one_le_exp ((r : ℝ) * C / P₀.scale k)]
  have hbase_nn : 0 ≤ 1 + (r : ℝ) * C / P₀.scale k := by have := hscale k; positivity
  have hpow_le : (1 + (r : ℝ) * C / P₀.scale k) ^ t ≤
      Real.exp ((t : ℝ) * ((r : ℝ) * C / P₀.scale k)) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ hbase_nn hexp_base t
  have hexp_arg : (t : ℝ) * ((r : ℝ) * C / P₀.scale k) ≤ α * (r : ℝ) * C := by
    have hnn : 0 ≤ (r : ℝ) * C / P₀.scale k := by have := hscale k; positivity
    have hmul := mul_le_mul_of_nonneg_right ht_le hnn
    have hsimp : α * P₀.scale k * ((r : ℝ) * C / P₀.scale k) = α * (r : ℝ) * C := by
      have hk0 : P₀.scale k ≠ 0 := ne_of_gt (hscale k)
      field_simp [hk0]
    linarith
  have hexp_le : (1 + (r : ℝ) * C / P₀.scale k) ^ t ≤ Real.exp (α * (r : ℝ) * C) :=
    le_trans hpow_le (Real.exp_le_exp.mpr hexp_arg)
  have hmul_le : α * (1 + (r : ℝ) * C / P₀.scale k) ^ t * P₀.scale i ≤
      α * Real.exp (α * (r : ℝ) * C) * P₀.scale i := by
    have hi_nn : 0 ≤ P₀.scale i := le_of_lt (hscale i)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hα) hi_nn
  exact le_trans h1 hmul_le

/-- **Quantitative Hall Collecting**: in any rank-`r` nilprogression `P₀` with `1 ≤ P₀.scale i`
and `P₀.IsUpperTriangular C` (`0 ≤ C`), every element of `P₀.progression` is an ordered product
`evalOrderedBox P₀.gen n` with `|n i| ≤ hallCollectBound r C * P₀.scale i` for all `i`. -/
theorem Nilprogression.exists_evalOrderedBox_of_isUpperTriangular {G : Type*} [Group G] {r : ℕ}
    (P₀ : Nilprogression G r) {C : ℝ} (hC : 0 ≤ C)
    (hscale : ∀ i : Fin r, 0 < P₀.scale i) (hut : P₀.IsUpperTriangular C)
    {x : G} (hx : x ∈ P₀.progression) :
    ∃ n : Fin r → ℤ,
      evalOrderedBox P₀.gen n = x ∧
      ∀ i : Fin r, |(n i : ℝ)| ≤ hallCollectBound r C * P₀.scale i := by
  obtain ⟨w0, hw0_cnt, hw0_eval⟩ := hx
  have hstep : ∀ (k : ℕ) (hkr : k ≤ r),
      ∃ (n : Fin r → ℤ) (wk : List (Fin r × Bool)),
        evalSignedWord P₀.gen w0 =
          (List.ofFn fun j : Fin k ↦ P₀.gen ⟨j.val, by omega⟩ ^ n ⟨j.val, by omega⟩).prod *
            evalSignedWord P₀.gen wk ∧
        (∀ i : Fin r, i.val < k → |(n i : ℝ)| ≤ hallCollectStep r C i.val * P₀.scale i) ∧
        (∀ p ∈ wk, k ≤ p.1.val) ∧
        (∀ i : Fin r, k ≤ i.val →
          ((wk.countP fun p ↦ p.1 == i) : ℝ) ≤ hallCollectStep r C k * P₀.scale i) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0, w0, by simp, fun i hi ↦ by omega, fun p _ ↦ Nat.zero_le _, fun i _ ↦ ?_⟩
      simp only [hallCollectStep, one_mul]
      have hle : ((w0.countP fun p ↦ p.1 == i : ℕ) : ℝ) ≤ (⌊P₀.scale i⌋ : ℝ) := by
        exact_mod_cast hw0_cnt i
      exact le_trans hle (Int.floor_le (P₀.scale i))
    | succ k ih =>
      intro hkr
      obtain ⟨n, wk, hwk_eval, hn_bd, hwk_ge, hwk_cnt⟩ := ih (Nat.le_of_succ_le hkr)
      let kf : Fin r := ⟨k, hkr⟩
      have hα_nn : 0 ≤ hallCollectStep r C k := le_trans zero_le_one (one_le_hallCollectStep r hC k)
      obtain ⟨nk, wk', hcol_eval, hnk_bd, hwk'_gt, hwk'_cnt⟩ :=
        collect_one_letter P₀ hC hscale hut kf hα_nn wk hwk_ge hwk_cnt
      let n' : Fin r → ℤ := Function.update n kf nk
      refine ⟨n', wk', ?_, ?_, fun p hp ↦ hwk'_gt p hp, fun i hi ↦ ?_⟩
      · have hprod_succ :
            (List.ofFn fun j : Fin (k + 1) ↦
                P₀.gen ⟨j.val, by omega⟩ ^ n' ⟨j.val, by omega⟩).prod =
              (List.ofFn fun j : Fin k ↦
                P₀.gen ⟨j.val, by omega⟩ ^ n ⟨j.val, by omega⟩).prod * P₀.gen kf ^ nk := by
          rw [List.ofFn_succ', List.prod_concat]
          congr 1
          · apply congrArg List.prod; apply congrArg List.ofFn; funext j
            have hne : (⟨j.val, by omega⟩ : Fin r) ≠ kf := by
              intro heq; have := congrArg Fin.val heq; simp only [kf] at this; omega
            simp [n', Function.update_of_ne hne]
          · have hlast : (⟨k, hkr⟩ : Fin r) = kf := rfl
            simp [n', hlast]
        rw [hwk_eval, hcol_eval, ← mul_assoc, hprod_succ]
      · intro i hi
        by_cases hik : i = kf
        · subst hik
          simpa [n', kf] using hnk_bd
        · have hi_lt : i.val < k := by
            have hne : i.val ≠ k := fun h ↦ hik (Fin.ext h)
            omega
          simpa [n', Function.update_of_ne hik] using hn_bd i hi_lt
      · simpa only [hallCollectStep] using hwk'_cnt i (Nat.lt_of_succ_le hi)
  obtain ⟨n, wr, hwr_eval, hn_bd, hwr_ge, -⟩ := hstep r le_rfl
  have hwr_nil : wr = [] := by
    cases wr with
    | nil => rfl
    | cons hd tl =>
      have := hwr_ge hd (List.mem_cons_self ..)
      omega
  refine ⟨n, ?_, fun i ↦ ?_⟩
  · rw [← hw0_eval, hwr_eval, hwr_nil, evalSignedWord_nil, mul_one, evalOrderedBox_def]
  · exact le_trans (hn_bd i i.isLt)
      (mul_le_mul_of_nonneg_right
        (hallCollectStep_mono r hC (le_of_lt i.isLt)) (le_of_lt (hscale i)))

private lemma ncard_int_abs_le (M : ℝ) (hM : 0 ≤ M) :
    ({z : ℤ | |(z : ℝ)| ≤ M}.ncard : ℝ) ≤ 2 * M + 1 := by
  let k : ℕ := ⌊M⌋₊
  have hsub : {z : ℤ | |(z : ℝ)| ≤ M} ⊆ (Finset.Icc (-(k : ℤ)) (k : ℤ) : Set ℤ) := by
    intro z hz
    simp only [Set.mem_ofPred_eq, abs_le] at hz
    simp only [Finset.coe_Icc, Set.mem_Icc]
    have hk_le : ∀ m : ℕ, (m : ℝ) ≤ M → m ≤ k := fun m hm ↦ Nat.le_floor hm
    have hz_nat : z.natAbs ≤ k := by
      refine hk_le z.natAbs ?_
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact abs_le.mpr hz
    omega
  have hfin : (Finset.Icc (-(k : ℤ)) (k : ℤ) : Set ℤ).Finite := Finset.finite_toSet _
  have hncard : {z : ℤ | |(z : ℝ)| ≤ M}.ncard ≤ (Finset.Icc (-(k : ℤ)) (k : ℤ)).card := by
    have h1 := Set.ncard_le_ncard hsub hfin
    rwa [Set.ncard_coe_finset] at h1
  have hcard : (Finset.Icc (-(k : ℤ)) (k : ℤ)).card = 2 * k + 1 := by
    rw [Int.card_Icc]
    omega
  have hk_real : (k : ℝ) ≤ M := Nat.floor_le hM
  have hreal : ({z : ℤ | |(z : ℝ)| ≤ M}.ncard : ℝ) ≤ 2 * (k : ℝ) + 1 := by
    exact_mod_cast hcard ▸ hncard
  linarith

/-- **Hall Volume Bound**: for any rank-`r` upper-triangular nilprogression `P₀` with scales
`1 ≤ P₀.scale i` and constant `C ≥ 1`, `|P₀.progression|` is bounded by
`hallVolumeConst r C * ∏ i, (2 * ⌊P₀.scale i⌋ + 1)`. -/
theorem Nilprogression.ncard_progression_le_of_isUpperTriangular {G : Type*} [Group G] {r : ℕ}
    (P₀ : Nilprogression G r) {C : ℝ} (hC : 1 ≤ C)
    (hscale : ∀ i : Fin r, 1 ≤ P₀.scale i) (hut : P₀.IsUpperTriangular C) :
    (P₀.progression.ncard : ℝ) ≤
      hallVolumeConst r C * ∏ i : Fin r, (2 * (⌊P₀.scale i⌋ : ℝ) + 1) := by
  let B : ℝ := hallCollectBound r C
  have hB : 1 ≤ B := one_le_hallCollectBound r (le_trans zero_le_one hC)
  let box : Set (Fin r → ℤ) := Set.univ.pi fun i : Fin r ↦ {z : ℤ | |(z : ℝ)| ≤ B * P₀.scale i}
  have hbox_fin : box.Finite := by
    refine Set.Finite.pi fun i ↦ ?_
    let k : ℕ := ⌊B * P₀.scale i⌋₊
    refine (Finset.finite_toSet (Finset.Icc (-(k : ℤ)) (k : ℤ))).subset fun z hz ↦ ?_
    simp only [Set.mem_ofPred_eq] at hz
    simp only [Finset.coe_Icc, Set.mem_Icc]
    have hz_nat : z.natAbs ≤ k := Nat.le_floor (by rwa [Nat.cast_natAbs, Int.cast_abs])
    omega
  have hsub : P₀.progression ⊆ evalOrderedBox P₀.gen '' box := by
    intro x hx
    obtain ⟨n, hn_eval, hn_bd⟩ := P₀.exists_evalOrderedBox_of_isUpperTriangular
      (le_trans zero_le_one hC) (fun i ↦ lt_of_lt_of_le zero_lt_one (hscale i)) hut hx
    exact ⟨n, fun i _ ↦ hn_bd i, hn_eval⟩
  have hnc1 : P₀.progression.ncard ≤ box.ncard :=
    le_trans (Set.ncard_le_ncard hsub (hbox_fin.image _)) (Set.ncard_image_le hbox_fin)
  have hbox_card : (box.ncard : ℝ) =
      ∏ i : Fin r, ({z : ℤ | |(z : ℝ)| ≤ B * P₀.scale i}.ncard : ℝ) := by
    have hfin_i : ∀ i : Fin r, ({z : ℤ | |(z : ℝ)| ≤ B * P₀.scale i}).Finite := fun i ↦ by
      let k : ℕ := ⌊B * P₀.scale i⌋₊
      refine (Finset.finite_toSet (Finset.Icc (-(k : ℤ)) (k : ℤ))).subset fun z hz ↦ ?_
      simp only [Set.mem_ofPred_eq] at hz
      simp only [Finset.coe_Icc, Set.mem_Icc]
      have hz_nat : z.natAbs ≤ k := Nat.le_floor (by rwa [Nat.cast_natAbs, Int.cast_abs])
      omega
    classical
    have hbox_eq :
        box = ((Fintype.piFinset fun i : Fin r ↦ (hfin_i i).toFinset) : Set (Fin r → ℤ)) := by
      ext n; simp [box]
    rw [hbox_eq, Set.ncard_coe_finset, Fintype.card_piFinset]
    push_cast
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hfactor : ∀ i : Fin r,
      ({z : ℤ | |(z : ℝ)| ≤ B * P₀.scale i}.ncard : ℝ) ≤
        (2 * B + 1) * (2 * (⌊P₀.scale i⌋ : ℝ) + 1) := fun i ↦ by
    have hsi : 1 ≤ P₀.scale i := hscale i
    have h1 := ncard_int_abs_le (B * P₀.scale i) (by positivity)
    have hfl_ge : (1 : ℝ) ≤ (⌊P₀.scale i⌋ : ℝ) := by
      exact_mod_cast Int.le_floor.mpr (by exact_mod_cast hsi)
    have hfl_lt : P₀.scale i < (⌊P₀.scale i⌋ : ℝ) + 1 := Int.lt_floor_add_one (P₀.scale i)
    have hle2 : P₀.scale i ≤ 2 * (⌊P₀.scale i⌋ : ℝ) := by linarith
    have hle3 : 2 * B * P₀.scale i + 1 ≤ (2 * B + 1) * (2 * (⌊P₀.scale i⌋ : ℝ) + 1) := by
      nlinarith
    linarith
  have hprod_le : (box.ncard : ℝ) ≤
      (2 * B + 1) ^ r * ∏ i : Fin r, (2 * (⌊P₀.scale i⌋ : ℝ) + 1) := by
    rw [hbox_card]
    calc ∏ i : Fin r, ({z : ℤ | |(z : ℝ)| ≤ B * P₀.scale i}.ncard : ℝ)
        ≤ ∏ i : Fin r, ((2 * B + 1) * (2 * (⌊P₀.scale i⌋ : ℝ) + 1)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun i _ ↦ hfactor i)
      _ = (∏ _i : Fin r, (2 * B + 1)) * ∏ i : Fin r, (2 * (⌊P₀.scale i⌋ : ℝ) + 1) :=
          Finset.prod_mul_distrib
      _ = (2 * B + 1) ^ r * ∏ i : Fin r, (2 * (⌊P₀.scale i⌋ : ℝ) + 1) := by
          simp
  have hprod_nn : 0 ≤ ∏ i : Fin r, (2 * (⌊P₀.scale i⌋ : ℝ) + 1) := by
    refine Finset.prod_nonneg fun i _ ↦ ?_
    have hfl : (0 : ℝ) ≤ (⌊P₀.scale i⌋ : ℝ) := by
      exact_mod_cast Int.floor_nonneg.mpr (le_trans zero_le_one (hscale i))
    linarith
  have hconst : (2 * B + 1) ^ r ≤ hallVolumeConst r C := le_max_right _ _
  calc (P₀.progression.ncard : ℝ)
      ≤ (box.ncard : ℝ) := by exact_mod_cast hnc1
    _ ≤ (2 * B + 1) ^ r * ∏ i : Fin r, (2 * (⌊P₀.scale i⌋ : ℝ) + 1) := hprod_le
    _ ≤ hallVolumeConst r C * ∏ i : Fin r, (2 * (⌊P₀.scale i⌋ : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hconst hprod_nn

theorem Nilprogression.isUpperTriangular_mono {G : Type*} [Group G] {r : ℕ}
    (P₀ : Nilprogression G r) {C₁ C₂ : ℝ} (hC₁₂ : C₁ ≤ C₂)
    (hscale : ∀ i : Fin r, 0 < P₀.scale i) (hut : P₀.IsUpperTriangular C₁) :
    P₀.IsUpperTriangular C₂ := by
  intro i j hij b₁ b₂
  obtain ⟨w, hw_cnt, hw_eval⟩ := hut i j hij b₁ b₂
  refine ⟨w, fun k ↦ ?_, hw_eval⟩
  refine le_trans (hw_cnt k) (Int.floor_mono ?_)
  simp only [tailScale_apply]
  have hden : 0 < P₀.scale i * P₀.scale j := mul_pos (hscale i) (hscale j)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁₂ (le_of_lt (hscale _)))
    (le_of_lt hden)

theorem orderedBox_anti {r : ℕ} {N : Fin r → ℝ} {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂)
    (hN : ∀ i : Fin r, 0 ≤ N i) :
    orderedBox r N C₂ ⊆ orderedBox r N C₁ := by
  intro n hn i
  have hdiv : N i / C₂ ≤ N i / C₁ := div_le_div_of_nonneg_left (hN i) hC₁ hC₁₂
  exact ⟨by linarith [(hn i).1], le_trans (hn i).2 hdiv⟩

/-- Full normal-form upgrade: step-`s` nilpotency, `C₀`-upper-triangularity, and injectivity of
`evalOrderedBox` on `orderedBox r P₀.scale C₀` automatically imply `P₀.IsInNormalForm s C` for
`C = hallVolumeConst r C₀`. -/
theorem Nilprogression.isInNormalForm_of_upperTriangular_injOn {G : Type*} [Group G] {r s : ℕ}
    (P₀ : Nilprogression G r) {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (hstep : P₀.IsStepNilprogression s) (hut : P₀.IsUpperTriangular C₀)
    (hinj : Set.InjOn (evalOrderedBox P₀.gen) (orderedBox r P₀.scale C₀)) :
    P₀.IsInNormalForm s (hallVolumeConst r C₀) := by
  have hscale_pos : ∀ i : Fin r, 0 < P₀.scale i := fun i ↦
    lt_of_lt_of_le zero_lt_one (hstep.1 i)
  have hle : C₀ ≤ hallVolumeConst r C₀ := le_hallVolumeConst r C₀
  refine ⟨one_le_hallVolumeConst r hC₀, hstep,
    P₀.isUpperTriangular_mono hle hscale_pos hut,
    hinj.mono (orderedBox_anti (lt_of_lt_of_le zero_lt_one hC₀) hle
      (fun i ↦ le_of_lt (hscale_pos i))),
    P₀.ncard_progression_le_of_isUpperTriangular hC₀ hstep.1 hut⟩

end HallCollecting

end Group

end
