/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomWalk.ActivatedRandomWalk.FreezingDynamics

/-!
# Walk-Coupling Second-Moment Bound for the Deterministic Freezing Dynamics on `ℤ^d`

Exact finite-combinatorial bijection between the stack-driven one-hole-per-site freezing dynamics
of `FreezingDynamics` and independent simple random walks on `ℤ^d`, yielding the uniform finite
second-moment upper bound `𝔼[s_t(0)^2] ≤ K + K^2` under any initial configuration `η₀ ≤ K` and
uniform nearest-neighbor instruction stacks on a box of radius `2 * t` and stack depth
`M ≥ |B_t| * K * t`. All proofs are purely finite-combinatorial under standard Lean axioms.

## References

* Lionel Levine, Vittoria Silvestri, *Universality Conjectures for Activated Random Walk*,
  arXiv:2306.01698 (2023) (source licensed under CC BY 4.0).
-/

public section

open ProbabilityTheory TauCeti.Probability PaperLib.ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Finite-Box Extension of Direction Stacks -/

/-- Extend a finite direction stack `D` on `latticeBox d (2 * t) × Fin M` to all of
`(Fin d → ℤ) × ℕ` by a fixed default signed basis direction outside the box or beyond depth `M`. -/
def extendBoxDir (d : ℕ) [NeZero d] (t M : ℕ)
    (D : (↥(latticeBox d (2 * t)) × Fin M) → Fin d × Bool) :
    (Fin d → ℤ) → ℕ → Fin d × Bool :=
  fun x k ↦
    if hx : x ∈ latticeBox d (2 * t) then
      if hk : k < M then D (⟨x, hx⟩, ⟨k, hk⟩)
      else (⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩, true)
    else (⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩, true)

/-- Definitional expansion of `extendBoxDir`. -/
theorem extendBoxDir_def (d : ℕ) [NeZero d] (t M : ℕ)
    (D : (↥(latticeBox d (2 * t)) × Fin M) → Fin d × Bool) :
    extendBoxDir d t M D = fun x k ↦
      if hx : x ∈ latticeBox d (2 * t) then
        if hk : k < M then D (⟨x, hx⟩, ⟨k, hk⟩)
        else (⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩, true)
      else (⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩, true) := by rfl

/-- Evaluation of `extendBoxDir` inside `latticeBox d (2 * t)` and below stack depth `M`. -/
@[simp] theorem extendBoxDir_apply_of_mem (d : ℕ) [NeZero d] (t M : ℕ)
    (D : (↥(latticeBox d (2 * t)) × Fin M) → Fin d × Bool)
    {x : Fin d → ℤ} (hx : x ∈ latticeBox d (2 * t)) {k : ℕ} (hk : k < M) :
    extendBoxDir d t M D x k = D (⟨x, hx⟩, ⟨k, hk⟩) := by
  simp [extendBoxDir_def, hx, hk]

/-! ### 2. Private Labeled Freezing Dynamics and Stack Agreement -/

section PrivateCoupling

private structure LState (d N : ℕ) where
  pos : Fin N → Fin d → ℤ
  frz : Fin N → Bool
  used : (Fin d → ℤ) → ℕ

section LabeledCore
variable {d N : ℕ}

private lemma LState.eq_of_fields {a b : LState d N}
    (hp : a.pos = b.pos) (hf : a.frz = b.frz) (hu : a.used = b.used) : a = b := by
  cases a; cases b; simp only at hp hf hu; subst hp; subst hf; subst hu; rfl

private def lSlot (st : LState d N) (i : Fin N) : ℕ :=
  st.used (st.pos i) +
    (Finset.univ.filter fun j : Fin N ↦ j < i ∧ st.frz j = false ∧ st.pos j = st.pos i).card

private def lInit (initPos : Fin N → Fin d → ℤ) : LState d N :=
  ⟨initPos, fun i ↦ decide (∀ j : Fin N, j < i → initPos j ≠ initPos i), fun _ ↦ 0⟩

private def lStep (stepAt : Fin N → (Fin d → ℤ) → ℕ → Fin d × Bool)
    (st : LState d N) : LState d N :=
  let pos' : Fin N → Fin d → ℤ := fun i ↦
    if st.frz i then st.pos i
    else st.pos i + latticeSignedBasis d (stepAt i (st.pos i) (lSlot st i))
  ⟨pos', fun i ↦ st.frz i || decide (
      (∀ j : Fin N, st.frz j = true → st.pos j ≠ pos' i) ∧
      (∀ j : Fin N, j < i → st.frz j = false → pos' j ≠ pos' i)),
    fun x ↦ st.used x +
      (Finset.univ.filter fun i : Fin N ↦ st.frz i = false ∧ st.pos i = x).card⟩

private def lRun (initPos : Fin N → Fin d → ℤ)
    (stepOf : ℕ → Fin N → (Fin d → ℤ) → ℕ → Fin d × Bool) : ℕ → LState d N
  | 0 => lInit initPos
  | s + 1 => lStep (stepOf s) (lRun initPos stepOf s)

private lemma lStep_pos_of_frz {stepAt : Fin N → (Fin d → ℤ) → ℕ → Fin d × Bool}
    {st : LState d N} {i : Fin N} (h : st.frz i = true) :
    (lStep stepAt st).pos i = st.pos i := by simp [lStep, h]

private lemma lStep_pos_of_act {stepAt : Fin N → (Fin d → ℤ) → ℕ → Fin d × Bool}
    {st : LState d N} {i : Fin N} (h : st.frz i = false) :
    (lStep stepAt st).pos i =
      st.pos i + latticeSignedBasis d (stepAt i (st.pos i) (lSlot st i)) := by simp [lStep, h]

private lemma lStep_frz_of_frz {stepAt : Fin N → (Fin d → ℤ) → ℕ → Fin d × Bool}
    {st : LState d N} {i : Fin N} (h : st.frz i = true) :
    (lStep stepAt st).frz i = true := by simp [lStep, h]

private lemma lStep_frz_of_act {stepAt : Fin N → (Fin d → ℤ) → ℕ → Fin d × Bool}
    {st : LState d N} {i : Fin N} (h : st.frz i = false) :
    (lStep stepAt st).frz i = decide (
      (∀ j : Fin N, st.frz j = true → st.pos j ≠ (lStep stepAt st).pos i) ∧
      (∀ j : Fin N, j < i → st.frz j = false →
        (lStep stepAt st).pos j ≠ (lStep stepAt st).pos i)) := by simp [lStep, h]

private lemma lStep_congr {st : LState d N}
    {step₁ step₂ : Fin N → (Fin d → ℤ) → ℕ → Fin d × Bool}
    (h : ∀ i : Fin N, st.frz i = false →
      step₁ i (st.pos i) (lSlot st i) = step₂ i (st.pos i) (lSlot st i)) :
    lStep step₁ st = lStep step₂ st := by
  have hpos : ∀ i, (lStep step₁ st).pos i = (lStep step₂ st).pos i := fun i ↦ by
    cases hf : st.frz i
    · rw [lStep_pos_of_act hf, lStep_pos_of_act hf, h i hf]
    · rw [lStep_pos_of_frz hf, lStep_pos_of_frz hf]
  refine LState.eq_of_fields (funext hpos) (funext fun i ↦ ?_) rfl
  cases hf : st.frz i
  · rw [lStep_frz_of_act hf, lStep_frz_of_act hf]; simp only [hpos]
  · rw [lStep_frz_of_frz hf, lStep_frz_of_frz hf]

private lemma rank_lt_card (S : Finset (Fin N)) {i : Fin N} (hi : i ∈ S) :
    (S.filter (· < i)).card < S.card :=
  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h ↦ by
    rw [← h] at hi; simp at hi⟩)

private lemma rank_strictMonoOn (S : Finset (Fin N)) :
    StrictMonoOn (fun i ↦ (S.filter (· < i)).card) (S : Set (Fin N)) := fun a ha b _ hab ↦
  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun _ hx ↦ by
    simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans hab⟩, fun h ↦ by
    have hmem : a ∈ S.filter (· < b) := Finset.mem_filter.mpr ⟨ha, hab⟩
    rw [← h] at hmem; simp at hmem⟩)

private lemma card_filter_rank_eq (S : Finset (Fin N)) (P : ℕ → Prop) [DecidablePred P] :
    (S.filter fun i ↦ P (S.filter (· < i)).card).card =
      ((Finset.range S.card).filter P).card := by
  have himg : S.image (fun i ↦ (S.filter (· < i)).card) = Finset.range S.card :=
    Finset.eq_of_subset_of_card_le
      (fun _ hk ↦ by rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
                     exact Finset.mem_range.mpr (rank_lt_card S hi))
      (by rw [Finset.card_image_of_injOn (rank_strictMonoOn S).injOn, Finset.card_range])
  rw [← himg, Finset.filter_image,
    Finset.card_image_of_injOn ((rank_strictMonoOn S).injOn.mono (Finset.filter_subset _ _))]

private lemma exists_min_mem_iff (S : Finset (Fin N)) :
    (∃ i ∈ S, ∀ j ∈ S, ¬ j < i) ↔ 0 < S.card := by
  rw [Finset.card_pos]
  exact ⟨fun ⟨i, hi, _⟩ ↦ ⟨i, hi⟩,
    fun h ↦ ⟨S.min' h, Finset.min'_mem S h, fun j hj ↦ not_lt.mpr (Finset.min'_le S j hj)⟩⟩

private lemma card_filter_exists_lt (S : Finset (Fin N)) :
    (S.filter fun i ↦ ∃ j ∈ S, j < i).card = S.card - 1 := by
  by_cases hne : S.Nonempty
  · set i₀ := S.min' hne; have hi₀ : i₀ ∈ S := Finset.min'_mem S hne
    have hEq : (S.filter fun i ↦ ∃ j ∈ S, j < i) = S.erase i₀ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨hi, j, hj, hji⟩ ↦ ⟨fun h ↦ by
          subst h; exact not_lt.mpr (Finset.min'_le S j hj) hji, hi⟩,
        fun ⟨hne₀, hi⟩ ↦ ⟨hi, i₀, hi₀, lt_of_le_of_ne (Finset.min'_le S i hi) (Ne.symm hne₀)⟩⟩
    rw [hEq, Finset.card_erase_of_mem hi₀]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne; simp

private lemma lSlot_eq_used_add_rank (st : LState d N) {i : Fin N} {y : Fin d → ℤ}
    (hy : st.pos i = y) :
    lSlot st i = st.used y +
      ((Finset.univ.filter fun j : Fin N ↦ st.frz j = false ∧ st.pos j = y).filter
        (· < i)).card := by
  unfold lSlot; rw [hy]; congr 2; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

private lemma lRun_used_mono (initPos : Fin N → Fin d → ℤ)
    (stepOf : ℕ → Fin N → (Fin d → ℤ) → ℕ → Fin d × Bool) (x : Fin d → ℤ) :
    Monotone (fun s ↦ (lRun initPos stepOf s).used x) :=
  monotone_nat_of_le_succ fun _ ↦ Nat.le_add_right _ _

private lemma lRun_siteInfNorm_pos_le {t : ℕ} {initPos : Fin N → Fin d → ℤ}
    (hinit : ∀ i, initPos i ∈ latticeBox d t)
    (stepOf : ℕ → Fin N → (Fin d → ℤ) → ℕ → Fin d × Bool) :
    ∀ s i, siteInfNorm ((lRun initPos stepOf s).pos i) ≤ t + s
  | 0, i => by simpa [lRun, lInit] using (mem_latticeBox_iff.mp (hinit i))
  | s + 1, i => by
    have ih := lRun_siteInfNorm_pos_le hinit stepOf s i
    cases hf : (lRun initPos stepOf s).frz i
    · rw [lRun, lStep_pos_of_act hf]
      exact (siteInfNorm_add_latticeSignedBasis_le _ _).trans (by omega)
    · rw [lRun, lStep_pos_of_frz hf]; omega

private lemma lRun_pos_mem_box {t : ℕ} {initPos : Fin N → Fin d → ℤ}
    (hinit : ∀ i, initPos i ∈ latticeBox d t)
    (stepOf : ℕ → Fin N → (Fin d → ℤ) → ℕ → Fin d × Bool) {s : ℕ} (hs : s ≤ t) (i : Fin N) :
    (lRun initPos stepOf s).pos i ∈ latticeBox d (2 * t) :=
  mem_latticeBox_iff.mpr ((lRun_siteInfNorm_pos_le hinit stepOf s i).trans (by omega))

private lemma sum_lRun_used_le (initPos : Fin N → Fin d → ℤ)
    (stepOf : ℕ → Fin N → (Fin d → ℤ) → ℕ → Fin d × Bool) (B : Finset (Fin d → ℤ)) :
    ∀ s, ∑ x ∈ B, (lRun initPos stepOf s).used x ≤ N * s
  | 0 => by simp [lRun, lInit]
  | s + 1 => by
    have ih := sum_lRun_used_le initPos stepOf B s; set st := lRun initPos stepOf s
    change ∑ x ∈ B, (st.used x +
      (Finset.univ.filter fun i : Fin N ↦ st.frz i = false ∧ st.pos i = x).card) ≤ N * (s + 1)
    rw [Finset.sum_add_distrib]
    have hfib : ∑ x ∈ B, (Finset.univ.filter fun i : Fin N ↦
        st.frz i = false ∧ st.pos i = x).card ≤ N := by
      let S := Finset.univ.filter fun i : Fin N ↦ st.frz i = false ∧ st.pos i ∈ B
      calc _ = ∑ x ∈ B, (S.filter fun i ↦ st.pos i = x).card := Finset.sum_congr rfl fun x hx ↦ by
            congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2 ▸ hx⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
        _ = S.card :=
            (Finset.card_eq_sum_card_fiberwise fun _ hi ↦ (Finset.mem_filter.mp hi).2.2).symm
        _ ≤ N := (Finset.card_filter_le _ _).trans (by simp)
    have hmul : N * (s + 1) = N * s + N := by ring
    omega

private lemma lSlot_lt_used_succ (initPos : Fin N → Fin d → ℤ)
    (stepOf : ℕ → Fin N → (Fin d → ℤ) → ℕ → Fin d × Bool) (s : ℕ) {i : Fin N}
    (hact : (lRun initPos stepOf s).frz i = false) :
    lSlot (lRun initPos stepOf s) i <
      (lRun initPos stepOf (s + 1)).used ((lRun initPos stepOf s).pos i) := by
  set st := lRun initPos stepOf s; rw [lSlot_eq_used_add_rank st rfl]
  exact Nat.add_lt_add_left
    (rank_lt_card _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hact, rfl⟩)) _

private lemma lSlot_lt_M {t M : ℕ} {initPos : Fin N → Fin d → ℤ}
    (hinit : ∀ i, initPos i ∈ latticeBox d t) (hNM : N * t ≤ M)
    (stepOf : ℕ → Fin N → (Fin d → ℤ) → ℕ → Fin d × Bool)
    {s : ℕ} (hs : s < t) {i : Fin N} (hact : (lRun initPos stepOf s).frz i = false) :
    lSlot (lRun initPos stepOf s) i < M := by
  have hlt := lSlot_lt_used_succ initPos stepOf s hact
  have hle1 : (lRun initPos stepOf (s + 1)).used ((lRun initPos stepOf s).pos i) ≤
      ∑ x ∈ latticeBox d (2 * t), (lRun initPos stepOf (s + 1)).used x :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (lRun_pos_mem_box hinit stepOf hs.le i)
  have hle2 := sum_lRun_used_le initPos stepOf (latticeBox d (2 * t)) (s + 1)
  have hle3 : N * (s + 1) ≤ N * t := Nat.mul_le_mul_left N hs
  omega

private lemma lRun_slot_inj (initPos : Fin N → Fin d → ℤ)
    (stepOf : ℕ → Fin N → (Fin d → ℤ) → ℕ → Fin d × Bool)
    {s₁ s₂ : ℕ} {i₁ i₂ : Fin N}
    (hact₁ : (lRun initPos stepOf s₁).frz i₁ = false)
    (hact₂ : (lRun initPos stepOf s₂).frz i₂ = false)
    (hpos : (lRun initPos stepOf s₁).pos i₁ = (lRun initPos stepOf s₂).pos i₂)
    (hslot : lSlot (lRun initPos stepOf s₁) i₁ = lSlot (lRun initPos stepOf s₂) i₂) :
    i₁ = i₂ ∧ s₁ = s₂ := by
  have hno_lt : ∀ a b j₁ j₂, a < b → (lRun initPos stepOf a).frz j₁ = false →
      (lRun initPos stepOf a).pos j₁ = (lRun initPos stepOf b).pos j₂ →
      lSlot (lRun initPos stepOf a) j₁ < lSlot (lRun initPos stepOf b) j₂ :=
    fun a b j₁ j₂ hlt ha hp ↦ by
      have h1 := lSlot_lt_used_succ initPos stepOf a ha
      have h2 : (lRun initPos stepOf (a + 1)).used ((lRun initPos stepOf a).pos j₁) ≤
          (lRun initPos stepOf b).used ((lRun initPos stepOf a).pos j₁) :=
        lRun_used_mono initPos stepOf _ hlt
      have h3 : (lRun initPos stepOf b).used ((lRun initPos stepOf b).pos j₂) ≤
          lSlot (lRun initPos stepOf b) j₂ := Nat.le_add_right _ _
      rw [hp] at h1 h2; omega
  have hseq : s₁ = s₂ := le_antisymm
    (not_lt.mp fun hlt ↦ (hno_lt s₂ s₁ i₂ i₁ hlt hact₂ hpos.symm).ne hslot.symm)
    (not_lt.mp fun hlt ↦ (hno_lt s₁ s₂ i₁ i₂ hlt hact₁ hpos).ne hslot)
  subst hseq; refine ⟨?_, rfl⟩
  set st := lRun initPos stepOf s₁; set y := st.pos i₁
  set U := Finset.univ.filter fun j : Fin N ↦ st.frz j = false ∧ st.pos j = y
  rw [lSlot_eq_used_add_rank st (y := y) rfl, lSlot_eq_used_add_rank st (y := y) hpos.symm] at hslot
  exact (rank_strictMonoOn U).injOn
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hact₁, rfl⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i₂, hact₂, hpos.symm⟩) (Nat.add_left_cancel hslot)

private lemma lRun_agrees_with_freezingState {η : (Fin d → ℤ) → ℕ}
    {initPos : Fin N → Fin d → ℤ}
    (hη : ∀ x, (Finset.univ.filter fun i : Fin N ↦ initPos i = x).card = η x)
    (dir : (Fin d → ℤ) → ℕ → Fin d × Bool) :
    ∀ s x,
      (lRun initPos (fun _ _ ↦ dir) s).used x = freezingUsed d η dir s x ∧
      ((∃ i : Fin N, (lRun initPos (fun _ _ ↦ dir) s).frz i = true ∧
          (lRun initPos (fun _ _ ↦ dir) s).pos i = x) ↔
        freezingFrozen d η dir s x = true) ∧
      (Finset.univ.filter fun i : Fin N ↦
        (lRun initPos (fun _ _ ↦ dir) s).frz i = false ∧
          (lRun initPos (fun _ _ ↦ dir) s).pos i = x).card =
        freezingUnsettled d η dir s x
  | 0, x => by
    set S := Finset.univ.filter fun i : Fin N ↦ initPos i = x
    refine ⟨(freezingUsed_zero d η dir x).symm, ?_, ?_⟩
    · rw [freezingFrozen_zero, decide_eq_true_eq, ← hη x, ← exists_min_mem_iff S]
      refine exists_congr fun i ↦ ?_
      simp only [lRun, lInit, decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ, true_and, S]
      exact ⟨fun ⟨h, hix⟩ ↦ ⟨hix, fun j hjx hji ↦ h j hji (hjx.trans hix.symm)⟩,
        fun ⟨hix, h⟩ ↦ ⟨fun j hji heq ↦ h j (heq.trans hix) hji, hix⟩⟩
    · rw [freezingUnsettled_zero, ← hη x, ← card_filter_exists_lt S]
      congr 1; ext i; simp only [lRun, lInit, decide_eq_false_iff_not, not_forall,
        Finset.mem_filter, Finset.mem_univ, true_and, S]
      exact ⟨fun ⟨⟨j, hji, hj⟩, hix⟩ ↦ ⟨hix, j, (not_not.mp hj).trans hix, hji⟩,
        fun ⟨hix, j, hjx, hji⟩ ↦ ⟨⟨j, hji, not_not.mpr (hjx.trans hix.symm)⟩, hix⟩⟩
  | s + 1, x => by
    have ih := lRun_agrees_with_freezingState hη dir s
    let st := lRun initPos (fun _ _ ↦ dir) s; let st' := lStep (fun _ ↦ dir) st
    change st'.used x = freezingUsed d η dir (s + 1) x ∧
      ((∃ i : Fin N, st'.frz i = true ∧ st'.pos i = x) ↔
        freezingFrozen d η dir (s + 1) x = true) ∧
      (Finset.univ.filter fun i : Fin N ↦ st'.frz i = false ∧ st'.pos i = x).card =
        freezingUnsettled d η dir (s + 1) x
    set Arr := Finset.univ.filter fun i : Fin N ↦ st.frz i = false ∧ st'.pos i = x
    have hArr : Arr.card =
        freezingInCount d dir (freezingUsed d η dir s) (freezingUnsettled d η dir s) x := by
      have hpart := Finset.card_eq_sum_card_fiberwise (s := Arr) (t := latticeNeighbors d x)
        (f := st.pos) fun i hi ↦ by
          rcases (Finset.mem_filter.mp hi).2 with ⟨hact, hpos'⟩
          dsimp only [st'] at hpos'; rw [lStep_pos_of_act hact] at hpos'
          exact latticeNeighbors_symm.mpr
            (hpos' ▸ add_latticeSignedBasis_mem_latticeNeighbors (st.pos i) _)
      rw [hpart, freezingInCount_def]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      set U := Finset.univ.filter fun i : Fin N ↦ st.frz i = false ∧ st.pos i = y
      have hEq : (Arr.filter fun i ↦ st.pos i = y) =
          U.filter (fun i ↦ y + latticeSignedBasis d
            (dir y (st.used y + (U.filter (· < i)).card)) = x) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Arr, U]
        constructor
        · rintro ⟨⟨hact, hpos'⟩, hy⟩; dsimp only [st'] at hpos'
          rw [lStep_pos_of_act hact, lSlot_eq_used_add_rank st hy, hy] at hpos'
          exact ⟨⟨hact, hy⟩, hpos'⟩
        · rintro ⟨⟨hact, hy⟩, hstep⟩; refine ⟨⟨hact, ?_⟩, hy⟩
          dsimp only [st']; rw [lStep_pos_of_act hact, lSlot_eq_used_add_rank st hy, hy]
          exact hstep
      rw [hEq, card_filter_rank_eq U (fun k ↦ y + latticeSignedBasis d (dir y (st.used y + k)) = x),
        freezingEdgeFlow_def, (ih y).1, (ih y).2.2]
    refine ⟨by change st.used x + _ = _; rw [freezingUsed_succ, (ih x).1, (ih x).2.2], ?_⟩
    rw [freezingFrozen_succ, freezingUnsettled_succ]
    by_cases hfrz : freezingFrozen d η dir s x = true
    · rcases (ih x).2.1.mpr hfrz with ⟨j₀, hj₀f, hj₀p⟩
      refine ⟨by rw [hfrz, Bool.true_or]; exact ⟨fun _ ↦ rfl, fun _ ↦
          ⟨j₀, lStep_frz_of_frz hj₀f, by dsimp only [st']; rw [lStep_pos_of_frz hj₀f, hj₀p]⟩⟩, ?_⟩
      simp only [hfrz, ↓reduceIte, ← hArr]
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Arr]
      cases hif : st.frz i
      · dsimp only [st']; rw [lStep_frz_of_act hif, decide_eq_false_iff_not]
        exact ⟨fun ⟨_, hip⟩ ↦ ⟨rfl, hip⟩,
          fun ⟨_, hip⟩ ↦ ⟨fun ⟨hall, _⟩ ↦ hall j₀ hj₀f (hj₀p.trans hip.symm), hip⟩⟩
      · dsimp only [st']; rw [lStep_frz_of_frz hif]
    · have hfrzF : freezingFrozen d η dir s x = false := Bool.eq_false_iff.mpr hfrz
      have hno : ∀ j : Fin N, st.frz j = true → st.pos j ≠ x := fun j hjf hjp ↦
        hfrz ((ih x).2.1.mp ⟨j, hjf, hjp⟩)
      constructor
      · rw [hfrzF, Bool.false_or, decide_eq_true_eq, ← hArr, ← exists_min_mem_iff Arr]
        refine exists_congr fun i ↦ ?_; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Arr]
        cases hif : st.frz i
        · dsimp only [st']; rw [lStep_frz_of_act hif, decide_eq_true_eq]
          exact ⟨fun ⟨⟨_, hall⟩, hip⟩ ↦ ⟨⟨rfl, hip⟩, fun j ⟨hjf, hjp⟩ hji ↦
              hall j hji hjf (hjp.trans hip.symm)⟩,
            fun ⟨⟨_, hip⟩, hall⟩ ↦ ⟨⟨fun j hjf ↦ hip ▸ hno j hjf,
              fun j hji hjf hjp ↦ hall j ⟨hjf, hjp.trans hip⟩ hji⟩, hip⟩⟩
        · simp only [Bool.true_eq_false, false_and, iff_false, not_and]
          intro _ hip; dsimp only [st'] at hip; rw [lStep_pos_of_frz hif] at hip
          exact hno i hif hip
      · simp only [hfrzF, Bool.false_eq_true, ↓reduceIte, ← hArr, ← card_filter_exists_lt Arr]
        congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Arr]
        cases hif : st.frz i
        · dsimp only [st']; rw [lStep_frz_of_act hif, decide_eq_false_iff_not]
          refine ⟨fun ⟨hnot, hip⟩ ↦ ⟨⟨rfl, hip⟩, ?_⟩, fun ⟨⟨_, hip⟩, j, ⟨hjf, hjp⟩, hji⟩ ↦
            ⟨fun ⟨_, hall⟩ ↦ hall j hji hjf (hjp.trans hip.symm), hip⟩⟩
          by_contra hall; push Not at hall
          exact hnot ⟨fun j hjf ↦ hip ▸ hno j hjf, fun j hji hjf hjp ↦
            not_lt.mpr (hall j ⟨hjf, hjp.trans hip⟩) hji⟩
        · dsimp only [st']; rw [lStep_frz_of_frz hif]; simp

end LabeledCore

/-! ### 3. Partial-Injection Swap Involution and Walk/Stack Equivalence -/

private def swapFst {α β γ : Type*} (f : α → Option β) (W : α → γ) (D : β → γ) : α → γ :=
  fun a ↦ match f a with | some b => D b | none => W a

private noncomputable def swapSnd {α β γ : Type*} (f : α → Option β) (W : α → γ) (D : β → γ) :
    β → γ := by
  classical
  exact fun b ↦ if h : ∃ a : α, f a = some b then W (Classical.choose h) else D b

private lemma swapFst_of_some {α β γ : Type*} {f : α → Option β} (W : α → γ) (D : β → γ)
    {a : α} {b : β} (h : f a = some b) : swapFst f W D a = D b := by simp [swapFst, h]

private lemma swapSnd_of_some {α β γ : Type*} {f : α → Option β}
    (hinj : ∀ a₁ a₂ b, f a₁ = some b → f a₂ = some b → a₁ = a₂)
    (W : α → γ) (D : β → γ) {a : α} {b : β} (h : f a = some b) :
    swapSnd f W D b = W a := by
  have hex : ∃ a' : α, f a' = some b := ⟨a, h⟩
  simp only [swapSnd, hex, ↓reduceDIte]; exact congrArg W (hinj _ _ _ (Classical.choose_spec hex) h)

private lemma swapPair_involutive {α β γ : Type*} {f : α → Option β}
    (hinj : ∀ a₁ a₂ b, f a₁ = some b → f a₂ = some b → a₁ = a₂) (W : α → γ) (D : β → γ) :
    (swapFst f (swapFst f W D) (swapSnd f W D), swapSnd f (swapFst f W D) (swapSnd f W D)) =
      (W, D) := by
  refine Prod.ext (funext fun a ↦ ?_) (funext fun b ↦ ?_)
  · dsimp only; cases h : f a with
    | none => simp [swapFst, h]
    | some b => rw [swapFst_of_some _ _ h, swapSnd_of_some hinj _ _ h]
  · dsimp only; by_cases hex : ∃ a : α, f a = some b
    · rcases hex with ⟨a, ha⟩; rw [swapSnd_of_some hinj _ _ ha, swapFst_of_some _ _ ha]
    · simp only [swapSnd, hex, ↓reduceDIte]

private abbrev WalkSpace (d N t : ℕ) := (Fin N × Fin t) → Fin d × Bool

private abbrev BoxSlot (d t M : ℕ) := ↥(latticeBox d (2 * t)) × Fin M

private abbrev StackSpace (d t M : ℕ) := BoxSlot d t M → Fin d × Bool

section CouplingMap
variable {d N t M : ℕ} {initPos : Fin N → Fin d → ℤ}

private def lPartialSlot (hinit : ∀ i, initPos i ∈ latticeBox d t) (hNM : N * t ≤ M)
    (stepOf : ℕ → Fin N → (Fin d → ℤ) → ℕ → Fin d × Bool) :
    (Fin N × Fin t) → Option (BoxSlot d t M) := fun p ↦
  if hact : (lRun initPos stepOf p.2.val).frz p.1 = false then
    some (⟨(lRun initPos stepOf p.2.val).pos p.1, lRun_pos_mem_box hinit stepOf p.2.isLt.le p.1⟩,
      ⟨lSlot (lRun initPos stepOf p.2.val) p.1, lSlot_lt_M hinit hNM stepOf p.2.isLt hact⟩)
  else none

private lemma lPartialSlot_inj (hinit : ∀ i, initPos i ∈ latticeBox d t) (hNM : N * t ≤ M)
    (stepOf : ℕ → Fin N → (Fin d → ℤ) → ℕ → Fin d × Bool) :
    ∀ p₁ p₂ b, lPartialSlot hinit hNM stepOf p₁ = some b →
      lPartialSlot hinit hNM stepOf p₂ = some b → p₁ = p₂ := by
  intro ⟨i₁, s₁⟩ ⟨i₂, s₂⟩ b h1 h2
  unfold lPartialSlot at h1 h2; split_ifs at h1 with hact₁; split_ifs at h2 with hact₂
  have hEq := Option.some.inj (h1.trans h2.symm)
  rcases lRun_slot_inj initPos stepOf hact₁ hact₂
    (congrArg (fun u : BoxSlot d t M ↦ u.1.val) hEq)
    (congrArg (fun u : BoxSlot d t M ↦ u.2.val) hEq) with ⟨hi, hs⟩
  exact Prod.ext hi (Fin.ext hs)

private lemma lPartialSlot_eq_of_run_eq (hinit : ∀ i, initPos i ∈ latticeBox d t) (hNM : N * t ≤ M)
    {step₁ step₂ : ℕ → Fin N → (Fin d → ℤ) → ℕ → Fin d × Bool}
    (h : ∀ s ≤ t, lRun initPos step₁ s = lRun initPos step₂ s) :
    lPartialSlot hinit hNM step₁ = lPartialSlot hinit hNM step₂ := by
  funext ⟨i, s⟩; have hst := h s.val s.isLt.le; unfold lPartialSlot; simp only [hst]

private def wStepOf [NeZero d] (W : WalkSpace d N t) :
    ℕ → Fin N → (Fin d → ℤ) → ℕ → Fin d × Bool :=
  fun s i _ _ ↦ if hs : s < t then W (i, ⟨s, hs⟩)
    else (⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩, true)

private def dStepOf [NeZero d] (D : StackSpace d t M) :
    ℕ → Fin N → (Fin d → ℤ) → ℕ → Fin d × Bool :=
  fun _ _ x k ↦ extendBoxDir d t M D x k

private noncomputable def buildStack [NeZero d]
    (hinit : ∀ i, initPos i ∈ latticeBox d t) (hNM : N * t ≤ M) :
    WalkSpace d N t × StackSpace d t M → WalkSpace d N t × StackSpace d t M := fun p ↦
  let f := lPartialSlot hinit hNM (wStepOf p.1); (swapFst f p.1 p.2, swapSnd f p.1 p.2)

private noncomputable def extractWalks [NeZero d]
    (hinit : ∀ i, initPos i ∈ latticeBox d t) (hNM : N * t ≤ M) :
    WalkSpace d N t × StackSpace d t M → WalkSpace d N t × StackSpace d t M := fun p ↦
  let f := lPartialSlot hinit hNM (dStepOf p.2); (swapFst f p.1 p.2, swapSnd f p.1 p.2)

private lemma buildStack_run_eq [NeZero d] (hinit : ∀ i, initPos i ∈ latticeBox d t)
    (hNM : N * t ≤ M) (W : WalkSpace d N t) (D : StackSpace d t M) :
    ∀ s ≤ t, lRun initPos (dStepOf (buildStack hinit hNM (W, D)).2) s =
      lRun initPos (wStepOf W) s := by
  intro s hs; induction s with
  | zero => rfl
  | succ s ih =>
    have hst : s < t := hs; change lStep _ _ = lStep _ _; rw [ih hst.le]
    refine lStep_congr fun i hact ↦ ?_; set st := lRun initPos (wStepOf W) s
    have hmem := lRun_pos_mem_box hinit (wStepOf W) hst.le i
    have hlt := lSlot_lt_M hinit hNM (wStepOf W) hst hact
    dsimp only [dStepOf, wStepOf]; rw [extendBoxDir_apply_of_mem d t M _ hmem hlt]
    simp only [hst, ↓reduceDIte]
    exact swapSnd_of_some (lPartialSlot_inj hinit hNM (wStepOf W)) W D
      (by simp [lPartialSlot, st, hact])

private lemma extractWalks_run_eq [NeZero d] (hinit : ∀ i, initPos i ∈ latticeBox d t)
    (hNM : N * t ≤ M) (W : WalkSpace d N t) (D : StackSpace d t M) :
    ∀ s ≤ t, lRun initPos (wStepOf (extractWalks hinit hNM (W, D)).1) s =
      lRun initPos (dStepOf D) s := by
  intro s hs; induction s with
  | zero => rfl
  | succ s ih =>
    have hst : s < t := hs; change lStep _ _ = lStep _ _; rw [ih hst.le]
    refine lStep_congr fun i hact ↦ ?_; set st := lRun initPos (dStepOf D) s
    have hmem := lRun_pos_mem_box hinit (dStepOf D) hst.le i
    have hlt := lSlot_lt_M hinit hNM (dStepOf D) hst hact
    dsimp only [dStepOf, wStepOf]; rw [extendBoxDir_apply_of_mem d t M _ hmem hlt]
    simp only [hst, ↓reduceDIte]; exact swapFst_of_some W D (by simp [lPartialSlot, st, hact])

private noncomputable def couplingEquiv [NeZero d]
    (hinit : ∀ i, initPos i ∈ latticeBox d t) (hNM : N * t ≤ M) :
    (WalkSpace d N t × StackSpace d t M) ≃ (WalkSpace d N t × StackSpace d t M) where
  toFun := buildStack hinit hNM
  invFun := extractWalks hinit hNM
  left_inv := fun ⟨W, D⟩ ↦ by
    have hf := lPartialSlot_eq_of_run_eq hinit hNM (buildStack_run_eq hinit hNM W D)
    change (swapFst _ _ _, swapSnd _ _ _) = (W, D)
    rw [hf]; exact swapPair_involutive (lPartialSlot_inj hinit hNM (wStepOf W)) W D
  right_inv := fun ⟨W, D⟩ ↦ by
    have hf := lPartialSlot_eq_of_run_eq hinit hNM (extractWalks_run_eq hinit hNM W D)
    change (swapFst _ _ _, swapSnd _ _ _) = (W, D)
    rw [hf]; exact swapPair_involutive (lPartialSlot_inj hinit hNM (dStepOf D)) W D

end CouplingMap

/-! ### 4. Independent-Walk Domination and Exact Finite Second Moment -/

private def pathSum (d t : ℕ) (w : Fin t → Fin d × Bool) : Fin d → ℤ :=
  ∑ s : Fin t, latticeSignedBasis d (w s)

private noncomputable def hitProb (d t : ℕ) (x : Fin d → ℤ) : ℝ :=
  (∑ w : Fin t → Fin d × Bool, if x + pathSum d t w = 0 then (1 : ℝ) else 0) /
    (Fintype.card (Fin t → Fin d × Bool) : ℝ)

private lemma wRun_pos_eq_of_unfrozen {d N t : ℕ} [NeZero d] (initPos : Fin N → Fin d → ℤ)
    (W : WalkSpace d N t) (i : Fin N) :
    ∀ s (hs : s ≤ t), (lRun initPos (wStepOf W) s).frz i = false →
      (lRun initPos (wStepOf W) s).pos i =
        initPos i + ∑ r : Fin s, latticeSignedBasis d (W
            (i, ⟨r.val, lt_of_lt_of_le r.isLt hs⟩)) := by
  intro s hs; induction s with
  | zero => intro _; simp [lRun, lInit]
  | succ s ih =>
    intro hfrz'; have hst : s < t := hs
    have hfrz : (lRun initPos (wStepOf W) s).frz i = false := by
      cases hf : (lRun initPos (wStepOf W) s).frz i
      · rfl
      · rw [lRun, lStep_frz_of_frz hf] at hfrz'; cases hfrz'
    have hpos : (lRun initPos (wStepOf W) (s + 1)).pos i =
        (lRun initPos (wStepOf W) s).pos i + latticeSignedBasis d (W (i, ⟨s, hst⟩)) := by
      rw [lRun, lStep_pos_of_act hfrz]; simp only [wStepOf, hst, ↓reduceDIte]
    rw [hpos, ih hst.le hfrz, add_assoc, Fin.sum_univ_castSucc]; rfl

private lemma avg_pi_prod {α : Type*} [Fintype α] {N : ℕ} (h : Fin N → α → ℝ) :
    (∑ V : Fin N → α, ∏ k : Fin N, h k (V k)) / (Fintype.card (Fin N → α) : ℝ) =
      ∏ k : Fin N, ((∑ w : α, h k w) / (Fintype.card α : ℝ)) := by
  rw [← Fintype.prod_sum, Fintype.card_fun, Nat.cast_pow, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma avg_pi_single {α : Type*} [Fintype α] {N : ℕ}
    (hc : (Fintype.card α : ℝ) ≠ 0) (f : α → ℝ) (i : Fin N) :
    (∑ V : Fin N → α, f (V i)) / (Fintype.card (Fin N → α) : ℝ) =
      (∑ w : α, f w) / (Fintype.card α : ℝ) := by
  let h : Fin N → α → ℝ := fun k w ↦ if k = i then f w else 1
  simp_rw [show ∀ V : Fin N → α, f (V i) = ∏ k : Fin N, h k (V k) from fun V ↦ by simp [h]]
  rw [avg_pi_prod h, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    Finset.prod_eq_one fun k hk ↦ by simp [h, (Finset.mem_erase.mp hk).1, div_self hc], mul_one]
  simp [h]

private lemma avg_pi_pair {α : Type*} [Fintype α] {N : ℕ}
    (hc : (Fintype.card α : ℝ) ≠ 0) (f g : α → ℝ) {i j : Fin N} (hij : i ≠ j) :
    (∑ V : Fin N → α, f (V i) * g (V j)) / (Fintype.card (Fin N → α) : ℝ) =
      ((∑ w : α, f w) / (Fintype.card α : ℝ)) * ((∑ w : α, g w) / (Fintype.card α : ℝ)) := by
  let h : Fin N → α → ℝ := fun k w ↦ if k = i then f w else if k = j then g w else 1
  have h1 : ∀ V : Fin N → α, f (V i) * g (V j) = ∏ k : Fin N, h k (V k) := fun V ↦ by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.prod_eq_one fun k hk ↦ by
        simp [h, (Finset.mem_erase.mp hk).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1],
      mul_one]; simp [h, hij.symm]
  simp_rw [h1]; rw [avg_pi_prod h, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
    Finset.prod_eq_one fun k hk ↦ by
      simp [h, (Finset.mem_erase.mp hk).1,
        (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, div_self hc], mul_one]
  simp [h, hij.symm]

private lemma avg_indepWalk_sq_le {d N t : ℕ} [NeZero d] (initPos : Fin N → Fin d → ℤ) :
    (∑ W : WalkSpace d N t,
        ((Finset.univ.filter fun i : Fin N ↦
          initPos i + ∑ s : Fin t, latticeSignedBasis d (W (i, s)) = 0).card : ℝ) ^ 2) /
      (Fintype.card (WalkSpace d N t) : ℝ) ≤
      (∑ i : Fin N, hitProb d t (initPos i)) + (∑ i : Fin N, hitProb d t (initPos i)) ^ 2 := by
  have : Nonempty (Fin d × Bool) := ⟨(⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩, true)⟩
  set α := Fin t → Fin d × Bool
  have hc : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let e : WalkSpace d N t ≃ (Fin N → α) := Equiv.curry (Fin N) (Fin t) (Fin d × Bool)
  let hit : (Fin d → ℤ) → α → ℝ := fun x w ↦ if x + pathSum d t w = 0 then 1 else 0
  have hsum : ∑ W : WalkSpace d N t,
      ((Finset.univ.filter fun i : Fin N ↦
        initPos i + ∑ s : Fin t, latticeSignedBasis d (W (i, s)) = 0).card : ℝ) ^ 2 =
      ∑ V : Fin N → α, (∑ i : Fin N, hit (initPos i) (V i)) ^ 2 := by
    refine Fintype.sum_equiv e _ _ fun W ↦ ?_; congr 1; rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : initPos i + ∑ s : Fin t, latticeSignedBasis d (W (i, s)) = 0 <;>
      simp [hit, pathSum, e, h]
  rw [hsum, Fintype.card_congr e]
  have hexp : ∑ V : Fin N → α, (∑ i : Fin N, hit (initPos i) (V i)) ^ 2 =
      ∑ i : Fin N, ∑ j : Fin N, ∑ V : Fin N → α, hit (initPos i) (V i) * hit (initPos j) (V j) := by
    calc _ = ∑ V : Fin N → α, ∑ i : Fin N, ∑ j : Fin N,
            hit (initPos i) (V i) * hit (initPos j) (V j) :=
          Finset.sum_congr rfl fun _ _ ↦ by rw [sq, Finset.sum_mul_sum]
      _ = ∑ i : Fin N, ∑ V : Fin N → α, ∑ j : Fin N,
            hit (initPos i) (V i) * hit (initPos j) (V j) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hexp, Finset.sum_div]
  have hterm : ∀ i : Fin N,
      (∑ j : Fin N, ∑ V : Fin N → α, hit (initPos i) (V i) * hit (initPos j) (V j)) /
          (Fintype.card (Fin N → α) : ℝ) ≤
        hitProb d t (initPos i) +
          hitProb d t (initPos i) * ∑ j : Fin N, hitProb d t (initPos j) := by
    intro i; rw [Finset.sum_div, Finset.mul_sum]
    calc _ ≤ ∑ j : Fin N, ((if j = i then hitProb d t (initPos i) else 0) +
            hitProb d t (initPos i) * hitProb d t (initPos j)) := Finset.sum_le_sum fun j _ ↦ by
          by_cases hij : i = j
          · subst hij
            simp only [show ∀ V : Fin N → α, hit (initPos i) (V i) * hit (initPos i) (V i) =
                hit (initPos i) (V i) from fun V ↦ by dsimp only [hit]; split_ifs <;> simp,
              ↓reduceIte]
            rw [avg_pi_single hc (hit (initPos i)) i]
            change hitProb d t (initPos i) ≤
              hitProb d t (initPos i) + hitProb d t (initPos i) * hitProb d t (initPos i)
            nlinarith [sq_nonneg (hitProb d t (initPos i))]
          · rw [avg_pi_pair hc (hit (initPos i)) (hit (initPos j)) hij]
            simp only [Ne.symm hij, ↓reduceIte, zero_add]; exact le_rfl
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
  calc _ ≤ ∑ i : Fin N, (hitProb d t (initPos i) +
          hitProb d t (initPos i) * ∑ j : Fin N, hitProb d t (initPos j)) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, sq]

private lemma sum_hitProb_box_le_one (d : ℕ) [NeZero d] (t : ℕ) :
    ∑ x ∈ latticeBox d t, hitProb d t x ≤ 1 := by
  have : Nonempty (Fin d × Bool) := ⟨(⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩, true)⟩
  simp only [hitProb]
  rw [← Finset.sum_div, div_le_one (Nat.cast_pos.mpr Fintype.card_pos), Finset.sum_comm]
  calc ∑ w : Fin t → Fin d × Bool,
        ∑ x ∈ latticeBox d t, (if x + pathSum d t w = 0 then (1 : ℝ) else 0)
      ≤ ∑ _w : Fin t → Fin d × Bool, (1 : ℝ) := Finset.sum_le_sum fun w _ ↦ by
        calc ∑ x ∈ latticeBox d t, (if x + pathSum d t w = 0 then (1 : ℝ) else 0)
            = ∑ x ∈ latticeBox d t, (if x = -pathSum d t w then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun _ _ ↦ by simp only [add_eq_zero_iff_eq_neg]
          _ ≤ 1 := by rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
    _ = (Fintype.card (Fin t → Fin d × Bool) : ℝ) := by simp

private lemma avg_dom_of_coupling {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (e : α × β ≃ α × β) {F : β → ℝ} {G : α → ℝ}
    (hdom : ∀ p : α × β, F (e p).2 ≤ G p.1) :
    (∑ b : β, F b) / (Fintype.card β : ℝ) ≤ (∑ a : α, G a) / (Fintype.card α : ℝ) := by
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)]
  calc (∑ b : β, F b) * (Fintype.card α : ℝ)
      = ∑ p : α × β, F p.2 := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    _ = ∑ p : α × β, F (e p).2 := (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
    _ ≤ ∑ p : α × β, G p.1 := Finset.sum_le_sum fun p _ ↦ hdom p
    _ = (∑ a : α, G a) * (Fintype.card β : ℝ) := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← Finset.mul_sum, mul_comm]

end PrivateCoupling

/-! ### 5. Main Theorem -/

/-- Exact uniform finite second-moment upper bound for the unsettled particle count at the origin
in the deterministic freezing dynamics on `ℤ^d` with uniformly bounded initial density `η₀ ≤ K`. -/
theorem avg_freezingUnsettled_sq_le (d : ℕ) [NeZero d] (t K M : ℕ)
    {η₀ : (Fin d → ℤ) → ℕ} (hηK : ∀ x, η₀ x ≤ K)
    (hM : (latticeBox d t).card * K * t ≤ M) :
    (∑ D : (↥(latticeBox d (2 * t)) × Fin M) → Fin d × Bool,
        (freezingUnsettled d η₀ (extendBoxDir d t M D) t 0 : ℝ) ^ 2) /
      (Fintype.card ((↥(latticeBox d (2 * t)) × Fin M) → Fin d × Bool) : ℝ) ≤
      (K : ℝ) + (K : ℝ) ^ 2 := by
  classical
  let ηBox : (Fin d → ℤ) → ℕ := fun z ↦ if z ∈ latticeBox d t then η₀ z else 0
  simp_rw [fun D ↦ freezingUnsettled_truncBox_eq d η₀ (extendBoxDir d t M D) t]
  let PIdx := Σ x : ↥(latticeBox d t), Fin (η₀ x.val); set N := Fintype.card PIdx
  let eP : Fin N ≃ PIdx := (Fintype.equivFin PIdx).symm
  let initPos : Fin N → Fin d → ℤ := fun i ↦ (eP i).1.val
  have hinit : ∀ i : Fin N, initPos i ∈ latticeBox d t := fun i ↦ (eP i).1.property
  have hNM : N * t ≤ M := (Nat.mul_le_mul_right t (calc
    N = ∑ x : ↥(latticeBox d t), η₀ x.val := by simp [N, PIdx]
    _ ≤ ∑ _x : ↥(latticeBox d t), K := Finset.sum_le_sum fun x _ ↦ hηK x.val
    _ = (latticeBox d t).card * K := by simp)).trans hM
  have hηBox : ∀ x : Fin d → ℤ,
      (Finset.univ.filter fun i : Fin N ↦ initPos i = x).card = ηBox x := fun x ↦ by
    by_cases hx : x ∈ latticeBox d t
    · simp only [ηBox, hx, ↓reduceIte]
      have hbij : (Finset.univ : Finset (Fin (η₀ x))).card =
          (Finset.univ.filter fun i : Fin N ↦ initPos i = x).card := by
        refine Finset.card_bij (fun j _ ↦ eP.symm ⟨⟨x, hx⟩, j⟩)
          (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [initPos]⟩)
          (fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj (eP.symm.injective h)).2) (fun i hi ↦ ?_)
        rcases hpi : eP i with ⟨⟨y, hy⟩, j⟩
        have hyx : y = x := by simpa [initPos, hpi] using (Finset.mem_filter.mp hi).2
        subst hyx; exact ⟨j, Finset.mem_univ j, eP.injective (by simp [hpi])⟩
      rw [← hbij, Finset.card_univ, Fintype.card_fin]
    · simp only [ηBox, hx, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun i _ hix ↦ hx (hix ▸ hinit i)
  have : Nonempty (Fin d × Bool) := ⟨(⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩, true)⟩
  have hdom : ∀ p : WalkSpace d N t × StackSpace d t M,
      (freezingUnsettled d ηBox (extendBoxDir d t M (couplingEquiv hinit hNM p).2) t 0 : ℝ) ^ 2 ≤
        ((Finset.univ.filter fun i : Fin N ↦
          initPos i + ∑ s : Fin t, latticeSignedBasis d (p.1 (i, s)) = 0).card : ℝ) ^ 2 := by
    rintro ⟨W, D⟩
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr ?_) 2
    rw [← (lRun_agrees_with_freezingState hηBox
      (extendBoxDir d t M (couplingEquiv hinit hNM (W, D)).2) t 0).2.2]
    change (Finset.univ.filter fun i : Fin N ↦
      (lRun initPos (dStepOf (buildStack hinit hNM (W, D)).2) t).frz i = false ∧
        (lRun initPos (dStepOf (buildStack hinit hNM (W, D)).2) t).pos i = 0).card ≤ _
    rw [buildStack_run_eq hinit hNM W D t le_rfl]
    refine Finset.card_le_card fun i hi ↦ ?_
    rcases (Finset.mem_filter.mp hi).2 with ⟨hact, hpos⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, hpos ▸ (wRun_pos_eq_of_unfrozen initPos W i t le_rfl hact).symm⟩
  have hp0 : ∀ x, 0 ≤ hitProb d t x := fun _ ↦
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity) (Nat.cast_nonneg _)
  have hS_le : ∑ i : Fin N, hitProb d t (initPos i) ≤ (K : ℝ) := calc
    _ = ∑ q : PIdx, hitProb d t q.1.val := Fintype.sum_equiv eP _ _ fun _ ↦ rfl
    _ = ∑ x : ↥(latticeBox d t), (η₀ x.val : ℝ) * hitProb d t x.val := by
        rw [Fintype.sum_sigma]; simp [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ x ∈ latticeBox d t, (η₀ x : ℝ) * hitProb d t x :=
        Finset.sum_coe_sort (latticeBox d t) (fun x ↦ (η₀ x : ℝ) * hitProb d t x)
    _ ≤ ∑ x ∈ latticeBox d t, (K : ℝ) * hitProb d t x := Finset.sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hηK x)) (hp0 x)
    _ = (K : ℝ) * ∑ x ∈ latticeBox d t, hitProb d t x := by rw [Finset.mul_sum]
    _ ≤ (K : ℝ) := by
        simpa using mul_le_mul_of_nonneg_left (sum_hitProb_box_le_one d t) (Nat.cast_nonneg K)
  have hS_nonneg : 0 ≤ ∑ i : Fin N, hitProb d t (initPos i) :=
    Finset.sum_nonneg fun i _ ↦ hp0 (initPos i)
  calc _ ≤ _ := avg_dom_of_coupling (couplingEquiv hinit hNM) hdom
    _ ≤ _ := avg_indepWalk_sq_le initPos
    _ ≤ (K : ℝ) + (K : ℝ) ^ 2 := by nlinarith

end PaperLib.ProbabilityTheory
