module

public import PaperLib.GroupTheory.RightAngledArtin.NormalForm
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Cyclically Reduced Normal Forms in Right-Angled Artin Groups

For a simple graph `Γ : SimpleGraph V` on an arbitrary vertex type `V`, this module develops
cyclically reduced syllable words and elements in `Γ.RightAngledArtinGroup`, proves conjugation to a
cyclically reduced representative, and establishes support and syllable-length laws for nonzero
powers.

## Main declarations
- `SimpleGraph.RightAngledArtinGroup.IsCyclicallyReducedSyllableWord`,
  `SimpleGraph.RightAngledArtinGroup.IsCyclicallyReduced`,
  `SimpleGraph.RightAngledArtinGroup.IsCyclicallyReducedSyllableWord.append_singleton_of_cons`,
  `SimpleGraph.RightAngledArtinGroup.IsCyclicallyReducedSyllableWord.cons_of_append_singleton`,
  `SimpleGraph.RightAngledArtinGroup.exists_conj_isCyclicallyReduced`,
  `SimpleGraph.RightAngledArtinGroup.IsCyclicallyReduced.pow`,
  `SimpleGraph.RightAngledArtinGroup.IsCyclicallyReduced.zpow`,
  `SimpleGraph.RightAngledArtinGroup.IsCyclicallyReduced.support_pow`,
  `SimpleGraph.RightAngledArtinGroup.IsCyclicallyReduced.support_zpow`,
  `SimpleGraph.RightAngledArtinGroup.IsCyclicallyReduced.syllableLength_pow_eq_mul_iff`,
  `SimpleGraph.RightAngledArtinGroup.IsCyclicallyReduced.syllableLength_pow`,
  `SimpleGraph.RightAngledArtinGroup.IsCyclicallyReducedSyllableWord.shuffle_cons_of_pow`

## References

* Laura Ciobanu, Albert Garreta, *Group equations with abelian predicates*, arXiv:2204.13946
  (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace SimpleGraph

namespace RightAngledArtinGroup

section CyclicallyReduced

variable {V : Type*}

/-- A syllable word `W` is cyclically `Γ`-reduced if it is `Γ`-reduced and no shuffle-equivalent
word begins and ends with syllables of the same vertex. -/
def IsCyclicallyReducedSyllableWord (Γ : SimpleGraph V) (W : List (Syllable V)) : Prop :=
  IsReducedSyllableWord Γ W ∧
    ∀ W', SyllableShuffleEquiv Γ W W' → ∀ s t M, W' = s :: M ++ [t] → s.1 ≠ t.1

/-- Characterization of `SimpleGraph.RightAngledArtinGroup.IsCyclicallyReducedSyllableWord`. -/
@[grind =] theorem isCyclicallyReducedSyllableWord_iff {Γ : SimpleGraph V}
    {W : List (Syllable V)} :
    IsCyclicallyReducedSyllableWord Γ W ↔
      IsReducedSyllableWord Γ W ∧
        ∀ W', SyllableShuffleEquiv Γ W W' → ∀ s t M, W' = s :: M ++ [t] → s.1 ≠ t.1 :=
  Iff.rfl

/-- The empty syllable word is cyclically `Γ`-reduced. -/
@[simp] theorem isCyclicallyReducedSyllableWord_nil (Γ : SimpleGraph V) :
    IsCyclicallyReducedSyllableWord Γ ([] : List (Syllable V)) := by
  refine ⟨isReducedSyllableWord_nil Γ, fun W' hsh s t M hW' ↦ ?_⟩
  rw [syllableShuffleEquiv_def] at hsh
  have hperm : ([] : List (Syllable V)).Perm W' := by
    refine hsh.rec (fun _ _ ⟨pre, suf, a, b, _⟩ ↦ .append_left pre (.swap b a suf))
      (fun _ ↦ .refl _) (fun _ _ _ ih ↦ ih.symm) fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂
  have hlen : W'.length = 0 := hperm.length_eq.symm
  simp [hW'] at hlen

/-- Every single-syllable word is cyclically `Γ`-reduced. -/
@[simp] theorem isCyclicallyReducedSyllableWord_singleton (Γ : SimpleGraph V) (s : Syllable V) :
    IsCyclicallyReducedSyllableWord Γ [s] := by
  refine ⟨isReducedSyllableWord_singleton Γ s, fun W' hsh a b M hW' ↦ ?_⟩
  rw [syllableShuffleEquiv_def] at hsh
  have hperm : [s].Perm W' := by
    refine hsh.rec (fun _ _ ⟨pre, suf, x, y, _⟩ ↦ .append_left pre (.swap y x suf))
      (fun _ ↦ .refl _) (fun _ _ _ ih ↦ ih.symm) fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂
  have hlen := hperm.length_eq
  simp [hW'] at hlen

/-- Shuffle-equivalent syllable words are list permutations of each other. -/
theorem SyllableShuffleEquiv.perm {Γ : SimpleGraph V} {W₁ W₂ : List (Syllable V)}
    (h : SyllableShuffleEquiv Γ W₁ W₂) : W₁.Perm W₂ := by
  rw [syllableShuffleEquiv_def] at h
  exact h.rec (fun _ _ ⟨pre, suf, s, t, _⟩ ↦ .append_left pre (.swap t s suf))
    (fun _ ↦ .refl _) (fun _ _ _ ih ↦ ih.symm) fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂

/-- Shuffle-equivalent syllable words have equal lengths. -/
theorem SyllableShuffleEquiv.length_eq {Γ : SimpleGraph V} {W₁ W₂ : List (Syllable V)}
    (h : SyllableShuffleEquiv Γ W₁ W₂) : W₁.length = W₂.length :=
  h.perm.length_eq

/-- Prepending a syllable preserves `SyllableShuffleEquiv`. -/
theorem SyllableShuffleEquiv.cons {Γ : SimpleGraph V} (a : Syllable V)
    {W₁ W₂ : List (Syllable V)} (h : SyllableShuffleEquiv Γ W₁ W₂) :
    SyllableShuffleEquiv Γ (a :: W₁) (a :: W₂) := by
  rw [syllableShuffleEquiv_def] at h
  exact h.rec (fun _ _ ⟨pre, suf, s, t, hadj⟩ ↦
    .of_step (by simpa using SyllableShuffleStep.swap (a :: pre) suf s t hadj))
    (fun _ ↦ .refl _) (fun _ _ _ ih ↦ ih.symm) fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂

/-- Left concatenation preserves `SyllableShuffleEquiv`. -/
theorem SyllableShuffleEquiv.append_left {Γ : SimpleGraph V} (L : List (Syllable V))
    {W₁ W₂ : List (Syllable V)} (h : SyllableShuffleEquiv Γ W₁ W₂) :
    SyllableShuffleEquiv Γ (L ++ W₁) (L ++ W₂) := by
  induction L with | nil => exact h | cons a _ ih => exact ih.cons a

/-- Right concatenation preserves `SyllableShuffleEquiv`. -/
theorem SyllableShuffleEquiv.append_right {Γ : SimpleGraph V} (R : List (Syllable V))
    {W₁ W₂ : List (Syllable V)} (h : SyllableShuffleEquiv Γ W₁ W₂) :
    SyllableShuffleEquiv Γ (W₁ ++ R) (W₂ ++ R) := by
  rw [syllableShuffleEquiv_def] at h
  exact h.rec (fun _ _ ⟨pre, suf, s, t, hadj⟩ ↦
    .of_step (by simpa only [List.append_assoc, List.cons_append] using
      SyllableShuffleStep.swap pre (suf ++ R) s t hadj))
    (fun _ ↦ .refl _) (fun _ _ _ ih ↦ ih.symm) fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂

/-- Concatenation preserves `SyllableShuffleEquiv` in both arguments. -/
theorem SyllableShuffleEquiv.append {Γ : SimpleGraph V} {A₁ A₂ B₁ B₂ : List (Syllable V)}
    (hA : SyllableShuffleEquiv Γ A₁ A₂) (hB : SyllableShuffleEquiv Γ B₁ B₂) :
    SyllableShuffleEquiv Γ (A₁ ++ B₁) (A₂ ++ B₂) :=
  (hA.append_right B₁).trans (hB.append_left A₂)

/-- A syllable `s` adjacent to every element of `pre` shuffles past `pre` into `pre ++ s :: suf`. -/
theorem SyllableShuffleEquiv.cons_append_of_adj {Γ : SimpleGraph V} (s : Syllable V)
    {pre : List (Syllable V)} (suf : List (Syllable V)) (hpre : ∀ a ∈ pre, Γ.Adj s.1 a.1) :
    SyllableShuffleEquiv Γ (s :: (pre ++ suf)) (pre ++ s :: suf) := by
  induction pre with
  | nil => exact .refl _
  | cons a pre ih =>
    refine (SyllableShuffleEquiv.of_step (.swap [] (pre ++ suf) s a
      (hpre a List.mem_cons_self))).trans ?_
    simpa using (ih fun b hb ↦ hpre b (List.mem_cons_of_mem a hb)).cons a

private lemma split_swap_aux {Γ : SimpleGraph V} {s x y : Syllable V} {hadj : Γ.Adj x.1 y.1}
    {A B pre suf : List (Syllable V)} (hU' : A ++ x :: y :: B = pre ++ s :: suf)
    (hpre : ∀ a ∈ pre, Γ.Adj s.1 a.1) :
    ∃ pre' suf' : List (Syllable V), A ++ y :: x :: B = pre' ++ s :: suf' ∧
      (∀ a ∈ pre', Γ.Adj s.1 a.1) ∧
      SyllableShuffleEquiv Γ (pre ++ suf) (pre' ++ suf') := by
  induction A generalizing pre with
  | nil =>
    rcases pre with _ | ⟨a, _ | ⟨b, pre₂⟩⟩
    · simp only [List.nil_append, List.cons.injEq] at hU'; rcases hU' with ⟨rfl, rfl⟩
      exact ⟨[y], B, rfl, fun a ha ↦ (List.mem_singleton.mp ha) ▸ hadj, .refl _⟩
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at hU'
      rcases hU' with ⟨rfl, rfl, rfl⟩; exact ⟨[], x :: B, rfl, by simp, .refl _⟩
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at hU'
      rcases hU' with ⟨rfl, rfl, rfl⟩
      refine ⟨y :: x :: pre₂, suf, rfl, fun c hc ↦ hpre c (by simp at hc ⊢; tauto), ?_⟩
      simpa using SyllableShuffleEquiv.of_step (.swap [] (pre₂ ++ suf) x y hadj)
  | cons c A ih =>
    rcases pre with _ | ⟨a, pre₁⟩
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hU'
      rcases hU' with ⟨rfl, rfl⟩
      exact ⟨[], A ++ y :: x :: B, rfl, by simp,
        by simpa using .of_step (.swap A B x y hadj)⟩
    · simp only [List.cons_append, List.cons.injEq] at hU'; rcases hU' with ⟨rfl, hrest⟩
      obtain ⟨pre', suf', heq', hpre', hsh'⟩ := ih hrest fun d hd ↦
        hpre d (List.mem_cons_of_mem _ hd)
      exact ⟨_ :: pre', suf', by simp [heq'], fun d hd ↦ (List.mem_cons.mp hd).elim
        (fun h ↦ h ▸ hpre _ List.mem_cons_self) (hpre' d), hsh'.cons _⟩

private lemma SyllableShuffleEquiv.cons_iff_aux {Γ : SimpleGraph V}
    {A U' : List (Syllable V)} (hrt : Relation.ReflTransGen (SyllableShuffleStep Γ) A U') :
    ∀ {s : Syllable V} {U : List (Syllable V)}, A = s :: U →
      ∃ pre suf : List (Syllable V), U' = pre ++ s :: suf ∧
        (∀ a ∈ pre, Γ.Adj s.1 a.1) ∧ SyllableShuffleEquiv Γ U (pre ++ suf) := by
  induction hrt with
  | refl => rintro s U rfl; exact ⟨[], U, rfl, by simp, .refl U⟩
  | tail _ hstep ih =>
    intro s U hA
    rcases ih hA with ⟨pre, suf, hU', hpre, hsh⟩; rcases hstep with ⟨A', B', x, y, hadj⟩
    obtain ⟨pre', suf', hU'', hpre', hsh'⟩ := split_swap_aux (hadj := hadj) hU' hpre
    exact ⟨pre', suf', hU'', hpre', hsh.trans hsh'⟩

/-- Characterization of `SyllableShuffleEquiv Γ (s :: U) U'`. -/
theorem SyllableShuffleEquiv.cons_iff {Γ : SimpleGraph V} {s : Syllable V}
    {U U' : List (Syllable V)} :
    SyllableShuffleEquiv Γ (s :: U) U' ↔
      ∃ pre suf : List (Syllable V), U' = pre ++ s :: suf ∧
        (∀ a ∈ pre, Γ.Adj s.1 a.1) ∧ SyllableShuffleEquiv Γ U (pre ++ suf) := by
  refine ⟨fun h ↦ ?_, fun ⟨pre, suf, hU', hpre, hsh⟩ ↦
    hU' ▸ (hsh.cons s).trans (SyllableShuffleEquiv.cons_append_of_adj s suf hpre)⟩
  have hrt : Relation.ReflTransGen (SyllableShuffleStep Γ) (s :: U) U' := by
    rw [syllableShuffleEquiv_def] at h
    exact h.rec (fun _ _ hs ↦ .single hs) (fun _ ↦ .refl)
      (fun _ _ _ ih ↦ by
        clear * - ih
        induction ih with
        | refl => exact .refl
        | tail _ hstep ih₂ =>
          rcases hstep with ⟨pre, suf, a, b, hadj⟩
          exact (Relation.ReflTransGen.single (.swap pre suf b a hadj.symm)).trans ih₂)
      (fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)
  exact SyllableShuffleEquiv.cons_iff_aux hrt rfl

private lemma isReducedSyllableWord_tail {Γ : SimpleGraph V} {s : Syllable V}
    {W : List (Syllable V)} (hW : IsReducedSyllableWord Γ (s :: W)) :
    IsReducedSyllableWord Γ W := by
  rw [isReducedSyllableWord_iff] at hW ⊢
  intro i j hij hv
  obtain ⟨k, hik, hkj, hnotadj⟩ := hW i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij) hv
  cases k using Fin.cases with
  | zero => exact (Nat.not_lt_zero _ hik).elim
  | succ k' => exact ⟨k', Fin.succ_lt_succ_iff.mp hik, Fin.succ_lt_succ_iff.mp hkj, hnotadj⟩

/-- Suffixes of `Γ`-reduced syllable words are `Γ`-reduced. -/
theorem IsReducedSyllableWord.of_suffix {Γ : SimpleGraph V} {W₁ W₂ : List (Syllable V)}
    (hsuf : W₁ <:+ W₂) (hW : IsReducedSyllableWord Γ W₂) : IsReducedSyllableWord Γ W₁ := by
  rcases hsuf with ⟨pre, rfl⟩
  induction pre with | nil => exact hW | cons _ _ ih => exact ih (isReducedSyllableWord_tail hW)

/-- Prefixes of `Γ`-reduced syllable words are `Γ`-reduced. -/
theorem IsReducedSyllableWord.of_prefix {Γ : SimpleGraph V} {W₁ W₂ : List (Syllable V)}
    (hpre : W₁ <+: W₂) (hW : IsReducedSyllableWord Γ W₂) : IsReducedSyllableWord Γ W₁ := by
  rcases hpre with ⟨suf, rfl⟩; rw [isReducedSyllableWord_iff] at hW ⊢; intro i j hij hv
  let i' : Fin (W₁ ++ suf).length := ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by simp)⟩
  let j' : Fin (W₁ ++ suf).length := ⟨j.val, Nat.lt_of_lt_of_le j.isLt (by simp)⟩
  have hgi : (W₁ ++ suf)[i'] = W₁[i] := List.getElem_append_left i.isLt
  have hgj : (W₁ ++ suf)[j'] = W₁[j] := List.getElem_append_left j.isLt
  obtain ⟨k, hik, hkj, hnotadj⟩ := hW i' j' hij (by simpa [hgi, hgj] using hv)
  have hk_lt : k.val < W₁.length := Nat.lt_trans hkj j.isLt
  exact ⟨⟨k.val, hk_lt⟩, hik, hkj, by simpa [hgi, List.getElem_append_left hk_lt] using hnotadj⟩

private lemma isReducedSyllableWord_cons_iff {Γ : SimpleGraph V} {s : Syllable V}
    {U : List (Syllable V)} :
    IsReducedSyllableWord Γ (s :: U) ↔
      IsReducedSyllableWord Γ U ∧ ¬ ∃ (t : Syllable V) (Z : List (Syllable V)),
        t.1 = s.1 ∧ SyllableShuffleEquiv Γ U (t :: Z) := by
  refine ⟨fun h ↦ ⟨isReducedSyllableWord_tail h, fun ⟨t, Z, htv, hsh⟩ ↦ ?_⟩, fun ⟨hU, hno⟩ ↦ ?_⟩
  · rcases SyllableShuffleEquiv.cons_iff.mp hsh.symm with ⟨pre, suf, rfl, hpre, _⟩
    rw [isReducedSyllableWord_iff] at h
    obtain ⟨k, hk0, hkj, hnotadj⟩ := h ⟨0, by simp⟩ ⟨pre.length + 1, by simp⟩ (Nat.succ_pos _)
      (by simp [htv])
    cases k using Fin.cases with
    | zero => exact Nat.lt_irrefl 0 hk0
    | succ k' =>
      have hk'_lt : k'.val < pre.length := Nat.lt_of_succ_lt_succ hkj
      have hgk : (s :: (pre ++ t :: suf))[k'.succ] = pre[k'.val] := List.getElem_append_left hk'_lt
      exact hnotadj (by simpa [hgk] using (htv ▸ hpre _ (List.getElem_mem hk'_lt)))
  · rw [isReducedSyllableWord_iff] at hU ⊢; intro i j hij hv
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (Nat.lt_irrefl 0 hij).elim
      | succ j' =>
        classical by_contra! hall; apply hno
        have hsp : U = U.take j'.val ++ U[j'.val] :: U.drop (j'.val + 1) := by
          simp [List.take_append_drop]
        refine ⟨U[j'.val], U.take j'.val ++ U.drop (j'.val + 1), by simpa using hv.symm,
          (SyllableShuffleEquiv.cons_iff.mpr ⟨U.take j'.val, U.drop (j'.val +
              1), hsp, fun a ha ↦ ?_,
            .refl _⟩).symm⟩
        obtain ⟨k', hk', rfl⟩ := List.mem_iff_getElem.mp ha
        have hk'_lt : k' < j'.val := by
            simpa [List.length_take, Nat.min_eq_left j'.isLt.le] using hk'
        rw [show (U.take j'.val)[k'] = U[k'] from List.getElem_take]
        simpa [show (U[j'.val]).1 = s.1 by simpa using hv.symm] using hall ⟨k' + 1, Nat.succ_lt_succ
          (hk'_lt.trans j'.isLt)⟩ (Nat.succ_pos _) (Nat.succ_lt_succ hk'_lt)
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact (Nat.not_lt_zero _ hij).elim
      | succ j' =>
        obtain ⟨k', hik', hkj', hnotadj⟩ := hU i' j' (Fin.succ_lt_succ_iff.mp hij) hv
        exact ⟨k'.succ, Fin.succ_lt_succ_iff.mpr hik', Fin.succ_lt_succ_iff.mpr hkj', hnotadj⟩

private def revInvSyllable (s : Syllable V) : Syllable V :=
  (s.1, ⟨-s.2.val, neg_ne_zero.mpr s.2.property⟩)

private def revInvWord (W : List (Syllable V)) : List (Syllable V) :=
  W.reverse.map revInvSyllable

@[simp] private lemma revInvWord_nil : revInvWord ([] : List (Syllable V)) = [] := rfl

@[simp] private lemma revInvWord_cons (s : Syllable V) (W : List (Syllable V)) :
    revInvWord (s :: W) = revInvWord W ++ [revInvSyllable s] := by
  simp [revInvWord]

@[simp] private lemma revInvWord_append (W₁ W₂ : List (Syllable V)) :
    revInvWord (W₁ ++ W₂) = revInvWord W₂ ++ revInvWord W₁ := by
  simp [revInvWord]

@[simp] private lemma revInvWord_revInvWord (W : List (Syllable V)) :
    revInvWord (revInvWord W) = W := by
  simp only [revInvWord, List.map_reverse, List.reverse_reverse, List.map_map]
  exact List.map_id'' (fun ⟨_, _, _⟩ ↦ by ext <;> simp [revInvSyllable]) W

private lemma mem_revInvWord_iff {c : Syllable V} {L : List (Syllable V)} :
    c ∈ revInvWord L ↔ revInvSyllable c ∈ L := by
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · rw [revInvWord, List.mem_map] at hc
    obtain ⟨d, hd, rfl⟩ := hc
    rw [show revInvSyllable (revInvSyllable d) = d by
      rcases d with ⟨_, _, _⟩; ext <;> simp [revInvSyllable]]
    exact List.mem_reverse.mp hd
  · rw [revInvWord, List.mem_map]
    refine ⟨revInvSyllable c, List.mem_reverse.mpr hc, ?_⟩
    rcases c with ⟨_, _, _⟩; ext <;> simp [revInvSyllable]

private lemma evalSyllableWord_revInvWord {Γ : SimpleGraph V} (W : List (Syllable V)) :
    evalSyllableWord Γ (revInvWord W) = (evalSyllableWord Γ W)⁻¹ := by
  induction W with
  | nil => simp
  | cons s W ih => simp [revInvWord_cons, ih, revInvSyllable, zpow_neg]

private lemma syllableShuffleEquiv_revInvWord_iff {Γ : SimpleGraph V}
    {W₁ W₂ : List (Syllable V)} :
    SyllableShuffleEquiv Γ (revInvWord W₁) (revInvWord W₂) ↔ SyllableShuffleEquiv Γ W₁ W₂ := by
  have fwd {A B : List (Syllable V)} (h : SyllableShuffleEquiv Γ A B) :
      SyllableShuffleEquiv Γ (revInvWord A) (revInvWord B) := by
    rw [syllableShuffleEquiv_def] at h
    refine h.rec (fun _ _ ⟨pre, suf, s, t, hadj⟩ ↦ .of_step ?_)
      (fun _ ↦ .refl _) (fun _ _ _ ih ↦ ih.symm) fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂
    simpa [revInvWord, List.append_assoc] using
      SyllableShuffleStep.swap (revInvWord suf) (revInvWord pre)
        (revInvSyllable t) (revInvSyllable s) hadj.symm
  exact ⟨fun h ↦ by simpa using fwd h, fwd⟩

private lemma isReducedSyllableWord_revInvWord_iff {Γ : SimpleGraph V} {W : List (Syllable V)} :
    IsReducedSyllableWord Γ (revInvWord W) ↔ IsReducedSyllableWord Γ W := by
  have fwd {U : List (Syllable V)} (hU : IsReducedSyllableWord Γ U) :
      IsReducedSyllableWord Γ (revInvWord U) := by
    rw [isReducedSyllableWord_iff] at hU ⊢
    have hlen : (revInvWord U).length = U.length := by simp [revInvWord]
    have hfst (t : ℕ) (ht : t < U.length) : ((revInvWord U)[t]'(hlen.symm ▸ ht)).1 =
        (U[U.length - 1 - t]'(by omega)).1 := by simp [revInvWord, revInvSyllable]
    intro i j hij hv
    have hi_lt : i.val < U.length := hlen ▸ i.isLt; have hj_lt : j.val < U.length := hlen ▸ j.isLt
    have hij_nat : i.val < j.val := hij
    have hv' : (U[U.length - 1 - j.val]'(by omega)).1 = (U[U.length - 1 - i.val]'(by omega)).1 :=
      ((hfst j.val hj_lt).symm.trans hv.symm).trans (hfst i.val hi_lt)
    obtain ⟨k', hik', hkj', _⟩ :=
        hU ⟨U.length - 1 - j.val, by omega⟩ ⟨U.length - 1 - i.val, by omega⟩
      (by change U.length - 1 - j.val < U.length - 1 - i.val; omega) hv'
    let k : Fin (revInvWord U).length := ⟨U.length - 1 - k'.val, by omega⟩
    refine ⟨k, by change i.val < U.length - 1 - k'.val; change k'.val < U.length - 1 -
        i.val at hkj'; omega,
      by change U.length - 1 - k'.val < j.val; change U.length - 1 -
          j.val < k'.val at hik'; omega, ?_⟩
    have hk_eq : ((revInvWord U)[k]).1 = (U[k']).1 := by
      simpa [k, show U.length - 1 - (U.length - 1 - k'.val) = k'.val by omega] using
        hfst (U.length - 1 - k'.val) (by omega)
    rwa [show ((revInvWord U)[i]).1 = _ from hfst i.val hi_lt, hk_eq, ← hv']
  exact ⟨fun h ↦ by simpa using fwd h, fwd⟩

private lemma isReducedSyllableWord_append_singleton_iff {Γ : SimpleGraph V}
    {U : List (Syllable V)} {s : Syllable V} :
    IsReducedSyllableWord Γ (U ++ [s]) ↔
      IsReducedSyllableWord Γ U ∧ ¬ ∃ (t : Syllable V) (Z : List (Syllable V)),
        t.1 = s.1 ∧ SyllableShuffleEquiv Γ U (Z ++ [t]) := by
  rw [← isReducedSyllableWord_revInvWord_iff, revInvWord_append,
    show revInvWord [s] = [revInvSyllable s] from rfl, List.singleton_append,
    isReducedSyllableWord_cons_iff, isReducedSyllableWord_revInvWord_iff]
  refine and_congr Iff.rfl (not_congr ⟨fun ⟨t, Z, htv, hsh⟩ ↦ ?_, fun ⟨t, Z, htv, hsh⟩ ↦ ?_⟩)
  · refine ⟨revInvSyllable t, revInvWord Z, htv, ?_⟩
    rw [← syllableShuffleEquiv_revInvWord_iff (W₂ := revInvWord Z ++ [revInvSyllable t]),
      revInvWord_append, revInvWord_revInvWord]
    simpa [revInvWord, revInvSyllable] using hsh
  · refine ⟨revInvSyllable t, revInvWord Z, htv, ?_⟩
    rw [← syllableShuffleEquiv_revInvWord_iff] at hsh
    simpa [revInvWord] using hsh

/-- Words with equal vertex projections preserve `IsReducedSyllableWord`. -/
theorem IsReducedSyllableWord.of_map_fst_eq {Γ : SimpleGraph V} {W₁ W₂ : List (Syllable V)}
    (hfst : W₁.map Prod.fst = W₂.map Prod.fst) (hW₁ : IsReducedSyllableWord Γ W₁) :
    IsReducedSyllableWord Γ W₂ := by
  rw [isReducedSyllableWord_iff] at hW₁ ⊢
  have hlen : W₁.length = W₂.length := by simpa using congrArg List.length hfst
  have hget (idx : ℕ) (hidx : idx < W₂.length) :
      (W₁[idx]'(hlen.symm ▸ hidx)).1 = (W₂[idx]'hidx).1 := by
    have h := congrArg (fun L : List V ↦ L[idx]?) hfst
    simpa [List.getElem?_eq_getElem (hlen.symm ▸ hidx), List.getElem?_eq_getElem hidx] using h
  intro i j hij hv
  obtain ⟨k₁, hik₁, hkj₁, hnotadj⟩ :=
      hW₁ ⟨i.val, hlen.symm ▸ i.isLt⟩ ⟨j.val, hlen.symm ▸ j.isLt⟩ hij
    ((hget i.val i.isLt).trans (hv.trans (hget j.val j.isLt).symm))
  refine ⟨⟨k₁.val, hlen ▸ k₁.isLt⟩, hik₁, hkj₁, ?_⟩
  change ¬ Γ.Adj (W₂[i.val]'i.isLt).1 (W₂[k₁.val]'(hlen ▸ k₁.isLt)).1
  rwa [← hget i.val i.isLt, ← hget k₁.val (hlen ▸ k₁.isLt)]

/-- Shuffle-equivalent syllable words preserve cyclic reducedness. -/
theorem SyllableShuffleEquiv.isCyclicallyReducedSyllableWord_iff {Γ : SimpleGraph V}
    {W₁ W₂ : List (Syllable V)} (h : SyllableShuffleEquiv Γ W₁ W₂) :
    IsCyclicallyReducedSyllableWord Γ W₁ ↔ IsCyclicallyReducedSyllableWord Γ W₂ := by
  simp only [RightAngledArtinGroup.isCyclicallyReducedSyllableWord_iff, h.isReducedSyllableWord_iff]
  exact and_congr Iff.rfl
    ⟨fun h₁ W' hsh' ↦ h₁ W' (h.trans hsh'), fun h₂ W' hsh' ↦ h₂ W' (h.symm.trans hsh')⟩

/-- Cyclically `Γ`-reduced syllable words are `Γ`-reduced. -/
theorem IsCyclicallyReducedSyllableWord.isReducedSyllableWord {Γ : SimpleGraph V}
    {W : List (Syllable V)} (h : IsCyclicallyReducedSyllableWord Γ W) :
    IsReducedSyllableWord Γ W := h.1

private lemma isCyclicallyReducedSyllableWord_revInvWord_iff {Γ : SimpleGraph V}
    {W : List (Syllable V)} :
    IsCyclicallyReducedSyllableWord Γ (revInvWord W) ↔ IsCyclicallyReducedSyllableWord Γ W := by
  rw [isCyclicallyReducedSyllableWord_iff, isCyclicallyReducedSyllableWord_iff,
    isReducedSyllableWord_revInvWord_iff]
  refine and_congr Iff.rfl ⟨fun h W' hsh s t M hW' ↦ ?_, fun h W' hsh s t M hW' ↦ ?_⟩
  · have hsh' : SyllableShuffleEquiv Γ (revInvWord W) (revInvWord W') :=
      syllableShuffleEquiv_revInvWord_iff.mpr hsh
    have hW'' : revInvWord W' = revInvSyllable t :: revInvWord M ++ [revInvSyllable s] := by
      simp [hW', revInvWord]
    exact (h (revInvWord W') hsh' (revInvSyllable t) (revInvSyllable s) (revInvWord M) hW'').symm
  · have hsh' : SyllableShuffleEquiv Γ W (revInvWord W') := by
      rw [← revInvWord_revInvWord W]; exact syllableShuffleEquiv_revInvWord_iff.mpr hsh
    have hW'' : revInvWord W' = revInvSyllable t :: revInvWord M ++ [revInvSyllable s] := by
      simp [hW', revInvWord]
    exact (h (revInvWord W') hsh' (revInvSyllable t) (revInvSyllable s) (revInvWord M) hW'').symm

private lemma perm_countP_contradiction [DecidableEq V] {a b s : Syllable V}
    {N M : List (Syllable V)} (hperm : (a :: (N ++ [b])).Perm (M ++ [s])) (v : V)
    (ha : a.1 = v) (hb : b.1 = v)
    (hM : (M ++ [s]).countP (fun x ↦ decide (x.1 = v)) = 1) : False := by
  let p : Syllable V → Bool := fun x ↦ decide (x.1 = v)
  have hp_eq := hperm.countP_eq p
  have h2 : (a :: (N ++ [b])).countP p = N.countP p + 2 := by
    simp only [p, List.countP_cons, List.countP_append, List.countP_nil, ha, hb, decide_true,
      ite_true]
  change (M ++ [s]).countP p = 1 at hM
  omega

/-- Cyclic rotation `s :: M ↦ M ++ [s]` preserves cyclic reducedness. -/
theorem IsCyclicallyReducedSyllableWord.append_singleton_of_cons {Γ : SimpleGraph V}
    {s : Syllable V} {M : List (Syllable V)}
    (h : IsCyclicallyReducedSyllableWord Γ (s :: M)) :
    IsCyclicallyReducedSyllableWord Γ (M ++ [s]) := by
  classical
  have hM_red : IsReducedSyllableWord Γ M := isReducedSyllableWord_tail h.1
  have hno_front : ¬ ∃ (t : Syllable V) (Z : List (Syllable V)),
      t.1 = s.1 ∧ SyllableShuffleEquiv Γ M (t :: Z) :=
    (isReducedSyllableWord_cons_iff.mp h.1).2
  have hno_back : ¬ ∃ (t : Syllable V) (Z : List (Syllable V)),
      t.1 = s.1 ∧ SyllableShuffleEquiv Γ M (Z ++ [t]) := fun ⟨t, Z, htv, hsh⟩ ↦
    h.2 (s :: Z ++ [t]) (SyllableShuffleEquiv.cons s hsh) s t Z rfl htv.symm
  refine ⟨isReducedSyllableWord_append_singleton_iff.mpr ⟨hM_red, hno_back⟩,
    fun W' hsh a b N hW' hab ↦ ?_⟩
  have hsh' : SyllableShuffleEquiv Γ (a :: (N ++ [b])) (M ++ [s]) := by simpa [hW'] using hsh.symm
  have hperm := hsh'.perm
  by_cases hav : a.1 = s.1
  · obtain ⟨pre, suf, heq, hpre, _⟩ := SyllableShuffleEquiv.cons_iff.mp hsh'
    rcases suf with _ | ⟨u, suf'⟩
    · have hlen_pre : pre.length = M.length := by
        have := congrArg List.length heq; simp at this; omega
      have hM_pre : M = pre := by
        have h1 := congrArg (List.take M.length) heq
        rwa [List.take_append_of_le_length le_rfl, List.take_length,
          List.take_append_of_le_length hlen_pre.symm.le, ← hlen_pre, List.take_length] at h1
      have hp0 : M.countP (fun x ↦ decide (x.1 = s.1)) = 0 := List.countP_eq_zero.mpr fun x hx ↦ by
        simp only [decide_eq_true_eq]
        exact (hav ▸ hpre x (hM_pre ▸ hx)).ne'
      exact perm_countP_contradiction hperm s.1 hav (hab.symm.trans hav) (by
        simp [List.countP_append, hp0])
    · have hM_eq : M = pre ++ a :: (u :: suf').dropLast := by
        simpa [List.dropLast_append_of_ne_nil (by simp : (a :: u :: suf') ≠ [])] using
          congrArg List.dropLast heq
      exact hno_front ⟨a, pre ++ (u :: suf').dropLast, hav,
        hM_eq ▸ (SyllableShuffleEquiv.cons_append_of_adj a _ hpre).symm⟩
  · have hsh_rev : SyllableShuffleEquiv Γ
        (revInvSyllable b :: (revInvWord N ++ [revInvSyllable a]))
        (revInvSyllable s :: revInvWord M) := by
      simpa [revInvWord, List.append_assoc] using syllableShuffleEquiv_revInvWord_iff.mpr hsh'
    obtain ⟨pre₁, suf₁, heq₁, hpre₁, _⟩ := SyllableShuffleEquiv.cons_iff.mp hsh'
    obtain ⟨pre₂, suf₂, heq₂, hpre₂, _⟩ := SyllableShuffleEquiv.cons_iff.mp hsh_rev
    have hsuf₁_ne : suf₁ ≠ [] := fun hs ↦ by
      rw [hs] at heq₁
      have hlen : M.length = pre₁.length := by
        have h1 := congrArg List.length heq₁
        simp only [List.length_append, List.length_cons, List.length_nil] at h1; omega
      have h1 := congrArg (List.drop M.length) heq₁
      rw [List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append,
        hlen, List.drop_left] at h1
      exact hav (congrArg Prod.fst (List.singleton_inj.mp h1)).symm
    have hM₁ : M = pre₁ ++ a :: suf₁.dropLast := by
      simpa [List.dropLast_append_of_ne_nil (by simp : (a :: suf₁) ≠ []),
        List.dropLast_cons_of_ne_nil hsuf₁_ne] using congrArg List.dropLast heq₁
    rcases pre₂ with _ | ⟨x, pre₂'⟩
    · simp only [List.nil_append, List.cons.injEq] at heq₂
      exact hav (hab.trans (congrArg Prod.fst heq₂.1).symm)
    · obtain ⟨rfl, hrevM⟩ := List.cons.inj heq₂
      have hadj_bs : Γ.Adj b.1 s.1 := hpre₂ (revInvSyllable s) List.mem_cons_self
      have hM₂ : M = revInvWord suf₂ ++ b :: revInvWord pre₂' := by
        simpa [revInvWord, revInvSyllable, Function.comp_def] using congrArg revInvWord hrevM
      have hadj_pre₂ : ∀ c ∈ revInvWord pre₂', Γ.Adj b.1 c.1 := fun c hc ↦
        hpre₂ (revInvSyllable c) (List.mem_cons_of_mem _ (mem_revInvWord_iff.mp hc))
      have hi_lt : pre₁.length < (revInvWord suf₂).length := by
        by_contra hge
        have hq₁ : M[pre₁.length]? = some a := by
          rw [hM₁, List.getElem?_append_right le_rfl]; simp
        have hq₂ : M[pre₁.length]? =
            (b :: revInvWord pre₂')[pre₁.length - (revInvWord suf₂).length]? := by
          rw [hM₂, List.getElem?_append_right (Nat.le_of_not_lt hge)]
        rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with hlen_eq | hgt
        · obtain ⟨_, hab_eq⟩ := List.append_inj (hM₁.symm.trans hM₂) hlen_eq.symm
          have hsuf' : suf₁.dropLast = revInvWord pre₂' := (List.cons.inj hab_eq).2
          have hp1 : pre₁.countP (fun z ↦ decide (z.1 = a.1)) = 0 :=
            List.countP_eq_zero.mpr fun z hz ↦ by
              simp only [decide_eq_true_eq]; exact (hpre₁ z hz).ne'
          have hp2 : (revInvWord pre₂').countP (fun z ↦ decide (z.1 = a.1)) = 0 :=
            List.countP_eq_zero.mpr fun z hz ↦ by
              simp only [decide_eq_true_eq]; exact (hab ▸ hadj_pre₂ z hz).ne'
          exact perm_countP_contradiction hperm a.1 rfl hab.symm (by
            rw [List.countP_append, hM₁, List.countP_append, hp1, List.countP_cons,
              hsuf', hp2, List.countP_cons, List.countP_nil]
            simp [Ne.symm hav])
        · have hmem' : a ∈ revInvWord pre₂' := by
            have hq3 : (revInvWord pre₂')[pre₁.length - (revInvWord suf₂).length - 1]? =
                some a := by
              rw [← hq₁, hq₂]
              have hidx : pre₁.length - (revInvWord suf₂).length =
                  (pre₁.length - (revInvWord suf₂).length - 1) + 1 := by omega
              rw [hidx, List.getElem?_cons_succ]; simp
            have hlt' : pre₁.length - (revInvWord suf₂).length - 1 <
                (revInvWord pre₂').length := by
              have hlen₁ : pre₁.length < M.length := by
                rw [hM₁, List.length_append, List.length_cons]; omega
              have hlen₂ : M.length = (revInvWord suf₂).length + 1 + (revInvWord pre₂').length := by
                rw [hM₂, List.length_append, List.length_cons]; omega
              omega
            rw [List.getElem?_eq_getElem hlt'] at hq3
            exact (Option.some.inj hq3) ▸ List.getElem_mem hlt'
          exact (hadj_pre₂ a hmem').ne' hab
      let mid := (revInvWord suf₂).drop (pre₁.length + 1)
      have hsplit_suf₂ : revInvWord suf₂ = pre₁ ++ a :: mid := by
        have htake := congrArg (List.take (pre₁.length + 1)) (hM₂.symm.trans hM₁)
        rw [List.take_append_of_le_length hi_lt, List.take_append,
          List.take_of_length_le (Nat.le_succ _)] at htake
        simp only [Nat.add_sub_cancel_left, List.take_succ_cons, List.take_zero] at htake
        rw [← List.take_append_drop (pre₁.length + 1) (revInvWord suf₂), htake, List.append_assoc]
        rfl
      have hM_full : M = pre₁ ++ a :: (mid ++ b :: revInvWord pre₂') := by
        rw [hM₂, hsplit_suf₂]; simp [List.append_assoc]
      have h1 : SyllableShuffleEquiv Γ M (a :: (pre₁ ++ mid ++ b :: revInvWord pre₂')) := by
        rw [hM_full]
        simpa [List.append_assoc] using
          (SyllableShuffleEquiv.cons_append_of_adj a (mid ++ b :: revInvWord pre₂') hpre₁).symm
      have h2 : SyllableShuffleEquiv Γ (s :: a :: (pre₁ ++ mid ++ b :: revInvWord pre₂'))
          (a :: s :: (pre₁ ++ mid ++ b :: revInvWord pre₂')) :=
        .of_step (.swap [] _ s a (hab ▸ hadj_bs).symm)
      have h3 : SyllableShuffleEquiv Γ (b :: (revInvWord pre₂' ++ [])) (revInvWord pre₂' ++ [b]) :=
        SyllableShuffleEquiv.cons_append_of_adj b [] hadj_pre₂
      have h4 : SyllableShuffleEquiv Γ (a :: s :: (pre₁ ++ mid ++ b :: revInvWord pre₂'))
          (a :: (s :: pre₁ ++ mid ++ revInvWord pre₂') ++ [b]) := by
        simpa [List.append_assoc] using
          SyllableShuffleEquiv.cons a (SyllableShuffleEquiv.cons s
            (SyllableShuffleEquiv.append_left (pre₁ ++ mid) (by simpa using h3)))
      exact h.2 _ (((SyllableShuffleEquiv.cons s h1).trans h2).trans h4)
        a b (s :: pre₁ ++ mid ++ revInvWord pre₂') rfl hab

/-- Inverse cyclic rotation `M ++ [s] ↦ s :: M` preserves cyclic reducedness. -/
theorem IsCyclicallyReducedSyllableWord.cons_of_append_singleton {Γ : SimpleGraph V}
    {s : Syllable V} {M : List (Syllable V)}
    (h : IsCyclicallyReducedSyllableWord Γ (M ++ [s])) :
    IsCyclicallyReducedSyllableWord Γ (s :: M) := by
  rw [← isCyclicallyReducedSyllableWord_revInvWord_iff] at h ⊢
  rw [revInvWord_append, show revInvWord [s] = [revInvSyllable s] from rfl,
    List.singleton_append] at h
  simpa [revInvWord_cons] using h.append_singleton_of_cons

/-- An element `g : Γ.RightAngledArtinGroup` is cyclically reduced if it is the evaluation of a
cyclically `Γ`-reduced syllable word. -/
def IsCyclicallyReduced (Γ : SimpleGraph V) (g : Γ.RightAngledArtinGroup) : Prop :=
  ∃ W : List (Syllable V), IsCyclicallyReducedSyllableWord Γ W ∧ evalSyllableWord Γ W = g

/-- Characterization of `SimpleGraph.RightAngledArtinGroup.IsCyclicallyReduced`. -/
@[grind =] theorem isCyclicallyReduced_iff {Γ : SimpleGraph V} {g : Γ.RightAngledArtinGroup} :
    IsCyclicallyReduced Γ g ↔
      ∃ W : List (Syllable V), IsCyclicallyReducedSyllableWord Γ W ∧ evalSyllableWord Γ W = g :=
  Iff.rfl

/-- A `Γ`-reduced syllable word evaluates to a cyclically reduced element iff the word is
cyclically `Γ`-reduced. -/
theorem isCyclicallyReduced_iff_of_isReducedSyllableWord {Γ : SimpleGraph V}
    {W : List (Syllable V)} (hW : IsReducedSyllableWord Γ W) :
    IsCyclicallyReduced Γ (evalSyllableWord Γ W) ↔ IsCyclicallyReducedSyllableWord Γ W := by
  refine ⟨fun ⟨W', hW', heq⟩ ↦ ?_, fun h ↦ ⟨W, h, rfl⟩⟩
  have hsh := (evalSyllableWord_eq_evalSyllableWord_iff hW'.1 hW).mp heq
  exact hsh.isCyclicallyReducedSyllableWord_iff.mp hW'

/-- The identity element `1` is cyclically reduced. -/
@[simp] theorem isCyclicallyReduced_one (Γ : SimpleGraph V) :
    IsCyclicallyReduced Γ (1 : Γ.RightAngledArtinGroup) :=
  ⟨[], isCyclicallyReducedSyllableWord_nil Γ, evalSyllableWord_nil Γ⟩

/-- Every generator power `Γ.raagGen v ^ k` is cyclically reduced. -/
@[simp] theorem isCyclicallyReduced_raagGen_zpow (Γ : SimpleGraph V) (v : V) (k : ℤ) :
    IsCyclicallyReduced Γ (Γ.raagGen v ^ k) := by
  by_cases hk : k = 0
  · subst hk; simp
  · exact ⟨[(v, ⟨k, hk⟩)], isCyclicallyReducedSyllableWord_singleton Γ _,
      evalSyllableWord_singleton Γ _⟩

/-- Inversion preserves `IsCyclicallyReduced`. -/
@[simp] theorem isCyclicallyReduced_inv_iff {Γ : SimpleGraph V} {g : Γ.RightAngledArtinGroup} :
    IsCyclicallyReduced Γ g⁻¹ ↔ IsCyclicallyReduced Γ g := by
  refine ⟨fun ⟨W, hW, heq⟩ ↦ ?_, fun ⟨W, hW, heq⟩ ↦ ?_⟩
  · exact ⟨revInvWord W, isCyclicallyReducedSyllableWord_revInvWord_iff.mpr hW,
      by rw [evalSyllableWord_revInvWord, heq, inv_inv]⟩
  · exact ⟨revInvWord W, isCyclicallyReducedSyllableWord_revInvWord_iff.mpr hW,
      by rw [evalSyllableWord_revInvWord, heq]⟩

/-- Every element `g : Γ.RightAngledArtinGroup` is conjugate to a cyclically reduced element. -/
theorem exists_conj_isCyclicallyReduced (Γ : SimpleGraph V) (g : Γ.RightAngledArtinGroup) :
    ∃ h : Γ.RightAngledArtinGroup, IsCyclicallyReduced Γ (h⁻¹ * g * h) := by
  suffices ∀ n : ℕ, ∀ x : Γ.RightAngledArtinGroup, syllableLength x = n →
      ∃ h : Γ.RightAngledArtinGroup, IsCyclicallyReduced Γ (h⁻¹ * x * h) from
    this (syllableLength g) g rfl
  intro n
  refine Nat.strong_induction_on n fun n ih x hlen ↦ ?_
  obtain ⟨W, hW, rfl⟩ := exists_isReducedSyllableWord_evalSyllableWord_eq x
  by_cases hcyc : IsCyclicallyReducedSyllableWord Γ W
  · exact ⟨1, by simpa using ⟨W, hcyc, rfl⟩⟩
  · simp only [isCyclicallyReducedSyllableWord_iff, hW, true_and, not_forall, not_not] at hcyc
    obtain ⟨W', hsh, s, t, M, rfl, hst⟩ := hcyc
    let h₀ := Γ.raagGen s.1 ^ s.2.val
    let x' := h₀⁻¹ * evalSyllableWord Γ W * h₀
    have hx' : x' = evalSyllableWord Γ M * Γ.raagGen s.1 ^ (t.2.val + s.2.val) := by
      dsimp only [x']; rw [hsh.evalSyllableWord_eq]
      simp only [List.cons_append, evalSyllableWord_cons, evalSyllableWord_append,
        evalSyllableWord_nil, mul_one, h₀, hst, mul_assoc, inv_mul_cancel_left]
      rw [← zpow_add]
    have hlt : syllableLength x' < n := by
      rw [← hlen, syllableLength_evalSyllableWord_of_isReducedSyllableWord hW,
        hsh.length_eq]
      simp only [List.length_cons, List.length_append]
      by_cases hsum : t.2.val + s.2.val = 0
      · rw [hx', hsum, zpow_zero, mul_one]
        exact lt_of_le_of_lt (syllableLength_evalSyllableWord_le M) (by omega)
      · have hle : syllableLength x' ≤ M.length + 1 := by
          rw [hx', ← evalSyllableWord_singleton Γ (s.1, ⟨t.2.val + s.2.val, hsum⟩),
            ← evalSyllableWord_append]
          exact (syllableLength_evalSyllableWord_le _).trans (by simp)
        omega
    obtain ⟨h₁, hh₁⟩ := ih (syllableLength x') hlt x' rfl
    refine ⟨h₀ * h₁, ?_⟩
    simpa [x', mul_assoc, mul_inv_rev] using hh₁

private lemma syllableShuffleEquiv_filter_fst {Γ : SimpleGraph V} (q : V → Bool)
    {W₁ W₂ : List (Syllable V)} (h : SyllableShuffleEquiv Γ W₁ W₂) :
    SyllableShuffleEquiv Γ (W₁.filter fun s ↦ q s.1) (W₂.filter fun s ↦ q s.1) := by
  rw [syllableShuffleEquiv_def] at h
  refine h.rec (fun _ _ ⟨pre, suf, s, t, hadj⟩ ↦ ?_) (fun _ ↦ .refl _) (fun _ _ _ ih ↦ ih.symm)
    fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂
  by_cases hs : q s.1 = true <;> by_cases ht : q t.1 = true
  · simp only [List.filter_append, List.filter_cons, hs, ht, ↓reduceIte]
    exact .of_step (.swap _ _ s t hadj)
  · simp only [List.filter_append, List.filter_cons, hs, ht, Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [List.filter_append, List.filter_cons, hs, ht, Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [List.filter_append, List.filter_cons, hs, ht, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- Partitioning a word by a predicate preserves `SyllableShuffleEquiv` when `true` elements are
adjacent to `false` elements. -/
theorem SyllableShuffleEquiv.filter_append {Γ : SimpleGraph V} (p : Syllable V → Bool)
    (W : List (Syllable V))
    (hadj : ∀ s ∈ W, ∀ t ∈ W, p s = true → p t = false → Γ.Adj s.1 t.1) :
    SyllableShuffleEquiv Γ W (W.filter p ++ W.filter fun x ↦ !p x) := by
  induction W with
  | nil => simp; rfl
  | cons s W ih =>
    have ih' := ih fun a ha b hb hpa hpb ↦
      hadj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) hpa hpb
    by_cases hps : p s = true
    · simp only [List.filter_cons, hps, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
        List.cons_append]
      exact SyllableShuffleEquiv.cons s ih'
    · have hpsf : p s = false := Bool.eq_false_iff.mpr hps
      simp only [List.filter_cons, hpsf, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      refine (SyllableShuffleEquiv.cons s ih').trans (SyllableShuffleEquiv.cons_append_of_adj s _
        fun a ha ↦ ?_)
      obtain ⟨haW, hpa⟩ := List.mem_filter.mp ha
      exact (hadj a (List.mem_cons_of_mem _ haW) s List.mem_cons_self hpa hpsf).symm

private lemma isCyclicallyReducedSyllableWord_split {Γ : SimpleGraph V} {A B : List (Syllable V)}
    (hAB : IsCyclicallyReducedSyllableWord Γ (A ++ B))
    (hadj : ∀ a ∈ A, ∀ b ∈ B, Γ.Adj a.1 b.1) :
    IsCyclicallyReducedSyllableWord Γ A ∧ IsCyclicallyReducedSyllableWord Γ B := by
  refine ⟨⟨IsReducedSyllableWord.of_prefix ⟨B, rfl⟩ hAB.1, fun W' hsh s t M hW' hst ↦ ?_⟩,
      ⟨IsReducedSyllableWord.of_suffix ⟨A, rfl⟩ hAB.1, fun W' hsh s t M hW' hst ↦ ?_⟩⟩
  · have ht_mem : t ∈ A := (hsh.perm).mem_iff.mpr (by simp [hW'])
    have hsh1 : SyllableShuffleEquiv Γ (A ++ B) (s :: (M ++ [t]) ++ B) := by
      simpa [hW', List.append_assoc] using SyllableShuffleEquiv.append_right B hsh
    have hsh2 : SyllableShuffleEquiv Γ (s :: M ++ t :: B) (s :: (M ++ B) ++ [t]) := by
      simpa only [List.cons_append, List.append_assoc] using SyllableShuffleEquiv.cons s
        (SyllableShuffleEquiv.append_left M
          (by simpa using SyllableShuffleEquiv.cons_append_of_adj t [] (hadj t ht_mem)))
    exact hAB.2 _ (hsh1.trans (by simpa [List.append_assoc] using hsh2)) s t (M ++ B) rfl hst
  · have hs_mem : s ∈ B := (hsh.perm).mem_iff.mpr (by simp [hW'])
    have hsh1 : SyllableShuffleEquiv Γ (A ++ B) (A ++ s :: (M ++ [t])) := by
      simpa [hW', List.append_assoc] using SyllableShuffleEquiv.append_left A hsh
    have hsh2 : SyllableShuffleEquiv Γ (A ++ s :: (M ++ [t])) (s :: (A ++ M) ++ [t]) := by
      simpa [List.append_assoc] using (SyllableShuffleEquiv.cons_append_of_adj s (M ++ [t])
        fun a ha ↦ (hadj a ha s hs_mem).symm).symm
    exact hAB.2 _ (hsh1.trans hsh2) s t (A ++ M) rfl hst

private lemma isCyclicallyReducedSyllableWord_of_append_self {Γ : SimpleGraph V}
    {X : List (Syllable V)} (hXX : IsReducedSyllableWord Γ (X ++ X)) :
    IsCyclicallyReducedSyllableWord Γ X := by
  refine ⟨IsReducedSyllableWord.of_prefix ⟨X, rfl⟩ hXX, fun W' hsh s t M hW' hst ↦ ?_⟩
  have hred := ((SyllableShuffleEquiv.append hsh hsh).isReducedSyllableWord_iff).mp hXX
  rw [hW', isReducedSyllableWord_iff] at hred
  have hi_lt : (s :: M).length < (s :: M ++ [t] ++ (s :: M ++ [t])).length := by simp
  have hj_lt : (s :: M).length + 1 < (s :: M ++ [t] ++ (s :: M ++ [t])).length := by simp
  have hv : ((s :: M ++ [t] ++ (s :: M ++ [t]))[(s :: M).length]'hi_lt).1 =
      ((s :: M ++ [t] ++ (s :: M ++ [t]))[(s :: M).length + 1]'hj_lt).1 := by
    simp [List.append_assoc, hst]
  obtain ⟨k, hik, hkj, _⟩ := hred ⟨(s :: M).length, hi_lt⟩ ⟨(s :: M).length + 1, hj_lt⟩
    (Nat.lt_succ_self _) hv
  change (s :: M).length < k.val at hik
  change k.val < (s :: M).length + 1 at hkj
  omega

private def replicateWord (n : ℕ) (U : List (Syllable V)) : List (Syllable V) :=
  (List.replicate n U).flatten

private lemma replicateWord_length (n : ℕ) (U : List (Syllable V)) :
    (replicateWord n U).length = n * U.length := by
  simp [replicateWord]

private lemma evalSyllableWord_replicateWord {Γ : SimpleGraph V} (n : ℕ) (U : List (Syllable V)) :
    evalSyllableWord Γ (replicateWord n U) = evalSyllableWord Γ U ^ n := by
  induction n with
  | zero => simp [replicateWord]
  | succ n ih =>
    dsimp only [replicateWord] at ih ⊢
    rw [List.replicate_succ, List.flatten_cons, evalSyllableWord_append, ih, pow_succ']

private lemma replicateWord_getElem_fst {n : ℕ} {U : List (Syllable V)}
    (hU_ne : U ≠ []) {idx : ℕ} (hidx : idx < (replicateWord n U).length) :
    ((replicateWord n U)[idx]'hidx).1 =
      (U[idx % U.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hU_ne))).1 := by
  have hpos : 0 < U.length := List.length_pos_iff.mpr hU_ne
  induction n generalizing idx with
  | zero => simp [replicateWord] at hidx
  | succ n ih =>
    have hidx_mul : idx < (n + 1) * U.length := by rwa [← replicateWord_length]
    have hrep : replicateWord (n + 1) U = U ++ replicateWord n U := by
      simp [replicateWord, List.replicate_succ]
    have hget : ((replicateWord (n + 1) U)[idx]'hidx) =
        ((U ++ replicateWord n U)[idx]'(hrep ▸ hidx)) := by
      cases hrep; rfl
    rw [hget]
    by_cases hlt : idx < U.length
    · rw [List.getElem_append_left hlt]
      simp only [Nat.mod_eq_of_lt hlt]
    · have hsub : idx - U.length < (replicateWord n U).length := by
        rw [replicateWord_length]; rw [Nat.succ_mul] at hidx_mul; omega
      have ih' := ih hsub
      rw [List.getElem_append_right (Nat.le_of_not_lt hlt), ih']
      simp only [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hlt)]

private lemma isReducedSyllableWord_replicateWord {Γ : SimpleGraph V} {U : List (Syllable V)}
    (hU : IsCyclicallyReducedSyllableWord Γ U)
    (hno_iso : ∀ s ∈ U, ∃ t ∈ U, t.1 ≠ s.1 ∧ ¬ Γ.Adj s.1 t.1) (n : ℕ) :
    IsReducedSyllableWord Γ (replicateWord n U) := by
  rcases eq_or_ne U [] with rfl | hU_ne
  · simp [replicateWord]
  rw [isReducedSyllableWord_iff]
  have hL : 0 < U.length := List.length_pos_iff.mpr hU_ne
  have hget_rep : ∀ {k : ℕ} (hk : k < (replicateWord n U).length) {r : ℕ} (hr : r < U.length),
      k % U.length = r → ((replicateWord n U)[k]'hk).1 = (U[r]'hr).1 := by
    intro k hk r hr hmod
    rw [replicateWord_getElem_fst hU_ne hk]
    subst hmod; rfl
  intro i j hij hv
  have hi : i.val < (replicateWord n U).length := i.isLt
  have hj : j.val < (replicateWord n U).length := j.isLt
  have hdiv_i : i.val / U.length * U.length + i.val % U.length = i.val :=
      Nat.div_add_mod' i.val U.length
  have hdiv_j : j.val / U.length * U.length + j.val % U.length = j.val :=
      Nat.div_add_mod' j.val U.length
  have hmod_i : i.val % U.length < U.length := Nat.mod_lt _ hL
  have hmod_j : j.val % U.length < U.length := Nat.mod_lt _ hL
  have hqi_le : i.val / U.length ≤ j.val / U.length := Nat.div_le_div_right (Nat.le_of_lt hij)
  have hfst_i : ((replicateWord n U)[i.val]'hi).1 = (U[i.val % U.length]'hmod_i).1 :=
    replicateWord_getElem_fst hU_ne hi
  have hfst_j : ((replicateWord n U)[j.val]'hj).1 = (U[j.val % U.length]'hmod_j).1 :=
    replicateWord_getElem_fst hU_ne hj
  by_cases hdist : i.val + U.length < j.val
  · refine ⟨⟨i.val + U.length, lt_trans hdist hj⟩, Fin.mk_lt_mk.mpr (by omega), hdist, ?_⟩
    change ¬ Γ.Adj ((replicateWord n U)[i.val]'hi).1
      ((replicateWord n U)[i.val + U.length]'(lt_trans hdist hj)).1
    rw [hfst_i, hget_rep (lt_trans hdist hj) hmod_i (Nat.add_mod_right _ _)]
    exact Γ.loopless.irrefl _
  · by_cases heq_len : i.val + U.length = j.val
    · obtain ⟨t, htU, htv, hna⟩ := hno_iso (U[i.val % U.length]'hmod_i) (List.getElem_mem _)
      obtain ⟨r, hr_lt, rfl⟩ := List.mem_iff_getElem.mp htU
      have hr_ne : r ≠ i.val % U.length := fun heq ↦ htv (by subst heq; rfl)
      by_cases hir : i.val % U.length < r
      · let k_val := i.val / U.length * U.length + r
        have hk_lt_j : k_val < j.val := by change i.val / U.length * U.length + r < j.val; omega
        refine ⟨⟨k_val, lt_trans hk_lt_j hj⟩, by change i.val < k_val; omega, hk_lt_j, ?_⟩
        change ¬ Γ.Adj ((replicateWord n U)[i.val]'hi).1
          ((replicateWord n U)[k_val]'(lt_trans hk_lt_j hj)).1
        rw [hfst_i, hget_rep (lt_trans hk_lt_j hj) hr_lt
          (by dsimp [k_val]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr_lt])]
        exact hna
      · let k_val := i.val / U.length * U.length + U.length + r
        have hk_lt_j : k_val < j.val := by
          have hqi1 : j.val / U.length = i.val / U.length + 1 := by
            rw [← heq_len, Nat.add_div_right _ hL]
          have hmod_eq : j.val % U.length = i.val % U.length := by
            rw [← heq_len, Nat.add_mod_right]
          rw [hqi1, Nat.succ_mul] at hdiv_j; change _ < j.val; omega
        refine ⟨⟨k_val, lt_trans hk_lt_j hj⟩, by change i.val < k_val; omega, hk_lt_j, ?_⟩
        change ¬ Γ.Adj ((replicateWord n U)[i.val]'hi).1
          ((replicateWord n U)[k_val]'(lt_trans hk_lt_j hj)).1
        rw [hfst_i, hget_rep (lt_trans hk_lt_j hj) hr_lt (by
          dsimp [k_val]; rw [add_assoc, Nat.mul_add_mod_self_right, Nat.add_mod_left,
            Nat.mod_eq_of_lt hr_lt])]
        exact hna
    · have hlt_len : j.val < i.val + U.length := by omega
      rcases eq_or_lt_of_le hqi_le with hq_eq | hq_lt
      · have hmod_lt : i.val % U.length < j.val % U.length := by
          rw [hq_eq] at hdiv_i; change i.val < j.val at hij; omega
        have hU_red := hU.1
        rw [isReducedSyllableWord_iff] at hU_red
        obtain ⟨k', hik', hkj', hna'⟩ := hU_red ⟨i.val % U.length, hmod_i⟩
          ⟨j.val % U.length, hmod_j⟩ hmod_lt (hfst_i.symm.trans (hv.trans hfst_j))
        let k_val := i.val / U.length * U.length + k'.val
        change i.val % U.length < k'.val at hik'; change k'.val < j.val % U.length at hkj'
        have hk_lt_j : k_val < j.val := by dsimp [k_val]; rw [← hdiv_j, ← hq_eq]; omega
        refine ⟨⟨k_val, lt_trans hk_lt_j hj⟩, by change i.val < k_val; omega, hk_lt_j, ?_⟩
        change ¬ Γ.Adj ((replicateWord n U)[i.val]'hi).1
          ((replicateWord n U)[k_val]'(lt_trans hk_lt_j hj)).1
        rw [hfst_i, hget_rep (lt_trans hk_lt_j hj) k'.isLt
          (by dsimp [k_val]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt k'.isLt])]
        exact hna'
      · have hqi1 : j.val / U.length = i.val / U.length + 1 := by
          by_contra hne
          have hge2 : i.val / U.length + 2 ≤ j.val / U.length := by omega
          have hmul := Nat.mul_le_mul_right U.length hge2
          rw [Nat.add_mul] at hmul; omega
        have hdiv_j' : i.val / U.length * U.length + U.length + j.val % U.length = j.val := by
          rw [hqi1, Nat.succ_mul] at hdiv_j; exact hdiv_j
        have hmod_lt : j.val % U.length < i.val % U.length := by omega
        by_contra! hall
        have hv' : ((replicateWord n U)[i.val]'hi).1 = ((replicateWord n U)[j.val]'hj).1 := hv
        have hfront : ∀ t ∈ U.take (j.val % U.length), Γ.Adj
            (U[j.val % U.length]'hmod_j).1 t.1 := by
          intro t ht; obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp ht
          have hr_j : r < j.val % U.length := by
            simpa [List.length_take, Nat.min_eq_left hmod_j.le] using hr
          have hr_U : r < U.length := lt_trans hr_j hmod_j
          let k_val := i.val / U.length * U.length + U.length + r
          have hk_lt : k_val < j.val := by dsimp [k_val]; rw [← hdiv_j']; omega
          have hi_lt : i.val < k_val := by
            conv_lhs => rw [← hdiv_i]
            dsimp [k_val]; omega
          have hadj := hall ⟨k_val, lt_trans hk_lt hj⟩ hi_lt hk_lt
          change Γ.Adj ((replicateWord n U)[i.val]'hi).1
            ((replicateWord n U)[k_val]'(lt_trans hk_lt hj)).1 at hadj
          rw [hv', hfst_j, hget_rep (lt_trans hk_lt hj) hr_U (by
            dsimp [k_val]; rw [add_assoc, Nat.mul_add_mod_self_right, Nat.add_mod_left,
              Nat.mod_eq_of_lt hr_U])] at hadj
          simpa [List.getElem_take] using hadj
        have hback : ∀ t ∈ U.drop (i.val % U.length + 1),
            Γ.Adj (U[i.val % U.length]'hmod_i).1 t.1 := by
          intro t ht; obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp ht
          have hr_lt : i.val % U.length + 1 + r < U.length := by
            simp only [List.length_drop] at hr; omega
          let k_val := i.val / U.length * U.length + (i.val % U.length + 1 + r)
          have hk_lt : k_val < j.val := by dsimp [k_val]; rw [← hdiv_j']; omega
          have hi_lt : i.val < k_val := by
            conv_lhs => rw [← hdiv_i]
            dsimp [k_val]; omega
          have hadj := hall ⟨k_val, lt_trans hk_lt hj⟩ hi_lt hk_lt
          change Γ.Adj ((replicateWord n U)[i.val]'hi).1
            ((replicateWord n U)[k_val]'(lt_trans hk_lt hj)).1 at hadj
          rw [hfst_i, hget_rep (lt_trans hk_lt hj) hr_lt
            (by dsimp [k_val]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr_lt])] at hadj
          rw [← hget, List.getElem_drop]; exact hadj
        let a := U[j.val % U.length]'hmod_j; let b := U[i.val % U.length]'hmod_i
        let A := U.take (j.val % U.length)
        let B := (U.drop (j.val % U.length + 1)).take (i.val % U.length - (j.val % U.length + 1))
        let C := U.drop (i.val % U.length + 1)
        have hU_eq : U = A ++ a :: (B ++ b :: C) := by
          have h1 := (List.take_append_drop (j.val % U.length) U).symm
          rw [← List.cons_getElem_drop_succ (h := hmod_j)] at h1
          have h2 := (List.take_append_drop (i.val % U.length - (j.val % U.length + 1))
            (U.drop (j.val % U.length + 1))).symm
          have hdrop : (U.drop (j.val % U.length + 1)).drop
              (i.val % U.length - (j.val % U.length + 1)) = b :: C := by
            rw [List.drop_drop, show j.val % U.length + 1 +
                (i.val % U.length - (j.val % U.length + 1)) = i.val % U.length by omega]
            exact (List.cons_getElem_drop_succ (h := hmod_i)).symm
          rw [hdrop] at h2; rw [h1, h2]
        have hsh₁ : SyllableShuffleEquiv Γ U (a :: (A ++ B ++ b :: C)) := by
          rw [hU_eq]; simpa [List.append_assoc] using
            (SyllableShuffleEquiv.cons_append_of_adj a (B ++ b :: C) hfront).symm
        have hsh₂ : SyllableShuffleEquiv Γ (a :: (A ++ B ++ b :: C))
            (a :: (A ++ B ++ C) ++ [b]) := by
          simpa [List.append_assoc] using SyllableShuffleEquiv.cons a
            (SyllableShuffleEquiv.append_left (A ++ B) (SyllableShuffleEquiv.cons_append_of_adj b []
              (by simpa using hback)))
        exact hU.2 _ (hsh₁.trans hsh₂) a b (A ++ B ++ C) rfl (by
          simpa [a, b] using hfst_j.symm.trans (hv.symm.trans hfst_i))

private lemma nodup_map_fst_of_adj {Γ : SimpleGraph V} :
    ∀ L : List (Syllable V), IsReducedSyllableWord Γ L →
      (∀ s ∈ L, ∀ t ∈ L, s.1 ≠ t.1 → Γ.Adj s.1 t.1) → (L.map Prod.fst).Nodup
  | [], _, _ => List.nodup_nil
  | s :: L, hred, hadj => by
    refine List.nodup_cons.mpr ⟨?_, nodup_map_fst_of_adj L (isReducedSyllableWord_tail hred)
      fun a ha b hb ↦ hadj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)⟩
    intro hmem
    obtain ⟨t, htL, htv⟩ := List.mem_map.mp hmem
    obtain ⟨pre, t', suf, rfl, ht', hpre⟩ :
        ∃ pre t' suf, L = pre ++ t' :: suf ∧ t'.1 = s.1 ∧ ∀ a ∈ pre, a.1 ≠ s.1 := by
      classical
      have hex : ∃ idx : ℕ, ∃ h : idx < L.length, (L[idx]'h).1 = s.1 := by
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp htL
        exact ⟨k, hk, htv⟩
      let q := Nat.find hex
      obtain ⟨hq_lt, hq_v⟩ := Nat.find_spec hex
      refine ⟨L.take q, L[q]'hq_lt, L.drop (q + 1), ?_, hq_v, fun a ha heq ↦ ?_⟩
      · have htake := List.take_append_drop q L
        rw [← List.cons_getElem_drop_succ (h := hq_lt)] at htake
        exact htake.symm
      · obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp ha
        have hr_lt : r < q := lt_of_lt_of_le hr (List.length_take_le _ _)
        exact Nat.find_min hex hr_lt ⟨lt_trans hr_lt hq_lt, by simpa [List.getElem_take] using heq⟩
    have hsh : SyllableShuffleEquiv Γ (pre ++ t' :: suf) (t' :: (pre ++ suf)) :=
      (SyllableShuffleEquiv.cons_append_of_adj t' suf fun a ha ↦ by
        rw [ht']
        exact hadj s List.mem_cons_self a (by simp [ha]) (hpre a ha).symm).symm
    exact (isReducedSyllableWord_cons_iff.mp hred).2 ⟨t', pre ++ suf, ht', hsh⟩

private lemma exists_central_split_of_isCyclicallyReduced {Γ : SimpleGraph V}
    {W : List (Syllable V)} (hW : IsCyclicallyReducedSyllableWord Γ W) :
    ∃ W_iso W_core : List (Syllable V),
      SyllableShuffleEquiv Γ W (W_iso ++ W_core) ∧
      IsCyclicallyReducedSyllableWord Γ W_iso ∧
      IsCyclicallyReducedSyllableWord Γ W_core ∧
      (∀ s ∈ W_iso, ∀ t ∈ W_iso, s.1 ≠ t.1 → Γ.Adj s.1 t.1) ∧
      (∀ s ∈ W_iso, ∀ t ∈ W_core, Γ.Adj s.1 t.1) ∧
      (∀ s ∈ W_core, ∃ t ∈ W_core, t.1 ≠ s.1 ∧ ¬ Γ.Adj s.1 t.1) ∧
      (W_iso.map Prod.fst).Nodup := by
  classical
  let p : Syllable V → Bool := fun s ↦ decide (∀ t ∈ W, t.1 ≠ s.1 → Γ.Adj s.1 t.1)
  let W_iso := W.filter p
  let W_core := W.filter fun x ↦ !p x
  have hadj_cross : ∀ s ∈ W, ∀ t ∈ W, p s = true → p t = false → Γ.Adj s.1 t.1 := by
    intro s hs t ht hps hpt
    have hne : t.1 ≠ s.1 := fun heq ↦ by
      have hps' : ∀ u ∈ W, u.1 ≠ s.1 → Γ.Adj s.1 u.1 := of_decide_eq_true hps
      have hpt' : p t = true := decide_eq_true (fun u hu hne' ↦ heq ▸ hps' u hu (heq ▸ hne'))
      simp [hpt'] at hpt
    exact of_decide_eq_true hps t ht hne
  have hsh := SyllableShuffleEquiv.filter_append p W hadj_cross
  have hcyc_both := isCyclicallyReducedSyllableWord_split
    ((hsh.isCyclicallyReducedSyllableWord_iff).mp hW) fun a ha b hb ↦
    hadj_cross a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1
      (List.mem_filter.mp ha).2 (Bool.eq_false_of_not_eq_true <| by
        simpa using (List.mem_filter.mp hb).2)
  have hiso_adj : ∀ s ∈ W_iso, ∀ t ∈ W_iso, s.1 ≠ t.1 → Γ.Adj s.1 t.1 := fun s hs t ht hne ↦
    of_decide_eq_true (List.mem_filter.mp hs).2 t (List.mem_filter.mp ht).1 hne.symm
  refine ⟨W_iso, W_core, hsh, hcyc_both.1, hcyc_both.2, hiso_adj,
    fun s hs t ht ↦ hadj_cross s (List.mem_filter.mp hs).1 t (List.mem_filter.mp ht).1
      (List.mem_filter.mp hs).2 (by simpa using (List.mem_filter.mp ht).2),
    fun s hs ↦ ?_, nodup_map_fst_of_adj W_iso hcyc_both.1.1 hiso_adj⟩
  have hsf : ¬ (∀ t ∈ W, t.1 ≠ s.1 → Γ.Adj s.1 t.1) := by
    simpa [p] using (List.mem_filter.mp hs).2
  push Not at hsf
  obtain ⟨t, htW, hne, hna⟩ := hsf
  refine ⟨t, List.mem_filter.mpr ⟨htW, ?_⟩, hne, hna⟩
  simp only [Bool.not_eq_true', p, decide_eq_false_iff_not]
  exact fun hall ↦ hna (hall s (List.mem_filter.mp hs).1 hne.symm).symm

/-- Evaluations of two syllable words whose vertices are pairwise adjacent commute. -/
theorem commute_evalSyllableWord_of_adj {Γ : SimpleGraph V} {A B : List (Syllable V)}
    (hadj : ∀ a ∈ A, ∀ b ∈ B, Γ.Adj a.1 b.1) :
    Commute (evalSyllableWord Γ A) (evalSyllableWord Γ B) := by
  induction A with
  | nil => simp
  | cons a A ih =>
    rw [evalSyllableWord_cons]
    refine Commute.mul_left ?_ (ih fun x hx y hy ↦ hadj x (List.mem_cons_of_mem _ hx) y hy)
    clear ih
    induction B with
    | nil => simp
    | cons b B ihB =>
      rw [evalSyllableWord_cons]
      exact Commute.mul_right ((Γ.commute_raagGen_of_adj
        (hadj a List.mem_cons_self b List.mem_cons_self)).zpow_zpow _ _)
        (ihB fun x hx y hy ↦ hadj x hx y (List.mem_cons_of_mem _ hy))

private lemma evalSyllableWord_scale_of_adj {Γ : SimpleGraph V} {n : ℕ} (hn : n ≠ 0) :
    ∀ L : List (Syllable V), (∀ s ∈ L, ∀ t ∈ L, s.1 ≠ t.1 → Γ.Adj s.1 t.1) →
      evalSyllableWord Γ (L.map fun s ↦ (s.1, ⟨(n : ℤ) * s.2.val,
        mul_ne_zero (Int.natCast_ne_zero.mpr hn) s.2.property⟩)) = evalSyllableWord Γ L ^ n
  | [], _ => by simp
  | a :: L, hL => by
    have ih := evalSyllableWord_scale_of_adj hn L fun s hs t ht ↦
      hL s (List.mem_cons_of_mem _ hs) t (List.mem_cons_of_mem _ ht)
    have hcomm_L : ∀ b ∈ L, a.1 ≠ b.1 → Γ.Adj a.1 b.1 := fun b hb ↦
      hL a List.mem_cons_self b (List.mem_cons_of_mem _ hb)
    have hcomm : Commute (Γ.raagGen a.1 ^ a.2.val) (evalSyllableWord Γ L) := by
      clear ih
      induction L with
      | nil => simp
      | cons b L' ihL =>
        rw [evalSyllableWord_cons]
        refine Commute.mul_right ?_ (ihL
          (fun s hs t ht ↦ hL s
            ((List.mem_cons.mp hs).elim (· ▸ List.mem_cons_self)
              fun hs' ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs'))
            t ((List.mem_cons.mp ht).elim (· ▸ List.mem_cons_self)
              fun ht' ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht')))
          fun c hc ↦ hcomm_L c (List.mem_cons_of_mem _ hc))
        rcases eq_or_ne a.1 b.1 with heq | hne
        · rw [heq]; exact (Commute.refl _).zpow_zpow _ _
        · exact (Γ.commute_raagGen_of_adj (hcomm_L b List.mem_cons_self hne)).zpow_zpow _ _
    rw [List.map_cons, evalSyllableWord_cons, ih, evalSyllableWord_cons, hcomm.mul_pow]
    dsimp only
    rw [mul_comm (n : ℤ) a.2.val, zpow_mul, zpow_natCast]

private lemma isReducedSyllableWord_append_of_adj {Γ : SimpleGraph V} {A B : List (Syllable V)}
    (hA : IsReducedSyllableWord Γ A) (hB : IsReducedSyllableWord Γ B)
    (hadj : ∀ a ∈ A, ∀ b ∈ B, Γ.Adj a.1 b.1) :
    IsReducedSyllableWord Γ (A ++ B) := by
  rw [isReducedSyllableWord_iff] at hA hB ⊢
  intro i j hij hv
  by_cases hi : i.val < A.length
  · by_cases hj : j.val < A.length
    · obtain ⟨k, hik, hkj, hna⟩ := hA ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
        (by simpa [List.getElem_append_left hi, List.getElem_append_left hj] using hv)
      exact ⟨⟨k.val, Nat.lt_of_lt_of_le k.isLt (by simp)⟩, hik, hkj,
        by simpa [List.getElem_append_left hi,
          List.getElem_append_left (Nat.lt_trans hkj hj)] using hna⟩
    · have hj_ge : A.length ≤ j.val := Nat.le_of_not_lt hj
      have hj_lt : j.val - A.length < B.length := by
        have := j.isLt; simp only [List.length_append] at this; omega
      have h1 := hadj _ (List.getElem_mem hi) _ (List.getElem_mem hj_lt)
      change (A ++ B)[i.val].1 = (A ++ B)[j.val].1 at hv
      rw [List.getElem_append_left hi, List.getElem_append_right hj_ge] at hv
      exact absurd (hv ▸ h1) (Γ.loopless.irrefl _)
  · have hi_ge : A.length ≤ i.val := Nat.le_of_not_lt hi
    have hj_ge : A.length ≤ j.val := le_trans hi_ge (le_of_lt hij)
    have hj' : j.val - A.length < B.length := by
      have := j.isLt; simp only [List.length_append] at this; omega
    have hi' : i.val - A.length < B.length := by
      have := i.isLt; simp only [List.length_append] at this; omega
    have hv' : (B[i.val - A.length]'hi').1 = (B[j.val - A.length]'hj').1 := by
      change (A ++ B)[i.val].1 = (A ++ B)[j.val].1 at hv
      simpa [List.getElem_append_right hi_ge, List.getElem_append_right hj_ge] using hv
    obtain ⟨k, hik, hkj, hna⟩ := hB ⟨i.val - A.length, hi'⟩ ⟨j.val - A.length, hj'⟩
      (Fin.mk_lt_mk.mpr (by omega)) hv'
    change i.val - A.length < k.val at hik
    change k.val < j.val - A.length at hkj
    refine ⟨⟨A.length + k.val, by simp only [List.length_append]; omega⟩,
      Fin.mk_lt_mk.mpr (by omega), Fin.mk_lt_mk.mpr (by omega), ?_⟩
    change ¬ Γ.Adj (A ++ B)[i.val].1 (A ++ B)[A.length + k.val].1
    simpa [List.getElem_append_right hi_ge,
      List.getElem_append_right (by omega : A.length ≤ A.length + k.val)] using hna

private lemma isCyclicallyReduced_pow_aux {Γ : SimpleGraph V} {g : Γ.RightAngledArtinGroup}
    (hg : IsCyclicallyReduced Γ g) {n : ℕ} (hn : 1 ≤ n) :
    IsCyclicallyReduced Γ (g ^ n) ∧ support (g ^ n) = support g ∧
      ∃ a b : ℕ, syllableLength g = a + b ∧ syllableLength (g ^ n) = a + n * b ∧
        (a = 0 ↔ ∀ u ∈ support g, ∃ v ∈ support g, u ≠ v ∧ ¬ Γ.Adj u v) := by
  classical
  obtain ⟨W, hW, rfl⟩ := hg
  obtain ⟨W_iso, W_core, hsh, _, hcore_cyc, hiso_adj, hcross_adj, hcore_noiso, hiso_nodup⟩ :=
    exists_central_split_of_isCyclicallyReduced hW
  let W_iso_n : List (Syllable V) :=
    W_iso.map fun s ↦ (s.1, ⟨(n : ℤ) * s.2.val, mul_ne_zero (Int.natCast_ne_zero.mpr (by omega))
      s.2.property⟩)
  let W_core_n := replicateWord n W_core
  have heval_iso : evalSyllableWord Γ W_iso_n = evalSyllableWord Γ W_iso ^ n :=
    evalSyllableWord_scale_of_adj (by omega) W_iso hiso_adj
  have hcomm_iso_core : Commute (evalSyllableWord Γ W_iso) (evalSyllableWord Γ W_core) :=
    commute_evalSyllableWord_of_adj hcross_adj
  have heval_full : evalSyllableWord Γ (W_iso_n ++ W_core_n) = evalSyllableWord Γ W ^ n := by
    rw [evalSyllableWord_append, heval_iso, evalSyllableWord_replicateWord, hsh.evalSyllableWord_eq,
      evalSyllableWord_append, hcomm_iso_core.mul_pow]
  have hdisj : ∀ s ∈ W_iso_n, ∀ t ∈ W_core_n, Γ.Adj s.1 t.1 := by
    intro s hs t ht
    obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
    obtain ⟨U₀, hU₀, htU⟩ := List.mem_flatten.mp ht
    rw [List.mem_replicate] at hU₀
    exact hcross_adj s₀ hs₀ t (hU₀.2 ▸ htU)
  have hred_iso_n : IsReducedSyllableWord Γ W_iso_n :=
    IsReducedSyllableWord.of_map_fst_eq (by simp [W_iso_n, Function.comp_def])
      ((hsh.isReducedSyllableWord_iff).mp hW.1 |> IsReducedSyllableWord.of_prefix ⟨W_core, rfl⟩)
  have hred_core_n : IsReducedSyllableWord Γ W_core_n :=
    isReducedSyllableWord_replicateWord hcore_cyc hcore_noiso n
  have hred_full : IsReducedSyllableWord Γ (W_iso_n ++ W_core_n) :=
    isReducedSyllableWord_append_of_adj hred_iso_n hred_core_n hdisj
  have hcyc_core_n : IsCyclicallyReducedSyllableWord Γ W_core_n := by
    have h2n : IsReducedSyllableWord Γ (W_core_n ++ W_core_n) := by
      have hrep : W_core_n ++ W_core_n = replicateWord (n + n) W_core := by
        dsimp [W_core_n, replicateWord]
        rw [← List.flatten_append, ← List.replicate_add]
      rw [hrep]
      exact isReducedSyllableWord_replicateWord hcore_cyc hcore_noiso (n + n)
    exact isCyclicallyReducedSyllableWord_of_append_self h2n
  have hcyc_full : IsCyclicallyReducedSyllableWord Γ (W_iso_n ++ W_core_n) := by
    refine ⟨hred_full, fun W' hsh' s t M hW' hst ↦ ?_⟩
    have hperm := hsh'.perm
    have h2 : 2 ≤ (W_iso_n ++ W_core_n).countP (fun x ↦ decide (x.1 = s.1)) := by
      have hp := hperm.countP_eq (fun x ↦ decide (x.1 = s.1))
      rw [hp, hW', List.cons_append]
      simp only [List.countP_cons, List.countP_append, List.countP_nil, hst, decide_true, ite_true]
      omega
    have hs_not_iso : ∀ x ∈ W_iso_n, x.1 ≠ s.1 := by
      intro x hx heq
      have hcore0 : W_core_n.countP (fun z ↦ decide (z.1 = x.1)) = 0 :=
        List.countP_eq_zero.mpr fun y hy ↦ by
          simp only [decide_eq_true_eq]
          exact fun hyx ↦ (Γ.loopless.irrefl x.1) (hyx ▸ hdisj x hx y hy)
      have hiso1 : W_iso_n.countP (fun z ↦ decide (z.1 = x.1)) = 1 := by
        have hnodup : (W_iso_n.map Prod.fst).Nodup := by
          simpa [W_iso_n, Function.comp_def] using hiso_nodup
        have hcnt := List.count_eq_one_of_mem hnodup (List.mem_map_of_mem hx)
        rw [List.count_eq_countP, List.countP_map] at hcnt
        rw [← hcnt]
        congr 1
      have hcnt1 : (W_iso_n ++ W_core_n).countP (fun z ↦ decide (z.1 = x.1)) = 1 := by
        rw [List.countP_append, hiso1, hcore0]
      rw [heq] at hcnt1; omega
    let q : V → Bool := fun v ↦ decide (∀ x ∈ W_iso_n, x.1 ≠ v)
    have hq_filt := syllableShuffleEquiv_filter_fst q hsh'
    have h_iso_filt : W_iso_n.filter (fun z ↦ q z.1) = [] := by
      rw [List.filter_eq_nil_iff]; intro z hz
      simp only [q, decide_eq_true_eq, not_forall, not_not]
      exact ⟨z, hz, rfl⟩
    have h_core_filt : W_core_n.filter (fun z ↦ q z.1) = W_core_n := by
      rw [List.filter_eq_self]; intro z hz; simp only [q, decide_eq_true_eq]
      intro x hx hxz; exact (Γ.loopless.irrefl x.1) (hxz ▸ hdisj x hx z hz)
    have hqs : q s.1 = true := decide_eq_true (fun x hx hxs ↦ hs_not_iso x hx hxs)
    have hqt : q t.1 = true := decide_eq_true (hst ▸ fun x hx hxs ↦ hs_not_iso x hx hxs)
    rw [List.filter_append, h_iso_filt, h_core_filt, List.nil_append, hW', List.cons_append]
      at hq_filt
    simp only [List.filter_cons, hqs, hqt, ite_true, List.filter_append, List.filter_nil]
      at hq_filt
    exact hcyc_core_n.2 _ hq_filt s t (M.filter fun z ↦ q z.1) rfl hst
  have hsupp : support (evalSyllableWord Γ W ^ n) = support (evalSyllableWord Γ W) := by
    ext v
    rw [← heval_full, mem_support_evalSyllableWord_of_isReducedSyllableWord hred_full,
      hsh.evalSyllableWord_eq, mem_support_evalSyllableWord_of_isReducedSyllableWord
        ((hsh.isReducedSyllableWord_iff).mp hW.1)]
    refine ⟨?_, ?_⟩
    · rintro ⟨s, hs, rfl⟩
      rcases List.mem_append.mp hs with hs | hs
      · obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
        exact ⟨s₀, List.mem_append_left _ hs₀, rfl⟩
      · obtain ⟨U₀, hU₀, htU⟩ := List.mem_flatten.mp hs
        rw [List.mem_replicate] at hU₀
        exact ⟨s, List.mem_append_right _ (hU₀.2 ▸ htU), rfl⟩
    · rintro ⟨s, hs, rfl⟩
      rcases List.mem_append.mp hs with hs | hs
      · exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem hs), rfl⟩
      · refine ⟨s, List.mem_append_right _ (List.mem_flatten.mpr ⟨W_core, ?_, hs⟩), rfl⟩
        exact List.mem_replicate.mpr ⟨by omega, rfl⟩
  refine ⟨⟨_, hcyc_full, heval_full⟩, hsupp, W_iso.length, W_core.length, ?_, ?_, ?_⟩
  · rw [syllableLength_evalSyllableWord_of_isReducedSyllableWord hW.1,
      hsh.length_eq, List.length_append]
  · rw [← heval_full, syllableLength_evalSyllableWord_of_isReducedSyllableWord hred_full,
      List.length_append, List.length_map, replicateWord_length]
  · refine ⟨fun h0 u hu ↦ ?_, fun hall ↦ ?_⟩
    · have hiso_nil : W_iso = [] := List.length_eq_zero_iff.mp h0
      rw [hsh.evalSyllableWord_eq, hiso_nil, List.nil_append] at hu ⊢
      obtain ⟨s, hs, rfl⟩ := (mem_support_evalSyllableWord_of_isReducedSyllableWord
        (by simpa [hiso_nil] using (hsh.isReducedSyllableWord_iff).mp hW.1)).mp hu
      obtain ⟨t, ht, hne, hna⟩ := hcore_noiso s hs
      refine ⟨t.1, ?_, hne.symm, hna⟩
      rw [mem_support_evalSyllableWord_of_isReducedSyllableWord
        (by simpa [hiso_nil] using (hsh.isReducedSyllableWord_iff).mp hW.1)]
      exact ⟨t, ht, rfl⟩
    · by_contra! hne
      obtain ⟨s, hs⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero hne)
      have hs_supp : s.1 ∈ support (evalSyllableWord Γ W) := by
        rw [hsh.evalSyllableWord_eq, mem_support_evalSyllableWord_of_isReducedSyllableWord
          ((hsh.isReducedSyllableWord_iff).mp hW.1)]
        exact ⟨s, List.mem_append_left _ hs, rfl⟩
      obtain ⟨v, hv_supp, huv, hna⟩ := hall s.1 hs_supp
      rw [hsh.evalSyllableWord_eq, mem_support_evalSyllableWord_of_isReducedSyllableWord
        ((hsh.isReducedSyllableWord_iff).mp hW.1)] at hv_supp
      obtain ⟨t, ht, rfl⟩ := hv_supp
      rcases List.mem_append.mp ht with ht | ht
      · exact hna (hiso_adj s hs t ht huv)
      · exact hna (hcross_adj s hs t ht)

/-- Positive powers of a cyclically reduced element are cyclically reduced. -/
theorem IsCyclicallyReduced.pow {Γ : SimpleGraph V} {g : Γ.RightAngledArtinGroup}
    (hg : IsCyclicallyReduced Γ g) (n : ℕ) : IsCyclicallyReduced Γ (g ^ n) := by
  rcases n with _ | n
  · simp
  · exact (isCyclicallyReduced_pow_aux hg (Nat.succ_pos n)).1

/-- Arbitrary integer powers of a cyclically reduced element are cyclically reduced. -/
theorem IsCyclicallyReduced.zpow {Γ : SimpleGraph V} {g : Γ.RightAngledArtinGroup}
    (hg : IsCyclicallyReduced Γ g) (k : ℤ) : IsCyclicallyReduced Γ (g ^ k) := by
  cases k with
  | ofNat n => simpa using hg.pow n
  | negSucc n => simpa [zpow_negSucc] using isCyclicallyReduced_inv_iff.mpr (hg.pow (n + 1))

/-- Positive powers of a cyclically reduced element preserve `support`. -/
theorem IsCyclicallyReduced.support_pow {Γ : SimpleGraph V} {g : Γ.RightAngledArtinGroup}
    (hg : IsCyclicallyReduced Γ g) {n : ℕ} (hn : n ≠ 0) : support (g ^ n) = support g :=
  (isCyclicallyReduced_pow_aux hg (Nat.pos_of_ne_zero hn)).2.1

/-- Nonzero integer powers of a cyclically reduced element preserve `support`. -/
theorem IsCyclicallyReduced.support_zpow {Γ : SimpleGraph V} {g : Γ.RightAngledArtinGroup}
    (hg : IsCyclicallyReduced Γ g) {k : ℤ} (hk : k ≠ 0) : support (g ^ k) = support g := by
  cases k with
  | ofNat n =>
    have hn : n ≠ 0 := fun h ↦ hk (by simp [h])
    simpa using hg.support_pow hn
  | negSucc n =>
    simpa [zpow_negSucc] using hg.support_pow (Nat.succ_ne_zero n)

/-- For a cyclically reduced element `g`, `syllableLength (g ^ n) = n * syllableLength g` holds for
all `n ≥ 1` iff `(Γᶜ).induce (support g : Set V)` has no isolated vertices. -/
theorem IsCyclicallyReduced.syllableLength_pow_eq_mul_iff {Γ : SimpleGraph V}
    {g : Γ.RightAngledArtinGroup} (hg : IsCyclicallyReduced Γ g) :
    (∀ n : ℕ, 1 ≤ n → syllableLength (g ^ n) = n * syllableLength g) ↔
      ∀ u ∈ support g, ∃ v ∈ support g, u ≠ v ∧ ¬ Γ.Adj u v := by
  refine ⟨fun hall ↦ ?_, fun hno n hn ↦ ?_⟩
  · obtain ⟨_, _, a, b, hlen, hlen2, hiff⟩ := isCyclicallyReduced_pow_aux hg (by omega : 1 ≤ 2)
    have h2 := hall 2 (by omega)
    rw [hlen, hlen2] at h2
    exact hiff.mp (by omega)
  · obtain ⟨_, _, a, b, hlen, hlenn, hiff⟩ := isCyclicallyReduced_pow_aux hg hn
    have ha0 := hiff.mpr hno
    rw [hlenn, hlen, ha0, zero_add, zero_add]

/-- If `g` is cyclically reduced with `(Γᶜ).induce (support g : Set V)` connected and
`2 ≤ (support g).card`, then `syllableLength (g ^ n) = n * syllableLength g` for all `1 ≤ n`. -/
theorem IsCyclicallyReduced.syllableLength_pow {Γ : SimpleGraph V} {g : Γ.RightAngledArtinGroup}
    (hg : IsCyclicallyReduced Γ g)
    (hconn : ((Γᶜ).induce (support g : Set V)).Connected)
    (hcard : 2 ≤ (support g).card) {n : ℕ} (hn : 1 ≤ n) :
    syllableLength (g ^ n) = n * syllableLength g := by
  refine hg.syllableLength_pow_eq_mul_iff.mpr (fun u hu ↦ ?_) n hn
  have h1lt : 1 < (support g).card := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1lt
  have hnt : Nontrivial (support g : Set V) :=
    ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, fun heq ↦ hxy (congrArg Subtype.val heq)⟩⟩
  obtain ⟨⟨v, hv⟩, hne, hadj⟩ := hconn.preconnected.exists_adj_of_nontrivial ⟨u, hu⟩
  exact ⟨v, hv, hne, hadj⟩

/-- If `W₀` is cyclically `Γ`-reduced and `s` can be shuffled to the front of a `Γ`-reduced word
`Wn` evaluating to `(evalSyllableWord Γ W₀) ^ n` (`n ≥ 1`), then either `s.1` is adjacent to
every other vertex of `W₀`, or `s` can already be shuffled to the front of `W₀`. -/
theorem IsCyclicallyReducedSyllableWord.shuffle_cons_of_pow {Γ : SimpleGraph V}
    {W₀ Wn : List (Syllable V)} (hW₀ : IsCyclicallyReducedSyllableWord Γ W₀)
    (hWn : IsReducedSyllableWord Γ Wn) {n : ℕ} (hn : 1 ≤ n)
    (heval : evalSyllableWord Γ Wn = evalSyllableWord Γ W₀ ^ n)
    {s : Syllable V} {M : List (Syllable V)} (hsh : SyllableShuffleEquiv Γ Wn (s :: M))
    (hno : ∃ w ∈ W₀, w.1 ≠ s.1 ∧ ¬ Γ.Adj s.1 w.1) :
    ∃ M₀, SyllableShuffleEquiv Γ W₀ (s :: M₀) := by
  classical
  obtain ⟨W_iso, W_core, hsh₀, _, hcore_cyc, hiso_adj, hcross_adj, hcore_noiso, _⟩ :=
    exists_central_split_of_isCyclicallyReduced hW₀
  let W_iso_n : List (Syllable V) :=
    W_iso.map fun x ↦ (x.1, ⟨(n : ℤ) * x.2.val, mul_ne_zero (Int.natCast_ne_zero.mpr (by omega))
      x.2.property⟩)
  let W_core_n := replicateWord n W_core
  have heval_full : evalSyllableWord Γ (W_iso_n ++ W_core_n) = evalSyllableWord Γ W₀ ^ n := by
    rw [evalSyllableWord_append, evalSyllableWord_scale_of_adj (by omega) W_iso hiso_adj,
      evalSyllableWord_replicateWord, hsh₀.evalSyllableWord_eq, evalSyllableWord_append,
      (commute_evalSyllableWord_of_adj hcross_adj).mul_pow]
  have hdisj : ∀ a ∈ W_iso_n, ∀ b ∈ W_core_n, Γ.Adj a.1 b.1 := by
    intro a ha b hb
    obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
    obtain ⟨U₀, hU₀, hbU⟩ := List.mem_flatten.mp hb
    rw [List.mem_replicate] at hU₀
    exact hcross_adj a₀ ha₀ b (hU₀.2 ▸ hbU)
  have hred_full : IsReducedSyllableWord Γ (W_iso_n ++ W_core_n) :=
    isReducedSyllableWord_append_of_adj
      (IsReducedSyllableWord.of_map_fst_eq (by simp [W_iso_n, Function.comp_def])
        (((hsh₀.isReducedSyllableWord_iff).mp hW₀.1).of_prefix ⟨W_core, rfl⟩))
      (isReducedSyllableWord_replicateWord hcore_cyc hcore_noiso n) hdisj
  have hsh_eq : SyllableShuffleEquiv Γ (W_iso_n ++ W_core_n) Wn :=
    (evalSyllableWord_eq_evalSyllableWord_iff hred_full hWn).mp (heval_full.trans heval.symm)
  obtain ⟨pre, suf, heq, hpre, _⟩ := SyllableShuffleEquiv.cons_iff.mp (hsh.symm.trans hsh_eq.symm)
  obtain ⟨w, hwW₀, hws, hna⟩ := hno
  have hw_split : w ∈ W_iso ∨ w ∈ W_core :=
    List.mem_append.mp (hsh₀.perm.mem_iff.mp hwW₀)
  have hiso_le : W_iso_n.length ≤ pre.length := by
    by_contra hlt
    have hlt' : pre.length < W_iso_n.length := Nat.lt_of_not_le hlt
    have hs_iso : s ∈ W_iso_n := by
      have h1 := congrArg (fun L : List (Syllable V) ↦ L[pre.length]?) heq
      rw [List.getElem?_append_left hlt', List.getElem?_append_right le_rfl] at h1
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq,
        List.getElem?_eq_getElem hlt'] at h1
      exact h1 ▸ List.getElem_mem hlt'
    obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs_iso
    rcases hw_split with hw | hw
    · exact hna (hiso_adj s₀ hs₀ w hw hws.symm)
    · exact hna (hcross_adj s₀ hs₀ w hw)
  let pre₁ := pre.drop W_iso_n.length
  have hpre_eq : pre = W_iso_n ++ pre₁ := by
    have htake := congrArg (List.take W_iso_n.length) heq
    rw [List.take_append_of_le_length le_rfl, List.take_length,
      List.take_append_of_le_length hiso_le] at htake
    exact (List.take_append_drop W_iso_n.length pre).symm.trans (by rw [← htake])
  have hcore_eq : W_core_n = pre₁ ++ s :: suf := by
    have hdrop := congrArg (List.drop W_iso_n.length) heq
    rw [List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append, hpre_eq,
      List.append_assoc, List.drop_append_of_le_length le_rfl, List.drop_length,
      List.nil_append] at hdrop
    exact hdrop
  have hs_core : s ∈ W_core := by
    have hs_mem : s ∈ W_core_n := by rw [hcore_eq]; simp
    obtain ⟨U₀, hU₀, hsU⟩ := List.mem_flatten.mp hs_mem
    rw [List.mem_replicate] at hU₀
    exact hU₀.2 ▸ hsU
  have hw_core : w ∈ W_core := hw_split.resolve_left fun hw ↦ hna (hcross_adj w hw s hs_core).symm
  have hcore_split : W_core_n = W_core ++ replicateWord (n - 1) W_core := by
    dsimp [W_core_n, replicateWord]
    conv_lhs => rw [show n = 1 + (n - 1) by omega]
    rw [List.replicate_add, List.flatten_append, List.replicate_one, List.flatten_singleton]
  have hpre₁_lt : pre₁.length < W_core.length := by
    by_contra hge
    have hge' : W_core.length ≤ pre₁.length := Nat.le_of_not_lt hge
    have htake := congrArg (List.take W_core.length) (hcore_split.symm.trans hcore_eq)
    rw [List.take_append_of_le_length le_rfl, List.take_length,
      List.take_append_of_le_length hge'] at htake
    have hw_pre₁ : w ∈ pre₁ := List.mem_of_mem_take (htake ▸ hw_core)
    exact hna (hpre w (hpre_eq ▸ List.mem_append_right _ hw_pre₁))
  have hWcore_eq : W_core = pre₁ ++ s :: suf.take (W_core.length - (pre₁.length + 1)) := by
    have htake := congrArg (List.take W_core.length) (hcore_split.symm.trans hcore_eq)
    rw [List.take_append_of_le_length le_rfl, List.take_length, List.take_append,
      List.take_of_length_le hpre₁_lt.le] at htake
    have hsub : W_core.length - pre₁.length = (W_core.length - (pre₁.length + 1)) + 1 := by omega
    rw [hsub, List.take_succ_cons] at htake
    exact htake
  have hsh_core : SyllableShuffleEquiv Γ W_core
      (s :: (pre₁ ++ suf.take (W_core.length - (pre₁.length + 1)))) := by
    conv_lhs => rw [hWcore_eq]
    exact (SyllableShuffleEquiv.cons_append_of_adj s _ fun a ha ↦
      hpre a (hpre_eq ▸ List.mem_append_right _ ha)).symm
  refine ⟨W_iso ++ (pre₁ ++ suf.take (W_core.length - (pre₁.length + 1))),
    hsh₀.trans ((hsh_core.append_left W_iso).trans ?_)⟩
  exact (SyllableShuffleEquiv.cons_append_of_adj s _ fun a ha ↦
    (hcross_adj a ha s hs_core).symm).symm

end CyclicallyReduced

end RightAngledArtinGroup

end SimpleGraph

end
