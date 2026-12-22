module

public import PaperLib.GroupTheory.RightAngledArtin.CyclicallyReduced

/-!
# Conjugation Dichotomy for Cyclically Reduced Syllable Words

For a simple graph `Γ : SimpleGraph V` on an arbitrary vertex type `V`, this module establishes the
structural peeling-or-length-increase dichotomy for conjugating a cyclically `Γ`-reduced syllable
word `W` by a nonempty `Γ`-reduced syllable word `Wh`: either some front-admissible syllable of
`Wh` commutes with `W` or cyclically rotates `W`, or the front-admissible clique of `Wh` blocks
all cancellation and strictly increases syllable length.

## Main declarations
- `SimpleGraph.RightAngledArtinGroup.commute_raagGen_zpow_evalSyllableWord`,
  `SimpleGraph.RightAngledArtinGroup.IsCyclicallyReducedSyllableWord.conj_peel_or_syllableLength_gt`

## References

* Laura Ciobanu, Albert Garreta, *Group equations with abelian predicates*, arXiv:2204.13946
  (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace SimpleGraph

namespace RightAngledArtinGroup

section ConjugacyHelpers

variable {V : Type*}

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

private lemma revInvWord_length (W : List (Syllable V)) : (revInvWord W).length = W.length := by
  simp [revInvWord]

private lemma revInvWord_getElem_fst (W : List (Syllable V)) (t : ℕ) (ht : t < W.length) :
    ((revInvWord W)[t]'((revInvWord_length W).symm ▸ ht)).1 =
      (W[W.length - 1 - t]'(by omega)).1 := by
  simp [revInvWord, revInvSyllable]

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
    have hlen := revInvWord_length U
    intro i j hij hv
    have hi_lt : i.val < U.length := hlen ▸ i.isLt; have hj_lt : j.val < U.length := hlen ▸ j.isLt
    have hij_nat : i.val < j.val := hij
    have hv' : (U[U.length - 1 - j.val]'(by omega)).1 = (U[U.length - 1 - i.val]'(by omega)).1 :=
      ((revInvWord_getElem_fst U j.val hj_lt).symm.trans hv.symm).trans
        (revInvWord_getElem_fst U i.val hi_lt)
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
        revInvWord_getElem_fst U (U.length - 1 - k'.val) (by omega)
    rwa [show ((revInvWord U)[i]).1 = _ from revInvWord_getElem_fst U i.val hi_lt, hk_eq, ← hv']
  exact ⟨fun h ↦ by simpa using fwd h, fwd⟩

/-- A generator power `Γ.raagGen v ^ m` commutes with the evaluation of a syllable word `L`
whose vertices distinct from `v` are all adjacent to `v`. -/
theorem commute_raagGen_zpow_evalSyllableWord {Γ : SimpleGraph V} {v : V} {m : ℤ}
    {L : List (Syllable V)} (hadj : ∀ s ∈ L, s.1 ≠ v → Γ.Adj v s.1) :
    Commute (Γ.raagGen v ^ m) (evalSyllableWord Γ L) := by
  induction L with
  | nil => simp
  | cons s L ih =>
    rw [evalSyllableWord_cons]
    refine Commute.mul_right ?_ (ih fun x hx ↦ hadj x (List.mem_cons_of_mem _ hx))
    rcases eq_or_ne s.1 v with rfl | hne
    · exact (Commute.refl _).zpow_zpow _ _
    · exact (Γ.commute_raagGen_of_adj (hadj s List.mem_cons_self hne)).zpow_zpow _ _

private lemma nodup_map_fst_getElem_inj {L : List (Syllable V)}
    (hnd : (L.map Prod.fst).Nodup) {i j : ℕ} (hi : i < L.length) (hj : j < L.length)
    (heq : (L[i]'hi).1 = (L[j]'hj).1) : i = j := by
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  have h := @hinj ⟨i, by simp; omega⟩ ⟨j, by simp; omega⟩ (by simpa using heq)
  simpa [Fin.mk.injEq] using h

private lemma isReducedSyllableWord_of_nodup_fst {Γ : SimpleGraph V} {L : List (Syllable V)}
    (hnd : (L.map Prod.fst).Nodup) : IsReducedSyllableWord Γ L := by
  rw [isReducedSyllableWord_iff]
  intro i j hij hv
  exact absurd (nodup_map_fst_getElem_inj hnd i.isLt j.isLt hv) (Nat.ne_of_lt hij)

end ConjugacyHelpers

section ConjugacyReduction

variable {V : Type*}

private lemma not_both_front_and_back_of_isCyclicallyReduced {Γ : SimpleGraph V}
    {W M₁ M₂ : List (Syllable V)} {s t : Syllable V}
    (hW : IsCyclicallyReducedSyllableWord Γ W)
    (hsh₁ : SyllableShuffleEquiv Γ W (s :: M₁))
    (hsh₂ : SyllableShuffleEquiv Γ W (M₂ ++ [t])) (hst : s.1 = t.1) :
    ∀ w ∈ W, w.1 ≠ s.1 → Γ.Adj s.1 w.1 := by
  obtain ⟨pre, suf, heq, hpre, hshM⟩ := SyllableShuffleEquiv.cons_iff.mp (hsh₁.symm.trans hsh₂)
  rcases suf with _ | ⟨u, suf'⟩
  · have hM₂ : M₂ = pre := by
      have h1 := congrArg List.dropLast heq
      simpa [List.dropLast_append_of_ne_nil] using h1
    intro w hw hne
    have hw' : w ∈ M₂ ++ [t] := hsh₂.perm.mem_iff.mp hw
    rcases List.mem_append.mp hw' with hw₂ | hwt
    · exact hpre w (hM₂ ▸ hw₂)
    · exact absurd (hst.trans (congrArg Prod.fst (List.mem_singleton.mp hwt)).symm) hne.symm
  · exfalso
    have hlast : u :: suf' = (u :: suf').dropLast ++ [t] := by
      have h1 : (M₂ ++ [t]).getLast (by simp) =
          (pre ++ s :: u :: suf').getLast (by simp) := by congr 1
      have ht_last : t = (u :: suf').getLast (by simp) := by
        simpa [List.getLast_append_of_ne_nil] using h1
      rw [ht_last]
      exact (List.dropLast_append_getLast (by simp)).symm
    have hsh' : SyllableShuffleEquiv Γ W (s :: (pre ++ (u :: suf').dropLast) ++ [t]) := by
      refine hsh₁.trans (.cons s ?_)
      rw [hlast] at hshM
      simpa [List.append_assoc] using hshM
    exact (isCyclicallyReducedSyllableWord_iff.mp hW).2 _ hsh' s t (pre ++ (u :: suf').dropLast)
      rfl hst

private def splitFrontAdjAux (Γ : SimpleGraph V) (seen : List V) :
    List (Syllable V) → List (Syllable V) × List (Syllable V)
  | [] => ([], [])
  | s :: rest =>
    let res := splitFrontAdjAux Γ (s.1 :: seen) rest
    by classical exact if ∀ v ∈ seen, Γ.Adj s.1 v then (s :: res.1, res.2) else (res.1, s :: res.2)

private lemma splitFrontAdjAux_spec {Γ : SimpleGraph V} (seen : List V) (L : List (Syllable V)) :
    let F := (splitFrontAdjAux Γ seen L).1
    let R := (splitFrontAdjAux Γ seen L).2
    SyllableShuffleEquiv Γ L (F ++ R) ∧
    (∀ s ∈ F, ∀ v ∈ seen, Γ.Adj s.1 v) ∧
    (∀ s ∈ F, ∀ t ∈ F, s.1 ≠ t.1 → Γ.Adj s.1 t.1) ∧
    (∀ i : ℕ, (hi : i < R.length) →
      (∃ v ∈ seen, ¬ Γ.Adj (R[i]'hi).1 v) ∨ (∃ f ∈ F, ¬ Γ.Adj (R[i]'hi).1 f.1) ∨
      (∃ (j : ℕ) (hj : j < i), ¬ Γ.Adj (R[i]'hi).1 (R[j]'(lt_trans hj hi)).1)) := by
  classical
  induction L generalizing seen with
  | nil => simp [splitFrontAdjAux]; rfl
  | cons s rest ih =>
    obtain ⟨hsh, hseen, hclique, hobs⟩ := ih (s.1 :: seen)
    by_cases hcond : ∀ v ∈ seen, Γ.Adj s.1 v
    · have hdef : splitFrontAdjAux Γ seen (s :: rest) =
          (s :: (splitFrontAdjAux Γ (s.1 :: seen) rest).1,
            (splitFrontAdjAux Γ (s.1 :: seen) rest).2) := by
        simp only [splitFrontAdjAux]; split_ifs; rfl
      rw [hdef]
      refine ⟨hsh.cons s, ?_, ?_, ?_⟩
      · intro a ha v hv
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact hcond v hv
        · exact hseen a ha' v (List.mem_cons_of_mem _ hv)
      · intro a ha b hb hne
        rcases List.mem_cons.mp ha with rfl | ha' <;>
          rcases List.mem_cons.mp hb with rfl | hb'
        · exact (hne rfl).elim
        · exact (hseen b hb' a.1 List.mem_cons_self).symm
        · exact hseen a ha' b.1 List.mem_cons_self
        · exact hclique a ha' b hb' hne
      · intro i hi
        rcases hobs i hi with ⟨v, hv, hna⟩ | ⟨f, hf, hna⟩ | ⟨j, hji, hna⟩
        · rcases List.mem_cons.mp hv with rfl | hv'
          · exact Or.inr (Or.inl ⟨s, List.mem_cons_self, hna⟩)
          · exact Or.inl ⟨v, hv', hna⟩
        · exact Or.inr (Or.inl ⟨f, List.mem_cons_of_mem _ hf, hna⟩)
        · exact Or.inr (Or.inr ⟨j, hji, hna⟩)
    · have hdef : splitFrontAdjAux Γ seen (s :: rest) =
          ((splitFrontAdjAux Γ (s.1 :: seen) rest).1,
            s :: (splitFrontAdjAux Γ (s.1 :: seen) rest).2) := by
        simp only [splitFrontAdjAux]; split_ifs; rfl
      rw [hdef]
      set res := splitFrontAdjAux Γ (s.1 :: seen) rest
      have hsh' : SyllableShuffleEquiv Γ (s :: rest) (res.1 ++ s :: res.2) :=
        (hsh.cons s).trans (SyllableShuffleEquiv.cons_append_of_adj s res.2
          fun a ha ↦ (hseen a ha s.1 List.mem_cons_self).symm)
      refine ⟨hsh', fun a ha v hv ↦ hseen a ha v (List.mem_cons_of_mem _ hv),
        hclique, fun i hi ↦ ?_⟩
      rcases i with _ | i'
      · push Not at hcond
        obtain ⟨v, hv, hna⟩ := hcond
        exact Or.inl ⟨v, hv, hna⟩
      · have hi' : i' < res.2.length := Nat.lt_of_succ_lt_succ hi
        rcases hobs i' hi' with ⟨v, hv, hna⟩ | ⟨f, hf, hna⟩ | ⟨j, hji, hna⟩
        · rcases List.mem_cons.mp hv with rfl | hv'
          · exact Or.inr (Or.inr ⟨0, Nat.succ_pos _, hna⟩)
          · exact Or.inl ⟨v, hv', hna⟩
        · exact Or.inr (Or.inl ⟨f, hf, hna⟩)
        · exact Or.inr (Or.inr ⟨j + 1, Nat.succ_lt_succ hji, hna⟩)

private lemma nodup_map_fst_of_adj {Γ : SimpleGraph V} :
    ∀ L : List (Syllable V), IsReducedSyllableWord Γ L →
      (∀ s ∈ L, ∀ t ∈ L, s.1 ≠ t.1 → Γ.Adj s.1 t.1) → (L.map Prod.fst).Nodup
  | [], _, _ => List.nodup_nil
  | s :: L, hred, hadj => by
    refine List.nodup_cons.mpr ⟨?_, nodup_map_fst_of_adj L (hred.of_suffix ⟨[s], rfl⟩)
      fun a ha b hb ↦ hadj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)⟩
    intro hmem
    obtain ⟨t, htL, htv⟩ := List.mem_map.mp hmem
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp htL
    rw [isReducedSyllableWord_iff] at hred
    have hcontra : ∀ m : ℕ, ∀ (hm : m < L.length), (L[m]'hm).1 = s.1 → False := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm hmeq
        obtain ⟨r, hr_pos, hr_lt, hna⟩ := hred ⟨0, Nat.succ_pos _⟩ ⟨m + 1, Nat.succ_lt_succ hm⟩
          (Nat.succ_pos _) (by simp [hmeq])
        have hr_pos' : 0 < r.val := hr_pos
        have hr_lt' : r.val < m + 1 := hr_lt
        have hr_ne_zero : r.val ≠ 0 := Nat.ne_of_gt hr_pos'
        have hr1_lt : r.val - 1 < L.length := by omega
        have hrmem : L[r.val - 1]'hr1_lt ∈ s :: L :=
            List.mem_cons_of_mem _ (List.getElem_mem hr1_lt)
        have hget_r : ((s :: L)[r.val]'r.isLt).1 = (L[r.val - 1]'hr1_lt).1 := by
          obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hr_ne_zero
          simp [hr']
        change ¬ Γ.Adj s.1 ((s :: L)[r.val]'r.isLt).1 at hna
        rw [hget_r] at hna
        by_cases hreq : (L[r.val - 1]'hr1_lt).1 = s.1
        · exact ih (r.val - 1) (by omega) hr1_lt hreq
        · exact hna (hadj s List.mem_cons_self _ hrmem (Ne.symm hreq))
    exact hcontra k hk (by simp [hget, htv])

private lemma list_fst_ne_of_nodup {K F : List (Syllable V)}
    (hF_nodup : (F.map Prod.fst).Nodup) (hKF : K.map Prod.fst = F.map Prod.fst)
    {i r : ℕ} (hi : i < F.length) (hr : r < K.length) (hne : r ≠ i) :
    (K[r]'hr).1 ≠ (F[i]'hi).1 := fun heq ↦ by
  have hrF : r < F.length := by
    have := congrArg List.length hKF; simp only [List.length_map] at this; omega
  have hget : (K[r]'hr).1 = (F[r]'hrF).1 := by
    have h := congrArg (fun l : List V ↦ l[r]?) hKF
    simpa [List.getElem?_eq_getElem hr, List.getElem?_eq_getElem hrF] using h
  exact hne (nodup_map_fst_getElem_inj hF_nodup hrF hi (hget.symm.trans heq))

private lemma peel_front_clique {Γ : SimpleGraph V} :
    ∀ (K : List V) (W : List (Syllable V)),
      K.Nodup → (∀ u ∈ K, ∀ v ∈ K, u ≠ v → Γ.Adj u v) →
      (∀ u ∈ K, ∃ (s : Syllable V) (M : List (Syllable V)),
        s.1 = u ∧ SyllableShuffleEquiv Γ W (s :: M)) →
      ∃ K_W W_mid : List (Syllable V),
        SyllableShuffleEquiv Γ W (K_W ++ W_mid) ∧ K_W.map Prod.fst = K
  | [], W, _, _, _ => ⟨[], W, .refl W, rfl⟩
  | u :: K, W, hnodup, hclique, hfront => by
    obtain ⟨hnodup_u, hnodup_K⟩ := List.nodup_cons.mp hnodup
    obtain ⟨K_W, W_mid, hsh, hfst⟩ := peel_front_clique K W hnodup_K
      (fun a ha b hb ↦ hclique a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      (fun a ha ↦ hfront a (List.mem_cons_of_mem _ ha))
    obtain ⟨s, M, hsu, hsh_s⟩ := hfront u List.mem_cons_self
    obtain ⟨pre, suf, heq, hpre, _⟩ := SyllableShuffleEquiv.cons_iff.mp (hsh_s.symm.trans hsh)
    have hs_not_KW : s ∉ K_W := fun hsKW ↦ hnodup_u (hsu ▸ hfst ▸ List.mem_map_of_mem hsKW)
    have hpre_lt : pre.length < K_W.length → False := fun hlt ↦ by
      have hget : K_W[pre.length]'hlt = s := by
        have := congrArg (fun L ↦ L[pre.length]?) heq
        simpa [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt] using this
      exact hs_not_KW (hget ▸ List.getElem_mem hlt)
    have hge : K_W.length ≤ pre.length := Nat.le_of_not_lt hpre_lt
    let pre' := pre.drop K_W.length
    have hpre_eq : pre = K_W ++ pre' := by
      have htake := congrArg (List.take K_W.length) heq
      rw [List.take_append_of_le_length le_rfl, List.take_length,
        List.take_append_of_le_length hge] at htake
      exact (List.take_append_drop K_W.length pre).symm.trans (by rw [← htake])
    have hWmid_eq : W_mid = pre' ++ s :: suf := by
      have hdrop := congrArg (List.drop K_W.length) heq
      rw [List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append,
        hpre_eq, List.append_assoc, List.drop_append_of_le_length le_rfl,
        List.drop_length, List.nil_append] at hdrop
      exact hdrop
    have hsh_Wmid : SyllableShuffleEquiv Γ W_mid (s :: (pre' ++ suf)) := by
      rw [hWmid_eq]
      exact (SyllableShuffleEquiv.cons_append_of_adj s suf fun a ha ↦
        hpre a (hpre_eq ▸ List.mem_append_right _ ha)).symm
    have hsh_full : SyllableShuffleEquiv Γ W ((s :: K_W) ++ (pre' ++ suf)) := by
      refine hsh.trans ((hsh_Wmid.append_left K_W).trans ?_)
      have hadj_s : ∀ a ∈ K_W, Γ.Adj s.1 a.1 := fun a ha ↦ by
        have haK : a.1 ∈ K := hfst ▸ List.mem_map_of_mem ha
        exact hsu ▸ hclique u List.mem_cons_self a.1 (List.mem_cons_of_mem _ haK)
          fun heq' ↦ hnodup_u (heq' ▸ haK)
      simpa using (SyllableShuffleEquiv.cons_append_of_adj s (pre' ++ suf) hadj_s).symm
    exact ⟨s :: K_W, pre' ++ suf, hsh_full, by simp [hfst, hsu]⟩

private lemma peel_back_clique {Γ : SimpleGraph V} (K : List V) (W : List (Syllable V))
    (hnodup : K.Nodup) (hclique : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → Γ.Adj u v)
    (hback : ∀ u ∈ K, ∃ (s : Syllable V) (M : List (Syllable V)),
      s.1 = u ∧ SyllableShuffleEquiv Γ W (M ++ [s])) :
    ∃ W_mid K_W : List (Syllable V),
      SyllableShuffleEquiv Γ W (W_mid ++ K_W) ∧ K_W.map Prod.fst = K.reverse := by
  obtain ⟨K_rev, W_mid_rev, hsh, hfst⟩ := peel_front_clique K (revInvWord W) hnodup hclique
    fun u hu ↦ by
      obtain ⟨s, M, hsu, hshM⟩ := hback u hu
      refine ⟨revInvSyllable s, revInvWord M, hsu, ?_⟩
      simpa [revInvWord] using syllableShuffleEquiv_revInvWord_iff.mpr hshM
  refine ⟨revInvWord W_mid_rev, revInvWord K_rev, ?_, ?_⟩
  · rw [← syllableShuffleEquiv_revInvWord_iff, revInvWord_append, revInvWord_revInvWord,
      revInvWord_revInvWord]
    exact hsh
  · simp [revInvWord, revInvSyllable, Function.comp_def, hfst]

private lemma peel_back_after_front {Γ : SimpleGraph V} {K_L W₁ M : List (Syllable V)}
    {t : Syllable V} (hsh : SyllableShuffleEquiv Γ (K_L ++ W₁) (M ++ [t]))
    (hnot : t.1 ∉ K_L.map Prod.fst) :
    ∃ M₁ : List (Syllable V), SyllableShuffleEquiv Γ W₁ (M₁ ++ [t]) := by
  have hrev := syllableShuffleEquiv_revInvWord_iff.mpr hsh
  rw [revInvWord_append, revInvWord_append, show revInvWord [t] = [revInvSyllable t] from rfl,
    List.singleton_append] at hrev
  obtain ⟨pre, suf, heq, hpre, _⟩ := SyllableShuffleEquiv.cons_iff.mp hrev.symm
  have ht_not_KL : revInvSyllable t ∉ revInvWord K_L := fun hmem ↦ by
    obtain ⟨a, ha, ha_eq⟩ := List.mem_map.mp hmem
    have ha1 : a.1 = t.1 :=
      congrArg Prod.fst (a₁ := revInvSyllable a) (a₂ := revInvSyllable t) ha_eq
    exact hnot (List.mem_map.mpr ⟨a, List.mem_reverse.mp ha, ha1⟩)
  have hlen : (revInvWord W₁).length + (revInvWord K_L).length = pre.length + 1 + suf.length := by
    have := congrArg List.length heq
    simp only [List.length_append, List.length_cons] at this; omega
  have hsuf_lt : suf.length < (revInvWord K_L).length → False := fun hlt ↦ by
    have hidx : (revInvWord W₁).length ≤ pre.length := by omega
    have hget' := congrArg (fun L : List (Syllable V) ↦ L[pre.length]?) heq
    rw [List.getElem?_append_right hidx, List.getElem?_eq_getElem (by omega),
      List.getElem?_append_right le_rfl] at hget'
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget'
    exact ht_not_KL (hget' ▸ List.getElem_mem (by omega))
  have hge : (revInvWord K_L).length ≤ suf.length := Nat.le_of_not_lt hsuf_lt
  let suf' := suf.take ((revInvWord W₁).length - (pre.length + 1))
  have hW1_eq : revInvWord W₁ = pre ++ revInvSyllable t :: suf' := by
    have htake := congrArg (List.take (revInvWord W₁).length) heq
    rw [List.take_append_of_le_length le_rfl, List.take_length, List.take_append,
      List.take_of_length_le (by omega), List.take_cons (by omega)] at htake
    simpa [suf', List.append_assoc, Nat.sub_sub] using htake
  have hsh_rev : SyllableShuffleEquiv Γ (revInvWord W₁) (revInvSyllable t :: (pre ++ suf')) := by
    rw [hW1_eq]
    exact (SyllableShuffleEquiv.cons_append_of_adj (revInvSyllable t) suf' hpre).symm
  refine ⟨revInvWord (pre ++ suf'), ?_⟩
  rw [← syllableShuffleEquiv_revInvWord_iff, revInvWord_append, revInvWord_revInvWord]
  simpa [revInvWord, revInvSyllable] using hsh_rev

private lemma clique_inv_mul_eq {Γ : SimpleGraph V} :
    ∀ (F K : List (Syllable V)),
      (F.map Prod.fst).Nodup →
      (∀ a ∈ F, ∀ b ∈ F, a.1 ≠ b.1 → Γ.Adj a.1 b.1) →
      K.map Prod.fst = F.map Prod.fst →
      (∀ (i : ℕ) (hiF : i < F.length) (hiK : i < K.length), (F[i]'hiF).2.val ≠ (K[i]'hiK).2.val) →
      ∃ D : List (Syllable V), D.map Prod.fst = F.map Prod.fst ∧
        evalSyllableWord Γ D = (evalSyllableWord Γ F)⁻¹ * evalSyllableWord Γ K
  | [], [], _, _, _, _ => ⟨[], rfl, by simp⟩
  | [], _ :: _, _, _, hfst, _ => by simp at hfst
  | _ :: _, [], _, _, hfst, _ => by simp at hfst
  | f :: F, k :: K, hnodup, hclique, hfst, hne => by
    obtain ⟨hnodup_f, hnodup_F⟩ := List.nodup_cons.mp hnodup
    obtain ⟨hfst_hd, hfst_tl⟩ := List.cons.inj hfst
    have hne_0 : f.2.val ≠ k.2.val := hne 0 (Nat.succ_pos _) (Nat.succ_pos _)
    obtain ⟨D', hDfst, hDeval⟩ := clique_inv_mul_eq F K hnodup_F
      (fun a ha b hb ↦ hclique a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      hfst_tl fun i hiF hiK ↦ hne (i + 1) (Nat.succ_lt_succ hiF) (Nat.succ_lt_succ hiK)
    have hadj_F : ∀ s ∈ F, s.1 ≠ f.1 → Γ.Adj f.1 s.1 := fun s hs _ ↦
      hclique f List.mem_cons_self s (List.mem_cons_of_mem _ hs)
        fun h ↦ hnodup_f (h ▸ List.mem_map_of_mem hs)
    have hcomm_F : Commute (Γ.raagGen f.1 ^ (-f.2.val + k.2.val)) (evalSyllableWord Γ F) :=
      commute_raagGen_zpow_evalSyllableWord hadj_F
    have hdiff_ne : -f.2.val + k.2.val ≠ 0 := by omega
    refine ⟨(f.1, ⟨-f.2.val + k.2.val, hdiff_ne⟩) :: D', by simp [hDfst], ?_⟩
    rw [evalSyllableWord_cons, hDeval, evalSyllableWord_cons, evalSyllableWord_cons, mul_inv_rev,
      hfst_hd]; dsimp only
    rw [mul_assoc, ← mul_assoc (Γ.raagGen f.1 ^ f.2.val)⁻¹ (Γ.raagGen f.1 ^ k.2.val),
      ← zpow_neg, ← zpow_add, ← mul_assoc _ (Γ.raagGen f.1 ^ (-f.2.val + k.2.val)),
      ← hcomm_F.inv_right.eq, mul_assoc]

private lemma clique_mul_eq {Γ : SimpleGraph V} :
    ∀ (K F : List (Syllable V)),
      (F.map Prod.fst).Nodup →
      (∀ a ∈ F, ∀ b ∈ F, a.1 ≠ b.1 → Γ.Adj a.1 b.1) →
      K.map Prod.fst = F.map Prod.fst →
      (∀ (i : ℕ) (hiK : i < K.length) (hiF : i < F.length), (K[i]'hiK).2.val +
          (F[i]'hiF).2.val ≠ 0) →
      ∃ D : List (Syllable V), D.map Prod.fst = F.map Prod.fst ∧
        evalSyllableWord Γ D = evalSyllableWord Γ K * evalSyllableWord Γ F
  | [], [], _, _, _, _ => ⟨[], rfl, by simp⟩
  | [], _ :: _, _, _, hfst, _ => by simp at hfst
  | _ :: _, [], _, _, hfst, _ => by simp at hfst
  | k :: K, f :: F, hnodup, hclique, hfst, hne => by
    obtain ⟨hnodup_f, hnodup_F⟩ := List.nodup_cons.mp hnodup
    obtain ⟨hfst_hd, hfst_tl⟩ := List.cons.inj hfst
    have hne_0 : k.2.val + f.2.val ≠ 0 := hne 0 (Nat.succ_pos _) (Nat.succ_pos _)
    obtain ⟨D', hDfst, hDeval⟩ := clique_mul_eq K F hnodup_F
      (fun a ha b hb ↦ hclique a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      hfst_tl fun i hiK hiF ↦ hne (i + 1) (Nat.succ_lt_succ hiK) (Nat.succ_lt_succ hiF)
    have hadj_K : ∀ s ∈ K, s.1 ≠ f.1 → Γ.Adj f.1 s.1 := fun s hs _ ↦ by
      obtain ⟨b, hb, hbs⟩ := List.mem_map.mp (hfst_tl ▸ List.mem_map_of_mem hs)
      rw [← hbs]
      exact hclique f List.mem_cons_self b (List.mem_cons_of_mem _ hb)
        fun h ↦ hnodup_f (h ▸ List.mem_map_of_mem hb)
    have hcomm_K : Commute (Γ.raagGen f.1 ^ f.2.val) (evalSyllableWord Γ K) :=
      commute_raagGen_zpow_evalSyllableWord hadj_K
    refine ⟨(f.1, ⟨k.2.val + f.2.val, hne_0⟩) :: D', by simp [hDfst], ?_⟩
    rw [evalSyllableWord_cons, hDeval, evalSyllableWord_cons, evalSyllableWord_cons, hfst_hd]
    dsimp only
    rw [zpow_add, mul_assoc (Γ.raagGen f.1 ^ k.2.val), ← mul_assoc (Γ.raagGen f.1 ^ f.2.val),
      hcomm_K.eq]; simp only [mul_assoc]

private lemma isReducedSyllableWord_append_of {Γ : SimpleGraph V} {A B : List (Syllable V)}
    (hA : IsReducedSyllableWord Γ A) (hB : IsReducedSyllableWord Γ B)
    (hcross : ∀ (i : Fin A.length) (j : Fin B.length), (A[i]).1 = (B[j]).1 →
      (∃ k : Fin A.length, i < k ∧ ¬ Γ.Adj (A[i]).1 (A[k]).1) ∨
      (∃ k : Fin B.length, k < j ∧ ¬ Γ.Adj (B[j]).1 (B[k]).1)) :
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
      have hv' : (A[i.val]'hi).1 = (B[j.val - A.length]'hj_lt).1 := by
        change ((A ++ B)[i.val]'i.isLt).1 = ((A ++ B)[j.val]'j.isLt).1 at hv
        simpa [List.getElem_append_left hi, List.getElem_append_right hj_ge] using hv
      rcases hcross ⟨i.val, hi⟩ ⟨j.val - A.length, hj_lt⟩ hv' with ⟨k, hik, hna⟩ | ⟨k, hkj, hna⟩
      · refine ⟨⟨k.val, Nat.lt_of_lt_of_le k.isLt (by simp)⟩, hik, Fin.mk_lt_mk.mpr (by omega), ?_⟩
        simpa [List.getElem_append_left hi, List.getElem_append_left k.isLt] using hna
      · refine ⟨⟨A.length + k.val, by simp only [List.length_append]; omega⟩,
          Fin.mk_lt_mk.mpr (by omega),
          Fin.mk_lt_mk.mpr (by change k.val < j.val - A.length at hkj; omega), ?_⟩
        change ¬ Γ.Adj ((A ++ B)[i.val]'i.isLt).1 ((A ++ B)[A.length + k.val]'_).1
        rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_add_right _ _)]
        simpa [Nat.add_sub_cancel_left, hv'] using hna
  · have hi_ge : A.length ≤ i.val := Nat.le_of_not_lt hi
    have hj_ge : A.length ≤ j.val := le_trans hi_ge (le_of_lt hij)
    have hi_lt : i.val - A.length < B.length := by
      have := i.isLt; simp only [List.length_append] at this; omega
    have hj_lt : j.val - A.length < B.length := by
      have := j.isLt; simp only [List.length_append] at this; omega
    have hv' : (B[i.val - A.length]'hi_lt).1 = (B[j.val - A.length]'hj_lt).1 := by
      change ((A ++ B)[i.val]'i.isLt).1 = ((A ++ B)[j.val]'j.isLt).1 at hv
      simpa [List.getElem_append_right hi_ge, List.getElem_append_right hj_ge] using hv
    obtain ⟨k, hik, hkj, hna⟩ := hB ⟨i.val - A.length, hi_lt⟩ ⟨j.val - A.length, hj_lt⟩
      (Fin.mk_lt_mk.mpr (by omega)) hv'
    refine ⟨⟨A.length + k.val, by simp only [List.length_append]; omega⟩,
      Fin.mk_lt_mk.mpr (by change i.val - A.length < k.val at hik; omega),
      Fin.mk_lt_mk.mpr (by change k.val < j.val - A.length at hkj; omega), ?_⟩
    change ¬ Γ.Adj ((A ++ B)[i.val]'i.isLt).1 ((A ++ B)[A.length + k.val]'_).1
    simpa [List.getElem_append_right hi_ge, List.getElem_append_right (Nat.le_add_right _ _)]
      using hna

private lemma isReducedSyllableWord_sandwich_left {Γ : SimpleGraph V}
    {F R L M R_part : List (Syllable V)}
    (hFR_red : IsReducedSyllableWord Γ (F ++ R)) (hF_nodup : (F.map Prod.fst).Nodup)
    (hF_clique : ∀ a ∈ F, ∀ b ∈ F, a.1 ≠ b.1 → Γ.Adj a.1 b.1)
    (hR_obs : ∀ i : Fin R.length, (∃ f ∈ F, ¬ Γ.Adj (R[i]).1 f.1) ∨
      (∃ j : Fin R.length, j < i ∧ ¬ Γ.Adj (R[i]).1 (R[j]).1))
    (hLMR_red : IsReducedSyllableWord Γ (L ++ M ++ R_part))
    (hL_sub : ∀ a ∈ L, ∃ f ∈ F, a.1 = f.1) (hF_in_L : ∀ f ∈ F, ∃ a ∈ L, a.1 = f.1) :
    IsReducedSyllableWord Γ (revInvWord R ++ (L ++ M ++ R_part)) := by
  have hrevR_red : IsReducedSyllableWord Γ (revInvWord R) :=
    isReducedSyllableWord_revInvWord_iff.mpr (hFR_red.of_suffix ⟨F, rfl⟩)
  have hrevFR_red : IsReducedSyllableWord Γ (revInvWord R ++ revInvWord F) := by
    rw [← revInvWord_append, isReducedSyllableWord_revInvWord_iff]; exact hFR_red
  have hrev_len := revInvWord_length R
  refine isReducedSyllableWord_append_of hrevR_red hLMR_red fun i j hv ↦ ?_
  by_cases hjL : j.val < L.length
  · obtain ⟨f, hf, hbf⟩ := hL_sub _ (List.getElem_mem hjL)
    obtain ⟨idx_f, hidx_f, rfl⟩ := List.mem_iff_getElem.mp hf
    have hiR : i.val < R.length := hrev_len ▸ i.isLt
    have hXi : ((revInvWord R)[i.val]'i.isLt).1 = (F[idx_f]'hidx_f).1 := by
      change ((revInvWord R)[i.val]'i.isLt).1 = ((L ++ M ++ R_part)[j.val]'j.isLt).1 at hv
      have hL := List.getElem_append_left (as := L) (bs := M ++ R_part) hjL
        (h' := by simp only [List.length_append]; omega)
      simp only [← List.append_assoc] at hL
      rw [hv, hL]; exact hbf
    rw [isReducedSyllableWord_iff] at hrevFR_red
    have hrevF_len := revInvWord_length F
    let X := revInvWord R ++ revInvWord F
    have hX_len : X.length = R.length + F.length := by simp [X, List.length_append, revInvWord]
    let j' : Fin X.length := ⟨R.length + (F.length - 1 - idx_f), by rw [hX_len]; omega⟩
    have hj'_fst : (X[j']).1 = (F[idx_f]'hidx_f).1 := by
      dsimp [X, j']
      have hle : (revInvWord R).length ≤ R.length + (F.length - 1 - idx_f) := by omega
      rw [List.getElem_append_right hle]
      simp only [hrev_len, Nat.add_sub_cancel_left]
      rw [revInvWord_getElem_fst F _ (by omega)]
      simp [show F.length - 1 - (F.length - 1 - idx_f) = idx_f by omega]
    obtain ⟨k', hik', hkj', hna'⟩ := hrevFR_red ⟨i.val, by rw [hX_len]; omega⟩ j'
      (Fin.mk_lt_mk.mpr (by omega)) (by
        change (X[i.val]'_).1 = (X[j']).1
        rw [hj'_fst, ← hXi]
        exact congrArg Prod.fst (List.getElem_append_left i.isLt))
    have hk'_R : k'.val < (revInvWord R).length := by
      by_contra hge
      have hk'_ge : (revInvWord R).length ≤ k'.val := Nat.le_of_not_lt hge
      rw [hrev_len] at hk'_ge
      have hk'_lt : k'.val < R.length + F.length := by
        simpa [List.length_append, hrev_len, hrevF_len] using k'.isLt
      have hk'_F : k'.val - R.length < F.length := by omega
      have hidx_k : F.length - 1 - (k'.val - R.length) < F.length := by omega
      have hne_f : (F[F.length - 1 - (k'.val - R.length)]'hidx_k).1 ≠ (F[idx_f]'hidx_f).1 := by
        change k'.val < R.length + (F.length - 1 - idx_f) at hkj'
        intro heq; exact absurd (nodup_map_fst_getElem_inj hF_nodup hidx_k hidx_f heq) (by omega)
      apply hna'
      change Γ.Adj (X[i.val]'_).1 (X[k'.val]'k'.isLt).1
      rw [List.getElem_append_left i.isLt, hXi, List.getElem_append_right (hrev_len ▸ hk'_ge)]
      simp only [hrev_len]
      rw [revInvWord_getElem_fst F _ hk'_F]
      exact hF_clique _ (List.getElem_mem hidx_f) _ (List.getElem_mem hidx_k) hne_f.symm
    refine Or.inl ⟨⟨k'.val, hk'_R⟩, hik', ?_⟩
    change ¬ Γ.Adj ((revInvWord R)[i.val]'i.isLt).1 ((revInvWord R)[k'.val]'hk'_R).1
    rw [← List.getElem_append_left i.isLt (bs := revInvWord F),
      ← List.getElem_append_left hk'_R (bs := revInvWord F)]
    exact hna'
  · rcases hR_obs ⟨R.length - 1 - i.val, by omega⟩ with ⟨f, hf, hna⟩ | ⟨j', hj', hna⟩
    · obtain ⟨a, ha, haf⟩ := hF_in_L f hf
      obtain ⟨idx_a, hidx_a, rfl⟩ := List.mem_iff_getElem.mp ha
      refine Or.inr ⟨⟨idx_a, by simp [List.length_append]; omega⟩, Fin.mk_lt_mk.mpr (by omega), ?_⟩
      change ¬ Γ.Adj ((L ++ M ++ R_part)[j.val]'j.isLt).1 ((L ++ M ++ R_part)[idx_a]'_).1
      change ((revInvWord R)[i.val]'i.isLt).1 = ((L ++ M ++ R_part)[j.val]'j.isLt).1 at hv
      have hL := List.getElem_append_left (as := L) (bs := M ++ R_part) hidx_a
        (h' := by simp only [List.length_append]; omega)
      simp only [← List.append_assoc] at hL
      rw [← hv, revInvWord_getElem_fst R i.val (hrev_len ▸ i.isLt), hL, haf]
      exact hna
    · refine Or.inl ⟨⟨R.length - 1 - j'.val, by rw [hrev_len]; omega⟩,
        Fin.mk_lt_mk.mpr (by change j'.val < R.length - 1 - i.val at hj'; omega), ?_⟩
      change ¬ Γ.Adj ((revInvWord R)[i.val]'i.isLt).1
        ((revInvWord R)[R.length - 1 - j'.val]'(by rw [hrev_len]; omega)).1
      rw [revInvWord_getElem_fst R i.val (hrev_len ▸ i.isLt),
        revInvWord_getElem_fst R (R.length - 1 - j'.val) (by omega)]
      simpa [show R.length - 1 - (R.length - 1 - j'.val) = j'.val by omega] using hna

private lemma isReducedSyllableWord_sandwich_of_splitFront {Γ : SimpleGraph V}
    {F R L M R_part : List (Syllable V)}
    (hFR_red : IsReducedSyllableWord Γ (F ++ R)) (hF_nodup : (F.map Prod.fst).Nodup)
    (hF_clique : ∀ a ∈ F, ∀ b ∈ F, a.1 ≠ b.1 → Γ.Adj a.1 b.1)
    (hR_obs : ∀ i : Fin R.length, (∃ f ∈ F, ¬ Γ.Adj (R[i]).1 f.1) ∨
      (∃ j : Fin R.length, j < i ∧ ¬ Γ.Adj (R[i]).1 (R[j]).1))
    (hLMR_red : IsReducedSyllableWord Γ (L ++ M ++ R_part))
    (hL_sub : ∀ a ∈ L, ∃ f ∈ F, a.1 = f.1) (hF_in_L : ∀ f ∈ F, ∃ a ∈ L, a.1 = f.1)
    (hR_sub : ∀ b ∈ R_part, ∃ f ∈ F, b.1 = f.1) (hF_in_R : ∀ f ∈ F, ∃ b ∈ R_part, b.1 = f.1) :
    IsReducedSyllableWord Γ (revInvWord R ++ (L ++ M ++ R_part) ++ R) := by
  have hR_red : IsReducedSyllableWord Γ R := hFR_red.of_suffix ⟨F, rfl⟩
  have hleft := isReducedSyllableWord_sandwich_left hFR_red hF_nodup hF_clique hR_obs hLMR_red
    hL_sub hF_in_L
  refine isReducedSyllableWord_append_of hleft hR_red fun i j hv ↦ ?_
  by_cases hi_Rp : (revInvWord R).length + L.length + M.length ≤ i.val
  · have hi_idx : i.val - ((revInvWord R).length + L.length + M.length) < R_part.length := by
      have := i.isLt; simp only [List.length_append] at this; omega
    have hXi : ((revInvWord R ++ (L ++ M ++ R_part))[i.val]'i.isLt).1 =
        (R_part[i.val - ((revInvWord R).length + L.length + M.length)]'hi_idx).1 := by
      have hlen_i := i.isLt
      simp only [List.length_append] at hlen_i
      have h1 := List.getElem_append_right (as := revInvWord R) (bs := L ++ M ++ R_part)
        (i := i.val) (h₂ := i.isLt) (by omega)
      have h2 := List.getElem_append_right (as := L ++ M) (bs := R_part)
        (i := i.val - (revInvWord R).length)
        (h₂ := by simp only [List.length_append]; omega)
        (by simp only [List.length_append]; omega)
      rw [h1, h2]; congr 2; simp only [List.length_append]; omega
    obtain ⟨f, hf, hbf⟩ := hR_sub _ (List.getElem_mem hi_idx)
    obtain ⟨idx_f, hidx_f, rfl⟩ := List.mem_iff_getElem.mp hf
    rw [isReducedSyllableWord_iff] at hFR_red
    obtain ⟨k', hik', hkj', hna'⟩ := hFR_red ⟨idx_f, Nat.lt_of_lt_of_le hidx_f (by simp)⟩
      ⟨F.length + j.val, by simp⟩ (Fin.mk_lt_mk.mpr (by omega)) (by
        change ((F ++ R)[idx_f]'_).1 = ((F ++ R)[F.length + j.val]'_).1
        rw [List.getElem_append_left hidx_f, List.getElem_append_right (Nat.le_add_right _ _)]
        simp only [Nat.add_sub_cancel_left]
        exact hbf.symm.trans (hXi.symm.trans hv))
    have hk'_ge : F.length ≤ k'.val := by
      by_contra hlt_F
      have hk'_ltF : k'.val < F.length := Nat.lt_of_not_le hlt_F
      change idx_f < k'.val at hik'
      have hk'_ne : (F[k'.val]'hk'_ltF).1 ≠ (F[idx_f]'hidx_f).1 := fun heq ↦
        absurd (nodup_map_fst_getElem_inj hF_nodup hk'_ltF hidx_f heq) (by omega)
      apply hna'
      simpa [List.getElem_append_left hidx_f, List.getElem_append_left hk'_ltF] using
        hF_clique _ (List.getElem_mem hidx_f) _ (List.getElem_mem hk'_ltF) hk'_ne.symm
    have hr'_lt : k'.val - F.length < R.length := by
      have := k'.isLt; simp only [List.length_append] at this; omega
    refine Or.inr ⟨⟨k'.val - F.length, hr'_lt⟩, Fin.mk_lt_mk.mpr (by
      change k'.val < F.length + j.val at hkj'; omega), ?_⟩
    change ¬ Γ.Adj (R[j.val]'j.isLt).1 (R[k'.val - F.length]'hr'_lt).1
    change ((revInvWord R ++ (L ++ M ++ R_part))[i.val]'i.isLt).1 = (R[j.val]'j.isLt).1 at hv
    rw [← hv, hXi, hbf]
    simpa [List.getElem_append_left hidx_f, List.getElem_append_right hk'_ge] using hna'
  · rcases hR_obs j with ⟨f, hf, hna⟩ | ⟨r', hr', hna⟩
    · obtain ⟨b, hb, hbf⟩ := hF_in_R f hf
      obtain ⟨idx_b, hidx_b, rfl⟩ := List.mem_iff_getElem.mp hb
      let k := (revInvWord R).length + L.length + M.length + idx_b
      have hk_lt : k < (revInvWord R ++ (L ++ M ++ R_part)).length := by
        simp only [k, List.length_append]; omega
      refine Or.inl ⟨⟨k, hk_lt⟩, Fin.mk_lt_mk.mpr (by omega), ?_⟩
      change ¬ Γ.Adj ((revInvWord R ++ (L ++ M ++ R_part))[i.val]'i.isLt).1
        ((revInvWord R ++ (L ++ M ++ R_part))[k]'hk_lt).1
      have hXk : ((revInvWord R ++ (L ++ M ++ R_part))[k]'hk_lt).1 = f.1 := by
        have h1 := List.getElem_append_right (as := revInvWord R) (bs := L ++ M ++ R_part)
          (i := k) (h₂ := hk_lt) (by omega)
        have h2 := List.getElem_append_right (as := L ++ M) (bs := R_part)
          (i := k - (revInvWord R).length)
          (h₂ := by simp only [k, List.length_append]; omega)
          (by simp only [k, List.length_append]; omega)
        rw [h1, h2]
        have hidx_eq : k - (revInvWord R).length - (L ++ M).length = idx_b := by
          simp only [k, List.length_append]; omega
        simp_rw [hidx_eq]; exact hbf
      change ((revInvWord R ++ (L ++ M ++ R_part))[i.val]'i.isLt).1 = (R[j.val]'j.isLt).1 at hv
      rw [hv, hXk]; exact hna
    · exact Or.inr ⟨r', hr', hna⟩

private lemma isReducedSyllableWord_conj_left {Γ : SimpleGraph V}
    {W_mid K_L F L : List (Syllable V)}
    (hKLW_red : IsReducedSyllableWord Γ (K_L ++ W_mid))
    (hF_clique : ∀ a ∈ F, ∀ b ∈ F, a.1 ≠ b.1 → Γ.Adj a.1 b.1)
    (hL_nodup : (L.map Prod.fst).Nodup)
    (hKL_sub : ∀ k ∈ K_L, ∃ f ∈ F, k.1 = f.1) (hKL_nodup : (K_L.map Prod.fst).Nodup)
    (hL_mid : ∀ a ∈ L, (∃ k ∈ K_L, k.1 = a.1) ∨ ¬ ∃ (t : Syllable V) (M : List (Syllable V)),
      t.1 = a.1 ∧ SyllableShuffleEquiv Γ W_mid (t :: M)) :
    IsReducedSyllableWord Γ (L ++ W_mid) := by
  have hmid_red : IsReducedSyllableWord Γ W_mid := hKLW_red.of_suffix ⟨K_L, rfl⟩
  refine isReducedSyllableWord_append_of (isReducedSyllableWord_of_nodup_fst hL_nodup)
    hmid_red fun i j hv ↦ ?_
  rcases hL_mid _ (List.getElem_mem i.isLt) with ⟨k_L, hkL, hka⟩ | hno_sh
  · obtain ⟨idx_k, hidx_k, rfl⟩ := List.mem_iff_getElem.mp hkL
    rw [isReducedSyllableWord_iff] at hKLW_red
    obtain ⟨r, hir, hrj, hna⟩ := hKLW_red ⟨idx_k, Nat.lt_of_lt_of_le hidx_k (by simp)⟩
      ⟨K_L.length + j.val, by simp⟩ (Fin.mk_lt_mk.mpr (by omega))
      (by simpa [List.getElem_append_left hidx_k, List.getElem_append_right (Nat.le_add_right _ _)]
        using hka.trans hv)
    have hr_ge : K_L.length ≤ r.val := by
      by_contra hlt_KL
      have hr_ltKL : r.val < K_L.length := Nat.lt_of_not_le hlt_KL
      obtain ⟨f₁, hf₁, hkf₁⟩ := hKL_sub _ (List.getElem_mem hidx_k)
      obtain ⟨f₂, hf₂, hrf₂⟩ := hKL_sub _ (List.getElem_mem hr_ltKL)
      change idx_k < r.val at hir
      have hne_f : f₁.1 ≠ f₂.1 := fun heq ↦
        absurd (nodup_map_fst_getElem_inj hKL_nodup hidx_k hr_ltKL
          (hkf₁.trans (heq.trans hrf₂.symm))) (by omega)
      apply hna
      simpa [List.getElem_append_left hidx_k, List.getElem_append_left hr_ltKL,
        hkf₁, hrf₂] using hF_clique f₁ hf₁ f₂ hf₂ hne_f
    have hr'_lt : r.val - K_L.length < W_mid.length := by
      have := r.isLt; simp only [List.length_append] at this; omega
    refine Or.inr ⟨⟨r.val - K_L.length, hr'_lt⟩, Fin.mk_lt_mk.mpr (by
      change r.val < K_L.length + j.val at hrj; omega), ?_⟩
    change ¬ Γ.Adj (W_mid[j.val]'j.isLt).1 (W_mid[r.val - K_L.length]'hr'_lt).1
    change (L[i.val]'i.isLt).1 = (W_mid[j.val]'j.isLt).1 at hv
    rw [← hv, ← hka]
    simpa [List.getElem_append_left hidx_k, List.getElem_append_right hr_ge] using hna
  · classical
    by_contra! hall
    have hadj_take : ∀ a ∈ W_mid.take j.val, Γ.Adj (W_mid[j.val]'j.isLt).1 a.1 := fun a ha ↦ by
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp ha
      have hr_j : r < j.val := by simpa [List.length_take, Nat.min_eq_left j.isLt.le] using hr
      simpa [List.getElem_take] using hall.2 ⟨r, lt_trans hr_j j.isLt⟩ hr_j
    have hWmid_eq : W_mid = W_mid.take j.val ++ W_mid[j.val] :: W_mid.drop (j.val + 1) := by
      have h1 := (List.take_append_drop j.val W_mid).symm
      rwa [← List.cons_getElem_drop_succ (h := j.isLt)] at h1
    refine hno_sh ⟨W_mid[j.val]'j.isLt, W_mid.take j.val ++ W_mid.drop (j.val + 1), hv.symm, ?_⟩
    conv_lhs => rw [hWmid_eq]
    exact (SyllableShuffleEquiv.cons_append_of_adj _ _ hadj_take).symm

private lemma isReducedSyllableWord_conj_middle {Γ : SimpleGraph V}
    {W K_L W_mid K_R F L R_part : List (Syllable V)}
    (hW_sh : SyllableShuffleEquiv Γ W (K_L ++ W_mid ++ K_R))
    (hW_red : IsReducedSyllableWord Γ (K_L ++ W_mid ++ K_R))
    (hF_clique : ∀ a ∈ F, ∀ b ∈ F, a.1 ≠ b.1 → Γ.Adj a.1 b.1)
    (hno_comm : ∀ f ∈ F, ∃ w ∈ W, w.1 ≠ f.1 ∧ ¬ Γ.Adj f.1 w.1)
    (hL_sub : ∀ a ∈ L, ∃ f ∈ F, a.1 = f.1) (hL_nodup : (L.map Prod.fst).Nodup)
    (hR_nodup : (R_part.map Prod.fst).Nodup)
    (hKL_sub : ∀ k ∈ K_L, ∃ f ∈ F, k.1 = f.1) (hKL_nodup : (K_L.map Prod.fst).Nodup)
    (hKR_sub : ∀ k ∈ K_R, ∃ f ∈ F, k.1 = f.1) (hKR_nodup : (K_R.map Prod.fst).Nodup)
    (hL_mid : ∀ a ∈ L, (∃ k ∈ K_L, k.1 = a.1) ∨ ¬ ∃ (t : Syllable V) (M : List (Syllable V)),
      t.1 = a.1 ∧ SyllableShuffleEquiv Γ W_mid (t :: M))
    (hR_mid : ∀ b ∈ R_part, (∃ k ∈ K_R, k.1 = b.1) ∨ ¬ ∃ (t : Syllable V) (M : List (Syllable V)),
      t.1 = b.1 ∧ SyllableShuffleEquiv Γ W_mid (M ++ [t])) :
    IsReducedSyllableWord Γ (L ++ W_mid ++ R_part) := by
  have hLW := isReducedSyllableWord_conj_left (hW_red.of_prefix ⟨K_R, rfl⟩)
    hF_clique hL_nodup hKL_sub hKL_nodup hL_mid
  have hWKR_red : IsReducedSyllableWord Γ (W_mid ++ K_R) := by
    rw [List.append_assoc] at hW_red; exact hW_red.of_suffix ⟨K_L, rfl⟩
  refine isReducedSyllableWord_append_of hLW (isReducedSyllableWord_of_nodup_fst hR_nodup)
    fun i j hv ↦ ?_
  by_cases hiL : i.val < L.length
  · obtain ⟨f, hf, hif⟩ := hL_sub _ (List.getElem_mem hiL)
    obtain ⟨w, hwW, hwf, hna⟩ := hno_comm f hf
    have hw_mem : w ∈ K_L ++ W_mid ++ K_R := hW_sh.perm.mem_iff.mp hwW
    have hw_mid : w ∈ W_mid := by
      rcases List.mem_append.mp hw_mem with hw1 | hwKR
      · rcases List.mem_append.mp hw1 with hwKL | hwM
        · obtain ⟨f', hf', hkf'⟩ := hKL_sub w hwKL
          exact absurd (hkf' ▸ hF_clique f hf f' hf' (hkf' ▸ hwf.symm)) hna
        · exact hwM
      · obtain ⟨f', hf', hkf'⟩ := hKR_sub w hwKR
        exact absurd (hkf' ▸ hF_clique f hf f' hf' (hkf' ▸ hwf.symm)) hna
    obtain ⟨idx_w, hidx_w, rfl⟩ := List.mem_iff_getElem.mp hw_mid
    refine Or.inl ⟨⟨L.length + idx_w, by simp [List.length_append]; omega⟩,
      Fin.mk_lt_mk.mpr (by omega), ?_⟩
    change ¬ Γ.Adj ((L ++ W_mid)[i.val]'i.isLt).1 ((L ++ W_mid)[L.length + idx_w]'_).1
    rw [List.getElem_append_left hiL, hif, List.getElem_append_right (Nat.le_add_right _ _)]
    simpa [Nat.add_sub_cancel_left] using hna
  · have hi_geL : L.length ≤ i.val := Nat.le_of_not_lt hiL
    have hi'_lt : i.val - L.length < W_mid.length := by
      have := i.isLt; simp only [List.length_append] at this; omega
    have hXi : ((L ++ W_mid)[i.val]'i.isLt).1 = (W_mid[i.val - L.length]'hi'_lt).1 := by
      rw [List.getElem_append_right hi_geL]
    rcases hR_mid _ (List.getElem_mem j.isLt) with ⟨k_R, hkR, hkb⟩ | hno_sh
    · obtain ⟨idx_k, hidx_k, rfl⟩ := List.mem_iff_getElem.mp hkR
      rw [isReducedSyllableWord_iff] at hWKR_red
      obtain ⟨r, hir, hrj, hna⟩ := hWKR_red ⟨i.val - L.length, by simp; omega⟩
        ⟨W_mid.length + idx_k, by simp; omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        (by simpa [List.getElem_append_left hi'_lt,
          List.getElem_append_right (Nat.le_add_right _ _)]
          using hXi.symm.trans (hv.trans hkb.symm))
      have hr_ltW : r.val < W_mid.length := by
        by_contra hgeW
        have hr_geW : W_mid.length ≤ r.val := Nat.le_of_not_lt hgeW
        have hr_ltKR : r.val - W_mid.length < K_R.length := by
          have := r.isLt; simp only [List.length_append] at this; omega
        obtain ⟨f₁, hf₁, hkf₁⟩ := hKR_sub _ (List.getElem_mem hidx_k)
        obtain ⟨f₂, hf₂, hrf₂⟩ := hKR_sub _ (List.getElem_mem hr_ltKR)
        change r.val < W_mid.length + idx_k at hrj
        have hne_f : f₁.1 ≠ f₂.1 := fun heq ↦
          absurd (nodup_map_fst_getElem_inj hKR_nodup hidx_k hr_ltKR
            (hkf₁.trans (heq.trans hrf₂.symm))) (by omega)
        apply hna
        change Γ.Adj ((W_mid ++ K_R)[i.val - L.length]'_).1 ((W_mid ++ K_R)[r.val]'r.isLt).1
        rw [List.getElem_append_left hi'_lt, ← hXi]
        change (L ++ W_mid)[i.val].1 = R_part[j.val].1 at hv
        rw [hv, ← hkb, hkf₁, List.getElem_append_right hr_geW, hrf₂]
        exact hF_clique f₁ hf₁ f₂ hf₂ hne_f
      refine Or.inl ⟨⟨L.length + r.val, by simp [List.length_append]; omega⟩,
        Fin.mk_lt_mk.mpr (by change i.val - L.length < r.val at hir; omega), ?_⟩
      change ¬ Γ.Adj ((L ++ W_mid)[i.val]'i.isLt).1 ((L ++ W_mid)[L.length + r.val]'_).1
      rw [List.getElem_append_right hi_geL, List.getElem_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left]
      simpa [List.getElem_append_left hi'_lt, List.getElem_append_left hr_ltW] using hna
    · classical
      by_contra! hall
      have hadj_drop : ∀ a ∈ W_mid.drop (i.val - L.length + 1),
          Γ.Adj (W_mid[i.val - L.length]'hi'_lt).1 a.1 := fun a ha ↦ by
        obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp ha
        have hr_lt : i.val - L.length + 1 + r < W_mid.length := by
          simp only [List.length_drop] at hr; omega
        have hna := hall.1 ⟨L.length + (i.val - L.length + 1 + r),
          by simp [List.length_append]; omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        change Γ.Adj ((L ++ W_mid)[i.val]'i.isLt).1
          ((L ++ W_mid)[L.length + (i.val - L.length + 1 + r)]'_).1 at hna
        rw [hXi, List.getElem_append_right (Nat.le_add_right _ _)] at hna
        have hidx_eq : L.length + (i.val - L.length + 1 + r) - L.length =
            i.val - L.length + 1 + r := by omega
        have hdrop_eq : (W_mid.drop (i.val - L.length + 1))[r]'hr =
            W_mid[i.val - L.length + 1 + r]'hr_lt := List.getElem_drop
        rw [← hget, hdrop_eq]
        simpa [hidx_eq] using hna
      have hWmid_eq : W_mid = W_mid.take (i.val - L.length) ++
          W_mid[i.val - L.length] :: W_mid.drop (i.val - L.length + 1) := by
        have h1 := (List.take_append_drop (i.val - L.length) W_mid).symm
        rwa [← List.cons_getElem_drop_succ (h := hi'_lt)] at h1
      have hsh_back : SyllableShuffleEquiv Γ W_mid
          ((W_mid.take (i.val - L.length) ++ W_mid.drop (i.val - L.length + 1)) ++
            [W_mid[i.val - L.length]'hi'_lt]) := by
        conv_lhs => rw [hWmid_eq]
        rw [List.append_assoc]
        have h1 := (SyllableShuffleEquiv.cons_append_of_adj
          (W_mid[i.val - L.length]'hi'_lt) [] (by simpa using hadj_drop)).append_left
          (W_mid.take (i.val - L.length))
        simpa using h1
      exact hno_sh ⟨W_mid[i.val - L.length]'hi'_lt,
        W_mid.take (i.val - L.length) ++ W_mid.drop (i.val - L.length + 1),
        hXi.symm.trans hv, hsh_back⟩

private lemma commute_of_disj_sub_clique {Γ : SimpleGraph V} {F A B : List (Syllable V)}
    (hF_clique : ∀ a ∈ F, ∀ b ∈ F, a.1 ≠ b.1 → Γ.Adj a.1 b.1)
    (hA : ∀ a ∈ A, ∃ f ∈ F, a.1 = f.1) (hB : ∀ b ∈ B, ∃ f ∈ F, b.1 = f.1)
    (hdisj : ∀ a ∈ A, ∀ b ∈ B, a.1 ≠ b.1) :
    Commute (evalSyllableWord Γ A) (evalSyllableWord Γ B) := by
  refine commute_evalSyllableWord_of_adj fun a ha b hb ↦ ?_
  obtain ⟨f₁, hf₁, ha1⟩ := hA a ha
  obtain ⟨f₂, hf₂, hb1⟩ := hB b hb
  rw [ha1, hb1]
  exact hF_clique f₁ hf₁ f₂ hf₂ (by rw [← ha1, ← hb1]; exact hdisj a ha b hb)

private lemma conj_clique_eval_eq {Γ : SimpleGraph V}
    {W K_L W_mid K_R F F_L F_R F_0 L_diff R_diff : List (Syllable V)}
    (hF_clique : ∀ a ∈ F, ∀ b ∈ F, a.1 ≠ b.1 → Γ.Adj a.1 b.1)
    (hsh_F : SyllableShuffleEquiv Γ F (F_L ++ F_R ++ F_0))
    (hsh_W : SyllableShuffleEquiv Γ W (K_L ++ W_mid ++ K_R))
    (hFL_sub : ∀ a ∈ F_L, a ∈ F) (hFR_sub : ∀ a ∈ F_R, a ∈ F) (hF0_sub : ∀ a ∈ F_0, a ∈ F)
    (hLd_eval : evalSyllableWord Γ L_diff = (evalSyllableWord Γ F_L)⁻¹ * evalSyllableWord Γ K_L)
    (hRd_eval : evalSyllableWord Γ R_diff = evalSyllableWord Γ K_R * evalSyllableWord Γ F_R)
    (hF_nodup : (F.map Prod.fst).Nodup) :
    evalSyllableWord Γ ((revInvWord F_0 ++ revInvWord F_R ++ L_diff) ++ W_mid ++
        (R_diff ++ F_0 ++ F_L)) =
      (evalSyllableWord Γ F)⁻¹ * evalSyllableWord Γ W * evalSyllableWord Γ F := by
  have hpF : (F_L.map Prod.fst ++ F_R.map Prod.fst ++ F_0.map Prod.fst).Nodup := by
    have hp := hsh_F.perm.map Prod.fst; rw [List.map_append, List.map_append] at hp
    exact hp.nodup_iff.mp hF_nodup
  have hdisj_LR : ∀ a ∈ F_L, ∀ b ∈ F_R, a.1 ≠ b.1 := fun a ha b hb heq ↦
    ((List.nodup_append.mp hpF.of_append_left).2.2 a.1 (List.mem_map_of_mem ha) b.1
      (List.mem_map_of_mem hb)) heq
  have hdisj_L0 : ∀ a ∈ F_L, ∀ b ∈ F_0, a.1 ≠ b.1 := fun a ha b hb heq ↦
    ((List.nodup_append.mp hpF).2.2 a.1 (List.mem_append_left _ (List.mem_map_of_mem ha)) b.1
      (List.mem_map_of_mem hb)) heq
  have hc_L_R : Commute (evalSyllableWord Γ F_L) (evalSyllableWord Γ F_R) :=
    commute_of_disj_sub_clique hF_clique (fun a ha ↦ ⟨a, hFL_sub a ha, rfl⟩)
      (fun b hb ↦ ⟨b, hFR_sub b hb, rfl⟩) hdisj_LR
  have hc_L_0 : Commute (evalSyllableWord Γ F_L) (evalSyllableWord Γ F_0) :=
    commute_of_disj_sub_clique hF_clique (fun a ha ↦ ⟨a, hFL_sub a ha, rfl⟩)
      (fun b hb ↦ ⟨b, hF0_sub b hb, rfl⟩) hdisj_L0
  have hF_eval : evalSyllableWord Γ F =
      evalSyllableWord Γ F_L * evalSyllableWord Γ F_R * evalSyllableWord Γ F_0 := by
    rw [hsh_F.evalSyllableWord_eq, evalSyllableWord_append, evalSyllableWord_append]
  have hW_eval : evalSyllableWord Γ W =
      evalSyllableWord Γ K_L * evalSyllableWord Γ W_mid * evalSyllableWord Γ K_R := by
    rw [hsh_W.evalSyllableWord_eq, evalSyllableWord_append, evalSyllableWord_append]
  rw [evalSyllableWord_append, evalSyllableWord_append, evalSyllableWord_append,
    evalSyllableWord_append, evalSyllableWord_append, evalSyllableWord_append,
    evalSyllableWord_revInvWord, evalSyllableWord_revInvWord, hLd_eval, hRd_eval,
    hF_eval, hW_eval, mul_inv_rev, mul_inv_rev]
  rw [mul_assoc (evalSyllableWord Γ K_R * evalSyllableWord Γ F_R) (evalSyllableWord Γ F_0),
    hc_L_0.symm.eq, mul_assoc (evalSyllableWord Γ K_R),
    ← mul_assoc (evalSyllableWord Γ F_R) (evalSyllableWord Γ F_L), hc_L_R.symm.eq]
  simp only [mul_assoc]

private lemma conj_clique_peel {Γ : SimpleGraph V} {W F : List (Syllable V)}
    (hF_nodup : (F.map Prod.fst).Nodup)
    (hF_clique : ∀ a ∈ F, ∀ b ∈ F, a.1 ≠ b.1 → Γ.Adj a.1 b.1)
    (hno_front : ∀ s ∈ F, ∀ M, ¬ SyllableShuffleEquiv Γ W (s :: M))
    (hno_back : ∀ s ∈ F, ∀ M, ¬ SyllableShuffleEquiv Γ W (M ++ [revInvSyllable s]))
    (pL pR : Syllable V → Bool)
    (hpL_spec : ∀ s : Syllable V, pL s = true ↔
      ∃ (t : Syllable V) (M : List (Syllable V)), t.1 = s.1 ∧ SyllableShuffleEquiv Γ W (t :: M))
    (hpR_spec : ∀ s : Syllable V, pR s = true ↔
      ∃ (t : Syllable V) (M : List (Syllable V)), t.1 = s.1 ∧ SyllableShuffleEquiv Γ W (M ++ [t])) :
    let F_L := F.filter pL
    let F_R := (F.filter fun s ↦ !pL s).filter pR
    let F_0 := (F.filter fun s ↦ !pL s).filter fun s ↦ !pR s
    ∃ K_L W_mid K_R L_diff R_diff : List (Syllable V),
      SyllableShuffleEquiv Γ F (F_L ++ F_R ++ F_0) ∧
      SyllableShuffleEquiv Γ W (K_L ++ W_mid ++ K_R) ∧
      K_L.map Prod.fst = F_L.map Prod.fst ∧ K_R.map Prod.fst = F_R.map Prod.fst ∧
      L_diff.map Prod.fst = F_L.map Prod.fst ∧ R_diff.map Prod.fst = F_R.map Prod.fst ∧
      evalSyllableWord Γ L_diff = (evalSyllableWord Γ F_L)⁻¹ * evalSyllableWord Γ K_L ∧
      evalSyllableWord Γ R_diff = evalSyllableWord Γ K_R * evalSyllableWord Γ F_R := by
  intro F_L F_R F_0
  set F_rest := F.filter fun s ↦ !pL s
  have hadj_F : ∀ (p : Syllable V → Bool) (L' : List (Syllable V)),
      (∀ x ∈ L', x ∈ F) → (L'.map Prod.fst).Nodup →
      ∀ s ∈ L', ∀ t ∈ L', p s = true → p t = false → Γ.Adj s.1 t.1 := by
    intro p L' hL' hnd s hs t ht hps hpt
    have hne : s.1 ≠ t.1 := fun heq ↦ by
      obtain ⟨i, hi, hsi⟩ := List.mem_iff_getElem.mp hs
      obtain ⟨j, hj, hjt⟩ := List.mem_iff_getElem.mp ht
      rcases nodup_map_fst_getElem_inj hnd hi hj (hsi.symm ▸ hjt.symm ▸ heq) with rfl
      rw [← hsi] at hps; rw [← hjt] at hpt; simp [hps] at hpt
    exact hF_clique s (hL' s hs) t (hL' t ht) hne
  have hsh_F₁ : SyllableShuffleEquiv Γ F (F_L ++ F_rest) :=
    SyllableShuffleEquiv.filter_append pL F (hadj_F pL F (fun _ h ↦ h) hF_nodup)
  have hrest_nodup : (F_rest.map Prod.fst).Nodup :=
    ((List.filter_sublist).map Prod.fst).nodup hF_nodup
  have hsh_F₂ : SyllableShuffleEquiv Γ F_rest (F_R ++ F_0) :=
    SyllableShuffleEquiv.filter_append pR F_rest
      (hadj_F pR F_rest (fun _ h ↦ (List.mem_filter.mp h).1) hrest_nodup)
  have hsh_F : SyllableShuffleEquiv Γ F (F_L ++ F_R ++ F_0) := by
    simpa [List.append_assoc] using hsh_F₁.trans (hsh_F₂.append_left F_L)
  have hp_map : (F_L.map Prod.fst ++ F_R.map Prod.fst ++ F_0.map Prod.fst).Nodup := by
    have hp := hsh_F.perm.map Prod.fst; rw [List.map_append, List.map_append] at hp
    exact hp.nodup_iff.mp hF_nodup
  have hFL_nodup : (F_L.map Prod.fst).Nodup := hp_map.of_append_left.of_append_left
  have hFR_nodup : (F_R.map Prod.fst).Nodup := hp_map.of_append_left.of_append_right
  have hFL_clique : ∀ u ∈ F_L.map Prod.fst, ∀ v ∈ F_L.map Prod.fst, u ≠ v → Γ.Adj u v := by
    intro u hu v hv hne
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
    exact hF_clique a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 hne
  have hFR_clique : ∀ u ∈ (F_R.map Prod.fst).reverse, ∀ v ∈ (F_R.map Prod.fst).reverse,
      u ≠ v → Γ.Adj u v := by
    intro u hu v hv hne
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hu)
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv)
    exact hF_clique a (List.mem_filter.mp (List.mem_filter.mp ha).1).1 b
      (List.mem_filter.mp (List.mem_filter.mp hb).1).1 hne
  obtain ⟨K_L, W₁, hsh₁, hKL_fst⟩ := peel_front_clique (F_L.map Prod.fst) W hFL_nodup hFL_clique
    fun u hu ↦ by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hu
      exact (hpL_spec s).mp (List.mem_filter.mp hs).2
  have hFR_disj : ∀ s ∈ F_R, s.1 ∉ F_L.map Prod.fst := fun s hs hmem ↦ by
    obtain ⟨a, ha, has⟩ := List.mem_map.mp hmem
    have hps_f : pL s = false := Bool.eq_false_iff.mpr (by
      simpa using (List.mem_filter.mp (List.mem_filter.mp hs).1).2)
    obtain ⟨t, M, hta, hshM⟩ := (hpL_spec a).mp (List.mem_filter.mp ha).2
    have hpa_f : pL s = true := (hpL_spec s).mpr ⟨t, M, hta.trans has, hshM⟩
    simp [hpa_f] at hps_f
  obtain ⟨W_mid, K_R, hsh₂, hKR_fst⟩ := peel_back_clique (F_R.map Prod.fst).reverse W₁
    (List.nodup_reverse.mpr hFR_nodup) hFR_clique fun u hu ↦ by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hu)
      obtain ⟨t, M, hts, hshM⟩ := (hpR_spec s).mp (List.mem_filter.mp hs).2
      obtain ⟨M₁, hshM₁⟩ := peel_back_after_front (hsh₁.symm.trans hshM)
        (hts ▸ hKL_fst ▸ hFR_disj s hs)
      exact ⟨t, M₁, hts, hshM₁⟩
  rw [List.reverse_reverse] at hKR_fst
  have hsh_W : SyllableShuffleEquiv Γ W (K_L ++ W_mid ++ K_R) := by
    simpa [List.append_assoc] using hsh₁.trans (hsh₂.append_left K_L)
  have hKL_len : K_L.length = F_L.length := by simpa using congrArg List.length hKL_fst
  have hKR_len : K_R.length = F_R.length := by simpa using congrArg List.length hKR_fst
  obtain ⟨L_diff, hLd_fst, hLd_eval⟩ := clique_inv_mul_eq F_L K_L hFL_nodup
    (fun a ha b hb ↦ hF_clique a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1)
    hKL_fst fun i hiF hiK heq ↦ by
      have hget_fst : (K_L[i]'hiK).1 = (F_L[i]'hiF).1 := by
        have h1 := congrArg (fun l : List V ↦ l[i]?) hKL_fst
        simpa [List.getElem?_eq_getElem hiK, List.getElem?_eq_getElem hiF] using h1
      have hKL_eq : K_L[i]'hiK = F_L[i]'hiF := Prod.ext hget_fst (Subtype.ext heq.symm)
      have hsh_front : SyllableShuffleEquiv Γ W ((F_L[i]'hiF) ::
          (K_L.take i ++ K_L.drop (i + 1) ++ W₁)) := by
        have hK_eq : K_L = K_L.take i ++ K_L[i] :: K_L.drop (i + 1) := by
          have h1 := (List.take_append_drop i K_L).symm
          rwa [← List.cons_getElem_drop_succ (h := hiK)] at h1
        refine hsh₁.trans ?_
        conv_lhs => rw [hK_eq, hKL_eq]
        simpa [List.append_assoc] using (SyllableShuffleEquiv.cons_append_of_adj
          (pre := K_L.take i) (F_L[i]'hiF) (K_L.drop (i + 1) ++ W₁) fun a ha ↦ by
          obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp ha
          have hr_lt : r < i := by rw [List.length_take, lt_min_iff] at hr; exact hr.1
          have hrK : r < K_L.length := lt_trans hr_lt hiK
          have hne_i : (K_L[r]'hrK).1 ≠ (F_L[i]'hiF).1 :=
            list_fst_ne_of_nodup hFL_nodup hKL_fst hiF hrK hr_lt.ne
          obtain ⟨f, hf, hkf⟩ := List.mem_map.mp
            (hKL_fst ▸ List.mem_map_of_mem (List.getElem_mem hrK))
          change Γ.Adj (F_L[i]'hiF).1 (K_L.take i)[r].1
          rw [List.getElem_take, ← hkf]
          exact hF_clique _ (List.mem_filter.mp (List.getElem_mem hiF)).1 _
            (List.mem_filter.mp hf).1 (hkf ▸ hne_i.symm)).symm
      exact hno_front _ (List.mem_filter.mp (List.getElem_mem hiF)).1 _ hsh_front
  obtain ⟨R_diff, hRd_fst, hRd_eval⟩ := clique_mul_eq K_R F_R hFR_nodup
    (fun a ha b hb ↦ hF_clique a (List.mem_filter.mp (List.mem_filter.mp ha).1).1
      b (List.mem_filter.mp (List.mem_filter.mp hb).1).1) hKR_fst fun i hiK hiF heq ↦ by
      have hget_fst : (K_R[i]'hiK).1 = (F_R[i]'hiF).1 := by
        have h1 := congrArg (fun l : List V ↦ l[i]?) hKR_fst
        simpa [List.getElem?_eq_getElem hiK, List.getElem?_eq_getElem hiF] using h1
      have hKR_eq : K_R[i]'hiK = revInvSyllable (F_R[i]'hiF) :=
        Prod.ext hget_fst (Subtype.ext (by simp [revInvSyllable]; omega))
      have hsh_back : SyllableShuffleEquiv Γ W ((K_L ++ W_mid ++ K_R.take i ++ K_R.drop (i + 1)) ++
          [revInvSyllable (F_R[i]'hiF)]) := by
        have hK_eq : K_R = K_R.take i ++ K_R[i] :: K_R.drop (i + 1) := by
          have h1 := (List.take_append_drop i K_R).symm
          rwa [← List.cons_getElem_drop_succ (h := hiK)] at h1
        refine hsh_W.trans ?_
        conv_lhs => rw [hK_eq, hKR_eq]
        simpa [List.append_assoc] using (SyllableShuffleEquiv.cons_append_of_adj
          (pre := K_R.drop (i + 1)) (revInvSyllable (F_R[i]'hiF)) [] fun a ha ↦ by
            obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp ha
            have hr_lt : i + 1 + r < K_R.length := by rw [List.length_drop] at hr; omega
            have hne_i : (K_R[i + 1 + r]'hr_lt).1 ≠ (F_R[i]'hiF).1 :=
              list_fst_ne_of_nodup hFR_nodup hKR_fst hiF hr_lt (by omega)
            obtain ⟨f, hf, hkf⟩ := List.mem_map.mp
              (hKR_fst ▸ List.mem_map_of_mem (List.getElem_mem hr_lt))
            change Γ.Adj (revInvSyllable (F_R[i]'hiF)).1 (K_R.drop (i + 1))[r].1
            rw [List.getElem_drop]; dsimp only [revInvSyllable]; rw [← hkf]
            exact hF_clique _ (List.mem_filter.mp (List.mem_filter.mp (List.getElem_mem hiF)).1).1
              _ (List.mem_filter.mp (List.mem_filter.mp hf).1).1
              (hkf ▸ hne_i.symm)).append_left (K_L ++ W_mid ++ K_R.take i)
      exact hno_back _ (List.mem_filter.mp (List.mem_filter.mp (List.getElem_mem hiF)).1).1 _
        hsh_back
  exact ⟨K_L, W_mid, K_R, L_diff, R_diff, hsh_F, hsh_W, hKL_fst, hKR_fst,
    hLd_fst, hRd_fst, hLd_eval, hRd_eval⟩

private lemma conj_clique_mid_side_conds {Γ : SimpleGraph V}
    {W K_L W_mid K_R F L R_part : List (Syllable V)} (pL pR : Syllable V → Bool)
    (hpL_spec : ∀ s : Syllable V, pL s = true ↔
      ∃ (t : Syllable V) (M : List (Syllable V)), t.1 = s.1 ∧ SyllableShuffleEquiv Γ W (t :: M))
    (hpR_spec : ∀ s : Syllable V, pR s = true ↔
      ∃ (t : Syllable V) (M : List (Syllable V)), t.1 = s.1 ∧ SyllableShuffleEquiv Γ W (M ++ [t]))
    (hW : IsCyclicallyReducedSyllableWord Γ W)
    (hF_clique : ∀ a ∈ F, ∀ b ∈ F, a.1 ≠ b.1 → Γ.Adj a.1 b.1)
    (hno_comm : ∀ s ∈ F, ∃ w ∈ W, w.1 ≠ s.1 ∧ ¬ Γ.Adj s.1 w.1)
    (hsh_W : SyllableShuffleEquiv Γ W (K_L ++ W_mid ++ K_R))
    (hKL_fst : K_L.map Prod.fst = (F.filter pL).map Prod.fst)
    (hKR_fst : K_R.map Prod.fst = ((F.filter fun s ↦ !pL s).filter pR).map Prod.fst)
    (hL_sub : ∀ a ∈ L, ∃ f ∈ F, a.1 = f.1) (hR_sub : ∀ b ∈ R_part, ∃ f ∈ F, b.1 = f.1) :
    (∀ a ∈ L, (∃ k ∈ K_L, k.1 = a.1) ∨ ¬ ∃ (t : Syllable V) (M : List (Syllable V)),
      t.1 = a.1 ∧ SyllableShuffleEquiv Γ W_mid (t :: M)) ∧
    (∀ b ∈ R_part, (∃ k ∈ K_R, k.1 = b.1) ∨ ¬ ∃ (t : Syllable V) (M : List (Syllable V)),
      t.1 = b.1 ∧ SyllableShuffleEquiv Γ W_mid (M ++ [t])) := by
  let F_L := F.filter pL
  let F_R := (F.filter fun s ↦ !pL s).filter pR
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨f, hf, haf⟩ := hL_sub a ha
    by_cases hfL : f ∈ F_L
    · obtain ⟨k, hk, hkf⟩ := List.mem_map.mp (hKL_fst.symm ▸ List.mem_map_of_mem hfL)
      exact Or.inl ⟨k, hk, hkf.trans haf.symm⟩
    · refine Or.inr fun ⟨t, M, hta, hshM⟩ ↦ ?_
      have hpL : pL f = false := Bool.eq_false_iff.mpr fun ht ↦ hfL (List.mem_filter.mpr ⟨hf, ht⟩)
      have hadj_KL' : ∀ x ∈ K_L, Γ.Adj t.1 x.1 := fun x hx ↦ by
        obtain ⟨f', hf', hxf'⟩ := List.mem_map.mp (hKL_fst ▸ List.mem_map_of_mem hx)
        have hne : f.1 ≠ f'.1 := fun heq ↦ hfL (by
          obtain ⟨u, Mu, huf', hshMu⟩ := (hpL_spec f').mp (List.mem_filter.mp hf').2
          exact List.mem_filter.mpr ⟨hf, (hpL_spec f).mpr ⟨u, Mu, huf'.trans heq.symm, hshMu⟩⟩)
        exact (hta.trans haf).symm ▸ hxf'.symm ▸ hF_clique f hf f' (List.mem_filter.mp hf').1 hne
      have hsh_W' : SyllableShuffleEquiv Γ W (t :: (K_L ++ M ++ K_R)) :=
        hsh_W.trans (((hshM.append_left K_L).trans
          (SyllableShuffleEquiv.cons_append_of_adj t M hadj_KL').symm).append_right K_R)
      have hpL_t : pL f = true := (hpL_spec f).mpr ⟨t, K_L ++ M ++ K_R, hta.trans haf, hsh_W'⟩
      simp [hpL_t] at hpL
  · obtain ⟨f, hf, hbf⟩ := hR_sub b hb
    by_cases hfR : f ∈ F_R
    · obtain ⟨k, hk, hkf⟩ := List.mem_map.mp (hKR_fst.symm ▸ List.mem_map_of_mem hfR)
      exact Or.inl ⟨k, hk, hkf.trans hbf.symm⟩
    · refine Or.inr fun ⟨t, M, htb, hshM⟩ ↦ ?_
      have hno_both : pL f = true → pR f = true → False := fun h1 h2 ↦ by
        obtain ⟨t₁, M₁, ht₁, hsh₁'⟩ := (hpR_spec f).mp h2
        obtain ⟨t₀, M₀, ht₀, hsh₀'⟩ := (hpL_spec f).mp h1
        obtain ⟨w, hwW, hwf, hna⟩ := hno_comm f hf
        exact hna (not_both_front_and_back_of_isCyclicallyReduced hW hsh₀' hsh₁'
          (ht₀.trans ht₁.symm) w hwW (ht₀.symm ▸ hwf) |> (ht₀ ▸ ·))
      have hpR : pR f = false := Bool.eq_false_iff.mpr fun ht ↦ by
        by_cases hL : pL f = true
        · exact hno_both hL ht
        · exact hfR (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hf, by simp [hL]⟩, ht⟩)
      have hadj_KR : ∀ x ∈ K_R, Γ.Adj t.1 x.1 := fun x hx ↦ by
        obtain ⟨f', hf', hxf'⟩ := List.mem_map.mp (hKR_fst ▸ List.mem_map_of_mem hx)
        have hne : f.1 ≠ f'.1 := fun heq ↦ by
          obtain ⟨u, Mu, huf', hshMu⟩ := (hpR_spec f').mp (List.mem_filter.mp hf').2
          have hpfR : pR f = true := (hpR_spec f).mpr ⟨u, Mu, huf'.trans heq.symm, hshMu⟩
          simp [hpfR] at hpR
        exact (htb.trans hbf).symm ▸ hxf'.symm ▸
          hF_clique f hf f' (List.mem_filter.mp (List.mem_filter.mp hf').1).1 hne
      have hsh_W' : SyllableShuffleEquiv Γ W ((K_L ++ M ++ K_R) ++ [t]) := by
        refine hsh_W.trans ?_
        simpa [List.append_assoc] using ((hshM.append_right K_R).trans (by
          simpa [List.append_assoc] using (SyllableShuffleEquiv.cons_append_of_adj t []
            (by simpa using hadj_KR)).append_left M)).append_left K_L
      have hpR_t : pR f = true := (hpR_spec f).mpr ⟨t, K_L ++ M ++ K_R, htb.trans hbf, hsh_W'⟩
      simp [hpR_t] at hpR

private lemma conj_clique_reduced_gt {Γ : SimpleGraph V} {W F : List (Syllable V)}
    (hW : IsCyclicallyReducedSyllableWord Γ W) (hF_ne : F ≠ [])
    (hF_nodup : (F.map Prod.fst).Nodup)
    (hF_clique : ∀ a ∈ F, ∀ b ∈ F, a.1 ≠ b.1 → Γ.Adj a.1 b.1)
    (hno_comm : ∀ s ∈ F, ∃ w ∈ W, w.1 ≠ s.1 ∧ ¬ Γ.Adj s.1 w.1)
    (hno_front : ∀ s ∈ F, ∀ M, ¬ SyllableShuffleEquiv Γ W (s :: M))
    (hno_back : ∀ s ∈ F, ∀ M, ¬ SyllableShuffleEquiv Γ W (M ++ [revInvSyllable s])) :
    ∃ L W_mid R_part : List (Syllable V),
      IsReducedSyllableWord Γ (L ++ W_mid ++ R_part) ∧
      evalSyllableWord Γ (L ++ W_mid ++ R_part) =
        (evalSyllableWord Γ F)⁻¹ * evalSyllableWord Γ W * evalSyllableWord Γ F ∧
      (∀ a ∈ L, ∃ f ∈ F, a.1 = f.1) ∧ (∀ f ∈ F, ∃ a ∈ L, a.1 = f.1) ∧
      (∀ b ∈ R_part, ∃ f ∈ F, b.1 = f.1) ∧ (∀ f ∈ F, ∃ b ∈ R_part, b.1 = f.1) ∧
      W.length < (L ++ W_mid ++ R_part).length := by
  classical
  let pL : Syllable V → Bool := fun s ↦
    decide (∃ (t : Syllable V) (M : List (Syllable V)),
      t.1 = s.1 ∧ SyllableShuffleEquiv Γ W (t :: M))
  let pR : Syllable V → Bool := fun s ↦
    decide (∃ (t : Syllable V) (M : List (Syllable V)),
      t.1 = s.1 ∧ SyllableShuffleEquiv Γ W (M ++ [t]))
  let F_L := F.filter pL
  let F_rest := F.filter fun s ↦ !pL s
  let F_R := F_rest.filter pR
  let F_0 := F_rest.filter fun s ↦ !pR s
  obtain ⟨K_L, W_mid, K_R, L_diff, R_diff, hsh_F, hsh_W, hKL_fst, hKR_fst, hLd_fst, hRd_fst,
    hLd_eval, hRd_eval⟩ := conj_clique_peel hF_nodup hF_clique hno_front hno_back pL pR
    (fun s ↦ by simp [pL]) (fun s ↦ by simp [pR])
  let L := revInvWord F_0 ++ revInvWord F_R ++ L_diff
  let R_part := R_diff ++ F_0 ++ F_L
  have hFL_sub : ∀ a ∈ F_L, a ∈ F := fun _ ha ↦ (List.mem_filter.mp ha).1
  have hFR_sub : ∀ a ∈ F_R, a ∈ F := fun _ ha ↦ (List.mem_filter.mp (List.mem_filter.mp ha).1).1
  have hF0_sub : ∀ a ∈ F_0, a ∈ F := fun _ ha ↦ (List.mem_filter.mp (List.mem_filter.mp ha).1).1
  have hF_in_F : ∀ s ∈ F, s ∈ F_L ∨ s ∈ F_R ∨ s ∈ F_0 := fun s hs ↦ by
    by_cases h1 : pL s = true
    · exact Or.inl (List.mem_filter.mpr ⟨hs, h1⟩)
    · have hs_rest : s ∈ F_rest := List.mem_filter.mpr ⟨hs, by simp [h1]⟩
      by_cases h2 : pR s = true
      · exact Or.inr (Or.inl (List.mem_filter.mpr ⟨hs_rest, h2⟩))
      · exact Or.inr (Or.inr (List.mem_filter.mpr ⟨hs_rest, by simp [h2]⟩))
  have hL_sub : ∀ a ∈ L, ∃ f ∈ F, a.1 = f.1 := by
    intro a ha; simp only [L, List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ha; exact ⟨f, hF0_sub f (List.mem_reverse.mp hf), rfl⟩
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ha; exact ⟨f, hFR_sub f (List.mem_reverse.mp hf), rfl⟩
    · obtain ⟨f, hf, hfa⟩ := List.mem_map.mp (hLd_fst ▸ List.mem_map_of_mem ha)
      exact ⟨f, hFL_sub f hf, hfa.symm⟩
  have hR_sub : ∀ b ∈ R_part, ∃ f ∈ F, b.1 = f.1 := by
    intro b hb; simp only [R_part, List.mem_append] at hb
    rcases hb with (hb | hb) | hb
    · obtain ⟨f, hf, hfb⟩ := List.mem_map.mp (hRd_fst ▸ List.mem_map_of_mem hb)
      exact ⟨f, hFR_sub f hf, hfb.symm⟩
    · exact ⟨b, hF0_sub b hb, rfl⟩
    · exact ⟨b, hFL_sub b hb, rfl⟩
  have hF_in_L : ∀ f ∈ F, ∃ a ∈ L, a.1 = f.1 := fun f hf ↦ by
    rcases hF_in_F f hf with h | h | h
    · obtain ⟨a, ha, haf⟩ := List.mem_map.mp (hLd_fst.symm ▸ List.mem_map_of_mem h)
      exact ⟨a, List.mem_append_right _ ha, haf⟩
    · exact ⟨revInvSyllable f, List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem (List.mem_reverse.mpr h))), rfl⟩
    · exact ⟨revInvSyllable f, List.mem_append_left _ (List.mem_append_left _
        (List.mem_map_of_mem (List.mem_reverse.mpr h))), rfl⟩
  have hF_in_R : ∀ f ∈ F, ∃ b ∈ R_part, b.1 = f.1 := fun f hf ↦ by
    rcases hF_in_F f hf with h | h | h
    · exact ⟨f, List.mem_append_right _ h, rfl⟩
    · obtain ⟨b, hb, hbf⟩ := List.mem_map.mp (hRd_fst.symm ▸ List.mem_map_of_mem h)
      exact ⟨b, List.mem_append_left _ (List.mem_append_left _ hb), hbf⟩
    · exact ⟨f, List.mem_append_left _ (List.mem_append_right _ h), rfl⟩
  have hp_F : (F.map Prod.fst).Perm
      (F_L.map Prod.fst ++ F_R.map Prod.fst ++ F_0.map Prod.fst) := by
    have hp := hsh_F.perm.map Prod.fst
    rw [List.map_append, List.map_append] at hp
    exact hp
  have hL_fst_perm : (L.map Prod.fst).Perm (F.map Prod.fst) := by
    have hL_fst : L.map Prod.fst = (F_0.map Prod.fst).reverse ++
        (F_R.map Prod.fst).reverse ++ F_L.map Prod.fst := by
      dsimp only [L]
      rw [List.map_append, List.map_append]
      have hL1 : (revInvWord F_0).map Prod.fst = (F_0.map Prod.fst).reverse := by
        simp [revInvWord, revInvSyllable, Function.comp_def]
      have hL2 : (revInvWord F_R).map Prod.fst = (F_R.map Prod.fst).reverse := by
        simp [revInvWord, revInvSyllable, Function.comp_def]
      rw [hL1, hL2, hLd_fst]
    rw [hL_fst]
    have hp1 : ((F_0.map Prod.fst).reverse ++ (F_R.map Prod.fst).reverse ++
        F_L.map Prod.fst).Perm (F_0.map Prod.fst ++ F_R.map Prod.fst ++ F_L.map Prod.fst) :=
      ((List.reverse_perm _).append (List.reverse_perm _)).append (.refl _)
    have hp2a : (F_0.map Prod.fst ++ F_R.map Prod.fst ++ F_L.map Prod.fst).Perm
        (F_L.map Prod.fst ++ (F_0.map Prod.fst ++ F_R.map Prod.fst)) := List.perm_append_comm
    have hp2b : (F_L.map Prod.fst ++ (F_0.map Prod.fst ++ F_R.map Prod.fst)).Perm
        (F_L.map Prod.fst ++ (F_R.map Prod.fst ++ F_0.map Prod.fst)) :=
      List.perm_append_comm.append_left _
    have hp2 : (F_0.map Prod.fst ++ F_R.map Prod.fst ++ F_L.map Prod.fst).Perm
        (F_L.map Prod.fst ++ F_R.map Prod.fst ++ F_0.map Prod.fst) := by
      rw [List.append_assoc (F_L.map Prod.fst)]
      exact hp2a.trans hp2b
    exact hp1.trans (hp2.trans hp_F.symm)
  have hR_fst_perm : (R_part.map Prod.fst).Perm (F.map Prod.fst) := by
    have hR_fst : R_part.map Prod.fst =
        F_R.map Prod.fst ++ F_0.map Prod.fst ++ F_L.map Prod.fst := by
      dsimp only [R_part]
      rw [List.map_append, List.map_append, hRd_fst]
    rw [hR_fst]
    have hpR1 : (F_R.map Prod.fst ++ F_0.map Prod.fst ++ F_L.map Prod.fst).Perm
        (F_L.map Prod.fst ++ (F_R.map Prod.fst ++ F_0.map Prod.fst)) := List.perm_append_comm
    rw [← List.append_assoc] at hpR1
    exact hpR1.trans hp_F.symm
  have hp_KL : (K_L.map Prod.fst).Nodup :=
    hKL_fst ▸ (hp_F.nodup_iff.mp hF_nodup).of_append_left.of_append_left
  have hp_KR : (K_R.map Prod.fst).Nodup :=
    hKR_fst ▸ (hp_F.nodup_iff.mp hF_nodup).of_append_left.of_append_right
  have hside := conj_clique_mid_side_conds pL pR (fun s ↦ by simp [pL]) (fun s ↦ by simp [pR])
    hW hF_clique hno_comm hsh_W hKL_fst hKR_fst hL_sub hR_sub
  have hred_mid : IsReducedSyllableWord Γ (L ++ W_mid ++ R_part) :=
    isReducedSyllableWord_conj_middle hsh_W
      ((hsh_W.isReducedSyllableWord_iff).mp hW.isReducedSyllableWord)
      hF_clique hno_comm hL_sub (hL_fst_perm.nodup_iff.mpr hF_nodup)
      (hR_fst_perm.nodup_iff.mpr hF_nodup)
      (fun k hk ↦ by
        obtain ⟨f, hf, hkf⟩ := List.mem_map.mp (hKL_fst ▸ List.mem_map_of_mem hk)
        exact ⟨f, hFL_sub f hf, hkf.symm⟩) hp_KL
      (fun k hk ↦ by
        obtain ⟨f, hf, hkf⟩ := List.mem_map.mp (hKR_fst ▸ List.mem_map_of_mem hk)
        exact ⟨f, hFR_sub f hf, hkf.symm⟩) hp_KR hside.1 hside.2
  have hlen_gt : W.length < (L ++ W_mid ++ R_part).length := by
    have hW_len : W.length = K_L.length + W_mid.length + K_R.length := by
      rw [hsh_W.length_eq, List.length_append, List.length_append]
    have hKL_len : K_L.length = F_L.length := by
      have := congrArg List.length hKL_fst; rwa [List.length_map, List.length_map] at this
    have hKR_len : K_R.length = F_R.length := by
      have := congrArg List.length hKR_fst; rwa [List.length_map, List.length_map] at this
    have hLd_len : L_diff.length = F_L.length := by
      have := congrArg List.length hLd_fst; rwa [List.length_map, List.length_map] at this
    have hRd_len : R_diff.length = F_R.length := by
      have := congrArg List.length hRd_fst; rwa [List.length_map, List.length_map] at this
    have hF_len : F.length = F_L.length + F_R.length + F_0.length := by
      rw [hsh_F.length_eq, List.length_append, List.length_append]
    have hF_pos : 0 < F.length := List.length_pos_iff.mpr hF_ne
    simp only [L, R_part, List.length_append, revInvWord, List.length_map, List.length_reverse,
      hLd_len, hRd_len] at *
    omega
  exact ⟨L, W_mid, R_part, hred_mid, conj_clique_eval_eq hF_clique hsh_F hsh_W hFL_sub hFR_sub
    hF0_sub hLd_eval hRd_eval hF_nodup, hL_sub, hF_in_L, hR_sub, hF_in_R, hlen_gt⟩

/-- Peeling-or-length-increase dichotomy for conjugating a cyclically `Γ`-reduced syllable word `W`
by a nonempty `Γ`-reduced syllable word `Wh`: either some syllable `s` can be shuffled to the front
of `Wh` (`Wh ≡_sh s :: Wh'`) such that `s` commutes with `W` or cyclically rotates `W`, or the
conjugate `(evalSyllableWord Γ Wh)⁻¹ * evalSyllableWord Γ W * evalSyllableWord Γ Wh` has syllable
length strictly greater than `W.length`. -/
theorem IsCyclicallyReducedSyllableWord.conj_peel_or_syllableLength_gt {Γ : SimpleGraph V}
    {W Wh : List (Syllable V)} (hW : IsCyclicallyReducedSyllableWord Γ W)
    (hWh : IsReducedSyllableWord Γ Wh) (hWh_ne : Wh ≠ []) :
    (∃ (s : Syllable V) (Wh' : List (Syllable V)),
      SyllableShuffleEquiv Γ Wh (s :: Wh') ∧ IsReducedSyllableWord Γ Wh' ∧
      Wh'.length + 1 = Wh.length ∧
      ((∀ w ∈ W, w.1 ≠ s.1 → Γ.Adj s.1 w.1) ∨
        (∃ M, SyllableShuffleEquiv Γ W (s :: M)) ∨
        (∃ M, SyllableShuffleEquiv Γ W (M ++ [(s.1, ⟨-s.2.val, neg_ne_zero.mpr s.2.property⟩)])))) ∨
    W.length < syllableLength ((evalSyllableWord Γ Wh)⁻¹ * evalSyllableWord Γ W *
      evalSyllableWord Γ Wh) := by
  set F := (splitFrontAdjAux Γ [] Wh).1
  set R := (splitFrontAdjAux Γ [] Wh).2
  have hspec := splitFrontAdjAux_spec (Γ := Γ) [] Wh
  dsimp only at hspec
  rcases hspec with ⟨hsh_Wh, _, hF_clique, hR_obs⟩
  have hFR_red : IsReducedSyllableWord Γ (F ++ R) := (hsh_Wh.isReducedSyllableWord_iff).mp hWh
  have hF_nodup : (F.map Prod.fst).Nodup :=
    nodup_map_fst_of_adj F (hFR_red.of_prefix ⟨R, rfl⟩) hF_clique
  by_cases hgood : ∃ s ∈ F, (∀ w ∈ W, w.1 ≠ s.1 → Γ.Adj s.1 w.1) ∨
      (∃ M, SyllableShuffleEquiv Γ W (s :: M)) ∨
      (∃ M, SyllableShuffleEquiv Γ W (M ++ [revInvSyllable s]))
  · obtain ⟨s, hsF, hcond⟩ := hgood
    obtain ⟨pre, suf, hF_eq⟩ := List.append_of_mem hsF
    let Wh' := pre ++ suf ++ R
    have hsh_Wh' : SyllableShuffleEquiv Γ Wh (s :: Wh') := hsh_Wh.trans (by
      change SyllableShuffleEquiv Γ (F ++ R) (s :: Wh')
      rw [hF_eq]
      simpa [Wh', List.append_assoc] using (SyllableShuffleEquiv.cons_append_of_adj s (suf ++ R)
        fun a ha ↦ (hF_clique s hsF a (by change a ∈ F; rw [hF_eq]; exact List.mem_append_left _ ha)
          fun heq ↦ by
          have hnd := hF_nodup
          rw [hF_eq, List.map_append, List.map_cons, List.nodup_append] at hnd
          exact hnd.2.2 a.1 (List.mem_map_of_mem ha) s.1 List.mem_cons_self heq.symm)).symm)
    have hWh'_red : IsReducedSyllableWord Γ Wh' :=
      ((hsh_Wh'.isReducedSyllableWord_iff).mp hWh).of_suffix ⟨[s], rfl⟩
    have hWh'_len : Wh'.length + 1 = Wh.length := by
      have hlen := hsh_Wh'.length_eq; rw [List.length_cons] at hlen; omega
    exact Or.inl ⟨s, Wh', hsh_Wh', hWh'_red, hWh'_len, hcond⟩
  · refine Or.inr ?_
    have hR_obs' : ∀ i : Fin R.length, (∃ f ∈ F, ¬ Γ.Adj (R[i]).1 f.1) ∨
        (∃ j : Fin R.length, j < i ∧ ¬ Γ.Adj (R[i]).1 (R[j]).1) := fun i ↦ by
      rcases hR_obs i.val i.isLt with ⟨v, hv, _⟩ | h | ⟨j, hji, hna⟩
      · cases hv
      · exact Or.inl h
      · exact Or.inr ⟨⟨j, lt_trans hji i.isLt⟩, hji, hna⟩
    have hF_ne : F ≠ [] := by
      rcases Wh with _ | ⟨_, _⟩
      · exact (hWh_ne rfl).elim
      · simp [F, splitFrontAdjAux]
    push Not at hgood
    have hno_comm : ∀ s ∈ F, ∃ w ∈ W, w.1 ≠ s.1 ∧ ¬ Γ.Adj s.1 w.1 := fun s hs ↦ (hgood s hs).1
    obtain ⟨L, W_mid, R_part, hred_mid, heval_mid, hL_sub, hF_in_L, hR_sub, hF_in_R, hlen_gt⟩ :=
      conj_clique_reduced_gt hW hF_ne hF_nodup hF_clique hno_comm
        (fun s hs ↦ (hgood s hs).2.1) (fun s hs ↦ (hgood s hs).2.2)
    have hred_full : IsReducedSyllableWord Γ (revInvWord R ++ (L ++ W_mid ++ R_part) ++ R) :=
      isReducedSyllableWord_sandwich_of_splitFront hFR_red hF_nodup hF_clique hR_obs'
        hred_mid hL_sub hF_in_L hR_sub hF_in_R
    have heval_full : evalSyllableWord Γ (revInvWord R ++ (L ++ W_mid ++ R_part) ++ R) =
        (evalSyllableWord Γ Wh)⁻¹ * evalSyllableWord Γ W * evalSyllableWord Γ Wh := by
      have hWh_eval : evalSyllableWord Γ Wh = evalSyllableWord Γ F * evalSyllableWord Γ R := by
        simpa [F, R, evalSyllableWord_append] using hsh_Wh.evalSyllableWord_eq
      rw [hWh_eval, evalSyllableWord_append, evalSyllableWord_append, evalSyllableWord_revInvWord,
        heval_mid, mul_inv_rev]
      simp [mul_assoc]
    rw [← heval_full, syllableLength_evalSyllableWord_of_isReducedSyllableWord hred_full]
    simp only [List.length_append] at hlen_gt ⊢; omega

end ConjugacyReduction

end RightAngledArtinGroup

end SimpleGraph

end
