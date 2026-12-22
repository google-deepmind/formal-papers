module

public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import PaperLib.Dynamics.HybridSystem.Preisach.Staircase

/-!
# Extremum Stack Uniqueness, Indicator Decoder, Finiteness, and Canonical Words

Uniqueness, reconstruction, finiteness, and canonical alternating word representations for the
Preisach alternating extremum stack:

1. **Pair-membership uniqueness (`Dynamics.ExtremumStack.ext_mem_pairs`)**:
   two alternating extremum stacks containing the exact same set of `(M, m)` pairs are equal.
2. **Staircase region uniqueness (`Dynamics.ExtremumStack.ext_staircaseRegion`,
   `Dynamics.ExtremumStack.ext_staircaseRegion_grid`)**: two stacks with thresholds in $[0, 1]$
   (in particular, discrete grid stacks in `ExtremumStack (PreisachGrid L)`) inducing identical
   staircase active regions $A(\Pi_1) = A(\Pi_2)$ are equal.
3. **Indicator decoder and finiteness (`Dynamics.stackOfIndicators`,
   `Dynamics.stackOfIndicators_pairs`, `Dynamics.mem_pairs_of_stackOfIndicators_eq_some`)**:
   computable reconstruction of `s : ExtremumStack α` from its indicator family
   $\{\mathbf{1}_{(M, m) \in s}\}_{(M, m) \in \alpha^2}$ and `Fintype (ExtremumStack α)` over finite
   alphabets.
4. **Canonical alternating word surjectivity (`Dynamics.ExtremumStack.canonicalWord`,
   `Dynamics.extremumStack_canonicalWord`, `Dynamics.surjective_extremumStack`)**:
   explicit right inverse $s \mapsto w(s)$ satisfying $\Pi(w(s)) = s$ for every
   $s : \mathrm{ExtremumStack}\,\alpha$.

## Main declarations

- `Dynamics.ExtremumStack.ext_mem_pairs`: pair-membership uniqueness of alternating extremum stacks.
- `Dynamics.ExtremumStack.ext_staircaseRegion`,
  `Dynamics.ExtremumStack.ext_staircaseRegion_grid`: staircase active region uniqueness.
- `Dynamics.stackPairRel`, `Dynamics.stackFromList?`, `Dynamics.equivValidFinset`:
  canonical pair order, list validator, and equivalence with valid sorted pair sets.
- `Dynamics.stackOfIndicators`, `Dynamics.stackOfIndicators_def`,
  `Dynamics.stackOfIndicators_pairs`, `Dynamics.mem_pairs_of_stackOfIndicators_eq_some`:
  indicator-family stack reconstruction and finite cardinality.
- `Dynamics.ExtremumStack.canonicalWord`, `Dynamics.ExtremumStack.canonicalWord_def`,
  `Dynamics.ExtremumStack.canonicalWord_singleton`, `Dynamics.extremumStack_canonicalWord`,
  `Dynamics.surjective_extremumStack`: canonical alternating word right inverse and surjectivity.

## References

* Piotr Frydrych, *The Preisach Extremum Stack is a Shannon-Minimal Sufficient Statistic for
  Rate-Independent Functionals*, arXiv:2606.04784 (2026) (source licensed under CC BY 4.0).
-/

public section

open Set

namespace Dynamics

section UniquenessAndCanonicalWord

/-- Total linear order on pairs used to canonically sort pair sets of extremum stacks. -/
def stackPairRel {α : Type*} [LinearOrder α] (p q : α × α) : Prop :=
  q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 ≤ p.2)

instance {α : Type*} [LinearOrder α] : DecidableRel (stackPairRel (α := α)) :=
  fun p q ↦ inferInstanceAs (Decidable (q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 ≤ p.2)))

instance instIsTransStackPairRel {α : Type*} [LinearOrder α] :
    IsTrans (α × α) (stackPairRel (α := α)) := by
  refine ⟨fun a b c hab hbc ↦ ?_⟩
  rcases hab with hab | ⟨hab1, hab2⟩ <;> rcases hbc with hbc | ⟨hbc1, hbc2⟩
  · exact Or.inl (lt_trans hbc hab)
  · rw [stackPairRel, hbc1]
    exact Or.inl hab
  · rw [stackPairRel, ← hab1]
    exact Or.inl hbc
  · exact Or.inr ⟨hbc1.trans hab1, hbc2.trans hab2⟩

instance instAntisymmStackPairRel {α : Type*} [LinearOrder α] :
    Std.Antisymm (stackPairRel (α := α)) := by
  refine ⟨fun a b hab hba ↦ ?_⟩
  rcases hab with hab | ⟨hab1, hab2⟩ <;> rcases hba with hba | ⟨hba1, hba2⟩
  · exact absurd (lt_trans hab hba) (lt_irrefl _)
  · rw [hba1] at hab
    exact absurd hab (lt_irrefl _)
  · rw [hab1] at hba
    exact absurd hba (lt_irrefl _)
  · exact Prod.ext hab1.symm (le_antisymm hba2 hab2)

instance instTotalStackPairRel {α : Type*} [LinearOrder α] :
    Std.Total (stackPairRel (α := α)) := by
  refine ⟨fun a b ↦ ?_⟩
  rcases lt_trichotomy b.1 a.1 with h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases le_total b.2 a.2 with h2 | h2
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
  · exact Or.inr (Or.inl h1)

private lemma sort_toFinset_pairs_eq {α : Type*} [LinearOrder α] (s : ExtremumStack α) :
    s.pairs.toFinset.sort (stackPairRel (α := α)) = s.pairs :=
  (List.toFinset_sort (stackPairRel (α := α)) s.chain_fst.pairwise.nodup).mpr
    (s.chain_fst.pairwise.imp fun h ↦ Or.inl h)

/-- Pair-membership uniqueness: two alternating extremum stacks containing the exact same set
of pairs are equal. -/
theorem ExtremumStack.ext_mem_pairs {α : Type*} [LinearOrder α]
    {s₁ s₂ : ExtremumStack α} (h : ∀ p : α × α, p ∈ s₁.pairs ↔ p ∈ s₂.pairs) :
    s₁ = s₂ := by
  ext1
  have hfs : s₁.pairs.toFinset = s₂.pairs.toFinset := by
    ext p
    simpa using h p
  rw [← sort_toFinset_pairs_eq s₁, ← sort_toFinset_pairs_eq s₂, hfs]

private def sliceAt (s : ExtremumStack ℝ) (β : ℝ) : Set ℝ :=
  {α : ℝ | (α, β) ∈ staircaseRegion s}

private def activeDom (s : ExtremumStack ℝ) : Set ℝ :=
  {β ∈ Set.Icc (0 : ℝ) 1 | (sliceAt s β).Nonempty}

private def aboveTopMax (s : ExtremumStack ℝ) : Set ℝ :=
  {β ∈ activeDom s | s.topMax < sSup (sliceAt s β)}

private lemma snd_le_of_inStaircase {lo : Option ℝ} {l : List (ℝ × ℝ)} {p : ℝ × ℝ}
    (hp : inStaircase lo l p) :
    ∃ q ∈ l, p.2 ≤ q.2 := by
  induction l generalizing lo with
  | nil => simp at hp
  | cons q rest ih =>
    rcases q with ⟨M, m⟩
    rcases hp with ⟨_, hpm, _⟩ | hrest
    · exact ⟨(M, m), List.mem_cons_self, hpm⟩
    · obtain ⟨r, hr, hpr⟩ := ih hrest
      exact ⟨r, List.mem_cons_of_mem (M, m) hr, hpr⟩

private lemma fst_lt_of_inStaircase {lo : Option ℝ} {l : List (ℝ × ℝ)} {p : ℝ × ℝ}
    (hp : inStaircase lo l p) :
    ∃ q ∈ l, p.1 < q.1 := by
  induction l generalizing lo with
  | nil => simp at hp
  | cons q rest ih =>
    rcases q with ⟨M, m⟩
    rcases hp with ⟨_, _, hpM⟩ | hrest
    · exact ⟨(M, m), List.mem_cons_self, hpM⟩
    · obtain ⟨r, hr, hpr⟩ := ih hrest
      exact ⟨r, List.mem_cons_of_mem (M, m) hr, hpr⟩

private lemma lt_of_inStaircase_some (m₀ : ℝ) {l : List (ℝ × ℝ)}
    (hsnd : l.IsChain (fun p q ↦ p.2 < q.2))
    (hhead : ∀ r ∈ l.head?, m₀ < r.2) {p : ℝ × ℝ}
    (hp : inStaircase (some m₀) l p) :
    m₀ < p.2 := by
  induction l generalizing m₀ with
  | nil => simp at hp
  | cons q rest ih =>
    rcases q with ⟨M, m⟩
    have hm₀ : m₀ < m := hhead (M, m) rfl
    rcases hp with ⟨hlt, _, _⟩ | hrest
    · exact hlt
    · exact hm₀.trans (ih m hsnd.tail (fun r hr ↦ hsnd.rel_head? hr) hrest)

private lemma sliceAt_eq_of_chain (lo : Option ℝ) (l : List (ℝ × ℝ))
    (hne : l ≠ []) (hfst : l.IsChain (fun p q ↦ q.1 < p.1))
    (hsnd : l.IsChain (fun p q ↦ p.2 < q.2))
    (hle : ∀ q ∈ l, 0 ≤ q.2 ∧ q.1 ≤ 1) (hpair_le : ∀ q ∈ l, q.2 ≤ q.1)
    {β : ℝ} (hlo : Option.elim lo True (· < β))
    (hβ_lt : β < (l.getLast hne).2 ∨
      (β ≤ (l.getLast hne).2 ∧ (l.getLast hne).2 < (l.getLast hne).1)) :
    ∃ q ∈ l, β ≤ q.2 ∧ β < q.1 ∧
      {α : ℝ | β ≤ α ∧ α ≤ 1 ∧ inStaircase lo l (α, β)} = Set.Ico β q.1 := by
  induction l generalizing lo with
  | nil => exact absurd rfl hne
  | cons q rest ih =>
    rcases q with ⟨M, m⟩
    have hM1 : M ≤ 1 := (hle (M, m) List.mem_cons_self).2
    rcases rest with - | ⟨q', rest'⟩
    · simp only [List.getLast_singleton] at hβ_lt
      have hβm : β ≤ m := by rcases hβ_lt with h | ⟨h, _⟩ <;> linarith
      have hβM : β < M := by
        rcases hβ_lt with h | ⟨h1, h2⟩
        · exact h.trans_le (hpair_le (M, m) List.mem_cons_self)
        · exact h1.trans_lt h2
      have hset : {α : ℝ | β ≤ α ∧ α ≤ 1 ∧ inStaircase lo [(M, m)] (α, β)} = Set.Ico β M := by
        ext α
        simp only [mem_ofPred_eq, inStaircase_cons, inStaircase_nil, or_false, mem_Ico]
        exact ⟨fun ⟨h1, _, _, _, h3⟩ ↦ ⟨h1, h3⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, h2.le.trans hM1, hlo, hβm, h2⟩⟩
      exact ⟨(M, m), List.mem_cons_self, hβm, hβM, hset⟩
    · have hne' : q' :: rest' ≠ [] := List.cons_ne_nil q' rest'
      rcases le_or_gt β m with hβm | hmβ
      · have hmem_last : (q' :: rest').getLast hne' ∈ q' :: rest' := List.getLast_mem hne'
        have hm_last : m < ((q' :: rest').getLast hne').2 := hsnd.rel_cons hmem_last
        have hM_last : ((q' :: rest').getLast hne').1 < M := hfst.rel_cons hmem_last
        have hle_last : ((q' :: rest').getLast hne').2 ≤ ((q' :: rest').getLast hne').1 :=
          hpair_le _ (List.mem_cons_of_mem (M, m) hmem_last)
        have hβM : β < M := by linarith
        have hnot_rest : ∀ α : ℝ, ¬ inStaircase (some m) (q' :: rest') (α, β) := by
          intro α h
          have hlt_m : m < β :=
            lt_of_inStaircase_some m hsnd.tail (fun r hr ↦ hsnd.rel_head? hr) h
          exact not_le.mpr hlt_m hβm
        have hset : {α : ℝ | β ≤ α ∧ α ≤ 1 ∧ inStaircase lo ((M, m) :: q' :: rest') (α, β)} =
            Set.Ico β M := by
          ext α
          simp only [mem_ofPred_eq, inStaircase_cons, hnot_rest, or_false, mem_Ico]
          exact ⟨fun ⟨h1, _, _, _, h3⟩ ↦ ⟨h1, h3⟩,
            fun ⟨h1, h2⟩ ↦ ⟨h1, h2.le.trans hM1, hlo, hβm, h2⟩⟩
        exact ⟨(M, m), List.mem_cons_self, hβm, hβM, hset⟩
      · have hβ_lt' : β < ((q' :: rest').getLast hne').2 ∨
            (β ≤ ((q' :: rest').getLast hne').2 ∧
              ((q' :: rest').getLast hne').2 < ((q' :: rest').getLast hne').1) := by
          simpa [List.getLast_cons hne'] using hβ_lt
        obtain ⟨r, hr_mem, hβr2, hβr1, hset'⟩ :=
          ih (some m) hne' hfst.tail hsnd.tail
            (fun r hr ↦ hle r (List.mem_cons_of_mem (M, m) hr))
            (fun r hr ↦ hpair_le r (List.mem_cons_of_mem (M, m) hr)) hmβ hβ_lt'
        have hset :
            {α : ℝ | β ≤ α ∧ α ≤ 1 ∧ inStaircase lo ((M, m) :: q' :: rest') (α, β)} =
              Set.Ico β r.1 := by
          rw [← hset']
          ext α
          have hnot_head : ¬ (Option.elim lo True (· < β) ∧ β ≤ m ∧ α < M) :=
            fun ⟨_, h1, _⟩ ↦ not_lt.mpr h1 hmβ
          simp [inStaircase_cons, hnot_head]
        exact ⟨r, List.mem_cons_of_mem (M, m) hr_mem, hβr2, hβr1, hset⟩

private lemma sliceAt_eq_Ico_of_mem (s : ExtremumStack ℝ)
    (hs : ∀ p ∈ s.pairs, 0 ≤ p.2 ∧ p.1 ≤ 1) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ_lt : β < s.currentLevel ∨ (β ≤ s.currentLevel ∧ s.currentLevel < s.topMax)) :
    ∃ q ∈ s.pairs, β ≤ q.2 ∧ β < q.1 ∧ sliceAt s β = Set.Ico β q.1 := by
  obtain ⟨q, hq, hβq2, hβq1, hset⟩ :=
    sliceAt_eq_of_chain none s.pairs s.nonempty s.chain_fst s.chain_snd hs s.last_le trivial hβ_lt
  refine ⟨q, hq, hβq2, hβq1, ?_⟩
  ext α
  simp only [sliceAt, mem_staircaseRegion_iff, mem_preisachTriangle_iff, mem_ofPred_eq]
  rw [← hset]
  simp only [mem_ofPred_eq]
  exact ⟨fun ⟨⟨_, h2, h3⟩, h4⟩ ↦ ⟨h2, h3, h4⟩, fun ⟨h2, h3, h4⟩ ↦ ⟨⟨hβ0, h2, h3⟩, h4⟩⟩

private lemma eq_singleton_zero_of_topMax_le_zero (s : ExtremumStack ℝ)
    (hs : ∀ p ∈ s.pairs, 0 ≤ p.2 ∧ p.1 ≤ 1) (htop : s.topMax ≤ 0) :
    s = ExtremumStack.singleton 0 := by
  have hcur_zero : s.currentLevel = 0 :=
    le_antisymm (s.currentLevel_le_topMax.trans htop)
      (hs s.topPair (List.getLast_mem s.nonempty)).1
  have htop_zero : s.topMax = 0 :=
    le_antisymm htop (hcur_zero ▸ s.currentLevel_le_topMax)
  rcases hp : s.pairs with - | ⟨p₁, rest⟩
  · exact absurd hp s.nonempty
  · rcases rest with - | ⟨p₂, rest'⟩
    · have htop_eq : s.topPair = p₁ := by simp [ExtremumStack.topPair_def, hp]
      have hp1_1 : p₁.1 = 0 := by simpa [ExtremumStack.topMax_def, htop_eq] using htop_zero
      have hp1_2 : p₁.2 = 0 := by
        simpa [ExtremumStack.currentLevel_def, htop_eq] using hcur_zero
      ext1
      rw [hp, ExtremumStack.pairs_singleton]
      exact congrArg List.singleton (Prod.ext hp1_1 hp1_2)
    · exfalso
      have hmem : p₁ ∈ s.pairs := by rw [hp]; exact List.mem_cons_self
      have hsplit : s.pairs = s.pairs.dropLast ++ [s.topPair] :=
        (List.dropLast_append_getLast s.nonempty).symm
      have hdl : p₁ ∈ s.pairs.dropLast := by rw [hp]; simp
      have hpair := s.chain_snd.pairwise
      rw [hsplit, List.pairwise_append] at hpair
      have hlt_cur : p₁.2 < s.currentLevel :=
        hpair.2.2 p₁ hdl s.topPair (List.mem_singleton.mpr rfl)
      linarith [(hs p₁ hmem).1]

private lemma activeDom_empty_iff (s : ExtremumStack ℝ)
    (hs : ∀ p ∈ s.pairs, 0 ≤ p.2 ∧ p.1 ≤ 1) :
    activeDom s = ∅ ↔ s = ExtremumStack.singleton 0 := by
  constructor
  · intro hempty
    refine eq_singleton_zero_of_topMax_le_zero s hs ?_
    by_contra hpos
    push Not at hpos
    have hcur_nn : 0 ≤ s.currentLevel := (hs s.topPair (List.getLast_mem s.nonempty)).1
    have hlt : (0 : ℝ) < s.currentLevel ∨ (0 ≤ s.currentLevel ∧ s.currentLevel < s.topMax) := by
      rcases eq_or_lt_of_le hcur_nn with hzero | hcur_pos
      · exact Or.inr ⟨hcur_nn, hzero ▸ hpos⟩
      · exact Or.inl hcur_pos
    obtain ⟨q, _, _, hq, hslice⟩ := sliceAt_eq_Ico_of_mem s hs le_rfl hlt
    have hmem : (0 : ℝ) ∈ activeDom s := by
      refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [hslice]
      exact ⟨0, left_mem_Ico.mpr hq⟩
    rw [hempty] at hmem
    simp at hmem
  · rintro rfl
    ext β
    simp only [activeDom, sliceAt, mem_staircaseRegion_iff, mem_preisachTriangle_iff,
      ExtremumStack.pairs_singleton, inStaircase_cons, inStaircase_nil, Option.elim_none,
      true_and, or_false, mem_empty_iff_false, iff_false, Set.Nonempty, mem_ofPred_eq]
    rintro ⟨hβ, α, ⟨hβα, _, _⟩, _⟩
    linarith [hβ.1]

private lemma sSup_activeDom_eq_currentLevel (s : ExtremumStack ℝ)
    (hs : ∀ p ∈ s.pairs, 0 ≤ p.2 ∧ p.1 ≤ 1) (hne : s ≠ ExtremumStack.singleton 0) :
    sSup (activeDom s) = s.currentLevel := by
  have hcur_nn : 0 ≤ s.currentLevel := (hs s.topPair (List.getLast_mem s.nonempty)).1
  have hcur_le_one : s.currentLevel ≤ 1 :=
    s.currentLevel_le_topMax.trans (hs s.topPair (List.getLast_mem s.nonempty)).2
  have htop_pos : 0 < s.topMax := by
    by_contra hle
    exact hne (eq_singleton_zero_of_topMax_le_zero s hs (not_lt.mp hle))
  have hne_dom : (activeDom s).Nonempty :=
    Set.ne_empty_iff_nonempty.mp (mt (activeDom_empty_iff s hs).mp hne)
  have hbdd : BddAbove (activeDom s) := ⟨1, fun _ hβ ↦ hβ.1.2⟩
  refine le_antisymm (csSup_le hne_dom fun β hβ ↦ ?_) ?_
  · rcases hβ with ⟨_, α, _, hin⟩
    obtain ⟨q, hq, hpq⟩ := snd_le_of_inStaircase hin
    exact hpq.trans (s.snd_le_currentLevel hq)
  · rcases eq_or_lt_of_le s.currentLevel_le_topMax with hEq | hlt
    · have hcur_pos : 0 < s.currentLevel := hEq ▸ htop_pos
      have hsub : Set.Ico (0 : ℝ) s.currentLevel ⊆ activeDom s := by
        intro β hβ
        obtain ⟨q, _, _, hq, hslice⟩ := sliceAt_eq_Ico_of_mem s hs hβ.1 (Or.inl hβ.2)
        refine ⟨⟨hβ.1, hβ.2.le.trans hcur_le_one⟩, ?_⟩
        rw [hslice]
        exact ⟨β, left_mem_Ico.mpr hq⟩
      have hcs := csSup_le_csSup hbdd ⟨0, left_mem_Ico.mpr hcur_pos⟩ hsub
      rwa [csSup_Ico hcur_pos] at hcs
    · obtain ⟨q, _, _, hq, hslice⟩ :=
        sliceAt_eq_Ico_of_mem s hs hcur_nn (Or.inr ⟨le_rfl, hlt⟩)
      have hmem : s.currentLevel ∈ activeDom s := by
        refine ⟨⟨hcur_nn, hcur_le_one⟩, ?_⟩
        rw [hslice]
        exact ⟨s.currentLevel, left_mem_Ico.mpr hq⟩
      exact le_csSup hbdd hmem

private def peelTopStack (s : ExtremumStack ℝ) (hne : s.pairs.dropLast ≠ []) :
    ExtremumStack ℝ where
  pairs := s.pairs.dropLast
  nonempty := hne
  chain_fst := s.chain_fst.dropLast
  chain_snd := s.chain_snd.dropLast
  last_le := fun q hq ↦ s.last_le q (List.dropLast_subset _ hq)

private lemma exists_lt_currentLevel_sliceAt_eq (s : ExtremumStack ℝ)
    (hs : ∀ p ∈ s.pairs, 0 ≤ p.2 ∧ p.1 ≤ 1) :
    ∃ δ < s.currentLevel, ∀ β : ℝ, 0 ≤ β → δ < β →
      (β < s.currentLevel ∨ (β ≤ s.currentLevel ∧ s.currentLevel < s.topMax)) →
      sliceAt s β = Set.Ico β s.topMax := by
  rcases hdl : s.pairs.dropLast with - | ⟨d₀, ds⟩
  · refine ⟨s.currentLevel - 1, sub_one_lt s.currentLevel, fun β hβ0 _ hlt ↦ ?_⟩
    obtain ⟨q, hq, _, _, hslice⟩ := sliceAt_eq_Ico_of_mem s hs hβ0 hlt
    have hsplit : s.pairs = s.pairs.dropLast ++ [s.topPair] :=
      (List.dropLast_append_getLast s.nonempty).symm
    rw [hsplit, hdl, List.nil_append, List.mem_singleton] at hq
    subst hq
    exact hslice
  · have hne_dl : s.pairs.dropLast ≠ [] := by rw [hdl]; exact List.cons_ne_nil d₀ ds
    let s' := peelTopStack s hne_dl
    have hlt_cur : s'.currentLevel < s.currentLevel :=
      s.chain_snd.rel_getLast_dropLast hne_dl
    refine ⟨s'.currentLevel, hlt_cur, fun β hβ0 hδ hlt ↦ ?_⟩
    obtain ⟨q, hq, hβq2, _, hslice⟩ := sliceAt_eq_Ico_of_mem s hs hβ0 hlt
    have hsplit : s.pairs = s'.pairs ++ [s.topPair] :=
      (List.dropLast_append_getLast s.nonempty).symm
    rw [hsplit, List.mem_append, List.mem_singleton] at hq
    rcases hq with hq' | rfl
    · exact absurd (hβq2.trans (s'.snd_le_currentLevel hq')) (not_le.mpr hδ)
    · exact hslice

private lemma topPair_eq_of_staircaseRegion_eq {s₁ s₂ : ExtremumStack ℝ}
    (hs₁ : ∀ p ∈ s₁.pairs, 0 ≤ p.2 ∧ p.1 ≤ 1)
    (hs₂ : ∀ p ∈ s₂.pairs, 0 ≤ p.2 ∧ p.1 ≤ 1)
    (hreg : staircaseRegion s₁ = staircaseRegion s₂)
    (hne₁ : s₁ ≠ ExtremumStack.singleton 0) :
    s₁.topPair = s₂.topPair := by
  have hslice_eq : ∀ β, sliceAt s₁ β = sliceAt s₂ β := fun β ↦ by
    ext α
    simp [sliceAt, hreg]
  have hdom_eq : activeDom s₁ = activeDom s₂ := by
    ext β
    simp [activeDom, hslice_eq]
  have hne₂ : s₂ ≠ ExtremumStack.singleton 0 := by
    intro h2
    have h1 : activeDom s₁ = ∅ := hdom_eq.trans ((activeDom_empty_iff s₂ hs₂).mpr h2)
    exact hne₁ ((activeDom_empty_iff s₁ hs₁).mp h1)
  have hcur : s₁.currentLevel = s₂.currentLevel := by
    rw [← sSup_activeDom_eq_currentLevel s₁ hs₁ hne₁,
      ← sSup_activeDom_eq_currentLevel s₂ hs₂ hne₂, hdom_eq]
  have htop₁_pos : 0 < s₁.topMax := by
    by_contra hle
    exact hne₁ (eq_singleton_zero_of_topMax_le_zero s₁ hs₁ (not_lt.mp hle))
  have htop₂_pos : 0 < s₂.topMax := by
    by_contra hle
    exact hne₂ (eq_singleton_zero_of_topMax_le_zero s₂ hs₂ (not_lt.mp hle))
  obtain ⟨δ₁, hδ₁, hs₁_slice⟩ := exists_lt_currentLevel_sliceAt_eq s₁ hs₁
  obtain ⟨δ₂, hδ₂, hs₂_slice⟩ := exists_lt_currentLevel_sliceAt_eq s₂ hs₂
  let m := s₁.currentLevel
  have hδ₂' : δ₂ < m := hδ₂.trans_eq hcur.symm
  have hm_nn : 0 ≤ m := (hs₁ s₁.topPair (List.getLast_mem s₁.nonempty)).1
  let β := max 0 ((max δ₁ δ₂ + m) / 2)
  have hβ0 : 0 ≤ β := le_max_left 0 _
  have hβ1 : δ₁ < β := lt_of_lt_of_le (by linarith [le_max_left δ₁ δ₂]) (le_max_right 0 _)
  have hβ2 : δ₂ < β := lt_of_lt_of_le (by linarith [le_max_right δ₁ δ₂]) (le_max_right 0 _)
  have hβm : β ≤ m := max_le hm_nn (by linarith [max_lt hδ₁ hδ₂'])
  have hlt₁ : β < s₁.currentLevel ∨ (β ≤ s₁.currentLevel ∧ s₁.currentLevel < s₁.topMax) := by
    rcases eq_or_lt_of_le hβm with hEq | hlt
    · refine Or.inr ⟨hβm, ?_⟩
      rcases eq_or_lt_of_le hm_nn with hm0 | hm_pos
      · change m < s₁.topMax
        rwa [← hm0]
      · exfalso
        have havg : (max δ₁ δ₂ + m) / 2 < m := by linarith [max_lt hδ₁ hδ₂']
        have hlt_max : max 0 ((max δ₁ δ₂ + m) / 2) < m := max_lt hm_pos havg
        linarith
    · exact Or.inl hlt
  have hlt₂ : β < s₂.currentLevel ∨ (β ≤ s₂.currentLevel ∧ s₂.currentLevel < s₂.topMax) := by
    rcases eq_or_lt_of_le (hβm.trans_eq hcur) with hEq | hlt
    · refine Or.inr ⟨hβm.trans_eq hcur, ?_⟩
      rcases eq_or_lt_of_le (hm_nn.trans_eq hcur) with hm0 | hm_pos
      · rwa [← hm0]
      · exfalso
        have havg : (max δ₁ δ₂ + m) / 2 < m := by linarith [max_lt hδ₁ hδ₂']
        have hlt_max : max 0 ((max δ₁ δ₂ + m) / 2) < m := max_lt (hm_pos.trans_eq hcur.symm) havg
        linarith
    · exact Or.inl hlt
  have hs1 := hs₁_slice β hβ0 hβ1 hlt₁
  have hs2 := hs₂_slice β hβ0 hβ2 hlt₂
  have hβtop₁ : β < s₁.topMax := by
    rcases hlt₁ with h | ⟨h1, h2⟩
    · exact h.trans_le s₁.currentLevel_le_topMax
    · exact h1.trans_lt h2
  have hβtop₂ : β < s₂.topMax := by
    rcases hlt₂ with h | ⟨h1, h2⟩
    · exact h.trans_le s₂.currentLevel_le_topMax
    · exact h1.trans_lt h2
  have htop_eq : s₁.topMax = s₂.topMax := by
    rw [← csSup_Ico hβtop₁, ← csSup_Ico hβtop₂, ← hs1, ← hs2, hslice_eq]
  exact Prod.ext htop_eq hcur

private lemma aboveTopMax_eq_empty_of_dropLast_nil (s : ExtremumStack ℝ)
    (hs : ∀ p ∈ s.pairs, 0 ≤ p.2 ∧ p.1 ≤ 1) (hdl : s.pairs.dropLast = []) :
    aboveTopMax s = ∅ := by
  ext β
  simp only [aboveTopMax, activeDom, mem_empty_iff_false, iff_false, not_and, Set.Nonempty,
    mem_ofPred_eq]
  rintro ⟨hβ, α, ⟨_, hβα, _⟩, hin⟩
  have hlt : β < s.currentLevel ∨ (β ≤ s.currentLevel ∧ s.currentLevel < s.topMax) := by
    have hsplit : s.pairs = s.pairs.dropLast ++ [s.topPair] :=
      (List.dropLast_append_getLast s.nonempty).symm
    obtain ⟨q, hq, hpq⟩ := fst_lt_of_inStaircase hin
    rw [hsplit, hdl, List.nil_append, List.mem_singleton] at hq
    subst hq
    have hβtop : β < s.topMax := hβα.trans_lt hpq
    rcases lt_or_ge β s.currentLevel with h | h
    · exact Or.inl h
    obtain ⟨q', hq', hβq'⟩ := snd_le_of_inStaircase hin
    rw [hsplit, hdl, List.nil_append, List.mem_singleton] at hq'
    rw [hq', ← ExtremumStack.currentLevel_def] at hβq'
    exact Or.inr ⟨hβq', h.trans_lt hβtop⟩
  obtain ⟨q, hq, _, hβq, hslice⟩ := sliceAt_eq_Ico_of_mem s hs hβ.1 hlt
  have hsplit : s.pairs = s.pairs.dropLast ++ [s.topPair] :=
    (List.dropLast_append_getLast s.nonempty).symm
  rw [hsplit, hdl, List.nil_append, List.mem_singleton] at hq
  subst hq
  rw [hslice, csSup_Ico hβq]
  exact lt_irrefl _

private lemma aboveTopMax_eq_Icc_of_dropLast_ne_nil (s : ExtremumStack ℝ)
    (hs : ∀ p ∈ s.pairs, 0 ≤ p.2 ∧ p.1 ≤ 1) (hne : s.pairs.dropLast ≠ []) :
    aboveTopMax s = Set.Icc 0 (peelTopStack s hne).currentLevel := by
  let s' := peelTopStack s hne
  have hs' : ∀ p ∈ s'.pairs, 0 ≤ p.2 ∧ p.1 ≤ 1 :=
    fun p hp ↦ hs p (List.dropLast_subset _ hp)
  have hsplit : s.pairs = s'.pairs ++ [s.topPair] :=
    (List.dropLast_append_getLast s.nonempty).symm
  have hcur_lt : s'.currentLevel < s.currentLevel :=
    s.chain_snd.rel_getLast_dropLast hne
  have htop_lt : s.topMax < s'.topMax :=
    s.chain_fst.rel_getLast_dropLast hne
  have hcur'_le_one : s'.currentLevel ≤ 1 :=
    s'.currentLevel_le_topMax.trans (hs' s'.topPair (List.getLast_mem s'.nonempty)).2
  ext β
  simp only [aboveTopMax, activeDom, mem_Icc, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨⟨hβ0, _⟩, α, hmem⟩, hsup⟩
    refine ⟨hβ0, ?_⟩
    by_contra hlt
    push Not at hlt
    have hsplit_mem : inStaircase none s'.pairs (α, β) ∨
        inStaircase (some s'.currentLevel) [s.topPair] (α, β) := by
      have hm := hmem.2
      rw [hsplit, inStaircase_append, List.getLast?_eq_some_getLast s'.nonempty] at hm
      exact hm
    have htop_mem : inStaircase (some s'.currentLevel) [s.topPair] (α, β) := by
      rcases hsplit_mem with h1 | h2
      · obtain ⟨q, hq, hpq⟩ := snd_le_of_inStaircase h1
        exact absurd (hpq.trans (s'.snd_le_currentLevel hq)) (not_le.mpr hlt)
      · exact h2
    rw [inStaircase_def] at htop_mem
    dsimp only at htop_mem
    simp only [inStaircase_nil, or_false, ← ExtremumStack.currentLevel_def,
      ← ExtremumStack.topMax_def] at htop_mem
    have hβtop : β < s.topMax := hmem.1.2.1.trans_lt htop_mem.2.2
    have hlt_s : β < s.currentLevel ∨ (β ≤ s.currentLevel ∧ s.currentLevel < s.topMax) := by
      rcases lt_or_ge β s.currentLevel with h | h
      · exact Or.inl h
      · exact Or.inr ⟨htop_mem.2.1, h.trans_lt hβtop⟩
    obtain ⟨q, hq, hβq2, _, hslice⟩ := sliceAt_eq_Ico_of_mem s hs hβ0 hlt_s
    have hq_eq : q = s.topPair := by
      rw [hsplit, List.mem_append, List.mem_singleton] at hq
      rcases hq with hq' | rfl
      · exact absurd (hβq2.trans (s'.snd_le_currentLevel hq')) (not_le.mpr hlt)
      · rfl
    subst hq_eq
    rw [hslice, ← ExtremumStack.topMax_def, csSup_Ico hβtop] at hsup
    exact lt_irrefl _ hsup
  · rintro ⟨hβ0, hβm⟩
    have hlt' : β < s'.currentLevel ∨ (β ≤ s'.currentLevel ∧ s'.currentLevel < s'.topMax) :=
      Or.inr ⟨hβm, hcur_lt.trans (s.currentLevel_le_topMax.trans_lt htop_lt)⟩
    obtain ⟨q', hq', _, hβq', hslice'⟩ := sliceAt_eq_Ico_of_mem s' hs' hβ0 hlt'
    have hslice_eq : sliceAt s β = sliceAt s' β := by
      ext α
      simp only [sliceAt, mem_staircaseRegion_iff]
      refine and_congr_right fun _ ↦ ?_
      rw [hsplit, inStaircase_append]
      constructor
      · rintro (h1 | h2)
        · exact h1
        · rw [List.getLast?_eq_some_getLast s'.nonempty, inStaircase_def] at h2
          dsimp only at h2
          simp only [inStaircase_nil, or_false] at h2
          exact absurd (h2.1 : s'.currentLevel < β) (not_lt.mpr hβm)
      · exact Or.inl
    have htop_q' : s.topMax < q'.1 := by
      have hpair := s.chain_fst.pairwise
      rw [hsplit, List.pairwise_append] at hpair
      exact hpair.2.2 q' hq' s.topPair (List.mem_singleton.mpr rfl)
    refine ⟨⟨⟨hβ0, hβm.trans hcur'_le_one⟩, ⟨β, ?_⟩⟩, ?_⟩
    · rw [hslice_eq, hslice']
      exact left_mem_Ico.mpr hβq'
    · rw [hslice_eq, hslice', csSup_Ico hβq']
      exact htop_q'

private lemma ext_staircaseRegion_aux :
    ∀ (n : ℕ) (s₁ s₂ : ExtremumStack ℝ),
      s₁.length ≤ n →
      (∀ p ∈ s₁.pairs, 0 ≤ p.2 ∧ p.1 ≤ 1) →
      (∀ p ∈ s₂.pairs, 0 ≤ p.2 ∧ p.1 ≤ 1) →
      staircaseRegion s₁ = staircaseRegion s₂ →
      s₁ = s₂ := by
  intro n
  induction n with
  | zero =>
    intro s₁ _ hlen _ _ _
    exact absurd s₁.length_pos (not_lt.mpr hlen)
  | succ n ih =>
    intro s₁ s₂ hlen hs₁ hs₂ hreg
    by_cases hzero₁ : s₁ = ExtremumStack.singleton 0
    · subst hzero₁
      have hdom₂ : activeDom s₂ = ∅ := by
        have hdom_eq : activeDom (ExtremumStack.singleton 0) = activeDom s₂ := by
          ext β
          simp [activeDom, sliceAt, hreg]
        rw [← hdom_eq]
        exact (activeDom_empty_iff (ExtremumStack.singleton 0) hs₁).mpr rfl
      exact ((activeDom_empty_iff s₂ hs₂).mp hdom₂).symm
    · have htop_pair : s₁.topPair = s₂.topPair :=
        topPair_eq_of_staircaseRegion_eq hs₁ hs₂ hreg hzero₁
      have habove_eq : aboveTopMax s₁ = aboveTopMax s₂ := by
        ext β
        have hslice : sliceAt s₁ β = sliceAt s₂ β := by ext α; simp [sliceAt, hreg]
        have htopmax : s₁.topMax = s₂.topMax := congrArg Prod.fst htop_pair
        simp [aboveTopMax, activeDom, hslice, htopmax]
      by_cases hdl₁ : s₁.pairs.dropLast = []
      · have hab₁ : aboveTopMax s₁ = ∅ :=
          aboveTopMax_eq_empty_of_dropLast_nil s₁ hs₁ hdl₁
        have hab₂ : aboveTopMax s₂ = ∅ := habove_eq.symm.trans hab₁
        have hdl₂ : s₂.pairs.dropLast = [] := by
          by_contra hne₂
          have hIcc := aboveTopMax_eq_Icc_of_dropLast_ne_nil s₂ hs₂ hne₂
          have h0 : (0 : ℝ) ∈ aboveTopMax s₂ := by
            rw [hIcc]
            exact ⟨le_rfl,
              (hs₂ _ (List.dropLast_subset _ (List.getLast_mem (peelTopStack s₂ hne₂).nonempty))).1⟩
          rw [hab₂] at h0
          simp at h0
        ext1
        rw [← List.dropLast_append_getLast s₁.nonempty, ← List.dropLast_append_getLast s₂.nonempty,
          hdl₁, hdl₂]
        exact congrArg (fun p ↦ [p]) htop_pair
      · have hne₂ : s₂.pairs.dropLast ≠ [] := by
          intro hdl₂
          have hab₂ := aboveTopMax_eq_empty_of_dropLast_nil s₂ hs₂ hdl₂
          have hIcc := aboveTopMax_eq_Icc_of_dropLast_ne_nil s₁ hs₁ hdl₁
          have h0 : (0 : ℝ) ∈ aboveTopMax s₁ := by
            rw [hIcc]
            exact ⟨le_rfl,
              (hs₁ _ (List.dropLast_subset _ (List.getLast_mem (peelTopStack s₁ hdl₁).nonempty))).1⟩
          rw [habove_eq, hab₂] at h0
          simp at h0
        let s'₁ := peelTopStack s₁ hdl₁
        let s'₂ := peelTopStack s₂ hne₂
        have hs'₁ : ∀ p ∈ s'₁.pairs, 0 ≤ p.2 ∧ p.1 ≤ 1 :=
          fun p hp ↦ hs₁ p (List.dropLast_subset _ hp)
        have hs'₂ : ∀ p ∈ s'₂.pairs, 0 ≤ p.2 ∧ p.1 ≤ 1 :=
          fun p hp ↦ hs₂ p (List.dropLast_subset _ hp)
        have hcur' : s'₁.currentLevel = s'₂.currentLevel := by
          have h1 := aboveTopMax_eq_Icc_of_dropLast_ne_nil s₁ hs₁ hdl₁
          have h2 := aboveTopMax_eq_Icc_of_dropLast_ne_nil s₂ hs₂ hne₂
          have hn1 : 0 ≤ s'₁.currentLevel := (hs'₁ s'₁.topPair (List.getLast_mem s'₁.nonempty)).1
          have hn2 : 0 ≤ s'₂.currentLevel := (hs'₂ s'₂.topPair (List.getLast_mem s'₂.nonempty)).1
          rw [← csSup_Icc hn1, ← csSup_Icc hn2, ← h1, ← h2, habove_eq]
        have hreg' : staircaseRegion s'₁ = staircaseRegion s'₂ := by
          ext p
          have hmem1 :
              p ∈ staircaseRegion s'₁ ↔ p.2 ≤ s'₁.currentLevel ∧ p ∈ staircaseRegion s₁ := by
            simp only [mem_staircaseRegion_iff]
            refine ⟨fun ⟨hpT, hpS⟩ ↦ ?_, fun ⟨hp2, hpT, hpS⟩ ↦ ⟨hpT, ?_⟩⟩
            · obtain ⟨q, hq, hpq⟩ := snd_le_of_inStaircase hpS
              refine ⟨hpq.trans (s'₁.snd_le_currentLevel hq), hpT, ?_⟩
              rw [← List.dropLast_append_getLast s₁.nonempty, inStaircase_append]
              exact Or.inl hpS
            · rw [← List.dropLast_append_getLast s₁.nonempty, inStaircase_append] at hpS
              rcases hpS with h1 | h2
              · exact h1
              · change inStaircase
                  (match s'₁.pairs.getLast? with | none => none | some q => some q.2)
                  [s₁.pairs.getLast s₁.nonempty] p at h2
                rw [List.getLast?_eq_some_getLast s'₁.nonempty, inStaircase_def] at h2
                dsimp only at h2
                simp only [inStaircase_nil, or_false] at h2
                exact absurd (h2.1 : s'₁.currentLevel < p.2) (not_lt.mpr hp2)
          have hmem2 :
              p ∈ staircaseRegion s'₂ ↔ p.2 ≤ s'₂.currentLevel ∧ p ∈ staircaseRegion s₂ := by
            simp only [mem_staircaseRegion_iff]
            refine ⟨fun ⟨hpT, hpS⟩ ↦ ?_, fun ⟨hp2, hpT, hpS⟩ ↦ ⟨hpT, ?_⟩⟩
            · obtain ⟨q, hq, hpq⟩ := snd_le_of_inStaircase hpS
              refine ⟨hpq.trans (s'₂.snd_le_currentLevel hq), hpT, ?_⟩
              rw [← List.dropLast_append_getLast s₂.nonempty, inStaircase_append]
              exact Or.inl hpS
            · rw [← List.dropLast_append_getLast s₂.nonempty, inStaircase_append] at hpS
              rcases hpS with h1 | h2
              · exact h1
              · change inStaircase
                  (match s'₂.pairs.getLast? with | none => none | some q => some q.2)
                  [s₂.pairs.getLast s₂.nonempty] p at h2
                rw [List.getLast?_eq_some_getLast s'₂.nonempty, inStaircase_def] at h2
                dsimp only at h2
                simp only [inStaircase_nil, or_false] at h2
                exact absurd (h2.1 : s'₂.currentLevel < p.2) (not_lt.mpr hp2)
          rw [hmem1, hmem2, hcur', hreg]
        have hlen' : s'₁.length ≤ n := by
          have hsplit := congrArg List.length (List.dropLast_append_getLast s₁.nonempty)
          have hs'₁_pairs : s'₁.pairs = s₁.pairs.dropLast := rfl
          simp only [ExtremumStack.length_def, hs'₁_pairs, List.length_append,
            List.length_singleton] at hlen hsplit ⊢
          omega
        have hs'_eq : s'₁ = s'₂ := ih s'₁ s'₂ hlen' hs'₁ hs'₂ hreg'
        ext1
        rw [← List.dropLast_append_getLast s₁.nonempty, ← List.dropLast_append_getLast s₂.nonempty]
        exact congrArg₂ (· ++ [·]) (congrArg ExtremumStack.pairs hs'_eq) htop_pair

/-- Staircase uniqueness: two alternating extremum stacks with thresholds in `[0, 1]` that
induce identical staircase active regions are equal. -/
theorem ExtremumStack.ext_staircaseRegion {s₁ s₂ : ExtremumStack ℝ}
    (hs₁ : ∀ p ∈ s₁.pairs, 0 ≤ p.2 ∧ p.1 ≤ 1)
    (hs₂ : ∀ p ∈ s₂.pairs, 0 ≤ p.2 ∧ p.1 ≤ 1)
    (h : staircaseRegion s₁ = staircaseRegion s₂) :
    s₁ = s₂ :=
  ext_staircaseRegion_aux s₁.length s₁ s₂ le_rfl hs₁ hs₂ h

/-- Staircase uniqueness for discrete grid stacks `s₁, s₂ : ExtremumStack (PreisachGrid L)`. -/
theorem ExtremumStack.ext_staircaseRegion_grid {L : ℕ}
    {s₁ s₂ : ExtremumStack (PreisachGrid L)}
    (h : staircaseRegion s₁.toReal = staircaseRegion s₂.toReal) :
    s₁ = s₂ := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have hsub : Subsingleton (PreisachGrid 0) :=
      ⟨fun a b ↦ PreisachGrid.ext (by have := a.le_limit; have := b.le_limit; omega)⟩
    have hsubPair : Subsingleton (PreisachGrid 0 × PreisachGrid 0) := inferInstance
    ext1
    have hlen : s₁.pairs.length = s₂.pairs.length := by
      have h1 := congrArg (fun s : ExtremumStack ℝ ↦ s.pairs.length)
        (ExtremumStack.ext_staircaseRegion (fun _ hp ↦ s₁.mem_pairs_toReal_bounds hp)
          (fun _ hp ↦ s₂.mem_pairs_toReal_bounds hp) h)
      simpa using h1
    exact List.ext_getElem hlen fun i _ _ ↦ Subsingleton.elim _ _
  · have hreal : s₁.toReal = s₂.toReal :=
      ExtremumStack.ext_staircaseRegion (fun _ hp ↦ s₁.mem_pairs_toReal_bounds hp)
        (fun _ hp ↦ s₂.mem_pairs_toReal_bounds hp) h
    ext1
    exact List.map_injective_iff.mpr
      (Prod.map_injective.mpr ⟨PreisachGrid.toReal_inj hL, PreisachGrid.toReal_inj hL⟩)
      (congrArg ExtremumStack.pairs hreal)

/-- Validates a list of pairs into `some s : Option (ExtremumStack α)` when all stack invariants
hold, returning `none` otherwise. -/
def stackFromList? {α : Type*} [LinearOrder α] (l : List (α × α)) :
    Option (ExtremumStack α) :=
  if h : l ≠ [] ∧ l.IsChain (fun p q ↦ q.1 < p.1) ∧
      l.IsChain (fun p q ↦ p.2 < q.2) ∧ ∀ p ∈ l, p.2 ≤ p.1 then
    some ⟨l, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  else
    none

/-- Decodes a pair-membership indicator `χ : α × α → Bool` into `Option (ExtremumStack α)`. -/
def stackOfIndicators {α : Type*} [LinearOrder α] [Fintype α]
    (χ : α × α → Bool) : Option (ExtremumStack α) :=
  stackFromList?
    (((Finset.univ : Finset (α × α)).filter (fun p ↦ χ p)).sort (stackPairRel (α := α)))

/-- Definitional expansion of `Dynamics.stackOfIndicators`. -/
theorem stackOfIndicators_def {α : Type*} [LinearOrder α] [Fintype α]
    (χ : α × α → Bool) :
    stackOfIndicators χ =
      stackFromList?
        (((Finset.univ : Finset (α × α)).filter (fun p ↦ χ p)).sort (stackPairRel (α := α))) := by
  unfold stackOfIndicators
  rfl

/-- Indicator round-trip: decoding the pair-membership indicator of `s` recovers `some s`. -/
theorem stackOfIndicators_pairs {α : Type*} [LinearOrder α] [Fintype α]
    (s : ExtremumStack α) :
    stackOfIndicators (fun p ↦ decide (p ∈ s.pairs)) = some s := by
  have hfs :
      (Finset.univ : Finset (α × α)).filter (fun p ↦ decide (p ∈ s.pairs)) = s.pairs.toFinset := by
    ext p
    simp
  have hvalid :
      s.pairs ≠ [] ∧ s.pairs.IsChain (fun p q ↦ q.1 < p.1) ∧
        s.pairs.IsChain (fun p q ↦ p.2 < q.2) ∧ ∀ p ∈ s.pairs, p.2 ≤ p.1 :=
    ⟨s.nonempty, s.chain_fst, s.chain_snd, s.last_le⟩
  simp only [stackOfIndicators_def, hfs, sort_toFinset_pairs_eq, stackFromList?]
  split_ifs
  rfl

/-- Soundness of `stackOfIndicators`: if `stackOfIndicators χ = some s`, then `s.pairs` contains
precisely those pairs `p` with `χ p = true`. -/
theorem mem_pairs_of_stackOfIndicators_eq_some {α : Type*} [LinearOrder α] [Fintype α]
    {χ : α × α → Bool} {s : ExtremumStack α}
    (h : stackOfIndicators χ = some s) (p : α × α) :
    p ∈ s.pairs ↔ χ p = true := by
  rw [stackOfIndicators_def, stackFromList?] at h
  split_ifs at h with hvalid
  injection h with hs
  rw [← hs, Finset.mem_sort, Finset.mem_filter]
  simp

/-- Equivalence between `ExtremumStack α` and valid sorted `Finset (α × α)` subsets. -/
def equivValidFinset (α : Type*) [LinearOrder α] :
    ExtremumStack α ≃
      {S : Finset (α × α) //
        let l := S.sort (stackPairRel (α := α))
        l ≠ [] ∧ l.IsChain (fun p q ↦ q.1 < p.1) ∧
          l.IsChain (fun p q ↦ p.2 < q.2) ∧ ∀ p ∈ l, p.2 ≤ p.1} where
  toFun s := ⟨s.pairs.toFinset, by
    rw [sort_toFinset_pairs_eq s]
    exact ⟨s.nonempty, s.chain_fst, s.chain_snd, s.last_le⟩⟩
  invFun S := ⟨S.val.sort (stackPairRel (α := α)),
    S.property.1, S.property.2.1, S.property.2.2.1, S.property.2.2.2⟩
  left_inv s := ExtremumStack.ext (sort_toFinset_pairs_eq s)
  right_inv S := Subtype.ext (Finset.sort_toFinset S.val (stackPairRel (α := α)))

instance {α : Type*} [LinearOrder α] [Fintype α] : Fintype (ExtremumStack α) :=
  Fintype.ofEquiv _ (equivValidFinset α).symm

instance {α : Type*} [LinearOrder α] : MeasurableSpace (ExtremumStack α) :=
  ⊤

instance {α : Type*} [LinearOrder α] : MeasurableSingletonClass (ExtremumStack α) :=
  ⟨fun _ ↦ trivial⟩

/-- Underlying list of the canonical alternating extremum word associated with a pair list. -/
def canonicalWordList {α : Type*} [DecidableEq α] : List (α × α) → List α
  | [] => []
  | [(M, m)] => if M = m then [M] else [M, m]
  | (M, m) :: p :: rest => M :: m :: canonicalWordList (p :: rest)

/-- Nonemptiness of `canonicalWordList l` whenever `l ≠ []`. -/
theorem canonicalWordList_ne_nil {α : Type*} [DecidableEq α]
    {l : List (α × α)} (hl : l ≠ []) : canonicalWordList l ≠ [] := by
  rcases l with - | ⟨⟨M, m⟩, rest⟩
  · exact absurd rfl hl
  · rcases rest with - | ⟨p, rest'⟩
    · dsimp only [canonicalWordList]
      split_ifs <;> simp
    · simp [canonicalWordList]

private lemma canonicalWordList_append_singleton {α : Type*} [DecidableEq α]
    (l : List (α × α)) (hl : l ≠ []) (hne : ∀ p ∈ l, p.1 ≠ p.2) (M m : α) :
    canonicalWordList (l ++ [(M, m)]) =
      canonicalWordList l ++ (if M = m then [M] else [M, m]) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons q rest ih =>
    rcases q with ⟨M₁, m₁⟩
    rcases rest with - | ⟨p, rest'⟩
    · have hne1 : M₁ ≠ m₁ := hne (M₁, m₁) List.mem_cons_self
      simp [canonicalWordList, hne1]
    · have ih' := ih (List.cons_ne_nil p rest')
        (fun r hr ↦ hne r (List.mem_cons_of_mem (M₁, m₁) hr))
      simpa [canonicalWordList] using ih'

/-- Canonical alternating extremum word $w(\Pi)$ associated with `s : ExtremumStack α`:
`[M₁, m₁, ..., Mₖ₋₁, mₖ₋₁, Mₖ]` if $M_k = m_k$, and `[M₁, m₁, ..., Mₖ, mₖ]` if $M_k > m_k$. -/
def ExtremumStack.canonicalWord {α : Type*} [LinearOrder α] (s : ExtremumStack α) :
    NonemptyWord α :=
  ⟨canonicalWordList s.pairs, canonicalWordList_ne_nil s.nonempty⟩

/-- Definitional expansion of `ExtremumStack.canonicalWord`. -/
theorem ExtremumStack.canonicalWord_def {α : Type*} [LinearOrder α] (s : ExtremumStack α) :
    s.canonicalWord = ⟨canonicalWordList s.pairs, canonicalWordList_ne_nil s.nonempty⟩ := by
  unfold ExtremumStack.canonicalWord
  rfl

/-- Canonical word of `ExtremumStack.singleton x` is `NonemptyWord.singleton x`. -/
@[simp, grind =]
theorem ExtremumStack.canonicalWord_singleton {α : Type*} [LinearOrder α] (x : α) :
    (ExtremumStack.singleton x).canonicalWord = NonemptyWord.singleton x := by
  ext1
  simp [canonicalWord_def, canonicalWordList]

private lemma extremumStack_canonicalWord_aux {α : Type*} [LinearOrder α] :
    ∀ (n : ℕ) (s : ExtremumStack α), s.length ≤ n → extremumStack s.canonicalWord = s := by
  intro n
  induction n with
  | zero =>
    intro s hlen
    exact absurd s.length_pos (not_lt.mpr hlen)
  | succ n ih =>
    intro s hlen
    rcases hdl : s.pairs.dropLast with - | ⟨d₀, ds⟩
    · have hsplit : s.pairs = [s.topPair] := by
        have h := (List.dropLast_append_getLast s.nonempty).symm
        rw [hdl, List.nil_append] at h
        exact h
      rcases htop : s.topPair with ⟨M, m⟩
      rw [htop] at hsplit
      by_cases hEq : M = m
      · subst hEq
        have hcw : s.canonicalWord = NonemptyWord.singleton M := by
          ext1
          simp [ExtremumStack.canonicalWord_def, hsplit, canonicalWordList]
        rw [hcw, extremumStack_singleton]
        ext1
        exact hsplit.symm
      · have hmM : m < M := by
          have hle : m ≤ M := by
            have h := s.last_le s.topPair (List.getLast_mem s.nonempty)
            rwa [htop] at h
          exact lt_of_le_of_ne hle (Ne.symm hEq)
        have hcw : s.canonicalWord = (NonemptyWord.singleton M).snoc m := by
          ext1
          simp [ExtremumStack.canonicalWord_def, hsplit, canonicalWordList, hEq]
        rw [hcw, extremumStack_snoc, extremumStack_singleton]
        have hcur : m < (ExtremumStack.singleton M).currentLevel := by simpa using hmM
        obtain ⟨hrest, hpairs, _⟩ := ExtremumStack.stepWithOps_of_lt hcur
        have hnot : ¬ (M < m) := not_lt.mpr hmM.le
        ext1
        rw [hpairs, hsplit]
        simp [hnot]
    · have hne_dl : s.pairs.dropLast ≠ [] := by rw [hdl]; exact List.cons_ne_nil d₀ ds
      let s' : ExtremumStack α :=
        { pairs := s.pairs.dropLast
          nonempty := hne_dl
          chain_fst := s.chain_fst.dropLast
          chain_snd := s.chain_snd.dropLast
          last_le := fun q hq ↦ s.last_le q (List.dropLast_subset _ hq) }
      rcases htop : s.topPair with ⟨M, m⟩
      have hsplit : s.pairs = s'.pairs ++ [(M, m)] := by
        have h : s.pairs = s'.pairs ++ [s.topPair] :=
          (List.dropLast_append_getLast s.nonempty).symm
        rw [htop] at h
        exact h
      have hfst_gt : ∀ p ∈ s'.pairs, M < p.1 := by
        intro p hp
        have hpair := s.chain_fst.pairwise
        rw [hsplit, List.pairwise_append] at hpair
        exact hpair.2.2 p hp (M, m) (List.mem_singleton.mpr rfl)
      have hsnd_lt : ∀ p ∈ s'.pairs, p.2 < m := by
        intro p hp
        have hpair := s.chain_snd.pairwise
        rw [hsplit, List.pairwise_append] at hpair
        exact hpair.2.2 p hp (M, m) (List.mem_singleton.mpr rfl)
      have hmM : m ≤ M := by
        have h := s.last_le s.topPair (List.getLast_mem s.nonempty)
        rwa [htop] at h
      have hne_pair : ∀ p ∈ s'.pairs, p.1 ≠ p.2 :=
        fun p hp ↦ ((hsnd_lt p hp).trans (hmM.trans_lt (hfst_gt p hp))).ne'
      have hlen' : s'.length ≤ n := by
        have hs := congrArg List.length hsplit
        simp only [ExtremumStack.length_def, List.length_append, List.length_singleton] at hlen hs ⊢
        omega
      have ih' : extremumStack s'.canonicalWord = s' := ih s' hlen'
      have hcur'_lt : s'.currentLevel < M :=
        (hsnd_lt s'.topPair (List.getLast_mem s'.nonempty)).trans_le hmM
      have hstep_M : (s'.step M).pairs = s'.pairs ++ [(M, M)] := by
        obtain ⟨hpairs, _⟩ := ExtremumStack.stepWithOps_of_gt hcur'_lt
        have htake : s'.pairs.takeWhile (fun p ↦ decide (M < p.1)) = s'.pairs :=
          List.takeWhile_eq_self_iff.mpr fun p hp ↦ decide_eq_true_iff.mpr (hfst_gt p hp)
        rw [hpairs, htake]
      by_cases hEq : M = m
      · subst hEq
        have hcw : s.canonicalWord = s'.canonicalWord.snoc M := by
          ext1
          simp [ExtremumStack.canonicalWord_def, hsplit,
            canonicalWordList_append_singleton s'.pairs s'.nonempty hne_pair M M]
        rw [hcw, extremumStack_snoc, ih']
        ext1
        rw [hstep_M, hsplit]
      · have hmM_lt : m < M := lt_of_le_of_ne hmM (Ne.symm hEq)
        have hcw : s.canonicalWord = (s'.canonicalWord.snoc M).snoc m := by
          ext1
          simp [ExtremumStack.canonicalWord_def, hsplit,
            canonicalWordList_append_singleton s'.pairs s'.nonempty hne_pair M m, hEq]
        rw [hcw, extremumStack_snoc, extremumStack_snoc, ih']
        have hcur_M : m < (s'.step M).currentLevel := by
          simpa [ExtremumStack.currentLevel_def, ExtremumStack.topPair_def, hstep_M] using hmM_lt
        obtain ⟨hrest, hpairs, _⟩ := ExtremumStack.stepWithOps_of_lt hcur_M
        have htake_pref :
            (s'.step M).pairs.takeWhile (fun p ↦ decide (p.2 < m)) = s'.pairs := by
          rw [hstep_M]
          have h1 : ∀ p ∈ s'.pairs, decide (p.2 < m) = true :=
            fun p hp ↦ decide_eq_true_iff.mpr (hsnd_lt p hp)
          have h2 : decide ((M, M).2 < m) = false :=
            Bool.eq_false_iff.mpr (fun h ↦ not_lt.mpr hmM_lt.le (decide_eq_true_iff.mp h))
          have h_ind : ∀ l : List (α × α), (∀ p ∈ l, decide (p.2 < m) = true) →
              (l ++ [(M, M)]).takeWhile (fun p ↦ decide (p.2 < m)) = l := by
            intro l hl
            induction l with
            | nil => simp [h2]
            | cons q qs ihqs =>
              have hq1 : decide (q.2 < m) = true := hl q List.mem_cons_self
              simp only [List.cons_append, List.takeWhile_cons, hq1, ↓reduceIte,
                ihqs (fun r hr ↦ hl r (List.mem_cons_of_mem q hr))]
          exact h_ind s'.pairs h1
        have hdrop_rest :
            (s'.step M).pairs.dropWhile (fun p ↦ decide (p.2 < m)) = [(M, M)] := by
          have hsp :
              (s'.step M).pairs.takeWhile (fun p ↦ decide (p.2 < m)) ++
                (s'.step M).pairs.dropWhile (fun p ↦ decide (p.2 < m)) = (s'.step M).pairs :=
            List.takeWhile_append_dropWhile
          rw [htake_pref] at hsp
          exact List.append_cancel_left (hsp.trans hstep_M)
        ext1
        rw [hpairs, htake_pref, hsplit]
        simp [hdrop_rest]

/-- Section theorem: `extremumStack s.canonicalWord = s` for every `s : ExtremumStack α`. -/
@[simp, grind =]
theorem extremumStack_canonicalWord {α : Type*} [LinearOrder α] (s : ExtremumStack α) :
    extremumStack s.canonicalWord = s :=
  extremumStack_canonicalWord_aux s.length s le_rfl

/-- Surjectivity of `extremumStack` onto `ExtremumStack α`. -/
theorem surjective_extremumStack {α : Type*} [LinearOrder α] :
    Function.Surjective (extremumStack (α := α)) :=
  fun s ↦ ⟨s.canonicalWord, extremumStack_canonicalWord s⟩

end UniquenessAndCanonicalWord

end Dynamics

end
