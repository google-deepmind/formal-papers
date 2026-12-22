module

public import PaperLib.Geometry.Convex.PolyhedralCutting.PlanarBand

import Mathlib.Data.Finset.Sort

/-!
# Maximal Planar Bands and Boundary Blocker Characterization

Maximal planar bands induced by a finite arrangement of non-vertical lines in $\mathbb{R}^2$,
the quadratic $O(|S|^2)$ upper bound on their count, open nonemptiness, and boundary-blocker
membership characterization.

## Main declarations

- `Convex.maximalBands`, `Convex.mem_closedSet_maximalBands`,
  `Convex.openSet_disjoint_carrier`, `Convex.openSet_nonempty_of_mem_maximalBands`,
  `Convex.card_maximalBands_le`, `Convex.card_maximalBands_le_four_mul`.
- `Convex.bot_mem_of_mem_maximalBands`, `Convex.top_mem_of_mem_maximalBands`,
  `Convex.PlanarBand.BlocksLeft`, `Convex.PlanarBand.blocksLeft_iff`,
  `Convex.PlanarBand.BlocksRight`, `Convex.PlanarBand.blocksRight_iff`,
  `Convex.exists_left_blocker_of_mem_maximalBands`,
  `Convex.exists_right_blocker_of_mem_maximalBands`, `Convex.mem_maximalBands_of_blockers`.

## References

* Tim Gehrunger, *Linear crossing families via dual levels*, arXiv:2609.29449 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Set

namespace Convex

/-! ### 3. Declarative maximal bands and $O(|S|^2)$ size bound -/

private noncomputable def interXs (S : Finset AffineLine2D) : Finset ℝ := by
  classical
  exact ((S ×ˢ S).filter fun p ↦ p.1.slope ≠ p.2.slope).image fun p ↦ p.1.interX p.2

private lemma mem_interXs_of_eval_eq {S : Finset AffineLine2D} {L₁ L₂ : AffineLine2D}
    (h₁ : L₁ ∈ S) (h₂ : L₂ ∈ S) (hne : L₁ ≠ L₂) {x : ℝ} (heq : L₁.eval x = L₂.eval x) :
    x ∈ interXs S := by
  classical
  obtain ⟨hs, rfl⟩ := (AffineLine2D.eval_eq_eval_iff hne x).mp heq
  exact Finset.mem_image.mpr
    ⟨(L₁, L₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h₁, h₂⟩, hs⟩, rfl⟩

private noncomputable def slabCoords (S : Finset AffineLine2D) : List ℝ :=
  (interXs S).sort

private noncomputable def slabLeft (S : Finset AffineLine2D)
    (j : Fin ((slabCoords S).length + 1)) : WithBot ℝ :=
  if h : j.val = 0 then ⊥ else ↑((slabCoords S)[j.val - 1]'(by omega))

private noncomputable def slabRight (S : Finset AffineLine2D)
    (j : Fin ((slabCoords S).length + 1)) : WithTop ℝ :=
  if h : j.val = (slabCoords S).length then ⊤ else ↑((slabCoords S)[j.val]'(by omega))

private noncomputable def slabMid (S : Finset AffineLine2D)
    (j : Fin ((slabCoords S).length + 1)) : ℝ :=
  if h0 : j.val = 0 then
    if hm : (slabCoords S).length = 0 then 0 else (slabCoords S)[0]'(by omega) - 1
  else if hm : j.val = (slabCoords S).length then
    (slabCoords S)[j.val - 1]'(by omega) + 1
  else
    ((slabCoords S)[j.val - 1]'(by omega) + (slabCoords S)[j.val]'(by omega)) / 2

private lemma slabCoords_lt {S : Finset AffineLine2D} {i k : ℕ}
    (hi : i < (slabCoords S).length) (hk : k < (slabCoords S).length) (hik : i < k) :
    (slabCoords S)[i] < (slabCoords S)[k] :=
  (Finset.sortedLT_sort (interXs S)).getElem_lt_getElem_iff.mpr hik

private lemma slabLeft_lt_slabMid (S : Finset AffineLine2D)
    (j : Fin ((slabCoords S).length + 1)) : slabLeft S j < (slabMid S j : WithBot ℝ) := by
  by_cases h0 : j.val = 0
  · simp [slabLeft, h0, WithBot.bot_lt_coe]
  · simp only [slabLeft, slabMid, h0, ↓reduceDIte, WithBot.coe_lt_coe]
    by_cases hm : j.val = (slabCoords S).length <;> simp only [hm, ↓reduceDIte]
    · linarith
    · linarith [slabCoords_lt (S := S) (by omega) (by omega) (by omega : j.val - 1 < j.val)]

private lemma slabMid_lt_slabRight (S : Finset AffineLine2D)
    (j : Fin ((slabCoords S).length + 1)) : (slabMid S j : WithTop ℝ) < slabRight S j := by
  by_cases hm : j.val = (slabCoords S).length
  · simp [slabRight, hm, WithTop.coe_lt_top]
  · simp only [slabRight, slabMid, hm, ↓reduceDIte, WithTop.coe_lt_coe]
    by_cases h0 : j.val = 0 <;> simp only [h0, ↓reduceDIte]
    · simp only [show (slabCoords S).length ≠ 0 by omega, ↓reduceDIte]; linarith
    · linarith [slabCoords_lt (S := S) (by omega) (by omega) (by omega : j.val - 1 < j.val)]

private lemma not_mem_interXs_of_open_slab {S : Finset AffineLine2D}
    {j : Fin ((slabCoords S).length + 1)} {x : ℝ}
    (hxL : slabLeft S j < (x : WithBot ℝ)) (hxR : (x : WithTop ℝ) < slabRight S j) :
    x ∉ interXs S := by
  intro hx
  have hmem : x ∈ slabCoords S := (Finset.mem_sort (· ≤ ·)).mpr hx
  obtain ⟨k, hk, hxk⟩ := List.mem_iff_getElem.mp hmem
  have hle : j.val ≤ k := by
    by_cases h0 : j.val = 0
    · omega
    · simp only [slabLeft, h0, ↓reduceDIte, WithBot.coe_lt_coe] at hxL
      rw [← hxk] at hxL
      have := (Finset.sortedLT_sort (interXs S)).getElem_lt_getElem_iff.mp hxL
      omega
  by_cases hm : j.val = (slabCoords S).length
  · omega
  · simp only [slabRight, hm, ↓reduceDIte, WithTop.coe_lt_coe] at hxR
    rw [← hxk] at hxR
    have := (Finset.sortedLT_sort (interXs S)).getElem_lt_getElem_iff.mp hxR
    omega

private lemma exists_eval_eq_between (L₁ L₂ : AffineLine2D) {a b : ℝ} (hab : a < b)
    (hcross : (L₁.eval a - L₂.eval a) * (L₁.eval b - L₂.eval b) < 0) :
    ∃ z, a < z ∧ z < b ∧ L₁.eval z = L₂.eval z := by
  let f : ℝ → ℝ := fun t ↦ L₁.eval t - L₂.eval t
  have hf_cont : Continuous f := by simp only [f, AffineLine2D.eval_apply]; fun_prop
  have hfa : f a ≠ 0 := fun h ↦ by simp only [f] at h; rw [h] at hcross; simp at hcross
  have hfb : f b ≠ 0 := fun h ↦ by simp only [f] at h; rw [h] at hcross; simp at hcross
  have hz : 0 ∈ f '' Icc a b := by
    rcases mul_neg_iff.mp hcross with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact intermediate_value_Icc' hab.le hf_cont.continuousOn ⟨hb.le, ha.le⟩
    · exact intermediate_value_Icc hab.le hf_cont.continuousOn ⟨ha.le, hb.le⟩
  obtain ⟨z, hz, hfz⟩ := hz
  exact ⟨z, lt_of_le_of_ne hz.1 (fun h : a = z ↦ hfa (h.symm ▸ hfz)),
    lt_of_le_of_ne hz.2 (fun h : z = b ↦ hfb (h ▸ hfz)), sub_eq_zero.mp hfz⟩

private lemma eval_le_of_eval_slabMid_lt {S : Finset AffineLine2D}
    {j : Fin ((slabCoords S).length + 1)} {L₁ L₂ : AffineLine2D} (h₁ : L₁ ∈ S) (h₂ : L₂ ∈ S)
    (hmid : L₁.eval (slabMid S j) < L₂.eval (slabMid S j)) {x : ℝ}
    (hxL : slabLeft S j ≤ (x : WithBot ℝ)) (hxR : (x : WithTop ℝ) ≤ slabRight S j) :
    L₁.eval x ≤ L₂.eval x := by
  by_contra hnot
  push Not at hnot
  let m := slabMid S j
  have hne : x ≠ m := fun h ↦ by subst h; linarith
  have hmL := slabLeft_lt_slabMid S j
  have hmR := slabMid_lt_slabRight S j
  have hz : ∃ z, (x < z ∧ z < m ∨ m < z ∧ z < x) ∧ L₁.eval z = L₂.eval z := by
    rcases lt_or_gt_of_ne hne with hxm | hmx
    · obtain ⟨z, hz1, hz2, hzeq⟩ := exists_eval_eq_between L₁ L₂ hxm (by nlinarith)
      exact ⟨z, Or.inl ⟨hz1, hz2⟩, hzeq⟩
    · obtain ⟨z, hz1, hz2, hzeq⟩ := exists_eval_eq_between L₁ L₂ hmx (by nlinarith)
      exact ⟨z, Or.inr ⟨hz1, hz2⟩, hzeq⟩
  obtain ⟨z, hbt, hzeq⟩ := hz
  have hzL : slabLeft S j < (z : WithBot ℝ) := hbt.elim
    (fun ⟨hxz, _⟩ ↦ lt_of_le_of_lt hxL (WithBot.coe_lt_coe.mpr hxz))
    (fun ⟨hmz, _⟩ ↦ lt_trans hmL (WithBot.coe_lt_coe.mpr hmz))
  have hzR : (z : WithTop ℝ) < slabRight S j := hbt.elim
    (fun ⟨_, hzm⟩ ↦ lt_trans (WithTop.coe_lt_coe.mpr hzm) hmR)
    (fun ⟨_, hzx⟩ ↦ lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hzx) hxR)
  have hneL : L₁ ≠ L₂ := fun h ↦ by subst h; linarith
  exact not_mem_interXs_of_open_slab hzL hzR (mem_interXs_of_eval_eq h₁ h₂ hneL hzeq)

private def lineLe (x : ℝ) (L₁ L₂ : AffineLine2D) : Prop :=
  L₁.eval x < L₂.eval x ∨ (L₁.eval x = L₂.eval x ∧
    (L₁.slope < L₂.slope ∨ (L₁.slope = L₂.slope ∧ L₁.intercept ≤ L₂.intercept)))

private lemma lineLe_trans (x : ℝ) : IsTrans AffineLine2D (lineLe x) := ⟨fun a b c hab hbc ↦ by
  rcases hab with h1 | ⟨e1, s1 | ⟨es1, i1⟩⟩ <;> rcases hbc with h2 | ⟨e2, s2 | ⟨es2, i2⟩⟩
  exacts [Or.inl (h1.trans h2), Or.inl (e2 ▸ h1), Or.inl (e2 ▸ h1), Or.inl (e1 ▸ h2),
    Or.inr ⟨e1.trans e2, Or.inl (s1.trans s2)⟩, Or.inr ⟨e1.trans e2, Or.inl (es2 ▸ s1)⟩,
    Or.inl (e1 ▸ h2), Or.inr ⟨e1.trans e2, Or.inl (es1 ▸ s2)⟩,
    Or.inr ⟨e1.trans e2, Or.inr ⟨es1.trans es2, i1.trans i2⟩⟩]⟩

private lemma lineLe_antisymm (x : ℝ) : Std.Antisymm (lineLe x) := ⟨fun a b hab hba ↦ by
  rcases hab with h1 | ⟨e1, s1 | ⟨es1, i1⟩⟩ <;> rcases hba with h2 | ⟨e2, s2 | ⟨es2, i2⟩⟩
  exacts [False.elim (lt_asymm h1 h2), False.elim (ne_of_lt h1 e2.symm),
    False.elim (ne_of_lt h1 e2.symm), False.elim (ne_of_lt h2 e1.symm),
    False.elim (lt_asymm s1 s2), False.elim (ne_of_lt s1 es2.symm),
    False.elim (ne_of_lt h2 e1.symm), False.elim (ne_of_lt s2 es1.symm),
    AffineLine2D.ext es1 (le_antisymm i1 i2)]⟩

private lemma lineLe_total (x : ℝ) : Std.Total (lineLe x) := ⟨fun a b ↦ by
  rcases lt_trichotomy (a.eval x) (b.eval x) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy a.slope b.slope with hs | hs | hs
    · exact Or.inl (Or.inr ⟨h, Or.inl hs⟩)
    · rcases le_total a.intercept b.intercept with hi | hi
      exacts [Or.inl (Or.inr ⟨h, Or.inr ⟨hs, hi⟩⟩), Or.inr (Or.inr ⟨h.symm, Or.inr ⟨hs.symm, hi⟩⟩)]
    · exact Or.inr (Or.inr ⟨h.symm, Or.inl hs⟩)
  · exact Or.inr (Or.inl h)⟩

private noncomputable def slabLines (S : Finset AffineLine2D)
    (j : Fin ((slabCoords S).length + 1)) : List AffineLine2D :=
  @Finset.sort _ S (lineLe (slabMid S j)) (Classical.decRel _)
    (lineLe_trans _) (lineLe_antisymm _) (lineLe_total _)

private lemma mem_slabLines {S : Finset AffineLine2D} {j : Fin ((slabCoords S).length + 1)}
    {L : AffineLine2D} : L ∈ slabLines S j ↔ L ∈ S := by
  classical
  exact @Finset.mem_sort _ S (lineLe (slabMid S j)) (Classical.decRel _)
    (lineLe_trans _) (lineLe_antisymm _) (lineLe_total _) L

private lemma nodup_slabLines (S : Finset AffineLine2D)
    (j : Fin ((slabCoords S).length + 1)) : (slabLines S j).Nodup := by
  classical
  exact @Finset.sort_nodup _ S (lineLe (slabMid S j)) (Classical.decRel _)
    (lineLe_trans _) (lineLe_antisymm _) (lineLe_total _)

private lemma pairwise_slabLines (S : Finset AffineLine2D)
    (j : Fin ((slabCoords S).length + 1)) :
    (slabLines S j).Pairwise (fun L₁ L₂ ↦ L₁.eval (slabMid S j) < L₂.eval (slabMid S j)) := by
  classical
  have hpw := @Finset.pairwise_sort _ S (lineLe (slabMid S j)) (Classical.decRel _)
    (lineLe_trans _) (lineLe_antisymm _) (lineLe_total _)
  refine (hpw.and (List.nodup_iff_pairwise_ne.mp (nodup_slabLines S j))).imp_of_mem ?_
  intro a b ha hb ⟨hle, hne⟩
  have hne_eval : a.eval (slabMid S j) ≠ b.eval (slabMid S j) := fun heq ↦
    not_mem_interXs_of_open_slab (slabLeft_lt_slabMid S j) (slabMid_lt_slabRight S j)
      (mem_interXs_of_eval_eq (mem_slabLines.mp ha) (mem_slabLines.mp hb) hne heq)
  exact hle.elim id fun ⟨heq, _⟩ ↦ False.elim (hne_eval heq)

private def pairWithPrev : Option AffineLine2D → List AffineLine2D →
    List (Option AffineLine2D × Option AffineLine2D)
  | prev, [] => [(prev, none)]
  | prev, b :: bs => (prev, some b) :: pairWithPrev (some b) bs

private def listPairs (ls : List AffineLine2D) : List (Option AffineLine2D × Option AffineLine2D) :=
  pairWithPrev none ls

private noncomputable def slabPairs (S : Finset AffineLine2D)
    (j : Fin ((slabCoords S).length + 1)) : List (Option AffineLine2D × Option AffineLine2D) :=
  listPairs (slabLines S j)

private noncomputable def leftSlab (S : Finset AffineLine2D)
    (j : Fin ((slabCoords S).length + 1)) (bot top : Option AffineLine2D) :
    Fin ((slabCoords S).length + 1) := by
  classical
  exact if h : (bot, top) ∈ slabPairs S j then
    (Finset.univ.filter fun i : Fin ((slabCoords S).length + 1) ↦
      i ≤ j ∧ ∀ t : Fin ((slabCoords S).length + 1),
        i ≤ t → t ≤ j → (bot, top) ∈ slabPairs S t).min'
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, fun _ h₁ h₂ ↦ (le_antisymm h₁ h₂) ▸ h⟩⟩
  else j

private noncomputable def rightSlab (S : Finset AffineLine2D)
    (j : Fin ((slabCoords S).length + 1)) (bot top : Option AffineLine2D) :
    Fin ((slabCoords S).length + 1) := by
  classical
  exact if h : (bot, top) ∈ slabPairs S j then
    (Finset.univ.filter fun i : Fin ((slabCoords S).length + 1) ↦
      j ≤ i ∧ ∀ t : Fin ((slabCoords S).length + 1),
        j ≤ t → t ≤ i → (bot, top) ∈ slabPairs S t).max'
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, fun _ h₁ h₂ ↦ (le_antisymm h₁ h₂) ▸ h⟩⟩
  else j

/-- The finite collection of maximal closed planar bands induced by a finite set of lines $S$. -/
noncomputable def maximalBands (S : Finset AffineLine2D) : Finset PlanarBand := by
  classical
  exact Finset.univ.biUnion fun j ↦
    (slabPairs S j).toFinset.image fun p ↦
      ⟨p.1, p.2, slabLeft S (leftSlab S j p.1 p.2), slabRight S (rightSlab S j p.1 p.2)⟩

private lemma leftSlab_mem {S : Finset AffineLine2D} {j : Fin ((slabCoords S).length + 1)}
    {bot top : Option AffineLine2D} (h : (bot, top) ∈ slabPairs S j) :
    leftSlab S j bot top ≤ j ∧
      ∀ t, leftSlab S j bot top ≤ t → t ≤ j → (bot, top) ∈ slabPairs S t := by
  classical
  have hm : leftSlab S j bot top ∈ Finset.univ.filter fun i : Fin ((slabCoords S).length + 1) ↦
      i ≤ j ∧ ∀ t : Fin ((slabCoords S).length + 1),
        i ≤ t → t ≤ j → (bot, top) ∈ slabPairs S t := by
    simp only [leftSlab, h, ↓reduceDIte]; exact Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hm).2

private lemma rightSlab_mem {S : Finset AffineLine2D} {j : Fin ((slabCoords S).length + 1)}
    {bot top : Option AffineLine2D} (h : (bot, top) ∈ slabPairs S j) :
    j ≤ rightSlab S j bot top ∧
      ∀ t, j ≤ t → t ≤ rightSlab S j bot top → (bot, top) ∈ slabPairs S t := by
  classical
  have hm : rightSlab S j bot top ∈ Finset.univ.filter fun i : Fin ((slabCoords S).length + 1) ↦
      j ≤ i ∧ ∀ t : Fin ((slabCoords S).length + 1),
        j ≤ t → t ≤ i → (bot, top) ∈ slabPairs S t := by
    simp only [rightSlab, h, ↓reduceDIte]; exact Finset.max'_mem _ _
  exact (Finset.mem_filter.mp hm).2

private lemma slabLeft_mono {S : Finset AffineLine2D} {i j : Fin ((slabCoords S).length + 1)}
    (hij : i ≤ j) : slabLeft S i ≤ slabLeft S j := by
  by_cases hi : i.val = 0
  · simp [slabLeft, hi]
  · have hj : j.val ≠ 0 := by omega
    simp only [slabLeft, hi, hj, ↓reduceDIte, WithBot.coe_le_coe]
    exact (eq_or_lt_of_le hij).elim (fun e ↦ e ▸ le_rfl)
      fun _ ↦ (slabCoords_lt (S := S) (by omega) (by omega) (by omega)).le

private lemma slabRight_mono {S : Finset AffineLine2D} {i j : Fin ((slabCoords S).length + 1)}
    (hij : i ≤ j) : slabRight S i ≤ slabRight S j := by
  by_cases hj : j.val = (slabCoords S).length
  · simp [slabRight, hj]
  · have hi : i.val ≠ (slabCoords S).length := by omega
    simp only [slabRight, hi, hj, ↓reduceDIte, WithTop.coe_le_coe]
    exact (eq_or_lt_of_le hij).elim (fun e ↦ e ▸ le_rfl)
      fun _ ↦ (slabCoords_lt (S := S) (by omega) (by omega) (by omega)).le

private lemma exists_slab_mem_between (S : Finset AffineLine2D)
    {l r : Fin ((slabCoords S).length + 1)} (hlr : l ≤ r) {x : ℝ}
    (hxL : slabLeft S l ≤ (x : WithBot ℝ)) (hxR : (x : WithTop ℝ) ≤ slabRight S r) :
    ∃ t : Fin ((slabCoords S).length + 1),
      l ≤ t ∧ t ≤ r ∧ slabLeft S t ≤ (x : WithBot ℝ) ∧ (x : WithTop ℝ) ≤ slabRight S t := by
  classical
  let T := Finset.univ.filter fun t : Fin ((slabCoords S).length + 1) ↦
    l ≤ t ∧ t ≤ r ∧ (x : WithTop ℝ) ≤ slabRight S t
  have hne : T.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlr, le_rfl, hxR⟩⟩
  set t := T.min' hne
  have ht := (Finset.mem_filter.mp (T.min'_mem hne)).2
  refine ⟨t, ht.1, ht.2.1, ?_, ht.2.2⟩
  rcases eq_or_lt_of_le ht.1 with heq | hlt
  · rw [show t = l from heq.symm]; exact hxL
  · have ht0 : 0 < t.val := lt_of_le_of_lt (Nat.zero_le l.val) hlt
    let t' : Fin ((slabCoords S).length + 1) := ⟨t.val - 1, by omega⟩
    have ht'_lt : t' < t := Fin.mk_lt_mk.mpr (Nat.sub_lt ht0 zero_lt_one)
    have hnot : t' ∉ T := fun h ↦ absurd (T.min'_le t' h) (not_le.mpr ht'_lt)
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hnot
    have hltR := not_le.mp (hnot (Fin.mk_le_mk.mpr (by omega)) (le_trans ht'_lt.le ht.2.1))
    have ht'_ne : t'.val ≠ (slabCoords S).length := by omega
    have ht_ne : t.val ≠ 0 := by omega
    simp only [slabRight, ht'_ne, ↓reduceDIte, WithTop.coe_lt_coe] at hltR
    simp only [slabLeft, ht_ne, ↓reduceDIte, WithBot.coe_le_coe]
    exact hltR.le

private lemma pairWithPrev_mem {prev : Option AffineLine2D} {ls : List AffineLine2D}
    {bot top : Option AffineLine2D} (hp : (bot, top) ∈ pairWithPrev prev ls) :
    (∀ a ∈ bot, prev = some a ∨ a ∈ ls) ∧ (∀ b ∈ top, b ∈ ls) := by
  induction ls generalizing prev with
  | nil =>
    simp only [pairWithPrev, List.mem_singleton, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩
    exact ⟨fun a ha ↦ Or.inl (Option.mem_def.mp ha), by simp⟩
  | cons x xs ih =>
    rcases List.mem_cons.mp hp with heq | hp'
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨fun a ha ↦ Or.inl (Option.mem_def.mp ha), by simp⟩
    · obtain ⟨h1, h2⟩ := ih hp'
      refine ⟨fun a ha ↦ ?_, fun b hb ↦ List.mem_cons_of_mem x (h2 b hb)⟩
      rcases h1 a ha with hxa | hax
      · exact Or.inr (Option.some.inj hxa ▸ by simp)
      · exact Or.inr (List.mem_cons_of_mem x hax)

private lemma listPairs_mem {ls : List AffineLine2D} {bot top : Option AffineLine2D}
    (hp : (bot, top) ∈ listPairs ls) : (∀ a ∈ bot, a ∈ ls) ∧ (∀ b ∈ top, b ∈ ls) :=
  ⟨fun a ha ↦ ((pairWithPrev_mem hp).1 a ha).resolve_left (by simp), (pairWithPrev_mem hp).2⟩

private lemma pairWithPrev_fst_isSome {u : AffineLine2D} {ls : List AffineLine2D}
    {bot top : Option AffineLine2D} (hp : (bot, top) ∈ pairWithPrev (some u) ls) :
    bot.isSome := by
  induction ls generalizing u with
  | nil =>
    simp only [pairWithPrev, List.mem_singleton, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, _⟩; simp
  | cons x xs ih =>
    rcases List.mem_cons.mp hp with heq | hp'
    · rcases Prod.mk.inj heq with ⟨rfl, _⟩; simp
    · exact ih hp'

private lemma exists_mem_pairWithPrev_bracketing {f : AffineLine2D → ℝ} {y : ℝ}
    {prev : Option AffineLine2D} {ls : List AffineLine2D}
    (hp : ∀ a ∈ prev, f a ≤ y) (hmono : ls.Pairwise (fun a b ↦ f a ≤ f b)) :
    ∃ p ∈ pairWithPrev prev ls, (∀ a ∈ p.1, f a ≤ y) ∧ (∀ b ∈ p.2, y ≤ f b) := by
  induction ls generalizing prev with
  | nil => exact ⟨(prev, none), by simp [pairWithPrev], hp, by simp⟩
  | cons x xs ih =>
    by_cases hyx : y ≤ f x
    · exact ⟨(prev, some x), by simp [pairWithPrev], hp,
        fun _ hb ↦ Option.some.inj (Option.mem_def.mp hb) ▸ hyx⟩
    · obtain ⟨p, hmem, h1, h2⟩ := ih
        (fun _ ha ↦ Option.some.inj (Option.mem_def.mp ha) ▸ (not_le.mp hyx).le)
        (List.pairwise_cons.mp hmono).2
      exact ⟨p, List.mem_cons_of_mem _ hmem, h1, h2⟩

private lemma exists_mem_listPairs_bracketing {ls : List AffineLine2D} {f : AffineLine2D → ℝ}
    (hmono : ls.Pairwise (fun a b ↦ f a ≤ f b)) (y : ℝ) :
    ∃ p ∈ listPairs ls, (∀ a ∈ p.1, f a ≤ y) ∧ (∀ b ∈ p.2, y ≤ f b) :=
  exists_mem_pairWithPrev_bracketing (by simp) hmono

private lemma mem_pairWithPrev_split {f : AffineLine2D → ℝ} {prev : Option AffineLine2D}
    {ls : List AffineLine2D} (hmono : ls.Pairwise (fun a b ↦ f a < f b))
    {bot top : Option AffineLine2D} (hp : (bot, top) ∈ pairWithPrev prev ls)
    {c : AffineLine2D} (hc : c ∈ ls) :
    (∃ a ∈ bot, f c ≤ f a) ∨ (∃ b ∈ top, f b ≤ f c) := by
  induction ls generalizing prev with
  | nil => cases hc
  | cons x xs ih =>
    rcases List.mem_cons.mp hp with heq | hp'
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hc with rfl | hcx
      · exact Or.inr ⟨c, rfl, le_rfl⟩
      · exact Or.inr ⟨x, rfl, ((List.pairwise_cons.mp hmono).1 c hcx).le⟩
    · rcases List.mem_cons.mp hc with rfl | hcx
      · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (pairWithPrev_fst_isSome hp')
        refine Or.inl ⟨a, ha, ?_⟩
        rcases (pairWithPrev_mem hp').1 a ha with heq | hax
        · cases heq; exact le_rfl
        · exact ((List.pairwise_cons.mp hmono).1 a hax).le
      · exact ih (List.pairwise_cons.mp hmono).2 hp' hcx

private lemma mem_listPairs_split {ls : List AffineLine2D} {f : AffineLine2D → ℝ}
    (hmono : ls.Pairwise (fun a b ↦ f a < f b)) {bot top : Option AffineLine2D}
    (hp : (bot, top) ∈ listPairs ls) {c : AffineLine2D} (hc : c ∈ ls) :
    (∃ a ∈ bot, f c ≤ f a) ∨ (∃ b ∈ top, f b ≤ f c) :=
  mem_pairWithPrev_split hmono hp hc

/-- The closed regions of the maximal bands of $S$ cover the entire plane $\mathbb{R}^2$. -/
theorem mem_closedSet_maximalBands (S : Finset AffineLine2D) (p : EuclideanSpace ℝ (Fin 2)) :
    ∃ B ∈ maximalBands S, p ∈ B.closedSet := by
  classical
  let m := (slabCoords S).length
  obtain ⟨j, _, _, hjL, hjR⟩ := exists_slab_mem_between S (l := ⟨0, by omega⟩) (r := ⟨m, by omega⟩)
    (Fin.mk_le_mk.mpr (by omega)) (by simp [slabLeft]) (by simp [slabRight, m])
  have hmono : (slabLines S j).Pairwise (fun a b ↦ a.eval (p 0) ≤ b.eval (p 0)) :=
    (pairwise_slabLines S j).imp_of_mem fun {a b} ha hb hlt ↦
      eval_le_of_eval_slabMid_lt (mem_slabLines.mp ha) (mem_slabLines.mp hb) hlt hjL hjR
  obtain ⟨⟨bot, top⟩, hmem, hbot, htop⟩ := exists_mem_listPairs_bracketing hmono (p 1)
  let B : PlanarBand :=
    ⟨bot, top, slabLeft S (leftSlab S j bot top), slabRight S (rightSlab S j bot top)⟩
  refine ⟨B, ?_, (PlanarBand.mem_closedSet_iff B p).mpr ⟨?_, ?_, hbot, htop⟩⟩
  · exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
      Finset.mem_image.mpr ⟨(bot, top), List.mem_toFinset.mpr hmem, rfl⟩⟩
  · exact le_trans (slabLeft_mono (leftSlab_mem hmem).1) hjL
  · exact le_trans hjR (slabRight_mono (rightSlab_mem hmem).1)

/-- For every maximal band $B$ of $S$ and every line $L \in S$, the open band $B^\circ$ is
disjoint from $L$. -/
theorem openSet_disjoint_carrier (S : Finset AffineLine2D) {B : PlanarBand}
    (hB : B ∈ maximalBands S) {L : AffineLine2D} (hL : L ∈ S) : Disjoint B.openSet L.carrier := by
  classical
  rw [Set.disjoint_iff]
  rintro p ⟨hp, hpL⟩
  rw [PlanarBand.mem_openSet_iff] at hp
  rw [AffineLine2D.mem_carrier_iff] at hpL
  rcases Finset.mem_biUnion.mp hB with ⟨j, _, hBim⟩
  rcases Finset.mem_image.mp hBim with ⟨⟨bot, top⟩, hpair, rfl⟩
  rw [List.mem_toFinset] at hpair
  have hl := leftSlab_mem hpair
  have hr := rightSlab_mem hpair
  obtain ⟨t, hlt, htr, htL, htR⟩ := exists_slab_mem_between S (le_trans hl.1 hr.1) hp.1.le hp.2.1.le
  have htp : (bot, top) ∈ slabPairs S t := by
    rcases le_or_gt t j with htj | hjt
    · exact hl.2 t hlt htj
    · exact hr.2 t hjt.le htr
  rcases mem_listPairs_split (pairwise_slabLines S t) htp (mem_slabLines.mpr hL) with
    ⟨a, ha, hle⟩ | ⟨b, hb, hle⟩
  · have haS : a ∈ S := mem_slabLines.mp ((listPairs_mem htp).1 a ha)
    have hle' : L.eval (p 0) ≤ a.eval (p 0) := hle.eq_or_lt.elim
      (fun heq ↦ by
        obtain rfl : L = a := by_contra fun hne ↦ not_mem_interXs_of_open_slab
          (slabLeft_lt_slabMid S t) (slabMid_lt_slabRight S t)
          (mem_interXs_of_eval_eq hL haS hne heq)
        exact le_rfl)
      fun hlt' ↦ eval_le_of_eval_slabMid_lt hL haS hlt' htL htR
    linarith [hp.2.2.1 a ha]
  · have hbS : b ∈ S := mem_slabLines.mp ((listPairs_mem htp).2 b hb)
    have hle' : b.eval (p 0) ≤ L.eval (p 0) := hle.eq_or_lt.elim
      (fun heq ↦ by
        obtain rfl : b = L := by_contra fun hne ↦ not_mem_interXs_of_open_slab
          (slabLeft_lt_slabMid S t) (slabMid_lt_slabRight S t)
          (mem_interXs_of_eval_eq hbS hL hne heq)
        exact le_rfl)
      fun hlt' ↦ eval_le_of_eval_slabMid_lt hbS hL hlt' htL htR
    linarith [hp.2.2.2 b hb]

private lemma listPairs_isSome {ls : List AffineLine2D} (hne : ls ≠ [])
    {bot top : Option AffineLine2D} (hp : (bot, top) ∈ listPairs ls) :
    bot.isSome ∨ top.isSome := by
  cases ls with
  | nil => exact absurd rfl hne
  | cons x xs =>
    rcases List.mem_cons.mp hp with heq | hp'
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp
    · exact Or.inl (pairWithPrev_fst_isSome hp')

private lemma pairWithPrev_lt {f : AffineLine2D → ℝ} {prev : Option AffineLine2D}
    {ls : List AffineLine2D} (hprev : ∀ u ∈ prev, ∀ v ∈ ls, f u < f v)
    (hmono : ls.Pairwise (fun a b ↦ f a < f b)) {a b : AffineLine2D}
    (hp : (some a, some b) ∈ pairWithPrev prev ls) : f a < f b := by
  induction ls generalizing prev with
  | nil => simp [pairWithPrev] at hp
  | cons x xs ih =>
    rcases List.mem_cons.mp hp with heq | hp'
    · rcases Prod.mk.inj heq with ⟨h1, h2⟩
      cases h2; exact hprev a (Option.mem_def.mpr h1.symm) b (by simp)
    · exact ih (fun _ hu v hv ↦ by cases hu; exact (List.pairwise_cons.mp hmono).1 v hv)
        (List.pairwise_cons.mp hmono).2 hp'

private lemma listPairs_lt {ls : List AffineLine2D} {f : AffineLine2D → ℝ}
    (hmono : ls.Pairwise (fun a b ↦ f a < f b)) {a b : AffineLine2D}
    (hp : (some a, some b) ∈ listPairs ls) : f a < f b :=
  pairWithPrev_lt (by simp) hmono hp

private lemma mem_pairWithPrev_of_pairwise {f : AffineLine2D → ℝ} {prev : Option AffineLine2D}
    {ls : List AffineLine2D} (hprev : ∀ u ∈ prev, ∀ v ∈ ls, f u < f v)
    (hmono : ls.Pairwise (fun a b ↦ f a < f b)) {bot top : Option AffineLine2D}
    (hb : ∀ a ∈ bot, prev = some a ∨ a ∈ ls) (ht : ∀ b ∈ top, b ∈ ls)
    (hne : bot.isSome ∨ top.isSome) (hple : ∀ u ∈ prev, ∃ a ∈ bot, f u ≤ f a)
    (hlt : ∀ a ∈ bot, ∀ b ∈ top, f a < f b)
    (hgap : ∀ c ∈ ls, (∃ a ∈ bot, f c ≤ f a) ∨ (∃ b ∈ top, f b ≤ f c)) :
    (bot, top) ∈ pairWithPrev prev ls := by
  induction ls generalizing prev with
  | nil =>
    have htopN : top = none := by
      cases top with | none => rfl | some b => exact absurd (ht b rfl) (by simp)
    subst htopN
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hne.resolve_right (by simp))
    have hprev_eq : prev = some a := (hb a ha).resolve_right (by simp)
    rw [Option.mem_def.mp ha, hprev_eq]; simp [pairWithPrev]
  | cons x xs ih =>
    by_cases hbot_eq : bot = prev
    · subst hbot_eq
      rcases top with _ | b
      · rcases hgap x (by simp) with ⟨a, ha, hle⟩ | ⟨_, hb', _⟩
        · exfalso; linarith [hprev a ha x (by simp)]
        · cases hb'
      · have hbx : b = x := by
          rcases List.mem_cons.mp (ht b rfl) with rfl | hbxs
          · rfl
          · exfalso
            rcases hgap x (by simp) with ⟨a, ha, _⟩ | ⟨b', hb', hle⟩
            · linarith [hprev a ha x (by simp)]
            · cases hb'; linarith [(List.pairwise_cons.mp hmono).1 b hbxs]
        subst hbx; simp [pairWithPrev]
    · obtain ⟨a, ha⟩ : ∃ a, a ∈ bot := by
        cases hbot : bot with
        | none =>
          cases hprev' : prev with
          | none => exact absurd (hbot.trans hprev'.symm) hbot_eq
          | some u => obtain ⟨a, ha, _⟩ := hple u (by simp [hprev']); simp [hbot] at ha
        | some a => exact ⟨a, rfl⟩
      have hax : a ∈ x :: xs := (hb a ha).resolve_left fun h ↦
        hbot_eq ((Option.mem_def.mp ha).trans h.symm)
      have hxa : f x ≤ f a := by
        rcases List.mem_cons.mp hax with rfl | haxs
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hmono).1 a haxs).le
      refine List.mem_cons_of_mem _ (ih
        (fun _ hu v hv ↦ Option.some.inj (Option.mem_def.mp hu) ▸
          (List.pairwise_cons.mp hmono).1 v hv)
        (List.pairwise_cons.mp hmono).2
        (fun a' ha' ↦ by
          cases (Option.mem_def.mp ha).symm.trans (Option.mem_def.mp ha')
          exact (List.mem_cons.mp hax).imp (fun h ↦ congrArg some h.symm) id)
        (fun b hb' ↦ (List.mem_cons.mp (ht b hb')).resolve_left fun h ↦ by
          linarith [hlt a ha x (h ▸ hb')])
        (fun _ hu ↦ Option.some.inj (Option.mem_def.mp hu) ▸ ⟨a, ha, hxa⟩)
        (fun c hc ↦ hgap c (List.mem_cons_of_mem x hc)))

private lemma mem_listPairs_of_pairwise {ls : List AffineLine2D} {f : AffineLine2D → ℝ}
    (hmono : ls.Pairwise (fun a b ↦ f a < f b)) {bot top : Option AffineLine2D}
    (hb : ∀ a ∈ bot, a ∈ ls) (ht : ∀ b ∈ top, b ∈ ls) (hne : bot.isSome ∨ top.isSome)
    (hlt : ∀ a ∈ bot, ∀ b ∈ top, f a < f b)
    (hgap : ∀ c ∈ ls, (∃ a ∈ bot, f c ≤ f a) ∨ (∃ b ∈ top, f b ≤ f c)) :
    (bot, top) ∈ listPairs ls :=
  mem_pairWithPrev_of_pairwise (by simp) hmono (fun a ha ↦ Or.inr (hb a ha)) ht hne (by simp)
    hlt hgap

private lemma pairWithPrev_inj_bot {prev : Option AffineLine2D} {ls : List AffineLine2D}
    (hnd : (∀ u ∈ prev, u ∉ ls) ∧ ls.Nodup) {a : AffineLine2D} {t₁ t₂ : Option AffineLine2D}
    (h₁ : (some a, t₁) ∈ pairWithPrev prev ls) (h₂ : (some a, t₂) ∈ pairWithPrev prev ls) :
    t₁ = t₂ := by
  induction ls generalizing prev with
  | nil =>
    simp only [pairWithPrev, List.mem_singleton, Prod.mk.injEq] at h₁ h₂
    exact h₁.2.trans h₂.2.symm
  | cons x xs ih =>
    rcases List.mem_cons.mp h₁ with heq₁ | h₁' <;> rcases List.mem_cons.mp h₂ with heq₂ | h₂'
    · exact (Prod.mk.inj heq₁).2.trans (Prod.mk.inj heq₂).2.symm
    · rcases Prod.mk.inj heq₁ with ⟨hpa, _⟩
      rcases (pairWithPrev_mem h₂').1 a rfl with hpx | haxs
      · exact absurd (Option.some.inj hpx ▸ by simp) (hnd.1 a (Option.mem_def.mpr hpa.symm))
      · exact absurd (List.mem_cons_of_mem x haxs) (hnd.1 a (Option.mem_def.mpr hpa.symm))
    · rcases Prod.mk.inj heq₂ with ⟨hpa, _⟩
      rcases (pairWithPrev_mem h₁').1 a rfl with hpx | haxs
      · exact absurd (Option.some.inj hpx ▸ by simp) (hnd.1 a (Option.mem_def.mpr hpa.symm))
      · exact absurd (List.mem_cons_of_mem x haxs) (hnd.1 a (Option.mem_def.mpr hpa.symm))
    · have hnd' := List.nodup_cons.mp hnd.2
      exact ih ⟨fun _ hu ↦ by cases hu; exact hnd'.1, hnd'.2⟩ h₁' h₂'

private lemma pairWithPrev_inj_top {prev : Option AffineLine2D} {ls : List AffineLine2D}
    (hnd : ls.Nodup) {b : AffineLine2D} {b₁ b₂ : Option AffineLine2D}
    (h₁ : (b₁, some b) ∈ pairWithPrev prev ls) (h₂ : (b₂, some b) ∈ pairWithPrev prev ls) :
    b₁ = b₂ := by
  induction ls generalizing prev with
  | nil => simp [pairWithPrev] at h₁
  | cons x xs ih =>
    have hx : x ∉ xs := (List.nodup_cons.mp hnd).1
    rcases List.mem_cons.mp h₁ with heq₁ | h₁' <;> rcases List.mem_cons.mp h₂ with heq₂ | h₂'
    · exact (Prod.mk.inj heq₁).1.trans (Prod.mk.inj heq₂).1.symm
    · rcases Prod.mk.inj heq₁ with ⟨_, hbx⟩
      exact absurd ((pairWithPrev_mem h₂').2 b rfl) (Option.some.inj hbx ▸ hx)
    · rcases Prod.mk.inj heq₂ with ⟨_, hbx⟩
      exact absurd ((pairWithPrev_mem h₁').2 b rfl) (Option.some.inj hbx ▸ hx)
    · exact ih (List.nodup_cons.mp hnd).2 h₁' h₂'

private lemma length_pairWithPrev (prev : Option AffineLine2D) (ls : List AffineLine2D) :
    (pairWithPrev prev ls).length = ls.length + 1 := by
  induction ls generalizing prev <;> simp [pairWithPrev, *]

private lemma length_slabLines (S : Finset AffineLine2D)
    (j : Fin ((slabCoords S).length + 1)) : (slabLines S j).length = S.card := by
  classical
  exact @Finset.length_sort _ S (lineLe (slabMid S j)) (Classical.decRel _)
    (lineLe_trans _) (lineLe_antisymm _) (lineLe_total _)

private lemma not_mem_slabPairs_pred_leftSlab {S : Finset AffineLine2D}
    {j : Fin ((slabCoords S).length + 1)} {bot top : Option AffineLine2D}
    (h : (bot, top) ∈ slabPairs S j) (hl : 0 < (leftSlab S j bot top).val) :
    (bot, top) ∉ slabPairs S ⟨(leftSlab S j bot top).val - 1, by
      have := (leftSlab S j bot top).isLt; omega⟩ := by
  classical
  intro hp
  let l' : Fin ((slabCoords S).length + 1) :=
    ⟨(leftSlab S j bot top).val - 1, by have := (leftSlab S j bot top).isLt; omega⟩
  have hmem : l' ∈ Finset.univ.filter fun i : Fin ((slabCoords S).length + 1) ↦
      i ≤ j ∧ ∀ t, i ≤ t → t ≤ j → (bot, top) ∈ slabPairs S t :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      le_trans (Fin.mk_le_mk.mpr (Nat.sub_le _ 1)) (leftSlab_mem h).1, fun t ht1 ht2 ↦
      (eq_or_lt_of_le ht1).elim (fun e ↦ e ▸ hp) fun hlt ↦ (leftSlab_mem h).2 t
        (Fin.mk_le_mk.mpr (Nat.le_trans (Nat.sub_add_cancel hl).symm.le
          (Nat.succ_le_of_lt (show l'.val < t.val from hlt)))) ht2⟩
  have hle : leftSlab S j bot top ≤ l' := by
    conv_lhs => simp only [leftSlab, h, ↓reduceDIte]
    exact Finset.min'_le _ l' hmem
  have : (leftSlab S j bot top).val ≤ (leftSlab S j bot top).val - 1 := hle
  omega

private lemma not_mem_slabPairs_succ_rightSlab {S : Finset AffineLine2D}
    {j : Fin ((slabCoords S).length + 1)} {bot top : Option AffineLine2D}
    (h : (bot, top) ∈ slabPairs S j) (hr : (rightSlab S j bot top).val < (slabCoords S).length) :
    (bot, top) ∉ slabPairs S ⟨(rightSlab S j bot top).val + 1, by omega⟩ := by
  classical
  intro hp
  let r' : Fin ((slabCoords S).length + 1) := ⟨(rightSlab S j bot top).val + 1, by omega⟩
  have hmem : r' ∈ Finset.univ.filter fun i : Fin ((slabCoords S).length + 1) ↦
      j ≤ i ∧ ∀ t, j ≤ t → t ≤ i → (bot, top) ∈ slabPairs S t :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      le_trans (rightSlab_mem h).1 (Fin.mk_le_mk.mpr (Nat.le_succ _)), fun t ht1 ht2 ↦
      (eq_or_lt_of_le ht2).elim (fun e ↦ e.symm ▸ hp) fun hlt ↦ (rightSlab_mem h).2 t ht1
        (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp hlt))⟩
  have hle : r' ≤ rightSlab S j bot top := by
    conv_rhs => simp only [rightSlab, h, ↓reduceDIte]
    exact Finset.le_max' _ r' hmem
  have : (rightSlab S j bot top).val + 1 ≤ (rightSlab S j bot top).val := hle
  omega

private lemma maximalBands_unique_r {S : Finset AffineLine2D}
    {j₁ j₂ : Fin ((slabCoords S).length + 1)} {bot top : Option AffineLine2D}
    (h₁ : (bot, top) ∈ slabPairs S j₁) (h₂ : (bot, top) ∈ slabPairs S j₂)
    (hl : leftSlab S j₁ bot top = leftSlab S j₂ bot top) :
    rightSlab S j₁ bot top = rightSlab S j₂ bot top := by
  have step : ∀ a b, (bot, top) ∈ slabPairs S a → (bot, top) ∈ slabPairs S b →
      leftSlab S a bot top = leftSlab S b bot top → rightSlab S a bot top ≤ rightSlab S b bot top :=
    fun a b ha hb hlab ↦ by_contra fun hlt ↦ by
      have hlt' : (rightSlab S b bot top).val < (rightSlab S a bot top).val := not_le.mp hlt
      have hrb_lt : (rightSlab S b bot top).val < (slabCoords S).length := by
        have := (rightSlab S a bot top).isLt; omega
      let rb' : Fin ((slabCoords S).length + 1) := ⟨(rightSlab S b bot top).val + 1, by omega⟩
      have h1 : leftSlab S a bot top ≤ rb' := hlab ▸ le_trans (leftSlab_mem hb).1
        (le_trans (rightSlab_mem hb).1 (Fin.mk_le_mk.mpr (Nat.le_succ _)))
      have hin : (bot, top) ∈ slabPairs S rb' := (le_or_gt rb' a).elim
        (fun hle ↦ (leftSlab_mem ha).2 rb' h1 hle)
        (fun hgt ↦ (rightSlab_mem ha).2 rb' hgt.le (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hlt')))
      exact not_mem_slabPairs_succ_rightSlab hb hrb_lt hin
  exact le_antisymm (step j₁ j₂ h₁ h₂ hl) (step j₂ j₁ h₂ h₁ hl.symm)

private lemma exists_interX_of_slab_transition {S : Finset AffineLine2D}
    {t₁ t₂ : Fin ((slabCoords S).length + 1)} {k : ℕ} (hk : k < (slabCoords S).length)
    (hadj : (t₁.val = k ∧ t₂.val = k + 1) ∨ (t₁.val = k + 1 ∧ t₂.val = k))
    {bot top : Option AffineLine2D}
    (h₁ : (bot, top) ∈ slabPairs S t₁) (h₂ : (bot, top) ∉ slabPairs S t₂) :
    ∃ (side : Bool) (L₁ L₂ : AffineLine2D),
      L₁ ∈ S ∧ L₂ ∈ S ∧ (if side then top else bot) = some L₁ ∧
        L₁.slope ≠ L₂.slope ∧ L₁.interX L₂ = (slabCoords S)[k] ∧
        ((side = false ∧ top = some L₂ ∧ L₂.eval (slabMid S t₂) < L₁.eval (slabMid S t₂)) ∨
         (side = false ∧ L₁.eval (slabMid S t₂) < L₂.eval (slabMid S t₂)) ∨
         (side = true ∧ L₂.eval (slabMid S t₂) < L₁.eval (slabMid S t₂))) := by
  have hne_ls : slabLines S t₁ ≠ [] := fun hem ↦ by
    have hem2 : slabLines S t₂ = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx ↦ by
      have : x ∈ slabLines S t₁ := mem_slabLines.mpr (mem_slabLines.mp hx)
      rw [hem] at this; simp at this
    rw [slabPairs, hem] at h₁; rw [slabPairs, hem2] at h₂; exact h₂ h₁
  have hne : bot.isSome ∨ top.isSome := listPairs_isSome hne_ls h₁
  have hb : ∀ a ∈ bot, a ∈ slabLines S t₂ := fun a ha ↦
    mem_slabLines.mpr (mem_slabLines.mp ((listPairs_mem h₁).1 a ha))
  have ht : ∀ b ∈ top, b ∈ slabLines S t₂ := fun b hb' ↦
    mem_slabLines.mpr (mem_slabLines.mp ((listPairs_mem h₁).2 b hb'))
  have hne_eval : ∀ (t : Fin ((slabCoords S).length + 1)) {a b : AffineLine2D},
      a ∈ S → b ∈ S → a ≠ b → a.eval (slabMid S t) ≠ b.eval (slabMid S t) :=
    fun t {a b} haS hbS hne heq ↦ not_mem_interXs_of_open_slab (slabLeft_lt_slabMid S t)
      (slabMid_lt_slabRight S t) (mem_interXs_of_eval_eq haS hbS hne heq)
  have hflip : ∃ (side : Bool) (L₁ L₂ : AffineLine2D), L₁ ∈ S ∧ L₂ ∈ S ∧
      (if side then top else bot) = some L₁ ∧ L₁ ≠ L₂ ∧
      (L₁.eval (slabMid S t₁) - L₂.eval (slabMid S t₁)) *
        (L₁.eval (slabMid S t₂) - L₂.eval (slabMid S t₂)) < 0 ∧
      ((side = false ∧ top = some L₂ ∧ L₂.eval (slabMid S t₂) < L₁.eval (slabMid S t₂)) ∨
       (side = false ∧ L₁.eval (slabMid S t₂) < L₂.eval (slabMid S t₂)) ∨
       (side = true ∧ L₂.eval (slabMid S t₂) < L₁.eval (slabMid S t₂))) := by
    by_contra hno
    apply h₂
    refine mem_listPairs_of_pairwise (pairwise_slabLines S t₂) hb ht hne ?_ ?_
    · intro a ha b hb'
      have hba : bot = some a := Option.mem_def.mp ha
      have htb : top = some b := Option.mem_def.mp hb'
      have h1 := listPairs_lt (pairwise_slabLines S t₁) (hba ▸ htb ▸ h₁)
      have haS := mem_slabLines.mp (hb a ha); have hbS := mem_slabLines.mp (ht b hb')
      have hneab : a ≠ b := fun h ↦ by subst h; linarith
      rcases lt_or_gt_of_ne (hne_eval t₂ haS hbS hneab) with hlt2 | hgt2
      · exact hlt2
      · exact False.elim (hno ⟨false, a, b, haS, hbS, hba, hneab, by nlinarith,
          Or.inl ⟨rfl, htb, hgt2⟩⟩)
    · intro c hc
      by_contra hgap; push Not at hgap
      have hcS := mem_slabLines.mp hc
      rcases mem_listPairs_split (pairwise_slabLines S t₁) h₁ (mem_slabLines.mpr hcS) with
        ⟨a, ha, hle⟩ | ⟨b, hb', hle⟩
      · have hba : bot = some a := Option.mem_def.mp ha
        have haS := mem_slabLines.mp (hb a ha); have hlt2 := hgap.1 a ha
        have hneac : a ≠ c := fun h ↦ by subst h; linarith
        have hlt1 : c.eval (slabMid S t₁) < a.eval (slabMid S t₁) :=
          lt_of_le_of_ne hle (hne_eval t₁ hcS haS hneac.symm)
        exact hno ⟨false, a, c, haS, hcS, hba, hneac, by nlinarith, Or.inr (Or.inl ⟨rfl, hlt2⟩)⟩
      · have htb : top = some b := Option.mem_def.mp hb'
        have hbS := mem_slabLines.mp (ht b hb'); have hlt2 := hgap.2 b hb'
        have hnebc : b ≠ c := fun h ↦ by subst h; linarith
        have hlt1 : b.eval (slabMid S t₁) < c.eval (slabMid S t₁) :=
          lt_of_le_of_ne hle (hne_eval t₁ hbS hcS hnebc)
        exact hno ⟨true, b, c, hbS, hcS, htb, hnebc, by nlinarith, Or.inr (Or.inr ⟨rfl, hlt2⟩)⟩
  obtain ⟨side, L₁, L₂, hL₁, hL₂, hside, hneL, hcross, hsgn⟩ := hflip
  let k0 : Fin ((slabCoords S).length + 1) := ⟨k, by omega⟩
  let k1 : Fin ((slabCoords S).length + 1) := ⟨k + 1, by omega⟩
  have hm_lt : slabMid S k0 < slabMid S k1 := by
    have h0 := slabMid_lt_slabRight S k0; have h1' := slabLeft_lt_slabMid S k1
    have hr0 : slabRight S k0 = ↑((slabCoords S)[k]) := by simp [slabRight, k0, Nat.ne_of_lt hk]
    have hl1 : slabLeft S k1 = ↑((slabCoords S)[k]) := by simp [slabLeft, k1]
    rw [hr0, WithTop.coe_lt_coe] at h0; rw [hl1, WithBot.coe_lt_coe] at h1'
    exact lt_trans h0 h1'
  have hcross' : (L₁.eval (slabMid S k0) - L₂.eval (slabMid S k0)) *
      (L₁.eval (slabMid S k1) - L₂.eval (slabMid S k1)) < 0 := by
    rcases hadj with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
    · rw [(Fin.ext ht1 : t₁ = k0), (Fin.ext ht2 : t₂ = k1)] at hcross; exact hcross
    · rw [(Fin.ext ht1 : t₁ = k1), (Fin.ext ht2 : t₂ = k0)] at hcross; linarith
  obtain ⟨z, hz1, hz2, hzeq⟩ := exists_eval_eq_between L₁ L₂ hm_lt hcross'
  obtain ⟨hs, hzix⟩ := (AffineLine2D.eval_eq_eval_iff hneL z).mp hzeq
  refine ⟨side, L₁, L₂, hL₁, hL₂, hside, hs, ?_, hsgn⟩
  rw [← hzix]
  obtain ⟨r, hr, hzr⟩ := List.mem_iff_getElem.mp
    ((Finset.mem_sort (· ≤ ·)).mpr (mem_interXs_of_eval_eq hL₁ hL₂ hneL hzeq))
  change r < (slabCoords S).length at hr
  change (slabCoords S)[r] = z at hzr
  have hrk : r = k := by
    by_contra hne_r
    rcases lt_or_gt_of_ne hne_r with hrk | hkr
    · have hk0 : k ≠ 0 := by omega
      have hl0 : slabLeft S k0 = ↑((slabCoords S)[k - 1]'(by omega)) := by
        simp [slabLeft, k0, hk0]
      have hmid0 := slabLeft_lt_slabMid S k0; rw [hl0, WithBot.coe_lt_coe] at hmid0
      have hle_rk : (slabCoords S)[r] ≤ (slabCoords S)[k - 1] := by
        rcases eq_or_lt_of_le (show r ≤ k - 1 by omega) with he | hl
        · simp [he]
        · exact (slabCoords_lt (S := S) hr (by omega) hl).le
      linarith
    · have hk1 : k + 1 < (slabCoords S).length := by omega
      have hr1 : slabRight S k1 = ↑((slabCoords S)[k + 1]) := by
        simp [slabRight, k1, Nat.ne_of_lt hk1]
      have hmid1 := slabMid_lt_slabRight S k1; rw [hr1, WithTop.coe_lt_coe] at hmid1
      have hle_kr : (slabCoords S)[k + 1] ≤ (slabCoords S)[r] := by
        rcases eq_or_lt_of_le (show k + 1 ≤ r by omega) with he | hl
        · simp [he]
        · exact (slabCoords_lt (S := S) hk1 hr hl).le
      linarith
  subst hrk; exact hzr.symm

private lemma slabLeft_eq_bot_iff {S : Finset AffineLine2D}
    {j : Fin ((slabCoords S).length + 1)} : slabLeft S j = ⊥ ↔ j.val = 0 := by
  by_cases h : j.val = 0 <;> simp [slabLeft, h, WithBot.coe_ne_bot]

private lemma slabLeft_injective (S : Finset AffineLine2D) : Function.Injective (slabLeft S) := by
  intro i j hij
  by_cases hi : i.val = 0
  · exact Fin.ext
      (hi.trans (slabLeft_eq_bot_iff.mp (hij.symm.trans (slabLeft_eq_bot_iff.mpr hi))).symm)
  · have hj : j.val ≠ 0 :=
      fun h ↦ hi (slabLeft_eq_bot_iff.mp (hij.trans (slabLeft_eq_bot_iff.mpr h)))
    simp only [slabLeft, hi, hj, ↓reduceDIte, WithBot.coe_inj] at hij
    have hinj : i.val - 1 = j.val - 1 := by_contra fun hne ↦ (lt_or_gt_of_ne hne).elim
      (fun h ↦ absurd hij (ne_of_lt (slabCoords_lt (S := S) (by omega) (by omega) h)))
      fun h ↦ absurd hij.symm (ne_of_lt (slabCoords_lt (S := S) (by omega) (by omega) h))
    exact Fin.ext (by omega)

/-- The number of maximal planar bands induced by $S$ is at most $2|S|^2 + |S| + 1$. -/
theorem card_maximalBands_le (S : Finset AffineLine2D) :
    (maximalBands S).card ≤ 2 * S.card ^ 2 + S.card + 1 := by
  classical
  let B0 := (maximalBands S).filter fun B ↦ B.xLeft = ⊥
  let B1 := (maximalBands S).filter fun B ↦ B.xLeft ≠ ⊥
  have hsplit : (maximalBands S).card = B0.card + B1.card :=
    (Finset.card_filter_add_card_filter_not (s := maximalBands S) (fun B ↦ B.xLeft = ⊥)).symm
  let z0 : Fin ((slabCoords S).length + 1) := ⟨0, Nat.zero_lt_succ _⟩
  have hB0 : B0.card ≤ S.card + 1 := by
    have hinj : Set.InjOn (fun B : PlanarBand ↦ (B.bot, B.top)) B0 := by
      intro B₁ h₁ B₂ h₂ heq
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp h₁) with ⟨hB₁, hx₁⟩
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp h₂) with ⟨hB₂, hx₂⟩
      rcases Finset.mem_biUnion.mp hB₁ with ⟨j₁, _, him₁⟩
      rcases Finset.mem_image.mp him₁ with ⟨⟨b₁, t₁⟩, hp₁, rfl⟩
      rcases Finset.mem_biUnion.mp hB₂ with ⟨j₂, _, him₂⟩
      rcases Finset.mem_image.mp him₂ with ⟨⟨b₂, t₂⟩, hp₂, rfl⟩
      rw [List.mem_toFinset] at hp₁ hp₂; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      have hl₁ : leftSlab S j₁ b₁ t₁ = z0 := Fin.ext (slabLeft_eq_bot_iff.mp hx₁)
      have hl₂ : leftSlab S j₂ b₁ t₁ = z0 := Fin.ext (slabLeft_eq_bot_iff.mp hx₂)
      rw [hl₁, hl₂, maximalBands_unique_r hp₁ hp₂ (hl₁.trans hl₂.symm)]
    have hmap : ∀ B ∈ B0, (B.bot, B.top) ∈ (slabPairs S z0).toFinset := by
      intro B hB
      rcases Finset.mem_filter.mp hB with ⟨hBm, hx⟩
      rcases Finset.mem_biUnion.mp hBm with ⟨j, _, him⟩
      rcases Finset.mem_image.mp him with ⟨⟨bot, top⟩, hp, rfl⟩
      rw [List.mem_toFinset] at hp ⊢
      have hl0 : leftSlab S j bot top = z0 := Fin.ext (slabLeft_eq_bot_iff.mp hx)
      exact (leftSlab_mem hp).2 z0 hl0.le (hl0 ▸ (leftSlab_mem hp).1)
    calc B0.card ≤ (slabPairs S z0).toFinset.card := Finset.card_le_card_of_injOn _ hmap hinj
      _ ≤ (slabPairs S z0).length := List.toFinset_card_le _
      _ = S.card + 1 := by rw [slabPairs, listPairs, length_pairWithPrev, length_slabLines]
  have hwit : ∀ B : PlanarBand, B ∈ B1 →
      ∃ p : Bool × AffineLine2D × AffineLine2D, p.2.1 ∈ S ∧ p.2.2 ∈ S ∧
        (if p.1 then B.top else B.bot) = some p.2.1 ∧
        ∃ j : Fin ((slabCoords S).length + 1), (B.bot, B.top) ∈ slabPairs S j ∧
          B = ⟨B.bot, B.top, slabLeft S (leftSlab S j B.bot B.top),
            slabRight S (rightSlab S j B.bot B.top)⟩ ∧
          slabLeft S (leftSlab S j B.bot B.top) = ↑(p.2.1.interX p.2.2) := by
    intro B hB
    rcases Finset.mem_filter.mp hB with ⟨hBm, hx⟩
    rcases Finset.mem_biUnion.mp hBm with ⟨j, _, him⟩
    rcases Finset.mem_image.mp him with ⟨⟨bot, top⟩, hp, rfl⟩
    rw [List.mem_toFinset] at hp
    let l := leftSlab S j bot top
    have hl_pos : 0 < l.val := Nat.pos_of_ne_zero fun h ↦ hx (slabLeft_eq_bot_iff.mpr h)
    have hk : l.val - 1 < (slabCoords S).length := by have := l.isLt; omega
    obtain ⟨side, L₁, L₂, hL₁, hL₂, hside, _, hix, _⟩ := exists_interX_of_slab_transition hk
      (Or.inr ⟨by omega, rfl⟩) ((leftSlab_mem hp).2 l le_rfl (leftSlab_mem hp).1)
      (not_mem_slabPairs_pred_leftSlab hp hl_pos)
    refine ⟨(side, L₁, L₂), hL₁, hL₂, hside, j, hp, rfl, ?_⟩
    change slabLeft S l = ↑(L₁.interX L₂); simp [slabLeft, Nat.ne_of_gt hl_pos, hix]
  let f : PlanarBand → Bool × AffineLine2D × AffineLine2D := fun B ↦
    if h : B ∈ B1 then (hwit B h).choose else (false, ⟨0, 0⟩, ⟨0, 0⟩)
  have hf_mem : ∀ B ∈ B1, f B ∈ (Finset.univ : Finset Bool) ×ˢ (S ×ˢ S) := fun B hB ↦ by
    simp only [f, hB, ↓reduceDIte]
    obtain ⟨hL₁, hL₂, _⟩ := (hwit B hB).choose_spec
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨hL₁, hL₂⟩⟩
  have hf_inj : Set.InjOn f B1 := by
    intro B₁ h₁ B₂ h₂ heq
    have h₁' := Finset.mem_coe.mp h₁; have h₂' := Finset.mem_coe.mp h₂
    simp only [f, h₁', h₂', ↓reduceDIte] at heq
    have hspec₁ := (hwit B₁ h₁').choose_spec; have hspec₂ := (hwit B₂ h₂').choose_spec
    rw [← heq] at hspec₂
    obtain ⟨_, _, hside₁, j₁, hp₁, hB₁, hix₁⟩ := hspec₁
    obtain ⟨_, _, hside₂, j₂, hp₂, hB₂, hix₂⟩ := hspec₂
    have hl_eq : leftSlab S j₁ B₁.bot B₁.top = leftSlab S j₂ B₂.bot B₂.top :=
      slabLeft_injective S (hix₁.trans hix₂.symm)
    have hpair₁ := (leftSlab_mem hp₁).2 _ le_rfl (leftSlab_mem hp₁).1
    have hpair₂ := hl_eq ▸ (leftSlab_mem hp₂).2 _ le_rfl (leftSlab_mem hp₂).1
    have hbt : B₁.bot = B₂.bot ∧ B₁.top = B₂.top := by
      cases hs : (hwit B₁ h₁').choose.1 with
      | false =>
        simp only [hs, Bool.false_eq_true, ↓reduceIte] at hside₁ hside₂
        have hb := hside₁.trans hside₂.symm; rw [← hb] at hpair₂
        exact ⟨hb, pairWithPrev_inj_bot ⟨by simp, nodup_slabLines S _⟩
          (hside₁ ▸ hpair₁) (hside₁ ▸ hpair₂)⟩
      | true =>
        simp only [hs, ↓reduceIte] at hside₁ hside₂
        have ht := hside₁.trans hside₂.symm; rw [← ht] at hpair₂
        exact ⟨pairWithPrev_inj_top (nodup_slabLines S _)
          (hside₁ ▸ hpair₁) (hside₁ ▸ hpair₂), ht⟩
    rcases hbt with ⟨hb_eq, ht_eq⟩; rw [← hb_eq, ← ht_eq] at hp₂ hl_eq
    rw [hB₁, hB₂, ← hb_eq, ← ht_eq, hl_eq, maximalBands_unique_r hp₁ hp₂ hl_eq]
  have hB1 : B1.card ≤ 2 * S.card ^ 2 := by
    calc B1.card ≤ ((Finset.univ : Finset Bool) ×ˢ (S ×ˢ S)).card :=
        Finset.card_le_card_of_injOn f hf_mem hf_inj
      _ = 2 * S.card ^ 2 := by simp [Finset.card_product]; ring
  omega

/-- Coarse quadratic upper bound `(maximalBands S).card ≤ 4 * (S.card + 1) ^ 2`. -/
theorem card_maximalBands_le_four_mul (S : Finset AffineLine2D) :
    (maximalBands S).card ≤ 4 * (S.card + 1) ^ 2 := by have := card_maximalBands_le S; nlinarith

/-! ### 4. Open nonemptiness and boundary blocker characterization -/

private lemma exists_y_between_bot_top {bot top : Option AffineLine2D} {x : ℝ}
    (h : ∀ a ∈ bot, ∀ b ∈ top, a.eval x < b.eval x) :
    ∃ y : ℝ, (∀ a ∈ bot, a.eval x < y) ∧ (∀ b ∈ top, y < b.eval x) := by
  rcases bot with _ | a <;> rcases top with _ | b
  · exact ⟨0, by simp, by simp⟩
  · exact ⟨b.eval x - 1, by simp, fun _ hb ↦ by cases hb; linarith⟩
  · exact ⟨a.eval x + 1, fun _ ha ↦ by cases ha; linarith, by simp⟩
  · have := h a rfl b rfl
    exact ⟨(a.eval x + b.eval x) / 2, fun _ ha ↦ by cases ha; linarith,
      fun _ hb ↦ by cases hb; linarith⟩

/-- Every maximal band in `maximalBands S` has a nonempty open region. -/
theorem openSet_nonempty_of_mem_maximalBands (S : Finset AffineLine2D) {B : PlanarBand}
    (hB : B ∈ maximalBands S) : B.openSet.Nonempty := by
  classical
  rcases Finset.mem_biUnion.mp hB with ⟨j, _, hBim⟩
  rcases Finset.mem_image.mp hBim with ⟨⟨bot, top⟩, hpair, rfl⟩
  rw [List.mem_toFinset] at hpair
  have hxL : slabLeft S (leftSlab S j bot top) < (slabMid S j : WithBot ℝ) :=
    lt_of_le_of_lt (slabLeft_mono (leftSlab_mem hpair).1) (slabLeft_lt_slabMid S j)
  have hxR : (slabMid S j : WithTop ℝ) < slabRight S (rightSlab S j bot top) :=
    lt_of_lt_of_le (slabMid_lt_slabRight S j) (slabRight_mono (rightSlab_mem hpair).1)
  obtain ⟨y, hyB, hyT⟩ := exists_y_between_bot_top (bot := bot) (top := top) (x := slabMid S j)
    fun a ha b hb ↦ listPairs_lt (pairwise_slabLines S j)
      (Option.mem_def.mp ha ▸ Option.mem_def.mp hb ▸ hpair)
  exact ⟨!₂[slabMid S j, y], (PlanarBand.mem_openSet_iff _ _).mpr
    ⟨hxL, hxR, by simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using hyB,
      by simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using hyT⟩⟩

/-- Any lower bounding line of `B ∈ maximalBands S` belongs to `S`. -/
theorem bot_mem_of_mem_maximalBands {S : Finset AffineLine2D} {B : PlanarBand}
    (hB : B ∈ maximalBands S) {L : AffineLine2D} (hL : L ∈ B.bot) : L ∈ S := by
  classical
  rcases Finset.mem_biUnion.mp hB with ⟨_, _, hBim⟩
  rcases Finset.mem_image.mp hBim with ⟨⟨_, _⟩, hpair, rfl⟩
  exact mem_slabLines.mp ((listPairs_mem (List.mem_toFinset.mp hpair)).1 L hL)

/-- Any upper bounding line of `B ∈ maximalBands S` belongs to `S`. -/
theorem top_mem_of_mem_maximalBands {S : Finset AffineLine2D} {B : PlanarBand}
    (hB : B ∈ maximalBands S) {L : AffineLine2D} (hL : L ∈ B.top) : L ∈ S := by
  classical
  rcases Finset.mem_biUnion.mp hB with ⟨_, _, hBim⟩
  rcases Finset.mem_image.mp hBim with ⟨⟨_, _⟩, hpair, rfl⟩
  exact mem_slabLines.mp ((listPairs_mem (List.mem_toFinset.mp hpair)).2 L hL)

/-- Pair `(L₁, L₂)` blocks the maximal band `B` at its finite left boundary `B.xLeft`. -/
def PlanarBand.BlocksLeft (B : PlanarBand) (L₁ L₂ : AffineLine2D) : Prop :=
  L₁.slope ≠ L₂.slope ∧ B.xLeft = ↑(L₁.interX L₂) ∧
    ((L₁ ∈ B.bot ∧ L₂ ∈ B.top) ∨
     (L₁ ∈ B.bot ∧ ∀ x : ℝ, (x : WithBot ℝ) < B.xLeft → L₁.eval x < L₂.eval x) ∨
     (L₁ ∈ B.top ∧ ∀ x : ℝ, (x : WithBot ℝ) < B.xLeft → L₂.eval x < L₁.eval x))

/-- Unfolding equivalence for `Convex.PlanarBand.BlocksLeft`. -/
@[simp]
theorem PlanarBand.blocksLeft_iff (B : PlanarBand) (L₁ L₂ : AffineLine2D) :
    B.BlocksLeft L₁ L₂ ↔ L₁.slope ≠ L₂.slope ∧ B.xLeft = ↑(L₁.interX L₂) ∧
      ((L₁ ∈ B.bot ∧ L₂ ∈ B.top) ∨
       (L₁ ∈ B.bot ∧ ∀ x : ℝ, (x : WithBot ℝ) < B.xLeft → L₁.eval x < L₂.eval x) ∨
       (L₁ ∈ B.top ∧ ∀ x : ℝ, (x : WithBot ℝ) < B.xLeft → L₂.eval x < L₁.eval x)) := Iff.rfl

/-- Pair `(L₁, L₂)` blocks the maximal band `B` at its finite right boundary `B.xRight`. -/
def PlanarBand.BlocksRight (B : PlanarBand) (L₁ L₂ : AffineLine2D) : Prop :=
  L₁.slope ≠ L₂.slope ∧ B.xRight = ↑(L₁.interX L₂) ∧
    ((L₁ ∈ B.bot ∧ L₂ ∈ B.top) ∨
     (L₁ ∈ B.bot ∧ ∀ x : ℝ, B.xRight < (x : WithTop ℝ) → L₁.eval x < L₂.eval x) ∨
     (L₁ ∈ B.top ∧ ∀ x : ℝ, B.xRight < (x : WithTop ℝ) → L₂.eval x < L₁.eval x))

/-- Unfolding equivalence for `Convex.PlanarBand.BlocksRight`. -/
@[simp]
theorem PlanarBand.blocksRight_iff (B : PlanarBand) (L₁ L₂ : AffineLine2D) :
    B.BlocksRight L₁ L₂ ↔ L₁.slope ≠ L₂.slope ∧ B.xRight = ↑(L₁.interX L₂) ∧
      ((L₁ ∈ B.bot ∧ L₂ ∈ B.top) ∨
       (L₁ ∈ B.bot ∧ ∀ x : ℝ, B.xRight < (x : WithTop ℝ) → L₁.eval x < L₂.eval x) ∨
       (L₁ ∈ B.top ∧ ∀ x : ℝ, B.xRight < (x : WithTop ℝ) → L₂.eval x < L₁.eval x)) := Iff.rfl

private lemma slabRight_eq_top_iff {S : Finset AffineLine2D}
    {j : Fin ((slabCoords S).length + 1)} :
    slabRight S j = ⊤ ↔ j.val = (slabCoords S).length := by
  by_cases h : j.val = (slabCoords S).length <;> simp [slabRight, h, WithTop.coe_ne_top]

private lemma exists_slab_split_of_interX {T : Finset AffineLine2D} {L₁ L₂ : AffineLine2D}
    (h₁ : L₁ ∈ T) (h₂ : L₂ ∈ T) (hs : L₁.slope ≠ L₂.slope) :
    ∃ k : ℕ, ∃ hk : k < (slabCoords T).length,
      slabRight T ⟨k, Nat.lt_succ_of_lt hk⟩ = ↑(L₁.interX L₂) ∧
      slabLeft T ⟨k + 1, Nat.succ_lt_succ hk⟩ = ↑(L₁.interX L₂) := by
  obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr
    (mem_interXs_of_eval_eq h₁ h₂ (fun h ↦ hs (congrArg AffineLine2D.slope h))
      (AffineLine2D.eval_interX_eq hs)))
  have hk' : k < (slabCoords T).length := hk
  have hkx' : (slabCoords T)[k]'hk' = L₁.interX L₂ := hkx
  exact ⟨k, hk', by simp [slabRight, hk'.ne, hkx'], by simp [slabLeft, hkx']⟩

private lemma eval_lt_of_interX_lt {L₁ L₂ : AffineLine2D} (hs : L₁.slope ≠ L₂.slope)
    {m : ℝ} (hm : m < L₁.interX L₂) (hml : L₁.eval m < L₂.eval m)
    {x : ℝ} (hx : x < L₁.interX L₂) : L₁.eval x < L₂.eval x := by
  have heq := AffineLine2D.eval_interX_eq hs
  simp only [AffineLine2D.eval_apply] at heq hml ⊢
  have h1 : (L₂.slope - L₁.slope) * (m - L₁.interX L₂) =
      (L₂.slope * m + L₂.intercept) - (L₁.slope * m + L₁.intercept) := by linear_combination heq
  have h2 : (L₂.slope - L₁.slope) * (x - L₁.interX L₂) =
      (L₂.slope * x + L₂.intercept) - (L₁.slope * x + L₁.intercept) := by linear_combination heq
  have hsl : L₂.slope - L₁.slope < 0 := by nlinarith
  nlinarith

private lemma eval_lt_of_interX_gt {L₁ L₂ : AffineLine2D} (hs : L₁.slope ≠ L₂.slope)
    {m : ℝ} (hm : L₁.interX L₂ < m) (hml : L₁.eval m < L₂.eval m)
    {x : ℝ} (hx : L₁.interX L₂ < x) : L₁.eval x < L₂.eval x := by
  have heq := AffineLine2D.eval_interX_eq hs
  simp only [AffineLine2D.eval_apply] at heq hml ⊢
  have h1 : (L₂.slope - L₁.slope) * (m - L₁.interX L₂) =
      (L₂.slope * m + L₂.intercept) - (L₁.slope * m + L₁.intercept) := by linear_combination heq
  have h2 : (L₂.slope - L₁.slope) * (x - L₁.interX L₂) =
      (L₂.slope * x + L₂.intercept) - (L₁.slope * x + L₁.intercept) := by linear_combination heq
  have hsl : 0 < L₂.slope - L₁.slope := by nlinarith
  nlinarith

/-- Any finite left boundary of `B ∈ maximalBands S` is witnessed by two lines in `S`. -/
theorem exists_left_blocker_of_mem_maximalBands {S : Finset AffineLine2D} {B : PlanarBand}
    (hB : B ∈ maximalBands S) (hL : B.xLeft ≠ ⊥) :
    ∃ L₁ ∈ S, ∃ L₂ ∈ S, B.BlocksLeft L₁ L₂ := by
  classical
  rcases Finset.mem_biUnion.mp hB with ⟨j, _, hBim⟩
  rcases Finset.mem_image.mp hBim with ⟨⟨bot, top⟩, hpair, rfl⟩
  rw [List.mem_toFinset] at hpair
  have hl_pos : 0 < (leftSlab S j bot top).val :=
    Nat.pos_of_ne_zero fun h ↦ hL (slabLeft_eq_bot_iff.mpr h)
  let l := leftSlab S j bot top
  have hk : l.val - 1 < (slabCoords S).length := by have := l.isLt; omega
  let l' : Fin ((slabCoords S).length + 1) := ⟨l.val - 1, by omega⟩
  obtain ⟨side, L₁, L₂, hL₁, hL₂, hside, hs, hix, hsgn⟩ := exists_interX_of_slab_transition hk
    (Or.inr ⟨by omega, rfl⟩) ((leftSlab_mem hpair).2 l le_rfl (leftSlab_mem hpair).1)
    (not_mem_slabPairs_pred_leftSlab hpair hl_pos)
  have hxL : slabLeft S l = ↑(L₁.interX L₂) := by
    have hl_ne : l.val ≠ 0 := Nat.ne_of_gt hl_pos
    simp only [slabLeft, l, hl_ne, ↓reduceDIte, hix]
  have hm_lt : slabMid S l' < L₁.interX L₂ := by
    have hmR := slabMid_lt_slabRight S l'
    have hr' : slabRight S l' = ↑((slabCoords S)[l.val - 1]'(by omega)) := by
      simp [slabRight, l', Nat.ne_of_lt hk]
    rw [hr', hix.symm, WithTop.coe_lt_coe] at hmR; exact hmR
  refine ⟨L₁, hL₁, L₂, hL₂, hs, hxL, ?_⟩
  rcases hsgn with ⟨rfl, rfl, _⟩ | ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩
  · exact Or.inl ⟨Option.mem_def.mpr hside, rfl⟩
  · exact Or.inr (Or.inl ⟨Option.mem_def.mpr hside, fun x hx ↦ eval_lt_of_interX_lt hs hm_lt hlt
      (by rw [hxL, WithBot.coe_lt_coe] at hx; exact hx)⟩)
  · exact Or.inr (Or.inr ⟨Option.mem_def.mpr hside, fun x hx ↦
      eval_lt_of_interX_lt hs.symm (AffineLine2D.interX_symm hs ▸ hm_lt) hlt
        (by rw [hxL, AffineLine2D.interX_symm hs, WithBot.coe_lt_coe] at hx; exact hx)⟩)

/-- Any finite right boundary of `B ∈ maximalBands S` is witnessed by two lines in `S`. -/
theorem exists_right_blocker_of_mem_maximalBands {S : Finset AffineLine2D} {B : PlanarBand}
    (hB : B ∈ maximalBands S) (hR : B.xRight ≠ ⊤) :
    ∃ L₁ ∈ S, ∃ L₂ ∈ S, B.BlocksRight L₁ L₂ := by
  classical
  rcases Finset.mem_biUnion.mp hB with ⟨j, _, hBim⟩
  rcases Finset.mem_image.mp hBim with ⟨⟨bot, top⟩, hpair, rfl⟩
  rw [List.mem_toFinset] at hpair
  let r := rightSlab S j bot top
  have hr_lt : r.val < (slabCoords S).length := by
    have hne : r.val ≠ (slabCoords S).length := fun h ↦ hR (slabRight_eq_top_iff.mpr h)
    have := r.isLt; omega
  let r' : Fin ((slabCoords S).length + 1) := ⟨r.val + 1, by omega⟩
  obtain ⟨side, L₁, L₂, hL₁, hL₂, hside, hs, hix, hsgn⟩ := exists_interX_of_slab_transition hr_lt
    (Or.inl ⟨rfl, rfl⟩) ((rightSlab_mem hpair).2 r (rightSlab_mem hpair).1 le_rfl)
    (not_mem_slabPairs_succ_rightSlab hpair hr_lt)
  have hxR : slabRight S r = ↑(L₁.interX L₂) := by
    have hr_ne : r.val ≠ (slabCoords S).length := Nat.ne_of_lt hr_lt
    simp only [slabRight, r, hr_ne, ↓reduceDIte, hix]
  have hm_gt : L₁.interX L₂ < slabMid S r' := by
    have hmL := slabLeft_lt_slabMid S r'
    have hl' : slabLeft S r' = ↑((slabCoords S)[r.val]'hr_lt) := by simp [slabLeft, r']
    rw [hl', hix.symm, WithBot.coe_lt_coe] at hmL; exact hmL
  refine ⟨L₁, hL₁, L₂, hL₂, hs, hxR, ?_⟩
  rcases hsgn with ⟨rfl, rfl, _⟩ | ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩
  · exact Or.inl ⟨Option.mem_def.mpr hside, rfl⟩
  · exact Or.inr (Or.inl ⟨Option.mem_def.mpr hside, fun x hx ↦ eval_lt_of_interX_gt hs hm_gt hlt
      (by rw [hxR, WithTop.coe_lt_coe] at hx; exact hx)⟩)
  · exact Or.inr (Or.inr ⟨Option.mem_def.mpr hside, fun x hx ↦
      eval_lt_of_interX_gt hs.symm (AffineLine2D.interX_symm hs ▸ hm_gt) hlt
        (by rw [hxR, AffineLine2D.interX_symm hs, WithTop.coe_lt_coe] at hx; exact hx)⟩)

private lemma eval_bot_lt_top_of_mem_maximalBands {S : Finset AffineLine2D} {B : PlanarBand}
    (hBS : B ∈ maximalBands S) {x : ℝ} (hxL : B.xLeft < (x : WithBot ℝ))
    (hxR : (x : WithTop ℝ) < B.xRight) {a b : AffineLine2D} (ha : a ∈ B.bot) (hb : b ∈ B.top) :
    a.eval x < b.eval x := by
  classical
  rcases Finset.mem_biUnion.mp hBS with ⟨j, _, hBim⟩
  rcases Finset.mem_image.mp hBim with ⟨⟨bot, top⟩, hpair, rfl⟩
  rw [List.mem_toFinset] at hpair
  dsimp only at hxL hxR ha hb
  obtain ⟨t, hlt, htr, htL, htR⟩ := exists_slab_mem_between S
    (le_trans (leftSlab_mem hpair).1 (rightSlab_mem hpair).1) hxL.le hxR.le
  have htp : (bot, top) ∈ slabPairs S t := by
    rcases le_or_gt t j with htj | hjt
    · exact (leftSlab_mem hpair).2 t hlt htj
    · exact (rightSlab_mem hpair).2 t hjt.le htr
  have hmid := listPairs_lt (pairwise_slabLines S t)
    (Option.mem_def.mp ha ▸ Option.mem_def.mp hb ▸ htp)
  have haS : a ∈ S := mem_slabLines.mp ((listPairs_mem htp).1 a ha)
  have hbS : b ∈ S := mem_slabLines.mp ((listPairs_mem htp).2 b hb)
  refine lt_of_le_of_ne (eval_le_of_eval_slabMid_lt haS hbS hmid htL htR) fun heq ↦ ?_
  have hneab : a ≠ b := fun h ↦ by subst h; linarith
  obtain ⟨hsab, hxix⟩ := (AffineLine2D.eval_eq_eval_iff hneab x).mp heq
  obtain ⟨k, hk, hr0, hl1⟩ := exists_slab_split_of_interX haS hbS hsab
  rw [← hxix] at hr0 hl1
  let k0 : Fin ((slabCoords S).length + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
  let k1 : Fin ((slabCoords S).length + 1) := ⟨k + 1, Nat.succ_lt_succ hk⟩
  have hk01 : k0 ≤ k1 := Fin.mk_le_mk.mpr (Nat.le_succ k)
  have hlk0 : leftSlab S j bot top ≤ k0 := by
    by_contra hnot
    have hk1l : k1 ≤ leftSlab S j bot top := Fin.mk_le_mk.mpr
      (Nat.succ_le_of_lt (show k < (leftSlab S j bot top).val from not_le.mp hnot))
    exact lt_irrefl _ (lt_of_le_of_lt (hl1 ▸ slabLeft_mono hk1l) hxL)
  have hk1r : k1 ≤ rightSlab S j bot top := by
    by_contra hnot
    have hrk0 : rightSlab S j bot top ≤ k0 := Fin.mk_le_mk.mpr
      (Nat.le_of_lt_succ (show (rightSlab S j bot top).val < k + 1 from not_le.mp hnot))
    exact lt_irrefl _ (lt_of_lt_of_le hxR (hr0 ▸ slabRight_mono hrk0))
  have hpk0 : (bot, top) ∈ slabPairs S k0 := (le_or_gt k0 j).elim
    (fun h ↦ (leftSlab_mem hpair).2 k0 hlk0 h)
    fun h ↦ (rightSlab_mem hpair).2 k0 h.le (hk01.trans hk1r)
  have hpk1 : (bot, top) ∈ slabPairs S k1 := (le_or_gt k1 j).elim
    (fun h ↦ (leftSlab_mem hpair).2 k1 (hlk0.trans hk01) h)
    fun h ↦ (rightSlab_mem hpair).2 k1 h.le hk1r
  have hm0_eval := listPairs_lt (pairwise_slabLines S k0)
    (Option.mem_def.mp ha ▸ Option.mem_def.mp hb ▸ hpk0)
  have hm1_eval := listPairs_lt (pairwise_slabLines S k1)
    (Option.mem_def.mp ha ▸ Option.mem_def.mp hb ▸ hpk1)
  have hm0_lt : slabMid S k0 < x := by
    have := slabMid_lt_slabRight S k0; rwa [hr0, WithTop.coe_lt_coe] at this
  have hm1_gt : x < slabMid S k1 := by
    have := slabLeft_lt_slabMid S k1; rwa [hl1, WithBot.coe_lt_coe] at this
  have hid0 : (b.slope - a.slope) * (slabMid S k0 - x) =
      (b.eval (slabMid S k0) - a.eval (slabMid S k0)) - (b.eval x - a.eval x) := by
    simp only [AffineLine2D.eval_apply]; ring
  have hid1 : (b.slope - a.slope) * (slabMid S k1 - x) =
      (b.eval (slabMid S k1) - a.eval (slabMid S k1)) - (b.eval x - a.eval x) := by
    simp only [AffineLine2D.eval_apply]; ring
  nlinarith

private lemma exists_y_of_mem_maximalBands {S : Finset AffineLine2D} {B : PlanarBand}
    (hBS : B ∈ maximalBands S) {x : ℝ} (hxL : B.xLeft < (x : WithBot ℝ))
    (hxR : (x : WithTop ℝ) < B.xRight) : ∃ y : ℝ, !₂[x, y] ∈ B.openSet := by
  obtain ⟨y, hyB, hyT⟩ := exists_y_between_bot_top (bot := B.bot) (top := B.top) (x := x)
    fun _ ha _ hb ↦ eval_bot_lt_top_of_mem_maximalBands hBS hxL hxR ha hb
  exact ⟨y, (PlanarBand.mem_openSet_iff _ _).mpr
    ⟨hxL, hxR, by simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using hyB,
      by simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using hyT⟩⟩

private lemma exists_between_withBot_withTop {a : WithBot ℝ} {b : WithTop ℝ}
    (h : ∀ u : ℝ, a = ↑u → ∀ v : ℝ, b = ↑v → u < v) :
    ∃ x : ℝ, a < (x : WithBot ℝ) ∧ (x : WithTop ℝ) < b := by
  rcases a with _ | u <;> rcases b with _ | v
  · exact ⟨0, WithBot.bot_lt_coe _, WithTop.coe_lt_top _⟩
  · exact ⟨v - 1, WithBot.bot_lt_coe _, WithTop.coe_lt_coe.mpr (by linarith)⟩
  · exact ⟨u + 1, WithBot.coe_lt_coe.mpr (by linarith), WithTop.coe_lt_top _⟩
  · have := h u rfl v rfl
    exact ⟨(u + v) / 2, WithBot.coe_lt_coe.mpr (by linarith), WithTop.coe_lt_coe.mpr (by linarith)⟩

private lemma exists_not_mem_interXs_between (T : Finset AffineLine2D) {a : WithBot ℝ}
    {b : WithTop ℝ} (h : ∀ u : ℝ, a = ↑u → ∀ v : ℝ, b = ↑v → u < v) :
    ∃ x : ℝ, x ∉ interXs T ∧ a < (x : WithBot ℝ) ∧ (x : WithTop ℝ) < b := by
  obtain ⟨x₁, hx₁a, hx₁b⟩ := exists_between_withBot_withTop h
  let l : ℝ := match a with | ⊥ => x₁ - 1 | (u : ℝ) => u
  let r : ℝ := match b with | ⊤ => x₁ + 1 | (v : ℝ) => v
  have hl_lt : l < r := by
    cases a with
    | bot => cases b with
      | top => dsimp [l, r]; linarith
      | coe v => dsimp [l, r]; rw [WithTop.coe_lt_coe] at hx₁b; linarith
    | coe u => cases b with
      | top => dsimp [l, r]; rw [WithBot.coe_lt_coe] at hx₁a; linarith
      | coe v => exact h u rfl v rfl
  let f : ℕ → ℝ := fun n ↦ l + (r - l) / ((n : ℝ) + 2)
  have hf_inj : Function.Injective f := fun m n hmn ↦ by
    have hdiv : (r - l) / ((m : ℝ) + 2) = (r - l) / ((n : ℝ) + 2) := by dsimp [f] at hmn; linarith
    have hinv : ((m : ℝ) + 2)⁻¹ = ((n : ℝ) + 2)⁻¹ :=
      mul_left_cancel₀ (sub_ne_zero.mpr hl_lt.ne') (by simpa [div_eq_mul_inv] using hdiv)
    exact Nat.cast_injective (show (m : ℝ) = (n : ℝ) by linarith [inv_injective hinv])
  have hlt_card : (interXs T).card < ((Finset.range ((interXs T).card + 1)).image f).card := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]; omega
  obtain ⟨_, hx_im, hx_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
  obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx_im
  have hpos1 : 0 < (r - l) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hl_lt) (by positivity)
  have hlt1 : (r - l) / ((n : ℝ) + 2) < r - l :=
    div_lt_self (sub_pos.mpr hl_lt) (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
  refine ⟨f n, hx_not, ?_, ?_⟩
  · cases a with
    | bot => exact WithBot.bot_lt_coe _
    | coe u => rw [WithBot.coe_lt_coe]; dsimp [f, l]; linarith
  · cases b with
    | top => exact WithTop.coe_lt_top _
    | coe v => rw [WithTop.coe_lt_coe]; dsimp [f, r]; linarith

private lemma slabPairs_of_overlap {S T : Finset AffineLine2D} {B : PlanarBand}
    (hBS : B ∈ maximalBands S) (hne : B.bot.isSome ∨ B.top.isSome)
    (hbot : ∀ L ∈ B.bot, L ∈ T) (htop : ∀ L ∈ B.top, L ∈ T)
    (hdisj : ∀ L ∈ T, Disjoint B.openSet L.carrier)
    {t : Fin ((slabCoords T).length + 1)}
    (hx_ov : ∃ x : ℝ, B.xLeft < (x : WithBot ℝ) ∧ (x : WithTop ℝ) < B.xRight ∧
      slabLeft T t < (x : WithBot ℝ) ∧ (x : WithTop ℝ) < slabRight T t) :
    (B.bot, B.top) ∈ slabPairs T t := by
  obtain ⟨x, hxL, hxR, htL, htR⟩ := hx_ov
  have hx_not : x ∉ interXs T := not_mem_interXs_of_open_slab htL htR
  obtain ⟨y, hy⟩ := exists_y_of_mem_maximalBands hBS hxL hxR
  rw [PlanarBand.mem_openSet_iff] at hy
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hy
  refine mem_listPairs_of_pairwise (pairwise_slabLines T t)
    (fun a ha ↦ mem_slabLines.mpr (hbot a ha)) (fun b hb ↦ mem_slabLines.mpr (htop b hb)) hne
    ?_ ?_
  · intro a ha b hb
    have hax : a.eval x < b.eval x := (hy.2.2.1 a ha).trans (hy.2.2.2 b hb)
    have hneab : a ≠ b := fun h ↦ by subst h; linarith
    have hnem : a.eval (slabMid T t) ≠ b.eval (slabMid T t) := fun heq ↦
      not_mem_interXs_of_open_slab (slabLeft_lt_slabMid T t) (slabMid_lt_slabRight T t)
        (mem_interXs_of_eval_eq (hbot a ha) (htop b hb) hneab heq)
    rcases lt_or_gt_of_ne hnem with hlt | hgt
    · exact hlt
    · exfalso; linarith [eval_le_of_eval_slabMid_lt (htop b hb) (hbot a ha) hgt htL.le htR.le]
  · intro c hc
    have hcT : c ∈ T := mem_slabLines.mp hc
    have hnot : !₂[x, c.eval x] ∉ B.openSet := fun hmem ↦
      Set.disjoint_left.mp (hdisj c hcT) hmem ((AffineLine2D.mem_carrier_iff _ _).mpr
        (by simp [Matrix.cons_val_zero, Matrix.cons_val_one]))
    rw [PlanarBand.mem_openSet_iff] at hnot
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hxL, hxR, true_and, not_and,
      not_forall, not_lt] at hnot
    by_cases hc_bot : ∃ a ∈ B.bot, c.eval x ≤ a.eval x
    · obtain ⟨a, ha, hca⟩ := hc_bot
      refine Or.inl ⟨a, ha, ?_⟩
      by_contra hlt; push Not at hlt
      have hle := eval_le_of_eval_slabMid_lt (hbot a ha) hcT hlt htL.le htR.le
      have hneca : c ≠ a := fun h ↦ by subst h; linarith
      exact hx_not (mem_interXs_of_eval_eq hcT (hbot a ha) hneca (le_antisymm hca hle))
    · obtain ⟨b, hb, hbc⟩ := hnot fun a ha ↦ lt_of_not_ge fun hle ↦ hc_bot ⟨a, ha, hle⟩
      refine Or.inr ⟨b, hb, ?_⟩
      by_contra hlt; push Not at hlt
      have hle := eval_le_of_eval_slabMid_lt hcT (htop b hb) hlt htL.le htR.le
      have hnebc : b ≠ c := fun h ↦ by subst h; linarith
      exact hx_not (mem_interXs_of_eval_eq (htop b hb) hcT hnebc (le_antisymm hbc hle))

private lemma not_mem_slabPairs_of_blocker {S T : Finset AffineLine2D} {B : PlanarBand}
    (hBS : B ∈ maximalBands S) (hbot : ∀ a ∈ B.bot, a ∈ T) (htop : ∀ b ∈ B.top, b ∈ T)
    {t : Fin ((slabCoords T).length + 1)} {L₁ L₂ : AffineLine2D} (hL₂ : L₂ ∈ T)
    (hs : L₁.slope ≠ L₂.slope) (hx_side : (slabMid T t < L₁.interX L₂ ∧
      (L₁.interX L₂ : WithBot ℝ) ≤ B.xLeft) ∨
      (B.xRight ≤ (L₁.interX L₂ : WithTop ℝ) ∧ L₁.interX L₂ < slabMid T t))
    (hno_inter : ∀ C ∈ T, C ≠ L₂ → ∀ z : ℝ,
      ((slabMid T t < z ∧ z < L₁.interX L₂) ∨ (L₁.interX L₂ < z ∧ z < slabMid T t)) →
      L₂.eval z ≠ C.eval z)
    (hblk : (L₁ ∈ B.bot ∧ L₂ ∈ B.top) ∨
      (L₁ ∈ B.bot ∧ L₁.eval (slabMid T t) < L₂.eval (slabMid T t)) ∨
      (L₁ ∈ B.top ∧ L₂.eval (slabMid T t) < L₁.eval (slabMid T t))) :
    (B.bot, B.top) ∉ slabPairs T t := by
  intro hp
  let m := slabMid T t; let xB := L₁.interX L₂
  obtain ⟨p, hp_open⟩ := openSet_nonempty_of_mem_maximalBands S hBS
  rw [PlanarBand.mem_openSet_iff] at hp_open
  have hbetween : (m < xB ∧ xB < p 0) ∨ (p 0 < xB ∧ xB < m) := by
    rcases hx_side with ⟨hm, hxL⟩ | ⟨hxR, hm⟩
    · exact Or.inl ⟨hm, WithBot.coe_lt_coe.mp (lt_of_le_of_lt hxL hp_open.1)⟩
    · exact Or.inr ⟨WithTop.coe_lt_coe.mp (lt_of_lt_of_le hp_open.2.1 hxR), hm⟩
  have hmid_lt_of_p : ∀ A C : AffineLine2D, A.eval (p 0) < C.eval (p 0) →
      A.eval m < C.eval m → A.eval xB < C.eval xB := fun A C hpAC hmAC ↦ by
    have hidP : (C.slope - A.slope) * (p 0 - xB) = (C.eval (p 0) - A.eval (p 0)) -
        (C.eval xB - A.eval xB) := by simp only [AffineLine2D.eval_apply]; ring
    have hidM : (C.slope - A.slope) * (m - xB) = (C.eval m - A.eval m) -
        (C.eval xB - A.eval xB) := by simp only [AffineLine2D.eval_apply]; ring
    rcases hbetween with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
  have hcross_inter : ∀ C ∈ T, C ≠ L₂ →
      (L₂.eval m - C.eval m) * (L₂.eval xB - C.eval xB) < 0 → False := fun C hC hCL hcr ↦ by
    rcases hbetween with ⟨hm_lt, _⟩ | ⟨_, hm_gt⟩
    · obtain ⟨z, hzm, hzx, hzeq⟩ := exists_eval_eq_between L₂ C hm_lt hcr
      exact hno_inter C hC hCL z (Or.inl ⟨hzm, hzx⟩) hzeq
    · obtain ⟨z, hzx, hzm, hzeq⟩ := exists_eval_eq_between L₂ C hm_gt (by rw [mul_comm]; exact hcr)
      exact hno_inter C hC hCL z (Or.inr ⟨hzx, hzm⟩) hzeq
  have hne_m : ∀ C ∈ T, L₂ ≠ C → L₂.eval m ≠ C.eval m := fun C hC hne heq ↦
    not_mem_interXs_of_open_slab (slabLeft_lt_slabMid T t) (slabMid_lt_slabRight T t)
      (mem_interXs_of_eval_eq hL₂ hC hne heq)
  rcases hblk with ⟨h1b, h2t⟩ | ⟨h1b, hlt⟩ | ⟨h1t, hlt⟩
  · have hm_lt := listPairs_lt (pairwise_slabLines T t)
      (Option.mem_def.mp h1b ▸ Option.mem_def.mp h2t ▸ hp)
    have hxb := hmid_lt_of_p L₁ L₂ ((hp_open.2.2.1 L₁ h1b).trans (hp_open.2.2.2 L₂ h2t)) hm_lt
    linarith [AffineLine2D.eval_interX_eq hs]
  · rcases mem_listPairs_split (pairwise_slabLines T t) hp (mem_slabLines.mpr hL₂) with
      ⟨a, ha, _⟩ | ⟨b, hb, hle⟩
    · cases (Option.mem_def.mp ha).symm.trans (Option.mem_def.mp h1b); linarith
    · have hm1 := listPairs_lt (pairwise_slabLines T t)
        (Option.mem_def.mp h1b ▸ Option.mem_def.mp hb ▸ hp)
      have hxb := hmid_lt_of_p L₁ b ((hp_open.2.2.1 L₁ h1b).trans (hp_open.2.2.2 b hb)) hm1
      have hneLb : L₂ ≠ b := fun h ↦ by subst h; linarith [AffineLine2D.eval_interX_eq hs]
      exact hcross_inter b (htop b hb) hneLb.symm (by
        nlinarith [lt_of_le_of_ne hle (Ne.symm (hne_m b (htop b hb) hneLb)),
          AffineLine2D.eval_interX_eq hs])
  · rcases mem_listPairs_split (pairwise_slabLines T t) hp (mem_slabLines.mpr hL₂) with
      ⟨a, ha, hle⟩ | ⟨b, hb, _⟩
    · have hm1 := listPairs_lt (pairwise_slabLines T t)
        (Option.mem_def.mp ha ▸ Option.mem_def.mp h1t ▸ hp)
      have hxb := hmid_lt_of_p a L₁ ((hp_open.2.2.1 a ha).trans (hp_open.2.2.2 L₁ h1t)) hm1
      have hneLa : L₂ ≠ a := fun h ↦ by subst h; linarith [AffineLine2D.eval_interX_eq hs]
      exact hcross_inter a (hbot a ha) hneLa.symm (by
        nlinarith [lt_of_le_of_ne hle (hne_m a (hbot a ha) hneLa), AffineLine2D.eval_interX_eq hs])
    · cases (Option.mem_def.mp hb).symm.trans (Option.mem_def.mp h1t); linarith

/-- Boundary-blocker criterion for membership in `maximalBands T`: if `B ∈ maximalBands S`
has both bounding lines in `T`, open set disjoint from every line in `T`, and left and right
boundaries either infinite or blocked by lines in `T`, then `B ∈ maximalBands T`. -/
theorem mem_maximalBands_of_blockers {S T : Finset AffineLine2D} {B : PlanarBand}
    (hBS : B ∈ maximalBands S) (hbot : ∀ L ∈ B.bot, L ∈ T) (htop : ∀ L ∈ B.top, L ∈ T)
    (hdisj : ∀ L ∈ T, Disjoint B.openSet L.carrier)
    (hleft : B.xLeft = ⊥ ∨ ∃ L₁ ∈ T, ∃ L₂ ∈ T, B.BlocksLeft L₁ L₂)
    (hright : B.xRight = ⊤ ∨ ∃ L₁ ∈ T, ∃ L₂ ∈ T, B.BlocksRight L₁ L₂) :
    B ∈ maximalBands T := by
  classical
  by_cases hne : B.bot.isSome ∨ B.top.isSome
  · obtain ⟨p, hp_open⟩ := openSet_nonempty_of_mem_maximalBands S hBS
    rw [PlanarBand.mem_openSet_iff] at hp_open
    have hLR : ∀ u : ℝ, B.xLeft = ↑u → ∀ v : ℝ, B.xRight = ↑v → u < v := fun u hu v hv ↦ by
      have h1 := hp_open.1; have h2 := hp_open.2.1
      rw [hu, WithBot.coe_lt_coe] at h1; rw [hv, WithTop.coe_lt_coe] at h2; exact h1.trans h2
    obtain ⟨x₀, hx₀_not, hx₀L, hx₀R⟩ := exists_not_mem_interXs_between T hLR
    obtain ⟨j, _, _, hjL, hjR⟩ := exists_slab_mem_between T (l := ⟨0, Nat.zero_lt_succ _⟩)
      (r := Fin.last (slabCoords T).length) (Fin.zero_le _) (by simp [slabLeft])
      (by simp [slabRight])
    have hjL' : slabLeft T j < (x₀ : WithBot ℝ) := lt_of_le_of_ne hjL fun heq ↦ by
      by_cases hj0 : j.val = 0
      · simp [slabLeft, hj0, WithBot.bot_ne_coe] at heq
      · simp only [slabLeft, hj0, ↓reduceDIte, WithBot.coe_inj] at heq
        exact hx₀_not (heq ▸ (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))
    have hjR' : (x₀ : WithTop ℝ) < slabRight T j := lt_of_le_of_ne hjR fun heq ↦ by
      by_cases hjm : j.val = (slabCoords T).length
      · simp [slabRight, hjm] at heq
      · simp only [slabRight, hjm, ↓reduceDIte, WithTop.coe_inj] at heq
        change x₀ = (slabCoords T)[j.val]'(by have := j.isLt; omega) at heq
        exact hx₀_not (heq.symm ▸ (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))
    have hjp : (B.bot, B.top) ∈ slabPairs T j :=
      slabPairs_of_overlap hBS hne hbot htop hdisj ⟨x₀, hx₀L, hx₀R, hjL', hjR'⟩
    have hslab_pair : ∀ t : Fin ((slabCoords T).length + 1),
        (∀ u : ℝ, B.xLeft = ↑u → (u : WithTop ℝ) < slabRight T t) →
        (∀ v : ℝ, B.xRight = ↑v → slabLeft T t < (v : WithBot ℝ)) →
        (B.bot, B.top) ∈ slabPairs T t := fun t htL htR ↦ by
      have hov : ∀ u : ℝ, max B.xLeft (slabLeft T t) = ↑u →
          ∀ v : ℝ, min B.xRight (slabRight T t) = ↑v → u < v := fun u hu v hv ↦ by
        rcases max_choice B.xLeft (slabLeft T t) with hmx | hmx <;>
          rcases min_choice B.xRight (slabRight T t) with hmn | hmn
        · exact hLR u (hmx.symm.trans hu) v (hmn.symm.trans hv)
        · have h1 := htL u (hmx.symm.trans hu); rwa [hmn.symm.trans hv, WithTop.coe_lt_coe] at h1
        · have h1 := htR v (hmn.symm.trans hv); rwa [hmx.symm.trans hu, WithBot.coe_lt_coe] at h1
        · have h1 := slabLeft_lt_slabMid T t; have h2 := slabMid_lt_slabRight T t
          rw [hmx.symm.trans hu, WithBot.coe_lt_coe] at h1
          rw [hmn.symm.trans hv, WithTop.coe_lt_coe] at h2; exact h1.trans h2
      obtain ⟨x, hx1, hx2⟩ := exists_between_withBot_withTop hov
      exact slabPairs_of_overlap hBS hne hbot htop hdisj
        ⟨x, lt_of_le_of_lt (le_max_left _ _) hx1, lt_of_lt_of_le hx2 (min_le_left _ _),
          lt_of_le_of_lt (le_max_right _ _) hx1, lt_of_lt_of_le hx2 (min_le_right _ _)⟩
    have hl_eq : slabLeft T (leftSlab T j B.bot B.top) = B.xLeft := by
      rcases hleft with hbotL | ⟨L₁, hL₁, L₂, hL₂, hs, hxL, hblk⟩
      · have h0 : ∀ t, ⟨0, Nat.zero_lt_succ _⟩ ≤ t → t ≤ j → (B.bot, B.top) ∈ slabPairs T t :=
          fun t _ htj ↦ hslab_pair t (fun u hu ↦ by simp [hbotL, WithBot.bot_ne_coe] at hu)
            (fun v hv ↦ lt_of_le_of_lt (slabLeft_mono htj)
              (hjL'.trans (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mp (hv ▸ hx₀R)))))
        have hle0 : leftSlab T j B.bot B.top ≤ ⟨0, Nat.zero_lt_succ _⟩ := by
          simp only [leftSlab, hjp, ↓reduceDIte]
          exact Finset.min'_le _ (⟨0, Nat.zero_lt_succ _⟩ : Fin ((slabCoords T).length + 1))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.zero_le j, h0⟩)
        rw [hbotL, slabLeft_eq_bot_iff]; exact Nat.eq_zero_of_le_zero hle0
      · obtain ⟨k, hk, hr0, hl1⟩ := exists_slab_split_of_interX hL₁ hL₂ hs
        let k0 : Fin ((slabCoords T).length + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
        let k1 : Fin ((slabCoords T).length + 1) := ⟨k + 1, Nat.succ_lt_succ hk⟩
        have hk1j : k1 ≤ j := by_contra fun hnot ↦ by
          have hjk0 : j ≤ k0 := Fin.mk_le_mk.mpr
            (Nat.le_of_lt_succ (show j.val < k + 1 from not_le.mp hnot))
          exact lt_irrefl _ (lt_trans (hxL ▸ hx₀L : (L₁.interX L₂ : WithBot ℝ) < x₀)
            (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mp
              (lt_of_lt_of_le hjR' (hr0 ▸ slabRight_mono hjk0)))))
        have hmem_k1 : ∀ t, k1 ≤ t → t ≤ j → (B.bot, B.top) ∈ slabPairs T t := fun t ht1 htj ↦
          hslab_pair t (fun u hu ↦ by
            rw [WithBot.coe_inj.mp (hu.symm.trans hxL)]
            exact lt_trans (WithTop.coe_lt_coe.mpr (WithBot.coe_lt_coe.mp
              (lt_of_le_of_lt (hl1 ▸ slabLeft_mono ht1) (slabLeft_lt_slabMid T t))))
              (slabMid_lt_slabRight T t))
            (fun v hv ↦ lt_of_le_of_lt (slabLeft_mono htj)
              (hjL'.trans (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mp (hv ▸ hx₀R)))))
        have hle_k1 : leftSlab T j B.bot B.top ≤ k1 := by
          simp only [leftSlab, hjp, ↓reduceDIte]
          exact Finset.min'_le _ k1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1j, hmem_k1⟩)
        have hk1_le : k1 ≤ leftSlab T j B.bot B.top := by_contra fun hnot ↦ by
          have hlk0 : leftSlab T j B.bot B.top ≤ k0 := Fin.mk_le_mk.mpr
            (Nat.le_of_lt_succ (show (leftSlab T j B.bot B.top).val < k + 1 from not_le.mp hnot))
          have hk0p := (leftSlab_mem hjp).2 k0 hlk0
            (le_trans (Fin.mk_le_mk.mpr (Nat.le_succ k)) hk1j)
          have hm_lt : slabMid T k0 < L₁.interX L₂ := by
            have := slabMid_lt_slabRight T k0; rwa [hr0, WithTop.coe_lt_coe] at this
          have hno_inter : ∀ C ∈ T, C ≠ L₂ → ∀ z : ℝ, ((slabMid T k0 < z ∧ z < L₁.interX L₂) ∨
              (L₁.interX L₂ < z ∧ z < slabMid T k0)) → L₂.eval z ≠ C.eval z :=
            fun C hC hCL z hz heq ↦ hz.elim
              (fun ⟨hzm, hzx⟩ ↦ not_mem_interXs_of_open_slab
                (lt_trans (slabLeft_lt_slabMid T k0) (WithBot.coe_lt_coe.mpr hzm))
                (hr0 ▸ WithTop.coe_lt_coe.mpr hzx) (mem_interXs_of_eval_eq hL₂ hC hCL.symm heq))
              fun ⟨hzx, hzm⟩ ↦ by linarith
          refine not_mem_slabPairs_of_blocker hBS hbot htop hL₂ hs
            (Or.inl ⟨hm_lt, hxL.symm.le⟩) hno_inter ?_ hk0p
          rcases hblk with ⟨h1b, h2t⟩ | ⟨h1b, hlt⟩ | ⟨h1t, hlt⟩
          · exact Or.inl ⟨h1b, h2t⟩
          · exact Or.inr (Or.inl ⟨h1b, hlt _ (hxL ▸ WithBot.coe_lt_coe.mpr hm_lt)⟩)
          · exact Or.inr (Or.inr ⟨h1t, hlt _ (hxL ▸ WithBot.coe_lt_coe.mpr hm_lt)⟩)
        rw [le_antisymm hle_k1 hk1_le, hl1, hxL]
    have hr_eq : slabRight T (rightSlab T j B.bot B.top) = B.xRight := by
      rcases hright with htopR | ⟨L₁, hL₁, L₂, hL₂, hs, hxR, hblk⟩
      · have hm_mem : ∀ t, j ≤ t → t ≤ Fin.last (slabCoords T).length →
            (B.bot, B.top) ∈ slabPairs T t := fun t hjt _ ↦ hslab_pair t
          (fun u hu ↦ lt_of_lt_of_le (lt_trans (WithTop.coe_lt_coe.mpr
            (WithBot.coe_lt_coe.mp (hu ▸ hx₀L))) hjR') (slabRight_mono hjt))
          (fun v hv ↦ by simp [htopR] at hv)
        have hle_m : Fin.last (slabCoords T).length ≤ rightSlab T j B.bot B.top := by
          simp only [rightSlab, hjp, ↓reduceDIte]
          exact Finset.le_max' _ _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_last j, hm_mem⟩)
        rw [htopR, slabRight_eq_top_iff]
        exact le_antisymm (Nat.le_of_lt_succ (rightSlab T j B.bot B.top).isLt) hle_m
      · obtain ⟨k, hk, hr0, hl1⟩ := exists_slab_split_of_interX hL₁ hL₂ hs
        let k0 : Fin ((slabCoords T).length + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
        let k1 : Fin ((slabCoords T).length + 1) := ⟨k + 1, Nat.succ_lt_succ hk⟩
        have hjk0 : j ≤ k0 := by_contra fun hnot ↦ by
          have hk1j : k1 ≤ j := Fin.mk_le_mk.mpr
            (Nat.succ_le_of_lt (show k < j.val from not_le.mp hnot))
          exact lt_irrefl _ (lt_trans (WithTop.coe_lt_coe.mpr (WithBot.coe_lt_coe.mp
            (lt_of_le_of_lt (hl1 ▸ slabLeft_mono hk1j) hjL'))) (hxR ▸ hx₀R))
        have hmem_k0 : ∀ t, j ≤ t → t ≤ k0 → (B.bot, B.top) ∈ slabPairs T t := fun t hjt htk ↦
          hslab_pair t (fun u hu ↦ lt_of_lt_of_le (lt_trans (WithTop.coe_lt_coe.mpr
            (WithBot.coe_lt_coe.mp (hu ▸ hx₀L))) hjR') (slabRight_mono hjt))
            (fun v hv ↦ by
              rw [WithTop.coe_inj.mp (hv.symm.trans hxR)]
              exact lt_trans (slabLeft_lt_slabMid T t) (WithBot.coe_lt_coe.mpr
                (WithTop.coe_lt_coe.mp (lt_of_lt_of_le (slabMid_lt_slabRight T t)
                  (hr0 ▸ slabRight_mono htk)))))
        have hk0_le : k0 ≤ rightSlab T j B.bot B.top := by
          simp only [rightSlab, hjp, ↓reduceDIte]
          exact Finset.le_max' _ k0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk0, hmem_k0⟩)
        have hr_le_k0 : rightSlab T j B.bot B.top ≤ k0 := by_contra fun hnot ↦ by
          have hk1r : k1 ≤ rightSlab T j B.bot B.top := Fin.mk_le_mk.mpr
            (Nat.succ_le_of_lt (show k < (rightSlab T j B.bot B.top).val from not_le.mp hnot))
          have hk1p := (rightSlab_mem hjp).2 k1
            (le_trans hjk0 (Fin.mk_le_mk.mpr (Nat.le_succ k))) hk1r
          have hm_gt : L₁.interX L₂ < slabMid T k1 := by
            have := slabLeft_lt_slabMid T k1; rwa [hl1, WithBot.coe_lt_coe] at this
          have hno_inter : ∀ C ∈ T, C ≠ L₂ → ∀ z : ℝ, ((slabMid T k1 < z ∧ z < L₁.interX L₂) ∨
              (L₁.interX L₂ < z ∧ z < slabMid T k1)) → L₂.eval z ≠ C.eval z :=
            fun C hC hCL z hz heq ↦ hz.elim (fun ⟨hzm, hzx⟩ ↦ by linarith) fun ⟨hzx, hzm⟩ ↦
              not_mem_interXs_of_open_slab (hl1 ▸ WithBot.coe_lt_coe.mpr hzx)
                (lt_trans (WithTop.coe_lt_coe.mpr hzm) (slabMid_lt_slabRight T k1))
                (mem_interXs_of_eval_eq hL₂ hC hCL.symm heq)
          refine not_mem_slabPairs_of_blocker hBS hbot htop hL₂ hs
            (Or.inr ⟨hxR.le, hm_gt⟩) hno_inter ?_ hk1p
          rcases hblk with ⟨h1b, h2t⟩ | ⟨h1b, hlt⟩ | ⟨h1t, hlt⟩
          · exact Or.inl ⟨h1b, h2t⟩
          · exact Or.inr (Or.inl ⟨h1b, hlt _ (hxR ▸ WithTop.coe_lt_coe.mpr hm_gt)⟩)
          · exact Or.inr (Or.inr ⟨h1t, hlt _ (hxR ▸ WithTop.coe_lt_coe.mpr hm_gt)⟩)
        rw [le_antisymm hr_le_k0 hk0_le, hr0, hxR]
    have hBeq : (⟨B.bot, B.top, slabLeft T (leftSlab T j B.bot B.top),
        slabRight T (rightSlab T j B.bot B.top)⟩ : PlanarBand) = B :=
      PlanarBand.ext rfl rfl hl_eq hr_eq
    rw [← hBeq]
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
      Finset.mem_image.mpr ⟨(B.bot, B.top), List.mem_toFinset.mpr hjp, rfl⟩⟩
  · push Not at hne
    have hbotN : B.bot = none := by cases hb : B.bot <;> simp_all
    have htopN : B.top = none := by cases ht : B.top <;> simp_all
    have hxL : B.xLeft = ⊥ := hleft.resolve_right fun ⟨_, _, _, _, _, _, hc⟩ ↦ by
      rcases hc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [hbotN, htopN] at h
    have hxR : B.xRight = ⊤ := hright.resolve_right fun ⟨_, _, _, _, _, _, hc⟩ ↦ by
      rcases hc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [hbotN, htopN] at h
    have hTe : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun L hL ↦
      Set.disjoint_left.mp (hdisj L hL) ((PlanarBand.mem_openSet_iff B !₂[0, L.eval 0]).mpr
        ⟨hxL ▸ WithBot.bot_lt_coe 0, hxR ▸ WithTop.coe_lt_top 0, by simp [hbotN], by simp [htopN]⟩)
        ((AffineLine2D.mem_carrier_iff L !₂[0, L.eval 0]).mpr (by simp))
    subst hTe
    have hlen : (slabCoords ∅).length = 0 := by simp [slabCoords, interXs]
    have hsl0 : slabLines ∅ 0 = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun _ h ↦ by simpa using mem_slabLines.mp h
    have h0L : (leftSlab ∅ 0 none none).val = 0 := by have := (leftSlab ∅ 0 none none).isLt; omega
    have h0R : (rightSlab ∅ 0 none none).val = 0 := by have := (rightSlab ∅ 0 none none).isLt; omega
    rw [← (PlanarBand.ext hbotN.symm htopN.symm (by simp [slabLeft, h0L, hxL])
      (by simp [slabRight, h0R, hlen, hxR]) :
      (⟨none, none, slabLeft ∅ (leftSlab ∅ 0 none none),
        slabRight ∅ (rightSlab ∅ 0 none none)⟩ : PlanarBand) = B)]
    exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨(none, none), List.mem_toFinset.mpr (by
        simp [slabPairs, listPairs, hsl0, pairWithPrev]), rfl⟩⟩

end Convex

end
