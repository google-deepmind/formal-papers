module

public import PaperLib.Probability.Concentration.FurediKomlos

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Tightened Füredi–Komlós Walk-Counting Bounds

This module refines the Füredi–Komlós 4-tag injective closed-walk counting bound from
`PaperLib.Probability.Concentration.FurediKomlos` using a disjoint-subtree exit-edge antichain
injection, reducing the branching choice exponent from `6 * (e + 1 - v)` to `4 * (e + 1 - v)`.

## Main declarations

* `ProbabilityTheory.toClosedWalk`, `ProbabilityTheory.toClosedWalk_def`,
  `ProbabilityTheory.toClosedWalk_castSucc`, `ProbabilityTheory.toClosedWalk_last`,
  `ProbabilityTheory.toClosedWalk_succ`: lifting a periodic walk `w : Fin (2 * k) → ι` to a closed
  walk `Fin (2 * k + 1) → ι`.
* `ProbabilityTheory.card_canonicalClosedWalkAllowLoops_sharp_le`,
  `ProbabilityTheory.card_canonicalClosedWalks_sharp_le`: sharpened canonical walk counting bounds
  `4 ^ (2 * k) * (k + 1) ^ (4 * (e + 1 - v) + (2 * k - 2 * e))`.

## References

* Pierfrancesco Dionigi, Dániel Keliger, *The effects of initial conditions on the accuracy of
  mean-field approximations of Markov processes on large random graphs*, arXiv:2506.12872 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace ProbabilityTheory

section ClosedWalkLift

/-- Lift a periodic walk `w : Fin (2 * k) → ι` of length `2 * k` (`1 ≤ k`) to a closed walk
`Fin (2 * k + 1) → ι` starting and ending at `w ⟨0, by omega⟩`. -/
def toClosedWalk {k : ℕ} (hk : 1 ≤ k) {ι : Type*} (w : Fin (2 * k) → ι)
    (s : Fin (2 * k + 1)) : ι :=
  if hs : s.val < 2 * k then w ⟨s.val, hs⟩ else w ⟨0, by omega⟩

/-- Definitional unfolding of `ProbabilityTheory.toClosedWalk`. -/
theorem toClosedWalk_def {k : ℕ} (hk : 1 ≤ k) {ι : Type*} (w : Fin (2 * k) → ι)
    (s : Fin (2 * k + 1)) :
    toClosedWalk hk w s = if hs : s.val < 2 * k then w ⟨s.val, hs⟩ else w ⟨0, by omega⟩ := by rfl

/-- Evaluation of `toClosedWalk hk w` at `t.castSucc` for `t : Fin (2 * k)`. -/
@[simp, grind =]
theorem toClosedWalk_castSucc {k : ℕ} (hk : 1 ≤ k) {ι : Type*} (w : Fin (2 * k) → ι)
    (t : Fin (2 * k)) :
    toClosedWalk hk w t.castSucc = w t := by
  simp [toClosedWalk, Fin.val_castSucc, t.isLt]

/-- Evaluation of `toClosedWalk hk w` at `Fin.last (2 * k)`. -/
@[simp, grind =]
theorem toClosedWalk_last {k : ℕ} (hk : 1 ≤ k) {ι : Type*} (w : Fin (2 * k) → ι) :
    toClosedWalk hk w (Fin.last (2 * k)) = w ⟨0, by omega⟩ := by
  simp [toClosedWalk]

/-- Evaluation of `toClosedWalk hk w` at `t.succ` for `t : Fin (2 * k)`. -/
theorem toClosedWalk_succ {k : ℕ} (hk : 1 ≤ k) {ι : Type*} (w : Fin (2 * k) → ι)
    {t : Fin (2 * k)} (hm : 1 ≤ 2 * k) :
    toClosedWalk hk w t.succ = w ⟨(t.val + 1) % (2 * k), Nat.mod_lt _ hm⟩ := by
  dsimp only [toClosedWalk]
  by_cases hlt : t.val + 1 < 2 * k
  · simp only [Fin.val_succ, hlt, ↓reduceDIte, Nat.mod_eq_of_lt hlt]
  · have heq : t.val + 1 = 2 * k := by omega
    simp only [Fin.val_succ, heq, lt_self_iff_false, ↓reduceDIte, Nat.mod_self]

end ClosedWalkLift

section SharpenedCanonicalCounting

private inductive StepTag
  | F
  | P
  | D_unique
  | Choice
  deriving DecidableEq

private def stepTagEquivFin4 : StepTag ≃ Fin 4 where
  toFun
    | .F => 0
    | .P => 1
    | .D_unique => 2
    | .Choice => 3
  invFun
    | ⟨0, _⟩ => .F
    | ⟨1, _⟩ => .P
    | ⟨2, _⟩ => .D_unique
    | ⟨3, _⟩ => .Choice
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private instance instFintypeStepTag : Fintype StepTag :=
  Fintype.ofEquiv (Fin 4) stepTagEquivFin4.symm

private def pVisited {m v : ℕ} (w : Fin (m + 1) → Fin v) (t : ℕ) : Finset (Fin v) :=
  (Finset.univ.filter fun s : Fin (m + 1) ↦ s.val ≤ t).image w

private def pFirstTime {m v : ℕ} (w : Fin (m + 1) → Fin v) (t : ℕ)
    (x : Fin v) : Fin (m + 1) :=
  if h : (Finset.univ.filter fun s : Fin (m + 1) ↦ s.val ≤ t ∧ w s = x).Nonempty then
    (Finset.univ.filter fun s : Fin (m + 1) ↦ s.val ≤ t ∧ w s = x).min' h
  else 0

private def pParent {m v : ℕ} (w : Fin (m + 1) → Fin v) (t : ℕ) (x : Fin v) : Fin v :=
  let s := pFirstTime w t x
  if 0 < s.val then w ⟨s.val - 1, by omega⟩ else x

private def pEdgeCount {m v : ℕ} (w : Fin (m + 1) → Fin v) (t : ℕ)
    (a : Sym2 (Fin v)) : ℕ :=
  #(Finset.univ.filter fun s : Fin m ↦ s.val < t ∧ s(w s.castSucc, w s.succ) = a)

private def pOneVisitChildren {m v : ℕ} (w : Fin (m + 1) → Fin v) (t : ℕ)
    (u : Fin v) : Finset (Fin v) :=
  (pVisited w t).filter fun c ↦
    c.val ≠ 0 ∧ pParent w t c = u ∧ pEdgeCount w t s(u, c) = 1

private lemma pVisited_congr {m v : ℕ} {w₁ w₂ : Fin (m + 1) → Fin v} {t : ℕ}
    (h : ∀ s : Fin (m + 1), s.val ≤ t → w₁ s = w₂ s) :
    pVisited w₁ t = pVisited w₂ t := by
  ext x
  simp only [pVisited, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨s, hst, rfl⟩
  · exact ⟨s, hst, (h s hst).symm⟩
  · exact ⟨s, hst, h s hst⟩

private lemma pFirstTime_congr {m v : ℕ} {w₁ w₂ : Fin (m + 1) → Fin v} {t : ℕ}
    (h : ∀ s : Fin (m + 1), s.val ≤ t → w₁ s = w₂ s) (x : Fin v) :
    pFirstTime w₁ t x = pFirstTime w₂ t x := by
  have hfilt : Finset.univ.filter (fun s : Fin (m + 1) ↦ s.val ≤ t ∧ w₁ s = x) =
      Finset.univ.filter (fun s : Fin (m + 1) ↦ s.val ≤ t ∧ w₂ s = x) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hs ↦ ⟨hs.1, h s hs.1 ▸ hs.2⟩, fun hs ↦ ⟨hs.1, (h s hs.1).symm ▸ hs.2⟩⟩
  simp only [pFirstTime, hfilt]

private lemma pFirstTime_le_of_eq {m v : ℕ} {w : Fin (m + 1) → Fin v} {t : ℕ}
    {s : Fin (m + 1)} (hst : s.val ≤ t) :
    pFirstTime w t (w s) ≤ s := by
  have hne : (Finset.univ.filter fun s' : Fin (m + 1) ↦ s'.val ≤ t ∧ w s' = w s).Nonempty :=
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst, rfl⟩⟩
  simpa [pFirstTime, hne] using
    Finset.min'_le _ s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst, rfl⟩)

private lemma pFirstTime_spec {m v : ℕ} {w : Fin (m + 1) → Fin v} {t : ℕ} {x : Fin v}
    (hx : x ∈ pVisited w t) :
    (pFirstTime w t x).val ≤ t ∧ w (pFirstTime w t x) = x := by
  simp only [pVisited, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  have hne : (Finset.univ.filter fun s : Fin (m + 1) ↦ s.val ≤ t ∧ w s = x).Nonempty := by
    obtain ⟨s, hst, rfl⟩ := hx; exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst, rfl⟩⟩
  have hmem := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  simpa [pFirstTime, hne] using hmem

private lemma pParent_congr {m v : ℕ} {w₁ w₂ : Fin (m + 1) → Fin v} {t : ℕ}
    (h : ∀ s : Fin (m + 1), s.val ≤ t → w₁ s = w₂ s) (x : Fin v) :
    pParent w₁ t x = pParent w₂ t x := by
  have hft := pFirstTime_congr h x
  dsimp only [pParent]
  by_cases h1 : 0 < (pFirstTime w₁ t x).val
  · have h2 : 0 < (pFirstTime w₂ t x).val := hft ▸ h1
    have hle : (pFirstTime w₁ t x).val ≤ t := by
      dsimp only [pFirstTime] at h1 ⊢
      split_ifs at h1 ⊢ with hne
      · exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2.1
      · simp at h1
    have hpre := h ⟨(pFirstTime w₁ t x).val - 1, by omega⟩ (by simp; omega)
    simp only [h1, h2, ↓reduceIte]
    rw [hpre]
    congr 1
    exact Fin.ext (by simp [hft])
  · have h2 : ¬ 0 < (pFirstTime w₂ t x).val := hft ▸ h1
    simp only [h1, h2, ↓reduceIte]

private lemma pEdgeCount_congr {m v : ℕ} {w₁ w₂ : Fin (m + 1) → Fin v} {t : ℕ}
    (h : ∀ s : Fin (m + 1), s.val ≤ t → w₁ s = w₂ s) (a : Sym2 (Fin v)) :
    pEdgeCount w₁ t a = pEdgeCount w₂ t a := by
  dsimp only [pEdgeCount]
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hs ↦ ⟨hs.1, ?_⟩, fun hs ↦ ⟨hs.1, ?_⟩⟩
  · have h1 := h s.castSucc (by simp [Fin.val_castSucc]; omega)
    have h2 := h s.succ (by simp; omega)
    simpa [h1, h2] using hs.2
  · have h1 := h s.castSucc (by simp [Fin.val_castSucc]; omega)
    have h2 := h s.succ (by simp; omega)
    simpa [h1, h2] using hs.2

private lemma pOneVisitChildren_congr {m v : ℕ} {w₁ w₂ : Fin (m + 1) → Fin v} {t : ℕ}
    (h : ∀ s : Fin (m + 1), s.val ≤ t → w₁ s = w₂ s) (u : Fin v) :
    pOneVisitChildren w₁ t u = pOneVisitChildren w₂ t u := by
  dsimp only [pOneVisitChildren]
  rw [pVisited_congr h]
  ext c
  simp only [Finset.mem_filter, pParent_congr h c, pEdgeCount_congr h s(u, c)]

private lemma pFirstTime_eq_of_mem {m v : ℕ} {w : Fin (m + 1) → Fin v} {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) {x : Fin v} (hx : x ∈ pVisited w t₁) :
    pFirstTime w t₁ x = pFirstTime w t₂ x := by
  obtain ⟨hle1, hw1⟩ := pFirstTime_spec hx
  have hx2 : x ∈ pVisited w t₂ := by
    simp only [pVisited, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx ⊢
    obtain ⟨s, hs, rfl⟩ := hx
    exact ⟨s, hs.trans ht, rfl⟩
  obtain ⟨hle2, hw2⟩ := pFirstTime_spec hx2
  refine le_antisymm ?_ ?_
  · have h1 := pFirstTime_le_of_eq (w := w) (t := t₂) (s := pFirstTime w t₁ x) (hle1.trans ht)
    rw [hw1] at h1
    have h2 := pFirstTime_le_of_eq (w := w) (t := t₁) (s := pFirstTime w t₂ x) (le_trans h1 hle1)
    rwa [hw2] at h2
  · have h1 := pFirstTime_le_of_eq (w := w) (t := t₂) (s := pFirstTime w t₁ x) (hle1.trans ht)
    rwa [hw1] at h1

private lemma pParent_eq_of_mem {m v : ℕ} {w : Fin (m + 1) → Fin v} {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) {x : Fin v} (hx : x ∈ pVisited w t₁) :
    pParent w t₁ x = pParent w t₂ x := by
  simp only [pParent, pFirstTime_eq_of_mem ht hx]

private lemma pVisited_F_succ {k v e : ℕ} {w : Fin (2 * k + 1) → Fin v}
    (hw : IsCanonicalClosedWalkAllowLoops k v e w) {t : Fin (2 * k)}
    (hnew : w t.succ ∉ pVisited w t.val) :
    (w t.succ).val = (pVisited w t.val).card := by
  have hlt : ∀ x : Fin v, x < w t.succ → x ∈ pVisited w t.val := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := hw.2.2.2.1 t.succ x hx
    refine Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    change s.val < t.val + 1 at hs; omega
  have hge : ∀ x ∈ pVisited w t.val, x < w t.succ := by
    intro x hx
    by_contra hle
    push Not at hle
    rcases hle.eq_or_lt with rfl | hgt
    · exact hnew hx
    · simp only [pVisited, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨s, hs, rfl⟩ := hx
      obtain ⟨s', hs', hws'⟩ := hw.2.2.2.1 s (w t.succ) hgt
      apply hnew
      refine Finset.mem_image.mpr ⟨s', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hws'⟩
      have : s'.val < s.val := hs'; omega
  have heq : pVisited w t.val = Finset.univ.filter (fun x : Fin v ↦ x < w t.succ) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hge x, hlt x⟩
  rw [heq]
  have hinj : #(Finset.univ.filter fun x : Fin v ↦ x < w t.succ) = (w t.succ).val := by
    trans #(Finset.univ.image (Fin.castLE (le_of_lt (w t.succ).isLt) :
      Fin (w t.succ).val → Fin v))
    · congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff,
        Fin.val_castLE]
      exact ⟨fun hx ↦ ⟨⟨x.val, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ by
        change x.val < (w t.succ).val; rw [← hy]; exact y.isLt⟩
    · rw [Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_fin]
  exact hinj.symm

private lemma tree_length_eq_dist {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    {q : T.Walk u v} (hq : q.IsPath) : q.length = T.dist u v := by
  obtain ⟨p, hp, hplen⟩ := (hT.connected u v).exists_path_of_dist
  rw [← hplen, Subtype.mk.inj ((hT.isAcyclic.subsingleton_path u v).elim ⟨q, hq⟩ ⟨p, hp⟩)]

private lemma tree_treeChild_penultimate {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {root c : V} (hc : c ≠ root) {q : T.Walk root c} (hq : q.IsPath) :
    SimpleGraph.treeChild T root q.penultimate c := by
  classical
  have hnil : ¬ q.Nil := hq.nil_iff_eq.not.mpr hc.symm
  have hadj := q.adj_penultimate hnil
  have hq_eq : q.dropLast.concat hadj = q := q.concat_dropLast hadj
  have hdrop_path : q.dropLast.IsPath :=
    SimpleGraph.Walk.IsPath.mk' (by
      rw [SimpleGraph.Walk.support_dropLast hnil]
      exact hq.support_nodup.sublist (List.dropLast_sublist _))
  refine ⟨hadj, ?_⟩
  have hlen : q.dropLast.length + 1 = q.length := by
    rw [← hq_eq, SimpleGraph.Walk.length_concat]; simp
  rw [← tree_length_eq_dist hT hq, ← tree_length_eq_dist hT hdrop_path, hlen]

private lemma tree_treeChild_unique_parent {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {root p₁ p₂ c : V} (h₁ : SimpleGraph.treeChild T root p₁ c)
    (h₂ : SimpleGraph.treeChild T root p₂ c) : p₁ = p₂ := by
  classical
  obtain ⟨q₁, hq₁⟩ := hT.connected.exists_isPath root p₁
  obtain ⟨q₂, hq₂⟩ := hT.connected.exists_isPath root p₂
  have hnot1 : c ∉ q₁.support := fun hm ↦ by
    have := q₁.length_takeUntil_le_length hm
    have := tree_length_eq_dist hT (hq₁.takeUntil hm)
    have := tree_length_eq_dist hT hq₁
    have := h₁.2; omega
  have hnot2 : c ∉ q₂.support := fun hm ↦ by
    have := q₂.length_takeUntil_le_length hm
    have := tree_length_eq_dist hT (hq₂.takeUntil hm)
    have := tree_length_eq_dist hT hq₂
    have := h₂.2; omega
  have heq : q₁.concat h₁.1 = q₂.concat h₂.1 :=
    Subtype.mk.inj ((hT.isAcyclic.subsingleton_path root c).elim
      ⟨q₁.concat h₁.1, hq₁.concat hnot1 h₁.1⟩ ⟨q₂.concat h₂.1, hq₂.concat hnot2 h₂.1⟩)
  simpa using congrArg SimpleGraph.Walk.penultimate heq

private lemma spanTree_isTree {k v e : ℕ} {w : Fin (2 * k + 1) → Fin v}
    (hw : IsCanonicalClosedWalkAllowLoops k v e w) :
    ∃ T : SimpleGraph (Fin v), T.IsTree ∧
      (∀ x y : Fin v, T.Adj x y ↔
        (x.val ≠ 0 ∧ pParent w (2 * k) x = y) ∨
          (y.val ≠ 0 ∧ pParent w (2 * k) y = x)) ∧
      (∀ x : Fin v, x.val ≠ 0 → pParent w (2 * k) x < x) ∧
      (∀ x : Fin v, x.val ≠ 0 → 0 < (pFirstTime w (2 * k) x).val) := by
  have hv_pos : 0 < v := Nat.zero_lt_of_lt (w 0).isLt
  have hmem_all : ∀ x : Fin v, x ∈ pVisited w (2 * k) := fun x ↦ by
    obtain ⟨s, hs⟩ := hw.2.2.1 x
    exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Nat.lt_succ_iff.mp s.isLt⟩, hs⟩
  have hft_pos : ∀ x : Fin v, x.val ≠ 0 → 0 < (pFirstTime w (2 * k) x).val := fun x hx ↦ by
    obtain ⟨_, hweq⟩ := pFirstTime_spec (hmem_all x)
    by_contra h0
    have hz : pFirstTime w (2 * k) x = 0 := Fin.ext (Nat.eq_zero_of_not_pos h0)
    rw [hz] at hweq
    exact hx ((congrArg Fin.val hweq).symm.trans hw.1)
  have hpar_lt : ∀ x : Fin v, x.val ≠ 0 → pParent w (2 * k) x < x := by
    intro x hx
    have hpos := hft_pos x hx
    obtain ⟨_, hweq⟩ := pFirstTime_spec (hmem_all x)
    have hpar_eq : pParent w (2 * k) x =
        w ⟨(pFirstTime w (2 * k) x).val - 1, by omega⟩ := by simp [pParent, hpos]
    rw [hpar_eq]
    by_contra hge
    push Not at hge
    rcases hge.eq_or_lt with heq | hgt
    · have hle := pFirstTime_le_of_eq (w := w) (t := 2 * k)
        (s := ⟨(pFirstTime w (2 * k) x).val - 1, by omega⟩) (by omega)
      rw [← heq] at hle
      change (pFirstTime w (2 * k) x).val ≤ (pFirstTime w (2 * k) x).val - 1 at hle; omega
    · obtain ⟨s, hs_lt, hws⟩ := hw.2.2.2.1
        ⟨(pFirstTime w (2 * k) x).val - 1, by omega⟩ x hgt
      have hle := pFirstTime_le_of_eq (w := w) (t := 2 * k) (s := s) (by
        have := s.isLt; omega)
      rw [hws] at hle
      have : s.val < (pFirstTime w (2 * k) x).val - 1 := hs_lt
      have : (pFirstTime w (2 * k) x).val ≤ s.val := hle; omega
  let T : SimpleGraph (Fin v) :=
    { Adj := fun x y ↦ (x.val ≠ 0 ∧ pParent w (2 * k) x = y) ∨
        (y.val ≠ 0 ∧ pParent w (2 * k) y = x)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun x h ↦ by
        rcases h with ⟨hx, heq⟩ | ⟨hx, heq⟩ <;> exact (hpar_lt x hx).ne heq⟩ }
  have hacyc : T.IsAcyclic := by
    refine SimpleGraph.isAcyclic_of_forall_adj_le_eq (id : Fin v → Fin v)
      fun a u z hau haz hu ha_z ↦ ?_
    rcases hau with ⟨ha0, rfl⟩ | ⟨hu0, rfl⟩
    · rcases haz with ⟨_, rfl⟩ | ⟨hz0, rfl⟩
      · rfl
      · exact False.elim ((hpar_lt z hz0).not_ge ha_z)
    · exact False.elim ((hpar_lt u hu0).not_ge hu)
  have hconn : T.Connected := by
    rw [SimpleGraph.connected_iff]
    refine ⟨?_, ⟨⟨0, hv_pos⟩⟩⟩
    have hreach0 : ∀ n (x : Fin v), x.val < n → T.Reachable x ⟨0, hv_pos⟩ := by
      intro n
      induction n with
      | zero => intro x hx; omega
      | succ n ih =>
        intro x hx
        by_cases hx0 : x.val = 0
        · rw [show x = ⟨0, hv_pos⟩ from Fin.ext hx0]
        · have hlt := hpar_lt x hx0
          have hadj : T.Adj x (pParent w (2 * k) x) := Or.inl ⟨hx0, rfl⟩
          exact hadj.reachable.trans (ih (pParent w (2 * k) x) (by
            have : (pParent w (2 * k) x).val < x.val := hlt; omega))
    intro u z
    exact (hreach0 v u u.isLt).trans (hreach0 v z z.isLt).symm
  exact ⟨T, ⟨hconn, hacyc⟩, fun _ _ ↦ Iff.rfl, hpar_lt, hft_pos⟩

private lemma spanTree_dist_parent {k v e : ℕ} {w : Fin (2 * k + 1) → Fin v}
    (_hw : IsCanonicalClosedWalkAllowLoops k v e w) {T : SimpleGraph (Fin v)} (hT : T.IsTree)
    (hT_adj : ∀ x y : Fin v, T.Adj x y ↔
      (x.val ≠ 0 ∧ pParent w (2 * k) x = y) ∨
        (y.val ≠ 0 ∧ pParent w (2 * k) y = x))
    (hpar_lt : ∀ x : Fin v, x.val ≠ 0 → pParent w (2 * k) x < x) :
    ∀ z : Fin v, z.val ≠ 0 →
      T.dist ⟨0, Nat.zero_lt_of_lt (w 0).isLt⟩ z =
        T.dist ⟨0, Nat.zero_lt_of_lt (w 0).isLt⟩ (pParent w (2 * k) z) + 1 := by
  let r : Fin v := ⟨0, Nat.zero_lt_of_lt (w 0).isLt⟩
  have hex : ∀ n (z : Fin v), z.val < n →
      ∃ q : T.Walk r z, q.IsPath ∧ ∀ y ∈ q.support, y ≤ z := by
    intro n
    induction n with
    | zero => intro z hz; omega
    | succ n ih =>
      intro z hz
      by_cases hz0 : z.val = 0
      · refine ⟨(SimpleGraph.Walk.nil : T.Walk r r).copy rfl (Fin.ext hz0).symm, ?_, fun y hy ↦ ?_⟩
        · simp
        · have hy0 : y = r := by simpa using hy
          rw [hy0, show z = r from Fin.ext hz0]
      · have hlt : pParent w (2 * k) z < z := hpar_lt z hz0
        obtain ⟨qp, hqp, hle⟩ := ih (pParent w (2 * k) z) (by
          have : (pParent w (2 * k) z).val < z.val := hlt; omega)
        have hnot : z ∉ qp.support := fun hm ↦ (hle z hm).not_gt hlt
        have hadj : T.Adj (pParent w (2 * k) z) z := (hT_adj _ _).mpr (Or.inr ⟨hz0, rfl⟩)
        refine ⟨qp.concat hadj, hqp.concat hnot hadj, fun y hy ↦ ?_⟩
        rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact (hle y hy).trans hlt.le
        · exact le_rfl
  intro z hz0
  obtain ⟨qp, hqp, hle⟩ := hex v (pParent w (2 * k) z) (pParent w (2 * k) z).isLt
  have hlt := hpar_lt z hz0
  have hnot : z ∉ qp.support := fun hm ↦ (hle z hm).not_gt hlt
  have hadj : T.Adj (pParent w (2 * k) z) z := (hT_adj _ _).mpr (Or.inr ⟨hz0, rfl⟩)
  rw [← tree_length_eq_dist hT (hqp.concat hnot hadj), SimpleGraph.Walk.length_concat,
    tree_length_eq_dist hT hqp]

private def subtreeSet {V : Type*} (T : SimpleGraph V) (r y : V) : Set V :=
  {z | ∀ q : T.Walk r z, q.IsPath → y ∈ q.support}

private lemma mem_subtreeSet_self {V : Type*} (T : SimpleGraph V) (r y : V) :
    y ∈ subtreeSet T r y := fun q _ ↦ SimpleGraph.Walk.end_mem_support q

private lemma subtreeSet_trans {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {r c y z : V}
    (hy : y ∈ subtreeSet T r c) (hz : z ∈ subtreeSet T r y) : z ∈ subtreeSet T r c := by
  classical
  intro q hq
  have hym := hz q hq
  obtain ⟨qc, hqc⟩ := hT.connected.exists_isPath r y
  have heq : q.takeUntil y hym = qc :=
    Subtype.mk.inj ((hT.isAcyclic.subsingleton_path r y).elim
      ⟨q.takeUntil y hym, hq.takeUntil hym⟩ ⟨qc, hqc⟩)
  exact SimpleGraph.Walk.support_takeUntil_subset_support q hym (heq ▸ hy qc hqc)

private lemma dist_le_of_mem_subtreeSet {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {r y z : V}
    (hz : z ∈ subtreeSet T r y) : T.dist r y ≤ T.dist r z := by
  classical
  obtain ⟨q, hq⟩ := hT.connected.exists_isPath r z
  have hym := hz q hq
  rw [← tree_length_eq_dist hT (hq.takeUntil hym), ← tree_length_eq_dist hT hq]
  exact q.length_takeUntil_le_length hym

private lemma eq_of_mem_subtreeSet_of_dist_le {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r y z : V} (hz : z ∈ subtreeSet T r y) (hd : T.dist r z ≤ T.dist r y) : z = y := by
  classical
  obtain ⟨q, hq⟩ := hT.connected.exists_isPath r z
  have hym := hz q hq
  have h1 := tree_length_eq_dist hT (hq.takeUntil hym)
  have h2 := tree_length_eq_dist hT hq
  have h3 := q.length_takeUntil_le_length hym
  have hlen : (q.takeUntil y hym).length = q.length := by omega
  have hdrop_len : (q.dropUntil y hym).length = 0 := by
    have hsp := congrArg SimpleGraph.Walk.length (q.take_spec hym)
    rw [SimpleGraph.Walk.length_append] at hsp; omega
  generalize hd : q.dropUntil y hym = d at hdrop_len
  cases d with
  | nil => rfl
  | cons _ _ => simp at hdrop_len

private lemma notMem_support_tail_of_isPath {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) : u ∉ p.support.tail := by
  cases p with
  | nil => simp
  | cons _ rest => exact (List.nodup_cons.mp hp.support_nodup).1

private lemma eq_of_walk_length_eq_zero {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.length = 0) : u = v := by
  cases p with
  | nil => rfl
  | cons _ _ => simp at hp

private lemma mem_support_tail_of_mem_support_ne {V : Type*} {G : SimpleGraph V} {u v x : V}
    (p : G.Walk u v) (hx : x ∈ p.support) (hxu : x ≠ u) : x ∈ p.support.tail := by
  cases p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    exact False.elim (hxu hx)
  | cons _ rest => simpa using (List.mem_cons.mp hx).resolve_left hxu

private lemma disjoint_subtreeSet_of_incomparable {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r y₁ y₂ : V} (h12 : y₂ ∉ subtreeSet T r y₁) (h21 : y₁ ∉ subtreeSet T r y₂) :
    Disjoint (subtreeSet T r y₁) (subtreeSet T r y₂) := by
  classical
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  obtain ⟨q, hq⟩ := hT.connected.exists_isPath r z
  have hy₁m := hz₁ q hq
  have hy₂m := hz₂ q hq
  have hmem_order : ∀ a b : V, (ha : a ∈ q.support) → (hb : b ∈ q.support) →
      T.dist r a ≤ T.dist r b → b ∈ subtreeSet T r a := by
    intro a b ha hb hdist qb hqb
    have heq : qb = q.takeUntil b hb :=
      Subtype.mk.inj ((hT.isAcyclic.subsingleton_path r b).elim
        ⟨qb, hqb⟩ ⟨q.takeUntil b hb, hq.takeUntil hb⟩)
    rw [heq]
    by_contra ha_not
    have ha_drop : a ∈ (q.dropUntil b hb).support := by
      have hsp := congrArg SimpleGraph.Walk.support (q.take_spec hb)
      rw [SimpleGraph.Walk.support_append] at hsp
      have ha_mem : a ∈ (q.takeUntil b hb).support ++ (q.dropUntil b hb).support.tail := by
        simpa [hsp] using ha
      rcases List.mem_append.mp ha_mem with h1 | h2
      · exact False.elim (ha_not h1)
      · exact List.mem_of_mem_tail h2
    have hab_ne : a ≠ b := by
      intro hab
      subst hab
      exact ha_not (SimpleGraph.Walk.end_mem_support _)
    have hpos : 0 < ((q.dropUntil b hb).takeUntil a ha_drop).length := by
      rw [Nat.pos_iff_ne_zero]
      intro hlen0
      exact hab_ne (eq_of_walk_length_eq_zero _ hlen0).symm
    let q_alt := (q.takeUntil b hb).append ((q.dropUntil b hb).takeUntil a ha_drop)
    have hq_alt_path : q_alt.IsPath := SimpleGraph.Walk.IsPath.mk' (by
      rw [SimpleGraph.Walk.support_append, List.nodup_append]
      refine ⟨(hq.takeUntil hb).support_nodup,
        ((hq.dropUntil hb).takeUntil ha_drop).support_nodup.tail, fun x hx1 y hy2 hxy ↦ ?_⟩
      subst hxy
      have h_in_drop := SimpleGraph.Walk.support_takeUntil_subset_support _ ha_drop
        (List.mem_of_mem_tail hy2)
      have hnodup : q.support.Nodup := hq.support_nodup
      rw [← q.take_spec hb, SimpleGraph.Walk.support_append] at hnodup
      have h_not_b : x ≠ b := fun hxb ↦
        notMem_support_tail_of_isPath ((hq.dropUntil hb).takeUntil ha_drop) (hxb ▸ hy2)
      exact List.disjoint_of_nodup_append hnodup hx1
        (mem_support_tail_of_mem_support_ne _ h_in_drop h_not_b))
    have hq_alt_eq : q_alt = q.takeUntil a ha :=
      Subtype.mk.inj ((hT.isAcyclic.subsingleton_path r a).elim
        ⟨q_alt, hq_alt_path⟩ ⟨q.takeUntil a ha, hq.takeUntil ha⟩)
    have hlen_alt := congrArg SimpleGraph.Walk.length hq_alt_eq
    rw [SimpleGraph.Walk.length_append, tree_length_eq_dist hT (hq.takeUntil hb),
      tree_length_eq_dist hT (hq.takeUntil ha)] at hlen_alt
    omega
  rcases le_total (T.dist r y₁) (T.dist r y₂) with h12' | h21'
  · exact h12 (hmem_order y₁ y₂ hy₁m hy₂m h12')
  · exact h21 (hmem_order y₂ y₁ hy₂m hy₁m h21')

private lemma pFirstTime_le_of_mem_subtreeSet {k v e : ℕ} {w : Fin (2 * k + 1) → Fin v}
    (hw : IsCanonicalClosedWalkAllowLoops k v e w) {T : SimpleGraph (Fin v)} (hT : T.IsTree)
    (hT_adj : ∀ x y : Fin v, T.Adj x y ↔
      (x.val ≠ 0 ∧ pParent w (2 * k) x = y) ∨
        (y.val ≠ 0 ∧ pParent w (2 * k) y = x))
    (hft_pos : ∀ x : Fin v, x.val ≠ 0 → 0 < (pFirstTime w (2 * k) x).val)
    {y z : Fin v} (hz : z ∈ subtreeSet T ⟨0, Nat.zero_lt_of_lt (w 0).isLt⟩ y)
    {s : Fin (2 * k + 1)} (hws : w s = z) :
    (pFirstTime w (2 * k) y).val ≤ s.val := by
  let r : Fin v := ⟨0, Nat.zero_lt_of_lt (w 0).isLt⟩
  have hpath_ft : ∀ (n : ℕ) (z' : Fin v) (q : T.Walk r z'),
      q.length = n → q.IsPath → ∀ x ∈ q.support,
        (pFirstTime w (2 * k) x).val ≤ (pFirstTime w (2 * k) z').val := by
    intro n
    induction n with
    | zero =>
      intro z' q hlen _ x hx
      cases q with
      | nil =>
        have hxr : x = r := by simpa using hx
        subst hxr; exact le_rfl
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro z' q hlen hq x hx
      have hnil : ¬ q.Nil := fun h ↦ by
        have := SimpleGraph.Walk.length_eq_zero_iff.mpr h; omega
      have hz0 : z'.val ≠ 0 := by
        intro hz0
        have hzr : z' = r := Fin.ext hz0
        subst hzr
        cases q with
        | nil => exact hnil SimpleGraph.Walk.Nil.nil
        | cons hadj rest =>
          exact (List.nodup_cons.mp hq.support_nodup).1 (SimpleGraph.Walk.end_mem_support rest)
      let p := q.penultimate
      have htc : SimpleGraph.treeChild T r p z' :=
        tree_treeChild_penultimate hT (fun hzr ↦ hz0 (congrArg Fin.val hzr)) hq
      have hpar_z : pParent w (2 * k) z' = p := by
        have hpar_adj : T.Adj (pParent w (2 * k) z') z' := (hT_adj _ _).mpr (Or.inr ⟨hz0, rfl⟩)
        have hpar_dist := spanTree_dist_parent hw hT hT_adj
          (fun a ha0 ↦ by
            have hp_pos := hft_pos a ha0
            have hmem_a : a ∈ pVisited w (2 * k) := by
              obtain ⟨s', hs'⟩ := hw.2.2.1 a
              exact Finset.mem_image.mpr ⟨s', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Nat.lt_succ_iff.mp s'.isLt⟩, hs'⟩
            obtain ⟨_, hwa⟩ := pFirstTime_spec hmem_a
            have hpeq : pParent w (2 * k) a =
                w ⟨(pFirstTime w (2 * k) a).val - 1, by omega⟩ := by simp [pParent, hp_pos]
            rw [hpeq]; by_contra hge; push Not at hge
            rcases hge.eq_or_lt with heq | hgt
            · have hle := pFirstTime_le_of_eq (w := w) (t := 2 * k)
                (s := ⟨(pFirstTime w (2 * k) a).val - 1, by omega⟩) (by omega)
              rw [← heq] at hle
              change (pFirstTime w (2 * k) a).val ≤ (pFirstTime w (2 * k) a).val - 1 at hle; omega
            · obtain ⟨s', hs'_lt, hws'⟩ := hw.2.2.2.1
                ⟨(pFirstTime w (2 * k) a).val - 1, by omega⟩ a hgt
              have hle := pFirstTime_le_of_eq (w := w) (t := 2 * k) (s := s')
                (Nat.lt_succ_iff.mp s'.isLt)
              rw [hws'] at hle
              have : s'.val < (pFirstTime w (2 * k) a).val - 1 := hs'_lt
              have : (pFirstTime w (2 * k) a).val ≤ s'.val := hle; omega) z' hz0
        exact tree_treeChild_unique_parent hT ⟨hpar_adj, hpar_dist⟩ htc
      have hp_pos := hft_pos z' hz0
      have hp_eq : p = w ⟨(pFirstTime w (2 * k) z').val - 1, by omega⟩ := by
        rw [← hpar_z]; simp [pParent, hp_pos]
      have hft_p_le : (pFirstTime w (2 * k) p).val ≤ (pFirstTime w (2 * k) z').val := by
        have hle := pFirstTime_le_of_eq (w := w) (t := 2 * k)
          (s := ⟨(pFirstTime w (2 * k) z').val - 1, by omega⟩) (by omega)
        rw [← hp_eq] at hle
        change (pFirstTime w (2 * k) p).val ≤ (pFirstTime w (2 * k) z').val - 1 at hle; omega
      have hadj := q.adj_penultimate hnil
      have hq_eq : q.dropLast.concat hadj = q := q.concat_dropLast hadj
      have hdrop_path : q.dropLast.IsPath :=
        SimpleGraph.Walk.IsPath.mk' (by
          rw [SimpleGraph.Walk.support_dropLast hnil]
          exact hq.support_nodup.sublist (List.dropLast_sublist _))
      have hdrop_len : q.dropLast.length = n := by
        have := congrArg SimpleGraph.Walk.length hq_eq
        rw [SimpleGraph.Walk.length_concat] at this; omega
      rw [← hq_eq, SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx' | rfl
      · exact (ih p q.dropLast hdrop_len hdrop_path x hx').trans hft_p_le
      · exact le_rfl
  obtain ⟨q, hq⟩ := hT.connected.exists_isPath r z
  have h1 := hpath_ft q.length z q rfl hq y (hz q hq)
  have h2 := pFirstTime_le_of_eq (w := w) (t := 2 * k) (s := s) (Nat.lt_succ_iff.mp s.isLt)
  rw [hws] at h2
  exact h1.trans h2

private lemma hedge_subtreeSet {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {r u c a b : V}
    (htc : SimpleGraph.treeChild T r u c) (hadj : T.Adj a b)
    (ha : a ∈ subtreeSet T r c) (hb : b ∉ subtreeSet T r c) : s(a, b) = s(u, c) := by
  classical
  obtain ⟨qa, hqa⟩ := hT.connected.exists_isPath r a
  have hb_mem : b ∈ qa.support := by
    by_contra hb_not
    exact hb (fun q hq ↦ by
      have heq : q = qa.concat hadj := Subtype.mk.inj ((hT.isAcyclic.subsingleton_path r b).elim
        ⟨q, hq⟩ ⟨qa.concat hadj, hqa.concat hb_not hadj⟩)
      rw [heq, SimpleGraph.Walk.support_concat]
      exact List.mem_append_left _ (ha qa hqa))
  have hnil : ¬ qa.Nil := by
    cases qa with
    | nil => exact False.elim (hadj.ne (by simpa [eq_comm] using hb_mem))
    | cons _ _ => simp
  have hb_pen : b = qa.penultimate := hT.isAcyclic.eq_penultimate_of_adj_end hqa hadj hb_mem
  have hca : c = a := by
    have hca_mem := ha qa hqa
    have h' := qa.adj_penultimate hnil
    have hqa_eq : qa.dropLast.concat h' = qa := qa.concat_dropLast h'
    have hq'p : qa.dropLast.IsPath :=
      SimpleGraph.Walk.IsPath.mk' (by
        rw [SimpleGraph.Walk.support_dropLast hnil]
        exact hqa.support_nodup.sublist (List.dropLast_sublist _))
    have hc_not_q' : c ∉ qa.dropLast.support := fun hcq' ↦ hb (fun q hq ↦ by
      have heq : q = qa.dropLast.copy rfl hb_pen.symm := Subtype.mk.inj
        ((hT.isAcyclic.subsingleton_path r b).elim
          ⟨q, hq⟩ ⟨qa.dropLast.copy rfl hb_pen.symm, by simpa using hq'p⟩)
      rw [heq]; simpa using hcq')
    rw [← hqa_eq, SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hca_mem
    exact hca_mem.resolve_left hc_not_q'
  subst hca
  have htc' : SimpleGraph.treeChild T r b c := by
    rw [hb_pen]
    exact tree_treeChild_penultimate hT (fun hcr ↦ hb (by
      have hlen0 : T.dist r c = 0 := by rw [hcr]; simp
      have hdist := htc.2; omega)) hqa
  have hbu : b = u := tree_treeChild_unique_parent hT htc' htc
  rw [hbu, Sym2.eq_swap]

private lemma exists_firstExitStep {k v e : ℕ} {w : Fin (2 * k + 1) → Fin v}
    (hw : IsCanonicalClosedWalkAllowLoops k v e w) {T : SimpleGraph (Fin v)} (hT : T.IsTree)
    (hT_adj : ∀ x y : Fin v, T.Adj x y ↔
      (x.val ≠ 0 ∧ pParent w (2 * k) x = y) ∨
        (y.val ≠ 0 ∧ pParent w (2 * k) y = x))
    (hpar_lt : ∀ x : Fin v, x.val ≠ 0 → pParent w (2 * k) x < x)
    (hft_pos : ∀ x : Fin v, x.val ≠ 0 → 0 < (pFirstTime w (2 * k) x).val)
    {t : Fin (2 * k)} {c : Fin v}
    (hc : c ∈ pOneVisitChildren w t.val (w t.castSucc)) :
    ∃ s₁ : Fin (2 * k),
      (pFirstTime w (2 * k) c).val ≤ s₁.val ∧
      s₁.val < t.val ∧
      w s₁.castSucc ∈ subtreeSet T ⟨0, Nat.zero_lt_of_lt (w 0).isLt⟩ c ∧
      w s₁.succ ∉ subtreeSet T ⟨0, Nat.zero_lt_of_lt (w 0).isLt⟩ c ∧
      (∀ j : Fin (2 * k + 1), (pFirstTime w (2 * k) c).val ≤ j.val → j.val ≤ s₁.val →
        w j ∈ subtreeSet T ⟨0, Nat.zero_lt_of_lt (w 0).isLt⟩ c) ∧
      s(w s₁.castSucc, w s₁.succ) ∉ T.edgeSet := by
  classical
  let r : Fin v := ⟨0, Nat.zero_lt_of_lt (w 0).isLt⟩
  let u := w t.castSucc
  have hc_filt := Finset.mem_filter.mp hc
  have hc_vis : c ∈ pVisited w t.val := hc_filt.1
  obtain ⟨hc0, hc_par, hc_cnt⟩ := hc_filt.2
  have hle_t : t.val ≤ 2 * k := by omega
  have hft_c := pFirstTime_eq_of_mem hle_t hc_vis
  have hft_c_pos : 0 < (pFirstTime w t.val c).val := by rw [hft_c]; exact hft_pos c hc0
  obtain ⟨hft_le_t, hw_ft_c⟩ := pFirstTime_spec hc_vis
  have hc_par_full : pParent w (2 * k) c = u :=
    (pParent_eq_of_mem hle_t hc_vis).symm.trans hc_par
  have hadj_uc : T.Adj u c := (hT_adj u c).mpr (Or.inr ⟨hc0, hc_par_full⟩)
  have hdist_uc : T.dist r c = T.dist r u + 1 := by
    simpa [hc_par_full] using spanTree_dist_parent hw hT hT_adj hpar_lt c hc0
  have hu_not_Sc : u ∉ subtreeSet T r c := fun hu ↦ by
    have := dist_le_of_mem_subtreeSet hT hu; omega
  have hft_lt_t : (pFirstTime w t.val c).val < t.val := by
    rcases hft_le_t.eq_or_lt with heq | hlt
    · have hfeq : pFirstTime w t.val c = t.castSucc := Fin.ext heq
      rw [hfeq] at hw_ft_c
      exact False.elim (hu_not_Sc (hw_ft_c ▸ mem_subtreeSet_self T r c))
    · exact hlt
  let exitSteps : Finset (Fin (2 * k)) := Finset.univ.filter fun s : Fin (2 * k) ↦
    (pFirstTime w (2 * k) c).val ≤ s.val ∧ s.val < t.val ∧ w s.succ ∉ subtreeSet T r c
  have hex_ne : exitSteps.Nonempty := by
    let slast : Fin (2 * k) := ⟨t.val - 1, by omega⟩
    refine ⟨slast, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩⟩
    · simp only [slast]; omega
    · simp only [slast]; omega
    · have hsucc : slast.succ = t.castSucc := Fin.ext (by simp [slast]; omega)
      rw [hsucc]; exact hu_not_Sc
  let s₁ := exitSteps.min' hex_ne
  have hs₁_mem := (Finset.mem_filter.mp (Finset.min'_mem exitSteps hex_ne)).2
  have hstay : ∀ j : Fin (2 * k + 1), (pFirstTime w (2 * k) c).val ≤ j.val → j.val ≤ s₁.val →
      w j ∈ subtreeSet T r c := by
    intro j hj1 hj2
    rcases hj1.eq_or_lt with heq | hgt
    · have hj_ft : j = pFirstTime w (2 * k) c := Fin.ext heq.symm
      rw [hj_ft, ← hft_c, hw_ft_c]
      exact mem_subtreeSet_self T r c
    · let s' : Fin (2 * k) := ⟨j.val - 1, by omega⟩
      by_contra hnot
      have hs'_mem : s' ∈ exitSteps := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
        · simp only [s']; omega
        · simp only [s']; omega
        · have hs'_succ : s'.succ = j := Fin.ext (by simp [s']; omega)
          rw [hs'_succ]; exact hnot
      have hle_min := Finset.min'_le exitSteps s' hs'_mem
      change s₁.val ≤ s'.val at hle_min
      simp only [s'] at hle_min; omega
  have hs₁_in : w s₁.castSucc ∈ subtreeSet T r c :=
    hstay s₁.castSucc hs₁_mem.1 le_rfl
  let s₀ : Fin (2 * k) := ⟨(pFirstTime w t.val c).val - 1, by omega⟩
  have hs₀_lt : s₀.val < t.val := by simp only [s₀]; omega
  have hs₀_edge : s(w s₀.castSucc, w s₀.succ) = s(u, c) := by
    have h1 : w s₀.castSucc = u := by
      change w s₀.castSucc = w t.castSucc
      have hpar_eq : pParent w t.val c =
          w ⟨(pFirstTime w t.val c).val - 1, by omega⟩ := by simp [pParent, hft_c_pos]
      rw [← hc_par, hpar_eq]; rfl
    have h2 : w s₀.succ = c := by rw [← hw_ft_c]; congr 1; exact Fin.ext (by simp [s₀]; omega)
    rw [h1, h2]
  have hs₁_nonTree : s(w s₁.castSucc, w s₁.succ) ∉ T.edgeSet := by
    intro hmem
    have heq : s(w s₁.castSucc, w s₁.succ) = s(u, c) :=
      hedge_subtreeSet hT ⟨hadj_uc, hdist_uc⟩ hmem hs₁_in hs₁_mem.2.2
    have hs_ne : s₀ ≠ s₁ := fun heq_s ↦ by
      have := congrArg Fin.val heq_s; simp only [s₀] at this; omega
    have hcard_ge : 2 ≤ pEdgeCount w t.val s(u, c) := by
      have hsub : {s₀, s₁} ⊆ Finset.univ.filter
          (fun s : Fin (2 * k) ↦ s.val < t.val ∧ s(w s.castSucc, w s.succ) = s(u, c)) := by
        intro s hs; rw [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₀_lt, hs₀_edge⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₁_mem.2.1, heq⟩
      have h2 := Finset.card_le_card hsub; rw [Finset.card_pair hs_ne] at h2; exact h2
    dsimp only [u] at hcard_ge; omega
  exact ⟨s₁, hs₁_mem.1, hs₁_mem.2.1, hs₁_in, hs₁_mem.2.2, hstay, hs₁_nonTree⟩

/-- **Sharpened Füredi–Komlós canonical walk counting bound** (allowing possible self-loops):
for `k ≥ 1`, `1 ≤ v ≤ k + 1`, `e ≤ k`, the number of canonical closed walks of length `2 * k` on
`v` vertices with `e` distinct `Sym2` pairs is at most
`4 ^ (2 * k) * (k + 1) ^ (4 * (e + 1 - v) + (2 * k - 2 * e))`. -/
theorem card_canonicalClosedWalkAllowLoops_sharp_le {k v e : ℕ} (hk : 1 ≤ k) (hv1 : 1 ≤ v)
    (hvk : v ≤ k + 1) (_hek : e ≤ k) :
    Nat.card {w : Fin (2 * k + 1) → Fin v // IsCanonicalClosedWalkAllowLoops k v e w} ≤
      4 ^ (2 * k) * (k + 1) ^ (4 * (e + 1 - v) + (2 * k - 2 * e)) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let B : ℕ := 4 * (e + 1 - v) + (2 * k - 2 * e)
  let Wset := Finset.univ.filter fun w : Fin (2 * k + 1) → Fin v ↦
    IsCanonicalClosedWalkAllowLoops k v e w
  let stepTag (w : Fin (2 * k + 1) → Fin v) (t : Fin (2 * k)) : StepTag :=
    let u := w t.castSucc
    let y := w t.succ
    if y ∉ pVisited w t.val then StepTag.F
    else if u.val ≠ 0 ∧ pParent w t.val u = y then StepTag.P
    else if y ∈ pOneVisitChildren w t.val u ∧ (pOneVisitChildren w t.val u).card = 1 then
      StepTag.D_unique
    else StepTag.Choice
  have hchoice_le : ∀ w ∈ Wset, #(Finset.univ.filter fun t : Fin (2 * k) ↦
      stepTag w t = StepTag.Choice) ≤ B := by
    intro w hw_mem
    have hw : IsCanonicalClosedWalkAllowLoops k v e w := (Finset.mem_filter.mp hw_mem).2
    let r : Fin v := ⟨0, hv1⟩
    obtain ⟨T, hT, hT_adj, hpar_lt, hft_pos⟩ := spanTree_isTree hw
    have hT_sub : T.edgeFinset ⊆ walkEdges w := by
      intro a ha
      rw [SimpleGraph.mem_edgeFinset] at ha
      induction a using Sym2.ind with | _ x y =>
      rw [SimpleGraph.mem_edgeSet, hT_adj] at ha
      have hft_step : ∀ z : Fin v, z.val ≠ 0 →
          s(pParent w (2 * k) z, z) ∈ walkEdges w := fun z hz0 ↦ by
        have hmem_z : z ∈ pVisited w (2 * k) := by
          obtain ⟨s, hs⟩ := hw.2.2.1 z
          exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Nat.lt_succ_iff.mp s.isLt⟩, hs⟩
        have hpos := hft_pos z hz0
        obtain ⟨_, hweq⟩ := pFirstTime_spec hmem_z
        let s₀ : Fin (2 * k) := ⟨(pFirstTime w (2 * k) z).val - 1, by omega⟩
        refine (mem_walkEdges_iff w).mpr ⟨s₀, ?_⟩
        have h1 : w s₀.castSucc = pParent w (2 * k) z := by
          dsimp only [pParent]; simp only [hpos, ↓reduceIte]; rfl
        have h2 : w s₀.succ = z := by rw [← hweq]; congr 1; ext; simp [s₀]; omega
        rw [h1, h2]
      rcases ha with ⟨hx0, rfl⟩ | ⟨hy0, rfl⟩
      · rw [Sym2.eq_swap]; exact hft_step x hx0
      · exact hft_step y hy0
    let N := walkEdges w \ T.edgeFinset
    have hN_card : N.card = e + 1 - v := by
      have hT_card := hT.card_edgeFinset
      rw [Fintype.card_fin] at hT_card
      rw [Finset.card_sdiff_of_subset hT_sub, hw.2.2.2.2.1]; omega
    let C := Finset.univ.filter fun t : Fin (2 * k) ↦ stepTag w t = StepTag.Choice
    let C_ex := C.filter fun t ↦ 2 ≤ pEdgeCount w t.val s(w t.castSucc, w t.succ)
    let C_nt := C.filter fun t ↦
      s(w t.castSucc, w t.succ) ∉ T.edgeSet ∧ pEdgeCount w t.val s(w t.castSucc, w t.succ) < 2
    let C_br := C.filter fun t ↦
      s(w t.castSucc, w t.succ) ∈ T.edgeSet ∧ pEdgeCount w t.val s(w t.castSucc, w t.succ) < 2
    have hC_sub : C ⊆ C_ex ∪ (C_nt ∪ C_br) := fun t ht ↦ by
      simp only [C_ex, C_nt, C_br, Finset.mem_union, Finset.mem_filter]
      by_cases h2 : 2 ≤ pEdgeCount w t.val s(w t.castSucc, w t.succ)
      · exact Or.inl ⟨ht, h2⟩
      · by_cases hT_mem : s(w t.castSucc, w t.succ) ∈ T.edgeSet
        · exact Or.inr (Or.inr ⟨ht, hT_mem, by omega⟩)
        · exact Or.inr (Or.inl ⟨ht, hT_mem, by omega⟩)
    have h_cnt_inj : ∀ (a : Sym2 (Fin v)) {t₁ t₂ : Fin (2 * k)},
        s(w t₁.castSucc, w t₁.succ) = a → s(w t₂.castSucc, w t₂.succ) = a →
        t₁ < t₂ → pEdgeCount w t₁.val a < pEdgeCount w t₂.val a := by
      intro a t₁ t₂ h₁ h₂ hlt
      have hsub : Finset.univ.filter (fun s : Fin (2 * k) ↦ s.val < t₁.val ∧
          s(w s.castSucc, w s.succ) = a) ⊆
          Finset.univ.filter (fun s : Fin (2 * k) ↦ s.val < t₂.val ∧
            s(w s.castSucc, w s.succ) = a) := fun s hs ↦ by
        rw [Finset.mem_filter] at hs ⊢; exact ⟨Finset.mem_univ _, hs.2.1.trans hlt, hs.2.2⟩
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ by
        have ht₁_in : t₁ ∈ Finset.univ.filter (fun s : Fin (2 * k) ↦ s.val < t₁.val ∧
            s(w s.castSucc, w s.succ) = a) := by
          rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, h₁⟩
        exact lt_irrefl t₁.val (Finset.mem_filter.mp ht₁_in).2.1⟩)
    have hC_ex_le : C_ex.card ≤ 2 * k - 2 * e := by
      have hpart_ex : C_ex ⊆ (walkEdges w).biUnion fun a ↦ Finset.univ.filter fun t : Fin (2 * k) ↦
          s(w t.castSucc, w t.succ) = a ∧ 2 ≤ pEdgeCount w t.val a := fun t ht ↦
        Finset.mem_biUnion.mpr ⟨s(w t.castSucc, w t.succ), (mem_walkEdges_iff w).mpr ⟨t, rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp ht).2⟩⟩
      have hcard_a : ∀ a ∈ walkEdges w,
          #(Finset.univ.filter fun t : Fin (2 * k) ↦
            s(w t.castSucc, w t.succ) = a ∧ 2 ≤ pEdgeCount w t.val a) ≤
            walkEdgeMult w a - 2 := by
        intro a ha
        let f : Fin (2 * k) → ℕ := fun t ↦ pEdgeCount w t.val a - 2
        refine (Finset.card_le_card_of_injOn f
          (t := Finset.range (walkEdgeMult w a - 2)) ?_ ?_).trans (by simp)
        · exact fun t ht ↦ by
            have ht' := (Finset.mem_filter.mp ht).2
            rw [Finset.mem_coe, Finset.mem_range]
            have hlt_mult : pEdgeCount w t.val a < walkEdgeMult w a := by
              rw [walkEdgeMult_def, pEdgeCount]
              have hsub : Finset.univ.filter (fun s : Fin (2 * k) ↦ s.val < t.val ∧
                  s(w s.castSucc, w s.succ) = a) ⊆
                  Finset.univ.filter (fun s : Fin (2 * k) ↦ s(w s.castSucc, w s.succ) = a) :=
                fun s hs ↦ by rw [Finset.mem_filter] at hs ⊢; exact ⟨Finset.mem_univ _, hs.2.2⟩
              refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ by
                have ht_in : t ∈ Finset.univ.filter (fun s : Fin (2 * k) ↦ s.val < t.val ∧
                    s(w s.castSucc, w s.succ) = a) := by
                  rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'.1⟩
                exact lt_irrefl t.val (Finset.mem_filter.mp ht_in).2.1⟩)
            change pEdgeCount w t.val a - 2 < walkEdgeMult w a - 2; omega
        · intro t₁ ht₁ t₂ ht₂ hfeq
          have ht₁' := (Finset.mem_filter.mp ht₁).2; have ht₂' := (Finset.mem_filter.mp ht₂).2
          rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
          · have := h_cnt_inj a ht₁'.1 ht₂'.1 hlt; dsimp only [f] at hfeq; omega
          · rfl
          · have := h_cnt_inj a ht₂'.1 ht₁'.1 hgt; dsimp only [f] at hfeq; omega
      calc C_ex.card
          ≤ #((walkEdges w).biUnion fun a ↦ Finset.univ.filter fun t : Fin (2 * k) ↦
              s(w t.castSucc, w t.succ) = a ∧ 2 ≤ pEdgeCount w t.val a) :=
            Finset.card_le_card hpart_ex
        _ ≤ ∑ a ∈ walkEdges w, #(Finset.univ.filter fun t : Fin (2 * k) ↦
              s(w t.castSucc, w t.succ) = a ∧ 2 ≤ pEdgeCount w t.val a) :=
            Finset.card_biUnion_le
        _ ≤ ∑ a ∈ walkEdges w, (walkEdgeMult w a - 2) := Finset.sum_le_sum hcard_a
        _ = 2 * k - 2 * e := by
            have hsum_mult : ∑ a ∈ walkEdges w, walkEdgeMult w a = 2 * k := by
              simp_rw [walkEdgeMult_def, Finset.card_filter]; rw [Finset.sum_comm]
              trans ∑ _ : Fin (2 * k), 1
              · refine Finset.sum_congr rfl fun t _ ↦ ?_
                have hmem_t : s(w t.castSucc, w t.succ) ∈ walkEdges w :=
                  (mem_walkEdges_iff w).mpr ⟨t, rfl⟩
                rw [Finset.sum_ite_eq _ (s(w t.castSucc, w t.succ)) (fun _ ↦ (1 : ℕ))]
                simp [hmem_t]
              · simp
            have hsum_sub : ∑ a ∈ walkEdges w, (walkEdgeMult w a - 2) + 2 * e =
                ∑ a ∈ walkEdges w, walkEdgeMult w a := by
              have he2 : 2 * e = ∑ _ ∈ walkEdges w, 2 := by
                rw [Finset.sum_const, hw.2.2.2.2.1, smul_eq_mul, mul_comm]
              rw [he2, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun a ha ↦ ?_
              have := hw.2.2.2.2.2 a ha; omega
            omega
    have hC_nt_le : C_nt.card ≤ 2 * (e + 1 - v) := by
      let f : Fin (2 * k) → Sym2 (Fin v) × Fin 2 := fun t ↦
        (s(w t.castSucc, w t.succ),
          ⟨min (pEdgeCount w t.val s(w t.castSucc, w t.succ)) 1, by omega⟩)
      have hinj : Set.InjOn f (C_nt : Set (Fin (2 * k))) := by
        intro t₁ ht₁ t₂ ht₂ hfeq
        have ht₁' := (Finset.mem_filter.mp ht₁).2; have ht₂' := (Finset.mem_filter.mp ht₂).2
        have hedge : s(w t₁.castSucc, w t₁.succ) = s(w t₂.castSucc, w t₂.succ) :=
          congrArg Prod.fst hfeq
        have hcnt_eq : pEdgeCount w t₁.val s(w t₁.castSucc, w t₁.succ) =
            pEdgeCount w t₂.val s(w t₁.castSucc, w t₁.succ) := by
          have hv := congrArg (fun p : Sym2 (Fin v) × Fin 2 ↦ p.2.val) hfeq
          dsimp only [f] at hv; rw [← hedge] at hv
          have hlt1 := ht₁'.2; have hlt2 := ht₂'.2; rw [← hedge] at hlt2; omega
        rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
        · exact False.elim ((h_cnt_inj _ rfl hedge.symm hlt).ne hcnt_eq)
        · rfl
        · exact False.elim ((h_cnt_inj _ hedge.symm rfl hgt).ne hcnt_eq.symm)
      have hmaps : Set.MapsTo f (C_nt : Set (Fin (2 * k)))
          ((N ×ˢ (Finset.univ : Finset (Fin 2)) : Finset _) : Set _) := by
        intro t ht
        have ht' := (Finset.mem_filter.mp ht).2
        rw [Finset.mem_coe, Finset.mem_product]
        refine ⟨Finset.mem_sdiff.mpr ⟨(mem_walkEdges_iff w).mpr ⟨t, rfl⟩, ?_⟩,
          Finset.mem_univ _⟩
        change s(w t.castSucc, w t.succ) ∉ T.edgeFinset
        simpa [SimpleGraph.mem_edgeFinset] using ht'.1
      calc C_nt.card
          ≤ #(N ×ˢ (Finset.univ : Finset (Fin 2))) := Finset.card_le_card_of_injOn f hmaps hinj
        _ = 2 * N.card := by simp [Finset.card_product, mul_comm]
        _ = 2 * (e + 1 - v) := by rw [hN_card]
    have hC_br_le : C_br.card ≤ 2 * (e + 1 - v) := by
      have hbr_ovc : ∀ t ∈ C_br,
          w t.succ ∈ pOneVisitChildren w t.val (w t.castSucc) ∧
          2 ≤ (pOneVisitChildren w t.val (w t.castSucc)).card ∧
          (w t.succ).val ≠ 0 ∧
          pParent w (2 * k) (w t.succ) = w t.castSucc ∧
          pEdgeCount w t.val s(w t.castSucc, w t.succ) = 1 := by
        intro t ht
        have ht_filt := Finset.mem_filter.mp ht
        have ht_choice := (Finset.mem_filter.mp ht_filt.1).2
        obtain ⟨ht_T, ht_lt2⟩ := ht_filt.2
        have hy_vis : w t.succ ∈ pVisited w t.val := by
          by_contra hnot
          have : stepTag w t = StepTag.F := by simp [stepTag, hnot]
          rw [this] at ht_choice; cases ht_choice
        have hnot_P :
            ¬ ((w t.castSucc).val ≠ 0 ∧ pParent w t.val (w t.castSucc) = w t.succ) := by
          intro hP
          have : stepTag w t = StepTag.P := by simp [stepTag, hy_vis, hP]
          rw [this] at ht_choice; cases ht_choice
        have hle_t : t.val ≤ 2 * k := by omega
        have hu_vis : w t.castSucc ∈ pVisited w t.val :=
          Finset.mem_image.mpr ⟨t.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, rfl⟩
        have hadj_uy : T.Adj (w t.castSucc) (w t.succ) := ht_T
        rw [hT_adj] at hadj_uy
        have hy_par : (w t.succ).val ≠ 0 ∧ pParent w (2 * k) (w t.succ) = w t.castSucc := by
          rcases hadj_uy with ⟨hu0, hpu⟩ | hy
          · exact False.elim (hnot_P ⟨hu0, (pParent_eq_of_mem hle_t hu_vis).trans hpu⟩)
          · exact hy
        have hy_par_t : pParent w t.val (w t.succ) = w t.castSucc :=
          (pParent_eq_of_mem hle_t hy_vis).trans hy_par.2
        have hft_y := pFirstTime_eq_of_mem hle_t hy_vis
        have hft_y_pos : 0 < (pFirstTime w t.val (w t.succ)).val := by
          rw [hft_y]; exact hft_pos _ hy_par.1
        obtain ⟨_, hweq_y⟩ := pFirstTime_spec hy_vis
        let s₀ : Fin (2 * k) := ⟨(pFirstTime w t.val (w t.succ)).val - 1, by omega⟩
        have hs₀_lt : s₀.val < t.val := by simp only [s₀]; omega
        have hs₀_edge : s(w s₀.castSucc, w s₀.succ) = s(w t.castSucc, w t.succ) := by
          have h1 : w s₀.castSucc = w t.castSucc := by
            have hp : pParent w t.val (w t.succ) =
                w ⟨(pFirstTime w t.val (w t.succ)).val - 1, by omega⟩ := by
              simp [pParent, hft_y_pos]
            rw [← hy_par_t, hp]; rfl
          have h2 : w s₀.succ = w t.succ := by rw [← hweq_y]; congr 1; ext; simp [s₀]; omega
          rw [h1, h2]
        have hcnt_ge1 : 1 ≤ pEdgeCount w t.val s(w t.castSucc, w t.succ) :=
          Finset.card_pos.mpr ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₀_lt, hs₀_edge⟩⟩
        have hcnt_eq1 : pEdgeCount w t.val s(w t.castSucc, w t.succ) = 1 := by omega
        have hy_ovc : w t.succ ∈ pOneVisitChildren w t.val (w t.castSucc) :=
          Finset.mem_filter.mpr ⟨hy_vis, hy_par.1, hy_par_t, hcnt_eq1⟩
        have hovc_ne1 : (pOneVisitChildren w t.val (w t.castSucc)).card ≠ 1 := by
          intro heq1
          have : stepTag w t = StepTag.D_unique := by
            simp [stepTag, hy_vis, hnot_P, hy_ovc, heq1]
          rw [this] at ht_choice; cases ht_choice
        have hovc_ge2 : 2 ≤ (pOneVisitChildren w t.val (w t.castSucc)).card := by
          have := Finset.card_pos.mpr ⟨w t.succ, hy_ovc⟩; omega
        exact ⟨hy_ovc, hovc_ge2, hy_par.1, hy_par.2, hcnt_eq1⟩
      let T_exit : Finset (Fin v) := Finset.univ.filter fun c : Fin v ↦
        ∃ t ∈ C_br, c ∈ pOneVisitChildren w t.val (w t.castSucc)
      have hT_exit_treeChild : ∀ c ∈ T_exit,
          c.val ≠ 0 ∧ SimpleGraph.treeChild T r (pParent w (2 * k) c) c := by
        intro c hc
        obtain ⟨t, _, hcovc⟩ := (Finset.mem_filter.mp hc).2
        have hc_filt := (Finset.mem_filter.mp hcovc).2
        have hadj : T.Adj (pParent w (2 * k) c) c := (hT_adj _ _).mpr (Or.inr ⟨hc_filt.1, rfl⟩)
        have hdist := spanTree_dist_parent hw hT hT_adj hpar_lt c hc_filt.1
        exact ⟨hc_filt.1, hadj, hdist⟩
      let L_exit : Finset (Fin v) := T_exit.filter fun y ↦
        ∀ z ∈ T_exit, z ∈ subtreeSet T r y → z = y
      have hL_exit_cover : ∀ c ∈ T_exit, ∃ y ∈ L_exit, y ∈ subtreeSet T r c := by
        intro c hc
        let desc := T_exit.filter fun z ↦ z ∈ subtreeSet T r c
        have hdesc_ne : desc.Nonempty := ⟨c, Finset.mem_filter.mpr ⟨hc, mem_subtreeSet_self T r c⟩⟩
        obtain ⟨y, hy_desc, hy_max⟩ := Finset.exists_max_image desc (fun z ↦ T.dist r z) hdesc_ne
        have hy_T : y ∈ T_exit := (Finset.mem_filter.mp hy_desc).1
        have hy_Sc : y ∈ subtreeSet T r c := (Finset.mem_filter.mp hy_desc).2
        refine ⟨y, Finset.mem_filter.mpr ⟨hy_T, fun z hzT hzSy ↦ ?_⟩, hy_Sc⟩
        have hz_Sc : z ∈ subtreeSet T r c := subtreeSet_trans hT hy_Sc hzSy
        have hz_desc : z ∈ desc := Finset.mem_filter.mpr ⟨hzT, hz_Sc⟩
        exact eq_of_mem_subtreeSet_of_dist_le hT hzSy (hy_max z hz_desc)
      have hL_exit_le : L_exit.card ≤ e + 1 - v := by
        have hex_wit : ∀ y ∈ L_exit, ∃ s₁ : Fin (2 * k),
            (pFirstTime w (2 * k) y).val ≤ s₁.val ∧
            w s₁.castSucc ∈ subtreeSet T r y ∧
            w s₁.succ ∉ subtreeSet T r y ∧
            (∀ j : Fin (2 * k + 1), (pFirstTime w (2 * k) y).val ≤ j.val → j.val ≤ s₁.val →
              w j ∈ subtreeSet T r y) ∧
            s(w s₁.castSucc, w s₁.succ) ∈ N := by
          intro y hy
          have hyT : y ∈ T_exit := (Finset.mem_filter.mp hy).1
          obtain ⟨t, _, hy_ovc⟩ := (Finset.mem_filter.mp hyT).2
          obtain ⟨s₁, h1, _, h3, h4, h5, h6⟩ :=
            exists_firstExitStep hw hT hT_adj hpar_lt hft_pos hy_ovc
          exact ⟨s₁, h1, h3, h4, h5, Finset.mem_sdiff.mpr
            ⟨(mem_walkEdges_iff w).mpr ⟨s₁, rfl⟩,
              by simpa [SimpleGraph.mem_edgeFinset] using h6⟩⟩
        let s_ex (y : Fin v) : Fin (2 * k) :=
          if hy : y ∈ L_exit then Classical.choose (hex_wit y hy) else ⟨0, by omega⟩
        let a_ex (y : Fin v) : Sym2 (Fin v) := s(w (s_ex y).castSucc, w (s_ex y).succ)
        have ha_maps : Set.MapsTo a_ex (L_exit : Set (Fin v)) (N : Set (Sym2 (Fin v))) := by
          intro y hy
          have hy' : y ∈ L_exit := hy
          have hspec := Classical.choose_spec (hex_wit y hy')
          simpa [a_ex, s_ex, hy'] using hspec.2.2.2.2
        have ha_inj : Set.InjOn a_ex (L_exit : Set (Fin v)) := by
          have hord : ∀ y₁ y₂ : Fin v, y₁ ∈ L_exit → y₂ ∈ L_exit → y₁ ≠ y₂ →
              (pFirstTime w (2 * k) y₂).val < (pFirstTime w (2 * k) y₁).val →
              a_ex y₁ ≠ a_ex y₂ := by
            intro y₁ y₂ hy₁ hy₂ hne hft_lt
            have hy₁_L := (Finset.mem_filter.mp hy₁).2
            have hy₂_L := (Finset.mem_filter.mp hy₂).2
            have hdisj : Disjoint (subtreeSet T r y₁) (subtreeSet T r y₂) :=
              disjoint_subtreeSet_of_incomparable hT
                (fun h ↦ hne (hy₁_L y₂ (Finset.mem_filter.mp hy₂).1 h).symm)
                (fun h ↦ hne (hy₂_L y₁ (Finset.mem_filter.mp hy₁).1 h))
            have hsp₁ := Classical.choose_spec (hex_wit y₁ hy₁)
            have hsp₂ := Classical.choose_spec (hex_wit y₂ hy₂)
            have hs₁_eq : s_ex y₁ = Classical.choose (hex_wit y₁ hy₁) := by
              simp only [s_ex, hy₁, ↓reduceDIte]
            have hs₂_eq : s_ex y₂ = Classical.choose (hex_wit y₂ hy₂) := by
              simp only [s_ex, hy₂, ↓reduceDIte]
            have hmem_all₁ : y₁ ∈ pVisited w (2 * k) := by
              obtain ⟨s, hs⟩ := hw.2.2.1 y₁
              exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Nat.lt_succ_iff.mp s.isLt⟩, hs⟩
            obtain ⟨_, hw_ft₁⟩ := pFirstTime_spec hmem_all₁
            have hy₁_not_Sy₂ : w (pFirstTime w (2 * k) y₁) ∉ subtreeSet T r y₂ := by
              rw [hw_ft₁]
              exact Set.disjoint_left.mp hdisj (mem_subtreeSet_self T r y₁)
            have hs₂_lt_ft₁ : (s_ex y₂).val < (pFirstTime w (2 * k) y₁).val := by
              by_contra hge
              push Not at hge
              rw [hs₂_eq] at hge
              exact hy₁_not_Sy₂ (hsp₂.2.2.2.1 (pFirstTime w (2 * k) y₁) hft_lt.le hge)
            have hs₂_succ_ne : (s_ex y₂).val + 1 ≠ (pFirstTime w (2 * k) y₁).val := by
              intro heq_succ
              have hsucc_ft : (s_ex y₂).succ = pFirstTime w (2 * k) y₁ := Fin.ext heq_succ
              have hw_succ : w (s_ex y₂).succ = y₁ := by rw [hsucc_ft, hw_ft₁]
              have hy₁0 : y₁.val ≠ 0 := (hT_exit_treeChild y₁ (Finset.mem_filter.mp hy₁).1).1
              have hy₁_pos := hft_pos y₁ hy₁0
              have hpar_eq : pParent w (2 * k) y₁ = w (s_ex y₂).castSucc := by
                have hp : pParent w (2 * k) y₁ =
                    w ⟨(pFirstTime w (2 * k) y₁).val - 1, by omega⟩ := by
                  simp [pParent, hy₁_pos]
                rw [hp]; congr 1; ext; simp [Fin.val_castSucc]; omega
              have hadj_T : T.Adj (w (s_ex y₂).castSucc) (w (s_ex y₂).succ) := by
                rw [hw_succ, ← hpar_eq]
                exact (hT_adj _ _).mpr (Or.inr ⟨hy₁0, rfl⟩)
              have hnot_T : a_ex y₂ ∉ T.edgeSet := by
                have hmemN : a_ex y₂ ∈ N := by simpa [a_ex, hs₂_eq] using hsp₂.2.2.2.2
                simpa [SimpleGraph.mem_edgeFinset] using (Finset.mem_sdiff.mp hmemN).2
              exact hnot_T hadj_T
            have hs₂_succ_lt : (s_ex y₂).val + 1 < (pFirstTime w (2 * k) y₁).val := by omega
            have hnot_end1 : w (s_ex y₂).castSucc ∉ subtreeSet T r y₁ := fun hm ↦ by
              have := pFirstTime_le_of_mem_subtreeSet hw hT hT_adj hft_pos hm rfl
              change (pFirstTime w (2 * k) y₁).val ≤ (s_ex y₂).val at this; omega
            have hnot_end2 : w (s_ex y₂).succ ∉ subtreeSet T r y₁ := fun hm ↦ by
              have := pFirstTime_le_of_mem_subtreeSet hw hT hT_adj hft_pos hm rfl
              change (pFirstTime w (2 * k) y₁).val ≤ (s_ex y₂).val + 1 at this; omega
            have hin_end1 : w (s_ex y₁).castSucc ∈ subtreeSet T r y₁ := by
              rw [hs₁_eq]; exact hsp₁.2.1
            intro ha_eq
            have hmem_sym2 : w (s_ex y₁).castSucc ∈ a_ex y₂ := by
              rw [← ha_eq]; exact Sym2.mem_mk_left _ _
            rw [Sym2.mem_iff] at hmem_sym2
            rcases hmem_sym2 with h1 | h2
            · exact hnot_end1 (h1 ▸ hin_end1)
            · exact hnot_end2 (h2 ▸ hin_end1)
          intro y₁ hy₁ y₂ hy₂ ha_eq
          by_contra hne
          have hmem₁ : y₁ ∈ pVisited w (2 * k) := by
            obtain ⟨s, hs⟩ := hw.2.2.1 y₁
            exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Nat.lt_succ_iff.mp s.isLt⟩, hs⟩
          have hmem₂ : y₂ ∈ pVisited w (2 * k) := by
            obtain ⟨s, hs⟩ := hw.2.2.1 y₂
            exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Nat.lt_succ_iff.mp s.isLt⟩, hs⟩
          have hft_ne : (pFirstTime w (2 * k) y₁).val ≠ (pFirstTime w (2 * k) y₂).val := by
            intro heq
            have hfeq : pFirstTime w (2 * k) y₁ = pFirstTime w (2 * k) y₂ := Fin.ext heq
            exact hne ((pFirstTime_spec hmem₁).2.symm.trans
              (hfeq ▸ (pFirstTime_spec hmem₂).2))
          rcases lt_or_gt_of_ne hft_ne with hlt | hgt
          · exact hord y₂ y₁ hy₂ hy₁ (Ne.symm hne) hlt ha_eq.symm
          · exact hord y₁ y₂ hy₁ hy₂ hne hgt ha_eq
        calc L_exit.card
            ≤ N.card := Finset.card_le_card_of_injOn a_ex ha_maps ha_inj
          _ = e + 1 - v := hN_card
      let target : Finset (Fin v) := Finset.univ.filter fun y ↦
        y.val ≠ 0 ∧ 2 ≤ SimpleGraph.activeChildCount T r L_exit (pParent w (2 * k) y) ∧
        SimpleGraph.treeChild T r (pParent w (2 * k) y) y ∧
        (∃ x ∈ L_exit, ∀ q : T.Walk r x, q.IsPath → y ∈ q.support)
      have hinj_y : Set.InjOn (fun t : Fin (2 * k) ↦ w t.succ) (C_br : Set (Fin (2 * k))) := by
        intro t₁ ht₁ t₂ ht₂ hy_eq; dsimp only at hy_eq
        obtain ⟨_, _, _, hp₁, hc₁⟩ := hbr_ovc t₁ ht₁
        obtain ⟨_, _, _, hp₂, hc₂⟩ := hbr_ovc t₂ ht₂
        have hu_eq : w t₁.castSucc = w t₂.castSucc := hp₁.symm.trans (hy_eq ▸ hp₂)
        have hedge : s(w t₁.castSucc, w t₁.succ) = s(w t₂.castSucc, w t₂.succ) := by
          rw [hu_eq, hy_eq]
        rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
        · have hlt_cnt := h_cnt_inj s(w t₁.castSucc, w t₁.succ) rfl hedge.symm hlt
          rw [hedge, hc₂] at hlt_cnt; rw [hedge] at hc₁; omega
        · rfl
        · have hlt_cnt := h_cnt_inj s(w t₂.castSucc, w t₂.succ) rfl hedge hgt
          rw [← hedge, hc₁] at hlt_cnt; rw [← hedge] at hc₂; omega
      have hmaps_y : Set.MapsTo (fun t : Fin (2 * k) ↦ w t.succ)
          (C_br : Set (Fin (2 * k))) (target : Set (Fin v)) := by
        intro t ht
        obtain ⟨hy_ovc, hovc_ge2, hy0, hpy, _⟩ := hbr_ovc t ht
        have hyT : w t.succ ∈ T_exit := Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, ht, hy_ovc⟩
        obtain ⟨xL, hxL, hxL_sub⟩ := hL_exit_cover (w t.succ) hyT
        have hact_ge2 :
            2 ≤ SimpleGraph.activeChildCount T r L_exit (pParent w (2 * k) (w t.succ)) := by
          rw [hpy, SimpleGraph.activeChildCount_def]
          refine hovc_ge2.trans ?_
          refine @Finset.card_le_card (Fin v)
            (pOneVisitChildren w t.val (w t.castSucc))
            (@Finset.filter (Fin v) (fun c ↦
              SimpleGraph.treeChild T r (w t.castSucc) c ∧
                ∃ x ∈ L_exit, ∀ q : T.Walk r x, q.IsPath → c ∈ q.support)
              (fun _ ↦ Classical.propDecidable _) Finset.univ)
            fun c hc ↦ ?_
          have hcT : c ∈ T_exit := Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, ht, hc⟩
          obtain ⟨_, htc⟩ := hT_exit_treeChild c hcT
          have hle_t : t.val ≤ 2 * k := by omega
          have hpar_c : pParent w (2 * k) c = w t.castSucc :=
            (pParent_eq_of_mem hle_t (Finset.mem_filter.mp hc).1).symm.trans
              (Finset.mem_filter.mp hc).2.2.1
          obtain ⟨zL, hzL, hzL_sub⟩ := hL_exit_cover c hcT
          exact (@Finset.mem_filter (Fin v) _ (fun _ ↦ Classical.propDecidable _) _ _).mpr
            ⟨Finset.mem_univ _, hpar_c ▸ htc, zL, hzL, hzL_sub⟩
        rw [Finset.mem_coe]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy0, hact_ge2,
          (hT_exit_treeChild (w t.succ) hyT).2, xL, hxL, hxL_sub⟩
      have htarget_le : target.card ≤ 2 * L_exit.card := by
        have hpart_tgt : target.card = ∑ p : Fin v,
            #(target.filter fun y ↦ pParent w (2 * k) y = p) := by
          rw [← Finset.card_biUnion (fun p₁ _ p₂ _ hne ↦ Finset.disjoint_left.mpr fun y h₁ h₂ ↦
            hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2))]
          congr 1; ext y
          simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
          exact ⟨fun hy ↦ ⟨pParent w (2 * k) y, hy, rfl⟩, fun ⟨_, hy, _⟩ ↦ hy⟩
        have hterm_le : ∀ p : Fin v, #(target.filter fun y ↦ pParent w (2 * k) y = p) ≤
            if 2 ≤ SimpleGraph.activeChildCount T r L_exit p then
              SimpleGraph.activeChildCount T r L_exit p else 0 := by
          intro p; split_ifs with hp
          · rw [SimpleGraph.activeChildCount_def]
            exact @Finset.card_le_card (Fin v)
              (target.filter fun y ↦ pParent w (2 * k) y = p)
              (@Finset.filter (Fin v) (fun c ↦
                SimpleGraph.treeChild T r p c ∧
                  ∃ x ∈ L_exit, ∀ q : T.Walk r x, q.IsPath → c ∈ q.support)
                (fun _ ↦ Classical.propDecidable _) Finset.univ)
              fun y hy ↦ by
              have hy1 := (Finset.mem_filter.mp hy).1
              have hy_eq := (Finset.mem_filter.mp hy).2
              have hy_f := (Finset.mem_filter.mp hy1).2
              exact (@Finset.mem_filter (Fin v) _ (fun _ ↦ Classical.propDecidable _) _ _).mpr
                ⟨Finset.mem_univ _, hy_eq ▸ hy_f.2.2.1, hy_f.2.2.2⟩
          · rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro y hy; have hy1 := (Finset.mem_filter.mp hy).1
            have hy_eq := (Finset.mem_filter.mp hy).2
            have hy_f := (Finset.mem_filter.mp hy1).2; exact hp (hy_eq ▸ hy_f.2.1)
        calc target.card
            = ∑ p : Fin v, #(target.filter fun y ↦ pParent w (2 * k) y = p) := hpart_tgt
          _ ≤ ∑ p : Fin v, (if 2 ≤ SimpleGraph.activeChildCount T r L_exit p then
                SimpleGraph.activeChildCount T r L_exit p else 0) :=
              Finset.sum_le_sum fun p _ ↦ hterm_le p
          _ ≤ 2 * L_exit.card := hT.sum_activeChildCount_le r L_exit
      calc C_br.card
          ≤ target.card := Finset.card_le_card_of_injOn _ hmaps_y hinj_y
        _ ≤ 2 * L_exit.card := htarget_le
        _ ≤ 2 * (e + 1 - v) := Nat.mul_le_mul_left 2 hL_exit_le
    calc C.card
        ≤ (C_ex ∪ (C_nt ∪ C_br)).card := Finset.card_le_card hC_sub
      _ ≤ C_ex.card + (C_nt.card + C_br.card) :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
      _ ≤ (2 * k - 2 * e) + (2 * (e + 1 - v) + 2 * (e + 1 - v)) :=
          Nat.add_le_add hC_ex_le (Nat.add_le_add hC_nt_le hC_br_le)
      _ = B := by dsimp only [B]; omega
  let choiceIdx (tags : Fin (2 * k) → StepTag) (t : Fin (2 * k)) : ℕ :=
    #(Finset.univ.filter fun s : Fin (2 * k) ↦ s < t ∧ tags s = StepTag.Choice)
  let encode : (Fin (2 * k + 1) → Fin v) → (Fin (2 * k) → StepTag) × (Fin B → Fin v) :=
    fun w ↦ (stepTag w, fun j ↦
      if h : ∃ t : Fin (2 * k), stepTag w t = StepTag.Choice ∧ choiceIdx (stepTag w) t = j.val
      then w (Classical.choose h).succ
      else ⟨0, hv1⟩)
  have henc_inj : Set.InjOn encode (Wset : Set (Fin (2 * k + 1) → Fin v)) := by
    intro w₁ hw₁ w₂ hw₂ henc
    have htag : stepTag w₁ = stepTag w₂ := congrArg Prod.fst henc
    have hch : (encode w₁).2 = (encode w₂).2 := congrArg Prod.snd henc
    have hw₁' : IsCanonicalClosedWalkAllowLoops k v e w₁ := (Finset.mem_filter.mp hw₁).2
    have hw₂' : IsCanonicalClosedWalkAllowLoops k v e w₂ := (Finset.mem_filter.mp hw₂).2
    have hind : ∀ n (s : Fin (2 * k + 1)), s.val ≤ n → w₁ s = w₂ s := by
      intro n
      induction n with
      | zero =>
        intro s hs
        have hs0 : s = 0 := Fin.ext (Nat.eq_zero_of_le_zero hs)
        subst hs0; exact Fin.ext (hw₁'.1.trans hw₂'.1.symm)
      | succ n ih =>
        intro s hs
        by_cases hsn : s.val ≤ n
        · exact ih s hsn
        · have hs_eq : s.val = n + 1 := by omega
          have hn_lt : n < 2 * k := by have := s.isLt; omega
          let t : Fin (2 * k) := ⟨n, hn_lt⟩
          have hs_succ : s = t.succ := Fin.ext (by simp [t, hs_eq])
          rw [hs_succ]
          have hpref : ∀ s' : Fin (2 * k + 1), s'.val ≤ t.val → w₁ s' = w₂ s' := fun s' hs' ↦
            ih s' hs'
          have htag_t : stepTag w₁ t = stepTag w₂ t := congrFun htag t
          cases hcase : stepTag w₁ t with
          | F =>
            have h1 : w₁ t.succ ∉ pVisited w₁ t.val := by
              intro hm
              have hnot : stepTag w₁ t ≠ StepTag.F := by
                simp only [stepTag, hm, not_true_eq_false, ↓reduceIte]; split_ifs <;> decide
              exact hnot hcase
            have h2 : w₂ t.succ ∉ pVisited w₂ t.val := by
              intro hm
              have hnot : stepTag w₂ t ≠ StepTag.F := by
                simp only [stepTag, hm, not_true_eq_false, ↓reduceIte]; split_ifs <;> decide
              exact hnot (htag_t.symm.trans hcase)
            rw [Fin.ext_iff, pVisited_F_succ hw₁' h1, pVisited_F_succ hw₂' h2,
              pVisited_congr hpref]
          | P =>
            have h1_p : (w₁ t.castSucc).val ≠ 0 ∧
                pParent w₁ t.val (w₁ t.castSucc) = w₁ t.succ := by
              dsimp only [stepTag] at hcase; split_ifs at hcase with h1 h2; exact h2
            have h2_p : (w₂ t.castSucc).val ≠ 0 ∧
                pParent w₂ t.val (w₂ t.castSucc) = w₂ t.succ := by
              have hcase2 : stepTag w₂ t = StepTag.P := htag_t.symm.trans hcase
              dsimp only [stepTag] at hcase2; split_ifs at hcase2 with h1 h2; exact h2
            have hu : w₁ t.castSucc = w₂ t.castSucc := hpref t.castSucc (by simp)
            rw [← h1_p.2, ← h2_p.2, pParent_congr hpref, hu]
          | D_unique =>
            have h1_d : w₁ t.succ ∈ pOneVisitChildren w₁ t.val (w₁ t.castSucc) ∧
                (pOneVisitChildren w₁ t.val (w₁ t.castSucc)).card = 1 := by
              dsimp only [stepTag] at hcase; split_ifs at hcase with h1 h2 h3; exact h3
            have h2_d : w₂ t.succ ∈ pOneVisitChildren w₂ t.val (w₂ t.castSucc) := by
              have hcase2 : stepTag w₂ t = StepTag.D_unique := htag_t.symm.trans hcase
              dsimp only [stepTag] at hcase2; split_ifs at hcase2 with h1 h2 h3; exact h3.1
            have hu : w₁ t.castSucc = w₂ t.castSucc := hpref t.castSucc (by simp)
            rw [← hu, ← pOneVisitChildren_congr hpref] at h2_d
            exact Finset.card_le_one.mp (le_of_eq h1_d.2) _ h1_d.1 _ h2_d
          | Choice =>
            have hj1 : choiceIdx (stepTag w₁) t < B := by
              have hsub : Finset.univ.filter (fun s' : Fin (2 * k) ↦
                  s' < t ∧ stepTag w₁ s' = StepTag.Choice) ⊆
                  Finset.univ.filter (fun s' : Fin (2 * k) ↦
                    stepTag w₁ s' = StepTag.Choice) := fun s' hs' ↦ by
                simp only [Finset.mem_filter] at hs' ⊢; exact ⟨Finset.mem_univ _, hs'.2.2⟩
              have hssub : Finset.univ.filter (fun s' : Fin (2 * k) ↦
                  s' < t ∧ stepTag w₁ s' = StepTag.Choice) ⊂
                  Finset.univ.filter (fun s' : Fin (2 * k) ↦
                    stepTag w₁ s' = StepTag.Choice) :=
                Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ by
                  have ht_in : t ∈ Finset.univ.filter (fun s' : Fin (2 * k) ↦
                      s' < t ∧ stepTag w₁ s' = StepTag.Choice) := by
                    rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcase⟩
                  exact lt_irrefl t (Finset.mem_filter.mp ht_in).2.1⟩
              exact (Finset.card_lt_card hssub).trans_le (hchoice_le w₁ hw₁)
            let j : Fin B := ⟨choiceIdx (stepTag w₁) t, hj1⟩
            have huniq : ∀ w (hw_tag : stepTag w t = StepTag.Choice)
                (h : ∃ t' : Fin (2 * k), stepTag w t' = StepTag.Choice ∧
                  choiceIdx (stepTag w) t' = j.val),
                choiceIdx (stepTag w) t = j.val → Classical.choose h = t := by
              intro w hw_tag h hj_eq
              obtain ⟨ht'_tag, ht'_idx⟩ := Classical.choose_spec h
              have hci_inj : ∀ {a b : Fin (2 * k)},
                  stepTag w a = StepTag.Choice → stepTag w b = StepTag.Choice →
                  a < b → choiceIdx (stepTag w) a < choiceIdx (stepTag w) b := by
                intro a b ha _ hab
                have hsub : Finset.univ.filter (fun s' : Fin (2 * k) ↦
                    s' < a ∧ stepTag w s' = StepTag.Choice) ⊆
                    Finset.univ.filter (fun s' : Fin (2 * k) ↦
                      s' < b ∧ stepTag w s' = StepTag.Choice) := fun s' hs' ↦ by
                  simp only [Finset.mem_filter] at hs' ⊢
                  exact ⟨Finset.mem_univ _, hs'.2.1.trans hab, hs'.2.2⟩
                refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ by
                  have ha_in : a ∈ Finset.univ.filter (fun s' : Fin (2 * k) ↦
                      s' < a ∧ stepTag w s' = StepTag.Choice) := by
                    rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, ha⟩
                  exact lt_irrefl a (Finset.mem_filter.mp ha_in).2.1⟩)
              rcases lt_trichotomy (Classical.choose h) t with hlt | heq | hgt
              · exact False.elim ((hci_inj ht'_tag hw_tag hlt).ne (ht'_idx.trans hj_eq.symm))
              · exact heq
              · exact False.elim ((hci_inj hw_tag ht'_tag hgt).ne (hj_eq.trans ht'_idx.symm))
            have hval := congrFun hch j
            have hex1 : ∃ t' : Fin (2 * k), stepTag w₁ t' = StepTag.Choice ∧
                choiceIdx (stepTag w₁) t' = j.val := ⟨t, hcase, rfl⟩
            have hex2 : ∃ t' : Fin (2 * k), stepTag w₂ t' = StepTag.Choice ∧
                choiceIdx (stepTag w₂) t' = j.val :=
              ⟨t, htag_t.symm.trans hcase, by simp [j, htag]⟩
            dsimp only [encode] at hval; simp only [hex1, hex2, ↓reduceDIte] at hval
            rw [huniq w₁ hcase hex1 rfl,
              huniq w₂ (htag_t.symm.trans hcase) hex2 (by simp [j, htag])] at hval
            exact hval
    exact funext fun s ↦ hind (2 * k) s (Nat.lt_succ_iff.mp s.isLt)
  have hcard_le := Finset.card_le_card_of_injOn encode
    (t := (Finset.univ : Finset ((Fin (2 * k) → StepTag) × (Fin B → Fin v))))
    (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) henc_inj
  have htarget_card :
      #(Finset.univ : Finset ((Fin (2 * k) → StepTag) × (Fin B → Fin v))) ≤
      4 ^ (2 * k) * (k + 1) ^ B := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_congr stepTagEquivFin4, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hvk B)
  exact hcard_le.trans htarget_card

/-- **Sharpened Füredi–Komlós canonical walk counting bound**: for `k ≥ 1`, `1 ≤ v ≤ k + 1`,
`e ≤ k`, the number of canonical closed walks of length `2 * k` on `v` vertices with `e` distinct
edges is at most `4 ^ (2 * k) * (k + 1) ^ (4 * (e + 1 - v) + (2 * k - 2 * e))`. -/
theorem card_canonicalClosedWalks_sharp_le {k v e : ℕ} (hk : 1 ≤ k) (hv1 : 1 ≤ v)
    (hvk : v ≤ k + 1) (hek : e ≤ k) :
    Nat.card {w : Fin (2 * k + 1) → Fin v // IsCanonicalClosedWalk k v e w} ≤
      4 ^ (2 * k) * (k + 1) ^ (4 * (e + 1 - v) + (2 * k - 2 * e)) := by
  classical
  have hinj : Function.Injective
      (fun w : {w : Fin (2 * k + 1) → Fin v // IsCanonicalClosedWalk k v e w} ↦
        (⟨w.val, w.property.allowLoops⟩ :
          {w : Fin (2 * k + 1) → Fin v // IsCanonicalClosedWalkAllowLoops k v e w})) := by
    rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ h
    simpa [Subtype.ext_iff] using h
  exact (Nat.card_le_card_of_injective _ hinj).trans
    (card_canonicalClosedWalkAllowLoops_sharp_le hk hv1 hvk hek)

end SharpenedCanonicalCounting

end ProbabilityTheory
