module

public import PaperLib.GroupTheory.AsymptoticRigidity.OsajdaGroup.RelatorConvex
public import PaperLib.GroupTheory.AsymptoticRigidity.OsajdaGroup.WallProperCore

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Ladder Walk Realizations, Segment Length Bounds, and Free Reduction

Provides the walk-realization layer for minimal cut-wall ladders (`Group.CutLadder`):

1. Discharges `Group.osajda_relatorInjectiveHyp` and `Group.osajda_relatorConvexHyp` directly
   from `Group.embedVertex_injective` and `Group.relator_geodesic_convex`.
2. Defines `Group.LadderWalk`, a piecewise cover-graph walk realizing a `CutLadder m` between
   given endpoints `x₀, xₘ`, together with its segment positions `segPos` and concatenated word
   `fullWord`.
3. Proves every segment of any `LadderWalk` has length at least `22 * ((L.R s).k + 2)` via
   `Group.cover_cut_dist_ge` and relator-intersection diameter bounds.
4. Implements single-edge splicing (`ladderWalk_splice_edge`) and free reduction
   (`ladderWalk_reduce`) preserving endpoints and `FreeGroup` evaluation.

## Main declarations

* `Group.osajda_relatorInjectiveHyp`, `Group.osajda_relatorConvexHyp`: relator hypotheses.
* `Group.LadderWalk`, `Group.segWord`, `Group.segPos`, `Group.prefixFlat`, `Group.fullWord`:
  piecewise ladder walks and their word coordinates.
* `Group.ladderWalk_seg_len_ge`, `Group.exists_ladderWalk`: segment lower bound and existence.
* `Group.ladderWalk_splice_edge`, `Group.ladderWalk_reduce`: splicing and free reduction.
-/

@[expose] public section

namespace Group

section RelatorHypotheses

/-- **Relator Vertex Injectivity** for `Group.osajdaPresentation`. -/
theorem osajda_relatorInjectiveHyp : RelatorInjectiveHyp :=
  embedVertex_injective osajdaPresentation (by decide)

/-- **Relator Geodesic Convexity** for `Group.osajdaPresentation`. -/
theorem osajda_relatorConvexHyp : RelatorConvexHyp := by
  intro R u v w hgeo heq
  have hgeo' : osajdaPresentation.IsGeodesicWord w := hgeo
  have hmul : osajdaPresentation.embedVertex R.k R.v₀ u * osajdaPresentation.evalGroup w =
      osajdaPresentation.embedVertex R.k R.v₀ v := by
    rw [RelatorTranslate.embed_def, RelatorTranslate.embed_def, mul_assoc] at heq
    exact mul_left_cancel heq
  exact relator_geodesic_convex osajdaPresentation (by decide) R.k R.v₀ u v w hgeo' hmul

end RelatorHypotheses

section WalkAPI

/-- Pointwise evaluation of `walkSub`. -/
theorem walkSub_apply {V : Type*} {L : ℕ} (p : Fin (L + 1) → V) (a m : ℕ)
    (h : a + m ≤ L) (i : Fin (m + 1)) :
    walkSub p a m h i = p ⟨a + i.val, by omega⟩ := rfl

private lemma walkAppend_left {V : Type*} {L₁ L₂ : ℕ} (p₁ : Fin (L₁ + 1) → V)
    (p₂ : Fin (L₂ + 1) → V) (i : Fin (L₁ + L₂ + 1)) (hi : i.val ≤ L₁) :
    walkAppend p₁ p₂ i = p₁ ⟨i.val, Nat.lt_succ_of_le hi⟩ := by
  change (if h : i.val ≤ L₁ then p₁ ⟨i.val, Nat.lt_succ_of_le h⟩
    else p₂ ⟨i.val - L₁, by omega⟩) = _
  simp only [hi, ↓reduceDIte]

private lemma walkAppend_right {V : Type*} {L₁ L₂ : ℕ} (p₁ : Fin (L₁ + 1) → V)
    (p₂ : Fin (L₂ + 1) → V) (i : Fin (L₁ + L₂ + 1)) (hi : ¬ (i.val ≤ L₁)) :
    walkAppend p₁ p₂ i = p₂ ⟨i.val - L₁, by omega⟩ := by
  change (if h : i.val ≤ L₁ then p₁ ⟨i.val, Nat.lt_succ_of_le h⟩
    else p₂ ⟨i.val - L₁, by omega⟩) = _
  simp only [hi, ↓reduceDIte]

private lemma walkAppend_last {V : Type*} {L₁ L₂ : ℕ} (p₁ : Fin (L₁ + 1) → V)
    (p₂ : Fin (L₂ + 1) → V) (hm : p₁ (Fin.last L₁) = p₂ 0) :
    walkAppend p₁ p₂ (Fin.last (L₁ + L₂)) = p₂ (Fin.last L₂) := by
  by_cases h0 : L₂ = 0
  · rw [walkAppend_left p₁ p₂ _ (by simp [Fin.last, h0])]
    have h1 : (⟨(Fin.last (L₁ + L₂)).val, by simp [Fin.last, h0]⟩ : Fin (L₁ + 1)) = Fin.last L₁ :=
      Fin.ext (by simp [Fin.last, h0])
    have h2 : (0 : Fin (L₂ + 1)) = Fin.last L₂ := Fin.ext (by simp [Fin.last, h0])
    rw [h1, hm, h2]
  · rw [walkAppend_right p₁ p₂ _ (by simp [Fin.last]; omega)]
    congr 1; exact Fin.ext (by simp [Fin.last])

/-- Word of a subwalk `walkSub p a m h`. -/
theorem walkWord_walkSub_eq {V S : Type*} (lbl : V → V → S × Bool) {L : ℕ}
    (p : Fin (L + 1) → V) (a m : ℕ) (h : a + m ≤ L) :
    walkWord lbl (walkSub p a m h) = ((walkWord lbl p).drop a).take m := by
  refine List.ext_getElem (by simp; omega) fun i hi _ ↦ ?_
  have hi' : i < m := by simpa using hi
  simp only [walkWord_def, List.getElem_take, List.getElem_drop, List.getElem_map,
    List.getElem_finRange, Fin.cast_mk]
  rw [walkSub_apply, walkSub_apply]
  congr 1

end WalkAPI

section LadderWalkDef

/-- A system of cover-graph walks realizing a minimal `CutLadder m` from `x₀` to `xₘ`. -/
structure LadderWalk {m : ℕ} (L : CutLadder m) (x₀ xₘ : OsajdaGroup) where
  /-- Length of the cover walk in step `s : Fin m`. -/
  len : Fin m → ℕ
  /-- Cover walk inside relator translate `L.R s`. -/
  q : ∀ s : Fin m, Fin (len s + 1) → CoverVert (osajdaBaseGraph (L.R s).k)
  /-- Adjacency validity of each cover walk. -/
  hq : ∀ s : Fin m, IsGraphWalk (coverAdj (osajdaBaseGraph (L.R s).k)) (q s)
  /-- Start vertex of step `0` embeds to `x₀`. -/
  hstart : (L.R ⟨0, by have := L.hm; omega⟩).embed (q ⟨0, by have := L.hm; omega⟩ 0) = x₀
  /-- End vertex of the final step embeds to `xₘ`. -/
  hend : (L.R ⟨m - 1, by have := L.hm; omega⟩).embed
    (q ⟨m - 1, by have := L.hm; omega⟩ (Fin.last _)) = xₘ
  /-- Consecutive cover walks meet at the same group element in `OsajdaGroup`. -/
  hjoin : ∀ (i : ℕ) (hi : i + 1 < m),
    (L.R ⟨i, by omega⟩).embed (q ⟨i, by omega⟩ (Fin.last _)) =
      (L.R ⟨i + 1, hi⟩).embed (q ⟨i + 1, hi⟩ 0)

/-- Signed word read by segment `s : Fin m` of a `LadderWalk`. -/
noncomputable def segWord {m : ℕ} {L : CutLadder m} {x₀ xₘ : OsajdaGroup}
    (LW : LadderWalk L x₀ xₘ) (s : Fin m) : List (OsajdaAlpha × Bool) :=
  walkWord (osajdaCoverLbl (L.R s).k) (LW.q s)

/-- Definitional equation for `segWord`. -/
theorem segWord_def {m : ℕ} {L : CutLadder m} {x₀ xₘ : OsajdaGroup}
    (LW : LadderWalk L x₀ xₘ) (s : Fin m) :
    segWord LW s = walkWord (osajdaCoverLbl (L.R s).k) (LW.q s) := rfl

/-- Length of `segWord LW s` equals `LW.len s`. -/
@[simp] theorem segWord_length {m : ℕ} {L : CutLadder m} {x₀ xₘ : OsajdaGroup}
    (LW : LadderWalk L x₀ xₘ) (s : Fin m) : (segWord LW s).length = LW.len s :=
  walkWord_length _ _

/-- Cumulative word offset before segment `t : Fin (m + 1)`. -/
def segPos {m : ℕ} {L : CutLadder m} {x₀ xₘ : OsajdaGroup}
    (LW : LadderWalk L x₀ xₘ) (t : Fin (m + 1)) : ℕ :=
  ∑ s ∈ (Finset.univ : Finset (Fin m)).filter (fun s : Fin m ↦ s.val < t.val), LW.len s

/-- Initial segment offset is `0`. -/
@[simp] theorem segPos_zero {m : ℕ} {L : CutLadder m} {x₀ xₘ : OsajdaGroup}
    (LW : LadderWalk L x₀ xₘ) : segPos LW 0 = 0 := by
  unfold segPos; simp

/-- Step recurrence for `segPos`. -/
theorem segPos_succ {m : ℕ} {L : CutLadder m} {x₀ xₘ : OsajdaGroup}
    (LW : LadderWalk L x₀ xₘ) (s : Fin m) :
    segPos LW s.succ = segPos LW s.castSucc + LW.len s := by
  unfold segPos
  have hsub : (Finset.univ.filter fun u : Fin m ↦ u.val < s.succ.val) =
      insert s (Finset.univ.filter fun u : Fin m ↦ u.val < s.castSucc.val) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc]
    constructor
    · intro hlt
      by_cases heq : u.val = s.val
      · exact Or.inl (Fin.ext heq)
      · exact Or.inr (by omega)
    · rintro (rfl | hlt) <;> omega
  have hnot : s ∉ Finset.univ.filter (fun u : Fin m ↦ u.val < s.castSucc.val) := by simp
  rw [hsub, Finset.sum_insert hnot, add_comm]

/-- Monotonicity of `segPos`. -/
theorem segPos_mono {m : ℕ} {L : CutLadder m} {x₀ xₘ : OsajdaGroup}
    (LW : LadderWalk L x₀ xₘ) {t₁ t₂ : Fin (m + 1)} (h : t₁.val ≤ t₂.val) :
    segPos LW t₁ ≤ segPos LW t₂ := by
  unfold segPos
  exact Finset.sum_le_sum_of_subset fun u hu ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; omega

/-- Concatenation of the first `k ≤ m` words of `f : Fin m → List (OsajdaAlpha × Bool)`. -/
noncomputable def prefixFlat {m : ℕ} (f : Fin m → List (OsajdaAlpha × Bool)) :
    ∀ k : ℕ, k ≤ m → List (OsajdaAlpha × Bool)
  | 0, _ => []
  | k + 1, hk => prefixFlat f k (by omega) ++ f ⟨k, by omega⟩

/-- Full concatenated word of a `LadderWalk`. -/
noncomputable def fullWord {m : ℕ} {L : CutLadder m} {x₀ xₘ : OsajdaGroup}
    (LW : LadderWalk L x₀ xₘ) : List (OsajdaAlpha × Bool) :=
  prefixFlat (segWord LW) m le_rfl

/-- Length of `prefixFlat (segWord LW) k hk` equals `segPos LW ⟨k, _⟩`. -/
theorem prefixFlat_length {m : ℕ} {L : CutLadder m} {x₀ xₘ : OsajdaGroup}
    (LW : LadderWalk L x₀ xₘ) :
    ∀ (k : ℕ) (hk : k ≤ m),
      (prefixFlat (segWord LW) k hk).length = segPos LW ⟨k, by omega⟩ := by
  intro k
  induction k with
  | zero => intro _; simp [prefixFlat, segPos_zero]
  | succ k ih =>
    intro hk
    simp only [prefixFlat, List.length_append, segWord_length, ih (by omega)]
    exact (segPos_succ LW ⟨k, by omega⟩).symm

/-- Length of `fullWord LW` equals `segPos LW (Fin.last m)`. -/
theorem fullWord_length {m : ℕ} {L : CutLadder m} {x₀ xₘ : OsajdaGroup}
    (LW : LadderWalk L x₀ xₘ) : (fullWord LW).length = segPos LW (Fin.last m) :=
  prefixFlat_length LW m le_rfl

private lemma prefixFlat_append_suffix {m : ℕ} (f : Fin m → List (OsajdaAlpha × Bool)) :
    ∀ (k₁ k₂ : ℕ) (h12 : k₁ ≤ k₂) (h2 : k₂ ≤ m),
      ∃ suf : List (OsajdaAlpha × Bool),
        prefixFlat f k₂ h2 = prefixFlat f k₁ (h12.trans h2) ++ suf := by
  intro k₁ k₂ h12 h2
  induction k₂ with
  | zero =>
    have h0 : k₁ = 0 := by omega
    subst h0; exact ⟨[], by simp [prefixFlat]⟩
  | succ k₂ ih =>
    by_cases hEq : k₁ = k₂ + 1
    · subst hEq; exact ⟨[], by simp⟩
    · obtain ⟨suf, hsuf⟩ := ih (by omega) (by omega)
      refine ⟨suf ++ f ⟨k₂, by omega⟩, ?_⟩
      simp only [prefixFlat, hsuf, List.append_assoc]

/-- Prefix of `fullWord LW` up to `segPos LW ⟨k, _⟩` equals `prefixFlat (segWord LW) k hk`. -/
theorem fullWord_take_segPos {m : ℕ} {L : CutLadder m} {x₀ xₘ : OsajdaGroup}
    (LW : LadderWalk L x₀ xₘ) (k : ℕ) (hk : k ≤ m) :
    (fullWord LW).take (segPos LW ⟨k, by omega⟩) = prefixFlat (segWord LW) k hk := by
  obtain ⟨suf, hsuf⟩ := prefixFlat_append_suffix (segWord LW) k m hk le_rfl
  rw [show fullWord LW = prefixFlat (segWord LW) m le_rfl from rfl, hsuf,
    ← prefixFlat_length LW k hk, List.take_left]

/-- `prefixFlat` is invariant under equal index arguments. -/
theorem prefixFlat_eq_of_eq {m : ℕ} (f : Fin m → List (OsajdaAlpha × Bool))
    {a b : ℕ} (ha : a ≤ m) (hb : b ≤ m) (hab : a = b) :
    prefixFlat f a ha = prefixFlat f b hb := by
  subst hab; rfl

/-- Slicing `fullWord LW` over `[segPos LW s.castSucc, segPos LW s.succ)` yields `segWord LW s`. -/
theorem fullWord_slice_seg {m : ℕ} {L : CutLadder m} {x₀ xₘ : OsajdaGroup}
    (LW : LadderWalk L x₀ xₘ) (s : Fin m) :
    ((fullWord LW).drop (segPos LW s.castSucc)).take (LW.len s) = segWord LW s := by
  have h1 : (fullWord LW).take (segPos LW s.castSucc) =
      prefixFlat (segWord LW) s.val (by omega) :=
    fullWord_take_segPos LW s.val (by omega)
  have h2 := fullWord_take_segPos LW (s.val + 1) (by omega)
  have hpos_succ : segPos LW ⟨s.val + 1, by omega⟩ = segPos LW s.castSucc + LW.len s :=
    segPos_succ LW s
  have hsplit : (fullWord LW).take (segPos LW s.castSucc + LW.len s) =
      (fullWord LW).take (segPos LW s.castSucc) ++
        ((fullWord LW).drop (segPos LW s.castSucc)).take (LW.len s) := by
    rw [List.take_add]
  have h2' : (fullWord LW).take (segPos LW s.castSucc + LW.len s) =
      prefixFlat (segWord LW) s.val (by omega) ++ segWord LW s := by
    rw [← hpos_succ, h2]; rfl
  rw [h1] at hsplit
  exact List.append_cancel_left (hsplit.symm.trans h2')

/-- Indexing `fullWord LW` inside segment `s` agrees with `segWord LW s`. -/
theorem fullWord_getElem_seg {m : ℕ} {L : CutLadder m} {x₀ xₘ : OsajdaGroup}
    (LW : LadderWalk L x₀ xₘ) (s : Fin m) (j : ℕ) (hj : j < LW.len s) :
    (fullWord LW)[segPos LW s.castSucc + j]'(by
      rw [fullWord_length]
      have h1 := segPos_succ LW s
      have h2 := segPos_mono LW (t₁ := s.succ) (t₂ := Fin.last m) (by simp [Fin.last])
      omega) = (segWord LW s)[j]'(by rw [segWord_length]; exact hj) := by
  have hslice := fullWord_slice_seg LW s
  have hget : (((fullWord LW).drop (segPos LW s.castSucc)).take (LW.len s))[j]'(by
      rw [hslice, segWord_length]; exact hj) =
      (segWord LW s)[j]'(by rw [segWord_length]; exact hj) := by simp [hslice]
  simpa [List.getElem_take, List.getElem_drop] using hget

/-- Prefix evaluation of `prefixFlat (segWord LW)` reaches the end of segment `k`. -/
theorem fullWord_evalGroup_prefix {m : ℕ} {L : CutLadder m} {x₀ xₘ : OsajdaGroup}
    (LW : LadderWalk L x₀ xₘ) :
    ∀ (k : ℕ) (hk : k < m),
      x₀ * osajdaPresentation.evalGroup (prefixFlat (segWord LW) (k + 1) (by omega)) =
        (L.R ⟨k, hk⟩).embed (LW.q ⟨k, hk⟩ (Fin.last _)) := by
  intro k
  induction k with
  | zero =>
    intro hk
    simp only [prefixFlat, List.nil_append]
    have hemb := (L.R ⟨0, hk⟩).embed_walk (LW.q ⟨0, hk⟩) (LW.hq ⟨0, hk⟩)
    rw [LW.hstart] at hemb
    exact hemb.symm
  | succ k ih =>
    intro hk
    have hstep : prefixFlat (segWord LW) (k + 1 + 1) (by omega) =
        prefixFlat (segWord LW) (k + 1) (by omega) ++ segWord LW ⟨k + 1, hk⟩ := rfl
    rw [hstep, osajdaPresentation.evalGroup_append, ← mul_assoc, ih (by omega), LW.hjoin k hk]
    exact ((L.R ⟨k + 1, hk⟩).embed_walk (LW.q ⟨k + 1, hk⟩) (LW.hq ⟨k + 1, hk⟩)).symm

/-- Full word of a `LadderWalk` evaluates from `x₀` to `xₘ` in `OsajdaGroup`. -/
theorem fullWord_evalGroup {m : ℕ} {L : CutLadder m} {x₀ xₘ : OsajdaGroup}
    (LW : LadderWalk L x₀ xₘ) :
    x₀ * osajdaPresentation.evalGroup (fullWord LW) = xₘ := by
  have hm := L.hm
  have h1 := fullWord_evalGroup_prefix LW (m - 1) (by omega)
  have hEq : prefixFlat (segWord LW) (m - 1 + 1) (by omega) = fullWord LW :=
    prefixFlat_eq_of_eq (segWord LW) (by omega) le_rfl (by omega)
  rw [hEq, LW.hend] at h1
  exact h1

/-- Every index `k < (fullWord LW).length` belongs to a unique segment `s : Fin m`. -/
theorem exists_seg_of_lt {m : ℕ} {L : CutLadder m} {x₀ xₘ : OsajdaGroup}
    (LW : LadderWalk L x₀ xₘ) (k : ℕ) (hk : k < (fullWord LW).length) :
    ∃ s : Fin m, segPos LW s.castSucc ≤ k ∧ k < segPos LW s.succ := by
  classical
  have hk' : k < segPos LW (Fin.last m) := by rwa [fullWord_length] at hk
  let S := (Finset.univ : Finset (Fin m)).filter fun s ↦ k < segPos LW s.succ
  have hSne : S.Nonempty := by
    refine ⟨⟨m - 1, by have := L.hm; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hEq : (⟨m - 1, by have := L.hm; omega⟩ : Fin m).succ = Fin.last m :=
      Fin.ext (by simp [Fin.last]; have := L.hm; omega)
    rwa [hEq]
  let s := S.min' hSne
  have hs_lt : k < segPos LW s.succ := (Finset.mem_filter.mp (S.min'_mem hSne)).2
  refine ⟨s, ?_, hs_lt⟩
  by_cases hs0 : s.val = 0
  · have hEq : s.castSucc = 0 := Fin.ext (by simp [hs0])
    rw [hEq, segPos_zero]; exact Nat.zero_le _
  · let sp : Fin m := ⟨s.val - 1, by omega⟩
    have hnot : sp ∉ S := fun hmem ↦ by
      have hle := S.min'_le sp hmem
      have : sp.val < s.val := by simp [sp]; omega
      exact absurd hle (not_le.mpr this)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    have hEq : sp.succ = s.castSucc := Fin.ext (by simp [sp]; omega)
    rwa [hEq] at hnot

private lemma relator_inter_coverDist {R₁ R₂ : RelatorTranslate} (hnsame : ¬ R₁.Same R₂)
    {u₁ v₁ : CoverVert (osajdaBaseGraph R₁.k)} {u₂ v₂ : CoverVert (osajdaBaseGraph R₂.k)}
    (hu : R₁.embed u₁ = R₂.embed u₂) (hv : R₁.embed v₁ = R₂.embed v₂) :
    ∃ (L : ℕ) (p : Fin (L + 1) → CoverVert (osajdaBaseGraph R₁.k)),
      L ≤ R₁.k + 2 ∧ IsGraphWalk (coverAdj (osajdaBaseGraph R₁.k)) p ∧
      p 0 = u₁ ∧ p (Fin.last L) = v₁ := by
  obtain ⟨w, hwy, hgeo⟩ := exists_cayleyGeodesic (R₁.embed u₁) (R₁.embed v₁)
  obtain ⟨p₁, hp₁, h10, h1L, hw1⟩ := osajda_relatorConvexHyp R₁ u₁ v₁ w hgeo hwy
  obtain ⟨p₂, hp₂, h20, h2L, hw2⟩ :=
    osajda_relatorConvexHyp R₂ u₂ v₂ w hgeo (by rwa [← hu, ← hv])
  have hred₁ : IsReducedWalk p₁ :=
    (osajdaPresentation.isReducedWalk_iff_isReducedWord (r := R₁.k) hp₁).mpr
      (hw1.symm ▸ hgeo.isReducedWord)
  have hred₂ : IsReducedWalk p₂ :=
    (osajdaPresentation.isReducedWalk_iff_isReducedWord (r := R₂.k) hp₂).mpr
      (hw2.symm ▸ hgeo.isReducedWord)
  have hlt : 48 * w.length <
      min (osajdaPresentation.girth R₁.k) (osajdaPresentation.girth R₂.k) := by
    by_contra hge; push Not at hge
    exact hnsame (RelatorTranslate.same_of_shared_reduced_walk hp₁ hp₂ hred₁ hred₂
      (hw1.trans hw2.symm) (by rw [h10, h20, hu]) hge)
  have hle : w.length ≤ R₁.k + 2 := by
    have hlt1 : 48 * w.length < osajdaPresentation.girth R₁.k :=
      lt_of_lt_of_le hlt (min_le_left _ _)
    have hg : osajdaPresentation.girth R₁.k = 2 * (24 * (R₁.k + 2)) + 1 := rfl
    rw [hg] at hlt1; omega
  exact ⟨w.length, p₁, hle, hp₁, h10, h1L⟩

private lemma cover_dist_endpoint_inRelatorCut {R : RelatorTranslate}
    {e : CayleyDirEdge}
    {a b u : CoverVert (osajdaBaseGraph R.k)} (hab : coverAdj (osajdaBaseGraph R.k) a b)
    (he : (R.embed a, osajdaCoverLbl R.k a b) = e)
    (hx : IsDirEdgeEndpoint e (R.embed u)) :
    ∃ (L : ℕ) (p : Fin (L + 1) → CoverVert (osajdaBaseGraph R.k)),
      L ≤ 1 ∧ IsGraphWalk (coverAdj (osajdaBaseGraph R.k)) p ∧
      p 0 = a ∧ p (Fin.last L) = u := by
  have hru_inj : Function.Injective R.embed := by
    intro x y hxy
    rw [RelatorTranslate.embed_def, RelatorTranslate.embed_def] at hxy
    exact osajda_relatorInjectiveHyp R.k R.v₀ (mul_left_cancel hxy)
  rcases hx with h1 | h2
  · have ha : u = a := hru_inj (h1.trans (congrArg Prod.fst he).symm)
    subst ha
    exact ⟨0, fun _ ↦ u, by omega, fun i ↦ Fin.elim0 i, rfl, rfl⟩
  · have hflip : (flipDirEdge e).1 = R.embed b := by
      rw [← he, flipDirEdge_fst, R.embed_step hab]
    have hb : u = b := hru_inj (h2.trans hflip)
    subst hb
    refine ⟨1, fun i ↦ if i.val = 0 then a else u, le_rfl, fun i ↦ ?_, rfl, rfl⟩
    have hi : i = 0 := Subsingleton.elim i 0; subst hi; exact hab

/-- **Automatic Segment Lower Bound**: every segment `s` of any `LadderWalk` realizing a minimal
`CutLadder` has length at least `22 * ((L.R s).k + 2)`. -/
theorem ladderWalk_seg_len_ge {m : ℕ} {L : CutLadder m} {x₀ xₘ : OsajdaGroup}
    (LW : LadderWalk L x₀ xₘ)
    (hx₀ : IsDirEdgeEndpoint (L.f 0) x₀) (hxₘ : IsDirEdgeEndpoint (L.f (Fin.last m)) xₘ)
    (s : Fin m) : 22 * ((L.R s).k + 2) ≤ LW.len s := by
  let Z := osajdaBaseGraph (L.R s).k
  rcases L.in_left s with ⟨a₁, b₁, h1, hc1, he1⟩
  rcases L.in_right s with ⟨a₂, b₂, h2, hc2, he2⟩
  have hdiff : a₁ ≠ a₂ ∧ a₁ ≠ b₂ := by
    constructor
    · intro heq; subst heq
      have hproj : b₁.val.1 = b₂.val.1 := by
        rcases (Z.edgeOf_eq_iff h1.1 h2.1).mp (hc1.trans hc2.symm) with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact False.elim (Z.irrefl a₁.val.1 (h ▸ h2.1))
      have hb : b₁ = b₂ := coverAdj_unique_of_proj_eq h1 h2 hproj
      subst hb
      exact L.step_ne s (Or.inl (he1.symm.trans he2))
    · intro heq; subst heq
      have hproj : b₁.val.1 = a₂.val.1 := by
        rcases (Z.edgeOf_eq_iff h1.1 h2.1).mp (hc1.trans hc2.symm) with ⟨h, _⟩ | ⟨_, h⟩
        · exact False.elim (Z.irrefl a₁.val.1 (h.symm ▸ h2.1))
        · exact h
      have hb : b₁ = a₂ := coverAdj_unique_of_proj_eq h1 (coverAdj_symm Z h2) hproj
      subst hb
      have hflip : L.f s.castSucc = flipDirEdge (L.f s.succ) := by
        rw [← he1, ← he2]
        refine Prod.ext ?_ ?_
        · rw [flipDirEdge_fst, (L.R s).embed_step h2]
        · rw [flipDirEdge_snd]
          exact osajdaPresentation.lbl_symm (L.R s).k _ _ h2
      exact L.step_ne s (Or.inr hflip)
  have hleft : ∃ (LL : ℕ) (pL : Fin (LL + 1) → CoverVert Z),
      LL ≤ (L.R s).k + 2 ∧ IsGraphWalk (coverAdj Z) pL ∧
      pL 0 = a₁ ∧ pL (Fin.last LL) = LW.q s 0 := by
    by_cases hs0 : s.val = 0
    · have hsEq : s = ⟨0, by have := L.hm; omega⟩ := Fin.ext hs0
      have hcast0 : s.castSucc = 0 := Fin.ext (by simp [hs0])
      have hu : IsDirEdgeEndpoint (L.f s.castSucc) ((L.R s).embed (LW.q s 0)) := by
        rw [hcast0, show (L.R s).embed (LW.q s 0) = x₀ by rw [hsEq]; exact LW.hstart]
        exact hx₀
      obtain ⟨LL, pL, hLL, hpL, h0, hL⟩ := cover_dist_endpoint_inRelatorCut h1 he1 hu
      exact ⟨LL, pL, by omega, hpL, h0, hL⟩
    · let sp : Fin m := ⟨s.val - 1, by omega⟩
      have hnsame : ¬ (L.R s).Same (L.R sp) := fun h ↦
        L.adj_not_same (s.val - 1) (by omega)
          (by simpa [sp, show s.val - 1 + 1 = s.val by omega] using h.symm)
      have hsp_eq : sp.succ = s.castSucc := Fin.ext (by simp [sp]; omega)
      rcases hsp_eq ▸ L.in_right sp with ⟨a₁', _, _, _, he1'⟩
      have ha_eq : (L.R s).embed a₁ = (L.R sp).embed a₁' :=
        (congrArg Prod.fst he1).trans (congrArg Prod.fst he1').symm
      have hq_eq : (L.R s).embed (LW.q s 0) = (L.R sp).embed (LW.q sp (Fin.last _)) := by
        have hj := LW.hjoin (s.val - 1) (by omega)
        have hEq : (⟨s.val - 1 + 1, by omega⟩ : Fin m) = s := Fin.ext (by simp; omega)
        rw [hEq] at hj; exact hj.symm
      exact relator_inter_coverDist hnsame ha_eq hq_eq
  have hright : ∃ (LR : ℕ) (pR : Fin (LR + 1) → CoverVert Z),
      LR ≤ (L.R s).k + 2 ∧ IsGraphWalk (coverAdj Z) pR ∧
      pR 0 = LW.q s (Fin.last _) ∧ pR (Fin.last LR) = a₂ := by
    by_cases hsm : s.val + 1 = m
    · have hsEq : s = ⟨m - 1, by have := L.hm; omega⟩ := Fin.ext (show s.val = m - 1 by omega)
      have hsuccM : s.succ = Fin.last m := Fin.ext (by simp [Fin.last, hsm])
      have hu : IsDirEdgeEndpoint (L.f s.succ) ((L.R s).embed (LW.q s (Fin.last _))) := by
        rw [hsuccM, show (L.R s).embed (LW.q s (Fin.last _)) = xₘ by rw [hsEq]; exact LW.hend]
        exact hxₘ
      obtain ⟨LR, pR, hLR, hpR, h0, hL⟩ := cover_dist_endpoint_inRelatorCut h2 he2 hu
      refine ⟨LR, walkRev pR, by omega,
        isGraphWalk_walkRev (fun _ _ h ↦ coverAdj_symm Z h) hpR, ?_, ?_⟩
      · rw [walkRev_apply]; simpa [Fin.last] using hL
      · rw [walkRev_apply]; simpa [Fin.last] using h0
    · let sn : Fin m := ⟨s.val + 1, by omega⟩
      have hnsame : ¬ (L.R s).Same (L.R sn) := L.adj_not_same s.val (by omega)
      have hsn_eq : sn.castSucc = s.succ := Fin.ext (by simp [sn])
      rcases hsn_eq ▸ L.in_left sn with ⟨a₂', _, _, _, he2'⟩
      have ha_eq : (L.R s).embed a₂ = (L.R sn).embed a₂' :=
        (congrArg Prod.fst he2).trans (congrArg Prod.fst he2').symm
      have hq_eq : (L.R s).embed (LW.q s (Fin.last _)) = (L.R sn).embed (LW.q sn 0) :=
        LW.hjoin s.val (by omega)
      exact relator_inter_coverDist hnsame hq_eq ha_eq
  obtain ⟨LL, pL, hLL, hpL, hL0, hLLast⟩ := hleft
  obtain ⟨LR, pR, hLR, hpR, hR0, hRLast⟩ := hright
  let p12 := walkAppend pL (LW.q s)
  have hp12 : IsGraphWalk (coverAdj Z) p12 := isGraphWalk_walkAppend hpL (LW.hq s) hLLast
  have hm12 : p12 (Fin.last (LL + LW.len s)) = pR 0 :=
    (walkAppend_last pL (LW.q s) hLLast).trans hR0.symm
  let pAll := walkAppend p12 pR
  have hpAll : IsGraphWalk (coverAdj Z) pAll := isGraphWalk_walkAppend hp12 hpR hm12
  have h0All : pAll 0 = a₁ := by
    have h01 : pAll 0 = p12 0 := walkAppend_left p12 pR 0 (Nat.zero_le _)
    have h02 : p12 0 = pL 0 := walkAppend_left pL (LW.q s) 0 (Nat.zero_le _)
    rw [h01, h02, hL0]
  have hLAll : pAll (Fin.last _) = a₂ := (walkAppend_last p12 pR hm12).trans hRLast
  have hdist := cover_cut_dist_ge Z h1 h2 (hc1.trans hc2.symm) hdiff pAll hpAll h0All hLAll
  rw [osajdaGirthParam_def] at hdist
  omega

/-- Every minimal `CutLadder m` admits a `LadderWalk` realization between endpoints `x₀, xₘ`. -/
theorem exists_ladderWalk {m : ℕ} (L : CutLadder m) {x₀ xₘ : OsajdaGroup}
    (hx₀ : IsDirEdgeEndpoint (L.f 0) x₀) (hxₘ : IsDirEdgeEndpoint (L.f (Fin.last m)) xₘ) :
    Nonempty (LadderWalk L x₀ xₘ) := by
  let z : Fin (m + 1) → OsajdaGroup := fun i ↦
    if i.val = 0 then x₀ else if i.val = m then xₘ else (L.f i).1
  have hz_end : ∀ i : Fin (m + 1), IsDirEdgeEndpoint (L.f i) (z i) := fun i ↦ by
    dsimp only [z]
    split_ifs with h0 hm
    · have : i = 0 := Fin.ext h0; subst this; exact hx₀
    · have : i = Fin.last m := Fin.ext (by simp [Fin.last, hm]); subst this; exact hxₘ
    · exact isDirEdgeEndpoint_fst _
  have hpt : ∀ (R : RelatorTranslate) (c : BipartiteEdge (osajdaBaseGraph R.k))
      (e : CayleyDirEdge) (x : OsajdaGroup),
      InRelatorCut R c e → IsDirEdgeEndpoint e x →
      ∃ u : CoverVert (osajdaBaseGraph R.k), R.embed u = x := by
    intro R c e x ⟨a, b, hab, _, he⟩ hx
    rcases hx with rfl | rfl
    · exact ⟨a, congrArg Prod.fst he⟩
    · exact ⟨b, by rw [← he, flipDirEdge_fst, R.embed_step hab]⟩
  have hseg : ∀ s : Fin m, ∃ (len : ℕ) (q : Fin (len + 1) → CoverVert (osajdaBaseGraph (L.R s).k)),
      IsGraphWalk (coverAdj (osajdaBaseGraph (L.R s).k)) q ∧
      (L.R s).embed (q 0) = z s.castSucc ∧
      (L.R s).embed (q (Fin.last len)) = z s.succ := fun s ↦ by
    obtain ⟨u, hu⟩ := hpt (L.R s) (L.c s) (L.f s.castSucc) (z s.castSucc)
      (L.in_left s) (hz_end s.castSucc)
    obtain ⟨v, hv⟩ := hpt (L.R s) (L.c s) (L.f s.succ) (z s.succ)
      (L.in_right s) (hz_end s.succ)
    obtain ⟨len, q, hq, hq0, hqL⟩ :=
      exists_walk_of_reflTransGen (coverAdj_connected (osajdaBaseGraph (L.R s).k) u v)
    exact ⟨len, q, hq, hq0.symm ▸ hu, hqL.symm ▸ hv⟩
  refine ⟨⟨fun s ↦ (hseg s).choose, fun s ↦ (hseg s).choose_spec.choose,
    fun s ↦ (hseg s).choose_spec.choose_spec.1, ?_, ?_, fun i hi ↦ ?_⟩⟩
  · have h1 := (hseg ⟨0, by have := L.hm; omega⟩).choose_spec.choose_spec.2.1
    simpa [z] using h1
  · have h1 := (hseg ⟨m - 1, by have := L.hm; omega⟩).choose_spec.choose_spec.2.2
    have hlast : (⟨m - 1, by have := L.hm; omega⟩ : Fin m).succ = Fin.last m :=
      Fin.ext (by simp [Fin.last]; have := L.hm; omega)
    have hm0 : m ≠ 0 := by have := L.hm; omega
    exact h1.trans (by rw [hlast]; simp [z, Fin.last, hm0])
  · have h1 := (hseg ⟨i, by omega⟩).choose_spec.choose_spec.2.2
    have h2 := (hseg ⟨i + 1, hi⟩).choose_spec.choose_spec.2.1
    have hidx : (⟨i, by omega⟩ : Fin m).succ = (⟨i + 1, hi⟩ : Fin m).castSucc :=
      Fin.ext (by simp)
    rw [h1, h2, hidx]

end LadderWalkDef

section LadderSplicingAndReduction

private lemma prefixFlat_congr {m : ℕ} {f g : Fin m → List (OsajdaAlpha × Bool)}
    (k : ℕ) (hk : k ≤ m) (hfg : ∀ s : Fin m, s.val < k → f s = g s) :
    prefixFlat f k hk = prefixFlat g k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [prefixFlat]
    rw [ih (by omega) fun s hs ↦ hfg s (by omega), hfg ⟨k, by omega⟩ (by simp)]

private lemma ladderWalk_replace_seg {m : ℕ} {L : CutLadder m} {x₀ xₘ : OsajdaGroup}
    (LW : LadderWalk L x₀ xₘ) (s₀ : Fin m) {len' : ℕ}
    (q' : Fin (len' + 1) → CoverVert (osajdaBaseGraph (L.R s₀).k))
    (hq' : IsGraphWalk (coverAdj (osajdaBaseGraph (L.R s₀).k)) q')
    (h0 : q' 0 = LW.q s₀ 0) (hL : q' (Fin.last len') = LW.q s₀ (Fin.last (LW.len s₀))) :
    ∃ LW' : LadderWalk L x₀ xₘ,
      fullWord LW' = (fullWord LW).take (segPos LW s₀.castSucc) ++
        walkWord (osajdaCoverLbl (L.R s₀).k) q' ++
        (fullWord LW).drop (segPos LW s₀.succ) := by
  let lenNew : Fin m → ℕ := fun s ↦ if s = s₀ then len' else LW.len s
  let qNew : ∀ s : Fin m, Fin (lenNew s + 1) → CoverVert (osajdaBaseGraph (L.R s).k) :=
    fun s i ↦ if h : s = s₀ then
      h ▸ q' ⟨i.val, by have hi := i.isLt; simp only [lenNew, h, ↓reduceIte] at hi; exact hi⟩
    else
      LW.q s ⟨i.val, by have hi := i.isLt; simp only [lenNew, h, ↓reduceIte] at hi; exact hi⟩
  have hqNew_0 : ∀ s : Fin m, qNew s 0 = LW.q s 0 := fun s ↦ by
    dsimp only [qNew]
    by_cases h : s = s₀
    · subst h; simp only [↓reduceDIte]; exact h0
    · simp only [h, ↓reduceDIte]; rfl
  have hqNew_L : ∀ s : Fin m, qNew s (Fin.last (lenNew s)) = LW.q s (Fin.last (LW.len s)) :=
    fun s ↦ by
      dsimp only [qNew]
      by_cases h : s = s₀
      · subst h
        simp only [↓reduceDIte]
        have hidx : (⟨(Fin.last (lenNew s)).val, by simp [lenNew]⟩ : Fin (len' + 1)) =
            Fin.last len' := Fin.ext (by simp [lenNew, Fin.last])
        rw [hidx]; exact hL
      · simp only [h, ↓reduceDIte]
        congr 1; exact Fin.ext (by simp [lenNew, h, Fin.last])
  let LW' : LadderWalk L x₀ xₘ := {
    len := lenNew
    q := qNew
    hq := fun s i ↦ by
      dsimp only [qNew]
      by_cases h : s = s₀
      · subst h
        simp only [↓reduceDIte]
        exact hq' ⟨i.val, by have hi := i.isLt; simp only [lenNew, ↓reduceIte] at hi; exact hi⟩
      · simp only [h, ↓reduceDIte]
        exact LW.hq s ⟨i.val, by
          have hi := i.isLt; simp only [lenNew, h, ↓reduceIte] at hi; exact hi⟩
    hstart := by rw [hqNew_0]; exact LW.hstart
    hend := by rw [hqNew_L]; exact LW.hend
    hjoin := fun i hi ↦ by rw [hqNew_L, hqNew_0]; exact LW.hjoin i hi }
  have hseg_eq : ∀ s : Fin m, s ≠ s₀ → segWord LW' s = segWord LW s := fun s hne ↦ by
    refine List.ext_getElem (by simp [LW', lenNew, hne]) fun j hj _ ↦ ?_
    simp only [segWord, walkWord_def, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    simp only [LW', qNew, hne, ↓reduceDIte]; rfl
  have hseg_s0 : segWord LW' s₀ = walkWord (osajdaCoverLbl (L.R s₀).k) q' := by
    refine List.ext_getElem (by rw [segWord_length, walkWord_length]; simp [LW', lenNew])
      fun j hj _ ↦ ?_
    simp only [segWord, walkWord_def, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    simp only [LW', qNew, ↓reduceDIte]; rfl
  have hprefix_after : ∀ (k : ℕ) (hk : k ≤ m), s₀.val < k →
      prefixFlat (segWord LW') k hk =
        prefixFlat (segWord LW) s₀.val (by omega) ++ walkWord (osajdaCoverLbl (L.R s₀).k) q' ++
          (prefixFlat (segWord LW) k hk).drop (segPos LW s₀.succ) := by
    intro k
    induction k with
    | zero => intro _ hlt; omega
    | succ k ih =>
      intro hk hlt
      by_cases hEq : k = s₀.val
      · subst hEq
        have hsEq : (⟨s₀.val, by omega⟩ : Fin m) = s₀ := rfl
        have hlen_succ : (prefixFlat (segWord LW) (s₀.val + 1) hk).length = segPos LW s₀.succ :=
          prefixFlat_length LW (s₀.val + 1) hk
        rw [List.drop_eq_nil_of_le (le_of_eq hlen_succ), List.append_nil]
        simp only [prefixFlat, hsEq, hseg_s0]
        rw [prefixFlat_congr s₀.val (by omega) fun s hs ↦ hseg_eq s (fun h ↦ by subst h; omega)]
      · simp only [prefixFlat]
        rw [ih (by omega) (by omega),
          hseg_eq ⟨k, by omega⟩ (fun h ↦ hEq (congrArg Fin.val h))]
        have hle : segPos LW s₀.succ ≤ (prefixFlat (segWord LW) k (by omega)).length := by
          rw [prefixFlat_length LW k (by omega)]
          exact segPos_mono LW (by simp; omega)
        rw [List.drop_append_of_le_length hle, List.append_assoc, List.append_assoc]
  refine ⟨LW', ?_⟩
  have hfull := hprefix_after m le_rfl s₀.isLt
  rw [show prefixFlat (segWord LW') m le_rfl = fullWord LW' from rfl,
    show prefixFlat (segWord LW) m le_rfl = fullWord LW from rfl,
    ← fullWord_take_segPos LW s₀.val (by omega)] at hfull
  exact hfull

/-- Replace edge `j` of segment `s₀` in a `LadderWalk` by a cover walk `qRep` with matching
endpoints, updating `fullWord` by replacing that single letter with `walkWord qRep`. -/
theorem ladderWalk_splice_edge {m : ℕ} {L : CutLadder m} {x₀ xₘ : OsajdaGroup}
    (LW : LadderWalk L x₀ xₘ) (s₀ : Fin m) (j : ℕ) (hj : j < LW.len s₀) {M : ℕ}
    (qRep : Fin (M + 1) → CoverVert (osajdaBaseGraph (L.R s₀).k))
    (hqRep : IsGraphWalk (coverAdj (osajdaBaseGraph (L.R s₀).k)) qRep)
    (h0 : qRep 0 = LW.q s₀ ⟨j, by omega⟩) (hM : qRep (Fin.last M) = LW.q s₀ ⟨j + 1, by omega⟩) :
    ∃ LW' : LadderWalk L x₀ xₘ,
      fullWord LW' = (fullWord LW).take (segPos LW s₀.castSucc + j) ++
        walkWord (osajdaCoverLbl (L.R s₀).k) qRep ++
        (fullWord LW).drop (segPos LW s₀.castSucc + j + 1) := by
  obtain ⟨q', hq', hq'0, hq'L, hq'wd⟩ :=
    walk_splice_edge osajdaPresentation (LW.q s₀) (LW.hq s₀) j hj qRep hqRep h0 hM
  have hq'wd' : walkWord (osajdaCoverLbl (L.R s₀).k) q' =
      (segWord LW s₀).take j ++ walkWord (osajdaCoverLbl (L.R s₀).k) qRep ++
        (segWord LW s₀).drop (j + 1) := hq'wd
  obtain ⟨LW', hfull'⟩ := ladderWalk_replace_seg LW s₀ q' hq' hq'0 hq'L
  refine ⟨LW', ?_⟩
  have htake_j : (fullWord LW).take (segPos LW s₀.castSucc + j) =
      (fullWord LW).take (segPos LW s₀.castSucc) ++ (segWord LW s₀).take j := by
    rw [List.take_add, ← fullWord_slice_seg LW s₀, List.take_take, Nat.min_eq_left (by omega)]
  have hdrop_j : (fullWord LW).drop (segPos LW s₀.castSucc + j + 1) =
      (segWord LW s₀).drop (j + 1) ++ (fullWord LW).drop (segPos LW s₀.succ) := by
    have hsplit : (fullWord LW).drop (segPos LW s₀.castSucc) =
        segWord LW s₀ ++ (fullWord LW).drop (segPos LW s₀.succ) := by
      rw [← fullWord_slice_seg LW s₀, segPos_succ LW s₀, ← List.drop_drop, List.take_append_drop]
    rw [show segPos LW s₀.castSucc + j + 1 = segPos LW s₀.castSucc + (j + 1) by omega,
      ← List.drop_drop, hsplit, List.drop_append_of_le_length (by rw [segWord_length]; omega)]
  rw [hfull', hq'wd', htake_j, hdrop_j]
  simp only [List.append_assoc]

private lemma ladderWalk_trim_junction {m : ℕ} {L : CutLadder m} {x₀ xₘ : OsajdaGroup}
    (LW : LadderWalk L x₀ xₘ) (i : ℕ) (hi : i + 1 < m)
    (h1 : 1 ≤ LW.len ⟨i, by omega⟩) (h2 : 1 ≤ LW.len ⟨i + 1, hi⟩)
    (hflip : (segWord LW ⟨i + 1, hi⟩)[0]'(by rw [segWord_length]; omega) =
      flipLetter ((segWord LW ⟨i, by omega⟩)[LW.len ⟨i, by omega⟩ - 1]'(by
        rw [segWord_length]; omega))) :
    ∃ LW' : LadderWalk L x₀ xₘ,
      (fullWord LW').length + 2 = (fullWord LW).length ∧
      evalWord (fullWord LW') = evalWord (fullWord LW) := by
  let s₁ : Fin m := ⟨i, by omega⟩
  let s₂ : Fin m := ⟨i + 1, hi⟩
  have h1' : 1 ≤ LW.len s₁ := h1
  have h2' : 1 ≤ LW.len s₂ := h2
  let q₁' := walkSub (LW.q s₁) 0 (LW.len s₁ - 1) (by omega)
  let q₂' := walkSub (LW.q s₂) 1 (LW.len s₂ - 1) (by omega)
  have hq₁' : IsGraphWalk (coverAdj (osajdaBaseGraph (L.R s₁).k)) q₁' :=
    isGraphWalk_walkSub (LW.hq s₁) 0 (LW.len s₁ - 1) (by omega)
  have hq₂' : IsGraphWalk (coverAdj (osajdaBaseGraph (L.R s₂).k)) q₂' :=
    isGraphWalk_walkSub (LW.hq s₂) 1 (LW.len s₂ - 1) (by omega)
  have hjoin_new : (L.R s₁).embed (q₁' (Fin.last (LW.len s₁ - 1))) = (L.R s₂).embed (q₂' 0) := by
    have hstep1 := (L.R s₁).embed_step (LW.hq s₁ ⟨LW.len s₁ - 1, by omega⟩)
    have hstep2 := (L.R s₂).embed_step (LW.hq s₂ ⟨0, by omega⟩)
    have hv1_end : LW.q s₁ (⟨LW.len s₁ - 1, by omega⟩ : Fin (LW.len s₁)).succ =
        LW.q s₁ (Fin.last (LW.len s₁)) := by congr 1; exact Fin.ext (by simp [Fin.last]; omega)
    have hv1_pre : LW.q s₁ (⟨LW.len s₁ - 1, by omega⟩ : Fin (LW.len s₁)).castSucc =
        q₁' (Fin.last (LW.len s₁ - 1)) := by
      dsimp only [q₁']; rw [walkSub_apply]; congr 1; exact Fin.ext (by simp [Fin.last])
    have hv2_start : LW.q s₂ (⟨0, by omega⟩ : Fin (LW.len s₂)).castSucc = LW.q s₂ 0 := rfl
    have hv2_next : LW.q s₂ (⟨0, by omega⟩ : Fin (LW.len s₂)).succ = q₂' 0 := by
      dsimp only [q₂']; rw [walkSub_apply]; congr 1
    have hlbl1 : osajdaCoverLbl (L.R s₁).k (q₁' (Fin.last (LW.len s₁ - 1)))
        (LW.q s₁ (Fin.last (LW.len s₁))) =
        (segWord LW s₁)[LW.len s₁ - 1]'(by rw [segWord_length]; omega) := by
      simp only [segWord, walkWord_def, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      rw [hv1_pre, hv1_end]
    have hlbl2 : osajdaCoverLbl (L.R s₂).k (LW.q s₂ 0) (q₂' 0) =
        (segWord LW s₂)[0]'(by rw [segWord_length]; omega) := by
      simp only [segWord, walkWord_def, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      rw [hv2_start, hv2_next]
    have hfl0 : (segWord LW s₂)[0]'(by rw [segWord_length]; omega) =
        flipLetter ((segWord LW s₁)[LW.len s₁ - 1]'(by rw [segWord_length]; omega)) := hflip
    have hj0 : (L.R s₁).embed (LW.q s₁ (Fin.last (LW.len s₁))) =
        (L.R s₂).embed (LW.q s₂ 0) := LW.hjoin i hi
    rw [hv1_pre, hv1_end, hlbl1] at hstep1
    rw [hv2_start, hv2_next, hlbl2, hfl0, evalLetter_flipLetter, map_inv] at hstep2
    rw [← hj0, hstep1, mul_assoc, mul_inv_cancel, mul_one] at hstep2
    exact hstep2.symm
  have hs_ne : s₁ ≠ s₂ := fun h ↦ by
    have := congrArg Fin.val h; dsimp only [s₁, s₂] at this; omega
  let lenNew : Fin m → ℕ :=
    fun s ↦ if s = s₁ then LW.len s₁ - 1 else if s = s₂ then LW.len s₂ - 1 else LW.len s
  let qNew : ∀ s : Fin m, Fin (lenNew s + 1) → CoverVert (osajdaBaseGraph (L.R s).k) :=
    fun s j ↦ if ha : s = s₁ then
      ha ▸ q₁' ⟨j.val, by have hj := j.isLt; simp only [lenNew, ha, ↓reduceIte] at hj; exact hj⟩
    else if hb : s = s₂ then
      hb ▸ q₂' ⟨j.val, by
        have hj := j.isLt; simp only [lenNew, ha, ↓reduceIte] at hj
        simp only [hb, ↓reduceIte] at hj; exact hj⟩
    else
      LW.q s ⟨j.val, by have hj := j.isLt; simp only [lenNew, ha, hb, ↓reduceIte] at hj; exact hj⟩
  have hqNew_0_ne2 : ∀ s : Fin m, s ≠ s₂ → qNew s 0 = LW.q s 0 := fun s hs2 ↦ by
    dsimp only [qNew]
    by_cases ha : s = s₁
    · subst ha; simp only [↓reduceDIte]; dsimp only [q₁']; rw [walkSub_apply]; rfl
    · simp only [ha, hs2, ↓reduceDIte]; rfl
  have hqNew_L_ne1 : ∀ s : Fin m, s ≠ s₁ →
      qNew s (Fin.last (lenNew s)) = LW.q s (Fin.last (LW.len s)) := fun s hs1 ↦ by
    dsimp only [qNew]
    by_cases hb : s = s₂
    · subst hb
      simp only [hs1, ↓reduceDIte]
      dsimp only [q₂']; rw [walkSub_apply]; congr 1
      exact Fin.ext (by simp [lenNew, hs1, Fin.last]; omega)
    · simp only [hs1, hb, ↓reduceDIte]
      congr 1; exact Fin.ext (by simp [lenNew, hs1, hb, Fin.last])
  let LW' : LadderWalk L x₀ xₘ := {
    len := lenNew
    q := qNew
    hq := fun s j ↦ by
      dsimp only [qNew]
      by_cases ha : s = s₁
      · subst ha; simp only [↓reduceDIte]
        exact hq₁' ⟨j.val, by have hj := j.isLt; simp only [lenNew, ↓reduceIte] at hj; exact hj⟩
      · by_cases hb : s = s₂
        · subst hb; simp only [ha, ↓reduceDIte]
          exact hq₂' ⟨j.val, by
            have hj := j.isLt; simp only [lenNew, ha, ↓reduceIte] at hj; exact hj⟩
        · simp only [ha, hb, ↓reduceDIte]
          exact LW.hq s ⟨j.val, by
            have hj := j.isLt; simp only [lenNew, ha, hb, ↓reduceIte] at hj; exact hj⟩
    hstart := by
      have hne2 : (⟨0, by have := L.hm; omega⟩ : Fin m) ≠ s₂ := fun h ↦ by
        have := congrArg Fin.val h; dsimp only [s₂] at this; omega
      rw [hqNew_0_ne2 _ hne2]; exact LW.hstart
    hend := by
      have hne1 : (⟨m - 1, by have := L.hm; omega⟩ : Fin m) ≠ s₁ := fun h ↦ by
        have := congrArg Fin.val h; dsimp only [s₁] at this; omega
      rw [hqNew_L_ne1 _ hne1]; exact LW.hend
    hjoin := fun k hk ↦ by
      by_cases hki : k = i
      · subst hki
        have hEnd1 : qNew s₁ (Fin.last (lenNew s₁)) = q₁' (Fin.last (LW.len s₁ - 1)) := by
          dsimp only [qNew]; simp only [↓reduceDIte]
          congr 1; exact Fin.ext (by simp [lenNew, Fin.last])
        have hStart2 : qNew s₂ 0 = q₂' 0 := by
          dsimp only [qNew]; simp only [hs_ne.symm, ↓reduceDIte]; rfl
        change (L.R s₁).embed (qNew s₁ (Fin.last (lenNew s₁))) = (L.R s₂).embed (qNew s₂ 0)
        rw [hEnd1, hStart2]; exact hjoin_new
      · have hne1 : (⟨k, by omega⟩ : Fin m) ≠ s₁ := fun h ↦ hki (congrArg Fin.val h)
        have hne2 : (⟨k + 1, hk⟩ : Fin m) ≠ s₂ := fun h ↦ by
          have := congrArg Fin.val h; dsimp only [s₂] at this; omega
        rw [hqNew_L_ne1 _ hne1, hqNew_0_ne2 _ hne2]
        exact LW.hjoin k hk }
  have hseg1 : segWord LW' s₁ = (segWord LW s₁).take (LW.len s₁ - 1) := by
    have heq : segWord LW' s₁ = walkWord (osajdaCoverLbl (L.R s₁).k) q₁' := by
      refine List.ext_getElem (by rw [segWord_length, walkWord_length]; simp [LW', lenNew])
        fun j hj _ ↦ ?_
      simp only [segWord, walkWord_def, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      simp only [LW', qNew, ↓reduceDIte]; rfl
    rw [heq, walkWord_walkSub_eq]; rfl
  have hseg2 : segWord LW' s₂ = (segWord LW s₂).drop 1 := by
    have heq : segWord LW' s₂ = walkWord (osajdaCoverLbl (L.R s₂).k) q₂' := by
      refine List.ext_getElem
        (by rw [segWord_length, walkWord_length]; simp [LW', lenNew, hs_ne.symm])
        fun j hj _ ↦ ?_
      simp only [segWord, walkWord_def, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      simp only [LW', qNew, hs_ne.symm, ↓reduceDIte]; rfl
    have hle2 : ((walkWord (osajdaCoverLbl (L.R s₂).k) (LW.q s₂)).drop 1).length ≤
        LW.len s₂ - 1 := by
      rw [List.length_drop, walkWord_length]
    rw [heq, walkWord_walkSub_eq, List.take_of_length_le hle2]
    rfl
  have hseg_oth : ∀ s : Fin m, s ≠ s₁ → s ≠ s₂ → segWord LW' s = segWord LW s := fun s ha hb ↦ by
    refine List.ext_getElem (by simp [LW', lenNew, ha, hb]) fun j hj _ ↦ ?_
    simp only [segWord, walkWord_def, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    simp only [LW', qNew, ha, hb, ↓reduceDIte]; rfl
  have hlen_pair : ∀ k : ℕ, (hk : k ≤ m) → i + 2 ≤ k →
      (prefixFlat (segWord LW') k hk).length + 2 = (prefixFlat (segWord LW) k hk).length ∧
      evalWord (prefixFlat (segWord LW') k hk) = evalWord (prefixFlat (segWord LW) k hk) := by
    intro k
    induction k with
    | zero => intro _ hge; omega
    | succ k ih =>
      intro hk hge
      by_cases hEq : k = i + 1
      · subst hEq
        have hpre := prefixFlat_congr (f := segWord LW') (g := segWord LW) i (by omega)
          fun s hs ↦ hseg_oth s
            (fun h ↦ by have := congrArg Fin.val h; dsimp only [s₁] at this; omega)
            (fun h ↦ by have := congrArg Fin.val h; dsimp only [s₂] at this; omega)
        simp only [prefixFlat, hpre, show (⟨i, by omega⟩ : Fin m) = s₁ from rfl,
          show (⟨i + 1, hk⟩ : Fin m) = s₂ from rfl, hseg1, hseg2]
        constructor
        · simp only [List.length_append, List.length_take, List.length_drop, segWord_length]
          omega
        · have hsp1 : segWord LW s₁ = (segWord LW s₁).take (LW.len s₁ - 1) ++
              [(segWord LW s₁)[LW.len s₁ - 1]'(by rw [segWord_length]; omega)] := by
            refine List.ext_getElem (by simp [segWord_length]; omega) fun t ht _ ↦ ?_
            by_cases ht1 : t < LW.len s₁ - 1
            · rw [List.getElem_append_left (by simp [segWord_length]; omega), List.getElem_take]
            · have ht2 : t = LW.len s₁ - 1 := by simp [segWord_length] at ht; omega
              subst ht2
              rw [List.getElem_append_right (by simp [segWord_length])]
              simp [segWord_length]
          have hsp2 : segWord LW s₂ = [(segWord LW s₂)[0]'(by rw [segWord_length]; omega)] ++
              (segWord LW s₂).drop 1 := by
            refine List.ext_getElem (by simp [segWord_length]; omega) fun t ht _ ↦ ?_
            rcases t with _ | t <;> simp
          have hfl : (segWord LW s₂)[0]'(by rw [segWord_length]; omega) =
              flipLetter ((segWord LW s₁)[LW.len s₁ - 1]'(by rw [segWord_length]; omega)) := hflip
          conv_rhs => rw [hsp1, hsp2]
          simp only [evalWord_append, evalWord_singleton, hfl, evalLetter_flipLetter]
          group
      · obtain ⟨ihL, ihE⟩ := ih (by omega) (by omega)
        have hne1 : (⟨k, by omega⟩ : Fin m) ≠ s₁ := fun h ↦ by
          have := congrArg Fin.val h; dsimp only [s₁] at this; omega
        have hne2 : (⟨k, by omega⟩ : Fin m) ≠ s₂ := fun h ↦ by
          have := congrArg Fin.val h; dsimp only [s₂] at this; omega
        simp only [prefixFlat, hseg_oth ⟨k, by omega⟩ hne1 hne2, List.length_append,
          evalWord_append]
        exact ⟨by omega, by rw [ihE]⟩
  exact ⟨LW', hlen_pair m le_rfl (by omega)⟩

/-- Free reduction of any `LadderWalk`: produces a `LadderWalk` with freely reduced `fullWord`
and identical `FreeGroup` evaluation. -/
theorem ladderWalk_reduce {m : ℕ} {L : CutLadder m} {x₀ xₘ : OsajdaGroup}
    (hx₀ : IsDirEdgeEndpoint (L.f 0) x₀) (hxₘ : IsDirEdgeEndpoint (L.f (Fin.last m)) xₘ)
    (LW : LadderWalk L x₀ xₘ) :
    ∃ LW' : LadderWalk L x₀ xₘ,
      IsReducedWord (fullWord LW') ∧ evalWord (fullWord LW') = evalWord (fullWord LW) := by
  have haux : ∀ (n : ℕ) (LW : LadderWalk L x₀ xₘ), (fullWord LW).length = n →
      ∃ LW' : LadderWalk L x₀ xₘ,
        IsReducedWord (fullWord LW') ∧ evalWord (fullWord LW') = evalWord (fullWord LW) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro LW hlen
      by_cases hred : IsReducedWord (fullWord LW)
      · exact ⟨LW, hred, rfl⟩
      · rw [isReducedWord_def] at hred; push Not at hred
        rcases hred with ⟨k, hk, hflip⟩
        obtain ⟨s, hsk1, hsk2⟩ := exists_seg_of_lt LW k (by omega)
        by_cases hsame : k + 1 < segPos LW s.succ
        · let j := k - segPos LW s.castSucc
          have hj : j + 2 ≤ LW.len s := by have := segPos_succ LW s; omega
          have hj_eq1 : segPos LW s.castSucc + j = k := by omega
          have hj_eq2 : segPos LW s.castSucc + (j + 1) = k + 1 := by omega
          have hlbl_eq : osajdaCoverLbl (L.R s).k (LW.q s ⟨j + 1, by omega⟩)
              (LW.q s ⟨j + 2, by omega⟩) =
              osajdaCoverLbl (L.R s).k (LW.q s ⟨j + 1, by omega⟩) (LW.q s ⟨j, by omega⟩) := by
            have hg1 := fullWord_getElem_seg LW s j (by omega)
            have hg2 := fullWord_getElem_seg LW s (j + 1) (by omega)
            have h1 : (segWord LW s)[j]'(by rw [segWord_length]; omega) =
                osajdaCoverLbl (L.R s).k (LW.q s ⟨j, by omega⟩) (LW.q s ⟨j + 1, by omega⟩) := by
              simp only [segWord, walkWord_def, List.getElem_map, List.getElem_finRange,
                Fin.cast_mk]
              rfl
            have h2 : (segWord LW s)[j + 1]'(by rw [segWord_length]; omega) =
                osajdaCoverLbl (L.R s).k (LW.q s ⟨j + 1, by omega⟩) (LW.q s ⟨j + 2, by omega⟩) := by
              simp only [segWord, walkWord_def, List.getElem_map, List.getElem_finRange,
                Fin.cast_mk]
              rfl
            have hf' : (segWord LW s)[j + 1]'(by rw [segWord_length]; omega) =
                flipLetter ((segWord LW s)[j]'(by rw [segWord_length]; omega)) := by
              rw [← hg1, ← hg2]; simpa [hj_eq1, hj_eq2] using hflip
            have hsym : osajdaCoverLbl (L.R s).k (LW.q s ⟨j + 1, by omega⟩)
                (LW.q s ⟨j, by omega⟩) =
                flipLetter (osajdaCoverLbl (L.R s).k (LW.q s ⟨j, by omega⟩)
                  (LW.q s ⟨j + 1, by omega⟩)) :=
              osajdaPresentation.lbl_symm (L.R s).k _ _ (LW.hq s ⟨j, by omega⟩)
            rw [← h2, hf', h1, ← hsym]
          have hbt : LW.q s ⟨j, by omega⟩ = LW.q s ⟨j + 2, by omega⟩ :=
            (osajdaPresentation.folded (L.R s).k _ _ _ (LW.hq s ⟨j + 1, by omega⟩)
              (coverAdj_symm _ (LW.hq s ⟨j, by omega⟩)) hlbl_eq).symm
          obtain ⟨q', hq', hq'0, hq'L, hq'ev⟩ :=
            walk_remove_backtrack osajdaPresentation (LW.q s) (LW.hq s) j hj hbt
          obtain ⟨LW₁, hfull₁⟩ := ladderWalk_replace_seg LW s q' hq' hq'0 hq'L
          have hq'len : (walkWord (osajdaCoverLbl (L.R s).k) q').length =
              j + (LW.len s - (j + 2)) := walkWord_length _ _
          have hlen₁ : (fullWord LW₁).length < n := by
            rw [hfull₁]; simp only [List.length_append, List.length_take, List.length_drop, hq'len]
            have := segPos_succ LW s
            have hle := segPos_mono LW (t₁ := s.succ) (t₂ := Fin.last m) (by simp [Fin.last])
            rw [← fullWord_length LW] at hle; omega
          have hev₁ : evalWord (fullWord LW₁) = evalWord (fullWord LW) := by
            have hsplit : fullWord LW = (fullWord LW).take (segPos LW s.castSucc) ++
                segWord LW s ++ (fullWord LW).drop (segPos LW s.succ) := by
              rw [← fullWord_slice_seg LW s, segPos_succ LW s, List.append_assoc, ← List.drop_drop,
                List.take_append_drop, List.take_append_drop]
            have hq'ev' : evalWord (walkWord (osajdaCoverLbl (L.R s).k) q') =
                evalWord (segWord LW s) := hq'ev
            rw [hfull₁]; conv_rhs => rw [hsplit]
            simp only [evalWord_append, hq'ev']
          obtain ⟨LW', hred', hev'⟩ := ih _ hlen₁ LW₁ rfl
          exact ⟨LW', hred', hev'.trans hev₁⟩
        · have hk_eq : k + 1 = segPos LW s.succ := by omega
          have hs_lt : s.val + 1 < m := by
            by_contra hge
            have hlast : s.succ = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
            rw [hlast, ← fullWord_length LW] at hk_eq; omega
          have hlen1 := ladderWalk_seg_len_ge LW hx₀ hxₘ s
          have hlen2 := ladderWalk_seg_len_ge LW hx₀ hxₘ ⟨s.val + 1, hs_lt⟩
          have hflip_j : (segWord LW ⟨s.val + 1, hs_lt⟩)[0]'(by rw [segWord_length]; omega) =
              flipLetter ((segWord LW s)[LW.len s - 1]'(by rw [segWord_length]; omega)) := by
            have hg1 := fullWord_getElem_seg LW s (LW.len s - 1) (by omega)
            have hg2 := fullWord_getElem_seg LW ⟨s.val + 1, hs_lt⟩ 0 (by omega)
            have hi1 : segPos LW s.castSucc + (LW.len s - 1) = k := by
              have := segPos_succ LW s; omega
            have hi2 : segPos LW (⟨s.val + 1, hs_lt⟩ : Fin m).castSucc + 0 = k + 1 := by
              have hEq : (⟨s.val + 1, hs_lt⟩ : Fin m).castSucc = s.succ := Fin.ext (by simp)
              rw [hEq, add_zero, hk_eq]
            have hg1' : (fullWord LW)[k]'(by omega) =
                (segWord LW s)[LW.len s - 1]'(by rw [segWord_length]; omega) := by
              simpa only [hi1] using hg1
            have hg2' : (fullWord LW)[k + 1]'(by omega) =
                (segWord LW ⟨s.val + 1, hs_lt⟩)[0]'(by rw [segWord_length]; omega) := by
              simpa only [hi2] using hg2
            rw [← hg1', ← hg2']; exact hflip
          have hs_eq : (⟨s.val, by omega⟩ : Fin m) = s := rfl
          obtain ⟨LW₁, hlen₁, hev₁⟩ :=
            ladderWalk_trim_junction LW s.val hs_lt (by rw [hs_eq]; omega) (by omega) hflip_j
          obtain ⟨LW', hred', hev'⟩ := ih _ (by omega) LW₁ rfl
          exact ⟨LW', hred', hev'.trans hev₁⟩
  exact haux (fullWord LW).length LW rfl

end LadderSplicingAndReduction

end Group
