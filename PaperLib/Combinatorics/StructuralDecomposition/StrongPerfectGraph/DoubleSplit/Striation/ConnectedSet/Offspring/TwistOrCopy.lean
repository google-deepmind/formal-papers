/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.ConnectedSet.Offspring.Defs
import Mathlib.Tactic.TypeStar

/-!
# Twists with the path strip

Let `R` be a path from `r` to `s`, and suppose its path strip `S₀` is parallel to one offspring of
each antistrip and co-parallel to the other, where the two offspring cover the antistrip. This file
shows that either every old strip `Sᵢ` forms a twist with `S₀` on two nonempty offspring, or `r` and
`s` have, on every antistrip, the same neighbours as the two ends of some strip. If some antistrip
has two nonempty offspring, they give the twist, since `Sᵢ` relates to both in the same way and `S₀`
does not. Otherwise each antistrip is its own single offspring. Then `S₀` and `Sᵢ` agree on one
antistrip and disagree on another, which gives a twist, or they agree on all, or disagree on all. In
the last two cases the ends of `Sᵢ` see every antistrip as `r` and `s` do, in some order.

## Main results

* `twist_or_copy_of_pathStrip_parallel`: a twist or a strip whose ends are copied

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### The neighbours of an end of a strip on an antistrip -/

/-- If `S` and `T` are parallel, the end of `S` in `A` sees exactly `X ∪ Z`. -/
private theorem adjA_par {Sx Tx : Set V × Set V × Set V} (h : ParallelStripAntistrip G Sx Tx)
    {a : V} (ha : a ∈ Sx.1) {w : V} (hw : w ∈ stripVertices Tx) :
    (G.Adj a w ↔ (w ∈ Tx.1 ∨ w ∈ Tx.2.1)) := by
  obtain ⟨A, C, B⟩ := Sx
  obtain ⟨X, Z, Y⟩ := Tx
  refine ⟨fun hadj => ?_, fun hmem => h.1.1 ha hmem⟩
  rcases hw with (hw | hw) | hw
  · exact Or.inl hw
  · exact absurd hadj.symm (h.2.2 hw (Or.inl ha))
  · exact Or.inr hw

/-- If `S` and `T` are parallel, the end of `S` in `B` sees exactly `Y ∪ Z`. -/
private theorem adjB_par {Sx Tx : Set V × Set V × Set V} (h : ParallelStripAntistrip G Sx Tx)
    {b : V} (hb : b ∈ Sx.2.2) {w : V} (hw : w ∈ stripVertices Tx) :
    (G.Adj b w ↔ (w ∈ Tx.2.2 ∨ w ∈ Tx.2.1)) := by
  obtain ⟨A, C, B⟩ := Sx
  obtain ⟨X, Z, Y⟩ := Tx
  refine ⟨fun hadj => ?_, fun hmem => h.1.2 hb hmem⟩
  rcases hw with (hw | hw) | hw
  · exact absurd hadj.symm (h.2.1 hw (Or.inl hb))
  · exact Or.inl hw
  · exact Or.inr hw

/-- If `S` and `T` are co-parallel, the end of `S` in `A` sees exactly `Y ∪ Z`. -/
private theorem adjA_cop {Sx Tx : Set V × Set V × Set V} (h : CoParallel G Sx Tx)
    {a : V} (ha : a ∈ Sx.1) {w : V} (hw : w ∈ stripVertices Tx) :
    (G.Adj a w ↔ (w ∈ Tx.2.2 ∨ w ∈ Tx.2.1)) := by
  obtain ⟨A, C, B⟩ := Sx
  obtain ⟨X, Z, Y⟩ := Tx
  refine ⟨fun hadj => ?_, fun hmem => h.1.1 ha hmem⟩
  rcases hw with (hw | hw) | hw
  · exact absurd hadj.symm (h.2.2 hw (Or.inl ha))
  · exact Or.inl hw
  · exact Or.inr hw

/-- If `S` and `T` are co-parallel, the end of `S` in `B` sees exactly `X ∪ Z`. -/
private theorem adjB_cop {Sx Tx : Set V × Set V × Set V} (h : CoParallel G Sx Tx)
    {b : V} (hb : b ∈ Sx.2.2) {w : V} (hw : w ∈ stripVertices Tx) :
    (G.Adj b w ↔ (w ∈ Tx.1 ∨ w ∈ Tx.2.1)) := by
  obtain ⟨A, C, B⟩ := Sx
  obtain ⟨X, Z, Y⟩ := Tx
  refine ⟨fun hadj => ?_, fun hmem => h.1.2 hb hmem⟩
  rcases hw with (hw | hw) | hw
  · exact Or.inl hw
  · exact absurd hadj.symm (h.2.1 hw (Or.inl hb))
  · exact Or.inr hw

/-! ### The offspring of an antistrip with only one offspring -/

/-- An offspring whose vertex set equals the whole antistrip equals the antistrip itself. -/
private theorem offspring_eq_self (Tx : Set V × Set V × Set V) (Wset : Set V)
    (h : offspringVertices G Tx Wset = stripVertices Tx) : offspring G Tx Wset = Tx := by
  obtain ⟨X, Z, Y⟩ := Tx
  have h1 : offspringVertices G (X, Z, Y) Wset ∩ X = X :=
    Set.inter_eq_right.mpr (fun z hz => h ▸ Or.inl (Or.inl hz))
  have h2 : offspringVertices G (X, Z, Y) Wset ∩ Z = Z :=
    Set.inter_eq_right.mpr (fun z hz => h ▸ Or.inr hz)
  have h3 : offspringVertices G (X, Z, Y) Wset ∩ Y = Y :=
    Set.inter_eq_right.mpr (fun z hz => h ▸ Or.inl (Or.inr hz))
  unfold offspring
  dsimp only
  rw [h1, h2, h3]

/-! ### Nonemptiness bookkeeping -/

/-- The first end set of a strip is nonempty. -/
private theorem fst_nonempty {Tx : Set V × Set V × Set V} (h : IsStrip G Tx) : (Tx.1).Nonempty := by
  obtain ⟨A, C, B⟩ := Tx; obtain ⟨-, -, -, hA, -⟩ := h; exact hA

/-- The last end set of a strip is nonempty. -/
private theorem thd_nonempty {Tx : Set V × Set V × Set V} (h : IsStrip G Tx) :
    (Tx.2.2).Nonempty := by
  obtain ⟨A, C, B⟩ := Tx; obtain ⟨-, -, -, -, hB, -⟩ := h; exact hB

/-- The vertex set of a strip is nonempty. -/
private theorem stripVertices_nonempty {Tx : Set V × Set V × Set V} (h : IsStrip G Tx) :
    (stripVertices Tx).Nonempty := by
  obtain ⟨A, C, B⟩ := Tx
  obtain ⟨-, -, -, ⟨a, ha⟩, -⟩ := h
  exact ⟨a, Or.inl (Or.inl ha)⟩

/-- When `b = true` matches whether `S₁` is parallel to `Tx`, `S₀` and `S₁` agree on `Tx`. -/
private theorem agreeOn_of_iff {S₀ S₁ Tx : Set V × Set V × Set V} {b : Bool}
    (hpar : b = true → ParallelStripAntistrip G S₀ Tx)
    (hcop : b = false → CoParallel G S₀ Tx)
    (hS₁ : ParallelStripAntistrip G S₁ Tx ∨ CoParallel G S₁ Tx)
    (hiff : b = true ↔ ParallelStripAntistrip G S₁ Tx) :
    AgreeOn G S₀ S₁ Tx := by
  rcases Bool.eq_false_or_eq_true b with hb | hb
  · exact Or.inl ⟨hpar hb, hiff.mp hb⟩
  · have hnp : ¬ ParallelStripAntistrip G S₁ Tx := fun h => by
      have h' := hiff.mpr h
      rw [hb] at h'
      exact Bool.noConfusion h'
    exact Or.inr ⟨hcop hb, hS₁.resolve_left hnp⟩

/-- When `b = true` disagrees with whether `S₁` is parallel to `Tx`, `S₀` and `S₁` disagree on
`Tx`. -/
private theorem disagreeOn_of_not_iff {S₀ S₁ Tx : Set V × Set V × Set V} {b : Bool}
    (hpar : b = true → ParallelStripAntistrip G S₀ Tx)
    (hcop : b = false → CoParallel G S₀ Tx)
    (hS₁ : ParallelStripAntistrip G S₁ Tx ∨ CoParallel G S₁ Tx)
    (hniff : ¬ (b = true ↔ ParallelStripAntistrip G S₁ Tx)) :
    (ParallelStripAntistrip G S₀ Tx ∧ CoParallel G S₁ Tx) ∨
      (CoParallel G S₀ Tx ∧ ParallelStripAntistrip G S₁ Tx) := by
  rcases Bool.eq_false_or_eq_true b with hb | hb
  · have hnp : ¬ ParallelStripAntistrip G S₁ Tx := fun h => hniff ⟨fun _ => h, fun _ => hb⟩
    exact Or.inl ⟨hpar hb, hS₁.resolve_left hnp⟩
  · have hp : ParallelStripAntistrip G S₁ Tx := by
      by_contra hcon
      exact hniff ⟨fun h => absurd (hb.symm.trans h) (by simp), fun h => absurd h hcon⟩
    exact Or.inr ⟨hcop hb, hp⟩

/-- If `pathStrip R r s` and `Sᵢ` agree on every antistrip, then `r` and `s` copy ends of `Sᵢ`. -/
private theorem copied_ends_of_all_agree {n : ℕ} {Sᵢ : Set V × Set V × Set V}
    {T : Fin n → Set V × Set V × Set V} (hSᵢ : IsStrip G Sᵢ) {R : List V} {r s : V}
    {bb : Fin n → Bool}
    (hS0Tpar : ∀ j, bb j = true → ParallelStripAntistrip G (pathStrip R r s) (T j))
    (hS0Tcop : ∀ j, bb j = false → CoParallel G (pathStrip R r s) (T j))
    (hSipc : ∀ j, ParallelStripAntistrip G Sᵢ (T j) ∨ CoParallel G Sᵢ (T j))
    (hag : ∀ j, bb j = true ↔ ParallelStripAntistrip G Sᵢ (T j)) :
    ∃ a b : V, ((a ∈ Sᵢ.1 ∧ b ∈ Sᵢ.2.2) ∨ (a ∈ Sᵢ.2.2 ∧ b ∈ Sᵢ.1)) ∧
      (∀ (j : Fin n) (w : V), w ∈ stripVertices (T j) → (G.Adj r w ↔ G.Adj a w)) ∧
      (∀ (j : Fin n) (w : V), w ∈ stripVertices (T j) → (G.Adj s w ↔ G.Adj b w)) := by
  obtain ⟨a, ha⟩ := fst_nonempty hSᵢ
  obtain ⟨b, hb⟩ := thd_nonempty hSᵢ
  have hr0 : r ∈ (pathStrip R r s).1 := rfl
  have hs0 : s ∈ (pathStrip R r s).2.2 := rfl
  refine ⟨a, b, Or.inl ⟨ha, hb⟩, ?_, ?_⟩
  · intro j w hw
    rcases agreeOn_of_iff (hS0Tpar j) (hS0Tcop j) (hSipc j) (hag j) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [adjA_par h1 hr0 hw, adjA_par h2 ha hw]
    · rw [adjA_cop h1 hr0 hw, adjA_cop h2 ha hw]
  · intro j w hw
    rcases agreeOn_of_iff (hS0Tpar j) (hS0Tcop j) (hSipc j) (hag j) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [adjB_par h1 hs0 hw, adjB_par h2 hb hw]
    · rw [adjB_cop h1 hs0 hw, adjB_cop h2 hb hw]

/-- If `pathStrip R r s` and `Sᵢ` disagree on every antistrip, then `r` and `s` copy reversed ends
of `Sᵢ`. -/
private theorem copied_ends_of_all_disagree {n : ℕ} {Sᵢ : Set V × Set V × Set V}
    {T : Fin n → Set V × Set V × Set V} (hSᵢ : IsStrip G Sᵢ) {R : List V} {r s : V}
    {bb : Fin n → Bool}
    (hS0Tpar : ∀ j, bb j = true → ParallelStripAntistrip G (pathStrip R r s) (T j))
    (hS0Tcop : ∀ j, bb j = false → CoParallel G (pathStrip R r s) (T j))
    (hSipc : ∀ j, ParallelStripAntistrip G Sᵢ (T j) ∨ CoParallel G Sᵢ (T j))
    (hd : ∀ j, ¬ (bb j = true ↔ ParallelStripAntistrip G Sᵢ (T j))) :
    ∃ a b : V, ((a ∈ Sᵢ.1 ∧ b ∈ Sᵢ.2.2) ∨ (a ∈ Sᵢ.2.2 ∧ b ∈ Sᵢ.1)) ∧
      (∀ (j : Fin n) (w : V), w ∈ stripVertices (T j) → (G.Adj r w ↔ G.Adj a w)) ∧
      (∀ (j : Fin n) (w : V), w ∈ stripVertices (T j) → (G.Adj s w ↔ G.Adj b w)) := by
  obtain ⟨a, ha⟩ := fst_nonempty hSᵢ
  obtain ⟨b, hb⟩ := thd_nonempty hSᵢ
  have hr0 : r ∈ (pathStrip R r s).1 := rfl
  have hs0 : s ∈ (pathStrip R r s).2.2 := rfl
  refine ⟨b, a, Or.inr ⟨hb, ha⟩, ?_, ?_⟩
  · intro j w hw
    rcases disagreeOn_of_not_iff (hS0Tpar j) (hS0Tcop j) (hSipc j) (hd j) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [adjA_par h1 hr0 hw, adjB_cop h2 hb hw]
    · rw [adjA_cop h1 hr0 hw, adjB_par h2 hb hw]
  · intro j w hw
    rcases disagreeOn_of_not_iff (hS0Tpar j) (hS0Tcop j) (hSipc j) (hd j) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [adjB_par h1 hs0 hw, adjA_cop h2 ha hw]
    · rw [adjB_cop h1 hs0 hw, adjA_par h2 ha hw]

/-! ### The dichotomy -/

/-- Let `(S, T)` be a striation, let `R` be a path from `r` to `s`, and let `W true` and `W false`
be two sets. Suppose that for every antistrip `Tⱼ`, the path strip of `R` is parallel to the
offspring of `Tⱼ` for `W true` and co-parallel to the offspring for `W false`, and these two
offspring cover `Tⱼ`. Then one of two things holds. Either for every strip `Sᵢ` there are two
different choices of an antistrip and a side whose offspring are nonempty and form a twist with the
path strip and `Sᵢ`. Or some strip `Sᵢ` has ends `a` and `b`, one in each end set, such that on
every antistrip `r` has the same neighbours as `a` and `s` has the same neighbours as `b`. -/
theorem twist_or_copy_of_pathStrip_parallel {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    (hL : IsStriation G S T) {R : List V} {r s : V} (W : Bool → Set V)
    (hS0par : ∀ j : Fin n,
      ParallelStripAntistrip G (pathStrip R r s) (offspring G (T j) (W true)))
    (hS0cop : ∀ j : Fin n, CoParallel G (pathStrip R r s) (offspring G (T j) (W false)))
    (hcov : ∀ j : Fin n,
      offspringVertices G (T j) (W true) ∪ offspringVertices G (T j) (W false) = stripVertices
          (T j)) :
    (∀ i : Fin m, ∃ p q : Fin n × Bool, p ≠ q ∧
        (offspringVertices G (T p.1) (W p.2)).Nonempty ∧
        (offspringVertices G (T q.1) (W q.2)).Nonempty ∧
        IsTwist G (pathStrip R r s) (S i)
          (offspring G (T p.1) (W p.2)) (offspring G (T q.1) (W q.2))) ∨
      (∃ (i : Fin m) (a b : V),
        ((a ∈ (S i).1 ∧ b ∈ (S i).2.2) ∨ (a ∈ (S i).2.2 ∧ b ∈ (S i).1)) ∧
        (∀ (j : Fin n) (w : V), w ∈ stripVertices (T j) → (G.Adj r w ↔ G.Adj a w)) ∧
        (∀ (j : Fin n) (w : V), w ∈ stripVertices (T j) → (G.Adj s w ↔ G.Adj b w))) := by
  classical
  obtain ⟨hstrips, hantis, -, -, -, -, -, -, -, -, -, hSipc, -⟩ := hL
  -- One antistrip with two offspring already provides the twist.
  have htwoOff : ∀ (i : Fin m) (j : Fin n),
      IsTwist G (pathStrip R r s) (S i) (offspring G (T j) (W true))
        (offspring G (T j) (W false)) := by
    intro i j
    rcases hSipc i j with hp | hp
    · exact Or.inl ⟨Or.inl ⟨hS0par j,
        parallelStripAntistrip_mono hp (fun _ h => h.2) (fun _ h => h.2) (fun _ h => h.2)⟩,
        Or.inr ⟨hS0cop j,
          parallelStripAntistrip_mono hp (fun _ h => h.2) (fun _ h => h.2) (fun _ h => h.2)⟩⟩
    · exact Or.inr ⟨Or.inr ⟨hS0cop j,
        coParallel_mono hp (fun _ h => h.2) (fun _ h => h.2) (fun _ h => h.2)⟩,
        Or.inl ⟨hS0par j,
          coParallel_mono hp (fun _ h => h.2) (fun _ h => h.2) (fun _ h => h.2)⟩⟩
  by_cases hboth : ∃ j : Fin n,
      (offspringVertices G (T j) (W true)).Nonempty ∧ (offspringVertices G (T j) (W false)).Nonempty
  · obtain ⟨j, h1, h2⟩ := hboth
    exact Or.inl (fun i => ⟨(j, true), (j, false), by simp, h1, h2, htwoOff i j⟩)
  -- Otherwise each antistrip has a single offspring, which is the antistrip itself.
  have hone : ∀ j : Fin n, ∃ b : Bool, offspringVertices G (T j) (W b) = stripVertices (T j) := by
    intro j
    rcases Set.eq_empty_or_nonempty (offspringVertices G (T j) (W true)) with he | hne
    · exact ⟨false, by rw [← hcov j, he, Set.empty_union]⟩
    · have hemp : offspringVertices G (T j) (W false) = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp (fun hne2 => hboth ⟨j, hne, hne2⟩)
      exact ⟨true, by rw [← hcov j, hemp, Set.union_empty]⟩
  choose bb hbb using hone
  have heq : ∀ j, offspring G (T j) (W (bb j)) = T j := fun j => offspring_eq_self _ _ (hbb j)
  have hS0Tpar : ∀ j, bb j = true → ParallelStripAntistrip G (pathStrip R r s) (T j) := by
    intro j hb
    have h : ParallelStripAntistrip G (pathStrip R r s) (offspring G (T j) (W (bb j))) := by
      rw [hb]; exact hS0par j
    rw [heq j] at h; exact h
  have hS0Tcop : ∀ j, bb j = false → CoParallel G (pathStrip R r s) (T j) := by
    intro j hb
    have h : CoParallel G (pathStrip R r s) (offspring G (T j) (W (bb j))) := by
      rw [hb]; exact hS0cop j
    rw [heq j] at h; exact h
  by_cases hm : ∃ (i : Fin m) (a b : V),
      ((a ∈ (S i).1 ∧ b ∈ (S i).2.2) ∨ (a ∈ (S i).2.2 ∧ b ∈ (S i).1)) ∧
      (∀ (j : Fin n) (w : V), w ∈ stripVertices (T j) → (G.Adj r w ↔ G.Adj a w)) ∧
      (∀ (j : Fin n) (w : V), w ∈ stripVertices (T j) → (G.Adj s w ↔ G.Adj b w))
  · exact Or.inr hm
  refine Or.inl (fun i => ?_)
  have hnotall : ¬ (∀ j : Fin n, (bb j = true ↔ ParallelStripAntistrip G (S i) (T j))) :=
    fun hall =>
      let ⟨a, b, h⟩ := copied_ends_of_all_agree (hstrips i) hS0Tpar hS0Tcop (hSipc i) hall
      hm ⟨i, a, b, h⟩
  have hnotnone : ¬ (∀ j : Fin n, ¬ (bb j = true ↔ ParallelStripAntistrip G (S i) (T j))) :=
    fun hall =>
      let ⟨a, b, h⟩ := copied_ends_of_all_disagree (hstrips i) hS0Tpar hS0Tcop (hSipc i) hall
      hm ⟨i, a, b, h⟩
  obtain ⟨j₂, hj₂⟩ := not_forall.mp hnotall
  obtain ⟨j₁, hj₁'⟩ := not_forall.mp hnotnone
  have hj₁ : (bb j₁ = true ↔ ParallelStripAntistrip G (S i) (T j₁)) := not_not.mp hj₁'
  have hjne : j₁ ≠ j₂ := by rintro rfl; exact hj₂ hj₁
  refine ⟨(j₁, bb j₁), (j₂, bb j₂), fun h => hjne (congrArg Prod.fst h), ?_, ?_, ?_⟩
  · rw [hbb j₁]; exact stripVertices_nonempty (G := Gᶜ) (hantis j₁)
  · rw [hbb j₂]; exact stripVertices_nonempty (G := Gᶜ) (hantis j₂)
  · dsimp only
    rw [heq j₁, heq j₂]
    exact Or.inl ⟨agreeOn_of_iff (hS0Tpar j₁) (hS0Tcop j₁) (hSipc i j₁) hj₁,
      disagreeOn_of_not_iff (hS0Tpar j₂) (hS0Tcop j₂) (hSipc i j₂) hj₂⟩

end PaperLib.PerfectGraph
