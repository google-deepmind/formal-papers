/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.CyclicallyThreeConnected
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.Connectivity.TrackConcat
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Datum.Compose
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.DegenerateK4.NoCrossTrack
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar

/-!
# Two disjoint tracks in a graph with no cut vertex

Let `Γ` be a graph in which deleting any one vertex leaves the rest connected, and in which every
vertex has two distinct neighbours. This file shows that any two distinct vertices are joined by two
tracks that meet only at those two vertices. This is the case of Menger's theorem that is needed,
and the proof is Whitney's induction on the distance between the two vertices.

## Main definitions

* `NoCutvertex`: no vertex separates the graph

## Main results

* `exists_two_tracks`: the two tracks

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} {Γ : SimpleGraph W}

/-- Deleting any one vertex leaves every pair of the remaining vertices joined. -/
@[expose] def NoCutvertex (Γ : SimpleGraph W) : Prop :=
  ∀ z p r : W, p ≠ z → r ≠ z → ReachableIn Γ ({z}ᶜ : Set W) p r

/-- A track between two distinct vertices, avoiding a prescribed third vertex. -/
private theorem exists_track_avoiding (h2 : NoCutvertex Γ) {z p r : W}
    (hp : p ≠ z) (hr : r ≠ z) :
    ∃ t : List W, IsTrackFrom Γ t p r ∧ z ∉ t := by
  classical
  obtain ⟨wlk, hwlk⟩ := walk_of_reachableIn (h2 z p r hp hr)
  obtain ⟨R, hR, hRsupp, -⟩ := exists_track_of_walk wlk
  exact ⟨R, hR, fun hmem => (hwlk z (hRsupp z hmem)) rfl⟩

/-- The elements of a track are its two ends and its internal vertices. -/
private theorem mem_track_cases {t : List W} {a b x : W} (ht : IsTrackFrom Γ t a b)
    (hx : x ∈ t) (hxa : x ≠ a) (hxb : x ≠ b) : x ∈ interior t := by
  classical
  by_contra hc
  rcases mem_ends_of_mem ht.head?_eq ht.getLast?_eq hx hc with h | h
  · exact hxa h
  · exact hxb h

/-- **The rerouting step.**  Two tracks from `u` to `w` meeting only at their ends, a neighbour
`v` of `w` off the second track, and a track from `v` to a vertex `z ≠ w` of the first track
which meets the two tracks only at `z` (and at `v`), assemble into two tracks from `u` to `v`
meeting only at their ends. -/
private theorem step {u v w z : W} {P₀ R₀ S : List W}
    (hP₀ : IsTrackFrom Γ P₀ u w) (hR₀ : IsTrackFrom Γ R₀ u w)
    (hdisj₀ : ∀ x ∈ P₀, x ∈ R₀ → x = u ∨ x = w)
    (hwv : Γ.Adj w v) (hvR : v ∉ R₀)
    (hS : IsTrackFrom Γ S v z) (hzP : z ∈ P₀) (hzw : z ≠ w)
    (hmeetP : ∀ x ∈ P₀, x ∈ S → x = z)
    (hmeetR : ∀ x ∈ R₀, x ∈ S → x = z ∨ x = v) :
    ∃ Pp Rr : List W, IsTrackFrom Γ Pp u v ∧ IsTrackFrom Γ Rr u v ∧
      (∀ x ∈ Pp, x ∈ Rr → x = u ∨ x = v) := by
  classical
  have hPne : 0 < P₀.length := List.length_pos_of_ne_nil hP₀.ne_nil
  have hP0 : P₀[0]'hPne = u := track_head hP₀ hPne
  have hPl : P₀[P₀.length - 1]'(by omega) = w := by
    have h' := hP₀.getLast?_eq
    rw [List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by omega : P₀.length - 1 < P₀.length)] at h'
    exact Option.some_injective _ h'
  obtain ⟨i, hi, hzi⟩ := List.mem_iff_getElem.mp hzP
  have hilt : i < P₀.length - 1 := by
    rcases Nat.lt_or_ge i (P₀.length - 1) with hh | hh
    · exact hh
    · exact absurd (by rw [← hzi, getElem_eq_of_index_eq P₀
        (by omega : i = P₀.length - 1) hi (by omega), hPl]) hzw
  -- the first new track: `u` along `P₀` to `z`, then `S` backwards to `v`
  have hT₁ : IsTrackFrom Γ ((P₀.drop 0).take (i - 0 + 1)) u z := by
    have := isTrackFrom_slice hP₀.isTrackList hi (Nat.zero_le i)
    rwa [getElem_eq_of_index_eq P₀ (rfl : (0:ℕ) = 0) (by omega) hPne,
      hP0, hzi] at this
  have hT₂ : IsTrackFrom Γ S.reverse z v := isTrackFrom_reverse hS
  have hslice_mem : ∀ x ∈ (P₀.drop 0).take (i - 0 + 1), x ∈ P₀ :=
    fun x hx => mem_of_mem_slice hx
  have hwslice : w ∉ (P₀.drop 0).take (i - 0 + 1) := by
    intro hw
    obtain ⟨k, hk, -, hki, hkw⟩ := (mem_slice_iff _ (Nat.zero_le i) hi).mp hw
    have : k = P₀.length - 1 :=
      hP₀.nodup.getElem_inj_iff (hi := hk) (hj := (by omega)) |>.mp (by rw [hkw, hPl])
    omega
  have hPp : IsTrackFrom Γ ((P₀.drop 0).take (i - 0 + 1) ++ S.reverse.tail) u v := by
    refine isTrackFrom_append hT₁ hT₂ ?_
    intro x hx hx'
    exact hmeetP x (hslice_mem x hx) (List.mem_reverse.mp hx')
  -- the second new track: `R₀` with `v` hung on its end
  have hRr : IsTrackFrom Γ (R₀ ++ [v]) u v := isTrackFrom_concat hR₀ hwv hvR
  refine ⟨_, _, hPp, hRr, ?_⟩
  intro x hx hx'
  have hx'' : x ∈ R₀ ∨ x = v := by
    rcases List.mem_append.mp hx' with hh | hh
    · exact Or.inl hh
    · exact Or.inr (by simpa using hh)
  rcases List.mem_append.mp hx with hh | hh
  · -- `x` lies on the initial piece of `P₀`
    rcases hx'' with hxR | rfl
    · rcases hdisj₀ x (hslice_mem x hh) hxR with rfl | rfl
      · exact Or.inl rfl
      · exact absurd hh hwslice
    · exact Or.inr rfl
  · -- `x` lies on `S`, strictly after `z`
    have hxS : x ∈ S := List.mem_reverse.mp (List.mem_of_mem_tail hh)
    have hxz : x ≠ z := by
      intro hxz
      have hSne : 0 < S.reverse.length := by
        have := List.length_pos_of_ne_nil hS.ne_nil
        simpa using this
      have hz0 : S.reverse[0]'hSne = z := track_head hT₂ hSne
      obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hh
      rw [List.length_tail] at hk
      rw [List.getElem_tail] at hkx
      have := ((List.nodup_reverse).mpr hS.nodup).getElem_inj_iff
        (hi := (by omega : k + 1 < S.reverse.length)) (hj := hSne)
        |>.mp (by rw [hkx, hxz, hz0])
      omega
    rcases hx'' with hxR | rfl
    · rcases hmeetR x hxR hxS with hh2 | hh2
      · exact absurd hh2 hxz
      · exact Or.inr hh2
    · exact Or.inr rfl

/-- The case of the inductive step of `two_tracks` where `v` lies on neither of the two tracks to
the second last vertex `w` of `t`. Take a track from `v` to `u` that avoids `w`, and cut it at its
first vertex `z` on the two tracks. The edge `w v` and this piece then extend the two tracks to two
internally disjoint tracks from `u` to `v`. -/
private theorem two_tracks_of_reroute {W : Type*} {Γ : SimpleGraph W} (h2 : NoCutvertex Γ) {nn : ℕ}
    {u v : W} {t : List W} (hgt : 2 < t.length) (ht : IsTrackFrom Γ t u v)
    (hlen : t.length ≤ nn + 1) (huv : u ≠ v) (hge : t.length ≥ nn + 1) (htl : t[t.length - 1] = v)
    (hwv : Γ.Adj t[t.length - 2] v) (hwu : t[t.length - 2] ≠ u) {P₀ R₀ : List W}
    (hP₀ : IsTrackFrom Γ P₀ u t[t.length - 2]) (hR₀ : IsTrackFrom Γ R₀ u t[t.length - 2])
    (hd₀ : ∀ x ∈ P₀, x ∈ R₀ → x = u ∨ x = t[t.length - 2])
    (hd₀' : ∀ x ∈ R₀, x ∈ P₀ → x = u ∨ x = t[t.length - 2]) (htriv : IsTrackFrom Γ [v] v v)
    (hvP : v ∉ P₀) (hvR : v ∉ R₀) :
    ∃ (Pp : List W) (Rr : List W), IsTrackFrom Γ Pp u v ∧ IsTrackFrom Γ Rr u v ∧ ∀ x ∈ Pp,
      x ∈ Rr → x = u ∨ x = v := by
  -- `v` is on neither track: reroute along a track from `v` avoiding `w`
  obtain ⟨S, hSt, hwS⟩ := exists_track_avoiding h2
    (z := t[t.length - 2]'(by omega)) (p := v) (r := u) hwv.ne' (Ne.symm hwu)
  have hSne : 0 < S.length := List.length_pos_of_ne_nil hSt.1.1
  have hS0 : S[0]'hSne = v := track_head hSt hSne
  have hSl : S[S.length - 1]'(by omega) = u := by
    have h' := hSt.2.2
    rw [List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by omega : S.length - 1 < S.length)] at h'
    exact Option.some_injective _ h'
  have hS2 : 2 ≤ S.length := by
    by_contra hc
    refine huv.symm ?_
    rw [← hS0, ← hSl]
    exact getElem_eq_of_index_eq S (by omega) _ _
  obtain ⟨S', a', z, hS', ha'A, hzB, hS'2, hS'clean, hS'sub⟩ :=
    exists_clean_subtrack (A := ({v} : Set W))
      (B := {x : W | x ∈ P₀ ∨ x ∈ R₀}) hSt.1
      (i₀ := 0) (j₀ := S.length - 1) (by omega) (by omega)
      (by
        rw [getElem_eq_of_index_eq S (rfl : (0:ℕ) = 0) (by omega) hSne,
          hS0]
        rfl)
      (by
        rw [getElem_eq_of_index_eq S
          (rfl : S.length - 1 = S.length - 1) (by omega) (by omega), hSl]
        refine Or.inl ?_
        have hh := hP₀.2.1
        rw [List.head?_eq_getElem?,
          List.getElem?_eq_getElem (List.length_pos_of_ne_nil hP₀.1.1)] at hh
        exact (Option.some_injective _ hh) ▸ List.getElem_mem _)
  have ha'v : a' = v := ha'A
  subst ha'v
  have hzS' : z ∈ S' := by
    have hh := hS'.2.2
    rw [List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by omega : S'.length - 1 < S'.length)] at hh
    exact (Option.some_injective _ hh) ▸ List.getElem_mem _
  have hzw : z ≠ t[t.length - 2]'(by omega) := by
    intro hh
    exact hwS (hh ▸ hS'sub z hzS')
  have hmeet : ∀ x : W, (x ∈ P₀ ∨ x ∈ R₀) → x ∈ S' → x = z := by
    intro x hx hx'
    by_cases hxz : x = z
    · exact hxz
    by_cases hxv : x = a'
    · subst hxv
      rcases hx with hh | hh
      · exact absurd hh hvP
      · exact absurd hh hvR
    exact absurd (show x ∈ {y : W | y ∈ P₀ ∨ y ∈ R₀} from hx)
      (hS'clean x (mem_track_cases hS' hx' hxv hxz)).2
  rcases hzB with hzP | hzR
  · exact step hP₀ hR₀ hd₀ hwv hvR hS' hzP hzw
      (fun x hx hx' => hmeet x (Or.inl hx) hx')
      (fun x hx hx' => Or.inl (hmeet x (Or.inr hx) hx'))
  · exact step hR₀ hP₀ hd₀' hwv hvP hS' hzR hzw
      (fun x hx hx' => hmeet x (Or.inr hx) hx')
      (fun x hx hx' => Or.inl (hmeet x (Or.inl hx) hx'))

/-- **Whitney's induction.**  If every vertex has two distinct neighbours and deleting any one
vertex leaves the rest connected, then any two distinct vertices joined by a track of at most
`nn` vertices are joined by two tracks meeting only at those two vertices. -/
private theorem two_tracks (h2 : NoCutvertex Γ) (hdeg : ∀ x y : W, ∃ p : W, Γ.Adj x p ∧ p ≠ y) :
    ∀ (nn : ℕ) (u v : W) (t : List W), IsTrackFrom Γ t u v → t.length ≤ nn → u ≠ v →
      ∃ Pp Rr : List W, IsTrackFrom Γ Pp u v ∧ IsTrackFrom Γ Rr u v ∧
        (∀ x ∈ Pp, x ∈ Rr → x = u ∨ x = v) := by
  classical
  intro nn
  induction nn with
  | zero =>
    intro u v t ht hlen huv
    exact absurd (List.length_pos_of_ne_nil ht.1.1) (by omega)
  | succ nn ih =>
    intro u v t ht hlen huv
    rcases Nat.lt_or_ge t.length (nn + 1) with hlt | hge
    · exact ih u v t ht (by omega) huv
    have htlen : t.length = nn + 1 := by omega
    have htne : 0 < t.length := List.length_pos_of_ne_nil ht.1.1
    have ht0 : t[0]'htne = u := track_head ht htne
    have htl : t[t.length - 1]'(by omega) = v := by
      have h' := ht.2.2
      rw [List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega : t.length - 1 < t.length)] at h'
      exact Option.some_injective _ h'
    have h2le : 2 ≤ t.length := by
      by_contra hc
      refine huv ?_
      rw [← ht0, ← htl]
      exact getElem_eq_of_index_eq t (by omega) _ _
    rcases Nat.eq_or_lt_of_le h2le with heq | hgt
    · -- the two vertices are adjacent: hang `u` on a track from a second neighbour
      have hadj : Γ.Adj u v := by
        have hh := ht.1.2.2 0 (by omega)
        rw [ht0] at hh
        rwa [getElem_eq_of_index_eq t
          (show (1 : ℕ) = t.length - 1 by omega) (by omega) (by omega), htl] at hh
      obtain ⟨pp, hup, hpv⟩ := hdeg u v
      obtain ⟨S, hS, huS⟩ := exists_track_avoiding h2 (z := u) (p := pp) (r := v)
        hup.ne' huv.symm
      refine ⟨u :: S, [u, v], ?_, ⟨⟨by simp, by simp [huv], ?_⟩, rfl, rfl⟩, ?_⟩
      · have h1 := isTrackFrom_concat (isTrackFrom_reverse hS)
          hup.symm (by simpa using huS)
        have h2' := isTrackFrom_reverse h1
        simpa using h2'
      · intro k hk
        have hk0 : k = 0 := by simp only [List.length_cons, List.length_nil] at hk; omega
        subst hk0
        simpa using hadj
      · intro x hx hx'
        simpa using hx'
    · -- the general step
      have hwv : Γ.Adj (t[t.length - 2]'(by omega)) v := by
        have hh := ht.1.2.2 (t.length - 2) (by omega)
        rwa [getElem_eq_of_index_eq t
          (show t.length - 2 + 1 = t.length - 1 by omega) (by omega) (by omega), htl] at hh
      have hwu : (t[t.length - 2]'(by omega)) ≠ u := by
        intro hh
        have : t.length - 2 = 0 :=
          ht.1.2.1.getElem_inj_iff (hi := (by omega)) (hj := htne) |>.mp (by rw [hh, ht0])
        omega
      have ht' : IsTrackFrom Γ ((t.drop 0).take (t.length - 2 - 0 + 1)) u
          (t[t.length - 2]'(by omega)) := by
        have hh := isTrackFrom_slice ht.1 (by omega : t.length - 2 < t.length)
          (Nat.zero_le _)
        rwa [getElem_eq_of_index_eq t (rfl : (0:ℕ) = 0) (by omega) htne,
          ht0] at hh
      have hlen' : ((t.drop 0).take (t.length - 2 - 0 + 1)).length ≤ nn := by
        rw [length_slice t (Nat.zero_le _) (by omega)]; omega
      obtain ⟨P₀, R₀, hP₀, hR₀, hd₀⟩ := ih u _ _ ht' hlen' (Ne.symm hwu)
      have hd₀' : ∀ x ∈ R₀, x ∈ P₀ → x = u ∨ x = (t[t.length - 2]'(by omega)) :=
        fun x hx hx' => hd₀ x hx' hx
      have htriv : IsTrackFrom Γ [v] v v := ⟨⟨by simp, by simp, by intro k hk; simp at hk⟩, rfl,
          rfl⟩
      by_cases hvP : v ∈ P₀
      · have hvR : v ∉ R₀ := by
          intro hh
          rcases hd₀ v hvP hh with h1 | h1
          · exact huv h1.symm
          · exact hwv.ne' h1
        exact step hP₀ hR₀ hd₀ hwv hvR htriv hvP hwv.ne' (by simp) (by simp)
      by_cases hvR : v ∈ R₀
      · exact step hR₀ hP₀ hd₀' hwv hvP htriv hvR hwv.ne' (by simp) (by simp)
      exact two_tracks_of_reroute h2 hgt ht hlen huv hge htl hwv hwu hP₀ hR₀ hd₀ hd₀' htriv hvP hvR

/-- **Two internally disjoint tracks.**  A graph in which every vertex has two distinct
neighbours and in which deleting any one vertex leaves the rest connected has, for any two
distinct vertices, two tracks between them meeting only at those two vertices. -/
theorem exists_two_tracks (h2 : NoCutvertex Γ) (hdeg : ∀ x y : W, ∃ p : W, Γ.Adj x p ∧ p ≠ y)
    {u v : W} (huv : u ≠ v) :
    ∃ Pp Rr : List W, IsTrackFrom Γ Pp u v ∧ IsTrackFrom Γ Rr u v ∧
      (∀ x ∈ Pp, x ∈ Rr → x = u ∨ x = v) := by
  classical
  obtain ⟨pp, hup, hpv⟩ := hdeg u v
  obtain ⟨t, ht, -⟩ := exists_track_avoiding h2 (z := pp) (p := u) (r := v) hup.ne hpv.symm
  exact two_tracks h2 hdeg t.length u v t ht le_rfl huv

end PaperLib.PerfectGraph
