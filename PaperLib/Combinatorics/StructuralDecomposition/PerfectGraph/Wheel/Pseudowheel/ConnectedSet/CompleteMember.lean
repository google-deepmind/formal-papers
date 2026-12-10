/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.Pseudowheel.ConnectedSet.MinimalCounterexample
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.SubpathSlice
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.HoleCompleteEdgeCount
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.Pseudowheel.CompleteEdgeCount
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.Pseudowheel.ConnectedSet.TwoVertices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.Pseudowheel.Construction
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A smallest bad set has a complete vertex

Let `G` be in `F₇`, and let `(X, Y, P)` be an optimal pseudowheel, where `P` runs from `p₁` to `pₙ`.
Let `F` be a smallest connected set off `X ∪ Y` and `P`, with no `Y`-complete vertex, that has no
covering subpath. This file shows that some vertex of `F` is `X`-complete.

## Main results

* `exists_xComplete_mem_of_minimal`: a complete vertex in `F`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Greatest index below `n` satisfying `Q`. -/
private theorem exists_greatest {Q : ℕ → Prop} : ∀ n : ℕ, (∃ k, k < n ∧ Q k) →
    ∃ k, k < n ∧ Q k ∧ ∀ m, m < n → Q m → m ≤ k := by
  classical
  intro n
  induction n with
  | zero => rintro ⟨k, hk, -⟩; exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    intro hex
    by_cases hQ : Q n
    · exact ⟨n, by omega, hQ, fun m hm _ => by omega⟩
    · have hex' : ∃ k, k < n ∧ Q k := by
        obtain ⟨k, hk, hQk⟩ := hex
        refine ⟨k, ?_, hQk⟩
        rcases (by omega : k < n ∨ k = n) with h | h
        · exact h
        · exact absurd (h ▸ hQk) hQ
      obtain ⟨k, hk, hQk, hmax⟩ := ih hex'
      refine ⟨k, by omega, hQk, ?_⟩
      intro m hm hQm
      rcases (by omega : m < n ∨ m = n) with h | h
      · exact hmax m h hQm
      · exact absurd (h ▸ hQm) hQ

/-- Every stretch of `p` is a contiguous block of `p`. -/
private theorem slice_infix' (p : List V) (i m : ℕ) : (p.drop i).take m <:+: p := by
  refine ⟨p.take i, (p.drop i).drop m, ?_⟩
  rw [List.append_assoc, List.take_append_drop, List.take_append_drop]

/-- A one-vertex stretch is a contiguous block. -/
private theorem singleton_infix {W : Type*} {l : List W} {x : W} (h : x ∈ l) : [x] <:+: l := by
  obtain ⟨s, t, hst⟩ := List.append_of_mem h
  exact ⟨s, t, by rw [List.append_assoc, List.singleton_append, hst]⟩

/-- `isPathFrom_slice`, allowing a one-vertex stretch. -/
private theorem isPathFrom_slice_le' {G : SimpleGraph V} {p : List V} (h : IsPathList G p)
    {i j : ℕ} (hij : i ≤ j) (hj : j < p.length) :
    IsPathFrom G ((p.drop i).take (j - i + 1)) (p[i]'(by omega)) (p[j]'hj) := by
  refine ⟨?_, head?_slice p hij hj, getLast?_slice p hij hj⟩
  rcases eq_or_lt_of_le hij with heq | hlt
  · have hlen1 : ((p.drop i).take (j - i + 1)).length = 1 := by
      rw [length_slice p hij hj]; omega
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen1
    rw [hx]
    exact isPathList_singleton G x
  · exact isPathList_slice h hlt hj

/-- The second entry of a list, read off its tail. -/
private theorem tail_head?_getElem {W : Type*} {l : List W} (h : 1 < l.length) :
    l.tail.head? = some (l[1]'h) := by
  rw [List.head?_eq_getElem?,
    List.getElem?_eq_getElem (show 0 < l.tail.length by rw [List.length_tail]; omega)]
  simp only [List.getElem_tail, Nat.zero_add]

/-- A proper connected subset of a minimal uncovered set cannot attach on both sides of a
`Y`-complete vertex on `P`. -/
private theorem straddle_absurd_of_minimal {G : SimpleGraph V} {X Y : Set V} {P : List V}
    {p₁ pₙ : V} {F F' : Set V} (hP : IsPathList G P)
    (hmin : IsMinimalUncoveredSet G X Y P p₁ pₙ F)
    (hsub : F' ⊆ F) (hconn : ConnectedSet G F') (hlt : F'.ncard < F.ncard)
    {u v w : ℕ} (hu : u < P.length) (hv : v < P.length) (hw : w < P.length)
    (hatu : (P[u]'hu) ∈ attachments G F' {z : V | z ∈ P})
    (hatv : (P[v]'hv) ∈ attachments G F' {z : V | z ∈ P})
    (huw : u < w) (hwv : w < v) (hwY : VertexComplete G (P[w]'hw) Y) : False := by
  obtain ⟨⟨hFout, -, hFY⟩, -, hFmin⟩ := hmin
  have hAdm : IsAttachingSet G X Y P F' :=
    ⟨fun f hf => hFout f (hsub hf), hconn, fun f hf => hFY f (hsub hf)⟩
  obtain ⟨q, hq, hqinf, hqatt, hqint, -⟩ := hFmin F' hAdm hlt
  have hqsub : ∀ z ∈ q, z ∈ P := by
    obtain ⟨s, t, hst⟩ := hqinf
    intro z hz
    rw [← hst]
    simp [hz]
  obtain ⟨r, hrle, hmemq, hor⟩ := exists_index_of_subpath hP hq hqsub
  have hnd : P.Nodup := path_nodup hP
  have hidx : ∀ (t : ℕ) (ht : t < P.length), (P[t]'ht) ∈ q → r ≤ t ∧ t < r + q.length := by
    intro t ht htq
    obtain ⟨k, hk, h1, h2, h3⟩ := (hmemq _).mp htq
    have hkt : k = t := (List.Nodup.getElem_inj_iff hnd).mp h3
    subst hkt
    exact ⟨h1, h2⟩
  obtain ⟨hru, hur⟩ := hidx u hu (hqatt _ hatu)
  obtain ⟨hrv, hvr⟩ := hidx v hv (hqatt _ hatv)
  have hqj : r + q.length - 1 - r + 1 = q.length := by omega
  have hmemint : (P[w]'hw) ∈ interior ((P.drop r).take q.length) := by
    have h := mem_interior_slice_iff (p := P) hP
      (i := r) (j := r + q.length - 1) (by omega) (by omega) (x := P[w]'hw)
    rw [hqj] at h
    exact h.mpr ⟨w, hw, by omega, by omega, rfl⟩
  refine hqint (P[w]'hw) ?_ hwY
  rcases hor with he | he
  · rw [he]; exact hmemint
  · rw [← mem_interior_reverse, he]; exact hmemint

/-- When `F` has no `X`-complete vertex, `F` is the interior of a path `Q` between its first and
last attachments `P[a]` and `P[c]` on `P`, with a `Y`-complete vertex `P[b]` between them. -/
private theorem exists_attachment_path_of_minimal [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {X Y : Set V} {P : List V} {p₁ pₙ : V} (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    {F : Set V} (hmin : IsMinimalUncoveredSet G X Y P p₁ pₙ F)
    (hnoX : ∀ f ∈ F, ¬ VertexComplete G f X) :
    ∃ (a b c : ℕ) (ha : a < P.length) (hb : b < P.length) (hc : c < P.length) (Q : List V),
      a < b ∧ b < c ∧ VertexComplete G (P[b]'hb) Y ∧
      IsPathFrom G Q (P[a]'ha) (P[c]'hc) ∧ 4 ≤ Q.length ∧ F = {z : V | z ∈ interior Q} ∧
      ∀ (j : ℕ) (hj : j < P.length) (f : V), f ∈ F → G.Adj (P[j]'hj) f → a ≤ j ∧ j ≤ c := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨-, _, _, _, ⟨hPfrom, -, -, -⟩, -, -, -, -, -⟩ := hopt.1
  have hP : IsPathList G P := hPfrom.1
  have ⟨hFatt, hFnoCov, _⟩ := hmin
  have hFconn : ConnectedSet G F := hFatt.2.1
  have hthird : ∀ q : List V, (∃ f ∈ F, VertexComplete G f X) →
      ({w : V | w ∈ q} = {p₁} ∨ pₙ ∈ q) := by
    rintro q ⟨f, hf, hfX⟩
    exact absurd hfX (hnoX f hf)
  have hAex : ∃ k, ∃ h : k < P.length, (P[k]'h) ∈ attachments G F {z : V | z ∈ P} := by
    by_contra hno
    refine hFnoCov ⟨[p₁], isPathList_singleton G p₁,
      singleton_infix (mem_of_head?_eq_some hhead), ?_, ?_, hthird _⟩
    · intro w hw
      obtain ⟨hwP, hwf⟩ := hw
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (show w ∈ P from hwP)
      exact absurd ⟨k, hk, ⟨hwP, hwf⟩⟩ hno
    · intro w hw
      simp [interior] at hw
  obtain ⟨a, halen, haatt, hamin⟩ : ∃ a, ∃ h : a < P.length,
      (P[a]'h) ∈ attachments G F {z : V | z ∈ P} ∧
      ∀ (k : ℕ) (hk : k < P.length), k < a →
        (P[k]'hk) ∉ attachments G F {z : V | z ∈ P} := by
    obtain ⟨h1, h2⟩ := Nat.find_spec hAex
    exact ⟨Nat.find hAex, h1, h2, fun k hk hka hm => Nat.find_min hAex hka ⟨hk, hm⟩⟩
  obtain ⟨c, -, ⟨hclen, hcatt⟩, hcmax⟩ := exists_greatest
    (Q := fun k => ∃ h : k < P.length, (P[k]'h) ∈ attachments G F {z : V | z ∈ P})
    P.length ⟨a, halen, halen, haatt⟩
  have hac_le : a ≤ c := hcmax a halen ⟨halen, haatt⟩
  have hac : a < c := by
    rcases lt_or_eq_of_le hac_le with h | h
    · exact h
    · exfalso
      refine hFnoCov ⟨[P[a]'halen], isPathList_singleton G _,
        singleton_infix (List.getElem_mem halen), ?_, ?_, hthird _⟩
      · intro w hw
        obtain ⟨hwP, hwf⟩ := hw
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (show w ∈ P from hwP)
        have hka : a ≤ k := by by_contra hlt'; exact hamin k hk (by omega) ⟨hwP, hwf⟩
        have hkc : k ≤ c := hcmax k hk ⟨hk, ⟨hwP, hwf⟩⟩
        have hkeq : k = a := by omega
        subst hkeq; simp
      · intro w hw; simp [interior] at hw
  obtain ⟨b, hblt, hab, hbc, hbY⟩ : ∃ b, ∃ hb : b < P.length,
      a < b ∧ b < c ∧ VertexComplete G (P[b]'hb) Y := by
    by_contra hno
    refine hFnoCov ⟨(P.drop a).take (c - a + 1),
      isPathList_slice hP hac hclen, slice_infix' P a _, ?_, ?_, hthird _⟩
    · intro w hw
      obtain ⟨hwP, hwf⟩ := hw
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (show w ∈ P from hwP)
      have hka : a ≤ k := by by_contra hlt'; exact hamin k hk (by omega) ⟨hwP, hwf⟩
      have hkc : k ≤ c := hcmax k hk ⟨hk, ⟨hwP, hwf⟩⟩
      exact (mem_slice_iff P (le_of_lt hac) hclen).mpr ⟨k, hk, hka, hkc, rfl⟩
    · intro w hw hwY
      obtain ⟨k, hk, h1, h2, rfl⟩ := (mem_interior_slice_iff hP hac hclen).mp hw
      exact hno ⟨k, hk, h1, h2, hwY⟩
  have hane : (P[a]'halen) ≠ (P[c]'hclen) := path_ne_of_ne_index hP halen hclen (by omega)
  have hanadj : ¬ G.Adj (P[a]'halen) (P[c]'hclen) :=
    path_not_adj_of_gap hP halen hclen (by omega) (by omega)
  obtain ⟨Q, hQfrom, hQ3, hQint, hQconn, hQu, hQv⟩ := exists_path_interior_attached hFconn hane
    hanadj (by obtain ⟨-, f, hf, hadj⟩ := haatt; exact ⟨f, hf, hadj⟩)
    (by obtain ⟨-, f, hf, hadj⟩ := hcatt; exact ⟨f, hf, hadj⟩)
  have hIsub : {z : V | z ∈ interior Q} ⊆ F := fun z hz => hQint z hz
  have hQatta : (P[a]'halen) ∈ attachments G {z : V | z ∈ interior Q} {z : V | z ∈ P} := by
    obtain ⟨d, hd, hadj⟩ := hQu; exact ⟨List.getElem_mem halen, d, hd, hadj⟩
  have hQattc : (P[c]'hclen) ∈ attachments G {z : V | z ∈ interior Q} {z : V | z ∈ P} := by
    obtain ⟨d, hd, hadj⟩ := hQv; exact ⟨List.getElem_mem hclen, d, hd, hadj⟩
  have hFeq : F = {z : V | z ∈ interior Q} := by
    by_contra hne
    exact straddle_absurd_of_minimal hP hmin hIsub hQconn
      (Set.ncard_lt_ncard (LE.le.ssubset_of_ne hIsub (fun h => hne h.symm)) (Set.toFinite F))
      halen hclen hblt hQatta hQattc hab hbc hbY
  have hFcard : 2 ≤ F.ncard :=
    two_le_ncard_of_not_hasCoveringSubpath G hG X Y P p₁ pₙ hopt hhead hlast F hFatt hFnoCov
  have hQ4 : 4 ≤ Q.length := by
    by_contra hlt4
    have hcard : F.ncard ≤ (interior Q).length := by
      rw [hFeq, ← List.coe_toFinset, Set.ncard_coe_finset]
      exact List.toFinset_card_le _
    rw [length_interior] at hcard
    omega
  refine ⟨a, b, c, halen, hblt, hclen, Q, hab, hbc, hbY, hQfrom, hQ4, hFeq, ?_⟩
  intro j hj f hf hadj
  have hmem : (P[j]'hj) ∈ attachments G F {z : V | z ∈ P} := ⟨List.getElem_mem hj, f, hf, hadj⟩
  refine ⟨?_, hcmax j hj ⟨hj, hmem⟩⟩
  by_contra hlt'
  exact hamin j hj (by omega) hmem

/-- Replacing the segment `P[a..c]` by the interior of `Q` gives an induced path from `P[0]` to
`P[P.length - 1]`. -/
private theorem replaced_path_isPathFrom {G : SimpleGraph V} {P Q : List V} {F : Set V}
    {a c : ℕ} (hP : IsPathList G P) (ha : a < P.length) (hc : c < P.length) (hac2 : a + 2 ≤ c)
    (hQfrom : IsPathFrom G Q (P[a]'ha) (P[c]'hc)) (hQ4 : 4 ≤ Q.length)
    (hFeq : F = {z : V | z ∈ interior Q}) (hFP : ∀ f ∈ F, f ∉ P)
    (hattRange : ∀ (j : ℕ) (hj : j < P.length) (f : V), f ∈ F → G.Adj (P[j]'hj) f →
      a ≤ j ∧ j ≤ c) :
    IsPathFrom G ((P.drop 0).take (a - 0 + 1) ++
      (interior Q ++ (P.drop c).take (P.length - 1 - c + 1)))
      (P[0]'(by omega)) (P[P.length - 1]'(by omega)) := by
  have hQl : IsPathList G Q := hQfrom.1
  have hQnd : Q.Nodup := path_nodup hQl
  have hnd : P.Nodup := path_nodup hP
  have h0lt : 0 < P.length := by omega
  have hnlt : P.length - 1 < P.length := by omega
  have hQpos : 0 < Q.length := by omega
  have hQ1lt : 1 < Q.length := by omega
  have hQklt : Q.length - 2 < Q.length := by omega
  have hQ0 : Q[0]'hQpos = P[a]'ha := getElem_zero_of_head? hQfrom.2.1 hQpos
  have hQlast : Q[Q.length - 1]'(by omega) = P[c]'hc := getElem_last_of_getLast? hQfrom.2.2 hQpos
  have hQint : ∀ z ∈ interior Q, z ∈ F := fun z hz => by rw [hFeq]; exact hz
  have hf1F : Q[1]'hQ1lt ∈ F := hQint _ (getElem_mem_interior hQl hQ1lt le_rfl (by omega))
  have hadj_af1 : G.Adj (P[a]'ha) (Q[1]'hQ1lt) := by
    rw [← hQ0]; exact (path_adj_iff hQl hQpos hQ1lt).mpr (Or.inl rfl)
  have hadj_cfk : G.Adj (P[c]'hc) (Q[Q.length - 2]'hQklt) := by
    rw [← hQlast]
    exact (path_adj_iff hQl (show Q.length - 1 < Q.length by omega) hQklt).mpr (Or.inr (by omega))
  have hLfrom := isPathFrom_slice_le' hP (Nat.zero_le a) ha
  have hRfrom := isPathFrom_slice_le' hP (show c ≤ P.length - 1 by omega) hnlt
  have hIQ : IsPathFrom G (interior Q) (Q[1]'hQ1lt) (Q[Q.length - 2]'hQklt) :=
    isPathFrom_interior hQl (by omega)
  have hmemL : ∀ x : V, x ∈ (P.drop 0).take (a - 0 + 1) ↔
      ∃ (k : ℕ) (hk : k < P.length), k ≤ a ∧ P[k]'hk = x := fun x => by
    rw [mem_slice_iff P (Nat.zero_le a) ha]
    exact ⟨fun ⟨k, hk, _, h2, h3⟩ => ⟨k, hk, h2, h3⟩,
      fun ⟨k, hk, h2, h3⟩ => ⟨k, hk, Nat.zero_le k, h2, h3⟩⟩
  have hmemR : ∀ x : V, x ∈ (P.drop c).take (P.length - 1 - c + 1) ↔
      ∃ (k : ℕ) (hk : k < P.length), c ≤ k ∧ P[k]'hk = x := fun x => by
    rw [mem_slice_iff P (show c ≤ P.length - 1 by omega) hnlt]
    exact ⟨fun ⟨k, hk, h1, _, h3⟩ => ⟨k, hk, h1, h3⟩,
      fun ⟨k, hk, h1, h3⟩ => ⟨k, hk, h1, by omega, h3⟩⟩
  have hmemI : ∀ x : V, x ∈ interior Q ↔
      ∃ (m : ℕ) (hm : m < Q.length), 1 ≤ m ∧ m + 2 ≤ Q.length ∧ Q[m]'hm = x := fun _ =>
    ⟨fun hx => exists_getElem_of_mem_interior hQl hx,
      fun ⟨m, hm, h1, h2, h3⟩ => h3 ▸ getElem_mem_interior hQl hm h1 h2⟩
  have hM : IsPathFrom G (interior Q ++ (P.drop c).take (P.length - 1 - c + 1))
      (Q[1]'hQ1lt) (P[P.length - 1]'hnlt) := by
    refine glue_path hIQ hRfrom ?_ ?_
    · intro x hx hcon
      obtain ⟨k, hk, -, rfl⟩ := (hmemR _).mp hcon
      exact hFP _ (hQint _ hx) (List.getElem_mem hk)
    · intro x hx y hy
      obtain ⟨m, hm, hm1, hm2, rfl⟩ := (hmemI _).mp hx
      obtain ⟨j, hj, hjc, rfl⟩ := (hmemR _).mp hy
      constructor
      · intro hadj
        have hmF : Q[m]'hm ∈ F := hQint _ (getElem_mem_interior hQl hm hm1 hm2)
        have hjle : j ≤ c := (hattRange j hj _ hmF hadj.symm).2
        have hjeq : j = c := by omega
        subst hjeq
        have hadjQ : G.Adj (Q[Q.length - 1]'(by omega)) (Q[m]'hm) := by
          rw [hQlast]; exact hadj.symm
        have hidx := (path_adj_iff hQl (show Q.length - 1 < Q.length by omega) hm).mp hadjQ
        have hmeq : m = Q.length - 2 := by omega
        subst hmeq; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩
        have hm' : m = Q.length - 2 := (List.Nodup.getElem_inj_iff hQnd).mp h1
        have hj' : j = c := (List.Nodup.getElem_inj_iff hnd).mp h2
        subst hm'; subst hj'; exact hadj_cfk.symm
  refine glue_path hLfrom hM ?_ ?_
  · intro x hx hcon
    obtain ⟨i, hi, hia, rfl⟩ := (hmemL _).mp hx
    rw [List.mem_append] at hcon
    rcases hcon with h | h
    · exact hFP _ (hQint _ h) (List.getElem_mem hi)
    · obtain ⟨k, hk, hkc, hk2⟩ := (hmemR _).mp h
      have hki : k = i := (List.Nodup.getElem_inj_iff hnd).mp hk2
      omega
  · intro x hx y hy
    obtain ⟨i, hi, hia, rfl⟩ := (hmemL _).mp hx
    rw [List.mem_append] at hy
    rcases hy with hy | hy
    · obtain ⟨m, hm, hm1, hm2, rfl⟩ := (hmemI _).mp hy
      constructor
      · intro hadj
        have hmF : Q[m]'hm ∈ F := hQint _ (getElem_mem_interior hQl hm hm1 hm2)
        have hia' : a ≤ i := (hattRange i hi _ hmF hadj).1
        have hieq : i = a := by omega
        subst hieq
        have hadjQ : G.Adj (Q[0]'hQpos) (Q[m]'hm) := by rw [hQ0]; exact hadj
        have hidx := (path_adj_iff hQl hQpos hm).mp hadjQ
        have hmeq : m = 1 := by omega
        subst hmeq; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩
        have hi' : i = a := (List.Nodup.getElem_inj_iff hnd).mp h1
        have hm' : m = 1 := (List.Nodup.getElem_inj_iff hQnd).mp h2
        subst hi'; subst hm'; exact hadj_af1
    · obtain ⟨j, hj, hjc, rfl⟩ := (hmemR _).mp hy
      constructor
      · intro hadj
        exact absurd hadj (path_not_adj_of_gap hP hi hj (by omega) (by omega))
      · rintro ⟨-, h2⟩
        refine absurd hf1F (fun hh => hFP _ hh ?_)
        rw [← h2]; exact List.getElem_mem hj

/-- By optimality of `(X, Y, P)`, no vertex of `P` outside `(a, c)` other than `p₁` can be
`Y`-complete. -/
private theorem yComplete_eq_zero_of_outside_slice [Finite V] {G : SimpleGraph V} {X Y : Set V}
    {P Q : List V} {p₁ pₙ : V} {F : Set V} (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (hFP : ∀ f ∈ F, f ∉ P) (hFXY : ∀ f ∈ F, f ∉ X ∪ Y)
    (hFY : ∀ f ∈ F, ¬ VertexComplete G f Y) (hnoX : ∀ f ∈ F, ¬ VertexComplete G f X)
    {a b c : ℕ} (ha : a < P.length) (hb : b < P.length) (hc : c < P.length)
    (hab : a < b) (hbc : b < c) (hbY : VertexComplete G (P[b]'hb) Y)
    (hQfrom : IsPathFrom G Q (P[a]'ha) (P[c]'hc)) (hQ4 : 4 ≤ Q.length)
    (hFeq : F = {z : V | z ∈ interior Q})
    (hattRange : ∀ (j : ℕ) (hj : j < P.length) (f : V), f ∈ F → G.Adj (P[j]'hj) f →
      a ≤ j ∧ j ≤ c)
    {j : ℕ} (hj : j < P.length) (hjor : j ≤ a ∨ c ≤ j) (hjY : VertexComplete G (P[j]'hj) Y) :
    j = 0 := by
  have := Fintype.ofFinite V
  obtain ⟨⟨hXY, hXne, hYne, hXanti, hYanti, hcompl⟩, q₁, q₂, qₙ,
    ⟨hPfrom, hq₂h, hPXY, hPlen⟩, hXuniq0, hq₁Y, -, hq₂Y, hqₙY0⟩ := hopt.1
  have hP : IsPathList G P := hPfrom.1
  have hnd : P.Nodup := path_nodup hP
  have hq₁ : q₁ = p₁ := Option.some_injective _ (hPfrom.2.1.symm.trans hhead)
  have hqn : qₙ = pₙ := Option.some_injective _ (hPfrom.2.2.symm.trans hlast)
  have hXuniq : ∀ v ∈ P, VertexComplete G v X ↔ (v = p₁ ∨ v = pₙ) := fun v hv => by
    rw [← hq₁, ← hqn]; exact hXuniq0 v hv
  have hp₁Y : VertexComplete G p₁ Y := hq₁ ▸ hq₁Y
  have hpₙY : ¬ VertexComplete G pₙ Y := hqn ▸ hqₙY0
  have h0lt : 0 < P.length := by omega
  have h1lt : 1 < P.length := by omega
  have hnlt : P.length - 1 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hpn : P[P.length - 1]'hnlt = pₙ := getElem_last_of_getLast? hlast h0lt
  have hp1 : P[1]'h1lt = q₂ := Option.some_injective _ ((tail_head?_getElem h1lt).symm.trans hq₂h)
  have hQint : ∀ z ∈ interior Q, z ∈ F := fun z hz => by rw [hFeq]; exact hz
  set P' : List V := (P.drop 0).take (a - 0 + 1) ++
    (interior Q ++ (P.drop c).take (P.length - 1 - c + 1)) with hP'def
  have hP'from : IsPathFrom G P' p₁ pₙ := by
    rw [← hp0, ← hpn]
    exact replaced_path_isPathFrom hP ha hc (by omega) hQfrom hQ4 hFeq hFP hattRange
  have hP'l : IsPathList G P' := hP'from.1
  have hmemP' : ∀ x : V, x ∈ P' ↔
      ((∃ (k : ℕ) (hk : k < P.length), (k ≤ a ∨ c ≤ k) ∧ P[k]'hk = x) ∨ x ∈ interior Q) := by
    intro x
    rw [hP'def, List.mem_append, List.mem_append,
      mem_slice_iff P (Nat.zero_le a) ha, mem_slice_iff P (show c ≤ P.length - 1 by omega) hnlt]
    constructor
    · rintro (⟨k, hk, -, h2, h3⟩ | h | ⟨k, hk, h1, -, h3⟩)
      · exact Or.inl ⟨k, hk, Or.inl h2, h3⟩
      · exact Or.inr h
      · exact Or.inl ⟨k, hk, Or.inr h1, h3⟩
    · rintro (⟨k, hk, (h1 | h1), h2⟩ | h)
      · exact Or.inl ⟨k, hk, Nat.zero_le k, h1, h2⟩
      · exact Or.inr (Or.inr ⟨k, hk, h1, by omega, h2⟩)
      · exact Or.inr (Or.inl h)
  have hP'len : P'.length = (a - 0 + 1) + ((Q.length - 2) + (P.length - 1 - c + 1)) := by
    rw [hP'def, List.length_append, List.length_append,
      length_slice P (Nat.zero_le a) ha,
      length_slice P (show c ≤ P.length - 1 by omega) hnlt, length_interior]
  by_contra hj0
  have hwne : P[j]'hj ≠ p₁ :=
    fun heq => hj0 ((List.Nodup.getElem_inj_iff hnd).mp (heq.trans hp0.symm))
  have hjwn : j ≠ P.length - 1 := by rintro rfl; exact hpₙY (hpn ▸ hjY)
  have hP'5 : 5 ≤ P'.length := by rcases hjor with h | h <;> omega
  have hP'1lt : 1 < P'.length := by omega
  have hP'0 : P'[0]'(by omega) = P[0]'h0lt := by
    rw [getElem_zero_of_head? hP'from.2.1 (by omega), hp0]
  have hadj01 : G.Adj (P'[0]'(by omega : 0 < P'.length)) (P'[1]'hP'1lt) :=
    (path_adj_iff hP'l (by omega) hP'1lt).mpr (Or.inl rfl)
  have hP'2 : ¬ VertexComplete G (P'[1]'hP'1lt) Y := by
    rcases (hmemP' _).mp (List.getElem_mem hP'1lt) with ⟨k, hk, -, hkeq⟩ | hint
    · have hadj' : G.Adj (P[0]'h0lt) (P[k]'hk) := by rw [← hP'0, hkeq]; exact hadj01
      have hidx := (path_adj_iff hP h0lt hk).mp hadj'
      have hk1 : k = 1 := by omega
      subst hk1; rw [← hkeq, hp1]; exact hq₂Y
    · exact hFY _ (hQint _ hint)
  have hout5 : ∀ v ∈ P', v ∉ X ∧ v ∉ Y := fun v hv => by
    rcases (hmemP' v).mp hv with ⟨k, hk, -, rfl⟩ | hint
    · exact hPXY _ (List.getElem_mem hk)
    · exact ⟨fun h => hFXY _ (hQint _ hint) (Set.mem_union_left _ h),
        fun h => hFXY _ (hQint _ hint) (Set.mem_union_right _ h)⟩
  have hXcompl : ∀ v ∈ P', VertexComplete G v X ↔ (v = p₁ ∨ v = pₙ) := fun v hv => by
    rcases (hmemP' v).mp hv with ⟨k, hk, -, rfl⟩ | hint
    · exact hXuniq _ (List.getElem_mem hk)
    · refine ⟨fun hvX => absurd hvX (hnoX _ (hQint _ hint)), ?_⟩
      rintro (rfl | rfl)
      · exact absurd (hQint _ hint) (fun h => hFP _ h (mem_of_head?_eq_some hhead))
      · exact absurd (hQint _ hint) (fun h => hFP _ h (mem_of_getLast?_eq_some hlast))
  have hjmem : P[j]'hj ∈ P' := (hmemP' _).mpr (Or.inl ⟨j, hj, hjor, rfl⟩)
  have hpw : IsPseudowheel G X Y P' := isPseudowheel_mk hXY hXne hYne hXanti hYanti hcompl
    hP'from (tail_head?_getElem hP'1lt) hout5 hP'5 hXcompl hp₁Y
    ⟨P[j]'hj, hjmem, hwne, hjY⟩ hP'2 hpₙY
  have hsubset : {v : V | v ∈ P' ∧ VertexComplete G v Y} ⊆
      {v : V | v ∈ P ∧ VertexComplete G v Y} := by
    rintro v ⟨hvP', hvY⟩
    refine ⟨?_, hvY⟩
    rcases (hmemP' v).mp hvP' with ⟨k, hk, -, rfl⟩ | hint
    · exact List.getElem_mem hk
    · exact absurd hvY (hFY _ (hQint _ hint))
  have hbnot : P[b]'hb ∉ {v : V | v ∈ P' ∧ VertexComplete G v Y} := by
    rintro ⟨hbP', -⟩
    rcases (hmemP' _).mp hbP' with ⟨k, hk, hkor, hkeq⟩ | hint
    · have hkb : k = b := (List.Nodup.getElem_inj_iff hnd).mp hkeq
      omega
    · exact hFP _ (hQint _ hint) (List.getElem_mem hb)
  exact hopt.2.1 ⟨X, Y, P', hpw, Set.ncard_lt_ncard
    ((Set.ssubset_iff_of_subset hsubset).mpr
      ⟨P[b]'hb, ⟨List.getElem_mem hb, hbY⟩, hbnot⟩)
    (Set.toFinite _)⟩

/-- When `b₁ < a₂`, gluing the interior of `Q` to the reversed slice `P[b₁..a₂]` gives a hole
having the same `Y`-complete edges as `P`, which is impossible in a Berge graph. -/
private theorem hole_through_interior_absurd [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {X Y : Set V} {P Q : List V} {F : Set V} (hYanti : AnticonnectedSet G Y)
    (hP : IsPathList G P) (h1lt : 1 < P.length) (hP1Y : ¬ VertexComplete G (P[1]'h1lt) Y)
    (hPY : ∀ w ∈ P, w ∉ Y) (hFP : ∀ f ∈ F, f ∉ P) (hFXY : ∀ f ∈ F, f ∉ X ∪ Y)
    (hFY : ∀ f ∈ F, ¬ VertexComplete G f Y) (hQl : IsPathList G Q) (hQ4 : 4 ≤ Q.length)
    (hFeq : F = {z : V | z ∈ interior Q})
    {b₁ a₂ : ℕ} (hb₁lt : b₁ < P.length) (ha₂lt : a₂ < P.length) (hltba : b₁ < a₂)
    (hmid : ∀ (m : ℕ) (hm : m < Q.length), 1 < m → m + 2 < Q.length →
      ∀ (j : ℕ) (hj : j < P.length), G.Adj (P[j]'hj) (Q[m]'hm) → a₂ ≤ j ∧ j ≤ b₁)
    (hf1range : ∀ (j : ℕ) (hj : j < P.length), G.Adj (P[j]'hj) (Q[1]'(by omega)) → j ≤ b₁)
    (hfkrange : ∀ (j : ℕ) (hj : j < P.length), G.Adj (P[j]'hj) (Q[Q.length - 2]'(by omega)) →
      a₂ ≤ j)
    (hadj_f1b₁ : G.Adj (P[b₁]'hb₁lt) (Q[1]'(by omega)))
    (hadj_fka₂ : G.Adj (P[a₂]'ha₂lt) (Q[Q.length - 2]'(by omega)))
    (hloc : ∀ (j : ℕ) (hj : j < P.length), VertexComplete G (P[j]'hj) Y →
      j = 0 ∨ (b₁ ≤ j ∧ j ≤ a₂))
    (hoddP : Odd (yEdges G Y P).ncard) (h3 : 3 ≤ (yEdges G Y P).ncard) : False := by
  have hQnd : Q.Nodup := path_nodup hQl
  have hnd : P.Nodup := path_nodup hP
  have hQ1lt : 1 < Q.length := by omega
  have hQklt : Q.length - 2 < Q.length := by omega
  have hQint : ∀ z ∈ interior Q, z ∈ F := fun z hz => by rw [hFeq]; exact hz
  have hIQ : IsPathFrom G (interior Q) (Q[1]'hQ1lt) (Q[Q.length - 2]'hQklt) :=
    isPathFrom_interior hQl (by omega)
  have hmemI : ∀ x : V, x ∈ interior Q ↔
      ∃ (m : ℕ) (hm : m < Q.length), 1 ≤ m ∧ m + 2 ≤ Q.length ∧ Q[m]'hm = x := fun _ =>
    ⟨fun hx => exists_getElem_of_mem_interior hQl hx,
      fun ⟨m, hm, h1, h2, h3⟩ => h3 ▸ getElem_mem_interior hQl hm h1 h2⟩
  have hslen : ((P.drop b₁).take (a₂ - b₁ + 1)).length = a₂ - b₁ + 1 :=
    length_slice P (le_of_lt hltba) ha₂lt
  have hSrev : IsPathFrom G (((P.drop b₁).take (a₂ - b₁ + 1)).reverse)
      (P[a₂]'ha₂lt) (P[b₁]'hb₁lt) := isPathFrom_reverse (isPathFrom_slice hP hltba ha₂lt)
  have hmemS : ∀ x : V, x ∈ ((P.drop b₁).take (a₂ - b₁ + 1)).reverse ↔
      ∃ (k : ℕ) (hk : k < P.length), b₁ ≤ k ∧ k ≤ a₂ ∧ P[k]'hk = x := fun x => by
    rw [List.mem_reverse, mem_slice_iff P (le_of_lt hltba) ha₂lt]
  set H : List V := interior Q ++ ((P.drop b₁).take (a₂ - b₁ + 1)).reverse with hHdef
  have hHole : IsHoleList G H := by
    refine glue_hole hIQ hSrev ?_ ?_ ?_
    · intro x hx hcon
      obtain ⟨k, hk, -, -, rfl⟩ := (hmemS _).mp hcon
      exact hFP _ (hQint _ hx) (List.getElem_mem hk)
    · intro x hx y hy
      obtain ⟨m, hm, hm1, hm2, rfl⟩ := (hmemI _).mp hx
      obtain ⟨j, hj, hj1, hj2, rfl⟩ := (hmemS _).mp hy
      constructor
      · intro hadj
        rcases Nat.lt_or_ge 1 m with hlt1 | hle1
        · rcases Nat.lt_or_ge (m + 2) Q.length with hlt2 | hge2
          · exfalso; have := hmid m hm hlt1 hlt2 j hj hadj.symm; omega
          · have hmeq : m = Q.length - 2 := by omega
            subst hmeq
            have hja := hfkrange j hj hadj.symm
            have hjeq : j = a₂ := by omega
            subst hjeq; exact Or.inl ⟨rfl, rfl⟩
        · have hmeq : m = 1 := by omega
          subst hmeq
          have hjb := hf1range j hj hadj.symm
          have hjeq : j = b₁ := by omega
          subst hjeq; exact Or.inr ⟨rfl, rfl⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · have hm' : m = Q.length - 2 := (List.Nodup.getElem_inj_iff hQnd).mp h1
          have hj' : j = a₂ := (List.Nodup.getElem_inj_iff hnd).mp h2
          subst hm'; subst hj'; exact hadj_fka₂.symm
        · have hm' : m = 1 := (List.Nodup.getElem_inj_iff hQnd).mp h1
          have hj' : j = b₁ := (List.Nodup.getElem_inj_iff hnd).mp h2
          subst hm'; subst hj'; exact hadj_f1b₁.symm
    · rw [length_interior, List.length_reverse, hslen]; omega
  have hHY : ∀ w ∈ H, w ∉ Y := fun w hw => by
    rw [hHdef, List.mem_append] at hw
    rcases hw with h | h
    · exact fun hc => hFXY _ (hQint _ h) (Set.mem_union_right _ hc)
    · obtain ⟨k, hk, -, -, rfl⟩ := (hmemS _).mp h
      exact hPY _ (List.getElem_mem hk)
  have hIn : ∀ (i : ℕ) (hi : i < P.length), VertexComplete G (P[i]'hi) Y →
      ∀ (j : ℕ) (hj : j < P.length), G.Adj (P[i]'hi) (P[j]'hj) →
      VertexComplete G (P[j]'hj) Y → P[i]'hi ∈ H := by
    intro i hi hiY j hj hadj hjY
    rcases hloc i hi hiY with hi0 | hib
    · exfalso; subst hi0
      have hidx := (path_adj_iff hP hi hj).mp hadj
      have hj1 : j = 1 := by omega
      subst hj1; exact hP1Y hjY
    · rw [hHdef, List.mem_append]
      exact Or.inr ((hmemS _).mpr ⟨i, hi, hib.1, hib.2, rfl⟩)
  have hyeq : yEdges G Y H = yEdges G Y P := by
    have hto : ∀ w ∈ H, VertexComplete G w Y → w ∈ P := fun w hw hwY => by
      rw [hHdef, List.mem_append] at hw
      rcases hw with h | h
      · exact absurd hwY (hFY _ (hQint _ h))
      · obtain ⟨k, hk, -, -, rfl⟩ := (hmemS _).mp h
        exact List.getElem_mem hk
    ext e
    constructor
    · rintro ⟨u, hu, v, hv, rfl, hadj, huY, hvY⟩
      exact ⟨u, hto u hu huY, v, hto v hv hvY, rfl, hadj, huY, hvY⟩
    · rintro ⟨u, hu, v, hv, rfl, hadj, huY, hvY⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      exact ⟨_, hIn i hi huY j hj hadj hvY, _, hIn j hj hvY i hi hadj.symm huY, rfl,
        hadj, huY, hvY⟩
  exact false_of_odd_three_le_yEdges_ncard hBerge hYanti hHole hHY
    (by rw [hyeq]; exact hoddP) (by rw [hyeq]; exact h3)

/-- Removing either end of the interior of an induced path of length at least four leaves a
connected set. -/
private theorem connectedSet_interior_sdiff_ends {G : SimpleGraph V} {Q : List V} {F : Set V}
    (hQl : IsPathList G Q) (hQ4 : 4 ≤ Q.length) (hFeq : F = {z : V | z ∈ interior Q}) :
    ConnectedSet G (F \ {Q[Q.length - 2]'(by omega)}) ∧
      ConnectedSet G (F \ {Q[1]'(by omega)}) := by
  have hQ1lt : 1 < Q.length := by omega
  have hQklt : Q.length - 2 < Q.length := by omega
  have hFmem : ∀ z : V, z ∈ F ↔
      ∃ (m : ℕ) (hm : m < Q.length), 1 ≤ m ∧ m + 2 ≤ Q.length ∧ Q[m]'hm = z := fun z => by
    rw [hFeq]
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun hz => exists_getElem_of_mem_interior hQl hz,
      fun ⟨m, hm, h1, h2, h3⟩ => h3 ▸ getElem_mem_interior hQl hm h1 h2⟩
  constructor
  · have hset : {z : V | z ∈ interior ((Q.drop 0).take (Q.length - 2 - 0 + 1))}
        = F \ {Q[Q.length - 2]'hQklt} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
      rw [mem_interior_slice_iff hQl (by omega : 0 < Q.length - 2) hQklt]
      refine ⟨fun ⟨m, hm, h1, h2, h3⟩ => h3 ▸ ⟨(hFmem _).mpr ⟨m, hm, by omega, by omega, rfl⟩,
          path_ne_of_ne_index hQl hm hQklt (by omega)⟩, fun ⟨hzF, hzne⟩ => ?_⟩
      obtain ⟨m, hm, h1, h2, rfl⟩ := (hFmem z).mp hzF
      refine ⟨m, hm, by omega, ?_, rfl⟩
      by_contra hcon'
      have hmeq : m = Q.length - 2 := by omega
      subst hmeq
      exact hzne rfl
    exact hset ▸ connectedSet_interior (isPathFrom_slice hQl (by omega : 0 < Q.length - 2) hQklt)
  · have hset : {z : V | z ∈ interior ((Q.drop 1).take (Q.length - 1 - 1 + 1))}
        = F \ {Q[1]'hQ1lt} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
      rw [mem_interior_slice_iff hQl (by omega : 1 < Q.length - 1)
        (by omega : Q.length - 1 < Q.length)]
      refine ⟨fun ⟨m, hm, h1, h2, h3⟩ => h3 ▸ ⟨(hFmem _).mpr ⟨m, hm, by omega, by omega, rfl⟩,
          path_ne_of_ne_index hQl hm hQ1lt (by omega)⟩, fun ⟨hzF, hzne⟩ => ?_⟩
      obtain ⟨m, hm, h1, h2, rfl⟩ := (hFmem z).mp hzF
      refine ⟨m, hm, ?_, by omega, rfl⟩
      by_contra hcon'
      have hmeq : m = 1 := by omega
      subst hmeq
      exact hzne rfl
    exact hset ▸ connectedSet_interior (isPathFrom_slice hQl (by omega : 1 < Q.length - 1)
      (by omega))

/-- The attachment bounds `b₁ ≤ b ≤ a₂` of the two shortened interiors of `Q` lead to a
contradiction, either by forcing `yEdges G Y P = ∅` or by yielding a forbidden hole through `F`. -/
private theorem false_of_attachment_bounds [Finite V] {G : SimpleGraph V} {X Y F : Set V}
    {P Q : List V} {b b₁ a₂ : ℕ}
    (hBerge : IsBerge G) (hYanti : AnticonnectedSet G Y) (hP : IsPathList G P)
    (h1lt : 1 < P.length) (hP1Y : ¬ VertexComplete G (P[1]'h1lt) Y)
    (hPY : ∀ w ∈ P, w ∉ Y) (hFP : ∀ f ∈ F, f ∉ P) (hFXY : ∀ f ∈ F, f ∉ X ∪ Y)
    (hFY : ∀ f ∈ F, ¬ VertexComplete G f Y) (hQl : IsPathList G Q) (hQ4 : 4 ≤ Q.length)
    (hFeq : F = {z : V | z ∈ interior Q}) (hblt : b < P.length) (hb1pos : 0 < b)
    (hbY : VertexComplete G (P[b]'hblt) Y) (hb₁lt : b₁ < P.length) (ha₂lt : a₂ < P.length)
    (hb₁_le_b : b₁ ≤ b) (hb_le_a₂ : b ≤ a₂)
    (hb₁att : P[b₁]'hb₁lt ∈ attachments G (F \ {Q[Q.length - 2]'(by omega)}) {z : V | z ∈ P})
    (ha₂att : P[a₂]'ha₂lt ∈ attachments G (F \ {Q[1]'(by omega)}) {z : V | z ∈ P})
    (hmid : ∀ (m : ℕ) (hm : m < Q.length), 1 < m → m + 2 < Q.length →
      ∀ (j : ℕ) (hj : j < P.length), G.Adj (P[j]'hj) (Q[m]'hm) → a₂ ≤ j ∧ j ≤ b₁)
    (hf1range : ∀ (j : ℕ) (hj : j < P.length), G.Adj (P[j]'hj) (Q[1]'(by omega)) → j ≤ b₁)
    (hfkrange : ∀ (j : ℕ) (hj : j < P.length), G.Adj (P[j]'hj) (Q[Q.length - 2]'(by omega)) →
      a₂ ≤ j)
    (hloc : ∀ (j : ℕ) (hj : j < P.length), VertexComplete G (P[j]'hj) Y →
      j = 0 ∨ (b₁ ≤ j ∧ j ≤ a₂))
    (hoddP : Odd (yEdges G Y P).ncard) (h3 : 3 ≤ (yEdges G Y P).ncard) : False := by
  have hQ1lt : 1 < Q.length := by omega
  have hQklt : Q.length - 2 < Q.length := by omega
  have hFmem : ∀ z : V, z ∈ F ↔
      ∃ (m : ℕ) (hm : m < Q.length), 1 ≤ m ∧ m + 2 ≤ Q.length ∧ Q[m]'hm = z := fun z => by
    rw [hFeq]
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun hz => exists_getElem_of_mem_interior hQl hz,
      fun ⟨m, hm, h1, h2, h3⟩ => h3 ▸ getElem_mem_interior hQl hm h1 h2⟩
  rcases eq_or_lt_of_le (le_trans hb₁_le_b hb_le_a₂) with heq | hltba
  · have hb2 : 2 ≤ b := by
      rcases Nat.lt_or_ge b 2 with h | h
      · exfalso
        have hbe : b = 1 := by omega
        subst hbe
        exact hP1Y hbY
      · exact h
    have hempty : yEdges G Y P = ∅ := by
      ext e; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨u, hu, v, hv, rfl, hadj, huY, hvY⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      have hI := hloc i hi huY
      have hJ := hloc j hj hvY
      have hidx := (path_adj_iff hP hi hj).mp hadj
      rcases hI with hI | hI <;> rcases hJ with hJ | hJ <;> omega
    rw [hempty, Set.ncard_empty] at h3
    omega
  · have hadj_f1b₁ : G.Adj (P[b₁]'hb₁lt) (Q[1]'hQ1lt) := by
      obtain ⟨-, z, ⟨hzF, hzne⟩, hadjz⟩ := hb₁att
      obtain ⟨m, hm, hm1, hm2, rfl⟩ := (hFmem z).mp hzF
      rcases Nat.lt_or_ge 1 m with hlt1 | hle1
      · rcases Nat.lt_or_ge (m + 2) Q.length with hlt2 | hge2
        · exfalso; have := hmid m hm hlt1 hlt2 b₁ hb₁lt hadjz; omega
        · exfalso
          have hmeq : m = Q.length - 2 := by omega
          subst hmeq
          exact hzne rfl
      · have hmeq : m = 1 := by omega
        subst hmeq
        exact hadjz
    have hadj_fka₂ : G.Adj (P[a₂]'ha₂lt) (Q[Q.length - 2]'hQklt) := by
      obtain ⟨-, z, ⟨hzF, hzne⟩, hadjz⟩ := ha₂att
      obtain ⟨m, hm, hm1, hm2, rfl⟩ := (hFmem z).mp hzF
      rcases Nat.lt_or_ge (m + 2) Q.length with hlt2 | hge2
      · rcases Nat.lt_or_ge 1 m with hlt1 | hle1
        · exfalso; have := hmid m hm hlt1 hlt2 a₂ ha₂lt hadjz; omega
        · exfalso
          have hmeq : m = 1 := by omega
          subst hmeq
          exact hzne rfl
      · have hmeq : m = Q.length - 2 := by omega
        subst hmeq
        exact hadjz
    exact hole_through_interior_absurd hBerge hYanti hP h1lt hP1Y hPY hFP hFXY hFY hQl
      hQ4 hFeq hb₁lt ha₂lt hltba hmid hf1range hfkrange hadj_f1b₁ hadj_fka₂ hloc hoddP h3

/-- Let `G` be in `F₇`, and let `(X, Y, P)` be an optimal pseudowheel, where `P` runs from `p₁` to
`pₙ`. Let `F` be a smallest connected set off `X ∪ Y` and `P`, with no `Y`-complete vertex, that has
no covering subpath. Then some vertex of `F` is `X`-complete. -/
theorem exists_xComplete_mem_of_minimal [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y : Set V)
    (P : List V) (p₁ pₙ : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (F : Set V) (hmin : IsMinimalUncoveredSet G X Y P p₁ pₙ F) :
    ∃ f ∈ F, VertexComplete G f X := by
  have := Fintype.ofFinite V
  classical
  by_contra hcon0
  push Not at hcon0
  obtain ⟨⟨-, -, -, -, hYanti, -⟩, _, q₂, _,
    ⟨hPfrom, hq₂h, hPXY, hPlen⟩, -, -, -, hq₂Y, -⟩ := hopt.1
  have hP : IsPathList G P := hPfrom.1
  have ⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have h1lt : 1 < P.length := by omega
  have hp1 : P[1]'h1lt = q₂ := Option.some_injective _ ((tail_head?_getElem h1lt).symm.trans hq₂h)
  have ⟨⟨hFout, _, hFY⟩, _, _⟩ := hmin
  have hFP : ∀ f ∈ F, f ∉ P := fun f hf => (hFout f hf).2
  have hFXY : ∀ f ∈ F, f ∉ X ∪ Y := fun f hf => (hFout f hf).1
  have hPY : ∀ w ∈ P, w ∉ Y := fun w hw => (hPXY w hw).2
  obtain ⟨a, b, c, halen, hblt, hclen, Q, hab, hbc, hbY, hQfrom, hQ4, hFeq, hattRange⟩ :=
    exists_attachment_path_of_minimal hG hopt hhead hlast hmin hcon0
  have hQl : IsPathList G Q := hQfrom.1
  have hQpos : 0 < Q.length := by omega
  have hQ1lt : 1 < Q.length := by omega
  have hQklt : Q.length - 2 < Q.length := by omega
  have hQ0 : Q[0]'hQpos = P[a]'halen := getElem_zero_of_head? hQfrom.2.1 hQpos
  have hQlast : Q[Q.length - 1]'(by omega) = P[c]'hclen := getElem_last_of_getLast? hQfrom.2.2 hQpos
  have hFmem : ∀ z : V, z ∈ F ↔
      ∃ (m : ℕ) (hm : m < Q.length), 1 ≤ m ∧ m + 2 ≤ Q.length ∧ Q[m]'hm = z := fun z => by
    rw [hFeq]
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun hz => exists_getElem_of_mem_interior hQl hz,
      fun ⟨m, hm, h1, h2, h3⟩ => h3 ▸ getElem_mem_interior hQl hm h1 h2⟩
  have hf1F : Q[1]'hQ1lt ∈ F := (hFmem _).mpr ⟨1, hQ1lt, le_rfl, by omega, rfl⟩
  have hfkF : Q[Q.length - 2]'hQklt ∈ F :=
    (hFmem _).mpr ⟨Q.length - 2, hQklt, by omega, by omega, rfl⟩
  have hf1fk : Q[1]'hQ1lt ≠ Q[Q.length - 2]'hQklt := path_ne_of_ne_index hQl hQ1lt hQklt (by omega)
  obtain ⟨hconnA, hconnB⟩ := connectedSet_interior_sdiff_ends hQl hQ4 hFeq
  have hcardA : (F \ {Q[Q.length - 2]'hQklt}).ncard < F.ncard :=
    Set.ncard_sdiff_singleton_lt_of_mem hfkF (Set.toFinite F)
  have hcardB : (F \ {Q[1]'hQ1lt}).ncard < F.ncard :=
    Set.ncard_sdiff_singleton_lt_of_mem hf1F (Set.toFinite F)
  have hattA_a : P[a]'halen ∈ attachments G (F \ {Q[Q.length - 2]'hQklt}) {z : V | z ∈ P} :=
    ⟨List.getElem_mem halen, Q[1]'hQ1lt, ⟨hf1F, hf1fk⟩,
      by rw [← hQ0]; exact (path_adj_iff hQl hQpos hQ1lt).mpr (Or.inl rfl)⟩
  have hattB_c : P[c]'hclen ∈ attachments G (F \ {Q[1]'hQ1lt}) {z : V | z ∈ P} :=
    ⟨List.getElem_mem hclen, Q[Q.length - 2]'hQklt, ⟨hfkF, fun h => hf1fk h.symm⟩,
      by rw [← hQlast]
         exact (path_adj_iff hQl (by omega : Q.length - 1 < Q.length) hQklt).mpr
           (Or.inr (by omega))⟩
  obtain ⟨b₁, -, ⟨hb₁lt, hb₁att⟩, hb₁max⟩ := exists_greatest
    (Q := fun k => ∃ h : k < P.length,
      P[k]'h ∈ attachments G (F \ {Q[Q.length - 2]'hQklt}) {z : V | z ∈ P})
    P.length ⟨a, halen, halen, hattA_a⟩
  have hBex : ∃ k, ∃ h : k < P.length,
      P[k]'h ∈ attachments G (F \ {Q[1]'hQ1lt}) {z : V | z ∈ P} := ⟨c, hclen, hattB_c⟩
  obtain ⟨a₂, ha₂lt, ha₂att, ha₂min⟩ : ∃ a₂, ∃ h : a₂ < P.length,
      P[a₂]'h ∈ attachments G (F \ {Q[1]'hQ1lt}) {z : V | z ∈ P} ∧
      ∀ (k : ℕ) (hk : k < P.length), k < a₂ →
        P[k]'hk ∉ attachments G (F \ {Q[1]'hQ1lt}) {z : V | z ∈ P} := by
    obtain ⟨h1, h2⟩ := Nat.find_spec hBex
    exact ⟨Nat.find hBex, h1, h2, fun k hk hka hm => Nat.find_min hBex hka ⟨hk, hm⟩⟩
  have hb₁_le_b : b₁ ≤ b := by
    by_contra hlt'
    exact straddle_absurd_of_minimal hP hmin Set.sdiff_subset hconnA hcardA halen hb₁lt hblt
      hattA_a hb₁att hab (by omega) hbY
  have hb_le_a₂ : b ≤ a₂ := by
    by_contra hlt'
    exact straddle_absurd_of_minimal hP hmin Set.sdiff_subset hconnB hcardB ha₂lt hclen hblt
      ha₂att hattB_c (by omega) hbc hbY
  have hmid : ∀ (m : ℕ) (hm : m < Q.length), 1 < m → m + 2 < Q.length →
      ∀ (j : ℕ) (hj : j < P.length), G.Adj (P[j]'hj) (Q[m]'hm) → a₂ ≤ j ∧ j ≤ b₁ := by
    intro m hm h1 h2 j hj hadj
    have hmF : Q[m]'hm ∈ F := (hFmem _).mpr ⟨m, hm, by omega, by omega, rfl⟩
    refine ⟨?_, hb₁max j hj ⟨hj, ⟨List.getElem_mem hj, _,
      ⟨hmF, path_ne_of_ne_index hQl hm hQklt (by omega)⟩, hadj⟩⟩⟩
    by_contra hlt'
    exact ha₂min j hj (by omega) ⟨List.getElem_mem hj, _,
      ⟨hmF, path_ne_of_ne_index hQl hm hQ1lt (by omega)⟩, hadj⟩
  have hf1range : ∀ (j : ℕ) (hj : j < P.length), G.Adj (P[j]'hj) (Q[1]'hQ1lt) → j ≤ b₁ :=
    fun j hj hadj => hb₁max j hj ⟨hj, ⟨List.getElem_mem hj, _, ⟨hf1F, hf1fk⟩, hadj⟩⟩
  have hfkrange : ∀ (j : ℕ) (hj : j < P.length), G.Adj (P[j]'hj) (Q[Q.length - 2]'hQklt) →
      a₂ ≤ j := fun j hj hadj => by
    by_contra hlt'
    exact ha₂min j hj (by omega) ⟨List.getElem_mem hj, _, ⟨hfkF, fun h => hf1fk h.symm⟩, hadj⟩
  have hloc : ∀ (j : ℕ) (hj : j < P.length), VertexComplete G (P[j]'hj) Y →
      j = 0 ∨ (b₁ ≤ j ∧ j ≤ a₂) := by
    intro j hj hjY
    by_cases hjor : j ≤ a ∨ c ≤ j
    · exact Or.inl (yComplete_eq_zero_of_outside_slice hopt hhead hlast hFP hFXY hFY hcon0
        halen hblt hclen hab hbc hbY hQfrom hQ4 hFeq hattRange hj hjor hjY)
    · refine Or.inr ⟨?_, ?_⟩
      · by_contra hlt'
        exact straddle_absurd_of_minimal hP hmin Set.sdiff_subset hconnA hcardA halen hb₁lt hj
          hattA_a hb₁att (by omega) (by omega) hjY
      · by_contra hlt'
        exact straddle_absurd_of_minimal hP hmin Set.sdiff_subset hconnB hcardB ha₂lt hclen hj
          ha₂att hattB_c (by omega) (by omega) hjY
  have hoddE := odd_completeEdges_of_pseudowheel G hG X Y P hopt.1
  exact false_of_attachment_bounds hBerge hYanti hP h1lt (hp1 ▸ hq₂Y) hPY hFP hFXY hFY hQl hQ4 hFeq
    hblt (by omega) hbY hb₁lt ha₂lt hb₁_le_b hb_le_a₂ hb₁att ha₂att hmid hf1range hfkrange hloc
    hoddE.1.1 hoddE.1.2

end PaperLib.PerfectGraph
