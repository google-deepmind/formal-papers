/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import Mathlib.Tactic.TypeStar

/-!
# Adding a set to one strip of a maximal strip system

The proof of the attachment theorem for strip systems ends three of its steps by building a larger
`J`-strip system, against maximality. In each case a set `F` outside the system is added to one
strip `S u v`, a part `Au` of `F` is added to `N u`, and a part `Av` is added to `N v`. This file
checks once that the result is a strip system. Suppose that every edge from `F` to another strip
goes from `Au` to `N u` or from `Av` to `N v`, and that the vertices of `Au` and `Av` are complete
to the parts of `N u` and `N v` in the other strips. Suppose also that every vertex of the new strip
lies on a rung of the new system. Then the new pair satisfies the axioms of a strip system and has a
larger vertex set, which contradicts maximality.

## Main results

* `false_of_enlarge_strip_by_set`: the enlarged system contradicts maximality

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Disjoint edges remain anticomplete after enlarging `S u v` by `F`. -/
private theorem enlarge_strip_anticomplete {V U : Type*} {G : SimpleGraph V}
    {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V} (hSN : IsJStripSystem G J S N) {u v : U}
    (huv : J.Adj u v) {F Au Av : Set V} {S' : U → U → Set V}
    (hS'other : ∀ (x y : U), J.Adj x y → s(x, y) ≠ s(u, v) → S' x y = S x y)
    (hattach : ∀ f ∈ F, ∀ (w x : U), J.Adj w x → s(w, x) ≠ s(u, v) → ∀ y ∈ S w x, G.Adj f y →
      f ∈ Au ∧ y ∈ N u ∨ f ∈ Av ∧ y ∈ N v)
    (hS'eq : ∀ (x y : U), s(x, y) = s(u, v) → S' x y = S u v ∪ F)
    {x y w z : U} (hxy : J.Adj x y) (hwz : J.Adj w z) (hnd : [x, y, w, z].Nodup) :
    G.IsAntiCompleteBetween (S' x y) (S' w z) := by
  have hne4 : ∀ a b c d : U, [a, b, c, d].Nodup → a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := fun a b c d h =>
    ⟨by rintro rfl; simp at h, by rintro rfl; simp at h,
      by rintro rfl; simp at h, by rintro rfl; simp at h⟩
  have hFanti_of : ∀ (a b : U), J.Adj a b → s(a, b) ≠ s(u, v) →
      u ≠ a → u ≠ b → v ≠ a → v ≠ b → G.IsAntiCompleteBetween F (S a b) := by
    intro a b hab habuv hua hub hva hvb f hf y' hy' hadj
    rcases hattach f hf a b hab habuv y' hy' hadj with ⟨-, hyN⟩ | ⟨-, hyN⟩
    · have hempty := strip_inter_N_eq_empty hSN hab hua hub
      rw [Set.eq_empty_iff_forall_notMem] at hempty
      exact hempty y' ⟨hy', hyN⟩
    · have hempty := strip_inter_N_eq_empty hSN hab hva hvb
      rw [Set.eq_empty_iff_forall_notMem] at hempty
      exact hempty y' ⟨hy', hyN⟩
  obtain ⟨hxw, hxz, hyw, hyz⟩ := hne4 x y w z hnd
  have hxywz : s(x, y) ≠ s(w, z) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hxw h1
    · exact hxz h1
  by_cases hxyuv : s(x, y) = s(u, v)
  · have hwzuv : s(w, z) ≠ s(u, v) := fun h => hxywz (hxyuv.trans h.symm)
    have hnduv : [u, v, w, z].Nodup := by
      rcases Sym2.eq_iff.mp hxyuv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst x; subst y; exact hnd
      · subst x; subst y; exact (List.Perm.nodup_iff (List.Perm.swap v u [w, z])).mpr hnd
    obtain ⟨huw, huz, hvw, hvz⟩ := hne4 u v w z hnduv
    rw [hS'eq x y hxyuv, hS'other w z hwz hwzuv]
    intro a ha b hb hab
    rcases ha with ha | ha
    · exact IsJStripSystem.anticomplete hSN _ _ _ _ huv hwz hnduv ha hb hab
    · exact hFanti_of w z hwz hwzuv huw huz hvw hvz ha hb hab
  · by_cases hwzuv : s(w, z) = s(u, v)
    · have hndxyuv : [x, y, u, v].Nodup := by
        rcases Sym2.eq_iff.mp hwzuv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · subst w; subst z; exact hnd
        · subst w; subst z
          have hxyne : x ≠ y := hxy.ne
          have huvne : u ≠ v := huv.ne
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
            or_false, not_or]
          tauto
      obtain ⟨hxu, hxv, hyu, hyv⟩ := hne4 x y u v hndxyuv
      rw [hS'other x y hxy hxyuv, hS'eq w z hwzuv]
      intro a ha b hb hab
      rcases hb with hb | hb
      · exact IsJStripSystem.anticomplete hSN _ _ _ _ hxy huv hndxyuv ha hb hab
      · exact hFanti_of x y hxy hxyuv hxu.symm hyu.symm hxv.symm hyv.symm hb ha hab.symm
    · rw [hS'other x y hxy hxyuv, hS'other w z hwz hwzuv]
      exact IsJStripSystem.anticomplete hSN _ _ _ _ hxy hwz hnd

/-- Completeness and endpoint conditions hold between the enlarged strip `S' u₁ v₁` and another
strip `S' u₁ w` sharing the end `u₁`. -/
private theorem enlarge_strip_shared_end_left {V U : Type*} {G : SimpleGraph V}
    {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V} (hSN : IsJStripSystem G J S N)
    {u₁ v₁ w : U} (huv : J.Adj u₁ v₁) (huw : J.Adj u₁ w) (hvw : v₁ ≠ w)
    {F A₁ A₂ : Set V} {S' : U → U → Set V} {N' : U → Set V}
    (hS'uv : S' u₁ v₁ = S u₁ v₁ ∪ F) (hS'uw : S' u₁ w = S u₁ w)
    (hN'u : N' u₁ = N u₁ ∪ A₁) (hN'sub : N u₁ ⊆ N' u₁)
    (hN'inter : N' u₁ ∩ S' u₁ w = N u₁ ∩ S u₁ w)
    (hFN : Disjoint F (N u₁))
    (hattach : ∀ f ∈ F, ∀ y ∈ S u₁ w, G.Adj f y → (f ∈ A₁ ∧ y ∈ N u₁) ∨ (f ∈ A₂ ∧ y ∈ N v₁))
    (hAcomplete : ∀ p ∈ A₁, ∀ y ∈ N u₁ ∩ S u₁ w, G.Adj p y) :
    G.IsCompleteBetween (N' u₁ ∩ S' u₁ v₁) (N' u₁ ∩ S' u₁ w) ∧
      ∀ p ∈ S' u₁ v₁, ∀ q ∈ S' u₁ w, G.Adj p q → p ∈ N' u₁ ∧ q ∈ N' u₁ := by
  rw [hN'inter]
  constructor
  · intro p ⟨hpN, hpS⟩ q hq
    rw [hN'u] at hpN
    rw [hS'uv] at hpS
    rcases hpN with hpN | hpA
    · have hpSuv : p ∈ S u₁ v₁ :=
        hpS.elim id fun hpF => False.elim ((Set.disjoint_left.mp hFN hpF) hpN)
      exact stripSystemNuv_complete hSN huv huw hvw ⟨hpN, hpSuv⟩ hq
    · exact hAcomplete p hpA q hq
  · intro p hp q hq hadj
    rw [hS'uv] at hp
    rw [hS'uw] at hq
    rcases hp with hp | hp
    · obtain ⟨hpNu, hqNu⟩ := mem_N_of_adj hSN huv huw hvw hp hq hadj
      exact ⟨hN'sub hpNu, hN'sub hqNu⟩
    · rcases hattach p hp q hq hadj with ⟨hpA, hqNu⟩ | ⟨-, hqNv⟩
      · rw [hN'u]
        exact ⟨Or.inr hpA, Or.inl hqNu⟩
      · have hempty := strip_inter_N_eq_empty hSN huw huv.ne' hvw
        rw [Set.eq_empty_iff_forall_notMem] at hempty
        exact False.elim (hempty q ⟨hq, hqNv⟩)

/-- Completeness and endpoint conditions at a shared end `x` hold for the enlarged strip system. -/
private theorem enlarge_strip_shared_end {V U : Type*} {G : SimpleGraph V}
    {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V} (hSN : IsJStripSystem G J S N) {u v : U}
    (huv : J.Adj u v) {F Au Av : Set V} {S' : U → U → Set V} {N' : U → Set V}
    (hS'uv : S' u v = S u v ∪ F) (hS'vu : S' v u = S u v ∪ F)
    (hS'other : ∀ (x y : U), J.Adj x y → s(x, y) ≠ s(u, v) → S' x y = S x y)
    (hN'u : N' u = N u ∪ Au) (hN'v : N' v = N v ∪ Av)
    (hattach : ∀ f ∈ F, ∀ (w x : U), J.Adj w x → s(w, x) ≠ s(u, v) → ∀ y ∈ S w x, G.Adj f y →
      f ∈ Au ∧ y ∈ N u ∨ f ∈ Av ∧ y ∈ N v)
    (hAucomplete : ∀ (w : U), J.Adj u w → w ≠ v → ∀ p ∈ Au, ∀ y ∈ N u ∩ S u w, G.Adj p y)
    (hAvcomplete : ∀ (w : U), J.Adj v w → w ≠ u → ∀ p ∈ Av, ∀ y ∈ N v ∩ S v w, G.Adj p y)
    (hFN : ∀ (w : U), Disjoint F (N w)) (hN'sub : ∀ (w : U), N w ⊆ N' w)
    (hN'inter : ∀ (w x y : U), J.Adj x y → s(x, y) ≠ s(u, v) → N' w ∩ S' x y = N w ∩ S x y)
    {x y w : U} (hxy : J.Adj x y) (hxw : J.Adj x w) (hyw : y ≠ w) :
    G.IsCompleteBetween (N' x ∩ S' x y) (N' x ∩ S' x w) ∧
      ∀ p ∈ S' x y, ∀ q ∈ S' x w, G.Adj p q → p ∈ N' x ∧ q ∈ N' x := by
  have hxyw : s(x, y) ≠ s(x, w) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨-, h2⟩ | ⟨h1, h2⟩
    · exact hyw h2
    · exact hyw (h2.trans h1)
  have hS'vu' : S' v u = S v u ∪ F := by rw [IsJStripSystem.symm hSN _ _ huv.symm]; exact hS'vu
  have hside : ∀ {x y w : U} (hxy : J.Adj x y) (hxw : J.Adj x w) (hyw : y ≠ w),
      s(x, y) = s(u, v) → s(x, w) ≠ s(u, v) →
      G.IsCompleteBetween (N' x ∩ S' x y) (N' x ∩ S' x w) ∧
        ∀ p ∈ S' x y, ∀ q ∈ S' x w, G.Adj p q → p ∈ N' x ∧ q ∈ N' x := by
    intro a b c hab hac hbc habuv hacuv
    rcases Sym2.eq_iff.mp habuv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst a; subst b
      exact enlarge_strip_shared_end_left hSN huv hac hbc hS'uv (hS'other u c hac hacuv)
        hN'u (hN'sub u) (hN'inter u u c hac hacuv) (hFN u)
        (fun f hf q hq hadj => hattach f hf u c hac hacuv q hq hadj)
        (hAucomplete c hac hbc.symm)
    · subst a; subst b
      exact enlarge_strip_shared_end_left hSN huv.symm hac hbc hS'vu' (hS'other v c hac hacuv)
        hN'v (hN'sub v) (hN'inter v v c hac hacuv) (hFN v)
        (fun f hf q hq hadj => (hattach f hf v c hac hacuv q hq hadj).symm)
        (hAvcomplete c hac hbc.symm)
  by_cases hxyuv : s(x, y) = s(u, v)
  · exact hside hxy hxw hyw hxyuv (fun h => hxyw (hxyuv.trans h.symm))
  · by_cases hxwuv : s(x, w) = s(u, v)
    · obtain ⟨hcomp, hadj⟩ := hside hxw hxy hyw.symm hxwuv hxyuv
      exact ⟨fun p hp q hq => (hcomp hq hp).symm,
        fun p hp q hq hpq => (hadj q hq p hp hpq.symm).symm⟩
    · rw [hN'inter x x y hxy hxyuv, hN'inter x x w hxw hxwuv]
      refine ⟨stripSystemNuv_complete hSN hxy hxw hyw, fun p hp q hq hadj => ?_⟩
      rw [hS'other x y hxy hxyuv] at hp
      rw [hS'other x w hxw hxwuv] at hq
      obtain ⟨hpN, hqN⟩ := mem_N_of_adj hSN hxy hxw hyw hp hq hadj
      exact ⟨hN'sub x hpN, hN'sub x hqN⟩

/-- Adding `F` to the strip of `uv`, `Au` to `N u` and `Av` to `N v` gives a `J`-strip system
`(S', N')`. -/
private theorem isJStripSystem_of_enlarge_strip {V U : Type*} {G : SimpleGraph V}
    {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V} (hSN : IsJStripSystem G J S N) {u v : U}
    (huv : J.Adj u v) {F Au Av : Set V} (hAu : Au ⊆ F) (hAv : Av ⊆ F) {S' : U → U → Set V}
    {N' : U → Set V} (hS'uv : S' u v = S u v ∪ F) (hS'vu : S' v u = S u v ∪ F)
    (hS'other : ∀ (x y : U), J.Adj x y → s(x, y) ≠ s(u, v) → S' x y = S x y)
    (hN'u : N' u = N u ∪ Au) (hN'v : N' v = N v ∪ Av)
    (hN'other : ∀ (w : U), w ≠ u → w ≠ v → N' w = N w)
    (hattach : ∀ f ∈ F, ∀ (w x : U), J.Adj w x → s(w, x) ≠ s(u, v) → ∀ y ∈ S w x, G.Adj f y →
      f ∈ Au ∧ y ∈ N u ∨ f ∈ Av ∧ y ∈ N v)
    (hAucomplete : ∀ (w : U), J.Adj u w → w ≠ v → ∀ p ∈ Au, ∀ y ∈ N u ∩ S u w, G.Adj p y)
    (hAvcomplete : ∀ (w : U), J.Adj v w → w ≠ u → ∀ p ∈ Av, ∀ y ∈ N v ∩ S v w, G.Adj p y)
    (hcover : ∀ x ∈ S u v ∪ F, ∃ R, IsUVRung G J S' N' u v R ∧ x ∈ R)
    (hFstrip : ∀ (x y : U), J.Adj x y → Disjoint F (S x y)) (hFN : ∀ (w : U), Disjoint F (N w))
    (hS'eq : ∀ (x y : U), s(x, y) = s(u, v) → S' x y = S u v ∪ F)
    (hmono : ∀ (x y : U), J.Adj x y → S x y ⊆ S' x y)
    (hS'symm : ∀ (x y : U), J.Adj x y → S' x y = S' y x)
    (hN'sub : ∀ (w : U), N w ⊆ N' w)
    (hN'inter : ∀ (w x y : U), J.Adj x y → s(x, y) ≠ s(u, v) → N' w ∩ S' x y = N w ∩ S x y)
    (holdrung : ∀ (x y : U) (R : List V), IsUVRung G J S N x y R → IsUVRung G J S' N' x y R)
    (hrevrung : ∀ (x y : U) (R : List V), J.Adj x y → IsUVRung G J S' N' x y R →
      IsUVRung G J S' N' y x R.reverse) :
    IsJStripSystem G J S' N' := by
  refine ⟨hS'symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y w z hxy hwz hne
    by_cases h1 : s(x, y) = s(u, v)
    · have h2 : s(w, z) ≠ s(u, v) := fun hc => hne (h1.trans hc.symm)
      rw [hS'eq x y h1, hS'other w z hwz h2]
      exact Set.disjoint_union_left.mpr
        ⟨IsJStripSystem.disjoint hSN _ _ _ _ huv hwz (fun hc => hne (h1.trans hc)), hFstrip w z hwz⟩
    · by_cases h2 : s(w, z) = s(u, v)
      · rw [hS'other x y hxy h1, hS'eq w z h2]
        exact Set.disjoint_union_right.mpr
          ⟨IsJStripSystem.disjoint hSN _ _ _ _ hxy huv (fun hc => hne (hc.trans h2.symm)), (hFstrip
              x y hxy).symm⟩
      · rw [hS'other x y hxy h1, hS'other w z hwz h2]
        exact IsJStripSystem.disjoint hSN _ _ _ _ hxy hwz hne
  · intro a z hz
    have hold : ∀ w : U, z ∈ N w → z ∈ ⋃ (b : U) (_ : J.Adj w b), S' w b := by
      intro w hw
      have := IsJStripSystem.subset_iUnion hSN w hw
      simp only [Set.mem_iUnion] at this ⊢
      obtain ⟨b, hb, hzb⟩ := this
      exact ⟨b, hb, hmono w b hb hzb⟩
    by_cases hu : a = u
    · subst hu; rw [hN'u] at hz
      rcases hz with hz | hz
      · exact hold a hz
      · simp only [Set.mem_iUnion]; exact ⟨v, huv, by rw [hS'uv]; exact Or.inr (hAu hz)⟩
    by_cases hv : a = v
    · subst hv; rw [hN'v] at hz
      rcases hz with hz | hz
      · exact hold a hz
      · simp only [Set.mem_iUnion]; exact ⟨u, huv.symm, by rw [hS'vu]; exact Or.inr (hAv hz)⟩
    · rw [hN'other a hu hv] at hz; exact hold a hz
  · intro x y hxy z hz
    by_cases h : s(x, y) = s(u, v)
    · rw [hS'eq x y h] at hz
      obtain ⟨R, hR, hzR⟩ := hcover z hz
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨R, hR, hzR⟩
      · exact ⟨R.reverse, hrevrung y x R huv hR, by rw [List.mem_reverse]; exact hzR⟩
    · rw [hS'other x y hxy h] at hz
      obtain ⟨R, hR, hzR⟩ := IsJStripSystem.exists_rung hSN _ _ hxy _ hz
      exact ⟨R, holdrung x y R hR, hzR⟩
  · intro x y w z hxy hwz hnd
    exact enlarge_strip_anticomplete hSN huv hS'other hattach hS'eq hxy hwz hnd
  · intro x y w hxy hxw hyw
    exact enlarge_strip_shared_end hSN huv hS'uv hS'vu hS'other hN'u hN'v hattach hAucomplete
      hAvcomplete hFN hN'sub hN'inter hxy hxw hyw
  · obtain ⟨R₀, hR₀rung, hR₀par⟩ := IsJStripSystem.exists_special_rungs hSN
    exact ⟨R₀, fun x y hxy => holdrung x y (R₀ x y) (hR₀rung x y hxy), hR₀par⟩

/-- Basic monotonicity, symmetry, `N'`-agreement, and rung-preservation facts for an enlarged strip
system. -/
private theorem enlarge_strip_bookkeeping {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U}
    {S : U → U → Set V} {N : U → Set V} (hSN : IsJStripSystem G J S N) {u v : U} (huv : J.Adj u v)
    {F Au Av : Set V} (hFdisj : Disjoint F (stripSystemVertices J S))
    (hAu : Au ⊆ F) (hAv : Av ⊆ F) {S' : U → U → Set V} {N' : U → Set V}
    (hS'uv : S' u v = S u v ∪ F) (hS'vu : S' v u = S u v ∪ F)
    (hS'other : ∀ x y : U, J.Adj x y → s(x, y) ≠ s(u, v) → S' x y = S x y)
    (hN'u : N' u = N u ∪ Au) (hN'v : N' v = N v ∪ Av)
    (hN'other : ∀ w : U, w ≠ u → w ≠ v → N' w = N w) :
    (∀ x y : U, J.Adj x y → Disjoint F (S x y)) ∧
      (∀ w : U, Disjoint F (N w)) ∧
      (∀ x y : U, s(x, y) = s(u, v) → S x y = S u v) ∧
      (∀ x y : U, s(x, y) = s(u, v) → S' x y = S u v ∪ F) ∧
      (∀ x y : U, J.Adj x y → S x y ⊆ S' x y) ∧
      (∀ x y : U, J.Adj x y → S' x y = S' y x) ∧
      (∀ w : U, N w ⊆ N' w) ∧
      (∀ w x y : U, J.Adj x y → s(x, y) ≠ s(u, v) → N' w ∩ S' x y = N w ∩ S x y) ∧
      (∀ x y : U, ∀ R : List V, IsUVRung G J S N x y R → IsUVRung G J S' N' x y R) ∧
      (∀ x y : U, ∀ R : List V, J.Adj x y → IsUVRung G J S' N' x y R →
        IsUVRung G J S' N' y x R.reverse) := by
  have hFnotV : ∀ f ∈ F, f ∉ stripSystemVertices J S := fun f hf hfV =>
    (Set.disjoint_left.mp hFdisj hf) hfV
  have hFstrip : ∀ x y : U, J.Adj x y → Disjoint F (S x y) := fun x y h =>
    Set.disjoint_left.mpr fun f hf hfS => hFnotV f hf (strip_subset_vertices h hfS)
  have hFN : ∀ w : U, Disjoint F (N w) := fun w =>
    Set.disjoint_left.mpr fun f hf hfN => hFnotV f hf (N_subset_vertices hSN w hfN)
  have hnotF : ∀ x y : U, J.Adj x y → ∀ z ∈ S x y, z ∉ F := fun x y hxy z hz hzF =>
    (Set.disjoint_left.mp (hFstrip x y hxy) hzF) hz
  have hSeq : ∀ x y : U, s(x, y) = s(u, v) → S x y = S u v := fun x y h => by
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact (IsJStripSystem.symm hSN _ _ huv).symm
  have hS'eq : ∀ x y : U, s(x, y) = s(u, v) → S' x y = S u v ∪ F := fun x y h => by
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hS'uv
    · rw [h1, h2]; exact hS'vu
  have hmono : ∀ x y : U, J.Adj x y → S x y ⊆ S' x y := by
    intro x y hxy
    by_cases h : s(x, y) = s(u, v)
    · rw [hS'eq x y h, hSeq x y h]; exact Set.subset_union_left
    · rw [hS'other x y hxy h]
  have hS'symm : ∀ x y : U, J.Adj x y → S' x y = S' y x := by
    intro x y hxy
    by_cases h : s(x, y) = s(u, v)
    · rw [hS'eq x y h, hS'eq y x (by rwa [Sym2.eq_swap])]
    · rw [hS'other x y hxy h, hS'other y x hxy.symm (by rwa [Sym2.eq_swap])]
      exact IsJStripSystem.symm hSN _ _ hxy
  have hN'mem : ∀ (w : U) (z : V), z ∉ F → (z ∈ N' w ↔ z ∈ N w) := by
    intro w z hz
    by_cases hu : w = u
    · subst hu; rw [hN'u]; exact ⟨fun h => h.elim id fun h' => absurd (hAu h') hz, Or.inl⟩
    by_cases hv : w = v
    · subst hv; rw [hN'v]; exact ⟨fun h => h.elim id fun h' => absurd (hAv h') hz, Or.inl⟩
    · rw [hN'other w hu hv]
  have hN'sub : ∀ w : U, N w ⊆ N' w := fun w z hz =>
    (hN'mem w z (fun hzF => (Set.disjoint_left.mp (hFN w) hzF) hz)).mpr hz
  have hN'inter : ∀ w x y : U, J.Adj x y → s(x, y) ≠ s(u, v) →
      N' w ∩ S' x y = N w ∩ S x y := by
    intro w x y hxy h
    rw [hS'other x y hxy h]
    ext z
    exact ⟨fun hz => ⟨(hN'mem w z (hnotF x y hxy z hz.2)).mp hz.1, hz.2⟩,
      fun hz => ⟨(hN'mem w z (hnotF x y hxy z hz.2)).mpr hz.1, hz.2⟩⟩
  have holdrung : ∀ x y : U, ∀ R : List V, IsUVRung G J S N x y R → IsUVRung G J S' N' x y R := by
    rintro x y R ⟨hxy, s, t, hpath, hsub, hs, ht⟩
    exact ⟨hxy, s, t, hpath, fun z hz => hmono x y hxy (hsub z hz),
      fun z hz => by rw [hN'mem x z (hnotF x y hxy z (hsub z hz))]; exact hs z hz,
      fun z hz => by rw [hN'mem y z (hnotF x y hxy z (hsub z hz))]; exact ht z hz⟩
  have hrevrung : ∀ x y : U, ∀ R : List V, J.Adj x y → IsUVRung G J S' N' x y R →
      IsUVRung G J S' N' y x R.reverse := by
    rintro x y R hxy ⟨-, s, t, hpath, hsub, hs, ht⟩
    refine ⟨hxy.symm, t, s, isPathFrom_reverse hpath, ?_, ?_, ?_⟩
    · intro z hz; rw [List.mem_reverse] at hz; rw [← hS'symm x y hxy]; exact hsub z hz
    · intro z hz; rw [List.mem_reverse] at hz; exact ht z hz
    · intro z hz; rw [List.mem_reverse] at hz; exact hs z hz
  exact ⟨hFstrip, hFN, hSeq, hS'eq, hmono, hS'symm, hN'sub, hN'inter, holdrung, hrevrung⟩

/-- Let `(S, N)` be a maximal `J`-strip system, let `uv` be an edge of `J`, and let `F` be a
nonempty set disjoint from the vertex set of the system, with subsets `Au` and `Av`. Let `(S', N')`
agree with `(S, N)`, except that `S' u v = S' v u = S u v ∪ F`, `N' u = N u ∪ Au` and `N' v = N v ∪
Av`. Suppose every edge from `F` to a strip `S w x` with `wx ≠ uv` goes from `Au` to `N u` or from
`Av` to `N v`. Suppose the vertices of `Au` are complete to `N u ∩ S u w` for every neighbour `w ≠
v` of `u`, and the vertices of `Av` are complete to `N v ∩ S v w` for every neighbour `w ≠ u` of
`v`. If every vertex of `S u v ∪ F` lies on a `uv`-rung of `(S', N')`, then we get a contradiction.
-/
theorem false_of_enlarge_strip_by_set {V U : Type*}
    (G : SimpleGraph V) (J : SimpleGraph U)
    (S : U → U → Set V) (N : U → Set V)
    (hSN : IsJStripSystem G J S N) (hmax : MaximalStripSystem G J S N)
    (u v : U) (huv : J.Adj u v)
    (F : Set V) (hFne : F.Nonempty) (hFdisj : Disjoint F (stripSystemVertices J S))
    (Au Av : Set V) (hAu : Au ⊆ F) (hAv : Av ⊆ F)
    (S' : U → U → Set V) (N' : U → Set V)
    (hS'uv : S' u v = S u v ∪ F) (hS'vu : S' v u = S u v ∪ F)
    (hS'other : ∀ x y : U, J.Adj x y → s(x, y) ≠ s(u, v) → S' x y = S x y)
    (hN'u : N' u = N u ∪ Au) (hN'v : N' v = N v ∪ Av)
    (hN'other : ∀ w : U, w ≠ u → w ≠ v → N' w = N w)
    (hattach : ∀ f ∈ F, ∀ w x : U, J.Adj w x → s(w, x) ≠ s(u, v) → ∀ y ∈ S w x, G.Adj f y →
      (f ∈ Au ∧ y ∈ N u) ∨ (f ∈ Av ∧ y ∈ N v))
    (hAucomplete : ∀ w : U, J.Adj u w → w ≠ v → ∀ p ∈ Au, ∀ y ∈ N u ∩ S u w, G.Adj p y)
    (hAvcomplete : ∀ w : U, J.Adj v w → w ≠ u → ∀ p ∈ Av, ∀ y ∈ N v ∩ S v w, G.Adj p y)
    (hcover : ∀ x ∈ S u v ∪ F, ∃ R : List V, IsUVRung G J S' N' u v R ∧ x ∈ R) :
    False := by
  classical
  have hFnotV : ∀ f ∈ F, f ∉ stripSystemVertices J S := fun f hf hfV =>
    (Set.disjoint_left.mp hFdisj hf) hfV
  obtain ⟨hFstrip, hFN, hSeq, hS'eq, hmono, hS'symm, hN'sub, hN'inter, holdrung, hrevrung⟩ :=
    enlarge_strip_bookkeeping hSN huv hFdisj hAu hAv hS'uv hS'vu hS'other hN'u hN'v hN'other
  have hnew : IsJStripSystem G J S' N' :=
    isJStripSystem_of_enlarge_strip hSN huv hAu hAv hS'uv hS'vu hS'other hN'u hN'v hN'other hattach
      hAucomplete hAvcomplete hcover hFstrip hFN hS'eq hmono hS'symm hN'sub hN'inter holdrung
      hrevrung
  refine hmax ⟨S', N', hnew, ⟨?_, ?_⟩, ?_, hN'sub⟩
  · intro z hz
    rw [mem_stripSystemVertices_iff] at hz ⊢
    obtain ⟨x, y, hxy, hzxy⟩ := hz
    exact ⟨x, y, hxy, hmono x y hxy hzxy⟩
  · obtain ⟨f, hf⟩ := hFne
    intro hsub
    refine hFnotV f hf ?_
    exact hsub (by
      rw [mem_stripSystemVertices_iff]
      exact ⟨u, v, huv, by rw [hS'uv]; exact Or.inr hf⟩)
  · intro x y hxy
    by_cases h : s(x, y) = s(u, v)
    · rw [hS'eq x y h, hSeq x y h, Set.union_inter_distrib_right]
      have h1 : S u v ∩ stripSystemVertices J S = S u v :=
        Set.inter_eq_left.mpr (strip_subset_vertices huv)
      have h2 : F ∩ stripSystemVertices J S = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro z hz
        exact hFnotV z hz.1 hz.2
      rw [h1, h2, Set.union_empty]
    · rw [hS'other x y hxy h]
      exact Set.inter_eq_left.mpr (strip_subset_vertices hxy)

end PaperLib.PerfectGraph
