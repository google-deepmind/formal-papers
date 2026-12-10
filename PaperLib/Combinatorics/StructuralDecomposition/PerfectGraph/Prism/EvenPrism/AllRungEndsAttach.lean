/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.AttachedPath
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# All four path ends are attachments

If the attachments of `F` are among the ends of the first two paths and are not local, then the path
given by the theorem on attached paths satisfies its first or third alternative. In both cases all
four ends are attachments.

## Main results

* `rung_ends_subset_attachments`: the four ends are attachments

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Each left triangle vertex lies on its own prism path. -/
private theorem left_end_mem_rung {G : SimpleGraph V} {a b : Fin 3 → V} {R : Fin 3 → List V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2)) (i : Fin 3) : a i ∈ R i := by
  obtain ⟨-, -, -, hP0, hP1, hP2, -, -, -⟩ := id hprism
  fin_cases i
  · exact List.mem_of_mem_head? hP0.2.1
  · exact List.mem_of_mem_head? hP1.2.1
  · exact List.mem_of_mem_head? hP2.2.1

omit [DecidableEq V] [Fintype V] in
/-- Each right triangle vertex lies on its own prism path. -/
private theorem right_end_mem_rung {G : SimpleGraph V} {a b : Fin 3 → V} {R : Fin 3 → List V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2)) (i : Fin 3) : b i ∈ R i := by
  obtain ⟨-, -, -, hP0, hP1, hP2, -, -, -⟩ := id hprism
  fin_cases i
  · exact List.mem_of_mem_getLast? hP0.2.2
  · exact List.mem_of_mem_getLast? hP1.2.2
  · exact List.mem_of_mem_getLast? hP2.2.2

omit [DecidableEq V] [Fintype V] in
/-- An attachment on `R 0` or `R 1` that lies among the four ends must be an end of that path. -/
private theorem eq_end_of_mem_rung {G : SimpleGraph V} {a b : Fin 3 → V} {R : Fin 3 → List V}
    {K F : Set V} (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hsub : ∀ x ∈ attachments G F K, x = a 0 ∨ x = b 0 ∨ x = a 1 ∨ x = b 1)
    {j : Fin 3} (hj : j ≠ 2) {x : V} (hx : x ∈ attachments G F K) (hxj : x ∈ R j) :
    x = a j ∨ x = b j := by
  obtain ⟨htA, htB, hab, -, -, -, -, h02, h12⟩ := id hprism
  have ha2 : a 2 ∈ R 2 := left_end_mem_rung hprism 2
  have hb2 : b 2 ∈ R 2 := right_end_mem_rung hprism 2
  have ha1R0 : a 1 ∉ R 0 := fun hmem => by
    rcases (h02 (a 1) hmem (a 2) ha2).mp (htA 1 2 (by decide)) with ⟨h, -⟩ | ⟨h, -⟩
    · exact (htA 1 0 (by decide)).ne h
    · exact hab 1 0 h
  have hb1R0 : b 1 ∉ R 0 := fun hmem => by
    rcases (h02 (b 1) hmem (b 2) hb2).mp (htB 1 2 (by decide)) with ⟨h, -⟩ | ⟨h, -⟩
    · exact hab 0 1 h.symm
    · exact (htB 1 0 (by decide)).ne h
  have ha0R1 : a 0 ∉ R 1 := fun hmem => by
    rcases (h12 (a 0) hmem (a 2) ha2).mp (htA 0 2 (by decide)) with ⟨h, -⟩ | ⟨h, -⟩
    · exact (htA 0 1 (by decide)).ne h
    · exact hab 0 1 h
  have hb0R1 : b 0 ∉ R 1 := fun hmem => by
    rcases (h12 (b 0) hmem (b 2) hb2).mp (htB 0 2 (by decide)) with ⟨h, -⟩ | ⟨h, -⟩
    · exact hab 1 0 h.symm
    · exact (htB 0 1 (by decide)).ne h
  rcases hsub x hx with rfl | rfl | rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · exact Or.inl rfl
  · exact absurd hxj ha0R1
  · exact Or.inr rfl
  · exact absurd hxj hb0R1
  · exact absurd hxj ha1R0
  · exact Or.inl rfl
  · exact absurd hxj hb1R0
  · exact Or.inr rfl

omit [DecidableEq V] [Fintype V] in
/-- From a path outcome avoiding `R 2`, the permutation fixes `2` and the other ends attach. -/
private theorem relabelled_ends_attach_of_outcome {G : SimpleGraph V} {a b a' b' : Fin 3 → V}
    {R R' : Fin 3 → List V} {K F : Set V} {f : List V} {f₁ fn : V} {σ : Equiv.Perm (Fin 3)}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (hR₃ : ∀ v ∈ attachments G F K, v ∉ R 2)
    (hsub : ∀ x ∈ attachments G F K, x = a 0 ∨ x = b 0 ∨ x = a 1 ∨ x = b 1)
    (hf : IsPathFrom G f f₁ fn) (hfF : ∀ v ∈ f, v ∈ F)
    (hR'eq : R' = fun i => R (σ i))
    (hab'eq : ((a' = fun i => a (σ i)) ∧ (b' = fun i => b (σ i))) ∨
      ((a' = fun i => b (σ i)) ∧ (b' = fun i => a (σ i))))
    (hcase :
      (∃ u u' : V, u ∈ R' 0 ∧ u' ∈ R' 0 ∧ G.Adj u u' ∧ G.Adj f₁ u ∧ G.Adj f₁ u' ∧
          ∃ w w' : V, w ∈ R' 1 ∧ w' ∈ R' 1 ∧ G.Adj w w' ∧ G.Adj fn w ∧ G.Adj fn w' ∧
            (∀ x ∈ f, ∀ k ∈ K, G.Adj x k →
              (x = f₁ ∧ (k = u ∨ k = u')) ∨ (x = fn ∧ (k = w ∨ k = w'))) ∧
            Appears G (⊤ : SimpleGraph (Fin 4))) ∨
        (2 ≤ f.length ∧ (∀ i : Fin 3, G.Adj f₁ (a' i)) ∧ (∀ i : Fin 3, G.Adj fn (b' i)) ∧
          (∀ x ∈ f, ∀ k ∈ K, G.Adj x k →
            (x = f₁ ∧ ∃ i : Fin 3, k = a' i) ∨ (x = fn ∧ ∃ i : Fin 3, k = b' i))) ∨
        (2 ≤ f.length ∧ G.Adj f₁ (a' 0) ∧ G.Adj f₁ (a' 1) ∧
          G.Adj fn (b' 0) ∧ G.Adj fn (b' 1) ∧
          (∀ x ∈ f, ∀ k ∈ K, G.Adj x k →
            (x = f₁ ∧ (k = a' 0 ∨ k = a' 1)) ∨ (x = fn ∧ (k = b' 0 ∨ k = b' 1)))) ∨
        (G.Adj f₁ (a' 0) ∧ G.Adj f₁ (a' 1) ∧ (∃ y ∈ R' 2, y ≠ a' 2 ∧ G.Adj fn y) ∧
          (∀ x ∈ f, ∀ k ∈ K, k ≠ a' 2 → G.Adj x k →
            (x = f₁ ∧ (k = a' 0 ∨ k = a' 1)) ∨ (x = fn ∧ k ∈ R' 2)))) :
    σ 2 = 2 ∧ ∀ i : Fin 3, i ≠ 2 →
      a (σ i) ∈ attachments G F K ∧ b (σ i) ∈ attachments G F K := by
  have hf₁ : f₁ ∈ f := List.mem_of_mem_head? hf.2.1
  have hfn : fn ∈ f := List.mem_of_mem_getLast? hf.2.2
  have hR'mem : ∀ i : Fin 3, R' i = R (σ i) := fun i => by rw [hR'eq]
  have ha'b' : ∀ i : Fin 3,
      (a' i = a (σ i) ∧ b' i = b (σ i)) ∨ (a' i = b (σ i) ∧ b' i = a (σ i)) := by
    intro i
    rcases hab'eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
    · exact Or.inr ⟨by rw [h1], by rw [h2]⟩
  have ha'mem : ∀ i : Fin 3, a' i ∈ R (σ i) := by
    intro i
    rcases ha'b' i with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact left_end_mem_rung hprism (σ i)
    · exact right_end_mem_rung hprism (σ i)
  have hb'mem : ∀ i : Fin 3, b' i ∈ R (σ i) := by
    intro i
    rcases ha'b' i with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
    · exact right_end_mem_rung hprism (σ i)
    · exact left_end_mem_rung hprism (σ i)
  have attach : ∀ (x z : V) (i : Fin 3), x ∈ R i → z ∈ f → G.Adj z x →
      x ∈ attachments G F K := by
    intro x z i hxi hz hadj
    refine ⟨?_, z, hfF z hz, hadj.symm⟩
    rw [hK]
    fin_cases i
    · exact Or.inl (Or.inl hxi)
    · exact Or.inl (Or.inr hxi)
    · exact Or.inr hxi
  have noR2 : ∀ (x z : V), x ∈ R 2 → z ∈ f → G.Adj z x → False := fun x z hx2 hz hadj =>
    hR₃ x (attach x z 2 hx2 hz hadj) hx2
  have hσ2 : σ 0 ≠ 2 → σ 1 ≠ 2 → σ 2 = 2 := by
    intro h0 h1
    have hex : σ (σ.symm 2) = 2 := Equiv.apply_symm_apply σ 2
    rcases (show σ.symm 2 = 0 ∨ σ.symm 2 = 1 ∨ σ.symm 2 = 2 by omega) with h | h | h
    · rw [h] at hex; exact absurd hex h0
    · rw [h] at hex; exact absurd hex h1
    · rw [h] at hex; exact hex
  have pairback : ∀ i : Fin 3, a' i ∈ attachments G F K → b' i ∈ attachments G F K →
      a (σ i) ∈ attachments G F K ∧ b (σ i) ∈ attachments G F K := by
    intro i h1 h2
    rcases ha'b' i with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨e1 ▸ h1, e2 ▸ h2⟩
    · exact ⟨e2 ▸ h2, e1 ▸ h1⟩
  rcases hcase with h1 | h2 | h3 | h4
  · obtain ⟨u, u', hu, hu', huu', hf1u, hf1u', w, w', hw, hw', hww', hfnw, hfnw', -, -⟩ := h1
    rw [hR'mem 0] at hu hu'
    rw [hR'mem 1] at hw hw'
    have hs0 : σ 0 ≠ 2 := fun h => noR2 u f₁ (h ▸ hu) hf₁ hf1u
    have hs1 : σ 1 ≠ 2 := fun h => noR2 w fn (h ▸ hw) hfn hfnw
    have hends : ∀ (j : Fin 3) (p q : V), j ≠ 2 → p ∈ R j → q ∈ R j → G.Adj p q →
        p ∈ attachments G F K → q ∈ attachments G F K →
        a j ∈ attachments G F K ∧ b j ∈ attachments G F K := by
      intro j p q hj hp hq hpq hpa hqa
      rcases eq_end_of_mem_rung hprism hsub hj hpa hp with rfl | rfl <;>
        rcases eq_end_of_mem_rung hprism hsub hj hqa hq with rfl | rfl
      · exact absurd rfl hpq.ne
      · exact ⟨hpa, hqa⟩
      · exact ⟨hqa, hpa⟩
      · exact absurd rfl hpq.ne
    refine ⟨hσ2 hs0 hs1, fun i hi => ?_⟩
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact hends (σ 0) u u' hs0 hu hu' huu'
        (attach u f₁ (σ 0) hu hf₁ hf1u) (attach u' f₁ (σ 0) hu' hf₁ hf1u')
    · exact hends (σ 1) w w' hs1 hw hw' hww'
        (attach w fn (σ 1) hw hfn hfnw) (attach w' fn (σ 1) hw' hfn hfnw')
  · obtain ⟨-, hA, -, -⟩ := h2
    have hex : σ (σ.symm 2) = 2 := Equiv.apply_symm_apply σ 2
    have hm := ha'mem (σ.symm 2)
    rw [hex] at hm
    exact (noR2 (a' (σ.symm 2)) f₁ hm hf₁ (hA (σ.symm 2))).elim
  · obtain ⟨-, h1a0, h1a1, hnb0, hnb1, -⟩ := h3
    have hs0 : σ 0 ≠ 2 := fun h => noR2 (a' 0) f₁ (h ▸ ha'mem 0) hf₁ h1a0
    have hs1 : σ 1 ≠ 2 := fun h => noR2 (a' 1) f₁ (h ▸ ha'mem 1) hf₁ h1a1
    refine ⟨hσ2 hs0 hs1, fun i hi => ?_⟩
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact pairback 0 (attach (a' 0) f₁ (σ 0) (ha'mem 0) hf₁ h1a0)
        (attach (b' 0) fn (σ 0) (hb'mem 0) hfn hnb0)
    · exact pairback 1 (attach (a' 1) f₁ (σ 1) (ha'mem 1) hf₁ h1a1)
        (attach (b' 1) fn (σ 1) (hb'mem 1) hfn hnb1)
  · obtain ⟨h1a0, h1a1, ⟨y, hy, -, hfny⟩, -⟩ := h4
    exfalso
    have hex : σ (σ.symm 2) = 2 := Equiv.apply_symm_apply σ 2
    rcases (show σ.symm 2 = 0 ∨ σ.symm 2 = 1 ∨ σ.symm 2 = 2 by omega) with h | h | h
    · have h0 : σ 0 = 2 := by rw [← h]; exact hex
      exact noR2 (a' 0) f₁ (h0 ▸ ha'mem 0) hf₁ h1a0
    · have h0 : σ 1 = 2 := by rw [← h]; exact hex
      exact noR2 (a' 1) f₁ (h0 ▸ ha'mem 1) hf₁ h1a1
    · rw [h] at hex
      rw [hR'mem 2, hex] at hy
      exact noR2 y fn hy hfn hfny

omit [DecidableEq V] [Fintype V] in
/-- If `F` is connected with no major vertex, its attachments are not local, none lie on the third
path, and all are among `a 0, b 0, a 1, b 1`, then all four of these vertices are attachments. -/
theorem rung_ends_subset_attachments [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (a b : Fin 3 → V) (R : Fin 3 → List V) (K F : Set V)
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (hFK : F ⊆ Kᶜ) (hFconn : ConnectedSet G F)
    (hmaj : ∀ v ∈ F, ¬ MajorForPrism G a b v)
    (hFloc : ¬ LocalForPrism a b (R 0) (R 1) (R 2) (attachments G F K))
    (hR₃ : ∀ v ∈ attachments G F K, v ∉ R 2)
    (hsub : ∀ x ∈ attachments G F K, x = a 0 ∨ x = b 0 ∨ x = a 1 ∨ x = b 1) :
    ({a 0, b 0, a 1, b 1} : Set V) ⊆ attachments G F K := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨f, f₁, fn, hf, hfF, -, a', b', R', σ, hR'eq, hab'eq, hcase⟩ :=
    exists_prismPathOutcome_of_nonlocal G hG a b R K F hprism hK hFK hFconn hFloc hmaj
  obtain ⟨hs2, hkey⟩ :=
    relabelled_ends_attach_of_outcome hprism hK hR₃ hsub hf hfF hR'eq hab'eq hcase
  have main : ∀ j : Fin 3, j ≠ 2 → a j ∈ attachments G F K ∧ b j ∈ attachments G F K := by
    intro j hj
    have hji : σ.symm j ≠ 2 := by
      intro h
      have : σ (σ.symm j) = σ 2 := by rw [h]
      rw [Equiv.apply_symm_apply, hs2] at this
      exact hj this
    have := hkey (σ.symm j) hji
    rwa [Equiv.apply_symm_apply] at this
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact (main 0 (by decide)).1
  · exact (main 0 (by decide)).2
  · exact (main 1 (by decide)).1
  · exact (main 1 (by decide)).2

end PaperLib.PerfectGraph
