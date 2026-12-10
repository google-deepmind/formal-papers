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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.AvoidedThirdPath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.SingleVertexAttachments
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.BanisterPrism
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.SelectedRungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.VertexOntoTriangle
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Neighbours of a vertex on a step

Let `F` be a connected set with a vertex `v`, attached to a banister and a step-connected strip. If
`v` has a neighbour on a step, then it is adjacent to both left ends of the step and to no other
vertex of the step. Otherwise the banister and the step form a prism, and the attachments of `F`
give a nonlocal set with no major vertex, which contradicts the theorem on paths attached to a
prism.

## Main results

* `adj_left_ends_of_adj_step`: the neighbours on a step

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Swapping the two rungs of a step gives a step. -/
private theorem step_symm {G : SimpleGraph V} {A C B : Set V}
    {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V}
    (h : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) :
    IsStep G A C B a₂ R₂ b₂ a₁ R₁ b₁ := by
  obtain ⟨h₁, h₂, hd, he⟩ := h
  refine ⟨h₂, h₁, fun x hx hx' => hd x hx' hx, ?_⟩
  intro x hx y hy
  rw [SimpleGraph.adj_comm, he y hy x hx]
  exact or_congr and_comm and_comm

/-- A nonempty bounded predicate on `ℕ` has a least witness. -/
private theorem exists_least_bounded {Q : ℕ → Prop} (n : ℕ)
    (h : ∃ k, k < n ∧ Q k) : ∃ k, k < n ∧ Q k ∧ ∀ m, m < k → ¬ Q m := by
  classical
  obtain ⟨k, hk, hQ⟩ := h
  have hex : ∃ m, Q m := ⟨k, hQ⟩
  exact ⟨Nat.find hex, lt_of_le_of_lt (Nat.find_min' hex hQ) hk, Nat.find_spec hex,
    fun m hm => Nat.find_min hex hm⟩

omit [Fintype V] [DecidableEq V] in
/-- Membership in `p.take k` characterized by index. -/
private theorem mem_take_iff (p : List V) (k : ℕ) (x : V) :
    x ∈ p.take k ↔ ∃ (i : ℕ) (hi : i < p.length), i < k ∧ p[i]'hi = x := by
  constructor
  · intro hx
    obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_take, lt_min_iff] at hi
    exact ⟨i, hi.2, hi.1, by rw [← hix, List.getElem_take]⟩
  · rintro ⟨i, hi, hik, rfl⟩
    exact List.mem_iff_getElem.mpr ⟨i, by rw [List.length_take, lt_min_iff]; exact ⟨hik, hi⟩,
      List.getElem_take⟩

omit [Fintype V] [DecidableEq V] in
/-- If every neighbour of `w` in `{x, y, z}` equals `c`, then `w` has fewer than two neighbours in
`{x, y, z}`. -/
private theorem not_two_le_ncard {G : SimpleGraph V} {x y z c w : V}
    (hx : G.Adj w x → x = c) (hy : G.Adj w y → y = c) (hz : G.Adj w z → z = c) :
    ¬ (2 ≤ (({x, y, z} : Set V) ∩ G.neighborSet w).ncard) := by
  have hsub : ({x, y, z} : Set V) ∩ G.neighborSet w ⊆ ({c} : Set V) := by
    rintro t ⟨ht, hn⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
    rcases ht with rfl | rfl | rfl
    · exact hx hn
    · exact hy hn
    · exact hz hn
  intro htwo
  have hcard := Set.ncard_le_ncard hsub (Set.finite_singleton c)
  rw [Set.ncard_singleton] at hcard
  omega

omit [Fintype V] [DecidableEq V] in
/-- A banister and a step form a prism with the banister as the middle rung. -/
private theorem formPrism_mid {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ a₁ b₁ a₂ b₂ : V} {R₀ R₁ R₂ : List V}
    (hban : IsBanister G A C B a₀ R₀ b₀)
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) :
    FormPrism G ![a₁, a₀, a₂] ![b₁, b₀, b₂] R₁ R₀ R₂ := by
  have hbase := formPrism_of_banister_and_step hban hstep
  let aa : Fin 3 → V := ![a₁, a₂, a₀]
  let bb : Fin 3 → V := ![b₁, b₂, b₀]
  let RR : Fin 3 → List V := ![R₁, R₂, R₀]
  have hbase' : FormPrism G aa bb (RR 0) (RR 1) (RR 2) := hbase
  let σ : Equiv.Perm (Fin 3) := Equiv.swap (1 : Fin 3) 2
  have hp := formPrism_perm hbase' σ
  have hσ0 : σ 0 = 0 := by decide
  have hσ1 : σ 1 = 2 := by decide
  have hσ2 : σ 2 = 1 := by decide
  have haa : (fun i => aa (σ i)) = ![a₁, a₀, a₂] := by
    funext i
    rcases fin3_cases i with rfl | rfl | rfl
    · rw [hσ0]; rfl
    · rw [hσ1]; rfl
    · rw [hσ2]; rfl
  have hbb : (fun i => bb (σ i)) = ![b₁, b₀, b₂] := by
    funext i
    rcases fin3_cases i with rfl | rfl | rfl
    · rw [hσ0]; rfl
    · rw [hσ1]; rfl
    · rw [hσ2]; rfl
  have hRR : (fun i => RR (σ i)) = ![R₁, R₀, R₂] := by
    funext i
    rcases fin3_cases i with rfl | rfl | rfl
    · rw [hσ0]; rfl
    · rw [hσ1]; rfl
    · rw [hσ2]; rfl
  rw [haa, hbb, hRR] at hp
  exact hp

omit [DecidableEq V] [Fintype V] in
/-- The prefix of `P` before its first intersection with `R₀` is connected, disjoint from the
prism `K`, contains `v`, is anticomplete to `A ∪ B ∪ C` away from `v`, and attaches to
`R₀ \ {a₀}`. -/
private theorem prefix_before_banister_data {G : SimpleGraph V}
    {A C B : Set V} (hS : StepConnected G A C B)
    {a₀ b₀ : V} {R₀ : List V} (hban : IsBanister G A C B a₀ R₀ b₀)
    {v : V} (hvB : VertexAnticomplete G v B)
    {P : List V} (hP : IsPathFrom G P v b₀)
    (hPavoid : ∀ w ∈ P, w ∉ (A ∪ B ∪ C) ∪ ({a₀} : Set V))
    (hPint : G.IsAntiCompleteBetween {w : V | w ∈ interior P} (A ∪ B ∪ C))
    {a₁ : V} {R₁ : List V} {b₁ a₂ : V} {R₂ : List V} {b₂ : V}
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (hn₁ : ∃ x ∈ R₁, G.Adj v x) :
    let K : Set V := {x : V | x ∈ R₁} ∪ {x : V | x ∈ R₀} ∪ {x : V | x ∈ R₂}
    ∃ F : Set V, F ⊆ Kᶜ ∧ ConnectedSet G F ∧ v ∈ F ∧
      (∀ x ∈ F, x ≠ v → VertexAnticomplete G x (A ∪ B ∪ C)) ∧
      ∃ z ∈ attachments G F K, z ∈ R₀ ∧ z ≠ a₀ := by
  classical
  obtain ⟨hR₀path, -, -, hright, hR₀int⟩ := id hban
  obtain ⟨hr₁, hr₂, -, -⟩ := id hstep
  have hb₀R₀ : b₀ ∈ R₀ := (isPathFrom_ends_mem hR₀path).2
  have hvP : v ∈ P := mem_of_head?_eq_some hP.2.1
  have hva₀ : v ≠ a₀ := fun he => hPavoid v hvP (Or.inr (Set.mem_singleton_iff.mpr he))
  have hvb₀ : v ≠ b₀ := by
    obtain ⟨b, hbB⟩ := hS.nonempty.2
    rintro rfl
    exact hvB b hbB (hright.complete b hbB)
  have hvR₀ : v ∉ R₀ := by
    intro hvR
    obtain ⟨x, hxR, hvx⟩ := hn₁
    exact hR₀int ((mem_interior_iff_of_pathFrom hR₀path).mpr ⟨hvR, hva₀, hvb₀⟩)
      (rung_mem_strip hr₁ x hxR) hvx
  have hPlen : 0 < P.length := path_length_pos hP.1
  have hPzero : P[0]'hPlen = v := getElem_zero_of_head? hP.2.1 hPlen
  have hPlast : P[P.length - 1]'(by omega) = b₀ := getElem_last_of_getLast? hP.2.2 hPlen
  obtain ⟨k, hk, ⟨hk', hkR₀⟩, hkmin⟩ :=
    exists_least_bounded (Q := fun i => ∃ hi : i < P.length, P[i]'hi ∈ R₀) P.length
      ⟨P.length - 1, by omega, by omega, by rw [hPlast]; exact hb₀R₀⟩
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [hPzero] at hkR₀
      exact (hvR₀ hkR₀).elim
    · exact hkpos
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  let F : Set V := {x : V | x ∈ P.take (j + 1)}
  let K : Set V := {x : V | x ∈ R₁} ∪ {x : V | x ∈ R₀} ∪ {x : V | x ∈ R₂}
  have hFnotR₀ : ∀ x ∈ P.take (j + 1), x ∉ R₀ := by
    intro x hx hxR
    obtain ⟨i, hi, hij, rfl⟩ := (mem_take_iff P (j + 1) x).mp hx
    exact hkmin i hij ⟨hi, hxR⟩
  have hFnotS : ∀ x ∈ P.take (j + 1), x ∉ A ∪ B ∪ C := fun x hx hxS =>
    hPavoid x (List.mem_of_mem_take hx) (Or.inl hxS)
  have hvF : v ∈ F := (mem_take_iff P (j + 1) v).mpr ⟨0, hPlen, by omega, hPzero⟩
  have hFanti : ∀ x ∈ F, x ≠ v → VertexAnticomplete G x (A ∪ B ∪ C) := by
    intro x hx hxv
    obtain ⟨i, hi, hij, hix⟩ := (mem_take_iff P (j + 1) x).mp hx
    have hi0 : 1 ≤ i := by
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact (hxv (hix ▸ hPzero)).elim
      · exact hi0
    rw [← hix]
    exact hPint (getElem_mem_interior hP.1 hi hi0 (by omega))
  have hFK : F ⊆ Kᶜ := by
    intro x hx
    simp only [K, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq]
    rintro ((hx₁ | hx₀) | hx₂)
    · exact hFnotS x hx (rung_mem_strip hr₁ x hx₁)
    · exact hFnotR₀ x hx hx₀
    · exact hFnotS x hx (rung_mem_strip hr₂ x hx₂)
  have hFconn : ConnectedSet G F :=
    connectedSet_setOf_mem_of_isPathList (isPathList_take hP.1 (by omega))
  have hzatt : P[j + 1]'hk' ∈ attachments G F K :=
    ⟨Or.inl (Or.inr hkR₀), P[j]'(by omega),
      (mem_take_iff P (j + 1) _).mpr ⟨j, by omega, by omega, rfl⟩,
      (path_adj_succ hP.1 (i := j) hk').symm⟩
  have hznea₀ : P[j + 1]'hk' ≠ a₀ := fun he =>
    hPavoid _ (List.getElem_mem hk') (Or.inr (Set.mem_singleton_iff.mpr he))
  exact ⟨F, hFK, hFconn, hvF, hFanti, P[j + 1]'hk', hzatt, hkR₀, hznea₀⟩

omit [DecidableEq V] [Fintype V] in
/-- The prefix of `P` before its first intersection with the banister `R₀` is a connected set
disjoint from the prism `K = R₁ ∪ R₀ ∪ R₂`, with nonlocal attachments and no major vertex. -/
private theorem prefix_before_banister_nonlocal_nonmajor {G : SimpleGraph V}
    {A C B : Set V} (hS : StepConnected G A C B)
    {a₀ b₀ : V} {R₀ : List V} (hban : IsBanister G A C B a₀ R₀ b₀)
    {v : V} (hvB : VertexAnticomplete G v B)
    {P : List V} (hP : IsPathFrom G P v b₀)
    (hPavoid : ∀ w ∈ P, w ∉ (A ∪ B ∪ C) ∪ ({a₀} : Set V))
    (hPint : G.IsAntiCompleteBetween {w : V | w ∈ interior P} (A ∪ B ∪ C))
    {a₁ : V} {R₁ : List V} {b₁ a₂ : V} {R₂ : List V} {b₂ : V}
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (hn₁ : ∃ x ∈ R₁, G.Adj v x) :
    let K : Set V := {x : V | x ∈ R₁} ∪ {x : V | x ∈ R₀} ∪ {x : V | x ∈ R₂}
    ∃ F : Set V, F ⊆ Kᶜ ∧ ConnectedSet G F ∧
      (∀ x ∈ F, x ≠ v → VertexAnticomplete G x (A ∪ B ∪ C)) ∧
      ¬ LocalForPrism ![a₁, a₀, a₂] ![b₁, b₀, b₂] R₁ R₀ R₂ (attachments G F K) ∧
      (∀ y ∈ F, ¬ MajorForPrism G ![a₁, a₀, a₂] ![b₁, b₀, b₂] y) := by
  classical
  obtain ⟨hR₀path, hR₀avoid, -, -, -⟩ := id hban
  obtain ⟨hr₁, hr₂, hdisj, -⟩ := id hstep
  have hb₀R₀ : b₀ ∈ R₀ := (isPathFrom_ends_mem hR₀path).2
  have hb₂R₂ : b₂ ∈ R₂ := (isPathFrom_ends_mem hr₂.isPathFrom).2
  have ha₁A : a₁ ∈ A := hr₁.left_mem
  have hb₁B : b₁ ∈ B := hr₁.right_mem
  have ha₂A : a₂ ∈ A := hr₂.left_mem
  have hb₂B : b₂ ∈ B := hr₂.right_mem
  let K : Set V := {x : V | x ∈ R₁} ∪ {x : V | x ∈ R₀} ∪ {x : V | x ∈ R₂}
  obtain ⟨F, hFK, hFconn, hvF, hFanti, z, hzatt, hzR₀, hznea₀⟩ :=
    prefix_before_banister_data hS hban hvB hP hPavoid hPint hstep hn₁
  obtain ⟨x, hxR₁, hvx⟩ := hn₁
  have hxb₁ : x ≠ b₁ := fun he => hvB b₁ hb₁B (he ▸ hvx)
  have hxatt : x ∈ attachments G F K := ⟨Or.inl (Or.inl hxR₁), v, hvF, hvx.symm⟩
  have hznotS : z ∉ A ∪ B ∪ C := hR₀avoid z hzR₀
  have hxS : x ∈ A ∪ B ∪ C := rung_mem_strip hr₁ x hxR₁
  have hFloc : ¬ LocalForPrism ![a₁, a₀, a₂] ![b₁, b₀, b₂] R₁ R₀ R₂ (attachments G F K) := by
    rintro (h | h | h | h | h)
    · exact hznotS (rung_mem_strip hr₁ _ (h hzatt))
    · exact hR₀avoid x (h hxatt) hxS
    · exact hznotS (rung_mem_strip hr₂ _ (h hzatt))
    · have hz := h hzatt
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with hz | hz | hz
      · exact hznotS (hz ▸ Or.inl (Or.inl ha₁A))
      · exact hznea₀ hz
      · exact hznotS (hz ▸ Or.inl (Or.inl ha₂A))
    · have hx' := h hxatt
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Set.mem_insert_iff, Set.mem_singleton_iff] at hx'
      rcases hx' with hx' | hx' | hx'
      · exact hxb₁ hx'
      · exact hR₀avoid b₀ hb₀R₀ (hx' ▸ hxS)
      · exact hdisj x hxR₁ (hx' ▸ hb₂R₂)
  have hFmaj : ∀ y ∈ F, ¬ MajorForPrism G ![a₁, a₀, a₂] ![b₁, b₀, b₂] y := by
    intro y hy hmaj
    have htwo := hmaj.2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons] at htwo
    apply not_two_le_ncard (x := b₁) (y := b₀) (z := b₂) (c := b₀) (w := y) _ _ _ htwo
    · intro hyb
      by_cases hyv : y = v
      · exact (hvB b₁ hb₁B (hyv ▸ hyb)).elim
      · exact (hFanti y hy hyv b₁ (Or.inl (Or.inr hb₁B)) hyb).elim
    · exact fun _ => rfl
    · intro hyb
      by_cases hyv : y = v
      · exact (hvB b₂ hb₂B (hyv ▸ hyb)).elim
      · exact (hFanti y hy hyv b₂ (Or.inl (Or.inr hb₂B)) hyb).elim
  exact ⟨F, hFK, hFconn, hFanti, hFloc, hFmaj⟩

omit [DecidableEq V] [Fintype V] in
/-- If `v` has a neighbour on one rung `R₁` of a step, it also has a neighbour on the other rung
`R₂`. -/
private theorem other_rung_neighbor [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K ∧
        NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    (A C B : Set V) (hS : StepConnected G A C B)
    (a₀ b₀ : V) (R₀ : List V) (hban : IsBanister G A C B a₀ R₀ b₀)
    (v : V) (hvB : VertexAnticomplete G v B)
    (P : List V) (hP : IsPathFrom G P v b₀)
    (hPavoid : ∀ w ∈ P, w ∉ (A ∪ B ∪ C) ∪ ({a₀} : Set V))
    (hPint : G.IsAntiCompleteBetween {w : V | w ∈ interior P} (A ∪ B ∪ C))
    (a₁ : V) (R₁ : List V) (b₁ : V) (a₂ : V) (R₂ : List V) (b₂ : V)
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (hn₁ : ∃ x ∈ R₁, G.Adj v x) :
    ∃ y ∈ R₂, G.Adj v y := by
  have := Fintype.ofFinite V
  classical
  let K : Set V := {x : V | x ∈ R₁} ∪ {x : V | x ∈ R₀} ∪ {x : V | x ∈ R₂}
  obtain ⟨F, hFK, hFconn, hFanti, hFloc, hFmaj⟩ :=
    prefix_before_banister_nonlocal_nonmajor hS hban hvB hP hPavoid hPint hstep hn₁
  have hform : FormPrism G ![a₁, a₀, a₂] ![b₁, b₀, b₂] R₁ R₀ R₂ := formPrism_mid hban hstep
  by_contra hnone
  push Not at hnone
  have hR₃ : ∀ y ∈ attachments G F K, y ∉ R₂ := by
    intro y hy hyR₂
    obtain ⟨-, f, hf, hyf⟩ := hy
    by_cases hfv : f = v
    · subst f
      exact hnone y hyR₂ hyf.symm
    · exact hFanti f hf hfv y (rung_mem_strip hstep.rung₂ y hyR₂) hyf.symm
  have hKeq : K = {x : V | x ∈ (![R₁, R₀, R₂] : Fin 3 → List V) 0} ∪
      {x : V | x ∈ (![R₁, R₀, R₂] : Fin 3 → List V) 1} ∪
      {x : V | x ∈ (![R₁, R₀, R₂] : Fin 3 → List V) 2} := rfl
  have hatt := attachments_eq_rung_ends_of_none_in_third G hG hK4
    ![a₁, a₀, a₂] ![b₁, b₀, b₂] ![R₁, R₀, R₂] K F hform hKeq hFK hFconn (fun _ => hFmaj) hFloc hR₃
  have hb₁att : b₁ ∈ attachments G F K := by
    rw [hatt.2]
    exact Set.mem_insert_of_mem _ (Set.mem_insert b₁ _)
  obtain ⟨-, f, hf, hb₁f⟩ := hb₁att
  by_cases hfv : f = v
  · subst f
    exact hvB b₁ hstep.rung₁.right_mem hb₁f.symm
  · exact hFanti f hf hfv b₁ (Or.inl (Or.inr hstep.rung₁.right_mem)) hb₁f.symm

omit [DecidableEq V] [Fintype V] in
/-- Between `P.drop 1` and a subset `Q` of a rung `R`, the only possible edge is `(b₀, b)`. -/
private theorem edge_drop_one_rung_iff {G : SimpleGraph V} {A C B : Set V}
    {b₀ v a b : V} {P R Q : List V}
    (hright : IsRightStar G A C B b₀) (hP : IsPathFrom G P v b₀)
    (hPint : G.IsAntiCompleteBetween {w : V | w ∈ interior P} (A ∪ B ∪ C))
    (hPtailNeV : ∀ x ∈ P.drop 1, x ≠ v)
    (hr : IsRungOfStrip G A C B a R b) (hsub : ∀ y ∈ Q, y ∈ R) :
    ∀ x ∈ P.drop 1, ∀ y ∈ Q, (G.Adj x y ↔ (x = b₀ ∧ y = b)) := by
  intro x hx y hy
  have hyR : y ∈ R := hsub y hy
  have hyS : y ∈ A ∪ B ∪ C := rung_mem_strip hr y hyR
  constructor
  · intro hxy
    by_cases hxb : x = b₀
    · refine ⟨hxb, ?_⟩
      subst x
      have hyB : y ∈ B := by
        rcases hyS with (hyA | hyB) | hyC
        · exact (hright.anticomplete y (Or.inl hyA) hxy).elim
        · exact hyB
        · exact (hright.anticomplete y (Or.inr hyC) hxy).elim
      exact hr.eq_right y hyR hyB
    · have hxint : x ∈ interior P :=
        (mem_interior_iff_of_pathFrom hP).mpr
          ⟨List.mem_of_mem_drop hx, hPtailNeV x hx, hxb⟩
      exact (hPint hxint hyS hxy).elim
  · rintro ⟨rfl, rfl⟩
    exact hright.complete _ hr.right_mem

omit [DecidableEq V] [Fintype V] in
/-- Once both step rungs contain a neighbour, a further neighbour away from the left end of `R₁`
links `v` onto the right triangle, contradicting the lemma on vertices linked onto a triangle. -/
private theorem extra_neighbor_contradiction [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hban : IsBanister G A C B a₀ R₀ b₀)
    (v : V) (hvB : VertexAnticomplete G v B)
    (P : List V) (hP : IsPathFrom G P v b₀)
    (hPavoid : ∀ w ∈ P, w ∉ (A ∪ B ∪ C) ∪ ({a₀} : Set V))
    (hPint : G.IsAntiCompleteBetween {w : V | w ∈ interior P} (A ∪ B ∪ C))
    (a₁ : V) (R₁ : List V) (b₁ : V) (a₂ : V) (R₂ : List V) (b₂ : V)
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (hn₁ : ∃ x ∈ R₁, x ≠ a₁ ∧ G.Adj v x)
    (hn₂ : ∃ x ∈ R₂, G.Adj v x) : False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨-, -, -, hright, -⟩ := id hban
  obtain ⟨hr₁, hr₂, hdisj, hcross⟩ := id hstep
  obtain ⟨hPpath, hPhead, hPlast⟩ := id hP
  obtain ⟨-, hPnd, -⟩ := id hPpath
  have hb₁B : b₁ ∈ B := hr₁.right_mem
  have hb₂B : b₂ ∈ B := hr₂.right_mem
  have hlenP : 0 < P.length := path_length_pos hPpath
  have hPzero : P[0]'hlenP = v := getElem_zero_of_head? hPhead hlenP
  have hvb₀ : v ≠ b₀ := by
    rintro rfl
    exact hvB b₁ hb₁B (hright.complete b₁ hb₁B)
  have hlenP₂ : 2 ≤ P.length := by
    by_contra hc
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (by omega : P.length = 1)
    exact hvb₀ ((Option.some_injective _ hPhead).symm.trans (Option.some_injective _ hPlast))
  have hPtail : IsPathList G (P.drop 1) := isPathList_drop hPpath (by omega)
  have hPtailLast : (P.drop 1).getLast? = some b₀ := by
    rw [List.getLast?_drop, ite_eq_right (by omega)]
    exact hPlast
  have hPtailNeV : ∀ x ∈ P.drop 1, x ≠ v := by
    intro x hx hxv
    obtain ⟨s, hs, hsx⟩ := (mem_drop_iff_exists_getElem (p := P) (k := 1) (y := x)).mp hx
    have he : P[1 + s]'hs = P[0]'hlenP := by rw [hsx, hxv, hPzero]
    have := hPnd.getElem_inj_iff.mp he
    omega
  obtain ⟨w₁, hw₁R, hw₁a, hvw₁⟩ := hn₁
  obtain ⟨k₁, hk₁, hq₁, hvq₁, hsub₁, -, ha₁tail, hmax₁⟩ :=
    exists_last_attachment hr₁.isPathFrom ⟨w₁, hw₁R, hvw₁⟩
  have hlen₁ : 0 < R₁.length := path_length_pos hr₁.isPathFrom.1
  have hR₁zero : R₁[0]'hlen₁ = a₁ := getElem_zero_of_head? hr₁.isPathFrom.2.1 hlen₁
  obtain ⟨t₁, ht₁, ht₁w⟩ := List.mem_iff_getElem.mp hw₁R
  have ht₁pos : 0 < t₁ := by
    rcases Nat.eq_zero_or_pos t₁ with rfl | ht
    · exact (hw₁a (by rw [← ht₁w, hR₁zero])).elim
    · exact ht
  have hk₁pos : 0 < k₁ := by
    have hle := hmax₁ t₁ ht₁ (by rw [ht₁w]; exact hvw₁)
    omega
  have ha₁notTail : a₁ ∉ R₁.drop k₁ := by
    intro ha
    have hne := path_ne_of_ne_index hr₁.isPathFrom.1 hk₁ hlen₁ (by omega : k₁ ≠ 0)
    rw [hR₁zero] at hne
    exact hne (ha₁tail.mp ha)
  obtain ⟨k₂, hk₂, hq₂, hvq₂, hsub₂, -, -, -⟩ := exists_last_attachment hr₂.isPathFrom hn₂
  have hlink : VertexCanBeLinkedOntoTriangle G v b₀ b₁ b₂ := by
    refine ⟨P.drop 1, R₁.drop k₁, R₂.drop k₂,
      ⟨hPtail, hq₁.1, hq₂.1⟩, ⟨?_, ?_, ?_⟩,
      ⟨Or.inr hPtailLast, Or.inr hq₁.2.2, Or.inr hq₂.2.2⟩,
      ⟨edge_drop_one_rung_iff hright hP hPint hPtailNeV hr₁ hsub₁,
       edge_drop_one_rung_iff hright hP hPint hPtailNeV hr₂ hsub₂, ?_⟩,
      ⟨?_, ?_, ?_⟩⟩
    · intro x hx hxR
      exact hPavoid x (List.mem_of_mem_drop hx) (Or.inl (rung_mem_strip hr₁ x (hsub₁ x hxR)))
    · intro x hx hxR
      exact hPavoid x (List.mem_of_mem_drop hx) (Or.inl (rung_mem_strip hr₂ x (hsub₂ x hxR)))
    · exact fun x hx hx' => hdisj x (hsub₁ x hx) (hsub₂ x hx')
    · intro x hx y hy
      rw [hcross x (hsub₁ x hx) y (hsub₂ y hy)]
      constructor
      · rintro (h | h)
        · exact (ha₁notTail (h.1 ▸ hx)).elim
        · exact h
      · exact Or.inr
    · refine ⟨P[1]'(by omega), ?_, ?_⟩
      · exact (mem_drop_iff_exists_getElem (p := P) (k := 1) (y := P[1]'(by omega))).mpr
          ⟨0, by omega, rfl⟩
      · have hpAdj := path_adj_succ hPpath (i := 0) (by omega)
        rw [hPzero] at hpAdj
        exact hpAdj
    · exact ⟨R₁[k₁]'hk₁,
        (mem_drop_iff_exists_getElem (p := R₁) (k := k₁) (y := R₁[k₁]'hk₁)).mpr
          ⟨0, by omega, rfl⟩, hvq₁⟩
    · exact ⟨R₂[k₂]'hk₂,
        (mem_drop_iff_exists_getElem (p := R₂) (k := k₂) (y := R₂[k₂]'hk₂)).mpr
          ⟨0, by omega, rfl⟩, hvq₂⟩
  rcases adj_two_of_linked_onto_triangle G hG v b₀ b₁ b₂ hlink with
    ⟨-, hvb₁⟩ | ⟨-, hvb₂⟩ | ⟨hvb₁, -⟩
  · exact hvB b₁ hb₁B hvb₁
  · exact hvB b₂ hb₂B hvb₂
  · exact hvB b₁ hb₁B hvb₁

omit [DecidableEq V] [Fintype V] in
/-- If `v` has a neighbour on `R₁`, then `v` is adjacent to `a₁` and `a₂` and to no other vertex of
`R₁ ∪ R₂`. -/
private theorem adj_left_ends_of_adj_first_rung [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K ∧
        NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    (A C B : Set V) (hS : StepConnected G A C B)
    (a₀ b₀ : V) (R₀ : List V) (hban : IsBanister G A C B a₀ R₀ b₀)
    (v : V) (hvB : VertexAnticomplete G v B)
    (P : List V) (hP : IsPathFrom G P v b₀)
    (hPavoid : ∀ w ∈ P, w ∉ (A ∪ B ∪ C) ∪ ({a₀} : Set V))
    (hPint : G.IsAntiCompleteBetween {w : V | w ∈ interior P} (A ∪ B ∪ C))
    (a₁ : V) (R₁ : List V) (b₁ : V) (a₂ : V) (R₂ : List V) (b₂ : V)
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (hn₁ : ∃ x ∈ R₁, G.Adj v x) :
    G.Adj v a₁ ∧ G.Adj v a₂ ∧
      ∀ x : V, (x ∈ R₁ ∨ x ∈ R₂) → G.Adj v x → (x = a₁ ∨ x = a₂) := by
  classical
  have := Fintype.ofFinite V
  have hn₂ := other_rung_neighbor G hG hK4 A C B hS a₀ b₀ R₀ hban v hvB P hP
    hPavoid hPint a₁ R₁ b₁ a₂ R₂ b₂ hstep hn₁
  have honly₁ : ∀ x ∈ R₁, G.Adj v x → x = a₁ := by
    intro x hx hvx
    by_contra hxa
    exact extra_neighbor_contradiction G hG A C B a₀ b₀ R₀ hban v hvB P hP hPavoid
      hPint a₁ R₁ b₁ a₂ R₂ b₂ hstep ⟨x, hx, hxa, hvx⟩ hn₂
  have honly₂ : ∀ x ∈ R₂, G.Adj v x → x = a₂ := by
    intro x hx hvx
    by_contra hxa
    exact extra_neighbor_contradiction G hG A C B a₀ b₀ R₀ hban v hvB P hP hPavoid
      hPint a₂ R₂ b₂ a₁ R₁ b₁ (step_symm hstep) ⟨x, hx, hxa, hvx⟩ hn₁
  obtain ⟨x₁, hx₁, hvx₁⟩ := hn₁
  obtain ⟨x₂, hx₂, hvx₂⟩ := hn₂
  refine ⟨honly₁ x₁ hx₁ hvx₁ ▸ hvx₁, honly₂ x₂ hx₂ hvx₂ ▸ hvx₂, ?_⟩
  intro x hx hvx
  rcases hx with hx | hx
  · exact Or.inl (honly₁ x hx hvx)
  · exact Or.inr (honly₂ x hx hvx)

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge with no nondegenerate appearance of `K₄`. In the setting of the theorem on
banisters of step-connected strips, let `v` have a neighbour on a step `a₁-R₁-b₁`, `a₂-R₂-b₂`. Then
`v` is adjacent to `a₁` and `a₂`, and to no other vertex of `R₁ ∪ R₂`. -/
theorem adj_left_ends_of_adj_step [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K ∧
        NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    (A C B : Set V) (hS : StepConnected G A C B)
    (a₀ b₀ : V) (R₀ : List V) (hban : IsBanister G A C B a₀ R₀ b₀)
    (v : V)
    (hvB : VertexAnticomplete G v B)
    (P : List V) (hP : IsPathFrom G P v b₀)
    (hPavoid : ∀ w ∈ P, w ∉ (A ∪ B ∪ C) ∪ ({a₀} : Set V))
    (hPint : G.IsAntiCompleteBetween {w : V | w ∈ interior P} (A ∪ B ∪ C))
    (a₁ : V) (R₁ : List V) (b₁ : V) (a₂ : V) (R₂ : List V) (b₂ : V)
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (hnb : ∃ x : V, (x ∈ R₁ ∨ x ∈ R₂) ∧ G.Adj v x) :
    G.Adj v a₁ ∧ G.Adj v a₂ ∧
      ∀ x : V, (x ∈ R₁ ∨ x ∈ R₂) → G.Adj v x → (x = a₁ ∨ x = a₂) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨x, hx, hvx⟩ := hnb
  rcases hx with hx | hx
  · exact adj_left_ends_of_adj_first_rung G hG hK4 A C B hS a₀ b₀ R₀ hban v hvB P hP hPavoid
      hPint a₁ R₁ b₁ a₂ R₂ b₂ hstep ⟨x, hx, hvx⟩
  · obtain ⟨hva₂, hva₁, honly⟩ :=
      adj_left_ends_of_adj_first_rung G hG hK4 A C B hS a₀ b₀ R₀ hban v hvB P hP hPavoid hPint
        a₂ R₂ b₂ a₁ R₁ b₁ (step_symm hstep) ⟨x, hx, hvx⟩
    refine ⟨hva₁, hva₂, ?_⟩
    intro y hy hvy
    rcases honly y hy.symm hvy with h | h
    · exact Or.inr h
    · exact Or.inl h

end PaperLib.PerfectGraph
