/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.TwoBreaker.MaximalSet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.AvoidedThirdPath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.OddBanisterPrism
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.TwoBreaker.CompleteVerticesAdjacent
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.TwoBreaker.SecondRung
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.VertexClassification.ExactlyOneCase
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.HatOrLeap
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.OddPathLeap
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Vertices complete to `Q`

In the setting for a 2-breaker, every vertex of `A ∪ B` is complete to `Q`, and every major vertex
lies in `Q` or is complete to `Q`. Both use the maximality of `Q`.

## Main results

* `vertexComplete_of_mem_end_classes`: `A ∪ B` is complete to `Q`
* `mem_or_vertexComplete_of_major`: a major vertex is in `Q` or complete to it

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
/-! ## The second claim -/

/-- A leap vertex `aa ∈ Q` for the hole `R₀ ++ R₂.reverse` at an interior edge `u-v` of `R₀` has no
neighbour on `R₂`. -/
private theorem not_adj_second_rung_of_leap {G : SimpleGraph V} {Q : Set V}
    {a₀ b₀ a₂ b₂ : V} {R₀ R₂ : List V}
    (hc02 : ∀ u ∈ R₀, ∀ v ∈ R₂, (G.Adj u v ↔ (u = a₀ ∧ v = a₂) ∨ (u = b₀ ∧ v = b₂)))
    (hdisj : ∀ x ∈ R₀, x ∉ R₂) (hR₀Q : ∀ w ∈ R₀, w ∉ Q)
    {u v aa bb : V} (huR : u ∈ R₀ ∧ u ≠ a₀ ∧ u ≠ b₀) (hvR : v ∈ R₀ ∧ v ≠ a₀ ∧ v ≠ b₀)
    (haaQ : aa ∈ Q) (hlp : IsLeapForHole G (R₀ ++ R₂.reverse) u v aa bb) :
    ∀ x ∈ R₂, ¬ G.Adj aa x := by
  obtain ⟨-, i, hhead, hlast, hpl, -, -, -, hadja, -⟩ := hlp
  intro x hx hadj
  set p : List V := (R₀ ++ R₂.reverse).rotate i with hpdef
  have hplen0 : 0 < p.length := path_length_pos hpl
  have hp0 : p[0]'hplen0 = v := getElem_zero_of_head? hhead hplen0
  have hpn : p[p.length - 1]'(by omega) = u := getElem_last_of_getLast? hlast hplen0
  have haaR₀ : aa ∉ R₀ := fun hm => hR₀Q aa hm haaQ
  have hxR₀ : x ∉ R₀ := fun hm => hdisj x hm hx
  have hxp : x ∈ p := by
    rw [hpdef, List.mem_rotate, List.mem_append, List.mem_reverse]
    exact Or.inr hx
  obtain ⟨j, hj, hxj⟩ := List.getElem_of_mem hxp
  have hdadj : (G.deleteEdges {s(u, v)}).Adj aa x := by
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hadj, ?_⟩
    simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact haaR₀ huR.1
    · exact haaR₀ hvR.1
  rcases (hadja j hj).mp (hxj ▸ hdadj) with hj0 | hj1 | hjn
  · subst hj0; rw [hp0] at hxj; exact hxR₀ (hxj ▸ hvR.1)
  · have h1lt : 1 < p.length := by
      have hplen : p.length = R₀.length + R₂.length := by
        rw [hpdef, List.length_rotate, List.length_append, List.length_reverse]
      have : 0 < R₀.length := List.length_pos_of_mem huR.1
      have : 0 < R₂.length := List.length_pos_of_mem hx
      omega
    have hadj01 := path_adj_succ hpl h1lt
    have hGadj : G.Adj v x := by
      have := (SimpleGraph.deleteEdges_le (G := G) {s(u, v)}) hadj01
      rw [hp0] at this; subst hj1; rwa [hxj] at this
    rcases (hc02 v hvR.1 x hx).mp hGadj with ⟨he, -⟩ | ⟨he, -⟩
    · exact hvR.2.1 he
    · exact hvR.2.2 he
  · subst hjn; rw [hpn] at hxj; exact hxR₀ (hxj ▸ huR.1)

/-- Some vertex of `Q` is anticomplete to `R₂`, obtained by applying the hat-or-leap lemma to the
hole `R₀ ++ R₂.reverse`. -/
private theorem exists_Q_anticomplete_second_rung [Finite V] {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ : V} {R₀ : List V} {Q : Set V} (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q)
    {a₂ b₂ : V} {R₂ : List V} (hR₂path : IsPathFrom G R₂ a₂ b₂) (hoddR₂ : Odd (pathLength R₂))
    (hc02 : ∀ u ∈ R₀, ∀ v ∈ R₂, (G.Adj u v ↔ (u = a₀ ∧ v = a₂) ∨ (u = b₀ ∧ v = b₂)))
    (hdisj : ∀ x ∈ R₀, x ∉ R₂) (hR₂Q : ∀ w ∈ R₂, w ∉ Q)
    (hR₂nc : ∀ w ∈ R₂, ¬ VertexComplete G w Q)
    {iS iT : ℕ} (hiS : iS < R₀.length) (hiT : iT < R₀.length)
    (hiS0 : 0 < iS) (hiTlast : iT < R₀.length - 1) (hlt : iS < iT)
    (hst : G.Adj (R₀[iS]'hiS) (R₀[iT]'hiT))
    (hsQ : VertexComplete G (R₀[iS]'hiS) Q) (htQ : VertexComplete G (R₀[iT]'hiT) Q)
    (hminS : ∀ (k : ℕ) (hk : k < R₀.length), k < iS → ¬ VertexComplete G (R₀[k]'hk) Q)
    (hmaxT : ∀ (k : ℕ) (hk : k < R₀.length), iT < k → ¬ VertexComplete G (R₀[k]'hk) Q) :
    ∃ q ∈ Q, ∀ x ∈ R₂, ¬ G.Adj q x := by
  have := Fintype.ofFinite V
  classical
  have hlenGe := h.four_le_length
  have hR₂len : 2 ≤ R₂.length := by
    obtain ⟨k, hk⟩ := hoddR₂
    have := pathLength.eq_1 R₂
    have := path_length_pos hR₂path.isPathList
    omega
  have hhole : IsHoleList G (R₀ ++ R₂.reverse) := glue_hole h.isPathFrom_banister
    (isPathFrom_reverse hR₂path) (fun x hx hx2 => hdisj x hx (List.mem_reverse.mp hx2))
    (fun x hx y hy => by rw [hc02 x hx y (List.mem_reverse.mp hy)]; tauto)
    (by simp only [List.length_reverse]; omega)
  have hmemc : ∀ x : V, x ∈ R₀ ++ R₂.reverse ↔ (x ∈ R₀ ∨ x ∈ R₂) := fun x => by
    simp [List.mem_append, List.mem_reverse]
  have hcQ : ∀ w ∈ R₀ ++ R₂.reverse, w ∉ Q := fun w hw =>
    ((hmemc w).mp hw).elim (h.not_mem_Q_of_mem_banister w) (hR₂Q w)
  have hclen : 4 < holeLength (R₀ ++ R₂.reverse) := by
    have : holeLength (R₀ ++ R₂.reverse) = R₀.length + R₂.length := by simp [holeLength]
    omega
  have hiTeq : iT = iS + 1 := by
    have := (path_adj_iff h.isPathList_banister hiS hiT).mp hst; omega
  have hsR₀ : (R₀[iS]'hiS) ∈ R₀ := List.getElem_mem hiS
  have htR₀ : (R₀[iT]'hiT) ∈ R₀ := List.getElem_mem hiT
  have honly : ∀ w ∈ R₀ ++ R₂.reverse, VertexComplete G w Q →
      w = (R₀[iS]'hiS) ∨ w = (R₀[iT]'hiT) := fun w hw hwQ => by
    rcases (hmemc w).mp hw with hw' | hw'
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw'
      rcases lt_trichotomy k iS with hlt' | heq | hgt
      · exact absurd hwQ (hminS k hk hlt')
      · exact Or.inl (by subst heq; rfl)
      · rcases Nat.lt_or_ge iT k with hgt' | hle
        · exact absurd hwQ (hmaxT k hk hgt')
        · exact Or.inr (by congr 1; omega)
    · exact absurd hwQ (hR₂nc w hw')
  have hsne : (R₀[iS]'hiS) ≠ a₀ ∧ (R₀[iS]'hiS) ≠ b₀ := by
    refine ⟨?_, ?_⟩
    · rw [← h.getElem_zero]
      exact path_ne_of_ne_index h.isPathList_banister hiS h.length_pos (by omega)
    · rw [← h.getElem_last]
      exact path_ne_of_ne_index h.isPathList_banister hiS (by omega) (by omega)
  have htne : (R₀[iT]'hiT) ≠ a₀ ∧ (R₀[iT]'hiT) ≠ b₀ := by
    refine ⟨?_, ?_⟩
    · rw [← h.getElem_zero]
      exact path_ne_of_ne_index h.isPathList_banister hiT h.length_pos (by omega)
    · rw [← h.getElem_last]
      exact path_ne_of_ne_index h.isPathList_banister hiT (by omega) (by omega)
  rcases hat_or_leap_of_complete_edge G h.berge Q h.anticonnectedSet_Q (R₀ ++ R₂.reverse)
      hhole hcQ hclen (R₀[iS]'hiS) (R₀[iT]'hiT) ((hmemc _).mpr (Or.inl hsR₀))
      ((hmemc _).mpr (Or.inl htR₀)) hst hsQ htQ honly with
    ⟨hh, hhQ, hhat⟩ | ⟨aa, haaQ, bb, _, hleap⟩
  · obtain ⟨_, _, _, _, _, _, hhat_nadj⟩ := hhat
    exact ⟨hh, hhQ, fun x hx => hhat_nadj x ((hmemc x).mpr (Or.inr hx))
      (fun he => hdisj x (he ▸ hsR₀) hx) (fun he => hdisj x (he ▸ htR₀) hx)⟩
  · refine ⟨aa, haaQ, ?_⟩
    rcases hleap with hl | hl
    · exact not_adj_second_rung_of_leap hc02 hdisj h.not_mem_Q_of_mem_banister
        ⟨hsR₀, hsne.1, hsne.2⟩ ⟨htR₀, htne.1, htne.2⟩ haaQ hl
    · exact not_adj_second_rung_of_leap hc02 hdisj h.not_mem_Q_of_mem_banister
        ⟨htR₀, htne.1, htne.2⟩ ⟨hsR₀, hsne.1, hsne.2⟩ haaQ hl

/-- A vertex `q ∈ Q` anticomplete to `R₂` contradicts the prism attachment theorem on the prism
formed by `R₀, R₁, R₂`. -/
private theorem false_of_Q_anticomplete_second_rung [Finite V] {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ : V} {R₀ : List V} {Q : Set V} (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q)
    {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V} (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (hprism : FormPrism G ![a₀, a₁, a₂] ![b₀, b₁, b₂] R₀ R₁ R₂)
    (hdisj : ∀ x ∈ R₀, x ∉ R₂) (hR₂sub : ∀ w ∈ R₂, w ∈ A ∪ B ∪ C)
    {iS : ℕ} (hiS : iS < R₀.length) (hiS0 : 0 < iS) (hiSlast : iS < R₀.length - 1)
    (hsQ : VertexComplete G (R₀[iS]'hiS) Q) (ha₁Q : VertexComplete G a₁ Q)
    {q : V} (hqQ : q ∈ Q) (hqR₂ : ∀ x ∈ R₂, ¬ G.Adj q x) : False := by
  have := Fintype.ofFinite V
  classical
  have hrung₁ := hstep.rung₁
  have hrung₂ := hstep.rung₂
  have ha₁A := hrung₁.left_mem
  have ha₁R₁ := (isPathFrom_ends_mem hrung₁.isPathFrom).1
  have hR₁sub : ∀ w ∈ R₁, w ∈ A ∪ B ∪ C := fun w hw => by
    by_cases hwa : w = a₁
    · exact Or.inl (Or.inl (hwa ▸ ha₁A))
    by_cases hwb : w = b₁
    · exact Or.inl (Or.inr (hwb ▸ hrung₁.right_mem))
    · exact Or.inr (hrung₁.interior_mem w
        ((mem_interior_iff_of_pathFrom hrung₁.isPathFrom).mpr ⟨hw, hwa, hwb⟩))
  have hqOut := h.Q_not_mem_staircase q hqQ
  set K : Set V := {v : V | v ∈ R₀} ∪ {v : V | v ∈ R₁} ∪ {v : V | v ∈ R₂} with hKdef
  have hFK : ({q} : Set V) ⊆ Kᶜ := by
    rintro y rfl (⟨hy | hy⟩ | hy)
    · exact hqOut (Or.inl hy)
    · exact hqOut (Or.inr (hR₁sub y hy))
    · exact hqOut (Or.inr (hR₂sub y hy))
  have hsR₀ : (R₀[iS]'hiS) ∈ R₀ := List.getElem_mem hiS
  have hsatt : (R₀[iS]'hiS) ∈ attachments G ({q} : Set V) K :=
    ⟨Or.inl (Or.inl hsR₀), q, rfl, hsQ q hqQ⟩
  have ha₁att : a₁ ∈ attachments G ({q} : Set V) K := ⟨Or.inl (Or.inr ha₁R₁), q, rfl, ha₁Q q hqQ⟩
  have hsne0 : (R₀[iS]'hiS) ≠ a₀ := by
    rw [← h.getElem_zero]; exact path_ne_of_ne_index h.isPathList_banister hiS h.length_pos
      (by omega)
  have hsnel : (R₀[iS]'hiS) ≠ b₀ := by
    rw [← h.getElem_last]; exact path_ne_of_ne_index h.isPathList_banister hiS (by omega) (by omega)
  have hFloc : ¬ LocalForPrism (![a₀, a₁, a₂] : Fin 3 → V) (![b₀, b₁, b₂] : Fin 3 → V)
      R₀ R₁ R₂ (attachments G ({q} : Set V) K) := by
    rintro (hL | hL | hL | hL | hL)
    · exact h.not_mem_banister_of_mem_strip a₁ (Or.inl (Or.inl ha₁A)) (hL ha₁att)
    · exact h.banister_not_mem_strip _ hsR₀ (hR₁sub _ (hL hsatt))
    · exact hdisj _ hsR₀ (hL hsatt)
    · have := hL hsatt
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.mem_insert_iff, Set.mem_singleton_iff] at this
      rcases this with he | he | he
      · exact hsne0 he
      · exact h.banister_not_mem_strip _ hsR₀ (Or.inl (Or.inl (he ▸ ha₁A)))
      · exact h.banister_not_mem_strip _ hsR₀ (Or.inl (Or.inl (he ▸ hrung₂.left_mem)))
    · have := hL hsatt
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.mem_insert_iff, Set.mem_singleton_iff] at this
      rcases this with he | he | he
      · exact hsnel he
      · exact h.banister_not_mem_strip _ hsR₀ (Or.inl (Or.inr (he ▸ hrung₁.right_mem)))
      · exact h.banister_not_mem_strip _ hsR₀ (Or.inl (Or.inr (he ▸ hrung₂.right_mem)))
  have hR₃ : ∀ v ∈ attachments G ({q} : Set V) K, v ∉ (![R₀, R₁, R₂] : Fin 3 → List V) 2 := by
    rintro v ⟨-, f, hf, hadj⟩ hvR
    rw [Set.mem_singleton_iff] at hf; subst hf
    exact hqR₂ v (by simpa using hvR) hadj.symm
  have hqconn : ConnectedSet G ({q} : Set V) := fun ⟨_, hu⟩ ⟨_, hv⟩ => by
    simp only [Set.mem_singleton_iff] at hu hv; subst hu; subst hv
    exact SimpleGraph.Reachable.refl _
  have h104 := attachments_eq_rung_ends_of_none_in_third G h.berge
    (fun ⟨n, H, K', happ, _⟩ => h.noK4 ⟨n, H, K', happ⟩)
    (![a₀, a₁, a₂] : Fin 3 → V) (![b₀, b₁, b₂] : Fin 3 → V)
    (![R₀, R₁, R₂] : Fin 3 → List V) K ({q} : Set V)
    (by simpa using hprism) (by simp [hKdef]) hFK hqconn
    (fun hev => absurd ⟨_, _, _, _, _, hev⟩ h.noPrism) (by simpa using hFloc) hR₃
  exact absurd h104.1 Set.not_nontrivial_singleton

/-- Every vertex of `A` is complete to `Q`. -/
private theorem vertexComplete_of_mem_A [Finite V] {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V}
    {R₀ : List V} {Q : Set V} (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) :
    ∀ v ∈ A, VertexComplete G v Q := by
  have := Fintype.ofFinite V
  classical
  by_contra hcon
  have hex : ∃ a' ∈ A, ¬ VertexComplete G a' Q := by
    by_contra h2; exact hcon fun v hv => not_not.mp fun hn => h2 ⟨v, hv, hn⟩
  obtain ⟨a', ha'A, ha'nc⟩ := hex
  obtain ⟨aC, haCA, haCQ⟩ := h.exists_vertexComplete_mem_A
  set X : Set V := {a ∈ A | VertexComplete G a Q} with hXdef
  set Y : Set V := {a ∈ A | ¬ VertexComplete G a Q} with hYdef
  have hXY : X ∪ Y = A := by
    ext x
    simp only [hXdef, hYdef, Set.mem_union, Set.mem_ofPred_eq]
    exact ⟨fun hx => hx.elim (·.1) (·.1),
      fun hx => (em (VertexComplete G x Q)).elim (fun hq => Or.inl ⟨hx, hq⟩)
        (fun hq => Or.inr ⟨hx, hq⟩)⟩
  have hXYd : Disjoint X Y := Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ => h2 h1
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, hX1, hY2⟩ :=
    h.strip_stepConnected.exists_step_of_partition X Y (Or.inl hXY) hXYd
      ⟨aC, haCA, haCQ⟩ ⟨a', ha'A, ha'nc⟩
  have hABd := h.strip_stepConnected.disjoint.1
  obtain ⟨ha₁A, ha₁Q⟩ : a₁ ∈ X := hX1.elim id fun h1 =>
    absurd (Set.disjoint_left.mp hABd h1.1 hstep.rung₁.right_mem) not_false
  obtain ⟨ha₂A, ha₂Q⟩ : a₂ ∈ Y := hY2.elim id fun h1 =>
    absurd (Set.disjoint_left.mp hABd h1.1 hstep.rung₂.right_mem) not_false
  have hR₁path := hstep.rung₁.isPathFrom
  have hR₂path := hstep.rung₂.isPathFrom
  obtain ⟨hprism, _, _, hoddR₂⟩ := formPrism_odd_of_step_banister G A C B a₀ b₀ a₁ b₁ a₂ b₂
    R₀ R₁ R₂ h.staircase hstep h.berge h.noPrism
  obtain ⟨_, _, _, _, _, _, _, hc02', hc12'⟩ := id hprism
  have hc02 : ∀ u ∈ R₀, ∀ v ∈ R₂, (G.Adj u v ↔ (u = a₀ ∧ v = a₂) ∨ (u = b₀ ∧ v = b₂)) := by
    simpa using hc02'
  have hc12 : ∀ u ∈ R₁, ∀ v ∈ R₂, (G.Adj u v ↔ (u = a₁ ∧ v = a₂) ∨ (u = b₁ ∧ v = b₂)) := by
    simpa using hc12'
  have ha₁R₁ := (isPathFrom_ends_mem hR₁path).1
  have ha₁b₁ : a₁ ≠ b₁ := fun he => Set.disjoint_left.mp hABd ha₁A (he ▸ hstep.rung₁.right_mem)
  have ha₁R₂ : ∀ v ∈ R₂, (G.Adj a₁ v ↔ v = a₂) := fun v hv => by
    rw [hc12 a₁ ha₁R₁ v hv]
    exact ⟨fun h1 => h1.elim (·.2) (fun h2 => absurd h2.1 ha₁b₁), fun h1 => Or.inl ⟨rfl, h1⟩⟩
  have hR₂sub : ∀ w ∈ R₂, w ∈ A ∪ B ∪ C := fun w hw => by
    by_cases hwa : w = a₂
    · exact Or.inl (Or.inl (hwa ▸ ha₂A))
    by_cases hwb : w = b₂
    · exact Or.inl (Or.inr (hwb ▸ hstep.rung₂.right_mem))
    · exact Or.inr (hstep.rung₂.interior_mem w
        ((mem_interior_iff_of_pathFrom hR₂path).mpr ⟨hw, hwa, hwb⟩))
  have hdisj : ∀ x ∈ R₀, x ∉ R₂ := fun x hx hx2 => h.banister_not_mem_strip x hx (hR₂sub x hx2)
  have hR₂Q : ∀ w ∈ R₂, w ∉ Q := fun w hw => h.not_mem_Q_of_mem_strip w (hR₂sub w hw)
  obtain ⟨iS, iT, hiS, hiT, hiS0, hiTlast, hlt, hsQ, htQ, hminS, hmaxT, hoddS, hoddT⟩ :=
    exists_first_last_complete_of_twoBreakerSetup h
  have hta₁ : ¬ G.Adj (R₀[iT]'hiT) a₁ := fun hadj => by
    have := (h.adj_mem_A_iff ha₁A iT hiT).mp hadj.symm; omega
  have hta₂ : ¬ G.Adj (R₀[iT]'hiT) a₂ := fun hadj => by
    have := (h.adj_mem_A_iff ha₂A iT hiT).mp hadj.symm; omega
  have hR₂nc := not_vertexComplete_of_mem_second_rung G h.berge Q h.anticonnectedSet_Q
    a₀ a₁ a₂ b₀ b₂ R₀ R₂ h.isPathFrom_banister hR₂path hc02 (h.adj_mem_A_iff ha₁A) ha₁R₂
    (h.not_mem_banister_of_mem_strip a₁ (Or.inl (Or.inl ha₁A))) (hstep.disjoint a₁ ha₁R₁) hdisj
    (h.not_mem_Q_of_mem_strip a₁ (Or.inl (Or.inl ha₁A))) iS iT hiS hiT hiS0 (by omega) (by omega)
    hminS hsQ htQ hta₁ hta₂ ha₁Q ha₂Q
  have hst := adj_first_last_complete G h.berge Q h.anticonnectedSet_Q a₀ a₁ a₂ b₀ b₂ R₀ R₂
    h.isPathFrom_banister hR₂path hc02 (h.adj_mem_A_iff ha₁A) hdisj h.not_mem_Q_of_mem_banister
    hR₂Q hR₂nc ha₁Q iS iT hiS hiT hiS0 hiTlast hlt hminS hmaxT hsQ htQ hoddS hoddT
    h.odd_banister hoddR₂
  obtain ⟨q, hqQ, hqR₂⟩ := exists_Q_anticomplete_second_rung h hR₂path hoddR₂ hc02 hdisj hR₂Q hR₂nc
    hiS hiT hiS0 hiTlast hlt hst hsQ htQ hminS hmaxT
  exact false_of_Q_anticomplete_second_rung h hstep hprism hdisj hR₂sub hiS hiS0 (by omega)
    hsQ ha₁Q hqQ hqR₂

/-- In the setting for a 2-breaker, every vertex of `A ∪ B` is complete to `Q`. -/
theorem vertexComplete_of_mem_end_classes [Finite V] {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ :
    V} {R₀ : List V} {Q : Set V}
    (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) :
    ∀ v ∈ A ∪ B, VertexComplete G v Q := by
  classical
  have := Fintype.ofFinite V
  rintro v (hv | hv)
  · exact vertexComplete_of_mem_A h v hv
  · exact vertexComplete_of_mem_A (TwoBreakerSetup.swap h) v hv

/-! ### Ingredients for the third claim -/

/-- From step-connectedness: every vertex of `B` has a nonneighbour in `A`. -/
private theorem exists_A_nonadj [Finite V] {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V}
    {R₀ : List V}
    {Q : Set V} (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) (b : V) (hb : b ∈ B) :
    ∃ a ∈ A, ¬ G.Adj a b := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, hmem⟩ :=
    h.strip_stepConnected.exists_step b (Or.inl (Or.inr hb))
  have hABd : Disjoint A B := h.strip_stepConnected.disjoint.1
  have hrung₁ : IsRungOfStrip G A C B a₁ R₁ b₁ := hstep.rung₁
  have hrung₂ : IsRungOfStrip G A C B a₂ R₂ b₂ := hstep.rung₂
  have ha₁R₁ : a₁ ∈ R₁ := (isPathFrom_ends_mem hrung₁.isPathFrom).1
  have ha₂R₂ : a₂ ∈ R₂ := (isPathFrom_ends_mem hrung₂.isPathFrom).1
  have ha₁b₁ : a₁ ≠ b₁ := fun he =>
      Set.disjoint_left.mp hABd hrung₁.left_mem (he ▸ hrung₁.right_mem)
  have ha₂b₂ : a₂ ≠ b₂ := fun he =>
      Set.disjoint_left.mp hABd hrung₂.left_mem (he ▸ hrung₂.right_mem)
  rcases hmem with hbR | hbR
  · -- `b` is the `B`-end of `R₁`; then `a₂ ∈ A` is a nonneighbour of `b`
    have hbeq : b = b₁ := hrung₁.eq_right b hbR hb
    refine ⟨a₂, hrung₂.left_mem, ?_⟩
    intro hadj
    rcases (hstep.adj_iff b hbR a₂ ha₂R₂).mp hadj.symm with ⟨he, -⟩ | ⟨-, he⟩
    · exact ha₁b₁ (he.symm.trans hbeq)
    · exact ha₂b₂ he
  · -- `b` is the `B`-end of `R₂`; then `a₁ ∈ A` is a nonneighbour of `b`
    have hbeq : b = b₂ := hrung₂.eq_right b hbR hb
    refine ⟨a₁, hrung₁.left_mem, ?_⟩
    intro hadj
    rcases (hstep.adj_iff a₁ ha₁R₁ b hbR).mp hadj with ⟨-, he⟩ | ⟨he, -⟩
    · exact ha₂b₂ (he.symm.trans hbeq)
    · exact ha₁b₁ he

/-- From step-connectedness: every vertex of `A` has a nonneighbour in `B`. -/
private theorem exists_B_nonadj [Finite V] {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V}
    {R₀ : List V}
    {Q : Set V} (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) (a : V) (ha : a ∈ A) :
    ∃ b ∈ B, ¬ G.Adj a b := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨b, hb, hnadj⟩ := exists_A_nonadj (TwoBreakerSetup.swap h) a ha
  exact ⟨b, hb, fun hadj => hnadj hadj.symm⟩

/-- A major vertex has nonadjacent neighbours `a₁ ∈ A` and `b₁ ∈ B`. -/
private theorem exists_nonadj_ends_of_major [Finite V] {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ : V} {R₀ : List V} {Q : Set V} (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q)
    {v : V} (hvmaj : MajorForStaircase G A C B R₀ v) :
    ∃ a₁ ∈ A, ∃ b₁ ∈ B, G.Adj v a₁ ∧ G.Adj v b₁ ∧ ¬ G.Adj a₁ b₁ := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hvK, ⟨xA, hxA, hvxA⟩, ⟨yB, hyB, hvyB⟩, ⟨zR, hzR, hvzR⟩⟩ := hvmaj
  have hABd := h.strip_stepConnected.disjoint.1
  obtain ⟨i, hi, -⟩ := existsUnique_staircase_vertex_case G h.berge h.noK4 h.noPrism
    h.noBreaker A C B a₀ b₀ R₀ h.staircase_maximal v hvK
  have hdiag : LeftDiagonal G A C B R₀ b₀ v ∨ RightDiagonal G A C B a₀ R₀ v ∨
      CentralForStaircase G A C B a₀ R₀ b₀ v := by
    fin_cases i
    · exfalso
      obtain ⟨⟨-, hloc⟩, -⟩ := hi
      have hxAmem : xA ∈ G.neighborSet v ∩ staircaseVertices A C B R₀ :=
        ⟨hvxA, Or.inr (Or.inl (Or.inl hxA))⟩
      have hyBmem : yB ∈ G.neighborSet v ∩ staircaseVertices A C B R₀ :=
        ⟨hvyB, Or.inr (Or.inl (Or.inr hyB))⟩
      have hzRmem : zR ∈ G.neighborSet v ∩ staircaseVertices A C B R₀ := ⟨hvzR, Or.inl hzR⟩
      rcases hloc with hL | hL | hL | hL
      · exact h.banister_not_mem_strip zR hzR (hL hzRmem)
      · exact h.not_mem_banister_of_mem_strip xA (Or.inl (Or.inl hxA)) (hL hxAmem)
      · rcases hL hyBmem with hy | hy
        · exact Set.disjoint_left.mp hABd hy hyB
        · exact h.banister_not_mem_strip a₀ (isPathFrom_ends_mem h.isPathFrom_banister).1
            ((Set.mem_singleton_iff.mp hy) ▸ Or.inl (Or.inr hyB))
      · rcases hL hxAmem with hx | hx
        · exact Set.disjoint_left.mp hABd hxA hx
        · exact h.banister_not_mem_strip b₀ (isPathFrom_ends_mem h.isPathFrom_banister).2
            ((Set.mem_singleton_iff.mp hx) ▸ Or.inl (Or.inl hxA))
    · exact hi.2
    · exfalso
      rcases hi with ⟨hstar, -⟩ | ⟨hstar, -⟩
      · exact hstar.anticomplete yB (Or.inl hyB) hvyB
      · exact hstar.anticomplete xA (Or.inl hxA) hvxA
  rcases hdiag with hd | hd | hd
  · obtain ⟨a₁, ha₁A, hna⟩ := exists_A_nonadj h yB hyB
    exact ⟨a₁, ha₁A, yB, hyB, hd.2 a₁ (Or.inl ha₁A), hvyB, hna⟩
  · obtain ⟨b₁, hb₁B, hnb⟩ := exists_B_nonadj h xA hxA
    exact ⟨xA, hxA, b₁, hb₁B, hvxA, hd.2 b₁ (Or.inl hb₁B), hnb⟩
  · obtain ⟨b₁, hb₁B, hnb⟩ := exists_B_nonadj h xA hxA
    exact ⟨xA, hxA, b₁, hb₁B, hvxA, hd.complete b₁ (Or.inr hb₁B), hnb⟩

/-- Extending the banister `R₀` by nonadjacent vertices `a₁ ∈ A` and `b₁ ∈ B` yields an odd induced
path `a₁ :: (R₀ ++ [b₁])` of length at least five. -/
private theorem isPathFrom_extend_banister [Finite V] {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ : V} {R₀ : List V} {Q : Set V} (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q)
    {a₁ b₁ : V} (ha₁A : a₁ ∈ A) (hb₁B : b₁ ∈ B) (hnab : ¬ G.Adj a₁ b₁) :
    IsPathFrom G (a₁ :: (R₀ ++ [b₁])) a₁ b₁ ∧
      Odd (pathLength (a₁ :: (R₀ ++ [b₁]))) ∧
      5 ≤ pathLength (a₁ :: (R₀ ++ [b₁])) := by
  have := Fintype.ofFinite V
  classical
  have ha₁b₁ne : a₁ ≠ b₁ := fun he =>
    Set.disjoint_left.mp h.strip_stepConnected.disjoint.1 ha₁A (he ▸ hb₁B)
  have hpath := isPathFrom_cons_concat h.isPathFrom_banister
    (h.isLeftStar_a₀.complete a₁ ha₁A).symm (h.isRightStar_b₀.complete b₁ hb₁B).symm
    hnab ha₁b₁ne (h.not_mem_banister_of_mem_strip a₁ (Or.inl (Or.inl ha₁A)))
    (h.not_mem_banister_of_mem_strip b₁ (Or.inl (Or.inr hb₁B)))
    (fun x hx hxa₀ hadj => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      have hk0 := (h.adj_mem_A_iff ha₁A k hk).mp hadj
      subst hk0; exact hxa₀ h.getElem_zero)
    (fun x hx hxb₀ hadj => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      have hk0 := (h.adj_mem_B_iff hb₁B k hk).mp hadj
      subst hk0; exact hxb₀ h.getElem_last)
  have hpl := pathLength_cons_append_singleton a₁ b₁ R₀
  have hlenR₀ := h.four_le_length
  obtain ⟨k, hk⟩ := h.odd_banister
  rw [pathLength.eq_1] at hk
  exact ⟨hpath, ⟨k + 1, by omega⟩, by omega⟩

/-! ## The third claim -/

/-- In the setting for a 2-breaker, every major vertex lies in `Q` or is complete to `Q`. -/
theorem mem_or_vertexComplete_of_major [Finite V] {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V}
    {R₀ : List V} {Q : Set V}
    (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) (v : V)
    (hvmaj : MajorForStaircase G A C B R₀ v) :
    v ∈ Q ∨ VertexComplete G v Q := by
  have := Fintype.ofFinite V
  classical
  by_contra hcon
  obtain ⟨hvQ, hvnc⟩ := not_or.mp hcon
  have hvK := hvmaj.notMem
  have hQ₀anti : AnticonnectedSet G (Q ∪ {v}) := by
    have hex : ∃ q ∈ Q, Gᶜ.Adj v q := by
      by_contra hno
      refine hvnc fun q hq => by_contra fun hadj => hno ⟨q, hq, ?_⟩
      exact (SimpleGraph.compl_adj G v q).mpr ⟨fun he => hvQ (he ▸ hq), hadj⟩
    exact connectedSet_union_singleton h.anticonnectedSet_Q hex
  obtain ⟨a₁, ha₁A, b₁, hb₁B, hva₁, hvb₁, hnab⟩ := exists_nonadj_ends_of_major h hvmaj
  obtain ⟨hpath, hodd, h5le⟩ := isPathFrom_extend_banister h ha₁A hb₁B hnab
  have hplen := length_cons_append_singleton a₁ b₁ R₀
  have hcompl : ∀ w : V, VertexComplete G w Q → G.Adj w v → VertexComplete G w (Q ∪ {v}) :=
    fun w hwQ hwv x hx => hx.elim (hwQ x) fun hx' => (Set.mem_singleton_iff.mp hx') ▸ hwv
  have ha₁Q₀ := hcompl a₁ (vertexComplete_of_mem_end_classes h a₁ (Or.inl ha₁A)) hva₁.symm
  have hb₁Q₀ := hcompl b₁ (vertexComplete_of_mem_end_classes h b₁ (Or.inr hb₁B)) hvb₁.symm
  have hpQ₀ : ∀ w ∈ (a₁ :: (R₀ ++ [b₁])), w ∉ Q ∪ {v} := fun w hw hq => by
    rw [mem_cons_append_singleton] at hw
    rcases hq with hq | hq
    · rcases hw with rfl | hw | rfl
      · exact h.not_mem_Q_of_mem_strip _ (Or.inl (Or.inl ha₁A)) hq
      · exact h.not_mem_Q_of_mem_banister _ hw hq
      · exact h.not_mem_Q_of_mem_strip _ (Or.inl (Or.inr hb₁B)) hq
    · rw [Set.mem_singleton_iff.mp hq] at hw
      rcases hw with he | hw | he
      · exact hvK (Or.inr (Or.inl (Or.inl (he ▸ ha₁A))))
      · exact hvK (Or.inl hw)
      · exact hvK (Or.inr (Or.inl (Or.inr (he ▸ hb₁B))))
  have hR₀nc : ∀ w ∈ R₀, ¬ VertexComplete G w (Q ∪ {v}) := fun w hw hwc => by
    have h2b : IsTwoBreaker G A C B a₀ R₀ b₀ (Q ∪ {v}) :=
      ⟨h.staircase_stronglyMaximal,
        ⟨fun q hq => hq.elim (h.Q_not_mem_staircase q)
            fun hq' => (Set.mem_singleton_iff.mp hq') ▸ hvK,
          hQ₀anti⟩,
        ⟨⟨a₁, ha₁A, ha₁Q₀⟩, ⟨b₁, hb₁B, hb₁Q₀⟩⟩,
        ⟨fun hc => h.not_vertexComplete_a₀ fun x hx => hc x (Or.inl hx),
          fun hc => h.not_vertexComplete_b₀ fun x hx => hc x (Or.inl hx)⟩,
        ⟨w, hw, hwc⟩⟩
    have heq := h.qmax (Q ∪ {v}) Set.subset_union_left h2b
    exact hvQ (heq ▸ Or.inr rfl)
  have hnoedge : ¬ ∃ u ∈ (a₁ :: (R₀ ++ [b₁])), ∃ w ∈ (a₁ :: (R₀ ++ [b₁])),
      EdgeComplete G (Q ∪ {v}) u w := by
    rintro ⟨u, hu, w, hw, hadj, huc, hwc⟩
    rw [mem_cons_append_singleton] at hu hw
    have hu' : u = a₁ ∨ u = b₁ :=
      hu.elim Or.inl fun h1 => h1.elim (fun h2 => absurd huc (hR₀nc u h2)) Or.inr
    have hw' : w = a₁ ∨ w = b₁ :=
      hw.elim Or.inl fun h1 => h1.elim (fun h2 => absurd hwc (hR₀nc w h2)) Or.inr
    rcases hu' with rfl | rfl <;> rcases hw' with rfl | rfl
    · exact G.irrefl hadj
    · exact hnab hadj
    · exact hnab hadj.symm
    · exact G.irrefl hadj
  obtain ⟨iS, iT, hiS, hiT, hiS0, hiTlast, hlt, hsQ, _, _, _, _, _⟩ :=
    exists_first_last_complete_of_twoBreakerSetup h
  rcases completeEdge_or_leap_or_short_antipath G h.berge (Q ∪ {v}) hQ₀anti
      (a₁ :: (R₀ ++ [b₁])) a₁ b₁ hpath hpQ₀ hodd ha₁Q₀ hb₁Q₀ with
    hcase | ⟨-, aa, haaQ₀, bb, hbbQ₀, -, -, hne, -, hadja, hadjb⟩ | ⟨h3, -⟩
  · exact hnoedge hcase
  · have hidx : iS + 1 < (a₁ :: (R₀ ++ [b₁])).length := by rw [hplen]; omega
    have hpget : (a₁ :: (R₀ ++ [b₁]))[iS + 1]'hidx = R₀[iS]'hiS := by
      simp [List.getElem_append_left hiS]
    have hna : ¬ G.Adj aa (R₀[iS]'hiS) := fun hadj => by
      have := (hadja (iS + 1) hidx).mp (hpget.symm ▸ hadj); rw [hplen] at this; omega
    have hnb : ¬ G.Adj bb (R₀[iS]'hiS) := fun hadj => by
      have := (hadjb (iS + 1) hidx).mp (hpget.symm ▸ hadj); rw [hplen] at this; omega
    rcases haaQ₀ with h1 | h1
    · exact hna (hsQ aa h1).symm
    · rcases hbbQ₀ with h2 | h2
      · exact hnb (hsQ bb h2).symm
      · exact hne ((Set.mem_singleton_iff.mp h1).trans (Set.mem_singleton_iff.mp h2).symm)
  · omega

end PaperLib.PerfectGraph
